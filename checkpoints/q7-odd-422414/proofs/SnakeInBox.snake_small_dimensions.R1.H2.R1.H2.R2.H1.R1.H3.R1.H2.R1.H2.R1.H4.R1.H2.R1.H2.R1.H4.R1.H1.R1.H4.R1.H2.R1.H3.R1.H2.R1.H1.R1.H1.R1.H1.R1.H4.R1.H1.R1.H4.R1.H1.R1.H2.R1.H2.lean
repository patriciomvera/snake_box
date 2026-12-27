import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2209567 : Store4 := (node (node (node (node (node (lf 155655) (lf 96768768655502) (lf 118211594469526) (lf 3342661)) (node (lf 927837190414786694) (lf 1515577) (lf 127558852821158) (lf 3252619)) (node (lf 6107127827) (lf 963883583378350214) (lf 132506990739664) (lf 12215148598)) (node (lf 88859811120682653817520134) (lf 114363102445710) (lf 3162371) (lf 15435874405))) (node (node (lf 9597689991) (lf 16174686381) (lf 990912328639266970) (lf 3293523)) (node (lf 3422773267) (lf 172627352502298) (lf 136904835915977) (lf 3408255)) (node (lf 8117414157133615890572) (lf 58829174317131) (lf 16309313715) (lf 100067235512366)) (node (lf 11879653543) (lf 132505178595473) (lf 3424537) (lf 11879653543))) (node (node (lf 80396297311661228071944203) (lf 1482805) (lf 6376054863) (lf 3162467)) (node (lf 1677910035) (lf 12416589985) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 2214797329) (lf 1053962173263995018) (lf 136355885252788) (lf 128655075131446)) (node (lf 129204361715851) (lf 102158438020455122562727954) (lf 3309863) (lf 129204361715851))) (node (node (lf 1140973575) (lf 9002857885867424759956) (lf 133056612294818) (lf 3260781)) (node (lf 48930482233367) (lf 1630279) (lf 110016382146554406048989228) (lf 16107044888)) (node (lf 1417379) (lf 1695823) (lf 8658002029) (lf 131955220676686)) (node (lf 8707709976289488486540) (lf 14832804051) (lf 3506487) (lf 8707709976289488486540)))) (node (node (node (lf 1335431) (lf 26941189333009) (lf 66526426882073) (lf 3244363)) (node (lf 82209907429036952849072140) (lf 11511025036863824265240) (lf 1908841) (lf 3449251)) (node (lf 120407060603019) (lf 5436416071) (lf 1085497268139327664) (lf 14362632278)) (node (lf 100617059360903) (lf 44535523155985) (lf 3350935) (lf 16643981413))) (node (node (lf 11208417415) (lf 8855234388183685070992) (lf 6241869853) (lf 3473751)) (node (lf 10403111059) (lf 4094074909) (lf 132506789159081) (lf 3539327)) (node (lf 1812127759) (lf 58829979607051) (lf 8121131123) (lf 119858445107246)) (node (lf 15637815465) (lf 14027399313) (lf 3408159) (lf 15637815465))) (node (node (lf 10403045515) (lf 7852171315) (lf 1802448) (lf 3342691)) (node (lf 47832447000599) (lf 12617908384) (lf 15906726059) (lf 136349106503696)) (node (lf 1319069) (lf 6241787981) (lf 13872528070710125199448) (lf 13825065027)) (node (lf 1417261) (lf 133605361361107) (lf 3440943) (lf 1417261))) (node (node (lf 5301739535) (lf 30239992635415) (lf 958565) (lf 3408241)) (node (lf 84626873552489231146975240) (lf 47834057990151) (lf 130307833036972) (lf 95667980976156)) (node (lf 1482925) (lf 43435743043599) (lf 7852630109) (lf 14362124374)) (node (lf 1360113478899417126) (lf 1761367) (lf 3391803) (lf 1360113478899417126)))) (node (node (node (lf 89070240874630) (lf 62125695639569) (lf 1794139) (lf 3490127)) (node (lf 6493974569610265067656) (lf 16711622839) (lf 66527500755017) (lf 3219847)) (node (lf 1286173) (lf 5436416009) (lf 1666395641519816786) (lf 15704342563)) (node (lf 6715398561535624495238) (lf 62127843385361) (lf 3547567) (lf 136354877866086))) (node (node (lf 22541666230281) (lf 3691405331) (lf 14832853197) (lf 3359067)) (node (lf 14161436819) (lf 4094074909) (lf 1117020816129196200) (lf 10939924496)) (node (lf 10551960966120767406094) (lf 120410416455883) (lf 8121131061) (lf 131953073193006)) (node (lf 3154485291) (lf 1728595) (lf 3522847) (lf 3154485291))) (node (node (lf 13624500363) (lf 93091568025198314593337364) (lf 1859683) (lf 3457383)) (node (lf 5838921751) (lf 680003) (lf 15772246187) (lf 11677319192)) (node (lf 417827) (lf 14027432139) (lf 16712106216) (lf 16107044931)) (node (lf 11879686315) (lf 133605092909203) (lf 3162419) (lf 11879686315))) (node (node (lf 3154239495) (lf 1396146124410372118) (lf 1612345848116297766) (lf 3539313)) (node (lf 1269787) (lf 127007486189767) (lf 13577380161132188991568) (lf 119857237147676)) (node (lf 56628003282983) (lf 12322848423038629232654) (lf 1711438234930348092) (lf 133055269191766)) (node (lf 97318524510375) (lf 12617996333166656897046) (lf 3522875) (lf 97318524510375)))) (node (node (node (lf 4764852231) (lf 132503030849705) (lf 12765570287405265141786) (lf 3244369)) (node (lf 3422724115) (lf 4094058523) (lf 108807751488355205353373736) (lf 3441021)) (node (lf 85837127663781805736280084) (lf 14027399305) (lf 16443662547) (lf 16241279011)) (node (lf 3825541159) (lf 14027448521) (lf 3375377) (lf 133057014022256))) (node (node (lf 1812062219) (lf 100617462112403) (lf 995415378645057692) (lf 3490139)) (node (lf 46731190542357) (lf 103915929829532) (lf 59930564976683) (lf 113259361976336)) (node (lf 1288081172219478030) (lf 120410416439435) (lf 134706483601589) (lf 113261912113206)) (node (lf 7181000715) (lf 50033618214931) (lf 3260709) (lf 7181000715))) (node (node (lf 24740957921293) (lf 12685090997) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 117657878806662) (lf 1679561) (lf 7315742797) (lf 14362001432)) (node (lf 1466531) (lf 15906513101) (lf 1990891) (lf 119860592590926)) (node (lf 15906250925) (lf 5973385299) (lf 3375413) (lf 15906250925))) (node (node (lf 113811198697611) (lf 101167352135846) (lf 128108608643239) (lf 3473779)) (node (lf 6107144219) (lf 127008023109831) (lf 132507057856721) (lf 133051376877596)) (node (lf 56628003266567) (lf 113813078204559) (lf 25636634718) (lf 128657491050586)) (node (lf 792729753094504590) (lf 14430126278) (lf 3195205) (lf 792729753094504590))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 66526426882133) (lf 3211591)) (node (lf 44533509398543) (lf 66524279136281) (lf 1044962122311188646) (lf 3375481)) (node (lf 221195) (lf 1035941177416278150) (lf 132506990739632) (lf 13825064995)) (node (lf 100617059377319) (lf 113813011087502) (lf 3187075) (lf 15704342629))) (node (node (lf 10134610055) (lf 11879653521) (lf 1810525) (lf 3342675)) (node (lf 5570256915) (lf 172627352436762) (lf 136904835915945) (lf 3441023)) (node (lf 2214813711) (lf 58829979639883) (lf 16309182643) (lf 11677491246)) (node (lf 12416524455) (lf 16174948557) (lf 3391773) (lf 12416524455))) (node (node (lf 9597722763) (lf 3825639475) (lf 778327) (lf 3228003)) (node (lf 1677910023) (lf 103366442483872) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 18143888220177) (lf 5436448843) (lf 2039929) (lf 131953610063926)) (node (lf 783720904639398026) (lf 120410953392339) (lf 3326247) (lf 783720904639398026))) (node (node (lf 25839664226311) (lf 1499191) (lf 827491) (lf 3309933)) (node (lf 31337759301641) (lf 47834058006599) (lf 132507057873101) (lf 16241279000)) (node (lf 1482915) (lf 44535523139655) (lf 8658002013) (lf 133054732320846)) (node (lf 1433647) (lf 16443416787) (lf 3522871) (lf 1433647)))) (node (node (node (lf 1204363) (lf 62125695688745) (lf 66526426865689) (lf 3342667)) (node (lf 82209907429036952849072136) (lf 12416639157) (lf 66528037642343) (lf 3473785)) (node (lf 85772310036618) (lf 7047028807) (lf 1990771) (lf 14631067738)) (node (lf 127005875364007) (lf 44535523123217) (lf 3449251) (lf 128658296356966))) (node (node (lf 13355901063) (lf 1466419) (lf 6241820701) (lf 3490135)) (node (lf 12013723795) (lf 499765) (lf 136904835670185) (lf 9663873040)) (node (lf 6375563279) (lf 99739700883462732043010058) (lf 7852679253) (lf 11677769774)) (node (lf 15637881001) (lf 132505178546321) (lf 3440927) (lf 15637881001))) (node (node (lf 11476787339) (lf 4094107701) (lf 1802400) (lf 3359079)) (node (lf 3691175955) (lf 12349472928) (lf 130307900137643) (lf 10469212184)) (node (lf 1319057) (lf 5436448781) (lf 13872528070710125199416) (lf 14362001475)) (node (lf 3020251149) (lf 120410819158163) (lf 3457327) (lf 3020251149))) (node (node (lf 43433863553039) (lf 1396146674501828646) (lf 1892455) (lf 3441009)) (node (lf 84628054144109948558278664) (lf 56630151012359) (lf 131957301805228) (lf 100066027552796)) (node (lf 98967590600866) (lf 12322848423588720623686) (lf 7315628093) (lf 126458199326806)) (node (lf 1360113478899417102) (lf 48934106587207) (lf 3440955) (lf 1360113478899417102)))) (node (node (node (lf 1105927) (lf 11879702701) (lf 12765570287955625001034) (lf 3539279)) (node (lf 7674638256168252850316) (lf 16711622837) (lf 66527500754985) (lf 3375485)) (node (lf 51131384569883) (lf 14027399367) (lf 1666395641519816754) (lf 15704809578)) (node (lf 8486285992611741450374) (lf 12396716465226540220488) (lf 3383707) (lf 131957099724906))) (node (node (lf 40133852274697) (lf 7717969971) (lf 14832853149) (lf 3391835)) (node (lf 1220629) (lf 4094009373) (lf 1117024664621220008) (lf 95667175669776)) (node (lf 1288081172622163990) (lf 113813212455051) (lf 112434528969722038816768052) (lf 133052584837166)) (node (lf 7181017131) (lf 50033618231379) (lf 3178789) (lf 7181017131))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 63229100089443) (lf 3539303)) (node (lf 118209782145171) (lf 811075) (lf 1062978719843958954) (lf 12214255640)) (node (lf 811043) (lf 14832738507) (lf 136905574121656) (lf 16241279043)) (node (lf 12684992683) (lf 981902380739747986) (lf 3277107) (lf 12684992683))) (node (node (lf 5301723143) (lf 101717107957911) (lf 1612345848116068390) (lf 3359091)) (node (lf 1946378259) (lf 113812943986823) (lf 13577380161132188991536) (lf 126454307012636)) (node (lf 56628540153895) (lf 114912858300615) (lf 1711438234393477180) (lf 136353804124246)) (node (lf 97318524510351) (lf 12617996333166656798742) (lf 3350935) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 11879702673) (lf 121510733439179) (lf 3162451)) (node (lf 5570207763) (lf 4093992987) (lf 136905372803303) (lf 3539325)) (node (lf 85837127663781805736280076) (lf 15638012041) (lf 16443662515) (lf 16241680498)) (node (lf 7046766631) (lf 132505178595529) (lf 3457297) (lf 136355548954736))) (node (node (lf 5033287691) (lf 133602945179827) (lf 6376087639) (lf 3539291)) (node (lf 98966516703378) (lf 12685090993) (lf 58830516477995) (lf 117657408552976)) (node (lf 1318945) (lf 129206509461643) (lf 136905641074869) (lf 117659958689846)) (node (lf 96218878664843) (lf 63228026183699) (lf 3309861) (lf 96218878664843))) (node (node (lf 918820095555379338) (lf 12416622741) (lf 133606435250403) (lf 3441003)) (node (lf 117659959222418) (lf 1745097) (lf 7315742765) (lf 14630469656)) (node (lf 1859747) (lf 14027432077) (lf 1990875) (lf 13825253454)) (node (lf 12684992653) (lf 6241820755) (lf 3408183) (lf 12684992653))) (node (node (lf 783705509597364358) (lf 101167352135830) (lf 128108608413863) (lf 3539315)) (node (lf 50029725442067) (lf 118211393151111) (lf 132507057856689) (lf 136349911810076)) (node (lf 56628540137479) (lf 114363102478534) (lf 1056889) (lf 131956025983066)) (node (lf 96768768688294) (lf 118211594469526) (lf 3227973) (lf 96768768688294))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 48934106603545) (lf 3342663)) (node (lf 44531361882121) (lf 66524279119897) (lf 127558852591782) (lf 3408249)) (node (lf 745499) (lf 1035945575462789254) (lf 132506990543024) (lf 13825761358)) (node (lf 127005338443943) (lf 1712209) (lf 3293443) (lf 16107044965))) (node (node (lf 11208351879) (lf 16174686377) (lf 6241869909) (lf 3408215)) (node (lf 5570453523) (lf 172626681348122) (lf 136905372803273) (lf 3473791)) (node (lf 6375612443) (lf 50033081278475) (lf 1099011914909499570) (lf 113261375242286)) (node (lf 15637749927) (lf 14027432081) (lf 3522845) (lf 15637749927))) (node (node (lf 10403029131) (lf 4094074931) (lf 778319) (lf 3260771)) (node (lf 3691192343) (lf 12617973936) (lf 15906726115) (lf 131951059927056)) (node (lf 10805813393) (lf 6241755211) (lf 66528306077785) (lf 133053121708086)) (node (lf 1053937981860438178) (lf 133605092925651) (lf 3359023) (lf 1053937981860438178))) (node (node (lf 43431850270727) (lf 31339772796967) (lf 860261) (lf 3285391)) (node (lf 48929945346057) (lf 56630151028807) (lf 132507057873069) (lf 16643981336)) (node (lf 1417385) (lf 44535523139599) (lf 8658001981) (lf 136353267253326)) (node (lf 26941189349415) (lf 16443482325) (lf 3211577) (lf 26941189349415)))) (node (node (node (lf 1335435) (lf 62125695688721) (lf 66526426767385) (lf 3408207)) (node (lf 97317584773263) (lf 136901614297269) (lf 62129454243913) (lf 3539321)) (node (lf 119857237680274) (lf 5973352521) (lf 64329148555347) (lf 15435874339)) (node (lf 127005338427527) (lf 62127843434513) (lf 3482023) (lf 131956831289446))) (node (node (lf 13356032135) (lf 3691421747) (lf 6241755165) (lf 3539287)) (node (lf 14161207443) (lf 499757) (lf 1117024664621465768) (lf 85771570872336)) (node (lf 6375530511) (lf 99740291179273090748661770) (lf 7852679221) (lf 126455514972206)) (node (lf 15637749897) (lf 16174948497) (lf 3473695) (lf 15637749897))) (node (node (lf 13624270987) (lf 7852204085) (lf 14765654176) (lf 3408231)) (node (lf 5838659603) (lf 581699) (lf 15772442827) (lf 286744)) (node (lf 319523) (lf 7315628109) (lf 13872528070710125068344) (lf 15435874371)) (node (lf 7315234859) (lf 133605361377491) (lf 3506479) (lf 7315234859))) (node (node (lf 3154239499) (lf 1396146674501828630) (lf 57731273482279) (lf 3457393)) (node (lf 84628054252200188107210772) (lf 98530627489893313900199942) (lf 1974385) (lf 113260167282716)) (node (lf 1368103) (lf 12322848423588720623630) (lf 1711438234930479196) (lf 128657222615126)) (node (lf 1360113478899384334) (lf 48934106488855) (lf 3473723) (lf 1360113478899384334)))) (node (node (node (lf 1543626759) (lf 132503030849709) (lf 12765570287955625000986) (lf 3178833)) (node (lf 7674638256168252833928) (lf 16711622825) (lf 66528037642313) (lf 3391869)) (node (lf 85835946946058649289785356) (lf 15638012103) (lf 1666395641519685682) (lf 16107044899)) (node (lf 8486322021408760414342) (lf 14027448525) (lf 3424519) (lf 133056611369066))) (node (node (lf 109962438189190) (lf 7717937171) (lf 14832803997) (lf 3440987)) (node (lf 15944596496403) (lf 12685058205) (lf 1925227) (lf 100065222246416)) (node (lf 1288081172622163982) (lf 129206375243915) (lf 136905641320661) (lf 136351119769646)) (node (lf 3154468875) (lf 63228026200147) (lf 3195173) (lf 3154468875))) (node (node (lf 1155085) (lf 12685058227) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 118209782145159) (lf 696393) (lf 1941613) (lf 548888)) (node (lf 1368227) (lf 15906480331) (lf 16712106168) (lf 16643981379)) (node (lf 15906218155) (lf 1089990970819895442) (lf 3309875) (lf 15906218155))) (node (node (lf 5301985295) (lf 101717107859607) (lf 1612345298024710182) (lf 3391859)) (node (lf 1946378251) (lf 127008023060679) (lf 13577380161132188794928) (lf 128653330300956)) (node (lf 30239724199943) (lf 114912858300559) (lf 1711431637323710524) (lf 14630559834)) (node (lf 97318524477583) (lf 12617996332616565440534) (lf 3547567) (lf 97318524477583)))) (node (node (node (lf 4765048839) (lf 16174686383) (lf 14832853203) (lf 3227987)) (node (lf 3422740499) (lf 3422904347) (lf 132506789404873) (lf 3359103)) (node (lf 6936696433977169445004) (lf 1663051) (lf 134706483585203) (lf 16643981347)) (node (lf 3825606697) (lf 16174948559) (lf 3522833) (lf 136355683172466))) (node (node (lf 2885902347) (lf 819754100241744018) (lf 6376087631) (lf 3318163)) (node (lf 116560313360530) (lf 12685090977) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 2214830105) (lf 981897982156300426) (lf 136355885498548) (lf 119858981978166)) (node (lf 129204361732267) (lf 102157552558725185994768402) (lf 3326245) (lf 129204361732267))) (node (node (lf 918828891648401546) (lf 16443187381) (lf 128658297348258) (lf 3457387)) (node (lf 117659959222406) (lf 1745101) (lf 7584194637) (lf 15435874328)) (node (lf 368681) (lf 15906611405) (lf 1925339) (lf 126457662455886)) (node (lf 15906349229) (lf 5704933397) (lf 3424567) (lf 15906349229))) (node (node (lf 927820697673220230) (lf 101167352037526) (lf 127008828350631) (lf 3309941)) (node (lf 6107144219) (lf 127007486173319) (lf 132507057660081) (lf 11677319203)) (node (lf 88858040197222780681601030) (lf 936862535504150670) (lf 1056881) (lf 133055537627226)) (node (lf 792729753094504590) (lf 14430126230) (lf 3260741) (lf 792729753094504590))))) (node (node (node (node (lf 1204359) (lf 62125695688749) (lf 48934106505241) (lf 3162443)) (node (lf 82208726765350394861289480) (lf 66524279021593) (lf 127008761233574) (lf 3424633)) (node (lf 6107127827) (lf 1646665) (lf 132506722107568) (lf 14362001443)) (node (lf 127005875314855) (lf 62127843434573) (lf 3326211) (lf 16241279077))) (node (node (lf 13355835527) (lf 16174686353) (lf 51133398229021) (lf 3424599)) (node (lf 12013707411) (lf 1548349) (lf 136905372803241) (lf 3506559)) (node (lf 2214780943) (lf 58829174300683) (lf 2007157) (lf 117659421818926)) (node (lf 12416589993) (lf 16174948553) (lf 3359007) (lf 12416589993))) (node (node (lf 11476770955) (lf 3557187605) (lf 14832771233) (lf 3309923)) (node (lf 5838675991) (lf 12617973920) (lf 15906726091) (lf 133050571571216)) (node (lf 10805813393) (lf 7315497035) (lf 66528306077753) (lf 136351656640566)) (node (lf 1053936882281627786) (lf 118211795902611) (lf 3408175) (lf 1053936882281627786))) (node (node (lf 3154255887) (lf 31339772698647) (lf 893029) (lf 3375473)) (node (lf 48932092846103) (lf 56630687948871) (lf 132507057627309) (lf 10940022812)) (node (lf 1482921) (lf 44535523106831) (lf 8657805373) (lf 119861129461846)) (node (lf 25841409253391) (lf 1098999269653364884) (lf 3359035) (lf 25841409253391)))) (node (node (node (lf 1335443) (lf 62125695672337) (lf 12691900403601495457864) (lf 3457359)) (node (lf 114909770817679) (lf 12416639145) (lf 62129454243881) (lf 3187075)) (node (lf 119857237680266) (lf 7047094345) (lf 64329148424243) (lf 15436374118)) (node (lf 127005875298439) (lf 62127843418129) (lf 3514795) (lf 133056342933606))) (node (node (lf 13745036271623) (lf 7717953587) (lf 14832853205) (lf 3277145)) (node (lf 12013756563) (lf 499741) (lf 1080992019110232232) (lf 9663963152)) (node (lf 1288047087359016974) (lf 99740291233316286277107722) (lf 8121131093) (lf 128654538260526)) (node (lf 1400875) (lf 8855378520966094717072) (lf 3490079) (lf 1400875))) (node (node (lf 11476885643) (lf 7852171285) (lf 1704096) (lf 3424615)) (node (lf 3691175943) (lf 614467) (lf 15772442795) (lf 1335320)) (node (lf 352291) (lf 7315496973) (lf 13872528070709319761976) (lf 15704342595)) (node (lf 4094042157) (lf 120410953375891) (lf 3522863) (lf 4094042157))) (node (node (lf 5301723147) (lf 1396146674501730326) (lf 1612345848116297798) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 118211393167559) (lf 62129722695729) (lf 117658213859356)) (node (lf 30239724216359) (lf 12322848423588720590862) (lf 1711438234930479164) (lf 131955757547606)) (node (lf 1360112928808026126) (lf 12617996333166656897094) (lf 3506491) (lf 1360112928808026126)))) (node (node (node (lf 2617368583) (lf 11879702697) (lf 12765570287955624935450) (lf 3211601)) (node (lf 1204243) (lf 1116994424628740264) (lf 66528037642281) (lf 3416479)) (node (lf 85837127537679366701088780) (lf 15638077641) (lf 1666395090623021106) (lf 16107462768)) (node (lf 3288670247) (lf 132505178595533) (lf 3391755) (lf 136355146301546))) (node (node (lf 1138699) (lf 92487031301390908245950482) (lf 14832738461) (lf 3473755)) (node (lf 29139004497941) (lf 12684992669) (lf 59930565173323) (lf 9664225296)) (node (lf 1288081172622131214) (lf 129207314800843) (lf 136905641320629) (lf 12214362166)) (node (lf 7181033515) (lf 63228026216531) (lf 3227941) (lf 7181033515))) (node (node (lf 15944059559947) (lf 16443154611) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 100065692762246) (lf 11953940565911115726914) (lf 7584194667) (lf 13825064984)) (node (lf 1400995) (lf 14832771277) (lf 16712007864) (lf 117661569302606)) (node (lf 12685025453) (lf 1744981) (lf 3326259) (lf 12685025453))) (node (node (lf 113809185431691) (lf 100617327796375) (lf 128108608643271) (lf 3424627)) (node (lf 237595) (lf 118210990497927) (lf 13577380161131920359472) (lf 131951865233436)) (node (lf 56628540203047) (lf 114912858267791) (lf 1056863) (lf 126458467762266)) (node (lf 96218744414351) (lf 118211661586583) (lf 3178821) (lf 96218744414351)))) (node (node (node (lf 79187223900077411688054791) (lf 11879686289) (lf 14832853195) (lf 3277139)) (node (lf 5570224147) (lf 172627352502314) (lf 132506789404841) (lf 3383707)) (node (lf 8117414157133615939732) (lf 50033081294923) (lf 16309313747) (lf 16644333688)) (node (lf 7046832169) (lf 14027448465) (lf 3375385) (lf 7046832169))) (node (node (lf 5033385995) (lf 1089970077883973778) (lf 778331) (lf 3514795)) (node (lf 1237015) (lf 12685025441) (lf 1630362445917470762) (lf 9664503824)) (node (lf 2214830097) (lf 1053955576194228362) (lf 134706416484532) (lf 126456051843126)) (node (lf 129204227498123) (lf 102158438002440724053245970) (lf 3211559) (lf 129204227498123))) (node (node (lf 1171471) (lf 16443220149) (lf 133056343859362) (lf 3539307)) (node (lf 48929945346069) (lf 14228750536) (lf 7584194605) (lf 15704342552)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 16242262234) (lf 128656685744206)) (node (lf 15906218125) (lf 7852499029) (lf 3473719) (lf 15906218125))) (node (node (lf 927837190414786698) (lf 100617260679318) (lf 127558852821190) (lf 3342709)) (node (lf 221203) (lf 127008023044231) (lf 132506789224625) (lf 11678277678)) (node (lf 88859811084653856798556166) (lf 114363102478478) (lf 8658034801) (lf 136354072559706)) (node (lf 96768768688270) (lf 14430027926) (lf 3293509) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ba3cfc3cd07f1 0x11c23d0c2cd05a6 0xdfa3d1c14d02a6 0x7aa3d2c3830626) (w 0x1a7c32547a780ce 0x1eae34f85a68f53 0x193c3d6c6890b91 0x1ec608281328f5f)) (q (w 0x16aa3d9c04b00f5 0x1a1a3dac64f0d12 0x116c23f46878d12 0x171634f85c48f6f) (w 0x15223dcc7ab0d05 0x4143bb47bb8916 0x164c34e85788f7b 0x1f0634f869c8f7f))) (q (q (w 0x19422f3c69f0bcd 0x1f1623a87c38b1a 0x15e43e0c7c10d05 0x12ca3e4c7bb0f8f) (w 0x8c1c047cb834a 0x1f3e34f86668f9b 0x15e427b869d8d3a 0x16c62c885b08fa3)) (q (w 0x5dc0f447d3826a 0x17162e286668fab 0x1a9c2bc47d783d2 0x1f6e2d7858f0fb3) (w 0x1f762e5866f0b59 0x4d23efc0bf04f5 0x6dc0f547e1820a 0x1f961cf83808fc7)))) (q (q (q (w 0x8dc2d9868f0ba1 0x11ec25845d182be 0x9742a047e7862a 0x14c4155856e8fd3) (w 0xd6428147eb8af6 0x125c27947ed8a0e 0xc4c1ff47ef8416 0x192e3e7864a8fe3)) (q (w 0x122c23987cf89e2 0x4d23f9c57b09ae 0x94c11e47f58fba 0x1fde24d8502847b) (w 0x12023fcc39d0a01 0xe7422747fb8316 0x1ffe38480108ffb 0x183a2c9c5930d25))) (q (q (w 0x89416548018cde 0x20161d3844e9007 0x1734308c63f0c21 0x162e2c585dc900f) (w 0x18c22d3c5930b4d 0x163c2f746318d3e 0x202e34b85e89013 0x202431c480d8b52)) (q (w 0x1c2e38580109013 0xae2318c6310d25 0x203e16382cb03ae 0xb5c408c5890c01) (w 0xe6416f48138b7a 0x205e17c837a902b 0x15e240ac4311029 0x76416446a38d46))))) (q (q (q (q (w 0x8740c581fa9033 0x20762c685ca9037 0x436087800b0219 0x1d5a087c39505bd) (w 0x178240fc4450886 0x16bc13788218b1e 0x189e34486269047 0x209e1f988258b56)) (q (w 0x19c2414c58b0b55 0x9c2415c4f70b22 0x20b611985af1042 0x1a92380c7010021) (w 0x20be2bc85cb0cde 0x16442e7483183da 0x6ee0dd81fe9067 0x1a5241ac2130591))) (q (q (w 0x163c2d748378d2e 0x20ee0d2816a9073 0x4c241ec21302d5 0x163c2e64131904e) (w 0x5aa2c7c5af03da 0x17dc16b47098e12 0x57c2c485bc907f 0x16f610b883c8b13)) (q (w 0x15542ab85371075 0xf3c1fe483b82aa 0x5540ac827e907b 0x210e10e82c49083) (w 0xa84422c80b0bb5 0x18ca424c271108f 0x1896312884b8d2e 0xbe41c0484d882a)))) (q (q (q (w 0x1e6c10e8734909f 0x16b2428c57d0af6 0x21561b788539002 0x215e3b7849b0ed5) (w 0xb222eec7ad0bb9 0x15f437047ad8442 0x5540ac827890b3 0x16342d6813690b7)) (q (w 0x110c39345cb8b96 0xdec026807a90bb 0x95413c485f8702 0x218e413813690c3) (w 0xd4c218810d00a5 0x62c43085bc90cb 0x111439245bd90b6 0x110c21f876690b7))) (q (q (w 0x219e0c5820290c3 0x21a63c783b70eed 0x85428281d503f5 0x10fc3bf486b873a) (w 0x21be245847290db 0x1dca438c4450ec9 0x1bfc00848738886 0x210642080108dff)) (q (w 0x7b2382c7050021 0xf1c1fe45cb8b96 0x64e0aa819290eb 0x141428183170961) (w 0x95c28d823e90ef 0x60c10b820090f3 0x21f607b86f290f7 0x16bc353c63f0d4d)))))) (q (q (q (q (q (w 0x21fe3ed81368b5f 0x13aa336c58d0cd9 0x1a7c32b488186b2 0xa8a441c6830caf) (w 0xa5a442c2af036e 0x19da443c16502d2 0xd441a046778d12 0x19ca444c3810706)) (q (w 0xd64274469f8d3e 0x6ac445c5070a06 0x1cf40bb8776911b 0x224632b8692911f) (w 0x176a449c69f0ccd 0x164c33948958d2e 0x19ce12c82b88b27 0x1a1244bc6830a9d))) (q (q (w 0x152c2b68685906e 0x226e2ee81ee9133 0x16cc44ec68f0b01 0x19d244fc15f0006) (w 0x81428248a18d2e 0x160c2c080029147 0x160e18983048b03 0x1452452c8370cd1)) (q (w 0x211413848a78a52 0x160c1bf48a9853e 0x7440e345838706 0x22b634b85c69157) (w 0xae416248af8bd2 0x59c459c2251163 0x6dc39a48b582ca 0x22e61cd82de916f)))) (q (q (q (w 0x17c245dc2330549 0x14a42b845918b22 0x22f615786f08be3 0x117a45fc2af0ae1) (w 0x179c349445f82b6 0x16362c685de9183 0x80a44bc48b112d 0x1b5a461c16d035e)) (q (w 0xa0c36c48c58506 0x23261198516918f 0x197233ac8ad0ce9 0x23362f688cb8cde) (w 0x233e0e981d703fd 0x1942468c1a103fd 0x8cc150458d8b1a 0x234e0db84c08ca3))) (q (q (w 0x6dc26088cd0545 0x235e34b865891ab 0x233615188cd097d 0xb1246cc2c10a0d) (w 0xe6c1c048db851e 0x237e2c8829e91bb 0x120a2e2c5c503d5 0x22b432c48e182da)) (q (w 0x22b626a85008cb3 0x181a30dc68f0c35 0x10bc40a46078d1e 0x238e225844f102b) (w 0x13d2472c39d0891 0x135c2b948e7840a 0x23ae115827a91d3 0xffa476c2ef07fd))))) (q (q (q (q (w 0xb7c1f0844906e6 0x13d2477c8ed07fa 0x1a2432748f189ae 0x64c0d1827a8c9f) (w 0x23d617c838291e7 0xb7a47bc2ef05bd 0x34c1fe48f98862 0x23f6177837a91f7)) (q (w 0x140428281a90961 0x9bc2ee81e891ff 0x24061ce85048bbb 0xfea44ac8950c65) (w 0xf8416f43fb8836 0x155c12e853e9207 0x10bc47c49058aa2 0x241e204854c91f3))) (q (q (w 0x9ba422c84504d9 0x155a2c6c4730b1a 0x6ac25749098912 0x11ca485c5510aaa) (w 0x24362bb84f70c96 0x43a487c1a90aad 0x77440c410f8732 0xe741bd48199102)) (q (w 0x173e41585ce9223 0x42415c8f304fd 0x8cc42246cf8d9e 0x96416448459176) (w 0x22742fb48bb8596 0xbc2fbc2d70006 0x3bc05c80b50066 0x227a44ec14301da)))) (q (q (q (w 0x1502479c22d0462 0xf84225491384be 0xb7a48bc3fd122b 0x6dc4664919874e) (w 0x113c1ab844a9237 0x247e14782c6923b 0xb1a409c81302bd 0x1bba490c2cb03ae)) (q (w 0x1ca2491c76701fa 0x15ca492c7270876 0x249e2bb84d70852 0x1ad219bc33706f5) (w 0x7fa494c72100ce 0x31c099492b8436 0xabc151492d8886 0x24c623e845e925f))) (q (q (w 0x1532499c6970b51 0x14a43e0c5790f82 0x24de42586a0926b 0x9b249cc5790826) (w 0xedc1198415112a 0xc7c19285f6912b 0x24ee40682a2863f 0x4da49ec0f7125a)) (q (w 0xeba49fc26d1052 0xb6c224844b028e 0xd74274494185ba 0x251626b84bc9287) (w 0x18ca4a3c49b0a0d 0x105c3d886339266 0xecc2fb4933820a 0xe8c48c45f78772))))))) (q (q (q (q (q (q (w 0xc8c07c84169233 0x14040ec89429293 0x19bc31b494b8a0e 0x15641ea465d8cba) (w 0x3dc099494d8aba 0x1aac09f86ca929f 0x24c010803492a3 0xbe42004021812a)) (q (w 0x2346468820292a7 0x25561c0802510bd 0x16be2bc85af0269 0xcb42c385f30c15) (w 0x2084315460b8006 0x20a6414826c9043 0x209409b49578266 0x209c099495987e2))) (q (q (w 0x256e3ed8132904f 0x9ea4aec1a10325 0x1a9c315495f81b2 0x1ec2353c3f30af2) (w 0x1a842bc49618fb6 0x1a5434b86a092c7 0x15b4350c5790d2b 0x180630082d692cb)) (q (w 0x11224b3c4090da1 0x1f3c2374969870a 0x25ae27c85508f9f 0x1a9a315c63f0c55) (w 0x1a542b946a781a2 0x164435446958af2 0x178a4b6c579054a 0x9b435485e38bea)))) (q (q (q (w 0xabc374496f8af2 0xfe401583fc92e3 0xdfc013837a92e7 0x25de140854a92eb) (w 0xb2a4bcc2af0541 0x1a942bc497b8502 0x25d24bec66f0d4b 0x178c138497f873a)) (q (w 0x25cc18183f89303 0xdec4ba83049307 0x261e1fe8726930b 0x9e413d80290325) (w 0x262e1f1890a9313 0x11224c6c0d10265 0xb7a1acc35d06b2 0x1a742bc498b9316))) (q (q (w 0x263e245846e8d3b 0x9e24c8c62707e1 0x68c2ab4993851e 0xb5a4cac4a30902) (w 0xb418045fb8bf6 0x121a4cbc47f0902 0x1f2c24342fd85fa 0x1a5c4b147cb88fe)) (q (w 0x266615185e98bd2 0x26124cdc49b0aa1 0x414152499d863a 0x26860d284ae933f) (w 0xe3422681470d65 0x41420b49a3870a 0x17fe2ff82d6934b 0x170e16b88110b85))))) (q (q (q (q (w 0x11bc23a819b0931 0x126631f86388337 0x259c39687c90e61 0x18fe1ce88fe8c73) (w 0xb12408c5e90541 0x25f43074967854e 0x10524bec36b0c1f 0x3f449bc579126e)) (q (w 0x26a60d7892e934f 0xfe24d5c2e706d5 0x1a443f49ad85f2 0x26c60348134935f) (w 0x215409a49b381f2 0x1a435949b580d2 0x26e61488554936f 0x8fa22ec15b08b9))) (q (q (w 0x5540c8423f82b2 0x11860ad84608323 0x7120e1c1570385 0x55c0e341c582ae) (w 0x6560aa8194838f 0x21e211ec1590479 0x55c455487982b2 0x244e1f289129157)) (q (w 0xcba3ddc57f0f75 0xb3c196432f859e 0xcae167832a865b 0x8da299c4690a65) (w 0x5340be423782a2 0x138623384e082fb 0xef21e0c2d10781 0xb441df43bd85a2)))) (q (q (q (w 0x6060a68180877f 0xbb20bfc14d02fd 0x54c22b42ed859a 0x11560a9845488af) (w 0x1ec222cc15308b1 0x15fc3f747b1887e 0x17460a885d08fdf 0x25022dec2bb0b79)) (q (w 0xb3c3054941886a 0x219621b88648c17 0x17da18fc2cf063d 0x11144da45f785a2) (w 0x26ee0a087b0936b 0xa2c2c5850005 0x165400f40038b0e 0x1062cb8040803f))) (q (q (w 0x57a2c3c5b302bd 0x16dc0af45958b6a 0x16ce2dc815e8b2f 0x9420afc5bb02bd) (w 0x17e416b42518bb2 0xb5e2fe82d68b6b 0x168a2bcc6a90af1 0x1a5c02045a38d2e)) (q (w 0x168634485a08083 0x166a00fc689003d 0x17d42ce459b8cde 0x16962fa85a48b3b) (w 0x16522dbc68f0c81 0x1a442da45958d22 0x16e634086428b6b 0x165a2ddc6810c39)))))) (q (q (q (q (q (w 0x1a042fd45978d02 0x17d633286448bb3 0x16ca2fcc6650cc1 0x199416b45b38cca) (w 0x17ee31e862085af 0x17fa2c2c63d0b09 0x17cc2eb45fd8c7a 0xe2f980028baf)) (q (w 0x420aac1550021 0x56c008416382c6 0x55e0ab801082b7 0x420acc1590021) (w 0x1c3c008416182c2 0x17fe38d80108be7 0x4230ec7170021 0x1c7c00846218dce))) (q (q (w 0x190638980108c7b 0x5aa008c6b10021 0x340b540098012 0x3e007816a801b) (w 0x11520b5c2d308ad 0xb4c22c445585a6 0x5ae231816a88af 0x115a22ac46308a9)) (q (w 0x6943f3445788c6 0x190e221898c88b3 0x2192322c43f1265 0x4f449e435f86be) (w 0x199622186a68cc3 0x1122337c43b1129 0xc8c4d5468186a6 0x13c2347c7250d13)))) (q (q (q (w 0x1564397848b09ae 0x1cc44c587350d23 0x1a9e425860c8d2f 0x1ba407e82af1021) (w 0x24b2354c22b086a 0x25a434846b181fa 0xe141ce868e8dcf 0x59425885068d1f)) (q (w 0x23fc387c4e903b2 0x1b9c398868f0e27 0x1aa435288010cda 0x1cbc39482df0e6a) (w 0x1cb439389250ab2 0x1b9e07e89788d53 0x1a3c22484350dd2 0x1a944b188011016))) (q (q (w 0x1c9c49286a91216 0x1cbc39482df0e5a 0x18fa354c22b0ab2 0x249c2b9873109aa) (w 0x202c2f389630d26 0x1ba407e82af0542 0x26ea31fc423086a 0x1b4434886710b62)) (q (w 0xe141cf87310d66 0x1cd431f844911ca 0x8ac39685590e5e 0x9cc11e463f817e) (w 0x2ac31f85550e2f 0xb7c35483fd1306 0x156422e85250e52 0xabc423826c8c7f))))) (q (q (q (q (w 0x1c9c37480c901fa 0x2ac1f383fd086a 0x1c8411e86d1014e 0x1cd42aa82910502) (w 0x1494115863f0af6 0x156439482df08ba 0x20043478638814f 0x1ca439389250d4a)) (q (w 0x18e6224857b0e5a 0x199c31fc43f0f7d 0x1cc424584d709e2 0xe1431c898311ca) (w 0xf9439a84490af6 0x1cb405385270a6a 0x1564397872905be 0x19b43478696814f))) (q (q (w 0x156439786a51002 0x1cb416f83c50e4e 0x5243744639870a 0x212c20984290d2f) (w 0x1a3c392860d0646 0x15ec39a898b11ca 0x1cb4224844b0c72 0xec42ac872f0e52)) (q (w 0xf14492872707c2 0x29e2ad82df014e 0x18e6006800902b1 0x4ec36881051259) (w 0xe8c34887308d1f 0x1a3c2268691870a 0x202c37386e9086e 0x1f644b1866d1072)))) (q (q (q (w 0x1ca439389250d4a 0x17c21f887e8d53 0xe5409d833306fe 0x247405f80ab0dfe) (w 0x1aa41fe89731306 0x29c22e85250456 0x1aa639685590e52 0x10dc20a80fd0dd1)) (q (w 0x1a44224871b8846 0x1a943ec866d0932 0x1aa421f83b10e6a 0x1ca4053872d0e6a) (w 0xd7416085048d23 0x242c2aa83a30892 0x1a4405386a9923a 0x1c7e42589628d23))) (q (q (w 0x14123f3c3231271 0x1aa439a484786ba 0x1a4605386910af6 0x204a354c30d1025) (w 0x1a22432c4910926 0x260c21e87270c1e 0x11241c283950e4a 0xefc2fd85d48c1f)) (q (w 0x18fc34945d5846e 0x10dc37482af0ae2 0x1cb430787290846 0x15643978729014e) (w 0x15c22fdc6910a4e 0x2b4415460f92e2 0x14642fd463f800e 0x1a7427a45fb8d22)))))))) (q (q (q (q (q (q (q (w 0x225614d84c08d13 0x261a493c57b0e69 0x15dc4a7892d017e 0x105c25c85749267) (w 0x202c42588370546 0x4ec49986d09273 0xabc49c85a9123a 0x108c21b86e901fa)) (q (w 0x11242bb85270e5e 0x15642be87310746 0x18cc09a40a7814e 0x17ec28c80a69267) (w 0x1cc2053c7290d22 0x1a461d185fb8afa 0x2612053c55b014d 0x178c13643318662))) (q (q (w 0x25e64298134927b 0x1a407c898786e2 0x52c0a486b30dd2 0x1341a0498b8276) (w 0x26ae1c0837b131b 0x13a24dec9ad0e49 0x26fe280850703b2 0x1cc44a288cb0d49)) (q (w 0xb844be49c18e5e 0xf1449249c387f2 0x1c7c20b43c98792 0x10d4374871f81fa) (w 0x105a4e2c3230846 0x10a407e85730c62 0xb843e549c7855e 0x2704308845106d6)))) (q (q (q (w 0x31c32249c98fb2 0x1ba436884291397 0x1a3a4e6c13b0292 0x273e39387d91072) (w 0x270a4e8c5351335 0x112c1c289cf078a 0xadc16449c38892 0xeb44db836c939f)) (q (w 0x27144e149b7870a 0x156439787250646 0x270e2ad872905be 0x1a5639884d70d29) (w 0x20424e2c72f055e 0x11dc29289d38456 0x27141ce8911137e 0xf841f28423063a))) (q (q (w 0x10d437480fd055e 0xe744e6844e93ab 0x27544e384d70e62 0xf8437489ad0e4e) (w 0x15ca4eac72f086a 0x10a407e892d0b4e 0x52437486d1055e 0xf144d645a78276)) (q (w 0x135c2d3872713af 0x275422588e50e62 0x29c2ac89c30e5e 0x270e2ad872905be) (w 0xf24492843d1379 0x29c2ad87291386 0x1a7427843c985be 0x249621489488d3b))))) (q (q (q (q (w 0x11324dec9a30dd1 0x22942b749c3828e 0xc8c40b872493ab 0x2437f49d9863a) (w 0x121237fc00d001e 0x277624489db82da 0xc8c308806906d9 0xe5435987250fb2)) (q (w 0x277e3978385074a 0x1a41c6897906d9 0x1a5634a872e92f3 0x19824f0c91d0791) (w 0x276439385a70972 0x1c922d3c6d1055e 0x18ec40b85b11362 0x169c4e684170e4e))) (q (q (w 0x278409d814b0d66 0x10dc1ab86e901fa 0xf24053842306a6 0x25e22d3c5590e5e) (w 0x27224e6c1050282 0xe8c1ca87250646 0x1cbc1e480a7070a 0x169e2d384490ab2)) (q (w 0x27262ac89df0791 0x1a544ecc49b1295 0x108c21b86e9055e 0x15642d389c90892) (w 0x26421e4c3c9014e 0x259a2d3c5ab0812 0x135c34449678502 0x26461d883f08d13)))) (q (q (q (w 0x24b24e4c1a104f1 0x156c39449df8fb6 0x1ca21e4c3c913c3 0xbfc20049e3887e) (w 0xf242ad89e293cb 0x1cc44e887348793 0x29c16f857d0af6 0x276439a49e78792)) (q (w 0x15642be87310af6 0xf244f38691014e 0xf244f386910892 0x81415382c88793) (w 0x194175836e8d23 0xeee1dd831e80cb 0x27a621e8415082e 0xfc2318c6310829))) (q (q (w 0x102406384150c4a 0xa0416349eb876e 0xa4c14a86fe93db 0x24b4319841493df) (w 0x27c609d86d101f2 0x15c24bdc20512f5 0x27ce15780fd0c62 0x10524fac2830a95)) (q (w 0x27de2b886e70a1e 0x258c349880b1096 0x27e607e82af0f7e 0x27ee37483c90e66) (w 0xb044fec4e50a09 0x108c4fd49ff93de 0xb7c2178729086a 0xb7c2178729087e)))))) (q (q (q (q (q (w 0x255e119895693f7 0x28061fe80bf12b5 0x169a501c0bf07fd 0x1b441db868f018e) (w 0x281601281548b4f 0xc7a3efc22b0fbd 0x1442503c2e905c6 0x2562504c4510a4e)) (q (w 0x256620480c70282 0x198e27085fd0cc5 0x2512505c0690b5d 0x14a422987bb1106) (w 0x28361e189829107 0x4c617380690261 0x26c24acc06912b1 0xeb435989b710a6))) (q (q (w 0x31c09e895a936f 0x28461c2844c941f 0x25f2509c1411259 0x3e4500497d8646) (w 0x1c9c09d81490dd2 0x22fa2d3c44b0b4e 0x3e429484290c62 0x22fe0a486e90c63)) (q (w 0x22fa1a3c3470c15 0x1ccc39a85a70762 0x169e4fd844b0792 0x1acc37480f71361) (w 0x182e09d814b0292 0x28062bc88bf8b62 0x1a4c0a489710add 0x239439884d70f7e)))) (q (q (q (w 0x1cbc2948a010e4a 0x112c2d387290aba 0xf24399873513f6 0x25c621489f28b4f) (w 0x137e26f84dd1025 0x151c165820509ed 0x75c11445478502 0x153a4f9c2cb058e)) (q (w 0x152433386830a8e 0x3dc50745478d06 0x28564f185a6941f 0x135c24584530f9d) (w 0x23944d687310e5a 0xf0c1fc82e110b6 0x1cbc224838510ba 0x1cd42d38a150aba))) (q (q (w 0x27ec16f83c90e66 0x2856063887e8b4f 0x27e250bc3b107f9 0x286637489f98852) (w 0x27ec2258a010e49 0xa0429385549437 0x287e13a83fc943b 0x27da50cc1491431)) (q (w 0x25ba4fbc42901fa 0x1b4439080c50466 0x1cca510c2810522 0x27ec22583c91432) (w 0x149c4ea84f09433 0x155c2aa82af0912 0x135c0a48a210dd2 0x1cbc50d88e50e62))))) (q (q (q (q (w 0xe1450c87290aba 0xf24399844b0892 0x155a4eac5a713f6 0x122406b8a198522) (w 0x114c21087cf0152 0x25cc39682e106e6 0xf0c4d683f907fa 0x1574397885d09ae)) (q (w 0x23943988449070a 0x169c4ea885b13c6 0xf2439982df13f6 0x3e4214841493ab) (w 0x286e48e89d493f7 0xf5431fc0b10c7d 0x16c44d986b29443 0x26ce09d85790296))) (q (q (w 0x51c35989590da1 0x286c4d9869692b3 0xb2234bc7290e4a 0xedc4b849b3840a) (w 0x288e17084009437 0x1202512c4890a01 0x15b2513c48902da 0x2b41ea4a2989ae)) (q (w 0x22b2515c3ff07f2 0x89c16448ad8912 0x141418b8502945b 0xec00a8002945f) (w 0x188c00ac36f06d6 0xfbc1f9809f0782 0x188e0a282c88077 0x144c28880a50779)))) (q (q (q (w 0x28c615a800c877b 0x514519c2270595 0x279606a89e4946b 0xd161a683450979) (w 0x28a21a6c2f507f1 0xc542404a298a52 0x28942374a37890e 0x28e617f83fe944b)) (q (w 0x15c251dc9190899 0x20dc28a84150532 0x1a8c4b186771096 0x280451d42998846) (w 0x10cc3074a3b85ba 0xe9c224460f8846 0xb222d3ca3b0b4e 0x1ba44d1814911ce))) (q (q (w 0x135c2b782a7055e 0x1ccc29485a70e62 0x19b44b188370e6a 0x169e2ae872f0d4a) (w 0x14a44b188370c1e 0x112a307c7350e66 0x25c437489590532 0x14a43078729076e)) (q (w 0xa6639387350e66 0x156414c48e78ab6 0x1c9c347844e92b3 0xb6c48c88e70e52) (w 0x15e42d882990792 0x135c44a84168533 0x256439786950646 0x235c42588e70e52))))))) (q (q (q (q (q (q (w 0xa6614c873112c6 0xa64347c4230895 0xa662bc85b10c16 0xe1e1c384dd09e1) (w 0x11241d383a313a9 0xb6c1898a2a89bb 0xb6c17a8a2a8d2b 0xb6424e89be912b)) (q (w 0x256605f8a1691cf 0x25c611583b10a29 0x285e1b085a70d2d 0x275450b84310d2d) (w 0x3e4394469786c2 0x1ba435989b10b4e 0x112c09d81490296 0x113a2d3c7d91072))) (q (q (w 0x183c21c81490d2a 0x1a5c16c82db0b4e 0x102c36845a78532 0x1cac083831f0a8e) (w 0x105420980650dfa 0x1f643df884b0c22 0x1ca4211848b12c6 0x1edc3f3872e820f)) (q (w 0xf3439481070e5a 0xc4c35983f90762 0x1cc41c283170752 0x112c402844f0846) (w 0x169c1e483070e6a 0x212c4fd41078532 0xfe44d883b10b52 0x1124394831301f2)))) (q (q (q (w 0x10e22a3c3c90ab6 0x1ba435985470ab6 0x41c09d81490296 0x169c1e482d905b6) (w 0x3e420a41078532 0x151e1db89a68533 0xb122d3c55d0e51 0xb40c8460f8522)) (q (w 0x8fa0c8c48108fe 0x1a5e13f827d04a6 0x28e23dbc4a108fd 0x95c29f49a781aa) (w 0x28ee1f28904942f 0x241251ec49b1336 0x290616d8a3f894a 0x287a521c1a70dfd))) (q (q (w 0x155c24081910786 0x29044ca8905132e 0x39409b4a1f8936 0x16142e04a458116) (w 0xa406b417d82fa 0x12942788730948f 0xc5c4824a498912 0x22fc3384a4b85b6)) (q (w 0xb74482848909e2 0x1cbc26b8a4b13aa 0x112439883850b4e 0x169e083844b09ba) (w 0x22fe1c6814b0d65 0x1cc445f84d71491 0x292c4828a41089e 0x27543df86670e5e))))) (q (q (q (q (w 0x1ca42d3842f0862 0x169e394855d020e 0x22fe35186770a21 0x14fa524c28d0aa9) (w 0x1c6c26e4a4d84be 0x29044ea87d90932 0x169c39983b7020e 0xb6c16e89d489bb)) (q (w 0xfd404e80148e37 0x191c32485fd05c6 0x9a4192817c802b 0xdac04e81970036) (w 0x115417383f508e6 0x15a42888515002a 0x1ba44d184f709e2 0x1cac21184250852))) (q (q (w 0xe1c1db86fd0e46 0x6e0828414802b 0x12643278677002a 0x1a8c33386110c56) (w 0x1cc424487bf0fb2 0x41c25a84dd120a 0x169c39983b70e36 0x5f61a88680802b)) (q (w 0xc544ea8a011239 0x1c6c2088a2b120a 0x169c08380150e4e 0x12bc0b3853e802b) (w 0x108c21489bc870f 0x1f9c286856c884b 0x199c34984f1084a 0xc8c39987bf1382)))) (q (q (q (w 0x1cbc39884d70b4e 0x2414244849b002a 0x1c9a212c71b020e 0x137617082e71456) (w 0x246425e84d5144a 0x258c4e0864f11ae 0x109439684530d46 0x1cbc19187330822)) (q (w 0x5638d85a7002a 0x29221ddc3b50775 0x26540c844258a6e 0x15a606281328a1b) (w 0x260a2d3c5590029 0x139452146818762 0x1aca4cac5010a0e 0xc8c0a386d1139a))) (q (q (w 0x113c224872f0872 0x10441e482d90ab2 0x541e483170e36 0x1cba4d1c01513c2) (w 0x1a4c2b684d70b4e 0x268c2a885270f7e 0x26544df45a7820e 0x12942a885570a6e)) (q (w 0x1c6c2d387311232 0x41c00a83c905b2 0x169e0a4844a820f 0x108c39484290dd2) (w 0x5600a855b020e 0x27da083c00501ad 0xbe423f49a3855e 0x270629d8554937b)))))) (q (q (q (q (q (w 0x1bfe11089ef0dfe 0x1f3617d87cd07fd 0x64a4e6c3e305bd 0x28aa4f0c4a70936) (w 0x254a4fbc2db05de 0x16d43014a0181a6 0x996132854a8c07 0xb1a512c0d1026d)) (q (w 0x19f42994a438522 0x2fc4c8467d8bfa 0x292618a837a9323 0x140247dc3d111f5) (w 0xe5c45c4a4f86aa 0xe6c25289be9173 0xe6c47e4a5185be 0x155c29b899494a7))) (q (q (w 0x2ac11e49958aa2 0x29561fe85550a4a 0xe0252bc1a70a0d 0x263617c8817131a) (w 0xb6452cc2ef1355 0x1c3e1aa870e94b7 0x141452ec1dd0591 0x293c4df4a5f8442)) (q (w 0x1c3e38788fe949f 0x26fa530c31d0705 0x156c2ac89ab062a 0x240a1cdc39b05b2) (w 0x1f1c2a74a6386a6 0x299624489be8f8f 0x26b217ec18f05f9 0x299e17c83ff015a)))) (q (q (q (w 0xfc23dbc2f10f6d 0xedc1f743f1876e 0x29a650a872687df 0x1c6c535c10f089d) (w 0x51c536c0150e4a 0xbbc1e883f894df 0x29ce087844894e3 0x29d600a87250e36)) (q (w 0x1c9a44bc7bf112d 0xe0418e82ef1396 0x1c9438d810f06fe 0x272e36889d5002a) (w 0x29a417787cd10bd 0x4ec36889cb00be 0x10cc4ea872914da 0x43c53a8423086e))) (q (q (w 0x29bc00a87250e36 0x1ba44fc87289397 0x202415149f99396 0x29b620f837a94d3) (w 0x17c537c0bf10fd 0xbbc1c0837b07f6 0x54392871b021e 0xfee21889d50276)) (q (w 0x272c374855d1389 0x1c6c08784490846 0x27164fc80150e4a 0x2902536c2f114d9) (w 0xfac2a44a758a16 0x19dc343846f0a22 0x122422986a30c9e 0x1cbc473894b0e5a))))) (q (q (q (q (w 0x29d439a85290aba 0x27544e283fb0e4e 0x27e422784490862 0x54392871b021e) (w 0x43c21c844887f7 0x272c00a87250e36 0xfec39983c905b2 0x12944ca8a50802b)) (q (w 0x156c00a499585b2 0x9e200ac3fb0e66 0x202c4d443fb8456 0x26c439785a909a6) (w 0xd4c4c580f90646 0x4ec0a482df0dd2 0x113c22486ff09ba 0x1ca428282270d66))) (q (q (w 0x117c39684a70e4a 0x1cd424d84a5014e 0x542be87310af6 0x1c9c1db89f089bb) (w 0xb7c37483e11306 0x11241ac81490846 0x29c39984dd089e 0x1cc4394849b094a)) (q (w 0x542bd87350afa 0x8844f7855689bb 0x15f439884dd0a0e 0x137600a857b0e6a) (w 0xbac172884b13d1 0x3e44d889b50b52 0x4ec0a486e90852 0x19ba4c5c6fd0e56)))) (q (q (q (w 0x1c8439380c901fa 0xa0414886d11306 0x10d41f086e90596 0x1cb44c5844b0846) (w 0x1c9439484ff0936 0x1cd448c83d7070a 0x1ccc1d686b30af6 0x13741d383a313ce)) (q (w 0x26a600a857d0e62 0x139439684610a19 0x1bfc22585031316 0xa544f7829107ca) (w 0x15f439885570aa2 0x542bd873507ae 0x279c35989a90e66 0x24641d183ad074e))) (q (q (w 0x15f439884dd070a 0x137600a87250e52 0x24fa286c2e71369 0x24cc492498b818a) (w 0x1ecc269855e9267 0x10e41a9897506fe 0x4ca37fc5050dfe 0xb84062846f0f6a)) (q (w 0x1cbc4d5872108a6 0xf942aa89ff0522 0x1ccc37f83590872 0x129c39680a708be) (w 0x1cd4244849b094a 0x52c09d88e50af6 0x1ba439480f90da2 0x1cc41ce844f0292))))))))) (q (q (q (q (q (q (q (q (w 0x29e00a84dd0afa 0x1bfe28382c10aad 0x113c2bd8735014e 0x13742be8731073a) (w 0x156c48240a7802a 0x1cc439a84a509bb 0x10c416f857d0af6 0x29c00a8449085e)) (q (w 0x20fc11a85808e43 0xbac19383210542 0x26dc396880b05ca 0x3dc50f85a9136a) (w 0x1cbc23082af0c16 0x1bf4391872b0aba 0x1acc1eb83850e4a 0xe9c1e48733075a))) (q (q (w 0x112c0a486e90276 0x15f43988919085e 0xb9600a80a70e42 0x249a190c2950aad) (w 0x28fa172c01505ca 0xb7c2be8731132a 0xf26224842f0862 0x249c1e4839d0bf5)) (q (w 0x5600a80a705ca 0x155416383e51499 0xb961578572814f 0xf26298852f09bd) (w 0x17ee01480ad02a9 0x7fa305c2fb07fd 0x125c26f46b3835e 0x1e41bf46e9892a)))) (q (q (q (w 0x3fc08180028dfb 0x10dc21a82de8e43 0x1c02392c4490e47 0x1c06004800f001a) (w 0x7fa395c0c70da5 0x8540ff44fd89fa 0x1cbe03c83828e5b 0x249e46881950405)) (q (w 0xfbe1f783b71099 0x213610088ab0405 0x218a455c1c703f5 0x13242824863818e) (w 0x26561cf844c92eb 0xb1a4d4c21f139d 0xad438049b7856a 0xc6c01049c5856e))) (q (q (w 0x65204ac095035a 0x126c24241ad834a 0x272e07e88848637 0x275607c843f0269) (w 0xdfa4f3c16d0405 0xabc48d49e980f6 0x221446088e89237 0x5b40f649ef855e)) (q (w 0x27e651d855093e3 0xe1e48283871215 0x27c2449c89309e1 0x135427a49f19066) (w 0xfe42fd83fe93ff 0x28ee119826c943f 0x28fe0b2821510ed 0x7b2528c4ff03fd))))) (q (q (q (q (w 0x6dc2e245cf8b9e 0x2ac0ac45c591e2 0x29de19f842094eb 0x80a53cc18b04f9) (w 0x249a53dc15702aa 0xe041bf82f900a2 0x29fe45782a294fb 0x22be0f588af053d)) (q (w 0x121a32cc6590981 0xbd416f4a8185f2 0x68c11f827a9507 0x2a1634b819302ce) (w 0xe1a543c4530a21 0x117c2694a8985de 0x180c1764a8b8ab2 0x20cc0f44603859a))) (q (q (w 0x2a3e119826a951b 0x227a548c2f907fd 0xffa549c2d308c6 0xaf42aa4a95862a) (w 0x9b450e8514952f 0x1a5a50ec58b0cee 0x121a54cca85004a 0x296254dc025004e)) (q (w 0xfea52cc2d90fe2 0x7a414f83fb82da 0x15ba54ec8330b22 0x118424346858d0a) (w 0x237617988dc953f 0xa7a550c49b0901 0x43a551c22d0556 0xe4a552c44f086a)))) (q (q (q (w 0xd02553c5b50c2e 0xc541824aa986a6 0x2ab60f0800c9557 0x227a557c4d70add) (w 0x46244fc05700b2 0x144a07dc0fb016a 0x12942804ab188a6 0x1d403386b89567)) (q (w 0x2ade42d8014956b 0x13da55cc2e706dd 0x20bc0f74abb871a 0x2af603a887e905f) (w 0x1bb2418c1771061 0x3dc37b4abf81ee 0x24fe068893e9583 0x1d843c682e706e1))) (q (q (w 0x237e46f85789587 0x17fa562c21b0d8d 0x222ffc00d0012 0x18e2563c2170426) (w 0x71a564c2170426 0x7ea565c1fb03a6 0x34004815702aa 0x7ec0248a04959b)) (q (w 0x3c5664a0583fe 0x2b3e1f083d4959b 0xc02342c6850a95 0x116c2434301946e) (w 0x69c0d181fa95a3 0x2b56170848695a7 0x271a56bc4e510ed 0x2a5425849c78646)))))) (q (q (q (q (q (w 0x2b6e48c850695b3 0x65256ec031113d 0x19240b54adf8346 0xc8c1b545898b12) (w 0x11341ad812095c3 0x68c1004437886e 0x62413f4ae3834e 0xa4c14a800895cb)) (q (w 0x2ba61e382de95cf 0x1b1a575c5290f29 0x14a43be4aed8a52 0x112c48e843895df) (w 0x2bce229873e95e3 0x113c57882db075d 0xb6416d843895eb 0xb2a57cc44b15ef))) (q (q (w 0x25cc06b4afb852a 0xea416f4afd87fa 0xa410043a5874a 0x26842ab4aff8046) (w 0x2c062aa853f05b6 0x67412583490d51 0x15bc2b684f1039e 0x71a125c57d09e6)) (q (w 0x59456982010096 0x13ca354c1a70346 0x24644734b038916 0x17c0ff48e785b6) (w 0x2c1e48c8448960b 0x2bc2584c323082d 0x43a585c44b07ca 0x1c1814b0d87c6)))) (q (q (q (w 0x1a72587c3d51456 0x12fa34ec57d09ae 0xc44094b11836e 0xd4c4d540338066) (w 0x9e2182c985060a 0x1f143524b138522 0xb450f47c588a6 0xc5c2594b15800a)) (q (w 0x1b3c204863c962f 0x2c6e0ee88769633 0xb2a58ec41d07f1 0x2c411f4b1f851e) (w 0x12ba28ec2570a3a 0xeba528c31714a2 0x9e2590c2db05ba 0x147413d4b2384ae))) (q (q (w 0xa444dc83fd0a3b 0x2c9e2c9856e964b 0x2ca61fc83151305 0x7ea595c00d02a9) (w 0x2ac11f4b2d8096 0x21da597c27d04f2 0x74c0ee81fb0316 0x1e453e4b3182ca)) (q (w 0x2cb6596820094fb 0x2cce1ce83ad1569 0x2cd60d481a50401 0x29465558a510701) (w 0x15a259bc4a71115 0xc542ab4569827a 0x8843804b3987f2 0x149c1304b3b844a))))) (q (q (q (q (w 0xa842b880b30456 0x168c40588370232 0x1cac39d40b3855e 0x1cae21f89a484c3) (w 0x18e2478c57d11e1 0x15ec2f84639801e 0x23a62be88e88be3 0x2b921f8c43b07e1)) (q (w 0x10f44a449a581aa 0x27ee21f89fa9293 0x24924d8c4451361 0x10fc3f04925887a) (w 0x1ac609e86b08fc3 0x2a4a512c4431449 0x10ec4f54a9382a6 0x19f6234867c93d7))) (q (q (w 0x27ba53ec00514f9 0x59456b49ef8afa 0x2b960b28b3695af 0x24d23e4c57f0f91) (w 0xb6419849358af6 0x25e622289788663 0x1ba226fc46709bd 0x119c1e446e988ca)) (q (w 0x219623288648793 0x4c2431c44310c5 0x1404041318882 0x1c06e407f80fe) (w 0x15fc514408181b6 0x37621e87e681b7 0x17121f7c43b07dd 0x2344528443b8afa)))) (q (q (q (w 0x1f9e0c486968b8b 0x28a600280070215 0x6b2528c45308e1 0x71a59bc02d08f6) (w 0x2cf60fd8b2d03aa 0x7ea59fc28b0589 0x2aac1bd4b418992 0x2d1657b8b069687)) (q (w 0xb642744b47866e 0x2d065a085049693 0x8025a5c2e708e5 0x2d3e02f8b4d82da) (w 0x7fa5a8c4c90a05 0x95413d4b5389a2 0x8fc003819296ab 0x2d6612a8b57965e))) (q (q (w 0x2a6a5adc30307fd 0x60c43b4b5d8a42 0x8c13e4b5f8316 0x7ec2648b3c96c3) (w 0x2d265a484b096c7 0x1182502c04f1409 0x28dc2594b65899e 0x6845974a378902)) (q (w 0x2da624d855296cf 0x9ea5b5c23904f1 0x17c25b6c55304ae 0x15743bf4b6f855e) (w 0x1e3c245879c96e3 0x29ee0078a7a96e7 0x84c10b8ac7001a 0x3400785f296eb))))))) (q (q (q (q (q (q (w 0x2b1e10b8213158e 0x3c31e4b778516 0xa445bcc009001a 0x2dee0d382130516) (w 0x27fa180c301090d 0x156422e49ff8cda 0x15c41e4857296fb 0x2e06294877096ff)) (q (w 0x14925c1c3230985 0x149c29245398a72 0x2e1e57f80d6970b 0xdec5c4c41f11c9) (w 0x236e11288da9717 0x2cba32ec65d0985 0x10a44f54b8d834a 0xe461c884de93d7))) (q (q (w 0x3c31e85290bfd 0xc125c7c009001a 0x56a5c8c44907fa 0x2e4e004800d001e) (w 0x5525cac18b146d 0x2e660068b97801e 0x1d8a5cdc3e30a7d 0x1e625cec6c7071a)) (q (w 0x10a43bf4b9f8a52 0xf941c34ba18df6 0x12bc18b8a489747 0x2e9601683809493) (w 0xa5d3c3cd12e5 0x23c2079c0f501e6 0x10241f848a5914a 0x2d860128b6087e3)))) (q (q (q (w 0x9ea5a4cb491115 0x1441bf4ba981a6 0x10243e440518096 0x15ec35085f09757) (w 0x2ebe1ce8506975b 0xea5d8c2251201 0x128c2ab403b85ce 0x2c9c28944a3852a)) (q (w 0x10c453682de964f 0x10fc36d4a6d885e 0x2ed622286d69767 0x24006800f0d9d) (w 0x340048640976f 0x240ab4bb9801e 0x243824bbb801e 0x1ce25dec00f001a))) (q (q (w 0x7b25dfc75d02ee 0xdfc3af47af8f5e 0x2f0e07b86f09783 0x163c5e2c1350fc2) (w 0x6dc32c87e2978f 0x2f2624d81908cb3 0x19d6289867503d1 0xa840db80f70de9)) (q (w 0x2f0a5e5c80b053e 0xc8c3224bc3820a 0x240e4818972979b 0x2f3e06880c50db1) (w 0x1d022c6c1770b19 0x11402e4bd1836e 0x7fa022c121023e 0x1760028025038e))))) (q (q (q (q (w 0x982090c44506dd 0x1f743f04261979e 0x340084bd383d6 0x3c00485f28023) (w 0xa0c36f4bd5801a 0x17fe00785fe97af 0x201e0f5880706d9 0x6dc5ecc0670d85)) (q (w 0x2d665ac898897b7 0x19c5e94bdd858e 0x2a36546857897a7 0x141a5efc0670fc5) (w 0xc4c3cf43a18742 0x261e222898697c3 0x9ba5f1c57d0d49 0x3dc2b44be581a2))) (q (q (w 0x664126815e97cf 0x1d42e54be988d2 0x14cc2eb867e97d7 0x2ab2299c249046e) (w 0x1e2a021c04b0086 0x7b43f1874102ee 0x175e26b8b108097 0xff233fc21b0591)) (q (w 0x87c1644aad8156 0x15f41c6868897db 0x29a6534841697df 0x255a2cfc7ab0b3d) (w 0x28da3d5c73b04c2 0x19c09a495782da 0x2f4a5f9c10517e3 0x191c0b54bd3836e)))) (q (q (q (w 0x7ac00b818097eb 0x122c3b5401783d2 0x2fe615382c297ef 0x17ea5fdc8cb097d) (w 0xce41bf4bfd8672 0x3006081858097ff 0x1bba601c26112b5 0x2fec5f14c0581ee)) (q (w 0xeb42824bfb89ae 0x12fc448856e980f 0x302643284709123 0xe92605c39f089d) (w 0x3036227844b086a 0x9c2607c2611475 0x105a608c0bf02da 0x1ec225cc5730972))) (q (q (w 0x17bc41c8c1384c2 0x305e15b8708982b 0x4d4151805f0d65 0x30660b681fa8d67) (w 0x1ace2d885910d65 0x8743b7857d1805 0xe744a34c03820a 0x22ec57d8c16928f)) (q (w 0x267260dc1490592 0x1cac4a3839b073a 0x1bbc49284290eae 0x15f43b9876f1836) (w 0x1acc31d85790af6 0x1d9c082876d1806 0x15e21cdc5590ab6 0xb2410e876f0afa)))))) (q (q (q (q (q (w 0x1bbc60985b10292 0x21841cd82a7055e 0xa821cdc55b0ece 0x1ace3b38105182a) (w 0xa042be88430edd 0xa9c13087ab12b6 0x1d9c43081050d66 0x7e2359c73b0466)) (q (w 0x17c09741f982da 0x6bc0b688a88f57 0x305a454c1ff0402 0x524163499d856a) (w 0xb1c12d811e9807 0x1bbc4ce81490866 0x1dca08fc0f101ee 0xa0414185270aa6))) (q (q (w 0x13cc51d856f0912 0x179c336858b0d26 0x47c15085ed0bd6 0x15f426b86d904c2) (w 0x85c109876f0e12 0x1cec1198205043a 0xb2c354899c9827 0x22a260ac1490592)) (q (w 0x17bc41c82610f56 0x305437780f70542 0x1cec3b882331826 0xe5402247ab8eda) (w 0xb1c226881f04b6 0x47c0a4843312b6 0x84c3b787090afa 0xa9c10e82170436)))) (q (q (q (w 0x98460a82af0dde 0x15743d582af0dde 0x47e1cd87710d66 0xe6e151880d0271) (w 0x1ace35d81410db1 0x156460a47ab8436 0x1eac36c813d0dde 0x4944b748a9823e)) (q (w 0x202c3b982a10af6 0x28ec37785db1836 0x8cc36c8261027a 0xa9c14088a90ee2) (w 0x4ec3d582c90596 0x2f8a08fc73b023e 0xa4c2aa41258cda 0x33c2c047ab8a6e))) (q (q (w 0x304e2ad88609153 0x3056082855b0ecd 0x305e377813d0db1 0x94e12a82531085) (w 0x25264d886331291 0x2b6a60dc0250359 0x8cc4084c1d894a 0x30864058650983f)) (q (w 0x2352611c8570aad 0x274456d4c258646 0x215e3b5876f10ae 0xe8204ac0950a11) (w 0x26cc0f443a1844e 0x26ce0b782a7036e 0x309e0f7812904e1 0x30a60f782690271))))) (q (q (q (q (w 0x1db2600c0ff1801 0x161a615c1b70ab2 0xab40ba816f1802 0x25b414f8aa3184e) (w 0x15e42c885e31066 0x135c480876e9803 0x304c4b14c2789aa 0x15ec60a82a31016)) (q (w 0x26cc4794c2d8ee6 0x1db4614806d00e2 0x25b441c88330ab2 0x1da43a587d90af2) (w 0x47c393873b0e0e 0xab43b9857b182a 0x30b415786ef0292 0x30be21d876c9367))) (q (q (w 0x1aec2ae820d00ce 0xe141ce839f0ede 0x207c4308433089a 0xabc37781491366) (w 0x26ce08f8727185a 0x26ca065c0cb1151 0x22a608f87271856 0x7bc102817710ad)) (q (w 0x52c605485783d6 0x19c3ab86bb1367 0x15f442b8c2d80ea 0x17b4405881d12c6) (w 0x20e44198c289863 0x4e2614c7d90af2 0x173441c8c3384c2 0x1cec614857d10ae)))) (q (q (q (w 0x1d5c60586ba9853 0x524614807500ce 0xa9415182af0dde 0x30a660a873b1862) (w 0x215e0f5820d10ad 0x524618c4330895 0x215c1578a7e986b 0x1aec61a80670dde)) (q (w 0x30a440f88611366 0x22a46158c150e76 0x1db242bc11f0e4e 0x1a4c2b7855d184e) (w 0x22bc14f82050bce 0x30ba454c57b0466 0x1dbc35d855d041a 0x11341c2839d073e))) (q (q (w 0xabc37781490866 0x231c42248a99152 0x2184454812d0256 0x15ec5c08c01103e) (w 0x8cc38387690e96 0xa04607412b8ee2 0x162c0f781771846 0x1cec2f685eb103a)) (q (w 0x1d9c61a86ee825b 0x4b2422c10501ee 0x8cc42282a5185a 0x834457412d8e76) (w 0x1bbc35d82af00ce 0x207c4308c351366 0x1dcc096857d1802 0x1c1c3b4874b0256)))))))) (q (q (q (q (q (q (q (w 0x4ae39d87710466 0x28ea096c55d10c1 0x52439d826113da 0xa8415382af0dde) (w 0x16a42d5880b0b16 0x1dc411988451866 0x4b4393873b185a 0x215c09581b70eda)) (q (w 0xb1a08fc11f0e4e 0x6dc46f412b8526 0x1c9e10583c8825b 0x161239dc8870ce5) (w 0x270a036c07100da 0x52c4ca4071875a 0x215e096876c908b 0xa7a454c7dd03d5))) (q (q (w 0x2bfc53a48af836e 0x62c53c8279165a 0x237e2298bfa918f 0x26562aa82571601) (w 0x7ea3efc7df0541 0x2cb445549c396be 0x12741d585069157 0x1f4624587d08757)) (q (w 0x303e12a825904f1 0xb7a60ac0750fc1 0xc8c46944a98952 0x308e0c18b2e91a7) (w 0x10d4613c919089d 0x6dc53f87e29853 0x26745f6870894ff 0x2fb608f828b051e)))) (q (q (q (w 0xb1c16582231339 0x8744c44bed97da 0x1be2615c2910936 0x1f740f74c2d8a52) (w 0x1f143cb47dd826e 0xb441fa4c2f85ce 0x20a43214c33859a 0x75c3fb464381a2)) (q (w 0x17c512482983ba 0x30e603386ac986f 0x4da61dc3b713f5 0x345dd4c3d80ea) (w 0x3ce07986009777 0x1e4261fc15504f1 0x1dea617c79d185e 0x9f2620c6f701f2))) (q (q (w 0x1ebc23949f193e2 0x2fc4f847af82ee 0x1bb24f8c87f0af2 0x2cba621c75901fa) (w 0x11942a44c45830e 0x126c2ab4c4788d2 0x312e41c89d49893 0x46004800f0021)) (q (w 0x1e5a61fc159187d 0xb3c4c34c4d916e 0x1ba427b4c4f859a 0x226e44d827098a3) (w 0xc021fdc3fb03d9 0x5b45464c5382da 0x105c1dd841498ab 0x315e0bb8b4a8777))))) (q (q (q (q (w 0x1d8262cc2e708e9 0x188262dc75f09ae 0x18860068009001e 0x317657083eb01b9) (w 0x34004800f0c39 0x1e143a8881298bf 0x7744454c618e2a 0x1a6c2b84c638a06)) (q (w 0x2b560b68ad498cb 0x1caa4cfc1b7133d 0x140a32ec1b70cba 0x7445dd4c6783ba) (w 0x30be617876498d3 0x4d2635c0750ebd 0x3e44bc4c6d81ee 0x2fcc36149798646))) (q (q (w 0x1bec4e5877e98df 0x3dc44249cb8f2e 0x1d7a639c6fb18e3 0x6dc3c94c758fc6) (w 0x59c0b4822898ef 0x1d8410686b88453 0x31ee07b89b098f3 0xefa610cc210b51)) (q (w 0x3dc3564c7d8c36 0x3206560820d18ff 0x1de2286c0f70a19 0xf742994c6f98de) (w 0x27ec4d185710132 0x212c41b81190dce 0x27542d485a31016 0x2661578067027e)))) (q (q (q (w 0xf7635d806710fd 0x88c299c28b16f1 0x320e16482c7043e 0x3c00680090e15) (w 0x321e07b895a990b 0x1d82644cabf12b5 0x16745224c8b957a 0x2ad443f4a458b62)) (q (w 0x1b5c55f892c991b 0x31c0338136991f 0x24b403386aa9923 0x2fc435d4c93826a) (w 0x325e06f8118992b 0x1af2401c28f1005 0x17fa64cc75900d6 0x303c5974c9b926a))) (q (q (w 0x327e62d8572993b 0x32863b98b810ae1 0x328e09a86331611 0xb0a311c2b70c45) (w 0x17fa652c145043e 0x2ee2653c2b7056a 0x3212311c6f50c46 0x3222654c2b7056a)) (q (w 0x1d455f4c89957a 0x2fb2655c1370266 0xadc6524bed828a 0x32b628c89b8994b) (w 0x2c4c1fc847b1431 0x146c4dc4caf995a 0xb12657ccaf1963 0x121a659c22118ce)))))) (q (q (q (q (q (w 0x240265ac27507ee 0xad45954cb783ba 0x2cae6528145058e 0x1f2a4d4c1451351) (w 0xbe452c8ca58a3e 0x1af24a9c55912a6 0x4dc0998067020a 0x34c06a815a94b3)) (q (w 0x32ee03b88f49973 0x28c264dcc9b16f1 0x31cc3cb4a31856e 0x32f649a879898e7) (w 0x1bca65fc9350ec5 0x205a3ddcc2d0f76 0x2c5c4d6889517fa 0x28dc17c89bd0f96))) (q (q (w 0x313446f879a8f97 0x237e3ce87910f2e 0x1a5c54c8ba51509 0x1a5c0168a849533) (w 0xff45d2c3ff0c7e 0x31160b38c4497fb 0x1d92660c275146d 0x32f43cd4cbf997e)) (q (w 0x330e1478c44997b 0xbe44d683e31455 0x340048b96998b 0x331e24487c6972f) (w 0x1d4664c1050eb1 0xb12665c1370266 0x333613c89890342 0x222a3edc7db1789)))) (q (q (q (w 0x333e0b28225093e 0x154a668c3cd1359 0x6dc62a4cd38a36 0x2a34228895698ab) (w 0x13d24abc1b717f6 0x126c50c4c5198a2 0x1dfc07b809899ab 0x31ca04cc6c90df6)) (q (w 0x202c44245e98bd2 0x8a412f860e99af 0x336e5808b2e99b3 0x64a66ec2551311) (w 0x2d5c4c44cdf805a 0x11c027811c96af 0x1b1426b8b02808f 0x4b4361411d8d86))) (q (q (w 0x338e11d863899c3 0x1e5a672c12d0f15 0x122c34e4ce7825a 0x1e4c5cf8ab099d3) (w 0x135c5754ceb8f32 0x1e2c2948aae95d7 0x1bc2676c78d0f1e 0xa92677c94f0f62)) (q (w 0x6dc09480bf11d6 0x1b7a475cbc519de 0x19c4f84cf191d2 0x61c0d4848099e7) (w 0x1fd63fa81ea99eb 0x22ca67bca9d0af1 0xcec61f48b382ca 0x33ee19c8c3e99f3))))) (q (q (q (q (w 0x264c67ac52119e9 0x33f64f981870596 0x1b9a67fc8e90ef5 0x2d9c4f94d019012) (w 0x234c3764b678596 0xb22681c6f10dea 0xd2633c22118ce 0xd604880930632)) (q (w 0x17cc31e88970c39 0x1e744d1877e8123 0xadc3d640938df6 0x1b2403587648633) (w 0x2fa60a68be88f5b 0x2b8255cc4411571 0xa345b64ae1887a 0x2fae2228bea96db))) (q (q (w 0x2c0a615c4a71855 0x9645aa4b038afe 0x198e233866296ab 0x307249fc443127d) (w 0x4fc4bc4c1d85b6 0x1a162bd868492f3 0x2af2479c15111e5 0x11145054abd888a)) (q (w 0x29160a08a449417 0x314262ec44118b9 0x10f45844c518af6 0x2fce21f8bf29613) (w 0xeea344c57d0d11 0x110401d43bb887a 0x1e6c675878c8077 0x1dbc5cf8906887b)))) (q (q (q (w 0x2eea220c6e10f36 0x88c58f4ceb83aa 0x59c1478b8c8447 0x1ba42b74b1f95b2) (w 0x1a1c41b842b0a92 0x1a8c4b18bad050a 0x341629482af126a 0x14c429782870721)) (q (w 0x15242a784f309ee 0x1b8464886c48723 0x28560338a149923 0x15ba683c6ad0d96) (w 0x44e26b80db0226 0x16c464980f71a0d 0x227c0434d078af2 0x30c0608285050e))) (q (q (w 0xf7449a859901c6 0x1dbc033820d0f7e 0x1d2c37787710d76 0x341c36c87070ed2) (w 0x1b9450a87728183 0x30606080e38d92 0x15e42d880f71925 0x32522ccc4090d96)) (q (w 0x16c4061838f01e6 0x8342bc83dd148a 0x1dbc205840d00ce 0x1da43a586ef0d76) (w 0x3042cc86d90e0e 0x27ac36e40c181c6 0x3ce43e87770de6 0x32521eeca1b0db5))))))) (q (q (q (q (q (q (w 0x1bbc3ec883901ee 0x24a4f5cd070b33 0x10243554a158aba 0x31c4a74a1b8d92) (w 0x324e1578660948b 0x336a64ac42312d1 0x341a684c9b919b2 0x16640a581490276)) (q (w 0x16660a581490276 0x1b0a683c2af14fd 0x342e0db8c77041a 0xa9c2d4880b0546) (w 0x19c1068a7e9a1b 0x311662289f29a1f 0x344648e83af089d 0x1e545f1881d0fc5))) (q (q (w 0x1a3c5d64d138f32 0x1b2a68bc2a71a2b 0xf76294840907ba 0x2eb268cc9a30ef5) (w 0x34761578d1b8852 0x1d9c4ce8d1b0ddd 0x314268dc2a70ee6 0x2f8c344866d0e9e)) (q (w 0x1dfc5d085469a3f 0x1c2420487c08a8f 0x34865db8b8f16f2 0x1bea048cb190121) (w 0x13421045478a8e 0x348e21789189633 0x1b24372814101c5 0x349621a844a81c7)))) (q (q (q (w 0x349e35e81410db5 0x1b8c3b886b10df1 0x34ae0a086ac9a53 0x34a45d684290d96) (w 0x20e407180c11a4e 0x4fc4ea40c18fb2 0x1b1c3be86f900ce 0x34be1c28c509a5b)) (q (w 0xaac22786d50d9a 0x24d468a84090806 0x1b3606389ba8807 0x1aec3b3814117e5) (w 0x1b343be46d58db2 0x1b5420186e30d8e 0x1104690821f01c6 0xa04147828b040a))) (q (q (w 0x199c2cc82c70592 0x1f6441c87bf0d06 0x1b560f18b668d9b 0x2d9e140828f1a41) (w 0x30415a82b70daa 0x30636682a70b32 0x151c15a82b716f1 0x34a22a3cd1b1a2e)) (q (w 0x88c2a3877d194e 0x1f6441c86cd0182 0x41453f40c18b32 0x1b3609e86f68a8f) (w 0x326c5db84090e11 0xa04145821f0dab 0x326e11182c70592 0x113c20582ab1a5d))))) (q (q (q (q (w 0x100c36c87070e96 0x8142208d15126a 0x199c16382c90502 0x345c07187bf0d06) (w 0x326a155c59901c6 0x100e2cc82ab1a2e 0x2de264dc13d129d 0x34564d48ca7856a)) (q (w 0x31c64d8d178df6 0x100c3b986e51906 0x20e42cc82ab0446 0x30c437c42ab8fb2) (w 0x1b8c3b880c71936 0x20e406085990556 0x1b545bc40c18fb2 0xb2411082810516))) (q (q (w 0x34aa155c803058e 0x27ac201c951027a 0x1f8c2ae8bb88dab 0x814219844d1666) (w 0x32a41f885fe93d7 0xad45db80c713d6 0x166440186d5133a 0x38c060822703ae)) (q (w 0x20743518627044e 0x166406082ab0d4a 0x113c1d686d481c7 0x22ec1658b670632) (w 0x306060859901c6 0x2862071c3ad089d 0x3c59542ab8352 0xfc615c8b2f0012)))) (q (q (q (w 0xfc436ac25f1371 0x290c0eb81e313e6 0x166414882cb0556 0x30ac2a943f18182) (w 0x154e148825504be 0x154c50c849b16ad 0x290c16582ab07e2 0x16640f180c10522)) (q (w 0x1b840a08c908183 0x166448f42ab8d8a 0xd0c16985c287e3 0x23c42eb84c1002e) (w 0x2ee200bc4d7036e 0x125429780170ab2 0x232c23284970916 0x1f1c3e0866d103a))) (q (q (w 0x317c5db840917c6 0x3041318b790e12 0x5a2e1c28b0502 0x125c24584950a5e) (w 0x199c3e387c1188e 0x258c46b87bf0d06 0x1a2248fc6a5103a 0x225a4f5c44f070a)) (q (w 0x1b7c3c58c918812 0x2c0a4f5c9eb0f2e 0x1dac3b68d1b89ae 0x1efc33389eb0ee6) (w 0x1fac231858893d7 0x162626b85d70fde 0x57c628838f0bf9 0x14c42978497092a)))))) (q (q (q (q (q (w 0x1e0c20489070f8e 0x1b0c388874f0dbe 0x27ac4ab87970eda 0x255e3df86830cce) (w 0x20e44ab82ab0edd 0xe3455c42ab8fb2 0x87c2ac82aa92af 0xa0410285c30392)) (q (w 0xfc42cc82c9058e 0xe3421d4c518182 0x14944c8827e9a57 0x149c313816d0c72) (w 0x6dc3e086a3151a 0x2e4c3848bb90812 0x8141108bb716f2 0xb1c16482810516))) (q (q (w 0x16641f88c510ab2 0x10241c843f18182 0x1d3c36f86670d06 0x122c09687bf0e22) (w 0x339c102885719ca 0x8ac2cc822319c2 0xfc415381a11326 0x3040d0899319ea)) (q (w 0x215e09687928f83 0x6844c9822b0f82 0x2f023e0c3f1054e 0x14bc68f838506ca) (w 0x3f420b8571063a 0x7b43bc805f0852 0x303c37a816d0ab6 0x6dc5dc8241056a)))) (q (q (q (w 0x207454e814f189a 0x1a942bc86931096 0x81415387bf12c6 0x75c0f182bb0f82) (w 0x33da1b2c0c107e2 0x814153836518ee 0x2dfa1b2c3f10576 0x1f06183844b0846)) (q (w 0xd96060855906c9 0x264609681510b11 0x125c1c287c10041 0x14c429787c71a3e) (w 0x1d3c36f89070812 0x199c4c8876d0e22 0x235c3df86930d06 0x156c4e547c192c6))) (q (q (w 0x27ac23587c09323 0xa0428582ab1322 0x170c15b81db0392 0x3044b1880b051e) (w 0xfc415383650596 0x2b0415142ab8b32 0x170c15b82ab18ee 0x258c405828f054e)) (q (w 0xfc42cc83650596 0x1b0c64885888557 0x199c35d86af0d56 0x258c46b87bf0d26) (w 0x28423185d08b87 0x6dc15185d70fd6 0xb923e0c4d7025a 0x1ba42fe8993885a))))) (q (q (q (q (w 0x14bc3e3815f092a 0x1b7c48384090a62 0x1c443a787830c46 0x1a0c2e187c10eda) (w 0x235c40587bf0d26 0xadc4c845c392c6 0x81c2e1828f16f2 0x142c131820d0416)) (q (w 0xa3c14088bb054e 0x166416589631016 0x17422e1c0c107e2 0x14c405087c7033e) (w 0x241c15181c90812 0x31dc42b8c5f0dc2 0x170c3cd876f0f0a 0x258c341880b0556))) (q (q (w 0xa9c28582630f7e 0xb2c14782811176 0x3041f8859906ca 0x1c341e48906833f) (w 0x122c24a86dd0e9a 0x2fdc27a84f7092e 0x1a0c227838509ee 0xaae5f187bf0cda)) (q (w 0xd960af842d0bf9 0x1c3437987eb05ca 0x122c24a84ef0e9a 0x15640cf446588ca) (w 0xee41a3419f8182 0x18c14c871f05ca 0x1de40f6842900d6 0x303c37a855b02da)))) (q (q (q (w 0x1db45dc86c3056a 0x2a740a781b7036a 0x15e4349884b103a 0x3043df89630d4a) (w 0xb2c0eb8205054e 0xfc416582270b32 0x67c2cc88030ab2 0x13a443b40638182)) (q (w 0x3042ac891d1636 0xaec0cf85991006 0xc0215dc3f100c6 0x24006800f02aa) (w 0x317462143019726 0x1f8c4cc8c991246 0x1a94400881d036e 0x1db420486de868f))) (q (q (w 0x102410486aa89df 0x266405089230ba2 0x4b40db83470492 0x11a4225842309de) (w 0x272c24487c70a96 0xc040e4831918ce 0x38c2278385073a 0x1a0c40582bb0ab6)) (q (w 0x142c13187bf12c6 0x15642cc8803054e 0xa2c14080c1033e 0x242031c3f100c6) (w 0x1c24004800d001e 0x1bcc07e87768123 0x30610b80148143 0x59c096c1490571)))))))))) (q (q (q (q (q (w 0x18c06082c502ca 0x114c44840c1851e 0x1dbc3b6876b09ae 0x3620cfcb810ee2) (w 0x2e4c53c8b6116d6 0x219c0fd82130582 0x8260c58a37099e 0x9263b784090dc1)) (q (w 0x2dca15dcd1b158d 0x1b72180c7c7126a 0x1df21a3c76b0812 0x1b8a1f8c5291a52) (w 0x13d65c084090a52 0xc041a3848b0a96 0x3dc49645998882 0x188e1578cec8b87))) (q (q (w 0x188c5818aeb0f91 0x346c1a346e98f76 0x24b2374c6e909de 0x1c7e3b786e11582) (w 0x1a0c34988390dd2 0x1ba63df87d90cce 0xa043df86830b31 0x16663748205058a)) (q (w 0x1bec3e3c0c7190d 0x16643f5c7730dca 0xfc22ccc1490276 0x1f6441c83f18aba) (w 0x157407948578f92 0x3ce42b878f0ed6 0x212c41b855d1a31 0x1bdc50985a91016)))) (q (q (q (w 0x1dbc36286e11582 0x1b8a079c0f30f32 0x3282448c6cb16de 0x224420486ef055e) (w 0x13dc1c284490846 0x122c3df86670d26 0x3cc1a382491247 0x11043dc8a1281e7)) (q (w 0x1dbc36286e11582 0x20e41f8854a8493 0x122c3df87d90d06 0xa041248301068e) (w 0x1fac0798205058a 0x52c0a4813b0b32 0x11845ca80148493 0xfc4104801487e3))) (q (q (w 0x30606080630492 0x3272104c24b0a95 0x291414442498316 0x93410785950bca) (w 0x1eec0ce8b8115da 0x1a0c18087c9188e 0x1e8c3ec88390f7e 0x83e351864f0916)) (q (w 0x253c22983ed131d 0x92e20486cb0dc6 0x13bc1258b81155d 0x193c3df8693041e) (w 0x92e3ec88390d46 0x1dbc3708a450ded 0x20e4676824b0513 0x1ba43df87d90d26))))) (q (q (q (w 0x1b72125c7eb054e 0x1c343a6878f1a0a 0x1efc34187bb041e 0x1b8c2ae83dc841f) (w 0x103426f43dd8812 0x152c10882850816 0x2e0435d86d90ade 0x122c1ee87a30f42)) (q (w 0x1a4c327820f068e 0x83e3df86a30d06 0x1dbc3708ac113bd 0x92c3f580f3041e) (w 0x231c00a40f3854e 0xafc0a4814b01e6 0x18c13180c1057a 0x30bc3b940c18276))) (w 0x8465a48876841f 0x1f451f84611535 0x2cb443581d5037a 0x1eec1fb0402))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(10,11677712430),(11,33618574504571577917877892502930971455232577757224),(13,1558297154291458130),(15,127242025229758921382625287),(16,62871522110316105037914252),(25,16617053857904990317674203731435069449),(26,53198934889708114599313542),(29,3813882065134531181969828853543102339344777250),(32,126033247002113479417102347),(33,71333560143779537324466315),(34,544755279439118145865691332752),(35,6936745975222539288715),(37,91282533493058971835424782),(40,114363102224523),(46,8633868956249298886791),(49,9150548931494099533871),(50,100949106390483070995275783),(54,14942159963120948363279),(56,132505916383377),(63,113261375783055),(64,14362787991),(72,41210936217154370705146653362356994104),(73,63145348291007674442138442922430759006),(74,72846488431829688939323532),(76,41210489820906806433622178296437850159),(80,1035947771532460059),(83,1121529362954780832),(89,8458230325794783869908322737168410),(96,614091408353036327731996917854),(101,14351864157160289263626),(109,14020070494803673833564),(110,4722848418613416312911),(113,16174547089),(121,2765621837830482095634841998892399058680725536),(125,703177750965524787600633831443),(131,100065692762251),(134,14631010459),(135,14228791503),(137,7707632598611978024394049550786587),(142,7464521016090145384820854793568272),(143,14362787926),(144,1504246261309030414),(146,24764096606),(149,136901815607456),(150,103915929829537),(152,255042247670909129261018431505),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(175,14905419600110310195234),(176,95117554827398),(177,99515601338502),(181,194621209362531),(190,1679563),(191,10847144907794660253702),(192,10847144912192706764806),(200,8560329705972183711912),(201,1035923583082487942),(202,1035927981128999046),(205,7302553858654636807934968194465862),(207,40214015230224041072210711570341658666),(214,1049465169229701254),(221,792729753295634571),(225,95669055742090),(226,128654538801323),(227,128654404575370),(252,792729753094307879),(260,284384107951089109192711361750684151359496743438270498),(263,41210976791881935280580699381562064934),(264,74962293200719305290121384),(273,100616656650385),(276,1080963428250927248),(283,11289920813158069854226),(286,101717040849042),(287,133052988022930),(292,8929264567105543921839),(293,22655974095507974266018978747334786543891761250336),(296,124523639335178673135697940),(297,132503299317935),(304,14362787863),(306,930969599633468175430514532391),(324,86447051503457456257482784),(332,12765570287955625000989),(341,4665484095538454036331244881903664),(349,7464496240970078809195910940942384),(363,14794739153262386675778),(370,1711438234393477149),(374,12027664488512367419398),(382,1040455772629557383),(384,5030636814202585928513700313628728),(386,4746653366473757432139193024839814),(396,132502762291357),(397,1121528813870170278),(399,2028466290842674116885172300431366),(400,16712007849),(405,12175256455500821782538),(406,12175328513094859710474),(407,12175328519691929477130),(408,8486488679886492393677),(411,1058466322915647686),(418,1630361895557636173),(419,1035945570160394329),(422,127008023134409),(428,1941709),(431,995408229000396939),(434,16617236419400277716548393958296010781),(451,9187568551774012473544),(456,4193041014237967155953513137992385532415647761),(461,3468258124926527127566),(464,132506722099345),(466,14228791441),(469,1085494517279621265),(477,57491443542417847953778846112267059206),(478,916177787583101432530488442964),(479,12470512451469814947858),(480,12470512453668838203410),(484,299616854756740847033538379810),(494,614091408389758674696335048848),(503,34760011924706101771681818),(509,91280688606910400382230542),(513,10470162465),(530,136905506611381),(539,923341288442667156),(541,4169446089802174029838),(542,916150591401302634678472015922),(554,194620672491619),(555,194621209395299),(556,136355079839911),(558,15705358563),(559,16242229475),(560,16242262243),(562,517267416189078128189568511662750662230056),(588,3514715),(593,16711999657),(596,1085495617529675945),(604,63145347830451359732031829871780257818),(622,136904768708820),(624,13429734148749316948012),(631,1053959968669909081),(634,1089988765688963161),(638,8892398111550401233038),(646,31133049948876929757323281),(654,1103497919532032150),(665,9150418327107859185784),(668,8966135550450710519986),(675,3948013092328505204750),(681,9187564020133684224177),(692,10551960978765352484889),(700,28992077918),(704,14351864145614343323654),(705,8486466158039661658246),(706,14942159955973048975366),(707,14315123789751604543522),(708,517290349550164463064450039035319344791586),(709,3449143),(710,31435871654542306642878486),(711,1292559484488826894),(712,3547451),(713,3121523),(714,14499591230488700059682),(715,14647165183078376472610),(717,3481873),(718,3547409),(719,2351385),(720,3449113),(721,3416349),(722,3547421),(723,1802397),(727,576512431497625614),(728,3547423),(729,14794739135668052885538),(730,14499591248083033849922),(731,3187043),(732,3252579),(733,3252563),(734,1040435430053781679),(737,1288077324331491353),(738,576949579437753854169768378502),(741,28411527860064937077555214),(743,316946806048744545341571121166),(744,282280554095039643588122443794),(746,282276323961615250046836957202),(747,1630365194696540207),(748,14647165200672710262850),(750,16926990832651539952484374),(753,3547447),(755,3383611),(756,74962034594965423569748015),(760,1711434386572542012),(761,1035908187906162790),(762,3285347),(763,2028466291749516060052333485178886),(764,3285357),(765,116009685147786),(766,14942313105852063088706),(767,1089970077414260850),(768,15052993570294320398402),(769,247614002861602096447494873094),(771,3187019),(773,118211392749703),(775,136901815623856),(776,3514703),(781,3187027),(782,1080944184179867760),(784,810742502202245148),(785,7707914884910832174155544377737245),(786,2842967),(787,3449175),(789,3514711),(792,38690090857699611603779613),(793,2842911),(796,98968060395688),(798,1116972981198831736),(799,1035943925054292115),(800,1053922586415644778),(801,3209985700644520198170),(802,414381198463467542),(805,3023207),(807,3449191),(808,1414193508939915290),(811,3383659),(812,3984978645766543630350),(814,3948044635120968745007),(816,391846155748876313),(817,277331515939597768003812868140),(818,576509136654090295),(822,3481969),(823,284754017687187865070553219094),(825,103916265373852),(826,287236849347309189185243791398),(827,3449203),(830,297140974714950986839901093940),(831,103365838373009),(832,1035946125621264467),(834,4464634542775094181944),(835,3449209),(836,508965588073840688),(839,1310813),(840,10737918001),(842,1089990971021205705),(843,1089971726278901906),(846,508965588745044048),(847,3383667),(848,25569525854),(849,28186771550),(850,28455207006),(851,2842959),(852,128655277023401),(856,1288079527045734425),(857,117657408552993),(870,1080949679992348697),(871,80273610948632),(874,136901882732725),(883,172629432877085),(894,936862535503962251),(895,1121528813937361057),(896,819754099772031030),(898,927821796849270862),(900,963869287847886934),(901,981864992377716826),(903,74962293200719307437859016),(905,74962293200719307437867208),(907,101716839293074),(909,117109666349102),(911,10552618591730646515744),(912,1842008533760172038),(913,14832697501),(914,13960282269),(915,2454461274167221018898747011489826),(917,190221686366282),(918,1085463729074946190),(919,932356186829086859),(925,1116996623853338780),(975,133605361377478),(976,196819561537603),(977,196819561537571),(978,113813011112078),(979,1360113478899417105),(980,3383655),(981,16712097973),(982,9150512881256066572303),(983,31435871654541756417302542),(984,157236269940758),(985,783720353071489158),(986,2941215),(987,1121523315976560841),(989,931004058040897553765512183836),(990,126458467762203),(991,27717009502),(992,284382828535036324292290543885481227339552528817029160),(993,3481959),(994,38689869460746878073749542),(995,4722789869065521569817),(997,5030636817228700979763500968902807),(998,118211460325511),(999,316946806196426614562297086022),(1000,38690090848697360352673840),(1001,1950110317845626894),(1002,11142297321521979711530),(1003,1661854653933240358),(1004,28723642462),(1005,8043483048054286974990),(1006,28411490944058791521599502),(1007,11585384041230375272471),(1008,157236269940750),(1009,1360145914559586318),(1010,113812742217870),(1011,8929048386624566739079),(1012,136355885252793),(1014,132506722082992),(1015,13577348635934796931113),(1016,118211527385238),(1017,36574175489444981240283174),(1018,28411527860067136100843534),(1019,1121528814205984944),(1020,132506990739663),(1021,1044962122311065775),(1022,16174932128),(1023,963850593868234838),(1024,3481935),(1025,132503433453728),(1026,16174882976),(1027,232756908816962640674497576974),(1028,2842939),(1029,3416379),(1030,2580767),(1031,101167150661788),(1032,576512433376870426),(1033,2028448957264014187371642338213922),(1034,121510733422799),(1035,1040449725382910154),(1036,131957301846176),(1037,1085494516071653546),(1038,3481903),(1039,14362984543),(1040,2810167),(1041,1292563883072208918),(1042,2810143),(1043,28413003779752411122581526),(1044,1121528813870096557),(1045,8486326530506415587462),(1046,1292596318665228310),(1047,4722789847075960176654),(1048,38689426680315922522431502),(1049,3547439),(1050,103365838479520),(1051,3416445),(1052,3514655),(1053,1121529910227468455),(1054,120410952876179),(1055,14315123807345938333762),(1056,824241204979908742),(1057,132503769120943),(1058,14765645969),(1059,1085489020191482032),(1060,2213857014314992615446),(1061,3416411),(1062,1053938531213361290),(1063,1040449725382910094),(1064,136351321169966),(1065,2744607),(1066,10588854480660022738958),(1067,40213913768636052941908999926048342104),(1068,16107184152),(1069,113261375381550),(1070,117659421892654),(1071,7674777888649368436870),(1072,14631485535),(1073,3247018808625516978190),(1074,2454431560583041301546289728946210),(1075,1040432130981970062),(1076,8929260079443331440723),(1077,1085481321395232934),(1078,136354072559711),(1079,13208413754460270542886),(1080,136353267253343),(1081,136353804124255),(1082,118211795402899),(1083,9150670557827942449320),(1084,16443138194),(1085,100617059377294),(1086,126454307012635),(1087,576512431497592846),(1088,131957301846188),(1089,36574249303445074409619530),(1090,1414189110020775962),(1091,136351858475181),(1092,8634058125027579117706),(1093,1085496168627437740),(1094,8892384587557446713513),(1095,8486484158686758821927),(1096,14020615452899110780952),(1097,13688060625574446301264),(1098,1089998118048161993),(1099,38690090848697360352739384),(1100,38690090862210908685041720),(1101,16624574905800796888285198),(1102,3122240455364105195389349438561857214248787978),(1103,16616688715103144019930474951534026758),(1104,3416435),(1105,132506990542897),(1106,1715933587616432176),(1107,1666398390298755122),(1108,1292559484488859662),(1109,1053939081573400742),(1110,132505110683753),(1111,1414189110893363247),(1112,828761299295240348),(1113,1085468677347025052),(1114,132503500562588),(1115,1116988373153439787),(1116,132505379938511),(1117,12148146336),(1118,119857237147709),(1119,4722888963654916227154),(1120,3121467),(1121,96216797241383),(1122,927808048926761015),(1123,1040432681274704047),(1124,1666395090623021111),(1125,3481963),(1126,3984978658961488429082),(1127,103915594293390),(1128,96218677321870),(1129,13355929156955451023407),(1130,3984978645767348936730),(1131,3416427),(1132,1085495067505270945),(1133,132503769112745),(1134,1085481323139809415),(1135,614091408353126425563939930206),(1136,1044962122311188519),(1137,14698537120),(1138,16175038671),(1139,132506856513737),(1140,1711429987989159996),(1141,52178000143502066857554700177672364064),(1142,118211393167510),(1143,968387733030002838),(1144,1657386792460615728),(1145,247607957162471252242194317318),(1146,1040449725315760270),(1147,968390482010407111),(1148,14832853192),(1149,133605092679827),(1150,968388282987135177),(1151,9150670557827942711496),(1152,132506990534832),(1153,995413728840712327),(1154,136905439903956),(1155,113643749955257344492765209),(1156,16711614569),(1157,1121530463741853896),(1158,279805884750263087619675389990),(1159,136901547139241),(1160,132505044336838),(1161,136355885326525),(1162,14295916704),(1163,118211795484822),(1164,16174973137),(1165,3984978658960615907354),(1166,1679520),(1167,21270102383927486931137077454070743087),(1168,12349448352),(1169,337600321473265380624628308803728200900656),(1170,1558304301049831453),(1171,8486322025257252274310),(1172,819750799357165583),(1173,96218677125262),(1175,172626144370714),(1176,133056142303399),(1177,264947581521495545993851256846),(1178,544998783139381304),(1179,4722789871818260496410),(1180,1032477055560802594234395230234),(1181,157783945461786),(1182,1950089428668399638),(1183,3209985700644520198158),(1184,131955691208861),(1185,130307833176236),(1186,1630365194696540234),(1187,1121528813870244016),(1188,264946977058585738679263903761),(1189,1085496168627806416),(1190,129206845071506),(1191,1288081172622188566),(1192,85771570913304),(1193,614091710584567811828033904790),(1194,7674777888649368625296),(1195,100949475365900790123339790),(1196,14429085719),(1197,576512431497625622),(1198,1035925232752582790),(1199,7896035226496384778374),(1200,576512435457097750),(1201,27918336094),(1202,576524531226361948),(1203,11811659833),(1204,1802321),(1205,1121530463809020113),(1206,576512432705716250),(1207,4722789852024635015190),(1208,1666447872617250931),(1209,14430126215),(1210,1085496716772638891),(1211,13872784779737511657576),(1212,4169446095851568209937),(1213,10737885233),(1214,38689574254288305555890246),(1215,132505044336775),(1216,1950088878576943126),(1217,1035946125889749192),(1218,8486466158589753508040),(1219,2914918868503589240846),(1220,8486331036855090659496),(1221,28411823044005510519136270),(1222,70730683825120790760251596),(1223,13208413754460270772294),(1225,1711438234393354269),(1226,75264561576132708304052391),(1227,8560329705974331457736),(1228,576512433376804890),(1229,136905574195431),(1230,963874235381686358),(1231,1414189112973738031),(1232,1080992019110232231),(1233,940939013525417476617075908637),(1234,968374537145409671),(1235,127008022913159),(1236,11611119761),(1237,8634058125577939419334),(1238,127008023134415),(1239,4722789864667475001361),(1240,1288072926284955665),(1241,1695889),(1242,2951834874649145196561),(1243,101167217770653),(1244,16712106167),(1245,1288079522884927505),(1246,1044962122311327951),(1247,1085496168627699916),(1248,136903493353653),(1249,74962293209700666021634218),(1250,851280396406726710),(1251,38689611206324898136449053),(1252,828762948696940713),(1254,134704336044232),(1255,96768634388637),(1256,1121529914053157077),(1257,806214708352221210),(1258,1288079523354746894),(1259,1094501717474189519),(1260,9187564044875917402320),(1261,127558852591655),(1262,127006881423399),(1264,9187564044322335940742),(1265,119858445148206),(1266,1040449725516931207),(1267,96218677100583),(1268,62871780481830024744353926),(1270,12617777209),(1271,4169446096399176540186),(1272,455617247536057158073672007694),(1273,8855265913380808163472),(1274,113643749955257345633607705),(1275,1089990971021189321),(1276,136905439903965),(1277,190221619183645),(1278,1085496716772638893),(1279,15680799886141133815856),(1280,8523364151436311453843),(1281,14430027799),(1282,792729752087707787),(1283,2028466291749552967052931537059858),(1284,1666466567536140370),(1285,576504185160417297),(1286,8486488680436583743688),(1287,576512435188637721),(1288,14765260881),(1290,63145348291007674442215004116096057438),(1291,134706416484531),(1292,16712007863),(1293,1116971878398484496),(1294,127248629510947468810272790),(1295,118210788909194),(1296,73148498570860252624249006),(1297,118211594076231),(1298,1288077325875019790),(1299,127008760471591),(1300,10470252679),(1301,1089990971021230278),(1302,132503768924305),(1303,132506990485680),(1304,103915124400267),(1305,132503500488849),(1306,132503500464273),(1307,9150666051479267508390),(1308,127008022642823),(1309,1396179110161997846),(1310,1121529364297343197),(1311,9150670557827942441133),(1312,136905439977673),(1313,136901815623840),(1314,10551960996357739880473),(1315,100066766545042),(1316,8855486620551492485288),(1317,136905439715529),(1318,134706416484541),(1319,1085496168627699915),(1320,13208386729564038815782),(1321,1085485721589465289),(1322,75264635376617605081743542),(1323,1085495067505270953),(1324,86446239531432149898231830),(1325,8634058129426297249993),(1326,130303940468896),(1327,132505111208096),(1328,113812742193227),(1329,121510196502728),(1330,1085496167017054313),(1331,127008023109779),(1332,28413151371721600210911258),(1333,14228775072),(1334,1040453024655999183),(1335,680113918785617934),(1336,1094492920844198035),(1337,14765686991),(1338,98416425255046),(1339,579422437386256546727319519370),(1340,1040432681274695830),(1341,54408119017795615619891334),(1342,7933036814229268979851),(1343,3947873474142919671822),(1344,1040455773166624934),(1345,1040449725651321031),(1346,73148498413213370851410054),(1347,13651113095330943262802),(1348,616567288431679163471442337991),(1349,1062978720112394410),(1350,4722789847626051567654),(1351,1396179110161997862),(1352,127008023109782),(1353,29922832695026112912244742),(1354,128107534688406),(1355,136905573769377),(1356,599232499923529774631753007250),(1357,127008760782983),(1358,130873009199294453656182826),(1359,1089999768187879590),(1360,1121528813870399654),(1361,172627016982570),(1362,121509927714973),(1363,277328795044833386145847509058),(1364,1053963823470960778),(1365,1049465171377447046),(1366,118211594313875),(1367,14020102020550821240892),(1368,13651113095330943262770),(1369,1121528814205796553),(1370,113259361722383),(1371,13825851438),(1372,12322888959833724805134),(1373,111225898279992691517685777),(1374,576504186167099414),(1375,113260167282715),(1376,131951865233435),(1377,6774919088359350094984720541106190),(1378,1089968428347703312),(1379,1035926882221416550),(1380,810746351097077906),(1381,8633927503594411835530),(1382,810744701695393960),(1383,1089992620489990290),(1384,1094503917571063974),(1385,101716571013289),(1386,127008760193063),(1387,9150670557278186635437),(1388,9150634525731381903510),(1389,132506722140336),(1390,136123913954110099019494177768791812939782),(1391,1035929631335964806),(1392,12322906976431257542726),(1393,101716571005070),(1394,1121528814071316649),(1395,136901614207111),(1396,968389932053233811),(1397,8929278040516533821549),(1398,1089950282781990928),(1399,1089990964712218714),(1400,119860995817628),(1401,8486321992267675230262),(1402,72543592885147572009926800),(1403,121510666248348),(1404,119860257620124),(1405,136901010202784),(1406,118211594338450),(1407,96768768532615),(1408,75264561576132708304060583),(1409,13577348635934797389872),(1410,96768768688143),(1411,16175038676),(1412,12765628834750780792858),(1413,134704805445788),(1414,134704336085199),(1415,599232500292500700848365093064),(1416,1630362445917470767),(1417,136901480038566),(1418,14429773959),(1419,1117024664621293736),(1420,8117553796209653702795),(1421,74962293182682366792278184),(1422,121510733471942),(1423,74962330089703855699189910),(1424,1080981022584717456),(1425,1103483076057931942),(1426,136903627563158),(1427,38689906390266571559239730),(1428,1049465171444646094),(1429,55616786560469167678562438),(1430,96768768655499),(1431,1089972277175812262),(1432,74962292998031483535220909),(1433,132505177284623),(1434,128104850071694),(1435,128106460790951),(1436,1121514518809747640),(1437,1085467577835462710),(1438,1067481766359851174),(1439,103366375415984),(1440,8892389103801457828006),(1441,70428415458710739180142726),(1442,1085487371192443036),(1443,596758131149812001753678790812),(1445,13208337187767973437478),(1446,96768768458791),(1447,96768767614991),(1448,1085496718383251627),(1449,1058457524674879630),(1450,103916131229846),(1451,73148498417721920294600872),(1452,73148498440240468388593832),(1453,8486470661089399062662),(1454,1094501715057696903),(1455,74962293209700666021634215),(1456,101167351849095),(1457,130303940485286),(1458,16242204843),(1459,5030636809368985858139602275008606),(1460,1121530463808970936),(1462,1121523862846480534),(1463,1711434386572541981),(1464,136355213410394),(1465,9150675058121249792105),(1466,98967926202510),(1467,8486335540454650929254),(1468,1116991675178483832),(1469,833266548257185912),(1470,16309338339),(1472,1089988765688963158),(1473,13355924648408021327914),(1474,1094498968359288949),(1475,819751900949962898),(1476,132505849684171),(1477,1085487920679870662),(1478,8929273571555952459945),(1479,9150675030637351862389),(1480,4746653365566767892500893800775814),(1481,124806650757288),(1482,74962256293718160435437736),(1483,98967590600871),(1484,810742502202335366),(1485,134706416476340),(1486,8929151952371149840465),(1487,1090003059340124272),(1488,1117012564825276509),(1489,75264672265609850461593800),(1490,73148498557348902107201686),(1491,133605361377415),(1492,968375087236792467),(1493,36574286196931022201479193),(1494,544998783139414076),(1495,132506722099376),(1496,132506990534825),(1497,14630510616),(1498,13825204248),(1499,98967590600728),(1500,1053941280395296874),(1501,98967590625448),(1502,927840490828922958),(1503,8486430115490425069607),(1505,14631010331),(1506,10552519480648845754382),(1507,539789008703594854874414841870),(1508,75264524642109965081100456),(1509,15385638485552504651823),(1510,3948017612972643057686),(1511,14361747479),(1512,1053942371987087403),(1513,3948013085731368206353),(1514,1035926881885814886),(1515,1053908840372183095),(1516,1053921484755820559),(1517,1053921480796364815),(1518,73148498417721919891898528),(1519,1360145914559586321),(1520,1094495120404390089),(1521,28455084126),(1522,1396163716999208998),(1523,1288081174165692441),(1524,1819518574713471015),(1525,2914801762269296590870),(1526,117658281451606),(1527,4169446097500835807249),(1528,10551960974367507300369),(1529,1288079524361404433),(1530,222109000056931),(1532,101166882226237),(1533,508965588342390826),(1534,8929260077799500529814),(1535,986402681496125579),(1536,2596396045687462869207213706395682),(1537,12617973917),(1538,117658213859355),(1539,132506990280849),(1540,487304456093550977346198510397108112375842),(1541,13892845713),(1542,10738704529),(1543,103916131229862),(1544,1396207703839662130),(1545,16309207135),(1546,1288079526509010976),(1547,117658213859361),(1548,96768768688167),(1549,1049465169229701263),(1550,136905372541104),(1551,4722884448507866308634),(1552,1292596319000911898),(1553,8929052894624254124201),(1554,32644945142697762388041754),(1555,16174973088),(1556,132505983516829),(1557,9187564044322940010673),(1558,1089956879851757596),(1560,14698152093),(1561,1540282755446235158),(1562,1794205),(1563,1288108114348269600),(1564,702640709861343247),(1565,1558308699096408093),(1566,10551960991960700026902),(1567,828762946549137542),(1568,1080983767806246939),(1569,981897978934050843),(1570,599235523086525455803899707536),(1571,1693423836756484184),(1572,136905372786872),(1573,1932094270068727822),(1574,1117021362126258219),(1575,355821206349496334),(1577,8523413693231168274471),(1578,6161789040201474375727),(1579,108202698242195238399959087),(1580,13208332681419566997542),(1581,1080992567254687822),(1583,1080962878159519856),(1584,594245071879327059109264850984),(1585,1085496168627544240),(1586,1945625415553613884),(1587,132506721820832),(1588,98967926169768),(1589,1053955569616281615),(1590,1288081172622188558),(1591,708172432675113965813150113824),(1592,172630506594333),(1593,11585672299650516713519),(1594,91282533384915406173888526),(1595,1080992560945946667),(1596,8855364976073895190575),(1597,1288072926284980241),(1598,14352080346988189212690),(1599,85771570864144),(1600,8855139796090580492315),(1601,9150431837905935802488),(1602,981883686357368922),(1604,62265435670816832381779990),(1605,594273483259563623062188589078),(1606,62264992948959063352541206),(1607,10552465437452847923232),(1609,47831574618137),(1610,761937),(1611,5760432135305116150217077826986007),(1613,1288081172420829206),(1614,1089975026022015142),(1615,940906974040069925068044091452),(1616,940909392186893088302765359164),(1617,264947581558443103175523385358),(1618,74962367014717749997404358),(1619,9150436335458786189432),(1620,981888633891168346),(1621,86445796863617576397438998),(1622,136905506840759),(1623,1121529913381937335),(1624,136905506611379),(1625,132506721910957),(1626,69823804979456082334638231),(1627,1085481322334781613),(1628,1022435325195247754),(1629,8523364149786708156555),(1630,74962330121164173783793720),(1631,74962329968031890445811768),(1632,614090803558139171387154432151),(1633,133056410607785),(1634,9039994594235728453839),(1635,8596759265627716911160),(1636,119860592492571),(1637,86446239810655326795202582),(1638,8486349051803691532462),(1639,132506856513705),(1640,1094501717742641359),(1641,1121529913448792243),(1642,136905372786871),(1643,1878059871639937050),(1644,75264672256571311836741776),(1645,75264561576132708304085172),(1646,69520208325863988654358696),(1647,1035937327380496551),(1649,1094475326778867880),(1652,4464621031426389426256),(1653,130304208887976),(1654,7707914884910832174155544377737276),(1655,10552519480648845754390),(1656,14020579400460645400600),(1657,455617247536057158073672007697),(1660,71032029768737871476441222),(1661,66196326490279354777616518),(1662,601711403165096216353697955984),(1663,114856808282388700995469372),(1664,190771374735389),(1665,896339318646771018263444185116),(1667,3947819430396427452430),(1668,616567288431679146427065680016),(1669,8855491076861515391019),(1670,710650126732912641536348774426),(1671,4169446078806990471185),(1672,1080977173689663632),(1673,599235523196890619335517003790),(1674,9150436333259024638072),(1675,9150436333258219126812),(1677,13577348635934730281008),(1678,544998783139405853),(1680,5030636809368801341152669255581752),(1681,132505984000209),(1682,14295498909),(1683,119856431841313),(1685,34156102363155810025086990),(1686,86447125308448151752818735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209567,get4 s2209567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c488841f160d 0xe74283871308b2 0xfc6663850687db 0x1d4c3b8803b0f1d) (w 0x32fc31388010e32 0xf5c35186a5126a 0xee1f883851232 0xfc620482af0d95)) (q (w 0xfc61f882af0ddd 0x1a4c1f884f50add 0xfb4107803b0f7e 0x139c272855f0822) (w 0x5b45af818b09aa 0x2cfc1408acd07ba 0x52c0a488db1086 0x3040318015043a))) (q (q (w 0xe7455585068077 0x132c5b0807d1222 0x83e0fd8201165a 0x12c419b82db1689) (w 0xcde1ce850708b2 0x15cc2b784291859 0x257a1eec56f15de 0x13240ff807d0016)) (q (w 0x94c1078189066e 0x21dc0ee82b90422 0xec15e8249116a 0x5240a58015043a) (w 0x348201dc0630182 0x84c10b82810516 0x16f414582c68183 0x84c10b8b951726)))) (q (q (q (w 0x1e6421185f0841f 0x2542124c9230896 0x33b408e824b0282 0xa9c3df86670d26) (w 0x215c09e86f28497 0x92c07989510d9a 0x30416382630436 0x8140318015041e)) (q (w 0x1a84124424b8076 0xa9c102824b068e 0x5410780c1058e 0x3ca124c03b00c6) (w 0x1bec37286c90286 0xb1c10d82630492 0x18c00a820f0182 0x2e3c5d540f38076))) (q (q (w 0x2b1c5db8c5f16f2 0xb1c07982b5133a 0x83c10982170182 0x30601d8063002a) (w 0x2242079c3011979 0x108c3508ca10812 0x92615380f30896 0x1dcc3728a0f0df5)) (q (w 0x22ec5b382b70492 0x30416582810592 0x2d940fd42498076 0xa3c1248b950316) (w 0x18c00a80c10596 0x22ec56640c18076 0x9264018015043a 0x8841648b310029))))) (q (q (q (q (w 0x18c01d80c10492 0x2edc3e386208077 0x20e467740c18e12 0x9ec05f855b0fb2) (w 0x524060c0c10476 0x84c10b82c10276 0x92e031803b002a 0xc0634e8c9511d1)) (q (w 0x122c19bc4ef07e2 0x291437943ed912e 0x1bea1f8c76b0dba 0x11063b986e5148a) (w 0x1bd41c880830d39 0x31c522887f0d5a 0x20e43df86830cce 0x20c09a44cb8fb2))) (q (q (w 0x1aec602869d0722 0x1a0c33384cb0eda 0x132e3ec88390f7e 0x1a7409a80831605) (w 0x1b2c36f80f709ae 0x1efc33384cb0d56 0x1e8c3d087d91072 0xcdc351864f0916)) (q (w 0xfc414484410916 0x1a4c41c81490296 0x4ec2ac87bf0fb2 0x29bc13f42898076) (w 0x231c1478b950a42 0xa240c5820100be 0x18c00a813b0496 0x273c048424b8076)))) (q (q (q (w 0x30219bcb770513 0x92c16582170426 0x30601d8063002a 0x24417281c906c9) (w 0x1c343a686f30792 0x125c24a85310a5e 0xa3c2a7854d112e 0x311c06082810516)) (q (w 0xd963df86930d06 0xf26172855b1741 0xfc63cb86fb09ae 0xd9414083ed068d) (w 0x1a4c2ac83f10182 0x2ee21b2c03b0f7e 0x85c10982b50576 0xaee16582c7040a))) (q (q (w 0xa3c1458281066d 0x113c1c2869c866f 0xcdc245889709de 0x18c00a82bb0502) (w 0x329a15dc7bf0cce 0xb2c16382170426 0xa3c5bd8288866f 0xaec19b82810516)) (q (w 0x542ac83650513 0xaee125803b00c6 0x72443284d91325 0x2442a785310a5e) (w 0xa04145828f120e 0x1a4c34186f70182 0x1e343a887150f7e 0x102401d85590f26)))))) (q (q (q (q (q (w 0xaec3b7879b0dc2 0x84c15a8c5e8183 0xd9616582c7042e 0x244220c2b71069) (w 0xd94140828b051e 0x5415d80c106cb 0xf4a060c24b00c6 0x14942ad80ad122a)) (q (w 0xae412f823b04f6 0x92c16582c70426 0x18c00a855908ba 0x119415542bb8076) (w 0x153c29781c9092e 0x1b741a389070122 0x15641f883ed0ed6 0x1efc34986830496))) (q (q (w 0xa3c14582810076 0x1b3437040918576 0x24606080910557 0x542ac824b0512) (w 0x2441b280630076 0x2461258063002a 0x62c1648b2d1595 0x92c04880c1841e)) (q (w 0xec03180150ab2 0x22d458d82108123 0x1f6a125c21d1086 0x7fc52e805f0276) (w 0xa3c566887703aa 0xa2610e824b0516 0x222c10881a51155 0xd1e0a483188577)))) (q (q (q (w 0x156c10e82bb0512 0x2442ac8063002a 0x2d7413f42898076 0x8740c5820115fe) (w 0xd94435807c86cb 0x71c0e982c9011e 0x7ec59682010a0a 0x5410e818b167a)) (q (w 0x2442ac80630512 0xadc15d403b8076 0x5410e88430496 0x2f644f840638ab2) (w 0xa2667986c88123 0x4721e9ccf30d81 0x199c14483d319e6 0xa2609d814b0f7e))) (q (q (w 0xfb610282c1002a 0x13dc1f8c385089d 0x125615584658916 0x10d4219869505bd) (w 0x125e48e844f0896 0x8345768aaf0d85 0x137e537827a8997 0x10f4362822b00ce)) (q (w 0xa2409d814b0996 0x258c45087bf0d26 0x52c10686c88997 0xb1415384cb0f36) (w 0x44c09a42898512 0x1e2c36086f300ce 0x132e5b9848b0a8a 0x132c2798aeb0a95))))) (q (q (q (q (w 0x1efc34986830cce 0x21fa265c7d91072 0x114c03388bf12b2 0x2e7c3c9878d0d8a) (w 0x192c23a44ef8f32 0xe0c1c282e111e2 0x114c59344f586fe 0x346c62f45458a52)) (q (w 0x85c1028ac71772 0x122c5ea454d8426 0x166662f8b8f0a96 0x522f2c2e11405) (w 0x2d5a144c2cb0512 0x3372325cb2f0342 0xfb4163864b02ce 0x4942a642898512))) (q (q (w 0x496109821718be 0x1bd21f6c6230de5 0xfb458184d7129e 0x199c2bc85b10292) (w 0x153609d87bf0d26 0x258c450843d017e 0x316c1c28bfe8c47 0x122c5818abb09ee)) (q (w 0x199c0a483ed023a 0x5642af87bf0d26 0x188c34b818903ea 0x8141158239087a) (w 0x258c45081250436 0xc2c30282ec82b3 0x26bc030872108e2 0x1e3436284530f8a)))) (q (q (q (w 0x193c3cc87510f26 0x1864ad887f0d46 0x188c0b681510a9a 0x56413d8279017e) (w 0xa2410d83e90276 0x19020acc03b040a 0x135c62d838517fe 0x122c5818abb09ee)) (q (w 0x1c54155806085db 0x4742af80bf05da 0x9ec5d4816d03ea 0xad46078ced134a) (w 0x56416382a704aa 0x4943df86670d26 0xa2410d820507d2 0x104419540618076))) (q (q (w 0x123c2cb855f0c12 0x12f41c781b30372 0x2fec33388cb09e6 0x135c3448bef0482) (w 0x1b2422987bf17c6 0x1e6c3c8879716f2 0x1843ce871d0f12 0x81410b821b0426)) (q (w 0x288c23940618512 0x8fc0b682770162 0x1bd20acc255165e 0xbb65dc894f056e) (w 0xd9c184852f0c05 0x23a434e856f0692 0x1bd2185c01909ae 0xc2c176894f056a))))))) (q (q (q (q (q (q (w 0x11c4239887f08c6 0x9e405f816d0306 0xfa4245815904f6 0x1efc34985790b62) (w 0xbb615386a30c9e 0x9e41ed816d1811 0x114c115822f117e 0x2eb42b784d909b6)) (q (w 0x1d445cf8793087a 0x33b417687990e2a 0x1a8c34988a10c9e 0xbb615387bf12c6) (w 0x11c4247848d1025 0xd140d98c9d02da 0x15cc25f852d0a56 0x1a4c3e188cb0ade))) (q (q (w 0x1efc5f184d708a6 0x1e243cd87910f2e 0xbb43ce871d0eaa 0xb2c162813b054e) (w 0x186030803b0512 0xfb424a84cb09dd 0x1a4c2cc8497043e 0x1efc07986670d06)) (q (w 0xa0401d8125002a 0xb04102828f0516 0x2dec46f428980c2 0x125a144c0610512) (w 0xabc61642ed8292 0xe1422781490602 0x14a4575879509e2 0x1a0c2a586930cce)))) (q (q (q (w 0x184140848b0f7e 0x1a4c17683ec8617 0x10b44b243678f7e 0xbb443286f709b2) (w 0x10f42a5840b045e 0x1d445cf87930dc2 0xd9c18587990e2a 0x1a0c45085990392)) (q (w 0xec3df896301e6 0x184147828b0502 0xf7c29688128617 0xabc172856f068a) (w 0xadc0a482c8868b 0x123c24683450df6 0x135c3c487550e3a 0x1efc34981c908a6))) (q (q (w 0x11c21a2cbe31196 0x12fc0d783451832 0x135c22987c31196 0x1e5c46f8b7917c6) (w 0xc2c3ce879b0f22 0x184145828f0512 0xa2615a8c0280c3 0x81c16282a70f81)) (q (w 0x135c58187ef040a 0x156c637430b8a16 0x113c1a2c13b0296 0xb2c10284f7070a) (w 0x122c131830b068a 0x199c2bc85910b62 0x258c46b87bf0d26 0xa9c24583008617))))) (q (q (q (q (w 0x20e04187e0868b 0x2c0c10283450589 0x2fc4dd434589ae 0x326c07b87de86cf) (w 0x1de41b386de871f 0x8ec2ad811d04f6 0x47610281250436 0x15e42c885b1071d)) (q (w 0x52437a438f8dbe 0xb2c16282a7071e 0xc2c00a8345023a 0x1efc2d886670d26) (w 0x2a7208ec0610af2 0xab60db8589055a 0x9ec3bb83670db9 0x86c11d855b0d82))) (q (q (w 0x8141568015158e 0xab62d8870d0a16 0x1ddc21481490de5 0xb1415388e90ab6) (w 0x232c34982ad0596 0x2f8c2bc87bf0cda 0x476030811d0f16 0xb94214855b0eed)) (q (w 0xc2e0db8a9c855b 0x1f7c64d4345802a 0x1bcc36e887d071f 0x1dec1b386e087bf) (w 0x8ec2ad86c504f6 0x1bda1b3c1250436 0xa9c15782c70292 0x8141b380150616)))) (q (q (q (w 0xd9e2bc85b10f26 0x1bdc3708ac1071d 0x5242bc85910b62 0xd9c16582c5054e) (w 0x119208ec061023a 0x5a1b3c7bf0cce 0x1624206840b02ba 0x1e043c586dd123e)) (q (w 0x1a4c46b83670e1a 0x1efc4b188330cce 0x98c09280150af2 0xa2c14080610a16) (w 0x5e08e82c1040a 0xabc37880830d59 0x4ec180814b0292 0x13cc2ad844f0d3a))) (q (q (w 0x19b42d88693070a 0x2f8c2bc87bf0d3a 0x20e245806109ae 0x33bc1578429192d) (w 0x4ec0a486f5020a 0x8ac29241258ef2 0x10e437a83c50dce 0xb2448e844b056e)) (q (w 0x149c2ad8779024a 0x16942c886830a96 0x15e43df88970b62 0xec04186df1772) (w 0xa2c140806108ba 0x122c00b811d051e 0xb2415b8bd48107 0x1a4c15686f30292)))))) (q (q (q (q (q (w 0x20c3c584d70f7e 0x474147828b00c2 0x12e44cc4017802e 0x156c3bd842901fa) (w 0x1efc3498793055e 0x52041c9631096 0xb24102821317be 0xadc4d486c50292)) (q (w 0x15e441980830dee 0xa3c00b879318be 0x5e030811d0516 0xd12041c3c90df5) (w 0xb2c19b82a7040a 0x4762bc8149058e 0x31342eb846d1519 0x81410984f3002a))) (q (q (w 0x2de415b81490592 0x20c08e828b051e 0x1efc33688cb0d26 0x1e6c3cb84d717c6) (w 0x5e03080170f22 0xae2030c2290c95 0x2624041c16702ca 0x18603082c502b2)) (q (w 0x47636389a30d79 0x10a407e80b30bfd 0x152a092c84b1346 0x14a44a7839101ce) (w 0x474092877d0db6 0x4764258be30cda 0x1ab42a580e71375 0x1eec61686cb0de2)))) (q (q (q (w 0x84c10b811c81cf 0x47609d8205057e 0x56413d80bf19dd 0x1574073811d058a) (w 0x122c3d087a300c2 0x16c45f187c30276 0x1a4c34185790b22 0xf7a08ec9630f7e)) (q (w 0x52c08e86f3055e 0xec2bc85b10b22 0xcd457a411d802e 0x13542698cf902c6) (w 0x15743df869307ba 0x26244d2821b03e2 0x68415c82551752 0xb2c1538c9d03ae))) (q (q (w 0x117c00b803b058e 0x2b044d886c4824b 0x10a42ae877a82b3 0x1bdc15786f7175a) (w 0x49408e815d8f32 0x47600b8559002e 0x34b2092c14b00c1 0x1b020b1c5290aba)) (q (w 0x152c245887d17e2 0x16c409d814b02c6 0x58e3df86830af2 0x1e3c37986310eed) (w 0xffc1d882e110de 0x15740b6827507fa 0x58c00a81bd03f6 0x1efc3e186830b32))))) (q (q (q (q (w 0xa0400b803b17c6 0x474160828f0516 0x13c20aec01702ba 0x1e8c2a584f70e4e) (w 0x2eb20b1c48b0f42 0x58c3c786f3055e 0xe142118891081a 0xa04079844f0896)) (q (w 0x19b43df86930d06 0x4740ae8be30f86 0xdc4437875c81e7 0xffc18e82e106f2) (w 0x17c0b6827509a6 0xb240ff81fb03ba 0x3cc00a8213037a 0x117c5f188010f86))) (q (q (w 0x5743df86830b32 0xa3c145803b002e 0x2eb2079c11d0502 0x112c157811d8846) (w 0x57407987990dee 0x5760de81fe81e7 0x113a0b1c3c51305 0x562156caf917c2)) (q (w 0x1b9a0acc13b0296 0x156407943018456 0x59c61140f3802e 0xec17680f2866b) (w 0xbb615a864a81e7 0x14e02a831d00a5 0x15600b855901e5 0x15e42c88a15002d)))) (q (q (q (w 0x258c42587bf0d26 0xbb416540f380aa 0x2dc2176c337058e 0x5403381410fc2) (w 0x1b944d484410d92 0xbb4145828f16f2 0x15e42d880f30292 0x5c2ac8055002e)) (q (w 0x2a440d287ca802f 0x1ab202ac9bd1502 0x1b1c3618aed0226 0x1f4c64089f081e7) (w 0x1540a58ab50af2 0xffa089c13b08c2 0x133447a805f14de 0x69609d82f900aa))) (q (q (w 0x69419bcab50fb5 0xec089855d0296 0x44e00a813b002e 0x24d404580e50dbd) (w 0x3cc689838d17de 0x1a4c09a8c81157e 0x15e43df85b10b3a 0x83469540e5956a)) (q (w 0x1540728c8c81e7 0xd6c02d40e588c2 0x78447a837b0086 0x133c26684c51726) (w 0x157419b82f900aa 0xb0415e814b01ca 0x44c140828b051e 0x4ec00b803b002a)))))))) (q (q (q (q (q (q (q (w 0x44e40682a08087 0x17c1608a6f14f1 0x1184267886703f6 0x4ec021818b172a) (w 0x16ba021c0171986 0x52c56086c500ce 0x1f820d2c13b002a 0x3f459780b30b52)) (q (w 0x17c2de82c10852 0x157443381fb0ef6 0x62c5ca8461099e 0x330c02186f7034a) (w 0xa82021c13b002e 0x26b20d2c2af01ee 0x35442f8399194a 0xcdc2ad82f912a6))) (q (q (w 0x5409d814b0ab6 0xcde01d80170086 0x231c2908217146d 0x9fa1a2c18b04f2) (w 0x2e5459685211972 0x62c1a2828f0582 0x5c01d8043066e 0xc2c63581ec8087)) (q (w 0x4f437c430b9066 0xc2c2bc43378dc6 0xd6e00a846100aa 0x15467c8cbb1971) (w 0x1bb44d1875886cf 0x1a4c42581ed00ea 0x1efc4b188330b22 0xd9c64483370af2)))) (q (q (q (w 0x2ea405f835b0aba 0x5b40c7825516aa 0x311400a8c9d0572 0xb2c153820503ae) (w 0x10c00b803b058e 0x113c3f883ae86b7 0x39464580bf123a 0x39623080550806)) (q (w 0x3dc1b3c07514fd 0x18845dc8bbd055e 0xe921bcc205043e 0x113c660838f922e) (w 0x5c0728461051e 0xec1ad82810086 0x9d41ff40e5802a 0x1f6a1c8c2f9090a))) (q (q (w 0x12cc1c88ab50806 0x32121e4c55d15f2 0xf7631085ff1a3a 0x1be43b188551935) (w 0x112c2118bad0dc6 0x121401a82e100be 0xe3c05f827501aa 0xa9c0ed844f070a)) (q (w 0xa2c1ee821f0592 0x2be42598391051e 0x54072855d0792 0x5c01d835b051e) (w 0x335c3af40e58086 0x3dc6558beb0b52 0x1b7c1b386d686b7 0xd6e07b835b027a))))) (q (q (q (q (w 0x197c68184d70ded 0x302c1ad86f50616 0x9ec2ad816d017e 0xae411d8c0f0452) (w 0xb2c153820503ae 0xc2e00a8559058e 0x3344242827512a5 0x148451b435b85f2)) (q (w 0xd9e64680bf04fe 0x32041648d0d1789 0x5b45e34391840a 0x2ad4201839106ce) (w 0x20041b78c9e86cf 0xe462d485ad106e 0xb841c88bc30271 0xf1422583f90846))) (q (q (w 0x35401a805f074a 0x113c1c2838f017e 0xb24153867303b6 0x54147828b06f2) (w 0xd6c2ad836706f3 0xc2c14782ad0966 0xec0728559002a 0x19ca072c043002e)) (q (w 0xb2c16481fb03a6 0x10c072818b041e 0x3960a48043802e 0x349448e889505bd) (w 0x81462a8bb8855b 0xb1c16582b5193a 0xec072849686cf 0xb644c643918086)))) (q (q (q (w 0x33441ad84b3162e 0x151c5dc435b8ab2 0xf2615382b71952 0x147c21b834d05bd) (w 0x9d40698a37017a 0xffc48e8a82817b 0xa2c1e48d25017a 0xa3c1ad855b156a)) (q (w 0x5c2ac803b19fa 0x41461240bd802a 0x1b0c35e82a709ae 0x81463c820d0592) (w 0xa3c1ad855b017a 0x5c2ac803b19fa 0x8145e940bd802a 0x1dec15b81410592))) (q (q (w 0x1e4c62f86e10d8a 0xa2c147855b017a 0x5c2ac801519fa 0x2cac31c8278817b) (w 0xb1c06a80d3056a 0x88c668835b12a6 0x156c1e4434d9352 0xad41028bbd00ea)) (q (w 0xf264d482c70596 0xc8c46a86910cb1 0x321426b8075020a 0x156c62f8bb9177a) (w 0x26a41a683c90516 0xe442ac80bd0446 0x5c01d801501ca 0x85c46340438086)))))) (q (q (q (q (q (w 0x2cb465c40bd851e 0xd1413f80c10582 0xe44060c45b0a42 0x10c0c580bd172a) (w 0x2852021c0170076 0x16a4405884b106e 0x19c3fa8135189a 0x1bec36480f7041a)) (q (w 0x1e6c09d81490296 0x1132072c0430e6a 0xe6c21180bf071e 0xa9c68b80f713de) (w 0x1d407986c91906 0x1e5c62680550eca 0x330c39a879b08c2 0x20dc1568092868b))) (q (q (w 0x4d42d4880b1096 0x19c37281050282 0xd142ae877f0d92 0xec00b873501ca) (w 0x4f437242ad8086 0x302c3b280750fb6 0x320c68a80430df6 0x3941a2855d055a)) (q (w 0x1cd400b803b1986 0x205c3b240e58086 0x19640798385063a 0x135c10680670876) (w 0xd6c2ad8378855b 0x1b240a582230616 0x1e6c2ac8797055a 0x5c07280430e6a)))) (q (q (q (w 0x320c1118d150076 0x1e5c15686c90296 0xec39a80e50ab2 0x396021879b002e) (w 0x212c41b81490125 0x4ec3f085a91016 0x7ec3bf805f041e 0x11845b2855d10ce)) (q (w 0x10c05e818b146e 0x28dc060801701ca 0x5c072818b017a 0x25c41fe40178076) (w 0x2ad443f80bf04f6 0x141a021c9631142 0x24e0b38225171a 0x9fa021c5290085))) (q (q (w 0x201434040c1962a 0x2f5422988bf0ffa 0xa2c5dc85ff171e 0x144c229809081cb) (w 0x2464b188a10a52 0xf4c04881a50df1 0x8ac12a82c5040a 0x164445a898916ae)) (q (w 0x141a048c0150af2 0x2ff2107c1371666 0x152c244820f017e 0x20e43df86830a52) (w 0x1e52107c0150fb2 0x83c156c6f918e2 0x164404882810582 0x52c0a480150af2))))) (q (q (q (q (w 0x8e454c430b8276 0x26240218b57073a 0x296405f8d2d116a 0x5409d87d91072) (w 0xf72021c30b0aba 0xa2c14782c115ae 0x15740a581490086 0x10e01d80170616)) (q (w 0x2ee2185c28b136d 0x83c110862118e2 0x5404882810516 0x24600a82ad0806) (w 0xeb4153811d0899 0x541568091145a 0x2462bc85911006 0x319c1ee828b17b9))) (q (q (w 0x2442ae8af90962 0x10c01d80171006 0xec07283668123 0x39600b83191006) (w 0x112c4c184351441 0x3942ae87fd100a 0x10c048803b002a 0x20e46364043802e)) (q (w 0x1bec36487d900ce 0x24609d81490296 0xbb2072ca150bd1 0x164407283190a66) (w 0x1f642bc86930932 0x1cd404888030f7e 0x2ad2021c0170086 0x24602f8b33109e)))) (q (q (q (w 0xae4200847b1965 0xb1428a82550762 0x9ec13e82050456 0x2fc4b188a113e2) (w 0xf0c56d411d90fe 0x152c244820f87fa 0x2fc08e82810582 0x24409d852910fe)) (q (w 0xab43df86830296 0xbb62bc85910abe 0x20e4176855d1789 0x52c048813b0fb2) (w 0x14bc29885d485db 0x10a407d89fb0ae2 0xab40d2855d0efa 0x168c405884b106e))) (q (q (w 0xabc07b81350b52 0x2dba156c6e30df2 0xbb401d43458852 0x52400a80170086) (w 0x212c41b80e485db 0x3dc09a85a91016 0x5240a586fb0122 0xec09d82ed0e6a)) (q (w 0xf72072c0170086 0x112c1fe8c67083a 0xa04145854b0912 0x1a0c05f8529023a) (w 0x100c15687bf10fe 0x330c1f482630122 0x14140ef8672823b 0xeac1d682cb0042))))))) (q (q (q (q (q (q (w 0x474010ca2d044e 0xec02180e51986 0xa9c4e9411d802e 0x2eda0efc2c704f6) (w 0x77c140893501c2 0x20e43f08139017e 0x113a0efc1050fb2 0x30c464242ad9666)) (q (w 0xab418c830b03be 0x47418c830b0bfe 0x5c02180e51986 0x10c447382de823b) (w 0x2620efc55d085e 0x77c21182630042 0x2de204cc0170896 0x47404c83190616))) (q (q (w 0x10c66180e5002a 0xa3c4594043802e 0x2ccc46c409982ce 0x2fc56c8bc511d6) (w 0x20e42c88c6f14b2 0x4ec01d87d90af2 0x39600b80990296 0x39208ec80d17e5)) (q (w 0x10c00a85590ab6 0x221435640e58292 0x29645e280670252 0x15e441c859118de) (w 0xbb620181298fb2 0xb2c28281dd0ce5 0xbb45168227075a 0x1564072855b002a)))) (q (q (q (w 0x1f8a176c043002e 0xa9c1648205055a 0x6dc00b81051332 0x32121a6c5791066) (w 0xc2c5dc834d0ab6 0x39440182ed0632 0x5c0218559002a 0x16fc000818081cb)) (q (w 0x60a885950ba2 0x423184671621 0x7bc0e78245032e 0x6dc3f1899f0546) (w 0x13842fc85d28003 0x6c41a7824f046e 0x46407d85730ae2 0x69421482a30236))) (q (q (w 0x60637a86df055e 0x221437841978002 0x20745e181970ef2 0x168c40588d7106e) (w 0x65e5e285a90b5a 0x13b4131814b0122 0x4ec00a846b0a16 0x207400041cf8ab2)) (q (w 0x16a42d6880b11ae 0x73e0a481ce8003 0x840488403032d 0x11ac28584ed04c6) (w 0x73c00a8559199e 0x41400040218ab6 0x5ac2b5865c8003 0x174c10285f50cb2))))) (q (q (q (q (w 0xa9c12282370592 0x6dc4cf82a3013a 0x2b541b84091820a 0x17b440e880103de) (w 0x2a445de83230122 0x4140008139017e 0x2ee464281b7055a 0x8418c830b1726)) (q (w 0x333c2ad8015039e 0x142c2ac80e508d6 0x5c01d82630086 0x9d458f820e8003) (w 0x21dc2af824b167a 0x137a010c21d0132 0x7fc129828b00be 0x8456b84c9159a))) (q (q (w 0x410e809910ee 0x8609d803b002e 0x82021c28f0669 0x297412440218292) (w 0x78c02188770042 0x8600b8001043a 0xb7c048c3c507f9 0x9d456c85070fe2)) (q (w 0xa3c51f84e7167a 0x842ac80630576 0x410e81e30076 0x2a6c03e4021802e) (w 0x2802031cb651502 0xd940ab807d07a2 0x1414164808f00c6 0xa2c5668ceb03a6)))) (q (q (q (w 0x80459680bd118e 0x874010818b03f6 0x601d80170002 0xa7a00bc9c91311) (w 0x2132010c2a7035e 0x5240ac403b82da 0x23e4a786f280c7 0x20f204ec1831659)) (q (w 0x76444040bd81a6 0x1e40ff8a8b06fe 0x1a5a072c1c10676 0x1d62058c27f0162) (w 0x1a9c570415992c2 0xf5416d8b5a832f 0x13f426941cf87fa 0x70419d807906fe))) (q (q (w 0x27610c809c8383 0xdec16c835511fd 0xdd419e41d99356 0x1a5c011884c841f) (w 0x1c002855b0aba 0x156c34b42198312 0x916221876c846f 0x207c14889b31a11)) (q (w 0x92c5c4897e8497 0xbf42ad881f0432 0x207c2ad855d08c2 0x10c458383868497) (w 0xffc1e182f705be 0x3544d383fd174e 0x93e430824b8496 0xab621f84450eb1)))))) (q (q (q (q (q (w 0x93c06a83ff05f6 0x2374387424b8496 0x67a127c97f073a 0x15742bb86ef055e) (w 0x67c0a488e2833f 0x21cc1278443036e 0x1574122885d0496 0x118417e855b103e)) (q (w 0x67e40f855d0ab6 0x67c0128023046d 0x11320cfc219000e 0x182a11bc4330292) (w 0x11143ae424b81aa 0x3545d28972849f 0x67c06a80070fce 0x11143b042bb8ab6))) (q (q (w 0xbfc1e68a9e85db 0x67c15d818f13ca 0xaee430819f8aba 0xaea17bc43f0eed) (w 0x67e0cf82ad0496 0x1c2a125c4450e09 0x2bdc4d042bb887e 0xbee0a48a191626)) (q (w 0x343a17ec43f0ef5 0x1de439486bd1786 0x43c1bd42ff887e 0xd360268380866b) (w 0xcd61e283f70669 0x52c21f88bd05fd 0xd3419a42ff8292 0xcd61e2810f07ee)))) (q (q (q (w 0xd3e156807905fd 0x149413b820305fd 0xd3c1af843907ca 0x112422782ef0e4a) (w 0xcd42ac805107f2 0xab40cf80d30576 0x2dd40dd800c869f 0xd6e11d85388377)) (q (w 0x6ee17f887b0375 0x203a1b2c5351215 0x10d41f2852504e6 0xddc1ad81bb0896) (w 0xcd41a7810f07f2 0xaec17e855908ba 0x21840cf80d3055a 0x24408741bb8ab6))) (q (q (w 0x20ac19986fc8123 0xff41e2852305be 0x67c04888fb0576 0x156c43081bb11da) (w 0x1ffa0ddc55b055a 0x110c3b542738886 0xd3e221876e866b 0x1a1c33386930411)) (q (w 0x2514205865b0cae 0x135c24585771106 0x2ba41fe420988a6 0xec41fc435b91da) (w 0x1a7c4c78a8705c2 0xd9e22986930f52 0x1de21bcc43f0ef9 0x10fc35e4391887e))))) (q (q (q (q (w 0xd9e1b380da8757 0x1d7a1e4c4450ec5 0xec454343d3888a 0xf7e506838687bb) (w 0x2a1a1b3c52906cd 0x10062bb856d0b26 0x1a1c2a582810249 0x15b434986990f52)) (q (w 0x49624581bb0aee 0x4ba1eec3dd07f1 0x16a402f827b017e 0x20dc2c1822b0502) (w 0xc742a2856f0d0a 0x30143778209055e 0x238c09d81490db2 0x1c1c3a587690ee2))) (q (q (w 0x110c26b848b1702 0xcd41a7824510e6 0x6ec0cf8577103e 0x52408542098aba) (w 0xcd60ff871a8217 0x1be42c888850e35 0x5b422986710406 0x135c3f987cf09e2)) (q (w 0xcd2205c48b0aee 0xcd62bb8205041a 0x80c09780670e35 0x2434338816d0b62) (w 0x102c361833509ee 0x102e2ae85770916 0x1364206828718c1 0x15242a58243039a)))) (q (q (q (w 0x1a0c0d282a30ade 0x19343d48591106e 0xabc2bb846f0ca6 0x1a7c30f83bc839b) (w 0x8bc34981b30b66 0x15dc2a2856f119a 0x1a7c12841b388a6 0xa1411780b7077a)) (q (w 0x136441f8c610c36 0x124c24881b309b6 0x1e641578453039a 0x1e143708793173e) (w 0x102c37b87150ea2 0x3c40858109009e 0xb841b983770842 0xf0c1fe83f9017e))) (q (q (w 0x157420881bb07ae 0xe1410480bd07d2 0x112c09d8449073e 0xfe2085c449021e) (w 0x10c4217841d11ee 0x13d44f3871a8367 0x13c37d83351236 0x10840a4837701e2)) (q (w 0x114c19c83c307f2 0x18f4364810f09ae 0xe7c3cd87970f3a 0x6cc224844b0216) (w 0x15740dd819f0aee 0x2292085c209017a 0x42402783ed066a 0xf0c1fc842106ee))))))))) (q (q (q (q (q (q (q (q (w 0xe141cf810f0d82 0x15743c585770892 0x17cc0d983390f1a 0x67c05e810b0f22) (w 0xf72085c2090376 0x1f3c33382e10d3e 0x108c224838509e2 0x114c294836709ae)) (q (w 0xf4c1e488710916 0x824085824f05da 0x42e2ae81bb0aee 0x6ce29d829119b5) (w 0x11241cc810f1216 0x24120e6c10b0376 0xfe2104c10f1686 0x107420f82091512))) (q (q (w 0x6ec0cf81cd085e 0x107459441cd8216 0x292c48284490413 0x73440f83df05b6) (w 0x25da085c1bb0216 0x5943358b570d0e 0x135427584f102d2 0x3941c187b31516)) (q (w 0x67c2bb855f0676 0xe7c1c282f70916 0xab417e8449072a 0x6ec08583790a52) (w 0x135c4498a86839b 0xfdc54242438aee 0x90c1c880e5039a 0x21841d883c70576)))) (q (q (q (w 0x43c1c282f70916 0x67c15682fd0892 0x6ec08583790a52 0xbf410683aa839b) (w 0x5244bb80608487 0x199c33587a90d0e 0x3944f1824309ee 0xbdc24585770abe)) (q (w 0xab4224839f070a 0xaec1bc85290896 0x7341fe819f01a6 0x42c43081bb05fa) (w 0x2c40fb8a8a80c3 0xb7c069863f06b2 0x298c1f0894d06fe 0x2a2c26a8124839b))) (q (q (w 0xaec028833b01ca 0x1c940e683fd01a6 0xd9c1c88529089e 0x27dc0cf80610846) (w 0xbdc15682fd06f2 0x4960dd810b10c2 0x1a1c2f882af01cd 0x19a433585b1106e)) (q (w 0x278c12184f70ce2 0xff406982bb01ca 0xe7c08783e1086a 0xd9c1c88125070a) (w 0x15dc24580610846 0xab41bc82fd05ee 0x67c08581bb10c2 0x39e4ff8a8a80c3))))) (q (q (q (q (w 0x27dc48581b3070d 0x18443681bb055a 0xeba030c10b10c2 0x2aac5c5410b9496) (w 0x2184198855d137e 0x496030839d033e 0xbbc47f835d0e25 0x2343d941b383b2)) (q (w 0x294c16f41bb8a0a 0x2394218842f083e 0x24a128c12500c2 0xf944dc4093851e) (w 0x12943928439050b 0xa1e1ce88e51296 0xcc64dc88791625 0x26e4615851b142d))) (q (q (w 0xa1c16e83590a0a 0x4941ce81b31296 0xa1e03088e504a2 0x5c454980a3025d) (w 0x145428981b102f2 0x16c434f81eb03da 0x15b434d86931066 0x21b411582050a52)) (q (w 0x303c4dc8279058a 0x341f282410516 0x139402f81930872 0x278c04984d509c6) (w 0xcec0e084d306fe 0x34c15d803700a2 0x1c940e683fd017e 0x156422f89f706f2)))) (q (q (q (w 0x239409d8423050e 0x49412882f70ffa 0x1841ce819f0aee 0x4ba092c81f0127) (w 0x1bb455f8885101a 0x252a0bcc44502e3 0x11242ae841d1652 0x4940498061055a)) (q (w 0x1bb421482e48327 0x283448c41c18eb2 0xe9c0928093055a 0x1122030c0610326) (w 0x18440f886114da 0x287c0ad8a808127 0x134092c2f914ce 0x205c17c815b8702))) (q (q (w 0x64e0498061033e 0x2afc3768c791a0d 0x73655a83d3088a 0x10bc16f82f51639) (w 0x18422482518862 0x316c0e040938126 0x64c04982ac8383 0x64e0d286ec8127)) (q (w 0x2ccc0bc4287888a 0x4ec0c5817990b6 0x112c2ae83d3017e 0xb7c1e183fd085e) (w 0x207c1d182ad074e 0xb96049839d00c2 0x120427f8b2d02f1 0x4ec05e824b05ca)))))) (q (q (q (q (q (w 0xff405f842f0896 0xe8c1d382df0786 0x11841e9881f033e 0xe7415680610aba) (w 0x10bc22581490126 0xab41d183a705be 0xab42ad8093073a 0x15520bcc093073a)) (q (w 0x2c5c1608b1310f2 0x62c3fd8b2d0086 0x5e403081cd156e 0x2f4125855d08c2) (w 0x67c156881f0126 0x156c225814b0292 0x207c1568251055a 0xf0c087404380c2))) (q (q (w 0x10c0308093135a 0x15465a8554817b 0x277427b41cd935a 0x19e4419866d03da) (w 0xe1403085770cf6 0x26e4436424b8126 0x90c12585110a52 0x23d4397805f13c6)) (q (w 0x7342288461099a 0x331409283ff0762 0x2f417e8379135a 0x1840bc819f05f2) (w 0x2f60498043073e 0x1aea0e6c7d711e1 0x92e1a7820d0886 0x5b412581b70399)))) (q (q (q (w 0x364433869710ba 0x1840cf800b009e 0x24c021839f070a 0x10840248179069e) (w 0x94643080430672 0x28dc21080af1625 0x734260816d063a 0x195c26b806102f2)) (q (w 0x24c1c288f10cce 0x6dc661825104e6 0xe7c030819f0496 0xd3c43080930086) (w 0x13c21040af82f2 0xddc1b98867109a 0x2bc42e818b090e 0x218403080430126))) (q (q (w 0x2c2057c461048a 0x7340b680b181b2 0xe140cf824b036e 0xf2c0bc834f073e) (w 0x21840218093021e 0x21740c580b082f3 0x91405783cb02f2 0x2f4430855d021e)) (q (w 0x1840218093033e 0x26b440a8ace815f 0x2c6049806114ce 0x24c058881510c1) (w 0x43a057c0af0086 0x24c021806113ae 0x10e0578c13015e 0x1ce2030c8850dd5))))) (q (q (q (q (w 0x29da049c043088a 0x35c057c00b0152 0x2c61e1897307fa 0xe8c40f8043160e) (w 0x2bc1a88420817b 0x10c1fe8afd0152 0x289c2784179903e 0x19e42f1866d04d6)) (q (w 0x15dc14188a70cf6 0x19ac0628a1c833f 0x21c426e848909e2 0x2ed40bc83b1033e) (w 0x8cc2bb814b1642 0xbb426b83850126 0x118422483d3017a 0x2f622583c90aba))) (q (q (w 0x145c33d8591050d 0x8cc0a481790762 0x93c1e984530126 0x157422480bd0896) (w 0x122447040bd8792 0x24c1418bb482f3 0x736221811e833f 0xdcc21080a915f9)) (q (w 0x10c1e183fd07f2 0x112408780bd0892 0x2a602181cd017a 0x1cf205ec0430399) (w 0x2ac20e6c043087e 0x99455842458466 0x1ea434f868708e2 0x114c27886670cd6)))) (q (q (q (w 0x15426b82f70916 0x11241c2839d05fa 0x21842bb839108c2 0x21b429481cd055a) (w 0x492125c0a906f2 0x94640b833b0f9a 0x10c132c02301ad 0xab417c83ff14ce)) (q (w 0x12244fa426b90c2 0x15dc50f84851766 0x218415682f9039a 0xcec13588f484e7) (w 0x144434f868304e6 0x1544d684510762 0xab4436837910c2 0xa0c5d9426b8152))) (q (q (w 0xddc5a64273839a 0xf1c05f83f904de 0xa1e087839506b6 0xa1c0ab8aff0c15) (w 0x55e1ce8a8b01ca 0x278c0ab837516a5 0x13dc26a82050486 0x1a2c2f1866d09e2)) (q (w 0x15dc139854b0d1a 0xbdc24581cd10c2 0x92c1c2839f04d6 0xbf443683790a52) (w 0x2a41568449073a 0x2a0452383fe82af 0xab402182f914ce 0x133447a424b90c2))))))) (q (q (q (q (q (q (w 0x92c1ff80d70046 0x218402182f914ce 0x90c486424b855a 0x292459a89e302ee) (w 0xbf40e682ad0912 0x6bc073426b85ee 0x90c13785dd0bbe 0xbf40e6857702ee)) (q (w 0x2b8c5dd40e785ee 0x39c4f18927037a 0x10c13585570502 0x2fc170837706e6) (w 0x14ec1fe83f912e6 0x157c125890b07c6 0x23941c2839f021e 0x21840ab84491496))) (q (q (w 0x156c054c0a9055a 0x2634199812481cf 0x8ac5c24157902e 0x9cc2bb826d0a96) (w 0x19c433585e30d0e 0x135c436848b09e2 0x26b417b845d06ca 0x24417e83c5017e)) (q (w 0xe141ce8399021e 0xab42bb83910892 0x2a40738861039a 0x93a054c0a90ab2) (w 0x149c25084d70802 0x15542ab82ed0762 0x67c4388a411672 0xa041e480a90846)))) (q (q (q (w 0x9bc0bc854a81cf 0x1a6c34c85e30d0e 0xbb41ff80db017e 0x108c2bb88e705ea) (w 0x14a41e980930152 0x10c459489be8127 0x29942a540db8152 0xec4543869f0d06)) (q (w 0x15dc1b382ed01b6 0x2a429484310846 0xb7c04983d3049e 0x24e0548431085e) (w 0x21c448284a10411 0x39c23083c90126 0x10c421782df07a6 0xdf2049c55d0152))) (q (q (w 0xfe41e7841b04ca 0x10c16f82ef11da 0x2a4049842f0862 0xc4c58e40938ab6) (w 0x2a4217843105be 0xdf2049c0bd0126 0xd4c4c640bd8836 0x2a41ce81b3102e)) (q (w 0x36e04982ad10c2 0xbf402a836705ed 0x108c1c8846101b6 0x2184156837910da) (w 0x23fa02ac0930152 0x39e1a9835d102e 0x1a6c0bcc5e31475 0x23fc05f84d50ada))))) (q (q (q (q (w 0xf8412883fd04e6 0x15dc1ce80e705be 0x14a40e688610846 0x24c156886d0152) (w 0x9b44ac88a681cf 0x1a3434185e30d3e 0x15dc11982730a96 0x122c29481cd10c2)) (q (w 0x67e04982fd05ee 0x5e62a581790d19 0x39c4368251033d 0x218415689f700aa) (w 0x9ca0cfc09306f2 0x122c0bc81b38126 0xff44d680bf05ee 0xbf40cf810f07c2))) (q (q (w 0x27dc294805501ce 0xab443080a90aee 0x24c1bc886d039a 0x39e04982fe80ab) (w 0x14920bcc5771131 0xaec1e88b9114ea 0x117402180e714fa 0x122c13981790a4e)) (q (w 0xab402a815705ee 0xbf41c884d710c2 0x108c049886d01b6 0x218415687cd0152) (w 0x218452d844f0126 0x24f206dc093055a 0x13c411586710366 0xbdc22e848b0a4a)))) (q (q (q (w 0xf9405f89ad09ae 0x43c04882fd078a 0xe4406d8385073a 0x73415680a90aee) (w 0x24c430805510da 0x36c2ac805481b7 0x1934450824480ab 0xf9451582e108de)) (q (w 0x73414085550a4e 0x27e4244837908a6 0x2a4049886100aa 0xd7445181ec81b7) (w 0xf841bf82df00be 0x9bc05f83fd14c6 0x11c432988330bc6 0x73415680a902ee))) (q (q (w 0x1412073c09310c2 0x2a44358943043a 0x5e64f18093055a 0xde422980db01ce) (w 0x6b4244839105ee 0x1f340ab80a913f2 0x24c43082ad00aa 0x2e8c48540db8086)) (q (w 0x55c05480db01cf 0x218415680550f9a 0x1ebc0bc40db8126 0x1414170805f040a) (w 0xd4c1ae891106fe 0x6b424482f7039a 0x1f340ab80a91296 0x10c0498861055a)))))) (q (q (q (q (q (w 0xf141f28a5482f3 0x218402a80a90086 0x52c121419f8126 0x24c0e6817703da) (w 0x59410b88b08367 0x4ba104c5571492 0x12fc2608a93007e 0x5ec11681c9035e)) (q (w 0x65400781fb02e6 0xa54160826f04da 0xff405f82090502 0x1e415d809707a2) (w 0x178c32b81b313c6 0x1a6c34988330b62 0x135c29385370ada 0xdfc17e890b00be))) (q (q (w 0x67c16f835302f2 0x55c17b845d01b6 0x108c02185770f9a 0x113c09d82ad039a) (w 0x2a443080550e4a 0x70a01fc0930722 0xd4c1ae84d300a2 0xf9429f82df02d2)) (q (w 0xdfc0dd84d280a3 0x163204bc35306ba 0xff41fc80bf05c2 0xa0404b82df07c2) (w 0x7344f180510aaa 0x117c17b87cd089e 0x1224156803f04a2 0x24c430805513f2)))) (q (q (q (w 0x8745a040978152 0x10c4fc81ad012e 0xfc3e682510152 0x24c4308055055a) (w 0xe1a04bc03f0ab2 0x25c48583e50ab2 0xab4054803f04a2 0xfe02a809310c2)) (q (w 0x29c447687cd01ad 0xab4021803f13ee 0x242a01fc09310c2 0x10e1f083e5135a) (w 0xe7404bc399021e 0x21841568055007e 0x3ca01fc0a90126 0x1b2439a879b00d6))) (q (q (w 0x1b5a02ac7650f2e 0x2dc01940938812 0x1492019c0ed01de 0x14d41e28555047a) (w 0x18603087408153 0x2b9206dca4d152d 0x2f2424d84810342 0x154428c83f881df)) (q (w 0x58a079c3170626 0xf94292412f93a2 0xd041c1415787c2 0x5e618983f882c7) (w 0x67e165873b0591 0x1efa06ec57b01b9 0x65c58441b3807e 0x1bac4f78742832f))))) (q (q (q (q (w 0x33fc3bc41bb8e82 0x20dc42581c3882a 0x2cdc50f41c9807e 0x31cc2bd854a839b) (w 0x16a42d5880b0d0e 0x29d4292852719de 0xac1fb830308ee 0x2fc2448af70ab2)) (q (w 0xd6447f4209807e 0xf8428f8439090e 0x1d02121caf707f2 0x6dc626820917ae) (w 0x4ec55a8bc30fea 0x111c2ac894b156e 0x14141028227007e 0x11dc0ab843906b2))) (q (q (w 0x2bdc0158a750606 0x111c4a581cd0486 0x37431e42098ab2 0x28e4382870b0c82) (w 0xf8421c835911fe 0x108c1fe83b107a2 0x141206ecaf70ab2 0x1f40468245967a)) (q (w 0x3740158209109a 0x15644a581cd0486 0xb042aa402b888e 0x260c1ac85190a0a) (w 0xac09789d90872 0xae2238af70ab2 0x2cc0e08a0b0d59 0x33bc5e185a9106e)))) (q (q (q (w 0x52c01f813b10a2 0x15040b481c703fe 0x14940ab89130fd2 0x11f41fe80bf14ea) (w 0x2c540aa830307a2 0x108c0f1884d143e 0x2ce0158af70ab2 0x52c02a857b0251)) (q (w 0x4ec2ac80b3156e 0xffa02ac03f0056 0x52c03e80270046 0x1bd202ac055004f) (w 0xabc37686f11612 0x16a4405884b0546 0x2ce01f8bc319de 0xff40ff80bf035e))) (q (q (w 0x5542ab83d10582 0x15644268b15039a 0x23cc37340dd8276 0x313c3c187790dea) (w 0x5d40b781b1036a 0x7b43fa8c750fc6 0x20742d4880b1786 0x4a601f8bc50b5a)) (q (w 0x7bc05982690549 0x202c40e81291a16 0x6ec5e285a90b5a 0x2f0c06e8ab7156a) (w 0x52c01f813b0ab2 0x108c0158055004e 0x74410e81c4804f 0x10e41ac835f0a0a)))))))) (q (q (q (w 0x2c2238afd07c2 0x2cdc596402b8ab2 0x35c03f83ff043a 0xac00580050296) (w 0x9c22385591296 0x72420a88bc8057 0x70a02ac03f1096 0x17bc2f384990d26)) (q (w 0x1ab206ec03f0546 0x37415786ed00d2 0x6bc02a85a9178a 0xec41f0843906be) (w 0x4ec211814b15fa 0xfc2ac8bc30016 0x1541d88afc81bb 0x37402f8bc50b52))) (q (w 0x4ec2ac84231786 0x9c015803f0016 0x148c22c827e804f 0x1c2a015c3fd07fe) (w 0x3543208705179a 0x55817e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136351723815006),(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(10,11677712430),(11,8486331036855090684078),(13,1558297154291458130),(15,127242025229758921382625287),(16,172636010537010),(19,601705660287977325182038843548),(21,9150679563376923173014),(25,209530010094338696736556621852831749666599765115322385),(26,53198934889708114599313542),(29,1053938529602715687),(31,95),(32,126033247002113479417102347),(33,75264487703579776154984648),(34,544755279439118145865691332752),(35,6936745975222539288715),(37,91282533493058971835424782),(40,4969789586906404204010789223858350),(41,6272586617478516924429),(42,38884340974378868671200903418140655648),(46,8633868956249298886791),(48,94909310735715783997251610),(49,1288161445628739663),(50,100949106390483070995275783),(54,14942159963120948363279),(56,132505916383377),(63,113261375783055),(64,14362787991),(65,12684959900),(71,86446682307337515656544278),(72,1094492920978464918),(73,927808049665204302),(74,72846488431829688939323532),(75,9187559534128390611151),(76,132503433453724),(78,1085468127255666827),(80,1035947771532460059),(83,1121529362954780832),(84,75264598406562216548941970),(87,579422437386256546727319494803),(88,579422437386279068573881696438),(89,579421832443488136433370398742),(94,66801232157986431163744398),(96,968374537145204871),(101,14351864157160289263626),(109,1121529362350842017),(113,16174547089),(114,8855495627750747005067),(115,9187568551774012547272),(119,75264524655623515695136942),(121,1121529912308146377),(125,703177750965524787600633831443),(131,100065692762251),(133,75264561576121164908560528),(134,14631010459),(135,14228791503),(137,157783945527322),(142,1418683913555148817),(143,14362787926),(144,1504246261309030414),(146,1040449725315235974),(149,136901815607456),(150,103915929829537),(151,75264598474116210959696072),(152,255042247670909129261018431505),(171,1094498969097773234),(172,65894057804068092941434902),(173,69823399119559065517736070),(174,1058442681200779406),(175,14905419600110310195234),(176,95117554827398),(177,70730204160229230425260170),(181,194621209362531),(184,510078448240496182181702582286),(188,118211594559689),(190,1679563),(191,10847144907794660253702),(192,284378443695757439144807501387305521281158552140120090),(200,8560329705972183711912),(201,1414243543161618482),(202,1035927981128999046),(203,32342160285472444838887450),(205,7302553858654636807934968194465862),(207,1116992774958481564),(210,21072592925),(214,1049465169229701254),(217,3383424),(224,940906974040124011148821397582),(227,128654404575370),(231,599232500292500697545736077446),(236,614091105900292572028834799814),(239,132506655105243),(252,792729753094307879),(263,8043721780623295242378),(264,74962293200719305290121384),(268,120408805597319),(273,100616656650385),(276,1080963428250927248),(283,14698545309),(286,101717040849042),(287,133052988022930),(290,8892384600201830457510),(292,8892154896828550856750),(297,132503299317935),(304,14362787863),(306,100065692762255),(322,136904030462135),(324,12349513885),(332,12765570287955625000989),(341,131951865233441),(363,14794739153262386675778),(381,616566683599793943933338665121),(384,172635338792989),(386,4746653366473757432139193024839814),(389,100617461956765),(396,132502762291357),(397,1121528813870170278),(399,2028466290842674116885172300431366),(400,16712007849),(405,12175256455500821782538),(406,12175328513094859710474),(407,12175328519691929477130),(408,136901479940242),(411,133051376877601),(418,1711434386572533789),(419,16174653597),(422,936862535571259531),(428,1941709),(434,9187573055373639852232),(451,9187568551774012473544),(455,968388829588406417),(461,3468258124926527127566),(464,132506722099345),(466,14228791441),(477,57491443542417847953778846112267059206),(479,12470512451469814947858),(480,12470512453668838203410),(503,34760011924706101771681818),(504,1310801),(509,91280688606910400382230542),(513,10470162465),(530,136905506611381),(539,923341288442667156),(544,96218878574749),(554,194620672491619),(555,194621209395299),(556,136355079839911),(558,15705358563),(559,16242229475),(560,16242262243),(588,3514715),(593,16711999657),(596,1085495617529675945),(604,63145347830451359732031829871780257818),(622,136904768708820),(646,31133049948876929757323281),(654,1103497919532032150),(681,9187564020133684224177),(692,10551960978765352484889),(700,28992077918),(704,14351864145614343323654),(706,14942159955973048975366),(707,14315123789751604543522),(709,3449143),(710,31435871654542306642878486),(711,1292559484488826894),(712,3547451),(717,3481873),(719,2351385),(720,3449113),(721,3416349),(722,3547421),(723,1802397),(728,3547423),(730,14499591248083033849922),(731,3187043),(732,3252579),(733,3252563),(737,1288077324331491353),(738,576949579437753854169768378502),(741,28411527860064937077555214),(743,316946806048744545341571121166),(747,1630365194696540207),(748,14647165200672710262850),(753,3547447),(754,14428987415),(763,2028466291749516060052333485178886),(765,116009685147786),(766,14942313105852063088706),(767,1089970077414260850),(768,15052993570294320398402),(771,3187019),(775,136901815623856),(776,3514703),(782,1080944184179867760),(784,810742502202245148),(786,2842967),(787,3449175),(789,3514711),(793,2842911),(796,98968060395688),(798,1116972981198831736),(801,3209985700644520198170),(802,414381198463467542),(807,3449191),(808,1414193508939915290),(816,391846155748876313),(817,277331515939597768003812868140),(818,576509136654090295),(823,284754017687187865070553219094),(825,103916265373852),(826,287236849347309189185243791398),(827,3449203),(830,297140974714950986839901093940),(831,103365838373009),(836,508965588073840688),(839,1310813),(842,1089990971021205705),(846,508965588745044048),(849,28186771550),(850,28455207006),(851,2842959),(852,128655277023401),(856,1288079527045734425),(857,117657408552993),(871,80273610948632),(874,136901882732725),(883,172629432877085),(895,1121528813937361057),(896,819754099772031030),(898,927821796849270862),(905,74962293200719307437867208),(907,101716839293074),(911,10552618591730646515744),(912,1842008533760172038),(913,14832697501),(914,13960282269),(917,190221686366282),(918,1085463729074946190),(919,932356186829086859),(975,133605361377478),(978,113813011112078),(979,1360113478899417105),(981,16712097973),(982,9150512881256066572303),(984,157236269940758),(986,2941215),(987,1121523315976560841),(990,126458467762203),(993,3481959),(998,118211460325511),(1000,38690090848697360352673840),(1002,11142297321521979711530),(1004,28723642462),(1006,28411490944058791521599502),(1008,157236269940750),(1009,1360145914559586318),(1010,113812742217870),(1014,132506722082992),(1016,118211527385238),(1018,28411527860067136100843534),(1019,1121528814205984944),(1020,132506990739663),(1022,16174932128),(1024,3481935),(1025,132503433453728),(1026,16174882976),(1027,232756908816962640674497576974),(1028,2842939),(1029,3416379),(1030,2580767),(1031,101167150661788),(1032,576512433376870426),(1034,121510733422799),(1035,1040449725382910154),(1036,131957301846176),(1037,1085494516071653546),(1038,3481903),(1040,2810167),(1041,1292563883072208918),(1042,2810143),(1043,28413003779752411122581526),(1044,1121528813870096557),(1046,1292596318665228310),(1047,4722789847075960176654),(1048,38689426680315922522431502),(1049,3547439),(1051,3416445),(1052,3514655),(1053,1121529910227468455),(1055,14315123807345938333762),(1056,824241204979908742),(1057,132503769120943),(1058,14765645969),(1059,1085489020191482032),(1060,2213857014314992615446),(1061,3416411),(1062,1053938531213361290),(1064,136351321169966),(1065,2744607),(1068,16107184152),(1071,7674777888649368436870),(1073,3247018808625516978190),(1076,8929260079443331440723),(1077,1085481321395232934),(1082,118211795402899),(1083,9150670557827942449320),(1084,16443138194),(1085,100617059377294),(1087,576512431497592846),(1090,1414189110020775962),(1091,136351858475181),(1092,8634058125027579117706),(1094,8892384587557446713513),(1095,8486484158686758821927),(1098,1089998118048161993),(1101,16624574905800796888285198),(1102,3122240455364105195389349438561857214248787978),(1103,16616688715103144019930474951534026758),(1104,3416435),(1107,1666398390298755122),(1108,1292559484488859662),(1109,1053939081573400742),(1110,132505110683753),(1111,1414189110893363247),(1114,132503500562588),(1115,1116988373153439787),(1116,132505379938511),(1117,12148146336),(1120,3121467),(1121,96216797241383),(1122,927808048926761015),(1123,1040432681274704047),(1124,1666395090623021111),(1125,3481963),(1127,103915594293390),(1128,96218677321870),(1129,13355929156955451023407),(1131,3416427),(1137,14698537120),(1138,16175038671),(1139,132506856513737),(1140,1711429987989159996),(1143,968387733030002838),(1146,1040449725315760270),(1148,14832853192),(1149,133605092679827),(1150,968388282987135177),(1151,9150670557827942711496),(1152,132506990534832),(1153,995413728840712327),(1156,16711614569),(1157,1121530463741853896),(1159,136901547139241),(1160,132505044336838),(1164,16174973137),(1166,1679520),(1168,12349448352),(1170,1558304301049831453),(1171,8486322025257252274310),(1172,819750799357165583),(1173,96218677125262),(1175,172626144370714),(1176,133056142303399),(1177,264947581521495545993851256846),(1179,4722789871818260496410),(1180,1032477055560802594234395230234),(1181,157783945461786),(1183,3209985700644520198158),(1184,131955691208861),(1185,130307833176236),(1186,1630365194696540234),(1187,1121528813870244016),(1188,264946977058585738679263903761),(1189,1085496168627806416),(1191,1288081172622188566),(1194,7674777888649368625296),(1195,100949475365900790123339790),(1197,576512431497625622),(1198,1035925232752582790),(1199,7896035226496384778374),(1200,576512435457097750),(1201,27918336094),(1203,11811659833),(1204,1802321),(1205,1121530463809020113),(1206,576512432705716250),(1207,4722789852024635015190),(1209,14430126215),(1210,1085496716772638891),(1212,4169446095851568209937),(1213,10737885233),(1214,38689574254288305555890246),(1216,1950088878576943126),(1217,1035946125889749192),(1218,8486466158589753508040),(1219,2914918868503589240846),(1220,8486331036855090659496),(1221,28411823044005510519136270),(1226,75264561576132708304052391),(1227,8560329705974331457736),(1228,576512433376804890),(1229,136905574195431),(1233,940939013525417476617075908637),(1235,127008022913159),(1236,11611119761),(1238,127008023134415),(1239,4722789864667475001361),(1240,1288072926284955665),(1241,1695889),(1242,2951834874649145196561),(1244,16712106167),(1246,1044962122311327951),(1247,1085496168627699916),(1248,136903493353653),(1249,74962293209700666021634218),(1250,851280396406726710),(1251,38689611206324898136449053),(1254,134704336044232),(1256,1121529914053157077),(1258,1288079523354746894),(1259,1094501717474189519),(1260,9187564044875917402320),(1261,127558852591655),(1264,9187564044322335940742),(1268,62871780481830024744353926),(1270,12617777209),(1271,4169446096399176540186),(1273,8855265913380808163472),(1275,1089990971021189321),(1276,136905439903965),(1277,190221619183645),(1278,1085496716772638893),(1282,792729752087707787),(1283,2028466291749552967052931537059858),(1284,1666466567536140370),(1285,576504185160417297),(1286,8486488680436583743688),(1288,14765260881),(1292,16712007863),(1293,1116971878398484496),(1298,1288077325875019790),(1300,10470252679),(1301,1089990971021230278),(1302,132503768924305),(1303,132506990485680),(1304,103915124400267),(1305,132503500488849),(1306,132503500464273),(1308,127008022642823),(1309,1396179110161997846),(1310,1121529364297343197),(1312,136905439977673),(1313,136901815623840),(1316,8855486620551492485288),(1317,136905439715529),(1319,1085496168627699915),(1320,13208386729564038815782),(1321,1085485721589465289),(1323,1085495067505270953),(1324,86446239531432149898231830),(1327,132505111208096),(1328,113812742193227),(1329,121510196502728),(1331,127008023109779),(1332,28413151371721600210911258),(1333,14228775072),(1336,1094492920844198035),(1337,14765686991),(1338,98416425255046),(1340,1040432681274695830),(1341,54408119017795615619891334),(1343,3947873474142919671822),(1349,1062978720112394410),(1351,1396179110161997862),(1352,127008023109782),(1354,128107534688406),(1355,136905573769377),(1356,599232499923529774631753007250),(1360,1121528813870399654),(1361,172627016982570),(1362,121509927714973),(1363,277328795044833386145847509058),(1364,1053963823470960778),(1366,118211594313875),(1369,1121528814205796553),(1370,113259361722383),(1371,13825851438),(1372,12322888959833724805134),(1373,111225898279992691517685777),(1374,576504186167099414),(1375,113260167282715),(1376,131951865233435),(1377,6774919088359350094984720541106190),(1378,1089968428347703312),(1380,810746351097077906),(1382,810744701695393960),(1384,1094503917571063974),(1385,101716571013289),(1387,9150670557278186635437),(1389,132506722140336),(1390,136123913954110099019494177768791812939782),(1391,1035929631335964806),(1392,12322906976431257542726),(1395,136901614207111),(1400,119860995817628),(1401,8486321992267675230262),(1403,121510666248348),(1404,119860257620124),(1405,136901010202784),(1406,118211594338450),(1407,96768768532615),(1408,75264561576132708304060583),(1410,96768768688143),(1411,16175038676),(1412,12765628834750780792858),(1413,134704805445788),(1414,134704336085199),(1415,599232500292500700848365093064),(1417,136901480038566),(1418,14429773959),(1419,1117024664621293736),(1420,8117553796209653702795),(1424,1080981022584717456),(1425,1103483076057931942),(1426,136903627563158),(1428,1049465171444646094),(1430,96768768655499),(1431,1089972277175812262),(1433,132505177284623),(1435,128106460790951),(1437,1085467577835462710),(1439,103366375415984),(1443,596758131149812001753678790812),(1445,13208337187767973437478),(1447,96768767614991),(1448,1085496718383251627),(1451,73148498417721920294600872),(1452,73148498440240468388593832),(1455,74962293209700666021634215),(1456,101167351849095),(1457,130303940485286),(1460,1121530463808970936),(1462,1121523862846480534),(1465,9150675058121249792105),(1466,98967926202510),(1468,1116991675178483832),(1470,16309338339),(1473,13355924648408021327914),(1475,819751900949962898),(1476,132505849684171),(1481,124806650757288),(1483,98967590600871),(1484,810742502202335366),(1485,134706416476340),(1486,8929151952371149840465),(1488,1117012564825276509),(1492,968375087236792467),(1494,544998783139414076),(1495,132506722099376),(1496,132506990534825),(1499,98967590600728),(1500,1053941280395296874),(1502,927840490828922958),(1503,8486430115490425069607),(1505,14631010331),(1506,10552519480648845754382),(1508,75264524642109965081100456),(1509,15385638485552504651823),(1510,3948017612972643057686),(1511,14361747479),(1512,1053942371987087403),(1514,1035926881885814886),(1517,1053921480796364815),(1520,1094495120404390089),(1522,1396163716999208998),(1523,1288081174165692441),(1524,1819518574713471015),(1526,117658281451606),(1530,222109000056931),(1532,101166882226237),(1533,508965588342390826),(1536,2596396045687462869207213706395682),(1538,117658213859355),(1539,132506990280849),(1541,13892845713),(1542,10738704529),(1543,103916131229862),(1544,1396207703839662130),(1546,1288079526509010976),(1547,117658213859361),(1549,1049465169229701263),(1550,136905372541104),(1551,4722884448507866308634),(1552,1292596319000911898),(1555,16174973088),(1556,132505983516829),(1561,1540282755446235158),(1562,1794205),(1563,1288108114348269600),(1564,702640709861343247),(1565,1558308699096408093),(1566,10551960991960700026902),(1567,828762946549137542),(1568,1080983767806246939),(1569,981897978934050843),(1572,136905372786872),(1573,1932094270068727822),(1574,1117021362126258219),(1577,8523413693231168274471),(1579,108202698242195238399959087),(1580,13208332681419566997542),(1583,1080962878159519856),(1584,594245071879327059109264850984),(1585,1085496168627544240),(1586,1945625415553613884),(1587,132506721820832),(1588,98967926169768),(1593,11585672299650516713519),(1595,1080992560945946667),(1596,8855364976073895190575),(1597,1288072926284980241),(1598,14352080346988189212690),(1599,85771570864144),(1600,8855139796090580492315),(1602,981883686357368922),(1604,62265435670816832381779990),(1607,10552465437452847923232),(1609,47831574618137),(1613,1288081172420829206),(1614,1089975026022015142),(1617,264947581558443103175523385358),(1622,136905506840759),(1623,1121529913381937335),(1624,136905506611379),(1625,132506721910957),(1627,1085481322334781613),(1636,119860592492571),(1637,86446239810655326795202582),(1638,8486349051803691532462),(1641,1121529913448792243),(1642,136905372786871),(1644,75264672256571311836741776),(1645,75264561576132708304085172),(1647,1035937327380496551),(1649,1094475326778867880),(1652,4464621031426389426256),(1653,130304208887976),(1655,10552519480648845754390),(1656,14020579400460645400600),(1661,66196326490279354777616518),(1664,190771374735389),(1669,8855491076861515391019),(1672,1080977173689663632),(1681,132505984000209),(1683,119856431841313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209567 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff442085230181 0x15647d855900aa 0x6dc2bd81810ef1 0x3065e18ab7189a) (w 0x30404e881b0961 0x6bc2d1880b106e 0x2fc67780b30b52 0x98c2ac850b0056)) (q (w 0xfc276813b00aa 0x276465689828057 0x252c01584470ab2 0x9c2238af70ab2) (w 0x15f43cd402b8846 0xfc00080558af6 0x26e428d82fa813b 0x9c015809d195e))) (q (q (w 0x20041b7875e804f 0x296405985ad036e 0xeb41c285591666 0x11f40ab402b807e) (w 0x156453a807d109a 0x3760058afc8183 0x108c01580150182 0x2fc4c1891d1206)) (q (w 0xb8457b83ad07fa 0x113c57883e107f2 0xeb4201803f004e 0x52060c027089e) (w 0xdbc02f80751256 0x15f43b04129807e 0x200409481c102ab 0x16a42d681af106e)))) (q (q (q (w 0x4a601f8cef0166 0x1bb4378897d0de9 0x135c4e34181807e 0xaac36f86d70db6) (w 0x6040ddc03f027a 0xb8405f812900aa 0x55a0c0c5590846 0x154423b80a90156)) (q (w 0x2a61f083fd07f2 0x24740608181075d 0xfe41fe844f070a 0x2bdc1f089830152) (w 0x2a60138af11616 0x2cc00a81af1035 0x100c01f85590056 0x65c37a402b875a))) (q (q (w 0x2f0c0dd86ed0de2 0xebc09482ab0afa 0xb8405f80a90056 0xf844c183f907fa) (w 0x113c48e8af1070a 0x15642118af7004e 0x309c015c149004f 0x1af2054c027086a)) (q (w 0xfc4b0887f00d2 0x6a059c03f02b2 0x33a43bb401b807e 0x6c3bc877b0efe) (w 0x147c23f87d90932 0x3cc1fc80550762 0xe142ac83170626 0xac2278723007e))))) (q (q (q (q (w 0x9e05480270846 0x6e3d886330035 0x2464015c149089d 0xfc3ec40a9886a) (w 0x3ce15a812a8183 0xfc07e82af14d1 0x2f120acc3230253 0x2f0c03a8885101a)) (q (w 0x89457d4181807e 0xfc0bb882e832f 0x7061ab88468377 0x1c5a0e1c3a9089d) (w 0x243c57d41c58156 0x6c3ac41c9852a 0xfc4118132839b 0x70e0a581c283a3))) (q (q (w 0x260a104c0f91291 0x4f436b424387c2 0x27ec376424b8dda 0x1e4c6208932849f) (w 0x9a60348251807e 0x28e2135caad15f9 0xfc651427395fe 0xa1e01f86a284ff)) (q (w 0xa9601f88231879 0x2c3a156c03f126d 0xaee01389830486 0xb961a288c10dcd) (w 0x4ca176c8950e45 0xfc09b4133807e 0x4d601f8134826f 0x105a09cc03f0271)))) (q (q (q (w 0xfc20a42f7807e 0xbf601f841285f7 0xfd217fc03f07e5 0xfc20c4333807e) (w 0xd1601f836c866b 0xdc21a7c03f06d5 0xfc43f435b807e 0xd7e01f85ca86bb)) (q (w 0x25ba1b3c03f129d 0xfc2bc436b807e 0xdbe01f896286db 0x25b21b8c03f0d49) (w 0xfc4ad4373807e 0xde601f893886eb 0x1921bec03f1345 0xfc00a4065807e))) (q (q (w 0xe4601f8ac2802b 0x1a7214cc03f0531 0xfc2b443ab807e 0xf2601f8806877b) (w 0x20421e5c03f1759 0xfc5f343cf807e 0xf4e01f8bfa87a3 0x1a221eec03f0971)) (q (w 0xfc60043df807e 0xe6e01f839a87db 0x26621f9c03f1061 0xfc61943f5807e) (w 0x102e01f89ae8803 0x307a206c03f1315 0xfc3fa4413807e 0x105e01f87dc882b)))))) (q (q (q (q (q (w 0x296220cc03f19dd 0xfc64d441b807e 0x92601f8248883b 0x332a20fc03f1911) (w 0xfc000442d807e 0x10ee01f87d08003 0x258221ec03f104d 0xfc047443f807e)) (q (w 0x23e62580c0807f 0x1ac418e863305ed 0x110e07c8771130a 0x2fc31d85b10265) (w 0xc740be88ef05ee 0x118e4358014888b 0x1d1414981770bfe 0xb7c1f289b90aaa))) (q (q (w 0x193c239816d094e 0xdfc02f89d50b56 0xdec17089f90912 0x3e43718443088a) (w 0x1ff409d87230df2 0xe7421188f90efa 0x1d12232ca3d0f1e 0x1ec0bb800b0662)) (q (w 0x11940e0821d0e66 0x16ac327847302da 0xdfc170805f13aa 0x110c3e6844506f6) (w 0x52c24486e301f2 0x1ff44fc878f0276 0x1be4211839d147a 0x239447c877d0e46)))) (q (q (q (w 0x31c21e43319482 0x1e3c24d86fe887b 0x1d8c0a586c70262 0x4c637180c70662) (w 0xb9c3c78a3d0891 0x19f433185748887 0x46408d82470396 0x187c1e08429124a)) (q (w 0xccc1c480a505ae 0x101c2028443136a 0xabc07b86610262 0x1e1c2a184ed034a) (w 0x212c40585a30ea6 0x16ac31385a9106e 0x1a437180c7026e 0xcc43b1814b0d8e))) (q (q (w 0x4c647c82ba814b 0x1dc42248a41147a 0x72c09d80a48397 0x17fa052c44f0662) (w 0x5240cb831901e6 0x112a052c0a50df2 0x3ce0a483a70e46 0x4ec594850d0ee1)) (q (w 0x26e416581cb87c6 0x7ec01281950522 0x74c467878f0a06 0x1d8c0b2882903ba) (w 0xeb436383850662 0x29407986f91232 0x17fc33989c0848f 0xf0625383208713))))) (q (q (q (q (w 0xf0407982470711 0x2702123c0a51232 0x72c2aa43898526 0x72e3c787630596) (w 0x1dc417380c90b19 0x1d14371844b0486 0x72c1408291057a 0x91c39985030912)) (q (w 0xe9c1c283310ec6 0x3cc37c83ad0d8e 0x17fc414878f03ba 0x29448c83c10712) (w 0xf041c485ff0442 0x2e1a0e5c0a51232 0x544c183ff078e 0x1e3c17381770ee2))) (q (q (w 0xc6c17087450ec6 0x9bc090816d05c2 0x16ac2d6858b1002 0xa043a280c5026e) (w 0x17fc11082c50c1e 0x50c1d383c10712 0x1d8c1c289190dc6 0xeb436381cb0662)) (q (w 0x1a405280f30df2 0x1d8c05283ad0d8e 0x18ac17f40a58662 0x4a6214812881e7) (w 0x1d0439c884b1249 0x190c2d486eb0e7a 0x10a45e641cb8266 0xb9c3c586f30eee)))) (q (q (q (w 0x8ac29283b10666 0x2f0c2d581cb0c4e 0x227a121c45d0832 0x3ec116817b02e6) (w 0x72c0e885a30236 0x310c2d48429055e 0x1bb435c87390eb2 0x1d2438186d7191e)) (q (w 0x47c121875d0eb6 0x52413085590ab6 0x27444dc844b0276 0x239409785550502) (w 0x14d422483ad05b6 0x52097c0a5160e 0x17c599816d0402 0x20043e18ab908e6))) (q (q (w 0x2aa20b9c2e7070a 0x5ee1828985000a 0x91e25285591295 0x1ce2182c8250665) (w 0x1cfa18dc757127e 0x1bca198c76b127e 0x5c43af43c7855e 0x4bc1d3824682e3)) (q (w 0x3f439e4247814a 0xcc4173858d0dd6 0x5455a81cb0636 0x2c0ca807d03fa) (w 0x5ec115823d000e 0x55c08f82610502 0x77421c860f058a 0x88428281c119d6))))))) (q (q (q (q (q (q (w 0x12244ec845d02d2 0x1c120fec5591296 0x3c006817b0302 0x14dc00486211772) (w 0xb0410e8555002a 0x52c0fe89430a0a 0x113c4ec813b0292 0x1564123812f0782)) (q (w 0x90c55f417b814a 0x8ac20182610396 0x47c22e82810a4a 0x26e44cd855507c2) (w 0x15640978b0b15e2 0x2bf40bd41cb814a 0x3c0068c3f1232 0x14d43d583c10012))) (q (q (w 0x5ee05285550a32 0x70416581490871 0x155429a817b0442 0x14920bdc0a5025e) (w 0x14d41f0845d04d6 0x52c0fe843913b2 0xf0409d8149088e 0x5ec1488559048e)) (q (w 0x4bc05282210382 0x9c1d681ca83fb 0x7f43fe844f0632 0x7020e5c0a5025e) (w 0x1c8c16f8af10582 0x72c5c9863902ae 0x1eac12383c102f6 0x4bc47c80a5025e)))) (q (q (q (w 0x23e422440a5848e 0x5ee4298136825f 0x5cc17386290665 0x1e2c0db866082e7) (w 0x9601281948397 0x155c16088f90895 0x4ba0fec3a709fe 0x29428581fd1482)) (q (w 0x5ee0bd8ab883fb 0x1b7437983c70395 0x47c130817102f6 0x52c1c28ab5141a) (w 0x2394224813b0292 0x307447c844b160e 0x157423080ef03fa 0x5c600a80a50a16))) (q (q (w 0x26e44c4825716ad 0x5c40bdc29119aa 0x5c6052850b0782 0x72e60e88f911c9) (w 0x62403e80491631 0x26e459788cf07c6 0x8020fec2910c1e 0x8f60ca8b2d00fa)) (q (w 0x90e3768c930dad 0x1b741e386610de5 0x98408f824302e6 0x12240f081af0786) (w 0xf8c2a8896b152e 0xcfc02d84210762 0x7f411e80051452 0x52c16e8389159a))))) (q (q (q (q (w 0x112c58384490292 0x142c1e0855d11f2 0x8740e58c1d014a 0x2c456d405b82e2) (w 0x62c3f6899711f2 0x72c02d849b0902 0x11840b8821d183a 0x16e052850b0aba)) (q (w 0x63403e80dd132d 0x13940fd81ff08c2 0x266c5668ceb07c6 0x141c56d83ad0712) (w 0x126c25187f7128e 0x97c2aa40b1983a 0xb2c0a482b901bb 0xa4c56641719086))) (q (q (w 0x5c60b88173852a 0x6360fd8c1b03fd 0x5c427281bd0a06 0x29428580b10abe) (w 0x10a432240b180b6 0x20041a286ed0eb2 0x73c13081370b5a 0x2c55a840301ae)) (q (w 0xe8c18e833d000a 0x2a2c1c283ad073a 0x142c27285050fee 0x2c400a805b014a) (w 0x16c2af4171868e 0x5c6052850b02e2 0x1d5c3ac83b7049d 0x1d9c62b873c8397)))) (q (q (q (w 0x10a400d41cf8eee 0x2edc1db81e1818e 0x9820fecc850c42 0x4d211ec33302f6) (w 0x41411e862d0b62 0x78c28583c1076e 0xc742728a8a847b 0x19844c38779035e)) (q (w 0x1b6c157818101ee 0x7820c0c23d0de2 0x1b743bb86f310d2 0x2ad4285818105ce) (w 0xedc06381cc8303 0x1bb43ac86d70852 0x6061e081fd0302 0x78c0c08b57023d))) (q (q (w 0x257a0c0c50b0782 0x2d8403e800b047e 0x2b3442180b1119e 0x4ec0c08015043a) (w 0xf0402d814b0292 0x1b5405841818a16 0x6020e6c21d1086 0x73429f83e511ca)) (q (w 0x142c66a817b0aaa 0x52404c8291014a 0x202c328873d03c3 0x1b6c2e182af0b52) (w 0x2945e183e90de2 0x7f602d813b0292 0xb844cd8a0908fd 0x16ac45086270666)))))) (q (q (q (q (q (w 0x78413087b10b52 0xedc09d83e90936 0x27ec379423d814a 0xedc1f481cb05ce) (w 0x108c18e82fc8397 0xb840e588e51222 0x16ac42586270666 0xedc11e87b10b52)) (q (w 0x4ec0a480a500b6 0x27ec1158d008397 0x31c14886cb04f6 0xedc0e580bf04c2) (w 0x2940a483e903fa 0x7860f0811e8397 0x14744dc41fd8396 0x210c4f4423d8522))) (q (q (w 0x1c00582bb14c6 0xf5448c8b0701b6 0x155c2aa849b07c6 0x10e206dca410296) (w 0x2efa0e0cb070382 0x207440081ef0242 0x90c2d687e08487 0x540b88ab5035e)) (q (w 0xe1418180b115ce 0x7041f0844911ca 0xa4c1608b9b1336 0x2904170823d01b6) (w 0x4ec0fe83ff07fa 0x142c02d814b0292 0x159c17d40db814a 0x16a4405884b0546)))) (q (q (q (w 0x5c40d781050266 0x155427f80d715ce 0xf8c22489b90aa2 0xec405683d507c2) (w 0x294285805b0276 0x5c20fec0db017e 0x11845c982c1099e 0x266c5e4855704ba)) (q (w 0x2904181849b19aa 0x142c4b983f90782 0x78c0e581e1014a 0x62c0e68180847b) (w 0x294285860f193a 0xfe410e80b10522 0x183c64e818b0606 0x2bfc60e80b10522))) (q (q (w 0x142c11e8015043a 0x6060fe80db014a 0x87405882850381 0x5c2058c05b11ca) (w 0x155400782c112ea 0xd0416f80510712 0x2c03d837f02fa 0xf04058817b01ae)) (q (w 0x7f406d814b12e6 0x117c02d814915ee 0x6041ce88e5147a 0x72c0f080a50a16) (w 0x2c45cd8982801f 0x26e40bd884304be 0x29041e0829119aa 0xf42028c0a50a16))))) (q (q (q (q (w 0xabc028873d1842 0x1bc43b386db01ee 0x2940a481cb001e 0x1ed4239400f80b6) (w 0x16e03386ba80a3 0xa4c058c57d18bd 0x1a409b40db852a 0x1d84134877a82e3)) (q (w 0x5ee2be86f70d8a 0x2e6a0c0c5e50241 0x72e4cd8c4904ba 0x4820e6c43305d9) (w 0xf220f0c48505c2 0x5c20fec323036e 0x2c8c2aa423d817e 0x8f413e4243851a))) (q (q (w 0x173c338816d0b62 0x2ea211ec0751576 0x34c43a42478472 0x155425289cc849f) (w 0x214c090425d8aae 0x9ae07b813484d3 0xa1603388a9026d 0xa36002800b01b1)) (q (w 0x4e216ec1ab0bfd 0xbb60608839020a 0x4e417ec5b106d9 0xc6e09d8c0c8607) (w 0x1b1a198ca190001 0xcdc371831b0282 0xcde41b836e8637 0xdca19ec00b1409)))) (q (q (q (w 0xd44107433f836e 0xd0610687a6841f 0x4e21a3c6a70689 0x6e42fb4305860a) (w 0x202c42582a3066a 0x16a417482e3084e 0x1a44d8898704fe 0xcd213fc32301f2)) (q (w 0x7b400a42e38c66 0x340048a7a8783 0x1a413481708013 0x9a624c8b08801b) (w 0xf1e0bb82330ce9 0xf2617380c70019 0xb8e08282e30fc1 0x233a203c05f06b9))) (q (q (w 0x140b1442780be 0xcca016c9e1005a 0xcdc2b741638c56 0x60c596807c866f) (w 0x524185444390f6 0x111603a81388617 0xcd409c83690665 0xda609f8a0a866b)) (q (w 0x305a22ec80106e1 0x141a22fc6b317da 0x232c1b84465893e 0x135c2be833688cf) (w 0x940fd43378a4e 0xbf409a402583fe 0x1ad463d86ea88db 0x11f609d814b0292)))))))) (q (q (q (q (q (q (q (w 0x7ba23fc81d06e1 0xcaa240c1ed1a16 0x167c076432b8686 0xefc04f809b0266) (w 0xb1c0d38c688137 0x3cc060409f8592 0x249c0d78c9281db 0xbbc3b780551432)) (q (w 0x1bdc178831505e6 0x1912079c6e10292 0x1dec4dc804304c2 0xb7c47c83e500aa) (w 0x4ec211835301e6 0xdfc1c08449063a 0x19c03487310ec2 0xe14227814b0d8a))) (q (q (w 0xf6c08b404380be 0x67404340f38172 0x2e463080330062 0x46c08b82b10566) (w 0xc63c287150ea2 0x4ec019c2af0235 0x1e4a043c1490dee 0x10a43bd855d0372)) (q (w 0x1bdc02b80f5010e 0x1040a586c50292 0x15c09a85a90b46 0x1b1409d804301ea) (w 0xfc40a486f70296 0xc3418488628083 0x31c20280ea810f 0x2e4157811881eb)))) (q (q (q (w 0x52437b819d8856 0x4d42d485a30dc2 0x1e320dcc0430276 0x2d4250800305d6) (w 0xa0447c80eb0aae 0xc444e877b010a 0xffc21180bf05ee 0x1c543b7840f0892)) (q (w 0x1bdc0a586c5070a 0x1042a186e10292 0x16842d4884b0b46 0x4d42d6859b0b56) (w 0xb8416b862f0c02 0x16d430b8393130e 0x1e143a880550372 0xe02183f10276))) (q (q (w 0x155c3bd84a1025d 0x3a41f5828113f6 0x452074c0c701d6 0x3a404281170ace) (w 0xba41c88581016a 0xe4c1b089870006 0x1d442da883f0c2e 0x1b141c287850e2a)) (q (w 0x1b840a486f70296 0x16a442585a30082 0x16b440085ab0b42 0x6e4021813b026a) (w 0x1dea001c3f100aa 0x112421188f905ee 0x16a44258385060e 0xd2c0194041826a))))) (q (q (q (q (w 0x168c02080030692 0x4ec02181350b52 0xe1f881490dee 0x176401780b901e9) (w 0xce30a86190b02 0x10615882b30b0d 0xfc40a48ac10005 0xfc40a48ac08007)) (q (w 0x3d6063830481d3 0x156c19784530f31 0xd8c2378af70822 0x12242558a490ec2) (w 0x4563c68343063a 0x6e616d84dd15ed 0x5240dc84a10229 0x4d42d5864f0006))) (q (q (w 0xfc4021813b01d2 0x45602a83850892 0x115c25a812f02f5 0x17f432a86470336) (w 0x1d4421e84050b6a 0x4c4224417b8f0a 0x142c0bd876f0373 0x66a0bdc78d0a86)) (q (w 0x16d4197865508a6 0x10f41828405076e 0x1e640dc876f018e 0xd841c5836302f6) (w 0x5241c287850ea2 0x150c370814b0d8a 0x193c001834300aa 0x4ec07481350b56)))) (q (q (q (w 0x1e3408a83f10086 0xcc1dc89fa82f7 0x3aa019c0870726 0x2e407983d9010a) (w 0x15d463e8040810b 0x3ac25b8199016a 0xc44239846f113a 0x214553830f061a)) (q (w 0xfe41fe82e1017e 0xbec07383b10a16 0x112448584230a4e 0xcac19680330ede) (w 0x1c543a8878d02f6 0x52c36283850f0a 0x15437081490dee 0x212c2d180030686))) (q (q (w 0x193c2d085a9106e 0x4ec07481350b56 0x21608a83f10086 0x21c3b088170edd) (w 0x1dba05ac3850716 0x1d8419588170066 0xe143c287150ea2 0x52437b814b0d8a)) (q (w 0xc1a1831d0dc2 0x16ac2d085a91096 0x10c09d80e9026a 0x314a019c08507e2) (w 0xbc00f879908b6 0x17dc1db82510026 0x1bdc3c287150822 0x5ee3b780c706c2)))))) (q (q (q (q (q (w 0xc140bd812f0ef5 0x4d42d5876f018e 0x66405b8c6082f7 0xc444e80eb00b2) (w 0x7c16b862f081e 0xeec1da80c3005e 0x1dec01382fb0f32 0xfa4224842311f2)) (q (w 0xcc1b0836302f6 0x1d4408a8085016a 0x1b141c287850e2a 0x1b840a486f70296) (w 0xd0c18e80550a86 0x16a442585a30006 0x16b42cd85ab0b42 0x10c09d80e9026a))) (q (q (w 0x6742ec401f87e2 0x1e143a880b5005f 0x52437b814b0d8a 0xc1a1831d0dc2) (w 0x3a409a85a90b46 0x18241f880430276 0x1d441c5802e8063 0x16a42d186f70f0a)) (q (w 0x102017c043026a 0x12dc04d85750332 0x142c3bd845705f6 0x108c07388f90a4e) (w 0x11cc23784491216 0xc3c1868309010e 0xbc1c9830705aa 0x16ec30a80310f1a)))) (q (q (q (w 0x1c5430486070b72 0x52c36283850f0a 0x15437081490dee 0x20dc42580030686) (w 0x4d42d5864f0b52 0xfc4021813b01d2 0x1dec1948792805f 0xc1c07388f90ab2)) (q (w 0x108c08b80b9154e 0x1b843c287510892 0x16a42d1834300aa 0x10c09d80e9026a) (w 0x1b140a486f700ae 0x52c1c2802f003e 0x1e4a018c00307e2 0xc94193877b0aba))) (q (q (w 0x7c00180310067 0xb8407a4031805e 0x205c079837b0ede 0x2d40198761154e) (w 0xbc00f80570062 0x3a409a85a90b46 0x1b84001831d0686 0x52c0a486c50dee)) (q (w 0x1d4402183f10276 0x1872001c3850f0a 0x137200fc0d301aa 0x16ac32784710912) (w 0x52437086f7083a 0x9ec12f80bf1486 0x336c2aa853b132a 0x1e64229809d0522))))) (q (q (q (q (w 0x1e4c2af816d0f1a 0xc623384c2805f 0xce0b6847f03d9 0x250a020c1050ef5) (w 0x26041b6404383ba 0x16614b82c480af 0x692042c23306e5 0x8cc1e88087901a)) (q (w 0x2d62be80c08137 0x15ec3cc80a50f39 0xf4437140b78afa 0x30e062843e8173) (w 0x83a069c0670829 0x19c1af40e7809a 0x15541f183d481d3 0x3ce05f837481d7))) (q (q (w 0x4da07ac0bf06b9 0xbf43f04115818e 0x9ec11583ce822f 0x2ad41af417b817e) (w 0x67653587388337 0x83e0a5821b0595 0xcc41c389f70b89 0x4014818b03ea)) (q (w 0x29e428d899484a3 0xa4413e827b0aaa 0xcdc2aa42b18002 0x336c15385590ebe) (w 0x5a410988c7058a 0xace3b080010522 0x4ec1b381490dd9 0x97c52180c11072)))) (q (q (q (w 0xa440c18555177a 0xacc15880bf0002 0x2ac1218ac885ab 0x4b216bc0011626) (w 0xb5c16582c5181e 0x414882b305aa 0x60c45542b38562 0x101c46742d5959a)) (q (w 0x2fc2ac842505aa 0xa4416282cb0276 0x97c66d42d58002 0x231c16282d50aaa) (w 0xcc216ac0010522 0x33ec52442d78b8a 0xb5c5d4833104a2 0x7c40fa8cdb0a76))) (q (q (w 0xa413b818b0aaa 0x94610b80010522 0xa441288243165d 0x14dc5ba42518002) (w 0x338c589855503ea 0xb5410b821304a2 0x414882b10566 0xe0c1a8838084a3)) (q (w 0xace4dc80008563 0x199c41c84f70e3d 0x26b416ac1b30182 0xe1416f83e30292) (w 0x128423d83810562 0x4ec15983310912 0x6845cc81d71486 0x41488205002e))))))) (q (q (q (q (q (q (w 0x1bda158c2770052 0x320216bc13b06ce 0xb5c27b81330296 0x6cc06086671072) (w 0xadc165813b002a 0x11ec1c08385058a 0x414883310912 0xb5e07b83748267)) (q (w 0x2fc0c381331731 0x4b2099c2b10052 0x4cc4c482e982ca 0xa4415882cb058a) (w 0xaca099c2770002 0x4cc4d9800119b2 0x262417482ca8267 0xa41488ccd12ba))) (q (q (w 0x2c344d642b184ee 0x1342aa828d102e 0xa36014829100f6 0x33342aa825f0561) (w 0xac613b8291051a 0xace307808d1485 0x409982b10daa 0xb2c0eb8b9885d3)) (q (w 0xacc174814b0446 0xa4401481330562 0x21c1b341338002 0xac643c89b8810f) (w 0x4cc0008b130156 0x2ac15880008267 0x10a42ad86bc8157 0x1b1436186ad13de)))) (q (q (q (w 0x17b440e81ef00ce 0x7be6858c81053e 0xac60f48bdb0901 0xace1588bcb0b8d) (w 0x7be0a5814903de 0xb2c0d081d70c71 0x8ac0b682a703de 0xba6592800083df)) (q (w 0x1b2c37780670229 0xabc15941158d5a 0xac42e68839022a 0x81409d814b0292) (w 0xfd2158c60f1486 0x21141598d0b1902 0x2e642af82b711f2 0x118400381870f6e))) (q (q (w 0x9540f7823f132a 0x5b400a82b1054e 0xa4413d822b04fa 0x1e09982e90002) (w 0x61e16581a113e5 0x11ec42f838505a9 0xa9c1e741ef8912 0x7bc1028c81058a)) (q (w 0x540c3813b0292 0x28640c782e90456 0x1c13d8559132a 0x4148813304fa) (w 0x156459740079366 0x20743af81ed02da 0x9ac20a85ad036e 0x5243768abf156a))))) (q (q (q (q (w 0x31e400082910276 0x4ce1288015000e 0xa4409981c913e5 0x9aa099c00104a2) (w 0x1bb455f8ab50226 0xb1409d8149054e 0x4ca089c2910596 0x411581130452)) (q (w 0x44e1288015000e 0x5b40c3813b0335 0x44c13d8b13017e 0x1c000829118f2) (w 0x2ef2089c251002a 0xb2c11181d70daa 0x1c089814b1486 0x1e000829104a2))) (q (q (w 0x44e00389b302a9 0x6840c3812d0589 0xa3c0b281670306 0x183c0d48cd2825b) (w 0x2cbc0b281490572 0x44c0968b1302ce 0x1c02a81c9051e 0x6e1db801a8267)) (q (w 0x29820b3c055000d 0x155c214872b08f6 0x9ec2ae828d0ef6 0x8ac3c98b131312) (w 0x202c42581a5110a 0x5403381350b52 0xde20c1c6c50522 0x1e4c3bd85a90852)))) (q (q (q (w 0x149c2ac855b026a 0x233c2aa8cdb00be 0x60c10982c5118e 0x52437b8ac1055e) (w 0xa440b489210276 0x7c2e28a18826b 0x183c07281f103ea 0x14dc12f827b005e)) (q (w 0x15540c5818904ae 0x2fc043401f8522 0xa44589827d0456 0x7c66c89b8805f) (w 0xc2c37b8143005e 0x4d462f86e10d8a 0x59c09981130ec2 0x290a003c0070afa))) (q (q (w 0x7e0038c0f001e 0x18e41108cb70589 0x1c1488b13003e 0x31cc08e877e803f) (w 0x15642ad857b0d92 0xb044fe8b7881cb 0x69411582790516 0x9ac2d4880b18e6)) (q (w 0x15ec36486fb00ce 0xe740a4814b0276 0xa2c60782c68227 0x4ce2bd8b78823b) (w 0x1c00f81130ff9 0x2c4c055827c803f 0x7e00f80010522 0x2db45b484ff1531)))))) (q (q (q (q (q (w 0x9dc11c823b04ae 0x131c52740ab8522 0x335400b411386fe 0x2ae14880ab002f) (w 0x95412f8b691311 0x2ae14880ab0c1e 0x262401488291731 0xe5c016402984f6)) (q (w 0x14145b085590ab6 0x20a40ee89e116b2 0x183c01486391966 0x8845cb40298522) (w 0x452014c0ab0052 0x7b42e6883904d6 0xb402f8112805b 0x116466f89bd0a02))) (q (q (w 0x52407289551262 0x81411387fd0276 0x41ce816d002a 0x26cc4aa402d8052) (w 0xe740168baf08b2 0x1c00a801f0052 0x19c50d805a803f 0x2640a488028053)) (q (w 0x34a00fc007003e 0x15ec3b2402d81ee 0x2ef2055c00100b7 0x290c16585530442) (w 0x2622069c2911006 0x202c0c9822b19aa 0x26455a826b0b52 0x4ec0a581490dda)))) (q (q (q (w 0x1c055829101a6 0xdd200fc01f002a 0x3cc13d40e582f6 0x7c148813b04a6) (w 0x40698149157e 0x14d42af40f3800e 0x26e412e8a8b0842 0xe8c223833d009a)) (q (w 0x233c282807d1232 0x3cc56681dd03a6 0x1bb404c802f0312 0x231c107813b0292) (w 0x414880d30c1e 0x34e003801f043a 0x874165800f0155 0x34e0698007003e))) (q (q (w 0x2ae06982910155 0x13944888b8903b1 0x21ac28284590316 0x2b34148839d175e) (w 0x34e10e828b051e 0x12c416d8315168d 0x3ce1ce8baf1372 0x97c07989b90421)) (q (w 0x14140ee8099159a 0xb2c463839d0292 0x87405580d31086 0x2b6a003c007003e) (w 0x4f42e1401f8952 0x34e21481588157 0x2ba079c2db06c9 0x5041e440af815a))))) (q (q (q (q (w 0x4562bf843a8227 0x134a09ac13f04fd 0x2a2c281815988f2 0x7ec272872d009a) (w 0x1520b3c215037a 0x85c22140db81b6 0x9ac07b893a82f7 0x113c0c1c13b00ea)) (q (w 0x61e00a8007054e 0xb2414582210265 0x20c4c055058e 0x75443b418f8af6) (w 0x61c0c181888327 0x348c04c8c4d055e 0x1c00a818f0df6 0x60e00080550866))) (q (q (w 0x1dcc17380510155 0x1b940b68275152a 0x75402181fb1086 0x28bc24487910422) (w 0x23e456d801f11ce 0x10cc21780070df6 0x1540c1821d0862 0x1574000857b0002)) (q (w 0x1464b481128087 0x10843b983c3160d 0x1e4419e804d00a2 0x7ec0ff818b00fa) (w 0x1cd442881af0432 0x16a44058c730546 0x1574157826b01ee 0x1b9437d86c900d2)))) (q (q (q (w 0xd8409d81490296 0x402a8043000e 0x134021844a809b 0x1e5a021c0010af6) (w 0x13637d877f124a 0x1dfc5d082090f2d 0x15ec028c6fb0d92 0x4ec02180070157)) (q (w 0x44e000814b0292 0x1dcc5d080c70035 0x1dfa00dc57b0dca 0x57400a40c78af6) (w 0x14420aec05f00ea 0x134c17d84510ac6 0x16a418e884b1142 0x540828c1505c6))) (q (q (w 0xf9c0b381bf0762 0x246412780bb02c2 0x111c0ae801b134e 0x2b5c05b853d0a0a) (w 0x884089855909ca 0x52409d800702d2 0x10c00080c700aa 0x46c02982f68037)) (q (w 0x1bec5d0863d01f2 0x105c03f81af0af6 0x434063836103c6 0x4dc2d4884b0b46) (w 0x27ec287857480a7 0x15ec37d8ba1034a 0x14c00a8b5f09aa 0x16a4405884b106e))))))))) (q (q (q (q (q (q (q (q (w 0x5b405f80d5026e 0xa9c12a8c0f04f6 0x52c09d8007167e 0xa2c1238043018e) (w 0x6c0a480990266 0x692029c00100aa 0x16b4405881d07f6 0x15ec37d89d50b52)) (q (w 0x4ec102821d002a 0x4cc1458043018e 0x40a480550132 0x2aa00dc0530036) (w 0x1c00d80b70ab2 0x40a581490276 0x15ec364401b8086 0x2dc4258c3a80a7))) (q (q (w 0x1444ea85590b52 0x4ec2bd86fb0ee6 0x6c02180c70292 0x52c000805300d2) (w 0x233c124401b800e 0x54029867f00aa 0x6c003807500d2 0x1a4008405180be)) (q (w 0x84c46782c880ff 0x14602880008133 0x200c055c1330001 0x2ee00d82271176) (w 0x2ec0ed81dd0129 0x6c1d68227145a 0x1e5c45b80d2812b 0x2ee0f1857b0df6)))) (q (q (q (w 0x200407d8a070241 0xbec31d86370b4a 0x11dc1fc8773076e 0x1e2438e831d09a6) (w 0x3541a382f681ab 0x1b9437d814301fa 0x74c2ac80b70af6 0x108c063809500a6)) (q (w 0x21dc63383e107ae 0xe1400083a30872 0x14418c82a714be 0xb240ee80070086) (w 0x25600d88030442 0x25405d89c30029 0x7740e98319000e 0x10c06382210592))) (q (q (w 0x1bea04ac01b0002 0x2ee06380fd0af6 0x25600d80950895 0x2fc0b6858f0271) (w 0xa2c028811d04f6 0x92400d88bb040a 0x2ec0c4813304aa 0x404a801b1006)) (q (w 0xc2c05540018086 0x25400d88030002 0x1dec4ab87768003 0x27200dc7670d7a) (w 0x2e5c13c40018002 0x10e00082910c72 0x2b02028c063000d 0x2b72031c57d0222))))) (q (q (q (q (w 0x1e34045808900ca 0xb140c58235040a 0x20ec12f8cd9016e 0x1e143a880430482) (w 0x4b42cd86e10e2a 0x69409d802f1372 0x200414885a91016 0x1b1403480510b5a)) (q (w 0x15f400180070296 0x84c1e040658002 0x15643c94089840a 0x2c043c684710976) (w 0xd1400082910316 0x22e0b68003000e 0x544c4815918ed 0x22430781dd0116))) (q (q (w 0x155c244806502d2 0x5b4096822b035e 0xabc01781a50546 0x20041a2831d00c6) (w 0x16b4405864f103a 0x1a402885a90b56 0x4ec0a580030d8a 0x15f40008291000e)) (q (w 0x290c36a880e8007 0x414881110006 0xbe2be86f68007 0xc01781490391) (w 0x248402140518002 0xbc0a4830b00a2 0xe00082910006 0xb2c0eb80dd0085)))) (q (q (q (w 0x7240008a430522 0xae430740518002 0x1eac031c1650352 0x2c8418b8387095e) (w 0xa442ab800706c2 0x18c00040658002 0x12bc2ad8af680c7 0xa442ab87ab00c6)) (q (w 0x52403284490002 0xfa031c0510296 0x20e43e180bf1696 0x3041b8827b02da) (w 0xc66d82570486 0x155c24489b9000e 0x4ec03180010522 0xba201fc0510292))) (q (q (w 0x52409d8c0501ea 0x4ec00380691416 0x19615780e480c7 0x18c044c6ad01ee) (w 0x52c0a4803f0522 0x400180510276 0x1bdc5608064807f 0x4ec00080030522)) (q (w 0x5c2031c0510292 0x3d453c40658b62 0x8f2045c0010522 0x22c00a820d1212) (w 0x4001829100d2 0xe3401f80510276 0xa44044800700c6 0x52c09d80010006)))))) (q (q (q (q (q (w 0x255a001c0510292 0xa4400b403f88ba 0x26e200bc0030002 0x77428289190a6a) (w 0x210c129823f0086 0x41488003043a 0x260c1d1825c80c7 0x18c13d80d90372)) (q (w 0x231c0bd807d0016 0xd8410e820f183a 0xa445b08003000e 0x52c519400b8002) (w 0xc10e801680c7 0x413b8242802f 0xc11282210086 0xcc13e4017802e))) (q (q (w 0x87400a8ab5002e 0x18c0038361040a 0x144000800f0522 0x2c39640078006) (w 0x1c30781d30006 0x32c45ab400b8002 0xae40058291116a 0x430782550292)) (q (w 0x20a40018051000e 0x52400182550572 0x4003860f00a2 0xce50c8000802f) (w 0xcc25386d50085 0x4003860f0006 0x5940058988800f 0xc00b8c49000e)))) (q (q (q (w 0x105a000c0010522 0x3141524003818a 0x2e03a8760800f 0x80a00bc3b113f5) (w 0x2084199403389a2 0x408f404384e2 0x22e41a68a5280a3 0xd3440b406385de)) (q (w 0xbe44d683e1021e 0xa6440486508113 0x25611982e48117 0x1d0204ec7fd0261) (w 0x1d0c37586b512f2 0x35651587708157 0xedc14c86250665 0x376191834481b3))) (q (q (w 0x1b8a03fc07f1779 0x259c32840c38186 0x162c2d4880b1476 0x41439e40e58b56) (w 0x3ee58b844e81eb 0x205a086c00f005d 0x9a088c7cd02b6 0x2bcc3a041138ab6)) (q (w 0x4760f989748237 0x2f52096c0010da5 0x2b6c4df84e5034e 0xb6c48c82d91566) (w 0x12942a885370aae 0xcec39741439482 0x12b20acc12505f2 0x2a94225415b8ffa))))) (q (q (q (q (w 0x51e0a38c0c82bb 0x1f8c3ea806d17e9 0x6ec0b54161836e 0x161c0af85b700da) (w 0x175c0b082070416 0x29437d406d836e 0xbe408841618af6 0x22e20b2c0270223)) (q (w 0x59e013816513ae 0x5ae2538a570aad 0x1ec20bcc1791305 0xe14456417b818a) (w 0x46406f83328307 0x18ec31a85a50c4e 0x37e1db83ef05f6 0x112c57883e50aa1))) (q (q (w 0x7ec0b681d08233 0x6260c9818c830f 0xb2c45d81ab16f1 0x112c691844e8317) (w 0x64e0628284831f 0x2af204fc12b013d 0xa9c4f6412b818a 0x1d1418d80c28337)) (q (w 0x30e3be80b70002 0x1b8c18d80b70255 0x4ae39980010e8a 0x4dc2d880b706d9) (w 0x1ccc06280670343 0x69e18d80010e8a 0x202c07f8aa300d9 0xdbc1ba881d1196)))) (q (q (q (w 0x1e64062857d06e2 0x1d143c387530e32 0x1e540db831b0002 0x28d415a82dc8353) (w 0x26a40d48a2d0742 0xf4437c855d028a 0x2dc17e80010e8a 0x30c39981a70d8e)) (q (w 0x4ae371812b0ec6 0x5160d2880d04d5 0x16c400080b90e89 0x2e637c80b706da) (w 0x2dc1fa41a58292 0x6a65058762834f 0x6a421b8aa50089 0x85c56285ff04b6))) (q (q (w 0xb1c33f86f90426 0x69c15382af0592 0x69e05b812b034a 0xcd20d4c39d06fd) (w 0xe02066c3b9019a 0x141c0dcc201166e 0x6fe45d85fe837b 0x1120eac21d0255)) (q (w 0x96c21b88950e46 0x85c2ff82b5058e 0x4ac0a382130292 0x4920ebc55d0ee2) (w 0x112c1d780891206 0x75c05c4089889e 0x86c4de8b9c824b 0x135c33384f30912))))))) (q (q (q (q (q (q (w 0x11843ca81b307be 0x8143b8812b024a 0x49605b81d50f32 0x2e20eac1a50895) (w 0x77c44a81d78e46 0x10620ecc77103aa 0x3041c78839017e 0x157444a8723075e)) (q (w 0xd5c223827302b2 0x4943b8831b0256 0x1c92092c1d9016e 0x1dc42ae80b9112a) (w 0xabc37c4125824a 0xdbc41b88e9039a 0x1dc421181250f2a 0x7540ec8799016e))) (q (q (w 0x566000819e824b 0x30a0eac0010e89 0x5b45f240c38aba 0x39e07384d283b3) (w 0xb2a0f7cc290895 0x11040df41f1834a 0x74407b86f90292 0x5b40c281f10502)) (q (w 0x494068812b0636 0x71a0c2c0010e8a 0x7ec06181490882 0x2e40958185165a) (w 0x1be405b82d68173 0xb1a0c2c31b056a 0x4940688185034a 0x84c2ff80010e8a)))) (q (q (q (w 0xa0409580b9042e 0xc6c02f81a0837f 0x43a2812501a2 0x69c46181d08343) (w 0x6fc095831b01ee 0x43a2812501a2 0x6860d081490df2 0xb842f181d90905)) (q (w 0x10242bf80ed06da 0x1b8c149879d01f6 0x3440d08185058e 0x43a28461024a) (w 0x1e6410b82130bfe 0x30c05c812b043a 0xc6c16b40b9837e 0x1be437180c5016e))) (q (q (w 0x75c22540c38292 0x842061c0c301db 0x26fc60e801f0312 0xb6c16c8919043a) (w 0x3ee0d2844e803f 0xe141d58a4b16e5 0x4ac00f879901f6 0x30c3ca82630172)) (q (w 0x157401f80d4803f 0xb6c05c878f00d2 0x1d8c1d387990626 0x2dc1d486c70732) (w 0x3b200fc0fb003e 0x7e0ea801f034a 0x7a01fc14102e1 0x15ec37240b78ab2))))) (q (q (q (q (w 0x30e2ad801e8173 0x1b2a06ac2af0795 0x108c2b882af0152 0x1b2c63d86aa8153) (w 0x169c09d814b0dae 0x1a4c054844b11ca 0x15ec1b681b30b62 0xf140bc40a98dca)) (q (w 0x3b64728449160e 0x23fc1ac85590e25 0x3b42ad8027073a 0x1b940548529003e) (w 0x29c403186ce81f7 0x1f3407d82db00c7 0x3b42ad8027073a 0x1b940548529003e))) (q (q (w 0x3ee2d386ca8153 0x1644349884b06fa 0x1b6c1b681b306de 0x5e400783c3003e) (w 0x11242258b0701da 0x4ec03240ed8152 0x4c40898a4080cb 0x2902076c0a901da)) (q (w 0x4b2031c2db00c6 0x17c03c86d107e6 0x44c10e807a8227 0x5f4102837f011a) (w 0x1b7403dc2df0382 0x239439187fd001e 0xe743e68063025e 0x55a046c0a901da)))) (q (q (q (w 0x15540e2811396fa 0x2341f083e507fa 0x23605480ed11ca 0x6545db858d08c5) (w 0xa0400083890da6 0xfe42aa80bf05c2 0x1b741f083e507fa 0xe740b588e50f9a)) (q (w 0x2344fc848900f6 0x3c031812f0e46 0x23943fe839d0f9a 0x18e36e80a901da) (w 0x59a03dc39d0221 0x77c515408d8f3e 0x11241fc83e1011a 0x1aac034808e811b))) (q (q (w 0x1b942bd813b0296 0x1b2c36d8165147a 0x23417a872311f2 0x1ec36b8449089e) (w 0x254369408d80c6 0x3ec372801f0002 0x2b82047c08d088e 0x35436540a988ba)) (q (w 0x23c2258423086a 0x7c04689190dca 0x1941578c64811f 0x1ec36b80fb0852) (w 0x2341d686ab00c6 0xff400780bf0896 0x28f40e585270896 0x196031808f1336)))))) (q (q (q (q (q (w 0x3124550827515f9 0x102c355408f87fa 0x2fc0c7813b075a 0xf0c1fe807b0dae) (w 0x23448c80650db6 0x23c372857b00c6 0xe8c03d8461015e 0xf0c1fe83a711f2)) (q (w 0x23448c80650db6 0x19436d855d00c6 0x156c05486da80cb 0x15642bd86d70dbe) (w 0xf1437283f905c2 0xe1448c806513a2 0x18e031807b011a 0x1b6a032cbe111f1))) (q (q (w 0x1940134017802e 0x1a40c0817080cb 0xf3407c86da80f7 0x23636b817906d2) (w 0x212c1fc879f002d 0x26c44da85a905c2 0x52c36586ab01ee 0x19422585a70276)) (q (w 0x51200bc3850dae 0x52c36586ab00d2 0x1b5c22585a70276 0x1b4c00b801f0466) (w 0xd5c085408f8002 0xabc07e84128153 0x23e436586db0afa 0x23c05481c3028e)))) (q (q (q (w 0x43698017003e 0xc0a00bc0630dc2 0xb841ff80bf0afa 0xe3403480f7136a) (w 0x4ec0a586cb0d56 0x1b5c00b844f0056 0xf3a00bc0630dc2 0x7c119857d055e)) (q (w 0x1b4c03186e1011f 0xac36580f70002 0x1a4c2ac8cf0815f 0x2bc2be82af0366) (w 0x112401584230d96 0x23a015c0630dc2 0x436986e101e6 0x169c36580f7021e))) (q (q (w 0x18c00b802b012e 0xa042c58a3a811f 0x1064075801f0b56 0x26b405f83c3078a) (w 0x4ec0478a671522 0x25c087844b0b4e 0x1b4c03180170056 0x10fc36d40178002)) (q (w 0x22405f83c30276 0xe541cf8a91135a 0x1b842bf8399021e 0x22600b86e500c6) (w 0x112c47c80950db5 0x2c844a0814b0d96 0x4369806305b6 0x1212047c0170dca))))) (q (q (q (q (w 0xc4c18b87f11822 0x247409d807a815f 0xe9435580af075e 0x16c42f18611011e) (w 0x7c119836d0182 0x1b4c00b86e50afe 0x22436b83850002 0x1aaa047c0630dc2)) (q (w 0x184409d814b00f6 0xdb4060844b0b62 0x22436b808f00ca 0x1b9403186e10afe) (w 0x242044c385002e 0x1aac1b3808d017e 0x4ec0a4814b0d96 0x15fc044836d0b62))) (q (q (w 0x18c37080170dca 0x44c18086ca811b 0xe6408786db0e46 0x2342258065102a) (w 0x1b942bf836d0b22 0x18c3708089002e 0x1b6c04a86ca80cb 0x1b4c1cc88150e46)) (q (w 0x7c00b86e50002 0x229a046c44b00ca 0x7c11981790762 0x1b4c03282870cee) (w 0x5c372857f0002 0x23403186e10112 0x6bc4688024811b 0x9ac00a808500be)))) (q (q (q (w 0x1b2c355820d01ee 0x23409d81490296 0x199c2d884f7040a 0x19400f81b306da) (w 0xe1404486dd0916 0x1b9403186e10afe 0xac00086d3002e 0xae0008260802f)) (q (w 0x1b2031c1b707d9 0x232c119822d0462 0xdb41b880631066 0x1ad4034873880c7) (w 0x1b84064874280cb 0x1b6c204877e80db 0x22617f8333076e 0x2361ae82d71871))) (q (q (w 0x27442480c9023d 0x1bd457c80fd055e 0x1e2c0bb844b1852 0x11843bc80ef0dbe) (w 0x3c2858233031e 0x43a081e3014a 0x15ec626408f8f26 0x6dc2be81e3011e)) (q (w 0x256013844a8123 0x1d0a04ec57d0d89 0x1e12057c0010afa 0x15ec3a340d58afa) (w 0x14c14280c501d7 0x409d800f0172 0x3ce2be82aa81db 0xb207cc0c5002d)))))))) (q (q (q (q (q (w 0x423e402d827e 0x19c20680ea81f7 0x4ec00080530172 0xe94227410b8296) (w 0x3ae00080ea8223 0x162c3ea897b151d 0xa7c2f685eb103a 0x2232089c1770466)) (q (w 0x4960008297110e 0x1cf406989010e71 0x27140c781dd0dd6 0xa5404781130e02) (w 0x2440008125014a 0x96415e82a709da 0x5dc03380028227 0x3c05c80eb00a6))) (q (q (w 0x44c16540038276 0x1e42001c0910006 0x3c45d41138af6 0x14242538bd4824b) (w 0x1bcc26a8385056e 0x1ac06988d301ba 0x232c09287fd0eba 0x1ddc14f85ed1002)) (q (w 0x1cfc3c5818f0466 0x142c23080ef0d82 0x244000800f014a 0xe0f18003054e) (w 0x40c582b7033d 0x376001857b18c6 0x19c07b80c50735 0x3740a480b90df6)))) (q (q (q (w 0x3ac15380910af6 0x9aa001c00300a6 0x19c07b813f1276 0xeb40a5844e81bb) (w 0x31ca001c003024b 0x4dc2d4880b0af6 0x14c03380eb018a 0x5240a5800f0172)) (q (w 0xe00182c90276 0x17c3ae831d0351 0x1bcc53f80d30252 0xb1c15382b50142) (w 0x8945ea82930f16 0x814076818f0442 0x3bc0488003044e 0x4052850b08c2))) (q (q (w 0x63c447812b83c6 0x3bc048820501da 0x4052850b08c2 0x4b6001822703c6) (w 0x1ce418e805f0351 0x3f4069812914fe 0xb1c15382b50dd6 0x2cec0c78293111e)) (q (w 0x3b409681770e82 0x2440018227040a 0x294285846101de 0x1ce2069c1e30002) (w 0xc7419182e11222 0x63c26184750e7a 0x43a0873f0236 0x15841e3411b814a))))) (q (q (q (q (w 0x235c0528453097e 0x1dda094c1e90b8e 0x23c094818f0256 0x172446b864f0236) (w 0x3bc06981e90b8e 0x4052850b08c2 0x81407684ed03c6 0x23e0488003044e)) (q (w 0x1132069c57b0f2d 0x3be1ce815b1296 0xb9c00f8095023d 0xc8c5c1835b08a6) (w 0x31a04ac0010822 0x16c0358095031e 0x173446b861101de 0x89408987d50b8e))) (q (q (w 0x3ac048820501da 0x34c001822700a6 0x2ec5844095811e 0x108c47c8723018e) (w 0x3be50881fc8177 0x13fc2ad84610321 0x2ec07780c7089a 0x1ac0f585c71096)) (q (w 0x3b411281e30002 0x89c0298091040a 0x239c04780d30006 0x1ff402d4095812a) (w 0x89c076808f012a 0xe0488003040a 0x1e4a02cc00100b1 0x15f43bd408f8afa)))) (q (q (w 0x42be806c812b 0x414072817a80db 0xabc06e40bb818a 0x524017809d0122) (w 0xef2069c0030296 0x2b043708885101a 0x2c415b802f0afa 0x15445d8afb0592)) (q (w 0x34c001808f015e 0x1d4605815481bb 0x36c16382a714fe 0x3dc016809d043e) (w 0x34c001808f0122 0x16c0dd040a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,132506855677999),(3,23878351220449002249256985),(4,810744151738220686),(5,1080977167783157775),(6,2951834874649145163793),(7,136905372213377),(8,810742502202146832),(10,1425454),(11,1761304),(13,6774919088359793276237139554197518),(15,1982578),(16,172636010537010),(18,8486322025807343861928),(19,1094496220117393614),(20,9150548910051005161487),(21,1753111),(22,128651517878301),(23,131951865372700),(24,576519582752784426),(25,1058457524607697038),(26,53198934889708114599313542),(29,1053938529602715687),(31,1288072925815160849),(32,131956025983003),(33,26297162157928486757777430),(34,544755279439118145865691332752),(35,6936745975222539288715),(37,91282533493058971835424782),(38,104581234035688153591775311),(40,1753174),(41,136349106577424),(42,16644964481),(43,576490992228941846),(44,1116996073761931432),(45,136353267327054),(46,8633868956249298886791),(48,94909310735715783997251610),(49,316946806159515091672517435426),(50,927841588460568591),(54,131950053089303),(56,132505916383377),(61,100955858443749603603120145),(63,7600869300870537412623),(64,14362787991),(65,12684959900),(66,576523977913352218),(67,27489938415638),(68,103372308143959300899389462),(69,284754017687165349271439646746),(70,5756032739715620012054),(71,131957099864170),(72,128651517878315),(73,927808049665204302),(74,131956026122330),(75,9187559534128390611151),(76,96218878574734),(77,63225609822233),(78,131951060066320),(79,136901815525536),(80,1035947771532460059),(82,16712081522),(83,1121529362954780832),(84,75264561576127762179670160),(85,594281947732747471301391278134),(87,16107184182),(88,1080962878159519873),(89,8043708236834030223382),(90,3506289),(91,1925234),(92,16644055064),(93,6493771877934380089369),(94,66801232157986431163744398),(96,3506304),(97,1794162),(99,136354072633434),(101,14351864157160289263626),(102,856757880895007686586643202067),(105,128653666033711),(106,16107184229),(108,34760011924705550874681366),(109,131953811882113),(110,128654672666671),(111,19109518646423085496001461745950605337),(113,16174547089),(114,10589223795069309632534),(115,71335294344911141377228943),(116,1771099121151471960081),(117,16644055094),(121,131951865372705),(122,119858981683227),(124,14428856343),(125,157240967946294),(131,100065692762251),(133,9150310211022202748975),(134,1121484828371329052),(135,14228791503),(136,14228390033),(137,136354877939814),(138,544997684231667760),(139,70374851346446),(140,1121523865195118748),(142,8892389103801390686351),(143,14362787926),(144,1504246261309030414),(146,1974417),(152,1035949424760176840),(153,1116991675178483841),(154,2170465443104858296936333092036625),(155,157232310435854),(156,157231907782670),(161,1121528813803085926),(162,27489938415630),(163,1286289),(170,131955220815950),(172,136351254315164),(174,13892845725),(175,14905419600110310195234),(176,1085453280761233436),(177,1932092074401251350),(184,1288072926284922897),(185,1121498023853416620),(191,10847144907794660253702),(193,132498466873425),(195,435807790605207213669982879766),(198,8597218666330316988586),(199,16175030432),(200,8560329705972183711912),(201,16624501118824501647450129),(202,1035927981128999046),(203,136905372278944),(205,10737918009),(206,954863187298730038),(212,132505044336782),(214,1049465169229701254),(217,3383424),(220,70427603770432002836521102),(221,4722830383870988599310),(222,72845455409661261185933454),(225,1646737),(227,128654404575370),(228,16711491744),(230,1089998118249488541),(231,7261672156419722481872720093634607),(240,100953866267494516076961806),(247,16174547101),(252,792729753094307879),(263,12349464721),(283,14698545309),(290,8892384600201830457510),(293,113260167282721),(304,14362787863),(306,100065692762255),(308,15827788350986566361114),(309,157232310493198),(323,3440768),(324,12349513885),(332,1558296054712647709),(341,131951865233441),(342,576511335945879578),(349,8486497689285240144072),(374,70374851264526),(381,1558296054712647706),(385,70370489188366),(399,2028466290842674116885172300431366),(400,16712007849),(414,96768768565387),(415,576519579531337754),(416,1360149213027319825),(423,1504246261309063238),(429,1504245711217672206),(430,70370891841550),(435,157232310493206),(437,576491542320398358),(438,3539072),(440,3473536),(442,70370891874326),(446,114860719424489438063583261),(461,270239069131423758),(488,157233853997081),(489,62129588420650),(494,7708172342584394489531290641326106),(503,34760011924706101771681818),(506,70372771053594),(512,188022327369750),(513,10470162465),(515,78623671582742),(518,2066283061724913541134),(521,576523978249003034),(524,1288149350664634390),(525,10552519474048621871126),(526,157232109133846),(527,7600761190282103619606),(531,103915594293263),(534,10552519508133482332182),(539,923341288442667156),(544,96218878574749),(546,1288072927291588630),(554,194620672491619),(559,14362001441),(560,16242262243),(562,1085494517749383337),(566,70370891874318),(588,3514715),(704,14351864145614343323654),(706,14942159955973048975366),(707,14315123789751604543522),(709,3449143),(712,3547451),(723,1802397),(728,3547423),(753,3547447),(765,116009685147786),(776,3514703),(789,3514711),(807,3449191),(818,576509136654090295),(823,284754017687187865070553219094),(825,103916265373852),(827,3449203),(831,103365838373009),(839,1310813),(842,1089990971021205705),(852,128655277023401),(912,1842008533760172038),(913,14832697501),(917,190221686366282),(919,932356186829086859),(978,113813011112078),(981,16712097973),(982,9150512881256066572303),(987,1121523315976560841),(990,126458467762203),(993,3481959),(1009,1360145914559586318),(1010,113812742217870),(1020,132506990739663),(1022,16174932128),(1024,3481935),(1026,16174882976),(1029,3416379),(1034,121510733422799),(1036,131957301846176),(1044,1121528813870096557),(1046,1292596318665228310),(1049,3547439),(1052,3514655),(1057,132503769120943),(1058,14765645969),(1061,3416411),(1062,1053938531213361290),(1068,16107184152),(1076,8929260079443331440723),(1083,9150670557827942449320),(1092,8634058125027579117706),(1101,16624574905800796888285198),(1104,3416435),(1109,1053939081573400742),(1111,1414189110893363247),(1114,132503500562588),(1117,12148146336),(1122,927808048926761015),(1124,1666395090623021111),(1125,3481963),(1137,14698537120),(1138,16175038671),(1139,132506856513737),(1146,1040449725315760270),(1148,14832853192),(1150,968388282987135177),(1152,132506990534832),(1153,995413728840712327),(1160,132505044336838),(1166,1679520),(1168,12349448352),(1171,8486322025257252274310),(1172,819750799357165583),(1175,172626144370714),(1185,130307833176236),(1186,1630365194696540234),(1195,100949475365900790123339790),(1238,127008023134415),(1241,1695889),(1261,127558852591655),(1276,136905439903965),(1298,1288077325875019790),(1301,1089990971021230278),(1304,103915124400267),(1309,1396179110161997846),(1310,1121529364297343197),(1317,136905439715529),(1320,13208386729564038815782),(1321,1085485721589465289),(1329,121510196502728),(1337,14765686991),(1352,127008023109782),(1355,136905573769377),(1362,121509927714973),(1370,113259361722383),(1374,576504186167099414),(1375,113260167282715),(1382,810744701695393960),(1384,1094503917571063974),(1385,101716571013289),(1391,1035929631335964806),(1410,96768768688143),(1412,12765628834750780792858),(1418,14429773959),(1430,96768768655499),(1433,132505177284623),(1435,128106460790951),(1447,96768767614991),(1448,1085496718383251627),(1457,130303940485286),(1495,132506722099376),(1496,132506990534825),(1499,98967590600728),(1503,8486430115490425069607),(1505,14631010331),(1511,14361747479),(1512,1053942371987087403),(1522,1396163716999208998),(1524,1819518574713471015),(1532,101166882226237),(1539,132506990280849),(1541,13892845713),(1542,10738704529),(1556,132505983516829),(1562,1794205),(1563,1288108114348269600),(1580,13208332681419566997542),(1585,1085496168627544240),(1588,98967926169768),(1599,85771570864144),(1636,119860592492571),(1664,190771374735389),(1672,1080977173689663632),(1683,119856431841313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209567 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x24437081410325 0x3741028003015e 0x244606809c8123 0xc016802f01a6) (w 0xedc02140038afa 0x462016c0c905ce 0x1f0c61481cf0912 0xb413885df0896)) (q (w 0x156400f855d02ee 0x408f80c90006 0x28468082fa805b 0x112c39184230de6) (w 0x10e3bb88690286 0x108c61482990dd9 0x17841db844b0932 0x5dc01682710eb2))) (q (q (w 0x157406482330086 0x47c0018559003e 0x38406f402d8002 0x3f406c82af07de) (w 0xb9c2118c290dd6 0x1ce439e873f0896 0x156400f855d005a 0xb6000811f0006)) (q (w 0xc2ac8a3d0895 0x10c3fe802c8087 0x201415d844a805b 0x1574021802d0ffa) (w 0x39c01a402d8006 0xfe40e981db08ee 0x240c10f83e10592 0x36c25780a905be)))) (q (q (q (w 0x27e440c80971496 0x247422781c9014e 0x3f404a40358896 0xb2440582a70542) (w 0x9b410f802f0bb6 0xebc14080db0e46 0x247422780a71496 0x7c05782330896)) (q (w 0x19bc07e802e8087 0x10c2118281154a 0x2bc00f844b014e 0xd408f806d012a) (w 0x42ae8559005a 0xabc045402d8006 0x108c61486cb01fa 0x1b6c1db86d30896))) (q (q (w 0x400b811f031e 0xb442c802d014a 0xb40078858805b 0x10e04d801e806b) (w 0x524001802f0ab2 0xd601a802d001e 0x1b6154822f0541 0xb40078035015d)) (q (w 0x4cc14b8920805b 0x50407440358002 0x8cc05b408b818a 0x89c04580528123) (w 0x2e445d820500aa 0x3aa045c02d01d6 0x16ac2c582710122 0x14c03380c5026e))))) (q (q (q (q (w 0x2e4045813b0296 0x22e016800301d6 0x113a048c227180d 0x4ec05d409789f2) (w 0x64406384fb012e 0x78c000855d098a 0x5dc08980b90006 0x2dc016808b01d6)) (q (w 0x99c04340a18006 0x4ec0a4810b0df6 0x13fc226408781d6 0xa0415a87230586) (w 0x19c04d840d0df6 0x3ac119802d0282 0x8cc043802d0172 0x44c2ac801f093a))) (q (q (w 0x24402980eb02ee 0xa82043c02d0006 0x15940af85850146 0x145c28981b1036a) (w 0x20cc2c888a103d6 0x11440f086130c1a 0x644075801f0466 0x5340b682410002)) (q (w 0x1e243aa817502de 0x3ac0bb81130ab2 0xe14281820503c6 0x14041ce87ad00b6) (w 0x284048808b010e 0x1542bd802d0006 0x88402c4087805a 0xb402a80870266)))) (q (q (q (w 0xa0c0a286fa8117 0x8cc490813b0216 0x22c15b8559003e 0x14c1ce805b00d6) (w 0x88427280910a0a 0x15407580b90266 0xc0008087052e 0x52445a406b805a)) (q (w 0x1c14082cb010f 0x1ac112811302ee 0xb405c80eb00aa 0x3144168136800f) (w 0x7c09082e113b6 0x119424f8559070a 0x1541128003000e 0x4dc2d6880100d6))) (q (q (w 0xb405c80eb018a 0x113c0d580868007 0xc02d839d175e 0x14c05c814100ce) (w 0x1540358225024a 0x3dc0724003805a 0xb607c8bce800f 0x255a003c00707a1)) (q (w 0x28ec05b406b80d2 0x52445a82810d52 0x5402a80eb005a 0x2d4456940878006) (w 0x87416581ab0d52 0x21c001801500aa 0x4da043c5ab0b16 0x25c02f813b005a)))))) (q (q (q (q (q (w 0xe745d78bb10372 0x15410e80eb0002 0x22e0438003002a 0x4ec029802d02e1) (w 0x87407582cb041e 0x21c001801500aa 0xfa048c08b00b6 0x141c1d68053005a)) (q (w 0x22c02d80910356 0x87407580b9010e 0xfe001801500aa 0x15410e88bb0069) (w 0xd601f8003002a 0x1a402d839d0379 0x15410e800100be 0x250a043c003002a))) (q (q (w 0x5b40fd8449023a 0x4dc2d5858b04de 0xb40a58053010e 0xd4480813b01d6) (w 0x2ebc000839d0372 0xc00a8055043a 0xd54488408b80b6 0x7ec2ac8b3709d2)) (q (w 0x26c151801f035e 0x210c37d82a701ee 0x5a404582810506 0x16a440580b90002) (w 0x52c0298087026e 0x2ebc09d80eb005a 0x87401a81491202 0x16c001801500aa)))) (q (q (q (w 0x4cc0ee80588117 0x87402d89010116 0xfc001801500aa 0x15642ad804c80b7) (w 0x9bc1198283003e 0x1360fd816d04e2 0xc00a8055043a 0x16a442581490172)) (q (w 0x21c09b85ab0b16 0x3ac016814b00a6 0x22e02d80350276 0xa7c07b823302c1) (w 0x202c0a480550736 0x14c04381370b52 0x4ec075802d0296 0x6bc0264091806a))) (q (q (w 0x15410e82a70122 0x52405c8003002a 0x16ac2c585a91096 0x52c0298087026e) (w 0xd409d80eb005a 0x5b45b1404d80b6 0x134421828104de 0x21c09b85ab0b16)) (q (w 0x3ac016814b00a6 0x15410e80350276 0x71a026c003002a 0x5b400f8b2d15a2) (w 0x5a4140826f1476 0x24415380591086 0x4dc2d5858b035e 0xb8401f8877010e))))) (q (q (q (q (w 0x1342828385001a 0xc00a8055043a 0x3ac016814b00a6 0x22c01a813b00b6) (w 0xb1c12f8555001b 0x5cc4148024806b 0x3c16582c9032e 0xc00a8001043a)) (q (w 0x3dc0c3403f801a 0xb4220802f01e6 0x54165828101b6 0x13601f80af0006) (w 0x5400082950049 0x92029c00d0006 0x402982c50106 0x1340a48003002a))) (q (q (w 0x146459b83f8804b 0x340008a970aae 0xdec1a98a7280a7 0x23c09a8155072a) (w 0x2a5c29a82df0ab2 0x2740a4810d01aa 0x25415381510296 0x7c029811f0ab6)) (q (w 0xa0416282710466 0x4dc2d5858b04de 0x5b409d81ff00be 0xfc02680af005a) (w 0x459b800d0942 0xc00a802503f6 0x162c13782810aae 0x5b402f81370b56)))) (q (q (q (w 0x4ec01681fb03fe 0x340018015009a 0x2ba012c03f015e 0x10e01f88590086) (w 0x84c05880db0511 0x540128217007e 0x10c017404d8006 0x343d5803f009a)) (q (w 0x9410b82130162 0x9601f8003002a 0x343d58007003d 0x216415c80af018a) (w 0x3415f8149021a 0x31a2003c02503a6 0x1c1658217006a 0xc00a81d301b6))) (q (q (w 0x202c4974007804a 0xb420e80f70b52 0x27c42c8149021a 0x6bc00680af000e) (w 0x74c0b94007804a 0x9400682cb0592 0x3c0018015043a 0x101c001c00d000e)) (q (w 0x36001836c800f 0x1d4236400f8bc6 0xc06040258006 0x5440a6889a805f) (w 0x4040664035829e 0x8cc0f38056807f 0x1182021c003010a 0xc2a7404d8a16))))))) (q (q (q (q (q (q (w 0x156001835c80a7 0x199202bc00306d5 0x142c51540598006 0x20e00181b280b7) (w 0xdc2042c003050d 0xc1ba40878006 0x23e001837c8117 0xf72048c50b0d29)) (q (w 0xc55e40958006 0x26e00183f4812f 0x107a04ec0030825 0x9c00f409f8006) (w 0x28600181ba804f 0x2ca051c0030559 0x1eac00f40a58006 0xc60018030803f))) (q (q (w 0xcfa053c0030605 0xc08b40a98006 0x2c600182ec815f 0x18a059c50b0399) (w 0xc04640638006 0x10a4134802e8007 0xabc04a82a2811b 0x9c204ac0fd0852)) (q (w 0x21a05cc23301a2 0x122c52840bb9196 0x2a611980a88183 0x1baa063c0730271) (w 0x1ad2064c6d3027a 0x113c39183a90282 0x1b4c064813b0896 0x1e13080068193)))) (q (q (q (w 0x982066c14902b9 0x1cf2069c0bf1522 0xb8402d40d5815e 0x1ac1c68121023e) (w 0x10d4552819d00ca 0x51c22586b50866 0x1d0c05a86110e86 0x1ea02dc1490e7e)) (q (w 0x1844035c449070a 0x15401782611072 0x324472873900ca 0x1a4057407b8d6a) (w 0x1c0d440b58192 0x32405a873914a6 0x1cf418e872a800f 0x1ad40178499000e))) (q (q (w 0x108c39184330e7a 0x1e02d814700f6 0x5c413080b300d5 0x1c06481470d6a) (w 0xbc30888390e72 0x10cc06a4007819a 0x32406680650b4e 0x10cc013405b828e)) (q (w 0x10e02180a680d7 0x161c0b7820b03d9 0x144a03dc1270196 0x21205ac45517d2) (w 0x58c01740cb8cee 0x2740cd8a3a81ab 0x4da06cc00d0bc6 0x2f422440db8806))))) (q (q (q (q (w 0x15402f8382817b 0x206000808081bb 0x1afc35780630d85 0x43c05e40df8d6e) (w 0x2b413288890786 0x2f604083f70002 0x2b4011800101ad 0xce01983828047)) (q (w 0x112c2d3813b0005 0xe7c5318033002a 0x8c1c083830732 0xfdc05f85fb017a) (w 0x2b400081070102 0x5455a80a68047 0x20611980c28067 0x22ec16586a91599))) (q (q (w 0x2ee05d8944815b 0xb3c00a81b70061 0x110405640bd85a6 0x6f409d8c36815b) (w 0x18b42d8839d0ffa 0x87413180d10802 0x26b40118a90817f 0x2fe05f874b0047)) (q (w 0xd6a06bc13b0ff9 0xc430881af160a 0x87405f8749005e 0xb4c16782cd017a) (w 0xb4416988c88063 0xc405b874e817b 0x2f606580bc8063 0x2f405b40318062)))) (q (q (q (w 0xd3c0c184bc817b 0x193c40088cb08de 0xb3c1668085010e 0x1d3c018874d05a6) (w 0x12243fc40bf817a 0xb34042864f08de 0x21c46584bd09aa 0x1d3405e874f05a6)) (q (w 0x2fc3a482cf0062 0x2f405d874e8063 0xc43a882d3059e 0xc400087368063) (w 0xbe402c811e8063 0x122c029405985c2 0x54c62c870c80a7 0xa9c14f4087829a))) (q (q (w 0x7ec01082c28177 0x2e00580a68043 0x161205ec02d0115 0xc42c040bf8062) (w 0x38601887208197 0x1ea031c03100c5 0x17445540318062 0x1ee14d81ea80bb)) (q (w 0x352072c3390351 0x13c49340e78762 0x1e419c88f5000a 0xf0c21040058002) (w 0xdfc3d288f9021e 0x16002833900f2 0x86c20182610115 0x40788109067a)))))) (q (q (q (q (q (w 0x2b415c404f800a 0x3a610d867f1176 0x23e4210826101cd 0x13c39782e10f4a) (w 0x1408f80790672 0x98406a40058002 0xf0c08f838305c2 0x421784210762)) (q (w 0x43c1bf404f8672 0x1b12027c339009e 0x30d4201407981be 0x37206ac04f00ee) (w 0xddc08783c30056 0xce421080d5009e 0xac06d40d58892 0x1dc02f802f1072))) (q (q (w 0x23f402780d50866 0xce406a88f9102a 0xac02480e48057 0x4240788060809f) (w 0x4015800d0b22 0x18600280150aba 0x18406280a90dbd 0x5407880c30116)) (q (w 0x186015855d000a 0xc203bc0d10085 0x1e0c37a820700da 0x49c054804b0e22) (w 0x3441985910086 0x18406482ab0186 0x401b855d009e 0x4240788005002a)))) (q (q (q (w 0xe7c20140318056 0xac024837f0212 0xabc04d40378672 0x12e00a8bd10dd6) (w 0x1402580d10115 0x47c01b810901e2 0x12419c803111ea 0x162ae80010056)) (q (w 0xae14f803d0541 0x42018c8c50ec9 0x80201bc2b7056a 0x410d820f15be) (w 0x32c2348586807b 0x8cc0d881b50a26 0x2443914049829e 0xfe423d81fa8097))) (q (q (w 0x4c41f283e10aa2 0x4442258c0b0386 0x86c15c815903a6 0x51c107867f04b2) (w 0x157435e404f8276 0x6bc02f839b020a 0x11040fd88ab0402 0x85c16581a3054e)) (q (w 0x4543604037806e 0x1141c2806b0166 0x96c3648437089e 0x87400886c50526) (w 0xb241638205042e 0x3240a080c5006e 0x33409d84410002 0x460278403002e))))) (q (q (q (q (w 0x1bb403a8bc3014d 0x70c22588f91816 0x3240628011002a 0x51c09d813d0002) (w 0x2442274011802e 0x4ec03587230866 0x112c0088403019a 0x12c01340118276)) (q (w 0x5e227815d0896 0x178c02f803b04e1 0x652013c00d00aa 0x458a81ad0642) (w 0x5fc05f85c08077 0x12e0318778808b 0x2ad2027c02d00b5 0x8c0284061828e))) (q (q (w 0x33c09b406b81a2 0x1d614e827080db 0x20e409b8061013d 0x1cc0364061805e) (w 0x54c1e9871080db 0x52400b4073829e 0x20e400bc02d0832 0xa041074091805e)) (q (w 0x2142c580a51476 0x144068842d002a 0x24601788390122 0x1baa04fc0e90149) (w 0x3d402d8741011a 0x112046c73d0e72 0x3fc022c199029a 0x22c51d827100de)))) (q (q (q (w 0x11ac016806100aa 0x1b4042858b0466 0x2afa030c02f1072 0x1b6016808b186a) (w 0x1be22581c311f1 0x20e413580fb00ca 0x1c39c802f0dd6 0x1be0a5806e8153)) (q (w 0x16c37580f70049 0x164404740258e72 0xbc00686930932 0x1c375873d0106) (w 0x23e0488001000f 0x52400a8099013d 0x289420c842d00be 0x20e400b805101a2))) (q (q (w 0x23404780b7005e 0x5e000808f016e 0x184036408d8186 0x234054808d002e) (w 0x9c200bc001002e 0x8cc51d80ff008a 0x1860358016808b 0x18ac04480190089)) (q (w 0xe4042858b005e 0x22417087e48033 0x8c02880190836 0x22c41c862b00be) (w 0x5c235802f00aa 0x8c00b401980c2 0x1b611980268073 0x6400b80050aba)))))))) (q (q (q (q (q (q (w 0x1bc014408980c2 0x1f941ce80788053 0x157401480590702 0x402a805f00ce) (w 0x18400c8039002e 0x106200cc089002a 0x20e400b806b019a 0x1b400a4029805e)) (q (w 0x33447c88450006 0x157402687b7000a 0x5c00c80610052 0x406980168033) (w 0xd9c02d86ea8053 0xa601788390052 0xa200cc0010032 0x6406140298002))) (q (q (w 0x22c0668bc28033 0x5c02880d10073 0x5c01180190052 0x660498764802f) (w 0x238a011c1490159 0x13600b80298276 0x1340668bc300ed 0x324008845f002a)) (q (w 0x349a028c001002e 0x3641408105041e 0x144068813b1476 0x117c02680850b16) (w 0x400b80c90022 0x1f8c22a8048809b 0x20cc042867703d6 0x2ec1614049801a)))) (q (q (q (w 0x144a028c20503ca 0x1f8c0248455049a 0x5bc070864900a2 0xa0401a80b902ea) (w 0x162c33b88330b22 0x3402b812301fe 0x11ac1198043010a 0x406480d10276)) (q (w 0x12600b801108be 0x1f40908a310dd9 0x6bc2278203070a 0x7410b82a7053e) (w 0xb2c163816d0026 0xa0405c8045041e 0x164409180f70206 0x36402b86110b16))) (q (q (w 0x4ec0178085001a 0x54008845f01a2 0x11ac00080c90466 0x4e024804d002e) (w 0x6c405f86490169 0xac14f80ff01c2 0x19dc119809d115e 0x5340068591010a)) (q (w 0x48c03d401d82ea 0x4ec028801d0086 0xa0400685911066 0x2e411980d100ae) (w 0x4422f80850b16 0x30a00ec0010192 0x1dd4025402b8026 0x48c0828041006a))))) (q (q (q (q (w 0xd6008845f01a2 0x1114039875b00c5 0x20e406880350016 0x2e008845f005e) (w 0x9c4140816d0041 0x1644042858b00ae 0xa045fc4021801a 0x19c60580788083)) (q (w 0x34409d8035014e 0x54008845f0192 0x400980170186 0x2c222875e8087) (w 0xbc41c80d1006a 0x92a005c01108be 0x2a01acbc3088a 0x32400a80430056))) (q (q (w 0x2eda015c001002e 0x34415a80370282 0x4422f80010192 0x11a01bc13b0882) (w 0x24426820304b6 0x29c5f2805f02da 0x349c16381050502 0x110410b821b006e)) (q (w 0x30c068813b0046 0x117c042858b0026 0x400b80c90022 0x19fc21380e88013) (w 0x245e18403014e 0x34409d802b0186 0x4422f80010192 0x4c05b8013002e)))) (q (q (q (w 0x2ccc0588d268013 0x344391844f00e2 0x239c09d801108be 0xbc41c80c3006a) (w 0x324068801501ae 0x4c00b801108be 0x562011c0010012 0x2b41648c630936)) (q (w 0x5c09d8023043a 0x2600980b70012 0x32400e81770171 0x4e000801108be) (w 0x9c200bc0d101b1 0x4a00ec097177e 0x282007c015001e 0x9ba011c17700ea))) (q (q (w 0x6bc0b6809b0082 0x2142c581ff0402 0x1545a782708057 0x8201ac0850b16) (w 0x117c068813b043a 0x3c00080c90022 0x3e00080c90466 0x1574000802d000d)) (q (w 0x2dc2ae8039000f 0x1e00380b68043 0x52437681710d59 0x6bc14f82a7058e) (w 0x86c140816d0406 0x8cc01a8a3b04e2 0x2142c5802f1072 0x22c07b800d0b22)))))) (q (q (q (q (q (w 0x2f0a01ac05500be 0x157404580a5028e 0x14a003c021000e 0x1d743b280310032) (w 0x302c69340198ec2 0x364003813b020a 0x117c068813b0aba 0x400380c90022)) (q (w 0x41400d8cc88043 0x5400b820f0246 0x157451d80130502 0xbc00686110bc6) (w 0x344004813b0042 0x1c064801108be 0x2dc003800f0002 0xecc35f831e800f))) (q (q (w 0x31c051872b00d2 0x21c1838423014e 0x34442258105007e 0x34409d8d270032) (w 0x18ac41c801108be 0x20c341802f0932 0x172007c0850c9e 0xd406140198132)) (q (w 0x204013401b805a 0x860028007005a 0x5b401d80c10e8d 0x98402f80c3109a) (w 0x1d0c375836704d6 0x14010873f0e82 0x214327802f1072 0x30d400080070012)))) (q (q (q (w 0x6200dc01b000b 0x19410d803d01f6 0x1ce4375826b00be 0x20e461a80050036) (w 0x40038009005e 0x10cc0378402800b 0x16002813b0896 0x1d0c5e883410d69)) (q (w 0x238c0a58003005a 0x1c0068833019a 0xa400280150002 0xb4040801c8033) (w 0x24000800d0bc6 0x9400c8005002a 0x6400280150002 0x6400980c28033))) (q (q (w 0x342f18005002a 0x3344d98002800b 0x6f40fb818c8007 0x410e8245175e) (w 0x4e1ce80070012 0xb4375892904d5 0x52c1ce82370006 0xbc41c801511c6)) (q (w 0x100c00080050026 0xe7411b88e30296 0x5240f74003800a 0x660c780048027) (w 0x22c55f817118fd 0x1ce200dc02f1072 0x52c00d802d01f6 0xc01788390032))))) (q (q (q (q (w 0x63a001cc350002 0xe00280030276 0x1d0439e80950dd5 0x12642c88693017a) (w 0x1c017800d0106 0xc002cbc30002 0x4ec6054019819a 0x6606680190806)) (q (w 0x51c0528001009d 0x1ef200dc0190006 0x540198ab50046 0x1fa00ec00d0bc6) (w 0x29c00b81c9003e 0x1104693800f020a 0x117c0688147003a 0x16c0a4801b0022))) (q (q (w 0x6400480030002 0x3e5e180bc8013 0x2c2200bc0030012 0x1ce401784990d1e) (w 0x400b87410e7a 0x245e18019000e 0x2ac39c40178006 0x5c0a580bd0e7a)) (q (w 0x2f0c00c80070002 0x7e200bc0030012 0xa04339826f03a6 0x6e107867f0436) (w 0x4ec00d800b0029 0x29c02f800d0bc6 0x445e1845f01a2 0x6400380010192)))) (q (q (q (w 0x100c00b80030012 0xaa003c009002e 0x2655a8015043a 0x1a005c013000d) (w 0x2c007400d81c6 0x194057400f8006 0x4006800f0e7a 0x3600180070ffa)) (q (w 0x29c02f80e30011 0x4422f80c901a2 0x1c00087fd001a 0x6001800b1786) (w 0x4ec001800b0009 0x2 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h29 h31 h55 h59 h61 h62 h76 h79 h95 h96 h97 h108 h112 h114 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2209567 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨(R Z351 u79 79),Z1394,(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R u15 Z631 15),(R Z1794 u97 97),(R (R Z2906 u119 119) u128 128),Z3984⟩,⟨Z941,(R (R Z2009 u111 111) u119 119),Z3317,Z4141⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1223 96),(R Z2324 u111 111),Z3704⟩,⟨(R u1 Z423 1),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2681,Z3882⟩,⟨Z723,Z1855,(R u125 Z2956 125),Z4017⟩,⟨(R u82 Z997 82),Z2047,Z3434,(R u82 Z997 82)⟩⟩,⟨⟨Z218,Z1288,(R u63 Z2399 63),Z3765⟩,⟨(R u15 Z513 15),(R u96 Z1649 96),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R u15 Z782 15),(R Z1903 u97 97),(R (R Z3017 u114 114) u126 126),Z4045⟩,⟨Z1065,Z2089,Z3505,Z1065⟩⟩,⟨⟨(R u15 Z305 15),Z1337,(R (R Z2539 u97 97) u114 114),Z3814⟩,⟨Z572,Z1746,Z2776,(R Z3936 u76 76)⟩,⟨(R u82 Z902 82),Z1958,(R u62 Z3188 62),Z4110⟩,⟨Z1126,(R u98 Z2148 98),Z3578,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1188,Z2233,Z3665⟩,⟨Z377,(R Z1415 u32 32),Z2647,Z3861⟩,⟨Z653,(R u34 Z1800 34),(R Z2911 u128 128),Z3996⟩,⟨Z960,Z2015,Z3328,Z4149⟩⟩,⟨⟨(R u65 Z128 65),Z1231,(R u62 Z2339 62),Z3721⟩,⟨(R u65 Z443 65),(R u29 Z1506 29),Z2692,Z3886⟩,⟨(R u15 Z735 15),Z1872,(R u62 Z2966 62),Z4024⟩,⟨(R u82 Z1009 82),(R u112 Z2055 112),Z3462,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3774⟩,⟨Z522,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u125 Z2735 125),Z3916⟩,⟨(R u112 (R u96 Z819 96) 112),(R u34 Z1916 34),(R Z3092 u59 59),Z4079⟩,⟨Z1076,Z2096,Z3539,Z1076⟩⟩,⟨⟨(R u15 Z309 15),Z1355,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨Z586,Z1764,(R (R Z2804 u114 114) u126 126),Z3943⟩,⟨(R u82 Z910 82),Z1971,(R u62 Z3194 62),Z4116⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3591,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1201,Z2276,Z3686⟩,⟨Z400,(R u96 Z1427 96),Z2655,Z3868⟩,⟨Z671,(R u34 Z1812 34),(R (R Z2933 u59 59) u61 61),Z4007⟩,⟨Z964,Z2030,Z3339,Z4156⟩⟩,⟨⟨Z158,(R u29 Z1247 29),(R u112 Z2357 112),Z3733⟩,⟨(R u65 Z452 65),(R u62 Z1519 62),(R Z2697 u114 114),Z3899⟩,⟨(R u15 Z746 15),Z1880,(R u62 Z2978 62),Z4030⟩,⟨(R u29 Z1025 29),Z2064,Z3467,(R u29 Z1025 29)⟩⟩,⟨⟨(R u65 Z239 65),Z1311,Z2488,Z3789⟩,⟨(R u15 Z531 15),(R u34 (R u1 Z1668 1) 34),(R u125 Z2746 125),(R Z3922 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4095⟩,⟨(R u82 Z1103 82),Z2106,Z3553,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨Z618,Z1778,(R Z2880 u55 55),Z3951⟩,⟨Z924,(R Z1984 u55 55),(R u62 (R Z3200 u61 61) 62),Z4121⟩,⟨Z1156,(R Z2193 u59 59),Z3596,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1215,(R Z2302 u61 61),Z3691⟩,⟨(R u1 Z414 1),(R u29 Z1453 29),Z2673,Z3876⟩,⟨Z694,(R u98 Z1838 98),(R u125 Z2944 125),Z4011⟩,⟨(R u18 Z972 18),(R u112 Z2042 112),Z3392,Z4162⟩⟩,⟨⟨(R u1 Z205 1),Z1264,(R Z2380 u126 126),Z3739⟩,⟨Z472,(R (R Z1551 u93 93) u126 126),Z2710,Z3906⟩,⟨(R (R u15 Z750 15) u31 31),Z1893,Z3001,Z4038⟩,⟨(R u29 Z1043 29),Z2077,Z3493,(R u29 Z1043 29)⟩⟩,⟨⟨Z261,(R u82 Z1325 82),Z2513,Z3803⟩,⟨(R (R Z560 u76 76) u79 79),(R u98 Z1735 98),(R u62 Z2761 62),(R Z3929 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1943 98),(R u127 (R u125 Z3161 125) 127),Z4104⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3563,(R u82 Z1115 82)⟩⟩,⟨⟨Z342,(R (R Z1389 u95 95) u123 123),Z2624,Z3839⟩,⟨(R u15 Z622 15),Z1789,Z2897,Z3958⟩,⟨Z936,Z1997,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4128⟩,⟨(R Z1176 u95 95),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3633,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1181 u95 95) u119 119),Z2226,Z3644⟩,⟨Z363,Z1404,(R Z2643 u119 119),Z3858⟩,⟨(R u29 (R u15 Z632 15) 29),(R Z1795 u97 97),(R (R Z2907 u119 119) u128 128),Z3993⟩,⟨Z948,(R (R Z2010 u111 111) u119 119),Z3318,Z4143⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1225 96),Z2329,Z3706⟩,⟨(R u1 Z424 1),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2682,Z3883⟩,⟨(R u15 Z726 15),Z1866,(R u125 Z2957 125),Z4020⟩,⟨(R u82 Z998 82),(R u112 Z2051 112),Z3452,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1290 18),(R u63 (R u15 Z2401 15) 63),Z3769⟩,⟨(R u15 Z517 15),(R u96 (R Z1653 u95 95) 96),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨Z788,(R u34 Z1906 34),Z3071,Z4046⟩,⟨(R Z1070 u93 93),Z2091,Z3506,(R Z1070 u93 93)⟩⟩,⟨⟨Z306,Z1341,(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨Z573,Z1751,Z2782,(R Z3937 u76 76)⟩,⟨(R u82 Z903 82),Z1959,(R u62 Z3189 62),Z4111⟩,⟨Z1129,(R u98 Z2151 98),Z3579,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1189,Z2239,Z3670⟩,⟨Z378,(R u96 Z1421 96),Z2652,Z3862⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1802 34),Z2912,Z3998⟩,⟨Z961,Z2018,Z3333,Z4153⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u62 Z2348 62),Z3722⟩,⟨(R u65 Z446 65),(R u62 (R u29 Z1507 29) 62),Z2693,(R Z3895 u76 76)⟩,⟨(R u15 Z739 15),Z1874,(R u62 Z2971 62),Z4026⟩,⟨(R u82 Z1011 82),Z2056,Z3463,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3784⟩,⟨(R u15 Z524 15),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2736,(R Z3918 u76 76)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u34 Z1918 34),(R Z3093 u59 59),Z4081⟩,⟨(R u18 Z1082 18),Z2097,Z3540,(R u18 Z1082 18)⟩⟩,⟨⟨Z310,(R (R Z1363 u31 31) u59 59),Z2594,Z3828⟩,⟨Z587,Z1765,(R (R Z2805 u114 114) u126 126),Z3944⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1979 u55 55),(R u62 Z3197 62),Z4118⟩,⟨(R (R Z1153 u31 31) u55 55),Z2172,Z3593,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1210 96),(R Z2297 u61 61),Z3688⟩,⟨Z403,(R u96 Z1433 96),Z2656,Z3873⟩,⟨Z681,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z4008⟩,⟨Z966,(R Z2032 u48 48),Z3341,Z4158⟩⟩,⟨⟨Z159,(R u29 Z1248 29),(R u112 Z2359 112),Z3735⟩,⟨Z459,(R u62 Z1520 62),(R Z2699 u114 114),Z3900⟩,⟨(R (R u15 Z747 15) u31 31),Z1882,Z2989,Z4031⟩,⟨(R u29 Z1032 29),Z2065,Z3488,(R u29 Z1032 29)⟩⟩,⟨⟨Z244,(R u82 Z1316 82),Z2499,Z3792⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),(R Z3923 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z4097⟩,⟨(R u82 Z1107 82),(R Z2112 u97 97),Z3559,(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z318 15),Z1370,(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u15 Z619 15),Z1779,(R Z2881 u55 55),Z3955⟩,⟨Z926,Z1985,(R u62 (R Z3201 u61 61) 62),Z4122⟩,⟨Z1158,(R Z2195 u59 59),Z3613,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1216 96),Z2307,Z3697⟩,⟨(R u1 Z415 1),(R u29 Z1455 29),Z2678,Z3879⟩,⟨Z695,(R u98 Z1841 98),(R u125 Z2945 125),Z4012⟩,⟨(R u18 Z974 18),Z2043,Z3395,Z4163⟩⟩,⟨⟨(R u1 Z207 1),Z1265,(R u63 Z2394 63),Z3741⟩,⟨(R (R Z506 u66 66) u76 76),(R u96 Z1643 96),Z2719,Z3907⟩,⟨Z777,Z1894,Z3007,Z4039⟩,⟨Z1052,Z2083,Z3495,Z1052⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1328 82),Z2525,Z3805⟩,⟨(R (R Z561 u76 76) u79 79),(R u98 Z1736 98),(R u62 Z2762 62),(R Z3930 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1944 98),(R u127 (R u125 Z3162 125) 127),Z4106⟩,⟨(R u82 Z1119 82),(R u34 Z2122 34),Z3574,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1390 u95 95) u123 123),Z2630,Z3841⟩,⟨Z625,Z1790,Z2898,Z3959⟩,⟨Z937,(R (R Z2005 u111 111) u119 119),(R u63 (R u62 Z3265 62) 63),Z4129⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2218 u108 108) u111 111),Z3635,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2227,Z3651⟩,⟨Z366,Z1410,(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨(R u29 (R u15 Z634 15) 29),(R Z1796 u97 97),(R (R Z2909 u119 119) u128 128),Z3994⟩,⟨Z950,Z2011,Z3325,Z4145⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1226 96),(R u62 Z2335 62),Z3718⟩,⟨(R u1 Z426 1),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2690,Z3884⟩,⟨(R u15 Z728 15),Z1867,(R Z2962 u123 123),Z4022⟩,⟨(R u82 Z1000 82),(R u112 Z2052 112),Z3458,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),(R u63 (R u15 Z2402 15) 63),Z3771⟩,⟨(R u15 Z518 15),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u125 Z2731 125),Z3914⟩,⟨(R u96 Z817 96),(R u34 Z1910 34),Z3085,Z4047⟩,⟨(R Z1071 u93 93),Z2093,Z3536,(R Z1071 u93 93)⟩⟩,⟨⟨Z307,Z1343,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z574,Z1752,Z2783,(R Z3938 u76 76)⟩,⟨(R u82 Z906 82),Z1962,(R u62 Z3190 62),Z4112⟩,⟨Z1130,(R u98 Z2160 98),Z3582,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1192,Z2243,Z3682⟩,⟨Z387,Z1424,Z2653,Z3864⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1810 34),Z2920,Z4005⟩,⟨Z962,Z2021,Z3335,Z4154⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1236 29),(R u62 Z2349 62),Z3724⟩,⟨(R u65 Z447 65),(R u62 (R u29 Z1509 29) 62),(R Z2695 u114 114),Z3896⟩,⟨(R u15 Z742 15),Z1875,(R u62 Z2972 62),Z4028⟩,⟨(R u82 Z1012 82),(R u112 Z2057 112),Z3464,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3786⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1663 1) 34),(R u125 Z2743 125),(R Z3920 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R Z3094 u59 59),Z4091⟩,⟨(R u18 Z1083 18),Z2102,Z3542,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1364 u31 31) u59 59),Z2598,Z3829⟩,⟨Z588,Z1768,Z2859,Z3949⟩,⟨Z917,(R Z1982 u55 55),(R u62 (R Z3198 u61 61) 62),Z4119⟩,⟨(R (R Z1154 u31 31) u55 55),Z2179,Z3594,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1212,(R Z2299 u61 61),Z3689⟩,⟨Z405,(R u96 Z1438 96),Z2664,Z3874⟩,⟨Z692,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z4009⟩,⟨Z967,(R u112 Z2039 112),Z3343,Z4159⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u29 Z1254 29),(R u112 Z2368 112),Z3737⟩,⟨Z460,(R u96 Z1538 96),Z2700,Z3901⟩,⟨(R (R u15 Z748 15) u31 31),Z1888,Z2994,Z4032⟩,⟨(R u29 Z1037 29),Z2070,Z3489,(R u29 Z1037 29)⟩⟩,⟨⟨Z247,(R u82 Z1319 82),Z2511,Z3794⟩,⟨Z558,(R u34 Z1720 34),Z2753,(R Z3926 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4099⟩,⟨(R u82 Z1109 82),(R Z2115 u97 97),Z3560,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z320 15),Z1375,(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u15 Z620 15),Z1780,(R Z2883 u55 55),Z3956⟩,⟨Z934,Z1988,(R u62 (R Z3202 u61 61) 62),Z4125⟩,⟨Z1161,(R Z2196 u59 59),Z3620,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1217 96),(R u125 Z2308 125),Z3701⟩,⟨(R u1 Z420 1),(R u29 Z1464 29),Z2679,Z3880⟩,⟨Z718,Z1852,Z2948,Z4013⟩,⟨(R u18 Z981 18),(R u112 Z2045 112),Z3399,Z4165⟩⟩,⟨⟨(R u1 Z211 1),(R Z1282 u93 93),(R u63 Z2396 63),Z3756⟩,⟨(R (R Z509 u66 66) u76 76),(R u96 Z1644 96),(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨(R u15 Z778 15),(R Z1900 u97 97),(R (R Z3013 u114 114) u126 126),Z4040⟩,⟨Z1053,Z2086,Z3496,Z1053⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1329 82),(R (R Z2537 u97 97) u114 114),Z3806⟩,⟨(R (R Z563 u76 76) u79 79),(R u98 Z1739 98),(R u62 Z2767 62),(R Z3934 u76 76)⟩,⟨(R u18 Z890 18),(R u98 Z1948 98),(R u127 (R u125 Z3164 125) 127),Z4108⟩,⟨(R u82 Z1120 82),(R u34 Z2126 34),Z3575,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1392 u95 95) u123 123),Z2636,Z3848⟩,⟨(R u29 Z628 29),Z1791,Z2901,Z3981⟩,⟨Z938,(R Z2006 u111 111),(R u63 (R u62 Z3266 62) 63),Z4130⟩,⟨(R Z1178 u119 119),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3637,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1186,Z2232,Z3661⟩,⟨Z374,Z1414,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R u29 Z637 29),Z1799,(R (R Z2910 u119 119) u128 128),Z3995⟩,⟨Z952,Z2014,Z3327,Z4147⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1228 96),Z2338,Z3719⟩,⟨(R u65 Z440 65),Z1500,Z2691,Z3885⟩,⟨(R u15 Z729 15),Z1868,Z2965,Z4023⟩,⟨(R u82 Z1007 82),(R u112 Z2054 112),Z3460,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1296 18),(R u112 Z2476 112),Z3773⟩,⟨(R u15 Z519 15),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u125 Z2734 125),Z3915⟩,⟨(R u112 Z818 112),(R u34 Z1911 34),Z3086,Z4048⟩,⟨(R Z1074 u93 93),Z2094,Z3538,(R Z1074 u93 93)⟩⟩,⟨⟨(R u15 Z308 15),Z1349,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z575,Z1763,Z2795,Z3942⟩,⟨(R u82 Z907 82),Z1965,(R u62 Z3193 62),Z4114⟩,⟨Z1141,(R Z2166 u108 108),Z3589,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1198,(R Z2244 u48 48),Z3684⟩,⟨Z388,(R u96 Z1425 96),Z2654,Z3866⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 Z1811 34),Z2922,Z4006⟩,⟨Z963,Z2027,Z3337,Z4155⟩⟩,⟨⟨Z146,(R u29 Z1242 29),(R u112 Z2356 112),Z3729⟩,⟨(R u65 Z449 65),(R u62 (R u29 Z1510 29) 62),(R Z2696 u114 114),Z3898⟩,⟨(R (R u15 Z745 15) u31 31),Z1877,(R u62 Z2977 62),Z4029⟩,⟨Z1023,Z2060,Z3465,Z1023⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1308 18),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3787⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1666 1) 34),(R u125 Z2744 125),(R Z3921 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),(R Z3096 u59 59),Z4093⟩,⟨(R u18 Z1087 18),Z2103,Z3543,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1366 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z590,Z1777,Z2872,Z3950⟩,⟨Z922,(R Z1983 u55 55),(R u62 (R Z3199 u61 61) 62),Z4120⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2191 u59 59),Z3595,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1213 96),(R Z2300 u61 61),Z3690⟩,⟨Z406,(R Z1444 u76 76),Z2665,Z3875⟩,⟨Z693,(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z4010⟩,⟨(R u18 Z971 18),Z2040,Z3363,Z4160⟩⟩,⟨⟨Z194,Z1259,(R u112 Z2370 112),Z3738⟩,⟨Z471,(R u96 Z1540 96),Z2706,Z3904⟩,⟨(R (R u15 Z749 15) u31 31),Z1892,Z2995,Z4036⟩,⟨(R u29 Z1038 29),Z2076,Z3491,(R u29 Z1038 29)⟩⟩,⟨⟨Z249,(R u82 Z1323 82),Z2512,Z3801⟩,⟨(R (R Z559 u76 76) u79 79),(R u34 (R Z1729 u2 2) 34),(R u62 Z2755 62),(R Z3928 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1942 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4103⟩,⟨(R u82 Z1113 82),Z2117,Z3561,(R u82 Z1113 82)⟩⟩,⟨⟨Z330,Z1381,Z2623,Z3837⟩,⟨(R u29 (R u15 Z621 15) 29),Z1781,(R Z2884 u55 55),Z3957⟩,⟨Z935,Z1991,(R u63 Z3235 63),Z4127⟩,⟨Z1167,Z2211,Z3632,Z1167⟩⟩⟩,⟨⟨⟨Z113,(R u96 Z1222 96),(R u125 Z2310 125),Z3703⟩,⟨(R u1 Z421 1),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2680,Z3881⟩,⟨Z720,Z1854,(R u125 Z2955 125),Z4014⟩,⟨(R u18 Z983 18),(R u112 Z2046 112),Z3432,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1286 u93 93),(R u63 (R u15 Z2398 15) 63),Z3763⟩,⟨Z512,(R u96 Z1646 96),(R (R Z2722 u55 55) u61 61),Z3910⟩,⟨(R u15 Z779 15),(R Z1901 u97 97),(R (R Z3016 u114 114) u126 126),Z4044⟩,⟨Z1059,Z2088,Z3500,Z1059⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R (R Z2538 u97 97) u114 114),Z3809⟩,⟨Z569,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2768 62),(R Z3935 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),(R (R u125 (R Z3175 u93 93) 125) u126 126),Z4109⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),Z3577,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨(R u29 (R u15 Z630 15) 29),Z1792,Z2904,Z3982⟩,⟨Z940,(R (R Z2008 u111 111) u119 119),(R u63 Z3269 63),Z4131⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3639,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
