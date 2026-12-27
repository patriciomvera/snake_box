import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2576540 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1597475) (lf 90119) (lf 90119)) (lf 12416524425) (lf 581647) (lf 136905641238713)) (node (node (lf 112711552868493) (lf 117660629778496) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607889) (lf 66526426882073) (lf 3211559)) (node (node (lf 118207768879239) (lf 133056611369066) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558553) (lf 8929260084949279064226) (lf 3391835)) (node (lf 19193315342) (lf 175930450911280) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 96218878664843) (lf 133605092925651) (lf 16980549869)) (node (node (lf 720655664502898824) (lf 1876163) (lf 720655664502898824) (lf 720655664502898824)) (lf 102816619602099) (lf 1117012018828214424) (lf 3309875)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 1612345848116297766) (lf 3162467)) (node (lf 1859747) (lf 1679555) (lf 132506990739632) (lf 16241524850))) (node (node (node (lf 110512261243017) (lf 133052584837166) (lf 110512261243017) (lf 110512261243017)) (lf 1450157) (lf 7852466261) (lf 3293443)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 1810525) (lf 3350935)) (node (lf 50031738707987) (lf 172627285393450) (lf 1621361843598295080) (lf 3506539)) (node (lf 56628003282983) (lf 127008023044231) (lf 133605831098546) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (lf 1450033) (lf 1540279456911474758) (lf 3391773)) (node (node (lf 1677910035) (lf 15704342629) (lf 1677910035) (lf 1677910035)) (lf 1396146674501730326) (lf 139103053652125) (lf 3342667)) (node (lf 1279072873654419468) (lf 16980074669) (lf 1630362445917470794) (lf 3252619)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 139104664576181) (lf 10469810204)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 50033618231379) (lf 136905574121656)) (node (node (lf 122891) (lf 126456722931776) (lf 122891) (lf 122891)) (lf 1466419) (lf 12691900403601495457816) (lf 3244331)) (node (node (lf 819738705199775878) (lf 16644964472) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524279136281) (lf 860261) (lf 3539291)) (node (lf 106113677893777) (lf 1597507) (lf 132507057627309) (lf 1335440))) (node (node (node (lf 13355786375) (lf 100067235512366) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 120410953375891) (lf 3129472)) (node (node (lf 792721505079361672) (lf 15705071722) (lf 792721505079361672) (lf 792721505079361672)) (lf 102816619585683) (lf 1558296054712647754) (lf 3424567)) (node (lf 1269787) (lf 136901614297241) (lf 128108608643271) (lf 3408231)) (node (lf 1384611) (lf 1876169) (lf 1666395641519816786) (lf 10200834072))) (node (node (node (lf 1138699) (lf 105565330604086) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 14564368595) (lf 3482023)) (node (node (lf 14161436819) (lf 136353804124246) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 68725718605909) (lf 3473729)) (node (lf 102814874558603) (lf 12550824107) (lf 136905372803273) (lf 3309933)) (node (lf 56628003266567) (lf 15638012103) (lf 66528306159669) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 117660227125306) (lf 11476885643) (lf 11476885643)) (lf 1369129474381414440) (lf 119311441748119) (lf 3408159)) (node (node (lf 47832447000599) (lf 16241279077) (lf 47832447000599) (lf 47832447000599)) (lf 100617327796375) (lf 1135028616763637916) (lf 3490127)) (node (lf 10537361549) (lf 12953428125) (lf 15906726091) (lf 3539321)) (node (lf 3825541159) (lf 1053962173263995074) (lf 9298262528114529304756) (lf 16107405340)))) (node (node (node (node (lf 1597579) (lf 15435874339) (lf 1597579) (lf 1597579)) (lf 32438747488267) (lf 63228026216531) (lf 1121530463204868280)) (node (node (lf 3154239495) (lf 136352327729216) (lf 3154239495) (lf 3154239495)) (lf 63225475784723) (lf 119311441666201) (lf 3440943)) (node (node (lf 84122774184073) (lf 138555109113976) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023593) (lf 1908965) (lf 3342685)) (node (lf 1335331) (lf 811075) (lf 1974503) (lf 12886081600))) (node (node (node (lf 11208417415) (lf 13087653934) (lf 11208417415) (lf 11208417415)) (lf 8633913990596238000266) (lf 8043744303020015894674) (lf 1056889)) (node (node (lf 3422740499) (lf 16241942642) (lf 3422740499) (lf 3422740499)) (lf 6863008549520194945170) (lf 121510733439179) (lf 3211577)) (node (lf 6107144219) (lf 106115288604825) (lf 128108608413863) (lf 3178857)) (node (lf 1482921) (lf 1026937276964864194) (lf 134706483716307) (lf 102264782405656))) (node (node (node (lf 2885804043) (lf 119858981978166) (lf 2885804043) (lf 2885804043)) (lf 26941189316623) (lf 14832836821) (lf 3178765)) (node (node (lf 46732801187861) (lf 126458467762266) (lf 46732801187861) (lf 46732801187861)) (lf 2007221) (lf 8389369885) (lf 3178821)) (node (lf 120409073868939) (lf 102816283967642) (lf 9150666052579048063176) (lf 3391859)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 66528305913909) (lf 95667980976156))) (node (node (node (lf 147337511018506) (lf 126456320278586) (lf 147337511018506) (lf 147337511018506)) (lf 97318524493969) (lf 118761685926038) (lf 3522847)) (node (node (lf 3691175943) (lf 16912449637) (lf 3691175943) (lf 3691175943)) (lf 828762948696850582) (lf 193522637176920) (lf 3342675)) (node (lf 10537312397) (lf 16979959965) (lf 129207851638955) (lf 3391869)) (node (lf 7046897705) (lf 14832738507) (lf 66528306077753) (lf 11677319203)))) (node (node (node (node (lf 1105927) (lf 1966115) (lf 1105927) (lf 1105927)) (lf 90067113590792198824411146) (lf 102157552558725185994768402) (lf 1711438235534524524)) (node (node (lf 95667176464522) (lf 14630469699) (lf 95667176464522) (lf 95667176464522)) (lf 63225878437907) (lf 1117012018962530504) (lf 3211569)) (node (lf 119307280507017) (lf 106115288719541) (lf 57731273482311) (lf 3440993)) (node (lf 811043) (lf 1859779) (lf 1892527) (lf 1876112))) (node (node (node (lf 92919001325703) (lf 15369355310) (lf 92919001325703) (lf 92919001325703)) (lf 3288702989) (lf 5973385299) (lf 3187075)) (node (node (lf 5570453523) (lf 16913031292) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 120960977617050) (lf 3440955)) (node (lf 6107127827) (lf 7084382990303170461848) (lf 1044962122311188646) (lf 3359083)) (node (lf 1876149) (lf 6912794631) (lf 134156727894226) (lf 117657945423896))) (node (node (node (lf 5033517067) (lf 128655075131446) (lf 5033517067) (lf 5033517067)) (lf 1360112928808026126) (lf 14832803989) (lf 3211543)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 31339772698647) (lf 139103053766861) (lf 3293509)) (node (lf 981886983818403978) (lf 16980123835) (lf 59930565173323) (lf 3539315)) (node (lf 100617059360903) (lf 6107521035) (lf 139104933028083) (lf 10469531676))) (node (node (node (lf 112710479093899) (lf 136351925076026) (lf 112710479093899) (lf 112710479093899)) (lf 132503030833297) (lf 1777753) (lf 3260709)) (node (node (lf 84023517546404981246148614) (lf 133056342933606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 35737953558581) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 1812127759) (lf 1135012671294636188) (lf 1639370194860933164) (lf 3383707)) (node (lf 15637749927) (lf 14832738445) (lf 13872528070710125199416) (lf 12482723875))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335363) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 5033746447) (lf 136905641107641)) (node (node (lf 918828892453707914) (lf 119859653066816) (lf 918828892453707914) (lf 918828892453707914)) (lf 7084346957107568115856) (lf 8120901717) (lf 3309863)) (node (node (lf 118209782161559) (lf 136355146301546) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 8929278099347788546210) (lf 3440987)) (node (lf 157231907782670) (lf 1441222253865271344) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 133605361361107) (lf 16980549853)) (node (node (lf 792713258540826760) (lf 15435874371) (lf 792713258540826760) (lf 792713258540826760)) (lf 100617462112403) (lf 1794139) (lf 3326259)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 1612345848116068390) (lf 3309923)) (node (lf 434221) (lf 1745091) (lf 1990771) (lf 16644178040))) (node (node (node (lf 900803498022609030) (lf 136351119769646) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879686285) (lf 5973385237) (lf 3326211)) (node (node (lf 14161207443) (lf 128657222615126) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 6241869909) (lf 3375425)) (node (lf 85232590957988797898440714) (lf 172627285393434) (lf 136905372803303) (lf 3539307)) (node (lf 56628540153895) (lf 963880284776317062) (lf 2007157) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 105565599039546) (lf 10403045515) (lf 10403045515)) (lf 35737416622125) (lf 1540279456911474710) (lf 3490077)) (node (node (lf 1677910023) (lf 15705350250) (lf 1677910023) (lf 1677910023)) (lf 1396146124410372118) (lf 1135028616763703500) (lf 3359055)) (node (lf 10805813403) (lf 16980074653) (lf 1630362445917470762) (lf 3375481)) (node (lf 8486322021408760414342) (lf 120410282221707) (lf 139104933028053) (lf 15369207836)))) (node (node (node (node (lf 1597575) (lf 14630469667) (lf 1597575) (lf 1597575)) (lf 32438747504683) (lf 63227757764691) (lf 136905573990584)) (node (node (lf 3154239499) (lf 128655746220096) (lf 3154239499) (lf 3154239499)) (lf 32439284441139) (lf 136903762043093) (lf 3309867)) (node (node (lf 963853893275631750) (lf 16913399932) (lf 963853893275631750) (lf 963853893275631750)) (lf 35737953542169) (lf 893029) (lf 3178845)) (node (lf 106113677861009) (lf 581699) (lf 8855504637150434525356) (lf 11678122030))) (node (node (node (lf 10134610055) (lf 102266258800686) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 133605092909203) (lf 8658067577)) (node (node (lf 1204243) (lf 1966147) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 1558296054712647706) (lf 3473719)) (node (lf 1946378259) (lf 106115288703129) (lf 128108608643239) (lf 3424615)) (node (lf 1417379) (lf 1745101) (lf 1666395641519816754) (lf 10939990040))) (node (node (node (lf 1006739467) (lf 12214362166) (lf 1006739467) (lf 1006739467)) (lf 1433647) (lf 14832804051) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1515701) (lf 68725718605853) (lf 3506497)) (node (lf 120407060603019) (lf 12550824091) (lf 136905372803241) (lf 3342701)) (node (lf 56628540137479) (lf 13490512009) (lf 68727329415253) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 106114751783085) (lf 119311441649815) (lf 3440927)) (node (node (lf 3691175955) (lf 16242221170) (lf 3691175955) (lf 3691175955)) (lf 828762948696850582) (lf 1135028616360984732) (lf 3162451)) (node (lf 14832345243) (lf 16980123821) (lf 130307900137643) (lf 3187075)) (node (lf 7046766631) (lf 981896882577490058) (lf 9298276040562678857908) (lf 133051376877596)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 50033618214931) (lf 2072701)) (node (node (lf 385039) (lf 138551351017536) (lf 385039) (lf 385039)) (lf 32439284424723) (lf 136903762043033) (lf 3457327)) (node (lf 101715631349911) (lf 66524816023577) (lf 1941733) (lf 3318163)) (node (lf 319523) (lf 1630403) (lf 1974447) (lf 1597584))) (node (node (node (lf 13355901063) (lf 117659421818926) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 8929188018558074372242) (lf 8658034753)) (node (node (lf 5570224147) (lf 16643981379) (lf 5570224147) (lf 5570224147)) (lf 8929061901273753084066) (lf 121510733439131) (lf 3326265)) (node (lf 50029725442067) (lf 136902151184553) (lf 15504007367) (lf 3211625)) (node (lf 1876137) (lf 1630279) (lf 134706483716275) (lf 105563317338136))) (node (node (node (lf 5033287691) (lf 12214640694) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417126) (lf 16443449557) (lf 3244301)) (node (node (lf 10182981059645284720658) (lf 128657491050586) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1499191) (lf 12839492372788973043740) (lf 3195205)) (node (lf 837755303000948874) (lf 12953542837) (lf 8855486620552901755048) (lf 3424627)) (node (lf 100617059377319) (lf 1044953874296258696) (lf 112434528969722038816768052) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783057) (lf 972895731106496662) (lf 3178789)) (node (node (lf 5838659591) (lf 16913309820) (lf 5838659591) (lf 5838659591)) (lf 101167352037526) (lf 1859683) (lf 3359063)) (node (lf 14832345237) (lf 864793395117523100) (lf 1062978719843958954) (lf 3416479)) (node (lf 11879653543) (lf 15906480331) (lf 66528305946681) (lf 11678277678)))) (node (node (node (node (lf 1543626759) (lf 1966243) (lf 1543626759) (lf 1543626759)) (lf 90068884478223274941366282) (lf 102158438002440724053245970) (lf 1711438235534524508)) (node (node (lf 95667176464518) (lf 14631329882) (lf 95667176464518) (lf 95667176464518)) (lf 92484965266054652776169490) (lf 977398781112287384) (lf 3244337)) (node (lf 119307280490633) (lf 101717107974297) (lf 57731273482279) (lf 3490145)) (node (lf 1368227) (lf 827477) (lf 131957100691630) (lf 15436218470))) (node (node (node (lf 92919001391241) (lf 126455514972206) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 6241820755) (lf 3195139)) (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 120960977551514) (lf 3473723)) (node (lf 3959644171) (lf 9150449853405299277976) (lf 1908841) (lf 3391851)) (node (lf 1026919682631073954) (lf 12027736550504384708614) (lf 134156727894194) (lf 119856968712216))) (node (node (node (lf 9597722763) (lf 16107618358) (lf 9597722763) (lf 9597722763)) (lf 11879702695) (lf 9003002018649834406036) (lf 3244315)) (node (node (lf 954862087250813074) (lf 138553095848026) (lf 954862087250813074) (lf 954862087250813074)) (lf 30239992635415) (lf 121510733389981) (lf 3342661)) (node (lf 1286173) (lf 12550840477) (lf 59930565173291) (lf 3277173)) (node (lf 127005875364007) (lf 7181262859) (lf 136905641320661) (lf 13087506460))) (node (node (node (lf 112711552835723) (lf 138550948364346) (lf 112711552835723) (lf 112711552835723)) (lf 106114751733905) (lf 5973401685) (lf 3309861)) (node (node (lf 100615582834835) (lf 136354877866086) (lf 100615582834835) (lf 100615582834835)) (lf 31339772813337) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 157231907782670) (lf 1581121) (lf 1639378441399468076) (lf 3408255)) (node (lf 12416589993) (lf 1062970472097464460) (lf 13872528070710125068344) (lf 12483584058))))) (node (node (node (node (node (lf 1138823) (lf 1597603) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 183623408467982) (lf 136904835801273)) (node (node (lf 1171471) (lf 12885729344) (lf 1171471) (lf 1171471)) (lf 8855301943827497320616) (lf 5973385241) (lf 3326247)) (node (node (lf 118209782145171) (lf 138554169589866) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 1876069) (lf 3473755)) (node (lf 88521223381137) (lf 12953526449) (lf 139104396091597) (lf 10201727000))) (node (node (node (lf 9597689991) (lf 16912449571) (lf 9597689991) (lf 9597689991)) (lf 129204227498123) (lf 120410819158163) (lf 16980484317)) (node (node (lf 792721505079378060) (lf 15436636262) (lf 792721505079378060) (lf 792721505079378060)) (lf 133602945179827) (lf 51133398278219) (lf 3359031)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 1612345298024710182) (lf 3342691)) (node (lf 827445) (lf 1679561) (lf 64329148555315) (lf 16912613500))) (node (node (node (lf 900812294115631238) (lf 138550143057966) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417357) (lf 7852499029) (lf 3350935)) (node (node (lf 12013756563) (lf 16107880534) (lf 12013756563) (lf 12013756563)) (lf 1482931) (lf 8389369947) (lf 3408193)) (node (lf 102814874558611) (lf 172627285327898) (lf 136904835915977) (lf 3178861)) (node (lf 30239724199943) (lf 1035937878814244998) (lf 68727597867123) (lf 16107372568))) (node (node (node (lf 11476787339) (lf 12482797626) (lf 11476787339) (lf 11476787339)) (lf 35737416622121) (lf 1540279456911376406) (lf 3522845)) (node (node (lf 3691192343) (lf 1966181) (lf 3691192343) (lf 3691192343)) (lf 101717107957911) (lf 995415378645057692) (lf 3440975)) (node (lf 121506840682651) (lf 12953493661) (lf 1630361895557480490) (lf 3424633)) (node (lf 8486322024707295297670) (lf 129206375243915) (lf 139104933028021) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 14631067738) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 63228026200147) (lf 1121530463204868280)) (node (node (lf 3154239495) (lf 16107700288) (lf 3154239495) (lf 3154239495)) (lf 63225610018867) (lf 119311441764505) (lf 3359023)) (node (node (lf 963870385950048390) (lf 136355683172466) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524816023605) (lf 958565) (lf 3244381)) (node (lf 88521156264080) (lf 614467) (lf 9298226494919463764140) (lf 12214992950))) (node (node (node (lf 11208351879) (lf 105564793733166) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 133605361344659) (lf 1056893)) (node (node (lf 1543675923) (lf 1966275) (lf 1543675923) (lf 1543675923)) (lf 133602945163411) (lf 1558296054712582170) (lf 3506487)) (node (lf 1946378251) (lf 136902151184565) (lf 15638257863) (lf 3457383)) (node (lf 1482915) (lf 1876173) (lf 1666395641519685682) (lf 95667712540696))) (node (node (node (lf 2885787659) (lf 13087719478) (lf 2885787659) (lf 2885787659)) (lf 26941189349415) (lf 16443416787) (lf 3547567)) (node (node (lf 15944596496403) (lf 14630559834) (lf 15944596496403) (lf 15944596496403)) (lf 16443187381) (lf 8389369941) (lf 3522881)) (node (lf 120409073885339) (lf 12550758555) (lf 132506789159081) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 15638143177) (lf 68727329415221) (lf 10469269532))) (node (node (node (lf 13624500363) (lf 12483076154) (lf 13624500363) (lf 13624500363)) (lf 97318524526737) (lf 118211661586583) (lf 3473695)) (node (node (lf 5838659603) (lf 16643981413) (lf 5838659603) (lf 5838659603)) (lf 101167352135846) (lf 761945) (lf 3277139)) (node (lf 10805813389) (lf 16980123805) (lf 15772442827) (lf 3219847)) (node (lf 3825606697) (lf 1053954476615417994) (lf 2039929) (lf 136349911810076)))) (node (node (node (node (lf 1597587) (lf 15704342563) (lf 1597587) (lf 1597587)) (lf 58827026554891) (lf 63227757748243) (lf 68727329366109)) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (lf 63225878470707) (lf 136903762026649) (lf 3522863)) (node (lf 119307817394327) (lf 94298575369917379513745432) (lf 2007269) (lf 3375457)) (node (lf 352291) (lf 1663171) (lf 1925351) (lf 14362476630))) (node (node (node (lf 13356032135) (lf 119858445107246) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 8929206032956583854226) (lf 1056833)) (node (node (lf 3422773267) (lf 16644595832) (lf 3422773267) (lf 3422773267)) (lf 8929043885775664726162) (lf 120960977617098) (lf 3359035)) (node (lf 50031738724379) (lf 136902151184537) (lf 15504007335) (lf 3309929)) (node (lf 1482925) (lf 6912925767) (lf 134706483585203) (lf 10201096216))) (node (node (node (lf 2885902347) (lf 15369420854) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417102) (lf 14564368533) (lf 3277077)) (node (node (lf 86321931657363) (lf 16107913306) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796967) (lf 139103053766869) (lf 3227973)) (node (lf 981870491076804746) (lf 12953542829) (lf 9150634525732254580904) (lf 3473779)) (node (lf 100616656707719) (lf 1663051) (lf 112434676543674628493180980) (lf 102265050841116))) (node (node (node (lf 95117487743115) (lf 16107651130) (lf 95117487743115) (lf 95117487743115)) (lf 106114751766673) (lf 118761685827734) (lf 3195173)) (node (node (lf 5838921751) (lf 128658296356966) (lf 5838921751) (lf 5838921751)) (lf 100617260679318) (lf 63229100089443) (lf 3424599)) (node (lf 14832345229) (lf 1135012671697354924) (lf 1941613) (lf 3539325)) (node (lf 12416524455) (lf 13758980237) (lf 66527500640313) (lf 12214255651)))) (node (node (node (node (lf 2617368583) (lf 16241279011) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 102158438020455122562727954) (lf 1711438235534458972)) (node (node (lf 95667109314694) (lf 1876035) (lf 95667109314694) (lf 95667109314694)) (lf 92487031301390908245950482) (lf 1117012018962530456) (lf 3162419)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 56631493189671) (lf 3514795)) (node (lf 1400995) (lf 178127595274306) (lf 16175177961) (lf 15704653930))) (node (node (node (lf 110511187435657) (lf 128654538260526) (lf 110511187435657) (lf 110511187435657)) (lf 7315234829) (lf 7852433491) (lf 3227907)) (node (node (lf 14161191059) (lf 14362124374) (lf 14161191059) (lf 14161191059)) (lf 7852171315) (lf 990912328639266970) (lf 3506491)) (node (lf 6107127819) (lf 1531963) (lf 66527500754985) (lf 3441003)) (node (lf 1368103) (lf 127008023060679) (lf 134156727763122) (lf 10201374744))) (node (node (node (lf 10403029131) (lf 133053121708086) (lf 10403029131) (lf 10403029131)) (lf 11745452199) (lf 1761367) (lf 3326235)) (node (node (lf 954862087519248530) (lf 15435874405) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828646) (lf 139103053766813) (lf 3211591)) (node (lf 1279072873654468628) (lf 16980074677) (lf 59930564976683) (lf 3309941)) (node (lf 127005875298439) (lf 58829979607051) (lf 136905641320629) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 12885450816) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 8120901719) (lf 3326245)) (node (node (lf 118207768879251) (lf 138553901154406) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136309) (lf 133606435250403) (lf 3211609)) (node (lf 19193348118) (lf 1441222253865271344) (lf 139104396091627) (lf 3441023)) (node (lf 11879653513) (lf 614471) (lf 13872528070709319761976) (lf 12885426211))))) (node (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 1728595) (lf 136905574121688)) (node (node (lf 3154239499) (lf 15369502784) (lf 3154239499) (lf 3154239499)) (lf 8855234388183685070992) (lf 8120901657) (lf 3162411)) (node (node (lf 118209782145159) (lf 16242311282) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136297) (lf 827491) (lf 3490139)) (node (lf 106113677893785) (lf 106115221553312) (lf 139104396091565) (lf 10470162460))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 133605361377491) (lf 139104597410012)) (node (node (lf 792721505079378056) (lf 15704342595) (lf 792721505079378056) (lf 792721505079378056)) (lf 133603213615283) (lf 51133398278171) (lf 3408183)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 15638257891) (lf 3359079)) (node (lf 10773348927599370633250) (lf 1745097) (lf 64329148424243) (lf 85772107743256))) (node (node (node (lf 900812294652502150) (lf 102266795671606) (lf 900812294652502150) (lf 900812294652502150)) (lf 1941677) (lf 7852433429) (lf 3449251)) (node (node (lf 14161240211) (lf 133055269191766) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 6241869853) (lf 3440961)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 136904835915945) (lf 3244397)) (node (lf 56628540203047) (lf 14564270279) (lf 66528306159701) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 13087752250) (lf 13624270987) (lf 13624270987)) (lf 1369121227842879528) (lf 1540278906820018198) (lf 3359007)) (node (node (lf 5838675991) (lf 1966309) (lf 5838675991) (lf 5838675991)) (lf 101717107859607) (lf 1135028616763703452) (lf 3457359)) (node (lf 10537361557) (lf 16980123829) (lf 15906726115) (lf 3449251)) (node (lf 1384489) (lf 129207314768011) (lf 9150688575524852891828) (lf 128653330300956)))) (node (node (node (node (lf 1335435) (lf 1335397) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 63227623530515) (lf 136904768684216)) (node (node (lf 122887) (lf 133053792796736) (lf 122887) (lf 122887)) (lf 63225878454323) (lf 136903762043081) (lf 3408175)) (node (node (lf 1253401) (lf 138554706460786) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 1876195) (lf 3293533)) (node (lf 105563922071704) (lf 680003) (lf 1974507) (lf 12483428410))) (node (node (node (lf 13355835527) (lf 11677491246) (lf 13355835527) (lf 13355835527)) (lf 8633859947400709554314) (lf 8929206034056162730178) (lf 8658067521)) (node (node (lf 1812127763) (lf 16241279043) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 1558295504352788506) (lf 3522871)) (node (lf 3959660571) (lf 136901614280857) (lf 15638257831) (lf 3539303)) (node (lf 1417385) (lf 1876181) (lf 1666395090623021106) (lf 100065759117336))) (node (node (node (lf 1812062219) (lf 117659958689846) (lf 1812062219) (lf 1812062219)) (lf 26941189349391) (lf 14295916693) (lf 3383707)) (node (node (lf 46731190542357) (lf 15369715802) (lf 46731190542357) (lf 46731190542357)) (lf 1482901) (lf 6241820701) (lf 3547567)) (node (lf 120409073868947) (lf 102816351084699) (lf 136904835670185) (lf 3482023)) (node (lf 88859811084653856798556166) (lf 14564270217) (lf 68727597867061) (lf 10940022812))) (node (node (node (lf 7453250302387237781643) (lf 15369453626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751783081) (lf 118761685926086) (lf 3490079)) (node (node (lf 47832446984211) (lf 16644874360) (lf 47832446984211) (lf 47832446984211)) (lf 101167352135830) (lf 1056861) (lf 3293523)) (node (lf 14832378013) (lf 16980025501) (lf 15772442795) (lf 3375485)) (node (lf 7046832169) (lf 1053962173196812426) (lf 66528306077785) (lf 138548935098396)))) (node (node (node (node (lf 873787397950750854) (lf 15704809578) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831861259) (lf 63228026183699) (lf 14020102025498824900700)) (node (node (lf 96216999387271) (lf 14362894422) (lf 96216999387271) (lf 96216999387271)) (lf 63225610002451) (lf 136903761928345) (lf 3178801)) (node (lf 101715094462601) (lf 94300641405253634983526424) (lf 1892455) (lf 3408225)) (node (lf 417827) (lf 1728707) (lf 1925295) (lf 14630912090))) (node (node (node (lf 84122371432583) (lf 11677769774) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 1744981) (lf 3162371)) (node (node (lf 5570256915) (lf 16912449603) (lf 5570256915) (lf 5570256915)) (lf 8929061900174174208146) (lf 990912328639266970) (lf 3391803)) (node (lf 3959644179) (lf 136901614182553) (lf 15503777959) (lf 3342697)) (node (lf 1876141) (lf 5839052807) (lf 133605898215603) (lf 13087473688))) (node (node (node (lf 5033385995) (lf 126456051843126) (lf 5033385995) (lf 5033385995)) (lf 1360113478899384334) (lf 16443482325) (lf 3162391)) (node (node (lf 99516339658901) (lf 133055537627226) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796951) (lf 121510733455517) (lf 3260741)) (node (lf 981886983818403986) (lf 12953542813) (lf 1925227) (lf 3506547)) (node (lf 127005875314855) (lf 7181393995) (lf 112434676557187076642734132) (lf 105563585773596))) (node (node (node (lf 112709673787531) (lf 133053390143546) (lf 112709673787531) (lf 112709673787531)) (lf 132504104607917) (lf 118211594469526) (lf 3227941)) (node (node (lf 47832446984199) (lf 16108011622) (lf 47832446984199) (lf 47832446984199)) (lf 1515577) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 8117288054694580748428) (lf 1135009372759752860) (lf 68726792478765) (lf 3359103)) (node (lf 11342766217) (lf 15906611405) (lf 13872528070710125199448) (lf 12215148598)))) (node (node (node (node (lf 4764852231) (lf 16241680498) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 120410953392339) (lf 139104664527069)) (node (node (lf 6493974569610265067656) (lf 1597541) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92487031319405306755432466) (lf 1117012018962432152) (lf 3277107)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 1612345848116297798) (lf 3539297)) (node (lf 1466531) (lf 1646787) (lf 16175145137) (lf 1966224))) (node (node (node (lf 110512261177481) (lf 16107552814) (lf 110512261177481) (lf 110512261177481)) (lf 1417387) (lf 6241853525) (lf 3260675)) (node (node (lf 10403111059) (lf 15369683030) (lf 10403111059) (lf 10403111059)) (lf 3825639445) (lf 120410617757850) (lf 3522875)) (node (lf 6107389979) (lf 32439015923739) (lf 1621353597059760168) (lf 3457387)) (node (lf 30239724216359) (lf 118210990497927) (lf 1099011914909499570) (lf 15369175064))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 792729753094504590) (lf 48934106587159) (lf 3375389)) (node (node (lf 1237015) (lf 15436914790) (lf 1237015) (lf 1237015)) (lf 1396146674501828630) (lf 139103053717661) (lf 3244363)) (node (lf 1279072873654468620) (lf 12550774941) (lf 58830516477995) (lf 3342709)) (node (lf 6715398561535624495238) (lf 12175328519691862294538) (lf 139104664576213) (lf 119857237147676))) (node (node (node (lf 112710479126669) (lf 13087801408) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 5973401625) (lf 3162407)) (node (node (lf 100615582834823) (lf 16108044394) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558569) (lf 8634112179769926238370) (lf 3359067)) (node (lf 19193348110) (lf 175930450911288) (lf 132507057873101) (lf 3473791)) (node (lf 15637815465) (lf 614415) (lf 136905641238745) (lf 12886237248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1482489c42708dd 0x1c9a48ac1930332 0x1de433347278ef2 0x1a4248bc6c30ccf) (w 0x121c3e049198ece 0x24763bc86c29237 0x242448fc4870f89 0x248e09f817c9243)) (q (w 0x1b32492c8d910f2 0x1d9c33546cd8c9a 0x246c47d49278e56 0x24a63b387649237) (w 0x12441d8492b8d8e 0x24be3bc868c925b 0x1c663b287670e31 0x6043b2c6670e29))) (q (q (w 0x193c3bb86289263 0x24ce3bc87768c9f 0x1ad249ac6290e2a 0x1c4c33d46b58ef2) (w 0xe7449bc1a70db2 0x24ee324872c9273 0x24cc3b1493d8a4a 0x1a3249fc6291267)) (q (w 0xbdc177468d923a 0x19c632686709283 0xbca4a1c1c704a5 0x1fa24a2c0ff03b2) (w 0x18a24a3c8d5098e 0x19bc32589498f02 0x1a4c3a7866c9297 0x253e06f82ee929b)))) (q (q (q (w 0x14944a8c1bd05e9 0x2556080847492a7 0x216a4abc13f02fd 0x9524acc8f703ae) (w 0xabc00b495b8426 0x1dac34e495d833e 0x69c14e86730d3b 0x258618182dc92bf)) (q (w 0x11a4b1c2cd0bd5 0xef40f04965804e 0x14dc23a4967806a 0x25ae4a6817e92d3) (w 0xac24b6c0e50301 0x1ad4361496f8586 0x18b41bf834112e3 0x25d6249860e92e7))) (q (q (w 0x6024bbc5d90b79 0x15243034979922e 0x225c404801692f7 0x25fe192811c92fb) (w 0x1b2c38dc71d0e35 0x1b9e3a786e69303 0x1eca4c1c27d070d 0x1c7437449858c6a)) (q (w 0x191e32386a88dd3 0x1b163b887730d89 0x261e0a3814b002d 0x1c5437fc7790dfd) (w 0x262e32586bc9313 0x19a44c6c7730d6d 0x262e4c58706931f 0x220a4c8c63510c5))))) (q (q (q (q (w 0x261c43549938c6a 0x5a4c3c8670ff6 0x524406c89b101a 0x261e4c3814d028a) (w 0x265641388b9002d 0x1ffe43f87ff002d 0x1fee43387fb002d 0x24b23bec77d0c51)) (q (w 0x1924349492d891a 0x1b263648257132f 0x55e0ac800d02ad 0x566008801502a5) (w 0x26661ca83970969 0x17ea352c7790d49 0xa241a1499b9256 0x267e32586ac933b))) (q (q (w 0x189a4d0c66f05c2 0x1bd24d1c5130a2a 0x269633586f58ece 0x1de437949a788ca) (w 0x26a6323866a8de7 0x267e337899f05c5 0x1fde42687f7002d 0x1a4c4d5c74f0efd)) (q (w 0x26be12b89ad8c52 0x232234ac64d0d29 0x26c6440884f0606 0xec24d9c1db05e9) (w 0x11f442f49b589b2 0x1dcc3b849b7909e 0x192e325866e9373 0x6ea4ddc4930c15)))) (q (q (q (w 0x1db433a49bd83f2 0xbba358c1a70d62 0x9ac0dd49bf8652 0x22fc40481ba9383) (w 0x270e368839c9013 0x209e47988270375 0x19160d386450cf9 0xafe1ce82bf126d)) (q (w 0x270233ec5d90c15 0x17744de48f384de 0x66c305860f0a2a 0x26f628a85ba926f) (w 0x26041c049c18a1e 0x271e2148470938b 0x27260cd819f05e9 0x272e1c9839708ed))) (q (q (w 0xe024e6c5d90b75 0x1de437146c98d92 0x273e3b987008dc7 0x2746317862b1121) (w 0x274e47e85431215 0x19b24eac5d90c0d 0x18c444849d78dce 0x18c442f49d98c6a)) (q (w 0x1aa648c86a893b7 0x24660cd819f05d9 0xb3c22c817301b9 0x19243368180859f) (w 0xb1417644598d26 0x96e48c88f304b6 0x1b92324c9a70301 0x104446846938ece)))))) (q (q (q (q (q (w 0x24743bb46e591f2 0xc5a3bbc6290702 0x5a18bc8ed0d62 0x5a358c7f31062) (w 0x3723f9c9cb1392 0x136c0bb48f3858e 0x247631888fa9233 0x269e28785150b71)) (q (w 0x7824e4c45904ad 0x4bc3f241e18336 0x1c743c049dd90e2 0x602337c66f0f03) (w 0x18c448449df9296 0x144428a860893c3 0x3ec15482ee93c7 0x20cc23e884293cb))) (q (q (w 0x1ce63bc873893cf 0x1d4a3bcc2130689 0x19404f49e98ece 0x7ec141405f80be) (w 0x186c362837e8507 0x27ae289858c8d8b 0xd0a4f6c6c306fd 0x9624b8c37f12e2)) (q (w 0x1dac31b46a98d52 0x69c001867313df 0x27ce106821513e3 0x1d424fac5c70bf5) (w 0x84c12c49f78ee6 0x1d443b9872893f3 0x37622a80dc8e53 0x115648183031115)))) (q (q (q (w 0x1a3612a868d0701 0x18de31c86370005 0x16b231cc5c30c31 0x1dcc34749fb8b8a) (w 0x1f2235bc6b713fb 0xdda4ffc3010606 0x210a500c1af0362 0x20b2501c8790426)) (q (w 0x1afa502c8290606 0x171430d464d8c9a 0x281e0e385248d7f 0x14060d0850f0a01) (w 0x185a504c6b50edd 0x170c3134a0b89a2 0x283e2be8626941b 0x284643f83031169))) (q (q (w 0x12d44dac4d51369 0x1d464fe87509427 0x28362d485751419 0x1cfa50ac14f0971) (w 0xb443134a178e9e 0x189c16885e69433 0x287614a83429437 0x1a9c50fc7730e75)) (q (w 0x288e22684329443 0x1cf2512c4f50ac9 0x15843a9c7530ece 0x19341a04a278b52) (w 0x1cee4fe873a9453 0x12fa4fec1c705b9 0x1baa515c395072e 0x28b636886eb8ed6))))) (q (q (q (q (w 0x2242517c53b0a3d 0x109c25f4a318612 0x1d9e3b3872a9467 0x28d6018803508ed) (w 0xec251bc4510761 0xdca51cc453079e 0xa2417a4a3b8482 0x183c16685e8947b)) (q (w 0x12042fd42cd8c0e 0x222427a888a8903 0x28365068560947f 0x290629d85c30c0d) (w 0x154a521c2c30671 0x2916303860b0406 0x782523c99704a9 0x292e1778a4983ea))) (q (q (w 0x1eac00b4a4d85ea 0xb2c1c347ab8f6e 0xc4f786d08f6f 0x165c27f46d1873a) (w 0xb442f549ef8b32 0x6a400b4a4f8c46 0x181c28a82cc8353 0x294e27985ba94a3)) (q (w 0x182252ac2ab05e9 0xb8429082f70a76 0x2966155835094af 0x168252dc241070d) (w 0x114c3134a5d84c2 0x22ec09a87dc94bf 0x298e2a7860694c3 0xec227fc50f09fd)))) (q (q (q (w 0x224a01fc1b3007e 0xf0a532c62d0c6a 0x271427843c3878e 0x139c1d584e8938b) (w 0x13a6213847089cf 0x299e26c83e10975 0x16e24aac92d12a9 0x108c25c8a6988ae)) (q (w 0x181c101860a94d7 0x11dc1e3847094db 0x29c61fc80a294df 0xc44223823d1271) (w 0x57c30d861d061a 0x197c3b7837f02ba 0x1d942784a738d86 0x4a42608a7582fa))) (q (q (w 0xfc425c4a77896a 0x39c0be4a79897e 0x29f615585c094f7 0x5fa53fc7730cd1) (w 0x24cc2fd4a81931e 0x2a0e2e289338c52 0x1dea542c93509e1 0x18a42548a87939e)) (q (w 0x2a2e31684c51513 0x29ca546c3d90da1 0xd12539c6330262 0x1ac1f64a8f931e) (w 0x602548c4b9096a 0xdfa549c2df1352 0x16d42f34a958c5e 0x266c1bf4a978592))))))) (q (q (q (q (q (q (w 0xfdc2c6499b8c66 0x159419f85ae8b1b 0x15c62b883509533 0x2a6e01483cb008d) (w 0x248c380ca7f0e01 0x1b4253fc13f095a 0x12b254ec4130812 0x1c1254fc3d70262)) (q (w 0x5f239fc73f0e9e 0x94023474f825e 0x12b2012c0a9014a 0x26242784aa1898a) (w 0x5fa551c4ab1313 0x24c337c6290cde 0x2a9e15585ba954b 0xb7a554c94b02f9))) (q (q (w 0x2a124d4c17d1352 0x8ac52c4aab898e 0x1b6e36d839c955b 0xe1a557c48709e1) (w 0x13045424ab184f6 0x2ad60f981e09567 0x1dcc3bdc77b0c51 0x2144ef4ab78ee2)) (q (w 0x18a43c086f89573 0xed455dc4650f03 0x2afe4a58922957b 0x1dc43b9871709e1) (w 0x2b062688a848ee3 0x131c42283630fa1 0x2adc30b4ac3898a 0x75419282f2958b)))) (q (q (q (w 0x2b2607a8aba958f 0x1cb631489ab0e59 0x1be24d5c1030f59 0x19343c146f98e3a) (w 0x2b3631483471597 0x2b3e38f86cd1529 0x1e0c357c6cf0d5d 0x11c2568c62905be)) (q (w 0x182a569c46f0066 0xbdc1c34ad58652 0x2b4c1e2846e95af 0x78256dc47915b3) (w 0x2b7617682ef0062 0x18a256fc13f1599 0xca43d6477f8efe 0x2b8e07a817c95c3))) (q (q (w 0x1d7249fc93f0bf9 0xe742ea86d90e26 0x2b9e18f82ec95cb 0xbba574c78108c1) (w 0xa942dd4aeb8186 0x2b844144aed8bba 0x1b5636a839c95c3 0x12a2577c71509e1)) (q (w 0x3d416f49899312 0x2bce2a1860695e3 0x189a57ac32305e5 0x180c1774af78bb2) (w 0x2bee09f834695f3 0x154a57ec3b308e5 0x170c30d4aff83f2 0x2c0e09f84ac9603))))) (q (q (q (q (w 0x11bc23b81030941 0x1b6636c839c960b 0x16e42e082c90bd5 0x2c2651a82f2960f) (w 0x147c29281eb0a81 0x2c362c7883e9617 0x121c23880fd0f59 0x18b45424b0f88f2)) (q (w 0xe72589c4c51623 0xe044164a2d945a 0x1c1e38e8706962b 0x12fa58bc4510969) (w 0x2b2c3144b1982a2 0x2c6e23c8a849597 0x13c222dc0d908b5 0x2b2c1a14acf959e))) (q (q (w 0x281418989aa963b 0x1a4c39549ab905a 0x131431388448d27 0x2a1c255472b8982) (w 0x282430d4a058c52 0x2a1e1a2882a9413 0x182a4a8c0df12a1 0xe642804b1f8646)) (q (w 0x25960fb89648a03 0x13fa479c0bb11e5 0x67c15b44ff8342 0x77e0cd81de856f) (w 0x10c20f2c19b03c9 0x14542f34431872e 0x17a628a85e88bcf 0xad2281c1a10a05)))) (q (q (q (w 0xe5c21a42b5833e 0x8b60ce822c886b 0x8ba118c19d0461 0xe541f5422f833a) (w 0x10be1cb842e87d7 0x78a219c3970865 0xe4c1e241e38336 0xace0cf82b2878b)) (q (w 0x258a158c19f0561 0x14542f549638a2a 0x162e289858a8bd7 0xfa21f6c39507d9) (w 0xe541f743e9872a 0x1546288855087df 0x15522a9c5110aa5 0x67c4b745558a22))) (q (q (w 0x28e628a8a3892df 0x27ba511c3971445 0xe4c1e149ef8342 0x2a5e28a8a968787) (w 0x86a527c457149d 0x66c4b3421b832a 0x14fe284853e92cf 0xeea2eac50d0ba9)) (q (w 0xe341ef43bb8716 0x8760ca821c87bf 0x175a2a0c5090a81 0x14342e945d78a1a) (w 0xa7e0cb829e8ba7 0xa6a14ec1970539 0x64c0e6429b832e 0x15ee285857a839b)))))) (q (q (q (q (q (w 0x10722bcc50b0af1 0xe3c20c441d871e 0x106e1c7841a8833 0x74210cc1950431) (w 0x64c0e741d18326 0x13e60cc84f8839f 0x13ea27bc19909ed 0x3fc56344fb8332)) (q (w 0x257e0cb895e958f 0x27ca18bc821062d 0xe3454649f3832a 0x271631a89c4951b) (w 0x1dda54ec38f1539 0x19040014b218c5e 0x190e32180028c83 0xa31dc63b0005))) (q (q (w 0x18fc001463d8c7a 0x18fe33981a68007 0x69a339c675034d 0x19e40d346758cee) (w 0x69e33d81a68cef 0xe7233cc6d30739 0x1e0c314439d8dae 0x19863b986608c53)) (q (w 0x1992331c71d0cc5 0x1dac39046658d9e 0x195e3b586568cf7 0x1a1a33fc76b0cfd) (w 0x1db431d46878ed6 0x19ce3b686728c77 0x18f233cc76d0cf1 0x1d8433a463d8ec2)))) (q (q (q (w 0x1b3e3b086d48ceb 0x19da001c74d0005 0x1d341ce46778e9a 0x1b4e38986ee873b) (w 0x190236ac7130e1d 0x1c4c36c46418e26 0x1976360865c8daf 0x1a8a342c6c10d09)) (q (w 0x1b0435946a38d82 0x190e36086428d67 0x5a0cdc19b002d 0x68400b41ad835a) (w 0x6460c880168343 0x5a0cec19d002d 0x6ac00b419f833e 0x1b0640180168357))) (q (q (w 0x5a36cc80f002d 0x207c00b46ef9026 0x1c4e40d80168e1f 0x5a38ec7cf002d) (w 0x205c00b47219046 0x5e3c480168e9b 0x6ea004c0090375 0x4c0dd400f801e)) (q (w 0x6ee40281ba8027 0x13da27cc39109f1 0xe4427d44f78722 0x13e628384f889f7) (w 0x13ea27bc50709ed 0xe6427f44fb8a0e 0x140e28785028ec3 0x2a5a3b5c50f13dd))))) (q (q (q (q (w 0x1454527476d889a 0x6861cc81a08ee7 0x1b020c8c8010321 0x227c36c46c18712) (w 0x6ee45081ba8db3 0x1c3a377c8a50ddd 0x22b4389470f9162 0x1c763ed871c8e27)) (q (w 0x1d32390c8b50e41 0x1e4c00b474d9152 0xdf6317837c802f 0x101212dc38504b5) (w 0x1b9c257846702f2 0x1df43bf89cf0dea 0x4d41a143858ef6 0x1e26172896e8f07))) (q (q (w 0x1e4e0078009033d 0x4fc3e7c3d7095d 0x20164e7877a9007 0x16ea407c3d71511) (w 0x24e2409c4310192 0x2adc30d48178a7a 0x1c0618a4c9037 0x208e11f822e903f)) (q (w 0x34063889f86a2 0x27be32786c29143 0x1a82527c70102fd 0x4bc1a14a898c82) (w 0x2ade1da8460952f 0x29a2591c13115c5 0x11342e04a698896 0x275c0bf4b258b76)))) (q (q (q (w 0x91c2c54b27880a 0x3cc07686428b17 0x201454f4b298302 0x2cae2658a9e900b) (w 0x1702596c0c30861 0x27bc1c14b2f89e6 0x2a0654083449663 0x1ac2599c6430de1)) (q (w 0x2cd600780130012 0xa2459bc4070b79 0xa242038b2e9673 0x294e1448a52965f) (w 0x20fa59dc2891281 0xff42b04b3d8b22 0x2d060f982ec967f 0x118c09484070971))) (q (q (w 0x1be40738a7b1687 0x29625a2c9490c96 0x10ac23b48239046 0x2d261e08476968f) (w 0x2a525a5c4171519 0xccc59a4b4d93de 0xdfa5a7c839065a 0x1b9c20249ef93de)) (q (w 0x1e0c2d384aa96a3 0x169c30d47838c36 0x2d4e07484628b4f 0x16a25aac289129d) (w 0x1b5c39a4b578b86 0x2d6e321873696b3 0x2d7633987330a7d 0x11842b08a170ded)))))))) (q (q (q (q (q (q (q (w 0x10441eb83b509ea 0x2b4c05f86b08def 0x1ac3584b5f88e2 0x2b4c25a84b9017e) (w 0x9041434b6188e2 0x4a40be4287870e 0x162e2c5862696c7 0x2b8c5704b658bc6)) (q (w 0x2d9e2f1862695c3 0x2da620383d50969 0x11c25b5c12915c5 0x170c3054b6d880e) (w 0x132c09a878296df 0x4c426584aa8f07 0x207e064881e96e3 0x1c0a2f3c2d10bcd))) (q (q (w 0xbc23b470393d2 0x179e2f3862696e7 0x15ea1ddc6dd0775 0x159436ec561046e) (w 0x2dde2c7883c96eb 0x106a59ac8391669 0x2dee05b8b79945a 0x2c3441e4b7d895a)) (q (w 0x2e0604786d096ff 0x13d45c1c5911075 0x20f41eb85750ac2 0x7c429f4b858afa) (w 0x20b25c3c9330bee 0x13841d84b8986fe 0xa0458a4b8b89be 0x2e363c58b1584c2)))) (q (q (q (w 0x116a5c7c407101d 0x1d2a22dc5df0842 0x114452f4b918c8a 0x2e4e13c8b3494bf) (w 0x12ba5caca5f0bcd 0x4fc2574b979532 0xecc203846e9733 0x11bc06184349737)) (q (w 0x1d1c2bc4b9d88ea 0x20ec27a8b748af3 0x1dec50f883f0b22 0x2e7e047864296eb) (w 0x1dec4dc86bf16e9 0x1b3c3a3884307ae 0x20bc41b848316fe 0x16aa5baca851086))) (q (q (w 0x13b45ba4ba189ee 0x2e165c288449747 0xe9c52f844d15b1 0x2e142c88a1b0c4e) (w 0x21142d188391062 0x2e961da8b82970b 0x2e14419841108c2 0x25243bd86f9143e)) (q (w 0x20fc5ba84c50982 0x273c5be4b759746 0x20dc1eb880f0ef6 0x11f42418b77105e) (w 0x2dde4218b75107e 0x98414083831059 0x2dde5bb8a8496fb 0xedc232801b0809))))) (q (q (q (q (w 0x2e8e2768b76970b 0x17562fe82c10ba9 0x2e9e2ef84210b71 0x2e222eac5d50bed) (w 0x18a4366884506da 0x61401e81249753 0x26ac18987ad0922 0x2ea41b682f7105a)) (q (w 0x13fc5d383b10f16 0x20e4418857d0b0a 0x211426387d11082 0x29741c049ab898a) (w 0x170c41685f70a76 0x24a44d5872b06da 0x2cf4314877d0d9a 0x131c3e88843107e))) (q (q (w 0x2dd45bb84c5108a 0x2e0c41f49ab9746 0x1445618a8696eb 0x129c5c28405153a) (w 0x1bd43748461094a 0x18a43be89490c9a 0x26ac4198b75076a 0x2e8c5bb87f1106e)) (q (w 0x17862f085ba9357 0x190c1ed80890809 0x15f441e80f30db6 0x2a1e3f8882f106e) (w 0x2dd641788370739 0x1bb420e85c50c31 0x15d4543884516ea 0x2524374877b1372)))) (q (q (q (w 0x118423280b30876 0x2a1e1da877d0dea 0xeac5bbc58f1521 0x14925d1c8310bce) (w 0x13d41818b85039a 0x12d441e882d07aa 0x16843c5858f0502 0x279c23084071086)) (q (w 0x19e43408833076a 0x2a0c2fb81f10a76 0x168c5d188450b8a 0x2a1c5ba86ed083a) (w 0x1194203843b0166 0x1d9c49486e908c2 0xed43be89490dea 0x20d4421882f106e))) (q (q (w 0x279c41984c11356 0x1194059841c950f 0x2a1c5c14b7588c2 0x1df44948b86950f) (w 0x189c22685e69753 0x1ccc5d44ba39746 0x28b45ba4ba98cf2 0x2eae16b829a945b)) (q (w 0x1c36367870d09a5 0x20fa5d6c4070b71 0x2e420c4a87950e 0x3a5d7c5ab0b52) (w 0x8ec1c04bb186ca 0x2ece18681a70c32 0x6245dac281070d 0x1e2c5d9882d176f)))))) (q (q (q (q (q (w 0x13443e887f1106e 0x17dc29e86d705ee 0x20bc41b8a830b8a 0x1df449486290d9a) (w 0x2ece266877b1372 0x24b45dcc3f50141 0x38401487ad030a 0x22406f864308ee)) (q (w 0x1b6c0bf817d010a 0x20bc41b88391062 0x13443e884cd0fe2 0x1ac45af878b0032) (w 0x12e4094806b028e 0x1f442608427096a 0x2ecc41f4bbb89a2 0x133441788371752))) (q (q (w 0x210c5dd88410b8a 0x19c454389ab106a 0xffc0bf4ba98c52 0xf5425d81291767) (w 0x164441d84f50ac2 0x2e8c2ba857d107a 0x287c31486710982 0x20d45d488450ef6)) (q (w 0x2e8e41f85a31356 0x2a442c28b150b41 0x1d742ea853b0b1e 0x20bc41b88310dae) (w 0x175642288350982 0x128401481850141 0x37c1d283f508ee 0x5fc0be8a91010a)))) (q (q (q (w 0x1f440a386b10b1e 0x1e2c2ea8437099e 0x4a44218831107e 0x12e425a806b16be) (w 0x20d442084270982 0x19c44948ba91746 0x2a1c314877d0d9a 0x41c5a445d59356)) (q (w 0x2c5606f817c950f 0x17525a4c3b308e9 0x109c5b045d589da 0x2d862ea8a8496bf) (w 0x186a5d1c3bd08dd 0x26042784ba98ee2 0x4ac3e8498186fe 0x23c1d8863709ae))) (q (q (w 0x101402484b914f2 0x2c541d986b10252 0x2c3c238846f15a6 0x1fc441788391062) (w 0x26e435f47d188f2 0x2efe4208bbd8ef6 0x37c0c083ff0fa1 0x20dc4e1847908e2)) (q (w 0x18a43388483105e 0x11bc1de89490dd2 0x29a458347d188f2 0x2d7c58687d109fe) (w 0x20c43098bbf084e 0x279c23c85d51072 0x210c5b089ab106a 0x2ebc05c8b328bab))))) (q (q (q (q (w 0x17bc0e585a90b56 0x20a428f85250092 0x2b4c08183b30d62 0x20bc587847108de) (w 0x120c23e84790fe2 0x1b423e8c4870f5a 0x20a435882970092 0xee423a81030202)) (q (w 0x16bc2f7851f0766 0x1f4420384290b52 0x11e43f8882f106e 0x121c3d688350906) (w 0x27a42c8883b09ea 0x163c41e877d0ece 0x210c5b089e71082 0x2e342d047d19356))) (q (q (w 0x16e4314861f0d9a 0xf241de858f09fe 0x109c5af846f136a 0x20c42ea88450fa2) (w 0x20d44f384791072 0x28ca2eacb611356 0x175441f47d18296 0x5441f384ba8bab)) (q (w 0x279e47981229357 0x2c3e1a88361045d 0x13c25b0c40108c9 0x2243684b8d89a2) (w 0x2f061e08474977f 0x2f0e1a882c50569 0x10ca5e2c28905bd 0x11825e3c4bb018e)))) (q (q (q (w 0x17cc30d4bc9880e 0x29ce2658a729797 0x10cc450c0c91141 0x2f3e06f8b6c979b) (w 0x12e45e8c4070b59 0x2f561448bd097a7 0x179a5ebc3d50975 0xfb425d4bd98b0a)) (q (w 0x10cc00680c717b7 0xaac1764bdd9522 0x2f8617b837e97bf 0x2f8e26d84d70761) (w 0x86e33a86890435 0x1582344c3bf08e9 0x161431346158c2a 0x101c1ea8a0c97cb))) (q (q (w 0xada506c4b90976 0x2f9e17a82f30586 0x2fa61de848f08e9 0x2a1417b84790c15) (w 0x2df42d04beb86fe 0x181c307861f05ee 0x11e441f878b0a92 0x1b342ea84c1150a)) (q (w 0x3b42334b7d8c52 0x102c5df4bed882a 0x2e145f68461080a 0x122c1d84bbf876a) (w 0x1a41164bef891e 0x2fce0838bc097e3 0x2fd624b84950761 0x2e025fbc335070d))))))) (q (q (q (q (q (q (w 0x2efc202847b0112 0xb325c0c3b517da 0x182a5dfc3a70a92 0x2f1c25a4bf98bd2) (w 0x2fee1658b34978f 0xbca5fec3350c1d 0x12e25ffc4750a62 0x11345bb4c01828e)) (q (w 0x20c416686070756 0x22431b4b779072 0x300e4ef8aa9016a 0x16a42d785cb1386) (w 0x11bc23a840701be 0xecc1da83b91066 0x20dc5bb853b0a3e 0x21142ea87f1105e))) (q (q (w 0x1df44f4876709ea 0x20f44208b3d1076 0xff430a8bae96ef 0x1bac30acb0b076a) (w 0x133436b89c30e6a 0x27a43b384f5150a 0x11e43bd8a1f0efa 0x2cf441d883f16ee)) (q (w 0x17b44178837108a 0x20f441a88410baa 0x1ba45c04b77961a 0x29ec5704b818df2) (w 0x2e041ea84bd0252 0x181c2e185a9080e 0xed428f853b0c1e 0x192c3f8882f106e)))) (q (q (q (w 0x16a4520851e95c3 0x11c423a84070766 0x28340948aa901be 0x25242ea8ae11066) (w 0x287c3be89e90ece 0x164441d84f50ef6 0x7d417381de9483 0x77e23a85390062)) (q (w 0x20f44208a41107d 0xb9e41a8b77161a 0x29062f2831d0c11 0x840e686410d05) (w 0x2b2423283db03d6 0x2e0428f852517da 0x1fc44178837076a 0x1b6a0e6c6f909ea))) (q (q (w 0x2242d486430876 0x170c54280e301c2 0x20dc3138aa902fe 0x252432587f1105e) (w 0x20fa0f5c77d13d2 0x4a40f586838b0a 0x2fbc2498a0d0f5a 0x27a450f81cd1066)) (q (w 0x25243be877b0ece 0x11e459e883b09ea 0x175441c8b7705ce 0x20f441888351082) (w 0x1cd458541eb961a 0xed40e6847b0dae 0x73627a882f106e 0xee423a80df1805))))) (q (q (q (q (w 0x14ec28f89c30766 0x16a42d782cd0b96 0x2efc56c84070896 0x1d9c4f481cd1066) (w 0x13d441f89490efa 0x20e44188b3d1076 0x17b43f8882f106e 0x211441e88410baa)) (q (w 0x183a0e6c4c11636 0x26d20efc3bd03be 0x2c340f581cd16fa 0x73641a88391062) (w 0x299c2c0834d0ae5 0x165428041eb87c2 0x1df44f485a8859b 0xbd22e5c4f505cf))) (q (q (w 0xc743054ac98552 0x2dde16885e895c3 0x2dbe17b8b6f0c35 0x151c5bec3270c1d) (w 0x300e01d81249703 0xcdc3d680e91051 0x150c41f4c05864e 0x20fc2c88ad8980f)) (q (w 0x302e60385d49813 0x2e5c10b84170c85 0x130c56186db1056 0x15943f8882f106e) (w 0x1a2c09f8218972f 0x12b420b80550c82 0xee411b8b97101e 0x13d428f85650ac2)))) (q (q (q (w 0x27a450f8c0b1076 0x1df43bd87070ece 0x21043f8882f1292 0x734586883d07ae) (w 0xc8c5c44c0d8a76 0xbdc2d582951052 0x20ac303860f0b86 0x2cf441d84f51586)) (q (w 0x193c3be86c313d2 0x734586883d1082 0x20aa561cc0d0baa 0x16ac144833f06a2) (w 0x4a410486070b86 0x27a450f84ad0aca 0x25243be877b0e0e 0x2b0c59e883b09ea))) (q (q (w 0xf5c42085d5181a 0x20ae0e68b0d107a 0x2c4a561c40d1695 0x104455b4b4b88f2) (w 0x20ae58d882a981b 0x13d41eb83b9172d 0x149400e8b96981f 0x13d44158c0f080a)) (q (w 0x287c586883d07ae 0x1ba4383876713d2 0x20ec4a4877d0ef6 0x73642081cd167a) (w 0x1df23c0c7811819 0x2be42dd482b93d2 0x2b862ee8ae095f3 0xbdc19186c51059)))))) (q (q (q (q (q (w 0x2e5e21685c08d8b 0x1682606c9b515ed 0x30462c48c0f84f2 0x1b12341c6830e55) (w 0x1754303860f0b86 0x3940be46c5898a 0xfdc1f984b48e57 0x305626c8af69827)) (q (w 0x304e2138c1317dd 0x11bc41883c91811 0x192c5dd8a849813 0x2d2c41a84791292) (w 0x2f242dc4bbb839a 0x305e41d84ff076a 0x30662ee82a70b79 0xed454284cd1459))) (q (q (w 0x252437c883f1706 0x21145a58bbb1066 0x7342d1882f106e 0x1a0c4074a2d88f2) (w 0x2cf427f85b9080e 0x176441c883117de 0x20f40e68a2d0baa 0x2cf460b4683961a)) (q (w 0x252437c86831066 0x17542ec84791062 0x1a0e58681cd145a 0x2cf65f78c131829) (w 0x1bcc16f8b3908c5 0x20a41bf86c30d4a 0x2cd44168c05064e 0x182417b82cb169e)))) (q (q (q (w 0x130457b8247180e 0x20cc2ec84791636 0x28b43418835167a 0x20c441c85d5039a) (w 0x16e42038ae88de7 0x1bcc41d84ff076a 0x1a0c41a8b3d1066 0x11e451685d9161a)) (q (w 0x17540e688391062 0x2a8421c8b7a8d07 0x28b65d6880e8de7 0x20a2574c83d09fe) (w 0x147a5a5c2e515a2 0x1bcc4074b7b87fa 0x20fc2c7883d07ae 0x7342d1882f106e))) (q (q (w 0x2c4c4a48707098a 0x7ec5c946f3908a 0x15d441f85a10f16 0x183c2e185dd0c2e) (w 0x74368478b8c0e 0x10142048413009e 0x13141eb880f1542 0xed44a487070dd2)) (q (w 0xed42918b7f0813 0x302c3be883b0ece 0x1fc441788370a76 0x170414482dc96ff) (w 0x164441d84ff0812 0x183c36282f71052 0x20f44078407107e 0x20c43be8647161a))))) (q (q (q (q (w 0x7343f8882f106e 0x2dfc26286830baa 0x3022204c8450de6 0xa245a546c5884e) (w 0x20fc2c884ff0b82 0x1b1430782f7161a 0x20c4213847101be 0x102441a86830baa)) (q (w 0xcd45c446c5839a 0x101c230847f0f5a 0x175430585b905ee 0x2c041da81cd0d06) (w 0x20fc2a1883b09fe 0x21142ea8831161a 0x1be4327876f0d86 0x1e2c36288331292))) (q (q (w 0x17540e6864f0ede 0x2dd2362c8450d06 0x13b41ce86ed174a 0x13345af8833107e) (w 0x252436286f90982 0x21142d1882f106e 0x7343418409106a 0x1b1603e809e8813)) (q (w 0x1bce57b836309c9 0x20fc2a1883115d1 0x73434185d90c0e 0x2bda3c5c5d50812) (w 0x108c4da83b10b0a 0x1eb43c588348f5b 0x15242c784ff0b72 0x20e4418883f0a86)))) (q (q (q (w 0x1a0c20485d90c0e 0x2fea27fc5d5039a 0x13fc2608af7048e 0x10242ec8a6d0c16) (w 0x7362ea81cd0d06 0x2b72204c8130b71 0x5e425544ff8556 0x19ee33d863e8bab)) (q (w 0x154a341c0050211 0x4a40bf478b83fe 0x99c33986988fe3 0xe9c2f18a448d33) (w 0x152c2a181e09027 0x16bc15e85d69053 0x11fc5a948318b52 0x20ee5b283b0906f))) (q (q (w 0x20f64da8b670761 0x2ba60bf812d1651 0x13c2586cbe30975 0xd9c59a47198e32) (w 0xe9c2724b4b86d6 0x14f40e1852096a7 0x2d7e07a81808387 0x147a5b2c2bb12bd)) (q (w 0x1d742e94b678766 0xfc451b475d8dae 0x2e0e2038a8a96ff 0x11c25c4c1511559) (w 0x16e25c9c42b020a 0x2e9621085db8bb6 0x2eb61d283ab0931 0x12625ddc0f51245))))))))) (q (q (q (q (q (q (q (q (w 0xb141584bfb879a 0x301e1578350980b 0x1592604c69f0535 0x37c5544c0b842e) (w 0x30062168c009827 0x2f6260ac4490869 0xc9c3044bd98756 0xc343224c178a8e)) (q (w 0x307620884629837 0xd1260fc41108c1 0xa24176498b9316 0xa6c35186da9843) (w 0x182a612c2bd1847 0x152c5a54c278bca 0x2cd42f286089697 0x30a613b827d169e))) (q (q (w 0x161c5a786210c11 0x21145a58c290b42 0x18b44168843107e 0x2a4a416c6350c62) (w 0x187c303483f81ca 0x4c45278a9e908b 0x73641681cc949f 0x17a2416c3330c1d)) (q (w 0x2d3e3048b4b88a6 0x66a614c1350955 0xafa615c0310186 0x5740f682390886) (w 0x134456742bf82be 0x2b3e189885e8887 0x257a114c22906a1 0xc4c4c04c2d816a)))) (q (q (q (w 0x4ec3214981890e 0xc341bf4c2f826e 0xdfc160861a9863 0x98c132863e9867) (w 0x4e409e8640986b 0x30e6185837e986f 0x30ee1318265034d 0x1fda61ec2c506a1)) (q (w 0x2442a8013001e 0x114c22485b8987f 0x310e22484309883 0x311625d80c70969) (w 0x2cb2324c0e70c91 0xe9c24f4b2d8892 0x215461f449d893a 0x9ec1988386893f))) (q (q (w 0x311e31a8948987f 0x2a410283d10049 0x1fdc4ae8b969893 0x17742dd4c4b909a) (w 0x4d43bc4c4d854e 0xcac198849e989f 0x314e098817e98a3 0x16a262ac9b50971)) (q (w 0x170c30647298e52 0x11bc61584748c1b 0xec422884b898af 0x316e174835098b3) (w 0xac262ec0c1033d 0x317e2e085b90592 0xf12630c5770c31 0x11dc2388c63878e))))) (q (q (q (q (w 0x1702633c42918cb 0xb242e04c69884e 0x1702635c4270b72 0x31b62138c6b0562) (w 0x3162637c2271785 0x76c1794c5994f2 0xd441a982b498e3 0x1ade35b834098e7)) (q (w 0xbba63ac3bd0761 0x7840d881f5056e 0x7044f84c7797ce 0x13d42d44c798392) (w 0x31f64f188ee98f7 0x94a63fc9f70b59 0xa5416e4c818d2a 0xe4428389f09907))) (q (q (w 0xf341e48474990b 0x18f43298070990f 0x32263118b768ca7 0x11dc238802f18c5) (w 0x1ade35b825898c7 0x11dc23883bd18b1 0x112c25d4c8b9396 0x3082646cb190866)) (q (w 0x19341298341037a 0x112c2194c218d2a 0x32461458340991f 0x324e10984f50ac5) (w 0x234a51ec1bd1479 0x3340ae4c9589ea 0x13d42d540cd8266 0x325e2ec8aa68267)))) (q (q (q (w 0xb142b983490561 0x32662c0862707e2 0x189c25883490ae5 0x32761a584ba9937) (w 0x25bc64d85690c4a 0x2fbc1e684090c12 0x32464c83970762 0x31042ec85bb0b72)) (q (w 0xac464d86f28ad3 0x31042b481b90a26 0x16ec2dc80c91932 0xd843c945698bb2) (w 0x181c4b782c30a22 0x3242b4860b14da 0x17642dd85b9072e 0x116622c82588ad3))) (q (q (w 0x962379c0e513bd 0x24c4ef49ad935a 0x26ba64dc0e51933 0x2c4c44149af838e) (w 0x328656087e8993f 0xed43244ca39216 0x1fc0544ca5918a 0x27f64fe81cc994f)) (q (w 0x32a643a812f0fd1 0x1012655c1fb0c11 0x18a2656c8f7076a 0x19043454a299452) (w 0x243874caf8432 0x22658c8eb001e 0x1e4a659c26f04d6 0x8c265ac26f04d6)))))) (q (q (q (q (q (w 0x243fd4231847e 0x78a65bc86f001e 0x32da0f1c25f0b32 0x4c3ff4cb78026) (w 0x32e64438009001e 0x32ee2dd8b2512c5 0x220238cc7190bf5 0x10c265ec889076a)) (q (w 0x91c3134cbf8896 0x330e3b684b31983 0x33160fd81f504bd 0x331e26284c70fdd) (w 0x1e9a664c76b0b75 0x1eea665c7ed090e 0x1552666c8d9090e 0x10ac6324ccf990e))) (q (q (w 0x78e66281e299a3 0xfb2669c3b30809 0x1c1266ac4bf14f2 0x1c1625483b316a2) (w 0x2d4619683330011 0x331c3ef84d111b5 0x163c2c88760998f 0x336627a885699af)) (q (w 0xe1a59bc5c3166d 0x2b4c0844cdb8666 0xf3457f4cdd88e2 0x183a66fc6090c16) (w 0x17a422983a715fe 0x2c45d54ce199be 0xb445074bab8576 0x33962a485a099c7)))) (q (q (q (w 0x1552673c06b02a5 0x2a122aac5a10b22 0x7ec2d04ce98c6a 0x33b61eb84ac99d7) (w 0x147a677c14d0971 0x1ca428f46938d26 0x2e7400383c48e53 0x2fbc6214cf1886a)) (q (w 0x33d6109856299e7 0x33de31686311221 0x2cc267cc32305d9 0x1dfa67dc6350602) (w 0x183a49ec4f5127a 0x11fc3e44cfd8646 0x121c3dc4cff88fa 0x9bc18f83869a03))) (q (q (w 0x341606482b69a07 0x2322683c2c90b6a 0x241267fccff1a02 0xb241764d0187ae) (w 0x342e3f9897c9a13 0x343623783c915b1 0xbcc17680c1056d 0x3c009874c9a1f)) (q (w 0xccc19688e316a2 0x11bc1e4860e96a3 0xd41e580449a23 0x127a689c475024a) (w 0x127a68ac27d04ee 0x49a68bc27504f6 0x21c3214d1981ae 0xcbc68c4d1b8db6))))) (q (q (q (q (w 0x1fc1b94d1997ea 0x140e1cc85029a3b 0x30aa3b5c3990ed5 0x11a45964c2b872e) (w 0x322622b8c88965b 0x2bfa2c6c5130b19 0xc846284aff8a22 0x30fe0c58c3e98a3)) (q (w 0xe025bfc39516fd 0x4c3c94d1f8c5e 0x116e246845a8f27 0x30c2246c3a9177d) (w 0x6646424bbf8c56 0x32161cb8cf29863 0x3442679c63506fd 0x2c4aa4d11891e))) (q (q (w 0x2a464cc8a9092ab 0x2de2583c9a7160d 0xebc4094b79871e 0x1d76286875c9027) (w 0x32ba3d6c3970f59 0x278c66f4caf832a 0x34660dc8d1899bf 0x2602541c62b1505)) (q (w 0x18bc61949818c62 0x31e60c98c789867 0x2f7240bc509102d 0x28ac62c4bdd9332) (w 0x2060408d1c98b3 0x26604c80050135 0x116a04dc1bb0f25 0x34637445b89be)))) (q (q (q (w 0x31be3178a288f27 0x16ea65bc86f196d 0x2dca68ecb250bd6 0x7645f34b738056) (w 0x1400381529a43 0x8c6118825e9a47 0x1482692c4c10971 0x1c6c2784d2789ea)) (q (w 0xed42914d2989a2 0x34b616282ee9a57 0x782697c40718c9 0x23f2698c2b7000e) (w 0xf1423a4d33876a 0x34de01582f29a6b 0xbcc69cc1db19bd 0x34f629a85ba9a77))) (q (q (w 0xbba69fc1f31a1d 0x1c826a0c6090592 0x23bc004800f0026 0x231c2e288ca9a87) (w 0x351e1eb85649a8b 0xbba6a4c3d1008d 0xaac65d4d4b8206 0x1cfe39f85649a9b)) (q (w 0x353e68e81d70ec1 0x16a26a8c2ab17be 0x14ec2d04d538822 0x13fc0f98bde9aab) (w 0x3c00981a09aaf 0x26a287c50f0012 0x4c0cd4d598542 0x17a26adc1bb001e))))))) (q (q (q (q (q (q (w 0x17144834d5d889a 0x171442f4d5f9216 0x358e06385c09ac3 0x2b4a6b2c4270b71) (w 0x4ac3214d67884e 0x38c3214d69825a 0x35b60a684ba9ad7 0x2c626b7c6f908cd)) (q (w 0xd7c6ac4d7187ce 0x15ca6bac3511ae7 0x1c40b042cd859a 0x35de05f835080e3) (w 0xaac5ef803105dd 0x7546ac82ee9af3 0xf1c51b4d7b8062 0x35f623884771396))) (q (q (w 0x17a269bc02d1a6d 0x12fa6bfc2ab0542 0x4141774d8187aa 0x34962038d249b07) (w 0xbbc17981d71ab1 0x361e2348a7c9b0b 0x186a5dec62b1779 0x1dbc59bc4ab166e)) (q (w 0x36264a4864f0e0e 0x152c6c5cb4f19f9 0x363e23e8a849b1b 0x36463048b4b0c1d) (w 0x18226c9c3330a8e 0xa5416f4d958666 0x3654196850e85bf 0xc9c2874d958c12)))) (q (q (q (w 0x1ba42024d97863a 0x1b45194d999292 0xce4305406980d2 0x3c00987aa9b37) (w 0x36763df80090f7e 0x4c00780090e99 0x240ce4d9f91c6 0x143c68e4da18026)) (q (w 0x1f7a6d1c323063e 0x5fc4ab8da5825e 0x33d43a985aa9b4f 0x36a614a875389ea) (w 0x1d462d5875104a5 0x96429284030ac9 0x1aec4cb893b142e 0x13d40e382130682))) (q (q (w 0x163c59a86ef1b3e 0x32dc14a85930b22 0x26c4e68cb106b2 0x4c00780090a1e) (w 0xd9c1b585ed18fa 0x1aec176849e8d77 0x26c00980090336 0x6ec2f68c7d001e)) (q (w 0x1f9a35dc36706d6 0xd041a18213025e 0x36ae6d38669131a 0x152c30486210b41) (w 0x182235dc6bb04fa 0x4fc6d24dad8bb2 0x33d451082dc9b4b 0xf5c53f4a21838e))))) (q (q (q (q (w 0x2cd62c98b349b5f 0x1aec199832d0b0e 0xa5427a8a209b63 0x28841ac8cb69443) (w 0x1c3c6d885910dde 0x4c0048d9f139a 0x127c287800f0136 0x144c2ba857d0b0e)) (q (w 0xccc191832d05ee 0x10f45ac4a218d76 0x16bc2d581ef0a82 0x13d410982530a42) (w 0x27dc355893b132e 0x71c14a82dd0d4e 0x1a9c2c78b508d4f 0x32c41ac8cb70d57))) (q (q (w 0x1b6436086ef139a 0x127c17b85ed033e 0xccc0dd850f0646 0x32c25a8c6bb065a) (w 0x1aae4b789cd0d56 0x127c17b85ed067a 0xcb4199850f0646 0xd644374b598d76)) (q (w 0x141444e88df16b2 0xccc1968b510012 0x1aac65b4b518d76 0x141444e88df06b2) (w 0xbdc2f68b51001e 0xccc2878323093e 0x23aa355c6bb065a 0x189c35384e51aca)))) (q (q (q (w 0x17b41b6858f1b3e 0x143c191849f05ee 0x237c44e8505075a 0x144430383af0936) (w 0xd6465b83350752 0x288435580130a2a 0x164435d832d0666 0x1aec199832d166a)) (q (w 0x3d407287b88a0b 0x14161b585048d57 0x1aee423821310b1 0x227631884871509) (w 0x22743e34a218f62 0x1c74263880c966b 0x3c009800916a3 0x36c609887d496b3))) (q (q (w 0x36ce3d880e710d1 0x1aac3d780e7109d 0x5e00780168d57 0x3c00980090ddd) (w 0x4c65846ef91be 0x36d60e389c89963 0x23ea640cc810c51 0x12e26dbc85f038e)) (q (w 0x36e62138a791afa 0x36ee1e483cd1225 0x29a448985291a19 0x28cc6dd83b116fe) (w 0x109c25c8a791456 0x36fe04984049b7b 0x3d41704dc1876a 0x3716097872a9b87)))))) (q (q (q (q (q (w 0x258429085c314a5 0x24a432387670bf2 0x371e180837e94a7 0x2bc6e4c29305c5) (w 0x7a416081a69b97 0x151c4164dcd8a1a 0x29942f289d89b9f 0x272604989c89ba3)) (q (w 0x37c6e9c0930301 0x375e04386409bab 0xa742e986a30ebd 0x144430345d3857a) (w 0x71c47a4dd98a2a 0x376e12b895b10b2 0x24226eec1fb0509 0x7f41424ddf8c66))) (q (q (w 0x2cc26f0c0a50142 0xe8c5834de38606 0x2fc26f2c399072e 0x2fc62b981eb0b2e) (w 0x8ba6f3c2ab0b79 0x12b26f4c76b0ade 0x1b34679498b9316 0x37b626686d69bd7)) (q (w 0x1b6a6f7c31319e5 0x3fc1794df1899a 0x37d653583b09be7 0x28526fbc14512f9) (w 0x2bac2e04df9885a 0x285c2b14aeb855a 0x37f63218df09bf7 0x193c3b78bcb1509)))) (q (q (q (w 0xdfc3228df11797 0x2f2c4f64dff977e 0x1b0c6ff49ed8c9e 0x6140534bcb8c9e) (w 0x380621c841a9bff 0x18da565cacb0689 0x150c3044e038276 0x381e31789ee9c0b)) (q (w 0x277a2bcc6750af1 0x4bc3ee4e0981be 0x38362c988c49c17 0x2aa2707c8170a41) (w 0x2c72708cb1d05ae 0x10c2709c8bb027e 0x12b270ac5c1164a 0x2cda2aec61d0aba))) (q (q (w 0x202259bc9b9139e 0xcc44044e1786d2 0xd941c383691c33 0xb441bb4e1b830e) (w 0x387e0de825e9c3b 0x60a70bc3651c2d 0x182a4c7c345131e 0x18da710c5dd065a)) (q (w 0xbe434c4e2381e2 0x2b400d86d09c4b 0x5f430d804b088e 0x1dbc0af815d02fe) (w 0x1af435a86630c96 0x18b409784d10686 0x2b63198de28097 0x2a7a223c6350eed))))) (q (q (q (q (w 0x199c3954de38e02 0x18d44f74e278d86 0x30a2715c8811c53 0x10f42eb4e2d898e) (w 0x27dc0948bd28baf 0x2f4e709877b163a 0x1b425e8c5c317a1 0x2c72709c0530872)) (q (w 0xdac4044e2f852a 0x38ce28288c49c63 0x23471ac0f10301 0x192c09b813b0c6e) (w 0x1ddc6238e11186a 0x16444624e1193de 0x27ba71cc8c11c6f 0x2254708ce1105f2))) (q (q (w 0x20cc4278807117a 0x38ee46588810c5e 0x21a231cc5750c71 0x2faa71dce0d1c76) (w 0x14825f5c6290d9a 0x372c58e4e3d8a82 0x372e31486af0526 0x18fc39184fb0385)) (q (w 0x16aa71fc6370c82 0x1c940d384f70b9a 0x6fc05786430c82 0xa5464182df038a) (w 0x390e09f83429c83 0x3472722c30713e1 0x39262dd8e4785a2 0xa240e388c109fa)))) (q (q (q (w 0x38fa725c34104b2 0xa2c19f818301e2 0x3c417e8e448517 0x372c14582e305ba) (w 0x1abc4a4864b038e 0x8443be87670c52 0x1654460428b8416 0x22540498e4b0516)) (q (w 0x20cc4278807117a 0x18a432686951192 0x155c2d188cb0c5a 0x386e1308e1a8517) (w 0xa2e4348e0d0515 0x1e54170818915ad 0x94c12c826102f2 0x33d256bc8c1038e))) (q (q (w 0x1c9431f84f90476 0x7140df8c2f0c6e 0x145c049895b04b2 0x4bc09d87dd15ae) (w 0x22f444a8345026e 0x84c64885a3100e 0x20cc427828b1186 0x1abc34a8e3b1c1a)) (q (w 0x1dec50f86290c9a 0xa2e43488cb0c5a 0x13e612c817905c5 0xa545de84c117a5) (w 0x232414588c71a8a 0x232c3168869109e 0x9640e38e388517 0x1a5470688330126)))))))) (q (q (q (q (q (q (q (w 0x232c427862d0c52 0x2f4e09b8e0295af 0x38f2648c33f02fd 0x1904398872309f6) (w 0xb7407881ed0c6e 0x225412b8c9105c6 0x84410985ed100e 0x1abc34a89490c96)) (q (w 0x372c3be87670c52 0x2304049862d038e 0x230c2d1884f0b2a 0x21a456b88cb0426) (w 0x18fa391ce0d1066 0x386c12b4ad797a6 0x287409787dd0d2a 0x2e82648c6290c9a))) (q (q (w 0x30bc32087251b9a 0x32440e381c51c82 0x4dc049896d0f72 0x1abc4a4864b143a) (w 0x1df44f486290c9a 0x28a4109820b0422 0x22f4403862d052a 0xa2c39188c7112a)) (q (w 0x232c7068833109e 0x388a0e2ce3b10d2 0x131430d428b81d6 0x28a61098a288e47) (w 0x22f444a86351c21 0x2e864278881100e 0x21a2648c58f1189 0x2e8670688331742)))) (q (q (q (w 0x175e2d585d70b5d 0x382a27ec4fd0ad1 0x230a6e5c34506da 0x84c6e54e039922) (w 0x372e3bd898d1c06 0x372a705c3671c61 0x383441988690c62 0x372e4648ba1038a)) (q (w 0x2e82708c5471b29 0x7166e581c51c66 0x94a5d0c08d1bad 0x3241584dcb8416) (w 0x20ae41585aa9baf 0x60a70dc09304b1 0x28a446141839296 0x165428185389c47))) (q (q (w 0x25364a682549c63 0x2cde262813f166d 0x18d459082631795 0xc4440388bd112a) (w 0x38ce4648e0d1066 0x38a271ccded1875 0x2cda719c8cb1c66 0x2c0a59bc13f133a)) (q (w 0x1bf42444e3b87ae 0x99412944898cf2 0x4ec09b895f18f2 0x1ad41a083450576) (w 0x174a37ec213125e 0x12ac30d843d0172 0x26344e789b90686 0x131409f89570cd2))))) (q (q (q (q (w 0x6044a882589c7f 0x1b0c1448667125e 0x254631a837f12e6 0x18e630486390b41) (w 0x126c69b80371bfd 0x341c1f1860b12fa 0x2f8c1568a790976 0x152c2a48add0762)) (q (w 0x71444b88bf0c72 0x4a40978a6b0fba 0x1bf43b78a8110d2 0x335c460895105ee) (w 0x98413187950b22 0x163c46182130d1a 0x38fc45d88bd112a 0x168c70688330126))) (q (q (w 0x18d44658e330bda 0x231443481c505a6 0x1bf610983408c73 0x20224a8c2a515b9) (w 0x2d926ffc27f04f2 0x2d961a28341016a 0x2c0631a8b0117d5 0x13d471e8ded0e69)) (q (w 0x38fe17b89ee97d7 0x37c4914e418c6a 0x193c3b78b009c8b 0x15c63c4b018c6a) (w 0x1d9c1a2856517d6 0x19341328263143e 0x1dec3be8299051e 0x84c51486291642)))) (q (q (q (w 0x230446184f51602 0x225446285910b1e 0x231c2f68635117a 0x232c4348e0d1066) (w 0x18e644086391c66 0x2fae66f82c919c1 0x16ba719cb550685 0x3ec4be4e4b89ea)) (q (w 0x36b41e6878a9c9b 0xf34305478b8cfa 0x393e52085e50aa6 0xbc2728c03d0245) (w 0xa942f04e53837a 0x39565b2837e8bc3 0x15ea5c8cb910af5 0x125c307474b8e96))) (q (q (w 0x159272bc3290a8a 0x13d472cc77b143e 0x397670688329cb7 0x13d4322874b19e9) (w 0x263450f8e55051e 0x1dec13282630d86 0x230451487770c9e 0x7141698807117a)) (q (w 0x38dc43482130c6a 0x324446186131cba 0x324639b8e3c8e97 0x1d2c31c4e378c8a) (w 0xb2c17646399102 0x4fc552474b858a 0x397604989569cab 0x343a72fcba11875)))))) (q (q (q (q (q (w 0x8f43294e6183a6 0x187407080e3009a 0x26e43a7815f068a 0x1c5c33886650c9a) (w 0x224a026c12f0e3e 0xc0c3e9415f993e 0xa7e544829e847b 0x194e48884c511b1)) (q (w 0x35d2332c6cd0701 0x196c0a147178292 0x24c5af465b8c7a 0x327e10484589513) (w 0x2d32731c1291549 0x152c42d4b4d85ee 0x192c6234e65893e 0x65c05a829e988f))) (q (q (w 0x2bbe23c8aee853f 0x1e7a733cc990399 0x153c3074e698a96 0x11ec3684e6b8762) (w 0x39be4e78b709cdb 0x1e92738c0f50f19 0xf440224e738c5a 0x39d61aa8d5887a3)) (q (w 0x35fa53ac13114e9 0xf3424d4e7788ae 0x39e6305860908a2 0xec273dc4c51035) (w 0x2b3c3d74e7d80fe 0x28c43d94acf93fe 0x202c32d4a3193fe 0x3a060738dd29cff)))) (q (q (q (w 0x3682741c9490c96 0x182a6d0c1bb001e 0x1022742c5e5065e 0x117c2554e878bb2) (w 0x3c0aa4e898e0e 0x2d7c42d4e8b8026 0x3a3e06f89be9d1b 0x105c21c808d1a35)) (q (w 0x273c33884ab18a6 0x131c3bd8629150a 0x9fc04d4d1b8262 0x346c4864e9184f2) (w 0x22cc47688210fda 0x229c40a8d1a9d27 0x3a5648087e711c2 0x2aa2555c47d1555))) (q (q (w 0x3a2654289491d12 0x118a53ac4c714e9 0x2a1455486f9094e 0x269c4754e979292) (w 0x4400a87129d33 0x23ac6584e9b8016 0x3a7623c8a6c9963 0x3c74fc19b05d9)) (q (w 0x37c64c4ea18012 0x2a861eb8aa09d47 0x3a963d284c50f2d 0x3a9e3f4813111a9) (w 0x11ca754c6370e89 0xc0c4f74eab878a 0x5fc2638de29d5b 0x3a9c46a88ff0126))))) (q (q (q (q (w 0x131c5274de38fd2 0x239468d8906949f 0x1fa445588d51032 0x368474583509d5f) (w 0x3ace26786da9d63 0xe3c44c880f114d 0x3ade31a88809d6b 0x3a2275ccea305e5)) (q (w 0x11ec36d4ebb827e 0xa244a7874e9d7b 0x38ce719874e929f 0x343a75fc2891639) (w 0x84c5654ec183ae 0x192c12789569d87 0x4fc4a48b211596 0x143428485f69d8b))) (q (q (w 0x3acc60d837e9d8f 0x306e3278a850d86 0xbca623cc471cb9 0x95c1c181bd05ee) (w 0x3b2e31a83809d93 0x2142766c5430c1d 0x1b42767c8bb01ea 0x2e040074ed18272)) (q (w 0x22ec68d87dc9da7 0x231c44a88bd100e 0x3b5e6ac8adc9dab 0x3a6fbc1491bed) (w 0x26c7584ed986ba 0xd6c1af88089d63 0x3b765af878c9db7 0x5e0048013002d)))) (q (q (q (w 0xe541d084eb0979 0x218276fc3970746 0x4fc4234ee19626 0x3b9606b811c9dc7) (w 0x3a7a750c09b1d41 0x7dc1794e9f833e 0x3ba61278aca9dcf 0x25d2501ca031205)) (q (w 0x3bb619b8eeb8a96 0x300a580c4c51601 0x18d47564c03864a 0x3bbe32c80f89d5b) (w 0x3bc631a84c513d9 0x3bce0ca819304b1 0x352a77ac28b1869 0x48277bc31b054a))) (q (q (w 0xe345934ef981ae 0x1aa41714efb8716 0x3b163178ec48d53 0x255a77ecd7f0c15) (w 0x192c72e4eff8c96 0x3c0e3388e5c9e03 0x1f9a782c03b0239 0xfe40504f0787ae)) (q (w 0x3c2e0de8c809e13 0x2b0e2568ac30955 0x3c3619785dd0c15 0x1492695c1c71a55) (w 0x28bc3074f0f876a 0x3c460288640945f 0x242211ec23d0fd9 0x1d1c2bd4f138606))))))) (q (q (q (q (q (q (w 0x2400987129e2b 0x22ac49c4f17801e 0x234a78cc81911ca 0x5da78dc905098a) (w 0x25ba1bac375048a 0x3c762dc85bb0192 0x4645fa8077013d 0x3c862a58dac9e3f)) (q (w 0x386a773cee70249 0x1a540e38f238426 0x204c7354f258c52 0x3c9e2ee86089cd7) (w 0x724794c40b0da1 0x2fb449e846107b6 0x1b9c1da847d1b82 0x3cae3be86f50efe))) (q (q (w 0x218c56fc21315bd 0x1822796c2890556 0x2a742314f2f8b66 0x3cce26186da9e63) (w 0x3cc40768a850c86 0x1bd423e808d010e 0x84c57d4f318efa 0x3cd626387d695f7)) (q (w 0x2a7a79bc0df1ccd 0x391c5534f39898e 0x84c39f8b029e77 0x4f41ee84ae8e7f) (w 0x3cf613d879e87bb 0x3cf279fc18b0f3d 0x71c6934f3d84fa 0x3d0e04989ae9e83)))) (q (q (q (w 0x3ce27a2c12f02fd 0x240a79cc77b139e 0x3d1e48288ff0a0a 0x293a7a4c47d1265) (w 0x24c7a24a4f8126 0x369a7a5c8730fce 0x143a7a6c86b0126 0x151c7a7c36b06ce)) (q (w 0x2a060978a809ea3 0x23627a9c2d10b75 0x21e448187ed189e 0x3d566298f4c989f) (w 0x23fa7abc62d1215 0x21ea7acc8750426 0x11e42394f5b92ae 0x2a060498a8088e7))) (q (q (w 0x30861098c210c51 0x3a860dd80131d41 0x279e08189e71a95 0x279a5dac18b1769) (w 0x84c35b4f5d88f2 0x3d7e08188c48d6f 0x369c7aacf550fa9 0xe541f381a89ec3)) (q (w 0x3d961d389e69ec7 0x1ec27b3c0df0e9d 0x3a5a7b4c7bb1cba 0x203274bc47f01ce) (w 0x3dae009800f0012 0x23da78bc8e71e2d 0x251c2784f6d876a 0x1e7a7b7c6670e2a))))) (q (q (q (q (w 0x397446a4f718312 0x4fc43c4f7390ea 0x233c7b54f7591b2 0x3dde24388789ed7) (w 0x3de66668f691cba 0x13c43d184870f09 0x21a453083429ef7 0x5e3cc801694c3)) (q (w 0x3df63e584871221 0x2a127aac0931ea9 0x3ddc3d84f7f998e 0x3e0626887ec9eef) (w 0x3e0e48584d10fd1 0x5f2781cf030e3d 0x3c5a7c2c7090ce2 0x3e2613a8f878502))) (q (q (w 0x23127c0cf811221 0x3b7a7c5c7c508fe 0x62466d4edf82b2 0x6241c34f8d84f6) (w 0x362a7c8c27b1f1f 0x6c40f981ff17be 0x2fac1794f93863e 0x3e5e49084f09f2b)) (q (w 0x32c27ccc31f1305 0x351430d4f9b9506 0x33b27cec8cb1192 0x26a7cfc17f0e02) (w 0x164466b8add15da 0xbbc0ee810a9f43 0x26a7d1cadd05da 0x1bd45a14fa598fa)))) (q (q (q (w 0x2d125a1c77d1552 0xda46cf4b458982 0x2d165a28a849f4f 0x3daa7d4c18914b5) (w 0x27327d5c36906ca 0xd9c7a78fad8136 0x10227d7c5d91982 0x153c24d44099882)) (q (w 0x3ec66d6867d1882 0x3e8c29a8aed0025 0xaac5ef84ff06aa 0x208a576c32313c6) (w 0x2fc6038a7d0ade 0x75c085800d103e 0xaac5ef8d7905de 0x126c7a78c409047))) (q (q (w 0x3e8e6d6867d079a 0x1f725a2c47f1689 0x22f4434804b06d2 0x20244658807112a) (w 0xec42ff8c109f67 0x14546888ba515b2 0x1dcc1d58a90974b 0x3b7c0c68ba50bd6)) (q (w 0x145404d8a5b06d2 0xa947d98d65084e 0x16443b08add0512 0x34447cb4c118b1e) (w 0x199c0518715008e 0x18c63280df02fa 0x54c691827500ea 0x4a42608165031a)))))) (q (q (q (q (q (w 0x2c220b2c4bf096a 0xe541f381ab020e 0x269c04d8a5b02ca 0xa9415688c5084e) (w 0x31920b2c59515ba 0x2c261798477006a 0x13040be87651f2d 0x17023b2c4b50252)) (q (w 0x3ed667c8edf8a6a 0x244a797c5271e5d 0x11da7dbccfd0a5a 0x14e27dcc2f30a6e) (w 0x17fc1748fbb88d6 0x3ed47978d651f6e 0x3b7c1764fb7884e 0x1d963b284be9dbf))) (q (q (w 0x1e7c0c4845109d5 0xef42998df49f7b 0x1ac5488fbd1226 0x317452d876507c6) (w 0x379476f82a50136 0x269c7dc80df1f6e 0x166c4628427150e 0x31045834df58496)) (q (w 0xe9c2298ad89f7b 0x258c22b84b49f7f 0x3f0665d85bd0ada 0x2f8c620856d0969) (w 0x319469183bf0942 0xb946dc847708e2 0x269c6f285951f82 0x31042504fc1884e)))) (q (q (q (w 0x11dc23883bd0a66 0x3efc4b14fc385ca 0xeac22b8a909f7f 0x5946fa496392c6) (w 0x92c0878e831822 0x3046711886882cb 0x30442138fbf1ac9 0x163c3b08d1d0512)) (q (w 0xc8c6f283190b22 0x388e1918fc09beb 0xef40358b170941 0x36e423b84710fe6) (w 0x1d8415682e5150e 0x388c4b185b90b7a 0x37d44628427134e 0x3a0c08781650646))) (q (q (w 0x12e4213879482cb 0xddc5db816302de 0x6bc0d8827d070e 0x5944628b17863e) (w 0x2bbc4894df59d06 0x34440be83c50cce 0x12d43b281290982 0x41c0828f631466)) (q (w 0x109c2ca8b0901be 0x374a7e0c31f15df 0x3e5c7e2c71f0ce2 0x317403584b90982) (w 0x37c7db87651bca 0x166c5438fb91dbe 0x3f04213831f0496 0x43c0b28b171bea))))) (q (q (q (q (w 0x33b470141659d06 0x131472e8669139e 0x22ec4658869027e 0x18242478552962f) (w 0x3d326fac323163e 0x1c7c3388f551246 0x62466384f11c07 0x37c67e84790f3e)) (q (w 0x341c6888b090aa6 0xa9404d8a5b1bea 0x92c19189e315ba 0x15ca6fac5950b1e) (w 0x67c78b8225048e 0x28a112c24b15ba 0x6327e3c275048a 0x296c7e38fc986d2))) (q (q (w 0x11d425083a90136 0x34dc1798035004e 0x131453f4fcb820e 0x29fe7b58827196e) (w 0x380e6638e031f2d 0xf5406f8a7f06d2 0x3f2c0f0822505e6 0x92c56e82a50b6e)) (q (w 0x37d46f285950b1e 0x3d32112c4210856 0x19c437f8f610baa 0x380c7cb871f0e2a) (w 0xda478b45d5998e 0x89418c85d51f9b 0x37d42c7810f080e 0x8960b28e83162e)))) (q (q (q (w 0x37c52d8f711c05 0x2c242eac2a50136 0x3d32701c24b15ba 0x1c7c3388f551e06) (w 0x28c03e8cc71f2e 0x11dc54d879f04ea 0x16f428782e518c6 0x380c18c8fbf0b72)) (q (w 0x37d46f28225134e 0x2c5c087858f0b2a 0xfba112ce8302ca 0xbcc1fd81e1000a) (w 0x91c2348c8509ce 0x341c58f8369048a 0x278c2c88fa115ba 0x33f21f7c42b0646))) (q (q (w 0xbbc67c8b2d0a5e 0x14bc1794c638646 0x341c58f860908d2 0xc8c1f7859b18c6) (w 0x22e4026871c87df 0x441c4880110ce 0x63423c84f1174a 0xf141b4846f198e)) (q (w 0x16e452d82ad020e 0x335c7d08add1612 0x34444f1810f0b22 0x14b4237404d8646) (w 0x17fc7dd438999fa 0xba479785b90712 0x1342cd8fb91dbe 0x29fa026c32307de)))))))))) (q (q (q (q (q (w 0xe267b58d9f07ae 0x21ec3ea8e6f10d5 0x24c7b08dab0cd2 0xbcc06f838906d2) (w 0xa241528fcb03c2 0x1084203824b15ba 0x209c262880e8713 0x3dea1f7cf6b1b3e)) (q (w 0x2abc627452d9d4a 0x19a4333898d0e2a 0x4fc5514801998e 0x20047bc8f551e9a) (w 0x3922400c10f198e 0x2a8a53fc2ed0a6a 0x2abe262813f090e 0x3dac4138cb71f4a))) (q (q (w 0x200453f82a506d2 0x3a0c58b804d080e 0x29fe0b282250496 0x209c65b8aaf1a85) (w 0x3d6c46d4aaf9ed6 0xc641b48aae974b 0x134203880114fe 0x8941258e83162e)) (q (w 0xda41f74a7f82ca 0x200453f83890632 0x894026810f080e 0x92c0b28e83162e) (w 0x3ee42ea8ede8713 0x2c5c112804d021e 0x269c12581651d06 0x11ba1f7c5910712)))) (q (q (q (w 0x16f429985eb08a6 0xfbc18c8fc31976 0x2c5c112804d021e 0xe2412581651d06) (w 0xe9c6208ad887df 0xe241f78761160e 0x92c112804d1bca 0x1367418165162e)) (q (w 0x89604989310a59 0x242c46a8b3710e9 0x24c0c08669131a 0x75c17980df0b22) (w 0x3e441124389863e 0x335c2e043ef9402 0x24dc234879f0bab 0x200618f81af15ce))) (q (q (w 0x24c66838b2d163d 0x9f453fc54b040d 0x24c468880430f3e 0xc7c083880105d2) (w 0x200668386088087 0xbbc1798b0903f2 0xc7c5008f8d0086 0x3e3c50040438712)) (q (w 0x37c1f7438984f6 0x16821f7c043063e 0x1e7c2c783e907e6 0x1a5412c820900de) (w 0x24c04c852d0e3e 0xe1c1c4816d02c6 0x7cc3f9824b1402 0xab40de81f903aa))))) (q (q (q (q (w 0xc7c1f782ef05e6 0x43c58b804d0086 0x236a021c1651d06 0x332a026c87b027e) (w 0x12820b2cf770e9e 0x353c573416d8756 0x1cc05243ef8362 0x1fce18c8da28a5b)) (q (w 0x15bc3388b6314b1 0x11a42788a7d0e3e 0x2d8a498c0df08f2 0x66c38f8aad0ce2) (w 0x24c467e8de51f2e 0x7e40828357198e 0x165427f88231f82 0x37c6bc8bdf0b1e))) (q (q (w 0xaac1aa87f305de 0x3edc6318fb48fe7 0xaac1918aed15ba 0x34741aa850e9263) (w 0x24c615583531262 0xc8c6a685350ec1 0x24c415582ef14aa 0x41c0d049318fe6)) (q (w 0x109c5964aaf820a 0x1d8467e8a7d1046 0x75c0fc8d5105de 0xd4c498831f15ce) (w 0x92c02182ab0fe6 0xf8c53b4043821e 0x1e0c486493194f2 0x3df42438ccd1996)))) (q (q (w 0x26e438a84f11eee 0x19a4333898d139e 0x2edc0498cc70302 0x350a112c10f044a) (w 0x2ec23c1c8271f36 0x35046c54a7786d2 0xb1415b4ae78646 0x92c4148aed800e)) (q (w 0x2c5c2978bea962f 0x278c17782f315ce 0x3ee40f04ae78646 0xadc7d980070192) (w 0xbbc1798289058a 0x3a0c0218ea30496 0x162f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,98967590600848),(18,60452784991338113027678348),(31,7822338328240803946633),(33,76171292622636802835341337),(37,37782621509041917975085085),(38,1135026965348057115),(47,6494024117452704669832),(52,1094495120404078731),(56,85843621061817536644022282),(64,7564029863616033464461),(76,11678122127),(77,1026919683100868776),(86,66524816007216),(102,10478165015062468829203),(110,977380085656101010),(153,13651113095330943262770),(171,119859250954395),(172,107214867234971),(175,1135026965750415424),(178,86447346525261848728248342),(182,1117012018358452376),(193,70370489188366),(200,80273610948643),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,107214464712872),(225,13208413748962376736809),(226,117660227911766),(230,1425454),(231,10847144907794660253702),(232,10847144912192706764806),(239,616564265785070719723181252782),(240,1035923583082487942),(241,55919534564749182701256838),(242,1035927981531652230),(245,9335110971468977643707),(268,10994520702001000833034),(269,2150183021712667094620374800023562),(270,10994736881380184383498),(274,2810231495336879559797636040116334561845256214),(276,1058448728716075162),(278,837765199746654346),(279,1053937981860438154),(280,70729023428980979499384970),(286,9150404801458388541468),(301,1026926830194925743),(321,7084382987553988771984),(323,72542670448848202592682128),(325,14351864157160289263626),(333,11289668611578937106450),(334,11289920813158069854226),(335,282270278373146871828672757766),(344,837769598330101906),(345,1089973376620331187),(346,1089971177462849682),(347,1089973376486105234),(351,47189622319132746918350891294394654746),(358,1090000867967975594),(359,14832279698),(367,11437499272096421175318),(371,576524531696156754),(395,614054529363309102598229131288),(442,5111711971772808855189187672096916),(446,1441220604597829680),(450,4722776358269995270214),(452,9298028310144627318929),(462,220458792943682),(477,1765467134794194950),(481,119311374540934),(482,126457260597382),(488,1049431081818857606),(494,1558304301049856011),(495,1486246157188947978),(500,128657491853515),(501,119860459298954),(502,128656552321162),(503,623996742166819333808791634089),(516,9003105606939157668054),(524,12470404365078758055954),(525,12470512451469814947858),(526,12470512453668838203410),(535,1089990970954121427),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(545,4722929481205940682781),(547,532528),(554,9150639008432972570679),(556,211692274780913678),(557,9335146994218279608473),(569,968389381894357081),(576,113643749955257344492765209),(580,36271464338121268625162264),(582,9298280542513911234761),(590,136354006220952),(591,819754099772031030),(627,138553297944732),(628,1094495120471548054),(635,194620672491619),(636,767614100285683728870908674075),(637,194621209395299),(638,9335174031210683621558),(639,73450729886136926427529384),(640,16242229475),(641,16242262243),(642,139104932995265),(647,124806650757288),(662,6493974576207536177291),(671,197919140266024),(672,197920146923560),(680,1117024664621465800),(681,1080992019110232232),(682,9150670557825929183400),(686,7708172342585058639872490431930394),(692,9335174031210683580598),(696,8670992143371883397274),(700,32947139744630824428175394),(701,200119438647340),(709,9335151511563212128460),(710,1135037413930541228),(723,114852675792885822756905011),(741,4722888963655520280658),(745,36272091640008663909163026),(746,133606837731506),(747,921139219441970303187357696050),(749,1121529913046376658),(752,1139544311555612853),(755,9335169527061367455956),(756,1135041812513849524),(757,1135043461982617780),(774,1121523865061097589),(778,2268364313928764102659209483786189091001734963285124137044),(788,3539072),(795,14351864145614343323654),(796,117660630597718),(797,14499438098204019736582),(798,14647012050793696149510),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,3449143),(804,396364600662237198),(805,3514655),(806,3547451),(807,3383424),(809,1135043460169924701),(811,3186967),(813,1825580289944514897476308764278790),(814,3350811),(816,3416349),(817,3514653),(818,238052857880624),(819,3383583),(823,8590147598),(824,3547423),(825,14499591230488700059682),(826,14647165183078376472610),(827,14794739135668052885538),(828,216060746432578),(829,13097638680886774136866),(830,1139547611231617208),(831,3186983),(833,819738705199775883),(834,3350823),(835,3186987),(836,972895730502123655),(838,4722659243236857823246),(841,1508763056686776390),(842,3547439),(844,30225064172451068622733346),(846,3186995),(849,3350835),(850,3383607),(851,19940752678828459972228400124432670767),(852,16624574905800796888285198),(853,117659959230487),(855,3547447),(856,783706608773414958),(857,3350841),(858,3383611),(859,3947868971642804027406),(861,8633913996085943459883),(863,14020102025499160502364),(864,80273610948675),(866,53199119357155448965939336),(868,4722659243236857790478),(870,3547457),(871,218259769688130),(872,30226244840626380884492294),(873,3318099),(874,3318109),(875,222657816199234),(876,80273610948709),(877,224307083640898),(878,110025605586145804856934443),(881,3383631),(882,8929260079443331440723),(883,3481935),(884,3514703),(885,3187027),(887,1035926881885814886),(889,70372435369998),(890,3449175),(891,34760602292582301121052759),(892,3514711),(894,1414189110826254383),(895,3383643),(896,2842911),(897,3039579),(898,7342218522535402225678),(899,3514715),(902,37480390175752495332605980),(903,1089951383434608754),(905,131951194357894),(907,68915671624569631903293579),(908,4722911482202406191160),(909,3514721),(910,702641815480746012),(912,1116972981198831736),(913,1711438235534524507),(915,3383655),(916,35063091988392191936053318),(917,157233853972505),(918,2941056),(924,3383659),(925,2973999),(927,32342381650910975959195695),(933,12282405030),(934,1053922586415644778),(935,157234122432534),(936,287236849347309189185243791398),(937,287236849716500806075570077743),(942,4427745561524495204404),(944,15705358563),(946,614090803115345265367855398934),(947,3449191),(949,1859759),(950,136355885244595),(952,209465555779672),(953,16645005533),(955,8590467120),(956,1414189110826229786),(957,3408000),(958,3440768),(959,3473536),(960,4722884453457749278807),(961,623996742129682639735615062072),(964,837771247530205330),(965,76473745663680668939780273),(969,8929066404873044705419),(981,684627416971264024),(982,626472924476876542457144828104),(987,106115020226720),(999,1558304301049856026),(1000,8966104026352293486731),(1016,19194404878),(1017,5111768930010826829493971509772416),(1019,819735405792378934),(1021,837749804301860922),(1023,864771402066083904),(1024,9187523499831867146419),(1025,1558304301049856059),(1026,576519582350270493),(1028,963869287847886934),(1030,981864992377716826),(1031,576519582350270546),(1033,9335174029561080512725),(1035,299613227610234528381664591906),(1037,70377133736028),(1039,1035943925054292115),(1041,601703543523955242777621897368),(1043,1135006073687965820),(1044,9187564044322335940742),(1045,576524531696156722),(1046,1121523865061171369),(1048,921139219441970303187357958226),(1051,1540278906819895321),(1053,5132066196407620016681475903127746),(1054,626472924218563573681246240962),(1055,252231819058159630),(1058,9335174027911947329752),(1102,8120926233),(1103,8633918497494601515146),(1104,1053958323832209555),(1145,116560246309013),(1161,1094495120471548102),(1162,196819561537571),(1163,2629919),(1164,66196252509633430609363084),(1165,1117019161626460249),(1166,136354877939814),(1167,131951596871769),(1168,136355549216857),(1169,157236270161942),(1170,10552654622728702066710),(1171,2941215),(1172,3449209),(1173,3088705),(1174,8412692696941886718105),(1175,3383599),(1176,66196437179726253586579478),(1177,576527280542253112),(1178,2891904),(1179,9187573042176412975271),(1180,30226244840636278234218530),(1181,3481959),(1182,4722884455657577693222),(1183,576527279736946744),(1184,100617260548153),(1185,11142297321521979711530),(1186,828762948495417479),(1187,131956026343517),(1188,3506304),(1189,2351232),(1190,1292559484488859662),(1191,10552366373102573477917),(1192,73450729872625577655386280),(1193,108205613165563492789141574),(1194,8412683683694915035271),(1195,157236270161934),(1196,1080956830509482038),(1197,11142315338119512449038),(1198,8965991420966902775942),(1199,282280554095039643588122443794),(1200,11437526296992653131814),(1201,76171477324292764208873657),(1202,109962371203209),(1203,7933005284633293947047),(1204,1040450275608158358),(1205,20334198798),(1206,157233853964302),(1207,837771247731761298),(1208,4722659249284775821338),(1209,4611978784842518511658),(1210,1121523864993988761),(1211,1139547611231568050),(1212,21542125582),(1213,1121530463808848073),(1214,963850593868234838),(1215,55314591967526261657600136),(1216,66526628028441),(1217,1085473625417785504),(1218,105563317870616),(1219,707150362641645626),(1220,4722780864069048614986),(1221,3394610777814538207258),(1222,3416379),(1223,265735469504053262),(1224,105565599572026),(1225,119859653386330),(1226,1134987379708313724),(1227,3481903),(1228,14765744323),(1229,544999332492353592),(1230,172635338530842),(1231,1292563332980850710),(1232,1292563883072208918),(1233,16980418780),(1234,2810143),(1235,16309330130),(1236,252231819058167830),(1237,1058466873409495179),(1238,576486593645559822),(1239,4722830383871055749134),(1240,9150548936445525671993),(1241,1040432131183337622),(1242,9335079443522806939842),(1243,1117010367546597430),(1244,3416445),(1245,1121530462063755417),(1246,133606032556210),(1247,1121496924475826326),(1248,16309330098),(1249,213311967363138),(1250,50583440990256),(1251,986407080079573139),(1252,26391433494550),(1253,14430003350),(1254,1139547611231699122),(1255,3416411),(1256,136352327803005),(1257,1135044010932404326),(1258,1139547611231748312),(1259,2744607),(1260,16644571265),(1261,136351656714294),(1262,1035930179346415643),(1263,8590114830),(1264,16644964481),(1265,16711983288),(1266,842274297670213779),(1267,534855084556336815274632355976),(1268,3449203),(1269,1135037413930401964),(1270,576529479901085761),(1271,8590467128),(1272,2028404384168011861222355525255174),(1273,2170465435547780508135207559380998),(1274,113643749955256794804297784),(1275,3416435),(1276,11142315338119445266446),(1277,13651153631026661179442),(1278,11437765008663691845682),(1279,1116976274834137143),(1280,138550948733084),(1281,9150639005139001606187),(1282,576511335945879578),(1283,13208332681418425950255),(1284,1418704259755442268),(1285,14020102025498824900637),(1286,7505387898412236316570225952514146),(1287,1139544862318485724),(1288,1116999922856960055),(1289,76472970792326687528386754),(1290,990912328639144083),(1291,3481963),(1292,139104060407989),(1293,76473708765686722736128212),(1294,1414193508872806426),(1295,3416427),(1296,837753101695549498),(1297,1103514963975757970),(1298,13355960682153647882282),(1299,35063092006408789468790858),(1300,576519580135342127),(1301,14698438810),(1302,73753441131996094210474075),(1303,108208048306936699987705926),(1304,1116998270905163831),(1305,1094495120404332698),(1306,118211594215559),(1307,8412710712439907877058),(1308,1103501219409182857),(1309,864793395117564060),(1310,100615380688935),(1311,8634112159971199967296),(1312,1139547610493149365),(1313,7084382990303103352984),(1314,75264635363109006095352008),(1315,1914056233065988110),(1316,1035929630799093894),(1317,69519986937908557633470598),(1318,8486326530506415587462),(1319,58829979377693),(1320,9298280542513307254996),(1321,69955552220664109067963232467118645286),(1322,1094477526070509718),(1323,7261870236196289693586831184281622),(1324,1094477526070542490),(1325,106115221528736),(1326,132506990739505),(1327,139104060383445),(1328,94908720584037112887296050),(1329,1121530462131003561),(1330,16913006721),(1331,1139539913039519898),(1332,133605831188693),(1333,1094498968963555482),(1334,136905573990569),(1335,118211594494102),(1336,8154384215269987958920),(1337,8356662278288005361756121092866077),(1338,576510785988304918),(1339,1026926829188128907),(1340,120410617782426),(1341,157236001456153),(1342,1094498968359362743),(1343,75264524430413293931511944),(1344,32438747480093),(1345,563016481593032760),(1346,8590688344),(1347,1040449725516931207),(1348,157236001693743),(1349,68725584314442),(1350,30226503176130747173060614),(1351,157783878352922),(1352,1053963273782313164),(1353,252231819058135054),(1354,175930249584696),(1355,172627285393437),(1356,7505387856700126030729720984199195),(1357,109412682498185),(1358,30226503189645944101617670),(1359,1558304301117038621),(1360,1558314197728321562),(1361,4722780864069048614938),(1362,8590319642),(1363,1099011914909311159),(1364,8590147606),(1365,576527278864523293),(1366,8966176068551893532811),(1367,1022435325195247754),(1368,869295894494970001),(1369,14832107608),(1370,1035925232752582790),(1371,1540287703315832914),(1372,9597616150),(1373,576509136654090262),(1374,576517383058546710),(1375,70374851567638),(1376,70377133506589),(1377,856689267492560266756656152582),(1378,576529479565672540),(1379,100616656593031),(1380,842273746773524627),(1381,70372703944730),(1382,576493191252230170),(1383,1116992773347090489),(1384,576491542320398358),(1385,118761685926023),(1386,1121530462130856089),(1387,2028404386283927211470834052063238),(1388,8486475169637500256450),(1389,8486470663288422678617),(1390,8486331036855090659496),(1391,4722848418061512753199),(1392,1121529912375042229),(1393,157236001693722),(1394,37481017459632091190280244),(1395,623997044361196097885653090351),(1396,123623216985055448724119566),(1397,1094498966614499475),(1398,133053390676103),(1399,40380168732169711126036231589427609728),(1400,1396163716999209010),(1401,1121530463808970968),(1402,1121502422369616022),(1403,1139547611231781084),(1404,75264598406563314047271062),(1405,11585037213481465954351),(1406,972895731106103367),(1407,1080992019110232231),(1408,136897587011649),(1409,1558296054712582203),(1410,74961333870937287085834423),(1411,9298276039463033012434),(1412,8486470663287348846742),(1413,108816532174561988607492166),(1414,68916852301775236653883546),(1415,76473192009122789901680778),(1416,8389361752),(1417,8389353560),(1418,19194372122),(1419,5111645121197224941771299500711961),(1420,986403780672577675),(1421,14563672156),(1422,70372704010266),(1423,1121530462130938039),(1424,8389140528),(1425,1288079527045947421),(1426,133605831123122),(1427,40686628061198),(1428,123623216985055448723996682),(1429,1558314197728321565),(1430,119861331779735),(1431,133597307232307),(1432,70373106712624),(1433,12507189738243388162054),(1434,1089954680828477532),(1435,126042102344548467646095419),(1436,134156726722611),(1437,100615380738099),(1438,626472924476817990714052501698),(1439,1630362445917470791),(1440,828762948696940713),(1441,8117553751125247320086),(1442,120405113888793),(1443,1094492920239800467),(1444,118761685434439),(1445,1135041812513890484),(1446,101713416527937),(1447,76171514204269013099806900),(1448,8043483057952845250653),(1449,995415378108162204),(1450,101167351095319),(1451,1666466560019808338),(1452,68916815309192502525001821),(1453,13318846477486608433158),(1454,31738066351063605577056290),(1455,157236001693710),(1456,1540279456910983183),(1458,6368958896100904042723409526079528),(1459,1612398074985767010),(1460,120960976576587),(1461,157240565358647),(1462,118761685434451),(1463,114857140314786375599358009),(1464,1558314196654506013),(1465,118211594018951),(1466,846853145309220565352855535686),(1467,138554908754132),(1468,4206308056053152636946),(1469,1612345848116297803),(1470,1121523865061089449),(1471,1026942225639629000),(1472,1121523315305275561),(1473,116006866083914),(1474,12619077197077225750535),(1475,113652309276035493841911896),(1476,8966176086144348250251),(1477,9335079443521531822237),(1478,1585337445967921181),(1479,950329897300754523),(1480,37480722248650126090633250),(1481,1094493471136735379),(1482,9335169527061367455961),(1483,1094498968963268755),(1484,1558295504352788539),(1485,118761684885575),(1486,8929206035155875692742),(1487,15089733908562725429258),(1488,14942159963120948363279),(1489,1040450275608510665),(1490,10552672637127211581454),(1491,1139544311555875029),(1492,576529479565541464),(1493,1378133375638200343),(1494,136354006221005),(1495,916177787583101432530488442964),(1497,19193749530),(1498,1085473625417654417),(1500,7564079388915934544008),(1501,1288079527045980215),(1502,68727597850716),(1503,1441220608355999797),(1504,1040450275608019079),(1505,8929066404872709161106),(1506,1396214294534086678),(1507,8929215044004330766538),(1508,1540347076943732806),(1509,2596457950850930848764559878324258),(1510,73148646126798443791212718),(1511,118761684885527),(1512,1666466566462398514),(1513,14351864159359312551942),(1514,1666447872617250931),(1515,120960977158219),(1516,9335169527061703000269),(1517,8634067138824306376842),(1518,73148646153823890047664332),(1519,1094477526137757862),(1520,175934276632641),(1521,8412710713539151020189),(1522,1139544862318362829),(1523,8929061901822569136274),(1524,1121523315238314134),(1525,5111783787408652626005323712716967),(1526,1540294300318351379),(1527,9187505488733838868674),(1528,5132034008455146133830219586699419),(1529,1040450275608289415),(1530,9187505488733100589209),(1531,1121502421899804825),(1532,76171514204260216671240372),(1533,1117020815256895700),(1534,1121523865061171353),(1535,70428452361209932601024662),(1536,1094495670428213395),(1537,65288746528717261354746001),(1538,102266796662930),(1539,1094477525197996179),(1540,14757656497436332810258),(1541,13355924648406880313355),(1542,626472924476854024459007885506),(1543,1085497268139040913),(1544,70730056491659259615264815),(1545,10134487066),(1546,1089990971155439762),(1547,1121530463137489065),(1548,1121529911972421813),(1549,21270102351735302478952763300939841565),(1550,12618090910408166268950),(1551,12618090910408166268998),(1552,55617339787123499867701295),(1553,247613397734519418390846005266),(1554,289708195437619623903835349010),(1555,1139547609419415733),(1556,12765561280206010277917),(1557,116009685147786),(1558,282280554095039643588122443803),(1559,15089733922307694616582),(1560,29922832695026112912244742),(1561,14020966716625669070901),(1562,117269494144196338226946082),(1563,14942272563556993163270),(1564,1441222253865246745),(1565,122105197422654854925770786),(1566,102816485294234),(1567,106114214731921),(1568,133605831155925),(1569,981904030141407378),(1570,120960977551507),(1571,50032141623343),(1572,8596975459854200217740),(1573,601707171482019217629267410998),(1574,1121529913046163637),(1576,869296444452053046),(1577,157236269916174),(1578,76472970792326687394119834),(1579,7969961822627082592394),(1580,8412701705241055789210),(1581,6899906535768877908119),(1582,873796744135131270),(1583,8966135548799832473746),(1584,14020102025498824892461),(1586,1035946125889290374),(1587,8486488680432355401862),(1588,1094498968963571890),(1589,1094498968963571893),(1590,73450582456316567458594962),(1591,562985691509047338),(1592,1040432681274695830),(1593,73147133372170714242826386),(1594,69823878766432928203858114),(1595,599232499111764944048062873734),(1596,2089335797133173826439968242941962),(1597,13651113095330943262802),(1598,15369437304),(1599,1878064824006098994),(1600,576487143736950822),(1601,11437499272096421175334),(1603,128107534688406),(1604,16443654365),(1605,69823878784448976383066262),(1606,599229175598864247485581377675),(1607,1089992620221554834),(1608,123323642009937538569273382),(1609,109412029912708484048576559),(1610,8634058074443668545626),(1611,9335174031210079281335),(1612,8590319638),(1613,70372435550233),(1614,990912328102273203),(1615,770141377353924622),(1616,1080949681066844248),(1617,1135039057962729560),(1618,8855400982331596677134),(1619,7563957791726800871560),(1620,131953878859803),(1621,1121530463204548777),(1622,12323506031598225670158),(1623,163425616307353245215308726278),(1624,1089970077414260850),(1625,8412584591307564245127),(1626,564559297937638673671957897362),(1627,837768498281513018),(1628,864790096045736000),(1630,1035945574924869696),(1631,995415378779332754),(1632,139104597278893),(1633,76473708662090184122540187),(1634,833262149740863630),(1635,138553096110173),(1636,1099011912761753775),(1637,1116978479696125980),(1638,1117012564556595289),(1639,9150634525731381903510),(1640,8966153565944704819334),(1641,183631797108750),(1642,1053962723422060682),(1643,1974499),(1644,8486321992267675230262),(1645,1121502421899878560),(1646,7969961829223346929810),(1647,9187577558973266985127),(1648,5111783787408652626005323712725159),(1649,1139543212648267957),(1650,1121528814205739184),(1651,914332989407846546),(1652,6174736449),(1653,1085497268139139241),(1654,1558304301117038618),(1655,990912328639144093),(1656,599232500292505206097327055048),(1657,21475369016),(1658,13355929156955920621615),(1659,16913465473),(1660,1121502422369714342),(1661,35737819283481),(1662,1121523865061171383),(1663,136353804386393),(1664,1135035757280059467),(1665,869295345141883040),(1666,1089987120784113843),(1668,1103483076057931942),(1669,6752183951195412414550),(1670,8597218685024632193218),(1671,8929061902373466046630),(1672,1121514518809747640),(1673,4381532844222440085561630317002896),(1674,8892199938323725557814),(1675,7121262966551994310710),(1676,616555801939071663091001532552),(1677,316947410364129949557987754013),(1678,9298276039463032750258),(1679,175930249584688),(1680,73146875099735434166681735),(1681,102265051635847),(1682,120406858768467),(1683,13208386729564038815782),(1684,1932114617275449373),(1685,13208337187767973240879),(1686,101167352160406),(1687,1035946121862627411),(1688,599232499111751435999570624679),(1689,1135033558256771143),(1690,8486475169636828758150),(1691,101167351849095),(1692,75264635363083714307678375),(1693,75264635363083714307678358),(1694,1099011915244781735),(1695,73146875104243433854083241),(1697,1116991675178483832),(1698,9298249001915302977622),(1699,1630361895557619754),(1700,1049431082355728518),(1701,968375087236792473),(1702,76171477315281164759933111),(1705,13651113095330339184727),(1706,132506990280809),(1707,73450729886136926427553966),(1708,8412557571359201657000),(1709,8412526040113757872262),(1710,1135041812513841332),(1711,1135040163111444597),(1712,9150404784419448447030),(1713,1094498966211616915),(1714,1099011914909573335),(1715,1094495120471548039),(1716,15089733908563463725062),(1717,123615100178949695544115210),(1718,990912328102273181),(1719,1932092074401251350),(1720,1058466323049701515),(1721,8412557571359201624221),(1722,68915671624569631903293594),(1723,842270998262898835),(1724,1094477526137757831),(1725,68915671629080378624761991),(1726,8412710711340798935190),(1727,9298262511619103187123),(1728,120410617364555),(1729,968375087236792467),(1730,69823878640316744065187990),(1731,73450582447309368270971031),(1732,73448811159008440918695962),(1733,623997044361371742119478616244),(1734,5111783787408689352836095596200105),(1735,70376865103959),(1736,9298280542513306992820),(1737,76171514204268461733347497),(1738,9187577554575019221164),(1739,1121521114201645228),(1740,70373710807054),(1741,616567892008974100318041473176),(1742,810742502202212376),(1743,1053941280395296874),(1744,1026919682631098536),(1746,119857236893723),(1747,1288149350664855566),(1748,287236849716500806075570118703),(1749,70730203930465924903460878),(1750,1139547611231748280),(1751,481935743770910742),(1752,837755298705260571),(1753,963872585039691799),(1754,3800277003555106373646),(1755,9150620988537844391975),(1756,8966144560948835467414),(1757,1094502817254269129),(1758,8966167083895043580058),(1759,183623408468015),(1760,1504258906229653551),(1761,1396163716999208998),(1762,1288061932712206361),(1763,1441222253865263129),(1764,11437247068317056942099),(1765,11142099159290017587238),(1766,14905496164052754554914),(1767,1121523315305357481),(1768,134703060787329),(1769,19193520150),(1770,19194372143),(1771,950361788171845811),(1772,16711983320),(1773,747786514375139103323181146126),(1774,8855301948225745174700),(1775,136355549028417),(1776,594269253716565678909459382412),(1777,1080992568060379183),(1778,138555110088899),(1779,1099011913835569335),(1780,124806113878154),(1781,29058670648),(1782,1824026575273435202),(1783,175929981149209),(1784,1837537374155546690),(1785,828762947891437703),(1787,7896048723000072126550),(1788,1094495670428459155),(1789,1914089222441812010),(1790,309515236398227088432437477382),(1791,8892294512816187121750),(1792,12470512453119216607250),(1794,1121530463808970936),(1795,8389140536),(1796,10134487054),(1797,1139528366422294614),(1798,14362730582),(1799,59485407237982297039285829157817466914),(1800,75264635322574957832405161),(1801,2028461338780137905954537292816390),(1802,8966135553199758000274),(1803,963876434404941910),(1804,64684652625860011387723862),(1805,166029410254886),(1806,1135041808755425436),(1807,792729753094307879),(1808,1121529912375124149),(1809,41875611074656552438104820420984627352),(1810,2028401909799496433888709266702370),(1811,176475307458585),(1812,532536),(1813,117660629778488),(1814,1558295504352665629),(1815,576523978181894170),(1816,1089998668676251814),(1817,94911229206121492787732506),(1818,157233853874183),(1819,59485386955573298366970991795922845730),(1820,2535548816574276448068810578452514),(1821,1558304301117038651),(1822,108816532174561988472799270),(1823,12416188481),(1824,1515585),(1825,172629432950834),(1826,157240296955963),(1827,9298276040563685605554),(1829,13651108587333000773682),(1830,64684283546847403920375894),(1831,626472924366146514227314466984),(1832,65289410679054060817121425),(1833,828762948696719399),(1834,70374851567663),(1835,1121523314298642585),(1836,576519582752784426),(1837,4722884455657577725994),(1838,157236270161967),(1839,2028404388097315963414624241598479),(1840,73146875104243433854066857),(1841,10402922543),(1842,9187527987488173162550),(1843,11677990934),(1844,136904835408016),(1845,42041886280970014250817021570335572137),(1846,247614909666593205572736204806),(1848,100065222516759),(1849,16912613505),(1850,8412584595156257628328),(1851,9298262516566905512115),(1852,9187577548526832779416),(1853,70377133736027),(1854,68916594038347704447410317),(1855,4421788142752551492939548494741510),(1856,157236001628185),(1857,70374583033881),(1858,1139547609419391129),(1859,76473745663672971553325268),(1860,576511335945920538),(1861,68916815309192502525001883),(1862,1288161447037820942),(1863,1121496924475826199),(1864,8892357563211104788625),(1865,74962329742870602922549295),(1866,73148645865543478868140079),(1867,70374851797017),(1868,15369650290),(1869,1966275),(1870,136905573605465),(1871,7158165463545855164550),(1872,8412544060560386654376),(1873,10134487087),(1874,138553096011869),(1875,131956026343451),(1876,13466420430076284846086),(1877,69521204589670402100478086),(1878,8120705079),(1879,8929305115443229360175),(1880,68916815340722098231640220),(1881,1837523629790216221),(1882,1053962168162811971),(1883,117660630130774),(1884,828762947891232815),(1885,576511335945920571),(1886,1837523629521952834),(1887,98414881103898),(1888,73148535320217816925634729),(1889,576519580135317530),(1890,562999985562935343),(1891,1693423836756484184),(1892,6491118844266153752437046743785486),(1893,21475369008),(1894,1121528813870317752),(1895,981902378725490711),(1896,247615514018822548445670227974),(1897,616563963442890297483065655435),(1898,73148055830957293189120047),(1899,569521333742904006832356163752),(1900,9335079424827954888843),(1901,963873135870058582),(1902,1288129558650478606),(1903,8966158066797835116722),(1904,1135007167763120182),(1905,837769592356388891),(1906,55617266144289887205113992),(1907,65288783485260751829147798),(1908,4722632222188849283087),(1909,9187564034427402395801),(1910,1121528812796190873),(1911,118477903405421912725274630),(1912,68727597654081),(1913,166029410197518),(1914,16616688747294119177346791548467208202),(1915,1094492919233421465),(1916,65288783476248604570755222),(1917,4496506894),(1918,623997043402050974995499638963),(1919,235851351547918),(1920,235851351547951),(1922,55616823422429918951276689),(1923,1053928080819183644),(1924,8154384206473894936712),(1925,752171509736661034),(1926,1121529912375025817),(1927,1612345298024849446),(1928,122406174399872410482499590),(1929,1117024653345759287),(1930,217711624691756),(1931,131953476337832),(1932,1080910093547307048),(1933,1135035763588415581),(1934,9003105606937009922230),(1935,338959124852897837638193787327510108815499),(1936,9335174031211085889705),(1937,1360145915297783846),(1938,4722848424658582560815),(1939,1121529913448792245),(1940,2332724718724998208199602370330630),(1941,21270102388879247420374052119203143714),(1942,4929100957977402257311998371430447),(1944,2596448040983424065928372878065679),(1945,1837523629790421058),(1946,864776896603971648),(1947,11678179456),(1948,70375925571613),(1949,76171477315281164759916722),(1950,12953460905),(1951,131954348662937),(1952,108203104088588605979025455),(1953,576517380843634735),(1954,157234122432526),(1955,1053948423999258730),(1956,576527280542244920),(1957,10552591554739719454767),(1958,10552519497145681395759),(1959,139103456207016),(1960,9335174025712857014465),(1961,133605830860978),(1962,10552519497145681133615),(1963,16913399937),(1964,1080992565912002603),(1966,532378296750379157181982376025),(1967,1080964526151753814),(1969,8670956114573656211590),(1970,534855084150508445653022220424),(1971,157240296693789),(1972,10552519497145412608024),(1973,981883686357368922),(1974,131956831084615),(1975,10589512082077089005656),(1976,131954348662941),(1977,1288161449454551087),(1978,1117012566838542363),(1979,1116994972370542650),(1982,1135043455740772441),(1983,1135026963334824024),(1984,1135043456009175133),(1985,138554572505181),(1986,23286988822),(1987,7121253957703136772241),(1988,869293696008650897),(1989,131955757875289),(1990,1121502421430018193),(1993,76171513983567890065268905),(1994,41875732786451682312235611854845927574),(1995,12987624852550709149788),(1996,1085473625350676640),(1998,940910601334199779887437021270),(1999,481935743770640398),(2001,626472924476754926023403176088),(2002,6789212565475876470904),(2003,8633945520191474737258),(2004,869295894763380881),(2005,981890832914423898),(2006,626472924476817994559859818664),(2007,76473745663674071198998696),(2008,626472924476808980763803721880),(2011,5050921699991905355405621273747607),(2012,8523364151434767949974),(2014,9298276039463033053394),(2018,23689814038),(2019,869289845570257032),(2020,869289846644080784),(2022,1080970025521971357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576540,get4 s2576540 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576540 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232467f8a83118d 0x16446324b639196 0x2f9c17a80070192 0x350c24387829763) (w 0x1e8454187a28f07 0x168412480a30f4a 0xb413b847508f2 0x333c3c18027006a)) (q (w 0x2d8c5d8859103c2 0x92c58b82f70632 0x3a0c0218ea315ce 0x3f1c04d4027821e) (w 0x2a6c4b384a1075e 0x32404e847708e2 0x92617782b7001a 0x259e4858a83120d))) (q (q (w 0x34b258bc09304ad 0x259c7c04b638632 0x2d8c1244bb189e2 0x92c46282f303ba) (w 0x10c7518ae7004e 0x3e025b1c10f1d06 0x24d47cb8bb1090e 0xbdc18c878306d2)) (q (w 0x3a8c5738b63126b 0x1e7c0138043021e 0x84c4824b63804e 0x2bb40f04bb190f6) (w 0x24d412582ef05e6 0x3a8c573802716c6 0x37f2013c043021e 0x242c455881911ca)))) (q (q (q (w 0x96402a817e926b 0x2524314864b0d2a 0xd463b4ae7810e 0x11d4576c81f17ce) (w 0x6c47604b6388e2 0x27ac1f984ba976f 0x89611285a10b1e 0x31dc40f8b090f29)) (q (w 0x3a0c125822501be 0x58c1c48bb7035e 0x280413e838702de 0x343c0fc8d8b03aa) (w 0x10c01381b1063e 0x8941c4879e844b 0x3b5a013c027063e 0x89619189e306aa))) (q (q (w 0x1401a84a118ad 0x20240f083a9075e 0xbcc1508d590376 0x313e1128add06aa) (w 0xbdc18c83550f05 0x43c7518c4f0f07 0x9c2c882251d06 0x362a627c0430496)) (q (w 0x318e19183530a5e 0xc8c4f18e7519f2 0x32ee4738e74990b 0x3214751878305de) (w 0x1e0e6278043004e 0xbdc4b3c9671211 0x278c7ca8adc990b 0x32ec56e4d078646))))) (q (q (q (q (w 0x10c6838c850496 0x92c6278783004e 0xf345fc4c859d46 0xa846c58553074e) (w 0x36325fcc32315ba 0x27aa65dc31f0362 0xaa40d485a107c6 0xbbc25d81d503f2)) (q (w 0x37c2c7812905e6 0x24c64c899902fe 0x25242608cc70c96 0x9f41ab81af150a) (w 0x38c49a4d07863e 0x12464c8a8501c2 0xbbc0ea82a91a16 0x341c18f8ea305e6))) (q (q (w 0x24d67418027190a 0xecc20280570da1 0x384071817f08ea 0x11e464c809301be) (w 0x22cc0878cff090a 0x1ba424388ed1042 0x2fe4642c9490c96 0x10c1258c4f0f06)) (q (w 0x3212013c935004e 0x9c49a80431976 0x11e46e789088f07 0x11e468688c4989f) (w 0x182c2f483a3089a 0xc7c0d8847919fa 0x9c3c18c4f190a 0x3a0c0218935090e)))) (q (q (q (w 0x161c13b85a0804f 0x23246a18ccf0087 0x24c35b45e98a0a 0x26c0048a4c8f07) (w 0x335c2f08043126b 0x10e2c88505199e 0x3594627c36d09c9 0x10c28a83ad1346)) (q (w 0x92c7518e0b174e 0x2bec7a5404399ae 0x192c3268f551e9a 0x2c2421389490c52) (w 0x304617782891822 0x3042642c4271611 0x10c18f836d1d46 0x10e1ac85910b1e))) (q (q (w 0x2982667c367056d 0x3141b684b91612 0xa241b382b7103e 0x268c49a4a6185de) (w 0x298418c831f06d6 0x18a4260864d1d46 0x10c1258591150a 0x9c1ac8e83004e)) (q (w 0x4bc06f898e8087 0x3ddc1b68ccb1822 0x16442c7824b1406 0x17a249ac5050126) (w 0x178449a831f1d46 0x20c22f4c59119ae 0x1ccc3ad8b0b1736 0x27dc3b38679073a)))))) (q (q (q (q (q (w 0x246c27a877b0efa 0x184c2f4890d0b22 0x23b44598cff08f2 0xd64282858f1206) (w 0x43c0218485090e 0x2cb2021c0271d06 0x3e8c17985b91f6e 0x19f42a3852f0a4e)) (q (w 0x3172293c5d91b5a 0x17a63b284b900d6 0x37c4cc84271dbe 0x13c42608947020e) (w 0xdb46e986670e2a 0x19e629380df118a 0x12841d4836b0135 0x14d44628475174e))) (q (q (w 0xbcc15281d70a6e 0x149e293867905de 0x1d40338a390145 0x24c423785bd04ea) (w 0x14cc557850f0eca 0x37c63484270732 0xdb41b58b5884eb 0x1c5427884c11346)) (q (w 0x9d429bcdd30cce 0x37c17288c50f3e 0x149c18f83230632 0x14cc5d384a084eb) (w 0x19e62388477078e 0x19e4213836d1bc5 0x149c1918275118a 0x10c741810f0b2a)))) (q (q (q (w 0x17a456e4275804e 0x2bbc7d784271332 0x268c083859b01be 0x1c5427884c1128e) (w 0x23141b68dd30cce 0x16e2293c0df0496 0x17a62ec867d165a 0x109c634856d0ec9)) (q (w 0x92c2cd88c50a6e 0xc7c17280df021e 0x43c29383190646 0x9d401380431d06) (w 0x14de64288c48a4f 0x32a44a38aa311a9 0x2314584840706da 0x9c0218e830a6e))) (q (q (w 0x128213ac52704ea 0xf1e2388477078e 0x3c5a293c5d919bd 0x14de18f831906d6) (w 0x9d60218275004e 0x24822b6c3231241 0x9d42b684790cfa 0x9d60218027021e)) (q (w 0x15b66e9836d1edd 0x23147dc852f1001 0xbcc17780431d06 0x3f2414346799d46) (w 0xebc1b3809b0492 0x7741778bb7078e 0x324667424985e6 0x92c17786790492))))) (q (q (q (q (w 0x23147518275021e 0x14dc7418043004e 0x28a124c0270086 0x3d8c25d806300ba) (w 0x2b740fb81f30336 0x13044cc8ccf05da 0x374c333871509e2 0x41c082879f0ada)) (q (w 0x333a143c24b01be 0xa1c1778b09103e 0x14dc125859b0496 0x1c15b4287918a) (w 0x343c0fc81e115ba 0xc8c67e860b0bca 0x92c14384791242 0x10c0138e83021e))) (q (q (w 0x9c1ac824904ea 0x10e69486bc804f 0x3f32124ccbb0449 0x10c3bc427586ca) (w 0x23fc13a8ca90fd2 0x3e9a021c90b10ea 0x66c67c427586ca 0x26c00482878026)) (q (w 0xd941b4800f0376 0xcc23583c28a6f 0x11ae5148cb68787 0x10e2ca85910085) (w 0xe1a2b6c3890f09 0x15b41bb81871e7a 0x9c02181b1035e 0x15b61098f0a8087)))) (q (q (q (w 0x19e63ea813110d5 0x150c70282d11b15 0x367c130856c8ecb 0xda41c38d0f196e) (w 0x36722b6c18706ca 0x278c29b480186ca 0x20c62a18cfc8a6f 0x1de2498c1031a25)) (q (w 0x38723bcc669131a 0x24d60c58bf70482 0xadc02282c70245 0x48422788f2858f) (w 0x113e0818d4b08e2 0x14dc49a85910f3d 0x9c6e7860b0f8a 0x14de2c8804308f2))) (q (q (w 0xef40c3804513cd 0x11d421081d71262 0x40c5f9847105e6 0x242423e87850f2a) (w 0x16443e2493188f2 0x308465b4935804e 0xe1c130827b1b3e 0x263e7d4818b06ca)) (q (w 0x2986484847d1189 0x62c4c7844f889e 0x11e40138931126a 0x14dc2ca85910086) (w 0xef406482c69263 0x352c5f9847508e2 0x1e1423e87950206 0xb1e5db84791212))))))) (q (q (q (q (q (q (w 0x62c2278bb70ad9 0x14dc49882c70f8a 0x10c23c85910b2a 0x163c3cf4043804e) (w 0x278c6708d0e858f 0x14de01a81e0889f 0x12a498cd3f070d 0x1ea43de87a7129e)) (q (w 0xe24400494f8f6a 0x192c4a783899f52 0x9c3d887cb1292 0x9ec7c34801858e) (w 0x62c7d48365070e 0x9ec4a88376931f 0x92c4c7838714b6 0xb1c400818b0086))) (q (q (w 0x2b746988d0e92a3 0x62c1b28ab1131f 0x2b74162898e95df 0x25445778b599402) (w 0xb1c021824b1002 0xe2401387849003 0x4bc3bc4389804e 0x1f0c1c487a7129e)) (q (w 0x200401387b10f96 0x9d41b4846a8713 0x2b7415282758512 0x28a43ce47798496) (w 0x253e14487858f1e 0x61c1c381f305da 0x9d456e47798ef2 0x92c1b2838704f6)))) (q (q (q (w 0x11ac6cf4275830e 0x92c56e8289054a 0x10c13a877888d7 0x1e1213ac3891002) (w 0x92c56e82891002 0x1de613a8a010086 0x62c1c3824108d5 0x10c13a87791402)) (q (w 0x4ca13ac3891002 0x11ae48388ff1abe 0x61c2b681b11261 0xe2613a83891002) (w 0x9d4021824b16b1 0x2ffc4ba40438712 0x367213ac4930206 0xc8418f831906d2))) (q (q (w 0x1eea1c4c0270086 0x2a146c48cff1c46 0x3b0c3e18bbd0f8e 0x1344025812f0512) (w 0x1f2c3e483890f4e 0x1ef43d487b50f62 0x9c02183210646 0x1f0a025c36d0087)) (q (w 0x1e9c097858f1d86 0x1f14013804b0f62 0x4bc3c34389804e 0x2ed4049878f0cde) (w 0x12e1c483210096 0xe1c1b3827b1f11 0xe24190879f0316 0x1f7a021c04b0086))))) (q (q (q (q (w 0x2aca025c74f1246 0x13d4506438988f2 0x19be1ab80428adb 0x208c3b08d87126d) (w 0x13fc3f9835505de 0x1de619182ab17be 0x24d43bc82490f89 0x10c013824b0f92)) (q (w 0x3b7c0078c2a8ef3 0xbbc63e835506a6 0x20065ef81d70556 0x1d94411cbb50f45) (w 0x3ae23b2c3211002 0x2424021832118c6 0x1de419088010eca 0x163c48447658086))) (q (q (w 0xe1c08a8cfd07de 0x13fc6ab82ef03f2 0x1d9412582ab17be 0x200602187790642) (w 0x288c73b84b91d5d 0xd2c08a81030c16 0x33841c38cf905e6 0x27945fc81b11f26)) (q (w 0xd5c12589e30492 0x2422124c0430642 0xc8440082491046 0x3672124c7650ef2) (w 0xaac1a9835507de 0x2ef43e343ef8fe6 0x19bc3d384d107de 0x1f2c2f680430496)))) (q (q (q (w 0x296a013c249004e 0x20243ca83ef8316 0x3d7c17981d712d2 0xd4c651847908fa) (w 0x9c19083570b22 0x26a337c0430492 0x1d961aa8bb50f32 0x1d943bcc3551e2d)) (q (w 0x19bc1258add0542 0x1d9602180270642 0x11d40fb8f650789 0x11f406f879505e6) (w 0x24c68389df08f2 0x10c1908357176a 0x1d9456382490cde 0x3cfc773466f804e))) (q (q (w 0x328c23c847d1ebe 0x10c013832106ae 0x9e33787650492 0x952124c18b1561) (w 0xd64013466f92d6 0x11fc43440278086 0x32843d240438f62 0x1e9c23f87dc8ecb)) (q (w 0x20061028d488fe7 0x3732411c5111b79 0x6c46c949318326 0x24de3168a0a926b) (w 0x34b24a8c5051975 0x142c2bc49698596 0x25ae44c8e7e8af3 0x2c32500c50b1721)))))) (q (q (q (q (q (w 0x18b473d4a0b9456 0x110e3168442941b 0x2faa511c9e319c1 0x4478f4ab193c6) (w 0x1c8e3168722958f 0x2b1a577c58117e1 0x18b459b4ac7822a 0x242423588f6961b)) (q (w 0x112c1d58bda88d7 0x225259bccd50866 0x2d661c588af183e 0x2c225c8c5c71271) (w 0x3552584c2ef1a0a 0x1dcc6f34b9b84c2 0x12d41568ce697b7 0x16e25f5c5c10972))) (q (q (w 0xfac1664bf1872e 0xd541a98d4287d7 0x2ffe2038cee97f3 0x30461aa83531961) (w 0x3e94004800f050d 0x17b41a98f930376 0x6ee120832313c6 0x2342143c24b0b35)) (q (w 0x73260fc7e5026a 0x11f44344c218b32 0x30260018c0890d3 0x23143e28ca914f5) (w 0x1de61a9877898c7 0x9c642c5930399 0x328e13787789943 0x1f5265dc3531a39)))) (q (q (q (w 0x2352665c87b1582 0x23143e28b13168a 0x232a667ccff1216 0x11f43b24ce188fa) (w 0x24240c3818b118a 0x6e412d4765999e 0x9ac78b8321070e 0x333c190838704de)) (q (w 0x328401381cd0eca 0x1d9601381cc84b7 0x2c161c983a31609 0x97a667c26f1e2d) (w 0xd2406f8d059572 0x3c5a683c2ed05e6 0xd4c6838d1383a6 0x328e3b283551946))) (q (q (w 0x328c17b891f12cd 0x247e651831f17f2 0x1d8448f82ab1975 0x344a48fc7650b2e) (w 0xbcc150876506aa 0x247c1908d4b0206 0x7cc4c7491f84b6 0x9ac6674ca39a1e)) (q (w 0x10ec0de8e0e84d7 0xa2414782e705da 0x2ef430c857709ea 0x357c47f846b10ea) (w 0x23dc48388191156 0x1df43b789f70ece 0x242c484864f0ef6 0x24844b34cbb923e))))) (q (q (q (q (w 0x32ee65d832105ee 0x31ac1778e4511a9 0x21d43b0826b054a 0x9ae31486710eca) (w 0x19c43f48ca91c65 0x3dc443a86290c9a 0x247c12d826b070e 0x109c4b1426b9976)) (q (w 0x157456549639aca 0x258c46a84cb026a 0x193c3b788ff1216 0x1fa22aec77b139e) (w 0x21d478b855d06d2 0x96c1358319063e 0x96e65d891f0ec2 0x334a135c5970399))) (q (q (w 0x2ce4614431987aa 0x157635a86ff0686 0x96e12d85970ec9 0x2eda48fc1b11cc1) (w 0x109c25a4963863e 0x32ee2cc8764976f 0x2e8c1d8425b84b6 0x2db623c8b6c9747)) (q (w 0x109c5f58a69160d 0x96e650825a999f 0x96a18fc31f123d 0x2d0456e4cd386b2) (w 0x2bee1448afa95bb 0x3c5a03dc07b07f5 0x11f46a14b4186ce 0x62c6314d079012)))) (q (q (q (w 0x25243cf864b0312 0x344e434887898c7 0xe1a631ccd318c5 0x340c78b426f84de) (w 0xd9c3b28d0386d6 0x2d02631c25b18c6 0x1d94669831f06d6 0x109c5f54b4184b6)) (q (w 0x13043cf8189128e 0x1d846698b41150a 0x2d063b28c630b2e 0x1d945a083671a05) (w 0x28f42924b4184b6 0x11d420383b30b5e 0x17844834a3d88e2 0x6f40e9893d1e2e))) (q (q (w 0x11d41b582f30766 0x23fc49081030642 0x2d0423c876111ee 0x96c3b28c630b2e) (w 0xc8665d825b9942 0x2c125a0c2a91b05 0x28f2582c39f072e 0x114c1e34beb89ea)) (q (w 0x2e4c15681050b7a 0x4144e34c638856 0x1ffc18987aa938f 0x7860fb81e09943) (w 0xaac3b58e471991 0x1d8479d41f79bca 0x295265dc2ab155a 0x166a525c2ab1496)))))))) (q (q (q (q (q (q (q (w 0x37bc3e24cd387ce 0xc8432786c3111a 0xaa40828a4c9a07 0x27945248ac89a53) (w 0x334c25d49e581f6 0x1fa446a84c10292 0x242c5608b13150a 0x292668189e50e26)) (q (w 0x2b266f68c3b0eed 0x2ffc1734cd3950a 0x13d426087e911aa 0x23fc5428ac11626) (w 0x357c483859711ee 0x2932524ca491216 0x2f56081847117aa 0x224c44788810b8a))) (q (q (w 0x34c60818d0a9a5b 0x34b623e84791a59 0x357c4838bd514c1 0x11e4681877b13ee) (w 0x40c5f54bd59492 0x23fc20385ca9a7f 0x29842cb810308e2 0x2f5447b8d5f120e)) (q (w 0x29266818a4908f2 0x37940d08d4d1d3d 0x5240a88f7e97ab 0x3d7c23e8bd51976) (w 0x29240fb8a4b13ca 0x334c48541f79a06 0x3b1c18688191156 0x1d8c0e6888d12ce)))) (q (q (q (w 0xbc2524c3210c9e 0x40c5b14d4185ee 0x292423c847d0c72 0x29260fb8d030642) (w 0x37c08184650c71 0x205c11d877696c7 0xc3426685f70c32 0x259c5de87630ede)) (q (w 0x23dc45588190c9e 0x223448589071abe 0x1dc439149678642 0x17cc1bf4771898a) (w 0xbd40648be69a93 0x35462cb88fe9a9f 0x6f447b8907127a 0x11c423a83b31a9e))) (q (q (w 0x11e423e86390206 0x340c1908a4912ce 0x2efc669496783ee 0x239445588191493) (w 0x361e0e6864f0d86 0x1e7c0c280950a59 0x23541308c010e26 0x2c4c59084c10fd2)) (q (w 0x242c6c38a851582 0x259c6818321111a 0x8ec0e08f188a5b 0x173c30e852306fa) (w 0x1dbc3b385ef0be6 0x193c3be8a0d0d86 0x131447b8483039a 0x18742ac851e8b9f))))) (q (q (q (q (w 0x28343b787670bde 0x23fc545864f0efa 0x235426285cf0b2e 0xecc446890b11ee) (w 0x11c423a8407084e 0x11e423e86390206 0x340c0fb89670a5a 0x188c25d41f78642)) (q (w 0x1d840368aa71c2a 0x3b62296caad06a2 0x33145ef455986c2 0x5440318e8b03a6) (w 0x89c1a8835d06c2 0xaac29645cf8556 0x346c3e3452d801a 0x1ea43da87a70f76))) (q (q (w 0x346c47c47a98f7a 0x228c46e87e511a2 0xd8c38e49679022 0x31741a8471d94ea) (w 0x1c744068a2b033a 0x279a38ec0df01f6 0x15644da83250082 0x33160818e4c955b)) (q (w 0x3aba68dc3131c51 0x3cac47f4d8786c6 0x20644628c8d07ce 0x241c00688e51156) (w 0x1b241318c1a9b13 0x20641b187e90126 0x6f40f388e51156 0x156419281cd05e6)))) (q (q (q (w 0xd8c4794c1b91ce 0x11e42388123083e 0xbcc0f08c1b149a 0x3cdc5258d871b12) (w 0x7342ac8d03064a 0x239c190888d03ee 0x15ac31348f391ee 0x13044a385c30976)) (q (w 0x15ae18989811336 0xd8c2b589e50f89 0x34a4587835114c2 0x7dc47987130552) (w 0x29822b5c321111a 0x37c53a89210206 0x1fa446a8eaf1496 0x23ce0e6814902a2))) (q (q (w 0x53c0a28a4b1d5d 0x15ac4798713017e 0x61408e456b839a 0x11c431c48f381aa) (w 0x28a4c0c47908fa 0x18e24cdcab503c2 0x3dcc0e64ab588c6 0x101260dc9490c96)) (q (w 0x159404982590a3a 0xf541f388ff1eb2 0x5fc77484468a3b 0x12ec26e8ca91a07) (w 0x1a5450f8c1b0a3a 0x18a43bd864b0dd2 0xc8444681cd1292 0x23dc2b581f710ea)))))) (q (q (q (q (q (w 0x25243258d028a3b 0x4a443a888d039a 0x14762b583210a3a 0x38b454284071301) (w 0x3dca60dc7e9128e 0x18e2681c9490c96 0x12e41ea84291b82 0x1ba454284c10976)) (q (w 0x10a44c04d879292 0x11f44908a61198a 0x1c4c1908d031b0e 0x15ac0e6851d1cc6) (w 0x40c0b2451d91ee 0x248c666416581be 0x15ae06f81031eee 0x1f0c3e384f51531))) (q (q (w 0xf541f38407084e 0x137455484bb0972 0x37c08181651eee 0x27dc50f89490c96) (w 0x10842de4d038ef6 0x34c669887aa9b0f 0xcea6c4c3131265 0x3a7c0d481ad021e)) (q (w 0xcee22e8b051a62 0x34c65428f351105 0x270c00d865701f1 0x22f43ee8c531552) (w 0x195e4a4864b1176 0x220a6c5c4dd0971 0x2a126c6c88b0f9e 0x2147044d9394c2)))) (q (q (q (w 0xbdc130825f05e6 0x15640e98e290eee 0x36243e24d9d844e 0x10043868b63088a) (w 0x2394455888d150a 0x29825b1c9490df2 0x23545b184871a06 0x37c3a781811246)) (q (w 0x252432586130642 0x1c1c60d4b6390ea 0x306e46a88751292 0x362600d80ed0da1) (w 0x368e32786c31bdd 0x29406b82711e2d 0x1cc0c2817706e2 0x13046d187c50f3e))) (q (q (w 0x2c726dec085150a 0x120c36d86430162 0x255c00d8c1b1b7a 0x206446a8abf027e) (w 0x192c02488e51156 0x239c6ce88751292 0x18da60dc321111a 0x2c744e1801b0162)) (q (w 0x32a43a784cf02fe 0x239445588190fd2 0x36f643a89490c96 0x1f140c2803d0141) (w 0x11141d889330626 0x36f40ad870d086e 0x19c03083e30f3e 0x22ac54284c10976))))) (q (q (q (q (w 0x12400888e711ca 0x13d46a84dbd8946 0x29846dc8907147a 0x2d8c60d8dbd08f2) (w 0x1df44fb87671b3a 0xc8444686130ef6 0x1c725b1c8f711ce 0x2d043e282eb14c2)) (q (w 0x3c5c17b831303a6 0xaa41ae83611c52 0xc84446851d03ee 0xec47942eb8e26) (w 0xdbc7148f1705ee 0x368c3e2879f06e2 0x23544a38abf01be 0x2adc462471d950a))) (q (q (w 0x1c7425c84070852 0x252437c8a850982 0x12bc00d8a8c8e3b 0x235455f813f12ae) (w 0x33144c084070852 0x11f4241892114c2 0x252432587070e3a 0x239440c8321111a)) (q (w 0xbac43a87130156 0x23dc28e81f716c6 0x37c23c8bea85d7 0x2a1447f89f70ece) (w 0x165c3bd877d1552 0x173c4a389071b26 0x14740fb814902a2 0xbac09488f711ce)))) (q (q (q (w 0x2c411a89f083ef 0x2c74565830d0622 0x5fc00d84471c52 0x21d44a48aa90c96) (w 0xc84446804903ee 0x4a447288ab1032 0x11c453041f785d6 0x251c542451d88f2)) (q (w 0x3c4238ec145029e 0x5fc5b1c1a70036 0x192c1868311046a 0x2aa42238e291596) (w 0x147438e88751292 0x1c4c05580bf018e 0x2064190888d03ee 0xbac09488e51156))) (q (q (w 0x13743f641f79212 0x14761568b9685d7 0x1c1c5428b6d0955 0x14b465d471d9292) (w 0x2aa406f871c972f 0x306e74488c897d7 0x331605f80c51499 0x10d41d384491a69)) (q (w 0x1f3479587ea9a6b 0x24a42638b591d8e 0x3a5423e8a850df2 0x3b544a4877d12ce) (w 0x2aac3eb4d51839a 0x1f8c6ce4aab9102 0x33826c9c4c7198e 0x22f43ee8a731b3a))))))) (q (q (q (q (q (q (w 0x11f44038895117e 0x2aac3278d93150a 0x2e5c190858f1aa2 0x65c0cc85ae94e7) (w 0x3b436d86431557 0x35462088c1d01e6 0x35446d1c363121d 0x3b1c58989e90df2)) (q (w 0x13c4261877d1252 0x232a6dec9490e36 0x2c4c5ac8dbd06c6 0x3e726dec9490df2) (w 0x13146e6c64f0ede 0x11f41b18de399c2 0x29cc5cb80491b7a 0x22647954a7383ee))) (q (q (w 0x234c468880b119a 0x2e46114dbd9176 0x13342e285ab0b52 0x20d46ce88db177e) (w 0x2a1436189e91b7a 0x234c32784f50efa 0x233444c833d05a6 0x22ec23e88d1119e)) (q (w 0x29cc44188d70b1e 0x29ce0fb8321172e 0x37c2ba8b951479 0x13d41eb8c990ac2) (w 0x13042638cc70fd6 0x1ea469f87ea972f 0x2fac23c84870262 0x27a450f8b97150a)))) (q (q (q (w 0x1dec4b38e950ece 0x1f5a3d4c1cd0efa 0x1f9a4b3c4c71b26 0x1e9c3f287eb1a7e) (w 0x2fac23c84870262 0x1d9c4f48967150a 0x163c3d4858f0efa 0x1e9e53981f70642)) (q (w 0x1594367820d1e29 0xd8c45b83d70ac2 0x1ea63bd8a1f09ea 0x23f24b3c3631e35) (w 0x259c6d187a906c6 0x2a145898ec70986 0x1ea60e6877d1252 0x1d9c27a8ea31479))) (q (q (w 0x259e23c877d13d2 0x259c78d86bf1209 0x1afe1b1864f0ede 0x6145268c031ae5) (w 0x1e843e389678206 0x259c3cd4b9791d6 0x2e5c35f88df1236 0x7343d48479090e)) (q (w 0x7da35fc7a714e6 0x1afe35f87a78b26 0x1ea62438d2d0f65 0x1afa4b3c03b0145) (w 0x292a35fc1f70b1e 0x89c0e68b979d46 0x1afe35f82ab06a2 0x37c51e8c1518c9))))) (q (q (q (q (w 0x2fae46888d71932 0x235c00688d309ea 0x23443be89e90ece 0x7dc2c78a730d7e) (w 0x300c2c988349807 0x1eea601c6bf03ee 0x38a452583130206 0x233c6018cbb1b3a)) (q (w 0xc8453986bf1106 0x2a1423e8dcc8d7f 0x363c4be4a73998e 0x2c3c5394b5196a2) (w 0xcea539cb510552 0x17246114b519a52 0x104405582e70b5e 0x243c47e899509ea))) (q (q (w 0x3b1c2618f1b1196 0x1be45428b1316b2 0x1df44f489291292 0x300c23e8de29807) (w 0xcf4539836305a6 0x163c35f832116a2 0x29ce0fb859303ee 0x8fc2c9858f045d)) (q (w 0x7dc53982ab06a2 0x1b0c524422f8d7e 0x346c3dd4a738c9e 0x220c406859313ca) (w 0x7dc19086bf045e 0x1afe7988956845f 0x300e0068f3718ed 0x34d46324c23845e)))) (q (q (q (w 0x34b62c781f69a37 0x1fe2611c7a71845 0x34d60ca8197159a 0x129469a8b851539) (w 0x129631c8463094e 0xed4253c3d71b7d 0x3cb44454d7390e6 0x205445386be9b1f)) (q (w 0x38541448d7315be 0x3b1c3258761001a 0x2524374877d1252 0x1afe0e6863908fa) (w 0xf5c5c281410da1 0x84c70a8289159a 0x2044451887111ea 0x1d84024800d0d7e))) (q (q (w 0x3b1c4a486f90dd2 0x2a14261877d1252 0xc840e6863908fa 0x1ddc1868c3a8d7f) (w 0x1fe4566c6d713de 0x3b1c0e6886310ca 0x2a14261877d1252 0x25243258e5d0642)) (q (w 0x203a56fc22f039a 0x1c725c2c87309da 0x39745c2471d827e 0x1afc2b58981080e) (w 0x7344a4864b1846 0x1afe56f8321045e 0x252437484a710e5 0x13b438e44a78766)))))) (q (q (q (q (q (w 0x7dc2c986be8e3b 0x17cc61d83828d7f 0x13145df861b0dae 0x120c327876f0d86) (w 0x2e1672a81cc95bf 0xb9a35fcd2d0d7d 0x27a420885af184a 0x207c6324c238efa)) (q (w 0x18e46b9c105184b 0xb4c27884c31846 0x21b4190864f0e2a 0x21cc27a80ab10ca) (w 0x15ac51e4c2390e2 0x192c61184791a26 0x1df44f487671292 0x21c443984f50ff6))) (q (q (w 0xf746a84c2390ee 0x1afc5c28c229b27 0x207c2e04b85845e 0x3c043b087fb055a) (w 0x1afc5c281cd1292 0x1afe3d38d2d045e 0x15d450d84371599 0x130410984f50ac6)) (q (w 0x1dec54288d3143e 0x226453988db0b1e 0x2344467880b119a 0x321423e88d710d6) (w 0x7dc19088830c72 0x2ef250dc22f0d7e 0x1b0c5908bbf1c72 0x1d9c5f54acd8c9e)))) (q (q (q (w 0x234c27a877d13d2 0x23440fb81cd0b1e 0x286c3d38d7311ae 0x11f45244a1b8d7e) (w 0x30b2524c64f0d86 0xd14186831104c6 0x84c4f787771452 0x18a4326858f11a6)) (q (w 0x32142d1886b119a 0x186a5c2c88305a6 0xdfc61d85f31bda 0x1dbc3618b21177e) (w 0x2e140fb4beb8c9e 0x1afc50d8c238642 0x163c445422f845e 0x1f5c2608bfe8d7f))) (q (q (w 0x13d45608a8505ce 0xc8444788891116 0x171411781f70b1e 0x222a50dc321111e) (w 0x101c2c788890b96 0x22043d9810308e2 0x286c23c847d090e 0xc8444788930b8a)) (q (w 0x20745e545cb83ee 0x2f2e2e28a1b915e 0x16b4457881d19a5 0x3b1c3be89e91796) (w 0x1ddc13282630ec6 0x193c361837f061a 0x232c69984609797 0x1b41a882891796))))) (q (q (q (q (w 0x26525ffc9490df2 0x2ffc0c886c114e6 0x12ec76384071142 0x193c26087630972) (w 0x8bc3d381cd150a 0x1b045394bff8b96 0x2ffa0c8c6d90322 0x24125ffc1f70b1e)) (q (w 0x2f2c47e890f1c96 0x101c03683510512 0x13044f484b90976 0x2d440e68a850efa) (w 0x2ffc2e5822f0642 0x7dc2c781f70b26 0x2efc564861a9797 0x201c44a88bd1a8a))) (q (q (w 0x1dbc361847d19c2 0x16b450d4ac98c9e 0x101c03683510512 0x130428584b90976) (w 0x27a43b7861b0c32 0x3df250dc64f0efa 0x23f448789051a7e 0x98c13285f31436)) (q (w 0x2b245a8877706fe 0x1df4361876713d2 0x8bc19081cd0c9e 0x172e5e584790b96) (w 0x13d43b389e91479 0x7dc2c985ca9437 0x222a2e5c1f70b1e 0x13044f48a1f0ada)))) (q (q (q (w 0x2a143be877b0b1e 0x2c3a51ec889111e 0x259c3e34ac9833e 0xe445c849678f42) (w 0x259c2d785ad0332 0xa243bb826104c6 0x19c036806106a2 0xc441898ac90ab2)) (q (w 0x3b1c20388a1061a 0x12e425d89a313de 0x1df4260876313d2 0x28f45158a850c9e) (w 0x7dc11785cb039a 0x2b260fb858f0642 0x1afc0818a1b0ef9 0x222444788810f66))) (q (q (w 0x163c4614a1b88f2 0x30d43758baf09ea 0x27a41bf85f3061a 0x1ddc327877d0d86) (w 0x230440388c7117a 0x2e46241847d0946 0x13d41448d4b0f85 0xbdc2f982e70b5a)) (q (w 0x27a432786c306fe 0xf44f34bcb8efa 0x1e842ac89b5064a 0x137426088eb166a) (w 0x237c556891a93cf 0x112c26e89e71796 0x28ac25f84bb080e 0x237e2c7848708f2))))))))) (q (q (q (q (q (q (q (q (w 0x101c2ac85ad12cd 0x16824b3c4b91346 0x259c25886251a1a 0x1ddc1bf82610be6) (w 0x1b403083510512 0x1b0c4f488df00ce 0x2e445a8864f0efa 0x11f424381cd1436)) (q (w 0x28ac1908ac908f2 0x164c0fb85cb045e 0x10a465044b183ee 0x118408783e70c72) (w 0x13d428c83151116 0x1acc4fd82e7051e 0x12e425d86db080e 0x17dc26084cd0a7a))) (q (q (w 0x221443e8a83150a 0x218c32787630b8a 0x1df44f489490df2 0x223c44982d30f52) (w 0xc56444877d13d2 0x300a28cc0df18ed 0x65c53945cb8962 0x396c48246b393f6)) (q (w 0x38e2359c6b31762 0x204447e8d1f177e 0x243c40e8a488f53 0x11841c587a90d66) (w 0x1be43618a850c72 0x3b1c3be89e91292 0x2652359c64f0ec6 0x1acc21481918322)))) (q (q (q (w 0x12ec20383d50b96 0x73454284c10972 0x8bc19084b1062a 0xe2c1da87a88b97) (w 0x3b1c25c840708c2 0x1b0c3b186f90982 0x18e43278949150a 0xf9c0c846b3839a)) (q (w 0x2acc25c84bb0852 0xc540e685cb0d66 0x646190822f0962 0x2d9a2e5cd490c35) (w 0x40c17384750bde 0x243c48287cb09ea 0x101c26085cb11fa 0x1b0c23c84bf0976))) (q (q (w 0x1df43b3864f0ede 0xe442838acc8b97 0x17be4fd85a9032e 0x23a4457881d17d5) (w 0x1b0c6a485ef0d67 0x17be3be89e90c9e 0x243c5d88a251209 0x13045de48df91fa)) (q (w 0x1acc2f784070972 0x287c2e583d511be 0x11f431c84870ef6 0xf9c3d545cb8642) (w 0x121c4c084bf0206 0x11e423e8639138e 0x6442c785ca8bdf 0x8bc2588315039a))))) (q (q (q (q (w 0x7dc2c9832103ee 0x1f1c2b687c28323 0x40c55a43158f82 0x207c63b456d81be) (w 0xc4c18a856d0b97 0x130425c89ef080e 0x1be41178a3d150a 0x287c3be89e91292)) (q (w 0x7dc0c8858f0ef6 0x246a18ac3210962 0xcec63b81031a06 0x15b623c89c70642) (w 0x12e44c084dd02c9 0x18e2359c47d0c72 0xc5423e84870ada 0x8bc0c884b10642))) (q (q (w 0x2f520c8c1f70b26 0x1ea465e43159976 0x11841c58639076a 0x1b0c3b186f91d8e) (w 0x11f43278949150a 0xc543d381cd0c72 0x12e4203842d084e 0x12c611781910642)) (q (w 0x15b618a842d17b5 0x5943b084d7160d 0x18e421384710bde 0x252423c847d0c96) (w 0x8bc0c8856d150a 0x59619084b10982 0x163c58780690a59 0x253a258c2ab14b2)))) (q (q (q (w 0x73417982ef1336 0x18465e89ef05ee 0x37c23084bb00ce 0x252437c863908c6) (w 0x101c19084b1084e 0x35044f7452d8972 0x1ffc2f7c19b033e 0x118c2c780df0a5a)) (q (w 0x18e44a4847d0df2 0x12e4203842d084e 0x6440b284b11456 0x14b619081f7045e) (w 0x11f431c84270d65 0x13044a48a850c96 0x5940fb84b10a5a 0x164c190822f0322))) (q (q (w 0xfc1e9416583ee 0x15b46fc403f8a9a 0x15ac31c4191862a 0x2ef2117c47d1302) (w 0x2b043f3431589a2 0x332c56582131762 0x14b6094814b190a 0x1f722b6c23512bd)) (q (w 0x131c5ac87eb1aa2 0x133c6c446b38986 0x1f7c45d8aa902fe 0x192c35988991016) (w 0x1df44f489490df2 0x304c68d46b3950a 0x1d8c76386b30f4f 0x4a402481490c9e)))))) (q (q (q (q (q (w 0x27a42618d928d67 0x2a1420886f90e0e 0x1b044be89490efa 0x203419d870f0db2) (w 0x59419086b30e9a 0x27ba359c1f70b1e 0x5141908d311282 0x59435980c5017e)) (q (w 0x1ea619d897c8d67 0x2aa438380b30955 0x1f744a48657098e 0x1e9c32bc8bb112a) (w 0xc8416987a90292 0x121c23e81650252 0x195a3d3c6b30906 0x2fc063814508e2))) (q (q (w 0x59409482d30f4e 0x120c243847d08f2 0x26642f746578d66 0x2aa454280df0982) (w 0x5443ff87a908fa 0x4a41908657029e 0x164c52645ef82ca 0x1d3476187fa8caf)) (q (w 0x218c649888e8d67 0x31da3d3c88b1112 0x33142c981291826 0x7dc2c985ef02ca) (w 0x16841418d568bdf 0xfec1d8854d007e 0x195c7458b2d08da 0x34742e783610c42)))) (q (q (q (w 0x1740a482d10ee6 0x1454218833b00d6 0x2a9c5928397018e 0x7dc19082ab14fa) (w 0xa0e3b085ef02ca 0x734179899b0f09 0x37c6c789ef05ee 0x1740318289094a)) (q (w 0x1d843598e150092 0x1dfc37386f50252 0x24a47638b85150a 0x18e423e81cd0efa) (w 0x170c4a08f4880bb 0x31405f80c70b7e 0x164c31c876100ba 0x17bc0b281f70642))) (q (q (w 0x2ec41a2405d8506 0x18a4589864d10f6 0x49a19dc1cd0252 0xbcc7b4892d03c2) (w 0xc4c2c2816702c6 0x1db44f7862705ee 0x304c5268c651b1e 0x19c426089a302ae)) (q (w 0x2c140948629150a 0x308c19d81f7039a 0x17bc19081650506 0x1c74253416380ba) (w 0x18a4338856b08ea 0x7342f78c2300ba 0x164c0b184790506 0x3146b1405d83ee))))) (q (q (q (q (w 0x37c23e8b4282c7 0x54452584b30f52 0x1d840b2832114fa 0x29220f0c5ef00ba) (w 0x26543ff86d90d82 0x11f4094852d1a6a 0x195c66183728507 0x12d4203846301be)) (q (w 0x1304359806b0296 0x4a43be8a850dea 0x17414185e108fa 0x17bc19081f702ca) (w 0x7840e686390ec2 0x111c3d941e18642 0x40c1308a85090e 0x187c6be8dbb0b42))) (q (q (w 0x333c26084d9136a 0x67c035814b096a 0x31a46b28a7d134e 0xc840f08b05084e) (w 0x1d8402e816303ee 0x7dc2c981650bde 0x13d46a3405d9a5a 0x1ae44788831116)) (q (w 0xdfc12c82f71ca5 0x59615483510412 0x3ca20c8c4b10321 0x11ec4e141e1882a) (w 0x3b407986370f02 0x22cc41088c91932 0x23ec486804911da 0xa0c6ea8d1a8507)))) (q (q (q (w 0x1c844a4864b11b2 0x397443c428380ba 0x17414188428677 0x32341ea8dc08507) (w 0x163c481446d9192 0x101c14485af09ea 0x374c06f8c65149a 0x192c486872108da)) (q (w 0x1df44f489490dd2 0x16b2236c8fb1086 0x1b6c160828f0816 0x20840738b29062e) (w 0x1df44f488ed1166 0x25243258dd30126 0x11b428c8dd28817 0x210c0fb89490c96))) (q (q (w 0x210a141c28300ba 0x2524325833b172e 0x17446c82831086 0x12964c68b0c88db) (w 0x98c5b2858f1405 0x1934714877703da 0x168c42188ed0c52 0xa0c236819110f2)) (q (w 0xc8444881f705a6 0x6460fb859300ba 0x306c06f817902c9 0xd8c48884c51932) (w 0x1b0c74981911a52 0x210c31486950c9e 0xcec190805d1122 0x210c46c89490c96))))))) (q (q (q (q (q (q (w 0x24c0b2428380ba 0x23245a287c901f6 0x1b0c14181911a52 0x210c31486950c9e) (w 0x596190805d1122 0x98c2058c670c71 0x1ddc06f813b03da 0x24c64c817f1c52)) (q (w 0x2524325816510f2 0x644190889105a6 0xa0c02e890d1086 0x232474b87c882cb) (w 0x210a141cd2913ca 0x23641418879188e 0x17419088910322 0x25243748dc08507))) (q (q (w 0x36e219dc8fb1192 0xf5419d840b820a 0x594141842d097e 0x64402e88ef1086) (w 0xdfc59d834282cb 0x5920c8c6cb0d7a 0x11d20b2c1f70b26 0x177c6c34283806a)) (q (w 0xab421585c08677 0x129e1548b0e88db 0x12c600681511919 0x12d2259c10518cd) (w 0xe4c237451587c6 0xfcc5e34519872e 0x54425d452d8756 0xf241e2454d87c6)))) (q (q (q (w 0x6845578b468ad7 0x145454845cf8a06 0x177e27a87288a2b 0x2a422f7c1c712c1) (w 0x2a4232bc3ab0846 0x146463a46b38892 0x290c2dd46c19226 0x278a36cc60b14da)) (q (w 0x1c760dc81b30672 0x1ca647388ad0761 0xe641cb801518bd 0x36e05e80da8edb) (w 0x21220cec22b0339 0x18ac48547859462 0x241467688da8f57 0x1fee1f883e88fbf))) (q (q (w 0x24c4448db51091 0xbc0158474901b 0x237e3158908903f 0x246e42a80e50f7d) (w 0x1c044a0c13f0955 0x3d0c47a494f9246 0x4d44c5496790b2 0x23524cdc3d712fb)) (q (w 0x1c0458149c79c76 0x371a380c3d712ae 0xe9c27149e59c4e 0x2cbc25449e7874a) (w 0xf5c10986fd0aca 0x1ad639c86ff0d6a 0x2b624c5c3d71315 0x71c4d64a1b971e))))) (q (q (q (q (w 0x1104619875c935b 0x283458986cd1372 0x2c0a512c6290ef6 0x273c4ab8a3187fe) (w 0x1304314877b0ce2 0x2dba521ca65147b 0x29263bd8e291372 0x290c44189ed11b2)) (q (w 0x2502521ca650982 0x18b451e4a7396f2 0x1c0608eaa947b 0x7347928850955b) (w 0x164446885930642 0x2fdc6244aaf91a6 0xfdc14081890b42 0x138c3cb8ab387f2))) (q (q (w 0x2abc2c8876114d2 0x28f4316858f09ce 0x28c45d24a439486 0x18a43bd8671139e) (w 0x2df2518c8db067a 0x29945184aaf8a96 0x25ba55aca430982 0x33dc5184aad955a)) (q (w 0x2b365218ac98982 0x138c3d2cab30f49 0x16443b08a69160b 0x2ab43054b0d89ce) (w 0x112c22b85bd163e 0x2b345868595160a 0x139c4f38a43156a 0x269c5d14a43867a)))) (q (q (q (w 0x2ad621582b0955b 0xcf447f8f591315 0x2b3606087889317 0x352a582c09900dd) (w 0x37645224b0d8652 0x2c96317888c948b 0x3122252c4a50cd1 0x14a42dc4b2f87f2)) (q (w 0x2bec2dd4b358c0e 0x1cfc38484f30c9a 0x1cfe09f83d719da 0x16e42dd832d1569) (w 0x11ba57dcb1f0c16 0x28f446a4b1f966a 0x1eac4884a3d9486 0x28f4521890a8f57))) (q (q (w 0x290e1808b64947b 0x2c4259ac62d0711 0x2cd451e4b1188f2 0x271e4e388fe966b) (w 0x1d8459dcb8f160d 0x33a44494b43920a 0x28f459a84790982 0x2b2659a8ac8968b)) (q (w 0x2b2451887a51ead 0x2cd427384e3168a 0x1e962608a3d08a2 0x273c4078c290fcd) (w 0x28ec2d04a318ef6 0x11c406f804a9477 0x25243258a31080e 0x28f66ef888c9463)))))) (q (q (q (q (q (w 0x28c24aac3bf12a9 0x3b0c4694a3193b2 0x164c0e68da51462 0x2352564c9d90982) (w 0x28c62608ac91462 0x11c462f80c10b81 0x37c11789249593 0x250420384711592)) (q (w 0x192c54285910ec2 0x13043bd8949139e 0x2142117c9d9067a 0xbdc18181250206) (w 0x1e5c0c2803d06fe 0x18a454286cd199a 0x233c5c588d90982 0x27643d2822f1106))) (q (q (w 0x1d84564422f9462 0x101c2388aad0206 0x273c38d8f971282 0x130419e877b1292) (w 0x27643d284df09c2 0x8bc46a822f1462 0x12b41ff8da6845f 0x1dec4a489cf0c96)) (q (w 0x37c55f44df827e 0x253e06f894e9463 0x12ac2038a3108e1 0x28c609f877b139e) (w 0x2352556c3a516a5 0x8bc2608a310b1e 0xc3431f422f93b2 0x1a2608386889463)))) (q (q (q (w 0x25243838c290fd1 0x2cbc58281aa9593 0x63c19c8bf30b32 0x2a43cf41ab87f2) (w 0x11d408b81130673 0xca44b789cd0a52 0xdcc120823f0356 0x112c27283f90596)) (q (w 0x29b42a18b1f0856 0x1764303867d0ff6 0xcf43d2822f02ae 0x7340498daa8227) (w 0x29142dd82890b26 0x2ab42ec81130ec2 0x1e22089c7a5045e 0x1d8468685bb0856))) (q (q (w 0x44c5c58545190e 0x181c6ec867d067a 0x44e3d2822f0bb2 0x1764556858f1489) (w 0x18d444641578b2a 0x321c4a788d48357 0x101c0ab8b8b0a92 0x130408985951a1a)) (q (w 0x8bc2ec86071bb2 0x18c44a541138f4a 0x137c19e88d91e9a 0x18c439f8f4682af) (w 0xac4190863111b2 0x10ac2dd861306ce 0x7342c887610b72 0x1e94089833d0b26))))) (q (q (q (q (w 0x84c1a3422f8982 0x12ac384864d0f3a 0x13040ab4347827e 0x2b6455a8cc882af) (w 0xc840ab81cd0b32 0x8bc1b3833d13c2 0x16e20abc7a50226 0x16643b08cc9156a)) (q (w 0xdb45568156845f 0x350a0abc1130f4a 0x18c450144df8c62 0x236239fc33d0a53) (w 0x1dcc0ab47898c62 0x23544f08ac882af 0x2ab42ca8ad9080e 0xdb40ab84c10b1e))) (q (q (w 0x3e5a0abc7a50226 0x3d3c57d494f93c2 0x44c0ab85d914da 0x2c6a089c7a5067a) (w 0x55e260811313b2 0x240a55ac3890225 0x18c439f87ed1336 0x266e2608593156a)) (q (w 0x266c55ac9e11509 0x266e08984790982 0x266c3d2836d02ad 0x13042c78ab482af) (w 0x55e0ab811308f2 0x55c46c86310711 0x2a41a341578226 0x7341798965031e)))) (q (q (q (w 0xac430282410b26 0x2cb42158a3b06e6 0x16e414482c5080e 0x13042c88761139a) (w 0x17642478493067a 0x13941fc83f70f4a 0xac6089815708a2 0x13c21a3c6b50e29)) (q (w 0xd1c47f43898356 0x390c59c84aa868f 0x1bfc38f864d027e 0x3c1c25446058e2a) (w 0x1d842dc84071852 0x1bfc1a381cd0b32 0x11e415883890e2a 0x1e9408981570bb2))) (q (q (w 0x4d42ae42b18982 0x1fa409a898a868f 0x1d842f48d3a8abb 0xd9c11785990646) (w 0x1d82117c5d90a0a 0x8bc0e646b59c22 0x130415885050aba 0x8be0ab87a5067a)) (q (w 0xcf42c98f4d0399 0x264c278871f0ce2 0x235408984c108f2 0x23522aec22f0563) (w 0x8bc2ae86ff8a0a 0x1c22117c7a502ae 0xdb425488871bd6 0x238c20382f707ae)))))))) (q (q (q (q (q (q (w 0x2e2c46789a713c6 0x123c3d284c1045e 0xe22117c11302ae 0x176423c858f0c0a) (w 0xd1e1a387e88713 0x29ca2aec27b19b5 0x33433480cf139e 0x1fa43e28f7302ba)) (q (w 0xd1c32f813f11ca 0x1414135833d0b46 0x124c2ec845d0712 0x1e9411782b1019b) (w 0x1bfc08981570982 0x55c3d284c1019a 0x1ca2066c22f0226 0x8bc06684e10b1e))) (q (q (w 0x44c2288157091e 0xe8c27140cd8f4a 0x16e431180cf8742 0x3360668399072e) (w 0x274448886331125 0x222c40287d68227 0x29541418a4a82af 0x8be46f87aa82bb)) (q (w 0xa0e3f78a9f1209 0x12aa158ca1b1209 0x18bc44143479f0a 0x152c112438991b6) (w 0x2dc43f3460599fa 0x26b232fc4a907ae 0x71c3c646ff8126 0x27b451247298f36)))) (q (q (q (w 0x1eae4ae889e8f4b 0x203c202840715f9 0x120c5bc488787ae 0x238456f8902919f) (w 0x1b9c06f8887102a 0x1dfc64c8eb508f2 0x1c12443c093150a 0x1c162388475080e)) (q (w 0x41c52a48df88f2 0x203c439496583ba 0x203c443888a9317 0x2c1c20381131686) (w 0x13042c981cd0ec2 0x266e2c8876114d2 0x21ec31788651449 0x3342d188630982))) (q (q (w 0x3bd2317c99b0bda 0x238442c896700ae 0x2a2c2558c99102a 0x2b646198407101e) (w 0x26e436184790562 0x193c5428eb5139e 0x37c38242b18ef6 0x222c0498e6707ae)) (q (w 0x299454282b108f2 0x16444f384c1039a 0x2cb457c42b18b26 0xd7c007889e8957) (w 0x29f42558aaf02d6 0x138c1d682b10556 0x266c2c9862f189a 0x16443b08a6909ce))))) (q (q (q (q (w 0x236c26089ec8563 0x18be46c83891106 0x5fc07580f10cb5 0x192c0498ae71932) (w 0x22640ad81c71292 0xd7c7b549679016 0xaac53e84ab155e 0x164c41a896710a2)) (q (w 0x23441c4862f189a 0x16443b082b110d6 0x2cea158c4e7019a 0x18ac2c8876114d2) (w 0x1304439887b10f2 0x139c1588357019a 0x138c559878e8713 0x16443b08a6906ae))) (q (q (w 0xac427380cd0712 0xe241ab886a8713 0xac627382b1019a 0x242a1c4c1450341) (w 0x734089888d110e 0x44e15885990982 0x49a317c3d711fd 0xe2241ac3370076)) (q (w 0x18bc20243898292 0x365c0eb82ec910f 0x17c3cf49678556 0x3774100889f06a2) (w 0x151c536860f0b66 0x241202fc0cd10ea 0x8242e18d471752 0x1c5439c83510b7a)))) (q (q (q (w 0xecc44345b389e2 0x4240378477010a 0x16cc157895d0692 0x16ce27887150dc6) (w 0x16cc203862f1311 0x17c23c849309e6 0x5d40b58a650ff6 0xd6c287896702de)) (q (w 0xac4273887506be 0x166408984c1019a 0x16ce6f0879e80bf 0x1444f85b716e6) (w 0x5d41af816f00be 0xac4066887502d6 0x1b6202fc59909ce 0x16ca0baccdd0b6a))) (q (q (w 0x20d404c406580ca 0x341a8806f02ea 0x31343d5800f00ca 0x3b4c3d5406586be) (w 0x1961af8c4d00ca 0x2462b85470a71 0x5bc03280050782 0xeb40b5817306be)) (q (w 0x19643a8c4d07f2 0x1f1404cc0e51ba5 0x1c7c338817590b6 0x29940e685b389e2) (w 0x29f22dac49308f2 0x16d4255c2ab0956 0x29a4271887500ca 0x1304089859900be)))))) (q (q (w 0xac43fd84e7019a 0x21d202fc2b111aa 0x139c066805f06ae 0x13044c5405f8562) (w 0x3ad43d24065845e 0x168c260888d1686 0x1d8453482b1045e 0x334032835700be)) (w 0x2c1c20382b109ce 0x235402f876114d2 0x5f8562 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,98967590600848),(18,60452784991338113027678348),(19,106115154051119),(31,4888595568657619472939853511205009),(33,963872585039945786),(37,1288149350664855574),(38,1135026965348057115),(46,9150620989088540393593),(47,623996742166819349204303536322),(52,1094495120404078731),(53,896341737088760120866901590058),(56,85843621061817536644022282),(61,8707854107422429126795),(64,7564029863616033464461),(76,157233854144537),(77,1026919683100868776),(86,66524816007216),(102,1094496220117393467),(103,138553297944771),(109,954879131560116373),(110,977380085656101010),(153,13651113095330943262770),(171,70729244699812027976867904),(172,107214867234971),(174,601708380297284471357550477462),(175,1135026965750415424),(177,133605830647955),(178,9150620989089882620032),(182,1117012018358452376),(186,1288161447038353455),(193,70370489188366),(200,129361814882706616601763866),(205,873790146729820294),(206,8670843515787013144710),(207,873796743799586950),(208,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,16107700353),(214,873797843311214726),(221,9298280515572252205233),(225,13208413748962376736809),(226,117660227911766),(230,1425454),(231,10847144907794660253702),(232,10847144912192706764806),(239,616564265785070719723181252782),(240,284756435391235132836865458182),(241,55919534564749182701256838),(242,1035927981531652230),(245,9335110971468977643707),(251,9150666050926625734784),(268,10994520702001000833034),(269,2150183021712667094620374800023562),(270,10994736881380184383498),(274,75264118642582117221253288),(276,1058448728716075162),(278,837765199746654346),(279,138555110064257),(280,70729023428980979499384970),(286,9150404801458388541468),(292,869295894494912657),(301,1117019164378587264),(309,1925166),(311,869295894897696928),(314,9187518998431128805529),(321,104581381609606656260014171),(323,131957100691503),(325,14351864157160289263626),(333,11289668611578937106450),(334,11289920813158069854226),(335,282270278373146871828672757766),(344,623995230935757854622996947138),(345,1089973376620331187),(346,1089971177462849682),(347,1089973376486105234),(351,47189622319132746918350891294394654746),(355,1925264),(358,1090000867967975594),(359,14832279698),(367,11437499272096421175318),(371,576524531696156754),(373,9335169515515353694236),(394,68727597850653),(395,614054529363309102598229131288),(396,183632066568206),(399,8929093428670369226921),(400,136352395354240),(412,1080960678330728584),(413,1139544310817661106),(419,414381199000289302),(442,5111711971772808855189187672096916),(446,1441220604597829680),(450,4722776358269995270214),(452,1022419930287661190),(462,220458792943682),(477,1765467134794194950),(481,14564253847),(482,126457260597382),(483,9150553451042148909206),(488,1049431081818857606),(494,1558304301049856011),(495,1486246157188947978),(500,128657491853515),(501,73148720008353628869181578),(502,128656552321162),(503,869295894763348113),(516,9003105606939157668054),(517,73450656243292862095245459),(524,12470404365078758055954),(525,12470512451469814947858),(526,12470512453668838203410),(535,1089990970954121427),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(545,562998336295469085),(547,532528),(551,5111783787408652625982233968566452),(554,9150639008432972570679),(556,211692274780913678),(557,9335146994218279608473),(565,916151800548492188690220367922),(566,1094498968694874259),(569,968389381894357081),(576,113643749955257344492765209),(580,36271464338121268625162264),(582,9298280542513911234761),(590,136354006220952),(591,819754099772031030),(594,1292666692107460667),(595,626468388938756412872705859722),(597,75264598406563866084860087),(600,8929210537655118815371),(601,8486488680434569994374),(623,1116991675178483841),(627,138553297944732),(628,1094495120471548054),(635,194620672491619),(636,767614100285683728870908674075),(637,194621209395299),(638,9335174031210683621558),(639,73450729886136926427529384),(640,16242229475),(641,16242262243),(642,139104932995265),(647,124806650757288),(650,1053963273782313099),(652,14497276099),(654,1094498968963309715),(659,76473745663680668939780263),(660,9150639005139001679915),(662,8929291605748087439565),(667,1035937327380496551),(671,197919140266024),(672,197920146923560),(678,990912328303599755),(680,1117024664621465800),(681,1080992019110232232),(682,9150670557825929183400),(684,1139536062601035915),(686,1121502421430042769),(692,9335174031210683580598),(693,128108541304966),(694,2312442299146564760276648040136722),(696,8670992143371883397274),(700,4021867618219438964770),(701,200119438647340),(709,9335151511563212128460),(710,1135037413930541228),(723,114852675792885822756905011),(729,72542264476338099038388271),(741,599232500034115663481835536518),(743,70730536237648054674604166),(745,36272091640008663909163026),(746,133606837731506),(747,921139219441970303187357696050),(749,1121529913046376658),(751,35063092001903540909523014),(752,1139544311555612853),(755,9335169527061367455956),(756,76473745663672971553079447),(757,1135043461982617780),(759,93696215596106098189680687),(770,616566985831226315848868618414),(774,1121523865061097589),(778,2268364313928764102659209483786189091001734963285124137044),(788,3539072),(795,14351864145614343323654),(796,117660630597718),(797,14499438098204019736582),(798,14647012050793696149510),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,3449143),(804,396364600662237198),(805,3514655),(806,3547451),(807,3383424),(809,1135043460169924701),(811,1094503367077224661),(813,1825580289944514897476308764278790),(814,3350811),(815,104580717175522187203534930),(816,3416349),(817,3514653),(818,238052857880624),(819,3383583),(823,216198623455821838),(824,3547423),(825,14499591230488700059682),(826,14647165183078376472610),(827,14794739135668052885538),(828,981886983817609243),(829,13097638680886774136866),(830,1139547611231617208),(831,3186983),(833,819738705199775883),(834,3350823),(835,3186987),(836,972895730502393991),(838,4722659243236857823246),(841,1508763056686776390),(842,3547439),(844,30225064172451068622733346),(846,3186995),(849,3350835),(850,3383607),(851,19940752678828459972228400124432670767),(852,16624574905800796888285198),(853,117659959230487),(855,3547447),(856,783706608773414958),(857,8634067138825179275468),(858,75264635336085756714516649),(859,3947868971642804027406),(861,8633913996085943459883),(863,132504036917312),(864,601708682971479263127449272524),(866,53199119357155448965939336),(868,4722659243236857790478),(870,3547457),(871,218259769688130),(872,30226244840626380884492294),(873,3318099),(874,3318109),(875,222657816199234),(877,224307083640898),(878,110025605586145804856934443),(882,8929260079443331440723),(883,3481935),(884,3514703),(885,3187027),(887,1035926881885814886),(889,70372435369998),(890,3449175),(891,34760602292582301121052759),(892,3514711),(894,1414189110826254383),(895,576517380843626538),(896,481935743770910734),(897,3039579),(898,65289927034732198289293326),(899,3514715),(902,37480390175752495332605980),(903,1089951383434608754),(905,131951194357894),(907,68915671624569631903293579),(908,4722911482202406191160),(909,3514721),(910,1121522214183026840),(912,1116972981198831736),(913,208915598835803),(915,3383655),(916,1035927979517403175),(917,157233853972505),(918,2941056),(925,2973999),(927,9150638998538911440939),(933,12282405030),(934,1053922586415644778),(935,157234122432534),(936,287236849347309189185243791398),(937,287236849716500806075570077743),(942,4427745561524495204404),(944,15705358563),(946,106115154428032),(947,3449191),(949,1859759),(950,133603750527158),(952,576529479565533272),(953,16645005533),(955,8590467120),(956,131954348875944),(957,3408000),(958,3440768),(959,3473536),(960,4722884453457749278807),(961,481917599077490726),(962,9150449851754151936057),(964,136354072633434),(965,76473745663680668939780273),(969,8929066404873044705419),(979,7342831510231565632045059540516911),(980,74960485190070318719352918),(982,626472924476876542457144828104),(987,106115020226720),(999,1558304301049856026),(1000,8966104026352293486731),(1007,104581381609640741120475162),(1016,19194404878),(1017,963856092365529116),(1019,819735405792378934),(1023,864771402066083904),(1024,128103306305670),(1025,1558304301049856059),(1026,576519582350270493),(1028,963869287847886934),(1030,69520318997255801788555286),(1031,576519582350270546),(1033,9335174029561080512725),(1035,299613227610234528381664591906),(1037,70377133736028),(1039,118761685377159),(1041,1094502817254269082),(1043,1135006073687965820),(1044,9187564044322335940742),(1045,576524531696156722),(1046,1121523865061171369),(1048,9187564043225643098295),(1051,1540278906819895321),(1053,5132066196407620016681475903127746),(1054,626472924218563573681246240962),(1055,252231819058159630),(1058,9335174027911947329752),(1076,963872582959571002),(1091,12323506033797517328398),(1102,8120926233),(1103,8633918497494601515146),(1104,1053958323832209555),(1127,36574212351400235089158162),(1135,64985297241889630476386318),(1145,55616380669045303061651592),(1161,1094495120471548102),(1162,196819561537571),(1163,2629919),(1164,66196252509633430609363084),(1165,125906296438807),(1166,136354877939814),(1167,8929061902373466005673),(1168,136355549216857),(1169,157236270161942),(1170,10552654622728702066710),(1171,2941215),(1172,3449209),(1173,3088705),(1174,8412692696941886718105),(1175,3383599),(1176,1819518574713471015),(1177,576527280542253112),(1178,9298280542513239957673),(1179,1711436585663037469),(1180,30226244840636278234218530),(1181,3481959),(1182,4722884455657577693222),(1183,576527279736946744),(1184,1558296054712647739),(1185,11142297321521979711530),(1186,828762948495417479),(1187,131956026343517),(1188,3506304),(1189,2351232),(1190,1292559484488859662),(1191,1585403424383631452),(1192,9187568552321285021865),(1193,108205613165563492789141574),(1194,8412683683695116361863),(1195,157236270161934),(1196,1080956830509482038),(1197,11142315338119512449038),(1198,8965991420966902775942),(1199,282280554095039643588122443794),(1200,11437526296992653131814),(1201,8929264569304701395113),(1202,8966158069546815512711),(1204,12282405014),(1205,539769060099315557196938428422),(1206,157233853964302),(1207,837771247731761298),(1208,4722659249284775821338),(1209,4611978784842518511658),(1210,1121523864993988761),(1211,1139547611231568050),(1212,21542125582),(1213,1121530463808848073),(1214,3394610777814538207261),(1215,55314591967526261657600136),(1216,7748497304351115518041),(1217,1085473625417785504),(1218,105563317870616),(1219,707150362641645626),(1220,4722780864069048614986),(1222,3416379),(1223,599232499111769452597506064552),(1224,105565599572026),(1225,119859653386330),(1226,1134987379708313724),(1227,3481903),(1228,14765744323),(1230,172635338530842),(1231,1292563332980850710),(1232,1292563883072208918),(1233,16980418780),(1234,2810143),(1236,252231819058167830),(1237,1058466873409495179),(1238,4722830383870988599310),(1239,4722830383871055749134),(1240,9150548936445525671993),(1241,1040432131183337622),(1242,9335079443522806939842),(1243,1117010367546597430),(1244,3416445),(1245,1121530462063755417),(1246,133606032556210),(1247,1121496924475826326),(1248,16309330098),(1249,213311967363138),(1250,50583440990256),(1251,12766227891575069573179),(1252,26391433494550),(1253,14430003350),(1254,1139547611231699122),(1255,3416411),(1257,1135044010932404326),(1258,1139547611231748312),(1259,2744607),(1260,16644571265),(1261,136351656714294),(1262,1035930179346415643),(1263,8590114830),(1264,16644964481),(1265,16711983288),(1266,576496490122526745),(1267,138553297944777),(1268,3449203),(1269,1135037413930401964),(1270,576529479901085761),(1271,8590467128),(1272,2028404384168011861222355525255174),(1273,2170465435547780508135207559380998),(1274,113643749955256794804297784),(1275,3416435),(1276,11142315338119445266446),(1277,13651153631026661179442),(1278,11437765008663691845682),(1279,1116976274834137143),(1280,4575283451229607624738),(1281,9150639005139001606187),(1282,576511335945879578),(1283,13208332681418425950255),(1284,1418704259755442268),(1285,8412701696994047139994),(1286,8389558363),(1287,1139544862318485724),(1288,1116999922856960055),(1289,76472970792326687528386754),(1290,990912328639144083),(1291,3481963),(1292,139104060407989),(1294,1414193508872806426),(1295,3416427),(1296,837753101695549498),(1297,623997044361407791257462669479),(1299,35063092006408789468790858),(1300,576519580135342127),(1301,14698438810),(1302,73753441131996094210474075),(1303,108208048306936699987705926),(1304,960678044181140015910979174434),(1305,1094495120404332698),(1306,118211594215559),(1307,8412710712439907877058),(1308,1103501219409182857),(1310,136355549544577),(1311,8634112159971199967296),(1312,1139547610493149365),(1313,52174511276860419380520079875125870617),(1314,9187577558973267247304),(1315,1914056233065988110),(1316,9187451396604002271297),(1317,73450729886136376067539078),(1318,8486326530506415587462),(1319,58829979377693),(1320,9298280542513307254996),(1321,69955552220664109067963232467118645286),(1322,1094477526070509718),(1323,7261870236196289693586831184281622),(1324,1094477526070542490),(1325,106115221528736),(1326,132506990739505),(1327,139104060383445),(1328,136355549724761),(1329,1121530462131003561),(1330,16913006721),(1331,1139539913039519898),(1332,133605831188693),(1333,1094498968963555482),(1334,136905573990569),(1335,118211594494102),(1336,8154384215269987958920),(1338,576510785988304918),(1339,1026926829188128907),(1340,120410617782426),(1341,157236001456153),(1342,1094498968359362743),(1343,75264524430413293931511944),(1344,32438747480093),(1345,563016481593032760),(1346,8590688344),(1347,1040449725516931207),(1348,157236001693743),(1349,68725584314442),(1350,30226503176130747173060614),(1351,157783878352922),(1352,1053963273782313164),(1353,252231819058135054),(1354,175930249584696),(1355,172627285393437),(1356,7505387856700126030729720984199195),(1357,109412682498185),(1358,30226503189645944101617670),(1359,1558304301117038621),(1360,1558314197728321562),(1361,4722780864069048614938),(1362,8590319642),(1363,1099011914909311159),(1364,8590147606),(1365,203417369329699),(1366,121510666248348),(1367,1121528812863414441),(1368,623997044361407791257462661287),(1371,1540287703315832914),(1372,9597616150),(1373,576509136654090262),(1374,576517383058546710),(1375,70374851567638),(1376,70377133506589),(1377,856689267492560266756656152582),(1378,576529479565672540),(1379,5050884557557899726109563908374667),(1381,70372703944730),(1382,102266997989527),(1383,1116992773347090489),(1384,576491542320398358),(1385,118761685926023),(1386,1121530462130856089),(1387,2028404386283927211470834052063238),(1388,8486475169637500256450),(1389,8486470663288422678617),(1390,8486331036855090684078),(1392,1121529912375042229),(1393,157236001693722),(1394,37481017459632091190280244),(1396,123623216985055448724119566),(1397,1094498966614499475),(1398,599232500034174211926862971030),(1399,626468692609219500911581560987),(1400,1396163716999209010),(1401,1121530463808970968),(1402,1121502422369616022),(1403,1139547611231781084),(1407,1080992019110232231),(1408,136897587011649),(1409,1558296054712582203),(1411,9298276039463033012434),(1412,599232500181689616621871988886),(1413,108816532174561988607492166),(1414,1121514516997619865),(1415,76473192009122789901680778),(1416,14563647580),(1417,8389353560),(1418,19194372122),(1419,166029477404710),(1420,986403780672577675),(1421,14563672156),(1422,70372704010266),(1424,8389140528),(1425,1288079527045947421),(1426,131954281291901),(1427,40686628061198),(1428,123623216985055448723996682),(1429,1558314197728321565),(1430,119861331779735),(1432,70373106712624),(1433,12507189738243388162054),(1435,73148646149317537614151818),(1438,626472924476817990714052501698),(1439,1630362445917470791),(1440,968376736571383955),(1444,118761685434439),(1445,1135041812513890484),(1446,101713416527937),(1447,76171514204269013099806900),(1450,101167351095319),(1451,1666466560019808338),(1453,13318846477486608433158),(1454,31738066351063605577056290),(1455,157236001693710),(1456,1540279456910983183),(1457,16616688715104353277841031299877453839),(1458,6368958896100904042723409526079528),(1460,120960976576587),(1461,157240565358647),(1462,118207567044691),(1463,114857140314786375599358009),(1464,1558314196654506013),(1465,118211594018951),(1466,846853145309220565352855535686),(1467,138554908754132),(1468,4206308056053152636946),(1469,1612345848116297803),(1470,1121523865061089449),(1471,1026942225639629000),(1472,1121523315305275561),(1473,116006866083914),(1475,113652309276035493841911896),(1476,8966176086144348250251),(1477,9335079443521531822237),(1478,1585337445967921181),(1481,1094493471136735379),(1482,9335169527061367455961),(1484,1558295504352788539),(1485,132506989699121),(1486,8929206035155875692742),(1487,15089733908562725429258),(1488,14942159963120948363279),(1491,1139544311555875029),(1493,1378133375638200343),(1494,136354006221005),(1495,916177787583101432530488442964),(1496,9298212957725321977899),(1497,19193749530),(1498,1085473625417654417),(1499,1094495670428688586),(1500,7564079388915934544008),(1501,1288079527045980215),(1502,68727597850716),(1503,1441220608355999797),(1504,1040450275608019079),(1505,8929066404872709161106),(1506,1396214294534086678),(1508,1540347076943732806),(1510,73148646126798443791212718),(1511,118761684885527),(1512,1666466566462398514),(1513,14351864159359312551942),(1515,120960977158219),(1516,9335169527061703000269),(1518,73148646153823890047664332),(1519,1094477526137757862),(1520,175934276632641),(1521,8412710713539151020189),(1522,1139544862318362829),(1523,8929061901822569136274),(1524,1121523315238314134),(1526,1540294300318351379),(1527,9187505488733838868674),(1528,134156727894211),(1530,9187505488733100589209),(1531,1121502421899804825),(1532,1116998823010697336),(1533,1117020815256895700),(1534,1121523865061171353),(1536,1094495670428213395),(1538,102266796662930),(1539,1094477525197996179),(1540,1338782651207984607975840436797446),(1541,13355924648406880313355),(1542,626472924476854024459007885506),(1543,1085497268139040913),(1544,1089977225246474354),(1546,1089990971155439762),(1547,1121530463137489065),(1548,1121529911972421813),(1550,12618090910408166268950),(1551,8486484144393913065499),(1552,1892398),(1554,69521167552047272040751238),(1555,1139547609419415733),(1556,12765561280206010277917),(1557,116009685147786),(1559,15089733922307694616582),(1560,29922832695026112912244742),(1561,14020966716625669070901),(1562,117269494144196338226946082),(1563,14942272563556993163270),(1564,1441222253865246745),(1565,122105197422654854925770786),(1566,102816485294234),(1567,106114214731921),(1568,133605831155925),(1569,981904030141407378),(1570,120960977551507),(1572,8596975459854200217740),(1573,601707171482019217629267410998),(1574,1121529913046163637),(1575,9335047916675678175425),(1576,869296444452053046),(1577,157236269916174),(1578,76472970792326687394119834),(1580,8412701705241055789210),(1581,6899906535768877908119),(1582,873796744135131270),(1583,8966135548799832473746),(1584,14020102025498824892461),(1585,9150679553479170785427),(1586,1035946125889290374),(1588,1094498968963571890),(1589,1094498968963571893),(1590,73450582456316567458594962),(1591,562985691509047338),(1592,1040432681274695830),(1593,73147133372170714242826386),(1595,599232499111764944048062873734),(1596,2089335797133173826439968242941962),(1597,13651113095330943262802),(1598,15369437304),(1599,1878064824006098994),(1600,576487143736950822),(1601,11437499272096421175334),(1602,1974318),(1603,128107534688406),(1604,16443654365),(1605,69823878784448976383066262),(1607,1089992620221554834),(1608,123323642009937538569273382),(1610,8634058074443668545626),(1611,9335174031210079281335),(1612,8590319638),(1613,70372435550233),(1614,990912328102273203),(1615,770141377353924622),(1617,599232499111769452597506089134),(1618,8855400982331596677134),(1619,7563957791726800871560),(1620,131953878859803),(1621,1121530463204548777),(1622,12323506031598225670158),(1623,163425616307353245215308726278),(1624,1089970077414260850),(1625,8412584591307564245127),(1626,564559297937638673671957897362),(1627,837768498281513018),(1628,864790096045736000),(1630,1035945574924869696),(1631,995415378779332754),(1632,139104597278893),(1635,138553096110173),(1636,1099011912761753775),(1640,8966153565944704819334),(1642,1053962723422060682),(1643,1974499),(1644,8486321992267675230262),(1645,1121502421899878560),(1646,7969961829223346929810),(1647,9187577558973266985127),(1649,1139543212648267957),(1650,1121528814205739184),(1651,914332989407846546),(1652,6174736449),(1653,1085497268139139241),(1654,1558304301117038618),(1655,990912328639144093),(1656,599232500292505206097327055048),(1657,21475369016),(1658,13355929156955920621615),(1659,16913465473),(1660,1121502422369714342),(1661,35737819283481),(1662,1121523865061171383),(1663,136353804386393),(1664,1135035757280059467),(1666,6494042137350181486614),(1667,9150548929847785488473),(1668,1103483076057931942),(1669,6752183951195412414550),(1670,8597218685024632193218),(1671,8929061902373466046630),(1672,1121514518809747640),(1673,1117010367815032890),(1674,8892199938323725557814),(1675,7121262966551994310710),(1676,616555801939071663091001532552),(1677,73148498570861897797746822),(1678,9298276039463032750258),(1679,175930249584688),(1680,73146875099735434166681735),(1681,102265051635847),(1682,120406858768467),(1683,13208386729564038815782),(1685,13208337187767973240879),(1687,1035946121862627411),(1689,1135033558256771143),(1691,101167351849095),(1692,75264635363083714307678375),(1694,1099011915244781735),(1699,1630361895557619754),(1701,968375087236792473),(1702,76171477315281164759933111),(1703,8929174493463661822102),(1705,13651113095330339184727),(1706,132506990280809),(1708,8412557571359201657000),(1709,8412526040113757872262),(1710,1135041812513841332),(1711,1135040163111444597),(1712,9150404784419448447030),(1714,1099011914909573335),(1715,1094495120471548039),(1716,15089733908563463725062),(1717,123615100178949695544115210),(1718,990912328102273181),(1719,1932092074401251350),(1720,1058466323049701515),(1722,68915671624569631903293594),(1723,842270998262898835),(1724,1094477526137757831),(1725,68915671629080378624761991),(1726,8412710711340798935190),(1727,9298262511619103187123),(1728,120410617364555),(1729,968375087236792467),(1730,69823878640316744065187990),(1733,1139531116342124698),(1734,104580717454782197068726298),(1736,9298280542513306992820),(1738,9187577554575019221164),(1739,1121521114201645228),(1740,70373710807054),(1741,616567892008974100318041473176),(1743,1053941280395296874),(1744,1026919682631098536),(1747,1288149350664855566),(1748,287236849716500806075570118703),(1749,70730203930465924903460878),(1750,1139547611231748280),(1751,481935743770910742),(1752,837755298705260571),(1753,963872585039691799),(1755,9150620988537844391975),(1756,8966144560948835467414),(1759,183623408468015),(1760,1504258906229653551),(1761,1396163716999208998),(1762,1288061932712206361),(1764,11437247068317056942099),(1765,11142099159290017587238),(1767,1121523315305357481),(1768,134703060787329),(1769,19193520150),(1771,950361788171845811),(1772,16711983320),(1773,747786514375139103323181146126),(1774,8855301948225745174700),(1778,138555110088899),(1779,1099011913835569335),(1780,124806113878154),(1781,29058670648),(1782,1824026575273435202),(1783,175929981149209),(1784,1837537374155546690),(1785,828762947891437703),(1787,7896048723000072126550),(1788,1094495670428459155),(1789,1914089222441812010),(1791,8892294512816187121750),(1792,12470512453119216607250),(1794,1121530463808970936),(1795,8389140536),(1798,14362730582),(1800,75264635322574957832405161),(1801,2028461338780137905954537292816390),(1802,8966135553199758000274),(1803,963876434404941910),(1804,64684652625860011387723862),(1805,166029410254886),(1807,792729753094307879),(1808,1121529912375124149),(1810,2028401909799496433888709266702370),(1812,532536),(1813,117660629778488),(1815,576523978181894170),(1816,1089998668676251814),(1818,157233853874183),(1819,59485386955573298366970991795922845730),(1822,108816532174561988472799270),(1823,12416188481),(1824,1515585),(1831,626472924366146514227314466984),(1832,65289410679054060817121425),(1835,1121523314298642585),(1836,576519582752784426),(1837,4722884455657577725994),(1839,2028404388097315963414624241598479),(1842,9187527987488173162550),(1844,136904835408016),(1845,42041886280970014250817021570335572137),(1846,247614909666593205572736204806),(1848,100065222516759),(1849,16912613505),(1852,9187577548526832779416),(1854,68916594038347704447410317),(1856,157236001628185),(1858,1139547609419391129),(1859,76473745663672971553325268),(1862,1288161447037820942),(1863,1121496924475826199),(1864,8892357563211104788625),(1868,15369650290),(1869,1966275),(1870,136905573605465),(1871,7158165463545855164550),(1872,8412544060560386654376),(1873,10134487087),(1874,138553096011869),(1875,131956026343451),(1876,13466420430076284846086),(1878,8120705079),(1880,68916815340722098231640220),(1881,1837523629790216221),(1882,1053962168162811971),(1883,117660630130774),(1885,576511335945920571),(1886,1837523629521952834),(1887,98414881103898),(1889,576519580135317530),(1890,562999985562935343),(1891,1693423836756484184),(1892,6491118844266153752437046743785486),(1893,21475369008),(1894,1121528813870317752),(1895,981902378725490711),(1896,247615514018822548445670227974),(1901,963873135870058582),(1902,1288129558650478606),(1904,1135007167763120182),(1905,837769592356388891),(1906,55617266144289887205113992),(1909,9187564034427402395801),(1910,1121528812796190873),(1911,118477903405421912725274630),(1912,68727597654081),(1913,166029410197518),(1915,1094492919233421465),(1916,65288783476248604570755222),(1917,4496506894),(1918,623997043402050974995499638963),(1919,235851351547918),(1922,55616823422429918951276689),(1924,8154384206473894936712),(1926,1121529912375025817),(1927,1612345298024849446),(1929,1117024653345759287),(1931,131953476337832),(1932,1080910093547307048),(1933,1135035763588415581),(1934,9003105606937009922230),(1936,9335174031211085889705),(1937,1360145915297783846),(1939,1121529913448792245),(1945,1837523629790421058),(1948,70375925571613),(1951,131954348662937),(1952,108203104088588605979025455),(1954,157234122432526),(1955,1053948423999258730),(1960,9335174025712857014465),(1961,133605830860978),(1963,16913399937),(1964,1080992565912002603),(1966,532378296750379157181982376025),(1971,157240296693789),(1973,981883686357368922),(1974,131956831084615),(1978,1117012566838542363),(1985,138554572505181),(1989,131955757875289),(1990,1121502421430018193),(1996,1085473625350676640),(1999,481935743770640398),(2005,981890832914423898),(2006,626472924476817994559859818664),(2008,626472924476808980763803721880),(2014,9298276039463033053394),(2018,23689814038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576540 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2232032cb251215 0x1944858b1b1492 0xd5c26082b100be 0xac427380cd10ea) (w 0x2b62032c59700bf 0x21d2089c44b08a2 0x16d606682b18b1e 0xc0c52945b780be)) (q (w 0x1b662c7805e8c5f 0xd441ad856f1a39 0x27f447b46e382d6 0xa243be86471e26) (w 0x223467b885b0dc6 0x17c2ca85b709ce 0x16dc1ab80650db2 0x1b8c273406589ce))) (q (q (w 0x379a36cc2ab00be 0x192371c44b08ae 0x242a032c5b70db2 0x299452285c31036) (w 0x23dc0e3885a8db3 0x11e424985b28e73 0x73453284c10db2 0x2b642d88a448b67)) (q (w 0x1942c785b28db3 0x17c4f385950b2e 0x23dc37f885a8b67 0x16cc1ab85b68f4b) (w 0x29b46cd45b389ce 0x115e22584571832 0x2e4c083819d0ae5 0x29620cec15d0db2)))) (q (q (q (w 0x674255856f02d6 0xfc41fb89e709ce 0x1b8c271858f0b2e 0x17c03285950b66) (w 0x18b4013405f8b6e 0x2dc46784f080cb 0x252438a870719da 0x117443c880f0c9e)) (q (w 0x2644439886d0982 0x21cc3b08a2c82d7 0x1c7c1808dea833b 0x11e424984f10f62) (w 0x2bcc43a44ab8982 0x264443188470956 0x5ac2ec819d0bb2 0x17c2d184c11322))) (q (q (w 0x1f520b5c0cd10d6 0x18c4439886b1e72 0x5ac1b680cd10f2 0x141443a419d80be) (w 0x674066805f0957 0x21d20b5c5b502d6 0x26846e9419d8b22 0x55e0ab888289c7)) (q (w 0x240a2b7c6331009 0x1fa22d9c7ed100a 0x23fc3bd89cf153e 0x16442dbc8d513b2) (w 0x164442d46d98982 0x1fee6aa862e8f57 0x203c542840715b5 0x2c424186d0900b))))) (q (q (q (q (w 0xb8427880910116 0x1a9438d825712c2 0xe0c36186cb125e 0x2162352c303038e) (w 0x19aa40dc851100a 0x1a9462982610ff6 0x1f9c47a8093038e 0x16cc402881511c2)) (q (w 0x1b1c1bf45b39d6a 0x168429d862f0d8f 0xc0c0e386a504c2 0x233440588d911a2) (w 0x3ad440d81570b66 0x2ab44ec8593039a 0x2e9c27283f70982 0x16dc02f86d90ec2))) (q (q (w 0x39427141578982 0xa440f8a708b67 0x37c58d8475078a 0x1e7c363864705c2) (w 0xc0c0e386a504c2 0x239440c88ab11ee 0x2ab44ec84c11212 0x13940e6858f10b6)) (q (w 0x55c2ca81130b2e 0x163c44645b7955a 0x16ca0abc1570b6e 0xd8c0ab45b3838e) (w 0x5ac1ac805f02d6 0x7ec3c5415780be 0x31241008dac8b6f 0x18be2db879f0152)))) (q (q (q (w 0xfe4249809b031e 0x13945228361075a 0x1d846648ba7189a 0x17640b585930b32) (w 0x1a9602f8157155a 0x36b222bc45108ad 0x273404d854b19d6 0xce2363c5910ec2)) (q (w 0x151c6d68ddd0402 0xd7478b46d9831e 0x1b642cd478b86c2 0xd841fc86c70f16) (w 0x115c272862506ba 0x17c0ab816b0e3a 0x143c7d644578d4a 0x29b419783610d4b))) (q (q (w 0x115c2498dd90cfa 0x17c0ab85d902d6 0x63c2c7862e88af 0xfe42878a6d0926) (w 0x44c272835d06c2 0x16542ec816b155a 0x17c0ab84570ad2 0xd8c02f816b06b2)) (q (w 0x21e20abc05f02d6 0x218c3ea88730ade 0x5ae066886b0982 0x115e344859100b9) (w 0x18cc22b84911441 0x2e2c43a887910c6 0x334260886f02d6 0x2a9a0b5c15700be)))))) (q (q (q (q (q (w 0x15be66b84578ee6 0x804192818f0671 0x34f40078bdf03f6 0x1ea4311835d06c2) (w 0xaac02f845d12ca 0x1b8c27283f9075a 0x8060ab816b0ade 0x5ac100876108ad)) (q (w 0x14cc632420182ae 0x10ac07d846d0b9e 0x804003800d18c6 0x17c0b5836302ae) (w 0x80606682b102d7 0x12840ae810703ed 0x24525415d947a 0x40c77b8d4b064a))) (q (q (w 0x13941d6859702ba 0x1b8c1558aad0b2a 0x5ac02f858f06c2 0x8041b181570402) (w 0x18c4190415d80be 0x55c0ae887902d7 0x17c0ae8359019a 0x166452781cc82bb)) (q (w 0x80606687d510d6 0x11e43668be10cf9 0x101c25489890e12 0x130410087610b72) (w 0x21cc1eb88630bb2 0x17c0ae899110d6 0xb944e64201819a 0x181c2a28c870ec2)))) (q (q (q (w 0x13845c58bef0cfa 0x5742ec81570402 0x16d4066886f00be 0xac659682ee8403) (w 0x379c1b08d970cfa 0xce62ec8c970556 0x57419c84ab0401 0x17e066805f02ae)) (q (w 0x2b4449980df08e5 0xe4c43f8a110c66 0x4400a8a7d0fee 0x170c2e082890016) (w 0x22d41cc83970b72 0x33c2dc85d9189e 0xe5c1d183a110ce 0x17e066805f0732))) (q (q (w 0xbd417b828912e1 0xbba067c1db18e2 0x141448741578596 0x20b20aec62d120e) (w 0x152c1998b4f0a96 0x2fc2100c5050362 0x16141d883398732 0xe664d18af70bb2)) (q (w 0x1aa2158c2b10b7d 0x25ec1cc43a1838e 0x1a4c20243ad8bb2 0x273c5954457876a) (w 0x5660ac8a2a88db 0x11ce0be89231b61 0x35ec08583530025 0x278c6ac82ef19f2))))) (q (q (q (q (w 0x4e191835512a2 0x182a250c4850db5 0x1ea272c31d1a12 0x8cc658407b8b12) (w 0x54462d825e8adf 0x38432145b5844e 0x173e0a68d748b7f 0x1b42317c94d0301)) (q (w 0x190a349c43b016e 0x954057802100aa 0x24bc6e9817f04ae 0x309212ac0930cce) (w 0x1a5476446a9800e 0x2bfc17946c78d9a 0xca423a860f0792 0xcac65846d98926))) (q (q (w 0x46c05446e38662 0x1c7603f870982ee 0x27ba023c3cf008d 0x57448646338c66) (w 0xaa46bb415d8c62 0x53c0618cd48f53 0x16bc38184ae8fab 0x1fee02e88908e07)) (q (w 0x17a62f48b3d0cf9 0x12ba402c70719d9 0x13d4481481b8822 0x20b6754857a903f) (w 0x212241ac6351971 0x2224445888f0d4e 0x1a9e31a888510fa 0x6e40d981b71069)))) (q (q (q (w 0x21fe31a887e916b 0x29941ae83611069 0x22224b3c54b129b 0xb2c6d049718c6a) (w 0x18d44be87d692f7 0x262631a888a92fb 0x21223d3c6350f4d 0xa5443a498b8c6a)) (q (w 0x374419786109337 0x269e31a888e9343 0x1a9c193831d1069 0x4d440287408d4f) (w 0x138431a87d700d6 0x27645328bef019a 0x13044c9887f116a 0x1c0a035c9890426))) (q (q (w 0x15ea066c4170532 0x83c41644178e8a 0x18d44424217842e 0x3360a080cc8e07) (w 0x2d6a0a0c6350fad 0x740c9838f082a 0x94c2308b0b0116 0x1a5437a876712b6)) (q (w 0x84c3d387430e7a 0xcf438189d90bda 0xed44c489a709ea 0x1764204473d92e2) (w 0x29944c986f7134e 0x102675b89d908f2 0x187e2ec861f17b9 0x32441a832712dd))))))) (q (q (q (q (q (q (w 0x29944e685b90586 0xbdc35382c393b2 0x16444ec85ed0c12 0x164c0e68cd70b1e) (w 0x2f72353c9910356 0x29940d5858f0c4a 0x1abc4fe898a8c4b 0xa2420384610df6)) (q (w 0x18944e685b9154e 0x187c30486a705ee 0x276423c8a650b0e 0xed42c98cd70b1e) (w 0x6ac2c889711d6e 0x2764655894c8c3f 0x17643118bdc8c4b 0x163c4ec8a650c4a))) (q (q (w 0x90435346f78356 0x264439e85d90df7 0x187c2d082610dee 0xf342478eb70812) (w 0x11e453283a5074e 0x16444b88cd713b2 0x164c0e6858f1312 0x1674353461f8356)) (q (w 0x29944da86271982 0x167643f88b50356 0x10245f7806b17c9 0x22d44ec8a650b3a) (w 0x16444b88cd710fe 0x164c0e6858f1312 0x262a035c9910356 0x1d4c2d0828915ba)))) (q (q (q (w 0xec44d385851b52 0x178c2ec85ff0c06 0x29944c8806b0b86 0x25c443f88b513b2) (w 0x7342c789890b22 0x1ae30f81ab0b26 0x95c10a80910da1 0x1d0c206869504a6)) (q (w 0x13d41eb8561144e 0x19bc00c89f284a7 0x20d404987ff03ce 0x227c1208129029e) (w 0x94c44189b50a9a 0x1c0c43f88b510fa 0x163c4c4859112e2 0x29940d58593039a))) (q (q (w 0xa5c146863504c2 0x16444b881c7032e 0x94e0d58593039a 0x95c29284030ac1) (w 0x1d5434a893b142e 0x71c12985ab0eb2 0x164c0e68add1316 0x26242c8897109ea)) (q (w 0x94e13081ab0b1e 0xf5c4c989b51939 0x1d5450b856107aa 0x168412982890b56) (w 0xec44d3858509ea 0x178c2ec85ff0c06 0x276453285c30bca 0x16444b8887f116a))))) (q (q (q (q (w 0x187c0d5858f1312 0x167c312425380d6 0x259c2d0440d8356 0x1aca2cec1ab13b2) (w 0x2fbc1d8840908a2 0x94c206859d0b0a 0x2764532861f00d6 0x25c466b887f116a)) (q (w 0x6ac2c789890b22 0x84c1eb897c80d7 0x138426c89911326 0x189c2ce83b10982) (w 0x27642d085ff079a 0x163c4c4887f116a 0x297c0d58593039a 0x1ae532806b0aea))) (q (q (w 0x6ac2cf840d0df5 0x71c14a875084a7 0x1024651898a8813 0x9840e689910426) (w 0x10264b889a709ea 0x20d413f86350f21 0x1764301840906c2 0x170c53289d90bca)) (q (w 0x163c4c4806b04a6 0x1ae0d585910b26 0x1e12129c2370689 0xa541714409959e) (w 0x2bcc6868606881b 0x16142be8a9088a3 0x167612085a08afb 0x10ba2cfc6230c0d)))) (q (q (q (w 0x187e2f1842f99e2 0x1ac53282c30cf9 0x24c64242c393b2 0x1682337c1ab0c4b) (w 0x15242cf46a7908a 0x22d426c84d50762 0x1ac0d589d910fe 0x163c5ee44d594ca)) (q (w 0x29941d283a7075a 0x6ac03589d909aa 0x20d42c3859c875b 0x2abc532859d9482) (w 0x167e0d5806b13b2 0x1b9c2338b690809 0x3d4335866d0dea 0x4a459346b396be))) (q (q (w 0x266425a8c5507aa 0x12ec33887f08da3 0x115c28f83d50e5e 0x269c2c7898909ea) (w 0x167c29d86d10f5a 0xed4359898b075a 0x6ac22e859112e2 0x13544d1866f13b2)) (q (w 0xd844c743ad94ca 0x2f9450c8601106a 0x107c3d683b10b0a 0x26642cf85431a1a) (w 0x1ac55784d51346 0x29944ec81ab0b26 0x167c2a4859c8b3f 0x27640d5806b155e)))))) (q (q (q (q (q (w 0x16761d68eb714ca 0x4a423a83190975 0x1b9c0c0817f01be 0xc663ac87550ce2) (w 0x29946608a6d1069 0x1ac30582cb00d6 0x163c27a89888b3f 0x18060d5859112e2)) (q (w 0x1ace5498bcf0b59 0xcdc2038a1519b9 0xd8430088350b52 0xbdc35982951322) (w 0x19bc18c859d1316 0x269c2f285c300d6 0xeb475b859f0bb2 0x16764ec8a6509aa))) (q (q (w 0x163c2038c7b1311 0x183c7668d0d12e2 0x19bc18c89990356 0x17644d385c300d6) (w 0x13541d68eb70b3e 0xc662ce89d914ca 0x262a1d6c36f1069 0x1ac557866f16be)) (q (w 0x262226ac9d90356 0x10142c7899307ae 0xed426a866d0dce 0x25c40d583190cde) (w 0x13560d585911d6e 0xf5c0c089d70809 0x264c4c5898901ca 0xcdc5ce89850766)))) (q (q (q (w 0x163c536860f0bc6 0x2abc18c866f09aa 0x1ac0d5854b13aa 0xeb226aca6513b2) (w 0xeb626a8a6506e2 0x15842b28915042d 0x287c3b383b9019a 0x19ac77d8b2709ea)) (q (w 0x369c09f89a70cd2 0x1d844c883d70586 0x3744671835d1312 0x19bc5328613036a) (w 0x14ec1d683191326 0x27640d5854312e2 0x2b6430f8626819b 0xf5c27a84571d6e))) (q (q (w 0x2bdc4d3858f1312 0x25c406688350b0e 0x299429d85490a86 0x19bc4ec81ab00d6) (w 0xc644c9887f09aa 0x264c0988140819b 0x10445ce8eb68283 0x264c59383b3095e)) (q (w 0x1ac06689d5134e 0x19a44e78a6513b2 0xc641d6814102fe 0x163c4c441b58cde) (w 0x178c0da83d70587 0x6ac53285870c4e 0x6d618c899313b2 0x264417b8295107d))))) (q (q (q (q (w 0xd7430889851316 0x20d46e889a11482 0x3344ea89a7036a 0x19bc4ec806b14ca) (w 0x1ac30340cd89aa 0x3e7c161406b93b2 0x1ac2a48b8b0282 0x19bc4ec81ab14ca)) (q (w 0xc644c9887f116a 0x299431180cd0982 0x26bc423406b819a 0x277a066cddb10e2) (w 0x1044233414180d6 0x12c239886a8357 0x6d60de8b168097 0x1dea161c06b1291))) (q (q (w 0xf74768431998fe 0xedc4e784c9095e 0xf5c1c2877b101e 0x143428382e6875b) (w 0x6540cc8564876f 0xedc1c583ac88af 0x287c22b8411070a 0x119a1d6c3d70ef6)) (q (w 0x5ee257817b0806 0x61c70b8f991189 0x25fa1dbc639038a 0x472201c03901fe) (w 0x27c73444579c7e 0xbdc4d88261040e 0x199c361837f0702 0x37c018802b02fa)))) (q (q (q (w 0x202401c840308ae 0x59c0b4806b1102 0x4a41ab835f06b6 0x131427840399bee) (w 0xe601c83b6813f 0xe20b3c64b0585 0x25e41bf4039830a 0x49c08f82f701be)) (q (w 0x7141ab888100d6 0x7ec054411f810a 0x4340d4812500e6 0xec08f80d5112e) (w 0xf4c73e4169830a 0x4940fd82030152 0x3640b4802b005e 0x61445f8897023e))) (q (q (w 0x95436d411f8076 0xe0c2fd86c3088a 0x1c745fa88c91362 0x13c426088c51bfe) (w 0x225c332871f0ed2 0x22fc44a8807117a 0x220403581b1030a 0x11e401c81c506ae)) (q (w 0x163c1b189ea8073 0x12620b4c1af0b42 0x80c1e6811d01b2 0xec0c28bad02d2) (w 0x5a419b8a7e82d3 0x20cc01c8261118a 0xec04b802b005a 0x164c04e4097838a)))))))) (q (q (q (q (q (q (q (w 0xec0c280a900b6 0x16e462811f012e 0x20ca04bc0d502ed 0x16c13082710072) (w 0x37fc0534039823e 0xec0d88185118a 0xe60e28edb0072 0x202202dc32d1e4d)) (q (w 0x79208fc35306aa 0x2fd433e4169805a 0x79606482b48353 0x3862101c6ab09c5) (w 0x80c42742b58656 0xede1ac81c48407 0x38f21e9c1ef16b9 0x2d2c766445785aa))) (q (q (w 0xa043ca44739c0a 0x37fc3ca44d5918a 0x1cb47a0454386ba 0x14b22cec8c71186) (w 0x22ec12389eb0b1a 0x13d42ba856107ae 0x231c2c888c11186 0x23142c7877f142e)) (q (w 0x13541c088808a5b 0x14ec29685a104c2 0x20cc2c888c10b3a 0x163c32786c3109e) (w 0x2cfa26ace0d118a 0x13542a185a10aea 0x230c49e84f5038a 0x167429d88c7038e)))) (q (q (q (w 0x213c41985911182 0x23142c7877f142e 0x18c446444d59c1a 0x231431688cb0a0a) (w 0x27ba26ac4d500d6 0xedc715452d80d6 0xbdc79089b08a87 0x135446288090a86)) (q (w 0xd840e2835d076e 0x11e45c643b7838a 0x232c31689b10c16 0x27cc12c4543876e) (w 0x232417e809301d6 0x225445e81e70a96 0x18b43148695109e 0x16361db88cb118a))) (q (q (w 0x47c76d85430fb9 0x148c01182f70b1a 0x1abc49d82e305ba 0x18a43bf82890e2a) (w 0x20cc2dd81c70c9e 0x164c66b88c11186 0x135442785910b1e 0x23141db88cb0c5a)) (q (w 0x1bfa08fc53b038a 0x24ec30c85210ab6 0x71c327877f0ede 0x16442c788c11186) (w 0xedc465862d109e 0x47c2e1853b118a 0x1aaa08fc8c5190a 0xb8c17b84d5976a))))) (q (q (q (q (w 0x150e462884f05ba 0xedc465862d0c51 0x1ee418082028ab7 0x71c3ca884f0072) (w 0x2c443074039909e 0x134454a82f71362 0x232c44080390fba 0x156c366811f076e)) (q (w 0x47e16b8dd28073 0xad21dbc4d51189 0xb841db820306aa 0x213c0e38543023e) (w 0x1abc01c8795038a 0x3d4a01cc55b0ce2 0x230208fc2a719ae 0xe646280390b22))) (q (q (w 0x231401c85931065 0x216420887ce8073 0x2cc70941c590a2 0x6c3838c291606) (w 0x2aa44a4864b02fe 0x27c2101ca85025e 0xd14028801b041e 0x25243258aa902fe)) (q (w 0x2182028c77b131a 0x4d456542a78a0a 0xede2e28ac4856b 0x12e226aca5b00d5) (w 0x1e2a25ac4b519ce 0x55c78b454383a6 0x55e0e988e71ab2 0x242c1a58b4d05dd)))) (q (q (q (w 0xd54446806b0a86 0x2ac4235455b82ae 0xdfc17b82ef0512 0x1df431489e90d9a) (w 0x22342ad8a590b2e 0x55c1aa823f00d6 0x8ba0abc54303b6 0xbca2a1c06b0646)) (q (w 0x1ac1bf455b82ae 0xc8c190458d911a 0xbdc32786c30b1a 0x1ac1ac85428b3b) (w 0x278419045438b3a 0x22320abc15715ea 0xbdc0ab859d8a5a 0xc9478b41578ab6))) (q (q (w 0x150c176455b8636 0x17960358aa88b3f 0x4a42cf81d30ef2 0x167e0ab80df06a2) (w 0x8be12d8359045d 0x335413080850b69 0x1794753877713be 0x16bc235840706c6)) (q (w 0x55c06f877d13d2 0x165c47f88f709ea 0x8bc446806b120e 0xaac1a582890b32) (w 0xeb446a422f8b3e 0x9741a482ec84b7 0x28ba117c543045e 0x1df455e876708f2)))))) (q (q (q (q (q (w 0x170212ec3b509ea 0x241c1558bdf1856 0x16643b588f704ba 0x8bc2a1815701be) (w 0x41c389425d91fe 0x974462459f820a 0x165c03581570b3e 0x34e41688f1684bb)) (q (w 0x317417681d30bcb 0x8bc1aa8157115a 0xd2412f46018a86 0xbb4150861f996a) (w 0x180400380310056 0x150c0ab88e7115a 0x1ac3bd403184ba 0x145459588d484bb))) (q (q (w 0xd5c4858d5d0fd2 0x27dc383825d06b2 0x23fc27a85ab0eae 0x241c01888f70b2e) (w 0x170c17682a10512 0x18062a18bdf1912 0xd5c66d81150319 0x97c04280950282)) (q (w 0x1804305860903fe 0x89c0ab80df0b32 0x5062a1822f0062 0xd54120806b1a09) (w 0x37c47381411ab2 0xbb4018822702ae 0x2543cf41418a86 0x11b4334418d8062)))) (q (q (q (w 0x3c5c1b0817d1216 0x52446a82d10fd2 0x16d469c88ff0252 0x150c06f859706a2) (w 0xba40188227045e 0x6340a081d302ae 0xc412085e48063 0x5040e9822f0a86)) (q (w 0x21e418188628063 0x55e5af885c8283 0x63646a813f10e9 0x6ee19181bb070d) (w 0x33520ffc3cd0aa5 0x8be006814f1142 0x11b613b827d1961 0x10cc06180bd0245))) (q (q (w 0x1045fa833712ea 0x1062a783a7074a 0x47409083cf146d 0x16d60c580a88a87) (w 0x3bf22f2c8010145 0x36442a983a7079a 0x20aa2a9c2a10556 0x1414456460189ea)) (q (w 0x1ace0358ea28cdf 0x22e237bc2a90d62 0x1bdc013862d0cde 0x19be154819f0d62) (w 0xaa433785930e25 0x8964a882248cdf 0x3262358c6b30399 0x3d5c64c46f780d6))))) (q (q (q (q (w 0x1bfe1ac8f568df7 0x1bd45428d2508c5 0x164c01847038efa 0x9a359c6b3039a) (w 0x734013c3591eae 0x3fc08382ab0026 0x34dc35989e30c3e 0xb94174866f0016)) (q (w 0x6aa009c2a90542 0x6bc2ac41ab876a 0x18043cd461f93c6 0x1ac13f879d0f42) (w 0x16142d0466f8a0a 0x170c33782071472 0x26c2a58aaf0c12 0xa8415582890c3e))) (q (q (w 0x278c009801105d2 0xba62c7859105ca 0x42e5f78bf50215 0x164c23982250d61) (w 0xa8417282ab05d2 0x4ce09988d2844b 0x3a4405142e991ae 0x16b420882e888e7)) (q (w 0x187e112803085d3 0x73221ac44d0869 0x11a458c461f8c3e 0x187c06f86fa8cdf) (w 0xe0444646b1844a 0x139c33784b08d67 0x166c2a385590e2e 0x42c1f883f7059a)))) (q (q (q (w 0x14644860b0c12 0x35721fbc9e30022 0x42c5c0860b0ab2 0x15344d584b90b36) (w 0x12c64f18011000a 0x10d660a84350c15 0x26c1228ab900dd 0x37c1f4859b1702)) (q (w 0xfdc2588f5713c6 0x187c125834b0692 0xaa41508013044a 0x182c6bf83ab0556) (w 0x9c1bc406f85ca 0x1bc2ca8553035e 0xb9415082250c3e 0x1be1f282cc804f))) (q (q (w 0x2e042a7859b0762 0x9c2ac85e30c42 0x89400980110556 0xd2430f824b13c6) (w 0x9e172860f0c16 0x1ac3f48a7511a9 0x9c23c86b106b2 0xd241fb84b101be)) (q (w 0x89430f824b0696 0xaa415082e50026 0xd5c37b40138556 0x4e30f80df0026) (w 0x9e6e989d71b7d 0x3642112c0750149 0x2ac2122c3270a96 0xc9c12282f31b0a))))))) (q (q (q (q (q (q (w 0x4c15082ab0136 0xb363188718848b 0x3a82172ceff1291 0xd262f6832318fa) (w 0x7ce0f985b71a1d 0xbba1d5c36b1ead 0x3aea1f2c0df1d7e 0x7d44bd43e9898a)) (q (w 0x17741588ae087ef 0xe1a158c31d054a 0x164445644b184e6 0x6ee1ac81ba89cf) (w 0xbbc1aa81d31ab1 0xf3457f454d85e6 0xa94710805b19f2 0xa9667b832080b7))) (q (q (w 0x154e1b5836709bd 0x2aa22dbc5051f32 0xd4c6ad43e587ca 0x4c17681d303b2) (w 0xc8c4f183550a9a 0x4e00982f28a9b 0x29522eec32319f2 0x1ea2019c0350066)) (q (w 0x143c4de4035847e 0xaac52c823f07ee 0x29f20fac2cb03ea 0x1ea406180351bd2) (w 0x7d417a4035801a 0x292a0fac2ab05de 0x7d40b1876b0a6a 0xaac003803505ea)))) (q (q (q (w 0x2224300888e806b 0x2a211fc06b1116 0x11f427843f7831e 0x10040f084608a6b) (w 0x3acc5748089011e 0x4e00982ec8c03 0x187e1d3841f18a9 0x1a22337c3b51791)) (q (w 0x4a358c3b117de 0x49237dc1d5064e 0xdc0c740dd81ba 0x1aa38bc0a50146) (w 0x17642dc415d82ba 0x1c663168b8c8b73 0x12ca396c4d917b1 0x18b404f44b3800e))) (q (q (w 0x16de2db806a813f 0x1dc202ec63100b9 0xe944aa473d8c5a 0x1d0e00687d48e83) (w 0x187a253c00d094d 0x146456c43af875e 0x1d4628c8d0c8c3f 0x18123a9c3e115dd)) (q (w 0xe9c08946059062 0x1d5603587fa8227 0xf4a10dc1950435 0x6cc02043d38a12) (w 0x1d5e3168ac08083 0x1a4a01fc3a7007d 0x61438e4693871e 0x7861c781e08e3b))))) (q (q (q (q (w 0x85a359c06b0d65 0x18d44f64217832a 0x1d663618eca8c6b 0xbcc29c83c316f9) (w 0xf0e2a381d7064e 0x1d0202ec5ed00b9 0xe8c08945398752 0xe8e31583b68227)) (q (w 0x393a020c39f0081 0x414354431d863a 0xede08186d8873f 0x22354c4931acd) (w 0x143a36cc3310656 0x1d062a3836106ba 0x13be04984ef0e01 0x1e8c0c48a810fd9))) (q (q (w 0x16dc43c858f0e7e 0x164c42182a50642 0x5ac48482a506b2 0xa962c4855482d7) (w 0x7ca190cc530f2d 0x7ce0d8816b0646 0xc8c2a38dad12c5 0xd240b5455582d6)) (q (w 0x7ce2aa81f28693 0x16de1c383670692 0xc7a380c5e905e5 0xc8c2aa87611f62) (w 0xc8c2db473f82d6 0x1c0439f45b782d6 0xd243b0831f03a6 0x7342cb83670b32)))) (q (q (q (w 0x1e7c1b5818b0126 0xc8c2f68c7d06b2 0x126a380c8ad02d6 0xbcc08a83cd0bd2) (w 0x1d8433e8dad1882 0xd242aa831f03a6 0x17b463e836b0b2e 0x3ec239fc16b0646)) (q (w 0x17c73c45e98bd2 0x17a42b38af7181a 0x19f46d683cd0b36 0x31f41798d0f0bb2) (w 0x15540b583230bda 0x167c64f806e8acf 0xc8c2f68c7d17de 0x329406f88ad02d6))) (q (q (w 0x8b41f5406f88f2 0x3406284b9074a 0x2c2463b85cb0936 0x2df42cd806f05de) (w 0x7e42f186210c46 0x6f466f852703aa 0x1c0419187c50ace 0x23dc456873f039a)) (q (w 0x3cfc0b583490aaa 0x3d5c1ac836706d6 0x13542db8f5680df 0x5ac191806f0376) (w 0x1cfc2ec833880df 0xd541a98348845b 0x13561b5834887d7 0x247a2aac06f0ec9)))))) (q (q (q (q (q (w 0xdac1a48555045a 0xc8c1c3836706b2 0xd9c26a422d82d6 0x7ce1ac822d03e6) (w 0x1822116c5970aa9 0xc7c16484e503fe 0x16640f98323089e 0x5ac2ee8cf90aaa)) (q (w 0x8b4659823083ff 0xc8c2f68c7d1a6e 0x16640ff805b0bba 0x304389816b0aaa) (w 0x5ac1918cf905e6 0x5ac1918aea80b7 0x1d8402d81d90e26 0x288a0ffc5550b32))) (q (q (w 0x337c0f981ff05a2 0x16c0b585990646 0x16e2aa85970aaa 0x4c2aa81d307d5) (w 0x28a0ffc16b0646 0x1d42f28cfd008e 0x337c0e982d10692 0x62c02d8095000a)) (q (w 0x5ac1918273070e 0x8841bb40478f3e 0x624023874b04be 0xc8c1398095070e) (w 0x1e7c02d81f302d6 0x11e037876503fe 0x11e02385990aa9 0x16444f58add0b41)))) (q (q (q (w 0x11c2828323074a 0x17545bb405b82d6 0x114c02d849b08d2 0x181441481150c12) (w 0x4c2c78d7b0496 0xd5412282ef0376 0x17b463e80470a0a 0x5aa02dc16b0646)) (q (w 0x16c0e6406f8a9a 0x163c023405b80de 0x1adc5aa845880df 0x24c03789051762) (w 0x16c023850510f6 0x6f4032816b0646 0x1af43258dd280eb 0x21ec03789050dfa))) (q (q (w 0x16c023850500ca 0xbcc06f8cf90512 0x32140b5832300ea 0xba43724047808e) (w 0x26a02dc31913ee 0x12944ab4065858a 0x1eec072885080df 0x25614188da80eb)) (q (w 0x11208ac04d0fbd 0x11609181210316 0x5fa0b5c99f1ba5 0x17020ddcda70cf2) (w 0x2df20f9c42b055e 0x340446d41ff97de 0x8b615d829e8443 0x26a118c43916f1))))) (q (q (q (q (w 0xa0e4e68af7048e 0x22320a0c141108d 0x80a164c85b1e26 0x91c57b4203898e) (w 0xb461818a94848f 0x102471442e991b2 0xc8e07e80ca863f 0x12fa1a4c30f0705)) (q (w 0x2a6a1bbc4bb191e 0xfae05280a3030a 0xe2227c0f510ad 0x1f42229c639008e) (w 0x3d43a744a587ce 0x11841da844e89ab 0x37c4278444f88c6 0x30cc11d863e89cb))) (q (q (w 0xe041bf81ed0c3a 0x86e11a821a8a9b 0x15561a1834100aa 0x1914069823902c1) (w 0x34e1ce86db0caa 0x11e423e8d6708a5 0x8e62ec8a6c82c3 0x28722b3ce711551)) (q (w 0x220a2cdc669131a 0x21422dbc7bb0602 0x8e435245cb9dc6 0x1ac164837e8bab) (w 0xdfc15f84f08bbb 0x198436187150702 0x33421bfc6690cce 0x168c24645e3800e)))) (q (q (q (w 0x30d46e5863e891b 0x26b22f2c2f905fe 0x3722045c2110116 0x7a429040ef81de) (w 0xb2c35241e983e2 0x7c633e82391bb2 0x2b12108cf1d0c15 0x325c1b942cb8c5a)) (q (w 0x21c21b9c5e1048e 0x21622f0c87309ea 0x28241a245e999b2 0x150639b85408c0b) (w 0x2dca31cc68b0439 0x91c0f84655884e 0x81610283d083e3 0x2e621e8c3291be5))) (q (q (w 0x268c03246618822 0x23a46a988bc80cb 0x19e62868507119a 0x348202dc05b0ef5) (w 0x3b14468468b800e 0xc6e18d8ee48dcb 0x1ac318862d1e8d 0x1cfe29b84748e03)) (q (w 0x27bc54285f31419 0x1d967de8ad28e97 0x35923b4cf511b29 0x1dc621384b90ee6) (w 0xe9c24584210c3d 0x16ec2158c048843 0x248a3bcc5d90b72 0x351c40a478581ca))))))))) (q (q (q (q (q (q (q (q (w 0x2a523c8c1950332 0xc2c4f7479585f2 0x23a43d3c81d0c8a 0x1ee661c8ad68f53) (w 0x1c620fec1fd070d 0x92460847cf88fa 0x2b02124c3550dc6 0x9243d0462b8c56)) (q (w 0x11c379885c8493 0x57412487c70de7 0x2172124c8410126 0x11b41c347d19936) (w 0x24c0ae86f288db 0xd94371846c8de7 0x1fac0c3890706d2 0x1f1c4a4864b1e8a))) (q (q (w 0x21dc0ae80930de6 0x14b20aec8410492 0x1f1c0ae888f0626 0x30ec1a486448493) (w 0x207430e8c330aee 0x223c035884111d2 0x152c2b7434982ba 0xc2c3078c270c8a)) (q (w 0x23a440e82f7061e 0x24041a4890f13de 0x1b0c2c784a10dae 0x193c23c84851372) (w 0x23a44578a850ef6 0x57444787c700d6 0xd261248907121a 0x14b4447446d89da)))) (q (q (q (w 0x23a413182651486 0x1ac314864d111e 0x2104480821302ba 0x18a4366888f0702) (w 0x13921c0c15d00d6 0x1ac47488af0f52 0x1ac4a4871b111e 0x223c420826504c6)) (q (w 0x7fc3e8452d82ba 0x16142038ab7118e 0x32c42a585a10afa 0x14b4487835d06c2) (w 0x23ac130859111f2 0x252437c890d1162 0x574035838110ee 0x4a0ffc4c11082))) (q (q (w 0xe0c42e82f7036a 0xe0443b81ff19f6 0x1f1c447834908da 0x1a543668249121a) (w 0x21040ae806b0c52 0x2a120dac9070b1e 0x1dda0ffc4a11e66 0x1ac447884104c6)) (q (w 0xc2c679424982ba 0x23a43d381fe8693 0x235c0358249115e 0x57444787c7036a) (w 0x9941878b30836b 0x1ac42081b50493 0x6d60ae888f0f8e 0x4e455480b3095d))))) (q (q (q (q (w 0x2fea1c0c9490e0e 0x100c192820701b2 0x2a418d807d1962 0x6d40c28037005a) (w 0xc6e0c28708805b 0x46c387802d014d 0xb60da818501aa 0xf436b84370761)) (q (w 0xbdc186811d1876 0xc6c039802d1c52 0x2fd4463890d02ae 0x22c4475871d125a) (w 0x19941308c9901be 0x23a440e8629115e 0x2104049817f0252 0x13040da81850c96))) (q (q (w 0x1ac4a4871b09e2 0x482016c15d111e 0xfc658411b9c7e 0x2a41d8802f00fa) (w 0x23ac01b8ca7014e 0xfea01fc1851162 0xec1d88cb10b12 0x2940548067007a)) (q (w 0x35c01f870f00e6 0xb408d80d501b2 0x22c447584f10982 0x326406f871b120e) (w 0x2104314866504c2 0x5740358949111e 0x1ea016c1b5030a 0xec1d88cb102e6)))) (q (q (q (w 0x2940548067007a 0x35c01f870f00e6 0x22c447580d501b2 0xb423c811b030a) (w 0x37c48381b5030a 0x18a433282611932 0x574035888f1082 0x19440688070805b)) (q (w 0x18dc36d8eb31876 0x36fc0118d690c82 0xfe09680af04c6 0x30cc30d844101a5) (w 0x9642af852480e3 0xbdc7ae8bcc80e7 0x1cc0e3885d1c52 0x164401e890111f2))) (q (q (w 0x1c448789b50b1e 0x13042258a8507fa 0xfc1ea84bb097e 0x4c47a288d710ee) (w 0x4a4057802d0fd6 0x3264332817f04ca 0x265c4dc86c30126 0x198c32586e90ece)) (q (w 0x1dfc3bd864f0c52 0x22bc40e89490efa 0x210445888eb11d2 0x574447810f00d6) (w 0x1192016c907036a 0x1e8201fc3b508fa 0x198c15f402d805a 0x13444a4875713de)))))) (q (q (q (q (q (w 0x104c076817a80e3 0x1ee2df84a080e7 0xb60168593120d 0x1f60ec81db00b9) (w 0xdec03585f113dd 0x2a609a87d6814b 0x12ec068c3d51531 0x4a46c584dd080e)) (q (w 0xa4420785ae81a7 0x1d143a386370d9e 0x8ec0f7857b1402 0x9646408053003e) (w 0x24ec31486951a4e 0x39643bd89f70efe 0x2dbc54a40d789ea 0x46e566860e81b3))) (q (q (w 0x55e3b58d6500bd 0x270a0aec1310f75 0x15a401641738986 0x320c126834082f7) (w 0x2fbc36041b5852a 0xb20ecc4db09ae 0x14143e241db98d2 0x18b43e586310f92)) (q (w 0x1f14074885a8523 0x14a42828f5881d3 0x7b412b42bf839a 0x19ac32381bf1b86) (w 0x2ec218dc66d132e 0x92c03582bf0c5a 0xc963168826857f 0xe0e15f86ff00d5)))) (q (q (q (w 0x36fa201c62d11f9 0x23c2207c38b071a 0xd6403544138c5a 0x71c2c884028897) (w 0x1aa294c38308db 0x9a44e4452d86a6 0xc940f386750d36 0xb8417182bb0a5a)) (q (w 0x1ac1bd83550a52 0x104c380820d032a 0x104e32382bf0896 0x104e209866b1ba5) (w 0x11c4ed862d054d 0x177c01642a780d6 0xc9420383b3189a 0x11c423a85c30ec2))) (q (q (w 0x164429d854b13a6 0x25d424989bb06aa 0x33dc03587cb066a 0x37c1ac83258c5a) (w 0x104c07a803901ca 0x11c3808383054e 0x38f2153c2bf00d6 0xa4403542bf8e62)) (q (w 0x11c31688608523 0x18c443c438380d6 0x36e45af80388827 0x192c03580471b56) (w 0xa2415383410d7a 0x30406281b30826 0x301415984df13b6 0xd641b6836b0a0a))))) (q (q (q (q (w 0x24c162806b008e 0xe0c23686b68897 0x137e316887a88db 0x39407a83250071) (w 0x164420183a101be 0xa24153806b008e 0x137a192c3830e02 0x24c225832508da)) (q (w 0x143a192c7010512 0x17642dc87611c22 0xdac60282b30192 0x11c4f08f5706b2) (w 0xc941d0c2c500d6 0x71c0498458864b 0x39415385910806 0x349a1c1c3830522))) (q (q (w 0x2ed473944038a76 0x1ac67b8383066a 0x112e2e0802c8707 0x1e22236c55300d5) (w 0x4a401c882309de 0x26343b383451a56 0x11c4ed868f0d22 0x168470d853b00d6)) (q (w 0x164448e81c704fa 0xd64209804713b6 0xe0c28282a70e02 0xa543c1434580d6) (w 0x1ac02389db038e 0x137c1a2802c89bf 0xd642098591123a 0x1ac1c185050e02)))) (q (q (q (w 0xc9431085ba868b 0x145c3b08383068a 0x13be2c8891c89bf 0xe0c035850509be) (w 0x96439d856289bf 0x24c27781c709ea 0xd142ba84df005a 0x14144ed8701054e)) (q (w 0x11b403580470706 0xd1603583830a0a 0x166c3c2438393c2 0xd1442d446d827e) (w 0x1a9226fc06b008e 0x13be4e685d90d6a 0xa42294c3450f3d 0x1af43258dc5187e))) (q (q (w 0x13bc01682950682 0x21d478b87e90366 0xdac1a28325054e 0x1ac1b6835906ce) (w 0x3d5c1c1852909be 0xa3c1a142a7868a 0xd162a78f16864b 0xb2196c32d1e2d)) (q (w 0x163c153438392ee 0xeae03583ab09bf 0xcb603583330659 0x23541ac846d10e9) (w 0x11c26f885b1eae 0x17c57b446d80d6 0xdac1a2842e8a53 0x124c74287511026))))))) (q (q (q (q (q (q (w 0x11b4148833512ea 0x16540358529005a 0xd1615384df1eae 0xcb45f786210c15) (w 0xd1428985830b02 0x137c4568f57054e 0x11b63a98a66868b 0x14a64f18bef1cd5)) (q (w 0x16042368c0d0a01 0x3c5c4f18529074a 0x1ac1b58367065a 0x165426f88ad1eae) (w 0x13521a2c345054e 0xdb439787e90ce2 0x13cc29d81c70a42 0x13f42b48dad11ee))) (q (q (w 0x11c01c885b054e 0x3d5c1a2835910ea 0x137c1d5832d00d6 0x1d3c1b687e88757) (w 0x3d47ab835910ea 0xd1401c84df10b6 0x1ab4325806b008e 0xa5401c80f505c6)) (q (w 0xd6443a83ab005a 0x137c42d8f57068a 0x23dc0e3806b008e 0x1ac26f804710b6) (w 0x2782153c2a70b2a 0x9ac153c2a709be 0x7342c989e0868b 0x26ec14843ab854e)))) (q (q (q (w 0x11c5718dc50072 0x27a42d585c300d6 0x287435e86b90c96 0xa541b687e9065a) (w 0x7342cc88f709ea 0x13bc0168701054e 0xe841b58f170366 0xd141b383ab0a0a)) (q (w 0x14143f4812f00d6 0xa46035836d0756 0x276c196c50510b5 0xa46148806b008e) (w 0x104c03583590956 0x1ae03583590522 0xb2148cd1d0059 0x164c7ab42118422))) (q (q (w 0x1ae03582a7039a 0xd1657182a79296 0xb21b3c5931211 0x178c01643a1980e) (w 0x104e03589de8757 0x11b603587771119 0x2c74502876f0b4d 0x12b2255c06b0c9e)) (q (w 0x1ac55244ad87fe 0x9ce1398bf689ab 0x1ac47f825b1215 0x137e11d857884b7) (w 0x12b2039c13900e5 0x109c01644ef8e0e 0xade2d182b6884f 0xb227ec5bd0059))))) (q (q (q (q (w 0x168c281452992ba 0x14b62d8802c8a07 0xb2278c06b09e1 0x1ac2fd45538bb2) (w 0x15be03585fc8ad3 0x17e22bec06b0bed 0x108c016458380d6 0x10ce2d184328847)) (q (w 0xb2216c42d0059 0x1ac30b442b8856 0x166e035861c8b13 0x186a2d3c06b0c31) (w 0xaac01645b180d6 0xace2d182b28557 0xb2157c2af0059 0x28cc01642ad855a))) (q (q (w 0x14062d185008b77 0x29422dec06b13e9 0x1ac54245bf8b46 0x1766535802c8b83) (w 0x2b422efcb070059 0x2bdc01645e380d6 0x17de52a802c8be3 0x179a2fcc06b1545)) (q (w 0x1ac1c245e78b46 0x17ee035864e870b 0x2e1a2fec06b1265 0x116c016461780d6) (w 0x1866035862888b7 0x1dea30dc06b0ef9 0x1ac4a4461d80d6 0x18a6035877e8c43)))) (q (q (q (w 0xb2316c06b101d 0x1ac554463194d2 0x1946489802c8c9f 0xb2331cb3d0059) (w 0x2e4c01646758f5a 0x1a46570802c8d1f 0x1e0227fc4ff0059 0x168c5ca469b80d6)) (q (w 0x1ad62d18bd88d5b 0xb235bcc410059 0x1ac34646b99802 0x1af6636802c8d1b) (w 0xb2367c5a318ed 0x168c5f346e398d6 0x1bfe626802c8de7 0x1e4a380c5a318e5))) (q (q (w 0x312c01647098b46 0x1c762d18c888e1f 0xb9a397c06b1279 0x273401642e780d6) (w 0x1d1e6a6802c8e77 0xb23a9cd670059 0x168c6af47779aca 0x1df66bc802c8ef7)) (q (w 0xb23bfcbdf0059 0x1ac24047819bca 0x1e0e2d189348903 0xb23c2cdad0059) (w 0x1a4016478998be 0x1e4e606802c80d3 0xb23d0c06b1639 0x36e401647a79046)))))) (q (q (q (q (q (w 0x1eb60358d988f53 0xb23e3c06b1451 0x3854016467d8cfa 0x1f566fc802c8fa3) (w 0x32023eec06b1cb5 0x1ac75d47df80d6 0x1fc60358ec68fd7 0x26ba3fdc06b14e9)) (q (w 0x1ac64c480180d6 0x20260358aca900f 0x38ba364c06b0d91 0x168c584480f80d6) (w 0x20762d18aec9027 0xb2235c5a308d5 0x1ac49f45278a4e 0x20a62d1891e9047))) (q (q (w 0xb20fbc06b03ed 0xcec016451d8a3a 0x64603581908677 0x1cb2415c06b157d) (w 0x168c6a7472d8b46 0x20c62d18d1a905b 0xb20b2c06b02c9 0x58c016440b8816)) (q (w 0x20ce03589e482c7 0xb2067c06b019d 0x2594016405f80be 0x20fe03589ac906b) (w 0xb232bc6570059 0x1b040164841976e 0x21160358a048d83 0x1e923b6c76d0059)))) (q (q (q (w 0x168c10047a580d6 0x199603586648403 0xb2427c5a31c61 0x168c59b485d94b2) (w 0x21fe0358b3090ef 0x332363c06b0d8d 0x168c21740cd80d6 0x2206743802c885f)) (q (w 0xb22dcc5b90059 0x275401643398672 0xe661cc802c911f 0x3572450ce210059) (w 0x6a401648af8b46 0x14603580508353 0xeb2458c06b1579 0x1ac72c43ad80d6))) (q (q (w 0x47e08f802c916b 0x102101c06b0405 0x1ac29a40418b46 0x1c0e03587028a6b) (w 0x2aea0c1c06b0305 0x1ac1f448bb80d6 0x22f62d18d9087d3 0xf9221ac5a30869)) (q (w 0x168c11f43e580d6 0x7d60fa802c847f 0x305245fc5a31785 0x1aa401648c78b46) (w 0xd601a802c8d53 0xb218cc06b0631 0x1ac63048c99382 0xac6158802c9197))))) (q (q (q (q (w 0xb2019c0330059 0x168c1bb45db8bb6 0x91e123802c86ef 0xb22b3c06b0acd) (w 0x175401646a58d4a 0xa0e141802c8bab 0xb9215ac06b0569 0x8e401642e580d6)) (q (w 0x139603584e48473 0xb20b0c1610059 0x7cc01644a5894a 0xdfe035837e83e7) (w 0xb22a6c06b0a99 0x1ac045406f80de 0x1de63bc802c8117 0x3b0a124c06b0491))) (q (q (w 0x1ac30248d780d6 0x1d2e035874a8c0b 0x16e2d1806b00b5 0x7fa33cc5a30cf1) (w 0x168c34541ff80d6 0x7c60f8802c8d17 0xb2474cb890059 0x1ac3dc44e989d2)) (q (w 0x7962d181e48f73 0xb22d1c7650059 0x1ac038437386e6 0x1086210802c80e3) (w 0xb23b2c7710059 0x1ac1c046558caa 0x35e03580d68703 0xb2035c06b01b1)))) (q (q (q (w 0x76401640d982ae 0xb6786802c82af 0x24620ecc4971ca1 0x9d41db4771830a) (w 0x201431042758652 0x109c66a44cb8996 0x9c4136800e900b 0x23e614a85e291d7)) (q (w 0x240631484f51bf5 0x200a483c47d11b1 0xa3c37e490d880e 0xc72487c6190c9a) (w 0x3d04423431d8362 0x1702489c87310e2 0xa5411f49158982 0x3d0442449199092))) (q (q (w 0x23e248ec8891116 0x22343e2885b0602 0x247e3ab886091f3 0x1d5a499c4791229) (w 0x216a49ac7d308f2 0x161442d46b58d6a 0x111c52e885a927b 0x212449e86270bfe)) (q (w 0x21544268bef06b2 0x1f4c23c891f1266 0x247e23c85c08bff 0x217c3e984790c55) (w 0x18ac1ac88608c57 0x24b420486328c57 0x212442f884d10aa 0x18ac49a88610d6a)))))))) (q (q (q (q (q (q (q (w 0x21422ffc9330bfe 0x211c15a885b0e5a 0xc2c1318a00856b 0x38a422382491202) (w 0x21643fa859110ae 0x1ebc42d81cd0d76 0x21843e982b50926 0xad60e685ff0d76)) (q (w 0xad4315c58f10b5 0xad42c9885a856b 0x2fbc496831e856b 0xc7e1bd884d10aa) (w 0xad618f89350569 0x2dea0b6c3a502d9 0x158410785c9102e 0x215c2f48901175e))) (q (q (w 0x186c4f487670fea 0xe743768629142e 0x1eac2ab884b10a6 0x18ac42c431f88ba) (w 0x133c3568575063e 0x170443084c1098e 0x211c23c885f0eae 0x218218fc7d30bfe)) (q (w 0x212423c8757065a 0xad618f87d3056a 0x212c3fa88530c01 0x186431086710df2) (w 0x11e43e982b50072 0x215c35588b0856b 0xad615a891e863f 0x3074196c6f50c35)))) (q (q (q (w 0x217c2048a828bff 0x1aac381460188f2 0xfd45f746ad8072 0x218406d81770c02) (w 0x11241b1835706b6 0x213442a8d6d19de 0x1ab448a82b5029a 0x36e15a814d08f2)) (q (w 0x111c2be8b9b10b5 0xd5c43088491ac2 0xfcc2fd876306c6 0x12442498a0b10be) (w 0x11e44268855125a 0x5de06d82b5029a 0x47443082f71505 0x126406a83cf06c6))) (q (q (w 0x37c67784490866 0x11e42e087030982 0x217c01c82b5029a 0x25a08ec17701b6) (w 0x136c505843307ea 0x2fd424b849514f2 0x53406d8177023a 0x25e15a884d10aa)) (q (w 0x4f40bf80531035 0x3cc2e081730c6e 0x1c1c32585ff01da 0xd8c15a40db8c42) (w 0x11e404b88511dc2 0x216c68a8386812f 0x218454182f706ca 0xad423c884906da))))) (q (q (q (q (w 0x34c428411d90be 0x20241a0813f0b4a 0x283c42c8939041e 0x171c2e2886110b6) (w 0x15f418683110b86 0x212c3fa88530ade 0x1d8c42f8847056a 0x1864326861b13d2)) (q (w 0x17ec23c8629142e 0xb9c2c785e881a7 0x1b6c30b843b0a2e 0x214c33986450e66) (w 0x1d8c23c884b0fea 0x98c64241778bf6 0xc4442d81771d96 0x34c05285fd061a))) (q (q (w 0x17ec361811d0b82 0x24cc04b847910be 0x1aec1fe8564812f 0x17a429d81cd0a3e) (w 0x168442b859310b2 0x1d9c42d85910b1e 0x2963148a170c36 0x2102069c6ab100d)) (q (w 0x11f42e0411d87c2 0x130413c87a302ef 0xff649d862884f3 0x23ec2d0853b1a56) (w 0x164c16980391086 0x9e40bb85870b22 0x5de26082d30072 0x335c0bb87730eed)))) (q (q (q (w 0x1e240b184b882ef 0xc0c65e846084f3 0x1bd416980390bfa 0xb4c01c847d0c36) (w 0x179404886368867 0x27e404580ef19e6 0x23ec6db889110f2 0x22cc47688211206)) (q (w 0x1abc34a86cd05a6 0x73401c84330c32 0x101c21382d30b26 0xdac2c78cd704f2) (w 0xb4c1b08cc10b86 0x20f2048c59102ee 0x136419c824119ca 0x6dc04882470aa6))) (q (q (w 0x33944da40918b0e 0x5de1208587036e 0x219c13cc12f101d 0x2441b081770fb6) (w 0x4a4407417789ba 0xe5443384bd0867 0x101c62a4449872e 0xa5440785ad0252)) (q (w 0x15242c981cd1226 0x170c0db82d30a76 0x112430d89e90ece 0xd8466085910b1e) (w 0x9042d0809102ee 0x50471441778b0e 0x23d2248c8630893 0x1f1c501888b0bde)))))) (q (q (q (q (q (w 0x193424882950682 0x163c0e686190d5e 0xd841b582d30b26 0x2462c8809102ee) (w 0xc620bbc549181d 0x115c2eb44998822 0x19dc322875b0e6e 0x38a422bc2f905fe)) (q (w 0x8cc309886d0ff2 0x12f630d89e90ece 0x15960e382651c6d 0x178225ec3610979) (w 0x163c2f684bd06c2 0x12f41b08862897b 0xd8424844bd86d6 0x12f41b088708923))) (q (q (w 0x12f61b582d30922 0x115a2c3cc1f101d 0x654466858f192a 0x28741a08303026a) (w 0xa54119861319e6 0x1d9c30c864d0d9a 0x12f42c3861b13d2 0x203a2d0c09106e2)) (q (w 0xdac2d08883026a 0x1f9a2d0c4bd0122 0x163c181845709ea 0x1f343eb87e11c52) (w 0x1d9c4f485870b42 0x8cc30984bd0c36 0x12f6048836b06e2 0x2362054c0a91105)))) (q (q (q (w 0x24ac6794135826a 0x164425e45878b06 0x161e1818586897b 0x84209ac1350fd9) (w 0x84666b85c108f2 0x168612384c10aa6 0x2a42d08ead0269 0xdac1b8809105a6)) (q (w 0x38a2054c33d097a 0x163c46b86bf08aa 0x2a41b58593039a 0x154c19e82108153) (w 0xb4c05482470982 0xb4c24840a9897a 0x1682054c0a906d6 0x12f416980a906c2))) (q (q (w 0xcac198800e8153 0x58c06087a8826b 0x1dca0b1c6bd03b6 0x21543bb884d17de) (w 0x109c25c8a790ec2 0x216c239878c8423 0xf2c033806110aa 0x8443a986510fee)) (q (w 0x17642dd8a790762 0xabc3718427109a 0x21543b0816303b6 0x12e41a581da80c3) (w 0x846213885502c6 0x1b043fb8d7100c1 0x213453c8bef0ea6 0x58c0ed82af084e))))) (q (q (q (q (w 0x345c0c7406190aa 0xa43c680a10146 0x5fc06f808508ee 0x13c438a866702fa) (w 0xfe43a986a908f2 0x5340a884eb0e1e 0x109c2ef80610252 0x130442a81630dc6)) (q (w 0x19c458a40a38c62 0x13c426c871f1afa 0x1c3c3a984790146 0x21540b1842702a2) (w 0x1843b240a38982 0x4a405140618c62 0x193a030c21100c2 0x1dbc2d840a381be))) (q (q (w 0x216a1b5c5fb0423 0x2a52030c06119ae 0xc7c01c43f985ee 0x2fd45f7859108f2) (w 0xc7e42d884d10aa 0xad2239c1890f19 0x2144589886106da 0x37bc3d7449188f2)) (q (w 0x212406d8039125a 0xc7c361885f0922 0x214c23c88510bf6 0x2154426884b0fea) (w 0x10242de870c8923 0x56c42588530c02 0x170430d8929056a 0x25c239885f08f2)))) (q (q (q (w 0xad442a884d125a 0x11ce18f84910946 0x1e32248c31f012d 0x11cc24e8491030a) (w 0x25a18fc31f056a 0xc7c0b682b5030a 0x9fc05240978f1a 0xdc42c2836f093e)) (q (w 0x1e3418f82b510b6 0x218415a836310c2 0x163c3d585e8814b 0x185442b416d90b6) (w 0x25c2f688590f56 0x287c30d89e90ece 0x37b439a816d0c3a 0x214c589839d0dda))) (q (q (w 0x29423c85c1099a 0x15fc1fd40979096 0x1e3403f809707c2 0x170442884c110b6) (w 0xc7c15a84791626 0xb141594097814a 0x5b64f4861a814b 0x33ca13fc0df0d8d)) (q (w 0x35bc31042b38606 0xdb413c87e2856b 0xe7617b83e4863f 0x23221f2ce290252) (w 0x375c74c43fb8512 0x111a239c1b91192 0x32e4289851114ba 0x12460db81b90366))))))) (q (q (q (w 0x239a24ec1070d15 0xca44ba44918922 0x215418f8472897b 0x1244023835910de) (w 0x124419a89e2863f 0x13d420382e688e7 0x2a0c23c8d070c3e 0xc7c41383a90b8a)) (q (w 0x1644377858f11c6 0x6e40d981b711ce 0xfec16e431f8bda 0x71c30c86af063e) (w 0x6cc0db85910dde 0x124402388550372 0xc7e4738593039a 0x11cc5da88ef05ee))) (q (w 0xea63cc849111ce 0x71c17b891b05c1 0x164437786190d5e 0x20e40dc81b3036e) (w 0x11c42a88e70b26 0xd9c3a90922 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1121499123901980838),(11,98967590600848),(18,60452784991338113027678348),(19,40686628233238),(22,1121515066619011186),(24,131953946189999),(25,896319142465953906),(26,102816619323506),(28,14362787926),(31,1540297599927115798),(32,9187428918740993122419),(33,963872585039945786),(34,4381495708741934918596408827347078),(35,1581239),(37,1288149352678916118),(38,1135026965348057115),(40,2170465435548038785068587959926802),(45,70730646931578211273465906),(46,126456119214201),(47,121510666362994),(48,986406528108871734),(50,1139531664017686696),(52,986406527370879090),(53,114859759901112008570536001),(55,563012631691485198),(56,309515235402098413099905425434),(57,12766687287315840819219),(58,981884784526180375),(61,247614908891685834341392400390),(62,100617059360889),(64,7564029863616033464461),(69,463903200903553035),(72,1139543211574140983),(74,104581381609640743268221020),(75,119309226369078),(76,157233854144537),(77,1026919683100868776),(79,193522435842136),(81,1237018),(82,102266796662899),(84,139104395567159),(86,66524816007216),(102,747786514375157185341655736334),(103,69822218379288215059652634),(104,7505387883296789250697935456788507),(105,117659959230511),(107,1382802750310584181911351040286974821047517218),(108,1098999819543109746),(109,34760307072611281124474914),(110,3732409073848838952774638649884808),(116,1080963976328306711),(119,11437373171306787553299),(133,616563056342643179739413627014),(137,126458670014677),(138,104581381609640745281486940),(141,9187523502580646174871),(142,8670960626972464095346),(143,132503701987442),(153,916146359274931756155043266610),(154,8412584594056007590027),(160,9150449853955188408377),(171,5050891988524341946570840460206194),(172,120409610993820),(174,981868283596857368),(175,1135026965750415424),(176,8080511648040630501465),(177,68917110632761708053446770),(178,1117019163707261062),(179,2351296),(180,1035927981531652239),(181,247725470450499606),(182,371),(185,1747451637243011138),(186,1288161447038353455),(187,9187564045973415370897),(189,9335174026812032729202),(193,1745010702),(198,131956026589211),(200,15791237168294919626778),(205,873790146729820294),(206,15503671354),(207,873796743799586950),(208,124804368777350),(211,14905419600110310195234),(212,626472923923307568365598613618),(213,12618090917005437362198),(214,873797843311214726),(217,1876153),(218,777520040665255826518918438959),(221,1288149352678916110),(225,13208413748962376736809),(226,856725237389530740534217719834),(230,1425454),(231,10847144907794660253702),(232,10847144912192706764806),(236,75263048690874751508447377),(237,1017933926738837618),(239,616564265785070719723181252782),(240,34760307054594130278694918),(241,55919534564749182701256838),(242,950359589014364275),(244,1612345298024603689),(245,9335110971468977643707),(248,1139547609688113266),(249,1017931725836279922),(250,842273745968218226),(251,1117024664419754118),(254,869295894494969993),(255,1837523629655998489),(256,1121528811319795827),(257,3689758678595844456477),(258,128102769434758),(264,226507784880220),(267,307042076919259308607722897414),(268,10994520702001000833034),(269,262473513392673069347169959946),(270,10994736881380184383498),(272,1135035763588563019),(274,6494033124651959435403),(276,1058448728716075162),(278,282270278373169389826809610246),(279,1053962721878720659),(280,4206308057702554296338),(284,1139547609419292786),(286,9150404801458388541468),(287,70730646814484620961644594),(290,76171514141193877023252652),(291,1139547609687761010),(292,35737282355225),(297,1414190210337841178),(298,15238852613418789494818),(301,9298240005717674057815),(302,3408064),(309,1925166),(311,869295894897696928),(313,9187347839653445312657),(314,1121528263040491673),(316,63225878470685),(319,130872971774374953070288910),(321,626472923923406661850783613042),(323,131957100691503),(325,14351864157160289263626),(328,9298276030114096889970),(333,11289668611578937106450),(334,11289920813158069854226),(335,282270278373146871828672757766),(338,74962293070098423421968552),(339,287),(341,102816619585650),(342,100617327632498),(343,102816350888050),(344,9187496482082192269426),(345,175929981149239),(346,47834259308566),(347,837768498751094899),(351,117279012911864392695742502),(353,3506368),(355,1925264),(356,1117024661869609017),(357,68727262249052),(358,544999332760977464),(359,14832279698),(360,1441220608355999799),(367,11437499272096421175318),(370,6107389966),(371,63779392733266),(372,96723216136084338197930039),(373,9335169515515353694236),(394,68727597850653),(395,614054529363309102598229131288),(396,63779392602162),(397,10588822941716588077070),(398,9335174029561080242357),(399,15368921144),(400,1288149349859303438),(401,64987511238522682488291475),(402,1414193508872790042),(406,343),(412,16376160370),(413,1139528917520367730),(418,5838921754),(419,414381199000289302),(420,175926222954521),(435,16644431992),(437,8389558364),(441,626472923849592648565219623026),(442,5111711971772808855189187672096916),(443,8080637785666051260531),(446,1441220604597829680),(447,710607809089796826395838750746),(448,6107512851),(449,1139547609016713330),(450,409875400350056518),(452,1022419930287661190),(460,76473745654662473360932978),(462,100609273831450),(463,1035946124077547667),(464,842266599142613106),(465,563016481593196636),(468,1876121),(469,1035946121862733938),(470,563013182521303127),(471,9335038907827223019674),(475,9187559539076192723097),(477,1765467134794194950),(481,1121523315976364201),(482,126457260597382),(483,9150553451042148909206),(488,1121496923670519943),(489,3874275651231588646946),(494,1558304301049856011),(495,1486246157188947978),(498,100615716347963),(500,68725584355387),(501,60150553536432805996773516),(502,128656552321162),(503,869295894763348113),(507,58034933298061260633505928),(508,175934276608065),(510,359),(513,13208918158718316372006),(516,1116998272919207993),(517,68916852360312683276427378),(518,11437499272096353927190),(519,22414909487),(521,180238),(523,213313578180652),(524,12470404365078758055954),(525,12470512451469814947858),(526,12470512453668838203410),(528,1121522765482598514),(529,120410819158130),(531,120410953375858),(533,118211661160562),(534,120410684416114),(535,69521278381151396816289907),(536,981902380739747986),(537,85219869155383),(538,9187460449436949430387),(545,562998336295469085),(547,532528),(548,9150449853955188465722),(549,124258908258418),(551,12618608874393092939858),(552,75264635367604908268863682),(553,14362820694),(554,9150639008432972570679),(555,33801217365467661710456948560858443338369357676578),(556,211692274780913678),(557,9335020892325443477618),(565,916151800548483178192161366066),(566,16107700272),(576,13872496542762007986201),(580,36271464338121268625162264),(582,9298280541962477576307),(584,1876160),(588,522480784801194034),(590,7932937721842857205875),(591,819754099772031030),(592,1837523629521780761),(594,8670956121169920614514),(595,76473192009125538680750227),(597,4612203982968177778714),(598,1558296054712188943),(600,869295894897623185),(601,1035948325248360595),(602,8117553796211801292946),(606,1121523864993980569),(613,563008783400542234),(618,385050),(623,4021867618219774509090),(625,252231818856939542),(626,15054128499942016876610),(627,1892547),(628,986407080079573106),(631,1932094823783940111),(632,23623073880),(635,194620672491619),(636,767614100285683728870908674075),(637,194621209395299),(638,134154512908402),(639,69520134538887693346340978),(640,15436898419),(641,15705333875),(642,139104932995265),(647,124806650757288),(650,1053963273782313099),(652,14497276099),(654,1017933924591100018),(659,76473745650164369412382834),(660,7158178972145177116786),(662,134705409843314),(666,193522167414871),(667,1035937327380496551),(668,118210990121095),(671,197919140266024),(672,224308425990184),(673,4624936620792319960538468557439124),(678,960756330244797695202607767586),(680,1117024664621465800),(681,139104933027954),(682,6368939089060275454118814315561000),(684,1139536062601035915),(685,1080965627676819609),(686,1121502421430042769),(690,3991996743188942522144407795173868418730655778),(691,100065222516762),(692,1693419988130136120),(693,128108541304966),(694,2312442299146564760276648040136722),(695,1693419987324829752),(696,8670992143371883397274),(700,4021867618219438964770),(701,200119438647340),(702,1693419988130267224),(705,1693419988130267192),(707,544999333566095415),(708,1711436585663037532),(709,9335151511563212128460),(710,175937968144440),(717,208915598770268),(718,16107700280),(719,1080982120351064202),(721,76171477238713925323776114),(723,208915598835820),(728,208915598835804),(729,463901551636111385),(730,7121235930108675588232),(731,8043645190834743615543),(732,1139547610090717298),(733,986406529451376754),(734,13872496542212319518776),(735,9298280537014675341427),(736,753752),(741,981886985562406939),(743,68916852234211894783967389),(745,36272091640008663909163026),(746,76473745596113477034147954),(747,921139219441970303187357696050),(748,1017933926604423282),(749,1121520566325100658),(750,11807033231835982643265),(751,9298276030116244635762),(752,8634112156672665083962),(753,30790016974870),(754,64473683330876377718920003313610309666),(755,9335169523761758765171),(756,8634112154473641828406),(757,1135043461982617780),(760,1139547610761887858),(763,842273746773524594),(764,414381199403401242),(765,413),(766,66528238829624),(767,517963990832963606),(770,4612208486565657526298),(774,1121523865061097589),(779,13873572905823675138136),(780,432),(781,420),(782,416),(783,1035946675981140168),(784,428),(786,1974287),(788,424),(789,15772074038),(790,58830046847058),(791,216198623455789070),(792,124259646742642),(793,8120705080),(794,68727597662273),(795,14351864145614343323654),(796,14905446625006609326090),(797,14499438098204019736582),(798,14647012050793696149510),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,3449143),(804,396364600662237198),(805,3514655),(806,3547451),(807,213014),(808,986407080079966322),(809,1135043460169924701),(810,986406525491798130),(811,1053963273782337650),(813,1825580289944514897476308764278790),(814,3350811),(815,104580717175522187203534930),(816,12765664862997775466555),(817,626472923923375135006473601138),(818,29058670640),(819,3383583),(823,1540347077950373975),(824,3547423),(826,626472924403031014418811519090),(828,1666451723256750181),(829,13097638680886774136866),(830,1139547609419415666),(831,3186983),(833,819738705199775883),(834,3350823),(835,3186987),(836,972895730502393991),(837,6863013050369096867955),(838,292760367212609550),(839,972895729294139506),(840,1121515066753458290),(841,30226576958580901925699590),(842,3547439),(844,30225064172451068622733346),(845,517970588104065111),(846,3186995),(849,3350835),(850,76473745596093685287944306),(851,76473745654669071034810544),(852,9187464955233519591538),(853,117659959230487),(855,3547447),(856,616563056268892237742038507655),(857,175937968144432),(859,124259378307186),(860,990912325082046578),(864,571997215002210520882378014834),(866,53199119357155448965939336),(868,292760367212576782),(870,3547457),(871,569508639874179046496250413171),(872,626466576767674249174655221774),(873,3318099),(874,3318109),(875,222657816199234),(876,8412584594056007590023),(877,224307083640898),(878,110025605586145804856934443),(881,1017933926738862194),(882,69521277971263347786997807),(883,3481935),(884,3514703),(885,3187027),(887,1035926881885814886),(889,6863013045421294633075),(890,3449175),(891,12885286934),(892,3514711),(893,1121499123834757255),(894,1414189110826254383),(895,1121520564580032626),(896,58337570698438026057629811),(897,986372986695770134),(898,65289927034732198289293326),(899,3514715),(900,6899902034917157068915),(902,37480390175752495332605980),(905,131951194357894),(907,58034933298057412141482119),(908,193522435817501),(909,3514721),(910,16443482227),(912,1116972981198831736),(913,208915598835803),(915,3383655),(916,1035927979517403175),(917,157233853972505),(918,9335169526510470668403),(919,517972787932479526),(924,1080990366620311591),(925,1139547610090455154),(926,68727262109784),(927,69521204589650608743833750),(928,9335174025712857014459),(929,1053962721878532243),(931,76171477238698530483658866),(933,563016480049553473),(934,1053922586415644778),(935,157234122432534),(936,1049465171511795922),(937,986407080079450226),(938,9150620994039631102016),(939,8389328925),(940,27649384496),(942,4427745561524495204404),(944,15705358563),(947,3449191),(948,76473745668179320563572908),(949,1859759),(950,107214867447922),(952,542279700448223087761007190156),(953,16645005533),(955,1099002568590942322),(956,76473745587105728426328178),(957,1135039055613829235),(958,842274297670066290),(959,842274297670320242),(960,138555109695602),(961,9298280536463375671411),(962,1139547610493157490),(965,139104328573096),(968,199027308847139),(969,626472924218563573680977756274),(970,1441220604597821493),(976,3959832602),(978,1080990366620311594),(979,1049459124130234482),(980,8412701704137785655410),(981,15503638582),(982,4966629390),(987,106115020226720),(988,435578046347548528560927475474117658091526),(995,58827831918639),(999,1585335796432035869),(1000,8338910223695174844530),(1002,990912327095312498),(1006,517972787932512298),(1007,26391433527334),(1013,50583642497083),(1016,206716307021912),(1017,963856092365529116),(1021,50033684881430),(1023,864771402066083904),(1024,463901001410535438),(1025,1558304301049856059),(1026,8634062633022300176498),(1027,385046),(1028,3959767066),(1030,69520318997255801788555286),(1031,63225878470682),(1033,569517404697096771140521738355),(1035,299613227610234528381664591906),(1038,569516196250901509626647462003),(1039,9150638968851158327395),(1041,66527433523256),(1044,6863017558368448749683),(1045,6107389974),(1046,7785363769252576936051),(1048,69521278376613707965841523),(1049,35737819103257),(1050,8523364138790316728434),(1051,1540278906819895321),(1053,5132066196407620016681475903127746),(1055,463901001343385614),(1056,990912328974811250),(1058,50583642456090),(1063,1044962120431878259),(1070,842273747041992818),(1076,963872582959571002),(1083,70730241085215083955568755),(1087,4362534960),(1088,76473745587107379573063794),(1091,12323506033797517328398),(1095,1139547610493419634),(1102,8120926233),(1103,8633918497494601515146),(1104,1121515067424546930),(1111,1135041810433212531),(1112,56630755123222),(1114,58830449360938),(1117,48384350666774),(1118,9298280537012527595635),(1119,6899902032168378056819),(1123,981904029939548275),(1125,1711436585663029293),(1127,36574212351400235089158162),(1131,58827831894042),(1135,64985297241889630476386318),(1140,8670956105778502656114),(1141,8412526042863006523531),(1145,55616380669045303061651592),(1148,72542633546340757733335062),(1152,517973337956999210),(1155,1117012560395837527),(1158,1558361476728315963),(1159,517972784979550255),(1161,7261682063565781206096727329161263),(1163,2629919),(1164,579425458704555253046377447483),(1166,7261682063566002567025611843829807),(1168,136355549216857),(1169,157236270161942),(1170,10552654622728702066710),(1171,2941215),(1172,3449209),(1174,8412692696941886718105),(1175,3383599),(1176,1819518574713471015),(1179,1711436585663037469),(1181,3481959),(1184,1558296054712647739),(1185,11142297321521979711530),(1186,828762948495417479),(1187,131956026343517),(1191,1585403424383631452),(1193,108205613165563492789141574),(1195,157236270161934),(1196,1080956830509482038),(1199,282280554095039643588122443794),(1200,11437526296992653131814),(1204,12282405014),(1205,539769060099315557196938428422),(1206,157233853964302),(1209,4611978784842518511658),(1210,1121523864993988761),(1216,7748497304351115518041),(1217,1085473625417785504),(1219,707150362641645626),(1222,3416379),(1226,1134987379708313724),(1227,3481903),(1228,14765744323),(1229,1080966172868272179),(1230,172635338530842),(1234,2810143),(1236,252231819058167830),(1241,1040432131183337622),(1242,9335079443522806939842),(1243,1117010367546597430),(1244,3416445),(1245,1121530462063755417),(1247,1121496924475826326),(1249,213311967363138),(1250,50583440990256),(1251,12766227891575069573179),(1252,26391433494550),(1253,14430003350),(1255,3416411),(1262,1035930179346415643),(1268,3449203),(1273,2170465435547780508135207559380998),(1275,3416435),(1276,11142315338119445266446),(1277,13651153631026661179442),(1279,1116976274834137143),(1280,4575283451229607624738),(1281,9150639005139001606187),(1283,13208332681418425950255),(1285,8412701696994047139994),(1286,8389558363),(1287,1139544862318485724),(1289,76472970792326687528386754),(1290,990912328639144083),(1291,3481963),(1294,1414193508872806426),(1295,3416427),(1301,14698438810),(1304,960678044181140015910979174434),(1306,118211594215559),(1311,8634112159971199967296),(1312,1139547610493149365),(1314,9187577558973267247304),(1315,1914056233065988110),(1318,8486326530506415587462),(1323,7261870236196289693586831184281622),(1328,136355549724761),(1329,1121530462131003561),(1331,1139539913039519898),(1334,136905573990569),(1335,118211594494102),(1339,1026926829188128907),(1340,120410617782426),(1341,157236001456153),(1345,563016481593032760),(1347,1040449725516931207),(1348,157236001693743),(1349,68725584314442),(1350,30226503176130747173060614),(1351,157783878352922),(1352,1053963273782313164),(1353,252231819058135054),(1354,175930249584696),(1355,172627285393437),(1358,30226503189645944101617670),(1360,1558314197728321562),(1365,203417369329699),(1367,1121528812863414441),(1371,1540287703315832914),(1377,856689267492560266756656152582),(1379,5050884557557899726109563908374667),(1382,102266997989527),(1385,118761685926023),(1386,1121530462130856089),(1393,157236001693722),(1394,37481017459632091190280244),(1396,123623216985055448724119566),(1400,1396163716999209010),(1408,136897587011649),(1414,1121514516997619865),(1415,76473192009122789901680778),(1417,8389353560),(1420,986403780672577675),(1424,8389140528),(1425,1288079527045947421),(1427,40686628061198),(1428,123623216985055448723996682),(1430,119861331779735),(1433,12507189738243388162054),(1440,968376736571383955),(1444,118761685434439),(1451,1666466560019808338),(1455,157236001693710),(1456,1540279456910983183),(1457,16616688715104353277841031299877453839),(1458,6368958896100904042723409526079528),(1461,157240565358647),(1462,118207567044691),(1464,1558314196654506013),(1466,846853145309220565352855535686),(1468,4206308056053152636946),(1470,1121523865061089449),(1471,1026942225639629000),(1473,116006866083914),(1487,15089733908562725429258),(1488,14942159963120948363279),(1493,1378133375638200343),(1497,19193749530),(1498,1085473625417654417),(1500,7564079388915934544008),(1501,1288079527045980215),(1502,68727597850716),(1503,1441220608355999797),(1504,1040450275608019079),(1506,1396214294534086678),(1511,118761684885527),(1512,1666466566462398514),(1513,14351864159359312551942),(1515,120960977158219),(1521,8412710713539151020189),(1522,1139544862318362829),(1524,1121523315238314134),(1526,1540294300318351379),(1527,9187505488733838868674),(1530,9187505488733100589209),(1531,1121502421899804825),(1532,1116998823010697336),(1534,1121523865061171353),(1538,102266796662930),(1540,1338782651207984607975840436797446),(1541,13355924648406880313355),(1547,1121530463137489065),(1552,1892398),(1559,15089733922307694616582),(1560,29922832695026112912244742),(1561,14020966716625669070901),(1562,117269494144196338226946082),(1563,14942272563556993163270),(1565,122105197422654854925770786),(1566,102816485294234),(1567,106114214731921),(1569,981904030141407378),(1570,120960977551507),(1572,8596975459854200217740),(1576,869296444452053046),(1580,8412701705241055789210),(1582,873796744135131270),(1586,1035946125889290374),(1591,562985691509047338),(1596,2089335797133173826439968242941962),(1598,15369437304),(1601,11437499272096421175334),(1602,1974318),(1603,128107534688406),(1605,69823878784448976383066262),(1608,123323642009937538569273382),(1620,131953878859803),(1622,12323506031598225670158),(1623,163425616307353245215308726278),(1626,564559297937638673671957897362),(1627,837768498281513018),(1628,864790096045736000),(1631,995415378779332754),(1635,138553096110173),(1642,1053962723422060682),(1646,7969961829223346929810),(1652,6174736449),(1654,1558304301117038618),(1657,21475369016),(1658,13355929156955920621615),(1661,35737819283481),(1663,136353804386393),(1669,6752183951195412414550),(1672,1121514518809747640),(1673,1117010367815032890),(1675,7121262966551994310710),(1676,616555801939071663091001532552),(1679,175930249584688),(1681,102265051635847),(1683,13208386729564038815782),(1687,1035946121862627411),(1689,1135033558256771143),(1699,1630361895557619754),(1712,9150404784419448447030),(1716,15089733908563463725062),(1717,123615100178949695544115210),(1720,1058466323049701515),(1726,8412710711340798935190),(1728,120410617364555),(1729,968375087236792467),(1733,1139531116342124698),(1734,104580717454782197068726298),(1739,1121521114201645228),(1743,1053941280395296874),(1744,1026919682631098536),(1751,481935743770910742),(1753,963872585039691799),(1755,9150620988537844391975),(1759,183623408468015),(1760,1504258906229653551),(1761,1396163716999208998),(1762,1288061932712206361),(1767,1121523315305357481),(1769,19193520150),(1771,950361788171845811),(1781,29058670648),(1784,1837537374155546690),(1792,12470512453119216607250),(1795,8389140536),(1807,792729753094307879),(1810,2028401909799496433888709266702370),(1812,532536),(1818,157233853874183),(1819,59485386955573298366970991795922845730),(1822,108816532174561988472799270),(1824,1515585),(1835,1121523314298642585),(1839,2028404388097315963414624241598479),(1842,9187527987488173162550),(1846,247614909666593205572736204806),(1852,9187577548526832779416),(1856,157236001628185),(1858,1139547609419391129),(1862,1288161447037820942),(1863,1121496924475826199),(1869,1966275),(1870,136905573605465),(1871,7158165463545855164550),(1874,138553096011869),(1875,131956026343451),(1878,8120705079),(1880,68916815340722098231640220),(1881,1837523629790216221),(1886,1837523629521952834),(1893,21475369008),(1894,1121528813870317752),(1895,981902378725490711),(1902,1288129558650478606),(1909,9187564034427402395801),(1910,1121528812796190873),(1911,118477903405421912725274630),(1912,68727597654081),(1913,166029410197518),(1916,65288783476248604570755222),(1922,55616823422429918951276689),(1924,8154384206473894936712),(1927,1612345298024849446),(1931,131953476337832),(1932,1080910093547307048),(1933,1135035763588415581),(1937,1360145915297783846),(1952,108203104088588605979025455),(1954,157234122432526),(1964,1080992565912002603),(1971,157240296693789),(1973,981883686357368922),(1974,131956831084615),(1978,1117012566838542363),(1985,138554572505181),(1989,131955757875289),(1990,1121502421430018193),(2005,981890832914423898),(2018,23689814038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576540 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6cc63e8309063d 0x11c42a83a90f7e 0x154c52241b38922 0x1e3c4a08796836f) (w 0xe9c2268a448373 0xc7e0618b2d0862 0x16d2176c2f705d9 0x3c1d4c79f04f6)) (q (w 0x24b403c836506d2 0x42408680110232 0x1e60d98047000a 0x42408b818703f9) (w 0x29da08bc047000a 0x45e08b81198366 0x45c09383690269 0x11c0028109030e))) (q (q (w 0xea203cc1b300f2 0x1e4088811902e2 0x1e602380050212 0x260a088c0930305) (w 0x4640c381178662 0x11c002810900f2 0x6cc5f78cdc80f3 0xe9413b82a48233)) (q (w 0x7f60d983b082e3 0x26d213bc1b31259 0x6cc00742a58366 0x260d98008801f) (w 0x20ea1d4c1b317dd 0x6cc33143b18366 0x10c60d9867487f7 0x2fd2226c1b317c5)))) (q (q (q (w 0x6cc04d44738366 0x12460d98c588137 0x322a288c1b31425 0x6cc65a45138366) (w 0x16160d98b7e8aff 0x1e4a2d0c1b31af9 0x6cc3d445a58366 0x17be0d98eb08b6b)) (q (w 0x2b1a300c1b31b41 0x6cc50546158366 0x15660d985588cc7 0x1b02205c1b30815) (w 0x6cc36846738366 0x173e0d985ce8ceb 0x150a0d4c1b30351 0x6cc12245438366))) (q (q (w 0x42e0d9810a848b 0x1ac233bc1b30db1 0x6cc35246ad8366 0x17560d985d48d4b) (w 0x55a141c1b30505 0x6cc47541578366 0x4d60d981348d63 0x10720b1c1b302c5)) (q (w 0xad421c80b71666 0x13c04783b51162 0x1d820d9c4130c9e 0xb6443f441d8e82) (w 0x1884374840e8d6b 0x73410988b4881f 0x1aee4328391071a 0x229a35ec77309f9))))) (q (q (q (q (w 0xff429246bf8b1e 0x228c2c9882f038e 0x1b061c8838b0b22 0x22aa0b6c16d0b5d) (w 0x14b430346c18d82 0xe2c19684608a5b 0x3a3c459432d871e 0x11fc23e82b50f6a)) (q (w 0xaac1c7838b065a 0x20ba196c6c11096 0x2c9c04984618b26 0x22ac1c6838b0252) (w 0x37c01384608d8f 0xe341c586c70b6a 0xcb435d44619156 0x22542c78593114e))) (q (q (w 0x2a2a196c8ab08c2 0x1d1a230c38f071a 0x1aec35f46c78ed6 0x131c3ec83630b26) (w 0xe3416187070952 0xcb444c8047071e 0xea235dc6c11096 0x1afe2a981f117ca)) (q (w 0x226435d8461116d 0x5b2196c8ab065a 0x5b6196838f0722 0x186c144876712a5) (w 0x111c43e416d82da 0xcb6360884b008e 0x165c10488b5114d 0x984128882f04be)))) (q (q (q (w 0x21429281bd065a 0xe2c30d84130ece 0x37c4518391071a 0xe441c588a302da) (w 0x20ba0b6c6c11096 0x5b60b6840f0b32 0x2a42196c18b17ed 0x4f40bf438b89d6)) (q (w 0x3846b5438d8112 0x4e45cf438f82da 0xe341c7817d0826 0x1ff444287b303fe) (w 0xe460b686190ce2 0x103e2ab8a3f1169 0xa12230c05f0d7d 0x22012c0250482))) (q (q (w 0x37c08842418df6 0x1b1c0ea81cd0bee 0x4463be82410012 0x7560be891719e5) (w 0x66c68582ed01be 0x112c3e8839708ba 0x51409483890ffe 0xaac0238149029a)) (q (w 0xd8c1ad835f0222 0x17241e941118252 0x19120a2c56f0ad2 0x144a0a4c26304ca) (w 0x66e1cf8429020a 0x54a120c41f03f9 0x5f20a9c4bb188a 0x1a4c23142ed951e)))))) (q (q (q (q (q (w 0x370c027822c8713 0x1abc5718b5f05c6 0x104a116c16d0ce2 0xe7e30d86f516c2) (w 0x22021e9c8070399 0xc04703456f8d6e 0x1ade05688608bef 0x1aee0b684c315c9)) (q (w 0x1afe11d82651401 0x1b062e084c711a9 0x17762fd86c30bb9 0x5b426a80550515) (w 0x234128822c8d8f 0x3d4209861910fe 0x3c40e58a56845b 0x1b6627684a88da3))) (q (q (w 0x147e28485070a3d 0x1bee26081f11e35 0x64c0cc8f0f1021 0xe761ce8e288e1f) (w 0x5ca139c18b04e5 0x192c399c38d0516 0x1d060b686210b82 0x3c4202863b0775)) (q (w 0x5b431084130dd2 0x1d1e26085348777 0x20d42cc81750399 0x251a153c101054e) (w 0x2a2c485862d06c6 0xa9c23b84070eb7 0x23fc46a83d70782 0xd6448542a78b2a)))) (q (q (q (w 0x53c0a887128ecb 0x1c1258a4c8f13 0x1dac0e680c5017e 0x2d8c7a240c58a3a) (w 0x192c147823503da 0x1e84404859d08da 0x239440c86210c9e 0x14760b687e910ea)) (q (w 0x4a40558047018a 0x21d2062c147029e 0x31442d814f0866 0x2fe05f83aa8867) (w 0x2fc3b5c3451189 0x10cc062885b0252 0x3d140498c20817f 0x53c43a86210c96))) (q (q (w 0x2fe05f81470fd2 0x3b2c67981ed16c9 0x227a062c6cd0c9a 0xc2416641478062) (w 0x130423c848f1212 0x242449082cc8867 0x1f1448483090982 0x17ec108890a859b)) (q (w 0x13f42e182cd0706 0x13042da80fd0182 0x84621680bf0972 0x2fc0748f8b0e05) (w 0x3a642d8211118a 0x49c0fd82431e2d 0xf405380a11a32 0x113406a879f030a))))) (q (q (q (q (w 0x104c32780851952 0x3a407a801508e6 0x10b405f84b914f2 0x28642d8211118a) (w 0x1c0a074c5c306d5 0x298446280f5017e 0x3a427e41fb8422 0x3a6485842d055a)) (q (w 0x28642d80a103f5 0x3a41c18a610b81 0x2fc20584b90982 0x28621680a1055a) (w 0x1c29485710895 0x10b425f80a1002a 0x227a074c00d017e 0x3a422587610b32))) (q (q (w 0x28400a80070a52 0x28600680bf085a 0x22ea074c5351211 0x104c7c581fb8802) (w 0x84646287c501ce 0x2422121cca90f41 0x136c2a18bbd0652 0x61448583750982)) (q (w 0x1e7c54b87e91b16 0xa2405f861d131a 0x3400a8c5d0176 0x28443a80c9000e) (w 0x282151c0470546 0x13c2052c2a3014a 0x1c5425c84c11f16 0x29406480bf0bf6)))) (q (q (q (w 0x1c2898c64814b 0x5462e80a5017e 0x2960648007001a 0x317453c85a10971) (w 0x2fc003800d002a 0x72c32042a38192 0x3d457882e31262 0x32a428e42cd82da)) (q (w 0xdd63618cf286d7 0x1006310864b1511 0xaa442d851d839a 0x3466a8597118a) (w 0xa8c05280bf0192 0x18440ec8204814b 0x11e47c582f70246 0x17ec38a84f11c52))) (q (q (w 0x20dc02087c48193 0x11c1a9885b1e2e 0x1be446280c9111a 0x51a020c4070c42) (w 0x1f7a064c00d0552 0x18a44cb89f91cbe 0x1dec2b4412382da 0x24220a3c90914c2)) (q (w 0x8243d241d98e8e 0x144c0cd8351040b 0x28520cdc24b017e 0x216c3e289bf03b2) (w 0x66c46280f51d02 0x17ec38a880701be 0x33520cdc6210c96 0x340cd81cd0452))))))) (q (q (q (q (q (q (w 0xf54656419b817e 0x1ba446284bb0b2a 0x8a40e680930c42 0xa8e0238e8c83b3) (w 0x23cc17b8337028d 0x6bc0d880a106f2 0x10448441478076 0x130438e82a50e8e)) (q (w 0x1c0d7814703b2 0x1c5405e80c30142 0x1f143cf85fb0ec6 0x5404982a31d02) (w 0x10a44628229039a 0x2fc310864b0336 0x30c4b48e8c8083 0x192c0cd8429118a))) (q (q (w 0x51e0e680930c42 0x51c78b822306a1 0x10605f82290082 0x119c7b684011841) (w 0x104064885b01ea 0x66c21488c5080e 0x29405f86210df2 0x32627a88fe8083)) (q (w 0x4ec0478e6d03f5 0x51e0b6864f0826 0x21d447288190156 0x66e46280f50082) (w 0x23cc13086c50ab5 0x1e7c3328185007a 0x3ec0068007013a 0x7da01ec047111a)))) (q (q (q (w 0x1dc204ec9b3137e 0xf40fe879f00fe 0x354065809d084a 0x11c07d861906d6) (w 0x1c108819b10b6 0x10405f80ab002a 0x242a01ec0a50142 0xdac6c58d8307f2)) (q (w 0x2fc0558047111a 0x1b0c01e8429014a 0x27602080a10bf6 0x6240ba84b10399) (w 0x23e43f4879f05ee 0x1f140728dc50bc6 0x216c14a86210c96 0xc8c06a82428197))) (q (q (w 0x27442d82950196 0x2840208875017e 0xf601e8429014a 0x351a04ecea70c9d) (w 0xbba050c3d70dba 0x11c44682ad1c82 0x14ac3c240a581f6 0x32e29380bf8e76)) (q (w 0x10f432685d30685 0x27c39e85f90e3e 0x21d41c1890b098a 0x235405585ed006a) (w 0x10ac15682d3007a 0x242a07dc68f08f2 0x24241e3833b1de2 0x2354215810501f6))))) (q (q (q (q (w 0x11c44682ad007a 0x1aec24040fb814a 0x24a447289090626 0x1c5404f84f10cd6) (w 0x5d64628a7b0cce 0x30c6cb80cb05e1 0x5d41c182470e76 0x27c260890b0692)) (q (w 0x199c361871509e2 0x3ec4628f8b14f6 0xab444680a50f8a 0x29601e88d5008e) (w 0x30e052876b10b5 0x13c404f82bd0d75 0x199c49487150ad2 0x32e0be89a90cd6))) (q (q (w 0xa24294834310e9 0x24a42b485c309fa 0x1c334866b131a 0x30c215800d002a) (w 0x5b439940fb9212 0x2354472881902eb 0x235448480cb01f6 0x29442d88e5007a)) (q (w 0x242c1b682c881f7 0x17044a384c501f6 0x3ee052803d11aa 0x24840c4c0fd08e1) (w 0x30c21580fb08f2 0x13145bc834681f7 0xe0c3e2890b090a 0x11c406f80c101fa)))) (q (q (q (w 0x235447280ab08f2 0xf4061842b08ba 0x20cc446419b81f6 0x1c5404f890b06da) (w 0x5f43fd86670fd2 0x124c0c441d981ca 0x3ec0cd81d90f8a 0x29442d80c30856)) (q (w 0x27ca052c03d11aa 0x5b431e40c382da 0xe0b6800281f7 0x190a0cdc16d0c81) (w 0x5b459441d982da 0x88e0b6870c83f7 0x270a114c16d0dad 0x5b436d424382da))) (q (q (w 0xaa60b686368547 0x1d72156c16d0c75 0x5b461b42ef82da 0xcee0b68c2e8647) (w 0x31e21a3c16d195d 0x5b440b436b82da 0xfe60b68d68878f 0x2e82212c16d1be1)) (q (w 0x5b4145446782da 0x12060b68bd28517 0x196a242c16d1d65 0x5b414f44b182da) (w 0x144e0b68ae8853f 0x85a250c16d0941 0x5b412a421782da 0x1460b6805084ab)))))) (q (q (q (q (q (w 0x3af2244c16d0911 0x5b4101452782da 0x13960b684e48407 0x7fa1bfc16d06fd) (w 0x5b43dc41ff82da 0x150e0b68c088a57 0x35a038c16d00e1 0x5b40b940d782da)) (q (w 0x1ee0b6807a82e7 0x6ca06dc16d01b5 0x98c2b2416d82da 0x10742798597039a) (w 0x1f1424984951102 0x23dc42d830105f2 0x18240fc85470efe 0x1b343938cf305ee))) (q (q (w 0x2714278871f0e2a 0xd644a38a6d111a 0x206447283630f16 0x128c48585530bda) (w 0x283448541b39626 0x3c5c53682390b86 0x6ca0fcc8a106aa 0x7e60fc823988f2)) (q (w 0x3a9a088c11110b9 0x16641e9441d86ae 0x1e242da80df092b 0x36fc61045478782) (w 0x1ba42a388d507ae 0x151e47f83b30c42 0x151a2b2c3e31631 0x159446a45478b2a)))) (q (q (q (w 0x11e413b84690ff6 0x11ba2b2c0df115a 0x159404e84270a8e 0x3403c81090fd2) (w 0x2922a3c0df008e 0x296389803d083a 0x1a41a845478a8e 0x1e406f809d0f12)) (q (w 0x2722b2c0a5001a 0x37c052800d00f2 0xd6408984ea813b 0x109c3c484b914f2) (w 0x29404e82af00f2 0x16d204ec5470aca 0x251c42240a58f12 0x17022a3c8d51d4e))) (q (q (w 0xd5c4a3854716da 0x27604e80a50a8f 0x62c5dc8f091081 0x195445682770f3e) (w 0x109c23b80290ea6 0x11e438c87648053 0x199c38a809d0ea6 0x216c01487c50e56)) (q (w 0x554051809d008e 0x27400380050fd2 0xc2406540298252 0x23940fc89091242) (w 0x28e3e2804710b6 0x151a014c3570051 0x28a065c09d0202 0x1f1446a80e5083a))))) (q (q (q (q (w 0x28e065804710b6 0x1c7c27e86af1789 0xc2421984f10b86 0x161408c87c51212) (w 0x11e406f81010982 0x12fc2da84b914f2 0xa405184270ea6 0x11c42d809d000e)) (q (w 0x37ac38f4029915a 0x46442d84f113fe 0x29e408381010982 0x109c45685b50972) (w 0x2763a98479007a 0x28e155810705e9 0x9b413886e31e2d 0x24c38b8761039a))) (q (q (w 0x1e7c33a83f507c2 0xf0448584d90a22 0xb2423b84430766 0x14e4354810104ee) (w 0x5343f488330f8a 0x2234456809d0252 0x1d4c23c86550052 0x109c51a80a310b6)) (q (w 0x3644ba8772813b 0x73461e86b103c6 0x1e7c23783b3004e 0x19c42e810904ee) (w 0x1e9c06f806907aa 0x1c4c25f84b914f2 0x22b404e8789014a 0x242a033c03d084e)))) (q (q (q (w 0xf5c3ad406986c6 0x23541e2859511fe 0x11c423a840700ce 0x216c36682b2813b) (w 0x24240fb80a38c32 0x14b42b940a5911a 0x23fc2cd822b0aea 0x2a2c31689b907aa)) (q (w 0x242c26284070c3a 0xef41e480a503e2 0xa446a8713013a 0x11d4238842b00be) (w 0xa2c403409d80ce 0x165c0e68801186a 0x131447f8c3307fe 0x1b6448583d907ae))) (q (q (w 0x206447281b3036e 0x23dc01488d5111a 0x18744dc86210e0e 0x177403386190d9a) (w 0xa9c01983bf10b6 0x11d42388407013a 0xce0148067111a 0x1b0458980690fd1)) (q (w 0xcc23c806711aa 0x1a62ee888c8067 0xa42ce409d8052 0xaa4262854c814b) (w 0x5f42098139011e 0xa4446881911ca 0x7c448580df11aa 0x26e4310864b00be)))))))) (q (q (q (q (q (q (q (w 0x19c30c86cd0c3a 0x3f408087130092 0xc043e240cb8066 0xa444680a50196) (w 0x27411c809d10b6 0xf4a014c06711aa 0xcc06f80290062 0xce0238d168053)) (q (w 0x5c2006c00d00f1 0x11c3804067835e 0x276023837280f3 0x1bca052c0471301) (w 0x4bc40440cb83ba 0x218c407884881b3 0x55614b82e28233 0x5c63278137028d))) (q (q (w 0x90a0d9c4270971 0x7cc0b141b78552 0x158411b834683c7 0x349a0f9c3d71a8e) (w 0x4a426a41f987fa 0x8e609f84d48457 0x15ea136c3db1815 0x146c21f8cf50b62)) (q (w 0xc342e885830bfa 0xaa41b587450486 0x1dbc3e388d7016a 0x9c63148a170bf6) (w 0xd0a153c28b0c7d 0x1c4a184c34100aa 0x48409280d5006e 0xb5c32740d5830a)))) (q (q (q (w 0xaa431f41218f42 0xcdc23981268683 0xcde26a81cc824f 0x24021a3c5910e25) (w 0x24c41f40d781ae 0xed423f864886e7 0xf0609e81d8877f 0x1cc1c2847b1519)) (q (w 0x192c1da869b0822 0xe1631087070df2 0x111a07cc1ff01f1 0x11ec0db407180e2) (w 0x266426e81588793 0xf4e1da87ac82b3 0x5d21ecc99b10b5 0x131441288f10c96))) (q (q (w 0x23c09c81d887eb 0x7fc1c784130c9e 0x192c1c687f510a6 0x10942a643fd8c42) (w 0x5fc0478ac2883b 0x10ce1a4829a8857 0x235221fc0e10335 0x4fc4314443910e)) (q (w 0x5d4215446f9106 0xaa40b941758c9e 0x144602b81d889fb 0x23c296c2ad1ddd) (w 0x151e1c689571246 0x159612184830b81 0xa2c3a084830485 0x15a6310864b071a))))) (q (q (q (q (w 0x1884383864b02e9 0x15c609f839c82eb 0x3a122b9c0e5100d 0x3a940dc45858926) (w 0x166e1f186628373 0xa4208ec44d0239 0x177a2cec1a1033e 0x29bc0fe45a18ec2)) (q (w 0xdbc00745d19396 0x124c0f845d386e2 0x178e32282a28bbb 0x1f120d6c1ad0b39) (w 0xbba2fcc2f712ea 0x12ac3a58c330882 0x26e42628b130e46 0x11062fd86c30c3a))) (q (q (w 0x23fa255c5810be1 0x160624983351d9a 0x58c0f181510e99 0x21ca2f8c6a90f4e) (w 0x2dc44a087e706ae 0x188438384890872 0x1bec08788e11626 0x16043b085f111a6)) (q (w 0x1174023867d120a 0xcd42498bfd0bda 0x193c5e788448913 0x241426885b08b03) (w 0xd642fd876f0b86 0xcd44dd83570fce 0x1d3400687e68be3 0x2b4c06f80fd0e9e)))) (q (q (q (w 0xa5418c840708e2 0x188432585f110e6 0xcd44dd85c30912 0x122602388590926) (w 0x2b4c07e800d0e99 0xdb4482400d88e2 0x3420389fb0be3 0x21cc14a861d13ee)) (q (w 0x9e43f3804710b2 0x240c023885910e6 0x9e61ab800d8912 0x240c18a83591209) (w 0x9e43f3800d0912 0x3ec36f83de801b 0x9e62c888fe81f7 0xa0408b87b71b3d))) (q (q (w 0x1224033879d0316 0x23fc00688a904ee 0x58c0a681b2801b 0x1d5c2608f1b0fce) (w 0x3402389050b82 0xdb43f340678ec2 0x58c46984c7062b 0x11c03385c106b2)) (q (w 0xc52033c761001a 0x21cc0b188d30406 0x3402388e1102a 0x90a18ac76106b2) (w 0x1abc14484f90d8e 0xa4426a88070d2a 0x73408f81c70c32 0x216447088150b26)))))) (q (q (q (q (q (w 0x23d43b0800d008e 0x122448180670906 0x4fc2c0411f862a 0x21cc0b188d31e36) (w 0x19c23c8315023e 0x23fc3b0800d008e 0x19e2b4882a801b 0x1f9a006c2790019)) (q (w 0x3d446987fb06ae 0x11c42c800d1186 0x9e64158872823f 0x2c8c33489b90b61) (w 0x182c1ab85c30fce 0x11e423e8903066a 0xd6408f89051e36 0x11c42c800d1186))) (q (q (w 0x230c07a827911a6 0x234c0238859001a 0x341a288c2823f 0x73213cc04710b2) (w 0x2343ce829184e6 0x2054293833b062b 0x2b8c00688c311c2 0x11f4481804710b2)) (q (w 0x230a1a2c00d1186 0x367c198826f0a3a 0x11c42c836906ca 0x13443f38187001a) (w 0x9be0948702830f 0x9e21b2c1870be1 0x21cc1b287e7025e 0x61e0c3890506b2)))) (q (q (q (w 0x1884209864b0689 0x11c42c80f510e6 0xf2213cc00d1186 0x193c02783150256) (w 0x3d447088150826 0x11f4481804710b2 0xd5c3f3800d1186 0x9bc571412b84f2)) (q (w 0x13c408f871f0ce2 0x11c42c80f5030e 0x36095800d1186 0xcea08fc59311fd) (w 0x15cc42c412b811e 0x73400687c3008e 0x4e4327400d823e 0x15402b88b4823f))) (q (q (w 0x1c1c06f8190830f 0x87e10f81cc8323 0xa9213cc4ed00d5 0xc560f8888f0a8a) (w 0xd16405816d11a1 0x1f2a1b2c16d11f5 0xbdc31943699626 0x7c02783888913)) (q (w 0x193c20985c10df2 0x202c46686211176 0x16dc1ba401f8bfe 0xdd644188510bf6) (w 0xd1e0088015068d 0x90a1c4c4230bb5 0x1bd42668b750dd6 0xaa2211c61b0b82))))) (q (q (q (q (w 0x15c1e943dd87ba 0x2adc0f0808902fe 0x186c07986710dea 0x60a263c8b10c32) (w 0x1a0415680890276 0xb7c1718307039e 0x60e30c86af052a 0xe7a0e7c32f1df1)) (q (w 0x1fe4263432f88fa 0x13e643c886910da 0x1c4a206c0f50819 0x2394263451d807a) (w 0x1d9c3878a6111ee 0x13e422945b78c36 0x176e07981d889f3 0x214c07a87f5098d))) (q (q (w 0x1c3c26345f181ea 0xf722ffc61b0ece 0x1fac0b980ed01e6 0x249448188210822) (w 0x114c23e8d13120e 0x17c62f8839e87bb 0x30ea308c2a90e61 0x2eec43d46378336)) (q (w 0x71231dc8db10c2 0x3d431541c595c6 0xd9641083648c57 0x98c062432f865e) (w 0x13ec0ec87248c7b 0x190e3f888ec8c83 0x211c3e9820310a1 0x211a101c8530fea)))) (q (q (q (w 0x192643688790ad2 0x217c32ac4ed0e81 0x2434238465b91da 0x2382331c09710b2) (w 0x19d63a285070142 0x12b426283f510c1 0x1884325817f0c9e 0x171c2c381d087eb)) (q (w 0x1cdc15186810a7e 0x99401081d9055a 0x1be03789108b0f 0xaa233ecaa110e5) (w 0x216412183d70702 0x1884325838d10a6 0x19c14586748d1f 0x12b432d84c30d1e))) (q (q (w 0x23c327838d0f22 0x12b6310864b02fe 0x21cc29a88cf0c59 0x131404f886d10f2) (w 0x13609f8139009a 0x27a10dc8530435 0x8e40e6465b9a26 0x1a3e26a8c208ceb)) (q (w 0x1a3a033c06710b5 0x139234dc591031a 0x1b0632286bb8942 0x30ec36446c58616) (w 0xc3e187830b03a2 0x1c6c364c07b09c9 0x1a041878a950d96 0x38c1c782ad0336))))))) (q (q (q (q (q (q (w 0x1b2e3628316861f 0x2c8435b46d7851e 0x1b6626a826a8d6f 0x3bcc71484811461) (w 0x98c3b186950c86 0x17ec30c80f304ca 0x24c1cf84d5088e 0x3d40b846db88fa)) (q (w 0x12e42cd82408dbb 0x1b1454a42418296 0x13922cdc6c30e2a 0x1bd60fd86df8a4e) (w 0x217c3f68295152d 0xacc43046fb90f2 0x1c3618886988e03 0x239447f858713f1))) (q (q (w 0x111c779813b026e 0x145c049868f100e 0x242443a86190d2a 0x16442ca8599039a) (w 0x1c5e159885a8b0f 0x1344067837f1ecd 0x120c27240cf825e 0x164444644d18546)) (q (w 0x24222c3c5870e4f 0x484679472b8b22 0x1cce2fd86c3025e 0x17ec3b782ef0b61) (w 0xbbc46586448e7b 0x1c0c23d873d084a 0x1dbc09482ff05f2 0x3d42fd864f1c52)))) (q (q (q (w 0x14540d085de85df 0xdfa23dc6570d72 0x32a425a8f450982 0x2064472803d0fd2) (w 0x6840ed44b58126 0x1ae428a873d833e 0x2a1c25a842709ba 0x114a35cc159084e)) (q (w 0x16640e686b90db6 0x253a35cc5950d36 0x29bc06f81031f8a 0x12d423d84c1089a) (w 0x1b6c2298427150e 0x1ae43c08599039a 0x1cac2c3869b0b2a 0x114a23dc591033a))) (q (q (w 0x28c39545878b6a 0x193a23dc59108f6 0x5643c0426f84de 0x11ee23d87268d73) (w 0x4ae209812b0c9d 0x4ac07880eb03b1 0x3bcc2408c348db7 0x2c82395c17f1d96)) (q (w 0x23944858f590c7a 0x321231ec61910ea 0xaa43a2474789aa 0x17405083810032) (w 0x211c2f083d7071a 0x21ac3fc887910e6 0x1723a5c6210c96 0x23640e6874f893a))))) (q (q (q (q (w 0x20c23abc9231ba6 0x2072063c165018e 0x11d423880c70d16 0x31e0638c6482cb) (w 0x1c4638a350de5 0x1d5c06f8165018e 0x241a063c6210c96 0x1884325839f1246)) (q (w 0x21c55584fc82cb 0x186c4f482e50822 0x131c46847578b82 0x164c0e687571016) (w 0x1884383864b07ba 0x3cc30d89e90cf2 0x163c229816501da 0x31e23d80c708f6))) (q (q (w 0x31c42885cb0959 0x9743838a1f0e96 0x184c23d858f0c42 0x14b4260889c818f) (w 0x4a40c380af0976 0x164c0e6880709aa 0x1400c845d07da 0x21c42f0805d09f2)) (q (w 0x1fe443c8873108e 0x27e40e4827082cb 0x1f9c3f687e104c6 0x4bc09d8ef3088e) (w 0x11ec26a809313ba 0x186434a85fb0ec6 0x163c0b28c8504e3 0xf7623d80c70e5a)))) (q (q (q (w 0x23b4481890f1869 0x14011805d0552 0x12ec1ea83ed1b7e 0x4a409d8137088e) (w 0x1884374880709aa 0x101c30d89e91556 0x13742c981cd1522 0x1cb42c7816507ba)) (q (w 0x1c321eec47b018e 0x33cc19280d9046a 0x1f4c1388447025e 0x186432685fb0d86) (w 0x3663fa885f10a6 0x2404188833f00a1 0x170c31385751c52 0x16bc2d48299051e))) (q (q (w 0x36426e8a91080e 0x217c3fa88590bd2 0x5941ee885710a6 0x1cb42c7861b13d2) (w 0x21e2028c47b018e 0x31e2fd86c30566 0x1884383813f0959 0x36415988d881b3)) (q (w 0x31c2fd86c305a6 0x1bea0b2c25d143e 0x17ec36182d30566 0x23ea138c6190c9a) (w 0x38a4159845509ea 0x1b0c54884070b5e 0xc9630d89e90bf6 0xa5419284dd04e1)))))) (q (q (q (q (q (w 0x163c0b2872d018e 0x146309847b00a2 0x4a409782eb0975 0x34620380d0818f) (w 0x13520b2ce1f0399 0x233431f4271831a 0x5fa175c13f0902 0x14443a43258112)) (q (w 0xf762db8452867f 0x4ec09b83490a59 0x201c04984d50e56 0x17400c874f039a) (w 0x192c2fd86c305a6 0x206430c86950c42 0xf7438b845d11ca 0x242423d85fb0d86))) (q (q (w 0x14619f80510693 0xfd219fc5ff08a5 0xf763108707027e 0x21d21f6c4df0b4d) (w 0x13421a4c58f0692 0xacc14d43f58d46 0x2efc2d580b907ea 0x186c366871b13d2)) (q (w 0x18642e2862105ce 0x21b443c887b0bc2 0x1d14131857a8173 0xfd626a8481088e) (w 0x642c981cd19ea 0x241427a882500ba 0x1c0412e8a1f11fa 0x2e448886190d9a)))) (q (q (q (w 0x115623d80510692 0x23b446586d70b55 0x15dc2b144ad9042 0x173418b44df841e) (w 0x208447684ad0d8a 0xa3c1b58122862f 0x235c3e3813b026e 0x208447681cd1406)) (q (w 0xb4c18b44ad9206 0x38a40f6861b13d2 0x389442f43179642 0x137c256824b062e) (w 0x1c6c3b78a1f03da 0x13d412e8b211c52 0x23ec48186210bf6 0x2e422a88ed1042))) (q (q (w 0xc5e23d80510692 0x1dbc186831107d9 0xfb62fd8b211c52 0x65c1a044ad902a) (w 0x235c3e3813b026e 0x8ec2568593039a 0xc3418885a70a16 0x17ec5908e290ede)) (q (w 0x178a27cc05d0032 0xc4446588530fea 0x1dbc2668303061a 0x17ec31a8e29095a) (w 0xc5c2e284f90b8a 0x1441a480b908aa 0x8ec78c40b988f6 0x2efc31a85a7099a))))) (q (q (q (q (w 0x2a540f689090b8a 0x1b0c3b7890b1642 0x14602880b90bf6 0x2e6107823b0ac5) (w 0x2224442874f067d 0x4a45eb846e841f 0x84c46b823b881e 0x2274260820f039a)) (q (w 0x11ec3d98409090e 0x144445889110c6 0x114c3a78918841f 0x218c2e085350be6) (w 0x11ba18bc5fb0e2a 0x17219fc1290976 0x130419f8119128a 0x15840e683d5062e))) (q (q (w 0x97450f886319ea 0xd264458a3f05ee 0x7e446b81c90675 0x120c2fa81cd0546) (w 0x22143fe85c1062e 0xc5e445888910c6 0x218c11b823b04a5 0x1724147823e8477)) (q (w 0xc5c260823b1402 0x222c0f4820f0692 0x218c3fe858f147e 0x186c3b388891122) (w 0x11ec02886190c9a 0xc5e071843e841f 0x15ec24182290e91 0xa2c16f43498b82)))) (q (q (q (w 0x114c121874f1092 0x1ff42e085350906 0x191c2fd8715110a 0x218c67a81cd0c36) (w 0x97450f856100b2 0x1a2a16fc8891202 0x464327805d01be 0xf5416f84c1067e)) (q (w 0x218c67a8561039a 0x222c51f825d143e 0x4bc26e87d68233 0x218c129823b08de) (w 0x134c21b85e68477 0x224c431813f025e 0xa6410b42538982 0x20243d0817f0036))) (q (q (w 0x1d2436a82530c9e 0x15d411d83490af6 0x224443188850232 0x186432686210c96) (w 0x163c445847b041e 0x14444680511126 0x362c068833e8233 0x11bc09787d709ba)) (q (w 0x186c4f488630252 0x2232068c25d143e 0x2ef2107c58f00a2 0x8ee09d82178d26) (w 0x13c42be84cd078d 0x8ec32780df014a 0x22143fe805d0032 0x232c3b187151112))))))))) (q (q (q (q (q (q (q (q (w 0xa3c2fd876f0b8a 0x222c48c840710c6 0x83c11f8a3f05ce 0x218c44881190b8a) (w 0x632028c47b00a2 0x196407c40a58b1e 0xab40ec8dd31b82 0x1742c98019039a)) (q (w 0x1884374864b05a6 0x19246e98c8481f3 0x1fe443683d701f2 0x4e409e887110f2) (w 0x11ec310864b10d6 0x296052818d10e6 0x24c39581a30189 0x164c00c81cd0426))) (q (q (w 0x3e634a82d300ba 0x3e408ccead0b95 0x17ec3618619119a 0x163c46986210c96) (w 0x235409f88d9027e 0x14423d80a5027e 0xf546e08452814b 0x13c426084bb0366)) (q (w 0x1742c98161039a 0x1ba42fd871510e2 0x50431940f98c42 0x11ec43c805101f2) (w 0x370447d40f990ea 0x242464286210dd2 0xf5426e81b308a6 0x4a448880c70fda)))) (q (q (q (w 0x118c22940c7825e 0x12e40d98179080e 0x190c18684c10e56 0x640b0863309e2) (w 0x4a42c9805d039a 0x17ec3b187150d86 0x1a5431086f90c96 0xacc42b41618c32)) (q (w 0x1d82107c5fb0d86 0x12e211dc1630b1e 0x11f429a84c10cde 0x584107823b08a6) (w 0x1be42fd87150252 0x31c028847b0c42 0x144052812901f2 0x362c3f4416188f6))) (q (q (w 0x1f4179420f884e 0x1cac0e682c900fb 0x11142fe82f7061a 0x37c0bc80f30446) (w 0x11f429a86430e06 0x4bc251820f08a6 0x17ec3b187150d86 0x186434a86210c96)) (q (w 0x29409480f9018e 0x2960b0847b00a2 0x31e1e9817902d9 0x2960b080a51215) (w 0x3e62da810700b9 0x58606f80f50b0d 0x83e052874710e9 0x88e05287471211))))) (q (q (q (q (w 0x13540e6848900f9 0x294111864f01be 0x239403388d484a7 0x88c3a382531032) (w 0x1bc2033c0a5041e 0x67a107c41b03b2 0x21d20cfc44b0a2a 0x211c07a84530476)) (q (w 0x1d82111c05108f6 0x58c42085d107c2 0x1f2426e845b084e 0x3d407287ed08a6) (w 0xa6606f885f0e66 0x113c044843b036d 0x214c3fa89b70a6a 0x8ec2298ae301da))) (q (q (w 0x5fc00d86f90e2a 0x88c14c86210c96 0x94c052864f0bf6 0x8ee23d805100ce) (w 0x216a164c2b300c1 0x8ec164845315c6 0x14403382230532 0x188432585fb0d86)) (q (w 0x29423d82530c9e 0x1d8408e82768447 0x109c0b184e914de 0x3943f784530f96) (w 0x22e4430873301ea 0x193c06f822310f6 0x294028847b04a6 0x1894037406780ce)))) (q (q (q (w 0x19c48488d90c26 0x38a2037c05110f2 0x762052c85f0242 0x47602e84d10032) (w 0x4f409c82238e2a 0x21b43fc886b0bf6 0x23342fd82228477 0x4fc09d81371016)) (q (w 0x1bc36c823b0447 0x21aa11dc47b00ce 0x86a129c7f90c92 0x2a5416888090622) (w 0x135404482530d6e 0x17ec3618bbf0aae 0x1bc08c817f0c9e 0x184c11d86210c96))) (q (q (w 0x196c435406f80ce 0xa7a08cc5fb0e2a 0x370c578813d0396 0x21ac423814115c6) (w 0x506028847b10e2 0x184c2fd87150099 0x1324107404d90d6 0xf5c6768381095e)) (q (w 0x5fc00d87070112 0x13432786210c96 0x19c3fc886b10e6 0x13622e805100de) (w 0x1f400c86370399 0xc4c3dd810300ba 0x2c8471482f7061a 0x4dc46c880b119a)))))) (q (q (q (q (q (w 0x1341ce813f0276 0x2362037c06708f6 0x4641ce813f0446 0x1be033847b00de) (w 0x131458984790b01 0x172c09f82e88233 0x2c42a388508397 0x193c3d08121032e)) (q (w 0x2a54204810f0396 0x1884325845d009a 0x1bc03385fb0d86 0x21e45df8140809b) (w 0x2b8c1f48850821f 0x134229810f0396 0x186c361864b0c8e 0x19c03785fb0c42))) (q (q (w 0x1be07c8878809b 0x12ec15484c10a99 0xf5402b80af01e6 0x1b0c25180c702da) (w 0x31e09485fb0ede 0x19c094806f08a6 0x1fe44368051009a 0x1d82037c47b10e2)) (q (w 0x168c0e6810f8b2e 0x29bc23b83c50126 0x22408e4141884e 0x119c61d84468397) (w 0x83e2fd86c3177e 0x3b43fc886d0395 0x5fc06f814108a6 0x1c54325806f0c9e)))) (q (q (q (w 0x19c30985fb0c42 0x11ec43c804d00a2 0x101402b80fa80df 0x135c1f385a081f7) (w 0x41c07c87ed0e42 0x102c2da85bb0366 0x3ea07cc129084e 0xcbc1da817901e6)) (q (w 0x23ec41086210dd2 0x50609b84a30aae 0x2adc0bc81fb0a4d 0x188437c864b065e) (w 0x101c47d882111da 0x5043b085d90bbe 0x114c09d81290946 0x506309812f01f2))) (q (q (w 0x8d40d3850d07d9 0x66c34f829d18de 0x1c3c19780f30006 0x186c3b38b2103da) (w 0x72e1698e29061a 0xa743e3807d0399 0x37c07980030d3e 0x1d9c169870f065e)) (q (w 0x38a418682f70c36 0x4dc09d84a30396 0x4bc07c814108a6 0x142c2d3407d8c26) (w 0x11ec03e40f98a1a 0x19c037804d00a2 0x7b411a86ca80fb 0x1c541a18d1f0576))))) (q (q (q (q (w 0x19a4333898d0d86 0x23b40be81d505da 0x24c59341419042 0x21042cb83d5039a) (w 0x348c22683b30ec2 0x319453784770b46 0x184c0a080df0b6a 0x50621386b905a6)) (q (w 0x72e11a80f912bd 0x7b43b7830d0162 0x38a432787a11012 0xb4c0a08b210bf6) (w 0x3b415d81ca8283 0x1e8440481ed0ede 0x2c842fd8e290c9e 0x1bc03e814108a6))) (q (q (w 0x19c028847b05a6 0x1f6224806f809a 0x16d408080fd0e41 0x1d8411e8129094a) (w 0x58c39982d10242 0x17ec3618e2900c2 0x40607a816c81fb 0x128c41088fb10be)) (q (w 0x38a420480fd08a6 0x11ec033806f00fa 0x10920a0c051009a 0x14d4381817903f6) (w 0x50416887f5136e 0x1c5436181290276 0x1dbc07c86210c96 0x102407e84530bf6)))) (q (q (q (w 0x134037807d1c52 0x13623d805100ce 0x193c18680b10ad9 0x29409087a11012) (w 0x7b43b780f9009a 0x1f459085fb1c52 0x136028806700de 0x1882033c37f02fd)) (q (w 0x1b62037c2e509de 0x13f203ec04d08de 0x363403780890166 0xb9400d88850ffa) (w 0x188438388831056 0x13403e886308de 0x47436d884880df 0x2ada03ec89309a2))) (q (q (w 0x6cc203845308fa 0x1f5c03e84dd1b16 0x4a4097813b026e 0x222443188850ffa) (w 0x188437c85fb0e2a 0x7342c9888c80fb 0x1bc448807d09aa 0x13623d804d00a2)) (q (w 0x5d2028c3d707a5 0x23540c6881911ca 0x17c2ee406f90b6 0x4fc220890a80fb) (w 0x3f60478e34814b 0x86408ec3b91b7d 0x8dc3a286870552 0x287c1c685610142))))))) (q (q (q (q (q (q (w 0xe0432586e9116a 0x21cc31083d704ba 0x2863fc88710bc2 0x12bc3458d2f08a5) (w 0x37c1ff81cd0cc2 0x20ac17284d50e0e 0x163c050813f0c42 0x2e0c30f41418c26)) (q (w 0x6ac209845307fe 0x2c4c23c86210df2 0x10dc00c8a8c82eb 0x11d4382842f078a) (w 0x3cc1c241cb8c3e 0x37c0bc81cb08a6 0x10ac246813902ea 0x2c4c325870708f2))) (q (q (w 0x21c443d84c50c42 0x1d1a0bac86d0ff2 0x1340a08175027e 0xf5c2c788728283) (w 0x72e438809307a6 0x7c450787610add 0x114c0e587eb0982 0xce42c981cd08c2)) (q (w 0x1a4465b41cb8aa6 0x370411841d5955e 0xf5c3168139039a 0x163c439867d0b26) (w 0x188458986e90e0e 0x21b4438887b098a 0x1a6c0a085710396 0xa3c5004141809a)))) (q (q (q (w 0x186432686fd19ea 0x7a422380b9190a 0x163c46984f51c52 0x186c3b3880b10d6) (w 0x15ac23a41cb91a2 0x14b425e84930032 0x4dc06f86c50f76 0x135440382630276)) (q (w 0xb4c22e8593039a 0x7b438a88cd1016 0x1b0c4358a951642 0x11e413c41e98bf6) (w 0x7a422985ff0433 0x17ec3b786c3119a 0x97450f81cb11a2 0x72e0a0869b009a))) (q (q (w 0xca40d484e117c9 0x24c3dd864b0376 0xd140e680e70c42 0x154c230859308a6) (w 0x4141d540e79136 0x124c39f82f2820b 0x1b143dd81031dd6 0x7a6466880b05ee)) (q (w 0x724296833b0d91 0x5fc4fc80b10276 0x1b0c333892f1ba6 0x1c7c0f48a9512e6) (w 0x1a341328263018a 0x164c0e680930426 0x202c46882d308ba 0x21ac07388db119a))))) (q (q (q (q (w 0x1a6c0e5858f11a6 0x862062c141009a 0x17ec21186c30ede 0x236c0628453076a) (w 0x234446681cb01ce 0x316026869b0282 0x39e43a823904d5 0x76440188e103fd)) (q (w 0x319405584070a8e 0x6c04487911062 0x192c3838a1f01be 0x188412e882b05ca) (w 0x127443a82d308ba 0x1a6c07388750cea 0x3b40db40ab818a 0xb9426180530036))) (q (q (w 0x21d43f586611056 0x1c1c4f486791556 0x114c20886210c36 0x31446a80c50156) (w 0x12ac1d481f080a7 0x5061f4890a8157 0xbca073c0c501cd 0x16e419381d308d2)) (q (w 0x36ba0dbc1f10506 0x4fc47f89c70322 0xac40db890b098a 0xcdc02f88750ec2) (w 0x7c20c8c875027e 0x13040a081b78ade 0x21d40c884530fd6 0x13434d80e70ec2)))) (q (q (q (w 0x31446a8053018a 0x3160ba886a80a7 0x1be029858f00dd 0x292073cecf0689) (w 0x216a0a0c05f0156 0x504229882b01ea 0x163c46a88750eda 0x1be029804d00de)) (q (w 0x21ac05086130189 0x287433140a1809a 0x20ac0e280df08a6 0x1884383864b027e) (w 0x284062c6190c9a 0x114424983748283 0xb320bac4071136 0x170c0ba8453082a))) (q (q (w 0x9b405c81330b5e 0x234c223829509ea 0x504468880b10a2 0x186c4f486470142) (w 0x286026825d143e 0x28443a80c511a9 0x28603780530d36 0x21ec5898e011515)) (q (w 0x316433845d08c2 0xed407a852708c9 0x76437680c508a6 0xe041c680fd0006) (w 0x18841eb864b0df2 0x1fe4438884710e6 0x195408a40c590da 0x1c1c43088f1104a)))))) (q (q (q (q (q (w 0x1de4310882b0232 0x456062813f0ec2 0x130432581b70c75 0x114c1f487eb0c42) (w 0x1d8406281150283 0xbac1198f6a822b 0xbe4249802d1dd6 0x1eec17b812105fe)) (q (w 0x118446d85f7152a 0x17ec361880b1136 0xb6310864b01fa 0x214401680e708a5) (w 0x292016c11510d6 0xb443a87610ef2 0xb443a87610282 0x1bc050802d11aa))) (q (q (w 0x14e029869b009a 0x1dc130818f1891 0x37c2cf862f0482 0xf47ac852f0de6) (w 0x73404982750f3e 0x151415283b10b32 0x1654029804d02b2 0x19c3f4406f8b22)) (q (w 0x1374050cca900ef 0x29647288190982 0x2041b8818f0049 0x123c0ef40258762) (w 0x1e7c0128f168103 0x1bc5208081054a 0x9d42ca85030786 0x13402981590b32)))) (q (q (q (w 0x113405040258b22 0x1be47288190982 0x20646548f8300ed 0x167c065407791ca) (w 0xc3a040c03d0a3a 0x90404040a181c2 0x1342a2806f00ee 0x942cc81cd0126)) (q (w 0x166a037c0530b22 0x9941318dd30cce 0x1f14024868d0142 0x23947ac890b0102) (w 0x24c28b82d31032 0x1de2cc81cd097a 0x165403b8e9b00dd 0x1644029804d004a))) (q (q (w 0x11cc06a879e804b 0xca41f083e701be 0x844654837702e2 0x28ac01e881911ca) (w 0x134229868f0252 0x942c8819d00a6 0x13741f183b080df 0x32a41bb88771cae)) (q (w 0x1a3c094803d0422 0x3cc19d86de80ef 0x2064472890b02e2 0x17ec38a80770103) (w 0x1bc27384530d1e 0x674029804d004a 0xfec18a40258b22 0x33c0e6406f82b2))))) (q (q (q (q (w 0x12d440c88e51216 0x1bc21381570fd2 0x123c3394077809a 0x1472050c3a5074e) (w 0x2a1c2c880770a2a 0x2a1c1a38595084e 0x18c30a4077884e 0x12ec0a9879f05e2)) (q (w 0xfcc194836f017e 0x126c352828500ca 0xa9432b82470762 0x154c60b85950b4a) (w 0x18e0268599062a 0x18c1d280a50b15 0x154c2cc81cd0126 0x732031c04d0b2a))) (q (q (w 0x165416985990c7a 0x9403b859100c6 0x962738053033a 0xa9424785490d4d) (w 0x158415e8a0080c7 0x101c1ea85a90b5e 0x178403184b90976 0x27a43fc858f10e6)) (q (w 0x149a032c6130c36 0x131c6e080f30a22 0x994131806508a6 0x199409480af04c2) (w 0x164c0e684d5100e 0x1ba430c87f910da 0x1ec203bc8710c42 0x128429b856b07a2)))) (q (q (q (w 0x191455785bf08ea 0x44c2788c3308f2 0x21ec3fc886d0982 0x17341dc8542817f) (w 0xf542d485af1b7e 0x61c25c84bb080e 0x2fc2c788730bc2 0x2bc06f826504c6)) (q (w 0x135440386650252 0x1fe41698593039a 0x1ba43b786c30c32 0x21ec30d89e90c42) (w 0x2fe43885fb0e2a 0x2b542e184ed0b61 0x114c26384790086 0x287c03b887b017e))) (q (q (w 0x21c42fd825d0ede 0x10e026886d0ff2 0x20443f289dd00cd 0x3904307406791ba) (w 0x134152848f0a92 0x33a41cd84d280ef 0x14b423c87110a56 0xecc011847503b2)) (q (w 0x3bcc25d83d51b7e 0x4dc06f826504c6 0x1a54094812f0276 0x201c22386c30dd2) (w 0x17ec310861909aa 0xb4c251845d00ee 0x73404986130086 0x1f8429340778b26)))))))) (q (q (q (q (q (q (w 0x2fe26084dd0b82 0xf4c47a81d113f1 0x1a0405f84bb07aa 0x99438781fb055a) (w 0x4bc09d813701e6 0x192c3b386950252 0x186426a8807088e 0x1dc22986210c36)) (q (w 0x164c0e680930b1e 0x187a03bc04305a6 0x1232065c41f0916 0x238429540cf891e) (w 0x640de852d13f2 0x98c77986cf0de6 0x4ec09b80df04ca 0x201c22386c30d2a))) (q (q (w 0x24c2fd861909aa 0x12cc2c9858f039a 0x9402182d308ba 0x1ac47840d580a6) (w 0x1b0c2e084790a4e 0x23f2035c5fb0ede 0x12da073c8dd0dbe 0x1cbc1ea81bd105a)) (q (w 0x39c1da83d301f6 0x4a419d806b0982 0x5fc06f80ed01e6 0x17ec38a84a30826) (w 0x1c3c31086e90c96 0xe72076c61b0ece 0x23740b8811382f2 0x45630d87670e1e)))) (q (q (q (w 0x147c0a0c527098d 0x4541da8bed03b2 0x1be4076808f0112 0x186c3b3870f0c42) (w 0x4565eb83d281db 0x1ae03580e70982 0x1dc06a80ed08a5 0x9402680530086)) (q (w 0x130426e80668087 0x174c0e9825e80cf 0x1b60a584bb00da 0x63a03bc3271051) (w 0x3904409406d80da 0x89206ac41301be 0x1e7c28e8f1704c2 0x3b626e846d031e))) (q (q (w 0x3c5c358806d0449 0x214076879f0a3a 0xc7415b8b0d01aa 0x14c01280430966) (w 0x1b60268077093a 0x23fc23c8b490e5d 0xb0478c40778b82 0x133426f85a903de)) (q (w 0x13d40fc8b21152a 0x17ec36188ff1216 0x6f403b861b13d2 0x31943798597080e) (w 0x1274259841301be 0x99c240869680ef 0x2a5426f839d03da 0x23fc48584f51642))))) (q (q (q (q (w 0x165c2fd86c31032 0x92c0368077011e 0x21d447b825d143e 0x1b602980250086) (w 0x23943e280e30a55 0x3bcc223826504c6 0xedc04984d5100e 0x1b0c34a806d039a)) (q (w 0x21d402685fb0c32 0x502036c0250086 0x3cc19d807791ca 0x1884325841302fe) (w 0x2240ec807681ab 0xed45f680d5011e 0x23dc03bc6210df2 0x114c30d87670e1e))) (q (q (w 0x94021887500da 0x201c06f86ce8087 0x5474d8593039a 0x10e01280430016) (w 0x3442036c10f0b71 0x165c3b081db159a 0x16d453c84eb089a 0x109c03684210972)) (q (w 0x164c012887507ca 0x1b602680530086 0x2041ea80a50975 0x1c540bf8cad0252) (w 0x1884374864b0bf6 0x23dc089816c811f 0x23c30d87670e1e 0x128c036845310ea)))) (q (q (q (w 0x14c0218593004a 0x46a036c5931d36 0x1e9c53c81070216 0x187a06ac4270b6a) (w 0x11e42ba81d502ee 0xbca076c4f10b12 0x1d4c0838a350c06 0x1c5407684c1033e)) (q (w 0x5fc33486671372 0x170c43d80d50252 0x1d843bb85b90896 0x41443a878f0b1e) (w 0x13640d440d5884e 0x31c19484bb10f6 0x13541ea8db30252 0x35422983d302da))) (q (q (w 0x128c43687f910e2 0xecc32840d58126 0x37c083810b004e 0x12fc2da8a7907aa) (w 0x26742254027884e 0x3b6213858f0ec2 0xecc42083d51b7d 0x167c356847709b6)) (q (w 0x3b425a814b0a3a 0x19a4336898d0dce 0x1084013812902fe 0x3540498427020a) (w 0xa0c1938784804f 0x2741cc836f0a92 0x163c03387610cae 0x19c05f811480cf)))))) (q (w 0x1c3c19d806b011e 0x1d9c094812f01e6 0x186c26a88070e2a 0x35401384530bf6) (w 0x278126 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,15705055338),(7,98967590600843),(9,1121499123901980838),(11,98967590600848),(15,981847946591658006),(18,1040437079522598977),(19,5050889509923184008861009444347951),(20,131955825270898),(22,5050916749138848420472065625047105),(24,131953946189999),(25,869293696008462390),(26,102816619323506),(28,14362787926),(30,16107921555),(31,1540297599927115798),(32,131956093706387),(33,864793395318382657),(34,4381495708741934918596408827347078),(35,1581239),(37,1288149352678916118),(38,16644571322),(40,481941791085092878),(41,119859653853249),(45,70730646931578211273465906),(46,126456119214201),(47,121510666362994),(48,986406528108871734),(49,626472924402999489221688311984),(50,2219242882997207146598068077311978897737985883349291728936),(52,136355549544630),(54,864793395318874177),(55,76473745609625927532626034),(56,4612136414126534795290),(57,12766687287315840819219),(58,981884784526180375),(59,8854955125968420167714),(60,7121285479051029528691),(61,30226429163946982437371910),(62,9335174017465445458034),(64,12987642866944855990299),(69,463903200903553035),(72,1139543211574140983),(74,104581381609640743268221020),(75,119309226369078),(76,157233854144537),(77,98968060395688),(79,193522435842136),(80,9187519000632232583282),(81,131953610137665),(82,76473413523196602539843598),(84,139104395567159),(85,76473745627640875797987442),(86,66524816007216),(92,13355924648405873598509),(97,264949393471234821048244518918),(98,41377110008945446260507161600386097210),(99,4442157222667723506617084314664987),(100,1080992561147732067),(101,9187514497032605311176),(102,747786514375157185341655736334),(103,9298280541962410467443),(104,626455695180450689506892840987),(105,117659959230511),(107,20605366676720917908702815054700265506),(108,109416937314126876933578811),(109,4243201546949619277858),(110,3732409073848838952774638649884808),(115,15054128569769729507415),(116,1585403424383139927),(119,11437373171306787553299),(124,25502392421),(125,6774587278111400060853368257626118),(126,19193585671),(128,4206321569051259101218),(136,842273747042017394),(139,1085473624411078809),(140,118205889339418),(142,1504258905357017095),(143,6107086867),(144,32439418675226),(145,17780452845533653648742641614165655570),(147,616555801939017619895204610184),(149,224854087581718),(153,916146359274931756155043266610),(154,869296444452053131),(160,15053061134735702155298),(162,7626485627222915987489874415812642),(163,3689740660347366457362),(164,123616354697173141394153506),(170,11437499269896189689875),(171,616563963184649408843139489906),(172,139102919352506),(174,981868283596857368),(175,1135026965750415424),(176,8080511658485520719895),(177,8338914727845095194738),(178,792727002435403815),(179,2351296),(180,1035927981531652239),(181,247725470450499606),(182,4206321569051258929174),(184,450407795452559382),(185,213311967436891),(189,9335174026812032729202),(193,20106906165908874219174759964470296582),(195,58830448975883),(196,972895731106128019),(198,131956026589211),(205,1823976541990764550),(206,15503671354),(207,4746643462651248569659384772214898),(208,124804368777350),(211,14905419600110310195234),(213,12618090917005437362198),(214,76171477094560799264915570),(217,990912328974418034),(218,777520040665255826518918438959),(220,12766281925972357939282),(221,1288149352678916110),(225,13208413748962376736809),(230,1425454),(231,75263602079690012673384598),(232,10847144912192706764806),(236,1841990940500246534),(237,1017933926738837618),(240,34760307054594130278694918),(241,8338914727844826472562),(242,950359589014364275),(245,9335110971468977643707),(248,1139547609688113266),(249,7342497225312351914061631659786246),(250,842273745968218226),(251,1117024664419754118),(252,517972787999858726),(253,15090724729618878808074),(254,116561924391106),(255,224307083698201),(256,1121528811319795827),(257,981886985563242550),(258,1080990366621327407),(263,309521583517029985815810424847),(267,2535600816706272901572725263384582),(268,14020966784797604782145),(270,10994736881380184383498),(271,102815948431406),(272,1135035763588563019),(276,27179909204),(277,1269807),(278,34457595885251622315941935),(279,1053962721878720659),(287,70730646814484620961644594),(288,66499000721092773460287627),(289,26039058516),(290,9298280512273448853676),(291,1139547609687761010),(292,35737282355225),(297,9150566947545500041239),(298,1860211499453505570),(301,9298240005717674057815),(302,3408064),(309,1925166),(311,120402429534230),(312,131956026589231),(313,1121502421832638609),(319,130872971774374953070288910),(323,131957100691503),(325,1751930493898776586),(328,1121502420356177966),(333,11289668611578937106450),(334,11289920813158069854226),(335,34456525915544701768908806),(337,27381235796),(338,1139532216458084546),(339,247604632505755320172889169930),(340,1751918947952836614),(341,102816619585650),(343,102816350888050),(345,175929981149239),(346,47834259308566),(351,117279012911864392695742502),(353,3506368),(355,1925264),(357,68727262249052),(358,51509958133631061579194132508990128138),(359,14832279698),(371,63779392733266),(373,539759690702924679678257225734),(375,36390151982952596241948634158553554978),(388,172627285393419),(394,76473745609625927599800434),(395,1823976542460633098),(396,63779392602162),(397,10588822941716588077070),(399,75264487744113822135902359),(400,1288149349859303438),(401,1824007879146037254),(402,19193348107),(406,1121502421899747473),(412,16376160370),(413,1842004685469474822),(416,247603725516224686323537100806),(418,8486484121303363805206),(434,74961886858875548713279510),(435,16644431992),(436,1134990675088703512),(437,255045873156951779398740230154),(441,56628540203050),(443,8080637785666051260531),(446,1441220604597829680),(449,1139547609016713330),(452,1121520566727778418),(453,76170960698353014797861020),(454,19193880587),(455,1841990940970115082),(456,105563317559360),(463,5906292758),(464,842266599142613106),(465,563016481593196636),(468,1121515618656944322),(470,563013182521303127),(471,9335038907827223019674),(475,9187559539076192723097),(477,252565762649705130188102287370),(479,56630687506446),(480,15089846498554013696006),(481,1121523315976364201),(484,30226429402642710154788870),(489,56630687907854),(492,1080966177365057587),(494,138550679658555),(495,1486246157188947978),(501,60150553536432805996773516),(503,869295894763348113),(506,37480722091027987624640518),(507,58034933298061260633505928),(508,1841990941238583302),(509,76473745555581632492617842),(510,100061665476633),(512,5838921775),(513,13208918158718316372006),(516,1116998272919207993),(518,11437499287489785290790),(521,180238),(523,213313578180652),(524,12470404365078758055954),(526,1010276351882339639973837807650),(529,37783138171015414153928774),(531,120410953375858),(534,120410684416114),(536,76473745654661923538010226),(537,792374110366181863118170431506),(538,9187460449436949430387),(545,12323506033806040154126),(547,532528),(551,12618608874393092939858),(553,14362820694),(555,33801217365467661710456948560858443338369357676578),(556,211692274780913678),(563,1823983689890152463),(565,916151800548483178192161366066),(567,981890284365807643),(576,1751932692922064902),(578,224307083714589),(584,986407629500252314),(586,1892374),(588,522480784801194034),(591,819754099772031030),(592,224307083681817),(595,76473192009125538680750227),(600,222846737750257574251306500102),(606,1121523864993980569),(613,563008783400542234),(616,1837662170403250276),(618,385050),(623,13356005718149585920045),(625,252231818856939542),(626,1837662170403078232),(635,194620672491619),(637,194621209395299),(639,69520134538887693346340978),(640,15436898419),(641,15705333875),(642,139104932995265),(647,124806650757288),(649,15090724729618878930958),(650,1053963273782313099),(652,14497276099),(654,131956093304966),(659,224307083681879),(660,7158178972145177116786),(662,212942008510136900825406062598),(668,118210990121095),(671,197919140266024),(672,224308425990184),(673,143617366974359995321851920390),(680,1117024664621465800),(681,139104933027954),(682,6368939089060275454118814315561000),(684,139100771647627),(685,1080965627676819609),(686,1121502421430042769),(690,213313376780380),(691,100065222516762),(692,4464562475831918870551),(693,128108541304966),(697,3691372569),(700,4021867618219438964770),(702,1693419988130267224),(703,58640023505268317957251218),(704,972895723186774042),(705,1693419988130267192),(706,1139547609352282265),(710,175937968144440),(718,623996740358795194363834056818),(721,76171477238713925323776114),(728,208915598835804),(729,463901551636111385),(730,986406526230118514),(732,1139547610090717298),(734,13872496542212319518776),(735,9298280537014675341427),(736,753752),(741,981886985562406939),(743,8080516178031825715357),(746,9335174016363585175666),(747,921139219441970303187357696050),(749,15089828484155235778570),(752,8634112156672665083962),(754,64473683330876377718920003313610309666),(756,8634112154473641828406),(757,1135043461982617780),(759,8043622688235273388188),(760,819718361012961367),(763,68723839262745),(764,9187559540175703318552),(765,413),(768,98967590625448),(770,4612208486565657526298),(774,1121523865061097589),(776,1625818158386462726),(779,13873572905823675138136),(780,432),(781,420),(782,416),(783,1035946675981140168),(784,428),(786,1974287),(788,424),(789,129204830789655),(790,58830046847058),(792,124259646742642),(796,14905446625006609326090),(799,14315123789751604543522),(800,34458297014635613919461382),(802,15089887040847405711394),(803,3449143),(804,74960263824607592638070807),(805,3514655),(806,3547451),(807,213014),(808,986407080079966322),(809,1135043460169924701),(814,3350811),(815,104580717175522187203534930),(818,29058670640),(819,3383583),(824,3547423),(827,869296444452053127),(829,13097638680886774136866),(831,3186983),(833,819738705199775883),(834,3350823),(835,3186987),(836,972895730502393991),(839,1892378),(841,30226576958580901925699590),(842,3547439),(844,30225064172451068622733346),(846,3186995),(852,9187464955233519591538),(853,117659959230487),(854,75263565325837645441851527),(855,3547447),(857,175937968144432),(858,292764215570391063),(861,1837662170403078169),(862,1117014217717071986),(863,37480722091024139468267554),(864,871547570278353696805167054873),(866,7139717695720753158122839543660569),(867,14351814613166945746967),(870,3547457),(872,886458769066929894236673728519),(873,3318099),(877,1842004686878818314),(878,450407795452731426),(881,1017933926738862194),(882,69521277971263347786997807),(883,3481935),(884,3514703),(885,3187027),(887,1035926881885814886),(890,871596230465146585736137523210),(891,12885286934),(892,3514711),(894,1414189110826254383),(895,1121520564580032626),(899,3514715),(900,6899902034917157068915),(903,196828017123363),(905,131951194357894),(908,193522435817501),(909,3514721),(910,16443482227),(912,1116972981198831736),(913,208915598835803),(915,15503720512),(916,1035927979517403175),(919,517972787932479526),(921,35738087776285),(924,1080990366620311591),(925,1139547610090455154),(926,66196621597631243743182962),(927,69521204589650608743833750),(928,3689758690690203926551),(929,1053962721878532243),(934,1053922586415644778),(936,1049465171511795922),(938,9150620994039631102016),(940,27649384496),(944,15705358563),(947,3449191),(948,76473745668179320563572908),(950,107214867447922),(955,1099002568590942322),(956,76473745587105728426328178),(957,1135039055613829235),(958,842274297670066290),(959,842274297670320242),(961,9298280536463375671411),(965,139104328573096),(970,1441220604597821493),(981,15503638582),(995,58827831918639),(999,1585335796432035869),(1002,990912327095312498),(1006,517972787932512298),(1017,963856092365529116),(1024,463901001410535438),(1025,1558304301049856059),(1026,8634062633022300176498),(1027,385046),(1030,69520318997255801788555286),(1031,63225878470682),(1039,9150638968851158327395),(1041,66527433523256),(1045,6107389974),(1055,463901001343385614),(1063,1044962120431878259),(1083,70730241085215083955568755),(1087,4362534960),(1095,1139547610493419634),(1104,1121515067424546930),(1111,1135041810433212531),(1114,58830449360938),(1118,9298280537012527595635),(1119,6899902032168378056819),(1131,58827831894042),(1135,64985297241889630476386318),(1140,8670956105778502656114),(1152,517973337956999210),(1161,7261682063565781206096727329161263),(1166,7261682063566002567025611843829807),(1169,157236270161942),(1171,2941215),(1179,1711436585663037469),(1181,3481959),(1185,11142297321521979711530),(1196,1080956830509482038),(1200,11437526296992653131814),(1205,539769060099315557196938428422),(1206,157233853964302),(1219,707150362641645626),(1226,1134987379708313724),(1227,3481903),(1228,14765744323),(1234,2810143),(1243,1117010367546597430),(1244,3416445),(1247,1121496924475826326),(1252,26391433494550),(1253,14430003350),(1255,3416411),(1268,3449203),(1275,3416435),(1276,11142315338119445266446),(1277,13651153631026661179442),(1283,13208332681418425950255),(1290,990912328639144083),(1291,3481963),(1295,3416427),(1301,14698438810),(1311,8634112159971199967296),(1314,9187577558973267247304),(1315,1914056233065988110),(1329,1121530462131003561),(1331,1139539913039519898),(1334,136905573990569),(1340,120410617782426),(1345,563016481593032760),(1353,252231819058135054),(1354,175930249584696),(1358,30226503189645944101617670),(1371,1540287703315832914),(1393,157236001693722),(1400,1396163716999209010),(1408,136897587011649),(1414,1121514516997619865),(1415,76473192009122789901680778),(1417,8389353560),(1420,986403780672577675),(1424,8389140528),(1440,968376736571383955),(1451,1666466560019808338),(1455,157236001693710),(1461,157240565358647),(1470,1121523865061089449),(1493,1378133375638200343),(1497,19193749530),(1498,1085473625417654417),(1503,1441220608355999797),(1504,1040450275608019079),(1512,1666466566462398514),(1515,120960977158219),(1524,1121523315238314134),(1526,1540294300318351379),(1531,1121502421899804825),(1532,1116998823010697336),(1538,102266796662930),(1552,1892398),(1560,29922832695026112912244742),(1561,14020966716625669070901),(1562,117269494144196338226946082),(1565,122105197422654854925770786),(1566,102816485294234),(1567,106114214731921),(1569,981904030141407378),(1576,869296444452053046),(1586,1035946125889290374),(1591,562985691509047338),(1601,11437499272096421175334),(1602,1974318),(1603,128107534688406),(1608,123323642009937538569273382),(1620,131953878859803),(1622,12323506031598225670158),(1627,837768498281513018),(1628,864790096045736000),(1631,995415378779332754),(1635,138553096110173),(1642,1053962723422060682),(1657,21475369016),(1658,13355929156955920621615),(1661,35737819283481),(1663,136353804386393),(1683,13208386729564038815782),(1689,1135033558256771143),(1712,9150404784419448447030),(1720,1058466323049701515),(1728,120410617364555),(1755,9150620988537844391975),(1759,183623408468015),(1767,1121523315305357481),(1769,19193520150),(1771,950361788171845811),(1781,29058670648),(1812,532536),(1819,59485386955573298366970991795922845730),(1822,108816532174561988472799270),(1824,1515585),(1842,9187527987488173162550),(1852,9187577548526832779416),(1856,157236001628185),(1870,136905573605465),(1871,7158165463545855164550),(1875,131956026343451),(1902,1288129558650478606),(1909,9187564034427402395801),(1910,1121528812796190873),(1913,166029410197518),(1922,55616823422429918951276689),(1932,1080910093547307048),(1937,1360145915297783846),(1952,108203104088588605979025455),(1973,981883686357368922),(1974,131956831084615),(1978,1117012566838542363),(1985,138554572505181),(1990,1121502421430018193),(2005,981890832914423898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576540 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a426082130c09 0x163c3a689950b86 0x28ac4cc81590a3a 0x4400a88670672) (w 0x1b40e680270016 0x14c0218025009a 0xfec3a88606804b 0x32da013c4270aa6)) (q (w 0x1ec417b85851dd6 0x192021ccfb10fe 0x135413282630252 0x10c2c98261039a) (w 0x10e0ac88470122 0x13d471480b908ad 0x1ca44fc879c80cb 0x26437e87c280cf))) (q (q (w 0x11d404b8493052a 0x12ec1ea8dbf0766 0x98409480df00c6 0x192c22384d5100e) (w 0x186432686210dd2 0x10c2c981cd0b1e 0x2240f0404382b2 0x3d45af80fd056a)) (q (w 0x1fe44388847076a 0x18e310864b10da 0x1d7c0a385070bad 0x2bc4095813705f2) (w 0x192c14a80f515c6 0x186c4f486470c42 0x33d407983f480d7 0x163c42c85e9100e)))) (q (q (q (w 0x1c3c2c9806b039a 0x184c021845300c6 0x287c30d87670bda 0x14c012859104ba) (w 0x1b1c15f4043809a 0x20fc223880704ca 0x164c0e68093038e 0x21c4423858f0bc2)) (q (w 0x186c3b385ed0ff2 0x1464249810880db 0x22600580151396 0x152c2b5802f07d5) (w 0x1f4c2df847500fe 0x1074482402f812e 0x31bc47e407f91c2 0xa2c03f8213107e))) (q (q (w 0x19c01782950db6 0x4bc09d80df1de6 0x1354403809304c2 0x1b0c2c981cd088e) (w 0x186434a85fb0ede 0x2240fe858f00da 0x5c2017c0cf0196 0x1dbc07a806b01f2)) (q (w 0xc940ec40678bf6 0x149c5f680f30676 0x214c2f883b502e2 0x192c387806710ae) (w 0x186c3b386210df2 0x10c017845300c6 0x14c02685ed0b22 0x10e43a802f804a))))) (q (q (q (q (w 0x2947798bd70775 0x24c094813b026e 0x145c2cc81cd09aa 0x216c30c869508ba) (w 0x14c01780250086 0x10340c9806680d7 0x191c42d887500cf 0x17b403584530c36)) (q (w 0x1ae0178025009a 0x187c522840716ad 0xc0429d85f880db 0x6644088c830a42) (w 0x186c3b386470326 0x1ce42f28c8280ff 0x191c26a848111ca 0x3f430c86950c36))) (q (q (w 0x111a044c6210c96 0x23dc47288ff00ca 0x17b404481cd0b2e 0x186c4f487670c26) (w 0x1fc026825d143e 0x94017885b0086 0x1da032c04d00d6 0x18c03388570fea)) (q (w 0x186c323806508a6 0x9402685ed00d6 0xbc42d4063805e 0x4dc1a04065804a) (w 0xc2417f82f9046a 0x111c54a8c6f101e 0x1b0c40c88e51216 0x3f430c864d0bf6)))) (q (q (q (w 0x19e14a86210c96 0xbc03180650086 0x10e0338874805f 0x9043e286a90341) (w 0x242c3f485f702ae 0x1bc39980a1007a 0x1840b1859110ea 0xbc01280530eda)) (q (w 0x20443a4063809a 0x17ec38a80f50c9e 0x3d41378479062a 0x18c229859110b6) (w 0xbc01280530eda 0x10b46024063809a 0x108a032c5b90e76 0x128c03288610432))) (q (q (w 0x1b0c030845310a6 0x18ac3b085fb0ede 0x18422983b502da 0x19625188570fea) (w 0x3eaa033c09f11a9 0x248c02587971f1a 0x1de412387688097 0x12a035c0470aa6)) (q (w 0xfba025c6210c96 0x1d47b581b9066a 0x373c23884071006 0x188438380471142) (w 0xda403a406f81be 0x1bc03bc4790926 0x12c2ca80e5001a 0x11c02f806b033a)))))) (q (q (q (q (q (w 0x3f408f83c880d7 0x21b43fc886b073e 0x1884025804f0c96 0x114c07a84130c9e) (w 0xcec192406b80d6 0x233446d84d10db6 0x1c541ee88d91016 0x1be310864b0bf6)) (q (w 0x734049836d0375 0x3c4023806f0b32 0x125403586210c96 0x1ac023849504a6) (w 0x1ac2e5868e80d7 0x4fc08c406b808e 0x182c19a80750f96 0x11c420385ad0b86))) (q (q (w 0x186c4f4804700ee 0x4fc407406f81be 0x1bc28288d500ef 0x3d4229829501ca) (w 0x1ec2025c06b0096 0x7643c781ff04e6 0x21b4403811f039a 0x1884325838d0ff2)) (q (w 0x11405e843480df 0xcd46e784711782 0x114c3d8847917d2 0x37c07a80e50e82) (w 0x1fe443580fd00de 0x1884325804b10da 0x740c1404580d6 0xb8c7ba81371016)))) (q (q (q (w 0x104c327882b1ba6 0x186c32386210c96 0x171c30b401d852a 0xcec39b82a30906) (w 0x23342cc81cd09aa 0x3c403b88d91016 0x17ec3b18517003a 0x159200ec04500d6)) (q (w 0x192408f82a902e6 0x21e443580fd071a 0x11400e886d0ff2 0x7602386210c96) (w 0x2144101836d07b9 0x7600e8047108e 0x1b841dd87c707bd 0x3bcc26a833b0276))) (q (q (w 0x186434a8c210126 0x3d42518517052a 0x2f5a022c0f101d6 0xecc1de8dbf054a) (w 0x74022819c8097 0x4a43474045892a 0x114c022801d0b6a 0x7624a80df01ea)) (q (w 0x1eaa022c47d04dd 0x1f1a00ec047003a 0x11c42d406b852a 0x1de1b68ca880df) (w 0x1fe485811911a9 0x16bc2d5843d0831 0x1bb436880028113 0xb342e1843d0832))))) (q (q (q (q (w 0x13d426f85af0b56 0x23dc40c890b08d6 0x27a43b38647052a 0x7430e8a1f0c36) (w 0x23e09b813b027e 0x23c0b1808108a5 0x1c540068761008e 0x63400e806f0bf6)) (q (w 0x11c40781628103 0x114c03f808f88a6 0x192c3b0808115c6 0x1fe00e806f0c42) (w 0x203c3bc80d911a9 0x1dc5718453011e 0x192c50f807f0c26 0x11c03786210c3a))) (q (q (w 0x1f7203bc01d0ec2 0x165c03b407f87aa 0x1f1424984748103 0x1b841ef8dbf0766) (w 0x3c40728ef30676 0x188437480df02f2 0x23e09d86190d2a 0x7b461882fd1211)) (q (w 0x20fc4008c830416 0x1bc404484f7038e 0x3bcc19d808f0e4a 0x155c09d813702f2) (w 0x128c30c869513d2 0x201c07a845301e2 0x186c323829500ee 0x73426a8081039a)))) (q (q (q (w 0x2040e682710102 0x4a40b0880680ef 0x664320408f89aa 0x1dc0478270813b) (w 0x1be0378081039a 0x20fc46840778b26 0x201c094817902c2 0x74109806b027e)) (q (w 0x732040c1cd09aa 0x1ec296409f9e46 0x218440384e50282 0x4dc19d87d306da) (w 0x1fd4429812f0276 0x11c42b85fb0e2a 0x27c0e484d5003a 0x215c0e686190d2a))) (q (q (w 0x27e023801d0102 0x9a40d1829d0f8d 0x66c0e086970d42 0x3cc06689f90902) (w 0x1fd442b837b02f2 0x18422981370276 0x172c00e86190d2a 0x18843258dd3008e)) (q (w 0x235c04f8081039a 0x163c0068077039a 0x10ec2e0406f80de 0x2060fd814080ef) (w 0x30a04fc06f10e9 0xb8c0468297051a 0x28630d86470826 0x21c052c2bb053d))))))) (q (q (q (q (q (q (w 0x104c17182e1011a 0x31432440878c9e 0x114c0b1886b0ff2 0x2e63b0884701ea) (w 0x1bc04f801d008e 0x211c43881c7010e 0x11c037861b0c8e 0x2941704087803a)) (q (w 0x27c0438c84814b 0x7bc34b8268810f 0x20fc400820d0d8e 0x1fe41bd89130126) (w 0x186c3b3887310e2 0x1bc423801d010e 0x7604f8c85008e 0x27c00e86250825))) (q (q (w 0x23405282e2803b 0x72037c04f038e 0x18e200ec09f0b1e 0x200402a82350336) (w 0x3ac0788179107e 0x5f40378180810f 0x242a037c6710d5e 0x3a4329847d00ce)) (q (w 0x27e214818880cf 0x29639d8dd70b71 0x194205ec16308a5 0x360445a40bf8a66) (w 0x186c4f485af080e 0x32e7b68a06818b 0x13fa066c2270399 0x1c240e640cf8496)))) (q (q (q (w 0x3661258b0e81ab 0x129a074c57f0399 0xc40e640ed8496 0x41612581688063) (w 0x1cfa083c24b045d 0xd9c0e6410b8496 0x44e00e804c821f 0x1d4208ac01d1119)) (q (w 0x46e307860b17a2 0x9e055802700bd 0x16aa02fc1290975 0x46a055c50d0a0e) (w 0x3dc154411b8926 0x1f1408d803901de 0x179404582f70602 0x1ce41ec8c8305c6))) (q (q (w 0x206447288f710ea 0x1abc34a82d3022a 0x22e30d89e90c32 0x9c01c80cb11ed) (w 0x22c0bd876d09e6 0x9ac30d876705a6 0x14ec30640278226 0xecc20385230632)) (q (w 0xb8c06f847508e2 0x186c3b386190d5e 0x7401788628117 0x7401781148197) (w 0x22e249808a8237 0x3f4095809d1921 0x19c4090813b11ee 0xb540cb861b0ece))))) (q (q (q (q (w 0xbe42aa829305ae 0x2c840f686190c9a 0x1dbc07c86c3152a 0x17b42ab890b0bf6) (w 0x45408d8113004e 0x23c029402790ea 0x46c00e8027022a 0x220c2378118804f)) (q (w 0x9e2c78026811f 0x23f204ec7fd0db9 0x186c3b3870f0202 0x9e2ca80268203) (w 0x1abc32681b506f9 0x124c04f411f8d9a 0x28fc068880e813f 0xbc013801d1116))) (q (q (w 0x2232065c0cb003a 0x10e00e80cb0086 0x10a064c0c911ed 0x1ac44540439842) (w 0xa543e388fe81a3 0x10e013804310ea 0x29639d82c50149 0x18a095c04305a6)) (q (w 0x744468137803a 0x44c09580270ec2 0x740b1808e8257 0x58c0808038811f) (w 0x7402981018946 0x454095804305a6 0x2f2095c0270ec2 0x206447f818d05de)))) (q (q (q (w 0x4ac54a80f90242 0x17b443a804305a6 0x1b0c3b081150226 0x4dc01385fb0ede) (w 0xb540914043822a 0x321402140bd8526 0x83413189428247 0x3bc18482a88257)) (q (w 0x1794045803901ee 0x1ac17188150f86 0x1abc34a82d3038e 0xa5405586190c9a) (w 0xc0417b861b13d2 0x1d8406580a48117 0x1644089802705a6 0xbfc71b40a58086))) (q (q (w 0x4ac71482f90197 0x218c2f08871038e 0x743fc886d10e6 0x186c3b386190d2a) (w 0x22c08f40ef804e 0x344035890511ea 0x44c2f6812301de 0x9c052801d0c32)) (q (w 0x58c063803880d7 0x13405c802d0c9e 0x9c3b0804305a6 0x218c43687f900d6) (w 0x29443d8871003a 0x23c04e80388117 0xb4c00e88851126 0x9c052806b0ec2)))))) (q (q (q (q (q (w 0x404016408f8116 0x9c3b080a505a6 0x10c047811300d6 0x27640a86dc805b) (w 0x84c3e381970179 0x1d840b18039013a 0x3e403582d30246 0xb454a82f90ede)) (q (w 0x22c01385fb0d86 0x234175406b811e 0x234c40589f90242 0x1ac3728b01038e) (w 0x98c08986190d2a 0xbe40918b2104ca 0x17ec361802d152a 0x9e047808b004e))) (q (q (w 0x9e01385910085 0xb66218cbf03e1 0x192021c5771e31 0x2124026805300c6) (w 0x452026c027003a 0x7408d804d004a 0x18e144873a809b 0x132035c5910099)) (q (w 0x1914242408b990a 0x14c0178064811b 0x96013801d004a 0x124c775810b05e5) (w 0x1dc55b402f8652 0x114c0fd85270546 0x19c437c813b005e 0x186431084d501be)))) (q (q (q (w 0x24c444804d100e 0x218c3fe88851092 0x22c013801d004a 0x28fc2d440278226) (w 0x134c34984450b1e 0x16d438585c109ca 0x120419d89f700f6 0x4a409d812f08de)) (q (w 0x97438d80df01c6 0xb0c37b84d50722 0x22143fe8863009a 0x94013801d0f66) (w 0x114a026c1130116 0x1ecc444804d077e 0x44c00e80250126 0x76035808b004e))) (q (q (w 0x30ea012c30d0d7d 0x34cc39740278452 0x16e2026c8fd120a 0xcf400e4053805a) (w 0x1ae1ac801c80cb 0x242203bc3630039 0x1ac034408b8566 0x2761ab801c811f)) (q (w 0xa3449b84830085 0x11ac3bd87190386 0x216c47b890b0192 0x24ec2fd876f0e2a) (w 0x242430d89e90c52 0x23c006809d0fd2 0x22c446404384d6 0x17ec361804310b6))))) (q (q (q (q (w 0xa444b687c48087 0x32445a879f07fe 0x1864338820910b6 0x22e021826b001a) (w 0xd4406a81e519a9 0x1e7a047c01d187a 0x216c07287c50522 0x22c04781290c9e)) (q (w 0xdda045c04304d6 0x7402088f700fe 0x1fe150801c8083 0x72052c3530039) (w 0xd6c00e40b986ba 0x346294801c817b 0x7206ac1510039 0x53400e40ef829e))) (q (q (w 0x3e61a7801c81ef 0x72080c34b0039 0x19410e410b86a2 0x456032829a8227) (w 0x7208dc0650285 0x87c00e411f8556 0x336066801c8243 0x72091c3550039)) (q (w 0xd8400e412f855e 0x4ee1af801c826f 0x261a09fc34d0039 0x33c00e414380ca) (w 0x51e0f5801c819f 0x720a5ca150039 0x2c6400e414d8742 0x54637f801c829f)))) (q (q (q (w 0x7203cc0790039 0x1945d540d981b2 0x55e6b8801c82a7 0x720acc77f0039) (w 0x1944b541618faa 0x5a603284b082c7 0x720b6cbf90039 0x2d0400e41718ab2)) (q (w 0x5d62f7801c82e7 0x720bbc7430039 0x3b400e417b8b9e 0xc6018801c81db) (w 0x72083c1070039 0x4c00e4183848a 0x6260fa801c8027 0x720c6c8bf0039))) (q (q (w 0x1942a1418f91d2 0x64e3be801c8323 0x8b2088c1110039 0x1e2c00e419780ca) (w 0xd601a801c8333 0x7ca00ec0290039 0x194219402980ca 0x21e0328086833b)) (q (w 0x23fa032c06500dd 0xea4531406f84d6 0x12ec26c82a50c46 0x2dac020413f827e) (w 0x2e4300813f0072 0x216c06488b507aa 0x9ac10486190ce2 0x10603781210086)))))))) (q (q (q (q (q (q (q (w 0x31414b81691765 0x3f4251815b01ee 0x22d41ed86190ce2 0x30cc17f86988173) (w 0x2e47c186b3152a 0x242c06489010aee 0x2064472888d11ee 0x17ec3b786c310b6)) (q (w 0x22c135806f0082 0x17a42d740418412 0x1be07580b10166 0x1f14249853900d9) (w 0x1c4c57180e50072 0x19c4327885b0192 0x4a430d89e90c32 0x10404780ef01aa))) (q (q (w 0x1f4a020c26b0086 0x1b642f88610f9e 0x22e0ed80f91009 0x216c07a804506c9) (w 0xad2047c0390946 0x4a466a84071eda 0x186433880f515c6 0x334045803910b6)) (q (w 0x22e020826b0ec2 0x78c37185a30b39 0x4dc2ea40b9884e 0x1be4203844f08f2) (w 0x23c31081510b72 0x9ac3b0801d0072 0x2140b2408f8082 0x17ac3188514810b)))) (q (q (q (w 0x1b8c3bb84270172 0x26c1e581268173 0x7f409d816f0ca2 0x424167838b0752) (w 0x16d40d98a79000a 0x72062c427100a 0x3d41cf40cd8082 0xe442d810f08fa)) (q (w 0x2d7c04282e281ab 0x216c357867101ea 0x3a614480e9010b 0x3a404282610d65) (w 0x216085814d0512 0x5f42b382910d55 0x3a630c86710072 0x218442480710fa5))) (q (q (w 0x3a457187f510a6 0xe4042812901ee 0x186433885fb0d86 0x23c06680d502a2) (w 0x10413587610116 0x16a2020cc850062 0x1c62f488611ac2 0x1c82042c81f11f5)) (q (w 0x28c087408b80ba 0xe2047c06b111a 0x1c540218067003a 0x10e020808f0bf6) (w 0x23fc01480fd10b5 0x235409c813d0192 0x285c30c867104d6 0xa447f40678c52))))) (q (q (q (q (w 0x6c46a838d0192 0x19c0be817f00de 0x285c30c867104d6 0x6e30d89e90c52) (w 0x16e4097801d0059 0x9ac3b0801b0e76 0xa200dc0410086 0x4f406488ff01fa)) (q (w 0x19c413581190272 0xa63148a170c32 0x10445af83ff0951 0x235426280290072) (w 0x216c33887071216 0x18b2014c6190c42 0x23fc07e84c5153a 0xd1440c88e51216))) (q (q (w 0x2b8c07a8b5f009e 0x1864338801d0072 0x6c014826b10b6 0xb2a00dcc850082) (w 0x36a014c50d0a16 0xc400d402d88fa 0x1cc2ed81408037 0xe3447a88c30356)) (q (w 0x6e642801a8063 0x5ec05e813b0c01 0x6e610801a8083 0x21443e981310995) (w 0x582021c85910c2 0x1602027c42d0d7a 0x572033c4790262 0x7c32787f308fe)))) (q (q (q (w 0xe47c68c3f0d56 0x1ce102801a803f 0x30fc3558cff073d 0x42c0608c650072) (w 0xc82047c18d000e 0x1fa4310864b007a 0x26c0f2808f0126 0x48c04e818d0216)) (q (w 0x3c1201ec0730036 0x39e2047c3310316 0x23c00f814b0e3a 0x153c248401f8666) (w 0x52c38e860914da 0x170c74e844e8147 0x1be43cb84990822 0xe400f80a30c42))) (q (q (w 0x2ec060833318ca 0x26c003828903ca 0xf4091818d0216 0x21c0bf400780e6) (w 0xf6049801f8826 0xf2034c00700d1 0xbe416e403d8aae 0x206401e4073851a)) (q (w 0x4ac0658e28807b 0xf404dc0c911fe 0x265c49d864700e6 0xb0c314861b0c96) (w 0x216c47b8739111a 0x1c00d881911ca 0x163c003c0690bda 0xa342e4823e80d3)))))) (q (q (q (q (q (w 0x28403780f10186 0x71c29e872f01ae 0x1ff4442888b123a 0x24ec44488911092) (w 0x28e30d89e90c52 0x17ec36182b31b6d 0x142406140bb8036 0x1bc078826503f2)) (q (w 0x192c2098801003e 0x191c03989e90c42 0x111a05ec1950c36 0x2f61b980bd049e) (w 0x3c4061846704b1 0x79c17082971876 0x1bbc1818961015a 0x204446e88fb11ea))) (q (q (w 0x2a405d8073017a 0x186c3238629132e 0x9467940ad8036 0x1b0c3098901088e) (w 0x93433240258bf6 0x1a7c0ce85aa8177 0x30c001852d0b92 0x1bc01183b50183)) (q (w 0x17ec361824f0826 0x8543fa861b13d2 0x148429e852510b2 0x17a430c88530176) (w 0x111c42b86291276 0x215c42f8859004a 0x28c00d80ad0fea 0x1c035861300d2)))) (q (q (q (w 0xa2c39840258036 0x79c05082151c7a 0x2a45038cb901ae 0x22144458a3f038e) (w 0x184c44488490ffa 0x2f2050c6291276 0x3bb401c40ad838e 0x201c2b980f50f82)) (q (w 0x2b605480ad0dde 0x24040e482a9082d 0x2ee314899704b2 0x1cbc71e83b90c21) (w 0x99413180bb049a 0x24c22380af030e 0x17a442c84d5100e 0x184c05687f510ae))) (q (q (w 0x284314893b0bda 0x1ac01285ed0b1e 0x7a012c0070036 0x265c310864b1de6) (w 0xbf416e401f8c52 0x14240d340a1851a 0x13d47a0819b0386 0x1bc0788215041a)) (q (w 0x104c779883f003e 0x27a4314893b132e 0x186c32381c70142 0x32e00d80ad8126) (w 0x7bc10a81d91921 0x200441f806f01e2 0x148430d89e90826 0x336314893b038e))))) (q (q (q (q (w 0x208404289030126 0x1062065c01b0196 0x1cc439a86eb0646 0x160c18c84390a7e) (w 0x6fc16c82db1506 0x3c42e285fb0ec6 0xc1c0f7858281ab 0x28412b82590186)) (q (w 0x1bc07880a181aa 0x192c2098b5f02fe 0x265c2fd87630c42 0x186c4f486470c52) (w 0x171447a88dd1022 0x32c47d88fd0126 0x8c39740cb8036 0x5fc0c382170392))) (q (q (w 0x356310864b0826 0x17a442f88590126 0x214c42b807110c2 0x186c4f480cb0fea) (w 0x36e012801b00d2 0x332074c093003d 0x265c779801f09ea 0x7e2f680930c52)) (q (w 0x38a448e40cd8036 0x182c29d82f7066a 0x124c23888af0c0e 0x37c07280390f82) (w 0x1884325841316be 0x33400d86291276 0x94034801b0126 0x48c424406981b6)))) (q (q (q (w 0x17342d5815319e6 0x1b0c429823306d6 0x1a7c30d89e90bf6 0x3be3fa81c90006) (w 0x8c0f781d90a81 0x3de39781f904ae 0x8043078e411091 0x3dc077849f1cca)) (q (w 0x104c0bf806f030e 0x25c43087f50bda 0x18a44cb86210c96 0x17a442b861b13d2) (w 0x1a42c7809310b2 0x1c00d802501b6 0xa0413e8016800f 0xf200bc123070e))) (q (q (w 0x6c47b86210c96 0x2b4484402590b6 0x239404d888c807b 0x71c01e85ed1032) (w 0x18a449d89970572 0x9442d80a511ee 0x18a2012c0070036 0x163c012403d948e)) (q (w 0x1a60758154804b 0x83410a81bf054d 0x265c01e82570826 0x73a04bc0930c52) (w 0x4b424987e5030a 0x39414580390f82 0x104c5af817f01be 0x26e40886210c96))))))) (q (q (q (q (q (q (w 0x1a6128806908cd 0x237440882b9012d 0x26c15988fa812f 0x30ec61a879b00d2) (w 0x23d404b80a51112 0x1c15c881111ba 0x186c32385fb0d86 0x32a034c01b004a)) (q (w 0x6c0348025003e 0x33405e80a2803f 0x71c00f8613014a 0x6c012800700d2) (w 0x834037836a803f 0xf412b8413042a 0x186c4f48629132e 0x2124131836a807b))) (q (q (w 0xae42f680a501ee 0x1c2034c8530fea 0x61c034885f01aa 0x104c0bf803d00de) (w 0x192c15c88610126 0x27a431489970c42 0x215c42987f50c36 0xf2034c8590bd2)) (q (w 0x215c42982b90126 0x8c292403d90b2 0x1bc0c3819b06d6 0x1884325841302fe) (w 0x186c4f486291276 0x93c06b852480df 0x98c61d806f04a2 0x184c01e80a51092)))) (q (q (q (w 0x215c2f4885900d2 0x24ec00f87f510a6 0xae400d80250c52 0x1e00d822b000e) (w 0x30ea00fc0930035 0x66c446807311ca 0x1abc12c8257042a 0x3bcc20980f101d6)) (q (w 0x9600d86190d2a 0x6c1d9804b0885 0x124c4118908807b 0x213c23a853b08f2) (w 0x6f416c87c5007a 0x37c31086e9004a 0x19c40bf812901ca 0x104c07a80390c32))) (q (q (w 0x962c8806b11fe 0x92025c6b504ad 0x1a00fc007003e 0x7c012c85b0b22) (w 0x1a00fc0070b2a 0x1e5461a40698b2a 0xecc6df83db0516 0x23fc3e2849308ea)) (q (w 0x37c779804b11ca 0x48c300404b81ca 0x1be0838079014a 0x1e0c037809d1d4d) (w 0x1b34374804b111a 0xe4485817f0252 0x104c310864b16be 0x7c03486190d2a))))) (q (q (q (q (w 0x6c049801b000e 0x24243bd80a08097 0x1abc48588e511fe 0x3bcc28b85fb0ec6) (w 0x3c407586190d2a 0x192c0bf8b5f0826 0x12c049801b0c42 0x1a400d801f000e)) (q (w 0x12e0618258803f 0x7a034c2f905b2 0x1e01280070b22 0x7e19381d70025) (w 0x24c30c827f100d 0x14745be8170804b 0xea40fe86ad190e 0x7fa037c147075e))) (q (q (w 0x4a403788d50782 0x135406f80e101c6 0x206404987c50826 0x16541db850111ca) (w 0x38a2037c01b000e 0x98c038c71b0d8a 0x1f1401286210492 0x223447288191216)) (q (w 0x165402383b700de 0xfda037c0070036 0x20c34483cf0a72 0x1dc1d78a6703fa) (w 0x14b2039c005008e 0x2bc09e81d903fe 0x235409b807280f3 0x984094801900f2)))) (q (q (q (w 0x111c26a879f03ee 0x2064049888d0826 0x1c02382d311ca 0x1654037845d0036) (w 0x2efc0a484d080e7 0x242c48484470107 0x1c6c366881911ca 0x1cc44686210c32)) (q (w 0x1c00d804700de 0x5fc02b808080df 0x24c46288f7195a 0x192c374881911ca) (w 0x1bc2ca801b0c42 0xa1c1e1819880df 0x1bc00385030036 0xc3404687e880e7))) (q (q (w 0x11e42e0814500ee 0x1d8c374803d08ea 0x111c13282630bf6 0x104c06f881911ca) (w 0x6c31084d50252 0x25640b8403d8a2e 0x235417b887705e6 0xf4462802d1c52)) (q (w 0x206447282d30a2e 0x37c4848047111a 0x135409480ed0826 0x120c2de402d8036) (w 0xaa431f8243061a 0x3240fb81870032 0x98c13280af005a 0x111c20984d50ec6)))))) (q (q (q (q (q (w 0x23fc03989090bf6 0x239440c8093111a 0x1bc00d8007008e 0x12f42988012805b) (w 0x11e43e284750652 0xf647284e50942 0x17342d880411f05 0x60406f803d0c8a)) (q (w 0x239467986c30cce 0x994131801f1032 0x1dd400d8047111a 0x1f1200fc90b0e3e) (w 0x1394250803d0206 0x1c8c46a403d91ca 0xf4322801f0b9a 0x2064472871f0eea))) (q (q (w 0x223413282631216 0x96200fc01b008e 0x46c104800103a2 0x616984a302f6) (w 0x11c4468deb003d 0x40c2988474803f 0x602020c493097a 0x30ec38f8671062e)) (q (w 0x1043e2830b0d8a 0x5cc0ee87130092 0x99400f82f70026 0x2064472801b04c6) (w 0x7e023888d1216 0x1c7c01e82550eb1 0x206400d801f0cca 0x7e023888d1216)))) (q (q (q (w 0x4a443b80490de9 0x135438a81070c96 0x23142fd825b0c42 0x242c049881911ca) (w 0x61c1c786ba807b 0x104c26a87c50e36 0x7c06483b70c42 0x242c40c88e50036)) (q (w 0x1c6c041401f91fe 0x186431084470d9a 0x223401e801f1212 0x239440c80931216) (w 0x6c0038047005a 0x354173401f80de 0xf62c8801e805b 0x1bb40a083910111))) (q (q (w 0xc0ec83290512 0x6f40e4801305ea 0x37c057818701ee 0x201c26a869513d2) (w 0x222451f86190c36 0x24c3fe88851116 0x1702001c5ed008e 0x1ec020c2a3099e)) (q (w 0x1f9c024c12d07f2 0x23843e180e300ee 0x1dc02487e480df 0x3da024c7c101c6) (w 0x13d40c380bb049a 0x186434a8ef3015e 0x1cc46e804880e7 0x184c2f6802f00de))))) (q (q (q (q (w 0x3bcc40380df09aa 0x24c2c786190d2a 0x3cc01880fa8093 0x192c46188f5076a) (w 0x188438386f90dd2 0x1043f24031815e 0x8540fd80770a4e 0xca400981bd04b2)) (q (w 0x1cc4608e810f82 0x201c30985ed0062 0x3bcc26a86210c96 0x10604986190d2a) (w 0x10446e807311c1 0x201c26a82630092 0x184c2c785ed004a 0x163c01e80030126))) (q (q (w 0x10600d8007003e 0x1f92024c0710c41 0x1a1428988d10002 0x39c1d681af0cba) (w 0xbc4df88c10306 0x23f447a80490f82 0x188438d864b11ba 0x135440380af01be)) (q (w 0x3bcc012826504c6 0x24c2c786190d2a 0x241402487c28003 0x61c07181908093) (w 0x69447080ab0f7a 0x2bc30d89e90a0e 0x4c0de80f680df 0x38a427a82f7030e)))) (q (q (q (w 0x17b4169806f0092 0x98c26a8807015e 0x1a54779802504ca 0xc2024c0930c32) (w 0x6f405588bd0806 0x26fc009828900fe 0x4024802f0652 0x1d9c4f480df1de6)) (q (w 0x186c40384d50d2a 0x6049858f0c32 0x30d433f81d10095 0x4001401384ca) (w 0x6c01e80410b1e 0x237a000c01f000e 0x220c0af83d7098a 0x157c2d540039126))) (q (q (w 0x8408a8dbf04b2 0x30d4009869d0046 0x8608982588027 0x27a431086e90025) (w 0x186434a8ef30c36 0x2d44fd40138126 0x193c209820f016e 0xc62011c61b13d2)) (q (w 0x8fa017c0b10166 0xaa414482430b8e 0x1d54002801901b2 0x11c44888850ffa) (w 0x13540c38129015e 0x163c4458a3f100e 0xc6023801b1126 0x163c4458a3f0059))))))))) (q (q (q (q (q (q (q (w 0x222444880310b8a 0x11c04987fd110a 0xf400d801f000e 0x269401f40318002) (w 0x171c013403f9ba6 0x163c00f40278b92 0x199413180728083 0x1354403890311f6)) (q (w 0x92024c6190126 0x101c0558319004e 0x1406c8cd50512 0x3bcc30d89e900ba) (w 0x4a430c86950126 0x2342012c04909aa 0x9c02d80790266 0x36414480ab0cca))) (q (q (w 0xb4c02e80050032 0x3bcc403861b13d2 0x4a430c86950126 0x6c024802509aa) (w 0x1341dc80c0800b 0x61c05d824d0e5e 0x199427a826304ca 0x1447e88f1120a)) (q (w 0x135477980af0092 0x1b341698093100e 0x186c4f486190d2a 0xf400380410036) (w 0xe8a002c0310002 0x27ec20c843b0af2 0x30d4369869d022a 0x199413182651876)))) (q (q (q (w 0x1b345df86951de6 0xdac34380208033 0x3bcc3328263186a 0x146c2be40218d2a) (w 0x4544fd85ab08be 0x15434e801904b2 0x19940108c35027a 0x1a54310864b02fe)) (q (w 0x186c4f485fb0ec6 0xbc30c86cd177e 0x54c71440198046 0x66c2e686a10b56) (w 0x98c07b81c906d6 0x23ec0428665030e 0x186c4f488ed1206 0x186434a80931de6))) (q (q (w 0x8640384d5015e 0x237447a80130cc9 0x201c26a80af0c32 0x6427a802c8027) (w 0x171430c86951de6 0x61c0e481908033 0x141c47080ab1a4e 0x2efc00980190a12)) (q (w 0x3bcc05780210b8a 0x1b34049880709aa 0x27a43b386190d2a 0xc4002858f0c36) (w 0xb4c00d8001007a 0x2222000c01f000e 0x163d988490b66 0x5fc06f81290311))))) (q (q (q (q (w 0x24c000801b1ba6 0x4e33380078036 0x7200cc8070035 0x8d4360401d8002) (w 0x199c40684590e2a 0xc1417d80e5038e 0x24c444800512da 0x221442487b31126)) (q (w 0x19430c401f8ffa 0x8e2c7801c8043 0x8c012c6ab0031 0xb60b38006804f) (w 0x8240884027804e 0x6bc0de837904b2 0x406781590362 0x18c171402f8036))) (q (q (w 0x1400f81c70812 0x191c39387611112 0x1ecc04c80e50cd6 0x9c000801b1092) (w 0x20140bb8682800b 0x1a4714401f8b6a 0x1864223869504ca 0x39407887bd0f86)) (q (w 0x6c049880701d6 0x1841fe88508063 0x9c00080310f5e 0x160168025000a) (w 0x1a2012c0870231 0x1ac002402785fe 0xf607280188063 0x155c01e80e90f81)))) (q (q (q (w 0x11c42d801b0b2a 0x1f12020c0050b1e 0x164442d8591007a 0x76a01ec005008e) (w 0x7e023801f0202 0x13141eb88df1625 0x37c07280750f96 0xc4023801f100e)) (q (w 0x24c01e87610002 0x14020800d0036 0x6c002804701a6 0x7e02383fc801b) (w 0x214403083bf0071 0x1ebc0238857003e 0xf4023800d0126 0x1600d8001000a))) (q (q (w 0x6a006c0a50011 0x281a00fc0010042 0x3db447b8b5f124e 0x3d400c40218126) (w 0xf600e80318072 0x13ec11a82f90cf5 0xc6c22c89c909c6 0x239401080f516be)) (q (w 0x223404988190e72 0x216a010c01b0002 0x3fc74f4041807a 0x26fc194818f006a) (w 0x1260008005023e 0x109c04f81570e79 0x12e00080050d52 0x126024858f0081)))))) (q (q (q (q (q (w 0x155c00e80210071 0x762c7885b0b2a 0xbdc00986c30b19 0xd42c7808b0326) (w 0x1654024801d031e 0x3d400f40138002 0x864248889003b 0x9601c8025003d)) (q (w 0x2c342ca831f0705 0x408f8005137e 0x156c0c9805c806b 0x165400280011212) (w 0x1040098137006a 0xbc17b858c8027 0x19b433389970d86 0x165400d80070126))) (q (q (w 0x1e2c780410026 0x220c44980210049 0x6c3fe88491112 0x861818db68027) (w 0x16e42ea84970861 0x40a880050122 0x3d42da8038804b 0x164401e402f81be)) (q (w 0x126143801a806b 0x67c0a783f109d5 0x109c04f81db01a2 0x41c480050d52) (w 0x12601a8048809b 0x76c02681430189 0x128c00286a9013e 0x43b0838902a2)))) (q (q (q (w 0x1d8402480250062 0x223a012c007006a 0x16e421884970a92 0x1352024c0050002) (w 0x216c0248861018e 0xe43d5876110ae 0x1fd4429884900c2 0x1c000801b004a)) (q (w 0x4bc03e8052804b 0x12600280010e76 0x175409784931885 0x14054873b0b72) (w 0xa029c00102a2 0x46400f817901be 0x4c44188931112 0x38a404980268007))) (q (q (w 0x254014865f11a6 0x3ac0788471080e 0x18a44cb801901be 0x14c00284930036) (w 0x1d840298cc70ec2 0x9e1108dbe8027 0x23440b18059107d 0x131404984d51b7e)) (q (w 0x30d402b828a80ab 0x13542238dbf1de6 0x18a437389970126 0x9c02a80291866) (w 0x3ac07884750766 0x14249801901be 0x18a437385fb0d86 0x56c3b080530036))))) (q (q (q (q (w 0x9744e789b90026 0x1d8401e80530006 0xc40128035000e 0x127c09d80428007) (w 0x40a880051dda 0xe404980508027 0x6c4288013004f 0x21643b0885b10ae)) (q (w 0xc3d587610092 0x1bda001c007004a 0x4e44287fd0ad2 0x220a012c5910081) (w 0xba009c8910026 0x6c0b580298202 0x22240e382890002 0x84549402f8036))) (q (q (w 0xa2400d809302d6 0x1c3b0800103b6 0x1d8400081db0052 0x40ed802f000e) (w 0x9400380030ec2 0x11400f88fa8043 0x94010803901ea 0xf5402f401f8006)) (q (w 0x17041e984d50982 0x9442b801b0126 0x403089b70072 0x23ea00fc003003e) (w 0x4c00d40218606 0x237a009c01f0006 0x24c1eb874109da 0x23b4410890311b2)))) (q (q (q (w 0x1b0c00d82b301be 0x8200cc0190bf6 0xe407a819700ca 0x400986190032) (w 0xc01280070036 0x47403c4003803e 0x24c0bf841307ae 0x18a437388530fea)) (q (w 0x215c428885908ba 0xb0c32580270036 0xc42c885110ae 0x7c01280070036) (w 0x1e0358003805a 0x1e5c3c380670b81 0x124c05f804c8027 0xc0028001013a))) (q (q (w 0x2942874019800e 0x140018c3f0246 0x1c02380190172 0xca00cc0030002) (w 0x6c0528bf70802 0x7e00280030316 0x3e00180a5001d 0x48c007800d0359)) (q (w 0x140018001187e 0x23c04e80dc801b 0x48c00781350076 0x408681ad014a) (w 0x14001818b008e 0xe400f800c801f 0x41c00380470032 0x1e7c001801b0b2a))))))) (q (q (q (q (w 0x7437740198b22 0x29409180390066 0x11c025832d0aba 0x14001818b0032) (w 0x4097804e803b 0x4941e68550803f 0x6c082802b040e 0x29c0018047000a)) (q (w 0xdc33b800904f6 0x2600280030316 0x294004801f001d 0xfa004c0030246) (w 0x8c004400f81ea 0x260038019003a 0x31440b6800f0ddd 0x2ed408b81230656))) (q (q (w 0x62c00c801b0012 0x8c01c801d000a 0xa1a004c003008e 0x6c19a80a5002e) (w 0x41c0068003000a 0x1400d818b0012 0x2600c80070006 0x274001400d858e)) (q (w 0x18843258edc801f 0x11c04e804d0072 0x6c0048093000e 0xc00680190ec2) (w 0x192c5af806c8013 0x17ec3108715001e 0x2e401c801b0126 0x400c87610012)))) (q (q (q (w 0xc0238007001a 0x29409181748003 0x40028003187e 0x4a002c003013a) (w 0x4002809d198e 0xe2000c003000e 0x188432580011dba 0x140498003008e)) (q (w 0xe00580018036 0x2002c3970001 0x4400040078726 0x2e00a80008013) (w 0x12fa006c3950001 0x3600680050456 0xc004800b0e25 0x201c06f84768007))) (q (q (w 0x40038005112e 0x1e6428002800b 0xf4c45285910005 0x14006889b07ae) (w 0xc2c788a90126 0x70002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h48 h55 h59 h61 h79 h94 h95 h103 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u38 := (R u48 (R u40 (R u39 Z2013 39) 40) 48)
  have u36 := (R u48 (R u40 (R u39 Z2016 39) 40) 48)
  have u56 := (R u48 (R u40 (R u39 Z2019 39) 40) 48)
  have u8 := (R u48 (R u40 (R u39 Z2020 39) 40) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576540 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3990,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1010 82),(R u40 (R u39 Z1965 39) 40),Z3112⟩,⟨⟨Z289,Z4068,Z289,Z289⟩,Z1228,Z2233,Z3500⟩,⟨⟨Z547,Z4159,Z547,Z547⟩,Z1400,Z2538,Z3735⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2787,Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1052,Z2093,(R u94 Z3221 94)⟩,⟨⟨(R Z401 u104 104),Z4090,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1262,(R Z2275 u112 112),Z3560⟩,⟨Z614,Z1426,(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1731 98),(R (R Z2911 u104 104) u128 128),(R Z3915 u8 8)⟩⟩,⟨⟨⟨Z187,Z4031,Z187,Z187⟩,(R u94 (R u82 Z1113 82) 94),(R u34 Z2131 34),Z3325⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),Z2329,Z3613⟩,⟨Z637,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2673 u36 36) u56 56),Z3808⟩,⟨Z924,Z1792,(R (R Z2964 u123 123) u125 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4049,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1182,(R (R Z2191 u47 47) u59 59),Z3452⟩,⟨⟨(R u15 Z513 15),Z4143,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1366 u31 31) u59 59),Z2375,Z3670⟩,⟨(R (R Z697 u16 16) u30 30),(R u94 Z1535 94),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨Z966,Z1886,Z2998,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,Z2065,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4073,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1235,(R Z2247 u36 36),Z3521⟩,⟨⟨(R Z559 u79 79),(R Z4163 u56 56),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1404,(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨Z817,Z1659,Z2795,(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,Z2103,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z405 u104 104),Z4094,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1273,(R (R Z2297 u47 47) u61 61),Z3575⟩,⟨Z618,Z1430,Z2623,Z3786⟩,⟨(R u82 Z901 82),(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),Z3920⟩⟩,⟨⟨⟨Z194,Z4035,Z194,Z194⟩,(R u82 Z1121 82),(R u98 Z2145 98),Z3335⟩,⟨⟨(R u65 Z452 65),Z4122,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),Z2335,Z3617⟩,⟨Z652,(R u94 Z1478 94),Z2690,Z3816⟩,⟨Z936,(R u98 Z1828 98),Z2969,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4054,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1208 u8 8) u56 56),Z2200,Z3462⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1381,(R Z2379 u112 112),Z3686⟩,⟨(R u94 Z705 94),(R u94 Z1540 94),(R u119 Z2729 119),Z3864⟩,⟨(R u18 Z972 18),(R Z1899 u103 103),Z3016,(R Z3957 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4005,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1037,Z2076,(R Z3123 u128 128)⟩,⟨⟨(R u39 Z319 39),Z4077,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1245,Z2258,Z3539⟩,⟨⟨Z593,Z4167,Z593,Z593⟩,Z1412,(R u98 (R u82 Z2583 82) 98),Z3749⟩,⟨Z830,(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2837 119) 127),(R Z3903 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4021,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1074,Z2112,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u1 Z420 1),Z4098,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1282,Z2307,Z3582⟩,⟨(R u15 Z622 15),Z1437,Z2630,Z3793⟩,⟨(R u82 Z907 82),(R u98 (R Z1745 u66 66) 98),Z2946,Z3924⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1135,(R u98 Z2154 98),Z3372⟩,⟨⟨Z478,Z4127,Z478,Z478⟩,(R u94 (R u82 Z1332 82) 94),(R u48 Z2345 48),Z3632⟩,⟨Z664,(R (R Z1499 u95 95) u125 125),Z2694,Z3835⟩,⟨Z941,(R u98 Z1841 98),Z2981,Z3943⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z4059,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3467⟩,⟨⟨(R u15 Z529 15),Z4151,(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1391 u123 123),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3706⟩,⟨(R u94 Z714 94),(R u94 Z1546 94),Z2745,Z3874⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3086,Z3981⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4009 u56 56),Z88,Z88⟩,Z1044,Z2086,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4083,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1254,(R Z2270 u112 112),Z3546⟩,⟨Z600,Z1421,Z2597,Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1695 65) 98),(R u127 (R u119 Z2850 119) 127),(R Z3911 u8 8)⟩⟩,⟨⟨⟨Z175,Z4027,Z175,Z175⟩,(R u18 Z1088 18),(R u34 Z2119 34),Z3318⟩,⟨⟨(R u1 Z426 1),Z4102,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨(R u15 Z631 15),Z1441,(R Z2644 u123 123),Z3801⟩,⟨(R u82 Z914 82),(R u39 Z1765 39),(R (R Z2959 u123 123) u125 125),Z3929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4045,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3424⟩,⟨⟨Z498,Z4131,Z498,Z498⟩,Z1349,Z2363,Z3639⟩,⟨(R Z668 u79 79),(R u94 Z1530 94),Z2706,Z3841⟩,⟨Z960,(R u39 Z1867 39),Z2992,Z3947⟩⟩,⟨⟨⟨Z282,Z4063,Z282,Z282⟩,Z1224,Z2223,Z3493⟩,⟨⟨Z536,Z4155,Z536,Z536⟩,Z1395,Z2512,Z3722⟩,⟨(R u15 Z735 15),(R u94 Z1552 94),(R (R Z2776 u38 38) u56 56),Z3881⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R Z3093 u59 59),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3991,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),(R u39 Z1971 39),Z3113⟩,⟨⟨(R Z298 u66 66),Z4069,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1229,(R u48 Z2235 48),Z3505⟩,⟨⟨Z548,Z4160,Z548,Z548⟩,Z1401,Z2539,Z3737⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1631 u16 16) u31 31),Z2788,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,Z2096,(R u94 Z3222 94)⟩,⟨⟨(R Z402 u104 104),Z4091,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1264,Z2276,Z3561⟩,⟨Z615,Z1427,(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨(R u18 Z894 18),(R u98 Z1732 98),Z2912,(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4032,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1114 82),(R u34 Z2132 34),Z3327⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),(R u48 Z2330 48),Z3614⟩,⟨Z643,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2678,Z3809⟩,⟨Z926,(R Z1794 u103 103),Z2965,Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4050,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1184,(R (R Z2193 u47 47) u59 59),Z3456⟩,⟨⟨(R u15 Z517 15),Z4144,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1367 u31 31) u59 59),(R Z2376 u112 112),Z3680⟩,⟨(R u94 Z700 94),(R u94 Z1536 94),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨Z967,Z1887,Z3003,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1025,Z2067,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u39 Z316 39),Z4074,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1236,Z2252,Z3524⟩,⟨⟨(R Z560 u79 79),(R Z4164 u56 56),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1406,(R u34 (R u18 Z2560 18) 34),Z3742⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),Z2802,(R Z3900 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4018,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,Z2106,(R u63 Z3265 63)⟩,⟨⟨Z406,(R Z4095 u56 56),Z406,Z406⟩,Z1274,(R (R Z2299 u47 47) u61 61),Z3577⟩,⟨(R u15 Z619 15),Z1432,Z2624,Z3787⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z3921⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4036,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1129,(R u98 Z2148 98),Z3337⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,(R u94 (R u82 Z1325 82) 94),Z2339,Z3618⟩,⟨Z653,(R u94 Z1479 94),Z2691,Z3817⟩,⟨Z937,(R u98 Z1829 98),Z2971,Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1210,Z2205,Z3463⟩,⟨⟨(R u15 Z524 15),Z4148,(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z1388 u95 95),(R Z2381 u112 112),Z3697⟩,⟨(R u94 Z707 94),(R u94 Z1541 94),Z2736,Z3866⟩,⟨(R u18 Z974 18),(R Z1900 u103 103),Z3017,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z2077,Z3177⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4078,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1247,Z2259,Z3540⟩,⟨Z597,Z1413,(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2841 119) 127),(R Z3905 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z2114,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z421 1),Z4099,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1283,Z2309,Z3587⟩,⟨Z625,Z1438,(R u119 Z2632 119),Z3794⟩,⟨(R u82 Z909 82),Z1746,Z2947,Z3925⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4042,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3375⟩,⟨⟨(R Z483 u2 2),Z4128,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1341,(R Z2354 u38 38),Z3633⟩,⟨(R Z665 u79 79),(R u94 Z1527 94),Z2696,Z3837⟩,⟨Z948,(R Z1850 u104 104),Z2989,Z3944⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,Z1216,(R Z2220 u123 123),Z3488⟩,⟨⟨(R u15 Z530 15),Z4152,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1392 u95 95) u123 123),Z2488,Z3716⟩,⟨(R u94 Z716 94),(R u94 Z1547 94),(R Z2751 u125 125),Z3875⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3087,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4010 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1046,Z2088,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4084,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1256,(R Z2271 u112 112),Z3547⟩,⟨Z606,Z1423,Z2598,Z3762⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1726 34),(R u119 (R Z2855 u103 103) 119),(R Z3912 u8 8)⟩⟩,⟨⟨⟨Z184,Z4028,Z184,Z184⟩,(R u18 Z1089 18),(R u34 Z2122 34),Z3319⟩,⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3594⟩,⟨(R u15 Z632 15),Z1446,Z2647,Z3803⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1770 u36 36),(R (R Z2960 u123 123) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4046 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u119 Z1162 119),Z2166,Z3445⟩,⟨⟨(R Z509 u66 66),Z4132,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1355,Z2364,Z3641⟩,⟨Z671,(R u94 Z1532 94),Z2707,Z3847⟩,⟨Z961,(R u39 Z1868 39),Z2994,Z3948⟩⟩,⟨⟨⟨Z283,Z4064,Z283,Z283⟩,Z1225,(R u48 Z2224 48),Z3495⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,Z1397,Z2513,Z3724⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1606,(R (R Z2779 u38 38) u56 56),Z3882⟩,⟨(R u82 Z1007 82),(R Z1955 u104 104),(R Z3094 u59 59),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3992,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3117⟩,⟨⟨Z300,Z4071,Z300,Z300⟩,Z1230,(R u48 Z2236 48),Z3506⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,Z1402,Z2541,Z3738⟩,⟨Z814,(R u94 Z1643 94),Z2793,(R Z3895 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4015,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1059,Z2097,(R u94 Z3223 94)⟩,⟨⟨(R Z403 u104 104),Z4092,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1265,Z2281,Z3572⟩,⟨Z616,Z1428,(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨(R u18 Z898 18),(R u98 Z1735 98),Z2921,(R Z3917 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4033,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u94 (R u82 Z1119 82) 94),(R u34 Z2134 34),Z3328⟩,⟨⟨(R u65 Z449 65),(R Z4120 u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 (R u82 Z1319 82) 94),(R u48 Z2332 48),Z3615⟩,⟨Z650,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2681,Z3810⟩,⟨Z934,(R Z1795 u103 103),Z2966,(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4051,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1187,(R (R Z2195 u47 47) u59 59),Z3458⟩,⟨⟨(R u15 Z518 15),(R Z4145 u56 56),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1370,(R Z2377 u112 112),Z3683⟩,⟨Z701,(R u94 Z1538 94),(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨Z969,Z1888,Z3004,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3998,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,Z2070,(R Z3121 u123 123)⟩,⟨⟨(R u15 Z317 15),(R Z4075 u56 56),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1239,Z2253,Z3536⟩,⟨⟨(R Z564 u79 79),Z4165,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1407,(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),Z2804,(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4019,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,Z2109,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u1 Z408 1),(R Z4096 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1277,(R (R Z2300 u47 47) u61 61),Z3578⟩,⟨(R u15 Z620 15),Z1433,(R u119 Z2626 119),Z3789⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),(R (R Z2935 u59 59) u61 61),Z3922⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4037,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1130,(R u98 Z2151 98),Z3339⟩,⟨⟨Z460,Z4125,Z460,Z460⟩,(R u82 Z1329 82),(R u48 Z2341 48),Z3619⟩,⟨Z654,(R u94 Z1481 94),Z2692,Z3823⟩,⟨Z938,(R u98 Z1839 98),Z2972,Z3941⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4057,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1211,Z2211,Z3464⟩,⟨⟨(R u15 Z525 15),Z4149,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1389 u95 95) u123 123),(R u48 (R u40 Z2446 40) 48),Z3703⟩,⟨(R u94 Z711 94),(R u94 Z1542 94),(R u119 Z2738 119),Z3868⟩,⟨(R u18 Z981 18),(R Z1901 u103 103),Z3071,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z2080,Z3194⟩,⟨⟨Z329,Z4081,Z329,Z329⟩,Z1248,Z2265,Z3543⟩,⟨Z598,Z1415,(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1692 65) 98),(R u127 (R u119 Z2843 119) 127),(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2115,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u1 Z423 1),Z4100,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1285,(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z628,Z1439,(R u119 Z2633 119),Z3799⟩,⟨(R u82 Z910 82),(R u39 Z1763 39),Z2948,Z3926⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4043,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3417⟩,⟨⟨Z486,(R Z4129 u56 56),Z486,Z486⟩,Z1343,Z2361,Z3635⟩,⟨(R Z666 u79 79),(R u94 Z1528 94),Z2697,Z3839⟩,⟨Z951,Z1852,Z2990,Z3945⟩⟩,⟨⟨⟨Z276,(R Z4061 u56 56),Z276,Z276⟩,Z1222,(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨⟨(R u15 Z531 15),Z4153,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1393 u95 95) u123 123),Z2499,Z3719⟩,⟨(R u94 Z717 94),(R u94 Z1548 94),Z2753,Z3879⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z3091,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4011,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,Z2089,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4088,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1259,(R Z2272 u112 112),Z3553⟩,⟨Z612,Z1424,Z2610,Z3763⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),(R u119 Z2886 119),(R Z3913 u8 8)⟩⟩,⟨⟨⟨Z185,Z4029,Z185,Z185⟩,(R u18 Z1095 18),(R u34 Z2125 34),Z3321⟩,⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1297 18),(R Z2327 u125 125),Z3595⟩,⟨(R u15 Z633 15),Z1447,Z2656,Z3805⟩,⟨Z917,Z1780,(R (R Z2961 u123 123) u125 125),Z3932⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4047,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u119 Z1168 119),Z2170,Z3449⟩,⟨⟨(R Z510 u66 66),Z4141,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1363 u31 31) u59 59),Z2365,Z3644⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1533 94),Z2710,Z3848⟩,⟨Z963,Z1872,Z2995,Z3950⟩⟩,⟨⟨⟨Z287,Z4065,Z287,Z287⟩,Z1226,(R u48 Z2229 48),Z3496⟩,⟨⟨Z542,Z4157,Z542,Z542⟩,Z1398,Z2525,Z3726⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1628 u30 30) u31 31),Z2781,Z3883⟩,⟨(R u82 Z1008 82),(R u40 (R u39 Z1959 39) 40),(R Z3096 u59 59),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z2064,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z314 15),Z4072,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1231,(R u48 Z2242 48),Z3517⟩,⟨⟨Z558,(R Z4162 u56 56),Z558,Z558⟩,Z1403,(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨Z815,(R (R Z1657 u95 95) u128 128),Z2794,(R Z3896 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,Z2102,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4093,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1268,Z2283,Z3574⟩,⟨Z617,Z1429,(R u119 Z2621 119),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),Z2922,Z3918⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4034,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2137 34),Z3333⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R u48 Z2333 48),Z3616⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),Z2682,Z3813⟩,⟨Z935,(R u98 Z1827 98),Z2968,Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4052,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1205 u8 8) u56 56),(R (R Z2196 u47 47) u59 59),Z3460⟩,⟨⟨(R u15 Z519 15),(R Z4146 u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1375,(R Z2378 u112 112),Z3684⟩,⟨(R u94 Z703 94),(R u94 Z1539 94),(R u119 Z2727 119),Z3861⟩,⟨Z970,Z1898,Z3015,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4003,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,Z2074,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4076,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1242,Z2257,Z3538⟩,⟨⟨Z565,Z4166,Z565,Z565⟩,Z1411,(R u98 (R u82 Z2577 82) 98),Z3747⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2834 119) 127),(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1072,Z2111,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,(R (R Z2302 u47 47) u61 61),Z3579⟩,⟨(R u15 Z621 15),Z1436,(R u119 Z2627 119),Z3792⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),(R (R Z2938 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4039,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1132,(R u98 Z2152 98),Z3341⟩,⟨⟨Z472,Z4126,Z472,Z472⟩,(R u94 (R u82 Z1331 82) 94),(R u48 Z2342 48),Z3620⟩,⟨Z663,Z1490,Z2693,Z3830⟩,⟨Z940,(R u98 Z1840 98),Z2978,Z3942⟩⟩,⟨⟨⟨Z244,Z4058,Z244,Z244⟩,Z1213,(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨⟨Z528,Z4150,Z528,Z528⟩,(R (R Z1390 u95 95) u123 123),(R u48 (R u40 Z2449 40) 48),Z3704⟩,⟨(R u94 Z713 94),(R u94 Z1545 94),(R u119 Z2739 119),Z3873⟩,⟨(R u18 Z983 18),(R Z1904 u103 103),Z3085,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4008,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1043,Z2083,(R Z3198 u61 61)⟩,⟨⟨Z332,Z4082,Z332,Z332⟩,Z1251,Z2269,Z3545⟩,⟨Z599,Z1418,Z2594,Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1694 65) 98),(R u127 (R u119 Z2847 119) 127),(R Z3908 u8 8)⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,(R u18 Z1083 18),Z2117,Z3317⟩,⟨⟨(R u1 Z424 1),Z4101,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1286,(R Z2324 u111 111),Z3591⟩,⟨(R u15 Z630 15),Z1440,(R u119 Z2639 119),Z3800⟩,⟨(R u82 Z912 82),(R u39 Z1764 39),Z2958,Z3927⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4044,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3422⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,Z1344,Z2362,Z3637⟩,⟨(R Z667 u79 79),(R u94 Z1529 94),Z2700,Z3840⟩,⟨Z952,(R u39 Z1866 39),Z2991,Z3946⟩⟩,⟨⟨⟨Z277,Z4062,Z277,Z277⟩,Z1223,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨⟨Z532,(R Z4154 u56 56),Z532,Z532⟩,Z1394,Z2511,Z3721⟩,⟨Z719,(R u94 Z1551 94),Z2762,Z3880⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R Z3092 u59 59),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4012,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,Z2091,Z3220⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,Z1260,(R Z2274 u112 112),Z3559⟩,⟨Z613,Z1425,(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1730 98),(R u119 Z2892 119),(R (R Z3914 u8 8) u56 56)⟩⟩,⟨⟨⟨Z186,(R Z4030 u56 56),Z186,Z186⟩,(R u94 (R u82 Z1107 82) 94),(R u34 Z2128 34),Z3323⟩,⟨⟨(R u65 Z443 65),Z4117,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1302 18),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨(R u15 Z634 15),Z1464,(R (R Z2670 u36 36) u56 56),Z3806⟩,⟨Z922,Z1781,(R Z2962 u123 123),Z3933⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1176 u95 95),Z2174,Z3451⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,(R (R Z1364 u31 31) u59 59),Z2374,Z3665⟩,⟨(R (R Z695 u16 16) u30 30),(R u94 Z1534 94),Z2719,Z3849⟩,⟨Z964,(R Z1877 u38 38),Z2997,Z3951⟩⟩,⟨⟨⟨Z288,Z4066,Z288,Z288⟩,Z1227,(R u48 Z2230 48),Z3498⟩,⟨⟨Z546,(R Z4158 u56 56),Z546,Z546⟩,Z1399,Z2537,Z3733⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2782,Z3884⟩,⟨(R u82 Z1009 82),(R u40 (R u39 Z1962 39) 40),Z3111,Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
