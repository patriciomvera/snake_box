import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2573632 : Store4 := (node (node (node (node (node (lf 155655) (lf 32439284441139) (lf 14967087315) (lf 3227907)) (node (lf 10134659219) (lf 33539064422427) (lf 194620672491619) (lf 3211591)) (node (lf 53330676293661) (lf 14027399367) (lf 68726792478797) (lf 3408255)) (node (lf 102815948431499) (lf 62128917192777) (lf 134156727763122) (lf 131954281152576))) (node (node (lf 13355835527) (lf 133603213631667) (lf 1810525) (lf 3440927)) (node (lf 100065759912070) (lf 68723839311931) (lf 131407277777063) (lf 3539287)) (node (lf 30239724216359) (lf 129206509478091) (lf 132507057627309) (lf 1982578)) (node (lf 7315267629) (lf 7718199315) (lf 139104933028021) (lf 128658296356966))) (node (node (lf 10403029131) (lf 16443154581) (lf 16980353181) (lf 3326251)) (node (lf 102814874558611) (lf 11806492703664571285536) (lf 136905372803303) (lf 3309929)) (node (lf 127005338427527) (lf 7315628109) (lf 1974385) (lf 113260167282716)) (node (lf 97318524510351) (lf 14295916693) (lf 16712106216) (lf 97318524510351))) (node (node (lf 43433863536651) (lf 66524279136309) (lf 12987084341976047943712) (lf 3211577)) (node (lf 990879889489084564) (lf 5302181895) (lf 131407546245323) (lf 3424627)) (node (lf 15637815465) (lf 1504246261309030414) (lf 1085498367919390896) (lf 131953610063926)) (node (lf 62126769446957) (lf 8120967257) (lf 3129472) (lf 62126769446957)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 14832787611) (lf 3350935)) (node (lf 12013723795) (lf 1414163272302936090) (lf 15705358563) (lf 3244363)) (node (lf 123708011454621) (lf 14564335817) (lf 62129722466349) (lf 3539327)) (node (lf 129205167055019) (lf 123709085573321) (lf 68727329415221) (lf 126457662455886))) (node (node (lf 7305658333200028598407) (lf 1089973376620331187) (lf 53332555702301) (lf 3178789)) (node (lf 119307280507029) (lf 68723570860061) (lf 1071984270166769830) (lf 3375457)) (node (lf 56628540203047) (lf 129206375243915) (lf 1135039063399170220) (lf 100065759117336)) (node (lf 15906250925) (lf 16309182611) (lf 1117027414004367540) (lf 138553901154406))) (node (node (lf 13624270987) (lf 1396146674501828646) (lf 123709890863261) (lf 3506479)) (node (lf 12550643867) (lf 12953452704) (lf 136905372803273) (lf 3178861)) (node (lf 1035923583082487942) (lf 14832771277) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 131403384971431) (lf 16443482325) (lf 68727329366077) (lf 131403384971431))) (node (node (lf 5301985295) (lf 66524279136297) (lf 123710025179345) (lf 3506491)) (node (lf 19193397274) (lf 113812943986823) (lf 130307900137643) (lf 3342709)) (node (lf 32438747504683) (lf 8191291231262545068174) (lf 64329148555315) (lf 113262180548666)) (node (lf 132503030849709) (lf 66526963769429) (lf 8658067569) (lf 132503030849709)))) (node (node (node (lf 4764852231) (lf 11289920813158069854226) (lf 14966939803) (lf 3547567)) (node (lf 14161436819) (lf 12550815914) (lf 57731273482279) (lf 3490127)) (node (lf 123158188531868) (lf 15638012041) (lf 139104396091627) (lf 1490998)) (node (lf 1053937981860438154) (lf 132506252353737) (lf 13724936101522781667380) (lf 136353267253326))) (node (node (lf 1138699) (lf 3825639475) (lf 15101305045) (lf 3309861)) (node (lf 972861642219094152) (lf 68723839311917) (lf 62129454243913) (lf 3514795)) (node (lf 10847144907794660253702) (lf 15772246155) (lf 16175194287) (lf 126454038577176)) (node (lf 26941189349415) (lf 6241820755) (lf 66528305946681) (lf 138554169589866))) (node (node (lf 7453250302387237781643) (lf 100617327796375) (lf 9298167940976408625308) (lf 3277107)) (node (lf 1286173) (lf 1679561) (lf 1117020816129196200) (lf 3285391)) (node (lf 3825541159) (lf 15906480269) (lf 111225898279994892218925104) (lf 133052584837166)) (node (lf 1071953480082833550) (lf 188022394601542) (lf 14020102025498287898684) (lf 1071953480082833550))) (node (node (lf 95667109314694) (lf 35737953443865) (lf 123709890896033) (lf 3408193)) (node (lf 1318945) (lf 126457260597382) (lf 1071986469458690218) (lf 3449251)) (node (lf 58827831894059) (lf 8781650092016033906830) (lf 1666395641519685682) (lf 131953878499386)) (node (lf 132504104607917) (lf 136903762026649) (lf 8658034785) (lf 132504104607917)))) (node (node (node (lf 11208302727) (lf 133602945179827) (lf 122060556353690) (lf 3277083)) (node (lf 100615582834835) (lf 102816283967642) (lf 1612345848116068390) (lf 3359063)) (node (lf 1482921) (lf 58829174300683) (lf 139104127639725) (lf 1835104)) (node (lf 3288703019) (lf 1080987069898653896) (lf 136905641320629) (lf 131956428636256))) (node (node (lf 2885902347) (lf 7852204085) (lf 16980353237) (lf 3309863)) (node (lf 3959660571) (lf 35738222010401) (lf 66528037642313) (lf 3342691)) (node (lf 100616656707719) (lf 6241755211) (lf 16040911055) (lf 136349643374616)) (node (lf 1360113478899417102) (lf 7852499029) (lf 13872528070710125068344) (lf 138555109113976))) (node (node (lf 112161729912970) (lf 100617260679318) (lf 1843297) (lf 3424567)) (node (lf 121506840682645) (lf 1630279) (lf 1630362445917470794) (lf 3457393)) (node (lf 7046897705) (lf 44535523106831) (lf 132507192074417) (lf 113261912113206)) (node (lf 62125695688749) (lf 1777753) (lf 16980541660) (lf 62125695688749))) (node (node (lf 1204243) (lf 94300641436780481642561560) (lf 1013431976446263456) (lf 3178821)) (node (lf 4362346521) (lf 7047028807) (lf 1941613) (lf 3391869)) (node (lf 10994736881380184383498) (lf 53331750412361) (lf 134706483585203) (lf 113262583201856)) (node (lf 1080969475564880044) (lf 136903761928345) (lf 8657838145) (lf 1080969475564880044))))) (node (node (node (node (lf 141838208024582) (lf 63225610018867) (lf 14967087307) (lf 3260675)) (node (lf 10403094675) (lf 32439015923739) (lf 194621209362531) (lf 3293511)) (node (lf 53330676293657) (lf 14564270279) (lf 68726792478765) (lf 3441023)) (node (lf 129205167038635) (lf 12396716465226540220488) (lf 133605831098546) (lf 136352327729216))) (node (node (lf 11208417415) (lf 133602945163411) (lf 68725987057749) (lf 3473695)) (node (lf 100065692762246) (lf 33539064504349) (lf 1071984270166999238) (lf 3244381)) (node (lf 56628003282983) (lf 113813212455051) (lf 139104127393965) (lf 2031736)) (node (lf 7315365933) (lf 1522279351851835410) (lf 136905641074869) (lf 131956831289446))) (node (node (lf 11476770955) (lf 134152566751380) (lf 139103322218709) (lf 3359023)) (node (lf 10537361555) (lf 11806492703664302850080) (lf 132506789404873) (lf 3342697)) (node (lf 127005875298439) (lf 14027432139) (lf 62129722695729) (lf 123155772080156)) (node (lf 131403519221931) (lf 14832836821) (lf 16712106200) (lf 131403519221931))) (node (node (lf 3154239495) (lf 35737953558569) (lf 123710025212121) (lf 3309881)) (node (lf 990879889489084556) (lf 6912794631) (lf 131407546245291) (lf 3178869)) (node (lf 15637749897) (lf 1504245711217672206) (lf 1085498367650955440) (lf 136351656640566)) (node (lf 62126769446953) (lf 6510288921) (lf 1958111) (lf 62126769446953)))) (node (node (node (lf 9799024774) (lf 63225878470707) (lf 14832722075) (lf 3449251)) (node (lf 14161207443) (lf 1414162721943142426) (lf 16242229475) (lf 3260747)) (node (lf 123708011454617) (lf 15638077641) (lf 13429734148749316948012) (lf 1245208)) (node (lf 129204361715851) (lf 132505178595529) (lf 68727597867093) (lf 128656685744206))) (node (node (lf 110511187370119) (lf 1089971177462849682) (lf 68725987057693) (lf 3195173)) (node (lf 119307817394327) (lf 35738221977629) (lf 1071983720075411622) (lf 3408225)) (node (lf 56628003266567) (lf 15772278987) (lf 16175194347) (lf 102264782405656)) (node (lf 15906218125) (lf 133055135768722) (lf 1135041812513849524) (lf 131957099724906))) (node (node (lf 11476885643) (lf 170428060852274) (lf 139103322218653) (lf 3522863)) (node (lf 12550627475) (lf 12953452704) (lf 136905372803241) (lf 3244397)) (node (lf 1035927981128999046) (lf 15906513101) (lf 13577380161132188991536) (lf 133051376877596)) (node (lf 792729753094504590) (lf 14832803989) (lf 14020102025498824900700) (lf 792729753094504590))) (node (node (lf 9961593105863866925062) (lf 66524279136281) (lf 123710025179297) (lf 3522875)) (node (lf 157232310468622) (lf 127007486173319) (lf 131407411765419) (lf 3252619)) (node (lf 58827026571307) (lf 8781587041621250719886) (lf 63228563054643) (lf 123157785346106)) (node (lf 106114751783081) (lf 66526963769417) (lf 8658067553) (lf 106114751783081)))) (node (node (node (lf 4765048839) (lf 11289920815357093109778) (lf 14161633435) (lf 3383707)) (node (lf 99516339658901) (lf 12550815898) (lf 56631493189671) (lf 3260753)) (node (lf 368681) (lf 8560262142083443769480) (lf 132507057873101) (lf 1523770)) (node (lf 1053944578930204810) (lf 8855446076609906966728) (lf 13724936103172250435636) (lf 138552290541646))) (node (node (lf 1812062219) (lf 4094074931) (lf 15101305037) (lf 3326245)) (node (lf 972865490711134344) (lf 68723839311901) (lf 62129454243881) (lf 3539297)) (node (lf 10847144912192706764806) (lf 1053955576194228362) (lf 16040943847) (lf 128653061865496)) (node (lf 26941189349391) (lf 7852433491) (lf 66527500640313) (lf 133057014022256))) (node (node (lf 112710479093899) (lf 100617260679318) (lf 1843423) (lf 3309875)) (node (lf 88521223397525) (lf 1745097) (lf 1117024664621220008) (lf 3375473)) (node (lf 7046766631) (lf 8707854109071898132620) (lf 132507192107241) (lf 136351119769646)) (node (lf 1071952929991475342) (lf 22951952466) (lf 139104664527069) (lf 1071952929991475342))) (node (node (lf 113259295359110) (lf 66524816023593) (lf 1013431976714764496) (lf 3506497)) (node (lf 2214830105) (lf 1646665) (lf 1071986469458493610) (lf 3187075)) (node (lf 58827026554891) (lf 1712209) (lf 1666395090623021106) (lf 133053390143546)) (node (lf 132504104607913) (lf 136904298930377) (lf 8658034753) (lf 132504104607913)))) (node (node (node (lf 13355786375) (lf 133603213615283) (lf 122060556288154) (lf 3326235)) (node (lf 100615582834823) (lf 35738222026805) (lf 1612345298024710182) (lf 3424599)) (node (lf 1482925) (lf 1486230763086635018) (lf 130307900154029) (lf 1884262)) (node (lf 4094009387) (lf 1728595) (lf 139104664576213) (lf 133055940280416))) (node (node (lf 5033385995) (lf 7852236853) (lf 14832803997) (lf 3162411)) (node (lf 3959644179) (lf 35737953509409) (lf 66528037642281) (lf 3424615)) (node (lf 127005875314855) (lf 7315497035) (lf 16040911023) (lf 138548666662936)) (node (lf 1360113478899384334) (lf 14564368595) (lf 13872528070709319761976) (lf 1360113478899384334))) (node (node (lf 1171471) (lf 12282282134) (lf 12987084341976316444752) (lf 3506487)) (node (lf 121506840682637) (lf 5302198343) (lf 1630362445917470762) (lf 3482023)) (node (lf 11879653543) (lf 43435743043599) (lf 132507057856689) (lf 123157516910646)) (node (lf 35737416622121) (lf 6510288981) (lf 16980476124) (lf 35737416622121))) (node (node (lf 3422773267) (lf 1531963) (lf 1013430876934635680) (lf 3227973)) (node (lf 6509830169) (lf 5973352521) (lf 68727060930667) (lf 3416479)) (node (lf 102816082665643) (lf 62127843434569) (lf 133605898215603) (lf 123158187999296)) (node (lf 1080969475564880040) (lf 1117015867454554312) (lf 3162371) (lf 1080969475564880040))))) (node (node (node (node (lf 1138823) (lf 63225878454323) (lf 14967087259) (lf 3293443)) (node (lf 12013707411) (lf 1414163272303001642) (lf 194621209395299) (lf 3342663)) (node (lf 106113677893785) (lf 15638012103) (lf 68727060930637) (lf 3473791)) (node (lf 129204227498123) (lf 123709085573325) (lf 2007157) (lf 138551351017536))) (node (node (lf 13355901063) (lf 133603213598867) (lf 53332555767837) (lf 3490079)) (node (lf 1253401) (lf 68723570860085) (lf 1071984270166999206) (lf 3342685)) (node (lf 56628540153895) (lf 15772262603) (lf 1080994218401956012) (lf 2064508)) (node (lf 11879686315) (lf 16309199059) (lf 139104664330421) (lf 133056342933606))) (node (node (lf 10403045515) (lf 1499191) (lf 123709890928797) (lf 3440943)) (node (lf 102814874558603) (lf 1581232) (lf 136904835915977) (lf 3391851)) (node (lf 819750800968704134) (lf 14832738507) (lf 62129722499121) (lf 126454307012636)) (node (lf 97318524477583) (lf 16443449557) (lf 16712007896) (lf 97318524477583))) (node (node (lf 5301723143) (lf 35737953558553) (lf 123710025212113) (lf 3359035)) (node (lf 990878240020267148) (lf 12027736546106405347334) (lf 130307900334283) (lf 3277173)) (node (lf 1044931881915957384) (lf 131405666967755) (lf 1085497268139327664) (lf 138550679928886)) (node (lf 11216124826914795126824) (lf 8120901705) (lf 1949918) (lf 11216124826914795126824)))) (node (node (node (lf 1105927) (lf 63225610002451) (lf 14967005387) (lf 3482023)) (node (lf 12013756563) (lf 102816351084699) (lf 16242262243) (lf 3342667)) (node (lf 105563922071704) (lf 14027399305) (lf 13429788191944845393964) (lf 1277980)) (node (lf 129205167022219) (lf 132506252353743) (lf 66528305913909) (lf 131955220676686))) (node (node (lf 109962438189190) (lf 1089973376486105234) (lf 12839366271999003951132) (lf 3227941)) (node (lf 119307817394325) (lf 68723839311925) (lf 1908841) (lf 3440993)) (node (lf 56628540137479) (lf 13893197963) (lf 16175194343) (lf 105563317338136)) (node (lf 1062946280693907596) (lf 1744981) (lf 1135043461982617780) (lf 133056611369066))) (node (node (lf 13624369291) (lf 170428060852262) (lf 139103053717661) (lf 3211569)) (node (lf 12550627467) (lf 630857) (lf 136904835670185) (lf 3309933)) (node (lf 1384489) (lf 14027432077) (lf 13577380161132188794928) (lf 136349911810076)) (node (lf 1071953480082866342) (lf 16443416725) (lf 14020102025498824900668) (lf 1071953480082866342))) (node (node (lf 113811198697611) (lf 35737953542169) (lf 123709890961617) (lf 3350935)) (node (lf 19193397262) (lf 126457663258823) (lf 129207851638955) (lf 3375481)) (node (lf 58827831877675) (lf 8781650092566125297806) (lf 1666395641519816786) (lf 126456320278586)) (node (lf 132503030849705) (lf 136904298930389) (lf 8658067521) (lf 132503030849705)))) (node (node (node (lf 9597689991) (lf 102816619602099) (lf 122060556353738) (lf 3244303)) (node (lf 954862087250813074) (lf 12550750362) (lf 1612345848116297798) (lf 3277139)) (node (lf 160532187676712) (lf 1663051) (lf 132507057873069) (lf 1572928)) (node (lf 1053944579064422538) (lf 1008921229322191048) (lf 139104933028083) (lf 126458870415456))) (node (node (lf 2885804043) (lf 7852171315) (lf 16980386013) (lf 3162407)) (node (lf 972865490711117960) (lf 1581121) (lf 66527500755017) (lf 3162467)) (node (lf 100617059377319) (lf 1679437) (lf 16040943823) (lf 131951596797976)) (node (lf 26941189316623) (lf 6241853525) (lf 13872528070710125199448) (lf 136355548954736))) (node (node (lf 112711552835723) (lf 12282380454) (lf 15101321423) (lf 3326259)) (node (lf 121506840682651) (lf 1745101) (lf 1925227) (lf 3408241)) (node (lf 3825606697) (lf 1695823) (lf 132507192107185) (lf 102266795671606)) (node (lf 1450033) (lf 22951952454) (lf 139104597410012) (lf 1450033))) (node (node (lf 113261375774858) (lf 66524816023577) (lf 1013431976714764448) (lf 3522881)) (node (lf 4362346525) (lf 5436416071) (lf 1062978719843958954) (lf 3219847)) (node (lf 10994520702001000833034) (lf 53331750412365) (lf 134706483716307) (lf 136351925076026)) (node (lf 864788446912544936) (lf 123709622395033) (lf 8657969249) (lf 864788446912544936)))) (node (node (node (lf 10134610055) (lf 133602810945683) (lf 120960373571738) (lf 3359007)) (node (lf 83573018345606) (lf 35738222026797) (lf 131407277777123) (lf 3473751)) (node (lf 12081004712) (lf 1486246156249423882) (lf 139104396091597) (lf 1917034)) (node (lf 7315234859) (lf 7718215763) (lf 139104664576181) (lf 136354475212896))) (node (node (lf 5033517067) (lf 12148170901) (lf 16980353229) (lf 3244331)) (node (lf 3959644171) (lf 11806492703664571351088) (lf 13282196222757367775272) (lf 3457383)) (node (lf 100617059360903) (lf 6241787981) (lf 16040714415) (lf 100066027552796)) (node (lf 1360112928808026126) (lf 14832804051) (lf 136905641238745) (lf 1360112928808026126))) (node (node (lf 3154239499) (lf 100617260679318) (lf 12987084341976316444704) (lf 3522871)) (node (lf 720662262378037388) (lf 56630151028807) (lf 1630362445917274154) (lf 3506545)) (node (lf 15637749927) (lf 1504246261309063238) (lf 1085498367919587536) (lf 126456051843126)) (node (lf 62125695688745) (lf 8120901717) (lf 139104597410012) (lf 62125695688745))) (node (node (lf 5570256915) (lf 33539064487979) (lf 1859683) (lf 3293509)) (node (lf 6510092321) (lf 7047094345) (lf 62129722712141) (lf 3359103)) (node (lf 96218878664843) (lf 62128917192783) (lf 134156727894226) (lf 126456722931776)) (node (lf 1080969475564863656) (lf 1008925627771322520) (lf 3187075) (lf 1080969475564863656))))) (node (node (node (node (lf 1204359) (lf 63225475784723) (lf 14832787659) (lf 3326211)) (node (lf 10403111059) (lf 1414163272303001626) (lf 133606435250403) (lf 3162443)) (node (lf 123705863938201) (lf 13490512009) (lf 68727060930605) (lf 3506559)) (node (lf 102816082649227) (lf 132505178595533) (lf 68727597867123) (lf 123159127523406))) (node (node (lf 13356032135) (lf 837769598330101906) (lf 68725987057741) (lf 3522847)) (node (lf 88520954929301) (lf 68723570860077) (lf 1044962122311188646) (lf 3318163)) (node (lf 30239724199943) (lf 13758980235) (lf 1135037413930401964) (lf 85772107743256)) (node (lf 15906218155) (lf 14295916691) (lf 1135043461982863540) (lf 136354877866086))) (node (node (lf 11476787339) (lf 31339772796967) (lf 139103322218701) (lf 3457327)) (node (lf 10537361547) (lf 1581216) (lf 136904835915945) (lf 3457387)) (node (lf 1035927981531660455) (lf 15906480331) (lf 62129454063665) (lf 128653330300956)) (node (lf 131403519221927) (lf 14564368533) (lf 2072701) (lf 131403519221927))) (node (node (lf 43433863536647) (lf 66524816023607) (lf 123710025212065) (lf 3391803)) (node (lf 2214813711) (lf 127007486189767) (lf 130307900334251) (lf 3309941)) (node (lf 1400875) (lf 8781650092566125297862) (lf 1990771) (lf 105565599039546)) (node (lf 106114751783085) (lf 8120901657) (lf 8658067577) (lf 106114751783085)))) (node (node (node (lf 2617368583) (lf 11289668611578937106450) (lf 14967005339) (lf 3514795)) (node (lf 14161240211) (lf 102816283967642) (lf 1892455) (lf 3457359)) (node (lf 123156108116120) (lf 15638143177) (lf 13429788193594314162220) (lf 1425454)) (node (lf 837765199746654346) (lf 132506252353741) (lf 13724918087124272185396) (lf 133054732320846))) (node (node (lf 109962438312073) (lf 1482805) (lf 12839492372788570325020) (lf 3260709)) (node (lf 720660063086346376) (lf 35738221912093) (lf 66528037642343) (lf 3490145)) (node (lf 10846928735012546469894) (lf 129206509461643) (lf 16175194319) (lf 123155503644696)) (node (lf 1433647) (lf 5973385299) (lf 2039929) (lf 136355146301546))) (node (node (lf 13624500363) (lf 170427993702438) (lf 139103053652125) (lf 3162419)) (node (lf 837755303000948874) (lf 178126521466952) (lf 1080992019110232232) (lf 3342701)) (node (lf 3288670247) (lf 15906611405) (lf 13577380161131920359472) (lf 138548935098396)) (node (lf 1071953480082866318) (lf 5973368903) (lf 14020102025498824769596) (lf 1071953480082866318))) (node (node (lf 113811198697607) (lf 66524816023605) (lf 123709890961569) (lf 3375425)) (node (lf 19193348110) (lf 113263121064070) (lf 1071986469458690250) (lf 3424633)) (node (lf 32438747488267) (lf 8781650092566125265038) (lf 1666395641519816754) (lf 128655343566906)) (node (lf 132504104607919) (lf 123709622493337) (lf 8658034801) (lf 132504104607919)))) (node (node (node (lf 10134560903) (lf 100617462112403) (lf 999920077649821850) (lf 3244315)) (node (lf 954862087519248530) (lf 102816283967642) (lf 1612345848116297766) (lf 3342675)) (node (lf 1417385) (lf 58829174317131) (lf 139104127639757) (lf 1687630)) (node (lf 1417261) (lf 1080978823360118984) (lf 136905641320661) (lf 128657893703776))) (node (node (lf 5033287691) (lf 4094107701) (lf 15101304989) (lf 3211559)) (node (lf 1269787) (lf 35738222010417) (lf 66527500754985) (lf 3309923)) (node (lf 127005338443943) (lf 5436448843) (lf 16040943791) (lf 133051108442136)) (node (lf 1360113478899417126) (lf 7852466261) (lf 13872528070710125199416) (lf 138554572243056))) (node (node (lf 112160656171146) (lf 12282380438) (lf 1827023) (lf 3359031)) (node (lf 121506572230805) (lf 14228750536) (lf 58830516477995) (lf 3441009)) (node (lf 7046832169) (lf 44535523139599) (lf 132507192074449) (lf 105565330604086)) (node (lf 35737416622125) (lf 22951903302) (lf 16980541676) (lf 35737416622125))) (node (node (lf 113261375774854) (lf 94300641405253634983526424) (lf 1013431976714698912) (lf 3547567)) (node (lf 6509830173) (lf 5973286983) (lf 1071985919098699946) (lf 3375485)) (node (lf 10994736874783114616842) (lf 62127843434573) (lf 134706483716275) (lf 138550948364346)) (node (lf 1080961229026328744) (lf 136904298930329) (lf 8657969217) (lf 1080961229026328744)))) (node (node (node (lf 11208351879) (lf 102816619585683) (lf 122059885199514) (lf 3408159)) (node (lf 100065759912082) (lf 35738222026781) (lf 128108608643271) (lf 3490135)) (node (lf 1368103) (lf 13893214411) (lf 139104396091565) (lf 1966192)) (node (lf 4094042157) (lf 63227623530515) (lf 139104933028053) (lf 138553498501216))) (node (node (lf 9597722763) (lf 16443154611) (lf 14832738461) (lf 3309867)) (node (lf 10404224881745549475850) (lf 11806492703664571351072) (lf 13282196226605859799080) (lf 3506535)) (node (lf 127005875364007) (lf 7315529805) (lf 8855513644349823500462) (lf 105563585773596)) (node (lf 97318524510375) (lf 16443416787) (lf 136905574121688) (lf 97318524510375))) (node (node (lf 5301723147) (lf 35737953558581) (lf 12987084341976316379168) (lf 3178809)) (node (lf 8117288054694580748428) (lf 6912860231) (lf 1630361895557480490) (lf 3391859)) (node (lf 11879653513) (lf 1504246261309063182) (lf 1085498367919587504) (lf 128655075131446)) (node (lf 62126769446959) (lf 6510288969) (lf 139104597410012) (lf 62126769446959))) (node (node (lf 5570453523) (lf 33539064487963) (lf 63229100089443) (lf 3342661)) (node (lf 35736342732825) (lf 7047159881) (lf 62129722712109) (lf 3383707)) (node (lf 129204361732267) (lf 62128917192781) (lf 134156727894194) (lf 128655746220096)) (node (lf 1466419) (lf 1117012018828214424) (lf 3195139) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eee38781df0e29 0xb5a3dec37d06b9 0xc041b647bf8612 0x1bfc30e47c186e2) (w 0x19123e1c66f0c3b 0x12bc3ce47c58de2 0x1bfc33747c78f2a 0x19d630886748f93)) (q (w 0x1b5a3e5c6f10ddd 0x128a36bc6ef0de2 0x1bfc32147cd890e 0x1bbc37886ac8c87) (w 0x1f3e07e84608ddf 0x1aa23e8c4af0b69 0x1bf42f047d38c3a 0x1f5637686138c26))) (q (q (w 0x1aa23ebc6ff0dd9 0x1bfc37e47d98dfe 0x1f762f087db8d52 0x1bfc33247df88c2) (w 0x1af630686bc8ccb 0x1f543e847e18936 0x195e3eb86568fc7 0x134a3ebc32b0829)) (q (w 0xd0c3df47e58616 0x1bf437f86d28fcf 0x189e30886268fd3 0x18b43f5c6eb0d95) (w 0x1fac33d47ed8a1a 0x74a286c2cf0a1a 0x4a40db47eb8312 0x26c09e825a8fdf)))) (q (q (q (w 0x1fce32186d28fe3 0xb0a3fac0b70529 0x1f542dc47f783be 0x1fe638385e08fab) (w 0x188a3fdc6250c1e 0x1d223fec6470db6 0xb641b747ff853e 0xfc0fd81ac9003)) (q (w 0x200e08e804700da 0x1c62402c1710371 0xf843ef480781fa 0x202e3b587751013) (w 0x193a406c2250015 0x45410886290de6 0x193e13382488423 0x13ca407c2a10579))) (q (q (w 0x3aa408c1cf0092 0x14442ae48138ffa 0x11dc1dd87e6902b 0x114c20d841908ea) (w 0x1a8c375867a902f 0x3b240cc42d059e 0x1aaa3e1c2c10f86 0x16fa355c6f90df6)) (q (w 0x1ac4357481b8992 0x1a3a339c673103b 0x207e382868f8db6 0x11e2410c1f30595) (w 0x1ac434848238722 0x1962412c6490d23 0x1f4c22f460b8c16 0x1be437d8670904f))))) (q (q (q (q (w 0x30c063800a8ce3 0x304062800a9053 0x199e37d86668183 0x182433f461f8c3e) (w 0xb5a415c633059e 0x111c221882d8712 0x20b2417c47508f2 0x1c0c2f0482d8866)) (q (w 0x111c1c284768e07 0x20bc1fa83ef05ae 0x110c16b483188aa 0xc7c20d4833888e) (w 0x18343234835887a 0x20e61c282d6906f 0x10d423b87e70829 0x1bc434d483b88a6))) (q (q (w 0xf5441ec6210d37 0x1a6637f8698907f 0x178432386db0e09 0x192a420c1bb0dff) (w 0x79c164464b8c22 0x211621e82d69087 0x211e3ad83e10ec5 0x1892424c6fb0df1)) (q (w 0x57408e460f8c1e 0x1dec133879c9097 0x1bd4315484d8eb6 0x472330c1150cc2) (w 0x19e4167484f83ce 0x454304863290a3 0x18ce02281d28c13 0x170a429c32d0835)))) (q (q (q (w 0x7ac42748558b2a 0xb140d28290909f 0x17142cc884a90af 0x12c148484b8b86) (w 0x19cc16048598526 0x21760c3800a90b7 0x13ca42fc1890399 0x7bc16248618312)) (q (w 0x1fb63f6811490c7 0x1792432c5950afd 0xe3c239486788aa 0x167c264883305ae) (w 0x16fa434c5c30b8a 0x17dc3c1486b8b2a 0x179c3ce486d8bde 0x17d43ce486f8bd6))) (q (q (w 0x17c43c148718bde 0x17cc3ce48738ef6 0x1a72439c8730bf2 0x1f1432c48758d7a) (w 0x1f160b0811c8cb3 0x3b243bc10b058d 0x191e323860d0c46 0xdbc1b3804900e1)) (q (w 0x21ee41f80ec90f3 0x21f609f853b0951 0x1d3a43fc13f03a5 0x1bf2440c2a1053e) (w 0x1f262f082c10f92 0x220e3b6829f0e89 0x9da442c18703a5 0x18cc14a42778cc2)))))) (q (q (q (q (q (w 0x25a319c5e3030e 0x35e04183cb01ae 0x25a443c47f0f2d 0x17c43d34889847a) (w 0x191c0dd488b8f2a 0x157c18584d0911b 0x2e43a2488f8ac2 0x1ac438348918eda)) (q (w 0x3b2312c6250e0f 0x17c43da48938ff6 0xa42438c8710f32 0x87c12b4895842a) (w 0xc3c2b148978132 0x183436c48998612 0xb4c16a83988c1b 0x226e175836e8db3))) (q (q (w 0x227615481710511 0xa4414a808d0455 0x22863f9854a913f 0x149a370c6f10dc1) (w 0x228e2b1855f0696 0xcca452c4d10ac5 0x229e20c841f068a 0x16ea454c21f0525)) (q (w 0xdcc1b748ab8dda 0x22be0d2811c915b 0x17ea458c66f057d 0xc31488b38de6) (w 0x5ac0b988b5822a 0x1b7e37d86de916f 0x2a45cc1710379 0x17ec00148bb80da)))) (q (q (q (w 0xc0417845fb8bfa 0x22f60d282c48bfb 0x212436a48bf8322 0x2306012836e8dab) (w 0x195e12686570b75 0x17f61b885fd06d9 0x74c0e881a50325 0x99413387389187)) (q (w 0x231e0f982c4918b 0x1d4e3ba81710ea5 0x19aa464c38b05ad 0x161c2e746118c22) (w 0x232e094849a8cd7 0xdc2466c42b0b95 0x12427b48cf8656 0x144427848d1808e))) (q (q (w 0x23562c285d491a7 0x52246bc5850bb1 0x10e442248d982b6 0x6e246dc415108b) (w 0xf142d448a19142 0x15b427c88d491bb 0x1b1e36d86c691ab 0x137236dc15b039d)) (q (w 0x1bec36248df82e2 0x23861df83aa8d8b 0x8aa471c38b06dd 0x13e42ed48e5847e) (w 0x23a6308828491cf 0x176a3f9c7f30371 0x1bcc34348eb8792 0x23b62c387928d0f))))) (q (q (q (q (w 0x11e4416c4311059 0xe3423948ef88ea 0x23ce0ef871e91e3 0x174247ac7bb0e3d) (w 0x1a6436948f789f6 0x23e62d6857e8d33 0x153247dc26b0f05 0x1bc435d48fd89f6)) (q (w 0x1bc621982d68d77 0xb5a47fc2a90e7d 0x9c1b449018786 0x5842684903803e) (w 0x6da268c55d0ac2 0xfcc16b46598cb2 0x13d4299848a920b 0x242617188b6920f))) (q (q (w 0x7e2378c4310de1 0x1dfa0fcc1fb022e 0x17120fdc77d08fe 0x62c0e9490b895a) (w 0x20e61c48838921b 0x19e2487c8370371 0x19e616780031166 0x22ce29d85370911)) (q (w 0x244610082091169 0x11d21c8c39105ad 0xa62489c4790692 0x20ac08a49158442) (w 0x11dc18484749057 0x24661e285d4922f 0x1c5a48dc16103ed 0x93a48ec8f50a5e)))) (q (q (q (w 0x17e43c246598cb2 0xc0c177491f8bd6 0x216e42d845c9243 0x15f236ec6b10db9) (w 0xe9420c89238792 0x11400f800a924b 0x24a621a85d8924f 0x24ae20f83450831)) (q (w 0x95a496c2210b05 0x161c3ea492f842e 0x24ce3ee845c9263 0x106420a804d0665) (w 0x17b415982be926b 0x8fc2bc85a8926f 0xb4c1cb84729273 0xd3c293493b85aa))) (q (q (w 0x137c1418572927b 0x250627d84d8927f 0xb1a4a1c4c10ac5 0xfbc16b4945820a) (w 0x12b42b1494787ea 0xb0c2dd81d51293 0xfb4482494b84ea 0xe461c78390920b)) (q (w 0x158c2ae81a91279 0x253611f8290927b 0x253e07587d308c1 0x74a4a8c0b901d1) (w 0x21e236dc53d0db6 0xdb243cc36f003e 0x3aa4a9c04d008a 0x189603485e10c4a))))))) (q (q (q (q (q (q (w 0x1522357c6dd0d5d 0x1522258c4b10702 0x20fc07446dd86fa 0x25560c68914907f) (w 0x1a7a4abc37908c1 0x1c1e1ea85e10e0e 0x63a4acc7010bc1 0x10ac499495b834e)) (q (w 0x257e09c825a92bb 0x1be637c86fb0e01 0x1c062e586fb8bc2 0x13da33fc67f059d) (w 0x116a4b0c529034e 0x1a7a37ec6fd0fb2 0x1be42e8469f8d62 0x63440646b18bc2))) (q (q (w 0x258e30887088fb3 0x19724b2c5e10516 0x92c384865d8cee 0x40c49946778bc2) (w 0xdb4010836692cf 0x178437c85cc92d3 0x25ae1c689688df3 0x25b61b3896905e1)) (q (w 0xdaa3e9c7d301d5 0x5224b7c5e305e2 0x25c612a82570046 0xb7c2a4869907a1) (w 0x11ca34cc5f506fa 0x17824b9c34f0696 0x12bc24a47e98fd2 0x25de34d83d292eb)))) (q (q (q (w 0x22c12b46ad8d5a 0x25ee012825c92f3 0x15fa4bec4c70b89 0xb3a4bfc5990432) (w 0x9c177467b8cf6 0x12aa4c0c4a3094a 0x13042df498385d6 0x261e00f836e930b)) (q (w 0x17524c4c3bf0b7d 0x584267498b8b2a 0x20e4190896c931b 0x1052190c2d70a6a) (w 0x133a4c7c3250866 0x16142e7499182ba 0x166410c85809327 0x265e01b831c932b))) (q (q (w 0x16b2167c67d059d 0x16b62be8583047e 0x16d2286c1a10a19 0x1b9c2c7467d8dde) (w 0x126c0a984be9333 0x1bf42f04153892a 0x266e1f885c28dfb 0x17824cec0cd083d)) (q (w 0x12b424a496392c6 0x268616a8396933f 0x4724b1c963050d 0x1f6c22f49a383e2) (w 0x12b42af47db8bc2 0x269e41985d4934b 0x23c24d4c2df0f79 0x22400548f188aa))))) (q (q (q (q (w 0x26b6260855c9357 0x95240fc81f0bc1 0x22224d7c2570046 0x115c41a4889810a) (w 0x23d615a88f4906b 0x1f3a3e8c5ef0fa1 0xad448e47cf8bf2 0x25ae22a896a923b)) (q (w 0x1f5a4afc09b12bd 0x115441747d788ae 0x24ee222893a905f 0xa42dc5f910b5) (w 0x181c00146058c0a 0x17fe2ff80028c0f 0xa300c6010005 0x18a408a40038c06))) (q (q (w 0x18a631581148c07 0x452315c62d0229 0x18c408a462d8c5e 0x18be38485e0822b) (w 0x1ad22f0c7050bc1 0x1bcc31a46318de6 0x18ee379863a8c6b 0x18a22ffc6f50bfd)) (q (w 0x1bac30046298dea 0x18ae375862a8c03 0x1a2a33dc6eb0cf5 0x1b44349468b8da2) (w 0xe36880028d27 0x1a0a316c6d10c59 0x1a9c30246838d4e 0xb3e35382ce8c0b)))) (q (q (q (w 0x190230dc66d0c35 0x19b432a46418cda 0x181e33686068cab 0x25aa336c3bf1271) (w 0x17b440746a78a5e 0x1b4643a84948d6b 0x1bae1f283dd059d 0x1bce381869b07ad)) (q (w 0x149c0d481171149 0x173415b85b68deb 0x183442486ed0a96 0x1c162f089590c26) (w 0x20aa384c2fb1055 0x642407c4b5096e 0x184c33748498096 0x22963f4854c90eb))) (q (q (w 0x194a49cc1f30239 0x7c449c496b8c0a 0x26c618f896c9273 0x160a491c3bd1245) (w 0x4724d9c57f077e 0x14b42f249b58a3e 0x158c0d48526936f 0xac430445278aba)) (q (w 0x26ee30386b89373 0x1b542e649bd8906 0x26fe43a82c28dab 0x20aa4e0c6070d2d) (w 0x130449e49c382da 0x271e27d88a4938b 0x9524e4c39b07a5 0xe6c20c49cb82b6)))))) (q (q (q (q (q (w 0x273e1e989cd816e 0x3a24e8c2210525 0x183c07447fb8ff6 0x21d643a82be93a7) (w 0x14a24eac3bf0bb1 0x258427749d7834e 0x276e16786c093b3 0x1b324eec6070d85)) (q (w 0x2002366c50b059e 0x2a400c3d500b6 0x25a400549df8136 0x7924f0c41312a6) (w 0x20aa0f2c6290c9a 0x20aa326c5070a0a 0x1fa42a449e38a06 0x279e27d854893cb))) (q (q (w 0x11544f4c5350bc9 0x24d42ab898893d7 0x27b62cf85d89313 0x170a4ecc32b13b1) (w 0x19433c49ef8b0a 0x113422782d693e3 0x27ce30486ce889b 0x142a48cc3c31231)) (q (w 0xc2c2af450b8d96 0x14cc3e649f58ac2 0x27de24384ee8f9b 0x16742bf49f98a66) (w 0xcf419c835c93f7 0x27fe1a3833293fb 0x10be33d86a3085d 0x1a8e289832509dd)))) (q (q (q (w 0x265e1b0899706b9 0x143240ac52b1029 0x12bc2a4854f0682 0xd0419c84d88a1b) (w 0x280e30486c29403 0x281606683310835 0x1072503c23f0239 0x4c2504c0cd0662)) (q (w 0xc142524a0b8c72 0x18145054a0d8956 0x1ab6356845c9417 0x3a2507c0c90525) (w 0xc3c40a4a11904e 0x31414a48158612 0x23c1d54a13831a 0xc944c78a158836))) (q (q (w 0x263e22982d50866 0x1f2250bc39108ed 0x16c42e74a198542 0x28760c182949437) (w 0xdde1bb85050a91 0xb4429684c30a4d 0x287e199841a8987 0x24d41d58009011e)) (q (w 0x288e11082549443 0x2cc05a8081012d 0x289e46b87d4944b 0x10ee21f843b05ad) (w 0x13bc27b834f13ad 0x28a62c285c093af 0x664315863d02ed 0x265c343885082ef))))) (q (q (q (q (w 0x276e4ed84bc8c7b 0x129425180270289 0x271629689c49457 0x1792516c3d90b85) (w 0xe841eb4a2f8a66 0x108c1ed845a9463 0x128c181898088b7 0xfe41f882d69467)) (q (w 0x28de29585e4946b 0x1efe1e183490f7d 0x157251cc4c90b89 0x16ac2e14a3b8a26) (w 0x285650a8414947b 0xafa51fc5190bb5 0x30c20c4a418542 0x290e2d085c08187))) (q (q (w 0x176a522c5a10bb1 0x181c3464a478a2e 0xd844cb805f00ca 0x15b24cbc2df1462) (w 0x2a524c7030dc2 0x87c12e48a99152 0x293626585c49497 0x16aa527c5a10239)) (q (w 0x2a528c4cf0232 0x85408e4a53843e 0x158a52bc13b14ab 0x944904a5986e6) (w 0x28ee1c88a3a94b7 0x175a52ec5990b85 0xd1c20a4a5f89f2 0xd2416b4a61869e)))) (q (q (q (w 0x279e1be89e694c7 0x262a532c51f0bad 0x21144c5c2d70a3a 0x8844b84a67874a) (w 0x275c16a8a1494d3 0x144c16b4a6b93b2 0xd9c181896c94db 0x29c618f8a1494df)) (q (w 0x170a166c2cd05c9 0xefc16b4a738b3e 0x15cc11a859294eb 0x14642eb42358ada) (w 0x29e64f682d694ef 0x16fa53dc2d514e1 0xcac5354a7d8616 0x29fe11f829294d7))) (q (q (w 0x106a540c6af0a99 0x291c16b4a838876 0x2a1e023836c950b 0x27822eec66d0bb9) (w 0x14d43eb841b011e 0x1bbc22e47d78656 0x7840f186088ddf 0x12dc092849693c3)) (q (w 0x2a2e11882109513 0x2a3606580cd0015 0x2662547c31506d9 0xd144804999859e) (w 0x8ec1db89989203 0x2a4e2cb857c9523 0x17462e88a910b95 0x2a461d480cb083d)))))))) (q (q (q (q (q (q (q (w 0x232254ac3470ab9 0x132429348c9870e 0x2a5e29782d70716 0x144440a891905ad) (w 0x1bd61a386f49233 0x134254aca950a4d 0x194410744d18dea 0x2a6626085c48deb)) (q (w 0x1ae300861500d5 0x118230ac1ff0ae5 0x260a357c5490d5e 0xea406149838286) (w 0x19f633e84608187 0x51254dc51d0bb5 0xb542924a9d82b6 0x16ec2a382c2953f))) (q (q (w 0x20743e5866f08c2 0x151e3fc87030c26 0x170a542c8331509 0xfcc4194aa18b42) (w 0x1762551c47908ee 0x16742eb4aa58b3a 0x2aa63088288954f 0xeaa555c65d0499)) (q (w 0xe144824aad8122 0x2ac621a88f0955f 0x14742ea85bd0ab9 0x2ad60d485d69567) (w 0x16aa55bc1d50589 0x2aee2e08ab9878a 0x2af608c811b03ed 0x2afe30684ad0a9d)))) (q (q (q (w 0x16da560c57709e9 0x18ec0bc4ac3909a 0x61c14a463b8c06 0x2b1e13a8762958b) (w 0x13da564c1890531 0x12ec3264acb890e 0x2f43034acd8972 0xab415f4acf8176)) (q (w 0x8e42e74ad184de 0x180a569c2ad057e 0xb5a56ac1d703b6 0xafa56bc449088a) (w 0x45256cc29b04da 0xa5256dc1d703b6 0x71454e4add8192 0x251c0864a9d803e))) (q (q (w 0xf141dd857c95bf 0x2b8e0c4829495c3 0x73a572c48715c1 0x1b41b84ae783d2) (w 0x1b6c0a581d295d3 0x2bae01381d28db7 0x23e20d808f0829 0x28ee1f68a3b1209)) (q (w 0xa42576c91707fd 0x8941494aef8436 0x27dc2438960844b 0x27de18782d692c3) (w 0x2bc610d85990afd 0xa42579c1370399 0xb5a046c295011a 0x106257ac83505ce))))) (q (q (q (q (w 0x47c0dd4af7908a 0x2bee35d849695f3 0x29462e28a510b85 0x223a57ec62b0d11) (w 0x1fca57fc11703d2 0x298a3f9c8fd02e2 0x298e20f841b077a 0x1732580c1a70239)) (q (w 0x4fc12d4b038a06 0x2c1e0d3855e960b 0x128c255815d0289 0x12164dd84849613) (w 0x13ba44dc5391135 0x12a24adc4f712b6 0xc0453149bb861e 0x93a585c37106da))) (q (q (w 0x48c45a4b0d8c16 0x8fc2e04b0f8256 0x1b542a54b11845a 0x17142e184ad0b0a) (w 0x2c4e36f85708dab 0x92258ac64b036d 0x7c41624b178416 0x106c1a784f49633)) (q (w 0x842554b1b864a 0x22043894b1d803e 0xeac1de841a9103 0x6a4292499d933a) (w 0x2c861de83aa963f 0x1e52591c52f0bc9 0xba44714b258252 0xc141b748e38a5e)))) (q (q (q (w 0x2c9e297838b0a4e 0xb4c21c89d515ed 0x2bde26084a493ab 0x17024a4c3731291) (w 0xa941424b29878a 0x111441c4b2b8402 0x26ea222c47508f2 0x176a4ddc53905ce)) (q (w 0x226453645238a46 0x2cb618282f094db 0x15ba597c30305e1 0x13242ae4b3188fe) (w 0x170259ac52f1667 0x145c2eb49f793ee 0x170c570859513ee 0xd1c27b4b378b2a))) (q (q (w 0x77c4504b3989e2 0x1a643be48a18bee 0x1a66450877b0ef2 0x1a64450c0690e2d) (w 0x1c3c22984570e3e 0xe6c2f284ef09f2 0x1a662be84ad07b2 0x1c5a59dc2df06c1)) (q (w 0x247e48f854f06fa 0xfdc04f82ed0051 0x1b4c48f8719167b 0x1d43dd81b90c86) (w 0x2644256857f0122 0x133c0b1870f1142 0x6f2321c57d061e 0x4a42f686ff8dfe)))))) (q (q (q (q (q (w 0x1d843c087a30f6e 0x14d438788a10c86 0x1f6416283250d32 0x2cdc0b38189031a) (w 0x89c0b08ae105ae 0x24418784cf0232 0x1aba321c57f0afa 0x224a34cc5f506fa)) (q (w 0x2c943ad46af80d2 0x2ce42f18b1a8fb3 0x247e570830f05ae 0x17a415981df0f85) (w 0x1e643cf87430ef6 0x4a40ef888c8f87 0x1a643ac87890ef2 0x3ac4bb86209637))) (q (q (w 0x2c0888b3d00b6 0xe6c2048a050192 0x24408c822707b2 0x14d42f1857f0afa) (w 0x1c7a4bbc0b71672 0x1c3c45087c31636 0x32427a847709f2 0xf6459b83250812)) (q (w 0x2ce429a85370bc6 0x46411382c512ee 0x190c48f857f0122 0x133c4c8816302c2) (w 0xc3c2be8ae105ae 0x201c38a47c3895a 0x3c4204847712ef 0x247c16285e30f86)))) (q (q (q (w 0x190c59c84cf02c2 0x15f4570830f05ae 0x248458446438b82 0x1d023e1c18f000a) (w 0x1d2248fc7690172 0x1d0a490c7710172 0x1a643b58a058172 0x117234cc91f1242)) (q (w 0x20f40744b098856 0x3c4256869907a6 0x12ac012801b015e 0x1f0c0c5800b0282) (w 0x47410d823d01ca 0x146c16884c707fa 0x13dc51984f906a2 0x114c22b89f912c2))) (q (q (w 0x14cc206840f0802 0x2441cd8b37145e 0x2b841ec857f0afa 0x13bc1a583928037) (w 0x178c234840d08ae 0x89a057c3090afa 0x298c27a8119051a 0x1704192834b099e)) (q (w 0x86e18480910726 0xa34113811b031d 0xd2c20d84f50096 0x86c23689050fce) (w 0x2b842bf857d0122 0x2bc2f2853713d2 0x27da00dc01b0c86 0x2b8400d852b0d46))))) (q (q (q (q (w 0x14ac28a84f08037 0x86e1be835e815f 0x170a1c9c5f50db9 0x23a4317401b8036) (w 0x1de2236c2a1081f 0x14dc486451580d2 0x5d4302863e8a37 0x73c49381cc82eb)) (q (w 0x190e42e82948c7f 0xa5434cc08d0c7d 0x16a23e1c17b0dbb 0x176c474c5d70792) (w 0x4f404d825c921b 0x249e29881cc84bb 0xbba2dcc6ef0b71 0x121c25546ef941a))) (q (q (w 0x27de16f877c92c3 0x23a628c88e9147d 0x230a475c8eb0b51 0x2bfa4fcc1d302fe) (w 0x2c6e28f8aff8a62 0x5fc592c51909e1 0x5ec14a4b3d8a6e 0x1625a0c11d167f)) (q (w 0x23ac2d34b4386a2 0x23ae0bd870e8b4f 0x12a25a2c52d1131 0x23b43c74b478a66) (w 0x1c942c387208f1f 0x14ac296848891db 0x2d2e2ca85d69693 0x14925a6c47f0eb9)))) (q (q (q (w 0x175c0c48b4f869e 0x14dc3f54b518bb2 0x2d4e0c484f68fd7 0x2d3e2eb8b4f0bb1) (w 0x2d5600e802303a1 0x96c12a89ab0bc6 0x2d660f4811c96af 0x2d6e0d485370f85)) (q (w 0x26425aec17f015d 0x2d7e2e085c3061e 0xf1416989910b89 0x1c224c8cb5f0b56) (w 0x67c0aa8237067a 0x152c2e685cb0a92 0xb541ca47098bd2 0x2d860df8254872b))) (q (q (w 0x178c0d381a90399 0x2d961be845e96c7 0x2d9e0e880470325 0x77c5b4c4af0a95) (w 0x2db62bb848a96d7 0x2dbe16983910985 0x176a5b8c5110bb5 0x14b42af4b73908a)) (q (w 0x114c49a4b758982 0x2de602680ce96ef 0x259a5bdc5a10bad 0xe4423949678bf2) (w 0x2dfe064841896fb 0x27962f484fb13c9 0x1f325c0c17109b5 0x6ea5c1c30f0606))))))) (q (q (q (q (q (q (w 0xcac1b64825904a 0x2e1e29c85e4970b 0xdaa5c4c08f0015 0x1ee21b4c3690bc6) (w 0xdae437879f0be2 0x21be2978539099d 0x1f8623f87e10bc1 0x2e2e1f083e70e5d)) (q (w 0x2e2c39c83e30f39 0x15e4048822c9717 0x8fc12a4b8d847e 0x21fe29d887e971f) (w 0x1e6a5c8c13d0139 0xb125c9c73707c6 0x11c0e64b9583ce 0x954044822c808f))) (q (q (w 0x4d408e4b9784b6 0x2e6e29b85e49733 0x20425cec30d0059 0x11c0e848118316) (w 0xb444a38822808f 0x2e861c688a0973f 0x228c2e083c514d9 0x5740e84a6d8b8a)) (q (w 0xb445934ba382c2 0x2e9626588a2964f 0x2e9e1ec85c51715 0xa4c14a81871355) (w 0x2eae29d85e49753 0x207a5d6c4210831 0xf40dc481f8bea 0x1a1c2f0831d106e)))) (q (q (q (w 0x14143ee845b10a2 0xb6c3f485f50a9a 0x17d440f835f06c2 0x168c16b403d86fa) (w 0x10dc40b43618992 0x1a1e034875888b7 0x1a8a3eec5a505ad 0x14dc43046a38a56)) (q (w 0x218629689ac903f 0x2cd247ec5e911f9 0x179c335438b8716 0x23de2f488f68cd7) (w 0x2b424d6c53b15e5 0x17d45b24ad18bce 0x23a608d88e895e7 0x204259ac5ef16d5))) (q (q (w 0x115c3eb48118a6e 0x279e2fa89e68faf 0x1b6a51dc52b1475 0x45c5d246db8a7a) (w 0x1f8e2f787e296cb 0xc82498c5e71261 0xb444d8432188aa 0x2b4e2f68ad29363)) (q (w 0x2c2a535c53514d5 0x17c433e4b0b88ae 0x202e438880a8cfb 0x1b52382c5e70e09) (w 0x17cc4a546d58bd2 0x1d400280769297 0x27c00380a080eb 0x27e2fa84b080ef))))) (q (q (q (q (w 0x2762050c5e906ed 0x115c4d843778a6a 0x26c622b8a6a8963 0x11b24ecc5ed1431) (w 0x17a43f9446d8bda 0x14362f7850c8fe7 0x149250cc29f0f91 0x26cc47c4a6b834e)) (q (w 0x26ce23f849691f3 0x1c3a5b5c32b1615 0x1c0a44ba58a62 0xb7c3d44baf845a) (w 0x4d44474bb18f26 0x96a5d9c531027e 0x4fc5af4bb5803a 0x28342694bb784b6))) (q (q (w 0x13c0c74bb9894a 0x4ba0c7c4f109de 0x280c25e412f8c6e 0x14f403788c09407) (w 0x13c459c85289777 0x1bbe37784aa977b 0x2efe002832f0bf9 0xa4a5e0c4530835)) (q (w 0x21241494bc3810e 0x2f1608d88951093 0x14445e3c4350bb5 0x23e409d84889793) (w 0x147c2d38a6491f3 0x29a40ad8a228b4f 0x2f2e29e886694cb 0x16aa5e6c8950239)))) (q (q (q (w 0x161c3d94bcf877e 0x6fc1624bd18f6e 0x161c3b14bd3912a 0x2f5e0f582c497ab) (w 0x16da528c3c914a1 0x14dc36e4bd9895e 0x190433f4bdb8312 0x2f76064841a8c83)) (q (w 0x13ca4c9c9930b85 0x8841484907920e 0x2f861ec85c497bf 0x95a5f1c02504b5) (w 0x2f961108a230046 0x8c09c8a5504ad 0x2245aa800a97cf 0x19b420485d896ab))) (q (q (w 0x243454f85a897d3 0xf0c2e145a9969e 0x43c1634a9f8b3e 0x2ed600f8bb497d7) (w 0x2fb618583090b89 0x2725f7c2e906d1 0x8542d54bf187ee 0x4f40e945ab8442)) (q (w 0x2fd6043825697e7 0x13da5fbc21f051e 0x6a44864bf98a6e 0xc5420f4bfb8b52) (w 0x2ffe09f825497fb 0x295e12b8a5704b5 0x19aa600c13b0ddd 0x1712335c5e70df6)))))) (q (q (q (q (q (w 0x2aee26586fb9576 0x26b60c481eb1359 0x193456683e50b69 0xf9c32b43e58bce) (w 0x14e4433465784d6 0x2b36105824a90cf 0x1d62177c45705dd 0x1c6a601c7890252)) (q (w 0x301e3888c058252 0x43a604c21704a9 0x1702605c25b0136 0x156e16285d70ab6) (w 0x156a515c4c11455 0xb140f888c7149e 0x293e2ca85c08ab7 0x234a606c1710e39))) (q (q (w 0x17c43ef48d38a56 0x304607d8718981f 0x304e27c831509b9 0x18ba60acc0d036d) (w 0x14b42524b15962a 0xec419e8678982f 0x178260cc2f500fa 0x60c5924c1b8bd2)) (q (w 0x30760ef82c0964b 0x307e13280f9057d 0x14a2610c209049d 0x8e408a4c2386a2) (w 0x1a43c34c2582a2 0x30a607882c6984f 0x1eee47987bb0f01 0x20143af81290f41)))) (q (q (q (w 0x17cc3da4c2b8376 0x13ec5c04c2d8bee 0x30c613389be985f 0x47452a8bd304a9) (w 0x30ce1628b9503d6 0x2e1629a84571709 0x26e261ac423059d 0x278437449b9855a)) (q (w 0x109c211867e986f 0x8e461b858e9873 0x30ee19884f6986f 0x30d24abc3eb12ad) (w 0x26c12d4c35884e 0x2e5a61fc143187b 0x1adc2414c418ace 0x280e0ac8a028d6f))) (q (q (w 0x6dc0dc800f0265 0x9a413086088267 0x310e02d8b8484c3 0x4ce30186350265) (w 0x2a3a622c8970015 0x25e42c14a8f80b6 0x1b1c26d49798446 0x3126195808e988f)) (q (w 0x312e1f483eb0c99 0x2a626c37312d1 0x4f40e8485390a6 0x24ca628c06f189f) (w 0x22c430986f71436 0xcac4b448b18c26 0x1b360d086cc9437 0x1a9a629c0bd0bf5))))) (q (q (q (q (w 0x13042e04c558656 0x31661fb85c298af 0x228a285c62b0a15 0x18ba315cb75034e) (w 0x12c454b48a39552 0x316e2188a969553 0x74262ec4570bc9 0x42440b4c5f80b6)) (q (w 0x14c42f24817886e 0x318e1c284b098c3 0x114c16a843314e1 0x319e1c2894698cb) (w 0x19a2016c3110059 0xaa405c828713a6 0x31a64fa884493a7 0x164a635c83908e5))) (q (q (w 0x28d42e245938766 0x1062637c4cb18db 0xfb423a4c7188a6 0x16542ec4c73942e) (w 0x31de2e985be98eb 0x12fa5ecc5ef17b1 0x12fe24b849b05f2 0x31e605d820912c9)) (q (w 0x31ee09381211169 0xa1405e82a7049e 0x19745958c7912ca 0x314a63cc62f0c22) (w 0x13ec2a54c538176 0x31fe629860298fb 0x103a640c4331209 0x2414411440f82e2)))) (q (q (q (w 0x320e48284789047 0x11dc23c84491209 0x15bc2c985728893 0x120637484810b27) (w 0x321630186090c62 0x181259bc487166d 0x6da643c06300ba 0x2441134c8982d2)) (q (w 0x120635c8480844f 0x15342a582fd0979 0x129a25ec19f0346 0x2b3a5a3cb47091a) (w 0x121c3774c8b80ca 0x23440258b0a991b 0x6a42794c8f89ee 0x5c41424c91834a))) (q (q (w 0xa1403d8a8a9927 0xde41ae42898512 0x1a3433f831d05ba 0x9540238b5485bb) (w 0x264218ec13f160a 0x2d5a346cb5f047e 0x2640054a8b808e 0x293c187898c96ab)) (q (w 0xc3c2e1498d90aa 0x2d5e52185a1099e 0x27ea485c3d91215 0x47c24c49fb8432) (w 0x16ec1db8590992b 0x27cc28743b78b6e 0x16ee19d850e8b23 0x143a4f9c31506d1))))))))) (q (q (q (q (q (q (q (q (w 0x171264bc33b0d9e 0x137a64cc4c507f2 0x11fc64dc9590d8a 0x327e36184be993b) (w 0x6842854ca18c12 0x2762652c3411947 0x251c2394ca783be 0x32ae6438ada9953)) (q (w 0x1372656c135172d 0x138450a4a8f951e 0x29b42af4caf8b3e 0x13040f7897094db) (w 0x1d2c2c3874e9963 0x1cf6133873c8e97 0x392109c96b0425 0x4f4545496b9686))) (q (q (w 0x32ce45088929687 0x2fa65ac70f08ae 0x6f230bc6010c2e 0xa523fec0ed0ffa) (w 0x186c34b4cb7834e 0x186e03e83a3017e 0x1c3a65cc1890e1d 0x16c08f81b503a2)) (q (w 0x1ec1094cbb83aa 0x32f622b88a08427 0x93a65fc3ab0839 0xb641b44cc19976) (w 0x33160e6870e9987 0x392663c0b70ff5 0x1d02664c2950086 0xb7c4654ccb8566)))) (q (q (q (w 0x29b62658a6c999b 0x1c3a667c25f0c05 0x19430b4b3f967e 0x13342e24cd180be) (w 0x224a66ac2d719a7 0x74a66bc70f0a2a 0x2f5c08e4cd980de 0x337602d80ec99b7)) (q (w 0x1c8a66fc5eb0e49 0x338e22e8ce187c2 0x1c92672c3e11265 0x338e671870d0856) (w 0x1c7a536c1f314d9 0xa52673c71706fa 0x1c3a674c2c5034a 0x131c2544ceb909e))) (q (q (w 0x33be02d889299db 0x1c3a678c3c90b55 0x17a43cc485d90ba 0x33d618783fc99e7) (w 0xf0e2e185c10786 0x1ca64628ac70e51 0x231646288fb0e59 0x3b247dc3e30e15)) (q (w 0x77c3e44ac780d2 0x33e63f4854e99ef 0x33ee38c85f90e29 0x1c8a67ec1291081) (w 0x144438e4cff84ce 0x21241484d018e3e 0x340e13387109093 0x13a40c84d058e46))))) (q (q (q (q (w 0x19b465b841d009e 0x3242ec82930bb6 0x27fa65bcadd0882 0x25a4ffc04f09d2) (w 0x2222041c083079a 0x1f4c22f4889879a 0x1d2415987b68fa7 0x178c63485da9a0f)) (q (w 0x10a4212867e98d3 0x4a44128b3a884b 0x209630780ec8853 0x1c3c684c0f11965) (w 0x343609d8b969a17 0x1c5a687c1711145 0x2f940054d1188ae 0x345652a89709a27))) (q (q (w 0x224a68bca550525 0x1c3c03480fd0bf2 0x191c0dc4d199a22 0x34764dc8c389a37) (w 0xb5a68fc8890169 0x113c2914d219472 0x1d4e3a987ae9a47 0x266268ccd190e31)) (q (w 0x77c618499985fa 0x17dc67b4d258be6 0x1fe430780ee99ef 0x34a62d585c29a4f) (w 0x6e24b1c20b12c5 0x26c5aa4d2b9142 0x267e4cf85c496ab 0x34b63c584fb0f19)))) (q (q (q (w 0x1e4239ec73d0e99 0x176a697c75904ce 0x4043a04d318882 0x34d652787209a67) (w 0x1c5269bc59918ad 0x198413c4d199a32 0x34e60ff824e8cc3 0xa4269dc5990b81)) (q (w 0xe6c20e4d399a72 0xe761ce86789a7b 0x1cfa33cc4030bb5 0x34241634d3f81ee) (w 0x26ca684c70f1a32 0x4a41264d418252 0x3516105824e9a87 0x3aa6a3c2df0e0d))) (q (q (w 0xb1c68c4d498172 0xb2649c82c89a97 0x1c4a6a6c1d50595 0x3dc3864d4f981a) (w 0x354e2f887229aa3 0x22726aac11b169d 0x1dd43dc874d0172 0x1c944ae870c913b)) (q (w 0x342666f8d089aaf 0x35662fa85eb0f6d 0x356e3b881710f55 0x1c7439287f30e3d) (w 0x1da23f9c8a10e26 0x2f1408e4d5d80d2 0x3dc4a84d5f94aa 0x156c6a98cb29ac3)))))) (q (q (q (q (q (w 0x352c684870f01e2 0x17d438f4d099a32 0x352c6848d0b1a33 0x2e43864d098e32) (w 0x352e40981b89a17 0x1c4a6b1c91f0ff5 0x47c4464d659a16 0x359e2a6871e911b)) (q (w 0x2d3a684c4571a11 0x96a6b4c11b0b3a 0x25146a84d6b8156 0x35be1e185d89adb) (w 0x2e5a6b8c0fb0e15 0x35ce09d84c7149e 0x1c9a6bac0b90ff5 0x1fea6bbc0fb01ee))) (q (q (w 0xb7c3d14d799242 0x31a628f8c689af7 0x35f622c81af1a11 0x1e4a6bfc42b0e99) (w 0x1d226c0c7410856 0x1cea6c1c7b70856 0x35fc3dc4d8587c6 0x361e45080ec9aff)) (q (w 0x56c0b08a230df5 0x34b43c94d898232 0x38c1e580949b17 0x1a6c4e743cb81ba) (w 0x20024e7c7030ff6 0x200638188930d36 0x3ec4e7c421139d 0x2c2a6c6c0fb1266)))) (q (q (q (w 0x21ba6c7c0b700b6 0x36465278855061e 0x215457084cd07f9 0x1abc6b14ae1949e) (w 0xf8c6be8d8c9ac7 0x169e08d85a69b1b 0x63e2958511031d 0x2a468c8d1177d)) (q (w 0x3245f54c4d989a 0xa4c4ea8aac97d7 0x43c064844116fe 0x3a4034891e93ab) (w 0xdf43ef4aad81da 0x2dc21087d296ff 0x364e20f84150fa7 0x61427a81a90589))) (q (q (w 0x46447c8254830b 0x3656110825691f3 0x1d3244ec89d0f5d 0x365e3ba87b913a6) (w 0x1174230837d1b01 0x1d2c3e887449b33 0x1ddc0b887b08e97 0x26ee43c89ba9b37)) (q (w 0x3452686c1191a19 0x8545e24d159632 0xb4c1878a3c978b 0x25c410a86fb099e) (w 0x1c7c47687d0947b 0x184c37687230e36 0x367e08c8aba9b3b 0x1c8a455c6131155))))) (q (q (q (q (w 0x2ad45a74da18ab6 0x368e2ca8b5e956b 0xb126d2c4af1155 0x9544b88da782b6) (w 0x36ae11f822c9b53 0x5244b880070459 0x170c2d08b9702ba 0x56c52a422d8b8a)) (q (w 0x36b6162825704b6 0x34526d7c1d90229 0x36343854db19b3e 0x36d60d481f69b67) (w 0x1c4c4e9c9d30e19 0x24ba6dbc1ff0e4a 0x2af4162492f8132 0x1dd46ba874c9b73))) (q (q (w 0x36f65c38d629b77 0x30a438589451afa 0xf438b4dbf9b1a 0xb2c0ea871f0e4a) (w 0x3aa01ec8a1020a 0x118435986271aca 0x339c450803d1aa2 0x1aa45d6845e807b)) (q (w 0x2ab40c2861d009a 0xc44058809b1356 0x133c5c68b6d1112 0x170c6738971023a) (w 0x17144a28d5114ba 0x28dc4f4803d07b2 0x36cc26a81af1afa 0x58416241859b7e)))) (q (q (q (w 0xf642e281851113 0x28dc26a89e9007a 0x2e5a01ecd7d1b66 0xf46dc81859322) (w 0x36fc6be81af146e 0x2ab64a28db2807b 0x2db65568d511aad 0x36ea5d6c0270291)) (q (w 0x2ab46a88b6d07c2 0x2ebc5cb403d807a 0x13ec5b44b6d92e2 0x2ebe392871d0e3e) (w 0x25c26e0c6130da6 0x2ab46a881af1b6e 0x37046cb4db79b7e 0x95405581ff0b8a))) (q (q (w 0x5840ad871b04b6 0xb1c16281d503e6 0x36fc01e8d511b6e 0x2cc201ecaad1b66) (w 0x2cc63d987ab17a2 0x1fea6dbcbaf0e35 0x2ab439380b91aee 0xb2a393cd8d0e56)) (q (w 0x21544c68da31ad6 0x13144228c749ad7 0x36843918a4f1ad6 0x36f26b5c03d0e4e) (w 0x24ca6bbcd7d155a 0x36361f089cf939e 0x35446b58da39afa 0x2ab46b14d6b955a))))))) (q (q (q (q (q (q (w 0x20d451a822c9ac7 0x1fec6b080b70e9a 0x36f60d787f90c1e 0xfe451a884514e1) (w 0x36f43ba822d07e2 0x35dc5568d7d1ac6 0x6bc01e87271ad6 0xf65568d511b46)) (q (w 0x1aa46cc8d831265 0x13ec380422d8c26 0x35f45c38cb287e3 0x2c06689548e4f) (w 0xb2c05585c511f2 0x299444b825702ba 0x8845118be514d2 0xf46d98727035e))) (q (q (w 0x28f46c482c491f3 0x1c8c01e81af1b62 0x1c9e614872711f2 0x26dc5c383e10459) (w 0x35f43938db3128a 0x255658c811c845b 0x188c605883715f1 0x228402680eb0016)) (q (w 0x7540d48907016e 0xb1c1628183143a 0x251422c89e9023a 0x6bc4b88215112e) (w 0xf46d988f9045a 0x7546db41839afa 0x60c30986d3058a 0x6bc4b8821512aa)))) (q (q (q (w 0x231c393822d007a 0x16bc1f08d9c8307 0x8b447c8727112f 0x60e6d98d6d0306) (w 0x6942ed87d30529 0x7dc6da8ce71142 0x35f40d789b7170e 0x60c16380f1058a)) (q (w 0x2fb45b9422d807a 0x69466382948e4f 0x6bc1168d1503ee 0xf416380f1058a) (w 0x22845f48d92845b 0x13844f4829519ce 0x17144868bfb09c6 0x17946d682550156))) (q (q (w 0x45c08c82c701e2 0x36cc0ad8a2302c2 0xb1411681f31afa 0x36b201ec183007a) (w 0x60e16385c50156 0x1cd2116c8c906d9 0xf8c39544e387c6 0x23e616f871a8fa7)) (q (w 0x20a0d5c1ab1845 0x6bc3dd40838482 0x25562998aca8f77 0x3362467c457119d) (w 0x178c5a14a1d8a7a 0x29c62ad85a694d3 0x2efa044c0891785 0x17dc3fb4aad8a6a))))) (q (q (q (q (w 0x23362f588cc8fef 0x32c218ec53b0639 0x17bc5b44acb8996 0x2a2e2f18a8a95f3) (w 0x17625a1c55b1b3d 0x44c25e44438886 0x12f620582948227 0x233a536c55b14d9)) (q (w 0x17c44ab48cf8a6a 0x110e2cd844292af 0x35ca515c52d1455 0x17cc6184b698232) (w 0x271e2f489c6977f 0x1e8a1cac2d30729 0x287a598c7b51662 0x229c1d583bd05aa))) (q (q (w 0x152c27d871c943f 0x176454d87dc97d3 0x642605c8450fbb 0x13ec3cb4c23834a) (w 0x32c625685649863 0x1c2a66cc03d0e31 0x35ae3918d6387ce 0x3a26b6c3e70e75)) (q (w 0x35ce3fc860f1aca 0x87c6d680050139 0xa541498ce90322 0x319458f85da9aef) (w 0x331c6bb4b1f886a 0x27ac6594c65835e 0x336443b80f118ca 0x336408480f11ae6)))) (q (q (q (w 0x226e5da889a98cb 0xb1a6bbc9c70e39 0x1f9c50a4d8998ca 0x251c23c47e788ee) (w 0x1c2c079870c9b27 0x11d41f78a169b33 0x4640b086fa9b3b 0x368e27d8af89b3f)) (q (w 0x11da6d8c3e70e65 0x7ac3874db3886a 0x1c3a6decd89058a 0x1b5c3e84dbf8a76) (w 0x14dc42f46d795f2 0x2e4412b485f826a 0x29545b08bf704aa 0x13ec2c386d696c3))) (q (q (w 0x1e543698da28daf 0x184c3cf87990f2e 0x1c8c16281d5112e 0x4fc29d8bb8912f) (w 0x36f424688971723 0x2f3244bcd890e1e 0xf843b54bb98312 0x1c3c5cd8896979b)) (q (w 0x13ec39248979b12 0x1bd600186f497ef 0x1cc25b0c1e716c1 0x2d841624da387ce) (w 0x225c085870f1b7a 0xf9c36b4b619b12 0x1ddc3b987710eda 0x1d2a36bc76f0e56)))))) (q (q (q (q (q (w 0x13ec6b6474b92a2 0x1d2c6d88da315f2 0x1d2c49080e88e97 0x1fe436986ed0c1e) (w 0x36ec55b86d70c26 0x42c08480f116c2 0x2e6c38746d7912e 0x1b5e36b8d890e97)) (q (w 0x28bc2468b910e1d 0x1b5e6de8d890dae 0x1c3a3b9c31d0e1d 0x2d866c4889798c2) (w 0x354438c46d78dae 0x13c629b84f09adb 0xb1a6d1cd890e1d 0x2e7405a46d78dae))) (q (q (w 0x7bc16540b588f2 0x71c2f24b9d8e1e 0x33ac10c82551b63 0x1b5e6c486d70e1e) (w 0x33ae3b689510e89 0x36263ba89510e99 0x1c6236bc6d70589 0xf843cf4dbd87c2)) (q (w 0x370e29e85e49b83 0x95c12d82151731 0x37160bf81ce9733 0x1c22656c1191959) (w 0x2e4143464d8c9a 0x371e66c870e8e13 0x27526e4c47f0e39 0x21c44a818713be)))) (q (q (q (w 0x2fec1498bd304a6 0x368c0f581e714aa 0x29842ed49d58dae 0x275458f84351442) (w 0x1694129808711c2 0x2ad452a829317a6 0x368c0f381eb17f6 0x217a4eac2c50dae)) (q (w 0x217e4748bb903d6 0x368c42f89d5058d 0x72412a485f8dae 0x217c2f2822117be) (w 0x25c20e4cda310c6 0x3044397485f9396 0x75452f8af891d3 0x27565b381cc9397))) (q (q (w 0x17940e38b8f169d 0x2e54656811d058a 0xdcc4008ce693bf 0x297e3cc88018fbe) (w 0x7246d189df0dad 0x1f8c2c289ca93bf 0x3c440087950f3a 0x297c2f0860d1716)) (q (w 0x14dc1628b8b01e2 0x200636b8da313be 0xcac468808f1899 0x1f7c4998ce70842) (w 0x272c16248d18916 0x1e543f189cb8b0a 0x368c29b88d10f3a 0x1b5c4ef85e10c1a))))) (q (q (q (q (w 0x310c67348d181e2 0x24843ef80eb06e6 0x1fe430788d10f32 0x3c44ef8801020a) (w 0x338438c48018392 0x1ed41f0879891a3 0x2006468880093bf 0x362467589cb0fa1)) (q (w 0x178430787cb0c1a 0x42407887f90e06 0x72408480f11af2 0x36ea4e5c8010dae) (w 0x42c4e580f11ac6 0x7260e488010212 0x336a400cbcd0ee9 0x12244fd89cb972a))) (q (q (w 0x1b5c6d181c91736 0x47c46141c9858e 0x7265b081c88daf 0x7260e48bab1b45) (w 0x27ee04e80871751 0x297e12a81bf0521 0x2cea58fc60d1b6d 0xdcc6614b6186fa)) (q (w 0x2ea622c897696cf 0x345a541c0c71505 0x1c2a5dcc2950302 0x10843564bcd84ea) (w 0x1ab620f841b0736 0x256e195853512b5 0x18243e481a315f1 0x9bc1dc867f13c2)))) (q (q (q (w 0x1b4c6d287e304e6 0x62c61d4bd38c26 0xdfc1c08bd29823 0x2f4e1f08c0f1266) (w 0x1c6a607c53d06e1 0x2f4e0e4871517a6 0x30ee0c4821f0531 0x1de2621c0fd1a7d)) (q (w 0x110420c4c4d81fa 0x336e07e877c9987 0x2f4c5d4c1c91751 0x1d325e9c7230e3e) (w 0x13c5434ceb8882 0x63e2d3818e950f 0x14c40f681350399 0x22a656288a89a2f))) (q (q (w 0x1762412c0691049 0x272420c4d3f847e 0x1a7c49989c98842 0x27dc3bc4d638ff2) (w 0x35e634f83d293ef 0x17f26c4c8c906cd 0x1c2a026c04d008a 0x2ea46c641038206)) (q (w 0xe725d4c7230bfb 0x74461439d8742 0x368e18f89049b1b 0x230a6dbc83514f1) (w 0x4f40378dbb8a7a 0xb4428b89a69b97 0x37360c38298934f 0x267600480cd1339)))))))) (q (q (q (q (q (q (q (w 0x373e08d88dd1251 0x374616a83471429 0x106a6e9cbed072d 0x2e246eac32d12a6) (w 0x375e0ef854a9713 0x1c524cec32d1339 0xbac0054dd984ce 0x376e221883885d7)) (q (w 0x11ca528ca510b85 0xe9449a4ddd8de2 0x3fc3864ddf85aa 0x37862608a3281ff) (w 0x130460b815b16c9 0x61c36d4a2b9456 0xcce1a18332982f 0x359a6f1c34b09dd))) (q (q (w 0x3fc3854d678c1a 0x37962f3872481ff 0x230a462c8c50ead 0x3d43864de780e6) (w 0x23a66b888e89bd3 0x1dfa626cc4d0f0d 0x1cb26b8c79701fa 0x1c62079c73f01e6)) (q (w 0x4a437f41038206 0x37ae2f587188dff 0x127e2df849f0af9 0x11226f6c0690e1d) (w 0x14dc3874def8212 0x30c661887989be3 0x21b64368c2d0f01 0x310c3bd80f50e85)))) (q (q (q (w 0x144429589f4985b 0x40e08187149887 0x1e026f9c1df0579 0xa2a6fac5f50bf2) (w 0x17c43c8461f8c3e 0x17bc3914df78f0e 0x7c42b24df98e3e 0x34ce69987789bf7)) (q (w 0x3ca3ffc7ff0f01 0x332c3c940f381fe 0x332e2f6872481ff 0x19c460e4dfd8e2a) (w 0x37fe2f4871e8ce3 0x38063c385eb0f25 0x1e4c3c58d2d09b5 0x14ec09b8cec9c07))) (q (q (w 0x30c6618879e99db 0x2a338c67111ed 0x75436e4e0594d2 0x1e8c09487609c0f) (w 0x3564679879e9c13 0x35662f9872299e7 0x37a438a4e0b8e2a 0x381e70382c29c1b)) (q (w 0x1e62699cd330f0d 0xb12707c79d1a4a 0x14445b94e11956a 0x27440258bde9c27) (w 0x1e3e3c787909c2b 0x944005801d03a5 0x745f94e17843e 0x2ace559890497e7))))) (q (q (q (q (w 0x38662898c570911 0x1afc70dc69f07a9 0x332c4fb877d092a 0x11f41f9898b07b2) (w 0xd4c02184f28d7f 0x1dc014800b0652 0x86410e814700ea 0x7bc0f8802f023a)) (q (w 0x132c19082ed0d7e 0x21842ae8489095a 0x24145a48e190ac2 0xfcc2c0857d0722) (w 0x23e41b1402987ee 0x59c60184f3062a 0x192c34781b90376 0x22841e986a10d3a))) (q (q (w 0xf640f78acb0e1e 0x1b441e8402f83aa 0x51e5d887a900eb 0x17b44fb80750ef9) (w 0x12b42b0802f028e 0x122451d83210a26 0x2d2423e83f307b2 0x15ec62b89050722)) (q (w 0xa41cd83f31316 0xe346ea82ea805f 0x14b42608de10946 0x368c537407588a6) (w 0x51e229852f071a 0x2b1a10ec4530bc9 0xf4407886a10c4e 0x2ec43c982eb942e)))) (q (q (q (w 0xbac3bc42ed8bda 0x1e2a175c2ed13ee 0x156416242ed85be 0x1c3c17585c10643) (w 0x1d40a3821d0a62 0xbc2bf809108a6 0x262c1ec80290736 0x9c5f1402987e6)) (q (w 0x93a03ac36f005f 0x14846fd40919806 0xd4e463811c85d7 0x21ea1b1c2eb0b32) (w 0xd8c6fe451380d2 0xfcc4c58391120a 0x2df2014c0290b7a 0xa6014836388a6))) (q (q (w 0xe462ca881b1315 0x170a2aec45308e5 0x1c84014859707da 0x1d9c1548c928053) (w 0xaa63c2877f0e7e 0x28e22bfc83d07ad 0x1a762238833120a 0xa4350ca390de1)) (q (w 0x1a741638dfc8d7f 0xa601486bf08de 0x262234ecc810d41 0x14bc5be847305aa) (w 0x30aa350c4530a56 0x25346d487130c8e 0x7542e08ab9047e 0x156c17585650322)))))) (q (q (q (q (q (w 0xc8438788a101e2 0xd1c193838f0fce 0x1a841f68a151442 0x14ac29685310d3a) (w 0x114c01485670a5e 0x7c0a542eb843a 0xc9e23585c28643 0x9545f380890139)) (q (w 0x2c645a18a5504ae 0x191e6ff8724871f 0x118234ec5e90e49 0x1dca339c2c30ce6) (w 0x1a861608c1d03aa 0x12aa35fcb8f0b85 0xd042a646d1891a 0xdfc35486d308be))) (q (q (w 0x170c2648a748ee7 0x315c0fe481b8b8a 0x23e62988ae6907b 0xda425584ed0919) (w 0x14004809c9313 0x285e0a881b69317 0x6a44a1c52d1285 0x285c099486190c2)) (q (w 0x97c14d82bc8267 0x5a40b78605022a 0x6ec0dc8121024e 0x1bf20b7c6750c96) (w 0x72237ec5f107c2 0xd2c4834a3b8b8a 0x8f4056809494df 0x10c07280e3078e)))) (q (q (q (w 0x31400482950526 0xf1e0b88964815b 0x2622159c2b31839 0x96a4c4c1c1037e) (w 0x62409a82551c2e 0x19e46484a758a6e 0x241a33cc5e30a32 0x4f43f54acb897a)) (q (w 0x22ee50e88ba95cf 0x287a5c7cbf30139 0x229a5f1c21f051a 0x32c61d80cb0116) (w 0x95c09e8a529857 0xffc4b94c3b84b6 0x324620583689903 0x11a4559447188e2))) (q (q (w 0x118e2f18a4d08c6 0x1eba1aec37306b9 0x2414550446988fe 0x2ccc4194ab3823a) (w 0x11962f185db08ca 0x147428f84631565 0x1c5467d8d5908ca 0x37f438a85f70e3e)) (q (w 0x7a458388f888c7 0x1e642fb877a9567 0x27bc2b64b079bea 0xe2c2648c7693df) (w 0x31de10587708717 0x37f2649c5f70e3d 0xe2c4224ccb94e6 0x285418f8d208717))))) (q (q (q (q (w 0x37f4231838b0722 0x10d463543919996 0x118c6658391160e 0x1b402843919bfa) (w 0x1461968953150e 0x2c1a1c8c3911c15 0x118c591886d07e6 0x118c5914ccb8722)) (q (w 0x21b44828b069ab3 0x35661c8831f1ab2 0x10d41f68c751429 0xe44231886d160e) (w 0xeaa436cd591bfa 0x236c04783bb14ce 0x332c1c88463108a 0xe464368d591bfa))) (q (q (w 0xe3421a86a71711 0x21b4297839110e6 0xe466fe84631ab2 0x1a9e67d83ed1c15) (w 0x2882394c7291189 0x37f4231886d886a 0x2a6a1c8c39119f6 0x24641c84873888e)) (q (w 0x33ec3538dfd10e6 0x159c0148e0a8723 0x1c52014ccfb0722 0xa601483919926) (w 0x158a24ec49d0911 0x21a470545638992 0x37f4014839119f6 0x132c4da402988c6)))) (q (q (q (w 0xe2c2ed43918b8a 0x17621c5caa10722 0xf8c3ef4391908a 0x14c40f487c288c7) (w 0x1f0e1c587168d4f 0x21ce2b786e10e05 0x1c5a462ccd30239 0x4d454549b588aa)) (q (w 0x260418084a29517 0x2c1e69787788947 0x3a25c4c3e707a5 0x3d43a04c9381f2) (w 0x8845fa8d129997 0x2166110829310b2 0x17125fac1df137d 0x2c4c4ac4cfb898a))) (q (q (w 0x3be03480ee9627 0x96c689ca5b0b89 0x2e7c56b8d9c9a5f 0x5ec0f386dc973f) (w 0x356629c8c5c8dbb 0x1be627d85e90df1 0x2d3a6cec10b1a11 0xc840e64dd58b0a)) (q (w 0x28d442a41cd839e 0x10e621c89ec8643 0x207a4f6c37d08c1 0x29ea40fc517064a) (w 0x16845a74a7b88ae 0x22ec0e94de18236 0x25364a685d69177 0x12fa5cfc107173d))))))) (q (q (q (q (q (q (w 0x2ae454c4df5848e 0xf7c33f4dfb98ae 0x1bb44a54dfd87b6 0x10ac3ed494b8cde) (w 0xa843584dff8bd6 0x382e2c387008d63 0xdb41b783031201 0x240616380288607)) (q (w 0x2de620a8b790831 0x29de28c8ac114ed 0xa43c080f50ff5 0x1aec1ec899e81eb) (w 0xb7c23f87031a8e 0x2b060148958933f 0x385e3ba82670ecd 0x259270cc1cd0e1d))) (q (q (w 0x77c0db49658416 0x1104494810e836f 0x9ac3914e1d8ba6 0x11c7024e1f8e16) (w 0x4d431940478bc6 0x15bc51487229c0b 0x2b044df86df04ea 0x1c7407c871b08fe)) (q (w 0x9453a870b10fa 0x584702800b0fe2 0x87c390804703aa 0x954511825b03fe) (w 0x30cc09a87150052 0x288e48c87c2808f 0xe8a1ccc3090731 0x28a61ea83d7075e)))) (q (q (q (w 0x1ac42e683b90b1d 0x163e30986f70542 0x29d615a80291125 0x1fec33b8c53199d) (w 0x333e15a80291222 0x3816197818b17f1 0x388602f8065199d 0x29d653a829d04c6)) (q (w 0x184c33782c10586 0x323a711c2b50052 0x22fc14a4c8f8656 0x389e01580b09c4b) (w 0x38a619585350f81 0x38ae225810708ed 0xfbe1f783f51509 0x3b21faca8108bd))) (q (q (w 0x2bec381457f8afe 0x2a1662c809c9503 0x2bee00e80451151 0x34a2716cce70e31) (w 0x1bec26782d3061e 0x249a694c2150442 0x2d6610a8d1716b2 0x34225a9c53716a5)) (q (w 0x2d0c68a4e2f97e2 0x2fcc02388ae9a2b 0x178c529821514d2 0x1fec0c887f4808f) (w 0x205601481f9102a 0x32f468d816715b9 0xb1c087870f11d2 0x5940ea88e9102a))))) (q (q (q (q (w 0x176a40ac30f022e 0xb1c6da810f01aa 0x3562ad8ce9058a 0x29a60d48b3303f1) (w 0x2dc599c0290ff5 0x3540148cb497e7 0x205406ac11d11d2 0x944110830f0df6)) (q (w 0x294c04d8047002e 0x133406a4815842a 0x20542e185c50b56 0x294c04d82d3008e) (w 0x34aa06ac453042a 0xa435748158f76 0xb7c07d8512996b 0x1e6c39b87511726))) (q (q (w 0x2fac71247378f4a 0x11c04d8cb50ea3 0x35c23d2c45314a6 0x3c41638029133e) (w 0x11c22987370f4a 0x1cde1108a530136 0x1cdc3ca80fb0e61 0x11c04d870f0f4a)) (q (w 0x2e9a07dc45314a6 0xf5459282c50f8a 0x18841c7869b19e6 0xb7c3578ac70052) (w 0x122c04d88e9042a 0xe3c3d147378442 0x1e5435785f50052 0x88404d88e90e6e)))) (q (q (q (w 0x114c38785e301f6 0x1e5207dca53008e 0x3ec6884737910e 0x1e964228a3e81f7) (w 0x1e1a3e2ccf10785 0x33cc22b8d7d0d5e 0x474260870f0f4a 0x12ac5a384c7091a)) (q (w 0x35422988e901f6 0x85411085e3008e 0x294c012809b04a2 0xeac1dd85c2808f) (w 0x33cc3fd40d5979e 0x35420c80b711d2 0x1f14110821f042a 0x3ee0238a530136))) (q (q (w 0x2dc07d838f1665 0x8843e280d50832 0x26c4748215043e 0x117207dc04714a6) (w 0x2dc20c842111f6 0xeac3fc87fb103a 0x17523d2c0290872 0x106420d88e109c2)) (q (w 0xa54275841e8f8b 0x13ae3e28a9f0756 0x174c3e2c40b120d 0x32bc2ec48878786) (w 0x13ac14688870bb6 0x13ac3a887a489d7 0x8842f288e901f6 0x6bc023809b043e)))))) (q (q (q (q (q (w 0x77c47e40fb94a6 0x3ee07d871889d7 0x213c29e8be30395 0x1c3c10a82210fd6) (w 0x294c5da82510bca 0x287a3a8c0fb008e 0x23a429e87a5998e 0x26c10f82210bca)) (q (w 0x1c3c3f58029008e 0x2ed412880fb0ea2 0x346401e40fb94a6 0x6a427085248ea3) (w 0x13862ed8415068e 0xf4c0b982db0739 0x1ecc3c687ab107e 0x5ce07486210d36))) (q (q (w 0x1c940b985e90c5d 0xf640748d1b0c4e 0x24d41a1833508e6 0x2dc45086f1082a) (w 0x33a44338a2f098a 0x3546cf811d1a52 0x26c1c7800d0df6 0x87c10a89cb0e1e)) (q (w 0x3c40ea822114a6 0x3ec02382c5058e 0x10d447084e082e7 0x87c2f281731252) (w 0x88407d838f008e 0x5ce1628a530136 0x4542b8807d0c09 0x172413886df0066)))) (q (q (q (w 0x2b043fd8893055a 0x1ccc07c87c9137e 0x13ec28387ad0efe 0xa43f4438f8052) (w 0xa41c7854a89c3 0x15c65e588a6871f 0x1dfc66b89f309b9 0x15c438781df0366)) (q (w 0x1b143fd8893016e 0x17261b980291582 0x1eb6078844901e5 0xa42a483730b92) (w 0x1c3c05b85708b93 0x1dfc39981df1926 0x18bc31385c909f6 0x1c942708029071e))) (q (q (w 0x2ed400681ff0e3e 0x5cc02380250136 0x12b410f8a5301aa 0x85407d82210df6) (w 0x20bc5578aa281ab 0x20e45578a72871f 0x24141a385da89c3 0x13841b4843508e6)) (q (w 0x148c53c45718a7e 0x131c262811d1066 0x111c29145c9968e 0x1fec0e187f48a47) (w 0x2a8c2de80f102ca 0x2d3c2ed834b12e6 0x148c08e8523088e 0x29cc43641658052))))) (q (q (q (q (w 0x15c45e58165120a 0x88406a85e50b92 0x5c5da8251042a 0x5cc07d8047004a) (w 0x10d4239401794a6 0x29cc16b8bed01ab 0x111c5234165920a 0x3c46c3416582ca)) (q (w 0xd0c537444788ee 0x361c56b80f28ae3 0x2052223c571088e 0x192c313844702ce) (w 0x133438780290c5e 0x27a40b286fb1a52 0x5c12887eb145e 0x2ed404d804702e6))) (q (q (w 0x85407d822114a6 0xa44798cd6888f 0x241449d80f30e1e 0x34a4266844705ae) (w 0x1fac51781650df6 0x8541108bb504a2 0x3ec023801713d2 0x15c6529809b02e6)) (q (w 0xdcc2b88cf90e3d 0x111c4828a5108e6 0x1bec69484ad099a 0x88400b8a2f02ca) (w 0xa407d8047042a 0xa43d2401782e6 0x179429785570f5a 0x85410f82210df6)))) (q (q (q (w 0x28dc52981730136 0x59607d8047002e 0xfcc48288331535 0x3ec00b816510d2) (w 0xfdc05a4017808e 0x3c461680f308ca 0x20c2ad80290ff6 0x2ee42eb80b7018a)) (q (w 0x11e00281170a3e 0x1c8438d847f10e5 0x156c041c0290e3a 0x47426585c10b0a) (w 0x85411081ff008e 0x61c5ac4047802e 0x11c2968af6816b 0x11e1288221091a))) (q (q (w 0x122c19489191531 0x6344698511120e 0x11e00b8221008e 0x32ca07dca350139) (w 0x14840d641658052 0x15471785e50ab2 0x2d4002821f01f6 0x132c08e818104a2)) (q (w 0x85411080470df6 0x34540414055802e 0x170c2c2848b015e 0x4740c081ff00aa) (w 0x11c6fd86fb0996 0x5c05a8221042a 0xa43fc404784a2 0x1e646188dd680ab)))))))))) (q (q (q (q (q (q (w 0x1e62041c0290ef6 0x33445440af89c6 0x2d63878017000a 0x21fc0e581611a51) (w 0x85411086fb15f6 0x5c0c3804704a2 0xca60668bb882e7 0x58c5124447802e)) (q (w 0x31641fb859f0b8a 0x29aa232c0f101e6 0x176c071829506a2 0x1194509844b018a) (w 0x11c00b8215088e 0x11ea1a8c0f1058e 0x38c02980fb1ba6 0x14e00280c515ae))) (q (q (w 0x3cc62c83f71a3d 0x3c4266816300a6 0x33c44d0847a888f 0x3cc62c83f70b56) (w 0x111c69484c500a6 0x87c11083510df6 0xb1c0238017042a 0x3c4163897701e2)) (q (w 0x2a4669844c80a7 0x2a606e80e30796 0x14fa056c44f0159 0x176c2de8517168e) (w 0x38bc2f2843d0bb2 0x37600280fb14b6 0x2b2a079c0cd0529 0x3cc00b4351831a)))) (q (q (q (w 0x58416281648797 0x17141e5828d1772 0x94410f822101ba 0x11c05a81af002e) (w 0x32cc05a40dd80a6 0x3740238cf300a6 0x59655c8a8481bb 0xf2e3c08d070581)) (q (w 0x1874306866f0a96 0x3fc36a44478c46 0x2b1c3c687930ef2 0x28246964447888e) (w 0x1de2227cac70f26 0x1e343a087930566 0xdec32081788567 0x6742a784fb0a0a))) (q (q (w 0x1a468d83cb0e4a 0x1874306866f0566 0x9ec223844f0c46 0x77c3c240318062) (w 0x1eec01841798f6e 0x170c5e786fb095a 0x272018c00502ca 0x1406e82b390ee)) (q (w 0x2d21bdc21f002e 0x33c402980470062 0x5942e185ab075a 0x85400b800501ba) (w 0xdec0148221043e 0xf340628cc88063 0x170c2d58cf10062 0x85410f822102ca))))) (q (q (q (q (w 0xc606e8017000a 0x39407181070129 0x14e06282950086 0x374146804f1781) (w 0x3d43a44095802e 0x184c369854b01eb 0x17143dd8029095a 0x2dc04e83f710ee)) (q (w 0x13e40298095052a 0x87c2ec85db0b3e 0x2d400b8005042a 0x14e01880dd008e) (w 0x13141a8853f0439 0xfcc2e185c50ba6 0x37401880531066 0x6bc02380170442))) (q (q (w 0xfb45394031816a 0x2fc4678847480a7 0x25dc04ac455150a 0x3c40188005043e) (w 0x119461640b5802e 0x10c08e80b50152 0x85410f828d0302 0x10e07882c7002e)) (q (w 0x30b4054c455071d 0x2d60788295018a 0x5c002821f0129 0x10c05a89770062) (w 0x3c40188017058e 0x2746ce8b868087 0xb1c16281611a52 0x11c00282210df6)))) (q (q (q (w 0x85400b89cb0062 0x2b40874095843e 0x5842e2818301f6 0xb140028329022e) (w 0x87c04a82b3058e 0x11c204ac017000a 0x13341828bb91006 0x20e423985d31066)) (q (w 0x2fc4029838f0b8a 0x14e0028455150a 0x13341828c911771 0x2b62e2884517da) (w 0x214a05ac6331a11 0x2d40568005019a 0x854023809500a6 0x87c12880170062))) (q (q (w 0xda41a58b72815b 0x3ec168832305e2 0x94405a8b87015a 0xc404a8053000a) (w 0x87c10a8017008e 0x254014804319de 0x1c945f4871e802f 0xa430986d30f76)) (q (w 0x1c3c10a86fb095a 0xc44f48221012a 0x10e023801702e6 0x5cc02189b51a11) (w 0x5e0188355002e 0x1ccc39d81df18f9 0x5c12d40318e6a 0x10c52b868c8087)))))) (q (q (q (q (q (w 0x14e2298d08808f 0x88408e8abb008d 0x3422023c017042a 0x32dc0874095972a) (w 0x4745eb8d08815b 0x13c204ac095042a 0x22400540b58312 0x47444a8bc5031a)) (q (w 0x4ec6d440c59866 0x30cc12b89af018a 0x25604a825510ae 0x17c416380f119c9) (w 0x16e206ec5db0842 0x10042be40fb8be2 0x4740f58a8a82cb 0x60667383f482e7))) (q (q (w 0x16c673882701d9 0x38720c1c51b00da 0x17c40c1800b0136 0xb1c12d8c0901e2) (w 0x374431823f1aaa 0x60e12a8d3f0842 0x20412185d312d5 0x24bc12b810f010e)) (q (w 0x2292040c00b042e 0xd2c1a3896f19ce 0x4f40ea85f105a2 0xb140c181c5027e) (w 0x13e45eb811d10c6 0x122c60841c581ba 0x85e2f185d90b3a 0x90c06c80a7021d)))) (q (q (q (w 0x29e12b82170ba6 0x122c2108e050301 0x149405382191a7e 0x75407885f1038a) (w 0x4f44318081027e 0x47416382c50306 0x1c7c06e84f917ae 0x2063918b9510c6)) (q (w 0x2e42053c3c10755 0x1afc28d8219091a 0x178206ec13f17fe 0x7540df8bbd163e) (w 0x122c040872310e2 0x8fc10c8bb7058a 0x96c12b8b0510c6 0x60638c8b950bc6))) (q (q (w 0x12bc2a7845719cd 0x1c6c2f0860d0e3e 0x75438c872310e2 0x2ac67a418383de) (w 0x265452e8d3b074a 0x2e9c55f8c1a838b 0x85e6798d85015e 0x267c306854f0f55)) (q (w 0x1f6c39085e11b02 0x2ef44a284ad19ce 0x1afc0df82170b8a 0x71424587df07b2) (w 0x2e542f1845719ce 0x7bc67981d50e32 0x71607881810306 0x2a842d080ab1add))))) (q (q (q (w 0x85c0e2871a842f 0x60e16281810306 0x14a416a834f197d 0x704024848d09e6) (w 0x37402280811722 0x1fc4055800b0d7e 0x60408c8719172a 0x178c18e81ef1812)) (q (w 0x60c5ff8219027e 0x339c476867c8103 0x2e2c26987e517de 0x37625687190e46) (w 0x1acc308828b0e25 0x39467380b708c2 0xb5436c80591312 0xf0c26283d907fa))) (q (q (w 0x175c67980dd0b86 0x21f425584e709da 0x2ed401288c302ce 0x25404e898b171e) (w 0x302408c8719172a 0x8f411f81ff03de 0x2040878bff0432 0x178c18e80f10302)) (w 0x2061638183027e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(11,1121499123834839191),(13,9187577560622870315190),(20,1572993),(22,128104380047494),(23,13356163207),(24,61149599567608197000338663577494085656),(30,869295341987176495),(33,1121499123834839206),(35,9298280512273448853676),(38,71939572769257269421498502),(40,71939277558301696627671179),(41,1826990),(42,3506368),(53,2877899250978160459782),(58,71939277558301697164558471),(59,12215058583),(64,8265145753853937229999),(65,7464550728467797809687260811755567),(68,12550594707),(70,12550750355),(71,122060556288147),(72,767592345192441868000164200495),(74,1008928925031030967),(79,13577312604388663763017),(80,13577366650333038239821),(83,133055068151954),(84,1139547610023583904),(86,76473708684594987784216728),(87,1080987066072694873),(90,1062978719843836079),(96,102814874558598),(97,1094496770006950035),(98,58337570702942726136193158),(106,1139534415682797776),(107,121508115734677),(119,157235464757274),(121,12550750347),(122,1080969474155085850),(125,36574286124867380446691360),(127,9298086840439994327101),(129,123158188458017),(137,911232676960712175905661231149),(138,222104838832168),(151,14462490573459618586630),(153,6125540257300004097690147737665578),(163,9187564042676491460815),(169,891425031574052344718489616454),(178,1099011914909606109),(183,8782600290678451883182326737420302),(185,8228117152219937497260),(186,17531121683048928624328710),(187,32038452901873012317683722),(188,9298239982621621100591),(194,623997044361407791257596911796),(199,626472622208528154501192302766),(213,138554573168781),(219,11142342363015744405542),(228,1117014766332076160),(230,71939572589096243238879400),(242,4132304886632685076520),(252,131954281685166),(253,8634112159971199967296),(264,34456378341592113233592338),(265,34456525915544701768908806),(269,12322934001327489499150),(270,1949921),(274,133603213394067),(275,950361788171845811),(278,72846562281876172924600462),(282,921139219441970303187357958226),(302,824256600088977543),(304,1842038771873669164),(315,36269877760486248263516184),(324,6368958884011645846577117779017768),(340,6369300608055669179713394143805487),(356,132504104632480),(358,12027736546106740891654),(359,222656742391880),(366,8276050094276458852956317082550282),(373,1121528813467476097),(374,1053955569616740423),(375,122608969900166),(385,71939277616853991556767886),(398,127005875372207),(400,1139547611231518873),(403,1121530462735163553),(409,1053957225595887754),(425,132504104632492),(430,1504317179809054790),(432,9187582063122851659957),(433,1085491220020134100),(436,936862535504150670),(437,138555109933185),(443,9298240006267967496396),(453,1139547611097399503),(456,16980541640),(457,13577312604388730871887),(458,123159598211278),(460,1080987070435565772),(462,4243124977508542398470),(475,7627107077052457967525339045756980),(481,1121530462668038296),(483,4722848400468722704410),(485,6490995067490967796555642650886176),(498,7626495532557135621407211329585192),(503,1139539913442271385),(504,4722929496602325114972),(519,4722848401019082522671),(530,1837521980522823709),(532,31132791689943105130586126),(535,4575211411229903487004),(540,16980582613),(541,14832697501),(545,139104530211029),(546,8302034751047723122845),(548,9187491980683265704093),(550,139103053611165),(557,123705796829338),(561,576514083986341913),(564,9150638968851158327395),(566,562985691509047338),(568,68010231746557456021676174),(576,8276139231400080858977336694308914),(578,4206335084793312657414),(590,131407344902371),(591,75264635376620353927921863),(593,8781695141208057848014),(600,1071983169111711949),(606,121509659500714),(607,891425031574052344718489354278),(609,9298244509318174605513),(616,5111781311226268831380321414504648),(624,1139547610023600335),(629,111225787599529898595065903),(632,1062978719843737770),(645,33853944816841031007174696),(646,61147003124512628533347499552801423432),(649,396360202615906336),(650,927847080649941007),(657,139103322087597),(659,76171219038350535755956428),(675,316949224232501751111798423584),(685,139104932995265),(686,123709823844560),(689,9187564047073396990128),(703,45084674621454),(711,7545373322991838050063339166851124),(712,37480832969660159670714408),(713,921139219441970303187357696050),(723,1139547061408899245),(724,76473708765688922161709228),(726,9298276039463033012434),(733,13429788193594314154028),(744,63140926257734053179022696360545189960),(750,9335169523761758757043),(752,3473536),(765,213856219643910),(766,9150584960291118719073),(767,216055242899462),(768,218254266155014),(769,213308745809960),(770,222652312666118),(771,224851335921670),(772,224853617901608),(773,3449143),(774,3481969),(775,3514655),(776,3547451),(777,3383424),(778,1666430276136091730),(779,2139948428184489377798),(781,34457485285851971472023562),(782,3383583),(783,1292565532004139034),(786,576504186167099418),(787,3547423),(788,216057524879400),(789,5111783787106347402141972267663531),(790,220455571390504),(791,3539072),(792,3187043),(793,1004405532986228875),(794,3186983),(797,32038674276311596202786826),(798,826975985876267147094949167174),(799,8781442908838840983698),(801,842269347921674374),(803,16913399937),(805,3547439),(806,4237642504136466491769222900821201007961079848),(807,11437526296992653131814),(810,3350835),(811,4722911475602852986905),(812,2029367054480852729894),(814,3547447),(816,36270136028414079079350296),(818,3383611),(819,3416379),(821,563016481593065532),(822,136355885244595),(824,2596457948433337581045924848066592),(825,316941969755170285812619542560),(826,3547457),(827,70372502724658),(828,1139539913307725997),(829,218258695880776),(830,36574286156395326617550880),(831,224306009833544),(833,3318087),(835,927841582420713487),(837,3285323),(838,76171514204273412018692263),(839,3481935),(840,3514703),(841,3285329),(844,8781492448984833540251),(845,3449175),(846,16912490609),(847,3514711),(848,792351447360810974627047637024),(849,132506923581645),(851,132503701938349),(853,3121505),(854,67102836166842415724560416),(855,70374046162976),(856,4722929492202868973627),(858,11806479192865622130736),(859,222109000056931),(861,3449191),(862,3481959),(863,1121515066753458342),(866,3416427),(867,3481963),(870,33853944816845430664527921),(872,8929296117045101379750),(875,71939720181062679454105639),(876,131956429463761),(877,69520872399639044158505094),(878,1071962826737049773),(879,3416435),(880,3449203),(885,222659225526348),(887,8781690634858308878470),(888,15101305032),(889,8590606406),(890,17531416866987303042629638),(892,563013732679901244),(894,66526963794000),(895,4722830383870988599310),(896,576529479565672540),(897,3440768),(898,37783396497502685851615297),(899,8590655558),(900,1414163272303001629),(915,139104932954321),(916,1116998272919207993),(923,8634112177563386011744),(926,9150404801458388541468),(933,15772401710),(936,1080970025722716207),(937,9150639005139001606187),(953,124524082295749764014538784),(967,9298276038911934242894),(989,131954280636463),(990,12322934001327489499206),(991,14832836817),(992,8781650092016033931406),(993,1139547611097399374),(994,8929287110394931134619),(995,9150621011627119288416),(996,576496490458251296),(997,3449209),(998,1094503917638443206),(999,1585320401054597185),(1000,13872496542763753201752),(1001,837753100084912186),(1002,576527280542253112),(1003,129207381917903),(1004,8486511180284925698087),(1005,576514084792041504),(1006,1139543211641471157),(1007,576514084523606048),(1008,4722884455657577693222),(1009,544999334170386520),(1011,73148314121438312487616672),(1013,1058448728514674830),(1014,37480722275684918531293224),(1015,11142297321521979711530),(1016,100617059246215),(1017,623994323983012606578899943471),(1019,11806425149669892284448),(1020,3506304),(1021,8590196762),(1022,211692274780995598),(1023,8855301932278463569979),(1024,1117015865373171770),(1026,11142315338119512449038),(1027,15032918049),(1028,576527279267119136),(1029,74962256262170965898117152),(1030,1094477525801844870),(1031,36573880323514957748928556),(1032,1062978716488294539),(1033,166578159304718),(1035,123708011421850),(1036,3542193743102168596508),(1037,1121528812863643852),(1038,3514721),(1039,1139539912099848367),(1040,132504104542368),(1041,75264524615086169770238112),(1042,235850546143264),(1044,10537361542),(1045,3099395317540793450536),(1046,123709890896079),(1048,1139534414675706009),(1050,139102114128026),(1051,3481903),(1052,123709286916303),(1053,9335065930524431892640),(1054,75264635322555715305177256),(1055,48383209504794),(1056,576487143736918030),(1057,106114617548960),(1058,16980353224),(1059,1117015865104736310),(1060,1053945129088696492),(1061,1121529912374952103),(1062,9150593972441799458873),(1063,106114953126063),(1064,213310893555784),(1066,139104933011672),(1067,106115422896301),(1068,16308986039),(1069,29319845722916825407553568),(1070,842267148361449518),(1071,1035928531555983534),(1072,1121528813870252205),(1073,16174817455),(1074,1139547611231699122),(1077,1139547611231748312),(1078,626470808524578762636274548940),(1079,1076488417939357864),(1080,136355549806721),(1081,576524531696156722),(1082,576496490458316832),(1083,15101075609),(1084,71939277558301698171453607),(1085,48383209504782),(1087,1040432130981970062),(1088,1135009371148263485),(1089,8486340029205837258813),(1090,8781492448434473517195),(1092,15637946537),(1093,1117019166458519654),(1094,752127529204318222),(1095,74962293218737005958398120),(1096,1035930179346415643),(1097,8590196750),(1099,16175054894),(1100,1085498366644265136),(1101,8523395675534191419527),(1102,777502516148493539412450148399),(1103,1089973926376145066),(1104,13824811023),(1105,576493741612023834),(1107,8634076141075893010570),(1109,576527279736946744),(1110,8781650092015765012561),(1111,98967926169768),(1112,316950433453469273119349243936),(1113,16040878255),(1114,1918659564040838266886),(1115,32340684347767820887670790),(1116,11142315338119445266446),(1117,8781582520427289559186),(1118,12953428139),(1119,1053948427355119754),(1120,71939277558301695017074823),(1121,71939720181062681064751242),(1122,1121515067961409708),(1123,16174817449),(1124,132505379938511),(1125,13208332681418425950255),(1126,14020088509751603503133),(1127,129206509420686),(1128,16644833369),(1130,111834973357709642949214290),(1131,16980344949),(1132,1035925232752582790),(1133,1139532765609935048),(1134,1117027414004408500),(1135,13355929156954310008879),(1136,134706416476306),(1137,8892330556458223648903),(1138,1103514961828012178),(1139,16980344941),(1140,15033630753),(1141,102815948431406),(1143,1013431976446255264),(1144,1085491220020134095),(1145,131945757810735),(1146,131953072807985),(1147,14020088508102268911676),(1148,1085463729074946190),(1149,10201342041),(1151,7084252354570109820987),(1152,1310849),(1153,8191291231262544814215),(1154,136904298930380),(1155,1090000867967975594),(1156,264950300866598327018450124818),(1157,16710967385),(1158,1139547061408858292),(1159,1914056233065988110),(1160,17833685210871661313736710),(1161,1013431976446238880),(1162,1094477526070542490),(1163,1013431976714641568),(1165,1080992015553249452),(1166,1076455973688188977),(1167,927843788289327131),(1168,1080966175620202523),(1169,133605831188693),(1170,1094498969164882074),(1171,1085464278964977830),(1172,16980541665),(1173,122059885224090),(1174,1094498968359362743),(1175,100617461899411),(1176,563016481593032760),(1177,576514084792107040),(1178,8634076146573720010956),(1179,11806479192865420607517),(1180,132504104632497),(1182,76171219038350535756062928),(1183,7505387856700126030729720984199195),(1184,13356005721448725102666),(1185,1121528813870252208),(1186,12953297049),(1187,123709622419609),(1188,1085498363892015185),(1189,8356949515742184425547805761994777),(1190,1139540460647653546),(1191,38689205292379183065022478),(1192,157234122457117),(1193,8781650092566124912779),(1194,1094503917571096746),(1195,12987052816778052313120),(1196,3408000),(1197,8670987641971212140682),(1198,4722929486155286315037),(1199,100616656593031),(1200,8966189605742276296870),(1201,4722884429816101527578),(1202,4722884429266077171738),(1203,436899747295928345),(1204,8781650092566125297799),(1206,71939572769257822667489480),(1208,1035928531555958952),(1209,1067476821644869837),(1210,13208413754460270772294),(1211,15033958433),(1212,133605830877331),(1213,896316943107408007),(1214,136904701575337),(1215,1121529913046130869),(1216,8781695141208057823432),(1217,8781690634858376126599),(1218,1121530463808970968),(1219,71939277558301698171396231),(1221,10201784459),(1222,9335174031211019157681),(1223,133056679387341),(1224,76171514204273412018700455),(1225,114857140314786375599358012),(1227,846851936420366504711005265996),(1228,297140974715045566830726447156),(1229,136905573965977),(1230,1089993169507410059),(1233,1085473625149415592),(1234,1085498367919128681),(1235,1139544861915750605),(1236,12322934004627232383050),(1237,98416425255046),(1238,8671010152272834715817),(1240,9298249016216605442255),(1241,13208386729564038815782),(1242,15101321294),(1243,16175128798),(1244,1842040971433844776),(1245,4827785481070637218988893780099246),(1246,4206317070394803175430),(1247,576496490189815840),(1248,186368428949510),(1249,264944558653512676857186967592),(1250,76171514199766513923891408),(1251,563012083009585200),(1252,1540353128686919768),(1254,122060555313179),(1255,999869492530708512),(1256,133603213631642),(1257,702630265306365984),(1258,71939720181063231424790694),(1259,76171182144862937690120394),(1260,562985691509030944),(1261,36271648864107700828045352),(1262,198463056855046),(1263,1117024664016519257),(1264,1842034374364004401),(1265,309517956997911143298609086504),(1266,563012083009781840),(1267,111225787599529900205940815),(1268,15772401871),(1269,15772426447),(1270,106390195001530327132397600),(1271,13651712129607257571410),(1272,25390357139784014084825098),(1274,1085498367919333552),(1275,1035941176878358592),(1276,71937949244090909535092874),(1277,842269347787497606),(1278,1504253408134668358),(1279,130305953980587),(1280,1630361895557636173),(1281,36271648864101102483046444),(1282,1008892084880891931),(1283,134702188298408),(1285,30829305680793252013359110),(1286,1071983720075436198),(1287,12550815901),(1288,4722803382616404000794),(1290,1089993170380030154),(1291,11142090152090762821673),(1292,4722659249284238802973),(1293,8781708647057929658503),(1294,932341341542989959),(1295,73148646162823938449752202),(1296,73148646162831638923952332),(1297,9335174030111171772494),(1299,9335043363591919697976),(1300,1540416897676787730),(1301,5111783787106347402141422176354478),(1302,16712106073),(1303,15772475614),(1304,188024206442515),(1305,8781695141208057913550),(1306,136903761952921),(1307,16175161566),(1308,136905372664009),(1309,8560289168078717509760),(1310,5111783787408652625982783657197736),(1311,139103993299117),(1312,96718788498638895130804256),(1313,139104932921525),(1314,139104932823221),(1316,576524531696156754),(1317,842273746773524627),(1318,136905372663977),(1319,139104933011688),(1321,842273747645841542),(1322,842273747646120104),(1324,1085498367650693201),(1325,119310837670039),(1326,136905506881717),(1327,842273747579052207),(1328,130307027779789),(1329,999914029798981786),(1330,8966153550553756868782),(1331,9335174031211086110920),(1332,616566078325137311088929783981),(1333,1080994218401956011),(1334,9187564047072390119593),(1336,1139543762806513837),(1337,139104932790485),(1338,23878683288870525130432544),(1339,76473524266702093262626986),(1340,1139547609688015048),(1341,133055672606925),(1342,1121530462131069129),(1343,134702725243034),(1344,576517933821083686),(1345,999910181373714571),(1347,8781650092566125043851),(1348,13208413748962376736809),(1349,1004403334030155945),(1350,12550627462),(1351,7342821603083662300930842992918543),(1352,1094496768799236243),(1353,1121529913046376658),(1354,76171219038350535755956427),(1355,76171514199766512648708300),(1356,136905372786904),(1357,139104395952333),(1358,100067437764751),(1360,139104932790453),(1362,139104530170037),(1363,139104530301109),(1364,5111783787106347402140871481229519),(1365,238048025960486),(1366,8671005664617467854987),(1367,1121520016837714127),(1368,1139543211977146575),(1369,8892402627794412347534),(1370,1139544862251368625),(1371,1581105),(1374,131953543487662),(1376,3408064),(1377,62478746394127924395127306217507848288),(1378,102816082509963),(1379,157235464757280),(1380,1058448728716075162),(1382,1396179110363332663),(1383,224854087524358),(1384,11806479223652350337056),(1385,114859759342597481028821024),(1386,1747432393037717551),(1388,96718788228419618550841369),(1389,1819489987075645487),(1390,12550750365),(1391,8302012226451509878940),(1392,76473745663672971955609752),(1393,129205167055002),(1394,1094503917571219669),(1395,8670811988390866698375),(1396,71939277553795349765021835),(1397,8781546491630270398599),(1398,614086269754247219197345267864),(1399,133603213615274),(1400,1121529913046163637),(1401,12987016787981905813536),(1402,9335092949373081411738),(1404,13577348635934797389872),(1406,181972664418344),(1407,9150670557827942441133),(1408,130304208887976),(1409,114852675792886373519163437),(1410,127005875363990),(1411,9150512907648506642489),(1412,106390195055573522660458525),(1413,1071970524324905102),(1414,231450889044006),(1415,31131758528153741401669642),(1416,9187568547373012902034),(1417,576524531696025650),(1418,576487143736950822),(1419,11437499272096421175334),(1420,16174817453),(1421,9335169526511208620205),(1422,1071983720074961031),(1424,133055739748498),(1425,16175055055),(1427,76171219020329538498928782),(1428,136904768692437),(1429,11585118260682304167978),(1430,128108541304966),(1431,126458401448070),(1432,7505115550093248009750285254524978),(1434,111225640025577860217970735),(1435,1139547611231772903),(1436,1071985919098724522),(1437,1504258905759932430),(1438,1139539913509036205),(1439,102815948292142),(1440,842272098110210202),(1441,1121529364297031849),(1442,1085494518353567920),(1443,1089998668676251814),(1444,16175194339),(1445,139104933011692),(1446,8486321992267675230262),(1447,1139544862251368620),(1448,76473561182699992212930731),(1449,1058470170803527855),(1450,100615582834826),(1451,9335174029561080225960),(1453,1067482316853862573),(1454,1085496717980590253),(1455,1121530463741853863),(1456,12322934004627232382990),(1457,1067475718978773158),(1458,76171514199768713148104873),(1459,932356183070220359),(1460,9335174024610325127337),(1461,1071985917823238286),(1462,73148498426729119549341864),(1463,9298244509318174744777),(1464,139104396075228),(1466,1121528814205984944),(1467,8634089657372602122444),(1468,8191345276106266869906),(1469,139104932954293),(1470,8892344075504718643412),(1471,4722875442959758254112),(1472,13355929156955920621615),(1473,1094503917571219657),(1474,129206576603278),(1475,15503966415),(1476,188024609194009),(1477,136354475475033),(1478,134704335896755),(1480,74962256293718160435437736),(1482,12953444525),(1483,1089973376687440038),(1484,842273747377684630),(1485,15772401839),(1486,132504104468526),(1487,1085491220153868441),(1488,1085491219280551951),(1489,1071984816164249742),(1490,16175194158),(1492,1117014765660536929),(1493,15503966383),(1494,1035937327380496551),(1495,911200040096166672034016583728),(1496,1135033563760001095),(1497,74962293209700666021634215),(1498,12282093703),(1501,8191291231260732743815),(1502,76171182144862937689718954),(1503,544971292731113504),(1504,123709823729818),(1505,102816283811987),(1506,1053945129424298158),(1507,16980476129),(1508,139104396075233),(1509,15101190319),(1510,83571004416057),(1512,9298249016208954138736),(1513,74962256289212361784426593),(1514,9150404784419448447030),(1515,12953444521),(1516,13872496542763753201720),(1517,129205167063215),(1518,999920077112828061),(1519,133603213631658),(1520,16712007769),(1522,133603213631623),(1523,842273747176317063),(1526,16711819465),(1528,9187491977930661314694),(1529,12886171680),(1530,4722875425365424463904),(1531,138546049294443),(1532,1058470170803429546),(1533,76473708765688922161709233),(1534,122059884806219),(1535,127005875388591),(1536,71939609680759267473563782),(1537,8486430115490425069607),(1538,126447528566823),(1539,126456051392551),(1540,100617462005907),(1541,139104395788469),(1542,128646820257835),(1543,8191286724913870004366),(1544,1071985919098478731),(1545,1630433370859986986),(1546,11142887295272188502054),(1547,569514986882342018429739950214),(1548,28110587830386968389304326),(1549,28455182449),(1550,96718788444595699669393440),(1551,11806492703664571342873),(1552,1396148323769171987),(1553,1053939631262097546),(1554,1819518574713471015),(1555,1008919572671488015),(1556,1581089),(1557,549707644022325533974291701898),(1558,123158188490785),(1559,109412398870107956040917039),(1560,9298240005718076661856),(1561,106115422937263),(1562,1824026575072108616),(1563,297140974715081595626671513649),(1564,1837537373954220104),(1565,842273747377504394),(1566,100616455266439),(1567,127005875183751),(1568,837770148085809267),(1569,1139543212648112304),(1570,842273745901011078),(1571,1914089222441812010),(1572,1058467972988395667),(1573,309521583996843517607345029160),(1574,1008919579114192929),(1575,8781474434586323828871),(1576,8781582524825738797191),(1577,213858971246598),(1578,1085496717913743495),(1579,136905574195431),(1580,136905574064281),(1581,623997044324487278765983523020),(1582,1949903),(1583,1071953480082833423),(1584,16175055023),(1585,1071983170252562637),(1586,869295344202022959),(1587,1013429227197423769),(1588,1139543211842601133),(1589,8302034753247350784207),(1590,136904768585881),(1591,1121528812057993369),(1592,123709823795354),(1593,9187564039927511089312),(1594,139104933011676),(1595,8855274888140710928435),(1596,38690238179429178918953002),(1597,16624648692778191305195530),(1599,2176950012070290743302),(1600,614089896642395531977132933272),(1601,9187491980683266064544),(1602,61479310120983581885907971940762877992),(1603,222654258888719),(1604,11142099159290017587238),(1605,1842015682263474191),(1606,73451025250240727960830086),(1607,1071985919098740875),(1608,8154397743114857177230),(1610,1612380482799722566),(1611,15053101672080754696236),(1612,136904701452441),(1613,576519582752784426),(1614,4722884455657577725994),(1615,1010267275345448851108805279782),(1616,7261399777570449922909246547361830),(1617,33853944816841031007215656),(1618,33853944816850376856051752),(1619,4612194960923368480800),(1620,8302034753246813847705),(1621,2398310943704054120463),(1622,1089973376687399081),(1624,1085497266528452713),(1628,129205167022126),(1629,130845172359183),(1632,11438053212651161788431),(1633,1139532765609566362),(1634,1071953479747289134),(1635,10402922528),(1637,927827290380312609),(1638,13208332681419029930031),(1639,160950038792278780001248165894),(1640,2914846787819471519759),(1642,1121515068699803817),(1644,1008912431685042223),(1645,1035933474257379361),(1646,19194306592),(1647,16912490593),(1648,16643792985),(1649,106394770402078995073736736),(1651,131955220553809),(1652,106115422855322),(1653,1139547059998621724),(1654,1121523314097250473),(1657,138554573062273),(1659,508942496047685664),(1661,136904701575369),(1662,4722830383871055749134),(1663,136343804387383),(1664,139104126632042),(1665,100063678832697),(1666,136351656190009),(1668,15034212526),(1669,10469466139),(1670,1089998115900416169),(1671,4722848401019082498074),(1673,1121523864390131863),(1675,1085468127255675049),(1677,216198623455870990),(1678,37782510950181813489213480),(1680,1121528812863652044),(1681,139101979648157),(1682,4464621008333423632416),(1683,8590147598),(1684,623997044287575755326783643816),(1687,9187523497083960484006),(1688,16980476061),(1689,8265069192108703334433),(1690,139104932921458),(1691,1121529914053157045),(1692,1396218700231008294),(1694,120959836307539),(1695,139102986346675),(1696,108203104088588605979025455),(1697,1396172513092231215),(1698,1396179110363324454),(1699,70375657111631),(1700,1288061931168702478),(1701,1771099123350495248398),(1702,12953321521),(1703,128655343083563),(1704,10469777441),(1705,16644055137),(1707,9297861645066738270240),(1708,1892559),(1709,8855491099955487432747),(1710,927843781712404495),(1711,8633918500243380732072),(1712,157236672815133),(1713,8191047993444910432288),(1714,12483526683),(1715,15680813396939680383024),(1716,1139544312495554741),(1717,16644243545),(1718,15033663521),(1720,1053965470992777249),(1721,102265051414560),(1722,70372703862813),(1723,1053911039865389104),(1724,28790423634),(1725,1080990361922953287),(1727,9298275991627162722397),(1729,9298239962829606887517),(1730,1134990677303369817),(1732,72846562281876172924600518),(1733,9298240005716868702286),(1734,589330187723265483283046154375),(1735,1071970524323864591),(1736,9335174031210951860392),(1737,8302034746649475285145),(1738,133603213631638),(1739,76171477058537498595442720),(1740,10470228001),(1741,9298212957725321977899),(1742,1004408831453962393),(1743,1135044011536818345),(1744,139104395731064),(1745,1121520016837697739),(1746,4722911480553876947000),(1747,12953395367),(1748,1035934029449674926),(1749,1103514962096447634),(1750,869297544702034070),(1751,14905478146905801613352),(1752,122057670385831),(1753,1139534415682732192),(1754,1080994214576505000),(1755,9335174018564420599962),(1756,131954348826798),(1757,70729798237268071574257802),(1758,15033376857),(1759,16040910894),(1760,1135030259722166361),(1761,14899863727),(1762,8781708621766947348622),(1763,1008912431685419136),(1764,128650578813027),(1765,70729798237272470224715911),(1766,842270998598467723),(1767,9335169527060629233837),(1768,1090001416851521741),(1770,1139542662824951925),(1772,105561236906039),(1773,1139544311488717007),(1774,1013431976446263496),(1775,8966171584196203159758),(1776,1139547611030438069),(1777,8781708649257020006602),(1778,16912490617),(1779,589330188461184790776138252422),(1780,10469515297),(1781,15033442429),(1782,11677589519),(1783,9187491980683265974429),(1784,16040943662),(1785,96718788444595699669467183),(1786,59822521210098784730594229708680224808),(1787,1117015866715676750),(1788,16644964481),(1790,224306882355276),(1791,563003285104230429),(1792,1135030265225158734),(1793,896344759624742151614636867626),(1795,6490960389150973569765994414932000),(1796,8855473083357954695207),(1797,4722929499351238410332),(1798,12886179873),(1799,614090803299299220424373952544),(1800,1139544862251368641),(1801,139104396075208),(1802,133603213631627),(1803,9150449853946866901047),(1804,71939572589096242903318574),(1805,28790423622),(1807,136349642858551),(1808,195614173428622344027323498511),(1809,2914878330061172637728),(1811,7969898747490334834823),(1812,1058467972115931278),(1813,9335065933272942092441),(1814,131956429406289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573632,get4 s2573632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2060408b9502e5 0x178c5368cf319b1 0x376040811d0e1e 0x5ce0ad898d172d) (w 0x6062ad82c516d2 0x37606e8095023a 0x2c6404087510e1d 0x336206ec0dd0e32)) (q (w 0x20438780dd10e2 0xdac0f88c688307 0x1c3c38c803d06a6 0x3760c180dd0102) (w 0x1c643878d530079 0x337c01e41838ab6 0x20438781830e32 0x37dc2ad8e008307))) (q (q (w 0x3740408db88383 0xbf450140dd8306 0x85e18a8940838b 0x27e210fc3f70b89) (w 0x14ec3778005163a 0x24142e24243827e 0x12c43f804c8517 0x2042f2404d8a7a)) (q (w 0x34fa159c53d1796 0x252178c291097a 0x2ed42384323936a 0x28f446c8bad0bb6) (w 0x45c1638b87052a 0x36c41624329858a 0xc3c5d584ce86a3 0x213c35f823f0b82)))) (q (q (q (w 0xb140e4825503d6 0x4d44ea435186a2 0xd0c1b74353823a 0x22c638437b86e2) (w 0x1c642378bf1010e 0x25c4165815d1476 0xf40e4853911b2 0x179412880230e1e)) (q (w 0x5762ca8ab4810f 0x3a2128c0f113a5 0x1c4c6b28c0d0c3e 0x27a408480f103fe) (w 0x21c12a803d0e32 0x1c32043c2c70e1e 0x1924165c60f12a2 0x3c40848713182a))) (q (q (w 0x1c3c16282c703aa 0x27a4043825b023e 0x1c5c387803d0e32 0x4640c0408786a2) (w 0x17a412887708303 0x9540ff81090e4a 0x6040438cf31b4e 0x6060438df9058e)) (q (w 0x2db2128cdf9010d 0x17941a8c5391b22 0x9440c087171b72 0xeb66f0811c871f) (w 0xe3c5cd83ed972a 0x17a439282510302 0x1c92043c0870e3e 0x179c39141819bd6))))) (q (q (q (q (w 0x21a1c7c72504a3 0x352438640879646 0x5245d6898687e7 0x10061b581c887eb) (w 0x1c8c223c5f10e31 0x21e0438716889f 0x21c232c9b501b9 0x2f14517885e810f)) (q (w 0x11c61628215012a 0x17d40e48bd707d9 0x1c7c5cd82b30f0e 0x21ca159c087012a) (w 0x1e6c0ff85850e6e 0x14d4532885f156a 0xf41628787170e 0x1c3c04380950bca))) (q (q (w 0x1c9c64843ed8566 0x6a46748bb50bb6 0x36b40ad8bad0292 0x2e1c42f801704b6) (w 0xb1404a87870293 0x5243c644ab810e 0x21c416284ab0bea 0x21c04a82b307da)) (q (w 0x29946cf8d288293 0x2e1c159c2c51b52 0xf43c380950802 0x21c0a48cf30e1e) (w 0x6fc663828e87db 0x2e540238255058a 0x33cc16380f107da 0x21c04a81490802)))) (q (q (q (w 0x6fe61980868293 0x26d4147cdf90391 0x279438e43ed8292 0x10c12a44ab8e4a) (w 0x69419487168087 0x5c6d682c50352 0x10c0a481bf136a 0x2122194c08707da)) (q (w 0xca442b871713d2 0x21c0a481bf136a 0x212c5e18bf0837f 0x8845f2885704ae) (w 0x5241f68043037e 0x7046b14149810e 0x25e45f88a8d0f0e 0x3c42f1852f1692))) (q (q (w 0x11c12b8be7058e 0x10c42583d90ab6 0x6fe04381491632 0x6fc2f2846b0129) (w 0x2c6402182c71096 0x3120dfc0870292 0x2f9c12b81bf1686 0x156c0218b19008e)) (q (w 0x13ba023c149010e 0x22fc5b885110816 0xa44149804b10c6 0x29c4463848b14aa) (w 0x704200852f136e 0x11c0e48149010e 0x11c12881c8818b 0x5240628bc90e4a)))))) (q (q (q (q (q (w 0x11c4638d5e808f 0x218c0a480871632 0xe3c0e440478292 0x21c1918046818b) (w 0x26dc6308da8808f 0x524023822108ca 0x28d47134047810e 0x5262668970810f)) (q (w 0x28820dfc43d14f5 0x70654d8935077e 0x2df2128c11b113d 0x1492191c2d71132) (w 0x1c62194ca6b04a2 0x18c45b43bf886a 0x10061f0845c87db 0xf1623a83c50fcd))) (q (q (w 0x3422232c52f1b11 0x356a235c45317fe 0x37401444cd83be 0x138e29b8c1089a7) (w 0xa2273c5950af9 0x17ac58442eb85d6 0x146e29e8ae889db 0x2902290c43d1535)) (q (w 0x17dc60e45298bda 0x15662298db28aaf 0x17f22b8c5f513d9 0xd3c6e845ab8be2) (w 0x16e622b899c869f 0x1422dec5f50ee5 0x2d6c05a40518a7a 0x17262f48670816b)))) (q (q (q (w 0x323a2e9c0091855 0x11402645fd8a6a 0x5262628148809b 0x25721f8c5e907e1) (w 0x17dc350461f8bd6 0xf2e01483ca8bef 0x22c22a3c5f90a8d 0x17c45d745f98bf2)) (q (w 0x17ce2f98a268be3 0x190615a80290581 0x14e412d8d13094d 0x1296263813b094a) (w 0x1422d5c5af0b55 0x17bc6d2405188ae 0x179e2f38e0a8bdf 0x1322f6c5ed0d61))) (q (q (w 0x17d45bf404d800a 0x1a862968a2a8ce3 0x21b2043c09b010d 0xcc07646b188a6) (w 0x23441e946b38c2e 0x1bee25786568dab 0x373207dc3e101f5 0x34c04b4727819a)) (q (w 0x34e6ed8472812f 0x9323a8c31f15bd 0x75462f47739976 0x1eb61538b028f4b) (w 0x17623d9c10908e9 0x11c1aa84350382 0xd7618a835c8383 0x111c0e480811b8d))))) (q (q (q (q (w 0x10d46f247e58e46 0x1c8c3f284530392 0x1f9422980c48393 0x1f94229828e818b) (w 0x1f942298a36851f 0x1fa654d89348fcf 0x31414787e70381 0x1cc20e0c7e508a6)) (q (w 0x1c8c5c483d105be 0x1a407686210d36 0x31841b1870f07b2 0x1fa41cd81c11bbe) (w 0x42c14789b70fce 0x314023835501e2 0xb1c0e487e508a6 0x1a46e2870e818b))) (q (q (w 0xefc2ed41c180b6 0x1a745ca82c51b6a 0x4720e4c5f5022e 0xf6455085c51112) (w 0xa3e06280f110f6 0x2f9c0ad89fb03ed 0x31402182c51b5a 0x4640b980c486c7)) (q (w 0x11c16f828e82e7 0x56c0e381f6851f 0x31402182c50bca 0x1f962fa8718877f) (w 0x72434e828f058d 0x4d609a870e8393 0x1c6c147cb690189 0xefc147436386c6)))) (q (q (q (w 0xd8c43b84d30f2a 0xe421b1c11d0bea 0x16845218b57098a 0xd8e06283630232) (w 0x1a720b9c28f02e5 0x6ea0e4c1c906c6 0x47c05b828f9026 0x3c40628043052a)) (q (w 0xd8c4468b9686c7 0x36d40ea81a51696 0x46c5ca82c50e1e 0x72448080f1022e) (w 0x6962f48725018a 0x7260238b951bd9 0x34fa1b1c1730589 0x2a845ab8bff08de))) (q (q (w 0xd8c450811d0e1e 0x1c64062804706aa 0x17d416387250392 0x2fc423843638bd2) (w 0x4740448a5f1542 0x56c6d68a5517ce 0x10c39282c50392 0x3142f481a506c6)) (q (w 0x36d45a540898e3e 0x45c5ca8b97058a 0x69606280430236 0x86452d853b0da1) (w 0xd5408c8aa116ae 0x31412d8255008e 0x4246ba870c8393 0x1c4c04482c701e2))))))) (q (q (q (q (q (q (w 0x3c4044889286c7 0x10c09f870f1142 0xd5416380c506c6 0x30cc1594391808e) (w 0xace1c88363018a 0x2d5c08e8b9516d9 0xd8e062898d02e6 0x4741c8c1a9178d)) (q (w 0x10c5af815b0b42 0x31415982c506c6 0x179425085c4877f 0x36d42ed846708de) (w 0x10c163815b027e 0x119e1df82b3018a 0x2241aa88a11081 0x47c023870f03aa))) (q (q (w 0x12840d281f68943 0x696159846702e6 0x16840e48327145d 0x2e5409f82c7023a) (w 0x3142338173034a 0x69616283bf0566 0x2045cd81c90239 0x5cc0d28b95027e)) (q (w 0x2246e382c506c6 0x22bc0794081834a 0x2542f281c708e2 0x314021815b034a) (w 0x50c0058081058a 0x71c23888af011a 0x56c0d280950bca 0x20416280c50086)))) (q (q (q (w 0x3cc3e2853e81e7 0xa545ef81a90bb6 0x71c23888af023a 0x10c04a815b0bca) (w 0x11c1aa82c50102 0x1c62040c1a5018a 0x242c3ef4095834a 0x339c38e80c513ca)) (q (w 0x22404a804706aa 0x2e6c04087250e3e 0x22404a803d0e1e 0x11e61481a501ba) (w 0x314023855b0e49 0x1c642f5803c8103 0x60c630403d8102 0xf6023803d0e1e))) (q (q (w 0x1c3c06282eb18c9 0x11c01e82c703de 0x118c385403d858a 0x1cdc54040478e32) (w 0x127a040c7950f36 0x9d43ba40898b2e 0x5f40e940958e56 0x178c55940c59186)) (q (w 0x3162f180c481bb 0x3ce003800900e5 0x9340b9c2310425 0x38c6164183849e) (w 0x1f1c56140e381e2 0x69643887990f3a 0x1ed20e3ce170ea9 0x7263b0878104ce))))) (q (q (q (q (w 0x2782109cb3d0239 0x99c294423184be 0xc9e034878c8567 0xd8e39d894b0f6d) (w 0x362a1dfc53d0e1d 0x118e2a7854b06fa 0x119e20d8b21083d 0x11c647489451ad9)) (q (w 0x127e2778b0109ed 0x386a250c32d1505 0x2a269c65b05b2 0x1e3229dc92f0fe2) (w 0xdf43bc45e99af6 0xdf43b845f58f02 0x16644bf801a8cb7 0xac04b80b28037))) (q (q (w 0x325204bc0870136 0xce431e469d895a 0x1b4647a87c88c7b 0x117423083791871) (w 0xa1401c817686f3 0x7b45454177850e 0x1f16064845a8f37 0x37723f3c3411031)) (q (w 0x10a438b47e9828e 0x1c823f8c7110e36 0x11fc4ba47f59696 0xa7c3bc480385be) (w 0xf438848138e82 0x16c5d1870e902b 0x183c2f18893158e 0x37e43fd48198ff2)))) (q (q (q (w 0x28a2417c0f1104f 0x2fb4239483385c2 0x148c2298a79120a 0x23d46b385e09083) (w 0x2ddc1b286990e2a 0x148c01e8029082a 0x147c0d484f9147e 0x69c148866d052a)) (q (w 0x237423983730bb6 0x114c08d85d91082 0x148e0ef854c8353 0x2f1a0d4c4350351) (w 0x6a60d48bdf034e 0x109234cc0f90e15 0x210622f87cf07be 0x98c56a8c890c05))) (q (q (w 0xcfc26c484b84be 0x54424b4337866e 0x14d45b5484f82b2 0x2dd41a5894290a7) (w 0xb5c464856290af 0x19bc12386b48ac7 0x5c4309840f162a 0x17ac380485f8542)) (q (w 0x1dbc23f876c8e03 0x1d7e5a6875e90cf 0x21a62f181cd1a11 0x34a436c1710fdd) (w 0x14cc4b040d388a6 0x21ee037870e90e7 0xf0a43ec98d0589 0x16541908855120a)))))) (q (q (q (q (q (w 0xb60b1802c8643 0x3e40b1cb9f0e15 0x10dc4bb43c38e2a 0x2e0c16b48879c1a) (w 0x2ecc0e8488995ca 0xf438a488d8a62 0x226601e8102912b 0x260a452c06f15cd)) (q (w 0x9d433948a98a72 0x1cc43d387950ce7 0x1ccc33987969163 0x2e2c4588c9d0f5e) (w 0xdcc1c68315100e 0x26c0128bbb06e2 0x46410a81fd04a6 0x5ec0b3803d0052))) (q (q (w 0x1bc0e881d5143a 0x229424688a90a7a 0x19ce09e804310b2 0x119c607828d12f5) (w 0x2874037845710b2 0x13ec3d448b1827a 0x2fec38e84dd193a 0x10c0b3803d0052)) (q (w 0x1784363848d1152 0x19cc08e81ed0e3e 0x28740bd803d0052 0x229429e806f03a2) (w 0xc54390813d10b2 0x19ce22b88591162 0xcec0d18afd0635 0x4cc1578744914b)))) (q (q (q (w 0x54445284db08fe 0x192c0dc8b15006e 0x8dc2f086c70c5e 0x22dc427871a9163) (w 0xa440ff85730742 0x1af4458816709ae 0x8dc4ac86df0bc2 0x37a439087c9137e)) (q (w 0xa441d0861489af 0x32744278167116e 0x1b7c2f086bd08fe 0x1c8438d861592b2) (w 0x135c3e489bf046e 0x1c8226bc0c91bd2 0x6440cb81330c2a 0x1f2411b829502ce))) (q (q (w 0x192c3878245137e 0x185601e80290c5e 0x10dc20c80a701c1 0x185407889771c1a) (w 0x91426b8467062a 0x1234454800d0052 0xf444a86730e1e 0x29e1aa845710b2)) (q (w 0x2dc0648de90ff5 0x125a26bc45708ce 0x13640d884f9134a 0x11fc26b8315193a) (w 0x23cc48e87210e36 0x1b1c35e80a703aa 0x1c3c24688a90bc2 0xf401488950ce6))))) (q (q (q (q (w 0x29e38e835510b2 0x119c0648de917e5 0xf405384570656 0x96a053c859112a) (w 0xda401281b19206 0x185629e8c4e89af 0x29e0038005014d 0x6c2339c1d5137d)) (q (w 0x26fa0d8c4d7003a 0xbc46744d791ea 0x4f400280a71186 0x2ca017c53d00de) (w 0x1144188808701b2 0x21e51a809b05ae 0x2fb42e183cd05ad 0xfd41bd8a350162))) (q (q (w 0x7c0178d090136 0x6401381390286 0xd2c0d6401f987a 0x2fb416b81f9069a) (w 0x14d40ca852f007a 0xc7c0d84027800a 0x4744c88597004e 0x14bc5af823f06a2)) (q (w 0x7c04d82570286 0x34240538c3d0272 0x21c20c4027805e 0x28d416b85c5012e) (w 0xd444c88597004e 0x95c5af8b8d047e 0x50c09c801f0a5e 0x1c04d8d09187a)))) (q (q (q (w 0x259a00fc02f014e 0x1b4c018808307c6 0x331c20c84210c26 0x12b45c6823f06a2) (w 0xf401485c50b86 0x178c38780a7112a 0x7c44c852f0a6a 0x9e29c802f12e2)) (q (w 0x1dac3cc8ca70f3d 0x2e3466384188063 0x2ca2041c30f0b82 0x20a043c3fd10de) (w 0xd4401889330842 0x21c18785c1047e 0xa44b8802707b2 0x1c3c0538895007a))) (q (q (w 0x14bc29c85e3005e 0x1dc2013c01f1132 0x19d40ef81790a52 0x20e014862f137e) (w 0x21e01e802909ad 0x25e6538d85139d 0x25c6ad846d0f6d 0x45404f82ce812f)) (q (w 0x259c27d84230562 0x77c67b85bd04da 0x1cac3bb876f0fa6 0x1b4c04b87710eda) (w 0x2b8404186130062 0x4e412a8b9703fe 0x12240138119029a 0x14d429c852f1132)))))))) (q (q (q (q (q (q (q (w 0x225401e80290bc6 0x7c017870f014e 0x20e0538712804f 0x25e3018c5301d1) (w 0x2b641388cf7053a 0xf4014872f0f32 0xdcc03a40d9801a 0x1d601e80290fbe)) (q (w 0x1fec2de8acf1bf9 0x1d2057c613015e 0xa415b80af176a 0x7c44a800d007a) (w 0x2b6404b4027804e 0x1f2439a81db03ae 0x9c317867519ee 0x20c22b808701b2))) (q (q (w 0x183c00f8895001a 0x19d4017870f00aa 0x3601e80290c5e 0x9e0ea861511e9) (w 0x11542398da30361 0x165c2d1818480eb 0x241416b84e10b86 0xb02041c3850712)) (q (w 0x10d421b88811bd2 0x18bc33a808300ea 0xf40148d59112a 0x1bc47a4075814e) (w 0x9e44a8075004e 0x23c41c58c6318b5 0x9c2978c55028e 0x2b8458840279ab2)))) (q (q (q (w 0x21e400e81f504b2 0xba426488e314d2 0x1c54b82d70ac6 0x7c01780a7007a) (w 0xcac24484b1004e 0x3564297845712d2 0x74460406f8872 0x2a5426583f504b6)) (q (w 0x35644b4832b00de 0xbe01784570a5e 0x11a037c8fb0e31 0xbc1b9801f1132) (w 0xbe013803d0052 0x3601780270019 0x9c006801f1131 0x7e29e8c50801b))) (q (q (w 0xc4a013c0051b95 0x286a015c2e90056 0x13ca017c53508ae 0x11e29a832f150e) (w 0x1d6002806d182d 0x4f40bd81e9124d 0x21e01e8e0c8107 0x172a04bce151101)) (q (w 0x19fc2c587d5076a 0x1bdc33782bd1372 0x1b4c2a584b90c26 0x16cc32640af8c26) (w 0xf4a06cc26f04e6 0x2d45de413987b2 0x11dc6338474827b 0x1fbc64386b682f3))))) (q (q (q (q (w 0x120a0cac171100a 0x4543188c870dfe 0x6540ec81dd0c06 0x1e720cac171185e) (w 0x6c63ad872f0cae 0x15a40fac6e90b1d 0x2cac26d846d13c2 0x184460d86c709f6)) (q (w 0x7e615086f90c5e 0x152a0fac9e103e9 0x11b40fc85691332 0x1b1c3068b2b09b6) (w 0xee431786111836 0x17b419e82a10df2 0xbf44e141f989f6 0x152c131833d03f2))) (q (q (w 0x306c30686b5138e 0x1be41dc862f0cea 0x7e627d85ed0542 0x150c2a28c4b0cf9) (w 0x62429b813c84b3 0x10cc41186f0827b 0x256a138c45318e6 0x1b1c54742c18bfa)) (q (w 0x2f72187c5e11126 0xbc444f43118882 0xbc601e818916a6 0x92a189c33f0fd9) (w 0x18bc32e87fb04fe 0x8c00e87ea865f 0x9ae135824c867b 0x5e219fc37d1bfd)))) (q (q (q (w 0x11e21a6c4550216 0x384a181c4550606 0x130425143519886 0x8e443a437b90c2) (w 0xe164f089b90df2 0x20aa1c5c4c10c55 0x67c17d83e90476 0x1f2c15f88ab0b6e)) (q (w 0x67e309866f0e06 0x1fec43a827f0ced 0x364a11dc2b50052 0xf9c2f9427f8216) (w 0x14cc64642fb84ea 0x106c18a893e879b 0xf9e66184410736 0x136c1fac1670529))) (q (q (w 0xe7c2b943fd89f6 0x1b2c2fd867b040e 0x150c28785910d92 0xdc00881a102ae) (w 0x26cc0de8b1505f2 0x178435e862f0c96 0x326c19d89590dbe 0x1acc074403788fe)) (q (w 0x81e2c386f882af 0x264a17cc44b08e9 0x21cc390439f8542 0x132e0b88c788973) (w 0x82c10082090329 0x1784265864b0d8e 0x273458941958c5e 0x180a26bc20b12ca)))))) (q (q (q (q (q (w 0xb4464044e1846e 0x15e42ec45698a4a 0x16745a8458b8812 0x7ac0f3811d15de) (w 0x28ba2c7c2c503de 0x2b8c178848b080a 0x7bc2c785d9169e 0x7bc41782c685e3)) (q (w 0x8fc14980b70b42 0xb140f5811d05e2 0x7ac0bd825083d7 0x1c7a0f5c03d0b1e) (w 0x22f412841ef8fca 0x165441342f1807a 0x22f414a80b71c22 0x36d4162440585e2))) (q (q (w 0x168e08b85db0b1f 0x101616380f10809 0x168c20284bd14ed 0xbc40f588bd0522) (w 0x2cdc43e42f19632 0x156c1788595169e 0x1c640f78932880b 0x156c2e283d908de)) (q (w 0x47416281610842 0x168e16380f105e2 0x4642c745b38b42 0x16cc2eb81eb0b46) (w 0x114c08741198ab6 0x21242748a150192 0x167c2ed81eb0526 0xf444f82c70bb2)))) (q (q (q (w 0xbc408c8a45080a 0x31ac4508d1a89d3 0x43c229870f120a 0x64428b805901ca) (w 0x23941468009010a 0x59c07881d509d2 0x167c44f82c7058a 0x4642ec85db148a)) (q (w 0xbc40f5803d080a 0x301c37d871a80b3 0x1c7c38587231bf2 0x7ac3878711007a) (w 0x34e2042c03d00b2 0x1ff431081670c16 0x932072c12901da 0x14bc70f836f09a6))) (q (q (w 0x16c6b58ba11142 0x205438d812901ca 0x3c4042845300b2 0x39616381eb0e1e) (w 0x1e543cc84af0361 0x43e438879d0fb2 0x21408cc52f18b9 0x222c35740858e2e)) (q (w 0xb7c28941b18e1e 0x1c3c07880850362 0x39402c8b8b058e 0x8fc5a7408583d6) (w 0x2b2072c8490b52 0x26da0d8c05903d6 0x6c604281b108a6 0x3942cd8569178d))))) (q (q (q (q (w 0x6c402c82f1169e 0x21451781eb08a6 0x14377408588a6 0x7ac04280ac81cb) (w 0xa3a02cc2c700b2 0x51460588e31142 0x2a740ad811d03ee 0x75401e870f023e)) (q (w 0xb1c6ce80f1058a 0x2dc02c81eb05e2 0xb1c6ce85e4810b 0x1fc2056c05903d6) (w 0x14cc29a8e2d1142 0x298429241458e1e 0x1f645864145828a 0x3a450886210eb6))) (q (q (w 0x28c00e8c9106e6 0x1f620d8c421016e 0x20dc35481bb08ba 0x16c07586230c3a) (w 0x2c41ec87bf1922 0x129c27a853f0362 0x108406b84bd0aee 0x1c3c0a285db0bae)) (q (w 0x2dc6ce80f103aa 0x57c0b080ad010a 0x162c0ff808d03ee 0x227c20288710522) (w 0xb140f58abd007a 0x16417882c70216 0x1c64670883e810b 0x21416c82c701e2)))) (q (q (q (w 0x42c01e889f080a 0x7ac1638abd016e 0x352a042c059058a 0x12c61185351142) (w 0x7ac387808502ce 0xb1c07882c503aa 0x2532042c0ad016e 0x155408e8849051a)) (q (w 0x2b404281f30a56 0x2160f582f1058a 0x228429c8c070cb1 0x179401e87111a36) (w 0xa540b381d50e1e 0x3674042829303fe 0x16416282c701e2 0x80c45b405983d6))) (q (q (w 0x1640144085841a 0x1c740b887130c8e 0x1e542f587a8815b 0x1c8c085844681af) (w 0x1884305824b1c3e 0x156c0ff80b701d2 0x3c40148291052a 0x2b46a78181028b)) (q (w 0xe3a0afc1671202 0x5140af81b185d6 0x2b448081671a9e 0x2b440a8028815b) (w 0x5162ad8180815b 0xf43ad85eb0ec9 0x2c34322415f8052 0x35c0af87ef0252))))))) (q (q (q (q (q (q (w 0xdac08e823f18ae 0x7c40f981d503fe 0x368401440d78052 0x35e05680d7088e) (w 0x7cc0f88a071252 0x35e06b81b10052 0x2af4114415f8c8e 0x37e4014803d02ba)) (q (w 0x1640af80d7035e 0x113a06bc15f0052 0xb14014415d8ab6 0x31c206bc0d702bf) (w 0xe341b641eb886a 0x6c40c042298a5e 0xa362c187208363 0xa3e38b84531645))) (q (q (w 0x576014815d0361 0x268c0af428f851e 0x24a2178c029154e 0x4740d8815d0b3a) (w 0xbc60d882f10a3e 0x47449485a50d61 0xd540d8851f0a3a 0xbc6178815d051e)) (q (w 0xbc40d88bc702b9 0x6f441286488363 0x208401442f181e2 0x57610e815c86d7) (w 0xa4178803d180d 0xa3c03481b106d6 0x14b40ae41b1815a 0x30a4076415d8362)))) (q (q (q (w 0x6e4324860f0052 0x2b60af80ad03aa 0x191a0d8c15d1bf1 0x2444142428f82ba) (w 0x11f42b5828c85e3 0x1274527436b8736 0x301c0de440590ca 0x176c0df8524888f)) (q (w 0x228420285c508de 0xb1c162828f02c2 0xa4056815d01ae 0xeb432340ad8362) (w 0x2b605681b102ba 0x2b4323839102bd 0x8740ae81ef02ba 0xa2a056c15d03de))) (q (q (w 0x145c16281f702c2 0x6bc01485db0a32 0xe4448d40d7815a 0x35c23782c50b8a) (w 0x24041758647035e 0x81414340d78052 0x35c1c7415d8546 0x2b41a88df882bf)) (q (w 0x2f2405641b181ae 0xe6c6bc41f782be 0x6bc0fb8abc8517 0x37e20d8c15f0362) (w 0x7c41a841f781ae 0x2b401481f7023a 0x35e06b838f0362 0xd420d8c1d91221))))) (q (q (q (q (w 0x35c0af81f703e6 0x7bc056c0ad0052 0x113c01480ad028a 0x87422740ad815a) (w 0x35c2988df881af 0xeb206bc0ad0e1e 0x35c2ad81e717ae 0xb1401480ad0e1e)) (q (w 0x2f2c38741458052 0x175c3f28d0082bf 0x35c26a85a11252 0xa45eb811d028a) (w 0x15a0f7c0ad0e1e 0x13cc2ed80db068a 0x5fc28c81ad1022 0x14dc0f7884303ce))) (q (q (w 0xa4056870f028a 0x60202bc6470053 0x35c014805705d6 0x1dfc10387808053) (w 0x37a43e440578f0a 0xa43b887810ffe 0x35e6658778815b 0x1712000c0011065)) (q (w 0x2b2438740db9746 0x5fe0148624828b 0x25da0c0c5e31109 0x79e22c81ad88e2) (w 0x1aba0f7c0291be5 0xa444941f38052 0x876163871483ef 0x554105825f02ed)))) (q (q (q (w 0x6e243801a851f 0x1c8210cc2190e41 0x167439042a38b32 0xd162be872085d7) (w 0x1c821c7c5810e41 0x20343904391890e 0x10162b3848c875b 0x1c82227c5770e41)) (q (w 0x15d4390446f8af6 0xb0e01482c2890f 0x8aa15ec0290579 0xa4230422b8ace) (w 0x1176014845c88c3 0x16d2246c5950e41 0xa42db449d8052 0xe961d28720894f))) (q (q (w 0x1c821d5c5670755 0x15e439043a98752 0x134e014854c897b 0x1522274c0290aa1) (w 0xa42e544f38052 0x144e014854a89eb 0x117a28cc0290b99 0xa42e7445f8052)) (q (w 0x88611087208a6f 0x1c822a4c5970e41 0xa415f42238446 0x152e014854e857f) (w 0x122a2a6c56711c1 0xa4499448b8ace 0x154649687208a9f 0x1c822aac9250e41)))))) (q (q (q (q (q (w 0xa433b455b8b5a 0x15ae01487068ad3 0x1c82221c4430e41 0xa437945758f9a) (w 0x15e601486128aef 0x18ba2bdc0290fa9 0xa4381457d8052 0x160e01489588b03)) (q (w 0x17822c5c0290ff1 0x248c390458f8052 0x165e01487fa8b2b 0x28822ccc0290ba1) (w 0x159c50a459b8ace 0x167e53387208b3b 0x1c822d1ca5d0e41 0x159c4c745a59522))) (q (q (w 0x16ce2b389b08b5b 0x1f7a061c0c30e41 0x2bc439045b58052 0x172e01487e08b6f) (w 0x2922112c2250e41 0x219439045cd8052 0x17460148a188b9f 0x169a2f0c0290fb5)) (q (w 0x159c5e845a78ace 0x17f65f287208bd7 0x2432309c0290cad 0x159c2d446158ace) (w 0x18760148c1e8b53 0x103a310c567120d 0xa43e4440f8052 0x18ae63a87208c4b)))) (q (q (q (w 0x1c82317c8550e41 0xa41db463192fe 0x19162b3868c876f 0x1c82089c0290225) (w 0xa464e464792aa 0x19360148b148c93 0x228a32bc02919f9 0xa467146598052)) (q (w 0x19f62b3889e8cef 0x1c82346c02912c5 0x159c0c246af9ad2 0x1ace2b38a70830b) (w 0x32b235ac5671661 0x365439046b78ace 0x1bce0148bd28d97 0x63a37dc9790e41))) (q (q (w 0xa4356418f8ace 0xd3e2b3834e8d5b 0x373a381c0291751 0x159c68647078ace) (w 0x16e62b385b88f93 0x1c8237fc0290dfd 0xa470347cb9bbe 0x1e3e2b3878e8f9b)) (q (w 0x1c823e9c567168d 0x159c50f47d5922a 0x1ac62b386b08fb3 0x5ba3edc029137d) (w 0x139c390416f8052 0x1f7e435872089cf 0x351a3f0c56711c9 0xa464d47e58052))))) (q (q (q (q (w 0x1fc64e887208fdb 0x358a200c0290801 0x159c19447f98052 0x1fee0148d268653) (w 0x1c823fec8590e41 0x59439048059a6e 0x34e069872082cb 0xf120dfc567037d)) (q (w 0x159c04043c58ace 0xa46ab40818052 0x20460148b12901b 0x1c823d6c0290f59) (w 0x159c12840898112 0x2086549872084a3 0x253a233c56708cd 0x2a9439048238052))) (q (q (w 0x1b4601486d0904b 0x2062413c02910e9 0xa41e348198052 0xde60148378878f) (w 0x118a417c0291081 0xa433944638052 0x25e04b87208ce7 0x343a190c3210e41)) (q (w 0x222439048338052 0x21060148bf4907f 0x148a0fcc02903f1 0xa405745238052) (w 0x159e2b38daa815f 0x217a421cddb0e41 0xa40fa48498052 0xc3e014830e83eb)))) (q (q (q (w 0xe12197c029065d 0xa40cf43858052 0x20260148808833f 0xda1e6c3cd0e41) (w 0xa41cf40378052 0x132e01484ca873f 0x135a0cac0290329 0xa46b944d78052)) (q (w 0x6e00d87208053 0x11d2390cd050e29 0x1ffc3b8485588a6 0xc6018877a8fff) (w 0x1bda112c2250c85 0x99441346438af2 0x163c23f8c4690b3 0x21863c4878b10bf))) (q (q (w 0x1db2432c2a10a31 0x26ca435c76f0b96 0x714289486f895e 0x16c45641c589a6) (w 0x1db46a0875490e3 0x35043ab48738ede 0x21e6372859290eb 0x21d63be88750efd)) (q (w 0xf1a43ec20b0ad1 0xeec2ce48858416 0x7fc1c74889882a 0x5961c881649117) (w 0x4246f78aaf0889 0x784108410988aa 0xd2e1a585da8423 0x2f72222c4531c56))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c2894893864a 0xe042d885989133 0x1bdc2f087010a9e 0x56468e47018af2) (w 0x144c38084d305fa 0x1b4c31287db0b7a 0x376407d42fd8af2 0x16143918719185a)) (q (w 0x108428f81f10bae 0x126207dc4350882 0x1bf435d83731962 0x4a421082df0b02) (w 0x147c4fa85310e1e 0x34cc2a741f1908a 0x4042a745d787c2 0x175c0f887450efa))) (q (q (w 0x1c8c58c871907c2 0x3ec4fa852f0a5a 0x10d422084210a3e 0x1fd428f85db108a) (w 0x28e442240fb8a3e 0x1dec13286728203 0x28d422e85650e5e 0x10f408083d90f7e)) (q (w 0x108421a88450992 0x1acc2bc86a90a3e 0x110421a8c2d01f6 0x147c2ed80fb0d66) (w 0x1c6207dc0fb0b4e 0x2efc38a41018bc2 0xb601680b083e3 0x1b943618df50b25)))) (q (q (q (w 0x97c131862d0c12 0x169e0ed8ca08a3f 0x45c298817b0399 0x73626287de82f7) (w 0x3832262c81d0b15 0x161444545d79852 0x1bbc0c584048ce7 0x215c16b418b8016)) (q (w 0x2d144a1839507f6 0xfee13382be872b 0xaf62be86750579 0x1e1202bc0570f05) (w 0x23da361c88111fe 0x13ec42f46438c86 0x1bbe1b984f28dcb 0x151a37ec3d90939))) (q (q (w 0x36622a3c26707c2 0x1ff2380ce0d04fe 0x1a6438a45b98b72 0x1dc4420876690af) (w 0x171425e81489117 0x35ac1e941498b86 0x27400685810d36 0x2765aa808b0736)) (q (w 0x115c44fc43702f1 0xf404389771147 0x1bcc01848ab81e2 0x1c3c01e85e50a72) (w 0x146c0a440318a36 0x10dc220803107f2 0xa406384a10836 0x262c45583a508ca))))) (q (q (q (q (w 0x27422b832d0b72 0x165c05b841a8063 0xeac1de814988ae 0xcb44c588ab0062) (w 0x15da018c08b013a 0xc416c809d8736 0x2dc07885968063 0x20b46338a6310aa)) (q (w 0xe2622b83650712 0xda4203831f1951 0x115c03b8c5d0712 0x22c051801d004a) (w 0x46c11543898062 0x101e14a82930322 0x1eec3928d770e3d 0x37043dc451b8e1e))) (q (q (w 0xcc05d806a8b73 0x162c34f86d49157 0x1b0c44087668dab 0x3861de80e08d87) (w 0x3c41c482c712ed 0x22b620481489103 0x22c608284410a35 0x114445ec0590051)) (q (w 0x106c16888b10222 0xd9436c88ad14c6 0x14f4297845706e6 0xf8437b85988db3) (w 0x187c2bc84fb0856 0x1c3438e837f0e4a 0x22f438c871f0956 0xb5c179802b095a)))) (q (q (q (w 0x101c01442f3874a 0xbce002811105e6 0x1c8c27d862f0e49 0xf8438f85130e3a) (w 0x12b42bc87f90da6 0x115c1d282d70056 0xae38787190f76 0x170c1bfcce10ff1)) (q (w 0x41438c802b0a9a 0xda4209831f05e6 0x115c03b80ab0db2 0x28c00e8025119e) (w 0x14f429783890116 0x2ae440803118ba 0x101c07081f11139 0x170c20986110e22))) (q (q (w 0xef42ec81490afa 0xeac2a683bb0782 0x1fe2070c70f0f76 0x104c1b2802b07b2) (w 0x14bc29e871908ae 0x146c3ef86d48057 0xda41b983990616 0x233c1cd82d70056)) (q (w 0xae1d2852f0a7a 0xc7c1b483490291 0x233c00280e10056 0x2ac163852f0a7a) (w 0x1dc1c48c5d1102 0x22c051801d004a 0x99c11d401d8062 0x1c740ca8724804b)))))) (q (q (q (q (q (w 0x1b42015c71f0e26 0x40203bcb85164e 0x1c3a045c57716ce 0x27041d140ab8396) (w 0x1f942bb83af00fa 0x165c019806505be 0xee461b40e183ee 0x1be432188270c4a)) (q (w 0x4165f380428203 0x18ea0a4c6bb0b01 0x115406a41f18336 0xbce14f870881ab) (w 0x189c16187a501d9 0x2e7c1cb43658cea 0x245c418844508ee 0xe6622584530713))) (q (q (w 0x18621d1ccfb05ad 0xec05f831b0d16 0x2fe42f87ed0676 0x11ea060c5fd0181) (w 0x378c01743ab886e 0xbe29a83770656 0x33a1bbc37508bd 0x122a047c41b011e)) (q (w 0x1fac0058b530282 0xee669f822a819f 0x93c126803302e5 0x189c32e80e901da) (w 0x36e02d80da82e7 0x12a21ddc8190b89 0x131c2f1813b1a5e 0xef616c856a8277)))) (q (q (q (w 0x182c704824d0ec1 0x13d2203c5811082 0x76c2c844138d56 0x2102215c1a103be) (w 0x17ea222c78d160e 0x5ca030c06700c2 0x15f43ed8063036a 0xbdc24e406783ee)) (q (w 0x1eda255c4b5092a 0x1c442a582631a3a 0x1f6c31285c5095a 0x183422c8e2d0bc2) (w 0x38438d44b58b1e 0x146e2a483a289eb 0xa22a6c0b90b2d 0x15f22ccc4531ada))) (q (q (w 0x1bec00545fd8c4e 0x187e6048c408c33 0x196430781b31a91 0x1d243b8858b015a) (w 0x2b63c08de90ffe 0x190415f81550511 0x16d2144c6750c22 0x181231dc56b06b2)) (q (w 0x92c1278c25025a 0x3d649080f48c87 0x20dc45c8cab0c99 0x11fc3d5468b8b1e) (w 0xb7c4fe85e08d57 0x18e46fe813106ea 0x19431d86050c0e 0x7cc2cb81f7017a))))) (q (q (q (q (w 0x15aa302c58b0d22 0x41c44f463987b2 0x152441c83968da3 0x316423c891317da) (w 0x15f236ac10b07ee 0x1d843878e091556 0x30606087d48db3 0x15a2384c35701d5)) (q (w 0x245a339c57b0ce6 0x115c71447a588a6 0x206622a8c6a8fd7 0xe2a0bcc45502f1) (w 0x14f445d438b8a5a 0xdee296837a9063 0x1fa2296c5410be1 0xb641eb45f188ae))) (q (q (w 0xe6c196853906e2 0x115c2c0869b008a 0xaa43618cf686e3 0x95c0ff8b8d0bb2) (w 0x160c3338371155a 0x11401887fd0e3e 0xf40638e0d0812 0x13622b804d0e1e)) (q (w 0x114026852f0459 0x1361d2832d08ae 0x199c1e88dbd1139 0x1c3c2c085830d36) (w 0x271417384a10de2 0x106c3fe864715ea 0xb644648a870736 0x115c20f83a508ca)))) (q (q (q (w 0xcb42978b0b00da 0x1c4c2fe8d48845b 0x6e2154ce0d0e1a 0x1c621b8c6410502) (w 0x14bc0ea85630e06 0x192c1b880ea87a3 0x1542be860f0cea 0x1286389803d00ab)) (q (w 0x1c5438787fd07a2 0x12c4154843712ee 0x2c2c02d806d045a 0x1ff401e852f1192) (w 0xcb420d841f074a 0x10dc403422d88ae 0x2d7c12d43d19c1a 0x95c5c687190de6))) (q (q (w 0x8b40188b0b0a72 0x115c3fe832d083e 0x1c3c3fe84a08063 0xc402d806d11ea) (w 0x106c44a83d1045a 0xc601e8457065a 0x1da036c05b0551 0xf41e88b0b0a7a)) (q (w 0x1bc420f83a51072 0x10d444a8437012e 0x115c196841b0062 0x106c018843700da) (w 0x115c3fe803d065a 0x320c10f810c8063 0x10d4648855b060a 0x31c5bc803d1072))))))) (q (q (q (q (q (q (w 0xb4c16887fd0012 0xcb43e085390912 0x13402287eb08ae 0xf1c3b5406d8062) (w 0x114427386f30f2e 0x1c3c14681ff00da 0x14bc29c853d0912 0xb4416987eb0f82)) (q (w 0x2de402280b7065a 0xc40268009018e 0x1dba036c4570ffa 0x1d9c3b887770b92) (w 0x1e142ab87b680ef 0x199433786f70a6e 0x16140ff8077050e 0x14bc3878345051a))) (q (q (w 0x11c4a980510912 0x10405b8a610692 0x245bc84211c1a 0xcb403688db0d86) (w 0x115c3fe803d009a 0x1222020c031018e 0x10416b859513d2 0x240638b7900da)) (q (w 0x115c3fe8031009a 0x117c2fb877a8083 0x19a4332881d0cde 0x2dc38f8077050e) (w 0x1b0c37884211c1a 0x1c3c323803d11b6 0x7fc1b9804b10fe 0xd2416b83c9071e)))) (q (q (q (w 0x114020853906da 0x31c5bc806d065a 0x13422b87fd0012 0x20243b540478062) (w 0x26146cb871d078e 0xf241c781ff008e 0xdcc3df834905ae 0x191c43f836d0e1e)) (q (w 0x236c37880410a72 0x1345bc8e0d00da 0x2dc02580c7008a 0x2422b87fd0062) (w 0x3832018c03d065a 0x1c7a020c9770786 0x2e432c404599ee 0x2422b8466808f))) (q (q (w 0x165a018c031065a 0x13605b80c70bae 0x341415f40318062 0x370a028c57d0cea) (w 0x10c420d406d88ae 0x107a03bc32d08ae 0x20e41b482d9013a 0x1de196845700ee)) (q (w 0x1c5439284fb05f9 0x119c38f87190e3a 0x1eec196800908ae 0x1dc429806d0e1e) (w 0x1ab204bc07712ee 0x1f7c059810f1716 0x2cbc59683070167 0xc2c059410d88ce))))) (q (q (q (q (w 0x4341b48309061a 0x1104422811108ce 0x107c20d8539003a 0x1422b80971616) (w 0x1c3c018832d0012 0xc603b897700da 0xcb4018852f1615 0x1b66e4871a8063)) (q (w 0x106c210839b0115 0x11c41968457083e 0xb642bb40318062 0xe6c018882d06d2) (w 0xcb422b841f0836 0x4241e08aec8063 0x215c20b80df0f66 0xcb422b88a3086e))) (q (q (w 0x6b40788031007e 0x20b4219827e807f 0xfc7068d99069a 0x1c0201fc457035a) (w 0x115c21b882d0866 0x22e02d81f680ef 0xc204bc39b0afd 0xa2018c03f0116)) (q (w 0xfe01880cd018e 0x2ce01880c71ad9 0x2cc03b834d1b31 0xc601880c71c1a) (w 0xfa03bc0b70b2d 0x312400540318062 0x10ba01fc03108ae 0x1f3c4fe83df07b6)))) (q (q (q (w 0x1aa42c7868f0bc2 0x62c10c40b38af2 0xc742358099115e 0x4fc09d8c3f160a) (w 0x37e02985e310fe 0x276a086c1491365 0x152c269815909fa 0x44622a88ee821f)) (q (w 0x1f6c15882730c05 0x15e43378ad10c4a 0x43417684988277 0xb7c5188cd08293) (w 0x2b649080ac843f 0x217c26d8491076d 0xadc304842b0dd2 0x163c36382a10536))) (q (q (w 0x2e0429b850e845b 0x129c2bd8491076a 0x1b24428826f0b1a 0x20cc03d85fb161e) (w 0x1b1c2bc86f7081e 0xe4143425b8b1e 0x3f43b3427f850a 0xaa607e8784850f)) (q (w 0x184456682b90509 0x82c2c0857d0c16 0xbf601b885e85db 0x280a182cc770ec1) (w 0xb0c2b8823705fe 0xbfe33786a90c82 0x7da183c4210be5 0xce42f043099142)))))) (q (q (q (q (q (w 0x162c348837506be 0x134c0d182fe861b 0x330471142ff8a96 0xcb62be865d0416) (w 0xa6c14e814f03c9 0xd161fd8bbf0c9e 0xd263cc80f70e91 0x1daa1a6ccdb0f29)) (q (w 0xaa43cf4287850e 0x1a3415c887c8553 0xda62c3849c86bf 0x19341b88033161d) (w 0x15f432585790cde 0x9e0538026871f 0x212c0b482470509 0xae40b780610c06))) (q (q (w 0x192c15d826304be 0x56c0b084a880c3 0xf5417a846082b7 0x5862138c391bfa) (w 0x197402d86d7049d 0x172a0b7c57d03ee 0x2fa15dc00f0022 0x1da405b80d107ea)) (q (w 0x1b7c23f857300fa 0x28b43c842f58b06 0x1e1c07b84010a9e 0x107420f842108a6) (w 0xf406b40f7862a 0xaec321875903ee 0x3dc26c819d02ea 0x1b142c5881d016e)))) (q (q (q (w 0x1f41cd857d0cba 0x1b7c2b785850ae6 0xbd43a0847f0b06 0xb8c1ef83d481ef) (w 0x114c300867b0f0e 0xc5418d841f0d12 0x3dc42f87ed0676 0xe6c2c5869f016e)) (q (w 0x15cc03e856f0766 0x1f62c186df08fe 0xe601c803b0fd9 0x126c06b812d1029) (w 0x180415d82e301da 0xcec068831b0d12 0x59c42f87ed017e 0x1f40ff807b0532))) (q (q (w 0x160430786bb0072 0x1da405b847f0b16 0x1d6c11d876a8073 0x55450b407d8ef6) (w 0x35e40f8cd4817f 0x93c05d81510c09 0x2cfa07bc0e9159a 0x5d62cb81f3016e)) (q (w 0x21620ceca7f0b85 0x2dc0ce42998542 0x15dc0ff836a85eb 0x1be229806e86d7) (w 0x7da183c3070a9d 0xa7409943b38c76 0xf062208742876f 0x19ca1e1c7cd0e1d))))) (q (q (q (q (w 0x16d21e4c58b0516 0xcc008854f1832 0x1a7c1e9859703ee 0xfd62b583d18b16) (w 0x1be03784530e32 0x103441f88210745 0xe9441043a3864a 0x1e1c1e883d4881b)) (q (w 0x10ae2c587e50d3e 0x10ac3c483b30f29 0xe44519897c88a3 0x93222ac5e3098e) (w 0x127a1b2c365023e 0x178c22a83910746 0x38b42da43a388ae 0x114c474806e88ab))) (q (q (w 0x11865a9870e80df 0x3b402d81811889 0x18cc005418180de 0x2c1404c818a88cf) (w 0x3b402d887f187e 0x342409f806f0bc6 0x1dec3b987da8317 0x15f432e85e3109a)) (q (w 0x12862c5860f01da 0x183c0c5884719c2 0x62a254c4570b16 0x1d6a0c5c58b0c1e) (w 0x62c1fa84a18942 0x20f2254c4570952 0x159c35b883102fa 0x10c0c580991356)))) (q (q (q (w 0x30fc5828bff063a 0x12a40378d09027e 0x47433c81c082fb 0x21420c5c5e31542) (w 0x1d543b08c530142 0xc1419f81568143 0x47c127820b041a 0x12b405081fd03a2)) (q (w 0x15e436985e30b8a 0x15f432e858b0c1e 0x7dc032805b0b2e 0x75425a41578e4a) (w 0x178c0c581570382 0x7064be81f71532 0x93c131800f1415 0x1da410580bb159a))) (q (q (w 0x123c0d781c10eb2 0x7dc019857d0cba 0x58439241c18b2e 0x2bcc032818b159e) (w 0x7043c087790ece 0x1a7c2bc86a91532 0x7dc2cb897d0b16 0x70610688b48317)) (q (w 0x934127825f04c6 0x65c062811f0e22 0x15f432e8aa1023a 0x1942cb803300b6) (w 0x279c3b741fd83ee 0x284127820b060a 0x260406284ad023e 0x7f43928cfb02ae)))))))) (q (q (q (q (q (q (q (w 0x19742bc86d30bc6 0x16c2cb897d0afa 0x1940c584051532 0x53c30240a183ee) (w 0x2ec566824f021e 0x1d5c3b387810416 0x123c05085f50efe 0x19742bc86d30b5e)) (q (w 0x62c54c85970afa 0x5bc08f80e48143 0x1d643b4820b049e 0x178c0c584050142) (w 0x2d02050c57d0cba 0x2dc05080c5833a 0xf6c1ef897d0b2e 0x5f4684871907b2))) (q (q (w 0x312050c4570952 0xe743b58335146a 0xb8416d832d19da 0x1dec3c3875b05b2) (w 0x15ac1e980b70066 0x178c2cb81f707ea 0x1a7c254806f1a12 0x115c050817d0b16)) (q (w 0x39615b828e8143 0x25dc050410f959a 0x55e3e48b908143 0x1c4c5a9841115c5) (w 0xf84228417d8916 0x676050818b8e46 0x1c620fec8090e45 0x27f44cb428f833a)))) (q (q (q (w 0xb6e579837d05be 0xb861f089df0f4e 0x162c34f86910ce2 0xb843f287a28953) (w 0x162c34f86910952 0x31b41b085c285c3 0x1bc6378a35023a 0x3514092860486c3)) (q (w 0x2ec32e871b0e22 0x3b2092c5970afa 0x178c3be875d065a 0xd82254c58b0c1e) (w 0x34241478b5d0d46 0x6121b0c0a10916 0x1bc29d86b70426 0x49438b42138916))) (q (q (w 0xa3c1b0821302fa 0x3424050848b09c6 0xf6c1ef863c82fb 0x26a416f8af306fa) (w 0x1d6c0878e22898f 0x199c3bd87870ed6 0x5f42be865d0b06 0xa3c26a81af0426)) (q (w 0xd842458d0909c6 0x35c08e417d8142 0x100c5228a3514e6 0x2d45a9813d1672) (w 0xa3c1b0817d0312 0x122c0378d090bc6 0x131433b40b58142 0x2d622b80b481af))))) (q (q (q (q (w 0x5f63b488010fc9 0x84e2e2869d0d7d 0x84c147c3d908a1 0x27ba109c5810d76) (w 0x11441b0c3d9079e 0x84c16f878b08fe 0x1adc0ce811d0e36 0x2d42c186df1a12)) (q (w 0x28438d419d8142 0x2cec4a484988427 0x21921e7c5e305be 0x5f41e787790f1e) (w 0x47c47c805b0426 0x1c9427c8b63034e 0x15e437b8b1b15fe 0x160435d858b0d22))) (q (q (w 0x34240ce81e90142 0x16c25680dc8807 0x7a416f83cf0932 0x12b452c85b4879f) (w 0x11fc2e589b306c2 0x47c10983cf0f16 0x46c0f484031882 0x1a4468485e3033a)) (q (w 0x1aec2c186df0b16 0x115c38c80b50b02 0x5c393800a8427 0x26c22883e10e46) (w 0x1bc6848b990132 0x115c68486a706c3 0x342404d81808807 0x20c233409b80de)))) (q (q (q (w 0x342404d8b991496 0x26e22b87868107 0x20c08f85cb05be 0x1e5c3ca858b0c1e) (w 0x2d405082130806 0x1e24254876c8107 0x5f409287908303 0x84e05080830302)) (q (w 0x170c2e282410059 0xf841098a4d023a 0x24051806f07b2 0x34f2016c0050106) (w 0xb42a783d30842 0x162c34f804b009e 0x74c0f6814a8097 0xe6c20e8049039e))) (q (q (w 0xb42a783d30842 0x140258599018e 0x1a7c0418d090bc6 0x379a016c0a10b16) (w 0x3632025c5e30296 0x74a011c5e30046 0x8c05880150032 0x1664025811d0126)) (q (w 0xf641f08213149a 0x2840378d090bc6 0x2d401681930106 0x6622b80a108a2) (w 0x1a441e7810d0f15 0x8e2c086bb0b16 0x8c08f808b03a1 0x69c2af84ad0302)))))) (q (q (q (q (q (w 0x6408b81e910d2 0x28405a85e31a12 0x7da00cc4570106 0x115c3c38023865a) (w 0xb63bd876b0eb6 0x6604185e30032 0x12e08e82f501d1 0x183c07480b70189)) (q (w 0x24e1ec804f8b16 0xf640c58a4d0095 0x284228858b0c1e 0x7a40bd404b8032) (w 0x640418d090096 0x24a025c4570142 0x12843f283d9149a 0x20c3c380191a12))) (q (q (w 0x115c050804b0f2a 0x15dc4fe839c8033 0x1e4457982df00ca 0x1a442bc86a913be) (w 0xcc1ef83e10b16 0x1e8a025c1f70b2e 0xe4a041c7890ce2 0x10840c284ad11ce)) (q (w 0x1e8c3d38af30b8a 0x15e436986a90f12 0x47c0a440938236 0x12c2e28c41095a) (w 0x1aec1ec83e10126 0x2d405080190b02 0x67405084510236 0x28e0ba87888127)))) (q (q (q (w 0x34241ec804f0095 0xd8408b80a308aa 0x115c05080190126 0x170411f8c408127) (w 0x1e7408f84ad04aa 0xb7c40185cb092a 0x28e2c086bb0136 0x172c3ce811f0085)) (q (w 0x28c04d82df1006 0x1e5c3ca87990e6e 0x642c086bb0126 0x1d82049c0b50142) (w 0x1e343c087710046 0x27c459d40238bc6 0xb6c4fe8a310632 0x2bcc16f89a906fa))) (q (q (w 0xcc2de839c8147 0x351409685731976 0x11fc10580ed01d2 0x28c3c587590ed2) (w 0x11441ed83df0046 0x15e435485e30302 0x162c34f86910c1e 0x15f432e85830dbe)) (q (w 0x24c05a80a10032 0x3161c085b48047 0x178c01684570045 0xeec02740238126) (w 0x17c4ee402d8f4e 0x172c0768153025a 0x28c43d5876108fe 0xf7c01682df0146))))) (q (q (q (q (w 0x34241ec83e107b6 0x1a4430785790d52 0x1aec011858b0d3e 0x24c05a80190b02) (w 0xe4074402d8142 0x114401687890f16 0x162c3078d09035e 0x8c13d80b50142)) (q (w 0x3b406d804e805b 0xe62c5860f0bc6 0xe2016c4570059 0x24e2b5804f87b2) (w 0x342440182df0f3a 0x1e5c01185810d76 0x1e640508795016a 0xb404d802d0032))) (q (q (w 0x7cc387401992ee 0x276407285288047 0x160c33385790cde 0x6204dcca7005b) (w 0x286431801988a6 0x1e6205ac94500dd 0xf64306882309d2 0x3ac05884ad0c46)) (q (w 0x16c00a80210fa6 0x33c0a0833d09f2 0x38b4005823d0c42 0xa4405b8411019a) (w 0x2f6c14a81d5011a 0x62436e89ad023a 0x28422b80b50b32 0x6b400c806f0bc6)))) (q (q (q (w 0x6443b806e802b 0x1d2200ac0150043 0x75471689c71bfe 0x1643928019058a) (w 0x115c05a80a10b32 0x5400c87190e3a 0x640378877035a 0x25142cc401580a6)) (q (w 0x62a00cc06f0032 0x1c6422883d90072 0x34240d6801908ae 0x95200ac021002a) (w 0x6600a813f0432 0xd92010c0151009 0x59435740538cba 0x28600a882505d6))) (q (q (w 0x732029c5e300a5 0x18ac691844d146a 0x402058c01500de 0x79c22a40cd8542) (w 0x36e1f083f4819f 0x4064bb80e58e46 0x168c01083d9019d 0x33e00a84570202)) (q (w 0x33c426897700f9 0x226200ccd090032 0x15e4256872503ea 0x170405087991862) (w 0x16bc00d82a30042 0x33c3bd876b0032 0x130a00cc015045e 0x108421d845f06e6))))))) (q (q (q (w 0x8608087188037 0x11bc41480490839 0x11ac21d82230016 0x30fc64c824301be) (w 0x115c0378d09002a 0x1084209801a80fb 0x121c0398049083a 0x261431f81410b0a)) (q (w 0xe2c07984f916c6 0x7a406e855f072a 0x34242f1837b0982 0x540f3872508ae) (w 0x97c415401b8162 0x342425a805302aa 0x38b42f084270afa 0x1c5439281e708ae))) (q (q (w 0x1c441ec83db07be 0x79c0cb801b08aa 0x5403e80b10746 0x115c00c811d0b32) (w 0x7d40fc40198042 0x6600c87188037 0x1daa010c4410ba9 0x8439281fd13b2)) (q (w 0x56c17782d10a4a 0xf34716844f03aa 0x1e6c600846b063a 0x542f1889512be) (w 0x342409b811708ae 0x394250402180de 0x644bb85990042 0x43)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1540416897676861447),(1,220453289410566),(6,136903090692231),(10,1826931),(11,1121499123834839191),(12,8523404690978776760488),(13,20771621605576233811022315757700046900),(14,14161666199),(15,932345739992227975),(16,9150625515234129346746),(17,11677589536),(18,544971292999606304),(19,1053956124540526727),(20,12483526688),(21,9298240005715526082607),(22,309519770349661499355042267168),(23,9298240006267967496327),(24,1695883),(27,2515303550009019421672902249234470),(28,9187482970184066916384),(30,1581239),(31,129207381909638),(32,132506050887713),(33,136901748514982),(34,1080899648723738656),(35,32989308600349),(37,5030631860631917722619060524097568),(38,1269899),(39,9187482954240342302752),(40,1116992767508578336),(42,58030837683970552075911182),(43,623996742056138868812214173756),(44,16980123835),(48,71950834144088291674063033848939421714),(51,34456784196986082125275168),(53,2877899250978160459782),(54,128658296430691),(55,1826968),(58,8486434621845811880075),(59,1269792),(64,70730646958599258543751206),(65,72544035606949261717733408),(66,284758549830683712087677796358),(67,12282200097),(68,75264155639667351533183090),(69,1171488),(70,12550750355),(71,8191345271708220358794),(72,767592345192441868000164200495),(73,9187482954240342147104),(74,9150422813657874776121),(75,116003174613006),(77,309519770608100567270501572640),(78,1728582),(79,13577312604388663763017),(81,479174403896110729694646514365172353138720),(83,113812004331655),(84,1139547610023583904),(85,792727004046802990),(86,8855301948774091194415),(87,2535600816102105108162437013962792),(89,307038449145734837583829270556),(90,14966857885),(95,1360118426701742121),(96,842273747042017394),(97,999920074092601458),(98,508960090112991264),(102,309521281802300121991927521312),(105,9335065932173967745138),(106,1139534415280079055),(107,1135043456008986656),(108,517290344743233387603466977292448157933625),(109,8120967200),(112,62679075643424),(113,8265132242503352811553),(119,157235464757274),(122,1080969476168712304),(123,6288255113594685407028588470222880),(125,139104395567159),(127,9298086840439994327101),(129,123158188458017),(130,1121499123834781831),(132,1121520016166494365),(134,517972787999858726),(135,6369444173131509765320504622063662),(136,123709555335328),(137,111234457600773039487164461),(138,222104838832168),(140,1974479),(146,69519949760651296586031136),(151,14462490573459618586630),(153,6125540257300004097690147737665578),(154,100616656707630),(156,22953009234),(157,14315236417676849315872),(158,9298240006267967332527),(162,1058448728715903022),(163,9187564042676491460815),(171,614090803558139171936910303347),(174,11585073224685896048666),(175,15101190190),(176,123323421648819865892134944),(177,1085491220153868312),(183,589330187723265467883440193568),(185,130870426092171431447363590),(187,6368939076971017257972522568499240),(188,1013430876330262681),(190,9150593980138649346106),(191,43433863675930),(193,767557280882864818791282458630),(199,626472622171607639805522198643),(202,4612194984013112729647),(207,20106683047030483524803005841337024544),(210,7626800101776549316084055187292256),(212,1139534413333717165),(213,138554573168781),(214,1835041),(216,2292058378761886241077369967296518),(219,11142342363015744405542),(223,139102114127987),(224,284742833684348255816680292358),(226,7464223873909382567510261274902572),(227,9150449853955188408377),(228,9150666030035837517881),(242,4132304886632685076520),(245,139103322128538),(247,11806425149670160793647),(248,32038784983802034270830602),(249,5301985312),(250,2535598340524442603861469882122289),(251,262158),(253,8634112159971199967296),(259,4612231017211802509372),(264,2312474488912205975585020027666450),(267,13356357008817132494946),(269,12322934001327489499150),(270,1310784),(271,846785747288899124062220148751),(272,102816619585650),(274,842269347921576050),(275,950361788171845811),(276,8892344075503846113422),(277,819754100241612915),(278,281367657005209174628090922228988739307333822890442791),(280,15089945594790259646513),(282,921139219441970303187357958226),(285,292766415130648608),(296,842273197487636595),(300,20771641892937597656682705808196436000),(301,2304963846643437458461948597161732893064301291438990245894),(302,824256600088977543),(304,1842038771873669164),(309,1396182408629633049),(312,136905372737696),(315,36269877760486248263516184),(319,1414163272303001611),(323,1008911882129981473),(324,8782565628357388804040473824280608),(325,28791431256),(326,124258908258418),(327,1035951074161836064),(332,4611978784842451255321),(340,1135030264285593633),(345,96718677800160054364004384),(349,517972787932028935),(350,35738154893360),(351,1441187618913452064),(352,1058470171139063982),(353,1441187618644951072),(356,132504104632480),(357,235855713624096),(358,12027736546106740891654),(359,222656742391880),(366,8276050094276458852956317082550282),(368,58491062446398744378302339959432536096),(374,4243043903368260304929),(376,6368825186185023938097789209231366),(377,1414166021082071069),(380,9335065933273478987933),(381,1139531660124495897),(382,307043890308155370335036063782),(383,4594454426482128090202614201080816715860148256),(385,71939388297313485944258702),(386,8855274924974552252467),(387,76469022639588679740751904),(388,13824811040),(390,436892599731879950),(391,589326561757607461938027380768),(392,1139532765072941213),(393,37480722275687667310362664),(400,1139547609755123826),(401,596759038323855116184355176624),(403,1080977167783157775),(404,72544293987523164351414387),(407,274752016621166624),(409,1053957225595887754),(411,1630361895557537869),(415,4612194978516896579613),(418,53175407677989108762337414401774436384),(420,1080987066341130273),(421,139102986576077),(422,1035951072483262497),(423,130307027738739),(424,139104396075184),(425,589330187723301519778324537516),(430,1504317188130594886),(431,4243043903368260231194),(433,560827216195302327306834584947078761816096),(436,13872514559911175979096),(437,6644351027),(440,6491118808599484406086204083363854),(443,12986944727638216384544),(444,123323420671523352985853984),(447,1117014763714125856),(450,1012672735236750103585097056288),(452,76472860125378538892402841),(455,140207136345683326276755943755684906229778),(456,129208120270962),(457,13577312604388730871887),(460,1139534411521564825),(462,4243124977508542398470),(463,114857140314784724117102651),(466,14295916658),(468,14161174642),(469,1013428677374115997),(470,842271545871089778),(473,53332220174368),(475,411078048215947592297046454630857218318378),(476,9335043393282626437235),(478,1630296),(479,16040714286),(480,1139533865858891804),(481,792353563128758377613246185504),(482,9039918028094394597491),(483,481917599077490714),(484,544998232980652087),(485,792357796324581029851909455904),(488,53332220108832),(498,7626495532557135621407211329585192),(499,503678055741797515926379177390889671024667),(502,32340684347767820887670799),(503,1139539913442271385),(504,563013732679901276),(505,1288115259294613518),(506,6510280736),(509,11806461178467179749408),(510,109414686451030577359183970),(512,1585333595798208544),(514,15705333875),(515,72544035498842526943928352),(518,136904366006386),(519,481918149437308975),(530,1837521980522823709),(532,31132791689943105130586126),(533,1008919573141585952),(535,4575211411229903487004),(540,16980582613),(541,14832697501),(545,139103322153074),(546,5030631855191235327246594361122848),(547,11142869348493576978446),(548,9187491980683265704093),(552,1035951073422671904),(557,123705796829338),(558,1585320401323098144),(559,1585320401323032608),(560,1058470170803527726),(561,7464550728467797728579036809797680),(562,8892330559207405863110),(564,9150638968851158327395),(566,562985691509047338),(568,15033966625),(576,8276139231400080858977336694308914),(578,4206335084793312657414),(581,15436898419),(582,139104933027954),(590,1693419988130267224),(591,8781708649256550039720),(593,8781695141208057848014),(594,1121523315976364201),(595,1693419988130267192),(597,113652235457531251960594505),(600,1071983169111711949),(604,1058472919313989746),(606,134704335839346),(607,891425031574052344718489354278),(611,7140235158587696201034059584495648),(613,4612167936026800963631),(614,72544183090809514660061227),(616,5111781311226268831380321414504648),(619,67103500078485134052352042),(624,1747430194349965352),(627,1139547610090717298),(629,111225787599529898595065903),(630,12987070831177165439005),(632,1062978719843737770),(633,1657386792527921232),(634,126451488251936),(645,33853944816841031007174696),(646,61147003124512628533347499552801423432),(649,1657386792527921200),(650,927847080649941007),(652,1711436585663037500),(653,9187582057624152670322),(655,4126125166683064173642484422395012804478689324),(656,16980517069),(657,13577312604387119996975),(659,76171219038350535755956428),(660,11806479192865622130720),(662,911200039874296828144063881264),(667,1711436585662906428),(675,4464621025926280831008),(676,136905641074802),(677,1657386792259289136),(678,3959685149),(680,1017928977057505394),(682,1017935575871864946),(683,11806425149670160719904),(684,139103322112160),(685,9298276030116244635762),(686,123709823844560),(692,3758546994),(698,1058473471284658290),(699,671814),(700,413),(702,432),(704,420),(705,416),(709,428),(711,424),(712,37480832969660159670714408),(713,921139219441970303187357696050),(715,262170),(716,14966800540),(717,70730351792733013841379443),(718,999920077784039539),(719,9335174030109561127026),(722,999910180501217394),(723,487304290122605574295806762269036482232358),(724,76473708756678420748140659),(725,122058072596577),(726,129207717437555),(729,9298240006267967496307),(730,53332220182560),(731,1121520564580032626),(732,1135043460572610649),(733,13429788193594314154028),(734,15200626076826045120544),(741,517972787932479526),(742,63779392733266),(743,1139547610090455154),(744,292766414593589277),(745,67102983889444034908971155),(747,1277985),(750,9335169523761758757043),(752,53332488618016),(755,563016481593196636),(756,1080990368231456839),(757,9298239943588489093232),(758,563009333223759931),(759,544997684231733304),(760,75264524637605817443016904),(763,96722588789153246367678496),(764,37783396411922745173442592),(765,213856219643910),(767,216055242899462),(768,218254266155014),(769,213308745809960),(771,224851335921670),(772,224853617901608),(773,3449143),(775,3514655),(776,3547451),(777,544992733207773209),(778,1139547061005746291),(779,2139948428184489377798),(780,1017914130361794674),(781,34457485285851971472023562),(782,1441187618913443865),(783,837770147146129523),(786,35738154827808),(787,3547423),(788,216057524879400),(789,139104932823154),(790,220455571390504),(791,139104932790386),(792,1121520564311597170),(794,3186983),(796,1777734),(801,767558189237436502995233816586),(802,76171514195260711783161971),(804,517972787932512298),(805,3547439),(806,26391433527334),(807,11437526296992653131814),(810,3350835),(811,463901001410535438),(813,8855274878243026100282),(814,3547447),(816,36270136028414079079350296),(821,563016481593065532),(822,136355885244595),(824,508960090113040416),(826,3547457),(830,842273197957398643),(831,224306009833544),(833,3318087),(835,927841582420713487),(837,264938815628590130272194052114),(838,517946946456313882),(839,3481935),(840,3514703),(841,3285329),(844,10201079841),(847,3514711),(848,623997044324487282064853745838),(849,132506923581645),(853,8855491060922825105507),(856,76473192180278269587325043),(857,1139543209829310579),(858,7505115550093174195750185911320626),(859,837770147750289523),(861,3449191),(862,3481959),(865,1135012671697158205),(866,3416427),(867,3481963),(869,102816619348082),(870,33853944816845430664527921),(872,1013431975841865881),(874,75264487721598021612544114),(876,8855473083362115977272),(877,69520872399639044158505094),(879,3416435),(880,3449203),(882,4612203994514123972650),(885,222659225526348),(887,1657439569421631592),(888,15101305032),(889,9150666050929243381857),(890,17531416866987303042629638),(892,563013732679901244),(893,124257096065138),(894,1693472765024043112),(895,463901001343385614),(898,37783396497502685851615297),(899,9335169517714243166323),(900,10551902445167423258650),(912,136352328237113),(915,102816284008587),(916,1116998272919207993),(923,8634112177563386011744),(926,9150404801458388541468),(933,15772401710),(936,68010084172607617204756636),(937,9150639005139001606187),(943,8634112154473641828406),(967,9298276019114752237646),(978,123709823721632),(982,14020088509751536082989),(989,131954280636463),(990,12322934001327489499206),(993,1139547611097399374),(994,123707608793245),(995,9150621011627119288416),(997,8634076146573921337458),(1000,13872496542763753201752),(1002,842273747041992818),(1003,129207381917903),(1004,70730351729650729193914483),(1005,35737886392352),(1006,1139543211641471157),(1008,1103481976277581939),(1009,544999334170386520),(1010,6912933967),(1011,4021822604765838245916),(1014,58830449360938),(1015,11142297321521979711530),(1016,102816619380850),(1017,623994323983012606578899943471),(1018,139104932954226),(1019,11806425149669892284448),(1020,999883786181869600),(1021,213006),(1022,12550856818),(1023,8855301948774091194429),(1024,1117015865373171770),(1025,108203325485551235583762511),(1029,74962256262170965898117152),(1030,1134992874514612256),(1031,36573880323514957748928556),(1032,63779392602162),(1033,7600923335263932358715),(1034,1581110),(1035,123708011421850),(1036,1013430876934668495),(1037,1121528812863643852),(1038,3514721),(1043,35738154893344),(1045,3099395317540793450536),(1046,123709890896079),(1047,123323420545413216026755101),(1049,481918149437284378),(1050,139102114128026),(1051,3481903),(1052,123709286916303),(1053,9335065930524431892640),(1055,1058472920589369458),(1056,508942495779250208),(1057,1139534414810308722),(1058,16980353224),(1060,37782879758955350617096239),(1063,1612345298024603689),(1065,129206509060238),(1066,123709823844512),(1067,12886147105),(1069,29319845722916825407553568),(1070,842267148361449518),(1071,517973337956999210),(1072,70730646877534465519370282),(1074,14020088509751603241019),(1075,8634112156672665083962),(1077,70730646787462470421659686),(1078,91277847448039477437923375),(1079,108203325485551235583762470),(1080,8781650092015764512783),(1081,7261682063565781206096727329161263),(1082,7261682063566002567025611843829807),(1083,15101075609),(1084,990463861641951598581708652594),(1085,113809051148334),(1086,63225878478903),(1089,8486340029205837258813),(1090,4243233054552609906714),(1091,14832631841),(1092,999920078119583859),(1093,72542633564303475236790304),(1094,74962293209700666021634190),(1095,74962293218737005958398120),(1096,1035930179346415643),(1097,8670969634720803414173),(1098,1499200),(1099,16175054894),(1101,8523395675534191419527),(1104,13824811023),(1106,32946106614377654348218378),(1107,8634076141075893010570),(1108,1040455772629557383),(1109,2877957813167284412422),(1113,16040878255),(1114,1918659564040838266886),(1115,32340684347767820887670790),(1116,11142315338119445266446),(1121,71939720181062681064751242),(1122,1121515067961409708),(1124,132505379938511),(1125,13208332681418425950255),(1126,14020088509751603503133),(1130,111834973357709642949214290),(1131,16980344949),(1135,13355929156954310008879),(1141,102815948431406),(1144,1085491220020134095),(1145,131945757810735),(1146,131953072807985),(1147,14020088508102268911676),(1154,136904298930380),(1156,264950300866598327018450124818),(1159,1914056233065988110),(1160,17833685210871661313736710),(1161,1013431976446238880),(1167,927843788289327131),(1168,1080966175620202523),(1173,122059885224090),(1176,563016481593032760),(1178,8634076146573720010956),(1179,11806479192865420607517),(1180,132504104632497),(1182,76171219038350535756062928),(1186,12953297049),(1187,123709622419609),(1190,1139540460647653546),(1192,157234122457117),(1195,12987052816778052313120),(1206,71939572769257822667489480),(1209,1067476821644869837),(1210,13208413754460270772294),(1211,15033958433),(1214,136904701575337),(1229,136905573965977),(1235,1139544861915750605),(1243,16175128798),(1244,1842040971433844776),(1245,4827785481070637218988893780099246),(1246,4206317070394803175430),(1252,1540353128686919768),(1258,71939720181063231424790694),(1259,76171182144862937690120394),(1260,562985691509030944),(1264,1842034374364004401),(1265,309517956997911143298609086504),(1266,563012083009781840),(1268,15772401871),(1269,15772426447),(1275,1035941176878358592),(1279,130305953980587),(1280,1630361895557636173),(1282,1008892084880891931),(1285,30829305680793252013359110),(1286,1071983720075436198),(1287,12550815901),(1297,9335174030111171772494),(1300,1540416897676787730),(1303,15772475614),(1304,188024206442515),(1306,136903761952921),(1307,16175161566),(1311,139103993299117),(1321,842273747645841542),(1322,842273747646120104),(1337,139104932790485),(1338,23878683288870525130432544),(1342,1121530462131069129),(1348,13208413748962376736809),(1354,76171219038350535755956427),(1355,76171514199766512648708300),(1360,139104932790453),(1364,5111783787106347402140871481229519),(1368,1139543211977146575),(1371,1581105),(1376,3408064),(1378,102816082509963),(1379,157235464757280),(1382,1396179110363332663),(1383,224854087524358),(1384,11806479223652350337056),(1385,114859759342597481028821024),(1389,1819489987075645487),(1390,12550750365),(1397,8781546491630270398599),(1401,12987016787981905813536),(1404,13577348635934797389872),(1411,9150512907648506642489),(1413,1071970524324905102),(1415,31131758528153741401669642),(1419,11437499272096421175334),(1421,9335169526511208620205),(1427,76171219020329538498928782),(1429,11585118260682304167978),(1434,111225640025577860217970735),(1447,1139544862251368620),(1450,100615582834826),(1456,12322934004627232382990),(1458,76171514199768713148104873),(1463,9298244509318174744777),(1466,1121528814205984944),(1469,139104932954293),(1472,13355929156955920621615),(1475,15503966415),(1476,188024609194009),(1485,15772401839),(1486,132504104468526),(1487,1085491220153868441),(1488,1085491219280551951),(1490,16175194158),(1493,15503966383),(1496,1135033563760001095),(1497,74962293209700666021634215),(1503,544971292731113504),(1504,123709823729818),(1508,139104396075233),(1509,15101190319),(1510,83571004416057),(1514,9150404784419448447030),(1516,13872496542763753201720),(1518,999920077112828061),(1520,16712007769),(1526,16711819465),(1531,138546049294443),(1532,1058470170803429546),(1534,122059884806219),(1537,8486430115490425069607),(1538,126447528566823),(1539,126456051392551),(1543,8191286724913870004366),(1545,1630433370859986986),(1549,28455182449),(1552,1396148323769171987),(1555,1008919572671488015),(1556,1581089),(1558,123158188490785),(1560,9298240005718076661856),(1562,1824026575072108616),(1564,1837537373954220104),(1565,842273747377504394),(1568,837770148085809267),(1574,1008919579114192929),(1577,213858971246598),(1584,16175055023),(1585,1071983170252562637),(1592,123709823795354),(1597,16624648692778191305195530),(1599,2176950012070290743302),(1602,61479310120983581885907971940762877992),(1603,222654258888719),(1605,1842015682263474191),(1611,15053101672080754696236),(1615,1010267275345448851108805279782),(1616,7261399777570449922909246547361830),(1617,33853944816841031007215656),(1618,33853944816850376856051752),(1619,4612194960923368480800),(1628,129205167022126),(1633,1139532765609566362),(1634,1071953479747289134),(1638,13208332681419029930031),(1639,160950038792278780001248165894),(1640,2914846787819471519759),(1646,19194306592),(1648,16643792985),(1653,1139547059998621724),(1654,1121523314097250473),(1659,508942496047685664),(1663,136343804387383),(1665,100063678832697),(1668,15034212526),(1669,10469466139),(1675,1085468127255675049),(1678,37782510950181813489213480),(1680,1121528812863652044),(1682,4464621008333423632416),(1688,16980476061),(1690,139104932921458),(1695,139102986346675),(1697,1396172513092231215),(1698,1396179110363324454),(1702,12953321521),(1704,10469777441),(1708,1892559),(1709,8855491099955487432747),(1710,927843781712404495),(1712,157236672815133),(1717,16644243545),(1720,1053965470992777249),(1724,28790423634),(1727,9298275991627162722397),(1729,9298239962829606887517),(1733,9298240005716868702286),(1735,1071970524323864591),(1740,10470228001),(1741,9298212957725321977899),(1751,14905478146905801613352),(1755,9335174018564420599962),(1757,70729798237268071574257802),(1759,16040910894),(1761,14899863727),(1764,128650578813027),(1770,1139542662824951925),(1776,1139547611030438069),(1784,16040943662),(1790,224306882355276),(1791,563003285104230429),(1793,896344759624742151614636867626),(1796,8855473083357954695207),(1798,12886179873),(1799,614090803299299220424373952544),(1804,71939572589096242903318574),(1808,195614173428622344027323498511),(1809,2914878330061172637728),(1814,131956429406289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33b44be82d90c71 0x6668480190042 0x115c38b801509e9 0x1e4200cc9770032) (w 0xf84010c7a701c2 0x264365404988a2 0x884393825d0016 0x14e0378d09002a)) (q (w 0xf22039cce10765 0x1e443ac8b0707c2 0x14c22b801500e6 0x342200ac7190032) (w 0xf4404940398072 0x5401c83d91a12 0x564bb87190032 0x2d42cc805901ad))) (q (q (w 0x5200cc719002a 0x203201cc599016a 0x644a28719009e 0x1bc684803900b2) (w 0xa2200ac1ad002a 0x13340dd401983ae 0x114c00a4039837a 0xd12027c9b7002b)) (q (w 0x545cd40538416 0x1ce00a8c6080df 0x1dda020c0150081 0x1f63ba81c71262) (w 0xeda049c015146d 0x5c4099409984de 0x2c636888568143 0x383205ac015145d)))) (q (q (q (w 0x117a067c0150162 0x1c3206bc375084e 0x228402a40dd8882 0x39600a85e481bf) (w 0x37f2079c3e10765 0x1943548acf01ae 0x7dc1d985790b2e 0x7840f18e208203)) (q (w 0x1c3a08bce2303ee 0x94388411b80de 0x50643e8712826f 0x1d8c3a6820b05e5) (w 0x14c3b241498eea 0x52e61381f680a7 0x54e21282ab13c1 0xde20adc4230d99))) (q (q (w 0x35c4ab867f07d2 0x5d60b6828482cb 0x1c3c3ba8753076d 0x187c005417b846e) (w 0x16c04b4181827e 0x11941b6841705b2 0xb5418f8387087e 0x545d54097802a)) (q (w 0x33dc04c8840830b 0x1e34325817103be 0x1c3c079857d0f16 0x1c8c05a848f030a) (w 0x2660278713048a 0x52c079c1850e1d 0x202a04cc9770132 0x13c3b4877106fa))))) (q (q (q (q (w 0x62604c8723026e 0x1d6a0c5c5470e21 0x1c8c0c4876b004a 0x7bc09840258132) (w 0x180c34b86350002 0xaf40f081e313c2 0x162c34f85790cde 0x35644bb80248003)) (q (w 0x7dc6458596804b 0x9601287148133 0x16c5d0888d0e1d 0x64e6ae81f68313) (w 0xc9c0348ca70f25 0x64c47a80de832f 0x22540c2804f0e1e 0x10d41e285d881bf))) (q (q (w 0x31c1994193802a 0x11dc23a845b1112 0x31e7068015086e 0x37c0788025016a) (w 0x1e941a582d6833b 0x383421b80f10ab2 0x77c1b987f2834f 0x54078871f08ee)) (q (w 0x69c02081850e1e 0x67470684370f96 0x5405a802501be 0x237c39940df912a) (w 0x1c8c38986c505f6 0x251c5e5870f1582 0x2d44448315037e 0x37c55885db09f2)))) (q (q (q (w 0x67600a8025086a 0x1d9c3bf8171061d 0xe342ed84f9033a 0x1c3c05a84350a72) (w 0x5406f80251796 0x1c1c1b980d4833b 0x176c27c85250a46 0x22542bc86d3086a)) (q (w 0x6fc387819d0e3e 0x37c05a80251796 0x22a4018818081ab 0x60606f80b5080a) (w 0x251c256836906c5 0x1bb41ec85410a4e 0xc7c0388228833b 0x1c8a038c0150062))) (q (q (w 0x6040388579033a 0x14e437888f1071a 0x101445480d516de 0x225401280df016a) (w 0x1c4c653872480e3 0x55c387871f01aa 0x225403880b5080a 0x148c5fb871c80e3)) (q (w 0x10dc23b80d586e6 0x64c020871f010e 0x542bc86d301e2 0x1040ab870f112a) (w 0x9405a840500e2 0x23e3a8808e80e3 0x1b441ff82e71375 0x61404780150a72)))))) (q (q (q (q (q (w 0x210c06985590886 0x37c0188025086a 0x2b2047c01500e2 0x614337870f0bee) (w 0x23c361804f0af2 0x27641508018815b 0x15f43b887b71ab6 0x54368872a81a7)) (q (w 0xa746cd813282af 0x5ec13a8157194e 0x17dc0ef87f7046e 0x19bc325870f01a6) (w 0x123c2bc857d030a 0x9405a80ad048a 0x23c027807101be 0x210c2ac408f912a))) (q (q (w 0x35444d800a815b 0x15e40c286d30e1e 0x30c07880ad112a 0x1c7c00a8031086e) (w 0x1c404780870082 0x1c601280b501be 0x8ec5838a7500a1 0x14603887130e22)) (q (w 0x1b0c41389510e79 0x1c52043c58b0c1e 0x120c10b405180a2 0x26405b86b91782) (w 0x2e1c028408f8b2e 0x33fc0a04051802a 0x1fea056c0710e22 0x4c426e800f0502)))) (q (q (q (w 0x180c21686350672 0x9a41d886a51a8a 0x204436382610c16 0xa9c2c0856907e2) (w 0x65460d84fb054a 0x15c10580d10b0e 0x1dfc70687850f02 0x10405687670f06)) (q (w 0x116405a848f0326 0x14438880f1004a 0xa2c2c5405780e2 0xbe422183d91076) (w 0xa8400040ad802a 0x80438b871f0e4a 0x15a4305824d0e26 0x2b467f848f0b02))) (q (q (w 0x1c4402b8e0d0082 0x1c4012805101e2 0x15e00a80b08003 0x940288e0d0002) (w 0x204c41940018e2a 0x2e6c0c7402582fe 0x14600a80010916 0x1db2023c29f008d)) (q (w 0x4ac12d407182fa 0x5c445c8957045a 0x1d1c3a681d703b6 0x2e405e830d00aa) (w 0x40bf80691122 0x192c2bc86ed0d52 0x247c01240ad8afa 0x2b450240258f16))))) (q (q (q (q (w 0x150444b802502fe 0x54000805100e2 0x11fc46a885e804b 0x7cc3c5878902e2) (w 0x24d41cd85810dc2 0x1104039870f002a 0x14840288071004a 0x10941bb40258002)) (q (w 0xaac08a8609059e 0x2c60b381ca815b 0x17443a640d38e1e 0x223c2ed81d50882) (w 0x59c3a984f91a2e 0x3563d787ed09b2 0x2dc05c8ceb0835 0x37e18a8597002a))) (q (q (w 0x35427c8d310291 0x184436280df09b2 0x1ebc23f857d1582 0x36c29780010f4e) (w 0x9601280510e26 0x2dc05c83e70e85 0x1b142cb80d5802a 0x1e5c2c08ac10dc2)) (q (w 0x14438980250e6e 0x1bcc3b140258002 0xf84215878880a3 0xfa428640df85c2) (w 0xdf43388af312ae 0x1c8c26a80de8257 0x42bc86a9004a 0x4ce00a85aa81bf)))) (q (q (q (w 0x13cc1b980dd0fad 0x11c38f871b095e 0x13bc27b84f902ce 0x1b4c06f85350656) (w 0x1c8c24587130af2 0x330a06ec001004a 0x2dc05c8743013a 0x165c04ec01505be)) (q (w 0x3743c3876b0f2a 0x11043eb40df8002 0x13cc02383730e86 0x13bc27b84f902ce) (w 0x1b4c06f85350656 0x1e543cc8579095e 0x122c39180dd0ed6 0x92a023c0250002))) (q (q (w 0x1bca06ec20b04ce 0x2843d040df8002 0x37e00a80de8143 0x1dd43b885470ea9) (w 0x55e46b856e8283 0x52423f820b0882 0x1b843d387af0ec6 0x5262be86110b02)) (q (w 0x160430580dd0eb9 0xa6c02e88a481bb 0x1c7a091c1230fda 0x37c0a081490316) (w 0x37e0008025008e 0x152c26f81d50161 0x52c1ac835b0e1e 0x16c2bc86d30f0e))))))) (q (q (q (q (q (q (w 0x5c40918cf68163 0x48e2bc86d3166a 0xc40918dbb0e1d 0x47c02d80b106aa) (w 0x25d443787c701d6 0x1e743ca879901aa 0x37c39b87970ed6 0x183c35d86e10d8a)) (q (w 0x11c2c585811582 0x1c2012c001004a 0x4043c840478002 0x56c28c40718f72) (w 0x35c15089d90a6e 0x13544ab87250b0e 0x15e437b86a90a82 0x9cc2138ca28163))) (q (q (w 0x276456885370a32 0x1e4c3c782a10a52 0x150426a80710162 0x1c62bc86f70cde) (w 0x2c628c82731945 0x11e0128071008d 0x14dc28c82731949 0xa8429489d915a2)) (q (w 0x1dac3ce879f0b0e 0x19bc37b804700e3 0x150426a80250af2 0x7c210803e808f) (w 0xb427c87630bda 0xb0419581af09de 0x1dd43dc89d903aa 0x12dc68e401f89aa)))) (q (q (q (w 0xfac1fd84a70bce 0x1f43aa81c709f2 0x161c195813309de 0x19bc24587770eda) (w 0x219206ac5790dda 0x13bc27c80530b0e 0xb041958133035e 0x19bc245801f01aa)) (q (w 0x160430585790dee 0x19bc37b80710002 0x150426a80250af2 0x1c9200fc0470a56) (w 0x3642534047804a 0x1bb437b83e907d6 0x161c2bc87e30da6 0x1dc43bb876d095e))) (q (q (w 0x16cc3c940538eea 0x15e435486d30256 0x122c3d487b90f6e 0x26c028407189aa) (w 0x16ac028c0150f6a 0x7c000805300e2 0x26e00a802509aa 0x7243f183eb01b1)) (q (w 0x37436986f70846 0xa842bc85f9104e 0x1c4028809b0b0e 0x1354012800100a6) (w 0x9bc1f24051803e 0x209c37681e3076a 0x1c142bc89d90cd6 0x161c3f184af0542))))) (q (q (q (q (w 0x1e743ca87990f3e 0x400f80510ed6 0x14041c1401f804a 0x30d40b285e70bc2) (w 0x194432986550d26 0x203c19b85e080a3 0x129c1588d1d07d2 0x99c1fd8a8900fa)) (q (w 0x1fc028820f048a 0x1b1456884ab0ade 0x207437686bb0dc2 0x160456085410cea) (w 0x161c2c585cd0af2 0x1db443380530afa 0x1463ba876f0eee 0x14e0b6850309b5))) (q (q (w 0x14dc102860902c1 0x16240f240718ade 0x160437081af00e2 0x2c3c345407182aa) (w 0x2f405d820500fb 0x1c3c3a98833081e 0x1c4413409b8f5e 0x14c04d89d90542)) (q (w 0x1a7c40e86f70d8a 0x162c2bc847f1582 0xa842a087a70f5e 0x9400f8051008e) (w 0x9bc05840718002 0x17e441386f7084e 0x2c6150857913b2 0x20aa06ac0bb1169)))) (q (q (q (w 0x1eb43af875d0956 0x108c133826f04e6 0x1bb437b86bb084e 0x16042fc88270162) (w 0x4cc2c382a10af2 0x1442a0804700e2 0x11e0008025003e 0x13ec038c09f1871)) (q (w 0x1ebc3da88f7070a 0x15e437b86d30f4e 0x2c612c87aa813f 0x1e8c415847f0955) (w 0x108c0d080b1040e 0x2b442fc8519084e 0x14a40aa809f0b0e 0x1aec39282a113b2))) (q (q (w 0x160433786ed0dee 0x402880470af2 0x20aa023c01f004a 0x55450080518762) (w 0x19ac56884ab0f5a 0x1bdc35d86c5104e 0x27642e6866f0dda 0x15e42c08ac10542)) (q (w 0x1e743ca879f0b0e 0x11c39b87970ed6 0x7e0008025003e 0x9f426d85bb0fd9) (w 0x182436786e90b26 0x1604370829b053a 0x5b40d084da804b 0x27e0a7810c808f)))))) (q (q (q (q (q (w 0x543a28b9f0e61 0x1c945e4801e8163 0x1c2c5cf870c81b3 0xa7c00f8275002a) (w 0x79425b809e81bf 0x1f7204fc7470e8a 0x112c298832305a6 0x27545d980150a3a)) (q (w 0x2b3404f871106a6 0x7542c0860b0a82 0x2c6c29881af0fb6 0x2e0464b87ec813f) (w 0x1c6c23f81710c12 0x27c38781db0e3a 0xa6c14e80df0fb6 0x1504391801f053e))) (q (q (w 0x456086c501b2 0xb2c2c5409f8e26 0x209c13a816301b3 0x1c8c00f8713013e) (w 0xc4a04fc725002a 0xadc57c854b0346 0x37e257826f04e6 0x43613a87350e62)) (q (w 0x48e1f7810705f1 0x1ffa099c0150e8a 0x434099812301be 0x1d2a06fc01509aa) (w 0x43600a87ff0fee 0x129c25b88f303c9 0x112c2ec858517b2 0x1bb4337871b021a)))) (q (q (q (w 0x1f6c14e829b0af2 0x15e4369829f01be 0x43627c86ee81bf 0x2f342a681230e19) (w 0x27c39180df104e 0x54389801f0002 0x1c34083819281bf 0x48e14f82750e16)) (q (w 0x1254009c013025d 0x78c437847f0c52 0x220c3a384af0fee 0x4342ef412f8ffe) (w 0x2f641ec858508e6 0x1c7c38d84af0bde 0x19bc566812f0896 0x182c2bc86ed0da6))) (q (q (w 0xa6c14f85810d76 0x5409187db053a 0x18a40098974821b 0x11fc437804703be) (w 0x4e39987350e62 0x36422581070711 0x9bc13a82730026 0x434413862507f6)) (q (w 0x1c8c00f871301be 0x1aec2bc866f013e 0x456086c50b02 0x13ca009c725002a) (w 0x329204fc33709fa 0x14a4335851902aa 0x2b4438982a113b2 0x19bc37b87230b0e))))) (q (q (q (q (w 0x13542a080130af2 0x37e00a8b9e81b3 0x4360aa826d03c9 0x91405c815d04ed) (w 0x1ce45cf80870e9a 0x11c04d81af021a 0x209c0aa86110d8a 0x276423f857d1582)) (q (w 0x1e9c3ba87af0542 0x4c2e3801f0002 0x11e00a80d90a82 0x194428c85030c59) (w 0x9cc5cf820f0d86 0x542e3809504ce 0x140450085e6812b 0x129c15883af101e))) (q (q (w 0x1fc04a88271262 0x1b843628ad10ade 0x173433786ed0dee 0x219c2bc85811582) (w 0x2562c3876d0ede 0x159423984ad0df9 0x6241f9409b802a 0x2e7c2c5860f010e)) (q (w 0x146427c870b0136 0x1bdc0ea82750842 0x2764413866b0dda 0xa842c385c70af2) (w 0x7c06c8047012a 0x7e00a80130002 0x141428386eb0229 0x129c3828ad104e6)))) (q (q (q (w 0x15e4257866f0dda 0x161c3b687710fc6 0x454375849c808f 0x21e0d087a30a86) (w 0x142c3e883b507c9 0x9bc0aa86ed010e 0x6843358341104e 0xa842bc86f70a32)) (q (w 0x21e4ec87230b0e 0x11fc2e684ab00a1 0x68404384fb0f46 0x55413785190682) (w 0x19ac37686f70d76 0x15e42c089d9104e 0x1c8c02382a10b0e 0x1c540098001003e))) (q (q (w 0x2e41f3873e8027 0x16043708767016e 0x7e00a8ac10d8a 0xe3a023c1d501a5) (w 0x1172028c29b053a 0x1aa405b83e11392 0x542c5869f0af2 0x7ac6618742810f)) (q (w 0x2c43ca4095802a 0x34e21a83c08137 0x5438681630e31 0x21c04a839b1712) (w 0x162c34f80b9016e 0x11642dc87f8810f 0x2e2206cc015016e 0x10dc39d8c710736)))))))) (q (q (q (q (q (q (q (w 0x1d3c06c879f173e 0x162c34f80b9010e 0x5405b87130e46 0x5405b837e810f) (w 0x77c0b8805081b3 0x2c013870f19ee 0x1e1c19580310f2e 0x2ec3cc8795013a)) (q (w 0x2dc05c80d30836 0x41c3854051802a 0x4685805108b6 0xe6c0098b890752) (w 0x1a7c05b80b9012a 0x1c8c06c81370b16 0x165c39280870e26 0x14bc268822880a3))) (q (q (w 0x541c68b27002a 0x17ec56d813a810f 0x19bc568805d190e 0x1243ce40958af2) (w 0x36666e8852813b 0x162c30780b7013a 0x1c3c3a98018820f 0xc400cc00b004e)) (q (w 0x41c24486fb013a 0xa842be89d9048a 0xc41958018804f 0x30c5e080e10f22) (w 0x1e9c3a68027086e 0x15f44ec80b7048a 0x6600a82a10172 0x9e07080490f29)))) (q (q (q (w 0x5401385ab0f0d 0x183c05b80d9004f 0x25403540498b16 0xd540fb85770022) (w 0x15542ad839b004e 0x2f405b80490912 0x542e380190176 0x5dc10887a2804f)) (q (w 0x5540708ac70136 0x18442c5860f104e 0x23a024c2450afa 0x38444887a3086e) (w 0x7cc3878c610092 0x1b144ec80bb0172 0x209c13a826f1582 0x12600a82a108b2))) (q (q (w 0x16c428c87e70a6d 0x15dc1e982f707ba 0x12242aa855b0736 0x171c0fb805b10a6) (w 0x15e437b858b0d3e 0x11640248717002a 0x2e44138019004e 0xa840098001016e)) (q (w 0x4e2cb80510e26 0x15a40fb807b19a1 0x209c67f87628033 0x14400987130542) (w 0x9c1598710804f 0x4c38985790cde 0x16c429401380a2 0x9e07480ed016e))))) (q (q (q (q (w 0x25dc009c0130e29 0x146000871a8093 0xe6c1d5835d0829 0x10dc1ea83d707b2) (w 0x1a4407882df002a 0x14438b858b0d3e 0x15c00980491c1a 0x4e00980491c1a)) (q (w 0x126550813f1881 0x1da2028c1e30585 0x98c028407b8cb6 0x23e03280ec80a3) (w 0x1a4434f83df0145 0x17842c586a9076a 0xdc204ac5790b6a 0x1bc38780690f76))) (q (q (w 0x15f432585790cde 0x26e2cb804f0e26 0x19c41ec80490045 0x4043db40498e3e) (w 0xc5c1a084dc813b 0xa84140842f0f62 0x17dc57983db07be 0x19bc024809d0ce2)) (q (w 0x165c05c85790d52 0x4c56086c50136 0x472024c04f0e26 0x166c51f84e5094a) (w 0x176c2ce85a1069e 0x1e4c22084390bb2 0x19bc2fb82a11026 0x13c024878d0af2)))) (q (q (q (w 0x12600a87130026 0x283416b83a50111 0x20fc00581430972 0x18c424f83250662) (w 0x14cc1c884a50df6 0x26e0c280228113 0x1084220881310b5 0xf6438781df0c56)) (q (w 0x1e4a04ec62f030a 0x13c3c6809d019a 0x124044809b0f16 0x12600985af0e26) (w 0x22600a8c610045 0x1f9204dc1010f51 0x1ec04a409d9bfa 0x133a04ac76d0ee2))) (q (q (w 0x29cc2e2859b05a2 0xf64210809b00de 0x1aa43d1808315e6 0x2ca041c0150af2) (w 0x3d404e80d106ea 0x20bc05940a385be 0x15e435480a306fa 0x35c04e40a385be)) (q (w 0x19402f86070146 0x1aa416f8a3103ee 0x1962c5869f0af2 0x7cc38786b70105) (w 0x4c044809500ca 0xf6c11a40838092 0x330c22886e30736 0x1da405b891f18a6)))))) (q (q (q (q (q (w 0x542e385810dc2 0x20e04187168113 0x1e8a04ac0e10ed9 0x38404d409d81c2) (w 0x27433883d90c5e 0x20c0398049012a 0x1c6438b80230026 0x6600c85968047)) (q (w 0x181c1ce8375105d 0x28c42bb805f043e 0x3b4074808f07be 0x1db43b4845105be) (w 0x1a7c30785790d52 0x82c07b40498b16 0x1604305858b0c1e 0x49414787c28107))) (q (q (w 0x4c011804f0092 0x26e01687b0812b 0x1d9204ec46d0f51 0x11a051c0830202) (w 0x11b402d811f1806 0x82c0768d4513b2 0x12405187590f26 0x183c3058095008f)) (q (w 0x8c027858b0b02 0x1b4c17f8624812b 0xa7466740a38af2 0x7dc67b80bd00c6) (w 0x15e43378051110a 0x12043c681310167 0x17fc30380830c6e 0x2ec0a8800f04be)))) (q (q (q (w 0x1c4c1058d450476 0x1c4407680e90066 0x1604307860b0dc2 0x4c2d7848f0b16) (w 0x30e2e380950046 0x1963ae80650eb1 0x37f408785090a25 0x300c23f8491116a)) (q (w 0x20c04487890f1a 0x544007825f0c0e 0x351411d80330176 0x12403280ed01d2) (w 0x183c305861108a2 0x162c2c0857d0da6 0x4c2d780c30af2 0x352024c0950046))) (q (q (w 0x9fc131825f0332 0xa84294846d0d1a 0x15e433787b71c46 0x183c047857d0c22) (w 0x37f2032c20b0b16 0x35c05180190462 0x1ddc3b8807b067e 0xfd404185790d52)) (q (w 0x2ec007806a8033 0x1da46a2819700f7 0x3b407480330032 0x1604307860b0e22) (w 0x4c2d7848f0b16 0x6602480950046 0x1604307860b008d 0x8c02480190b16))))) (q (q (q (q (w 0x8e0a88a0a8033 0x93a023c0b7102d 0x82c56680bb0046 0x2eac184870e8047) (w 0x21c42da4049802a 0xc0a041c01503ee 0x1cac0858179105a 0x82c08f877504d6)) (q (w 0x214c38c816f1186 0x165c305805b016e 0x226018858103ee 0x2004041c3bd0105) (w 0x2dc429816f0416 0x14e40fb859700b6 0x14e404484590062 0x42c6b540898092))) (q (q (w 0xaa04ac3d90222 0xdbc1cd838d03d6 0x1c6404a83bd07a6 0x1a7c02d80b710a6) (w 0x14e42c581f70b2e 0x54044870f0092 0x8dc33182788057 0x5c420780bf190e)) (q (w 0xf8c1058acd0176 0x20c22c880107c2 0x16c05b88530e3a 0x7dc2cb860b0c96) (w 0x14e415a85810afa 0xac044870f0092 0xac08480288057 0x14e404140898092)))) (q (q (q (w 0x17ec32f82788107 0x35142078151046e 0x1c4c1058acd0176 0xf8c0c2870f00c6) (w 0x22438e87190106 0x16c01980b710a6 0x160430581f70b2e 0x12415a802b0b5e)) (q (w 0x15244cd402b902a 0x5c44de87ec8113 0xc5405d871d012b 0x2dc58588530e26) (w 0x165c02d803300c6 0x12429c848f03ee 0x540158bab0e1e 0x11042eb402b9852))) (q (q (w 0x28e00a86d08093 0xbc462984e10495 0x53c0ec81271222 0x39c05e81b91172) (w 0x184432585810c16 0x11041a481710afa 0x49c04a83150836 0x39c05e80bb1172)) (q (w 0x542be864b016e 0x82c602824e8187 0xac2c0860b102a 0x3560948d44819b) (w 0x93a06cc1950f51 0x4a40ee81d91222 0x3d605e80d910da 0x2cac33183e304f1))))))) (q (q (q (q (q (q (w 0x321c3fc80db017e 0x3d43cc86d90f6e 0x1c740b8803d056a 0x184432585810c16) (w 0x3a405d80b70afa 0x162c30780ed00c6 0x106a07ac0150e1e 0x542208d311826)) (q (w 0x41e0ee81b081ef 0x21b4094824f1242 0x18c07a80f70e8a 0x3b44a880b7017a) (w 0x1c740b8881501d2 0x182c2c5860f0e1e 0x1b142be864b0b02 0x1e8a07ac02b0b06))) (q (q (w 0x353443640d981b2 0x15f432580d90213 0x36601e871101e2 0x5c407386ff0185) (w 0x28a4166831a8187 0x1a543448681012a 0xc30085ff0212 0xf1c031805d0412)) (q (w 0x36406180ef0ff6 0x192c07a80f10e22 0x162c2be860f0d3e 0x33438e802b007a) (w 0x2bac36d40038e1e 0x25600a853d181e 0x190a061c02b0e35 0x107c18a84df02da)))) (q (q (q (w 0x11fc2b9856f0736 0x1604370860b0416 0x33600a85830d8a 0x126a06cc0e11155) (w 0x4b4171824f06d6 0x3642c086bb0c16 0x162c30780cd01da 0x30c05b80bb017a)) (q (w 0x162c30780e9035e 0x6b4001871d102a 0x242037c06f0007 0x41c3f7409183e6) (w 0x2443c4878d0506 0x7cc02d806310a6 0x182c05b80bd03ee 0x3a42be864b0b02))) (q (q (w 0xf4048c58b0c1e 0xac037870f0006 0xae1f580c48007 0xe61480031029) (w 0x1062037c01518c2 0xc7c39183d91036 0x2c2c1fa80db0876 0x7dc07b805b164e)) (q (w 0x2dc184852f0052 0x1c3c2c186c502e2 0x162c30780e9002a 0x28dc001871d00de) (w 0x6b438c80150006 0x1b9417e40038e26 0x93c031808480df 0x2162c0860b03ee))))) (q (q (q (q (w 0x834101890900dd 0x21cc127886b0966 0x1dbc3aa876d0252 0x1be2c086bb0c16) (w 0xcc09480630305 0x3ac01d821a8187 0x30c076403b80be 0x17e313865d01d2)) (q (w 0xa400180470b2d 0xdc46540039852 0xde00a89e88053 0x12b416c8a9506cd) (w 0x219c439876d1196 0x2e02023c0150a5e 0x370c38740298052 0x89c27340c3802a))) (q (q (w 0x2ff43f640c58b9e 0x160437085730736 0x5423c40cd802a 0x39e00a836e81b3) (w 0x107a075c0150835 0x5420a40ef802a 0x3de00a892a81eb 0x25b2083c0150aa9)) (q (w 0x544894109802a 0x43600a85a48217 0x229a087c01512e5 0x542244111802a) (w 0x49600a86f28247 0x2f72096c0151985 0x543ec412f802a 0x4ce00a85d28263)))) (q (q (q (w 0x167209bc0150ff1 0x5426b413b802a 0x50600a8892827f 0x1b520a1c0150621) (w 0x5417c4149802a 0x52e2578612802b 0x1f920a7cbf90e1d 0x132449e415b87b2)) (q (w 0xe340a385f10aba 0x6bc0c841478a5e 0x5860c3870e82bb 0x1c3a0b1c1af0a7d) (w 0x22cc38741658386 0x5be562870e82db 0x1c3a0bcc25d0e1d 0x6bc160417b89e2))) (q (q (w 0x5fe0d786a082fb 0x1c3a039c0730e1d 0x4cc38741819876 0x60e393870e8267) (w 0x1c3a03ac0750e1d 0x894387413d827a 0x25604a870e830b 0x1c520c3c0030025)) (q (w 0x308403041898006 0x3c400a8e0c8317 0x383406f8698802b 0x3514019807a831f) (w 0x1ee1aa80e901da 0x93a0c8c87b0015 0xd40f841938252 0xd63b686570fde)))))) (q (q (q (q (q (w 0xa740cbc1931909 0x210411b80350416 0x19bc0ef8cf700a2 0x15f432e864b0af2) (w 0x18aa0ccc5810dc2 0x3543be419d8642 0x15f432e80030ece 0x171c2d781988343)) (q (w 0xc1412741a18342 0x197412281a11c12 0x145c3fa41a18afa 0x46c26a81a1033a) (w 0x350c1a6419d830e 0x48464241a18006 0x82c14e8b170536 0x68e0f78d430eda))) (q (q (w 0x6740d3c00312ed 0x1de428a8b60833b 0xc3be877b0f02 0x2c5a0d7c58b0d22) (w 0x62e704878d0316 0x3514074800f18fd 0xfdc42b41b181da 0x66200ac0150373)) (q (w 0x61c2e385af09aa 0x46c00187150e3e 0x14412f80348377 0x1dc444581df19ee) (w 0x15e433780030ece 0x65a01ac57d0c96 0x98c12f828502d2 0x5a610581a30572)))) (q (q (q (w 0x1c4c05487150316 0x91400181bb01e2 0x6742e385af09aa 0x184432e85790cde) (w 0x46c2c086e10afa 0x241431740a9830e 0x674054848d134e 0x189c01340a9830e)) (q (w 0x26416e40278afa 0x35c579803b0846 0x1e043c280270ef2 0x1354001877d0ef6) (w 0x189c2bc86a90152 0x1c4c2c586910afa 0x1e7c03d80188077 0x189c32e803b005a))) (q (q (w 0x2a426a80030afa 0x275c01f403b8e26 0x1c92017c32b005e 0x18c667402d805a) (w 0x329c0cc403f80ba 0xa84022407b8b5e 0xc38a807b0f6e 0xd626a80350152)) (q (w 0x3d201dc03b030e 0xc542bb89d70736 0x1a443bd87810f7a 0x108407140458b16) (w 0x5ec27c81ab0bda 0x11b43468167016e 0x313416f80450542 0x82c1548df10b66))))) (q (q (q (q (w 0x2a4001834d050e 0x6ba022c03b0916 0x5f46108c4d00c2 0xd3414381a10252) (w 0x197401d848b0006 0xee022857d0c22 0x2a426a802d0e25 0xc067402d8312)) (q (w 0x215421b8e0c808b 0x3c400185ad120a 0xb401dc1870076 0xb601d8187006a) (w 0x19c201ac0110931 0x1ea43db8793098e 0x15e435484d50f3e 0x1e2201dc58b0d22))) (q (q (w 0x45c0358543006a 0x27642c086bb03ea 0x165c05e81f704be 0xd62bc866f0a52) (w 0x23c04c8485193d 0x2f401a87a30f1a 0x160435d86270b2e 0x97c0bb8209048e)) (q (w 0x27640aa857d0c22 0xa842bc866f0a52 0x9c26a803b006b 0xb40c380a90b5e) (w 0x1c4a01dc7130312 0xee122803b0122 0xc3be80e10ef1 0x1edc08b879280c3)))) (q (q (q (w 0x13540138061006a 0xb405481870b5e 0x27ac18440278e26 0x69c013c03b004e) (w 0xfdc21b8854805b 0x3c40018e0d0d32 0x61c01680270312 0x28d40448d20804f)) (q (w 0x9e0498026805b 0x1dec3bc81010f09 0xee07087a8806b 0x1cec132832f0c39) (w 0x1da2030c5790cde 0x2c2035c76d199a 0x383203dc54d01c2 0x2d4013409181be))) (q (q (w 0x2a60ef8512804f 0xc3b380190ed5 0x164a058c003050e 0x1b8c667847f00a6) (w 0x314c05e802304be 0x197431380e90496 0x82c2c186c50afa 0x165a05ac5810dc2)) (q (w 0xc3bf81fb003e 0x1cdc0ab401f804e 0x7c00c854d01a6 0x82c2c086e10006) (w 0x2bca00fc0270162 0x1dfc27d809900e2 0x1dec3c287810ef2 0x15e436986a90efa))))))))) (q (q (q (q (q (q (q (q (w 0x1e6408b878680e3 0x7c03880030032 0x9c00180c30162 0x198405e835e8033) (w 0x351412581510c86 0x1624105857d0cba 0x160c362858700a6 0x11fc2b983a10ade)) (q (w 0x7e10585810dc2 0x7c154804902ad 0x40c23f820b014a 0x646b8834d0e26) (w 0x9c2c086e10006 0x1e2c09587a08033 0x1aa43cb87ab0f5e 0x792029c5790da6))) (q (q (w 0x9c036407184c6 0x26635587a280db 0x1b8421a806d02ad 0x1c4c10580190b02) (w 0x18414c870a80db 0x97c0f081b0814b 0x28c36188270c4a 0x15f432e86270006)) (q (w 0x2942bc866f00a2 0x1b40c480190e3e 0x3c05a40198e26 0x19bc02880ed1a8a) (w 0x15f432e86270af2 0x28e2d787150136 0x61c05180650f19 0x1c4c01380030e2a)))) (q (q (q (w 0x1c9200cc01900da 0x1c7438d80f9003e 0x6403687130e2a 0x21e200cc003004e) (w 0xaec45b862d041a 0x97c01c81b70336 0x4a425784b30aae 0x1dbc3b387711116)) (q (w 0xc3b6886710e6 0x192c2bc866f048a 0x160437086bb0afa 0x2e0200fc019004e) (w 0x7ec43a886d0a86 0x9143be87810efe 0xe40cc87aa8073 0x160c3628019003e))) (q (q (w 0x15f432585810d76 0x1ebc2d78003004e 0x7c01c87ab1a4a 0x1aec2c186c50032) (w 0x9c2be864b0b02 0xadc58b40658006 0x82c207812910da 0x71427c8d3080db)) (q (w 0x37444181df1082 0xa6c14e806d0f46 0x82c01c8065081e 0x1b4c1228003003e) (w 0x15f432e864b0af2 0x160c36285810d76 0x7e2e38019004e 0x192c00180390ecd))))) (q (q (q (q (w 0x1b142c086bb0afa 0xe600c80270b06 0x9c122806f0ee1 0x99c6a140658032) (w 0x19bc3d587a102d2 0x15f4308865d0af2 0x6401385810dc2 0x7c03285c70072)) (q (w 0x28e0b882ec80df 0x6400f806500de 0x1b404e401f8072 0x1e82036c20b02e2) (w 0x1b6105806d0326 0x6401c801f00ca 0x9c2be864b0cba 0x2f400780228033))) (q (q (w 0x3e6a280ed01d2 0x3a00fc0030001 0x123c2be865d0c4e 0x69c007c0190e26) (w 0x8c00a80008047 0x600780190006 0xdcc25184ad13c9 0x383400980570246)) (q (w 0xc3c287810efe 0x7c00c401581e2 0x10840dc88548073 0x1c7c39282a111ee) (w 0x8c00a80390e3a 0x36fc20280030e26 0x3c07880010032 0x601385790dee)))) (q (q (q (w 0x11042ec8585027d 0x221405c87850e7e 0x1e043bf819502e2 0x9c00080030ece) (w 0x329c05987b0801f 0x1edc26587aa802b 0x321200ac20b002a 0x33dc12f829d0166)) (q (w 0x15e433780510fee 0x1b8410585c70b5e 0xa7463d40238b02 0x93c05e80bb0536) (w 0x8c3d58885081e 0x197424787130416 0x15f40078019003e 0x1c4a00cc001004e))) (q (q (w 0x40078019002a 0xac40e2400f804e 0x21146db401589f6 0x9c051871c8033) (w 0x3c00081890e26 0x9146f080c48003 0x712007c001004e 0x15e412f82b10da6)) (q (w 0x34940ef884119ee 0x3c0798488803f 0x1fd2011c187004e 0x160c3628b8109f2) (w 0x3c23e80230e3a 0x1c4c0008027030e 0xe601d8792801f 0x1edc3d588f31091)))))) (q (q (q (q (q (w 0x2fb408583968077 0x8e4100856880a3 0xa8427d86f90036 0x1c7c38a87250e3a) (w 0x400181870b5e 0x601380230e26 0x77c39288490e39 0x4013800f0e26)) (q (w 0x624007803b0312 0x601387130002 0x19741228c07162d 0x75c3f7400f8afa) (w 0x5d428f401b82d6 0x15f4308847f004a 0x82c2c186c50d76 0x8e13185810dc2))) (q (q (w 0xa2012c0730001 0x1df40fd81710252 0x160c36286bb0efe 0x3c01240298b02) (w 0x197406a400f8e26 0x49c45a403b8afa 0x2ec05e824f053a 0xec3d083c7081e)) (q (w 0xee105857d0cba 0x1962be865d0325 0x3c12f82630075 0x171c01380030052) (w 0x34d2007c0250e26 0x3c07287f50aa6 0x147a007c1870002 0x13c00740298036)))) (q (q (q (w 0x8c3d4400f8002 0x59c5b28e188047 0x8c4ec846d03aa 0x82c0c4809b10fa) (w 0x15041228ba50e26 0x16bc013800f0002 0xab42d34023830e 0x15e433782bf0fb6)) (q (w 0x328201dc5810d76 0x6c01d825f04c6 0x219c3b687770252 0x1504001876f0ece) (w 0x1aec2be864b0002 0xee013800f0b02 0xec036c06d0e29 0x19740c385af0046))) (q (q (w 0x3c001857d0c96 0x10201dc1a7004e 0x8c000806f8006 0x1ac1c680468047) (w 0x401d824510ce 0x9c00785810d76 0x1974011806d0046 0x3c001857d0c96)) (q (w 0x23242584023804e 0xee0168089174a 0x41c39f8097152d 0xd40748d61016e) (w 0x4001877b0026 0x15f431380230912 0x4e3898027001e 0xe4011803b0001))))) (q (q (q (q (w 0x61c011800f00c2 0x1c4c0008ba50026 0x15841a38108806b 0x1c2c01682d1070e) (w 0xd0c2b0402d974a 0x132407582d7068e 0xf641cf85c50842 0x1224016810708a2)) (q (w 0x8c0008ba50dee 0x2dc4ec81d50532 0x1c4c01385790b2e 0x2e940098187006a) (w 0x37c3a740138002 0x1ec38b402d80c2 0x1c4c14c80230002 0x42a6802d028e))) (q (q (w 0x6240c38027001e 0x4e00980238e26 0x1bfc00d81db007d 0x1ec46cd87a90fde) (w 0x9c007857d0c96 0x6e0c480130e26 0xb63cb81010f15 0x103c10482470d15)) (q (w 0x394297802d02e2 0x97c15080010026 0x15e4337801b0a52 0x8c0c48713004e) (w 0x14bc4648aa88027 0x8e0d380128037 0x6240008003031d 0x1c92009c0230026)))) (q (q (q (w 0x13e45ba81d51092 0x160c36287131702 0x940bf847d0e3a 0x9c0078001048a) (w 0x60c481870026 0xc430c400f8e22 0x1bd437385928027 0x8dc031805d190e)) (q (w 0x2b0467b81f70dbe 0x219c445800b00f2 0xdc2d780010006 0x61c006871f0186) (w 0x1f2011c031001e 0x1c74005817100f2 0xa6c14e805d0142 0x33dc42080550c96))) (q (q (w 0x77c00080030afa 0x30c018800d0e3e 0x8c0c38037001e 0xfb2011c1890b8e) (w 0x7dc42786e500f2 0x1db443387770016 0x8dc2c086bb0ede 0x96061884119ee)) (q (w 0x1746cd8b0f0c99 0xa7465380a100f2 0x8dc012800b00aa 0x15f467b88410c96) (w 0x30c0ef80010006 0x1c7c01b81890046 0xc40078187001a 0x61c00680128003))))))) (q (q (q (q (q (q (w 0x3c01b80010912 0x3611b80148003 0x69c000cd590001 0x608c8001008a) (w 0x200c38e400f8e2e 0x12b45f087e48027 0x1af438e847f092a 0x438b82df0b1e)) (q (w 0x5638d81870236 0x1c6c00a80e1001d 0xc2407980010612 0xfdc028400f8002) (w 0x25dc70688570246 0x61c07880010006 0x6007806f001e 0x102c1dc400384f6))) (q (q (w 0x2540868190801f 0x465c80750656 0xcac230848b0ffa 0x3c14a40158002) (w 0x3e000808d0002 0x8e162816501c9 0xa4404687e1169d 0x8e000802304a2)) (q (w 0x283c2208d3f0b51 0xaac2c840258002 0xfec15787ed0676 0x1eac04c8a8910be) (w 0x1d843d187b50e92 0x163c35e85790cde 0x19b419485de804f 0x283c220812d106a)))) (q (q (q (w 0x3b2016c0010192 0x54c579403586b6 0x1bb46ea81a48073 0x151c02587a68077) (w 0x9c01d871108a2 0x59c2bc80250e2a 0x27fc2ee40258b8e 0x50c5078441025a)) (q (w 0x2efa013c0010192 0x30c01240398072 0x4475811b0046 0x30b40168026804b) (w 0x9608d8023004a 0x1c8c38a8d030785 0x30b42bc866f077e 0x19f2013c0010046))) (q (q (w 0xb600084f9129a 0xe4c0f18b07033d 0x27c01684f315f2 0x1b1c2bc86d3095e) (w 0xfea016c47f0b1e 0x1d743a287890072 0x19bc391802b005a 0x456e85790d52)) (q (w 0xabc1f480ac8057 0xfec5448957060e 0x1ed43a481c90132 0xac3b0878d0f46) (w 0x15e4354866f0076 0x1c54128858f0d7a 0x2b7461685c700a6 0x9456e80270002))))) (q (q (q (q (w 0x8e000811b0046 0x13742108315025d 0x1e9c3d484fb0bce 0x7fc35a80cd08fe) (w 0x163c36380c9141e 0x9600085810dc2 0x9e3d386e50f71 0x380c3f6803512e9)) (q (w 0x1af42be862708fe 0x1e22015c58f0d8e 0xac016c7a9067e 0x1fb41ab80ec8057) (w 0x1e343db80991bfe 0xae2be86270056 0xaa013c0270f69 0x9438680271aa2))) (q (q (w 0x30c0b3871d0e32 0x1e54618885e804b 0x33140ea852c804f 0xae1df886f023e) (w 0x161c4668add0e19 0x1c8c01587a909f6 0x1bdc369871f0002 0xae2c786bd0af2)) (q (w 0x2aa01acadd0001 0x118c08f81d50116 0x15e436984af10de 0xb6016858f0d7a) (w 0x80c46683e913c5 0x35c4ab84ed1512 0x1edc04c86b50bd6 0xb43b0878d0f46)))) (q (q (q (w 0x1af42bc86f70d52 0xb62c086e10b1e 0x1e443da8d7f15e5 0xd43868d51005a) (w 0x1aa438e87190056 0x46c01180250af2 0x1c6c23f80cc8047 0x40648a0f03fe)) (q (w 0x3a46c780ec804b 0x2015c649062a 0x9438e402d80b2 0xcfc3a2402582ce) (w 0xe639286e50f12 0x38b46ff403b82ce 0x9401d87b70e92 0x1c640d6871d005a))) (q (q (w 0x3aa012c0c30236 0x10843f6831500ee 0x1e4c3d48af308fe 0x201dc5790d52) (w 0x11603b803f852a 0x2c2a012c1ad004a 0x13ec02d84dd062a 0x189c01587a901da)) (q (w 0xae2c786c70afa 0x2013c0270f2d 0x6340004047842a 0x14665c80008097) (w 0x2029c3ad0001 0x32400040558196 0x186148800080b3 0x2035c2970001)))))) (q (q (q (q (q (w 0x884000406d8526 0x1d6475800080df 0x203cc1610001 0x16dc000407b8aa2) (w 0x22e0b7800080fb 0x185a046ca550001 0xc30d40958006 0x26e0978000812f)) (q (w 0x204ec7d50001 0x19f4000409f8302 0x28e0a280008143 0x2052c1330001) (w 0x1ff400040ab8fe2 0x2c60c18000815b 0x2021c0430001 0x6a40004017802e))) (q (q (w 0x2d63e280008167 0x205cc0030de9 0x29c00040bb827a 0x2f61fe8000814f) (w 0x2062c85d0001 0x50400040c9830a 0x34e52980008197 0x206ac1050001)) (q (w 0x50c00040c18182 0x35e00181728003 0x17a033c00300cd 0x46c38e40038006) (w 0x45412f87da80bf 0xb3c3bc87590a8a 0xf7c1ed8af30bc2 0x53409d84510842)))) (q (q (q (w 0x13fc18a8b7b023a 0x217c3f684f909fa 0x59c2bc86a908fe 0x17c03a80250e36) (w 0x8e06180230872 0x2dc1eb839b0221 0x1e543c380e905be 0x15f4313871f0046)) (q (w 0x1e408d858b0d3e 0x108404d40238186 0x218426e8af3062a 0x1aa401c803b09f6) (w 0xe62c786c70af2 0x8342f080950e11 0x16404d80cd0842 0x15f4313808f01a2))) (q (q (w 0xee3f68319062a 0xf2c49b8ad300e1 0x140c01d87491b06 0x1e8c3db809910be) (w 0xe43b087810f1a 0x9c2bc86f70cde 0x9408d805f0046 0xaa2011c0c302ce)) (q (w 0x192437283150002 0x1c7c38e8c2d069a 0x9408d81670046 0xd461680448003) (w 0x3a405b803e8047 0x940008022804f 0x14c1d4828c8003 0x36c0104023818a))))) (q (q (q (q (w 0x1e5407087868043 0x30c0108718804b 0x12345a740218002 0x1e84263878a806b) (w 0x124c1ad87888073 0xe427d80bd09ba 0x17a45d8801101ae 0x2dc088839b0aee)) (q (w 0x1aa407480ed08a2 0x1a3c2be86270af2 0x94388858f0d8e 0x1d401a807902ce) (w 0x408d80c30042 0x46204862a8003 0x60d680010089 0xc54077801d04a5))) (q (q (w 0x1cdc04087ed023e 0x34c02a87970f8e 0x2b405380c5024a 0x7603c81670e3e) (w 0x1af43cb88030f29 0x2e2439740218b1e 0x1ec00581790736 0x1a7c010806f0df6)) (q (w 0x4943ce87870b16 0x1c7c08d8489003a 0x1aa00ec0790002 0x29c069800b00aa) (w 0x200c3cb40218062 0x4943ce87950f0e 0x2b438f858f0d7a 0x46c000801d0042)))) (q (q (q (w 0x8609a8042803b 0x314069805500d9 0x7403a807901aa 0x15400540258002) (w 0xd601280608017 0x9401f804d013d 0x400e8035002e 0x2f542b6400180e6)) (q (w 0x1e9a00bc75f0eca 0x7fc035401d88d2 0xd66c58860804b 0xe603a80d50189) (w 0x176a01dc15f0001 0x11621a86b1021e 0x1af438d80130e45 0x1cc38f80350b1e))) (q (q (w 0x1a7c1e983d9008a 0x4442c5839b074e 0x22c0b38051018a 0x4e01f80010076) (w 0x1c01f80510261 0x1e045803b0026 0x20e416b82e901cd 0x10c41d28c708027)) (q (w 0x318c43d8012806b 0x5401f84890046 0x401a83bf0062 0x5600380c88027) (w 0x8e2c583d91af1 0x1165e083330ab9 0x92c2bb826713ed 0x1c8c2be865d0e22)))))))) (q (q (q (q (q (w 0xb1400281110736 0x3940b2806d03fe 0x1c009811b002a 0x1b9438d4007807e) (w 0x4e392871f0e3a 0x31a003c077000d 0x24442b401581e2 0x14e02c8e0c809b)) (q (w 0x221c38d815b10a9 0x461480f10e2e 0x139a003c03b000e 0x3c05d40118022) (w 0x3e02880a3029e 0x14621c84351031 0x59c38f802b0e39 0xefc631890500a2))) (q (q (w 0x9c000848b001e 0x9e003858b0c1e 0xfc0b384350025 0x4441cd8139008a) (w 0x3c045858b0d3e 0x1cc00080270916 0x59c01f400f80ee 0xe5c25e8a7c804f)) (q (w 0x2f0402283430162 0x37c40af807318e2 0x14064402b81ca 0xc2c2df84bd0222) (w 0x57c01586f100da 0x2312002c0e51be2 0x1574378803f00ea 0x3940b6807d000a)))) (q (q (q (w 0x160008007001e 0x241407b839b0045 0x1dc0008007000a 0x2ec1638014800b) (w 0x36442a882d0092 0x3662007c0f104e2 0x3c405a800f07ee 0x400380050916)) (q (w 0x45ce804c801f 0x366200ac00501e2 0x3c405a8e0d0292 0x1400a800f0002) (w 0x2340354005800e 0x3e05a8e0c800f 0x1b402385a900dd 0x5603a811b000a))) (q (q (w 0x540b3811b0025 0x5601f80050156 0xe404680a504ad 0x8e002802100ea) (w 0x10a003c0b3000d 0x274003806b0c8a 0x400a80210046 0x6039803b000a)) (q (w 0x1401e805300ee 0x111a000c0f30002 0xdc2c788371142 0x4a002c1670002) (w 0x284002802d02ce 0x1e29a802e800b 0x4e101825f0491 0x193405f8c871b5d))))) (q (q (q (q (w 0x4a42c788370dfe 0x860b3806a802b 0x7fc1068203002a 0x1df4094824d049e) (w 0x200ac5810c16 0x7fc0104023980e 0x54011824f036e 0x182c2c788370e22)) (q (w 0x5638f80010b02 0x240ae4005800a 0x1acc49c822b06a2 0x1852004c03f00da) (w 0x2010c0050a22 0x8346434023980a 0xae3d78adb0c9e 0xac016c2fd0b95))) (q (q (w 0x163c41b86ff0fde 0x4e2c0860b0026 0x2efc0cd801d0a3d 0x7dc0d987db0c4a) (w 0x163c35e85410026 0x932009c5810dc2 0x8c00987a704ce 0x42c0860b0b8e)) (q (w 0x2401087150e22 0x288a009c001000a 0x7600086a303e6 0x47417e814d0109) (w 0x7ec09480fb1196 0x171c3be87570efe 0x1c72010c58f0d7a 0xa2011c129005a)))) (q (q (w 0x6cc38e87db08fe 0x16bc2a0802303ee 0x1b842c786bd106e 0x1c442e3871b0b02) (w 0x24009801d0042 0x26002848b0002 0xbf2009c0930009 0x11fc2e58a89010a)) (q (w 0x4a42c786bd0f62 0x15bc0ff806c803b 0x1604370871d08fe 0x1c8c000801d0b0e) (w 0x1d8e36 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,15975393834818532139040),(2,8855473083362518974579),(3,1135039063265132751),(4,76473044412653300257546272),(5,10403004550),(6,61147023404446352143336132103339712560),(7,123707944337441),(8,1139547610090266738),(9,8671005642625423458419),(10,8855473088860211331187),(11,7505115550092952816780514607906870),(12,1139547608815567002),(13,76171514199766513856708815),(14,623996741834759904638469070880),(15,309519165960705304820040720416),(18,11409768499),(19,1261611),(24,1695883),(26,123709353574514),(27,1925327),(30,1581239),(31,1392794),(32,16174809121),(37,15771984011),(39,1974503),(43,1013423728498024481),(44,1286299),(50,56628540227631),(51,4206150413571573800992),(54,1458330),(55,12282388594),(59,1269792),(65,1040445319886340128),(67,623996742093032377857737351310),(68,136903493099634),(75,4206235996806088712202),(77,14765605021),(83,13893034119),(84,13577312604388730609711),(86,1499250),(87,2535600816102105108162437013962792),(92,1992482575180009390086),(96,100616723734642),(101,129207381893277),(103,123708951232545),(105,100617327558790),(107,15975393808429112098822),(109,8120967200),(111,132506251927705),(114,238),(127,9298086840439994327101),(133,123709555318944),(137,111234457600773039487164461),(138,222104838832168),(140,1974479),(155,84668905619488),(165,4464621029224144486425),(177,8855513644349823500335),(224,284742833684348255816680292358),(228,9150666030035837517881),(249,5301985312),(251,262158),(270,1310784),(356,132504104632480),(359,222656742391880),(388,13824811040),(400,1139547609755123826),(456,129208120270962),(460,1139534411521564825),(469,1013428677374115997),(485,792357796324581029851909455904),(512,1585333595798208544),(515,72544035498842526943928352),(518,136904366006386),(532,31132791689943105130586126),(546,5030631855191235327246594361122848),(568,15033966625),(582,139104933027954),(597,113652235457531251960594505),(606,134704335839346),(607,891425031574052344718489354278),(627,1139547610090717298),(629,111225787599529898595065903),(653,9187582057624152670322),(698,1058473471284658290),(699,671814),(700,413),(702,432),(704,420),(709,428),(711,424),(715,262170),(719,9335174030109561127026),(734,15200626076826045120544),(743,1139547610090455154),(771,224851335921670),(773,3449143),(786,35738154827808),(789,139104932823154),(791,139104932790386),(806,26391433527334),(811,463901001410535438),(821,563016481593065532),(826,3547457),(833,3318087),(835,927841582420713487),(862,3481959),(880,3449203),(912,136352328237113),(916,1116998272919207993),(943,8634112154473641828406),(989,131954280636463),(1015,11142297321521979711530),(1019,11806425149669892284448),(1036,1013430876934668495),(1038,3514721),(1050,139102114128026),(1051,3481903),(1056,508942495779250208),(1067,12886147105),(1083,15101075609),(1091,14832631841),(1104,13824811023),(1159,1914056233065988110),(1187,123709622419609),(1211,15033958433),(1244,1842040971433844776),(1306,136903761952921),(1371,1581105),(1450,100615582834826),(1514,9150404784419448447030),(1539,126456051392551),(1555,1008919572671488015),(1556,1581089),(1558,123158188490785),(1560,9298240005718076661856),(1564,1837537373954220104),(1603,222654258888719),(1659,508942496047685664),(1678,37782510950181813489213480),(1708,1892559),(1764,128650578813027),(1798,12886179873),(1799,614090803299299220424373952544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1d6c1198c390cd5 0x1a1c04380b90c0e 0x7dc02d806300ba 0x2f542b784ab00fe) (w 0x5c3b2875f0ec6 0x1af4370801d0eba 0x15e42c785810dda 0x2400280010026)) (q (w 0x5e03280008013 0x125c25f81590499 0x321c3608dc90252 0x16bc2a08017041a) (w 0x1604305858f0d7a 0x4c38d81f70002 0x2638880050012 0x1407882c90081))) (q (q (w 0x2adc3f740058012 0x59c38d858f106e 0x1932004c001007e 0x243c2c740138252) (w 0x59c0128016803b 0x5a009c0010026 0x18c002822f0382 0x1c540eb81db00ba)) (q (w 0x2438d801303ee 0x102002c7110002 0x52004c0051852 0x2400280f1058e) (w 0x44c08a400580ee 0x14e445040098d82 0x7dc002800101ca 0x12ec68e8400800b)))) (q (q (q (w 0x33dc0548381001a 0x20740ef84eb0fee 0x1b4c2be86750b16 0x2009c4fb0af2) (w 0x1b4c00640158612 0x362bc884119ee 0x5200bc0370029 0x34c03640219ab2)) (q (w 0x54018800b0062 0x1400a80a7000a 0x14078821c800b 0x164013801c8017) (w 0x77c0078c2d184e 0x3f415a80f10e3e 0x10400080050016 0x1407882c7000a))) (q (q (w 0x3e70680048017 0x3a00ec9770009 0x74005800500ae 0x1e5a002c0051852) (w 0x392005c79f001a 0x14056400d82c6 0x5642b8014801f 0x52005c1df0015)) (q (w 0x4a40a5401d806e 0x1d5c3c0877d0f06 0x8e39484070e5a 0x15f2012cd590029) (w 0x1d5c3be80278006 0xa600280ad0002 0x4441a83210bb1 0x9400e8489091a))))) (q (q (q (q (w 0x940118005002a 0x7600280ad0002 0x215c00e81190029 0x1e1c88006803b) (w 0x4002826500cd 0x1428d85c28047 0x1cd427d801e804b 0x4011873b0e66)) (q (w 0x123c00280ad0e22 0x5400e80070e2a 0xa4003c04f000a 0x8c0138730802b) (w 0x1c6a00ec0050002 0x15f400280010006 0x2b400e87108047 0x215c0038015000a))) (q (q (w 0x7cc0018788800f 0x5600080050afa 0x200ec4bd0b85 0x8a013c005004e) (w 0x1c01e87110042 0x32a003c0071852 0xb3c0044021887e 0x1b4c2de83df07b6)) (q (w 0x15e4041826304be 0x123c0ef884119ee 0xae4bb80168053 0x12c12b8b55000d) (w 0xb6002806f0182 0x1a43dd84290e35 0xc041b985750e2e 0xcac16b83ab0616)))) (q (q (q (w 0x8404d8035128e 0x3c4000843700b2 0xb401580df0e22 0x1400b8e0d000e) (w 0x28d421e862a802f 0x8600380050c5e 0x139c31783f90b3d 0x3fa015c005000e)) (q (w 0x6d431283cb0052 0x7dc337806301ae 0x140f985790afa 0xb601080010b5e) (w 0x30c43cf801f0f31 0x123c0008021005a 0x243db401f809e 0x1a1434186251372))) (q (q (w 0x15dc06b82e5036a 0xcc04b86d300c6 0xf7c1ed826304be 0x165c2bc857d03ee) (w 0x140f9813700ce 0x164068848f0b5e 0x1e62004c0210002 0x401080090016)) (q (w 0x13c00f848f0b5e 0x2e00680008013 0x1c00c83f90039 0x139c008800b000a) (w 0x2e24480050b9e 0x1e843d480130f45 0x400580270f2a 0x6c00a400b8012)))))) (q (q (q (q (w 0x1224206800b0056 0x5c00287150012 0xa422240098e22 0x19c06d81f30392) (w 0x1c5470780050002 0x13c38880090002 0x439080668017 0x99c3d3400d800a)) (q (w 0x1c542be80670006 0x240058001000a 0xe4bb800f0e22 0x2638a800d0e21) (w 0x22401284331031 0x1400081f71142 0x24001800707ee 0x2e01187108013))) (q (q (w 0x1c440318c0701ad 0x24002857d03ee 0x42c01240058002 0xc00380f107ee) (w 0xcd44a34009800a 0x4841b980af08f6 0x1c9412684eb09f6 0x1eec390871d0e46)) (q (w 0x182c38a871f110e 0x242bc85810da6 0x383406f80f10732 0x5c0008003000e) (w 0x195a004c0050e22 0x33c450871b0f76 0x383406f87110002 0x240018007000a)))) (q (w 0x11c40fb4003801e 0x356400180011142 0xc01e800a8003 0x21dc00184710002) (w 0x70006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h11 h31 h55 h59 h61 h72 h79 h92 h94 h95 h107 h109 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2573632 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1236,(R u109 Z2303 109),Z3321⟩,⟨(R u65 Z434 65),Z1455,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3644⟩,⟨Z793,(R u98 Z1826 98),Z2761,Z3882⟩,⟨Z1057,Z2028,(R (R Z2961 u123 123) u125 125),Z4075⟩⟩,⟨⟨(R u65 Z127 65),Z1274,Z2329,Z3463⟩,⟨(R (R Z563 u79 79) u107 107),Z1504,Z2627,Z3724⟩,⟨Z922,Z1881,Z2795,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u18 Z1089 18),(R u43 Z2080 43),Z3004,Z4153⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1334 82),(R u109 Z2365 109),Z3525⟩,⟨Z650,(R Z1630 u31 31),Z2678,Z3799⟩,⟨Z962,(R u34 Z1922 34),Z2859,Z3949⟩,⟨Z1158,(R u98 Z2152 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z1158⟩⟩,⟨⟨Z316,Z1398,(R Z2460 u47 47),Z3582⟩,⟨(R Z720 u94 94),(R u43 Z1764 43),Z2729,Z3837⟩,⟨(R u82 Z1009 82),(R (R Z1983 u47 47) u55 55),(R Z2909 u128 128),Z4046⟩,⟨Z1197,(R u43 Z2229 43),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,(R u109 Z2309 109),Z3328⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3665⟩,⟨Z819,(R u98 Z1836 98),Z2769,Z3886⟩,⟨Z1064,Z2042,Z2972,Z4108⟩⟩,⟨⟨Z139,(R Z1283 u81 81),Z2344,Z3488⟩,⟨Z595,Z1510,(R Z2645 u123 123),Z3758⟩,⟨Z935,Z1888,(R Z2805 u114 114),Z3923⟩,⟨(R u82 Z1115 82),(R u109 Z2109 109),(R Z3015 u114 114),Z4157⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1363 u31 31) u59 59),Z2370,Z3542⟩,⟨(R u109 Z654 109),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2690,Z3810⟩,⟨(R Z966 u81 81),(R u98 Z1942 98),(R Z2880 u55 55),Z3957⟩,⟨Z1168,(R u98 Z2160 98),Z3195,Z1168⟩⟩,⟨⟨(R u15 Z320 15),Z1403,Z2466,Z3595⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),Z1779,Z2736,Z3849⟩,⟨Z1025,Z2006,Z2921,Z4053⟩,⟨Z1212,Z2235,(R u63 Z3266 63),Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1259 u17 17),(R u109 Z2317 109),Z3339⟩,⟨(R u65 Z452 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2598,Z3686⟩,⟨(R (R Z827 u72 72) u79 79),(R u98 Z1841 98),Z2781,(R (R Z3901 u8 8) u72 72)⟩,⟨(R Z1072 u81 81),Z2054,(R Z2990 u50 50),Z4112⟩⟩,⟨⟨Z194,(R u18 Z1290 18),(R u109 Z2356 109),Z3495⟩,⟨(R Z615 u92 92),Z1515,Z2653,Z3763⟩,⟨(R Z940 u17 17),(R u109 Z1898 109),(R u127 Z2841 127),Z3934⟩,⟨Z1130,(R u34 Z2122 34),Z3087,Z4161⟩⟩,⟨⟨Z244,Z1381,Z2381,Z3559⟩,⟨Z671,(R u98 Z1735 98),(R Z2697 u114 114),Z3823⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z2885,Z4031⟩,⟨(R Z1180 u95 95),(R (R (R u43 Z2191 43) u47 47) u59 59),(R Z3201 u61 61),(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1411,Z2476,Z3615⟩,⟨Z777,(R (R Z1796 u97 97) u107 107),(R Z2748 u125 125),Z3861⟩,⟨Z1038,Z2010,(R (R Z2935 u59 59) u61 61),Z4061⟩,⟨Z1223,Z2265,(R u63 Z3270 63),Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1265,(R (R u109 Z2325 109) u125 125),Z3446⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3716⟩,⟨(R u82 Z907 82),Z1868,Z2788,(R (R Z3909 u8 8) u72 72)⟩,⟨(R u18 Z1077 18),(R Z2063 u72 72),Z2995,Z4137⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),(R u109 Z2361 109),Z3505⟩,⟨(R u15 Z621 15),Z1618,Z2664,Z3774⟩,⟨Z951,(R u34 Z1910 34),(R u127 Z2849 127),Z3938⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),(R Z3094 u59 59),Z4167⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1391 u92 92) u123 123),Z2435,Z3575⟩,⟨Z710,Z1746,(R (R Z2721 u55 55) u61 61),Z3829⟩,⟨(R u18 Z985 18),Z1965,Z2892,Z4038⟩,⟨Z1186,Z2223,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1186⟩⟩,⟨⟨Z406,Z1420,(R Z2486 u128 128),Z3632⟩,⟨(R u15 Z783 15),(R u34 Z1802 34),Z2753,Z3874⟩,⟨(R Z1048 u17 17),Z2016,Z2948,Z4067⟩,⟨(R Z1232 u72 72),Z2269,(R u63 Z3274 63),(R Z1232 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1239,(R u109 Z2304 109),Z3323⟩,⟨(R u65 Z437 65),Z1464,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3649⟩,⟨Z796,(R u98 Z1827 98),Z2762,Z3883⟩,⟨Z1058,(R Z2034 u8 8),(R (R Z2964 u123 123) u125 125),Z4077⟩⟩,⟨⟨(R u65 Z128 65),Z1277,Z2341,Z3464⟩,⟨(R (R Z564 u79 79) u107 107),Z1506,(R Z2641 u123 123),Z3745⟩,⟨Z924,Z1882,Z2799,(R (R Z3916 u8 8) u72 72)⟩,⟨(R u18 Z1094 18),(R (R Z2089 u33 33) u45 45),Z3007,Z4154⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1337 u92 92) u94 94),Z2367,Z3536⟩,⟨(R u109 Z651 109),(R Z1631 u31 31),Z2679,Z3800⟩,⟨Z963,(R u98 Z1932 98),Z2872,Z3952⟩,⟨Z1159,(R u98 Z2154 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z1159⟩⟩,⟨⟨(R u15 Z317 15),Z1399,Z2462,Z3586⟩,⟨(R Z721 u94 94),(R u43 Z1766 43),Z2730,Z3842⟩,⟨(R u82 Z1012 82),(R (R Z1984 u47 47) u55 55),(R Z2910 u128 128),Z4048⟩,⟨Z1200,(R u43 Z2230 43),(R u127 Z3260 127),Z1200⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1248,(R u109 Z2311 109),Z3333⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3666⟩,⟨Z822,(R u98 Z1837 98),(R Z2776 u50 50),(R (R Z3895 u8 8) u72 72)⟩,⟨Z1065,Z2043,Z2977,Z4109⟩⟩,⟨⟨Z176,(R Z1285 u81 81),Z2345,Z3489⟩,⟨Z598,Z1512,(R Z2646 u123 123),Z3759⟩,⟨Z936,(R u109 Z1892 109),(R u127 Z2834 127),Z3924⟩,⟨(R u82 Z1121 82),(R (R Z2114 u97 97) u107 107),(R Z3016 u114 114),Z4158⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1364 u11 11) u31 31) u59 59),Z2371,Z3543⟩,⟨(R u109 Z663 109),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2691,Z3813⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),(R Z2881 u55 55),Z3958⟩,⟨(R Z1176 u95 95),(R u98 Z2161 98),(R Z3198 u61 61),(R Z1176 u95 95)⟩⟩,⟨⟨(R Z323 u8 8),Z1404,Z2468,Z3596⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1791,Z2742,Z3854⟩,⟨Z1027,Z2007,Z2932,Z4056⟩,⟨Z1213,Z2240,(R u63 Z3267 63),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1260 u17 17),(R u109 Z2320 109),Z3341⟩,⟨Z497,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2610,Z3692⟩,⟨(R u18 Z890 18),Z1850,Z2782,(R (R Z3902 u8 8) u72 72)⟩,⟨(R Z1074 u81 81),Z2058,(R Z2991 u50 50),Z4113⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1293 18),(R u109 Z2357 109),Z3496⟩,⟨(R Z616 u92 92),Z1516,Z2654,Z3764⟩,⟨(R Z941 u17 17),(R Z1901 u97 97),(R u127 Z2843 127),Z3935⟩,⟨Z1132,(R u34 Z2125 34),Z3091,Z4162⟩⟩,⟨⟨Z282,(R (R Z1388 u92 92) u95 95),(R u127 (R u109 Z2411 109) 127),Z3560⟩,⟨Z698,(R u98 Z1736 98),(R Z2699 u114 114),Z3826⟩,⟨(R u18 Z974 18),Z1955,Z2886,Z4032⟩,⟨(R Z1181 u95 95),(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),Z3220,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1412,(R Z2482 u128 128),Z3618⟩,⟨(R u15 Z778 15),Z1799,(R Z2750 u125 125),Z3866⟩,⟨Z1039,Z2011,(R (R Z2938 u59 59) u61 61),Z4062⟩,⟨Z1226,Z2266,(R u63 Z3271 63),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1268,(R (R u109 Z2326 109) u125 125),Z3449⟩,⟨Z546,Z1501,(R (R Z2620 u55 55) u59 59),Z3719⟩,⟨(R u82 Z910 82),(R (R Z1874 u33 33) u45 45),Z2789,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u18 Z1081 18),Z2064,Z2997,Z4138⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),(R u109 Z2362 109),Z3517⟩,⟨(R u15 Z630 15),Z1623,Z2665,Z3787⟩,⟨Z952,(R u34 Z1911 34),(R u127 Z2850 127),Z3939⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),(R Z3096 u59 59),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2456 u47 47),Z3578⟩,⟨Z712,(R u43 Z1751 43),(R (R Z2722 u55 55) u61 61),Z3830⟩,⟨(R u82 Z997 82),Z1971,Z2898,Z4041⟩,⟨Z1187,(R u43 Z2224 43),(R (R (R Z3227 u94 94) u125 125) u128 128),Z1187⟩⟩,⟨⟨(R u1 Z423 1),Z1447,(R Z2487 u128 128),Z3635⟩,⟨(R u15 Z784 15),(R u34 Z1810 34),Z2755,Z3875⟩,⟨Z1051,Z2017,Z2958,Z4070⟩,⟨(R Z1233 u72 72),(R Z2270 u107 107),Z3317,(R Z1233 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1242,(R u109 Z2306 109),Z3325⟩,⟨(R u65 Z440 65),(R (R Z1469 u31 31) u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3651⟩,⟨Z815,(R u98 Z1828 98),Z2767,Z3884⟩,⟨Z1059,Z2039,Z2965,Z4078⟩⟩,⟨⟨(R u65 Z129 65),Z1280,Z2342,Z3465⟩,⟨Z565,Z1507,(R Z2642 u123 123),Z3749⟩,⟨Z926,(R u109 Z1886 109),(R Z2802 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨(R u82 Z1103 82),(R u109 Z2096 109),Z3010,Z4155⟩⟩,⟨⟨(R u65 Z231 65),Z1341,Z2368,Z3539⟩,⟨Z652,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2681,Z3803⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),Z2875,Z3955⟩,⟨Z1161,(R u98 Z2157 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z1161⟩⟩,⟨⟨(R u15 Z318 15),Z1400,Z2463,Z3589⟩,⟨(R Z722 u94 94),(R Z1769 u33 33),Z2732,Z3847⟩,⟨(R Z1021 u92 92),Z1987,(R Z2911 u128 128),Z4049⟩,⟨(R Z1205 u8 8),(R u43 Z2231 43),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z1205 u8 8)⟩⟩⟩,⟨⟨⟨Z88,Z1251,(R u109 Z2313 109),Z3335⟩,⟨(R u65 Z449 65),Z1490,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3670⟩,⟨(R (R Z824 u72 72) u79 79),(R u98 Z1838 98),(R Z2778 u50 50),(R (R Z3896 u8 8) u72 72)⟩,⟨Z1069,Z2045,Z2981,Z4110⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R Z1286 u81 81),(R Z2351 u45 45),Z3491⟩,⟨Z604,Z1513,Z2647,Z3760⟩,⟨Z937,(R u109 Z1893 109),(R u127 Z2837 127),Z3925⟩,⟨(R Z1126 u94 94),Z2117,(R Z3017 u114 114),Z4159⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1366 u11 11) u31 31) u59 59),Z2374,Z3546⟩,⟨(R u109 Z664 109),(R u34 Z1719 34),Z2693,Z3816⟩,⟨Z970,(R u98 Z1944 98),(R Z2883 u55 55),Z3959⟩,⟨(R Z1177 u95 95),(R u98 Z2163 98),(R Z3199 u61 61),(R Z1177 u95 95)⟩⟩,⟨⟨Z342,Z1406,Z2472,Z3613⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),(R (R Z1793 u97 97) u107 107),Z2745,Z3858⟩,⟨Z1032,Z2008,(R (R Z2933 u59 59) u61 61),Z4059⟩,⟨Z1215,Z2261,(R u63 Z3268 63),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1262,(R (R u109 Z2323 109) u125 125),Z3385⟩,⟨(R Z509 u66 66),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3703⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,Z2783,(R (R Z3903 u8 8) u72 72)⟩,⟨(R Z1075 u81 81),(R Z2059 u72 72),Z2992,Z4135⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1297 18),(R u109 Z2358 109),Z3498⟩,⟨(R Z617 u92 92),Z1606,Z2655,Z3765⟩,⟨Z948,Z1905,(R u127 Z2846 127),Z3936⟩,⟨Z1135,(R u34 Z2128 34),(R Z3092 u59 59),Z4163⟩⟩,⟨⟨Z283,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 Z2416 127),Z3561⟩,⟨Z701,(R u98 Z1739 98),Z2700,Z3827⟩,⟨(R u18 Z981 18),Z1958,Z2889,Z4034⟩,⟨Z1182,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),(R (R Z3224 u125 125) u128 128),Z1182⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1413,(R Z2484 u128 128),Z3619⟩,⟨(R u15 Z780 15),(R u34 Z1800 34),(R Z2751 u125 125),Z3868⟩,⟨(R Z1044 u17 17),Z2013,Z2946,Z4063⟩,⟨(R Z1229 u72 72),Z2267,(R u63 Z3272 63),(R Z1229 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1271,(R (R u109 Z2327 109) u125 125),Z3460⟩,⟨(R (R Z560 u79 79) u107 107),Z1502,Z2621,Z3721⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1877 u33 33) u45 45),Z2793,(R (R Z3913 u8 8) u72 72)⟩,⟨(R u18 Z1083 18),(R u43 Z2067 43),Z2998,Z4139⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1322 82),(R u109 Z2363 109),Z3521⟩,⟨(R u15 Z632 15),(R Z1628 u31 31),(R Z2671 u50 50),Z3789⟩,⟨Z960,(R u34 Z1916 34),(R u127 Z2852 127),Z3944⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3111,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1393 u95 95) u123 123),(R Z2458 u47 47),Z3579⟩,⟨(R Z718 u94 94),Z1752,(R (R Z2724 u55 55) u61 61),Z3831⟩,⟨(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),(R Z2906 u128 128),Z4044⟩,⟨Z1189,(R u43 Z2226 43),(R (R Z3228 u94 94) u125 125),Z1189⟩⟩,⟨⟨(R u1 Z424 1),Z1452,Z2488,Z3639⟩,⟨(R u15 Z787 15),(R u34 Z1811 34),Z2756,Z3880⟩,⟨Z1052,Z2019,(R (R Z2959 u123 123) u125 125),Z4073⟩,⟨(R Z1234 u72 72),(R Z2271 u107 107),Z3318,(R Z1234 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1245,(R u109 Z2307 109),Z3327⟩,⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),Z2525,Z3661⟩,⟨Z816,(R u98 Z1829 98),Z2768,Z3885⟩,⟨Z1063,Z2040,Z2966,Z4105⟩⟩,⟨⟨(R u65 Z130 65),(R Z1282 u81 81),Z2343,Z3467⟩,⟨Z592,Z1509,(R Z2644 u123 123),Z3756⟩,⟨Z934,(R u109 Z1887 109),(R Z2804 u114 114),Z3918⟩,⟨(R u82 Z1109 82),(R u109 Z2097 109),(R Z3013 u114 114),Z4156⟩⟩,⟨⟨(R u65 Z232 65),Z1343,Z2369,Z3540⟩,⟨(R u109 Z653 109),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2682,Z3806⟩,⟨(R Z965 u81 81),(R u98 Z1937 98),Z2878,Z3956⟩,⟨Z1162,(R u98 Z2158 98),Z3177,Z1162⟩⟩,⟨⟨Z319,Z1401,Z2465,Z3591⟩,⟨(R u15 Z726 15),Z1778,Z2733,Z3848⟩,⟨Z1023,Z2005,Z2912,Z4050⟩,⟨Z1210,(R u43 Z2233 43),(R u63 Z3265 63),Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1256 u17 17),(R u109 Z2315 109),Z3337⟩,⟨(R u65 Z450 65),(R (R Z1494 u94 94) u95 95),Z2594,Z3684⟩,⟨(R (R Z825 u72 72) u79 79),(R u98 Z1839 98),(R Z2779 u50 50),(R (R Z3900 u8 8) u72 72)⟩,⟨(R Z1070 u81 81),Z2051,(R Z2989 u50 50),Z4111⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),Z1288,(R Z2354 u45 45),Z3493⟩,⟨(R Z612 u92 92),Z1514,Z2652,Z3762⟩,⟨(R Z938 u17 17),Z1894,(R u127 Z2840 127),Z3931⟩,⟨Z1129,(R u34 Z2119 34),Z3071,Z4160⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1367 u11 11) u31 31) u59 59),Z2375,Z3553⟩,⟨(R Z665 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2696 u114 114),Z3817⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),(R Z2884 u55 55),Z3960⟩,⟨(R Z1179 u95 95),(R u43 Z2172 43),(R Z3200 u61 61),(R Z1179 u95 95)⟩⟩,⟨⟨Z345,Z1407,Z2474,Z3614⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R (R Z1794 u97 97) u107 107),(R Z2747 u125 125),Z3860⟩,⟨Z1037,Z2009,(R (R Z2934 u59 59) u61 61),Z4060⟩,⟨Z1217,Z2262,(R u63 Z3269 63),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1264,(R u109 Z2324 109),Z3445⟩,⟨(R Z510 u66 66),(R (R Z1498 u94 94) u125 125),(R (R Z2616 u55 55) u59 59),Z3706⟩,⟨(R u82 Z906 82),Z1855,Z2787,(R (R Z3906 u8 8) u72 72)⟩,⟨Z1076,(R Z2060 u72 72),Z2994,Z4136⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1299 18),(R u109 Z2359 109),Z3500⟩,⟨Z618,Z1617,Z2656,Z3773⟩,⟨Z950,(R u34 Z1906 34),(R u127 Z2847 127),Z3937⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),(R Z3093 u59 59),Z4164⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u127 (R u109 Z2422 109) 127),Z3572⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2719,Z3828⟩,⟨(R u18 Z983 18),Z1962,Z2891,Z4035⟩,⟨Z1184,(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128),Z1184⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1418,(R Z2485 u128 128),Z3620⟩,⟨(R u15 Z781 15),(R u34 Z1801 34),(R Z2752 u125 125),Z3873⟩,⟨(R Z1046 u17 17),Z2014,Z2947,Z4064⟩,⟨(R Z1231 u72 72),Z2268,(R u63 Z3273 63),(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1273,(R (R u109 Z2328 109) u125 125),Z3462⟩,⟨(R (R Z561 u79 79) u107 107),Z1503,Z2623,Z3722⟩,⟨Z917,(R u109 Z1880 109),Z2794,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u18 Z1087 18),Z2074,Z3003,Z4140⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1323 82),(R u109 Z2364 109),Z3524⟩,⟨(R Z643 u45 45),(R Z1629 u31 31),(R Z2673 u50 50),Z3791⟩,⟨Z961,(R u34 Z1917 34),Z2855,Z3946⟩,⟨Z1156,(R u98 Z2151 98),(R (R Z3118 u123 123) u128 128),Z1156⟩⟩,⟨⟨(R u15 Z315 15),Z1395,(R Z2459 u47 47),Z3581⟩,⟨Z719,(R u43 Z1763 43),(R (R Z2726 u55 55) u61 61),Z3835⟩,⟨(R u82 Z1008 82),(R (R Z1982 u47 47) u55 55),(R Z2907 u128 128),Z4045⟩,⟨Z1191,(R u43 Z2228 43),(R (R Z3229 u94 94) u128 128),Z1191⟩⟩,⟨⟨(R u1 Z426 1),Z1453,Z2499,Z3641⟩,⟨Z789,(R u34 Z1813 34),Z2757,Z3881⟩,⟨Z1053,Z2025,(R (R Z2960 u123 123) u125 125),Z4074⟩,⟨Z1235,(R Z2273 u107 107),Z3319,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
