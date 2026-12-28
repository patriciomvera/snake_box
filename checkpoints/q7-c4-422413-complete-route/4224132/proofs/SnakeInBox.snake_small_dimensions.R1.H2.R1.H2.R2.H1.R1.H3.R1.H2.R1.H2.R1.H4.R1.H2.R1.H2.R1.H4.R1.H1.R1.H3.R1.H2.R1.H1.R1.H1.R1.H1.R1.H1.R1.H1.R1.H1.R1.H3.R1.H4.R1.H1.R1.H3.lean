import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360113478899384334) (lf 122060220711062) (lf 3293509)) (node (lf 2080514063) (lf 101167352037526) (lf 8781695141208057757862) (lf 3391869)) (node (lf 100615582834835) (lf 1441187618913452080) (lf 7718330419) (lf 12214255651)) (node (lf 106113677861009) (lf 14832738507) (lf 3178761) (lf 136353804124246))) (node (node (lf 4765048839) (lf 62125695688721) (lf 14967087315) (lf 3424599)) (node (lf 10035389073414974177288) (lf 12416639129) (lf 16175145161) (lf 131951059927056)) (node (lf 828746454143238280) (lf 1679561) (lf 136905641320661) (lf 11677769774)) (node (lf 10847144907794593103878) (lf 5436448785) (lf 3473695) (lf 138553901154406))) (node (node (lf 110511187370119) (lf 63225610018867) (lf 68725987057749) (lf 3342691)) (node (lf 3422740499) (lf 103916399648923) (lf 129757540335786) (lf 133051108442136)) (node (lf 12550627467) (lf 126457260597382) (lf 1024059) (lf 138550679928886)) (node (lf 1515697) (lf 1728595) (lf 3408175) (lf 1515697))) (node (node (lf 11476770955) (lf 3825639445) (lf 193520556802128) (lf 3506545)) (node (lf 117108525703317) (lf 68723839311925) (lf 16040911023) (lf 138548935098396)) (node (lf 121508719763613) (lf 1663051) (lf 139104060407996) (lf 131954281152576)) (node (lf 102266259726474) (lf 696341) (lf 3359035) (lf 102266259726474)))) (node (node (node (lf 1204359) (lf 792729753094504590) (lf 6510272585) (lf 3342663)) (node (lf 3154239499) (lf 31339772813337) (lf 66528037642343) (lf 85771570872336)) (node (lf 118209782161559) (lf 106115557171361) (lf 134706483716275) (lf 786467)) (node (lf 105563922038928) (lf 14027432077) (lf 3457297) (lf 16107044960))) (node (node (lf 10134610055) (lf 12953460911) (lf 14832787611) (lf 3211609)) (node (lf 88520417992841) (lf 16711688377) (lf 16040960203) (lf 85772107743256)) (node (lf 17044376608787) (lf 1630279) (lf 138554908754132) (lf 136351119769646)) (node (lf 15503581351) (lf 6510223377) (lf 3195173) (lf 136355683172466))) (node (node (lf 13490135177) (lf 92487031319405306755432466) (lf 68725987057693) (lf 3457383)) (node (lf 10134659219) (lf 103366643826842) (lf 13429734148748914294828) (lf 95667980976156)) (node (lf 51131384569883) (lf 7047028807) (lf 8389566525) (lf 12483035194)) (node (lf 1908921) (lf 14430150867) (lf 3522863) (lf 1908921))) (node (node (lf 11476885643) (lf 1499191) (lf 16242229475) (lf 3342709)) (node (lf 17044108140563) (lf 95509714816837451367415836) (lf 1657386792527921200) (lf 12482723870)) (node (lf 8117288054694580748428) (lf 13758980235) (lf 3162371) (lf 14362001475)) (node (lf 7315234859) (lf 16443482325) (lf 3350935) (lf 7315234859)))) (node (node (node (lf 1543577607) (lf 1071953480082833550) (lf 8120885273) (lf 3359055)) (node (lf 3154370575) (lf 66524279136281) (lf 13282196226605860028488) (lf 100065222246416)) (node (lf 963853893275631750) (lf 106115490054304) (lf 134156727894194) (lf 16643981347)) (node (lf 811043) (lf 8707854109071898132620) (lf 3178773) (lf 15435874405))) (node (node (lf 13355901063) (lf 132504104607919) (lf 14966939803) (lf 3408225)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 15906463915) (lf 100065759117336)) (node (lf 32437673615371) (lf 5839052807) (lf 8121032761) (lf 12214362166)) (node (lf 100617059360903) (lf 62128917192777) (lf 3326245) (lf 100617059360903))) (node (node (lf 2885787659) (lf 133603213598867) (lf 16980353229) (lf 3309929)) (node (lf 10403111059) (lf 1548349) (lf 16980484301) (lf 10469531676)) (node (lf 10478164998020038606860) (lf 598025) (lf 14020088509751603462204) (lf 133053390143546)) (node (lf 32438747504683) (lf 16309215443) (lf 3408183) (lf 32438747504683))) (node (node (lf 1155085) (lf 1396146674501828630) (lf 958565) (lf 3449251)) (node (lf 30238650327059) (lf 139101174472861) (lf 132507057856721) (lf 786462)) (node (lf 17044242358287) (lf 6241755211) (lf 3293443) (lf 16241279043)) (node (lf 4094009357) (lf 1761367) (lf 3473729) (lf 4094009357)))) (node (node (node (lf 2617368583) (lf 26941189365777) (lf 6510157849) (lf 3539279)) (node (lf 95667176464522) (lf 11511308765289750364184) (lf 136904835915977) (lf 117657408552976)) (node (lf 88520954929289) (lf 614467) (lf 68727597867061) (lf 105564793733166)) (node (lf 30239724199943) (lf 183623408467982) (lf 3522845) (lf 16912449637))) (node (node (lf 84122371432583) (lf 16174686353) (lf 122060556288154) (lf 3539297)) (node (lf 7674638256168252850312) (lf 3959840795) (lf 15235375275) (lf 117657945423896)) (node (lf 102814874558603) (lf 118210990497927) (lf 16712106168) (lf 126456051843126)) (node (lf 1450151) (lf 131955422757064) (lf 3162411) (lf 1450151))) (node (node (lf 2885902347) (lf 133053390676114) (lf 139103053652125) (lf 3285391)) (node (lf 14161240211) (lf 68723839311931) (lf 16175194343) (lf 126454307012636)) (node (lf 86322065875085) (lf 13490512009) (lf 139104127525053) (lf 117660629778496)) (node (lf 102816082649227) (lf 1089988771796639890) (lf 3522871) (lf 102816082649227))) (node (node (lf 112160656171146) (lf 100617327796375) (lf 1612345848116068390) (lf 3219847)) (node (lf 47830836371463) (lf 138551351550108) (lf 1085498367919390896) (lf 16241279006)) (node (lf 1288046537603203086) (lf 5436448781) (lf 3482023) (lf 14362124374)) (node (lf 26941189316623) (lf 122609976631495) (lf 3178821) (lf 26941189316623))))) (node (node (node (node (lf 155659) (lf 1360112928808026126) (lf 999917328870719638) (lf 3342661)) (node (lf 3154255887) (lf 100617260679318) (lf 1071984270166769830) (lf 3416479)) (node (lf 118207768879251) (lf 175926223011896) (lf 7718199347) (lf 12482723875)) (node (lf 88521156264080) (lf 15906480331) (lf 3211529) (lf 138552827412566))) (node (node (lf 10134560903) (lf 35737416605713) (lf 14967087307) (lf 3473751)) (node (lf 10035389090457605750796) (lf 16711622839) (lf 16712016073) (lf 133050571571216)) (node (lf 828750302635278472) (lf 1745097) (lf 139104664576213) (lf 126455514972206)) (node (lf 10847144912192639614982) (lf 6510223433) (lf 3490079) (lf 133057014022256))) (node (node (lf 10268844169) (lf 32439284424723) (lf 53332555767837) (lf 3359079)) (node (lf 3422773267) (lf 103916399583387) (lf 130857051963562) (lf 136349643374616)) (node (lf 837755303000948874) (lf 126458200121478) (lf 942139) (lf 105565599039546)) (node (lf 1450121) (lf 63227757748243) (lf 3440943) (lf 1450121))) (node (node (lf 10403045515) (lf 7852204085) (lf 1859683) (lf 3539313)) (node (lf 116558434312338) (lf 35738221912093) (lf 1974385) (lf 286750)) (node (lf 103914386137229) (lf 5167996939) (lf 1139544861982818492) (lf 133053792796736)) (node (lf 3288703019) (lf 6241820693) (lf 3391803) (lf 3288703019)))) (node (node (node (lf 1204363) (lf 1071953480082866342) (lf 8120967255) (lf 3162443)) (node (lf 25840603750407) (lf 66524279136309) (lf 66528037642313) (lf 9663922192)) (node (lf 118209782145171) (lf 106115557105825) (lf 134706483585203) (lf 15435874339)) (node (lf 319523) (lf 15906611405) (lf 3490065) (lf 16241279072))) (node (node (lf 11208351879) (lf 11879702673) (lf 14832722075) (lf 3244381)) (node (lf 114909770817679) (lf 136902151184537) (lf 16040960171) (lf 10200793112)) (node (lf 17044376608779) (lf 5839069255) (lf 138555110105300) (lf 138550143057966)) (node (lf 12282290311) (lf 7583965201) (lf 3227941) (lf 138554706460786))) (node (node (lf 1138699) (lf 102816619585683) (lf 12839492372788570325020) (lf 3506535)) (node (lf 10403094675) (lf 103366643761306) (lf 13429788191944442740780) (lf 100066027552796)) (node (lf 51131384569869) (lf 663625) (lf 8389501021) (lf 12483076154)) (node (lf 1908873) (lf 133605092925651) (lf 3162419) (lf 1908873))) (node (node (lf 13624369291) (lf 31339772796951) (lf 827491) (lf 3252619)) (node (lf 30238650343447) (lf 106115557187741) (lf 13577312604388730732592) (lf 12885426206)) (node (lf 8117414157133615939732) (lf 1663115) (lf 3187075) (lf 786499)) (node (lf 4094042157) (lf 14832803989) (lf 3375425) (lf 4094042157)))) (node (node (node (lf 2617319431) (lf 1071952929991475342) (lf 8120967253) (lf 3440975)) (node (lf 96216999387275) (lf 35737953542169) (lf 136905372803303) (lf 102264245534736)) (node (lf 963870385950048390) (lf 106115489988768) (lf 134156727763122) (lf 16912449571)) (node (lf 434221) (lf 183623811153990) (lf 3293463) (lf 16107044965))) (node (node (lf 13356032135) (lf 132503030849681) (lf 14161633435) (lf 3473761)) (node (lf 7674566190327676371080) (lf 4094124075) (lf 16040878283) (lf 102264782405656)) (node (lf 10404224881745549475850) (lf 6912794631) (lf 1693419988130267192) (lf 117659958689846)) (node (lf 127005875364007) (lf 62128917192721) (lf 3162407) (lf 127005875364007))) (node (node (lf 1812062219) (lf 102266796662930) (lf 14832738461) (lf 3342697)) (node (lf 12013723795) (lf 35738222026805) (lf 139104396091597) (lf 117658213859356)) (node (lf 88521223397525) (lf 7047028745) (lf 139104664527069) (lf 136351925076026)) (node (lf 32438747488267) (lf 14430134419) (lf 3424567) (lf 32438747488267))) (node (node (lf 86321394720907) (lf 1396146674501730326) (lf 1892455) (lf 3473785)) (node (lf 47830836371475) (lf 105565801365660) (lf 132507057856689) (lf 827422)) (node (lf 157232243359766) (lf 7315497035) (lf 3326211) (lf 16643981379)) (node (lf 7315365933) (lf 5839151127) (lf 3506497) (lf 7315365933)))) (node (node (node (lf 4764852231) (lf 62125695688749) (lf 8120967193) (lf 3277139)) (node (lf 95667176464518) (lf 12953526455) (lf 16712016103) (lf 9664462864)) (node (lf 6789122479188201341064) (lf 680003) (lf 112434528969722038816768052) (lf 11677491246)) (node (lf 56628540203047) (lf 1712209) (lf 3359007) (lf 131956831289446))) (node (node (lf 9731907719) (lf 132504104607889) (lf 120960373571738) (lf 3162467)) (node (lf 7674638256168252833928) (lf 3959775259) (lf 130857723248842) (lf 10201333784)) (node (lf 10537361547) (lf 127007083520135) (lf 136905574121656) (lf 131953610063926)) (node (lf 1515687) (lf 114912656949392) (lf 3309867) (lf 1515687))) (node (node (lf 5033385995) (lf 3825639475) (lf 1135028616360984732) (lf 3375473)) (node (lf 14161436819) (lf 33539064438813) (lf 16175194287) (lf 131951865233436)) (node (lf 103914386186389) (lf 15638077641) (lf 139104597410012) (lf 12885688384)) (node (lf 12550791339) (lf 1744981) (lf 3178809) (lf 12550791339))) (node (node (lf 1171471) (lf 828762948696850582) (lf 1612345298024710182) (lf 3244411)) (node (lf 47832447049751) (lf 1581121) (lf 1085498367650955440) (lf 16643981342)) (node (lf 88521223381137) (lf 7315628109) (lf 3514795) (lf 126458199326806)) (node (lf 11142049619144025096206) (lf 122060220809414) (lf 3195205) (lf 11142049619144025096206))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524477583) (lf 6510272597) (lf 3162439)) (node (lf 25840603750411) (lf 1515577) (lf 1071983720075411622) (lf 3383707)) (node (lf 100615582834823) (lf 175926223011888) (lf 63228563054643) (lf 12885426211)) (node (lf 105563922071704) (lf 14832771277) (lf 3260681) (lf 827488))) (node (node (lf 11208302727) (lf 62126769446957) (lf 14967087259) (lf 3490135)) (node (lf 10035389090457605750792) (lf 136901614297241) (lf 1117024664621465800) (lf 136349106503696)) (node (lf 828750302635262088) (lf 1745101) (lf 139104933028053) (lf 131953073193006)) (node (lf 12282355879) (lf 5436416017) (lf 3522847) (lf 136355548954736))) (node (node (lf 110511187435657) (lf 63225878470707) (lf 68725987057741) (lf 3408231)) (node (lf 5570453523) (lf 102816351084699) (lf 1941613) (lf 138548666662936)) (node (lf 1286173) (lf 1646665) (lf 207816020082746) (lf 12482797626)) (node (lf 1908913) (lf 12470512451469814947906) (lf 3457327) (lf 1908913))) (node (node (lf 11476787339) (lf 7852236853) (lf 13060808269526108487714) (lf 3277173)) (node (lf 116558702747794) (lf 68723839311917) (lf 62129722499121) (lf 11677319198)) (node (lf 121508719730837) (lf 1486229663507824650) (lf 1958111) (lf 136352327729216)) (node (lf 4094009387) (lf 14832804051) (lf 3522875) (lf 4094009387)))) (node (node (node (lf 9799024774) (lf 8781442908838841073806) (lf 6510272537) (lf 3244363)) (node (lf 2080497671) (lf 35737953558553) (lf 13282160193960349040712) (lf 9663963152)) (node (lf 118209782145159) (lf 106115288670369) (lf 133605898215603) (lf 16107044899)) (node (lf 352291) (lf 14832738445) (lf 3522833) (lf 16643981408))) (node (node (lf 13355835527) (lf 16174686383) (lf 14967005387) (lf 3318163)) (node (lf 114909770817677) (lf 16711622809) (lf 15906660555) (lf 10200834072)) (node (lf 32437673631771) (lf 6912811079) (lf 2039929) (lf 102266795671606)) (node (lf 15503646887) (lf 62128917192781) (lf 3260709) (lf 138555109113976))) (node (node (lf 1006739467) (lf 133603213631667) (lf 16980353237) (lf 3539303)) (node (lf 12013707411) (lf 846779546229620890) (lf 16980517101) (lf 102265050841116)) (node (lf 10478020865789331144716) (lf 7047094345) (lf 8389500989) (lf 126456320278586)) (node (lf 1044936280432230536) (lf 16309199059) (lf 3277107) (lf 1044936280432230536))) (node (node (lf 13624500363) (lf 31339772698647) (lf 860261) (lf 3375481)) (node (lf 47830836387863) (lf 139101174472891) (lf 1657386792527724592) (lf 548894)) (node (lf 8117414157133615939724) (lf 1679437) (lf 3227907) (lf 15435874371)) (node (lf 3288702989) (lf 16443416725) (lf 3408193) (lf 3288702989)))) (node (node (node (lf 4764803079) (lf 1450033) (lf 6510256153) (lf 3457359)) (node (lf 96216999387271) (lf 66524816023605) (lf 132506789404873) (lf 105562780467216)) (node (lf 1253401) (lf 106115221553312) (lf 133605831098546) (lf 100067235512366)) (node (lf 1315106070263595042) (lf 183623811153934) (lf 3244315) (lf 16241279077))) (node (node (lf 7305658333200028598407) (lf 12953460881) (lf 122060556353738) (lf 3490145)) (node (lf 7674638247921714299016) (lf 4094124059) (lf 16040878251) (lf 105563317338136)) (node (lf 102814874558611) (lf 98531217821732469624815622) (lf 16712106216) (lf 12214599734)) (node (lf 127005338427527) (lf 132505178579089) (lf 3211559) (lf 127005338427527))) (node (node (lf 2885804043) (lf 133053390700723) (lf 16980353181) (lf 3244397)) (node (lf 14161207443) (lf 35738222026797) (lf 138554573168844) (lf 10469769244)) (node (lf 103914654638235) (lf 14027399367) (lf 139104664527037) (lf 138550948364346)) (node (lf 10994466657705893576714) (lf 133605092909203) (lf 3473719) (lf 10994466657705893576714))) (node (node (lf 112710479126669) (lf 1396146124410372118) (lf 1612345848116297798) (lf 3539321)) (node (lf 47832446984211) (lf 138551351550138) (lf 1085498367919587536) (lf 15435874334)) (node (lf 157232243359758) (lf 6241787981) (lf 3350935) (lf 16912449603)) (node (lf 90673421238059478307651596) (lf 5839052823) (lf 3522881) (lf 90673421238059478307651596)))) (node (node (node (lf 2617434119) (lf 35737416622097) (lf 12691900401952093700120) (lf 3293523)) (node (lf 95667109314694) (lf 106115288719513) (lf 136905372803273) (lf 9664503824)) (node (lf 720660063086346376) (lf 811075) (lf 112434676543674628493180980) (lf 117659421818926)) (node (lf 56628003266567) (lf 6510223437) (lf 3408159) (lf 133056342933606))) (node (node (lf 110510650499207) (lf 1466419) (lf 122059885199514) (lf 3260771)) (node (lf 1204243) (lf 11584825526706189451290) (lf 130857723248810) (lf 126454038577176)) (node (lf 12550643867) (lf 127008023044231) (lf 16712007864) (lf 133053121708086)) (node (lf 1368201) (lf 131955422757008) (lf 3375405) (lf 1368201))) (node (node (lf 5033517067) (lf 4094074931) (lf 1827031) (lf 3457393)) (node (lf 10182981059645284720658) (lf 68723570860061) (lf 1958119) (lf 133051376877596)) (node (lf 121506572230805) (lf 15638012041) (lf 139104597409980) (lf 12885729344)) (node (lf 11745452171) (lf 696403) (lf 3211577) (lf 11745452171))) (node (node (lf 1140973575) (lf 101167352135846) (lf 1071984270166999238) (lf 3309947)) (node (lf 47832446984199) (lf 35738222010417) (lf 1990771) (lf 16912449566)) (node (lf 106113677893785) (lf 6241755149) (lf 3547567) (lf 131955757547606)) (node (lf 1360113478899417126) (lf 999917328870719638) (lf 3227973) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 96218744414351) (lf 8120885333) (lf 3211591)) (node (lf 2080497675) (lf 35737953558581) (lf 1908841) (lf 83572547584016)) (node (lf 118207768879239) (lf 175926222979120) (lf 134706483716307) (lf 14362001443)) (node (lf 105563922071696) (lf 15906513101) (lf 3326217) (lf 15435874400))) (node (node (lf 13355786375) (lf 62126769446929) (lf 14832787659) (lf 3539287)) (node (lf 79724190736521) (lf 12953526425) (lf 16040960227) (lf 138548129792016)) (node (lf 1269787) (lf 14228750536) (lf 136355885498580) (lf 133052584837166)) (node (lf 11745419399) (lf 7584096337) (lf 3178789) (lf 138554572243056))) (node (node (lf 13490069641) (lf 63225610002451) (lf 53332555702301) (lf 3424615)) (node (lf 82814444134824463330082835) (lf 103366643826858) (lf 68727060930637) (lf 10469228572)) (node (lf 51129237069837) (lf 598087) (lf 2072701) (lf 117660227125306)) (node (lf 1515657) (lf 12470512450370236071954) (lf 3506479) (lf 1515657))) (node (node (lf 13624270987) (lf 7852171285) (lf 16309346531) (lf 3309941)) (node (lf 1237015) (lf 68723839311901) (lf 1657386792527921232) (lf 12214255646)) (node (lf 6936696433977169445004) (lf 1679563) (lf 1949918) (lf 138551351017536)) (node (lf 3020251149) (lf 16443416787) (lf 3277117) (lf 3020251149)))) (node (node (node (lf 1105927) (lf 1071953480082866318) (lf 8120885321) (lf 3342667)) (node (lf 3154239495) (lf 66524816023607) (lf 13282196222757368004680) (lf 95667175669776)) (node (lf 819738705199775878) (lf 106115490054320) (lf 134156727894226) (lf 16241279011)) (node (lf 417827) (lf 15906480269) (lf 3391763) (lf 16912449632))) (node (node (lf 11208417415) (lf 106114751783057) (lf 14967005339) (lf 3375457)) (node (lf 114910844559501) (lf 1531963) (lf 15906660523) (lf 95667712540696)) (node (lf 32437673615379) (lf 6912925767) (lf 8121131113) (lf 105565330604086)) (node (lf 15503515783) (lf 53331750395921) (lf 3309861) (lf 15503515783))) (node (node (lf 1812045835) (lf 133602945163411) (lf 14832803997) (lf 3178857)) (node (lf 14161191059) (lf 102816283967642) (lf 16175177933) (lf 105563585773596)) (node (lf 10478164998020038606868) (lf 860233) (lf 8389369917) (lf 131953878499386)) (node (lf 1400875) (lf 14295916691) (lf 3359031) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 1396146674501828646) (lf 893029) (lf 3424633)) (node (lf 47832447000599) (lf 139100906021021) (lf 1657386792259289136) (lf 14362001438)) (node (lf 8117414155484147122316) (lf 5436448843) (lf 3285391) (lf 16107044931)) (node (lf 7315267629) (lf 1098999269653364884) (lf 3440961) (lf 7315267629)))) (node (node (node (lf 1543626759) (lf 35737416622125) (lf 8120967241) (lf 3490127)) (node (lf 79174434898054) (lf 66524816023577) (lf 16175145191) (lf 9664225296)) (node (lf 101715094462613) (lf 581699) (lf 2007157) (lf 102266258800686)) (node (lf 1368103) (lf 183623811121166) (lf 3391773) (lf 16643981413))) (node (node (lf 1188989885655097350) (lf 16174817457) (lf 122060556353690) (lf 3514795)) (node (lf 7674638256168252850316) (lf 3959840811) (lf 16040681643) (lf 10201096216)) (node (lf 10537361555) (lf 127008023060679) (lf 136905574121656) (lf 12214640694)) (node (lf 127005875298439) (lf 132505178546321) (lf 3326247) (lf 127005875298439))) (node (node (lf 5033287691) (lf 133053122240658) (lf 139103053717661) (lf 3309933)) (node (lf 12013756563) (lf 35738222026781) (lf 1974511) (lf 10469810204)) (node (lf 121506840682651) (lf 15638012103) (lf 139104664395965) (lf 12885450816)) (node (lf 10994520700901422022666) (lf 16309182611) (lf 3506487) (lf 10994520700901422022666))) (node (node (lf 112159850864778) (lf 101717107957911) (lf 1612345848116297766) (lf 3187075)) (node (lf 30238650327047) (lf 138551150198940) (lf 1085498367919587504) (lf 16107044894)) (node (lf 157232243326990) (lf 7315529805) (lf 3449251) (lf 14362083414)) (node (lf 1433647) (lf 1540278906820018198) (lf 3547567) (lf 1433647)))) (node (node (node (lf 4764917767) (lf 62126769446959) (lf 12691900407449651839000) (lf 3359063)) (node (lf 1187857) (lf 136902151184567) (lf 16712081641) (lf 126453501706256)) (node (lf 828750302635278484) (lf 11953940565911115726914) (lf 139104933028083) (lf 11677728814)) (node (lf 10846928735012479320070) (lf 7583965261) (lf 3440927) (lf 136354877866086))) (node (node (lf 10268778631) (lf 32439284441139) (lf 1810525) (lf 3309923)) (node (lf 1812127763) (lf 103916399648939) (lf 130857723052202) (lf 131951596797976)) (node (lf 12550627475) (lf 117661167575174) (lf 1024115) (lf 136351656640566)) (node (lf 1908903) (lf 131955422724240) (lf 3359023) (lf 1908903))) (node (node (lf 10403029131) (lf 4094107701) (lf 6510321745) (lf 3482023)) (node (lf 86321931657363) (lf 35738221977629) (lf 1958063) (lf 136349911810076)) (node (lf 103914654638229) (lf 1044949476249747592) (lf 139104597278908) (lf 126456722931776)) (node (lf 12550758539) (lf 761941) (lf 3277113) (lf 12550758539))) (node (node (lf 25840603766799) (lf 101167352135830) (lf 1071984270166999206) (lf 3342715)) (node (lf 84023517438318590189256710) (lf 1441187618913452080) (lf 7852679267) (lf 11677319203)) (node (lf 106113677893777) (lf 14027432139) (lf 3383707) (lf 133055269191766)) (node (lf 1360113478899417102) (lf 122060220809366) (lf 3260741) (lf 1360113478899417102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebe34d82210e3d 0x1c623d8c46f0995 0x1a523d9c221044e 0x1ece3d9868f043e) (w 0x1a923dac3a70725 0x1fc0ff47b7844e 0x1eee34286428f73 0x166a3dec47b0bd6)) (q (w 0x1f062f587bf8d0a 0x1e323e1c6710b85 0x17aa3e2c7870912 0x106c35f47c78d0a) (w 0x1f2e3d287890f93 0x192429985790ce5 0x17d62be85f48f9b 0x1f3e32386710b3d))) (q (q (w 0x168c183857b0be5 0x19be338866e8fa3 0xc1c3e9c5330bde 0x1f5e233847c8fab) (w 0x18ba3ecc6850b7d 0x1f760bb87db8f7e 0x18ba3efc6850cd9 0x1a142f047e18d0a)) (q (w 0x1f8e2bc86488bc3 0xa0c3f2c1bb04fd 0x1f1e3e385be8fcf 0x196a3efc7df0b9d) (w 0x93c13f47e98d0a 0x15f42d2424f8202 0x1fb633586548fd7 0x17f23f7c4cb0b56)))) (q (q (q (w 0x132e18f84cb0fda 0x84a2c5c6370b15 0x66c0fe47ed83b6 0x1fce0e782ca8fe3) (w 0x16fc0ba81ff024e 0xa022bfc57f0b36 0x12ea2dfc1050362 0x87c18347f58a0e)) (q (w 0x171432f85a08fef 0x1fee16b86da8ff3 0x1ff637281db0dd1 0x13ba3ffc1070801) (w 0x17ac32d83070a62 0x200e128800c9003 0x9ba2e5c6770b95 0xd542004805851e))) (q (q (w 0x20263f48642900f 0x202e1078067097d 0x80c406c7f902e9 0x204615982b5101f) (w 0x1d6a409c0eb02ed 0x133427a481582fa 0x20660d9847e902f 0x12ea40dc51f0a25)) (q (w 0x1f040bb481d899a 0x1d52410c305103f 0x1d0a411c76705d6 0x208e41182f105de) (w 0x18d2412c2a10235 0x20a62f988278c6e 0x197c30a482b88c2 0x20be11b8314905b))))) (q (q (q (q (w 0x171c30bc6370c2d 0x15de2bb85d29063 0x32419c7db08c1 0x178a41ac1370276) (w 0xbbc3c745e38d06 0x20ac18248378e92 0xc7c2ba86029073 0x6cc105483b8b62)) (q (w 0x20fe1e883fa907b 0x8042e2c5790b89 0x1a142e748418be2 0x1f7e3ef82728b9f) (w 0x9cc421c5cf0bd5 0x18a433c85fa908b 0x15ec2eb4847863e 0x212e2d182731093))) (q (q (w 0x167c310c6710c41 0x187e342861e909b 0x167a2cdc7e90b35 0x15f4331484f8aee) (w 0x212413a485189de 0x34408948498b46 0x21562be85c890a7 0x1d64399828f0f01)) (q (w 0x2166228832690af 0x1ccc42dc40b0e7d 0x1a0242fc73510bb 0x15ec2d146818d06) (w 0x1d6c147878c90c3 0x19e42d448638e6a 0x171a2eec1950bba 0x15ee2d182010af6)))) (q (q (q (w 0x16b4124856f0b99 0x168e2fc831e8adf 0x15d60ca85750b61 0x98618f82610c06) (w 0xb2a2d8c51f0a71 0x6fc29e48658282 0x21a617682c890cf 0x21ae1648069058d)) (q (w 0x804436c7d90c5d 0x21c61e983fe90df 0x12fa439c1db0415 0x8c4187487583b6) (w 0x1fbe3f7819490ef 0xc1243cc4670979 0x1a14308487b9082 0x1e9a43fc62f10fb))) (q (q (w 0x14d2440c7a10926 0x20b42d048838a3e 0x221e26984f8910b 0x3922e9c7c30ba5) (w 0x3240b2c3eb02ca 0x1f0e33886128193 0x1ba2444c1b30425 0x14fc2a086f9049a)) (q (w 0xb5c370488b8dfa 0xb5c3a8488d85b2 0x122423c488f8dba 0x224e3e881769123) (w 0x1e5c2eec5dd0531 0xfac0ae80e4912b 0x764107415d8196 0x8043fc8176912f)))))) (q (q (q (q (q (w 0x226e11482109133 0x4b436c489d834a 0x9fa44fc74d0dea 0x1972450c1010496) (w 0x102c39448a38af2 0xe1c26a48a58e3a 0x22a610e8306914f 0x80a455c5eb0605)) (q (w 0x19dc2b448ad8ba6 0x65400285a7115f 0x22ce24385329163 0xc1245ac5eb0609) (w 0x1245bc1ff0f8e 0x116a2b4c56b0ad2 0xa3c361456b87ca 0xb443f948b9851a))) (q (q (w 0x15f62be85e48fe7 0x17522f2c19b08f5 0x1ac26148bb8af2 0x19c26148bd80d2) (w 0xa3c18348bf80ca 0x230e26684bc9183 0x17c2308c7e90c21 0x76c10745798af2)) (q (w 0x15e62bc865c8fd3 0x1baa32ec4cd0ab5 0x113442c48c5851e 0x10f2463c43510b3) (w 0x9c2464c13f07a6 0xff2465c3031086 0x10a416548cd8206 0x234609f8436919f)))) (q (q (q (w 0x1922469c1b9041d 0x149c2ad46499176 0x23561f383d89177 0x13d246bc22b0169) (w 0x19dc30548d9892a 0x236e176855e8c17 0x2376392821d0d41 0x237246fc1f7043e)) (q (w 0xa443b248dd8f66 0x238e1e8843c91c3 0x1b3a338c6710c8d 0x1f7c29942dd85ba) (w 0x13d40e284f88fbf 0x174e2e981fc91cb 0xb3a473c5290a69 0x173c32d48e9847a))) (q (q (w 0x11e4324827291d7 0x23b6243853c8c93 0x23be29a81c90a71 0x7fa478c36b0879) (w 0x21442e448f38b8a 0x21462bb82708b93 0xc7c00288af0bf1 0x8fc12188b0915f)) (q (w 0x23de2ab852a91eb 0x23e618981c10621 0x144247dc35b064d 0x93414148fd88c6) (w 0x240612682ce91ff 0x158241dc83b0329 0x128c29a490385a2 0x241e0238326920b))))) (q (q (q (q (w 0xffa484c6370cc1 0xd9c21c490b87a2 0x1fc348490d88a2 0x15bc0ca490f8e2a) (w 0xe141c680b48adf 0x21e626e8878871b 0xe0621e8381086d 0x244606b82c10285)) (q (w 0x5da489c24d0a29 0xc0a48ac271109e 0x142c293491785ce 0x246e11b84f69233) (w 0x24762b2849309f5 0x5ca48fc17d0621 0x234c1094921825a 0x248e26884ba91a7))) (q (q (w 0x130a31ac9090c69 0x8f448a490986d6 0x249e16882ca924b 0x5cc427c84f04e1) (w 0x24ae29088ee9253 0x1174496c8a50e3d 0x139a498c92b125f 0x77c4804933874e)) (q (w 0x24de24b847e926b 0xa0249cc2350629 0x247a49dc1ab0542 0x2d4347493d85d6) (w 0x180e301831e927f 0x41449d4941873a 0x250e09381729277 0x24da4a2c2f1123d)))) (q (q (q (w 0x148c0d7c4d5035e 0x118c26149478a1e 0x143c25385669293 0x139c40484749297) (w 0x253e24483a7129b 0x200a312c6370c49 0x2c0f0463783be 0xd041fd495184a6)) (q (w 0x17662fb85d892a7 0x25561fd803107fd 0x252a4abc2a50a71 0x252e498843507d2) (w 0x24c44a584a90acd 0x252e16281e09263 0xe9c3da861109cd 0x254e4aa895292b3))) (q (q (w 0x256e01980310501 0x11824aec3a709d9 0x219c13e495f874e 0x130c034894a92c3) (w 0x4f4364494b8a2a 0x2536243894c92c7 0x103435782ad0a7a 0x252c231894f0e52)) (q (w 0x1c7438f832f074e 0x10d421d856508ba 0x1c941c58383098a 0x24c419384cf0e46) (w 0x6b431b89509297 0x126c23e847f0066 0x143c28a84c30a56 0x13444a5846709ba))))))) (q (q (q (q (q (q (w 0x24c649883270706 0x18fc29e84651299 0xc7c300862d055a 0x102420684050d5e) (w 0x1bfc38d83a7065e 0x1c8c26284fd0e42 0xc9c267836d0e4a 0x24c41e8871d079a)) (q (w 0x3ec0b9494b8e3e 0xf444a588a4929b 0x17e24a5c9310e3e 0x17e618f863b0cee) (w 0xa024a7c48908e9 0xa6c13e49518382 0x11fc0dd853c92cb 0x17f418f49678936))) (q (q (w 0x19ac20484050bfb 0x25ae26e856692d3 0x119c4b3496d9296 0x252c4b7c4dd12cf) (w 0x11fc019833e92e3 0x12124bac47d12e7 0x25e623e8977837e 0x24c44b683f91149)) (q (w 0x119c26e897112f2 0x14d21fcc71f1296 0xf3419349318926 0x25b628f855a9297) (w 0x1a16342862f08c1 0x250a4b8c45d12a5 0xe9c37280fb1066 0xe041b38435087e)))) (q (q (q (w 0x1c5438e8725064e 0x25b24a1c9710e3e 0x25f6395897b90b2 0x1abc152810504fd) (w 0x4fc126800d081a 0x1c742a087170282 0x250c4b883270702 0xe061fc897d0e3e)) (q (w 0x121c23a86850c85 0x103435782ad0a7a 0x258c21d46858e46 0x1c5c342843f0892) (w 0xcbc39283a70a82 0x1c7c25d84630e46 0x25c438e832706ce 0x25f41c0856507f2))) (q (q (w 0x180418f438187f2 0x1a16295850e8c03 0x250e1c089531259 0x250a265c1ef0995) (w 0x11d21c0c381125e 0x135c2b3492f8922 0x1aba4b1c3811287 0x25c620d83ff0206)) (q (w 0x17dc07385a502ed 0xe5443f84608b4b 0x25fe1d4808112fb 0x127c27a498186c2) (w 0x197c2d081749307 0x2041cb86158c2a 0x10ec3478127130b 0x260c1cd8385076a))))) (q (q (q (q (w 0x117438e86e5065e 0x260e26b83670ace 0x117438e840b0e3d 0xe044c1872912c6) (w 0xe0639183f9064e 0x10f24b1c3050e31 0x24ac1c049838282 0x24ae07d82708703)) (q (w 0x1c7c1c089531149 0x2626226855a930f 0x262e391894f0e49 0x1ed4323c7c30c8d) (w 0x190a3e1c7251316 0xe0449646438fc2 0xb221c0c98708ba 0xcbc3da47e185d6))) (q (q (w 0x262e069800c930f 0x229422e83ff12aa 0x143c38f852100da 0x119c25d88790a2a) (w 0x26361c084dd07f2 0x26344c7c367064d 0x13741fc84670976 0x49c16743818702)) (q (w 0x26460408174931b 0xc1a4c9c329072d 0xbc13e4995851a 0xa7c29c499784fe) (w 0x266e06680e49333 0x2372471c45d11c5 0xfa447b48dd85f6 0x7560c681d491ef)))) (q (q (q (w 0x1472246c46d0919 0xc5c19a451d88e2 0xd9618c8364866b 0x123a0ebc18d03ad) (w 0x11b4248448f88da 0x146e238851a8923 0x67a124c18f0491 0x11bc264419f8316)) (q (w 0xf1e18d83c68993 0x68a1e2c31b0789 0x62c0d041a38316 0x11960c884648343) (w 0x1244ac7111129 0x15cc00245718ae2 0x162b680048ae7 0x652063c58f018d))) (q (q (w 0x16a40ca456d8b4e 0x169e2d581948b1f 0x6522d4c5ad0329 0x16f40fa41958b5e) (w 0x16ae2fd831e83eb 0x151218fc5ff063d 0x19f42a245ad8cf6 0x151633f85448b5f)) (q (w 0x31a2cbc6830b2d 0x197c2c440c78d06 0x16362fb858c8b13 0x18ea2ccc5f70b31) (w 0x19dc30245bd8cee 0x16ce33b85b28bef 0x163a2dcc6770b71 0x19e42d5458f8cf2)))))) (q (q (q (q (q (w 0x1633580048b57 0x17f22d3c66b0b4d 0x196431e45fb8cd6 0x161632c85848bfb) (w 0xc7a2d4c6590b51 0x18b42c9431f8cb2 0x17fe316861c8b27 0x18022b8c62d0ae1)) (q (w 0x17a42c346018c5a 0x16de2f485b68b0f 0x11922b9c5e90ae5 0x2462232c46b063a) (w 0xb5c181446b87ce 0x181606a87e68bd3 0x13b230ec5f50609 0x18ee182862d8af2))) (q (q (w 0x18f628883e70a29 0x159a32cc6150731 0xb942ba465f89b2 0x19de29089308cd7) (w 0x190233cc8a309d9 0x1fac0bb467b8ae6 0x185630a83948cfb 0x23f233fc0810756)) (q (w 0xbb42b04683847a 0x1f4199839691fb 0x2466194839280fb 0xbac0b680af0625) (w 0x2676070816a815f 0x157a4cfc4c50975 0x24641fd49a187ce 0x268e07384009233)))) (q (q (q (w 0x324d2c4c509cd 0x180432849a78056 0x132430086569353 0x26b6068800c9357) (w 0x324d7c3ff12aa 0x10d421b80d100d6 0xf244d8c3ff12aa 0x26d6083800c9367)) (q (w 0x149447748cd919a 0x26e61428916936f 0x10d24ddc5250ab5 0x7824dec3c106c2) (w 0x15e427749bf8586 0x36c3024579860e 0x270601684028c0b 0x22ba4e1c01b0669))) (q (q (w 0x116419349c5811a 0x209c4af445788ae 0x195632a84c888b3 0x271e1ab835509e9) (w 0x272627c835b09ed 0x270e1ca89c30725 0x1a123ebc4dd0fad 0x119c25d49cb88ce)) (q (w 0x143a4e7c4dd139b 0xa021e5c5230796 0xdc41c949d1835a 0xf341c0437586ea) (w 0x18ac22549d3864e 0x11744d8444b8bf6 0x133c1b384ba8c57 0x13344d988ba93ab))))) (q (q (q (q (w 0x8ec18a49d788ba 0xe4c02b83648477 0x135c40b4057872e 0x27660008334902f) (w 0x139c277837b0995 0x10da4edc4890997 0x12f41f3836b137e 0x197445d85610976)) (q (w 0x276c39284d7099a 0x10fc394871b0e42 0x26fe23984690e56 0x26c622e83d11361) (w 0x274a4eec5750ca5 0x145c32e49d386ce 0x238c09d845a93bf 0x278e22e894293c3))) (q (q (w 0x27961c0833707f5 0xdac190832313c1 0xff24f0c3d10702 0x12c2b448cd919a) (w 0x18ac19b885893cf 0x242a315c45d07f6 0x50447849e98212 0x27ae2a1871711e3)) (q (w 0x27b60a0836b0871 0x27be0a0836b0875 0xe524f8c99b0241 0xc8426a49f386c2) (w 0xfe626e89cd07f2 0x27d6242835708fd 0x15824fbc2ed0595 0x27ee17689f9899a)))) (q (q (q (w 0x135c26687f50cb9 0x196c4df84608feb 0xe4c416887d0c66 0x3408383fd0652) (w 0x18ac09f83610e46 0x1c941d38437086a 0x1cac22e89ed13ae 0x26fe19e84008c57)) (q (w 0x10024ebc257059d 0x134419389fd8672 0x27b4006853f0e56 0x1c9c22e85430e2e) (w 0xf2400681071176 0x106c357862b07a6 0x1c5c4f684170826 0x1c9c29f85430e56))) (q (q (w 0x26c4452845d0e52 0x271c1fd462b914a 0x1cac4e3c4d7099a 0x20cc0b949ff8a82) (w 0x39c372812d1403 0x27fc39283a707fe 0xf4442c84550d92 0x150c2a087270e56)) (q (w 0x2292364c43f08ba 0x25c400649ff93c6 0x106c35788cd0672 0x32466c45d13d6) (w 0x131426081df0ffe 0x1c8c234848909ce 0x118431988a312d6 0x269426049eb887e)))))))) (q (q (q (q (q (q (q (w 0x1c8c23481df0912 0x27ac19c8337001a 0x1abc23086331146 0x23341e984270836) (w 0x21644ff8725074e 0x1174393853f0e56 0x18ac3648717087e 0xb3a466c729114a)) (q (w 0xfec4d2c3391006 0x116c09e88e30972 0x278419083230d0a 0x27ae1e8845d0702) (w 0x11744f589c710b1 0xca41fd49eb87a2 0x4f447183610f86 0xc8c342845b08c6))) (q (q (w 0x1ca41c089e50642 0x238a3e1c3d108ba 0x340a089e586d6 0x21641fd833912e2) (w 0x23341e889eb0f86 0x117431586c90e2e 0xc0a315c8a50e52 0x4e416546c98fa6)) (q (w 0xf623e9c1df0f87 0x492452c43901b2 0x32618881230192 0x131e1cf84c709cd) (w 0x9f2466c3610871 0x18ac38f4971849a 0x27ae22484608c57 0xc9a4ffc2850605)))) (q (q (q (w 0x1352501c453089e 0x281e25d8a058716 0x272448d821512c5 0xb441b38327093a) (w 0x19742b084bb0a4a 0x168a4b1c4cd09ae 0x282e02b8a098c16 0x261c204832f06e2)) (q (w 0x205a506c3df074e 0xe6c1d38725093a 0x28464d4848e941f 0xc3a509c61109d9) (w 0x9641414a15853e 0x28662ac82ca942f 0xf0e1e180f307ed 0x286e261806903c1))) (q (q (w 0xfea50ec10d137d 0xc9c006833707a6 0xc5219bc36706d6 0x21c4e24a1f8556) (w 0xcbc1e18399080a 0xd924e2c39d0746 0xfa44734a218c1e 0x2462473c4931262)) (q (w 0x14f248cc361084e 0x10d2498c4f70382 0xbc24148a5914a 0xc9c4df833d0932) (w 0xcde26e8367066e 0x121c511c2ad0a79 0x102435784cb144b 0x1c8423083df081a))))) (q (q (q (q (w 0xc9a265c5470e36 0x28a62b08a2789a2 0x10da515c2ab0a79 0x27141c94a2d826e) (w 0x189619786250c2e 0x19463008651125d 0x32491c3671245 0x27b421c892f827e)) (q (w 0x1c7422e8337067a 0x6ec3578483081a 0x26dc24d853d055a 0x1034357433789ba) (w 0x28be31589c5855a 0x1c74518c45d12d5 0x216424c853d145e 0x189219bc62b066e))) (q (q (w 0x258c25d85f306c2 0x1c6c39084cd09ae 0x132a4b1c62b0dfe 0x189441686610c66) (w 0x1bfc38d8721130e 0x159449144cb874e 0xd8425188a5064e 0x1c9c4db84cb0a7a)) (q (w 0x258c392871d138a 0xcdc391872708d2 0x1c5c315871f0e3a 0xb0c26044cb8e56) (w 0xd9c48684d10ac2 0x258e22e85668c4b 0xb1c16580d704ad 0x12ac519c555145f)))) (q (q (q (w 0x204058868e946b 0x207c181468f80f6 0x1e40c2868f103f 0x28d42b082d105de) (w 0x1abc38a80eb12c6 0xa8c0e081c70e32 0x14f414282a9055a 0x27b431283270946)) (q (w 0x132c22e89b311de 0x1c5c19b84690c56 0x1c9c29f872b0a86 0x139c39244cb8e3e) (w 0x14f24d9c487093a 0xdcc4d989c5938a 0x2342b9860f00ae 0xe4c1cb83c3010e))) (q (q (w 0x1c8c37f871b065e 0x18bc30f887d066e 0x283c23086331146 0xf0e21f862b10b2) (w 0x1ec0408079127d 0x130410a817703be 0x100426284ef01ce 0xd741ad89b30e4a)) (q (w 0x18ac243849d06ae 0x1c54347881286bb 0x7040e386af030a 0xaa403c82ad0546) (w 0x14f42a984c103be 0x117448c835d0a6a 0x21f445183c30e3a 0x18e431786330fd6)))))) (q (q (q (q (q (w 0x114422a8a0f08c2 0x11a4265843f10b2 0x1c5c372871f066e 0x1c9c29f872b0a86) (w 0x159431241c78c56 0x137423443379246 0xcdc1e1c56706bb 0x187e12582828997)) (q (w 0x14f2312c39b1239 0x1abe24d868f8546 0x133426b849f1261 0x246602181228dff) (w 0x11741c0835707f5 0x274c1fc493187a2 0x18d423043f98932 0x26ce0758172927f))) (q (q (w 0x131a4e9c24d0591 0x119249fca0b127e 0x11d426385f98bf2 0x184c43e86710cb6) (w 0xcbc2048405127e 0x138c1d383f90e46 0x1cac27e871b0e42 0x24fe498871d090e)) (q (w 0x139c32d887d1419 0xe9c49f87230a96 0x1c7424f872507f2 0x1c6c39084871262) (w 0x12e44d243f98e56 0x26bc40188e30a2a 0x27844aa838107f6 0xe064d883d108ba)))) (q (q (q (w 0x1c5c1c089c50e39 0x1c7c1fc872b0a82 0x23ba1c0c62b038e 0xe040e383f98a3e) (w 0x16f42b641c78c56 0xf9c193438188ca 0x1c5e29283268c57 0x1c8642c89bb064d)) (q (w 0x5da391c2250ae9 0xe6c40b472581f6 0x24c60bf83108e57 0x199e30086670a35) (w 0x24fe17682a70621 0xffa4d2c1411269 0x143a4d7c3d50216 0xf3428749bb8a42))) (q (q (w 0x15b40618568938b 0x246e24b891a93c3 0x28b2506c251059d 0x134c45d4a0f87ae) (w 0x126c51144d3864a 0x28de1328532945b 0x261251cc63509dd 0x3ac48a4a3b865e)) (q (w 0x28fe06d83d8947b 0x1442520c2a90a79 0x119c4bc4a4388ce 0x2916431853292f3) (w 0x291e01780d50019 0x29262b685b903ad 0x982525c1df0595 0x53c0f6837907c2))))) (q (q (q (q (w 0x73c0ff426182a2 0x293e14b873e949b 0xb3a528c63908c1 0x1a40064a5383b6) (w 0x295e23384c294ab 0x83a52cc5410e59 0x7fa52dc09303ba 0x13242a84a5d8f8e)) (q (w 0x180432b81950a32 0x4c42b944c98826 0x85c2b64a5f825e 0x221e1da888694c3) (w 0xb2a531c2170329 0x2541084a65827a 0x29a60ed82ca94cf 0x10d2535c4690985))) (q (q (w 0xc52536c43901b2 0x29c611a8a6f854e 0x29ce177813502d5 0x82a4e6c4d51399) (w 0x35c1634a758352 0x1dc0b44a778596 0xe4c1b984e694f3 0x196c3258617073e)) (q (w 0x9343c54a7b8f76 0x29f62a0853f0e92 0x80253fc859086d 0x13142764a81832e) (w 0x17262e482009507 0x232a542c37f0775 0x9e41674a87851a 0x211642283069513)))) (q (q (q (w 0x1452545c2530a29 0x7944584a8d87a2 0x2a461e88a8a951f 0xa02549c1d913ad) (w 0xa344224a958366 0x2a5e0cd8200908b 0x1b4a54cc1e10985 0x96413f4a9b88aa)) (q (w 0x1a4a54eca170376 0x73c4744a9f8442 0x16e42b648e984ea 0x265610f89949543) (w 0x9ba3e3c7c703f9 0x2a62551c5eb0b9e 0x155c2944aa589ae 0x10e41c584c0954f))) (q (q (w 0xb42424aa986ce 0x87c45b4aab8056 0xf641f28438955b 0x74c45849839306) (w 0xf941ec4aaf83a2 0x2ac60cd878687cb 0x2ace19383cd14fd 0xc8c22689a114fd)) (q (w 0x2ad6249847e9343 0x20ea55bc19703f9 0x127427a4ab985ca 0x109c15f84c09577) (w 0x233a55ec55b0aba 0x159421c48cf8ab2 0x10b42b34abf8986 0xb0455f4ac18952))))))) (q (q (q (q (q (q (w 0x157a467c8cf0abe 0x12ac15f85670842 0x94c55e8ac1119e 0x147c288850f01b6) (w 0x12f41c184c2919f 0x2af61d589848707 0x1a2a55fc6930dd2 0xe5a560c0830122)) (q (w 0xe9c2774ac3865e 0x2b1e1d584ee958b 0x5a60b4831505f1 0x1bba564cab10e69) (w 0x4b436d4acb8122 0x1e3a566c74f0dee 0x2b463a48acf8a82 0x1bd4378832f12b1))) (q (q (w 0x24524acc6ef0dee 0xf442874ad381f6 0x2b5e1d3839495ab 0x12f256cc32f0ddd) (w 0x1baa56dc38309aa 0x284c3da4add8122 0x130c25e8361098a 0x15c42dd4a13874e)) (q (w 0x131421f88fc95bf 0x82c03189a695c3 0xb2c53b89a7841e 0x15741f4852695c7) (w 0x137c1054ae58ac2 0x6c4082828295cf 0x2bae26d820a95d3 0x10f2576c3a908c1)))) (q (q (q (w 0x27d419f4aef81b6 0x2bce233848495e3 0x2bd63af832f0eb1 0x82a57bc46708fd) (w 0x121257cc1c10376 0x1eec23b4afb8652 0x2bfe12b82c695fb 0x13da580c87d0729)) (q (w 0xf541ff4b03899a 0x2c1e0d88282960b 0x1572584c4dd0905 0x137c3f64b0b8a3e) (w 0x2c360ed84c28fdb 0x2baa587c2a90629 0x25540874b1183b6 0x69c5334b1387fe))) (q (q (w 0x2c5617c82ca94cf 0x8ac0d380950411 0x2c665518300962f 0xe1c1ad84f10771) (w 0xa4017821089e3 0x9f44c585651637 0x21642b04b1d8502 0x2c860df8536963f)) (q (w 0x2c8e1b5813b0871 0x4e1a88013006d 0xef61de8321077d 0x13a21dfc3250775) (w 0x2c9e10f8b258912 0xc3a532c2ef14c9 0x5401b4b2985da 0xea4052839706a2))))) (q (q (q (q (w 0xd4626c88d8802b 0x236624984d909ed 0x2722595c4d709f1 0x1ac0a14b2d89ae) (w 0x2cc61548b28965f 0x2ca2599c40d0d55 0x13342ae4b35846e 0x2ce61db8326966f)) (q (w 0x11fa59dc13d086d 0x2c5524b3d8936 0x11fc0d681a904a6 0x130c4e68637092e) (w 0xffa31bc46709ba 0x2cfe19f8aa588ba 0x13740f081a913ea 0x36c069806d08ce))) (q (q (w 0x222c1294b418012 0xc9c1e6850f0a46 0x2d04006833b06ce 0x2cca5a0c06d08ce) (w 0x143c1f686f10242 0x119c1b38327079a 0xc44ba81c90dde 0x200c19e833b004e)) (q (w 0x1b423384dd1682 0xcf41ea800c9667 0xcec1eb800c87ab 0x2ccc28a863d131e) (w 0x32599c46700da 0x2d0e1eb8b4186d6 0x284a5a2c8310401 0xc3c37886eb043e)))) (q (q (q (w 0x6ec0dc81a90dca 0x1a1426685550dee 0xcec4fa8b430a1e 0x2ccc25e83290646) (w 0x2cfa509c46709ba 0x3259fc00901a6 0x143c2918b3f035e 0x18f425e836b079a)) (q (w 0x2ccc1c18a13064e 0x18da0d7c46709ba 0x119c192863d0796 0xe0c51386848707) (w 0x273c233833d07aa 0x8440f04383835e 0xc941e689468797 0x101c20785fa87ab))) (q (q (w 0x196c43e80570c1a 0x2d434583ab09ce 0xe3c1c386f7038a 0xf54193836d13aa) (w 0xcfc2438aab004e 0x1bcc37686ef12ea 0x273c26286fb0652 0xf5623384dd035e)) (q (w 0xf5447180690705 0x119c26e81af0986 0x2b0410a80b48707 0x1bc21eac20303fa) (w 0x1a2c56083970752 0x150437e4407816a 0x185c0dc8406881f 0x18437283d50b8e)))))) (q (q (q (q (q (w 0x73c19488bf03ba 0xd641aa81af0986 0x13741c189f5032e 0x154c21d43d588ce) (w 0x143c28a868501ae 0xcec1ea800d07ae 0x6bc4e783830646 0x25da0d7c96f08ce)) (q (w 0xcee3eb846709ba 0x10fc2b041af835e 0xf5620786e88707 0x101e205853d0df5) (w 0x1aea31bc29f0a79 0x1e32342c40b0822 0x1a1634286c3081a 0x251e3bb841b0d71))) (q (q (w 0x1bc44bbc41b0d55 0x289e14d83149427 0x2cce28580db04b1 0x1a144a3c9470f01) (w 0xfec1ab8952967f 0x2d1e26f85669687 0x2d26360840d0f15 0x9625a5c0650415)) (q (w 0x2d36140827d01a6 0x202a5a7c40b0ec9 0x2d2c108480b83ba 0x2d461c780769697) (w 0x8425a9c1af0df1 0x14f25aac1c5037e 0x2cfa5abc3fb06ae 0x7644c54b598a7a)))) (q (q (q (w 0x28425adc2c90596 0xcae23683170656 0x284615582eb0621 0x1b2a5aec3a70e75) (w 0xb5c41c4b5f825a 0x2a9e1f48aa69073 0x275241fc45d107d 0x137c43a49d589ae)) (q (w 0x246e26c891a90eb 0x2622508c17d1421 0x138453a49898a46 0x2c0e26b8b0294eb) (w 0x202a583c10d160d 0x11c4333480b89be 0xcae197832a88e3 0x26604c80070135))) (q (q (w 0x273204dc451066d 0x2c549433789ba 0x2be0bf80ae8ccf 0xe5a265c4510995) (w 0x273619783a90106 0x2702295c2ed0a55 0x138444449c18052 0x1f5c23389729113)) (q (w 0x86010819e92e7 0x1a220cfc3a90d4d 0xcbc23c4a938752 0x1ec0cb821096c3) (w 0x2d96320846496c7 0xa025b3c32f0f41 0xea43504b698052 0x2db603489a696d7))))) (q (q (q (q (w 0x2dbe3d084890f59 0x12ec5b8c06d03c1 0x273a5bac4bd16e7 0x123a4e7c87916e2) (w 0xeac34d448f93ba 0x1e7424487a893bb 0x2bc6578848496e3 0xffa5bbc1db15c5)) (q (w 0x3440874b7987ce 0x2df61c7807896f7 0x60a5bfc0d10591 0x42413f4b81827a) (w 0x2e1625784f69707 0x14a249bc4d9126d 0xeac3514b8787ce 0x179e2d485e69713))) (q (q (w 0xb225c5c229061d 0x21d2577c13f15de 0x137c5714b8d898a 0xf444aa4b8f83b6) (w 0x4ac09485729723 0x2e5609e84389727 0x2e5e26d8233041d 0x13025ccc0950425)) (q (w 0xb1a1aec4bf06ba 0x3441674b9b849a 0x9fa5cfc27f173b 0x2e861268971005e) (w 0x2e8e23584290abd 0x1bc25d2c487158d 0x149429c4ba78892 0x2eae215835c9753)))) (q (q (q (w 0x14f25b4c02b16d1 0x9342944bad86b6 0x2ec60d88212975f 0x130a5cfc24b173d) (w 0x137c45f4bb389be 0x8843454bb58fda 0x2ee60ef800c976f 0x9f25ddc10b04fd)) (q (w 0x6b45784bbd8366 0x2f060df8636977f 0x284a5e1c53f0df1 0x1be449a800d0202) (w 0x1bf45e086fb0a7e 0xa6c13f81ab05da 0x5040064a138586 0x284c16780d1178b))) (q (q (w 0x9f40d5829b04fe 0x4341404a138536 0x284c176888a978f 0x2f261148a749427) (w 0x11dc377846315a9 0x2b5628b852f0816 0x269a5e5c8bf012d 0x238c56c4bcd827e)) (q (w 0x118c256847b179a 0x69c18a80ab1796 0x2c441078af9032e 0x13dc15786e50ffa) (w 0x2b6611b81af0dea 0x66c4778ad50df5 0x1be40d786f515b2 0x13142a8853f0a2e))))))))) (q (q (q (q (q (q (q (q (w 0x284c37382d109ee 0x1a0431787bb046e 0x11241cd84610c62 0x1b1c17686fd0de2) (w 0x102c3774ad585d6 0x2b6624f86fb12c6 0x13ea56ac6f115aa 0x1bc411b8ad515b2)) (q (w 0x20fc3774ad589ae 0x121c23c8329065e 0x1be41548ad98a7a 0x137c372819b0a7e) (w 0x1b9c4af862f0f76 0x112456a86f71426 0xbac36382ed0dfa 0x104c2fc4b118de2))) (q (q (w 0x12242638477082e 0x1eec4518b110df6 0x66c4af862f0c66 0x1bb429f84df0dca) (w 0x1bf437884490de6 0x1bdc17586c705da 0x17e650986e715aa 0x282c5158487098d)) (q (w 0x101420486fb0d56 0x1bbc197840b081a 0x18cc43e88a312c6 0x1bb41d3895f0c5e) (w 0x1bf437884490de6 0x1bdc17586c705da 0x131e37a85f915aa 0x131c2fcc53f16a5)))) (q (q (q (w 0x14f2263c2ed0dfa 0x2f22509c2a90936 0x1b44714ad583b6 0x2104180406d80d2) (w 0xdf40f8883a9623 0x18bc051830508c2 0x102420285890bd6 0x26445e4c5a10f7e)) (q (w 0xa025e5c0810752 0x2c0a5e7c2a1034a 0x60a5e8c237093e 0x230a5e9c281020a) (w 0x147c29b4bd589ae 0x26a64d4849097af 0x2c0a5ecc3b5064d 0xbb41634bdb846e))) (q (q (w 0x3ec07586b897bb 0x19260cd864897bf 0x2f7c35880ed0e65 0x66c07586bc97bf) (w 0x21b643681fe97c3 0xe525f1c19b1131 0x1e7a5f2c1ff1062 0x11fa5f3c73f0336)) (q (w 0x11744854be989b2 0x2fb61aa883e97d7 0x1f764af80910fb9 0x1d6c34d821d0609) (w 0x2fc6048839897df 0x3ec1394bf3865e 0x7f402a8a8e97eb 0x13fc23b4bf78402))))) (q (q (q (q (w 0x145c3414bf98a66 0x19c4299880508ee 0x1bc2341c66f0aee 0xd844a44bfb8122) (w 0x2ff61978bf308f6 0x12fa5ffc21f0609 0xa341814c0186ce 0x30160d582809807)) (q (w 0x301e05f824304e9 0x9f2604c38f09a9 0x24444c4c0b853e 0x303e0488176981b) (w 0x2fd2608c5430f15 0x17145264c138bb2 0x305629f878a949b 0x1fc4494c178f1e))) (q (q (w 0x3ec3bb4c19843a 0x157a60dc45d0de2 0x1e0c3698c1d88aa 0x237c3d98760983f) (w 0x2dc0e180b291bf 0x308603f86ee816f 0x1802611c5190701 0xb843354c258882)) (q (w 0x17c44518ac48cd7 0x309e0ed8a64958b 0xe062a182d50701 0x1182602c1051809) (w 0x180c614c3ad13b6 0x1802615c413082e 0x13fc232863f1852 0x209c2998413082e)))) (q (q (q (w 0x17c42f9866f1146 0xb4c24483030bde 0x1c8c33444ff852a 0x14cc20982650a3a) (w 0x1540eb42658606 0x111422086029853 0x7f46148200985b 0x30962228c249853)) (q (w 0x30be0db81050501 0x2062618c4fd1699 0x3841ec4819838a 0x7fc00c81a29867) (w 0x7a43d841a383fa 0x30d65aa847e8f63 0x7fa61bc28b0ae9 0x27d41934c399596))) (q (q (w 0x13b42a584609877 0x17cc41385f11146 0x195c3d881a2987b 0xdec30186010b6e) (w 0x13b4230848b0826 0x17cc451882709de 0x77c43241a38be2 0x195e1eb88d08917)) (q (w 0x12244a7802108ed 0x842db8c2a8043 0x17cc3dd88a3104e 0x823d8c5eb0be2) (w 0x19b42b687bb0b66 0x1ec4181826505a6 0x996244821f044a 0x1eec413865b1855)))))) (q (q (q (q (q (w 0x15b42d980210c96 0x89413282950e46 0x2aac19f4265843e 0x225a2d9c9f5090a) (w 0x112436947b18126 0x11841ce84c890cb 0x209c20b85ed0d02 0x119c49b44c98be6)) (q (w 0x225e0cb819b0ef6 0x14da49bc1310ad1 0x15043a34aab8926 0x30fe0d48b3c9857) (w 0x1952620c4df08ce 0x4b436945a78b4e 0x133e2678c008cab 0x9d2600c227158d))) (q (q (w 0x136c2b34c43832e 0x311e0be8a6e988b 0x2f7c5434c498452 0x15a2543c7330d72) (w 0x19dc1934c4b81ee 0x19de48e83b5076e 0x2f5c48ec49f0ef9 0xc141428857044e)) (q (w 0x2c0a626c7590606 0xdec2254c4f892e 0x118427683df082e 0x228c41383b30f02) (w 0x17c42f9877d17ae 0xc1411681c50382 0x1e0c3bc876905a2 0xe0a628c215028a)))) (q (q (q (w 0x209c2768461098a 0xe0e2f885f31146 0xc1c14285b110ad 0x1df4629c3b30706) (w 0x1e0c10a8c51045a 0x22ca62ac7591856 0x13dc3c088570a2e 0x133462bc96d0ab6)) (q (w 0x3166615878309b6 0xdec1a783df0895 0xecc27684ef08c2 0x209c62c877d044e) (w 0x17c42f9866f1146 0xb440b08c4d0bde 0x30ac3c187790ed2 0x1e0a62dc759028a))) (q (q (w 0x272262ecc2b13f2 0x136c62e8457099a 0x316c62ecc2b0f06 0x1ddc0bd869918aa) (w 0x1df41138c5298bf 0x1a6462a8c5b18be 0x1e0c3ac817b0eee 0xc40894c539856)) (q (w 0x49427080df0906 0x14cc244877b0246 0x317e1d9877698b7 0x316c62f852f09dd) (w 0x17bc2f8866f1146 0x1a643c08857189a 0x6e40e1877d17ae 0x8b40e281c10456))))) (q (q (q (q (w 0x1dda297c21505a2 0x3136119869918aa 0x1a644518c5f09d9 0x215c183822b0be2) (w 0x157c2b0851f098a 0x115462ac759042a 0x1e0c2978c4d0efa 0x2c6c04b452f9856)) (q (w 0x2d2c19383b50246 0x6fc5aa81cb0a46 0x13dc4e4855b0392 0x1e0c26684db09f2) (w 0x15644e44c4d9856 0x1e0c26d8c4d08ae 0x6a457b4c4d9856 0x121c244877b09c2))) (q (q (w 0xc0c2f7866f0a66 0x25b428b878110ae 0x1d6461587830ab6 0x1224521877a98b7) (w 0x17c445183a709ce 0x1d643c088570606 0x1554477877709cf 0x1e0c1688c5b098a)) (q (w 0x14bc626877d1856 0x30ac3c1845518a6 0x6a423389f49487 0x228c4994c4d8ef6) (w 0x313424485330ce6 0x1ddc26284d1064e 0x147c3c085230ce7 0x157c3be85610a2e)))) (q (q (q (w 0x215c26f8c2b0f06 0x30ac3c1855f0a3e 0x31862098602989b 0x290c62e84551899) (w 0x30ac3c18c530a5e 0xec41f088ae8a5f 0xeb407880f7009a 0x1ddc49081750706)) (q (w 0x1efc38387790ed2 0x4b40a781510bd6 0xb5c18285ed0b2e 0x14bc179414f887e) (w 0x1df40a78c54875b 0x1ccc10a83ad045a 0x1b4c3ac8c2b0f06 0x53e3a386ef0a5e))) (q (q (w 0x21621d8c3a71071 0x27e426683e19392 0x137c3394a4389b6 0x147c291878110ae) (w 0x19ce2af85610a2e 0x19cc2b384210a25 0xc0c22c85f2989b 0x1ddc626851f10ae)) (q (w 0x1b4c16b8673087e 0x5d2626c4df0eb2 0x31343be4c538f7e 0x14bc0a783ad1486) (w 0x53e61587830e8e 0x1ddc1158c510d31 0x147c20d8780875b 0x11541d6855f0a5f))))))) (q (q (q (q (q (q (w 0x26ca521c7830eee 0x4b417f85eb0f7e 0x85452186d305ae 0xbfe399828d0dde) (w 0x8445aa81bb17ad 0x13142aa84df09ce 0x115462c877d18b6 0x1efc337817700f6)) (q (w 0xb4418185eb0bde 0x1d643bb8c2b0f06 0x27e4339877c89cf 0x1ae2521c4550ce7) (w 0x290a297c7770a5e 0x2f7c615878309ce 0x1ccc3ac86b9051a 0x1efc15c817289cf))) (q (q (w 0x167c15888509487 0x313615a885182e6 0x1ae437782ff09cd 0x1d1c6158759029e) (w 0x1efc2f58c0285ff 0x4b44d9c9b309cf 0x1ae417f86d305ae 0x1d643998747029e)) (q (w 0x19743be414f8dde 0x31462a1877e85ff 0x1d1a62ac4cd11b1 0x127c29e4c5998a2) (w 0x316262ec2ad18b7 0xeb43394c63829e 0xeb662887590f06 0x5440a683e301b9)))) (q (q (q (w 0x16ec0ea819303ce 0x1542b485710b22 0x24840ba80f101ee 0xeb4369812d057a) (w 0x17b43df85e10b2e 0x1c1c3b483050bd6 0x1bbc3ac81f70e66 0x15611e8215022a)) (q (w 0x12c456b8c570ef9 0x844105877700f6 0x36c06b843b06c2 0x201426f819704a6) (w 0x17bc2e7887d0cde 0x1e0442b83030bd6 0x1e0c11e87590e66 0x1e0c62c83f91856))) (q (q (w 0x1d1c6158c6300aa 0x5bc0bd8b5080ab 0x2c06b80cd02d6 0x15842848b331516) (w 0xb5c36982550abe 0x1d1c631805505a2 0x1563ac8c2b0f06 0x8f4122814f0efd)) (q (w 0x1bba06ec7330e8e 0x14bc2af414d950e 0x1d640a682d10f06 0x314461580dd00aa) (w 0x3dc56f40558e8e 0x14449081d501e2 0x165c15e815103ce 0x17ac2f687bf0bc2))))) (q (q (q (q (w 0x16c4628414d825a 0xc0c1428857029f 0x1154369814d0eb2 0x7dc39987070ed2) (w 0x2a6a0a6c43f0dde 0x1543ac814d05ae 0x30ac3c1874701ba 0x37628f855e80ab)) (q (w 0x2c0a0a6c12d1321 0x312459f41938392 0xa9c59f41d580aa 0xf820f3c055061e) (w 0x272458f425589b6 0xdc0f680a0875b 0x14cc03e8015186e 0x13dc48d84870ef6))) (q (q (w 0x1de432e85170aaa 0x105c04083a90e0e 0x20b42c4859f0cde 0xd9203ec9910b42) (w 0x19fc4c289db13b2 0x160c306807d0efa 0x16ac2fd86030c0e 0x228c3178461088e)) (q (w 0x105c20985a10f7e 0x60434c83a91322 0x1da408a82a7062a 0x1d1c09685650ef2) (w 0x79c3698b3f0f06 0x2d1c114873303aa 0x1e043bb8c2b00aa 0x1fac0a6407d8dde)))) (q (q (q (w 0x118462486390da6 0x1ddc1d9843f167e 0x8bc34c82310efa 0x1fac4c840a18dde) (w 0xecc0eac4610c72 0x1df418a81810d32 0x10fc2ac8255054e 0x1d1c62486d3025a)) (q (w 0x79c153830e83cf 0x15403e80a1167e 0x1ddc3a38c2b0f06 0xaa40a7407d8dde) (w 0x1e0c02a807d0143 0x1e0a02ac7471856 0x11ea03ec7470a82 0xd24248414f88ca))) (q (q (w 0x14f20f3c47708f6 0x19bc45941ed8932 0xf86136817684ab 0x80c042808b1161) (w 0x4bc49b43e38336 0x12460788c4a825f 0x79a297c46508ed 0x85c0fe458388ca)) (q (w 0x8fc12182b707c6 0x17ac3ec85cf100a 0x215c377819b0606 0x1c1c3bc87690f02) (w 0x203a1f1c7330eb2 0x15438e86ef0122 0x66c2c8c2b9056e 0x1d1c02a871d0e66)))))) (q (q (q (q (q (w 0x2c0c24e897a8bc3 0x85410f877d099a 0x2c6414285b08ce7 0x150c3bf85e10ce6) (w 0x1ccc3a3819b07c6 0x1d6403e80550e3a 0x20142c8874687c7 0xc0c2f585cf0e66)) (q (w 0x16463ac88570f02 0x27d419385231389 0x248c2c885e1832e 0x150c3bf84dd08ce) (w 0xf8c3bd807d0e8e 0x19ce23388ce8b23 0x1dec2c885430efe 0xf8e03e874707c6))) (q (q (w 0x20122c8c08911e9 0x203e0cd8b2711d6 0x27d40cb85d31009 0x203c3bd84dd08ce) (w 0x13443be8327043e 0x158429184c5099a 0xacc3bf84550abe 0x1ccc3c085430562)) (q (w 0xb4403e80550e3a 0x1d1c1f182d70da6 0x147c3bf45d38eb2 0xb5c2e98543183e) (w 0x1d1c3ac83e305a2 0x1bba1f1c07d0a8e 0x1244377417182e2 0x203e274877c8ba7)))) (q (q (q (w 0x13e44e4898917b1 0x1a6426684d71167 0x85410d82190efa 0x7f400b859111d7) (w 0x1c1c3bc87690406 0x2f6c3be49378336 0x19ea4bdc4870912 0x11dc23c8465003e)) (q (w 0x17f4332851c8cf7 0x11dc29984650826 0x199633786710a3b 0x24de0cd893704e5) (w 0x173c3f1866d0a39 0x19942e189370baa 0x66c3bf87810a8e 0x22c3774665847e))) (q (q (w 0x22447588f5126f 0x1de43b4820303fa 0x5e437749c58e0e 0x18fc19985710112) (w 0x218423b847908ca 0x27142e185c70ce2 0x90c0cd87070ed2 0xadc332826b0572)) (q (w 0xf8c2a1877f12f6 0x15438e807d0eee 0x199639987810e8e 0x80c00d8a5f0ddd) (w 0x6e3838769057a 0x19ec4e2c0f10ddd 0x1ccc0cd87070ed2 0x15c24ecc0550e3a))))) (q (q (q (q (w 0xaec4ec8333018e 0x17fc1e2801b03a6 0x104c133863f0c82 0x11e4299851d08ca) (w 0x1f8c2f1866d08ee 0x17542e885cf0b8a 0x151c383876904de 0x1c74399819b0eee)) (q (w 0x1d1c2a1897b00aa 0x199403e83e30f02 0x9d40b882bc8037 0x11dc32685d90afa) (w 0x23ac61b864108ca 0x1c1c3bc820303fa 0x3fa063c19b0efe 0x19ec31f81310b26))) (q (q (w 0x11e4603801f08ca 0x19c415e827508ee 0x17042e185e30aee 0x66c3838769018e) (w 0x174c13a401f8522 0x119423b864d0bb2 0x74461b856d0c82 0x6c145801f03a6)) (q (w 0x1da40cd897b0cca 0x1c7439987070ef2 0x1e041f1807d00aa 0x23d200dc7470a86) (w 0x1da41398089002e 0x2e200fc7070ef2 0xd641aa86990302 0x123435c87d70442)))) (q (q (q (w 0x19b4299841b090e 0x15d4329801f0b9e 0x7f403d821511d6 0x1c7438387790406) (w 0xd14399823f0ef6 0x4840be80e4803f 0x1f5c1ac82a70246 0x9cc24386b901ce)) (q (w 0x19bc2bb85330836 0xc9c399801f0b86 0x1dec23384dd1246 0x164449b871c803f) (w 0x1da410181fd11d6 0x1ccc3a387070ef2 0x31e03e80550e3a 0x171c430809102f1))) (q (q (w 0xf5c00f826b018e 0x144428a863d0a2e 0x1ccc11e82b9056e 0x1ddc03e80550e3a) (w 0x1dfc3bd86ef08ce 0x7e1f187470a86 0x15b2063c0910e39 0x5e413784910516)) (q (w 0x2b5c30c87eb0bb2 0x295c46183610efa 0x23ac0e781d30576 0x1de43b482010406) (w 0x119c26e87770e0e 0x7d207fc5430efe 0x15840b684c500e2 0xbc422a817d11d6)))))))) (q (q (q (q (q (q (q (w 0x4b409786d30ada 0x1de43b482bd024e 0x2f7c0788aaf0e0e 0x9bc13a828b01ee) (w 0x170c3ec85e30aee 0x1da400f80ff0b82 0x1c7439987070ef2 0x1bbc063878100fa)) (q (w 0x1dfc00d877b07c6 0x178402a87470a86 0x1dec26e84671246 0x1d1c2a1877f0036) (w 0xaa42d8401b80fa 0x1d1c050801a803f 0x7f200dc3e300fa 0x14ba038c1eb03a2))) (q (q (w 0x94a050c4fd12f6 0x148c2af40ff81b6 0x203a097c859064e 0x1f6422a865b13f2) (w 0x7cc16d80710da6 0x1472038c2d103d6 0x173c3f1866d146e 0x15c2098c26f0baa)) (q (w 0x9d404489c5002e 0x193442a85d90406 0x30dc0ca86410142 0x25ec03881310516) (w 0x1c1c3bc87690336 0x5e3bf85470e66 0x20440cb89f5025d 0x119c49186ef018e)))) (q (q (q (w 0x1c7400b877b09ba 0xf8c3bb807d00aa 0x6c15982b105a2 0x5e3a385430efe) (w 0x1dfc00b801f0f01 0x1f43a383e30a86 0x6e2668b2a802f 0x137423385231875)) (q (w 0x1565ef86ee803f 0x1c610e807f1621 0x1072050c7f903fd 0x2ce2063c5ab0c52) (w 0x2a04140412f876a 0x20842f580e70fb2 0x2c6c4c54131860a 0x6cc54a827d1696))) (q (q (w 0x746048813082e3 0x2c720e9c4d70ef9 0x64a0fac1a51016 0x8b40fa423f845a) (w 0x7d600b8943099a 0x7d2133cb4b1639 0x7d603e877d047e 0x1ae216dc2a3002d)) (q (w 0x1ddc00b841b0542 0x119c62843338f02 0xf16080800c86b3 0x163c1c085b50041) (w 0xc1c182829505aa 0x13bc3dd86630bea 0x1c1c3bc83a71002 0x122400b82690e8e))))) (q (q (q (q (w 0x190427f87228043 0x842a1826508ca 0x1c1c3bc87690ef6 0x1e0400b82690e8e) (w 0x5c41ac88188043 0x1c743bb87470042 0x1d641998547002e 0x8638e81f500fa)) (q (w 0x31440fac1c517ad 0x69410842658e8e 0x22fc0d28b1c8667 0x99a1acc3330ace) (w 0xd64234851f1642 0xb6c00b856704ca 0xd6642c855e84cb 0x9940d98c411699))) (q (q (w 0x1c74010801705b6 0x20c1ca402180fa 0x105c209844b06e2 0x17cc43e882708c2) (w 0xbcc18281450bd6 0x1ddc3bc876905a2 0xe6c03e85470eb2 0x10fc41c8a9a84cb)) (q (w 0x205c1cd82650ac2 0x1d1c11c81c50d32 0x1f426687590eee 0x99216dc021042a) (w 0xc9c1da8699043a 0xbcc22b865d0a46 0xb6c00d89c9163e 0x1f426687590f02)))) (q (q (q (w 0x2dcc46142658042 0x840fb826508d2 0xd42132c07d099a 0x13344e742db876e) (w 0x7dc3a3826518a2 0xc12132c07d0042 0x87c3bb82d1158a 0xd4624480210eb2)) (q (w 0x10fc22a83b10da5 0x30e21c0c7770ac2 0x21541d8c3050566 0x131459386630bea) (w 0x1d1c10f83510702 0x1f43be87810ef6 0xd4613280210eb2 0x68a1c0c19708f1))) (q (q (w 0x1da42f587d9074e 0x11cc00b82690ef2 0x157c268801e8347 0xb5c36984570ac2) (w 0x27d40d1830505a2 0x87c2a38747035a 0x1df43c0801708ce 0x1d1c132835118a2)) (q (w 0x8403e87590eee 0x12541db84fa803f 0x5c15185b08043 0x1c820d1c74718a2) (w 0x10fc4af4265876a 0x7c0d1807c86a3 0xf8e4ce8326803f 0xec220ec2a503d9)))))) (q (q (q (q (q (w 0x13bc3ec86630bea 0x1dec3c084891002 0x137c38e821f09ba 0x68c26b877d074e) (w 0x1f43ac87770e8e 0x6945a6401f803e 0x65c07382808347 0x12a445243b182ee)) (q (w 0x20c0ff44958a4a 0xc0a27fc767043a 0x1d9c3a0851d851e 0x15f614786ca8a5f) (w 0x6522c7c0810e49 0xc0c18282870446 0x11846168c250cd6 0x1c943df862f0bd6))) (q (q (w 0x1bec2c8c3a90447 0x1e5c38887650f5a 0x102c204885f0ee6 0x164e1f887e900f6) (w 0x7fa2dac21d1181 0x2ae22e0c3050fe6 0x224c41083af050e 0x1fc1d7c0fb0446)) (q (w 0x1d943d686fb043a 0x217c3b987970e22 0x71c2058409080a 0xeba2c9c3f10b26) (w 0x1d943d686fb0102 0x217c3b987970e22 0x8542058409080a 0x7ea1d7c3f10b26)))) (q (q (q (w 0xb2c14081cf032e 0x5dc168812701ce 0x21543f5830502ea 0x7643e141fb8bea) (w 0x174603d88208b27 0x6e45e7821301ce 0x164e0ec859305a2 0x99a2e9c53f0ec5)) (q (w 0x153c41045e1834a 0xea4230839707ea 0x1fc0fd86190c72 0x1bec2f081c7043a) (w 0x164c00645e18816 0x164e10a88a10b7e 0xe5c3cf83290905 0x7140dc83a91586))) (q (q (w 0x71c03f81fb0c32 0x1bec2f082150b26 0xebc20587650f5a 0x2d8c5fa43af830e) (w 0x102c35245938e4a 0x16421d7c3af0bc3 0x164638887970ee6 0x70403f87e91259)) (q (w 0x217c37d859100f6 0x16461f8840b0812 0x16442ffc40b0f59 0xa842f083af169e) (w 0x24c00643af875e 0x76c1078a77162e 0xb222c8c2f90456 0x5ec2c8462985f2))))) (q (q (q (q (w 0x257c3d24665875e 0x142ca81328cf7 0x224a061c0c30267 0x8f431445958122) (w 0x1c923e1c271024e 0x14fc28d47f38122 0x180433483770aa2 0x85c1438a630aea)) (q (w 0x18bc1828461122e 0x16743df86810bd6 0xb9c20484050fe6 0x1b7c39f86fb0892) (w 0x1dcc3cb87110f5a 0x2d3c33281c70816 0xb3a28dc3af02f6 0x1fe410146659772))) (q (q (w 0x73c405c1770cd3 0xb3c0cb80e7101f 0x32408c27d04fe 0x230617c88199496) (w 0x23d645088eb9276 0x50449bcba10019 0x2676126862892f7 0x324e2c1df1629)) (q (w 0x6dc53549cf9276 0x41413f8281058a 0x504218800d1742 0x1ea20dbc8a111ea) (w 0x5ec0db48f58a7e 0x174e12685d2836f 0x6de1d781b70a35 0x1fcc0e085931259)))) (q (q (q (w 0x146e14283f10e7e 0x3cc1bc804d115d 0x5cc0ba815101f2 0x23d41268629024e) (w 0x165c41384610a36 0x102420287bf0b9e 0xb9c2f585ed0be6 0x1b7c37d89170892)) (q (w 0x1e5c38887650f5a 0x6dc142840b0ee6 0x24b2026c3af02f6 0x1ec03f81970fda) (w 0x1efc2e7872517ea 0xb2416883030bd6 0x20456941b787e2 0x6dc37843af8de2))) (q (q (w 0x218c09e83af047a 0x2ee20dbc75b0e6a 0xa841d7c93b1142 0x164e53e851b859e) (w 0x164a2f6c7c102e9 0x1a6c3c781b7027a 0x9222c9c187009a 0x1f0c4a6492d8a7e)) (q (w 0x245c2f587bf0b9e 0x1bc439a886301f6 0x1f0e3c7875b0daa 0x27663c78a7d0c51) (w 0x228413f81051789 0xa843c78a7d13eb 0x164c0bd87c313b2 0x127c39d404d809a))))))) (q (q (q (q (q (q (w 0x28de1d486908b27 0x297e34882270b25 0xc6e18b831b07ed 0x63e0c7818b04e9) (w 0xc12535c1db038d 0x297c2c98a77987a 0x8440e34a5f946e 0x85403d819703f2)) (q (w 0x2a0610e88b683f3 0x1a440ed81c7121e 0x2b04535490f839e 0x2a6e4878725150f) (w 0x1a740ed821d038d 0x13941bb89aa8d3b 0x7be2a8846103de 0x15d2272c21714d5))) (q (q (w 0x7bc61684e5031e 0x102420285390a2e 0xc1418182870d3a 0x18842f5862f0636) (w 0x167c3df86810aee 0x243c07d8a9b0b3a 0x63e16782c905a2 0x2372272c49f09f5)) (q (w 0x85429e849f10e6 0x17ac13a8305032e 0x3ec2cf87bf0aee 0x2b0446981c68d3b) (w 0x1a7454d872500f6 0x297c29e469d847a 0x2daa34ec18f0d3a 0x14f4243849f09d2)))) (q (q (q (w 0x18bc138846105fa 0x16843df85771146 0x234e07d87250b3e 0x71c14c85f51151) (w 0x11840ed85df0c72 0x1c043488a370b52 0x16a629688d30e6e 0x153c2a682cb150e)) (q (w 0x1a7416882e505c2 0x63e0c7823d022a 0x234e09e804d02f6 0x127432d8c010ded) (w 0xd9c1c9832710fa 0x1484285843b06c2 0xea42038539090e 0xb445608a80921f))) (q (q (w 0xb3c16481cf0ffa 0x1bd409e832f121e 0x1a2c29f85f90df2 0x5ec02682af11a6) (w 0x3ec427894c91a7 0x30e02980c2909f 0x234e02682ad11a5 0x2b6a174c5e705d1)) (q (w 0x14e429e8509093e 0x121c60088808bcf 0x228c4168ac30a7a 0x67c04087250b42) (w 0x1bf40bd86a7009a 0x13415688d30e82 0x243e0df828091a7 0x186165806102dd))))) (q (q (q (q (w 0x71c46e8ac11041 0x127c14080e70416 0xb4415f81bf038a 0x14f449d800d00c2) (w 0x5ec4ab8baf01c2 0x2584030c2a51142 0x234c02682a5027a 0x26ac44589609357)) (q (w 0x234e02688d3054a 0x266a4d5c07f1041 0x297e29c81210a42 0x298a535c5090985) (w 0xb142f34a81850e 0x13454dc0d704ae 0x2ae617c82c6955f 0xb9c2a689330db5))) (q (q (w 0x154423781ee958b 0x127c562830515bf 0x1024202853d090e 0x228c2f5862f0636) (w 0x16843df86810c42 0x3ec4a6859d0b3e 0x87c2c9853c958b 0x71c04888b71623)) (q (w 0x2b1436582e703b6 0xcbc2f24ac5839e 0x71c36c86711633 0x25340ed84670b3e) (w 0x118c56284490d96 0x2b1628a85130a2e 0x28041d38c5b0f45 0x1b7439e844901f6)))) (q (q (q (w 0x2ae42178ac50a7e 0x1345578ac5824e 0x10c0904aaf91a6 0x257c440853c9637) (w 0x12140188a5e963b 0x66c3d085390a12 0x9d40cb8b99038e 0x2c9e01c823d058a)) (q (w 0xe74202832f0ca1 0x28044af8b1d0746 0x19463cc87750a5a 0x10242d7c6010b5d) (w 0x111c3cc8775055e 0x145423186510886 0x3ec37084fd164e 0x18bc2cf86710aee))) (q (q (w 0x1946093894d0f7e 0x85410f88810399 0x80c0ff81970336 0x73c0ed81c70122) (w 0x25342d085c51572 0x194412b81270e82 0x4fc00680390ca3 0x2abc3a08141085e)) (q (w 0xab44698187009a 0x142429c4aaf809a 0x2c9e16284c3163b 0xa1c10b83790b4d) (w 0x544230895f0aa2 0x209c3408917060a 0x192c32285f50b32 0x1ff40cd847b0c9a)))))) (q (q (q (q (w 0x144c23185171572 0x1bd41978b270a2a 0x1b8c09382af0bf2 0x1b1c1738ba70de6) (w 0x10c42178bc30dfa 0x1b9c15683798dfa 0x1666469804d155e 0x169e2d082fd11e5)) (q (w 0x71c0488177122a 0xb4416581cf03b6 0x101423881ee8c8b 0xc1423083a3073a) (w 0x1efc34085eb0c5e 0x76c58a41ef8b3a 0x1c9404881c708e3 0x232c14381ef11e7))) (q (q (w 0x3ec36886d70c8a 0x2b7a557c629047a 0x102420285390a2e 0x17ac317831b060a) (w 0x167c3df86810c42 0x128c4c74adf8b3a 0x14f4290850b0876 0x2ce631485391657)) (q (w 0x2d2e043808d0265 0x1b741738adf11e5 0x2d4607d8b390a7e 0x1b6a5b1c1db1731) (w 0x66c10f86d90cee 0x65c10a8b63038e 0x15dc2f58275060a 0x34479859f0f7e)))) (q (q (q (w 0x18a44e2823d04a2 0x14fc2a786dd01f6 0x61c2cc8b510892 0x2c5a479c04d11a6) (w 0x2d4604881c703b6 0x297a5b5cadf02ed 0x2d445b58a5f81ce 0x2714128800d0072)) (q (w 0xb9c224862916a3 0x23cc29f873d0d96 0x234c0c38599009a 0x14f2479c04d055a) (w 0x2e661938b738946 0x13429f8b390df1 0x2ce6479859911a6 0x66c0068b63038d))) (q (w 0x1bd44e28251032e 0x173c2fc86f904de 0x1b1c48b81870bd6 0xa14314823d0a7e) (w 0x23cc2cc88d31672 0x1673 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(9,145138152308745),(10,827026162938685564888883011598),(11,117660227911766),(13,139104395854000),(15,117660630597718),(16,8892402627246401388689),(38,5111781310319020875172311242842199),(42,963870386016665623),(43,1504383700329660486),(48,23021427554724308896170395758455688204742753263647),(54,133605092581515),(56,19647258430253989441560593),(62,138552827920470),(76,11678122127),(77,139103389196475),(80,1292559484488859662),(87,66498631687124958158471313),(91,936836693155233932),(97,163425616491775641710397349894),(99,297135835747199956538173702168),(100,8154330176473512747144),(110,1139547611231649980),(127,116010960470195),(151,132505379938449),(152,455617245211614282398937899022),(153,163425615864559321056148537350),(166,1288061931101593617),(167,13209463093723203682342),(174,14832328853),(178,121508719665298),(180,5111711970866040685487522242003084),(184,8781690611767021273263),(199,22747273274202588201243591338732333408912253919263),(201,139104395665584),(202,1819509228529090594),(207,1134986279256858705),(208,1324114368627269638),(209,1089973376754573487),(215,16309346334),(219,614076294824792143568011190289),(227,1425454),(232,55617339503370884081901599),(233,131406001733718),(234,3579082725447916797969),(235,1342104577746755594),(243,108816532174566936611143718),(246,136904701452472),(247,3200327097113337269127989346208660406762176564),(250,1139547611231355057),(252,130845172359183),(253,8782746403573205529156259024199694),(273,11419096710951620922172700932881846857446371500046),(285,1085473625417711761),(287,139104395665583),(292,11289920815357093109778),(295,1094475876802961555),(298,1896143544348737592),(304,3166841946425881866471200815241582892791603226),(306,76473745654671269252628625),(307,71939314343690258917744806),(365,1085497268072161425),(366,7084252354570109820987),(372,307039355139028688265558638620),(383,9335151500566752788566),(397,188022327369750),(399,14794739153262386675778),(405,4427691503485559865415),(409,1071957328440713358),(410,12027736550504451858438),(411,9298253519815964197066),(413,16309346502),(424,193528878473313),(428,139104597115068),(430,133056746307754),(434,181424519471114),(442,183624683593798),(444,188591534528305622696679572696706747050683722675707934),(448,1612380482799722566),(449,97025631923314147166126128),(454,8154384215269987958920),(470,9335137999664952344752),(471,842274297670361241),(472,10552366373101231136782),(478,16107839632),(479,117112015749264),(481,16242204894),(482,824242854582894726),(483,1522279351851835410),(485,71937949248593409650835594),(490,16912957470),(496,10551794345579810906126),(497,544755279881912061228758548633),(498,1089992620221554834),(508,16980582643),(515,1044936275129983006),(519,16911917086),(526,1121523314298642585),(549,307039356319737415769300418588),(555,139103053611165),(556,235852828254300),(562,23757471843),(565,136355885244595),(568,9298023807094151676058),(581,12617998475),(582,1621357445551800392),(583,297137347494842340577020051490),(584,117570471175457090184601610),(586,5132066197919072488653884682371286),(611,106115557187614),(612,436943330768368017234863737490384722690082),(613,1139543761531543739),(615,132507124736170),(617,9335169527061703000269),(626,1121528814340014256),(627,1292568831210217497),(632,15906709713),(639,91283197404676953634848785),(653,842273747578863769),(654,1441218405574606903),(661,9150688559029829476539),(663,96723363592974675926261820),(674,224308694499386),(692,14351864145614343323654),(693,1135028616293875868),(694,1747451634491162658),(695,282280554242613596177798807570),(696,14942159955973048975366),(697,15089733908562725388294),(698,1842027226665943074),(699,3449143),(700,4169432579004432842800),(701,1292559484488826894),(702,6715317470896962609180),(703,124828527693181698831540238),(705,891425040207164606059832467494),(706,3285257),(707,3350793),(708,3481873),(709,3514641),(710,3547409),(711,1288077325875011601),(712,76171108150694668290719889),(713,1121524412534620214),(714,2398328957552807895062),(715,3416349),(716,23021304880208775063908761949469703058002939666497),(717,3023135),(721,14315123807345938333762),(722,238054401105934),(723,86742825908830142032330766),(724,839205276594127969204972111551413456189017969558047155264401050894350),(725,14499591248083033849922),(726,217711624732730),(727,307043587818360484003345612858),(728,139104933011640),(729,8781690634858845749391),(730,11806461178466844139537),(731,3350823),(732,3186987),(734,3187043),(735,828762948495417479),(736,792372905941800154085466693646),(738,3481903),(740,34155991687194967395319822),(741,3186995),(743,3383607),(744,5276061572045281157142),(745,7084391998052113555520),(748,3547447),(750,297135834677153679078179749912),(752,1116971878935355408),(753,3416379),(754,13208332681418425950255),(755,76171514208775909047427242),(756,1441187618846343197),(758,176473696845838),(762,3547457),(763,3187015),(764,15503171614),(765,14647165200672710262850),(766,3285347),(767,1135043453861503063),(768,14942313105852063088706),(769,15052993570294320398402),(770,14161469587),(773,3187019),(776,3023183),(778,360328654200455182),(779,3514703),(782,238048629981232),(783,842273746773524627),(784,3449175),(786,9187564043226112720977),(788,9298023807094353002650),(789,134704336044232),(790,1445717610041311280),(794,3023201),(795,136904768495799),(797,4169450593402942357552),(798,133605831123122),(801,2941281),(802,463036120735138865434935418902),(803,2941263),(804,31435871654542306642878486),(808,466930023325677816351430544012420307895025247039993351654547270667714239396241439),(810,7895909072372517560347),(811,1094496770007195795),(812,333304857412976654),(814,139104597450972),(815,16175128798),(818,842270997189116038),(819,8929066404873044705419),(820,1292558934397468686),(821,15089999657227778498594),(823,3449209),(824,3449191),(825,1139547611231740086),(827,75264598474125007723561105),(828,1914091971287842864),(829,12987624852548561412188),(830,238046347968526),(831,508947441903681553),(832,3416445),(833,8539496118570289373311757392994342),(834,16644243543),(839,16712007863),(846,22747273274202588201243588617948136894907046920223),(855,16711999671),(868,4464634540573453680696),(895,16980582641),(907,1139547611365736648),(912,1139547610761756872),(913,123616834470152191827386402),(914,1288077325875011598),(917,139104396050513),(983,783705507583754289),(984,8781492448984833335435),(985,864786795631353905),(986,1504264404458881094),(987,9150233644884560453681),(988,11142049619144025038865),(989,3383655),(990,1445712111812001830),(991,3383583),(992,2629919),(993,623996740285039763058804392023),(994,1117019159009239136),(995,1445681871819456550),(996,1080947481573720161),(997,136355549216880),(998,1616858794464968760),(999,2941215),(1000,157784281120816),(1001,103366643654795),(1002,4464634540573453647920),(1003,133606233923782),(1004,3383599),(1005,2892063),(1006,4169401060402902851606),(1007,36574286156372784414244886),(1008,869297544366366874),(1009,3481959),(1010,100617260687510),(1011,12282380438),(1012,1071959527463968910),(1013,3547423),(1014,102816082608270),(1015,37480722248663320767070242),(1016,11142297321521979711530),(1017,1288077325875142687),(1018,9335147008512400974026),(1019,1441214007528063023),(1020,2482463),(1021,8855139778499468304443),(1022,94012136865822),(1023,999917328065044615),(1024,15200662114419358572592),(1025,1094477525801844870),(1026,11437526296992653131814),(1027,999917328803635350),(1028,3023207),(1029,1734183115005848895502),(1030,166578092195854),(1031,6308998163283954548750),(1032,463045192032744552131226492942),(1033,1288059732078305294),(1034,725165861937872960),(1035,139104396050640),(1036,846779544618811526),(1037,1139547611231568050),(1038,1139543212849643722),(1039,2398346976348290072590),(1040,2398346971950243561486),(1041,851266649557827642),(1042,6752228991040782237832),(1043,3514721),(1044,2892097),(1045,176478126571600),(1046,3481935),(1047,132504104665248),(1048,2744623),(1049,157786428899408),(1050,10537361542),(1051,851266649558089786),(1052,29319845686888028321480733),(1053,247613398103517356856889933858),(1054,8781690611216795689130),(1055,16309215430),(1056,1445681871819423758),(1057,2629943),(1058,2398324453952576495638),(1059,12728703817006916894786),(1060,1292563332980850710),(1061,1292563883072208918),(1062,2810143),(1063,3209985700644520189978),(1064,18438295717155610424459286),(1065,963870386218524806),(1066,3547439),(1067,9150548936445525671993),(1068,16980353224),(1069,1116992769656283190),(1070,1117010367546662966),(1071,136353804632118),(1072,3514655),(1073,1116998272918749241),(1074,7895909093815544946774),(1075,16711614631),(1076,1139516821147631770),(1077,103366643826827),(1078,1589797059895312398),(1079,1589797059895279630),(1080,122060220317843),(1081,1071959527463968934),(1082,129755929600175),(1083,1085473625686343855),(1084,133606502359210),(1085,2398346971951317434382),(1086,3383631),(1087,2892111),(1088,9298280537558256320614),(1089,139104933011688),(1090,2744607),(1091,9335137999662871871633),(1092,1040432130981970062),(1093,138550747488286),(1094,1134992872366907451),(1095,8929061886975671803965),(1096,13208413754460270542886),(1097,2398328957551734079502),(1098,74957828291419568188260376),(1099,73451135836049853315932199),(1100,1771099121151404851214),(1101,1071962825931669646),(1102,1071962826468614286),(1103,1035930179346415643),(1104,842274297670213779),(1105,3481969),(1106,8929224051753341321418),(1107,138554573168849),(1108,1441187618644942865),(1109,226503757889592),(1110,1400645325454360590),(1111,2028448957264014187361744988487686),(1112,247607957051759257103510880262),(1113,76473524293743486061379729),(1114,226503757889584),(1115,2398346971951317467150),(1116,1116976274834137143),(1117,9335169527061367455956),(1118,130857051578507),(1119,130857051480203),(1120,76169411027704845035520134),(1121,1139543212849643690),(1122,864757652734271518),(1123,1139532765609935048),(1124,999917328333758611),(1125,2398346976349900914710),(1126,122060555894859),(1127,1139547611231699126),(1128,999920077649698963),(1129,2810217880884860237293549267878609263992168513),(1130,1103514963975757970),(1131,7674633744322086928520),(1132,1121528814205984944),(1133,1139544860908855483),(1134,1080959577744744497),(1135,8855301942176215605295),(1136,9150449786876590481433),(1137,133605092835482),(1138,132507124990160),(1139,9298280542513911357661),(1140,93698650796001910482845718),(1141,623979815139079688820968595602),(1142,16711614569),(1143,2040052),(1144,122059885076619),(1145,188590529578670285323540577890055733538082997343363103),(1146,136355683213432),(1147,136355885326525),(1148,12953551008),(1149,128107333427404),(1150,1139540462862344379),(1151,1094477526070509718),(1152,1094477526070542490),(1153,139104060407869),(1154,16712106185),(1155,116561923940489),(1156,130857051701387),(1157,133605562704022),(1158,139103120760986),(1159,128105454166166),(1160,851278746333962378),(1161,1094498968359362743),(1162,2066283061724846407694),(1163,1441220604597829661),(1164,828750302635278481),(1165,132506990731457),(1166,1121524414682103894),(1167,869298094524833945),(1168,1288061931101593622),(1169,139104194674893),(1170,6604186610205802545166),(1171,102815746965565),(1172,2066283061724846440470),(1173,11437373169657520209951),(1174,11289970354952994185234),(1175,102814740201606),(1176,869298094524833937),(1177,1657386792527921249),(1178,1094477526070411403),(1179,8965959894120512241802),(1180,106115221422225),(1181,12282175623),(1182,869297544769020057),(1183,1139516821147484313),(1184,123314123386402266510065730),(1185,1974494),(1186,1139516820946133145),(1187,136353804386390),(1188,130855441088611),(1189,133604824416456),(1190,1288077325875011610),(1191,13208413754460270772294),(1192,100617193570454),(1193,1035949974516023496),(1194,122060220809351),(1195,136905573720217),(1196,72544035642981357741228062),(1197,109413756493959),(1198,1657386792527863856),(1199,193521630584924),(1200,136901547188402),(1201,1949911),(1202,106115154460838),(1203,136905507061991),(1204,14647165207820274073666),(1205,1892574),(1206,1139547611231781084),(1207,16712098023),(1208,1094477526137757862),(1209,8966189604093008986312),(1210,8781695141208057888968),(1211,83571004678174),(1212,133606636576966),(1213,8965959894120512315538),(1214,436899746759131150),(1215,436899746356125713),(1216,914284056844427281),(1217,599230082293228958457462407307),(1218,360326455177199633),(1219,12322934004627232448586),(1220,139104530301141),(1221,98416425255046),(1222,102816283967515),(1223,14228742344),(1224,157232243359761),(1225,183631797157902),(1226,11806425149669825175577),(1227,101167352135815),(1228,136905573802167),(1229,116560246309013),(1230,76171292618135405923106970),(1231,130857051963501),(1232,1139532765811146906),(1233,122060220710935),(1234,133603213631627),(1235,8781442908838840983698),(1236,297139463225707137219013705794),(1237,19647258394225191952760849),(1238,85222285721734),(1239,1094496769671618707),(1240,16309256407),(1241,2398346975798534291481),(1242,968358042658816138),(1243,16980582613),(1244,1441253593973268509),(1245,1121529913046376658),(1246,122060555313227),(1247,1040453574142902407),(1248,999917328870269063),(1249,100957333674372041076719688),(1250,9298023807092876591243),(1251,9335137990867450216649),(1252,1085498367919333552),(1253,9298276039463368556754),(1254,12322888965331752443921),(1255,100615582793866),(1256,127005942538390),(1257,1094478076094898330),(1258,16175087821),(1259,8929066404872709161106),(1260,76169411027719688576778336),(1261,500916249596007452038377671161135122415682),(1262,79172421288017),(1263,139104395952245),(1264,2028404384168270133653786572439558),(1265,1974487),(1266,133605092442251),(1267,14352192925980401221638),(1268,1094496769671618713),(1269,1585335794821365789),(1270,122060556165259),(1271,120960373448843),(1272,64079857647624576849592456),(1273,183632065593358),(1274,6899911046516069064857),(1275,1139516821147566234),(1276,139104395952316),(1277,1139543211641413819),(1278,999917328266346631),(1279,175934276116540),(1280,3579082725447916797974),(1281,14832697501),(1282,138554573168861),(1283,9298240007917235052746),(1284,12212194982943049449538),(1285,826974172487537723501651214402),(1286,1094477525197996179),(1287,1094496770006950035),(1288,1121502422637977753),(1289,16711999681),(1290,1121502422705299632),(1291,8929061901822569136274),(1292,9335119975917305544858),(1293,8781668103664690380955),(1294,1040453574143172743),(1295,1121502421899804825),(1296,224305472954378),(1297,16712007833),(1298,16711360617),(1299,106115154444448),(1300,1139531666232508604),(1301,136904768495769),(1302,16711999641),(1303,1089974476467519658),(1304,1892567),(1305,76473598085222827482857642),(1306,76473598085223930349969590),(1307,819734303528853558),(1308,1589832797848731696),(1309,3800421136334294564881),(1310,2066283061724846432270),(1311,1089988771796639923),(1312,16712007873),(1313,1860019085119840278),(1314,931005870027791519697861410912),(1315,116009685147786),(1316,30225285546889652440678410),(1317,103366643630219),(1318,1914123853098246158),(1319,9150404751430072582169),(1320,237501021913168),(1321,102816284008602),(1322,94018647244934),(1323,1094505566838538410),(1324,102266796220470),(1325,1071953480082661515),(1326,1445681871819456526),(1327,616567588596869014852717314071),(1328,117269494144196338226946082),(1329,122105197422654854925770786),(1330,139100771664029),(1331,1071953480082661511),(1332,103366643802266),(1333,9039999101682572484778),(1334,122060556288147),(1335,106114684551321),(1336,106113610752145),(1337,76472675500278829288685715),(1338,127005405601962),(1339,37783101264010968750850096),(1340,544755278406032920444406988938),(1341,1616854395612930118),(1342,100617327452256),(1343,1139532765609918618),(1344,1000285777286411092848720338978),(1345,1657454962584191024),(1346,114912589840528),(1347,102815813992463),(1348,6899906535768877908119),(1349,8966135548799832473746),(1350,133605831139506),(1351,2028404386888390116771249403281414),(1352,8966135551548611543186),(1353,702640713217220636),(1354,1040432681274695830),(1355,11142297321521979711502),(1356,8781668103664690380938),(1357,623997044213595122598633955483),(1358,1089973376687194258),(1359,6862837375892594237487),(1360,1346631267655188514),(1361,1445686270402904102),(1362,14430126230),(1363,134706416558269),(1364,1017935575335125146),(1365,1121530463808970936),(1366,4169256927622641041422),(1367,1544899193732812200370807788415578157926593809238651559964),(1368,1035880694544719911),(1369,9335146998065966678170),(1370,9187564047074940698790),(1371,1360178899908419626),(1372,9298023807094353117340),(1373,9187564047075276095689),(1374,508945242880426001),(1375,6862837375893399617562),(1376,9664061455),(1377,1504258906229702670),(1378,1544941849485376207776754509629235183611292854134485032991),(1379,1657386792259026961),(1380,1035927976296177703),(1381,117653515919375),(1382,1080966175620202523),(1383,16912220219),(1384,16912957536),(1385,3209985700644520189966),(1386,127006546550959),(1387,1504264404458881038),(1388,108208048428533889926217758),(1389,1135039063466459306),(1390,105557411618831),(1391,47691105124374883174325268776204337174),(1392,1139516821147066461),(1393,8781496958631842013354),(1394,1139547061408858300),(1395,96768768688294),(1396,824256600088977543),(1397,1085464278964977830),(1398,193520556802065),(1399,999910180568653971),(1400,8781690634858845749382),(1401,1094505566838505638),(1402,1035945574924869696),(1403,1094505566905884838),(1404,130854300278954),(1405,1071983720075149383),(1406,1860043827621675046),(1407,8929070911221921038482),(1408,227054520451086),(1409,139104396050608),(1410,1094496769671348371),(1411,968374537145409671),(1412,127558852591782),(1413,1139547611231781052),(1414,1071980969685639343),(1415,136902151110816),(1416,75262421492520661174067247),(1417,8191322758107861549202),(1418,9298023807093816131738),(1419,96218677125255),(1420,13208332681419566800943),(1421,828746454143238289),(1422,1121529913113247923),(1423,139104060244156),(1424,136905573728423),(1425,122060555919499),(1426,13577348635934797389872),(1427,616567590589220974649289367707),(1428,1139516821147680944),(1429,75264672270102451885334682),(1430,132506990485680),(1431,914332989407846546),(1432,1139547607875936432),(1433,134704335896755),(1434,1139543209829425336),(1435,139104597450940),(1436,188590529578670285323540577890055733538082997343363127),(1437,999920077649698973),(1438,1121527164602957990),(1439,16644751512),(1440,13624295558),(1441,1049465171914449106),(1442,1508732266602610702),(1443,1818799),(1444,133051108442199),(1445,163425615864572832405390508047),(1446,1089973376754573478),(1447,1116998267214422080),(1448,849340764877801268722049559181057850765926512168794424030624829898783),(1449,15503081502),(1450,130857521504398),(1451,9187478466036227449016),(1452,127557711626392),(1453,6936818041062713122950),(1454,1080963972637270070),(1455,6715317436811363737627),(1456,1612345848116207654),(1457,8781492448434473541767),(1458,27381350499),(1459,1135033558256771143),(1460,101167351849095),(1461,338951812232699151307181940703424116080654),(1462,8781442908837834277003),(1463,9298276032309361516649),(1464,9150675058121249792105),(1465,16711753912),(1466,1071986468854382766),(1467,1071960077957988527),(1468,1103503968926605462),(1469,819740354534367366),(1470,130302598029450),(1471,846779546229465235),(1472,842261651407437968),(1473,968375087236792473),(1474,8892402627797902033067),(1475,138554908754131),(1476,1089950282312196177),(1477,106115490054319),(1478,111063225196653),(1479,103366643810479),(1480,133605562704007),(1481,123615100178952994481725446),(1482,999920077112828061),(1483,1085463728873414798),(1484,136903426408632),(1485,1094478076094898346),(1486,842270998262898835),(1487,842274297670353043),(1488,1094477526137757831),(1489,9335169510015715664027),(1490,1657452763560673297),(1492,139104932765880),(1493,1090000867028189339),(1494,136903225057464),(1495,9298262511619103187123),(1496,8781474434036232470663),(1497,124258371362986),(1498,1017916331868340363),(1499,648580472037040158),(1500,102815814008966),(1501,968375087236792467),(1502,1040432681274720431),(1503,8781690634858845888646),(1504,136902151168167),(1505,16241369118),(1506,102814740267142),(1507,968375087236694151),(1508,3200293065054567012813739536248985118822244366),(1509,136129065422557340740153045025876504428561),(1510,8781492448984833540251),(1511,100617059246230),(1512,139104932995265),(1513,55617339958289979032076423),(1514,139104396001450),(1515,1139547611231748280),(1518,1139516821147631786),(1519,963870386016215063),(1520,69518842685763405895426071),(1521,31131869213123432016953358),(1522,2951812344557387202574),(1523,9150620988537844391975),(1524,1085495069049110694),(1525,16309215382),(1526,133605092892873),(1527,11806780977473848311855),(1528,1504242962169978911),(1529,12322888959833321889823),(1530,11437373169657520111647),(1531,411077715929231053555777641851216659103750),(1532,931039112868091513011654033446),(1533,6442835983),(1534,7261929653990899269770839247339551),(1535,1441214007528095791),(1536,1657386792259166225),(1537,1441187618913443865),(1538,101167351931015),(1540,138554573168781),(1541,1121502422369714342),(1542,216198623187427350),(1543,157233317142550),(1544,16241131579),(1545,15975272211790069809183),(1546,16241369184),(1547,16913416288),(1548,2398328957001978265617),(1549,122601989398551),(1550,139104597016733),(1552,963817602411536399),(1553,309521584144439989845096759330),(1554,122408351372412926619615298),(1555,139100771704989),(1556,91284893901607603404111910),(1558,123315045737123898500644930),(1559,1040432681274515591),(1560,837770698042949747),(1561,73147908243494456064647314),(1562,8781690634856228503694),(1566,11843372707403870634032),(1567,1121527164602957999),(1569,1396207697397170198),(1570,16175055023),(1571,106114684526745),(1572,106114617417881),(1574,2250768520160596975638),(1575,139104396042416),(1576,133055268962363),(1577,227051231723534),(1578,1139547611097522352),(1580,133055269781590),(1581,16712081592),(1582,16712081561),(1583,963832448436281361),(1584,123314898163171307683381314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9a5d3c4490d8d 0x1912479c8f31672 0x2ce616882c9047a 0x24448a85a70e49) (w 0x3ec32245a781f6 0x316c3d34645847a 0x76c0e387dd17b3 0x2f6e07d82f90596)) (q (w 0x71c0488a631041 0xa1c17c82cb03b6 0x18a411e86451196 0x180407d87130f32) (w 0x2f6c22184470812 0x180637087990eea 0x16644798741055a 0x23cc37e804d11a6))) (q (q (w 0xa9445089ce8b33 0x23ce082800c8c8b 0x27d2322c1410c89 0x30bc2344c07854a) (w 0x50421884c3001a 0x2284603824d058a 0xa9445088eb054a 0x166602688d30b32)) (q (w 0x20423087db0e49 0x28b43af48d38752 0x16844168ac311d7 0x1a541d480810e4a) (w 0x301e397817b0dd6 0x49c5294c1f830e 0x130c1428b1c9857 0x49c1628431109e)))) (q (q (q (w 0x127c3b04b1d847a 0x71c59587dd0a6e 0x1b3c2248b1503b6 0x3ec58e82ad0ece) (w 0x17940e34b1d8dd6 0x19c40ed875f15ea 0x167c55c846308ce 0x49c21781730a2a)) (q (w 0x14fc3b18b1d0c52 0x1cbc60386eb01f6 0x16643b3804d07e2 0x174c1528960963b) (w 0x166458e8767009a 0x174e2bb8c428b33 0x310a4d5c21d1355 0x76c167820b047a))) (q (q (w 0x167c10a81c70aee 0x2ce439288211356 0x1bc40c3813d0102 0x1cd43ad869b1836) (w 0x16f40a74b1d8b32 0x1e1c530819b065e 0x1e2448b8677050e 0x85410f86710bd6)) (q (w 0x1c94410859f0f7e 0xb9c38487850122 0x200a0a7c78b01f6 0x1e2c58a8141162e) (w 0x2cae3c781db0a7e 0x53c0e381db1572 0x5ec36a86f10a7e 0x1d6c0268735163a))))) (q (q (q (q (w 0x23ca58ec5990f1e 0x228428d827f0272 0x16643c78a7d030e 0x4e60268b1d054a) (w 0x146e2b885bb03ad 0x29f4314897b0f15 0x1e3c09c817b0a7e 0x13415288a10b32)) (q (w 0x174c2cf404d963a 0xb2c185820e8273 0x1ec0cb889a8b33 0x8f407d872504ea) (w 0x2aac284847e8b77 0x226e57685e08ba7 0x17fa555c40b0dbd 0x2bb644d8aab0892))) (q (q (w 0x2c761d483a70d41 0x2c7424983a90d3d 0x2bea59cc4611456 0x1b7436c839708ce) (w 0x66c59c84491526 0x20b43178275032e 0x167c2d087bf0aee 0x1f5a57dc0fb0e4a)) (q (w 0x273419487390936 0x1184317887d072e 0x28dc39e8449180f 0x2b0457d86cb0d22) (w 0x127c5154afb847a 0x295a61bc461163a 0x76c1ca873906c2 0x28dc39e80811586)))) (q (q (q (w 0x176443e85bb0d22 0x16ee31c862f0fd6 0x112436e81db0bcd 0x2bec0e385bb186e) (w 0x22022ddc2ab0a7e 0x5424181a10442 0x65c3d083290662 0x20b413a8ac3072e)) (q (w 0x161c2db85770b12 0x111c301859f0b42 0x234c20487250886 0x1a9c0cf80fb0102) (w 0x1dd43cc86e10e82 0x68608a823d0b76 0x66c515848716c1 0x1efc338862f1672))) (q (q (w 0x1cf2198c7250b3e 0xcc43488a37180e 0x2a1c4c643319582 0x26422dbc725129a) (w 0x1fac2db86911856 0xcc40e38c370c72 0x234c35343318a7e 0xcc619885bb8e82)) (q (w 0xca423388670909 0x20b456183970db2 0x1b742db80810b42 0x112436586891526) (w 0x284c3d045b78a7e 0x1c942d0882d1586 0x1d04353819f0102 0x5f40d083310b6e)))))) (q (q (q (q (q (w 0x16620d0c2ab0302 0x1ff41b082c7164e 0x27341c9807b038e 0x1184317887d1586) (w 0x1bd437c83a9065e 0x2e9c34585f90a7e 0xaac0d086fd098e 0x6860c0817d055e)) (q (w 0x2a1c0938599038d 0x1c944a6807b1582 0x1ce419489788663 0x1cf40408ac3072e) (w 0x14fc1988691146e 0x1d042c786a68b33 0x1fac43e85990b1f 0x166657686390c5e))) (q (q (w 0x16642dbc40b0df5 0x6860c0817d0342 0x1e721fac3f5072d 0x5dc56180e713a2) (w 0x18e431787eb10fa 0x39c4e887a08b33 0x1fac43e81771586 0x2f4a2f3c6390c5e)) (q (w 0x23544f7800d10ce 0x5f41f8824d1332 0x68414e88a10302 0x68414e8961009a) (w 0x22740e34961809a 0x166244ec07b00fe 0x1a8c57683a90102 0x179a2ccc24d0a7e)))) (q (q (q (w 0x1a9c44e8aed033e 0x76400645998b32 0x2b0409381c7059e 0x18e43f5817702e6) (w 0x179e13f80e715da 0x25842cc827f020a 0xa74450818102fa 0x295244ec04d0342)) (q (w 0x9fc16482c7020a 0x228444e84c71116 0x227602681a1053a 0x21ca2e9c4930ba5) (w 0x1ebc5d249618452 0x174c233878908fe 0x1a6c38f819b0f0e 0x30540cb8961032e))) (q (q (w 0x21dc15f8aea8ba7 0x174c13a48778462 0x167c2d085771146 0x1a6c3c780810e4a) (w 0x8f4378873501f6 0x272c1f6850e8ba7 0x9c1fb83c10242 0x2bc424283290062)) (q (w 0x1e224b0c3f108ce 0x2b0c0e389dd10ee 0x305243bc1970336 0x65c43b878712c2) (w 0x15dc310882d04ea 0x204392859f0b42 0x3ec34d878f0ba6 0xa9c11e86f10e6a))))) (q (q (q (q (w 0x21de2338b3c8ba7 0x11ec1b081cf1291 0x66c1978bf30406 0x21de43388769293) (w 0xfdc1ee8847083d 0x2b0c19783a50742 0x1e1c43b878a8743 0x188441683a10a7e)) (q (w 0x204392859f0b42 0x1dac3c281150a5a 0xe8639a80fb0f1e 0x76c1188bcd0875) (w 0x71c3c483610782 0x25244ee839907ee 0x20407d8ac3065e 0x14ac16443a58d36))) (q (q (w 0x1454288863d085e 0x20b41d2878708ce 0x168431086710b8a 0x1a6c04087250b3e) (w 0x1a6c3c783a1182a 0x174c37883a58e6a 0xa9c0268181113a 0x29f43c7441f809a)) (q (w 0x27d40ef82ce8a57 0x228413f8105001a 0x227420f852b053a 0x126c241404d809a) (w 0xb842a685a8883f 0x8f408a869d05ca 0x307c2dd843f150e 0x5840ab82cb087e)))) (q (q (q (w 0x234a2d4c04d030e 0xfc442f804d087e 0x16a62d485e10b52 0x2abc173809116d5) (w 0x14fc2968425087e 0x109423881c701f6 0x1f7462d87608b77 0x16ec58a81db038e)) (q (w 0x16ee212843f01f6 0x1b2c39e82e716a1 0x10fc29f85bb0e5e 0x1342d4817b084a) (w 0x16ec5ed87408b77 0x16a40bd8425087e 0x16440e345bb809a 0xa1c0f787f30b23))) (q (q (w 0xb9c07d88cb0a7e 0x1dcc3cb86df0e7e 0x16ec5a785ff0816 0x13421f85a902f6) (w 0x2dcc50145a9847a 0x1f8c56c45bb830e 0x66c52f82750baa 0x271400687fd0072)) (q (w 0x1be437a8251162a 0x5ec1bc853f0bf2 0x8f402682af0b76 0x16a437386eb0dfa) (w 0xb221bcc5a90b6e 0x1bf22d4c16102ae 0x18f637c85bb8a7e 0x16a62d484250c51))))))) (q (q (q (q (q (q (w 0xab41bcc04d06f2 0x71c03f85e08ffb 0x217c569807b0422 0x8f414283f102f6) (w 0xde43fe81c10376 0x2b4c0488590908f 0x211c0c3840b0e7e 0x1ff41bc8285047a)) (q (w 0x164415685b68b23 0xde602683790b52 0x255c2c8c3e9175d 0x1eb23fec04d06f2) (w 0x934205884791ea 0x16a43fe837910ef 0xa7429c4379809a 0x1ff42cc888a8ffb))) (q (q (w 0x1340be81810b22 0x16661bc81a1053a 0x41426388670bcd 0x166413f827d0592) (w 0x68414e84251142 0x1341bc817d0302 0xde605087248343 0x76c38f807f043a)) (q (w 0x55c165869b039e 0x1bc43ad816102f6 0x1c7a0abc04d0342 0x1b5429f8b2b029e) (w 0x1bc43ad878f030e 0x1cd20abc1570342 0x6843c7815714fa 0x6dc0bd869a82af)))) (q (q (q (w 0x320dbc1a10f86 0x179e49d85998fa6 0x10944ec47fd82c2 0x55c0db824b0ffa) (w 0x30520abc04d0342 0x55c2d441b78a26 0x14ac2e94157809a 0xe8447b81b68b53)) (q (w 0xb2437884210f1e 0xc241d781b7884a 0x10942d482cf0592 0x6840ab81810d36) (w 0x3bc465404d809a 0x128c1934157851a 0xc2611c84fa8343 0x1d419343a1893e))) (q (q (w 0x108604886e6875f 0x1ac22e9cbdf181d 0x1ad23fec8b9149e 0x1aaa44ec8b911c2) (w 0x3be1f88bdf01de 0x303a45cc53f0d81 0x22e436248e181da 0xcce115833292c3)) (q (w 0x6944bcc9510421 0x5bc2688076931b 0x158412b800b01be 0x34c09049c581ba) (w 0x16c429282571336 0x272e02182ad11de 0x10c4fac2ad0241 0x295e57e862e949f))))) (q (q (q (q (w 0x17d40fd82851151 0x13343d24a5f843a 0x2a4e10f8788950f 0x4f44e2c9c50591) (w 0x2abe0c3845505de 0x10ea56cc17b1395 0x2b645574afb86ce 0x257257ec565009a)) (q (w 0x87c18285f11146 0x13c40e280b4962b 0x293c29e88530052 0x149407282ad0086) (w 0x109409f8b7d0abe 0x13c61f882c910d6 0xc0c435c2850a71 0x24439287bf0bd6))) (q (q (w 0xb442aa8b150e76 0x5ec26284cd09e2 0x159402681c7155e 0x10941644b2795fa) (w 0x8e427b4b2b8ac2 0x5da59cc565093e 0x21f404883a707ea 0x87c18285eb0f7e)) (q (w 0x2524516879a967b 0x168433885c5105a 0x159439d87250b3e 0xb4459e8b390122) (w 0x2abc57e8b271656 0x2bf62b2804d038e 0x1714416894911d5 0x1c942cf85a10ce2)))) (q (q (q (w 0x71c57e8add0e5e 0x28b43c348eb8aca 0x17142cf86711292 0x1cd439285a1105a) (w 0x71c47585650122 0x1014223883a91d7 0x257c14382e30812 0x17d441387f7060a)) (q (w 0xe9c27686630cc2 0x131437f86f7043e 0x20ee37986ed0dc6 0x2bf62778487080d) (w 0xe9c18285f11146 0x1bfc37b82ad043e 0x2b6441d8b2b05a2 0x1bc437586e70d8e))) (q (q (w 0x134557817b11d6 0x1182475c1c70aca 0x10fc0e7886d90da 0x22da56cc5610596) (w 0x10ea593c21d0106 0x15842358b518962 0xbbc09e855f0592 0x1bea235ca6508aa)) (q (w 0x16823f9c73f0fe6 0x87c1d386798cf2 0x1fda5b5c7a50fe6 0x2e9610f83a70706) (w 0x1334262840b16d5 0x240a5d3c1c716d7 0x87c3ee8821087e 0x1bec3d2809101f6)))))) (q (q (q (q (q (w 0x2f9a481c40b0e7e 0x8f442c827505b6 0xb6e39f8b2b0ac2 0xe6c24b8ac30f3d) (w 0x208410a84f909ee 0x15dc41682db05a2 0x24407d859f0b42 0x159439f86fb0fe6)) (q (w 0xb6e5d389030816 0x2caa3f9cb4f038e 0xc0c1688903899a 0x87c3df87890bd6) (w 0x24544498725047a 0x1cd4431809101f6 0x61c3f986f10eb6 0x159402688eb08d6))) (q (q (w 0x23545a847f3838e 0x4f42af80dd0ac2 0x23ae532845505de 0x273a4aec21f12b9) (w 0x198a5a8c8a10282 0x24410f895d03f6 0xb2c49d8bb8974f 0xa944508645175f)) (q (w 0x14e425187168c8b 0xa9426887178a7a 0xfa41528b989773 0x2f4e2b0855d08a2) (w 0x13ba5edc36b097d 0xc142f888a311da 0x32603c21f074e 0x30560a082c1132e)))) (q (q (q (w 0x3460fc56517b5 0x305440882bf1276 0xa9445086f70122 0x2f4c1688c071672) (w 0x71c1528b399772 0x30161528c049773 0x14e261bc48b0019 0xa943228c398aaa)) (q (w 0x204415f8c1e9877 0x2f4c602800d0282 0x2ee43758add1876 0x2ee60e382a51142) (w 0x31743c4821f0261 0x1d6c048864505a2 0x23ac0c38bb90de2 0xfc43f982a51142))) (q (q (w 0x19162b2804d038e 0x2ebe4508b51175d 0x16dc5dcc0911021 0x11a44844bd3849a) (w 0x130a602c56513a2 0x24ec0d684691682 0xafc45085650502 0x102c46187a49877)) (q (w 0x102c3d248c388d2 0x87c0e688c3092e 0x230e0488821042a 0x39c08c82790b6e) (w 0x13416882bf1876 0x265c3324c418aca 0x2ebc60a8bd31882 0x19145a788a1038e))))) (q (q (q (q (w 0x133460f46458fe6 0x39c410821f0f12 0x199612682bf180a 0x305449d8bb9001a) (w 0x1d6c0488baf05a2 0x71c45086450de2 0xa842b2804d0fe6 0x18d44af46458fe6)) (q (w 0x87c56e463592ba 0xe9c51c895e8fe7 0x2f4e17388209473 0x266a602c21f1471) (w 0x169431c43ed87da 0x2c7446f886c8b4b 0x11743bb486d838e 0x257c41487f69883))) (q (q (w 0x22a41f082009053 0x8742fa88550fd6 0x31e1a380c687c3 0xe5c23083710882) (w 0xf8430c8639072a 0x1bbc34c84418752 0x1de43ac87330f06 0x191408a845d0ed2)) (q (w 0x31040e38ac10a5a 0x14fc3bf4c438c8a 0x121c602891c9897 0xab43c184490a7a) (w 0x247622e87590da6 0x1914621817b1882 0x1742b94c43838e 0x11842a78c2d164e)))) (q (q (q (w 0x3c407b8395082e 0xea460c86190c72 0x1e0442b8ac107c2 0x1ccc3c186ef0d32) (w 0x1de438387770eb2 0x22ba62bc45d0ed2 0x4a409580f7073a 0x209c0ba817708c2)) (q (w 0x17cc20984170f7e 0x24448b84490bd6 0x1bbc3c088570da6 0x1c1c3ac87330f06) (w 0x1174457c7690ef2 0x310c62b817b1882 0x2abc621c1c70c8a 0xea41f08a50955f))) (q (q (w 0x97c0f282e894a3 0x271617789c498af 0x2abc631c46b030d 0x15fc2f54aaf9886) (w 0x9b442a8bf68aff 0x1f7431c80f101ee 0x19e2632c3a708c2 0x5242b08175098a)) (q (w 0xa1c1828c65087e 0xe9c0488ba50706 0x120c3bd4c65843e 0x65c0cd8329090e) (w 0x228c100839709de 0x17ac2f887d910fa 0x87c63282d1060a 0x24462e877d074e)))))))) (q (q (q (q (q (q (q (w 0x1d6439986ef0da6 0x15943b487790e0e 0x31040bd845d18cf 0x15fe2bf830698d3) (w 0x2e4c630c39d18c1 0x209c0ba841708c2 0x31ae2f585f30f7e 0x85426685650759)) (q (w 0x31943be857f075b 0x1ccc38387790ed2 0xd92636c1c70122 0x257456b895f06f6) (w 0x111c221860298df 0x3186630846098e3 0x105c07b8b9318e2 0x1efc413817702ea))) (q (q (w 0xb4418185eb0be6 0x1bbc369809118da 0x1d64399878110ae 0x1da43bc87070eee) (w 0x31a422e8c6d838e 0x71c6218aaf02f6 0x4244874aaf8c8a 0x1182487c2a50a7a)) (q (w 0x18431c8c43887e 0x1bbc09e8a5f1772 0x1ddc1d482a50aca 0x1d6434c81870106) (w 0x71c5578645121e 0x2284475818680c3 0x2abc030845d054a 0x312c4bd899c80c3)))) (q (q (q (w 0x5ec15288a10f06 0x15842128ad8921f 0x2e9c10f82d1098a 0x31743be83a7180e) (w 0x1d643778091121e 0xa9432281c70eee 0x18622e8061155e 0xb2c0e7866b164d)) (q (w 0x17c42c48014921f 0x161c48782d1060a 0x18e420b8461185a 0x1bbc09e8a5f0c32) (w 0x1c1c3bc8769022a 0x87404187770752 0x243e34c8759030e 0x2abc4878c630f05))) (q (q (w 0x19140e380610f02 0x26763f288fe921f 0x71c0488bd301ce 0x25ec5dc4bd3849a) (w 0x132448b82851142 0x9345e9821f042e 0xb9c224853f0efe 0x1c1c3bc87690f06)) (q (w 0x3182264c1c70f02 0x7ec2ba8639082e 0xb7c171857f050a 0x8024bdc09105a2) (w 0x17ac63587d9003a 0x2444bd83051042 0x87c1d6877c92f7 0xdac03743ad838e))))) (q (q (q (q (w 0xafc00d80ad0156 0x228400681411022 0xeb4056c2a11276 0x25ec10a821f0efa) (w 0x1b4c38387790ed2 0x71c377809102f6 0x15d420b8c70875b 0x31c25e9c2df05c6)) (q (w 0x2fc095801d0ae6 0x1f640ba8201082e 0xc1441085eb0f7e 0x27e25e9c09117a6) (w 0x85410f877d015a 0x13241d6843f17a6 0x5ec36986ef0122 0x1ddc3ac8781121e))) (q (q (w 0x2abc3b487790e0e 0x11740308645038e 0x2b607d89aa80c3 0x1cd434d874905b2) (w 0xa1c5e443ad8f1e 0xea420482228c8b 0x1d143a586930eaa 0x26aa111c72d0e06)) (q (w 0x171435384ff0566 0x3ec39285a10a82 0x15043a044ff9582 0x2b0411184ff121f) (w 0xf54111c01f075a 0x8743228c18875b 0x1a4c07d87250752 0x1d2438187450e96)))) (q (q (q (w 0x7fa27fcac10e5a 0x8744d586458566 0x2524339869e93f3 0x171441689f90d46) (w 0x167c2d085430ce2 0x2b042b280fb0e4a 0x131458a873a8d3f 0x3744b6865d05a2)) (q (w 0x1a7c2a1873d0a3e 0x1a7c39a4aaf88aa 0x61c34fc4ff155e 0x1bda557c3ad003e) (w 0x1bfc16884c5162a 0x150c37c80dd12da 0x2abc374818708aa 0x1bc403081c7075a))) (q (q (w 0xeb603081c7155e 0x2abe0cd8b451585 0x1efc56f85eb1371 0x24422482e702ee) (w 0x1ba43aa86cd01f6 0x844b949b98e5a 0x1e9c4a488810f42 0x1eac33885c5105a)) (q (w 0x167c2d08215043e 0x1c9441085410a86 0x862b280fb0122 0x26e4487888d081e) (w 0x1d34249853c921f 0x2264449819b050a 0x1184312874c9373 0x15d45fa8c710336)))))) (q (q (q (q (q (w 0x1d3c4dc821505fa 0xb4416f82e318ca 0x10243a587450e06 0x18bc2cf857701f6) (w 0x189604887250f7e 0x31c423084051281 0xc0c10b82870aea 0x17ac31786251042)) (q (w 0x3ec39284090f7e 0x1d143a586cd0122 0x189639686e90e06 0xac615982b10b4d) (w 0x167c33885651291 0x1c942d0882d0b8a 0x16c43ce49418122 0x19cc62a87a29373))) (q (q (w 0xa144a089b99372 0x20841818215043e 0x150c3df85eb0562 0x250607d80910e4a) (w 0x2d1610f86ff0ded 0x233c37a84631631 0x17ac37c87bb0ce6 0xb5c5a283050a86)) (q (w 0x2b0a4a0c9410d8e 0x26e400d8c618736 0x87c142873b0a86 0xc144dcc303042a) (w 0x16843df882d0bd6 0x24416b812d02ea 0x18944a086e70d96 0x318e0bd81c7121e)))) (q (q (q (w 0x1b544a082d70041 0x318c39a86f10e92 0x7c1d6817b038e 0xac428e402180c2) (w 0x17142f589f90d4a 0x3ec39285a10f7e 0x7c27f885f1582 0x1bec20586f0875b)) (q (w 0x7c0e383ad09ff 0x1d4a1d6c02100c2 0x17ac29749f98816 0x1c942a087bf0f5a) (w 0x14be4fc888d0122 0x1e9454388b30f51 0x87c181828f18c7 0x1efc41085eb042a))) (q (q (w 0x24439285430562 0x3ec2b289f90a5e 0x313452188aa8a5f 0x218c3a4809115a6) (w 0x7c42f80fb0a5e 0x841d6817b09fe 0x86030801f038e 0xeb633989490ebd)) (q (w 0x1d8c33885c5105a 0x150c2cf85a10ece 0x1cbc2b287250a82 0x71c5a780830dd6) (w 0x1d6c00f86950e86 0x1d8a297c0610042 0x15042a18767075a 0x167c338856515ba))))) (q (q (q (q (w 0x25342d0882d0b8a 0x2d3c375872f025a 0x1d0c297817b0d9e 0x7c0e380210eb6) (w 0x153c602402180c2 0x127c3a743ad980e 0x71c29e8487075a 0x14be0df8b4c875b)) (q (w 0x14e41d687550a3e 0x18401082a50a7a 0x14f42d8852e875b 0x1772455c2a50ce7) (w 0xc1418382df05c6 0xa9462d4a438be6 0x2f2e15a8bca989b 0x1dd43cc87130d4e))) (q (q (w 0xa9409882d905a6 0x150435342d99582 0xb6616c821d18cb 0x25ca634c88d03a1) (w 0xe6c2724c6b883a 0x31aa272c5651586 0x20b427287a11102 0x1eac09681750b42)) (q (w 0x15042a186e10f4e 0x31a410a821f0122 0xa942b282d902f6 0x1e545e542d9838e) (w 0x374351870f0ee2 0x4c42a182d105a6 0x313446e44e59582 0xa940c3845509ca)))) (q (q (q (w 0x841d682d9038e 0x223a272c061003e 0x24409885430b62 0x16c43d14bcb854a) (w 0xa942d84c69854a 0xe6c561879c98d7 0x31ac266801b11b2 0x1b72635c5a1105a)) (q (w 0x31ac0ba812d0b62 0x87c048854318d2 0x13940bd8bcb042a 0x18400f81c705b2) (w 0xb661d68021054a 0x103c2a185b10df1 0x841d682d9054a 0x150c2d8878a85b3))) (q (q (w 0x8415285410f1e 0xb6603082d90e92 0x22dc2f582bb18a5 0x27e400f43ad860a) (w 0x16842e2864489cb 0x2f2e15a81748c8b 0x314e56086458c8a 0x2b0462982a10261)) (q (w 0x178610e85e098a7 0xb64272801f18a6 0x314e03081c70042 0xeb2322c0910c89) (w 0x2aaa322c6450122 0x13344594c6985ae 0x27244c4898e9167 0x73c3d48a87097e))))))) (q (q (q (q (q (q (w 0x150415e87ad0a86 0x17ac181889504b6 0x5d42ce87bf0bc6 0x159436f87a5025a) (w 0x85c63480910816 0x5ec3228215043e 0x71c08a84e518a6 0x841348061003e)) (q (w 0x1fe44c842bd85b2 0x1a6c15982b503fe 0x24416b86d502f6 0x1e2a1d6c091075a) (w 0x15042a1878f1166 0x87c10e87890d36 0xaf43a483ad042a 0xaf603081c70aca))) (q (q (w 0x18400f82d90b6e 0xeb64c4832685b3 0xaf615e82d90de1 0x150c3b385b10ec5) (w 0x1d0c01082a50a82 0x7c5a78061057a 0x8603082bd0eb6 0x12fc00d89c91509)) (q (w 0xa02030c565099a 0x8041838197050a 0x1efc2e285eb057b 0x117401042d98b42) (w 0x139639b85dc8043 0x4c603f821d0261 0x2fd22eec1cf0405 0xe240d045e39086)))) (q (q (q (w 0x71429080b90162 0x13c21c4c53d0a72 0x13c606e856104ae 0x208434e80fb0e81) (w 0x71c048856511be 0x1d0234ec13d18b6 0x8f40e785a7031e 0x1a7416882c90596)) (q (w 0x63e09e81c70aca 0x1e0a063c0c7072d 0x1de434c87330882 0x14b40c780910ed2) (w 0x1a920c7c1c7022a 0x2b4a056c73f015a 0x153c5284441851e 0x1cfc35287ad015a))) (q (q (w 0x1dfa34ec0910816 0x14fc3be8071112e 0x29442da8c3d0a9e 0x1c63c1821d0752) (w 0x1a64399878110ae 0x71c048818f0d3a 0x11ac22a89c4831f 0x1c43c047f9827a)) (q (w 0xab434e86990e66 0x2443fc818f050a 0x127c3cd4071838e 0x65c0cd81cd0936) (w 0x63c4748202831f 0x17ac2e08215043e 0x16843df85770b8a 0x1a7607d87250b3e))))) (q (q (q (q (w 0x22dc12f82e509c9 0x1c0416581cf0afe 0x210e02c81328ff3 0x22562f587bf02ea) (w 0x2c443fc48b381e6 0x22ca3fcc7410a5a 0x22dc410830501f2 0x1cc43fc82d11622)) (q (w 0x454021869d0e02 0x4f40a28091055e 0xe8c0f383349167 0x16c5f2839915ae) (w 0x5dc05f813304da 0x218430b846502ea 0x190430486530ce2 0x7fc33585c30b8e))) (q (q (w 0x244157857f116e 0x87c62d877c83cf 0x73c27e81e68747 0x71c16482cb04ae) (w 0x22520f3c00f0012 0x22dc410830501e2 0xabc00781e705a2 0x320f3c1c70122)) (q (w 0x124408d804b01be 0x15b4430817701ce 0x22dc0ff82e50b8e 0xb2c2bf81cf050e) (w 0x182638387790ed2 0xc1407880f71129 0x182416888b71042 0x1e0c02183a303ce)))) (q (q (q (w 0x1da43bc87070e66 0x71c04882af1166 0xab4296813d028a 0x23ac06f8a7283cf) (w 0x7ba0f3c1e708aa 0x1eb4531853f184a 0xa3c14387970e22 0x18842f5831b0606)) (q (w 0x1024410859f0f7e 0x7be04880fb0e4a 0x170411e82fd15a5 0xb442e285eb0592) (w 0x1c940f785a10f7e 0x1f4c40143a38122 0xe8c42f46098592 0x79c235813d038e))) (q (q (w 0x1f4e07381228747 0x2256164823d122a 0x1efc3e9c7d302ed 0x225416883030bd6) (w 0xe8c39988570086 0x79c09e81c70122 0xf8a44ac02100e2 0x13ec1db83b51406)) (q (w 0x15942bf821f0efa 0x225c3be43e3827a 0x16402d820315ae 0x5dc05f80f70266) (w 0x1f6443e877f02ea 0xc0c2f5853f0f7e 0x1ccc3c183e305a2 0x7240e087690e0e)))))) (q (q (q (q (q (w 0x11ac44a82850746 0xabc010807103ce 0x1c60a281c70122 0x1a5c34689e70019) (w 0x5dc00a80bf01f2 0x162c430858502ea 0xa642e385db0bbe 0x22dc0ff861904be)) (q (w 0x9a404881fb0afe 0xa9445085e683cf 0x301c62d86a08533 0xa9414c82d10262) (w 0x30cc21d4299838e 0x19c5d68a0302d2 0x3403980b10176 0x23ac16881d1042a))) (q (q (w 0x24ec5dc824d1142 0xe8e02182a5027a 0x5b40598bad1405 0xb2c006807300ca) (w 0xa6449d80430746 0x4f40e382a51142 0x18e42a7889a8533 0x17fc2f081fb03a2)) (q (w 0x11ac0e380910542 0x4c43358c2c83f7 0x18e4150841708c2 0x1e043c183a914be) (w 0x1da43bc87070d32 0x11ac0e3809103f6 0x4c601080710532 0x5a20fdc40b11e9)))) (q (q (q (w 0xedc501832701c2 0x1e9c03980bb076a 0x85410f81fb001a 0x9342cc82d103a2) (w 0xa8449d88a11772 0x11ac09e81c70086 0x2ee41268c4a82d3 0x4c40b487830542)) (q (w 0x4f4038829908d6 0x1a22038c1c70042 0xb9c2a784e514a2 0xc1412f818d03ca) (w 0x4c6048857f03fe 0x3ec22482e715bd 0x4c20b4c6910d12 0x5a410e830505a2))) (q (q (w 0x17ac2d085c50a5a 0x97c18241318f7e 0x1e6410e88a91792 0x1a9c0cf87750e26) (w 0x5a63df85eb0122 0x87423088271485 0x1b2c3488a370892 0x4c439287370e02)) (q (w 0x1182098c52d0122 0x1a4451b80a30296 0x169c2c588270d96 0x2440ff88b70b8e) (w 0x73c46f81fe8297 0x158412b82c7099a 0x23720cfc1c701ba 0xc140fdc21500c2))))) (q (q (q (q (w 0x17ac0cf82d10586 0x16843df81690b8a 0x49c212813f02ea 0x23720cfc1c70122) (w 0x73c0a5429998b6 0x52e16482cb047a 0x3ec43e8a3707e9 0xb4418288210bd6)) (q (w 0x4c40cf82990296 0xab40e38091022a 0x111c22180c68263 0xea41f08a510c32) (w 0x1de434c87330da6 0x24408a81310ed2 0x31e2968071038e 0x15942a38a9b1589))) (q (q (w 0xb0c1608ab88263 0x1d04328800c8297 0x4fc0a0842f0aca 0x10c09f842509e2) (w 0x13341ae41318262 0x1440a8419f8db6 0x15d4123857118e2 0x31743c987a3032a)) (q (w 0x102413a818d001e 0x63c1018c5d0ede 0x317439d80fb050e 0x85c40d819f001a) (w 0xc141818215043e 0xb4416082c305f2 0x17142f580430262 0x16843df85970aee)))) (q (q (q (w 0x4fc0ba859d0b3e 0x49c21781410862 0x31c03881c70122 0x4c622486dc80a3) (w 0x244021869d0ff1 0x151c17c81150a8e 0x1a744e5874082a3 0x63e16480910086)) (q (w 0x2c0a0cfc6010e81 0x2cf439d85930472 0xb440cf80430d3a 0x2440288151031e) (w 0xab40638071038e 0x144633891c80a3 0x1582028c071038e 0x2b2063c1c716d6))) (q (q (w 0xb4406340ad8a3a 0x2bb42f58425015a 0x49c0ba87bf0c5e 0x2b642f81c70122) (w 0x7bc36f82e70f59 0x217c0e382db0816 0x14403880ad018f 0x17ac2f085c0815b)) (q (w 0x1c942d087bf0b8a 0x31c42f81c70122 0x2b60288071015a 0x1440568c6d115d) (w 0x48a028c071038e 0x960828281004a 0x79c056cc5d11b9 0x228429681c7022a))))))))) (q (q (q (q (q (q (q (q (w 0x31e16581cf054a 0x31c16880ad03a1 0x9445081c7178a 0x2b60108051054a) (w 0x2302063c8a11789 0xa9401280c71142 0x8415280ad1672 0x2b60288071038e)) (q (w 0x18a2063c2a116a1 0x14405680c710ee 0x228440c415180e2 0x7ec0e8418f804a) (w 0x2ee40c782d1057e 0x10c461418f838e 0xafc61d80e704f2 0x9340c78baf05a2))) (q (q (w 0xa840e385651772 0x8405680c702a2 0x312c3c140ad80a2 0x13141688ad882a3) (w 0xe9c5d3821f180e 0x9340a88c5d0efa 0x9400681411772 0x63e04882a51142)) (q (w 0x4920cfcbd312f5 0x2164266855b07da 0x2ee400d8043076e 0x87c3be8215018e) (w 0x1e040cf821d0d32 0x1de438386d3031e 0x63c26482a10ed2 0x1c402880ad0da6)))) (q (q (q (w 0x1d3a028c1c70042 0x48a038c7a70a82 0x2dc04e80390052 0x4940118852815b) (w 0x12fa05bc159023e 0x842b280ad114e 0x7840e384310446 0x14f2056c13b00a2)) (q (w 0x2b2063c327093a 0xab401080b718b6 0x2de17a816c815b 0x14f40b580e10341) (w 0x56605b807505ea 0x14f403884871809 0x10fc229844f018e 0x88c05682ad02b2))) (q (q (w 0x2b602881c70042 0x1c5a063c565097d 0x31c2688159855a 0x31e09d843103c2) (w 0xc942d883d915f5 0x4920b6c4550e2e 0xab40b680df0086 0x84056869f018e)) (q (w 0x2b6028801f038e 0xc9c07083e902d5 0xbd429e85390946 0x6fc5eb40c7854a) (w 0x3014159874e82db 0x1a4a0c7c1c710da 0x5a45e5419f98ca 0x7440c7854f0eaa))))) (q (q (q (q (w 0x313429e88df090e 0x5a615281c70122 0x2da0c7c1370019 0x5a4063807508a6) (w 0xa0205bc93b106a 0x22ac05b40c7837a 0x14400f8021015a 0x71c4878222815b)) (q (w 0x26e452140b7803e 0x1efc430882d0bd6 0xb5c09681750b42 0x250439b87010d96) (w 0x45405b80910c4a 0x14b4028801f038e 0x14fc3a840b7815a 0x301c62d874e82d3))) (q (q (w 0x71c3aa86cd05ce 0x15045ec41a1854a 0x71c0d0888d180e 0x2b405b88ab054a) (w 0x159463140ad80a2 0x68632281c6816f 0x15043d68543016d 0x874352821f042a)) (q (w 0x102c4fc81a1038e 0x146028801f015a 0x80a056c2a11231 0xc0a05bc18d0316) (w 0xc6432c41a19502 0x159444341d1862e 0x22dc15d817483cf 0x117402841ef85b2)))) (q (q (q (w 0x7ee15089d080a3 0x124c23f84af11b1 0x1e240cb819b0f0e 0x15dc10a821f04ea) (w 0x169c2cf878d1042 0x159407d87250882 0x88e0e7823d0122 0x92c3c788eb08d5)) (q (w 0xb2c111873514fa 0x4f43bb81c70592 0x1e1c33b88628447 0x17ac3c489490606) (w 0x87c33885c5105a 0x16843df869b042a 0x1c944d588210b3e 0x2442b2873501f6))) (q (q (w 0x29f415088108533 0x20dc29f878b0532 0x1ddc09e822305a2 0x71c0288091055e) (w 0x73c06e8afe8447 0x17040ff8425027e 0x87c62e878885b3 0x240c3c442d985b2)) (q (w 0x218c22087f7047a 0x17140e382d90f1a 0x1c943df85eb0b42 0x2fba16cc0510e6a) (w 0x1e3c29f82e7029e 0x1efc2f582d90f86 0x71c04887350e4a 0x30da0a7c0510daa)))))) (q (q (q (q (q (w 0xa84012c8a1004a 0x218a0a7c021029e 0x17ac3c4830318ba 0x1c9441087bf043e) (w 0xb44048873501f6 0x52e0a589d885b3 0x3460a86651771 0x52c150893b1142)) (q (w 0x88c0a782d105b2 0x1443bb81c70122 0x53e45682748297 0xa62111c56517f9) (w 0x1cd42a1878b0562 0x13344e483ac8533 0x133454941e783ce 0x11542e2856103fe))) (q (q (w 0xb5c0ba86d50b42 0x1e3c16882b50566 0x2082158c0910a82 0x1a6a0f7c1ef01ce) (w 0x87c10e878903ce 0x7ba0f3c565042a 0x1e3c0f380910562 0x79e2a1878b0a82)) (q (w 0x7be2b28467177d 0xdac261850d0875 0x1594140827d1316 0x1d240f382988563) (w 0x1440e387770296 0xb9c53b405188ba 0x79e021811a8297 0x182401c82ad0711)))) (q (q (q (w 0xe9c0a586c7027a 0x52e37e853f0df2 0x52c14ccc5d0ded 0x52e03d86e91582) (w 0x52c16cc5b70ddd 0x11e424383088297 0x170c34586f70ce2 0x8041cd83a9074e)) (q (w 0x1bd40cd832f155e 0x1bbc37386fd0bf2 0x144372814b0aca 0x15942d9414b8042) (w 0x1b1c41d856085b7 0x46a17ac13d084a 0x16c412b80cd01a6 0xbd416482ad0086))) (q (q (w 0x1b943778ac10b6e 0x2bf21c4c0510042 0xab43ec83a70cb6 0x73c37f81ff0dee) (w 0x1bbc2db82f50596 0x1b9437383890dce 0x1440a586e900a2 0x9615280248297)) (q (w 0x16da17ac1050789 0x8402886ef004a 0x1174028814b0dd2 0xcbc51284788043) (w 0x960d786f50336 0x1bdc3778c5d0b6d 0x8402886e5043e 0x52e0cd8b608043))))) (q (q (q (q (w 0x2c7a1c4c5bd14c1 0x2c0c00d84cd06b6 0x8622e80208747 0x1a2c56083a9155d) (w 0xed630e864c875b 0xb4429f86f9004a 0x1b9c37286ef0dfa 0x14437785b700a2)) (q (w 0x1b9410f8298804b 0x1bbc2db802500a2 0x1b7a012c02100a2 0xab457e42998afa) (w 0x102c2f886fb1146 0x1bbc37b83a7060a 0x13fc37743e185a2 0x1441f086ff07c7))) (q (q (w 0xf845a283e287c3 0x9401080510dca 0x301c37b402588ba 0x8401282a505a2) (w 0xb6462e80510dca 0x1be2010c45d00a2 0xfe437c40258a86 0x14420785b70a86)) (q (w 0x8601082af003e 0x14421f0c56516e9 0x8207fc50f01fe 0x31c091402188ba) (w 0x14401086f0818f 0x159456e89488043 0x215441687e30dd6 0x562028c6270c46)))) (q (q (q (w 0x304a1f1c5651246 0x2c642d8864d050a 0x1d941f1846308d2 0x1d7c0cd875b0816) (w 0x1d621f1c72f0dd6 0xf8e1f183ed88ba 0x73c41687e30445 0x66c13a814f0baa)) (q (w 0x185c561422381f6 0x2c6418f864b073a 0x14541e384630c36 0xf04111823d018a) (w 0x2bd41fb8409080a 0x1d6456e805101f6 0x1d9c29f876308ba 0x1d6c3ab875d07c6))) (q (q (w 0x1cbc3af87190dd6 0x1d62028ca2d0042 0x1d9422e82238816 0xe5c194833a863f) (w 0x14418f433b874e 0x2422028c0210eb6 0x24ec450800d03be 0x15942a187430542)) (q (w 0x8402884690ec6 0xf1e4d2800c863f 0x1d0c1f1cba11142 0xa942d887670a82) (w 0x1d6a1fac0510042 0xfd4217c7650816 0x841f68021063e 0xa9408489d0863f))))))) (q (q (q (q (q (q (w 0x11064cf893287eb 0xcfc0d68565083d 0xa94617841d07ea 0x107e2a0874287eb) (w 0x14602883f5063d 0x1d6c02882230ec9 0x150c3a140218042 0x8622e802080a3)) (q (w 0x5d218fcac30de9 0x6e423f43f5825a 0x15941538315038a 0x114e18f86ee889f) (w 0x18bc3f5887d02ea 0x2edc37b44c98c72 0x1fac100817509cb 0x27c45c144f190aa))) (q (q (w 0xd8421d45118212 0x8ee0c0823a8afb 0x1d3a2bfc0910dd1 0x11243ee4585953e) (w 0x4243be87830da6 0x424377859381ce 0x1b540a686f08b4f 0x1124469414d82fa)) (q (w 0x16f641780208b67 0x17063658aaf0db1 0x1b722edca710041 0x17042a1844f08ce) (w 0x85422e8ac1002e 0x6bc012444f862a 0x1b9c0d7c3ad0dea 0x2c245158be6875b)))) (q (q (q (w 0x8041cb83290816 0x17062d085c5105a 0x5c2e083f50759 0x854227845d1582) (w 0x6e40e28945163a 0x170439243ad862a 0x1ba422e8017089f 0x2c7410a83ad0e5a)) (q (w 0xc540dc81c51582 0x840e385bd0bb6 0x2c245588200875b 0x26142d083290b8a) (w 0x20c378812d02ea 0x7140dc89dd0d36 0x1d243c486d514e2 0x8544a283ad0e6a))) (q (q (w 0x840e385bd062a 0x1d0422786fc875b 0x1cb422786e88bb7 0x2c7456085db0a82) (w 0x5c53881c50372 0x840e38315042a 0x2b4422e83ad0b7a 0x141c21d43ad875a)) (q (w 0x78432e84d300d2 0x272425c88590776 0x2f442b280610036 0x8dc030c4cd07c2) (w 0x134e0be82f6889f 0x1b343aa85b30dd1 0x822d9c72d0d26 0x113c269830f046e))))) (q (q (q (q (w 0x134e01083ad0302 0x1b9c37484e5035d 0xf845098468835f 0x2b1a1f0c5b11872) (w 0xcac35287a50442 0x11841b883df0816 0x20b43178395072e 0x5d42d087bf1146)) (q (w 0x71c1f08aab025a 0x161c00a43e1963a 0x1624416801598e2 0x88446985a10812) (w 0x1a4c366874f0e4a 0xf8439687450e96 0x5c0d781c7022a 0x134c0e38ac102fa))) (q (q (w 0x8418783ad0302 0x7142e043e188ba 0x16842e28201032e 0x60458e81c71582) (w 0x2d7c3964587842a 0x6bc2c3872502ea 0x71c0c08ac102fa 0x16f422e80168b7b)) (q (w 0xeb426983e10042 0x102c19584ee87c3 0x111c2d089851146 0x163c469812d0886) (w 0x31943a087a70dc2 0x6bc2d98b1d0a82 0xc3c10a845d002e 0x5f426983e105ee)))) (q (q (q (w 0x840e383ad0302 0x1d242278ace835f 0x2c2424384ea8657 0xca425f8787098a) (w 0xd840e781970336 0x19fc0ff8201130a 0xcac3c487af13ba 0x4b42d088a30b8a)) (q (w 0x1b5434d86f1029a 0x2b040d787350e92 0x15941d6817d0302 0x1eaa0a6c021038e) (w 0x1d520d7c5430a82 0x13ba0b4c1af02d2 0xa9c0a641af8b36 0x604538414d8042))) (q (q (w 0xbac0be83128657 0xeb61538b288627 0x17405f80f70a35 0x5dc1ca81e307c3) (w 0x21f4100820302ea 0x18e431788550fd6 0xea43bf8461112e 0x1c1c3b484490a7e)) (q (w 0x1b4c3c187330d32 0xcac56082af08ba 0x134189830f098e 0x31041d68565062a) (w 0xeb42b28315009a 0x840e38237054e 0x20c34c4313829a 0x110e0e28a2a875b)))))) (q (q (q (q (q (w 0x88451c84871455 0x1b4c3c186990892 0x110c18a804d0efa 0xcac153893d0aca) (w 0x113e224895e8887 0x18bc3be86d30f06 0x6e43e987bf0b82 0xc5410a81c3038a)) (q (w 0x2c7417682a7127a 0xcec3bd44d38656 0x1dfc317848910fa 0x8842308a390677) (w 0x1e0434c84490a7e 0x1343be86d30f06 0x159458e844309a6 0xcac56082a7127a))) (q (q (w 0xe92269c4c705da 0x1a6c3bb85a9036e 0xbb4263845d09a6 0xa9c18981c70aca) (w 0x6de010832b029a 0xcc21d2c45d05b1 0x159439d877d0b0e 0x10c4535855e89a7)) (q (w 0x27dc51782c7084a 0x131456c44258aca 0x134c0ba84ed024e 0x11741888a2b074a) (w 0x196c2e38861163a 0x10940e781ff0fb2 0xc3c10a81c71582 0x28e429f833a874b)))) (q (q (q (w 0x1e0c3c0844908c2 0x134221877d0da6 0x24f42b28b1d074a 0x117410a83111582) (w 0xcac0db830f038a 0x71c0a68313054e 0x29342d043138042 0x1ddc0268331084a)) (q (w 0x117418987350de2 0x6dc188830f042a 0x534153832b1582 0x5360108565038e) (w 0x884349812d0d11 0x19543a341b7959a 0x4940ad82b08627 0x7fc23081cf087e))) (q (q (w 0x16843df85c50c5e 0x2b4458e888b02ee 0xa0413e8b4d01ce 0x85411b81c30372) (w 0xa740be82f1062a 0xac61958ac11276 0x1554268894b0a25 0x159426184bf08d2)) (q (w 0x185c0bb84528663 0x73c10185c710c2 0xd0c1af8b410662 0x4640cb81bf035a) (w 0x9fc13e80e70202 0x1e4a198c45d1276 0x18342fd846f1266 0x7441ca837106ca))))) (q (q (q (q (w 0x2c7456081b70677 0x13bc566833a874b 0x18bc23083df074a 0x16843df88a3105a) (w 0x262c02582d902ee 0x73424384a5068a 0x39c08c81ef0ce6 0x2b0449d8281169a)) (q (w 0x20c418f4119963a 0x2b0427286ef0402 0x183423685fa863f 0xdc41a38365074a) (w 0x2b040e88395072e 0x11841ef81b7163a 0x1714101839500ba 0x13242d086190cc6))) (q (q (w 0x2b040db817509e2 0x227a0e8cb1d063e 0x185c0ba83131586 0x74410085c710c2) (w 0x4640cb81ad063e 0x11745608b1d0662 0x1e2a08cc3bd05ee 0xcbc3c3854303de)) (q (w 0x1b544ee812d130a 0x1bc43c4869b0eee 0xc5403081190e92 0x1174195893b053a) (w 0x5340e382b105ee 0x27343cd40618042 0x131427686a10efa 0x20b40ff81cf097e)))) (q (q (q (w 0x5dc2d088a30b8a 0x2b042b28b1d05b2 0x27740968a3a8233 0x1a6c3bb86d50f0e) (w 0x4643a486f10f12 0x7bc5eb8b410233 0xa045a680e70202 0x85411b81c50372)) (q (w 0x117415882f700c2 0x71c195893b053a 0x462030c021029a 0x4040f78b411456) (w 0xa045a680e70212 0x85411b81c50372 0x71c030891f061e 0x534195893b053a))) (q (q (w 0xc8c28840618042 0x2b6c26184fb150a 0x11a4594830f057e 0x9340dc81bf037a) (w 0x4245c1828103f6 0xa7449e832b0aca 0x50449a8c4a8233 0xc540268783001a)) (q (w 0x228449d8565046e 0x1361768119053a 0x77c60f8c0900dd 0xbb4026800d0282) (w 0x24ec14e88a11682 0x26403088a1186e 0x53414e893b0656 0x44c09040218042)))))))) (q (q (q (q (q (w 0xc4411a8182809b 0x8459f4061942a 0x1e8a0a6c1f70233 0x1e6a0d6c74f0a86) (w 0xbb433941d1865e 0x840a68061029a 0x18622e829b03ee 0x1bea0a6c0250dd1)) (q (w 0x7ee35581ef8836 0x802158c41b0ea5 0xc7e42a87eb0762 0x14f42b08a830f95) (w 0x71458e8461087e 0xc7c31c8663046e 0xc3c0bf82151582 0x7dc010829b0622))) (q (q (w 0x7ba18fc06105e2 0x8435581c50a7a 0x18414d82f1061e 0xfb2030c31f03ee) (w 0x8403086b5081a 0xca4584406183ee 0x1b1420d87ac863f 0xac615886b28663)) (q (w 0x1e0a19dc45d167d 0x1bba1a3c45d10ca 0x150c36043a588ba 0xcea212c6b30763) (w 0x7140fb80210c6e 0x1e0a221c29b061e 0x1afa229c6c5081a 0x257a227c6a9089e)))) (q (q (q (w 0x113c206877d068e 0x5fc587434788a6 0x27cc21d444f846a 0xe92252cb1d105a) (w 0x16840bb86ab081a 0x5540738b33094a 0x2c3c140827d02c2 0x18dc0e281bf093e)) (q (w 0xa6c0fb80211332 0x113c560844305d6 0x12962a08752874b 0x7dc01083a50675) (w 0x134e0e28636874b 0xd1c04885a50501 0x11745ac81bf093e 0x131c14d81f70042))) (q (q (w 0xcec22183a505ee 0x1f2a19dc1f70042 0x20ba1a3c461074e 0x103435e43a58536) (w 0x13962a087668887 0xcec275c40d0d69 0xfb40fb802100c2 0x24c2030c0610676)) (q (w 0x12d4489433b85e2 0xfb630280d1141a 0x2e842b3827f0222 0x1844b544f1849a) (w 0x13345ba451b85f6 0x197c234858789ae 0xbec03089428b1f 0xb244d08a3e8b4b))))) (q (q (q (w 0x16a609e84551676 0x10fc0b987db068d 0xd1e21e8435024e 0x49c21f84c908c1) (w 0x1f22d9c43d086a 0xd0441f407d881a 0x42c5a0834716ae 0x25ac1ff80e7021a)) (q (w 0x170614d85bd87a2 0xbec030894300fa 0x1704278407d822a 0x1f42e0c29b1286) (w 0x1f608a82fb00c2 0x1eb22edc3a90d45 0x1e8a2efc7530a82 0x2a722f0c7a70a7e))) (q (q (w 0x135c27d45e78c0a 0x17fe03e81688bf3 0x180631783a91601 0x10da304c8f50661) (w 0x302c55382c107ce 0x14e4433830f0a52 0xa6c17d806109a6 0x1f42ff841b0c12)) (w 0x7d822a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(9,145138152308745),(10,3724594691987141617006326133454074184877613070),(11,117660227911766),(13,139104395854000),(15,117660630597718),(16,14966702233),(18,16240828446),(38,529893954117149005545785589894),(40,105565599457344),(42,963870386016665623),(43,1504383700329660486),(48,1004403328727646255),(54,133605092581515),(56,138554572750960),(62,76169447903146151170531353),(76,11678122127),(77,139103389196475),(80,1292559484488859662),(86,824246703007907985),(87,66498631687124958158471313),(91,166029410197518),(97,163425616491775641710397349894),(99,828762947488784534),(100,8154330176473512747144),(110,1139547611231649980),(119,819738700904062999),(127,1099011914909302966),(140,136354408874158),(151,132505379938449),(152,8928926761944420720733),(153,163425615864559321056148537350),(156,1292624905967648790),(165,13208337187767973240879),(166,16241868830),(167,16624574905800796888285198),(168,138554707198038),(171,3210026235790281293849),(172,139104932692121),(174,14832328853),(178,121508719665298),(180,16913416378),(182,1139547611231355047),(184,8781690611767021273263),(199,86322065784966),(201,139104395665584),(202,1819509228529090594),(207,138550948528144),(208,8194885791725961331992154069131298),(209,1089973376754573487),(214,133057014612080),(215,1292595222442278960),(219,594267439663627308493114171419),(227,1425454),(232,1080990361923018823),(233,131406001733718),(234,3579082725447916797969),(235,1342104577746755594),(243,6789122479188201341073),(246,136904701452472),(247,136345951649817),(250,1139547611231355057),(252,130845172359183),(253,136349643186206),(273,963875881494519872),(285,1085473625417654417),(287,139104395665583),(292,11289920815357093109778),(295,1094475876802961555),(298,1896143544348737592),(304,3166841946425881866471200815241582892791603226),(306,76473745654671269252628625),(307,71939314343690258917744806),(332,9150404801458388541468),(344,1116994972370608186),(350,792372905794208187097280798734),(364,136353803935774),(365,8523413698179507732623),(366,7084252354570109820987),(372,307039355139028688265558638620),(378,100615582834826),(383,9335151500566752788566),(388,1085498367650955409),(393,7896044218846057586715),(397,188022327369750),(399,127558852329543),(405,12953264273),(408,1135043455740772449),(409,1071957328373358734),(410,12027736550504451858438),(411,9298253519815964197066),(413,1139516820946133137),(419,5030631860027602778604441228795926),(424,193528878473313),(428,139104597115068),(430,133056746307754),(434,181424519471114),(442,183624683593798),(444,26296165934664916056399886),(448,1612380482799722566),(449,97025631923314147166126128),(452,107295856132375647535620130),(454,8154384215269987958920),(464,1121528814340014225),(465,139104395690160),(466,132504104657056),(470,963849490866233359),(471,954873082702602381),(472,133051107991576),(474,197366699753520),(478,16107839632),(479,117112015749264),(481,16242204894),(482,824242854582894726),(483,1094477526070345862),(485,71937949248593409650835594),(490,16912957470),(496,12462851243135096229352136712359469079),(497,1094477526137757849),(498,1089992620221554834),(502,8966194082950402990227),(506,1288061931101593614),(508,16980582643),(515,1044936275129983006),(519,16911917086),(526,1121523314298642585),(527,105565599539264),(528,100059182391311),(530,133053390454808),(535,136352327458880),(544,111229957072649543863828577),(545,1035911484024823895),(549,307039356319737415769300418588),(551,136902150955153),(553,1135024764043100257),(555,139103053611165),(556,235852828254300),(562,23757471843),(565,139104865443997),(568,9298023807094151676058),(581,12617998475),(582,1621357445551800392),(583,297137347494842340577020051490),(584,117570471175457090184601610),(586,5132066197919072488653884682371286),(594,136351925117048),(611,106115557187614),(612,13024437261606351749134),(613,1139543761531543739),(615,132507124736170),(617,136902151168177),(626,138551350526011),(627,1292568831210217497),(629,864774697849118784),(632,73450434859830586348331160),(639,16643711006),(648,64987585052536518210691208),(653,1040437629076381743),(654,1441218405574606903),(661,138550747488352),(663,1089999215412052151),(674,224308694499386),(692,14351864145614343323654),(693,1135028616293875868),(694,1747451634491162658),(695,282280554242613596177798807570),(696,14942159955973048975366),(697,15089733908562725388294),(698,1842027226665943074),(699,3449143),(700,4169432579004432842800),(701,1292559484488826894),(702,120960373178443),(703,102258474082319),(705,891425040207164606059832467494),(706,8855274904080005603375),(707,1139543212044009646),(708,3481873),(709,3514641),(710,3547409),(711,9335142504912907616430),(712,9298262516566905512115),(713,41875550098662934528169604320973938719),(714,2398328957552807895062),(715,3416349),(716,846779544820138118),(717,3023135),(721,14315123807345938333762),(722,1085473625350086703),(723,5111761486653190250020703652462639),(724,76473487314673748361568413),(725,14499591248083033849922),(726,217711624732730),(727,307043587818360484003345612858),(728,139104933011640),(729,569519521350415868899413852174),(730,11806461178466844139537),(731,136345952116766),(732,3186987),(733,16912375838),(734,4929219812009528812877694896971807),(735,828762948495417479),(736,601705961596968911717891055647),(738,3481903),(740,34155991687194967395319822),(741,3186995),(743,3383607),(744,5276061572045281157142),(745,10552501480547879870495),(748,3547447),(749,1089950282312065105),(750,1360181098864492558),(751,138555109621880),(752,138554707411056),(753,11843201539279130247199),(754,13208332681418425950255),(755,1089987120784138390),(756,1441187618846343197),(758,176473696845838),(762,3547457),(763,3187015),(764,132506722107568),(765,14647165200672710262850),(766,3285347),(768,1589823999741927438),(769,15052993570294320398402),(770,14161469587),(773,3187019),(776,3023183),(778,360328654200455182),(779,3514703),(783,842273746773524627),(784,3449175),(789,134704336044232),(790,1445717610041311280),(794,4169450602750603173935),(795,136904768495799),(797,4169450593402942357552),(798,16913416222),(801,2941281),(802,292766414593712159),(803,2941263),(804,31435871654542306642878486),(811,1094496770007195795),(812,333304857412976654),(814,139104597450972),(815,16175128798),(819,8929066404873044705419),(820,1292558934397468686),(821,15089999657227778498594),(823,3449209),(824,3449191),(825,1139547607406149815),(828,1292595222710714416),(829,12987624852548561412188),(830,238046347968526),(831,508947441903681553),(832,3416445),(833,8539496118570289373311757392994342),(834,16644243543),(839,16712007863),(855,16711999671),(868,4464634540573453680696),(895,16980582641),(907,139104932692152),(912,1139547610761756872),(913,123616834470152191827386402),(914,1288077325875011598),(917,139104396050513),(983,783705507583754289),(984,8781492448984833335435),(985,864786795631353905),(986,1504264404458881094),(987,9150233644884560453681),(988,11142049619144025038865),(989,3383655),(990,1445712111812001830),(991,3383583),(992,2629919),(994,1117019159009239136),(995,1445681871819456550),(996,1080947481573720161),(997,136355549216880),(998,1616858794464968760),(999,2941215),(1000,157784281120816),(1002,4464634540573453647920),(1003,133606233923782),(1004,3383599),(1006,4169401060402902851606),(1007,36574286156372784414244886),(1008,869297544366366874),(1009,3481959),(1010,100617260687510),(1011,12282380438),(1012,1071959527463968910),(1013,3547423),(1014,102816082608270),(1015,37480722248663320767070242),(1016,11142297321521979711530),(1017,864753254150823951),(1018,9335147008512400974026),(1019,1441214007528063023),(1021,8855139778499468304443),(1022,1116992773347090489),(1023,999917328065044615),(1024,15200662114419358572592),(1025,1094477525801844870),(1026,11437526296992653131814),(1027,999917328803635350),(1028,3023207),(1029,1734183115005848895502),(1030,166578092195854),(1031,6308998163283954548750),(1033,1288059732078305294),(1034,725165861937872960),(1035,139104396050640),(1038,1139543212849643722),(1039,2398346976348290072590),(1040,2398346971950243561486),(1041,851266649557827642),(1042,6752228991040782237832),(1043,3514721),(1044,4169401060404111015983),(1045,176478126571600),(1046,3481935),(1049,157786428899408),(1050,10537361542),(1052,29319845686888028321480733),(1054,8781690611216795689130),(1055,16309215430),(1056,1445681871819423758),(1057,163425616196627736531044548614),(1058,2398324453952576495638),(1059,138555110080632),(1060,1292563332980850710),(1061,1292563883072208918),(1062,2810143),(1063,3209985700644520189978),(1064,18438295717155610424459286),(1066,3547439),(1067,9150548936445525671993),(1068,16980353224),(1069,1116992769656283190),(1070,1117010367546662966),(1071,136353804632118),(1072,3514655),(1073,1116998272918749241),(1075,16711614631),(1076,1139516821147631770),(1077,16712106041),(1079,1589797059895279630),(1080,122060220317843),(1081,1071959527463968934),(1082,129755929600175),(1084,133606502359210),(1085,2398346971951317434382),(1086,3383631),(1087,2892111),(1088,9298280537558256320614),(1089,139104933011688),(1090,2744607),(1092,1040432130981970062),(1093,138550747488286),(1094,1134992872366907451),(1095,8929061886975671803965),(1096,13208413754460270542886),(1097,2398328957551734079502),(1100,1771099121151404851214),(1102,1116998270905163831),(1104,842274297670213779),(1105,3481969),(1106,8929224051753341321418),(1112,247607957051759257103510880262),(1114,226503757889584),(1115,2398346971951317467150),(1116,133051108532248),(1117,9335169527061367455956),(1118,130857051578507),(1119,130857051480203),(1122,864757652734271518),(1123,1139532765609935048),(1124,999917328333758611),(1125,2398346976349900914710),(1126,122060555894859),(1127,1139547611231699126),(1128,999920077649698963),(1130,1103514963975757970),(1131,7674633744322086928520),(1132,1121528814205984944),(1133,1139544860908855483),(1135,8855301942176215605295),(1136,1288077325338140697),(1137,133605092835482),(1138,132507124990160),(1139,9298280542513911357661),(1142,16711614569),(1143,2040052),(1144,122059885076619),(1145,824242854582960266),(1147,136355885326525),(1148,12953551008),(1149,128107333427404),(1150,1139540462862344379),(1151,1094477526070509718),(1152,1094477526070542490),(1154,16712106185),(1155,116561923940489),(1156,130857051701387),(1157,133605562704022),(1158,139103120760986),(1160,851278746333962378),(1161,1094498968359362743),(1162,2066283061724846407694),(1163,1441220604597829661),(1165,132506990731457),(1167,869298094524833945),(1168,1288061931101593622),(1169,139104194674893),(1170,6604186610205802545166),(1171,102815746965565),(1172,2066283061724846440470),(1173,11437373169657520209951),(1174,11289970354952994185234),(1175,102814740201606),(1177,1657386792527921249),(1178,1094477526070411403),(1179,8965959894120512241802),(1180,106115221422225),(1181,12282175623),(1182,869297544769020057),(1183,1139516821147484313),(1185,1974494),(1187,136353804386390),(1190,1288077325875011610),(1191,13208413754460270772294),(1192,100617193570454),(1193,1035949974516023496),(1194,122060220809351),(1195,136905573720217),(1196,72544035642981357741228062),(1197,109413756493959),(1198,13577312604388260847663),(1199,193521630584924),(1200,138554706690072),(1201,1949911),(1202,106115154460838),(1203,136905507061991),(1204,14647165207820274073666),(1205,1892574),(1206,1139547611231781084),(1207,16712098023),(1208,1094477526137757862),(1209,8966189604093008986312),(1210,8781695141208057888968),(1211,83571004678174),(1212,8781474434035964100750),(1214,436899746759131150),(1215,436899746356125713),(1216,914284056844427281),(1217,599230082293228958457462407307),(1218,360326455177199633),(1219,12322934004627232448586),(1220,139104530301141),(1221,98416425255046),(1222,1071957328373399694),(1224,157232243359761),(1225,183631797157902),(1226,11806425149669825175577),(1227,101167352135815),(1229,116560246309013),(1230,1094477526070608022),(1232,1139532765811146906),(1233,122060220710935),(1234,133603213631627),(1235,8781442908838840983698),(1236,297139463225707137219013705794),(1238,85222285721734),(1239,1094496769671618707),(1240,16309256407),(1241,2398346975798534291481),(1242,968358042658816138),(1243,16980582613),(1245,1121529913046376658),(1246,122060555313227),(1247,1040453574142902407),(1248,999917328870269063),(1249,100957333674372041076719688),(1251,9335137990867450216649),(1252,1085498367919333552),(1255,100615582793866),(1257,1094478076094898330),(1258,16175087821),(1259,8929066404872709161106),(1261,500916249596007452038377671161135122415682),(1262,79172421288017),(1263,139104395952245),(1264,2028404384168270133653786572439558),(1265,1974487),(1266,133605092442251),(1268,1094496769671618713),(1269,1585335794821365789),(1270,122060556165259),(1271,120960373448843),(1274,1121480429922320520),(1275,1139516821147566234),(1277,1139543211641413819),(1278,999917328266346631),(1279,175934276116540),(1280,3579082725447916797974),(1281,14832697501),(1282,138554573168861),(1283,9298240007917235052746),(1284,12212194982943049449538),(1285,826974172487537723501651214402),(1286,1094477525197996179),(1287,1094496770006950035),(1288,1121502422637977753),(1289,16711999681),(1290,1121502422705299632),(1291,8929061901822569136274),(1292,9335119975917305544858),(1293,8781668103664690380955),(1294,1040453574143172743),(1295,1121502421899804825),(1296,224305472954378),(1297,16712007833),(1299,106115154444448),(1300,1139531666232508604),(1302,16711999641),(1303,1089974476467519658),(1304,1892567),(1305,76473598085222827482857642),(1306,76473598085223930349969590),(1308,508963939007823920),(1310,2066283061724846432270),(1312,16712007873),(1313,8681168446197887243031481388605464),(1314,931005870027791519697861410912),(1315,116009685147786),(1316,30225285546889652440678410),(1317,103366643630219),(1319,1121480429922320529),(1321,102816284008602),(1322,94018647244934),(1323,1589827849979445286),(1324,102266796220470),(1325,1071953480082661515),(1326,1445681871819456526),(1330,139100771664029),(1331,1071953480082661511),(1332,103366643802266),(1334,122060556288147),(1335,106114684551321),(1338,127005405601962),(1340,544755278406032920444406988938),(1341,1616854395612930118),(1342,100617327452256),(1343,1139532765609918618),(1346,114912589840528),(1347,1139547061072363632),(1348,6899906535768877908119),(1349,8966135548799832473746),(1350,133605831139506),(1351,2028404386888390116771249403281414),(1352,8966135551548611543186),(1354,1040432681274695830),(1355,11142297321521979711502),(1356,8781668103664690380938),(1358,1089973376687194258),(1360,1346631267655188514),(1361,1445686270402904102),(1362,14430126230),(1363,134706416558269),(1364,1017935575335125146),(1366,4169256927622641041422),(1367,31133049948863736691679246),(1369,9335146998065966678170),(1370,9187564047074940698790),(1371,1360178899908419626),(1373,9187564047075276095689),(1374,508945242880426001),(1375,6862837375893399617562),(1376,9664061455),(1377,1504258906229702670),(1379,1657386792259026961),(1380,1035927976296177703),(1381,117653515919375),(1382,1080966175620202523),(1384,16912957536),(1385,3209985700644520189966),(1386,127006546550959),(1387,1504264404458881038),(1389,1135039063466459306),(1390,105557411618831),(1392,1139516821147066461),(1393,8781496958631842013354),(1394,1139547061408858300),(1395,96768768688294),(1396,824256600088977543),(1397,1085464278964977830),(1398,106394770402078996147478615),(1399,999910180568653971),(1400,8781690634858845749382),(1401,1094505566838505638),(1402,1035945574924869696),(1403,1094505566905884838),(1404,130854300278954),(1409,139104396050608),(1410,1094496769671348371),(1411,968374537145409671),(1412,127558852591782),(1413,1139547611231781052),(1414,1071980969685639343),(1417,8191322758107861549202),(1418,4169450602748791193647),(1419,96218677125255),(1420,13208332681419566800943),(1421,828746454143238289),(1422,131951059804241),(1424,136905573728423),(1425,122060555919499),(1426,13577348635934797389872),(1427,292766964282376209),(1428,1139516821147680944),(1429,9335115473417257050290),(1430,132506990485680),(1431,914332989407846546),(1432,1139547607875936432),(1433,134704335896755),(1434,1139543209829425336),(1435,139104597450940),(1437,999920077649698973),(1439,16644751512),(1440,13624295558),(1441,1049465171914449106),(1443,1818799),(1444,133051108442199),(1445,163425615864572832405390508047),(1446,1089973376754573478),(1447,1116998267214422080),(1449,15503081502),(1450,130857521504398),(1452,127557711626392),(1453,6936818041062713122950),(1454,1080963972637270070),(1457,8781492448434473541767),(1458,27381350499),(1459,1135033558256771143),(1460,101167351849095),(1462,8781442908837834277003),(1463,9298276032309361516649),(1464,9150675058121249792105),(1465,16711753912),(1466,1071986468854382766),(1467,1071960077957988527),(1468,1103503968926605462),(1469,819740354534367366),(1470,130302598029450),(1471,846779546229465235),(1472,842261651407437968),(1473,968375087236792473),(1474,8892402627797902033067),(1475,138554908754131),(1476,1089950282312196177),(1477,106115490054319),(1478,111063225196653),(1479,103366643810479),(1480,133605562704007),(1481,123615100178952994481725446),(1482,999920077112828061),(1483,1085463728873414798),(1484,136903426408632),(1485,1094478076094898346),(1486,842270998262898835),(1487,842274297670353043),(1488,1094477526137757831),(1489,9335169510015715664027),(1490,76471494575357098660921391),(1492,139104932765880),(1493,1090000867028189339),(1496,8781474434036232470663),(1497,124258371362986),(1498,1017916331868340363),(1501,968375087236792467),(1502,1040432681274720431),(1504,136902151168167),(1505,16241369118),(1507,968375087236694151),(1510,8781492448984833540251),(1511,100617059246230),(1512,139104932995265),(1514,139104396001450),(1515,1139547611231748280),(1517,130857722790027),(1518,1139516821147631786),(1519,963870386016215063),(1520,69518842685763405895426071),(1521,31131869213123432016953358),(1523,9150620988537844391975),(1524,1085495069049110694),(1525,16309215382),(1526,133605092892873),(1528,1504242962169978911),(1529,12322888959833321889823),(1530,11437373169657520111647),(1531,411077715929231053555777641851216659103750),(1532,931039112868091513011654033446),(1533,6442835983),(1535,1441214007528095791),(1536,1657386792259166225),(1537,1441187618913443865),(1541,1121502422369714342),(1542,216198623187427350),(1543,157233317142550),(1544,16241131579),(1547,16913416288),(1548,2398328957001978265617),(1549,122601989398551),(1550,139104597016733),(1552,963817602411536399),(1553,309521584144439989845096759330),(1554,122408351372412926619615298),(1555,139100771704989),(1556,91284893901607603404111910),(1557,102816284008475),(1559,1040432681274515591),(1560,837770698042949747),(1562,8781690634856228503694),(1566,11843372707403870634032),(1567,1121527164602957999),(1569,193528878342224),(1570,16175055023),(1571,106114684526745),(1572,106114617417881),(1573,133055269281878),(1575,139104396042416),(1576,133055268962363),(1578,1139547611097522352),(1579,307039355139028691014270599196),(1580,133055269781590),(1582,16712081561),(1583,963832448436281361),(1584,1504317181419773966),(1591,61151628041330302333717630304372506634),(1592,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c42dec5bd167d 0x45414d82fb00c2 0x18da2ffc5a500fa 0x150c3d4452f8a5e) (w 0xa7c29746098562 0x17fc08a841b0c12 0x17fe5bc85268a5f 0x244c302829b126d)) (q (w 0x9341648069096a 0xa0225ac2ed1736 0x134c50a46098372 0x10fc4f6461b85da) (w 0x43408587dd001a 0x2ca230ecb3f01ce 0x187414d86098c12 0xbec030861b0f96))) (q (q (w 0x1f429785a5022a 0x16c208ac3d500fb 0x1f43748025053e 0x9603e81ef022a) (w 0xb1c13f80d114a9 0x2e8426381158592 0x945e181ef849a 0x14be14d807d0dfa)) (q (w 0x1f420d861b0df5 0x1b12012c52f004a 0x9403ec6b30a82 0x5f40e28a1e8a5f) (w 0x71417b8a148c37 0x186e29786370c36 0x12241d9822109dd 0xffc06d8a9c8c3b)))) (q (q (q (w 0x1ba312c1091706 0xc9c1b483910956 0x58c0ad834306be 0x494084898b01c2) (w 0x70c140827d0192 0x26449d81c50372 0x159c48f8315077a 0x14bc17d806102fa)) (q (w 0x1be0fb851b0b4a 0xa042c9840b0bbd 0x14bc17b830f0372 0x1be03785a50c36) (w 0x24e204ccac103fd 0xf54037852f0302 0x1bc14e807c80df 0x1ee4343406f804a))) (q (q (w 0xbc4187833b042a 0x12a459984348193 0x157c2b081b912ca 0xbec030856708aa) (w 0xa6c03782f1061e 0xbde2d8806e82c7 0x1aac17d80610b79 0xec417b80250b4a)) (q (w 0xbde14d80250d66 0x1e0219dc29d0b61 0xe5c5618329107e 0xe9c0ba85a1105a) (w 0x1e944b5879f0122 0xcec3a986df025a 0x18417b81631286 0x276a1b4c06f05f6))))) (q (q (q (q (w 0x5d44af85a11146 0x1dec1d380910992 0xc4c3be87690ef2 0x151c20984170816) (w 0x146c2d2836902c6 0xbec03089e900de 0x7dc2c7431385ee 0xc521b4c2fb00c2)) (q (w 0xe9c56143918372 0x1e8c3ce80910763 0x1d342bf83b08993 0x132626485430e9e) (w 0x2b040ba81b70401 0xa040cb83910302 0x21543f58c0f01ce 0x132462c41b7853a))) (q (q (w 0xda428d81b70c32 0x1bc0b182f70626 0xa7417d80610c4a 0x1bba0b1c2f70626) (w 0xcec37d840b13d2 0xbdc03782fb00c2 0x1be0b1814d02c6 0x18436285c11171)) (q (w 0x58e037802505f6 0x1bc0b1829d07c5 0x23542c88436836f 0xa0416081090a72) (w 0x134c433830f1816 0xa7417d80611142 0x58c0db884700de 0xc4e0e2847e85ef)))) (q (q (q (w 0x130419dcaa909a9 0xc3c15f82c106d3 0xe4613f82810372 0x2d041c8840b0b4d) (w 0x24f417b82fb00c2 0x228428d81b708d2 0x58c49d806f053a 0x20340ff41638b4a)) (q (w 0xbde29f8782836f 0x67402c80bf0265 0x804064817502ee 0x187433188550fd6) (w 0x146c35e86370d86 0x1fc0e282370d7e 0x1adc0c18687028a 0x85415780250d5a))) (q (q (w 0x58c17683111652 0x2e8c2d940c980de 0x12a44fb8b1d1582 0x42431b8ae50956) (w 0xbb42b3860904fa 0x25ac0dc8971038a 0x8dc17d80610192 0x8d40b1806f1652)) (q (w 0xa6c0b1806f1652 0xa740f7863c8193 0x32403780250d56 0xb64084860882c7) (w 0x58c59481c50c6e 0x1bc06486ab053a 0x10343be4025804a 0x10343a3406f8d7e)))))) (q (q (q (q (q (w 0x103436940c98d66 0x11745c841638d52 0xb660fb88de83df 0x2632077c26901dd) (w 0x13744b943918aca 0x11fe0698b7e87c7 0x5c2264c4df15f1 0x1594133417189c2)) (q (w 0x123e236848e84cf 0x16a2269c2a30ce5 0x10ac165451b85de 0x163e26f8b628a5f) (w 0x2b0a2c9c3a90729 0xc8c1df45a58752 0x169e11a8a26877f 0x16a627786111585))) (q (q (w 0x9460b45b38106 0x1d2414d84f08b7b 0x942de878f0a82 0x1e243d7889889e3) (w 0x9f44a180e7032e 0x1a6c03f8a7d04fe 0x1e3c278829d0302 0x13c601281f70de2)) (q (w 0x1d322e0c32f0de9 0x9437845df865e 0x146e28d81828c37 0x5d40e7812713ed) (w 0x198c42a87eb03fe 0x2b943e284c509d2 0x2ca459a82150f12 0x1a6c03f851b053a)))) (q (q (q (w 0xa7627882ed004a 0xa7428dc181167d 0x1d2214ec61b12d6 0x1e2c14e86258a86) (w 0x150c349429d804a 0x1aca314c6a30c4f 0x25ac3c346378a86 0x1b5409689848c7b)) (q (w 0x60440a869b13ba 0x12d41978749167e 0x1ddc4a1863d0f12 0x159c30d802505f6) (w 0x2b1a14ec4f1053a 0x2b0c43e865b11da 0x1ebc31e89dd0106 0x1ddc14f81f70d36))) (q (q (w 0xa742de8bd10f12 0x8d459442fb804a 0xbec2a18749096b 0xa7414f878b0b7a) (w 0x16c427842fb804a 0xa7614e829f05f6 0x2b0a17dc82d1585 0x9456844f18756)) (q (w 0xc6e18d87688c37 0x1f144ee85b30d35 0x8543bb87890c7a 0x9414d85a7062a) (w 0xa741d2896b053a 0x69426f8872853b 0x169e125800c874b 0x16ce3a3840b0e91))))) (q (q (q (q (w 0xa7431ecb47038d 0x195626f84bc8ca3 0x19963c7840b0f05 0x1eb2339c53f0f4d) (w 0x16f40e346778a7e 0x2e845dd83c68b7b 0x19442de824d0536 0x194619489a28b7b)) (q (w 0x1d222decb470b79 0x2d1c2a081c7004a 0x943c745bd8b7a 0x16f62de8b47038e) (w 0x2772198c3310f1d 0x228c277868d846a 0x1a7e14e81c68d3b 0x42c11a85990305))) (q (q (w 0xc343048109021a 0xc362de869f05da 0x16f4186829b1651 0xc3414d8310861b) (w 0xc365a385bd05da 0x942cccc110e91 0x168234fc30d038e 0xffc07381770d3a)) (q (w 0x1bc43e2809107a2 0x85414e80250f12 0xa6c34f81c7061e 0x2fb402380b48d3b) (w 0x238c463806300be 0x42c0c1800d1682 0xf441ff8109021a 0xa7434e82f10616)))) (q (q (q (w 0x11e2de869f038e 0x13bc34d859b1321 0x1a343e28235025a 0x1d243c486f10daa) (w 0xc4418a82f1042a 0x71c2de8047004a 0x1d32023c29b061a 0x150c3a7405f8a86)) (q (w 0xc2e2058788853b 0x1d4a186c7a50efa 0x16f63d4859b8a86 0x16f42058c510b65) (w 0x16cc3a9468d8b32 0x250c5a380468b67 0xdac1a3404792d6 0x4ec4f2469d87a2))) (q (q (w 0x1ab608588708d3f 0x1b0e0fe87f30405 0x294a362c36b1305 0x2672372c24b027e) (w 0xcec1ae4747849a 0x11a40a0836b03be 0x92c08587e68677 0xcee19d800c8f5f)) (q (w 0xf1a3e1cb3f0f5e 0x1f0e59f87c3135e 0xdac073834712ed 0xf444d7800d1216) (w 0xd1e3e18b3f02d2 0x40445081bb0c3d 0xcee1a3833b0f87 0xd1c19d87c3078d))))))) (q (q (q (q (q (q (w 0x7a1e3c1690677 0xcec1e3840b13d2 0x187a19dc047068e 0x106c35a43478fca) (w 0xdf40a3844a878f 0x209c0ba80a308c2 0x198c33087eb0b1a 0x1a5403f83b30c3a)) (q (w 0x1d743ab81c70f66 0x18761508b1a8b1b 0x10c056817b0a21 0xffc2c683c90542) (w 0x104c20b87590212 0x1d7c2a386eb0816 0x2b619d8047078e 0x24440087bf02ed))) (q (q (w 0x1aac2c6c21f074e 0x19860a0892e8c3f 0x187e073841b0c3d 0x20023d9c2d11169) (w 0xe9c048839710fa 0xca420d821f0d56 0x71c30f8b3f0802 0xb4445b47d3815a)) (q (w 0x1f6e16782c9039e 0x24d4362c00b0d89 0xb223f9c1090fcb 0x163437747f98b4e) (w 0x61a2c6c0e70212 0x266c15080c70c3a 0x299436283ff0792 0x16343a381df059e)))) (q (q (q (w 0x2b419d81c7008e 0x2ada063c40b0fa6 0xa842f5827b0fb2 0xb3c16881cf060a) (w 0xf14006824b0ff2 0x71c056821f018e 0x1f24056c6610fa6 0xffc1e48510818f)) (q (w 0xa040de81df14ca 0x1fcc15087470d8a 0xc12063c33b018e 0x1f0c35f41878f8e) (w 0x2b4063800d0836 0x187c1e340ad8cc2 0x7a063c1c7008e 0x11c06381090816))) (q (q (w 0x150c3b140c7815a 0x102c00f8beb04f7 0x10fc51c43c58e86 0x87c244836b0872) (w 0x150c3ce4511838e 0x102c00f83ff07a2 0x31c1e285110e9a 0x46a063c0ad008e)) (q (w 0x321e2c0df02f6 0x102c00f85118d5a 0x31e06380ad008e 0x163620583ff003d) (w 0x424355869d0849 0xf442f3461d81ce 0x106c00f861d07fe 0x179e02380ad0816))))) (q (q (q (q (w 0x26b42c680d90019 0x11c05680c70bce 0xcbc5f5801e818f 0x24435f86590202) (w 0x115437b8acd0836 0xf5c21e843706c2 0x1d3c02385430f46 0x3642c6461d801a)) (q (w 0x179c006861d01a2 0x2b402381c70676 0x2422056c0c70f36 0xcee26f80c783ba) (w 0xb3a056cb470159 0x10da2c6c1db0496 0x10c1e245e788aa 0x187619787bc878b))) (q (q (w 0x296a30fc4550dbd 0x1a9439486c589be 0x20e410a8227043e 0x10fc22a86df074e) (w 0x15041b587ad0872 0x1ef63b287e50ea6 0x261c2b983751441 0x209c044832f12be)) (q (w 0x6742f585f310fa 0x87c3ed8187060a 0x1e7c3b987110e52 0x73c00680bd0f02) (w 0x92c168858d059e 0x1d943de800d0ff2 0x67605687a5008e 0xd844af887f130d)))) (q (q (q (w 0xf5c21b843d087e 0x1ef4006819d0b7a 0x2b43cf87a50f02 0x2d1c394419d808e) (w 0x18e42fa8305043e 0xb444f6843f12be 0x27942de43759496 0x2fac2de437586ea)) (q (w 0xdd4006810b0f5e 0x2b43b287a5033a 0xdd6330819d808e 0x24456186171485) (w 0xed423d4661843e 0x83c2318197042a 0x1ca426f8bb30426 0xe9c197840d0cc2))) (q (q (w 0x1e5c38882690f02 0x42434e43b58f3e 0xed41e883ff01ce 0x4ec37d86df05ae) (w 0x1e94035806300d2 0xc0a035c0470eca 0xa0c14281970c3a 0x11c3b2878104fe)) (q (w 0x118c16b83ff0f3e 0x36409b85150dbe 0x1ac00680d701a2 0x6741ba87530b7a) (w 0x1ae02380ad0eca 0x92c1a340ad9286 0x6762c6800c8277 0x8b41a3c1a50415)))))) (q (q (q (q (q (w 0x15042ef437589b6 0x112436743b596ce 0x36428a458d8ece 0x2441ea40d981ae) (w 0x177e0e082108b7b 0xd0230ec1d9059d 0x87c420434186ae 0xf4c46843578fee)) (q (w 0x1a7610a820a8cc3 0x2ca02ac0ef00a9 0x228c60040ef80f2 0xfee1aa83fa8e53) (w 0x1cba3d7c0e50239 0x2f8c39747bd913a 0x1f0e3758add0ebe 0x1f1e01680290801))) (q (q (w 0x11823e4c0810d4d 0x18061d480830c02 0x7523e9c0210acd 0x3ac3ee41d58752) (w 0x1fce19c87fe8fcb 0x842406c38509e9 0x133459648118466 0x20661d386f6902b)) (q (w 0x1d8240dc10d13f9 0xa3439d47fb8ff6 0x2214409482f8d7e 0x20de2708c3e9063) (w 0x82a41cc0eb181d 0xb44571483b838a 0x1a0a420c303042a 0x24451e4683851e)))) (q (q (q (w 0x1cec4af873490a7 0x1e6c0cd873a90cb 0x116622c85c690db 0x224a425c84b181d) (w 0x1a0a43bc081044e 0x212a43fc5ef0912 0x2104183488781d6 0x22562318a569083)) (q (w 0x26244bc19b110d 0xee405a40998fb2 0x76c1148ae29137 0x7040fa489f85da) (w 0x274c0348b9a83eb 0x22a63e08bfe914f 0x832455c2d11041 0x9cc10a807b032e))) (q (q (w 0x1fac2ec830702ee 0x2be414048ad8bea 0x22ce2b281a5115f 0x9e400680290425) (w 0xa45d848b58496 0x177e2ef81c69173 0x2902460c20f038d 0x15437348c3893e)) (q (w 0x66c0a7405597be 0x213642683f6829f 0x3032469c32f07ed 0x6fc57548dd8336) (w 0x1ccc5f1877a91bf 0x2040bb48e98dde 0x23d61d3878a91d7 0x2082328c651072d))))) (q (q (q (q (w 0x180a481c081044e 0x71a484c4150832 0xc0c142821502e2 0xd92487c30517fe) (w 0xc7c1cb439f873e 0xe960e083a4863f 0x18aa489c0910df1 0x18ae29e8539093a)) (q (w 0x29248cc091072d 0x221456b491d8766 0xe0e1c18306923f 0x5da356c45d0d59) (w 0x24c603f80a18142 0x13c0f880111161 0x28c0528175017e 0x4612f807f02ee))) (q (q (w 0x2fc02c801d151d 0x5dc0ba820103fe 0x29612f87eb10aa 0x2fc00e80590ae5) (w 0x303c0ba820103fe 0x7604887bf0fb2 0x17d418380a50609 0x17d442a82bc814b)) (q (w 0xaf6509879c83e3 0x2db2458c38706b9 0x12c42b049378016 0x25164a187a29283) (w 0x17ac1838c570609 0x2440ba81b70f7e 0x743d94949843e 0x13141b986030ac6)))) (q (q (q (w 0xe5427784ed0692 0xf6c1f388f51232 0x24405286630c32 0x1e543b8870f043e) (w 0x6dc09384388693 0x13141b0835d039e 0x5d415d854486e7 0x21543f5801d03fe)) (q (w 0xdcc27686630cb6 0xdce1ca870f0ee2 0xf6e2cf857717e9 0x1ee22b1c1db0ea1) (w 0xfa44f747b38442 0x228446a800d0a52 0x1ea415285390b7e 0xfa622e877f0816))) (q (q (w 0x2a540068469018d 0x14a62b285bf1142 0x11743bf83e91691 0x2be21f4c54702d2) (w 0x17423dcc1db0aca 0x22241688763042a 0x11a416589f702e2 0x3407380c70282)) (q (w 0x1ee42df88a10a52 0x2d2437c81db0aca 0xfa43d5845d0efe 0x10443d440c78f16) (w 0x68c15082a30d82 0x31e063845d0efe 0x1fb20d1c24b1739 0xa43f643e980f6)))))))) (q (q (q (q (q (q (q (w 0x9fc0d885a68a53 0x18441ca45bf8502 0x186030875a8ba3 0x9924a5c84d02f1) (w 0x2442ef4265876e 0x213a2efc56500f6 0x2d2122c245025a 0x7b42344027804e)) (q (w 0x1ef63fe87bc83db 0x18523fec7ed038d 0x10d453f8361024e 0xfdc4de8398909f) (w 0x167c2d08621105a 0x19624b2c72501f6 0x6941334973824e 0x11f24bdc2a312ef))) (q (q (w 0x30d223ec97506aa 0x2e2a16dc56505b6 0x8ac57349758536 0x260e004800b012e) (w 0x76c1188af90629 0xeb40ba423189ae 0x11843bb498d8dde 0x26661168a74931f)) (q (w 0x29c08e499b83b6 0x1dda053cb5b02ce 0x5c624871d004a 0x4144124167803e) (w 0x4f40b34825807e 0x2676153893c82cf 0x5a3e8c7d102e9 0x8411585650fd2)))) (q (q (q (w 0xa14073881e8fd3 0x29c092811d05a2 0x254049800d01be 0x5ec01087e900f6) (w 0x5c4ce87590086 0x24b2053c6ef02ce 0x7ac174856d0b96 0x2f42f5830304ba)) (q (w 0x245444981130f7e 0xa14073802902ee 0x1c1c3bc8125023a 0x1d640a282af0e66) (w 0x1ec3778017133a 0x20a421f8b948fd3 0x2ec38e812f0efa 0x24c03382850382))) (q (q (w 0x44c006812300e6 0x29c00b899d0eb2 0x10c3f480df01c2 0xeba053c17b0eee) (w 0x210a05dc0bb06be 0x1efc607817501e2 0x87c40087d903fe 0x2ec1cd812f0efa)) (q (w 0xab40e081c90f02 0xa4016871d0246 0x384053800f012a 0x1ccc3b487070fd2) (w 0x10c0bd8145055e 0x1bbc00b899d0eb2 0x136427d40a780f6 0x24405240bb892e))))) (q (q (q (q (w 0x1fdc29e8856875f 0x9744f047e98eb2 0x9c4139801900a6 0x18e43f585d902ee) (w 0x5ac21f84611402 0xc1c18182d103d6 0x9cc00c80c280a7 0x173c0bb817304e2)) (q (w 0xe6c02985eb0f7e 0xa140e080e70172 0x1c1c3bc8125023a 0x51415787330ed2) (w 0x1d64021877702f6 0x1bbc0b38017133a 0xd5401a4019814e 0x1cc03a800d064e))) (q (q (w 0x45c0e081bb0162 0x37c070804302f6 0x73403a88fa806b 0x1efc60740538162) (w 0x71438e87e90bd6 0x44c01780530456 0x1df401a812301ce 0x5c4ce817b025e)) (q (w 0x38405386ef0086 0xd7a01ac01901be 0x48c00683270062 0x7040e2807300ea) (w 0x37c01a80b90166 0x5ec053801901c2 0xa1441440198086 0x14e1f580e4806b)))) (q (q (q (w 0x1efc2f581a11041 0xbac165407382ee 0x29e016833e80eb 0x87c3fb809114b9) (w 0x1ec4c984828167 0x138453a8213038a 0x25bc08c40b98352 0xc4c53a40c392d6)) (q (w 0x137406181db0352 0x2c92061c01708ce 0x1a0c45181970d3a 0x122442085ef0be2) (w 0x227c3c0875910ae 0x12f456d84c5119e 0x138c00b873303b6 0x3862b280c30ef6))) (q (q (w 0x215c2448c5f0af1 0x1d6411387590f02 0xb1c09e82f8822f 0x2f5c29b850914a6) (w 0x2be411481c5022e 0x15943bd822b0d32 0x5c06180e103b6 0x15945e68a52822f)) (q (w 0x152c499416783b6 0x209c32d877712be 0x68623b864b0f76 0x1e04590850902cd) (w 0x118c3bd81a10912 0x15940ed820b032e 0x1e0443f884082cf 0x227c0b6875910ae)))))) (q (q (q (q (q (w 0x1dec39981670f06 0x45c10581bb032e 0x159400b80e103b6 0x2b2c38e40e18186) (w 0x5d40958490822f 0x1da438386ef11d2 0xb8c2b681678e66 0x1ae443080190da6)) (q (w 0x21ec14682870b8e 0x1d6410f83570402 0x66c23987070ef2 0x1f920d0c71d0e66) (w 0x85459487830892 0x1b4c35c805511d2 0x1ddc0bf81810dde 0x11cc00b81a11272))) (q (q (w 0x5fe08b871d0e66 0x24742e48353006d 0x8042e3858b0766 0x59c2c087770442) (w 0x66c10085c710c2 0x45c47480eb01ee 0x1c740bf86990442 0xde377873308e6)) (q (w 0xd5c43d8c5f0021 0xdc369893d0eb2 0x5c37788e900aa 0x11cc3b487070ef2) (w 0x8042e388610b16 0x66c0bf86990442 0x4608b871d0e66 0x443bd80c31895)))) (q (q (q (w 0x95c0668120806f 0x49c07380550592 0x73c0db80a10386 0x1e0c59482ed145e) (w 0x1a641d68221006e 0x5c06186ef0e3a 0x54201bc0110ef6 0x5c0618037096a)) (q (w 0x165201bc0110ef6 0x1ccc35c8055051a 0x45e06d82568187 0x46008896b0ef5) (w 0x1bbc38e80210185 0xdc3ac821f0022 0xecc23040118e3a 0x1ddc009891c806f))) (q (q (w 0x16407584910b02 0x263460c87b306ae 0x1da438386ef075a 0x1f643df821f0e66) (w 0x1fdc2f885890bd6 0x1a6438e8011050a 0x2e4c3078c6e8027 0x5d40ff80f700b2)) (q (w 0x87c3b487071126 0x17ac43e87d90f7e 0x17cc41385f11146 0x1b4c3bb80910fee) (w 0x1c7400882850e66 0x174c00980190dde 0x1fdc2f587bf0dde 0x4e00882850e3a))))) (q (q (q (q (w 0x251a061c0551095 0x4c3ac80110552 0x4c3ac8011054e 0x1ccc06186ee8023) (w 0x11dc61185328027 0x17542e787e30cda 0x76c26f88408187 0x2d1a0bfc5eb02cf)) (q (w 0x443bf81a181c2 0x13441b38874839b 0x19540f6872083d7 0x7b4519853883db) (w 0x13f400881db03d6 0x54400b8857050a 0x5fc0e6c1cd09fa 0x5fe00b80110eb2))) (q (q (w 0x1bbc0dc83e902e9 0x8f45298127179a 0x173c13781db09be 0x44399817f0f7e) (w 0x13b20bfc1cd002e 0x7361d9803715c2 0x11a20d0c1a10021 0x76c1768adb15aa)) (q (w 0x5d437741ed89be 0xc4e0d0815084bb 0x76c0d081ed145d 0x5c00884e302fe) (w 0x137c114820a82ff 0x65c00b801103b6 0x95c61541a182fe 0x1efc377898302ea)))) (q (q (q (w 0x28bc16883050bd6 0x1d640e081c517ae 0x8543f6807b0342 0x65c00b81db0416) (w 0xc4c00884df02fe 0x976093825c83db 0x76c3f6898304ad 0x440bf8197002e)) (q (w 0x1fb403d825d14a6 0x17ac3df817f032e 0x1d640f6885702ce 0x5fe00b80110342) (w 0x137c0bf80e10acd 0x76c5ea40118022 0x12041aa80a681c3 0x125c0d480bb0422))) (q (q (w 0x38400b40a789b6 0x2ee0a880110efa 0x5c05d899b08d1 0x270a05dc0110efa) (w 0xd3c246864f0bee 0x263a0bfc3610a66 0x5fc28b865d087e 0x19bc413878110ae)) (q (w 0x17bc2f986ff10fa 0x1d641cd83050bd6 0x246c1688817042a 0x11cc5178497189e) (w 0x133400b835d08d2 0x1f520bfc0110efa 0x13e427a8215090e 0x133437f8ae48343))))))) (q (q (q (q (q (q (w 0x7b41688b2683db 0x313c3ac82390d32 0x443be80bb0e3a 0x5fe0bf81cf08d2) (w 0x5fc5e882ed15c9 0x443be8017099a 0x7b6093898c82ff 0x54212ac2550bdd)) (q (w 0x19ac181417f82fe 0x1ae4146890904bb 0x111422486d30032 0x1ccc3b487070ef2) (w 0x1b4c09e80ae8627 0xf9c08c8a7e815f 0x1a6409783b704ca 0x1d6416882c3164e))) (q (q (w 0x5c32e89fb0ac2 0x443be84cd0e3a 0x180434c4265839e 0x10fc226812f0eee) (w 0x133425d836104ca 0x443be815117aa 0x2ee0bf80bb0e3a 0x5fe00d81c5102d)) (q (w 0x2ec008877d02a2 0x2ee008877d09ae 0xbb411b8193061d 0x546008877d002e) (w 0x64e26d822d16ed 0x996008877d002e 0x2e4a1a9c49f1105 0xd560ba817701ee)))) (q (q (q (w 0x263a17fc01105fd 0x10fc2ac84f90736 0xc0c2f9882705fe 0x1d6405d835310ae) (w 0x8b416884db02a2 0xc0a17fc0110efa 0x1e0442b84f704aa 0xbfc28b851f0aaa)) (q (w 0x136c13282d1045a 0x1d6405d80110efa 0x106c00a425582a2 0x20c20b821d08c2) (w 0x162441386990eee 0x17cc1cd812f10fa 0x1b4c0d085eb0be2 0xb4417785550606))) (q (q (w 0x5628b87690ef2 0x1a643bb882b0b69 0x68421f839b025e 0x215c00a84cd0ac2) (w 0x145c28f85230f02 0x2ec008877d0e66 0x1c740a88759002e 0xe6c472401584aa)) (q (w 0x10fc2ac877708c2 0xc0c2f988270cba 0x443be8b3705a2 0x2f5a0d0c1510eb2) (w 0x6841428857093e 0x2ec008877d002a 0x443be84d702a2 0x11942fe85cc802b))))) (q (q (q (q (w 0x9cc23b80c10492 0x10f2060c19b04de 0x18040ea8361024e 0x1ddc2678327079a) (w 0xd545b241518d32 0x171c338886108ee 0x5440e782030b86 0x8ec3bb83ad0892)) (q (w 0xa4435c86ef0042 0x2ec27e87690e0e 0x7dc24380150f06 0x72424f87810942) (w 0x1df424b877b0336 0x5420d0c7330022 0x193422488550bba 0x119401084770eee))) (q (q (w 0xd540bb864100aa 0x2ec27e87690e0e 0x7dc24380150f06 0x125c3bd819b0942) (w 0x1bbc39980110efa 0x14640604151875a 0x19bc2bb86710a66 0x167c28d815084ab)) (q (w 0xabc39981a104aa 0x543c180bb09fa 0xc5424f8781090e 0x1dec11b80170392) (w 0x1b4c008877d092e 0x8b446f415185d6 0x1dea0d0c1c703b6 0x996008877d092e)))) (q (q (q (w 0x215c18182550bdd 0x13f415787330eb2 0x5c00a87830176 0x5c0a882558f02) (w 0x127c13282d1090e 0x1df426b80110efa 0x443be81a10022 0x1f340604151802e)) (q (w 0xb9417085490186 0x2ddc38e819b04aa 0xc3c3ac885709ae 0x1e0424b81c90ef6) (w 0xabc39987070ef2 0x543c180bb09fa 0x121c00b80110efa 0x443be849f02a2))) (q (q (w 0x8b43be40c1838a 0x8dc3be40c38022 0x15ec4c641518022 0x6861668127075a) (w 0x190432985b50b05 0x1f6433586710bd6 0x73c3f881870b86 0x1c1c3bc819b0342)) (q (w 0x1df411c8699042a 0x119c0dc8be88343 0x2ec008877d0ef6 0xeb443d42558182) (w 0x8e40d082d104cb 0x1d6410a877d0f06 0x5405d84fd0336 0x9540a880170022)))))) (q (q (q (q (q (w 0x686061871d0e66 0x1e0417fc2850a79 0x170c2bb880504de 0x8e41d683538402) (w 0x9540cd81a1047a 0x30c38e81510eb2 0x443be8733042a 0x66c1a940c38182)) (q (w 0x8f439980c11596 0x68600881d282a3 0x17ac317831308c1 0xe520e9c0150f06) (w 0x5d40bb820307c2 0x74c3df87d910fa 0x13ec1cd86ef0eee 0x87434c8acb0342))) (q (q (w 0x1da43838151042e 0x443be8017055e 0x1ccc0cd80c30182 0x68611d805482a3) (w 0x1ccc1378275050a 0x2ba0e9c0110efa 0xe6c230843f0892 0x209c26b84fb0eee)) (q (w 0x543c181d30bae 0x30400b80110efa 0x86452440af8186 0x164c100820300ba) (w 0x1a042a882630106 0x1184317863110fa 0xb4417586d30892 0x17641378285061e)))) (q (q (q (w 0xabc383877910aa 0x8e60cd839b0d32 0x311c18782a9167d 0x118422486d305d6) (w 0x13dc26282390c72 0x1ddc2fc839b09ae 0x8f40a88759015e 0x443be80150f06)) (q (w 0x66c06180c1002e 0x87413240af8e66 0x4a0a8c19b013e 0x6600c86b9051a) (w 0x1f843ac81510d32 0x153c22486d3027a 0x135c27d839b08c2 0x1df400a87830c72))) (q (q (w 0x30c06080170022 0x1cca0a8c7330336 0xeb410040198032 0x66c00c8699043a) (w 0x17e200cc8550e66 0x14dc34c8521025e 0xc141428857043a 0x6436982e7122e)) (q (w 0x543c180bb0eb2 0x30c06080110efa 0x1bba00cc1510bea 0x1df211cc26b181e) (w 0x4a0d0c0110342 0x8e413981a1054e 0x4e399819b03a6 0xb3c0e78c210405))))) (q (q (q (q (w 0x64009869903da 0x54442a87eb0bb2 0x1ddc399819b002e 0x119c23e4013815e) (w 0x4c3bd84d909f6 0x1df405d80c10186 0x4d417c40138022 0x200c0068231059e)) (q (w 0x13ec52d81a70156 0x76c1078aeb16ee 0x30c05d80150182 0x1c74008877d09b6) (w 0x25a00cc0170026 0x22b2055c20f126e 0x18e43ac885700aa 0x58423082eb024a))) (q (q (w 0x10ec21f845b02ca 0x1bbc29e8777077e 0x200c45f80670a1a 0x1ccc0558a53141a) (w 0x2ddc27d839b070e 0x83c015801909ee 0x2bac26d81bd15f2 0x2ec00a80c103b6)) (q (w 0x1c7406180110efa 0x10da008c0170026 0x2ed2009c435165e 0x23fc54a801588d2) (w 0x7642644017834a 0x76c57c85bf002e 0xe9413e401789be 0x208437b4019834a)))) (q (q (q (w 0x1ec10a82290ec2 0x9e426f82130416 0x5c07382d10032 0x84c03188b48033) (w 0xb2c26f80ab84f2 0x76c00b8019058e 0x42c086800c802f 0x5635780148033)) (q (w 0x1d0a057c4df041d 0x7f205dc753051e 0x11540c140c1843e 0x209c4af878a8187) (w 0x42e21f8bff0be6 0x4d60db82b5116d 0x19120a8c5ed0609 0x17442764161843e))) (q (q (w 0x68621f87e482cb 0x2d1c393809115ad 0x280420a844b06e2 0x20b42a387950ee2) (w 0xe9c0e9c1730b42 0xce43f986c11346 0x5141e48327068a 0x49c26687a309a2)) (q (w 0x74c3c541ed8f16 0x100436080e711ea 0xc9c1a283390fe6 0x29b40a283e711aa) (w 0x10e409386f9086a 0x13343d184d108aa 0xd2439341d386ba 0xd7426687a31766))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c0f683d90786 0xd740e9855f05e2 0x29b400684390df2 0x7820e9c455086a) (w 0x4820e9c1d3168e 0xbc43b141ed8082 0x1c9c25481610ac2 0x1d4422a8b470ace)) (q (w 0x74c37c89430f46 0x7f622a8a2883a7 0x8c604a81a70419 0x20d411cc9550d19) (w 0x11541f38525086e 0x7f622a81fd0abe 0x8ee1e488ef0d19 0x10cc1f742558bce))) (q (q (w 0x10d2131c25508aa 0x9540ad82630476 0x1a3211dc4550aaa 0x1c8441a82390792) (w 0x156a11cc3250476 0x8ec11c85e707ce 0x46a11cc1fd08aa 0x10940e581c9020e)) (q (w 0x11a44d9833d1612 0x2c1c0d389230e5a 0x53412c81e109be 0x56c0aa88a506ba) (w 0xd9c0938835026e 0x8e419384d1121a 0x151c0fe82d11046 0x7f60e9854308aa)))) (q (q (q (w 0x100c0f0843306b9 0x26cc396810d160e 0x49c3f98339084a 0x1854395874e8473) (w 0x1d2c2a3857f1292 0x128c31e823b8e06 0x9560a683231176 0x95208ec11d0849)) (q (w 0xc8c11c88a506c2 0x109211cc14d024e 0x8e212ac72d1366 0x51441a813704b2) (w 0x208c168845503fa 0x8e60e985430a8e 0xf643f98b0704a9 0x47212ac3230012))) (q (q (w 0x1ec199872d1366 0x20543a783a70c2a 0x33c53c89070456 0x137c12a800d01aa) (w 0x2ccc251823b038e 0xc840a2855b1176 0xd842f382d10646 0x7f42cc82390872)) (q (w 0x150c2a3882308aa 0xa8c14040cf83a6 0x4764d9872d034a 0x474212804913e9) (w 0x71c12a800d01aa 0x22ec59984a30476 0x514067815f0ab6 0x208c16881fd0646))))) (q (q (q (q (w 0x10e41b085e70a8e 0x74c2a184550472 0x33e2518a228093 0x1efc1238b4b02ed) (w 0x3ac14685eb1196 0x1cb208ec5431806 0x33c212811d0d1e 0x1c0c3a288bb0946)) (q (w 0xf6208ec3230a86 0x57e191800d0fe6 0x7f40a2811d0091 0x11542a3882305a2) (w 0x15840a681d30a86 0xc8c293404988aa 0x904138411d83fa 0x26cc2cf82e90aee))) (q (q (w 0x8e6075854302e6 0xf4c25882310019 0x8e409385e70872 0x87c11281c709be) (w 0x7043a181890706 0x51429e82850552 0x1c0c3a584550a8e 0x1a3c39684cd0e9e)) (q (w 0x103462c41898a86 0x109425181890477 0x155408e8599074e 0x124266874f03fa) (w 0x38a0c4c1d30a86 0x49c2f3816b07a6 0x1d0c1c182250472 0x51429e82850552)))) (q (q (q (w 0x1c0c3a584550a8e 0x8ec2a1868f0e5a 0x150c266874f074e 0x16642518189084a) (w 0x7f42aa811d0646 0x33c0a681d30092 0x3074071c1fd023a 0xa3c143848e823b)) (q (w 0x24cc1828303044a 0x228c41685eb130e 0x25341b085a10f7e 0x1cb43f98c59114a) (w 0x20d40ad8155104a 0xd141918703024e 0x208c22a859905a2 0xf4c0af41898a8e))) (q (q (w 0x6242f380cf0d1a 0x1d3c26281fd023a 0x74c2a18049099a 0x16642a182b08093) (w 0x38c0e981fd120a 0x18e2024c14d0092 0x24410f895f014a 0xa34075889281c7)) (q (w 0x57e1b08b8c823b 0x244052861906e5 0x6263ca87710e1e 0x137c10781b90fd9) (w 0xa3451e41d383b6 0x484054811e83fb 0x49c0e781b68153 0x5d2112c7db058e)))))) (q (q (q (q (q (w 0x89409382d11152 0x2fc2112c21f0fb6 0x303c0e34239873e 0x90604881c68477) (w 0x91e326867517f1 0x95607d884d0e49 0x2df403c836706b9 0x10e42b5843c84b3)) (q (w 0x996012852a84c7 0x137c586426b838e 0x9c613b8b7284df 0xc9a174cb490efd) (w 0x1e3c178c923136e 0xc4c17884528627 0x9c4174853f0aca 0x169c0868469020a))) (q (q (w 0x164429c4271849a 0x9c424d8b0885e3 0xc62d3803104f2 0x13ba138cb870a71) (w 0x228c05882d9163a 0x5cc2f085a104b2 0x940e281851116 0x121c0118b6901ce)) (q (w 0xb140938b3b0a7a 0xbc41268271086e 0xc413b85a7020a 0x156a12cc0311286) (w 0x10dc21c88d50952 0xb2c25b843c84e3 0x2ea429c855707b2 0x154c5d5427184e2)))) (q (q (q (w 0x12542af42f18a72 0xb0416282f10ac2 0x159c12c827184e2 0x43413b824b049a) (w 0x305a12cc5a70062 0x159a12cc259049a 0x9dc125825904e2 0x169c086824d0062)) (q (w 0x2da413c87fc8063 0xc601885a704ee 0xdd212cc37f1161 0x136455a41d983b2) (w 0xbc6037878884e3 0xc413c824d0029 0x122c0184015838e 0x1e9c10f876684f3))) (q (q (w 0xcce55385388627 0x446010845d0221 0x9e4199800713da 0x9dc018801503ee) (w 0x2fc200ac24d0496 0x1bd2018cc0f110a 0x27743c442778122 0x49c4934279963a)) (q (w 0x5423581828667 0xc441878609046a 0xbb44ba829b0042 0x71a132c265068b) (w 0xd1a132c26512ea 0xafc13585650452 0x1952132c34504ca 0x11fc006426b83b6))))) (q (q (q (q (w 0x9944cb8114868b 0x73c048880a822b 0x131c0888b9f068f 0x265c0d28115038e) (w 0x9fc073827d032e 0x99a088c29b04ca 0x45611481a50536 0x1d5437083f50df9)) (q (w 0xa6e47586a084cb 0xd263a685410f41 0x454088861b038d 0x6e40fa8b4c86a7) (w 0xd4c08884d286ab 0x44422e81188223 0xeac1cb4119822a 0xd361a6848e86a7))) (q (q (w 0xa021b9c07b03a5 0xa7c605837f802a 0xe961f68746873f 0x8920f6c2a503d9) (w 0x2a8c3fb43ad8122 0xc8c2928358877f 0xf0e11984fa86b3 0x29fa1bfc37f04f9)) (q (w 0x25921ecc3230792 0x206c19343e1865e 0x6ac151837e87cf 0x89c33c899087d3) (w 0xfb626e8af687d7 0x8c2225c45d0cc1 0x229c1a242318456 0x2ae16280aa868b)))) (q (q (q (w 0xfaa053c22d014d 0x216442743eb8756 0x2be0ed80ae889b 0xf62235c52d0159) (w 0x4140f643d988ba 0xcbc040825483db 0x11fe0a0861c88fb 0x5da240c15301c9)) (q (w 0x2314373448b923e 0x125607d88d2891b 0x482250c32f04a9 0x464023415382a6) (w 0x11c14f8354808f 0xd563e486fc8233 0xe7c14f85b11699 0x5b42cc439f808e))) (q (q (w 0x2ca40e3839f004a 0x4445a38047053e 0x4545a34111808e 0x46608c8110822b) (w 0x44408c81b906fd 0x11a088c047053e 0x29f460541199782 0x943c780470232)) (q (w 0x9608a8111038e 0xc2023c0910df9 0x6e44a84111865e 0x240058096822b) (w 0x1e343e28a448233 0x123437d416d8f12 0x2ee05d872c853f 0x1cec3b0828f0f49))))))) (q (q (q (q (q (q (w 0x1d6c1e38764873f 0x1bc40598788878f 0x8ac2b28a66896b 0xe0e1138382897b) (w 0x71a263c0910ded 0x1d52267c17706e6 0xb9e44686cd05ce 0x10f226cc28f1195)) (q (w 0x22421f2c43907ca 0x1bd226dc3970c8e 0xbca27ac73901f6 0x150c39e44fb8552) (w 0x2c8c02445198e5a 0xd72024c16908aa 0x2d1c1b384d103c2 0x13441ae890d00d2))) (q (q (w 0xf2a28dc36702d2 0x2c2419f8007005a 0x126c29e81bb0382 0x159422e892308d2) (w 0xd9c268835d0a36 0x109219fc1690642 0x128c29e82ad081a 0x5a44778525064e)) (q (w 0x166422e8c59067e 0xd6427d85388797 0xcfc0b483270a4a 0x126e25183cb0092) (w 0x42a295c8290e85 0x14aa085c763111e 0x10fc024810b0a86 0x9ec3a1410b8b32)))) (q (q (q (w 0xe0e1d9838284f7 0x15845a3810b038d 0x1a40a1410b82d2 0x14ae2588a6d0872) (w 0x29b4299c3610915 0x1ec04980eb001a 0x137c1068231029a 0x8345d281c6841b)) (q (w 0x16640b483830c52 0x14640d685610a56 0x6ec142849b0d1e 0x12427d84250382) (w 0xab4154827b02d2 0x154c085420d8796 0xa1424d81ad0a6a 0xf2c02484fb0552))) (q (q (w 0x126c29e820d02d2 0x17d417f83068217 0x158421f84610c72 0xe6c10a859905e6) (w 0x1c8424e8abb1392 0x2f4426b84cd04f6 0xcfc1e580490216 0x29643a0410b82d2)) (q (w 0x83604083d4835b 0x135c24e83b70611 0x116c1c5880c8463 0x42c29a8a030a42) (w 0x42184c49f09ae 0x42a00fc01f004a 0x3b41ea433f87f2 0x1e642a0874a8707))))) (q (q (q (q (w 0x119c23a83488717 0xe9c3b043b788c6 0xed441f801e8797 0x42c19487d7084b) (w 0xc142a684ec8937 0x281c231847b03f2 0x1eec45187b506c2 0x18bc31985f510fa)) (q (w 0x1d0c1d3895f0c72 0x127e21f87550e9e 0x257c31c87eb04c9 0x1c426f81c7008e) (w 0x10fc50185670a82 0xcfc568894316e6 0x39c5f5801e808f 0x6b42bf87dd0e4a))) (q (q (w 0x42c0128b47038e 0x2b444af86390fd6 0x38c31e426587aa 0x1c0c1c582650e86) (w 0x9961ea8ad10e8a 0x250c21f804700e2 0xaa43b34047867e 0x257c31c85f50bd2)) (q (w 0x2b4402382850a82 0x1c421f8a030dc2 0x11e19f85411286 0x6b407482a500f9) (w 0x21c04684910ae2 0x15b41ea81751402 0xad416982d5032a 0x1c4c3ba838b0606)))) (q (q (q (w 0x17d41d382850a82 0x3a64af86390fd6 0x71c03e87e507a9 0x945a382ab035a) (w 0x150403880e90ece 0x2dcc4a1843f15a2 0x1092023c33f008e 0x10fc13240e98652)) (q (w 0xcfc023894300e2 0x3cc07c8132808f 0x118431c87eb02ee 0x25fc04083a900b6) (w 0x16c099419583aa 0x5dc1ca80f301f2 0x18bc3f5887d02ea 0x113c24f84610c72))) (q (q (w 0xcdc1d3834901d2 0x108c2b282310e9e 0x116c0a281950d26 0xf5456883210646) (w 0x117400f87030e8a 0x51621f810b008e 0x281c1db864312bd 0x14f418484870e9e)) (q (w 0x108c2b2843f0216 0x6560238ad1028a 0x11740ca82ad0191 0x281a0cac04715a2) (w 0xed41f184670926 0x15942118145032a 0x42c023845d003e 0x6561d3874e828b)))))) (q (q (q (q (q (w 0x103435982ad0b61 0x11c22e801f0e92 0x114a0a2c10b028a 0x2b440a2854108ba) (w 0xc22132c33f008e 0x1832169c33f093a 0x29ec30b805712d2 0x281c1d383b70c96)) (q (w 0x14f424382d300e2 0x15944b383b5055a 0x1dd41c5845d003e 0x2b4421181450a82) (w 0x994085833f008e 0x15e1d38070808f 0x18f20a2c4b30acd 0x120409142658336))) (q (q (w 0x103403e40418082 0x2b44118805685a7 0xe4c1cc820d033e 0xb4c568405786c2) (w 0x4141528040841b 0x83400f404183da 0x7b608580471362 0x7c1da84990935)) (q (w 0x83608580471362 0xc9c006804103d9 0x42c0a289bb1516 0x11c21b836b06ce) (w 0x7b4152824e8083 0x11ea0a2c10b0082 0x15c309867104ca 0x119c074834908c6)))) (q (q (q (w 0x144c290832701b2 0x5140d6836701ae 0x42c02384370082 0x18841c183f68083) (w 0x26c400f80570c26 0xc9c10683c1008e 0xd9c0858041079a 0x121c1c0407d80fa)) (q (w 0x107429e82810692 0x3ec1ea4145854a 0xfdc0738145035a 0x15c30986210ce2) (w 0xf34193820d00fa 0x26c400f80410782 0x1061b3810b008e 0x128c29e82ad03d9))) (q (q (w 0x94c15282d280af 0xfbc2898539019a 0x2b4402b83270a42 0x7c1b38041085a) (w 0x10608580471362 0x121402bc1b50019 0x137423388bd1436 0x1f621c8a6d01d2)) (q (w 0x7c2b289670769 0x1f408580471362 0x10408580470652 0x22f441b8a9880fb) (w 0x10e408584dd08ce 0x1352074c0470082 0x252a0a2c2ad0c56 0x8361ea85bd01f6))))) (q (q (q (q (w 0x67a0f0c4df03c1 0x67e03d808111ae 0x252c07381530245 0xfc1ea8143033e) (w 0x5141568387071e 0x7c0f084bb1532 0x1f40f6810b1362 0xf0421c812714da)) (q (w 0xfe0238041086a 0x10421a85070a71 0xfc156810b008e 0xc64505403f83da) (w 0x23ba091c39306e2 0x10421a810b0a0e 0x20244994143808e 0x6b42438ad10296))) (q (q (w 0x7c156893b0a7a 0x7b408580471362 0x1c426280e90692 0x2ecc26084d7038e) (w 0x10401f81430986 0x11c0208a6d001a 0x72c13e804c807f 0x141c286853b037e)) (q (w 0x9f40d6404d855a 0x23bc433820d0a16 0x3940268bb3038e 0x1c5918069055a) (w 0x49c1e083cd007e 0x7c21c843514da 0x10408580471362 0x1102003c07d03da)))) (q (q (q (w 0x21f4338865b076e 0xe9c03d83970c26 0x14f4038848716aa 0x10408582ad18ba) (w 0x7b4010856500fa 0x42c1fc800715a2 0x1aac14b86fa800f 0x1061a58260807f)) (q (w 0x7a023c22d12ed 0x16a2026c40b03de 0x3ec32440698912 0x8845574071865e) (w 0x2384267407d8106 0x1ec04888c081cb 0x6a416d40e98aca 0x50e10f84ec8217))) (q (q (w 0x11820a2cc3d060d 0x18bc18283030082 0x16743df85970bd6 0x39c1c8404185ae) (w 0xfd403d812d02e6 0x7a0a9c6df0ea6 0x54c39f894d08ba 0x90436f8753025a)) (q (w 0x54e36f875307ea 0x1ca0cfc45d1609 0x28a039cc250a9e 0x162c4138037028e) (w 0xbec2d041478766 0x72e47583a90102 0x1d920f0c1031369 0x2bca0f6c40b07f2)))))))) (q (q (q (q (q (q (w 0xc0eb420d89ba 0x8c62b6856f0b72 0x20b4561883f0eb1 0x2702120c1750b42) (w 0x293a127c45d07a2 0x10d4205876502ba 0x23fc003415d887a 0x954205872f0eca)) (q (w 0x840ae83c104a7 0x2fcc20683610d6a 0xea434a8095038e 0x5d42d0882d0482) (w 0x1d64375802900f6 0x8341278af50ebe 0x2d3a0aec02b005a 0xfcc0bb4261800e))) (q (q (w 0xd841cc86190fd6 0x1a52132c3c1087a 0x72c00380210b1e 0x10341f987650d6a) (w 0x49c12982650816 0x1bac014807b02ba 0x93c57a875f0eb2 0x1d6c015802d041a)) (q (w 0x576031818e805b 0x107c0c7c80314a5 0x1d9c106c02d013a 0x57421e80670bce) (w 0x1ec12a424f805a 0x2b449a800684a7 0xb457a82530e5e 0x1d6c23983f10dd6)))) (q (q (q (w 0x93c1e083d7001a 0x2b0a056c02d02ba 0x16841b2882d06de 0x183c09683f50cb2) (w 0x252c07980f90ae6 0x1bac3828757025a 0x95439740f38d9e 0x3cc3a18901049f)) (q (w 0x19c21e83c115ea 0x1bac03d804b00ca 0x12e056847307e2 0x8343b381ed0eb5) (w 0x1c217404b8096 0x12c031800d027e 0x6c272404b805a 0xf2c09f82330e86))) (q (q (w 0x3404e80970736 0x1ec09380630482 0xb41a1875b0dd6 0x6c3b3406588e6) (w 0x8434a85410466 0x1ad41cd83a90796 0x1d6c096840d0482 0x84049818e815b)) (q (w 0x10341d486b50d2a 0x1ec2d0882d1586 0x1d1a079c75b005a 0x1c940bb872f01ce) (w 0x2b4079c74301e6 0x1bac03d86cf00ca 0x11cc016804b0686 0x1ec079406587e2))))) (q (q (q (q (w 0x2b41578260815b 0x574025875b0dd6 0x272025c02d00ca 0x119c45f8af10352) (w 0xfc4025875f09ba 0x3441ff404b805a 0x11740168063001a 0x196025875907a2)) (q (w 0x1c3b2841b0eb5 0x2740f0818f0d6a 0x1945f588e300ce 0xb6016804b0eb2) (w 0x10d2025c1f51661 0xf441dd8a85070a 0x1fc052406597da 0x1fc37b409d843a))) (q (q (w 0x102c3c340ad8d42 0x254a079c77b0f3e 0x110c3c3415d87f6 0x1ec102831e83db) (w 0x81611480ae83eb 0x2b6a106c611158d 0x260210ec1db09be 0x90621b843d087e)) (q (w 0x3ac03a81cf1261 0x90401086c10306 0x1cf439382210f16 0x36c06b86f9004a) (w 0x230c57640758d46 0xc3c594877f05d6 0x1efc14289e30c5e 0x9439e8c0f122a)))) (q (q (q (w 0x90611b86a300fe 0x3ec129c9e30efd 0x9439e824104c3 0x1e8c11e878b0df2) (w 0xaf203ac72700ea 0x167c2bb82750336 0x9061488c0f0f52 0x9439e80eb147a)) (q (w 0x46c0e1831484cb 0x1d413286c1054e 0x8f439386a300fe 0x1d606680d30df2) (w 0x46e0c082a703cd 0x1b04075824110a5 0x34c06680750236 0x8f4012873d0e4e))) (q (q (w 0x51c2e340758df2 0x1fc11087b3036e 0x51e4b5879c8237 0x1d6012807504ad) (w 0x2dc4110819b0b91 0x25ac3d18b890f3a 0x1a8c012873d09ae 0x84351807f0ace)) (q (w 0x79e37c87270656 0x906110886f006d 0x66c12088c30f45 0x1eac50984490f3a) (w 0x1fc012873d05da 0x3ec3bf42418df2 0x66c130889884cb 0x1fc0a380250e7a)))))) (q (q (q (q (w 0x90418782150df2 0xcac35180210f16 0xaac3938a110dba 0x73c163407f83ce) (w 0x90403f87a30236 0x1b7435186f90f16 0x1c9c0f38a110656 0x96c118407580ea)) (q (w 0x202c13a82730436 0x15dc3ca870f1132 0xba203fc1770b3e 0x1e744b5811b88ba) (w 0x1cf4075807f0336 0x1be436082af004a 0x244c39387a300ea 0x2d24129407f8e4e))) (q (q (w 0x1ea203ac07500fe 0x1a3203fc0070836 0x51a0f3c00713c6 0xe9c4af841313b6) (w 0x18bc20b81e70f46 0xfd42d087bf1146 0x1c02487a90dba 0x1d443ca87710a82)) (q (w 0x24403f86c10042 0x1e2c39380750df2 0x1fe20d86c080eb 0x7cc0a3c5750a89) (w 0x2ffc14986350a9a 0x1c9c3ca870f0fee 0x17d44a280750ec6 0x1e8a0f3c007055e)))) (q (q (w 0x79c31c894312be 0x1b045a4877f08ba 0x2e520f3c07f0f52 0x62437c421b88aa) (w 0x1d8c10f843f0a9e 0x51a118c72700ea 0x61c58a854b03d2 0xa4c1bf81970462)) (w 0xabc3ca870f050a 0x1d43b1821f000e 0xa3c3a70e4e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14647012050793696149510),(3,2039994),(8,14362787926),(9,8191345276106266869906),(10,1121499123834839191),(11,1080966727188471920),(12,118209782145162),(13,139104395854000),(14,124836680609126723541549087),(15,14362820694),(16,14966702233),(18,1581239),(19,62871485216815312027091079),(22,133603548848192),(24,333304858486759446),(26,6825804267362915459119),(27,1585329197751697425),(31,1116976274834137118),(32,47688082829932397457944366957449158682),(35,1085490118092316847),(36,133055806652573),(37,1139547611231428795),(38,1094476973093101665),(40,105565599457344),(41,121506505072786),(42,117659959230487),(43,1040427732398391434),(47,126456320385126),(48,1004408282301333551),(50,1094496769671831696),(52,36574175471421786637598734),(53,74962256289212361784475745),(54,133605092581515),(55,1080981568514556001),(56,31435871731103500308176927),(57,11419096710952617680895407207501310943936278347790),(58,133053860397170),(62,34155954825249610090799121),(63,1089954680828477537),(76,1860065814162825258),(77,139103389196475),(78,1072086299601892661338254336017),(80,1771099123350428106766),(82,8782530966338704686193726175043598),(83,1085494518957654191),(84,6789090952341408063631),(85,71937986173611153112129687),(86,1080943082922696719),(87,102816149790862),(89,4169256925423617785887),(91,166029410197518),(92,1504329280880197712),(93,9150449853955188408377),(96,11142342363015744405542),(97,1139532212565377168),(99,1089993717652512882),(100,963872585040011322),(103,16711753881),(108,133605830647955),(110,1139547611231649980),(112,1139543212044017839),(113,2292159902540341457798651953037343),(114,10552379831123018194966),(116,1004399485335625743),(119,515044717463179285298995609736),(121,136354878636134),(127,1099011914909302966),(133,1040455773703553199),(136,3800421133036833464342),(138,12282372246),(139,133055068422323),(140,9866182799),(141,133055873482866),(142,2398324453952106733582),(145,100948995705517228201410630),(151,132505379938449),(152,8928926761944420720733),(153,163425615864559321056148537350),(154,19647221500737045271928846),(156,1292624905967648790),(157,102816619348115),(161,13577312604387119996975),(162,37783101264010968750817328),(163,338961451103275273972205252307782809886745),(165,13208337187767973240879),(166,16241868830),(167,31131869222130632009891854),(168,2398346971950243594254),(169,86447346691911527884062751),(171,3210026235790281293849),(172,139104932692121),(174,1035949974516023505),(175,102816082141259),(176,508942495980576799),(177,963856092365594652),(178,4169450593403546238990),(179,1441254696840339512),(180,16913416378),(182,931005871798895162593184219232),(184,1040432681274704047),(191,16980517072),(195,2398346971951317467174),(196,329430221718788620439685151717742050926623),(199,8965959889170763694214),(201,132503769145519),(202,1080966171660525626),(206,6899906538516784431238),(207,133605092409491),(208,66797320934748323840253977),(209,842273747041968275),(214,138550948839478),(215,1292595222442278960),(219,1771099123350428139534),(227,1425454),(229,3800466176178858934289),(230,7464798320403150999799123879002129),(232,1080990361923018823),(233,12550791310),(234,436899743470403601),(235,1342104577746755594),(236,1085470326815842443),(240,118207768879242),(243,8929007841581120364636),(245,139101979762863),(246,126454038577239),(247,16309215367),(248,130872972157190267312922638),(250,100953866267500569766781008),(252,130845172359183),(253,136349643186206),(254,2398324455051618361358),(258,106115422871694),(262,1508768004555800593),(269,1139532765072941213),(270,1135039062660833455),(273,963875881494519872),(274,56523849616816649693028366),(284,827043686792081221253765259274),(285,157241839968278),(287,139104395665583),(290,34759827313132582266462237),(291,130568453148416927244681254),(292,11289920815357093109778),(295,475423984420481293670821388302),(298,3210102802481504575502),(300,133054934393002),(302,123624471534807940591976482),(305,9298158924430633566362),(306,8929187964671534293015),(307,8228076619823022727334),(309,129757540212911),(311,124258371461295),(312,1121528813870399654),(315,126450682683407),(316,16107307089),(317,133053793386560),(332,9150404801458388541468),(333,10552618553244786090006),(334,131953878524016),(335,1116998272918429726),(344,1116994972370608186),(364,1080969473349263407),(365,8523413698179507806374),(366,7084252354570109820987),(371,1135009371148263485),(376,131955757875312),(378,100615582834826),(379,138552827338838),(383,16712007737),(389,131949516423255),(390,136355549724784),(393,9298239982621621100591),(397,188030850195478),(405,12953264273),(408,138555109343356),(409,102815746203675),(410,12027736550504451858438),(413,15168037003),(416,128108541304966),(418,8965964399369407094918),(419,770141377353998358),(422,36271648864106049949761570),(424,193528878473313),(425,1504264402646474766),(426,138548129792015),(427,4169256925423617753102),(428,139104932765884),(430,133056746307754),(434,181424519471114),(436,76171182090812593725063322),(441,12550791183),(442,132503433502890),(444,26296165934664916056399886),(447,1121499123901980838),(452,107295856132375647535620130),(454,8154384215269987958920),(463,9150666030035837517881),(464,1121528814340014225),(465,139104395690160),(466,1094506113641406611),(470,6899883986427813683231),(471,1072086299601892661888882589727),(472,12322934004627232448526),(478,16107839632),(479,34154552733074675485499430),(481,8892402627796626956433),(482,6789108968389319221393),(483,136352327991360),(485,1080969470195408960),(490,16912957470),(492,139102651064474),(493,10588822942266880737311),(496,67103500019922945465114638),(498,8929224048454000656530),(499,8191322759208849825927),(500,136901748514951),(501,4169450585154323169297),(502,133606233923750),(508,16980582643),(515,1044936275129983006),(519,16911917086),(528,100059182391311),(549,120960708993171),(550,76472749390859900620627982),(553,1135024764043100257),(555,139103053611165),(556,166583595704412),(562,23757471843),(565,8486502173637977514081),(568,9298023807094151676058),(574,3800421137435416846353),(575,102816284008587),(581,4169401050506224386062),(582,864791192133902366),(583,36271648864101102147436578),(584,117570471175457090184601610),(586,12618036865013211652127),(592,3800421137435416846350),(594,136351925117048),(602,8854869536682698727466),(606,122607291736199),(611,131948911910927),(612,12416573610),(613,1139543761531543739),(617,139104932544695),(620,4464404832802530803734),(621,36574175471417937675730958),(627,1292568831210217497),(629,864774697849118784),(632,12322934004626560786446),(634,1035927976699158551),(639,16643711006),(648,999917327058288774),(653,133055806808250),(654,1441218405574606903),(660,842269348727021703),(663,995407130697097386),(665,7489887054012365324302),(689,1089967328567640122),(692,14351864145614343323654),(694,1747451634491162658),(695,282280554242613596177798807570),(697,15089733908562725388294),(698,1842027226665943074),(699,3449143),(700,4169432579004432842800),(702,120960373178443),(703,102258474082319),(706,8855274904080005603375),(707,1139543212044009646),(708,3481873),(710,9298023790046486437952),(711,842269348726972551),(714,2398328957552807895062),(717,136351925076083),(721,14315123807345938333762),(722,12322888965331752198158),(723,842273747645841542),(725,14499591248083033849922),(726,217711624732730),(727,307043587818360484003345612858),(729,136353804664890),(731,136345952116766),(732,3186987),(733,16912375838),(736,126449676247070),(738,3481903),(740,34155991687194967395319822),(741,3186995),(743,3383607),(748,3547447),(749,1089950282312065105),(751,1004404432869515279),(753,11843201539279130247199),(754,13208332681418425950255),(755,1139532765609566362),(756,1441187618846343197),(762,3547457),(763,3187015),(765,14647165200672710262850),(767,9150688575524450263190),(768,436899746356256785),(769,15052993570294320398402),(770,14161469587),(773,3187019),(778,360328654200455182),(779,3514703),(783,1139547059998621724),(784,3449175),(786,12483190880),(787,102264246001680),(790,1445717610041311280),(794,4169450602750603173935),(795,102264782872600),(797,4169450593402942357552),(798,1818670),(808,12323424958558125613070),(810,129757540114602),(811,1094496770007195795),(812,333304857412976654),(814,139104597450972),(815,16175128798),(818,138552827412601),(819,8929066404873044705419),(820,1292558934397468686),(824,3449191),(825,138554572169328),(827,138555109081203),(829,12987624852548561412188),(830,238046347968526),(831,508947441903681553),(834,16644243543),(838,136355683942586),(839,16712007863),(847,133605092466827),(854,14429905043),(865,11142698173774585741350),(866,96768768483467),(868,4464634540573453680696),(882,102816619552915),(895,16980582641),(907,139104932692152),(912,1139547610761756872),(913,123616834470152191827386402),(914,1288077325875011598),(916,1914091971019284497),(931,133603213631638),(983,64078972100324597892792456),(984,8781492448984833335435),(985,11142342353119804121105),(986,1504264404458881094),(987,9150233644884560453681),(988,122608097370287),(989,3383655),(990,1116998272919207993),(991,3383583),(992,2629919),(993,69520318997255801788555286),(994,1117019159009239136),(995,122060220260487),(997,136355549216880),(999,2941215),(1000,2398328957551734112270),(1001,15973335193),(1004,3383599),(1006,4169401060402902851606),(1007,36574286156372784414244886),(1008,869297544366366874),(1009,3481959),(1010,34155733486824979280683033),(1011,12282380438),(1013,3547423),(1014,102816082608270),(1015,37480722248663320767070242),(1016,11142297321521979711530),(1017,999917328266371207),(1018,9335147008512400974026),(1019,1441214007528063023),(1020,6936818045460759527558),(1021,8855301932278463569979),(1023,999917328065044615),(1024,15200662114419358572592),(1025,1094477525801844870),(1027,999917328803635350),(1029,1734183115005848895502),(1031,6308998163283954548750),(1032,8892402596457726746766),(1033,1288059732078305294),(1034,139104395796656),(1035,139104396050640),(1036,131947905556510),(1037,999917328266616967),(1038,1139543212849643722),(1040,2398346971950243561486),(1043,3514721),(1044,4169401060404111015983),(1046,3481935),(1047,8855256894083166642233),(1048,1508736113819459598),(1049,157786428899408),(1052,1288059733152096281),(1053,1071984816164257958),(1054,8781690611216795689130),(1055,16309215430),(1058,2398324453952576495638),(1059,138555110080632),(1060,1292563332980850710),(1061,2066283060076048801814),(1062,1292580927314640918),(1064,18438295717155610424459286),(1066,3547439),(1068,16980353224),(1069,1116992769656283190),(1070,1117010367546662966),(1071,136353804632118),(1072,3514655),(1073,1116998272918749241),(1074,1585399022444314678),(1075,16711614631),(1076,1139516821147631770),(1077,16712106041),(1078,8855473083357954695207),(1080,122060220317843),(1081,1071959527463968934),(1083,4169256925422543880209),(1084,133606502359210),(1085,2398346971951317434382),(1086,3383631),(1088,9298280537558256320614),(1090,2744607),(1091,2066283060076048801817),(1092,1040432130981970062),(1096,13208413754460270542886),(1097,2398328957551734079502),(1098,1589895470011703334),(1099,3800281511003024515097),(1100,1771099121151404851214),(1101,594272881453273220781851115656),(1102,1116998270905163831),(1104,842274297670213779),(1105,3481969),(1106,8929224051753341321418),(1107,1094478076094898315),(1109,6973162020228349214734),(1111,8781474434036232667286),(1113,1004403333963006102),(1115,2398346971951317467150),(1116,8781474434036232544391),(1123,1139532765609935048),(1124,999917328333758611),(1125,2398346976349900914710),(1126,122060555894859),(1128,999920077649698963),(1130,1103514963975757970),(1132,1121528814205984944),(1133,1139544860908855483),(1134,3800277003555106447382),(1136,1288077325338140697),(1137,133605092835482),(1139,9298280542513911357661),(1141,157232243326993),(1142,16711614569),(1143,2040052),(1144,122059885076619),(1145,824242854582960266),(1147,136355885326525),(1148,12953551008),(1150,1139540462862344379),(1152,1094477526070542490),(1153,4169256927621567135761),(1154,16712106185),(1156,15052993577441145929753),(1157,133605562704022),(1158,139103120760986),(1159,11806956639300933394492),(1160,851278746333962378),(1162,2066283061724846407694),(1163,1441220604597829661),(1164,1504246260704862239),(1168,1288061931101593622),(1170,6604186610205802545166),(1171,102815746965565),(1172,2066283061724846440470),(1173,11437373169657520209951),(1175,102814740201606),(1176,1771099123350428106769),(1177,1657386792527921249),(1178,1094477526070411403),(1181,12282175623),(1183,1139516821147484313),(1184,1139531665628430507),(1185,1974494),(1190,1288077325875011610),(1191,13208413754460270772294),(1194,122060220809351),(1195,136905573720217),(1196,72544035642981357741228062),(1197,109413756493959),(1198,13577312604388260847663),(1199,193521630584924),(1200,138554706690072),(1201,1949911),(1203,136905507061991),(1205,1892574),(1206,1139547611231781084),(1208,1094477526137757862),(1209,698098628870529038),(1212,8781474434035964100750),(1213,1121518915044114607),(1214,436899746759131150),(1218,360326455177199633),(1219,12322934004627232448586),(1220,139104530301141),(1221,98416425255046),(1224,157232243359761),(1226,11806425149669825175577),(1228,132506654728362),(1230,106115422724249),(1232,1139532765811146906),(1234,133603213631627),(1235,8781442908838840983698),(1236,297139463225707137219013705794),(1240,16309256407),(1243,16980582613),(1247,1040453574142902407),(1249,100957333674372041076719688),(1251,9335137990867450216649),(1255,100615582793866),(1257,1094478076094898330),(1258,16175087821),(1259,8929066404872709161106),(1261,500916249596007452038377671161135122415682),(1263,139104395952245),(1265,1974487),(1269,1585335794821365789),(1270,122060556165259),(1271,120960373448843),(1275,1139516821147566234),(1279,175934276116540),(1280,3579082725447916797974),(1282,138554573168861),(1284,12212194982943049449538),(1285,826974172487537723501651214402),(1287,1094496770006950035),(1288,1121502422637977753),(1291,8929061901822569136274),(1292,9335119975917305544858),(1294,1040453574143172743),(1295,1121502421899804825),(1302,16711999641),(1303,1089974476467519658),(1304,1892567),(1306,76473598085223930349969590),(1315,116009685147786),(1319,1121480429922320529),(1321,102816284008602),(1331,1071953480082661511),(1332,103366643802266),(1335,106114684551321),(1338,127005405601962),(1343,1139532765609918618),(1346,114912589840528),(1347,1139547061072363632),(1348,6899906535768877908119),(1350,133605831139506),(1352,8966135551548611543186),(1354,1040432681274695830),(1355,11142297321521979711502),(1360,1346631267655188514),(1362,14430126230),(1363,134706416558269),(1364,1017935575335125146),(1366,4169256927622641041422),(1367,31133049948863736691679246),(1369,9335146998065966678170),(1374,508945242880426001),(1375,6862837375893399617562),(1376,9664061455),(1377,1504258906229702670),(1379,1657386792259026961),(1380,1035927976296177703),(1382,1080966175620202523),(1384,16912957536),(1385,3209985700644520189966),(1386,127006546550959),(1387,1504264404458881038),(1390,105557411618831),(1394,1139547061408858300),(1395,96768768688294),(1396,824256600088977543),(1397,1085464278964977830),(1398,106394770402078996147478615),(1399,999910180568653971),(1402,1035945574924869696),(1404,130854300278954),(1409,139104396050608),(1413,1139547611231781052),(1417,8191322758107861549202),(1418,4169450602748791193647),(1419,96218677125255),(1420,13208332681419566800943),(1425,122060555919499),(1426,13577348635934797389872),(1428,1139516821147680944),(1429,9335115473417257050290),(1432,1139547607875936432),(1439,16644751512),(1441,1049465171914449106),(1443,1818799),(1449,15503081502),(1450,130857521504398),(1452,127557711626392),(1453,6936818041062713122950),(1454,1080963972637270070),(1459,1135033558256771143),(1460,101167351849095),(1463,9298276032309361516649),(1465,16711753912),(1466,1071986468854382766),(1469,819740354534367366),(1472,842261651407437968),(1474,8892402627797902033067),(1475,138554908754131),(1478,111063225196653),(1479,103366643810479),(1482,999920077112828061),(1483,1085463728873414798),(1484,136903426408632),(1488,1094477526137757831),(1489,9335169510015715664027),(1502,1040432681274720431),(1507,968375087236694151),(1510,8781492448984833540251),(1511,100617059246230),(1514,139104396001450),(1517,130857722790027),(1518,1139516821147631786),(1520,69518842685763405895426071),(1523,9150620988537844391975),(1525,16309215382),(1528,1504242962169978911),(1531,411077715929231053555777641851216659103750),(1533,6442835983),(1535,1441214007528095791),(1542,216198623187427350),(1543,157233317142550),(1549,122601989398551),(1554,122408351372412926619615298),(1555,139100771704989),(1556,91284893901607603404111910),(1559,1040432681274515591),(1560,837770698042949747),(1569,193528878342224),(1570,16175055023),(1572,106114617417881),(1578,1139547611097522352),(1582,16712081561),(1584,1504317181419773966),(1592,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c2bc84870d1d 0xe9c39380750ec6 0x1dfc0768c0c8463 0xdfc22e81970df2) (w 0x87c1188285028e 0x1c03a87630e4e 0x258c206877e828f 0x51e0a387a309ae)) (q (w 0x1eac10a8c550f39 0x1024039811d0336 0x1dfc02a80911096 0x1dc4387845d0df2) (w 0x1cf414687270f2a 0x1d43b186c1028e 0x1eac5ca813080e7 0x9c446c8b03095a))) (q (q (w 0x65c0cd879d0926 0x221c37c4131887e 0x1be43df88388463 0x4c410a83070bd6) (w 0x1d8c14687270462 0x1c03987a900ea 0x1ea40f381470e7a 0x16ba039c6c100fe)) (q (w 0x5141bd84150832 0x1e543b883a712ba 0x1c9c03a8763043e 0x1e8c4ca85f11146) (w 0x51c39e828d00e6 0x1ea40f38007055e 0x1d8c360872700fe 0x622039c78b00ea)))) (q (q (q (w 0xe9c071843f0892 0x1e2c3ca87710e1e 0x1d8c10f80730042 0x2b5a03fc72700ea) (w 0x38c30c843f119a 0x12409e8091075e 0x1dc4387807f0dba 0x1cc010878b0f2a)) (q (w 0x1c9c03a8763043e 0x135c3e9807280eb 0x25f2039c0750f46 0x10f421b8361087e) (w 0x18bc621843480eb 0x5d430a87bf06c2 0x26a203fc075024e 0x1be2071c34f0a62))) (q (q (w 0x4c65a3807380e6 0x294a0a2c3770fdd 0xbc29441479316 0x6262158560805f) (w 0x1cf20f3c2a504fd 0x1cc063845d04ca 0xfc4003868c8463 0x94e22e877e8483)) (q (w 0x1cc0ed82418482 0x1cc1d380b884b7 0x9844cc87a284c3 0x2be4039426180e6) (w 0x13cc3d142658aca 0x19644c3853d01d2 0x130c13587a906c2 0x1e74234840b065e))))) (q (q (q (q (w 0x1684416826504c2 0x1594039823102e6 0x904129825b0f16 0xae452987508483) (w 0x1cf42bb8275047a 0x8c40bb80c70b3e 0x83c105807b032e 0x904093856500e6)) (q (w 0xad428e87a884a7 0x76c2f58751000e 0x5dc13387bf0e7a 0x904039807b040e) (w 0xae426c87a8840f 0x1cf43a88007056a 0x81c03980c7015e 0x5ec537876304a6))) (q (q (w 0x158a063c2310482 0x84403d89150572 0xa8439e81bb15f2 0x1cc06382850462) (w 0x31e35182410aca 0x4b43a887b900e5 0x4e40bb42078482 0x294c03d820b047a)) (q (w 0x3ec09cc0af03b6 0x12f400688a10e7a 0x159403987b1024e 0x4b43a8845d0efe) (w 0x31c36e82070482 0x101450440c78d46 0x16c1b8820786ca 0x20b4317839508c2)))) (q (q (q (w 0x20447585a10f7e 0x8c43bf85db0812 0x1dc4063809f08ba 0x31e3c582410f2a) (w 0x1184027837d040d 0x20b431780a3072a 0x23ac2d087bf0b12 0x1a8a027c3a90102)) (q (w 0x1dfc204804f0456 0x1e543b8845d0462 0x8543c5824100e6 0x2e12027c11b018e) (w 0x15940538999092e 0x13c37c4073845a 0xbb45c7404f8262 0x270c00083648147))) (q (q (w 0x282c2fb860b066a 0x104c22389db0b46 0x228c4138461082e 0x17ac2f885f310fa) (w 0x13245de4001874e 0x13840e0820a814f 0x2e2063c1db0366 0x1a541d588eb110a)) (q (w 0x2da4073800d0126 0x92c37580c7152a 0x26643b081b30fda 0x76c053802503b6) (w 0x2b1c24381f4814f 0x7140e481708173 0x29c13d81b307da 0xd4a053c0250e32)))))) (q (q (q (q (q (w 0x2a3402740c7841a 0x196c31781cc8237 0x5c604086908263 0x236a0e4c0810d49) (w 0x28a0e6c4290a16 0x18641cb40a38452 0x14bc28484c083eb 0x30a103c8fd0aba)) (q (w 0xbb447c8b31046a 0x23e45c082c88187 0x836598823505da 0x1cd434d807d0f11) (w 0x8c613c871f0f0e 0x134403b816f0305 0x95c162800b019a 0x23e45988235041a))) (q (q (w 0x12c06188fd145e 0x23f2025c2ed004a 0x1de01288db146a 0x1f4a025c04b167d) (w 0xc9a061c04b0146 0xef4287852306be 0x30c10384a709a2 0xb1c0e681c3038a)) (q (w 0x6045948025145e 0x12c17682a70622 0x1684416891882df 0x1bc20c1c27902ea) (w 0xca45608183080e 0x940e3801102de 0xc440c081c5024e 0xa9c59480a305da)))) (q (q (q (w 0x6dc203416f8096 0x73c26e8ac10462 0x71c00881c502de 0x2ca410a80a3004a) (w 0xbb415383110302 0x135c06181270096 0x1f6409840c38186 0x2b04050416f8f66)) (q (w 0x4c20c1c69101f6 0x1a2c37b86f10132 0x60a04cc9f7039e 0x73c0e3802502de) (w 0x2b41bc413193ee 0x71c01281310e76 0x24c2056c9f7039e 0x2b439a869b01f6))) (q (q (w 0x8540e380250132 0x30c11b89f7039e 0xa9c59483110302 0x4417680a30096) (w 0x1454027404b804a 0xf0423185050133 0x1f61d5807c8147 0x1684451882d0171)) (q (w 0xeac08a80e702ee 0x85403d81d90f4a 0x2b637d80930d4a 0x1e941d58b8d0c75) (w 0x8a411686a50eca 0x82c0498067042a 0x2e616582d10426 0x1e02061c84911d5))))) (q (q (q (q (w 0x8f406180fb11c6 0x65c39f86fb059e 0x1ec4352820f00ce 0x137c05c89010372) (w 0x8a40d38ae680cf 0x2543db87a48173 0x45610a820915d6 0xae573802b015d)) (q (w 0x1c940738beb0f01 0x2c5c3df81c902ee 0xac10a83050bd6 0xb2c39f86fb05a2) (w 0x200c05c87651202 0x1fb2015c2cf00ce 0x131432a40678362 0x25435283ab0c76))) (q (q (w 0xdd408a87a500ce 0x95c01281b10eca 0x24015846905a2 0x8ac09c406794d2) (w 0x1bec04b878101f6 0x137c2ac844b03a6 0xac23488470caa 0x19c006824b0e7e)) (q (w 0xac234833b14d2 0x2a5412b402b94a6 0xb3c04b8119005e 0xfb426f8af903a6) (w 0x29d411581a9038a 0x199a033c1db0056 0x7141f68067015a 0xac0e98a750352)))) (q (q (q (w 0xb040c9402b83b6 0x57c1f540678056 0x1e9411487650cfe 0xb045c7812700ce) (w 0x25435286fb0056 0xac03180d7001a 0x8a40a8876480cf 0x1bec08c89a7042a)) (q (w 0xac09384df00f6 0x76c03382c705a2 0x19c04a892e80cf 0x13a033c02b00c6) (w 0x2d5429e40ad833e 0x842b2802d055a 0x102c20687650d6a 0x2e622e87590eb6))) (q (q (w 0x20f208ac22f143d 0xa8402341318aca 0xea441988ea808f 0x54643c804e8273) (w 0x13a0afc3d1009d 0x119c027416f8a26 0x64e27e85268307 0x13a0cfc803009d)) (q (w 0x141c02741b98a1a 0x71627e82568387 0x13a0e6c51f009d 0x93402741d987ae) (w 0x826128804e840f 0x2352106c8e3009d 0x13f4234421389fa 0x8de49a804e845f))))))) (q (q (q (q (q (q (w 0x13a120c96d009d 0x13f4473424d9312 0x94e41f804e84a3 0x13a12bc4fd1149) (w 0x13f4265425b8fea 0x996507804e84c3 0x285a133ca91009d 0x2acc027427189fa)) (q (w 0xa4627e89d684f7 0x13a152c4fd154d 0x2e8402741ef83de 0xaae4b8804e854f) (w 0x2b92156cb0b009d 0x1b402742bd89fa 0xb065f5804e80db 0x13a162c4fd06b9))) (q (q (w 0x195c02740dd81ba 0xb5627e8a2e85a7 0x17fa07fc0ff009d 0x13f40b442e989fa) (w 0xbee3a3804e82d3 0x1a320a6c4fd0299 0x364027430989fa 0xc46453804e81b3)) (q (w 0x2e1a18ac901009d 0x274c027431f89fa 0xc8e1a2804e8643 0x258212cc4fd04b1) (w 0xe94027433789fa 0xd0e27e83e4867f 0x13a1a2c4fd0a35 0x259c02743499362)))) (q (q (q (w 0xd4e1fc804e8697 0x13a024c4fd0091 0x1a7c027404d809a 0xb6016804e86bb) (w 0x13a0c7c18f009d 0x242c027435f934a 0x196032804e86ef 0x1da08bc4fd022d)) (q (w 0x2e4027407789fa 0x2e63fd874e809f 0xde60ed8291031d 0x13a21bdc84902f1) (w 0x9821a6c4ed069a 0x114412b437d88ba 0x1b2212bc32506ce 0x34c1604325851e))) (q (q (w 0x99e13383818236 0x11740f788f10019 0x46c104838382be 0x8d40c2411b84ce) (w 0x205c43240b5816a 0x1efc31785410e82 0x1cb437386cb1242 0x34400688f106ba)) (q (w 0x39c0f78349087e 0x60c0ae8b4306ee 0x46e0af845d0236 0x23404385731211) (w 0x20b41c98399073a 0x11540d6415d8b42 0x63c39689210d96 0x1cdc0ae8c0f0e2a))))) (q (q (q (q (w 0xca41a487310e02 0x2f41b0825301ce 0x3437381030d62 0xddc08d820d06d6) (w 0x46e39a81ef08ba 0x57608d800710bd 0x21ca030c061014d 0xb743b3418f8aca)) (q (w 0x7a40eb420985ce 0x1fc442a824684a7 0x19943d642dd8912 0x824173874286ef) (w 0xb9e11e88688413 0x24821c2c8631255 0xe1e07d85e90f82 0x2b241c5c28d110d))) (q (q (w 0x1cd435d875b0de2 0xe5622e8b468723 0xe963b480fb0635 0xc6a0b7c8f702dd) (w 0x117403943b388ba 0x2fc441886b6876b 0xed438d80210122 0xe8a1dbc319062e)) (q (w 0xc1c28e821505a2 0x277c19243bb851e 0x205424382d108ae 0xc9626684f70746) (w 0xede37683b71285 0xe6c24383c30d2d 0xe641c984750102 0xc6c311882d0fc6)))) (q (q (q (w 0xc7418c831701f6 0xef61db876d0ed2 0x205c3a285410ee9 0x1ec1cd84870fda) (w 0xe4c23d8475032e 0x188c41687e30732 0xf0e18e8319062e 0xef626b83bd0dd9)) (q (w 0xef61de845d1889 0x1bb21e6c0070ee5 0xc6418b83d197e2 0xc7423d864b0c2e) (w 0xef438d819b062e 0xf421dbc3b70eda 0x17921dec64b0c2e 0x1db41de831d062e))) (q (q (w 0xef618c831709ba 0x8437680550061 0xf4638d8319062e 0x1c6c1e883bd0acd) (w 0xef44b143d184d2 0x1bb21dec71b07a2 0x1ed43b543d1874a 0xf5a1f1c82d07af)) (q (w 0x253c32583d78c2e 0xc6418b80070ee6 0xedc3b7876d063a 0x11745a383bc87cb) (w 0xc6418b83d687d7 0xf421ebc3b70ede 0x1ec1cc86130c42 0xf941de83190fda)))))) (q (q (q (q (q (w 0x192c23d819707d6 0x1db418b831d07ae 0xe941f18622863b 0x1dbc18c83170dda) (w 0xc7618e8a31076e 0x1adc3b980e703cd 0x1884206840b0636 0xc6418b87b50c26)) (q (w 0x81c3b4831d0e62 0xe963b5831d0e62 0xe943b5840b0799 0x1b421d2c76f0ed2) (w 0xd7437687451242 0xffc00680e706be 0x1cc4356815f08ba 0x7bc1d243b7863a))) (q (q (w 0x1fac1db83a4877b 0xc643b587b50c32 0xe961de83170ede 0x19640488b970e35) (w 0x49c03181d50d2e 0x1bb41d28319062e 0xdac10641d58ed6 0x4a036c06d03aa)) (q (w 0x1b421f8b2313de 0x4e0af845d0016 0x1b6006810d0581 0x1ab4009831d0e62) (w 0xe92009c31d0e62 0x8b44bd41d59286 0xc21dbc31d0e62 0x1c6c01086b701da)))) (q (q (q (w 0xedc1dec319062e 0x1da437683a503aa 0x102c3b441d58026 0x1dca009c76b0026) (w 0xc6a009c01303aa 0x7563b6845d0786 0x1ed430986210765 0xc6418b81d50ede)) (q (w 0x76c45941d58ed6 0xc7439885430e8a 0x7560ea80e70026 0x1bb422e83bd0ed1) (w 0x320eac1d50637 0xcec01783a58dca 0x150c3a280310e36 0x1bb418c831701ce))) (q (q (w 0x4c117831d0e62 0x7c410f876e8767 0x2fc430c8943076f 0xc5c5a3871b0122) (w 0x943ab86ed0632 0xecc0ea831d0e62 0x1dbc408869683ab 0xe643da83a900f6)) (q (w 0xe4e18c83170726 0x17d432c83330609 0x82c30c807b042a 0x6cc0ed83930fda) (w 0x1d5c3768319062e 0x75426e876b004a 0x1cc400985430e8a 0x39c1db4013863a))))) (q (q (q (q (w 0xc4048865f0c32 0x4c38d831b17e2 0xc6418b86ed03aa 0xc7439880250eae) (w 0x6c419d83a48027 0x1c35683088063 0xcec0d88031001a 0xc220eac473045e)) (q (w 0x1bc218bc395000e 0x254197819d12e6 0x5941d382790eee 0x13141b0807b042a) (w 0x9bc4b187ed0416 0x75418b81db04d6 0x8bc27184df0676 0x12c3ad416588e6))) (q (q (w 0x8ac074419d8f1e 0x4be09784f881d3 0x7560b987c10605 0xc6626f81db115d) (w 0x249a00bc0170e9d 0x9f414083050156 0x1f443df82850bd6 0x82c03d821502ea)) (q (w 0x7dc05381db0fda 0x1ca2055c4df0366 0x264424185a1090e 0x2ac55f86270652) (w 0x7dc2a180a70366 0x1efc40040a789be 0x189c11389910756 0x9400380510b36)))) (q (q (q (w 0xc6401780968367 0xcec0d980310fda 0x150c00b80a7045e 0xe92053c1db06ea) (w 0xcec01880a70b1e 0x150c0b28016814f 0xe6c30a401780be 0x69410884f900f6)) (q (w 0x189c040865882cb 0x59400f8233065e 0x20742668361072a 0x29c0b4805f002e) (w 0x197a02fc4df045e 0x2ac18b40a7876a 0x40c198405f80be 0xcc20b2c3d3154a))) (q (q (w 0xcd450541b38a7e 0x16ac2d08607105a 0xe9c20c84151026 0xdb40d988810f1e) (w 0x1bf4239879907e2 0x6ce00983370a7e 0x6cc19384990661 0x41c24181c70122)) (q (w 0x291c37e8741005e 0xcf450e89bf0792 0x1174006800f12aa 0x3e29f84dd02d2) (w 0x27b44a18a05097d 0x117400781df06d6 0x1e3a007c4dd02d2 0x1bf452981c70fca)))))))) (q (q (q (q (q (q (q (w 0x40c4c58673066e 0x2a9421f874104a2 0x112c1e986ad02ca 0x3c004800b027e) (w 0xcda007c53f02d2 0x5963c786fd0342 0x1bf4048880f0521 0x686073853f02d2)) (q (w 0x684225810302c9 0x8740e3819b0ce6 0x3c3d08169045e 0x80a0b2c53f0e82) (w 0x73c3c7843f08b2 0xc9c1b38aa90872 0x1bf404884010672 0x2a941e4867308ba))) (q (q (w 0x8bc10e81c70336 0x1d0400787a102d2 0x2a941e9800d0a7e 0x1f1c013416582ca) (w 0x964353838f0802 0x73c10a82210982 0x16842e282030402 0x66c117845d02ea)) (q (w 0x9e29f800f0f42 0x10041e48339064d 0x19cc22e802707fe 0x8bc10e81c70122) (w 0x1962013c169001e 0xd8421983fd0652 0x244093845d004e 0x3c117821d038e)))) (q (q (q (w 0x9e29f81690dfa 0x212c24382ff16dd 0x167c280867108ee 0x9c073817906f6) (w 0x4fc00686fd0122 0x71c0cd8165024e 0x8bc0b48673043a 0x14fc3a0800f0f42)) (q (w 0x504148402793c6 0x5a4013800b03be 0xdac4a18368804f 0xa84198416583be) (w 0x434200895b07d2 0x14fc22e8165001a 0x1ab40b4800f045e 0xc4c3e84165804e))) (q (q (w 0xc9c048828513aa 0x10041e481c712b6 0x43440d895500be 0x49c0a0800d0dfa) (w 0x94356876702ca 0x1174007822f004e 0x20e2007c53f02d2 0x109c1ff402789ce)) (q (w 0x150c2bf81c680bf 0xce40064165872a 0x156c17487210802 0x159c02f84a90896) (w 0xd9c0b2800f08ba 0x2b0405a80ee80bf 0x8ba05ac07900f6 0x1fb4006826f036a))))) (q (q (q (q (w 0xc9c1e488c681df 0x1fcc01e80b48343 0x9840d08ac1100e 0x1ec46480ef038e) (w 0x3c0b2805f0436 0x17c464800d08ba 0x7ea01ec45d02ca 0x106c312405f8122)) (q (w 0x166c00681030c6e 0x12dc16740ef800e 0x3409f88c901a6 0xf422e80ef12c6) (w 0x9d417386c281df 0x24437b86f50336 0x118431c88550bb2 0x10fc5fd80b50736))) (q (q (w 0x73c25b821b0872 0x8c00480e70522 0xbc0e38421020e 0x135c01e80ef021a) (w 0x3c22e826109ba 0x6ce2148b128343 0xd6c0e0853d00bd 0x2d40c283b90162)) (q (w 0x1e4560807b17f6 0x68409e81b300ee 0x3c22e84d704c2 0x41c011810d0012) (w 0xf4077802f038e 0x13441b382c48047 0x8e0118962805f 0x166c31b841b0e91)))) (q (q (q (w 0x3bc0838023000e 0xb12011c543007a 0x5044f6803d9432 0x8c1b5816503be) (w 0x159a011c00f08ba 0x20ec29e405f896e 0x15943dc81db10ce 0x2c6010800700ef)) (q (w 0x121205ac1ed0ef5 0x3cc19481830352 0x15943c48abd09e2 0x26442d0882d0102) (w 0x31843c340ef8d36 0x204077807302fe 0x1a6c4c885a1105a 0x1c0968ad10c4a))) (q (q (w 0x7c37887490daa 0x1e7a039c02108ba 0x102c0a940818816 0x3ce30c87eb01df) (w 0x7220a9cac30101 0x7c07981530816 0x7c2db827908ba 0x60c085416588ba)) (q (w 0x1cc010845d02ca 0x59622e83088217 0xed40a9410b8216 0x1a940e483a901e6) (w 0x8422e801f0df6 0x7c205810b00e6 0x1ce003807308ba 0x3ce22e8007167d)))))) (q (q (q (q (q (w 0x60408a407380e6 0x1a3c0df837e8217 0x117443841158546 0x1c920c2c10302a7) (w 0xfc417841a186e6 0x5040ef8a888367 0x1ac3c441b5853a 0x11740da835f000e)) (q (w 0x7520dac019021a 0xd7414b80b9159a 0x1d8437b80070f4a 0xa1409381d48173) (w 0xc44155823705a2 0x1bdc00c80e70172 0x42435f80250ec2 0x27b40ef803c8173))) (q (q (w 0x19cc14e814106d6 0x2e44b581b4807b 0x6600c845d007a 0xd9c1f340b98582) (w 0xa7422e803d0b4e 0xfa45d141098172 0x42410d84391222 0xffc1e4803d0b4e)) (q (w 0x117400c8673053a 0x206c42c41098172 0xf42d386730212 0x42605c829d08ba) (w 0xa0c22e80330801 0xf428880190212 0xa7200cc45d0172 0x2b43be4033827e)))) (q (q (q (w 0x34400387a50616 0x1f2a019c033027e 0xc341608103000e 0x12e4167403d800e) (w 0xf4004819f0132 0x2c01981d9087a 0x26601082f0807b 0x67c019845d14a6)) (q (w 0x2e601e80090016 0xc32084c32b00e5 0xf422e80b9000e 0x2e622e830c807b) (w 0xa720dac40d0d7d 0x85403d81c7015e 0xf41838ad3181e 0x17ac2eb886101f6))) (q (q (w 0x1df437b892b0b9e 0x42c14d41bf88ba 0x6fc3b081b50042 0x1e2449585d710c2) (w 0x11743be86f701f6 0x8f405c886b0217 0x1cec2d3829c836b 0x24005803d036a)) (q (w 0x6fe14e803c836b 0x2c004898b07fd 0x1e920e0c1b501b6 0x55c20586bf149e) (w 0x55e39d82d505a2 0x55c15f84b10ab9 0x1d843c4843d047a 0x71c30086a10ce6))))) (q (q (q (q (w 0x19cc0258789168e 0x10fc1b081c10efa 0x6fc468824b087a 0x3344c580db036a) (w 0xf4019800b0012 0x10f402f82ce819b 0x6ca0abc0cd0066 0x1df420587a5019e)) (q (w 0x24341e7832707a6 0x19cc0ab87890066 0x117404c4157807a 0x3340198a5302ae) (w 0xcc02f843c8133 0xc3c3b0405f81b6 0x28414281fd042a 0x131c02a810b0d7e))) (q (q (w 0x1cec05c80210dee 0x8f4004800b0ff2 0xcc0e382cb039e 0x17e01982cb00be) (w 0x24005898b1549 0x17a0d9c0db02af 0xb2401981b314d2 0x84037405f8066)) (q (w 0xa943c484370896 0x17c01e809914a6 0x9c39d406f8066 0x71c01087e70d7e) (w 0x4444b5879a804f 0xd8406786bf01da 0x9c12b8439064e 0x1bdc52981c70efa)))) (q (q (q (w 0xbb415281930ec2 0xf401986730132 0xf4c06a805f05a2 0x1c82013c06f079e) (w 0x19cc017855516e6 0x10dc05c810b050a 0x169c15f82a50e76 0x9c11e80db019a)) (q (w 0xcc005800900be 0x2e01e829d007a 0x9e28e87c10e49 0x12017c33f0acd) (w 0x4c2b940058026 0xf600989da8067 0x180a02fc0130bf5 0x4c2b4406f8026))) (q (q (w 0x2e60098c248133 0x1242066c01317ed 0x4c63840db8026 0x44600981328217) (w 0x2422052c0130149 0x4c00e41338026 0x64e00983ae803b 0x38a020c0130081)) (q (w 0x4c04e40e38026 0x60098000813b 0x32009c13d0629 0x2c1c141b38016) (w 0x1860128060836b 0x2322071c46d01c5 0x117403241bf88ba 0x39607680e480cb))))))) (q (q (q (q (q (q (w 0x3b607d884d1299 0x1cec39a80370d21 0x70662e821c806f 0x1e3c22e80b108a5) (w 0x10da0f6c45d06ee 0x7b44a141fd82be 0x1d9c10383ad0f4e 0x1322105c755004a)) (q (w 0x82c0e3822783b6 0x159a105c6fd0eaa 0xd1c009423783da 0x9fc0cb80e705f2) (w 0x94103820b0556 0x9fa125c2af038e 0x94610382a70646 0x92e157824b0416))) (q (q (w 0x17ac1828215015d 0x340b980630f7e 0xb4418a81a3024e 0x9fc12880e703b6) (w 0x943b38207054e 0x1bf4157820b0496 0x68e07d81ca80c7 0x8da105c7830dfa)) (q (w 0x186404e81c709be 0x1e6437e83551586 0x1e0c1d4809f0e26 0x82c3a080250ece) (w 0x27e04c856c813b 0x2f6a105c3a700fd 0xd3c24741dd83ba 0x17ac182830704be)))) (q (q (q (w 0x92e07388aa846f 0x134a12bc5650741 0x40c0564259822a 0x40e0e282cc815b) (w 0x986002860d06c9 0x249201ec03d12bd 0x9140648b2b0bbe 0x58c5ac82850376)) (q (w 0x115435580550946 0x1aec2a982a510b2 0x96435886b9039a 0x2e62064c45d167e) (w 0x15f20b1c1eb0f72 0x122c08b81c501ae 0x58c0e38091075a 0x12c35a86ff05e2))) (q (q (w 0x3243558055000e 0x2cfc0e6852504b2 0x23bc35d845d08a6 0xcda064c45d167e) (w 0x2cfa064c0c90a8e 0x35e079845d022a 0x1a1c178839b04ad 0x1aec09c87dd08c2)) (q (w 0x71c60787bf0c5e 0x35c02a80f300ee 0x4e622e8b3f0d56 0x117c561834b0169) (w 0x2442d0882d0272 0x15403b81c7181e 0x1ae42b280f301ae 0x117459f86ab0d76))))) (q (q (q (q (w 0x45400f40c98192 0x2cfc064840d0022 0x26540e340d788ba 0x1bfc2f581630f12) (w 0x67439a87bf0a4a 0x14fc08a80e50f1e 0x1ddc47786f1000e 0x32422e8b3f01ae)) (q (w 0x6762b2834a8273 0xe440a582a911d9 0x167c338819d016a 0x1cd403b80e5038e) (w 0x2cfc37880f3022a 0x35c3bb81390192 0x8f4051407788ba 0x28e0cd8b1904ea))) (q (q (w 0x2ba05ac4550da9 0x68411d40c98456 0x4168890e81af 0xc340938c2f16b6) (w 0x29c05582271166 0x1bbc3ac87770da6 0x76c00887810ef2 0xc2429f8377184e)) (q (w 0x29e03b802108ba 0x39c5ad82151155 0x4c40938c2f00f6 0x2ac11388891166) (w 0x1dc01081db00c2 0x4fc0a0805680c3 0x15e033802b0fda 0x1efc2f5886302cd)))) (q (q (q (w 0x18442f80ab8342 0x117418480770042 0x15c20586f10eb6 0x8422e8309014e) (w 0x3a40b8405780ee 0x1860ed817701ae 0x15e03b8a2d00ad 0x4403087c102cd)) (q (w 0xbd45e7406188ba 0xa8461840a780ee 0x29c00840e580ee 0x69407240a788ba) (w 0x22e404b87ec81cb 0x3940ed8031179e 0x39619d80770aca 0x1d3439681a30d25))) (q (q (w 0x74c08c829081d3 0x3ce0ed826f0862 0x29c072822f01d2 0x1dc010822f0676) (w 0x3ca053c0570a86 0x843a480e581ca 0x29c117854300ee 0x6ec1e240a780ae)) (q (w 0x294c238837901a6 0x63c5e680950062 0x15940ed80e1015e 0x2be119833b00ee) (w 0x8402b822f02ca 0x51a074c0a700ee 0xc45e784310b1e 0x5c19d807704de)))))) (q (q (q (q (q (w 0xc611780770042 0x9bc218840b0055 0x8bc03b80210b66 0x29c07480310022) (w 0x1cd2015c45d00ae 0xac3ad87490156 0x8422e80310022 0x3a4053805700ee)) (q (w 0x3840e0402b8a86 0xac003822f00ee 0xc602b80770042 0x2c006822b14cd) (w 0x1c01540a78aca 0x8744db81628157 0x8401580310156 0xae02b822f00ee))) (q (q (w 0x2bc0724031829a 0x8bc03b80210062 0x1ee420340ab80ae 0x256437886ef090e) (w 0x9bc1358361098a 0x117401580ab0062 0x15c11780770042 0xc608480768057)) (q (w 0x312403b40578056 0x2ac56a80568157 0x2ae03b80210056 0x15a057c32b00ed) (w 0x1dc010802b1892 0x9405780f280af 0x15c03b8021045e 0x1b52015c02b0156)))) (q (q (q (w 0x15e39a8863070e 0x4ba023c04700ed 0x9342b280ab8466 0x39622a855a81c3) (w 0xac22e818305b5 0x3a603b80210352 0x8411586c50019 0x72c35240f380ee)) (q (w 0x16dc20581098f3e 0x240c15a8984822b 0x1e1c34d8789065e 0x4543ad87490de2) (w 0x39c08080f304f2 0x845e7893b008e 0x3a422e801f00ee 0x5540ad811e808f))) (q (q (w 0x96c04b843b0052 0xe8c0ee8a8516aa 0x13340bf88151606 0x842b2822d047e) (w 0xac039845500ee 0x1ce07d815c8053 0x117400f802b022a 0x7c2db804701d2)) (q (w 0x1cc43b40f388ba 0x1bc4431869b0f12 0xac01480f30eb6 0xa6023845d003e) (w 0x8401584cd01c1 0x3bc00f40e180ee 0x16dc31c87eb08ba 0x10ea077c45d003e))))) (q (q (q (q (w 0x76425884af01b2 0x34405440d98056 0x76403b843b0196 0x14cc4af843f0056) (w 0x3bc22e801f00e6 0x83c2db807b0056 0x10fc2b080d915f2 0x7c2b280ef12be)) (q (w 0x3407080a708ba 0xa425e822b0d8a 0x11c17980770042 0x1d2402b86f08153) (w 0x7c015804f0152 0x492027c04708ba 0x122c03d82110376 0x10c010822b0aca))) (q (q (w 0x10e1b0807702f6 0xac2aa84ad01fd 0x16dc039804280af 0x384053845d003e) (w 0x4dc06f81d90876 0xac11586c5001a 0x1dc0108029097a 0x10e027804708aa)) (q (w 0x21f418081f90731 0x1cc19787df0bea 0x218c3e286750cda 0x1bc43c3878d0e6a) (w 0x145c021816d0eb6 0xb441b0805701ca 0x4dc06f816b0876 0x764027845502f6)))) (q (q (q (w 0x12f436280a7001a 0x159401480e10456 0x117400f80770042 0xa6015804701d2) (w 0x117400f840b0949 0xa4568802903da 0x40417d4029800e 0x81c23f8ae9001a)) (q (w 0x10e03b80210056 0x67a023c0670191 0xac06480950126 0x15e2058010809f) (w 0x2172033c45d0086 0x24e014804308ba 0x10c00880670211 0xb44013409588ba))) (q (q (w 0x11c163807b005a 0x76c04a804f0192 0x3a403b80210056 0x10c008809301f6) (w 0x1bea013c45d0052 0x9e014802700ce 0x1cd44318c1b00c1 0x84013875b0de2)) (q (w 0x9e014804300ee 0x9e01380b100ed 0x9a014c3db0e49 0x2bc013402d8062) (w 0x1dc62480208063 0x482016c02d004e 0xcec0dc89ef00a6 0x6f452980970226))))))))) (q (q (q (q (q (q (q (q (w 0x4640c78bcd034e 0x81457c899d0452 0x94015856503b6 0x1dc010802708ba) (w 0x1902010c02d0062 0x197a013c4650066 0x104c037402b8042 0xc60108b46805b)) (q (w 0x13ba019c0211285 0x25aa021c3a7046e 0x8462240478042 0xe742228460809f) (w 0xa4c2ba813280a7 0xc40e3406180a6 0x6205800080cf 0x26431c808d0cf9))) (q (q (w 0x4ac094895f01b6 0x105c085406f8292 0x105c01640779402 0x36c043861506c6) (w 0x1c8c2b6806f00ee 0x147418382e305be 0x1be0108566805b 0x24ca03bc40b0cf5)) (q (w 0x5da043c46d08de 0xb0400f409381ee 0x25e5a38586812b 0x2660108047045e) (w 0x49c096861f0871 0x65c13840a78042 0x4142bf821f0b92 0x5c23581c70012)))) (q (q (q (w 0xe9c20d86b30912 0x26010874f0e9a 0x2439680bb0059 0xe9c02486cd0002) (w 0x1c0c3a5859b0a8e 0x8402380990e9e 0x1a9a004c6250a86 0x240b44017813a)) (q (w 0x13bc0f981448013 0x122414a82fd164a 0x260048050805b 0x1b52028c3bb0235) (w 0x18f204cc0210bce 0x434235409d82c2 0x23424540a98042 0x271c2d6874f000a))) (q (q (w 0x1d24366812b0252 0x179c53f80e706c2 0x49c0af82c1041a 0x1601087550e06) (w 0x14057c40b003d 0x1600487530e92 0x179c2ad81c316e9 0x1b7c54384d708aa)) (q (w 0xb02058c02109c6 0x205413d40a98152 0x11aa064c021121a 0x161a065c021009a) (w 0x2d4068c65d0386 0x13c05880cb0132 0x1e3a04cc12d024e 0x264058c7ad0196))))) (q (q (q (q (w 0x17d44ff82808133 0x261c3428619020a 0x7c00681b10f1a 0x5840fe8265038e) (w 0x1e941b0836b08aa 0x49c3cf80a70dbe 0x29e01082b5025a 0xc40e381610f11)) (q (w 0x1e9a053c0a70196 0x11c04c80a7013a 0x26601080050012 0x25607380fb0129) (w 0xa64365809d9196 0x32411680d0814f 0x2d601084550bce 0x1eb40d6828f0139))) (q (q (w 0x1e344168986813b 0x3ec19783f70c46 0xd843cf87a50e7e 0x1cc26c87348193) (w 0xf0400f80c90816 0x179c05a843903fa 0x264053809d08aa 0x1409682b9056a)) (q (w 0x840048047024e 0x228c413803c800b 0x17c42f98413082e 0x25e201ec3a70a3a) (w 0x26608684df0362 0x640b08395038d 0xe8c19282f2813b 0x752053c4df0466)))) (q (q (q (w 0xe6c22640b590a2 0x32601089c702fe 0x57c02781c70122 0x366010820a8197) (w 0x1ac3a440db8e92 0x15fc0e380210132 0x32c3a780db00f6 0x10d203dc5b302be)) (q (w 0x4bc42c8a8501a2 0x93426b88150036 0xc1200dc021099a 0x6a04cc1350566) (w 0x1efc2f58099042a 0x2402781c702ea 0x1ec02781c70122 0x6e0238009000a))) (q (q (w 0xc40e381610619 0x11c00d807b013a 0x2402380b10012 0x1ee0af80c88037) (w 0x115443180410dbd 0x3ec1f080b5087e 0x140ba807b003e 0x1e7c38887970012)) (q (w 0x6c39f8753008e 0x2ac0e340418042 0x93402080910392 0x10600484cd09ae) (w 0x7c1dd840b0e69 0x243df85eb00a2 0x196032817e80a3 0x1cc0ae801f014e)))))) (q (q (q (q (q (w 0x5d404881c70012 0x14020805102e6 0x3643c640418036 0x10fc1a440518f4a) (w 0x39c160407b92be 0x18e43f581730133 0x2763d2878d00f6 0x2d43a4807b0e9d)) (q (w 0xa3c31782c101ce 0x39c1ff40ab8236 0x27405587bf02e6 0x48a04ec02102be) (w 0x1e3403b8409074e 0x1cfc19780ed07ba 0x11c3cb879f0f4a 0x168441680410036))) (q (q (w 0x140b987bf0c5e 0x1cd443180b480ef 0x1cc03b840b0e92 0x6c002809d003e) (w 0x2d2020c0410012 0x1eb43a0828f012a 0x1400d80410eaa 0x16c13040058012)) (q (w 0x6e561839906de 0x151c56880a90ea5 0x16cc0238009000a 0x6e07c801a8083) (w 0x10600285410081 0xac408380ad0019 0xb04106836b0e92 0x16e2d981270012)))) (q (q (q (w 0x15bc05e81ef0019 0x82417082e506ba 0x142a381d51252 0x2ec39687030e96) (w 0x264020800900b6 0x142a085b30012 0x102c4b1801e800b 0x143ad876509ae)) (q (w 0x36456e80668083 0x143b0800902be 0x1d94020840b003e 0x292002c0050eb6) (w 0x24a004c855016e 0x19440bb4041811a 0x18bc43e86390fd6 0xcb402f405b8042))) (q (q (w 0xd94416860d072e 0x17e0bb848b0b42 0x19a2039c0070009 0x1de1bd8179056e) (w 0x1ea013c191004d 0x1efc3cd808d8c5e 0x24e0488177029e 0x7c048814f0101)) (q (w 0x25415c80070126 0x53a049c5430576 0x254049878717f6 0x24e2a182b90576) (w 0x21b204ac5430129 0x24403b409d80f6 0x18bc2a1809d0153 0x2f9a04ec1730f7e))))) (q (q (q (q (w 0x27400f80a90816 0x9a04ec007038e 0x11dc04580850486 0x2b243e2807704ea) (w 0x2742a187870f12 0x5cc2cf85770ce2 0x71c0128093012a 0x1de00380470062)) (q (w 0x1c03b811b10bd 0x844a180250a86 0x60402287ae80ef 0xf4c1e48585064e) (w 0x6541a280d90b92 0x12243a480490046 0x66c00387530e9e 0x11c3a68031038e))) (q (q (w 0x1acc07d801f01ce 0x1dc012872d01d6 0x57c20140458042 0x6542bf84db0652) (w 0x39c07d801f008a 0x1d3c00387530e92 0x1cb401881c70336 0x11c03b874d004a)) (q (w 0x17402f40458042 0x202c24583df06e2 0x1140ca857f0fba 0x66c3a787490e96) (w 0x943968031038e 0xc602380770e9a 0x84117809702d1 0x3ec00f82c1008b)))) (q (q (q (w 0x94396804701ce 0xc200fc0770062 0xc1244049809e 0x16e42e5827503ae) (w 0xa2c2cf856d0aee 0x212c607880b03c6 0x71c0cd857f181a 0x1d2c00f80450092)) (q (w 0x1cb4023874d0e06 0x1dc0038753004a 0x21c09140038062 0x10141d3895f065e) (w 0x2254133401f8812 0x9424480af00f6 0xc37b8b530dea 0xc400386fa8063))) (q (q (w 0xc5a986f50336 0x532018c0030de2 0x88454b40458006 0x1b6c34486d90106) (w 0x2d1c01881c68093 0x844a18021008a 0x11601084008063 0x10f2027c0210871)) (q (w 0x843ff405d8042 0x1de010890c80bf 0x27b2041c02112a9 0x8446840858042) (w 0x22e01089a0810f 0x23c2049c0211625 0x8457740958042 0x27601082d2812f))))))) (q (q (q (q (q (q (w 0x1aa054c02108d5 0x843e3406b8042 0x2b601087f28157 0x98a057c0211729) (w 0x841f040b18042 0x2ee01083e6816b 0x1d2064c0210685 0x8403f40758042)) (q (w 0x32e010821a80ff 0x7f2017c021005d 0x7dc2c340218042 0x36e0fb823081a3) (w 0x1b9a053c0a7038d 0xe00180250062 0xd2416b84550d8d 0x53420586ef007a))) (q (q (w 0x1bc437986e90dee 0x1437586f50df6 0x532018c5470006 0x15a01ec003000a) (w 0xf437880a700ca 0x1bec37582690062 0x4201ec003000a 0x3444b184631632)) (q (w 0xeec2f587bb007a 0xc426b86eb04d2 0xc00286fb0dea 0x16001800507aa) (w 0x12243fb85f5048d 0x1600380048063 0x1e00180730dd1 0x1201ec40501c5)))) (q (q (q (w 0x13141a64005808e 0x196194804480af 0x131441383510481 0x29e5ff8b150be6) (w 0xab421f84c50c69 0x1bdc05382d101ba 0x1b9a053c6eb0de2 0x16002800300e6)) (q (w 0x1aa003c543000d 0x1ea026c6fb009a 0x29c207406b904e 0x1ba43788b53009a) (w 0x19c003800500e6 0x7c40fa40038006 0xe0198002800b 0x1e82003c0530265))) (q (q (w 0xabc0014017802e 0x14e0ef8002809b 0xa039c1410005 0x4f400140a7827e) (w 0x376175800281a3 0xa06fc2cb0005 0xb2400140e1859a 0x396177800281c7)) (q (w 0xa074c2cf0005 0xbb400140ed840e 0x3ce15f800281df 0xa07bc2c30005) (w 0x26c0014085810a 0x21e04380028137 0xa07cc9f70005 0x25400140ff9652))))) (q (q (q (q (w 0x4065088002812b 0xa082c2ab0005 0x1346144097812e 0x4265ee8002820f) (w 0x44204ec09d0005 0xbec001410b809a 0x44e09d80028223 0xa057c0af0005)) (q (w 0xb540014115862a 0x47e3f080028233 0xa090c3210005 0xa440014015802a) (w 0x496026856e8247 0xa096c2250005 0x21a4001412f875a 0x4ce1af80028263))) (q (q (w 0x94a025c04b0005 0xdf4001404d809a 0x4de49f8002826b 0xa09cc5a70005) (w 0x4c001413b87d2 0x4f60df80028027 0xa065c0cb0005 0x18c001402f805e)) (q (w 0x4fe0da800280c7 0xa0a0c2510005 0x40c00140d781ae 0x32c22a89408007) (w 0x72425040cb81ca 0x1e7a072c40b0f3e 0x217c20586fb092a 0x5c3c741038022)))) (q (q (q (w 0x29c039800c802f 0x106020809e828b 0x1cec3b0851d0f49 0x51e1c28734813f) (w 0x2720a4c5e30605 0x55a04ec1d902de 0x4c402581c5022e 0x1e8403e86a68263)) (q (w 0xbdc29f86730e82 0x2ac1c6414d801e 0xec06480b1009e 0x14c0e2800d023e) (w 0x4c40a68235096e 0x2cfa01dc06f00ce 0x534195803b027a 0x1bc0988067096e))) (q (q (w 0x17418f85388077 0x4c4154806f096e 0x104419b403b8076 0x2a94008832b0cee) (w 0x3e409180e901a6 0x2d9c11080c68163 0x14fc33986a716de 0x2a9400880b11582)) (q (w 0x48c074811701a6 0x2c601d80f900ce 0x21e04382a511dd 0x46409180e9022e) (w 0x3201dc03b0162 0x35a058c0c9015a 0x40c0a340c781f6 0x32600885770c42)))))) (q (q (q (q (q (w 0x167c5ff80c70e5d 0x4427f80c90bde 0xf1c41484b4818f 0x31c09e80b10f7a) (w 0x13c1e0843f10b2 0x14c03784b700ba 0x17603381cf05a2 0x952063caad078d)) (q (w 0x4bc048872f15ea 0x31a064c01109fe 0x324011813d0162 0x12dc281804f10b2) (w 0x3cc029806f00ba 0x13e03381cf05a2 0x1f6400880230405 0x1d841cf85eb0292))) (q (q (w 0x1bdc39d886d013e 0x73c03382d1009e 0x25c25882bc809f 0xec02780e3038a) (w 0x2bd412786ea809f 0x1c202ec01115ba 0x1e843b38b6f051e 0x14fc33987410dfa)) (q (w 0x25e007867705ee 0x87c0ff87f104ed 0xec04b80668163 0x194448404f809e) (w 0x3ec2e180110ce2 0x66c40586c301ce 0x1d7c3b2872f15ba 0x142063c0670dd6)))) (q (q (q (w 0xa3c0708091022e 0x17ac5ff87f705a2 0xb2028c0b10fb2 0x64c05988b70cc6) (w 0x1cdc39c873f0842 0x87c2a380510e02 0x12340cd82dc805b 0xb437a86e70df6)) (q (w 0x19c01d80c7043e 0x17ac04f402d809e 0x80c00187d905a2 0xb4436800b098e) (w 0xb602780670076 0x1d6c19483a709b5 0x212c00880e7008a 0x19c397819b00e2))) (q (q (w 0x45c07440518912 0x1bac56e875b01b2 0x1c602780670076 0x42c3c880010f0d) (w 0x66c0cc80f100b2 0x1fdc1ab88930fa2 0x87c0c68547051e 0xb4408c400180ce)) (q (w 0x87c0008be710f6 0xb4027809100ce 0x1cd2000c06700e2 0x122433184ef16ba) (w 0x1ce439f8421014a 0xb40c680010e6e 0x60338071043e 0x1bec246819b0061))))) (q (q (q (q (w 0x1c400086f50dce 0x48a000c0670076 0x25c02780010016 0x332000c0670076) (w 0x41a005c003017a 0xc9a016c1e51542 0x1ad400883d9019e 0x1cbc03b80eb01f6)) (q (w 0x13e14287168063 0x1cbc0cd80311096 0xec03386eb0ebe 0x1fda018c0770002) (w 0x1fc43ec85eb009e 0x1c6033821f00ee 0xb8c094812b0081 0x218445b81b7050e))) (q (q (w 0x171c04880b30db2 0x1c2c3c880b10196 0x87c00081cf00e2 0xa020c0670062) (w 0x3ec168801102a6 0x19c44c887b01ce 0xe033821f0122 0x87c059826d0141)) (q (w 0x61409140718122 0x10c56440978022 0x3ec3df882103ca 0x198c03880970e4a) (w 0x1e4408e80090d7a 0xc0c5819b0122 0x87c000852d0082 0x2ca001c0670062)))) (q (q (q (w 0x1dc00081cf009e 0x37a004c0670062 0x87c45b804185a2 0x8e41cb404380ce) (w 0x74022860f0652 0x1f442f580e700b2 0x7610f87f71126 0x19c0088717050a)) (q (w 0xec439a404f8e02 0x64c30c8043009e 0x1cdc39c80090842 0x1dc00080030e02) (w 0xe0338031043e 0x265419380cf0d55 0x1f6416885eb0116 0x40e787f1030e))) (q (q (w 0x66c018821f00ee 0x19c00186e70dea 0x87c020887a8013 0x7c378404180ce) (w 0x1f6430b88270cb6 0x19c10f87f10b8e 0x14043dd85e48087 0x66c3fb83bf0bd6)) (q (w 0x7a4550804c809f 0xb4442a800a809b 0x1340a18b150cc6 0x13c14386f11032) (w 0x23c00885c10086 0x2402080230112 0x1bcc37a86e70336 0xc410f80030dc6)))))))) (q (q (q (q (q (q (w 0x56435f400380ce 0x1cec37b80010716 0x1dc01d876110da 0x2372000c00300ce) (w 0xc4c37e87a101f6 0x3c17b853f0e82 0xcc01d80670002 0x954281837a8003)) (q (w 0x2d9c0cd80fb0122 0x28c1fb40038e82 0x1e8400186fc8013 0x19c29f800f05ee) (w 0x622001c001024e 0x2f54266881d01ee 0xc6117800b89ae 0x42201dc181026d))) (q (q (w 0x10a42b04041838a 0x12c08c80830956 0x10e0a2806f01de 0x4ba02cc05f1139) (w 0x19c3cd875f038a 0xc0058043014e 0x2c6202fc22f0002 0x17c0cd837b0a02)) (q (w 0x167c33880fb00ce 0x2440008127129a 0x2ac44d407180ce 0xe2c35f8039015a) (w 0xb6410a8761001a 0x1554260403980ce 0xc9c08c8433120a 0x8bc04d89b70106)))) (q (q (q (w 0x144194805880ef 0x3403b87651122 0x73c03c8039043e 0x17c0cd82010406) (w 0x167c2d086710b8a 0x1c4008802302ea 0x1cc021800b0136 0x8bc03380d1014e)) (q (w 0xe60018001024e 0x10e00180430001 0x87c060802d17fd 0x1461d886f0805b) (w 0xc9c02880ad0021 0x185c1ac86ab0136 0x171c14f828d05a2 0x66c100835710f6))) (q (q (w 0x14603386eb043e 0x304016804d0c59 0x196c00f402d843e 0x1f6400fc617104e) (w 0x1bc440c802d0b8e 0x442e0804f050e 0x1bdc02880230112 0x29c039800b001a)) (q (w 0x1bd40cd80430dd6 0x19c01c86e30de6 0x2e0018001045e 0x1cfa016c0a70081) (w 0xaa435887350836 0x85434880ff0076 0xb40e781ff0f66 0x8c0ba85a10b8a))))) (q (q (q (q (w 0xb603381270096 0x19c39d81c50259 0x29c016872f0842 0x2c37380310e76) (w 0x11c00080670006 0xdac02982c48003 0x10fc05786ca8007 0x2b5c4af844906c2)) (q (w 0x212005c6390c32 0x2ec4af800d087e 0x4d403f83c900b6 0x1d8456e875b0796) (w 0x403386ad004a 0x2ec1a0868e805b 0x4b400a89b7008a 0x19c0118019026a))) (q (q (w 0x3c0008047005a 0xc9c05683c6802b 0x1d6c05480d90792 0x72016c0250eca) (w 0xa141ab80b30316 0x6ac0f88bc70c32 0x87c356800d021a 0x156406f401d80ce)) (q (w 0x14c04280730006 0x4d400e802c8007 0x400a80030046 0x3c0008019008e) (w 0x84c4ab86b4801f 0x1d6406c840d0c0a 0x943b08add0eb6 0x4e40978066802b)))) (q (q (q (w 0x4ec0d980010276 0x3c0338003002a 0x18641d840158002 0x1e3c3c180910326) (w 0x1e643d387670626 0x14fc00a87a10e26 0x11c000802500ce 0x88c3ad4015801e)) (q (w 0x24ec59f40198eca 0x19c001812f0272 0x418680250032 0xdda00cc015001e) (w 0x3c00a80190a7e 0x4340328004801f 0x87c3568023001a 0x38a002c0250dd6))) (q (q (w 0x29c08980d5010e 0xc09d800d0272 0xc00286ef0b6e 0x206437b80670002) (w 0x1bc400785bb001e 0x18412e4001801e 0x18bc001c007042e 0xcc00040058bd6)) (q (w 0x2fc197801a8003 0x3e06e88f8801b 0x2200ac4b901c1 0x41a94009865e) (w 0xe0404e80148033 0xb0404a810f1316 0x64000815f041a 0x6e00081ee802b)))))) (q (q (q (q (w 0x2dec1604015802a 0x2cfc00d80150002 0x225c3af40158032 0x6e35a86eb0e5e) (w 0x1bc200ec21f0b29 0x49c08a402383f6 0x24405987d1039e 0x19c10f80010046)) (q (w 0x504048824a8047 0x8c142803f0222 0x8e0008067043e 0xf1c011813f05e1) (w 0x39c08840238002 0xb60008067181e 0x6400a80330045 0x8e275875a802b))) (q (q (w 0x12018c0550039 0x1cec39288930f7e 0x1afc3c9870d0f4e 0x4401884c70f12) (w 0x15c0a8403180aa 0x73c0f2825f1146 0x28441085a10316 0x40488c0f181a)) (q (w 0x20bc033821f08e6 0x5403380230062 0x28c402a801116a6 0x2cfc296802b0002) (w 0x2c3a040239462 0x2441ab8be11592 0x7600e87f70bea 0x209c00e807b0de1)))) (q (q (q (w 0x5400d87f70be6 0x409f80670046 0x16340688020803b 0x1cbc35a87e5087e) (w 0x4fc03386eb0eb6 0x23456440218002 0x19c6078c0d0f7e 0x87c00080990002)) (q (w 0xae000813f00ce 0xc6355828d0dcd 0x5400e80210056 0x15d4003401d8046) (w 0x1f0c405862f03c6 0xa24075819b0f7e 0x2b743af801b1026 0x1d6c39786b50ece))) (w 0x1e37587050eba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,58492522495124703488099719443516768281),(2,8356662271941034011211938299920409),(3,76170813002786738614566959),(4,886468442723354571916198666262),(5,130570703696234863483338766),(6,826975079292375708590898601998),(7,12953321629),(8,14362787926),(9,100616723734642),(10,16980115608),(11,1135033564297035900),(12,2072825),(14,1080982120955297944),(15,15829161960418591907927),(17,127006479401112),(18,1581239),(19,513464784553852934),(20,3209985700643714883598),(22,19194634271),(23,12282126450),(24,819738699427684382),(25,241),(26,6825804267362915459119),(27,12987588791867315814454),(30,4132543603803966505017),(35,231),(36,747788327763751478406345515036),(37,16980295873),(42,117659959230487),(46,69521130699095914750410799),(49,138550747037810),(51,46),(52,36574175471421786637598734),(53,1932162445293264993),(54,968374534997622898),(55,238),(58,945840590653358094),(62,4169428079252425007121),(63,945809253430714382),(64,1117019158270976087),(73,968389380820631698),(74,1720459),(90,8117031311026268921870),(91,166029410197518),(92,14942425704640249831496),(97,2029367048982220685329),(104,1286299),(107,1288077325875011606),(108,945818050664587278),(109,72544035498885960337907759),(114,614087778033275647753976209439),(118,12282388594),(128,136902150955161),(129,103372308198056928628973650),(130,101167352037490),(141,118209714733110),(144,103366375194738),(146,34458075442046894512291858),(153,12282060914),(160,103366442541170),(165,13208337187767973240879),(175,14430134386),(195,2398346971951317467174),(201,130869909614858717284810783),(215,1292595222442278960),(229,3800466176178858934289),(232,1080990361923018823),(240,118207768879242),(243,1121496924475826326),(247,14429511794),(262,118211057238130),(316,16107307089),(352,14429634674),(405,12953264273),(448,124259243548786),(452,107295856132375647535620130),(528,100059182391311),(562,23757471843),(574,3800421137435416846353),(611,131948911910927),(634,1035927976699158551),(639,16643711006),(699,3449143),(714,2398328957552807895062),(722,12322888965331752198158),(736,126449676247070),(738,3481903),(743,3383607),(754,13208332681418425950255),(784,3449175),(824,3449191),(854,14429905043),(914,1288077325875011598),(989,3383655),(991,3383583),(999,2941215),(1006,4169401060402902851606),(1013,3547423),(1019,1441214007528063023),(1036,131947905556510),(1058,2398324453952576495638),(1061,2066283060076048801814),(1069,1116992769656283190),(1071,136353804632118),(1073,1116998272918749241),(1078,8855473083357954695207),(1086,3383631),(1097,2398328957551734079502),(1100,1771099121151404851214),(1136,1288077325338140697),(1145,824242854582960266),(1163,1441220604597829661),(1255,100615582793866),(1265,1974487),(1269,1585335794821365789),(1367,31133049948863736691679246),(1376,9664061455),(1380,1035927976296177703),(1390,105557411618831),(1398,106394770402078996147478615),(1420,13208332681419566800943),(1454,1080963972637270070),(1469,819740354534367366),(1523,9150620988537844391975),(1533,6442835983),(1542,216198623187427350),(1543,157233317142550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1af43c880030f41 0x224c4258ac90336 0x1efc31785eb0122 0xc3a0401b981e) (w 0x6c39b87350d62 0x17142f5862f016e 0x224c60785a10f7e 0x173c00240038122)) (q (w 0x7200dc84504e6 0xc033401d8066 0x1bf40cd801a8007 0x1aac37886e70dea) (w 0x19c00186e30de6 0xa3400486bc8007 0x19c4310857700ce 0x1cd420686b08037))) (q (q (w 0x303c2cf801b0043 0x154001803100ce 0x19c003801d0022 0x1b2001c023002a) (w 0x10343ac86ad0266 0xc3ad86b50002 0x1aa436b8004800f 0xb4409080d10daa)) (q (w 0x17ac48b8303060e 0x16842e280b70f7e 0x19c0008091005a 0x80c0e78012800b) (w 0x4140a0819705f2 0x1200dc0670002 0x16842e2801b050a 0x40318091005a)))) (q (q (q (w 0x1ac2f9400580ce 0x6e00080670fee 0x1bc400d80330ded 0x1bc4355840d0dde) (w 0x4c0e781868037 0xb4437b82f9043e 0x4140a08033032e 0x1c002801b050a)) (q (w 0x5400180670002 0x1604480268007 0x2dec10684b30701 0x9416081ef0126) (w 0x1bc000815f0006 0x10340048786800f 0x167c2bb86210ce2 0x94008806711c2))) (q (q (w 0x10fc05a40098006 0x1af435d80910fba 0x4403380090d7e 0x1bc2004c003004a) (w 0x82009c6ab081a 0x4401980130012 0xc012800700aa 0x2540f04003808e)) (q (w 0x4001815f0582 0x1e2410f8898800f 0x1bc43ad8ac917f6 0x1c943e785e48013) (w 0x1bdc26381d10f36 0x119414383888027 0x36200ac0291132 0x19c56e805d0782))))) (q (q (q (q (w 0x35c1d381ae8037 0x1654142853d090e 0x44033801b043e 0x1eec00f401d808e) (w 0x2e401a401f8c96 0x1194243863f0a7a 0x102400f8b190296 0x1bcc37586fd0dea)) (q (w 0x19c0008009003a 0x11c00c80070022 0x2abc0028b18803b 0x1bc440c821f003e) (w 0x13d407a80fd0dd6 0x19c000801d01f6 0x160038011008e 0x1e4c00980fb0029))) (q (q (w 0x1d84263870d10da 0x4e03380010dee 0x11c0038011000a 0x2c10f8192800b) (w 0x1cd43a0873b0842 0x1b9c38087370e5e 0x1600c8067000a 0x79c099802f11e5)) (q (w 0x2e000800301da 0x1600580330009 0x16541478be71819 0x3ec004801b043e) (w 0x4c27f801100ce 0x1402380070022 0x2d7403480108013 0x1cec39c8421043e)))) (q (q (q (w 0x1cbc39a811b0e7e 0x11c00080670012 0xf44254009800a 0xe74040819b0296) (w 0x19c408183c100fe 0x244607859f0c42 0x138c00880fb00ce 0x11c002800913c6)) (q (w 0x218c564884a8017 0x4403380fb0016 0x11c002800913c6 0x244f1801109fe) (w 0x340ba400b800a 0x18e431787eb10fa 0x278c005885e801b 0x273a002c009000a))) (q (q (w 0x40028133005e 0x31409240058006 0x26061828b0432 0x2e00280070095) (w 0x66c244801f08f1 0x1bd437d86f70b82 0x11c03386e70de2 0xa009c005004a)) (q (w 0x12200ac0050656 0x1efc2e2862f13d6 0x1f437b40198b42 0x64392868b0dea) (w 0x3401b40199582 0x1ce436581cb0892 0x6437387010d22 0x5c13c801101b6)))))) (q (q (q (w 0xc0808033000e 0x11c0058005004a 0x3603380151582 0x39406883c100e9) (w 0x36c13c8ac10032 0x140128067002a 0x5c009885f008e 0x1c008800d0016)) (q (w 0x11c0028025002a 0x1a2c2d286f4800f 0x18bc3f5887d0e4a 0x5f400740138c72) (w 0x2bb2001c0050006 0x24014400f8026 0x2b2407d847d181a 0x1c2434d87870f1a))) (q (w 0x400786f10f0a 0x19c00a8ac10016 0x3402389e30022 0x140038003004a) (w 0x442d87348003 0x9400689e30022 0x5000e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h44 h55 h59 h61 h64 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1154 u31 31) u55 55),(R (R Z2221 u108 108) u123 123),Z3639⟩,⟨(R u39 Z309 39),(R (R Z1392 u95 95) u123 123),Z2643,Z3874⟩,⟨Z541,(R (R Z1628 u31 31) u64 64),(R u61 Z2930 61),Z3983⟩,⟨Z820,(R u98 Z1936 98),Z3351,Z4122⟩⟩,⟨⟨(R u1 Z104 1),Z1192,(R u109 Z2303 109),Z3719⟩,⟨(R Z375 u16 16),(R u84 Z1428 84),(R u84 Z2692 84),Z3914⟩,⟨(R Z615 u108 108),(R u98 Z1735 98),Z2994,Z4026⟩,⟨(R Z940 u20 20),(R u39 Z2015 39),Z3464,Z4157⟩⟩,⟨⟨Z176,Z1239,Z2341,Z3774⟩,⟨(R u1 Z420 1),Z1479,(R (R u117 Z2751 117) u125 125),Z3937⟩,⟨(R u109 Z664 109),(R (R Z1795 u97 97) u103 103),(R u63 (R u61 Z3128 61) 63),Z4049⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2064,Z3538,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1302 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3831⟩,⟨Z498,Z1513,(R u127 Z2850 127),Z3960⟩,⟨Z713,Z1852,(R (R Z3227 u125 125) u128 128),Z4075⟩,⟨(R (R Z1070 u81 81) u86 86),(R u44 (R u34 Z2132 34) 44),Z3589,(R (R Z1070 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1176 u95 95),(R u44 Z2228 44),Z3651⟩,⟨(R u39 Z316 39),Z1397,Z2652,Z3896⟩,⟨Z548,Z1644,Z2947,(R Z3999 u112 112)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1944 98),Z3395,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u84 Z1213 84),(R u109 Z2309 109),Z3726⟩,⟨Z384,(R u84 Z1438 84),(R u117 Z2729 117),Z3918⟩,⟨Z619,Z1746,(R (R Z3016 u90 90) u114 114),Z4032⟩,⟨(R u84 Z950 84),(R u39 Z2020 39),Z3489,Z4165⟩⟩,⟨⟨(R u84 Z187 84),Z1260,Z2345,Z3789⟩,⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),(R Z2776 u53 53),Z3943⟩,⟨Z681,(R u34 Z1802 34),(R u61 Z3184 61),(R Z4056 u112 112)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u109 Z2091 109),Z3543,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3849⟩,⟨Z513,Z1525,(R (R Z2881 u55 55) u64 64),(R Z3965 u79 79)⟩,⟨Z719,(R u117 Z1888 117),Z3317,Z4081⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),Z3613,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1180 u95 95),(R u44 Z2233 44),Z3680⟩,⟨(R u39 Z320 39),Z1404,(R Z2673 u20 20),Z3901⟩,⟨(R Z560 u79 79),(R (R Z1655 u95 95) u128 128),(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,Z3412,Z4141⟩⟩,⟨⟨(R u65 Z129 65),Z1217,(R u109 Z2317 109),Z3759⟩,⟨Z400,(R u61 Z1454 61),(R u117 Z2736 117),Z3923⟩,⟨Z632,(R u39 Z1764 39),(R u44 Z3091 44),Z4036⟩,⟨Z960,Z2028,Z3496,Z960⟩⟩,⟨⟨(R u1 Z200 1),Z1280,(R u109 Z2363 109),Z3799⟩,⟨(R u65 Z443 65),Z1500,(R u117 Z2787 117),Z3947⟩,⟨(R Z695 u16 16),(R u44 (R u34 Z1814 34) 44),(R Z3203 u64 64),Z4062⟩,⟨Z1025,(R u109 Z2102 109),Z3574,Z1025⟩⟩,⟨⟨Z247,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z524,Z1542,Z2897,(R (R Z3972 u79 79) u112 112)⟩,⟨Z735,(R u34 Z1910 34),Z3325,Z4097⟩,⟨(R u18 Z1093 18),Z2170,Z3617,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1185,(R u44 Z2241 44),Z3688⟩,⟨(R (R Z350 u79 79) u103 103),(R Z1418 u20 20),Z2681,Z3907⟩,⟨Z596,(R u34 (R u1 Z1666 1) 34),Z2978,Z4019⟩,⟨Z934,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3458,Z4151⟩⟩,⟨⟨Z172,(R u84 Z1227 84),(R (R u109 Z2326 109) u125 125),Z3764⟩,⟨Z404,(R u61 Z1466 61),(R u117 Z2745 117),Z3929⟩,⟨Z652,Z1781,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4044⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2058 u103 103) u112 112),Z3517,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1286 u81 81) u90 90),Z2375,Z3823⟩,⟨(R u65 Z450 65),Z1504,(R u127 Z2837 127),Z3955⟩,⟨Z702,(R u98 Z1829 98),Z3223,Z4068⟩,⟨Z1063,(R Z2114 u97 97),Z3579,Z1063⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1381,(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z530,(R (R Z1552 u86 86) u90 90),(R Z2909 u128 128),(R Z3978 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1918 34),Z3335,Z4116⟩,⟨Z1135,Z2207,Z3632,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1155 u31 31) u55 55),(R Z2222 u123 123),Z3641⟩,⟨(R u39 Z310 39),(R (R Z1393 u95 95) u123 123),(R Z2645 u123 123),Z3875⟩,⟨Z542,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u61 Z2931 61),Z3985⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1937 98),Z3352,Z4123⟩⟩,⟨⟨(R u65 Z116 65),Z1196,(R u109 Z2304 109),Z3721⟩,⟨(R Z377 u16 16),(R u84 Z1429 84),(R u84 Z2693 84),Z3915⟩,⟨(R Z616 u108 108),(R u98 Z1736 98),Z2997,Z4028⟩,⟨(R Z941 u20 20),(R u39 Z2016 39),Z3465,Z4162⟩⟩,⟨⟨(R u84 Z184 84),Z1247,Z2342,Z3784⟩,⟨(R u1 Z423 1),Z1481,(R (R u117 Z2752 117) u125 125),Z3938⟩,⟨(R Z665 u79 79),(R (R Z1798 u97 97) u103 103),(R u63 (R u61 Z3137 61) 63),Z4050⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2080,Z3539,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),Z2488,Z3832⟩,⟨(R (R Z509 u66 66) u90 90),Z1514,Z2859,(R Z3961 u79 79)⟩,⟨Z714,(R u39 Z1856 39),(R Z3228 u125 125),Z4076⟩,⟨(R u18 Z1077 18),(R u34 Z2135 34),Z3591,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1177 u95 95),(R u44 Z2229 44),Z3661⟩,⟨Z317,Z1398,Z2664,(R Z3897 u79 79)⟩,⟨Z554,Z1646,Z2948,Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z3397,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u84 Z1214 84),(R u109 Z2311 109),Z3745⟩,⟨Z388,Z1439,(R u117 Z2730 117),(R Z3919 u79 79)⟩,⟨Z620,(R u39 Z1751 39),(R (R Z3017 u90 90) u114 114),Z4033⟩,⟨(R u84 Z951 84),(R u39 Z2021 39),Z3491,Z4166⟩⟩,⟨⟨Z194,Z1273,(R Z2354 u45 45),Z3791⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),(R Z2778 u53 53),Z3944⟩,⟨Z691,(R u44 (R u34 Z1810 34) 44),(R u61 Z3185 61),Z4057⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2093,Z3553,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z238 65),Z1344,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z518,Z1529,(R Z2882 u55 55),(R Z3966 u79 79)⟩,⟨Z720,(R u117 (R u109 Z1898 109) 117),Z3318,(R Z4085 u112 112)⟩,⟨(R u18 Z1087 18),(R u98 Z2161 98),Z3614,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1181 u95 95),(R u44 Z2235 44),Z3683⟩,⟨Z329,Z1406,Z2678,Z3902⟩,⟨(R Z564 u79 79),(R (R Z1656 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z4015⟩,⟨(R u18 Z894 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3428,Z4145⟩⟩,⟨⟨(R u65 Z130 65),Z1218,(R u109 Z2320 109),Z3761⟩,⟨Z401,(R u61 Z1456 61),(R u117 Z2738 117),Z3924⟩,⟨(R Z643 u45 45),(R u39 Z1765 39),(R (R Z3093 u59 59) u64 64),Z4039⟩,⟨Z961,Z2031,Z3498,Z961⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1282 u81 81) u90 90),(R u109 Z2364 109),Z3800⟩,⟨(R u65 Z446 65),Z1501,Z2793,Z3950⟩,⟨Z698,(R u34 Z1815 34),Z3220,Z4063⟩,⟨Z1037,(R u109 Z2103 109),Z3575,Z1037⟩⟩,⟨⟨Z275,(R (R Z1366 u31 31) u59 59),Z2594,Z3862⟩,⟨Z525,(R (R Z1547 u86 86) u90 90),Z2898,(R Z3973 u79 79)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1911 34),Z3327,Z4099⟩,⟨(R u18 Z1094 18),(R u44 Z2174 44),Z3618,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1186,(R u44 Z2242 44),Z3703⟩,⟨(R (R Z351 u79 79) u103 103),(R u84 Z1425 84),(R u84 Z2682 84),(R Z3909 u112 112)⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),Z2989,Z4020⟩,⟨Z935,Z2011,Z3460,Z4154⟩⟩,⟨⟨(R u84 Z173 84),Z1228,(R (R u109 Z2327 109) u125 125),Z3765⟩,⟨Z405,(R u61 Z1467 61),(R (R u117 Z2747 117) u125 125),(R Z3931 u112 112)⟩,⟨(R u109 Z653 109),Z1782,(R (R Z3121 u108 108) u123 123),Z4046⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2059 u103 103) u112 112),Z3524,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),(R Z2381 u112 112),Z3826⟩,⟨(R u65 Z452 65),Z1508,(R u127 Z2841 127),Z3957⟩,⟨Z703,(R u98 Z1837 98),(R (R Z3224 u125 125) u128 128),(R Z4070 u112 112)⟩,⟨(R u117 Z1064 117),Z2117,Z3581,(R u117 Z1064 117)⟩⟩,⟨⟨Z300,(R Z1388 u95 95),(R (R Z2620 u55 55) u59 59),Z3869⟩,⟨Z531,Z1606,(R Z2910 u128 128),(R Z3979 u79 79)⟩,⟨Z814,(R u34 Z1922 34),Z3337,Z4118⟩,⟨(R Z1150 u31 31),(R (R Z2217 u108 108) u123 123),Z3633,(R Z1150 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1161,(R u44 Z2224 44),Z3642⟩,⟨Z314,Z1394,(R Z2646 u123 123),Z3881⟩,⟨Z546,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2932,Z3987⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1942 98),Z3355,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),Z1197,(R u109 Z2306 109),Z3722⟩,⟨(R Z378 u16 16),Z1430,(R Z2694 u114 114),Z3916⟩,⟨(R Z617 u108 108),(R u98 Z1739 98),Z3003,Z4030⟩,⟨(R u84 Z948 84),(R u39 Z2018 39),Z3467,Z4163⟩⟩,⟨⟨Z185,Z1248,Z2343,Z3786⟩,⟨(R u1 Z426 1),Z1490,Z2753,Z3939⟩,⟨Z671,Z1799,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4051⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2085 u45 45),Z3540,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1306 18),(R Z2513 u53 53),Z3847⟩,⟨(R (R Z510 u66 66) u90 90),Z1515,Z2875,(R Z3963 u79 79)⟩,⟨Z716,(R (R Z1877 u45 45) u53 53),(R u127 Z3260 127),Z4077⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3596,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1178,(R u44 Z2230 44),Z3665⟩,⟨(R u39 Z318 39),Z1400,(R Z2670 u20 20),Z3898⟩,⟨Z558,Z1649,Z2958,Z4009⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),Z3399,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u84 Z1215 84),(R u109 Z2313 109),Z3756⟩,⟨Z394,(R u84 Z1440 84),(R u117 Z2732 117),Z3920⟩,⟨Z621,(R u39 Z1752 39),Z3071,Z4034⟩,⟨(R u84 Z952 84),Z2025,Z3493,Z4167⟩⟩,⟨⟨(R u1 Z195 1),Z1274,(R u109 Z2361 109),Z3792⟩,⟨(R u65 Z440 65),(R Z1498 u125 125),(R u117 Z2781 117),Z3945⟩,⟨(R Z692 u16 16),(R u34 Z1811 34),(R u61 Z3186 61),Z4059⟩,⟨(R u84 Z1021 84),(R u109 Z2096 109),Z3559,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z239 65),Z1349,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z519,Z1530,(R (R Z2883 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨Z721,Z1905,Z3321,Z4091⟩,⟨(R u18 Z1088 18),(R u98 Z2163 98),Z3615,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1182,(R u44 Z2236 44),Z3684⟩,⟨Z332,Z1407,Z2679,Z3903⟩,⟨Z565,(R (R Z1657 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3445,Z4147⟩⟩,⟨⟨Z139,(R u84 Z1225 84),(R (R u109 Z2323 109) u125 125),Z3762⟩,⟨Z402,(R u61 Z1457 61),(R u117 Z2739 117),Z3925⟩,⟨Z650,Z1770,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4041 u112 112)⟩,⟨Z962,Z2053,Z3500,Z962⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1283 u81 81) u90 90),(R u109 Z2365 109),Z3813⟩,⟨(R u65 Z447 65),Z1502,(R (R Z2805 u86 86) u114 114),(R Z3952 u112 112)⟩,⟨Z700,(R u98 Z1826 98),Z3221,Z4064⟩,⟨(R Z1046 u53 53),Z2106,Z3577,(R Z1046 u53 53)⟩⟩,⟨⟨Z288,(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨Z528,(R (R Z1548 u86 86) u90 90),(R Z2906 u128 128),(R Z3975 u79 79)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1916 34),Z3328,Z4101⟩,⟨Z1100,(R u44 Z2179 44),Z3619,Z1100⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1190,(R u44 Z2247 44),Z3704⟩,⟨(R (R Z352 u79 79) u103 103),Z1426,Z2690,Z3910⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1669 1) 34),Z2990,Z4023⟩,⟨Z936,(R u39 Z2013 39),Z3462,Z4155⟩⟩,⟨⟨Z174,Z1235,(R (R u109 Z2328 109) u125 125),Z3771⟩,⟨Z406,(R Z1468 u31 31),(R (R u117 Z2748 117) u125 125),Z3934⟩,⟨(R u109 Z654 109),Z1792,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4047⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2061 u103 103) u112 112),Z3527,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1293 18),(R u127 (R u109 Z2420 109) 127),Z3829⟩,⟨(R Z483 u2 2),Z1510,(R u127 (R u117 Z2843 117) 127),Z3958⟩,⟨Z704,(R u98 Z1841 98),(R (R Z3225 u125 125) u128 128),Z4071⟩,⟨(R u117 Z1065 117),(R u44 (R u34 Z2119 34) 44),Z3582,(R u117 Z1065 117)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1389 u95 95) u123 123),(R Z2641 u123 123),Z3871⟩,⟨Z532,Z1617,Z2912,(R Z3980 u79 79)⟩,⟨Z815,(R u34 Z1923 34),Z3339,Z4120⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2218 u108 108),Z3635,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1167,(R u44 Z2226 44),Z3644⟩,⟨(R u39 Z315 39),Z1395,Z2647,Z3895⟩,⟨Z547,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2946,Z3995⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1943 98),Z3359,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1202,(R u109 Z2307 109),Z3724⟩,⟨Z380,(R u84 Z1437 84),(R u117 Z2727 117),Z3917⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3015 u90 90) u114 114),Z4031⟩,⟨(R u84 Z949 84),(R u39 Z2019 39),Z3488,Z4164⟩⟩,⟨⟨(R u84 Z186 84),Z1251,Z2344,Z3787⟩,⟨Z429,(R (R Z1495 u95 95) u125 125),Z2767,(R Z3940 u79 79)⟩,⟨Z680,(R u44 (R u34 Z1801 34) 44),Z3177,Z4054⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z2089 u45 45),Z3542,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1308 18),(R u117 Z2525 117),Z3848⟩,⟨Z512,Z1516,(R (R Z2880 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨Z718,(R u117 (R u109 Z1886 109) 117),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4078⟩,⟨(R u18 Z1082 18),(R u98 Z2151 98),Z3602,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1179 u95 95),(R u44 Z2231 44),Z3670⟩,⟨(R u39 Z319 39),Z1401,(R Z2671 u20 20),Z3900⟩,⟨(R Z559 u79 79),(R (R Z1654 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),Z3403,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1216,(R u109 Z2315 109),Z3758⟩,⟨Z395,Z1447,(R u117 Z2733 117),Z3922⟩,⟨Z630,(R u39 Z1763 39),(R u44 Z3085 44),Z4035⟩,⟨(R u84 Z953 84),Z2026,Z3495,(R u84 Z953 84)⟩⟩,⟨⟨(R u1 Z199 1),Z1277,(R u109 Z2362 109),Z3793⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),(R u117 Z2782 117),Z3946⟩,⟨(R Z694 u16 16),(R u44 (R u34 Z1813 34) 44),(R u61 Z3187 61),Z4061⟩,⟨Z1023,(R u109 Z2097 109),Z3572,Z1023⟩⟩,⟨⟨Z244,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z522,Z1536,(R (R Z2884 u55 55) u64 64),(R Z3970 u79 79)⟩,⟨Z722,(R u34 Z1906 34),Z3324,Z4095⟩,⟨(R u18 Z1089 18),(R Z2166 u108 108),Z3616,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1184,(R u44 Z2240 44),Z3686⟩,⟨(R (R Z348 u79 79) u103 103),Z1413,(R u84 Z2680 84),Z3904⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),Z2965,Z4018⟩,⟨Z917,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3452,Z4149⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u84 Z1226 84),(R (R u109 Z2325 109) u125 125),Z3763⟩,⟨Z403,(R u61 Z1465 61),(R u117 Z2742 117),Z3926⟩,⟨(R u109 Z651 109),Z1780,(R (R Z3119 u123 123) u128 128),Z4042⟩,⟨Z963,Z2056,Z3506,Z963⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1285 u81 81) u90 90),Z2374,Z3816⟩,⟨(R u65 Z449 65),Z1503,(R u127 (R u117 Z2834 117) 127),Z3953⟩,⟨Z701,(R u98 Z1828 98),Z3222,Z4065⟩,⟨(R Z1048 u53 53),(R u109 Z2109 109),Z3578,(R Z1048 u53 53)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1370,(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z529,(R (R Z1551 u86 86) u90 90),(R Z2907 u128 128),(R Z3977 u79 79)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1917 34),Z3333,(R Z4115 u112 112)⟩,⟨Z1129,(R (R Z2196 u47 47) u59 59),Z3620,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1191,(R u44 Z2249 44),Z3716⟩,⟨Z353,Z1427,(R u84 Z2691 84),Z3912⟩,⟨(R Z614 u108 108),(R u34 (R Z1729 u2 2) 34),Z2992,(R Z4025 u112 112)⟩,⟨(R Z938 u20 20),(R u39 Z2014 39),Z3463,Z4156⟩⟩,⟨⟨(R u84 Z175 84),Z1236,Z2329,Z3773⟩,⟨(R u1 Z417 1),Z1478,(R (R u117 Z2750 117) u125 125),Z3936⟩,⟨(R u109 Z663 109),(R (R Z1794 u97 97) u103 103),(R u63 (R u61 Z3125 61) 63),Z4048⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2062 u103 103) u112 112),Z3536,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1299 18),(R u44 Z2446 44),Z3830⟩,⟨Z486,Z1512,(R u127 (R u117 Z2847 117) 127),Z3959⟩,⟨Z709,(R Z1850 u108 108),(R (R Z3226 u125 125) u128 128),Z4073⟩,⟨(R u117 Z1069 117),(R u44 (R u34 Z2128 34) 44),Z3585,(R u117 Z1069 117)⟩⟩,⟨⟨Z308,(R (R Z1390 u95 95) u123 123),(R Z2642 u123 123),Z3872⟩,⟨Z534,(R (R Z1627 u16 16) u31 31),(R u61 Z2917 61),Z3981⟩,⟨Z817,(R u98 Z1932 98),Z3341,Z4121⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2219 u108 108) u123 123),Z3637,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
