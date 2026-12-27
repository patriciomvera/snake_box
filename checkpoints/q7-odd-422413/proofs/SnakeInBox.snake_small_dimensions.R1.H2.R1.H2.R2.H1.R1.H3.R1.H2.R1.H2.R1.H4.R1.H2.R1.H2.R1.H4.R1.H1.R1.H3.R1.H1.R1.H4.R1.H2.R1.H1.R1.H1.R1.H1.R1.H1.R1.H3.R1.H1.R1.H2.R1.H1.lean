import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s1816306 : Store4 := (node (node (node (node (node (lf 155655) (lf 139104060407996) (lf 155655) (lf 155655)) (node (lf 10773348927599370633250) (lf 9663922192) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 105565801365660) (lf 786499) (lf 105565801365660) (lf 105565801365660)) (lf 122060556288154)) (node (node (lf 2885902347) (lf 3522847) (lf 2885902347) (lf 2885902347)) (node (lf 26941189316623) (lf 1335326) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047159881) (lf 16107044970) (lf 7047159881) (lf 7047159881)) (lf 1941733)) (node (node (lf 14161240211) (lf 3375425) (lf 14161240211) (lf 14161240211)) (node (lf 837769598262853778) (lf 12886237248) (lf 837769598262853778) (lf 837769598262853778)) (lf 132505178546321) (lf 16040911023)) (node (node (lf 12550643867) (lf 3440993) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023605) (lf 15369420854) (lf 66524816023605) (lf 66524816023605)) (lf 999917878962176198) (lf 1693419988130267192))) (node (node (node (lf 1204363) (lf 3162371) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926222979120) (lf 15435874400) (lf 175926222979120) (lf 175926222979120)) (lf 16980353237)) (node (node (lf 112160656171146) (lf 3309861) (lf 112160656171146) (lf 112160656171146)) (node (lf 1450033) (lf 786462) (lf 1450033) (lf 1450033)) (lf 13758980235) (lf 131407143526567)) (node (node (lf 30238650327059) (lf 3547567) (lf 30238650327059) (lf 30238650327059)) (node (lf 7852236853) (lf 868387) (lf 7852236853) (lf 7852236853)) (lf 16309215443) (lf 1990771)) (node (node (lf 33537051025429) (lf 3211625) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (lf 66526426882133) (lf 136905574121656))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 3288670247) (lf 136349643374616) (lf 3288670247) (lf 3288670247)) (node (lf 1876181) (lf 15436914790) (lf 1876181) (lf 1876181)) (lf 193520556802136)) (node (node (lf 3154370575) (lf 3457327) (lf 3154370575) (lf 3154370575)) (node (lf 62126769446959) (lf 868382) (lf 62126769446959) (lf 62126769446959)) (lf 15906480331) (lf 1908841)) (node (node (lf 47832447049751) (lf 3457359) (lf 47832447049751) (lf 47832447049751)) (node (lf 1396146124410372118) (lf 16912769148) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 16443416787) (lf 133605831098546)) (node (node (lf 105563922071704) (lf 3277173) (lf 105563922071704) (lf 105563922071704)) (node (lf 102816283967642) (lf 12483076154) (lf 102816283967642) (lf 102816283967642)) (lf 119311441666201) (lf 942187))) (node (node (node (lf 13355901063) (lf 3359007) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 102265050841116) (lf 102816082649227) (lf 102816082649227)) (node (lf 127008023060679) (lf 16644874360) (lf 127008023060679) (lf 127008023060679)) (lf 860261)) (node (node (lf 3422773267) (lf 3359031) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 12214255651) (lf 1466419) (lf 1466419)) (lf 1712209) (lf 7181262891)) (node (node (lf 118209782145159) (lf 3490135) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 12214362166) (lf 1515577) (lf 1515577)) (lf 1540279456911474758) (lf 139104664576213)) (node (node (lf 1400995) (lf 3539321) (lf 1400995) (lf 1400995)) (node (lf 35738221912093) (lf 15369502784) (lf 35738221912093) (lf 35738221912093)) (lf 14832787611) (lf 139104664395965)))) (node (node (node (node (lf 9518817198302440800262) (lf 1139544861982818492) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1867938) (lf 100065222246416) (lf 1867938) (lf 1867938)) (node (lf 1581121) (lf 15369683030) (lf 1581121) (lf 1581121)) (lf 120960373571738)) (node (node (lf 11476885643) (lf 3178789) (lf 11476885643) (lf 11476885643)) (node (lf 1360113478899417102) (lf 12214255646) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 14564270279) (lf 16241279082) (lf 14564270279) (lf 14564270279)) (lf 2007269)) (node (node (lf 14161436819) (lf 3440961) (lf 14161436819) (lf 14161436819)) (node (lf 4094074931) (lf 14362632278) (lf 4094074931) (lf 4094074931)) (lf 1728595) (lf 1085498367919587536)) (node (node (lf 12550627475) (lf 3490145) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023577) (lf 126456051843126) (lf 66524816023577) (lf 66524816023577)) (lf 999917878962176150) (lf 1693419988130136120))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 105563317338136) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115726914) (lf 868448) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 16980353229)) (node (node (lf 1171471) (lf 3211559) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 827422) (lf 35737416622125) (lf 35737416622125)) (lf 13691871370) (lf 127008828350631)) (node (node (lf 47830836371475) (lf 3195205) (lf 47830836371475) (lf 47830836371475)) (node (lf 1396146674501828646) (lf 1335402) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 14430134419) (lf 134156727894226)) (node (node (lf 157232243359766) (lf 3285391) (lf 157232243359766) (lf 157232243359766)) (node (lf 103916399648923) (lf 138550679928886) (lf 103916399648923) (lf 103916399648923)) (lf 66526963769431) (lf 1024115))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 3825541159) (lf 138548666662936) (lf 3825541159) (lf 3825541159)) (node (lf 125358554317000) (lf 1876074) (lf 125358554317000) (lf 125358554317000)) (lf 193520556802128)) (node (node (lf 7674638247921714299016) (lf 3522863) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416605713) (lf 16107044894) (lf 35737416605713) (lf 35737416605713)) (lf 15906480269) (lf 66528037642343)) (node (node (lf 118207768879251) (lf 3359063) (lf 118207768879251) (lf 118207768879251)) (node (lf 101167352135846) (lf 15369355310) (lf 101167352135846) (lf 101167352135846)) (lf 14832836821) (lf 2007157)) (node (node (lf 319523) (lf 3375481) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 15369453626) (lf 1548349) (lf 1548349)) (lf 977398781112287384) (lf 942139))) (node (node (node (lf 13356032135) (lf 3440927) (lf 13356032135) (lf 13356032135)) (node (lf 95668988559498) (lf 10469769244) (lf 95668988559498) (lf 95668988559498)) (node (lf 127008023044231) (lf 16913309820) (lf 127008023044231) (lf 127008023044231)) (lf 958565)) (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (node (lf 92487031319405306755432466) (lf 12215148598) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7584096337) (lf 139104396091597)) (node (node (lf 10330573028832560988180) (lf 3539287) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 117659958689846) (lf 35737953558553) (lf 35737953558553)) (lf 1540279456911474710) (lf 1135043461982748884)) (node (node (lf 1466531) (lf 3187075) (lf 1466531) (lf 1466531)) (node (lf 139101174472891) (lf 12885770304) (lf 139101174472891) (lf 139101174472891)) (lf 14967005339) (lf 139104597410012)))) (node (node (node (node (lf 1204359) (lf 1958111) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 136349106503696) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223011896) (lf 138552827412566) (lf 175926223011896) (lf 175926223011896)) (lf 122059885199514)) (node (node (lf 13624369291) (lf 3195173) (lf 13624369291) (lf 13624369291)) (node (lf 1360113478899384334) (lf 12482723870) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1663051) (lf 16912449642) (lf 1663051) (lf 1663051)) (lf 1892455)) (node (node (lf 1237015) (lf 3506497) (lf 1237015) (lf 1237015)) (node (lf 7852171315) (lf 1335392) (lf 7852171315) (lf 7852171315)) (lf 133605092925651) (lf 1085498367919390896)) (node (node (lf 12550627467) (lf 3514795) (lf 12550627467) (lf 12550627467)) (node (lf 136902151184567) (lf 12214681654) (lf 136902151184567) (lf 136902151184567)) (lf 999917328870719638) (lf 1693419987324829752))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 127005875298439) (lf 10201333784) (lf 127005875298439) (lf 127005875298439)) (node (lf 1876169) (lf 16643981408) (lf 1876169) (lf 1876169)) (lf 16980353181)) (node (node (lf 2080514063) (lf 3309863) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622121) (lf 1875998) (lf 35737416622121) (lf 35737416622121)) (lf 1679437) (lf 1071984270166999238)) (node (node (lf 30238650327047) (lf 3293509) (lf 30238650327047) (lf 30238650327047)) (node (lf 1396146674501828630) (lf 16241680498) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 16309182611) (lf 134156727894194)) (node (node (lf 157232243359758) (lf 3482023) (lf 157232243359758) (lf 157232243359758)) (node (lf 103366643826858) (lf 105565599039546) (lf 103366643826858) (lf 103366643826858)) (lf 66526426882121) (lf 1024107))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 7046832169) (lf 10469228572) (lf 7046832169) (lf 7046832169)) (node (lf 1630279) (lf 16108003440) (lf 1630279) (lf 1630279)) (lf 193520556769360)) (node (node (lf 7674638256168252850316) (lf 3277107) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35737416572945) (lf 16912449566) (lf 35737416572945) (lf 35737416572945)) (lf 183623811153934) (lf 108807456308923179341512744)) (node (node (lf 100615582834823) (lf 3424599) (lf 100615582834823) (lf 100615582834823)) (node (lf 101167352135830) (lf 102266795671606) (lf 101167352135830) (lf 101167352135830)) (lf 16443482325) (lf 112434676543674628493180980)) (node (node (lf 417827) (lf 3424633) (lf 417827) (lf 417827)) (node (lf 35738222026781) (lf 12885450816) (lf 35738222026781) (lf 35738222026781)) (lf 14967087315) (lf 876603))) (node (node (node (lf 84122371432583) (lf 3473695) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094009387) (lf 10469851164) (lf 4094009387) (lf 4094009387)) (node (lf 117661167575174) (lf 15435907174) (lf 117661167575174) (lf 117661167575174)) (lf 1876195)) (node (node (lf 14161207443) (lf 3506487) (lf 14161207443) (lf 14161207443)) (node (lf 102816619585683) (lf 12482723875) (lf 102816619585683) (lf 102816619585683)) (lf 6510223377) (lf 16175194343)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 12214599734) (lf 66524816023607) (lf 66524816023607)) (lf 1540279456911376406) (lf 2039929)) (node (node (lf 1859747) (lf 3219847) (lf 1859747) (lf 1859747)) (node (lf 139100906021021) (lf 136352327729216) (lf 139100906021021) (lf 139100906021021)) (lf 122060556353738) (lf 139104597409980)))) (node (node (node (node (lf 1335431) (lf 1949918) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223011888) (lf 1876064) (lf 175926223011888) (lf 175926223011888)) (lf 1810525)) (node (node (lf 13624500363) (lf 3260709) (lf 13624500363) (lf 13624500363)) (node (lf 1071953480082833550) (lf 12885426206) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7181262859) (lf 138554572243056) (lf 7181262859) (lf 7181262859)) (lf 131407143526599)) (node (node (lf 47830836387863) (lf 3522881) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094107701) (lf 15436374118) (lf 4094107701) (lf 4094107701)) (lf 16309199059) (lf 1085498367650955440)) (node (node (lf 837755303000948874) (lf 3539297) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 136902151184537) (lf 131953610063926) (lf 136902151184537) (lf 136902151184537)) (lf 1777753) (lf 136905574121688))) (node (node (node (lf 89070240874630) (lf 3293443) (lf 89070240874630) (lf 89070240874630)) (node (lf 1035923583015338118) (lf 10201415704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1745101) (lf 16912449632) (lf 1745101) (lf 1745101)) (lf 1827031)) (node (node (lf 2080497671) (lf 3359023) (lf 2080497671) (lf 2080497671)) (node (lf 35737416622097) (lf 15435874334) (lf 35737416622097) (lf 35737416622097)) (lf 14832738507) (lf 1071984270166999206)) (node (node (lf 47830836371463) (lf 3359055) (lf 47830836371463) (lf 47830836371463)) (node (lf 1396146674501730326) (lf 16644333688) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7852466261) (lf 134156727763122)) (node (node (lf 157232243326990) (lf 3195253) (lf 157232243326990) (lf 157232243326990)) (node (lf 103366643826842) (lf 12483035194) (lf 103366643826842) (lf 103366643826842)) (lf 119311441764505) (lf 1024059))) (node (node (node (lf 11208417415) (lf 3522841) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 6912925767) (lf 16242221170) (lf 6912925767) (lf 6912925767)) (lf 126459139874978)) (node (node (lf 1812127763) (lf 3309875) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849681) (lf 11678277678) (lf 132503030849681) (lf 132503030849681)) (lf 183623408467982) (lf 132506789404873)) (node (node (lf 118207768879239) (lf 3473751) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617260679318) (lf 105565330604086) (lf 100617260679318) (lf 100617260679318)) (lf 1761367) (lf 139104933028083)) (node (node (lf 1368227) (lf 3449251) (lf 1368227) (lf 1368227)) (node (lf 35738221977629) (lf 12885688384) (lf 35738221977629) (lf 35738221977629)) (lf 14832787659) (lf 2072701))) (node (node (node (lf 1812062219) (lf 3490079) (lf 1812062219) (lf 1812062219)) (node (lf 4094042157) (lf 286750) (lf 4094042157) (lf 4094042157)) (node (lf 1646665) (lf 138553901154406) (lf 1646665) (lf 1646665)) (lf 1908965)) (node (node (lf 12013756563) (lf 3522871) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 12483584058) (lf 133603213631667) (lf 133603213631667)) (lf 132505178579089) (lf 16175194287)) (node (node (lf 10537361555) (lf 3375457) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136281) (lf 12214640694) (lf 66524279136281) (lf 66524279136281)) (lf 1540278906820018198) (lf 1693419988130267224)) (node (node (lf 434217) (lf 3383707) (lf 434217) (lf 434217)) (node (lf 139101174472861) (lf 138551351017536) (lf 139101174472861) (lf 139101174472861)) (lf 122060556353690) (lf 139104597278908)))))
set_option maxRecDepth 65536 in
private def p1816306 : Prog := (q (q (q (q (q (q (q (q (w 0x862194c14902c1 0xcae120821984fe 0x9fc120432d80d6 0x91e10a8246865f) (w 0x87c08482130489 0xcce13b82748663 0x5c408943358486 0x9d413b8260866f)) (q (w 0xcee0f181950673 0x78a19ec21904bd 0x8ba13ac21104ea 0x854110422f865e) (w 0xcbe05f80ec8443 0x87219fc0b10211 0x32a10ec23104da 0x874036423181ba))) (q (q (w 0xd060eb81ce843b 0x914131c26504c5 0x94613682508687 0x3a108c2110475) (w 0xb04007423b85a2 0xafe15f800e84db 0x41a0b7c16f066d 0x9fc11c42c18686)) (q (w 0xcde19a81e28473 0x8f21a2c2390481 0xd1e10f80cf0426 0xd260d081a303f5) (w 0x86c12ac27704a9 0x94e13f825284ef 0x3a1a5c2110435 0x85411942bb8576)))) (q (q (q (w 0x8ce0c58112842b 0xb7416d816b05d1 0xd36129825e85b7 0xc32109c213043d) (w 0x87e16e82f701ba 0xb4618d82d10105 0x89c05d820d0469 0xc0c1618082841b)) (q (w 0x1e403d80ec846b 0x6840d181fc8587 0xb0e16180830607 0xc360ce81a30399) (w 0x93a1a7c1d70399 0x75c0f3424f84fe 0xb14183808284ff 0xcc6198806e858b))) (q (q (w 0x72a15bc2b7001d 0x23a1a8c19d0346 0x68c0f4408f80ee 0x2bc08441e9833e) (w 0x88c13d8208815f 0x3ba13dc0810006 0x8bc083435381e6 0x824001422f8146)) (q (w 0x3cc08242098416 0x36c06e82908417 0x74c07981fe81b7 0xd5606e82a68523) (w 0x5f40c4c1890465 0x4141a280cc8467 0xd5e031817e868b 0x3ba1acc1d303c5))))) (q (q (q (q (w 0x37c17e420b8416 0x54e0a9811286b7 0x65a012c0250255 0x7e40ed435d8382) (w 0xd8605f80d686bf 0x65a1b1c0bf01e1 0xb040c84197833a 0x83610680808583)) (q (w 0xd96035827702b5 0x4be0c2812f02fd 0x742023c04700d5 0x940be4367817e) (w 0xd2c037402582fe 0xcdc082434b819a 0x5741a68194866f 0x9e013812a82bb))) (q (q (w 0x4f4036833d0329 0x2fc0e6412b805a 0x9661328258867b 0x58a11fc249047d) (w 0x1aa00cc1610032 0x9540ad416180a2 0x6c08e426584c2 0x7ea1a6c1ad035e)) (q (w 0x934085436983ae 0xdae02880cc849b 0x26a0cbc07d032d 0x1ec060409b80f2) (w 0x76e0d181da8183 0xd7a1aec07d06b9 0x6640da415582aa 0x7560cd81d4836b)))) (q (q (q (w 0x22205dc0750175 0x83c001408980e6 0x83e11180808007 0x202111c2250101) (w 0x8a40404225844e 0x42e125810a8103 0x9ba10bc249042d 0x9f4111422784fa)) (q (w 0x42e13e810a8447 0xa112c26b0449 0x974126400384ba 0x1de03b800e8453) (w 0x3a03ec07d001d 0x1ec007407980f2 0x926150800e80f7 0x3a125c2c7001d))) (q (q (w 0xb3c007424d859a 0x3e165800e84bb 0x20a003c0070105 0x34041400b8016) (w 0x20e0ce835c801b 0xb0a0aac1a302a9 0x5a4114426b81f6 0x1c03d422982da)) (q (w 0x8c04d407b8016 0x8de00182368047 0x742040c2290101 0x81a0a8c1cd02a2) (w 0xcd40f24229837a 0x70c05481b10212 0x1c15b41b1838a 0x412137c00b001a)))))) (q (q (q (q (q (w 0xb4c137427d848e 0x41414881e284df 0x94c12382a184e6 0x9a40da42b784b6) (w 0x1740c041b58446 0x15c0b24125824a 0x63c10342698236 0x99613281908587)) (q (w 0x34a030c06101dd 0xa4408242c7817e 0x7ee0dd81fa8523 0xb2e0d681230699) (w 0x9f202fc05f02fd 0x8a40cb427d81e6 0xb3e19c8190859b 0x17a169c05100dd))) (q (q (w 0xf403b405f829a 0x38c1744335802e 0xba60f682e481c7 0xb84006800b0575) (w 0x5fa19cc2e1000e 0x5240e8434d8312 0x27604e827a86bb 0xc6213dc1190225)) (q (w 0x1440ad41e983d2 0xd2e028834a86bf 0xa9a1b6c1490395 0x1c126436f8062) (w 0xafa126c3170016 0xafe179800b000e 0x1a1b8c2ad0015 0xdc41244373855a)))) (q (q (q (w 0x814012437186e6 0xafe00682be86e7 0xdc6156800d06e1 0x1c1bac00d04d9) (w 0xdd21bbc2f90132 0xdd617c80070016 0x5460e6815103b5 0x7f2167c2cf03c5)) (q (w 0x4ec0c941fd83ae 0xa940fa82b08327 0xde60a08112854b 0x1c005800d001d) (w 0x5cc0f3400f8626 0x4340d18111033e 0x5ce0e082068223 0xca21bdc13b0329))) (q (q (w 0x3403d4329831e 0x76e07d81da80f7 0x82215fc2f3057d 0x45c18f4127824e) (w 0x2c006825c8413 0xa212ec319000e 0x8c07740298266 0x4ce05f81508047)) (q (w 0x1f2179c16b0551 0x674003800b001a 0x660a48018863f 0x3c212cc25902bd) (w 0xec078437d80ca 0xb1c00b80d486ff 0x48c0a94017817e 0xac2091c16302ca))))) (q (q (q (q (w 0x4720a9c2b503da 0x1c03c411d831e 0xc7c0a842b1801a 0x7c4007415181ca) (w 0x7ce0f982be856b 0x92a1c0c0fb01d9 0xc44005800d000e 0x936006824c8497)) (q (w 0x5fa0d7c1bd035d 0x63c0a4812f0246 0xc4602880ce8247 0x1e21c1c0b1020d) (w 0x79a029c05300ae 0x26a03cc1a3033e 0x6fc10341e78106 0x10e02180c0870b))) (q (q (w 0x752060c13f06f1 0x4fe0f081e5029e 0x5060db8141038d 0x2ea0a7c0dd0209) (w 0xba417540bb846e 0xbfc0f682fa838f 0x8de032807683ab 0x2ee03a80390175)) (q (w 0xba616881ed001d 0xbae0f681eb0645 0xc2a191c31f03a1 0x642187c30f03da) (w 0x38c143419182d6 0xd6c14540e381b6 0xc403740db81b6 0xa2e00582b0850f)))) (q (q (q (w 0x2ea158c07900f5 0xd4418b435b818a 0xd7c13b82d286a3 0x8e01180ec84ef) (w 0x3c0f883170499 0xa1406e828283e3 0x2c03b80d2849b 0xcfa005c07b000e)) (q (w 0x3c2069c1930686 0xb92142c07b0516 0x7d4192437983ea 0x7d417d41ef83de) (w 0x7d418542ed85da 0x7d414e42ef85de 0x66c0cc81de853b 0xbee028833883bf))) (q (q (w 0xc2e18f834f03e1 0x4d20f7c1ef057d 0x7b419041b98372 0x37412e4321864e) (w 0x96411e43258672 0xa160bd828484b3 0xafe15f81f5001d 0x85412781b90145)) (q (w 0xafa0dcc26704be 0xde416a432784d6 0x2e006800a8673 0xc5a006c32706e9) (w 0xc7c0d1833d03d6 0x2e15f800b05a2 0xb4418f813305d5 0x75400580e503de))))))) (q (q (q (q (q (q (w 0x1ec1a7400b801a 0x2a072c31f001b 0x79c1b3400b8206 0x6ae0d581648267) (w 0x75614481f5051d 0x620f3c21d0145 0x6f40a04019831e 0x7ae08b82ae8283)) (q (w 0xb1210ec14902f9 0x8d412e828982d6 0x23e0478360851f 0xdf2157c37701e1) (w 0x3cc11740998132 0x8be07880ef012e 0x6040a1818704c9 0x5140e74185830a))) (q (q (w 0x9960c6817e828b 0xfe01f804103a1 0x5f2020c1d90289 0x6840e141458252) (w 0x1940c0417d833e 0x52c1ab41818252 0x960a280248297 0xb5a0a2c27b0651)) (q (w 0xd1c03540db81b6 0x386070820e8387 0xe0a0e8c347050d 0x45c0af41d98656) (w 0x9ee181828a841f 0x272162c02d00dd 0xdc01080130126 0x1bc03680a50146)))) (q (q (q (w 0x41c0638221042a 0xa82009c2470212 0x2f41bf40218482 0x1be05f837c806f) (w 0x4a049c0e301b5 0x2540da409d8062 0x2cc05a80e0812b 0x412051c107020a)) (q (w 0x4c13340a5865a 0x4e01880b10326 0x3b402e809703cd 0x7640364097845e) (w 0x8bc04b805d01e6 0x68410140978162 0x5d40e540b38346 0xcfc03582b2816b))) (q (q (w 0xa2a05ec2470442 0x2fc1b180c7861a 0xdc01e813281b7 0x6a404740098012) (w 0x35c06d803f0106 0x1605f80050012 0x2fc0e681a3000d 0x36c1038005046e)) (q (w 0x1605f831f01ae 0x88405e806b054d 0x260988200800f 0x1c201ec031012d) (w 0x7601a8033003a 0x1f4045809b006d 0x7c419a8367032e 0x1bc06381f08067))))) (q (q (q (q (w 0x5c16380d50066 0x294136401783e2 0x19411d824901f6 0xdd2019c05d01e6) (w 0x1ac10c8241020a 0x3cc07d837101b2 0x4140a882fe806b 0xa4c02382190482)) (q (w 0x7c401a8153060a 0x5c06c800f03da 0xcc02c805501e6 0xcbc1b1803700ba) (w 0x36400781ed03e2 0x7c40638045002e 0xd9c0bd8004801f 0x18c03b808d032e))) (q (q (w 0x3c06d836100ca 0x6ac0cb400583e2 0xafa007c35d0292 0x49409b4005800a) (w 0x95c110825100da 0xa6200bc15904b6 0x3f40304033853a 0xde0c7821c806b)) (q (w 0x25201fc18f0295 0x46c0cb40478332 0x63c0a4835d02ca 0x5840358235008a) (w 0x59c1ac405583e2 0x1660a48019039e 0x9a030c32303e1 0x5540ed8183021e)))) (q (q (q (w 0xd6a013c0ef01e2 0xc441b581e30022 0x5ac0c24011803e 0xe02037c2fd05ee) (w 0xba415f80fb04f6 0x1de0b582ce80e3 0xba2011c1730045 0x17410540838616)) (q (w 0x14412d8365048e 0xf4173408b86be 0xdbc13b403d8116 0x97201ec03d05ae) (w 0xd5415140838106 0x4840618046811b 0x9040f081e3020a 0x1cc05580b10666))) (q (q (w 0xcc41a5821b0432 0x144018828703a2 0x1de03b82dd011f 0x2bc05481410505) (w 0xb9c1338247013a 0xae416e80130322 0x69403b819b05b2 0x11c138813e8027)) (q (w 0x2ac0588333044a 0x86c03a80c5010a 0xb4c1a581d10662 0x1dc0cd801300a2) (w 0xc40d2811f03ee 0xb5c028806e8027 0x61c0ee801300df 0x3dc07c80468027)))))) (q (q (q (q (q (w 0xccc082810903ca 0x34c1338261048e 0xaa414a816b0322 0x61c00982a7053e) (w 0x4e0d2811f031a 0x724009817304dd 0x11e1a181908027 0x1de15382a9020a)) (q (w 0xb741848051041d 0x91412982630322 0x41403740958482 0x61c0ee8077012a) (w 0x140f8801306a6 0x50c04182bf00e2 0x5d40bb82e902f2 0xbec0c2401380c2))) (q (q (w 0x4c10f808d02d6 0x20c0ee8071000a 0x1840ba817702f2 0xc94147808a8027) (w 0x44c15682e105f2 0xba4002818b0026 0x77415f807102ae 0x1840a381430106)) (q (w 0x324040401383e2 0x23c082809f0336 0x21403980310662 0xa1c10c824103a2) (w 0x5ac17b406f80a2 0x9cc00882d280ef 0x96c1298221047e 0xbd403b815b06ca)))) (q (q (q (w 0x14407481f10392 0x8b408b808880ef 0xc03f831102be 0xe405d823904a6) (w 0x4141a2824100ea 0xbc02e80ef01e6 0xa1c1698161003e 0x4fa001c05101d2)) (q (w 0x8ac113810b0332 0x44c096806f0112 0x24407980c30166 0x4240828015022e) (w 0x904188836b02be 0x864199821104aa 0x1440fb80030436 0xc04045816d02d2))) (q (q (w 0x72403b808b02d6 0x20c15f807105d2 0x7c403081470286 0x55c16d40038026) (w 0x5415b8158802b 0x91c148401f83ba 0xdec09d82670676 0x74c09c833a805f)) (q (w 0x7ec0de81bb0362 0xe616b802f05ce 0x8a40b9803d04dd 0xb6c01c82dc807b) (w 0x45c17181dd02ae 0xb8416b8113003e 0x1c417480050006 0x1840a381430106))))) (q (q (q (q (w 0xf2001c01303e2 0x56408b82e3050a 0x20c15f82e9056e 0x43400980610286) (w 0x1c400282d70006 0x7740ab800505b6 0xa2404140038106 0x4404582f4803f)) (q (w 0x88411f827305a6 0xd7c1b2825b04a6 0x7240018051003e 0xafc074807103e2) (w 0xe03081430106 0xa9c159802f0551 0x6dc18f81ac8023 0x3040d881bb0226))) (q (q (w 0x9f40ff401f837a 0xcec0ca81d304ce 0xaa400f8281027a 0x56408a81eb0022) (w 0x51c0a1802104a6 0xc17982a7055a 0x184041807105d2 0x52001c01303e2)) (q (w 0x49a008c1dd01ba 0x28c09a804f0096 0x8841a9824f058a 0x174133825f048e) (w 0xb409e812b032a 0x774126801105ba 0x37416f82b905b2 0x714014801c8023)))) (q (q (q (w 0x2640df80b70576 0x5c015803104de 0x30411482e3022e 0xb840a3814d0286) (w 0xc405881b8802b 0x45c171817304de 0xdec12f825302b2 0xd400a82e70276)) (q (w 0x234172801105ba 0x7c415f81430026 0x374174806100e2 0xa1400280830006) (w 0x37403082e1057e 0xb6c00280830006 0xc0ee815701ba 0x9ba008c0050106))) (q (q (w 0x1741108287055e 0x5ac1af836504b6 0x4416b805105ee 0x1840a18003011a) (w 0x20c15f8071000a 0x74c0a481ce8007 0x9cc009c1e30023 0x560f88003046a)) (q (w 0x69400bc19706b9 0x8ac06580a10112 0x8d40e48223041a 0x7c200ec1f10006) (w 0x5e0018235002e 0x7040c7800f014d 0x74056826f002e 0x114024804d0056)))))))) (q (q (q (q (q (q (w 0x86411c806b00da 0x3dc07c80a9002a 0xc11a81050212 0xccc009400f83e2) (w 0xc11a800f0486 0x18c03e400f83e2 0x1ac022812300ca 0x8841ae801380aa)) (q (w 0x3c17881df04f2 0x7c40018235061a 0x3d40088336801f 0x460f88003046a) (w 0x194031811b00f9 0x1ac022812302ca 0x74c0f182790442 0x5241ae81cf032e))) (q (q (w 0x4400782d5031e 0x140018235061a 0xec03e400f83e2 0x5141a682330252) (w 0xca40b181970232 0x63c0a4835d0032 0x8d418682e90082 0x59c00ac1f10006)) (q (w 0x15403e400f801e 0x84c1ae806500c6 0x11411e82bd0246 0xb240e1823103ea) (w 0x3c03a80730572 0x140018235061a 0x9a403e400f83e2 0x5bc0c48181007e)))) (q (q (q (w 0xd7400a819702e2 0x37419c818f0292 0x8d418682e90126 0x7740f880050006) (w 0x46c12440178206 0x63c091816500ca 0xb3400340198292 0x88c000822b0112)) (q (w 0x33c0668091041a 0xa7c11f818f0206 0x18c00c40018556 0xa8c00080450246) (w 0xa940d2835d0392 0x3dc07c82470212 0x440f1833704f2 0x73c0cb816703a6))) (q (q (w 0xc340a4835d002a 0x7c40028003046a 0x1f2000c017001e 0x1540c6805f004a) (w 0xba419c82a50066 0x8d41ae8149031e 0x1e0f880050006 0xd414a8013052d)) (q (w 0x78c13c8221000e 0x540e7816703a6 0xc34174814906ba 0x7c40028003046a) (w 0x8a000c001002e 0x65c0c7804103b6 0x8d40a481cf06ba 0x1e17481f10006))))) (q (q (q (q (w 0xccc029809300b1 0x15408d821b02ca 0xa9c032806304da 0x5240c780ef01da) (w 0xc11a835d032e 0x77400382d703e2 0x9d2007c001000a 0x15402b821b0126)) (q (w 0x69c153826d02ca 0x7e41618025007e 0x65c0c782e9001e 0x74c00a816706ba) (w 0xc11a8149039e 0x77400382d703e2 0x19a007c001000a 0x7e4012817f0076))) (q (q (w 0xdca008c18f01fe 0x260a480370012 0xbbc0ea80df059d 0x240c3818b02de) (w 0x81c0d381650022 0x74c007833905da 0x540e7819702ce 0x40c7814906ba)) (q (w 0xc11a830d05d2 0x604181f1000a 0x16c17b80690209 0xa341238217000e) (w 0xb3c13c82ef0536 0x9941a0808303c6 0x61c091804502ce 0xc340b782e902fe)))) (q (q (q (w 0x402e818f025e 0x5240e781d3002a 0x1e0f88003046a 0x9c19c80df03a9) (w 0x73c0b780070126 0x54041812f0682 0x402e818f0292 0xba40018235061a)) (q (w 0x342000c1f1000a 0x6741b6400384b2 0x39c08040058312 0x14088830303d2) (w 0x75c0ee818d0312 0x1e08680e4800b 0x12004c18d0201 0x160f881ef000e))) (q (q (w 0x7c40f7834901c9 0x1ec0004005800a 0xb2c0cf807a800f 0x1e4003400f840a) (w 0xc7c000818f001e 0x2d41a4800c800f 0x7b418e400d83ae 0xac2007c1170412)) (q (w 0x1ea008c00102ce 0x4e409d832102fa 0xc3c102801102ba 0x3c0a981c700a2) (w 0x8d40038197001a 0x63c0008005017e 0x1e1b481f0800b 0x7c2007c36d03e1)))))) (q (q (q (q (w 0x7f40f84011867a 0x5613f81f08027 0x7c200bc0b503e1 0x340f84019861a) (w 0x1600281f0801b 0xab200ec047029d 0x79413c823f06d6 0xc64192828f0366)) (q (w 0x7e170823506ea 0x5dc1b880510309 0x3400380eb02ce 0x92c00f8013002a) (w 0xc5418381a1033e 0x7b418d80010172 0xd4400782350626 0x68c15a801105c2))) (q (q (w 0xb02006c2bf033a 0x5cc0c3826f0162 0x1c00280f302ce 0x6840cf8013002a) (w 0xc6c18a830706ea 0x16006831303da 0x3cc00e81870691 0xc4c0f6831b060e)) (q (w 0xdd418c82e1046a 0x3c00282bf0022 0xc6c181819d0346 0x8a2002c31303da) (w 0x6bc0d6801b023a 0x67c086819d037a 0xc02882ac800f 0x21c0078235022e)))) (q (q (w 0x441c282e104de 0x6405c80070496 0xd2400b83510286 0x68c00282b5033a) (w 0xe18183490012 0x1616881ed0625 0x10c1a840038006 0x2c13581f30032)) (w 0x403d80050006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1816306 : (runProg 5 (evenMask 217) (s1816306,get4 s1816306 0) p1816306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h31 h39 h55 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1816306 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3227 u125 125) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z3897 u79 79),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z4085 u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R (R u109 Z2326 109) u125 125)⟩,⟨⟨(R u1 Z211 1),Z3467,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1135,(R Z3962 u79 79),Z1135,Z1135⟩,⟨(R u34 Z1813 34),(R Z4158 u117 117),(R u34 Z1813 34),(R u34 Z1813 34)⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u65 Z450 65),Z3614,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1282 u90 90),Z3988,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2056,(R u127 Z2850 127)⟩,⟨⟨(R u109 Z654 109),Z3760,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1407,Z4043,Z1407,Z1407⟩,(R Z2217 u123 123),(R (R Z3093 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,Z3924,Z940,Z940⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z4135 u112 112),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,(R u109 Z2361 109)⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z3495,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1182,(R (R Z3972 u79 79) u112 112),Z1182,Z1182⟩,(R u109 Z1887 109),Z2633⟩,⟨⟨Z524,Z3620,Z524,Z524⟩,⟨(R u18 Z1306 18),(R Z4007 u117 117),(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R u109 Z2102 109),Z2912⟩,⟨⟨Z677,Z3794,Z677,Z677⟩,⟨Z1447,Z4048,Z1447,Z1447⟩,Z2226,(R (R Z3119 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z971 18),Z3938,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u98 Z1742 98),Z4142,(R u98 Z1742 98),(R u98 Z1742 98)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨⟨(R u39 Z320 39),Z3540,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1191,(R (R Z3976 u79 79) u117 117),Z1191,Z1191⟩,(R u98 Z1937 98),Z2647⟩,⟨⟨Z531,Z3684,Z531,Z531⟩,⟨(R (R Z1367 u31 31) u59 59),Z4016,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R u98 Z2151 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R (R Z826 u79 79) u112 112),Z3847,(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4057,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2258,(R u63 (R u61 Z3135 61) 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,Z3945,Z1063,Z1063⟩,⟨Z1780,Z4150,Z1780,Z1780⟩,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R u1 Z423 1),Z3572,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1235,Z3983,Z1235,Z1235⟩,Z2011,(R u61 Z2720 61)⟩,⟨⟨Z558,Z3722,Z558,Z558⟩,⟨Z1394,Z4036,Z1394,Z1394⟩,(R (R Z2191 u47 47) u59 59),Z2997⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z3864,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1514,Z4072,Z1514,Z1514⟩,(R u109 Z2309 109),Z3222⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3228 u125 125),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z3901,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1606,Z4117,Z1606,Z1606⟩,(R (R u109 Z2327 109) u125 125)⟩,⟨⟨(R u65 Z237 65),Z3488,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z3964 u79 79),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u98 Z1827 98),(R Z4159 u117 117),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R u65 Z452 65),Z3616,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u18 Z1293 18),Z3996,(R u18 Z1293 18),(R u18 Z1293 18)⟩,Z2064,(R Z2906 u128 128)⟩,⟨⟨(R u109 Z663 109),Z3762,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1413,Z4044,Z1413,Z1413⟩,(R Z2219 u123 123),(R (R Z3094 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z3925,Z961,Z961⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z4136 u112 112) u117 117),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R u109 Z2363 109)⟩,⟨⟨Z300,Z3500,Z300,Z300⟩,⟨Z1184,(R Z3973 u79 79),Z1184,Z1184⟩,(R (R (R Z1901 u97 97) u103 103) u117 117),Z2636⟩,⟨⟨Z525,Z3633,Z525,Z525⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z4008 u117 117),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,(R u109 Z2103 109),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z3823,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1479,Z4049,Z1479,Z1479⟩,Z2229,(R u63 (R u61 Z3125 61) 63)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3337,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u18 Z972 18),Z3939,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z4144 u117 117),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨⟨Z402,Z3543,Z402,Z402⟩,⟨Z1196,(R Z3977 u79 79),Z1196,Z1196⟩,(R u98 Z1950 98),Z2652⟩,⟨⟨Z542,Z3716,Z542,Z542⟩,⟨(R (R Z1389 u95 95) u123 123),Z4027,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u98 Z2154 98),Z2965⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z3858,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1500,Z4058,Z1500,Z1500⟩,(R Z2271 u112 112),(R u63 (R u61 Z3137 61) 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z3952 u112 112),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z1792,Z4152,Z1792,Z1792⟩,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R u65 Z443 65),Z3575,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1260,Z3984,Z1260,Z1260⟩,(R u39 Z2019 39),Z2793⟩,⟨⟨(R Z588 u16 16),Z3724,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1400,Z4039,Z1400,Z1400⟩,(R (R Z2193 u47 47) u59 59),(R Z3017 u90 90)⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z3866,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1530,(R Z4074 u117 117),Z1530,Z1530⟩,(R u109 Z2315 109),(R (R Z3224 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3260 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z3916,Z922,Z922⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z4123,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R (R u109 Z2328 109) u125 125)⟩,⟨⟨(R u65 Z238 65),Z3489,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z3965 u79 79),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1852,(R Z4161 u117 117),Z1852,Z1852⟩,Z2594⟩,⟨⟨Z512,Z3618,Z512,Z512⟩,⟨(R u18 Z1297 18),(R Z4000 u112 112),(R u18 Z1297 18),(R u18 Z1297 18)⟩,Z2093,(R Z2909 u128 128)⟩,⟨⟨(R u109 Z664 109),Z3763,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1427,(R Z4045 u117 117),Z1427,Z1427⟩,(R Z2222 u123 123),(R (R Z3096 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3324,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,(R Z3931 u112 112),Z963,Z963⟩,⟨(R u98 Z1737 98),(R Z4139 u112 112),(R u98 Z1737 98),(R u98 Z1737 98)⟩,(R u109 Z2365 109)⟩,⟨⟨(R u39 Z309 39),Z3505,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1187,(R Z3974 u79 79),Z1187,Z1187⟩,Z1905,(R Z2641 u123 123)⟩,⟨⟨Z529,Z3639,Z529,Z529⟩,⟨(R (R Z1364 u31 31) u59 59),Z4012,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R u109 Z2109 109),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z3830,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4050,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2231,(R u63 (R u61 Z3126 61) 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3339,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z983 18),(R Z3940 u79 79),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1746,Z4146,Z1746,Z1746⟩,(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨⟨Z403,Z3559,Z403,Z403⟩,⟨Z1199,(R Z3980 u79 79),Z1199,Z1199⟩,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2670⟩,⟨⟨Z546,Z3719,Z546,Z546⟩,⟨(R (R Z1390 u95 95) u123 123),Z4034,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u98 Z2160 98),Z2990⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z3860,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1503,Z4065,Z1503,Z1503⟩,(R u109 Z2303 109),(R u63 (R u61 Z3139 61) 63)⟩⟩,⟨⟨⟨Z172,Z3464,Z172,Z172⟩,⟨(R u18 Z1081 18),(R Z3956 u117 117),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1794 u97 97) u103 103),(R Z4153 u117 117),(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R u65 Z447 65),Z3578,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1273,Z3985,Z1273,Z1273⟩,(R u39 Z2020 39),(R u127 Z2837 127)⟩,⟨⟨Z618,Z3756,Z618,Z618⟩,⟨Z1401,(R Z4041 u112 112),Z1401,Z1401⟩,(R (R Z2195 u47 47) u59 59),Z3071⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z3868,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1536,Z4077,Z1536,Z1536⟩,(R (R u109 Z2323 109) u125 125),(R (R Z3225 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z3923,Z935,Z935⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z4134 u112 112),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,Z2329⟩,⟨⟨(R u65 Z239 65),Z3493,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1180 u95 95),(R Z3966 u79 79),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u39 Z1868 39),Z4164,(R u39 Z1868 39),(R u39 Z1868 39)⟩,Z2632⟩,⟨⟨Z519,Z3619,Z519,Z519⟩,⟨(R u18 Z1299 18),Z4006,(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R u109 Z2096 109),(R Z2910 u128 128)⟩,⟨⟨(R Z665 u79 79),Z3764,(R Z665 u79 79),(R Z665 u79 79)⟩,⟨Z1439,Z4046,Z1439,Z1439⟩,Z2223,(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3325,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z966 u84 84),(R Z3935 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1739 98),(R Z4140 u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨(R u39 Z318 39),Z3536,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1190,(R Z3975 u79 79),Z1190,Z1190⟩,(R u98 Z1936 98),(R Z2642 u123 123)⟩,⟨⟨Z530,Z3680,Z530,Z530⟩,⟨(R (R Z1366 u31 31) u59 59),Z4014,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R u34 Z2131 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z3843,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4056 u112 112),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2253,(R u63 (R u61 Z3128 61) 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3439,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z3944,Z1023,Z1023⟩,⟨(R u39 Z1763 39),Z4148,(R u39 Z1763 39),(R u39 Z1763 39)⟩,(R (R Z2537 u97 97) u117 117)⟩,⟨⟨(R u1 Z417 1),Z3560,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1218,Z3982,Z1218,Z1218⟩,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2679⟩,⟨⟨Z547,Z3721,Z547,Z547⟩,⟨(R (R Z1393 u95 95) u123 123),Z4035,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2170,Z2992⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z3861,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1512,(R Z4070 u112 112),Z1512,Z1512⟩,(R u109 Z2307 109),Z3177⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3465,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u18 Z1087 18),(R Z3961 u79 79),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1799,Z4157,Z1799,Z1799⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R u65 Z449 65),Z3579,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1274,Z3986,Z1274,Z1274⟩,Z2053,(R u127 Z2841 127)⟩,⟨⟨(R u109 Z651 109),Z3758,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1404,Z4042,Z1404,Z1404⟩,(R (R Z2196 u47 47) u59 59),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u18 Z891 18),Z3881,(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1542,Z4078,Z1542,Z1542⟩,(R (R u109 Z2325 109) u125 125),(R (R Z3226 u125 125) u128 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1816306 ok1816306)
