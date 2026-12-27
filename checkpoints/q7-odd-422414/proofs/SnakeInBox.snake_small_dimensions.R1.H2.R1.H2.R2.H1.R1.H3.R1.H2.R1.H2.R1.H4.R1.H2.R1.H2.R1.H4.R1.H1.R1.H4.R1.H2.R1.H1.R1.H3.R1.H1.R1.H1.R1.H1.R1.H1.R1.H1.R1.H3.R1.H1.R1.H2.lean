import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (lf 90119) (lf 3825639475) (lf 120960373571738) (lf 13825605710)) (node (lf 113811198697611) (lf 103366643826842) (lf 136904835915945) (lf 15704342563)) (node (lf 10537361555) (lf 15638012103) (lf 136905641320661) (lf 138553901154406)) (node (lf 127005875364007) (lf 114912858284177) (lf 3326223) (lf 127005875364007))) (node (node (lf 13355786375) (lf 16443154581) (lf 1135028616360984732) (lf 113259898847256)) (node (lf 12013707411) (lf 139100906021021) (lf 1062978719843958954) (lf 16241770610)) (node (lf 8117414157133615890572) (lf 15772262603) (lf 66528238960696) (lf 8117414157133615890572)) (node (lf 96218878664843) (lf 7852433491) (lf 3260715) (lf 96218878664843))) (node (node (lf 1138699) (lf 101167352135830) (lf 1053968771944571042) (lf 10469810204)) (node (lf 30238650343447) (lf 11953940565911115726914) (lf 893033) (lf 126456320278586)) (node (lf 10805805200) (lf 14832738507) (lf 68727329235005) (lf 10805805200)) (node (lf 15906218125) (lf 5570617367) (lf 3342663) (lf 15906218125))) (node (node (lf 86321394720907) (lf 136901614182553) (lf 57181517430822) (lf 15435874334)) (node (lf 6789122479188201341064) (lf 127007486189767) (lf 134156727894194) (lf 133054732320846)) (node (lf 1876137) (lf 114912858300615) (lf 1139544861982818492) (lf 1876137)) (node (lf 92487031301390908245950482) (lf 136354006204616) (lf 3244397) (lf 92487031301390908245950482)))) (node (node (node (lf 1335431) (lf 3825639445) (lf 6241820701) (lf 15704653930)) (node (lf 88520417992841) (lf 4094124085) (lf 1925227) (lf 16643981347)) (node (lf 12550627475) (lf 14027399305) (lf 134706483601589) (lf 136355683172466)) (node (lf 8486285992611741450374) (lf 1728595) (lf 3326235) (lf 8486285992611741450374))) (node (node (lf 11208417415) (lf 31339772796951) (lf 6241787937) (lf 128653061865496)) (node (lf 14161207443) (lf 1135011022027194524) (lf 7315742797) (lf 12214362166)) (node (lf 17594266632206) (lf 129206509461643) (lf 141303956283577) (lf 17594266632206)) (node (lf 129204227498123) (lf 7852499029) (lf 3277107) (lf 129204227498123))) (node (node (lf 2885902347) (lf 3825655861) (lf 827491) (lf 133051376877596)) (node (lf 2080563219) (lf 1745101) (lf 1990771) (lf 138550948364346)) (node (lf 417827) (lf 15906513101) (lf 68727262117948) (lf 417827)) (node (lf 11745444006) (lf 5503500310) (lf 3342667) (lf 11745444006))) (node (node (lf 774704907479523466) (lf 1531963) (lf 128108608413863) (lf 16912449566)) (node (lf 7969822190145161576584) (lf 113263121064070) (lf 68727597867123) (lf 15436914790)) (node (lf 1026919682631073954) (lf 936862535504150670) (lf 17249042680) (lf 1026919682631073954)) (node (lf 133602945179827) (lf 14967087259) (lf 3342709) (lf 133602945179827)))) (node (node (node (lf 89070240874630) (lf 12416622771) (lf 12839492372788570325020) (lf 85772107743256)) (node (lf 936836693155233928) (lf 68723570860061) (lf 58830449360938) (lf 12215238710)) (node (lf 3394471143134332141588) (lf 8560262142083443769480) (lf 9150688575524852891828) (lf 3394471143134332141588)) (node (lf 15637881001) (lf 16309199059) (lf 3260709) (lf 15637881001))) (node (node (lf 145137145552902) (lf 30790016876566) (lf 6174670880) (lf 10469228572)) (node (lf 7748434236364146507923) (lf 466977) (lf 139104127639725) (lf 126456051843126)) (node (lf 2214846493) (lf 5436448843) (lf 141303956185273) (lf 2214846493)) (node (lf 129205167022219) (lf 14832836821) (lf 3350935) (lf 129205167022219))) (node (node (lf 13624254603) (lf 8120639513) (lf 1876195) (lf 1335326)) (node (lf 3691241495) (lf 1630279) (lf 63779392733266) (lf 15704342595)) (node (lf 1466531) (lf 8707854109071898132620) (lf 139104664527069) (lf 1466531)) (node (lf 96218677297294) (lf 991321) (lf 3244381) (lf 96218677297294))) (node (node (lf 43432789794827) (lf 32989308665898) (lf 127558852591782) (lf 12215148598)) (node (lf 17044376608779) (lf 5973286983) (lf 68727329415221) (lf 16242221170)) (node (lf 1324114368157466630) (lf 1712209) (lf 3227907) (lf 1324114368157466630)) (node (lf 102816619585683) (lf 14967005387) (lf 10201727000) (lf 102816619585683)))) (node (node (node (lf 4764852231) (lf 12685090997) (lf 14832738461) (lf 11678187544)) (node (lf 5570224147) (lf 103916399665309) (lf 129207851638955) (lf 1425509)) (node (lf 8117288054694580748428) (lf 12175202411205714526218) (lf 66528306077785) (lf 8117288054694580748428)) (node (lf 58827831861259) (lf 133055135768722) (lf 3211559) (lf 58827831861259))) (node (node (lf 92919001391241) (lf 101717107859607) (lf 106993846205060452603936802) (lf 100066027552796)) (node (lf 99516339658901) (lf 680003) (lf 1135037413930598572) (lf 138550679928886)) (node (lf 270365) (lf 7315529805) (lf 1121530463204868280) (lf 270365)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 3260741) (lf 12684992683))) (node (node (lf 11476885643) (lf 101717107875993) (lf 1892455) (lf 548894)) (node (lf 83573018345606) (lf 6912860231) (lf 134706483716275) (lf 13825253454)) (node (lf 1417379) (lf 43985767317574) (lf 1153060609204256988) (lf 1417379)) (node (lf 63225878454323) (lf 8120901705) (lf 3309923) (lf 63225878454323))) (node (node (lf 113809185431691) (lf 103916399648939) (lf 7047274569) (lf 13825761358)) (node (lf 10404098780955983101962) (lf 7047159881) (lf 112434528969722038816768052) (lf 16913309820)) (node (lf 100616656707719) (lf 663631) (lf 3326211) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 122060556353738) (lf 1335440) (lf 6863008549520194945170))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094074931) (lf 122059885199514) (lf 1179749)) (node (lf 113811198697607) (lf 103366643761306) (lf 136904835670185) (lf 15704809578)) (node (lf 102814874558603) (lf 13490512009) (lf 136905641320629) (lf 133056611369066)) (node (lf 127005338427527) (lf 114912791199888) (lf 3244315) (lf 127005338427527))) (node (node (lf 10134610055) (lf 9002857885867424759956) (lf 1827023) (lf 10201374744)) (node (lf 14161191059) (lf 139100905971869) (lf 129207784521898) (lf 16644423800)) (node (lf 18144022454295) (lf 13758980235) (lf 66528238829624) (lf 18144022454295)) (node (lf 129204361732267) (lf 6241853525) (lf 3309867) (lf 129204361732267))) (node (node (lf 1812062219) (lf 101167352037526) (lf 1089997568963535010) (lf 15369207836)) (node (lf 2080579607) (lf 1679561) (lf 893009) (lf 128655343566906)) (node (lf 1335331) (lf 15906480331) (lf 68726792364093) (lf 1335331)) (node (lf 1062952877763674252) (lf 5906251846) (lf 3162443) (lf 1062952877763674252))) (node (node (lf 112709673787531) (lf 833265998702641304) (lf 56631426072614) (lf 15704342558)) (node (lf 7969714099905612644488) (lf 113812943986823) (lf 134156727763122) (lf 136353267253326)) (node (lf 1482925) (lf 122609439694991) (lf 2105567) (lf 1482925)) (node (lf 92487031319405306755432466) (lf 119311240331416) (lf 3285391) (lf 92487031319405306755432466)))) (node (node (node (lf 1204363) (lf 7852204085) (lf 8389369933) (lf 16241524850)) (node (lf 720655664502898824) (lf 4094124061) (lf 59380809351242) (lf 16644333688)) (node (lf 12550627467) (lf 15638143177) (lf 139104933028053) (lf 138554706460786)) (node (lf 8486322021408760414342) (lf 7718215763) (lf 3178789) (lf 8486322021408760414342))) (node (node (lf 13355901063) (lf 30239992635415) (lf 5973352481) (lf 133051108442136)) (node (lf 12013756563) (lf 499769) (lf 8389501005) (lf 113261912113206)) (node (lf 17594266599438) (lf 15772246155) (lf 136905641238745) (lf 17594266599438)) (node (lf 102816082649227) (lf 14564368595) (lf 3309875) (lf 102816082649227))) (node (node (lf 5033385995) (lf 3825655833) (lf 860261) (lf 136349911810076)) (node (lf 3691175955) (lf 1876173) (lf 64329148555347) (lf 13825065027)) (node (lf 811043) (lf 14027432077) (lf 68726725247036) (lf 811043)) (node (lf 96218677297294) (lf 1777753) (lf 3162451) (lf 96218677297294))) (node (node (lf 918828891648401546) (lf 33539064487963) (lf 127008828350631) (lf 1425443)) (node (lf 7969822190145161560200) (lf 126457260597382) (lf 66528306159701) (lf 15704342629)) (node (lf 1368103) (lf 999913480378728590) (lf 3162371) (lf 1368103)) (node (lf 102816485367955) (lf 14832787659) (lf 3252619) (lf 102816485367955)))) (node (node (node (lf 1105927) (lf 12685058227) (lf 16980353237) (lf 10200793112)) (node (lf 936836693155217544) (lf 4094074909) (lf 130307900334283) (lf 12483674170)) (node (lf 3394471143134332141580) (lf 1663051) (lf 9298262528114529304756) (lf 3394471143134332141580)) (node (lf 15637749897) (lf 14295916691) (lf 3309861) (lf 15637749897))) (node (node (lf 84122371432583) (lf 30239925518358) (lf 5906235424) (lf 10469269532)) (node (lf 46732801122323) (lf 4026990624) (lf 130307900154029) (lf 128655075131446)) (node (lf 2214846489) (lf 6241755211) (lf 1153058410180968664) (lf 2214846489)) (node (lf 6862972516324592599178) (lf 16443449557) (lf 3178821) (lf 6862972516324592599178))) (node (node (lf 10403045515) (lf 11511308765289750364184) (lf 1908965) (lf 1425438)) (node (lf 3691175943) (lf 5302198343) (lf 63779392733234) (lf 16241279043)) (node (lf 1859747) (lf 1695823) (lf 139104664527037) (lf 1859747)) (node (lf 1466419) (lf 729113) (lf 3342685) (lf 1466419))) (node (node (lf 43432789794823) (lf 32989308665882) (lf 127008761233574) (lf 12482723875)) (node (lf 32437673631771) (lf 7047028807) (lf 68727597867093) (lf 16643981413)) (node (lf 100617059377319) (lf 5436465229) (lf 3260675) (lf 100617059377319)) (node (lf 133603213631667) (lf 14967005339) (lf 10470162460) (lf 133603213631667)))) (node (node (node (lf 4764917767) (lf 16443187381) (lf 16980353181) (lf 100065759117336)) (node (lf 3422773267) (lf 139100906021045) (lf 129758144512202) (lf 1876142)) (node (lf 8117414157133615939732) (lf 12175328511995280900106) (lf 66528305946681) (lf 8117414157133615939732)) (node (lf 1342104577679573002) (lf 1744981) (lf 3309863) (lf 1342104577679573002))) (node (node (lf 110511187435657) (lf 100617327796375) (lf 106994141352965631956762658) (lf 102265050841116)) (node (lf 117108525703317) (lf 811075) (lf 1067481769849749676) (lf 113262180548666)) (node (lf 270361) (lf 5436448781) (lf 1153058409375531192) (lf 270361)) (node (lf 15906218155) (lf 5973368903) (lf 3293509) (lf 15906218155))) (node (node (lf 13624369291) (lf 136901614297257) (lf 56631493189671) (lf 13825064990)) (node (lf 100065692762246) (lf 5302181895) (lf 134706483585203) (lf 15369617486)) (node (lf 1482915) (lf 43985767317518) (lf 1153060609204256956) (lf 1482915)) (node (lf 32439284424723) (lf 8120901657) (lf 3342691) (lf 32439284424723))) (node (node (lf 96216999387271) (lf 103916399583387) (lf 8121032777) (lf 1876003)) (node (lf 10404224881745549475850) (lf 3837319128084159971336) (lf 112434676543674628493180980) (lf 128658296356966)) (node (lf 127005875314855) (lf 663629) (lf 3350935) (lf 127005875314855)) (node (lf 8929043885775664726162) (lf 999920077649821850) (lf 1425552) (lf 8929043885775664726162))))) (node (node (node (node (lf 1138823) (lf 7852171315) (lf 1810525) (lf 1876112)) (node (lf 927820697673220230) (lf 102816283967642) (lf 1049465172316979368) (lf 16241279011)) (node (lf 10537361547) (lf 14564335817) (lf 139104664576213) (lf 136355146301546)) (node (lf 127005875298439) (lf 114912791167120) (lf 3277083) (lf 127005875298439))) (node (node (lf 11208351879) (lf 1499191) (lf 6241853521) (lf 15369175064)) (node (lf 10403111059) (lf 139100905906333) (lf 1941613) (lf 16912859260)) (node (lf 17044242358287) (lf 15772278987) (lf 66527433523256) (lf 17044242358287)) (node (lf 102815948431499) (lf 7852466261) (lf 3326251) (lf 102815948431499))) (node (node (lf 2885804043) (lf 100617260679318) (lf 1089999767986790562) (lf 126454307012636)) (node (lf 3691192343) (lf 1745097) (lf 860241) (lf 133053390143546)) (node (lf 319523) (lf 13758980237) (lf 68727262249052) (lf 319523)) (node (lf 96218744414351) (lf 5906251798) (lf 3244363) (lf 96218744414351))) (node (node (lf 95118293082253) (lf 1116994424628740264) (lf 128108608643271) (lf 16241279006)) (node (lf 7969822190145161576596) (lf 127007083520135) (lf 133605831098546) (lf 138552290541646)) (node (lf 1876141) (lf 999913480378728646) (lf 2097374) (lf 1876141)) (node (lf 102816619602099) (lf 14967087315) (lf 3178869) (lf 102816619602099)))) (node (node (node (lf 1335435) (lf 7852236853) (lf 6241755165) (lf 16644178040)) (node (lf 936828446616682632) (lf 8389107771) (lf 59380809351210) (lf 16912449571)) (node (lf 837755303000948874) (lf 14564270217) (lf 139104933028021) (lf 138555109113976)) (node (lf 12416524455) (lf 7718199315) (lf 3195173) (lf 12416524455))) (node (node (lf 13356032135) (lf 30790016974886) (lf 6174736464) (lf 136349643374616)) (node (lf 14161240211) (lf 4094107681) (lf 13429788191944845590604) (lf 12214640694)) (node (lf 1318945) (lf 1053955576194228362) (lf 136905641238713) (lf 1318945)) (node (lf 129205167055019) (lf 14832804051) (lf 3326259) (lf 129205167055019))) (node (node (lf 5033517067) (lf 8120639543) (lf 893029) (lf 138548935098396)) (node (lf 30238650327047) (lf 1876181) (lf 64329148555315) (lf 1876035)) (node (lf 1368227) (lf 15906611405) (lf 141304224719037) (lf 1368227)) (node (lf 11745443982) (lf 729173) (lf 3277139) (lf 11745443982))) (node (node (lf 918828892453707914) (lf 33539064422427) (lf 127558852821190) (lf 1425571)) (node (lf 1269787) (lf 1646665) (lf 66528306159669) (lf 15705350250)) (node (lf 56628540137479) (lf 999913480378695822) (lf 3187075) (lf 56628540137479)) (node (lf 133603213615283) (lf 14832787611) (lf 3187075) (lf 133603213615283)))) (node (node (node (lf 1543626759) (lf 12148170901) (lf 14832803997) (lf 10200834072)) (node (lf 1204243) (lf 8389107765) (lf 130307900334251) (lf 1425475)) (node (lf 121508719763613) (lf 58829174317131) (lf 9298276040562678857908) (lf 121508719763613)) (node (lf 1044936279962468488) (lf 133604958691475) (lf 3326245) (lf 1044936279962468488))) (node (node (lf 110510650499207) (lf 101717107957927) (lf 1859683) (lf 10940022812)) (node (lf 86321931657363) (lf 581699) (lf 139104127393965) (lf 133053121708086)) (node (lf 2214846489) (lf 7315497035) (lf 1153058410180968632) (lf 2214846489)) (node (lf 8633859947400709554314) (lf 16443482325) (lf 3195205) (lf 8633859947400709554314))) (node (node (lf 11476787339) (lf 101717107974297) (lf 1941733) (lf 12214255646)) (node (lf 100615582834835) (lf 6912811079) (lf 63228495937586) (lf 16643981379)) (node (lf 160535408967714) (lf 44535523106831) (lf 139104664395965) (lf 160535408967714)) (node (lf 32439284441139) (lf 8120901657) (lf 3318163) (lf 32439284441139))) (node (node (lf 1216014781350232070) (lf 32989308600346) (lf 1908841) (lf 12483584058)) (node (lf 32437673615379) (lf 5973352521) (lf 68727597867061) (lf 16644874360)) (node (lf 96218610196615) (lf 5436465229) (lf 3285391) (lf 96218610196615)) (node (lf 133602945163411) (lf 14966939803) (lf 1179678) (lf 133602945163411)))) (node (node (node (lf 4765048839) (lf 12685058197) (lf 139103053717661) (lf 102264782405656)) (node (lf 5570256915) (lf 103916399599773) (lf 129758144512170) (lf 15436464230)) (node (lf 8117414157133615939724) (lf 13893214411) (lf 66527500640313) (lf 8117414157133615939724)) (node (lf 1342130965958639626) (lf 5973385299) (lf 3162411) (lf 1342130965958639626))) (node (node (lf 900812294115631238) (lf 828762948696850582) (lf 106994141370980030466244642) (lf 10469531676)) (node (lf 954862087519248530) (lf 630857) (lf 1135037413527748780) (lf 12483076154)) (node (lf 88521223381137) (lf 7315628109) (lf 2072701) (lf 88521223381137)) (node (lf 12684992653) (lf 5973368855) (lf 3342661) (lf 12684992653))) (node (node (lf 13624500363) (lf 136901614297241) (lf 57181517660230) (lf 827422)) (node (lf 1253401) (lf 6912794631) (lf 133605898215603) (lf 126457662455886)) (node (lf 1417385) (lf 43985767284750) (lf 1153060609204125884) (lf 1417385)) (node (lf 63225878470707) (lf 136903762026649) (lf 3309929) (lf 63225878470707))) (node (node (lf 113809185431687) (lf 102816351084699) (lf 13282196222757368004680) (lf 15435874339)) (node (lf 10404224882845061103626) (lf 14027399367) (lf 112434676557187076642734132) (lf 133056342933606)) (node (lf 127004935774343) (lf 663625) (lf 3178761) (lf 127004935774343)) (node (lf 8929061900174174208146) (lf 122060556353690) (lf 12214992950) (lf 8929061900174174208146))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 8389369941) (lf 15436218470)) (node (lf 79724190736521) (lf 1548349) (lf 1117020815994978472) (lf 16241680498)) (node (lf 12550643867) (lf 15638077641) (lf 139104664576181) (lf 138554169589866)) (node (lf 6715398561535624495238) (lf 114912656949392) (lf 3293467) (lf 6715398561535624495238))) (node (node (lf 13355835527) (lf 31339772796967) (lf 6241853473) (lf 126454038577176)) (node (lf 12013723795) (lf 851282596235411612) (lf 8389501035) (lf 102266795671606)) (node (lf 17594266632214) (lf 13893197963) (lf 141303956283609) (lf 17594266632214)) (node (lf 129205167038635) (lf 5973385237) (lf 3162419) (lf 129205167038635))) (node (node (lf 5033287691) (lf 1515577) (lf 1876069) (lf 128653330300956)) (node (lf 30238650327059) (lf 1876169) (lf 7248609360) (lf 136351925076026)) (node (lf 352291) (lf 14832771277) (lf 68727262249020) (lf 352291)) (node (lf 96218677297294) (lf 5906153494) (lf 3260747) (lf 96218677297294))) (node (node (lf 112710479126669) (lf 1116994424494424216) (lf 128108608643239) (lf 16643981342)) (node (lf 7969822186296669536392) (lf 127007486173319) (lf 2007157) (lf 15435874405)) (node (lf 1876149) (lf 8191291231262545068174) (lf 17249050873) (lf 1876149)) (node (lf 100617462112403) (lf 14967087307) (lf 3309941) (lf 100617462112403)))) (node (node (node (lf 1335443) (lf 4279914871868140961812) (lf 8389369885) (lf 16912613500)) (node (lf 936836693155233932) (lf 68723570860085) (lf 59380809154602) (lf 16912769148)) (node (lf 1286173) (lf 15638012041) (lf 136905641074869) (lf 1286173)) (node (lf 15637749927) (lf 12470512450370236071954) (lf 3227941) (lf 15637749927))) (node (node (lf 7305658333200028598407) (lf 30790016974870) (lf 6174736416) (lf 138548666662936)) (node (lf 14161436819) (lf 499745) (lf 139104127639757) (lf 15369420854)) (node (lf 2214846493) (lf 1679437) (lf 141303956185305) (lf 2214846493)) (node (lf 129204361715851) (lf 16443416787) (lf 3211577) (lf 129204361715851))) (node (node (lf 11476770955) (lf 8120639541) (lf 958565) (lf 286750)) (node (lf 2080563207) (lf 125358554317000) (lf 64329148424243) (lf 15435874371)) (node (lf 1400995) (lf 15906480269) (lf 141304224522429) (lf 1400995)) (node (lf 11745411214) (lf 729161) (lf 3342675) (lf 11745411214))) (node (node (lf 1171471) (lf 32439015923739) (lf 127558852821158) (lf 12214255651)) (node (lf 17044376608787) (lf 5436416071) (lf 68727329415253) (lf 16241279077)) (node (lf 1324087979878400006) (lf 999912930287337614) (lf 3195139) (lf 1324087979878400006)) (node (lf 133602810945683) (lf 14832722075) (lf 3219847) (lf 133602810945683)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 16980353229) (lf 10939990040)) (node (lf 3422740499) (lf 8389107741) (lf 130307900137643) (lf 13825851470)) (node (lf 6936696433977169445004) (lf 58829174300683) (lf 2039929) (lf 6936696433977169445004)) (node (lf 1400875) (lf 16309182611) (lf 3162407) (lf 1400875))) (node (node (lf 110511187370119) (lf 101717107957911) (lf 63229100089443) (lf 11678220316)) (node (lf 117108257235091) (lf 614467) (lf 1135037413930598604) (lf 136351656640566)) (node (lf 270367) (lf 6241787981) (lf 1153058410180837560) (lf 270367)) (node (lf 8633913990596238000266) (lf 16443416725) (lf 3227973) (lf 8633913990596238000266))) (node (node (lf 13624270987) (lf 136901614297269) (lf 2007269) (lf 12482723870)) (node (lf 100615582834823) (lf 56629748359175) (lf 134706483716307) (lf 16912449603)) (node (lf 1384611) (lf 43435743043599) (lf 139104127525053) (lf 1384611)) (node (lf 32439150206995) (lf 8120901717) (lf 3162467) (lf 32439150206995))) (node (node (lf 96216999387275) (lf 32438948806682) (lf 8121032807) (lf 13825064995)) (node (lf 32437673615371) (lf 7047094345) (lf 66528305913909) (lf 16912449637)) (node (lf 127005338443943) (lf 5436465225) (lf 3293443) (lf 127005338443943)) (node (lf 133603213598867) (lf 14161633435) (lf 1179683) (lf 133603213598867)))) (node (node (node (lf 11208302727) (lf 16443220149) (lf 139103053652125) (lf 10201096216)) (node (lf 10403094675) (lf 139100906021037) (lf 129758144315562) (lf 15704899690)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 66528238960728) (lf 8117414155484147122316)) (node (lf 102816082665643) (lf 6241820755) (lf 3244331) (lf 102816082665643))) (node (node (lf 900812294652502150) (lf 101167352135846) (lf 133606435250403) (lf 113260167282716)) (node (lf 1237015) (lf 696393) (lf 7315726417) (lf 15369453626)) (node (lf 10805805208) (lf 14027432139) (lf 68727329366109) (lf 10805805208)) (node (lf 15906349229) (lf 5973270551) (lf 3162439) (lf 15906349229))) (node (node (lf 7453250302387237781643) (lf 136901614280857) (lf 57181517660198) (lf 1875998)) (node (lf 119307280490633) (lf 98531217785703672605851654) (lf 134156727894226) (lf 128656685744206)) (node (lf 1482921) (lf 43435675926542) (lf 1153060608667254972) (lf 1482921)) (node (lf 63225610002451) (lf 136903761928345) (lf 3342697) (lf 63225610002451))) (node (node (lf 113811198713999) (lf 103366643826858) (lf 136904835915977) (lf 15436374118)) (node (lf 102814874558611) (lf 14564270279) (lf 139104933028083) (lf 136354877866086)) (node (lf 100617059360903) (lf 114912858316945) (lf 3244303) (lf 100617059360903)) (node (lf 1482805) (lf 122060556288154) (lf 12483428410) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1172387c37906b1 0x117a388c2b50576 0xb3a389c1450296 0xbf41b54715860a) (w 0x1c662b1871786de 0xdaa38dc0a50501 0x1c7e03f871d86fe 0x17ea390c43f08d9)) (q (w 0x10ca391c08300fa 0x11dc28f4725826e 0x1ca60fa80108e4f 0x902395c32507f1) (w 0x63c243472d848e 0x1cc619f87148e5f 0xe04167473386da 0x7d4120437f86fe))) (q (q (w 0x4dc331473581aa 0x16dc2f585e08e6f 0x742256c2c1095a 0x5fc12145e1835a) (w 0x7cc13f473981ae 0x1cf609b86608e77 0x1cfe32981ad0cad 0x1d06231816b0489)) (q (w 0x8fa399c73306dd 0x1d0e0bd84710322 0x1d160a881f70021 0x7842c585ed0b4d) (w 0x93411645a782aa 0x1d2610d85148e8f 0x1d2e27a828f0a8d 0x156a3a6c21103f1)))) (q (q (q (w 0x191a3a7c1b90376 0x11ba3a8c63f064a 0x13fc27147538302 0x1d5e15082808eab) (w 0x1d6608081050021 0x423adc68f0021 0x15ec2de46758cea 0xffa3aec5950582)) (q (w 0x7223afc417063a 0x115c2ac47618302 0x29406d476388aa 0x19c633880108ecb) (w 0x9123b3c1a10399 0x105c16747698302 0x1db61e886668ed7 0x5a23b7c3d10d6d))) (q (q (w 0x17bc2c64771831e 0x16a22d7c1550b5e 0x15d62c881e30aea 0x156a2c8c5b30581) (w 0x5a22d4c45508ae 0x1652347c6f90d1e 0x16f42bdc1550af6 0x14da104c2c10412)) (q (w 0x140c3b8459589fe 0x53429b853b08ae 0x1dce22b84e08ee3 0x16413f477588a2) (w 0x6b40e447778502 0x1dee0d6849e8ef3 0x12723bec4ff09c1 0x6040e7477f887e))))) (q (q (q (q (w 0x1e0e27f85328f03 0x11c23c2c32707f1 0xa2c32647878302 0xa2c3224789851a) (w 0xa5c383478b8d82 0x16bc129478d8c8e 0x19b400842538de6 0x19e633c80108b5f)) (q (w 0x19943c7c4370cc5 0x1e4e10a80bc8f23 0x137a3cac4190231 0x7323cbc45108ae) (w 0x1e6e04087998356 0x19120c4c14d0311 0x1e76360866101e6 0x1e7e22984570a69))) (q (q (w 0xf8616382cd07c1 0x1e8606a81f10481 0x127a3d1c3d10d45 0xe1a3d2c1b9037e) (w 0xdb23d3c2c50592 0x15404547a985ce 0x58c132404f809e 0x1fc2fa426582ba)) (q (w 0x1eb6253854a8f57 0xa023d7c37106d9 0x7323d8c2110432 0x17b42b547b3833e) (w 0x554001858b0f6b 0x1ee627486668f6f 0x19a23ddc16b08c5 0x15ac00147b98f72)))) (q (q (q (w 0xbf4175456b8ada 0x10822b6c36f06d6 0x93431647bd875a 0x93434847bf8496) (w 0x1f0e25385448f83 0x1b8a3e2c4a70915 0x114422147c7849a 0xc941b7444382a6)) (q (w 0x15402b84a28f93 0x1f3623b85248f97 0x7423e7c4e709a5 0x6b40e647d1832e) (w 0x139c143855c8fa7 0x1dae209876a8fab 0xff23ebc4e70ab9 0x87c2ac47d98212))) (q (q (w 0x6e40e647db8abe 0x1f7e0ee82728fbb 0x9d23f0c4a50abd 0x17b42e547e38516) (w 0x1f962f685c28b97 0x1f9e16083190b66 0x6523f4c4e90dc9 0x99a3f5c3030602)) (q (w 0xec416747ed8436 0x99e0ae82668fdf 0x14cc29d821b0a25 0x14dc0c884848fe3) (w 0x61c23747f38a66 0x6260c681888feb 0x16ca30bc6170021 0x1ed616080030f6a)))))) (q (q (q (q (q (w 0x76e0ea81db0f6d 0x1fc20abc1570021 0x9123dbc53308ae 0x7cc14247f183e6) (w 0x1fe63ae81548fef 0xba2220c4510881 0xed426f47fb85fe 0x1ffe1c883fd0ffb)) (q (w 0x14da400c32506c9 0x552401c5330322 0xd041fe45758aea 0x30c09348058806) (w 0x20260f984e4900f 0x902405c46b0885 0xbf4238480d83ce 0x10fc26f480f860e))) (q (q (w 0xfe402d832c9023 0x136c288481387fa 0x5bc2314815842e 0x85c10f827e902f) (w 0x206e07981269033 0x207602d805306d5 0x1c7240fc4af0935 0x552410c563063a)) (q (w 0x8343fc45938b26 0x15142a583a51047 0x209e0f984e0904b 0xa54414c20b0565) (w 0x20b614a882b8a8e 0x20be23c837d098d 0x10bc0aa83a50eb9 0xdec34c866b0d2a)))) (q (q (q (w 0x4dc329475d86fa 0x1a943ae85449063 0x1a8c1eb87f88ebb 0x19ac34a875d0ace) (w 0x10bc1be837b0d32 0x1d7414a854a8ebb 0x121a3aec6a50862 0xcac25148338a02)) (q (w 0x11dc22e4835887e 0x20e62b187f2906f 0xda441dc3710865 0x4d4219483d80f2) (w 0x20e41e583dd0c32 0x131a41fc69b0a02 0x4d4329484186f2 0x4c43ac86369087))) (q (q (w 0x141425e48458cda 0x10fc41a84df0352 0x10ca41ac2c90d36 0xde4219484786ee) (w 0x20e41d884009093 0x212e41a869b0a02 0x1e8c426c8490d2d 0x10540988636909f)) (q (w 0x213e42784010ca6 0x201a425c4231096 0x20e41ee86191086 0x194c076869b0a02) (w 0xb2441e838690a3 0x194c42887a3026e 0x21221c3c05306d2 0xf2c1ee86191086))))) (q (q (q (q (w 0x20d434d85011072 0x20f441b86a2907b 0x10d41c3869705b2 0xbac42580590946) (w 0xe1e19588350d3a 0xda441ac06f0255 0x194c09a883f06e2 0x20e41ee8619018a)) (q (w 0x1a6c28084df087e 0x20f616c83c686d3 0x186406283690d2e 0x1a7417583cb07ba) (w 0x140426f843f1072 0x108c42743698d36 0x210e207842e907f 0x212e31b86530262))) (q (q (w 0x1a9433687a30eb2 0x20fc05584e30a0a 0xda433683870022 0x18dc422884286d3) (w 0x1e8c20081010ca6 0x140428283b50d4a 0xda434881f509c6 0xda633683870022)) (q (w 0x1e8c3acc0d1078d 0x7d4348869d05b2 0x194c34b866d0022 0x137c27285010846) (w 0xe1e1c383690926 0x11b4239818f1065 0x137c211838705d2 0xda634d83690926)))) (q (q (q (w 0x1864211813b1099 0x140441c83cb07ba 0x96412143878d36 0xde4218483982f2) (w 0x16f62de82c0907f 0x194c422c1371091 0xe1c21187a30d2e 0x11b4016846e870f)) (q (w 0x141425e815d1066 0x2136164843f09be 0xda634d8369070e 0x1d121c3c0790bf5) (w 0xa342a3484f8362 0x7e400581b290a3 0x21562b4856490a7 0xd9242bc25d0a71))) (q (q (w 0x159242cc36b004e 0x1f04290485b8ace 0x7cc42886928f83 0x10ba3e0c4770f82) (w 0x4e43ae48518272 0x104c31b84a50aca 0xda41fc8405082a 0x1a8c3e086a486d3)) (q (w 0x139427385010a0a 0x12941b4849309be 0x9f40d943698d3a 0x61c19487288f83) (w 0x128c236846f05d2 0x10fc0ae81bb1066 0x1a6c42682c9097a 0x137c28284e50cda))))))) (q (q (q (q (q (q (w 0x20921b4c369087e 0x19ac34a842d105e 0x1a5c1bc869d0d32 0xd9442c82ea8e53) (w 0x8fa394c729104b 0x140c0b4825b0f76 0x1f0602c87c09067 0x1172426c4e50946)) (q (w 0x97429a885d88ea 0xf2c1f187590d22 0x194c34d84d90fe6 0x14ea42fc4350d3a) (w 0xf4c30c826110ba 0x5a434887590796 0x217c27185031066 0x213421a88370d46))) (q (q (w 0x108c34b865305b2 0x19b41fc84010ac6 0x1a74259834d0686 0x213634d8369059e) (w 0xb40bd884f10a5 0x1454240846d08de 0x1394251821702d2 0x12cc426843f09be)) (q (w 0xda41678343095e 0x1ca21b4c69b0cda 0xa341384729894a 0x214e4188430909b) (w 0x217242fc25d0c31 0x9842ec853b087a 0x140c2dd81690baa 0xf343f986190582)))) (q (q (q (w 0x1ca242ec3cf07a6 0x6cc0838637081e 0x19b426b84a300b2 0xcbc259834d07fe) (w 0xd2425786a50686 0xda434d8391059e 0x2186068812689af 0x1a4439484270ca6)) (q (w 0xf0c1a683ff01da 0xcbc412869705b2 0xd2425786a50686 0xe4416783890d3a) (w 0x135c42b869b06d2 0x11d41e986190796 0x17542ec843d08ba 0xf3c1e682c10b76))) (q (q (w 0x122434a83890786 0xb6434c866b0992 0xd2419788250d2e 0x1a6c1c882cf0686) (w 0x1a5a26bc69d06d2 0x1a8c23b8841104a 0xb3c1a1834909ae 0xda4252869b0722)) (q (w 0x17b42d944d78d3a 0xb3a394c2c10bae 0x108c26b48578722 0xf2c42e87a290c7) (w 0x218c34b82d90786 0x19ac34a832f0966 0x132434d86990cda 0x1a741b483890912))))) (q (q (q (q (w 0x1a6c42b84d70ac6 0x2a412044d786d2 0x11bc0c6853a90bb 0x12cc0b448638902) (w 0x21961d78503059e 0x219e21f88630a6e 0x1204434c17b08dd 0x140c0f484e090d7)) (q (w 0x217e42f869090db 0x12cc25187c107fd 0xe441678343069a 0x16dc16047c1887e) (w 0x11bc0be80108b6f 0x128c1ff848100b2 0x13841a1834d10ca 0xe441cb87c1059e))) (q (q (w 0x10fc1b4869b0cda 0x11d4263417d89ae 0xf0c168846d0f83 0x135c21f8389094a) (w 0x5a2432c37906d2 0x218c433861904be 0x12cc43283cb07a6 0xe4421182cf0d2e)) (q (w 0x1a6c336817d0ac6 0x5f626b843f06d2 0x11b4237802d05d1 0x219e173847290cb) (w 0x1cbe236872f08e5 0xda41c487a30785 0x10fc0be872f05a2 0xa020bec69b09ae)))) (q (q (q (w 0x13fc2ac4369843e 0xa3413a44d78ace 0x10c4098865290df 0x18dc412869706f2) (w 0xfe42028419068e 0x21c634d82cf0642 0x1a94439c76b09ad 0x205c00b846290eb)) (q (w 0x17542ec859b087a 0xf3c1e682c10b76 0x19ac34a842d06ba 0x205e1bc82d90d32) (w 0x152243bc18f0909 0x11c18d487989ce 0x17b4387835d0b86 0xf342d9c2c10b66))) (q (q (w 0x1a541bc8759079e 0x1a7416c84890d32 0x69c41984e28b87 0x3b4437483383e6) (w 0x1a4c40b84050802 0xb642e186911066 0x1a5c3298435032e 0xc84211849b093e)) (q (w 0xcbc24484c90cda 0x1a740be869b059e 0x1a6c0be887510e2 0x16ee2dd82c08b87) (w 0x145240bc3790859 0x20ce26f84e5042e 0x209434b87a3102d 0xc841fc8405068e)))))) (q (q (q (q (q (w 0x20962e1869b059e 0x1a5c21a82d908b9 0x209419084230936 0x5f42e186a308ee) (w 0x170e34d82cf0d3a 0x1a4a412c10b0805 0x65c076827d04ee 0x21c60e9849f0806)) (q (w 0x1a5c43ac2d90e1d 0x21c4189832510f7 0x1a740be850109c6 0x30c1e3487d8b86) (w 0x1fcc1e583dd0c32 0x21fe34e82d90d36 0x194a440c0d1045d 0x158c211869710fe))) (q (q (w 0x21f62e1850110fa 0x1a7243fc8370d39 0x12ac26348838e4e 0xee605d83b8910b) (w 0x2212443c4130ab1 0xb6441b488586f2 0x1a5c19288709113 0x138c34e817d1112)) (q (w 0x21f435184df086a 0x1cac189887a90e3 0x170c43883b507f2 0x21fc35145c38d3a) (w 0x10d434e869705b2 0x21f42e1842309be 0x139c3d188828b87 0x170e43e86a30b86)))) (q (q (q (w 0x7d40ae84870fe9 0xb9c3a280110366 0x21c619082ce8feb 0x1a5a43dc4750a3d) (w 0x1cbc16883130e1e 0x19b439787f50d36 0x1dfc280805d0d36 0x10fc24d84df09ca)) (q (w 0x1a6c43885c302fa 0x170c0be843f0936 0x904014823e8b87 0x1e4e05087928cdb) (w 0x7f2220c1530881 0x5340c341fd82a2 0x144622b8510830f 0x1112289c4570a25))) (q (q (w 0x5440fd444582a6 0x6ce0a781b283f7 0x6d20dbc14f036d 0x5340c541b5829e) (w 0x7e60a881f88317 0x14523a4c4570e91 0x115425d451588ae 0x121622984848977)) (q (w 0x12f2243c453090d 0x115425b44bd88aa 0x12e622a84b8896f 0x1d323afc4230ebd) (w 0x115c40a474d82a2 0x6760a3819c8feb 0xc6a27dc44f09f5 0xadc18c431b856e))))) (q (q (q (q (w 0x11f6225847c8633 0x13e227ec44f09f9 0x5240f144f9889e 0x7860a481e083c7) (w 0xe3a0b7c14502dd 0x51c0cd438f8572 0x5c60a281708337 0x10ea16fc2b505bd)) (q (w 0x52c21c443b8296 0x10f60a5843c8873 0x20e23c2c4230f09 0x108c395481581ae) (w 0x169e0a485a68e57 0xa129c68904a5 0x15e400145778aee 0x15be2b780028af3))) (q (q (w 0xa2b8c5710005 0x162c0aa40038ae6 0x162e2c681548ae7 0xb020aac58f02a9) (w 0x16e4160458d8b6a 0x163e2f685d68583 0x165a2dac5ed0b7d 0x17b42ce45978bda)) (q (w 0x15be2f7856e8b3b 0x16322c5c5ef0b15 0x17ac2b8458d8bde 0x5562f581548ae3) (w 0x16822dbc5eb0b6d 0x178c2e345a18bc6 0xe2f180028b73 0x161a160c5e30581)))) (q (q (q (w 0x17542bb45878baa 0x16ee2ea85ba8aef 0x16222c0c5b10b01 0x16c42d245898b62) (w 0x16b62d885ac8b4b 0x422bcc5b10af1 0x56c008414d829a 0x54e0a9801082b7)) (q (w 0x420a1c1430021 0x544008414f829e 0x5660ac801082a3 0x422d8c6510021) (w 0x1a1c00845bf8cfe 0x175631a80108b8f 0x422ebc68b0021 0x17e400845e38d06))) (q (q (w 0x2600481688023 0x5a2006c00d02d1 0xaec21d400f801e 0x10e615d843882d3) (w 0x5a221dc2bb0879 0x112421c41698892 0x10ee224843a8873 0x1fd221ec4510889)) (q (w 0x215c2e14445875e 0xc8442b45eb8d36 0x5422f6c5c30d36 0xaca2f7c00d0012) (w 0xbd43fc45f98516 0x19460dc82a88c6b 0x1ff22d5c5770b55 0xebc272467f875a)))))))) (q (q (q (q (q (q (q (w 0x4a4329468389c2 0x15740df84ba8d0f 0x1fd63e2869e8d17 0x1ff606780c90af1) (w 0xb4c3da48398256 0x1ddc0da485785b6 0x21f62bc85ce836b 0x3400780090b5d)) (q (w 0x22263d6869e90ff 0xc62445c1d30e59 0xe241fe488d809a 0x22461e280ed111f) (w 0x12f2449c3a90ff1 0x225e25188958376 0x3141e248998936 0x156425284c69137))) (q (q (w 0x227e012814c913b 0x16ba2eec5bb0bb9 0x22861fb881d10b2 0x131a451c4ab0ff1) (w 0x1a2c2ac48a5894e 0x21fa453c50b0d17 0x15642ae84b10432 0x1a6c28588030a6e)) (q (w 0x217e430885e9153 0x144244cc3251131 0x14462ac855f043e 0x164a43fc69b10fd) (w 0x1cc3da48ab89da 0x107420f82ce915b 0x22be1bc8852883b 0x194a458c3cb102d)))) (q (q (q (w 0x22ce1bc87a30e4a 0x20ca45ac2170501 0x541af48b7887e 0x126a45cc2db078e) (w 0x82c27d48bb887e 0x138245ec51f0a4a 0x186245fc1e90a0e 0x5ec12148c1827a)) (q (w 0xcdc19983589187 0x11c00a8578918b 0xe3a463c35d06b2 0x23261e183c70132) (w 0x2641c788c70b9d 0xcb204cc3c3078e 0xb4c04c48cb8686 0xbb416048cd86ee))) (q (q (w 0x23241c485cd0b86 0x1a8434a86990786 0x16dc2e884108583 0xd64023831a8b9b) (w 0xcf425645d186ba 0x233e23b84ad898e 0x234619e83330915 0x1f0a469c57b0bbd)) (q (w 0xb0c25e48d589d2 0x22ec251817d0376 0xc0423748d7887e 0xc4c43a48d988e6) (w 0x2376083828091b7 0x212a46fc21f0a29 0x1c43da484b820e 0x238e10981fa91c3))))) (q (q (q (q (w 0x8ba472c2850506 0x7b427048e783a6 0x40c14148e98a0e 0x23b605a80b091d7) (w 0x23be1ff80ad0731 0x23c605280ab0481 0xb6423a846d0d39 0x2314263843505a2)) (q (w 0x15221bac37511a2 0x1c8434e451b8a36 0x126c0d384bc91e7 0x16ec45548f58946) (w 0x23be47783f89157 0xcb41ff48f78686 0x23ee0f9823e91f3 0xaca47ec29f10fd))) (q (q (w 0x17a23eac5230faa 0x105416748ff8af6 0xd3444a44198832 0x67244ac49b0946) (w 0x16ca0aac1550b3e 0x21d41e782d90666 0x11f22cfc3a306f2 0x101c20585dd8bba)) (q (w 0x131c218843305f2 0x240e20784309203 0x11bc236802d030d 0x90c10881fc920b) (w 0x3241e44907848a 0xdcc4704909871a 0xd641af838b06ee 0xb6445c89090786)))) (q (q (q (w 0x17441dd84d09173 0x16442c787e50872 0x10c41e683cf0a7e 0xde448084ab0e4a) (w 0x11fc23648e1826e 0x1a5434c88e09217 0x122432986a10a2e 0x238645984590d4a)) (q (w 0x243620383cd0859 0x243e23682ff10c9 0x24461ef83dd059d 0x1a64417882d0ff1) (w 0x22b2416c66b0d2a 0x22e41af83cd00e2 0xdcc1bb82d91212 0x12f419785d0915b))) (q (q (w 0x128c2b881bb0b8a 0xc4c03880730936 0x24241bc887506ba 0x238434e844305b2) (w 0x194c350866b0d2a 0xd1c38a48b98912 0x86443f47158762 0x13441dd872491c3)) (q (w 0x14cc23684e7086a 0xd6416782d108fe 0xeee34d83130642 0x1e9625887a50abd) (w 0x14ec286826110fd 0x186425684750a66 0x10cc1d183d3079e 0x14f434a86990862)))))) (q (q (q (q (q (w 0x12b63d281370ace 0x22a424486a10776 0xeee45983790ace 0xeec422c3cb1089) (w 0x21d418984ac8777 0x22cc1bc85670912 0x194c1dd869d108a 0x4c421843bb9172)) (q (w 0x101420d83790c6e 0x194c45c83bb095b 0x1a6409b89008777 0x22e622c85170d2a) (w 0x1772480c28d0565 0xff2489c4c705f2 0x129c45c49158202 0x1a7c45986a506f2))) (q (q (w 0x13c40ec84d2922f 0x1a642d2857b0336 0x13bc2a249198cd6 0x123448c85bd080e) (w 0x129c18b8315105e 0x10dc34a86990fea 0x1a9448b869d0d3e 0xeec32984ef8d42)) (q (w 0xb644568358922f 0x3b4403885e915b 0xe2445683130802 0x14ec29984e709a2) (w 0x1a6416c845d08ea 0x22cc2b3866b0d2a 0x324463485f886e 0xa7c349881b077e)))) (q (q (q (w 0x17342de850d10fe 0x129425485590abe 0x14f433586950d32 0x1772456c3a30ace) (w 0x218c45684c706ea 0x145c34a8699079e 0xe8c45984590ace 0x245c1bc84330862)) (q (w 0xeec34f8653087a 0x217a1bac653026e 0x1a841ba869d026e 0x245c1dd869f0ca6) (w 0x11d4295889c86eb 0x95c29a452b8ace 0xdd242fc5670a1a 0x13ba1bac653108a))) (q (q (w 0x194c1dd8375095a 0xeee190881e86eb 0x159c286829b0ab9 0xa0c05581fa895b) (w 0x15e42e444ef84fe 0xd742e8807100e6 0x66a40fc2d91212 0x14da2cec5730b3a)) (q (w 0x87c289484584ae 0x12c4152855e913b 0x245e12d853a915b 0x246615182a510fd) (w 0x1fea25ac4b50abd 0x10fc487491b8056 0x21162818844923b 0x17b623f85ed11ad))))) (q (q (q (q (w 0x157248fc39709c9 0xafc23e4921837e 0xd0c1fc42bf89f2 0xde42954923869a) (w 0xd1e1a382ce8a57 0xa02492c25d0a6d 0xb641e1492783e6 0xc8445d869d1253)) (q (w 0x170c0be85eb0712 0x170e1bc88a482fb 0x11d4185817d0d3e 0x2620bec3750796) (w 0xde416c8817080e 0x132433586951257 0x5f448e869d0796 0x138a0bec35306ea))) (q (q (w 0x177248ec50303da 0x205c486840b119a 0x23361bc85c31256 0x1a64352817d0d3e) (w 0x132428b866b0d2a 0x5f61e588b306ea 0x98430c813b0565 0x14d4123821910fe)) (q (w 0x157414381bf0a56 0x159c458840509ae 0x22cc1ba817d09fe 0xb4416c88f282fb) (w 0x1a742cf892a8a57 0x1a642e1869f0bda 0x1a94264866b0d2a 0x11d41ba88b3115e)))) (q (q (q (w 0x17141e785b68b3f 0x122429585d10582 0xb0626486950d32 0x20b2295c2950af5) (w 0x129c4668913084e 0x1a641bc82c10d3e 0x132428b866b0d2a 0x22bc352840b080e)) (q (w 0xb062cf83751166 0x23f22cfc0650115 0x6fc47045ed8432 0x22bc20284d70aba) (w 0x159c27f88030a6e 0x22cc1ba817d0582 0x225416488ee82fb 0x20c421742c19132))) (q (q (w 0x13602687e686eb 0x1a1a3f3c3ab0e55 0xc74477482d80de 0x100c076868690ff) (w 0xb4403783c30712 0x6ca343c36506d6 0x142c3f948af8376 0x1e42d7450b858a)) (q (w 0x81427e47f380fa 0x17ea102c4d109aa 0xf4c44d48b18fe6 0xfe41c987f29137) (w 0xb3a459c36b11de 0xb2443f48a7914e 0x233618987f490ff 0x14e2470c0a70501))))))) (q (q (q (q (q (q (w 0x1d72479c4e7048e 0x1d7634f84a71062 0x20e247ec3710861 0x18dc489c12901e2) (w 0x16f445984190ca6 0xf34218837b0bf6 0x1a6434d842f079e 0xdac037866b0d2a)) (q (w 0xb02459c17d0d2e 0xb8445942c1864a 0x1a5c19283651062 0x1d7435248b382fa) (w 0x24ae1c085fa8ebb 0x110c41888fd1165 0x15942b3875d0582 0xda23aec17d0d2e))) (q (q (w 0x3b441648b3842e 0x24b620c83fe905b 0xf141e1801b05bd 0x128c02a836a8037) (w 0xec43f3492f8652 0x24c622285608fcf 0xffc450c0ad1141 0x1cba499c3250e56)) (q (w 0x1e8c1ba49358616 0x13ac455475d8eba 0x1a64441837d06f6 0x4aa455c66b0d2a) (w 0x1314292493781a2 0x24ee10085a69273 0x16ba49ec395059d 0x17a415f493f85c6)))) (q (q (q (w 0x834263857b0bbe 0x16ec2f384f8857f 0x25061a488a08bbf 0x1fba4a1c01905bd) (w 0xb441e149458682 0x235e19288d6928f 0xdec3fcc37d0ff1 0x1c8418383649293)) (q (w 0xc941dd85eb05c2 0x22c41b643bb887e 0x8341bd85de8bd7 0x129c4448545057e) (w 0x1a5434c88d70d3e 0xf3c22c84c90cd6 0x5f434b86a5079a 0x22c647f84f8857f))) (q (q (w 0x235e2a2820d074a 0x252e10683a50bbd 0x15124a6c50109bd 0x20024a5c54b1296) (w 0x176421d845d05a2 0xdec4a585bb097e 0x122434a869906e2 0x132442983cd079e)) (q (w 0x12fe0be86970d3a 0x17661cb81090805 0xdd435282bf097d 0x235c44442bf8eba) (w 0x1a9415f869f094e 0x1d74264866b0d32 0xafe351885b06ea 0x8bc11680d302e1))))) (q (q (q (q (w 0x1c7618f871c897f 0xdd415f85170f45 0xdd60fb8284857f 0xafc0be84230d2d) (w 0x179e2dd85e6857f 0x1fd4246882f0099 0x5f434a8699086e 0x4aa026c69f094e)) (q (w 0x4a23aec3c71286 0x66407b848f008e 0x16d43fe875c8feb 0x10941be85bd0b22) (w 0xdba3aec40b080e 0x16bc3f987fd85ce 0x110c05681050f4e 0xc9416083ff11de))) (q (q (w 0x1e9e21189330e56 0x1a4c1e1884b111d 0x43fa85b505be 0x10cc1be875d0b22) (w 0x101433586950d32 0xafc211840b080e 0x6253817d0d2e 0x421288b90f45)) (q (w 0x1a7c02684a70d3a 0x10140be86970f4e 0x103c31b840b080e 0x635286a1057e) (w 0xafc202883b1265 0x1360be86970846 0x194a3aec1990921 0x61443340018002)))) (q (q (q (w 0x5a446686868f4f 0x5f434b842308b2 0x1fd61cb89148d0f 0x1a1a425c2e708e1) (w 0x10cc1b8837d0e52 0x101c02686950d32 0x1a9400084c90816 0x23040484687857e)) (q (w 0xb3c1e280350186 0x1a6c1fe87ff0712 0x4a40228074806b 0x16bc329803501da) (w 0xc4c193831d091e 0x232416882dd06ce 0x16443f985810b96 0x129c1be85fb0b7a))) (q (q (w 0x102c20386950d32 0x1a5c21187f50992 0x1014207863702fa 0x1a7c21983710882) (w 0x1a9415f8001009a 0xc4201ac6870d3a 0xdc25387c11256 0x1a7c2d782cf05c6)) (q (w 0xc94193831d0722 0x1a9434d83ff07fa 0xde0be86970846 0x9dc13a828f03c1) (w 0x3240948579008a 0x4c2d6812701a2 0x41434985af0ca6 0x186401b80ed020e)))))) (q (q (q (q (q (w 0x10941e783d30b7a 0x13243fa80350796 0x102c31b84230002 0x1a64352840f080e) (w 0x5f434b866b0d2a 0x11b2000c2bf080a 0x16d400d4035926a 0x1a64219837d0b22)) (q (w 0x14ea00dc17d0d2a 0x786240803784c2 0xf2c3d185671151 0x1014192804d11de) (w 0x5f434b8423057e 0xb8448543678002 0x1f8a2dac8a70b5b 0x33c34980750332))) (q (q (w 0x16bc32981090252 0xb441738581078e 0xdf41b685bd0b9a 0x10cc4168371066e) (w 0xe2c3c283fd01da 0x101434a86990712 0x4211853d057e 0xd9c34f817d0d2e)) (q (w 0x6fc3eb45818d42 0xb14288851f0976 0x1a8c23684750e5e 0xafc202869b0b6a) (w 0xc741b3843d0002 0x5f434b842306ca 0x144641d8581128e 0x6c23684eb10f5)))) (q (q (q (w 0x10cc1e1833705a2 0x160428885670d46 0x10f422c8001057e 0x1e8a00dc6a106ce) (w 0x108c000801b10b6 0x159200dc17d0d2e 0x5f434b83678846 0x1a8c45584328a23)) (q (w 0x6c00085110ace 0x130c245401b8d42 0x159c3d145818626 0x6e00d80010a22) (w 0x139c27f88830d45 0x16d6127857a8a23 0x1482335c9390865 0x2504491420d841a))) (q (q (w 0x15740df84bb0ebe 0x108c1dd84ff09ae 0x1d7c45083f88777 0xff2343c423063a) (w 0x17ec3f98397105a 0x1a1c16782e106da 0x415f84050d36 0x5f434b84230036)) (q (w 0x16bc17385ea8d27 0x1e141fe84e30156 0xafc20286930722 0x5f434b84230036) (w 0x20ec34945eb9076 0x6c00085eb0a0a 0x1e8c2b383ba8bd7 0x10140be86970bd6))))) (q (q (q (q (w 0xeee00d8001057e 0x6fc25d83490d0d 0xafc20285590aba 0x4026817d0d2e) (w 0x17ac1dd85108bd7 0x24fa288c0010036 0xe0438c836d064e 0xe5c3f98821059e)) (q (w 0x17ae211869b0722 0x16bc1c082e306d9 0x141405582cf0fe6 0xff426f84e5063a) (w 0x17ec2f583f90f0a 0x1a6c02684410a22 0x400d82bf080a 0xeec0be86970846))) (q (q (w 0x17b40df82a6809b 0x18642ae891904be 0x135c2b388030a6e 0xf2c3d183d309fe) (w 0x1014000801b009a 0xa02000c831057e 0x141c2ad401b8e8a 0x1ae1a2806a809b)) (q (w 0x5320bec43f0e5d 0x110215fc0290152 0xeee0d681cf0306 0x1aaa288c05d0399) (w 0xe9c10445af86f2 0x44608981110676 0x1ada089c1370ca9 0x6b4142420984a2)))) (q (q (q (w 0xe9e21f84a28677 0x152a2f5c1970399 0x15e22f6c4c3081e 0xaca2fdc0f501ee) (w 0x152230cc24f052a 0x152614a82b30416 0x1a1e14182130509 0x1abc007800d0ce1)) (q (w 0x1a5e08382828d27 0x1a66348807f0bf9 0x137a349c0090d25 0x73a34dc3b30756) (w 0x6bc02f469d80f6 0x1a9621f869a8d3f 0x1572394c08106dd 0x2b41fc472f8426))) (q (q (w 0x5dc237478587fe 0x1f0601481ce8f47 0x1a4a2f3c5e71179 0x7dc14046938d5e) (w 0xa8407f811a8faf 0x22ec21f88968fc7 0x243c18582ce8fe7 0x1382410c43f0d4a)) (q (w 0x722416c1ed0a06 0x2ac13f483182ee 0xb8416748538506 0x72a441c75f10f7) (w 0xa44318488982d6 0x225e3b583fc8523 0xaa2450c21703f5 0x5ac0e748a98426))))))))) (q (q (q (q (q (q (q (q (w 0x22e605381509157 0x100c1ff83ad068d 0x85c0fc42fd85fa 0x71a1a3c4e509be) (w 0x6ac47248bd82fe 0x23360d781cc9183 0x90a46bc17f039d 0x5340e8490b8302)) (q (w 0x63c0c34919829e 0x12f20c3c46d08e6 0x22bc24d492b869a 0xc2c23848af8946) (w 0x24d624285349267 0xdaa49cc2d108c5 0x8b217ec36f05fa 0x155444e493f83ba))) (q (q (w 0x22760df84bc8aab 0x2506012802708e5 0x138a4a1c3ad0731 0xe4444b49478152) (w 0xa3c138494b859e 0x13fc413494f83aa 0x128413c81f892a3 0x15642ad83410426)) (q (w 0x9e42504341895e 0xfae2ac855b07d6 0x15724a9c3f10ac9 0x128c13c856507ca) (w 0xc2c29a874d12a6 0x137c0578341059e 0x1a6c2b384ff09c2 0x11541f581f88683)))) (q (q (q (w 0x137c057834102ce 0xd062b384ff09c2 0x17bc258829f0ab5 0x14cc3a6821108a6) (w 0xd042b385371006 0x13fc27084df015e 0x12741a184a28683 0xfae1bc86008687)) (q (w 0x7e44aac1ad0001 0x2bc185848502be 0xb3a4abc4e109be 0x114c34d830b0686) (w 0x256e06883c492b3 0x12824abc95712b1 0x9842f784b3034e 0xb0c165832107c6))) (q (q (w 0x254c47a44a18422 0x1d3434d83410942 0x137c05789570a6a 0x1fec0c344a189c2) (w 0x18fa34dc1b3000a 0x23d635d865b01e6 0x60c0e749579082 0x5444aec94112b3)) (q (w 0x17bc0f6869b035e 0x243c22a84b30902 0x108c45d87f30946 0x2bc1a0856507e2) (w 0x128625084e109be 0x69c251895309bd 0x14dc10885ef0e9a 0x128429984531006))))) (q (q (q (q (w 0x128627084df015e 0x128a34dc37906b5 0xa0a3a6c27d07ee 0x1d341a1849d113a) (w 0x1d361a084e109be 0x22760cd85770b45 0x1bc400680090b8d 0x257e0dc81b692a7)) (q (w 0x240a7814d0391 0x14c44f4961801a 0x214c44fc1cd0392 0x2586007896092c7) (w 0x67c4b1c9630505 0x259e32f896112cb 0x197c004800d0b61 0x9124b4c65f001e))) (q (q (w 0x1d224b5c17f01ae 0xa023a4c4e10d06 0x100a4b6c2850372 0x2364174496f815e) (w 0xc3c181847092e3 0x25ce21f84728607 0x9fa4bac43f08dd 0x2b427149778432)) (q (w 0x25ee0c681c892f3 0x12ea4bec29f09dd 0x25fe2ae855b069a 0x15624c0c1bb0975) (w 0x12c424e49219242 0xa0a4c2c1a31307 0x25da4c3c19f0fba 0x84412249778422)))) (q (q (q (w 0x100c402832c9313 0x1fa63f486e0865b 0x1ac24c5c2d90d55 0xa6c13f498d886e) (w 0x26460c681ce931f 0x25ea4c9c1ad0945 0x25e43eb4995835a 0x265e253866292f3)) (q (w 0x25a44ccc1750d39 0x266e0cf81ab029e 0x72403d80770299 0x16c24cdc99b039a) (w 0x71a4cec07b00ee 0x26860ba899f80f6 0x25a23e0c0230f81 0x1f0445c49a38376))) (q (q (w 0x269e121823f134b 0x6fc0ae816312cd 0x26a6084889e92cf 0x14d429b830b10ed) (w 0xb1443b853a9357 0x144e4d585130766 0x131c10383370c69 0xffa103c5470a8a)) (q (w 0x126a31ac32b020a 0xe1243bc49d00ba 0xa021c1c3830586 0x85c10f881900b2) (w 0x1e403e85b0870b 0x73c02a81b6935b 0x6340ae897b135f 0x1a5e15086969363)))))) (q (q (q (q (q (w 0x15724d9c10707f9 0xbfc39049b58546 0x2c45749b78616 0x25a40bd817703f2) (w 0x137c2728503109e 0x5dc32949b9887e 0x11ba4dec9691377 0x140c4b484811376)) (q (w 0x108c49749bb887e 0x22ec21f8349125f 0x21ac4b449bf8652 0x26fc3f9834103d2) (w 0x138405785b10652 0x26ee173843f1376 0x22ec2d8831f1279 0x197c4dd81bb0352))) (q (q (w 0x16c249ec2e105ce 0xd0c19482cf072a 0x10fc32f893d0946 0x11ba49ec2e105ce) (w 0x26e44b489bb8902 0xd0c18f88bb0966 0x137c2808503059e 0xb9c21f865f127a)) (q (w 0x24bc2d844b385c2 0xd242578833072e 0x197c164831f1176 0x6bc329431f887e) (w 0xca449ec4a3125f 0xe5621f83950b62 0x5740d184871209 0x19fc1ca872a9373)))) (q (q (q (w 0xb84259831f059e 0xc7e21f865f05ce 0x25a40d9817712e1 0xe5602e831f087e) (w 0x68c48283011371 0x7bc0fa839502ba 0x90a180c43f000e 0x47c14843958322)) (q (w 0x25a40d186528523 0x14240fc83950967 0xc84167839109be 0xb94016802b10ca) (w 0x10fc32f83010b62 0x1cfa180c05d063e 0x16c2180c30104d2 0x1a0c43882e5072e))) (q (q (w 0x197c02e830109ca 0xcac2d84301887e 0x12c44de4395872e 0x137c2728833042e) (w 0xb1417288d9072a 0x10fc180849d0cbe 0x21940ae84868cff 0xe4426f8505097a)) (q (w 0x19fc167849d063e 0x10fc32f83010686 0x19fe21f893d0603 0xe4426f85050979) (w 0x2342fa493d8592 0xb3c1a783491373 0xba44a08021127a 0x22ec0dd831f0cbe))))) (q (q (q (q (w 0x24f621f83010946 0x20cc05585510801 0x16c41cb84df09ca 0x24f416282e50cfe) (w 0x10fc32f83011176 0xb941ca87f28603 0x12044d145518586 0x21c443283431176)) (q (w 0x10fc32f8551059e 0xc042818501063e 0x5dc42781b28aa3 0x25a4240846f005a) (w 0x16c233fc301087e 0x11bc482802d03ea 0xac12181f890e3 0x11a429682e9000e))) (q (q (w 0x5740d381a310e2 0x197c16783430cfe 0xc042818501063e 0xa42296c43f09ca) (w 0x6fc2a28547080a 0x68c24e84a50382 0xa4621f815d10e2 0xa4433f84bd0939)) (q (w 0x1d1405580a10cae 0xb0c23f82e50b62 0x140c2a884e50a5a 0x19a4180843f09ce) (w 0x39c44d86128523 0x85432a84a10a5e 0xe2427081e90422 0x90a296c43f09be)))) (q (q (q (w 0xfc445745458a62 0x7e42a281cf0aca 0x219426f84e1015e 0x69c3a64551887e) (w 0x14b44b4855103e6 0x8401588650902 0x16c41728941005a 0xa4426f84e1015e)) (q (w 0x86180831f087e 0x25a4258874f0efd 0x159c27081e910d6 0xa4621f84ff0682) (w 0x6a43e581cd0ca5 0x10fc18082910042 0x213c4268656863f 0x21dc25e8343032e))) (q (q (w 0x19a421f81d3063e 0xc041488021000a 0x141ca84a2863f 0x139418082910042) (w 0x84497843f063e 0x1fca010c3010522 0xc0628384870586 0x25a40f484e10a06)) (q (w 0x1740d781a9030e 0x10fc239818f000a 0x16c20c3c0210e42 0x13840d980af0306) (w 0x6a6281882d09be 0x7b42d881830365 0x6ce26f84e1015e 0x125c4b481a90602))))))) (q (q (q (q (q (q (w 0x10fc239818f0376 0xc060c380210e42 0x20cc32981830729 0x6a40d985090a0e) (w 0x10fc239865f02c6 0xc0445d81870042 0x10fc239818f0966 0x26e20c3c0210e42)) (q (w 0x60c2d887cb00a2 0x121c183830f0ca6 0x1c84239818f0522 0x10fc0c384a30042) (w 0x6044b381f88353 0x13840d9c65302c6 0x63c24382c50a2a 0x58c010872108e6))) (q (q (w 0x12740d48343097a 0x1a0a148c43f030e 0xa4423f82cf0366 0x11cc390865f097a) (w 0x61c1a1849d0042 0x5f20d4c1a9087e 0xb3a0bec2c50a02 0x12c40be883308fe)) (q (w 0x2bc0f784df12d2 0x1c84239818f0cbe 0x61c1a1849d0042 0x14520bec1a9087e) (w 0x12f20d4c9690962 0x11fc0d481630a0e 0x5f42708683059e 0x63c0c3849d0686)))) (q (q (q (w 0x10fc010872108e6 0xc941b540218cbe 0xf4429d866682fb 0x10dc23141878796) (w 0xf441e9862c8353 0x7be1e986208367 0x18a2148c217047d 0xf4c315430187a6)) (q (w 0xc7e02a81c8860f 0x90c11f80a703f9 0xc7e18f81ce872b 0x73a259c0210cc9) (w 0x7ac140452d831e 0xf2c29d81b28aa3 0x114c1f185328ca7 0x19fe1638457059a))) (q (q (w 0x1772390c40507f9 0x177622582b505a6 0x1b23a6c1370be9 0xed42aa474f80a2) (w 0x146028806a876b 0x17ba035c505110d 0x1e5c4194505801e 0x142e166850a8aab)) (q (w 0x22722efc44f0bbd 0x1e7c4d545ef828e 0x177616c85dc8eff 0xbf23f9c44d1145) (w 0x159c45342fd8846 0x200621188009067 0x142a427c1f712f1 0x2c460450b8ace))))) (q (q (q (q (w 0xb0621182c090e3 0x1d62b8857f00e9 0x15fe341851509c1 0x43243bc17f120d) (w 0x2582086c005000e 0x10dc22f48878a5a 0x227619282fc9137 0x228e37282d90e01)) (q (w 0x229e12181810efd 0x230623788d9090d 0x241638084770e19 0x5ba497c4dd0885) (w 0x234c23e493d8b32 0x20c04085b088fb 0x14d410b824091a7 0x12741a184bc92cf))) (q (q (w 0x1bf423b870892f3 0x26ae00789189347 0x24006800f0bad 0x25c423949b98dea) (w 0x14194856c92e3 0x10f426e8402937b 0x2c41d580e6937f 0x1fc04640b1816e)) (q (w 0x2de0f98748811b 0x54a3a4c1bb04fd 0x1144004800d001e 0x270e0f285049383) (w 0x344e2c00f0299 0x272627486b6938f 0x25be084896f0501 0x258a3fec0830ff9)))) (q (q (q (w 0x108c20149cb835a 0x3c40778578939b 0x273e08383fe81df 0x14da4e8c2970f59) (w 0xa744e1487990f2 0x9024e9c2850506 0x27560f988fb0052 0xa40bc89c30481)) (q (w 0x276603d85b093af 0x90a4edc1070c61 0x1f724eec0250046 0x22f24efc28500a6) (w 0x277c13f48bd93ba 0x27860c0831e93bf 0x24f24f1c0a50509 0xc4c201493d8b16))) (q (q (w 0x5fc4ee81ce93cb 0x279e211865a93bb 0x1c824f4c181047d 0xb6432d49eb8712) (w 0x26616c809893db 0x8633280210cc5 0x27024f7c1dd045d 0xa024f8c25704b6)) (q (w 0xda441349f38536 0x34007861693eb 0x185e31280090c4a 0x27de12c81730485) (w 0x53a4fcc19f10a5 0x19e24fdc00f0012 0x1b6c007800d0012 0x79e0f3823e93fb)))))) (q (q (q (q (q (w 0x3400780090021 0x940db81cc93ff 0x30c30d4a01800a 0x242df4a0381a2) (w 0x1ba6374800d001e 0x8c24a9c00f12a5 0x24bc1424a0581a2 0x209408581b10946)) (q (w 0x69c4c141b18ac6 0x2dc2948826925f 0x260e09982b2816f 0x1240ce4a078496) (w 0x902504c27104e6 0x251a505c1f5128e 0xd3c25e49479172 0x113c1058592869f))) (q (q (w 0xe1438d814c941b 0x8fc1208029043e 0x14ca1c2c2170436 0x27f238dc45708a6) (w 0x138a507c25f04c2 0xb641ae4a1183e6 0x99e0b182669427 0x23a0bec42302f9)) (q (w 0x5d40e74a158382 0x286620385ba942f 0x16f250dc1f7123d 0x22c250ec40b080e) (w 0x65c4bc48b18416 0x28861ec8846943f 0x90a50cc40b1431 0xe52511c18501ae)))) (q (q (q (w 0x60c4334a258992 0x289e23d85bc90cf 0x2302514c0ff0aa1 0x1232515c46f0a5a) (w 0x6ac4ef4a2d8fa2 0x8fc01388b893bf 0x644296831f1216 0x1d4c0c084731182)) (q (w 0x45e0308116945f 0x1f62518c07f02f9 0x1f43d44a33872e 0x15cc2cb81708f53) (w 0x28de3e588cc946b 0xcac03b80610d3d 0x1dc3cc469f820a 0x28e603b87668f33))) (q (q (w 0x25c251dc3250f09 0x15e450e4a3d9282 0xf5c1ec87f2947f 0x6c619581b09483) (w 0x2162521c083039d 0x3dc2b54859864a 0x14dc1858484948b 0x26ee0bb89ba890b)) (q (w 0xaca523c4a70919 0x1bc0e74a49826e 0x293603788889497 0x65c1384a4f8466) (w 0x3342b54a51839a 0x3dc039856a94a7 0x2d406d4a5581ea 0x13f61d084fc94af))))) (q (q (q (q (w 0x15722cbc5970ae5 0x3d45224a5989fe 0x294e0638a52948b 0x135221dc43b08bd) (w 0x10e427ec4d309fa 0x15cc2bd858f0bd2 0xd0621f834094b7 0x1f3a52ec0af03f1)) (q (w 0x25744b847cf886a 0x298621f897094bf 0x128c3e5805905f9 0x9c404d893a8f97) (w 0x764504493b84ea 0x26922d2c5a50af6 0x604485823f063e 0x1dfc10b8512934b))) (q (q (w 0x269e18f89a694c7 0x121642f850d0909 0x39a42fc19110d1 0x5ac23048698076) (w 0x14941d284fa94cb 0x10dc24844fb8a42 0x84c10c823e94cf 0x247e0fa891e94d3)) (q (w 0x38a535c1730729 0x9341594a6d8612 0x29c6126863894df 0x23aa0f1c5ab03c5) (w 0x53412245ab8356 0x270c0078009001a 0xa04328828491d7 0x15c42c180fa8ca3)))) (q (q (q (w 0x29ce1bc86e48b07 0x5ac53ac1cf0001 0x26c0f14a7780de 0x73400041e38292) (w 0x2566041895894f3 0x15ca53dc0d10bf9 0x1cc2c14a7d8492 0x22a41424a7f80e2)) (q (w 0x267a454c1ad0506 0x120c29d4a81835a 0x2a161e783c69507 0x20c0e84a8785a6) (w 0x2a2e1e8860c9513 0xf8a546c48108e1 0x14dc29a83b10616 0x1efc104861a8617))) (q (q (w 0x280c06286128413 0xf8e0b981ce818b 0x14da3dfc00d13f5 0x27ee2b1850d04be) (w 0x23aa547c39f0b99 0x1d22548c25904aa 0x2a441204749853e 0x1e5e3cb86f09523)) (q (w 0x254a0dac1b504fd 0x11d40c349538de2 0x183412685fc830f 0x17424b88ca9527) (w 0x232e195849e892f 0x3454ac14d047d 0xedc3c94a978012 0x22d614c88b48f27)))))))) (q (q (q (q (q (q (q (w 0x2a6628287bf0509 0x2a6e20684090b79 0x2a4254ec2930af5 0x5ec1ca4a9f9386) (w 0x113c225851e9543 0x2a6c2da82b29547 0x199c5378654954b 0x22d645a8536954f)) (q (w 0x27ca554c0650239 0x24a555c00d1386 0x14ac50e409386e2 0xa6c14f8a98955b) (w 0x2abe10b85049533 0x2aa2558c2870385 0x2e40704aa9854a 0x158c20f84b49567))) (q (q (w 0x63c1ca441f854a 0x12d62b1853b0b2a 0x2a5254bc505152d 0x163c21d4a9582a2) (w 0x2ad605c80e48b1f 0x17ca461c2591185 0x3542d84ab78272 0x2aee23a85c29573)) (q (w 0x2af612f85030a6d 0x2afe12683d10a49 0x15da560c2d908c5 0xa644b44ac3808a) (w 0x129c36f4ac5853a 0x29c6538864a958f 0x15ea3e3c7c70d55 0x3c2ea4ac98492)))) (q (q (q (w 0x392565c00d0012 0x211a05dc3dd0176 0x29742704847879e 0x6fc24e4acd89be) (w 0xc4c2028400959f 0x2b4e1c4840095a3 0x138256ac38b0f69 0x2a5a56bc213043e)) (q (w 0x4c440d4a97801e 0x19b406a814c8263 0x55a336c241047e 0x141c4bf481b8656) (w 0x239a56cc56302c6 0x4ec30948e781a2 0x18144ff413b826e 0xe9c0dd88ba8c0b))) (q (q (w 0x27fe207864a9177 0x2b6e31f840f0dc9 0x1c3256ec3d30c5d 0x4d42f849ff93fe) (w 0x22440934adf8bea 0xc9445748918186 0x2b86282877c915f 0x4d421784051121)) (q (w 0xea42f3413587a6 0x2b8e01187f09123 0x2a82572c10507f5 0x114c2364aa182be) (w 0x3400489c495cf 0x1dfe27f877e938b 0x131a574c21703f9 0x11dc39388170a7e))))) (q (q (q (q (w 0xdf4448453f86f2 0x10cc217872706f6 0x354406489188ee 0x1e7c2898394901b) (w 0x2bae0a784a2872b 0x2a52565c6431595 0xf4c30e4aed864e 0x2bc61e9861095df)) (q (w 0x12e425b83491429 0x23c184803e942b 0x7041a7403f8116 0xc260a28a0c811f) (w 0x29621a7c2991451 0x159c2ca4a0d8ace 0x31611280c48b2b 0x259a3e4c4230f91))) (q (q (w 0x7944fa496784ae 0x251e003894693eb 0x167223ec44b08f9 0x96c25a459d828e) (w 0x76e0a481da896b 0x298a289c79f0a25 0x2a8c2f34a298f3e 0x12d60af84b48bcf)) (q (w 0x210a3bfc5670efd 0xb2447c4a598272 0xeb61968399075a 0x19820ddc1bb0f7d) (w 0x6fc4bc48f993da 0x1de60b9877893db 0x2302531c1f102a1 0x2044de4af38302)))) (q (q (q (w 0x2bde0d181cc95eb 0x81a535c15f14d5 0x3cc13942078fe6 0x26be4d781c895f3) (w 0x1b1a57dc3d11371 0x1dc4664afd87a2 0x2bfe0a78978919b 0xaa2580c3791425)) (q (w 0x1fca581c15902b6 0xf1a582c6810da2 0x2bc4834b07817e 0x1e44de4b09848a) (w 0xa0c14f8aaa937b 0x2c2c0d28aaa9617 0x2aae19386dc834b 0xa0c14081f1029d))) (q (q (w 0x2c36202842e9617 0x4f40704b0f87fe 0xa8c0074b11816a 0x2c4e20e8aa90236) (w 0x1f34393824f1125 0x2a8c23b87110e26 0x13ee47f84fa9127 0x10144498aab07fd)) (q (w 0x10cc217837b06fa 0x2aa247fc3d11092 0xdf44494aab827a 0xf44219842f06f6) (w 0xde440e86dc9127 0x16d4524481d86e2 0x414322878b1536 0x1b9c367867d0862)))))) (q (q (q (q (q (w 0x10cc1ec88930cc2 0x23fc0858893103a 0x10bc1be8aa48b6b 0x19141e8881d8866) (w 0x1b9c58582870542 0x23fe449867d0d9e 0x9d40e988ed0f15 0x15e4094804504ee)) (q (w 0x30c0678627148a 0xe7c2c885bd0cc2 0xf1c1e180bf0712 0x1b7403f836d05a2) (w 0xdc41bd837d0c0e 0x19f4219842f1092 0x25436086e70d9e 0x23fc44985bf07a2))) (q (q (w 0x189e2da800110aa 0x23fe0d681f10509 0x424552c8930b7d 0x207258ac6270b6a) (w 0xf4408086450f16 0x1b3c33e8627154a 0x2c542da88930dce 0x4e409b86308b6b)) (q (w 0x1e2e09b85b08c4f 0x207631382a10b56 0x85409681170c4d 0x196a449c1fd0426) (w 0x106c1fe4aa5826e 0x2fc1e28389162b 0x189c3a688930482 0x2344467489387a2)))) (q (q (q (w 0x137c1bd8435085a 0xb541c483a10bce 0x11dc05f8b07078a 0x132427383d11546) (w 0x2aa419389fc8bcf 0x10d445f841b07fe 0x5cc230845f05b2 0x224c2f3824302d6)) (q (w 0x4b4313874d0a7a 0x1f3412384770e22 0x1cf440e83d10e4e 0xf84589445f8f16) (w 0x2c4407280390076 0x2d41e887cd048e 0x4ec06a86270e9a 0x215422f873d025a))) (q (q (w 0x189a1f0c5b50002 0x3fc3c54105820a 0x1cb43e6445f8c4e 0x2ac05283d10e7a) (w 0x16d41f081050f16 0x164c00a8ac2820b 0x179e08286a287c3 0x5cc0d289d313fd)) (q (w 0x1b8c03b883f038e 0x41437a879b0c1a 0x3a351c5e70356 0x3540ff823d02e6) (w 0x199c09a862d04a6 0xa1c0cf82b3048e 0x1bd41128b0b050a 0x41435185d703e2))))) (q (q (q (q (w 0xc9c17e41358bce 0x4142f386f50102 0x129c415857a847b 0x17342de85b3051a) (w 0xde442382d9118a 0x94e424883f0746 0x183403b851107fd 0x8f4371883f080a)) (q (w 0x192a11ec1050bce 0x247c38445118836 0x73c168816b0352 0x5f41b684410e0a) (w 0x10c41b8860d00fe 0x223c1e146a38dfe 0x183403f836d05a2 0x1c462028371084a))) (q (q (w 0x292413982010af5 0x1cb614580f31536 0x73408d832512bd 0x183403f813d0ada) (w 0xf3c396864b016a 0x101438884330366 0x1b5434486670d46 0x8f42eb85e70de6)) (q (w 0x8f608281350d8e 0x94c41f872d0ccd 0x1a2411e86e3108e 0x1b1c37f86f30daa) (w 0x73209ac105026a 0x179a11ec05900a6 0x4d402c800b113e 0x9cc05f888a84a7)))) (q (q (q (w 0x199c2f3c1271492 0x1a8e363864b0516 0x41412981090bad 0x4043514711826a) (w 0x41412985d70e22 0x199a09ac13501da 0x41409a8253826e 0x5240a584d4820b)) (q (w 0x6b40a88284826b 0x2bc42e46a391fe 0x1cb610b872e8e23 0x2a3a397c2471491) (w 0x2b4272479b8572 0x40c22f481d8156 0x4dc32f445f8c4e 0x211e1c68ad49057))) (q (q (w 0xa1242ec17f1485 0x2041c3488b8356 0x223e16488f6870f 0xc8e191810b07fd) (w 0x2a8201acae70069 0x276c140485f90be 0x2c12449c287052e 0x56457f48f7894e)) (q (w 0x129c24748ff82a6 0xd261a4849a92bf 0x29224edc0970b4d 0x21e228dc42f0a36) (w 0x14644524879848e 0x27fe1bc88170f86 0x1196299846509bd 0x1412547c3790cb5))))))) (q (q (q (q (q (q (w 0x6a550c1ed033e 0x2a84140401b8b56 0x60c34e4aa18506 0x2aa609b86568d3b) (w 0x9fa546c1771519 0x6c3a280ff029e 0x6ac0a7401b8b56 0xacc14389629587)) (q (w 0x2b564e08ae092c7 0x16649380590e75 0x8c23f4c7e90dc5 0x902526c12b149a) (w 0x23ae47589c312ee 0x23ac0b9897b0485 0x2b860b9831e91d7 0x31650180c50ca9))) (q (q (w 0x280e35588810cb5 0x2573c0250315 0x240436241cb8396 0x98e10d826295ff) (w 0x91c582c9a50001 0x2c2e4d286b4960f 0x14da583cb070565 0x10f2148c2570522)) (q (w 0x1a740e489710346 0x2c5e03c836c9627 0x1eb258cc50d12fd 0x70408f4b1b880a) (w 0x2c7e0798128963b 0x3624e9c10713a5 0x1ed2590c0050016 0x19921cfc39f013a)))) (q (q (q (w 0xf4421647b5826e 0x1c5638a80ea9647 0x2002592c25512a5 0x1eca182c30505fe) (w 0x2040a84b2780ee 0x7c44f140819512 0xc7c11a89de93c7 0x2c6e1438b1a9513)) (q (w 0x9040bf81f10299 0x14a42b24b298486 0x9541204b2b89c6 0x2cbe0378a74965b) (w 0x143429b82190ab9 0x3400489aa9663 0x98412f87be9357 0x17862f080009667))) (q (q (w 0x2cd612d8173134d 0x230451e852d08dd 0x4ce0998806966f 0x14ea59cc12f0c7d) (w 0x158c23f88d9046a 0x87c10984e29677 0x2b3e0d18ace967b 0x2cfe0a3814b0921)) (q (w 0x2d06121891b0a75 0x123a4e6c3251399 0x91c1594b43832e 0xa1c202811a968b) (w 0x2474056815a968f 0x14cc131853a9693 0x2d2e253854684c7 0x7225a6c1bf1395))))) (q (q (q (q (w 0x1652573c1cd15ce 0xc7443d4b4f9222 0x21ee1bf836b06da 0x15d25a8c0af03f5) (w 0x6b44b142038406 0x12bc190877a8aeb 0x21fe211887e8ef7 0x156a5a9c1631631)) (q (w 0x25822adc29b1032 0x9d25aac29d0532 0xf86093812907c2 0x2d5e1e683cf0b79) (w 0x25122a5c28d0a95 0x25161b5836d05fe 0x20222fcc12f0bf1 0x23ec0c082bf0882))) (q (q (w 0x1b1a5acc1ab035a 0x4bc3254b5b849a 0x2d7619d8000825f 0x2d7e0ee8a770465) (w 0xe3a5b0c1dd04ed 0x2d8e1e383c9073a 0x152c2a383a909f1 0xa242b94b65851a)) (q (w 0x2d9e0928a5304e6 0x49c1178a4514f9 0x128a53ec1db16ce 0x1f2a194c329035e) (w 0x29447047cb864a 0x2d9e20d89ce91c3 0x25b4c89f0001 0xde435d4b6b8392)))) (q (q (q (w 0x2dbe192871696db 0x1fba5b8c06f0fa5 0xc3607080e5061a 0x226073808901c9) (w 0x39e1ff87bd0805 0xc7a3dec8410cb5 0x2774531423b8476 0x19a211bc001046e)) (q (w 0x1fbe331865b0b86 0xf125b9c3d30be1 0x2d5a4f5c42f13d6 0x27740004b758af2) (w 0xd161a2874e93bb 0x8de000823b046d 0x8ee096808b0e99 0x1994330879109a5))) (q (q (w 0x2a240c085128e9f 0x8d418f4791863e 0x6ac3c888eb0f3e 0x411b81e503e6) (w 0x1e7c12e867e846b 0x1e460d6849c8cff 0x2cb23cfc3e509bd 0xde40f742138426)) (q (w 0x6343d887be83df 0x2a265ac800091d7 0x297a596c7690001 0x29540934a5f8302) (w 0x5cc4d74a558256 0xcfc1b64b5992c2 0x1fc1b6433f86de 0x2de611b824296ef)))))) (q (q (q (q (q (w 0x251c50588eb0489 0x249c3fb81b903e6 0x1fc2505ca11015a 0x121a508c02d0056) (w 0x1d0c238880f0a62 0xfdc2a689268e87 0x110440484e1016e 0x1d0c3e489d503e6)) (q (w 0xa4011836d06de 0x8e50889d503e6 0x9143a1c17f0001 0x2b8a011c02303e6) (w 0x73c0da480f804a 0x2dc294854d04ce 0x14920dac1f309c2 0x11d429886e307aa))) (q (q (w 0x91c0da844108e2 0x1fc406b85e10c42 0x1d0c40789d51422 0x6d608280238046) (w 0x271c4ef8a0b02b1 0x6240da82570a52 0x63436d802303e6 0x6d60f98239165a)) (q (w 0x7cc4f18b690509 0x6d41208a890473 0x238433c41b583e6 0x260c32d43d58eee) (w 0x18840f983d5050e 0x8e40dc89fd04b2 0x23ec12383d50432 0x8c0f981b50fe2)))) (q (q (q (w 0x14a44f88826836b 0x121c23782ea8473 0x8e459082591382 0x15402e836f0e32) (w 0x16453488fb0372 0xa1402981ca8473 0x211cc1f30472 0x115c4e343d5847a)) (q (w 0x5ec23584e113ea 0x15402e836f0ada 0x8e41ea87f70372 0x1dca02ac05903e6) (w 0x1fdc0dc88eb1382 0x8e610c818d03e6 0x7cc270854d016d 0x27044ef8188816f))) (q (q (w 0x14c1b780b708d6 0x63410c823900b6 0x16402a82450482 0x42411c405383e6) (w 0x914120805302a6 0x27e4000405583e6 0x86c4e0805500b3 0x14c22881531416)) (q (w 0x7cc1228241031a 0x249c40e814c80ab 0x9141208055016e 0x53a02ac05303e6) (w 0x23ea02dc73b11c2 0x2de40480b7057e 0x2dc0a98a8913c5 0x626029805500b6))))) (q (q (q (q (w 0x15340c485290ad1 0x2dc22881531416 0x6d4029805500b6 0x8e449340238046) (w 0x14e0f98241048a 0x2011c0230ac9 0x105c43f40558356 0x2de13d89a880b7)) (q (w 0x1c9a0c4c16312f9 0x62425d41b587a2 0x60c46c421b9302 0x11ae42e80008473) (w 0x10ca25dc3d1085d 0x2de411f45e187a2 0x5e60bc825b0e33 0x6ea3b9c9650001))) (q (q (w 0xa8446e41bb88aa 0x238600589468eef 0x137a4a3c0d71571 0x159c3c1497d89fe) (w 0x203612a880c8f07 0x223a4c1c5671661 0x2d343c8434d869a 0x271e2b38b52911f)) (q (w 0x12120aac14702a9 0x86c25b44858ace 0xe7e15c839e8437 0x41225bc2b9108d) (w 0x95c24248478a2e 0x16d628b85b4890b 0x24da4eac3130e1d 0x73a2c1c5830086)))) (q (q (q (w 0x20c50b49df804e 0xa7c14d89c08107 0x222e085888a93c7 0x78a4f8c24d0ca9) (w 0x22041498043002e 0xacc49b8861140a 0x282e02a828493eb 0x285e0378af70001)) (q (w 0x2bc2534c3791205 0x2a262198add1206 0x6a232c50108c9 0x67c4b14ab98542) (w 0xa7c3a4855e95c7 0x60400047498ac6 0x2d363b080009663 0x2b9a5a9c1911181))) (q (q (w 0x5cc0004b698346 0x1c005808496f3 0x2df6060812696f7 0x189a5bfc20103c5) (w 0x199a5c0c12d023a 0x2d6c3534b8393e2 0x2e1642486e296b7 0x135a1d9c3b30a29)) (q (w 0x24020dfca0d037e 0x1e0400044d7849a 0x18ec14b86c8970f 0x141c4da47898f12) (w 0x2e26146851a936b 0x100a040c08103a1 0x2024a1c3ff1286 0x60406a88b9035e)))))))))) (q (q (q (q (w 0x128a040c90b13d2 0x1da25c5c49b0376 0x10d422184d503a6 0x1ce454a4b8d8992) (w 0x19825c7c255101a 0x29e25c8c6b101a2 0x218c5c54b9380de 0x21b42504b95887e)) (q (w 0x11d45324b978a06 0xccc15b85b294cb 0x1d525cdc3591733 0x2e423aac0ad0156) (w 0xf141e1895b1316 0x28724c5c3c311f2 0x2e76217843306ee 0x9cc138804902a9))) (q (q (w 0x44617a8110973f 0x28413c897b01c1 0x106c3f14ba1814e 0x4ec313899b016a) (w 0x289c29247e3825a 0x1eb420584270af6 0x198c5a584f509e6 0x13ce32e864f0cb2)) (q (w 0x199c279873f0391 0x9a41238261031a 0x2e8419d473f8cd2 0x1f4c03d899b08be) (w 0x13ca513c12d0072 0x198454686671706 0x251c48d83cb107a 0x1cfc58880eb017e)))) (q (q (q (w 0x2d400580390cd2 0x1fc32d812d0c4e 0x199c5c187cc8017 0xd2c0bb89110cc2) (w 0x24404581cf0796 0x2d400580eb07c6 0x189c01c865f1336 0x4b4143873f144e)) (q (w 0xabc005434b8fc6 0x272c03d80770b62 0x63438a811a8017 0x266c0e780ff016a) (w 0x2c01c80910cbe 0x4b43f186270696 0x8ba005c13b02be 0xcc07080bf0562))) (w 0x7ac10886550b62 0x2e409681d303ca 0x2c56285ab11ba 0xf2c13b0c4e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(1,14794586003383372562438),(4,1026919682631073927),(5,6899870506420625743902),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634694),(13,8965964399368870273158),(16,127001244287006),(17,1094496767792570446),(26,1117019716349272262),(27,9445854489604351402137),(31,50780788066544879878111366),(38,9445872510051517169845),(39,770203506942501000),(40,111611974123661),(41,1094477526070411414),(42,12550758539),(44,103366643785875),(45,139104462954701),(53,1153060609137148117),(58,23576488605835282509545478),(64,581901641567992283501677453446),(65,113811198910599),(68,65288783350142316842197135),(70,7674777876003038527624),(71,16913375373),(73,720655664368648273),(76,282281462043927082705596465186),(88,527418073891008798754985894024),(91,103916399616155),(93,75263491412736369298186390),(98,12215058455),(115,9298158924430633566362),(119,123615100178952994481725446),(130,1117019166324744326),(134,102265051635847),(136,136128234695661932878741025743838665482266),(137,12214255649),(139,56825417187140972093513867),(151,1116978477548183583),(152,32437673631766),(153,2080587801),(154,7718191139),(157,1245217),(161,80273610948643),(166,91819019944070),(167,94018043199622),(168,98416089710726),(169,124804368777350),(170,477436539572674570),(171,92918531571846),(172,95117554827398),(173,99515601338502),(180,194621209362531),(183,161631833481222),(184,161635054706694),(188,1121499123834757255),(190,129206576603278),(195,1153022666723762206),(196,9335142475223409205418),(197,1035927981128999046),(205,163831125205002),(206,163834346430474),(210,76472970648196653763477643),(212,517972787932479526),(216,1157554312287051915),(217,16644243545),(218,8121122919),(219,1053944578930204810),(221,130304208887976),(223,1139547611231649965),(229,11409866894),(237,30225580726326077035724806),(240,9445854489054595588249),(241,282270278373146871828672757766),(242,6899897531316924850206),(243,828762948898177171),(247,113259898937425),(252,837769598330101906),(253,1089971177462849682),(254,1089973376486105234),(257,34458075482583139919085586),(258,112434676557185976996888658),(259,170160459376026326701174072789095351222306),(260,136351656902713),(262,544992733610573877),(265,851280947034923158),(269,8929291613443661979830),(282,77380550735848540630048907),(283,102816619585687),(284,1040455772226838663),(285,78074721927201),(286,11745321099),(297,16643981345),(305,77380439978838847558844568),(306,136351858475181),(307,136351858401432),(328,9445854480806043885734),(351,116009685147786),(352,1135040162776760527),(367,12027736546106405347334),(382,1026934528051200142),(384,128653061865561),(385,127007083249801),(386,129207180583113),(387,133051108442201),(388,222109201014823),(389,9445854496201756835992),(390,564567458592767445992035500180),(396,1486230763086635018),(397,1486246156249423882),(399,11745411211),(401,999920077314154635),(404,1058470171138973835),(406,8634076141075893010570),(413,1058448728716075162),(415,999912930488664206),(416,9335174031210683621558),(417,129207784546474),(418,111611974221965),(419,8966135548799832473746),(420,1058470171273437386),(422,133056813580493),(423,102816485187731),(435,2097359),(436,1103484725191131290),(442,1094477525197996179),(447,1026937277300465809),(449,14027440272),(450,134702725259445),(451,13892706443),(455,1522279351851835410),(458,5192920855579188991261568262398132),(463,2028471242300489109506482273075206),(467,1094503917571096746),(470,73148646162823938449752202),(473,1135043461982658740),(474,134706416558269),(476,73752592536779443454320793),(477,8375664078813198925959),(490,1269899),(496,16616688734915927710245041187701604370),(497,100617059377294),(501,13825605713),(524,125359158263965),(526,1139536064882999453),(527,1139533315029967005),(540,194620672491619),(541,13060808272824979218470),(542,16242262243),(544,15705358563),(545,16242229475),(546,136355885244595),(559,102814740168737),(562,633900564712543781512793440455),(565,13893034119),(574,4427691511731091570722),(578,9335174024060367970472),(579,136355079848104),(587,130305953980587),(592,77380440032896890051510454),(598,1139547609687875765),(601,129208119345182),(602,76473745573595479300038825),(603,284756435243629658348332335110),(604,138554371817644),(605,8120926240),(606,138554371571884),(607,1324114369298489394),(619,563016477834666016),(631,8929070911221921120426),(636,13724918087124272185396),(637,307045703955143728853881880610),(638,112434676557185976996626482),(642,1026919683100868776),(645,1139547610359202005),(648,1139547059998621724),(649,633901471628318968659725156519),(650,1135043461982617780),(653,4612231004563861405727),(661,1842040973782655010),(662,128104850071694),(671,563016480787726415),(674,9482747978299311702166),(676,68725651185696),(677,68726725247035),(680,846779546430816403),(682,9298276039463033012434),(685,9445872506199938080938),(693,14351864145614343323654),(694,8486502186836680622214),(695,14499438098204019736582),(696,14647012050793696149510),(697,213311967100962),(698,1058448728513773600),(699,14942159955973048975366),(700,15089733908562725388294),(701,224856839192610),(703,9298276039463032750258),(704,111607611670609),(705,10967307481166249119930799475610763270),(707,3318043),(708,3350811),(709,216060746170402),(710,14499591248083033849922),(711,14352080357984647831590),(712,14315123807345938333762),(713,222108060123170),(714,1139547611231617208),(715,162184676409378),(718,450391852064268298),(719,6383294111765278867592),(720,3285291),(722,123616908284169326420254754),(723,4206308038458818846738),(724,140754468774076),(725,846779546028187787),(726,1121523315976560841),(727,113261912137782),(728,80273610948638),(729,2150183031385328187778551494787138),(730,8486502173637977514016),(731,14647165200672710262850),(732,3285323),(733,14942313105852063088706),(734,15052993570294320398402),(735,1035908187906162790),(737,68726658236495),(739,1089951383434608754),(741,3187027),(742,307039356319737415769300418588),(744,12175328514194572673094),(746,702641815480746012),(747,1116972981198831736),(748,1094496768799236243),(750,4427691501835956879431),(751,297140974714950986839901093940),(752,8120827936),(753,1053922586415644778),(755,6751778579393078878234),(757,11745214507),(758,68724913045533),(759,2435231450148756340742),(764,32439351369757),(765,123615100291544634567647238),(770,98967590600848),(779,810742502202212376),(780,68727597342752),(787,1277985),(794,1058467972987986059),(808,9298001285247925452954),(809,1153049060304945241),(821,66526359519264),(822,828762948696744074),(824,819735405792378934),(826,837749804301860922),(828,927821796849270862),(831,140754200338615),(833,133605831123122),(835,102816485294234),(837,9445872510601139028172),(839,1135006073687965820),(841,819754099772031030),(843,139100771664029),(844,113811668459574),(845,5302206478),(846,127005338247303),(847,1058442130236776587),(849,71031291808897980798419078),(850,1094503917571219669),(884,1035926881885814886),(903,5302206534),(904,116010826260627),(905,6980165667),(907,999912930287362190),(908,102816686727334),(909,140754200338648),(910,8670969627573977489550),(911,8191286726563405881489),(912,122059884806237),(913,13892706439),(914,5906235423),(915,66528238952536),(916,8191286724913870004363),(917,129207381934287),(918,1153060607593193651),(919,12415631391),(920,1026940026280878283),(921,68916963049800271264268430),(922,1094475876802961555),(923,15704342561),(924,828762948495417479),(925,1094478076094898346),(926,15435874337),(928,6752310054181652938822),(929,12282290311),(930,1094477525801844870),(931,66524144877606),(932,9335056924972766609581),(933,563016481123033141),(934,1179681),(935,8929278100439849910302),(936,914316493377355804),(937,1044962122311065775),(938,1139547611231117459),(939,1139513522008596634),(940,48383209693215),(941,1134987379708313724),(942,481939041164943371),(943,139102114128026),(944,127005875364010),(945,140754468774108),(946,100065961238662),(947,96218878427275),(948,1040432131183337622),(949,139103523545288),(950,16643727390),(951,136351656386614),(952,77380440028378443594170535),(953,12617998509),(954,16309330098),(955,139100771729565),(956,1058448729051619497),(957,1139539912099848367),(958,1139547611231699122),(959,9335174031210347692199),(960,127005875363982),(961,1139547611231748312),(962,122060556288147),(963,1044962120432017583),(964,138550948626493),(965,80273610948641),(966,1135035759427665981),(967,1053905541636317214),(968,1062978719843836079),(969,134702188167317),(970,7563885732483294199948),(971,15369650290),(972,102816082436235),(973,37480390175748646505087004),(974,1035930179346415643),(975,1099011914909606109),(976,842274297670213779),(977,1044962122311000233),(978,9445872505652397031597),(979,1040455772629557383),(980,8523395675534191108231),(981,113811198697502),(982,68726658138172),(983,999912930018443345),(984,102816753819802),(985,102816082665614),(986,16241279009),(987,77380550735878780488450260),(988,1135043453391888414),(989,91816133935174),(990,113256946270238),(991,1026919682631098536),(992,11745288327),(993,68727262240860),(994,68726658187338),(995,1117005969499996217),(996,129206509420686),(997,1058471271925932171),(998,66527366414392),(999,134705409056818),(1000,96218408665131),(1001,129205167054990),(1002,77380587498696008595341344),(1003,1094478076094660755),(1004,999920077649698963),(1005,1153060608667254965),(1006,103915594293390),(1007,517946946456313882),(1008,1153060607593250925),(1010,3187019),(1011,129207180632271),(1012,9298276038911934242894),(1013,905332938857848998),(1014,1117027410178801816),(1015,1135035762783092766),(1016,1094477526070509718),(1017,37782953631507185939152930),(1018,1094496770006950035),(1019,1094477526070542490),(1020,30226244908203468260802594),(1021,119310837670022),(1022,8523395674984099995783),(1023,1094498969164882074),(1024,129206576603334),(1025,1153058410180837545),(1026,122059885224090),(1027,17594266632217),(1028,1094498968359362743),(1029,133056142303399),(1030,100617461899411),(1031,1094477526070321287),(1032,1099011915513651410),(1033,8634076146573720010956),(1034,100616656593031),(1035,6174736463),(1036,134702725243050),(1037,1058457524204880006),(1038,133605830647955),(1039,2332739578841062289326863722758175),(1040,73450914551760238665121996),(1041,289708195437664667597495836706),(1042,999914579554689163),(1043,1099011914909311159),(1044,64325457190944),(1045,1876001),(1046,1121529913046163637),(1047,7248601161),(1048,127005338452137),(1049,76473745623141674552754376),(1050,78617229123606),(1051,66527366496326),(1052,123615100178953544371650570),(1053,14026473504),(1054,56630755057686),(1055,6174662688),(1056,7248609359),(1057,68725382578205),(1058,9445854495651665469621),(1059,1035949972367917177),(1060,5906227232),(1061,1044962121035858055),(1062,68723436568618),(1063,1099011912359174291),(1064,6174736413),(1065,103366643761299),(1066,16913465566),(1067,2028448958170856148560897942634506),(1068,1058467972183089287),(1069,16980582622),(1070,113811735830663),(1071,8929264587446643253417),(1072,30238717501466),(1073,9445854489055267061929),(1074,1044962122311254216),(1075,1040455772629491847),(1076,65289410679054060817121425),(1077,1121523315976364201),(1078,1121529913046130869),(1079,68723436503066),(1080,8929066404873044705419),(1081,9335174031210750705864),(1082,6912860234),(1083,73146875099735434166681735),(1084,77380439906731219701170233),(1085,69823878797958125796335758),(1086,12507189738243388162054),(1087,133055672606925),(1088,30790016974879),(1089,76473081513324626279194778),(1090,68726456705101),(1091,8597209658031483486350),(1092,96218677100583),(1093,102816284008587),(1094,1486230763086635051),(1095,1058470169796796589),(1096,307045703955139225256402108448),(1097,842270995242262558),(1098,1135036313882042570),(1099,9335079444071958773914),(1100,1135036313881927884),(1101,517972787999858726),(1102,1058471270650429582),(1103,96218677207186),(1104,1103514961828012178),(1105,1135033563760001095),(1106,68726658236496),(1107,77380440032864450968412310),(1108,76170997447705630625464474),(1109,11745214503),(1110,9445872505652396794013),(1111,8670987641971212140682),(1112,36272091640017462015500322),(1113,134702725243034),(1114,633900563716221425554539389082),(1115,623996742166823858302160109778),(1116,98416425255046),(1117,1094503917571096749),(1118,828762948495556743),(1119,1139544311555612853),(1120,1117019716348870822),(1121,1040432130579177622),(1122,51132592922694),(1123,1012659133566734209357168435218),(1124,1522279352120279110),(1125,129758144053387),(1126,129204361502859),(1127,20605488368702659740253697723727413314),(1128,58830449516621),(1129,932341339932188702),(1130,563016481593188444),(1131,100617059156103),(1132,127008761258150),(1133,13623943247),(1135,1135043461982617789),(1136,134156727279763),(1137,1089975025887764626),(1138,8929066404872709161106),(1139,98410049232927),(1140,1139544311555645621),(1141,68915671633577930871070874),(1142,63475173277808086433841299),(1143,1089993170380030154),(1144,101167351947411),(1145,1121523865060548665),(1146,927843788289327131),(1147,8633639236378512916532),(1148,126457662201886),(1149,1094477526137757862),(1150,14026506272),(1151,1135036308512653446),(1152,68723436617760),(1153,68724845707293),(1154,1135043460975263849),(1155,8929061901822569136274),(1156,63226616471571),(1157,1040432681274695830),(1158,8389304400),(1159,1044962122311344334),(1160,1121521666105114777),(1161,123615100178953544371773454),(1162,999920077649453203),(1163,9445854489604351516841),(1164,788210208669253766),(1166,1121529911972421813),(1167,133605830877331),(1168,1153060609204125869),(1169,130307027779789),(1170,9445854496201421283481),(1171,1094478076094898330),(1172,56630755082319),(1173,138554371711148),(1174,8412715207792929251482),(1175,1139539913509134509),(1176,76473708738656327737770163),(1177,1040450824424702118),(1178,77380440032889740876775592),(1179,30238717501454),(1180,109408319979558),(1181,34458075478080090450346026),(1182,3689592037711708176390),(1183,517946396499173414),(1184,127008760782983),(1185,1089993169171595410),(1186,68916963067817418620002446),(1187,824242854582894622),(1188,3689727161645259980834),(1189,76473524235187892665254042),(1190,1121529913046376658),(1191,562982392705753130),(1192,9335174031210079281335),(1193,1089970077414260850),(1194,15772115115),(1195,7600896313668181753883),(1196,127007485976711),(1197,48384014999583),(1198,127008761045127),(1199,68726657990698),(1200,1026919682832433320),(1201,842269348994678816),(1202,103366643802285),(1203,9445854489602136907926),(1204,98967590600734),(1205,824256600088977543),(1206,102816283992218),(1207,999910180568653971),(1208,1040455772562309254),(1209,1094503917571063974),(1210,1094503917638443174),(1211,102816753819818),(1212,1135036313881641130),(1213,101716571013289),(1214,1139547611231699154),(1215,9445872510601138765996),(1216,130307833036971),(1217,1139547609688113333),(1218,1139539913509036205),(1219,842269349196808334),(1220,833266548525547670),(1221,1035941176207409234),(1222,8486321992267675230262),(1223,1139513522210095274),(1224,101716571005070),(1225,1058470170803527855),(1226,1058448729185837225),(1227,128651249950750),(1228,96218610016391),(1230,788210208870621214),(1231,788223404419457159),(1232,788223404620783751),(1233,1117025763930816617),(1234,127005942538415),(1235,101167352111270),(1236,102816082641051),(1237,8412526041763293757582),(1238,932325396946477086),(1239,1053944579131539622),(1240,1053944579802652841),(1241,999920077649698973),(1242,9445872510050443370653),(1243,1094503917571219657),(1244,1116991675178483832),(1245,1121523315976298665),(1246,8671005664617467879563),(1247,8634098665670831399066),(1248,124806650757288),(1249,8412557571359201657000),(1250,1026919682631073959),(1251,1139547610627408053),(1252,9150404784419448447030),(1253,129205234262191),(1254,129206710821018),(1255,999920077112828061),(1256,68726658138141),(1257,8412557571358597644445),(1258,13623746630),(1259,68915671629080378624761991),(1260,6457018031068129869854),(1261,4206308038458818846743),(1262,12349530247),(1263,109413152374919),(1264,127005875363979),(1265,1139535512979595432),(1266,122059884806219),(1267,14965915678),(1268,1040432681274720431),(1269,999883785577431062),(1270,9298226495469085237418),(1271,517946396499173398),(1272,100063678767134),(1273,1139513522210095258),(1274,282270278373164888426541211677),(1275,824254950418882710),(1276,846779546028318867),(1277,9335174020214291865753),(1278,927840490828922958),(1279,563016481056194639),(1280,8633913992245572591751),(1281,927841584031399986),(1282,30790016876575),(1283,32989040074777),(1284,1342130967099695154),(1285,102816283836555),(1286,1139547611231649980),(1287,9187406391946964574286),(1288,1094484123408851079),(1289,56630218186766),(1290,9298226494914899878030),(1291,15772000271),(1292,14942425704639981224002),(1293,133605830910099),(1294,15053106169082238533698),(1295,1135036313881641003),(1296,66525755678752),(1297,1040432681274515591),(1298,6863017558368784269427),(1300,633901471628318968659725148327),(1301,9150625516330419536014),(1302,6457108101409060773986),(1303,1117019716348993711),(1304,1058460275534323857),(1305,1094496770007195795),(1306,3763586179589405425670),(1307,129207784300683),(1308,96218878451851),(1309,1058467972988395667),(1310,1040455772562309263),(1311,2535548816574497813491397035114502),(1312,37783396465964291501490210),(1313,113811198886023),(1314,117570471193471488694116358),(1315,68726658187306),(1316,4026990623),(1317,11745411087),(1318,52896776753356905491193878),(1319,6457126067974921437199),(1320,788208004142424114),(1321,117570471175457090184601610),(1322,963141229284199191599240175638),(1323,6715321992094548140166),(1324,8389328925),(1325,2515315931222764106921791210274850),(1326,950361788171845811),(1327,1040455772562448559),(1328,8966176092742692946054),(1329,842273747645841542),(1330,128104312660038),(1331,517972787932512298),(1332,68724778598429),(1333,8929061902373466005673),(1334,65289705903524282327285908),(1335,66524480462880),(1336,1116992773615460380),(1337,138552290541649),(1338,1360014),(1339,319503),(1340,1392782),(1341,100065222058007),(1342,16616688732438838041762871605100363782),(1343,1602473784304346536324238242103311),(1344,8670811983992216232071),(1345,9445854480807251869865),(1346,4899520534),(1347,5302198294),(1348,1134992878205534240),(1349,16644178009),(1350,1121523314097250473),(1351,13825089566),(1352,68915671624574030218207382),(1353,136351656837177),(1354,828762946549137542),(1355,8412544060560386654376),(1356,9335079425928473149594),(1357,15052993575241854238749),(1358,1842027227269840925),(1359,68915671624570731414888598),(1360,73450656103665879947215002),(1361,8121000024),(1362,13825064993),(1363,1116992767172804638),(1364,12482723873),(1365,76472675437226785036771473),(1366,37782621630646255813632034),(1367,1103507265045233832),(1368,1062944631224893501),(1369,55617266144289887205113992),(1370,65288783476248604570755222),(1371,10470162465),(1372,9335146978822566682758),(1373,128101494120527),(1374,9445854495651665453209),(1375,8121024567),(1376,56631426146342),(1377,842269349062525062),(1378,851283145185796126),(1379,1053955570891857998),(1380,1842027227001577506),(1381,810742502202245148),(1382,9003105606937009897652),(1383,1058470169931014317),(1384,115459056443467),(1385,120959836307539),(1386,76473745663674068514472104),(1387,133605830926517),(1388,9335147004664311414965),(1389,1135020366264770638),(1390,138548666663001),(1391,10201727009),(1392,100617059377291),(1393,842269349196005408),(1394,8191345276107340619915),(1395,1035927981598785704),(1396,1103514962096447634),(1397,8670987639219748421766),(1398,7637866378407462453382),(1399,102264782659642),(1400,85772108242972),(1401,9150625516330956480680),(1402,8671005664617468125323),(1403,129204361732238),(1404,270248416590946333),(1405,1116991675178483801),(1406,136351924822074),(1407,8929061869933241499680),(1408,6912860174),(1409,9298010279250893029510),(1410,15503655095),(1411,127005874421792),(1412,8929174493463661822102),(1413,8929264564356160307254),(1414,14831779872),(1415,999910178286141472),(1416,55616380669045303061651592),(1417,73148535410284860999516305),(1418,1139532765609566362),(1419,8191291231262276198539),(1420,77380587629362526907965612),(1421,121508719468651),(1422,71636972226331059042861204),(1423,265729972281516046),(1424,10201784459),(1425,8120926288),(1426,73146838206245638688153714),(1427,842269349196734603),(1428,6899911046515867697290),(1429,9187573045476692795570),(1430,127005875388566),(1431,1359887),(1432,15503646887),(1433,9187505471138766872729),(1434,136901480013993),(1435,9150625516332499984550),(1436,927827290380050463),(1437,616563963369134864528970277043),(1438,133604757184693),(1439,7181254691),(1440,633900564306602812552703828134),(1441,94015492808778),(1442,12415631392),(1443,5903665253400881897533),(1444,75264598230903135491145862),(1445,68727262240828),(1446,15503646890),(1447,76473745663674070125183129),(1448,1089987120515678387),(1449,9150634526281876054182),(1450,8412566580757211185309),(1451,1837523629521862722),(1452,70730573000523566361731244),(1453,1116994974383554617),(1454,129205167079578),(1455,517946396431794191),(1456,517946396431958042),(1457,1522279350911811602),(1458,112434713450673575331061812),(1459,1139532765072941213),(1460,8671005642625088069800),(1461,1392806),(1462,113262180573242),(1463,1058467972115931278),(1464,129205167054863),(1465,10201727065),(1466,247614909260764835951126069254),(1467,8191291231262276444305),(1468,12282306727),(1469,113259563843727),(1470,247715573772009497),(1471,282270278373169389826809610246),(1472,990895282450432033),(1473,136351656124446),(1474,1117005965339328544),(1475,15503646862),(1476,4612231004563794296863),(1477,1058470170803470504),(1478,8375646064413279936594),(1479,824258249356419210),(1480,126456051843095),(1481,1392655),(1482,633900564712561804157841391796),(1483,9445854495652940890293),(1484,2150183034105558860369305910444102),(1485,262473514905463728072425013318),(1486,123315045737118949758746656),(1487,3911160136578470674482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c4fc89d91429 0x7944b4819f00ca 0x2b144e5812d0b56 0x14920e1c6270016) (w 0x38c23b82470796 0x1a743e0866101c2 0x199c1a785b10066 0x272c05c85ab138e)) (q (w 0xcc2cf40e3958a 0x27e42d881e580f6 0x70c2d580e312d2 0x4ec0058627158a) (w 0x234c000400b825a 0x70e3d5800081c7 0x21a5c7910001 0x10dc41b44f38aea))) (q (q (w 0x1de400045ab85b2 0x1c5627f88028cbf 0x1cfe037852d0001 0x4aa3bcc71515a9) (w 0x2cbc095473f8e7e 0x1f0650882e88f57 0x5ec47d819108e1 0x1f8e06886b68323)) (q (w 0x26aa46ec9a90001 0x179a109c7dd0426 0x1b1c48dc0f30516 0x218435b499b8c96) (w 0x192c36380f31336 0x1c941e78a9a9337 0x27dc54f49c78862 0x27e6128861093b3)))) (q (q (q (w 0x284619883390915 0x1c5438d821915a9 0x1c562b38a0d0b2a 0x28360fa80a50ed1) (w 0x1b0250ac43f1039 0x1aca513c6c3086e 0xc14167498d931a 0x1d1419d47e78fce)) (q (w 0x1c560df8714953f 0x13fc2b38b4f0615 0x11b429780348617 0x1a944db82ce806b) (w 0x43420c872a88db 0x1a96162889d0722 0x4ce33281330c55 0xf0a395c40f13a1))) (q (q (w 0x94433549b787a2 0x290e521800093a3 0xaca43bc00710ed 0x9545594ab19562) (w 0x216621188589567 0x2732394c7290001 0x2562c0a9014a 0x1dcc3c44ad580fe)) (q (w 0x17ca3b9c2b3050e 0x5cc59489c31472 0x1c6432182370002 0x282e0858a0b169f) (w 0x1c843138af1085d 0x175415f87a1014a 0x2d3c12080291416 0x152a052c5630e32))))) (q (q (q (q (w 0x1934505c4310986 0x189c2b380a50c76 0x23c438885630e42 0x2d3e03b800091e3) (w 0x2e8e53c8ba18be6 0x19245d2c437148d 0x191c322844110da 0x28e40d7800d160e)) (q (w 0x1e24326864307c6 0x2943138ba10ace 0x17cc5d18001032e 0x344ee85d4801b) (w 0x218431c400d91e2 0x1c8450540a5801a 0x158c1cb80a501da 0x2942052c5670c9a))) (q (q (w 0x15cc52a863f00fe 0x18cc32089ef0492 0x159c326828d0c7a 0x3431c864903ba) (w 0x3431c80a501a2 0x76a052c5f30002 0x65c13a884d01ee 0x1754009807b039a)) (q (w 0x190400085f3014a 0xa3400686390c7a 0x189c31885670c9a 0x23c617c847c814b) (w 0x191c4528a6713d6 0x7fc0cb80010676 0x1924328828501a2 0x1e1451980af0626)))) (q (q (q (w 0x158c31984050e42 0x18e42b3864d0a2e 0x10c43138631001a 0x18ce052863b0c4e) (w 0x159c32682870f59 0x19445a188528ca3 0xc4c4548647094e 0x158c03f898706d6)) (q (w 0x19462f985670c9a 0x1094454c2d10eb1 0x403f865106da 0x18c400686390ac6) (w 0xde431f83710be6 0x424052863b0c66 0x29d2052c0a50c76 0x22943a8402d805a))) (q (q (w 0x18ce1d7853908ea 0x17cc328c69d0001 0xf223a8c0a50baa 0xe2431889dd81a2) (w 0x28ce006863905b2 0xdbc1b8863306fd 0x18fc2f9807d06da 0x190c3a886451466)) (q (w 0x17542b3864d0ac6 0x9c016436f814a 0x2942ea836f0c67 0x29431985d486df) (w 0x18fc03e87328c67 0x158c32183790be6 0xf2c1d586330866 0x2942ea862706de)))))) (q (q (q (q (q (w 0x3b4430863086df 0x18e42b184310e42 0x361b78627001a 0x18fc03e802d06d9) (w 0x341b883790be6 0x362b180a50baa 0x17cc03c832706d5 0xb6006856306e2)) (q (w 0xffa03cc3270019 0x158c3138431080a 0xb4006807907aa 0x1e63138430805b) (w 0x3402e805714f1 0x10141ea83fe80bb 0x1e4006805d0ac6 0x36016863f06f2))) (q (q (w 0x3b431c8b7d0c21 0x343d8825704be 0x91c2b38772805b 0x20d202ec627001a) (w 0x18e430881cf0182 0x2b2c12d8261031a 0x18c4313802d00ba 0x2016c001001a)) (q (w 0x2d14006405d930e 0x189c01685670f12 0x8c406681da801b 0x18ec318816b0e8e) (w 0x42f98799063e 0x18f4320863914e2 0xb6020800d0c96 0x158c01689e1108d)))) (q (q (q (w 0x4002800d0c96 0x1060378936805b 0x1e64a081831455 0x121a052cb5308dd) (w 0x29c20c9c30f0326 0xc3e00682470486 0x1f321b7c6270cd5 0x1cd42ea448787a2)) (q (w 0x91c4fc8a711446 0x18ce016800d0c96 0x192a31dc0d70ba9 0xdbc31ec00d07a2) (w 0x18da1b7c00d0c96 0x211c06b830f02fe 0xdbc4fc8a710c66 0xc3e006864b0ac6))) (q (q (w 0x81e127851d040d 0x18f4006866b0c95 0x1e8431d8b2886df 0x35c43b451d805a) (w 0x35448588468c67 0x29c428e86330baa 0x158c1b7824713f2 0xc3c016800d0c96)) (q (w 0x1272006c6270c6e 0x2294334402d93da 0xdbe037835c861f 0x133428ec5e916c9) (w 0x253c246884d0af6 0x13361468b4b094e 0x8ba28ec57b0a39 0x75448082730246))))) (q (q (q (q (w 0x1fe2091c28d0492 0x1756091854b066e 0xf1a265c4cb0785 0xc642bb835d002a) (w 0x132c26a87c5013a 0x1a242de82f305f2 0x2d2c1d486f30daa 0x664253854b051a)) (q (w 0x11f2179c5c90d8e 0xbcc15e88d1086e 0x14742bd854b098a 0x1a242c986c7094e) (w 0x175433342f38de6 0x7743ef82f3114a 0x1b5434484cd0a3a 0xa345a583a90de6))) (q (q (w 0x1b1c38284a70a96 0xbcc091866685e7 0x1ec30641238d8e 0x51c0a5848c85e7) (w 0x130c520843288fb 0x6b401689ca8997 0x18de3e588ae8bab 0x210c48181110565)) (q (w 0xf6c4e84111881e 0x18ee1e8866a87b7 0x49c0768325161d 0x216c38483d10f6a) (w 0xf44424463d81a2 0x1ed431e86e10ea3 0x1d4231ec85b0e12 0x91c33547738f6a)))) (q (q (q (w 0x1dcc37089590102 0x1ed431e86b507a2 0x1a8442d87090cca 0x18ac3da83da8103) (w 0x20642d87090102 0x1bbc34282ab09f5 0x13ee24b855e87b7 0x8ba31ec85b0e11)) (q (w 0x304093877384d6 0x1f2e45c833a8183 0x18aa3e6c24b0565 0x93412886b501ae) (w 0x91c1268b0a8ff3 0x1c2c14686a10566 0x97c11148438d8a 0x37409942238172))) (q (q (w 0x4ce12e824081bb 0x2fc09988610d69 0x268c1ed4877824e 0x18ac33288770e12) (w 0x9dc14481d301ba 0x73c0c0886f04ea 0x4a4430806f0d6a 0x1ad206ec6c50d42)) (q (w 0x30c068862b13b2 0x3740cf8127017e 0x37635086f1032e 0x1a844bb897b12a5) (w 0x21be5c9812884ef 0x2c3408c40dd81ba 0x2c4404480870796 0x4dc06e80ed017e))))))) (q (q (q (q (q (q (w 0x1dc2e380b5027a 0x4ac043c6a100f6 0x4dc35081cd00de 0x22be09b883490ef) (w 0x108c370807314f9 0x1bbc36986850d8a 0x250609b80dd0086 0xa645aa81770a25)) (q (w 0x1c244a082810542 0x8c4119824d03a6 0x73c0b580ed0de2 0x374457812b0d42) (w 0x10624a0c563026e 0x18402781190076 0xf8c4a980b9171e 0x1bc445789410d6a))) (q (q (w 0x4dc06e80ed0d42 0x2e3a027c877027a 0x9044a98215022e 0x1a8437883e30426) (w 0x34435a4117827a 0x13c05f8087022e 0x13e09b80dd01da 0x34435a89f71649)) (q (w 0x182c02786a1017e 0x45e12c8b24810f 0x101420d8b890e15 0x1ec4384811b0d8a) (w 0x3b410c825f0172 0x85641a81ce8427 0x21c1098953031a 0x374350813d009e)))) (q (q (q (w 0x1eaa027c60b026e 0x1ad4475808781a2 0x3b4378811704ee 0x4dc06e80f30d8a) (w 0x5ac0f18232822f 0x1cc0ca82490427 0x344095873f13ea 0xe42e387a10d6a)) (q (w 0x1e6407886d31332 0x1b1421186e10d42 0x86609b80dd01e6 0x1bc0398213039d) (w 0x2e3c35a80d10256 0x45c10c895303fe 0x1b1421187990dc2 0x13c32480f301e2))) (q (q (w 0x37435086d30c16 0xefc1ae404f826e 0x4ac1aa83c681e3 0xc1c06181178866) (w 0x18ac09b84230dc2 0x2c0437e404f809e 0x1b8406886b50302 0x1bc0e4812b0846)) (q (w 0x4dc35087dd0372 0xde407841b9809e 0x1b8409280f19092 0x84e09b80dd0846) (w 0xb641ab81690921 0x17ec2ed85cf16c6 0x2e4c0398703032e 0x1a14109812b142e))))) (q (q (q (q (w 0x108c37080f50da6 0x1a8402789650d8a 0x13e09b80dd0372 0x3760e683630945) (w 0x19920b4c2110ed1 0x6e642d804f809e 0x10cc0dc83d10e11 0x20a45a542118f6a)) (q (w 0x2874109c57b0a56 0x1c2c452821985f2 0x1b4c34287030422 0x1ed421884330dde) (w 0x164c14786c48423 0x13042a382871396 0x9de35086ef0d0a 0x14642a088290bbd))) (q (q (w 0x84421983a304ee 0x10c43698a190816 0x9de38586ef0f6a 0x269436284430ba9) (w 0x92410086b51412 0x12243da82b3048e 0x131c2a1857b0d42 0x286450e85a304ee)) (q (w 0x10c437786d30d0a 0xf3c38582110f6a 0x18f213bc7b50866 0x1bf2147c04f07b2) (w 0x6e438488cf0102 0x122402786ef0da6 0x10c41d1828f0a7a 0x84413b87b50866)))) (q (q (q (w 0x1a842ba8afe8103 0xedc58e42118f6a 0xa3e3da863a84ef 0x2694121817f108d) (w 0xc1c3fc8846860f 0x1a841478247134a 0xf6a147c709009e 0xacc262820d098a)) (q (w 0x1ed414786b5049a 0x836384853d0102 0x148417a83d71045 0x182a147c2b30a4a) (w 0x1a841bc86e116ee 0x83217ac371009e 0x60442341b98372 0x210c28e420d82fe))) (q (q (w 0x175435a82490d8a 0x1bf438181810422 0x202c0cb8461091e 0x73c0e6831302d6) (w 0x182c168807f06d6 0x130c26282f50dc2 0x1a140dc870b06f2 0x13c3da86a10dde)) (q (w 0xaca027c08106e2 0x99a040c1270ee6 0x6e60db815901aa 0xd9c27185290fd9) (w 0xffc58d82828423 0x1f142468313032e 0x160c0934267894e 0xd762748b4a85eb)))))) (q (q (q (q (q (w 0xdae14688791201 0x98e1e582630365 0x21321edc973009d 0x115c557451983ba) (w 0x15d6272804e8a87 0xf120edc1db04e1 0x1fc30645838712 0x1e6430645c7839a)) (q (w 0x18ae527812a8c17 0x18aa0e3c2f3038d 0x74c35b866701a2 0x26e2179c7f7050a) (w 0x4bc14e860d1342 0x199c141868705e6 0xbce142860b0e8a 0xbcc471817f038d))) (q (q (w 0x2120e3c283000e 0xf2c0d981d10112 0x6a41e3824702d6 0x199c16c888101a2) (w 0x13c37f86e30e0a 0x28445c81d305e6 0x71c2eb81f10d6e 0xb641af41c78b8e)) (q (w 0xc4c3e9806f0c17 0x1bfc37181c71326 0x71e17984430b8e 0x69637a8ae10349) (w 0x1c343d68ad10f89 0x10dc26a8389034a 0x21c41438a370e0a 0x1bfc0e981c70506)))) (q (q (q (w 0xa141798443009e 0x199c0978936834b 0xa740e481810d6e 0x1a1c14181a51372) (w 0x20c43e9806f035a 0x2a42097c1ad034a 0x1adc31681f112da 0x1bd405f80d10186)) (q (w 0x199c08482530256 0x1dc2eb41c780de 0x71e0e3860d00f6 0x237a0f8c375009d) (w 0x1a0c3eb82f38a9a 0x7de0fb881d09c2 0x4940778a871535 0x14b429d437580e6))) (q (q (w 0x1d32315c2610a5b 0x4dc005462d8016 0x4324c74d0c7b 0x21344ce85ea8ccb) (w 0x17a2f5c1d303ea 0x68403b823d07e2 0x1942f584e50cda 0x2694220886d16b2)) (q (w 0x199431386690cae 0x9742b1867f0002 0x17e3a681370276 0x17740cb836f0399) (w 0x101c18789e7099a 0x265c2a584290816 0x198c327865d0a2e 0x195c334805f0caa))))) (q (q (q (q (w 0x17e09b80010cca 0x20420d0c1a30001 0x2e7a1b7c8b70a12 0x2b92214c1dd0492) (w 0x133619384230832 0x7f2272c43f172d 0x7a402741fd8992 0x7b60f6804e83d3)) (q (w 0x13a281c503009d 0x138402745078a0e 0x137e26f804e89c3 0x13a271c4e3009d) (w 0x1d14027443f887e 0x10f6264843c8a13 0x13a26cc4d9009d 0x13240fd44dd89ba))) (q (q (w 0x13fe27f804e83f7 0xe621c8c391009d 0xe5c02743998992 0x136e26d804e872f) (w 0x13a0f9c1f3009d 0x7d402745018a02 0x17763b8804e83eb 0x1eda221c4c90885)) (q (w 0x202402745eb8992 0x1a0e3ff804e8ccb 0x13a2aac555009d 0x1ac02746858fe2) (w 0x1a8626488ee80d7 0x13a35ac845009d 0x132416045d98bb2 0x1b163fa804e8583)))) (q (q (q (w 0x13a369c4c9120d 0x128402746e192a2 0x1bbe416804e8943 0x21c2378c94b009d) (w 0x13241da46fd8992 0x1c0e410804e876b 0x13a289c4c90a25 0x213c02747098fae)) (q (w 0x1d163be804e8e17 0x13a2bfc57f009d 0x1cec0274771904e 0x1dce47d804e8e77) (w 0x13a3bec91d009d 0x21cc0274347868e 0x1ed6474804e8f57 0x13a3dbca1b009d))) (q (q (w 0x21b402747d791c2 0x16562ca804e8fdb 0x13a3f8c8bf009d 0x132451443418682) (w 0xe9e1d3804e8feb 0x13ba39ac735009d 0x2b3402744ef8992 0x1ffe56b804e8ff3)) (q (w 0x13a404c8bb009d 0x13241ca480b95b2 0x2046408804e872b 0x29aa3bfc77f009d) (w 0x247c02748218992 0xd36264834c9047 0x217a413c4c91611 0x207402748298992)))))))) (q (q (q (q (q (q (q (w 0x6e00d804e903b 0x1fa2416caa1009d 0x1fdc02747e98992 0xeb626483ac8fef) (w 0x13a421cb2b009d 0x1e0c027484592fa 0x213e2648b128f07 0x13a42dc4c91141)) (q (w 0x25d4027485f9692 0x21c6493804e90db 0x21fa439cb3d009d 0x132410d48778992) (w 0x8e011804e8437 0x13a3cfc79f009d 0x132402d405380a6 0x21e626488e480b7))) (q (q (w 0x13a3a7c4c90e9d 0x1dd4027480f901e 0x1196232804e8eeb 0x13a0c4c4c90311) (w 0x13244a1487f929a 0x6fe0df804e9143 0x13a3aac755009d 0x2ae402741918322)) (q (w 0x1de63bc804e915f 0x13a45bcb95009d 0x1f0402748bb936a 0xc2e185804e8f83) (w 0x13a45fca15009d 0x1324319446d88da 0x1c5638a804e8c67 0x13a46fca9f009d)))) (q (q (q (w 0x132457448e1941a 0x13262648b5091c7 0x13a352c6a5009d 0x84402748e594c2) (w 0x136026804e8423 0x13a0fbc1f7009d 0x17c02748e9957a 0xdbe1b7804e80bf)) (q (w 0x21a2027c4e5009d 0x4f43ca44e587be 0x278c2a684e08f2b 0x1c2456182828a9b) (w 0x21a61e585388e13 0x1b7c475c4370919 0x210435548ef8dba 0x241e23b889a91f7))) (q (q (w 0x1eba242c15f0909 0x26c400047af80de 0x247e42486ba923b 0x1602493c8490d55) (w 0xb142d686a1131a 0x21dc21186af1066 0x25222c0c43d0d66 0x160435b866b049e)) (q (w 0x212435588770fce 0x1aa433786ad0866 0x102420283cb0d5e 0x102631c81390c72) (w 0x18e420483cb10a1 0x18e41e58a588813 0x138a204c4090d72 0x10fc3cf458183a6))))) (q (q (q (q (w 0x21de1c484de90a3 0x1a9c08989010d71 0x250e0cb8a789283 0x28b24a5c43f0ba9) (w 0x1ec03c8183086a 0x253e07687de929b 0x195a4a8c0ed15a5 0xaca4a9ca05127e)) (q (w 0x11fc3c149658f8e 0xbfe17f893292e7 0x1e4c05e80a30ae9 0x160205ec3b70442) (w 0x23142d9422189ce 0x10cc1e683cf0862 0xde408986a90d5a 0x44c42443b78912))) (q (q (w 0xede1db83bf0b03 0x1e4e1e581131075 0x1e4c3d489150ce1 0xb3c1d584cd0bfa) (w 0x101421184090d5e 0x133608983cb085e 0x23ac24581990631 0x1a9c26686b1131a)) (q (w 0x102416783ab1366 0x1f9c35984a70846 0x16443f284050d5e 0x10bc19b840706fa) (w 0xd4c1e581130866 0x122a0ccc6a90d5a 0x1ac44c688eb111a 0x16443f284a70d66)))) (q (q (q (w 0x1aa435682ed0b5a 0x66421e86b30d56 0x10cc19b86ab0fce 0xf2c21784070d5e) (w 0x44c21983790226 0x16b441941998796 0x1abc20287e7087a 0x6641bc86ab0d72)) (q (w 0x44c1e5842f0866 0x1aac35787e685db 0x44c1e5843306f2 0xe2c1d484d08757) (w 0xeac4c685cd0717 0x43c35486ad06fa 0x10cc21783370812 0xbb40cc83cb0226))) (q (q (w 0xbdc556835c8333 0x19bc35689c90a3e 0x1acc35b83cb0d52 0x10bc35586af0fce) (w 0x6641e581130866 0xea4262851e85db 0x43c35486ad0b9a 0x1024219837d066e)) (q (w 0xf2c08986b7085e 0x249a0ccc19905da 0xd4c0cc42ed8846 0x66608983cb124e) (w 0x1602176c11305d9 0x1c7c2fe42f78796 0xbb417b86ab063a 0x6661e581990d22)))))) (q (q (q (q (q (w 0xb1e163845310c9 0x10f2176c113124d 0x73c0e48a3d0346 0xeae0c0896105ef) (w 0x1144163440984b2 0x11fc2f542c78756 0x74c27043ab858a 0x133620d82a6898b)) (q (w 0x1e5a268c85d108d 0x147e0b3877514ba 0x22422c0c5670cfd 0x160437a8afb1056) (w 0x147c00087530dd2 0x5940b0845102ce 0x14f43668453088e 0x121c1238a248b03))) (q (q (w 0x15942b386f5041a 0x11440b387530dd2 0x1604229816502c2 0x18ee126863a8b03) (w 0x59c2d484cd0ec5 0x18ec35744cd82ca 0x1bd42b1882b0b02 0x10c2266c4cd0ace)) (q (w 0x133400045819292 0x16a642e8104899b 0x129c109882f1439 0x19fe366867b088e) (w 0x22645c588db0db5 0x1144505867f0dda 0x133434786bf0596 0x20ac0b3816502c2)))) (q (q (q (w 0x5940b082cb8dd2 0x287c426467f82ce 0x584266868f0d7e 0x774228816702ca) (w 0x114400087530d5e 0x1a4633f86bf08a6 0x252412388690865 0x5ac0ee822d1056)) (q (w 0x11443a9846f0d5e 0x19ec229844708ae 0xd7437a867f0d9a 0x1eb45a584f1080e) (w 0x1afc14686910dda 0x5940b084cd0d1e 0xb2a266c00102ce 0x114428f80010ea6))) (q (q (w 0x5940b3816108a6 0x8642e142cb899a 0x19ec2238849107e 0x11ac2da42198d9a) (w 0x1abc36d80010ea6 0x2bec09c863b1092 0x158c2b386430dea 0x11442b087630542)) (q (w 0xb2c22a845308ae 0x114e0b0816702ca 0x25242bd8b570865 0x19ec22382b30416) (w 0x1a3c20584070d9a 0x114c0b3816502c2 0x1bb45a5882b080a 0xb2c22a84510f22))))) (q (q (q (q (w 0x58420284530d1e 0x82e000816702ca 0x21244f584230db5 0x20ac08383d30186) (w 0x1a3c207864312d2 0x584165840508a6 0x1bb2266c16702ca 0x436d87910432)) (q (w 0xb2c22a84510846 0x59c0b281610d1e 0x866415840508a6 0x1dd435782ab11cd) (w 0x8644d983990ee2 0x189409e811b016a 0xa1c4b48605099a 0x103c32181070416))) (q (q (w 0x114420284530d1e 0x59416582cd08ae 0x2522105c16102ce 0x10bc21883cd0a92) (w 0x82c366867b088e 0x2bec2b3871a8433 0x5940b081670796 0x82c10c86f9085e)) (q (w 0x11d418741619056 0xdfc1d7850b0a72 0xf2c1688b1706e2 0x26f433183c50792) (w 0x9742fa81610712 0x35c05f88470cce 0x11ac06c4165928e 0x596054816501b3)))) (q (q (q (w 0x1e0206cc0a901b1 0x108c0b280a911a6 0x246400041658002 0x441a891882cf) (w 0x2a405f80d901ae 0x3660b2813702ca 0x36421183270e51 0x5961c483c881b3)) (q (w 0x36606c80bf05a2 0x2a406d80291485 0xf44386402981b2 0x3663e884908153) (w 0x2a20fcc72d03f1 0x82e290852509d2 0x1cc210cc161059d 0x5843b542cb82c2))) (q (q (w 0xb3e0b08732859b 0x22007c161001d 0x584419400982c2 0xebe0b084188733) (w 0x107220cc1611221 0x58417e441d82c2 0x111e0b0850485fb 0x225a228c1610de1)) (q (w 0x584381445382c2 0x115e0b0888288ab 0x270a266c16112c1 0x5844eb450582c2) (w 0x15260b087aa8a3f 0x1efa2dac1611531 0x58454b460582c2 0x190e0b0892c8c4b))))))) (q (q (q (q (q (q (w 0x2cca33dc1611059 0x5844d5467f82c2 0x1abe0b089d28d23 0x251235fc16116a9) (w 0x58418646cd82c2 0xdfe0b0837e861b 0x271236dc16116b1 0x5844ec46ed82c2)) (q (w 0x1bd60b087788de3 0x227237cc16110f5 0x584185470382c2 0x11b60b0846c8617) (w 0x1a9231bc1610c6d 0x5841b746a582c2 0x1c6e0b0888686df 0x137a0b0c1610811))) (q (q (w 0x21f41c7440989ce 0x20f41e4839d013a 0x49c021807305b2 0xea4458438f8256) (w 0xe765a587ad0566 0x4041cb88730235 0xf2c20287148e53 0x57c2da8b188e63)) (q (w 0x61c42445b582c6 0x6b42da81878fde 0x4422dac7b10d0e 0x18c425686691126) (w 0x26a408383e904fa 0x279c31685b501da 0x196432e864f0846 0x95c28f871887d3)))) (q (q (q (w 0x1afc4e5451f82c6 0xae415a89b68b6b 0xad44ee86588e67 0x1bb446047638572) (w 0xd043da892f1062 0x1dae21f894b035a 0x1dc615b82b50e1d 0xd9e3b883670d95)) (q (w 0x5ec37688090da1 0x7d41218aed0f8a 0x4cc12e86d703d2 0x1b5430f846b0ace) (w 0x2fc1e1873307a6 0xaec15b82b50792 0x7a63b186a90572 0xf4c121825d0c3d))) (q (q (w 0x118c1e186d502d6 0x1b3c1e480bf106e 0xd9c3b886cb03d2 0x1aa415c82bb056a) (w 0x104c1cc41e98ec6 0xae415d84d4856f 0xa2c57c436783d2 0x187e2a181328827)) (q (w 0x118c0b581cf0d29 0xaec15a812b00de 0x2fc3678659026e 0xd9c0e987408d97) (w 0xaec15a86cf0d96 0x135215ac7630d52 0x7a415c82bb03a6 0x1da405f821483d3))))) (q (q (q (q (w 0x60432c813703d2 0xad434a87630d52 0xad60c08a4a83d3 0x53215cc82915e5) (w 0x5fc51b86a30212 0x147c0bc860482ff 0x60e0c1800082f3 0xaca0e2c1c50001)) (q (w 0x154215dc7890c4e 0x16e42c243678532 0xcd402580fb0632 0x216228fc8eb0922) (w 0xd2644c83250692 0x59a2a8c3730861 0x1cb40fd45b980de 0x19660ae8b6883f7))) (q (q (w 0x8cc502804316fd 0x1a560f48861126e 0x11c2296c06f0a59 0x158c12d817b1682) (w 0x2a34000417b8902 0x1a8e21f886288e3 0x26540d685dd0391 0x1602354c15d0ac6)) (q (w 0x19a22c0c1e9055e 0xd0c10c46cb826e 0x1b4614f82828d9f 0xdbe1b785071021) (w 0x2a3c41f88c71439 0x32c33481e90cba 0x1b561e780d1077e 0x74c1178247030d)))) (q (q (q (w 0x23e41e483890aea 0x1b5e02f84410ac6 0x62c09e801f0b3d 0x181c4c381cf0f3a) (w 0x49c1c7806f01da 0x436a86d70256 0x7e0f4805f02ba 0x5140a58ac10cf9)) (q (w 0x1b5657189408b3f 0x91c36bcabb0a75 0x7c35986b90daa 0x42b183cb0b3e) (w 0x4c51f401f80be 0x1aec0c5836b01ea 0x3b40218987039e 0x1b9449b886100de))) (q (q (w 0x1aac36c867713ce 0x574211805f003e 0xf3c00085630cb2 0x211200fc1e90796) (w 0x110400f871507ca 0x7e1e580010cb2 0x283c4fe852d126d 0x62e2b186ab13ce)) (q (w 0x1bc374871b006d 0x23a40688937071e 0x14b60f4859f0ac6 0x158c4b48261030d) (w 0x1a4c13086d68dab 0x1b5429686b30d72 0x1bd4000805f0316 0xe3a36ac56311d2)))))) (q (q (q (q (q (w 0x44c32a86b1076e 0x133236bc1e90cde 0x9243f946a98d52 0xa3448084e70a8e) (w 0x19a432786571006 0x23a437a852d12d2 0x1772296c1e90ac6 0x1bc26681cf04c2)) (q (w 0x14b4215873d1426 0x7c36a86a90dae 0x23a41e783cd0846 0x10ae1e580010ac6) (w 0x7c2158aa50315 0x42b188e90846 0x2c7415d401f8796 0x2b3c12380a1093a))) (q (q (w 0x14ec28481590346 0x15d423f82390a86 0xfc41fa85010432 0x128451b832107ce) (w 0x158c1a0843f116e 0x108c0b088208317 0x199a0b0c15f0002 0x178437142398bc2)) (q (w 0x2adc54588488857 0x104a250c4230c02 0x2fc355813303a6 0x18fc47a813110c2) (w 0x2adc21189e70d76 0x180c5ba44a18942 0x33c06480710bee 0x17fc0f48131163e)))) (q (q (q (w 0x10c42f9840d0bea 0xfac2508ab70866 0x3cc403440d8846 0x17c42ff85f50be6) (w 0x2a3a250cab7081a 0x2e4c58f44cd8846 0xa2c0798275032e 0x245c0c787188a5b)) (q (w 0x7a442b418f84b6 0x17c60f38a248bbb 0x263a301cb71126d 0x13ba31fc0090a0a) (w 0xaca0d3c29d034e 0x97445346a99276 0x10ca36ac5630002 0x72236bc3c706aa))) (q (q (w 0x5b42bb471b8932 0x34444082330612 0x8ac1e4472d83d2 0x104381422b8352) (w 0xb6446284308083 0x166c5ab817106e6 0x1cc36b85770af2 0x7a4093812b01ee)) (q (w 0xeae2b183aa8daf 0xa2b8c1e90ae1 0x7a42bb400383d2 0x15e60f485788aef) (w 0x233a399c1e91071 0x7a42e6476383d2 0x16de0f485b68b9b 0x16422ddc1e90b75))))) (q (q (q (q (w 0x7a42de459183d2 0x16360f4858c8b7b 0x15ba2b5c1e90ad5 0x7a4463456f83d2) (w 0x177e0f485de8ee3 0x16ca3bac1e9103d 0x7a42fd45b383d2 0x17be0f485ee8bf7)) (q (w 0x2862077c1e901dd 0x7a404c477983d2 0x1e460f48a1c8133 0x29123c9c1e914a5) (w 0x7a454d479783d2 0x78e0f481e28f3b 0x29fa3d4c1e91225 0x7a444847ab83d2))) (q (q (w 0xf860f483e08f6b 0x2d5a3dfc1e914f9 0x7a403a47d183d2 0x1f960f489f480eb) (w 0x2e723f3c1e91291 0x7a44e347f383d2 0x81e0f48206900f 0x442265c1e90995)) (q (w 0x7a4147411183d2 0xbd60f482f4851f 0x76a404c1e91559 0x7a41ba41db83d2) (w 0x7a60f4838e86eb 0x8862918221045d 0x8d21c7c42316dd 0x58c0d342358ac6)))) (q (q (q (w 0x204650089ae834f 0xc9e1c3832705f9 0xc9a40fc0f304e9 0x2a4c159432787aa) (w 0x1b0c26b87049053 0x19a2415c7070d66 0x2baa416c6311206 0x54c19384231476)) (q (w 0x1e162118785064e 0x23141e783cd0b99 0x29cc392c4310e4a 0x19a437286f70a5a) (w 0x20e612e89a49067 0x228c41948578002 0x53411a888a9067 0x97439c87190f42))) (q (q (w 0x4dc41942358002 0x8d436489a50cd2 0x1efa11ac00104ba 0x1c4364868d0dee) (w 0x1ae4068812b00e6 0x20ce21186e50cd2 0x218e07a86d70465 0x20ce33481371065)) (q (w 0x4dc43dc8490dc9 0x20f243ec66915ba 0xc5406c488381a2 0x1c403984b702d6) (w 0xf2421b81a900de 0x110c2ea87070256 0x1c044518883003e 0x4dc543868d0dee))))))))) (q (q (q (q (q (q (q (q (w 0x36635c80d10dca 0x19fc29b854306d1 0x1bc3d98b930d1e 0x158c093812b01da) (w 0x3442b181e10cd2 0x443e8669026e 0xf2c42443698d72 0x21f406c83690a87)) (q (w 0x19a44198001026e 0x85206cc4230dca 0x20f438043698302 0x406186e506d2) (w 0x8d409b862f15ba 0x366211866901b2 0x364054842310f5 0x206cc669026e))) (q (q (w 0x23143e842358fa6 0xefc419c7710d1f 0xcdc1cf487b8196 0x133c117487d85de) (w 0x45a441c24d0a46 0x266400048878796 0x7d421a8740911b 0x1eec0e847419046)) (q (w 0x1eee51b81af086a 0x16e603787410b72 0x1c9c49484e710ed 0x1d7618b875c8e83) (w 0x13dc05981d7041d 0x16342c58289049e 0x2ce0b785990ade 0x5be138804904e5)))) (q (q (q (w 0x75e1398229024d 0x1e12107c56b0ae5 0xd1a27bc859064a 0xa94090458b887e) (w 0x27045c5458d80ca 0x27bc156827090ef 0xa5c088489183ba 0xa5e0b581a88223)) (q (w 0x242a0d7c1af1195 0xa1c537416982d2 0x11e02380749127 0x90a3eac4050fa9) (w 0xccc21848979312 0x2102199c37306b6 0x12d244cc44b089a 0x181225ac563031e))) (q (q (w 0x73408c80390172 0x1dc096823d0476 0x186313874d00c2 0x3a08cc9590001) (w 0x164a11dc0b50b1a 0x5442bf423d8ef2 0xa34307458d82a6 0x2276091870c8ef3)) (q (w 0x22c63ef82ad13dd 0x245bc16d00e9 0x2c00048c18dfa 0x13d627a823c8017) (w 0xc6e2b885c50635 0x1f441e382ef0865 0x17ea463c40b0f22 0x22ac11948cb80e6))))) (q (q (q (q (w 0x6a2455c12b00de 0x66a467c0170032 0x147c07d85850b42 0x10dc26a809d021e) (w 0x33c59c812a81f7 0x233c2d1858701fa 0x135404e85ef0336 0x2a1207dc0fb086e)) (q (w 0x15c42db80cf05ba 0xcd418c85c50cb6 0x1b6407d88eb0922 0x27426983a10cee) (w 0x124204ec43709aa 0x1ea207dc0490096 0x162446780fd1672 0xc642e285c90ae2))) (q (q (w 0x124428f8335021e 0x26c142819711d6 0x10dc07d809d03a6 0x27635d80ed0cee) (w 0x158c299850f0bd5 0x3f60ee823281f7 0x66e12b83850a6d 0x10c216ec42303dd)) (q (w 0xc6616e84050276 0x1e941898a1706b5 0x26045c943358ac6 0xa9420f83330abe) (w 0x188c2b186110b9a 0x3241df87708667 0x1ea41ba812686b7 0xcd4199879d06b6)))) (q (q (q (w 0x108c31086130862 0x188c16e83190276 0x2b741e783cd0c2a 0x4ec0f7843085bb) (w 0x1bc4c886528667 0x158c095873f0002 0x26545418218866b 0xcd21c2c5630ef6)) (q (w 0x184c0628333084e 0xb7430b84b50846 0x2b740d983cb0a1a 0x260c490861685bb) (w 0xb7418c85631006 0xb761e581b315ba 0xc662b187b11169 0x1e4407b88cb0e65))) (q (q (w 0x158c146836b0bce 0x2182199c6150c46 0x186c06281dd10c6 0x184c30a86230666) (w 0x66e2b1819a8667 0x5ec12d85130e31 0x20fc310417b8ac6 0x67c00043a18846)) (q (w 0x103c30886af096b 0x66c0bd86170742 0x18841998aef0a7a 0x6cc1e782dd0846) (w 0xdcc2de417b8796 0x66e5788a8901de 0x66c18c83350c2d 0x1bc0398001130e)))))) (q (q (q (q (q (w 0x314430893701da 0xccc577817b0c36 0x185431181b30796 0x108c31083cf079a) (w 0x4ec16e853d0c26 0xd6c2e58b6282f7 0x1e4421285910bba 0x3dc07a836b0816)) (q (w 0xf2c2b1828d0bce 0xf3c1e686150c46 0x184c211862105ba 0x18740d9817b0276) (w 0x1e442a885bc8337 0x49c09580730bf6 0x188c30e819b018a 0xb741e783cd0c2a))) (q (q (w 0x4ec30984230c42 0x41c0888af08337 0xc660f9896d01da 0x1ad418c818f0c2d) (w 0x185431183cb0ac6 0x5ec0d9813b05ba 0x1ec429b418f8336 0x158c3be850307e6)) (q (w 0xc044a586588633 0x14f40f788a50002 0x66c0bd842305ba 0x19ec00041ef831e) (w 0x98c23a81ee85bb 0xf2c18c86170ac6 0x6cc0bd819b031e 0x184c0c780c5066a)))) (q (q (q (w 0x1720bdc3d30276 0xb3202ec0ed00de 0x63e38a878308fe 0x176093805d0255) (w 0x14da0cdc5630d45 0x7be2b187b11166 0x10ba131c28d0f99 0x10ca18cc5630faa)) (q (w 0x10fc59b4333951e 0xe8603c8000866b 0xf4e07b80f5116d 0x882287c9630001) (w 0x20f435842218b06 0x4ec0bd88488a27 0x14ce44183c48a3f 0x147e211851f0c41))) (q (q (w 0x22b8c76b0001 0x19dc43e458393d2 0x45c21784330db2 0x49c09580430032) (w 0x16261e38587878a 0x16860bd80c30846 0x22dbcb3b0431 0x243c0cd45c582ee)) (q (w 0x8c20cdc481087e 0x189210ac21502d6 0x1f4a2eec71902e6 0x62a2f5c99306c6) (w 0x11b443f85750b6e 0x10fc5c5832107e2 0x20c5c4230336 0x5ec199419b82d2))))) (q (q (q (q (w 0x259a0bdc5a10846 0x172c2c845a194ca 0x231420383771192 0x5ea2dbc42f0866) (w 0x23e41e3417b8276 0x23e42db45cb8b12 0x17be2c4865d13ce 0x1c4094804b0c15)) (q (w 0x23141bb8929096e 0x20f42178433019e 0x5ec28f437785b2 0x230c5c68af282f7) (w 0x41b480bf077a 0xd9c538451f82f6 0x1bb40a68375140a 0x1e441f816b02ee))) (q (q (w 0x261c37e843d1456 0x1a245af8afd0c06 0x1bc06883d10de6 0x1dbc43080ed126e) (w 0xf4437180010a3e 0xb1a1b3c76d0846 0xda405f88c302d2 0xbb20b4c17b0002)) (q (w 0x5a60b4858901a2 0x108c1b3833306ce 0xd9e42b817a858f 0x285c3484369858e) (w 0xdd6037817b13f6 0x1a9c3cb88850b21 0xbd228fc6ad0cde 0x5240ee81df14d2)))) (q (q (q (w 0x147c0e7816b0466 0x49c34880fb08ea 0x364095807300de 0x7840958375142e) (w 0x166a07dc17b0ac6 0x5c0b8c1710aee 0x1aec0ee80f50466 0x116407d86770d56)) (q (w 0x3ee093812b0086 0x20fc31c84051555 0x5ec35385fd0a5a 0x83a17ac12701da) (w 0x5240ee81df0d7a 0xbd450282330492 0x27ec34881cf02d6 0x49c021806f02f6))) (q (q (w 0x1b0a0efc12b00e6 0x147c11981dd0b86 0x21940e7847502d6 0x7840ef80d90756) (w 0x1bc093817b0ac6 0x4ac03980fb087a 0x1aec0ee88aa81f7 0x1a4207dc0fb0d56)) (q (w 0x3ec0efc1ef130e 0x49c09580ed00de 0x3ee0bd856303c2 0x1aac1bc8833107d) (w 0x34406486ad0cde 0xf341e780fb077e 0xb1c1b480010796 0x3ee21181690846))))))) (q (q (q (q (q (q (w 0x27bc0b4c2ab0851 0x25a414f882c83df 0x195c1f485b51396 0x42448a8f03de) (w 0x5ec2b181e10cba 0x14343a4896883df 0x77429b81870cae 0x8c4119824703a6)) (q (w 0x17d434e897102d6 0x7bc21e883f080a 0x195432d856303c2 0x5ec00082c706ce) (w 0x10c41e5887b01f6 0xd9c32a8a8f0866 0x193c32e82c70cb6 0x4dc07dc42301f6))) (q (q (w 0x2e3c34f843c830f 0x18cc427897112d2 0x5860bd818102c2 0x15742b7828702dd) (w 0x1ee425f841b0b32 0x148c06580d309ce 0x44c5c1853303ba 0x18b41e88aa902c2)) (q (w 0x158c12981870c9e 0x1d3431384590002 0x1f3c51e416181f6 0x65c0b5853703a2) (w 0x27bc4488233048e 0x10e20e8c1dd0ac6 0xd642ed87d1062a 0xefc065877109aa)))) (q (q (q (w 0x11641e581d1077a 0xcbc1cf41ef83ba 0xb6c16987df02de 0xf1c1e282ad0832) (w 0x7740bd89ef03a2 0xab612f8ab483a3 0xbdc0b582b112a5 0x158c0f082ad12d2)) (q (w 0x253a156c12d02f6 0x19c0908795050e 0x37c4ce808a858f 0x106403382c7016a) (w 0x10140e880bf055a 0x2aa408981ef085a 0x193c3168367151e 0x2a940b081870cba))) (q (q (w 0x189c096817b0002 0x1e02045c0fb0e9a 0x108c04540df80fe 0x5ec18f8b8e8117) (w 0x1dbc17640fb8302 0x3d407b807482c3 0x49c4a883c4830f 0x7be2bd87d083a3)) (q (w 0xab61f585e10c19 0xdda07ec0d101f9 0x1aec1e886bd0ce6 0x1f2a163c6c10d8e) (w 0x5fc37883f51502 0x28dc0bd888f1326 0x110c00082c705a7 0x21243e38a0285b7))))) (q (q (q (q (w 0x4bc19d83d103a6 0x4163899307ea 0x22c15682db0886 0xb644628774825f) (w 0x1bfc163c83f06f2 0xb6e2cf884907a2 0x1fa44fb892113f9 0x6d406a840509ce)) (q (w 0x1b8c33c8b8f0976 0x42b182db0dba 0x28dc244863302f6 0xbd60bd80010886) (w 0x1b8c17bc63b0d55 0x4bc13482f505b6 0x24da097c4890116 0xbd63588b9116be))) (q (q (w 0x20841ca8985088d 0x158c12e8b8f0cda 0x2e621acc44302f6 0x20fc1bc83cd079e) (w 0x1af448f887505b2 0xb1a1b4c6c10d76 0xdd604582f50b3e 0x218449b83d301f9)) (q (w 0xdd436e86770d56 0x4bc1ac848906d2 0x40458443146e 0x142c1c2844686b3) (w 0xf9c25684190676 0x264c2ea834307ea 0x4bc1ac81ad111e 0x22c221817b0002)))) (q (q (q (w 0xf341e78b9a825f 0x23e454788490862 0x4bc24489e70cba 0x964410412f8116) (w 0x68c06e41ad82f6 0x2e2c1b1869081bb 0x5ec5c785eb035a 0x2e0c33543298652)) (q (w 0x108c097433b8cce 0xa5e14b8896825f 0x158c29d8a650521 0x225a1a1c17b04ba) (w 0xf2c2e580bf0b42 0x6921a1c5630686 0x42e2eb81ab0216 0x1774445814f1031))) (q (q (w 0x42c12e8237124a 0x35c2e583cb07a2 0x158c37880bf01aa 0x1b020d5c17b0002) (w 0x1b7a17ac66105ea 0x1bc0ef43599136 0x77e093812b01da 0x34433783770d55)) (q (w 0x3621b1c0d10d5a 0x7fc242857b0f22 0x1b7437486ff107e 0x12da1b4c6e70cfa) (w 0xb6403983c9118a 0x1b8c34486f3107e 0x49c02183cf07a2 0xb641ac43758256)))))) (q (q (q (q (q (w 0xd0c0b5847506b3 0x9541ba82910a76 0x158c095806f0d22 0xa461e5817b0002) (w 0x2bea1c2c16b112d 0x189214bc705052e 0xefc14b825d0686 0xf3c1b48291017e)) (q (w 0x6b4045812f07a2 0x1b72148c17b0002 0x167c1bb42979092 0x27f41c2890686d3) (w 0xa5c55183690dbe 0x2e1430f86d4870b 0xa442e580bf070a 0x40d6808b025e))) (q (q (w 0xd0c11c429182f6 0x198454788f912d2 0x40d6808b0522 0xa943f088408523) (w 0x1014322839508ea 0x20fc296825d0a76 0x158c36e86c10dfe 0x20fa1a1c16302f6)) (q (w 0xefc1c2c35b0d1e 0x1b8c34486f306f2 0x11821bac3d106ea 0x289423a816b06b2) (w 0xd0c1ba825d0a76 0x5ec2b183cb07a2 0xd0e0b1812f0116 0x1c9c1c585bb0611)))) (q (q (q (w 0x10dc483837d090e 0xa5c55183690dbe 0xc262178433066e 0x134c42484370dbd) (w 0x229c09984e703a6 0x2fc1848b8504ba 0x158c1a185cb052e 0x5ec000808b025e)) (q (w 0x29dc0d442918522 0x2a3c33188f91426 0x201a1a1c65b0cc2 0x19141bc805d06b6) (w 0x1b9c33e86dd052e 0x14ec1df8a6480bb 0xdd412e81df0e32 0x5ec00085630796))) (q (q (w 0x2c9c12e8b2886b3 0xc2405f83eb170a 0x1741ac85cb0866 0x6ac0ae819f0d5e) (w 0x5ec00083430522 0x176211808b025e 0x8fc29a82171449 0xd8c2e541ab84ba)) (q (w 0x15ac2258590842f 0x284c21b807308ba 0xb1c4628909062e 0x20fc16c887506f2) (w 0x29dc07e42918b3e 0xa4435586bb126e 0xd0c10b83cd079e 0x174097808b05ea))))) (q (q (q (q (w 0xbd61be8432842f 0xda10bc423042d 0x2e4437f81df0e7e 0xf3c148817b0ac6) (w 0x41e583d1079a 0x1740978343042e 0xd8c14b40378116 0x27443043098b96)) (q (w 0xdc36e86df0d56 0x4bc04583430612 0xde10b826900ba 0x24dc0ef806f0c55) (w 0x1760bd856301a2 0x17201bc423006d 0x2e2a04ec7590796 0x2e3c16c81ad13aa))) (q (q (w 0x1d345528a3705a6 0x110c0bd80010e7a 0xca2097c0370116 0x110c000812f01ba) (w 0x6ac12940dd8116 0x5ac0bd85630b56 0x22c39e82d90352 0x11d431e80370e6e)) (q (w 0x2a9421b82d908ba 0x22c000873d0e9a 0x108c06e80370e6e 0x774157827081bb) (w 0x4bc4c98aa8825f 0x21d418984a3032e 0x44c2218001154a 0xdc045873d01ba)))) (q (q (q (w 0x8ac26a412f8846 0x11e418a8317096e 0x11740b6844b10ea 0x44c2cf82d90352) (w 0x22c39e843701ba 0x22e01b812f0e6e 0xdc04584231549 0x22e0b48900806f)) (q (w 0x37600486ed12e1 0x4be28183df1269 0x8820d5c3d10f69 0x93404041ad81a2) (w 0x141c428880a83bf 0xdc2b188bb0546 0x88624a8ae6842f 0x1ac435687b50d6d))) (q (q (w 0x9c631d86fe8457 0x107c20e841912e5 0xa8e01b817b037e 0x1572157c28d0739) (w 0x1ffc2b185070f3e 0xfac21942d3806e 0xe9c03c814e862f 0xdbc51b83f1072e)) (q (w 0xca60008037087e 0xacc5ad852d14e1 0xa1c1a1c627154e 0x202c3c4834286b3) (w 0x3ec01b832906b2 0x255c43043438002 0xd6623a87bd11f6 0x544031883b06a1)))))))) (q (q (q (q (q (q (w 0x13843cf83f1072e 0x26bc408846709be 0x106429a8359094a 0x23a4281825f0796) (w 0x58c07d8343009e 0x103421180010ac6 0x18e01b862702f6 0x5342ba80a70111)) (q (w 0x9944c280bd0766 0x2cdc03c83f115ee 0x37452f87f9146e 0x401b843f1716) (w 0x1e60bd840d0846 0x5640dc81f50ed1 0xc7c4d387610d3a 0xdc0c08af31382))) (q (q (w 0x2f64e080dc8113 0x58431d899b0ccd 0x1e404486270846 0x18c0bd840d0002) (w 0x6fc20b841880f3 0x37601b817b031e 0x6e63558a690c71 0x5240f186410f7d)) (q (w 0x23d41198a6900e6 0x24dc430804314ee 0x6fe211803701a2 0x6fc0f1ca8f1059) (w 0x36415d81b90492 0x2f403c883901ba 0x5ec211800100c6 0x23944d740638c4e)))) (q (q (q (w 0xdc0ae81771332 0x18c03cc4230002 0x1d62031c17b081a 0x34430683d10b0e) (w 0x3763a685f50bfa 0xf441e6840b0bbd 0x212441f8a871696 0x8cc3e38b5b04d6)) (q (w 0x6e60688861140a 0x6e432b8b831201 0xdc41589af02d6 0x108c0b080d90002) (w 0x184394878a8373 0x27fc2538405129a 0x6e41298aa50e6e 0x85c06c80dd027a))) (q (q (w 0x58c21180370652 0x2e400080fb03fe 0x21ca06ec06302f6 0x19c3ca812107e6) (w 0xebc02f8317027a 0xf2c1ef8419042e 0x158c06e804f11d2 0x5ec03180b90846)) (q (w 0x9dc28a404f806e 0x261424e83f507ce 0x68c52f87f9159e 0x401b843f1716) (w 0xab2033c423017a 0x404480b98e9a 0x18c02780670846 0x37649b85f48113))))) (q (q (q (q (w 0x3ee037842302c2 0x4f411d889f0239 0x158c2af81bb02f6 0x4843a680fa8243) (w 0x157c0dd81c1039a 0x42b1841b054a 0x48631d812281f7 0x11ec23e874b0479)) (q (w 0x27fc2e184a71546 0x94c552873707a2 0x3640b081211552 0x108c05e808901f6) (w 0x19e031804f00ce 0x9242ef8b4b0c11 0x17d406882150556 0x10c420585170002))) (q (q (w 0xdc02f842307d6 0xf341e7808981b2 0x62c02f83170bfa 0xdc1b382a30002) (w 0x108c02780bd00c6 0xabc35940fb80ce 0x486356866f0d4e 0xebc218803b0125)) (q (w 0x472049c13d080a 0x24dc076806f0fba 0xabc010411d90c2 0x47432e864f0cae) (w 0x4f403281210126 0x62c28b805f01f6 0xa8c06c817b0002 0x2f4031803706ce)))) (q (q (q (w 0x13e0338423009e 0x18e2b1841b0ab1 0x5dc21180370669 0x5dc0ae89af0002) (w 0xc5a032c04f0002 0x1d3403281e10796 0x5ec2b1804f00f2 0x23340a9404f8846)) (q (w 0x95440687f10e72 0x1960bd8001006e 0x111c43b83f10ae9 0x2ac2033c0371382) (w 0x157c33681bd048e 0x1ec0a983e703ea 0x12c457b88cd093e 0x19403381a3130a))) (q (q (w 0xdc2b1840d0c4e 0x19a032c17b0002 0x19420d88bb115a 0x722032c0370ac6) (w 0x1e600088cd029e 0x1d342fa8a8b03a1 0x1e4250841b0127 0x5cc05f80d51036)) (q (w 0x403289f7102a 0x23345c7406582f6 0x19b207dc17b0002 0x1ec2c681f5168a) (w 0x3ec0338af7119a 0x420686270f12 0x47601b806502f6 0x23b205cc4230171)))))) (q (q (q (q (q (w 0xe5c0fa80d50202 0x19c46681e50b1a 0x47405c813d01f6 0xdc032817b0002) (w 0x6bc49580928173 0x35447f881b00f2 0x27dc40a8173017e 0x403280b902ba)) (q (w 0xedc355406582f6 0xa1c414407981a2 0x206c02880b5023e 0x5ec03c809307ea) (w 0x108c250874d00ca 0xfc438d834680a3 0x144049800702ea 0x194000823900f2))) (q (q (w 0x22ec45680670e9a 0x158c01b84a10836 0x2028c42307d6 0x88402640938cb2) (w 0xb4c2b183e510e6 0x194000809300ce 0x1f6a026c04f006e 0xb4c00085630442)) (q (w 0x194026809300ce 0x12ec371404d809e 0x207420040b9907e 0xe5c2118497092a) (w 0x1e441a40fb806e 0x8e208ec6270846 0x73408e811f951e 0x2e4202855f01f6)))) (q (q (q (w 0x23340ab84230ac6 0x189c00080511332 0x24c026815f054e 0x3aa07dc04f00ca) (w 0x73c048818d0596 0x158c035812b00de 0x4f401c8001006e 0x124c3fc406b82f6)) (q (w 0x1aa048c0370aa6 0x25941bc823900f2 0x100404882870846 0x2d409e811b072e) (w 0xdc46681570202 0x5ec00080511332 0x194026815f0836 0x6d439e406b81f6))) (q (q (w 0x139c027806b04a6 0xe5c200809100c6 0x40405a813d0236 0x266401b88cd02ae) (w 0x106c0bd800100a2 0x3ec032804d02be 0x1aec26b86e2809b 0x1aac3b7851280a3)) (q (w 0x1a240f486fe80c7 0x2461e8811680d7 0x108c028803700d6 0x108c03c806301b2) (w 0x1460268065009e 0x23e44f383d10b6d 0xdc028865d0cce 0x13406c804f0846))))) (q (q (q (q (w 0x1cf41e8853e80a3 0x108c0288253154a 0x13602680d9009e 0xf7c20c84af0a91) (w 0x14601b817b0b2a 0xdc30385f703d1 0x18e02784230c02 0x158c0af812f0d69)) (q (w 0x1960bd825d006e 0x23340ac81f50cd9 0x1ae0bd8739006e 0x1940358b3500cd) (w 0x1960bd825d0002 0x53436a84d9146d 0xdc099824303ea 0x5ec000825d0e72))) (q (q (w 0x2fc03185f480d7 0x13c032874d00d6 0x97c0334063809a 0x5ec049805104c2) (w 0x5ec00f85ee80a3 0x13c026805101b2 0xdc211806300f2 0x1cf400f883c80cb)) (q (w 0x5ec03c8065154a 0x1340278423006e 0x243404c406580c6 0x19844f3801f151e) (w 0xdc0bd80650c9e 0x18c02880d90846 0x1b8a026c04f009a 0xf4434486ff03d2)))) (q (q (q (w 0xf4414b40518b12 0x18e02784230dfe 0xde4157891b0e49 0x2bf41e886f30e0a) (w 0xdc03182d90b3e 0x196424804f009a 0x1c9c1be84f50f69 0x1b8c21583d10976)) (q (w 0x18c03286d90cee 0x1d02031c0370846 0x94c01b844107a2 0x108c026873d154a) (w 0x18e0318065809e 0x199c1e880650665 0x1e6a031c42300c6 0x262c2db8a2106e6))) (q (q (w 0xb642968433085e 0x1ab4353876f0d6e 0x1440688b910d56 0x18c0278423006e) (w 0xc6414680d880cb 0x199c5c18aa707a2 0x19603180650cae 0x2e0c1c484090a45)) (q (w 0x108c01b87591316 0x2a9439e82d907a2 0x18c03282530226 0x13c211804d0882) (w 0xc7 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(1,1805962143481282566),(4,98967590600839),(5,102814068252702),(6,17248256028),(7,98967590600851),(8,80274013634694),(13,6936818041062914310258),(15,75264118777687355249541209),(16,127001244287006),(17,999901933895303246),(20,14161666199),(22,1135036313881780394),(26,1157552112995606726),(27,1826931),(31,50780788066544879878111366),(32,8670902044432441540639),(35,2878029864163648593926),(38,15772410042),(39,15503974586),(40,74961887246185112774369302),(41,842273745968218226),(42,12550758539),(44,103366643785875),(45,139102114127987),(46,616561545148398601660056993823),(47,9298280538114655928353),(48,8117355616935261331489),(49,16644825274),(58,2877845207782632013830),(60,1058459174343794711),(64,2176968032515577339926),(65,113811198910599),(67,91263156355103),(68,623997044066183277598732779575),(69,37783175091530654948974624),(70,7674777876003038527624),(71,16913375373),(72,544978987768864790),(76,34458186284659067713085474),(78,616561544078433344465014095903),(82,1117019716349010086),(84,138555109113945),(88,527418073891008798754985894024),(89,20106601865395866557802358142044028934),(91,103916399616155),(92,136353267023904),(93,75263491412736369298186390),(94,1040444775701250216),(96,18438295717155610491609113),(98,12215058455),(108,16913260668),(110,79168528449550),(111,1040445325658415249),(113,113809252540446),(115,9298158924430633566362),(119,15089589791726120427526),(120,43432856969230),(126,517946396431925279),(130,1117019166324744326),(133,74961887160650262610231416),(134,102265051635847),(136,4612136397083970347034),(137,12214255649),(139,396360200065638422),(140,15503843463),(143,136353266532382),(144,579412160151347907671460593696),(152,32437673631766),(153,1121496924475826326),(154,7718191139),(157,1245217),(161,80273610948643),(166,91819019944070),(167,94018043199622),(168,98416089710726),(169,124804368777350),(170,477436539572674570),(172,95117554827398),(173,99515601338502),(176,136353267761206),(178,14160543766),(179,80273879416966),(180,4243228573493239423031),(183,32989308665867),(184,3763311450115121692678),(188,9187320822454533054599),(189,1826968),(190,129206576603278),(191,8670987630975894544551),(193,15503515783),(195,23576230351425398206750726),(196,9334894774494520754291),(199,1139547610426310770),(200,8523287577596651708530),(201,16644907145),(204,119309226369078),(205,127005875413142),(206,163834346430474),(208,15772000427),(210,74961887160650264221007992),(211,8670811987840976789619),(212,517972787932479526),(213,4575337528513956446240),(214,4464625524577501896735),(216,1157554312287051915),(217,16644243545),(219,1053944578930204810),(225,13892706334),(226,11476983951),(227,1116995523670302840),(229,11409866894),(235,18136064266755552825303066),(237,30225359365397191917125638),(239,4464377808454443851798),(240,9445854489054595588249),(241,1135020366264270878),(242,52896887902251792209158279),(243,828762948898177171),(244,34458186244099180054437910),(246,102816485367922),(247,450408896105185314),(248,842266599142613106),(249,102816619585650),(250,100617327632498),(251,9482743470851661914226),(252,77380587498731749032485010),(253,77380587498729549807632499),(254,837768498751094899),(257,34458075482583139919085586),(258,112434676557185976996888658),(259,2535600817008504383525471132262434),(260,136351656902713),(261,9298275972385373749304),(262,999899734335611001),(263,3689583020615439302662),(264,63476243315078346300391538),(265,15089999661078417784864),(268,14228750536),(269,8744810645413869043827),(273,75264635128894884081279129),(277,614087779435349809389650755616),(282,15772115086),(283,102816619585687),(286,4612136429522247909410),(297,16643981345),(305,562982392705581081),(307,8191196626528144023650),(312,1117019158270631968),(327,299612925268085654981057986592),(328,569487178488996472030778097695),(331,1035941170838700064),(343,309521281802273096545469743136),(346,127005875363855),(347,9335174026261404680392),(348,74961924229784845294100595),(351,116009685147786),(352,1135036313881927795),(355,34760528487578409808166943),(358,16980353224),(359,8191331766408306016398),(361,139103389343925),(365,74961886836353151791267871),(366,846779545558401138),(367,12027736546106405347334),(374,113261912195126),(377,1157561460119470269),(378,5906178080),(379,927841586917261344),(382,113813010727054),(383,127008157278374),(384,128653061865561),(385,127007083249801),(386,129207180583113),(387,8191183131675536310393),(388,69520835506117905886740511),(389,9335174019113974956146),(390,66800678634040638034854036),(391,1134965936949428254),(396,9335056870540296257568),(397,32039338462675541940060166),(399,11745411211),(401,999920077314154635),(403,1695883),(406,8634076141075893010570),(409,113255603503134),(413,1116992769051852830),(415,999912930488664206),(416,9335174026812368273522),(418,111611974221965),(420,1135036313881927815),(421,129758144512187),(422,130307027738739),(423,102816485187731),(429,123615948936372356594786327),(430,563016481593188412),(437,77380439906731219701162016),(442,74961001392635965136437279),(443,284757342565237714870157443103),(447,116562259992721),(449,14027440272),(450,2028461337873591133210554537336855),(451,13892706443),(455,129206509445262),(456,14295916658),(459,14161174642),(460,9335174026261874442440),(462,309521281802273096545536852000),(464,136354945843335),(467,1058472919582457970),(470,70730351729650729193914483),(471,14832697501),(474,134705007009907),(476,73752592536779443454320793),(477,8375664078813198925959),(490,1269899),(493,1058472919313989746),(496,2028389531003455741867140741021714),(497,100617059377294),(501,13825605713),(521,32438948716573),(524,136903761952921),(533,1117005962654892064),(541,13060808272824979218470),(542,15705333875),(543,129208120270962),(544,15705358563),(545,15436898419),(546,136355885244595),(547,98968060395688),(552,9335052412577918435442),(553,1139532765609918618),(554,8671010165468249555058),(555,9335092949373081411738),(559,102814740168737),(562,633900564269754368099884785778),(565,13893034119),(566,1058472920589369458),(568,136904701427881),(578,1139547610358931637),(579,8121016376),(587,130305953980587),(598,1139547609687875765),(601,129208119345182),(602,12550774955),(603,284756435243629658348332335110),(604,138554371817644),(605,8120926240),(606,138554371571884),(607,1324114369298489394),(610,134155586125875),(612,950359589014364275),(613,4612231013909173387296),(614,14965940254),(616,8486502186835405824121),(619,563016477834666016),(620,134705409581170),(621,134704335839346),(622,124808731189362),(625,134154512908402),(626,75263048690874751508447377),(631,6936818044912748806259),(633,129205166080032),(635,129207381917903),(636,13724918087124272185396),(637,77380587498742745558122667),(638,112434676557185976996626482),(639,139104933027954),(640,136905641074802),(641,136905640812658),(642,842273747646120104),(644,842271545871089778),(647,102815746162720),(648,1139547059998621724),(652,563013179299782698),(653,4612231004563861405727),(654,309521281802277600145097261090),(661,1842040973782655010),(665,544998782736457750),(673,14563270688),(674,9482747978299311702166),(677,68726725247035),(678,77682818814024367364964466),(680,50582837108768),(682,9298276030116244635762),(685,9445872506199938080938),(694,8486502186836680622214),(696,1058472918575923314),(697,213311967100962),(698,124258908258418),(699,1823976541990764550),(700,1841990940500246534),(701,224856839192610),(703,9298276030114096889970),(704,3689763192091210842146),(705,127005942538418),(707,7600454914170354393110),(708,927789903897681942),(709,71032915243979706371031154),(711,14352080357984647831590),(712,1747451636638908488),(713,222108060123170),(714,1139547609419415666),(715,162184676409378),(718,450391852064268298),(719,15435685923),(722,123616908284169326420254754),(723,4206308038458818846738),(724,9150621010533916532911),(725,544998784011919439),(726,1121523315976560841),(727,113261912137782),(728,80273610948638),(729,262473514573404319797186461766),(731,37783138171014314038181920),(732,4766819395808560233715385533775887),(733,1824012830304206920),(734,1837523629186318408),(735,1035908187906162790),(738,15503532199),(739,1117006518786801784),(742,37480390175749196260900892),(744,12175328514194572673094),(746,1135036313881764015),(747,1116972981198831736),(748,999910180501217394),(752,8120827936),(753,1053922586415644778),(755,6751778579393078878234),(758,68724913045533),(759,569519823286340013029912215574),(760,6863017558367844589683),(764,32439351369757),(765,15089702383366206349318),(770,98967590625448),(780,68727597342752),(787,1277985),(793,6863013050369298194547),(794,1058467972987986059),(795,1058470171139063982),(797,8120623136),(799,76471457997162163891142791),(801,999910181373714586),(804,12550791201),(808,15503335559),(815,129205167120553),(818,1017928977057505394),(821,66526359519264),(824,819735405792378934),(826,837749804301860922),(828,927821796849270862),(831,1121498023584948377),(833,1017935575871864946),(834,842273746773524594),(835,102816485294234),(837,9445872510601139028172),(840,810744151738220686),(841,819754099772031030),(842,282267860410764117288190918662),(843,139100771664029),(844,113811668459574),(845,5302206478),(848,999920077784039539),(850,71032251147682251260616818),(852,34458075478080090248921120),(855,842273747042107549),(863,851283145655648413),(866,999920074092601458),(869,16912449569),(870,8191349783555661750414),(871,1058470171474722986),(872,1139513521673158810),(873,6863013045421294633075),(875,2028436572724468970971670459367442),(877,8633913996644156039340),(880,9335174021861613166706),(887,1121520564580032626),(890,77380587629352630766370930),(892,8523395677733214363790),(897,129206509060238),(900,6936818041062712983666),(901,1098981675721973874),(903,5302206534),(904,116010826260627),(905,6980165667),(906,1139547609688113266),(907,999912930287362190),(908,102816686727334),(909,1058470720626352294),(910,8670969627573977489550),(911,8191286726563405881489),(912,122059884806237),(913,13892706439),(914,307039355840099548553495699484),(915,66528238952536),(917,8389484573),(918,289709101062001107810841149450),(919,12415631391),(920,1139547602573566041),(921,15089589792276010352650),(922,828762947018973298),(923,15704342561),(924,828762948495417479),(925,846779546565165170),(926,15435874337),(929,12282290311),(930,1139547610090455154),(931,66524144877606),(934,1179681),(935,8634112118189757710366),(936,8120819744),(937,1044962122311065775),(938,1139547605325471858),(939,1139513522008596634),(940,48383209693215),(941,1134987379708313724),(942,481939041500487691),(943,139102114128026),(945,2515318404382648894073937710415944),(946,100065961238662),(947,96218878427275),(948,1040432131183337622),(949,8671010148973964288114),(951,136351656386614),(952,123615616890470482393096210),(953,842274297670320242),(955,139100771729565),(956,138548129275963),(958,1121511768487010418),(959,9335174024060434964594),(960,127005875363982),(962,1058466872604311686),(963,1044962120432017583),(965,80273610948641),(966,1135035759427665981),(967,1053905541636317214),(968,1837537374155546696),(969,14351814606019314769930),(971,14351832620417824284678),(972,102816082436235),(974,1837523629790265373),(976,842274297670213779),(977,1044962122311000233),(979,1040455772629557383),(980,15089589792276010475534),(981,195612056885992719552767737871),(982,68726658138172),(983,999912930017943567),(984,102816753819802),(985,102816082665614),(986,37481165033586331208056864),(987,124257364500594),(989,8670757922652933644358),(991,2028387053913787259697558139781126),(992,7600959387707767185522),(993,68727262240860),(994,68726658187338),(995,1117005969499996217),(996,129206509420686),(1000,224307083681868),(1003,134150553231474),(1004,999920077649698963),(1007,517946946456313882),(1009,1116992771199328279),(1010,34456525933561299637362717),(1011,450406147661660194),(1013,905332938857848998),(1014,1121520564311597170),(1015,1135035762783092766),(1017,15053106169081903046688),(1018,633901471628264900175093620851),(1019,842273747041992818),(1020,9003029023752843591794),(1021,119310837670022),(1022,8523395674984099995783),(1024,129206576603334),(1026,122059885224090),(1027,15052993568092344016925),(1028,4612136429522247983138),(1030,100617461899411),(1031,842273745229897842),(1033,8634076146573720010956),(1035,6174736463),(1039,270248416054075421),(1040,6863017558368448749683),(1041,124257096065138),(1042,999914579554689163),(1043,7785363769252576936051),(1044,1116992772810178592),(1047,7248601161),(1048,127005338452137),(1051,66527366496326),(1054,56630755057686),(1055,6174662688),(1056,7248609359),(1057,9187478463285770469490),(1058,1139547610090717298),(1059,1035949972367917177),(1060,5906227232),(1061,1044962121035858055),(1062,68723436568618),(1063,69823066929528256861446259),(1065,103366643761299),(1066,16913465566),(1067,136904701304985),(1068,129206576603271),(1069,1103481976277581939),(1070,113811735830663),(1071,75262532168530987465097330),(1072,30238717501466),(1074,1044962122311254216),(1075,1040455772629491847),(1076,1121530463204606041),(1077,1121523315976364201),(1078,1058473471284396146),(1079,93460636098586),(1080,846779546565034098),(1082,6912860234),(1084,6899902032168378056819),(1088,30790016974879),(1091,977324551996432406),(1092,96218677100583),(1093,102816284008587),(1094,11342585991),(1097,103911969447968),(1098,1135036313882042570),(1100,827471),(1101,517972787999858726),(1102,9298276034512545579063),(1104,999910178286616691),(1105,1135033563760001095),(1106,68726658236496),(1108,109407312994335),(1111,9334894770645156020338),(1112,4243016879569996300310),(1116,98416425255046),(1118,828762948495556743),(1119,1058472916428152946),(1120,842273196212314227),(1122,51132592922694),(1123,15053106169082238205974),(1125,123615579906890551015989263),(1127,517972787932028935),(1128,58830449516621),(1130,563016481593188444),(1131,100617059156103),(1132,127008761258150),(1134,12550750363),(1135,71031291772857637833588850),(1136,8523220017003292156018),(1137,1103484175300837491),(1140,9445854480805909438578),(1141,517973337956999210),(1143,70730646877534465519370282),(1144,4427691511732232421410),(1145,1121523865060548665),(1146,927843788289327131),(1147,8633639236378512916532),(1150,14026506272),(1151,1135036308512653446),(1152,68723436617760),(1153,68724845707293),(1154,1135043460975263849),(1155,544998784011919398),(1156,63226616471571),(1158,8389304400),(1159,1044962122311344334),(1166,128655344214185),(1167,927843783725760544),(1169,130307027779789),(1172,56630755082319),(1176,76473708738656327737770163),(1179,30238717501454),(1180,109408319979558),(1182,3689592037711708176390),(1183,517946396499173414),(1185,1163307),(1187,824242854582894622),(1193,837732756368056358),(1194,15772115115),(1196,127007485976711),(1197,48384014999583),(1198,127008761045127),(1199,68726657990698),(1205,824256600088977543),(1206,102816283992218),(1207,999910180568653971),(1208,1040455772562309254),(1212,1135036313881641130),(1213,101716571013289),(1215,9445872510601138765996),(1216,130307833036971),(1221,1035941176207409234),(1222,8634112154473641828406),(1223,1139513522210095274),(1227,128651249950750),(1230,788210208870621214),(1231,788223404419457159),(1232,788223404620783751),(1234,127005942538415),(1236,102816082641051),(1238,932325396946477086),(1241,999920077649698973),(1244,1116991675178483832),(1245,1121523315976298665),(1247,8634098665670831399066),(1254,129206710821018),(1255,999920077112828061),(1261,4206308038458818846743),(1263,109413152374919),(1265,1139535512979595432),(1266,122059884806219),(1267,14965915678),(1268,1040432681274720431),(1269,999883785577431062),(1272,100063678767134),(1273,1139513522210095258),(1282,30790016876575),(1283,32989040074777),(1285,68725651234848),(1288,58830449418317),(1289,56630218186766),(1296,66525755678752),(1299,8634112156672665083962),(1301,9150625516330419536014),(1303,1117019716348993711),(1304,1058460275534323857),(1306,3763586179589405425670),(1308,96218878451851),(1309,1058467972988395667),(1315,68726658187306),(1316,4026990623),(1318,52896776753356905491193878),(1323,6715321992094548140166),(1325,2515315931222764106921791210274850),(1329,842273747645841542),(1331,517972787932512298),(1332,68724778598429),(1334,65289705903524282327285908),(1335,66524480462880),(1338,1360014),(1339,319503),(1340,1392782),(1341,100065222058007),(1348,1134992878205534240),(1351,13825089566),(1354,828762946549137542),(1358,1842027227269840925),(1361,8121000024),(1362,13825064993),(1363,1116992767172804638),(1364,12482723873),(1369,55315034689386229911437448),(1371,10470162465),(1375,8121024567),(1377,842269349062525062),(1378,129206509035667),(1379,1053955570891857998),(1380,1842027227001577506),(1386,13892722831),(1389,1135020366264770638),(1391,10201727009),(1399,102264782659642),(1402,8671005664617468125323),(1403,129204361732238),(1406,136351924822074),(1408,6912860174),(1409,9298010279250893029510),(1410,15503655095),(1411,127005874421792),(1418,1139532765609566362),(1424,10201784459),(1425,8120926288),(1427,842269349196734603),(1428,6899911046515867697290),(1430,127005875388566),(1431,1359887),(1432,15503646887),(1439,7181254691),(1442,12415631392),(1443,5903665253400881897533),(1445,68727262240828),(1446,15503646890),(1447,9731956875),(1453,1116994974383554617),(1454,129205167079578),(1456,517946396431958042),(1457,1522279350911811602),(1459,1139532765072941213),(1461,1392806),(1462,113262180573242),(1465,10201727065),(1467,8191291231262276444305),(1468,12282306727),(1469,113259563843727),(1472,990895282450432033),(1473,136351656124446),(1474,1117005965339328544),(1475,15503646862),(1477,1058470170803470504),(1480,126456051843095),(1481,1392655),(1485,262473514905463728072425013318),(1487,3911160136578470674482),(1490,563013182521401386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc1f187670d21 0xabc2ca80d880cb 0x1b0437d82970796 0x13428b84230dce) (w 0x18c12e8037009e 0xf2c2db406782f6 0x1dfc23a80d90a76 0x5ac23184610892)) (q (w 0xb640f480bf0486 0x9742b1859f00ce 0x18c027803702f6 0x19e4032860080cf) (w 0x208c3f6842300ce 0xdc027804d0882 0x4031825d0e72 0x1942fa406782f6))) (q (q (w 0x208c3f680670b62 0xdc027804d0882 0x4031825d0e72 0x1ab42db406782f6) (w 0x16dc4f3406b8d56 0xf0403587590cba 0xe2442280d90bde 0xdc0bd801f1316)) (q (w 0x108c02680670882 0x2a52033c063009e 0x1fb4411873900ca 0x5ec000803704ba) (w 0x13fc16987f880cb 0x1d34032805f006e 0x134220806300ce 0x1fda026c037009e)))) (q (q (q (w 0x54c0a7866507e6 0x424029404f806e 0x222c4b5804f01aa 0x5ec000803703e6) (w 0x1dbc53b8694809f 0xdc095811700e6 0x14e026804f04d2 0x108c02980d102c1)) (q (w 0x6b2029c04d009e 0x1b8c35587c707a2 0x13c211803700a6 0x150406c4053809a) (w 0x2a9c18c8523085e 0x12fa02fc66707a2 0x2e0c02f40638b2e 0x14e026804f00a6))) (q (q (w 0x13c00080370ed5 0x17602e800080bf 0x13c2fe8065910e 0x25b2033c053009a) (w 0x1ecc03d89a90a12 0x401b819f164e 0x23a40f0869280d7 0x1de01b817b0ac6)) (q (w 0x13c03581170796 0x14c026806700ca 0x19e1ad87d080cb 0x1ac03b83cb05d9) (w 0x108c03280d114f6 0x196029804d009e 0x108c00085870139 0x1aac02e83cb01a2))))) (q (q (q (q (w 0x14c027842300ca 0x1ac044405d809a 0x23a40f0818f017a 0x10cc1e583cd079e) (w 0x158c02e8a8f0caa 0x17c027842302f6 0x1760268053006e 0xdc0bd801f05d9)) (q (w 0x134027805d0846 0x7c2c4405f80a6 0xdc0bd805f01a2 0x134027805d0846) (w 0x1334219405f80a6 0xdc0bd805f003e 0x14c026804f00ba 0x4324804c803f))) (q (q (w 0x2a8c379401f803e 0x13615a8128806f 0x1da2027cb7b0da5 0x1340004053817e) (w 0x17e03887be80bb 0x19aa032c0df0001 0x1ae57e86c716b6 0x28ba032c0650e99)) (q (w 0x19aa03bc001087e 0x13c3c040898ede 0x102c218404f8302 0x15dc2d1409386e6) (w 0x2bf4424409d833a 0xffa06cc6bb017b 0x3b415c81810e36 0x10c402e8001080a)))) (q (q (q (w 0xaca06fc01f06f2 0x7740b48a5b0512 0x1d4437986890d6e 0x364244845901be) (w 0x18cc31040df8a7a 0x9442f88a9501f7 0xf44371411b848e 0x19ac18f811a823b)) (q (w 0xbdc3718181023a 0x37e06f86e30002 0x18a08dc01f10a9 0x37c08d411d8512) (w 0x48e15c800081bf 0x1f42097c11d14dd 0x49c03985fb0126 0x7ba08bc12b022e))) (q (q (w 0x37c03b41578492 0x1c403987be80ef 0x1a2435b80df8256 0x1dc03c80910de6) (w 0x34406f4091817a 0x1b8c03b82f6817b 0x2ac4e640778122 0x6043b488270da6)) (q (w 0x256456281528123 0x419382b90122 0x7c3fe409180ee 0x192c08080408157) (w 0x2ac2eb80d10262 0xc9436386b70002 0x344299415f864e 0x5de20284ba82e7)))))) (q (q (q (q (q (w 0x1e14055c0ab0001 0x2440af832502ee 0x22fc4e6409180ee 0x18dc433814f072e) (w 0xc9c048843f074e 0x1b9203bc077064a 0x3440ef40918116 0xe4445f858a82bf)) (q (w 0x5de00f843f0d06 0xd9203bc13700ed 0x5ee00f82e10702 0x1b1a0c5c83f0d75) (w 0x774209418d8976 0x67636386b70c96 0x67e363828b160d 0x1dc091c43d0245))) (q (q (w 0x1b1c05e86b68347 0x6b637986890dc6 0x4720d7ca9d0f39 0x1f1c3558a4903ba) (w 0x11643a886d90cee 0x4dc0d181ad01b2 0x16f41eb87f2823b 0x1a320d6c0931442)) (q (w 0xf220dac149109a 0x17041c483cf05be 0x3b42fd8b1513d6 0x3f44308937002e) (w 0x1adc0ce889d01a2 0x1f9a0dcc01f0d12 0xdc0ddc6f90736 0x2b5400f85e107a2)))) (q (q (q (w 0x19bc044824f0bfa 0x1ac0dc83d102e6 0xd4c03b84590346 0x17c454a411d823a) (w 0x4dc08e41738302 0x10c446885cc823b 0x10d442483cf079a 0x15942b48a2f0a7a)) (q (w 0x1b8c000819f06f2 0x1dc38282530de6 0x1e9c2eb41a3803e 0x15a20dcc3271046) (w 0x15941cb88e1162a 0x7c193885d02a6 0x6e40cf864b0002 0x67e129811d0346))) (q (q (w 0x3cc14581d70bf1 0x1bcc05e86e28347 0x1adc36382530d12 0x68c35b40bd833e) (w 0xf3c16f8b628373 0x17ec4f585c10b9e 0x218400980ed01ea 0x106c36285d701a2)) (q (w 0xc9c0dc864b113a 0x67c35b80bd06a6 0x116434482530d8e 0x2f600f811d00ee) (w 0xff44f584dd00a5 0x10bc026840501da 0x451783d1003e 0x14e00f8564809b))))) (q (q (q (q (w 0x4dc05e811d0099 0x476066812a809b 0x2f406c815f02c1 0x27aa06cc137009a) (w 0x57e00f812701da 0x17f4000807f0375 0x19bc0448433049e 0x36402683d10d5a)) (q (w 0x57a026c01f017a 0x18ec026408987a2 0x49a026c137017a 0x15e205ec12b1196) (w 0x36605e80cd018e 0x1be20cfc35d0d71 0x22720dcc01f00fe 0xa2c40f41bb849a))) (q (q (w 0x6fe0768274837b 0x15ec2dd879d0aa1 0xffa0e0c2930b26 0x7c07680f30a22) (w 0x73600f84d08393 0x2720e8c8890001 0xb1c3714045808a 0x1ada04ec6ff0d12)) (q (w 0x7240cb8b610b52 0x27431b83250946 0x7c24484430d8e 0xf5c1ec876283bf) (w 0xde435e818b1092 0x77c244853d0d76 0x28c20f0c04d0d82 0x129426385ff06e2)))) (q (q (q (w 0x78431b83250936 0x77c22186c108ee 0x30c07d41e1809a 0x211c16d83d10b12) (w 0xa2451a40fb803e 0x37c5378747019a 0x1b9c33e86b103ba 0xf5c3b140df8dba)) (q (w 0xde4424883f1442 0x1f9c3b141ef9132 0xa241eb83d90b02 0x1aac3e38a6f0cd6) (w 0x11dc38981ef0db2 0x14f400080fb01be 0x1340f081df0912 0x8561b885e081f7))) (q (q (w 0x85e00f884710b2 0x2d8403f80ed0e05 0x17ca110c6b10c0e 0x5f427b807f0836) (w 0x88423b84c706e2 0x12940cb81bd042e 0x18dc192849b0946 0x77c22181e101f6)) (q (w 0x11ac082407f809a 0xdd45c240fb809a 0x13ac2e641bd8dfe 0xa5c01b8727021e) (w 0xf44086833706fa 0x6f41d680b90bc2 0x14f40828005000e 0x2e600f804d00fe))))))) (q (q (q (q (q (q (w 0x29bc1eb81c10b99 0x1a9c48f8a2111a2 0x1b0c51386bb0316 0x43635e86730d8e) (w 0x234420880d90ba5 0x20fc1d181a30eba 0x1b8c5c286b7086e 0x36634486ff0e0a)) (q (w 0x1d74468801d0165 0x241c510883f106e 0x1acc35586ad131a 0x37c31d84770e26) (w 0x14f405c810d01b2 0x3ea059c04d00fe 0x3b443040b9803e 0x106c26a838907fa))) (q (q (w 0x1adc0ce843703ba 0x36600f86ff0e0a 0x1ac40ee824d025d 0x2dda06fc6e70cfa) (w 0xb4410a8001003e 0x37c2fe898d106e 0x1ac06c863b009a 0x13403f80b30172)) (q (w 0xf64103852080d7 0x11dc274872707ae 0x19cc36386c90d82 0xb04372407f8d7a) (w 0x110c380870d03de 0x16a404e40b38912 0x1bcc04580010d6e 0xb6c215409d803e)))) (q (q (q (w 0x211c1a485470986 0x274274828d0886 0x1224026807f0166 0x81a05cc01f00d6) (w 0x1c9c356866f07b2 0xacc06f8407049a 0x2e4274828d0a36 0x13403f80b3013a)) (q (w 0x204ec48900d6 0x35c01740b3839a 0x1b94317807d0066 0x2a4292884904a2) (w 0x7c482870d108e 0x1ae4126820a805f 0x183c0b582d1005e 0x10dc4828907106e))) (q (q (w 0xbe380870d0e0e 0x129c03ec82f0f21 0x1c143d680a98426 0x2e637986890dfe) (w 0x151c1ae86810995 0xa3405c84e90c32 0x1ac026807f005e 0x12a4263402f813a)) (q (w 0x93c49e406b9422 0xf8203fc2b314de 0x49c139809703b2 0x1af457e87b4812f) (w 0xbc02686c10d8e 0x1adc03a8936813b 0x175c009800110ba 0x3dc43a86e3064e))))) (q (q (q (q (w 0x1b14189868901ea 0x1c340e4864b0836 0x2e600f80f30dfe 0xc1a06cc0d10101) (w 0x411580df803e 0x17341d48523048e 0xff41c483c305de 0x101419b80bf01a2)) (q (w 0x178425d803713d6 0x27405c80f307a2 0x7c026802f01da 0x7c10681ce813b) (w 0x2e6094806f0002 0x416c88d70b71 0x2fc05c86ff0dc6 0x2e6093812900de))) (q (q (w 0x2e143e8831510e9 0x1b8c38280710af2 0x3ee37986890dfe 0xf4414b80370f69) (w 0x4a400a80b901f6 0x175a01bc1270192 0x7c08240b988d6 0xdc082c46b01f7)) (q (w 0xde04e802f009a 0x21845c886ad0355 0xdc093802f0fc6 0x13da01bc09d009a) (w 0x12ec2f0840506e2 0x1adc0eb82b2813b 0x6b40098578821b 0x2097c01f108e)))) (q (q (q (w 0x11ac35d407b80f6 0x10141fe83891252 0x1b0457e818d108e 0x13400f80ed0d8e) (w 0x4be038812e8317 0x1af409781cd0d75 0x4a406480010ce6 0x1b1c01b818b024e)) (q (w 0x12c18d412f809a 0x33c509835f0662 0x1b8c02882d9024a 0x1f420c5c6ff0d12) (w 0x152c21784310672 0xffc03784050e66 0x12240c583250e06 0x1bcc07a80f701da))) (q (q (w 0x1f420c5c01f0d12 0x24c49481250e66 0x1a2437986e300a2 0xc9c05c418d8dfe) (w 0x1a0c2aa8389031a 0x3b40c584411046 0x2e600f853d01ee 0x14405f80df0001)) (q (w 0x2cc14682b3048e 0x11342a340b98172 0x13405c40df889e 0x2e601b812f005e) (w 0x32410080df0b4d 0x2e4159812704e6 0xbc112812f051a 0x26c3d540b9806e)))))) (q (q (q (q (q (w 0x80a097c22f0256 0x344159822f0136 0x1a9c33986bd005e 0x1a9c43080b916b6) (w 0x1c0c0dd409b8172 0x24dc0f4806f0dc6 0x1a2437f86b701a2 0x26c14682b30a7a)) (q (w 0xbc02680370172 0x1e4417783c28317 0x4941fe87330712 0x12ec2f089eb080a) (w 0x62c26b866f0ede 0xa3406f80ed01ee 0x7c01b80b90136 0x49c12789da8317))) (q (q (w 0x62c08681d704e6 0x26c14682b301be 0xbe01780370172 0xde076806f0e05) (w 0x1d8a04dc861126e 0xba05cc2bd066e 0x159c029402f826e 0x2c1a0c5c02f021b)) (q (w 0x1cc08e418d851a 0x676212836a823b 0x2d2c480847511e5 0xa420d5c28d114a) (w 0x10cc21883a3079e 0x6ee51c86da835b 0x6f657b83e30d21 0x2bba0e0c40507f5)))) (q (q (q (w 0x2db4017843310ae 0x73644a83fe8393 0x9ac0e7c68d14b5 0x2c1c44c828d0512) (w 0x116428b84890316 0x766017805d0392 0x1c1c18a833d091d 0xf3c146826d0b9a)) (q (w 0x2c1c41f8899079a 0x174079810d1092 0x1760e4802f03b2 0x3ce086818d0dc9) (w 0x63620384f10fcd 0x724017805d01e5 0x15141c8846480bb 0xf6c46c802b0432))) (q (q (w 0x63c47f818510da 0x2e2c190832b08da 0x10fc43588230fda 0x14c29889a48057) (w 0x1e1c4ef82e881e7 0xbc000818101e6 0x606202883e81e7 0x27a43b4825d1641)) (q (w 0x204c1cb84dd02a6 0x1d4c3c382e50302 0x400f847f0586 0x174017802b01e6) (w 0x43415786e481e7 0x3cc36f86d90cee 0x145c0e4805d0056 0x4942f3402b805e))))) (q (q (q (q (w 0x1b9c380828d022e 0x1f441bb405d8b3e 0x1b045b681ac81e7 0x61612d88208303) (w 0x172078c0f10255 0x1c920d6c0f1021a 0xb641bc8899100e 0x24c06f80f28393)) (q (w 0x1c42bc81c9051a 0xb6448480f100e6 0xbc0c0859f035a 0x1c440fe40f38056) (w 0x60600f8485162a 0xb5423c837d05f5 0x102c3c880310fa2 0x4cc0c086e51416))) (q (q (w 0x17ec310857d04ba 0x30c07688f50f2e 0x4ac09480bf019e 0x19dc35d86d90dba) (w 0x231c46785a48063 0x3dc07a812500ea 0x1b941468a0b0bce 0x19dc36c80310316)) (q (w 0x3cc01786bb0dba 0x1dc43e840318056 0x2122061c8c50192 0x2db416c81e9070a) (w 0x33e2cf86bd0d82 0x17416c80c303d1 0x22641e584050e2a 0x3c41bc8849107e)))) (q (q (q (w 0xc4015859f019e 0x65c45e402b805e 0x18d435486c5152a 0x101456d8001048e) (w 0xabc50589010dbe 0x19dc0c586e5051a 0xc401586d90d76 0x7c01782250a2e)) (q (w 0xc609781268057 0x17a436b844909f9 0x220405e80f50492 0x774068886101fa) (w 0xa3406f811680bb 0x156202ec0d100ba 0x139c1c4868b1246 0x1a3205ec4d309aa))) (q (q (w 0x51c0a58681148e 0x45c04980668187 0x19bc35c82ed0b5e 0x19e35586ad0d4e) (w 0x29a404981570061 0x34435e86730d92 0x3f40a2805c8063 0x17606885890062)) (q (w 0x3f407a801700e9 0x10c02e86bb0cee 0x145c033893710c2 0x3c60c5802b005e) (w 0x17e2054c0a91415 0x105c1858639048e 0x150c0c740f38836 0x6d208bc6ab00ce)))))))) (q (q (q (q (q (q (q (w 0xc444c805f028e 0xc6068812b00e6 0x2045058ac9118d 0x1b6435d86770dca) (w 0x57c1e5818f0062 0x3c4015811701a2 0xe5c0fc4031805e 0x1a9c07988450e8a)) (q (w 0xf2c0ce835a80bf 0x1ae404985b70fa2 0x19bc35386ad00be 0x17c2b3806680bf) (w 0xb640f480790882 0x17e35886ab0cde 0x3d4119814502e1 0x1ebc219406783ba))) (q (q (w 0x1ce454801f0256 0x1e601488b90ae9 0x29b2049c41b0c4d 0x27344008adf0146) (w 0x404170830502f6 0x2b14192812d075e 0x3ce00f81cc8147 0x91c2ba82bf01d1)) (q (w 0x5ac119823103a6 0x115410c88d90076 0x3d621f832b0642 0x13543d683890381) (w 0x1f14137826d0626 0x3b4358898d174a 0x7a40c34117803e 0xdec05c8430825f)))) (q (q (q (w 0x4ce3b7822a8173 0x2d8406381470089 0xf6417a4015802a 0x86435282ea808b) (w 0x1aea063c38f0f92 0x12c34d40cf819e 0x10c2025c0710252 0x26b41b88a3b080a)) (q (w 0x1c600f87c91002 0x20fc16c88991735 0x52e1e783cd06f2 0x2c041e788cf096d) (w 0x1e3c3ae88d109aa 0x19840ee8849107e 0x197432786570cb6 0xf5c05c859082af))) (q (q (w 0x10c205cc0450f6a 0x2f20b8c8490e62 0x279424840bd803e 0x5ee00f84d50712) (w 0xffa0c0c01f06d9 0x7c2014187803e 0x67600f83f88317 0x20120d6c01f07f9)) (q (w 0x7c38f41b5803e 0x72600f86828383 0x17620e6c01f0d41 0x7c3ec41d9803e) (w 0x78600f86c483bf 0x20920fcc01f0e2d 0x7c22841fd803e 0x80e00f84528403))))) (q (q (q (q (w 0xcb2103c01f1365 0x7c4b7420b803e 0x85e00f89be842b 0x15b2110c01f0e41) (w 0x7c38e422b803e 0x8e600f86428463 0x2c5211dc01f0699 0x7c57a4251803e)) (q (w 0x97e00f832284ab 0xeb2132c01f139d 0x7c421426b803e 0x9be00f86cc84db) (w 0x8a073c01f01cd 0x7c19f4023803e 0x9de00f88a084eb 0x832133c01f04cd))) (q (q (w 0x7c51d420d803e 0xa5e00f82ce8517 0x200fc01f16cd 0x704000417582ea) (w 0xa8e1dd80008383 0x2152c8310001 0x25ec00042a79342 0xab64b580008557)) (q (w 0x2046c08d0001 0x95400042b58f32 0x6e00d800084ab 0x215cca4d0001) (w 0x2ca400042bb9376 0xafe4278000857b 0x2160c6bf0001 0x1e8c00042cb9116)))) (q (q (q (w 0x2de05b8000859f 0x2041c0830001 0x79400042d1933a 0xb4e4ae800083cb) (w 0x216ac6330001 0x238400042db91be 0xb862ea800085bf 0x20d2c1a50001)) (q (w 0x171c00041c7838e 0xbbe457800085d7 0x2106c20d0001 0x28ac00042f59586) (w 0xbee433800085ef 0x2182c7090001 0x267c000417f82fe 0xc2e3dd8000860f))) (q (q (w 0x2085c10b0001 0x13c000406180c2 0x6f60de8000809f 0x20c2c1850001) (w 0x6e4000417382e6 0x60dd80008373 0x121a0ddc231018d 0x198411282319706)) (q (w 0x2e218ac02f0cce 0x4a205cc4770b1e 0x26c32b4015802a 0xc560868314862f) (w 0xc66227844909a5 0xc5e32b831701e1 0x3342b987970029 0xc6452480810512)))))) (q (q (q (q (q (w 0x19a4346816903ba 0xc5424483190116 0x1e1200ac31703ba 0x2061928349112a) (w 0x23c2a584051701 0x3b424e802d094a 0xa3442687df032e 0xc5455481dd0d96)) (q (w 0x33a00ac0150886 0xb600a86570136 0x4aa047c09b0cd1 0x1c201bc1d7006e) (w 0xdc33085f51272 0x9245cf82270452 0x23c146890101be 0xc542448081086a))) (q (q (w 0x52c4244037805a 0x122438086e500e3 0x15ec4638a0a811f 0x9245cf81490452) (w 0x23c146890101be 0xb418a80370912 0x1d3456a81ba805b 0x16ca01bc015005a)) (q (w 0x109c1e7854b0956 0x4dc547890d0132 0x122414680df05b2 0x2a942cf873d0d96) (w 0xb400a83151552 0xc640484015806e 0x3440f4402d83ba 0xde2cf86690e02)))) (q (q (q (w 0x18bc12580c1140d 0xc2c2408f8cd2 0x5bc06580d301f2 0xcea001c22f04e6) (w 0x18a048c66707a2 0xacc49f8289028a 0x5a4031c1dd0632 0x254a04cc1dd0632)) (q (w 0x148c06984ed146a 0xa2a060c1dd045e 0xf4406040a38146 0x199c4f884590183) (w 0x19743278657044a 0x12ca065c01500ee 0x1de065801500ee 0x148c27384c50459))) (q (q (w 0x33608680768197 0x145c32b805d0d75 0x73a067c0cd00ee 0x33c0ee83190116) (w 0x145c00a84590912 0x7fc0408077019a 0x544bc82bb0c0a 0x1b2a069c077019a)) (q (w 0x65c0698aa90a32 0x62a069c0cd12f2 0x2d8426a80ed0712 0x3c432b40f983ba) (w 0x195c554809a8293 0x127c0cb80f90137 0x2aa40674169864a 0x22c02e8668819f))))) (q (q (q (q (w 0x33428b8489005a 0x1dc06781dd0632 0x65c24c80f8805b 0x744119405d886a) (w 0x1a6c1e0808b80de 0x17424f83130e1e 0x77426a802d154a 0x34c21a8169019e)) (q (w 0x1760518626805b 0x28e06684bd0059 0xb2067caa90291 0x1932016c0a30476) (w 0x10406881010262 0x101404d854b0cd2 0x2ac25281590f0a 0x541938325093e))) (q (q (w 0x10601681a1019a 0x17242de82f10ba1 0x52424480988137 0x10600a804108b2) (w 0xc9c055805d02b1 0x1040168015064a 0x1241248154805b 0xa3442682730006)) (q (w 0x1224365864f0cba 0x33c0ee81370272 0xb60168041019a 0x202020cad514f1) (w 0x1761a08049887e 0x54016822500ee 0xb424480210062 0x65c0df4099802a)))) (q (q (q (w 0x5dc07a83a701e6 0x174096843f0682 0x2641128015005a 0x1b2c068828d00ee) (w 0x1224010874d0276 0x5403b802d0682 0x5604c8aa9044a 0x86112802f0121)) (q (w 0x198a016c2c5056d 0x17fa03bc01502ae 0x1b245d281970082 0x50c05485e28133) (w 0x1672051c75b0b7e 0x12440cb82b90492 0x3b402182fd0626 0x34449b886100de))) (q (q (w 0x1af451386c30cae 0x43401040cd802a 0x3dc00b87be81a7 0xc6449b886101fa) (w 0x20bc11e40f383ba 0x19a44cb8a0b09e2 0x30c07986610e9e 0x33406981dd0632)) (q (w 0x3c403b40cd802a 0x3dc4584077819a 0x34407e81450e5a 0xac400140cd83ba) (w 0x134c066864f051a 0x77421b84d5071a 0xbc1188252819b 0x1b2c04980bd0ace))))))) (q (q (q (q (q (q (w 0x10dc0ee810f019a 0x1cdc39e8aa90c4e 0x1de00a822500ee 0x1c1436f81ef0df5) (w 0x3dc00b80668127 0x3f4068893710c2 0x1dc026865680cf 0x16c1668398817b)) (q (w 0x2f608680bc819b 0x18c112804d1705 0x1dc05e810d08b2 0x2e0c32780c0817b) (w 0x1164112804d04a6 0x2aa40ee831900ee 0x2d2a026c10d017a 0xf2426787c31012))) (q (q (w 0x1d400b80190466 0xf3c1938675012a 0x24dc43080730086 0x33c1a982fb01a2) (w 0x1b0c35e8673087a 0x195c00a804d0d92 0xbe43c8407380ee 0x3060188076817b)) (q (w 0x196c3f788f11091 0x1dc22c80c10c9e 0x306124824d002a 0x17d44268ad51285) (w 0x77406080670cd2 0x1cc22c8063009a 0x2204001406380ee 0xa34313810f0562)))) (q (q (q (w 0x774365884d028e 0x1360318aa9009a 0x434031c02f0cad 0x10bc1d284f880cf) (w 0xbe445240738f86 0x1cc404837d0866 0xe7414a852b0bd2 0x1af433980630a2e)) (q (w 0x13400a86c30d92 0x32a031caa900ce 0x65c0b5848d086a 0x19e2608a7914ea) (w 0x784168407395aa 0x205c202806700ef 0x2afc1e88073154a 0x189c3a682531706))) (q (q (w 0x840268737044a 0x434010c02f002a 0xf741c883b880cf 0x1ce0dc8501082a) (w 0x1e430780b509c9 0x4bc10c80130146 0xc9c0e482fd063a 0x2184037824701da)) (q (w 0x8449b80d101b2 0x1a343808441009a 0x23c0d1864d0dee 0x28e00a806700c6) (w 0x13405180370dc9 0xb5c230403780ce 0x23dc26086fb02da 0xabc203815503b6))))) (q (q (q (q (w 0x37c0618a0b0a3a 0x28e4808249051a 0xa3448081d701ee 0x145c031804d006e) (w 0xde00a80670042 0xde01b80670cd1 0x176c37d82270875 0x15ec157816f0982)) (q (w 0x37c06180a30a3a 0xdc4808249051a 0x540338063009a 0x183a01bc0210a2e) (w 0x68c047864d00e6 0x84031804d0062 0x19c3348067006e 0x1cc04d8ac6811f))) (q (q (w 0x191c31486090866 0x103c203840b0986 0x282c28e857b055e 0xa3406f85170186) (w 0x13413182b30492 0xdc010801500ce 0xde031808f051a 0xac428e81d50005)) (q (w 0x4e409b80c3094e 0x1cdc365828d01be 0x19c0108517006e 0xe031804d002a) (w 0x198c327865d055d 0x60c42540158cd2 0xc08286548043 0x70c53a4037805e)))) (q (q (q (w 0xdc00186551662 0x4340404037805e 0x122a026c443006e 0xc4c44d80638982) (w 0x1a6453a81f902d6 0x1acc02d802d0432 0x1ac44c680370006 0x25a02dc04d0006)) (q (w 0x16c35c828d022e 0x1acc356866f0caa 0x16e02680030d4e 0xda033c37f0119) (w 0x2643604073821a 0x1c440d640818d86 0x179c202824701da 0x2361468a0b1202))) (q (q (w 0x1c0444d843700c5 0x59c0b5808d0e0e 0xc4c235832714ea 0x1cc040846b0456) (w 0x1f202dc04d00b6 0x129c1468a0b01be 0x1ccc30386090c1e 0x2b5409480f70186)) (q (w 0x1cc040805b00de 0x2a4334405b809a 0x1984327865d0cc6 0x1cc026808100b6) (w 0x17f40e080c6809b 0x484001804d064a 0x1ae402680370a2e 0xc34c800300e6)))))) (q (q (q (q (q (w 0x18e12e873480b7 0x16c23583250455 0xc9c411816680fb 0x11ac03e84410103) (w 0x138a03ec04d00b6 0x2b141cb82410a52 0x43423588ff03ea 0x208c008408d80a6)) (q (w 0xe1c235808d0882 0x13402d807d15aa 0x23f40be4011806e 0x1a641928785080a) (w 0x2d2a026c3250156 0xa3450581ab031a 0x1acc2d680cd0d72 0x1ab4337804d087a))) (q (q (w 0xdc00186a70332 0x1de4159404d8022 0xe1c2ff8173048e 0x11ac0398b8715aa) (w 0xb2026c011009a 0x1d54338402d8592 0xb414b82e708ae 0x1a64001818f064e)) (q (w 0xdc008804d00ba 0x48435c405b8006 0x13402e851700b6 0x16e00180370022) (w 0x18c2c1891d0421 0x2cb202ec1f5072e 0x1740a9815100f2 0x434024846b064e)))) (q (q (q (w 0x4402d8037009a 0x2b5440681bc8023 0x11ac3a6813b0f16 0xc008811304aa) (w 0xc4c4a18a66806f 0x1d3439e8ad50456 0x1d3456a808108d6 0x11ac01b87370882)) (q (w 0xde00180110226 0xdc00180650225 0x2b5453a40118022 0x44017811e806f) (w 0x1952026c10d0093 0x16e008800301e2 0xe8c20585a50135 0xa341bc84330862))) (q (q (w 0x193c32e865b0cd2 0x122400881490056 0x111a02ec05b009a 0x13c596819b057e) (w 0x17a027cb310022 0xc32a802f0062 0x122403840318022 0x12cc33080110cb6)) (q (w 0x17401880110056 0xc3c10980bc80bb 0xde432e864f1092 0x198c026883f0cd2) (w 0x4402e802b0cb6 0x44015404d80b6 0x52015c04d0062 0x12428b837902e2))))) (q (q (q (q (w 0x17401586570cb6 0x73200ac04d0022 0x6dc0e5402b8626 0xb4410681e5037a) (w 0xcc5598007000a 0x4b4001811301ae 0x4ec313874d01f6 0x199c00a80030226)) (q (w 0x9640274031805e 0x44c16a894702e6 0x2cc415f80610006 0x4ec00181130022) (w 0x2c8c20284b3002a 0x1da019c011151e 0xc0898b870246 0x2a3c3338b23080a))) (q (q (w 0xcc00a8011005e 0xbc00a86670c4e 0xbe01785f50062 0xb64018cb4f0615) (w 0x68436740338e7a 0x203400780bb09ca 0xcc3c580d5016a 0x9743138aa5025a)) (q (w 0xb540c284430022 0x4ec0018113005e 0x21a441e4033802a 0x17c423a80bf11c6) (w 0x5ac22e8243047e 0xcc39b81a9086e 0x2a9416c813b04ba 0x44c01780110e7a)))) (q (q (q (w 0x90a019c003002a 0x1e2a024c0d70e86 0x97402480630062 0x1fb400040318276) (w 0x4ec12e80490f16 0x2a9416c80310882 0xc08980110e7a 0x9740198735002a)) (q (w 0xc00a81130276 0x1d3400a4001805e 0x4442b80008023 0xc00a81130276) (w 0xe1348001805e 0xbaa008c3ef03f5 0x560008955013a 0x13cc00a80710f8d))) (q (q (w 0x255424486970c4e 0x2dc14240158002 0x934279402f84fe 0x5431386b10dfe) (w 0x46c00089550d2e 0x110c0bf8b6a802b 0xc6000801512aa 0x197c0f9854d0ad1)) (q (w 0x5401880530e76 0x21e200ac00112aa 0x77a008c0010022 0x4442980af0aae) (w 0x128c2b3802f0002 0x2554221834b05c2 0x2daa008c001002a 0x255411a82db004a))))))))) (q (q (q (q (q (q (q (q (w 0x255446e80010362 0x46000801100a6 0x110c39d80b70fed 0x54008810d05c2) (w 0x1582008c00112aa 0x9443af84450436 0x41c15087770836 0x2c403340158002)) (q (w 0x20c01c802905ea 0x18140d682470412 0x9e42a782b31052 0x425a82870536) (w 0x299c25d8704804b 0x77c189802f880a 0xc60008215015e 0x216c189802f0ac1))) (q (q (w 0x4140803104ee 0xbc13886b0805f 0x1d7c10d806d004a 0x5402a84b5032e) (w 0x11c53340258002 0x19bc35886b30192 0x2444308129024e 0x3b4084814f0026)) (q (w 0x65c1a98055004a 0x4e00080530022 0x1bfa012c1af107d 0x244184863b06ea) (w 0x125c498402f82c2 0x7c3bb841b04a2 0xc600081070542 0xc2009c013005d)))) (q (q (q (w 0x440098627002a 0x241c56a81d08027 0x93435886b30bfa 0x417586270a1e) (w 0x13bc143807e802b 0x4252844d0ab6 0x1b643e3828e805f 0x7401784c71082)) (q (w 0x241c41b871300d6 0x26e200ec43708ee 0x101415381fb131e 0x42441f810b0c1a) (w 0x40c481a50dc6 0x1b740128a6e805f 0x1ac433e86e70c8a 0x1a5c0178045003a))) (q (q (w 0x189c29e80930002 0x15ea00ec0010d2e 0x934127879d0cde 0x71c53c4025808a) (w 0x1f1c41f8899004a 0x5400e800d0a1e 0x4400986970c4e 0xbf2009c11b0002)) (q (w 0x218449b80ed00de 0x299c5d283130d72 0x1b745348644802b 0x1e4c2f2401d974a) (w 0x3b41c48127040a 0x12441898187033a 0x12c21b84050746 0x1b943808849107e))))) (q (q (q (q (w 0x74012c6b90d1a 0x2304264820a803b 0xbe0008687050a 0x2b54018c9370bf9) (w 0x2812019c1f900de 0x3bc2bd80170492 0x218449b815f0fa2 0x1b9c3228b910952)) (q (w 0x299c2478b3f0d62 0x11e18982fc802f 0x295a026c10d0025 0x60407580e905c6) (w 0xb141bf803b027a 0x81c01480ba8077 0x4f401d83af0432 0xc0417e867f063a))) (q (q (w 0x24dc0af806f0796 0x1acc25a810701a2 0x240a014c0010cc6 0xa43c686470bda) (w 0x123a014c7070c12 0x24dc253806f008e 0xee00a86b10e02 0x11e3308ba50cd1)) (q (w 0x540768b91024d 0xa402381970076 0x1340cb80130022 0x1cf45d286ca802b) (w 0x4402680150e6e 0x7ac0004015832e 0xee0f680008053 0x2026c2990001)))) (q (q (q (w 0x1424000404f92aa 0x176084800080b7 0x202fc1070001 0x40c000406184fa) (w 0x19607f800080c7 0x2033c27f0001 0xa04000406b8506 0x1c6150800080db)) (q (w 0x2039c2850001 0x12d4000407783e6 0x15602a800080f3 0x203ec2790001) (w 0xa74000407f853e 0x23613d80008103 0x2047c7a10001 0x1a1400040938f62))) (q (q (w 0x2660ec8000812f 0x204dc4ad0001 0x7c4000409d8546 0x2a637080008147) (w 0x2055c1fd0001 0x230400040b18dde 0x2ee3858000816f 0x205ec2070001)) (q (w 0x141400040c18d2e 0x31e39d80008187 0x2064c7730001 0x1df400040cb842a) (w 0x33e4f98000819b 0x202cc0590001 0x1edc00040d3869e 0x36646e800081ab)))))) (q (q (q (q (q (w 0x206fc2b50001 0x117c00040ef84be 0x6e00d800081e3 0x2079c50f0001) (w 0x99400040f585ba 0x3e615e800081ef 0x207ec4ef0001 0x1abc00040ff96ba)) (q (w 0x40e42f80008203 0x2083c2c10001 0x8c000410990e2 0x42e16580008047) (w 0x2087c7770001 0xc3f2411793c6 0x48638c8000823f 0x2091c2370001))) (q (q (w 0x203c000412f90f2 0x4de0c480008263 0x2005c00b0001 0x1f0400041398322) (w 0x50e1708000827b 0x20a2c2670001 0x694000414783ee 0x54634380008293)) (q (w 0x20aac1c70001 0xbd4000415785de 0x5a6182800082cf 0x20b6c5710001) (w 0x5e4000416f94c6 0x7e00f800082e3 0x2001c0030d29 0x18fc00041738da2)))) (q (q (q (w 0x5e60d3800082ef 0x1bea000c7570001 0x1a0433186df058e 0x13ea0bec0150022) (w 0x5fe038801f0836 0x73420284c30861 0x10dc47584910626 0xac00b4185832e)) (q (w 0x61436e883f080a 0x44016817d032e 0x54009856702fe 0x157c0468186802f) (w 0x101424884a50626 0x198441f843711d6 0x540cb80170cb6 0x5e009856702fa))) (q (q (w 0x20fc189840501ed 0x9425388ef091e 0x5f400b8047003a 0x65c00985170022) (w 0x7c3654015802a 0x1cf45338ba50626 0x65c00a87370c4e 0x2e4c49b40158022)) (q (w 0x7606e85fc802f 0x29e400fc06f15aa 0xae33b8074804b 0xf3c1e682910d55) (w 0x49c18488611722 0x189c012802f01da 0xa9c2fa402d8182 0x20fc202809b0012))))) (q (q (q (q (w 0x174016865b0b62 0x189c012802f07aa 0x4aa004c0c1026e 0x4541868025818a) (w 0x2f40da82ab00de 0x29c050844714f2 0x1cc09780810992 0xb602f815100d6)) (q (w 0x1ae4359872b0c71 0x54004802d002e 0x17d2016c0110026 0xb600a802d0082) (w 0xbc020c0ed10dd 0xb4017805f03c6 0x4400980150012 0x17c21b8144805b))) (q (q (w 0x1cdc313873d0d96 0x4c00a8009005a 0x136c2b040098022 0x106c3af82511302) (w 0x4e02f8071021e 0x2e4304816b006d 0x14f438286fb0dd6 0x1f44564811e802b)) (q (w 0x344044815f0c96 0x123c22484a90266 0xcc1898b3f0922 0xb629e875f0402) (w 0xb407688610265 0x4c29e8197002a 0xa4c0d78580802b 0x2a9c318804507ae)))) (q (q (q (w 0x193c32e86670676 0x440048013002a 0x1c144af870c802b 0x1ae44af86b2805b) (w 0xce016808901a2 0x53a00ac0150235 0x2c430280d50106 0x240088441002a)) (q (w 0x14200ac05500f2 0x1160b0809101a2 0x25fa023c009002a 0x159c27f874500fa) (w 0x1bec0a586de80a3 0x116c1ab86dc80eb 0x1d42538145091e 0xf2445180190006))) (q (q (w 0x1624076820b0712 0xe0688861126e 0xe7441f83cf1011 0x1aac35c86b305da) (w 0x202203ac66f0d5a 0x1fbc1ce883f08f2 0x196c33086690cc6 0x1d4001864f0cba)) (q (w 0x14428b8055032e 0x54023844100f2 0x29e2001c0090022 0x29e200ac6710e46) (w 0x5c00a404781c6 0x4422080d5008e 0x5619380030012 0x1c5437a83ed02e5))))))) (q (q (q (q (q (q (w 0x21141c4898b0796 0x110402280b10ace 0xc00a80090022 0x524449806a802f) (w 0x11e43081e2808b 0x58402280ed00be 0x3440458936808b 0x19a41ce866280eb)) (q (w 0x1aca041c64f0cba 0x19bc35686b9073a 0xa1c0e9808300ea 0x1d628b806b00e6) (w 0x1ab435c81110c71 0x17c02380898cde 0x5c022807501da 0x240088003002a))) (q (q (w 0x189c00980c08007 0x4400480030236 0x82c06881648027 0x2a9402f800b05b2) (w 0x154313874d0e7a 0x4c00180110226 0x74c126822e8027 0x17c005807301a2)) (q (w 0x4c12986270e9a 0x652005c0030226 0x8e40a7848302ea 0x129c24783130132) (w 0x1d3402f867f0072 0x14436586270276 0x65c03c80550c0a 0x3a2009c0b10e6e)))) (q (q (q (w 0x16c06d80ef0832 0x98401c82a7080a 0xa1c04084470f5a 0x1b2c03580730146) (w 0x4ec3a6805f0182 0x2c05880130c4e 0x24001812d0e6e 0x9aa001c0110882)) (q (w 0x3ec003800980aa 0x49c0d983328017 0x18412280bf01ae 0x3ec3a1800b01da) (w 0xab40d984328017 0x8c03b801386f2 0x4408280fb0016 0x2cc175400b8006))) (q (q (w 0x5e03f8176802b 0x1bc03d81290be9 0x9ac07680398396 0x3ec00280070e86) (w 0x1dc00980fa808b 0x2c00a80450046 0x482005c0110006 0x2dca009c25b16f2)) (q (w 0x8841a2842f007e 0x1c4409f81c50316 0x95c069880d03ce 0x5c40b3805d0c0a) (w 0xc005801300f2 0x1cc02e8b02807f 0x14c0b7856700ce 0x4c080832708d6))))) (q (q (q (q (w 0x16c43978a94808b 0xc1c1f58a88808f 0x11c3a182ad002e 0x42c02e82870026) (w 0x4c080806700e6 0xc005803f008a 0x183c5348600802f 0x3e43fa80df001a)) (q (w 0xa1c15982470242 0x114080806b02e6 0x11600980c30246 0xf540b787430071) (w 0x5c01f804501da 0x72a00bc0030016 0xaa40ac87430262 0x208c06387ed0216))) (q (q (w 0x40400b80770152 0x11040058013007e 0x46a005c0030022 0x5200bc627021e) (w 0x16ac0bd8aa5032e 0x5c0e98077086e 0x189c02f873704a6 0x44001800b0e7a)) (q (w 0x23c02481668023 0x44009825d0202 0xc005813b0c4e 0x1c444680f48007) (w 0x2e313874d02ae 0x46031806502b5 0x71430282570241 0x162009c01300f2)))) (q (q (q (w 0x7200ac00f00fe 0x67c359401780de 0x17c313401d8d6e 0x59c44686048073) (w 0x171453a403f80f2 0x74537802c808b 0xc4c0228605019e 0x1e40cb801f05fa)) (q (w 0x1b414380ff0006 0x43c1ae86ca805b 0xb439b862704a6 0xb607f806d050e) (w 0x45c2e2801f14e9 0x14c0a3806d0ad2 0x1140058568808b 0x4640b3800300a6))) (q (q (w 0x242005c003005a 0x2c004402d810e 0xb40b0404581fe 0xc06786050b8a) (w 0x83a016c00b00f2 0x1bcc344804b023a 0xacc53787c70492 0xa1c553802d003a)) (q (w 0x11404a80ff0016 0x2d1c46a401d80da 0x2d400086cb06ba 0x1cdc09d862704a6) (w 0x11400e812d01fe 0xb63288828803b 0x59c022c3970415 0xa1c07f8055005a)))))) (q (q (q (q (q (w 0x2c00e800300da 0x183c0a28608805b 0x11c022803e808f 0x15fc21a80ff00aa) (w 0x1b4313804d0002 0x1cc005801d005a 0xc17d81668003 0x80a005c04f087a)) (q (w 0x2bc027843d11b2 0x2c01486050b8a 0x7600180790002 0x65c06583130065) (w 0x2c00e804f0122 0x59a00ec00100fa 0x13c21e80030742 0x18142e28970805b))) (q (q (w 0xc01680070052 0x74027843d00f2 0x38456f401d8002 0xbdc052819315aa) (w 0x29c30285c5059e 0xc00580a10052 0x4b4027843d00f2 0x2602780088017)) (q (w 0x2c00480af0415 0x402a804f003a 0xe8426e820a8013 0x154004805b0232) (w 0x260008003009e 0x54400182a50029 0x2e08d8009025e 0x3c56a8081156d)))) (q (q (q (w 0x1ac0a88a79025e 0x74c3a385fc801f 0x37c0b581550002 0x2dac0c1814d14f2) (w 0x2c00480a30006 0x2615284468003 0x408c805d02cd 0x2184048400b8006)) (q (w 0x2c00080ed02c2 0x5601c80008017 0x2e0c079400b8016 0x5400580010082) (w 0x2cc40528b048003 0x10f40278b6a8017 0xc000800b1662 0xb1417987d68017))) (q (q (w 0x4e4098813d029e 0x424049860514ea 0xd4c064809700a6 0x15459880790046) (w 0x53c0988a74802b 0x2d3402a801505be 0xc0008b310016 0xe4c11084308003)) (q (w 0x60413a83710432 0x42d68473038a 0x2e027843d0006 0x86413783930359) (w 0x11a41b0831d0a72 0x560018a7505fa 0x17d429780eb0049 0x2b54237803d0282))))) (q (q (q (q (w 0x34c00a806f038a 0x1b410f821d0126 0xaec30281670052 0xc00085ad00f2) (w 0x10f40b380530016 0x1f44176400b809e 0x563d489370d5a 0x7609280d10111)) (q (w 0x131a011c44d0fa1 0x15e4011802b06aa 0xf1409380190086 0x1fbc00a801d0792) (w 0x11d423f8219065e 0x14e200ac0010006 0xe4c09a8015121e 0x25402a820b0712))) (q (q (w 0x34c0068093019e 0xa4029806d043e 0x10f415d860502ce 0x2c03c80030002) (w 0x20fc355400b809e 0x10f41698002801b 0x34c3134015809e 0x13c21e82bb0c0a)) (q (w 0x2c00080790006 0x59a005c01502ce 0x13c21e805d05a6 0x14e2005c0030016) (w 0x108423383b1168a 0xa942238107057e 0x7c10580850286 0xa1c0d681b5076a)))) (q (q (q (w 0x2dc0358a790992 0x4086815100e6 0xaa200ac00b0006 0x1741ea80fd02b2) (w 0x400cc10d00be 0x56a00ec0150016 0x7400fc05d07aa 0x7c00c4015802a)) (q (w 0x760c18b6a8033 0x3fc31381790011 0xa94007802e8013 0x7400a80090006) (w 0x7400c80030016 0x2600180010016 0x189a007c00b02a2 0x54004800f0022))) (q (q (w 0x26001800b003a 0x2e0418b2f0061 0x43401b82870a2e 0x240b680010b8a) (w 0x59c0b480450006 0x181402a800902da 0x2a007c00300f2 0x145c26e806d050e)) (q (w 0x3c173888d0416 0x181415d84710b8a 0x4086807900aa 0x2e001800902da) (w 0xaac26c87fb0a71 0x41c15d84710902 0x1cc02d838700d6 0x256a007c00314f2)))))))) (q (q (q (q (w 0x14c407485f516e6 0xba4432803d006a 0xe2420282c3001a 0x85c055818701ce) (w 0x504154815d01b6 0xe1c5a78057001e 0x4029810d00b6 0x1ac03980a302da)) (q (w 0x24001800b14f2 0x2e001800b003a 0x17d407280c5024d 0x2ec0a0826d0a4e) (w 0x6c3b280ad013e 0x14c010803702ce 0x12042e2808d01da 0xc000800900c2))) (q (q (w 0x9b43f582e8801b 0x11c40308167015a 0x3400185c50002 0x9c04e400d8012) (w 0x181415d8471001a 0x2c001800100f2 0x46040801a801b 0x2e00680d90015)) (q (w 0x181424684350575 0xc0078011032e 0x1ec01f81ca801b 0x1e00180070306) (w 0x129c00380f10019 0x189c3a687370d96 0x5b4000810d0016 0x54a003c0030012)))) (q (q (q (w 0x54402a80cd072e 0x2400080070162 0x27432880168017 0x2c400181510016) (w 0x2e0048001000e 0x2a006c3d50205 0xbfc188400f80be 0x86423f82e50606)) (q (w 0x19441c1806906a2 0x3c1c883f707da 0x3400281830232 0x58c25c80cd0016) (w 0x5b4000810d000e 0x88a002c0030012 0x14313813b009a 0x24003803b0a06))) (w 0x4c5b540058002 0x40028b3114ea 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h31 h32 h43 h48 h55 h56 h59 h61 h79 h95 h97 h107 h109 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1290 18),(R (R u109 Z2327 109) u125 125),(R Z3906 u8 8)⟩,⟨Z342,(R (R Z1496 u95 95) u125 125),Z2682,Z4007⟩,⟨(R u109 Z651 109),(R u98 Z1828 98),Z2994,Z4157⟩,⟨Z961,Z2044,Z3390,Z961⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1334 82),(R Z2381 u112 112),Z3928⟩,⟨(R u65 Z440 65),Z1536,(R Z2751 u125 125),(R Z4031 u23 23)⟩,⟨Z723,(R u109 Z1886 109),(R (R (R Z3093 u59 59) u64 64) u188 188),Z723⟩,⟨Z1052,(R u34 Z2125 34),Z3522,Z1052⟩⟩,⟨⟨Z194,(R (R Z1390 u95 95) u123 123),(R Z2537 u97 97),Z3953⟩,⟨Z518,(R u34 (R Z1729 u2 2) 34),(R u56 (R u24 Z2872 24) 56),Z4059⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1936 98),Z3196,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1121 82),(R u43 Z2185 43),Z3651,(R u82 Z1121 82)⟩⟩,⟨⟨Z275,Z1440,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3975 u79 79)⟩,⟨Z612,Z1778,(R (R Z2960 u123 123) u125 125),Z4111⟩,⟨(R u82 Z909 82),Z1985,(R Z3228 u125 125),(R u82 Z909 82)⟩,⟨Z1259,(R (R Z2270 u107 107) u112 112),Z3813,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1302 18),(R u48 Z2342 48),(R Z3913 u8 8)⟩,⟨Z384,(R u32 Z1501 32),Z2700,Z4013⟩,⟨(R u109 Z663 109),(R u98 Z1838 98),Z3001,Z4165⟩,⟨Z966,Z2064,Z3449,Z966⟩⟩,⟨⟨(R u65 Z128 65),Z1344,(R u48 Z2450 48),Z3935⟩,⟨(R u65 Z447 65),(R Z1552 u96 96),(R u56 Z2756 56),Z4036⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1894,Z3110,(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨Z1059,(R u34 Z2134 34),Z3559,Z1059⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1395 32),(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨(R u43 Z525 43),(R u98 Z1739 98),Z2912,Z4064⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3670,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R Z294 u66 66),Z1447,Z2630,(R Z3980 u79 79)⟩,⟨Z616,(R (R Z1794 u97 97) u107 107),Z2966,Z4142⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2007 u119 119),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1265,(R u109 Z2306 109),Z3849,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1316 82),(R Z2354 u45 45),Z3918⟩,⟨(R Z404 u88 88),Z1510,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4017 u23 23)⟩,⟨(R Z694 u142 142),Z1850,Z3015,(R Z694 u142 142)⟩,⟨(R u82 Z1011 82),(R u109 Z2096 109),Z3493,(R u82 Z1011 82)⟩⟩,⟨⟨(R (R (R Z162 u2 2) u8 8) u20 20),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R Z3940 u79 79)⟩,⟨Z455,(R u32 (R u24 Z1623 24) 32),Z2788,Z4044⟩,⟨(R u48 Z781 48),(R u34 Z1906 34),Z3115,(R u48 Z781 48)⟩,⟨Z1069,(R u98 Z2154 98),Z3613,Z1069⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1413 32),(R u98 (R u82 Z2577 82) 98),(R Z3962 u79 79)⟩,⟨(R u43 Z531 43),Z1746,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4093⟩,⟨(R u82 (R u65 Z864 65) 82),Z1955,Z3220,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 (R u43 Z2229 43) 48),Z3745,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z315,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2645 u119 119) u123 123),Z3984⟩,⟨Z620,(R u34 Z1801 34),Z2972,Z4148⟩,⟨(R (R Z940 u20 20) u23 23),Z2011,Z3321,(R (R Z940 u20 20) u23 23)⟩,⟨Z1273,(R u109 Z2313 109),(R Z3895 u8 8),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1325 82),(R u109 Z2364 109),(R Z3922 u23 23)⟩,⟨(R u1 Z421 1),Z1532,Z2745,(R Z4026 u23 23)⟩,⟨Z719,(R Z1874 u45 45),Z3085,Z719⟩,⟨Z1043,(R (R Z2114 u97 97) u107 107),Z3500,Z1043⟩⟩,⟨⟨Z184,Z1375,Z2511,Z3944⟩,⟨Z497,(R u34 (R u1 Z1668 1) 34),(R Z2801 u120 120),Z4049⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1917 34),(R Z3121 u123 123),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u82 Z1107 82),Z2166,Z3637,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1428,Z2594,(R Z3967 u79 79)⟩,⟨(R (R Z560 u79 79) u107 107),(R u43 Z1763 43),Z2947,Z4106⟩,⟨(R u82 Z902 82),(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z3224 u125 125),(R u82 Z902 82)⟩,⟨Z1242,(R u48 Z2240 48),Z3773,Z1242⟩⟩,⟨⟨Z330,Z1478,(R u56 Z2653 56),Z3994⟩,⟨(R Z640 u45 45),(R u34 Z1813 34),Z2989,Z4152⟩,⟨Z951,(R u56 (R u48 Z2019 48) 56),Z3327,Z951⟩,⟨Z1282,(R (R u109 Z2323 109) u125 125),(R Z3899 u8 8),Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1293 18),(R (R u109 Z2328 109) u125 125),(R Z3910 u8 8)⟩,⟨Z345,(R (R Z1497 u95 95) u125 125),Z2693,Z4008⟩,⟨Z652,(R u98 Z1829 98),Z2995,Z4159⟩,⟨Z962,(R (R Z2061 u112 112) u120 120),Z3445,Z962⟩⟩,⟨⟨(R u65 Z125 65),Z1337,(R u127 (R u109 Z2422 109) 127),Z3932⟩,⟨(R u65 Z441 65),Z1545,(R (R Z2752 u119 119) u125 125),(R Z4032 u23 23)⟩,⟨Z725,(R u109 Z1887 109),(R (R (R Z3094 u59 59) u64 64) u188 188),Z725⟩,⟨Z1053,(R u34 Z2128 34),Z3524,Z1053⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1392 u95 95) u123 123),(R Z2538 u97 97),Z3954⟩,⟨(R u43 Z519 43),(R u98 Z1735 98),(R u56 (R u24 Z2875 24) 56),Z4060⟩,⟨Z830,(R u98 Z1937 98),Z3197,Z830⟩,⟨(R Z1126 u88 88),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3661,(R Z1126 u88 88)⟩⟩,⟨⟨Z277,(R Z1441 u96 96),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3976 u79 79)⟩,⟨Z613,Z1779,(R (R Z2961 u123 123) u125 125),Z4112⟩,⟨(R u82 Z910 82),Z1999,(R u127 Z3251 127),(R u82 Z910 82)⟩,⟨Z1260,(R (R Z2271 u107 107) u112 112),Z3823,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),(R u48 Z2343 48),(R Z3915 u8 8)⟩,⟨(R Z400 u88 88),(R u32 Z1503 32),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4014⟩,⟨(R u109 Z664 109),(R u98 Z1839 98),Z3003,Z4166⟩,⟨Z967,(R u43 Z2067 43),Z3488,Z967⟩⟩,⟨⟨(R u65 Z129 65),Z1355,(R u48 Z2453 48),Z3937⟩,⟨(R u65 Z449 65),(R u32 (R u24 Z1617 24) 32),(R u56 Z2767 56),Z4038⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u109 Z1898 109),Z3111,(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨Z1063,(R u98 Z2145 98),Z3560,Z1063⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1400 32),(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨(R u43 Z528 43),(R u98 Z1740 98),Z2920,Z4079⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1178 u88 88) u119 119),Z2223,Z3697,(R (R Z1178 u88 88) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),Z1453,Z2636,(R Z3981 u23 23)⟩,⟨Z617,(R (R Z1796 u97 97) u107 107),Z2968,Z4143⟩,⟨Z917,(R Z2008 u119 119),Z3317,Z917⟩,⟨Z1267,(R u109 Z2307 109),Z3854,Z1267⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1319 82),(R u109 Z2361 109),(R Z3919 u79 79)⟩,⟨(R Z405 u88 88),(R u32 Z1512 32),Z2732,(R Z4018 u23 23)⟩,⟨(R Z695 u142 142),Z1852,Z3016,(R Z695 u142 142)⟩,⟨(R u82 Z1012 82),(R u109 Z2097 109),Z3495,(R u82 Z1012 82)⟩⟩,⟨⟨Z172,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3941⟩,⟨Z469,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2789,Z4045⟩,⟨(R u32 Z783 32),(R u34 Z1910 34),(R Z3118 u123 123),(R u32 Z783 32)⟩,⟨Z1070,(R u98 Z2157 98),Z3632,Z1070⟩⟩,⟨⟨(R u65 Z231 65),(R Z1418 u20 20),(R u98 (R u82 Z2583 82) 98),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u43 Z532 43),(R u43 Z1751 43),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4097⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z3221,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,(R u48 (R u43 Z2230 43) 48),Z3749,Z1235⟩⟩,⟨⟨Z318,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2646 u119 119) u123 123),Z3985⟩,⟨Z621,(R u34 Z1802 34),Z2977,Z4149⟩,⟨Z948,(R u48 Z2013 48),Z3323,Z948⟩,⟨Z1274,(R u109 Z2315 109),(R Z3896 u8 8),Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1329 82),(R u109 Z2365 109),Z3923⟩,⟨(R u1 Z423 1),Z1533,(R (R Z2747 u119 119) u125 125),(R Z4027 u23 23)⟩,⟨Z720,(R Z1877 u45 45),Z3087,Z720⟩,⟨(R (R Z1044 u22 22) u23 23),Z2117,Z3505,(R (R Z1044 u22 22) u23 23)⟩⟩,⟨⟨Z185,Z1381,Z2512,Z3945⟩,⟨Z498,(R u34 (R u1 Z1669 1) 34),(R Z2802 u120 120),Z4053⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1918 34),(R Z3122 u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u82 Z1109 82),(R u43 Z2172 43),Z3639,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1429,Z2610,(R Z3969 u79 79)⟩,⟨(R (R Z564 u79 79) u107 107),(R u43 Z1764 43),Z2948,Z4107⟩,⟨(R u82 Z903 82),(R (R (R Z1982 u47 47) u55 55) u167 167),(R Z3225 u125 125),(R u82 Z903 82)⟩,⟨Z1247,(R u48 Z2242 48),Z3774,Z1247⟩⟩,⟨⟨Z332,Z1481,(R u56 Z2664 56),Z4002⟩,⟨(R Z643 u45 45),(R Z1824 u164 164),Z2990,Z4153⟩,⟨Z952,(R u56 (R u48 Z2025 48) 56),Z3328,Z952⟩,⟨Z1285,(R u109 Z2324 109),(R (R Z3900 u8 8) u23 23),Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1297 18),Z2329,(R Z3911 u8 8)⟩,⟨(R Z348 u79 79),(R (R Z1499 u95 95) u125 125),(R Z2696 u120 120),Z4011⟩,⟨(R u109 Z653 109),(R u98 Z1836 98),Z2997,Z4160⟩,⟨Z963,(R (R Z2062 u112 112) u120 120),Z3446,Z963⟩⟩,⟨⟨(R u65 Z126 65),Z1341,(R u48 Z2446 48),Z3933⟩,⟨(R u65 Z443 65),Z1546,Z2753,(R Z4033 u23 23)⟩,⟨Z735,(R u109 Z1892 109),(R (R (R Z3096 u59 59) u64 64) u188 188),Z735⟩,⟨Z1057,(R u34 Z2131 34),Z3525,Z1057⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1393 u95 95) u123 123),(R Z2539 u97 97),Z3955⟩,⟨(R u43 Z522 43),(R u98 Z1736 98),(R u56 (R u24 Z2878 24) 56),Z4062⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1938 98),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1167,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3665,Z1167⟩⟩,⟨⟨Z287,(R Z1442 u96 96),Z2623,(R Z3978 u79 79)⟩,⟨Z614,Z1782,(R (R Z2964 u123 123) u125 125),Z4113⟩,⟨(R u82 Z912 82),(R Z2005 u119 119),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R u82 Z912 82)⟩,⟨Z1262,(R u109 Z2303 109),Z3842,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1306 18),(R u48 Z2344 48),(R Z3916 u8 8)⟩,⟨(R Z402 u88 88),(R u32 Z1504 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4015⟩,⟨(R Z665 u79 79),(R u98 Z1840 98),Z3004,Z4167⟩,⟨(R u82 Z998 82),(R u43 Z2080 43),Z3489,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3938⟩,⟨(R u65 Z450 65),(R u32 Z1618 32),(R Z2778 u22 22),Z4042⟩,⟨Z777,(R Z1901 u97 97),Z3112,Z777⟩,⟨Z1064,(R u98 Z2148 98),Z3561,Z1064⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1401 32),(R u34 (R u18 Z2560 18) 34),Z3960⟩,⟨Z529,(R u98 Z1742 98),Z2921,Z4088⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),Z3216,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u48 (R u43 Z2224 43) 48),Z3703,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1455,(R (R Z2641 u119 119) u123 123),(R Z3982 u23 23)⟩,⟨Z618,Z1799,Z2969,Z4144⟩,⟨Z937,(R Z2009 u119 119),Z3318,Z937⟩,⟨Z1268,(R u109 Z2309 109),Z3866,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1322 82),(R u109 Z2362 109),Z3920⟩,⟨Z406,(R u32 Z1513 32),Z2733,(R Z4020 u23 23)⟩,⟨Z713,Z1855,Z3017,Z713⟩,⟨(R Z1021 u88 88),Z2100,Z3496,(R Z1021 u88 88)⟩⟩,⟨⟨Z174,Z1369,Z2488,Z3942⟩,⟨Z486,(R u34 (R u1 Z1663 1) 34),Z2799,Z4047⟩,⟨(R u48 Z784 48),(R u34 Z1911 34),(R Z3119 u123 123),(R u48 Z784 48)⟩,⟨Z1072,(R u98 Z2160 98),Z3633,Z1072⟩⟩,⟨⟨(R u65 Z232 65),Z1423,(R u98 (R u82 Z2586 82) 98),(R Z3964 u79 79)⟩,⟨Z541,(R u43 Z1754 43),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4099⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1965,Z3222,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨Z1236,(R u43 Z2233 43),Z3756,Z1236⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2647,Z3986⟩,⟨Z630,(R u34 Z1810 34),Z2978,Z4150⟩,⟨Z949,(R u56 Z2014 56),Z3324,Z949⟩,⟨Z1277,(R u109 Z2317 109),(R (R Z3897 u8 8) u79 79),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1331 82),Z2374,Z3924⟩,⟨(R u1 Z424 1),Z1534,(R (R Z2748 u119 119) u125 125),(R Z4028 u23 23)⟩,⟨Z721,(R u109 Z1880 109),Z3091,Z721⟩,⟨(R (R Z1046 u22 22) u23 23),(R u34 Z2119 34),Z3517,(R (R Z1046 u22 22) u23 23)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1388 u95 95),Z2513,Z3947⟩,⟨(R Z510 u66 66),(R u34 Z1719 34),(R Z2805 u120 120),Z4057⟩,⟨Z814,(R u34 Z1922 34),Z3177,Z814⟩,⟨(R u82 Z1119 82),(R u43 Z2174 43),Z3641,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1430,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3973 u79 79)⟩,⟨Z565,(R u43 Z1766 43),Z2958,Z4108⟩,⟨(R u82 Z906 82),(R (R (R Z1983 u47 47) u55 55) u167 167),(R Z3226 u125 125),(R u82 Z906 82)⟩,⟨Z1248,Z2265,Z3799,Z1248⟩⟩,⟨⟨Z333,Z1490,(R Z2671 u20 20),Z4005⟩,⟨(R Z644 u45 45),(R u98 Z1826 98),Z2991,Z4155⟩,⟨Z953,(R u56 (R u48 Z2028 48) 56),Z3351,Z953⟩,⟨Z1286,(R (R u109 Z2325 109) u125 125),(R Z3901 u8 8),Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),(R u48 Z2341 48),(R Z3912 u8 8)⟩,⟨Z380,Z1500,(R Z2699 u120 120),Z4012⟩,⟨(R u109 Z654 109),(R u98 Z1837 98),Z2998,Z4161⟩,⟨Z964,(R (R Z2063 u112 112) u120 120),Z3447,Z964⟩⟩,⟨⟨(R u65 Z127 65),Z1343,(R u48 Z2448 48),Z3934⟩,⟨(R u65 Z446 65),(R Z1547 u96 96),(R u56 Z2755 56),Z4034⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u109 Z1893 109),Z3109,(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨Z1058,(R u34 Z2132 34),Z3553,Z1058⟩⟩,⟨⟨(R u1 Z207 1),Z1394,Z2541,Z3956⟩,⟨Z524,(R u98 Z1737 98),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4063⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3666,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨Z288,(R Z1446 u96 96),Z2624,(R Z3979 u79 79)⟩,⟨Z615,Z1791,Z2965,Z4141⟩,⟨(R u82 Z914 82),Z2006,(R u127 Z3291 127),(R u82 Z914 82)⟩,⟨Z1264,(R u109 Z2304 109),Z3848,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1311 u154 154),(R u48 Z2345 48),(R Z3917 u8 8)⟩,⟨(R Z403 u88 88),Z1507,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4016⟩,⟨Z671,(R u98 Z1841 98),Z3007,Z671⟩,⟨(R u82 Z1000 82),(R Z2089 u45 45),Z3491,(R u82 Z1000 82)⟩⟩,⟨⟨Z139,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3939⟩,⟨(R u65 Z452 65),(R u32 (R u24 Z1620 24) 32),Z2787,Z4043⟩,⟨(R u32 Z780 32),Z1905,Z3114,(R u32 Z780 32)⟩,⟨Z1065,(R u98 Z2151 98),Z3582,Z1065⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1407 32),(R u34 (R u18 Z2561 18) 34),(R Z3961 u79 79)⟩,⟨(R u43 Z530 43),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,Z4091⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),Z3219,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u48 (R u43 Z2228 43) 48),Z3706,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1464,(R (R Z2642 u119 119) u123 123),Z3983⟩,⟨Z619,(R u34 Z1800 34),Z2971,Z4147⟩,⟨(R (R Z938 u20 20) u23 23),(R Z2010 u119 119),Z3319,(R (R Z938 u20 20) u23 23)⟩,⟨Z1271,(R u109 Z2311 109),Z3868,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),(R u109 Z2363 109),Z3921⟩,⟨(R u1 Z420 1),(R u32 Z1516 32),Z2736,(R Z4022 u23 23)⟩,⟨Z718,Z1868,Z3071,Z718⟩,⟨Z1023,(R u109 Z2109 109),Z3498,Z1023⟩⟩,⟨⟨Z176,Z1370,Z2499,(R Z3943 u23 23)⟩,⟨Z489,(R u34 (R u1 Z1666 1) 34),(R Z2800 u120 120),Z4048⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1916 34),(R Z3120 u123 123),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1074,(R u98 Z2163 98),Z3635,Z1074⟩⟩,⟨⟨(R u65 Z233 65),Z1424,(R u98 (R u82 Z2587 82) 98),(R Z3965 u79 79)⟩,⟨Z546,Z1756,Z2946,Z4101⟩,⟨(R u82 Z901 82),Z1971,Z3223,(R u82 Z901 82)⟩,⟨Z1241,(R u48 Z2235 48),Z3765,Z1241⟩⟩,⟨⟨Z329,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u56 Z2652 56),Z3993⟩,⟨Z632,(R u34 Z1811 34),Z2981,Z4151⟩,⟨Z950,(R u48 Z2016 48),Z3325,Z950⟩,⟨Z1280,(R u109 Z2320 109),(R Z3898 u8 8),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1332 82),Z2375,Z3926⟩,⟨(R u65 Z437 65),Z1535,(R (R Z2750 u119 119) u125 125),(R Z4029 u23 23)⟩,⟨Z722,Z1881,(R (R (R Z3092 u59 59) u64 64) u188 188),Z722⟩,⟨Z1051,(R u34 Z2122 34),Z3521,Z1051⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1389 u95 95) u123 123),Z2525,Z3949⟩,⟨Z512,(R u34 Z1720 34),(R u56 Z2871 56),Z4058⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1932 98),Z3194,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1120 82),(R u43 Z2179 43),Z3642,(R u82 Z1120 82)⟩⟩,⟨⟨Z244,Z1436,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3974 u79 79)⟩,⟨Z606,Z1769,(R (R Z2959 u123 123) u125 125),Z4109⟩,⟨(R u82 Z907 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z3227 u125 125),(R u82 Z907 82)⟩,⟨Z1251,Z2269,Z3800,Z1251⟩⟩,⟨⟨Z336,(R (R Z1495 u95 95) u125 125),Z2681,Z4006⟩,⟨Z650,(R u98 Z1827 98),Z2992,Z4156⟩,⟨Z960,Z2041,Z3385,Z960⟩,⟨Z1288,(R (R u109 Z2326 109) u125 125),(R Z3902 u8 8),Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
