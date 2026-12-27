import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2087859 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11342766217) (lf 1663051) (lf 1135039063399415980)) (node (lf 1140973579) (lf 96218677297294) (lf 133055135768722) (lf 2039929)) (node (lf 47832447000599) (lf 16443154581) (lf 136904298930329) (lf 3260741)) (node (lf 121508719730829) (lf 4094009373) (lf 57731273482279) (lf 1966192))) (node (node (lf 11208351879) (lf 10994736874783114616842) (lf 15906480331) (lf 132506990739632)) (node (lf 2951695242168969052168) (lf 132503030849705) (lf 16443416725) (lf 136904768684216)) (node (lf 1253401) (lf 3825655861) (lf 6510321693) (lf 3285391)) (node (lf 6509830169) (lf 4094107697) (lf 66528037642313) (lf 131953878499386))) (node (node (lf 110512261243017) (lf 4094009387) (lf 7583965261) (lf 133605898215603)) (node (lf 7674638256168252850312) (lf 63225878437907) (lf 14430134471) (lf 139104060407996)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 1008927826794610844) (lf 128652524994576)) (node (lf 1368103) (lf 5839069255) (lf 1117020816129196200) (lf 136354877866086))) (node (node (lf 13624369291) (lf 8707709976289488486540) (lf 1080978823225868432) (lf 13724936101522781667380)) (node (lf 12013756563) (lf 1482805) (lf 66526963769369) (lf 3260709)) (node (lf 102265051635850) (lf 103916399648939) (lf 15101305041) (lf 1277980)) (node (lf 127005875364007) (lf 5436416071) (lf 68727060930667) (lf 127005875364007)))) (node (node (node (lf 9799024774) (lf 15637815465) (lf 129206375243915) (lf 1974385)) (node (lf 3154239495) (lf 3288719377) (lf 7852466261) (lf 66527500640313)) (node (lf 100615582834835) (lf 30790016974886) (lf 9150593986187708924056) (lf 3162451)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 56631426072614) (lf 131953073193006))) (node (node (lf 13356032135) (lf 102815948431499) (lf 14027432077) (lf 1990771)) (node (lf 114909770817679) (lf 797232803100295312) (lf 48934106488855) (lf 68727329235005)) (node (lf 48932092911641) (lf 8120639543) (lf 68725987057749) (lf 3252619)) (node (lf 123705863938201) (lf 4026990640) (lf 132506789404873) (lf 128657222615126))) (node (node (lf 1138699) (lf 7315267629) (lf 6510223377) (lf 1099011914909499570)) (node (lf 3422740499) (lf 100617462112403) (lf 1777753) (lf 3285391)) (node (lf 7969822190145161576584) (lf 1116994424628740264) (lf 1843415) (lf 138548129792016)) (node (lf 30239724199943) (lf 5839052807) (lf 59380809351210) (lf 136355146301546))) (node (node (lf 95117487743115) (lf 26391433527334) (lf 5839167571) (lf 136905641320629)) (node (lf 1220629) (lf 7852204085) (lf 119311441764505) (lf 3244331)) (node (lf 51129505521691) (lf 103366643826858) (lf 15101206689) (lf 126454307012636)) (node (lf 1035927981531660455) (lf 5973286921) (lf 13429734148749316948012) (lf 1035927981531660455)))) (node (node (node (lf 4764852231) (lf 8560118009301034123400) (lf 1679437) (lf 62129655578672)) (node (lf 95667176464522) (lf 7583703085) (lf 14832804051) (lf 66527433523256)) (node (lf 118209782161559) (lf 101717107957927) (lf 6174687306) (lf 3318163)) (node (lf 18143888220177) (lf 139100906021021) (lf 127008828350631) (lf 128655075131446))) (node (node (lf 92918464454791) (lf 129205167055019) (lf 8707854109071898132620) (lf 63228563054643)) (node (lf 97317584773257) (lf 1080961228892078224) (lf 48384350666774) (lf 68726725247036)) (node (lf 88520954929289) (lf 8120639541) (lf 139103322218709) (lf 85771570872336)) (node (lf 123156108116120) (lf 32989107322912) (lf 128108608430249) (lf 128657893703776))) (node (node (lf 9597722763) (lf 11611234445) (lf 123709085556881) (lf 68727597867123)) (node (lf 5570453523) (lf 133602810945683) (lf 53332287348761) (lf 3293449)) (node (lf 3959660571) (lf 1531963) (lf 53332555800609) (lf 102264782405656)) (node (lf 10847144907794660253702) (lf 118210990497927) (lf 130307900137643) (lf 138554572243056))) (node (node (lf 95118293082253) (lf 97318524510375) (lf 63227757748243) (lf 139104933028053)) (node (lf 99516339658901) (lf 12685058227) (lf 136903762043081) (lf 3162419)) (node (lf 121506840682651) (lf 1548349) (lf 194620672491619) (lf 138548935098396)) (node (lf 1384489) (lf 13490512009) (lf 139104127639757) (lf 1384489)))) (node (node (node (lf 10134560903) (lf 32438747488267) (lf 7315529805) (lf 132507057856689)) (node (lf 26940249612303) (lf 91882494582086001678942224) (lf 16443449557) (lf 136904835801273)) (node (lf 963853893275631750) (lf 101167352135830) (lf 1810525) (lf 3178857)) (node (lf 53328528777233) (lf 1135011022429913260) (lf 127558852591782) (lf 138550679928886))) (node (node (lf 110512261111943) (lf 1053937981860438154) (lf 5369282574) (lf 63228495937586)) (node (lf 6493974569610265067656) (lf 63225878454323) (lf 119311441748119) (lf 139104127525053)) (node (lf 101715094446217) (lf 101717107974297) (lf 139103322218653) (lf 102264245534736)) (node (lf 1417385) (lf 1745097) (lf 136904835670185) (lf 138553498501216))) (node (node (lf 10403045515) (lf 15906250925) (lf 132505178546321) (lf 68727329415221)) (node (lf 14161191059) (lf 133603213598867) (lf 66526963769429) (lf 3326241)) (node (lf 102814874558611) (lf 32989308665898) (lf 53332488683552) (lf 131951596797976)) (node (lf 100616656707719) (lf 117661167575174) (lf 129758144315562) (lf 100616656707719))) (node (node (lf 774704907479523466) (lf 96768768688294) (lf 118211795902611) (lf 1135043461982863540)) (node (lf 954862087519248530) (lf 12416622741) (lf 123709622493337) (lf 3350935)) (node (lf 88521223348365) (lf 8389107771) (lf 15705358563) (lf 1753174)) (node (lf 7046832169) (lf 15638143177) (lf 139104396091565) (lf 7046832169))))) (node (node (node (node (lf 1138823) (lf 15637749927) (lf 630859) (lf 1080994218401956012)) (node (lf 1140973575) (lf 1450033) (lf 133055269986450) (lf 66528306077785)) (node (lf 47832446984211) (lf 1499191) (lf 136903761928345) (lf 3293509)) (node (lf 6936696433977169445004) (lf 8389107757) (lf 57181517660230) (lf 1982578))) (node (node (lf 13355835527) (lf 102816082665643) (lf 13758980237) (lf 132506990543024)) (node (lf 114908697059469) (lf 132503030849681) (lf 9003002018649834406036) (lf 2072701)) (node (lf 31338296188951) (lf 66524279136309) (lf 8389369941) (lf 3277173)) (node (lf 6509830161) (lf 4094107681) (lf 66528037642281) (lf 133053390143546))) (node (node (lf 756688309946753158) (lf 3020251149) (lf 6510223433) (lf 134156727894226)) (node (lf 7674638256168252833928) (lf 11289920813158069854226) (lf 14430134423) (lf 3162371)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 1135030266232471708) (lf 131951059927056)) (node (lf 30239724216359) (lf 6912811079) (lf 1117024664621220008) (lf 138553901154406))) (node (node (lf 13624500363) (lf 1433647) (lf 1080987069898653840) (lf 13724936103172250435636)) (node (lf 14161240211) (lf 3825639475) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 102264984453258) (lf 103916399648923) (lf 15101304993) (lf 102265050841116)) (node (lf 127005338427527) (lf 5973286983) (lf 68726792478797) (lf 127005338427527)))) (node (node (node (lf 1105927) (lf 12416524425) (lf 13691871370) (lf 62129722695729)) (node (lf 96216999387275) (lf 7583703087) (lf 7852499029) (lf 66528238960728)) (node (lf 118207768879251) (lf 30790016974870) (lf 6241804363) (lf 3342675)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 128108608643271) (lf 136351119769646))) (node (node (lf 7305658333200028598407) (lf 129205167038635) (lf 15906611405) (lf 64329148555347)) (node (lf 97316510998665) (lf 1080961229026328744) (lf 47834326425623) (lf 68727262249052)) (node (lf 3246879176145877778452) (lf 66524279136297) (lf 68725987057741) (lf 3187075)) (node (lf 123705863938193) (lf 4026990624) (lf 132506789404841) (lf 131955757547606))) (node (node (lf 1812062219) (lf 7315365933) (lf 7583965201) (lf 1099011914909499570)) (node (lf 5570224147) (lf 133602945179827) (lf 66526426882133) (lf 3293443)) (node (lf 7969822190145161560200) (lf 1116994424628740248) (lf 1835222) (lf 85772107743256)) (node (lf 56628540203047) (lf 6912794631) (lf 59380809154602) (lf 138554169589866))) (node (node (lf 95118293049483) (lf 26391433527310) (lf 7718215763) (lf 139104664576213)) (node (lf 86321931657363) (lf 4094074901) (lf 123709622509769) (lf 3309867)) (node (lf 3394471143134332141588) (lf 103366643826842) (lf 1013430876934635680) (lf 128653330300956)) (node (lf 1035923583082487942) (lf 14027399367) (lf 139104396091627) (lf 1035923583082487942)))) (node (node (node (lf 2617434119) (lf 1400875) (lf 5436448843) (lf 62129655382064)) (node (lf 95667176464518) (lf 3288670225) (lf 16443416787) (lf 136905641238745)) (node (lf 118209782145171) (lf 101717107957911) (lf 6174687258) (lf 3162467)) (node (lf 2214830105) (lf 139100905971869) (lf 127558852821190) (lf 131953610063926))) (node (node (lf 110510650499207) (lf 129204361715851) (lf 5436432399) (lf 63779392733266)) (node (lf 114909770817673) (lf 1466419) (lf 47834259308566) (lf 139104664527069)) (node (lf 101715094462601) (lf 3825541145) (lf 123709890928797) (lf 1179664)) (node (lf 123156108116112) (lf 696397) (lf 136905372803273) (lf 131956428636256))) (node (node (lf 10403029131) (lf 15906218155) (lf 132505178579089) (lf 66528306159701)) (node (lf 10134659219) (lf 102816619585683) (lf 66526426882121) (lf 3162391)) (node (lf 3959644179) (lf 33539064487963) (lf 53332555735073) (lf 123155503644696)) (node (lf 100617059377319) (lf 127007083520135) (lf 129207851638955) (lf 138554706460786))) (node (node (lf 112710479126669) (lf 97318524510351) (lf 7718199315) (lf 139104933028021)) (node (lf 117108525703317) (lf 12148170901) (lf 119311441666201) (lf 3277107)) (node (lf 103914386186389) (lf 4094124085) (lf 194621209362531) (lf 1425454)) (node (lf 3288670247) (lf 14564335817) (lf 139104127639725) (lf 3288670247)))) (node (node (node (lf 11208302727) (lf 58827831894059) (lf 7315628109) (lf 132507057660081)) (node (lf 44532435656719) (lf 97318524526737) (lf 14564368533) (lf 136905574121688)) (node (lf 963870386017198226) (lf 101167352037526) (lf 6510321749) (lf 3211625)) (node (lf 6509830173) (lf 1135011022429913244) (lf 127008761233574) (lf 123157785346106))) (node (node (lf 92919001391241) (lf 1053944578930204810) (lf 4966629390) (lf 134706483716307)) (node (lf 7674566190327676371080) (lf 32439284424723) (lf 14564384967) (lf 139104597410012)) (node (lf 119307280490633) (lf 136901614297269) (lf 139103053717661) (lf 117657408552976)) (node (lf 1482921) (lf 1745101) (lf 1117024664621465800) (lf 128658296356966))) (node (node (lf 11476787339) (lf 12684992653) (lf 132506252353681) (lf 68727597867093)) (node (lf 10403111059) (lf 837769598330101906) (lf 53332287332377) (lf 3178789)) (node (lf 102814874558603) (lf 32989308665882) (lf 53332488618016) (lf 133051108442136)) (node (lf 127005875314855) (lf 126457260597382) (lf 1062978719843958954) (lf 127005875314855))) (node (node (lf 918828891648401546) (lf 792729753094504590) (lf 133604958691475) (lf 1117027414004367540)) (node (lf 1237015) (lf 16443187381) (lf 136903762026649) (lf 3178821)) (node (lf 103914654638229) (lf 68723570860061) (lf 16242229475) (lf 1835104)) (node (lf 7046897705) (lf 14564270217) (lf 132507057627309) (lf 7046897705))))) (node (node (node (node (lf 1204359) (lf 12416589993) (lf 876619) (lf 1135037413930401964)) (node (lf 3154255887) (lf 3288719405) (lf 1744981) (lf 66528306077753)) (node (lf 47832446984199) (lf 31339772796967) (lf 8265118743802991411352) (lf 3342661)) (node (lf 8117288054694580748428) (lf 8389107741) (lf 57181517660198) (lf 2031736))) (node (node (lf 11208417415) (lf 96218878664843) (lf 14832771277) (lf 132506722107568)) (node (lf 88520417992841) (lf 132503030833297) (lf 1761367) (lf 68727329366109)) (node (lf 48930482233367) (lf 3825655849) (lf 8389369933) (lf 3309941)) (node (lf 10625756950164750401552) (lf 4094042145) (lf 13282160193960348811304) (lf 136351925076026))) (node (node (lf 900812294115631238) (lf 7315234859) (lf 7583965257) (lf 134156727894194)) (node (lf 1204243) (lf 11289920815357093109778) (lf 14430036119) (lf 3187075)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 1135030266232406172) (lf 133050571571216)) (node (lf 56628003282983) (lf 56630687899719) (lf 1925227) (lf 131957099724906))) (node (node (lf 7453250302387237781643) (lf 26941189349415) (lf 1080987069898621072) (lf 139104933028083)) (node (lf 14161436819) (lf 4094074931) (lf 123709622509781) (lf 3326245)) (node (lf 1286173) (lf 103916399583387) (lf 15101272273) (lf 117658213859356)) (node (lf 127005875298439) (lf 5973352521) (lf 68727060930637) (lf 127005875298439)))) (node (node (node (lf 2617319431) (lf 15637881001) (lf 128656552321162) (lf 62129722499121)) (node (lf 96216999387271) (lf 62125695688721) (lf 6241820693) (lf 66528238960696)) (node (lf 100615582834823) (lf 30790016876566) (lf 6241804315) (lf 3211609)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 128108608643239) (lf 102266795671606))) (node (node (lf 9740205152083657170950) (lf 129204227498123) (lf 14832738445) (lf 64329148555315)) (node (lf 114908697043081) (lf 1080961229026328720) (lf 48384350765126) (lf 68727262249020)) (node (lf 84122774184073) (lf 66524279136281) (lf 68725987057693) (lf 3219847)) (node (lf 123705863905425) (lf 4026925088) (lf 136904835915977) (lf 138552827412566))) (node (node (lf 2885902347) (lf 11879686315) (lf 62128917192721) (lf 133605831098546)) (node (lf 3422773267) (lf 102816485367955) (lf 48934106603545) (lf 3326211)) (node (lf 1269787) (lf 1116994424628641944) (lf 1843297) (lf 1245208)) (node (lf 56628003266567) (lf 12027736550504451858438) (lf 58830449360938) (lf 133057014022256))) (node (node (lf 112710479093899) (lf 26391433494542) (lf 7718232147) (lf 139104664576181)) (node (lf 99516071190675) (lf 7852236853) (lf 136904298930391) (lf 3211569)) (node (lf 88521223397525) (lf 103366643761306) (lf 1859683) (lf 131951865233436)) (node (lf 1035927981128999046) (lf 14564270279) (lf 132507057873101) (lf 1035927981128999046)))) (node (node (node (lf 4764917767) (lf 32438747504683) (lf 6241755211) (lf 62129386946608)) (node (lf 95667109314694) (lf 7583703081) (lf 14295916693) (lf 136905641238713)) (node (lf 118209782145159) (lf 100617327796375) (lf 6174621722) (lf 3309923)) (node (lf 53328528777241) (lf 139100905906333) (lf 127558852821158) (lf 133053121708086))) (node (node (lf 92919001325703) (lf 129205167022219) (lf 5369315398) (lf 63779392733234)) (node (lf 114910844559497) (lf 32439284441139) (lf 14564384979) (lf 139104664527037)) (node (lf 101715631349909) (lf 8120639529) (lf 139103322218701) (lf 95667175669776)) (node (lf 123156108083344) (lf 178126521466952) (lf 136905372803241) (lf 133055940280416))) (node (node (lf 11476770955) (lf 12685025453) (lf 132506252353737) (lf 66528306159669)) (node (lf 10403094675) (lf 133603213631667) (lf 48934106505241) (lf 3244315)) (node (lf 3959644171) (lf 33539064422427) (lf 53332287299617) (lf 126454038577176)) (node (lf 96218610196615) (lf 127008023044231) (lf 129758144512202) (lf 138555109113976))) (node (node (lf 112711552868493) (lf 96218744414351) (lf 12470512451469814947858) (lf 136905641074869)) (node (lf 810733705035423890) (lf 16443154611) (lf 136903762043033) (lf 3309875)) (node (lf 121506572230805) (lf 4094124077) (lf 194621209395299) (lf 1490998)) (node (lf 7046766631) (lf 15638077641) (lf 130307900154029) (lf 7046766631)))) (node (node (node (lf 13355786375) (lf 58827026554891) (lf 14027432139) (lf 132506789224625)) (node (lf 44533509398543) (lf 132503030849709) (lf 16443482325) (lf 136905574121656)) (node (lf 963870386017198214) (lf 100617260679318) (lf 6510321741) (lf 3244397)) (node (lf 2214797329) (lf 1135011022429847708) (lf 1908841) (lf 126456320278586))) (node (node (lf 110511187435657) (lf 1417261) (lf 1712209) (lf 134706483716275)) (node (lf 7674638247921714299016) (lf 63225878470707) (lf 14564384919) (lf 139104597409980)) (node (lf 119309428007061) (lf 101717107875993) (lf 139103053652125) (lf 123154966773776)) (node (lf 1482925) (lf 14228750536) (lf 1117024664621465768) (lf 131956831289446))) (node (node (lf 13624270987) (lf 15906349229) (lf 1080987069898653896) (lf 68727597867061)) (node (lf 12013723795) (lf 1089971177462849682) (lf 66526963769417) (lf 3195173)) (node (lf 85772310036618) (lf 32989308600346) (lf 53332220182560) (lf 136349643374616)) (node (lf 127004935774343) (lf 126458200121478) (lf 129207784521898) (lf 127004935774343))) (node (node (lf 918828892453707914) (lf 96768768688270) (lf 133605092909203) (lf 1135041812513849524)) (node (lf 47830433718291) (lf 12685058197) (lf 136904298930377) (lf 3195205)) (node (lf 121508719763613) (lf 4094074909) (lf 16242262243) (lf 1884262)) (node (lf 11879653543) (lf 15638012041) (lf 139104127393965) (lf 11879653543))))) (node (node (node (node (lf 1204363) (lf 11879653513) (lf 614411) (lf 1135039063399170220)) (node (lf 3154239499) (lf 3288719401) (lf 6241853525) (lf 66528305946681)) (node (lf 10256777027746147745798) (lf 30239992635415) (lf 9150562459341049888920) (lf 3342663)) (node (lf 8117414157133615939732) (lf 95509714816837451367415836) (lf 57181517430822) (lf 2064508))) (node (node (lf 13355901063) (lf 129204361732267) (lf 15906513101) (lf 1085497268139327664)) (node (lf 114908697059465) (lf 132503030800529) (lf 48934106587159) (lf 68727329366077)) (node (lf 48932092846103) (lf 3825655833) (lf 8389369885) (lf 3342709)) (node (lf 88521223381137) (lf 3825606689) (lf 136905372803303) (lf 138550948364346))) (node (node (lf 900812294652502150) (lf 4094042157) (lf 7584096337) (lf 134156727763122)) (node (lf 1812127763) (lf 102816619602099) (lf 972895731106496662) (lf 3227907)) (node (lf 7969822186296669536392) (lf 833265998702641304) (lf 1135028616360984732) (lf 136349106503696)) (node (lf 56628540153895) (lf 6912925767) (lf 59380809351242) (lf 133056611369066))) (node (node (lf 86321394720907) (lf 26941189316623) (lf 1728595) (lf 136905641320661)) (node (lf 7748434236364146507923) (lf 7852171315) (lf 136903762043093) (lf 3162407)) (node (lf 33537319477275) (lf 102816351084699) (lf 15101272225) (lf 123155772080156)) (node (lf 819750800968704134) (lf 7047159881) (lf 68727060930605) (lf 819750800968704134)))) (node (node (node (lf 1543626759) (lf 15637749897) (lf 15705137290) (lf 62129655578704)) (node (lf 79174434898054) (lf 3288702993) (lf 14564368595) (lf 66528238829624)) (node (lf 118207768879239) (lf 30239925518358) (lf 6241738779) (lf 3178845)) (node (lf 1318945) (lf 139100906021037) (lf 128108608413863) (lf 123157516910646))) (node (node (lf 84122371432583) (lf 102816082649227) (lf 15906480269) (lf 64329148424243)) (node (lf 114910844559501) (lf 1080961229026295952) (lf 48384350765078) (lf 68727262117948)) (node (lf 119307280507029) (lf 3825639449) (lf 105181121531399715324264476) (lf 83572547584016)) (node (lf 88521156264080) (lf 3758489632) (lf 136904835915945) (lf 126458870415456))) (node (node (lf 5033517067) (lf 12684992683) (lf 132506252353741) (lf 2007157)) (node (lf 5570256915) (lf 133603213615283) (lf 66526963769431) (lf 3350935)) (node (lf 1946378251) (lf 1116994424494424216) (lf 53332555800657) (lf 100065759117336)) (node (lf 56628540137479) (lf 127008023060679) (lf 130307900334251) (lf 136355548954736))) (node (node (lf 112711552835723) (lf 25841342136334) (lf 5839151123) (lf 134706483601589)) (node (lf 117108257235091) (lf 12416622771) (lf 123709622509721) (lf 3244337)) (node (lf 103914654638235) (lf 102816283967642) (lf 63229100089443) (lf 133051376877596)) (node (lf 1035927981531652230) (lf 15638012103) (lf 132507057873069) (lf 1035927981531652230)))) (node (node (node (lf 9597689991) (lf 58827831877675) (lf 6241787981) (lf 132507057856721)) (node (lf 1187857) (lf 7583703057) (lf 14832836821) (lf 136905641107641)) (node (lf 819738705199775878) (lf 101167352135846) (lf 5503533082) (lf 3342691)) (node (lf 2214830097) (lf 851282596235411612) (lf 1044962122311188646) (lf 136351656640566))) (node (node (lf 110511187370119) (lf 837765199746654346) (lf 5369315342) (lf 63779392602162)) (node (lf 114910844690577) (lf 63225610018867) (lf 119311441748167) (lf 139104664395965)) (node (lf 119307817394325) (lf 8120639513) (lf 123709890863261) (lf 100065222246416)) (node (lf 160532187676712) (lf 1679561) (lf 132506789159081) (lf 136354475212896))) (node (node (lf 13624254603) (lf 11879686285) (lf 123709085524113) (lf 68727329415253)) (node (lf 12013707411) (lf 133602945163411) (lf 66526426882073) (lf 3293473)) (node (lf 10404224881745549475850) (lf 32439015923739) (lf 53332488683600) (lf 128653061865496)) (node (lf 127005338443943) (lf 126458200129735) (lf 129758144512170) (lf 127005338443943))) (node (node (lf 112711552966797) (lf 792729753094504590) (lf 133605092925651) (lf 139104664330421)) (node (lf 954862087250813074) (lf 12685090997) (lf 136904298930389) (lf 3277117)) (node (lf 103914386186381) (lf 4094124061) (lf 133606435250403) (lf 1523770)) (node (lf 3825606697) (lf 14027399305) (lf 139104396091597) (lf 3825606697)))) (node (node (node (lf 10134610055) (lf 10994520702001000833034) (lf 14832738507) (lf 132506990739664)) (node (lf 2951695242168969052172) (lf 97318524493969) (lf 14832803989) (lf 136905573990584)) (node (lf 963870385950048390) (lf 1515577) (lf 8389402717) (lf 3309933)) (node (lf 53328528744465) (lf 1135011022027194524) (lf 66528037642343) (lf 128655343566906))) (node (node (lf 110512261177481) (lf 3288703019) (lf 6510223437) (lf 134706483585203)) (node (lf 7674638256168252850316) (lf 63225610002451) (lf 119311441649815) (lf 139104597278908)) (node (lf 119309428007049) (lf 136901614297257) (lf 1135030266232471756) (lf 126453501706256)) (node (lf 12081004712) (lf 1630279) (lf 1080992019110232232) (lf 133056342933606))) (node (node (lf 11476885643) (lf 15906218125) (lf 1008921229187940496) (lf 13724918087124272185396)) (node (lf 14161207443) (lf 1089973376486105234) (lf 53332287234073) (lf 3227941)) (node (lf 102265051635858) (lf 32438948806682) (lf 15101305049) (lf 138548666662936)) (node (lf 100617059360903) (lf 1646665) (lf 1941613) (lf 100617059360903))) (node (node (lf 1171471) (lf 96768768655502) (lf 117661972979858) (lf 1135043461982617780)) (node (lf 47830433718279) (lf 16443220149) (lf 123709622395033) (lf 3227973)) (node (lf 121506572181645) (lf 8389107765) (lf 1892455) (lf 1917034)) (node (lf 12416524455) (lf 8560262142083443769480) (lf 1135039063399416012) (lf 12416524455))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cd614b828b0e69 0xef23ebc4470869 0x167c3db47d987e6 0x13843aa47db8f5e) (w 0x1ecc27087588fbb 0x36c1b547df8f9e 0x1f043ee87ae8fc3 0x1f8e2bb85928fbb)) (q (w 0x1a2a3f2c4f30779 0xcdc34747e78b3e 0x1e0422687328fd3 0x1c0c38886e28fd7) (w 0xc623f6c3b5036e 0x1fc618e87ef83fe 0x1f623f9c2030b85 0x10c41de47f5883a))) (q (q (w 0x1fe611882808fef 0x1fee08681df0635 0xda23fec63b0ba9 0xa2c1d747ff85aa) (w 0x200e290876c9003 0x1ddc402c21b04d5 0x1a2430a48078ee6 0x202e1d7855d1013)) (q (w 0x1bc2406c2d90011 0x6dc16186db0e56 0x1bc619483088587 0x19fa407c3790751) (w 0x6c023481185f6 0xa41e781ea9027 0x205e1f583da902b 0x176240cc29d0c41)))) (q (q (q (w 0x17bc40dc27d00ba 0xb6a40ec227053a 0x94c35e481f85de 0x17ac30f4821849e) (w 0x209627a86a09047 0x191a413c5010d41 0x16cc34d48298cca 0x20b618f814a9057)) (q (w 0x20be0ac815b0011 0x20c629a85310779 0x9e23f2c4e90fc9 0x1c0af483383c2) (w 0x78418e415f82c2 0x20d627a869e82c3 0x1eda41bc203037d 0x1bca41cc78f0652))) (q (q (w 0x1b2637082c50d92 0x1b92379c6fb0769 0xa02367c1b70d9e 0x199434f46e580b2) (w 0x1a8433488369077 0x17c1b448378d3e 0x8c413c483d86d6 0x210611885d8907f)) (q (w 0x175a421c6650c89 0x115441848458aee 0x1a6a423c7870f02 0x17dc31148498cca) (w 0x213623687829097 0x213e0eb85ab0b31 0xa02428c1e10b31 0x11b43df485383c2))))) (q (q (q (q (w 0xde41bb87708f7f 0x215e1c283ac90ab 0xdb242cc59f0b0d 0x3e2372c22f0dca) (w 0x5d606a849f02ea 0x1e0c42dc56f0efd 0x217e2b787b090bb 0x9f2430c2f301f1)) (q (w 0x205c3124863845e 0x14f41ca818a90cb 0x21a6101862490cf 0x188c31083f50b81) (w 0x424169831890d7 0xfcc1fc862490db 0x1842ec857c90df 0x1d9c29387b890e3))) (q (q (w 0x93c12e85d890e7 0x21de213860690eb 0xdec43cc21b06b9 0xd340dd834a90f7) (w 0xd3614483ae8697 0x21f602a805b0171 0x189431084270c09 0xd22440c20d10ff)) (q (w 0x7a2441c1b9037a 0xacc1b4488583fe 0xbdc1b548878426 0x9340df488985de) (w 0x223639586c29117 0x223e0db80010db6 0x1e12448c4e10d1d 0x126c07c48938ca2)))) (q (q (q (w 0x224e4498786912b 0x1b0e36286c30001 0x8ea362c6510c6d 0xca43ae4897849a) (w 0x86c3c5475d864e 0xcb43a6478b8f4a 0x226e32886ae9133 0x162244ec32d1121)) (q (w 0x1842ee489f8396 0x1742ee48a180be 0xca41d748a380b6 0x229e2cf8690914b) (w 0x22a632783710d7d 0x19ea455c5eb0d75 0x193c35f48ad8932 0x1aea458c519115f))) (q (q (w 0x9f2459c6c105fe 0x19ea45ac24f04aa 0x22de36086bb05fe 0x172a45cc2bd06b5) (w 0x177c35d48bb8436 0x22fe32786bc917b 0x1b02460c61b0c05 0x23161b888c38bbe)) (q (w 0x187a463c3fb0421 0x127436048c98b52 0x1bec39587089197 0x23362ce85828e13) (w 0x233e1f883ef0421 0x1d0a468c4d7114d 0xa2c3c4c7890512 0x1cd43c448d384c6)))))) (q (q (q (q (q (w 0x1e262f086b08e6b 0x7aa46ac5e10c25 0x125c1de47ef8fde 0x23660de82b091af) (w 0x187c31182090b81 0x139427583bc91b7 0x13ae27e83bc89cb 0xef246ec1b9069d)) (q (w 0xbec33e48df8922 0x1a3a470c69b0d42 0x239632888e389ae 0xab615781b90559) (w 0xd1a157c64f0d35 0x8342df48e785de 0x1a82474c69b0d3e 0xc72475c2050412))) (q (q (w 0x223437d48ed8fde 0x223a446c3b50002 0x19fa477c2b50576 0x23ce35b88f185fe) (w 0x191247ac4550779 0xb5418e48f78ada 0x23ee16a836e91f3 0x1a6a47ec4990d75)) (q (w 0xfc1de48ff8b72 0x240e1f683d89203 0x150e2a183bb0a89 0x190a226c44d0ab9) (w 0x13c434d4545893a 0x83434f49058b72 0x1b240db49078d36 0x44c08a80088d93)))) (q (q (q (w 0x242e16a864c9213 0x1a3a486c2c90631 0x147c288490f8ca2 0x100c203888c9223) (w 0xfd41f585989227 0x245e2bb8642922b 0xeaa48cc25d037d 0x10ac302491b870a)) (q (w 0x17341ab8638923b 0x247e2f085c686af 0xef2490c5a70c49 0x1892491c4ff09f2) (w 0x1a44492c2830b3a 0x13aa493c337075e 0x113c47a44eb89ee 0x187c12c891c91eb))) (q (q (w 0x8940df49298c4a 0x78c0eb80091257 0x18842fd83bc925b 0xbfc1b4492f90de) (w 0x1384348493185ea 0x5c02349338b3e 0x145249ac0c3017e 0xb5432249378a3e)) (q (w 0x24ee1d286b09273 0x24f60df85f30cfd 0x24fe32782b30c8d 0x23ea4a0c4470c1d) (w 0x16ac2ca4943846a 0x15724a3c1db128b 0xf1c25849498886 0x253612982369297))))) (q (q (q (q (w 0xc6a4a7c3db098d 0x15624a8c1d9067a 0x1c141da49538a3e 0x25561dd840a8e0b) (w 0x6fc30381dd1289 0x255e0d083aa928b 0x185c34d495986f2 0x257611a880c92b7)) (q (w 0x183a4afc007046d 0x6842ac4961887a 0x25961a0869e92c7 0x1afa4b3c37b06b5) (w 0x111c30949699062 0x25b601281ea92d7 0x25b24b7c3170632 0x25b618b83190376))) (q (q (w 0xed4389872b0df5 0x25c62cf85828df7 0xc624b9c2050635 0x9c18e497581be) (w 0x7fc35049778b36 0x16524bcc5af0b2a 0x19124bdc5af03b6 0xf624bec6690596)) (q (w 0xed24bfc40b0006 0xa41ec46ff8dfe 0x260e2c989818b2a 0x1fce2c987f30b35) (w 0xb6a4c2c2ff06d5 0x169c34d498786c2 0x262e33286ba9313 0x263610984010bb1)))) (q (q (q (w 0x16fa4c7c3bf098d 0x193c35749918406 0x19a416586469327 0x265e07b8184932b) (w 0x190a381c7030769 0xbd433f49998ada 0x188a4cdc6430c9a 0x11a4489499d88a6)) (q (w 0x1c241da499f88de 0x268607984a28e13 0x175c2ea80630815 0x269629886ba9347) (w 0x3ec26349a78cd6 0x54428949a9877e 0x26b641886ba9357 0x8da4d7c3c70869))) (q (q (w 0x1a2a4d8c361049e 0x37400449b38b3a 0x26de2d3861e936b 0xc5a4dcc3bf0871) (w 0x102a4ddc319004a 0x80440949bd80c2 0x218606b88609027 0x219a479c49d11e5)) (q (w 0x4344a8486780ee 0x1b2e365800092a3 0x2366c6cd0001 0x1b6c0db40018d8e) (w 0x1b6e36e81b68d8f 0x6da36ec6df036d 0x1b8c0db46df8dc2 0x1b8637e83b4836f))))))) (q (q (q (q (q (q (w 0x1c4a1dac7010769 0x1cac36946e38e56 0x1b9e39586e68da7 0x1b8236dc72d0db5) (w 0x1ca400046e18e5a 0x1b7639486dc8003 0x1b7a37ec7290dfd 0x1c841da46df8e42)) (q (w 0x1b4638886d0876b 0x1b2a36bc7110dad 0x1c4438146cb8e22 0x1b6637c86d88dff) (w 0x2302366c6f90d99 0x17c43846f9884e 0x134c26586fe8e03 0x1c460f282da8e07))) (q (q (w 0x39400483d508fd 0x1c8612781be8e27 0x1892394c405135d 0x181412c81b90b82) (w 0x5444b3472b91b6 0x21c6189881e8e5b 0x188a460c01b03d5 0x17dc4d649678856)) (q (w 0x11fc0728644935f 0x1406f88ec937f 0x270e127839e9383 0xd3a4e2c05f02b9) (w 0x93c11c49c783fe 0x38c4e4c36f06d6 0x1b2c37a49cb800e 0x27361e384ac8deb)))) (q (q (q (w 0x15124e7c5f711b5 0x124c32645458922 0x96430249d18c8a 0x180a4e9c61f0c4a) (w 0x26944eac6bf04ba 0x275e02a8184934b 0x1ac24ecc3830d9d 0x1fca4edc37b0a4e)) (q (w 0x199c4c449dd877e 0xf241e0888c93bf 0x278e2d087ec93c3 0x15aa4ccc4671331) (w 0x37c23f49e58356 0x27a633f864693cf 0xeba4f5c83d0471 0x119c32349ed8506))) (q (q (w 0xc640ed834e93df 0xacc47b49f191f2 0x27ce2c6831691ef 0x169c49449f58d3a) (w 0x27e614183ac93ef 0xc5a4fdc5a70c4a 0x13dc4ef49fd83fa 0x20c1e5843893ff)) (q (w 0x280e23989129403 0x1abc396862f0a25 0x1cb623685128c5f 0x1afa502c5df0ba9) (w 0x94c3034a078722 0x22505c5dd1413 0xcb43474a0d8042 0x28461e08912941f))))) (q (q (q (q (w 0x1c7a509c5eb1345 0x92c38fc5e90dfe 0x1b6c38d85a4942b 0x28660868142942f) (w 0x1fb250dc10f0011 0x18522f3c5e70bca 0x17843074a1d8506 0x27564ea86ba943f)) (q (w 0x1a7a510c5a71305 0x288e357831f0c9e 0x18ba512c3790759 0x160a317c52702a2) (w 0x3944e04a27878e 0x28a617f86c09383 0x6340c480d501ed 0x28b620285109457))) (q (q (w 0x28be4d1841f0ba9 0x6fa518c19b0ab1 0x1c2423a4a3384aa 0xf3600883cc8e13) (w 0x169251ac4470aad 0x14f41de41fb83f6 0x9543604a378a76 0x19ac23b89a09473)) (q (w 0x23f624b88fc9477 0x28f615382a5037d 0x1a3247ec8fd116d 0x28fe2d1861503ee) (w 0x164a2f4c71d0bd1 0x164a38ec3cf0b52 0xfac30f4a41879e 0xfd43104a4387de)))) (q (q (q (w 0xf3421a4a458c46 0x15dc4cd43cd886e 0x12c4007843a948f 0x15dc2ea4a498792) (w 0x19ac23b86429497 0x293e3368644949b 0x10d2528c1db0635 0x103220ac417082a)) (q (w 0x7f40df440d8842 0x1a2c0fd868e94a7 0x295621180ba83f7 0x51a52bc03b0421) (w 0xfbc2ca4a5990c2 0x18fc1b54a5b8b36 0x20444b64a5d8d7e 0x1ff4455496d8cfe))) (q (q (w 0x107c4d147fd8bd6 0x1af252fc5771496 0xbc416e4a618c7a 0x29961b7836d14c7) (w 0x299e1f983f91045 0xdb2534c63b0d79 0x29b611a8a6b82b6 0x29be087810b0011)) (q (w 0x203a534ca691345 0x11fa538c295066a 0x1aba539c40b000e 0x3944e54a758d0e) (w 0xcd414a83a89397 0x1abc32e865b0bce 0x8ac3034a778d62 0xdb253cc5dd0baa)))))) (q (q (q (q (q (w 0x17943074a7b8456 0x16a44e94a7d8882 0x17dc45b4a7f876e 0x2a0e327868e9503) (w 0x208c4d185a90af5 0xa5c30a4a858bd6 0xb5418b4a878896 0x52c06980f89513)) (q (w 0x22a41d540d38292 0x10ac50448a98d1e 0x156a504c5d50bba 0x27ee4fd8a8b887a) (w 0x88636e86e90441 0xc22374c4470ab5 0xa40f34a8d874e 0x2a462fb86ba951f))) (q (q (w 0x2a3e2ca8a8f0b25 0xc7418d82ef05bd 0xc7c264869e9527 0x2a5e1d58559152b) (w 0xef254cc5b30779 0x164a54dc4f109ce 0x16b45204a9d8b5a 0x164c1f689829483)) (q (w 0x140c27d83bc953f 0x2a8e26485589543 0x2624552c49d11c1 0x10943ec4aa78b4e) (w 0x16cc47047d9892e 0x17b430f4aa98772 0x17cc43a86c09557 0x2abe1a281be955b)))) (q (q (q (w 0xeaa558c5f10779 0xe3c3604ab386f2 0xe2c35f4ab58be6 0x38416e4ab78ce6) (w 0x2aee1b48ab986da 0x2af61dc83f511c1 0xc72502c4011409 0x163c2634abf85a6)) (q (w 0x1a8434f831b0926 0x1a7a560c3410222 0xbfc33e4ac38676 0x2b1e4bc81be958b) (w 0x2b262f983950d81 0x6fa565c56d12f1 0xcfc3504acd867e 0x1a82568c5af159f))) (q (q (w 0x17ac2da8621040a 0x2b5601d814895a7 0x2b5e2df81bb0cf9 0x268a56cc56d0bad) (w 0x23d44114adb8ada 0x2b7e1ca81be95bb 0x240a501c46b1405 0x12ec2c94ae1804e)) (q (w 0x2b9623689cc95c7 0x2b0a555c8f51555 0x8ac1b44ae78cd2 0x25e45474ae985aa) (w 0x2bb61bc89fa95d7 0xdaa577c25d0d7d 0x111c50f4af185aa 0x19a4167864695e7))))) (q (q (q (q (w 0x2bde159830895eb 0x150257cc0710171 0x19944c586bd0722 0x2bf62fc86bc95f7) (w 0x2bfe1de85f71315 0x25ba4dfc9bf0c85 0x15dc5204b0185aa 0x18be1bd862e9607)) (q (w 0x1fb2582c5ed0779 0x1b6c3764b0783e6 0x124c1de46db8532 0x16d42d381ea8ddb) (w 0x18e417386629613 0xa9431142e78c66 0xbd44c246638bde 0xef42f888b6930b))) (q (q (w 0x2c361dc85409617 0x2c3e14882950d9d 0x197a588c2e30585 0x235a589c6ff0e4a) (w 0x16742cc4b15883e 0xbb42448b12962f 0x2c6e33386429633 0x2c643554b1d88ee)) (q (w 0x15e44df4b198d62 0x2c861028624963f 0x6c0224b238d3a 0x2c9e1688646964b) (w 0x1fca46fc41f11bd 0x2a02594c59307f2 0xd143504a818776 0x10f42ae4b2b8b5e)))) (q (q (q (w 0x2cbe1dd8602965b 0x12b2598c46d095d 0x20341b54b3388da 0x2c2e4188b0a966b) (w 0x26fa59bc2b3062d 0x19cc34f4b398d66 0x2cf633986be9677 0x1aea59fc7d90d35)) (q (w 0x19b435e4b418be2 0xef4215861e9687 0x187c34986ba968b 0xb043614b478bee) (w 0x2d2612c86bc8583 0x1a745a5c4990cf9 0xfe410485c2969b 0x197432d85e6969f))) (q (q (w 0x2d4e211807a96a3 0x1a325aac5770fe5 0x37c0044b579072 0x8bc1b64b59804a) (w 0x2d76109826a96b7 0x1e5a5afc3770759 0x8c41b74b61866e 0x2d962cf861496c7)) (q (w 0x254a5b3c05f0011 0x15dc2ee4b6989c2 0x2db61bd86b096d7 0x179a5b7c4e10f2d) (w 0x15625b8c5a10b46 0xcdc1d54b7389c2 0xcc41bf83aa96eb 0xeac17486ae96ef)))))))) (q (q (q (q (q (q (q (w 0xa1c3634b7986fe 0x14cc1de4b7b850a 0xcbc1d54b7d8a6e 0x114c4254b7f86e6) (w 0xa1414381b69097 0x2e0e0d981409703 0x2e1624c848f0c85 0xdb25c3c08d04fd)) (q (w 0x186c13e4b898462 0x2e125c5c2311082 0x187413f4b8d8aee 0xa7413e4b8f8b1a) (w 0x2e4e247847e9723 0xa025cac2f10d7d 0x13aa44bc27f112e 0x16525cbc4f71556))) (q (q (w 0x123c4f34b9983ae 0x175c210840a93cf 0xb641b54b9b8bba 0x62406a818c973b) (w 0x83c1fe8934973f 0x9643604ba18186 0x80c0f64ba384aa 0x292c2bb8a0a974b)) (q (w 0xb3c33486449417 0x2ea64cc891e974f 0xda25d5c1d704f1 0x188a5d6c36d01c2) (w 0x96c03d4baf84aa 0x21ea5d8c185030e 0xdec3b0487b82a2 0x2a96552869a9767)))) (q (q (q (w 0x23a25dac1b51761 0x21aa56bc8e115ae 0xa025dbc1b9053a 0x107422f4bb98382) (w 0x954178839e9777 0x190c17a82da977b 0x8bc5324bbf8c9a 0x2f0e14b8a249783)) (q (w 0x18825e2c1e10635 0x80c0f34bc784a6 0xeb25e4c5930b36 0x2f225e5c377032e) (w 0x25342ea4bcd879e 0x714447494d8bba 0x10ac2a041c5839a 0x1ce25e7c6bf0d7a))) (q (q (w 0xaf431b4bd1851a 0x2f562ef85d897a7 0x2f5e350859d0c21 0xd625ecc2bd0611) (w 0x1adc5624bdb84ca 0x2f7e12e860697bb 0x2f8601080230b35 0x2f525f1c2891449)) (q (w 0x135c3f44bd58426 0x2cde0e08b3697cb 0x1b025f3c26906b2 0x21bc5824be98bfa) (w 0x2fae2c781ea960b 0x6fa5f6c8cd0d35 0x15bc31a4bef84c2 0x2fce332893897e3))))) (q (q (q (q (w 0x176a5fac5b30c3d 0x1af420f82f1130e 0x26fa2edc5f10d76 0x190c07285db1536) (w 0x176e5c286650c8a 0x6fc2f9838f0d79 0x1a7c483881f05de 0x191432180e50bb6)) (q (w 0x10842ee45db8cca 0x12d44df49878bae 0x2fe6145826a97ef 0x2fe45fdc0850e65) (w 0xf1c21c4bf98f02 0x2ffe223861497fb 0x1852600c3d70055 0x25043bd4c038896))) (q (q (w 0x301e225873c980b 0x572604c4470ab9 0x147c3c34c0b831a 0x2e145fb8642981b) (w 0x303e2f785d697ef 0x9742ee89bd06d9 0x6fc11589870bae 0x1a7c40f890705de)) (q (w 0x190c5fb864501ca 0xc1ec8bc8937b 0x111c21b4bf78816 0x304e0cd87609823) (w 0x261c2eb8bdf06d9 0x30561bc835897bf 0x87e10f86cb0dd5 0x9f413c80591419)))) (q (q (q (w 0x28361b68bad0dd7 0x30660df8c178446 0x306e35e849d0cf5 0xa743754c1d8d82) (w 0x77c086831c983f 0x19144e888109843 0x309602281429847 0x309e1b7824f06d5)) (q (w 0x30a62ef85730b8d 0x7fc17783110691 0x30b652d83d89857 0x1652617c5770b35) (w 0xbdc1b44c318aee 0x30d607186469867 0x30de10281ff04f1 0xe3c2f98c1b1569))) (q (q (w 0x30e61df859a9837 0x11fa61dc38f1575 0x232c33d4c3d8922 0x2bbe57786ba9197) (w 0x30fe1408227112d 0x175a620c5f9176d 0x31161138c438be6 0x9da619c2ef1865)) (q (w 0x19e2623c20503fe 0x14843b848cb9196 0x23d431247718a3e 0x312e2f586209893) (w 0x313636787170ae5 0xc72627c4050869 0xb741b74c5183be 0x315633286bc98a7)))))) (q (q (q (q (q (w 0x2e4060842900f9 0x52444a814098af 0x31662158602912b 0x177262dc2311735) (w 0x193c4f74c5d8462 0x231e1fc88c693df 0x317e1db83b90a8d 0x2e723b8c77110e5)) (q (w 0x17843bf4873986a 0x1af462c86be973b 0x9e4118887e986b 0x31862a4847e98b3) (w 0x318e5f081e304fd 0x6fc632c1d5170d 0x319e111822f0012 0x234634c08b0011))) (q (q (w 0x319e633827d18d7 0xef213bc08d04ed 0x1172636c45108ae 0x117621383f50c2e) (w 0x31be00f802504fd 0x1d84360867315bd 0x2b7e28f85210f0e 0x26d2638c253037d)) (q (w 0xc6c18b8c7398de 0x31de14e81be98eb 0x20c42a04c798542 0x31ee24e8a37084a) (w 0x93c12986c11042 0x31fe12c8c1698fb 0x89c6074c8184ba 0x1a7c1fc89909907)))) (q (q (q (w 0x26443504c858d3a 0x321433e84990772 0xfa4006802c990f 0x3436881b6801b) (w 0x3604f80a10486 0xb623183b708c9 0x1dec04fc51f0ab5 0x131c33284808143)) (q (w 0xee4050854b0f0e 0x16c0478005003e 0xa0c61b81ff04fe 0x1a5c39982890ee6) (w 0x306455987768487 0x6fc2fc825d0f0e 0x109c22f83eb0486 0xb421e86950c42))) (q (q (w 0x1ccc14487730506 0x53428b424385f6 0x131c2338a5d080a 0x7c34784cf0ef2) (w 0x9fc02d823b011e 0x1dfc0df8c3703fe 0x1dcc35985f90d6a 0xa0c1448a451896)) (q (w 0x19ec33f864f0e66 0xfa634082fb0772 0x1e1a231c3bb08bd 0x119621e80a18142) (w 0x6fc0f08c7d04f1 0x188410683490b82 0x1b46016845f0bee 0x1b441f983f507d1))))) (q (q (q (q (w 0xebc14182890ee6 0xbec399877b005a 0x1dca1f4c4650d02 0x1ccc14182890da2) (w 0x109436083710762 0xfa41f5845f0bee 0xbec016868108ca 0x1e1412183ae8763)) (q (w 0x17c1b542438762 0xec617a82ff1262 0xfa6129825904f1 0x119613f805b0475) (w 0x8140ff81b9186e 0xa2c2cf86108da3 0x322601e814294bb 0x322e1dc88f514fd))) (q (q (w 0x187c31285f914a5 0x17ac51488aa94a7 0x1af463d86c09453 0x32362d3862098f7) (w 0x1dec21e81a30ab5 0x146422c873308aa 0x2912647c5f90d82 0x323e2fc8c8f04aa)) (q (w 0x1ddc648c2891795 0xe543b08733071e 0x324e2fc8c8f18f6 0x303c64ac58d04f1) (w 0x31ec12a8621049e 0x1aec47a8671176e 0x324c3b98c8f1062 0x101421b4c978bf2)))) (q (q (q (w 0x326403f827c9933 0x10f464b8c9b8efe 0x9546498773049e 0x324e2fc8c8f18f6) (w 0x1dec64bc5210ab5 0x1ccc0cb843d1926 0x323c63d83950ec2 0x66c64b4c938bf2)) (q (w 0x324c22d877b192f 0x323c63d83950ec2 0x1af2647c5f9087a 0x2c1a649c6730716) (w 0x16142e382470826 0x137c1d783ab0ab6 0xd0c3a6819b0ab2 0x2e9c34f885d063e))) (q (q (w 0x1a6c2ce877f05c2 0x125c4c4877d0af2 0x153428c8541090a 0x20c43bd4b0782ca) (w 0x16cc51b8761160e 0x2adc21586730c4a 0x2c1e64985eb0bbe 0x1d3259fc617167d)) (q (w 0x13245508c9d92c6 0x327e28c86730d36 0x1dec41884fd0d35 0x2cfc5838619193e) (w 0x19cc55b8c930856 0x2cfe1028626960f 0x13f447f86a10d66 0x18243518831108e))))))) (q (q (q (q (q (q (w 0x68454548478b6a 0xd14102874d0c4e 0x16d448386a10d66 0x23fe423877b0a32) (w 0x327e3ec85b51641 0x1ccc0d184490ab9 0x1a743598627147a 0x23fc26487d9193e)) (q (w 0x211e423877b0b6a 0xd141b889570e99 0x16d434e86bf063e 0xbac20b87ec91ff) (w 0x15742ac8247091a 0x6841d583af0256 0x1d341ef83270202 0x2a6c55083bd0ef2))) (q (q (w 0x4ae3ba84c90bee 0x66c1d682830c41 0x1b041b883910ec2 0x2cb4313412b8256) (w 0x1d840cd83ad0506 0xbae36083710722 0x18d2246c86f0779 0x1df41598b2d90ba)) (q (w 0x12340fe8595062e 0x16d42f585f70afa 0x193c26482eb0f06 0x1994338812b0d2e) (w 0x7c42da884711fe 0xbae25e831a8257 0x1dec275844f168d 0x90a095c8470256)))) (q (q (q (w 0x18942fb83bd08b2 0x31243bd81a10c42 0xc7c1a282050e9a 0x4ac48386a10ce2) (w 0x4ae58381bf0b6a 0x1dd43be82bd1659 0x15f40ff833f0b2a 0x193c2da8ad30d42)) (q (w 0x4ac3bb86650f06 0x19cc34d4243920e 0x23fe1bb83aa891b 0x68435f8a370ec2) (w 0xd0c3a689690ef6 0x16cc339831f05ee 0x2c1e2f586bc92d3 0x19cc24689690d3d))) (q (q (w 0x4ac3bb8243037e 0x12364d784ea8487 0x85c19983c50fd9 0x105c2e483ab0b06) (w 0x1d840c9855d0ab2 0x2e141b8839310ba 0x1de43a684850d7e 0x17dc54d8aa1077a)) (q (w 0x167426486bb0bbe 0x16cc246877b05c2 0x1a4c455877f0af2 0x1d821e2c5a70efa) (w 0xf1428c8a371462 0x1a4c0df848d0ef6 0x4ac3bb85b50b66 0x1a721e2c2430992))))) (q (q (q (q (w 0x1236339841785ee 0x17dc27589630ef5 0xd0c3a685190992 0x123435e86730d3a) (w 0x211c0df448d8ce6 0x12361e28243091a 0x1dec34e831f12ad 0x17dc55084eb0e9a)) (q (w 0x211e35f86bb06e2 0x1dcc42e821b0b91 0x16542ef8c790efa 0x15f430f862514a6) (w 0x208c3bf88470cca 0x68c2ae45c98eee 0x1a7433888f50ef6 0x132451e82050e66))) (q (q (w 0x1572423c5c9087a 0x13ac3a6877b0342 0x211c31085f71542 0x6fc2e4843d0992) (w 0x12341e282430256 0x19cc20b86be8257 0x4ae1e2848d0256 0x1df2121c64b0f05)) (q (w 0x101428a43c590ba 0x123622c83bc882f 0x2e4a2e4c3930d7d 0xfe42e1464b9536) (w 0x1f8a423c699041a 0x1dea4abc3f907da 0xcb43eb874d09de 0x2416b87750d1e)))) (q (q (q (w 0x17c452584010812 0x2e3426487851336 0x15dc32686430c9e 0xb6c003894c89df) (w 0x6fc4b4c1db03ae 0x190c326866912ba 0x16bc2ca49af8aee 0x1d841b8818a9463)) (q (w 0x16ac4b4859494a7 0x282c129895d037e 0x25a62bb8a4b0bba 0x97c12e818b0ec1) (w 0x1e1c2ef860713b6 0x1654104827e965b 0x51c44c868c968f 0x193c1df840b09de))) (q (q (w 0x1e043c285770c86 0x16ac106820f07b2 0x75c2ca8a5b0b3a 0x18c2bb81bf046e) (w 0x1b041dd899a89df 0x13bc1278a5f0816 0xb5c06b80dd0eea 0x15dc00280e505a2)) (q (w 0x188a277c0630ba2 0x22662d586c11466 0x22642e1820d0635 0x266c4df866d05b6) (w 0x102c1dd841d0e26 0x9c01485d114be 0x241e983d51306 0x13be2bb806309de)))))) (q (q (q (q (q (w 0x266a44cc18b1765 0x102c1dd87130d82 0x15dc277836114be 0x11fa277c0630ba2) (w 0x22389c3d9000a 0x268a519c3d508fa 0x27445198713076e 0x174403184ef0c9a)) (q (w 0x2fec21d44ef8aee 0x10044518057017a 0x7f40eb87730816 0x266c17a85f3037e) (w 0x296c53986430c9a 0xee41f583cf07e2 0x13bc4c385d7077e 0x149c5294bb38aee))) (q (q (w 0x193c25086ab0d5a 0x11dc52686430f0e 0xc02b806107b2 0x2ecc1de85450816) (w 0x13bc2eb89870bbe 0x19bc4b444ef8aee 0x274423b8a4d0c86 0x266a4b4c5770776)) (q (w 0x25a41de85f10982 0x13bc525800307b2 0x2ac44cd4a538aee 0x15dc1ea8a3312d2) (w 0x266a4b4c4ef1496 0x15dc1de87130be2 0xb3c13f82369767 0x94c50589450c32)))) (q (q (q (w 0xeec5f085dd1496 0x12b264fc57713a2 0x12540a3874d09ae 0x170c321820d08ce) (w 0x2e3464f85eb0cd6 0x163c00e80271766 0x25a43bc898307b2 0x1e141df857714a6)) (q (w 0x2f24b4c4ef1496 0x9bc1348bfb0506 0x112c312878094a7 0x2f43998bfb0872) (w 0x15452987729767 0x177410988a30466 0x7041f883eb09de 0x294e2bb896914b6))) (q (q (w 0x51c3a684d7141d 0xb643268b5901b2 0x76c0eb8775129a 0x94c33681bf03fe) (w 0x193c2bb85dd1496 0x283c18c8774993f 0x3640a3874d09ae 0x266c40880e516b2)) (q (w 0x244df864f193e 0xfc452d877914a6 0xee41f683cf07a6 0x15dc3c284ef12d2) (w 0x17741298ac689df 0xedc1f68a731496 0x13bc33486670aee 0x13bc3338a330e26))))) (q (q (q (q (w 0x165401489ae92d3 0x292c12981bf0b5e 0x8da4d7c4ef0aee 0x165401481d712ba) (w 0x13bc2bb81bf0b5e 0x327e16b800894a7 0x32862ca8a8f0052 0xf642a487d70ef5)) (q (w 0xc6c16d4ca3877e 0x328c0028027194b 0x89c650858f0d2a 0x1e0452981b90456) (w 0x100420e8421136e 0x199c1de8987135e 0x15dc32684ef0cd2 0x1ab428c88988843))) (q (q (w 0x177c12f825d0d56 0x6e465082270bae 0x35c3bb8ac70aee 0xf4c004880d01c2) (w 0x193421083ed0b5a 0x15dc327866912d2 0x26f2210c78709de 0x15dc44cc6450596)) (q (w 0x25344aa871292d3 0x25562bb8643187e 0x6fc4aa82d51379 0xa44c185af12d2) (w 0x39400483d317c2 0x108432186451466 0x21121e9c4ef0aee 0x25ec0df85f31042)))) (q (q (q (w 0x19942ed86450596 0x16b41ec44218aee 0x190c325869b0982 0x8b44c380070006) (w 0x15dc277842107a6 0x296c18886a08c97 0x199c1de83ed0b5a 0x6fc11689870c96)) (q (w 0x10841e982cb12f6 0x6fa325c57709de 0x16b44bc8aeb1902 0x175c4c383bd07da) (w 0x199c33482db12ba 0xf4c00380030aee 0x26f432584ef0842 0x192e27785770c96))) (q (q (w 0x1dcc0fe82011765 0x8cc02a81bf10ee 0xf3c539495584a6 0x19342ee8987077a) (w 0x25a62bb864b13a2 0x292c45183bf12a9 0x6fc2d7859500c6 0x10841e98969045a)) (q (w 0x13bc32586450cd2 0x21bc4bc49558aee 0x7f44aa85ed077a 0x292c0df85af0b2a) (w 0x19a44b48063045a 0xf4c325864513a2 0xf4e2bb84ef0842 0x13be2f685a90779))))))))) (q (q (q (q (q (q (q (q (w 0x13bc2e183b71415 0x2744334864b8cda 0x2f240df82cb0c8a 0x18c119822d1496) (w 0x15dc2cd82030006 0x224aac3d30fc6 0x191411b80e503c6 0x25a63348ba70c86)) (q (w 0xb3c00481e3046d 0x26be321864501ca 0x25a44d7866f0c95 0x80c12985d1037e) (w 0xf4c3f185770b36 0xca4346464b92aa 0x1e1432787e30b3a 0x266c5ac83190eea))) (q (q (w 0xbd417d866d0cde 0x25540de8969135e 0x25a62bb83d30b36 0x1434a83191791) (w 0x124c31f847f0cfe 0x80c4b481bf044e 0xf4c2cd8b590fc6 0x224d7c9550aee)) (q (w 0x28ce07287118e22 0x15243bd8adf0a21 0x19fc2d688df135e 0x119c519864513a2) (w 0x192c525840112aa 0x25a40df86a30456 0x1f8c2bb859b0406 0xb5c5e449af87a6)))) (q (q (q (w 0x1c462cd8711000a 0x100428885190d81 0x119c127864b1496 0x1c4432689af0f0e) (w 0x6fc1158955044e 0x15dc2cd820312d2 0x188a325c3d30fc6 0xcb41844955991e)) (q (w 0x2f2401281470e9a 0x1dd42cd81c104c6 0x112c05e873292d3 0x15c308860f0506) (w 0x1dcc0f180091146 0xb2c17782f312d2 0xff433686450566 0x170c59481bf07ea))) (q (q (w 0x17ac2f987850f02 0x166c101859d0842 0x177c2ee83d30fc6 0x10862bb864b0bae) (w 0x6f40f08c8105b5 0x2fec146826c92d3 0x1c4445180bd0e66 0x15dc1e9859b0382)) (q (w 0xa3430849af8ee6 0x2f245f080bd0e66 0x25a43b989af05aa 0xfd41fe867f0c8a) (w 0x80c2ce85c30772 0x177c1e987e30b36 0x97c12c81bd0f02 0x175c21089870c0e))))) (q (q (q (q (w 0x26f24d7c5770c96 0x1f8c2d683bd0cce 0x15dc325898707a6 0x1c440308b2c9467) (w 0x125451982d50eee 0x15144e8864312d2 0x26bc2d683bd0cce 0x166c3f18607037a)) (q (w 0x17744c385d707a6 0x1c4621085770c96 0x2402b80610315 0x276c3b08bf703c6) (w 0xbcc321877708ee 0x19bc16582cf05e2 0x13bc0df854513a2 0x1e1c38885a9181e))) (q (q (w 0x1f8c2cd82030842 0x177c2ee898707a6 0x10862bb864b0bae 0x13bc0df82d113a1) (w 0x1f8c2cd8203181e 0x15dc32585d707a6 0x199c5aa47118842 0x16b41de49698772)) (q (w 0x17cc4b4899b135f 0x3941688643037e 0xf4c3f1859b0406 0x15dc32589870bae) (w 0x181a210c7110842 0x16b449e81bd0cda 0x108432289d1077a 0x192c2eb89870e22)))) (q (q (q (w 0xf4c3f1859b0406 0x1a843c243d38aee 0xe6c0de839c8843 0xe7619383ae8737) (w 0x15bc2c4464b8342 0x24f61fa85c28e23 0xb7a4b4c4e10e99 0x276e17a863f01ca)) (q (w 0x28ce1dc83bb08c1 0x1f2a529c4670c99 0xbd418b4a73880a 0x2b7e4ed8318958f) (w 0x22575c3fd0179 0x16c13c4b2d8226 0xc5c06e82de9767 0x43c0a44ca18636))) (q (q (w 0x8cc40d4ca3806a 0x2ece5d9827e9037 0x1b04029842f00f5 0x1dfa653c187031a) (w 0x201c1358437131a 0x1dcc3998bfb0892 0x32a622d8bfa931b 0x1df4655c3d30f05)) (q (w 0x1a7424c8b04995b 0x9fa582c6a110fe 0x21fa657c2090406 0xa5c3094cb18b6a) (w 0x32d60eb81be9967 0x8bc4da4cb78af2 0x1dea4dac36b06da 0x1aba65cc7330346)))))) (q (q (q (q (q (w 0x147c4a9868f0746 0x146446186129977 0x1b02461c447146a 0x640224cbd8be2) (w 0x3306078814a997f 0x279a37cc2590df1 0x12745ee44b98972 0x2d4e02b8b5293cf)) (q (w 0x31425eec2271721 0x13a451d4c51822a 0x306e0de8c1a9477 0x2b02658c1b91961) (w 0xc0494ac189ce 0x1408e40918122 0x14ec51d40938236 0x47616c88728237))) (q (q (w 0x2a12439c0071781 0x6845ba4a3b876e 0x2dd61298602950b 0x2f064e8867f0c89) (w 0x2602661c1df1525 0x16124c0c7e30aee 0x163c5d24cc58ade 0x11243a44cc78052)) (q (w 0x332e22487309993 0x9e45d982530475 0x18161db8604999b 0x102a667c3c70b0d) (w 0x140f54cd1883a 0x74c4354cd385be 0x18142e04cd583c2 0x335e071864c8c0b)))) (q (q (q (w 0x170a66cc05f0dd5 0x2fa66dc59514b6 0x15144df4cdd84a2 0x1754031823699bf) (w 0x128407b4ce18bae 0x33960ef800899c7 0x339e34e82f50631 0x33a62eb89870c0d)) (q (w 0x1732616cc2d0b35 0x10bc4e94ceb880a 0x17e44aa4ced8c3e 0x33be06d815c92ab) (w 0x11a678c22704f1 0x10bc03e4cf387fa 0x33de088831899eb 0x308a67cc5cf0c41))) (q (q (w 0x17e43604cfb85aa 0x2f040ed857899fb 0x2bf267fc2d51512 0xda2680c5f91196) (w 0x14dc2724d0384a6 0x2c040fe8a8889cb 0x341e16381be9a0b 0x1f32684c44b0e89)) (q (w 0x1bda685c7d10ca2 0x224c3c146df8dbe 0xdb4030815c8def 0x167c3464d0d975a) (w 0x34461c287889a1f 0x22689c03b037d 0x264c34f4d158ff6 0x341c1c6836c9a2f))))) (q (q (q (q (w 0x346e151827c9a33 0xc6a68ccd1906dd 0x9418c4d1d804e 0xc6268fc2d51512) (w 0x348601281d91a0e 0x2cc2691c08d0011 0xe3c0df4d2589ae 0x2cb2694c2f71a4f)) (q (w 0x14e40ae4b2d98a2 0x3074597867a9a57 0xf542cc4b2f986a 0xf1431a4d2d8af2) (w 0x8400f831a878b 0xfd41f986a09a5f 0x34ce28081189a63 0xb1c33e4d3589da))) (q (q (w 0x16445a4d3785aa 0x77c1404d3986de 0x34e669c83689a77 0xdba69ec2551765) (w 0xb4c18c8d3f81b6 0x350e06d83189a83 0x1d326a2c8a30ff1 0x9642eb4d478222)) (q (w 0x181443f4d4999d2 0x352e08983188c0b 0x341a6a6c1e1062d 0x353e18c831b03b6) (w 0x1aba6a8c1db1859 0x1dfa6a9c51313de 0x355e3c18d5587a6 0x179c5b884d30d15)))) (q (q (q (w 0x356619d8acc96e3 0x1a7a6adc38b06d5 0x272c3234d5d868e 0xcf40e9831a9abf) (w 0x358e1118bac9ac3 0x9e26b2c6650d39 0x161a6b3c1c10426 0x6543974d698396)) (q (w 0x14c03d4d6b8332 0x1d826b6c18d030e 0x72c1344d6f82a2 0x1e5c0e587c09ae3) (w 0x35ce0fe82808f83 0x1bc42c2864f11ed 0xacc37848f78d1a 0x35de1678a4e9aeb))) (q (q (w 0x9a2621c22b1885 0x95413c4d798426 0x35f614583ac9af7 0x226bfc42f0c0d) (w 0x9417f83b10fc2 0xbd417d83170632 0x2f4e2368bd29b03 0x360e1fb80a70089)) (q (w 0x2fbe02d805117dd 0x10dc1e384050f75 0x72c3dd4d858872 0x1eee13688050f22) (w 0xb6a6c3c2050555 0x81c1554d89800e 0x191a6c5c0bf0176 0x6f446e4d8d85aa))))))) (q (q (q (q (q (q (w 0x363e0f083e891bb 0x27626c8c1d504fd 0x23440649d986fe 0x1c9a6c9cbb304fe) (w 0x270423f4727961e 0xa6c14f81be9383 0x14ac29487049b2b 0xba4393865e8a53)) (q (w 0x197e26e89488a57 0x1c9e0f2810d0635 0x15ca4a4c6291941 0x19746264d978e2a) (w 0x4c0e84c4d8ca2 0xcac19186ce83a3 0xcae0e981be8647 0x2269cc22f1a71))) (q (q (w 0x33c3844d9982b2 0x184434286ac9b37 0x1a3435386109b3b 0x368652d83bc9b3f) (w 0x9f26d1c1cb0b09 0x22c4314da58466 0x369e5f08c2c90c7 0x9fa191c3230e09)) (q (w 0x29d42ac4da983be 0x197c367852914eb 0xeaa294cb770756 0x169c34e4a7594ea) (w 0x36b6280869e9b57 0x15dc518c1d71461 0x17a636e85e89b5f 0x188a36ec4ef0c45)))) (q (q (q (w 0xf41de4db188b6 0x19344e8847e9b67 0x36de224855a9b6b 0x23d26dcc1fd03d9) (w 0x11945d54dbb93fe 0x36fe1f586249b7b 0x28da6e0c5ab1895 0x370e2fc86c1148a)) (q (w 0x37161fe83f70c49 0x5240a580eb023d 0x37260108ba49b8f 0x19c46e5cc6d0ad5) (w 0x199435f4dcd8a02 0x83462586d09b9f 0x374e1458a249ba3 0x9bc2c4821b0ae9))) (q (q (w 0x1b4c083800f002a 0xad415d8b7b0dc6 0x72c184830d17b2 0x561828268801f) (w 0x188c437842b0779 0x1b4e26e8556820f 0xef26eac21b06b1 0x15dc2ed4dd78bee)) (q (w 0x376e07282da9bb3 0x36826eec5eb0c45 0x41a6d0c5770cd6 0x15dc6164107892e) (w 0x378614285289bbf 0x138e370870d09c5 0x1c3612682590bb1 0x188c31285fb1531))))) (q (q (q (q (w 0x1236229848c9533 0x3345884de39532 0x2a5a066c35d06b2 0x1c405f4a979326) (w 0xc5c5d98c729623 0x321a639c1e1178a 0x1af2642cc8505ea 0xa846e84de585ee)) (q (w 0x379617d8de49ba3 0x18e263acbb318e9 0x291463d4de78ade 0x4240044de98c46) (w 0x373c1fc8a369bd7 0x161a6f6c83b1aca 0x17c46d04def8382 0x16a422c86249b43))) (q (q (w 0x16b428186a09be3 0xbdc18b45038682 0x8343104df385e2 0x37de2db83bc9beb) (w 0x102a45dc4051175 0x74c6504df980ba 0x37f619c8cc09bf7 0x1b12582cb050c41)) (q (w 0x1bd416246c588da 0x1bd628f87d4858b 0x152a6ffc01b028d 0xa244524e01894a) (w 0x38160ef8c749c07 0x6fa535c22f14d5 0x270c1b74e078446 0x106435849c386d6)))) (q (q (q (w 0x38261908b810dfe 0xdb2705cbb30011 0x30b2706c25d04a6 0x20e448d4e0f83c2) (w 0x99c13f87729c23 0x384e141807f0382 0xc961928293075d 0x62a1c3c6df070d)) (q (w 0x1aba36fc36d00aa 0x1cb43c14e158a3e 0x51c33388609c2f 0x17d42ec4e198d3e) (w 0x386e1c28a968beb 0x2c1244fc3c7113d 0x3642582c2a70b6a 0x19044de4e1d853e))) (q (q (w 0x386c3b04e1f8c7e 0x3886550869e9c37 0x3232711c52d0ec1 0x378a712c25d04aa) (w 0x8ac2fa4e27854a 0x38ae551869e9c53 0x368a716c63d0b29 0xec40df4da38aea)) (q (w 0x38c6101831a9c5f 0x1a82719c5af0b31 0x5c41b54b4d969a 0x127469b4e3582fa) (w 0x38e62dc83bc9c6f 0x88c71dc29b04f9 0x2bae6988aea9c7b 0x1d3a71fc08b04f9)))))) (q (q (q (q (q (w 0x1d325b0c75d16c2 0x8ac60741018202 0xa7c0e9827e9c83 0x74c4b9827e9c87) (w 0x2adc6e782dc9c8b 0x391e1c8815902e2 0x19cc724c3430d3d 0x62c2f8807a9c97)) (q (w 0x94c00380eb0472 0x39366e786c105ba 0xb7443080dd028d 0xd14483883b0ce2) (w 0x26fa727ce4b0076 0x393c0df4e518cca 0xd140a34e4f9c96 0x241c0df4e538076))) (q (q (w 0x1e0272bc6651cab 0x11b431b4e599afa 0x2272ec7831cb7 0x2a8272fc9bb107a) (w 0x349c41e4e618be2 0xef42fb86c09a4f 0x1a8433885b3146e 0xe2c0df4e638d3e)) (q (w 0x72c1364e65871e 0x146445786369ccf 0xcf419c81be915f 0x340e1c78d029cd3) (w 0x39ae1c58d810d79 0x29d2734ce690631 0x39341b54e6d870a 0x6f41298ab89c9b)))) (q (q (q (w 0x39be54580bc9573 0x18824f5c9eb06d1 0x29ea738c5b5054e 0x30243c04a7b871e) (w 0x25aa73ac4c91ce7 0x39de3c0896b8516 0x39e6144808504d5 0x1cda73dc38f19f9)) (q (w 0xa2473ec7470652 0xeaa73fc3ad0756 0x20043c04e818652 0x1dd4742c3291d07) (w 0x22c42ac4e878f0a 0x1892744c68f1163 0x2a0c35f4e8b8b6e 0x18c2e8840c9507))) (q (q (w 0x3a3673881be881b 0x1df2747c2350011 0x147c5164e919296 0x3a4e3bd87870efe) (w 0x19f431f83690456 0x7426384670926 0x6f40a383fd008a 0x13d434f88250372)) (q (w 0x5b42a58a1b0a96 0x6cc1c6815b02b2 0x2c46f185be8927 0xb7470c8667007a) (w 0x6e40de8369175a 0xf6a50dc69f034e 0x272c04a84c715d6 0x934128815d000a))))) (q (q (q (q (w 0x13d40d38a1b00be 0xa2c30a49cb904a 0x2bae37487809437 0x20940c789cb0b4e) (w 0x51c06a80f89397 0x3e26f1c3b9007a 0x2baa70cc0d50942 0x9740a380b30c46)) (q (w 0x38640c789cb04aa 0x6f40d384f50d3e 0x199c7138aea9397 0x3a5634f81bd05ba) (w 0x3a5441e82551cdd 0x4c40ae806900b2 0x69c0c789cb0216 0x18f42ee413189ea))) (q (q (w 0xda45d68d0d05ba 0x16fc2c584c69397 0x51c05980b10c46 0x69c0dc81bd1bc6) (w 0x175c0ae80e30216 0x272c43a825d00c2 0x6f40d38e190456 0x272c098877a9397)) (q (w 0x1dc427a88250d3e 0x4c624981a70a96 0x124e3b988d304d5 0x131a3a4c51f0e91) (w 0x19f431f8a6f1372 0x188c21e845f0776 0x84c5fd84930b66 0x1a7c2a584f50ee6)))) (q (q (q (w 0x94c2a584f5104a 0xdb41b5824d0452 0x6cc09881bd071a 0x26e625088608927) (w 0x2cc0a3810b1d29 0x63c57582a50c46 0x69c27a869f1372 0x69c2a587710ef6)) (q (w 0x124c0d389c31c1a 0x1cca098c1bd0262 0x63c3b98493869a 0x1f42098c131063e) (w 0x1e1a4e1c76d070a 0x1dc40c789cb9c36 0x4c609881a70ef6 0x30346f1cdb70e65))) (q (q (w 0x2aba70dc18f1c33 0x386c3bd4e6f8686 0x42c071894e9c37 0x6fa74ac15d000a) (w 0x169c7178e95130a 0x1a7c57585b50b66 0x1dc473784f5104a 0x386c0d3877b0a96)) (q (w 0x1cca098c18f0262 0x63c3ba87851c06 0x1e147368760930b 0x386e3b88e038f0e) (w 0x386c3dc8e110ecd 0x63c0988985034e 0x9041c341318ee6 0xe44726836c8483)))))))) (q (q (q (q (q (q (q (w 0xd1471c8824870f 0x340c4f581bf0be2 0x1b0433883871c8e 0xe446f185190d7e) (w 0x152c27a8e4b0366 0x9021c3c131031e 0xeb413583350662 0x26143b94241869a)) (q (w 0x1040a34387870e 0xe1e1c3877a930b 0x394a55ccab91a05 0x5740df810b01aa) (w 0x392c727883d06d6 0x2ae43604e1189ea 0xc7c41d86e90a32 0x150255cc4f51002))) (q (q (w 0x19c470dc62308a6 0x39ec57e85f9054a 0x391c55c87809c8f 0x16d472c4ab99c22) (w 0xe3c0df8345104a 0x13d47258ab906e2 0x1dec0d3818f0ef2 0x39ec24e8e1a9573)) (q (w 0x38461528afd0bf2 0xeac382837d0d9d 0xa1c26c84dd087e 0x2294744855b050a) (w 0x1e143b083290a42 0x1e121bec7730eea 0xdc470dc7751d02 0x2ae43bd837d86fa)))) (q (q (q (w 0x1dcc0988387034e 0x7aa098ce01031e 0x13d456080f31bfe 0x2094088831b0406) (w 0x1a7c69b83878682 0x1de467b84f50366 0x2ae609883411c02 0x20542c78e630b7d)) (q (w 0xe1c1c88481098e 0x6cc16a831b0406 0x33dc27a8111104a 0xd044368ab90a96) (w 0x38043bc4ab98262 0x163c24084c69bff 0x51c01781eb1582 0x1a7c18d82031372))) (q (q (w 0x13d4088882505aa 0x2ae40d38dff19ee 0x2ae6098834110da 0x902560ce190ef5) (w 0x2fec1a887330512 0x1e143b986a302ca 0x6cc55c818f1582 0x38066818e688483)) (q (w 0x380e3b88e030ef5 0xe3c4008e110f01 0xb5467b8e69063e 0x33c3614e198222) (w 0x21c21985150a22 0x21a418d44338112 0x39a2434c33d054e 0xe3c6804e479a0e))))) (q (q (q (q (w 0x1e044348e47037a 0x38642ad843d088e 0x380c3bd87610a42 0x44455c8773031e) (w 0x9040d381311bfe 0x9ac006826c8263 0xeb42ae8373064a 0x2554095400d8512)) (q (w 0xa0c14587810483 0xd6a55cc3ad064b 0x28943c34dff8566 0x33f61ca8cfc9c07) (w 0x1fb270cc2090551 0x7f43104e4d8a36 0x70418f831a9c9f 0xf6a729c26d075e))) (q (q (w 0x4840064e638b1e 0x2054731400d8892 0x276c16f84c7000a 0x1a7c67b883b0406) (w 0x4441a0831b104a 0x13d4725800d0eea 0x1dcc1448a250f0e 0xa24729400d8eee)) (q (w 0x1e1445287750222 0x1ccc5fd8289001a 0x4c43b9877b031e 0x28f4120400d8a96) (w 0x272c3748e4b0f02 0x90627a87610a42 0xeac18f8dff19ed 0x35bc1bb82411c36)))) (q (q (q (w 0x1ddc00681a70ec2 0x152c098818f0ef6 0x4c62d386a0801b 0x2aea120cb5d06d9) (w 0x37640df88158456 0x2c461528b109397 0x272e5958e4b1395 0xdb25aecd1f0011)) (q (w 0x1c405d4dd98452 0xc002815c9cc7 0xeac40089c29cdb 0x3a5611585d69d13) (w 0x5240a0849b10c1 0x6fc6838d5a9d2f 0xdb412881829d33 0xe346ec4e9b871a))) (q (q (w 0x3a7617a81be9bb3 0x26ec18d801b1d2d 0x26e40a54e97821a 0xc00281629d3f) (w 0x3a8e03981849d43 0x1a82752c6710d3d 0x1140a54ea78b6a 0x188c70c861e9d53)) (q (w 0x3aae07981849c33 0xff44b783150291 0x1a7c33883bd0a06 0x140e1a08aa10d42) (w 0x3ab61ca853d17d1 0x1a8441d82031941 0x3ac6100831a9d5f 0xf6a3c5c78b0f91)))))) (q (q (q (q (q (w 0x3ace20584c70006 0x2b52708cdc31c21 0xb547344ad5867a 0x6c5f584c69d6b) (w 0xc6c0a489db0406 0xd044128cf70d3e 0x17cc1ca8c5497d7 0x44427a8bea9d6f)) (q (w 0xce41658cf697d7 0x3aee14588a49d73 0x902528c33d14a1 0x36d2120c371074a) (w 0x9ba75ec3190212 0x2cde10d8dd5166e 0x1f9275fc5771aa1 0x15b461c4ec188a6))) (q (q (w 0x3b0e69b869e9873 0xe1c34f8d3719ed 0x2c221c3c4f50682 0x20941c3831b1d2e) (w 0x39a274bc1110682 0x3b044344ec5871a 0x1762434c11115aa 0x8ac2f98ec18816)) (q (w 0x7fc2ca4ec79d5a 0x111c46a4ec9841a 0x3b360cd88569d97 0x600086d502ad) (w 0x28b449b8157819e 0x1b56202851f1d9a 0x39847254ecd843a 0x173c66f4c939926)))) (q (q (q (w 0x1af2730c6bd0d7e 0x28b2767cc1d05ea 0x177c28c85c71332 0x10143328c551b9e) (w 0x2a847258e549333 0x199462a85f30be2 0x3b4e0e082689da3 0x39a476ac10d1bd5)) (q (w 0x1ffc57482d5046a 0x30767358c1c9daf 0x30742ef85eb1ced 0x3ad65748eb49cef) (w 0x9a4766808904d9 0x24dc025826a9db3 0x3b640e48ecd0daa 0x1b563ba8787080a))) (q (q (w 0x6fc63e824d19b9 0x2fec3be8b2b1482 0x9a413581cb00fe 0x392c2be8abb0426) (w 0x1dfc3ba84f51332 0x14642a88a829333 0x21c04480008aa3 0x14540a680cf0482)) (q (w 0xea40cd8551145a 0x26643c28329114a 0x1dfc20287750eee 0x2b6236ac77f0daa) (w 0x72c13485850426 0x169c5ff87809333 0x1aac2ef89990efa 0x209434f859d0c9e))))) (q (q (q (q (w 0x266627a8787181a 0xc24541c1cb0ef9 0x2aec15983d315b3 0xd140df822b06d2) (w 0x1dd44cc831f0686 0x1bc444382689333 0x155450183cc910f 0x1944487863309ba)) (q (w 0x1c5c38387830ae2 0x70c3be89d907a6 0xea444381c90396 0x26643c28329114a) (w 0x1e1c2e28775094a 0x1df41098d708387 0x3b4464989cb1576 0x1b4a1e6c77509ea))) (q (q (w 0x280c28945558886 0x31c00046d38a2a 0x90415980870616 0x1554369814d06d6) (w 0xea43be83d30f06 0x66c2a881c90396 0xca43bb88a5110e 0x1b540e183cd0f0a)) (q (w 0x223a063c7770eea 0xe0c043808903ea 0xebc120868d06fe 0x53406786511136) (w 0x14543c28783063e 0x70474b88f90636 0x3b2c76c8a2d0f02 0x303420281110eee)))) (q (q (q (w 0x26e467b41c38f0e 0xd041c3869f028a 0x6fa0e4c11109ea 0x26e410085031d5a) (w 0x51467b81490636 0x13d41a08e4b0d3e 0x84c76941f58222 0xe1e3ff88f90483)) (q (w 0x34043be8947037d 0x171c163878110ba 0x30742ef8e0112d6 0x7d43bf83870afa) (w 0x1ddc3bf84050386 0x15b474a41c38222 0xb1c19e8635037e 0xe1e18e831b0566))) (q (q (w 0x2241b6814d0da5 0x704134826d0426 0x1aac26e85df070e 0x72444987851976) (w 0x1e0c0888c0d0f0e 0x7d473b43879dae 0x31c0e18ed7070e 0x343b9854b0eee)) (q (w 0x70e1a28ea6818f 0x7d61a186690d3d 0x156a1c3c5ed1339 0x188421e85df1276) (w 0x333a1e6c2830c4a 0x147c3e145038396 0xf3628f83cc8aa3 0x37742f583f518f5))))))) (q (q (q (q (q (q (w 0x233435046d39896 0xe9c1d085288dab 0x1c1e23686388a53 0x10dc2ad8e131519) (w 0x172c2ef8623087a 0xdac1b682b30426 0x10141418937029a 0x30343c387750efe)) (q (w 0x6fc3278e488e2f 0x268c2ef85ef0d56 0x1df40e585850ada 0x221e2ce85a70b6a) (w 0xf4c3718da30ef9 0x224c32e878316f6 0x221c3c283290d1a 0xe1c3f283cd0b3a))) (q (q (w 0x1e1c60687170b8a 0x1ccc14587810506 0x1df238bc7750512 0x72c2e6843b1872) (w 0xc240e0826504ce 0x1dfc4f584050566 0x38443c283290da6 0xa0c3ba8717064a)) (q (w 0xa24399828b0f02 0x1c5e6c6878284cb 0x119c346864f1126 0xf342948a2d0b3a) (w 0x1bda466c7850f0e 0x16743bf868d1dae 0x1e141e68529119a 0x25543c38c0d0392)))) (q (q (q (w 0x99408888691c8e 0x152c3bb87810e66 0xa2c1428289050e 0x343b980c70506) (w 0x388c0cd8a96818f 0x6fa132c7870ec2 0x52a294c38d0712 0x241c29446f781e6)) (q (w 0x385432784f504ca 0x1bda132c3710f0e 0xec10683bd0fca 0x14a43108a450822) (w 0x1d8414186ff0f02 0x32e41d48b8114ee 0x197432d85550336 0x9943c28e1b0652))) (q (q (w 0x303470a86b10bbe 0x9963ba83710f0e 0xdf43b0819b1571 0x9941c887610336) (w 0x1ddc006877306e2 0x1d82132c0c70a96 0x1e0c0cd82d51d8a 0x30343c2889b14ea)) (q (w 0x4441b881c90f0e 0x80455181488393 0x66c290833d0636 0xe441c787611c8e) (w 0x152c08887770392 0x31e13280c7001a 0x33aa0e4c19b16bd 0x147472642658436))))) (q (q (q (q (w 0xdf651a85a30b42 0x155c358843f0bd1 0x111c1be86148b47 0x17a610088c086fb) (w 0x61237bc51f0f95 0x3752460c39904b6 0x1e0a00ac21b002a 0x19c00448cd93a2)) (q (w 0x1fc08480b9126f 0x254401d8b370632 0xacc1c981bf067a 0x388249dc3711baa) (w 0x33824ccc6b50be2 0x2f624cec5d7049e 0x207a4e5c2bd17b6 0x207e321864501ca))) (q (q (w 0x280e3218ddb0c89 0x1e0a53ac9511d7d 0x1dd408d8a8d857a 0x35bc522893b077a) (w 0x375445d835d0bbe 0x212c4aa83710436 0x3c4e58cac8237 0x16346f9400f8652)) (q (w 0x1dd443481bf10d6 0x17ac625899d001e 0x1e144aa811b0efe 0xa2419287810e66) (w 0xd4409082830516 0x1dd208dc371094a 0xc7c10d801517ce 0x2cac2bd899c802b)))) (q (q (q (w 0xc9627a883b1332 0x1e0410a84c906f9 0x4444348be715aa 0x1e1419483310eea) (w 0x6fc00a877f064a 0x32e418f83950726 0x7241d683a90ec2 0x561a883710236)) (q (w 0x291424e8a370a81 0x1dfa08dc6bd0d82 0x46c2ef85eb1176 0xa243c087331096) (w 0x1a2a08dc2830516 0x315423a878509b2 0x21742b785810e16 0x296c067877d0d9a))) (q (q (w 0x146451b8a2d0a2a 0x1af4360856d0c9e 0x2242ef85cd0382 0x22ec2028269010e) (w 0xd443bf821b100e 0x370c152898c864b 0x18d21bec12b0bd6 0x1b04327853d15b6)) (q (w 0x1e044b585df0d7a 0x3b443c182bd06fa 0xdf61a88beb0eea 0x116451e866d1475) (w 0x1b044c68a37148a 0x330223ac5eb0d7a 0xf4c01e88cb05f6 0x1af4360877d146e)))))) (q (q (q (q (q (w 0x177c2648cb90b3e 0x25ac461880b0c2a 0x1e1423a8781088e 0x7243b0832506fa) (w 0x12941a880150236 0xacc2b68242802b 0x37542e684670c56 0x193c10d8405145a)) (q (w 0x2fac44387748237 0x21a443542438fca 0x3c3c1877507a6 0x114c12187851126) (w 0x1e0439983cd0c46 0x484141828b0512 0x1ac42ef84a506a2 0xde470a811b0efe))) (q (q (w 0x2f9a007cc0d0f0e 0x29dc2d18775042a 0x15543438329066a 0xc7c17488350f0a) (w 0x193c08d800f101e 0x1e1c60683791c2a 0x343b9854b002a 0x554365400d818e)) (q (w 0x565308368801f 0x17342e382130bbe 0x522063c56d0afa 0x90e19e811b9d62) (w 0xba660d838f1d69 0x1dea192c25d0bad 0x54c007400d801a 0xdf64ae8986801f)))) (q (q (q (w 0x1a721e6c3b716a9 0x82444544758c7a 0x173601281428b47 0x1912315c8d304d9) (w 0x512385c2f105fe 0x10c2403c4c3096a 0x1f12055c0b50156 0x33da434c7a10436)) (q (w 0x1e82443c11114b2 0x18f41b748c397a2 0x26ec6f548cb99d2 0x19b461a493b8632) (w 0x20f40ae495d837a 0x6843ac498d86d6 0x6860d0874c9333 0x32824e5cae312f1))) (q (q (w 0x29660ed85af1aca 0x6563a681950ec1 0x1e92530c3c70f79 0x13843974a9789c2) (w 0x15642ad84490e8e 0x2ae619d8b3a9547 0x35ac3a5819f0e61 0x1d7c27087d495b7)) (q (w 0x2a5e54b875095c7 0x15742ac851f1991 0x2a8c28f8ae2966f 0x1d7c26887ac9547) (w 0x2a8e5518b3697a3 0x1f7a59bcd550ef9 0x15342ac855b088e 0x1ccc0cf874c97b7))))) (q (q (q (q (w 0x2f9e6f98ca0833f 0x60c0c4849f01ed 0x2ffe00f88f897d7 0x1f2a60ec4250a7d) (w 0x177261cc7a70436 0x2d2461a4c7d846a 0x30d617a82de9693 0x1f9c51a86a50c1d)) (q (w 0x21fa649c4470b3e 0x12fc4814cad8b56 0x42448644bf804e 0x25bc6698ca0921b) (w 0x1f146858bf09943 0x17843554bf18f9a 0x1d2c26887649977 0x52408d80448e97))) (q (q (w 0x2fc1fb80468237 0x83c67940478172 0x332612f8cf48ecb 0x35fa667c0171b05) (w 0x56c6ec4cd384be 0x272e2d789ca99bb 0x1f82673c33b19cd 0x337476347e181ba)) (q (w 0x269629889a499e7 0x357a67ac1bd1a01 0xcfc7574d0185b2 0x296619f8a589a17) (w 0x33fa582c1b91609 0x17140634cff8376 0x269633589a4818f 0x342a1f9c3f31579)))) (q (q (q (w 0x6ec52c4abd8376 0x342e224843694b3 0x1ef2231c3b908c5 0x8e25f8c7cf17e2) (w 0x17843d84d5f849a 0x35c61e3877c9ad7 0x86c434828d0e81 0x21a62258bfc851b)) (q (w 0x1da26bfc25d19d1 0x74c41f476982a2 0x360e1698008907f 0x21aa6d1c1e119b5) (w 0x371402246058c0a 0x37160dd8dfa9b87 0x1ddc3bf887b0ec1 0x27f64fe896e9bb3))) (q (q (w 0x1d343b081910e65 0x119623282788323 0x11363bd844d0e65 0x352a6edc5210dd1) (w 0x74c5d94deb85a6 0x380616b8d4a9bf7 0x11a6d2c08b1b49 0x9a2708c27d04a2)) (q (w 0x1fbc47c4e218516 0x194470a47ef85aa 0xdb41c78e989c47 0x74c6238a889c93) (w 0xe2c1c78059037e 0xb5411787ff06de 0x39241148e98988f 0x39366c1836a9c93)))))))))) (q (q (q (q (q (w 0x39de40083370e99 0x3a5607581a70281 0x60a74bc4770c8d 0xe447264e99834e) (w 0x3abe6cc8c129d4f 0x50a758c4a10315 0x22c68d4ebf8366 0x379e2368de69a37)) (q (w 0xef2762ca2d0efd 0xa846fd49cf939e 0xa840e982789bf7 0x3b2e19c83189d8f) (w 0x3932766c5ef176d 0xa1c6f04b5b96b6 0x25d607289749bc3 0x51a5cac2f51729))) (q (q (w 0xffa1f6c3ed07e2 0x35b21f8c5b71202 0x38466b4e4d836a 0x3b4620b877e99af) (w 0x56c7574ed3981a 0x151429f4eaf9826 0x294e1598a529daf 0x1e0276cc2050561)) (q (w 0x8147034e779cee 0x26b276dc27f0502 0x2b3a76ec3b70be2 0x19ac74b4edf8b72) (w 0x3b8623e864c9d2f 0x237418d4ee385ae 0x3b9e15580bc9dcb 0x221a774c3f308c1)))) (q (q (q (w 0xfbc1ed48878682 0x3bb614182789dd7 0x10a777c1010ef1 0x10e31283ff040e) (w 0x1a7c48388e70c89 0x1cdc543879291cf 0x3bce2d38a9e9de3 0x1a8277ac5e10f3d)) (q (w 0x25e42d38675068e 0x12743244ef79312 0x33343114ef98922 0x3bf62338a2c9df7) (w 0x2a1277fc4671d89 0x118c60e4f0186f2 0x1e14780874c9e07 0x67c3bd4f058ef6))) (q (q (w 0x3c1e1bc8e1a833f 0x3c262028d6f0a29 0x172c20b83550f11 0x1e243c043558bc2) (w 0x3c363bf8f0b86f2 0x342c50080810001 0x37fc6a94a018892 0x10ac2a285469bff)) (q (w 0x37fa2a3ca5f0aee 0x35bc6ff4f0f82a2 0x39e43994f1186f2 0x14fa73cc77f0436) (w 0x2892789c3b70772 0x19a44c44f158506 0x10ac78a86229e2f 0x3c6629f84251e2b))))) (q (q (q (w 0x14fa78dccb91e0d 0x27dc2bc85451e2a 0x3c567818cb91e36 0xa740df8eb91e09) (w 0x7844fb85ab1df6 0x6fa78dc92906a2 0x236c104829d15ce 0x151429f842b0c46)) (q (w 0x24a47898f1b0af2 0x3c5473c87731e06 0x27dc78349298a92 0x14fc4ef8f069e2b) (w 0x3c6278acf15084a 0x3c5478cc5790a8a 0x1e146f08a249e2b 0x3bea6f0c3790ef6))) (q (q (w 0x37843b982a303c2 0x2278dc35113ee 0x2ecc2638f1d8046 0x31cc0f0831304fe) (w 0x378416b87730546 0x124424e89df0c8e 0x152478d84250a7e 0x24a42a48f151e32)) (w 0x1e2b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,15033811097),(7,222655064268806),(10,76473524271219437389439146),(22,131956429430928),(33,4888635183947949998675866315522182),(35,435805674616520401644369838214),(72,11678122127),(73,117659959230615),(79,68725986951200),(80,138553498140704),(85,71334740848004539675189385),(99,9335074921779089465418),(102,282268465021333457680875208744),(105,534854176828936409132123234440),(128,83568722632727),(131,1085489020795486384),(141,4381495706021814894946548746158214),(142,1099011912359174291),(149,139104932995244),(152,1121528813870317752),(171,3062420740409147867142),(175,12483526811),(176,1040432131183337622),(186,121508115734677),(200,85772108693537),(202,85772108308513),(207,123155504037921),(208,10201341985),(219,222104838832168),(225,1121528812863299737),(226,31131758528153741401669642),(228,53330273763357),(232,10847144907794660253719),(250,1121529912375025817),(253,108807788399861599707005000),(271,17531121683048928624328710),(272,32038452888361113923944458),(288,94019451748399),(289,7969817691493806317718),(306,58830449238063),(315,6494042137350181625991),(326,594281947880267333963476230187),(342,131953275027600),(343,136904768684149),(352,14352084835742194417670),(353,34456378341592113233592338),(354,34456525915544701164929030),(371,112434676557185976996888658),(372,626472621950030514498521211030),(373,977399328988913830),(401,36573105438660073663946796),(402,1058470169930997930),(405,824257699600760999),(421,136351858475160),(422,30789479956497),(426,4612194984015327477819),(427,34760565358550211042435099),(446,73450914529229594131062918),(451,1085496716571312273),(461,138551150198940),(462,30239791251481),(472,134702725243019),(474,220457719136328),(482,8929278100439850442802),(486,74962367014719950362878150),(489,16309379303),(500,130303873360038),(502,7416487435122425118868),(504,4888595568657767060404891605606545),(505,1135044011537080521),(518,15906463915),(522,6241755206),(523,7181402138),(528,127557845844088),(537,1751950838018203663),(550,1008885488952213536),(558,130307766091985),(561,123159598211216),(562,8633913992795529773222),(570,9187573050975391776947),(582,132505379938449),(585,79168595681312),(604,14564352151),(607,14564253847),(625,36271058496239748084465688),(626,1013431426757615773),(629,136904298930380),(631,8892398125847945208020),(641,468430991934283823),(660,103916399558813),(661,36272091640024608841080881),(673,138553499295900),(674,133605831188693),(675,9298253517067185266844),(680,1135033556780458077),(682,66526963793993),(721,128105185681579),(740,1139544860908757149),(742,65288156192370657376403591),(749,9335174031210683580598),(755,37783101318056363772248104),(756,126455515504777),(762,1058458625931321514),(770,623996742093032377854448730280),(789,1080943078560546830),(791,68727194738717),(805,53330005327897),(815,66526963638304),(817,1085496716772614289),(865,213856219643910),(866,563016481593024562),(867,213308745809960),(868,34456525915544702910005266),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,1053944579802652841),(873,1139543212648005808),(874,9187451427388851503174),(875,3318049),(876,3350817),(877,33851841631294956146851856),(878,72846451650961772264423600),(879,66497856896835771717288075),(880,216059672625224),(881,3187043),(882,846779546028261515),(883,3186983),(884,62128917282848),(885,792729753094414482),(886,134704336044232),(888,66524144877606),(889,213310893555784),(890,1135043453593067613),(891,1135035756072149085),(892,130307833077937),(893,195168951697480),(894,218258695880776),(895,222656742391880),(896,1090000867430719627),(897,1824024375511933004),(898,224306009833544),(899,63228495978546),(900,34457559077345613054541842),(901,133605830926517),(902,129206173704365),(904,517972787932479526),(905,963886882651439303),(907,1098993770350174322),(910,1085494518957662409),(911,33853944816845430664527916),(912,103915929821352),(915,1040432681274515591),(916,58830785011792),(917,623996742093032377856596476104),(918,63228093325338),(922,131953073455153),(932,1134986277444886544),(933,7895909108658951888924),(942,136349642858551),(946,128103306305670),(948,1035913683047768091),(952,138553498763357),(964,563012083009683516),(965,9150639005139001606187),(989,70730646769417284110114830),(991,1089997560506671187),(992,9150620988537844391975),(1003,62128917135430),(1004,14832836817),(1005,9150621011627119288416),(1006,9150621011629736509529),(1007,9150666047626010296409),(1008,103366643605651),(1009,1094503917638443206),(1010,119311441690777),(1011,544999334170386520),(1012,66528238829593),(1013,131951059804241),(1014,3099395317540793450536),(1015,73450729886136376067539078),(1016,100617260703894),(1017,9150666051479267770566),(1018,119311240405195),(1019,71334740879533037279838348),(1020,1058448728514674830),(1021,828762948495417479),(1022,76473524293741835720483018),(1023,1094478076094898346),(1024,62126165450784),(1025,1080949679992873053),(1026,481917598943272974),(1027,7933050312382290796692),(1028,4464621021529240969264),(1029,4464621025927287406624),(1030,1094477525801844870),(1031,68723436617776),(1032,1135043461982617785),(1033,109962371203209),(1034,73148682903179255057121453),(1035,126457864577158),(1036,1085497268139057325),(1037,1062978716488294539),(1038,1085496714558021771),(1039,9003105606937009922230),(1040,139104596893867),(1041,1139543212648366288),(1042,1121523864993988761),(1043,1121523865665077401),(1044,1139547611231568050),(1045,1121530463808848073),(1046,7969714099905478328377),(1047,102814874558598),(1048,139103322218696),(1049,1040432131049119914),(1050,1121530462063755417),(1051,9187573042176412975271),(1052,1117015865104793657),(1053,1139547611231617208),(1054,103366643826827),(1055,8670811988390934077609),(1056,1062978718233223343),(1057,1139547611231699122),(1058,1094504467595583658),(1059,131957033476281),(1060,1139547611231748312),(1061,1139543210634641553),(1062,16241057875),(1063,1085494517078286505),(1064,1044962120432017583),(1065,1040432130981970062),(1066,138548934582331),(1067,68722698223645),(1068,544997684231585830),(1069,128650578813027),(1070,133056611278947),(1071,8634085096041432768608),(1072,116560246309013),(1073,842269899086766219),(1074,8892375605098747134086),(1075,9334975834338937225364),(1076,508963388580306958),(1077,9150670557827942449320),(1078,842274297670213779),(1079,132505715417264),(1080,837771247530205330),(1081,8929066404873044705419),(1082,129206173802669),(1083,1135039063399211180),(1084,481918149437284378),(1085,563008781253206045),(1086,6494024117452704669832),(1087,9298244509318241452204),(1088,76171219020309195453202601),(1089,136351858475181),(1090,1035929631336022183),(1091,616559429491433382307091914888),(1092,102816753819802),(1093,98967926169768),(1094,3099395317538511470598),(1095,1918659564040838266886),(1096,544999333096259609),(1097,138555109056627),(1098,455616342022563348727372857480),(1099,8633913992245169733770),(1100,9187577560622870315189),(1101,563016481593065532),(1102,544999333096251417),(1103,463924643527843887),(1104,129207784136843),(1105,129207784038539),(1106,66524144861216),(1107,544997684231733304),(1108,9335043359741414146080),(1109,1139544862318485724),(1110,1117027414004408500),(1111,9334899241255139164210),(1112,9334899242354919276576),(1113,139104060407989),(1114,103915594293390),(1115,9335169527061367455956),(1116,517946946456313882),(1117,59380809031727),(1118,139104597278829),(1119,139104060145781),(1120,5111711970866114490478215791067284),(1121,8855274904080005603375),(1122,139102985756733),(1123,8006792252681929171110),(1124,1085497268072218825),(1125,5111773884190569820362239156502682),(1126,124259109585010),(1127,7416487435123968778406),(1128,4464621029226292117529),(1129,131951059410991),(1130,563012083009585200),(1131,121510599164104),(1132,1080963428250878096),(1133,9150670557827942711496),(1134,136351858401432),(1135,121510196502728),(1136,9298280542513307254996),(1137,544999332425170969),(1138,4612231017210057261081),(1139,75264635376617605148623000),(1140,9187577558973267247304),(1141,136903694622889),(1142,8486326530506415587462),(1143,17833685210871661313736710),(1144,1135043461982617789),(1145,136355885326525),(1146,132506252378321),(1147,73446708122085549928800294),(1148,1094477526070509718),(1149,1094477526070542490),(1150,9335169527061367455961),(1151,32439351377949),(1152,954875282531164297),(1153,119311374540934),(1154,1121530462063894697),(1155,136905573990569),(1156,118209782145162),(1157,1094498968359362743),(1158,828762948898070675),(1159,563016481593032760),(1160,68725986967626),(1161,378343605217148934),(1162,127007620407462),(1163,1099011915513651410),(1164,130304812941480),(1165,68723235094557),(1166,1135037413930541228),(1167,563012083009732682),(1168,1121528813870252208),(1169,123709622419609),(1170,132505110650929),(1171,8892267458776856264729),(1172,41875611089516366602817466195290071099),(1173,810744151671111819),(1174,8523206506205483950226),(1175,8892375597952793968813),(1176,134702725243050),(1177,4464621029226963206169),(1178,515043509127709532471063355532),(1179,707145415577936006),(1180,1099011914909311159),(1181,828762948696744074),(1182,1117024664621293736),(1183,133604756594739),(1184,62129655578721),(1185,8966176068551893532811),(1186,623993417178057513059625566343),(1187,1085494518957400233),(1188,6863017558368784269427),(1189,56630755123222),(1190,8670987639222433071242),(1191,69521204589670402100478086),(1192,100616656593031),(1193,68725987016736),(1194,139104395591853),(1195,1094503917571219657),(1196,563003283695140889),(1197,9187577559523492823249),(1198,9335147007963584495797),(1199,837765199746654355),(1200,114906549289064),(1201,53332488683545),(1202,1121530462130856089),(1203,1085489020191482032),(1204,83571004678233),(1205,62129655521327),(1206,623996742240588306150480822446),(1207,8486331036855090659496),(1208,544997684231815238),(1209,824256049930616982),(1210,116010826260627),(1211,8523413676186859257991),(1212,1121523315976634537),(1213,1121523315976364201),(1214,1121529913046130869),(1215,963882484068057287),(1216,8966176093294126874824),(1217,1044962122311319752),(1218,65289410679062857111486612),(1219,129207784546474),(1220,1121530463808970968),(1221,1139547611231781084),(1222,846779546229506194),(1223,972895731106103367),(1224,1080992019110232231),(1225,134698563764284),(1226,1121529911972389045),(1227,4462655053787590042416666524139660),(1228,1080947480969617441),(1229,9298276039463033012434),(1230,8707921672960839467182),(1231,391858802347540486),(1232,73752592536779443454320793),(1233,129758144512204),(1234,76473524289237686672859340),(1235,1139544312227045589),(1236,972895731105456151),(1237,50583038287901),(1238,1139544861982859464),(1239,1121524415823773900),(1240,851278747542053002),(1241,128101225758808),(1242,6936818041062713122950),(1243,1121528814205984976),(1244,134702188167317),(1245,101167352135815),(1246,9187577560622870315190),(1247,1099011914909532372),(1248,8486466160789045043374),(1249,1135039057962598461),(1250,94018714427538),(1251,1116994424494416024),(1252,8633918497494601515146),(1253,1121523315976626345),(1254,56630755123282),(1255,76473708761179823500034248),(1256,133605831123122),(1257,9298244509318241714380),(1258,9335151511563212128460),(1259,66497229585940075653529739),(1260,224858516987944),(1261,134704335896755),(1262,9150666051479267770439),(1263,9187573055923462799573),(1264,3210111812980367835146),(1265,299615645535660739432410349608),(1266,8302025743848535466129),(1267,134706416558269),(1268,76171477315273469722001586),(1269,8633923006042299809964),(1270,11878727712),(1271,133602609111123),(1272,5030639290387072949238621306814614),(1273,8597223194669492920498),(1274,75264635322574957228515506),(1275,76171514199766513923891408),(1276,11878760480),(1277,75264524642039040540377120),(1278,8486331036855090684078),(1279,9187573055923462873301),(1280,255044967274293338469082218513),(1281,9003105606937009897652),(1282,129207783759947),(1283,1139544860908806301),(1284,9298240006267967611082),(1285,76171292834334579537576138),(1286,846779546095444138),(1287,544999332492271641),(1288,3210111812430612021254),(1289,1139543212648317132),(1290,33853944816845430664527933),(1291,33853797224871843798024232),(1292,65288746488181016082055303),(1293,62129386946607),(1294,97314363211856),(1295,563012083009781840),(1296,9187564043226314358984),(1297,9187451394952519974969),(1298,68723436552224),(1299,57181517660247),(1300,1139543212648267957),(1301,544757697290793403921059741836),(1302,7181402194),(1303,129758144512221),(1304,1121523315976298665),(1305,131955691233424),(1306,62128917282904),(1307,139103053611165),(1308,1139540462862213293),(1309,9335142504913780211913),(1310,132503232192657),(1311,544999334170198057),(1312,1121523315976626377),(1313,132506990485703),(1314,132506990485680),(1315,76171477315286115515269330),(1316,48384350699527),(1317,1094504467595583690),(1318,1139544311555875029),(1319,1139544311555596466),(1320,1040432130579177622),(1321,133605830058035),(1322,62871706699349633019265160),(1323,70124486732194071539032209),(1324,9335174024610325127337),(1325,127008761258150),(1326,544997684567400495),(1327,1094504467595583709),(1328,1080990361923018823),(1329,1089975025887764626),(1330,8929066404872709161106),(1331,1139543212648243401),(1332,76473524271223836979593404),(1333,846779546028187787),(1334,1058449279075721355),(1335,118207768879242),(1336,563016481458577449),(1337,138554169589835),(1338,73450914551752539801723033),(1339,4612231016110881308732),(1340,76171182131347189529133243),(1341,1139539910891774106),(1342,68727060889677),(1343,9298244509318174605513),(1344,9335169527061703000269),(1345,126447528566823),(1346,66526963531801),(1347,7584153617),(1348,1094477526137757862),(1349,114905475416096),(1350,133044866834483),(1351,8560329705972183711912),(1352,1139544862318362829),(1353,8929061901822569136274),(1354,136905572950073),(1355,9150422813660022513722),(1356,9187564032779745624237),(1357,136903762043084),(1358,1121523315976511686),(1359,1044962122311344342),(1360,136903761952921),(1361,9298275989429750079520),(1362,9298280542513307295960),(1363,76171514204273961841959128),(1364,9298280542513911234761),(1365,8892389116998885998797),(1366,1139539913106604205),(1367,1121498024121827481),(1368,1139541013624946888),(1369,68723436617760),(1370,1139539913106481325),(1371,1139547609687875765),(1372,1139547609419407541),(1373,8929070911221921120426),(1374,9335174016363987919017),(1375,842273746773524627),(1376,138553498664992),(1377,1121530462130856117),(1378,1135041812513849533),(1379,1103483076057931942),(1380,1139539913106366621),(1381,1121523315305160803),(1382,1121498024323219628),(1383,1121523865061089449),(1384,1121523315305275561),(1385,9335174030111171870889),(1386,65288746528717261354746001),(1387,623997044361407791259610415304),(1388,1035858704312188975),(1389,702645114417979425),(1390,9335137998015416770772),(1391,9039854957905986379926),(1392,119311374540951),(1393,9298275989428407902297),(1394,63228831531095),(1395,1121529912375042229),(1396,8966176069101918019757),(1397,131947905646624),(1398,616566985867709923647262515232),(1399,139104597278893),(1400,1094478076094898330),(1401,563012083009781857),(1402,1121529911972421813),(1403,98410049232934),(1404,53199119357155448965939336),(1405,626472924476854022259514900667),(1406,1139544862318100653),(1407,76473745663681218024734920),(1408,73450729886136926427529384),(1409,9187573052624927908041),(1410,9298280541960329830545),(1411,1139544862318485692),(1412,9187564044322335940742),(1413,76473708765686172778922184),(1414,1008927826257715356),(1415,224857711607857),(1416,72845455256526777952116878),(1417,36272091640008665385730100),(1418,121510599155912),(1419,127006881923177),(1420,309521281802277595749064212552),(1421,1121529913046376658),(1422,1121529913046393045),(1423,9003105611338009460948),(1424,1085495067505270953),(1425,9187577559523157213353),(1426,900812295659192457),(1427,1099011913835520147),(1428,9150666051479267909830),(1429,1121523315305160857),(1430,7932924208295196156042),(1431,626472622208523650349258932396),(1432,63227824889878),(1433,63227824889926),(1434,8965964399367460831366),(1435,16308322406),(1436,76473524275722489475809492),(1437,1139547609419415733),(1438,1139547609687883957),(1439,8892393620597372297385),(1440,1139544861915709645),(1441,1139544312226742453),(1442,8892375600151817486536),(1443,8523413671788208767118),(1444,9335151511563211866289),(1445,1135041812513890484),(1446,9298280542513306992820),(1447,1117024664621359281),(1448,37783396502006285545832488),(1449,111611974123661),(1450,74962367014719950362837190),(1451,74961665777173691131297888),(1452,116009685147786),(1453,6936818045462168944774),(1454,8965959894120512241802),(1455,32438814507037),(1456,136351656902713),(1457,1058448728716075162),(1458,544997684231667760),(1459,94018647244934),(1460,563016480384614425),(1461,1094503917571096746),(1462,563009333223710749),(1463,9150404769024406110233),(1464,2535600817008984088945030200721448),(1465,544988887400054809),(1466,1080994218401956011),(1467,68727597342752),(1468,68725651185696),(1469,213308745850927),(1470,123709890822301),(1471,32439150051353),(1472,222104838873135),(1473,554652753943625920310517301384),(1474,133605831155925),(1475,792729752825897095),(1476,1058449279075868826),(1477,72846451542859436610936974),(1478,1094503917571219669),(1479,72846377854976078946623630),(1480,1085463729074946190),(1481,119311374639250),(1482,139102986346675),(1483,9187564045425740357849),(1484,1044962122311000233),(1485,129207784259722),(1486,128651249983597),(1487,8117414157133615882380),(1488,70427603630808318149271692),(1489,139102986313901),(1490,1049465169229701254),(1491,1121529913046163637),(1492,73753440677124285508771914),(1493,1040428282691272873),(1494,103366643761299),(1495,1085497266528559277),(1496,544755278406032920444406988938),(1497,96768768655499),(1498,4543804506496269513908288044007562),(1499,9150670557827942441133),(1500,96218677100583),(1501,1008921229120831632),(1502,1135011021960126620),(1503,8966135548799832473746),(1504,9298276039463032750258),(1505,563012079787966481),(1506,1040432681274695830),(1507,1085495065357689003),(1508,8523413684433464967302),(1509,32438814482449),(1510,69823804979450584575099014),(1511,9335151502765642449052),(1512,9298122867041077305433),(1513,522480784532529207),(1514,129206173147179),(1515,9187451427389522673712),(1516,517946396499173414),(1517,9150666008039900545056),(1518,1085496714558021774),(1519,76171182131347188388020378),(1520,127008760782983),(1521,562982392168710161),(1522,66528238821401),(1523,8929075414271926919334),(1524,1139531665762648237),(1525,465519862336850895076083253388),(1526,9187577545770603921478),(1527,71333560143779537324466315),(1528,623996742129952889802278699058),(1529,9335174031210079281335),(1530,1121528814205796553),(1531,571996610354779223037291446446),(1532,131951059394602),(1533,9664061455),(1534,56630687957006),(1535,8965959893569615552647),(1536,569517102982069618609310728327),(1537,62129386684433),(1538,123152886497384),(1539,1008885488952279121),(1540,62128917250080),(1541,544750442702745451429784289418),(1542,16912228445),(1543,1085496717980573866),(1544,62128917135374),(1545,10469777441),(1546,68723436568618),(1547,846779546095444141),(1548,6936818043812968784040),(1549,9335169527061300076717),(1550,1135030266232471761),(1551,8892118868581959295122),(1552,824256600088977543),(1553,9298276039463032791218),(1554,4381495701185263034733794614706310),(1555,102816283992218),(1556,13061362219977393619018),(1557,136351858450599),(1558,1040455773099180166),(1559,1094503917571063974),(1560,1094503917638443174),(1561,102816753819818),(1562,1103514962096447634),(1563,101716571013289),(1564,9298212957725321977899),(1565,76473487157030168680571050),(1566,121510397894802),(1567,6862977020473640075402),(1568,9335169526511208620205),(1569,1139539913509134509),(1570,1139539913509036205),(1571,9335146978823103701131),(1572,1085495068646342832),(1573,1139543212648366256),(1574,37783396502000237560561704),(1575,7181303878),(1576,968374537145409671),(1577,73146911988722732079726738),(1578,1139547611231781052),(1579,435806883542358030672054009992),(1580,623994626140594960057253593254),(1581,1058470169796796554),(1582,1058470170803527855),(1583,138553297805468),(1584,123709286932626),(1585,1040455770549117063),(1586,792729753027223687),(1587,6899893028269067485329),(1588,788210208870621318),(1589,96217066512527),(1590,123709286916241),(1591,96768768532615),(1592,130304208887976),(1593,1040432681274704047),(1594,828762948562706598),(1595,1085466478122492072),(1596,132503232192687),(1597,1139540462124204220),(1598,1058470170803527819),(1599,1067456478330609837),(1600,130304678682797),(1601,1085496717980590253),(1602,623997044361407791257462661287),(1603,623997044361407791257462669479),(1604,65289410570967669760229521),(1605,9298244509318174744777),(1606,1121528814205984944),(1607,139104395862189),(1608,32438747373585),(1609,4612231016111619711064),(1610,8597223194668955984042),(1611,6510215197),(1612,7181303822),(1613,1053939081573384272),(1614,83569394024536),(1615,1094475326778589318),(1616,599232499111769452597506064552),(1617,65289927187896921448718471),(1618,56221839824645732097507474),(1619,626464157735231702525732356240),(1620,1085491219280551951),(1621,15772475506),(1622,76171219020334484220641449),(1623,128104850071694),(1624,9298280541963685331113),(1625,62129655382033),(1626,1040430481714544807),(1627,8634098642579275219111),(1628,15033565217),(1629,563013732679901276),(1630,1139539913106628796),(1631,900812294585450633),(1632,65288783476248604570755208),(1633,73146875099735434166681735),(1634,517972787999858726),(1635,128106460790951),(1636,130302598029450),(1637,702640713217220636),(1638,8744810635517526139046),(1639,114910240563337),(1640,14027415690),(1641,138554573168781),(1642,74962293209700666021634215),(1643,133605830647955),(1644,792729752087707787),(1645,9150666051479267508390),(1646,102815948316811),(1647,1099011914909589718),(1648,8707921672960638042284),(1649,1103480874954039442),(1650,824254950284607626),(1651,1121523862846480534),(1652,9298240006267967209642),(1653,7181451306),(1654,9298244509318241714317),(1655,85772310077578),(1656,1058442681200779430),(1657,1139539910891774109),(1658,9335169527061702738093),(1659,968375087236792473),(1660,8892389116999019921579),(1661,76171477315281164759933111),(1662,1139543211641249949),(1663,623996742166819330510323900585),(1664,9003105611335123452051),(1665,1139541010403442861),(1666,73450729886136926427553966),(1667,842273747646120104),(1668,1089950282312196177),(1669,53331280142350),(1670,914334090999971996),(1671,544999334170386488),(1672,563012083009683485),(1673,810742501195522185),(1674,6789226074074460078218),(1675,9187451427390327849020),(1676,6899906535768945041562),(1677,1085463728873414795),(1678,896317493198766215),(1679,1094477526137757831),(1680,6899911046515666509959),(1681,788210208870621322),(1682,544998782669103126),(1683,9334894773395344654475),(1684,1139514622124433576),(1685,9335065932719629418634),(1686,8634121186418619629703),(1687,101167351849095),(1688,136903225057464),(1689,75263934283242612441890950),(1690,9187491977930661314694),(1691,9298262511619103187123),(1692,842270998598623371),(1693,824254950485901447),(1694,851276548451647627),(1695,842270998262898835),(1696,842274297670353043),(1697,828762948696760467),(1698,8670987630975357599883),(1699,118209782145048),(1700,9298240006267967250602),(1701,968375087236792467),(1702,1040432681274720431),(1703,8523238036351483216022),(1704,8523413693229625057414),(1705,8965919329282165276698),(1706,16309346410),(1707,15503081578),(1708,136901614297260),(1709,1139513522210095258),(1710,75264635254996223537774744),(1711,1053939631262097546),(1712,824254950418882710),(1713,846779546028318867),(1714,1139547611231748280),(1715,96768767647783),(1716,468430990793433135),(1717,8634085101539662078048),(1718,544755279439118145865691332752),(1719,10469466139),(1720,15435751495),(1721,797233352721899662),(1722,98414411309094),(1723,1139544311555645621),(1724,94011465785382),(1725,851276548451680422),(1726,62126433886240),(1727,76171182140359338062487722),(1728,134702725259445),(1729,842273747645841542),(1730,1053968762481016846),(1731,1080965627274182828),(1732,837769598330101899),(1733,594274089419844137426158207116),(1734,1099011913835569335),(1735,1067480117562171565),(1736,792729753027199111),(1737,73449143430113391803678865),(1738,98967926202513),(1739,222109000056931),(1740,842259452384067718),(1741,34457559077345613054541851),(1742,37783396483989134968823856),(1743,37783396483986936012668976),(1744,76473598089726430331855014),(1745,74962256293718160435437736),(1746,1058442681200550027),(1747,1040455773099180175),(1748,824255500577259655),(1749,1121530463808970936),(1750,1121530462734844057),(1751,9187573052624927580329),(1752,1085497267669303441),(1753,954875281457422473),(1754,1094498968627724434),(1755,53332488224785),(1756,1035927981732978822),(1757,9187573055923462873297),(1758,579425760714622238660811366566),(1759,1085495067035623600),(1760,9335137998015349260457),(1761,8892123369431062618246),(1762,8929061902373466005673),(1763,4381530368342877992108297727049862),(1764,1049465169229701263),(1765,8302025743848803926161),(1766,626472924550591456755938697361),(1767,1139547611231649980),(1768,9335137971074227364009),(1769,563012079788089376),(1770,481918149437308975),(1771,1139543212782420168),(1772,1053944577856086063),(1773,62128916791325),(1774,1139543212648169648),(1775,8966176092743229816966),(1776,9150593935599905136672),(1777,79171347513376),(1778,139104060121269),(1779,517972787932618802),(1780,1139543212715114672),(1781,968376736571383955),(1782,9335174031207529119901),(1783,91816201084998),(1784,1085494517279621265),(1785,103916131229862),(1786,1085497264984948905),(1787,1085495617529675945),(1788,13691871375),(1789,1085468127255666827),(1790,65288746582760457151651976),(1791,8965680620357825290266),(1792,1094492919300546707),(1793,138542424916000),(1794,828762948562706567),(1795,842272098110234792),(1796,20771053623821256472193464819429810223),(1797,792729752825905286),(1798,130304678666394),(1799,8523413693229625106566),(1800,3570137421548684402711922130141318),(1801,3288653839),(1802,68727262158908),(1803,133047081689114),(1804,8892393607400950956176),(1805,136351656149024),(1806,788222853254332551),(1807,9187573052623585460403),(1808,62125561430054),(1809,563016481593106492),(1810,1121528813870096557),(1811,1121528812594897041),(1812,1058458625931436205),(1813,9187577528178015174688),(1814,9039999098385983758502),(1815,1103484724587069579),(1816,1049439880529387670),(1817,1121523314097201318),(1818,995398333932773533),(1819,9298262516566905512115),(1820,1121524414548639913),(1821,788225053955334286),(1822,842269349196734606),(1823,792729753094332555),(1824,1085496717980688557),(1825,824254950418817166),(1826,824254950418858126),(1827,6899906536868456636566),(1828,9334894775043940892811),(1829,1139547609419391129),(1830,4543804506497413293108400376414352),(1831,1085497268139008167),(1832,9335174031210079502548),(1833,6752183897313234911246),(1834,1121530462130831532),(1835,9335174031209408135340),(1836,131945422250016),(1837,63779392643122),(1838,133048692301874),(1839,6936818046012461826194),(1840,76473561196237181991485611),(1841,62870525914072482363588744),(1842,139100906021032),(1843,463901001410535438),(1844,824256599887650966),(1845,1139540460647669941),(1846,10470252679),(1847,136901614207129),(1848,1121528814205477009),(1849,131947905613856),(1850,131955958751264),(1851,1080947481573187616),(1852,128652524609583),(1853,1139543211641364653),(1854,1116992772810154000),(1855,9150404794860983148576),(1856,66524480462880),(1857,131945153814560),(1858,1080930434713772064),(1859,1117024661197414432),(1860,9298239962825848381472),(1861,1085481872895901865),(1862,9187564045972006076561),(1863,1058448728246075526),(1864,126449743486998),(1865,138554170409042),(1866,55616380669045303061651592),(1867,1139544310817661106),(1868,56825306493165181198278796),(1869,6899861494274374975636),(1870,134702188298408),(1871,606655908033303576105819775112),(1872,12483518599),(1873,66498483964537087903039633),(1874,1139547609419653304),(1875,76471457997153916479946886),(1876,4381495706021261492624337325392006),(1877,66498779112442267255906444),(1878,139101979648157),(1879,842258351462817825),(1880,74054823978158554413744268),(1881,569517707998579936209697046678),(1882,73450914358082912417685654),(1883,9335174031210683146397),(1884,1094492919233421465),(1885,544997681010171936),(1886,73450582433781526690152601),(1887,554662425350182837343914950792),(1888,1062978718367301770),(1889,623997043402050974995499638963),(1890,15704227922),(1891,1085468127255675049),(1892,127008761127081),(1893,824258249557745814),(1894,9150670557278186627245),(1895,9335169527061367193779),(1896,15704227866),(1897,138554169368602),(1898,100615582834826),(1899,9298253512118913179852),(1900,1080965627274166416),(1901,6899915548466227757198),(1902,1139544861915750605),(1903,1121515067961434281),(1904,1094498968694833299),(1905,1094498968694874259),(1906,9150409314410643521686),(1907,4868293340527363209823885051658376),(1908,76171514204273410609610896),(1909,128108541304966),(1910,96218677297201),(1911,117657945169943),(1912,1080963975791575094),(1913,9187564043226314383574),(1914,8633913964753821999162),(1915,616566985868164852638689968280),(1916,1094498969097773234),(1917,72846414644858892733243558),(1918,14160846940),(1919,15705202780),(1920,563016480384835609),(1921,1135030266232447120),(1922,1117015863091765307),(1923,1116992771535101984),(1924,85769088368699),(1925,1080932637227057211),(1926,1080992561818730555),(1927,8965680620357825290269),(1928,1094460479747358779),(1929,138553499295945),(1930,41875611089516366602817466194014461984),(1931,9187573055923462799541),(1934,109411206029450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087859,get4 s2087859 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087859 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac278cc1cb04dd 0x3c6e28c86230bbe 0x178e2aa85e30e11 0x37fc76281530b8e) (w 0x15144ef856d0f0a 0x3c6c212853f090a 0x10143bd86290a32 0x23464f4f1b8efe)) (q (w 0x12941518f1a9e3f 0x1dec0d0800d0a92 0xde42a48f151252 0x3c86151800c9e37) (w 0x14fc212842b0c46 0x3c6c0d085790a8a 0x152478a89290ef6 0x15dc2158ed69253))) (q (q (w 0x378c3bd4ed794be 0x6fa78dc5191e2b 0x44456a8ecd1d72 0x3c147838773034e) (w 0x2de45894de19bc2 0x156c244843f0886 0x2f72589ce1512a6 0xb5c00481bf011a)) (q (w 0x124424e8647120e 0xa8c1c38da50a7e 0x1a045894bdd95ce 0x18a428c877b1bc2) (w 0x3b5c78d83790a86 0x223a6f0c5491252 0x16141e5824903e6 0x1a1c2b685830752)))) (q (q (q (w 0x10942ab89a30d06 0x1ac42ef88db087a 0x38540aa81530cba 0xde428c87851bfe) (w 0x37e413d46838efa 0x109411381c10bb2 0x15b431181bf0b0a 0x26f42ef83430b3a)) (q (w 0x1ac434f869b120e 0x14645ee8e150c9e 0x3476b877d0ef6 0x1dec0d086831e42) (w 0xde44948ed71e26 0x9ee2a48de11972 0x1ac2341c42512cd 0x38540a9865b0bc6))) (q (q (w 0x1dfc3148ec51bfe 0x160c342880e8bc7 0x244c38f83cb0492 0x54c32d86b10aaa) (w 0x1df46ff8e151222 0x1a1e1bc877b0f0a 0x1c7e4fb89df1839 0x2446212842b11b5)) (q (w 0x24a600280dd129d 0x1e1a4b3c5b5159d 0x10141aa427b84f6 0x9ec28c8f0c86ab) (w 0x30761bd8f0e97bb 0x3c426f0c27b0f01 0xf7c2f34df98a32 0x197432d8a7116fa))))) (q (q (q (q (w 0xde428c86b10d5e 0x37863c28de11bf2 0x29c43bd855516a1 0xde435886af0f02) (w 0x9ec28c8de10f0a 0x151c5be8ed696a3 0x151e5a88bdd1606 0x3c4c47483791325)) (q (w 0x9ec28c85470a92 0x374438427b96a2 0x21c61a08cf68a8f 0x2c0e212842d1741) (w 0x2d4634d858b0c85 0x1e1a5cecb9d0f01 0x13946fc427b84f6 0xde42f144e584f6))) (q (q (w 0x178e25287850ef6 0x2f762728ed70a32 0x3c326b5cd6b0f65 0x3b5c5ee8de193ee) (w 0x125c29f84250a32 0x1a1a5eec4e504f6 0x54c32d85550e12 0x18a43bd8dff1c2a)) (q (w 0x17542b684a506f2 0x15563c285c50c12 0x1dec3be8c930f01 0x132428c87850aaa) (w 0x178c20f842b0822 0x9ec24b853f0a32 0x1dea2aacbdd09ca 0x14642aa84f5193a)))) (q (q (q (w 0x9ee13d84e50992 0x13962ac8a351331 0x266a2aac405123d 0x9ec3c345e39dfa) (w 0x196e6b78ed084f7 0x196a343cc130ef5 0x35ec35e465b8a32 0xc7431e8d8f1042)) (q (w 0x35840f08da3037e 0x15240068eb90222 0x229416587748e13 0xa0c0df86470f0a) (w 0x18942fc86b3040e 0xf3c2d488c907fe 0x3b143c08467146e 0x9ec2ad843d088e))) (q (q (w 0x14642a4877b0cb6 0x247e1518df09193 0x6fc4ccc2a50e65 0x19b4522861f0412) (w 0x119c3218a370d66 0x111c2248ec50f02 0x23242bc855b087a 0x152413d85190ef6)) (q (w 0xe4c4ae48c98cb6 0x2e414d829f037e 0x43c00480670116 0x3b1423384c70216) (w 0x1a1c0c783cf123e 0x1dec0d0803d001a 0x291248fc5491972 0x42c0a14bdd8546)))))) (q (q (q (q (q (w 0xa6c7054c9381d6 0x131c0df8c2b07a2 0x2efc0888ad50292 0x190c326866d1926) (w 0x247c2bc8ec508ce 0x68451b800d007a 0xd4413d85190ef6 0x23243438cb9031e)) (q (w 0x17ac52248c98a92 0x10ac5268540923f 0x1dea56aca5f0aee 0xedc5864d7b8a92) (w 0x37e62238780961b 0x14642f58a8b11b5 0x1464575854d161a 0x2a2e13d854d15aa))) (q (q (w 0x1dd46a38a69098d 0xeb445284e106e2 0x290c14187850ab2 0x146457585eb123e) (w 0x2a2c29e853b077a 0x290e13d88c91af6 0xea24d5c9ab0ecd 0x17ac5ee4a698516)) (q (w 0x2340e0802a97bb 0x242c28a6f07a2 0x268c2ec856d0466 0x33045014dff807a) (w 0x15dc38486b3103e 0x36942054e0b94be 0x18542ef82831bfe 0x1e046fc859f1282)))) (q (q (q (w 0x2f74705877d0f0a 0x684006803d1926 0x14f429d83bd1af6 0x63c2a48cb90d0e) (w 0x9ec1a888c91486 0x1a1c47f87669193 0x130c2a388289283 0x208413c800c8a8f)) (q (w 0xbdc1cb834704aa 0x162c2638491179e 0x290e2a4881f0b1a 0x156a5a8cb51098d) (w 0x9545818bdd8fd6 0x12442a08bcf072e 0x2b9c1a081b116a2 0x14642d389411486))) (q (q (w 0xc7c33289070d36 0x1a1c1a8883b0a8e 0x95434149418a92 0x15045e782ef037e) (w 0x15e44748a4d0c8a 0x241c41d8b0d1282 0x20024a0c5490cca 0x1dcc3bd87810342)) (q (w 0xe544108b4904f2 0xc4417781bf0682 0x16b42bc8645103e 0xd444a08a370b66) (w 0x1a6c41d831f120e 0x152413d88c90cca 0x107c46f8eb2903f 0x31546f281bf10ea))))) (q (q (q (q (w 0x2c3456a88e90bd6 0x152433289071076 0x237e575877a9043 0x237c4a0c1a10ef5) (w 0x3adc72b8e4b1487 0x207c4108a370b66 0x20ec34d85490a8e 0xd4428c88c90cca)) (q (w 0x25c43be454784f6 0x20866b7835a903f 0x23265868ad51221 0x156451a819b0ed9) (w 0x1f9c49f835a8337 0x1ebc0a8837708ce 0x1edc3b387b31356 0x196c56a88c91516))) (q (q (w 0x1504264827b0a32 0x151c2af8687092e 0x1db65b083ae8cb7 0x1f943bd84c91939) (w 0x151c2af865b0a7a 0x191a32dc51904f6 0x54420b493f896a 0x26ae27687b10ece)) (q (w 0x190c2bc89b709c9 0x109427a84c9096a 0x125c4d585410856 0x151c32d84ed0cca) (w 0x9ec51b851904f6 0x26ae2a3865b09e2 0xdc42ec821306b9 0x1d9e276876702a2)))) (q (q (q (w 0x21d40df82f1127d 0x139433288230b6a 0x107c27a84c90ece 0x2f3c2a084250856) (w 0x9ec4d58665092e 0x151c32d84ed0a32 0x151c32d84f1146e 0x3bfc4cd427b84f6)) (q (w 0x1d340c9876089cb 0x196e1c287868a8f 0x32ec516864f1751 0x9ec3bb4767880a) (w 0x1dfc3b38780927f 0x26ae2a485428ecf 0x3c4c24b89f70a11 0x2a2e1678e0693ef))) (q (q (w 0x5c40be8e3506da 0x5f60dc8cac82e3 0x1dea581ca6b1669 0x2a2c1b54b358ab6) (w 0x152478d4a8b86da 0x3b4c26c8d9a96a3 0x2e1a5d4c7851d8a 0x11f43234b8783c6)) (q (w 0x2eac5d983610012 0xe2447981bf03ae 0x32344178b03071a 0x20bc581838d123a) (w 0x2d4448ec2a3170e 0x32e25a8c9ab127e 0x152449f8b51123a 0x20344e4491d9356))))))) (q (q (q (q (q (q (w 0x110c5d485589393 0x263a5a8cb35087e 0x1014516843b08ce 0x18a42528b50931f) (w 0x2d4628c85490ef6 0x7945d4c11511f1 0x2bc402f8d98993b 0x10944fb4cad8ffe)) (q (w 0x1c7c24b84f50a7e 0x68238fc54916a2 0x15246bd89f7801a 0x1ec238fc91d0e3e) (w 0x1514272491d945a 0x139628c871f0af2 0xa8c39c81a31b6d 0x152429f879b0d06))) (q (q (w 0x15e42a2827b0a32 0x31e434141a38e3e 0x68c5d385490a7e 0x139438f85790a8a) (w 0x2c4c26d8a148347 0xf943e587571632 0xf962ac855b145a 0x24a451e81b517d5)) (q (w 0xdc420b864d029a 0xf941d684c908ce 0x15e430486290ab2 0x188c3bd877f0506) (w 0x2e9c3408519001a 0x10ac21284111e26 0x24fc2a4853f085a 0x15e42a289ab09ca)))) (q (q (q (w 0x6fa0d1c1a30e3e 0x68c65c8e711c4e 0x152429f842b174e 0x15e42a284e5127e) (w 0x67c78a41a38e3e 0x13965b083a887cb 0x1c7e5358d991605 0x76c50ac4c311f1)) (q (w 0x75c7194b139b1a 0xf540f1859a9633 0x25ae5ce896a96a3 0x1e1c3bf85550f01) (w 0x35ae6b587b8974f 0xb546ac81db062d 0x366e0ff85989b33 0x27226dbccdd037d))) (q (q (w 0x1d9c3c34dff905e 0x28320d1c5190346 0x1d9e1d5828306e2 0x2102703c329114a) (w 0x1892705c42b083e 0x245d2808b1e06 0xa8413c827d03aa 0xc2a5d2cecd037e)) (q (w 0x1e3c41c89711352 0x287463349a98f5e 0x1ba43be8cb90b3e 0x1e043c289a9088e) (w 0xacc16782d9174a 0x125c6c686470ada 0x14fc248849d0a8a 0x8c42a48ed71c16))))) (q (q (q (q (w 0x26a649f81a30a32 0x258a47bc32911ed 0x2b643c7874f16de 0x191c1598a1d96c2) (w 0x244429f8491093a 0x26a428c8773001a 0x68c2a48ed71e26 0x34420382c495b3)) (q (w 0x20bc28985150016 0xdc41bf836b029a 0x1eca005c2b30c52 0xea41d5828b0342) (w 0x28743c38b610016 0x9ec28c8773001a 0x3b5c4d4893f1356 0x2e56c81a30a92))) (q (q (w 0x346248849d1b19 0x846c58bfb0c55 0x130c3f788f90382 0x38d43b989111c52) (w 0x10b42128f131356 0x25b46c6853f083e 0xb540d18ed701a2 0x24fc4d485490016)) (q (w 0x17641418d788017 0xb1620f842b0d06 0x5c40df8c1f1d35 0x2bd4323890705b2) (w 0x2a6c248849f093a 0x5c61188e0b0a7e 0xa0c0e5864b0ea9 0x3572162c683058a)))) (q (q (q (w 0x124424e8af5120e 0x14fc16287748c57 0x3862162c77b0c56 0x38a42158af51d1a) (w 0x2c5454d87d9096a 0x5c40068773058a 0x3b5c3bb8f131356 0x9ec0d1800b0a92)) (q (w 0x2a6c24e88e882e3 0x1e02162cf130a7e 0x345214911946a 0x1ddc0b882c51c16) (w 0x3b5c005827b0a32 0x28d20b8c5490346 0x37ac74742c58992 0x17647148d591a3e))) (q (q (w 0x34429f842b083e 0x68c2a4800b127e 0xa0c452400b82e2 0x12c10f41718d06) (w 0x105c1c082670026 0xeac378898f19d6 0x229418580fb0196 0xacc3bf8329145a)) (q (w 0x151474b84970ada 0x1d8428c81710a82 0x2c343827b0f0a 0x2ecc40640138a92) (w 0x381c1098cea8197 0x28b423386430ada 0x4c34388de82e3 0x4e3ba85490a32)))))) (q (q (q (q (q (w 0x68e005854915a9 0x65e3b081970e65 0x118c20582a31b49 0x87e2f588db1082) (w 0x102c02b805d0171 0x312c2ec81b1041e 0x28f40df8361001a 0xe2c1c78e97043e)) (q (w 0x236c63d854108c6 0x2c58685eb1192 0x99e3b383ae843f 0x9ee3c282311c0d) (w 0x1e0475d86e90f6d 0x146413d87730703 0x68c49f821f0eea 0x152434385490026))) (q (q (w 0x88c1f480148027 0x16a42d8895d037e 0x1c7c0f18b511a5a 0x37c41f240158722) (w 0xe045b083af0506 0x1e3c5b9874e843f 0x1dcc006821f0f2e 0x156c48e421f802a)) (q (w 0x31bc21e84c708ce 0x16dc150862510de 0x35dc28c8c41037e 0x1a3213dc3d10af2) (w 0x1ecc3ed81710c9e 0x5c63d887b71072 0x13cc0878eff098d 0x9ec0b883d117b6)))) (q (q (q (w 0xe4451b821f0e3e 0x24fc009800b0a72 0x43c3a741718a32 0x119c26484e1098e) (w 0x1e3c3c88a2d0ab2 0x1c7c1e881710f2e 0x4c29c8391146e 0x5c628c800b127e)) (q (w 0x1dfc5168a531439 0x5c43b9800d0af2 0x28dc29c8519043e 0x5c60058013127e) (w 0x38f46bb8e1d037d 0x1c7c00a808d0af2 0x344a040158722 0x5c465c8015043f))) (q (q (w 0x4c49f8a370a72 0x13cc3b640158016 0x81c0168cb907fe 0xb3c0df829f0412) (w 0xda41e885eb0506 0x8c438f8841141a 0xa0c3b641718722 0x1e121c0c91f04f7)) (q (w 0x1ba43c943e59d0a 0x25041c083e50f1e 0x102c0b88773001a 0x146400a8a6d19e6) (w 0xe4451b85390a7a 0x4e0058013127e 0x236a00ac4050efd 0x37920b8c5eb18f6))))) (q (q (q (q (w 0x18aa1c0cd770b9e 0x2b6c2ac43e5892e 0x16d459f8d648b53 0x16a43bd462b837e) (w 0x13246c3820b0186 0x19942d789071aca 0x190c2bc8b190362 0x18ac48384b50976)) (q (w 0xe3c212842d037e 0x2f3c2a086b90716 0x1524332851907ca 0x315412c8a0c87cb) (w 0x241c0df838f0446 0xf9427a8e4b001a 0x4c332893f0a92 0x12d441443e58016))) (q (q (w 0x17640df8361120e 0x1ae41c5838f083e 0x15243328bcf0a82 0x6fc1c78afc885b) (w 0x125c57a890711d2 0x1524586842d0922 0x199449f83e50346 0x320d1c00b0026)) (q (w 0x2dd42bc88e7141a 0x1a6c2d685b31692 0xf9633283911536 0x17cc2e78c33037d) (w 0x37b448283e50bb6 0x28dc332853d0a72 0x14ec29c8afb0722 0x24fc00981a30a7a)))) (q (q (q (w 0x27143ff40138016 0x3b8c49c88f315e2 0x2bc402f87fe8347 0x35346f281be87cb) (w 0x3804004442d853a 0x347358d27069e 0x187c64e85ab085a 0x34416a8683139e)) (q (w 0x10b621584250a92 0x784623890911f1 0x349c35b8b128b53 0x27c2315c2d5107a) (w 0x44c0ae46b985aa 0x39ac31589c90d72 0x10ac64e87090b52 0x16a606885490a82))) (q (q (w 0x10b42d485790345 0x2c2a48b0d0a82 0x68e009893f01a2 0x347c11c800d11b9) (w 0x32b43ff83e518a2 0xb540d185390722 0x68e009800b127e 0x1fba216c38f15d1)) (q (w 0x6fc48488f903b2 0x382c2ec8e6b046a 0x2b542a0842b083e 0x2c009842d01a2) (w 0xe041a745418a92 0x347c47c8eb503b2 0xe4465687ff022a 0x2c0d1893f0a82)))))))) (q (q (q (q (q (q (q (w 0x36640df41a38026 0x241f2838b071e 0x19946c6847d193a 0x20ec25c83188703) (w 0xe042bc842d1ab2 0x19945f982d51b1a 0x2c00981a3127e 0x4e596831c8017)) (q (w 0x6fc6838c330631 0x74c61b831a8347 0x2b0c0df43818346 0x8245d945419c5e) (w 0x15062a081d3159e 0x1b922d4c01f1a75 0x3b6c3b9462b9a7a 0x1c2613e87728d73))) (q (q (w 0x1dd23b3c07f010a 0xa468e476d9dde 0x19944158afe8fdf 0x232617b8e569057) (w 0x239e3bf8d71189d 0x128c32480d701e9 0x23ce33389068c93 0x24763bf8f090eed)) (q (w 0x9fa48fc02103d9 0x24fe0f68bb3011e 0x263e22786171345 0x9f24d4c5670d3d) (w 0x1ea24d5c2791b92 0x17724e2c4051b0a 0x6124e4c2311a1a 0x137c38249f180ce)))) (q (q (q (w 0xbec1a344df89b6 0x294e6398772943b 0x35f41d5831f0506 0x2b1c34f4ac3875a) (w 0x89c2be4ad58676 0xa6c5c38279185a 0x2b6e01383d895b3 0x1bb2164c2c91a95)) (q (w 0x1bb6350869f0b66 0x2bee21f851d0ab5 0x46257ec2051b89 0x2eba586c003000e) (w 0xcf452b4b138bf2 0x248252bc1db0b56 0x155a58ac9b704b2 0x1f6406144cf899e))) (q (q (w 0x2bc0c64b2d8286 0x2d261bc8a76967f 0x184a5b7c4011411 0x1c66c4ba58bbe) (w 0x61409d80c2979f 0xdc41d6413b80e6 0x3106491856a97e7 0xe146be4c7b835a)) (q (w 0x157c76f883099b3 0x347668685d899e7 0x38f269dc08f1169 0xb4c69f4d3d8116) (w 0x35761888d389a7f 0x77c6c14d778c56 0xc626bcc31b0632 0x7842cd4d85867e))))) (q (q (q (q (w 0x268c29a86c09b33 0x316c53589c89b93 0x25de0f289769393 0x1884311857b131d) (w 0x16d4591498f991a 0x37ae55081c29647 0x273a6f6cc6d13c9 0xeec2278aab0b56)) (q (w 0x37dc56e4e01876e 0x381e236851695bb 0x19cc34f82f70d7d 0x95412d80c28ce7) (w 0x2c8c2b289069c33 0x387609587849647 0x2e42717c41f0815 0x1c825e3c29d178e))) (q (q (w 0x1c8634f82f7120e 0x2aea3d5c46d0f55 0x10047034e359866 0x2b1e17d8ac69cd7) (w 0x916125824506b9 0x314a125c2890e8d 0x15f2629c00700c6 0x16d4424897915a6)) (q (w 0x1e74733878c95a7 0x11b425947bb8f76 0x3a1623686329ce3 0x268a746c19d0699) (w 0x305a747c5d5083a 0x74c63a4eb3853a 0x164a75bc33f1d6b 0x15aa75dc98307d6)))) (q (q (q (w 0x30c01e813f16fa 0x14c459c413f80e2 0x297e2bb854914be 0x2ce6418803d01a5) (w 0x2ad453d80611c5d 0x8242de4ecd8e1a 0x3b5e4088d8c9da7 0x3b7e0e08bfb04d9)) (q (w 0x3072404c809075d 0x1c2c65a4c1d8a4e 0x272402e8d45116a 0x8c42bb8b6b1736) (w 0x336c6d38b469393 0x32d61098b9a968f 0x18ca71dc2271c75 0xe3c5f44eef8ada))) (q (q (w 0x157c5a084ea97d3 0x350c5ae4b418d3e 0x14647684b5d85aa 0x1e1c1c78d030d82) (w 0x350e16a8c27029a 0x1dcc77ec8d304d1 0x9341288095017e 0x358c2b085630426)) (q (w 0xe3c68186c1175a 0xc740e08007000a 0x381a5d6cc2701b6 0x1f2c3e98eff880a) (w 0x15245d687cb8f5a 0x1f2a3e9cc27029a 0x1f2e613814d0a92 0x349c6818d2b0d81)))))) (q (q (q (q (q (w 0x350c3e987cb071e 0x22bc76247cb984e 0x1f4e3bc878308da 0x1f2c2a4838f0566) (w 0x6e40de86a31a86 0x22be4e284368f97 0x15244e2c38f0fa5 0xbfc1788646975b)) (q (w 0xc9611383249a57 0x2b8618d8ae10d41 0x32526a1c31f0755 0xbc0604c958c3a) (w 0x14dc7514f03811a 0x3c1600f81429d47 0x30a784c5ab0c49 0x3e2229c07308a6))) (q (q (w 0x376c3c04f0d893e 0x1a72787c7610ef6 0x38b610281fd1c5a 0x3c460dd81bd0555) (w 0x1412789c02307b1 0x28743504f15801a 0x38947594a1d8d36 0x17862f086ac9e37)) (q (w 0x2744790c0e308fd 0xb3c385836b0c9a 0x9f448f82788e17 0xb7607282dc923f) (w 0xc3417280c90d91 0xa5414883ab0612 0x8c413340c9875e 0x19c459c8dcc8523)))) (q (q (q (w 0xb960d68e4b0d3e 0x3c4a364c1f9142d 0x3c2413f859707d6 0x4c22cbc5ab03ae) (w 0x9b250bcdab1696 0x191a59cc0850512 0x47608e82cf187a 0x18922e5c4050b95)) (q (w 0x335c23f4e4b891a 0x3c82791c36b0c9a 0x21bc6eb44918922 0x191c102848f0c42) (w 0x19942da8d651092 0xda411885789baf 0x9fc48a8f129e43 0x3c960df8cb7109e))) (q (q (w 0x1e0a793c4050a2d 0x230a77fc77f1dfe 0xa36136826f051a 0x1c12426c84d095d) (w 0x222a220c4450882 0x14b42ad48c3840a 0x3ca61bc86b08a5b 0x1622795c6510d55)) (q (w 0x2e6a0e6c575039a 0x22c1584f2d8aee 0x3cbe1178bb30502 0x15bc4a584c90da9) (w 0x12fc58c46d5878e 0x22943c244bf95a2 0x37666ec87869e63 0xc2a799c1c104d9))))) (q (q (q (q (w 0x21aa3c7c78f1072 0xd7a79ac1b90bf2 0xa845d5435f857a 0x30c028807c9e6f) (w 0x107452a4f398182 0x3cee24a818a94ab 0x208a644c1a71911 0xdb2411cddd0412)) (q (w 0x7f43fc4ddd82ba 0x2aea79ec23104fa 0x1b3279fc6bf1262 0x15ec62d40c5818a) (w 0x8c414f808b1756 0xfec46b4f419e7a 0x5121fdc141028a 0x3342052c147014a))) (q (q (w 0x5640c148d780ba 0x13e427f8b0a9e87 0x35a62cf8d689e8b 0x38ba05bc0b7167d) (w 0x2ad413085d900ae 0x1ee259fc22b0be6 0x1f640834c119822 0x13b46d68118820f)) (q (w 0x3d1c5ce8c049e8f 0x20fc2ce8b4b003e 0xc6c2da87810412 0xb4c3c38b4d0406) (w 0x301616a82c70626 0xb545a682091d6d 0x15027a4c313058e 0x26d22a0cc050372)))) (q (q (q (w 0x31cc50b8f2f04aa 0x3b0a4dac059003e 0x2d342df83b907f2 0xc4c602c2c705aa) (w 0x3cbe63b82789d87 0xb542a089b51d86 0x8bc18a8313058e 0xb1c7638f2e8a83)) (q (w 0xb1c31581be936b 0x3c52761cf49062a 0x2e92699c4bd1a66 0x141441886c10896) (w 0x14640cd877a8a0b 0x2dd40da8beb0d82 0x14141db84fd00f6 0x2d343c084c90932))) (q (q (w 0xa8439986a10d3a 0xd9c1118e430412 0x16a4141888b06c2 0xb4c16a87f91c0a) (w 0x4346978315058e 0x14161898d83022a 0x152a5d2c3c50f05 0x2712702cd83022a)) (q (w 0x16b40df857b1886 0x1a7c3508d370b72 0xedc1dc8e0509d6 0x45416382d50566) (w 0x2eb24e2c3131b06 0x1b543bf4bad956a 0x1b563c187790efa 0x15ea4bdc57d12f6))))))) (q (q (q (q (q (q (w 0x1b041b085d71c66 0x2d0433883bd0be2 0x20c45d681bf12f6 0xc5407d82c70566) (w 0xb541898027022a 0x381643b8e8e92f7 0x6ac69b83bb00f9 0x381406080bd1352)) (q (w 0x15ec5cd821317f2 0x6e410485af0b6a 0x1dcc16382d5169a 0x3a1674287829c67) (w 0x26a43278f2f8ef2 0x6fc1158b9b0ada 0x34bc08a80191c66 0xc4c16389c512f6))) (q (q (w 0x3d262828d8305aa 0x300e3c08c030e65 0x3d362ce8f4b91a6 0x33447a7c25f0bb1) (w 0x3d347a480c10172 0x8ac5cd857b142e 0x34bc00c8e33037e 0x27144bd8b4d0ee6)) (q (w 0x360c18982c70a0a 0x6ac52a4f4985aa 0x1c3412a840b1a1a 0x15ec50b8f4d1e92) (w 0x38cc0df822b1736 0x2d3400c8d2f0ee6 0x360c28289c512f6 0x1416163831305aa)))) (q (q (q (w 0x14142be859b0da9 0x45418a80fb05aa 0x14161898d83004e 0x1d343bd84d11295) (w 0x1df43bc810d01f6 0x25ee6c18505022a 0x6fa42fc85f0f5d 0x1a7a4e2c5b51c82)) (q (w 0x1e0c31a864f1cea 0x16642b685a70ef6 0x14144a0897b0b36 0xc5418982d50566) (w 0x14166c18027021a 0x25ee3c08af30f0d 0x183a52ac28b11a9 0x2bce3c08787173a))) (q (q (w 0x1e043c38b9d0c21 0x39d61e38e709c67 0x3d2605e82510471 0x1e025f4c53517d1) (w 0x12f43bc4f4d8516 0x19640e2869f08e2 0x18d431c85850c9e 0x8f43c18c0f10ba)) (q (w 0x6fc11489b50ee6 0x16742da857b0efa 0xacc5a68a170f0e 0x14140248315058e) (w 0xf12024c2d50626 0x1af4030864f0bb2 0x323c1148e49136e 0x4ac0dc85f9071e))))) (q (q (q (q (w 0xb5415987830092 0x8bc4da40498a0a 0x2a6c5508118878b 0x38dc7588d3688e3) (w 0x252c3df84ae8d7b 0x1cfa4dac7790f7f 0xc5414049b7950e 0x1d82550c505045e)) (q (w 0x2d6c1c8877b1bb6 0xc55080590a82 0x250402487810a0a 0x141400181190a92) (w 0x1b922a0c77305a6 0x2a863b98505062a 0x1b525adcec30a09 0x392425f857b1a8a))) (q (q (w 0x3ec16a8aa106c6 0x15040888313062a 0x12fe3b98b5b0a0a 0x4441568b3f0fa5) (w 0x56c238854705ca 0xacc0df8e4917d2 0xc16382d305aa 0x12425f82630a0a)) (q (w 0x83c06945418626 0x36b428086710d42 0x2dd2550c18f0a8e 0x1b040c4836d085e) (w 0x2a84536853902b6 0x12428282c70a82 0x15aa2a0c313031e 0x1b403384711dd2)))) (q (q (q (w 0xc0ad8b7d0312 0x36b42808e9e80db 0x16e4107806d0a8e 0x183c3e64aa1831e) (w 0x9842b685df0c6a 0x118405a80ad185a 0x15ac1dd814b087a 0x193c69b8e371372)) (q (w 0x151c0888dad0a02 0x301411485ad00da 0x2d342ce8aa1037e 0xb4c16a82b30a82) (w 0x14140018315058e 0x87c189818f0092 0x34ca036c4bf04c6 0xc23883b70776))) (q (q (w 0x6fc5688ba4843f 0xb1c16a82b30bfa 0x11c6189869f0c9e 0x11c41de85ad1749) (w 0x1a7c338864f0566 0x12fc131821f0d42 0xc4c16a82d30a0a 0x17c471c81be88e3)) (q (w 0x1a843608471156a 0xb1c10f869f0ce2 0xb4c28284bf04c6 0x8d468e421f8626) (w 0x146403688de88e3 0x1dea2a0c049043e 0x8a41304aa19c56 0x146471b8aa0967f)))))) (q (q (q (q (q (w 0x2a862a0831300da 0x1a7c09b849b01ed 0xb4c35e818b0312 0x1541b64137858e) (w 0x1414550815b026e 0x237a09bc3130a82 0x12403681370ee2 0x13142cd406d8a82)) (q (w 0x3d1a2a0cc2d026f 0x270c1d646bd9696 0x177c2388b9c9387 0x1e043c3828b17ae) (w 0x1b435e8049097e 0xb4c16385050006 0x1b7a550c31305aa 0x38dc55084a102b6))) (q (q (w 0xb5435e869f1a6e 0xc18982c705a6 0x87c36fc06d0a0a 0x11c43e581be843f) (w 0x1a7c35086b30b72 0x87c29c883109fa 0x1414163806d0dbe 0x1762036c3130092)) (q (w 0xdc472c421f8812 0x98c006894108e3 0x1b7e02484bf00da 0x1dec46fcc0d11bd) (w 0x15b431a87829543 0x52c1078c050a82 0xacc0c785490232 0x193c5a68049062a)))) (q (q (q (w 0x1af434f8d370942 0xb1c28280030dbe 0x396418982d505a6 0x1b402484bf06e2) (w 0x150627b8ea4897f 0x1b5235ecf470d3d 0x16e41de821f0a92 0x1ad469a86a115a2)) (q (w 0x12fc72485410d7a 0x1b41b083630dbe 0xc4c07d82d305aa 0x1dea036c5050006) (w 0x301c3d944bf981a 0x25ac3c345058fd6 0x32e22a0c7810ef6 0x156a35ec18f0172))) (q (q (w 0x234c71946df897e 0x8d44508bde92d7 0xc034804695a3 0xc6c50b81ea80d3) (w 0x1e1c1c28730942f 0xd3414180690756 0x16d45a64731875e 0x151c1d54b4b867e)) (q (w 0x285c1a0831f1b6e 0xb1c03680031696 0x1641b6837105aa 0x6bc398405b80b6) (w 0x1cc62a381af854a 0x18842cc85ef1749 0x120c251864f0d2a 0x13ac2a4856107b2))))) (q (q (q (q (w 0x2d6e001844f11ea 0x1bc0328363167d 0x1a422f8bbb0bf6 0xfcc3988b5b0362) (w 0x6fc114805b0566 0xc443b98db701ea 0x285c1a082d3063e 0xb5403680031696)) (q (w 0x2f42494065858e 0x1894311876504be 0xd042a3831f0006 0x36dc2a38065035e) (w 0xd043b9805b037e 0xc0368a17063e 0x16e16a82c71696 0x10f434387711669))) (q (q (w 0x1a7c3278ba480cb 0x19422784eb00df 0xa7440e8e0d0c46 0x36dc0f08311183e) (w 0x16c11783c50702 0xb4c16a82b31696 0x321a02dc06d058e 0xe043158d7703c2)) (q (w 0x1b416382d5045e 0xb1c566831a80cb 0x353c64241af80da 0x1b416a81af0622) (w 0x1e041458e32835f 0xb545a6859d0ee6 0x2d342c68ad1058e 0xb1c16a831103d6)))) (q (q (q (w 0x1940d781b90006 0xc7c744436380b6 0xd043b98cdd0a8e 0x1940d783630636) (w 0x175a02dc06d00b6 0x25a42ae40658462 0x10f431187ea835f 0x10f43118df886c7)) (q (w 0x151c7448772878b 0x1cc60ed8a888927 0x285e0b08d3919dd 0x277c6d584fb068d) (w 0x6e40de8e270cce 0x277e6dd8b1489f7 0x302566c44b0871 0x22240df4b358356))) (q (q (w 0x36aa5a5c1ff167f 0x209a5a6c33b0cd2 0x2f8461f48278682 0x2d6e0f08c2d0006) (w 0x2eee0df81d308c9 0x23e25ebc06d0635 0x2ffa5efc029004e 0x93c3f04bff8042)) (q (w 0x135c2584c059a7e 0x355446a8786980f 0x23ec1278b4a983f 0x321e4a08e58990b) (w 0xc6418e8c8515e1 0x64c1d74c8585aa 0x30ee0de8c3a8327 0x180a68ecdf71891))))))))) (q (q (q (q (q (q (q (q (w 0xc5a5bacb751876 0x16d43124bd797ae 0x76419f8bd69a67 0x2aae1dd8aaa9a6b) (w 0x337a69bc6650c85 0xeec4d24cdf8016 0x243619c890c934b 0x3a8a52bc2a714ad)) (q (w 0x32040324d3f8356 0x1a60dc80689903 0x314a443c4f5110d 0x3944944c5380c2) (w 0x35162808f449253 0xfc25bacb750bfd 0x69c09d43f18772 0x165e15085968277))) (q (q (w 0x38b26bbcef91e45 0x6e47084ddb8b56 0xb9628082e49bef 0xfc21d0c3a11c11) (w 0x6b46e643f188b2 0x373614d8df688b3 0x1e2209fc1a7027d 0x13543824df78a3e)) (q (w 0xedc2dd4e09899a 0x38ae0d9814a9c23 0xef435f842b18a9 0x19942d785ad1cca) (w 0x38ce19487749c5b 0x222a71bce650d7d 0x2e40c6829f01e2 0x1f940a14e39834e)))) (q (q (q (w 0x366c6b24e4980e6 0x1df46b888589b37 0x3a263bc87850f02 0x1e1274fc89b0f05) (w 0x8ac5cd46c58d8a 0x2f44296874a9d47 0x15a4311452d8aba 0x1a7c33388f48e97)) (q (w 0x954311844f09d6 0x2f8c3994bd184ba 0x3ac61ad87769d4b 0xacc0da8185029a) (w 0xef4341800d12de 0x199c00680f7091a 0x954311825b06e2 0xb5c5e8839b04ba))) (q (q (w 0x6e44b781bd1942 0x12d478a4ec39c4a 0x1eba774c643170a 0x3342513ca270aba) (w 0x63c0c28ef980c2 0x139c24d8779144e 0x15b42bc85d90fea 0x126e264843d1dd2)) (q (w 0x126a513c05900d1 0x167412d824f0fb2 0xe6c12e82550c46 0x6e40de8ca117a2) (w 0x16cc761869f1c4a 0x1ed442f85848737 0x1324037449b8f5e 0x126c15987710aae))))) (q (q (q (q (w 0xe345808bd70382 0x22ba037c1b91c4a 0x16ce3b9858597f6 0x2714037845b0a92) (w 0x10f41cd8b010af6 0x97412a81bd0c46 0x167471281b912de 0x97412a862080df)) (q (w 0x41c4c5406f80de 0x1bc1c78ca11076 0x389412a81b9037a 0x2ff43d7406f84ba) (w 0x12d43bc8cb90aba 0x12342ec85790c86 0x10f41278e250fea 0x159431086930992))) (q (q (w 0xe6e12e82550c46 0x118c323808b193d 0x188c2b2839b091e 0x954310869300fe) (w 0x2e4413c81df04ba 0xe6e12a806f049e 0x1932247c48d011d 0x199c24747af862a)) (q (w 0x131a3dac1df0d3e 0x130c56f47af8f5e 0x1df23d7c69f0f5e 0x1ebc3bc87f597fa) (w 0x205c3da881d0af2 0x9e40ef8e250736 0x10f41278b9100fe 0x95412e806f0c46)))) (q (q (q (w 0x350469c80088737 0x9e40ef839b05aa 0xe6e0378255049e 0x1ebe0048d4b0da9) (w 0x12407d827903be 0x95412780491a72 0x15ec12e806f00ca 0x35e2024c39b1c4a)) (q (w 0xe3c024831900b6 0x19c4296404980de 0x146434f84c7030a 0x6842ae855b0992) (w 0x389c054849b0282 0x38941ed808f08b6 0x6e46678a4504b6 0x188c21e86210b3a))) (q (q (w 0x7045c8825d04aa 0x1bc127827903be 0x3844ba800704aa 0x1240de82df01ae) (w 0x682024c39b0632 0x1962ae80090212 0x19468d8cb90ab9 0x16740ef81c10936)) (q (w 0x12413c843d0c42 0xe6c311857b0bae 0x3894127825d00de 0x22ba032c4c904aa) (w 0x175c03f806509da 0x188c21e839b0af6 0x93c5c8825504ba 0x22ba032ce2500de)))))) (q (q (q (q (q (w 0x2b1224dc43d0a92 0x126c34f846312aa 0xe6c2bd85d700ca 0x9743118b9100fe) (w 0x38940378255049e 0x19404587ae80cb 0x3ec13c831503be 0x2e442bd85d70092)) (q (w 0x954037839b049e 0xeaa024ce2504ba 0x67455940659282 0x1e1c3bb87330e9a) (w 0x1be1dc845b135a 0x188c03786bd0755 0x1a5418f86210eca 0x334400188d70c42))) (q (q (w 0x96c1b885d90c46 0x97412a80490682 0x15ec7204049849e 0x3344030804911f6) (w 0x188c712824f0bb2 0x2472024c25d04aa 0x126e2a4806f8ee2 0x35bc20285210a29)) (q (w 0x1dec3bf87610eee 0x1a1c78744ed8a92 0x1e123d7c5490a5b 0x4aa3dac77b16e6) (w 0x1ed43c0898b0bf2 0x1d84290877b0dd2 0x2da43c248178ef6 0x15244a9877a90bf)))) (q (q (q (w 0x11dc3338648923b 0x6fc3318e270af2 0x11244fd89670e66 0x1ba42ad8781087a) (w 0xe1448e84c915ce 0x205c3c3885f0a42 0x1dec3b081950016 0xeaa324c74d0a92)) (q (w 0x1dd41c2891d864e 0x2c40b87870c92 0x15243bd8761032a 0x228c79e41958e9a) (w 0x205e5ca81be8c93 0x9f427782591a92 0x75c11988a3108a 0x2d443f1859b0012))) (q (q (w 0x11f426084770c8a 0x254e00589170aee 0x33a2324c64918b5 0x1f8c119884509de) (w 0x291c23e84c10012 0x2d440de866f0cda 0x16ac5cc44ef8aee 0x2f024d6cc83037e)) (q (w 0x32046228f2d1b12 0x26b40df8da3044e 0x33442ec49ad8aee 0x207414e8623138b) (w 0xef240ec5ef044e 0x2ecc2fb880d1d2e 0x5f41e783d5199a 0xa8442781d70c42))))) (q (q (q (q (w 0x2b4462d49fb8b56 0x2b1630389a2948b 0x2b7e4518d4904f9 0x3a3c31185a30c3d) (w 0x6525b4c9870bda 0x9f40c58bd1801a 0x94c5cd88a31142 0x181c669825904ba)) (q (w 0x12842a48a4d0016 0xeec4d184770c86 0x1e1478087769903 0x320e3a6877b0f0e) (w 0x327e2a48263001a 0xc4c650c023098d 0x37ec13f8c750012 0x327c3b982a103a6))) (q (q (w 0x11dc58e8a4d05aa 0xee44e883d31252 0x32042f781bf170a 0x151a64fc3bb1346) (w 0x1e1a68dc18f030e 0x217e3a6877b10be 0xdb26a5c3671a36 0x352c6bccb9b1142)) (q (w 0x17bc0df8649001a 0x45c2634d4b9346 0xd845cd800307b6 0x2efc324800d1a96) (w 0x32042f781bf193e 0x15244d183d31252 0x2e141dd83b90016 0x128458e89d1149a)))) (q (q (q (w 0x51a640c4770c86 0x7401180291db6 0x283264fc10f098e 0x283611786e51b72) (w 0x1f543cc83290615 0x3ec1b8878f1c2a 0xf6c00484c7141a 0x24a4159800d193e)) (q (w 0x10f4395478f8a92 0x684395c55b17b6 0x2efc3c784bf0ef6 0x193c2a48b1d0776) (w 0x320423b86430942 0xee44e88929149a 0x2b8c3f4478f970a 0x1cac37a851f0ebe))) (q (q (w 0xc44b46f58342 0x131c1ed80230052 0x1dec37a800d0222 0xee42a4878f05aa) (w 0x274458e8b850776 0x320423b86430c9e 0x31dc66d46f5949a 0x7840048a511766)) (q (w 0x2d4458e8ee30222 0x1cae37a8549001a 0x2943afc20d0691 0x1e3e2ca8897011e) (w 0x69c05989d31e1d 0x51c0a28045031e 0x1e3c0eb858f1856 0x2efc00380dd098e))))))) (q (q (q (q (q (q (w 0xee40068b510e56 0x2c744e88b850776 0x11dc32184a10a92 0x2ce37a8a4d1902) (w 0x58c0af80530319 0x1e3e46081868e57 0x29342a48b1d10bd 0x15243bd80b30342)) (q (w 0xdb40a68ed08167 0x147c70a83710fab 0x2d443c3880d045e 0x320423b86430c9e) (w 0x29344e880b30dea 0x9426347e99af6 0x5f2460c3d50b36 0x6524e9c1e703fa))) (q (q (w 0x16542d58a519b6e 0x23044068bdb13a6 0x1fa400684bf0342 0x1bd405982d51af6) (w 0x29344e88b1d1902 0x2ce2a48477170a 0x166c5e481d714a1 0x2cc4cd880d0982)) (q (w 0x82406546f585aa 0x1652065c1d71732 0x17dc0df85ab1c9e 0x19245e647e99cf6) (w 0x310c1be81bf077a 0x131a1bec2d50166 0xef431f83cf1652 0x1dd2460c00b13aa)))) (q (q (q (w 0x274e3c284e1141e 0x1d5c3ac84050fad 0x29361c8871e8faf 0x193c3ebc9d30fad) (w 0x1fcc1df84c10c86 0xb5408b88c1076e 0x1fa41de49d385b2 0x2c1be89d30e3a)) (q (w 0x131a1bec6f50166 0x203237ac6430d26 0xdf61be89cb14a2 0x34f43f4c0451d7d) (w 0x20342628db71372 0x29042a4800d0b26 0x274e4e581bf09ea 0x34f44dc80451c55))) (q (q (w 0x240df800d1b6e 0xb6432189d30d2a 0xdf44e584f51482 0x21843f449d38a92) (w 0x130c4068db71a7a 0x290427a81bf13a6 0xdf400680b31396 0x31fc36047e98a92)) (q (w 0x30ac403899b071e 0x18ac69e88610366 0x34059800b1b6e 0xdf440681bf0a92) (w 0xdf400680cb0fd2 0x32e2a4877b0a92 0xdf6038838d0315 0x1e142ac8dcf097d))))) (q (q (q (q (w 0xc3c19681270246 0x1dd41c6832d8612 0x6fc3bd874d032a 0x342cd81c103ba) (w 0xb540658b5107aa 0x32e00585490566 0x10c23f4cf271aa9 0x340c36049d3881e)) (q (w 0x5343f44a51871e 0x6fc3268467184e 0x13042c9859b0406 0x1dda065c0cb0c9a) (w 0x25ec6aa47e99c06 0x164c2d388430b3a 0x15243bd864d0982 0xc64006834e9087))) (q (q (w 0x146c191497b82c2 0x1e14762868d0a3a 0xc8e2ce83df0eea 0x201c571cb610755) (w 0x12341a486870366 0x3e436083711626 0xef43f98ead0bfa 0x6fc3bd823d0646)) (q (w 0x13042cd85930406 0x80c4bd854908ce 0x130c26085930b36 0x267436043238a92) (w 0x2f0419189ad0be6 0x166c10181bf1086 0x11f4260864f0b26 0x2cc005864d0c8a)))) (q (q (q (w 0x2f40da43238196 0x6540c5818d00b2 0x2c12c825f08ba 0x2f4222ec549001a) (w 0xa9455048438a92 0x17c0c781b504c2 0x2c22e818b031a 0x210c0358549001a)) (q (w 0x1e14542874c88bb 0x1a7c22e83710ef6 0x2cc07b8765096a 0x6fc0f283110012) (w 0x78400689db03b6 0x164c23e82db0b36 0x152406583230982 0x166c0ed81bf15de))) (q (q (w 0x11f426089db05b6 0x117619180cb0016 0x17cc66d83151181 0x25ee0dc85f90bfa) (w 0x93c12a88331085 0x19944bd86c1072a 0x131418d497b8016 0x2c762ca859b0d2a)) (q (w 0x2ca625d858f0d41 0x2ca437ac6f50b25 0x190c58e83150622 0x76c09b831a963b) (w 0x19fc4bd81bf1d92 0x190c19180b3163a 0x1f5c3bd413788ba 0x1e8454b8c088faf)))))) (q (q (q (q (q (w 0x30c0c783590f36 0x32bc2118213011e 0x33847478a4b108a 0x83c10486c106e2) (w 0x51c3eb8da10b56 0xacc0df85ab041e 0xefc2ca86650c9e 0x323c589497b8b36)) (q (w 0x6e42fe8cdb0d82 0x296c1de866512f6 0x16542cd84bb0ebe 0x14059800b0a92) (w 0x2efc06e80d7000e 0x199419180cb026e 0x22d23afc45d0c86 0x6fc0f38b13091e))) (q (q (w 0x123c2d58e4e891f 0x1c741de85f70d82 0xefc79687d6891f 0x75c2c9800d046e) (w 0x14b238ec1b90406 0x79c62288c110ce 0x1d7c247871d037e 0x2cc00585490cca)) (q (w 0x1c00286430c9e 0x2efc06e80d719ae 0xc8c065845d026e 0x62c0d38d3a891f) (w 0xd1c29680770f1e 0x1c760f3800b0a92 0x20623afc2271e59 0x163c594871d0bf6)))) (q (q (q (w 0x6140ca458f83ce 0x1d405284310152 0x2c1f48897011e 0x15043b94075881e) (w 0xf4c2a480750153 0x163c2ca85a70d2a 0x6fc1de86f50976 0x123c4cd89cb1482)) (q (w 0x1c66b80d701ba 0x190c09b8bbf000a 0x2cc065832308ba 0x32e2a48a4280eb) (w 0x4de0398cd31345 0x34065c4bf0195 0x152455043238a92 0x6fc113891e88bb))) (q (q (w 0x32e2a480ca891f 0x3e22c7c5a31a91 0x2a822d1c9b91dc2 0x29bc0a485fb831e) (w 0x83c5d985490196 0xc8c2c7848f0406 0x26f403a86930d2a 0x163e3f5855c8197)) (q (w 0x1bd621784230ba9 0x163a38ec8c31a91 0x32e4350877b0992 0x3524445829f0e3a) (w 0x39cc3bd458f8a92 0x1a8441284c91282 0x24a4326471d8a92 0x1dc42ad47d788fa))))) (q (q (q (q (w 0x3dc0b1818b1033 0x2b141db86f50fae 0x25041cc877b1bf2 0x8cc38e8697068a) (w 0x163c24781b919d2 0x1d4059800b148a 0xc8e19189bd0a92 0xc8a2c7c18b0329)) (q (w 0x1dc45ed40cb8196 0x2b140d086f50316 0x8ac1b380f70ef6 0x29145cd89b1001a) (w 0x266c501847d15a2 0x2c0658bc10cfe 0x6fa065c5490166 0x25b411583239a6a))) (q (q (w 0xb5449c8b9b0012 0x22842c7471d95a2 0x2b1411b83990dea 0x152400680f70016) (w 0x1d40658ee30e3a 0x58c2c747d78166 0x1f5c127822d04a2 0x152400680f70016)) (q (w 0x1d40658ee30e3a 0x9742c7471d8166 0x17742eb88a100ae 0x3dc38e8ce91736) (w 0x1524059800b001a 0x58a38ec0cb1dc6 0xc941cc47d79142 0x6d409b818a864b)))) (q (q (q (w 0x152407b81950f1e 0x3b8c3eb80b30016 0x32c38e8a45064a 0x219e56f8b9a826f) (w 0x35840df88c1844e 0x32c38e81370222 0x2469a867e8197 0x65209bcee31272)) (q (w 0x130c32689b11ada 0x221404881b50056 0xe41e886a107e2 0x1407b83bd1536) (w 0x152400680750016 0x2cc5cd8237026e 0x268c2f781bf0b6a 0x193201cc0cb16d2))) (q (q (w 0x2a8a09bc47d05b2 0x12d43bd83f10342 0xe41de899b07a2 0x2e6c11b81370012) (w 0x268c2f781bf0166 0x32c2a4800d16d2 0xf4672681948073 0x1542c7c3990b1d)) (q (w 0x3dc450800b046a 0xe42a4800d000e 0x2da44d185ef0166 0x250c2c7471d8196) (w 0x1c07b88a10016 0x17bc0598549001a 0x15c0658b691346 0x163e01c871d0bba)))))))) (q (q (q (q (q (q (w 0x6d41b7878f0329 0xfdc108834b1c3e 0x13041f880430c36 0x3dc450800b096a) (w 0x16dc2a4800d000e 0x17bc0df80b3077a 0x1c740658b691346 0xc03a858f03de)) (q (w 0x81443240438072 0x266c54d86a1098e 0x16dc2c781170086 0xe40018007077a) (w 0x1d40598549001a 0x2da44d185ef037e 0x2fac0ca40398196 0x1ec0da80051d42))) (q (q (w 0x1234119827f011e 0x34cc1928c3703fe 0x16dc4378deb0d42 0x152450183bd0cfe) (w 0xe432482a10166 0x2da44d185ef037e 0x3dc1e840438196 0x31d4004833d011a)) (q (w 0x3b8c2a480b30016 0x9fc32483251bf6 0xe4150804303a6 0x2da44d185ef037e) (w 0x7f417540398196 0x10e658833f12ce 0x38c2065c1fd12e5 0x130c065887f041a)))) (q (q (q (w 0x10e0dc80431336 0x2a240f7cbbb0151 0xe402181b90a92 0x33ec0f742eb8166) (w 0x346a0f7c1b9067e 0x2a2192c18f0e56 0x10c0e983d18a92 0x242a2c7c0b30072)) (q (w 0x824175471d942a 0x19344cd83130d42 0x163c05984bd0986 0x32c0f7831a85d7) (w 0x1524021858f05d6 0x1502021c0390166 0x9fa0f7c5490072 0x7bc3b98bb31e3a))) (q (q (w 0x190c4cd8697098e 0x7be18d8ee30166 0x58c0468bb50f5d 0x15245d9827f0012) (w 0xedc07b80a90016 0x1d405988e90682 0xc6c77185490072 0x1c740f789db096a)) (q (w 0xffc3fb42eb863a 0x5c3fbc02d0b1f 0x24046823b04a2 0x9fc13c8ccd081e) (w 0xd3c2de800d1766 0x7bc25a84c105d6 0x1d4059800b0a92 0x1c740218ee30072))))) (q (q (q (q (w 0x333400641ef8636 0x1ba175c34f10d6 0x58c12782510316 0x126a037cbb304f2) (w 0x2c2a481b50f1e 0x389c73c87768b7b 0xd0407b806f0ee6 0x2c0f781bf05d6)) (q (w 0x152401c80750166 0xc6c38e80431dc6 0x6d40c684ec80df 0x152412b8255054a) (w 0xa7400680f70016 0x6343d741ef8a92 0x3dc1e8829b036a 0x95412b800b0a92))) (q (q (w 0x1640b142eb83de 0x219665c87e88f5f 0xbac00688858536 0x15240378283037e) (w 0x10c77180390166 0x389c054406f8e3a 0x17c3d781b50502 0x17e0c5818d02c6)) (q (w 0x1dc0da81631761 0x1dca054c07100d6 0x9541278279190e 0x2a402f83710736) (w 0x1c7401c800b0a92 0x10c0df8ee301ee 0x130c4cd864d0626 0x17e03781110166)))) (q (q (q (w 0xbae44b82250501 0x1bc088805f0329 0xc54261864c80bf 0xff431f894e80df) (w 0x221c43884f5104a 0x1d4059867f0682 0x152400681df00de 0x24ac71f439b80be)) (q (w 0x5140a381b30162 0x190c0048311096a 0x340ef839b0c8a 0x2cc2a480f9032a) (w 0x17c03780431dc6 0x190c2338e928737 0x131a38ec5490072 0x13d4412863f1dd6))) (q (q (w 0x1c7433f834110e2 0x2cc2a4800d03be 0x1c7602f806f00ea 0x6343c787af1169) (w 0x62c1128162910f 0xa6c461c8b504fa 0x221c0da8c690152 0x1502443c0a903be)) (q (w 0x7ac75085bd1c4e 0x2c0df88870ee6 0x10c2a4803900ea 0x1c7407b839b00be) (w 0x15022decee30166 0x62c12a825d10d6 0x221c3b981eb1d42 0x3dc2de81bf0152)))))) (q (q (q (q (w 0x2c2a4839b0e3a 0x3b8c01c80750166 0x1502054c05f0086 0x94c12687730c42) (w 0xe3400487ff03be 0x7aa1cdc1bf1b6e 0xe6c0ae8e6d1a72 0x19fc18c81bf0d2a)) (q (w 0x2a449c82d5190a 0x3b8c021805f00de 0xe403a80b30a92 0x17e18f83ae8087) (w 0x2a6c263863f0d3e 0xffa054c5491972 0x2a44cd8ed3096a 0xda40168431077a))) (q (q (w 0x3acc141825704b2 0x152460b82231c7a 0x1fda1cdc8b50016 0x16f612b82590536) (w 0x163c0168e391e1d 0x247c12982510d7a 0x287445a81b90b7a 0x2c2a48bc70372)) (q (w 0x1c763f586de8b7b 0x94435e80bd0ef6 0x26441fa8549123e 0x145df84b50b7a) (w 0x941cd8a030cfe 0x840148003081e 0x6e40f481ed0036 0x2cc03a80390086)))) (w 0xfef 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,16309264599),(6,15033811097),(7,222655064268806),(9,7932924208295196278922),(10,1917003),(22,131956429430928),(28,9298253517066849673396),(33,9298253512118308888756),(35,435805674616520401644369838214),(36,75264524660117217234837677),(45,9298280512273448853643),(47,12415533088),(50,123155503349816),(52,53199119357152700186869899),(54,1121499123834839191),(55,8966135551548410093719),(58,1094501718212403380),(72,11678122127),(73,117659959230615),(79,68725986951200),(80,138553498140704),(82,65288783350142316842197135),(84,5050921695155648598056000759660592),(85,71334740848004539675189385),(89,1094498968695120052),(91,66498631664601462463430801),(98,224859992965126),(99,9335074921779089465418),(100,34458555084417158242156576),(101,100617193595030),(102,282268465021333457680875208744),(104,1094496219781619895),(105,534854176828936409132123234440),(128,83568722632727),(131,132505983983792),(141,4381495706021814894946548746158214),(142,73753441109525380510212277),(149,139104932995244),(152,1121528813870317752),(155,1094498968694907027),(157,4462667441652123926058495919726737),(159,557135888647129120346935074961),(171,3062420740409147867142),(175,12483526811),(176,1040432131183337622),(184,76473708761182573486997692),(186,121508115734677),(190,9298244509318174343337),(200,85772108693537),(201,30789547040793),(202,133605092458648),(203,10470162465),(205,1080949678986199128),(207,123155504037921),(208,10201341985),(209,6899906536868590977174),(215,684613670324011040),(219,222104838832168),(225,1121528812863299737),(226,31131758528153741401669642),(228,53330273763357),(230,106994141370981677787373575),(232,10847144907794660253719),(247,40380189012102225662644821465972973714),(250,1121529912375025817),(253,108807788399861599707005000),(271,1062978718434410635),(272,32038452888361113923944458),(288,94019451748399),(289,7969817691493806317718),(290,59927343505434),(293,1116971880478548015),(306,58830449238063),(307,842269348994678816),(315,6494042137350181625991),(317,1116992775025524768),(326,72544183090852945235066894),(328,1058448728513773600),(342,131953275027600),(343,136904768684149),(352,14352084835742194417670),(353,34456378341592113233592338),(354,119304595710044),(356,968375087236817043),(366,1089987120515678387),(370,76473745582585084355223697),(371,112434676557185976996888658),(372,626472621950030514498521211030),(373,8633913992245639692430),(401,9187320822455069933703),(402,66497856892329422908178465),(405,824257699600760999),(406,4929180197322812254838060050858009),(421,136351858475160),(422,30789479956497),(426,563012083009683515),(427,34760565358550211042435099),(431,517946396431958042),(433,1062946278747152465),(446,66497819940297229514997905),(448,6899906538517992652950),(451,1085496716571312273),(461,188590986375992730024403397710573908530883342237810824),(462,30239791251481),(464,2535529006814118221701654409257007),(472,134702725243019),(474,220457719136328),(482,129754184032337),(486,74962367014719950362878150),(488,1135039063197933742),(489,16309379303),(498,1094478076094898315),(500,130303873360038),(502,7416487435122425118868),(504,72845750544066088493457553),(505,1135044011537080521),(509,66800678634040638034854036),(518,15906463915),(522,6241755206),(523,7181402138),(528,127557845844088),(534,9335147005211651268781),(537,1751950838018203663),(544,224307956056145),(550,1008885488952213536),(553,72845344589573134576918664),(556,76473745672679621185970321),(558,138554572988448),(561,123159598211216),(562,8633913992795529773222),(568,131954079293472),(570,9187573050975391776947),(582,132505379938449),(583,71032878224387470448255144),(584,121510397894811),(585,9298239972728164778040),(589,1135035763387744412),(604,14564352151),(607,16913268829),(615,544988887400505424),(623,1837521980254421017),(625,36271058496239748084465688),(626,1116992773347049520),(629,136904298930380),(630,128657290379420),(631,614092315158176105130213417135),(637,75264598474125004972073105),(641,468430991934283823),(642,131956428898385),(660,103916399558813),(661,36272091640024608841080881),(662,16107962524),(672,1135039063198007343),(673,138553499295900),(674,133605831188693),(675,10470228001),(680,1135033556780458077),(682,68727060914274),(706,8634112172067773874223),(711,39216931939441972540383522010923368584),(715,8892371099301103132841),(721,606664069832274635219849674901),(724,824254950485975175),(729,8634112172069787664464),(734,186346119883358653024658267426408386590422871152115848),(740,1139544860908757149),(741,7248633898),(742,65288156192370657376403591),(749,9335174031210683580598),(752,563013732679901244),(753,76171477315281166437015644),(755,37783101318056363772248104),(756,126455515504777),(762,1058458625931321514),(765,138554573062305),(770,623996742093032377854448730280),(789,842269349196906635),(791,68727194738717),(804,1058470169796796585),(805,53330005327897),(813,16911933469),(815,66526963638304),(817,1085496716772614289),(825,1139547609688113333),(833,132505983885488),(835,15033663521),(860,6899915548465623580718),(862,8264934056631018258465),(865,213856219643910),(866,1116961434782851122),(867,213308745809960),(868,33853797224871843798065196),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,1053944579802652841),(873,1139543212648005808),(874,75264561549111112553136150),(875,3318049),(876,3350817),(877,33851841631294956146851856),(878,72846451650961772264423600),(879,1135030257909891104),(880,216059672625224),(881,3187043),(882,846779546028261515),(883,3186983),(884,62128917282848),(885,792729753094414482),(886,9187564034978970435768),(888,66524144877606),(889,213310893555784),(890,129207784546445),(891,1135035756072149085),(892,130307833077937),(893,195168951697480),(894,218258695880776),(895,222656742391880),(896,1090000867430719627),(897,1824024375511933004),(898,224306009833544),(899,63228495978546),(900,96768432914478),(901,1094498968627798197),(902,129206173704365),(904,517972787932479526),(905,963886882651439303),(907,1098993770350174322),(910,9298240000215149715488),(911,8965964399368870273158),(912,1121530462130905259),(915,1040432681274515591),(916,58830785011792),(917,66497856892333821424468114),(918,63228093325338),(920,8966158054153451397289),(922,131953073455153),(932,1134986277444886544),(933,1085497267669303457),(942,136349642858551),(943,8966176092740612628618),(946,128103306305670),(947,96768431890447),(948,1035913683047768091),(950,117659959230487),(952,138553498763357),(964,563012083009683516),(965,9150639005139001606187),(967,623988277582909994478114914452),(981,1080981566031528019),(983,102264984453263),(986,1117015859064471577),(989,70730646787499302584705038),(991,1089997559567147030),(992,9150620988537844391975),(997,76473413581746696298619053),(1001,9335142501064080064562),(1002,1053945679448457308),(1003,1058470169729523858),(1004,14832836817),(1005,9150621011627119288416),(1006,9150621011629736509529),(1007,9150666047626010296409),(1008,103366643605651),(1009,1094503917638443206),(1010,119311441690777),(1011,544999334170386520),(1012,138550947741728),(1013,131951059804241),(1014,3099395317540793450536),(1015,109413756493959),(1016,100617260703894),(1017,9150666051479267770566),(1018,126449676320782),(1019,5111768931523201715220263241883815),(1020,1058448728514674830),(1021,828762948495417479),(1022,76473524293741835720483018),(1023,1094478076094898346),(1024,62126165450784),(1025,1080949679992873053),(1026,481917598943272974),(1027,7933050312382290796692),(1028,4464621021529240895520),(1029,4464621025927287406624),(1030,1094477525801844870),(1031,68723436617776),(1032,1135043461982617785),(1033,109962371203209),(1034,73148682903179255057121453),(1035,1139531664017686696),(1036,9298167905234562187296),(1037,1062978716488294539),(1038,132506923163821),(1039,1035894442332799046),(1040,85765933981746),(1041,1139543212648169641),(1042,1121523864993988761),(1043,1121523865665069209),(1044,1139547611231568050),(1045,76473745663681218024767700),(1046,7969714099905478328377),(1047,102814874558598),(1048,139103322218696),(1049,1040432131049119914),(1050,1121530462063755417),(1051,9187573042176412975271),(1052,1117015865104793657),(1053,1139547611231617208),(1054,103366643826827),(1055,8670811988390934077609),(1056,1062978718233223343),(1057,133605092606108),(1058,1094504467595583658),(1059,131957033476281),(1060,1139547611231748312),(1061,1139543210634641553),(1062,133046813253654),(1063,1085494517078286505),(1064,1044962120432017583),(1065,1040432130981970062),(1066,138548934582331),(1067,68722698223645),(1068,544997684231585830),(1069,128650578813027),(1070,133056611278947),(1071,1135043460572839968),(1072,116560246309013),(1073,842269899086766219),(1074,1135030263883104304),(1075,9298240006267967234218),(1076,508963388580306958),(1077,9150670557827942449320),(1078,842274297670213779),(1079,132505715417264),(1080,1121514516997619865),(1081,8929066404873044705419),(1082,129206173802669),(1083,1135039063399211180),(1084,481918149437284378),(1085,563008781253206045),(1086,6494024117452704669832),(1087,9298244509318241452204),(1088,76171219020309195453202601),(1089,136351858475181),(1090,76170591614833509101051952),(1092,102816753819802),(1093,98967926169768),(1094,3099395317538511470598),(1095,1918659564040838266886),(1096,544999333096259609),(1097,138555109056627),(1098,455616342022563348727372857480),(1099,8633913992245169733770),(1100,9187577560622870315189),(1101,563016481593065532),(1102,544999333096251417),(1103,463924643527843887),(1104,129207784136843),(1105,129207784038539),(1106,66524144861216),(1107,544997684231733304),(1108,9335043359741414146080),(1109,1139544862318485724),(1110,1117027414004408500),(1111,1053968771003842574),(1112,9334899242354919276576),(1113,139104060407989),(1114,103915594293390),(1115,9335169527061367455956),(1116,517946946456313882),(1117,59380809031727),(1118,139104597278829),(1119,139104060145781),(1120,9298240006267967234221),(1121,36557542848079256431896141155995336844),(1122,139102985756733),(1123,8006792252681929171110),(1124,76473745663667472048791724),(1125,5111773884190569820362239156502682),(1126,124259109585010),(1127,7416487435123968778406),(1128,4464621029226292117529),(1129,131951059410991),(1130,563012083009585200),(1131,14027415695),(1132,1080963428250878096),(1133,9150670557827942711496),(1134,136351858401432),(1135,1135039062525878304),(1136,9298280542513307254996),(1137,544999332425170969),(1138,4612231017210057261081),(1139,128658296201296),(1140,9187577558973267247304),(1141,136903694622889),(1142,8486326530506415587462),(1143,17833685210871661313736710),(1144,1135043461982617789),(1145,1121529912375287977),(1146,132506252378321),(1147,8965662612559271223334),(1148,1094477526070509718),(1149,1094477526070542490),(1150,9335169527061367455961),(1151,32439351377949),(1152,954875282531164297),(1153,119311374540934),(1154,1121530462063894697),(1155,136905573990569),(1156,118209782145162),(1157,1094498968359362743),(1158,100617461899411),(1159,563016481593032760),(1160,131947905646680),(1161,378343605217148934),(1162,127007620407462),(1163,1099011915513651410),(1164,130304812941480),(1165,68723235094557),(1166,32989040082969),(1167,8486322025807343861928),(1168,1121528813870252208),(1169,123709622419609),(1170,132505110650929),(1171,8892267458776856264729),(1172,8486475169636828995731),(1174,8523206506205483950226),(1175,8892375597952793968813),(1176,134702725243050),(1177,4464621029226963206169),(1178,515043509127709532471063355532),(1179,707145415577936006),(1180,1099011914909311159),(1181,828762948696744074),(1182,1117024664621293736),(1183,69519950035413760782499974),(1184,15033630753),(1186,623993417178057513059625566343),(1187,1085494518957400233),(1188,6863017558368784269427),(1189,56630755123222),(1190,8670987639222433071242),(1191,69521204589670402100478086),(1192,100616656593031),(1193,9003105611887832391855),(1194,139104395591853),(1195,1094503917571219657),(1196,563003283695140889),(1197,9187577559523492823249),(1198,9335147007963584495797),(1199,837765199746654355),(1200,114906549289064),(1201,53332488683545),(1202,1121530462130856089),(1204,83571004678233),(1205,9298240005712707911727),(1207,8486331036855090659496),(1208,544997684231815238),(1210,116010826260627),(1211,1040455771018903687),(1212,1121523315976634537),(1214,1121529913046130869),(1215,963882484068057287),(1216,8966176093294126874824),(1217,1044962122311319752),(1218,65289410679062857111486612),(1219,129207784546474),(1220,1121530463808970968),(1221,1139547611231781084),(1222,846779546229506194),(1223,75264561580639609889235120),(1224,1080992019110232231),(1225,134698563764284),(1226,1121529911972389045),(1227,4462655053787590042416666524139660),(1228,132503030833168),(1229,9298276039463033012434),(1230,8707921672960839467182),(1231,391858802347540486),(1232,73752592536779443454320793),(1233,129758144512204),(1234,9335147007963584798933),(1235,1139544312227045589),(1236,1121530462734844065),(1237,8597218666330316988586),(1238,74962366992199749779972264),(1239,1121524415823773900),(1240,851278747542053002),(1241,128101225758808),(1242,1089997568022872086),(1243,1035907086716567654),(1244,134702188167317),(1245,101167352135815),(1246,9187577560622870315190),(1247,1099011914909532372),(1248,8486466160789045043374),(1249,9298239962829606486048),(1250,1062978718702846090),(1251,1116994424494416024),(1252,1094503917570973871),(1254,56630755123282),(1255,76473708761179823500034248),(1256,133605831123122),(1257,71335257424395898367082634),(1258,9335151511563212128460),(1259,66497229585940075653529739),(1260,224858516987944),(1262,9150666051479267770439),(1263,9187573055923462873261),(1264,3210111812980367835146),(1265,299615645535660739432410349608),(1266,8302025743848535466129),(1267,134706416558269),(1268,76171477315273469722001586),(1269,8633923006042299809964),(1270,11878727712),(1271,133602609111123),(1272,66496823744058005491163275),(1273,8597223194669492920498),(1274,75264635322574957228515506),(1275,123156980047905),(1276,11878760480),(1277,73451135926201571194822825),(1278,8486331036855090684078),(1279,9187573055923462873301),(1280,255044967274293338469082218513),(1281,9003105606937009897652),(1282,129207783759947),(1283,1139544860908806301),(1284,9298240006267967611082),(1285,76171292834334579537576138),(1286,69520171445886089958613126),(1287,544999332492271641),(1288,3210111812430612021254),(1289,1139543212648317132),(1291,571984822184222738847559286939),(1292,65288746488181016082055303),(1293,62129386946607),(1294,9187523502580377649304),(1295,563012083009781840),(1296,9187564043226314358984),(1297,9187451394952519974969),(1298,68723436552224),(1299,53199119357154349924098187),(1300,1139543212648267957),(1301,544757697290793403921059741836),(1302,7181402194),(1303,129758144512221),(1304,1121523315976298665),(1305,131955691233424),(1306,62128917282904),(1307,139103053611165),(1308,1139540462862213293),(1309,9335142504913780211913),(1310,132503232192657),(1311,544999334170198057),(1314,9298240006267967332527),(1315,76171477315286115515269330),(1316,48384350699527),(1317,1094504467595583690),(1318,9335146978822566682758),(1319,1139544311555596466),(1320,1139531664554606765),(1321,1040432681274703918),(1322,563012083009585199),(1323,8892371075658583056529),(1324,9335174024610325127337),(1325,127008761258150),(1326,544997684567400495),(1327,9335147005214604402909),(1328,1080990361923018823),(1329,1089975025887764626),(1330,8929066404872709161106),(1331,1139543212648243401),(1332,62126433959983),(1333,846779546028187787),(1334,1058449279075721355),(1335,118207768879242),(1336,563016481458577449),(1337,138554169589835),(1338,73450914551752539801723033),(1339,4612231016110881308732),(1340,76171182131347189529133243),(1341,1139539910891774106),(1342,68727060889677),(1343,9298244509318174605513),(1344,9335169527061703000269),(1345,126447528566823),(1346,66526963531801),(1347,7584153617),(1348,1094477526137757862),(1349,8965964399368870363290),(1350,133044866834483),(1351,8560329705972183711912),(1352,1139544862318362829),(1353,8929061901822569136274),(1354,136905572950073),(1356,9187564032779745624237),(1357,136903762043084),(1358,1121523315976511686),(1359,1044962122311344342),(1360,138554573062176),(1362,9298280542513307295960),(1363,76171514204273961841959128),(1364,9298280542513911234761),(1365,1085496718383653069),(1366,1139539913106604205),(1367,1121498024121827481),(1368,1139541013624946888),(1369,68723436617760),(1370,1139539913106481325),(1371,1139547609687875765),(1372,1139547609419407541),(1373,8929070911221921120426),(1374,9335174016363987919017),(1375,842273746773524627),(1376,138553498664992),(1377,1040432126820319264),(1378,9298240006267967471788),(1379,134702456807590),(1380,1139539913106366621),(1381,1121523315305160803),(1382,62127104729102),(1383,1121523865061089449),(1385,9335174030110903435433),(1386,1121515066753458342),(1387,623997044361407791259610415304),(1388,73148535446313658018480273),(1389,117661167575191),(1390,76473450479738445022986409),(1392,75264192524140601371189414),(1393,1116992773347049504),(1394,63228831531095),(1395,1121529912375042229),(1396,8966176069101918019757),(1397,131947905646624),(1398,616566985867709923647262515232),(1399,139104597278893),(1400,1094478076094898330),(1401,1135039063197024336),(1402,1121529911972421813),(1403,98410049232934),(1404,53199119357155448965939336),(1405,6510190624),(1406,8929061901823307538601),(1407,76473745663681218024734920),(1408,73450729886136926427529384),(1409,73449180359629785277874310),(1410,9298280541960329830545),(1411,1139544862318485692),(1412,9187564044322335940742),(1413,76473708765686172778922184),(1414,117657945956491),(1415,224857711607857),(1416,72845455256526777952116878),(1418,1121528813870252205),(1419,127006881923177),(1420,1121523314097250473),(1421,1121529913046376658),(1423,9003105611338009460948),(1424,1085495067505270953),(1425,1121530463808921769),(1426,900812295659192457),(1427,1099011913835520147),(1429,1121523315305160857),(1430,4482848325663525781442146834940040),(1431,626472622208523650349258932396),(1432,63227824889878),(1433,63227824889926),(1434,68009751991577410062631048),(1435,16308322406),(1436,3154427921),(1437,1139547609419415733),(1438,1139547609687883957),(1439,842274846687953050),(1440,9335174031760439386296),(1441,1139544312226742453),(1442,8892375600151817486536),(1443,74962256293718162515812518),(1444,4612231016110881308731),(1445,842274846687944858),(1446,9187573055923462529205),(1447,1117024664621359281),(1449,111611974123661),(1450,74962367014719950362837190),(1451,74961665777173691131297888),(1452,116009685147786),(1453,69823804974938738677637293),(1454,8965959894120512315530),(1455,32438814507037),(1456,136351656902713),(1457,1058448728716075162),(1458,544997684231667760),(1459,94018647244934),(1460,1085496717980836020),(1461,1094503917571096746),(1462,563009333223710749),(1463,9298240006267967610955),(1464,2535600817008984088945030200721448),(1465,544988887400054809),(1466,73148867591322213893497014),(1467,68727597342752),(1468,68725651185696),(1469,213308745850927),(1470,123709890822301),(1471,32439150051353),(1472,222104838873135),(1473,554652753943625920310517301384),(1474,133605831155925),(1475,1040428282691068039),(1476,1058449279075868826),(1477,72846451542859436610936974),(1478,1094503917571219669),(1479,72846377854976078946623630),(1480,1085463729074946190),(1481,119311374639250),(1482,139102986346675),(1483,9187564045425740357849),(1485,129207784259722),(1486,131957099831405),(1487,8117414157133615882380),(1488,70427603630808318149271692),(1489,139102986313901),(1490,1089999768120098866),(1491,138554573144162),(1492,8966085996559346221191),(1493,1040428282691272873),(1494,76473487328187845711339570),(1495,1085497266528559277),(1496,544755278406032920444406988938),(1497,96768768655499),(1499,9150670557827942441133),(1500,96218677100583),(1501,70729023460508926341406892),(1502,1135011021960126620),(1503,8966135548799832473746),(1504,9298276039463032750258),(1505,563012079787966481),(1506,1040432681274695830),(1507,1085495065290580110),(1508,8523413684433464967302),(1509,32438814482449),(1511,96768768565387),(1512,1094497869183172764),(1513,522480784532529207),(1514,129206173147179),(1515,1121499123901980838),(1516,517946396499173414),(1518,1080943081916432416),(1519,1094484123408851079),(1520,127008760782983),(1521,562982392168710161),(1522,66528238821401),(1523,8929075414271926919334),(1524,1139534414541709485),(1525,465519862336850895076083253388),(1526,9187577545770603921478),(1527,71333560143779537324466315),(1528,623996742129952889802278699058),(1529,12683968544),(1530,1121528814205796553),(1531,571996610354779223037291446446),(1532,131951059394602),(1533,9664061455),(1534,56630687957006),(1535,1094477526070321287),(1536,569517102982069618609310728327),(1537,131951059861552),(1538,842273747243294867),(1539,544983388365463574),(1540,62128917250080),(1541,544750442702745451429784289418),(1542,16912228445),(1543,1085496717980573866),(1544,9298167887643449835534),(1545,10469777441),(1546,68723436568618),(1547,846779546095444141),(1548,6936818043812968784040),(1549,9335169527061300076717),(1550,133599051866141),(1551,9298253514860242010160),(1552,824256600088977543),(1553,9298276039463032791218),(1554,4381495701185263034733794614706310),(1555,102816283992218),(1556,13061362219977393619018),(1558,1040455773099180166),(1559,1094503917571063974),(1560,1094503917638443174),(1561,102816753819818),(1562,1103514962096447634),(1563,101716571013289),(1564,9298212957725321977899),(1565,9335142475223409205418),(1566,121510397894802),(1567,6862977020473640075402),(1568,8302025739450220544153),(1570,1139539913509036205),(1571,9335146978823103701131),(1572,1085495068646342832),(1573,1139543212648366256),(1574,37783396502000237560561704),(1575,7181303878),(1576,968374537145409671),(1577,8929138465216331677835),(1578,1139547611231781052),(1579,435806883542358030672054009992),(1580,623994626140594960057253593254),(1581,1058470169796796554),(1582,1058470170803527855),(1583,138553297805468),(1584,123709286932626),(1585,1040455770549117063),(1586,792729753027223687),(1587,6899893028269067485329),(1588,788210208870621318),(1589,96217066512527),(1590,123709286916241),(1591,96768768532615),(1592,130304208887976),(1593,1040432681274704047),(1594,828762948562706598),(1596,132503232192687),(1597,8302025739450220486801),(1598,1058470170803527819),(1601,1135043460573118616),(1602,1094477526070411414),(1604,65289410557456870878118033),(1605,9298244509318174744777),(1606,1121528814205984944),(1608,32438747373585),(1609,65289927079803932852248712),(1610,72846377854976078946623658),(1611,6510215197),(1612,7181303822),(1613,1053939081573384272),(1614,8966158069546815512711),(1615,4381532852081158947886562408562823),(1616,7969961829221199372423),(1617,65289927187896921448718471),(1618,56221839824645732097507474),(1619,626464157735231702525732356240),(1620,1085491219280551951),(1621,15772475506),(1622,8965964399369407144070),(1623,128104850071694),(1624,9298280541963685331113),(1625,62129655382033),(1626,129207783997483),(1627,8634098642579275219111),(1628,15033565217),(1629,563013732679901276),(1630,1139539913106628796),(1631,900812294585450633),(1632,65288783476248604570755208),(1633,73146875099735434166681735),(1634,517972787999858726),(1635,128106460790951),(1636,130302598029450),(1637,702640713217220636),(1638,8744810635517526139046),(1639,114910240563337),(1640,14027415690),(1641,138554573168781),(1642,74962293209700666021634215),(1643,133605830647955),(1644,563012078982660125),(1645,9150666051479267508390),(1646,102815948316811),(1647,134156727894237),(1648,8707921672960638042284),(1649,1103480874954039442),(1650,824254950284607626),(1651,1121523862846480534),(1653,7181451306),(1654,9298244509318241714317),(1655,85772310077578),(1656,1058442681200779430),(1657,9335174021314139054249),(1658,9335169527061702738093),(1659,968375087236792473),(1660,8892389116999019921579),(1662,1139543211641249949),(1663,623996742166819330510323900585),(1664,9003105611335123452051),(1666,73450729886136926427553966),(1667,842273747646120104),(1668,1089950282312196177),(1669,53331280142350),(1670,914334090999971996),(1671,544999334170386488),(1672,563012083009683485),(1673,810742501195522185),(1674,6789226074074460078218),(1675,9187451427390327849020),(1676,6899906535768945041562),(1677,8117414153834745462817),(1678,8892344070006086434985),(1679,1094477526137757831),(1680,6899911046515666509959),(1681,788210208870621322),(1682,544998782669103126),(1683,9334894773395344654475),(1684,1139514622124433576),(1685,133604757184693),(1686,8634121186418619629703),(1687,101167351849095),(1688,136903225057464),(1689,1121528812326486185),(1690,1121499123834757255),(1691,1139547611231699154),(1692,842270998598623371),(1694,842269349196734603),(1695,8301958157414907936913),(1696,842274297670353043),(1697,12415631392),(1698,9335142501614574313625),(1699,118209782145048),(1700,9298240006267967250602),(1702,1040432681274720431),(1703,8523238036351483216022),(1704,8523413693229625057414),(1705,8965919329282165276698),(1706,16309346410),(1707,15503081578),(1708,136901614297260),(1709,1139513522210095258),(1710,56524108186546137139044491),(1711,1053939631262097546),(1712,824254950418882710),(1713,846779546028318867),(1714,1139547611231748280),(1715,96768767647783),(1716,4464621029225151258671),(1717,9298240005718076661856),(1718,544755279439118145865691332752),(1719,10469466139),(1720,15435751495),(1721,797233352721899662),(1722,98414411309094),(1723,73450582465323217091780786),(1724,1058470169864003754),(1725,1761376),(1726,62126433886240),(1727,76171182140359338062487722),(1728,134702725259445),(1729,842273747645841542),(1730,1121496924475957398),(1731,1080965627274182828),(1733,594274089419844137426158207116),(1734,1099011913835569335),(1735,1067480117562171565),(1736,792729753027199111),(1737,73449143430113391803678865),(1738,98967926202513),(1739,222109000056931),(1740,1040455772025577647),(1741,76473745663676270960492713),(1742,37783396483989134968823856),(1743,37783396483986936012668976),(1746,1058442681200550027),(1747,1040455773099180175),(1748,824255500577259655),(1749,1121530463808970936),(1750,1121530462734844057),(1751,9187573052624927580329),(1752,1085497267669303441),(1753,954875281457422473),(1754,1094498968627724434),(1755,842272097640358027),(1757,9187573055923462873297),(1758,579425760714622238660811366566),(1759,1085495067035623600),(1760,9335137998015349260457),(1761,8892123369431062618246),(1762,8929061902373466005673),(1763,4381530368342877992108297727049862),(1764,9335115480016877265084),(1765,8302025743848803926161),(1766,52896887902249042893193350),(1767,1139547611231649980),(1768,9335137971074227364009),(1769,563012079788089376),(1770,481918149437308975),(1771,9335174031211085840553),(1772,1135035761441341487),(1773,75264598474125004770779305),(1774,6936818038314068230282),(1775,8966176092743229816966),(1776,5111783784990468904839342868627515),(1777,79171347513376),(1778,139104060121269),(1779,517972787932618802),(1780,1139543212715114672),(1782,8302025743848803901585),(1783,91816201084998),(1784,1085494517279621265),(1785,103916131229862),(1786,1085497264984948905),(1787,563012083009724476),(1788,16106922065),(1790,65288746582760457151651976),(1791,73450877460084016800678022),(1792,76473708761182573151494313),(1794,9298240006267967512748),(1795,63227757674522),(1796,1837517582073692185),(1797,1058467422225785007),(1798,130304678666394),(1799,8523413693229625106566),(1800,1117024664621465805),(1801,3288653839),(1803,133047081689114),(1804,7674696810111240904840),(1805,136351656149024),(1806,139104395559032),(1807,9187573052623585460403),(1808,62125561430054),(1809,563016481593106492),(1810,1121528813870096557),(1811,1121528812594897041),(1812,1058458625931436205),(1814,76473745663676820716421307),(1815,14832722058),(1816,1049439880529387670),(1817,12214804537),(1818,8929070911222122463402),(1819,1139544860908806312),(1821,1058442131310518414),(1822,842269349196734606),(1824,1085496717980688557),(1825,824254950418817166),(1826,824254950418858126),(1827,6899906536868456636566),(1828,4361114253053664262018694674227336),(1829,1085495067773632657),(1830,4543804506497413293108400376414352),(1832,9335174031210079502548),(1833,6752183897313234911246),(1834,1121530462130831532),(1835,9335174031209408135340),(1836,131945422250016),(1837,63779392643122),(1838,133048692301874),(1839,6936818046012461826194),(1840,76473561196237181991485611),(1841,62870525914072482363588744),(1842,139100906021032),(1843,463901001410535438),(1844,824256599887650966),(1845,111608148451354),(1846,10470252679),(1847,136901614207129),(1848,63227757641750),(1850,63228831522838),(1851,1080947481573187616),(1853,1139543211641364653),(1854,1116992772810154000),(1855,9150404794860983148576),(1856,66524480462880),(1857,131945153814560),(1858,133048692392023),(1859,1117024661197414432),(1860,1117024664420007974),(1861,1085481872895901865),(1862,30789479899153),(1863,129758144512209),(1864,126449743486998),(1866,55616380669045303061651592),(1867,1139544310817661106),(1868,56825306493165181198278796),(1869,6899861494274374975636),(1870,134702188298408),(1871,1089939837421322300),(1872,12483518599),(1873,1058470169796780170),(1874,648587069777895456),(1875,76471457997153916479946886),(1876,4381495706021261492624337325392006),(1877,66498779112442267255906444),(1878,139101979648157),(1879,842258351462817825),(1880,102258608324634),(1881,1085470876840091821),(1882,828762948562706601),(1883,1121496924341788841),(1884,1094492919233421465),(1885,1044962122311319761),(1886,73450582433781526690152601),(1888,1062978718367301770),(1890,15704227922),(1891,1085468127255675049),(1892,127008761127081),(1893,824258249557745814),(1894,1139539910891806893),(1895,9335169527061367193779),(1896,15704227866),(1897,1117024664621465777),(1898,100615582834826),(1899,623996742166720263963106812087),(1900,1080965627274166416),(1901,6899915548466227757198),(1902,1139544861915750605),(1903,91818884988975),(1904,1094498968694833299),(1905,1094498968694874259),(1906,9150409314410643521686),(1907,4868293340527363209823885051658376),(1909,128108541304966),(1910,96218677297201),(1911,124802355322962),(1912,1080963975791575094),(1913,9187564043226314383574),(1914,8633913964753821999162),(1915,616566985868164852638689968280),(1916,14027415707),(1917,72846414644858892733243558),(1918,1080943078560579622),(1919,133056611147802),(1921,62870636662092568835793031),(1922,65287897906425678936473735),(1923,1116992771535101984),(1924,1085494517749383337),(1925,1080932637227057211),(1926,995394484165582994),(1927,131956428996640),(1928,131953543487662),(1929,117661167575183),(1931,9187573055923462799541),(1932,463901001343385614),(1933,9187564043223696793773),(1935,73448995856160250357997706),(1936,8486524694388450672815),(1938,40047740028864757748363023394473894060),(1940,68726725247035),(1941,563016481593196636),(1943,133055269208162),(1944,136343133224992),(1945,91812442529806),(1946,9335169526511208628397),(1947,1085494515534741673),(1948,515044718053547161499015979144),(1949,66498779342142890883367052),(1950,1058448728514699406),(1951,76473487305652255388516522),(1952,8929282580403937681553),(1953,56826413324833400558870668),(1956,4746598883509989897574609851596936),(1957,131951059861551),(1958,16106528815),(1959,1058456974717698189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087859 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c14d854910c9 0xc207839b0fee 0xe4012801b0052 0x7a40f680210166) (w 0x1fde0dc80750086 0x3dc3bd88c31031 0x15247138cb90016 0x10f45c88251000a)) (q (w 0x19fc3fb829d1532 0xc207839b1406 0x9400d80210052 0xe40dc81e903da) (w 0x2066059804300ea 0x15442c383e309c5 0x16742ad855d090e 0x10f440c81210ef6))) (q (q (w 0x1bb454c8cb90822 0x1a543fb829d1c4e 0x19fc25a86810b7a 0x103c1cd8a03177e) (w 0x9400d80210052 0x7a40f68003000a 0x2cc2a484a50382 0x6e4021803900ea)) (q (w 0xe6e2a480a083d3 0x126a243ccd70f5d 0x1c047449b8072 0x16f607b8551800a) (w 0x35c32647f78f1e 0x31a4127847d0316 0xa6c038808d04f2 0xe6a40cc4870016)))) (q (q (q (w 0x32e414e877b0fd6 0xe40f482eb1032 0x1412432c5490936 0x21941cd843d1df6) (w 0x152417588191972 0x206624d81e90072 0x219607b80d71dc1 0x95412e83630735)) (q (w 0x1dec3c78cd70e56 0x126c0058cb9036a 0x152440c800d10ca 0x17ec05d43638166) (w 0x28743b285bf07ea 0x335c2438bbf096a 0x340dc80751d42 0x19fc71385491032))) (q (q (w 0x1c402180b31406 0x1e3a1cdc49b06c6 0xd8c713839b0bf6 0x126c40c800d10ca) (w 0x2c2a48a030cfe 0x6c21b1c0430166 0x2c2a481b506fa 0x6c6059886506c6)) (q (w 0xd8c0d88e9b0329 0xa020d8c0b310ca 0x1fc5fd87730446 0xe6e25f8ed086fb) (w 0xe42a481b1029a 0x163c0548ed28363 0xda401684310fca 0x23c00f80170046))))) (q (q (q (q (w 0x95c12a829b053a 0x103c48f82810506 0x341f4862b0446 0x6e40f483630362) (w 0x1d4059800b0a92 0x1e2054c0430072 0x163c651814702f2 0xaa03cc003186e)) (q (w 0xc207807904e6 0x5b45814079840e 0x524430817982f6 0x814103814700f2) (w 0x12d426184c1037e 0x2c5e0899b1da6 0x180400680750166 0x152401680a90072))) (q (q (w 0x6c676c882480f3 0x1e40d88209037d 0x35ac2e540798152 0x29cc60841b18f62) (w 0x32643bf41e98fa2 0x1fc10981b10fd6 0xe403c827f04f2 0x280203cc549001a)) (q (w 0x101451680cf0332 0x12fc36f839b0e66 0x178a0ccc77f0efa 0x6fc3a482a11a66) (w 0x1dfc0cc843d0892 0x28b4352868c8363 0x1edc2e584671072 0x32c42ce82131336)))) (q (q (q (w 0x1ec4150887f04f2 0x1e40d881bf0f72 0x10c01c80750166 0x152400683510152) (w 0x9fc5d98d2280f3 0x6fc2a4800d053e 0x1e609b80a900f2 0x2139c29f18cd)) (q (w 0x594067843b0796 0xe6c202821d1d8a 0x3c643bf84bf032a 0x5940ab40cf8a92) (w 0xe6c04480871d8a 0x33c2a484bf032a 0x1dcc3ba80878efa 0x6fc09b835104e6))) (q (q (w 0xe402180a900f2 0x6c438e40cf80ea 0x67c3ba80870ee6 0x1d40598549019e) (w 0xd4405480430072 0x1e62a4877b00f2 0xf0c194832709c5 0x2bec627851b0192)) (q (w 0x1f0c3cc8c09088e 0x1e0437486f70a3e 0x18a410181fd10fe 0x21e0df81c106a2) (w 0x6fc10181fd10fd 0x66463389f68193 0xd440df8df903fa 0x1e46bd80870192)))))) (q (q (q (q (q (w 0x1d42a484a5026e 0x1e605480430072 0x80c0ff88251281 0x31a2043c549037e) (w 0x13d413f8c931946 0x1a1c006803b068a 0x63c2a489411972 0x81441281a08193)) (q (w 0x21e04380c90412 0x1e043c3851f0dd1 0x1782043c1bf010e 0x1ec43cd87b306f2) (w 0x21e2a480870f72 0xa9c3b98bfb0f75 0x6fc65882830542 0x280c327867f010e))) (q (q (w 0xe402180a900f2 0x1b0a01cc0750166 0x1bcc62784370022 0x1a3434783e70a9e) (w 0x54c0aa8e1d1c66 0x1ddc202851d0a36 0x462028a2d0a2e 0x9f44d58e4b0aa1)) (q (w 0x231445d40438542 0x22743d240799baa 0x1dcc03c87510f1a 0x1c11d8043001a) (w 0x119c3268bbf0566 0x2c2a4877f0022 0x10e23385168023 0x15240df80110ef5)))) (q (q (q (w 0xe450186650166 0x17e451c401180ea 0x280c33280111e6a 0x4601c80750016) (w 0x17e40f7898b10d5 0x1d4059800b0372 0x1e1203ccee30072 0x12340cf877b035e)) (q (w 0x21e311843d001a 0x1dec1d681af0495 0xfc4312819f087a 0x6fc25a84c10b6e) (w 0xdc435a8643077a 0x21c2fb8773001a 0x152405980791776 0x123474540a98072))) (q (q (w 0x393427640c9877a 0x3242a4800d0016 0x21c2fb80a9037e 0x2cc5dd800d10ca) (w 0x4403c85490072 0x13b45f98ca6810f 0x4440cf81b510ca 0x2cc00580cb054e)) (q (w 0xa0c03c85490072 0x4403c8087037e 0x2bfc48281be810f 0x4403c80870cca) (w 0x4601c80b30016 0x20ac0df80cb0151 0x1afc25a84c300f2 0x4432786431406))))) (q (q (q (q (w 0x4601c80b30016 0x1e141d483370ea5 0x1e66be828b0342 0x1ecc3e78a850eb1) (w 0x67c1d6407980f2 0x1dcc5dd829f0506 0x358203cc1b900f2 0x21e2a4800d0222)) (q (w 0x2a63bf88bb0eed 0xa7c0da8ca70329 0x177c05487731776 0x2c03c83710d82) (w 0x6e42a480110072 0x1e6059808710ca 0x34dc064c4b51579 0x262a03cc03900f2))) (q (q (w 0x14b2067cdcf1232 0x32620abc549072a 0x6663bd877f1bf2 0x6be0c781890d0d) (w 0x2194750818b09d9 0x152413e800d03d6 0x97c63880750166 0x440ab86c104b2)) (q (w 0xe403c800b037e 0x7be14b88088363 0x440ccc07f0331 0x34772421d8a92) (w 0x152410e827d0362 0x55c360825918e2 0x2c06781bf0022 0x1dca0d8c03900f2)))) (q (q (q (w 0x6c40378ccd0152 0x55c36085df04b2 0xe40058079037e 0x1f6c5ab406f8022) (w 0x1e0203cc7b30f6e 0x1df43c28e331a1e 0x55e71987848153 0x6c63c983290f9d)) (q (w 0x8763be8d0f0f09 0x92e03a864f0151 0xe40378a030cca 0x35bc1ae40118022) (w 0x92e1258a0280df 0x3022139cb691425 0x24ca1b1c7bd0fba 0x1e043a6839b866e))) (q (q (w 0x1e143bd81a106c6 0x17cc0df808706c7 0xf0e2a482731346 0x142431f8ca11c89) (w 0x240438c51022a 0x26741278409037e 0x17c436086bb0baa 0x3b8c1e183b7130e)) (q (w 0x2cc00585490496 0xe4008827300ea 0x176c06480ce8497 0x2c008824b1a6e) (w 0x12d448340118072 0x2c3328d37019e 0xec0d940c98072 0x3461b8147028a))))))) (q (q (q (q (q (q (w 0xe441b080f9032a 0x2c2a486450d7e 0x4409b80390166 0x35cc37540cf8986) (w 0x92e1b7815d00b2 0xac0a1808d0365 0x8bc00481d5006a 0x4dc05985a30496)) (q (w 0x18fc26084c30022 0xf0e2a4800d019e 0x84c204c5cb0efd 0x1b041b485df0937) (w 0xe400583c30722 0x442a4800d0c92 0x3932067c0cf0c7e 0x6e42fb83bd07e2))) (q (q (w 0x1e042708c088787 0x25043bd87850e9a 0x6541c886c10786 0x2c2a480cf10ca) (w 0x32400880390166 0xfac22f40cf8982 0x188431285f7091a 0x3b6c006834a87e3)) (q (w 0xd2c61b800c88bf 0x35e2252c6c106c2 0xf6c1db8603046a 0x8c22f44c18006) (w 0x15241f884c1101a 0x193406480750166 0xe435a80111216 0x43c1a5445f8c86)))) (q (q (q (w 0x131c06480111216 0x4409b800908be 0x1b94006811689c7 0x117c26384e30006) (w 0x7fc10684a50d6a 0xe40058549040a 0x19340dc80c9026e 0x44067890b0c86)) (q (w 0x81c0d980d288bf 0x1b945d98391053e 0x203400844e3801a 0x22c0d944ed8c9a) (w 0x8041c8827d01a6 0x8bc2718a0d03fa 0x1524006810f09da 0x242c01c80750166))) (q (q (w 0x138e22f8011019e 0x180a296c3910329 0xdb467783c31c22 0x3a0a1e1c1b90472) (w 0x9cc6bc83671a36 0x1dcc29686c10786 0x152413f821116c2 0x32432680390016)) (q (w 0x2194262845f00ea 0x7c01280030166 0x242c27181170032 0xf0e0088137019e) (w 0xef41ff80b70329 0x219413985f1055a 0x2c01c86c10166 0x153e0c783ae816f))))) (q (q (q (q (w 0x273c21782ad1b16 0x2dc37c83ff077a 0x1d406480b316c2 0x2c01c86c10506) (w 0x6400f84c50372 0x4dc48584e3022e 0x33c1e182090022 0x138c00880390a5a)) (q (w 0x45e0cf83ae816f 0xa0c05b829f16c2 0x242c2a484e30786 0x2de0648011019e) (w 0x3644141829f022d 0x6e4260880d0046 0xfc208bcb610d82 0x17dc15083bd0b6e))) (q (q (w 0x14b43608117033f 0x193401c800b0a92 0x1d406480111216 0x2cc06780b7098e) (w 0x1d3c0e58308822f 0x22443cb43c38eaa 0x1df40e5832c87e3 0x1dec5b083c307e2)) (q (w 0x45c3b9852d065b 0xacc01c800b0a92 0x242c321864f0c9a 0x33c03a80c90022) (w 0x1e4c45287ce822f 0xa7c03c87eb0c26 0x328c13f818f0506 0x130440680290046)))) (q (q (q (w 0x2c36085df033e 0x1d4485864f0372 0x131c2a48117001a 0x1934321845f016e) (w 0xe400880c9019e 0x327c1ed40798166 0x1e41c885a307da 0x2dc2638117001a)) (q (w 0x1524067864308be 0x4401c80750166 0x8040458b8280f3 0x2e0a05bc27904fa) (w 0x13b2067c207053e 0x33c13c80b703aa 0x2cc1c885a3097a 0x190c35a84a506c2))) (q (q (w 0x1e425a864d1216 0x2c01c80110192 0xe440ca800d0a92 0x2de00880390a92) (w 0x33e0ae8e6d1419 0x1f3a08bc4b509d9 0xc7c34787b71812 0x2342fb81b30282)) (q (w 0xd40ea802b0fca 0x13242a48687022e 0x32432784bb097a 0x168c00580390d82) (w 0xdb411780b30c86 0x1e425a890b019e 0x4405b8075026e 0x1f942fb8198819f)))))) (q (q (q (q (q (w 0x45c01a81d50056 0x12f42a480cf14d6 0x2dc36080790976 0x44324800b0072) (w 0x180c150886e819f 0x19240678509076e 0x32400880b30a92 0x2dc36080790372)) (q (w 0x1dca059c00b0072 0x2dc059800d065a 0x190c48582b30c9e 0x152403c84b50c9a) (w 0x32400880750016 0x1afc327832c80f3 0xb540df838f0ee6 0x29440df40b38566))) (q (q (w 0x247a059c00d0166 0x88c16a86c104b2 0x2cc0df8a51071e 0xe400880c900f2) (w 0x46005854900ea 0xe607b81b50319 0x1d64a0854910bd 0x1e63bd81a110bd)) (q (w 0x32e438e40b3801a 0x3acc05bc29b0ef6 0x6fc2a480b3182e 0x2c008863d1c6e) (w 0x3acc05b81be8167 0x38dc0df8549182e 0x2de00580110c7a 0x108c68686630071)))) (q (q (q (w 0x13c42fa841d0b7e 0x1a7c34e8a9b09ce 0x102a01cc549068e 0x97c02985d90846) (w 0x6fc2bb80388193 0x3405982d505b2 0x4431e80b70a92 0x15242a040398016)) (q (w 0x33c1a38daa819f 0x343b980390af2 0xb542a480b3016e 0x2c008863d1c6e) (w 0x2ce6758d548073 0xe4109822b0af2 0xe600881bf0ada 0x2469e8bdd0ef5))) (q (q (w 0x3445a82790042 0x2ef41b082d9032a 0x2c31e8e370ee2 0x6fc01c838d0d0e) (w 0x2f4205bc0110a92 0x2dc3118621192a 0x9745de83610af2 0xe34005863d1c6e)) (q (w 0x152400881bf0072 0x15dc2478bd0816f 0xe41c68bbd016e 0x152431e82d51c6e) (w 0xe600881bf0016 0x2de26384f50329 0xeec32383db0cfe 0x102c677847d076e))))) (q (q (q (q (w 0x21d473680610012 0x8ac2bb8369071a 0xe4613800b14a2 0x2da067c011037e) (w 0x95423e82790b22 0x34e41b4800919de 0x33c2bc88430446 0x6fc01c8c271cda)) (q (w 0x24bc50e40b78022 0xda4231800d1116 0x169c58a84fb1e36 0x88c1e841179c4a) (w 0x45c05b838d06d2 0x6fc01c8a510a92 0x4406785790016 0x340468e3c816f))) (q (q (w 0x309c75781a11972 0x66624c867e822f 0x11f42c88647098e 0x9540ae8cef04f2) (w 0x88c69c8369071a 0x309c0058a510022 0x67c006885e833f 0x29442a48117016e)) (q (w 0x15e400581bf0072 0x15243bd8011019e 0x20bc50b8bd0816f 0x309c2a480b7193a) (w 0x33c2bc81bf0072 0x13a44f440398022 0x15dc24740b7896a 0x373c12e898a819f)))) (q (q (q (w 0x16343108f0e822f 0x93c12e868704f2 0x3c3a0cfc579072a 0xb41ff812d0316) (w 0x24375808b035e 0x16440f184c70216 0x1f941de827d0b1a 0x97c1f4863b0cd6)) (q (w 0x1afc2fc85fd18e2 0x1524006819f0d82 0x2c00881bf0af2 0xb60df800b1746) (w 0x22096c2831109 0x1c45cf8189179e 0xe1470d419f834e 0x3c3c3b0878709f6))) (q (q (w 0x15e45608b87033e 0x2e1c0cf41b5825a 0x67e0da8cb90d0e 0x67a0dac4050b8d) (w 0xb409685790016 0x440df8039001a 0x12fc358419f8a92 0x2e740f441d583d2)) (q (w 0x1fc2c6862103aa 0x93c12e88b504f2 0xb4096819f06e2 0xe400881bf0af2) (w 0x2a82016c549001a 0x96412a8cb90d82 0xb4067881d0536 0x6fc0058549001a)))))))) (q (q (q (q (q (q (q (w 0xc9c4ac402d8022 0x1dd43c387770e9a 0xe42a480cf8ef6 0x1384454419f805a) (w 0x25043bd874d0f0a 0x67c08b81d596c2 0x6fc0058549005a 0x1ddc1328d54805b)) (q (w 0x15e46398773033f 0x7a62b685f304b2 0x7a436083950329 0x7a6005811711ba) (w 0xa0c117c5df0789 0x1ddc5128f290ab6 0xcb63c384bf05b3 0x7a42a489410ef6))) (q (q (w 0x1e04576878483d3 0x35541bc8df7150a 0x1e1c25f87770e9a 0x2b021e1c9410ef6) (w 0x944127808d035e 0x4b45d982790012 0x18f416b87af0d76 0x363c0f0816105d6)) (q (w 0x1524006800b0aee 0xee44a7412d8222 0x191c438867f016e 0x4b4088847d05ae) (w 0x6fc01c802d03d2 0xa6c6d243d18022 0x1e0414b873287e3 0x32e422fc7e90847)))) (q (q (q (w 0x340968579103a 0x152401c802d03d2 0x9e2231c011037e 0x118c14d83f119ca) (w 0x4b42bc822705ae 0x6fc0f48549001a 0x126601c8011005a 0xf4400483f108c5)) (q (w 0x1524006849918a2 0xb40f4812d0af2 0xf4600881bf0072 0x39c09c81351c31) (w 0x206c46b8009011e 0xc646288255116a 0x18f431d815f0d82 0x2bbc5568ac90be6))) (q (q (w 0x444096857907a2 0xe401681e9001a 0x440058549037e 0x242478f831c805b) (w 0xe601681d31c86 0xf6a073c29f18c9 0x231c284412d919e 0x15241a5812d098e)) (q (w 0x3a546e880a8825b 0xa7c073812d0076 0x752096c6bb0c9e 0xe5c335812d0216) (w 0x173c360898b0d76 0x2c2a482790462 0x11f401c85770372 0x369400880e70012))))) (q (q (q (q (w 0x3a52096c02d053e 0x167c47b41358216 0x1dd43be87850f02 0x7fc6b28c4b0382) (w 0x442bb812d0406 0xb414f8da50072 0x18942e789aa825b 0x1f94649415f8c46)) (q (w 0x6841a5c03b03d3 0x139c47943d1831e 0x1b7c1e8868688c7 0x241c3815f087a) (w 0x1dec14f8da501ce 0xec64943878a92 0x63c34381a10992 0xe1c6fc86df0aae))) (q (q (w 0x24096877b097e 0xa7c6d2803901ce 0x442bb802d0a92 0x4b60ab83ae8073) (w 0x262c23189051561 0x28409683878cca 0x1ccc6fc8781052e 0x32e4016800b0ef6)) (q (w 0x2c1c3412d8a92 0xe40964387805a 0x20fc1028a88825b 0x82423a43d183a6) (w 0x6e46ac8eb7062e 0xe6c397447583a6 0x11321cdc7470e7e 0x15dc1cd878503de)))) (q (q (q (w 0xe6e2a48cb90022 0x32e41cd87df0ab9 0x1dec23a85490a0a 0x44016812d010e) (w 0x37d2096c5490072 0x74c7638c750b9e 0x1ff425f439b8542 0x15742ad84c9098e)) (q (w 0x1dec2a48cb90016 0x174c0478c6f0046 0x152413c8bb304fe 0x11d662580a0889b) (w 0xa8465c844d0406 0xe4008802d025a 0xe6c0af843d0a92 0x15dc016812d0542))) (q (q (w 0x250423a40398022 0x282096c549001a 0x1136006839b9282 0x2d8403244758a92) (w 0x16dc23a817106e2 0x442bb802d025a 0x19601c8549001a 0xc5c1cc863d1155)) (q (w 0x6e4101820d1512 0x20bc0ec8ba8825b 0xe7c1cc85cf11f6 0x2c0968c4b0c42) (w 0x4b601681b90022 0x18842e787ff1905 0x5c4050439f9896 0x194096839f0b6e)))))) (q (q (q (q (q (w 0x25040088577005a 0x1962a48039001a 0x27f431e88ab0fd1 0x344a085771a0a) (w 0x1392050c2050506 0xe6c2f586c106e2 0x2c03282830142 0x15240068011005a)) (q (w 0xe422640658072 0x19603283870a92 0x28631182090c3d 0x344a085b510bd) (w 0x10f441185490072 0x1a82096c02d00ca 0x189410280791536 0x208c05085ed025a))) (q (q (w 0x340168065087a 0xd8a032c5490072 0x340088577070e 0x117401c854900ca) (w 0xe4006894100ca 0xdc41d540398a92 0x1504096c6bf00cb 0x5c4096817c82e3)) (q (w 0x18f45dd8773063e 0x32c18e88f90636 0x15e40ed81b90016 0x21c4a080110072) (w 0x1afa096c549005a 0x1dcc31e854108e2 0x8241068bb3062e 0x131448485990b56)))) (q (q (q (w 0x21c0ed8941025a 0x15e4016800b0a92 0x67a096c0110072 0xe400885790ada) (w 0x2c6425d86a082e3 0x75406743638b5e 0x5c43b986d106c6 0x15e4016800b0a92)) (q (w 0x33e09680110072 0x147428d84dd0fd9 0x156c604837506e6 0x1e043bb87851c36) (w 0x5c60f8877b1bf2 0xec5d981350011 0x1a1c1bac29f170e 0x75c1b181711972))) (q (q (w 0x1524067800d0da2 0x4401c8579005a 0xdd44a040cf825a 0x75c2a48cb90d0e) (w 0x66c604880282e3 0x20e445487b68337 0x131c26480b70336 0x84423e81350b16)) (q (w 0x2e1c01d8d930012 0x33c096800b0a92 0x75c5d98a6f02e2 0x4401c8579005a) (w 0x66e0d98894816f 0x15743d98a870e79 0x5ec1b543758a0a 0x131c0a3816d0c82))))) (q (q (q (q (w 0x66c1ba84c91946 0xf5469680350b3a 0x29bc05b808f0aa2 0x33c2a48bb304fe) (w 0xe42bc817103ae 0x6ca01ac011005a 0x12ec0a4814702f2 0xa7c2cc8d2d098a)) (q (w 0x152401a8209040e 0x15e401681d7019e 0x9ea01ac0110072 0xe42bc8171025a) (w 0x2de01a8011005a 0x18ec0ca8a071581 0x23c1ea8c6f098e 0x152405b8bb304fe))) (q (q (w 0x5c40eb80cf0016 0x4401680390af2 0x293442f40b7806a 0x152414f8b87032a) (w 0xe42bc8171019e 0xd601a8011005a 0x132425d8b1706e9 0x15240b88035016e)) (q (w 0xe42bc802d03ae 0x84c05940358022 0x15b401a8c37016f 0x4401c8579005a) (w 0xd8c1a28194806b 0xd401680390af2 0x19438f416d8022 0xd144a0831f02da)))) (q (q (q (w 0x34b406783630a92 0xb40eb80350b5e 0xd600880390af2 0xa2c3ba839d0e99) (w 0x1dcc3c085491282 0x15240968035001a 0x281c31e89ea806b 0xa9c6f140cf8722)) (q (w 0x654067817d097e 0x25040dc800b0ef6 0x15e401a89fb001a 0x152401680390022) (w 0x2bfc6ed886e819f 0x7542318dd715a6 0x27ec2a4800d0016 0x15e4096802d006a))) (q (q (w 0x33c1e180390022 0xd44fd8549001a 0xb401c80110af2 0x15e465b8dbc8023) (w 0xbc724402d8372 0x2c1c4871f031a 0x440788549001a 0x2ac3f24035834e)) (q (w 0x1a1c35187e88073 0x201a055c5490506 0x191c067c2f705fa 0x440058b950d7e) (w 0x1dc437487d0825b 0x1a1c6bd80ab025a 0x2ae2a4800d0546 0x44055866d0fd1))))))) (q (q (q (q (q (q (w 0x2ae2a482830d0e 0x504300840f0071 0x24c45378231028a 0xbec180866d0762) (w 0xa8c00881bd0016 0x263201cc549001a 0xe4323847d019e 0xe600880ab059e)) (q (w 0x263417b82fd028d 0x191c25a84c308fa 0x51a055c011059e 0x1fa2067c4b50986) (w 0x2c695816d8d7e 0x5c62a486870022 0x5c406782fd02d9 0x152434380110016))) (q (q (w 0xbdc0b641718156 0x4400580ab02e2 0x270a055c5490d0e 0x19b43b8855b088e) (w 0xa8c01c80b10156 0x343438d7b0022 0x52a01cc2830a92 0x522055c141097a)) (q (w 0xbcc32384b50986 0x2ae00880ab0602 0x112466581c90e71 0x1a1c6bd80b18ab6) (w 0x26320b6c5490ee2 0x191c23e880705fa 0x44096816d059e 0x152401c81b30506)))) (q (q (q (w 0x514279804482e3 0xec44c68a6f000a 0xbfc18082f50376 0x5c433687710162) (w 0x1a1c6bd80110156 0x152401c81b30506 0x5b423e898c8163 0xbdc177812d0c8e)) (q (w 0xe40d980b105f6 0xe62a480110506 0x440dd8dc317b9 0x5c13f40b19af6) (w 0x370c787401b8036 0x440dd80ab0036 0x6cc01c800d0d0e 0x6c058416d8a92))) (q (q (w 0x191c25a84c30286 0x5b417d82ef05f2 0x3434380110ee2 0x2c62a481b30072) (w 0x6cc058866d0259 0x3c3a058c0110a92 0x33c01e83bd1522 0x3a5c32382f705fa)) (q (w 0x440058b950d7e 0x4b605885490d0e 0x2404580b704f9 0x237a05bc579170e) (w 0x254c48f85cf10d6 0x1a1c6bd80110376 0x15240968039001a 0x4423e8b2682db))))) (q (q (q (q (w 0x340b680b682e3 0x5c405880390a92 0x84c05981ec816f 0x33c13e827f005e) (w 0xbbc25a84c3014a 0x2dc322864305e6 0xe400680110376 0x3b12059c5490162)) (q (w 0x33c01780091b4a 0x190c17982ef08ce 0x44059856d0c8a 0x1dc40588039001a) (w 0x2ce0b88549025a 0x4405983431069 0x2de16c87868167 0x131c052859104fd))) (q (q (w 0x11f409b810b0af2 0x2c401c80b7131a 0xbfc18082fb05ea 0x343b885590992) (w 0x1a1c00880b30cda 0x9fa05bcd7b0a92 0x51c052802f03da 0x2dc2778da514de)) (q (w 0x19b43b885590992 0x2cc33482fb0602 0x6ec00680390162 0x15243438d7b0022) (w 0x1d8c1c287a68073 0xe40ca40a590aa 0x2c633685c88073 0xcb2059c72b030d)))) (q (q (q (w 0xbc416880b3031e 0x35ec2a482cf05e6 0x2c00880390162 0x2bd42338512816f) (w 0x341188ed0819f 0xda40a680cf10be 0x12fc196838906d6 0xe400580b1016e)) (q (w 0x33e2a480111af6 0xbec0398db30155 0x34ac323818d0cde 0x3c465c818f016e) (w 0xe42a480cf1282 0x2ca055c00b0022 0x11f4403803505ee 0x250407880ab0986))) (q (q (w 0xe4067818f1972 0xd6008800b0a92 0x2b9c2a48eb900e9 0xbec17b86bf096a) (w 0xd416584c30632 0x1e201cc00b0022 0xe432389950cda 0x4401a82cb1d72)) (q (w 0x31c42ee40118a92 0x28bc2b540358baa 0x18e415981608073 0x1d6314856d0af6) (w 0x1e619c890d1a29 0x2d12055c04101a5 0x1a8205bc4970fb2 0x25e401a40cf89d6)))))) (q (q (q (q (q (w 0x19a444c412d8aee 0x5b62ce8dee826f 0xeb20b8cbfd0f79 0x92436341798e6a) (w 0xeac0fb86b116f2 0x8fc110417b875a 0x5f61ad8359009a 0x1d340cac3370f09)) (q (w 0x6ce18f8cf70337 0x7263b083771041 0x7561f282390ffd 0x81e1c88d1f1959) (w 0x71211fc2a11d69 0x1a24259858708de 0x67a0e2c94b078e 0x926314877d0ae6))) (q (q (w 0x1b0213dc3910a8d 0x30dc06183651992 0x50c0a0855f0aca 0xec0ac80db01aa) (w 0x34443b042d9800e 0x252a196c77f0a32 0xd8e3bc876d09ae 0xdd6228807313a5)) (q (w 0x32ea1c3cd530f05 0x1324348439b8c9e 0x2340178af8873b 0xd8e1b1874c873f) (w 0x114c63d85331a39 0xeb21d8c03b08b6 0x151c48d43c38846 0x34443c043e58ec2)))) (q (q (q (w 0x1d8441887870a32 0x2b3c0df440f96fa 0x2d342d389df016e 0x2a9a226cd55081e) (w 0x2b0a05bc5a7016e 0x1d841c285010a8e 0x2dc3c0878716fa 0x151a229c831089a)) (q (w 0x1abc561864f12ca 0x1e042298761070a 0x2df428c844d016e 0x226a226c8310f0e) (w 0x1e143c38761070a 0x35341658c7888a7 0x6cc23f445d98e6 0x34046c680d105aa))) (q (q (w 0x1abc43d864f0eee 0xe1418f845d0ee6 0x103c1e987870ec2 0x113422987831aaa) (w 0x118e28c883116fa 0x177c1418db1032d 0x11be35883a90756 0x103c3c38761070a)) (q (w 0x113422987831aaa 0x118c28c883116fa 0x1abc3278daa889b 0x103c237831f02ae) (w 0x20c43c38519070a 0x35542268b7d0ec2 0x1e045be832c881f 0x18da196c8310f0e))))) (q (q (q (q (w 0x20c432d44538566 0xea2231cb7d0ec2 0x18e4710828b060a 0x17642b687730426) (w 0x14442008a091082 0x1d8431787770eea 0x1ac42ef878316fa 0x1134207832d08c6)) (q (w 0x146441887870f02 0x11362a48778860b 0x103c3c1830508da 0x1e1428c8e9e860b) (w 0x1e1c182840f016e 0x20c43c383851062 0x264a05bcb7d0ec2 0x2df43b083850a32))) (q (q (w 0x36b2182c8310f0e 0x2814288440f8682 0x1de42368ec50d62 0x15ec3c185190a92) (w 0x2df43b08385016e 0x160a231c8310f0e 0x16746b884718ada 0x2c7c55585d508eb)) (q (w 0x1df41dd842b083e 0x2dc2a4877908c6 0x11c62ce8470883f 0x13ac34d8d7119be) (w 0x1de4231877d083e 0x1aba20fc0b70a92 0x3a3a24bc64f070a 0x125c20f44998ada)))) (q (q (q (w 0x2df43b087870a32 0x2f545b6441f9062 0x2e2c3bb837b00de 0x1fc04284010ee6) (w 0x2ff421a87330efe 0x1d8421e845b0e52 0x177c1c286b0892f 0x35c424b876111b6)) (q (w 0x118c20f800b0ef2 0x20c43c380b70efa 0x1dda20fc51916fa 0x2c2314497983a) (w 0x1e142b689bc894b 0x72c25ac8590b12 0x3444e044bd8606 0x12f43ba84971b1a))) (q (q (w 0x1df45be876104c6 0x20c43c38781016e 0x125e2318305083e 0x1ddc70580d10779) (w 0x31463540d1983a 0x10ec3998441080e 0x1fc24288690872 0x31670587f9077a)) (q (w 0x91428a804f11dd 0x35bc037882116da 0x73c062877706f6 0x1dd425a81c1038e) (w 0x35c424b877301a2 0x1d8428c84a50ef2 0x1e0405b877d16fa 0x118c20f88310f0e))))))))) (q (q (q (q (q (q (q (q (w 0x13e20f832d060a 0x2de3998a870f01 0x160c200856d1411 0x34c42b540c5886a) (w 0x12643bf40d189fa 0x35c42ce87290b06 0x71e21e877d0d42 0x11b459981270965)) (q (w 0x1e0c2bc8e50848b 0x13dc2758b330be2 0x1dca182c7790992 0xa2c3bb832d8522) (w 0x1e0c39683af1ade 0x107e5fe873e86f7 0x11063b08b5f0eed 0x118e29a8531135d))) (q (q (w 0x22fc31944979746 0x126612a825908da 0x5343b4836d0f39 0x95424c856f0e5a) (w 0x2e8c29c8519049a 0xdb43cf4497892e 0x1dac396814d02a2 0x95429c824d092e)) (q (w 0x1e0a24bcba30a32 0x125c12a825918aa 0x15ec6e4444d889a 0x315422688310b5a) (w 0x11365d1825504b2 0x100420285d90f8d 0x146412681510a2a 0x31545d185390ede)))) (q (q (q (w 0x1d6a24bc25504b2 0x64e3ca88270326 0xc7c0c983031575 0x125c3d181bd0d42) (w 0x31543b7824d0506 0x113429c825504b2 0x14e43b041939746 0x544396444d9746)) (q (w 0x2e8c0c9844d0a32 0x5341b68776889b 0x1464126846d0a26 0x64c22682551746) (w 0x6fa0c9c5490ef2 0x39841b440ab8156 0x11361c582cf12ba 0x52c43080ed1319))) (q (q (w 0xbe40a1449781a6 0x39945c444998292 0x361c06944a5853e 0x29ec79c84a51e22) (w 0x3b1451d872d029a 0x220a252c78308da 0x315425ac0d30ffe 0x33240de8e1904a2)) (q (w 0x304061805100fa 0x95412684b4897b 0x2aa0c9c1bd0326 0x2632055c1bf040a) (w 0xe2c167824d8fc2 0x12f40c980ab0932 0x14c429c8519094a 0x157c2b185610a6a))))) (q (q (q (q (w 0x2ae02785490ef2 0x11fc0c9c6471c2d 0x34c180886101da 0x3b42252c7790296) (w 0x1f466482510bb2 0x30406180511c5e 0x129418f83a90506 0x2ac3bb815106ee)) (q (w 0x14e428c85490ec2 0x158c2b085350a62 0x2f2c3bb40518abe 0xbf424b40ab8ec2) (w 0xdaa069c14b01a6 0x50c24c886102ea 0xc4c185877482eb 0x5d407d824d0566))) (q (q (w 0xc7c03280d3063e 0x20b2032c19701a6 0xddc0b583ab01d2 0x1d84032877702a2) (w 0x157c2b185310a32 0x14629c8051032e 0x1dda032c9ed04f1 0x108a069c76111fe)) (q (w 0x1ccc05582831b86 0x14e4020803d006e 0x13a055c83100a2 0x3a629c8197007a) (w 0x341c177811f07f5 0x6f41c5898d10c2 0x33d460d87ca82d7 0xfec350811f0ffe)))) (q (q (q (w 0xe3c78683fd0abe 0x1c0b581bf0452 0x14c429a8563006e 0x13c29c80410a92) (w 0xd220bac0510156 0x1f4a189cc3b1092 0xc4c1a087ff05d2 0x6fc69382290566)) (q (w 0x5d40b581331a52 0x14c429c8549000e 0x2ac2af85630a6a 0x13c01b83fd0082) (w 0xd343b9413380a2 0x12440c9416b9ac6 0x6fc166888905f6 0x146418f8d2902d6))) (q (q (w 0x1de402080e90156 0x2401e87330a92 0x14402780370266 0x3b43f083fa82eb) (w 0xe3c0b540ed8716 0x21b40ab80ed037e 0x5ac59f40ed8d42 0xc7c6948175029a)) (q (w 0x1ccc099800901da 0x2ac2af85630a6a 0xf41fe804101d2 0xde028804f006e) (w 0x5340a88a7b0eed 0x1e0c2368ec50e5a 0x15243bc8761037e 0x1dd2028c5390a32)))))) (q (q (q (q (q (w 0xcdc193878519e6 0x3b1456e878106f6 0x1de43a6878308da 0x14c428c854900a2) (w 0x14e401b85470a6a 0xf4473b877280a3 0x34c29a853115ba 0x1d346798785066e)) (q (w 0x2ae29c80370a8e 0x2ac76289ef0d1d 0x135c19b80d305aa 0x151c28c8cf30f0a) (w 0x1d342a487790a72 0x1adc06340ab806e 0x119c159864d0c8e 0x1dfc76284050616))) (q (q (w 0x16e442440e98a32 0x4ce1b1877c81db 0x1dd406980e914be 0x1e140558e330eda) (w 0xdc2a3855f01da 0x2ae02785490a72 0x8ac76680c904c1 0x3261c785f314f6)) (q (w 0x1a3c32780c7137d 0xe3c064877f080a 0x14c426b833701a6 0x15243bc85390a8e) (w 0x34a063c0370e9a 0xc7c1a38579085a 0x212441d8e510b5a 0x2ac0df80c70f0a)))) (q (q (q (w 0x151c2af8531009e 0x15240288539006e 0x2ae332890680a3 0x20c2063c66d0899) (w 0x1584583866d1476 0xc9c1bd40c980a2 0x1de43a687750f02 0x14e401b85470a32)) (q (w 0x1441c580c9018e 0x362c77e40c78a92 0x1f404a81c10ee6 0x39b418e82130462) (w 0x356c1268369107a 0x14e406480c7058e 0x6f42b185610a6a 0x1e42063c0510716))) (q (q (w 0x3b3c18585df0b96 0x2cea064c2b316c2 0xdb410980c91112 0xe2c77f814d1ab6) (w 0x1de2064c7790eda 0x356c074c14d1dfe 0x157c2a480c9058e 0x31e0638051006e)) (q (w 0xe2c063866d0239 0x34a063c0510a92 0x151c2af8b3b063e 0x31c0288539006e) (w 0x1e1419b80d280a3 0x31c02885470e9a 0x4c201bc539006e 0x193c77740518a02))))) (q (q (q (q (w 0x3266368c7a818f 0x116c63d40d3832e 0x546648873281db 0x9e409581e11c35) (w 0xa0c211821312aa 0x1dcc1bb8b5f06ba 0x35bc0cb877702a2 0x8820b5c7610eee)) (q (w 0xcc421d8407080a 0x25541d587671c3a 0x108c14782930426 0x35c45e5835d0506) (w 0x65c399815102d6 0xddc6b785490ef2 0x249a0a8c7610eee 0x151c3a6816b89ae))) (q (q (w 0x25544258e1d01da 0x116c2a48779006e 0x21e43bf417582a2 0xa8c51e87731452) (w 0xddc6b7803702ea 0x5d60a887610eee 0x92404482c10f05 0x70437181c504da)) (q (w 0xc6418b86c701f6 0xb943c28157066a 0x8541d4831f05c6 0xd742a382b30432) (w 0x15243bc8d7d06b6 0x1d843bb83771ade 0x5d43c0828b02a2 0x10ec255830c8113)))) (q (q (q (w 0x78403f877502ae 0x365413c827d0382 0x119c41486470cda 0x64e6aa84050a2e) (w 0x15b413c8a4f1b29 0x1e1474489710382 0xe5a0e2c77d0f02 0x45c4c583050ce6)) (q (w 0x64c6b881c51b9e 0xacc0ba81510ef2 0x35bc1ae821306b6 0x1dcc3b0877706ee) (w 0x64e2a480370112 0x214c2a3808b1da9 0x17742bd80751586 0x22e428b87750802))) (q (q (w 0x64c3c18eff08da 0xd7404482130ee6 0x35bc3bc81750f02 0x5443b0877706ee) (w 0x23d405040758a92 0x33840eb8b468113 0x13ac05541518aee 0x5d62b886328157)) (q (w 0x14bc24584cd15ca 0x1b0c365870f0e2a 0x145c2898403080e 0x64e07f80fd08da) (w 0xc6417b8a59037d 0x194c15986bf0f0a 0x18cc31c87050c9e 0x2ccc3be85710782))))))) (q (q (q (q (q (q (w 0x716704846d15ca 0xc6418e82f7138d 0x193c15986810d7e 0x15c4319863905ce) (w 0x100c2888415078e 0x1c5439281c50766 0x64c0aa800f0d9a 0x1534351877f1592)) (q (w 0x11b403a8165006e 0x1d3407f80fd01f6 0x1dca0c9c5490ef2 0xefc45d81c59b32) (w 0xea210ac4150836 0x58418f87731702 0xacc1a982b90632 0x854297848b0c6e))) (q (q (w 0x15bc361877d0e1e 0x15f41ab8155001e 0x17142028a2d1dfe 0x5942a686a30326) (w 0x3ec3c1846d00ea 0x1de43a680ff01fa 0x15f454e41938a92 0x3ab45648671077a)) (q (w 0x296455c81bf15de 0x1e1426483bf1ae2 0x64c6928b310966 0x1dd43a6878308da) (w 0x1d42a48779006e 0x8565f287848327 0x86657781170c9e 0x85632786650429)))) (q (q (q (w 0x251c110cd710965 0x26fc32189a508ce 0x10142e3856d0a92 0xdc35d85df0efe) (w 0x35c460387848453 0x8a476e83d30156 0x1e1419b88d08453 0x3b743be87810156)) (q (w 0x92601b83d31156 0x1dfc5dd88bb0ee5 0x8a407d80cb0492 0x6fc10a86bb0bbe) (w 0x1de43ba874d0432 0x1d40c980b10a92 0x238c3e44193806e 0xfa43b988bb0eae))) (q (q (w 0x1b042ef830d0382 0x2b241ca864f0eba 0x40401b8aef022e 0x1d42a487790326) (w 0x1d344718784842b 0x10441da42198eba 0x19842d5872313aa 0xefc1f184890b32)) (q (w 0x15e423384b3095e 0x8643278a030c8e 0xc3415982b50382 0xc0c351875d0616) (w 0x366a10cc1010c52 0x15e425885af077e 0x19944838a030992 0x86608083030432))))) (q (q (q (q (w 0xdc4c585f10155 0x17ac4d38adc8453 0x8a409987848493 0x8540df83030432) (w 0x64c03a80370162 0x8641e985490ef2 0xdc0588215037e 0x15243bc819300ea)) (q (w 0x4ce546830a8163 0x1de40c981010eba 0x15aa10ac0b10a92 0xc7c09942198df2) (w 0x1d6a149c7790202 0x2f4c3c142b5864e 0x2c40c985490ef2 0x2cc415a42c18c9e))) (q (q (w 0xa4c34f84c90266 0x40405882150582 0x1ddc2a487790326 0x1ec68981428163) (w 0x63400380db04be 0xeec07980b3030e 0x322080c67b115a 0xdc0c68ca700e6)) (q (w 0x4ce03a80b10352 0x109c1de89150151 0x3124099813d0ad6 0xcf4102820d03fe) (w 0x1d405881a90372 0x1afc335864f0d82 0x3ccc2cc4193806e 0x234c21e83f5115e)))) (q (q (q (w 0x1dcc2b583eb17f6 0x4f405c83bd042b 0x6343d786eb0272 0x96412f8189173e) (w 0x31c467e8ead1592 0x19ac2a48193037e 0x2c40d486c10202 0x4e601b86bf00ea)) (q (w 0x248c1de80c90429 0x94c0c48b9f0dd6 0x3ab4564825904be 0x2c40d4854919fa) (w 0x1afc33586c100ea 0x26cc2cc413d806e 0x9b45fc81c10f16 0x6242648ea107b2))) (q (q (w 0xedc213842f0ad6 0x6a42a4860311a6 0x64e5fd82630c9e 0x64c2fb88f51881) (w 0x6a435f866b0d82 0x64e03a80370162 0xf642178ea10311 0x15ac2cc860309fe)) (q (w 0x333437c82090542 0x15240c9877303ae 0x1b0403a80b10352 0x29d45df4193806e) (w 0x31842a481930aee 0x2c40d48ca701d6 0xdc35f866b00ea 0x2eec09782188327)))))) (q (q (q (q (q (w 0x70414642159ac2 0x248c09785f70636 0x22ba097cbfb0162 0x2fec097856b087a) (w 0x15e45df82150ee6 0x19ac65380eb18c2 0x4e409e81bf0326 0x1b0435f81010a92)) (q (w 0xdc03a80b10352 0x1ec02a85dc825f 0x1563eb818916a6 0xc5c10ac1c11d11) (w 0x3a8403d81888433 0x8640a4811f0006 0x18f449183bd0082 0x4bc2f585f100aa))) (q (q (w 0x64c65380eb0cd6 0x40409c813d037e 0x2c40d486c10d7e 0x1562a4803700ea) (w 0x2ec0c48b9f0f5d 0xec0648427085e 0x19ac09e81bf00aa 0xdc36086bf0202)) (q (w 0x15603a80b10352 0x8240fe8f130b31 0x26fc05d80c30af2 0xedc1dd8427085e) (w 0x40407686028203 0x6a401b85490d6a 0x2c401d8075072a 0x2ec02e8430825f)))) (q (q (q (w 0x324636807306ea 0x6a401b812f134e 0x4be058803b00ea 0xa7c04a89510151) (w 0x10c406180bb00ba 0x1cc22881510c9e 0xdc7008edd0be2 0xec03a81a90a92)) (q (w 0x35c46b441398162 0x1dd43c287810efa 0x31bc4c087730492 0xcf4102820d023e) (w 0x50c251814b01be 0x248c1dc866b01e6 0xec09781390192 0xe5405881a9006e))) (q (q (w 0x4be2a4877900ea 0x1df4211844b16c9 0x4e63c287810e66 0x38cc2ce88510ee5) (w 0xea460183bf010a 0x112c2028435086e 0x1e043998d550846 0xea209ec1390f0a)) (q (w 0x55c70d80998132 0x2143b98dd1047e 0x32645fe8b3682a3 0x2842fb89228327) (w 0x2c40d480370ad6 0x54421b421980ea 0x546399877f080a 0x86421e844f0492))))) (q (q (q (q (w 0xdc40df812f027a 0x4be03a8055072a 0x11b445580c704e5 0xdc401b878302a2) (w 0x15243bc812f00aa 0xdc54080b101da 0x10f410c40c7825e 0x1541ca81bf018e)) (q (w 0x2b6c2cc40c780ea 0x52c0a1820d03fe 0x371a09ec3b901e6 0x24540ff81db03ba) (w 0x15ac2a4813d1616 0x2c40d480371a8a 0x28cc585415180ea 0x120a0eec3f70076))) (q (q (w 0x3cc0a184a301be 0x86463681388433 0x5442bd8e8f0d6a 0xdc6a2856b03ba) (w 0x15403a80b10352 0x4e62a4812f018e 0xb7c07080d70309 0x1efc4ee84b082a3)) (q (w 0x41432a888e83bb 0x5542e5821717a6 0x3bfc3bf877502a6 0x1fc43bb87830f0a) (w 0x13240a881dd01f6 0xedc213842f0ad6 0x19ec45b89d50bbe 0x1d405881a9006e)))) (q (q (q (w 0x7c42a48779018e 0x54609781390afa 0x52c19e8ec90151 0x15ac32784610076) (w 0xeec27c80f313aa 0x4e42be81510772 0x1d405881a9006e 0xe540df80c7025e)) (q (w 0x4ca02ac07500aa 0xe4c07886bf0cee 0x1d40588037037a 0xef455780d08153) (w 0x14042b586c1084e 0x19c403a80b10352 0x2a402a80370d7e 0x6240a68efe818f))) (q (q (w 0x373c0638ac904be 0x1542a487790d82 0x2c40d480370152 0x1ad472a40c780ea) (w 0xd1459581c681a3 0x3440df85010ad6 0xdc05480550a02 0x31c1ca80b10352)) (q (w 0x1562a4877900ea 0x1d61e389b714c1 0x2a63e68a870e89 0x12cc18385870ef9) (w 0x1d4054846d0c6e 0x2f5c3bc84591de2 0x1a84327859d0406 0xd1459581c3120e)))))))) (q (q (q (w 0x1d601b80550a92 0x1b419f8e310d41 0x1de2036c3691576 0xacc483864f1cba) (w 0x1dcc1188efe8153 0x329c2b4862517f2 0x84c02a8391006e 0x1a5410287791bda)) (q (w 0xdac0ac80f7029a 0xe442a4806d0152 0x241c3388e5700ea 0xdc02a8ab7037e) (w 0x2a621383bc80db 0x2c62b581ab016d 0x16742da85b90152 0xe44360806d0d42))) (w 0x2adc0df89070ce2 0x1b52036c03700aa 0x19c435a83bd197a 0x153))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2139948428184489377798),(5,16309264599),(6,15033811097),(7,222655064268806),(8,1990871),(9,7932924208295196278922),(10,1917003),(13,96768768417927),(22,70730536107033769406750889),(26,1058470170803470504),(27,16980386013),(28,71335294344914990137999520),(33,14160576538),(35,435805674616520401644369838214),(36,75264524660117217234837677),(39,15101305032),(40,9187564043226247004313),(42,16980385978),(45,9298280512273448853643),(47,12415533088),(50,788223404418727968),(52,53199119357152700186869899),(54,9335174021313803419805),(55,85765933981738),(58,76473745659168822035554457),(60,824258249356419210),(67,118209782292633),(68,1085497267669598377),(72,11678122127),(73,117659959230615),(76,270246766182539279),(79,68725986951200),(80,132506990543017),(82,138550948626493),(84,344407132515148118042493916986092580962326),(85,9335174031210012311721),(88,72543851202621599017836648),(89,66497856892333821558685842),(91,16107307112),(98,623994324019973603642296631366),(100,8302025741649243742353),(101,100617193595030),(102,282268465021333457680875208744),(103,1121523865665241272),(105,68010194875590604938747937),(115,96218610016391),(116,133056612188315),(118,8892344074404132757649),(128,40546383083827930157326635020288401544),(131,132505983983792),(139,1139547611231649965),(141,4381495706021814894946548746158214),(142,73753441109525380510212277),(149,139104932995244),(150,75264598447103409489789108),(152,1121528813870317752),(154,64986551913254707258335368),(155,1121529913650462901),(157,4462667441652123926058495919726737),(158,4685771473225897575764941077684360),(159,557135888647129120346935074961),(171,16644489273),(175,596758131813980357348623253679),(176,1040432131183337622),(181,8892267458776789155865),(182,128104312660038),(184,8855473044873370271758),(186,13060817284972170494034),(188,1080959577744703520),(189,1747465381070995488),(190,262461424392744853085664690216),(200,85772108693537),(201,133596501901326),(202,16643465241),(203,10470162465),(204,1135043461982658740),(205,16644243513),(207,1094501715527090223),(208,10201341985),(209,6899906536868590977174),(215,8265132240304329556001),(216,1117024661197946937),(217,1117010917370249273),(218,7248633954),(219,222104838832168),(225,1121528812863299737),(226,1040455772025577518),(227,75264340170160132612096087),(228,10469466162),(230,106994141370981677787373575),(232,10847144907794660253719),(234,73450877464594764998754476),(238,614091408353090380268474916886),(244,64987289796530653948436616),(247,4464621021529240764433),(250,1121529912375025817),(253,108807788399861599707005000),(259,9335146978823170875549),(266,1117024664420008103),(270,1117019159210631224),(271,1062978718434410635),(272,126449676337174),(276,9335174031210683572393),(279,96764338905169),(287,1085468677548400809),(288,94019451748399),(289,7969817691493806317718),(290,517961790601502745),(292,76473524293741836055969961),(293,56523849896097559138762898),(294,846779546229506199),(306,58830449238063),(307,842269348994678816),(315,6494042137350181625991),(317,1139514622124163105),(328,1058448728513773600),(342,131953275027600),(343,136904768684149),(353,34456378341592113233592338),(354,119304595710044),(356,968375087236817043),(364,344403143654617579457291673727523318030481),(366,1089987120515678387),(373,8633913992245639692430),(386,626472924255466072327327498310),(401,9187320822455069933703),(402,66497856892329422908178465),(405,824257699600760999),(406,1058448720527736864),(421,532375878345234023470672797841),(422,30789479956497),(426,563012083009683515),(431,517946396431958042),(446,842268249215336463),(448,6899906538517992652950),(451,6567603902872358977562),(461,1103450635766685788),(462,119305132638264),(463,435807790716356108556700885127),(464,2535529006814118221701654409257007),(472,596755107506921725646710448273),(481,131951059501088),(482,129754184032337),(486,74962367014719950362878150),(488,8966176068551893704873),(489,16309379303),(498,85772108537912),(500,130303873360038),(502,7416487435122425118868),(504,1058442131310518411),(505,1135044011537080521),(516,15704358954),(518,15906463915),(519,1121530462734835865),(522,6241755206),(523,7181402138),(527,8486150840086859743246),(528,127557845844088),(529,16107307057),(537,1751950838018203663),(544,102265050759200),(553,98414076256338),(558,8966203114338980913327),(559,1135039059976126496),(561,9335174025712856998109),(562,8633913992795529773222),(567,72846082369244844595314744),(568,128108339191878),(570,1049465172249075799),(579,1094498966748487823),(582,132505379938449),(583,71032878224387470448255144),(585,9298239972728164778040),(588,7969808679346279465096),(589,15704875116),(604,14564352151),(607,16913268829),(615,544988887400505424),(623,1837521980254421017),(629,136904298930380),(641,468430991934283823),(660,103916399558813),(661,36272091640024608841080881),(673,138553499295900),(674,133605831188693),(675,10470228001),(679,10804985904),(680,9866182799),(682,68727060914274),(706,8634112172067773874223),(715,8892371099301103132841),(724,824254950485975175),(729,8634112172069787664464),(734,7822230218758660685967),(741,7248633898),(742,65288156192370657376403591),(752,563013732679901244),(755,37783101318056363772248104),(756,126455515504777),(762,1058458625931321514),(770,623996742093032377854448730280),(804,1058470169796796585),(805,53330005327897),(815,66526963638304),(817,1085496716772614289),(833,132505983885488),(835,15033663521),(860,6899915548465623580718),(862,8264934056631018258465),(865,213856219643910),(866,1116961434782851122),(867,213308745809960),(868,33853797224871843798065196),(869,222652312666118),(871,224853617901608),(873,1139543212648005808),(875,3318049),(876,3350817),(877,33851841631294956146851856),(878,72846451650961772264423600),(880,216059672625224),(881,3187043),(883,3186983),(886,9187564034978970435768),(888,66524144877606),(889,213310893555784),(890,129207784546445),(893,195168951697480),(894,218258695880776),(895,222656742391880),(896,1090000867430719627),(897,1824024375511933004),(898,224306009833544),(899,63228495978546),(900,96768432914478),(901,1094498968627798197),(902,129206173704365),(904,517972787932479526),(905,963886882651439303),(907,1098993770350174322),(911,8965964399368870273158),(912,1121530462130905259),(915,1040432681274515591),(916,58830785011792),(918,63228093325338),(920,8966158054153451397289),(922,131953073455153),(933,1085497267669303457),(943,8966176092740612628618),(950,117659959230487),(964,563012083009683516),(967,623988277582909994478114914452),(981,1080981566031528019),(983,102264984453263),(986,1117015859064471577),(991,1089997559567147030),(992,9150620988537844391975),(1002,1053945679448457308),(1003,1058470169729523858),(1004,14832836817),(1009,1094503917638443206),(1010,119311441690777),(1011,544999334170386520),(1015,109413756493959),(1016,100617260703894),(1017,9150666051479267770566),(1018,126449676320782),(1019,343041183926521460433920298236173825998991),(1020,1058448728514674830),(1021,828762948495417479),(1023,1094478076094898346),(1024,62126165450784),(1026,481917598943272974),(1029,4464621025927287406624),(1030,1094477525801844870),(1031,68723436617776),(1032,1135043461982617785),(1033,109962371203209),(1034,73148682903179255057121453),(1035,1139531664017686696),(1037,1062978716488294539),(1038,132506923163821),(1039,1035894442332799046),(1042,1121523864993988761),(1043,1121523865665069209),(1047,102814874558598),(1049,1040432131049119914),(1050,1121530462063755417),(1051,9187573042176412975271),(1053,1139547611231617208),(1056,1062978718233223343),(1058,1094504467595583658),(1059,131957033476281),(1060,1139547611231748312),(1062,133046813253654),(1063,1085494517078286505),(1064,1044962120432017583),(1065,1040432130981970062),(1067,68722698223645),(1069,128650578813027),(1070,133056611278947),(1072,116560246309013),(1073,842269899086766219),(1075,9298240006267967234218),(1077,9150670557827942449320),(1078,842274297670213779),(1081,8929066404873044705419),(1082,129206173802669),(1083,1135039063399211180),(1084,481918149437284378),(1086,6494024117452704669832),(1087,9298244509318241452204),(1088,76171219020309195453202601),(1093,98967926169768),(1094,3099395317538511470598),(1097,138555109056627),(1099,8633913992245169733770),(1101,563016481593065532),(1103,463924643527843887),(1104,129207784136843),(1105,129207784038539),(1106,66524144861216),(1107,544997684231733304),(1108,9335043359741414146080),(1111,1053968771003842574),(1112,9334899242354919276576),(1113,139104060407989),(1114,103915594293390),(1115,9335169527061367455956),(1116,517946946456313882),(1118,139104597278829),(1120,9298240006267967234221),(1124,76473745663667472048791724),(1125,5111773884190569820362239156502682),(1126,124259109585010),(1129,131951059410991),(1130,563012083009585200),(1131,14027415695),(1132,1080963428250878096),(1133,9150670557827942711496),(1134,136351858401432),(1136,9298280542513307254996),(1137,544999332425170969),(1138,4612231017210057261081),(1139,128658296201296),(1140,9187577558973267247304),(1141,136903694622889),(1142,8486326530506415587462),(1144,1135043461982617789),(1146,132506252378321),(1148,1094477526070509718),(1149,1094477526070542490),(1150,9335169527061367455961),(1152,954875282531164297),(1153,119311374540934),(1155,136905573990569),(1157,1094498968359362743),(1159,563016481593032760),(1160,131947905646680),(1161,378343605217148934),(1162,127007620407462),(1163,1099011915513651410),(1166,32989040082969),(1167,8486322025807343861928),(1168,1121528813870252208),(1169,123709622419609),(1170,132505110650929),(1172,8486475169636828995731),(1174,8523206506205483950226),(1176,134702725243050),(1178,515043509127709532471063355532),(1179,707145415577936006),(1180,1099011914909311159),(1181,828762948696744074),(1182,1117024664621293736),(1183,69519950035413760782499974),(1184,15033630753),(1186,623993417178057513059625566343),(1187,1085494518957400233),(1188,6863017558368784269427),(1189,56630755123222),(1190,8670987639222433071242),(1192,100616656593031),(1194,139104395591853),(1195,1094503917571219657),(1197,9187577559523492823249),(1199,837765199746654355),(1200,114906549289064),(1201,53332488683545),(1204,83571004678233),(1205,9298240005712707911727),(1207,8486331036855090659496),(1210,116010826260627),(1211,1040455771018903687),(1212,1121523315976634537),(1214,1121529913046130869),(1215,963882484068057287),(1216,8966176093294126874824),(1217,1044962122311319752),(1218,65289410679062857111486612),(1219,129207784546474),(1220,1121530463808970968),(1223,75264561580639609889235120),(1224,1080992019110232231),(1225,134698563764284),(1226,1121529911972389045),(1227,4462655053787590042416666524139660),(1228,132503030833168),(1230,8707921672960839467182),(1231,391858802347540486),(1232,73752592536779443454320793),(1233,129758144512204),(1235,1139544312227045589),(1236,1121530462734844065),(1237,8597218666330316988586),(1238,74962366992199749779972264),(1240,851278747542053002),(1241,128101225758808),(1242,1089997568022872086),(1244,134702188167317),(1245,101167352135815),(1246,9187577560622870315190),(1247,1099011914909532372),(1250,1062978718702846090),(1252,1094503917570973871),(1254,56630755123282),(1256,133605831123122),(1258,9335151511563212128460),(1259,66497229585940075653529739),(1260,224858516987944),(1263,9187573055923462873261),(1264,3210111812980367835146),(1265,299615645535660739432410349608),(1266,8302025743848535466129),(1267,134706416558269),(1272,66496823744058005491163275),(1273,8597223194669492920498),(1274,75264635322574957228515506),(1276,11878760480),(1278,8486331036855090684078),(1279,9187573055923462873301),(1285,76171292834334579537576138),(1287,544999332492271641),(1288,3210111812430612021254),(1289,1139543212648317132),(1292,65288746488181016082055303),(1293,62129386946607),(1294,9187523502580377649304),(1295,563012083009781840),(1296,9187564043226314358984),(1297,9187451394952519974969),(1298,68723436552224),(1299,53199119357154349924098187),(1300,1139543212648267957),(1301,544757697290793403921059741836),(1302,7181402194),(1304,1121523315976298665),(1305,131955691233424),(1306,62128917282904),(1307,139103053611165),(1310,132503232192657),(1311,544999334170198057),(1314,9298240006267967332527),(1315,76171477315286115515269330),(1316,48384350699527),(1317,1094504467595583690),(1320,1139531664554606765),(1321,1040432681274703918),(1322,563012083009585199),(1323,8892371075658583056529),(1325,127008761258150),(1326,544997684567400495),(1329,1089975025887764626),(1330,8929066404872709161106),(1331,1139543212648243401),(1332,62126433959983),(1333,846779546028187787),(1334,1058449279075721355),(1336,563016481458577449),(1339,4612231016110881308732),(1340,76171182131347189529133243),(1342,68727060889677),(1343,9298244509318174605513),(1344,9335169527061703000269),(1345,126447528566823),(1347,7584153617),(1348,1094477526137757862),(1349,8965964399368870363290),(1351,8560329705972183711912),(1353,8929061901822569136274),(1354,136905572950073),(1356,9187564032779745624237),(1357,136903762043084),(1359,1044962122311344342),(1362,9298280542513307295960),(1363,76171514204273961841959128),(1364,9298280542513911234761),(1369,68723436617760),(1370,1139539913106481325),(1371,1139547609687875765),(1373,8929070911221921120426),(1374,9335174016363987919017),(1375,842273746773524627),(1377,1040432126820319264),(1378,9298240006267967471788),(1379,134702456807590),(1381,1121523315305160803),(1382,62127104729102),(1383,1121523865061089449),(1386,1121515066753458342),(1387,623997044361407791259610415304),(1388,73148535446313658018480273),(1392,75264192524140601371189414),(1393,1116992773347049504),(1394,63228831531095),(1395,1121529912375042229),(1396,8966176069101918019757),(1397,131947905646624),(1399,139104597278893),(1400,1094478076094898330),(1401,1135039063197024336),(1402,1121529911972421813),(1403,98410049232934),(1404,53199119357155448965939336),(1405,6510190624),(1406,8929061901823307538601),(1408,73450729886136926427529384),(1410,9298280541960329830545),(1412,9187564044322335940742),(1413,76473708765686172778922184),(1414,117657945956491),(1415,224857711607857),(1416,72845455256526777952116878),(1418,1121528813870252205),(1420,1121523314097250473),(1421,1121529913046376658),(1424,1085495067505270953),(1425,1121530463808921769),(1426,900812295659192457),(1429,1121523315305160857),(1430,4482848325663525781442146834940040),(1431,626472622208523650349258932396),(1432,63227824889878),(1433,63227824889926),(1434,68009751991577410062631048),(1436,3154427921),(1437,1139547609419415733),(1438,1139547609687883957),(1440,9335174031760439386296),(1441,1139544312226742453),(1443,74962256293718162515812518),(1444,4612231016110881308731),(1445,842274846687944858),(1447,1117024664621359281),(1450,74962367014719950362837190),(1452,116009685147786),(1453,69823804974938738677637293),(1454,8965959894120512315530),(1456,136351656902713),(1457,1058448728716075162),(1459,94018647244934),(1460,1085496717980836020),(1461,1094503917571096746),(1463,9298240006267967610955),(1464,2535600817008984088945030200721448),(1465,544988887400054809),(1466,73148867591322213893497014),(1467,68727597342752),(1469,213308745850927),(1470,123709890822301),(1471,32439150051353),(1472,222104838873135),(1474,133605831155925),(1475,1040428282691068039),(1477,72846451542859436610936974),(1478,1094503917571219669),(1479,72846377854976078946623630),(1480,1085463729074946190),(1481,119311374639250),(1482,139102986346675),(1483,9187564045425740357849),(1485,129207784259722),(1486,131957099831405),(1487,8117414157133615882380),(1488,70427603630808318149271692),(1490,1089999768120098866),(1491,138554573144162),(1493,1040428282691272873),(1494,76473487328187845711339570),(1495,1085497266528559277),(1496,544755278406032920444406988938),(1497,96768768655499),(1499,9150670557827942441133),(1500,96218677100583),(1503,8966135548799832473746),(1504,9298276039463032750258),(1505,563012079787966481),(1506,1040432681274695830),(1507,1085495065290580110),(1508,8523413684433464967302),(1511,96768768565387),(1513,522480784532529207),(1515,1121499123901980838),(1516,517946396499173414),(1519,1094484123408851079),(1520,127008760782983),(1521,562982392168710161),(1523,8929075414271926919334),(1524,1139534414541709485),(1525,465519862336850895076083253388),(1526,9187577545770603921478),(1527,71333560143779537324466315),(1528,623996742129952889802278699058),(1529,12683968544),(1530,1121528814205796553),(1531,571996610354779223037291446446),(1532,131951059394602),(1533,9664061455),(1534,56630687957006),(1535,1094477526070321287),(1536,569517102982069618609310728327),(1537,131951059861552),(1538,842273747243294867),(1540,62128917250080),(1541,544750442702745451429784289418),(1542,16912228445),(1543,1085496717980573866),(1545,10469777441),(1546,68723436568618),(1548,6936818043812968784040),(1550,133599051866141),(1551,9298253514860242010160),(1552,824256600088977543),(1553,9298276039463032791218),(1554,4381495701185263034733794614706310),(1555,102816283992218),(1556,13061362219977393619018),(1558,1040455773099180166),(1559,1094503917571063974),(1560,1094503917638443174),(1561,102816753819818),(1562,1103514962096447634),(1563,101716571013289),(1564,9298212957725321977899),(1566,121510397894802),(1567,6862977020473640075402),(1568,8302025739450220544153),(1570,1139539913509036205),(1571,9335146978823103701131),(1572,1085495068646342832),(1574,37783396502000237560561704),(1575,7181303878),(1577,8929138465216331677835),(1579,435806883542358030672054009992),(1580,623994626140594960057253593254),(1581,1058470169796796554),(1582,1058470170803527855),(1583,138553297805468),(1584,123709286932626),(1585,1040455770549117063),(1586,792729753027223687),(1587,6899893028269067485329),(1589,96217066512527),(1590,123709286916241),(1591,96768768532615),(1592,130304208887976),(1593,1040432681274704047),(1594,828762948562706598),(1596,132503232192687),(1597,8302025739450220486801),(1598,1058470170803527819),(1602,1094477526070411414),(1604,65289410557456870878118033),(1605,9298244509318174744777),(1606,1121528814205984944),(1611,6510215197),(1612,7181303822),(1613,1053939081573384272),(1618,56221839824645732097507474),(1620,1085491219280551951),(1621,15772475506),(1622,8965964399369407144070),(1623,128104850071694),(1624,9298280541963685331113),(1625,62129655382033),(1626,129207783997483),(1628,15033565217),(1631,900812294585450633),(1632,65288783476248604570755208),(1633,73146875099735434166681735),(1634,517972787999858726),(1635,128106460790951),(1636,130302598029450),(1639,114910240563337),(1640,14027415690),(1641,138554573168781),(1642,74962293209700666021634215),(1643,133605830647955),(1644,563012078982660125),(1645,9150666051479267508390),(1646,102815948316811),(1647,134156727894237),(1649,1103480874954039442),(1651,1121523862846480534),(1653,7181451306),(1654,9298244509318241714317),(1656,1058442681200779430),(1659,968375087236792473),(1660,8892389116999019921579),(1663,623996742166819330510323900585),(1667,842273747646120104),(1668,1089950282312196177),(1669,53331280142350),(1672,563012083009683485),(1675,9187451427390327849020),(1676,6899906535768945041562),(1677,8117414153834745462817),(1678,8892344070006086434985),(1679,1094477526137757831),(1680,6899911046515666509959),(1685,133604757184693),(1687,101167351849095),(1688,136903225057464),(1690,1121499123834757255),(1695,8301958157414907936913),(1696,842274297670353043),(1697,12415631392),(1699,118209782145048),(1700,9298240006267967250602),(1702,1040432681274720431),(1703,8523238036351483216022),(1704,8523413693229625057414),(1706,16309346410),(1707,15503081578),(1708,136901614297260),(1710,56524108186546137139044491),(1711,1053939631262097546),(1712,824254950418882710),(1713,846779546028318867),(1714,1139547611231748280),(1715,96768767647783),(1718,544755279439118145865691332752),(1719,10469466139),(1720,15435751495),(1722,98414411309094),(1723,73450582465323217091780786),(1724,1058470169864003754),(1725,1761376),(1726,62126433886240),(1727,76171182140359338062487722),(1728,134702725259445),(1729,842273747645841542),(1730,1121496924475957398),(1731,1080965627274182828),(1733,594274089419844137426158207116),(1734,1099011913835569335),(1738,98967926202513),(1739,222109000056931),(1740,1040455772025577647),(1742,37783396483989134968823856),(1743,37783396483986936012668976),(1746,1058442681200550027),(1747,1040455773099180175),(1748,824255500577259655),(1750,1121530462734844057),(1751,9187573052624927580329),(1752,1085497267669303441),(1754,1094498968627724434),(1755,842272097640358027),(1757,9187573055923462873297),(1759,1085495067035623600),(1760,9335137998015349260457),(1762,8929061902373466005673),(1763,4381530368342877992108297727049862),(1765,8302025743848803926161),(1766,52896887902249042893193350),(1767,1139547611231649980),(1769,563012079788089376),(1770,481918149437308975),(1772,1135035761441341487),(1774,6936818038314068230282),(1775,8966176092743229816966),(1776,5111783784990468904839342868627515),(1778,139104060121269),(1779,517972787932618802),(1780,1139543212715114672),(1784,1085494517279621265),(1785,103916131229862),(1788,16106922065),(1790,65288746582760457151651976),(1791,73450877460084016800678022),(1794,9298240006267967512748),(1795,63227757674522),(1798,130304678666394),(1799,8523413693229625106566),(1801,3288653839),(1804,7674696810111240904840),(1805,136351656149024),(1806,139104395559032),(1807,9187573052623585460403),(1808,62125561430054),(1809,563016481593106492),(1811,1121528812594897041),(1812,1058458625931436205),(1814,76473745663676820716421307),(1815,14832722058),(1817,12214804537),(1818,8929070911222122463402),(1821,1058442131310518414),(1824,1085496717980688557),(1826,824254950418858126),(1827,6899906536868456636566),(1832,9335174031210079502548),(1833,6752183897313234911246),(1835,9335174031209408135340),(1836,131945422250016),(1837,63779392643122),(1839,6936818046012461826194),(1841,62870525914072482363588744),(1843,463901001410535438),(1844,824256599887650966),(1845,111608148451354),(1846,10470252679),(1847,136901614207129),(1848,63227757641750),(1850,63228831522838),(1853,1139543211641364653),(1854,1116992772810154000),(1855,9150404794860983148576),(1856,66524480462880),(1858,133048692392023),(1859,1117024661197414432),(1860,1117024664420007974),(1861,1085481872895901865),(1862,30789479899153),(1863,129758144512209),(1864,126449743486998),(1866,55616380669045303061651592),(1868,56825306493165181198278796),(1870,134702188298408),(1872,12483518599),(1873,1058470169796780170),(1874,648587069777895456),(1875,76471457997153916479946886),(1876,4381495706021261492624337325392006),(1877,66498779112442267255906444),(1878,139101979648157),(1879,842258351462817825),(1880,102258608324634),(1881,1085470876840091821),(1883,1121496924341788841),(1885,1044962122311319761),(1886,73450582433781526690152601),(1888,1062978718367301770),(1890,15704227922),(1892,127008761127081),(1893,824258249557745814),(1896,15704227866),(1898,100615582834826),(1899,623996742166720263963106812087),(1901,6899915548466227757198),(1903,91818884988975),(1907,4868293340527363209823885051658376),(1909,128108541304966),(1910,96218677297201),(1912,1080963975791575094),(1913,9187564043226314383574),(1914,8633913964753821999162),(1915,616566985868164852638689968280),(1916,14027415707),(1917,72846414644858892733243558),(1919,133056611147802),(1921,62870636662092568835793031),(1922,65287897906425678936473735),(1923,1116992771535101984),(1924,1085494517749383337),(1925,1080932637227057211),(1931,9187573055923462799541),(1932,463901001343385614),(1936,8486524694388450672815),(1938,40047740028864757748363023394473894060),(1940,68726725247035),(1941,563016481593196636),(1943,133055269208162),(1944,136343133224992),(1947,1085494515534741673),(1949,66498779342142890883367052),(1950,1058448728514699406),(1951,76473487305652255388516522),(1952,8929282580403937681553),(1953,56826413324833400558870668),(1956,4746598883509989897574609851596936),(1957,131951059861551),(1958,16106528815),(1959,1058456974717698189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087859 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c6b882450755 0x2a436083710e9a 0x80c5eb87790eda 0x152410685af0b72) (w 0x2a62a38055006e 0x1e0c063cd711ce1 0x11b4565863281a3 0x193c097c78301a2)) (q (w 0x1db42a48779120e 0x241c2a480a9159e 0x2adc72b81bf00ea 0x1b6036803700aa) (w 0x1dcc03ac8d3075d 0xf64011827f0153 0x8a408085790b32 0x9ec4268e510156))) (q (q (w 0x1afc59187790eda 0x83410581ff0d76 0xc7c34b833f040a 0x132402a80370a92) (w 0x13f427b85010ace 0x2d0471685788157 0x15243328e511aca 0x1db43df410180aa)) (q (w 0x16bc1018bd70ef2 0x1de46b883048267 0x17c42be41398a92 0x13f409c898309d6) (w 0x2ac27b81010266 0x152402a84c90a02 0x5462b68f2e8273 0x140409984fd1306)))) (q (q (q (w 0x175c5d241538992 0x1db46c282b306c2 0x54c2bd89b501f6 0x1a7432781390d82) (w 0x15401b85490266 0x2ac08085010992 0x2adc0df806d09ee 0x1cca036c055006e)) (q (w 0x16641df8781159a 0x1fc0eb8bab0412 0x3d043248f3d0af6 0x9ec6be40ab8462) (w 0x1dcc02c836d06e2 0x8c10685988203 0x76c08080951a5e 0x17742f8857b18f6))) (q (q (w 0x10ec21e84010bb2 0x24403f80370872 0x15ea099c0550156 0x7645cd820d0b32) (w 0x31ea09cc0031a5e 0x1664080859d12c2 0x15ec2ef85f103b6 0x25402e88a30bb2)) (q (w 0x24409983bf0272 0x17602a80ab006e 0x4f430789b91179 0x31ec0d6843d0296) (w 0x13e41dd80370a92 0xc5c5858b0d1e96 0x8342d8820f1a9e 0x152403680550b3a))))) (q (q (q (q (w 0xdc46be410183b6 0x19ec2b586bf031e 0xf6448183b907d6 0x22099c549006e) (w 0x166410681011a82 0x234a080c05503b6 0x16ec30883f5017a 0x4e62ce8209041e)) (q (w 0xfc05d856707fd 0x234c0cb83ac807f 0xfe22b803e827b 0x362c07a85670945) (w 0xa2c30940f598f6 0x3d607a843d02a7 0x4e409e803f1616 0xdb41b883910d6a))) (q (q (w 0x1c45080570906 0x261c5cd85dd0bbe 0x4cc080857b0bae 0x152403680ab0ee6) (w 0xdc02a81bf00ba 0x3040d5807c8203 0x1c1c39d4139817a 0x32c15981391a12)) (q (w 0x152400e80270fe2 0x234a09ec43d0006 0x82410786110272 0x112c09e85990b3a) (w 0x17642ef8153087a 0x15ec2b681d90816 0x2c2a09ec0031736 0x40409e83b70776)))) (q (q (q (w 0x6fc055877300ba 0x299202ec06d00aa 0x3b7a080c0051cda 0x16c401f859911a6) (w 0x8660cb8d7c827b 0x1ad409e8b0b01ea 0x1c042bd85df0be2 0x57402980591142)) (q (w 0x4cc1b8848314ca 0x17479f83910202 0xdc0df80ab0ee6 0x14e03680550a92) (w 0x128c2b285671b15 0x102c03e85d90d6a 0x1541c880370776 0x33242d8803e81eb))) (q (q (w 0x3d607a88b71616 0xdc06a80e30432 0xdc403680ab0ee6 0x2e6c2bd80550722) (w 0xdc07a413d800e 0x1541c8806d0156 0x35c10c8b9b0af6 0x25409e836f01ca)) (q (w 0x4040998053000e 0x17479f83710722 0xdc0df80ab0ee6 0x14e3c0806d00aa) (w 0x74104843d0271 0x260c6d38c2d02a6 0x1df200ec5490fe6 0x35e3e0805d94ba)))))) (q (q (q (q (q (w 0x70400e805d0f09 0xee43c08bf91c42 0x177c2f885cf0cf6 0x1dcc11a86c10d7e) (w 0x15401b81bf0156 0x7603680530426 0xea418f831702ad 0x1e0471081c10516)) (q (w 0x1dcc00e837106c2 0x15403681bf0156 0x35a00ec0530426 0x38840e08cdb062e) (w 0x8c42e787730f02 0x1afc1b482fb0426 0x22cc5ca838b0bbe 0x15401b801d0376))) (q (q (w 0x126c498401d80da 0x1b0435f8b2f0bbe 0x2174561877c80a7 0x1df2055c7811c36) (w 0x10f40a587291d92 0x151c0cb856b0076 0xdc42be80ab031e 0x1dfc67587790efe)) (q (w 0x3a41b740d78a92 0x35e2a480d70426 0xdbc10980ab19d5 0x2ae1b88eff029a) (w 0x31b422884a113a9 0x63c01b80d70ad6 0x1dfc3bc80ab032e 0x35e02a83910a92)))) (q (q (q (w 0x4041b780590129 0x30c7348213053e 0x10bc07d84090176 0x248c27f81dd0bbe) (w 0x35c264856511fa 0x63c2a381970076 0x15f43bf87790156 0x14c1c8838b037e)) (q (w 0x1b400e803700aa 0x3ec4da40ab8a92 0x81410481411306 0x35e2be803b0186) (w 0x35c072c1970785 0xeec217850710c2 0x159c47e8603076e 0xe2c0df84c90aca))) (q (q (w 0x15402983710722 0x1524036801d006e 0x2b0c06840d78156 0x3d63bc87811c36) (w 0xe04080ce590ee5 0x3d407d81338eda 0x4e62a4818f035a 0x3ec1b8827b0265)) (q (w 0x4cc01d81428267 0xcf4531413381f6 0xec0a1814b01ba 0x37413d80f481bb) (w 0x11444ea84a10266 0x39409c856b18da 0x6fc055836101ae 0x14c1b8838b0722))))) (q (q (q (q (w 0x1b400e854900aa 0x3a41b5401d806e 0x1f1a029c54900aa 0x2ae2e587a91cb6) (w 0x84c55d89471749 0xacc40b8b950156 0x177c2be805500a6 0xdc35f864f0d82)) (q (w 0x65a029c549003a 0x1c42055c54701da 0x35c43be843b1c26 0x101470d83ad128e) (w 0x15f43c1877f0156 0x6fc2a4877906e2 0x154029838b0722 0x1b401b801d1502))) (q (q (w 0x2ac4fc8dc080a7 0x6fc2bd83710722 0x17ac5098a290d82 0xdc00e8a8100a6) (w 0x386a00ec06d00aa 0xa0c68e866b1272 0x6fc0558371075a 0xe44036801d0716)) (q (w 0x39fa029c03700aa 0x116c79287730e62 0xa0c1d58f09063e 0x2ac0298579075a) (w 0x7403685490492 0xe2c0df839106e2 0x222029c055006e 0x6fc02983bb0bee)))) (q (q (q (w 0x402029c0550716 0xb546a1831703a6 0x9d416c836e8113 0x39c62b8009101a) (w 0x39f43b981ad10c6 0x6c45b082971afa 0x7403683ab075a 0x804029839106e2)) (q (w 0x1541c581bf03fa 0xeac6be81b08157 0x14c0448e1a81af 0x741b8838b037e) (w 0x55a044c05500da 0x1e14347831f0e62 0x1e043f3877c81bb 0x15ac26480dd0f0a))) (q (q (w 0x2240c7819718da 0x6fc1c8801d00da 0xeec02980550716 0x22601b86bb0c9e) (w 0x15b42bc81b51aa9 0x177c2f886b5137e 0x742a483bb0112 0x63c0d681788113)) (q (w 0xcf454482010296 0x318473684950232 0x173c25c80df11f6 0x24e41e887f11b1a) (w 0x207a06ec54905aa 0x1e043c280e59ae2 0xeb40558eec81d3 0x37406b87730462))))))) (q (q (q (q (q (q (w 0x14c35a80890c06 0xdc41c8838b037e 0x37602a806d003a 0x20340a48b590c8d) (w 0x218c0738c3704f2 0xa2c3b9803b0462 0x10f43c086130506 0x151c0cb892318f6)) (q (w 0x1ad430180dd031e 0x6fc1c8801d0bbe 0x14c02a80370716 0x34c2a340dd8112) (w 0x2d84491898481a7 0xc7c06f80d912ea 0x24ec055821081db 0xeb414183bd0082))) (q (q (w 0xe2c0df83ab063e 0x3744d380d306e2 0x1541c88089003a 0x1cc45b040ab806e) (w 0x19342bc85b10156 0xef4406800901da 0xe2c0df83ab063e 0x269c069837100da)) (q (w 0xe44044801d01ba 0x1fc2055c03700aa 0x3b65b08b0d05aa 0x5e40a38c47023d) (w 0x3b449180c90082 0xef4055800701f2 0xe2c0df83ab063e 0xdc4029854900da)))) (q (q (q (w 0x7406e89a701a6 0xdc02a83910112 0x10468f8e1a8083 0x269c06983ab063e) (w 0xe4401b80dd0112 0x1b400e837100aa 0xfe01f81788083 0x347c5ef8bff041a)) (q (w 0x1f45b1877301ae 0xfa055c0031cda 0x2546a18a890406 0xf443f88b0d00fa) (w 0x2ac1ee8ae30a92 0x1544125403f8a92 0x3240bc82311e7a 0x268c2bb863d007e))) (q (q (w 0x269c06983bd0082 0x7403680dd0d76 0xe2c0df839106e2 0x2240298055006e) (w 0x355402e8780807f 0x9343f840418f0a 0x1043b9405385aa 0x177c2e285eb0462)) (q (w 0x1b400e803f0d82 0x35e2020c03700aa 0x10402ec3690c7a 0xdc01f86bf00aa) (w 0x129c28b4041803a 0x1dd4202868f0616 0x1dfc3bc87851c66 0xda4159854900fb))))) (q (q (q (q (w 0x1afc327836d029a 0x1b40208037007e 0x112c659406d80aa 0x1b042ef84088113) (w 0x1b41098041006e 0x814637406d807e 0x7540298207195a 0x10403682d50fe2)) (q (w 0xfc35f866d037e 0x7602a8037003a 0x294415982d51759 0xfe01b8055003a) (w 0x15245ba8dcf00f9 0x39ec577864f17d2 0x53452882b3156a 0xdc1c786c11c1a))) (q (q (w 0x7601f8055003a 0xde3c284d70e99 0x1ffa01fc3410e4d 0x391a020c25b04a2) (w 0x18a455440539ac2 0x104c20c85c680ab 0x3234213892080db 0x373c464883a80fb)) (q (w 0xf2c44640ab822e 0x11cc2358ceb009a 0x105c21d806d07c2 0x101464c8a2d0ade) (w 0x1a44254830c80db 0x35e5b7851081a7 0x3762b5843d0c29 0x1cda076c44b0fe9)))) (q (q (q (w 0x1e0207ac73f1cce 0x4345fd80f501da 0x16b42a481490ef2 0x3e665c88d307fa) (w 0x16740c78b7d01b9 0x3b407a40dd8a02 0x15241a0877917f6 0x140406e85ad01f2)) (q (w 0x234c65c8197031e 0x255c1de40dd8f02 0xbc2e640f5971a 0x40666a827e81f3) (w 0x3dc08bc2fd0311 0x3d2208cc00700ce 0x224c10e41339abe 0x1cfc6f387408273))) (q (q (w 0x51e6f3877e827b 0x83468341538efa 0x1e020bcc31b063a 0x15720d6c337114e) (w 0x1466141b18992 0x38c06f8c84836b 0x75616a890b1b6a 0x77c111829d04f1)) (q (w 0x8ac3808ec083bb 0x224a100c5ef0fc6 0x2941d54207881e 0x8660dd88d88423) (w 0x175a10ec5250e09 0x287c3c042299afe 0x2f0c3c042458f0e 0x16d459086a08493)))))) (q (q (q (q (q (w 0x1c5432b81748497 0x101c20286cb1226 0x9361658db482eb 0x28b210bc2171899) (w 0xb7a139c52308d2 0x7ac49482f517ae 0x7ae098896f0d3e 0x157428d84430e09)) (q (w 0x9ee57d84df0ab2 0xa361438333075d 0x1fe2149c17f0295 0x1a7214bc025003e) (w 0xad61188c331262 0xb060dc820308c9 0x22a216cc50b0869 0x16ac67c42df8a32))) (q (q (w 0xb8e15085971e6e 0xeaa172c2ef02c1 0x199c63642e78d0a 0x2408488dc85d3) (w 0x59c44d423b8476 0x16ac0df416782d2 0x2ac231884882d3 0xde45118ab28157)) (q (w 0xc162b7855485fb 0x22e4183c50d0c6d 0xc4e32882bd1136 0x1bca1a4cc2f0f05) (w 0x155a1abc51b0a3a 0x7344cf42d985b2 0x1b8c219843b080a 0x110c21f85530de6)))) (q (q (q (w 0xf1c234846d05b2 0x1d0c0428170839b 0x5c63268782810b 0xb66233856d0c62) (w 0x16fa1b0c5771a91 0x119c25743638aee 0xdd654d8b3a86df 0x171c51686a50c65)) (q (w 0x443c1437b880a 0xe2e21183ae8703 0xe3e58a8f17037d 0xedc1dc8c5f0191) (w 0x1abc6aa864f11d2 0x1e1c1c285271a22 0x14043b08781003a 0x32634381970a8e))) (q (q (w 0x1a421cbc93d1d75 0xe9e2228615074e 0xe1453b85a109a6 0x1e1400e87870a4e) (w 0x15243bc87610f02 0xe9a064c0c90d0e 0x179c6ce43a78b42 0x2c3c1d48331066a)) (q (w 0x163458043318e0a 0x55c15181d51512 0x36c430f8777063e 0x177c0508c1d08de) (w 0x149c2a4845b0d62 0x1d8400e8787070a 0x2860cb86870192 0x28418f85011a2d))))) (q (q (q (q (w 0x1e1c293838508de 0x3242a38761003a 0x36ec70d40a18d0e 0x188c3218d8d0af2) (w 0x1abc3c085df0c9e 0xa0c23387890d62 0x30741d68a2d0eee 0x1e1c3bf83850a4e)) (q (w 0x32600e80a10ec2 0x1674173869d0f09 0x1b8c32785750b06 0xeac18f817b0d5e) (w 0xe14293877d1ae2 0x1d843bc878707a6 0x7400880a10c52 0x9f2173c0c90b8a))) (q (q (w 0x228c3f989a30c32 0x241dc83bb0466 0x26b417a82d1137e 0x377c66381d70aee) (w 0xf3456241d78022 0x39040b443b38aee 0x462bb80110e16 0x145c50d84050f89)) (q (w 0x128c34d84670b3a 0x10f40b98c6d0cce 0x5a60a6845b0ac2 0x5a45cf8b6704c1) (w 0x5a603885610a02 0x116c09682e911d1 0x184755412d88ae 0x1144205805718da)))) (q (q (q (w 0x1140b4877282e7 0x50c12a825d116a 0x3374079878f0166 0x241c08f81bf0192) (w 0x152433381f5081e 0x742b485650ac2 0x5a61dc80070006 0x1e043bf8a550f0d)) (q (w 0xf2e00e843d076b 0xec6d68675037d 0x9f4112887d1cde 0x116c2b483cb0ee6) (w 0x19d46d643cd98da 0x116c1e543d18686 0xf4e1e88d950ee6 0xf341e5808b0ee5))) (q (q (w 0xf3622d8c6d07a6 0x10f42a488e70ef1 0x22d4128818c87c3 0xd0408f43e384fa) (w 0x333c0a1814b003e 0xf8c0df43fb8aa2 0xf8e07983fb0b66 0x15242be8a2107c1)) (q (w 0x3221feca330772 0x15241fe89ff07c6 0x70c1e88561087a 0xf8e2b485651466) (w 0xff65fd81930ef1 0x20742f78773131e 0x10f42a483e3037e 0x159451981c307a2)))))))) (q (q (q (q (q (q (q (w 0x100e747858487c7 0x101e21e85490af6 0xc1ec81e70b31 0x28842be870d0816) (w 0x186c3b982a9080e 0x6fa204c5490c3a 0x12841fd84091722 0x222c413869b0cce)) (q (w 0x28cc0e183e30c3a 0x15241dc83bb07a2 0x1dd20e1c5650ad2 0x22bc1be81c10612) (w 0x3aec3268bbf0566 0x1dda1f1c43d0a92 0xda41fdc787101e 0xf8e00e83e30c7a))) (q (q (w 0x31841f18ef90e19 0x95c12a8b9f0312 0xc7c1a2888b037e 0x1a8434d81f505ce) (w 0x158400e882711c2 0x70c14185650ad2 0xb6c1be819287c7 0x1de44df86470b1a)) (q (w 0xfea1becc610a92 0x102600e837d1576 0x1406d80d51849 0x15a42b2843d0812) (w 0x110206ac3f50b7e 0x3540c4836d032e 0x1a5444582b104aa 0xa0c2b485610686)))) (q (q (q (w 0xfd423084290412 0x3560e188f507c6 0x1ebc5df858d05d5 0x78c5f0828081b7) (w 0x36c1b4871f0c7a 0xb9c5cf818918c2 0x222c33e82550e1a 0x7415682190562)) (q (w 0x8242df85690ac2 0xfd42308429083a 0xf8c0e188f51b5a 0x36c18f80d481b7) (w 0x19f431e8d9881ab 0xab410c83d91a9a 0x35420783410e4e 0xf8c10483f50b7e))) (q (q (w 0x70c2a4801d11ea 0x36e31e89f281ab 0x36c32683150b35 0xf6408d810918c2) (w 0x15a42b285490e4e 0x18f420140db87ea 0x264475b83170ee6 0x152433e80db0b7e)) (q (w 0x3540e1843d003a 0x11842138341081e 0x3aa206dc82707ea 0x6ec17a83011376) (w 0x46c47a80da8237 0x209c207834107ea 0x36e0e185650ad2 0x47c63783fd0ee5))))) (q (q (q (q (w 0x83c0a5814901d6 0x7456b85bf05ce 0x34c42b480d5087a 0x36c2b286a111ea) (w 0x1dca08dc1c30a92 0x742ce8c6f12d6 0x8667a58772841f 0x35410781490036)) (q (w 0x1a8447a859d0ad2 0x371a00dc1c30aca 0xb9c525801b008a 0x118420e84270ad2) (w 0x70c2a480db11ea 0x159408d8b2b1a62 0x51465f814a8037 0x2cac00d867d0602))) (q (q (w 0x746d68d310236 0x6e0e185690aca 0xc7c3b980dd00e9 0x78c678857c808b) (w 0x3540df804518c6 0x23d400d83450686 0x70c00e856511c2 0x89410f8c9a808b)) (q (w 0xaf4111877680eb 0x9f40e08ef10612 0x6fc03a808f04fe 0x109c02282190f06) (w 0x23842ce88f508c2 0x159421e801d07e6 0xc7c06d80d50386 0x11600d83450686)))) (q (q (q (w 0x1dcc1be855104fd 0x1a544df858d1e96 0x277c21e85490b3a 0x1de403f819280eb) (w 0x2e7c49640dd8a92 0x37413e88b50237 0xedc21483d90b32 0xb9c2b48561087a)) (q (w 0x46a107c549037e 0x37413e88b504a2 0x10f410783bd122a 0x6fc17385690ac2) (w 0x166448a83d881bb 0x3762a480dd03ce 0x9fc3b98bfb0871 0x46e2cc83bf0046))) (q (q (w 0x78c3b98bfb0325 0x6fc03a80dd0236 0x3540e1843d008a 0xd0c2a480db0ef2) (w 0x2efa022c01b068a 0x247c002822318c2 0x22bc5fd8773127e 0x21203ac5490af2)) (q (w 0x1dcc5fd841f01da 0x1de403a848f010b 0x10f40df88f50a92 0xfcc47a8ad680eb) (w 0xd0c1a2804500ea 0x70c06a80db0036 0x7b200dc565003a 0x1fc457404581f2)))))) (q (q (q (q (q (w 0x1d62a4848f04fe 0x1fc46b8035115d 0x10d206ac43d0a92 0xd420080db9ae2) (w 0x1d43b940dd887a 0x11406e83b507a6 0x15ec2b4843d068a 0x2b5c47484a107a2)) (q (w 0x6c22d856508ae 0x1162a48779003a 0x1a840a5803b0b7d 0x1d41a0804480eb) (w 0x7456b88e90942 0x115c22d85690aca 0x15b474240458036 0x1a5406ecebb00eb))) (q (q (w 0x15243bc80450c9e 0x1dcc50d878081db 0x3bd43d340f98b3a 0x2943c0806f0c1e) (w 0x3e471d827d0426 0x50c3c780b5014e 0x38c06f81bf184e 0x128c2ce848305ba)) (q (w 0x10f400e80ed0d36 0x6c22d85690ac2 0xd0c2b280451656 0x22037c5490682) (w 0xf4c1e5877318c6 0x1bc077857d079a 0x114422d8045077a 0x3692053c01b08ae)))) (q (q (q (w 0x3a3c6688bf704b2 0x114422b8549006a 0x2b6407c40b5837e 0x29c0df80b50b1a) (w 0xef403784a10d36 0x10f42a483410686 0x6c22d845108ae 0x1162b280451656)) (q (w 0x3a3c2ef860f0f01 0x116c21e854902a2 0x36b4350859d0c9e 0x2bcc00d80450aca) (w 0x6c22d843d003a 0x159402286a10b3a 0x6c1748dac808b 0x5a40b1406f808a))) (q (q (w 0x63423d838d0f5e 0x199c07984a3030a 0x5cc038812d18da 0x1bc1a281bf05ce) (w 0x158400d804503ea 0xd1c00dc5650ad2 0x1dca022c565120e 0x9543908833076a)) (q (w 0x1be2b2843d003a 0xa0c053c6150f01 0x6243d7816300d2 0x158421e806f173e) (w 0x115c474801b0ad2 0x159434d859d08b6 0x632037c2e700e2 0x1bc1c68d8d092a))))) (q (q (q (q (w 0x6fc02282e700e2 0x15a42b08667120e 0x11a022cc6d0aca 0x199c48388e906c2) (w 0x15c1de800300c6 0x1140968cd111ae 0x7422d845708a2 0x11600d85650ad2)) (q (w 0x9840c4822d02c5 0x1ac4e2406f973e 0xb9c574806f04a2 0x18742f783470092) (w 0x6c2b485611466 0x241c0df869b008a 0x23d41b140498aca 0x241c1fa8049137e))) (q (q (w 0x1262b285490d36 0x95c66880610311 0x1be2b485610e1a 0x3344030806b0311) (w 0x28ac1288f4e80c3 0x15a42b082e700c2 0x1dcc5fd843680c3 0x9742008cd11036)) (q (w 0x10f4030825510ea 0x1ae1c682e680c3 0x18202ec22b00ba 0x3da030c6670036) (w 0x10a46b6807b000e 0x1fe4042407b9456 0x81421e85511892 0x15243bc81ff1862)))) (q (q (q (w 0x176447a8876810b 0x746688bb106ca 0x232a05ac5690ac2 0x7411a815b1892) (w 0x21407b80b481bf 0x6c03d839901be 0x15a4173801d0ac2 0x11403081bf040a)) (q (w 0x21602486670d2a 0x21041098bf90ee5 0x21422784270bb2 0x1ec1cc80df19a2) (w 0x1840df820505ce 0x7402486670d2a 0x11400d85690ac2 0x9fc2de81848093))) (q (q (w 0x15a403d823906ca 0x46c60040618ac2 0x30dc0488dff0a92 0x82c0ff843d00c2) (w 0x24c102820d05ce 0x18621483b70a92 0x184003815b132d 0xb9c2b485610852)) (q (w 0x1fc5fd86b880c3 0x1842308915115e 0x241c567887f0cce 0x6fc10681ff040a) (w 0x6c2b2843d0a92 0x18600e8049008a 0x15e46dd8a331455 0xb9c1a381d50082))))))) (q (q (q (q (q (q (w 0x6c2b485610a92 0x1ac0dc8049008a 0xdc4758404180c2 0x12543c780b3029a) (w 0x274432182b305ae 0x28cc33389ff0af2 0x12402285690ac2 0xd1c1738041003a)) (q (w 0x922024c01b0372 0x1e1c3998777033a 0x6c02488f50e9a 0x126020801d008a) (w 0xb9c1cc866700f5 0x10402481bf120e 0x15a42b0801d008a 0x3262020c01b0aca))) (q (q (w 0x2d6c3bf877317f6 0x1162a4843d1d1e 0x15f42fa822701f1 0x109c20e81bf008a) (w 0x23d4474834708c2 0x10f4470867d041a 0x741f9801b0aca 0x263c1f040458082)) (q (w 0x26244ad861d0093 0x28cc02085650d36 0x32a43b94061808a 0x10f406a88af178e) (w 0x1042bd81b90a92 0x1ec2f78e8e80f7 0x1a5406e80410af6 0x1de402080610c9e)))) (q (q (q (w 0x1860228a330a92 0x35b40c8801d0421 0xe640df89070942 0x158402283bb00c2) (w 0xc7c00d85650ad2 0x314c63e4045803a 0x3bdc1eb802b0012 0x1de4483864f00ea)) (q (w 0x342030c5490126 0x18400283d90b32 0x28cc62c8cb10122 0x2b3c47087790eda) (w 0x8340ff82050416 0x6c2b285490372 0x11400e804107e6 0x3aec100857c80c3))) (q (q (w 0x309c55f88ed1612 0x141698c0507b2 0x113c00e83f30a92 0x32342f7857c80f7) (w 0x39042c240859442 0x28aa042c0850af6 0x10a424980b5871a 0x15a42b08a3308c2)) (q (w 0x37600e83f30036 0x1a6c02d84a11815 0x95430e836d06d2 0x21447a888b04ae) (w 0x15243b980dd00f6 0x15942b48561087a 0x23a03dc01d07e6 0xa745c882791aba))))) (q (q (q (q (w 0x369a042c22303ba 0x38a40f088530afa 0x28cc2308ad7083a 0x15942a48223010a) (w 0x6fc03d801d07e6 0x6c0228061068e 0x1a2022c041063e 0x3aea030ccd111ae)) (q (w 0x152406a883301f2 0x116c0dc8347087a 0x124a034c24f04aa 0x204c00c8a93071a) (w 0x11c05c88b5000a 0x7412d825500d2 0x6e41a3831f0ad2 0x3732034c45b0afa))) (q (q (w 0xda46ec407b9b52 0xc4405c8af904a2 0x15a403d87731026 0xd9c7504085803a) (w 0x9840238019063a 0x15840388af90312 0x21424981b90ad2 0x17fc18f856900f6)) (q (w 0x11e22d8451003a 0x239a03dc01d0925 0x1ec111877916b6 0x23a203dc57d0a92) (w 0xd9c250800912ee 0x2e7c0c4818d0f5e 0x2fbc130807b1456 0x158421e80470146)))) (q (q (q (w 0xd1c18f85650ad2 0x11442ff857d0372 0xfcc022806908b6 0x11e00d8041003a) (w 0x128434d859d014d 0x158421e8a2b031a 0x124c00d85690aca 0x11c14180af0536)) (q (w 0x1041f9831f00d2 0x6c022845b003a 0x9540378492808f 0x116c00d801d0536) (w 0x1be18f849280d3 0xacc31c860f0f55 0x167413083690bbe 0x12840b1869b0456))) (q (q (w 0x2e7c0c4818d144e 0x742a4806f00e2 0x116c3c18561087a 0xd4636856d10ea) (w 0xc7c020806900c2 0x6e402385690036 0x20ca037c0450aca 0xd42bd806f044e)) (q (w 0xd1c023806900c2 0xc7c00d85690372 0x4ba022c0450082 0x2b3c32787790eda) (w 0x1140df820d120e 0x6c2b285490082 0x38c01580088083 0x162c03380a3015a)))))) (q (q (q (q (q (w 0x191c0c681870b1a 0x15a42b082e70c8a 0x61c1f28786808b 0x31b4251848301c6) (w 0x7422d88e9008a 0xbbc18f85690ac2 0xcec04982f705f2 0x1a6c1fa801b0a92)) (q (w 0x1162b2804105f6 0x10f43c084230c29 0x10417d869b0b3a 0x1dca023c0450aca) (w 0x120c2038005127e 0x18746b684a305ce 0x113c4c4895b11ea 0xcec34d8045008e))) (q (q (w 0x6f417d82f905ee 0x15842a480410376 0x122020c5690aca 0x4c434f88f50cce) (w 0x1594350861d0c2e 0x3dc05940458082 0x177c74740478732 0x3a3c5ce87868093)) (q (w 0x167421e860f0bbe 0x1142b280410d42 0x1d40228781003a 0x1a7c32785490ef2) (w 0x28aa030c5650082 0x1182034c25704aa 0x1fda037c07700e2 0x9f42c6848718da)))) (q (q (q (w 0x2d412780f904f2 0x6fc034806f1456 0x158421e801d0b7e 0x34c4350801b0ad2) (w 0x1a7c3338669008a 0x18417385650082 0x6e443b81c68037 0x1a8400d85af003a)) (q (w 0x1de402285650082 0x307c072401b8a92 0x1063c087850846 0x23d42b68779087a) (w 0x6c00e867f137e 0x10a46b640458a92 0x18617c82f7031a 0x51203ac01d08bd))) (q (q (w 0x330407883f7197e 0x6743a640778376 0x21603b807b8e66 0x11447a806100ea) (w 0xb9c2b485650ac2 0x26fc2b68040808b 0x1140de867f11ea 0x15243bc801b087a)) (q (w 0x1243564041803a 0x23541bc856d0efe 0x1ddc3c084230c66 0x10f423688930f0e) (w 0x6c3c1801d0ef2 0x10602088f50a92 0x1e0407285551aa9 0x712022c7850f0e))))) (q (q (q (q (w 0x313c3be8ca9077e 0x3a3c3bf885d1932 0x15b41bc86ad0bbe 0x224c5e98e850eea) (w 0x6c3c3843d0c52 0x1840424049803a 0xa0c14e8c79144a 0x35c4287843480c3)) (q (w 0x177c0f0835d1e52 0x9f4080827f0426 0x15942b0837900c2 0x1e1c60e87610ad2) (w 0x64c654877300fe 0x6c3bb80490f06 0x28cc2a48779087a 0x2aca030c01d0082))) (q (q (w 0x1840ab83790132 0x10f402487830326 0x1e1c0208a330ef2 0x6c3bb8733003a) (w 0x2c9418e40418a92 0x2052024c2430286 0x36a030c1bd10ea 0x149c00040759aaa)) (q (w 0x381c28880830102 0x11b431b82bf086e 0x10f403a87831126 0x743c3801b06a2) (w 0x3c643be40018b8a 0x1dcc1098ebb1952 0x31742ee8e050c2e 0x224c742856d1d1e)))) (q (q (q (w 0x15243bc878300c2 0x1863ba801d0036 0x2e2c62e856d0089 0x2ff403f8bfb0ee6) (w 0x10040308d550efa 0x10421e85c50002 0x1ccc00d85490ef2 0x3aea000c775003a)) (q (w 0x9142aa859d0ada 0x1e1c21e85490f02 0x7040694061803a 0x1de475d859b0b3a) (w 0x1c7a03ac3bf0a92 0xb9c2cc852903c6 0x213c03a857d171e 0x2fec3b9806102ae))) (q (q (w 0x1df41df843700fe 0x1dfc00a8729189e 0x10f43c287750002 0x6c2a487790082) (w 0x241fb8a188003 0x61c0c6815900de 0x1cd41204061871a 0x30841b4831d0ee6)) (q (w 0x3ac0048453021a 0x15a42b2856100c2 0x10466e838d0002 0x61c071848280c3) (w 0x23ea037c0f31342 0x424004882f13ae 0x23d40798049021a 0x15a42b2856108aa))))))))) (q (q (q (q (q (q (q (q (w 0x402082d505ce 0x23c46308d8c8093 0x746428af10212 0x2d746308ed680eb) (w 0x28cc03a815902b6 0x6c00e82e70092 0x171a024c0010082 0xeac202856d0d4e)) (q (w 0x1d66aa81d50d1e 0x1d4746832d0af1 0x135c472878303aa 0x1e143a6819b00f6) (w 0x1de400e87330f0e 0x217436440758a92 0xdfc3b982910d1a 0xd3426981ef051e))) (q (q (w 0x1e0c48783af0756 0xeb414487728103 0x397c068837103c2 0xc64436831701f6) (w 0x3a143c38081063e 0x1de423686370566 0x20600e87830a92 0x3ec6db8d5101a1)) (q (w 0x26ec18c893b00ee 0x3a142b685690aca 0x1de423686370566 0x1e0c4498081032e) (w 0x152403a8049003a 0x10400d87850e66 0x18203bc001087a 0x14a40df806f11ea)))) (q (q (q (w 0x1dc19c833d0cf2 0x224c2368081032e 0x1de403a80490f06 0x10400087850e66) (w 0x158421e8549003a 0x600d85690aca 0xc7c19e83970271 0x224c742856d0f02)) (q (w 0x422d801b0f06 0x1062a48779003a 0xf6407d87f301a1 0x115c02089bb0632) (w 0x15b43c386c50566 0x6c3c188931d0a 0x1de400e800108b6 0x91c4f140418a92))) (q (q (w 0x1ab4309860f0a4a 0x1dd415b8b711e56 0x224c3628a3f0082 0x1e1c3c2843d0f06) (w 0x31b424287810ef2 0x152400d800108b6 0x3a3c5ce4041803a 0x1e1c000845b0bbe)) (q (w 0x66c4714049803a 0x1e0c02088930e9a 0x152400d87790f0a 0x3aec7444041803a) (w 0x184c3078e130b3a 0x1140c9856d0092 0x15243bc87810082 0x116c00d843d003a))))) (q (q (q (q (w 0x194431940018002 0x1794355401b88da 0x19bc48b40418a4a 0xc840be4045948e) (w 0x1e0a024c1f7057a 0x15dc09b4061908a 0x13844588a0e80df 0x1de4b4878480eb)) (q (w 0x1e0a040c2cb0f05 0xb443c14083859e 0x23e3348782810b 0x1e0a049c6430f05) (w 0x15dc3c140998c8e 0x29e314857c8147 0x1202057c63d0f05 0x11dc3c140b58c52))) (q (q (w 0x34e23d878281a3 0x1e0a06ac47d0f05 0x199c3c140db85aa 0x37e16b878281bb) (w 0x15ea072c8370f05 0x18a447040ed8c52 0x3de47c878281df 0x1e0a07cc9950f05)) (q (w 0x27fc3c14101948e 0x46e3f187828213 0x2a9a096c5450f05 0x292c3c1412f8c52) (w 0x5464df87828297 0x1e0a0adcae70f05 0x2e143c1416996aa 0x5f63148a9282e7)))) (q (q (q (w 0x1e0a0c6c9bd0f05 0x18a443941919416 0x6763148aa4832f 0x1e0a0e1c62913cd) (w 0x2f043c141c59846 0x79e4c08782838f 0x1e0a0f6cd1f0f05 0x1ffc3c141ef9272)) (q (w 0x83e54487828403 0x1e0a108ccff0f05 0x2efc3c1421995ea 0x8964be8782843f) (w 0x1e0a113cdb50f05 0x36bc3c1422d96d6 0x90e3148aba8483 0x2f9a122cebd0f05))) (q (q (w 0x18a45f842498c52 0xa3e3148dc484a3 0x1e0a156ccd70f05 0x1c7c3c1400b8016) (w 0xb2e65687828563 0x1e0a167ca8b0f05 0x23ec3c142d19c3e 0xb563148afc85a7)) (q (w 0x1e0a16bc6291c69 0x27243c142dd8e16 0x47608e878285d3 0x1e0a175cd770f05) (w 0x18a477f42f99a56 0xc5666f87828603 0x2e92196c9df0f05 0x2ffc3c143438c52)))))) (q (q (q (q (q (w 0xd3658d8782868f 0x1e0a1a8c75f0f05 0x4dc3c1419f833e 0x64e0c98782826f) (w 0x1e0a126c24d0f05 0x18a40da40f581ea 0x7ae31481ea836b 0x1e0a1b0c6291869)) (q (w 0x11743c141d583aa 0x2ae055878286c7 0x1e0a1b2cb430f05 0x7d43c1437d871e) (w 0x286050878283eb 0x1e0a064c0c90f05 0xecc3c141d783ae 0x460088782871f))) (q (q (w 0x1e0a173c2e70f05 0x1743c1406b80d6 0x116022878280bb 0x2202037c06f0f05) (w 0x3bac6df43978372 0x6221d9c4c707b6 0x31ea0b1cb9f02c6 0xa4c2b543b58002)) (q (w 0x5fc6e542939246 0x2b462043cb81e6 0x2b601e8b7d00e6 0x30403982050525) (w 0x50a149c03b0176 0x50e03989230796 0x2620fac50103e9 0x119c04943cb8566)))) (q (q (q (w 0x16b40768a78879b 0x2a3a0cec19d00aa 0x88c48f43d1948a 0x74418443d38372) (w 0x3ec59841d18616 0x330474a87790992 0x63c6f28365026a 0x2621b2c393007a)) (q (w 0x3b14233846d010a 0x14641b285eb0d66 0x28dc01e81e90ef2 0x14f44a0818f1972) (w 0xa9403880c286cb 0x6fc1538e8a854b 0x123401e8365054a 0x63c65c8941146e))) (q (q (w 0x2a0a1b2c6870a76 0x9c08f830d079e 0x379407d861907fe 0x1c9433081fa823f) (w 0x73437086ff0e36 0x3b1421f846d08d2 0x28f43b982e1099e 0x1dec30486a30546)) (q (w 0x299c2648cb907be 0x7364a084f30ef2 0x1df43598ae502a1 0x7346f886270af2) (w 0x299c27983f90ef2 0xa9470e85190992 0x14f41de8941007a 0x1a1c65c853b091a))))) (q (q (q (q (w 0x3c1404a41cd831e 0x3040bf806718d6 0x55c08f417f8186 0x37f424c8cc10eea) (w 0x5fc1518a3d0ee6 0xf4152812b039a 0x63c65c8941091a 0x14ec29e83bd06ca)) (q (w 0x74343411f8d0e 0x36606c817082ff 0x2fb20e6c64f0795 0xa0c02f41fb8ada) (w 0x3c0c49b80be86cb 0x6fa1ebc2a30797 0x2ee418443db995e 0x22e41af83a30426))) (q (q (w 0x359c1ac43a3857a 0x29a1f0c2bd17b2 0x8147648bab0462 0xad615a80a687c7) (w 0xb8e17180a70b2d 0x9fc11880a71b4d 0xbec0df423184f2 0x2884779805487e7)) (q (w 0xee42d680ee87eb 0xfe6293872c87ef 0x27c21fec59d0c29 0x2941d641a7834e) (w 0x2e05a800a8803 0x14aa05ac3970c09 0x1e241d583ad0916 0x27641d543978bc2)))) (q (q (q (w 0xa1e14383a10e0a 0x10a1d0c5291831 0xc0410c4043829a 0x10e0a680150086) (w 0x6f419d8d2117ad 0x2acc0248a248807 0xdc4369440786f2 0xca41d78e810506)) (q (w 0x10260b981508653 0xb6a191c4030645 0xb6e17a8e9d00ba 0x5a420580111299) (w 0xb6c0a883b90776 0x80c0518381044e 0xd240f181e50236 0x89a0b4c003000a))) (q (q (w 0x5a40c6854905b6 0x1408d82030146 0x75a0b4c34903ca 0x28c10f822705a2) (w 0x233436e838e831b 0x6fc138808500de 0x63400383511736 0xe04000801d05d2)) (q (w 0x46c10180a31792 0x62a037c1690692 0x267406f82ad01b2 0x38bc2e880090dea) (w 0x7544a68b9b0816 0x30f479d40d98702 0x6a4671418d98c2 0x19fa0ebc1890316))))))) (q (q (q (q (q (q (w 0x75c0968b7d0b5a 0x303c114818d0126 0xd40df805700c6 0x36400388a1049a) (w 0x28c1c0801d05ce 0x7840b4811b0406 0x40201ac34900de 0xc4474e80cf0be6)) (q (w 0xef452d806103b6 0xf4202bc0a3130e 0x74080897906fa 0x89c23f8057043e) (w 0xf3c2058151000e 0x8b41de83eb07de 0xd4051898701ea 0x1f5c0c582e680af))) (q (q (w 0xb4424a81ef19a6 0x374055822901a6 0x3d40308109069a 0x15c09688cd130e) (w 0x170c0f3406f8146 0x25fa055c6070372 0xd44c3822d01a2 0x33e05180570772)) (q (w 0x303c4a2838107b1 0xee401a898700c2 0x33c02280a300ae 0xe04055404580de) (w 0xee44c38061008a 0x7403780a300ae 0x15e25b8712808b 0x4042a4869303cd)))) (q (q (q (w 0xd405180570126 0x1a546524057803a 0x5c40028029004e 0x1c4c1ec81e700ba) (w 0x25e42a481bf02a2 0x15c01a80a3026e 0xf5406a800880af 0xedc02b81010e26)) (q (w 0x7401a80a31346 0x186022814b00c6 0x28c03083bb1345 0x4413f894c80c3) (w 0xc5f080290c32 0xd41c083d903ce 0x741dd81910772 0x28c02280610ba2))) (q (q (w 0x4041c087128023 0x4400e803500ae 0x89c0ea895e8053 0x7f41388e9d151e) (w 0xf3c0c88c4902a2 0x28c1db8a5b07de 0x94c2e8801d006a 0xa4008804500c2)) (q (w 0xa62d68a1c8023 0xc2c598864f1529 0x95415540358c6e 0xe042a54045926a) (w 0x2e403d83aa80af 0xc7c19e82050416 0x20bc1a381ed037e 0x5bc0bb8389071a))))) (q (q (q (q (w 0x9da030c20106e2 0x41c1d940638536 0x24e3da874c80df 0x14643a6807712c5) (w 0x45cb824a8147 0x16e45be40ab8b6a 0xb9c28086a10ad6 0x33e00080b9868a)) (q (w 0x2f5c3ba83270751 0x1cc51583710732 0xa0c03d81b909d6 0x13dc2af820503fa) (w 0x740c781bb11d6 0x19c04a40d18e9a 0xffc06080c30046 0x14dc5be89010b72))) (q (q (w 0x4483856b01ba 0x16408c8d3e81a7 0x30c05f8031012a 0x157c27b84eb00e6) (w 0xb9c03d80d101a6 0xc64a0818f0002 0x2c6475b876d1d21 0x1ec14f80e71206)) (q (w 0xc41c087790992 0x28c4158802c80b3 0x30c1ee81810482 0x39c48085b907fe) (w 0x23ac03d853716fa 0xe0400082e70ad6 0x241c06e81bb031e 0xc601880591282)))) (q (q (q (w 0x63c1c080cf0a95 0x6a405c40318062 0x16602b800105ce 0x25607d831b0ed9) (w 0x16742dc8b7d0161 0x2c617380010d42 0xacc0b884670441 0xcfc3b687750616)) (q (w 0x2e61c08579063e 0x1fc406f81d5008d 0x6ec1c080fb0eda 0x11e173801d0372) (w 0x5cc2b3855f1d22 0x1de405c80b10992 0x2e61c080590af2 0xcfc0ed8ae10b31))) (q (q (w 0x15b45d340cf8b5e 0x32c40588a9f01a3 0x2c61c085af003a 0x2e405880d11d91) (w 0x1652058c01d1962 0x7f400e80b901a2 0x28aa05cc0b10412 0x2e467682e717e6)) (q (w 0x1a842b3855f09ee 0x2c414182050412 0x7402c80310376 0x3a443bc40b18002) (w 0x82404a86a10992 0xe0402c81fd040a 0x2a205cc0b10022 0xf74011827f0182)))))) (q (q (q (q (q (w 0xc7c0ff820b07fe 0x15ac5be85b90d42 0x3a42054c0010496 0x11a054c0a90992) (w 0x1a742af84f7015e 0xcfc04a820301ca 0x2a407d876d1b0a 0x2e417380590372)) (q (w 0xe0401880b10022 0x1662ce80b6808f 0x164350831f0715 0x11c2b381ab0496) (w 0x1de401882e70002 0xe042a580318702 0x1661c08408808f 0x1b3a04ac3271565))) (q (q (w 0x188a054c27b051a 0x2be14e8b9118e2 0x10ec04d809d075d 0x223204ec405189e) (w 0x144428b804b082a 0x134c26589130876 0x14a4165404b88da 0x316c45081968163)) (q (w 0x2e61018bd6816f 0x15aa068c33f159e 0x8ac12140d38352 0x7dc06640d5871a) (w 0x1f12066c3ad0756 0x50a06cc773100a 0x56475340ad815a 0x5ea06ec007000a)))) (q (q (q (w 0x18416940e58d86 0x1a3c0e6830a80c3 0x4061c082dc81eb 0xb2005c00b1879) (w 0x6f4034402d8376 0x3560de80d480d3 0x912084cd9518cd 0x57c2bc41198702)) (q (w 0x4b60f2817c8237 0x1ccc3bb8be30f0d 0x1d820a1c773026f 0x2e4a0a5c78719b2) (w 0x3e419d815992ea 0x3643d0415f82b6 0xde46cf87a481b3 0x3643c381698752))) (q (q (w 0xc7c09f808d0506 0x2d243a3408d80fe 0x1e0454387870e72 0x15ac1ef8519011a) (w 0x400e88470b86 0x6a401185990b3a 0x6e418e82ef069e 0x840be82e71a5e)) (q (w 0x3bea046c005003e 0x2341528091053a 0x5c000834f0352 0xb9c697831d05de) (w 0x1400f802102fa 0x112c399408d8372 0x33ac109806481b3 0x63c0d580910efe))))) (q (q (q (q (w 0x1a642d68b7d0ad6 0x15b42bc8599011a 0x34bc18f80230002 0x7c010817d05ce) (w 0x1ec1c54065800a 0x6ac70c8bea811b 0x3bec046416f80e2 0x24403d83af0506)) (q (w 0x1e02046c00102de 0x204418a40d981b2 0x386474c8189093e 0x364457417180e2) (w 0x5c404883e9176e 0x166c04681a90682 0x742a4800100ca 0x5c011807f1d42))) (q (q (w 0x34bc18e82ef063e 0x7c010817d05ce 0x3640c94065800a 0x38bc386408d8ef2) (w 0x1c409f8e190312 0x3660d480010006 0x246048881d0119 0x3a842a4834f01b2)) (q (w 0xc74177801700fe 0x1940dc82e71a5e 0x1400f802102fa 0xd040b7809081b3) (w 0x1524000806501b2 0xbbc00b807f1d42 0x5f41738d2f063a 0x5e002801f0042)))) (q (q (q (w 0x9ac2cf81691871 0x176414587850efa 0x2fac0398cd30816 0x39c0d58773046e) (w 0x16643128781011a 0x81410689510062 0xb9c00b81bf0732 0xc740be831f05de)) (q (w 0x84011801f1a5e 0x4002800300fe 0x5e2a48ea1003a 0x1e143be8037114d) (w 0x2ea011c7810ef2 0x1dca032c1ab015a 0xfec141828b1b52 0x7400b831f0f02))) (q (q (w 0x43410a831a811b 0x66c01140918a92 0x8e04685490122 0x225c2b6801b0021) (w 0x2362a48779168e 0x29a418f87270335 0x1e041bc808d0ee6 0x7943c387770f0a)) (q (w 0x5c00e80030046 0x2bc6ea87728047 0xc740df8d570566 0x1c9c0868339025a) (w 0x5c000800512a2 0x2494407408d83ca 0x24601b819b0d22 0x1de40008785011a)))))))) (q (q (q (q (q (w 0x1e1c1bc80230a92 0x1e12046c777003a 0x15b40a840918122 0x160c1dc864f0ca2) (w 0x177c2ce85c10d5a 0x2fea056c86b0c4a 0x1dcc0e4826d00ca 0x1fec15981c10bd2)) (q (w 0xfec18f89bb0636 0x254408680ad0506 0x1e143be83790122 0x7400087871ae2) (w 0x8c00b85490ef2 0xcd43634023811a 0x2ddc1d683af0706 0x8e011877680cb))) (q (q (w 0x17a417381a90291 0x26ec18d87fb06c2 0xfc207810d0a02 0x23601180050682) (w 0x6fc0b7807b1d49 0x1df42c3859d19ce 0x400287871ae2 0x8c2a487791d42)) (q (w 0x23400e81c103b2 0xc0465a835c815f 0xb9c0528d6f01da 0x1de400e87770006) (w 0x17a405740a58a92 0x2be3b980a50eee 0x1e040c78b1100f5 0x1e1c1bc8a691566)))) (q (q (q (w 0xcfc19d81bf01b3 0x294057831b063e 0x7400087730eee 0x2be0468023002e) (w 0x6d418e8081037d 0xc0ef8c3f1c8a 0x356406c8776827f 0x4b418d82e7063e)) (q (w 0x4fc3b980af03ca 0x5c00e8001000a 0x2cc2057c08d0046 0x67c1fd8a250252) (w 0x1e0414587870e9a 0x1de400e87730eee 0x15b407d808d0a92 0x9c2cc85a70b36))) (q (q (w 0x36601180af004a 0x4456a84c91661 0x36444b8c3f07b6 0x15243bc80030b32) (w 0x9c07d8023002e 0x100206cc0af004a 0x157c17980b31a36 0xcec56a89a91376)) (q (w 0x740028df3158e 0x4b604680231d42 0x4b40df82d50061 0xc61f8c6f0506) (w 0x5e0128023002e 0x6fc018833f1291 0xbcc0c3412d8046 0x2b544d489bb0abe))))) (q (q (q (w 0x3a846f98ac70676 0x1ec0a140238046 0x294011812d02de 0x6401280d9002e) (w 0x740008005015e 0x2faa00bc08d1d42 0x5bc0388033008a 0x8e0de80050356)) (q (w 0x74019c8931cb5 0xfc086831d0566 0x6ac731403f83ca 0xf943c287330646) (w 0x6400f88e51d1a 0x418b831d063e 0x743c381e5002e 0x279439940458e9a))) (q (w 0x3a341f28b7d0d32 0x15b418f8a5b0b2a 0xacc019863917ae 0x5c000874d008a) (w 0xfc3c3846d03ca 0xce2a48779003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1843409),(5,121510263677074),(6,15033811097),(7,222655064268806),(8,129208120254578),(9,7932924208295196278922),(10,1917003),(11,123707541872775),(13,563016481593114711),(14,2072801),(17,326708461000654428669224314716053340037255),(20,75264155639660752584114328),(22,8634098645877877235881),(24,136904298537074),(25,8523409172584345788463),(26,75259875414005870571700246),(27,136349643120727),(28,71335294344914990137999520),(32,68727262289997),(33,9187532493836646572119),(35,16711491698),(36,284758247783732283462862118958),(37,36574249195347686021283846),(39,15101305032),(40,9187564043226247004313),(41,6899906538517992513686),(42,9298280541962477576307),(43,1835122),(44,134155586969714),(45,9298280512273448853643),(46,9039963065737721258098),(47,12415533088),(48,842273747042017394),(49,6457139642003507781767),(50,1747465383017054240),(52,66498742295524109997809816),(53,1013413832557961330),(54,517972787932659726),(55,596756620324610403638963257478),(58,76471494611385895008600089),(59,136349643186265),(60,824258249356419210),(61,10201727009),(62,1121528813870227632),(64,100617462112370),(65,102816485367922),(66,99517816004722),(67,118209782292633),(68,7584186385),(71,136905640812658),(72,74962293083582830601756731),(73,1117015863091494944),(74,562982392705581081),(76,134154512908402),(78,58828570165265),(79,68725986951200),(80,10469916705),(81,136354274148449),(83,15705333875),(84,3578902563321752584217),(85,1121528814138826921),(86,2765620475039154883736975839835402035052199996),(88,6899906534668695027826),(89,66497856892333821558685842),(90,623996742093032377855052742828),(91,8670987630975827435635),(92,9187527990237220757673),(98,623994324019973603642296631366),(99,126451555426326),(100,128657961222258),(101,100617193595030),(102,34456599734047844407263264),(103,1121523315171057833),(104,1121515067021910185),(105,8302025743848535466137),(106,8670811987840976789619),(107,76171182131347190669082706),(109,102816619585650),(110,1139513522344140947),(111,100617327632498),(114,37782326334100295303380998),(115,96218610016391),(116,1117024664419057751),(118,15436898419),(119,9298280537014675341427),(122,63473070155292609173970966),(123,842273746773524594),(124,1121511768218574962),(128,124257364779122),(131,132505983983792),(132,842272098110029969),(139,66497598520821549844570252),(140,8338757084265414074482),(141,72846267156486791007436975),(142,73752629421246646180028530),(143,1139543211910078497),(149,139104932995244),(151,76171514199764863985320051),(152,1121528813870317752),(153,579418808948415062281202778248),(154,64986551913254707258335368),(155,1135009370342809632),(156,9298276032308757536824),(157,4462667441652123926058495919726737),(158,70730646598311287212883984),(161,1135009372356870176),(163,1053905541636218930),(165,1134992875588018208),(168,1099002568255373426),(169,1053968764360122418),(171,16644489273),(172,977398781045047479),(173,1121515066753458290),(175,1121513967241830514),(176,1040432131183337622),(177,66497856892333821558620298),(179,4612231017206433161243),(181,8892267458776789155865),(182,128104312660038),(186,309519770202164116756264796166),(188,8597025012095827361942),(191,16979820577),(202,16643465241),(204,1135043461982658740),(205,16644243513),(206,41875732769114778847980207959566671987),(207,1040433776155181103),(208,10201341985),(209,6899906536868590977174),(211,66496713050082214595928203),(214,1080930437935333401),(215,8265132240304329556001),(216,119303521828896),(217,1117010917370249273),(219,222104838832168),(225,134705007009907),(226,9298276030114432434290),(227,9298276030114096889970),(232,88859811129698100147765288),(234,1017931176080760946),(238,8892172917275381571719),(244,64987289796530653948436616),(245,338961284828160579258926068085529431294067),(250,1121520014421336178),(253,9187577551825501216838),(256,846779546565165170),(259,76171329660240140008595571),(263,842274297670320242),(264,623996741834566266351730892914),(267,2535600817310994151401200980156456),(268,1121511768487010418),(270,1837537373685710920),(274,1121520564311597170),(279,96764338905169),(280,69823362131478281614311539),(285,5030616993865876554747850454548614),(287,1085468677548400809),(292,6973707030560253460595),(296,623996742056138889702935494706),(306,58830449238063),(307,842269348994678816),(313,68726658097237),(323,20771053623821256619821459504720371744),(327,6863017558368448749683),(328,1058448728513773600),(329,557135888056761243597829972110),(331,1058448728514551943),(343,136904768684149),(344,6936818041062914310258),(346,75264192582680799255847027),(352,8634125667475641458857),(353,34456378341592113233592338),(354,119304595710044),(356,968375087236817043),(357,6936818045460960821362),(359,6936818041063652671602),(363,6936818046562150465651),(364,97863179329587),(367,9334597487985141678112),(369,8892371092701416071283),(370,8523229028602338467990),(371,15100772466),(373,68312463232980814893826162),(380,115461405974642),(382,9187451394952519966752),(384,128650578681882),(386,563013182924087399),(387,522480784935108635),(393,4612231017208245346359),(394,134155587002482),(401,1121499123834781831),(402,66497856892329422908178465),(404,9335137998007966294048),(405,824257699600760999),(406,9187564043226246914162),(408,309521583996730916070647889972),(417,1053968764427460658),(419,842273745229897842),(421,532375878345234023470672797841),(426,563012083009683515),(427,213311766110280),(431,517946396431958042),(433,8892371076209278574706),(434,12416589856),(439,116004383023126),(442,9335174015815440072885),(445,563013182521360466),(446,75264524642104469267742834),(451,6567603902872358977562),(459,37783359595007339110301728),(461,1103450635766685788),(462,119305132638264),(463,435807790716356108556700885127),(464,6899893028269067665565),(465,52895744001403356337938458),(467,544997683224977441),(472,596755107506921725646710448273),(474,1013430876128878737),(481,131951059501088),(482,129754184032337),(485,4219177005349784175430670144905358),(486,134155586125907),(489,8486344547104082747565),(491,4888575750432803563758522981294222),(496,53199192941416428486459447),(497,8523238036900702134387),(502,7416487435122425118868),(504,1058442131310518411),(505,134702590951592),(506,76171514199764864320847987),(507,9298280536464919437427),(508,563013181178617882),(509,138550947807280),(510,128100688592944),(515,37783175091508114692096032),(518,15906463915),(528,127557845844088),(529,16107307057),(568,128108339191878),(570,1049465172249075799),(585,9298239972728164778040),(588,7969808679346279465096),(604,14564352151),(607,16913268829),(629,136904298930380),(641,468430991934283823),(660,103916399558813),(673,138553499295900),(675,10470228001),(679,10804985904),(724,824254950485975175),(741,7248633898),(752,563013732679901244),(756,126455515504777),(770,623996742093032377854448730280),(805,53330005327897),(815,66526963638304),(817,1085496716772614289),(833,132505983885488),(835,15033663521),(862,8264934056631018258465),(866,1116961434782851122),(869,222652312666118),(871,224853617901608),(875,3318049),(876,3350817),(877,33851841631294956146851856),(881,3187043),(883,3186983),(886,9187564034978970435768),(888,66524144877606),(890,129207784546445),(893,195168951697480),(894,218258695880776),(895,222656742391880),(897,1824024375511933004),(898,224306009833544),(900,96768432914478),(902,129206173704365),(907,1098993770350174322),(912,1121530462130905259),(916,58830785011792),(918,63228093325338),(922,131953073455153),(933,1085497267669303457),(950,117659959230487),(986,1117015859064471577),(1002,1053945679448457308),(1004,14832836817),(1010,119311441690777),(1011,544999334170386520),(1015,109413756493959),(1016,100617260703894),(1020,1058448728514674830),(1021,828762948495417479),(1024,62126165450784),(1029,4464621025927287406624),(1035,1139531664017686696),(1038,132506923163821),(1042,1121523864993988761),(1047,102814874558598),(1049,1040432131049119914),(1050,1121530462063755417),(1064,1044962120432017583),(1067,68722698223645),(1069,128650578813027),(1075,9298240006267967234218),(1078,842274297670213779),(1084,481918149437284378),(1087,9298244509318241452204),(1093,98967926169768),(1097,138555109056627),(1101,563016481593065532),(1103,463924643527843887),(1106,66524144861216),(1107,544997684231733304),(1108,9335043359741414146080),(1111,1053968771003842574),(1114,103915594293390),(1116,517946946456313882),(1120,9298240006267967234221),(1129,131951059410991),(1133,9150670557827942711496),(1134,136351858401432),(1142,8486326530506415587462),(1159,563016481593032760),(1160,131947905646680),(1161,378343605217148934),(1166,32989040082969),(1168,1121528813870252208),(1169,123709622419609),(1178,515043509127709532471063355532),(1181,828762948696744074),(1184,15033630753),(1188,6863017558368784269427),(1189,56630755123222),(1192,100616656593031),(1194,139104395591853),(1217,1044962122311319752),(1220,1121530463808970968),(1225,134698563764284),(1228,132503030833168),(1232,73752592536779443454320793),(1233,129758144512204),(1237,8597218666330316988586),(1240,851278747542053002),(1241,128101225758808),(1254,56630755123282),(1264,3210111812980367835146),(1274,75264635322574957228515506),(1278,8486331036855090684078),(1288,3210111812430612021254),(1294,9187523502580377649304),(1298,68723436552224),(1302,7181402194),(1306,62128917282904),(1307,139103053611165),(1314,9298240006267967332527),(1316,48384350699527),(1321,1040432681274703918),(1323,8892371075658583056529),(1333,846779546028187787),(1334,1058449279075721355),(1336,563016481458577449),(1340,76171182131347189529133243),(1342,68727060889677),(1343,9298244509318174605513),(1347,7584153617),(1356,9187564032779745624237),(1357,136903762043084),(1359,1044962122311344342),(1369,68723436617760),(1374,9335174016363987919017),(1377,1040432126820319264),(1379,134702456807590),(1386,1121515066753458342),(1394,63228831531095),(1397,131947905646624),(1403,98410049232934),(1405,6510190624),(1410,9298280541960329830545),(1415,224857711607857),(1416,72845455256526777952116878),(1418,1121528813870252205),(1430,4482848325663525781442146834940040),(1432,63227824889878),(1433,63227824889926),(1434,68009751991577410062631048),(1436,3154427921),(1438,1139547609687883957),(1445,842274846687944858),(1447,1117024664621359281),(1460,1085496717980836020),(1465,544988887400054809),(1467,68727597342752),(1469,213308745850927),(1470,123709890822301),(1471,32439150051353),(1472,222104838873135),(1475,1040428282691068039),(1482,139102986346675),(1485,129207784259722),(1486,131957099831405),(1488,70427603630808318149271692),(1491,138554573144162),(1495,1085497266528559277),(1497,96768768655499),(1506,1040432681274695830),(1511,96768768565387),(1513,522480784532529207),(1516,517946396499173414),(1525,465519862336850895076083253388),(1529,12683968544),(1530,1121528814205796553),(1532,131951059394602),(1533,9664061455),(1537,131951059861552),(1540,62128917250080),(1542,16912228445),(1545,10469777441),(1546,68723436568618),(1548,6936818043812968784040),(1555,102816283992218),(1556,13061362219977393619018),(1558,1040455773099180166),(1570,1139539913509036205),(1581,1058470169796796554),(1582,1058470170803527855),(1583,138553297805468),(1584,123709286932626),(1585,1040455770549117063),(1586,792729753027223687),(1589,96217066512527),(1591,96768768532615),(1593,1040432681274704047),(1594,828762948562706598),(1596,132503232192687),(1604,65289410557456870878118033),(1605,9298244509318174744777),(1611,6510215197),(1621,15772475506),(1628,15033565217),(1634,517972787999858726),(1639,114910240563337),(1641,138554573168781),(1642,74962293209700666021634215),(1651,1121523862846480534),(1653,7181451306),(1659,968375087236792473),(1667,842273747646120104),(1669,53331280142350),(1676,6899906535768945041562),(1680,6899911046515666509959),(1687,101167351849095),(1690,1121499123834757255),(1695,8301958157414907936913),(1699,118209782145048),(1703,8523238036351483216022),(1704,8523413693229625057414),(1707,15503081578),(1708,136901614297260),(1711,1053939631262097546),(1713,846779546028318867),(1720,15435751495),(1722,98414411309094),(1725,1761376),(1726,62126433886240),(1728,134702725259445),(1729,842273747645841542),(1731,1080965627274182828),(1738,98967926202513),(1739,222109000056931),(1746,1058442681200550027),(1747,1040455773099180175),(1750,1121530462734844057),(1755,842272097640358027),(1769,563012079788089376),(1774,6936818038314068230282),(1776,5111783784990468904839342868627515),(1778,139104060121269),(1780,1139543212715114672),(1785,103916131229862),(1788,16106922065),(1795,63227757674522),(1799,8523413693229625106566),(1801,3288653839),(1805,136351656149024),(1806,139104395559032),(1808,62125561430054),(1809,563016481593106492),(1811,1121528812594897041),(1815,14832722058),(1817,12214804537),(1833,6752183897313234911246),(1845,111608148451354),(1850,63228831522838),(1859,1117024661197414432),(1864,126449743486998),(1868,56825306493165181198278796),(1870,134702188298408),(1873,1058470169796780170),(1878,139101979648157),(1879,842258351462817825),(1881,1085470876840091821),(1890,15704227922),(1893,824258249557745814),(1896,15704227866),(1898,100615582834826),(1901,6899915548466227757198),(1907,4868293340527363209823885051658376),(1917,72846414644858892733243558),(1923,1116992771535101984),(1925,1080932637227057211),(1936,8486524694388450672815),(1940,68726725247035),(1941,563016481593196636),(1944,136343133224992),(1953,56826413324833400558870668),(1958,16106528815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2087859 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xfe14b80a70b35 0x1160f28bc50fde 0x9e0f28027007d 0x5343868e6b0ef1) (w 0x9546d3836d014e 0xb1c6838edb1116 0x1141f18027063a 0x152401987730462)) (q (w 0x15aa013c1e5002e 0x26408e84b90a9e 0x3b6c1418df3158e 0xd1c06d800118de) (w 0x794107831f01ee 0xce01380170a92 0x248439a807b075d 0x8e46af813311ba))) (q (q (w 0x64086831f0066 0xd1c173801100c2 0x79401380f7041e 0x9e00b80010006) (w 0x754019c0c70ef1 0x3ec019403f8af2 0xee463080988067 0x81444588db158e)) (q (w 0x2fe2022c0011b0e 0xc8c0228623166a 0x184109822b0b9e 0x83c06d81d505ce) (w 0x9400f803f0066 0x400280fb0032 0x9c13180170a92 0x388431187808033)))) (q (q (q (w 0x84c2e782690506 0xb9c03081c10af2 0x152400080f703aa 0x9600c8027002e) (w 0x17a40ec80211dcd 0x30c0d58492807f 0x361c683820b12a2 0xfc18d831d063e)) (q (w 0xedc37a88db17f2 0x5c000801d1346 0x2e6c109801904c6 0xc013802501da) (w 0x334c0d58bea807f 0x2544312849317f2 0x341c4d883670196 0xc740bc831f058e))) (q (q (w 0x7400280030636 0x6413180170002 0x2cd45fd40458426 0x9a4137815d0506) (w 0x17a469080211696 0x84c01f80450382 0x400280031736 0x940768263002e)) (q (w 0x4e4128403f804e 0xc6c159831f016a 0x68c06581d90fe2 0x74001803f0472) (w 0x9c00c8263002e 0x54c3bc403f804a 0x152400c831d0566 0x2360138025008b))))) (q (q (q (q (w 0x2fec0ae81ab0175 0x95412b826d06da 0x1400182831abe 0x29613180170002) (w 0x2f459a825b1bb9 0x9b41098bfb015f 0x4002800304d2 0x97c3a540bb802e)) (q (w 0x2fec05e80c11e9a 0xc05740bd8002 0x2be00b8001000a 0x18942ce8cc50efd) (w 0x9bc10980af11a6 0x8405280bb017a 0x1df404681c10bd2 0x9c01282630002))) (q (q (w 0xc01f8ea3007e 0x9c01280ed002e 0x17a40108132807f 0x8c249408d8006) (w 0xc7418f834106ce 0x188c5fc808d0636 0x741098d5f04a6 0x34d400c82630002)) (q (w 0x3b401f83231d46 0xc00b8027004a 0xc8c75180448033 0x9c01280ed007e) (w 0x1de2011c003002e 0x18942ce8587078e 0x29405d80af11a6 0x8c0e085e90042)))) (q (q (q (w 0xc8c751877d0032 0x98c01280ed007e 0x5c2a480010006 0x4f43bc4019804e) (w 0xc7445782b30896 0xa042d4806300fe 0x77c0ee82230f02 0x15e40ea80190ee6)) (q (w 0x860138549002e 0x3ec18e82b3028d 0x1ea2011c1df1cea 0x1e0401187ad060a) (w 0x7543be80190ee6 0x7401385490af2 0xcc18e4023802e 0x77c13f82a11a0e))) (q (q (w 0x2d41638c78804b 0x9400f8d2f063a 0x75401083230046 0x5c2a4801d0af2) (w 0x643b981df004e 0x1fe40768346803f 0x1dcc0ef801f18b6 0xc00b80270032)) (q (w 0x273432783cc8007 0x1341ad40178fce 0xd040a2401986b2 0x1dd43bc84f51daa) (w 0x226c45c872d0f0a 0xacc1c3401f831e 0x684079801f06b6 0x1c3c3851f1826)))))) (q (q (q (q (q (w 0x1e1c3bb83790eee 0x6840c783ca803f 0x153465c8c6b1826 0x8e1e3843a8043) (w 0x12fa012c0130ee9 0x37e2013c5190d82 0x1dd2019c4491332 0x3a744fe403f8c96)) (q (w 0xfc1b281310d3e 0xa9c006874d0126 0x11246fc87330546 0x1dec2ac855b0992) (w 0x156a022c2830a92 0x15243bd80450066 0x95412c80268067 0x8140fe8248808b))) (q (q (w 0x1361c88393037e 0x16641598a6d0685 0x131418b89490012 0x7f41048113022a) (w 0x152402b81bf0196 0x33dc0cd83ae80c7 0xa0c0318b95167a 0x11402686bf0c9e)) (q (w 0x15c3bd85210ec2 0x152401984bf0a32 0x23610283f280c7 0x15c02686bf00c6) (w 0x14843b084bf0a32 0x152401980450ef6 0x55c412874c809b 0x6fc10483af007e)))) (q (q (q (w 0x1afc046877b0506 0xcc25f80450a32 0x3cc2022c549009a 0x14641418045167a) (w 0x1343ba8033097e 0xce1418bf30a92 0x38cc6a380530019 0x387409587b50126)) (q (w 0x1ddc64b83af1bf2 0x1d8429083ad06ee 0x131a022c5490ef6 0x14ec27983ed0016) (w 0x4440788817146e 0xb240dd819b0366 0x14f41ba400b863e 0x55a026c393167a))) (q (q (w 0xebc18f804d0016 0x6c43bd400b808a 0x2e455e40458a92 0xcfc6fc80450d42) (w 0x1162a4877b0256 0x66c03b80a31151 0x1dec04380450f0a 0x37e41fe40458a92)) (q (w 0x387418f88250f02 0x22941d7874d0f0a 0x6fc0228775007e 0x2e2a4877b0016) (w 0xc7c264859d0841 0xebc60486151016 0x2c4aa87811bf2 0x2e01985490ef6))))) (q (q (q (q (w 0xc240e885810c69 0x42201fc2b70642 0xc1c1ad404d81ba 0x1343bb83730572) (w 0x2c3c170803f0eea 0xf9c1ab87050dce 0x1afc2ef864f0c1e 0x146428d851d004e)) (q (w 0x302464b855b0ec2 0xa2c3b982950ef6 0x1a842e282c0807f 0x1143ba8e1b0092) (w 0xeac0df8777063e 0xdc41ca83910726 0x325c01f84c90ec2 0x108c14587731812))) (q (q (w 0x1dec02b87811bf2 0xfe2a480330016 0x1bbc34784d90df9 0x197c36d829905da) (w 0x38cc70d824715f6 0x177c31685c68093 0x37a4378877f002a 0x7e40f983290d1a)) (q (w 0x1dec70d804906e2 0x1dd402b812b0c12 0x1264aa8e1d1c66 0x9f4024807f1a15) (w 0x172c006821304c6 0x1dfc00a85df0e9a 0xdc41948de900ea 0x4ac3bd87751c36)))) (q (q (q (w 0x1df2024c9551c3a 0x171c109856f1066 0x37cc6f4404d8b96 0x54026405399aa) (w 0x14c2ef85eb0efe 0x1d32029c9550256 0x1dcc00682850152 0x1140df82e100a6)) (q (w 0x12402b89550ef6 0x1524019800b007e 0x4e17780128017 0x20cc0f08c730466) (w 0x3ca462d8776807f 0xf1439985df1b4a 0xfc076809f0892 0x15243bd8c0d00ae))) (q (q (w 0xfe019800b0f0e 0x1166628e1300d9 0x7846398bb30025 0x21fc2ce80450efa) (w 0xcc02b803f0efe 0x15243bd800b181a 0x224c03b868e8027 0xcfc043831f0f0a)) (q (w 0x1dec0058057047e 0x8bc026403f8a92 0x20743bf8015013e 0x12400981be8093) (w 0x15243bd8057007e 0x4e00587870066 0x2a201fc33f1609 0x131a024c1bf05c2))))))) (q (q (q (q (q (q (w 0x7ac37687ef022a 0x2a2026c54900ae 0x13418f83ab06fe 0x389c1dc83bb09ce) (w 0x2dcc3c2803f0092 0xa24142874d0e66 0x30340098773001a 0x2c3c385490ef6)) (q (w 0x15243bd8c0d15d6 0x31743bb40138016 0x1142068bd90efe 0x3b44d5831f03e6) (w 0x248434f86db0efa 0x1e143278659048e 0x167479586ab0d62 0xf1426486250bbe))) (q (q (w 0x10f422384491bf2 0x1dcc3ba809f0ab2 0x1f454d8988807f 0xcc01f8056808b) (w 0x1e1c2a4877b181a 0xa1a01fc0130016 0x1d34221843f09b6 0x98c006809f0ab2)) (q (w 0x30340098775007e 0x2c3c385490ef6 0x8bc2ad401380be 0x193c355403f9e56) (w 0xf1426485df0d3e 0x1e14009809f0ab2 0x30340198057007e 0x2c3c385490ef6)))) (q (q (q (w 0x4e1728bc48017 0x2302019c1c10611 0x534613403f988a 0x1361098d188093) (w 0x14e1418b8114a5 0x141668eaf06d5 0x3d0c03981e8800b 0x1a1c65c803b01d6)) (q (w 0x63c6b18005037e 0x15240068d7b0016 0x39c1cf81be800b 0x1a1c65c80091b2a) (w 0x1af202fc00d031e 0x1f94015807304e2 0x50424c82d70976 0x3c4087802f00f2))) (q (q (w 0x32e463586870012 0x2c0c7805700be 0x160028549001a 0x2c0028a6b0d0d) (w 0x1262002c549001a 0xfea015c10f005e 0x42c0a2831f1bca 0x28d4264802b0012)) (q (w 0x63c30985df004e 0x36540788283000a 0xa8c3c084470d0e 0x2c2a4800d1972) (w 0xb140a240279af6 0xe8c3ba81110672 0x2cc74c8519029a 0x9c00380670116))))) (q (q (q (q (w 0x143bb818f00ae 0x1e043438d9501e2 0x35ec0068cb90546 0xef2013c00b0a92) (w 0x51464482fb1342 0x1e12017c0e30fca 0x1bc02280639136 0x2423c849d0216)) (q (w 0x1e1c015853f06f2 0x15c08f81070d06 0x143bb8cb9031e 0x14642a4800b004e) (w 0xf841d283fa808b 0x514644831f146e 0x132401580090216 0x14640228781146a))) (q (q (w 0x143bb8cb9031e 0x35ec34380f1004e 0x3403c800b0eea 0xba015c54900ae) (w 0x2cc0c380730216 0x63c078802b02c6 0x152465c8687000a 0xd2c0df402b8016)) (q (w 0x1a1c0c7807100e6 0x2c015805f1972 0x7c29f402f8a92 0xf451b8e99029a) (w 0x3ac013810b165a 0x1401781631972 0x1a1c015805f031e 0x7e2a4800b1af6)))) (q (q (q (w 0x84c13a835f0049 0x10ac2128261017e 0x38401d81bf003e 0x3a640b18b2d029a) (w 0x17c08580eb005e 0x1a1c0c780570056 0x152400687771972 0x16013800b000a)) (q (w 0x109401e80f30779 0x8435e8183035e 0x1c033808b179e 0x1a1c65c8027000a) (w 0x346bd800b031e 0x226c3c340058a92 0xf43908a370f0a 0x14641b886bd04fa))) (q (q (w 0x19c02b80050386 0x2c65c808b0d0e 0x18a00fc549001a 0xe4c17b87870d3e) (w 0x1a1c65c801f1b2a 0x14641b8800d0016 0x152402b80050386 0x860bf8542803f)) (q (w 0x13243ec83d71221 0x8465c801f0116 0x35ec005818f0a32 0x1e0038549001a) (w 0x61401d80f1037d 0x22c0c78bcf0d7a 0x7e3438cb900ce 0x1ddc0a688b90ee9)))))) (q (q (q (q (q (w 0xbdc1c481a719ee 0x7c6ca80f105e2 0x1a1c65c808b116a 0x1524006800b00ae) (w 0x1e003800506e2 0x20d43c38e230f09 0x365417f839305ee 0x32e43438371001a)) (q (w 0x152402b8d7b000a 0xc4c3c2401f8016 0x20d43c387770eea 0xbfc1c9838919ee) (w 0x14343837105e2 0x862a4800b00ae 0x333c28f8baf1221 0x3ab445a825d0f0e))) (q (q (w 0xec26487e5037e 0x42c0758135028a 0x340c7802100be 0x1465c8687000e) (w 0x1e00585491af6 0x6fc1f080870ee9 0x341c883950eee 0x2c02b868706e2)) (q (w 0xbdc18f801f0a92 0x1e1a010c005000e 0x141b880211c46 0x862a48d7b00ae) (w 0x93c15e803304f1 0x1dd429481bf0eee 0x843c28341068a 0x7c003831f05ee)))) (q (q (q (w 0x15c00680050d0e 0x2c4a0800b0a92 0x23c04c40058a92 0xbbc04c4007810a) (w 0x45c69f400b85f6 0x19d4077400d80e6 0x360434f401f8d36 0x143bc40218676)) (q (w 0x9e002854a804b 0x1de2015c05b1b05 0x1dec3a6800509a2 0xbf4367821c805f) (w 0xce1d58333065e 0xde00280370ef1 0x169c1bc8ac30f01 0x843c380c70eee))) (q (q (w 0x1a7c74e831901f6 0x6ec0de801f0676 0xbc01b801d0992 0x1bfc029401f804a) (w 0xc7c0938525018e 0x28945598b7f05fa 0x7426487870eee 0x133426a802f006e)) (q (w 0x14a41b44021804a 0xc041fc822b0ec2 0x6fc0158c27029a 0x7c01080d10f0e) (w 0xc01b801d0992 0x7e3a6802f004a 0x1dd423682bd0069 0x1de43b680370eee))))) (q (q (q (q (w 0x2842010c005003e 0x12cc01a83c9057e 0x1de43ba846d1c0e 0xdc448e403b800a) (w 0x11b401a82b306d6 0x8401d814d0eea 0x1de43b68037099a 0x7e3a68005003e)) (q (w 0x49406383f7009d 0x40c7856b003a 0x1400f87790992 0x7e3a68037005e) (w 0x6fc1bc823d0065 0x743c3803102b6 0x149437d40218eee 0x1e045d383550ae6))) (q (q (w 0x15fc1be80111aae 0x2543ba40338f0e 0x13243c387770042 0x9426684d5003a) (w 0x86017801f006e 0xb9c0df882f184d 0xc4001815b01b6 0x1ac29287d4806b)) (q (w 0x40438a81bf0dfe 0x172c2b685730426 0x446ab8b9d174e 0xc4000857f06fa) (w 0xb6201dc01d0f0e 0x72c44f830f0566 0x28742ce8c02807b 0x306475982830536)))) (q (q (q (w 0x6fc035803d0ee6 0x35c425984670432 0x1db43ba803b0efa 0x13542668021006a) (w 0x1401b8031004a 0x1d3400f802f0992 0x1de426b87848043 0x35c40624037800a)) (q (w 0x355c306860b0efa 0xd5479483a90efe 0x6fc1bc8e270f02 0x143bc815b00f6) (w 0x7c01881290a32 0x1ddc00e8787006e 0x63c2b5804f0772 0xbc26480010042))) (q (q (w 0x2641a98992807b 0x12cc48984670a2a 0xc343be8d71039e 0xc2c15982bb0066) (w 0x1e1c3bb803d0eea 0x63c2b58519003a 0x4a409284c90002 0x843bc84cd09aa)) (q (w 0xbc01b8031000a 0x11d43be4033803e 0x14a401d82eb143a 0x13c1858c5f0566) (w 0xc401980350eea 0x4a426a84cd006e 0x1de400f801d024a 0x840c7856b000a)))))))) (q (q (q (q (q (q (q (w 0x1d34264802f0002 0x8616f8558803f 0x156434786a90755 0x843c3402f866e) (w 0x1e1400f8337005e 0x15b413240218ef6 0xbe42885930ee6 0x3d2010c9410041)) (q (w 0x66c487403186de 0x8400e87850f0e 0x5ac0d64033803e 0xcc00887850efa) (w 0x7c01080250002 0x2cc4091890e806b 0x1de400e801f0f0e 0xde3c28021000a))) (q (q (w 0x24406580b10eed 0x229c2ce87810c4a 0x3ec091877d0d22 0xc05087871d22) (w 0xdc00887850002 0x7400280350ef2 0x3a4201ec01f0042 0x143b68779003e)) (q (w 0xdc008803d008b 0x1dd201ac021006a 0x1c5c3bb40318062 0x12bc1df8467005e) (w 0x1a3c2ce864f0962 0xc4012877f0d22 0x1e140198e91032a 0xbe00f8035004a)))) (q (q (q (w 0x2acc1b882cb0eed 0xcc2018c76d0756 0x1e0479483a70a4a 0x41bc8091173a) (w 0x1a3c32e877f04e6 0x1db400183370062 0x1e14064802f0f0e 0xd4019801f004a)) (q (w 0xde0028021003a 0x1ddc06d87f10161 0x3ec3b68003006e 0xd400280c9005e) (w 0x863a680210066 0x35640ad815901f1 0xbe0238005037e 0x23c112808113e9))) (q (q (w 0x57a019cd59037e 0xad41fa4035800a 0x1dda01bc0050b4e 0x1dcc6a787811ba6) (w 0x339c0098d590b4e 0x7407d876d0f0e 0x8400f854b1662 0x4e0de80050ef2)) (q (w 0x14c0ba800f1c0d 0x1db407f83c1063e 0x2dfc5598a2501fa 0x2cc400e87871666) (w 0x7c3bb854b08da 0xf600287790afe 0xac0df80491c0d 0xf0400180cf02ea))))) (q (q (q (q (w 0x3f43b680ff0f0e 0x11b4598801d095a 0x15fc010801f0a96 0xf4015c0050ef2) (w 0x2b943be40138026 0x7c009803d8ef2 0x10c1b54013800a 0xc2c1b887770566)) (q (w 0x1db4193891d012a 0x1de401080350eea 0x10e00e8787000a 0x1db415983270615) (w 0x1ddc10083690eea 0x172c1b883790426 0xcb43c08b9d072e 0x743c38043037e))) (q (q (w 0x146558d570a96 0x8400980470d02 0xb0c00c86ca8087 0xde45bf8333036e) (w 0x1ddc07e80ff0062 0xc3c380b11296 0x1df42a5801d05ce 0xc0c021801f0ef2)) (q (w 0x1401a81bf047a 0x4e0098021008e 0x4e00980430089 0x554006802b0eed) (w 0x148c2b589e109d6 0x14440a685190a4a 0x2ccc1e081751c0e 0x3fc000801d0f0e)))) (q (q (q (w 0x25042a3807b01fa 0x8400f846d1662 0x15fc0028779031e 0x157c192400d8026) (w 0x1c04c869f05e6 0x119c10c800b05f2 0xcc047876d095e 0x143bc801f037e)) (q (w 0x1e4a08021008e 0x13f427b80691269 0x1dda005c0710ad6 0xc0588d571e16) (w 0x146400e8787008e 0x2c2af8b7d0052 0x1ec0008007162a 0x4c0c789410a8e))) (q (q (w 0x1e010800d008e 0x1aba006c9410025 0x14642af8ba1055e 0x1c400583790506) (w 0x2c40df877707f6 0x48c01e8047006a 0x151c03d80031d22 0x400e80450f0e)) (q (w 0x63c010801f001a 0x1c00980050ef2 0xcf414740078e9a 0x5b456a400b800e) (w 0x3600383410d42 0x81a009c29d07a5 0x7400386330c9e 0xc0f08c2d0ada)))))) (q (q (q (q (q (w 0x9c012846d000a 0x1d845368ed48033 0xeb442b8e5306e2 0x4dc3c387330512) (w 0x1dcc5fd801d000e 0x19200fc0270032 0x18cc2b886e316f6 0x1e1c449878508da)) (q (w 0xb8419c80510043 0x7c3318a57037e 0x171400e8001000e 0x9c00c87730afe) (w 0x29b4004401f804a 0xc7c1b8877710da 0x20046be8dd30296 0x1dcc00f87870f02))) (q (q (w 0xc00e80070032 0xacc3624019804e 0x1c765800d003f 0x743c380050ef2) (w 0x2ac00f87f0801b 0x2da44d185ef037e 0x1e1c07d84c9001a 0x1de46b880c7007a)) (q (w 0x64076801d0efa 0x6fa006c027000a 0xfc119800b00f2 0x740038867148a) (w 0x23b45368d828017 0x3ec0a583710eee 0x1e1c3c08d7d1ba6 0x2c3b98779018e)))) (q (q (q (w 0x1400c80ed001a 0x2e0138003003a 0x149c26480d30ec1 0x1e142368a2d0d16) (w 0x1e1c3bf804f1126 0xfd44c1859d0ef2 0x400380051916 0x2c0538027003a)) (q (w 0x1dfc236837a801b 0x663bc885b0f0e 0x14006801f8efa 0x360058027003a) (w 0x5340a5804d0eed 0x1e1c3c08dd31c42 0x7843b987790602 0x146168d510382))) (q (q (w 0x2c0538003003a 0x2c00f8027001a 0x2e013801d000a 0x1ddc01b81570521) (w 0xb8c40e81bf080e 0x1dd42e2800504c6 0x55a006c01d0f0e 0x8200fc31f00a2)) (q (w 0xebc1bf82831242 0x343b9801f0756 0x400385c50f0e 0x2c3bc8027003a) (w 0x1a32006c57f000a 0x1e142ce801f1126 0x29c64583f51306 0x2c00e8007001a))))) (q (q (q (q (w 0x392006c027000a 0xfe42938385029e 0x13c2b581a90ec2 0x1324025878500aa) (w 0xf43c38103020a 0x343ba8d71018e 0x9c00e8001000e 0x36002800b0ef2)) (q (w 0x36b200fcdd3080d 0xc7c0ab86330c9e 0x1c52282910ada 0x1de4013846d003a) (w 0x14dc0ce4021800a 0x29b42b5804f1c5e 0x52c1b885010352 0x843b98d7d1d0e))) (q (q (w 0x1c2e2801f0eee 0x1e1c00587750002 0x340138781003a 0x14045a78a9e8017) (w 0x6a41da856b0276 0x1df404487610e66 0x2e7428c8527029a 0x29c76283010032)) (q (w 0x1e1c3c0846d0016 0x1c0028779001a 0x2e013801d0002 0x36280812f0ad5) (w 0x1dca00fc16707f1 0x30b40e081e11672 0xaa2010c0050006 0x35405b862503e2)))) (q (q (q (w 0x1ddc269859d0b4a 0x55c5e9890f0d1a 0x69404b80210eea 0x1b5c38c801f0ec2) (w 0x15b42b887150dc6 0x343c288930036 0x153400381210afe 0x2c3bc818f0002)) (q (w 0x9c00e8787000a 0x1e12006c6090b8a 0x13c2ef80551e56 0x13242b580390a32) (w 0x1400680ed007a 0x1e1c005818f0002 0x692006c027003a 0x15c401087150dae))) (q (q (w 0x48400d801f0ada 0x143bc854d000e 0x7e2bf801d0f0e 0x14041fb804f0ad5) (w 0x8600e8001000e 0x55c38a8703121d 0x6c00f80410ae2 0x15fc01087851126)) (q (w 0x140058779031e 0x1e042e2801d0f0e 0x35a00dc027001a 0xf4264856b0a32) (w 0x4006801b01da 0x9c236818f003a 0x36002800b0ef2 0x2a7c3c288931365))))))) (q (q (q (q (q (q (w 0x1df42b580210992 0x29c76280190a32 0x63c3bc846d001a 0x7400080050016) (w 0xc707400b804e 0x20418b400d800a 0x2c00381e10672 0x20c1c48f208033)) (q (w 0x58200dc00b0202 0x2e1c004823b01be 0xa6c5d98c751066 0x7e00581e1037e) (w 0x863c38f070eed 0xfc400480df1275 0x2600387fb0016 0xeac1e1831f06c5))) (q (q (w 0x743bb878706f2 0xb2012c00b004e 0x64012801f053e 0x2c0138011001a) (w 0x9c00e8020801b 0x332006c00d003f 0xde4512821b050a 0xc0c3c387771aae)) (q (w 0x9c0068773003a 0x1aaa006c01f0016 0x1a6c3278787173a 0x14cc29b83bd0b5a) (w 0x11c2b5837d0a32 0x4008800d0a02 0x2c17381a9003a 0xcaa006c027000e)))) (q (q (q (w 0x369463a800900f2 0x28945598283063e 0x74c0564009800e 0x140048c750786) (w 0xa0c3be87850002 0xde41d5831f144a 0x26013801d0f0e 0x374c3c083b10159)) (q (w 0xa0c00487730286 0x35c43c38379144a 0x43bb87850efa 0x1c17381a90ef2) (w 0x9c00e8005001a 0x71408c40098016 0x9c00e800b000e 0xa0c03f87088043))) (q (q (w 0x289401182130436 0x1e1c3bf8015182a 0x8415987770efa 0x343bc80090af2) (w 0x7c013801d000a 0x1ddc17e87868013 0x24280856b0a32 0x2c00382e70352)) (q (w 0x26013801d0002 0x2c4017833d0421 0xc06d882f184e 0x9c008801d000e) (w 0xcf449d400d8016 0x1842bc82350162 0x1400181d501b6 0xe013800b000e))))) (q (q (q (q (w 0x4c08d82a1037d 0xa009c0270002 0x6c0094003801a 0x33ac2b68c62801b) (w 0xdc414182130562 0x55c70d88a504ce 0xb9c00187750f0a 0x9c0058d570012)) (q (w 0xec1ef804e8027 0x6a400085010ad6 0x355c139800705ce 0x743c380090016) (w 0x7e01380050ef2 0x3a1c3718c290c45 0x2ddc3b9828316f6 0x7c3c28013114a))) (q (q (w 0x15fc0088d57002a 0xb9c00187750002 0x2c00e80090f0e 0x31943994013804e) (w 0x1dfc1588c19013a 0x229414883710506 0x1dd43c281571c36 0x143bc8d710006)) (q (w 0x2c01382e70036 0x3b4200fc0130012 0x1464717814d0e1a 0xb3c1d081bf1b6e) (w 0x1404023856b0a52 0x6a4000801b003e 0x2c004800705ce 0x71a00dc013004e)))) (q (q (q (w 0x7400587851aea 0xc7c57b401f804e 0x15ac350852905d6 0x40400f8501008e) (w 0x72c44f859d0ada 0x1df400d87730a06 0x6a400187750026 0x24000800705ce)) (q (w 0x9c00287790016 0x42f688da8013 0x1c01384ff1246 0x14cc33f83148027) (w 0x6e013801d0016 0x6c2b5819900b1 0x2c01080810037 0x63c013801d0002))) (q (q (w 0x40400d401f8012 0x9c00e80010016 0x55a00dc009031e 0xa0c63c83fb0032) (w 0x1a4200cc027003a 0x3bec2ce81e102ae 0x13243c280190c4a 0x7453f804f0ad6)) (q (w 0x9c000800b0022 0x365a00cc009031e 0x1dcc43c819f001e 0x15ac2648a490032) (w 0x63c0008a7f009e 0xde400280090ef2 0x15fc00e87870eee 0x2c00880151aae)))))) (q (q (q (q (q (w 0x85c2e5400f804e 0x2e9c5ce8a710bc2 0x446ab800f0f02 0xde400587850afe) (w 0x9c00e87870eee 0xe4238861e801f 0x15ac28c8f290bbe 0x1e1c0c780010026)) (q (w 0x35c43be8777003a 0x140048779001e 0x2c443024013804e 0xfec39982830526) (w 0x8c0ab807f0136 0x1dfc00a801f0e52 0x400380130af2 0xb9c0048779031e))) (q (q (w 0x1df400e800b000a 0x1c12009c027001e 0x69426584d30db2 0x15b453e8a87002e) (w 0x4c3c080e90b3e 0x1c090800f0efa 0x59400487790a9a 0x143c2878705ce)) (q (w 0x3e013801d0016 0x187c2b5859d0739 0x171c53f85df009e 0x446ab8015174e) (w 0x2c004818f0002 0x1dca009c027003a 0x1df4074889f001a 0x1dd40ab856d0026)))) (q (q (q (w 0x1e1400780030036 0x2c17380050ef2 0x446f04003804e 0x146400e87870016) (w 0x1c00185010ad6 0x240c780270002 0x193c0fd8150801b 0x343be8d710d5e)) (q (w 0x1e1c002877906f2 0x15ac2998519003a 0x400380030a02 0x2c1738009031e) (w 0x9cc01d400d804e 0xf7c3c387791aae 0xc280856b009e 0x240c78001000e))) (q (q (w 0x74002800d0eee 0x2fd2007c0270016 0x7d40df8a9904b2 0x2c1738533008e) (w 0xc280856b009e 0x240c78001000e 0x1740fd4011804e 0x38bc29b81bf14f2)) (q (w 0x15ac0fa80471b6e 0x400380030a02 0xb9c0068777031e 0x35c43be801d0016) (w 0x140048779001e 0xc52002c011004e 0x142bc877f0736 0x146400780110f02))))) (q (w 0x1e1c00185010ad6 0x74000800b000e 0x4818f004e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h64 h79 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2087859 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z999 82),Z1852,(R Z2801 u114 114)⟩,⟨(R u39 Z304 39),(R (R Z1181 u95 95) u119 119),(R (R Z2115 u97 97) u109 109),Z3071⟩,⟨Z522,(R u82 Z1334 82),Z2268,Z3637⟩,⟨Z717,(R u32 Z1514 32),Z2598,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1046 u17 17),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128)⟩,⟨(R Z378 u136 136),Z1215,(R u98 Z2163 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z565,(R u32 Z1395 32),(R u45 Z2333 45),Z3823⟩,⟨(R u32 Z796 32),(R u32 Z1617 32),Z2664,Z4061⟩⟩,⟨⟨Z187,(R u18 Z1081 18),(R u39 Z2014 39),Z2958⟩,⟨Z404,Z1254,(R u111 Z2207 111),(R (R Z3227 u125 125) u128 128)⟩,⟨Z612,Z1430,(R Z2377 u109 109),Z3913⟩,⟨Z917,(R u39 Z1751 39),(R Z2697 u114 114),Z4156⟩⟩,⟨⟨(R u65 Z238 65),Z1126,(R Z2060 u103 103),(R Z2990 u50 50)⟩,⟨(R u65 Z449 65),Z1288,Z2242,Z3493⟩,⟨(R (R Z668 u79 79) u109 109),Z1478,(R u111 Z2463 111),(R (R Z3940 u15 15) u79 79)⟩,⟨Z961,(R u34 Z1800 34),Z2755,Z961⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1009 82),Z1888,Z2859⟩,⟨(R u39 Z319 39),(R u32 Z1190 32),(R u34 Z2131 34),Z3091⟩,⟨Z541,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2275,Z3697⟩,⟨Z721,Z1532,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4030⟩⟩,⟨⟨(R u65 Z130 65),Z1057,(R u98 Z1944 98),Z2912⟩,⟨Z388,(R Z1229 u96 96),Z2179,Z3196⟩,⟨Z584,(R u32 Z1401 32),Z2341,Z3854⟩,⟨Z816,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2679,Z4119⟩⟩,⟨⟨Z194,(R u18 Z1089 18),(R u39 Z2020 39),(R Z2962 u123 123)⟩,⟨(R u1 Z420 1),Z1264,Z2223,Z3324⟩,⟨Z616,(R Z1442 u96 96),(R u127 (R u111 Z2414 111) 127),Z3917⟩,⟨Z934,(R u39 Z1764 39),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4160⟩⟩,⟨⟨Z276,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u45 Z2065 45),Z2995⟩,⟨Z459,(R u18 Z1303 18),Z2253,Z3521⟩,⟨Z675,(R (R Z1495 u95 95) u125 125),(R u111 Z2470 111),Z3955⟩,⟨(R Z965 u81 81),(R u34 Z1814 34),(R Z2776 u50 50),(R Z965 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1021,Z1905,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨(R (R Z350 u79 79) u103 103),(R u32 Z1197 32),(R u98 Z2148 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z548,Z1369,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3756⟩,⟨Z788,Z1536,Z2636,Z4045⟩⟩,⟨⟨Z173,Z1064,Z1955,Z2932⟩,⟨Z396,(R Z1234 u96 96),(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z596,(R u32 Z1407 32),Z2367,Z3896⟩,⟨(R (R Z826 u79 79) u96 96),(R (R (R u32 Z1632 32) u64 64) u160 160),Z2683,Z4136⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1108 82),Z2052,Z2966⟩,⟨(R u1 Z426 1),Z1271,Z2230,Z3357⟩,⟨(R u45 Z628 45),Z1447,Z2448,Z3924⟩,⟨(R Z940 u17 17),Z1781,Z2736,Z4164⟩⟩,⟨⟨Z287,Z1156,Z2080,Z3003⟩,⟨Z497,(R u82 Z1319 82),Z2257,Z3553⟩,⟨Z701,Z1500,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3960⟩,⟨Z970,(R u98 Z1829 98),Z2787,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1037,(R u34 Z1917 34),Z2898⟩,⟨Z361,Z1205,(R u98 Z2157 98),Z3117⟩,⟨(R Z560 u79 79),(R (R Z1390 u95 95) u123 123),Z2329,Z3793⟩,⟨Z792,(R Z1548 u96 96),(R (R Z2645 u119 119) u123 123),Z4049⟩⟩,⟨⟨Z177,(R Z1072 u81 81),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z400,Z1242,Z2200,Z3223⟩,⟨Z605,Z1423,Z2371,Z3902⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),Z2693,Z4140⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1115 82),Z2056,Z2972⟩,⟨(R u65 Z441 65),Z1280,Z2235,Z3475⟩,⟨Z650,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3936⟩,⟨Z951,(R (R Z1794 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z951⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1177 u95 95) u119 119),Z2094,(R Z3013 u114 114)⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),Z2262,Z3613⟩,⟨Z708,(R u32 Z1504 32),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),Z2794,(R u18 Z983 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1000 82),(R u45 (R u39 Z1854 39) 45),(R Z2802 u114 114)⟩,⟨(R u39 Z307 39),Z1182,(R (R Z2116 u97 97) u109 109),Z3085⟩,⟨Z528,Z1341,Z2269,Z3639⟩,⟨Z718,(R u32 Z1515 32),(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z127 65),Z1051,(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128)⟩,⟨Z383,Z1218,Z2166,Z3177⟩,⟨Z571,Z1398,(R u45 Z2335 45),Z3847⟩,⟨(R u32 Z797 32),(R u32 Z1618 32),Z2665,Z4062⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1082 18),(R u39 Z2016 39),(R (R Z2959 u123 123) u125 125)⟩,⟨Z405,(R Z1259 u17 17),(R u111 Z2209 111),Z3317⟩,⟨Z613,Z1436,(R Z2378 u109 109),Z3914⟩,⟨Z922,(R u39 Z1752 39),(R Z2699 u114 114),Z4157⟩⟩,⟨⟨(R u65 Z239 65),Z1129,(R Z2061 u103 103),(R Z2991 u50 50)⟩,⟨(R u65 Z450 65),(R u18 Z1290 18),Z2247,Z3495⟩,⟨(R (R Z670 u79 79) u109 109),Z1479,(R u111 Z2465 111),Z3945⟩,⟨Z962,(R u34 Z1801 34),Z2761,Z962⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1010 82),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2872⟩,⟨Z329,(R u32 Z1191 32),(R u34 Z2134 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z542,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u45 Z2281 45),Z3706⟩,⟨Z722,Z1533,Z2623,Z4032⟩⟩,⟨⟨Z139,Z1058,(R u98 Z1948 98),Z2920⟩,⟨Z391,(R Z1230 u96 96),Z2185,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z588 u140 140),Z1403,Z2343,Z3866⟩,⟨Z818,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2680,Z4120⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1094 18),(R u39 Z2021 39),(R Z2963 u125 125)⟩,⟨(R u1 Z421 1),Z1265,Z2226,Z3325⟩,⟨Z617,(R Z1443 u96 96),(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3918⟩,⟨Z935,(R u39 Z1765 39),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4161⟩⟩,⟨⟨Z281,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u45 Z2070 45),Z2997⟩,⟨Z486,(R u18 Z1305 18),Z2254,Z3524⟩,⟨(R Z694 u142 142),(R (R Z1496 u95 95) u125 125),(R Z2487 u128 128),Z3956⟩,⟨(R Z966 u81 81),(R u98 Z1826 98),Z2781,(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1023,(R u34 Z1906 34),(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨(R (R Z351 u79 79) u103 103),(R u32 Z1199 32),(R u98 Z2151 98),Z3111⟩,⟨Z554,Z1370,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3765⟩,⟨(R u32 Z789 32),Z1545,(R (R Z2641 u119 119) u123 123),Z4046⟩⟩,⟨⟨Z174,Z1065,(R u39 Z1962 39),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z397,Z1235,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3220⟩,⟨Z599,(R u32 Z1411 32),Z2368,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1723 34),Z2690,Z4137⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1109 82),Z2053,Z2968⟩,⟨(R u65 Z434 65),Z1273,Z2231,Z3422⟩,⟨(R u45 Z637 45),Z1453,Z2450,Z3931⟩,⟨Z948,Z1782,Z2745,Z4166⟩⟩,⟨⟨Z288,Z1158,(R u45 Z2083 45),Z3004⟩,⟨Z498,(R u82 Z1322 82),Z2258,Z3559⟩,⟨Z703,(R u32 Z1501 32),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),Z2788,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1038,(R u34 Z1922 34),Z2901⟩,⟨Z362,Z1211,(R u98 Z2158 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z561 u79 79),(R (R Z1392 u95 95) u123 123),(R u45 Z2330 45),Z3794⟩,⟨(R u32 Z793 32),(R Z1549 u96 96),(R (R Z2646 u119 119) u123 123),Z4056⟩⟩,⟨⟨Z184,(R Z1074 u81 81),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2946⟩,⟨Z401,Z1247,(R u111 Z2201 111),(R (R Z3224 u125 125) u128 128)⟩,⟨Z606,Z1424,Z2374,Z3907⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R Z2694 u114 114),Z4153⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1119 82),Z2057,Z2977⟩,⟨(R u65 Z443 65),(R Z1282 u81 81),Z2236,Z3488⟩,⟨Z652,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3937⟩,⟨Z952,(R (R Z1795 u97 97) u103 103),(R Z2751 u125 125),Z952⟩⟩,⟨⟨(R Z296 u66 66),(R Z1178 u119 119),Z2100,(R Z3015 u114 114)⟩,⟨Z512,(R u82 Z1329 82),Z2265,Z3632⟩,⟨Z709,Z1510,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u18 Z985 18),(R u98 Z1840 98),Z2795,(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1007 82),(R u45 (R u39 Z1866 39) 45),(R Z2804 u114 114)⟩,⟨(R u39 Z310 39),(R u32 Z1184 32),Z2117,Z3086⟩,⟨Z532,Z1343,Z2271,Z3641⟩,⟨Z719,(R u32 Z1516 32),(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1052,(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z384,Z1224,Z2170,Z3194⟩,⟨Z572,(R u32 Z1399 32),(R u45 Z2337 45),Z3848⟩,⟨(R Z799 u15 15),(R u32 Z1620 32),(R Z2670 u50 50),Z4063⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1083 18),(R u39 Z2017 39),(R (R Z2960 u123 123) u125 125)⟩,⟨Z406,(R Z1260 u17 17),(R u111 Z2214 111),Z3318⟩,⟨Z614,Z1440,(R Z2379 u109 109),Z3915⟩,⟨Z924,Z1754,Z2700,Z4158⟩⟩,⟨⟨Z244,Z1130,(R Z2062 u103 103),Z2992⟩,⟨(R u65 Z452 65),(R u18 Z1293 18),Z2250,Z3496⟩,⟨Z671,Z1481,(R u111 Z2466 111),Z3950⟩,⟨Z963,(R u34 Z1810 34),Z2767,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1011 82),(R (R Z1901 u97 97) u103 103),Z2875⟩,⟨Z332,Z1192,(R u34 Z2135 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z546,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u45 Z2283 45),Z3726⟩,⟨Z723,Z1534,Z2624,Z4034⟩⟩,⟨⟨(R Z165 u2 2),Z1059,(R u98 Z1949 98),Z2921⟩,⟨Z392,(R Z1232 u96 96),(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z593,Z1404,Z2345,Z3868⟩,⟨Z821,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2681,Z4123⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1103 82),Z2031,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z423 1),Z1267,Z2227,Z3327⟩,⟨Z618,(R Z1445 u96 96),Z2435,(R (R Z3919 u15 15) u79 79)⟩,⟨Z936,(R Z1770 u33 33),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4162⟩⟩,⟨⟨Z282,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u45 Z2076 45),Z2998⟩,⟨Z488,(R u18 Z1306 18),Z2255,Z3546⟩,⟨Z698,(R (R Z1497 u95 95) u125 125),Z2488,Z3957⟩,⟨(R Z967 u81 81),(R u98 Z1827 98),Z2782,(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1025,(R u34 Z1910 34),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨(R (R Z352 u79 79) u103 103),(R u32 Z1200 32),(R u98 Z2152 98),Z3112⟩,⟨Z558,Z1381,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3773⟩,⟨Z790,Z1546,(R (R Z2642 u119 119) u123 123),Z4047⟩⟩,⟨⟨Z175,Z1069,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z398,Z1236,(R u111 Z2197 111),Z3221⟩,⟨Z603,(R u32 Z1412 32),Z2369,Z3900⟩,⟨(R (R Z828 u79 79) u96 96),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z4138⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1113 82),Z2054,Z2969⟩,⟨(R u65 Z437 65),Z1274,Z2232,Z3445⟩,⟨(R u45 Z638 45),Z1455,Z2453,Z3934⟩,⟨Z949,Z1792,(R (R Z2747 u119 119) u125 125),Z4167⟩⟩,⟨⟨Z289,Z1167,(R Z2088 u33 33),Z3007⟩,⟨(R Z506 u66 66),(R u82 Z1323 82),Z2259,Z3560⟩,⟨Z704,(R u32 Z1502 32),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u18 Z974 18),(R u98 Z1837 98),Z2789,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1039,(R u98 Z1932 98),Z2904⟩,⟨Z363,Z1212,(R u98 Z2160 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z563 u79 79),(R (R Z1393 u95 95) u123 123),(R u45 Z2331 45),Z3813⟩,⟨(R u32 Z794 32),(R Z1550 u96 96),Z2647,Z4059⟩⟩,⟨⟨Z185,Z1076,Z2011,Z2947⟩,⟨Z402,Z1248,(R u111 Z2203 111),(R (R Z3225 u125 125) u128 128)⟩,⟨Z607,Z1428,Z2375,Z3909⟩,⟨(R u82 Z910 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2695 u114 114),Z4154⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1120 82),(R Z2058 u103 103),Z2978⟩,⟨(R u65 Z446 65),(R Z1285 u81 81),Z2240,Z3489⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3938⟩,⟨Z953,(R (R Z1798 u97 97) u103 103),(R (R Z2752 u119 119) u125 125),Z953⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1179 u95 95) u119 119),Z2106,(R Z3016 u114 114)⟩,⟨Z516,(R u82 Z1331 82),Z2266,Z3633⟩,⟨Z713,(R u32 Z1512 32),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),Z2799,(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1008 82),(R u45 (R u39 Z1867 39) 45),(R Z2805 u114 114)⟩,⟨(R u39 Z316 39),(R u32 Z1187 32),(R u34 Z2128 34),Z3087⟩,⟨(R Z534 u15 15),Z1355,Z2273,Z3651⟩,⟨Z720,Z1525,(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1053,(R u98 Z1943 98),(R Z2911 u128 128)⟩,⟨Z386,Z1227,Z2174,Z3195⟩,⟨Z575,(R u32 Z1400 32),(R u45 Z2339 45),Z3849⟩,⟨Z814,(R u32 Z1623 32),Z2678,Z4064⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1087 18),(R u39 Z2019 39),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z417 1),Z1262,(R Z2220 u123 123),Z3321⟩,⟨Z615,(R Z1441 u96 96),(R Z2380 u109 109),Z3916⟩,⟨Z926,(R u39 Z1763 39),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4159⟩⟩,⟨⟨Z275,Z1135,Z2064,Z2994⟩,⟨Z455,(R u18 Z1297 18),Z2252,Z3498⟩,⟨Z674,Z1490,(R u111 Z2468 111),Z3952⟩,⟨(R Z964 u81 81),(R u34 Z1813 34),Z2768,(R Z964 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1012 82),(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨(R (R Z348 u79 79) u103 103),(R u32 Z1196 32),(R u98 Z2145 98),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z547,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u45 Z2285 45),Z3742⟩,⟨Z777,Z1535,Z2630,Z4041⟩⟩,⟨⟨Z172,Z1063,(R u98 Z1950 98),Z2922⟩,⟨Z395,(R Z1233 u96 96),(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z595,(R u32 Z1406 32),Z2355,Z3895⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2682,Z4135⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1107 82),Z2051,Z2965⟩,⟨(R u1 Z424 1),Z1268,Z2229,Z3328⟩,⟨(R u45 Z627 45),(R Z1446 u96 96),Z2446,Z3923⟩,⟨Z937,Z1780,Z2733,Z4163⟩⟩,⟨⟨Z283,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u45 Z2077 45),Z3001⟩,⟨Z489,(R u82 Z1316 82),Z2256,Z3547⟩,⟨Z700,(R (R Z1499 u95 95) u125 125),Z2499,Z3958⟩,⟨(R Z969 u81 81),(R u98 Z1828 98),Z2783,(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1032,(R u34 Z1916 34),Z2897⟩,⟨Z353,(R u32 Z1202 32),(R u98 Z2154 98),Z3113⟩,⟨(R Z559 u79 79),(R (R Z1389 u95 95) u123 123),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3774⟩,⟨(R u32 Z791 32),(R Z1547 u96 96),(R Z2643 u119 119),Z4048⟩⟩,⟨⟨Z176,(R Z1070 u81 81),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z399,Z1239,Z2198,Z3222⟩,⟨Z604,(R u32 Z1413 32),Z2370,Z3901⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1735 98),Z2692,Z4139⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1114 82),Z2055,Z2971⟩,⟨(R u65 Z440 65),Z1277,Z2233,Z3473⟩,⟨(R Z639 u15 15),Z1464,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3935⟩,⟨Z950,(R (R Z1793 u97 97) u103 103),(R (R Z2748 u119 119) u125 125),Z950⟩⟩,⟨⟨Z293,(R Z1176 u95 95),Z2093,Z3010⟩,⟨(R Z509 u66 66),(R u82 Z1325 82),Z2261,Z3602⟩,⟨Z705,(R u32 Z1503 32),Z2525,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u18 Z981 18),(R u98 Z1838 98),Z2793,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1044 u17 17),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128)⟩,⟨(R Z377 u136 136),Z1214,(R u98 Z2161 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z564 u79 79),Z1394,(R u45 Z2332 45),Z3816⟩,⟨Z795,(R Z1552 u96 96),Z2652,Z4060⟩⟩,⟨⟨Z186,(R u18 Z1077 18),(R u39 Z2013 39),Z2948⟩,⟨Z403,Z1251,Z2205,(R (R Z3226 u125 125) u128 128)⟩,⟨Z611,Z1429,(R Z2376 u109 109),Z3912⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1746,(R Z2696 u114 114),Z4155⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1121 82),(R Z2059 u103 103),(R Z2989 u50 50)⟩,⟨(R u65 Z447 65),(R Z1286 u81 81),Z2241,Z3491⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u111 Z2462 111),Z3939⟩,⟨Z960,Z1799,Z2753,Z960⟩⟩,⟨⟨Z300,(R (R Z1180 u95 95) u119 119),(R (R Z2112 u97 97) u109 109),(R Z3017 u114 114)⟩,⟨Z521,(R u82 Z1332 82),Z2267,Z3635⟩,⟨Z715,(R u32 Z1513 32),Z2594,(R (R Z3976 u15 15) u79 79)⟩,⟨(R u82 Z998 82),Z1850,(R Z2800 u114 114),(R u82 Z998 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
