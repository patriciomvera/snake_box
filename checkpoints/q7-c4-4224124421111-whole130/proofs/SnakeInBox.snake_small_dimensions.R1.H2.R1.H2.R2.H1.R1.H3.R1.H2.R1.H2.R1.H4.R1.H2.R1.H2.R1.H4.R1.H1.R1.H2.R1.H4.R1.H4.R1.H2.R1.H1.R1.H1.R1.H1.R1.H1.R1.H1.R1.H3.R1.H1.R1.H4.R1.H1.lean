import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 786522) (lf 286731) (lf 286731)) (lf 90068884478223274941366282) (lf 62127843418129) (lf 66528306077785)) (node (lf 114910844559497) (lf 132503030833297) (lf 53332287332377) (lf 3350935)) (node (lf 1269787) (lf 31339772813337) (lf 57181517430822) (lf 10939990040)) (node (lf 105563922071696) (lf 1745097) (lf 139104396091565) (lf 11677491246))) (node (node (node (lf 4765048839) (lf 15704342629) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 63228026200147) (lf 68727329235005)) (node (lf 12013707411) (lf 63225610002451) (lf 1810525) (lf 3162451)) (node (lf 102814874558603) (lf 33539064487979) (lf 57731273269289) (lf 10469269532)) (node (lf 1482921) (lf 5973352521) (lf 132507057660081) (lf 12214599734))) (node (node (node (lf 221195) (lf 138554572243056) (lf 221195) (lf 221195)) (lf 3288719403) (lf 5973385237) (lf 3285391)) (node (lf 30238247673875) (lf 8929043885775664726162) (lf 139103053652125) (lf 3244397)) (node (lf 720662262378037388) (lf 35738222026781) (lf 1117024664621220008) (lf 138548935098396)) (node (lf 100616656707719) (lf 12175256454401242972170) (lf 134156727894226) (lf 131953878499386))) (node (node (lf 112709673787531) (lf 35737416605713) (lf 47834326425623) (lf 3211559)) (node (lf 100065692762246) (lf 1499191) (lf 106994141352965631956762658) (lf 100065222246416)) (node (lf 2214797329) (lf 35738222010401) (lf 68727060930667) (lf 1335397)) (node (lf 3825541129) (lf 15906480331) (lf 139104933028083) (lf 737347)))) (node (node (node (node (lf 1204359) (lf 16107044954) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 12396716465226405969936) (lf 66528238960728)) (node (lf 936845489248239752) (lf 132504104607889) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 6107144219) (lf 66524816023607) (lf 128108608413863) (lf 105563317338136)) (node (lf 352291) (lf 56630687899719) (lf 1135037413930401964) (lf 11677769774))) (node (node (node (lf 13355901063) (lf 16912449637) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 63228026183699) (lf 68726725247036)) (node (lf 14161207443) (lf 92487031319405306755432466) (lf 53332555816989) (lf 3211609)) (node (lf 102264984453258) (lf 32989308665898) (lf 108807751488355205353373736) (lf 102265050841116)) (node (lf 30239724216359) (lf 14027399367) (lf 132506990543024) (lf 131953610063926))) (node (node (lf 5033385995) (lf 97318524510375) (lf 14832804051) (lf 3178761)) (node (lf 47832447000599) (lf 3825639475) (lf 138553297830044) (lf 3228021)) (node (lf 990878240020267148) (lf 68723570860077) (lf 59380809351210) (lf 12215148598)) (node (lf 127005338427527) (lf 15772246155) (lf 133605831098546) (lf 12885450816))) (node (node (lf 918828891648401546) (lf 62126769446929) (lf 47834259308566) (lf 3244331)) (node (lf 88520954929301) (lf 30239992635415) (lf 133056343859362) (lf 9664380944)) (node (lf 6509830161) (lf 35738154827808) (lf 68727060930637) (lf 15704809578)) (node (lf 15637749927) (lf 14027432077) (lf 139104664576181) (lf 16241279043)))) (node (node (node (node (lf 1335443) (lf 827488) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 14027399313) (lf 136905574121688)) (node (lf 1812127763) (lf 8855301943827497320592) (lf 136354006204616) (lf 3342663)) (node (lf 6107127827) (lf 35737953542169) (lf 127558852591782) (lf 10201333784)) (node (lf 1400995) (lf 15503794375) (lf 62129722499121) (lf 133052584837166))) (node (node (node (lf 84122371432583) (lf 136354877866086) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 14228807826) (lf 16980541660)) (node (lf 86321931657363) (lf 102816485367955) (lf 68725987057749) (lf 3318163)) (node (lf 3394471143134332141580) (lf 102816351084699) (lf 136904835915977) (lf 10469720092)) (node (lf 56628540203047) (lf 15638077641) (lf 64329148424243) (lf 105565599039546))) (node (node (lf 13624254603) (lf 11812593830) (lf 16443449557) (lf 3326235)) (node (lf 5838659591) (lf 3825639445) (lf 53332287299617) (lf 3252619)) (node (lf 270359) (lf 35738221912093) (lf 130307900334251) (lf 12886237248)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 66528306159669) (lf 12885729344))) (node (node (lf 385041) (lf 106114751783081) (lf 48934106603545) (lf 3178809)) (node (lf 119307817394325) (lf 30239925518358) (lf 893029) (lf 126453501706256)) (node (lf 53330676293657) (lf 12953452704) (lf 110016824881924623227781164) (lf 16241680498)) (node (lf 1044931881915957384) (lf 8707854109071898132620) (lf 136905641074869) (lf 786518)))) (node (node (node (node (lf 188423) (lf 16241279072) (lf 188423) (lf 188423)) (lf 6862972516324592599178) (lf 1080978823225868432) (lf 136905574121688)) (node (lf 5570256915) (lf 32439284441139) (lf 50583642456138) (lf 3342667)) (node (lf 50031738707987) (lf 66524816023577) (lf 62129454243913) (lf 131951596797976)) (node (lf 1384611) (lf 1646665) (lf 62129655382064) (lf 105565330604086))) (node (node (node (lf 110512261243017) (lf 136355146301546) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 6241820755) (lf 3187075)) (node (lf 954862087250813074) (lf 133602945163411) (lf 68725987057693) (lf 3178857)) (node (lf 86322065875085) (lf 12550750362) (lf 132506789159081) (lf 128653330300956)) (node (lf 88859811120682653817520134) (lf 8560262142083443769480) (lf 63228495937586) (lf 12483035194))) (node (node (lf 909820593553113227) (lf 35737416622121) (lf 16443416725) (lf 3260709)) (node (lf 100615582834823) (lf 12148170901) (lf 53332220182560) (lf 85771570872336)) (node (lf 2214830105) (lf 95509714816837451367415836) (lf 129758144512170) (lf 737315)) (node (lf 7046766631) (lf 5436448781) (lf 68727597867061) (lf 133053792796736))) (node (node (lf 1187857) (lf 132504104607919) (lf 66526426882121) (lf 3178813)) (node (lf 972865490711134356) (lf 12282380438) (lf 57731273482279) (lf 136349106503696)) (node (lf 106113677893777) (lf 680003) (lf 139104127639757) (lf 16912769148)) (node (lf 32438747488267) (lf 13960298694) (lf 1117027414004367540) (lf 16107044950))))) (node (node (node (node (node (lf 286739) (lf 827482) (lf 286739) (lf 286739)) (lf 90068884532266470469812234) (lf 62128917192777) (lf 66528306077753)) (node (lf 114910844690577) (lf 106114751733905) (lf 66526963769417) (lf 3178821)) (node (lf 1946378259) (lf 66524279136309) (lf 56631426072614) (lf 95667712540696)) (node (lf 105563922038928) (lf 1745101) (lf 132507057627309) (lf 11677646894))) (node (node (node (lf 10134560903) (lf 16107044965) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 63228026216531) (lf 68727262249052)) (node (lf 14161191059) (lf 63225878437907) (lf 53332555817045) (lf 3277139)) (node (lf 85772310036618) (lf 33539064487963) (lf 66528037642313) (lf 10940022812)) (node (lf 1482925) (lf 7047094345) (lf 132506789224625) (lf 12214640694))) (node (node (node (lf 352267) (lf 136355683172466) (lf 352267) (lf 352267)) (lf 3288719399) (lf 7852499029) (lf 3293443)) (node (lf 3691192343) (lf 8929061900174174208146) (lf 138553297895628) (lf 3309933)) (node (lf 8117288054694580748428) (lf 68723839311931) (lf 1925227) (lf 11677319203)) (node (lf 127005875314855) (lf 12175328511995280900106) (lf 134156727894194) (lf 133053390143546))) (node (node (lf 112710479093899) (lf 62126769446957) (lf 48384350765126) (lf 3309863)) (node (lf 1253401) (lf 31339772796967) (lf 106994141370980030466244642) (lf 102264245534736)) (node (lf 4362346521) (lf 35738221944865) (lf 62129722712109) (lf 15435874339)) (node (lf 7046897705) (lf 13758980237) (lf 136905641320661) (lf 786499)))) (node (node (node (node (lf 1335431) (lf 16241279066) (lf 1335431) (lf 1335431)) (lf 102815948431499) (lf 16174948557) (lf 66528238960696)) (node (lf 936845490254913676) (lf 7084346957107568115856) (lf 103972048137830297449857048) (lf 3342661)) (node (lf 32437539397651) (lf 31339772715033) (lf 127008828350631) (lf 10201096216)) (node (lf 417827) (lf 56630687883271) (lf 1135039063399170220) (lf 126455514972206))) (node (node (node (lf 13356032135) (lf 128658296356966) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 102157552558725185994768402) (lf 139104664527069)) (node (lf 12013756563) (lf 102816619602099) (lf 68725718605909) (lf 3293529)) (node (lf 1286173) (lf 32989308665882) (lf 136905372803303) (lf 105563585773596)) (node (lf 56628003282983) (lf 14564270279) (lf 132506722107568) (lf 133053121708086))) (node (node (lf 5033517067) (lf 96768768688294) (lf 16443416787) (lf 3244303)) (node (lf 3691175955) (lf 4094074931) (lf 53332555800657) (lf 3277173)) (node (lf 990879889489035404) (lf 68723570860061) (lf 59380809154602) (lf 12482723875)) (node (lf 127005875298439) (lf 128656552321162) (lf 2007157) (lf 12885606464))) (node (node (lf 918828892453707914) (lf 106114751783085) (lf 1777753) (lf 3162419)) (node (lf 119307280507029) (lf 30790016974886) (lf 133056612294818) (lf 9664413712)) (node (lf 6510092321) (lf 35737886392352) (lf 68727060930605) (lf 16107044899)) (node (lf 11879653513) (lf 15906611405) (lf 134706483601589) (lf 16643981379)))) (node (node (node (node (lf 89070240874630) (lf 15435874400) (lf 89070240874630) (lf 89070240874630)) (lf 129205167055019) (lf 16174948497) (lf 16712106216)) (node (lf 3422740499) (lf 8855301943827497287824) (lf 119311240331416) (lf 3162443)) (node (lf 3959644171) (lf 66524816023605) (lf 127008761233574) (lf 10201374744)) (node (lf 1466531) (lf 13490512007) (lf 62129454063665) (lf 136351119769646))) (node (node (node (lf 92919001325703) (lf 138553901154406) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 16242073746) (lf 16980476124)) (node (lf 99516339626131) (lf 133603213615283) (lf 53332555767837) (lf 3162467)) (node (lf 88521223397525) (lf 102816283967642) (lf 136904835915945) (lf 10469769244)) (node (lf 56628003266567) (lf 15638143177) (lf 63779392733266) (lf 12482797626))) (node (node (lf 11476885643) (lf 11745444006) (lf 14564368533) (lf 3178789)) (node (lf 5838921751) (lf 7852204085) (lf 53332488683600) (lf 3187075)) (node (lf 221207) (lf 68723839311917) (lf 130307900137643) (lf 1335363)) (node (lf 1384489) (lf 7315497035) (lf 68727329415253) (lf 126456722931776))) (node (node (lf 385035) (lf 97318524493969) (lf 53332287348809) (lf 3211577)) (node (lf 119307280490633) (lf 100617327796375) (lf 958565) (lf 128652524994576)) (node (lf 53330676293649) (lf 12953452704) (lf 139104396091627) (lf 16643981347)) (node (lf 1400875) (lf 1712331) (lf 139104664330421) (lf 827478)))) (node (node (node (node (lf 319495) (lf 16643981408) (lf 319495) (lf 319495)) (lf 8633859947400709554314) (lf 1728595) (lf 2072701)) (node (lf 5570453523) (lf 63225878454323) (lf 50583642456090) (lf 3178833)) (node (lf 50031738707979) (lf 94300641405253634983526424) (lf 62129454243881) (lf 133051108442136)) (node (lf 1417379) (lf 5436416071) (lf 62129386946608) (lf 12214362166))) (node (node (node (lf 900812294115631238) (lf 138554169589866) (lf 900812294115631238) (lf 900812294115631238)) (lf 1062946280693907596) (lf 7852433491) (lf 3195139)) (node (lf 954862087519248530) (lf 133603213598867) (lf 68725718556701) (lf 3309929)) (node (lf 121506572230805) (lf 102816283967642) (lf 136904835670185) (lf 131951865233436)) (node (lf 100617059377319) (lf 1663051) (lf 134706483716307) (lf 12483076154))) (node (node (lf 1155085) (lf 35737416622097) (lf 48934106587207) (lf 3309861)) (node (lf 83573018345606) (lf 16443154611) (lf 1859683) (lf 9663963152)) (node (lf 2214830097) (lf 95509714830349899516968988) (lf 129758144315562) (lf 1335386)) (node (lf 3825606697) (lf 7315628109) (lf 112434528969722038816768052) (lf 136352327729216))) (node (node (lf 5436219409) (lf 132503030849681) (lf 48934106505241) (lf 3277117)) (node (lf 972861642219094152) (lf 12282282134) (lf 56631493189671) (lf 138548129792016)) (node (lf 106113677861009) (lf 811075) (lf 139104127639725) (lf 100067235512366)) (node (lf 58827831894059) (lf 1712209) (lf 1135041812513849524) (lf 16241279062))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874394) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082665643) (lf 53331750363153) (lf 66528305946681)) (node (lf 792721505079361672) (lf 132504104607913) (lf 53332287234073) (lf 3195205)) (node (lf 1946378251) (lf 35737953558569) (lf 128108608643271) (lf 100065759117336)) (node (lf 1335331) (lf 14228750536) (lf 139104127393965) (lf 11677679662))) (node (node (node (lf 11208302727) (lf 16241279077) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 50033618214931) (lf 68727262249020)) (node (lf 10403111059) (lf 92484965266054652776169490) (lf 53332555817037) (lf 3293523)) (node (lf 102265051635858) (lf 33539064422427) (lf 66528037642281) (lf 95667980976156)) (node (lf 98967590600866) (lf 5436416009) (lf 132506990739664) (lf 126456051843126))) (node (node (node (lf 614411) (lf 138554706460786) (lf 614411) (lf 614411)) (lf 3154468903) (lf 6241820693) (lf 3326211)) (node (lf 5838675991) (lf 8929061901273685835922) (lf 121510263619740) (lf 3342701)) (node (lf 990879889489084564) (lf 68723570860085) (lf 59930565173323) (lf 11678277678)) (node (lf 100617059360903) (lf 15772262603) (lf 134156727763122) (lf 136351925076026))) (node (node (lf 95118293082253) (lf 35737416572945) (lf 48384350765078) (lf 3326247)) (node (lf 3246879176145877778452) (lf 31339772796951) (lf 133606435250403) (lf 105562780467216)) (node (lf 6509830169) (lf 35738154893360) (lf 68726792478797) (lf 15436374118)) (node (lf 11879653543) (lf 14832771277) (lf 136905641320629) (lf 15704342595)))) (node (node (node (node (lf 1204363) (lf 16643981402) (lf 1204363) (lf 1204363)) (lf 129205167038635) (lf 14027432081) (lf 66528238829624)) (node (lf 936845490254913672) (lf 8855301943827497320616) (lf 136903762026649) (lf 3162439)) (node (lf 50031738724379) (lf 66524279136297) (lf 127558852821190) (lf 10201251864)) (node (lf 811043) (lf 12027664485213765386246) (lf 1974385) (lf 128654538260526))) (node (node (node (lf 891803995751907463) (lf 131956831289446) (lf 891803995751907463) (lf 891803995751907463)) (lf 7315365933) (lf 102158438020455122562727954) (lf 139104597410012)) (node (lf 14161240211) (lf 100617462112403) (lf 68725718605901) (lf 3244381)) (node (lf 51131384569883) (lf 32989308600346) (lf 132506789404873) (lf 10469531676)) (node (lf 56628540153895) (lf 15638012103) (lf 1990771) (lf 136351656640566))) (node (node (lf 10403029131) (lf 96768768688294) (lf 14295916693) (lf 3293463)) (node (lf 5838659603) (lf 7852171315) (lf 53332555800609) (lf 3309941)) (node (lf 2214813719) (lf 35738221977629) (lf 58830449360938) (lf 12483584058)) (node (lf 6715398561535624495238) (lf 1679437) (lf 68727597867123) (lf 12885639232))) (node (node (lf 139275) (lf 97318524526737) (lf 53332287348821) (lf 3277107)) (node (lf 119307817394327) (lf 30790016974870) (lf 827491) (lf 9664462864)) (node (lf 35736342732817) (lf 1581232) (lf 110016382146554406048989228) (lf 16107462768)) (node (lf 15637815465) (lf 14832738445) (lf 139104933028053) (lf 16912449603)))) (node (node (node (node (lf 1105927) (lf 15704342624) (lf 1105927) (lf 1105927)) (lf 129204361715851) (lf 132505178579089) (lf 16712106200)) (node (lf 5570224147) (lf 8855301943827363070096) (lf 51133398278219) (lf 3244363)) (node (lf 6107127819) (lf 35737953443865) (lf 1908841) (lf 126454038577176)) (node (lf 1859747) (lf 15503777927) (lf 62129655578704) (lf 138550143057966))) (node (node (node (lf 92919001391241) (lf 131957099724906) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 1744981) (lf 139104597410012)) (node (lf 99516339658901) (lf 102816619585683) (lf 68725987057741) (lf 3309923)) (node (lf 88521223397517) (lf 12550815914) (lf 136905372803273) (lf 10469810204)) (node (lf 56628540137479) (lf 14564270217) (lf 63779392733234) (lf 12482953274))) (node (node (lf 13624369291) (lf 1450033) (lf 16443482325) (lf 3195173)) (node (lf 84023517546404981246148614) (lf 4094074901) (lf 53332488683552) (lf 3219847)) (node (lf 2147696662) (lf 68723839311901) (lf 129207851638955) (lf 704547)) (node (lf 3288670247) (lf 6241787981) (lf 68727329415221) (lf 128655746220096))) (node (node (lf 385031) (lf 132503030849705) (lf 66526963769431) (lf 3277113)) (node (lf 720660063086346376) (lf 100617260679318) (lf 1892455) (lf 131951059927056)) (node (lf 88521223381137) (lf 581699) (lf 132507057873101) (lf 16644333688)) (node (lf 32438747504683) (lf 1712327) (lf 1135043461982863572) (lf 15435874390)))) (node (node (node (node (lf 581639) (lf 16912449632) (lf 581639) (lf 581639)) (lf 8633913990596238000266) (lf 50033618231379) (lf 68727329366109)) (node (lf 10134659219) (lf 32439284424723) (lf 50583642390554) (lf 3211601)) (node (lf 85232590957988797898440714) (lf 94300641436780481642561560) (lf 66527500755017) (lf 136349643374616)) (node (lf 1482915) (lf 5973286983) (lf 132507057856721) (lf 12214517814))) (node (node (node (lf 900812294652502150) (lf 133057014022256) (lf 900812294652502150) (lf 900812294652502150)) (lf 1433647) (lf 6241853525) (lf 3227907)) (node (lf 1237015) (lf 6863008549520194945170) (lf 105181121517887267174711324) (lf 3342697)) (node (lf 121506572230797) (lf 35738222026805) (lf 1080992019110232232) (lf 133051376877596)) (node (lf 96218610196615) (lf 58829979623499) (lf 134706483716275) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 62126769446959) (lf 48934106587159) (lf 3326245)) (node (lf 100065759912082) (lf 16443154581) (lf 63229100089443) (lf 10939924496)) (node (lf 4362346525) (lf 1581121) (lf 129207784521898) (lf 786467)) (node (lf 3288670217) (lf 14027432139) (lf 112434676543674628493180980) (lf 138551351017536))) (node (node (lf 2951695242168969035784) (lf 106114751766673) (lf 66526426882073) (lf 3309885)) (node (lf 972865490711134344) (lf 100617260679318) (lf 57181517660230) (lf 85772107743256)) (node (lf 88521156264080) (lf 11953940565911115726914) (lf 130307900154029) (lf 102266258800686)) (node (lf 58827831861259) (lf 62128917192781) (lf 1135043461982617780) (lf 16643981398))))) (node (node (node (node (node (lf 1138823) (lf 15704342618) (lf 1138823) (lf 1138823)) (lf 96218878664843) (lf 62128917192721) (lf 66527500640313)) (node (lf 936836693155217544) (lf 132503030800529) (lf 66526963769369) (lf 3227973)) (node (lf 3959660571) (lf 35737953558553) (lf 128108608643239) (lf 102264782405656)) (node (lf 319523) (lf 1630279) (lf 1080994218401956012) (lf 11677728814))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 63227757748243) (lf 68727262117948)) (node (lf 12013723795) (lf 92487031301390908245950482) (lf 68725987057755) (lf 3342675)) (node (lf 102265051635850) (lf 32439015923739) (lf 108807751456828358694338600) (lf 100066027552796)) (node (lf 1368103) (lf 5973286921) (lf 132506990739632) (lf 128655075131446))) (node (node (node (lf 2885902347) (lf 138555109113976) (lf 2885902347) (lf 2885902347)) (lf 26391433527334) (lf 14564368595) (lf 3350935)) (node (lf 47830433718279) (lf 1482805) (lf 138553297895580) (lf 3285391)) (node (lf 990879889489084556) (lf 33539064438813) (lf 59380809351242) (lf 12214255651)) (node (lf 127005875364007) (lf 13758980235) (lf 1099011914909499570) (lf 138550948364346))) (node (node (lf 112710479126669) (lf 62126769446953) (lf 48384350666774) (lf 3162411)) (node (lf 3246879176145877778440) (lf 31339772698647) (lf 128658297348258) (lf 9664225296)) (node (lf 4362346513) (lf 35738154893344) (lf 68726792478765) (lf 15704342563)) (node (lf 11342766217) (lf 15906513101) (lf 139104664576213) (lf 16107044931)))) (node (node (node (node (lf 1335435) (lf 16912449626) (lf 1335435) (lf 1335435)) (lf 129204227498123) (lf 16174948553) (lf 66527433523256)) (node (lf 1812111379) (lf 8855234388183685070992) (lf 136903761928345) (lf 3211591)) (node (lf 3959644179) (lf 66524279136281) (lf 127558852821158) (lf 10201284632)) (node (lf 1368227) (lf 12027736542807803314182) (lf 62129722695761) (lf 131953073193006))) (node (node (node (lf 9740205152083657170950) (lf 133056342933606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686315) (lf 133604958691475) (lf 16980541676)) (node (lf 14161436819) (lf 133602945179827) (lf 68725718605853) (lf 3293533)) (node (lf 3394471143134332141588) (lf 32438948806682) (lf 132506789404841) (lf 10469687324)) (node (lf 30239724199943) (lf 14564335817) (lf 64329148555315) (lf 138550679928886))) (node (node (lf 11476770955) (lf 11812593834) (lf 14832836821) (lf 3244315)) (node (lf 3691175943) (lf 4094107701) (lf 53332555735073) (lf 3342709)) (node (lf 270363) (lf 68723839311925) (lf 130307900334283) (lf 12885426211)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 66528306159701) (lf 12885688384))) (node (node (lf 139271) (lf 132503030849709) (lf 66526426882133) (lf 3309875)) (node (lf 119307280507017) (lf 30790016876566) (lf 860261) (lf 9664503824)) (node (lf 53330676293661) (lf 1581216) (lf 110016824868412175078228012) (lf 16241279011)) (node (lf 15637749897) (lf 15906480269) (lf 139104933028021) (lf 737366)))) (node (node (node (node (lf 73735) (lf 16107044960) (lf 73735) (lf 73735)) (lf 129205167022219) (lf 132505178546321) (lf 16712007896)) (node (lf 3422773267) (lf 1466419) (lf 51133398278171) (lf 3293515)) (node (lf 6107389979) (lf 66524816023593) (lf 66528037642343) (lf 128653061865496)) (node (lf 10773348927599370633250) (lf 126457260597382) (lf 62129655578672) (lf 102266795671606))) (node (node (node (lf 110511187435657) (lf 133056611369066) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 5973385299) (lf 3162371)) (node (lf 117108525703317) (lf 133603213631667) (lf 53332555702301) (lf 3342691)) (node (lf 121506840682651) (lf 12550815898) (lf 136905372803241) (lf 126454307012636)) (node (lf 88858040197222780681601030) (lf 15638012041) (lf 63779392602162) (lf 12482986042))) (node (node (lf 13624500363) (lf 35737416622125) (lf 14832803989) (lf 3227941)) (node (lf 100615582834835) (lf 7852236853) (lf 53332488618016) (lf 83572547584016)) (node (lf 1318945) (lf 95507501207548606221221916) (lf 129758144512202) (lf 1335382)) (node (lf 3825541159) (lf 7315529805) (lf 68727597867093) (lf 131954281152576))) (node (node (lf 1215997189231296518) (lf 106114751783057) (lf 53332287348761) (lf 3309881)) (node (lf 7969714099905612644488) (lf 12282380454) (lf 57731273482311) (lf 133050571571216)) (node (lf 106113677893785) (lf 614467) (lf 132507057873069) (lf 16912449571)) (node (lf 58827831877675) (lf 1663175) (lf 1135043461982863540) (lf 15704342614)))) (node (node (node (node (lf 4764917767) (lf 15435874405) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 63227757764691) (lf 68727329366077)) (node (lf 10403094675) (lf 63225878470707) (lf 50033282596890) (lf 3244369)) (node (lf 102814874558611) (lf 1531963) (lf 66527500754985) (lf 138548666662936)) (node (lf 1417385) (lf 7047028807) (lf 132507057856689) (lf 12214550582))) (node (node (node (lf 1138699) (lf 136355548954736) (lf 1138699) (lf 1138699)) (lf 26941189349415) (lf 7852466261) (lf 3260675)) (node (lf 1677910035) (lf 8929061901273753084066) (lf 139103053717661) (lf 3178861)) (node (lf 121506840682645) (lf 35738222026797) (lf 1117020816129196200) (lf 136349911810076)) (node (lf 127005338443943) (lf 58829979607051) (lf 134706483585203) (lf 128655343566906))) (node (node (lf 95117487743115) (lf 62125695688721) (lf 48934106488855) (lf 3162407)) (node (lf 100065759912070) (lf 134152566751380) (lf 106993846205060452603936802) (lf 95667175669776)) (node (lf 6509830173) (lf 35738222010417) (lf 1941613) (lf 1335392)) (node (lf 7046832169) (lf 14832738507) (lf 112434676557187076642734132) (lf 704579))) (node (node (lf 114910844559501) (lf 132504104607917) (lf 66526963769429) (lf 3326269)) (node (lf 972865490711117960) (lf 35737953558581) (lf 57181517660198) (lf 10200834072)) (node (lf 105563922071704) (lf 1679561) (lf 139104396091597) (lf 105564793733166)) (node (lf 90067113590792198824411146) (lf 53331750395921) (lf 2039929) (lf 16912449622))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfa424c4f10add 0x1b9212fc25f04d2 0x97e12f86df04ba 0x212e0c3818d09fd) (w 0x206a426c3af0709 0x552427c8130a2e 0x1f140b58851822e 0x40419b4853901a)) (q (w 0x215e08b87b890ab 0x182242cc16b09b1 0x101c378485b8a2e 0x1ac432d485d905a) (w 0xdf442fc1970d12 0x218e0f4854090c3 0x219620684110709 0x195c433c6d10d81))) (q (q (w 0x1a1a434c1970ade 0x15be1be856f10ce 0x91a433c21304a5 0x7cc19c486b8362) (w 0x71417d486d8202 0xdaa438c0d910df 0x12a439d487384ba 0x34c42848759012)) (q (w 0xbe243cc16b10ef 0x2f417c487b81ae 0x5ac0b386ec90fb 0x2206303859a90ff) (w 0x4a441c36b09b2 0x19aa442c1930576 0x65c15386530da6 0x19ae18482ea854f)))) (q (q (q (w 0x221e1d685090a7d 0x1892444c34306c9 0x93a445c5d9068a 0x223e104888d84de) (w 0x1692448c2330c5d 0x71c28748938ae6 0x225e2f085c4912b 0x4a44cc5730aad)) (q (w 0x1d6c009489b8eae 0x1edc08f81210eb7 0x227e3bc8012913b 0x4a3a8c7510025) (w 0x1d34009475f8ebe 0x18cc11b83708e9b 0x49c00681249143 0x49e14b832a824b))) (q (q (w 0x4a451c0a501c1 0x9ac1b847498e92 0x1e7418487fc914b 0x11d43d648a78f96) (w 0x692454c7a10f3a 0xc2440d48ab83d2 0x1952456c7a10f9e 0x19ce0cb86730daa)) (q (w 0x196415486410cd9 0x1d5e3ab81a48c83 0x692457c68306f9 0x191c32e47798ef2) (w 0xb4442f4647832e 0x84412942d186fa 0x217e2f086148cbb 0x22c61b6822f0669))))) (q (q (q (q (w 0x185430b85e51155 0x14c19a48ab831e 0x1d7a45ac3371167 0x93245bc7870422) (w 0x84c2ad48b98426 0x22f613c836c9177 0x156245fc5e10b85 0x71c12848c189ca)) (q (w 0x20cc29588409187 0x231e2f08610918b 0x23263fc852b0fe9 0x94a465c1c70a21) (w 0x108c40248cd838e 0x1d02417c82f119f 0xda2468c3430682 0x19cc18d48d386aa))) (q (q (w 0x1d140094673904e 0x115c09d80ba91ab 0x137440a48d7813e 0x236e16c80ba91b3) (w 0x237639981091001 0x73a46fc211049d 0x7a42d541cf831e 0x169c1d8853e91c3)) (q (w 0x9c412848e38b52 0xad417c48e58376 0xecc2d548e781ae 0x11d43c948e9875e) (w 0x12bc40048eb8f06 0x162a476c733103a 0xe0c20c48ef87ce 0xcdc3dc48f18702)))) (q (q (q (w 0x23d612d836a91e7 0x21247bc0710f0d 0xf9c2c448f9809e 0x23f62d585a711f7) (w 0x23fe3cf81b11009 0x18da480c205049d 0x1432989038da6 0x14543054905832e)) (q (w 0x242622980ba920f 0xbd2485c3b50075 0x18dc002490d852e 0x172c31246378c72) (w 0x243e2e685b68c73 0x1c72488c22f0439 0xdb2489c3070612 0x7ec3c94915850a))) (q (q (w 0xc243bf49178f8a 0x103c1c249198ef6 0x24762e686269237 0x1572274c19509d1) (w 0xdaa48fc05300aa 0x15cc2ac49218612 0x24962e585b49247 0x1312493c5cb0c59)) (q (w 0x9a440b492988aa 0x24b6109824e9257 0x166a497c5cb0c61 0x15cc3164931880e) (w 0x24d616d86309267 0x24ba49bc0710dd9 0x79412749398942 0x24f614f832a9277)))))) (q (q (q (q (q (w 0x24fe2af85cb0c5d 0x16924a0c55f0c65 0x115431949438a5a 0x1a8636986a0928b) (w 0x18c2349c6d30d25 0x96c37a49478bda 0x8f412e89498f1e 0x252612f89489297)) (q (w 0xbe24a6c5610c51 0xc3c3ed494f852e 0x254e1c8850c92a3 0x1caa4aac5610b31) (w 0x113c1c249578696 0x173430887da92b3 0x68c14a495b8b96 0x16a40f6853e92bb))) (q (q (w 0x11241c2495f8b4a 0x258e23e860c92c3 0xa46149819f0521 0x185a149c51512b5) (w 0x7b430b495b8a2a 0x259e10a825292cb 0x143a4b4c4f90b2d 0x1c04009496b839a)) (q (w 0x1448186828e03 0xa74482468386fa 0x66400949038532 0x25b626d85c28333) (w 0x18b24b7c2b70675 0x6c43fa497188a2 0x1fbc086872e92e7 0x131c1c184c892eb)))) (q (q (q (w 0x132620384d8898f 0x13524bbc4550b81 0x1c4370497988ee 0x18c43ca497b8ef6) (w 0x1906320819692fb 0x17224bfc0c502a9 0xab417c4981856e 0x26162e6860c9307)) (q (w 0x14424c3c4a70931 0x17024c4c3b10752 0xd541b3498b89ca 0x263e1f58588931b) (w 0x170428a85cb0c11 0x15842a349918a1a 0x265629585aa9327 0x12724cbc17706dd))) (q (q (w 0x10743414999822e 0x14542d5499b884a 0xc641b5860f04aa 0x169411b898e933b) (w 0x81c0d2498f8b56 0x267e0e481bf0026 0x23a42d385830709 0x268e16d83349343)) (q (w 0x12724d2c10702a9 0x24ec12949a7894e 0x191434086989277 0x155a34cc0050786) (w 0x170a4d4c3c50af2 0x100c2ca49ab856e 0xf242ae49ad8a32 0x26c60848154935f))))) (q (q (q (q (w 0x13624d9c3fb07f1 0xdbc3bf49b587f6 0x26e625484d4936f 0x1624ddc0d302a9) (w 0x85c4b749bd80ba 0x70c297850e92df 0x27061418372937f 0x270e0ab816b136d)) (q (w 0x188a4e2c4a109a9 0x12e426a49c7894e 0x25f6253897c9393 0x1c0c3c2816509aa) (w 0x11ac246844f0f0e 0x1e524e5c5e30c2a 0x27362e585e7138e 0x13524e7c1c105f5))) (q (q (w 0x12844be49d1894e 0x25f44e184d492fb 0x1e143c388eb139a 0x1a2c1be497d8abe) (w 0x273601880f48d17 0x25f24e9c0d308cd 0x1674308497d9396 0x275610b88849397)) (q (w 0x275e15e800d0431 0x246436f817b06e5 0x165c307840704aa 0xc3c17649d98b2a) (w 0x5c426a49db8192 0x277e0b5877e93bb 0xdca4f0c34b0655 0x4a4f1c4d502ae)))) (q (q (q (w 0x11ac30b49e58572 0xa417d49e78a2a 0x172c31149e98056 0x27b63ca85c113d7) (w 0x277e26a89e313bd 0x184c235853d03da 0x276438149e38c2a 0x1e4c475851713b6)) (q (w 0x1dec3c7878313c6 0x129c4f685bd0f16 0xfe24ecc2970f2a 0x55c42849db872e) (w 0x266c3bf80d106de 0x127424d83430096 0x45c4d68629065e 0x1e243a187810f06))) (q (q (w 0x276415b877d094e 0x1e3c1e6855f052e 0x15e43ca85750f16 0x17124ecc97d070a) (w 0x157c25389d913d6 0x25f41c285790f2a 0xbe401381ce93b3 0x45c19749e385ee)) (q (w 0x1e144ec878693db 0x70c4ea89d693b3 0x14cc286850f0056 0x157416d81a50bfa) (w 0x276427285c10b92 0xe141f085790afa 0x1c924bec74512fa 0x27560ab815f0286))))))) (q (q (q (q (q (q (w 0x23ac4ebc5cb0c29 0x275426a862308d6 0x10c425380ad0146 0xe0c4be855f0f0a) (w 0x15e43ca83ef07d6 0x162c11b89de93ab 0x1b324ecc61b094e 0xdf42ee86890d62)) (q (w 0x182430783fd05a6 0x276428b89ad0b2a 0x1e1430a879311d6 0xe1421a84470896) (w 0x16b43c4878113aa 0x1e3c3c5897d0abe 0x276628b84fc93ab 0x18524eac9d50f0d))) (q (q (w 0x15d41c2844b088e 0xdca4efc97d13aa 0x1dfc36f89ef8512 0x27c60ab816b02d2) (w 0x277c4f9c8eb09aa 0x15cc3ca8785094e 0xbe24eac78713aa 0x14cc30b49df8152)) (q (w 0x14cc0e1850e93eb 0x179415785c293ef 0xe14224863093f3 0xdf24fdc5790bc2) (w 0x172c4e346878d0e 0x25f44fd87950abe 0x15741dd849893fb 0x10c41c1858b0466)))) (q (q (q (w 0x106c4fe85c3015e 0x1e5425389d509ca 0xbb24fdc97d13f6 0x27ec3c349fd81a6) (w 0xe5428949fb8f0a 0x1434431851293ff 0x1e0c475846290c7 0x218c1c3897d0836)) (q (w 0x1e1c4ea84e513f6 0x2806295861093f7 0x28043c384a713e5 0xe14223844b0f0a) (w 0x27ec2b985750f2a 0x18b24bec9d512fa 0x270c26b49d58bc2 0x57c26a49f3894e))) (q (q (w 0x280e0f4853c93f7 0xabc2e24a058c2e 0x27ac30a4a078bca 0x282e1c383f89413) (w 0x188c506c5cb0c25 0x13f2507c5150b1e 0x27cc1fd8a0f1416 0x1e1c253878b0f1e)) (q (w 0xe141e2855709b6 0x18ba4f9c78512fa 0x27cc3ca8a0f8bc2 0x1a241be49f392fa) (w 0x172c26d85c08d13 0x284628b885b09fa 0x17042e482db0bf9 0x2856250862c9427))))) (q (q (q (q (w 0x134c42d84a1124d 0x15be115856e924f 0x1b7c50bc40d07f1 0x13545088169070e) (w 0x1e4c3c584a7078a 0xe1c4d989268dbf 0x1b7c3ca83c51422 0x1e4c3c7878b11d6)) (q (w 0x25f41c289f30f0e 0x76429446df8f0a 0x18520ecc4fd0a06 0x26ce26a892788d6) (w 0x6944f889f38bca 0x16942d48537045e 0x129c1e2840b0ab6 0xe1436f8a0f0f2a))) (q (q (w 0x28463c3874512fa 0x25f4508840b12bd 0x1b7e3c286df070a 0x1854235816509a9) (w 0x178c30a848d0e06 0x1c0e3c386df094e 0x25f4381862f0f29 0x1c0e3c286df0bc6)) (q (w 0x28463c5885b0f1d 0x2866253816b09a9 0x274450c8157136d 0x12fc4fd8724936f) (w 0x26dc3ca862d0942 0x1c0c3c2878711d6 0x692392c97d0dbe 0xfec26949b784fe)))) (q (q (q (w 0x1e142538a1112be 0x179c3ca878711d6 0x1c0c3c987250b96 0x135a36fc97d0dbe) (w 0x128426b4703894e 0x27ee28a85a68e4b 0xae40cf854112d5 0xe5444280130432)) (q (w 0xf141c2496b90c6 0x15c3a2896a9433 0xe544f2891892d7 0x1d1447589910c1a) (w 0x1e4c2e085cb0b92 0x264429789b69323 0xfdc1f9850d0b52 0x15c3a285e312d6))) (q (q (w 0x17042e482db1182 0x1b7c4be84e50aae 0x13942ab8a190f0e 0x169236fc6df12fa) (w 0x28443c947458a56 0xbe401382f692d7 0x236e05088da9323 0xb0a273c19509cd)) (q (w 0x63c0e642c38326 0x13ae0ca84ea839b 0x862160c1930581 0x64410e42198322) (w 0x86e0c8821a843b 0xb120e8c18f03a1 0x64c15f42c58326 0xaf60c982bc857f)))))) (q (q (q (q (q (w 0x24424a4c35d1291 0x62410049118322 0x177627985dc8403 0xf021e1c3770785) (w 0x62410143c186ee 0x149e27785268407 0x177a294c4ef0a51 0x13cc2ed45df89e6)) (q (w 0xaa60c582a88bb7 0x6da152c18b0549 0x13c42b841b7830e 0x15b6278856c8ae3) (w 0x10aa216c3790859 0x6240ff442b86f2 0x6e60c381b883ff 0xe321c7c375071d))) (q (q (w 0x634270438d86ea 0x137e0c684de89c3 0x273a271c18d09c5 0x62c15349b781b2) (w 0x19ce3b98672854f 0x1a624cfc191133d 0xde44cd469986ee 0x190e32180049337)) (q (w 0x12322c6450009 0x18f4002463b8c76 0x1631f80048c7b 0x65a31fc653032d) (w 0x195c0cb46538caa 0x195e32c81968cab 0xdf20cbc65b032d 0x1b4c359437d8d0a)))) (q (q (q (w 0x196e369868c8cb3 0x199a32fc6d30cbd 0x1b5431d46678da6 0x194e36a86528c77) (w 0x1b221bec6d506f9 0x1b4431e46858da2 0x195636886548c7b 0x12343c6d10d0d)) (q (w 0x1b1c32b40058d8e 0x1936358864c8caf 0x1a92346c6b10d2d 0x1ac435546978d62) (w 0x1aae35886ae8d4b 0x1a22321c6b10c85 0x1a0432846898d62 0x199634086648ca3))) (q (q (w 0x191233fc6810cfd 0x63c00946458d02 0x6760ce8012831f 0x4a0cac1950025) (w 0x6440094185830a 0x64e0c980128323 0x4a0cdc19b0025 0x1d8400946818ea6)) (q (w 0x1ac63b280128d5f 0x4a359c7710025 0x1c8c00946c78eda 0x1b463ba80128d93) (w 0x4a369c7690025 0x2c0d240138dba 0x3e00781a48017 0x1382008c0110349))))) (q (q (q (q (w 0xdec26f41a586f6 0x13861bd84e289bf 0x137a0d2c4ed0349 0x13b427044df89da) (w 0x138e0f4888689c3 0x1b5623c846f0d11 0x64a36ec10d13c1 0x25fa391c00f0016)) (q (w 0x2bc2e14753822e 0xe8443047618862 0x147428f88608ecb 0x1db6029821a8ed3) (w 0x126a3b8c0ad066d 0x190c337477590aa 0x1b5636a81968cdf 0x25da443c1091375))) (q (q (w 0x112c2e449778892 0x8dc2c449cf8b86 0x191a4f0c5a50b56 0x178c50049e586a6) (w 0x286e05484309423 0x1ada50ec1cb05f5 0xdaa50fc1a50c8a 0x288e2d48a2184aa)) (q (w 0x3c008800b11a9 0x289e20d85c4944b 0xbda4b6c29712d9 0x263a514c6130a0e) (w 0x9541b4498f8a56 0x28b629585ab1457 0xdc2517c2b7066d 0x2f42344a3184aa)))) (q (q (q (w 0x16c424d4a33870e 0x16da51ac6270dba 0x126a3bac775052e 0x157c2ab4a378846) (w 0x28ee05e81549473 0x183251ec5cb0b65 0x1a24361492f925e 0x189251fc22d0ada)) (q (w 0x5844bf4a418ac2 0x15ac2b488609487 0x291e2b08594948b 0x29263228691071d) (w 0x26ea525c10102a9 0x15dc2d34a4d8202 0x29464eb8626949f 0x28d2529c34306d1))) (q (q (w 0xbb251ac4af021a 0x12bc24d4a55853e 0x2bc4ef4a578212 0x296614b833693bf) (w 0x15fc3194a5b8202 0x135252fc4a114bb 0x12843194a6182de 0x12fc260838494c7)) (q (w 0x1b12533c63314cb 0x70c17d4a698c8e 0x25c6227897094d7 0x14942cd81db0c15) (w 0x29be2b0862294db 0x188c313822d0ad9 0x29ce16d833694e3 0xea61d683a90b49)))))))) (q (q (q (q (q (q (q (w 0x29d62d483b10b4d 0x155a509c4e51425 0xb4c2ee4a7789ca 0x170a53cc6090c1e) (w 0xc5c0cb4a7b8bd2 0x29fe1c3850c94fb 0x118c23380950859 0x2a0e0bc83709503)) (q (w 0x1ab634386ad0979 0x16d42d9809b0855 0x166c1ed856e8137 0x2a1628b856f8b2a) (w 0x2a1e1ed83d10a8d 0x29c2544c6470d79 0x162a538c6890d86 0x15744be823306fe))) (q (q (w 0x143a4bec4e514ee 0x224a545c513075a 0xce2546c3af0766 0x2a4610b8a8f8242) (w 0x16dc24d83230c4d 0x99c18b88889527 0x18163028626952b 0x1dd23b8c0af0ee1)) (q (w 0x2a5e2e687758846 0x165254cc20d0671 0xadc17b4a9b8ad2 0x2a7e0ef8526953b) (w 0x28b4550c3fb09ad 0x19543348200945b 0x143401581cc9547 0x33423441cd8a1e)))) (q (q (q (w 0x15d42ab4aa5884e 0x2aa629a8384954f 0xe12555c5310a19 0x17ea556c48f091a) (w 0xb6c3094aaf85b6 0x2ace23584d49563 0x213622783e51099 0x18ca55ac5350c2d)) (q (w 0x256c2b74ab78af6 0x135c26c843d08e6 0x15be30d87810f12 0xbea55cc34306cd) (w 0x17bc3094abb8a12 0x2afe21c868a957b 0xb02560c5ef0c61 0xcd4561c3390156))) (q (q (w 0x2b1e2c88628958b 0x7fe31f866703fd 0xcda564c2b505f9 0x14dc30b4acb8556) (w 0x2b3e01a80fc959b 0x17ea568c22f0515 0x298a569c53d0342 0x2b5e2a38ad58abe)) (q (w 0x2ada56cc50705f5 0x179430a4adb8942 0xadc106833495bb 0x2b86250863095bf) (w 0x2872571c0c302a9 0xacc2e24a1d81b2 0x1940424ae58bca 0x2ba62c0862e95cf))))) (q (q (q (q (w 0x190a3b0c7610b81 0xadc4f14aeb8122 0x2bbe0a9849a95db 0x14f251ac34b1469) (w 0x53424d4af183da 0x2bd62ba838495e7 0x86257bc57f1559 0x17b430a4af98466)) (q (w 0x22bc34983c295f7 0x14541c584fc95fb 0x172c04b86110c6e 0x2bfe26e85b30b72) (w 0x16cc2dc82cd0bbd 0x2c0e2f683849603 0x18ba582caff115d 0x275c5384b078af6))) (q (q (w 0x16a2538c7810f12 0x2c2e2bb8b098502 0x14ac3c785611411 0xe3a504c78d0c2e) (w 0x2c362328463003e 0x1a3a553c3c5154d 0xe042624b0f86fa 0x2c4e0bd836e9623)) (q (w 0x2c5613182670c8d 0x6b628f81ad09fd 0x1df258bc5b105d9 0xb241534b19867e) (w 0x145412a85969637 0x2c7e3098b1d86da 0x176a590c17906dd 0x2562591c6890d9a)))) (q (q (q (w 0x10fc5914b2587be 0x188c1fe8b2785ae 0xc140cb4b298c52 0x18a459386229657) (w 0x102e205891a964f 0xe1248dc52b0c2d 0x25c62b98a8d12e2 0x2a361bf83830921)) (q (w 0xcea4a9c52d12a5 0x179c3184b2d8576 0x2cc647584d4965f 0x126c599c11515f9) (w 0x11cc23683fd166b 0x108c26a8703130e 0x1e143c387810f12 0x1e3c3c187910f2a))) (q (q (w 0x2a4c3be4b378a86 0x108c3c985cd152e 0x2bfc3c54a938f06 0xefc504849b115e) (w 0x11ac239846d07fa 0x1e3426a8703130e 0x1d0c3c08789166e 0x1e3c54987830846)) (q (w 0x1e1c3c287950f22 0xa92504c7871386 0xf3c53842a58cda 0x11cc2368703130e) (w 0x1e1c2a189d108d6 0x1e143c884230f2a 0x19b6504858d0f06 0xef41df8b050935)))))) (q (q (q (q (q (w 0x11b448d878b130e 0x1e344e8846b08e6 0x1d0c3c087890cda 0x1e4421187950f0e) (w 0x19b650487830f0a 0x1e1c33688eb13a1 0x28244f887850f2a 0x27443ca466d8f0e)) (q (w 0x106c36f49f18f0a 0x185c1dd8531130e 0x12624bec79512fa 0x138427e845b166a) (w 0x2c9c344858f0d6a 0x25f43c5870307fa 0x27c4235847308da 0x1e0c3c087890a86))) (q (q (w 0x1e3c2d687850f2a 0x2ca4381497d8bfe 0x1e342b084d508e6 0x1e043c485ff12fa) (w 0x16b43c287950f06 0x2cca4becb310f1e 0x27c624c849b079e 0x178c2dd8aa70709)) (q (w 0x185c29a86df0c2a 0x1e1a2ddc4d508d6 0x6d44cd4a0989aa 0x1dec31182f10aca) (w 0x17244c085cb052e 0x10408b877d0b82 0x1e2420d845d02aa 0xe2c0ec477b8e86)))) (q (q (q (w 0x1a2c2a286bb0c8a 0xefc0888b270d12 0x1dec24c849b077a 0x11b448d878b09ce) (w 0x1e34504846b08e6 0x1e043c485ff0b76 0x1e143ca87830e86 0x19b44be858d0b5a)) (q (w 0x7663c38b310f0e 0x7622a2c15706dd 0x135a0ecc7871386 0x1354239846d13e2) (w 0x108c3c087890a86 0x54c00e84688b77 0xefc088868b0c8a 0x135c24c849b07fa))) (q (q (w 0x1e3426a847308da 0x108c3a187810f12 0x16ee3c185bb0f1e 0x2a9c336cb030c29) (w 0x224c295853509d2 0x11ac47584d707f6 0x1a24366477b89aa 0x126458083bd0efb)) (q (w 0x11b448d878b09ba 0x11ac23a88eb08e6 0x16ec3bd878d09aa 0x1e043c487910846) (w 0x16ee30d87850f06 0x1354235885f11d5 0x7663c381d90b76 0x7622ddc573141d))))) (q (q (q (q (w 0x14420ecc7871386 0x1e123bdc1cb072a 0x7643c38795094e 0x27c60f2851092fb) (w 0x155c2ac83c90431 0x298e2b98a629413 0x29c6457865b1619 0x2b84549c5cb0b6d)) (q (w 0x2bfe17c8297152f 0x2c1626c840314e1 0x1912598c5730c65 0xeec24f8091022a) (w 0x7c1c3868b07f2 0x119423183fb0806 0x1e24531878f09b2 0x12944be87430f02))) (q (q (w 0x108c3c381d90946 0x2cce3c287910f06 0x1e043c48b050f1d 0x17cc2c08a24966b) (w 0x14b457083850c66 0x289259bc4a10a5e 0x8dc1c28ae10be6 0x1694287839103ca)) (q (w 0x297459b850d0b56 0x128427a8b35136a 0x76425184a512fa 0x1e443c184230f0e) (w 0x297659984eb0f0a 0x1a2c56b83bf0c89 0x16e400f83890126 0x1e2c26e846508c6)))) (q (q (q (w 0x1e24599878d14ba 0x12944be87430f02 0x108c3c381d90946 0x7e3c287910f06) (w 0x7643c78ad50b29 0x297630b852b0a2a 0x150c531856f0f1d 0x15be0ec878712fa)) (q (w 0x15bc3c684dd1601 0x1a243668a5d0f16 0x132c23a88eb08e6 0x1e0c211801f08d6) (w 0x1e243c284a50946 0x186c0ec87870f02 0x2aaa00fc79112fa 0x7a4512456f8722))) (q (q (w 0xe4454582db0a1a 0x139436f85c90b82 0x1b7c20d8b048dbf 0x12943c0878909ea) (w 0x298c3c78adb0946 0x1e1c0ec897d003e 0x140c28d81b68dbf 0x55423080d109fa)) (q (w 0x127a52ec4971376 0xfe432283bb022a 0x11941c3838b019a 0x19642708a5d08c6) (w 0x100c34588af0cca 0x1e043c484d907f6 0x129400f85ad0e86 0x1e2c3c381d90946))))))) (q (q (q (q (q (q (w 0x1e3c2a187830dbe 0x7644be878514c6 0x15fc4ea895e8ccb 0x6942a646df870a) (w 0x266c45780430cb2 0x55426c80d10806 0x1e3c59a8495092e 0x16b43a187810f12)) (q (w 0x76425184a5003e 0x12563c1878d0f0e 0xe14512839113e1 0x160457085e70bd2) (w 0x1e3659b85a50b56 0x1e342078b2f0709 0x13d424a8a5f0942 0x12560ec897d003e))) (q (q (w 0x1e362e585e112d5 0xbdc32382b71631 0x1dfc48c83690626 0x954512828503ca) (w 0x1a2c2d285ab0b02 0x18341cc85150a3e 0x1e343c986df0c12 0x172c2f085e70bd2)) (q (w 0x1e2c26c83fb15c2 0x1d0c3c08789092a 0x129400f897d0942 0x19943c381d90946) (w 0x178457044958f0a 0x7644be801f11d6 0x161a00fc787092a 0x164c1b541d98706)))) (q (q (q (w 0x18c224ac4d90c1e 0x108c232451f8bc2 0x1e1c4e1801e8b27 0x19962118462803f) (w 0x185236fc885066d 0x17bc31747438bde 0x18b442686108f03 0x1e2e2f486308f13)) (q (w 0x18ba3c6c5e90c5d 0x11442fd478f846e 0x291248cc6130f27 0x1a22ecc5d90bae) (w 0x256c2cd496b87c6 0x436086849a92fb 0x63a4e1c5150b35 0x156a4eac0270152))) (q (q (w 0x84419c49f1842a 0xf6422082d094bb 0x4c409781db0452 0x4c618c87ac825f) (w 0x8b418b82cf032d 0xb46109833a8453 0x93a1ecc4e50ab9 0x297e196844183e6)) (q (w 0x298e29185251489 0x1912555c31906cd 0xd9a56ac10f0226 0x189a56bc313069e) (w 0x2b6e1a7836705a6 0x2c0612b82590c7d 0x18da582c0751209 0x4445824b1980ea))))) (q (q (q (q (w 0x4543214b05822a 0x9640cb4b338222 0xd041b44b3584ae 0x440078748966f) (w 0x2cee18b86469673 0x170259cc00b1671 0x94259ec451088e 0x9ec1274b3f8a0e)) (q (w 0x2d0e10983389683 0x93a5a2c4e90ab9 0x22ee10988bb0b42 0x94a5a3c4470861) (w 0x7441294b498a16 0x2d242ae4b4b9276 0x2d3602286989693 0x2446128891104a5))) (q (q (w 0x143a5a7c27b04a1 0x111c50d4b51837e 0x2d56159833496a7 0xdc23bec77d14f1) (w 0xaec19b4b5784fa 0x51c04f814a96b3 0x2d760f481d096b7 0x2d7e15985e50b85)) (q (w 0xcd25b0c1bf0499 0x94a5b1c3390156 0xa7c2da4b65834e 0x185c569861496cf) (w 0x2da62af859895a7 0x93a4a0c9410b31 0x9bc4714b6b8466 0x264c40e4b6d833e)))) (q (q (q (w 0x2dc6053819296df 0x17242e082db0579 0x159e2b3862496e7 0x24425bac2231209) (w 0x71c17d4b77838a 0x6440c7825296f3 0x2df6183836a96f7 0x96c40484130dd5)) (q (w 0x7ec1234b7f84ba 0x205c20986ec9703 0x162a5c1c25d04b6 0x2be42ab4b8587d6) (w 0xecc2884af98aba 0x2e2620386e8970f 0x6ce0d981ab1209 0x18bc5c5c3eb0989))) (q (q (w 0xa7c2db4b8d8c62 0x2e4628a8596971f 0xa7c1754b938c2e 0x2e5e16d862e972b) (w 0x2e661bd84ed1209 0x20f25cdc27f06d9 0x8dc2c34b9d880e 0x2e860d88812973f)) (q (w 0x91a5d1c52b0a1d 0xd141944ba5834e 0xe445c34ba78532 0x2e1e2c286328723) (w 0x2ea60fd84dd0a91 0xe5a57ac8e915e9 0x13742da4bab875a 0x2ebe29a85a4975b)))))) (q (q (q (q (q (w 0x2cf45d8c5e10ec1 0x2ed62f08bb38c2a 0x2ede2ac83e10ab9 0x1e825dccb3d0ec1) (w 0x34c2324ba19742 0x2ef61aa87329777 0x2efe3e781690dc9 0x5525e0c5770ab1)) (q (w 0x2f0e38887f10192 0x1cea5dccbb90c29 0x21fc5df4bc58212 0x2f1e1a18328977f) (w 0x2f2637b82770fb1 0x2f2e007800b0d65 0x2f36138826b0015 0x2f3e138826b0e45))) (q (q (w 0x2f46007800b0e99 0x2c0c8818f0499 0x445e84bd3801e 0x2f4e0088bd297a3) (w 0x17e25eac1c504a5 0x18cc5ebc62f08aa 0x2f6e008875097b3 0x2f7610282110016)) (q (w 0x2f6e005800f17b5 0x7145efc0d905f9 0x2f8e1ca802c97c3 0x143a5f2c4e50a25) (w 0x2b42e24be789ca 0x15ec5eb8ab697d3 0x2fae1c3851297af 0x2fb620d85c90fb1)))) (q (q (q (w 0x17e25f7c4490861 0x8244884945928a 0x16045b64bf184a6 0x2fd62bd855897e7) (w 0x81419c4bf78412 0x17de4a285f697f3 0x251625384a90e81 0x2fee3dc84a90e51)) (q (w 0x1eba5fec5730b4d 0x12e44074bff894e 0x1e92600c9450e62 0x8bc19c4c0389ba) (w 0x3f448480f4980b 0x301e1f585869213 0x3026318862f0426 0x1572605c1bd04a1))) (q (q (w 0x9c4334c0d8426 0x289e2e58a26981f 0x2d62476cc0111d9 0x301c3184be997d2) (w 0x7241284c078c5e 0x304e01382509823 0x305617d82f716e2 0x115453283e50989)) (q (w 0x305e11b890087cb 0x280a60cc2091781 0x280e30986150766 0x17ec22883811409) (w 0xf543b24a059406 0x165411381db059e 0x1d962cb86250c46 0xcda60dc24905ed))))) (q (q (q (q (w 0x307616d89a300a6 0x97460fc5170b2d 0x308e2de84e89843 0xf9631783e50c65) (w 0x16aa612c52b0b4d 0x15cc3174c278816 0x30ae2bf862e9853 0x48a616c5ed0815)) (q (w 0xcd419b805317d2 0x30c620b8384985f 0x143a619c1fb0a91 0x14c41c24c358a66) (w 0x30e602a8128986f 0x2df261dca650c69 0x13742814b7d82e2 0x30fe135824e987b))) (q (q (w 0x1502475c8eb0f0d 0x11f43884c418762 0x11dc40d4c4388ea 0x1c32622cc430e3a) (w 0xdca623c7f1090e 0x2bc1614c4984e2 0x169a2dfc2db0b7e 0x1ff2625c26f16d6)) (q (w 0xbda622cc45188e 0xedc0444c4d85b6 0x205423b8716989f 0x1c6c23b881898a3) (w 0x3156135836c98a7 0xbec17b80a70585 0x24fe49f860a98af 0x93a62cc4750fb5)))) (q (q (q (w 0x8541274c5b8412 0x317e1f7806898bb 0x5140a58633009a 0x184c2288af498c3) (w 0x94257ac61711fa 0x31960f68c6383d2 0x1662633c53711f9 0x5645714c6984d2)) (q (w 0x11ac30b8c4495c7 0x139c0df8bd298d7 0xce41088b7098db 0xd843134c6f866e) (w 0x31c625389d10c1a 0x2ce24a0c4a11281 0xe12639c28504fe 0x2d407f4c758be2))) (q (q (w 0x1a2c039864498ef 0x31ee5568c7698f3 0x31f61bf83830925 0x27024b5c05112d5) (w 0x310c62349c182f6 0x1c8e00887229887 0x2e625d7c40f175d 0x68c5eb4b99831a)) (q (w 0x2c8e2798b2297af 0x272257ec37715f9 0x67c6334c4782de 0x29162788a4498cf) (w 0x1762531c4ef14c5 0x61c0d945d989e2 0x1da627787688367 0x37606e800901bd))))))))) (q (q (q (q (q (q (q (q (w 0x2aaa06fc2bb17d1 0x8cc2c34aab82e2 0x18f4325807697d3 0x192e02a83ca80ef) (w 0x31fe4e785fd0b85 0x2182640c3550c4d 0x280c1284c83845a 0x321e2208548990b)) (q (w 0x6da644c4dd09fd 0x8cc10e40218042 0x16220dbc55300ae 0x874127458986fe) (w 0x32360d382509917 0x1a0a647c6b709c1 0x240e74c91884e 0x6ec4714c938586))) (q (q (w 0x162429f4c95838e 0x325e0e38a028b13 0x66a64cc0ad0b91 0xabc15c8bdb040e) (w 0x327664b82fa9937 0x327e2878a8b0a81 0x22a650c9770ec1 0x15c10c4ca380ca)) (q (w 0x8bc10c4ca58aae 0x29de4608a7700ae 0x315a544ca890a4d 0x14ac3094ca783ca) (w 0x32ae1c4899a9953 0x32b630982db05f1 0xbda657c2af05ed 0x32c615785e5192e)))) (q (q (q (w 0x162e2ac8bb70b15 0x32ce007801116f5 0x2f361358271179a 0x2c00780110da1) (w 0x20042c987f0996b 0x1ffa65cc819196f 0x223265dc7fb0b9a 0x2940914cbd840a)) (q (w 0xf61db803c997f 0xcda035c3ef00d5 0x29419b4cc1823e 0x1db63b683369987) (w 0x16ca662c5810c65 0x17dc5744cc78846 0x8cc19a4cc98b02 0x2bb40f28a9c9997))) (q (q (w 0x227c2e68bca999b 0x2c00780110da2 0x3c0088194999f 0xaac3914cd18016) (w 0x3356008818e99a7 0x335e42085cd1079 0x7fa66cc24906d9 0x6240258cdb8446)) (q (w 0x337e32b867a99bb 0x48a670c27106d9 0x338e5b1833900aa 0x182a672c0c50b25) (w 0x142c1fc4ce78a2e 0x40c3224ce991de 0xa0c6694105820a 0xadc19a4ceb84fa))))) (q (q (q (q (w 0x33be052833a99db 0xadc54e802705f1 0x33ce66982f899e3 0x1a2a67ac0270382) (w 0x7141284cf7962a 0x33ee10888cc99f3 0x301c5ec81d90bf1 0x17b4227861483b3)) (q (w 0x33fe06c80fa99fb 0x34061d883af0c2d 0x17ea681c39307f1 0xbe2682c2b70556) (w 0xcce15a8333014a 0x341e0ec823717b1 0x34262c582370ab1 0x942685c1ed193d))) (q (q (w 0x162447e4d0d8376 0x343e0e382f68b13 0xbe417d81c319a5 0x126c51386269a23) (w 0x246648c8616944f 0x11d426a4d138a6e 0x298c23c86089a2b 0x3241774d17948a)) (q (w 0x1c0268dc30f1a33 0x1c06005800f0022 0x44007800b0da5 0x347e0dd82fa9a3b) (w 0x642690c20516c5 0x16a2691c0110016 0x17b41c2857f07ca 0x349e2cf86129a4b)))) (q (q (q (w 0x1cc2694c2ad05ed 0x349c3174d2b820e 0xbdc6394d2786da 0x34b629581cc98e7) (w 0xa7c6968bad0d61 0x63c6688c7305c2 0x347419a874d04fe 0x2c5e581911246)) (q (w 0x33443918011001e 0x349c2e585e10bde 0xdb413f8915117a 0x283628a8a0c8e9b) (w 0x34aa639c5e10c25 0x30c3864d1d822e 0x121c26a4d2781a6 0x1d6a695c8190e36))) (q (q (w 0x34be364875f0952 0x34c600780110016 0x3c008800b0ebd 0x322e0038c8a9a67) (w 0x1ed269ac1090e51 0x1e7269bc707018a 0x349e6938705018a 0x34e60b081650dd9)) (q (w 0x3c008800b0d61 0x2f2e0088bca8d63 0x1bca69dc0710dc5 0x1c43754d3d80e2) (w 0x350647b86ec9a7f 0xcbc14b8ba505ed 0x1eb40d888309a87 0x351e03886f69a8b)))))) (q (q (q (q (q (w 0x16aa6a4c0710df1 0x34c1774d4b8826 0x91c0218b749a9b 0x353e109893a96eb) (w 0x19ac27f85cb12d9 0xacc53d496d8c16 0x354e0e288669aa3 0xb25fac20d17e9)) (q (w 0x7cc1234d55870e 0x356612e83689aaf 0xbc26adccf505f5 0x93a048c091053a) (w 0x11c1004d5d9a12 0x65a100c3290656 0x357e27981d705a6 0x358640e85e91031))) (q (q (w 0x9c60e8cc3031d 0x358e16d82f705f2 0x2bf26b2c5e51031 0x11bc24d849f07a2) (w 0x206465c842308f2 0xf4640087f11022 0x1724261850b142d 0x10c421188190bd2)) (q (w 0x128422a80550936 0x1d7c02e814b0282 0x574388873301ae 0xdbc37687cf02c6) (w 0x45c428815700e2 0x2f416e87f11002 0xb6c17b82f9004e 0x6844f18d630f72)))) (q (q (q (w 0xbb2237c78705b6 0xf4223cc7a1115a 0x86c080854300e6 0x1ee460e89a3066e) (w 0x172c0d185b7053e 0x11bc3d0878705b6 0x108c2f7881b017a 0x20043f885e91032)) (q (w 0x285e46e815487a3 0x359e1b7899702ae 0x20744008a570e65 0x3fc22885f49ad3) (w 0x228c033802318f6 0x55c5df81450296 0x12840aa80dd05ba 0x108c6b480bd0936))) (q (q (w 0x17d640087f11032 0x2004080811711e5 0x50403384c291e7 0x5743994d69828a) (w 0x55c5df8d691ad7 0x35326b6c7cf1376 0x86c50988130362 0x10c400381291346)) (q (w 0x22b46b680a51146 0x68c2fa85e50bd6 0x11bc3d0878705ba 0xb6c47983d10fe2) (w 0x11bc05e80dd1ace 0x17d606987f087a3 0x1e8416d88f302aa 0x23ce1b7815708de))))) (q (q (q (q (w 0xbc4456829f1ac9 0x35926b6c7a105de 0xa7426f84790b6a 0x65c32386430d6e) (w 0x1f8c0fc81fb03ea 0x172c163875d1022 0x35b40d881af0352 0xa7c5e344798f42)) (q (w 0x17bc2f2881d1032 0x29544448d609acb 0x11e41218d65115a 0x11bc3d087871ada) (w 0x1c4223cc8f30f9e 0xdac0ab80f902c6 0x183423582ef0486 0xb742e5881b115a))) (q (q (w 0xf4423787a10f0e 0x190a1e8c8f30f9e 0x35960cb8d6180e6 0x6bc121836506a6) (w 0xbb417782a10352 0x35b63ae88110fc6 0x1454323856b0b2d 0x34b428786b7102e)) (q (w 0x204c2da84db09be 0x91c0d381b105c6 0xb1c0d0875d1022 0x15b26b7c7a10f0e) (w 0x189c31286c507b6 0x95c12e835f0c8e 0x20646b683051ade 0xf442f785e5103a)))) (q (q (q (w 0x268c0f9821b0a86 0x204423c87b9183a 0x172c16381a30eba 0x1f3c23787a10f0e) (w 0x5d449b43d191e6 0x1e842fa83d088f3 0x108c5c743d188de 0x182c27c8b9488df)) (q (w 0x15b62e5892689f3 0x12e42fac62709aa 0x1f5a5c7c7f111e7 0x30ca12fc94b04be) (w 0x7ac146494b8ac2 0xdc2146c08b010e 0xadc2e24d6d84ee 0x35c6250892e9adf))) (q (q (w 0x22a6b9cd2702a9 0x51a6bac239046e 0x1c43744d778942 0x1a226bdc7831af3) (w 0xd3c4f24d7d8962 0x165c1fe8c8293cb 0x2a1426b4c838b36 0x11fc241868b07fa)) (q (w 0x2a6e1fe8a9a950b 0x1722101c0430405 0x2c5436747718ee2 0x11fc16b85dd1aff) (w 0x36061b3860f0c16 0x91a6c1c4b50ed1 0x2b1c26b42038406 0x9b41398756958f))))))) (q (q (q (q (q (q (w 0x12c41698b229b0b 0x25343128367096a 0x12c43454d878ac2 0x10fc5914d89896a) (w 0x135c31184d507fa 0x361c1a78b151b12 0x176a6c3c561135a 0x35f26bfc2d31afe)) (q (w 0x36417d4d7d896a 0x36362d68c569b17 0x342a6c7c1c913fd 0x6e2685c895038e) (w 0xcda0dcc2470036 0x8944244d918562 0x8962cd859707fa 0x320c23f85cf0c11))) (q (q (w 0xcfc19e8b3a9b27 0x2cee12e836910e6 0x365618683030c8d 0x226a6cbc1bb0ead) (w 0x180c3124d99823e 0x187c2cb4d9b8b2e 0x7940464d9d8c16 0x2a2c1c24d9f806a)) (q (w 0x18fc32f81b89b43 0x6e4221885a9b47 0x18fc23f865f09aa 0x7ec59d833f0d16) (w 0x21cc18b831306d2 0x369e0e388669b4b 0x2d9e3fd8cbb16cd 0x145c4ec802109fd)))) (q (q (q (w 0x276664684fe8043 0x13526d4cc0b1135 0xcb2302c3670c0a 0x18da6d5c343022e) (w 0x36ac3f74dad8226 0x30d26d5c7cb03e6 0x36be2728c35837e 0x1d5a6d8c1570289)) (q (w 0x15842a44db39b5e 0x36ae6d587b49b6b 0x1fe42af840b0b51 0x294c12a8d870c4a) (w 0x1d543f987df0fea 0x1d5a6c3c16b0686 0xd9a6dbc27504de 0x45c4d34db982d6))) (q (q (w 0x1fc26ddc3bb0fde 0x36fe1a18dbd9b72 0x1f2c1a188a71b79 0x37061e2855a9b7b) (w 0x27443f74dc38aea 0x11ac3f8816b1b8b 0x156c1ee85a89b8f 0x1d5c1c2857704de)) (q (w 0x17942f185370a6a 0xf766e386150c2e 0x2164270839d09f9 0x2c542c886b71b12) (w 0x5ac52986250c4e 0x1d543f987df0fe2 0x185c2e585150686 0x36fc17f8dc70c2a))))) (q (q (q (q (w 0x1fdc3fa83dd0ff2 0x15bc1c243dd8b5a 0x13945db89cf1b8f 0x1f2c3ce8dbd07ba) (w 0x95412743dd8fee 0x37266df87ca9b7b 0x88432a86690401 0x1fc45e3816b14a6)) (q (w 0xbfc1a187550fe6 0xa7c3e58dc9060a 0x8f41ee879d0ff6 0x172c6c387f08403) (w 0x36fc18485c3139e 0x150c3e5879d09ce 0x129c3f743dd8b5a 0x28b60b58a2d0cd3))) (q (q (w 0x189425886cf0bb5 0x1fe42b08ac7162a 0x1d543f98a53145a 0x1fc40b585ad0686) (w 0x2b1e2838252945b 0x229c17f83091459 0x1f2c3ce83dd1b7e 0x1a8c21543dd8402)) (q (w 0x16d42dc86570ba6 0xcac0fb810f022e 0xd9a2e9c343178e 0x1a8e19582ed029a) (w 0x2e64067801b05e1 0x174c0fe81f7021e 0x1d543f98bc70656 0xc1417f829f0686)))) (q (q (q (w 0x8041ee87fb1b92 0x1ed43e5879d1b56 0xcac172815483ef 0x1fbc08b832a8403) (w 0x17244e7843085cb 0x174e0f98dbc87bb 0x289a516c9971a4d 0x1fc458ac117094e)) (q (w 0x1cbc51688509b0f 0x361e3f78d870696 0x1ed26d5c1bf04a1 0x35ca6c3c1f71b0e) (w 0xb941a5872f132e 0x1e7414f87ef022e 0x7dc6c387b50ff6 0x1cbc4cb870c9ae7))) (q (q (w 0x36fe0af81651b0f 0x361a6e4c9970e5d 0x9dc374816102b6 0x35cc0ab83711b0f) (w 0x12e426b41f783ee 0x372e3f884071ae7 0x1c0a6e6c0271221 0x33c31b4dcf880e)) (q (w 0x2ab450883849ba3 0x28464ca8415082e 0x374e0fb829705c9 0x37563da87cb0686) (w 0xcaa6ebc16b0fe1 0x2a0a6ecc34b020e 0x374c3da4ddb84ee 0x1bc08789049ba7)))))) (q (q (q (q (q (w 0xbb40aa830b0082 0x1ba46e98349068a 0x349c386879d1bb6 0x36fc6ec872f132e) (w 0x1d543da81f7052e 0x1fc46ea87df0fe6 0x18cc53a8a6483ef 0x24843fe4dd38b02)) (q (w 0x18c41f58aac9bab 0x229c2f08615141e 0x1ffc12a8ddd86d6 0x241a6efc7cb03ee) (w 0x14e461349078b96 0x15fc1c287571bc3 0x18c431985e70bd2 0x3ea6f1c1f70ffe))) (q (q (w 0x31b401c85c71436 0x15cc12882df0eae 0x4fc4748a750c56 0x374c6f184bf14ca) (w 0x171e6ef81f70ffe 0x171c3fc82691bb9 0x1ffc3e581750dd2 0x101c3f845c783ee)) (q (w 0xdaa6eec59918db 0x318c6394de3914e 0x3fc05880e09bcb 0x23a401c8c8b01fa) (w 0x15fc2b983850eae 0x18c431985e70bd2 0x379e0fb87ff1ba6 0x16aa613c52d184d)))) (q (q (q (w 0x322c6138b5d1542 0x29d43f8857304a2 0x379c25084bf14ca 0x2d760fb87ff1ba6) (w 0x1fd40df84e51515 0x15e41c28ce7184f 0x51c45180fc9bcf 0xfbc5468c8b03ce)) (q (w 0x179c6f3858704a2 0x17843fe8b6b0eae 0x17a43fc86330b96 0x229c0fb87ff0c62) (w 0x7dc3ff86310bc2 0x33de1fe8cf69917 0x36e426b847f067a 0x229c2e5860d1242))) (q (q (w 0x1f7c507862f0ffa 0x1f2c3ce87550fe6 0x37a605a82de9bcf 0x37ae3ab8891049d) (w 0x309c49085171b01 0x37942c387fd114e 0x18ac6f48deb033e 0x13041cc87f11bce)) (q (w 0x1fe464584a114ca 0x1fcc2e38ddf16ba 0x1ffc3ce87b50eaa 0x171e2d687cb03ee) (w 0x1cbc3e58255166d 0x297a5aec7b50b8e 0x1f2c3978341020e 0x171e5ae87b50b8e))))) (q (q (q (q (w 0x18325aec8510fdd 0x172c2f087fd188a 0x349c5ae87b4984f 0xc8e19182ec9917) (w 0x2322e3c5c71915 0x1e2c3ab4c8b806e 0x3796254810c9bbf 0x379e12a83690f95)) (q (w 0x18fa21dc43b0bbd 0x11ac264465f8cbe 0x1fe430b8deb8dd2 0x1fc413a81ed04e6) (w 0x33c02186369bdb 0x45c428832f0196 0x37c62038c689bdf 0xc1431f8def0fdd))) (q (q (w 0x1d543f987df06d6 0x9543ce87fb053e 0x379c3e5833d067e 0x37ce2f787569bcf) (w 0x1fec6fac29f05c9 0xcba6fbc7b50f3a 0x185a6fcc1170882 0x37f629b8dfb955a)) (q (w 0x37e43f74dff8afe 0x1ed43ce87fb053e 0x379e2e387b51bce 0x1e743da88a70d45) (w 0x37dc28f82970f96 0x1a8e0fb8de70ffe 0x52431a817518bd 0x2840d182db028a)))) (q (q (q (w 0xb1415f800d0156 0x5d411c8c5e857f 0x2ac05081450292 0x16f42df8b73001a) (w 0x28615f86310c66 0x379c35183410e5e 0x1f2c0fb87ff0f6a 0xa7c2e387fa857f)) (q (w 0xb163ce87b5052e 0xc1c3ff8c270c61 0xafc3e5879d0e1a 0x29543fd45bf83ee) (w 0x1c3469383070b7e 0x1f2c3ce87b5057e 0xc146f7863e857f 0x1e743aa87f30fbe))) (q (q (w 0x105c64545bf8f96 0x99c37487f902ea 0x1f7c6f7863f04ca 0xdac12a87550fe6) (w 0x1cbc53287ef0b7e 0xb9419f8341067a 0x2d72172c7cb0f3a 0xb1415f82e51a4e)) (q (w 0xafe0fb87ff0f6a 0xb1613682731bbd 0xafe3e58dd7057d 0xcba172c5cb1265) (w 0x311426445bf8236 0x1ba413c87f9132e 0x171e3f88d8704ee 0x1352351c36d057d)))))))) (q (q (q (q (q (q (q (w 0x12a426b4b5d988a 0x171c39787ef184f 0x9dc37487f1080e 0xdbc0ab82790ff2) (w 0x1d5a2e3c2bf0d46 0x1a8e138826b1582 0xdb2645c40709ad 0x7dc3ff85c70d46)) (q (w 0x322c37446a3857e 0x1fe425082771b0f 0xdb43f88dbf0e9a 0x1ffc35182bf0b8e) (w 0x44c58c41f783ee 0xda41008b01021e 0x36e2100c16b1b72 0x294a100c20105fe))) (q (q (w 0x8043f842bf84ba 0x8063aa87f30fbe 0x1f2c1a187830f3a 0x157c31c45c78ffe) (w 0x1ed231cc8c11772 0x14a22e3c1f70b8e 0x14a627f8503073e 0x24614e80910655)) (q (w 0xe12351c5151a95 0x2c662d488e907d6 0x241231cc4e50c71 0x36fe06580cf061a) (w 0x1fba6efc2891a95 0x37be1968de7822e 0x222c27f85d71b05 0x136c0d886250c52)))) (q (q (q (w 0x156c2ae87f50abe 0x37bc0f981f507b2 0x1e743aa87df1b76 0x1ffc3f887fd0f06) (w 0x1c454186e89117 0x6c46c1c24704aa 0x7dc3c1879d0fea 0x11344bb81489bef)) (q (w 0x14c0278b730862 0x13941ec8af9001a 0x36fc175497783ee 0x6c40fc832105e2) (w 0x36ec4bb87f51bee 0x1e743aa87f30fbe 0xd242e381f70f06 0x1ffc1a5872f068a))) (q (q (w 0x6a41754af98f6a 0x2be44454b73861a 0x1ed43f887fd03ee 0x1fdc0fd8dee9117) (w 0x7ec518824695f3 0x43c14e832e9463 0x5e40d48a309b7f 0x1c431b86e90c7e)) (q (w 0x1cbc6df807300ea 0x2e9c57c834b0692 0x1f7c44587f703f6 0x1e0c3ce87550fe6) (w 0x1ed43ff85c703ee 0x28c60a982f09117 0x28c40d781a91731 0xcbc19481130692))))) (q (q (q (q (w 0x1562089cba71b7e 0x2e626f7c6250abe 0xbc418680cb019e 0x33e14f81b109f2) (w 0x365432381a91729 0xd1406784df0d6e 0x1d543f985431bde 0x7d40fc81f309b6)) (q (w 0x1fda067c29f0226 0xa7c08980cf03f6 0x222c3fd8cbb16ce 0x7dc3c1879d0ffa) (w 0x13fa067c7ff0f6a 0x1adc31f84e103be 0x1cc03a86450c6e 0x25da089c1b1048e))) (q (q (w 0x1fd427cc7b51b76 0xd2c1a4872f0226 0x1f7c2a18de7065a 0x7dc3c187550fe6) (w 0x1e745d38dbf0b5a 0x3592089c7b50ffe 0x1cbc6c181af0352 0x44c57c834b0692)) (q (w 0x1fcc3ef8dbf174e 0x7dc3c1879d0eaa 0x44e3ff85c70f6a 0x165a445c10f1b59) (w 0x14841c649778ac2 0x240c27084ff0a06 0x18ec19586b50d1e 0x24403a8de70c86)))) (q (q (q (w 0x1f7c31c87f50362 0x16b43ce87550fe6 0x1fdc0fa81f903e6 0x78c27f452183f6) (w 0x1fd42ae8b7509b6 0xbac27c8dbb0196 0x90403a824505e2 0xd2c1a283210e5e)) (q (w 0x1d543f987df0a42 0x1fdc0f987ff0f3a 0x1ed43f8811303f6 0x1ba2089c1f70f06) (w 0xd2c39780711642 0x33c08987fb1bea 0x1ffc0fb87830f3a 0x3742067c5c70f6a))) (q (q (w 0x138427f41138196 0x6bc0d4890289f3 0xca2290c1f503f2 0x138428145c783f6) (w 0x6b2270c6b7003a 0xa744818645191e 0x18e6022854c835b 0x8063ce82010f95)) (q (w 0x2be63fb82970b8d 0x145427f84db1769 0x6c45b3c5e10c26 0x643214c8f8f3a) (w 0x8043da4d65832e 0x16e2100c1f70f06 0x137c21dc5b50876 0x191c32c8d838d9e)))))) (q (q (q (q (q (w 0xc1417f8dad8c7e 0x36fe2728bb49b77 0x6412c80731205 0x19ac1778321048e) (w 0x374619f81b10cd7 0x1d543f987df0cd5 0x241c287466b867e 0x1fda483c4e50b86)) (q (w 0xc8448189070c72 0xcfc3f987df052e 0x2846224def8eaa 0x2a2c28a8a650c1e) (w 0x1cbc27289070a1e 0x1f2c3da82010682 0x28606788a70ffa 0x1534197804915d5))) (q (q (w 0xbb405087f703f6 0x18fc32c81a51bde 0x69c0d781a9032e 0xcf419f85ad0cd6) (w 0x1ff44538dd10fea 0x7dc3c187cb0402 0x1fcc3aa87b50f3a 0x7e42df40a18fbe)) (q (w 0x173c04a842b0c86 0x16fe34b85b50b72 0x137c0fd888b065d 0x65c31f86590b7e) (w 0xbb45ca8b73035e 0x374405087fb053e 0x1e743aa87f30fbe 0xcf419f81f70f06)))) (q (q (q (w 0x1ff43e587b50402 0x2df438640a1914e 0x974335caad0b7f 0x15cc28a87f90c22) (w 0x1d8426d84e709fe 0x283c28f84bf0982 0x6c427a87f10bc2 0x1fbc221849a8d2f)) (q (w 0x190c04a85b70bbe 0x1b3c0fc83250032 0xd7c0cb8647048e 0xa7c5ca82f1060a) (w 0x1f7c0d886970ff6 0xcfc30d87550fe6 0x17fc1a0872f067a 0x139461987f68bbf))) (q (q (w 0x157c25f876109b6 0x1fd42f08a0f0a3e 0xd7c5c08dba8d2f 0x2bae14f833f05d6) (w 0x1fba5c0c11b0fdd 0xcbc5c086430232 0x1b3c21d84df03f6 0x65c31f86470cb2)) (q (w 0xa7c57581af0352 0x1f7c2ef86970ff6 0xcfc30d87550fe6 0x17fc1a0872f067a) (w 0x1ed43e582010142 0x33c0fb87830f3a 0x80612a836c8143 0x2bae0d885df848e))))) (q (q (q (q (w 0x641778d9509c1 0x2bac0fc81f5035a 0x6c43aa87f30fbe 0x13860fd85de835b) (w 0x7e40fa83031ac9 0xca45b982eb05e2 0x6c43aa87f30fbe 0x2bac14f81ac95d7)) (q (w 0x2460d8809109c2 0xf641dd849f0fdd 0x106c2ef81f3064e 0x1fdc27282970b92) (w 0x6b604887f509c2 0x6b60d68a310655 0x1fe453289891285 0x30cc2af85630c66))) (q (q (w 0x190c48186b5034a 0xcb43fb89751702 0xa741718521120e 0x1d543f987df052e) (w 0x6bc0d387f50b5a 0x165c3fc43278352 0x143c491855f0a2a 0x8fc270c4e51182)) (q (w 0x171c19487f703e6 0x1fd40d681a7064e 0xa7c51841ad8122 0x137c2e885b4864f) (w 0x190a2b1c6b5032e 0xc9c0d78563021e 0xca45b981f903ea 0x1fec14f893d0b8e)))) (q (q (q (w 0x1fcc3ef8091035a 0x1e0c3ce87b50eaa 0x1ff405080cf03ee 0x1fe41428bfc8123) (w 0x1e32087c5150a2e 0x43c3fc87570ae6 0x9fc5fe410f8a2e 0x145428b810f0ff2)) (q (w 0xa7c518893c821f 0x6c464787fb035b 0x157c61943278f3a 0x22fc4c4c4db141e) (w 0x36fc57c4aeb8fee 0x7dc3c187b5019e 0xc9c3fa8dbf15d6 0x1ed40fb8783019e))) (q (q (w 0x14543094af98122 0x26432186c3044a 0x136c2da85b90b96 0x1fe430d87550fbe) (w 0x157c5c846c38e9a 0x8fc36185590a1e 0x7e40d681a7035e 0xcac3fb832903e6)) (q (w 0x2be43fd829f0b8e 0x1e743da83270fea 0x1d343fc81f70f06 0x1fc405080cf0122) (w 0x6b603a8d608123 0xc9e11381f5048d 0x6c42efc3210bbd 0x150c08784f88d87))))))) (q (q (q (q (q (q (w 0x54c197410f8b5a 0x43c3fb81fb09f3 0xbac1788d950d6e 0x1fcc3fe83270d86) (w 0xaf2087c1b10eaa 0x17040d180af815e 0x43a361c587117e 0x28406787b516ce)) (q (w 0x1e0c3ce81b10122 0x7e4089410f83ee 0x2dcc181863f09f2 0xc9c5ca8af985e2) (w 0x1d543f987df0ffa 0x196c1c64b67853e 0x166c11284030d7e 0x30418e438d8a02))) (q (q (w 0x146c32b8b750cea 0xb3c0d88019071a 0xbc427c81fb0482 0x1d343fc8327172a) (w 0x1fec14f8b670bfe 0x1fcc3ef81b1021e 0x1e0c3ce87b50eaa 0x1fc4067861b03ee)) (q (w 0x30604880a106ba 0x43e1e2850507f1 0x2421c6c1ad0d69 0x7dc3c180a10bbe) (w 0x2be417545df8f6a 0x1fcc3ef83270bbe 0x7dc3c1879d0eaa 0x177e3da87fd0122)))) (q (q (q (w 0x152c6198045143d 0x69431c4a1f845a 0x287c481863f0cb2 0xc8417189070fee) (w 0x1f7c14b8299053a 0x69c3fa87550fe6 0x6962d681a9035e 0x372231cc15305d9)) (q (w 0x42c1ad4347868e 0x195c31b810b8cf6 0xc0c38683470c7e 0x2e0431c8347861e) (w 0x1d543f987df065e 0x1fda1adc35d0c36 0x7cc0fd823f09c2 0x69c3fa81a506b6))) (q (q (w 0x29520d2c1a9035e 0xcbc5c0834702a6 0x186c3aa87f30fbe 0x9143fd829f06ba) (w 0x177c0d781a9034a 0x1e0c3ce87b50ffa 0x24405080cf03ee 0x36fc57541a58182)) (q (w 0x1e7414b829f0ff6 0xfac4c486c2847f 0x1784507851f0fee 0x7dc3c187b51b7e) (w 0x69405080cf0e9a 0x360a1a3c0c10fea 0x44c35f435b8d6e 0x191c0ed81e3044a))))) (q (q (q (q (w 0x13e40fd81f906b6 0xc9c17582f1059e 0x8963aa87f30fbe 0xd6e3aa87df15a9) (w 0x165c270c3a30a4d 0x13e6113822d0b32 0x13e432b810b1731 0x1af4367843b1702)) (q (w 0x54c19182cf06b6 0x1e743aa87f3065e 0x1fe42ff835d0c36 0x42e3fa823f0e9a) (w 0x1914167809514a9 0x16d42db84df0d6e 0x7e40fa8dad05ae 0x6bc0d4810b03f6))) (q (q (w 0x8fc1a387fb044a 0x1ed43aa87f30fbe 0x1fd4048861b0f3a 0x7dc3c180c10bfe) (w 0x33c0d2874d0ff2 0x16a2048c7f10142 0x179c6d040a18ae6 0x113c58c40c189ca)) (q (w 0x18bc26d8924819f 0x7ec3fb85731246 0x1812085c32f03e6 0xd0c3f8816b0cd2) (w 0x6963fe87b50ffe 0x7de08b81271629 0x1222112c5370ead 0x156a11fc37d0d52)))) (q (q (q (w 0x2aa21a3c22f046e 0xd6e2d485ab0b06 0xd6c244c4151861 0x160e15789e28a4f) (w 0x177e14382810ead 0xcb419480971635 0x1fbc05e88508c73 0x1aa66f38a5e8cf7)) (q (w 0x17d235fc4dd1b69 0x1ffc1a187f10cd2 0x6963e581a50f6a 0x1b0e50182db1409) (w 0x1fc43e5816b0349 0x325462e8c14834b 0x82464a824c920f 0x26d44ce492584de))) (q (q (w 0x1fc43fe870d188a 0xbe42248a1a9313 0x286e15785e90b8a 0x1a2450fca7d06d5) (w 0xffc202847f067e 0x128426b84d506d2 0x1d5c37482c71662 0x249412a827504f6)) (q (w 0x1fcc3ef8573120e 0x2443f887b50eaa 0x343c27349078ffa 0x1d5a492c2af14f6) (w 0x36dc4618bf31a1a 0x19ec17c4925924a 0x2443da862f05b6 0x25403780d494bf)))))) (q (q (q (q (q (w 0xc8419285b902aa 0x22543fa84dd0a92 0x244170855f0b3e 0x35613d86e90f6a) (w 0x297a44ac4dd0b71 0xc5c0cb864d01aa 0xda41b582c7067e 0x1d543f982551b6e)) (q (w 0x157c64340d58f6a 0x193626e81a111c6 0x2fcc3268d9718ad 0x38c06a88c30fea) (w 0x24943fd84eb1312 0x1ff404889070fee 0x29d41f240d58ff2 0x1f2a483c5a90c9b))) (q (q (w 0x1cba06ac1a501aa 0x1284532846b14c2 0x17bc59885350c2a 0x282492cdb7157a) (w 0x15cc4928a5f8c9a 0x11ac50a84d4924b 0x2af42f7859f0c2a 0x276250ac7f91b6e)) (q (w 0x27e428a87fb09ba 0x230c3fa84e7157a 0x10c24ecc7f70122 0x217c2e08b3d0572) (w 0x27ea530c5e10b86 0x6ec3ab84ff0b02 0x1fec62b84dd034e 0x1fd427389d914c2)))) (q (q (q (w 0x28543fb80911186 0x1fc406a87f9124a 0xdaa06ac1a50f96 0x191c54249259b02) (w 0x183c1338263067a 0x35c44d49d986ce 0xcf432f8020942b 0xd9c26e826704c6)) (q (w 0x1fd428b892506d6 0x24417087550fe6 0x21a232fc7b50ffa 0xdac60f83fd062e) (w 0xda4441833f067a 0x1ed43aa87f310d3 0x145c4ec49258a86 0x27641af86a893b3))) (q (q (w 0x150c3aa87f30fbe 0x24943fa87fd04aa 0x1ff43c187b50fea 0x1aa433d8b788d53) (w 0x2443c187f10f6a 0x2714162467b8c36 0x320c37487fb08fe 0x220c20184071b26)) (q (w 0x1fcc3ef825506d2 0x172c42d42c58eaa 0x157c641862f08fe 0xda44418c1f0806) (w 0x110431c46a98a2e 0x194c330802109ba 0x1d543f9826306be 0xc5c048878305c2))))) (q (q (q (q (w 0xb1435487b50626 0x197c28b83170626 0x1d543f987df0fea 0x1ff43c1861b0fe2) (w 0x18bc2608b9e8043 0x95459b872f0c62 0xbdc68584eb0b7a 0x71c2c687b51186)) (q (w 0x19ec3fb80210122 0x1e0c06a81a50f96 0xb162bd8a0e8043 0x17bc42880bd1939) (w 0x101c3f786e91b0a 0x194e2c680910f6a 0x954329894109ad 0x31cc1d98af08ca7))) (q (q (w 0xecc532465f90be 0x198642f8c730a3e 0x6ec50182091be5 0x321233dc251049e) (w 0x194c33d46a98bc2 0x36ca329c0910b1a 0x1312162ccb1058a 0x18c42bc8cfd14ca)) (q (w 0x2af42f785310c5e 0x194c0e382c518ae 0xb16048858d0fe2 0x942329c7250c65) (w 0xecc30a467b9442 0x249655e85ef0a7a 0x69c26489e709fd 0x24946c28c570dd2)))) (q (q (w 0x197c3fd84dd1bda 0x1fd4048858d0fe2 0x13541fe8abe93b3 0xa6c235864709b2) (w 0x87c2da85b30c2e 0x172c28a85190a36 0x6ec50184ff0eae 0x1fcc3ef8c57034e)) (w 0x1fec048858d0eaa 0x28cc7b50fea 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(15,1425454),(16,9150449853948745859104),(30,1049431082355728518),(53,1067447680156934282),(59,19948973277228446670471174),(72,12483739734),(77,102158511920029105136517204),(80,1139543212648169648),(87,950361788171845811),(96,76473598089725330551570598),(103,1085489020795486384),(106,7084387490049943060512),(110,12215058583),(111,134156727574675),(130,15089733908563463725062),(133,626470501902172679466832486426),(134,414381199000559645),(135,8671019180365495009485),(137,14351864157160289263626),(146,12483526811),(147,98410317701146),(151,9135411188751258165245873797788206449078548275226),(152,9150404751430072582169),(194,80273610948643),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(210,138551351525462),(214,1823994136123162642),(217,2089335797133173826439968242941962),(219,130305752514731),(220,88859811120687052400967720),(230,8560329705972183711912),(231,1035923583082487942),(232,1035927981128999046),(236,76473708765688922161709228),(251,8965680623108684742715),(255,2028384577127457100133599765872650),(256,1581105),(257,90068884532268669761585190),(268,837765199746654346),(269,1053937981860438154),(270,1053944578930204810),(274,9187564044322738634838),(276,1000292125770471208420668547106),(287,2434136767347830231678982132613144),(303,8855301942176215605295),(326,594274090083935937877033230476),(328,1080969475564880016),(329,65289078371928562471870528),(338,14757656497436332810258),(339,282280554095039643588122443794),(340,11289920815357093109778),(350,837769598330101906),(351,4612194960923368480800),(352,1089971177462849682),(353,1089973376486105234),(354,626472924181480910154113925152),(360,1058448728716075162),(370,1139543212648267893),(401,2250768520160596942870),(403,274752016017104934),(409,102816619511955),(419,129206173704365),(429,9187564032779745624237),(446,14499591248083033849922),(454,1598814154754637842),(455,1468229558448218118),(456,127008157278374),(468,132506990485703),(480,1486237360156401674),(481,1486246156249423882),(488,134702322532448),(492,1094503917571096746),(494,133605830836370),(498,139104060317896),(517,16174973137),(533,12470404365078758055954),(534,12470512453668838203410),(541,112434676557185976996626482),(544,11812593707),(567,4280162589091381600311),(572,725165861937872943),(580,132505379938449),(586,36574175444400737622622240),(611,16913244316),(612,508960090112655377),(623,194620672491619),(624,13282196222757367849000),(625,136355079839911),(627,15705358563),(628,16242229475),(629,16242262243),(636,108807751492857153095835688),(652,338961451265541980257293560180496566763552),(655,139104933011676),(656,2028404386284037923464322595741730),(659,9187564032777598115985),(660,108807751488354105707266086),(674,1581089),(689,67128468243458542767206983551720685602),(691,563013732276863021),(694,16711065689),(695,136904701657289),(696,13429788193594314162220),(705,8966153548354599370920),(708,5111781311226231937892171847663784),(709,9298240006267967209642),(713,517963990832963606),(733,1139547611231822059),(735,5608247094854921150512),(739,481918149437308975),(745,11744452651),(748,2535600817311215543840439949131810),(749,13724918087124272185396),(750,13724936101522781667380),(751,1085466478122246230),(762,9187041551993266470944),(763,1117027414004564148),(770,37783396411922745173442592),(795,14351864145614343323654),(796,2312442300960211771139970346336296),(797,14499438098204019736582),(798,14647012050793696149510),(799,14315123789751604543522),(800,2312442300355490579888528234397714),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(805,128656552321179),(806,1139543212715286704),(808,3350811),(809,1139540454607028256),(810,14647165183078376472610),(811,14794739135668052885538),(812,3187043),(813,3187015),(814,102816082608267),(815,9335174031211019157681),(816,139104933011613),(818,517963990832963654),(819,3186987),(820,68725987057750),(821,616559731316541949053206192176),(822,1139547609419579592),(823,11326598117525976858630),(825,614054529363309102598229131288),(829,788221198617477152),(831,3350845),(832,80273610948675),(833,2028448957264014187361744988487686),(834,3252597),(835,14647165200672710262850),(836,14942313105852063088706),(837,15052993570294320398402),(838,3318091),(841,3187019),(843,626472924476498170810286432303),(844,32039338462675541940060166),(848,3187027),(849,132502963495017),(850,3318105),(852,76473745663680668939714735),(853,3318109),(854,2515266406971510306941989988876316),(855,80273610948709),(856,1035926881885814886),(857,1089951383434608754),(863,4612203994514123972650),(865,76171514204273412018692263),(867,1080944184179867760),(868,702641815480746012),(872,1116972981198831736),(873,1053922586415644778),(874,20106601897586841678289148997976522786),(878,562999985160208413),(879,1094477524124123270),(896,810742502202212376),(897,563003285842821152),(913,98968060395688),(914,121502545084448),(929,139104932790453),(930,1121528814205984976),(932,819735405792378934),(934,139104932995265),(936,864771402066083904),(937,409875398806208537),(939,98967590600790),(941,80273610948698),(943,80273610948704),(944,134156727894228),(946,170160459558587824708729868625326983553058),(948,2454431560583041301546289728946210),(950,8633918497494601662635),(952,1094498966815785107),(954,6899604764352240640087),(956,1135006073687965820),(957,127558852468871),(958,20605488388510002600252167781001789506),(960,139104932954293),(964,9335174031760506552529),(965,139104530170037),(966,139104530301109),(967,139104596926637),(969,1135041812513890484),(1047,1089997560506671187),(1060,13429788191944845393964),(1061,6980165667),(1062,14832836817),(1063,1117019159009239136),(1064,50031738748950),(1065,9150422796067836272662),(1066,12550815771),(1067,102261024579611),(1068,53332220182593),(1069,544999334170386520),(1070,8855473062466563088465),(1071,139104933011672),(1072,2028448957264014187371642338213922),(1073,9150666051479267770566),(1074,14228791441),(1075,129205167055014),(1076,1382810917751983999917329405285227597115179040),(1077,463901001410535466),(1078,12549709851),(1079,100617059221639),(1080,100617059246215),(1081,508942495779250208),(1082,1080949679992873053),(1083,409875398806396960),(1084,3579078225698862096439),(1085,100617260572819),(1086,12282380311),(1087,9664208929),(1088,4464621021529240969264),(1089,36574175444396339576045600),(1090,1094477525801844870),(1091,409875398537773085),(1092,562985691509096496),(1093,14351864159359312551942),(1094,132502896615594),(1095,132506923163821),(1096,139104596893867),(1097,1139543212648366288),(1098,517972787932577842),(1099,1139547611231568050),(1100,1139543212648317130),(1101,80273610948694),(1102,707150362641645626),(1103,1134987379708313724),(1104,1139531664957218976),(1105,100065961238662),(1106,106114617548960),(1107,1116998272918667321),(1108,136351656386614),(1109,1121529912374952103),(1110,1116998272918749241),(1111,14315123807345938333762),(1112,106115422896301),(1113,102816283844747),(1114,12550815883),(1115,6899852479376994861102),(1116,1058448728581857446),(1117,8892389104352958570671),(1118,16174817455),(1119,1139547611231699122),(1120,1094504467595583658),(1121,127005875372207),(1122,9298280537558256320614),(1123,1139547611231748312),(1124,1121524407836917846),(1125,1044962120432017583),(1126,127005875364010),(1127,1035891143059628115),(1128,1134992872366907451),(1129,562985690770702365),(1130,783706608773414958),(1131,121508115734677),(1132,1053905541636317280),(1133,116560246309013),(1134,10469769243),(1135,102816149790859),(1136,1085481871218122919),(1137,9150670557827942449320),(1138,106115154436265),(1139,102816619372691),(1140,132505715417264),(1141,136351119515694),(1142,16912711773),(1143,1135039063399211180),(1144,131955691233424),(1145,9187041551991118757917),(1146,292764765259038737),(1147,11677728785),(1148,6494024117452704669832),(1149,1135037413930442924),(1150,9298244509318241452204),(1151,1035927975893524519),(1152,102816149790893),(1153,16616688732438838669006218255830958086),(1154,2028404384168011861222355525255174),(1155,139104396083376),(1156,54407565543407564495143048),(1157,977373487780929670),(1158,100616455241779),(1159,563016481592983602),(1160,1053944579131490442),(1161,1116976274834137143),(1162,16174817449),(1163,9150422825756194070571),(1164,1135044011537268916),(1165,136905372786904),(1166,563016481593065532),(1167,129207784136843),(1168,544971292731113504),(1169,1139543212648317098),(1170,9335174029561080225960),(1171,16712106073),(1172,134705007132828),(1173,1080916691489529873),(1174,129205167063215),(1175,1139531660124684344),(1176,508963939007463441),(1177,1139544862318485724),(1178,139102986346675),(1179,9664462895),(1180,16979501149),(1181,11745444009),(1182,517946946456313882),(1183,1139477233493934136),(1184,1139472834373484592),(1185,1085497268072218825),(1186,1134992874514653275),(1187,139104932823253),(1188,1080959577744744497),(1189,4612194984015730008111),(1190,563012083009683516),(1191,12282150963),(1192,9150449786876590481433),(1193,132506655146185),(1194,563012083009585200),(1195,7084252354570109820987),(1196,121510599164104),(1197,16711876713),(1198,8855301946026721869968),(1199,9150670557827942711496),(1200,121510196510920),(1201,544999332425170969),(1202,136903694622889),(1203,129204361674891),(1204,4169450606049607680039),(1205,111611974123661),(1206,601675432936124829964601581606),(1207,8966176068551893532811),(1208,1139543212648243404),(1209,1035875196986581031),(1210,85767678812187),(1211,563012083009781808),(1212,436899747228549145),(1213,100067236249654),(1214,1121515062055010352),(1215,47830903504921),(1216,1094498968359362743),(1217,100617461874835),(1218,563016481593032760),(1219,563003285842837578),(1220,9150670511638789496864),(1221,1099011915513651410),(1222,562985691307573277),(1223,76171514199766513923891408),(1224,12282380423),(1225,563012083009732682),(1226,1121528813870252208),(1227,12953297049),(1228,50583642390587),(1229,2028466291749516060052333485178886),(1230,72845455022300008735309849),(1231,8523206506205483950226),(1232,8892375597952793968813),(1233,134702725243050),(1234,32437740740630),(1235,563003285842771994),(1236,139103993348301),(1237,1099011914909311159),(1238,508966138433773641),(1239,129207784259723),(1240,50029926785046),(1241,1121530454144155680),(1242,114905475383328),(1243,100616656593031),(1244,436899197539844125),(1245,47832447057946),(1246,7453250304037310570635),(1247,1085494518957400233),(1248,106114214731921),(1249,128100688592944),(1250,121502545149984),(1251,563013732344275035),(1252,563003285641101341),(1253,9187577559523492823249),(1254,5903647236803349586055),(1255,133605831123122),(1256,563003285842886688),(1257,48384350666807),(1258,116009685147786),(1259,16711876725),(1260,42041886256197913399341062014716526624),(1261,1035942277062131846),(1262,436899747295928345),(1263,14161469587),(1264,9298244509318241714380),(1265,1035928531555958952),(1266,123617277192009961460531234),(1268,13356163207),(1269,134698563895388),(1270,50031738896426),(1271,132504104468625),(1272,1062978718233125003),(1273,9187573022929120362528),(1274,136904701575337),(1275,1121523315976364201),(1276,1121529913046130869),(1277,132506990280809),(1278,47832514355250),(1279,127008760971399),(1280,1121530463808970968),(1281,1121530463741853863),(1282,76171514204273412018700455),(1283,1121529911972389045),(1284,8707921672960638042284),(1285,13960298567),(1286,16711065705),(1287,139104933011692),(1288,75264598474125004569256081),(1289,76171477315286115515269330),(1290,6752197464743073595478),(1291,85768349679638),(1292,129206845006024),(1293,1139544311220068533),(1294,127005875183751),(1295,8194393091590325714610098572378144),(1297,8892393607393635139616),(1298,810743601982406702),(1299,73448811145479500027363354),(1300,9187577554025263325362),(1301,97311141625888),(1302,106115087179799),(1303,133603213631642),(1304,30239925518363),(1305,109411541114962),(1306,563013181447299101),(1307,517964540790104090),(1308,129207784521837),(1309,10133700634),(1310,134697892724818),(1311,2271899778577775247328590166507581),(1312,563013732679901244),(1313,47830500843537),(1314,2535581007851665260734022372622370),(1315,563012083009781840),(1316,252561531298705554139634548742),(1317,10402136086),(1318,85217990074400),(1319,1085496718383251629),(1320,1121515062860415036),(1321,562985691509030944),(1322,517946396499173398),(1323,68725584314397),(1324,12550619187),(1325,12549775387),(1326,102816082509963),(1327,1139543212715499696),(1328,1139547611231699127),(1329,2535600816102142132265419658395682),(1330,139103053611165),(1331,139104060244125),(1332,13466573562360965169186),(1333,127005875314838),(1334,544999334170198057),(1335,563013732679901276),(1336,2069053394179905602635720538259522),(1337,134702725243034),(1338,132506990485680),(1339,73450951463264431780536494),(1340,112434676561689027271131220),(1341,1139544311555596466),(1342,1000292125438272184708288053282),(1343,127558852821063),(1344,102158438020457321854566470),(1345,106114684526737),(1347,58830449516621),(1348,2434149150677748454006948261855266),(1349,127008761258150),(1350,16644776141),(1351,102815746990219),(1352,129205166907531),(1353,134697892593714),(1354,4612231016109069262889),(1355,1139473933885128754),(1356,129205167038618),(1357,563012082808397901),(1358,133603213631654),(1359,13282196222757367775281),(1360,114905475416096),(1361,2150183021712667094620374800023562),(1362,63227757641747),(1363,132506923581645),(1365,544988885588344857),(1366,136903761952921),(1367,1135041812513849523),(1368,136904768397491),(1369,119303521927200),(1370,136905372664009),(1371,139103993299117),(1372,562985691509096480),(1373,1049465720126496918),(1374,139104932921525),(1376,139104932823221),(1377,8929066404873380454570),(1378,1089973926376145066),(1379,1049465722005479594),(1380,842273746773524627),(1381,102816619602074),(1382,136905372663977),(1383,7969754636150751019153),(1384,7084346957107501006992),(1385,623997044361407791259610415304),(1387,563016478237302816),(1388,1049465722005545110),(1389,563000535318700064),(1390,136905506881717),(1391,1094503914618151085),(1392,16980541533),(1393,30238516133913),(1394,1121529911972421813),(1395,6494033124652764766344),(1396,139104597450925),(1398,8966153550553756844200),(1399,50583642456087),(1401,414381199000346647),(1402,76171514199768163258073260),(1403,9335174030111306096793),(1405,139104932790485),(1406,32040223946946570214768650),(1407,9334876742499932282962),(1408,117269494144196338226946082),(1409,1139547611365736648),(1410,2028466285401511678323178372087835),(1411,139104597401773),(1412,1085497266528428177),(1413,1085496716772614289),(1414,12027736551604970209352),(1415,12064621030353373036610),(1416,121509726724252),(1417,12953264273),(1419,4317056072838673784854),(1422,128106057572460),(1423,1121530460586778732),(1424,12953297041),(1425,297140974714950986839901093940),(1426,121510599155912),(1427,20771621605574722358532351492748804162),(1428,1393959929388077116453983849704481997908934722),(1429,1000285777286411092848921640994),(1430,1094477525197996179),(1431,139104530170069),(1432,139104396075228),(1433,14942272563556993163270),(1434,122105197422654854925770786),(1435,292766414593589277),(1436,819754099772031030),(1437,8295805143538884311115381986312224),(1438,133605831155925),(1439,1049465722005487791),(1440,132502896590993),(1441,129205167055002),(1442,1090000317876617386),(1443,14564352146),(1444,8671010157221442347178),(1445,1035927981598785670),(1446,3911052058432072990726),(1447,132502896558225),(1448,1044962122311000233),(1449,14564352151),(1450,133603213615274),(1451,106114483224721),(1452,133603213394067),(1453,990879889489027212),(1454,1116976276981907488),(1455,1121529913046163637),(1456,1040428282691272873),(1457,12550750355),(1458,11745443879),(1460,130299711848496),(1461,130303940485293),(1462,9150670557827942441133),(1463,9297667978737956421706),(1464,98416425255046),(1466,136123914136696357036982884273683326713862),(1467,8633913996643820191879),(1468,127005875363990),(1469,96217066455174),(1470,436884901674221593),(1471,941301804506161199),(1473,941305103041044527),(1474,1135039063399309484),(1475,139102986543277),(1476,648580475258585169),(1477,130306960687260),(1478,139104597213340),(1479,9187041545943804805149),(1480,128100688822320),(1481,1121515062055239728),(1483,139104060088499),(1485,16174817453),(1486,8929305058264664907793),(1488,1035927976296177703),(1489,1121528813870399654),(1490,91812442529834),(1491,562982392705753130),(1492,4243237584543737667631),(1493,128108541304966),(1494,522480785875066930),(1495,136905372827849),(1496,1139547611231699156),(1497,1139547611298947298),(1498,139104933011682),(1499,129207784546474),(1500,136905574211810),(1501,48384350765111),(1502,702630267789516861),(1503,12886081569),(1504,1085496717980573866),(1505,684599923609698330),(1506,1080949679992823835),(1507,562985691509047338),(1508,8929021365024385925136),(1509,1089970077414260850),(1510,106114953126063),(1511,7121253958802984001682),(1512,837768498281513018),(1513,810744701695393960),(1514,100617059385479),(1515,1139547061408850093),(1516,1139547061408858292),(1517,864790096045736000),(1518,58035339234529919429312576),(1519,824256599484997767),(1520,824256600088977543),(1521,1040422783455133831),(1522,1094503917571063974),(1523,1094503917638443174),(1524,1080994218401956011),(1525,127008760971335),(1526,8338793110309358428224),(1527,14832787602),(1528,837765749569536138),(1529,9335169526511208620205),(1530,1139539913509134509),(1531,1139539913509036205),(1532,102816082665626),(1533,837755298839748666),(1534,1139543212648366256),(1535,9297978721614351261750),(1536,138548934877277),(1537,8486321992267675230262),(1538,102816216883354),(1539,1139544862251368620),(1540,76473561182699992212930731),(1541,96768768680071),(1542,1058470170803527855),(1543,1058448728514551943),(1544,127005405601927),(1545,96768768532615),(1547,130304678682797),(1548,1085496717980590253),(1549,824256600223375531),(1550,134702725243019),(1551,544997684567400496),(1552,4464621031976145002543),(1553,134705611301043),(1554,1121528814205984944),(1555,436899197002973213),(1556,139104597450987),(1557,139104597450957),(1558,1139547611366039761),(1559,1099011912291991708),(1561,486447590205251631),(1562,1121523315976298665),(1563,1121524415823773900),(1564,111612913737874),(1565,1139544861982654621),(1566,517972787932479526),(1567,106114617548970),(1568,1117024664621293736),(1569,10201538649),(1570,16644243545),(1571,563003285641371677),(1572,106114617516192),(1573,132506721837229),(1574,134702456807590),(1575,8597119597583875055756),(1576,1053925882802675799),(1577,1089954680358510679),(1578,12953444525),(1579,1089973376687440038),(1580,9150449805020680085568),(1581,129204428857517),(1582,129204428857483),(1583,1067447679351627914),(1584,76472675432724834878128272),(1585,128104917229737),(1586,15637799081),(1587,9298280541963685331113),(1588,508966136890007569),(1589,15570501721),(1590,62128178995217),(1591,842269347921715334),(1592,37783396497493888617611329),(1593,139104933011688),(1594,1121531011081502901),(1595,7969808679346547925128),(1596,2028448957264014187368892887875590),(1597,75263159357832243644145800),(1598,14564303000),(1599,9298276039463032750258),(1600,563013731270271005),(1601,1260133677798936866936261169511950583194779682),(1604,517972787999858726),(1605,508960090381090833),(1606,11812593703),(1608,156546505898356639173873874174679359504390),(1609,599232499111751435999570624679),(1611,9187577558970112794791),(1612,1094498966211616915),(1613,4929100957977402469016370397888576),(1614,9187577558970112794774),(1615,9150666051479267508390),(1616,134156727894237),(1617,7674638263316085186705),(1618,71335294344893546842390699),(1619,8929061901823508881577),(1620,136905574195431),(1621,17115838912022541379696567684838801414),(1622,1121523862846480534),(1623,133602945179814),(1624,9187573055370485473455),(1625,810744151738220678),(1626,1116991675178483832),(1627,63228361768982),(1628,133047350132758),(1629,1135040155125456982),(1630,132503701938349),(1631,85772310077578),(1632,102816283861139),(1633,102816283811987),(1634,139104395952301),(1635,522480785270988887),(1636,9335169527061702672557),(1637,130304678707373),(1638,8966153550553756868782),(1639,76171477310752275358351477),(1640,124806650757288),(1641,842273747646120104),(1642,6641602578041531351174),(1643,9298249016208954138736),(1644,106114617532583),(1645,2028392006581302911773276692037642),(1646,247610677466957843638193053736),(1647,11695686131284848214050),(1648,12953444521),(1649,111612980969628),(1650,517963990832963609),(1651,544999334170386488),(1652,623994324093805683560018182311),(1653,7121285486199533084817),(1654,133603213631658),(1655,842270998262898835),(1656,133603213631623),(1657,842273747176325270),(1658,842273747176317063),(1659,153824247165813226898073070772647151149090),(1660,100617126535303),(1661,1040434330542137483),(1662,139104932831445),(1663,7969817682696907849863),(1664,16711819465),(1665,114362766925959),(1666,9298262511619103187123),(1667,76473708765688922161709233),(1668,9298240006267967250602),(1670,100617126535337),(1671,127005875388591),(1672,1040434330542112918),(1673,9298280542513910939817),(1674,544988887400505376),(1675,170161290386944800003175935223805742743586),(1676,391843957598109721),(1677,544983387358937113),(1678,10469466139),(1679,100617059377302),(1680,102816082665619),(1681,810742502403670154),(1682,9335174032310597648560),(1683,12215058455),(1684,100617462005907),(1685,8928908745346887942176),(1686,75264524642109965081100456),(1687,702641815480746077),(1688,810742502202245213),(1689,98967590600800),(1690,837755298705260571),(1691,102264782405655),(1692,9663946777),(1693,102264245534767),(1694,128652524994607),(1695,9664413743),(1696,11678122080),(1697,6751774069747144278042),(1698,9150620988537844391975),(1699,133050571571247),(1700,136349106503727),(1701,132506721845393),(1702,47832514355238),(1703,129205167055017),(1704,1139544311555645621),(1705,1058448729051619463),(1706,747680010643497031),(1707,94011465785382),(1708,508942496047685664),(1709,842273747176177799),(1710,9298240006267967234218),(1711,14905496164052754554914),(1713,134702725259445),(1715,106113140523030),(1716,76170148775871153234411665),(1717,85768349949985),(1718,106114617442449),(1719,1099011913835569335),(1720,1139477232420061240),(1721,563003285104230429),(1722,1067467472507240593),(1723,720662262377971805),(1724,9664380975),(1725,11678122070),(1726,122408351372412926619615298),(1727,19940793260981850140194676532354359330),(1730,810745251450986582),(1731,5313171253318732398624),(1732,123315045737123898500644930),(1733,100616455266439),(1734,837770148085809267),(1735,127008761045127),(1736,102816485163155),(1738,123617129618052973334986786),(1740,6899789433930282745942),(1741,37783396483989134968823856),(1742,37783396483986936012668976),(1743,7674606734820158677137),(1745,16949685320931284596141119062757670946),(1746,741812408192726993117202841955650102755032391075051618336),(1747,1058472918575931567),(1748,6494042136799083577430),(1749,127005405601961),(1751,9187573052624927580329),(1752,990878240020267041),(1754,563012083009732650),(1755,1085466478122491990),(1756,53330676514872),(1758,11745443889),(1759,1139547611231772903),(1760,129758144340138),(1761,132506923409578),(1762,563003285641543712),(1763,1121523315976601804),(1765,4612194972466428485649),(1766,8633913992244163068039),(1767,4612194978517701885969),(1769,1139543208688459933),(1770,9149972405865710747680),(1771,5771894817),(1772,68723436568605),(1773,106114617417873),(1774,508966137292521489),(1775,132506721984657),(1776,1085484071919157417),(1777,74960485185533728843497504),(1778,436899197137412125),(1780,1098977826827378841),(1781,8006535508465203986464),(1784,508966138030858257),(1789,136904768585881),(1790,1121528812057993369),(1791,9335174030111305703577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137428c81a11249 0x1fd44ec86a90ff6 0x37aa28cc58d0fe2 0x1634658885f1b0a) (w 0x68c2f78c068d53 0x230c3548c5713b3 0xb143fb8519038e 0x1e0c06a858d0042)) (q (w 0x860d287f10122 0x1fd206accc90ead 0xb163aa87f310d2 0x14660d085830121) (w 0x14642748ca51245 0x6942b9823d0346 0xfec32945198042 0x1fc43ab81ed1126))) (q (q (w 0x278a2c1c1a50ae6 0x8bc4918ae90b7a 0x69411e8583033e 0x15cc52f80910042) (w 0x8622c1c519034a 0x248c2ab80571992 0x8f428c858309d2 0x14660d285730042)) (q (w 0x13942c1c2af14f5 0x299459b872e8ca7 0x1aa420b89428d53 0x15cc3e582550516) (w 0x250c55080a09287 0x6840d18b310942 0x8411e87f10f6a 0x29dc52f4943834a)))) (q (q (q (w 0x329c04849e78ae6 0x279c06a823d13ce 0x14644a18a5f047a 0x3560d280210ae6) (w 0x1ed228cc1a70a01 0x1ff430d87f1058a 0x1fe412e81a50a86 0xb1601087cb01aa)) (q (w 0x18cc31885790181 0xda41a0872f14ca 0x1ed43ab81c31516 0x24432984e504ba) (w 0x23040d38d568183 0x3040cf857b193e 0x3063fc825d09ca 0x11fc2d9843909a9))) (q (q (w 0x1adc34584df0b9e 0x220c59d83fd0806 0xb1427a80c10ff6 0x150c06a87f904ba) (w 0x1ed43aa87f30fbe 0x840d287cb0fe2 0x11ac1dc40c18ffa 0xea429c803907f6)) (q (w 0x29943ab84d709aa 0x18bc31985e90942 0x7c42ce808c8073 0x1ba41438175006a) (w 0x1cbc0d3803900e2 0x1ed40fd8b37048e 0x35631c83668073 0x182c307843f0bb9))))) (q (q (q (q (w 0xd7c32386cf0d46 0x95c37480d5067a 0x74c01c825504b6 0xb843aa87f30eae) (w 0x1ed40fd861b0122 0xa046bc40398b5a 0x3560cf858111c6 0xe604885830071)) (q (w 0xc5c162ca690ae1 0xda41b5833f067a 0x16a420986e88b07 0xf4c2c1825504b6) (w 0x1374619854d0abe 0x262406a80390ff6 0x186c3aa87f30b1a 0x1ed43fa81fb0ffa))) (q (q (w 0x100c6d240398fe2 0x35612e888307fa 0x139c01c86398ff2 0xb843aa87f30fbe) (w 0x1ed43fe87f10122 0xf4c2b840398fee 0x368a329cc330a9a 0xcfc19e836b062e)) (q (w 0xb843aa87f306d2 0x1ed40fd87fd0122 0x14bc6a546a389ea 0x14b420b85aa8d6f) (w 0x18c42bf8960882f 0xabc2f485c50c5e 0x105c04886b70eae 0x258620985a89287)))) (q (q (q (w 0x1ed24a1c9430b02 0x2d40a2497592ea 0x25d4532817513cf 0x1adc19687570202) (w 0x288620b87b503f6 0xe1414b85f305bd 0x52c08080670216 0x29943da80b5028a)) (q (w 0x5d40a3410b82ea 0x4044ba806514ca 0x1ed40fd832d1442 0x11642fc4975882e) (w 0x16040328c3b0296 0x29940ba810b0eae 0x26fc4ba83410e5e 0x250c3fd84eb1312))) (q (q (w 0x95412d86e9082e 0x1ed43fb80910d46 0x3043fb86390072 0x1d543f987df0ffa) (w 0x1f2c04882e10f6a 0xe601081a50fe2 0x864397822f1ba5 0x155c1b480570682)) (q (w 0x1ed42dd84e91246 0x95452f40c18ae6 0x30611e85730182 0x91c1e981ab0589) (w 0x1fec26e8c330a9a 0xd0419e872f0cc2 0x1d543f98369067e 0x1ed40fd858d0c36)))))) (q (q (q (q (q (w 0x6ae53080908217 0x191c1e986c50ae1 0x171c14d8c330a9a 0x1fcc0d587fb09ba) (w 0x7ec2c6861b0eaa 0x42c12b82590f6a 0x1fec26e86528357 0x1cbc32386610d8a)) (q (w 0x95c0d58341067a 0x139c0fd810b04b2 0x1fcc3fa80c10fee 0x163430d87b50eaa) (w 0x224c61687888183 0x42e060852b0ae6 0x1ba42c086b70ead 0xda412a825b184a))) (q (q (w 0x30ea0d5c52b157a 0x16043a283a9185a 0x13ac4fb850d0eae 0x6ac1a0872f0d2e) (w 0x13d42958abd0216 0x30604887b50182 0x1a2c26a84a30fdd 0xff430b864708d6)) (q (w 0x26b42cc85150a36 0x13a4504855f0b2e 0xd0419e872f0cc2 0x1fcc3ef8369067e) (w 0x1fd43f887b50eaa 0x1ba462786168217 0x8c41fd840708d6 0x156426b84d5045e)))) (q (q (q (w 0x18cc27484a10d52 0x1ed4085857b141e 0x1fe412e823d0fe2 0xe44249410b8182) (w 0x1d5c2f68aad0386 0x6ae55e86130c2e 0x70c4fa83ab0a21 0x17bc35487570a62)) (q (w 0x1ed4048862f0c66 0xe1453289468433 0x8642bc81ab0a62 0x1ed41b483410e5e) (w 0x2acc30b41ab8122 0x128435485310433 0x42c0d5857b0c66 0x1fe412e87f10f6a))) (q (q (w 0x1f2c0d280390182 0x1b3c21d410b8042 0x1140d986470546 0xdac2a6824703ae) (w 0x1fcc3ef87fb09ba 0xcf45da81fb0eaa 0x1fd42738369067e 0x1fe412e85ff0c36)) (q (w 0x2e9428741ab8fee 0x6ce06087f904ba 0x6ce0d9853114cd 0x91c0d38b910a1d) (w 0x1a5c27581b30abe 0x13d46ac83410e5e 0x42c3fb81fb0356 0xe406087f904ba))))) (q (q (q (q (w 0x6943e587b50042 0xe66c282508043 0x306298848f0c2d 0x82085c4dd0a99) (w 0x863e587f102d6 0x315a0d2c1ad1669 0x2f417d41ab8376 0x21c079814a8367)) (q (w 0xa6e57a85a681e7 0xa8e295827913c5 0x1f74162c9d10f99 0x105e4e8879e8753) (w 0x3532154c66f0551 0x1f343cf85718612 0x171e24b8bba8b77 0x129c3ee85710f5d))) (q (q (w 0x129c40645718b76 0x13542b885bb908e 0x3ea2b8c251034e 0x274440645f9804a) (w 0x55c2b84639908e 0x194e14b82f08ae3 0x292c19b466f834e 0x22a4069866f0d2f)) (q (w 0x15c60ab82510ae2 0x522351c20511f9 0x9840cb46a998be 0xd9c1b482ff060a) (w 0x1ade12d892084c3 0x15c4362c071003d 0x250e21185b68f13 0x95420b89210589)))) (q (q (q (w 0x1f7449087ae858b 0x65a162c255058a 0x26ec18289759666 0xb1616286389313) (w 0x1a2c32281111375 0x203425384d707fe 0x1dcc423806d00de 0x11b445487eb104e)) (q (w 0x1e24162847508e6 0x27443ad463982ae 0x7c46f8251038a 0x2a3a3c4c8e700e2) (w 0x288644f89bf8422 0x239c3c486c519f2 0x227412483388f13 0x9d46698be105ee))) (q (q (w 0x1324253880904de 0x21c4510831f09aa 0x1e263c486c511ce 0x239c43889bf0da1) (w 0x18e43c484750d8a 0xbb231cc1570302 0x34c4dd8a2194b6 0x55c370830914bf)) (q (w 0x27443754a618dca 0x1be423a8a6982ae 0x1be231cc6390df6 0x8c40a44a6194c2) (w 0x11d44e84a778672 0x2a164e4872694f7 0x2a12545c26d1201 0xbb2554c4750612))))))) (q (q (q (q (q (q (w 0x11d454280d314b2 0x2aa44e48727149a 0x4244074a8588ea 0x1d04554c0d302aa) (w 0x2a165428abf8f5e 0x55c56ac8871019 0x2a143d681750e7e 0x2a160ab863902ea)) (q (w 0x1f6c39584751391 0x311c3934aeb8fba 0x193c08e4af188ea 0x25c4e8863d8c7a) (w 0x1cb439081af00e6 0x27246a682ed02aa 0x11d4578830901a6 0x1eb2327c31f157e))) (q (q (w 0x2baa55fc73f15aa 0x18e40ba8157150a 0x2b564e88730950b 0x2f417c8331049d) (w 0x2b52578c10102aa 0x334c19a4ad5988e 0x94c12781bb04da 0x11d456a889f0422)) (q (w 0x93a56ac87111ce 0x1b441aa82111456 0x21c456a88470e7e 0x8cc19c4a2b91ce) (w 0x11d447684d495ab 0x95c56d867295eb 0x38c4698db904b2 0x12e4515801f05c2)))) (q (q (q (w 0x2bd4423873f06aa 0x295a515c15702ea 0x28ac5754af98846 0x5d4515c157150a) (w 0x22b452f46398c72 0x21c445b4a5f8f42 0xad419c8071003e 0x1b52542c6ed066e)) (q (w 0x18941b483db0456 0x21c447b46d595ae 0x2a14090811f0ebe 0x18e4376815714be) (w 0x22b44c64aeb8302 0x2c5640e87cf0e66 0x2c6617c80bd142d 0x1b5440b89fb0c11))) (q (q (w 0x95425d855f1a2e 0xda43138625062e 0x20642e6898d15ae 0x1d744088b19056e) (w 0x1f3c39983550fc6 0x289c40c44bb903a 0x5d425d8b148dab 0x55c31c881b15d6)) (q (w 0x2ce429b87a88c73 0x47432886a693f7 0x2eec216c099085a 0x1a9e3cf89bb0082) (w 0x2bae370826913f5 0x1944001c0030239 0xdd46be868b032e 0x26ec020842d08d2))))) (q (q (q (q (w 0x8ac57580d305fe 0x185c2e5862509e2 0x1a9c23584730c2a 0x17d425a84b1094e) (w 0xa08ec36903b6 0x1a2c0cb86510002 0x129c25884b51afa 0xdd41bc84688003)) (q (w 0x136403d86ea8007 0xde42d9407b86d2 0xbfc4dd800106f6 0x76c57584f10456) (w 0x185c2e583690c4a 0x1ec23584730c2a 0x36e408e85f5094e 0x90c128801e8003))) (q (q (w 0xaa203dc255034e 0x7a08ec18b012e 0x84c403422b9a7e 0x28c2154cd3f003e) (w 0x10b6069815500f6 0x7c1b4825b0dc2 0xc7c0008339040a 0x5d419b82970256)) (q (w 0x304429e400182ae 0xda412a85a91292 0x123c1f783e9033a 0x1854309804f00d2) (w 0xb6c15883390292 0x40d081a3016a 0x55c31c8175066e 0x101c2b08c688003)))) (q (q (q (w 0x1bac2d288090ca3 0x52403483ef07d2 0x844632861701e2 0x5d469f82a9003e) (w 0x7a154c7230672 0x14dc632885d0362 0x11ac178861713ea 0xaa4353c9d10e06)) (q (w 0x18e40ba81570e46 0x119a154c0d3052e 0x11ac1f483f9070e 0x18544b5804f00d2) (w 0xaa405a82db0292 0x34c19c81750c72 0x61c37789748553 0x34fc03880750006))) (q (q (w 0xbb40aa83051462 0x34c1548205003e 0x55c0ba8337052e 0x419c834f06a6) (w 0x7c1098c668553 0x95413488f50f52 0x195c33a831b06d6 0x1e8c2ff80e303a6)) (q (w 0x11ac20b48f58e8e 0x25d6102897a882f 0x105c30a82db0e46 0xce415486e111ea) (w 0xcdc0008353069e 0x631c817502ae 0xc14132c26506d5 0x23d60ab8a4a8553)))))) (q (q (q (q (q (w 0x94c4bd4aeb81a6 0xcd258ac331004a 0x25d659c8b1512ea 0x25d42f28a370f55) (w 0x55405e80fb0066 0x1e7c25384170c2a 0x47c0998aeb0e92 0x55c00081010242)) (q (w 0x982000c63902ea 0xaa4345868913ca 0x135c239846d07fe 0xd62154c4a713a2) (w 0x2c3c1c7441799be 0x25d652687ae8e93 0x37c44204aeb82ae 0x8b4128872304ea))) (q (q (w 0x18fc3ca81a7043e 0xbc431b864304c2 0xc1417f806f00e2 0x55417681150222) (w 0x1ddc41487ed02ae 0xa5c06981750df6 0x1e562358bba84c3 0xb6c42286150846)) (q (w 0x203c19b82610566 0x18e40008aeb0f5e 0x1b0c1378cd28003 0xbec5788b790376) (w 0x55403880bd003e 0xbea130c2b70202 0x29a406c846b0bf2 0x239c0ab82610026)))) (q (q (q (w 0x2bae51d82f88bf3 0x40409081330bf2 0x334a099c17502ae 0x3c417d81e914ee) (w 0x17e630a861301da 0x2bc64db8a770015 0x2c3e19c804f0291 0x341405b8af10326)) (q (w 0xcdc47382ab0bf2 0x4ce00086390266 0x227c06c826105f1 0x227a58ac8e70242) (w 0x341405b8af1161e 0xcdc47382ab0bf2 0x409986fb162a 0x631c815702ea))) (q (q (w 0x1c9a099c4e5176d 0x2c560aa84b901a6 0x93a2bec57d0ab5 0xbfc59a4b1984da) (w 0x2d9e1aa85f49637 0x1c9a5b9c9bb0e4e 0x2c545b94b819376 0x2dce29b829a962b)) (q (w 0x18e40ab81011629 0x25d60ab89750002 0x5400f82110d91 0x18fc0cb8637035a) (w 0x2c5639087350e5a 0x17d40e98353069e 0xbfc58a4b918e46 0x2e4410f82ed060a))))) (q (q (q (q (w 0xa5c15982bb0672 0x1cc408a811101a6 0x26ec4768b67066e 0x172c52c85b6962b) (w 0x2e462c9846b0c2a 0x2d9c39e87310846 0x2c564768b1501a6 0x18e4000897502ae)) (q (w 0x1c9c1aa88f292eb 0x18e40ab897511e7 0x55c55449758002 0x4b40aa4aa98e82) (w 0x25d455487ae972b 0x2a4c30a49758002 0x1cc451b873c9553 0x14c2fa835519da))) (q (q (w 0x239c08088ed0246 0x2aa25cfc1571733 0x108c4e88ba588d6 0x1cc414b82b70e7a) (w 0x33fa5f0c355066e 0x341422c81930062 0x17d260ac8e70c2a 0x55c4768be197c2)) (q (w 0x28dc4074b9f973e 0x30c615b88450202 0xcd406c8053113d 0x149a619c8e705f2) (w 0x23b461845278502 0x30c45cf8c329863 0x42451b4c31973e 0x30ee3a0880f1867)))) (q (q (q (w 0x30c4517884511da 0x18e40008975173e 0x1b143538bdc8003 0xce43cc80d30dca) (w 0x34c4f982971496 0x7bc01d46a78f32 0x2dc00480a701f6 0xb6c2fd82c10702)) (q (w 0x164c23586150c2e 0x1f743e686a70fb2 0x1f32353c79901a6 0xcdc3ee86a7094e) (w 0x5d43cc80d31496 0x25d60c086a782ae 0x1cac0ab88870f99 0x431c87990d4e))) (q (q (w 0x2bc458787508d4f 0x9842fc8d05016e 0x98647381570556 0x48460e8a7717b5) (w 0x185c30a875103d2 0xbdc07680e901b2 0x60413088e705f2 0x437286a70c72)) (q (w 0x1f6461987cc84c3 0x5d439584b9056e 0x22cc3a845f98fba 0x17e417c833701b2) (w 0x4353826111ce 0x9864df88f68003 0x11ac0768d5513a5 0x6f40f58c650c2e)))))))) (q (q (q (q (q (q (q (w 0x23dc5fc8d331816 0xacc15d82610ebe 0x9865d2846483d7 0x7ac40c85f98846) (w 0x34c0f5c6ed1002 0x55c52682970f42 0x23d419b46a78f42 0x18e40c080d30d4e)) (q (w 0x285a31cc0010f42 0x23d60ab86a781a6 0x43d0863902ea 0x1d7c45b8a8e8c73) (w 0x4038801f10e2 0x1bb40c0863911ce 0x2be440c48f78002 0x293640e8801056e))) (q (q (w 0xcdc53bc0bd1495 0x1ccc0ab8a4d05f2 0x447b8af182ea 0x1c437a40018c72) (w 0x4044dd897a8c73 0x7b4391822f0672 0x185c30a82db06da 0x23de47684d508d6)) (q (w 0x185416d8ce10e45 0x119257cc4d508d6 0x19c423586370132 0xb1c16d831d0c2a) (w 0x75c00d8251179a 0xc02081a7030e 0x34c4dd82f105da 0x19c62ff829706ba)))) (q (q (q (w 0x1c9c3d784b915f1 0x55c47b8c550ce2 0x19c60bd817701c6 0x231465485bd0a1d) (w 0x1b6247bc8411066 0x34fc57cc88700e2 0x2032587c01f12f6 0x1cfa5cfc1571a2a)) (q (w 0x2e7c0ab88871a2a 0x13525cfc17711da 0x23b45cf8ba59152 0x19c6338817702ae) (w 0x26ea5cfc4750df1 0x25525eec15710aa 0x1ea43d38c31880e 0xdb445e821304aa))) (q (q (w 0x2f743d786e1066a 0x5ec3388b0f02f6 0x2dca338c15702ee 0x14dc6694b0f850a) (w 0x20245b9c6171736 0x135c26a840708d6 0x30cc41e4bdd8dd6 0x30cc37b4c4f8e76)) (q (w 0x313a634c6d918bf 0x13546e7846b16e6 0x30141b64b73856e 0x2f745b98c68990b) (w 0x5ec0bb8157056e 0x2f7660e800e96e7 0x185c30a81e9031e 0xbdc45880ed01b2))))) (q (q (q (q (w 0x211260ec8e705f2 0x307415b8b731876 0x4338817711da 0x23945e68bd296e7) (w 0xaac038801f18aa 0x1b6462f86ea983b 0x317e15b88ed183a 0x11d439f89b11019)) (q (w 0x23b417c80bd09aa 0x5dc0ab8b7318be 0x19c6000867102f6 0x13542038475107d) (w 0x1a9c3d04b7389ae 0x40bb86710d4f 0x22d43af4c5f82ae 0x307447382f901b2))) (q (q (w 0x5ec33886ed18be 0x81436240018002 0x307663282188ce3 0x7a62fc5330a21) (w 0xacc3918071183a 0x11545574c698ce2 0x31a45598aaf8c2a 0x2c1469f4c878942)) (q (w 0x554176834f060a 0x87c102801f0bea 0x1bbc36d86e7052e 0x1d45994b058dc2) (w 0x307400f8d3f191f 0xd4c1a781971376 0xacc39185f503a6 0x2c1437786db0dce)))) (q (q (q (w 0x1baa582c6e101a6 0xa5c58286f70bf2 0x321c25086e101a6 0x164c2358aae960b) (w 0x34c4078c69108a 0x25d458287af0df6 0x4dc19c84a102ae 0x2dca4bac0010302)) (q (w 0xb1423a8cb504ea 0x19c4250801f0ae2 0x60400081370672 0x1c4159897502ae) (w 0x1dcc154880c8ce3 0xb1423a87eb104e 0x1f32154c1570ae2 0x1f6c3ec84750b26))) (q (q (w 0xb1415486c4858b 0x55c3388ba501a6 0xaa64ba80010942 0xb16069830905d9) (w 0xaa43ee87af108e 0x25d4530829712ea 0xaa40ba84c68553 0x4dc19b42a98002)) (q (w 0xaa4338c4c70ae3 0x1c45cf42a98002 0x298622a8d0492eb 0x298425081571365) (w 0x1e224d9c0010552 0x4c3688aaf88ea 0x29a2582c871137e 0x5d415481570f12)))))) (q (q (q (q (q (w 0x5d4582801f12ea 0x211a3c4c1570552 0x55c3c486fb155e 0xad44d981750552) (w 0x28ac0c042a98552 0x433889b30552 0x131e0bb84c68553 0x7aa154c0010552)) (q (w 0x34c14b8175026e 0x23d20f5c0010552 0x22da0f5c1eb0552 0xbec19c801f038a) (w 0x1bb4076813700e2 0x298457886150302 0xaa40f587a1056a 0x55c52f41eb8002))) (q (q (w 0x4dc54247898552 0x206c3c484bb02ea 0x4154815703d6 0x426380010ce2) (w 0x7ae23b87088003 0x113c154c3b30925 0x189a263c6150c26 0xa1c2d54671894e)) (q (w 0x1c123c4c4130a6e 0x1c22098c9130262 0x1c3a45bc91312a2 0x8345e0491393a2) (w 0x25d604c863c92a3 0x20224d9c2731a19 0x348a515c01f1ab2 0x147c1604a5f801e)))) (q (q (q (w 0x298608f81371582 0x1bda534c9430ded 0x7c038885f0bf2 0x217c16045f9852e) (w 0x2a1600087430156 0x17e62fc80d312f5 0x86c0a4857900d1 0xb04119800d0162)) (q (w 0x8aa557c51f0c66 0x2bc623581750bf2 0x55434580750209 0x17b431984c5079a) (w 0x200c00f88910466 0x41639887e10eb2 0xb0446d80a701f5 0xd430a885f0bda))) (q (q (w 0x34c0824b058e86 0x266c2db41058f3e 0x1cd4390873d173f 0x554084811500ea) (w 0x11742db87aa974b 0x7c0828ba501a6 0x13141e685e10b96 0x22442f682330c66)) (q (w 0x2f0614b83390e46 0x2f0260ec0710dc9 0x2bc40c08b05150a 0x1d0c236847302ae) (w 0x1c9a542c46b0002 0x2f063cf8af19372 0x2f02634c5e11719 0x55c0808a611376))))) (q (q (q (q (w 0x29945574a618002 0x2f065328ac0955f 0x34fc2fc848f155e 0x2abe00f81750672) (w 0x8cc643c9c50c65 0x1d0c5828722992b 0x2b045c58780960b 0x2c1664a8b049717)) (q (w 0x321e10d8579190d 0x2e2c160800d155a 0x2c142468c69192a 0x2c1600081570672) (w 0x139c55685791b81 0x178463987610a66 0x2c140c04b8b891a 0x2a145308001155e))) (q (q (w 0x2a16443873294c3 0x2004557c7a108f2 0x298600f815714c2 0x2ab430b853b0709) (w 0x17b410d8a5f0af2 0x2b0431986310466 0x2c162b88335116a 0x126a652c03501f5)) (q (w 0x5542508ca788ba 0x297c08282330c66 0x48c052809f194a 0xcdc19a88b50202) (w 0x11b4239846b0e86 0x440078122820b 0x155e50c85569963 0x1e82082c1050d4d)))) (q (q (q (w 0x297c64a86a79376 0x40419a8743194a 0x22d4091809f014a 0x32546434a19866e) (w 0xcd450c8aad0d4e 0x41419b88b50202 0x45308b050302 0x157c2cb410582ae)) (q (w 0x4d619c81350476 0x61c0eb86ef082d 0x21cc1238071059e 0x55c09a81f306d2) (w 0x87c095861b063e 0xa4412f8639026b 0x1a9e30b8515003e 0x28662c08baf14cd))) (q (q (w 0x1a9c37289310fad 0x145400f8a1904be 0xb3c64146a78c2e 0xc43986db0dde) (w 0x1bd4372836900e2 0x97c17d80bd00e2 0x334c0e9853703d2 0x5d400f81570d4e)) (q (w 0x11b4530c6170a2a 0x7c49b846b08e6 0x321e08281750002 0x128c233838914c1) (w 0x136426a80bd10ba 0x27d429b81e905f6 0x185c11586a719a6 0x29a2353c17502ae))))))) (q (q (q (q (q (q (w 0x2834530c4d9080e 0x307431c8157026a 0x286400f829104be 0x7c5308638826b) (w 0xa444da85aa8523 0x7a40f286130b96 0xbec69f813519a6 0x7c0ab86a701da)) (q (w 0x24dc15b829702ea 0x46438175003e 0x22d40c84135820a 0x4d4148c991066a) (w 0x324209ac10511ce 0x1cc2cd85b707fa 0x156a31cc25d00ea 0x15ee106857b19c6))) (q (q (w 0x104c14085810b51 0x7c31c88090d4f 0x185c28a86150b96 0x26d63f087591006) (w 0x334c3c486391011 0x1f843e6880b136a 0xa5c00f88030eb2 0x145430a85cb056e)) (q (w 0x117457746398c2e 0x166c1eb84cb174a 0xadc14b825d0b2e 0x12a461949b588e6) (w 0x313a50cc72b0fb2 0x7c4da873b0952 0x185c28a86150b96 0x286435382b708d6)))) (q (q (q (w 0x26d45e246a7856e 0x172c15b8a1902aa 0x11ac30b85150c2a 0x334c3c48ca5017a) (w 0x236c00f86390d4e 0x11cc23586150bda 0x250c40c463988da 0x18542e586391002)) (q (w 0x1a9e15b829708d6 0xfe405e8abb1755 0x48c1fd8155000e 0xce467184d90202) (w 0x2e5426a49b5992a 0x1e246528a2b017a 0x1cc447389b519a6 0x18542f688db0c2e))) (q (q (w 0x26be10b89ae936b 0xe124dac9b50f99 0x135425086330b0a 0xd3425988609433) (w 0x135420183fd06a2 0x1e244048a2b09b2 0x200c50c8cd303a6 0x123439887e10eb2)) (q (w 0x20043e689b5091e 0x1cf24dac18102ae 0x286626a84a91286 0x18542e582b7052e) (w 0x29a62e58a1894c3 0x18bc31885850989 0x280a50cca190b96 0x334c688878914d2))))) (q (q (q (q (w 0x286417d82b7052e 0x55c53080ed091a 0x286615b82970002 0xadc40c82971551) (w 0x1614549862e94c3 0x1d7c1e389da94d3 0x29a417d8d1119ea 0x29842478aad081a)) (q (w 0x23742118155017a 0x1a9c4da8a191032 0x604473800102ae 0x41415b8297026a) (w 0x41608288e70522 0x106c21188970fb1 0x1a9e0ba8d78826b 0xd545c74897803e))) (q (q (w 0x44c45749b58e5e 0x127421b83cf00e6 0x135c26a83a10936 0x286608484a902aa) (w 0x29863aa87f30fbe 0x1e7439787ef0fe2 0x1d463c4a6982ae 0x12742148437079e)) (q (w 0x135c26a83a10936 0x1fec549c1090952 0x1cbc53482b71553 0x1f7c00f8157112e) (w 0x1fc43f787550fe6 0x1a9c4da4897820a 0x7c3ff87cb02ae 0x298400f46a7820a)))) (q (q (q (w 0x2c1439787ef0f3a 0x226a4dac7f102ae 0x29864738991116a 0x41444b86a7136a) (w 0x1e7c16287cc820b 0xc246a442c5901a 0x7c4bd80d305da 0x5d400f8c1d052e)) (q (w 0xc2439f46a7820a 0x34c0aa82ed0212 0x65a4dac297112f 0xda418b831306a2) (w 0x1c8a534c25d10e6 0x2bc255dc281050e 0x1e624dac9b51152 0x26d4577c72b110e))) (q (q (w 0x4140ab82c50d4e 0x15cc41c42c5852e 0x2e7c37b46a7907e 0x1c403a80730db6) (w 0x172c30484ef0746 0x136425084a50c62 0x35244dac47509aa 0x55c0ba801f0456)) (q (w 0x29a434e8408960b 0x18241d1868906fa 0x12cc25b86310b96 0xdf626a84d90942) (w 0x11d43f087591006 0x7c03c8157101a 0x29a61e4855a8d3b 0x210a34ec69d0e61)))))) (q (q (q (q (q (w 0x209c3b9873f1526 0x1d9c5494b8f8fd6 0x20dc39c88210fca 0x20861c386648fcb) (w 0xfec39e83c907f2 0x135426c84a91a5e 0xad45eb8cd3136e 0x20de15b8b8f08ea)) (q (w 0x16e41cd84dd14e1 0x1cd439e84230cca 0x12a425284a30e5a 0x1f963f284d509b2) (w 0x1a745c78475106e 0xa5c000801f02ae 0x2a4c3ec469d856e 0x1d3c3e487cd0e56))) (q (q (w 0x7c0ab869d0fa2 0xb1415b8b050302 0xb160828001052e 0x1a9a34ec4750991) (w 0x29c62af86f91be2 0x2c1637b84c91079 0x136437084070f51 0x29c653884751242)) (q (w 0x1f6c372869d0fad 0x150c2b9825f14e2 0xcd445a82330436 0x55c0ba85710c66) (w 0x1ec490425f803e 0x29c603d836a8d3b 0x1f341848b959a9a 0x1cfa5cfc80d0f3e)))) (q (q (q (w 0x1dcc3d68ba59432 0x2eae00f87eb104e 0x96412b82cd082d 0x24843068db9112e) (w 0x1c8439a83090c36 0x11d45788475110e 0x7c18f8bab112f 0x97c5cf8aef15e3)) (q (w 0xb14000810502ae 0x8ae0ba822a84bf 0x1d64401837d003d 0x1e4398837d8fc2) (w 0x29a610b8a6895df 0x11d41158aef0301 0x4140ab880d0f9a 0x21f42c9422b8002))) (q (q (w 0x352423a8b0515df 0x86c2b9855107ba 0x22d4319811f0466 0x5d42b88337066a) (w 0x5522b8c01f02ae 0x55c582c4d5194e 0x2eae39f81090952 0x12a45e2c1091609)) (q (w 0x313e24b84649867 0x11d463cc4d502aa 0x2eac17c80bd190f 0x97c115857102ae) (w 0x4160008105058a 0x7a115c157155d 0x2a5c24d425f88f2 0xadc40c82c58846))))) (q (q (q (q (w 0x2bac46e8801052e 0x8ac12f88dd08f3 0x55c00081051002 0x28643974105803e) (w 0x181212fc1750457 0xff4341457186aa 0x1e7412f8d78952f 0x1d543f987df02ae)) (q (w 0x7c08287f10fde 0x7c0828d7884bf 0x1fec15b8a60955f 0x2abc0ba872f1526) (w 0x1d543f887ef04be 0x7c08287df0fe6 0x8cc561410582ae 0x86c5b1425f8346))) (q (q (w 0x301c2f782c1001a 0x1db419a4a6184be 0x14dc14385a68edb 0x334452f8558955f) (w 0x139c2bc8aac9587 0x31cc24685330ec2 0x178415987230c2a 0x2ab43a182c09757)) (q (w 0x298410d857f001a 0xd6a530cad50672 0x2ba411785ed0c9a 0x2982326cad50672) (w 0x19363268bab0ae6 0x1b82530cdff155d 0x7c2557c6f90612 0x351401a82870a5e)))) (q (q (q (w 0xacc1788cb5034e 0x13525d5c7ad052e 0xbda49cc60d1272 0x2c0078c91831e) (w 0x329606c8d5a992b 0x1c8c15b8ad517b1 0x337e0cf8ca7866e 0x33fe19c821703b1)) (q (w 0x342e04f84590175 0x345e42084a71011 0x348e37d84a70dd5 0x2022697c45911b5) (w 0x1ab26a2c73b0212 0x16046994d559006 0x10542624d5b9bfe 0xa042f684158b52))) (q (q (w 0x35866628ae90b02 0x1dac4118a931079 0x359639d87e71012 0x32c652f8cb10675) (w 0x12ce25b84b30d15 0x160466284550829 0x203a20ac28115d2 0xbea25bc7310ae2)) (q (w 0x2c122b8c28711c2 0x214437148e1822e 0x7c4bd807101a6 0x844bdc01f1a7e) (w 0x360e08281571b03 0x1ca2173c2e716e9 0x1ecc3dd87b71432 0x224a6c9c7970e96))))))))) (q (q (q (q (q (q (q (q (w 0x34c4d24d978826 0x2e026d0c79f0e62 0x368447081170952 0x1ee25c0c01f1b26) (w 0x36863d0880110ee 0x5d45c0c0211702 0x360e08281571b06 0x2c126d1c8771001)) (q (w 0x1b926d2c1170952 0x34ec00f4dad8d8a 0x2f143944db3820a 0x37063db8bfb1b77) (w 0x36cc0ba802102ae 0x348c4704db3820a 0x37460388d3f1b93 0x7a6e4cdc90dd5))) (q (q (w 0xc842db4de79ba2 0x108c62b81a7048e 0x1bdc6f5c5cb0bde 0x37b61b4851f0c62) (w 0x185c30a85351a49 0xbe414b832e9a4b 0x25241208d2501da 0x23842508ded04aa)) (q (w 0x55c0388d3f022e 0x840ab8de7003e 0x25266d98d83020a 0x376414b887d1349) (w 0x3766398880f1a4b 0x278a6f6c8ed11c2 0x20244ca8789024e 0x7c12a825d16fe)))) (q (q (q (w 0x1cc41a08107166e 0x18c46f5873c9bdf 0xcba6f5c3690a3e 0x278c39c829703f6) (w 0x104c3c480a1132a 0x37ac12a825d0e76 0x45c47084a10952 0x5d46f68deb9bde)) (q (w 0x8400f81571292 0x25266d98d83020a 0x5d42af88ed0c51 0x96c40b86ed0b52) (w 0xda412a8b8304ba 0x37be0ab881d0686 0x356c2bf8aad0e85 0x2e0c12e88170b52))) (q (q (w 0x1ccc1a0836904aa 0x55c6f7893702ea 0x4144a487b9003e 0x12de25b880c9293) (w 0x37440ba8c0111c2 0x70c62b4def82ae 0x1b6c3778b749be3 0xbec03881a70dce)) (q (w 0xc5c05e80d1019a 0x352423a860d02aa 0xda419e86310b96 0x34fc08b88e10942) (w 0xcb419e8b349a93 0x5540668241035a 0x1b6c37786eb022e 0x35266a4825b0dce))))) (q (q (q (q (w 0x1cc2540c39b1501 0x6b453e4df3966e 0x33419e833f06d6 0x1cfc53ec15506d2) (w 0x12a439687350e42 0x37ce6f9811711c2 0x15cc40381fb0659 0x20241a081070b52)) (q (w 0x97412a873116fe 0x37d61af832c96ff 0x1ce428a81fb0c1e 0x11d420980a11a96) (w 0x2384254873f0e76 0x95412e8b7f022e 0x37bc6a481751be6 0x8400f81571b66))) (q (q (w 0x25264a48d83020a 0xd0c52982410659 0x49c5754db3822e 0x1ccc6fbc3411bdf) (w 0x1c437681751bf3 0x25243dc8801022e 0x360c082801f02ae 0x360e19f81969293)) (q (w 0x2c266ad8b091a65 0x17bc3a18c2b1559 0x30ae53084131612 0x30740ba8da50e55) (w 0x8400f81570f9a 0x4144a487b10f9e 0xf7445a8194820b 0x1e7a4a4c2b719e2)))) (q (q (q (w 0x16926adc7ef01a6 0x14ac326848f07ca 0x13e437d86f50bf2 0xda431f86f106a6) (w 0x10b418282ff0362 0x1aec14b82ed05e2 0x44459983370c6e 0x17fc0b581550202)) (q (w 0x1bbc36d86e70dd6 0x1c437486e101a6 0x10b600f807300ea 0xf3c23681110d05) (w 0x17e64c38b050742 0x1bec691870313a2 0x1bbc36d86e70dd6 0x2c1405e8afe8c9b))) (q (q (w 0x2e4257fc42302aa 0x193457f810102a6 0x1bac211807500e6 0x239c4a486f70c9b) (w 0x7c21680710dd2 0x24e437d442d82d6 0x1be423a830913a2 0x34fc03886e90dc2)) (q (w 0x296c4da4b9182d6 0x239c4a486f715fe 0x1be423a89d10df6 0x2e4436286e90dd6) (w 0x10b60b5801f085a 0x23cc58281011629 0x35ba362cc0102d6 0x23ce2f0885f168e)))))) (q (q (q (q (q (w 0x188c31383d7147d 0xcd46658a5e936b 0x16942ba8dfa947f 0x2104462883b0826) (w 0x28fc12f8722962b 0x554436824684bf 0x6c412e886d82d6 0x21b41af8d4c947f)) (q (w 0x2eea5c8c16b0bea 0x6c45c8497592ea 0x75c5448c829997 0x21b41a7835314e2) (w 0x1d64401816b1456 0x163423684730fc2 0x203c2ff801f04ba 0x28ac48d88089457))) (q (q (w 0x7c26a8ccb100a 0x320e407816b0f3e 0x55431e80971461 0x1cc03a831f02d6) (w 0x7c6ad81b11997 0x4ac3ac87e10f3e 0xff43a484689bff 0x55426b863d0132)) (q (w 0x1d64401812b02d6 0x35d466847498fc2 0x20242098d2d0e8a 0x37fc40289f50e92) (w 0x11b42358c830e86 0x1d403984d508e6 0x356c18f816b003e 0x11ac265897c8e93)))) (q (q (q (w 0x18cc28f825e92fb 0x1d640958cca84bf 0x320e3cf81b10fc2 0x28ac3a189f504bd) (w 0x552515c80508d6 0x1cc515897592ea 0x4ac18f816b00ea 0x7c3cf87e10eb2)) (q (w 0x28ae00f8c830942 0x185c0a580671559 0x26541408cd1016a 0x104c3c48d2d0a56) (w 0x320c4028a2b1012 0x7c6ad87490942 0x28ae0d8886c8e93 0x2c1426b8111152d))) (q (q (w 0x1e8c54bc46d08e6 0x28fc26a879b0e8e 0x320e039807502d6 0x108c43689690b65) (w 0x18c43d5855f0b96 0x28fc3d7851f0c66 0x97464184a1094e 0x28fe0b58b0492d3)) (q (w 0x320e239840309b1 0x28fc25284a30d16 0x5ac03981530c8a 0x1d1c3d180d1019a) (w 0x25a451fc0d30f36 0x40452c82f092d3 0x328e1408ca29997 0x332e0b58ccb02a9))))) (q (q (q (q (w 0x29cc30a4dff8362 0x380e23581011c03 0x27cc3d58593160a 0x129c56087ae93e7) (w 0x2ce44f9c9f30942 0x1ea420987891946 0x37fe4b4816b1bfe 0x1ebc1fc8b251581)) (q (w 0x123c01889d1072e 0x2d407c80f508d6 0x1e242098ca31672 0x37fc05e80d30f52) (w 0x25a60b584f512d2 0xd646af84f1138d 0x19e435c84f91312 0xc31b864305fe))) (q (q (w 0x4440c38a710352 0x5ac0aa886d06d2 0x9740398075063e 0x25a409585ff0cf3) (w 0x75c18d46b9803e 0x2ccc4398677059e 0x5ac0aa886d06d2 0x1d1c3cd89c784ba)) (q (w 0x1d42ff80e30d72 0x13c431146b9803e 0x29c459989891abe 0xd3c1a98b91030e) (w 0x5ac0aa84a70bea 0x13ac28744f18006 0x231441988f70a86 0x14ec58145f5962a)))) (q (q (q (w 0x185c30a83cd0e46 0x11ac23984090e86 0xb021e6c4d509ae 0x128456081450162) (w 0x87c2fa8661079a 0x19f434d8359066e 0x2ccc31b836905fe 0x69c0c3807b14e2)) (q (w 0x44400184f11996 0xc7c0b581550202 0x1d44b4812b00f2 0x3342160c01f00e6) (w 0x1e246968ca313e6 0xb043d487a50826 0x1d244b4816b0d72 0x154427542c1803e))) (q (q (w 0x334465485e51346 0x1e2469687451946 0x1e9451f87a90826 0xb0400f896901a6) (w 0xacc3b642c18e92 0x13e417f819686b3 0x6c40d488730d76 0xda40aa886d1666)) (q (w 0xb9a1e6c25d02d6 0x32c43982ff060a 0x5ac12e83cd06d2 0x18541f68aac85cf) (w 0x2d453981450282 0x67405e89cc879b 0x404090811f02aa 0x328c3ab80b5079a))))))) (q (q (q (q (q (q (w 0xb9c3fc84130f12 0x1fcc3ef85ff02d6 0xb9e03a87ef0eaa 0x10341f6c067010d) (w 0x13c601a89f5155a 0xb043ce82e7003d 0x21b458d8d4c8583 0xd4431f42e781a6)) (q (w 0x29c40d4836905fe 0x6b431b82e700f6 0x1d40b581550206 0x31a2081c0d300e6) (w 0x1cc21a8c85f091a 0x200c3ac87e10206 0x21b400f4103803e 0x5ac0aa45f581a6))) (q (q (w 0x42433c467d81a6 0x9742fa81b10cfa 0x17d606985ff003e 0x1cd439081ad05cd) (w 0x19f408481110e5a 0x1b143a0469b803e 0x35d46688ca90bde 0x104c3c48d2d0e8a)) (q (w 0x19f40848d450e6e 0x40c2fa869b0362 0x1c9a081c01f020a 0x5ac081879f1866) (w 0x40e082842d0582 0x1fcc3ef816b1431 0x1e743f7872f0eaa 0x7c08282c10206)))) (q (q (q (w 0x11d44ba4103885a 0x5ac3ac87e1101a 0xb06069812b063e 0x5ac4908a2b0cf1) (w 0x2322fac25d01a6 0x2eac421467983da 0xe3c2348423066e 0x191417386910362)) (q (w 0x55408081111666 0x1cc03a80d302d6 0x328c3b988270fd6 0x11d4239883f0826) (w 0x1352173c12b0bea 0x171e06981550b8e 0x1d403982c105ce 0x1192160c16b003e))) (q (q (w 0x1a2c4cd8645019a 0x18c42e586090746 0x136425084a50946 0x27443d782e789aa) (w 0x5ac00f807500e6 0x1e7c3cd87470f46 0x41416088a90f5a 0xbba160c103085a)) (q (w 0xd3c1218b010226 0x5ac25386051242 0x1a7417745f580e6 0x127234ec16b0d37) (w 0x129426b86b9879e 0x54c08988af0d8b 0x5ac241847f0d3a 0x1fcc3aa87ef00e6))))) (q (q (q (q (w 0x17d43ff89390fbe 0x1d543f987df02d6 0x1e743fe88a70fde 0x44e081801f0582) (w 0xb060b58af1173d 0x1fac41387731749 0x7c5cf82c10c9e 0x225c32742c182d6)) (q (w 0x7c5cf82c10f5a 0x1e72160c31f02d6 0x1fcc3aa87ef0456 0x40c08982c10fbe) (w 0x227a081c16b003e 0x72c26a889d094e 0xaac60a8a0508d6 0x2f417c82fb1292))) (q (q (w 0x239c18f816b02aa 0xf72089c1210202 0x8ae15b8cf1032a 0x195a160c4a71609) (w 0x2ccc401880f06a6 0x19d433b81550006 0x75c17d831b017a 0x7cc12381a7030e)) (q (w 0xda44398339059e 0xc6e12e82e102d6 0x17e22fac8e71291 0x129c38189d10846) (w 0x208c3f38841107a 0x5ac18d88090ed6 0x2f46518cf28637 0x44c0aa84130f12)))) (q (q (q (w 0xcda089c16b0202 0x1e2465185f999a6 0x38c089831b0826 0x17d403980750bfe) (w 0x2ab420680868227 0x36465280fd00ca 0x3014146431b8062 0x5ac38183fb0116)) (q (w 0x19de10583388c9f 0x193a3a4c1210eae 0x1741e687490f12 0x1ffc18d889b0242) (w 0x239c00f81130fde 0x227457f86b28227 0x193e0908101063e 0x1d2647381211136))) (q (q (w 0x1b1c4e3815315fd 0x1a040c286b30eb6 0x21b603a82e102d6 0x225e146841114c9) (w 0x21b402e820b028e 0x1c8a436c339003e 0x23de20987891946 0xcdc15585ff10da)) (q (w 0x21b6473831b01c6 0x82c0a388f7112d 0xaac436889b00ba 0xc6c3a483370672) (w 0x239c0b581130cc2 0x2e64582880e8227 0x1d260808c0102d6 0x21b64058bc50e79)))))) (q (q (q (q (q (w 0x28bc4368be11875 0x44c600816b0e92 0x1d26082842d0206 0x1d243978b670ffd) (w 0x40c089816b1802 0x21f23a4c105085a 0x225e26a81550c72 0x21641fd8d750519)) (q (w 0x9742c6897d0c66 0x225c4b4c4a1003e 0x48c026810102d6 0x1e24007497591ce) (w 0x128456088751ac2 0x404091889712ea 0x225e473816b020a 0x5ac26a8639066d))) (q (q (w 0x2b54027806a8c73 0x128419c863312d2 0x1e24698406b8c72 0x128443a8ac11ac2) (w 0x225c082806b0c72 0x1fbc549872e80d7 0x1fec3ef87f30eaa 0x1d24479806b0c73)) (q (w 0x7c08288e70226 0x1ae081842d02d6 0xc406c81cb17c5 0x1d260908d988227) (w 0x225e08f81210455 0x4e426c83fb010d 0x23ce07e80f508d6 0x40444e82c1113d)))) (q (q (q (w 0xb0401888f28583 0x4040b58155017a 0xfec03280868583 0x3644db84d719e6) (w 0x1ffc3a484a70062 0xc7c0b582c10fde 0x23ca160c11f0242 0x193c44ec03101b2)) (q (w 0x1d22327c16b023e 0x225c160864f113a 0x1940a342c182d6 0x2a3405b8cf50986) (w 0x36407e80f505f6 0x82c0c9464f8062 0x1d6a44bc339066e 0x32d423a8c71001e))) (q (q (w 0x1d6a44ecccf0ef2 0x227e368889f14f6 0x21c1fd8d7709ad 0x227401a889f00ba) (w 0x2b2c473864f112e 0x287a327c16b145e 0x11fc1eb8689166a 0x188c1a783530906)) (q (w 0x129c33884d509ae 0x1fbc3fe87ff1976 0x193c3ef87f30eaa 0x193e160816b145e) (w 0x11d457f81530b25 0x225e368875b0d66 0x17467f8413010d 0x227444b889a913b))))) (q (q (q (q (w 0xd44db82b7056a 0x193c6538cdf066e 0x5ac00f82c11596 0x1c00481228583) (w 0x225e66988b48c9f 0x12da44ecaa90e5d 0x1d5444e44b79802 0x12dc58287df0fe6)) (q (w 0xfe244ecc0102d6 0x17d444e489f9542 0x5522fac101003e 0x104443181cf0366) (w 0x10545ec8d7507ea 0x225c0d1857b09d6 0x341a0d9c64f0202 0x7b428884e90aba))) (q (q (w 0x21420983f503ca 0x6cc0d08035010e 0x14c02680551292 0x17d40b588e70246) (w 0x10b4081806b0582 0x2bd444d41b3820a 0x236a20ac8e70da2 0x264407e80f508a6)) (q (w 0x227a2fac03101b2 0xcec27380570a16 0xadc54e83dd12de 0x17d420a88e71802) (w 0x2bd439f441582d6 0x227425b81090e5e 0xb0400f816b082a 0x414216810300d6)))) (q (q (q (w 0x1abc54944158366 0x1d6c3598681030a 0xdf20c2c22b0d92 0x1e4398880d08ea) (w 0x2f44a787e486fb 0xdf45c78c8708ea 0xdf225bc16b003e 0x12dc10b833b106e)) (q (w 0x17d40c28a2f0c72 0xb040b5801f11ce 0xcee3918cb08583 0x1ac0d982c10829) (w 0x1ae081842d020a 0xce4032822f0109 0x2b2c01889b70016 0xce411881408207))) (q (q (w 0xb064f28d888367 0x1c8a12fcac104bd 0x7b448c437d85b6 0x82c007803511f2) (w 0x1c0048128882b 0x12de2098ca2885b 0x17d6008800f0251 0x3ca340c16b12f5)) (q (w 0x11ac556840d138a 0xfc2079c06502d6 0xe1461c840d1aea 0xdc05b80b111ae) (w 0x19407980fd01f2 0xa32079c42d1146 0x3f409c8aad081a 0x17d43c4803501ea)))))))) (q (q (q (q (q (q (w 0x3ce21688a301e6 0x34c09cc9d10f5d 0x40401081551ab6 0x3cc05a80f908d6) (w 0x1a0421688a302d6 0x1abe03581050042 0x67401883ed18f5 0xdc63a861487db)) (q (w 0x66a364cc7b155a 0x2dc26183df00b2 0xc41178141028e 0x1f9603280870116) (w 0x1943f280b10281 0x1c9639281428fcb 0x1c9441bc0b70709 0x1f941fd8411081a))) (q (q (w 0x1e5a392c06502d6 0x115430a47e5822e 0x218e6b48145091a 0x2c0078db30eb5) (w 0x225e0b5877917a2 0xa3403386791bf5 0x843408897006a 0x2c44314679803e)) (q (w 0x21943c48678913b 0x227444b8863016e 0x8408286810e4a 0x1b2233cc01f00d6) (w 0x218e05a814100ce 0x8408286810cf2 0x18c233cc6af00d6 0x1a062f786c90982)))) (q (q (q (w 0x3ce0b58d8101e6 0x2994357c037010d 0x1940a38a650822 0x3f400580e0912f) (w 0x17b41c280370a76 0x227655686170c2a 0x227644e80670519 0x2ab453280670285)) (q (w 0x4401a80ff091e 0x2bea44ec89d0162 0x10442068385155a 0x34c428875a913f) (w 0x2ce4008800f0016 0x227c44e878917a2 0x3cc44b80210d02 0x41433c816b1b02))) (q (q (w 0x2ab407f40f380d6 0x440a1803500ce 0x379c69d46798162 0x276a44bc16b003e) (w 0x21ea44ec42d1872 0x20dc0a5487b8156 0x3e241bc3f9075a 0x10441c280b71476)) (q (w 0x115426148d7955a 0x185c30a88d7106e 0x294c4074837955a 0xfc42508b050f6e) (w 0x10340458d7504aa 0x235a1f8c16b106e 0x20de0b5828d081a 0x276c6e1898f0295))))) (q (q (q (q (w 0x17d401b80b50d92 0x20dc2098789010e 0x14c026889707e2 0x10b443d81291872) (w 0x1ac01081050202 0x1c8c4f143f181e6 0x51241bc0c10a76 0x20dc1c280b708aa)) (q (w 0x1b2455686170c2a 0x278c43187228d93 0xfac14687890e8a 0x1b242068067028e) (w 0x4141f888970e4a 0xfc6079806b0042 0x3f2206c0b501e9 0x3041db89e305e6))) (q (q (w 0x185c30a85ed070a 0x13045c340c1955a 0x19840608c56876f 0x1b260d1819f076e) (w 0x185c30a88371605 0x315a392caad0e86 0x20de30b885f03d2 0x20dc5c582c315d5)) (q (w 0x4a402981010bea 0x2d463045f590f6 0x3c005818e90c7 0x21ee42f883718ae) (w 0x31ca44bc7231929 0xbe417d82c303d2 0x664031814301d6 0x130443d8897136e)))) (q (q (q (w 0xbec0f380f480c7 0x18c05880d70022 0x130443185f50287 0x218e0b586c90e4a) (w 0x13042fa867900c5 0x218c36486810e4a 0x1ac08283f102d6 0x64c648406381e6)) (q (w 0x18c0b58b8081e7 0x36ec3db43f180d6 0x5ac6f68c0102d6 0x1bac6d286d88beb) (w 0x7c33ccd3b00e2 0x370243dc16b10c7 0x7c43d8deb02d6 0x18c1f885f502d6))) (q (q (w 0x1f12031c06b0042 0xfc63e387b714f6 0x36cc3cf45f582d6 0x211a43dc16b0f5e) (w 0x240a46bca531242 0x28c400188030eb2 0x1d40398243022e 0x95c069816b02aa)) (q (w 0x21ec46b88db84b2 0x840b5801f0bea 0x34c184869c8beb 0x203234ec7970f8a) (w 0x5ac0aa8921022e 0xb9a43dc0d311b6 0x45c0aa80d100e6 0x1e6c45487ad0f3e)))))) (w 0x1a7443d87a30e8e 0x17d4010816b003e 0x5cf 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(1,5839020054),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(15,1425454),(16,12886425686),(28,810744151335379030),(30,1049431082355728518),(49,9187343335503591907393),(53,7084391993102566170689),(59,19948973277228446670471174),(61,401447),(72,12483739734),(77,102158511920029105136517204),(80,1139543212648169648),(87,950361788171845811),(96,5132066185525405829031325292822681),(103,1085489020795486384),(106,1349348909921403889012328663678485548759269408),(110,12215058583),(111,134156727574675),(121,100615112966278),(129,463044888952644845498233135239),(130,105564794527897),(133,517972787932512298),(134,414381199000559645),(135,8671019180365495009485),(137,1040432129505370247),(142,282270278373146871828672757766),(146,12483526811),(147,98410317701146),(151,9135411188751258165245873797788206449078548275226),(152,1116992773347090489),(153,1094503917571121322),(154,626472922595024844836840300608),(156,76169041687463665823301664),(161,344407131703713068289683682030077200253081),(194,3793263729090734854269232438698016),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(210,247607957531410640065261748242),(213,8929061901823508865193),(214,1823994136123162642),(217,6899861494274374975636),(219,130305752514731),(220,88859811120687052400967720),(230,8560329705972183711912),(231,1035923583082487942),(232,1035927981128999046),(236,76473708765688922161709228),(245,7084234324780115484736),(251,8965680623108684742715),(255,2028384577127457100133599765872650),(256,1581105),(257,90068884532268669761585190),(268,1121523857074389024),(269,1053937981860438154),(270,1053944578930204810),(274,9187564044322738634838),(276,1000292125770471208420668547106),(277,1094477526070345866),(287,2434136767347830231678982132613144),(303,9335174018563078275240),(304,9186996510498763456534),(306,292764764856385553),(326,594274090083935937877033230476),(328,102816619577490),(329,65289078371928562471870528),(333,9298280541963551113388),(337,616566985941803192001534238888),(338,14757656497436332810258),(339,282280554095039643588122443794),(340,128107668996248),(350,837769598330101906),(351,4612194960923368480800),(352,20771215915288153484462613428554760226),(353,1089973376486105234),(354,9334570465287798669338),(360,1058448728716075162),(370,1139543212648267893),(371,74960485203600911226380353),(397,616550663598415354053688172679),(401,2250768520160596942870),(403,274752016017104934),(409,102816619511955),(413,842272097908883612),(419,129206173704365),(424,1139547611231125657),(428,8966171564952132108460),(429,9187564032779745624237),(446,134702188298408),(454,1598814154754637842),(455,1468229558448218118),(456,127008157278374),(468,9298023757610289201184),(475,139101979648157),(480,1486237360156401674),(481,1486246156249423882),(486,75262532168533737519399065),(488,134702322532448),(492,1094503917571096746),(494,133605830836370),(498,139104060317896),(502,5050835029075405656572044753641610),(504,76171477058505060787896352),(517,16174973137),(518,6678442016945168629896),(522,41875732786435662200194592272412713099),(523,2515266397298923014271456770277404),(533,12470404365078758055954),(534,12483518599),(541,112434676557185976996626482),(544,11812593707),(567,4280162589091381600311),(572,626454183912680348314836926490),(580,132505379938449),(586,36574175444400737622622240),(601,123314123386407213708361757),(603,1085462628690796689),(605,5111642645619340810803228967624736),(611,136905574031512),(612,508960090112655377),(623,194620672491619),(624,13282196222757367849000),(625,136355079839911),(627,15705358563),(628,16242229475),(629,16242262243),(632,75264155427969028431487121),(636,108807751492857153095835688),(652,91816201084998),(655,139104933011676),(656,2028404386284037923464322595741730),(659,1121528812594897041),(660,108807751488354105707266086),(674,1581089),(683,1062978719844040904),(689,67128468243458542767206983551720685602),(691,563013732276863021),(694,16711065689),(695,136904701657289),(696,8892267492867153510545),(701,1139539910891774108),(702,1058458625931321514),(705,168800160838121501493912463981311739314208),(708,5111781311226231937892171847663784),(709,9298240006267967209642),(713,517963990832963606),(733,1135043453593067613),(735,5608247094854921150512),(739,3579078226250094272544),(745,11744452651),(748,2535600817311215543840439949131810),(749,13724918087124272185396),(750,13724936101522781667380),(751,1085466478122246230),(763,1117027414004564148),(764,842273747176325274),(770,37783396411922745173442592),(795,14351864145614343323654),(796,8928926746549378474016),(797,14499438098204019736582),(798,1825580289944514897476308764278790),(799,14315123789751604543522),(800,2312442300355490579888528234397714),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(805,128656552321179),(806,41376014632530969357643614099547095056),(807,10470252679),(808,4612194984015662948369),(809,98409981984790),(810,14647165183078376472610),(811,14794739135668052885538),(812,3187043),(813,3187015),(814,102816082608267),(815,9335174031211019157681),(816,139104933011613),(818,517963990832963654),(819,3186987),(820,68725987057750),(821,616559731316541949053206192176),(822,1139547609419579592),(823,98417498316822),(824,563013731606028348),(825,614054529363309102598229131288),(827,102815948292235),(828,56220806644802932498096160),(829,788221198617477152),(830,436896996973273114),(831,3350845),(832,76473745384413506678497425),(833,2028448957264014187361744988487686),(834,3252597),(835,14647165200672710262850),(836,14942313105852063088706),(837,15052993570294320398402),(838,3318091),(841,3187019),(843,102816282837014),(844,32039338462675541940060166),(845,4464404830603507400726),(848,3187027),(849,623994626214584604382704558251),(850,3318105),(851,9335169524304802873450),(852,586850075887736166076705276042),(853,3318109),(854,2515266406971510306941989988876316),(855,7674750846159474008204),(856,1035926881885814886),(857,1089951383434608754),(859,4464404830053214715921),(860,414381198933598234),(863,4612203994514123972650),(865,76171514204273412018692263),(866,436899196801646618),(867,1080944184179867760),(868,5132066180085239640768242315927705),(872,1116972981198831736),(873,1053922586415644778),(874,440744437123748379979445403674),(878,562999985160208413),(879,1094477524124123270),(896,810742502202212376),(897,563003285842821152),(913,98968060395688),(914,76473745488008943632744601),(929,139104932790453),(930,1121528814205984976),(932,842259452384034902),(934,139104932995265),(936,864771402066083904),(937,409875398806208537),(939,98967590600790),(941,80273610948698),(943,80273610948704),(944,134156727894228),(946,170160459558587824708729868625326983553058),(948,2454431560583041301546289728946210),(950,1053945129088696492),(952,1094498966815785107),(954,6899604764352240640087),(956,1135006073687965820),(957,127558852468871),(958,20605488388510002600252167781001789506),(960,139104932954293),(964,136905372278929),(965,139104530170037),(966,139104530301109),(967,139104596926637),(969,1135041812513890484),(970,119302850756663),(1010,837769592356388891),(1040,896279553872953431),(1047,1089997560506671187),(1051,76473745542053789032677545),(1060,13429788191944845393964),(1061,6980165667),(1062,14832836817),(1063,1117019159009239136),(1064,50031738748950),(1065,9150422796067836272662),(1066,12550815771),(1067,102261024579611),(1068,53332220182593),(1069,544999334170386520),(1070,8855473062466563088465),(1071,139104933011672),(1072,2028448957264014187371642338213922),(1073,56221470781658620765069344),(1074,14228791441),(1075,129205167055014),(1076,1382810917751983999917329405285227597115179040),(1077,463901001410535466),(1078,73145767984299752458739744),(1079,100617059221639),(1080,100617059246215),(1081,508942495779250208),(1082,1080949679992873053),(1083,409875398806396960),(1084,3579078225698862096439),(1086,12282380311),(1087,9664208929),(1088,4464621021529240969264),(1089,36574175444396339576045600),(1090,1094477525801844870),(1091,409875398537773085),(1092,562985691509096496),(1093,14351864159359312551942),(1094,132502896615594),(1095,132506923163821),(1096,139104596893867),(1097,1139543212648366288),(1098,517972787932577842),(1099,824257699399401618),(1100,1139543212648317130),(1101,80273610948694),(1102,8486439132592533102738),(1103,1139547608949399697),(1104,1139531664957218976),(1105,100065961238662),(1106,106114617548960),(1107,1116998272918667321),(1108,136351656386614),(1109,1121529912374952103),(1110,1116998272918749241),(1111,14315123807345938333762),(1112,106115422896301),(1113,102816283844747),(1114,12550815883),(1115,1116998270905163831),(1116,1058448728581857446),(1117,8892389104352958570671),(1118,16174817455),(1119,1139547611231699122),(1120,1094504467595583658),(1121,127005875372207),(1122,9298280537558256320614),(1123,1139547611231748312),(1124,1121524407836917846),(1125,1044962120432017583),(1126,127005875364010),(1127,1035891143059628115),(1128,1134992872366907451),(1129,562985690770702365),(1130,783706608773414958),(1132,1053905541636317280),(1134,10469769243),(1135,102816149790859),(1136,3579082731498989117472),(1137,9150670557827942449320),(1138,106115154436265),(1139,102816619372691),(1140,132505715417264),(1141,136351119515694),(1142,16912711773),(1143,1135039063399211180),(1144,131955691233424),(1146,725165308356780087),(1147,75264524412400544085418129),(1149,1135037413930442924),(1150,9298244509318241452204),(1151,1035927975893524519),(1152,102816149790893),(1153,16616688732438838669006218255830958086),(1154,2028404384168011861222355525255174),(1155,139104396083376),(1156,54407565543407564495143048),(1157,977373487780929670),(1158,100616455241779),(1159,563016481592983602),(1160,1053944579131490442),(1161,5608373201693344792600),(1162,16174817449),(1163,9150422825756194070571),(1164,1135044011537268916),(1165,136905372786904),(1166,563016481593065532),(1167,129207784136843),(1168,544971292731113504),(1169,1139543212648317098),(1170,9335174029561080225960),(1171,16712106073),(1172,134705007132828),(1173,1080916691489529873),(1174,129205167063215),(1175,1139531660124684344),(1176,508963939007463441),(1177,1139544862318485724),(1178,139102986346675),(1179,9664462895),(1180,9334597490184164933664),(1181,11745444009),(1182,517946946456313882),(1183,1139477233493934136),(1184,1139472834373484592),(1185,522480784801194034),(1186,1134992874514653275),(1187,139104932823253),(1188,133603213631634),(1189,4612194984015730008111),(1190,563012083009683516),(1191,12282150963),(1192,1085496717980688557),(1193,132506655146185),(1194,563012083009585200),(1195,7084252354570109820987),(1196,121510599164104),(1197,16711876713),(1198,8855301946026721869968),(1199,9150670557827942711496),(1200,132506990280849),(1201,544999332425170969),(1202,136903694622889),(1203,129204361674891),(1205,111611974123661),(1206,601675432936124829964601581606),(1208,1139543212648243404),(1209,1035875196986581031),(1211,563012083009781808),(1212,436899747228549145),(1215,47830903504921),(1216,1094498968359362743),(1217,100617461874835),(1218,563016481593032760),(1219,563003285842837578),(1221,1099011915513651410),(1222,562985691307573277),(1224,12282380423),(1225,563012083009732682),(1226,1121528813870252208),(1227,12953297049),(1228,50583642390587),(1229,2028466291749516060052333485178886),(1230,72845455022300008735309849),(1231,8523206506205483950226),(1232,8892375597952793968813),(1233,134702725243050),(1234,32437740740630),(1235,563003285842771994),(1236,139103993348301),(1237,1099011914909311159),(1238,508966138433773641),(1239,129207784398987),(1240,50029926785046),(1241,100617059377297),(1242,20771540470983943131799324541116284994),(1243,100616656593031),(1244,436899197539844125),(1245,47832447057946),(1246,7453250304037310570635),(1247,102816082534539),(1248,106114214731921),(1249,128100688592944),(1252,563003285641101341),(1253,9187577559523492823249),(1254,5903647236803349586055),(1255,133605831123122),(1256,563003285842886688),(1257,48384350666807),(1258,116009685147786),(1259,16711876725),(1260,1139547611030438069),(1261,1035942277062131846),(1262,436899747295928345),(1263,14161469587),(1264,9298244509318241714380),(1265,1035928531555958952),(1266,123617277192009961460531234),(1267,8117382631936224346265),(1268,13356163207),(1269,134698563895388),(1270,50031738896426),(1271,132504104468625),(1272,1062978718233125003),(1274,136904701575337),(1275,1121523315976364201),(1276,1121529913046130869),(1277,75264229273503114548084790),(1278,47832514355250),(1279,127008760971399),(1280,1121530463808970968),(1281,1121530463741853863),(1282,76171514204273412018700455),(1283,1121529911972389045),(1284,8707921672960638042284),(1285,13960298567),(1286,16711065705),(1287,139104933011692),(1288,75264598474125004569256081),(1289,76171477315286115515269330),(1290,6752197464743073595478),(1291,85768349679638),(1292,2028481148238286020342419254673437),(1293,1139544311220068533),(1294,127005875183751),(1296,842203920335069206),(1297,8892393607393635139616),(1298,810743601982406702),(1299,73448811145479500027363354),(1300,9187577554025263325362),(1302,106115087179799),(1303,133603213631642),(1304,30239925518363),(1305,109411541114962),(1306,563013181447299101),(1307,517964540790104090),(1308,129207784521837),(1309,10133700634),(1310,134697892724818),(1312,563013732679901244),(1313,47830500843537),(1314,2535581007851665260734022372622370),(1315,563012083009781840),(1316,252561531298705554139634548742),(1317,10402136086),(1318,76169226542262349921443869),(1319,1085496718383251629),(1320,1121515062860415036),(1321,562985691509030944),(1322,517946396499173398),(1323,68725584314397),(1324,12550619187),(1325,12549775387),(1326,102816082509963),(1327,98967590625448),(1328,9335174030106742169745),(1329,2535600816102142132265419658395682),(1330,139103053611165),(1331,139104060244125),(1332,129758144192651),(1333,127005875314838),(1334,544999334170198057),(1335,563013732679901276),(1337,134702725243034),(1338,132506990485680),(1339,10403110944),(1340,112434676561689027271131220),(1342,164713282704414591014787105401971599999002),(1343,127558852821063),(1344,836881924263586380632608612425),(1345,106114684526737),(1346,5755816546595225657376),(1347,58830449516621),(1348,2434149150677748454006948261855266),(1349,102816082665617),(1350,16644776141),(1351,102815746990219),(1352,129205166907531),(1353,2332724721747607905148502559424541),(1354,4612231016109069262889),(1355,1260128232782504238789783304341629510881460230),(1356,129205167038618),(1357,563012082808397901),(1358,133603213631654),(1359,13282196222757367775281),(1361,2150183021712667094620374800023562),(1362,63227757641747),(1363,132506923581645),(1365,544988885588344857),(1366,136903761952921),(1367,9150404794861318774800),(1368,136904768397491),(1369,119303521927200),(1370,136905372664009),(1371,139103993299117),(1372,562985691509096480),(1373,1085466478256726161),(1374,139104932921525),(1375,9150404801462079774752),(1376,139104932823221),(1377,1062978716756705448),(1378,1089973926376145066),(1379,1049465722005479594),(1380,842273746773524627),(1381,102816619602074),(1382,136905372663977),(1383,7969754636150751019153),(1384,7084346957107501006992),(1385,623997044361407791259610415304),(1386,130304678666394),(1387,563016478237302816),(1388,1049465722005545110),(1389,563000535318700064),(1390,136905506881717),(1391,1094503914618151085),(1392,16980541533),(1393,30238516133913),(1394,1121529911972421813),(1395,6494033124652764766344),(1396,139104597450925),(1397,100617259581466),(1398,8966153550553756844200),(1399,6752310034939394064471),(1401,414381199000346647),(1403,9335174030111306096793),(1404,47153420037139164702302240),(1405,139104932790485),(1406,32040223946946570214768650),(1410,3579082731498988896282),(1411,139104597401773),(1412,5132066196708892024691927461011552),(1413,1085496716772614289),(1414,12027736551604970209352),(1415,9298280541960933834921),(1416,121509726724252),(1417,12953264273),(1419,4317056072838673784854),(1420,96218878656657),(1421,1000285777286411092848720338978),(1422,128106057572460),(1423,1121530460586778732),(1424,12953297041),(1425,297140974714950986839901093940),(1426,121510599155912),(1427,20771621605574722358532351492748804162),(1428,1393959929388077116453983849704481997908934722),(1429,1000285777286411092848921640994),(1430,1094477525197996179),(1431,139104530170069),(1432,139104396075228),(1433,14942272563556993163270),(1434,122105197422654854925770786),(1435,292766414593589277),(1436,819754099772031030),(1437,8295805143538884311115381986312224),(1438,133605831155925),(1439,1049465722005487791),(1440,132502896590993),(1441,129205167055002),(1442,1090000317876617386),(1443,14564352146),(1444,8671010157221442347178),(1445,1035927981598785670),(1446,3911052058432072990726),(1447,132502896558225),(1448,1044962122311000233),(1449,14564352151),(1450,133603213615274),(1451,106114483224721),(1452,133603213394067),(1453,990879889489027212),(1454,1116976276981907488),(1455,1121529913046163637),(1456,1040428282691272873),(1457,12550750355),(1458,11745443879),(1460,130299711848496),(1461,130303940485293),(1462,9150670557827942441133),(1463,9297667978737956421706),(1464,98416425255046),(1465,74962255690162136645107729),(1466,136123914136696357036982884273683326713862),(1467,8633913996643820191879),(1468,127005875363990),(1469,96217066455174),(1470,436884901674221593),(1471,76470313880135997231341615),(1473,941305103041044527),(1474,1135039063399309484),(1476,648580475258585169),(1478,139104597213340),(1481,1121515062055239728),(1482,391848905467682848),(1483,139104060088499),(1485,16174817453),(1486,8929305058264664907793),(1488,1035927976296177703),(1489,1121528813870399654),(1491,562982392705753130),(1492,4243237584543737667631),(1494,522480785875066930),(1495,136905372827849),(1496,1139547611231699156),(1497,1139547611298947298),(1498,139104933011682),(1499,129207784546474),(1500,136905574211810),(1501,48384350765111),(1502,702630267789516861),(1503,12886081569),(1504,1139547608345649309),(1505,684599923609698330),(1507,562985691509047338),(1508,8929021365024385925136),(1509,1089970077414260850),(1510,106114953126063),(1511,7121253958802984001682),(1512,837768498281513018),(1513,810744701695393960),(1514,100617059385479),(1515,1139547061408850093),(1516,1139547061408858292),(1517,864790096045736000),(1518,1103484724587069579),(1519,824256599484997767),(1522,1094503917571063974),(1523,1094503917638443174),(1524,1080994218401956011),(1525,127008760971335),(1526,8338793110309358428224),(1527,14832787602),(1528,837765749569536138),(1529,9335169526511208620205),(1530,1139539913509134509),(1531,1139539913509036205),(1532,102816082665626),(1533,837755298839748666),(1534,1139543212648366256),(1535,9297978721614351261750),(1536,138548934877277),(1537,8486321992267675230262),(1538,102816216883354),(1539,1139544862251368620),(1540,76473561182699992212930731),(1541,96768768680071),(1542,1058470170803527855),(1543,1058448728514551943),(1544,127005405601927),(1545,96768768532615),(1547,130304678682797),(1548,1085496717980590253),(1549,824256600223375531),(1550,105562780467247),(1551,544997684567400496),(1552,4464621031976145002543),(1553,134705611301043),(1554,1121528814205984944),(1555,436899197002973213),(1556,139104597450987),(1557,9335174030105668362336),(1558,1139547611366039761),(1559,1099011912291991708),(1560,4612194984015662809105),(1561,436899197472735261),(1562,1121523315976298665),(1563,1121524415823773900),(1566,517972787932479526),(1567,106114617548970),(1568,1117024664621293736),(1569,10201538649),(1570,16644243545),(1571,563003285641371677),(1572,106114617516192),(1573,132506721837229),(1574,134702456807590),(1575,3431504273660417630230),(1576,1053925882802675799),(1577,1089954680358510679),(1578,12953444525),(1579,1089973376687440038),(1580,9150449805020680085568),(1581,129204428857517),(1582,129204428857483),(1583,1121523314097201318),(1585,128104917229737),(1586,15637799081),(1587,9298280541963685331113),(1589,15570501721),(1590,62128178995217),(1591,842269347921715334),(1593,139104933011688),(1594,1121531011081502901),(1595,7969808679346547925128),(1596,3579078226250094084118),(1598,14564303000),(1599,9298276039463032750258),(1600,563013731270271005),(1601,508960090045882400),(1602,106115422855322),(1604,517972787999858726),(1605,508960090381090833),(1606,11812593703),(1607,14942272563557865635867),(1609,599232499111751435999570624679),(1611,9187577558970112794791),(1612,1094498966211616915),(1613,4929100957977402469016370397888576),(1614,9187577558970112794774),(1615,9150666051479267508390),(1616,134156727894237),(1620,136905574195431),(1621,17115838912022541379696567684838801414),(1622,1121523862846480534),(1623,133602945179814),(1625,810744151738220678),(1626,1116991675178483832),(1627,63228361768982),(1628,133047350132758),(1629,1135040155125456982),(1630,132503701938349),(1631,85772310077578),(1632,102816283861139),(1633,102816283811987),(1634,139104395952301),(1635,522480785270988887),(1636,9335169527061702672557),(1638,8966153550553756868782),(1640,124806650757288),(1641,842273747646120104),(1642,6641602578041531351174),(1643,9298249016208954138736),(1644,106114617532583),(1645,2028392006581302911773276692037642),(1646,247610677466957843638193053736),(1648,12953444521),(1649,111612980969628),(1650,517963990832963609),(1651,544999334170386488),(1652,623994324093805683560018182311),(1653,7121285486199533084817),(1654,133603213631658),(1655,842270998262898835),(1656,133603213631623),(1657,842273747176325270),(1658,842273747176317063),(1659,153824247165813226898073070772647151149090),(1660,100617126535303),(1661,1040434330542137483),(1662,139104932831445),(1663,5132063721132225531987548104245387),(1664,16711819465),(1665,114362766925959),(1666,9298262511619103187123),(1668,9298240006267967250602),(1669,1103480875222524053),(1670,100617126535337),(1671,127005875388591),(1672,1040434330542112918),(1673,9298280542513910939817),(1674,544988887400505376),(1675,1135039055009685597),(1676,391843957598109721),(1677,544983387358937113),(1678,10469466139),(1679,100617059377302),(1680,102816082665619),(1681,1134986277444886544),(1682,824227455245221917),(1683,12215058455),(1684,100617462005907),(1685,8928908745346887942176),(1686,75264524642109965081100456),(1687,134702188167317),(1688,810742502202245213),(1689,98967590600800),(1690,837755298705260571),(1691,102264782405655),(1692,9663946777),(1693,102264245534767),(1694,128652524994607),(1695,9664413743),(1696,11678122080),(1697,6751774069747144278042),(1699,133050571571247),(1700,42041865857409249381863543668375674912),(1701,132506721845393),(1702,47832514355238),(1703,129205167055017),(1704,1139544311555645621),(1705,1058448729051619463),(1706,307037240588872625725987373084),(1707,94011465785382),(1708,508942496047685664),(1709,12214550551),(1710,9298240006267967234218),(1711,14905496164052754554914),(1713,134702725259445),(1714,73148867226463566685397024),(1715,106113140523030),(1716,76170148775871153234411665),(1717,85768349949985),(1718,106114617442449),(1719,1099011913835569335),(1720,1139477232420061240),(1721,563003285104230429),(1722,1067467472507240593),(1724,9664380975),(1725,11678122070),(1726,122408351372412926619615298),(1727,19940793260981850140194676532354359330),(1729,1000285777286429109446454345762),(1730,810745251450986582),(1731,5313171253318732398624),(1732,123315045737123898500644930),(1733,100616455266439),(1734,837770148085809267),(1735,127008761045127),(1736,102816485163155),(1737,56221765929537958977069088),(1738,123617129618052973334986786),(1739,1139543212648366225),(1741,37783396483989134968823856),(1742,37783396483986936012668976),(1743,7674606734820158677137),(1744,837769592692203552),(1745,432393396943249440),(1747,1058472918575931567),(1748,6494042136799083577430),(1749,127005405601961),(1750,105564794388544),(1751,9187573052624927580329),(1752,990878240020267041),(1753,4612095881731566329888),(1754,563012083009732650),(1755,1085466478122491990),(1756,53330676514872),(1757,460560846300209164299276861472),(1758,11745443889),(1759,1139547611231772903),(1762,563003285641543712),(1763,1121523315976601804),(1764,76167639734911862927786000),(1765,4612194972466428485649),(1766,8633913992244163068039),(1767,4612194978517701885969),(1768,76167639734911862927908896),(1769,1139543208688459933),(1770,9149972405865710747680),(1771,5771894817),(1772,9297983257649370062880),(1773,106114617417873),(1774,508966137292521489),(1775,132506721984657),(1776,1085484071919157417),(1777,74960485185533728843497504),(1778,436899197137412125),(1780,1098977826827378841),(1783,824191721117319194),(1784,8929264565456209346729),(1785,5030423848317532455674684388007968),(1786,2398342473299626639386),(1787,6751801097391215714330),(1788,55314112063901584438067226),(1789,136904768585881),(1790,1121528812057993369),(1792,1121515067021893786),(1793,1121499123699884059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1026343869f0811 0x211c2fac4a711c1 0x45c53e4687901a 0x1ddc41487ed101e) (w 0x35f234ec16b14a6 0x65c2e686a11502 0x12c418986090c7e 0x18146dc84d90a2a)) (q (w 0x203c40483431a96 0x5ac40187590fc2 0x9046fa460588ea 0x21046a585150c1e) (w 0x96430289d1022e 0x1a7412a825d04ae 0xfc46e8868708ea 0x5ac63c43f182d6))) (q (q (w 0xbec0d38b748c0b 0x1d2c1b58313062e 0x7c1b487bb0f66 0x33406880bd02d6) (w 0x1a1e3db84750c0a 0x16045e882c70349 0x1b8c20985710b52 0x95412e825b0f82)) (q (w 0x181405e80cd0d0e 0x1eec3db87c508ea 0x7c1f8874b0f66 0x91c48b86a68d0f) (w 0x157c0f181d70b2e 0xcf41b586330ce6 0x38c00f8369067e 0x128400f83f105c2)))) (q (q (q (w 0x19ce406816b11c2 0xcb4066833d0349 0x245c08b816b02aa 0x20fc20985a90d4e) (w 0x2034339825504ba 0x35243f588270ee6 0x6960b5801f07e2 0x355434884391619)) (q (w 0x21a41ea84031676 0x11d40b584d509b2 0x3543f087591006 0x200c30d82e102d6) (w 0x152a06ac7e10eb2 0x1cc34a81fb0782 0xc5c2b98655100e 0xcf41b585830c66))) (q (q (w 0xda425083d5067e 0x186c0b584d509b2 0x35440487591006 0x5ac00f8df30256) (w 0x1aac25e40d588ea 0x183c1698443166a 0x135426c83d50c12 0x20240958d4b0a2a)) (q (w 0x35412a825d16fe 0x352430d88030eb2 0x35623a816b003e 0x35d416d8d9f0e45) (w 0x18c431982f905f6 0x128405e83fb0783 0x354470860509b2 0x1a1c6a481a508ea))))) (q (q (q (q (w 0x5ac00f810507e2 0x1ac03182e70042 0x1ae066815480c7 0xd9a06ac0970359) (w 0x13e40cb41a59636 0x205c18282cf0362 0xa5c47b82ed1462 0x1bb41e683370d76)) (q (w 0x1d408088dd1666 0x204400f815500e2 0x200440d87e30eba 0x104c58442e78f42) (w 0xb9a1f8c68114c2 0x1fc408287a101a6 0x105419c42e780c6 0x1d7c45a81210556))) (q (q (w 0x20745de88e70636 0x19dc02e828c897b 0x239c18d875f0242 0x2f425083c089f3) (w 0x13e446e81550936 0x1bb425e8c2b113e 0x18c400810500e2 0x252440c8423003e)) (q (w 0x206c40082e711ce 0x2a173c0630fe2 0xfec1f6808d045e 0x145429588170b36) (w 0xc41ca84f10a22 0x6c408f81911026 0xcdc19a88b5034e 0x34c176829705de)))) (q (q (q (w 0x30ac44f828c8783 0x12f4090867700ba 0xc6c47389490ebe 0xd8c39983c10f42) (w 0xb9c0ae887f06c2 0x206c3f8801f020a 0x2ccc0d2428d80c6 0x7c0aa836900ea)) (q (w 0x34c3f1875d1022 0xb9e2358cb8834b 0x1e8414681a51001 0x2120d2c0630fe2) (w 0x34cc01a836904aa 0x48433b805d079a 0xf06473831b0ebe 0x23743998a4d15d5))) (q (q (w 0x30ac6ac881687db 0x41449b83c107da 0x206c14687f1003e 0x122a0d2c1a500c6) (w 0x11a424d839d0956 0x1a940d684251776 0xe8c59143c181a6 0x18942cc84ad0956)) (q (w 0xf021f6c6290b2e 0x199c10181af1666 0x15ac2b081970c7e 0xfb42358592835f) (w 0xc1417f81af1726 0x6be069825d06ca 0x80e1e882b31bd1 0xf4410182e70c29)))))) (q (q (q (q (q (w 0x205c3c484b71a66 0x1d7440880e3035e 0x2004069831f0fc6 0x6be3f8801f1036) (w 0xa5c1718d570669 0x974211836504c2 0xfc433088171032 0x7c40081af103a)) (q (w 0x21fc3f880d31036 0x4143d0815d0e66 0x6be03181a5051a 0xfcc44f841500b1) (w 0xf34699878909f2 0x48433b805d145e 0x6bc473831b0ebe 0x6940ae887f0e66))) (q (q (w 0x16603181051036 0x1a6a0d2c25d1241 0x18c3d088ad01a6 0x18c6a041af8bfe) (w 0x1d7c15a8cc08407 0x2ccc035428d9522 0x6e2035c075035a 0x65c11682231842)) (q (w 0xc4c18b806b0cc6 0x6e6170825d10e6 0x299414385391a95 0x207466486311a66) (w 0xa5c2db85cb0b9a 0x252440c84230522 0x20043f885ff11ce 0xaac1e88de88447)))) (q (q (q (w 0x20440dc88170446 0x7c40087e30eba 0x1ac0cb42e78fe2 0xd9c12b82590626) (w 0x204400f82e706d2 0x20043f887e30eba 0x237423c84ba84af 0x1640d7820304ae)) (q (w 0x105a0d7c0630fe2 0x80e6ce8597045a 0x12dc1fc85550ed9 0x145410188170826) (w 0x1d7c1ca85130a22 0x22d419b8335023e 0x1d7440883630596 0x574399887f063e))) (q (q (w 0x90c1b24203852e 0x6c40d488130406 0x7c1768d4d034e 0x22b43f887a101a6) (w 0x6bc02c85ff020a 0x47c3af420380c6 0x2fac23442438242 0x91c21181a702a2)) (q (w 0xadc0f9881909d6 0xa3412183370672 0x278a12bc8010226 0x207212cc1a10556) (w 0x157c2db8bd90b9a 0x206414b8c1f0846 0x2524148881304b2 0x7c40085ff04ae))))) (q (q (q (q (w 0x21fc12e88e70fe2 0x95e00f815d0e66 0x239c11182ab0521 0x21fc02c8257102e) (w 0x18c0d7815d0e66 0x2cac17740598406 0xa7414c8521035a 0xd0c196832b03ea)) (q (w 0x1f8c3ae8811003e 0x18c3d08801022e 0x108c14f8260835f 0x34c40086611032) (w 0xcb419f89028407 0x1d403985210352 0x80c45682ed1a9a 0x1e8406981af103a))) (q (q (w 0x1f8c3ae8811003e 0x1ee440081170fe2 0x20020d4c06300b2 0x70c44e41af9b66) (w 0x315c699814316b6 0x18cc1e883e707de 0x1c941bf84c10c62 0xda20a1c6c90cc2)) (q (w 0x29920dcc25d0372 0x18c407c80f5076a 0x15c469983d1016a 0x6e440b8413096e) (w 0x55405e80710dda 0x6bc40e81431036 0x1d74408801f020a 0x200408b87f10fc6)))) (q (q (q (w 0x6a403180590f72 0x1854075814a835f 0x189431485cb0942 0x1741e4855b0abe) (w 0x264417c80d70ebe 0x7cc0fd8297102a 0x1892075c32d0656 0x35c1ee41b985a6)) (q (w 0x3ac00f420385f2 0x12b41e140eb8686 0x6b4212849f0936 0x222418981970d1a) (w 0x7ec0fc825d152a 0x45c1a1832d03ea 0xdc285839683eb 0xf24043855d07f2))) (q (q (w 0xbe406b875f00ba 0x104c01bc99105ee 0xa5c40a81f5102e 0xcb419581f303f6) (w 0x7c1a180eb1036 0x1fc43f1875d1022 0x3082075c801022e 0x206c409884f127e)) (q (w 0xf641e4875e83eb 0x206427282030572 0xc840fa8113058a 0x7cc40087f106c2) (w 0xf920fac1fb102a 0x7e61fd841116d2 0xda111c1fb1a85 0x350c0f981f5024e))))))) (q (q (q (q (q (q (w 0x9740fc8223102a 0xde400811710fe 0x7ec11183630659 0x18bc1e88ac283eb) (w 0x2c2c0508573050e 0x205c20981f5102a 0x3ac40e8143006e 0x4140d481af10fe)) (q (w 0x1ee44008117003e 0x1fc201bc06300b2 0x1ccc0ae8801110e 0x1e82075c063006e) (w 0xd040ae80eb1bde 0x200408b80370e66 0xde03180590f72 0x2eca02ccd050c29))) (q (q (w 0x283c2af854909b6 0x2e5c5ec40638bc2 0x50e2f8861481d7 0x2cda0d4c4130119) (w 0x15d43a241af82de 0xa7c21185b883eb 0x1d643f0886083f3 0x129c40342239006)) (q (w 0x2bc2e142579076 0x18404240af8b82 0x1d82030c0ef155a 0x1854309848d0a0e) (w 0x46e08d864281df 0x157c19a85bd0c5d 0x13ac2a6854703e6 0x46408d425989b6)))) (q (q (q (w 0xcb419389028233 0x353408b82f103b6 0x1cc3e587cd01a6 0x1f440fd824700ea) (w 0x46e0d887c90e9e 0x1374143ca3d0c29 0x22fc5dd87d908d6 0x164c5f64135826a)) (q (w 0x4d43ed84751776 0x34c17882970f9a 0xa4a09ac7cb0362 0x164c27f85b308d6) (w 0xf72146c42309ba 0xa343ec82938ee2 0x34c17882970f9a 0x1f5408d87b10362))) (q (q (w 0x4d43ee87cb0efe 0x1f4c27387d50efe 0xe142bc85568237 0x2fd45ed853b026b) (w 0x1d0c30b86150bda 0x1ec423584750fb6 0xa363e6829f0b26 0x106c14cc47508c9)) (q (w 0x1f645da85c90fb6 0xa3614b8799051a 0x171c3eb8d97177d 0x31cc3ed84750a2e) (w 0x136c27484ff0a2a 0x34c17887cf051a 0xa363e687990fa6 0x2bf430a83d313d5))))) (q (q (q (q (w 0x11ac239846d0092 0x108c2c989870936 0x11ac07c429d894e 0x106c05180a908ca) (w 0x3162162c5c907ba 0xb9e3e88593053a 0x188c313822d0cad 0x184c18e85cb0cea)) (q (w 0x10744da431b8bfe 0x145c3018bbb09a6 0xe7c18d87db08ea 0x13fc281851503c6) (w 0xb9c3ec82c509b6 0x1f3414687dd094e 0x353417882970592 0x1d3c3e880e301a6))) (q (q (w 0x150c0d887cf0f92 0x46c3e587d30f32 0x1e643bf87cf020a 0xa84524411b806e) (w 0x164c130846908e6 0x1e2469642618846 0xb165a38614851b 0x158431185cb1771)) (q (w 0x1f74253828d0fae 0x1b9413087d9176a 0x1d3c038807500e6 0x34c3bf84f50f92) (w 0x1f543e687990f96 0xa3601b811b0f9e 0x1f64289866f0b91 0x11942c983870836)))) (q (q (q (w 0xa343ed847513a6 0x1f2c069811b0f9e 0xa3601b87cd0f32 0x104c5008af70b49) (w 0x7ec03142e78a56 0xc6e54b84d480c7 0x266c12f839914c9 0x53c395849b09e2)) (q (w 0x9641de831b02be 0x1f5c03187b115c2 0x1d3c3e885e105ce 0x1f543e687cb0f92) (w 0x1b94039807509d6 0x1794309406380e2 0x1e241408bdb04b3 0xcd212fc52b1422))) (q (q (w 0x7cc12282e78ca6 0x252c2b087b10a92 0x18c3ee825f0fae 0x1f2c06980710dca) (w 0x13ac26d87d50f32 0x129c53c40638f9e 0xe3c1cd839f09a6 0x6b431d86cd0d1e)) (q (w 0x1074212807500e6 0xc864e98465063b 0x16b403187db08ea 0x1f34069828d09d6) (w 0x1f243a781050f96 0xdc3cc877f0f9e 0x2faa031c11b09ea 0x1d3c130428d834e)))))) (q (q (q (q (q (w 0x1f2c27a87990f92 0xf1451c42618f9a 0x178c25383850c46 0x2ee43ee856f0b96) (w 0x9843ec8dbf09ca 0x164c3e542618f9a 0x34c19043278f9a 0x1f6c23a832708ea)) (q (w 0x13d43e4874f04c2 0x1e643e580d30f9a 0x18c3bf807300ea 0x18e08d80370f9e) (w 0x280a08dc41f0d05 0xbdc30989e30a6e 0x1914362868a84c3 0x1cc03a815102a6))) (q (q (w 0x19942c98389019a 0x9843ed84750b9e 0x16cc2dc85cb052e 0x1d3c3e884dd0846) (w 0x9863e9877f0f92 0x1ec4190c1fb13d9 0xf721a0c297056e 0x1f641a085c913be)) (q (w 0x139c3e587cd04c2 0x1dfc03187cf0faa 0xe245524261806e 0x128c2528afd0d32) (w 0xd8e211849b093e 0x40c4738a910ea1 0x42408b872b0f62 0x1d437283630202)))) (q (q (q (w 0x1d3c3e8807300e2 0x1f343bf87d90a86 0x283a081c7d30f96 0xd8e42f8aad0af2) (w 0x1b341e985db0c45 0x109420e81ad0d32 0x7dc4d3849b068a 0x45c1b187dd094e)) (q (w 0x16b42a187c90e9e 0x1dfc2ff807500e6 0x67c03088aa83ef 0x333454e82f90456) (w 0x18615b88e715da 0x1f2c03081f70f61 0x1dfc03886e50f9a 0x1194655846680c3))) (q (q (w 0x1a2c28e8a7883ef 0x1ac32284a30d9a 0x54406689d109aa 0x11d403a807303ee) (w 0x134c0a786b880d7 0x11d403584a509aa 0x1d3c3e880610fb6 0x1f2c3e6877f0f92)) (q (w 0x98408185ad0fa6 0x41401b87cf00c6 0x1ae0af872a80c3 0x16e42e582971451) (w 0x143423588208207 0xbea0a7c52b1236 0x2a4a0a8c5131466 0xedc39581f782be))))) (q (q (q (q (w 0x54406089d917b6 0x13ac21189f7029e 0x1f243a787d10fb2 0x26c20a7c77f0f96) (w 0xedc395822b82be 0x14cc05e8a0717b6 0x2ed45568ad916a6 0x1f340a7885f18e6)) (q (w 0x1d441058bda829f 0x1ec447383cd0672 0x126c3958101022e 0x13ac21189f714ae) (w 0x9863e58a1d0fb2 0xc8212fc25f1839 0x2a7417b87b1052e 0xc844f580ee8643))) (q (q (w 0x98412f87d70ac2 0x1f3c0a787dd094e 0x1dfc082806300c2 0x3be01b87cd0faa) (w 0x27dc0a889a90181 0x1f2c3e687d90846 0x136c08185b28183 0x1f2c3ec84230182)) (q (w 0x12343b040c18f9a 0x304272885f0bc2 0x4540a6831a8183 0x129c14e80d10936) (w 0x102c0fa41038846 0x14ac30b848d155a 0x1f4408187d8829b 0x40e3e587c90e9e)))) (q (q (q (w 0x1d441e4820f07b1 0x27e41018bdb0572 0x1f5c08184e513ee 0x150c06087dd029a) (w 0x41450e87cd01de 0x18403180370f9e 0x2b8457984d48183 0x143428a86090b96)) (q (w 0x108c3328593070e 0x3be23a87d909d6 0x2f4232831d08cd 0x16b4081c34105f2) (w 0x13d43e4874f01de 0x164a077c7d508ea 0x1f62082c42315e6 0x129c4e881050206))) (q (q (w 0x1f243a780ef0fba 0x1f2c3e7847509ea 0x127a077c7d50f9a 0x1dfa081c115077e) (w 0x1f6c030806301de 0x137a077c0370182 0xbe414b85b9071a 0x13d42c980bd019a)) (q (w 0x1dfc3e4874f0846 0x4163e687cb0a86 0x1f620a6c1210ea1 0x3bc3e58475020a) (w 0x3043ed806300c2 0xcba060c0370f9e 0x45c1e483d903e6 0xadc15c87b10ea2)))))))) (q (q (q (q (q (q (q (w 0x1f3450e8203052e 0x18407780c109ca 0x297a01bc03700c6 0x6c46444061845e) (w 0x30623a860c80c7 0x143a077c15f1431 0x1b62082c1ed03ca 0x301a0a7c15f02d2)) (q (w 0x9c07b41518346 0x9fc391876c83eb 0x1c8c1ee420f850a 0x986008889684bf) (w 0xa762f48a1b0c61 0xc6e0d081a3051d 0xda18ec17b13dd 0x24f436a432186de))) (q (q (w 0x56e0ad87328683 0xbdc4c880d7031d 0xdf4317434585f2 0x3bc40443638ae6) (w 0x1dac41187e70e76 0x3724371437d8f52 0x55c0bd84d7080e 0x12a45d48736871b)) (q (w 0x73469e8bfb1a8e 0x167c2f484eb1a7e 0x34c431986310abe 0x2afc23a84d50942) (w 0x265c0a78091003e 0x1d341b6828904fe 0x5ec49b4399806e 0x7c1cc83c186de)))) (q (q (q (w 0x37446c94399806e 0xdb414483cd829e 0xf4e048899707a3 0x265c399834b0659) (w 0x200440e81fb022e 0xe641e988150f72 0x1baa1ccc037003e 0x1b9c37786db01de)) (q (w 0x135c20386d90dc2 0xa3c11b86330942 0xdf41b7815702f6 0x265c01b801f06da) (w 0xf661cc83d3806e 0x1ee4400854510ed 0xdc1ec83ed8f42 0xe341b743d98122))) (q (q (w 0x265c476838d86fa 0xe641ec83ed0122 0xe660488037003e 0x17a4262810f09d1) (w 0x9fc5048ac3132e 0x115420580a11126 0x43e2b986330c5e 0x2421ecc997006d)) (q (w 0x57c44343d187a2 0x43c1e8801e87db 0xf461ec80370732 0x207440081270681) (w 0x2374399834b0f42 0xf44093c7b9103a 0xdc08783d911da 0xf14494410f8732))))) (q (q (q (q (w 0x8dc1a386330c5e 0xdbc1b6817b051e 0x43c01b839907b2 0x23b41c680908683) (w 0xd041ec88ed024e 0x43e01b801f021e 0xdb426a8289029d 0x2afc31884750942)) (q (w 0x83c0a7876d05b6 0x1d341b6828904fe 0x4045824127932e 0x53c25083371a7e) (w 0xc74598857b06c6 0x43c4cb801f024e 0x3bc3f74127806e 0x1e743aa87df0fe6))) (q (q (w 0x265c00f81270e5e 0x23d41b740ef806e 0x265c07787f10f42 0x301a077c3d3006e) (w 0x359a093c1a30bd2 0x3bc3d087f101a6 0x46bc40ef806e 0x43c107c36f02f6)) (q (w 0x3be01b80ef003e 0x101c3708af90dd5 0x3594087c14f09b2 0x185c2358639029e) (w 0xd064cb814f06a2 0x43c1b1c475157d 0x35e400f814f06fa 0xa140f68341021f)))) (q (q (q (w 0x27044cb801f06da 0x7c49b803701de 0xd0601b80ef1382 0x41b981ed0431) (w 0x265c476814f079a 0x8664e08d791382 0x245410c8997021d 0xdc07789c1003e)) (q (w 0x3bc4e089370682 0x218a077c037003e 0xdc4cb831d029e 0x36445a8184821f) (w 0x43c4738cf319a6 0x9fc18e814f003e 0xdc077899706da 0xc740a7801f0c72))) (q (q (w 0xdb413f8261053a 0x43e0778037132e 0x1c432688e10dc5 0x8661a8886d1a7e) (w 0x34fc14ec8e11b75 0x55c10c85f719da 0x18bc250836f02f6 0xc6c00f89970c66)) (q (w 0xdb41478237045e 0x3bc1b7817b021e 0xdbc0bd8d7b006e 0xdc48a810f806e) (w 0xc760a786788433 0x79430b80ed05f5 0xd061b6836f03da 0x79467f8a7705f5)))))) (q (q (q (q (q (w 0x239c1b681851292 0x67c0d08341063a 0x265c4e0814f136e 0x86401b80ef021e) (w 0x43c4e08d7b003e 0xf0401b410f806e 0xda087c10f0f0e 0x37643db41858a8a)) (q (w 0x1ffc69287b48433 0x61410c829d0e5e 0xdc077899711da 0xdc087820f021e) (w 0x28d414b86d481df 0xc820c2c34b0dba 0x1fc40c287b90002 0x265c39988dd11da))) (q (q (w 0x7c0778801103a 0x18c2000c037021e 0x3be2f78037898e 0x43e0b581650e11) (w 0x61638788510e0d 0x83e23b80c518f1 0x1f34384810f0f96 0x34fa10cc23d0002)) (q (w 0x1b5a18ecd79041e 0xdbc0bc831d00e2 0x97a18ec23d0002 0x1d6a12fc01119a2) (w 0xc86008800f0016 0x59436b827d0e01 0x151418e434182d2 0x9f40778260863b)))) (q (q (q (w 0xdb41b7817d0506 0x1cc44d287b681df 0xa720c2c185041e 0x31437e870f0952) (w 0x26e43f74185830a 0x61662281850e5e 0xcdc45a8cbf05f1 0xdb41b7817d19d6)) (q (w 0x407781850697 0x1bf2077c31d047a 0x3bc0c2c16502be 0x86411e8001063a) (w 0x8660bc8b5681df 0x311218eca5f0669 0xdc21a8c23d0002 0x25fc36b43418682))) (q (q (w 0x35e469d811700e2 0x9821bec23d0002 0x185c13f82a305b6 0xdf469f42a38c2a) (w 0xdf61b7815702f2 0x1c3c47689790fdd 0x1ed21c6c23d0002 0xfe41dd829d1332)) (q (w 0xb6c17b89e30a12 0xd4430b861504c2 0x251411e84d508d6 0x5f413e8083071a) (w 0xdbc1b6815706fa 0x31aa14ec23d0002 0x345a1a8c23d0002 0xdf626a8d230992))))) (q (q (q (q (w 0xdf21c6c3cb1a05 0xa0c14281ed06a2 0xa741b7836d02ae 0x2b2c08f8290853b) (w 0x9fc190835199a6 0xd2c23b817906fa 0xdb41b7870f0fde 0xd461a887788733)) (q (w 0x135423582a31889 0xdb413f8351094e 0x1c7c23b87fe8547 0xfe41dd89a706a3) (w 0x23c429e8193072a 0x48430a85fb0702 0x311415a82b70202 0x22c4642846b18d6))) (q (q (w 0xa8c18d828f06fa 0xe641b6836f02fa 0xa8e11e8001053a 0xdbc15181790695) (w 0xa8e14e823d0002 0xc6e38f820f0ffd 0x2a7448c8c4506f9 0xa0c14281e503da)) (q (w 0x415181a106da 0xa762a2829d047a 0x1b5a151c2831505 0x2e21a5c16902ca) (w 0xdf60a0814708ae 0x43c384820f0f99 0x8f400080ef053a 0x3be077829d0f96)))) (q (q (q (w 0x100c1ea84430ef9 0x136426a851710b6 0xe662b98a08853b 0xf060d08df109d1) (w 0xf363e38117101d 0x1b8a1e8c35d01dd 0x55403886eb022e 0xf666228dc487a7)) (q (w 0xfbe3e381fb1075 0xff420184810d15 0x10460d08df087e3 0xdb220acceb06d9) (w 0x2c66a44258506 0x24d41614479801e 0x12ee3c78c068917 0xb0a25ec5170c1d))) (q (q (w 0x2fec3db44c185b6 0x13c609b8632898b 0xbe417d81e519a5 0x265c0a744f986da) (w 0xa3e11b828e8a07 0x315a284c0d71305 0x307a28ec9e31926 0x1bec37986f50ac2)) (q (w 0x20d466b8bac8a43 0x2144398454b907a 0x109c31e4557934a 0x160e1058a8e8ae3) (w 0x70c2e3c1ed0a1d 0x176e42e89548b9f 0x1fe22f8c3c901e5 0x1cea2fbc71908ee))))))) (q (q (q (q (q (q (w 0x1fda302c6d9080e 0x11dc3da463998a2 0x11dc397463d8e0e 0x11dc38746438dfa) (w 0x192e1ef864a8c9b 0x342a01ec1ef0079 0x61c6af41ef85ba 0x29e0538cc2830f)) (q (w 0x7fa277c4ef1511 0x62466d41ff8312 0x19563f08d548ca7 0x20da330c74d161d) (w 0x152c41646638342 0x12a436c454b907e 0x8cc52f46678dd6 0xc76391831c8cdf))) (q (q (w 0x2052339c22f0435 0x58438746758ac2 0xc3ef46778dd6 0x19e615a81928007) (w 0x327a340cc1b0669 0x11d43dc4687838e 0x14152468d8f6a 0xa96083897e800b)) (q (w 0x1bb22c4c58911c5 0x1ffa0a7c14f02b6 0x16220adc81d08ea 0x1cca348c8fd18c6) (w 0x12c0ff469582b2 0x1a662038d2283ff 0x1d920d5c1a10355 0x11d440b469b948a)))) (q (q (q (w 0x1f1234ec83f0ff2 0x12a4406469f8d1a 0x17462e887688d4b 0xcd2353c1a71911) (w 0x334c34046ab8492 0x145c49885208d03 0x20cc2ed882a8a43 0x259c07945218a42)) (q (w 0x1ae618c88728bb7 0x17e2364c3fb1415 0x532105c3390416 0x5360af872b023e) (w 0xce419b82b50321 0x1b3615b83dc8bf3 0x1aa36ac1750281 0x5ac3e9406b82d6))) (q (q (w 0x1b9e0b587508dbb 0x1c9607c890b01e9 0xd9a0a6c16b0299 0xb640a441b98372) (w 0x62c0c685b88ecb 0x1da62118894831b 0x512132c31704c9 0x9d468647718306)) (q (w 0x1df618c89628ef3 0x32623c3ca5d0bf1 0xd0c33840ab8156 0x1ed60b58bda8f1f) (w 0x27fa08dc4270235 0x95464644278396 0x1fb612e85968fc7 0x1ffc410c3551299))))) (q (q (q (q (w 0x20de39787f70ff2 0x1e6241dc2111695 0x57436c485d916e 0x45c3e6486182ce) (w 0x21a608b849a90c7 0xd2e1a58d390e21 0x2054436c16b0fa9 0x21fe0b587cc90f7)) (q (w 0x230a444c5e51401 0x21fc400489584f6 0x22764b28372912f 0x1f3a33ac675102d) (w 0x29d244fc06b1ad6 0xdfc58848b18ae6 0x55c6b6834a916f 0x236e098836a91af))) (q (q (w 0x1b8246ec10915c5 0x1c8a378c6f10362 0x1b7a479c2b3040a 0x23cc19b46df937e) (w 0x1b7c60588f38672 0x14c08f819091eb 0x1ee247bcced145e 0x32ca47cc7b102d6)) (q (w 0x53412149038016 0x242e0df8c5e829b 0x221408f81910669 0x207236fc9bf0dbe) (w 0x160c00749178cea 0x24c610881909253 0x25b249fc1ed0499 0x9546ab49498612)))) (q (q (q (w 0x258e6de836a9297 0x1e824b2c16b1035 0x9c4391496982d6 0xcd412782b312db) (w 0x93c000496f8426 0x25e668f8cf292eb 0x127a4bdc2f304a5 0x214469a497d8202)) (q (w 0x13ec234498382aa 0x2626671855c89f7 0x313430a498f8426 0x224032817e934f) (w 0x135c1ed85989353 0x155427543db87fa 0x36a4dac3f90a26 0x131a4dbc007001a))) (q (q (w 0xdf40a3814105ba 0x10e404c86829373 0x111404786829383 0x191c4f281b8888b) (w 0x26a404641b99b12 0x27162f68a009353 0x26524e3c4b91901 0x5524f5c745046e)) (q (w 0x23e05f80e5011e 0x1cf205fc47509a5 0x5a40af86f71642 0x21a4f7c16b0fb2) (w 0x1fc0a5413d827a 0xb6407880b893e7 0x13c0a4814708a6 0x4840068339066e)))))) (q (q (q (q (q (w 0x114e4e8880a81e3 0x43fd820f0e35 0x9244da49f79032 0x27fe3a18842936b) (w 0x282640c846b08ea 0x2792508c2270c8d 0x7561b5836703aa 0x36a50cc2b519dd)) (q (w 0xad40c74a1b97aa 0x287e17d82f9038a 0x1f3a514c1c70a25 0xa342344a2b81de) (w 0x14dc309428d85e2 0x28ce211849e9463 0x1f0251ac88f1205 0x4c442e4a39853e))) (q (q (w 0x28fe14f82f090bb 0x371a526c07b05dd 0x27ac3a28cd10afe 0x27144fa85ef0816) (w 0x15fc33647459402 0x27ea336c6170a6a 0x289427f81b104c2 0x22fc5e584dd0a2a)) (q (w 0xdaa4e2ccd10e46 0x13fc2da82e302ce 0x18542e580f313f6 0x2f2c26e8bdb0a2a) (w 0x2c3698723117e 0x4452f8cd11246 0x4c2c68537001e 0x248c36989c504f6)))) (q (q (q (w 0x3c0058a5f0d62 0x14dc2c68cd10022 0x19b42d482550c2e 0xe141ef89da8023) (w 0x14d431786330bda 0xf4a009c66d0c2e 0x7c000834b1a4e 0x8bc1378281158a)) (q (w 0x19b40088a0f0b52 0x18cc532864e8503 0xa044c882c30672 0x8bc50780130012) (w 0x14d433685a90022 0x463a287430c2e 0x102c2f689cb07c9 0x135c50b4013881e))) (q (q (w 0x155c4c187b68503 0x4e009801087a7 0x13f21efc57307c9 0x1ec27f44fd8712) (w 0x19b610482528aaf 0x2c62257c4af144d 0x2f3412846d38412 0x22fe0b1897e8e8b)) (q (w 0x44431b498390aa 0x2394340836c938b 0x96c1b4468198aa 0x141c52787569397) (w 0x84c6db824d16c2 0x2806018808c93f7 0x285e44d87491b21 0x28962a28dd70f95))))) (q (q (q (q (w 0x289e01980d901e9 0x1362527ca8b0001 0x14bc2d54a5788d6 0x1ff4453849494bb) (w 0xfec0438067155a 0x1fc40ba8a2509b2 0x29864cb87cb006a 0x28944398617114d)) (q (w 0x7b43c18a610f96 0x2162530c99704e6 0x2344cb87cb07f6 0xd43f8817514c2) (w 0x1fe42ef81a890b3 0xd40d0817510b2 0xd40ba80fe8353 0x219242cc1a908d6))) (q (q (w 0xee2530c859016e 0x3f40cc83850052 0x21c0f6805d00ce 0x2dc0588a61011a) (w 0x5d40d4846b10b2 0x12845594067806a 0x2d4512814518ee 0x1fc451280311496)) (q (w 0x244545875702ea 0x31ba0d4c0bd00ce 0x6a604881a90e92 0x2d40d489cd142d) (w 0x5d44df8a8b0eae 0x19e000809100ce 0x157c2b08a0f0ffd 0xee6033870c8353)))) (q (q (q (w 0x1d1242cc205187d 0x21644e6c757037e 0x29860008492942f 0x14cc4fa850d0756) (w 0x29c611587ee8757 0xacc19a81f30a91 0x13943fb81a909b6 0x2d8253ac09116be)) (q (w 0xda412a854903e6 0x2cf41d54a778ac2 0x178460343ab93ea 0xeaa53dc7ff14f3) (w 0xd4c0dc43ab89ca 0x136426a84030ac2 0x185c3f887ff08d6 0xeac3fb8d5918e6))) (q (q (w 0x1f7c3aa87f3047a 0x29f629981d3144a 0xd4c4c981ff0a91 0x74c2b08a77069e) (w 0x1fdc26d8a7b003e 0x29f400f8daf186a 0x163418f8a250fe6 0x7fe04887cb033e)) (q (w 0x1fdc4aa8c6d0dd1 0xeac3ff82550506 0x7fc50b8c7306da 0x7fe53a80910a66) (w 0x5ec3f788dd0e19 0x1ba410c8b570e5e 0x8044aa87f1080e 0x12ec1b642018f3a))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc10087ff0bc2 0x29d40ff87570b1a 0x834684836c8403 0x24410084e51b7e) (w 0x29d40ff87570b1a 0x4cc2f18c368403 0x13941068bb9039a 0x165c35e84e08267)) (q (w 0xdac1a783050c8e 0xd3e12e89551ab2 0x178442f8aad098d 0x147c50783eb0757) (w 0x1fdc0d4834f0ffe 0x1e0c10087cb0266 0x28943aa87f30122 0x87c2ff84f50f3a))) (q (q (w 0x4ce53a81ff0eae 0x1fdc3ff8c6d12a9 0x1ba446081a9941e 0x93c12a826d046e) (w 0x7fc3ab8133040a 0x29ba099c09114ea 0x1fbc25389d10c02 0x1fc42b08597144a)) (q (w 0x304436f41ff8fee 0x9744c6801f0e5e 0x24451287cb114e 0x3112100c2550266) (w 0x372c264872f132e 0x1cba1a7c7f1144a 0x5ec0bc8c451392 0x8041b8834f0dd2)))) (q (q (q (w 0x1fc412a8133144a 0x1ffc09987fd03fe 0x216409389cc83ff 0x29c439742018122) (w 0x349c6bc81790fe2 0x7fc10087830002 0xcea100c36f0b1a 0x49c10280671b56)) (q (w 0x95413489630dd2 0x1e7451280011242 0x16340ff87fd0122 0x4cc10088a70f96) (w 0x1fc4622849483ff 0x229c3e587fd144a 0x7fe0ff81330402 0x35443ab810506d9))) (q (q (w 0xa4a082c4e517ea 0x41ec42018566 0x289408287ff0fe2 0x1e0c0d287fc820b) (w 0x4143e5879d144a 0x41604881ff0266 0x4ce0df85c716c1 0x84c4608c170eae)) (q (w 0x7fc2728201020a 0x229c4b141058122 0x2ed44b787cb034b 0x24451282130b16) (w 0x28946f141ff8b1a 0x13243f842938f96 0x1ba4149861708d6 0x9546c2827103da))))) (q (q (q (q (w 0x302c36f434f944a 0x28941b483550e5e 0x135a1ecc7cb0122 0x26b40dc84d51652) (w 0x17fc1ec82630fe2 0x28943ef87550fe6 0x1f2c2b081d30b5a 0xcc447a872e87b3)) (q (w 0x229c63f8963131a 0x24451287cb07b2 0x302c5bd43d98ffe 0xf62270c2bb11be) (w 0x1fdc1a787f519c2 0x244100819f03fe 0x67c53c43d9820a 0x182c2e58c068b8f))) (q (q (w 0x171c3fe88a70a2e 0x7fc1a783d906da 0x4143fa858d033e 0x6920ffc0910402) (w 0x21643e58205144a 0x24410081ff0eae 0x1ba42ac81a8834b 0x93c12a8d85046e)) (q (w 0x7fc3ab8205034a 0x1fc20d2c0910402 0x1fbc58387ff1b9e 0x9b419a86e91846) (w 0x2442738213144a 0x2441098b548353 0x6a60d4875683ff 0x7fc0d481e510cd)))) (q (q (q (w 0x24408281a509ce 0x6942738213049e 0x26c2082c1050122 0x5e40bd872f1a4e) (w 0x2d120d2ca2506de 0xfc426b41a98b5a 0x35ec0d287ee83ff 0x1cbc18383b8834b)) (q (w 0x1e7451288d306d6 0x1fc400085be869f 0x6943e5825d0f3a 0x4143fd43b98f06) (w 0x1d5a1f8c3b907b3 0x13a44fa86151346 0x68c56245bf8b16 0x163410985bf0b8f))) (q (q (w 0x16fe45380910772 0x172c312835f1725 0x16fc3fb85610c2a 0x16b43ff87cb114e) (w 0x37143f845bf87e2 0x28943ff85bf08d6 0x180625487ee8b7f 0x132437480670e5e)) (q (w 0x289423587f109aa 0x1fbc084849a91bb 0x100c1fe823f086e 0x1fc430084d709aa) (w 0xc1c51287df0fe6 0x1cbc3e5879d0612 0x105c1168ddc847f 0x19c374826906d2)))))) (q (q (q (q (q (w 0x16fc30d823f0256 0xc1c18282ff0e1a 0x1e7451287550fe6 0x8b63e58091063e) (w 0x99c20b82cb05d5 0x4ac1b3836b044e 0xc7c51287550fe6 0x1084344412b8c36)) (q (w 0x1b1426b849b0806 0x4043f787f10952 0x65c1758297066e 0xdac113834d04ce) (w 0x1f7c3aa87f306ce 0x8b4095872f144a 0x2443ce87cb07e2 0x8fe0e482528257))) (q (q (w 0x1ba417780671a4d 0xdac4c682690e5e 0x1f2c116812b0ffe 0x35b2095c79d144a) (w 0x28946e586e902f6 0x101c4a08c8a845b 0x95413b86e907e3 0x1fc411687ff06da)) (q (w 0xbbc516872f1a4e 0x4ac1dc879d144a 0x132444087fc845b 0x1d5c37485ef080e) (w 0x301c12a827104ee 0x31542c68a2506da 0x9dc5c489548843 0x10843ff836d04aa)))) (q (q (q (w 0xee411687f10fee 0x4141dc422d8256 0x19746748a68820b 0x8fc3a4889b19c6) (w 0x16342c58b4316c6 0x162c27488590426 0x8b4082821310b2 0x4ac048858d0772)) (q (w 0x16fe47883f88843 0x9dc433850b171a 0x2d0c1b78137049e 0x1574317854f0426) (w 0x2d0c09b858d19c6 0x2622440c21306de 0x24d409b888109d2 0x2b141b782db0842))) (q (q (w 0x84c0828b43066a 0x2441dc812b045a 0x24443383b8820b 0x322a095c105034e) (w 0xdbc0bd86e90c02 0x349c4cb872f0fe2 0x8b60808a2502aa 0x23ca210cd2705d9)) (q (w 0x2441dc822d19c2 0xb6c6708a5e8c03 0x143a440c205180e 0x152426e87f5163a) (w 0x13ac44087ff0ac2 0xce40f986010ff6 0xee42c6822d066e 0x1fdc08281a70122))))) (q (q (q (q (w 0x12e441b412b8256 0x195a116c72f0ffe 0x172c3658c07043e 0x180630d85b50876) (w 0x69c1dc87430071 0x135a01cc8dd020a 0x191c34484b307fa 0x11fc241834d032e)) (q (w 0x12541b3826704c6 0x1fcc3fe88a71242 0x1e7451287df0eaa 0x277232bc12b0f96) (w 0x121426c41ff83fe 0x7fc25986cb8806 0x99c131834d0c8e 0x1c341838b7d06ce))) (q (q (w 0x1d543f986570072 0x1f2c3ce8a250fbe 0xb2c21040398256 0xd9c1338263082e) (w 0x19c386830716fa 0x1d543f980390e5e 0x24418f879d144a 0xe630d812b0f96)) (q (w 0x1ba41a6c26907e1 0x4ac3e58a250072 0x7fc36581b88073 0x2df40ea826704c6) (w 0x1ba4033870d060e 0x1ffc11685610ca2 0x1f7c3aa87f30072 0x4142c6879d144a)))) (q (q (q (w 0x1fc42a1812b0f96 0xe443387f68073 0x2441dc8105034e 0x41651289208073) (w 0x1e72095c9a30c5d 0x84c49141b9820a 0x6e445e87ca83ab 0x1fe20dcc0390ff2)) (q (w 0x16aa0ffc039117a 0xf92116c4e307ea 0xf2c1fc42638b3a 0x98c2d4857f04cf) (w 0x944116850d0a5a 0x1fe42ff88df03aa 0x6e412a80910072 0x15242af890684c7))) (q (q (w 0x1fd426e896303e6 0x7fc3e588a704c6 0x28942ff81b904aa 0x1fe40ea87f70ff6) (w 0x169a0dcc0910072 0x15242af8781044a 0x1862112c1f3040a 0x93a131c70d155a)) (q (w 0xe43fc8091044a 0x15fc2cf8262844b 0xdac2f78781060e 0x137411282551b6e) (w 0x1fdc3ce8a250fea 0xe43fc874d0f96 0x32f455e8756844b 0x1ff41128c350a56))))))) (q (q (q (q (q (q (w 0x2443fd81d50372 0x1ff20dcc0390ff2 0x1aac14d41d59952 0x246c3c981a305b6) (w 0x143c0dc809103aa 0xe43fc87fd0a56 0x1fe42cf824e83ab 0xfdc28642258072)) (q (w 0x89404882130aba 0x89604882130ab2 0x95413c89210f95 0xe43fc879d144a) (w 0x182a1dcc24f04c7 0x22f41f8c5ff114e 0x81413188fd0a2a 0x75465d82250772))) (q (q (w 0x6e401c87f90122 0x84c102869083ab 0x93a112c2790bfe 0x1fe4048822504f2) (w 0x14541f842258072 0x244109820511fa 0xee612780390ff2 0x1f2c1dc82550209)) (q (w 0x7540dc879d044a 0x186433587f0820b 0x2edc2ac89a30b3e 0x14a2112cdb704aa) (w 0x27942da86bd05c6 0x13741b58369060a 0x28943aa87f30fee 0x84c11242e38fea)))) (q (q (q (w 0x1ff43fc825505c6 0x137428a85568773 0x8143fb88fd05c6 0x1f2c1dc824f0426) (w 0x1fe404887fb0f3a 0x1fd40dc87ff0072 0x1fe445e810503aa 0x135c3f841058072)) (q (w 0x157c30e85a907f6 0x84c3fb84dd0a92 0x2894048824f03e6 0x1ffc3fa80390ff2) (w 0xda430f854885c7 0x7cc10987f709ba 0x15221dcc7f5144a 0xc1430f854719ba))) (q (q (w 0x1fdc26e836b06d2 0xb8c12a83b9044a 0x17543fe81ff0f96 0x7543fa81050b9a) (w 0x28943f981b90ffe 0x1fe4048831f0f3a 0x41611e87fb0072 0x32a412782630ff9)) (q (w 0x1fe427489fb1346 0x41427582130072 0x4ac56241058122 0x1fe427585730122) (w 0xa2c458412b8072 0x229c51183e50912 0x1f2c51287570bde 0x15cc317863308aa))))) (q (q (q (q (w 0x27d20dcc0390ff2 0x15cc3198bd9109a 0x13a429788930342 0x1fe408281b909d6) (w 0x244095820d0072 0x40be412b89d6 0xb6c1448337026e 0x18bc1b78bd906da)) (q (w 0x15cc095874d0c66 0x1fe427581050122 0xc3c306412b8072 0xdb41448d7883ab) (w 0x69608281a483ff 0x89665487931235 0x183462180671af1 0x1e7418481050f06))) (q (q (w 0x4ac65d81a50f96 0x1ffc3f889c70e5e 0x4ac65d81a50f96 0x98c11287fc84c7) (w 0xe43fc84e90256 0x1fe4295829a85c7 0xa2c09584e90072 0x41417181a30342)) (q (w 0x1adc3fe43b9834a 0x1e7451286e90772 0x6943e581050f06 0x98e13187fc8773) (w 0x1f2c095834f0ffd 0xa6a1dcc3b9034a 0x98c29583b904aa 0x13a409582e30346)))) (q (q (q (w 0x35ea095c0390ff2 0x1fe42098263820a 0x32ec1f842e38072 0xf962cf836c8773) (w 0xa2c0d085fb1461 0x1f2c490834f0ffa 0x8dc082879d144a 0x1fe42d582550b4a)) (q (w 0xfc63ff82e30072 0xfc4131cddf04c5 0xe43fc89e10706 0x1fe21f8c54305c6) (w 0x1c321fbc03904c6 0x1ff41838011155a 0xfdc3e5892106d6 0x1e7451283f10afe))) (q (q (w 0x1fe42d582550b4a 0x1c32008c2e30072 0xd3c183828b1bfa 0x1e7451287cb06d6) (w 0x16ac12a85a5046e 0x224c3ff812b154e 0x443fb80390ff2 0x35e2008c10505c6)) (q (w 0x1fe43c180111bbe 0x1f2a008c1050072 0x443fe892104c6 0x16ac12a879d144a) (w 0x4617180390ff2 0x1cba131ca251445 0x18c453287f103ee 0x16043ab85f30fde)))))) (q (q (q (q (q (w 0x1fec3ef87550fe6 0x229c13183b90f06 0x145417181050f96 0x14ac3fe852d0a5e) (w 0x7fc01c87f90022 0xe43fc81050f06 0x98c2bf83b883ef 0xe140d287cb114e)) (q (w 0x14b429587fd03ee 0x145417180390ff2 0x18c3fb41a58022 0x252c49140638ff6) (w 0xd3c6bc41f78142 0x552131c78303ff 0x1d40d68b330196 0x15dc3ab82c7166a))) (q (q (w 0x14dc13182550b52 0x1fcc3e583b90ffa 0x1fbc51287df0eaa 0x145403181f70ffe) (w 0x1fd43ce81b10022 0x1e0c09582e3034a 0x32e01c87f9020a 0xf942d4894b0ab1)) (q (w 0x1fd40d880630196 0xb8c0088515034a 0x1e0c01c87f90f3a 0x1d5a008c12b020a) (w 0x18e01c87f9122a 0x32e01c8b9b0ff1 0x18c42e280df17dd 0x18c082c2b30bd2)))) (q (q (q (w 0x18e04880110196 0x37c1598bef0b89 0x93c1088da88197 0x37c06587571b6e) (w 0x37841c2412b8c62 0x17a46db85e70afe 0x17a43ab8db7120e 0x1fe404880110256)) (q (w 0x1adc374412b8072 0x28945118489034b 0x95424485aa83ef 0x98e35b836b0dd2) (w 0x7dc2bf83850a72 0x17842f387fd114e 0xe43fc879d144a 0x1e0c03187cb0022))) (q (q (w 0x289413142e38256 0x18c41f583850a72 0x25ca131c7830c5e 0xfec12a82eb14ba) (w 0x171414b84d71242 0x289413184490fe2 0x98e3c186310942 0x98a1dcca310ff9)) (q (w 0x1fe400883b90612 0x18c3e5879d0072 0x98e095875705c6 0x68415981b90ed9) (w 0x18c048801104c6 0x229c0fb412b8256 0x283c2f387830ffa 0x4ac2c08ae9197a))))) (q (q (q (q (w 0x4401c87f90f3a 0x18e03187cb0122 0x18c3ff8a251319 0x19c0d2412b8f96) (w 0x1e74512812b0e5e 0x35417640678f96 0x2b5c46d8b3502aa 0x1f7c3aa87f31a4e)) (q (w 0x18c3ff879d144a 0x19c45387cb0ffa 0x802033c8a70ffa 0x84c3ab8589167e) (w 0x19c00f8cbd049e 0x1fe4031801106da 0x319406ac0910072 0x14544a480108257))) (q (q (w 0x4ac3c1879d0362 0x1fe429787f50ffa 0x3541b687cb0072 0xd6c1f4823a81ab) (w 0x1d5c1c2820d0aee 0x13fa095c5e50bc6 0x4ac5dc81a589b6 0x14dc28a80910022)) (q (w 0x1e740d887f90a6a 0x4ae01c80d51192 0x170c2e082bb0589 0x1ba20dcc0110122) (w 0x1d5c0ff825b0a4e 0x1fe403187ff0a6e 0x178c5cd87cb0072 0x139c5af87570372)))) (q (q (q (w 0x14dc04880110256 0xe406a87f90a56 0x1d5c2738b5e8257 0x4ac00f8cbd125a) (w 0x1fe406a85370a56 0x35604880110072 0x4ae19a821309cd 0x6e66db82b316be)) (q (w 0x35e20d2c1a516bd 0x6c40d281f78bbe 0x14ac46481b90f06 0x145404880110f3a) (w 0x69601c87f901aa 0x21ac3fa84e50401 0xacc19a876d03e6 0x8f4033827f0eae))) (q (q (w 0xe43fc80110f3a 0x3540f682550122 0x378c3e54067834a 0x694033801f04f2) (w 0x1fe451280d504aa 0x37c5a340678072 0xa4c44485e515ca 0x1fe46db827904aa)) (q (w 0x35604880110072 0x1f2c06a81b91ba9 0x1fe43ce8a2504f2 0x95404880110072) (w 0x13642028d7c81ab 0x1fc40cb846b09aa 0xc1417f83530c2e 0xdac1b486e90ffa)))))))) (q (q (q (q (q (q (w 0x1d543f9834f1242 0x19c3ce8a250fbe 0x69603187ff04aa 0xa1413f83590ead) (w 0xe43fc81a50f96 0x69606a80910022 0x21ac3fa84e50399 0x1d5c159833503e6)) (q (w 0x443ce828504fe 0x19c04880390ff2 0x69406a878304aa 0x68c1a7828a8023) (w 0x95403187ff0342 0x4600887cb01aa 0xe400881f70ff1 0x1fe2008c0d50f06))) (q (q (w 0x4403380391a96 0x1a8c12740d59af2 0x1fe40318067125a 0x3543c180110072) (w 0x11434140118122 0x4344cc8095086e 0x41c0aa80190d8a 0xe626b84d50742)) (q (w 0x18e23684730d15 0xda2033c5930f3d 0x5b459b409184d2 0x89c16a890481ab) (w 0x23c07281dd002e 0x18a200bc0e706d6 0x1734311408f8686 0x4364cd8462820f)))) (q (q (q (w 0x16d42e584bb049d 0x1542ae883509ba 0x1b1c14b883d09d2 0x20b45b1833519da) (w 0x1560e28787038e 0x33ca0b6c4dd0b65 0x1560dd8055040a 0x1b1a0d2c1c50f0d)) (q (w 0x234a0d8c11f0242 0x2a2c3eb825510c2 0x81439d8681049e 0x21040e281a50362) (w 0x22cc50f405580aa 0x6940dd805519a6 0x69666c833280ab 0xd9a02ac05505f5))) (q (q (w 0x5540208017802e 0x208c3b587e702c6 0x5740aa41b18fae 0x1cec1258bcf0fae) (w 0xce40808335137e 0x1544bd833482bb 0x275427389808373 0x8441098a9d038e)) (q (w 0x1f5c18c81b083bb 0x6c638c87f908fa 0xaac5b88bcf01b2 0x2f412882f7056a) (w 0x6e402a8211107e 0x35c0d281b083ef 0x2f40fb81c50d8e 0x6e402a8211107e))))) (q (q (q (q (w 0x77450c86c68363 0x24620dcc05519e2 0x319416784dd0c02 0xa5c155882d03a6) (w 0x58c669836906d6 0x81412a82f70a26 0x304c01380290e32 0x208c3b580d917aa)) (q (w 0x13ac0d885ff00aa 0x20220eec835107a 0x172c26e85b30846 0xbdc0e38c97105a) (w 0x6c402a81dd16e2 0x1fe441a81b9107a 0x28645ea86c68363 0x1f5a0dcc0550426))) (q (q (w 0xbda0d8c1b90362 0x1545b886c7034a 0xbdc6708cd2834b 0x15462a81a5004e) (w 0x340ae41a58362 0x69402a80bd0422 0xcd20aec2f70556 0x15417981a50422)) (q (w 0x356c233405582ba 0xc243d8415d8cca 0x45c3e041a58f8a 0x43c3e741b19012) (w 0x77633a8c1e8373 0x91a0fbc29f065d 0x25c400941ff84ba 0x92e1d784188477)))) (q (q (q (w 0x1fea12dc3b30a79 0x8542ae426381a6 0x30c428427f8792 0xa2e06c8a14850b) (w 0x3d407c83b512b1 0x4f609b813c81f3 0xfe2149c08313e5 0x213406742bb8aa6)) (q (w 0xe041d98058819f 0xaac15b89190a7a 0xb16137872280b3 0x18ca16ac00101b5) (w 0x60c1be82e3916e 0x124c1bf806917d2 0x185c309891908a2 0x8144d981ed04ea))) (q (q (w 0x1d145ea80610662 0xad415b886719f2 0x19e406c82f30556 0xd4e1e88936869f) (w 0x35e436b820f0dd9 0xd661a580711a7e 0x292c19c435b803e 0x12843198553075f)) (q (w 0xf2c65c810f09aa 0x7c41ad82831a06 0xecc2358d0106fe 0x21c09b817e83e3) (w 0x8dc11a83390c66 0xaac20a89a900c2 0xa3c278817c876b 0x1d34642836d06de)))))) (q (q (w 0xf963258d028773 0x6ce1f281b3116d 0x8e456a814b0245 0xee40c181b30c66) (w 0x2c0d9cbf5076a 0x144448c84e903e2 0xbcc05e82b70766 0x34041a780290046)) (q (w 0x19e406c83810172 0x6ca0f8c2ab056a 0x14ec298800b09d2 0x7c430a86171a0a) (w 0x34041a78023056e 0x19e406c83810172 0x11c2ab056a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,548886),(2,1338782651207984607975840436797446),(5,98967590600839),(7,98967590600843),(8,1491030),(9,1139547611097399488),(11,16617134962784302054722305859055173642),(15,1425454),(16,12886425686),(17,75263048704402045011157130),(27,139104933019800),(28,2028481148541439861995954996772893),(30,128103306305670),(42,1080966727188471920),(44,623997044287575755326783643816),(48,98967926169768),(49,123314123386405015691821122),(51,6715132805171774930966),(53,105563586043937),(59,19948973277228446670471174),(61,401447),(71,563009333223759931),(72,508942496047562769),(77,102158511920029105136517204),(80,1139543212648169648),(83,12550594707),(85,133605830647955),(87,9003105606937009897652),(95,544988887400505424),(96,544999333096513592),(101,1099011914573766837),(103,132505983983792),(106,292766414593564689),(110,12215058583),(111,134156727574675),(117,1139547061408858291),(119,100611824025647),(120,990911227583766667),(121,100615112966278),(124,8154379702874804502676),(129,58829979664395),(130,139104529899701),(131,563016481593196636),(133,517972787932512298),(134,16617195864489124568339110882378334214),(135,105563317608481),(137,1040432129505370247),(140,122407096840672632358789126),(141,19109680895795185690677187267669344262),(142,282270278373146871828672757766),(146,12483526811),(147,1139544312495554741),(149,1035952721415782575),(151,9135411188751258165245873797788206449078548275226),(152,1116992773347090489),(153,1040455770481967273),(154,1139539913509339336),(156,76169041687463665823301664),(158,8154397715624180719752),(161,136903694917813),(166,7084391983756851855393),(167,10470162465),(168,1139544862251368629),(173,138546787590233),(174,819718360006320198),(182,522480785875066962),(194,85772108308513),(195,1819518574713471015),(198,7718191139),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(210,9150449853946866901047),(212,1058472369826644083),(213,1089973376687399081),(214,1823994136123162642),(215,436884901942657053),(216,131953878499355),(219,130305752514731),(220,105563317338145),(230,8560329705972183711912),(231,1035923583082487942),(232,1035927981128999046),(234,544999332492271641),(236,76473708765688922161709228),(238,594281945629661003869919641648),(245,7084234324780115484736),(247,134700644655253),(250,65288156192370657376403591),(251,517946396431958042),(252,4243192539750297198647),(255,508942495175229478),(256,133605830910133),(257,1094498966547349657),(261,842273746907775115),(263,436899197472735257),(268,106114483200145),(269,1053937981860438154),(270,1053944578930204810),(273,27203930336646697224339496),(274,9298280542513911357620),(276,1000292125770471208420668547106),(277,53332421091350),(278,1117025212095135911),(285,9335174030111171772608),(287,127005338452103),(289,842259452384034912),(293,1080983221607956624),(299,1135035756072149085),(300,136905507012789),(301,1080992019110371496),(303,133602743779496),(304,100617394946216),(305,133048557821975),(306,544971291791458321),(307,1053956675705815178),(319,129207784300683),(320,702612124773646358),(322,409860005374984217),(323,1121515062189375570),(325,824242854582894678),(326,69823804402924402805981206),(327,8855504605810728960144),(328,102816619577490),(329,8117508742071639507089),(332,544988887064920086),(333,9298280541963551113388),(334,20605488388512722794080815482061471776),(337,106114214764689),(338,391845605321973785),(339,282280554095039643588122443794),(340,128107668996248),(349,1067482318263337131),(350,837769598330101906),(351,4612194960923368480800),(352,20771215915288153484462613428554760226),(353,1089973376486105234),(354,8892141389879100956840),(360,1058448728716075162),(362,95667646251142),(369,139104060252316),(370,1139543212648267893),(371,842266592497942550),(397,9297843628469205557280),(398,102816418201768),(400,98967590600794),(401,2250768520160596942870),(403,864754356279836694),(409,102816619511955),(413,842272097908883612),(416,58337312380965101647962145),(418,100617260572810),(419,129206173704365),(421,10201727009),(422,9334561461385602269201),(423,75262532177551383342538890),(424,1134990677303369817),(425,106115154182191),(428,10201727023),(429,11678187664),(433,74960116133564713265717280),(446,54407565547911714012545164),(454,8634013087382239264903),(455,1468229558448218118),(456,127008157278374),(460,76473450479738993033724076),(468,9298023757610289201184),(469,1139547611231658188),(471,102815745966102),(475,139101979648157),(480,1089995916877160617),(481,1486246156249423882),(486,138550948364315),(488,106115153797167),(489,102265050628118),(492,819751347100196950),(493,508960089374588960),(494,133605830836370),(495,1139543212648177864),(502,436899197472923677),(503,9298212957725321977899),(516,277328795044833385046067396624),(517,16174973137),(518,6678442016945168629896),(520,1089998115900416169),(522,869297544702091409),(530,12953395345),(531,127008761110663),(533,12470404365078758055954),(534,12483518599),(541,112434676557185976996626482),(544,11812593707),(546,16617236399593237087901235419493253126),(553,8928787144307517358112),(567,4280162589091381600311),(572,98967590600871),(581,9335142493365619548306),(586,36574175444400737622622240),(599,73448811145478948190920730),(603,1085462628690796689),(605,1139544862251368625),(606,544997684231733304),(608,1103514962096447634),(610,102265051127866),(611,136905574031512),(612,508960090112655377),(623,194620672491619),(624,8965959891371263647913),(627,15705358563),(628,16242229475),(629,16242262243),(631,297137347494716228791800496162),(636,869297544702034070),(637,3800475183381536366614),(638,468430992672743497),(641,869278850386501665),(644,100617461899411),(652,91816201084998),(654,73148498426729119549341864),(655,139104933011676),(656,5111761502069724527681246396686384),(659,1121528812594897041),(674,1581089),(677,623996742129952889802278699058),(689,67128468243458542767206983551720685602),(691,563013732276863021),(694,16711065689),(695,136904701657289),(696,156544844363359427010355186348799643697158),(701,1139539910891774108),(702,1058458625931321514),(705,102815948316811),(708,623996742093032377854448730280),(709,9298240006267967209642),(713,517963990832963606),(733,1135043453593067613),(735,1080981022114889872),(739,1089973926376087722),(743,1040455771018895529),(744,20106946762928426961919654196513439778),(745,11744452651),(748,2535600817311215543840439949131810),(749,8670793969593706758278),(750,13724936101522781667380),(760,1058457525144404102),(762,4612122917624860860448),(763,1080947480969617497),(764,842273745968119942),(770,8855139796093801996316),(795,14351864145614343323654),(796,128653061865561),(797,14499438098204019736582),(798,837753100084912186),(799,14315123789751604543522),(800,2312442300355490579888528234397714),(801,702645111263797276),(802,15089733908562725388294),(803,15089887040847405711394),(806,684600475714789463),(807,10470252679),(809,247606446115881703097323814922),(810,37480131907821365445066780),(812,3187043),(813,3187015),(814,102816082608267),(815,9335174031211019157681),(816,1121528811319820457),(817,9335174016363987919017),(818,517963990832963654),(819,702640713217318928),(820,68725987057750),(822,129204361732262),(823,130304208887976),(824,563013731606028348),(825,1053939631262097546),(827,83572548124705),(828,842273747645841542),(829,788221198617477152),(830,436896996973273114),(831,3350845),(832,106115422937263),(834,3252597),(835,74962256293718160435437736),(836,14942313105852063088706),(837,15052993570294320398402),(838,102262702284858),(841,3187019),(842,85768349687833),(843,102816282837014),(844,9297807593624872656977),(845,11419275138694105665279225301307527153371190722594),(846,136355548889177),(847,136351924822074),(848,3187027),(850,1116958684795871261),(851,752164366870970471),(852,586850075887736166076705276042),(854,2515266406971510306941989988876316),(855,7674750846159474008204),(856,1035926881885814886),(857,1089951383434608754),(860,4464621008332886638617),(863,4612203994514123972650),(865,76171514204273412018692263),(866,436899196801646618),(868,13556654151),(870,1094498966815826066),(872,1116972981198831736),(873,129204361732241),(874,5792971277609987088524),(878,1035933474257379361),(879,1094477525533565062),(883,7084207325725359611937),(888,8486322008206566809616),(896,810742502202212376),(897,563003285842821152),(913,98968060395688),(914,50780788071051228687237254),(929,139104932790453),(930,106114953109670),(932,842259452384034902),(934,139104932995265),(936,864771402066083904),(937,409875398806208537),(939,98967590600790),(941,80273610948698),(943,80273610948704),(944,134156727894228),(946,8117382642381584810124),(948,4243233078744281964594),(950,1053945129088696492),(952,66498004335678723170926736),(954,6899604764352240640087),(956,132503433502889),(957,127558852468871),(958,544999332425244697),(963,842273747377537158),(964,136905372278929),(965,139104530170037),(966,139104530301109),(967,4612208489316584267835),(970,119302850756663),(986,7084360466806669582369),(1009,11744452647),(1010,837769592356388891),(1014,508966138500620335),(1040,4612194984015327404061),(1047,1089997560506671187),(1053,8486344547104015343750),(1060,13429788191944845393964),(1061,6980165667),(1063,1117019159009239136),(1064,50031738748950),(1065,9150422796067836272662),(1066,12550815771),(1067,102261024579611),(1068,106115422871725),(1069,544999334170386520),(1070,1116998272919207993),(1071,139104933011672),(1073,105557411717147),(1074,14228791441),(1075,129205167055014),(1076,50583642456123),(1078,1053947873035296801),(1079,100617059221639),(1080,100617059246215),(1081,508942495779250208),(1082,1080949679992873053),(1083,409875398806396960),(1084,3579078225698862096439),(1085,128655746220065),(1086,12282380311),(1087,105559626563617),(1089,36574175444396339576045600),(1090,1094477525801844870),(1091,409875398537773085),(1092,9187573055923462799541),(1093,14351864159359312551942),(1094,132502896615594),(1095,132506923163821),(1096,139104596893867),(1098,1085494516071653521),(1099,12885639201),(1100,1139543212648317130),(1101,80273610948694),(1102,1121515067424448672),(1103,12886179873),(1104,1139531664957218976),(1105,100065961238662),(1106,106114617548960),(1108,136351656386614),(1109,1121529912374952103),(1110,1116998272918749241),(1111,14315123807345938333762),(1112,1139543212648112304),(1114,12550815883),(1115,14832705692),(1116,1058448728581857446),(1117,8892389104352958570671),(1118,16174817455),(1119,47833118097433),(1120,1094504467595583658),(1121,127005875372207),(1122,9298280537558256320614),(1123,1139547611231748312),(1124,1121524407836917846),(1125,1044962120432017583),(1126,127005875364010),(1127,1035891143059628115),(1128,1134992872366907451),(1130,783706608773414958),(1131,106114617376801),(1132,1053905541636317280),(1135,102816149790859),(1136,3579082731498989117472),(1137,9150670557827942449320),(1138,106115154436265),(1139,102816619372691),(1140,132505715417264),(1141,136351119515694),(1142,16912711773),(1143,1135039063399211180),(1144,131955691233424),(1145,1094477525533655194),(1147,1094477526070435974),(1148,105565598990369),(1149,1135037413930442924),(1151,1035927975893524519),(1152,102816149790893),(1153,98967791960232),(1156,54407565543407564495143048),(1157,1121523314097250473),(1158,100616455241779),(1159,563016481592983602),(1160,1053944579131490442),(1161,5608373201693344792600),(1163,1135039063197065312),(1164,1135044011537268916),(1165,136905372786904),(1166,563016481593065532),(1167,129207784136843),(1168,544971292731113504),(1170,9335174029561080225960),(1171,16712106073),(1172,842272097640358027),(1173,1080916691489529873),(1174,129205167063215),(1175,1139531660124684344),(1176,842269349062525062),(1177,1139544862318485724),(1178,139102986346675),(1179,9664462895),(1180,9334597490184164933664),(1181,11745444009),(1182,517946946456313882),(1183,1049434931854647462),(1184,1139472834373484592),(1185,522480784801194034),(1186,1134992874514653275),(1187,139104932823253),(1188,73446708122085550532780070),(1190,563012083009683516),(1191,12282150963),(1192,1085496717980688557),(1193,132506655146185),(1194,563012083009585200),(1195,7084252354570109820987),(1197,16711876713),(1198,8855301946026721869968),(1199,9150670557827942711496),(1200,132506990280849),(1202,136347495440417),(1203,129204361674891),(1204,100059920646177),(1205,111611974123661),(1206,7121253958802984001708),(1210,11812552857),(1211,563012083009781808),(1212,842273747377684630),(1214,85218258731082),(1215,47830903504921),(1216,1094498968359362743),(1217,842270992692158489),(1218,563016481593032760),(1219,563003285842837578),(1221,1099011915513651410),(1223,1058470169796796572),(1224,12282380423),(1226,1121528813870252208),(1227,12953297049),(1228,50583642390587),(1230,72845455022300008735309849),(1231,8523206506205483950226),(1232,8892375597952793968813),(1233,134702725243050),(1234,32437740740630),(1235,1121515066753458342),(1236,62871226962413673927286920),(1237,1099011914909311159),(1239,129207784398987),(1241,100617059377297),(1242,73148535419304704906485931),(1243,10201784459),(1244,75261535936264067276226700),(1245,47832447057946),(1246,7453250304037310570635),(1247,102816082534539),(1248,16617236416925606785221221818539524102),(1249,128100688592944),(1250,117571393562200371294715910),(1252,563003285641101341),(1253,292766964282294289),(1255,133605831123122),(1256,563003285842886688),(1257,48384350666807),(1259,16711876725),(1260,1139547611030438069),(1261,1035942277062131846),(1262,436899747295928345),(1263,14161469587),(1265,1035928531555958952),(1266,123617277192009961460531234),(1267,8117382631936224346265),(1268,13356163207),(1269,1121528813870252205),(1270,50031738896426),(1271,133048558166049),(1272,1062978718233125003),(1274,136904701575337),(1275,1089966774986432544),(1276,1121529913046130869),(1278,47832514355250),(1279,9335142491166260265074),(1280,7674638256168789745799),(1281,1121530463741853863),(1282,76171514204273412018700455),(1283,1121529911972389045),(1284,9335142471920310231127),(1285,13960298567),(1286,16711065705),(1287,139104933011692),(1288,123616354679158742884614178),(1289,76171477315286115515269330),(1293,6752296554381175873682),(1294,127005875183751),(1295,842273747377504394),(1296,842203920335069206),(1297,8892393607393635139616),(1298,704545),(1299,6752269527285920596103),(1300,1040455772025577647),(1301,105565397712943),(1303,133603213631642),(1304,136905574195369),(1305,517963990765748250),(1306,1085496714893582504),(1307,517964540790104090),(1308,8855274888140710928435),(1309,10133700634),(1310,134697892724818),(1311,517946396431925270),(1312,563013732679901244),(1313,47830500843537),(1314,2535581007851665260734022372622370),(1315,563012083009781840),(1316,252561531298705554139634548742),(1317,10402136086),(1318,30790016966678),(1319,102815948284049),(1320,1121515062860415036),(1321,562985691509030944),(1322,517946396499173398),(1323,119303521828896),(1324,12550619187),(1325,12549775387),(1327,98967590625448),(1328,119311240331438),(1329,2535600816102142132265419658395682),(1330,139103053611165),(1331,139104060244125),(1333,127005875314838),(1334,544999334170198057),(1335,563013732679901276),(1337,134702725243034),(1343,127558852821063),(1346,5755816546595225657376),(1347,58830449516621),(1349,102816082665617),(1350,16644776141),(1356,129205167038618),(1357,563012082808397901),(1358,133603213631654),(1359,13282196222757367775281),(1361,2150183021712667094620374800023562),(1363,132506923581645),(1365,544988885588344857),(1366,136903761952921),(1367,9150404794861318774800),(1368,136904768397491),(1369,119303521927200),(1370,136905372664009),(1371,139103993299117),(1372,562985691509096480),(1373,1085466478256726161),(1376,139104932823221),(1378,1089973926376145066),(1379,1049465722005479594),(1380,842273746773524627),(1381,102816619602074),(1382,136905372663977),(1383,7969754636150751019153),(1384,7084346957107501006992),(1385,623997044361407791259610415304),(1386,130304678666394),(1389,563000535318700064),(1390,136905506881717),(1391,1094503914618151085),(1392,16980541533),(1394,1121529911972421813),(1395,6494033124652764766344),(1399,6752310034939394064471),(1405,139104932790485),(1413,1085496716772614289),(1414,12027736551604970209352),(1417,12953264273),(1419,4317056072838673784854),(1423,1121530460586778732),(1424,12953297041),(1425,297140974714950986839901093940),(1426,121510599155912),(1427,20771621605574722358532351492748804162),(1428,1393959929388077116453983849704481997908934722),(1430,1094477525197996179),(1431,139104530170069),(1432,139104396075228),(1436,819754099772031030),(1438,133605831155925),(1440,132502896590993),(1441,129205167055002),(1443,14564352146),(1444,8671010157221442347178),(1445,1035927981598785670),(1446,3911052058432072990726),(1447,132502896558225),(1448,1044962122311000233),(1450,133603213615274),(1452,133603213394067),(1453,990879889489027212),(1454,1116976276981907488),(1455,1121529913046163637),(1457,12550750355),(1458,11745443879),(1461,130303940485293),(1462,9150670557827942441133),(1463,9297667978737956421706),(1464,98416425255046),(1465,74962255690162136645107729),(1466,136123914136696357036982884273683326713862),(1467,8633913996643820191879),(1468,127005875363990),(1469,96217066455174),(1470,436884901674221593),(1473,941305103041044527),(1474,1135039063399309484),(1482,391848905467682848),(1485,16174817453),(1486,8929305058264664907793),(1488,1035927976296177703),(1489,1121528813870399654),(1491,562982392705753130),(1494,522480785875066930),(1495,136905372827849),(1496,1139547611231699156),(1500,136905574211810),(1501,48384350765111),(1502,702630267789516861),(1503,12886081569),(1504,1139547608345649309),(1505,684599923609698330),(1507,562985691509047338),(1508,8929021365024385925136),(1509,1089970077414260850),(1511,7121253958802984001682),(1512,837768498281513018),(1513,810744701695393960),(1515,1139547061408850093),(1517,864790096045736000),(1518,1103484724587069579),(1519,824256599484997767),(1522,1094503917571063974),(1523,1094503917638443174),(1527,14832787602),(1528,837765749569536138),(1529,9335169526511208620205),(1530,1139539913509134509),(1531,1139539913509036205),(1532,102816082665626),(1534,1139543212648366256),(1535,9297978721614351261750),(1536,138548934877277),(1537,8486321992267675230262),(1538,102816216883354),(1539,1139544862251368620),(1540,76473561182699992212930731),(1541,96768768680071),(1542,1058470170803527855),(1543,1058448728514551943),(1544,127005405601927),(1545,96768768532615),(1547,130304678682797),(1548,1085496717980590253),(1551,544997684567400496),(1552,4464621031976145002543),(1553,134705611301043),(1554,1121528814205984944),(1555,436899197002973213),(1556,139104597450987),(1558,1139547611366039761),(1559,1099011912291991708),(1560,4612194984015662809105),(1561,436899197472735261),(1562,1121523315976298665),(1566,517972787932479526),(1568,1117024664621293736),(1569,10201538649),(1570,16644243545),(1571,563003285641371677),(1572,106114617516192),(1573,132506721837229),(1575,3431504273660417630230),(1576,1053925882802675799),(1577,1089954680358510679),(1578,12953444525),(1579,1089973376687440038),(1581,129204428857517),(1582,129204428857483),(1585,128104917229737),(1586,15637799081),(1587,9298280541963685331113),(1589,15570501721),(1591,842269347921715334),(1593,139104933011688),(1594,1121531011081502901),(1598,14564303000),(1599,9298276039463032750258),(1601,508960090045882400),(1604,517972787999858726),(1605,508960090381090833),(1607,14942272563557865635867),(1613,4929100957977402469016370397888576),(1614,9187577558970112794774),(1615,9150666051479267508390),(1616,134156727894237),(1620,136905574195431),(1622,1121523862846480534),(1623,133602945179814),(1626,1116991675178483832),(1627,63228361768982),(1628,133047350132758),(1630,132503701938349),(1631,85772310077578),(1634,139104395952301),(1635,522480785270988887),(1638,8966153550553756868782),(1640,124806650757288),(1641,842273747646120104),(1648,12953444521),(1649,111612980969628),(1650,517963990832963609),(1651,544999334170386488),(1653,7121285486199533084817),(1654,133603213631658),(1656,133603213631623),(1657,842273747176325270),(1658,842273747176317063),(1659,153824247165813226898073070772647151149090),(1660,100617126535303),(1661,1040434330542137483),(1662,139104932831445),(1665,114362766925959),(1666,9298262511619103187123),(1668,9298240006267967250602),(1670,100617126535337),(1671,127005875388591),(1672,1040434330542112918),(1673,9298280542513910939817),(1674,544988887400505376),(1676,391843957598109721),(1677,544983387358937113),(1678,10469466139),(1679,100617059377302),(1680,102816082665619),(1681,1134986277444886544),(1683,12215058455),(1684,100617462005907),(1685,8928908745346887942176),(1687,134702188167317),(1689,98967590600800),(1691,102264782405655),(1693,102264245534767),(1695,9664413743),(1702,47832514355238),(1703,129205167055017),(1704,1139544311555645621),(1705,1058448729051619463),(1708,508942496047685664),(1709,12214550551),(1710,9298240006267967234218),(1713,134702725259445),(1716,76170148775871153234411665),(1718,106114617442449),(1719,1099011913835569335),(1720,1139477232420061240),(1721,563003285104230429),(1726,122408351372412926619615298),(1727,19940793260981850140194676532354359330),(1729,1000285777286429109446454345762),(1731,5313171253318732398624),(1732,123315045737123898500644930),(1733,100616455266439),(1734,837770148085809267),(1735,127008761045127),(1736,102816485163155),(1738,123617129618052973334986786),(1741,37783396483989134968823856),(1744,837769592692203552),(1745,432393396943249440),(1747,1058472918575931567),(1749,127005405601961),(1750,105564794388544),(1751,9187573052624927580329),(1752,990878240020267041),(1754,563012083009732650),(1756,53330676514872),(1759,1139547611231772903),(1766,8633913992244163068039),(1767,4612194978517701885969),(1769,1139543208688459933),(1773,106114617417873),(1778,436899197137412125),(1780,1098977826827378841),(1783,824191721117319194),(1787,6751801097391215714330),(1788,55314112063901584438067226),(1789,136904768585881),(1790,1121528812057993369),(1792,1121515067021893786),(1793,1121499123699884059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e20d9cceb06e5 0x7c6087871102c6 0x6ce0ab834b0366 0x124c30a86331a09) (w 0xfe41e583e10706 0x135426c84a107f6 0x8c01480bd1972 0xadc33c80d90366)) (q (w 0x67c10d83388473 0x55400981010a7a 0x204a1dac46b07a2 0xed41a843b991b2) (w 0x18542e585b50772 0xa5c11c846b18d6 0x6cc011834f017a 0x202a1dac67901b2))) (q (q (w 0xd3c15b83b513ee 0xed633c80d90366 0xf963fd8c5308a5 0x193433443f19032) (w 0xfe41fd84d7094e 0x16d41c183b90796 0x11ac30a85cb1a0a 0x186c01482970472)) (q (w 0x3640d983b507e2 0x119211cc2b70cf2 0x27240aa80730ae2 0x4d467e8946876b) (w 0x4d21fbc80f026b 0xc6c40e413589d2 0x6cc01183f7026a 0xadc11c84e901b2)))) (q (q (q (w 0x254400541358cf2 0x83c38a431b8a6e 0xfde40287f51026 0x17dc1d08a450fd9) (w 0x3bc4e884d715b6 0x11dc1da40ef894e 0xed638787ef1002 0x3bc235843515a5)) (q (w 0x16e2077c61b13a2 0x1f3c21181ff09f6 0xed407787f1102e 0x7cc1b683f71096) (w 0x74c0f6858b0006 0xfc418d8059033e 0x4d430d89190a2a 0xaac18f82970472))) (q (q (w 0x6cc0118015017a 0xadc33c84e901b2 0xeba011c34f003e 0x3640d980ef817a) (w 0x14cc2758cd1041a 0xadc01185130a22 0x19e401482f30556 0x4d65e7836c8047)) (q (w 0x6ce04482310435 0x201a0ffcaad01b5 0x207210dc80b175a 0x245c3f6423186a2) (w 0x205a11cc7cf102e 0x2084397431b8bee 0x23243fb87cb0ffe 0x16dc211821a869f))))) (q (q (q (q (w 0xed65de87ce8437 0xb52090c12111d9 0xaac0118135000e 0x197416a4135856a) (w 0xad401182f3000e 0xb561f483f88047 0xa0426b80c50e21 0xfec1f98347069e)) (q (w 0x23b40bf8087010a 0x1c8c494805f113e 0x401e84f50a66 0x9744bb403d800e) (w 0x1c6438b871f00bf 0x1fe402f87f6810b 0x17c404417f8ffe 0x5fc107880f100e))) (q (q (w 0x43c02fc239010a 0xf427489af0472 0xadc155801f1456 0xf620a85150002) (w 0xbec0be81e91251 0x26bc02f408586de 0x145417d8a050a0e 0x21400f8a2b0696)) (q (w 0xaac15b803d0002 0xaac15b89190046 0x24ec4668058807b 0x240a01ec03d0422) (w 0xaac1088779111a 0xbec11281ce80b3 0x1c01182ab056e 0xadc01e80591a26)))) (q (q (q (w 0x33ac1ac403d8556 0x3154000836d003e 0x1e0c475859280b3 0x4d41a987910f0a) (w 0xdb427c8ceb017a 0xaac15b872311ca 0x84c2ac405980b2 0x2160dd826080bf)) (q (w 0x29c3af83d111a9 0x1644c882f9116a 0x361c3fc40598d02 0x22f413b84d508ea) (w 0x12841b7836d02ae 0x315413040a78c66 0x55c06c8b5c826b 0x24d4250836f05f6))) (q (q (w 0x54469485db05ee 0x54617b88bd05b6 0x27416f862b0d51 0x142417c817d014a) (w 0x276a04ec0f3055a 0x7141bf83e707c2 0x23941308151038e 0x13a413f417f814e)) (q (w 0x89631885e9039f 0xb7c09f80e902f9 0x3a617c82250c56 0x161c07482af039d) (w 0x22f404e81c702fe 0xdb413b8151038a 0x29c472826106de 0x2741358b6a813b)))))) (q (q (q (q (q (w 0x1d4c406409d814e 0x3a60ab8a3a814f 0x9dc41f8c8b0df1 0xdbc1b68157117a) (w 0x3a417c413f813a 0xdbc09f84a1126a 0x27462a88e5196a 0x27402c87c5022e)) (q (w 0x1ff204ec09d101a 0x55c0bb871d014e 0x29e02c87c506de 0x1dcc3f588270071) (w 0x1f1439f8847094e 0x29c39f815f00b2 0x1cba053c09d101a 0x1f7c3aa87f30072))) (q (q (w 0xabc17c40e99a2a 0x29c4cb80e8827f 0x29c62184d481d3 0x3a600f854501d2) (w 0x45c0aa80c50ffd 0x129c47689970e3e 0x7c04e854501d2 0x5464e887c681d3)) (q (w 0x7c04e854501d2 0x164074869f00b2 0x5de318881c81d3 0x2f40bfc8511001) (w 0xabc112c2f9039f 0xb6c112423982ae 0x73a112c1570c5e 0x77440d426182ae)))) (q (q (q (w 0xbe412486c30b16 0x89440e826105f6 0x8e440b881309d2 0x73c5bc41dd84aa) (w 0xdbc0ab81dd039f 0x239469988bd06da 0x77602c87b918aa 0x259c15784eb0d0d)) (q (w 0x8960e38d0f134e 0x8e602c82610f71 0xdb440d8255183d 0xb6c4098817193a) (w 0x8e417c8b79117a 0x157c4728d3306de 0x152a0eecc5503ba 0x9dc124858b0a42))) (q (q (w 0x13a404e80a704aa 0xb6c1578c9d06da 0xbe45bc8297117a 0x2760ee8c5505f6) (w 0x145c2cd84070dd5 0x29c07488051012 0x9e412a81dd047a 0x270c63540a784ee)) (q (w 0x373c37140e98636 0x8e63e087c70f6e 0x1364600899701d1 0x238437440e989ae) (w 0x3a420386990dd6 0x3a4428880881d3 0x77402c82550472 0x27413b8279017a))))) (q (q (q (q (w 0x3b401b40e982ae 0x29c07487430bde 0x672053c36d013a 0x68443880ed044a) (w 0x230c13c8d29013a 0x340a074c0a7038e 0x26d2076c5411882 0x1854298849311e2)) (q (w 0x232c289855501da 0x26dc50d80291222 0x34a40d0805901b6 0x343c15782db04f2) (w 0x230c13b809d01d2 0x4d41b780a7038e 0xa94399409d91ca 0x29e3dc87110fe2))) (q (q (w 0x3a642880c50fe1 0x1ee438888010a8a 0xf4402c809d0002 0x32a202cc09d003e) (w 0x165204ec5270bc6 0x338a076c39b073e 0xcd419c8935026e 0x1b8445484c8826b)) (q (w 0x9443a2827713b2 0xdfc13341dd8f42 0x8e01182fa844b 0x1bec36c8477188d) (w 0x8e637686e50dae 0x1f32046c8650119 0x1f4c3e587d90ed2 0x9d46d542618faa)))) (q (q (q (w 0xd3e23a885a84cf 0xbda1a9cc650c2d 0x14dc2d540238046 0xe7e0e0802286b3) (w 0x4a1e8c20704a5 0x56415243e98e9a 0x17e60b805e82b3 0x8ea0c4c1891545)) (q (w 0x594107423b8e9a 0xa961bc89c0841f 0x1ea208dc3790235 0x67c33041dd83ba) (w 0x265404e88fa87e3 0xf841e5409d984a 0x101612a8c0a87ef 0x13fa20ac3490acd))) (q (q (w 0x105e40988190772 0x86e2db821b105d 0x1c3a210c47713a1 0x135c23b8351094e) (w 0x1a54388443589b2 0x24d43914437830a 0xc3c06182ec8893 0x114e3d087111036)) (q (w 0x4a4092804d0295 0x1c4414287b8809b 0xbea092c8010f42 0x944000445583ca) (w 0xf461e8891088c7 0xbc417782c90239 0x1226000834a88fb 0x1e5a259c9650fb5))))))) (q (q (q (q (q (q (w 0x12a401c41a5834a 0x2e40c1814a8073 0x43c5278bbe8173 0x17f2271c15706de) (w 0x141c30b445188a2 0x864452848889e3 0x121c497421982ae 0x12261398c0a890f)) (q (w 0x13e62d48551049d 0x169227dc1bb1539 0x2422286c5a903da 0x36ac273450f8302) (w 0x14a61598c2e8a43 0x234439483550f8d 0xb1613a82c48a5b 0x14be38f87430e39))) (q (q (w 0x14ce1a58997029d 0x14e6284887101e5 0x4229dc0d30f49 0x2efa010c02100b2) (w 0xd622a3c1571892 0x17945dc435984ea 0x146628a85188a97 0x6220c9c9670325)) (q (w 0xcac19480470442 0x4be1d0812e808f 0x2b9a110ccf111ed 0x248441c43298062) (w 0x1f6a2abc7d50f4e 0xdac3eb87d319ce 0x42408b87288abb 0x1f322b3cd1d0f6e)))) (q (q (q (w 0x1e7a2b8c70f060e 0x193c19c457f8fca 0x20343be870e8b0f 0x2a722cfc7ef0f9a) (w 0x1da441641c38386 0x1fe441e8809106a 0x1c9c02c872a8b87 0x175637e830f0632)) (q (w 0x75e0f181d709fd 0x2cba2edc4e50155 0x13743de45df897e 0x300c3d345f38f7e) (w 0x17ee23a84d88bef 0x2fa1d2c3a50889 0xc40fa4445894e 0x14e4107870883eb))) (q (q (w 0x94c12889b300c2 0x1f3c3e6801f038a 0x122a2fec0591456 0x122e01182f7098e) (w 0x1f2a300c05903e1 0x17f602c87510bfa 0x28aa24fc117093d 0xa5c5ef461980b2)) (q (w 0x164521832f0e12 0x94c3d886e503e6 0x187e02c8751038a 0x1ec430f805910c5) (w 0x186400f461f80b2 0x186230fc61f0c33 0x17f430f87511aa6 0x36b230cc0590f96))))) (q (q (q (q (w 0x1f72315c0590bfa 0x28dc250861d0c5a 0x142a480970abe 0x109c3e9810b077e) (w 0xb843ec84eb0b5e 0x543e5874f0f92 0x1643e687d5063e 0x7cc67882cd0b96)) (q (w 0x98200ac1c504a6 0x5467884eb084e 0x5b43e9401580b2 0x1f543ec84eb084e) (w 0x1f64211801500b2 0x1643e587cd19e2 0x17f430f86190c56 0x5602c87cb0ea2))) (q (q (w 0x25e40b869d09b1 0x205c40a83b916dd 0x1fdc45f871682db 0x1fec45f871a84c3) (w 0x6ce33981b28b5f 0x1c1bf83b10719 0x209466387f286ff 0xe3627984ed1006)) (q (w 0x32e21d8c059177d 0x83c37644ed89b2 0x17f637486eb0dae 0x7141adc00106b5) (w 0x9c011461f85f6 0x33c4275461f8c3e 0xb1402a462b884e 0x32e415585fd0992)))) (q (q (q (w 0x2f46228cf11322 0x7141288007143e 0x192c06c89788c97 0xd6c0e28253040a) (w 0x205a1adc3b10c3e 0x1ae4388461f90e6 0x311426c80971036 0x541fd84130c02)) (q (w 0x7c1ad80070012 0x1c4418c861e812f 0x110c2e8461f9036 0x20f43f3876b044e) (w 0x1ae4555836b0c1a 0x13541ea83190c1e 0x83c40645d189b2 0x2400a85d10ffa))) (q (q (w 0x1a2411445d1800e 0x356461084950806 0x1bfc38587190946 0xf542e8870f0e3a) (w 0x5430f84d909aa 0x18041c680070012 0xc6424a4229988a 0x20c441688130e2a)) (q (w 0x543008c450452 0x1c72114c0070012 0x1ff4421880d19ca 0x187e0b1871c8ba3) (w 0x8a66788229003d 0xe241ea84a30811 0x1c4433284d909aa 0x1c2c38d8601188a)))))) (q (q (q (q (q (w 0x1c3c38687130e2a 0x10262c6835b00f2 0x10243008c451339 0x192e0038009002a) (w 0x1ff4406820f1035 0x25c11484090c96 0x13b204bc00119e2 0x31043008c450386)) (q (w 0x44c3bd83fb0826 0x25c0e582fb017a 0x18041d741c386b6 0x70c1fc862b0aaa) (w 0x44c21382fb017a 0xd6c04b81cb072a 0x44e1bf8540812f 0x174415583190e01))) (q (q (w 0x1804622836b05ee 0x2a2c0038009002a 0x7144d9825104aa 0x24366835b012e) (w 0x2d3c089877b09ce 0x7141ad88671366 0x334c17a4113812e 0x26cc545811301b2)) (q (w 0x25e1ad8097038a 0x3ec0ba8d2f0c29 0x1234530411381fa 0xd6c0188113091e) (w 0x36417c8007143e 0xedc6714113812e 0x1b0c5fa81b30796 0x1c432852707f2)))) (q (q (q (w 0x280a0d9c02509d2 0x26a20e1c6c30bda 0x6cc0e184131576 0x27a467a82ab004a) (w 0x164678802313c6 0x44c04b839f06b6 0x1c6445f87f88227 0x44c0e580228367)) (q (w 0x7140114113812e 0x2a04bc0970226 0x714003809717e2 0x23b426a80a68227) (w 0x70c048831a8387 0x24601082390a5a 0xdf44b582d500d1 0x31cc0c1842d0122))) (q (q (w 0x9d40d589b313d2 0x5402c811303da 0x1c04b8bf10012 0x24630081c504a2) (w 0x7140488ab105ed 0x20c03f81408227 0x269c213825a80ff 0xa5403f83f90aaa)) (q (w 0x684128825300b2 0x71417b82d913d2 0x2d3c263877080ff 0xb6c5f8805900fe) (w 0x244421682f705b2 0x25c0038091038a 0x190c4d2863c80ff 0x44c03f81c3014e))))) (q (q (q (q (w 0x25c17d80bd0c02 0xabc16d848b038a 0x714004809105ee 0x203a03fc1c51b16) (w 0x34ec52983ef13da 0x16a412a8abb177e 0x1fc0004091852e 0x44e69b8154814f)) (q (w 0x1ee440b82bf1039 0x34dc62787b68453 0x1ee431e89dd0226 0x1c00480150e0e) (w 0x44e04b80a70042 0xafc0d788510ca9 0x6be232843904ba 0x8e60d888bf0e31))) (q (q (w 0x136426a8403035d 0x14720d7c25d07b6 0x11dc297866310be 0x17fc010846b06a2) (w 0x26a428f8d0884b7 0xc94005851d04c2 0xb6c61181f303f6 0x7040128a03048e)) (q (w 0x17f405e82fb034e 0x13240d783fb0942 0x264412d84d909aa 0x8e415f8d5904ba) (w 0x6be00f802100b2 0x6bc40080e90e21 0x25c0038009002a 0x3a608980a700fe)))) (q (q (q (w 0x1eda0d7c52b0ef5 0x25fc38c41fb841e 0xfec3008a56848f 0x124c1c183cb07f2) (w 0x72c5f28531143a 0x96e3bd8395000e 0x96c40b8b830b35 0xe0c1e583f907f6)) (q (w 0x28744888493003e 0x25c3bd85150a62 0x1c00481af002a 0x96e1ca81cb17ca) (w 0x91a130c25d0b35 0x16f430a42478362 0x96c21381cb05ee 0x984123802084b7))) (q (q (w 0x10ec05e890c848f 0x9862ff85af02aa 0x98468e8a670799 0xf5c42486c10d0a) (w 0x294c2cb833f0abe 0x35641b582cf0226 0x150c26d853104ba 0x7c123842709d6)) (q (w 0x96c05381f100fe 0x1c00480150396 0x6bc3bd8515012e 0x54053823900b2) (w 0x25c01080070012 0xfdc0484113835e 0x178c49381c28123 0x60c11a83851372)))))))) (q (q (q (q (q (q (q (w 0x15dc58585a9175e 0x5402c8091078a 0x1fc00f80070012 0x25c21680a70c02) (w 0x283a048c991055e 0xabc00580910b02 0x1d4c38f40919322 0x72e52981af901e)) (q (w 0x7ee38381fb0f71 0x6bc0e58241178d 0x131c49a81cb83f6 0x70404884c10586) (w 0x840038009002a 0x180403f801f012e 0xfe44c88297014e 0x122c0e541fb93d2))) (q (q (w 0x1c00480150982 0x1fc00f80970042 0x264414b80a70c02 0x130c05c81c28397) (w 0x11ac63985e307c2 0x14dc518850d12d6 0x2440cf8789159a 0xfe40fd81cb195e)) (q (w 0x2404b805913d2 0x272a048c0a70c02 0x11dc1a886d70686 0x294a05cc0210c7a) (w 0x2e43dc881d1706 0x104c02c846b0026 0x18d42ce86128027 0x1ccc40e8a65185a)))) (q (q (q (w 0x1bb45c180d514a6 0x136420784130f72 0x29c00f86010026 0xfec04b801500fe) (w 0x3a400480070122 0x29c30040138226 0x113c14940138026 0x21c43280b701ee)) (q (w 0x124203fcae700ca 0x2b3c01680b70726 0x1fc00581c1144e 0xec4018889f081a) (w 0x364009805902ae 0x1b9426487d6805b 0x1c5bb407f8f9e 0xb60168600810f))) (q (q (w 0x26041ee80ad145d 0xf244f84091856e 0x2de003883a814f 0x714102826f0499) (w 0x135c2c8808e8173 0x6844ae408f94a6 0x183421e862281ab 0xd944f2868b0bae)) (q (w 0x1a6a074c5970a46 0x3de18983170c0e 0x44e269858f020d 0x18944f28b130e55) (w 0x1c8439a86050b1e 0x28420e0c1e30b1a 0x70e3128599059e 0x15ac53182c90ac5))))) (q (q (q (q (w 0x35f40e081c30ac2 0x18240f185231b12 0x1cb4390873510b6 0x7062ea84b10b9a) (w 0x72e02c8d950e4d 0x29b40e1872b0ad6 0x120c2658d8901ee 0x1cb439087350382)) (q (w 0x1caa0e0c4b10b9a 0x1ca429683490396 0x70e30d87210e6a 0x10aa0e5c9850e7d) (w 0x1c9c48782ed012a 0x1cac32380590596 0x29044aa89e5044e 0x339c292809b09be))) (q (q (w 0x22bc35a86a10c16 0x120c2658d891afa 0x12d40e081cb08ea 0x1c8439a89450962) (w 0x1cfc2e6861b0e5a 0xb2c2b140958e66 0x182c673852514c6 0xd5a04dc56b0b9a)) (q (w 0x3dc16781c3063e 0x1a2c344867f0136 0x2474083856b0ad2 0x29bc39687210e6a) (w 0x1cfc23f84830b9a 0x182204dc0950e66 0x1ccc04a809b0226 0x162a04ac73f0b9a)))) (q (q (q (w 0x33445d1409b80be 0x1d9415e40f788f2 0x44e15783dc820f 0x206a0e0c2331119) (w 0x70e3d087111a36 0x72e0aa806f1115 0x78e5fe8c6511c5 0x65a04dc2130135)) (q (w 0x83c3fd41fb8602 0x202c40c80010e36 0x8e662987fa846b 0x27246b9812f06cd) (w 0xd3440c42418972 0x2b1409a836e848f 0x93602c8213181a 0x8d212dc3690fb1))) (q (q (w 0x9e412d426191be 0x84c4d1425b84aa 0x1eac13181548527 0x96e12d823484c7) (w 0x210a155c8b107bd 0x220c2cd846b12b6 0xaf63ec84070992 0x55405e82f904c5)) (q (w 0x1fea131c32f052e 0xafe40c84d51412 0x1eaa131c2630f85 0x2f43fd80d312f2) (w 0x7cc131820502aa 0x48464542c3846a 0x71437b86b3048e 0x2a2c5fc8d21107a)))))) (q (q (q (q (q (w 0x25e444682530fb2 0x2f406987ab00b2 0xb0c40c823502aa 0x112417c42c98ff6) (w 0xb2c662883c8597 0x1dc02c8255057a 0x21143d5893b049e 0x33406884a10086)) (q (w 0x23842fa80bd01a6 0x98c3fd880b02aa 0x1dbc16182c90f86 0x206411a823d0fd2) (w 0x1f0c08b880a84c7 0x20644f78263057b 0x4041788297066e 0x98c11a8251034e))) (q (q (w 0xaf2161c81913de 0x1eac4d98bcb1596 0x98c08082350586 0x98c0a9881913de) (w 0xb0e37b881913de 0x1bc12881a708f9 0x54c11a87e90082 0xb2640c89ef04c6)) (q (w 0x239c67c826101e5 0x8d418f82c90f56 0x27bc13182bd0586 0x11d43fd42619032) (w 0x166c28a86171086 0x27bc26c846b04aa 0x271440542c39032 0xe9c0f0802f0c92)))) (q (q (q (w 0x16c03e804100de 0x1cf41b580b50292 0x1bdc09687d91796 0x9ec12d827904ea) (w 0x135c25082c3107a 0x8d43f4876f09b2 0x38c4f782630202 0xbe40c826104aa)) (q (w 0x454031806f0c89 0xffc40587fb0222 0x20943f4876f0dee 0x16e40c89ef04c6) (w 0x2f245298e010f85 0x21143fd84751086 0x1e41398bcb057e 0x8d423584cb00b6))) (q (q (w 0x9544f782630202 0x1f6017881904c2 0x1f645e482791739 0x279c5e54149846a) (w 0x78611a827302ea 0x1f0c4228a730c61 0x9d408b84a71796 0x1bdc203883d1016)) (q (w 0xda4096873d03c2 0x1f426a84a10292 0x8d41308255005e 0x20644f782630202) (w 0xbe44c880da805f 0x1eac0a280b305b2 0x20641ae8b7d0306 0x8e426c407d8e36))))) (q (q (q (q (w 0x2ce40c89ef0292 0x27bc26b805b09a9 0x8c0d5405b9032 0x1cf403e8bcb03ca) (w 0x210c02d84a1025a 0xdac5be83190f56 0x8d403c80b306d2 0x20644f782630202)) (q (w 0x16e12a802f0e36 0x1e65298acb0f85 0x211415f84a11581 0xc643d5884300f2) (w 0x9cc1b58b7d1796 0x95402d86f71792 0x27bc1318101046a 0x16e017871b1032))) (q (q (w 0x1d0c56080cf1249 0xc643d588431186 0x68411a836b16fa 0x34ac23589fe80f3) (w 0x210a03ec81909aa 0xafa059cac1090e 0x1e41af80b30942 0x16c017871b13de)) (q (w 0xdb43ec40799032 0x202a03cc05b00f2 0xf9442240b3894e 0xbc40c89ef00f2) (w 0x12041eb8b2280f3 0x34ac31386290742 0x1c6c3f484d709aa 0x20644f780b31032)))) (q (q (q (w 0x1e4163802f108a 0xdb455587d88167 0x1f2067cac11086 0x1e405980cf0942) (w 0xbc38d881913de 0xc1c526407980b6 0x34343d580c316fa 0x206411a836d0fb2)) (q (w 0x2f2c02d802f0e36 0x240415e402f80f2 0x27bc1318235005e 0x91c422405b9032) (w 0xce437b87c314a6 0x8bc136883d0fb2 0x16c12a826f04d6 0x27bc1318101005e))) (q (q (w 0x309a017c2351032 0xaac050405b82de 0x1f62d088ee80f3 0x3412881c701c1) (w 0xc8c1b340a19822 0xab462b40b382aa 0x30e6878da7038e 0x30c17d89b70c31)) (q (w 0x2332061c0e3038e 0x6ac68782ad00c2 0x64c02c877f1b4e 0x1c244388d0f038e) (w 0x230c02c877f0186 0x2302061c0590efe 0x7b40308bdb046e 0x1645f382af1186))))))) (q (q (q (q (q (q (w 0x1dfc0618d0f038e 0x11ac4d340c380b2 0x28a41c387cb08ce 0x1dfc0e380c309d6) (w 0x2142067c0bd00b2 0x327c13d87cd177e 0x18417d80bd019e 0x71c3d8841104a2)) (q (w 0x1643bf80c309d6 0x31bc2e78c12819f 0x8141988cd305f6 0x30c27581c7019e) (w 0x1dfc68780590efe 0x1643bf88cd00b2 0x230c15782c4819f 0x2a7448840e39a1e))) (q (q (w 0xa5c431832e825b 0x8443d881f31a1e 0x23340e380cf025a 0x30e02c80c30efe) (w 0x294a067cc630b55 0x2942096c26902ce 0x71c01141458686 0x5be5f2802e8293)) (q (w 0x60e25184a5115d 0xd020c9c16b0e21 0x30220f0c1570546 0x9ac18e8b550bd2) (w 0x8d61b6827904e2 0x142c1fc88b70831 0x153c274821304a6 0x15e45a18137049a)))) (q (q (q (w 0x8d43178631180e 0x8e613c836f04ee 0x92408089bb03b9 0xb6c14989a3066e) (w 0xc741b781570472 0x164008827904e2 0x8142e341dd86da 0x77602c823503ba)) (q (w 0xdb211ac22f06d9 0x8e60cf8633051e 0x5f2123c1dd0001 0x2e6c13e8239026e) (w 0xce41b781dd06da 0x24da0bec247046a 0x128430b846b09aa 0xa0c0f681dd003e))) (q (q (w 0x55c0be831d06da 0x8d626385ef06de 0x34fc038820f0dad 0x774008801f126e) (w 0xdb4141823980b2 0x5f411a8ac1063a 0x1be43788d1a846b 0x1c602c80710dae)) (q (w 0x1284123c4d508a5 0x16434b8297126a 0x55c62280591a4e 0x70a126c23506de) (w 0x109403841c39742 0x96e107879e80e3 0x93418e80710e0a 0x77400f81c302fa))))) (q (q (q (q (w 0x1c602c8011046a 0x1db40ec82db180d 0xfe42a981348387 0x4140e1836d0106) (w 0x10942a083ad063a 0xb8c0ee817d046a 0x8d421281790a82 0x18bc16d8696826b)) (q (w 0xce42a881cc82f3 0x5e452581dd00b2 0x8d418e81050386 0x4d403881dd02fa) (w 0x1640ab8d27084a 0x1c4144836c80e3 0x774000836f0472 0x4162e4802e80e3))) (q (q (w 0xba09ac41b08c9 0x9c46d540af815e 0x1cfc0af881a82f3 0x70e48f8b4282fb) (w 0xfec3c381210501 0xfe414880eb137e 0x15342a483bb0abe 0x13741c381d70ca6)) (q (w 0xfc0e18839187a 0xda416783330da2 0x71441884e906d6 0x94c4668255034e) (w 0x8f418f8827049e 0x33b401780590fb6 0x70c17387ac8387 0x1ff20e1c253034e)))) (q (q (q (w 0x1be20e2c1c301a6 0x187c0b087db04ee 0x9c01280f50e3a 0x55c0be89bf0da2) (w 0x334c16c87ad038a 0x94c127893b196a 0x28da07acb63066a 0x287c01780eb0242)) (q (w 0x1eb43fe880d19da 0x59c0e181c5017a 0x9b411b87db0df2 0x40419a80f510b2) (w 0xba075c339049e 0x222407b40f5965a 0x29146cd40f793d6 0x4861b28313062e))) (q (q (w 0x1f320b0c27317b5 0x1f2c395889f1866 0x8246ae41678f9e 0x18bc2c283aa82fb) (w 0x2efa0e1ccd10c62 0x2f6a0b0c96d02c2 0x55c0b0837309c2 0x2a2c5df41618566)) (q (w 0x5860b5816110b2 0x6e421b81e10dad 0x5940b481610002 0x1c220b0c2b302d6) (w 0x122436f41b98326 0x1ac271816b17b6 0x37a403541c5977e 0x1ae0b081c50bca)))))) (q (q (q (q (q (w 0xdcc4cb8277029d 0xd2a035c15700d6 0x1ac0f881851bb6 0x53e00081f080d7) (w 0x53c0c282190ed9 0x1ae0b0806b0002 0x40a7c54503e1 0x43e2a2810e82c3)) (q (w 0x80c02c8c9b049d 0x30c27388711a1a 0x9b45ed4185847a 0x139c4fc818504e6) (w 0x58411e816b0186 0x1645df8059021e 0x43c2818bbe830b 0x9b413987b4821f))) (q (q (w 0x1f744bb87d6838b 0x184c28a816b10f6 0x95413d81c50bca 0x55c0b0810f1ada) (w 0x178c2938bda839b 0x11ac23241d78bca 0x7662e086150836 0x27463384e703ae)) (q (w 0x13dc07684ee813b 0x255452389d303be 0x105453784cf099a 0x36d426d81d90b96) (w 0x1f5c2b08441174e 0x1f743d880d3013a 0x5ac43d87990e9e 0x1ac51285ff039a)))) (q (q (q (w 0x5840878d6d030a 0x9b4481406b82ae 0x4b43db409d84e6 0x25604a873a821f) (w 0x58601080910021 0x61625685690c45 0x73650985eb1315 0x76c14f82ff008d)) (q (w 0xa7c12282f0808f 0x230401741d783ee 0x76e272854a83b3 0xba0f0c2af005d) (w 0x179401742358566 0x9162f4802e8473 0xba126c5c1005d 0x139401742618b8a))) (q (q (w 0x9a6442802e84c7 0xba13ec5ad09d5 0x178401742818b7a 0xa3e2f3802e8513) (w 0x10ca155c42f005d 0xadc01742ad8b5a 0xace2f1802e855f 0xba15bc2b9005d)) (q (w 0x16b427442b99156 0xafe503802e857b 0xba161c9cf005d 0x2b7401742c58ec2) (w 0xb2e59e802e8593 0xba167cb5f005d 0x16b45eb42d596b2 0x37e06f802e85c7))))) (q (q (q (q (w 0xba173cc7f005d 0x26ac01742f5999a 0xc76676802e8603 0xba191ca9d005d) (w 0x35bc0174325941e 0xcce639802e8663 0xba1a0cae5005d 0x3544017434995be)) (q (w 0xd5e28f802e869b 0xba1adc85f005d 0xf74017437d93f2 0xe4e6df802e86ff) (w 0xba1cfcdaf005d 0x49c01742038406 0xe9e4c5802e824f 0x6aa1d6c5ad0781))) (q (q (w 0x2ac01741ab8b5a 0xebe36f802e8157 0xba1d8c8f7005d 0x252401743c191e6) (w 0xf7632f802e87af 0xba12fc25f005d 0x231c01743e59762 0x806100802e87df)) (q (w 0xba1fbcbe7005d 0x32c017425984b2 0xffe517802e8197 0xba204cca1005d) (w 0x16b420b440d895e 0x10562d685c28823 0xba20bc78b005d 0x88401744198a52)))) (q (q (q (w 0x109627d802e8443 0xba213c5df005d 0x2d5401743ab8756 0x44e089802e8857) (w 0x86a216c5db005d 0x16b41c6421b8b5a 0x10be2d685d0871b 0xba219c5ad0981)) (q (w 0x16b427640918122 0x38e071802e8873 0xba21dc78d005d 0x4fc01740f781ee) (w 0x70e0e1802e827f 0xba035c06b005d 0x734017416182c2 0xbe0ed802e839b))) (q (q (w 0xf4a0edcaaf0dc9 0x1a9440d4441913e 0xb544988338889f 0x11f61b4807e88a7) (w 0x11fe139826d001d 0x120e40084751019 0x51e5ad8129028d 0x33da243c5171911)) (q (w 0x128e251848b8806 0x128a0b8c1710325 0xd9c26c84d5067a 0x131426a44a386d6) (w 0xa143d044af8f72 0x12e60af8738850b 0x454022c0451465 0x13541cd81830c6e))))))))) (q (q (q (q (q (q (q (q (w 0x164c06680d109b2 0x130e03887ae8983 0x1e62263c15f0f41 0x13860ab896906de) (w 0x3e2263c4c70e4d 0x1e6222bc38308ae 0x131e2638969132e 0x1022271c29704c1)) (q (w 0x349c42844e584c6 0x13ae131809a89d3 0x1f143dc81a50181 0x1f1434684ae8183) (w 0x17ec227873e895f 0x81c127444f89ae 0x134e1fe84d289db 0x2277c533177d))) (q (q (w 0x14c41f744f7969e 0x142e23a84bc89f7 0x45c46b81d7003d 0x75e0f888010f72) (w 0x1c3c383842310d1 0x1c469381d702ca 0x7c402c84e1144a 0x28c08241d78942)) (q (w 0x116416e8d2f0176 0x2ee2e584e28147 0x41620f84430b65 0x2c3216ec3a309f9) (w 0x13040ae44598846 0x1e8c235879f0022 0x1e84270879b0e8e 0x22c02e818e89c7)))) (q (q (q (w 0x17613d8b4f1402 0xbaa27ecc651205 0x7dc1b081f316ca 0x26120fbc29f127a) (w 0x164c407880d061e 0x4e43d042eb8192 0x1436109827c8273 0x30a28ec26717a1)) (q (w 0x138452940c39456 0x206a28fc7990f5e 0x14346c745238b76 0x29bc118450d847e) (w 0x1f72118c6390636 0x1d7a292c52d12ae 0x21941fc45278dce 0x8462284648a53))) (q (q (w 0x2f406d8013012e 0x2f42297c0a90836 0x6743ad830110a2 0x3640cc81950336) (w 0x10c4156844b0a5e 0x1d7a180c0a9017a 0xc040b581f101b2 0x5602c80a9002a)) (q (w 0x44a040c08101fd 0x31740508a5f09ce 0x26cc040824f09da 0x3fa040c9b70002) (w 0x20447887790076 0x11341c08b47000e 0x405482ad0862 0xb7a040c015136e))))) (q (q (q (q (w 0x14fc625800f03c2 0xe04478877901c6 0xbcc273837e801f 0x94462e88c30143) (w 0x20430a800f0106 0x112c2268b4707f2 0x405482ad0862 0x94a007c015136e)) (q (w 0xf2402b88cd0142 0x544db8001001e 0x11a2007c0a9055a 0x200ac3870836) (w 0x12ca040c02119f6 0x5404040838c2a 0x2f42188381072e 0x3c054802901b6))) (q (q (w 0x106c234889a802b 0x3c0148015070e 0x211a007c0bd0152 0x14b43d8401582b6) (w 0x41c1e940818a4a 0x4a403482c309de 0x94c607822f0aaa 0x16fc1e580011826)) (q (w 0x9c00380dd017a 0x2fbc00780e10052 0x2a42188383055a 0x6dc30a895e80d3) (w 0xa4013816f07f2 0x41e42987da8143 0x294c3dc415b8532 0x18440ad87cf103a)))) (q (q (q (w 0x9e45df80a10b46 0x2f4609825304aa 0x106c0008c0f004e 0x2d1c1c080dd0022) (w 0x10c422580691266 0x2a407082ad17de 0x139c10040a1801e 0x168c030851102df)) (q (w 0x304c129891104ea 0x1c1e583f90002 0x1a40508029004e 0xab400780e101ba) (w 0x1a605484310706 0x2442050c02709ed 0x56a0b7c00702de 0x404e82c904ee))) (q (q (w 0x5546d8844082b7 0x56c3dc8801022e 0x14440b78c0f0252 0x9dc04e82c90a82) (w 0x2840008c130912 0xab41c0844d00d2 0xa45a38bef0862 0x4406e8007004e)) (q (w 0x2a420d80bd01c2 0x72c457400f801e 0x1f843ac88030f6e 0x348c1e684a7096a) (w 0x135c0aa84d9087a 0x1a618480b28053 0xf1c02886af0709 0x10c2028c8650a52)))))) (q (q (q (q (q (w 0x136c64f40a18706 0x10ac0f982490a92 0x9ac60f8d331026 0x206c40b825504e2) (w 0x29042e58b1e8153 0x5b435f804b0ca6 0x165c40d851b059e 0x204440e8917183e)) (q (w 0xb1c40984e7063e 0x34cc0388815102e 0x31541b6825504e2 0x2a2025c8bd047a) (w 0x9ac1388d3304b2 0x205c12a85970a2a 0x46c53f84688153 0x34c4dd804100de))) (q (q (w 0x1004054827d0022 0x255437685150746 0xdb412a82770b2e 0x1643d088110eba) (w 0x205440b836f02ae 0x22f448b881d0096 0x368c008404b83ba 0x1ee40ab80590f42)) (q (w 0x35fa025c36f0096 0x25341b383690886 0xfac1d5406f9482 0x39a054c357064a) (w 0x2ce1ea80e5074a 0x11a206ec4a106ad 0x127a072c7df01a6 0x39e3f0837906ee)))) (q (q (q (w 0x3961bc837501c9 0x2fd40998479193d 0x13ac1098393069a 0xb2c162412984c6) (w 0xddc4be83fe8267 0x1f84072879b06f2 0x9fc5f8825e82b7 0x71c131839f06fa)) (q (w 0x56c07387b282db 0xde41bd85b881cf 0x2f400140e781ce 0xc4a780e68007) (w 0x63a001c0e50f36 0x48a072c2c3056e 0x13c36a40e78156 0x15b42c9404f80a6))) (q (q (w 0x1543e040538b6e 0x83467a819082b7 0x353c0e8416f842e 0x5fc3dc418f90ce) (w 0x31144ee417f89aa 0x93c1048bd2836f 0xe120e5c39f005e 0x11cc01441dd8556)) (q (w 0x3194199421789b2 0xa2457084d4845f 0xd6c23588010493 0xda417f848a84b3) (w 0x26cc160879f1b72 0x1a6425882a30f9a 0x136426a87310806 0x74c1a9846b1392))))) (q (q (q (q (w 0x96440788030eb2 0xa9423242998006 0x1cc03a84d50547 0x3144bf840307fa) (w 0x4387843508ee 0x200c3ac8299003e 0x1ce40082590fde 0x1e7c47f85711a31)) (q (w 0x294c3db40758e1e 0x203c14d825505ea 0x1fbc0cf80750666 0x20241f887cd0a6e) (w 0x1d6000878500e6 0x7941c882b314c1 0x14dc2d58acd1462 0xa6632684d884b3))) (q (q (w 0x9641fd88010002 0x1cc40487ef00ea 0x96623b84d880eb 0xf9c4008dfd0531) (w 0x9d41ac85a707f6 0x1cc404853700ea 0x312443f40738fde 0x1c3a03ac80102ae)) (q (w 0x1ca0b1c7cd02c6 0xa0c33b407580ea 0x1d4000816306e6 0xd2a039c07302ae) (w 0x7c40ab83730506 0x185c0f6846280eb 0x58e03a819f0572 0x151c13980350119)))) (q (q (q (w 0x1234046c00102ae 0x1bb203ac07502c6 0xebc1da41639256 0x1a644204299903a) (w 0xab626c89d109aa 0x274c07684ab0d15 0x245c4f2818514de 0x207440b88150f42)) (q (w 0x1fc156875d1022 0x1ee2076c00308fa 0xc8c05e82ad10a2 0x139c0b080ed08aa) (w 0x95403a807303a6 0x172c30b846b03ca 0x1e82160c1ed0c26 0x4423582ad13a6))) (q (q (w 0x242c14083871a1e 0x185c30982c1186a 0x9d4138827303da 0x3b2160c07500e6) (w 0x172c156807f02c6 0x58430b861308d6 0x1cc0e98c6509ce 0x343403a8dab18ce)) (q (w 0xf8c044407f8582 0x123443289db155a 0x319430b8089891e 0x46d580350912) (w 0xab42358352806b 0x319c01a807f0096 0x1d4039822f0582 0x4b43dc40358002))))))) (q (q (q (q (q (q (w 0x1f3c376881d102e 0xdb4076c2ad00ff 0x6f423580890536 0x353c30b833303ce) (w 0x1cc0cf8c6504a2 0x401a839f00ea 0x11ac6a780ec8113 0x9cc0f683dd0c2e)) (q (w 0xe7c044827504e2 0x1d40398001006a 0x2f417d8d26806b 0x31ac15689368113) (w 0x1cc1b681ed0506 0x4b601a83f100ea 0x4b401bc289006d 0x338400f412d806a))) (q (q (w 0xb2c1f2412d825a 0x6f601a803682c7 0x2742117c46b0271 0xa0e039807508d6) (w 0xbb409282971305 0x1f3c38883070192 0x6f4096822f0506 0x440398075006a)) (q (w 0x2074107871e845f 0xd40398011045e 0x83c039422f837a 0x1ffc01a871f103a) (w 0x27441144283837a 0x28ac24988e90583 0x6ec309801f0566 0x36c22a82fb03d2)))) (q (q (q (w 0x4b403a82af056e 0x1cc141846b037a 0x36e1178013006a 0x29451583370581) (w 0x6ec0ff801f0536 0xbdc17c81e903ca 0x1cc0cf801301b6 0x11ac0de812d00ea)) (q (w 0xd463e822f0506 0x7c1608a2a814b 0x8a4529863c81b7 0x28ac06d831b04ba) (w 0x6bc3e340db803e 0xc8c0108d0d01b6 0x2b3430b82b903da 0xd403a8073033e))) (q (q (w 0x36e05281bd025a 0x1f7441487770945 0x21041a883070006 0x1c7c3ee87af0f8e) (w 0xc1c55c41af903a 0x1c443d087cf0f72 0x7fe0d789d10377 0x18f423b878f0e11)) (q (w 0x6bc0ff81bb0022 0x6be30a85cb159a 0x18a0ddc4210021 0x135433889e5030a) (w 0x1c4c37f87090e32 0x18542e581d30376 0x2b3400184a70022 0xd409680a501b6))))) (q (q (q (q (w 0x616039828300ea 0x84c15c893f0c2d 0x101414c41bb833e 0x6ec40a8a4106d6) (w 0x2b3440b8873003e 0x1c443d087cf060e 0x36c0d78283030a 0x6f405286150b96)) (q (w 0x1cc03a8035025a 0x5424a87dc806b 0x4e41848841103a 0x4423a83a913a2) (w 0xf5c3f1836a80eb 0x22b440b8813109e 0xd403a87a10f9e 0x15841d08b2880eb))) (q (q (w 0x20e441f870313a2 0x209c423881b0a46 0xc01a8d4f00ea 0x1bd40b9892080eb) (w 0x29641f87d70f52 0x13242ab89550029 0x134a06dc173080e 0x2abc2b080e908ea)) (q (w 0x1be469186ef0db6 0xc06d86f30df6 0x1b94203844481b7 0x36c3ed87cd0fba) (w 0x353c12f40db87b2 0x55202fc20100be 0x2922074c003191e 0x11cc0208111003a)))) (q (q (q (w 0x108c2c9815508d2 0x2c942be412d8006 0x22441d584e70766 0xd5c204833306b6) (w 0x9141d341738512 0x24043db4185839a 0x6be1b58ab904aa 0x172c2b284b50c45)) (q (w 0xc1417f86150446 0x87c407806b035e 0x8dc0ec41af900e 0x2b1a0ddc1cb0412) (w 0xd5c14484091122 0x6ee0dd81af07de 0x6bc2738afb07c9 0xa0430a41af8f9a))) (q (q (w 0xc942038029066a 0x9bc37585591012 0x82462d826d046e 0x356c19081bb035e) (w 0x1e7c3e6887f00e6 0x1ce27e86168053 0x11b400082c90051 0xa6235801108e6)) (q (w 0xff453784f3164d 0xd407b831b0ac2 0x310c62283fb0742 0x135426b846b0c72) (w 0x129c02c80c302e2 0x51438440f78006 0x2440b0863d08ee 0x3114235805909ce)))))) (q (q (q (q (q (w 0x5141a4863c8123 0xb2401a825f094e 0x1f2a0b0cc4508d6 0x164048816103d6) (w 0x7a40114091894e 0x34a46c641718c2e 0x26ec0808b42835f 0x6f64dd87f88377)) (q (w 0x72e61e82e908d1 0x26004811f08a5 0xbe20e6c3431bdd 0x23820ecc0d7056e) (w 0x219435741e98942 0x6ca0f5c17500ca 0x6ce02c87d703b2 0x1f5c37a8b210e75))) (q (q (w 0x6f40b5816902be 0x6ce0d987a9102e 0x6f63d4867d0fad 0x1ab20ecc0030c89) (w 0xc34441ff8006 0x8a600188ae8447 0x18da117c0030d15 0xc31d425d8006)) (q (w 0xa6600185d88507 0x362214dc00316e9 0xc0d642b98006 0x476001811c835b) (w 0xa7208cc0030231 0xc00b429d8006 0x18e0018062802f 0x1da01cc0030071)))) (q (q (q (w 0xc24540778006 0x4be001812e8583 0x902002c0030009 0xc0c142418006) (w 0x48600181208307 0x2ca162c0030981 0x5ac3eb40038006 0x183405d82ec8167)) (q (w 0xae01583f88177 0x82167c31f0041 0x16406142df8e92 0xba627c84e68187) (w 0x76201cc15f0071 0x1b8a0afc019019a 0x145435342f3880e 0x2d1a0d7c617035e))) (q (q (w 0xafe16482bf13be 0x85413f88cd0579 0xbb42d8846485eb 0x75618780c903aa) (w 0x741cd83d50549 0x26ec12c84d50082 0x596064846502ca 0x9661848b170c19)) (q (w 0xa52152c27d0a25 0xc0610a8347137a 0x1f72183c25d0c7d 0x1544316432382d6) (w 0xcb41b082ee864b 0xd5412083688667 0xd1e51c87a88483 0x135c6dc812f06d1))))) (q (q (q (q (w 0xefc0ec412f89aa 0x127400c8429045e 0x4240aa849b0d8a 0x5f65fb817c8213) (w 0x1ec21a4c1710cc5 0x2efa1a6c7cd022e 0x2a135c26d04d6 0x1b9c0e284890652)) (q (w 0x40ab889f177e 0xdc413b8502838b 0x2543a0427782ae 0xd6636e8812812b) (w 0x21a191c3231039 0x89c3144361812e 0x16542cb8197099e 0x175c54d82990446))) (q (q (w 0x2fc30e85948533 0xc0c30482990806 0x2fe23a860f061a 0x144214ccb2110d9) (w 0x1bca0f2c1e503da 0x5a625c829902d2 0x5a44cb88870e71 0x201c02c87a70fee)) (q (w 0x119c1cd84d882d3 0xa6625a82b900c6 0x274a15cc01d03b1 0x4440aa416582ca) (w 0x6c00e8c3c861b 0x55c1b781b88037 0x28dc52d863c86d3 0x132c38788e11286)))) (q (q (q (w 0xdc6388870d09a2 0x75c1b9c4d70e21 0x311414483710942 0x22840dc41d78b96) (w 0x2a7c2ca437582ae 0x157c2d984dd0b32 0x2adc35d8c510c66 0x108c1b984a50446)) (q (w 0x11b43898c430e1e 0xdc4386871108e6 0xdd42e58c450512 0x75e388835103ae) (w 0xc6c23583e91889 0x75e388835103ae 0x250c3ba829f0e0d 0xd24382870f0e1a))) (q (q (w 0xae218dc46b188a 0xc340aa84690082 0x129426680631a4e 0x1c4c38784230636) (w 0xd2438687110dfe 0x75c380846b188a 0x31142e582890bde 0x3114493871106a2)) (q (w 0x4b400d83c283af 0x1bfc08881d902a6 0x12438787110e1a 0xf3c03182290d26) (w 0x1c4c02c81b90e06 0x108c4c3847308da 0x1c3c38884a7146e 0x18f2024c70d03ae)))))))) (q (q (q (q (q (q (w 0x349c08b805314b2 0x311451b81010092 0x108c0eb8711094e 0x19e2024c70f0e1a) (w 0x3dc048403d807a 0x24602c870902c2 0x83411880e9030d 0x16a400f89fd05e2)) (q (w 0x2b545fc82970672 0x97c10f8337180a 0x1c0c08083fb1c02 0x2443828d2702aa) (w 0x1bfc23585f50c7a 0x1c3c253861b0e1a 0x12401a81d70e22 0x1852024c369188a))) (q (q (w 0x90432140919ac6 0x84048801081d3 0x2a6416f857a8123 0x24a42fc40f78042) (w 0x446010801105be 0x44432184a90211 0x121400980f70c72 0x1fcc3aa80110902)) (q (w 0x11dc04887570fde 0xd442358c450092 0x40416f80e88123 0x1d54010803d066e) (w 0x4402c87cb0fe6 0x4404880130c36 0x5c40248477188a 0x11ac23b80110042)))) (q (q (q (w 0x12201ec049188a 0xf43f888010ea6 0x40410585f88123 0x1246228013117e) (w 0x1ee43f880590f9e 0x2f0a074c03d0122 0x1ee414b80f790aa 0x2004048842300a6)) (q (w 0x3a43d080c9188a 0x3a601e87f10092 0xa5c0b880f70f41 0x200404889430f72) (w 0x18542e5803d0fe2 0x53c2358c4501d2 0x190c1aa840c807b 0x1643e580130762))) (q (q (w 0x4415783370202 0x31141ad83510042 0x12423b87ef08d6 0xf40544091807a) (w 0x12b411740a9988a 0xc5418881450c8e 0x2a440e834306ce 0xb243e78d33043e)) (q (w 0x20443ae846b00b2 0x1243f8847108f6 0x311401e80351002 0x1ee414280910f72) (w 0x2a604888010092 0x16415789830f9d 0xf404887f10092 0x11ac16440e98152))))) (q (q (q (q (w 0x6b418581fa81ef 0x2fe414b801f05da 0x2f0c1868101066e 0x1fc406488110eba) (w 0x3dc6998109843e 0xd405480e90f42 0xf40248c451002 0x86469940498122)) (q (w 0x7c421b82c9113a 0xf4048804902ae 0x185201ecc4508d6 0xf540ff40498526) (w 0xe6c0db85cd02b2 0x167c40687b7083e 0x119c1938439196e 0xe3401e859308ca))) (q (q (w 0x8402c80c50042 0x349c0ea80668123 0xf40488067885e 0x164c40640918042) (w 0x138406481d50153 0x8404881f100b2 0x35c43ff4091807a 0x1f2c4e884d50632)) (q (w 0x3a63fe87f10fde 0xc644bf8041002d 0x164c1938759101a 0x16407480c5007a) (w 0x4207bc38d007a 0x19e01e80f700ce 0x16403882eb09c1 0x2440338a2503e2)))) (q (q (q (w 0x2b442ad4067807a 0xfcc20981e51176 0x1e42b98a2307ea 0xaf41f988988123) (w 0x2462b980911446 0x3a602c803d01d1 0x20343e68319002d 0x83c02087591006)) (q (w 0x16401e80c502aa 0xabc4c1401781d2 0x126c063811881d3 0x177420e844308ca) (w 0x1ee2063c2d70686 0x65c36780c701d2 0x77c11382d70c8e 0x183c306836b06ce))) (q (q (w 0x1d74033803d1002 0x206c18c87f11022 0x7c402c80170f9e 0x15cc0f1401780b2) (w 0x3a6131805e818f 0x3de3ac880302c9 0x4208cc4c30f31 0x1e7a0a2c017041e)) (q (w 0x5143ac880302ca 0x51600b8011007a 0x32405dc1350175 0x51440d87a1061e) (w 0x5c0088067007a 0xf42c9870c802f 0x28840aa4067802e 0x1c1c110870510ba)))))) (q (q (q (q (q (w 0x8ac37e806710a2 0x1c7a033c0170e1e 0x360c6ac40c993a2 0xe6400f8719035a) (w 0x2adc22483ad0356 0x1c1c08b849b0942 0x1c3421186ff0e26 0x5bc0d4401f802e)) (q (w 0x25c15a8d110be2 0x22417c801f05c6 0x2f438e83170626 0x349c00b870d019a) (w 0x183425f82e4803f 0x288c6f2840b0dfa 0x1c6404885730e0e 0xf4211801f092a))) (q (q (w 0x5c384870d0e3a 0x10c14d8188803f 0xcac197835f067e 0xa5c1578707022e) (w 0xc4c04482f9034e 0x1c7437f8713062e 0x3440668d27017a 0xf7a044c0170e1a)) (q (w 0x1c642b98a23081e 0xf400f8089092a 0x5c38485430e3a 0x1c440c980670192) (w 0x5c3878709007a 0x19e12c8464803f 0x1c1c02c84e90e1d 0x22600b801f00e2)))) (q (q (q (w 0x22421b8b210695 0x349c2c9401f803e 0x226387870d007a 0x1c44387836913a1) (w 0x5c01e801f0e3e 0x2461628664803f 0xf438881930e1e 0x1c2438686ff0e26)) (q (w 0x9720a2c017026b 0xa9c31f832f03fa 0x37bc06680d1067e 0x884383811710a2) (w 0xc5c18984a90dfa 0x24e426a83090262 0x1c7437f8713007a 0x1c440a287170e1a))) (q (q (w 0x7c38787090326 0xf4489401f802e 0x1c4400b801f0e3e 0x7e00b81b9002e) (w 0x7c02c80170111 0x47424b82468113 0x45400e83031776 0x21440aa89d30176)) (q (w 0x1c14386871d007a 0x1646938089002e 0x151400b870f003e 0x3c41a44017803e) (w 0x1cbc16f85f90222 0x4c25084a91582 0x5c01e87ef09aa 0x7e3f880210022))))) (q (q (q (w 0x1ffc01e89d10fe1 0xa8a00fc01f0fde 0xe6c00e804107aa 0x2004233815509aa) (w 0x164c3ac88030872 0xf400f80c50113 0x4c1d8872e803f 0x5c3f787f10456)) (q (w 0xabc43e80210022 0x3c600f80110042 0x5fa088c2b30815 0xa241ab83310942) (w 0x20040ec8298823b 0xf3424b87591006 0x119404c804102fe 0x266233801d02aa))) (w 0x119420d811d07fe 0x5c01e81550202 0x47600f80f1018a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,1115163859590176713656726126375146872920686598),(2,143617366974359995321851920390),(4,842269348123009138),(5,98967590600839),(7,1728663),(8,1491030),(9,16711606407),(10,138555109113945),(11,2031768),(13,63229100089351),(15,83570601492505),(16,1523798),(17,136901748514982),(20,616552174718764835352087314521),(21,114362766647431),(22,12282028065),(23,1121525515335147634),(26,16711491698),(27,139104932266098),(28,3689785713937504026653),(30,1245273),(34,517963990765355019),(35,19109802622433807865576990167013924910),(36,9187537013379595411631),(37,128655813894240),(38,8117405149934226931858),(39,6309493622472736645259),(40,7822311287950268309643),(41,75259875432023019672190998),(42,1080966727188471920),(44,1581239),(45,436899197003243549),(46,596749969535254341279116574865),(47,1058470169796796530),(48,98967926169768),(49,15052993577442018517068),(51,36574249190844086058672150),(52,4464404832252774842390),(53,9298280538107340922913),(55,20771621605576233774097302412956287008),(56,16980123835),(57,1121515066552082604),(58,343044507361609152986235972086055194812448),(59,1697253587065287819270),(60,139104396075184),(61,401447),(62,1135037412252459180),(63,9298239982625782628448),(64,1135012671697158205),(65,1098997069220085793),(66,824257699600760999),(67,1053944579668435079),(68,517962341497962518),(70,116559575195681),(71,37783101264017565820608544),(72,284756435760206055206260326432),(74,9298276037809067155484),(75,12550856839),(76,9297996731064655282198),(77,9298240006267967332527),(78,98967926202513),(80,14161649810),(81,1103506163989913714),(82,614090802119094952709451423792),(83,129758144094347),(84,9150125555743046950934),(85,124255217016946),(87,9003029023752843591794),(89,1080969471202172961),(91,1035930730847658123),(92,8892172917275381571719),(93,36574212297355938035589142),(95,20771641885507237005834917158242762785),(96,74960485203600907333984314),(97,15503646784),(99,76473708761182573486801071),(100,76167934882819243250024472),(101,1098999817664110706),(103,1085481871218172073),(106,1080969475833340048),(109,2810231494006657636805016690784346053728927784),(110,139104931954781),(111,134152969150578),(113,1085494516071653490),(114,68312167945452498931728498),(115,1017899288095703154),(116,1058472918575865970),(117,1116995523670524024),(118,623994322433396009305744539680),(119,102815746940960),(120,83568655335449),(121,100615112966278),(122,842266599142613106),(123,3579073722650466902041),(124,8154379702874804502676),(129,58829979664395),(130,517967839459205205),(131,9150449853951027978262),(132,463041866342673149527480074265),(133,517972787932512298),(134,16617195864489124568339110882378334214),(135,6862751807501821812753),(136,1121531013564604530),(137,1017914133247574130),(140,842273194198433846),(141,2332724718724998253256490438705158),(142,100615514751001),(144,2535600816101219646432500714438690),(146,837769596450373664),(147,1139542662825025650),(148,8855495628299160641650),(149,1035952721415782575),(150,284757040223115861967535079446),(151,2028481148540480604268780306276378),(153,134155586969714),(154,105563317755928),(156,9297978718315480530976),(158,8154397715624180719752),(159,100617461874802),(161,136903694917813),(163,8117405149934361084042),(164,1121523313359118511),(166,7084391983756851855393),(168,76169189261416255499747360),(173,1080964527627829306),(174,819718360006320198),(175,1842020078632230922),(177,1139547610090774642),(179,12886179904),(180,1053948425945301089),(182,75264303281159090401042546),(184,1121515067021910185),(185,1139547610358849650),(187,134155183554656),(188,127006546452649),(190,1080993118353219757),(191,837720114131632150),(193,14315123814493904920648),(194,9150643533480057020530),(195,1819518574713471015),(198,7718191139),(199,8671005645374336917638),(200,94018043199622),(202,124804368777350),(204,92918531571846),(205,95117554827398),(206,99515601338502),(210,9150449853955188408377),(213,837770147750289523),(215,616559428421391601848783036519),(216,131953878499355),(217,1080944732324888602),(220,105563317084184),(221,8670811983986913894432),(222,72542633546318766293049370),(224,132507057381549),(225,76473745668177118385995890),(226,58035080858499752422809633),(229,284758551601733291993645637683),(230,6752071316669204791322),(231,8523220016999332012064),(232,1035927981128999046),(236,1841990940500246534),(237,9150449851753615007760),(238,950371684984184946),(240,100617462112370),(242,127006882013353),(244,8153897779777094770720),(245,7822324805896244502673),(247,134700644655253),(248,12886147105),(250,65288156192370657376477319),(251,52894747652043394653626394),(252,4243192539750297198647),(256,124257364779122),(257,1017914133046304882),(263,53332421566489),(267,623978000163542929032113029142),(269,8634112118189758013490),(270,1053944578930204810),(273,1824012830304206920),(274,1053956675504488586),(276,1747451636638908488),(278,1117025212095135911),(282,102816485367922),(284,136905640812658),(285,1139547611097555148),(287,127005338452103),(289,842259452384034912),(290,139104664068210),(292,9335173960282921435168),(293,1080983221607956624),(294,134155586912370),(299,1135035756072149085),(301,819708464334290969),(302,1751918947952836614),(303,98967590600818),(304,134154512908402),(305,129208120270962),(306,544971291791458321),(307,132506654728361),(308,842271545871089778),(309,97318524526625),(315,869290945618386977),(318,15705333875),(319,129207784300683),(320,134705409581170),(321,1769933346462318598),(323,1121515062189375570),(324,139104933027954),(325,824242854582894678),(326,69823804402924402805981206),(327,139104664330354),(328,102816619577490),(329,1103511113872875695),(334,2515318406800869481699318296150048),(338,1053969319686619251),(340,128107668996248),(341,117112149532786),(342,76171181721448697354190880),(345,136905641074802),(347,100617327632498),(349,1067482318263337131),(350,15436898419),(351,136901480063090),(352,2292159902540046377447467346436130),(353,124259109585010),(356,136903694655602),(357,124259378307186),(359,704571),(360,1058448728716075162),(362,102814673166450),(366,463924643528056905),(371,9298276030114096889970),(372,8892366596250828931247),(377,6862837375895211745338),(378,1058446529491198067),(384,39881606739990145171234597069579829387),(387,247603725516224686323537100806),(390,50029926727699),(398,102816619511922),(400,98967590600794),(401,138551351017505),(402,9335151508813963296939),(403,864754356279836694),(404,53199119357155449502834823),(409,160950038792269771702549037078),(413,842272097908883612),(416,1121511768487010418),(418,100617260572810),(419,8855274924974552252467),(422,105565599039515),(423,4464634545523806445655),(425,136903694606505),(427,139104932823154),(428,126456722931745),(429,139104932790386),(432,128655142805639),(433,74960116133564713265717280),(436,10200817688),(454,942181),(455,1468229558448218118),(468,9298023757610289201184),(471,842269348122902642),(475,139101979648157),(476,1053968764360220768),(480,842269348861263986),(486,138550948364315),(488,1053944579131547814),(489,102265050628118),(491,36574212369422328770519078),(493,508960089374588960),(502,436899197472923677),(507,1058473471284396146),(516,134155587002482),(517,16174973137),(520,8634112117639264075814),(522,8855491124144945102898),(523,139102986346610),(524,1098981125563580530),(530,842273747377660018),(531,139102516387954),(534,1058472916428152946),(537,1103484175300837491),(541,139104060088434),(544,105565599793174),(548,1139531664017686696),(551,9150287675433960472608),(552,1135043461982658740),(555,995412626375909526),(556,98531697509146426612572232),(567,4280162589091381600311),(572,98967590600871),(575,810745251450986635),(577,136345482371159),(579,4464630041924447559718),(580,96218610016391),(586,36574175444400737622622240),(599,1116994972638724128),(601,136352327729185),(603,1085462628690796689),(605,1139544862251368625),(606,544997684231733304),(610,102265051127866),(611,100065826226209),(612,508960090112655377),(623,194620672491619),(624,12214255649),(625,119309226369078),(626,1099007517198622834),(627,15705358563),(630,96768768712843),(631,1179681),(632,1121523316043743399),(635,132502292471953),(637,9335174024612338540658),(638,128105185665196),(644,100617461899411),(645,4464621029226963460152),(646,1040434330004938867),(647,475423382503541968087664427144),(652,128104312660038),(654,72846303865311960071766074),(655,9298023804337587142704),(656,1053967119187042473),(657,138555109081181),(659,864771402066083873),(668,824258249356419210),(669,1035927976699158551),(674,1581089),(686,614090803521092522910729764896),(691,12483526683),(695,136904701657289),(696,864774697379110967),(703,102266795638811),(705,102815948316811),(707,102815746982023),(708,623996742093032377854448730280),(709,9298240006267967209642),(713,517963990832963606),(733,1135043453593067613),(745,11744452651),(761,8634112156672665083962),(762,4612122917624860860448),(763,8634112154473641828406),(765,544988887064903712),(799,14315123789751604543522),(800,2312442300355490579888528234397714),(812,3187043),(813,3187015),(814,102816082608267),(818,517963990832963654),(819,702640713217318928),(822,129204361732262),(823,130304208887976),(829,788221198617477152),(843,102816282837014),(844,9297807593624872656977),(847,136351924822074),(851,752164366870970471),(856,1035926881885814886),(866,436899196801646618),(868,13556654151),(872,1116972981198831736),(873,129204361732241),(878,1035933474257379361),(897,563003285842821152),(914,50780788071051228687237254),(929,139104932790453),(941,80273610948698),(943,80273610948704),(948,4243233078744281964594),(956,132503433502889),(970,119302850756663),(1063,1117019159009239136),(1064,50031738748950),(1067,102261024579611),(1068,106115422871725),(1069,544999334170386520),(1074,14228791441),(1075,129205167055014),(1076,50583642456123),(1078,1053947873035296801),(1079,100617059221639),(1080,100617059246215),(1082,1080949679992873053),(1083,409875398806396960),(1084,3579078225698862096439),(1085,128655746220065),(1095,132506923163821),(1098,1085494516071653521),(1099,12885639201),(1100,1139543212648317130),(1101,80273610948694),(1103,12886179873),(1105,100065961238662),(1108,136351656386614),(1110,1116998272918749241),(1116,1058448728581857446),(1118,16174817455),(1121,127005875372207),(1122,9298280537558256320614),(1126,127005875364010),(1127,1035891143059628115),(1135,102816149790859),(1136,3579082731498989117472),(1139,102816619372691),(1142,16912711773),(1143,1135039063399211180),(1148,105565598990369),(1153,98967791960232),(1160,1053944579131490442),(1165,136905372786904),(1171,16712106073),(1172,842272097640358027),(1174,129205167063215),(1176,842269349062525062),(1184,1139472834373484592),(1190,563012083009683516),(1191,12282150963),(1193,132506655146185),(1200,132506990280849),(1210,11812552857),(1212,842273747377684630),(1215,47830903504921),(1223,1058470169796796572),(1227,12953297049),(1228,50583642390587),(1231,8523206506205483950226),(1232,8892375597952793968813),(1233,134702725243050),(1235,1121515066753458342),(1241,100617059377297),(1245,47832447057946),(1247,102816082534539),(1256,563003285842886688),(1259,16711876725),(1261,1035942277062131846),(1274,136904701575337),(1281,1121530463741853863),(1285,13960298567),(1286,16711065705),(1294,127005875183751),(1297,8892393607393635139616),(1298,704545),(1305,517963990765748250),(1306,1085496714893582504),(1307,517964540790104090),(1309,10133700634),(1310,134697892724818),(1311,517946396431925270),(1321,562985691509030944),(1322,517946396499173398),(1330,139103053611165),(1333,127005875314838),(1335,563013732679901276),(1346,5755816546595225657376),(1347,58830449516621),(1349,102816082665617),(1350,16644776141),(1357,563012082808397901),(1363,132506923581645),(1366,136903761952921),(1369,119303521927200),(1370,136905372664009),(1380,842273746773524627),(1382,136905372663977),(1399,6752310034939394064471),(1432,139104396075228),(1436,819754099772031030),(1440,132502896590993),(1441,129205167055002),(1443,14564352146),(1444,8671010157221442347178),(1445,1035927981598785670),(1446,3911052058432072990726),(1448,1044962122311000233),(1457,12550750355),(1462,9150670557827942441133),(1464,98416425255046),(1465,74962255690162136645107729),(1468,127005875363990),(1469,96217066455174),(1474,1135039063399309484),(1482,391848905467682848),(1501,48384350765111),(1503,12886081569),(1504,1139547608345649309),(1512,837768498281513018),(1513,810744701695393960),(1518,1103484724587069579),(1529,9335169526511208620205),(1532,102816082665626),(1535,9297978721614351261750),(1536,138548934877277),(1538,102816216883354),(1541,96768768680071),(1542,1058470170803527855),(1543,1058448728514551943),(1544,127005405601927),(1548,1085496717980590253),(1556,139104597450987),(1560,4612194984015662809105),(1566,517972787932479526),(1568,1117024664621293736),(1573,132506721837229),(1578,12953444525),(1581,129204428857517),(1582,129204428857483),(1594,1121531011081502901),(1601,508960090045882400),(1604,517972787999858726),(1605,508960090381090833),(1614,9187577558970112794774),(1615,9150666051479267508390),(1620,136905574195431),(1622,1121523862846480534),(1626,1116991675178483832),(1627,63228361768982),(1630,132503701938349),(1631,85772310077578),(1634,139104395952301),(1635,522480785270988887),(1649,111612980969628),(1657,842273747176325270),(1665,114362766925959),(1671,127005875388591),(1674,544988887400505376),(1679,100617059377302),(1680,102816082665619),(1683,12215058455),(1689,98967590600800),(1702,47832514355238),(1703,129205167055017),(1709,12214550551),(1716,76170148775871153234411665),(1718,106114617442449),(1734,837770148085809267),(1735,127008761045127),(1736,102816485163155),(1744,837769592692203552),(1766,8633913992244163068039),(1767,4612194978517701885969),(1769,1139543208688459933),(1778,436899197137412125),(1783,824191721117319194),(1787,6751801097391215714330),(1788,55314112063901584438067226),(1789,136904768585881),(1790,1121528812057993369),(1792,1121515067021893786),(1793,1121499123699884059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x264098c4a1082d 0xaa4309414582fe 0x25fc0808e01088e 0x31401e81450682) (w 0x7c0a7c0170472 0x37404c415981e2 0x4243d0416182fe 0x15c400141099002)) (q (w 0x136412d87591006 0x74084820f09aa 0x4740aa804108ce 0xd40ac825f02c2) (w 0x5c00f80f1018a 0x164c3db4003807a 0x19ec0d382ee803f 0x9bc13680ec818b))) (q (q (w 0x216042802281db 0xcd2078cd4f1205 0x476102865d04d2 0xe6c22c865b0305) (w 0x56626a84d90cca 0x222001c1f10005 0x1646938011007a 0x1c4124812482cb)) (q (w 0x5c0b28059007a 0x96c10780f682df 0xc02c8011007a 0x53c084825e81ef) (w 0x5c01a80f7024a 0xc0b280590022 0x55c1b7800281ef 0x40c12e400381ee)))) (q (q (q (w 0x4d2084c18301ef 0x32400b80370006 0x1c3c0dc8711007a 0x5bc38f40178006) (w 0x5c388803d13a2 0xc1b480030e1e 0x5e47380f28007 0x71c01bc0030cba)) (q (w 0x44010803d812e 0x197450e8016812f 0x40e388510d3e 0x2f45bc40178006) (w 0x5e0018001002e 0x9f4141818b0519 0x741c78b430d1e 0x104080869f073a))) (q (q (w 0x26ec43b8469061a 0x400b88a901a6 0x120c21184f50006 0x5e0018001012e) (w 0x1e844568b950f9d 0xc5bc8000803b 0x1e7c0ac801c8193 0x2f4064838d01a6)) (q (w 0xc00080970112 0xf4a00bc01709ea 0x32a414a82d9009e 0x6ac6c68253040e) (w 0x2f406b8b710866 0x2de468788c30046 0xc00081c7143a 0x2fe4481404f802e))))) (q (q (q (q (w 0x108c3db40979c02 0x137c2da85b3053e 0x172c54d82290cb2 0xf3430b86150a2a) (w 0x1562064c38d0e86 0x94c127823709e2 0x15fc06489030412 0x150c5a1891b0362)) (q (w 0x55408089f509ea 0x132c2ca40f38022 0x158428a85cb0c46 0x3241e686170c2a) (w 0x11cc236846b0e86 0xa7c09687b68193 0xf440d382f10316 0x15fc0d880c91206))) (q (q (w 0x3ca064c01102aa 0x11ac008846d08e6 0x49642b880081e7 0x494079891b0191) (w 0x40aa8101012e 0x11ac4fa804f09ea 0x28ca00bc003002e 0x54c079c6c5169a)) (q (w 0x1d1c06880cd0a86 0xef424c413581a6 0x9740318183029f 0x4d43d3810303b2) (w 0x356c3a387a108e6 0x117406980cd01a2 0x13c008838d002e 0x356c0ac87a0802f)))) (q (q (q (w 0x5c1c6808901a6 0x5e27a804f0022 0x11e52a835f008d 0x5ac5dd80c30f31) (w 0x14e2027ca2508ea 0x327c030827d05ea 0x225446689b304a2 0xa92030c003038e)) (q (w 0x1a7c0d3838710ce 0x2eec6a68a5508d2 0x18426388ad01a6 0xc00084b3009e) (w 0x289444b8423177e 0x494197404f802e 0x8c0f9829711f2 0x71c4668d0f02d6))) (q (q (w 0x8e00180010186 0x23e404b850d0299 0x14c235829f13ea 0x8c26380d31776) (w 0xc000889f009e 0x5c51288970846 0x13340a78062802f 0x13e04e82508047)) (q (w 0xc010828b12f1 0x1e5c069801e80c3 0x1a5a00fc0110d3e 0x8144988cb50562) (w 0x22a423a80d301d6 0x30e00880030002 0x34c19380670151 0x11c5294067859e)))))) (q (q (q (q (q (w 0x2a608f8d90808f 0x25845a0822d0575 0x413d841309ee 0x184008411f8006) (w 0x28d406b8d1e80c3 0x4d6001853916f6 0xc29c877917a5 0x53e0698a3e829b)) (q (w 0x37ec30a853518e9 0xc6fe8aad17a2 0x21c413f813482a7 0xc0008017057a) (w 0x1e7c1848a22826b 0x3044cc87cd101a 0x2cc42508c290b96 0x22641dd83f30476))) (q (q (w 0x30640308aa70ae6 0x400b82bd04fe 0x22a2060c1350006 0x2ffc24d416590ee) (w 0x108c0b2811700ce 0x120c033879e82df 0x3064030801f02de 0x400b82bd04fe)) (q (w 0x19e06081350006 0x1ebc14f80d300a5 0x129c43440538846 0x14e211805302df) (w 0xaf413f8c1900c2 0x5fe0018001002e 0x5fc1c281430641 0x54c6fe8aad156a)))) (q (q (q (w 0x306455380c100ce 0xc0008017057a 0x30640308da1026a 0x400b82bd04fe) (w 0x138a033c1350006 0x9405a80fb0376 0x63c4338587181e 0x4d4033821301e2)) (q (w 0x413f8c1900c2 0x19e00b82bd0006 0x14e407881ab1205 0x3ca060c27f0006) (w 0x34c06680d10e8e 0x3ce0b281170b26 0x20243cf83090929 0x3cc3e68483101a))) (q (q (w 0x9fc0308543003e 0xaf4033817d0182 0x3ce0018001002e 0x97403b81831915) (w 0xc341ce838b022a 0x34c234808902aa 0x1ef43dd874b0f2e 0xc000823d0f82)) (q (w 0x1d0c03940778846 0x5f403080c100a6 0x5c15e827f00ce 0x164a029c0030002) (w 0x14c23584e301a6 0x30413f806100ee 0x5c15e806702fa 0x14e07980030002))))) (q (q (q (q (w 0x185440785ef09f9 0x224023846b0c2e 0x200c3db879f1ab6 0x8f407980530f9a) (w 0x30413f80610a86 0x5c15e806702fa 0x1846d080030002 0x19c0be80c104fe)) (q (w 0xc0008017057a 0x263c018813c808f 0x268c14a818f0c62 0x93c1f981a10672) (w 0x84c60680f10136 0x19c0be80c1008e 0x5c15e80030002 0xbe414b87688063))) (q (q (w 0x11e01084751072 0xc00081c116d9 0x334068825c80a7 0x185c28c89a680cf) (w 0x11ac22d828680e7 0x1b140af806281e7 0x20ca09ac159025a 0x128425382f90892)) (q (w 0x45c2c9849b017a 0x1d0c0b788c4827b 0x11ac23a88310c2e 0x233c3de86b1027a) (w 0x41a09ec021100a 0x120c23a8047017a 0x180c1b540478042 0x95c10d8c8904aa)))) (q (q (q (w 0x69c2c485230752 0xbe417d8449052e 0x12840108089017a 0x6ac09e804709aa) (w 0x5c2c680030002 0x240c00041438062 0x95c47041538006 0x3cc26e85f3100e)) (q (w 0x8423580730e86 0x1454644825680e7 0x32b422481a701e7 0x2f425082f905f6) (w 0x50c039808909aa 0x6ac09e802102a6 0xc42c680030002 0x40c09a413d802e))) (q (q (w 0x233c41587bd022e 0x207c0a1c763100a 0x57e0108031002e 0xd12029c01700a5) (w 0xc3df8769052e 0x374c12b416f8042 0x16ca0bfc73911c2 0x5fc26e8c89141a)) (q (w 0x84211816f1bca 0x5be0d18d8d034e 0x6bc28a848d1341 0x5bc403875b1912) (w 0xc40298d8d034e 0x9bc27681a310e2 0x57c0018001027a 0x12841a1817680a7))))))) (q (q (q (q (q (q (w 0x16cc51b8def0b96 0xee44008423024a 0x8402987cf0f72 0x268a029c031002e) (w 0x844077413d8322 0x32f4030c06112f2 0x1b4410880ea81df 0x2145ee813c82bf)) (q (w 0x11d40af8acd0c2a 0xc4bc80d708d6 0xd844bc80bd0112 0x32f4001800101de) (w 0xda042c0030002 0xde001800101b2 0x2b2405c865d0ebd 0xc000803712f2))) (q (q (w 0x14049830c8173 0x1da408185b3059a 0x30f41c588010846 0x204c1dc80b9034e) (w 0x2143f8875d102a 0x5c1708053063e 0x9d406740538062 0x120c43c87da810b)) (q (w 0x4423a801f1152 0x9442d189da803f 0x2b340e88617156a 0x2d2c02b846b003e) (w 0x1c0018001002e 0x1b240ae409380a6 0x2d2c02b809309b2 0x440018001000e)))) (q (q (q (w 0x2003c01700a6 0x87400b80031696 0x2d40c040578062 0x373401280fd01f6) (w 0x9ec02b89110016 0x11ac00f8acd049e 0x87402980030002 0x2d2a005c031000e)) (q (w 0x1c10e801700a6 0x7e00180010062 0xf8431980f30b49 0x24440d3802b0796) (w 0x14ec25083fb003e 0x2c04484d509b2 0x5c0018001000e 0x1e02980110062))) (q (q (w 0x85c1e886a70a75 0x1284319896104ae 0x16a428a83fb09ae 0x9bc4ba82330b4e) (w 0x5c0018001000e 0x1e02980110062 0x1e841dc81f91001 0x5c003800b8f72)) (q (w 0x1e02980110062 0x7e0aa8101012d 0x1d8c402853b0259 0x42c1de8228804b) (w 0x7cc00d830d04ba 0x1dcc06984230206 0x22a424180eb1072 0x1200dc38d0022))))) (q (q (q (q (w 0x2ce43b48103058e 0x33406887470f4e 0x7c22e8d5b01a6 0xc000801b159a) (w 0x16235831f0022 0x4423a846d08e6 0x1d1c08487a68057 0x445dd8d5b019a)) (q (w 0x5741c4838b08c2 0xac02bc08909aa 0x32f4008838d004a 0x1c02980030002) (w 0x12015c031002e 0x72c2ff839d087e 0x1da400e8bbb0b66 0x1e841dc88010846))) (q (q (w 0xc401588151026 0xc0008cbd0022 0x1600b800700a6 0x840a18073008d) (w 0x6ac00b8153071a 0x1e01880030002 0x3274291848704ad 0xb6c22481a7082a)) (q (w 0x128417c82fb052e 0x1c04484d5017a 0xc00081ab02a6 0x141c680210286) (w 0x3da003c0170062 0x23840c180cd01a2 0x41c41c87730846 0x11cc23a869f0906)))) (q (q (q (w 0x117c428402b8042 0x322428085f3100e 0x363428a81a709fe 0x50c235802b0c2e) (w 0x5c018838d0042 0x28f2015c0070346 0x20e4318842309ba 0x11e25085bb101a)) (q (w 0x14e40387670121 0x1ce3b580911011 0x142c42d8187090d 0x41416e822300e6) (w 0x13641ea805309ba 0x86a029c38d09aa 0x327417c85cb052e 0x2f4029804700e7))) (q (q (w 0x87c015808909aa 0x40108143000e 0xc4002838d0006 0x101c02d4007802e) (w 0x2a2c2c186e90e5e 0x1fbc03088e71136 0x7a015c0030f96 0x11ac23a815f02e2)) (q (w 0x25e405e80d70112 0x11e001800106c2 0x172c10d82970521 0x11d4075861511ce) (w 0x16e102800308d6 0x3aa030c1591009 0x2f4030805300e6 0x87c102805b0112)))))) (q (q (q (q (q (w 0x1c02a802b008e 0xc0008361071a 0x1e0188017000a 0x21443b480bd129d) (w 0xae3f887b91002 0x213a01bc03705f9 0xdc0d384111406 0x1da42d982970b96)) (q (w 0xee401588010846 0x1fc440a8813102e 0xc400b8005000e 0x1041ed811a800f) (w 0x53c0da85b900f6 0x1052015c29f1376 0x21e43df4037868e 0x10640387a70faa))) (q (q (w 0x60c081874700cd 0x1dc0fc88e110a2 0x9426e838d0846 0xac3cf40478022) (w 0x137402387590f6e 0x44012838d0082 0xc40028007006e 0x1401b8c83002e)) (q (w 0x1c0088031002e 0x4401880170016 0xd4c00f4005800e 0x172c663400b81a6) (w 0x2c2fb89270f3e 0x4400180010036 0x11b4239801b88d6 0x44012800508ea)))) (q (q (q (w 0x15c00b80070062 0xc400b838d004a 0x2a00fc0070022 0x2004211801d0f2a) (w 0x44002801f0f42 0x160018001000e 0x40608c1902f9 0x1e00b82bd0006)) (q (w 0x12dc02e800d0439 0x2e0018b410826 0x289423584750105 0x16cc14b85cb15de) (w 0x1b74211876909ba 0x5c003886d112e 0x12ca006c005144a 0xbdc0d38a03090e))) (q (q (w 0x205400b8813000a 0x7e0068817000e 0x12dc00588df0299 0xa5c2e5801f04f6) (w 0x225c21187690b66 0xc000889f177e 0x204c0028a2502ae 0x3400383b9102a)) (q (w 0x11d45dd4007802e 0x282a006c4e10966 0x2ab40ae8865078a 0x11ba00fc46b091a) (w 0x124078402b93ae 0x3400f802b11f2 0x2efc44b86d30846 0x138451280030002))))) (q (q (q (q (w 0x8a006c005000e 0xe2c5dd810303b2 0x1da40c582a10396 0x1b7444b838d0846) (w 0x21b400384e1144a 0x3600b8005001a 0x138447c812503ed 0x400687cf000e)) (q (w 0x7d200fc0050006 0x219c0c780f1016a 0x1262011c0030da6 0x10fc11483bd150e) (w 0x40c2d982a104ba 0x8c40a83b90ed2 0x11a41c4838b003e 0x225c65b842308d6))) (q (q (w 0x444f8bbf01a6 0x138451281570006 0x20443ae8005000e 0x1600b800d1026) (w 0x1e407810f0dd5 0x1e8403c8c010935 0x1402c80110846 0x1402c80111376)) (q (w 0x356c0aa400d8ace 0x9e44968567001a 0x1402c8003132e 0x15fc0228134801b) (w 0x5e211818d0f42 0x34c4dd812d0249 0x108c1c6818d002e 0x108c6f240178022)))) (q (q (q (w 0x1402c87a10022 0x7c4cb8726803f 0x1402c80030f2e 0x34c4cb83d2803f) (w 0x1640088003003e 0x23bc2ad401f800a 0x265c6718b4907f2 0xc038821310b2)) (q (w 0x356c1e94023800a 0x7c4cb800500b2 0x140018023003f 0x35b4277400d801a) (w 0x36002800d02ae 0x322011c8bd0009 0x224235848313ea 0x16400880171ab6))) (q (q (w 0x14006804b09ea 0xfb409c40178046 0x16400880950186 0x1b82015c00500e2) (w 0x1ea408c80319862 0x164a01bc05906ba 0xdc06981551c06 0x5a402c80110056)) (q (w 0xdb412a836f02f6 0x1baa015c0050006 0x5ec01588091916 0x1c4476800306de) (w 0x3154002402b800a 0x265c015833a806f 0xdc0bc80050006 0x9f46c78023002e)))))))) (q (q (q (q (q (q (q (w 0x9dc002800d0096 0x3400280030096 0x12006c0030002 0x200bc003003e) (w 0x6a00fc0030046 0x135468a83a108da 0x26c025802509ae 0xc00082bd00e2)) (q (w 0x342a28017003e 0x3600280590022 0x1c4006899711d9 0xc0028545002e) (w 0x71c0f082f6800b 0xe4393400d800a 0x1e8c3a387a10f2e 0x840aa80d31ab6))) (q (q (w 0x8e465440178ace 0x14071401b800a 0x2de405e8440803f 0x312a011c0030002) (w 0x8c00b40258a56 0x1451d813e8047 0xadc0cd402b8ace 0x21c27682e7006f)) (q (w 0x223c5f9826f09ce 0xe6002877904be 0x10623a85f50539 0x1cc439d87350e7e) (w 0x840028df70e6e 0x12bc01c8df90ace 0x1162b380030002 0x1ca40b98081025d)))) (q (q (q (w 0x1ee43dd874b098a 0x1d02023c567000a 0x1439885f502e6 0x97c0238df91bee) (w 0x140158045006a 0x8c00b85670042 0xbcc2fd402382ce 0x2de44618b7108fe)) (q (w 0x1f140ad8a1d1a1e 0x400680210f72 0x19b41e8402b8006 0xc00081c7008b) (w 0x120c26486ea808f 0x230c42882731012 0x11c12f8a6b017a 0x7c0158021000a))) (q (q (w 0x73c0018001001a 0xc000801f0056 0x14022825e803f 0xc00081c7001a) (w 0x5b41e8825e8057 0x71c006801f006a 0x360018001000a 0x1ee43db869f02a1)) (q (w 0x21442418466803f 0x1f41fc40458042 0x91400f8045070e 0xf2410a824f04c2) (w 0x2f400784e7014e 0x7840898871032a 0x140d18509027e 0xa7200fc0030002))))) (q (q (q (q (w 0x1f1434f815b13a2 0x1ee43db87bd0f76 0x1160018001000a 0x8dc31980150559) (w 0x56001800104da 0xadc273863305cd 0x93c0c882090cde 0x2384250801509da)) (q (w 0x214405e8d1f04be 0x11e00280030002 0x1bb40368265060d 0xedc213838503d6) (w 0x1d74408881b103a 0x21bc68f825f008e 0x3341a1833d067e 0x21446f78019017a))) (q (q (w 0x1140108005022e 0x6600180010072 0x188420182c10241 0xa7425e82d30886) (w 0x20241a785fb1a2a 0x2004402880d0906 0x8400c87591006 0x8c006801f0072)) (q (w 0x660018001000a 0x1f4c3ed80410fad 0x643e887cf0f9a 0x400f8039008a) (w 0x1400680210006 0x7e13785a88033 0x14f46e781eb0dc5 0x188c2af801f02b6)))) (q (q (q (w 0x185430b85cb0566 0x1c0c4e883fb08d6 0x1edc0b987c7094e 0x97c00180010f72) (w 0xe600282bf006a 0x139c27680370405 0xc000888f04de 0xafc01a825f0026)) (q (w 0x18c0764037800a 0x66c02184ed03b2 0xbe414b82b7065e 0x214405e80cd01a2) (w 0x12941ab87771052 0x42fa88e10942 0x97c00980210006 0xe408b82bf006a))) (q (q (w 0x14011800d0032 0x5cc0e6881c8027 0xd412f81170026 0x3400c8039057e) (w 0x95a020c0050046 0x1b4c1a1808f00de 0x20240b98007101e 0x1043ac88031002)) (q (w 0xc2ff8001006e 0xe415f803504be 0x14011800d0032 0x1f3c00987cc800f) (w 0x34c05d4007800e 0x1e5c3e281a50d3e 0x1eba006c021000a 0x34c2fa88e10262)))))) (q (q (q (q (q (w 0x140068851003a 0x1a440640138042 0x1f343cf8d5b0f6e 0x432009c0130033) (w 0x1ea41c3803f0806 0x99c28883f71222 0x1459c84fd037e 0xde3a387a30042)) (q (w 0x18cc00a866f049d 0x136401b819f198a 0x238445487af0942 0x1b1406980d10bea) (w 0x3408b8851003a 0x4c01080030002 0x7740ce400d8032 0x9fc5538d8f12a6))) (q (q (w 0x4e0028263030a 0x564e889bb0f5d 0x105c12284e5024d 0x21dc3cc4019800a) (w 0x5443c88a8806f 0x8401b81170042 0x2d440f68250802b 0x98c0be825f037e)) (q (w 0x1c0064037800a 0x69406980c4801b 0xc00087970f62 0x7a420b40398042) (w 0xa3c205403f800a 0x31c2908085015e 0x145f9825f04ea 0x1e8c14e87ac8083)))) (q (q (q (w 0x5940de88770f4a 0x5430d803f0082 0x8400280030002 0x1c01c8117001a) (w 0x360038021003a 0x356c40683090189 0x400687cd0f3e 0x1472006c0070006)) (q (w 0x26200ac01b004a 0x14164801908d6 0x190417840398042 0xf4417f8305034e) (w 0xdc10f830d018a 0x400a803904be 0x1edc00280350006 0x84069874b0f76))) (q (q (w 0xb242358144802b 0x97201cc021000a 0x190431f82f1036a 0xc1401c825f043e) (w 0x554062811505fe 0x34c00a87bd061a 0x1e5c3d887bb0e96 0x8400180010f6e)) (q (w 0x97a00ac005006a 0x1401a801b004a 0x5d402889108037 0x1414283825101aa) (w 0xbc24681330c26 0x1400d82c90472 0x1eba012c0030002 0xbe2fa88e101ba))))) (q (q (q (q (w 0xedc5328aad09f5 0xe6002800306ae 0xbe0028877005d 0x205401fc34300dd) (w 0x1d744088817103a 0xfc40340418f9e 0x1d644018809101e 0xe4020802f0f9a)) (q (w 0x6c012825f006e 0x17fc01080030002 0x1c0068015006a 0x147a01fc0050046) (w 0x294c1e640439376 0x16a412a8043069a 0x139c29e85750816 0x2ab409986131782))) (q (q (w 0xb2411c848f091a 0x1401a80210006 0x4440574043802a 0x316c33784e7003e) (w 0xc000826f12ea 0x140b9401f800a 0x104369807e808b 0x1060018001000a)) (q (w 0xbc6ad802902c1 0x97c00f80450082 0xd400a803f0086 0x8c003800d0bfe) (w 0x1e00280210006 0x98402682451709 0x8545a08c5d0602 0x3c27380a70792)))) (q (q (q (w 0x78408980b50a72 0xc0d18509027e 0x394432400d800a 0x94400ac08b09ce) (w 0x27403286d309da 0x26cc015800d04be 0x227c0ab8001005a 0x360018bbf000a)) (q (w 0x35a2009c0130015 0x9fc0c8842d0556 0x98c0c28d8f0b16 0x2d40d18001000a) (w 0x2ea00fc0190006 0x1f4453780bf0c06 0x11d405984a70e9e 0x8e069800502d6))) (q (q (w 0xd0c1b285d30659 0x21ec01187cf115a 0x4c00c8323003e 0x2efc44f81570002) (w 0x23e444b81170006 0x1c00684e10966 0x115c43240138042 0x5040a5808b1146)) (q (w 0x6fc23c80b100ca 0x30441278251133e 0x55c0008013013a 0x340018bbf113e) (w 0x47c0054013800e 0x2d2a005c0030002 0x21942a78d030aa2 0x109c21d8a650812))))))) (q (q (q (q (q (q (w 0x660028417048a 0x1d3c3e88517017d 0xf5a00fc16b0166 0xd0c427836500f6) (w 0x7c3e788ad102e 0xd6427084b3000a 0x1400c8126803f 0x12fc19280ae8033)) (q (w 0x82412f808d051e 0x2741278005113e 0x8e0018bbf0002 0x172c3e7834f0fad) (w 0x8c27380af0666 0x93c12881f3034e 0x7c1918019013a 0x34c00983590016))) (q (q (w 0x4259800d09c2 0x1444f81570042 0x225c08b8003177e 0x2532005c00711f2) (w 0x6cc3e784a10686 0x149c191806b028e 0x304401c806509da 0xdc04e825f10f6)) (q (w 0x55c000801b004a 0x45c0018bbf113e 0xd400388f9112e 0xba2006c0050016) (w 0x184c432853d04f6 0x8e4247848d0266 0x1401a80030592 0x13b400a81d08027)))) (q (q (q (w 0x94419480650da6 0x34009809d04be 0x227c5df800b006a 0xc000800702ae) (w 0x265c00b4007800a 0x151400380590006 0x32c3184007800e 0xcea005c005048a)) (q (w 0x36133800b197a 0x4e008836309a9 0x227c01e801591da 0xc0008007001a) (w 0xf40058014801b 0x5e0018001000e 0x12ec0f781810e49 0x93c1e080e11516))) (q (q (w 0xcec102823f16c6 0x14003803d0252 0x200cc0030002 0x199a00dc003009e) (w 0x4c43a84cb0992 0x1c01e8011089e 0x227c00680030002 0xc00081bf0036)) (q (w 0x5200dc89f002e 0x3400b801b0032 0x4003803d113e 0x1274241400d8006) (w 0x182200ac4d50022 0x172c00a852308ea 0xeec1e580a104c2 0x168c28a8bbf07f2))))) (q (q (q (q (w 0x30440e4851104f6 0x26fc1d78101072a 0x2a400582630782 0xf40088201046a) (w 0x14133800d000e 0x97a005c0030002 0x14133800b197a 0x2e0018001000e)) (q (w 0x144462082250a81 0x26fc1d783950392 0x5600281290342 0x66102823f075d) (w 0x5600a800504be 0xebc1ca81e51815 0x3400580150037 0x1c0018001000a))) (q (q (w 0x140d083c08017 0x8e406f8b46801b 0x1400383410592 0x70c0b1401f8016) (w 0x1401a835b0512 0x184414083348043 0x141c5598205000a 0x81411f889f023a)) (q (w 0x23b4002803504be 0xc000801f0042 0x3d2011c0070016 0x143a012c0050156) (w 0x81401280e10076 0x4002803504be 0x15bc54580070006 0x97c102823f0046)))) (q (q (q (w 0x1c0008149003e 0x1400580350006 0x2a45a382c8803f 0x2011c0050682) (w 0x8c12f80030032 0x2c01a8007003e 0x33cc05b400b800a 0x984056800f0246)) (q (w 0x8d4273829305a2 0x140d081a30402 0x814002831c8033 0x30146908122803f) (w 0x81400f80b7049e 0x9600c800504be 0x139a014c0050849 0xb6012802b9a9e))) (q (q (w 0x9d460582d50331 0xbe0028029016e 0x12441e5824b1a05 0x28c07f8a8d0596) (w 0x604287800f049a 0x17c0cc84890066 0xc0008005000e 0xb4073802f05aa)) (q (w 0x640128029016e 0x1c0018001000a 0x94000400f8016 0xd4012c0070006) (w 0x3e0058005001e 0x1410082350255 0x135434c80a4805b 0x4dc07c402f89b2)))))) (q (q (q (q (q (w 0xc1db86330276 0x66c1298027005e 0x441e080eb08ea 0x24a469081c5197a) (w 0x93c11b826d04aa 0xb412f8205003e 0x4003800b001e 0x94a013c0050006)) (q (w 0xcd41408cbd1406 0x2c016825f040a 0x1400380030002 0xc43d4402f804e) (w 0x17c4dd87a70f5e 0x9b40138021005e 0x93c08081c504aa 0xf046908011197a))) (q (q (w 0x24a412f8205003e 0x1c005800f005a 0x8600280030002 0x76c203894116e5) (w 0x172c00880a50aba 0x2022008c2550976 0x9d4008807501b6 0x664605848904aa)) (q (w 0xd40e9802d038a 0xa405b802b00be 0x14003800b0042 0x1400480030002) (w 0xc0008007001e 0x2e00283c08013 0x1c01e8a850f41 0xc000889f1002)))) (q (q (q (w 0x552007c0090fe2 0x54608827b177e 0x3401183af0202 0x1401e87a101a6) (w 0x1fc40018001000e 0x8fa006c00f0012 0x2c6998243040a 0x1c0018001001a)) (q (w 0x3c00d800f0012 0x1400380030002 0x1e8413589ba801b 0x404102801f049e) (w 0xb43f8800b1a66 0x2e0018001000e 0x7414b82c30119 0x1e8401580d305da))) (q (q (w 0x2c01a8029115a 0xc0008005001a 0x2600487f1000e 0x1420c8239002d) (w 0x2e0048545000e 0x2c12f80350025 0xc000885900b2 0x1c44768545000a)) (q (w 0x3a2005c0070012 0x265c001400d800a 0x34005804a801f 0x40038009001e) (w 0x114407d400b8006 0x2b404f81e704c2 0x139c16888b9197e 0x302c0cc826905ce))))) (q (w 0x9400c803504e2 0x164002800b016e 0x1c004800f00e2 0x30002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h31 h55 h59 h61 h64 h79 h92 h94 h95 h97 h103 h111 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4124 u109 109) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1046,Z2027,Z3085⟩,⟨Z398,Z1224,Z2236,Z3613⟩,⟨Z618,Z1397,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3921⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1736 98),Z2794,Z4020⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),Z2070,Z3196⟩,⟨(R u65 Z440 65),Z1251,Z2329,Z3697⟩,⟨Z652,Z1452,Z2657,Z3941⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2901,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4164,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1132 7),(R u34 Z2132 34),Z3324⟩,⟨Z515,Z1285,Z2375,Z3813⟩,⟨(R Z718 u94 94),Z1503,(R Z2699 u114 114),Z3960⟩,⟨Z951,(R Z1874 u39 39),(R (R Z2959 u123 123) u125 125),Z4061⟩⟩,⟨⟨Z277,Z1196,Z2185,Z3500⟩,⟨(R (R Z564 u79 79) u107 107),Z1341,Z2512,Z3901⟩,⟨(R u15 Z782 15),Z1618,Z2755,Z4003⟩,⟨(R u18 Z984 18),(R u98 Z1937 98),Z2992,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4129 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,(R Z2034 u39 39),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R Z402 u71 71),Z1228,Z2247,Z3639⟩,⟨(R u15 Z622 15),Z1401,Z2630,Z3925⟩,⟨(R u18 (R u1 Z836 1) 18),Z1754,(R Z2804 u114 114),Z4026⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4151,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),Z2083,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z447 65),Z1260,Z2333,Z3726⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2673,Z3945⟩,⟨Z922,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4046⟩⟩,⟨⟨(R u1 Z212 1),Z1156,(R u98 Z2148 98),Z3351⟩,⟨Z522,(R u18 Z1290 18),(R (R Z2379 u109 109) u112 112),Z3845⟩,⟨(R Z722 u94 94),Z1509,(R (R (R Z2722 u55 55) u61 61) u181 181),Z3984⟩,⟨Z962,(R u103 Z1894 103),(R (R Z2964 u123 123) u125 125),Z4065⟩⟩,⟨⟨(R Z296 u66 66),Z1202,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3521⟩,⟨Z592,Z1355,(R (R Z2538 u97 97) u114 114),(R Z3907 u107 107)⟩,⟨(R u15 Z786 15),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2767,Z4008⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),Z2998,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4133 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,(R u103 Z2044 103),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z417 1),Z1232,(R (R Z2270 u107 107) u112 112),Z3651⟩,⟨(R u15 Z631 15),Z1406,(R (R Z2645 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1778 103),Z2875,Z4031⟩⟩,⟨⟨⟨Z172,Z4156,Z172,Z172⟩,(R u82 Z1108 82),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z486,Z1267,Z2341,Z3756⟩,⟨(R Z695 u142 142),Z1490,Z2681,(R Z3951 u109 109)⟩,⟨Z935,(R u98 Z1837 98),Z2922,Z4050⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3449⟩,⟨(R u15 Z530 15),(R u18 Z1302 18),Z2453,Z3854⟩,⟨(R u15 (R u7 Z729 7) 15),Z1514,Z2733,Z3988⟩,⟨Z967,(R u34 Z1910 34),Z2969,Z4071⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1213,Z2227,Z3581⟩,⟨Z604,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨Z796,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2779,Z4012⟩,⟨(R Z1021 u92 92),Z1955,Z3007,(R (R Z4115 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4138 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1070,(R Z2063 u112 112),(R (R Z3123 u92 92) u128 128)⟩,⟨(R u1 Z424 1),Z1236,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3670⟩,⟨Z637,Z1413,Z2653,Z3936⟩,⟨(R u82 Z901 82),Z1799,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4035⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,(R u82 Z1121 82),(R u34 Z2122 34),Z3318⟩,⟨(R Z509 u66 66),Z1277,Z2345,Z3793⟩,⟨Z702,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2692,Z3956⟩,⟨Z941,Z1850,(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4056 u112 112)⟩⟩,⟨⟨(R Z244 u71 71),Z1187,(R u98 Z2163 98),Z3493⟩,⟨Z546,(R u82 Z1322 82),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3896⟩,⟨(R u15 Z778 15),Z1525,(R (R Z2748 u119 119) u125 125),(R Z3997 u109 109)⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),Z2978,Z4076⟩⟩,⟨⟨Z353,Z1217,Z2231,Z3598⟩,⟨(R Z614 u92 92),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2598,Z3916⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),Z2787,Z4016⟩,⟨Z1037,(R (R u103 (R Z2007 u71 71) 103) u119 119),(R Z3015 u114 114),(R Z4120 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4125 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,Z2028,Z3086⟩,⟨Z399,Z1225,Z2240,Z3632⟩,⟨(R u15 Z619 15),Z1398,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3922⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1739 98),Z2795,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),Z2076,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z441 65),Z1254,Z2330,Z3703⟩,⟨(R (R Z666 u79 79) u109 109),Z1453,Z2664,Z3942⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z2904,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4165,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1135 7),(R u34 Z2134 34),Z3325⟩,⟨(R u15 Z518 15),Z1286,(R (R Z2376 u109 109) u112 112),Z3816⟩,⟨Z719,Z1504,Z2700,Z3981⟩,⟨Z952,(R Z1875 u39 39),(R (R Z2960 u123 123) u125 125),Z4062⟩⟩,⟨⟨Z282,Z1197,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3505⟩,⟨Z565,Z1343,Z2513,Z3902⟩,⟨(R u15 Z783 15),Z1620,Z2757,Z4005⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z2994,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4130 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R u103 Z2040 103),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R Z403 u71 71),Z1229,Z2249,Z3641⟩,⟨Z624,Z1402,Z2636,Z3926⟩,⟨(R u18 (R u1 Z838 1) 18),Z1766,(R Z2805 u114 114),Z4028⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2086,Z3220⟩,⟨(R u65 Z449 65),Z1262,Z2335,Z3730⟩,⟨Z671,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2678,Z3946⟩,⟨Z924,(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z4047⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1176 u71 71) u95 95),(R u98 Z2151 98),Z3385⟩,⟨(R u15 Z524 15),(R u18 Z1293 18),Z2446,Z3847⟩,⟨(R Z723 u94 94),Z1510,(R (R (R Z2724 u55 55) u61 61) u181 181),Z3985⟩,⟨Z963,(R (R Z1903 u97 97) u109 109),Z2965,(R Z4068 u107 107)⟩⟩,⟨⟨(R Z298 u66 66),Z1210,Z2223,Z3553⟩,⟨Z595,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2539 u97 97) u114 114),(R Z3908 u109 109)⟩,⟨(R u15 Z787 15),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2768,Z4009⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),Z3001,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4135 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1064,(R u103 Z2047 103),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z420 1),Z1233,(R (R Z2271 u107 107) u112 112),Z3661⟩,⟨(R u15 Z632 15),Z1407,(R (R Z2646 u119 119) u123 123),Z3932⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1779 103),Z2878,Z4032⟩⟩,⟨⟨⟨Z175,Z4157,Z175,Z175⟩,(R u82 Z1109 82),(R (R (R Z2116 u97 97) u107 107) u109 109),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z491,Z1268,Z2342,Z3765⟩,⟨Z698,(R (R Z1494 u94 94) u95 95),Z2682,(R Z3952 u112 112)⟩,⟨Z936,(R u98 Z1839 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4051⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2158 98),Z3488⟩,⟨(R u15 Z531 15),(R u18 Z1303 18),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3866⟩,⟨(R u15 (R u7 Z735 7) 15),Z1515,Z2736,Z3991⟩,⟨Z970,(R u34 Z1911 34),Z2971,Z4073⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1214,Z2228,Z3582⟩,⟨Z606,Z1381,(R u34 (R u18 Z2561 18) 34),Z3913⟩,⟨Z797,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2781,Z4013⟩,⟨Z1023,(R u111 (R u103 Z1986 103) 111),Z3010,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4139 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1072,Z2064,Z3177⟩,⟨(R u1 Z426 1),Z1242,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3689⟩,⟨Z638,Z1418,Z2654,Z3937⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4036⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4161,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1126 u94 94),(R u34 Z2125 34),Z3319⟩,⟨(R Z510 u66 66),Z1280,Z2348,Z3799⟩,⟨Z704,(R (R Z1499 u95 95) u125 125),Z2693,Z3957⟩,⟨Z948,Z1852,Z2946,Z4057⟩⟩,⟨⟨Z247,Z1190,Z2172,Z3495⟩,⟨(R (R Z560 u79 79) u107 107),(R u82 Z1323 82),Z2488,Z3898⟩,⟨(R u15 Z779 15),Z1526,(R (R Z2750 u119 119) u125 125),(R Z3998 u109 109)⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z2989,Z4077⟩⟩,⟨⟨(R u7 Z363 7),Z1218,Z2232,Z3602⟩,⟨(R Z615 u92 92),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2610,Z3917⟩,⟨Z820,(R u34 (R u1 Z1669 1) 34),Z2788,Z4017⟩,⟨Z1038,Z2011,(R Z3016 u114 114),(R Z4121 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4127 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1051,Z2029,Z3087⟩,⟨(R Z400 u71 71),Z1226,Z2241,Z3633⟩,⟨(R u15 Z620 15),Z1399,Z2623,Z3923⟩,⟨Z830,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),Z2077,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1256,Z2331,Z3704⟩,⟨(R (R Z667 u79 79) u109 109),Z1455,Z2665,Z3943⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1812 34),(R (R Z2906 u119 119) u128 128),Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4166,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1141 7),(R u34 Z2135 34),Z3327⟩,⟨(R u15 Z519 15),Z1287,(R (R Z2377 u109 109) u112 112),Z3817⟩,⟨(R Z720 u94 94),Z1507,Z2706,Z3982⟩,⟨Z960,(R u103 Z1881 103),(R (R Z2961 u123 123) u125 125),Z4063⟩⟩,⟨⟨Z287,Z1199,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3506⟩,⟨(R Z588 u140 140),Z1344,Z2525,Z3903⟩,⟨(R u15 Z784 15),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2761,Z4006⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2995,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4131 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1058,(R u103 Z2041 103),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R Z404 u71 71),Z1230,Z2265,Z3642⟩,⟨Z628,Z1403,(R (R Z2641 u119 119) u123 123),(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1768 u39 39),Z2859,Z4029⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4154,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1094 18),Z2089,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1264,Z2337,Z3745⟩,⟨Z681,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2679,Z3947⟩,⟨Z926,(R u98 Z1828 98),Z2912,Z4048⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3428⟩,⟨(R u15 Z525 15),(R u18 Z1297 18),Z2448,Z3848⟩,⟨(R u15 Z725 15),Z1512,(R (R (R Z2726 u55 55) u61 61) u181 181),Z3986⟩,⟨Z964,Z1905,Z2966,(R Z4069 u109 109)⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1211,Z2224,Z3559⟩,⟨Z598,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u34 (R u18 Z2551 18) 34),(R Z3909 u112 112)⟩,⟨Z791,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2776,Z4010⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),Z3003,Z4101⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4136 u112 112),Z88,Z88⟩,Z1065,Z2053,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z421 1),Z1234,Z2281,Z3665⟩,⟨(R u15 Z633 15),Z1411,Z2647,Z3934⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1791 103),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4033⟩⟩,⟨⟨⟨Z184,Z4158,Z184,Z184⟩,(R u82 Z1114 82),Z2117,(R (R Z3229 u94 94) u128 128)⟩,⟨Z497,Z1273,Z2343,Z3773⟩,⟨Z699,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2690,Z3953⟩,⟨Z937,(R u98 Z1840 98),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R u98 Z2160 98),Z3489⟩,⟨Z536,(R u18 Z1305 18),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3868⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1516,Z2745,(R Z3995 u107 107)⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2972,Z4074⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z1215,Z2229,Z3585⟩,⟨(R Z612 u92 92),(R (R Z1388 u92 92) u95 95),Z2594,Z3914⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),Z2782,Z4014⟩,⟨Z1025,(R u111 (R u103 Z1989 103) 111),(R Z3012 u114 114),(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4140 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1074,Z2065,Z3194⟩,⟨(R u65 Z434 65),Z1247,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3690⟩,⟨Z643,Z1420,Z2655,Z3938⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),Z2897,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4162,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1129,(R u34 Z2128 34),Z3321⟩,⟨Z512,Z1282,Z2354,Z3800⟩,⟨Z706,Z1501,(R Z2696 u114 114),Z3958⟩,⟨Z949,Z1860,Z2947,Z4059⟩⟩,⟨⟨Z275,Z1191,Z2174,Z3496⟩,⟨(R (R Z561 u79 79) u107 107),(R u82 Z1334 82),Z2499,Z3899⟩,⟨(R u15 Z780 15),Z1606,(R (R Z2752 u119 119) u125 125),(R Z3999 u112 112)⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),Z2990,Z4078⟩⟩,⟨⟨(R Z379 u136 136),Z1222,Z2233,Z3603⟩,⟨(R Z616 u92 92),(R (R Z1393 u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3918⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),Z2789,Z4018⟩,⟨Z1043,Z2025,(R Z3017 u114 114),(R Z4122 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4128 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1052,Z2031,Z3091⟩,⟨(R Z401 u71 71),Z1227,Z2242,Z3635⟩,⟨(R u15 Z621 15),Z1400,Z2624,Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R Z2802 u114 114),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z2080,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z446 65),Z1259,Z2332,Z3706⟩,⟨(R (R Z668 u79 79) u109 109),Z1464,Z2671,Z3944⟩,⟨Z917,(R u34 Z1814 34),(R (R Z2907 u119 119) u128 128),Z4045⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4167,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3328⟩,⟨Z521,Z1288,(R (R Z2378 u109 109) u112 112),Z3823⟩,⟨(R Z721 u94 94),Z1508,(R (R (R Z2721 u55 55) u61 61) u181 181),Z3983⟩,⟨Z961,(R u103 Z1882 103),(R Z2963 u125 125),Z4064⟩⟩,⟨⟨Z288,Z1200,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3517⟩,⟨(R Z590 u140 140),Z1349,(R (R Z2537 u97 97) u114 114),Z3904⟩,⟨(R u15 Z785 15),(R (R (R Z1629 u31 31) u64 64) u160 160),Z2762,Z4007⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z2997,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4132 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1059,(R u103 Z2043 103),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z411 1),Z1231,Z2269,Z3644⟩,⟨(R u15 Z630 15),Z1404,(R (R Z2642 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1769 u39 39),Z2871,Z4030⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4155,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1103 82),Z2100,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1265,Z2339,Z3747⟩,⟨(R Z694 u142 142),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2680,(R Z3950 u107 107)⟩,⟨Z934,(R u98 Z1836 98),Z2921,Z4049⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2154 98),Z3445⟩,⟨(R u15 Z529 15),(R u18 Z1299 18),Z2450,Z3849⟩,⟨(R u15 (R u7 Z726 7) 15),Z1513,Z2732,Z3987⟩,⟨Z966,(R u34 Z1906 34),Z2968,(R Z4070 u112 112)⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1212,Z2226,Z3560⟩,⟨Z600,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u34 (R u18 Z2557 18) 34),Z3910⟩,⟨Z793,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2778,Z4011⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),Z3004,(R (R Z4114 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4137 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1069,Z2056,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z423 1),Z1235,Z2283,Z3668⟩,⟨(R u15 Z634 15),Z1412,Z2652,Z3935⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1796 u97 97) u107 107),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4034⟩⟩,⟨⟨⟨Z185,Z4159,Z185,Z185⟩,(R u82 Z1115 82),(R u34 Z2119 34),Z3317⟩,⟨Z498,Z1274,Z2344,Z3774⟩,⟨Z701,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2691,Z3955⟩,⟨Z938,(R u98 Z1841 98),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1184,(R u98 Z2161 98),Z3491⟩,⟨Z541,(R u18 Z1306 18),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3895⟩,⟨Z777,Z1521,(R (R Z2747 u119 119) u125 125),(R Z3996 u107 107)⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2977,Z4075⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1216,Z2230,Z3586⟩,⟨Z613,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2597,Z3915⟩,⟨Z815,(R u34 (R u1 Z1666 1) 34),Z2783,Z4015⟩,⟨Z1032,(R u111 (R u103 Z1995 103) 111),(R Z3013 u114 114),(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2067,Z3195⟩,⟨(R u65 Z437 65),Z1248,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3691⟩,⟨Z650,Z1447,Z2656,Z3939⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2898,(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z194,Z4163,Z194,Z194⟩,Z1130,(R u34 Z2131 34),Z3323⟩,⟨(R u15 Z513 15),Z1283,Z2374,Z3810⟩,⟨Z710,Z1502,(R Z2697 u114 114),Z3959⟩,⟨Z950,Z1872,Z2948,Z4060⟩⟩,⟨⟨Z276,Z1192,Z2179,Z3498⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1337 u92 92) u94 94),Z2511,Z3900⟩,⟨(R u15 Z781 15),Z1617,Z2753,(R Z4000 u112 112)⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),Z2991,(R Z4081 u107 107)⟩⟩,⟨⟨Z395,Z1223,Z2235,Z3604⟩,⟨(R Z617 u92 92),Z1395,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3920⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1735 98),Z2793,Z4019⟩,⟨Z1044,Z2026,Z3071,(R Z4123 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
