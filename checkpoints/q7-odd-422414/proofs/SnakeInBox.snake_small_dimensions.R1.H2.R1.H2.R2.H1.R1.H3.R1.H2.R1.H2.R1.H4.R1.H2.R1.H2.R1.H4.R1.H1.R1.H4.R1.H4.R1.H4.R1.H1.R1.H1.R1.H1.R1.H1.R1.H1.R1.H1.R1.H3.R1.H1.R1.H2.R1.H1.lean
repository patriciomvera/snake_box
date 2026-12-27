import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2559980 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879686285) (lf 16309182611) (lf 3260675)) (node (lf 79174434898054) (lf 1482805) (lf 9150562459341049888920) (lf 126453501706256)) (node (lf 119307817394327) (lf 9150418326558640242840) (lf 56631493189671) (lf 1753174)) (node (lf 56628540153895) (lf 7047159881) (lf 63228563054643) (lf 56628540153895))) (node (node (lf 11208417415) (lf 131403384971407) (lf 1761367) (lf 3211559)) (node (lf 5570256915) (lf 31339772796951) (lf 68725987057749) (lf 136349643374616)) (node (lf 3959644179) (lf 102816283967642) (lf 1071984270166769830) (lf 133056611369066)) (node (lf 819750800968704134) (lf 13758980235) (lf 66528306159669) (lf 819750800968704134))) (node (node (lf 2885902347) (lf 106114751783081) (lf 1777753) (lf 3342661)) (node (lf 954862087519248530) (lf 1515577) (lf 139103322218709) (lf 117659421818926)) (node (lf 990879889489084564) (lf 35738222010417) (lf 59380809154602) (lf 990879889489084564)) (node (lf 12416524425) (lf 15906611405) (lf 2039929) (lf 12416524425))) (node (node (lf 918828892453707914) (lf 11289920813158069854226) (lf 136903762043093) (lf 3309933)) (node (lf 118207768879251) (lf 101717107974297) (lf 123710025179297) (lf 123157785346106)) (node (lf 106113677861009) (lf 5839069255) (lf 68726792478765) (lf 106113677861009)) (node (lf 129205167038635) (lf 123709085556881) (lf 68727262249020) (lf 129205167038635)))) (node (node (node (lf 9799024774) (lf 26941189349391) (lf 6241820755) (lf 3350935)) (node (lf 6493974569610265067656) (lf 7852204085) (lf 14967087259) (lf 136349106503696)) (node (lf 119307280490633) (lf 33539064487963) (lf 56631426072614) (lf 126458870415456)) (node (lf 56628540137479) (lf 13490512009) (lf 63228495937586) (lf 56628540137479))) (node (node (lf 9740205152083120300038) (lf 1071953480082833550) (lf 48384350765126) (lf 3178801)) (node (lf 10403111059) (lf 30790016974870) (lf 68725987057693) (lf 102265050841116)) (node (lf 10537361555) (lf 68723839311931) (lf 66527500754985) (lf 2031736)) (node (lf 3288670247) (lf 5436448843) (lf 13724936103172250435636) (lf 3288670247))) (node (node (lf 10403045515) (lf 106114751733905) (lf 66526963769431) (lf 3162451)) (node (lf 3691192343) (lf 35737953558553) (lf 139103322218653) (lf 102266795671606)) (node (lf 1812127759) (lf 4362534960) (lf 130307900334283) (lf 1812127759)) (node (lf 58827026571307) (lf 5436399631) (lf 66528238829624) (lf 58827026571307))) (node (node (lf 3154255887) (lf 133602945179827) (lf 123709622509721) (lf 3309941)) (node (lf 118209782145171) (lf 136902151184567) (lf 1013431976714698912) (lf 133053390143546)) (node (lf 864779649611399312) (lf 12027736550504451858438) (lf 139104127639725) (lf 864779649611399312)) (node (lf 129205167022219) (lf 1728595) (lf 139104597410012) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 26391433527310) (lf 14832804051) (lf 3244315)) (node (lf 7674638256168252850312) (lf 12148170901) (lf 14966939803) (lf 102264782405656)) (node (lf 7969822190145161576596) (lf 32989308665882) (lf 131407277777063) (lf 136354475212896)) (node (lf 96218610196615) (lf 15638143177) (lf 133605898215603) (lf 96218610196615))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 119311441649815) (lf 3309875)) (node (lf 14161240211) (lf 101717107957911) (lf 15101305037) (lf 126454307012636)) (node (lf 12550627475) (lf 68723570860077) (lf 136904835915945) (lf 12550627475)) (node (lf 3288670217) (lf 7315529805) (lf 139104664576213) (lf 3288670217))) (node (node (lf 13624369291) (lf 32439284441139) (lf 66526426882073) (lf 3318163)) (node (lf 5838659603) (lf 35737953542169) (lf 1843423) (lf 126456051843126)) (node (lf 180238) (lf 12953452704) (lf 129207851638955) (lf 180238)) (node (lf 58827026554891) (lf 4966629390) (lf 136905574121688) (lf 58827026554891))) (node (node (lf 122891) (lf 102816619585683) (lf 136904298930389) (lf 3219847)) (node (lf 963870386017198214) (lf 106115288703129) (lf 63229100089443) (lf 123158187999296)) (node (lf 160532187676712) (lf 126458200129735) (lf 16040943847) (lf 160532187676712)) (node (lf 3288703019) (lf 1522279351851835410) (lf 139104597410012) (lf 3288703019)))) (node (node (node (lf 13355786375) (lf 131403519221931) (lf 14564368533) (lf 3260709)) (node (lf 1812127763) (lf 16443154581) (lf 122060556288154) (lf 126454038577176)) (node (lf 1269787) (lf 102816283967642) (lf 131407143297191) (lf 133056342933606)) (node (lf 100617059360903) (lf 7181279307) (lf 133605831098546) (lf 100617059360903))) (node (node (lf 1138699) (lf 11215841098488869093392) (lf 8191327264458147414166) (lf 3350935)) (node (lf 86321931657363) (lf 101167352135846) (lf 14832803997) (lf 136349911810076)) (node (lf 121506840682651) (lf 35738221912093) (lf 1925227) (lf 121506840682651)) (node (lf 12416524455) (lf 15906480331) (lf 136905641074869) (lf 12416524455))) (node (node (lf 95117487743115) (lf 63225878470707) (lf 66526963769417) (lf 3309929)) (node (lf 5838921751) (lf 66524816023577) (lf 6510313560) (lf 136351656640566)) (node (lf 123705863938201) (lf 1745097) (lf 1062978719843958954) (lf 123705863938201)) (node (lf 102816082665643) (lf 6510223433) (lf 136904768684216) (lf 102816082665643))) (node (node (lf 3154239495) (lf 837769598330101906) (lf 123709622395033) (lf 102264245534736)) (node (lf 396330512580509704) (lf 136902151184553) (lf 15705358563) (lf 138551351017536)) (node (lf 12081004712) (lf 5436416071) (lf 1990771) (lf 12081004712)) (node (lf 7315365933) (lf 14295916691) (lf 3162371) (lf 7315365933))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 1089988771796639890) (lf 3285391)) (node (lf 95667109314694) (lf 3825639475) (lf 9150593986187708924056) (lf 128652524994576)) (node (lf 101715631349909) (lf 9150449853405299277976) (lf 57181517660230) (lf 133055269191766)) (node (lf 30239724199943) (lf 14027399367) (lf 63779392733266) (lf 30239724199943))) (node (node (lf 13355901063) (lf 792729753094504590) (lf 48934106587159) (lf 3309863)) (node (lf 10134659219) (lf 31339772698647) (lf 53332555767837) (lf 138548666662936)) (node (lf 3959644171) (lf 35738222026805) (lf 1071983720075411622) (lf 136355146301546)) (node (lf 1035923583082487942) (lf 15772246155) (lf 68727597867093) (lf 1035923583082487942))) (node (node (lf 5033385995) (lf 97318524493969) (lf 53332287348821) (lf 3211591)) (node (lf 1237015) (lf 35737953558581) (lf 123709890928797) (lf 123156980039726)) (node (lf 990879889489084556) (lf 35738154893360) (lf 58830449360938) (lf 990879889489084556)) (node (lf 15637881001) (lf 14832738445) (lf 66528305946681) (lf 15637881001))) (node (node (lf 1171471) (lf 11289920815357093109778) (lf 119311441764505) (lf 3342701)) (node (lf 100615582834823) (lf 136901614297269) (lf 123709890961569) (lf 126456320278586)) (node (lf 123705863905425) (lf 6912811079) (lf 1639370194860736556) (lf 123705863905425)) (node (lf 102816082649227) (lf 123709085524113) (lf 68727262117948) (lf 102816082649227)))) (node (node (node (lf 1105927) (lf 26941189316623) (lf 7852433491) (lf 3211529)) (node (lf 7674566190327676371080) (lf 4094074901) (lf 14832787611) (lf 138548129792016)) (node (lf 119309428072601) (lf 33539064422427) (lf 131407277777123) (lf 128657893703776)) (node (lf 10847144907794660253702) (lf 14564335817) (lf 134706483716307) (lf 10847144907794660253702))) (node (node (lf 84122371432583) (lf 1071952929991475342) (lf 48384350765078) (lf 3211569)) (node (lf 12013723795) (lf 30790016876566) (lf 68725718491165) (lf 105563585773596)) (node (lf 102814874558603) (lf 33539064504349) (lf 1621353597059530792) (lf 2064508)) (node (lf 3825541159) (lf 6241755211) (lf 139104933028083) (lf 3825541159))) (node (node (lf 11476787339) (lf 797232803100295312) (lf 53332287348761) (lf 3277139)) (node (lf 5838675991) (lf 66524816023607) (lf 139103053717661) (lf 105565330604086)) (node (lf 1745010702) (lf 106115288670369) (lf 130307900137643) (lf 1745010702)) (node (lf 58827831877675) (lf 5369315398) (lf 66527433523256) (lf 58827831877675))) (node (node (lf 139279) (lf 102816485367955) (lf 136903762043081) (lf 3342709)) (node (lf 118209782145159) (lf 101717107875993) (lf 1013431976446263456) (lf 136351925076026)) (node (lf 1008894837687255184) (lf 127008023060679) (lf 139104127393965) (lf 1008894837687255184)) (node (lf 1053937981860438154) (lf 63227757764691) (lf 16980541676) (lf 1053937981860438154)))) (node (node (node (lf 4764852231) (lf 26391433494542) (lf 16443416787) (lf 3178789)) (node (lf 7674638256168252833928) (lf 16443154611) (lf 122060556353738) (lf 105563317338136)) (node (lf 7969822186296669536392) (lf 32989308600346) (lf 128108608413863) (lf 138553498501216)) (node (lf 127005338443943) (lf 14564270217) (lf 134156727894226) (lf 127005338443943))) (node (node (lf 110511187435657) (lf 35737416622097) (lf 118211661586583) (lf 3178809)) (node (lf 14161436819) (lf 101717107859607) (lf 16980386013) (lf 128653330300956)) (node (lf 12550627467) (lf 68723570860061) (lf 136904835670185) (lf 12550627467)) (node (lf 7046832169) (lf 7315628109) (lf 139104664576181) (lf 7046832169))) (node (node (lf 13624500363) (lf 63225610018867) (lf 66526963769429) (lf 3342691)) (node (lf 47832446984211) (lf 66524816023605) (lf 15101321431) (lf 128655075131446)) (node (lf 1745010702) (lf 106115221553312) (lf 1071986469458690250) (lf 1745010702)) (node (lf 58827831861259) (lf 1712209) (lf 136905574121656) (lf 58827831861259))) (node (node (lf 3154239499) (lf 133603213631667) (lf 123709622493337) (lf 83572547584016)) (node (lf 963870385950048390) (lf 136902151184565) (lf 194620672491619) (lf 128655746220096)) (node (lf 1417385) (lf 117661167575174) (lf 16040943791) (lf 1417385)) (node (lf 4094009387) (lf 14430150867) (lf 139104597410012) (lf 4094009387)))) (node (node (node (lf 10134610055) (lf 131403519221927) (lf 16443482325) (lf 3309861)) (node (lf 3422740499) (lf 1098979476296319124) (lf 120960373571738) (lf 128653061865496)) (node (lf 1946378259) (lf 12550815914) (lf 1071984270166999238) (lf 136354877866086)) (node (lf 127005875364007) (lf 7181262859) (lf 2007157) (lf 127005875364007))) (node (node (lf 1812062219) (lf 11215908654132547092496) (lf 999917878962176150) (lf 3178821)) (node (lf 99516339658901) (lf 101167352135830) (lf 16980353229) (lf 138548935098396)) (node (lf 121506840682645) (lf 68723839311917) (lf 59930565173291) (lf 121506840682645)) (node (lf 15637749927) (lf 13758980237) (lf 1117027414004367540) (lf 15637749927))) (node (node (lf 95118293082253) (lf 63225610002451) (lf 53332287234073) (lf 3342697)) (node (lf 47832446984199) (lf 94300641405253634983526424) (lf 6510313552) (lf 138550679928886)) (node (lf 106113677893777) (lf 1745101) (lf 1071985919098699946) (lf 106113677893777)) (node (lf 96218878664843) (lf 6510223377) (lf 2072701) (lf 96218878664843))) (node (node (lf 385039) (lf 1089973376620331187) (lf 136904298930329) (lf 105562780467216)) (node (lf 396347555212083220) (lf 136902151184537) (lf 16242229475) (lf 123159664394326)) (node (lf 1368103) (lf 5973286983) (lf 64329148555347) (lf 1368103)) (node (lf 11879686315) (lf 16309215443) (lf 3187075) (lf 11879686315))))) (node (node (node (node (lf 1204359) (lf 15906218125) (lf 1744981) (lf 3293443)) (node (lf 360314359609671688) (lf 4094074931) (lf 14967087315) (lf 1179664)) (node (lf 119307817394325) (lf 1531963) (lf 57181517660198) (lf 136353804124246)) (node (lf 56628540203047) (lf 14564270279) (lf 63779392733234) (lf 56628540203047))) (node (node (lf 13356032135) (lf 1071953480082866342) (lf 48934106488855) (lf 3244331)) (node (lf 12013707411) (lf 30239992635415) (lf 68725987057741) (lf 95667980976156)) (node (lf 10404224881745549475850) (lf 35738222026797) (lf 1908841) (lf 138554169589866)) (node (lf 1035927981128999046) (lf 128656552321162) (lf 68727597867061) (lf 1035927981128999046))) (node (node (lf 11476770955) (lf 106114751783057) (lf 66526426882133) (lf 3244363)) (node (lf 1677910035) (lf 66524279136309) (lf 139103322218701) (lf 1425454)) (node (lf 990878240020267148) (lf 4362567736) (lf 131407546245347) (lf 990878240020267148)) (node (lf 1400875) (lf 15906480269) (lf 66528238960728) (lf 1400875))) (node (node (lf 1140973579) (lf 102816619602099) (lf 123709622509769) (lf 3285391)) (node (lf 118207768879239) (lf 106115288719529) (lf 1013431976714764496) (lf 128655343566906)) (node (lf 123708011454617) (lf 6912925767) (lf 1639378441399271468) (lf 123708011454617)) (node (lf 129205167055019) (lf 123159329734856) (lf 68726725247036) (lf 129205167055019)))) (node (node (node (lf 1006706695) (lf 216198623455920142) (lf 7852499029) (lf 3277077)) (node (lf 7674638247921714299016) (lf 7852236853) (lf 14832722075) (lf 85772107743256)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 128108608643271) (lf 1835104)) (node (lf 10847144912192706764806) (lf 15638077641) (lf 134706483716275) (lf 10847144912192706764806))) (node (node (lf 92918464454791) (lf 1450033) (lf 48384350666774) (lf 3162419)) (node (lf 14161207443) (lf 30239925518358) (lf 12839492372788570325020) (lf 117658213859356)) (node (lf 10537361547) (lf 68723570860085) (lf 1621361843598065704) (lf 136355683172466)) (node (lf 7046766631) (lf 7315497035) (lf 136905641320661) (lf 7046766631))) (node (node (lf 13624270987) (lf 864788446778294416) (lf 66526426882121) (lf 3342675)) (node (lf 47832447000599) (lf 66524279136297) (lf 139103053652125) (lf 117659958689846)) (node (lf 213014) (lf 12953518256) (lf 131407411962059) (lf 213014)) (node (lf 32438747488267) (lf 5369315342) (lf 136905641238745) (lf 32438747488267))) (node (node (lf 3154255887) (lf 133603213615283) (lf 119311441666201) (lf 3252619)) (node (lf 963853893275631750) (lf 136901614297257) (lf 1013430876934635680) (lf 138550948364346)) (node (lf 1008911880453062808) (lf 118210990497927) (lf 130307833036972) (lf 1008911880453062808)) (node (lf 1053944578930204810) (lf 63227757748243) (lf 16980541660) (lf 1053944578930204810)))) (node (node (node (lf 2617434119) (lf 25841342136334) (lf 14832836821) (lf 3195173)) (node (lf 1204243) (lf 12416622741) (lf 999920077649821850) (lf 117657945423896)) (node (lf 7969822190145161576584) (lf 32438948806682) (lf 131407143526599) (lf 128658296356966)) (node (lf 100616656707719) (lf 15638012041) (lf 134156727894194) (lf 100616656707719))) (node (node (lf 900812294115631238) (lf 35737416605713) (lf 122609976533143) (lf 3211577)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 15101304989) (lf 1277980)) (node (lf 837755303000948874) (lf 35738221977629) (lf 128108541313192) (lf 837755303000948874)) (node (lf 7046897705) (lf 14027432139) (lf 139104933028053) (lf 7046897705))) (node (node (lf 7453250302387237781643) (lf 63225878454323) (lf 53332287332377) (lf 3178857)) (node (lf 3691175943) (lf 35737953443865) (lf 1827031) (lf 1490998)) (node (lf 88521223381137) (lf 178126521466952) (lf 1071986469458690218) (lf 88521223381137)) (node (lf 10994736874783114616842) (lf 6510223437) (lf 136905573990584) (lf 10994736874783114616842))) (node (node (lf 3154239495) (lf 133602945163411) (lf 136903762026649) (lf 85771570872336)) (node (lf 1253401) (lf 136901614280857) (lf 194621209395299) (lf 1572928)) (node (lf 1482921) (lf 126457260597382) (lf 16040911023) (lf 1482921)) (node (lf 4094042157) (lf 133605092925651) (lf 1958111) (lf 4094042157)))) (node (node (node (lf 11208351879) (lf 96218744414351) (lf 14832803989) (lf 3326245)) (node (lf 5570224147) (lf 1499191) (lf 122059885199514) (lf 1245208)) (node (lf 1946378251) (lf 12550815898) (lf 1071984270166999206) (lf 138553901154406)) (node (lf 127005338427527) (lf 1486246156249423882) (lf 68727597867123) (lf 127005338427527))) (node (node (lf 2885804043) (lf 106114751783085) (lf 999917878962077846) (lf 3227973)) (node (lf 117108525703317) (lf 101167352037526) (lf 14832738461) (lf 100067235512366)) (node (lf 720662262378037388) (lf 68723839311901) (lf 59380809351242) (lf 720662262378037388)) (node (lf 12416589993) (lf 14832771277) (lf 1135041812513849524) (lf 12416589993))) (node (node (lf 112710479126669) (lf 63225878437907) (lf 66526963769369) (lf 3195245)) (node (lf 84023517546404981246148614) (lf 94300641436780481642561560) (lf 6510280784) (lf 105565599039546)) (node (lf 123705863938193) (lf 14228750536) (lf 1941613) (lf 123705863938193)) (node (lf 129204361732267) (lf 53331750395921) (lf 68727329235005) (lf 129204361732267))) (node (node (lf 96216999387275) (lf 1089971177462849682) (lf 136903761928345) (lf 117657408552976)) (node (lf 396347555212083208) (lf 136901614182553) (lf 16242262243) (lf 126458199326806)) (node (lf 30239724216359) (lf 7047028807) (lf 64329148555315) (lf 30239724216359)) (node (lf 11611234445) (lf 14430134419) (lf 3195139) (lf 11611234445))))) (node (node (node (node (lf 1204363) (lf 1433647) (lf 5973385299) (lf 3326211)) (node (lf 88520417992841) (lf 4094107701) (lf 14967087307) (lf 133050571571216)) (node (lf 101715094446217) (lf 33539064487979) (lf 57181517430822) (lf 138552827412566)) (node (lf 56628003266567) (lf 15638012103) (lf 63779392602162) (lf 56628003266567))) (node (node (lf 7305658333200028598407) (lf 1071953480082866318) (lf 47834326425623) (lf 3309867)) (node (lf 14161191059) (lf 30790016974886) (lf 53332555702301) (lf 100066027552796)) (node (lf 102814874558611) (lf 35738222026781) (lf 66527500755017) (lf 1982578)) (node (lf 1384489) (lf 1679437) (lf 13724918087124272185396) (lf 1384489))) (node (node (lf 13624254603) (lf 106114751766673) (lf 53332287348809) (lf 3342667)) (node (lf 1677910023) (lf 35737953558569) (lf 123709890863261) (lf 136351119769646)) (node (lf 990879889489035404) (lf 4362567728) (lf 131407546245291) (lf 990879889489035404)) (node (lf 32438747504683) (lf 5436432399) (lf 66528238960696) (lf 32438747504683))) (node (node (lf 1140973575) (lf 100617462112403) (lf 136904298930391) (lf 3277173)) (node (lf 118209782161559) (lf 106115288719513) (lf 1013431976714764448) (lf 1523770)) (node (lf 123708011454609) (lf 5839052807) (lf 139104127639757) (lf 123708011454609)) (node (lf 129204361715851) (lf 114912656949392) (lf 139104664527069) (lf 129204361715851)))) (node (node (node (lf 1543626759) (lf 26391433527334) (lf 14564368595) (lf 3211543)) (node (lf 7674638256168252850316) (lf 12416622771) (lf 14967005387) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 32989308665898) (lf 131407277777095) (lf 133055940280416)) (node (lf 100617059377319) (lf 14027399305) (lf 134706483585203) (lf 100617059377319))) (node (node (lf 110510650499207) (lf 35737416622125) (lf 47834259308566) (lf 3277107)) (node (lf 12013756563) (lf 101717107957927) (lf 15101305045) (lf 123155772080156)) (node (lf 12550643867) (lf 33539064438813) (lf 136904835915977) (lf 138555109113976)) (node (lf 3825606697) (lf 6241787981) (lf 136905641320629) (lf 3825606697))) (node (node (lf 11476885643) (lf 1466419) (lf 48934106505241) (lf 3244381)) (node (lf 3691175955) (lf 66524279136281) (lf 9298167940976408625308) (lf 123157516910646)) (node (lf 213006) (lf 12953518240) (lf 131407411962027) (lf 213006)) (node (lf 58827831894059) (lf 5369282574) (lf 136905641107641) (lf 58827831894059))) (node (node (lf 3154239499) (lf 133602810945683) (lf 136903762043033) (lf 3187075)) (node (lf 963870386017198226) (lf 136901614297241) (lf 1859683) (lf 117660629778496)) (node (lf 1008911880453062800) (lf 127008023044231) (lf 138554371571884) (lf 1008911880453062800)) (node (lf 1417261) (lf 1522263958689046546) (lf 16980476124) (lf 1417261)))) (node (node (node (lf 11208302727) (lf 97318524510375) (lf 16443449557) (lf 3227941)) (node (lf 1812111379) (lf 16443187381) (lf 122060556353690) (lf 123155503644696)) (node (lf 7969822190145161560200) (lf 102816351084699) (lf 131407143526567) (lf 1884262)) (node (lf 127005875314855) (lf 1663051) (lf 134156727763122) (lf 127005875314855))) (node (node (lf 900812294652502150) (lf 35737416572945) (lf 999917878962176198) (lf 3309881)) (node (lf 10182981059645553156114) (lf 828762948696850582) (lf 16980353237) (lf 133051376877596)) (node (lf 1286173) (lf 68723839311925) (lf 136355079848104) (lf 1286173)) (node (lf 11879653543) (lf 14832738507) (lf 139104933028021) (lf 11879653543))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 66526426865689) (lf 3211625)) (node (lf 5838659591) (lf 66524816023593) (lf 1843297) (lf 133053121708086)) (node (lf 106113677893785) (lf 1679561) (lf 1071986469458493610) (lf 106113677893785)) (node (lf 10994736881380184383498) (lf 5436448785) (lf 1121530463204868280) (lf 10994736881380184383498))) (node (node (lf 122887) (lf 133603213598867) (lf 136904298930377) (lf 100065222246416)) (node (lf 48929945346057) (lf 106115288604825) (lf 133606435250403) (lf 136352327729216)) (node (lf 1482925) (lf 1646665) (lf 131407344877742) (lf 1482925)) (node (lf 7315267629) (lf 16309199059) (lf 1949918) (lf 7315267629)))) (node (node (node (lf 13355835527) (lf 131403384971431) (lf 16443416725) (lf 3162407)) (node (lf 3422773267) (lf 31339772796967) (lf 1810525) (lf 133051108442136)) (node (lf 3959660571) (lf 12550750362) (lf 1044962122311188646) (lf 1917034)) (node (lf 127005875298439) (lf 15772262603) (lf 66528306159701) (lf 127005875298439))) (node (node (lf 5033287691) (lf 97318524526737) (lf 999917328870719638) (lf 3293509)) (node (lf 954862087250813074) (lf 100617260679318) (lf 16980353181) (lf 102266258800686)) (node (lf 8117288054694580748428) (lf 1581121) (lf 59380809351210) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 15906513101) (lf 1135043461982617780) (lf 15637815465))) (node (node (lf 918828891648401546) (lf 11289668611578937106450) (lf 123709622509781) (lf 3244397)) (node (lf 100615582834835) (lf 106115288719541) (lf 123710025212065) (lf 117660227125306)) (node (lf 123708011454621) (lf 1630279) (lf 68726792478797) (lf 123708011454621)) (node (lf 102815948431499) (lf 53331750363153) (lf 68727262249052) (lf 102815948431499))) (node (node (lf 96216999387271) (lf 1089973376486105234) (lf 8265118743802991411352) (lf 123154966773776)) (node (lf 88520954929301) (lf 9150449853405433594024) (lf 1892455) (lf 128657222615126)) (node (lf 56628003282983) (lf 7047094345) (lf 64329148424243) (lf 56628003282983)) (node (lf 15906218155) (lf 133605092909203) (lf 3227907) (lf 15906218155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd72398c3fb086d 0x1a410847338716 0x1c3422e869c8e6b 0xc7239cc7290e6f) (w 0x13dc28d473b8232 0x11b6236835c8e7b 0x1cca39fc2c10575 0x7941154733876a)) (q (w 0x38c0cc82bc8e83 0x1d16139831a8e87 0xaea3a3c3270d69 0x39421e47498186) (w 0x1c5c0cb86d48e97 0x1d3e0e782108e9b 0x223a8c44909b9 0x19bc316475384ee))) (q (q (w 0x5c413086130c5b 0x1d5616582a684c3 0x10f23abc2970b7d 0x10f23acc3830716) (w 0x5423adc5f70a32 0xa3c13c475d8192 0x1d860ff85ea8ebf 0x1cca3b1c3290689)) (q (w 0x125c27384e9081e 0x14723b2c4d10932 0x11bc2ec47678336 0x1dae2d585968ed3) (w 0xab23b6c2f102f1 0x4b4004476f861a 0xb9c1a747718252 0xd5430486408ee7)))) (q (q (q (w 0x13041ae47758c3a 0x80c1a84777898a 0xbdc3b647798bde 0x118e231846c8ef7) (w 0xc42236c19b0449 0x2a4079477d849e 0x1dfe11e835081e7 0xd723c0c19b057d)) (q (w 0x112436c47838976 0x1c423c2c6cf0d9a 0x1e1e36786f10596 0x5c431a86710c29) (w 0x1e2611e81788c6b 0x186413186030c5d 0x18be31d83548c07 0x18260b886090c39))) (q (q (w 0x175230ec0490455 0x9043c4478b8b56 0xd340fd831a8f13 0x1e3e027831a8f1b) (w 0x78c0044791863a 0x8923cac6c30f27 0x7942ab479783ca 0x1e6e2d585948f33)) (q (w 0x14823cec5ab0ba1 0x8aa3cfc19b0aea 0xc9c35d47a18336 0xcf41a347a38652) (w 0xb6e31a82da8f4b 0x17d40f1861d063d 0x18d614880c08c3b 0x1e9e0c782410451))))) (q (q (q (q (w 0x1ea6371811f0d61 0xaea3d5c2650635 0x1b1a3d6c0df04e2 0xc4a360c6c10892) (w 0xc023d7c333039e 0xd223d8c17302ee 0x12c04447b38466 0x5dc17f47b5808a)) (q (w 0xa3c18e42ff82e6 0x1ee633785f88f6f 0x1eee0b880010c26 0x17220e4c1c903a2) (w 0x73c10a41d18b3e 0xd61c980348f7b 0x17e62fd85f90001 0x7b22fdc59d0b0d))) (q (q (w 0xb2c35047bf83f6 0x61410a47c18592 0x1f160c285088f87 0xd223e3c4a90bbd) (w 0x166c2f647c98596 0x1e0e25b87828f97 0xff424e47cd8926 0x105c2dd47cf8262)) (q (w 0x1f4e06482a88fa3 0xc7a3eac2930bd9 0x127c3e547d78916 0x1f6e09884968fb3) (w 0x100a3eec2590621 0x19bc32447df8826 0x1f862cd85c88c93 0x17b23f1c5250a05)))) (q (q (q (w 0x8cc34247e58b6a 0x1bda3f4c6c50fcf 0xfec24e47eb859e 0x1fbe271843a8fdb) (w 0x1aaa3f8c4b106b9 0x9421f47f38666 0x10541ae47f58042 0x1fbe3f784968fef)) (q (w 0xd723fcc3850875 0x11941ae47fb882e 0x11dc1ae47fd88be 0x1ffe12782be88ef) (w 0x16f2181c1730605 0x20062e885d9052e 0x1722401c4af0fe1 0x70c29a480588a2))) (q (q (w 0x68a403c5d10baa 0x202e15d88098372 0x1ee431d480d857e 0x13e231dc3550002) (w 0x1eea3dcc5750ae6 0xc02407c25104ae 0x20461a8834f037a 0x139a409c273057d)) (q (w 0x120440ac4eb077a 0x174a40bc35706b6 0xaac28282c10a4a 0x206e13983209033) (w 0xae240ec2e5069d 0x207e0ba82df0346 0x139a3bac77502e1 0xdca410c4e90716)))))) (q (q (q (q (q (w 0x9cc18e4823870a 0x209e1fd843a904b 0x20a625d839f0931 0x164a3a5c4630e95) (w 0x20ae1fb84970836 0x1752416c4b30bd9 0x10fa417c5d10386 0x1a433b47f98ff2)) (q (w 0x180c0b846bd8d7a 0x3a407580088c07 0x20ce08c814c9063 0xede24e83b7092d) (w 0x166241ac0cb0299 0x99c15d483784e6 0x20ee2ce85c89073 0x125c24980510749))) (q (q (w 0x20fe19e8344907b 0x2106149858f0b75 0x1394273815d07cd 0x1622421c35b06b2) (w 0xc82422c543061a 0x55c1a745518aa2 0x11e4239835c908f 0x11c623884769093)) (q (w 0x53a23bc2930635 0x47c0a6484b80d6 0x213e1f9835c909b 0x154a428c07b029d) (w 0xe8c2ad48538ace 0x215e035815090ab 0x53242cc0d90859 0x217608c885b81b2)))) (q (q (q (w 0x206a02ac05700a9 0xf6426e481b83d2 0x2186124835290bf 0x10b2431c49f09b1) (w 0x12a426c486586ca 0x21a617582bc90cf 0x19041aa486b832a 0x542436c3d50c83)) (q (w 0xd9442c486f80c6 0x21ce0b184ea90e3 0x10da43ac0d902a1 0xb3c154487786ea) (w 0x8c21d4879819a 0xb4046487b886e 0x21de43d8876805b 0x139243ec2ed0bb1))) (q (q (w 0x840d1487f88ce 0x10a2440c2b90576 0xb9415c488386ca 0x221e0cb851c910b) (w 0x22262d782690b29 0xd52445c5710bed 0x364154463d8c7a 0x223e17482bc911b)) (q (w 0x1362448c5ab0bd1 0x12c424948938882 0x1e0c4484895873e 0x22660dd8534912f) (w 0x166c2f1489b8bb2 0x16bc1348596913b 0xd5631f8354913f 0x164c2cc82930b7d))))) (q (q (q (q (w 0x22863fa82bc8c7f 0x14b2451c2d90689 0x22962818509035a 0x124a453c5ab0bd5) (w 0x4cc24e48a9882a 0x22b62a684929157 0x13aa457c49f09b5 0x17da458c4e9082a)) (q (w 0xd7c1e748b389a2 0x1ac0a880c3087a 0xaec01082b8916b 0x18d60528634916f) (w 0x21fa3f6c4d50fd9 0x38c435487f89a6 0x210e261884290d7 0x23f7c4d50fdd))) (q (q (w 0x181c00046058c0a 0x17f62fe80008c0f 0x22ffc5ff0001 0x184c0b840018c02) (w 0x184e30a81708c03 0x5c230ac61702e1 0x186c0b846178c32 0x1866337861e82e3)) (q (w 0x17f230dc6710cb9 0x19c430945fd8ce2 0x17fe33685fe8c27 0x18f230ac66d0c29) (w 0x1994000461f8cda 0x185e33286168003 0xd52302c6510c09 0x18e430343558ca2)))) (q (q (q (w 0x18e620988408c0f 0x1d7a31ec3bf0ad9 0xc9c1a246518562 0x149c29487748cbb) (w 0x19b602781ea8ccb 0x19be00280ad1019 0x17da338c0b10639 0x181431848418aee)) (q (w 0x165420985988c63 0x35c06886069173 0xcec30448bb82a2 0xd9c1b0863a917b) (w 0x23060cf82bc917f 0x13a2461c6070ca5 0x231626383e102ba 0x1932463c1190285))) (q (q (w 0x16ac2f648c98c0e 0x233616785c89197 0x21d239fc24f0e7d 0x6dc15c48cf80d6) (w 0xfec1da849291a3 0x234e25884d110fe 0x160a46ac36f087d 0x3240a648d789e2)) (q (w 0x1144065842a91b3 0x2376061843c91b7 0x160a46fc01d0011 0x181c32d48e18b36) (w 0x158c1aa866091c7 0x195c295466183f2 0x1ac0a548e58c26 0x239e05480088297))))))) (q (q (q (q (q (q (w 0x212a474c3e90855 0x47c42548eb8232 0x23be1b283ce91db 0x542478c4d109cd) (w 0x2cc33748f38196 0x23d6127831c8cdf 0xb9c42348f78232 0x23ee00f843e91f3)) (q (w 0xd721b4c64306d1 0x198a321c4cb099a 0x65c43448fd8c12 0x23fe0fc856290d3) (w 0xc722b1c65f0ac5 0xdac28d465f8526 0x1cf62b8873c8a37 0xd9c216800f07a1))) (q (q (w 0x15c427b85529203 0x241611683469207 0x241e2d883f50b25 0x1652484c7cb0b91) (w 0xeac1e5490b8b66 0x3c303490d875e 0x243e1e783cb007e 0x10a4216809d07e1)) (q (w 0x24461dc83a4813b 0x12b630f864f0959 0xe7230fc4d50bed 0x193e1e783cb007e) (w 0x53a489c3bb0115 0x3ac46a4915878e 0x245e061814c91ab 0x1fb248cc35f0879)))) (q (q (q (w 0x1c4303491b825a 0x148c1c3851c923b 0x2486097831c923f 0xc7a491c36f0879) (w 0x2e405a49258256 0x12640588402924f 0x24ae19483469253 0x19c22e1c5c30bc5)) (q (w 0x78418f46718166 0x24be1f48586925b 0xe5c24c4931849e 0x24d606181509267) (w 0x2c449bc3a50931 0x24e641e8403000e 0x136a49dc2730571 0xb041a2493d8952))) (q (q (w 0x12f425c835c927f 0x250e2cd85d29283 0x189630a862503a9 0xd324a2c36d0879) (w 0xa3c13f494785d2 0x10f24a4c2bf057a 0x17524a5c36b08d6 0xd1426c82c10882)) (q (w 0xfb4068842e929b 0x11ac230835c929f 0x254e22084dc92a3 0x248a28dc52f0a35) (w 0x11d41ae492381d6 0xa4c2de495588fa 0x256617d835292af 0x17524adc4a509b5))))) (q (q (q (q (w 0x24a4249495d8b7a 0x257e2b485ee9253 0x5424b0c2fb0bb1 0x125a042c08501ee) (w 0x15ac2f740f78252 0x1094068890e92c7 0x6e415981a0921f 0x68621e851f0042)) (q (w 0x25962db82e30ba5 0x17624b3c6591149 0x214a0d0c36b0342 0x16dc2f64853873e) (w 0x25ae2b385ee92d3 0x25b618f80af04f9 0x15c427d496f8636 0xd641c6880092e3))) (q (q (w 0x25d613882be92e7 0xb8c2ea497781d2 0x25ee132831c92f3 0x25f629a81750b79) (w 0x25e24bfc0231045 0x78418d49798b5e 0x24fc15d41e184e6 0x260e20085989303)) (q (w 0x26161e083b90925 0x2302448c4bb1121 0x26144a848c181c6 0x165a4c3c3fb09aa) (w 0x22424c4c5af04da 0xd12448c951130e 0x16c0444987866e 0x263613988809317)))) (q (q (q (w 0x18aa4c7c1bf0a69 0x201a309c2390c26 0x17aa315c3590b6a 0x1f941ae49918ad2) (w 0x264e1c685d08fcb 0x26560a7811d1175 0x17c24cbc9410931 0x16742f149998c72)) (q (w 0x14a40c085049337 0x267e08c814e933b 0xd3a4d0c28304c1 0xba41a749a382b6) (w 0xd5433485a6934b 0x19a6099881a8b4f 0x269e1ff80e90875 0x3da4d4c5ad0b25))) (q (q (w 0xbf42ec40f78802 0x15b24d6c5311357 0x93c15c49af86b6 0x26ce2db85d49363) (w 0x17b24dac5b70bd5 0xbe42ec49b78b66 0x26ee10185ea9373 0x16f24dec22d0699)) (q (w 0x27062e989bf882e 0x224e1c3bb00bd 0xc7a056c021015a 0x71410849c583c6) (w 0x2726234843c938f 0xc824e5c2d90db1 0x13dc2ad49cd83ca 0x27461ed84da939f)))))) (q (q (q (q (q (w 0x274e09081230c0d 0x178a4c3c2d3130d 0x275619b83450512 0x275e11782310c01) (w 0x276619182d10689 0x276e117823102e1 0xc7a4eec3db0ced 0x103c2c949df825e)) (q (w 0x1fc114440f882e 0x278e0f2831e93c3 0x1fc24f2c4f7081d 0x1efc11547f1882a) (w 0x9b418d47bf8452 0x92417b835293cf 0x27ae178834e93d3 0xc724f6c24706a1))) (q (q (w 0x16bc2ca49ef84ee 0x7c21e49f184da 0xc7c057831a93e7 0x27de3c1849693eb) (w 0x201a4fcc17b0425 0x9f24bec80112fa 0x6c00449fb8526 0x105424b49fd8156)) (q (w 0x2ac00449ff86ba 0x164c14982789403 0x15842f04a038b32 0xdd61c28374940b) (w 0xff4503c43f0876 0x282e1fd85989413 0xfec2c982930b31 0x7ce0f987ba941b)))) (q (q (q (w 0xfec50682790b31 0x27fe1db89fe941f 0xd1a508c19b0579 0xf042b74a13864e) (w 0x285e29a85d2942b 0xaea50cc36b06b9 0x68c0ba81b904fe 0x5fc3dd4a1b9292)) (q (w 0x964153417f830e 0x287e14985ea943b 0x28861c883870879 0x10fc21d801f06e9) (w 0x7400f852286eb 0x10ec1b589fe803f 0x15f42f049ff887e 0x80c2b6457d8a7e))) (q (q (w 0x26c2511c34d0bd6 0x26c6107830f02f6 0x83a512c4110805 0xcb41874a2782f6) (w 0x5ec3ff425184a2 0x1ffe2788584865b 0x17b2514c5670bd5 0x12142f647d78fae)) (q (w 0x1f5c2a385f71457 0xe442e9875f0bd6 0x164c0598a2906ba 0x1f5e20785ab0b2a) (w 0xa3c514c99102f1 0x16543eb85d5105e 0xee42ad47d78b56 0x1f0c38b4a2d8aaa))))) (q (q (q (q (w 0x1b40a84a2f8daa 0x28be03d8a2e9463 0x324519c07b02a1 0x28de0c28212946b) (w 0x28e639588670d69 0x53a51dc0d90855 0x12c424c4a3d80c6 0x21d251fc4d1073e)) (q (w 0x1ec1e64a4180f6 0x291608f86b49487 0x21443624a478dce 0xf42525c1191493) (w 0x293e38b8a4d86ca 0x189a528c329061d 0x12446f4a538c0a 0x237e4fa8227044a))) (q (q (w 0x106c2dd4a55863e 0x29662f78a578bd6 0x296e0cc80e3057d 0x29762ca88b90ead) (w 0xdca21cc3fd0871 0x13dc2914a5f923e 0x6f40dc822494c3 0x15a452b895e94c7)) (q (w 0x12741db83a494af 0x299e1e0856c94cb 0x1d84534c5ed0bd6 0x18e424585ec94d7) (w 0x8ac0ee87be94db 0x7742b4855494df 0x76418f4a718ae6 0x29d62b985f694e7)))) (q (q (q (w 0x165253bc28f0635 0x11743464a798f72 0xa3c15f4a7b8d72 0x10ec2e7859294fb) (w 0x29fe0dc81a48b9f 0xafa540c3ff140d 0xf6c26e4a838332 0x2a1e2b88520950b)) (q (w 0x2a263db827d0639 0x299a545c1fb063d 0x299e2f685eb03ca 0x156a3a0c5730e81) (w 0x7945314a8d83ca 0x2a4617c8352951f 0x2782549c44109cd 0xf8c1ae4a958322))) (q (q (w 0xe341f243e187c2 0x841144a97877e 0x2a6e2fa8a998036 0x2a7615e82b91402) (w 0x175454fc3911131 0xd6444d4aa18ba6 0x226e55085bd082e 0x2a8e1d1812d0931)) (q (w 0xae2552c4490b91 0x13c18e4aa7842e 0x892554c29308ee 0x2aae2fa81ff0406) (w 0x2ab6114804b03d9 0x20f24e4c4d31391 0x14409a4aaf89a2 0x2ace1e984da9563)))))))) (q (q (q (q (q (q (q (w 0x137255ac2f90699 0x4bc24b4ab787a6 0xe441c2873c9573 0x2aee298851c8e7b) (w 0x17624ffc4d513fd 0x2af6297891f055e 0x2340ad804500c1 0xe261ab83890122)) (q (w 0x142255fc2e90571 0x1b043614ac189e2 0x1bac22886908d83 0x1b64228868e8d87) (w 0x2b1617485d89587 0x2b1e22484510d2d 0x2b1c350844b0e21 0x1bec22e8694958f))) (q (q (w 0x2b2e17283529593 0x2cc13f4acd8482 0x2b46149858f159f 0xf9a569c3650a0d) (w 0x1c1256ac35906b6 0xae2563cac71592 0x15d43d04ac98526 0x2b5e0cc80ec8f43)) (q (w 0x2b6621b838710ed 0x89256dc23d0699 0x2ac13f4add8096 0x17ca56fc2bd0572) (w 0xd6c26085f38ada 0x2b7656e822895c3 0x8a2571c3c500bd 0x1762572c1bf0376)))) (q (q (q (w 0x2b1a573c437070e 0x2802574c4410bb2 0x2bae18e831f03c6 0xd3a576c5750bed) (w 0x16e41ae4aef85f6 0x2bc625a87648b73 0x45a579c3e10495 0x2bd64aa82f50176)) (q (w 0x11fa232c4650fe1 0x18f23f8c35706b6 0x11c4e1463d8406 0x1cc626a87309387) (w 0x27aa3ccc5730f31 0x3ac5414af782ae 0x2be60bb8a569507 0x3c2573c46b15cd))) (q (q (w 0x2252077c0ef000a 0x12ec4b540f189a2 0x1ec63d8834c912b 0x22e645c85bf0b29) (w 0x1afa47dc01b11f5 0x6644a446bf90a2 0xc002813492d7 0x2bee179834e826b)) (q (w 0x141257ec49f092d 0xb7c1a64aff89e2 0x2c0e1ed868a9603 0x5e2582c3db0ce9) (w 0x5ec1144b079602 0xb7c0bc4b0980c6 0x68a586c2e51617 0xaf2587c27f000a))))) (q (q (q (q (w 0x66c5504b118036 0x2c5605885989627 0x14da589cb130579 0xae229bc51d123e) (w 0xa4c15d49fd93fa 0x28b42b74b178ba6 0x297c291456f8aaa 0x2c66209843a94bf)) (q (w 0x126258dc4d115d9 0x4e40b54b1d89a2 0xf161e28060963f 0xc72590c0a90639) (w 0x5dc3d5866d8cda 0x2c9625985ee9647 0x2972593c0e70575 0x65c27c4b2984e6))) (q (q (w 0x7fc18d4b2b9172 0x26340db893a965b 0x88c157831a965f 0x2cce13281789663) (w 0x2cd6395859d0e4d 0x1eac59bc2170699 0x2cee1da83a49673 0xbe459ec2410699)) (q (w 0x25f620d897c967f 0x2d060f2857314a9 0x21ea5a1c3fb0b25 0x46c3034b4587f6) (w 0x31c3034b47823a 0x2d2e09784989693 0x8aa455c3a31155 0x25c42ac4b4d80fe)))) (q (q (q (w 0x92459945598aae 0x49c18c4971848e 0x24ec01082ba969f 0x2ccc15d4b5184e6) (w 0x1fda010c021032a 0x2d4e21d843f070a 0x29a452c89af0b75 0x44a5aac297135f)) (q (w 0x745884b5781c6 0xe341c585d89623 0x9cc13285bc96b3 0x2d760cc822a96b7) (w 0x9c419080a90575 0x2d862b9855a96bf 0x2d8e4d7820314b1 0x2d962b782030aa9))) (q (q (w 0xaea5b3c3970939 0x66c15c4b6981d2 0x2bf61f48afc96d7 0xaec15e81971665) (w 0x2dbe0cb8a5e96db 0x17625b8c9c11589 0x14c45b9c5d3137e 0x5941a94b7585f2)) (q (w 0x9641544b7785ee 0xb8c176817896f3 0x15d42a381ea96f7 0x13541b94b7d83fe) (w 0x13c02987ec96ff 0x2e0e0c782bc9703 0x7644fa4b8585d6 0x2e261728178970f)))))) (q (q (q (q (q (w 0x5aa5c5c06d0e9d 0x174a5c6c2bd01c6 0x32434a4b8f8b56 0x7b4113469581b2) (w 0x1b7a5c8c003003a 0x1b325c9c6910196 0x1a5634a868f0196 0x15025cac1851439)) (q (w 0x1d3a2a0c55d072e 0x2d4c24b4b9780f6 0x2e6626a83fb076e 0x2e6e1c1838b0e61) (w 0xd945cec07b07a1 0x2e8606c82aa973f 0x84c107803d03e5 0x2e9608f88d89747))) (q (q (w 0x84a5d3c26d1215 0xb241a24ba980f6 0x2eb612b82ac9757 0x2ebe0d5828902e1) (w 0x2ec607080e50011 0x2ea24dcc5311371 0x30c5194bb3845a 0x2ede0378604976b)) (q (w 0x2ee626a80d90df5 0x1bd25ddc11f0621 0x9141a84bbd8fce 0x8925e0c167177f) (w 0x1d125e1c31b055e 0x5dc1814bc583be 0x2f1e34a814c8607 0x50a555c19b1555)))) (q (q (q (w 0x6441144bc9893e 0x2f2e034814e8323 0x22f25e6c4a106a9 0x12943324337866e) (w 0x12942508640917b 0x116622c885e979f 0x2b7a42fc4a51799 0x23d42c34bcd8af2)) (q (w 0x2f4e415835c97a3 0x62a5eac26b0639 0x2b9429b4bd7802a 0xe8c0044bd98a3a) (w 0x2f760c7817897b7 0x2f7e291802314bd 0x89a5f0c1e30635 0x7c1b94be383ce))) (q (q (w 0x2f3a5f2c91f0a46 0x12a43564be78c0e 0x2f3c2e184d897d3 0x261c1a284590c12) (w 0x2fae09185f88b87 0x2aea5f6c47b0ba9 0x18542b14abb8326 0x18562b988b28ac7)) (q (w 0xf82459c11f0d59 0x212427584e70986 0xa840a64bef918a 0x12a44e84bf18622) (w 0x55c1a846ad8d5a 0x2fd6031822897e7 0x1d9625a815f0ec9 0x2fce5f98af70f11))))) (q (q (q (q (w 0x2fde2d782f30ba9 0x19025fccac70b91 0x4645784bfb93a6 0x2ffe06a85f897fb) (w 0x1eea600c3331775 0xc241544c038242 0x2122603c14d180b 0x6cc2e34849877e)) (q (w 0x16a620585a89813 0x125a497c59b125d 0x10640a34c0b89a2 0x13a423983e0981b) (w 0x8b41a4447389ce 0x304606a8150981f 0x14b2609c329127d 0xdf6282850906fa))) (q (q (w 0xc5260ac11f0625 0xab260bc12104ae 0x1eea60cc2150292 0x306460dc18302fa) (w 0xc5418781230662 0x1eea60bc251182e 0x2faa60ec0cf01aa 0x307e3008beb8242)) (q (w 0xc3a5ffc0cf17fd 0x131c2384c21839e 0x1622263c4e909d6 0x15922d4c5850b52) (w 0x308e2a1853f075a 0x17b2612c1610121 0x1d45db4c278f06 0x30a60e3820e976f)))) (q (q (q (w 0x73c18a81490429 0xbcc17c81789857 0x30b6059827885f3 0x30be30386630ac9) (w 0x17ba618c07b0429 0x12cc27484e71092 0x30ce2d081709093 0x297a5f6c2fb17d9)) (q (w 0x8bc2e14c3589ee 0x155a61bc3291256 0x268261cc1fb0406 0x2686189830f013e) (w 0x28024a6c89d1299 0x284415c8add1532 0xa4c44d4c3b8336 0x2b7454e4c3d9542))) (q (q (w 0x30fe1608c0e953b 0x892620c0df0011 0xe444c74c0f981e 0x190a4c7c78b171e) (w 0x1e2c5c788cb0722 0x16dc2978c269887 0x22bc2f74c4592ca 0x14d41c885d4915f)) (q (w 0x221a623c9650b6e 0x9a448541c38386 0x31260bd8506910f 0x1b7a2b2c8fd0ac9) (w 0x224c2ec48b39166 0x14bc23e85d891fb 0x13c42a14c4b85de 0x313e32d837c989b))))))) (q (q (q (q (q (q (w 0x20845f7856707cd 0x13240ac85ef09d2 0x31465db89da97df 0x2b7a629c07b0421) (w 0x16dc56f4c55831e 0x11c442183e098af 0xaf2263c8c5098e 0x8540a8817b0186)) (q (w 0x58e0b1847298b3 0x1a9a239c2330e69 0x18c413147358596 0x5ec12782ac84c7) (w 0x316e419831c8c63 0x21d2571cae30289 0x233c3c24c5d80d2 0x83262fc421150a))) (q (q (w 0xc7c15e81c502f6 0x53c0a881190186 0x31860cc8a9c841b 0x832631c1e31249) (w 0x22632c6c5045a 0x319e6308c6398c6 0x31a611980690419 0x318a633cc670d8a)) (q (w 0x31ae3d68c638e86 0x31ac362806918c9 0x2a1422486f718ce 0x317e0b78c5f0f5a) (w 0x319643a8b091741 0x36442d88f70551 0x19ec33b88f78596 0x31b6599831c98d7)))) (q (q (q (w 0x2e8262fcc5f0d09 0x1b04160822902f6 0x21d40318c3f00d2 0x1b062108a850f0a) (w 0x1b0437b84491509 0x31ac34446c198be 0x5e2360c6c118d7 0x7645e14c6f83b2)) (q (w 0x31c60ec89de9787 0x31ce18f81fd0289 0xb840bc816f025e 0x317c08186c105d6) (w 0x317e43386a68d83 0xaa263ac4490596 0x112462f80d911ea 0x31d443386a710ba))) (q (q (w 0x23dc36d48f58892 0x219c39748f591ea 0x18c4437822891ef 0x5e2318c243063a) (w 0x21b426d4c7594e6 0x21d442d8077168e 0x1cbc0aa86b90952 0x23dc22184470db2)) (q (w 0x1b040aa88f50d72 0x1aac224886690db 0x317a63bc6f90dee 0x18440924c5f8892) (w 0x1bc04f81258bfe 0xaa40a8814d0306 0xb2c06c88671742 0x31da0c1c44918be))))) (q (q (q (q (w 0x1846360815510da 0x8fc59981330641 0x1f41158227031e 0x1d0c3d6800903c6) (w 0x317e599831a90db 0x1140258ab70119 0xc44358009063e 0x5ec0e282148097)) (q (w 0x170a55bc2b90642 0x8322e1c34505ae 0x7bc2e1883b0682 0x2adc1398b330d6e) (w 0x1b143d6804b00f6 0x170e08c88508097 0x8b463cc07b0419 0x21b436285c30096))) (q (q (w 0x12e22488670892 0x190263dc1ff063d 0x1ec22c8c7d932a 0x1b1426c84a3094e) (w 0x12c35d844910da 0x1cbc43386b88097 0x2ade03d8ab698ff 0x8c411789d505b5)) (q (w 0xa7407a87a5068a 0xcf4254886d0d8a 0x554025872f0d72 0x55430882db98ee) (w 0x30fc63246118d82 0xc140c186a70d4a 0x60e160844910ce 0xc74139883b0d6d)))) (q (q (q (w 0xf645f346a590ce 0x34426c84dd00e2 0x4640a6814f01ae 0x112416081830d4a) (w 0x60c43386aa8307 0x1ae20c1c72b0892 0x1bdc352c72f107e 0x1844436c2c10306)) (q (w 0x5e2308c6c102aa 0x184438646c198e6 0x2f9e48b82ba8c23 0x5ec10582290d89) (w 0x98a105c22d00c6 0x100c24d4263813e 0x5142ea89c308ea 0x2ec136829304d6))) (q (q (w 0x5144e1849a88eb 0x17644df81050b1e 0x1ec3628ae50ba6 0x5e40aa887500c6) (w 0x184421084750c22 0x28cc362447582aa 0x11d4640c1d918cb 0x11d618f831d01b2)) (q (w 0x842641c9dd09b9 0x76436286bd0466 0x11d436a4c8582f2 0x1af635e814e88eb) (w 0x1b0223ac12f08e9 0xbd417e8103025e 0x1a2a081c61108ea 0x284461e4475919e)))))) (q (q (q (q (q (w 0x1a406186c5057a 0x9cc08c814f029a 0x2f9c34282ef190f 0x2f9e17781550232) (w 0xaf40dd8c731665 0x17542e98101020a 0x21ac360410585de 0xc7c022814498e7)) (q (w 0x2d6c05e8c730012 0x1eb41328045820a 0x18445f3831d05de 0x36435341038206) (w 0x2532082c14d0952 0x216c3538be7867a 0xd943e24105820a 0x184408c81048f8b))) (q (q (w 0x216c36d41058206 0x1752082c1050232 0x32262d78c739126 0xab2645c2c30c01) (w 0xa4c6394c8d8416 0x241218190991f 0x1b1453981e302f2 0xc7c43a806300f6)) (q (w 0x324653986c48323 0xc740c8c2770321 0x492644cc8904ef 0x544649c07100ee) (w 0xc1418e827d012a 0x323c18e4c9581b2 0x2f9e5f3885b192a 0x11042154c899912)))) (q (q (q (w 0x16bc4c485d507d2 0x1ac213bc0d904ee 0xd94277817b0a46 0x253c2c482ad06be) (w 0x54464980a104b6 0xc1413b86b7029a 0x7945a6427781b2 0x322425482768d6f)) (q (w 0x1844081816f020a 0xd1c4ea89da84ef 0xcf4254894c969b 0x184413b8c898d4e) (w 0x93c44642778206 0x325641f86a6991f 0x9dc160831d191e 0x176213bc1050206))) (q (q (w 0xb1c3dd4c978a66 0xaa408e811b00ee 0xcd419c814d02a2 0x326606c831d049e) (w 0x326e0a88c8d068d 0x36464c831d049e 0x111c2164c998d76 0x326436d4c9d86c2)) (q (w 0x40c08282771933 0x4160cd8c3c8207 0x1eb400487431491 0x9de08c82ef0266) (w 0x327e3d687430f25 0x107c004802b16ad 0xbbc3d685d516b6 0x1b1403d8c5896af))))) (q (q (q (q (w 0x316618f81c5193e 0x1f40f181050455 0x327e3a18009020b 0x9de13b82ef18b1) (w 0x2262cc89316ad 0x328618d80e3009e 0x40e30882770205 0x55433d88cf0d95)) (q (w 0x18ea651c16f04ef 0x1dc652c3d50886 0x136c26c811d0236 0x12a464e814d02a2) (w 0x329e06c86f90d56 0x9de08186cb04ee 0x1eb41328c870089 0x2aa4360404585de))) (q (q (w 0x175400481bb0256 0x40407f80e30bb2 0xbbc3d682bb0572 0x9dc308816f008a) (w 0x3292022c1030cf6 0x136406b80d107b2 0xe40828c6509b6 0x12a4177827318b2)) (q (w 0x41637c81550d56 0x1b0615d8ca10639 0x11417787ad020a 0x116308810304ee) (w 0x40e33f88cf0d9d 0x36464d4105808a 0x9de38986af067a 0x98c38585610af9)))) (q (q (q (w 0xb0c0e281e502e2 0x20fc1138605058e 0x18c03b80710236 0xd1c0a8814d045a) (w 0xc1452086c504ee 0x36438986af067a 0x1bc4367810502aa 0x1e544924105808a)) (q (w 0x31a436287430012 0xbbc3d680450de2 0x19fc0b781050c22 0x14ec2c2411b808a) (w 0x276c0eb82890bc2 0x47410a86050c4e 0xaf441f814f02f6 0x30c06b80d1045e))) (q (q (w 0xc1403d8a33068e 0x9cc387824f067a 0x75c64f86c483af 0xbbc3d6871304e6) (w 0x9de061883283af 0x15f615d853b863a 0x55435782ef03ae 0x1844022811b0de2)) (q (w 0x277449e4045820a 0x4160a880d90d4e 0x1ec0828a410db5 0x5e208dc6c5020b) (w 0x11042ea8293167e 0x28421541d789b2 0x175431984410bf2 0x1e24140829305ba))))))))) (q (q (q (q (q (q (q (q (w 0x5ec0d580110452 0xab415480630076 0xcfc06c887510b6 0x75a308c5c1049e) (w 0x184435386db0952 0x55c07a811b15b6 0x1a2208dc2fb02c2 0x75e4e884d90892)) (q (w 0x184635c8b050ea1 0x12a43978b030ea1 0x55c0ebc1d70c22 0x136208dc11b02c2) (w 0x1cec42d46118892 0x189c4ee84da8c4f 0x233c33a462782c2 0x11d436d46338d4e))) (q (q (w 0x55c31386330952 0x1a1208dc11b02c2 0x2a2c1a6447587b6 0x18ce23a84da8c4f) (w 0x243c0a8479582c2 0x1ac26e8447179e 0x1e542548675160a 0xf3a3cac16102ae)) (q (w 0x243e26e8151084a 0x1e543458b0300d6 0x5e23cac04502c2 0x1a43628adb0f4e) (w 0x112439447a780c6 0x40a545c4d9124b 0x2aa602281610f2a 0xd3262cc8eb0c4d)))) (q (q (q (w 0x31645998c87836e 0x1e9c0a880c3057a 0x1b023d3c26505ce 0x2aa43d382e70f5a) (w 0x1140b087950cfe 0x1b0623986c4808b 0x11ca3cac1c503b2 0x2b9447e4473838a)) (q (w 0x1b5247ec0630f4f 0x14c42904aa990ea 0x1b1447e8aa898b3 0x1e54136817908e6) (w 0x175420d895688e7 0x11ce24f84731126 0x1e9c3cac07b0d89 0x9b40bc887500c6))) (q (q (w 0x1e9e33b80d91902 0xa4c2ea847d1281 0x5e45728b7291fb 0x28cc362886f11fa) (w 0x19dc06c8c810f4e 0xc7c6518473093e 0x11ce022816f0272 0x1e9e022849f13a1)) (q (w 0x23f606c82cb0551 0x255e37c86db0e5e 0x11ce23987a718d5 0x329c5f3826d0321) (w 0x3224365419182aa 0x122424f81550322 0x1be20c8c04508e6 0x55424481911932))))) (q (q (q (q (w 0x2a6a0c8c04508e6 0x240158113120a 0x31d4148826b138a 0x18c419e88f70882) (w 0x31dc24488f50d72 0x6444ab847302aa 0x319406c8045049e 0x23d463b429181b2)) (q (w 0x18c414886d88c63 0x64623981550322 0x644148c4890639 0x321433b4191808a) (w 0x4e418f81c5191e 0xb04022816f1946 0x11ce0c882fd05ea 0x18c66478c950d95))) (q (q (w 0x554318888d0db5 0x644160824f08e6 0x1362239c0450522 0x127c210888d0f0a) (w 0x11cc12782c1008a 0x64602282910322 0x31ca239c41b16b5 0x644239849f05de)) (q (w 0x319c3444631808a 0x1e9e0fd84d90892 0x23d62248c690d11 0x55447bca850d09) (w 0x112447a86f692af 0x55463186c512ae 0x31c436048f58322 0x714132868902f2)))) (q (q (q (w 0xc7c0aa849f0c22 0x23d417580450272 0x1b060c882710c62 0x127c36086110ded) (w 0x642360c631008a 0x18c4360816f05b6 0xa4431886c110da 0x2db444c4191808a)) (q (w 0x174c080847d057a 0x11cc0eb82e70baa 0x55c244862702c2 0x64408d82e7008a) (w 0x1160228489063a 0x1c3208dc8570cfd 0xe4423f4045808a 0x6462ea85d3082a))) (q (q (w 0x76416dc23f044d 0x1b1434a8a3288e7 0x18c6446868e8c4f 0x272c34746c191e6) (w 0x1fac349468f8f82 0x32c51947c18f82 0x90c0c782288fd7 0x16dc17a85d490db)) (q (w 0x5142b3805e91eb 0x7fc00380b903d6 0x17e46585ef04fa 0x9f431a80ab0225) (w 0xbf4417878b0b6a 0x23d40bc88f50062 0xc417e8112905f 0x1ece16087b292af)))))) (q (q (q (q (q (w 0x5e2106c233041a 0xaec4e5c2eb05c2 0x25a402f831c9537 0x5bc4ef84bf025e) (w 0x17b4244831e80bf 0x28ec36a4be783fe 0x14c427c859307d2 0x5e4220810b0ba6)) (q (w 0x16ac1368be7105e 0x7fc4b6410b82aa 0x7ac4fa496d82ee 0x16dc13e8a3b800e) (w 0x2b02631c96d14d2 0x318a633c18506ca 0x42e2fa80450216 0x15a42b38955105d))) (q (q (w 0x17d402281550216 0xcc559808c8217 0x127c3c181fb03fa 0x28ea559c5ef063e) (w 0x25543c1849b073e 0x20c559882f08fa 0x1400381310166 0x42c4da88a704fa)) (q (w 0x17d4022805f02aa 0x19b6336831a8217 0x19b2417ca410da9 0x6fc0464a3b965a) (w 0x1764079801b152e 0x255417e803112ae 0x17b40bc85b50182 0x122409883c512d2)))) (q (q (q (w 0x2cb4210831d0f22 0x17c0aa8a3b0ace 0x17e08585f5008a 0x17c079c2910bdd) (w 0x17e2fa80450216 0x28ca085ca410d95 0x17c148c6cf1772 0x152c0f5405f8d8a)) (q (w 0x18e463d849b00a6 0x4bc2f6831d0bde 0x1b621e2c9df097e 0xb2c36a47919482) (w 0x255e3c884490b92 0x255a51dc2cb0689 0x1b524abc4890f96 0x255c18e824f11fa))) (q (q (w 0x1f6426c48fd8f22 0x128c63e47d98b92 0x255e26e84d907aa 0x1b1408588fd0d89) (w 0x23f652086ce8217 0x17d4022805f0216 0x152c488405f8d8a 0x1f7c24d810b80a6)) (q (w 0x4bc2f688cb0bde 0x31ea2a5c9df097e 0x1f7c24d49118b86 0x14c2b68a690976) (w 0x5e4435800903d2 0xc7c18e827304ca 0x244417787ad0b86 0x28023efc6c50842))))) (q (q (q (q (w 0x44c59980e303be 0xd742ec80330a66 0xc7c06082ef12aa 0x3cc24484bb0836) (w 0x1eb42a585ef0bd6 0x3ce4da842105de 0x17d4488c3a30aad 0x3ce3ef80f2952f)) (q (w 0xbbc3d6854b02de 0x17d4022842100be 0x9cc63d8a588fbf 0xb84559c31d02f2) (w 0x2c440464c6385d6 0xd641f280090056 0x15ac10187450b76 0x1eb40bb81ff040a))) (q (q (w 0x22634c5ef0bda 0x31a448b82bd0042 0x1eb408c84890266 0x26bc0f4800898d3) (w 0x2acc63d886b18d7 0xc74139826514b2 0x1143d68c69063e 0x1f7c1e2816f0bea)) (q (w 0x17e02f85f5008a 0x1ca4634c4490fb1 0x1f7c02f82c10e1a 0x2aca02fc5f5008a) (w 0x1ec1e747df82e6 0x31c62c6855a9567 0x1c02639c41f0c69 0x17e02f8c7589aa)))) (q (q (q (w 0x31de35a833d0e55 0x135437d4c7b868a 0x32063e486da98fb 0x129e25384a30c81) (w 0xd52642c9f90579 0x2ed415e4c8987aa 0x32565da8112991f 0x243a54dcb331535)) (q (w 0x23f403d8a4113ba 0x3266362870111fb 0x1ec64dc11f029d 0x1b9c52086a7193f) (w 0x1b1464c81550e02 0x30c6424c9980be 0x110c3204c8582a2 0xf641ea88bb12ae))) (q (q (w 0x1ec35f890f023a 0xf64253411d8d8a 0x1afe4ca84dd09b2 0x21324abc17b15a5) (w 0x243a3a4c24f0e92 0x53a4cac3291606 0x129406b83d917f6 0x25340a8890f0942)) (q (w 0x1ec642494d8652 0x1b1417787e917f7 0x291c0a74ca19932 0x554652c07b1947) (w 0x328602f86c51942 0x329e0aa8c9b0d5d 0x3212654c19715bd 0x32b62e48cab8582))))))) (q (q (q (q (q (q (w 0x1aa2657ca850cf1 0x1ec65781550d7e 0x1afe38086eb0892 0x265603d8995068d) (w 0x1a24657c3db121d 0x32c42248cac9963 0x12fc03d85ed0b36 0xd043ec4995932a)) (q (w 0x32c65f589d6995b 0xd1406b82d3029e 0x1a2c6568cb39466 0x8c43448449186e) (w 0x5bc03d89950466 0x326465086bf0e02 0x8420b7c05f0d8a 0x1ec0a7830b8616))) (q (q (w 0x31a435c4995868e 0x30de3d183270682 0x1ec6598c9b0d71 0x5bc0aa8995186e) (w 0x17c38086c50d7e 0x1ecc642416f9942 0xc9c35781550cfe 0x19fa35fc34700f6)) (q (w 0x1ec35f8233194e 0x17c362816f0dc2 0x32bc33d416f9932 0x326c35546bf8de2) (w 0x1b1403d86bf02aa 0x17c0b786dd0e02 0xec4330405f89aa 0x5e20b7c5df0bc6)))) (q (q (q (w 0x25b40bc4661965a 0x197c2ea46618cc2 0x1afe0ef831e8cbf 0x18d23d9c05b0285) (w 0x18d608a810d0832 0xc7c02d81fb0111 0x30de1e98092965b 0x21ac5888b2d02f1)) (q (w 0x18ca596c97b0056 0x11d44874c69893e 0x7f409e4c9980f6 0x21d433b4ca1863e) (w 0x1e463c88449150a 0x1c02629c1c518a5 0x31e2653c6c5105e 0x32b636282ef0fd2))) (q (q (w 0x222106c20d0cf9 0x7ec5ab80830212 0x2ccc02d8ca10d7e 0x4261778b2d063e) (w 0x31e411687b50011 0xbbc5abc7ad063e 0x32b459681090062 0xbbc3d68ab70a96)) (q (w 0x1e9a084c12f0d8a 0x17d459981fd1792 0xc74138831f00be 0x112441d41fd825e) (w 0x8cc34586870d12 0x9cc0fe82c10692 0xf1409786c5063a 0xbac3f38c8483fb))))) (q (q (q (q (w 0x7f6362807b03fa 0x832119c337179d 0x424362807b03fa 0x22084c05f194e) (w 0x25ec0bc8b2d0d7e 0xf4c48741fd8f5a 0x16c65081070126 0x8b40bc86c500f6)) (q (w 0x7f4160897b0692 0x21ac5ab4107825e 0x1b14083803105d6 0x329c0848701025e) (w 0x20bc362410780be 0x7f614981788213 0x22dc15e80170c69 0x32b4653420d81c6))) (q (q (w 0x6fc4e0887c878b 0x77c0bc80310f6a 0x1eb4004831f05de 0x267c55b826504e6) (w 0x3cc177807b041a 0x41c362805f078a 0x32245a64031994e 0xcf42238443121e)) (q (w 0x1ae43978c7f0952 0x1ec2fa81d70096 0x41c65380310d8a 0xb040c186a48097) (w 0x41c01885f50096 0x1eb4635831e8097 0x9943ef8273041a 0x12c63186c5156e)))) (q (q (q (w 0x41c02f80311496 0x1752018c701194e 0x2bd44aa80330b72 0x12c26685ec8097) (w 0x5e2079c2f50b6e 0x16d41ae81078a66 0x60e4aa85d90baa 0x1ec395894d0dcd)) (q (w 0xbf40bc420d8d8a 0x1c022a5c2f5078b 0x50a106c031041a 0x1ecc079818300ba) (w 0x292c3d983c5097e 0x83425f88fd01e6 0x3ce38086c500be 0xd7405e841b0281))) (q (q (w 0x25542ec85d5020e 0x4fa025c2ef0096 0x43205ec4b9017a 0x13344b141078176) (w 0xbbc5de8c848307 0x452106c6c500f6 0x25541ae8033126a 0xf16362807b05de)) (q (w 0xf14266c4bd0285 0x1b1403d899f017a 0x41a05ec20d00b6 0x21ac15e8179002e) (w 0x174266410781c6 0x41c3b8820d0096 0x17c07982ef017a 0x12e01886c5194a)))))) (q (q (q (q (q (w 0x17e03d8cab0691 0x12b205ec9950d89 0x13642e483d5081a 0xd0422c8449121e) (w 0x3ce03d83270652 0x2f4079807b1965 0x1c0402586e70e52 0xc626a86c50062)) (q (w 0x372025c36f150d 0xc438640bd8c1e 0x275c30c818c8063 0x3ce08c815281bb) (w 0x2f92083cb5b0ba9 0xf0c045420d8bea 0xf1650f8a588787 0x133617a85af0ba9))) (q (q (w 0x17622dcc18515a5 0xf4302460f8fc6 0x1a2e39a86b88c6b 0x17ba352c7c50e2d) (w 0x30b42ca46bf897e 0x73c61845958b26 0x13543774735830a 0x1ece2d785d28f4f)) (q (w 0x14b23dac3e90935 0xf640c381ad11c6 0x253c56085030736 0x13c41b28b9f11de) (w 0xc601886f4835b 0x61c296c3eb0c75 0x10a41cd839907b2 0x2e7c477894f1582)))) (q (q (q (w 0x174a0c3c3650892 0x121c2f747df8b1a 0x20be099831e8fc7 0x5e247ec0c318c9) (w 0x1cd4390490f83f6 0x1c8637486d70e32 0x1cd61a781611931 0x253636280310e02)) (q (w 0x71424f896912dd 0x1ec23a821109b6 0xd341a7822d02c2 0x253626a894c9383) (w 0x1c3c3848c6718f9 0x253450fc70b0d9e 0x2e5438a4a4b8d8a 0x31d2543c6e50da6))) (q (q (w 0x6141558ab781b2 0x13540c3870095a7 0x61e56986d900f6 0x2de2569c0d90e01) (w 0x61c37186d1156e 0x29620c3c721150e 0x2e5437046618cc2 0x61c367870f0e12)) (q (w 0xbdc1788661030f 0xc452582c105f6 0x2b4c15646618d8a 0x1c3e372825909aa) (w 0x14943b487c50e01 0x61438784f10a0a 0x13540d687008a0b 0x170428286d300f6))))) (q (q (q (q (w 0x211c35841ad8e42 0x1c7412c8c210666 0x1b8c36887150e32 0x1c566338c748a0b) (w 0x30c2387c1850e1e 0xe6c141825d02fe 0x14fc2a185850ac2 0x1b6c0e784f10b3a)) (q (w 0x1c3c36486d30db2 0x14140d681870e42 0x135452086fe82ff 0x5dc149866c830f) (w 0x6b64b085d3137e 0x14160c28aff030d 0x140c1b284d50d99 0x141628286d309e2))) (q (q (w 0x1b4426a8a410df9 0x135438145058a0a 0x141436b87190b72 0x6b636281ad0a4a) (w 0x19b20c3c1870da5 0x16742c2824f0f1a 0x13c438a86d90db6 0x19840bf8187035a)) (q (w 0x1bf2282c6c50062 0x141426a834f008a 0x1b14330817f0bea 0x112443845058062) (w 0x1cb438c84d50e06 0x5fc0d685050dae 0x5fe33086c50062 0x1b5436287150e3d)))) (q (q (q (w 0x112426a86fc835b 0x6b438d871d1076 0x5fc16082fb0cc2 0x36438141ad8062) (w 0x1c640c282ab09aa 0x5fc16081ad0dae 0x5fe3628a1f0d8a 0x13540d6ca410e01)) (q (w 0xd341168b968a0b 0x47608e87008b73 0x2772282c5050d89 0x641e783d3184a) (w 0x148c52f820d06be 0x84410a822d02f6 0x1b240e7807b09aa 0xc42fa81870a0a))) (q (q (w 0x5fe0bf84fd0d8a 0x26f20c3c2fb1381 0xf144b682110ef6 0x267c18f831d038a) (w 0x1b14018807b030e 0x243c4b7418782fe 0xd441a782f705e2 0xf12282c031078b)) (q (w 0x1ab438343c582ae 0x11426a86618cfa 0xf142fa850502c2 0xa440bf81870062) (w 0x327c359417f8d8a 0x1e4438041878dca 0x2ea2148c07b09aa 0x254c3c543c582f6)))))))) (q (q (q (q (q (q (q (w 0x58423a829105f6 0x1de41238c688a0b 0xd4417b82f102f2 0x1b140bf8505069e) (w 0x5dc534417f8062 0x1ab65f385ea8a0b 0x1b12366c16106a1 0xd3c01846d78522)) (q (w 0x2c0c4338b048dfb 0x2bbc018470389ba 0x91c3b6834e8e1f 0xc436b89e906a2) (w 0x73c38f46d78e1e 0x414380470f8dce 0x1b5c0ab816109aa 0x4160bf86c50062))) (q (q (w 0x1b3c26a88750df5 0x416362807b020a 0xd3208ec11d0d51 0x3214362417f85ce) (w 0x5d40bb824a8daf 0xd3411686d68e2b 0x41401882e700f6 0x5841a741058d8a)) (q (w 0x1c6607387008daf 0x19fc0ab88ed0d5d 0x1bf40b0894d0dc2 0x1b3401846fd8062) (w 0x1c8623a8a428d9b 0x1b8435788ed0cfd 0x1b341a881570522 0xc437e82fb0d8a)))) (q (q (q (w 0x1b3612381788523 0xe5c38687210d89 0xbc4366824b1872 0xa4401886fd05ee) (w 0x30e2148c1050bea 0x584125892d0922 0x4142fa834f069a 0x1c02178c2910062)) (q (w 0x30e41a88045808a 0x1354244849112be 0x17d4178876d125a 0xbc61488031020a) (w 0x12242488c710bd9 0x17d418f896f0636 0x8b4362807b138e 0x5d42fa8045069a))) (q (q (w 0xbc417b84d5069e 0x11601881050522 0xa4615d88b71881 0xbc615e8b8d1401) (w 0x1b3633c811f0ce9 0x1bf60a781d71165 0x2a5c14889f905e1 0x1ec12581fb0406)) (q (w 0x211c1a68161045a 0xb9c08286c5069e 0x323a082c031008a 0xb9c362834d036e) (w 0xc60188045020a 0x29a2022cc870579 0x2132082c1770b66 0x92458542f18186))))) (q (q (q (q (w 0x1c861a8834f048e 0x532396c0cb0d41 0x327c348476d948e 0x21423bcc7eb0d1a) (w 0x25c42be47919166 0x1de438047c5869a 0xc41a7816b0f8a 0x1c5a3bcc4d7040e)) (q (w 0x1f6439647c586ca 0x81c018807b02a2 0xc456382c109ae 0x1de417484d7040e) (w 0x1c143f086ac8e5b 0x22cc0a746ad82f2 0x2b1c396807b0d5a 0xb0416f82e905ca))) (q (q (w 0x135c10380310ef2 0x1fac38246ad89aa 0xc456389090d42 0x1a8625f84d7040e) (w 0x1baa396c15b13d9 0x1354350477988ba 0x1a8635682c105d2 0x2fea356c1390bdd)) (q (w 0x22de1a68871845a 0x240a350c6f50d42 0x19ca481c9cf03fe 0x1a424a6c1790e5a) (w 0x1cb433e47798ef2 0x254e54284d502f2 0x25324b0c7eb0d45 0x254c26e83db0fd6)))) (q (q (q (w 0x135c103803105be 0x135c26a8ac6929b 0x13545f4870692a7 0x1a324dec4d912db) (w 0xc44b084a90fd6 0x1ae24b0c4d7040e 0x258426c49c18952 0xc44a9894d137a)) (q (w 0x22dc17484d7040e 0x1cac25486b4929b 0x1104562895292c3 0x23dc26b82070062) (w 0xb941a68249037e 0x2704397494d929a 0x27060658a30937b 0x137233ecbcb0cf9))) (q (q (w 0x56c1a949c792a6 0x6fc49d8b70939f 0x27761728175036e 0x3e24f4cc3d0579) (w 0x1ce426c40298052 0x107405f40f989ae 0x1a4a0a1c13d0286 0xc4350894d0fd6)) (q (w 0x25343d384d7040e 0x14cc23f441d8d42 0x11fe5c7878b081e 0x14ce07680a91049) (w 0x6462d581911195 0x91c10186bf02d5 0x2202349c34f069a 0x245c50346a192e2)))))) (q (q (q (q (q (w 0x124c08c8139026a 0x3ac45047a7893a 0xd3c3d383a30012 0x9450347a787f6) (w 0x1662450c2bd087e 0x27e655f894d8a2e 0x1cc2285c50b0fbd 0x10fa287cac50a1e)) (q (w 0x147a3efc2bd0a32 0x143c2e682b50862 0xfec4fc850b1686 0x143e4a682b88a17) (w 0x133a2e6c8330939 0x110447b815b082a 0x14545e9494d89ae 0x20f44a6873106d6))) (q (q (w 0xd3c2e683a100a2 0x1f7c061850f1402 0x15dc38083fb11aa 0xcfc20e82070bee) (w 0x27e624f80f8929b 0x124a50fc40f0c7d 0x165c2a687570836 0x22b4207454d94ba)) (q (w 0x4d41b684831282 0x2e6421f843b140e 0x17dc445854d0562 0x105c398454d87f6) (w 0x29742cb85150eae 0x106c41e48ad87f6 0x1c023abc75706b6 0x222c44082750f4e)))) (q (q (q (w 0xcfc20e87eb129a 0x135c2a647a7840e 0x22a4241454d85d2 0x10ec004836b00a2) (w 0xac446a8b99087e 0x164c2cb84f904ea 0x1c041fd854d0eae 0x107426b87a705d2)) (q (w 0x15363f580f5067e 0x17323d3c7eb0e01 0x30c07580e917b6 0xb941fd888b1142) (w 0x1444fc84969153 0x30c28585cd1402 0x15dc46a87df0a1e 0xfec17282070bee))) (q (q (w 0x1e9c19f841d1152 0x5aa287c0f50a9a 0x15361a7834d0492 0x17361a682010289) (w 0x5aa3d3c2470699 0x2b442e948a98b9a 0x9244e7854c929b 0x1de44268a7a8a9b)) (q (w 0x5d45958884939f 0x222c597834c93f3 0x14ea518c1e1161a 0x145c27c453b84e6) (w 0xaec40982e91652 0x17dc29d8a4384e6 0x1074103850f1462 0x20cc1db450f867e))))) (q (q (q (q (w 0x28c626b87388a77 0x2ecc4a34a4b81ea 0x29ee17482bd02f6 0x1bac3978c010d71) (w 0x1e9e3d38178950b 0x2a1e19f841d1115 0x2a5e395883b0e4d 0x2ade16f8bb30699)) (q (w 0x2b4e26c8a971379 0x27fa577c8f70e5a 0x2c0e4a482bf0166 0x2ed453d8a4b11ed) (w 0x5ec55b87a69497 0x2c0a55bcbb5057a 0x2c0e4a482bf015e 0x3e4569845d1379))) (q (q (w 0xb0416f81790e5a 0x3d45da8a7b156e 0x18ba4deca4b0a1e 0x1cac25085f907b2) (w 0x1040a74a4b875e 0x20ea53dc06f042a 0xaf437686e90582 0x29ec0a7817b0246)) (q (w 0x3140638a4b00de 0x1ca451984dd09b2 0x25240128a1a80df 0x1ba621d843d0cde) (w 0x1ba53dc1751951 0x2b7c53d889b176a 0x26f4172850f02ea 0x286c337843a80df)))) (q (q (q (w 0x1a2403481510186 0x6540dd8ae9158a 0x29ec0ba820715be 0xb942a6844105ca) (w 0x135c4de806f08ba 0x143c07a833f083a 0x2ade1328b2280df 0x2dc2569c971128d)) (q (w 0xba42fb8ab70a22 0x2b4c55f8ae99116 0xcfc20e820711ee 0x2ba657482bc960b) (w 0x5e2591c9710699 0x23da595cb230f1a 0x2d3615d8b2d9646 0xb0416f8aef02f1))) (q (q (w 0x1bc5828bb5169a 0x2a5c3944aef8a1e 0x2b4e5698abe960b 0x27a617489e91101) (w 0x2cb61038b2d1101 0x27a459682c11609 0x81c577806f0a1e 0xe444ae450f976a)) (q (w 0x9945b8853506b2 0x292a4aec2e91102 0x137426c80c5018e 0x9c400480391466) (w 0x2ed415e82bb032a 0x143e037850f05ca 0xf3c1d480430c75 0x53c21e835f07a2))))))) (q (q (q (q (q (q (w 0x1ec06180c5018e 0x116c22a84411466 0x18ee07a84d7158e 0xd324f4cbb515d1) (w 0x18ec17289dd93ba 0x1074037850f137a 0xfec450406f867e 0x64428582bc8a1f)) (q (w 0x288a0c8cb8f0a22 0x241c568848306ae 0x145c380843d0fbe 0x2ed415d82bd0a32) (w 0x222c2fb84d70322 0x120a0c8c33f083a 0x10fc1c28515120e 0xba41fd850b8876))) (q (q (w 0x135c19f841d0bee 0x3d40c88bb50e02 0x29a20c8c06f0fd6 0x15142f745179376) (w 0x1a4c64381788c77 0xaec13482bd09ae 0x1a4e5da806f01ea 0x10ec21f83850905)) (q (w 0x241e2d58aa08907 0x5e41c2878312bd 0x15dc1fd843b087e 0x81c19f841d0bee) (w 0x1bc17282df176a 0x1fac0c886930e02 0xae464388808323 0x17542888c56870b)))) (q (q (q (w 0x14444a64693958a 0x107438085f70fbe 0xaf415d87eb067e 0x5dc2f9494d976a) (w 0x2bc454834e8be7 0x17cc13f81790f4e 0xd6c20b8419082a 0x29ec445843b0906)) (q (w 0x145c58044198576 0x10640598ad104fe 0x3d426b82bb129a 0x222c3808bb50322) (w 0x1fac19f841d00de 0xcfc20e85f68833 0x16ec43185ec8be7 0x146458147a787e6))) (q (q (w 0xcfc20e87a7087e 0x106416f82e90be6 0x1bc0c887eb0e02 0x1a4c2fb4419976a) (w 0x16e439145198882 0x222c07a85190ef2 0x104c41e451988ba 0x17b42f785bb0ad6)) (q (w 0x146417487388827 0x107420c80f509ae 0x10660c8806f067e 0x19bc43187d504fd) (w 0x10745da82bb1142 0x210228cc207067e 0xba4172817914ae 0x1074380851905be))))) (q (q (q (q (w 0x9fa2dcc207067e 0x6ec0d18881000a 0x2b142ea85b715be 0x16e42208a3105d2) (w 0x1bc3f580f5040e 0x16ea0c8c4190322 0x17ba20cc7d11632 0x10742fb8b7d10c6)) (q (w 0x9cc18e804f067e 0x2d4400445b98e8a 0x20dc0bc866f05ca 0x15dc0f0854f110e) (w 0x1d14139831d009e 0x269c491800883c3 0x16e44538441158e 0x135c10381e116fa))) (q (q (w 0xcfc20e85f701ea 0x1d14139831d009e 0x16e624585ee8a9f 0x153e037854f0321) (w 0x2adc47b82491655 0x81c19f841d1116 0x17b22ddc2e9128e 0x1c0420cc41916a6)) (q (w 0xc6c18f82b114da 0x29641a6856b03fe 0x2adc2dd8b63135e 0x81c19f841d1116) (w 0x80c356831e8b77 0x2b4c599816b03f6 0x26e45628511157e 0x10ea2f9c947134a)))) (q (q (q (w 0xc6c18f82b114da 0x2964563834d03fe 0x11042f98b63135e 0x222c2fb8ab70b76) (w 0xcfc20e84d7040e 0xaec4b888f68b77 0x25c440f8b2a8be7 0x1c0447b80eb0492)) (q (w 0x81c17489470be6 0x23dc12486a08be7 0x2be45868207069a 0x107410385f70aee) (w 0x17ce2dd85f3067e 0x5ac4af81391259 0x6fc44089711666 0xba44a389a5158a))) (q (q (w 0xaf40db8b328273 0x2c34337c34d0576 0x15dc09c8af9176a 0x16ec2f984410bee) (w 0xcfc20e84d7040e 0x1bc0c887eb01ea 0x7fc2dc406f8a9e 0x9cc3a28837063a)) (q (w 0x291c3d786b481eb 0x1cac09cc6e70e3e 0x8c21888228323 0x153e0e78a268863) (w 0x19f22dcc2030495 0x211c0c845bb9166 0x646543806f0d3a 0x1a722f9c0df1071)))))) (q (q (q (q (q (w 0xe5464a467d80de 0x1754440853518e6 0x23dc2208ac5108e 0xe560c8867d040e) (w 0x2b141ca81bf128d 0x2b7a1cac8f70882 0x56c4d246939136 0x22041278c010d1a)) (q (w 0x135c34886a30a9a 0x15340b089a48a9b 0x6440378207072a 0x940598a1a872b) (w 0x2c9c21e843b057a 0x211c33e402581ce 0x68c5a286fc8a9b 0x2a142248719057a))) (q (q (w 0x10741038881049e 0x1ec2208191067e 0x93c2248a848347 0x6dc15e82b90e32) (w 0xe5433e81a3069a 0x16ea0d1c8f70a9a 0x11040128847124a 0x107410381a311ee)) (q (w 0x6441ca867d067e 0x1a343a48c008323 0x1bc34886a31346 0x6460c886d70322) (w 0x68e4408b0f15bd 0x1c9c38f8b350ffd 0x1536173869c872b 0x1a720c8c06f0322)))) (q (q (q (w 0x1a322ddc06f11f2 0x1bc34885bb193e 0x39c1fd87de8d43 0x30aa356c5f705ce) (w 0xaf40c3824f02f6 0x61e51980c30576 0x81c44586ad023a 0x107435082e70b76)) (q (w 0x1cd43c8411d867e 0x1ab635082e70b76 0x1ab417380e70a1d 0x474350833f083a) (w 0x143e28b834c823b 0x1a8417385bb030d 0x61e19f841d1116 0x9601284410a31))) (q (q (w 0x920c3c1870dcd 0x4740c386a105ce 0xcfc20e8191040e 0x2b4428740258d5a) (w 0xb9c0738b270fbe 0x5e208ec5f71116 0x9cc445878d156e 0x27a20c3c93b032e)) (q (w 0x1074012820705ce 0xb9c0c38729067e 0xcfc20e80250cfa 0x19a40044187840e) (w 0xd4c0808ac513f2 0x2cbc3d682bb0376 0x9cc49d8b51131a 0x19f41738187040e))))) (q (q (q (q (w 0x27744ae4191804a 0x1ca401282e7040e 0x61e0c3867d0322 0x19820c8c0691909) (w 0x1c6415e875b0dae 0x211c51c84410892 0x10740c3867d05ce 0x6fc28e41bb867e)) (q (w 0x170c496450f832e 0x1a4342451982f2 0x464330c14f0b77 0xd3459181fb063e) (w 0x81c440826502f2 0x6ec012867d05ce 0x112438c80448377 0x19f417388471472))) (q (q (w 0x2182022c1bb030e 0x1124380418782c2 0x22ba334ca390377 0xd3410385b908ea) (w 0x20cc18f46a1808a 0x29645b185470d5b 0x19bc0618101158a 0x5cc0ba834f0bee)) (q (w 0x19f40db893b037e 0xd34350833f083a 0xc6a022c045004a 0x8b4022897118a6) (w 0x1bc2a68025069a 0x1a742258700804b 0xfec3ab8b42808b 0x10761fd88fa80df)))) (q (q (q (w 0x224047838f006d 0x22626a8b44806f 0x240a2a3c4d11771 0x15d43b3454d8ae2) (w 0x1a862fa8c608cfb 0x2dd236bc2e3162d 0x15d461d46fd82ea 0x1cd62fa8a9c8e33)) (q (w 0xe22260c4c10bd9 0xba45b843898706 0x1d6e26888488e93 0x130235bc5730d6d) (w 0xe2c4b944c18b62 0x1e3616f8b388ecf 0x1e4639483950e2d 0x100c208835b126d))) (q (q (w 0x2cd4402440394ca 0x1e9e34e87290e02 0x2c023d7c1ff02f1 0x81c2bb47158e2a) (w 0x9261248aca8fbf 0x228240fc2df069d 0x2e24411c2bb159e 0x2126012870c9073)) (q (w 0x1c0434e89c10d09 0x2186424816702ca 0x296418f81ff135d 0x1c2c44587089137) (w 0x22be0ff8b249153 0x125c24982751561 0x22c424048b38b32 0x120640b83e709d6)))))))))) (q (q (q (q (w 0x139a40bc271169d 0x2ae2261c4c3181a 0x1ccc49448b187d2 0xb043d3473389d2) (w 0x1dcc430834f0f4f 0x6fc3a4477390c2 0x26943b9474982ea 0x1ebc62f477390c2)) (q (w 0x23ee52c8b630ad2 0x12cc27387d10bd9 0x218440f80250e1a 0x1dce43089a50ee6) (w 0x2c323e8c8611039 0x1c7a40ec74503f6 0x240e37386851716 0x168c47783d70ee9))) (q (q (w 0x172c2e485290b4a 0x1a1438b845100da 0x1ca439587010d3a 0x240c445848106ee) (w 0x8b458581ef048e 0xb04173881d0e1a 0x1f444308351069e 0x1a6a036c0250ee6)) (q (w 0xd421ebc6ff08a2 0x120640f8745121e 0x1b7c37588050d21 0xd4428b859b0582) (w 0xb9c3b987d10902 0x1bfe430806d069e 0x2e5c39183d70b91 0xd3c17382c10dfe)))) (q (q (q (w 0xd4428b859b045a 0x1a721ebc06d10c2 0x166c3808729100a 0x145e103824b1322) (w 0x2bcc37fc4b309d1 0x145c123882d0b62 0xd4416082e70e1a 0xf5c4308025069e)) (q (w 0x1f44103806d0ee6 0xd3412086c480db 0x1b121ebc2e500da 0x1e5a28bc5f70aea) (w 0x223b9c18f0ae6 0x2b5c15d479784e2 0x2ccc5538b5f0572 0x207647b870c8fa3))) (q (q (w 0x2186122882d958e 0x218442386690e19 0x1ca403686c5069a 0x2b1c1608a968cd3) (w 0x1fc0b5486185ce 0xc7c099812f0012 0x240e0ec8b871662 0x19a633488610e51)) (q (w 0x21860cd85750a6d 0x1b82491c1e518bd 0x1f4236fc6df0892 0xd323e8c23d0696) (w 0x1b141eb87d10f4e 0xf5e036866902ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(15,1071983720074961031),(16,6899911046515666509959),(18,106115153797167),(20,5354774034573095824041765148688390),(22,62870636635062723996123271),(24,123160269013145),(26,977373487780929670),(27,435805674616520401644369838214),(34,117657945514073),(37,8671014676765061988487),(42,61057026490673648194666635),(47,100609676410927),(54,9150584977337911533615),(55,623996742166819351953351041209),(66,3283880759480446754830),(68,133605160050823),(78,12470512452569527910470),(86,116009685147786),(94,118477903405421912725274630),(110,2068966728099994729561739118305286),(119,117659959230615),(120,129207717478605),(121,10402054158),(122,9335147000263848943789),(123,1094496770006950035),(124,136349643186268),(129,1008906381753581655),(130,139104530284725),(131,623997043402050974995499638963),(132,12215238743),(133,15906463915),(141,123154966773782),(142,626467483535807912696077541529),(146,2139948428184489377798),(154,102265051635847),(156,1053944577856086063),(161,54407565547911714012545164),(165,1745010705),(177,1013431976714248337),(183,37783211985014405999501384),(184,222104838832168),(191,106115154444441),(193,139101979648157),(195,869295894494912657),(200,828762939971723281),(208,5050894465311299362994449282572462),(209,599232499111769452597506064552),(214,14361747503),(221,117655865139289),(225,8781690634856899731625),(228,32340684347767820887670790),(232,544998782736703544),(235,9298275991628773335127),(240,626471110940523609084204081326),(249,18438037404183536125165574),(254,134702188298408),(261,130845172359183),(262,8523413698179507732623),(281,37782510950181813489213480),(292,869295344739156113),(296,562982392705753130),(304,34456378341592113233592338),(305,34456525915544701768908806),(315,1269911),(328,828762948696744074),(365,8781438404139701903502),(376,10133921821),(380,136902151184556),(383,1116998273120780461),(385,1116998273120706712),(389,2250768515762013560846),(406,100615380688935),(411,1842040971433844776),(426,222656742391880),(436,14462706768234112671750),(442,8486502191235264069775),(446,13282196221657587449894),(450,8486371569801828384942),(452,497712046973484638866670493838),(458,9298249012910419140658),(475,122059885224090),(481,66800826302568819349110920),(482,11207573551),(491,5111781311527909900381285080555681),(496,123709286916241),(513,73148646162828336496263306),(519,133605831155925),(521,626472622208496622156572426413),(524,5132063721131561575318178948874390),(526,1094496769671291015),(536,14564253847),(540,8191327264457341714579),(556,8120967241),(561,119311441690777),(562,123709890961623),(566,8781690611216795689130),(568,136904298930380),(569,8781492448434943303822),(570,9664471121),(571,134702725243050),(575,5132066197314019215469570044534936),(576,8965986917367544086688),(577,614085967522769794793001386134),(595,1837521980522823709),(598,4575211411229903487004),(608,139104530211029),(609,8302034749395301539980),(611,9187491980680044454033),(614,1121529912375025817),(642,139104597393589),(645,344406966321076396266860669537587553304726),(647,8781690634856765464745),(651,15503966254),(652,1058448728850235439),(653,9187550532427432255689),(662,284752506234715910802440798214),(665,73450139590326015885500550),(667,9150657044280012767398),(669,122059885223958),(672,130305751867434),(675,122601989398551),(677,136901614207129),(678,1094503917571096749),(679,752159965602775087),(680,8670992143371883397274),(684,1090000867967975594),(689,4021867631414115401768),(690,4575283464424284061736),(695,9298230999068712468650),(702,102816686727346),(714,9003105606937009897652),(723,36272091640008665385730100),(724,112434676557185976996626482),(732,1067450430144184464),(733,9664061455),(737,1269807),(742,66498041350774506225090708),(743,616567590146589204267715207318),(761,828762948898070675),(764,213856219643910),(765,563016481592983602),(766,216055242899462),(767,218254266155014),(768,213308745809960),(769,34456525915544702910005266),(770,222652312666118),(771,224851335921670),(772,224853617901608),(775,9187451427388851503174),(776,66526963794007),(777,1918682085339255078928),(778,15772426415),(779,220455571390504),(780,3186983),(781,3219821),(782,1004405532986228875),(783,1949911),(786,32038452888361113923944458),(787,117659959410840),(789,1139547610359202005),(790,3186995),(791,213310893555784),(792,6715299437806151417880),(793,9664471132),(794,1823981489793130502),(796,136355885244595),(797,1139542113136697564),(798,130307833077937),(799,9298276039463033012434),(800,224306009833544),(801,139103053611165),(804,3187027),(807,1486246156517867590),(808,837771247530205330),(814,35738087784477),(815,9187451429043555442842),(816,9664061466),(818,36573880323514957748928556),(820,623996742129880825610097926327),(822,1053945129088696492),(823,7121285486749557293206),(824,14161502355),(830,1044962122311065775),(837,9150404801458388541468),(839,1116992773347090489),(841,623997044361362731071933178036),(842,117659959230487),(848,8228076619823022727303),(850,1035881796203896879),(854,12550750230),(859,8670811983992216232071),(862,819750799357165594),(863,16980476061),(864,6715299437806151417870),(865,9150422813659485626426),(870,837755302261776400),(875,1121523862846480534),(879,8265105217604838694970),(884,4908912643605128467949636879237270),(894,9298280542513239957673),(895,1139534415682732192),(897,1134992877668802648),(903,128655343083563),(906,869295345544577168),(908,1040432681274704047),(912,106115154313361),(918,106114483200145),(920,133605160050886),(921,599230989282822655898690420896),(922,8228076619823022727334),(923,123155503849561),(924,136354475475033),(925,12550815771),(926,1094503917571219657),(927,100615380738099),(928,1058448728514674830),(929,828762948495417479),(930,133603213631658),(931,85766269542459),(932,76171514204247570341306537),(933,8191322754810400415879),(934,92919940562998),(935,481917598943272974),(936,66526963753040),(937,1094477525801844870),(938,544971292731129894),(939,76171477324292764410200249),(940,999917328803635350),(941,139103321718937),(942,3691192334),(943,837771247731761298),(944,139104596893867),(945,68723839295544),(946,123708011421850),(947,1135044011537080521),(948,1121523864993988761),(949,1139547611231568050),(950,12483526678),(951,2176963522319282823190),(952,10537361542),(953,8670811988390934077609),(954,3099395317540793450536),(955,139103322218696),(956,9150422813660022513722),(957,106115288629401),(958,98410317701146),(959,106114617548960),(960,1040432131183337622),(961,16980353224),(962,9150593984536427307062),(963,9150593972441799458873),(964,106114953126063),(965,1139547611231617208),(966,7121285486199667286183),(967,102816283844747),(968,9298276038913814216754),(969,842269349062525062),(970,1425423),(971,842273747645841542),(972,1062978718233223343),(973,1139547611231699122),(974,1139547611231748312),(975,1044962120432017583),(976,1040432130981970062),(977,1134992872366907451),(978,68723839205405),(980,1035930179346415643),(981,102816619602090),(982,842274297670213779),(983,130304208887976),(984,9150454355355390812312),(985,1121529913448792245),(986,120959836307539),(987,102816753819802),(988,16040878255),(989,1918659564040838266886),(990,481917598876090382),(991,71939720181062681064751242),(992,1116998270905163831),(993,463901001343385614),(994,15435751495),(995,563013732344274973),(996,66524816007216),(997,16980344949),(998,1139532765609935048),(999,999917328333758611),(1001,30790016974873),(1002,139102986346675),(1003,9335174031210683580598),(1004,1139477232688496696),(1005,999920077649698963),(1006,517946946456313882),(1007,131407344877615),(1008,134698295296056),(1009,139104060432587),(1010,1139547609688015048),(1011,79169199677487),(1012,95667175825457),(1013,5838856217),(1014,133605092835482),(1015,8302003222548709589142),(1016,1008925627905581208),(1017,7084252354570109820987),(1018,999917328870465671),(1019,121510599164104),(1020,999917328870744214),(1021,134704738697416),(1022,123709622509772),(1023,522480785875066930),(1024,9298280542513307254996),(1025,15101305032),(1026,544999332425170969),(1027,1121530463070650568),(1028,1035929630799093894),(1029,69519986937908557633470598),(1030,8486326530506415587462),(1031,17833685210871661313736710),(1032,9150454355355659141272),(1033,1094477526070509718),(1034,1013431976446238880),(1035,842273747042017427),(1036,75264634746043277766869014),(1037,8966176068551893532811),(1038,15033565272),(1039,106115154485408),(1040,1013431976714641568),(1041,4908912643605091443856000754811030),(1042,133603213631642),(1043,1094496769738989718),(1044,1139539913240846490),(1045,1094498969164882074),(1046,1117015867252736144),(1047,12550750347),(1048,118209782145162),(1049,1269782),(1050,5838684185),(1051,1094498968359362743),(1052,40213812376412909366331782414600601750),(1053,563016481593032760),(1054,1053964373361049804),(1055,68723839270941),(1056,128658297307310),(1057,1013431976446304413),(1058,34760565358550211042435099),(1059,106115221397657),(1060,123158255820847),(1061,213009),(1062,3959660566),(1063,118211661627592),(1064,385050),(1065,1139541563380875469),(1066,1071985919098437771),(1067,180241),(1068,48384350666807),(1069,5838921754),(1070,10402586679),(1071,1824026575072108616),(1072,9150625516330956480680),(1073,14831853656),(1074,56630755123222),(1075,68725987016733),(1076,1040432130579177622),(1077,100616656593031),(1078,8781474434036165386382),(1079,1171478),(1080,101167352127535),(1081,8302034751047790174353),(1082,5838921742),(1083,8486502191785355919560),(1084,544983387359035417),(1085,999917878962176135),(1086,1121523865061089449),(1087,1121520017039089872),(1088,8486331036855090659496),(1089,56630755123282),(1090,869295345343209638),(1091,1139544311555612853),(1092,1121529913046130869),(1093,15772475614),(1094,47832514355250),(1095,1121502422369616022),(1096,1139547611231625431),(1097,14563418204),(1098,16980467917),(1099,1139547611231781064),(1100,128108541313191),(1101,76473708765685620472709274),(1102,134698563764284),(1103,1121529911972389045),(1104,69521425950599285541626006),(1105,66524816048153),(1106,13282196221657587712070),(1107,139104933011692),(1108,1008928369436049504),(1109,1058467972317143179),(1110,623996742166841872699796955314),(1111,139103321825451),(1112,999920076105949267),(1113,601707171592848316255612362908),(1114,999917878961111057),(1115,106115221610543),(1116,9298276039463032750258),(1117,224855966466058),(1118,2535600813684069096083428785684524),(1119,3210111812980367835146),(1120,1040432681274515591),(1121,195164521971718),(1122,1013431975707648145),(1123,990879889488969755),(1124,186368428949510),(1125,139104933011676),(1126,544999332492271641),(1127,5838921745),(1128,828762948696940713),(1129,1121529912979284173),(1130,8523395679382683443335),(1131,522480785875066962),(1132,3691200537),(1133,66526292623385),(1134,999917878962077719),(1135,8781492448984833540251),(1136,134697892724818),(1137,198463056855046),(1138,3874275662226906251304),(1139,85222285721734),(1140,116004383023126),(1141,1269777),(1142,3959660561),(1143,56630687957006),(1144,123709823844512),(1145,5838675982),(1146,1139547609419391129),(1147,9664471128),(1148,106115154288793),(1149,626472622208284931530924892328),(1150,1425559),(1151,1639370194860736573),(1152,48384350699527),(1153,4543722796712238365424326882369688),(1154,11878801468),(1155,9335174031210347692199),(1156,1139531660124684344),(1157,1139544311555596466),(1158,6241755206),(1159,98967926169768),(1160,1071986469458231435),(1161,62871706699349633019265160),(1162,5436432410),(1163,1237018),(1164,999917878961684551),(1165,1094492920508293259),(1166,224851335962630),(1167,1071983720075436198),(1168,12550815901),(1169,8670811988390866944168),(1170,136345952133207),(1171,63475173277808086433841299),(1172,8929224051753341321418),(1173,68723839295536),(1174,129205167038618),(1175,134704335314994),(1176,116010490167411),(1177,122060555894859),(1178,1237006),(1180,73148646162831639058219212),(1181,1094477526137757862),(1182,68725986951197),(1183,12415672380),(1184,14832697501),(1185,136904768422005),(1186,8191327264457543041159),(1187,136902151168176),(1188,8929061901822569136274),(1189,9187519002281500024982),(1191,63227757641747),(1192,136903762043084),(1193,1117015313335722073),(1194,136903761952921),(1195,91816201085015),(1196,1121502421899804825),(1197,68725986951245),(1199,139103993299117),(1200,138548934877277),(1201,139102986543277),(1202,1139547610493149365),(1203,14905509700144028254278),(1204,139104932823221),(1205,73146875099735434166681735),(1206,9298163401634934923350),(1207,1089973926376145066),(1210,842273746773524627),(1211,968376736504135827),(1212,1121529912375042229),(1213,102816619602074),(1214,623997044472097262901458043080),(1215,119311374540951),(1216,824256598410534972),(1217,133605830836371),(1218,130307027779789),(1219,68727597441077),(1220,1121529911972421813),(1221,53199119357155448965939336),(1223,9335174031210347692209),(1224,139104597401773),(1225,1121530462131069129),(1226,35738087718959),(1227,999910181373714586),(1228,9335169523761758757043),(1229,563016481593065532),(1230,544992186337779753),(1231,1269774),(1232,282268465021333457680875208744),(1234,136902151168160),(1235,8966117537701804040339),(1236,1121529913046376658),(1237,1121523865060974745),(1238,1121523315305160857),(1239,9335169527061232910508),(1240,55617339480852336189235242),(1241,1139547609419415733),(1242,139104932954293),(1243,139104530170037),(1247,1135041812513890484),(1249,111611974123661),(1250,102816082509963),(1251,1117015313335722064),(1252,1013428126947156118),(1253,101717107900569),(1254,1058448728716075162),(1255,74960263707547540048781334),(1256,6510313489),(1257,224854087524358),(1258,68725651284021),(1259,1747432393037717551),(1260,35738087759897),(1261,1819489987075645487),(1263,12550750365),(1264,8781442908838572466311),(1265,129205167055002),(1266,1094503917571219669),(1267,133603213615274),(1269,106115020095641),(1270,106114483224721),(1271,133603213394067),(1272,1121529913046163637),(1273,8191327264454120431751),(1274,12550750355),(1275,1139532765609918618),(1276,623996742166819333808791634089),(1277,1103514961828012178),(1278,6789226069126523510922),(1279,1040449725516693654),(1280,98416425255046),(1281,8966135548799832473746),(1282,563013732276863021),(1283,8486502191235264069766),(1284,8486502191231237513350),(1285,133605831139506),(1286,133605831139509),(1287,8966135551548611543186),(1288,1040432681274695830),(1289,35738087718941),(1290,138554371711148),(1291,9187577553473695580328),(1292,1040449725651321031),(1294,517946396499173414),(1295,9298276039463033053394),(1296,1049460773398061206),(1298,1089992620221554834),(1300,1139544861915381928),(1301,139104597303507),(1302,1071985919098724522),(1303,126456051392554),(1305,385046),(1306,3691372569),(1307,463901001410535438),(1308,138548934877272),(1309,66524816048183),(1310,1171482),(1311,129207717437594),(1312,5838921775),(1313,623995230861970862932915314838),(1314,10469466139),(1315,12483526683),(1316,1425434),(1318,56630687907854),(1319,126449676271630),(1320,562985691509047338),(1321,164378196393990),(1322,1071959527463968938),(1324,1139547061408858292),(1325,824256600088977543),(1326,9298276039463032791218),(1327,8781690634858845749382),(1328,8966189605742276296870),(1329,1071958427885191337),(1330,1053964372689502346),(1331,9335151482422194176171),(1332,139104597393580),(1333,139104597393579),(1334,1139547059328016539),(1335,71937949244090909535092874),(1336,1139539913509036205),(1337,102816082665626),(1338,15772401839),(1339,102816753819818),(1340,1099011915781652655),(1341,8929264565456276480169),(1342,833266548525547670),(1343,1035929631335964806),(1344,73450730043779953600913542),(1345,968374537145409671),(1348,8929066406522781909138),(1349,136345952157783),(1350,8781708649256550097071),(1351,8781708627814932406441),(1352,1121502421899878560),(1353,1013431976714305625),(1354,8781442908838773792903),(1356,1071953480082710663),(1357,6899906536868456636566),(1359,128108541452455),(1360,1121530463070388391),(1361,1058467972987986059),(1362,544999333096513592),(1364,12214525966),(1365,8744797145060078903469),(1366,589330187723269991831885406374),(1367,1053966022628491468),(1368,914332989407846546),(1369,5369282607),(1370,136902151110825),(1371,1053945129424298158),(1373,9187550532427431927977),(1374,616566079173800141666003640499),(1375,1121502422369714342),(1376,517972787932479526),(1377,9150404799260976144438),(1379,1117015867252736089),(1380,1103483076057931942),(1382,869295345141883040),(1384,134704335896755),(1386,14295900304),(1388,8597218688323234226386),(1389,106115221545133),(1390,1071953480082833547),(1391,8929061902373466046630),(1392,9335151508264073207980),(1393,586850075887736166076705276042),(1394,1071984816164249742),(1395,9187478466036227449016),(1397,842269347921715334),(1398,15503966383),(1400,123705796829338),(1402,75263159357832243644145800),(1403,106115020071065),(1404,1139547061408850093),(1405,136902151151776),(1406,122056126210131),(1407,517972787999858726),(1408,106115154485424),(1409,73148535450823305630892182),(1410,1135043461780275256),(1411,869295345209016488),(1412,1071953480081793039),(1416,101167351849095),(1417,9187577528183787217046),(1418,1094498966211616915),(1421,15503990959),(1422,123709823729818),(1423,8265136729060617158800),(1424,102816283811987),(1426,16980476129),(1427,968375087236792473),(1428,76171477315281164759933111),(1431,73450729886136926427553966),(1432,56524108186546687029100686),(1433,842273747646120104),(1434,138554706436213),(1435,869295894897713319),(1437,128656887865482),(1438,106115221545129),(1439,136902151102633),(1440,129205167063215),(1443,224852074258438),(1444,1841985993033531402),(1445,999920077112828061),(1448,1094477526137757831),(1449,8191349782456284315798),(1450,76473708779200820555489452),(1452,136903225057464),(1454,8781474434036232470663),(1455,842274297670353043),(1456,1058470170803429546),(1457,9335169527061232910513),(1458,9298230999068712509610),(1459,122059884806219),(1460,968375087236792467),(1461,1040432681274720431),(1462,8523238036351483216022),(1463,71939609680763665520074886),(1465,9298280542513306992820),(1467,1013416030842986649),(1468,517946396499173398),(1469,136901614297260),(1471,122608969900166),(1472,133605092581515),(1473,828762948495548566),(1474,824254950418882710),(1475,102816082665619),(1476,869296445190471852),(1477,481917598943272977),(1479,1139547611231748280),(1480,589330187723269991831885373575),(1481,963872585039691799),(1484,133605092442262),(1485,133605092892873),(1486,4966629423),(1487,56630687907887),(1488,47832514355238),(1489,151044402599570505968350543878),(1490,32439284244505),(1491,1139544311555645621),(1492,3221610534),(1493,35738154885145),(1494,265742617134940179),(1495,1819518574713471015),(1496,118207768879242),(1498,1237039),(1499,222654258888719),(1501,32989308665885),(1502,105562780344367),(1503,106114617442449),(1504,123708011569297),(1505,71937986182620551457398957),(1506,1094477526070567051),(1507,117659959230490),(1510,6863017558368784269427),(1511,1837537373954220104),(1512,842257800499191890),(1514,102816485163155),(1515,10847144907794660253719),(1516,74962182506741865060286606),(1517,129206240559238),(1518,824257699600760999),(1519,8781690634858845749399),(1520,102816284008587),(1521,8781708621766947094667),(1525,213858971246598),(1526,1121530462734917785),(1527,9335110970919422763161),(1528,270248417060904986),(1529,106114617417881),(1530,1071953480082833423),(1531,1121529912375124149),(1532,74961665921305921973026872),(1534,123705796829211),(1535,213858702778378),(1536,68723436568605),(1537,17833574498879821769162758),(1538,2250768520160596942870),(1539,274752016621166614),(1540,544999330344738857),(1541,123709823795354),(1543,8781438402490165370936),(1544,3691102215),(1545,101713214709819),(1546,32989308600349),(1547,4611951761045328355370),(1548,2029367053930761338907),(1549,16624648692778191305195530),(1550,2029376059480614297610),(1551,2176950012070290743302),(1552,481918149437308975),(1553,13429788190844796633130),(1555,16980541640),(1556,265738769448411174),(1559,37480722140559335242153990),(1561,14905514211441377640488),(1562,73451025250240728497700998),(1563,6493974569610130817105),(1564,1071985917487882413),(1567,12416589889),(1568,824242854582894726),(1569,1139547611231355037),(1570,1139547610426040501),(1571,76473745605103084304244904),(1572,91816201084998),(1573,1121523314298642585),(1574,517972787932512298),(1575,15053083652733704405030),(1576,2398310943704054120463),(1578,73146875104243433854066857),(1580,9187550532425552830630),(1581,12550815766),(1582,47832447180817),(1586,1425430),(1588,14832238689),(1590,842273747176325274),(1591,842272098110234792),(1593,134702188167317),(1594,1826902),(1595,138548934615101),(1597,138548934615096),(1600,9297978736459637071920),(1601,819734303528910902),(1605,14314966166514163875880),(1606,8780897904556331155471),(1608,102815948292142),(1609,261224173362364431),(1611,1121515067961442473),(1613,3959660558),(1614,53332153016342),(1617,12483526670),(1618,12483526703),(1624,19647221518752543628550150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559980,get4 s2559980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0434e8a471069 0x5940af83d70f4f 0x207c0bc43d78cd2 0x1f4611e82410cd3) (w 0x1b1249bc5730aa9 0x1f44362494d80da 0xf5c1a883d700da 0x22e43c6893a87af)) (q (w 0x9cc36287b91652 0x86c2fb47d18bee 0x1e2413482b912bb 0x1b41eb86c50696) (w 0x7bc45e84d892e3 0x5e438685a50b46 0x172c2e4872b0e2e 0x1e9a2d1c729158e))) (q (q (w 0xb942d185a582be 0xd3458082c105ce 0xf5c4b8806d0fa2 0xf5e03686c515da) (w 0xb942d1c77f02f1 0x1b143e8c34f05be 0x1a121ebc3d700da 0x9438681670322)) (q (w 0x646116834b0d8a 0x146245ec4b509cd 0x210445b82df05ca 0x20cc18c45198d8a) (w 0xaec15c80c3042e 0xc661a6878904ca 0x1cdc58248b78a32 0x20239bc8b70582)))) (q (q (q (w 0xc6c02482b113e6 0x1cdc0b381d9063e 0xf5c3c483511662 0x5e40ec8b050882) (w 0x22dc16082df05ca 0x22e239bc7290a32 0x9cc49d821f0f56 0x13e439b8b290bee)) (q (w 0xd3a28cc51914ea 0xb9c39bc34d0322 0x2b6c5ee47ab8a32 0x39c15e82650f56) (w 0xf5c28c82e7164e 0x1eae12787908a33 0x30c45bc8570d09 0x9143d582bb12e3))) (q (q (w 0x22f239bc34d0e6e 0x12ac2ef47ab82be 0x1eac33286b50abe 0x1ce42e3845704aa) (w 0x1c7c34e87910dce 0x1c5c393872b166a 0x2c14220817903de 0xb9c16f82c10a32)) (q (w 0x115e394873705ca 0x12ae27c8a0d0f11 0x1ad22afc1cf1361 0x1c34199834f02be) (w 0x12ac36280250abe 0x1b9c38f872b045a 0x115c28c83d7069a 0x115c27c83d700de))))) (q (q (q (q (w 0x115e42486c480df 0x212c34244ab94ea 0x1cde0b3855f948e 0x146453a8ca50d89) (w 0x774113451980de 0x21260ba8c548f57 0xd3c037815f0955 0x25ce39c85c88957)) (q (w 0x263617382c102be 0x1a427583d30109 0x94582870d0882 0x1dfc1a886c5045a) (w 0x1a743968685131a 0xb7c17382e502f2 0x146459a84ab0582 0x12ae0af870c810b))) (q (q (w 0x2636362834f004a 0x212c06181191731 0x5e439686851466 0x14644c682df05ca) (w 0x21453a86c507ae 0x29d4363408580de 0x1b1e0af8711004a 0x1c440348bfd029d)) (q (w 0x1dfc34486c5004a 0xb7c17281790e5a 0x1bc28c86c7069e 0xfa45e84069810a) (w 0x30c42581190fde 0x1c340b386851466 0x1c9c59a86c5004a 0x143c38c406f87ae)))) (q (q (q (w 0x1bc430857505ca 0x1be034888b09fa 0x1982042c2e514f5 0x943868167148e) (w 0x1a40378aed0d8a 0x5e45e2800880df 0x27e455b80eb01d2 0x17dc13985751486)) (q (w 0xfec249450f9116 0x143c09c86c48a33 0xf5c034806f1116 0x145421f406f8e56) (w 0x22b43ab82b10b26 0x4e644585f707f6 0x1be0348aed00dd 0x1d641f3450f869e))) (q (q (w 0x1104061881509d6 0xb043868b051466 0x1bc28786c5004a 0x27b40bc466187ae) (w 0xb9416f806f0cc2 0x4e41a7450f8a1e 0x1bc03483d70a1e 0x115a037c06915da)) (q (w 0x4bc0a1413982be 0x92c10081fb102e 0xd4417282df11f2 0x5e20a1c139069e) (w 0xb7c17281430e5a 0x4e60378139069e 0x1b1401284ab00dd 0xd441168b8a8287)))))) (q (q (q (q (q (w 0x1b14373871f0d0a 0x19a21ebc0691116 0x50c1eb82490e5a 0x1a4576806f0272) (w 0x326c35d40698e52 0xb94424406f8dda 0xac453684188273 0xd342b587af0636)) (q (w 0x26bc52c8b6302e6 0x19ba0a1cab71136 0x50c57c834b11fa 0x2e22124c069129a) (w 0x2be4124834d1602 0x50e034894d0286 0x207c1a782e511f5 0x50e034814306a2))) (q (q (w 0x1a40a181e10bed 0x1e3413b82b683c3 0x2ccc5b1831d0696 0x1a40f08241047a) (w 0x9de25984128493 0xb9c17281791206 0x1a4124834d1602 0x9043b9424983c2)) (q (w 0x2d8a1a5caf91246 0xd2c1248351103e 0x5e2124c06903c2 0x242c10f81d9110a) (w 0x17dc139874509f2 0x1a40f0824914ea 0x2c045da883883c3 0x1b44208af90322)))) (q (q (q (w 0x64603481e10d8a 0x64440f8b89069d 0x646034884115f2 0x2202124c4b31165) (w 0xfec124434b91a2 0xf5e259863b0493 0x94420870d02be 0x17dc0f086c500da)) (q (w 0xd4a209c0690322 0x1066362841310e2 0xf5e36283d700d9 0x17bc27483e10b71) (w 0x16c438683d70992 0x17dc01283511452 0x10641728841103e 0x78436281910826))) (q (q (w 0x2ab4112419180d2 0x104e122834c87af 0x181a20cc191105a 0x35c06884a700ca) (w 0x47c4268a8b029e 0x1bac35c8689088e 0x207438681bb0e0a 0x78420c816102ae)) (q (w 0x57c0b287a68377 0x6ee0f081bb0833 0x168426e83dd0ee9 0x1a14293852903a2) (w 0x172c38b87270e1a 0x56c3948ac717f2 0x16940bc81ef0f4e 0xb0416f82e705ca))))) (q (q (q (q (w 0x1c320ddc1e10376 0x12ae39487010892 0x11d40ad81610f4d 0x1baa287c70d09ba) (w 0x2cf40bc456b8dbe 0x143c56382e715b6 0x29d420c84f9110e 0x1a40f081910376)) (q (w 0x106612288f68377 0x143e3bf8acd02f1 0x6ee0c881bb0fa1 0x17240e885a10cc9) (w 0x7bc56d82c10b96 0x5e420c8b008b4b 0x136426e83af0b4a 0x1ca438b87270e1a))) (q (q (w 0x10660c881e10272 0x22ca2d2c2e51679 0x127c23a815b07f6 0x106438684d909ba) (w 0x6ec53a84f903c2 0x10660c887d10322 0x14222d8c0c310ad 0xfa41af8589065a)) (q (w 0x1a22196c43b087a 0x221c393463b80d6 0x5ec0c78ac102f2 0x10f456d82bd06be) (w 0x1c7c39c80e705ce 0x106422084f90e2e 0x1a40c881bb14ea 0x10660af87368377)))) (q (q (q (w 0x4e420c881f0b45 0x221c20c850e8b47 0x29d427c81bb0b46 0x6460f080690322) (w 0x10fa0ddc84d0d61 0x3d428a88310b16 0x13c0f58a6b129a 0x50c1398745063a)) (q (w 0x1a40c8888b0bee 0x30c0bd8b02809f 0x73c03d8a33042a 0x3d636280250dc2) (w 0x1ec1fd89350a15 0x22a407a85f7023a 0x13c362802500da 0x3d6034819109fe))) (q (q (w 0xd3c5b182e50901 0x5e208ec81f06a2 0x222c0a1c08504ee 0x1a40b387150322) (w 0x10fa0f0c04f01ea 0x124c28a80511062 0xfec2598249092e 0x1b40f085f703d7)) (q (w 0x6440af804f0d8a 0x3d2027c0f500d2 0x13c08e881f0286 0x50e03481911116) (w 0x7862f783bf0ff9 0x13a41a8863d0bdd 0x50c2fb81eb0992 0x13c08e86c500da))))))) (q (q (q (q (q (q (w 0x1a40c8888b01ea 0x2da2027c19115da 0x2a4575406984e2 0x1f45f1406d81da) (w 0x3d639c8b0481db 0x3a42cb84170905 0x4761ff89a704ea 0x1bd40a1c2d90d39)) (q (w 0x2b1c0278b050323 0x87c23b41eb89ae 0x29e459488b91276 0x22e2124c2730f72) (w 0x9cc40d84f912f6 0x9cc405881284ef 0x17dc1248533077f 0xe8c2bb41eb83d6))) (q (q (w 0x1a7419488a287ff 0x106637a872b0dce 0x3d20f5c04f03d6 0x3d602784d70322) (w 0x30c004883304ed 0x9cc124811d101a 0x7ac26b80f50bee 0x3d4027841881eb)) (q (w 0x1eb4404897481eb 0xffc2fb411d81be 0x1ad424f812b0932 0x24395886709b2) (w 0xd1a0c8c0f5023a 0x217c19b81eb93b6 0x160a1ffc4d9179e 0x13c424f86b51162)))) (q (q (q (w 0x1c5c38f84d910ce 0x1cac59a872714ea 0x24c440641918322 0x1c9c25580e70876) (w 0x110407a84d7166a 0xfa446b44198322 0x29d4073843b0e3e 0x1c5c59a87270956)) (q (w 0x135c0c884410832 0x4cc13b419181ea 0x17dc124811d0012 0xffa08ec0f50322) (w 0x1c5c59a85c50a4e 0x2c1416b82d30e56 0x64602786c50dea 0x112438080e70dd1))) (q (q (w 0x47407a81910882 0x39c21687008323 0x7dc1a342498186 0x12842e285e10cca) (w 0x2c144cd82d3094a 0xca43938b350e2e 0x1b9c02786f50e56 0x2cc4a44277823a)) (q (w 0x29d438f4419857e 0x5ec38b87271582 0x10ec21e835f0832 0x1104224870101ce) (w 0x47407a819104ee 0xe8c09689968323 0x268400483770e1e 0x8c411780f707fe))))) (q (q (q (q (w 0x261c1a2849f0d6a 0x15e426c88671256 0xa7436286e70652 0x1f402b808e84ef) (w 0x3dc004847502aa 0x127c1e986b5045a 0x136426e88671256 0x1bd439586e704ee)) (q (w 0x64408e80f5009e 0x1c040738826823b 0x64408e84410892 0x77c63640f581ea) (w 0x9944d7411d863e 0xc740f481df0323 0x1e5c18e41df863e 0x23f41df81de84ef))) (q (q (w 0x220efc27701ea 0xffe09983bf8262 0x55408641df83be 0x10ec38044778172) (w 0xf42240c4410892 0x150c03d82150a02 0xe5c1d1871f0e1e 0x284c10483128907)) (q (w 0x140635a814f064e 0x120c24c84bf148e 0x1b9c02786f50d8a 0x120e38b81df01ea) (w 0x1bd4362812d0a01 0x13c24181190dce 0x2e7c38041df83be 0x126424b839707fa)))) (q (q (q (w 0x1202241c4d9093e 0x1ce42558c4107fa 0x2426b84830903 0x1c5c36281df0b86) (w 0x30c07389ce83bf 0x1a7c27888448907 0xe8c1f483fb0d36 0x53424c8497072e)) (q (w 0x39c2418779097e 0x79c42a44838186 0xc72285c5730a03 0xb642e4450f84e2) (w 0x4f60aa813c8a2b 0x14ce0f282710641 0x4322c5c4bf092d 0x136201ac111006a))) (q (q (w 0x18f626b85a38956 0x92420685150d39 0x13741d783c9095a 0x92622c86f509b2) (w 0x92422e84830955 0x13c061884d02a2 0x92637385db09ae 0x18bc007809b0bf1)) (q (w 0x2134251814f0622 0x1b9c35a8a47064e 0x554019808a88bb 0xd742e482d90d3a) (w 0x4dc2568405081a 0xe8423a845908ba 0xebc24c804d008e 0x136426e849f07a6)))))) (q (q (q (q (q (w 0x142c38f40478072 0x13ec393832d09e2 0x11c22084ab1732 0x176c26b89c50492) (w 0x11e38b804f0dea 0xfa41fe88830e01 0x120426c849f092e 0x3d4023800909ae)) (q (w 0x4cc023c71703be 0x26c0f887ba81eb 0xc4418982d305ae 0x1ad41938a13068a) (w 0x5340a7800f025a 0x1bd401c80f50dce 0x3d60238119009e 0x77e0b8800f0c69))) (q (q (w 0xb4c16b81f1029e 0x53450983450626 0x1b9c09486b5064e 0x3d400480950262) (w 0x11c08c804f0dea 0x9d44c140478e52 0x9260748a0881eb 0x1cfa076c57301d9)) (q (w 0x5341a283110186 0x10162998008865b 0x12b222ec9c504ed 0x7c41304481823e) (w 0x120e0578b1484c3 0x14b220ac41510ed 0x3a45cc44a387da 0x8ac0de8c6e8a2b)))) (q (q (q (w 0xe84249452d8452 0x70c53d4533907a 0x19864be88068c6b 0x10da332ca190e61) (w 0x29c05f46698706 0x45414a80c0817f 0x1f04365410f821e 0xa0614085be852b)) (q (w 0x1a6e16681810555 0x2c9a328c0ab0ca1 0x14342c9469f85de 0x15cc36246b18ba2) (w 0x1ba61208a908d8f 0x1d2a1f1c3e310e5 0xb4c300471586da 0x1cfe07589448e6f))) (q (q (w 0x31ba3a3c7470de9 0x1d2e18f831d04da 0x31623abc19d13c1 0x148a3acc5750326) (w 0x1de62ba836f033a 0x1a723c6c5751575 0x1c323e0c6d5146a 0x104420a47d189b2)) (q (w 0x1c5c0c286d48823 0x1fbe0f38830882b 0x263a404caed18c9 0xf04453480b837a) (w 0x2a0c07480088783 0x24fc508480d857e 0x2400d822a902f 0x2d7240dc271056a))))) (q (q (q (q (w 0x89c362401b8036 0x20b61b2842e903b 0x175200ec01d0349 0xbcc4b744e189c2) (w 0x5dc4b74839869a 0x20e41798c6e9083 0x190241cc34d156a 0x175222dc45508b6)) (q (w 0x13f2422c2e31592 0x1d5c1128a5f03ba 0x148a42ac575047e 0x1dcc27e487189fa) (w 0xc0c59981bd0386 0x66c2ba8a11057e 0x1dce10281448387 0x83a124c4d50491))) (q (q (w 0x6ac0f948738356 0x84404c8041002a 0xa1c0a8814f0426 0x5320f9c349068e) (w 0x25e06280fb012e 0x17641c388990579 0xc423782ef087a 0xe1e0e78314850f)) (q (w 0x63c15c881b0579 0x30e240dc57303ca 0x22062fa85690fc6 0xc82442c07d08e5) (w 0x148a190c2710152 0x22443c548878336 0x226e08f885a9133 0x25ba454c35f1565)))) (q (q (q (w 0x96437348ad94ee 0x74c0e58c2e9163 0xa5634782949167 0x139a45cc4b31271) (w 0xab2468c4c902ba 0xe5c1e848d784b2 0x63c39a48f98926 0x2b9428e48fb85da)) (q (w 0x14762fa8537041a 0x8a216dc1dd05b5 0x20d229bc5f50f12 0x17d455e473b8e76) (w 0x19d642b86749207 0x242e15e897f0bb1 0x1742491c2f7108d 0x8f452a49318a1a))) (q (q (w 0xbcc3d9493983b2 0x251626880308f67 0x8924a6c2031681 0x9f200ec227003a) (w 0x11e41f1496f8166 0x11e60b1877707c7 0x7ec10188a71159 0x180e14286028eef)) (q (w 0x1e662b3839f0f31 0x29a24bdc161177d 0x11e24bec1770b6e 0x6cc472447989a2) (w 0xdf614f837c91cb 0xc742f6848b0b2d 0x3545a3497f8b66 0x16624c1c14f02a2)))))))) (q (q (q (q (q (q (q (w 0x1a9a4c6c31d0916 0x59c0af867711da 0x3c0e587ba91db 0x5340a78313007a) (w 0x110c22386409347 0x26c60de890e934f 0x1eea4dcc351069e 0x6c400681f50516)) (q (w 0x3f41a4809701f6 0xca42f2400d82a2 0xf741ef862e812f 0x124c558849681f7) (w 0x6c6099800881fb 0xa2e0cc845d13ea 0x63c14581d91535 0xb64402870087bb))) (q (q (w 0xa5c37a872900d2 0x2c044be80090b36 0x5e40f1869d14d2 0xf740f281d9042e) (w 0xa2e0cc818f0516 0x6c214bc19908b9 0x6c60cc8297015e 0x49e093812b0011)) (q (w 0x8b411e87a50de9 0x4ae0ec86b51662 0x12409581b10575 0xa2c3958b870012) (w 0x49e0cc8297024e 0x49c599878f077d 0x49e0cc8297031e 0xaf2095cb3716bd)))) (q (q (q (w 0x4cc22e41b1824e 0x24e45c4428b8006 0x13c14bc5f50e6a 0x223c09382650f12) (w 0x2d8c3c843dd824e 0x49c1608c0e87bf 0x11761ee86f50362 0x161414683ad0ac9)) (q (w 0xd1429f85430bb6 0x1c5c11a839509e2 0x2ccc00f81a70692 0x7940ec871f09fa) (w 0x1fc342845d038a 0x99412787270a5a 0x1bd414582710012 0x1ca40d882c107ba))) (q (q (w 0x1e4211ac1271026 0x8d42b985750322 0x64612781271026 0xf7c08c8a3d0445) (w 0x15cc0c881d9063e 0x49c40982350aea 0x1a120c8c265049e 0x88c03f831f11d6)) (q (w 0xf7437a8349045a 0xbb40bc81d90582 0x2413281b10322 0xafc093828b04e2) (w 0x341a24127824e 0x5440a6803b001b 0x78c40641918dea 0x114403187010446))))) (q (q (q (q (w 0xb04061819102a2 0x6f409382b10566 0x5e434e872905ca 0x78c53b41b19396) (w 0x1c042288190846b 0x6c416f8235101a 0xacc16080c30e52 0x272c34e81270562)) (q (w 0x76418d41b196f6 0x6c609382b10362 0x8d609380c30d59 0x66c05684f9106d) (w 0xace0f181e51276 0x78c0d8821d13f9 0xb640c8421d824e 0x1a7438084510dea))) (q (q (w 0x1e2407180eb0323 0x8a415c82651402 0x6c40f187290186 0x87611a821d024e) (w 0x37c09580690321 0x30c10e81990012 0x49c0d881e30e52 0x3ac2014069846a)) (q (w 0xae41388a01062e 0xacc03485f5043e 0x49c11a81e503c6 0x110430740698362) (w 0x4ae1b284f110ca 0x9cc49d80ad0b31 0x1ee438b812b0e4e 0x6c409380c30aea)))) (q (q (q (w 0xc8400440ad80d2 0x6c40938b510566 0x1c5c0cd8bde8323 0x6c409380c30256) (w 0x1c9c27e842100d2 0x1c0438f80ad0322 0x22034c1271062 0x15cc0f283210036)) (q (w 0x1a61458069024e 0x2b637582cb0db9 0xa5a093c2590629 0x24e45838175031e) (w 0xb7c18c412b8bea 0x2b6c11e8bc28323 0x90409541b18bea 0x4ae0c881b102f2))) (q (q (w 0x17d456e86a10011 0x8760c7861c8323 0xb642c289430d11 0x1a0c34084f10692) (w 0x8c40d86730f3e 0x6fc10e80090e86 0x9c43438191045a 0xae449d82bd049e)) (q (w 0x30ca011c18f0cf6 0xd141cd860503f2 0x150c062853f0b0a 0x1a1c34084f102a2) (w 0xafc40981c3049e 0x19cc33d800b1532 0x64634180630d12 0x244bb806d12e9)))))) (q (q (q (q (q (w 0x7140f181e50322 0x298c17681bd0a5a 0x4ac01182c105d6 0x63c0d381750bea) (w 0x1b61c885348047 0xb1c1928c1f029d 0xd241a380d50586 0xc8c300412b82a2)) (q (w 0x6460a48bff0622 0x5341548beb1915 0x1dc0c8c80f0322 0x4ac19282c700e2) (w 0x244a095c3470692 0x19c453241a7876a 0x1f4a0e1c0070262 0xe4c3fb41f98592))) (q (q (w 0x44210ec10d0222 0x41a043c113010e 0x2dcc29a83590722 0x2a32083c26504e6) (w 0x215c01141138ae6 0x1a8400d890f10da 0x1e5c58880c304ca 0x6e47e82b10bea)) (q (w 0x10aa011c48d0ab1 0x100a11ac4d915fa 0x30c13882731066 0x258a00dc01b01d6) (w 0x6c3cb4297898a 0xad43a08c648037 0x30c3cb8b110036 0x114386401b8562)))) (q (q (q (w 0x1b14145801a8567 0x10d4291401b976a 0xd1a145c5f514be 0x1c3215ac6f518ee) (w 0x16401b431588ea 0x2ea436240378006 0x6c422b4059845a 0xb9400d866e8643)) (q (w 0xc86190826502f2 0x135451980cb0df5 0xf760f28936872b 0x5e2190c3210af9) (w 0x6c617282df0362 0x115a1efc4f10a7d 0x18ca0d8c3210362 0xc8624f8b01048a))) (q (q (w 0x2b6c0bc44358bde 0x124e2fa861e88bb 0x2b1c22e82c10fc1 0x10d422e82e70926) (w 0x164a21ac5a50bd6 0xb9439a445d890a 0x1f52172c241031e 0xc8616f82b90642)) (q (w 0x28c14d85e715c5 0x17cc15d816b0152 0x1402051c00904ce 0x17d42f685b309f6) (w 0x4ec07f816a890b 0xaec24285e70536 0x3fc63487d481ff 0xa4c2d882ba81ff))))) (q (q (q (q (w 0x28c34280ff0a0a 0x91419081990336 0x5e440f82df1602 0x1202051c4350b4a) (w 0x17240a7837f081a 0x1ce42e584d9075e 0x89c03186e7138e 0x8f40ff82c105ce)) (q (w 0x17d421a80a315b6 0x28e39485db0362 0x297207fc23d02fd 0x66c15781dd09f2) (w 0x5dc2fa8537044e 0x13542d1413b847a 0x3fc4a988f682d7 0x5fe11e894681ff))) (q (q (w 0x23cc34640ff81fe 0x1cb44b6806f0952 0x5ac56d82e701fe 0x1be0bf81b10146) (w 0x1bc031813b1609 0x2b6c16082e712a6 0x1be386817f0146 0x28c10b856f0f21)) (q (w 0x9a45898b0109f6 0xaec508824f0526 0x1c3403785f5057a 0x91445b40a385be) (w 0xb7c1a680a30186 0x1bc17281788147 0x202c56f406f8146 0xe5436240a3836e)))) (q (q (q (w 0x9403780310d2e 0xaea07fc06f0d8a 0x19da09dc0c30efa 0x1edc0bc416b80d6) (w 0x7c537417f8372 0x66c2ba8a5f0006 0xa6e1228352842f 0x59c39042e582ce)) (q (w 0xc86123894685cf 0x2fdc3d98a9f157d 0x4ec0a6437f84d2 0x2adc445834a8277) (w 0x2c0413282df0362 0x2cbc3a4810685bf 0x41e1748947070a 0xaf218cc2e90631))) (q (q (w 0xba455f801b8036 0xbe017808c8697 0x24a1c2c5f51171 0x16d4613409382da) (w 0x6c15c439586b2 0xd641f989f68037 0xd744a8873e886b 0x654176801a8903)) (q (w 0x105c0f08732832b 0x5b20f0c4e70dfe 0x236047808d0056 0x23e2688b6b0061) (w 0x164a242c4d50a31 0xb842f944938b56 0x92600282488953 0x1c52262c5750ead))))))) (q (q (q (q (q (q (w 0x25341ee450186ae 0xde0b9803687bb 0x21f2208c3590821 0xbb415e851f0862) (w 0x11a28cc531032e 0x135421a451f8b82 0x148e1718c46886b 0x222143c0e7050d)) (q (w 0xf042f6452d88de 0xf062d5852f06ba 0x2fd229ac0d91059 0xcc45024537845a) (w 0x156607f804e8663 0x13e2ac84d1009d 0x18c03d87ab0d89 0x13c17480a28ab3))) (q (q (w 0x269402740a382ea 0x14c45c780848adf 0x28c042c04f05d2 0xd4c40f81790147) (w 0x15f64a3804e86a7 0xd4e02782e906a5 0x225a23fc89908fd 0xe442bb847f0a8a)) (q (w 0x2b7c3c58b8f0bee 0x216042804f05d2 0x2b7c1a685b9114d 0x5dc0b98adb0642) (w 0xc86027834b05d2 0x5e43c581010109 0xd4c17482bd15be 0x216027834b0642)))) (q (q (q (w 0x9a4218857510e1 0x2afc0ba89b30a46 0x40602782e9057a 0x1cac52383330275) (w 0x13c17486b50dce 0x1b12199c56f02be 0xccc00d819b078a 0x15f4116804f05d2)) (q (w 0x13c18c8106878b 0x68a083c3c50666 0x28c291817915b6 0x68e02782e9131e) (w 0x5e418cc2031649 0x6c55081b70b6e 0x41c174857d0346 0x14442ec4333809e))) (q (q (w 0x17bc26f84e30bee 0x6dc0cd81670b72 0x13c174801b134a 0x1621e2c333020e) (w 0xb9c125405982f6 0xf1405180590642 0x13844454059820e 0xd4c0bc85b70202)) (q (w 0x28c02c8adb0336 0x41c02782e9078a 0x16602789470666 0x1bc53a810102f1) (w 0x13c1748adb0336 0x15f40d180a300b2 0x68c622804e8147 0x153c38541018afa))))) (q (q (q (q (w 0x40407f888b010a 0x28c36280250dc2 0x15f411680590346 0xb7c487882e804b) (w 0x1640d885f70436 0x15f4174801b036e 0x67c0048025009e 0x86c16f890f13ea)) (q (w 0x6dc02c81b10bee 0x15f402782e90036 0x8c2bb4085804a 0x1d1410185ef010a) (w 0xb7c4878179063e 0x6c40db85f70436 0xba42be80250036 0x115a011c059009e))) (q (q (w 0x1b42e9402580b2 0x1a4c09c8293108a 0x1bc576802305d2 0xd2c55f802500b2) (w 0x1e244a34023809e 0x1bc576802306fe 0x8e027802500b2 0x164037895d0699)) (q (w 0x13c1748023004a 0x9632885968047 0x1dfa027c5ad0d61 0x77400e405982ae) (w 0x1efc0ed822a803b 0x1c040406d8bea 0xa0c131406f800a 0x21605686c88103)))) (q (q (q (w 0x1b5437a82cb0e51 0x2b64b987288147 0x1d8a07fc4170b7d 0xca45d541018596) (w 0x4e611f80ec820f 0x55e12185f51529 0x1b120d1c11913c5 0x38405a41b1967e)) (q (w 0x1aa419e86ec83b7 0x289424e421b8f46 0x1ebc2ad424b8932 0x93c3c042638aa6) (w 0x15e427784fb0b12 0x12a43a1800885bf 0x36436842e785c2 0xc8639f800885d3))) (q (q (w 0x1762199c3a31235 0x11bc21d433d88e2 0x10ec47384968697 0x12141fd887b0746) (w 0x1494624435389aa 0x10a41b282e886ff 0xf645e743c58856 0x1892218c4d909ba)) (q (w 0xc44187804103e2 0x11fe110831e88af 0x12a603f802b1315 0x132446888210ff5) (w 0xc6618c835089bf 0x207209dc2c10275 0x13862fa806300f6 0x53406c884b0ced)))))) (q (q (q (q (q (w 0x14760c9851c89c7 0x4fa2a2c4511211 0x4fe13f80af014a 0x28cc0318ae50d89) (w 0x7ca2a7c5f502a2 0xd122a9c6f5177a 0x138c380455b8146 0x1f9423883208adf)) (q (w 0x16d42fb8133070a 0x257c2f6829709a2 0x17bc0ff831f13ea 0x257c14b8aae8643) (w 0x17bc0ff831b0c72 0xa5e25985ed0642 0xa5e14b88af0e89 0x129a190c2ef1181))) (q (q (w 0xe1626d84dd088e 0x15f600284d51501 0x26e22d2cb851535 0x9b618e831f04da) (w 0xb1c4eb8c290c01 0x1cc3e145b18586 0x34c5d641cd839a 0x1c0442d86d481a7)) (q (w 0x16de42d86ce8b6b 0x1d7c18f81190b69 0x179e2b88a608bcb 0x273220ec4d50839) (w 0x22ec4d345f38ea6 0xf8e1f188028c1f 0x21d430ec8250d95 0x279439e835c8c4b)))) (q (q (q (w 0x18e6002896a8c67 0x21ea337c07f0d89 0x6745ec4671943e 0x38c31c401f803e) (w 0x19ce23384ea81c7 0xd6423083f510ed 0x19a443b43f589aa 0x10de498843688c3)) (q (w 0x221a012c0250bad 0x19c5f545d78aea 0x2b82033c151029a 0xf8426f84c300b6) (w 0x132426884e9118a 0x137e4ec8c1e8987 0x7942b98b651681 0x19a625f8b4a89d3))) (q (q (w 0xd2202bc0570289 0x10b2343c23105aa 0x17ba346c3650892 0x32460346978216) (w 0x1ab650089cc8d43 0x10b2358c2ef0575 0x1bfe26e81510792 0x1dca38ac28f0f01)) (q (w 0x66c28f4721883e 0x30141a2472d8332 0xb642a24733829a 0x1ce601186f48a8b) (w 0x7b400480df0605 0x15c461a41ed8046 0x179e2f387268607 0x305a39ec7d70e4d))))) (q (q (q (q (w 0x25443324745839e 0x1c9a3a4c4bd0972 0x2d5453447579416 0x8c34a80f28ebf) (w 0x29a2079c0630c3e 0x1b641a682c10fc2 0x18c417c87d31586 0xb0430f8701049e)) (q (w 0x3cc18e8023069a 0x5e2079c9391682 0x5fc0dc831712fe 0x5fc079822882ff) (w 0x3ce1a6893914aa 0x1fc3e9814b0ced 0x93c3a986950c62 0x11fc18d81190092))) (q (q (w 0xdc2024c7010442 0x17bc013856d06ae 0xc5c241898d0012 0x5fe36087008297) (w 0x1c040bf888d02d5 0x9c1b883890046 0x52c18e824f0ea6 0x1dec01182c101de)) (q (w 0x2e9c0bc81c10372 0x12411181e3069a 0xb043bd81790372 0x1ee45d38b41069a) (w 0x17b2024c0230aea 0xc6a0a5c48b0b1e 0x1240ec8b870bca 0x3ca024c34d0046)))) (q (q (q (w 0xd3402489390ef6 0x279c2d98a668093 0x124120823d02f2 0x278c24681128093) (w 0x122444540f38bda 0x29a44f180f309f6 0x15ba079c0490bda 0xc7408c82450046)) (q (w 0x9040bc80f30526 0x22b40f2875e81e7 0x8c079834d1072 0x76442040f38092) (w 0x126011804901e6 0x3ce02480230c4d 0x5dc0ff8a5905f6 0x8c42081fb069a))) (q (q (w 0x7ec2d587b082ff 0x2f1a0dcc0230ec2 0x6e418f81190046 0x1ddc408422382fe) (w 0x5dc011834f06a2 0x232c2dc87b0847b 0x9060b980230bde 0x88e11181650631)) (q (w 0x16dc552885b0db1 0x80c08c85eb0b36 0xd4413682c105f6 0x88c0bf8701069e) (w 0x2a942db426d8046 0x8c16082230e02 0x2a9444686ce85f3 0xbe408c831d049e))))))))) (q (q (q (q (q (q (q (q (w 0x8c16082230e02 0x46430885b685f3 0x17b43b0849f063e 0x88c38082f90b36) (w 0x317434442f98046 0x1c0417d82f90db2 0x58402480230d8a 0x216c35e42f984da)) (q (w 0x7ec18f81190046 0x9b40b082f9069a 0x9020fdc0490e02 0x1241a68247163e) (w 0x6e418f823d0446 0x174211ec17f03f6 0x127c25b83c11126 0x124c2d5899109f2))) (q (q (w 0x5dc18088cb0296 0xc6c11e831f02e6 0x8c0bf81fb0372 0x6e418f81190b6e) (w 0x1c040bf822303f6 0x33436a414b8046 0x16ec43a417f8d3a 0x58436280230daa)) (q (w 0x52c079877b069e 0x1a72024c7010092 0x12cc60540f38192 0x6e626986728297) (w 0x1c9a0fdc2070cd9 0x1dac39342238b32 0x9064a889b2847b 0x91e0e9839b0a85)))) (q (q (q (w 0x1c9a136c2450d11 0x1d1c1a342f98afa 0x53a18cc6e70dea 0x269c06b80d1123a) (w 0x136c26c814d07aa 0x189403b8b4686a3 0x136c26c83d5134e 0xd4408c811f0dba)) (q (w 0x2d1c64e84a686a3 0x1b2a1b8c0770292 0x1bbc1b8885b0e72 0x46430e86dc86e3) (w 0xdc40a78c9b10ea 0x1bbc35583510dde 0xd4626886f109aa 0xbf617e8ae50bb1))) (q (q (w 0x25621b8c06310e9 0x1dbc0a94389848a 0x89c112806302f6 0x5e21e0c5f5038a) (w 0x1b1223fc243047e 0x17d4236448980fa 0x1c9c139873a88db 0x24341d685de896f)) (q (w 0x1dc30386470c9e 0xfe1e583cf007e 0x6bc12c82c308ad 0x15603e805489a7) (w 0x26d402485670481 0x1c9a120c2f312fa 0x15e413f42f387f6 0x9a6134872684ff))))) (q (q (q (q (w 0x1c9a137c26f0e4d 0x16cc39343fb8b5e 0x15be2c987268acf 0x1c9a2bec5970e4d) (w 0x15e42de44f789ee 0x165e3a987268b27 0x1c9a27ec57909f9 0x1644393458d8b1a)) (q (w 0x9f62bc827c8b23 0x1c9a2ccc5ab0e4d 0x100439343f787ee 0x163e2c787268803) (w 0x9ea139c2730e4d 0x16b4393427b8af2 0x9d613a87268b57 0x13ea2d6c7ed0e4d))) (q (q (w 0x15e440044fb8af2 0x16ce41587268b5f 0x1c9a2dbc63f0e4d 0x130439345b9913e) (w 0x16ee46987268983 0x1c9a2dec7310e4d 0x15e449445e59122 0x18762bc87668bd7)) (q (w 0x1c9a312c9790e4d 0x3dc393440f881e 0x189e507872681ef 0x2522318ca0d0e4d) (w 0x27c4393463f8af2 0x173e2e787268c9f 0x2a22336c9ef0e4d 0x1e6c39346738af2)))) (q (q (q (w 0x22604487268d57 0x296235ec5791669 0x15e44d746c18af2 0x1bf62bc86fc8d97) (w 0x1c9a398c9890e4d 0x2e04393473b9406 0x1d865cd87268ea7 0x26fa3b3cb990e4d)) (q (w 0x232c393476b8af2 0x1dce62187268edf 0x1c9a3bbc8890e4d 0x153439345958b2a) (w 0x41608287268a9b 0x1a4a3bdc5791609 0x15e441146938af2 0x1e262bc87908efb))) (q (q (w 0x21223c5c9070e4d 0x3d4393478f8af2 0x10662bc841881eb 0x18d228ac5150e4d) (w 0x120c39346358af2 0x121624287268907 0x1c9a3a5c74b0e4d 0x15e433046658cca)) (q (w 0x100e2bc84028cc3 0x1c9a3c8c5791159 0x1e7439344938926 0x1e762bc88548f37) (w 0x1c9a3cfc57913f5 0x117439347a3904a 0x1e962bc8b7288bb 0x1c9a0f0c57903c1)))))) (q (q (q (q (q (w 0x13c393452d8a5a 0x1eae2bc8840809f 0x92a3d8c9a90e4d 0xd4c393424b8af2) (w 0x1ece4db872686a7 0x4fa199c3330e4d 0x18cc393413f8af2 0x18e62bc86388c67)) (q (w 0x38a012c0250e4d 0x17cc39340e38af2 0x1f4e41387268be7 0x1c9a3ebc57912dd) (w 0xfd439346718ce2 0x107620e872687eb 0x1c9a181c3030e4d 0x15e43af47498e92))) (q (q (w 0x133626687268af3 0x58a1a8c3510e4d 0x1d1c373416387c6 0x19b43c9831e87c7) (w 0x1d1e1798a648e4f 0x297a3afc57517b1 0x3ca3f0c1e709fa 0x5d429147ed82ca)) (q (w 0x1b541648b788a47 0xe1a3fbc6f50d3a 0x12ec2f5438784b2 0x19da2f5c35b073e) (w 0x5643ad467790ae 0xd4c22f83e48eb7 0xbcc1da883d06ba 0x15f21f2c4850ec2)))) (q (q (q (w 0x13dc22e445f849e 0x1d861cf848488bb 0x1ed23fdc4b511e1 0xdf42d447b58232) (w 0x185c30486670cb6 0x171a1bec2c3058e 0x2f5c15346178596 0x14bc3cd46678552)) (q (w 0x30405382229003 0x29e20f829918e6 0x1d5c24180ab0ecd 0x26142f740c18c4e) (w 0x1ff42db84b1083f 0x103c17984d508ce 0x117e2cd845e881f 0x136c26c845502dd))) (q (q (w 0x1156572817882df 0x89410681dd09f9 0x66c0bc85f50452 0x8963f08008841b) (w 0x120e1ac852f0b5d 0x16be10d87f30df1 0x4ee1a281190275 0x1da2313c0eb0c71)) (q (w 0x86c36e463985de 0x23241f8421b8b5e 0x219421784070142 0x53401d807706ca) (w 0x4a40a040a182a2 0xb8c010801a8b5f 0xa8c1a4402182ee 0x16be4a085ae8dbb))))) (q (q (q (q (w 0xca43b184d31255 0x1da61938bba8df3 0x1f861cf884f092d 0x14de1a4853702a1) (w 0x66428583bf0809 0x840ca8178877f 0x6560628b488043 0x101620b84cb0be1)) (q (w 0x172c2e485a111c9 0x132e25a84ec882f 0x1822276c3d509b5 0x125a2d0c22f0462) (w 0x13ea208c3f30822 0x1d040048113033a 0x17c63ea827c833b 0x20200ec1730039))) (q (q (w 0x21d41568ba10076 0x17d4547408190b6 0x65c48585208e83 0x1fce29885f505da) (w 0xbcc1a980f10ff9 0x1ca408086e681e3 0xd4e39586f50daa 0x1ce03c80730bf1)) (q (w 0x854428804117fd 0x26c14289d700e6 0x28c15582a70f92 0x156c36a84150e52) (w 0x1dcc3954073867e 0x3540c4881880f3 0x140c1bd85c48137 0x8cc39542858a4e)))) (q (q (q (w 0xd241a386d5058e 0x8ce26b831509b6 0x8b4440823f0dea 0x2821bdc5f5003a) (w 0x5c4c5450381b2 0x1b43d481a502aa 0x4643408a7308fe 0x534050885700c6)) (q (w 0xc438080d902a2 0x5cc22084cd09ae 0xc41bd86d509aa 0x1354380844709ae) (w 0x5e422a89aa802f 0x13342fa887500c6 0x135c01887010daa 0x5e220801709aa))) (q (q (w 0xe220d2c44b09b9 0x47c196437b82c2 0x326a22ac3270713 0xc4c11681c509c2) (w 0x135e193811f068e 0x5e2293c2e918e9 0x1ec362847310da 0xda22adc5f500c6)) (q (w 0xf341e885fd07b2 0x216a1b4c15101aa 0x184438641a38346 0xd123b9c49f0966) (w 0x326a402c6f507c6 0x1b9c18c83130412 0x1972405c3e30d6a 0x8c37a82bb0582))))))) (q (q (q (q (q (q (w 0x4c437380af0152 0x326a057c1290d6a 0x9540f881af03be 0xc4418988050632) (w 0xf8c35a86e7029a 0xb341a5872883bf 0x13543008181143a 0x35401e87010bf2)) (q (w 0x1a740a68c9b10b6 0x49c197832b11b2 0x46404a82590622 0x4c437380b10152) (w 0x1b5438b81290d6a 0x2a417c40b1815e 0x95642d87008153 0x2bc36a81190152))) (q (q (w 0x13440b140af8162 0x326c03d85168163 0x4a435a81310dce 0xa8418840af815e) (w 0xf8c373814d100a 0x36439c86d482c7 0x1354380814d09ae 0x4a437386b5015e)) (q (w 0x2682057c1190262 0xcae1a38345035e 0x2b2197c4d50e8d 0xb3c51986c50c2a) (w 0x1c32056c69d0e52 0x1cac523816f096a 0x14e4056823d029a 0x106c1ae837714ca)))) (q (q (q (w 0x2ac34e857d0b36 0x1c3b380c301c2 0x2bc24b849f076e 0x11411a40ad8802) (w 0x2b438080af02fe 0x19c07d40458daa 0x6f4100817881c3 0x2440458af5022e)) (q (w 0x38434281550066 0x18c52389410172 0x5440a683d30886 0x1b9c24f84db09b2) (w 0x1c0438680d912aa 0x2bc1db8497015a 0x1b5438680450802 0x12d444d86b4808b))) (q (q (w 0x10040578497008a 0x1b5405687010dce 0x2bc06c8234808b 0x2b4255870d0e02) (w 0x36425a876c8117 0x100405784970116 0x2272045c0ad0e02 0x9d437a857d0652)) (q (w 0x24639584010046 0x11636a80450115 0x1c32045c0910dcd 0x22c11e84b30b46) (w 0x2bc28a8497093e 0x116200804504ea 0x142cb85510445 0x2bc200849d008a))))) (q (q (q (q (w 0x2bc0038a65000e 0x2bc33640458802 0x1c3426a863c8123 0x21d2056c49f09a2) (w 0x22c26d86d5078e 0x126c24f80ad047a 0x2bc0e28543072e 0x134438684d50e02)) (q (w 0x100411184ef0122 0x1bd2045c71f008a 0xacc194894506f6 0x274426c85e30d0a) (w 0x386268870d09aa 0x5e418a823f09c1 0x22fc3ac83cb07a2 0x1c3c0e983730d8a))) (q (q (w 0xe5c1d2854306ae 0x127c25284a10936 0xfec11e872b01c2 0x2bc04a8007000a) (w 0x134438684d50e02 0x166c27780910dce 0x88c27c871f0afa 0x22e0458401008a)) (q (w 0x17e42ed82810c01 0xe9c0e981cb1166 0x150c29e890106b6 0x2540038397074a) (w 0x384056849a81c3 0x12ac2e285c9036a 0x2bc38f808b0e52 0x1b9c26884d50e02)))) (q (q (q (w 0x15f42cd84ef0122 0x22e02284010446 0x30c16082b70da9 0x12ac34685c910b2) (w 0x2b638687010e52 0x217c2ef88ff0bc5 0x229432b86590c36 0x1cac01f83d507b2)) (q (w 0x5ec05685c1047a 0x13dc38b87c50a12 0x13bc2cd808b0a72 0x100404a82230afa) (w 0x134438684d50e02 0x28438b403f808a 0xab40bd8a5f0117 0x24da056c70101b2))) (q (q (w 0x7742438145040a 0x17d42c680ac81c3 0x14127804509aa 0x2b601f82750daa) (w 0x1bd40e9819102a1 0x1c7c0f785cd0a86 0x13dc2988179072e 0x250438b83670936)) (q (w 0x11041c8886510b2 0x17542e986b50356 0xaa4160884d055a 0x2bc056856f09de) (w 0x93c04886e70802 0x1b5406c80a504de 0x1354380803f04ea 0x2fcc35a40ad808a)))))) (q (q (q (q (q (w 0x1a74051884d128a 0x1b5406c88790552 0x2b439484d50e02 0x11401f824f04ea) (w 0x157a01fc0910dce 0x12451c40458826 0x134438684d5108e 0x24442380448123)) (q (w 0x28c167869d128a 0x12ac394829d0582 0x93c15484d109aa 0x11626a870101b2) (w 0x24626a888d0e01 0x36442b84130d09 0x1c0406c8c650582 0x5e41b88472815b))) (q (q (w 0x137438b83150a62 0x1c0406c826b10ca 0x1bd4164869d128a 0x1354268870d015a) (w 0x93c02280910bea 0x45e02e813c81f7 0xc543958c010d6a 0x3ec37384dd184e)) (q (w 0x1bd4164869d12aa 0x174c2208391015a 0x11404882c10baa 0x1354052824f015e) (w 0x2c4a048c4d10e1a 0x1372056c94505de 0xacc07dc42d0792 0x1c0434e80cb02a2)))) (q (q (q (w 0x1bc537413d8e1a 0x1c106819b047e 0x55409f416f8bea 0x1ad418a849f00b6) (w 0x12ac22a875109b2 0x2e1405681790e52 0x1bd4373813d128a 0x1b54011879704ce)) (q (w 0x1344380870d0122 0x1c500803f09aa 0x291c1884091800a 0x4fe01186e707c6) (w 0x272c386879d008d 0x87425a82af05de 0xfc0aa8141097a 0x140038a01014a))) (q (q (w 0x56418a417f815e 0xd1416088ef006a 0x15d453740358e2e 0x2940b980350336) (w 0x1bd400280071402 0x272c5c140358046 0x1bc035803502f2 0x1cac194817f0d0a)) (q (w 0x93c057813f0b16 0x2cc00280071402 0x1bd413387010dce 0xbbc39440358046) (w 0x127c25e821d1336 0x55439581410652 0x154c3b486b50b16 0x2bc01a86c500f6))))) (q (q (q (q (w 0x1c50080a5049e 0xfc37380b3000a 0x1a1201ac0230dea 0x1ad20bfc6d5119e) (w 0x6d60aa8191909a 0x43401985af0321 0x1c50080a5036a 0x1b9c0bf80d9000a)) (q (w 0xfc13d828f0daa 0x136201ac701006a 0x1e9a086c70d0566 0x125c24f810d096a) (w 0xd405980af021b 0x27fc124417f8122 0x2cc00280071402 0x27fc50341b5815e))) (q (q (w 0x5fc0578005037b 0x2cc00280071402 0x624302417f8122 0x36444682ad175e) (w 0x145008b528403 0x2cc00383b70fb6 0x8160bf8091015e 0x42638082710211)) (q (w 0x2cc0038a6514ea 0x8140bf8091015e 0x77e52381de8123 0x8163de8c51041d) (w 0xfc0bf829304f5 0x12ac35e85c8841f 0x13540de421d8e52 0x2cc00280071402)))) (q (q (q (w 0x1e343ff8716837b 0x13f453281fd008a 0x4244f18b870e3e 0x2cc048859b037a) (w 0x9dc36a803f049e 0xc7400280af000e 0x3841314045815e 0x13ec2c284f10e3e)) (q (w 0x4fc0fe816f0e2e 0x134409e8945170a 0x93c01f80af0bea 0x140038a01014a) (w 0x6d40bf859b0526 0x210a048c045041e 0x4fc2c585930ed6 0x6d40488035027a))) (q (q (w 0x2cc0bf8293041e 0xfc02280af049e 0x246278871e806b 0x2962c383e90219) (w 0x2e40ac84b50281 0x2bc04a81df0167 0x3860118045007e 0x1604084c60512cd)) (q (w 0x113c228812300ee 0x21940a68151085e 0x43606587170f8a 0x48c03b857b0211) (w 0x10bc052844f08a2 0x434432814d02a2 0x2bc04a87170f8a 0x32c01f80450dce)))))))) (q (q (q (q (q (q (q (w 0x1b14576869d0e02 0x1c0434e80cb1466 0x2cc0c840a581c2 0x2ce02286e7015e) (w 0x1ca442b84c70d09 0x1b5412c80d910f2 0x57c0fc86f481c3 0x1db436a825901c2)) (q (w 0x1b5406c80b30d3a 0xfc02286e7014a 0x243426d40a58e02 0x269c0c583d506ca) (w 0x3ec30286070c46 0x5340a8812300ee 0xab4059c1ab1466 0x1c3404a82a901c3))) (q (q (w 0x1143738259014a 0x3ee38080d9007e 0x11dc116898b1395 0x154c0f981550066) (w 0x14362808300f6 0x8c37a80df000e 0x1e0435880468107 0x1ec08b85528213)) (q (w 0xfe4362808306ba 0x77c05c80b50212 0x3ec36a802301be 0x14052870d027a) (w 0xfc02280af012a 0x304c3954083806a 0x1bd40ef858b16d2 0xd405780950046)))) (q (q (q (w 0x1b9c01f808307fa 0xa6c36240a5808a 0x1a14160815b0f82 0x215c15487f70d6a) (w 0x96434e80c9174a 0x25ec36240b58daa 0x77c42588510d0a 0x2d40ed80b9148e)) (q (w 0x1b9c0578095014a 0xff401a803f008a 0x1dcc48440838106 0xbbc39484ab043a) (w 0xd400382910582 0x1354268813d0e02 0x2de2003c03f0106 0x1b5412c80d901c2))) (q (q (w 0x1344380870d000e 0x1b9c04a808309aa 0x1e2003c03f008a 0x1a845d540358652) (w 0x16ac1f083e6807f 0x2fb4275881516b2 0x1e60b2847b05f6 0x1b5436284150555)) (q (w 0x242cb8b208107 0xffc3a9831e812b 0xffc3b34095812a 0x2d646c869c814b) (w 0xf0a04ac0950149 0x5840d38485077a 0x1074231884b0d0a 0xbcc21f80190112))))) (q (q (q (q (w 0x8c36a80b509aa 0x6608c8917012a 0x110424f84650fa1 0x641798089092e) (w 0x125a00cc4d5012a 0x110417984d510c6 0x3ac15f40b58112 0x18c40bc40e184e6)) (q (w 0x13e4362823f0486 0xeec1cf807b011a 0xf943e6868511f2 0xdbc395884b0976) (w 0x118c21f886706be 0x236434e850101ca 0x2d408c812f0d6a 0x110420e870d0032))) (q (q (w 0x1fd407086d50112 0x1b1200cc4d505e6 0x2d6519808d8e4e 0x2d200cc0190129) (w 0x135424b84650112 0x30c41982f30032 0xdbc07884f8812b 0x1f4c21f840f08ca)) (q (w 0xbcc00c8095014a 0x117c154401989aa 0x134446840958b92 0x2d626a87d2814b) (w 0x1f3a070c57305b5 0x8c47640e589aa 0x762b9801c81e3 0xf5a07dc4d50b9d)))) (q (q (q (w 0x15d400f41099722 0x43626a8410803f 0xd1a08bc19f0c7d 0x56e0a7813f8616) (w 0x1bcc37281010e45 0x12b20b7c7250da6 0x137448684470886 0x894134417f89b6)) (q (w 0x1c6404780df121e 0x66c3f983211422 0x13542fa82ef0f42 0x7d44724191928a) (w 0xd141a483d9051a 0x69e3a885c90b96 0x6d636d82cb0e0e 0x23520dec2f3092d))) (q (q (w 0x76e26a84f90b22 0x2334154857f0855 0x1bfa066c2cf019a 0x253c64941f98882) (w 0x291c40541fd86ca 0x1b9c1918c1c841f 0xc3c0208310843b 0x2e40158008847b)) (q (w 0xae0aa8111022a 0x932088c4d51545 0x1560f38c3900aa 0xd24278832506f9) (w 0x1c7c3e4892b068e 0xb9453f8228822b 0x2442133c023048a 0x22c436a41e783ce)))))) (q (q (q (q (q (w 0x9be38a8a1084d7 0xaf2138c19b0516 0xeac26d427794fa 0x4aa13dc3d5079a) (w 0x2f2140c259191a 0x6a430940bd8bfa 0x1f243aa8323064a 0x11a445e428b9476)) (q (w 0xe844cb428d89aa 0xa6e4a08760851f 0x8aa157c4f90b6d 0xd72115c2291362) (w 0x148215bc4d50ff2 0xe720dbc1b7037e 0x1b120dfc5ff0c8a 0xde426e42bf86f6))) (q (q (w 0x12945e789a7085a 0xb9603b89d285b7 0x10602080430a85 0x1bc436787330dc1) (w 0xc2e0d7887285f7 0xd72159c4d50565 0xc3e3cc8741192e 0x2ca1a5c7b70cbd)) (q (w 0x216c5bc82ad0242 0xd6e0ec86c48167 0x5e21b8c1330239 0xdce539834b8696) (w 0x14bc3c143778232 0x32421d5c76f0f36 0xeee0a68a330232 0x1c1a159c4d10565)))) (q (q (q (w 0x1bbc16c883b0fb2 0x8c26a87050df6 0xf0e37f8710877b 0xec39c82d90019) (w 0x32c41a81510786 0x1b3a1dec2b3077a 0x1a541e180cd0dfe 0x135415983bd0e02)) (q (w 0xf0e050871a877b 0x13642e485dd0689 0x1f6439543c985b2 0x1ce415982d90792) (w 0x1dc26f43c98e52 0x5440a681b303ea 0xb642e58349068a 0xacc06584b70dc2))) (q (q (w 0x1c4426a86fb077a 0xf2601183c90de2 0x1bfa04ac8e90129 0xf3634a87010566) (w 0x2521f2c3c909aa 0xf943678711059e 0x1c041de82b30d2a 0x1a7426884d50792)) (q (w 0x82e1058ba0877b 0x182c16a80b70051 0xd8426b89d90c1a 0x42fe800d10ae) (w 0xfac37f86f10dc2 0x4c01d842b07da 0x32c216814d02a2 0x9c2014c2b318ea))))) (q (q (q (q (w 0x278c384802109fa 0x1b1443283bb0ab6 0x1bfc08c807b0236 0x1344014814d02a2) (w 0x31d406583bd0566 0x1b3c164800c8043 0x54437f803b0de2 0x32c01084d1029a)) (q (w 0xd72006c2b318ea 0x1fc42e983f70722 0x18941fd85b905c6 0x13441de84d502f2) (w 0x1ec4481835c8043 0xe7c24786330446 0x22014c4f70a9a 0x66c036807d00fe))) (q (q (w 0x11d43f586c5000e 0x341de8029034a 0xa6268870d18ea 0x1c2205bc3f70f61) (w 0x1fcc08dc8650dfe 0xef415984d50042 0x3463a80cb09a2 0xacc014811a8043)) (q (w 0x8463a80cb09a2 0x841398c5a8043 0x8663a80cb001a 0x1bc436782c905f5) (w 0x5e2014c0cb0dfe 0x69621583e90e62 0x202138c3bd0566 0x4c29086cf02f6)))) (q (q (q (w 0x14c4216835f0dfe 0xacc2fa81510236 0x32c0068271077a 0x842688029060a) (w 0xeea006c2b318ea 0x1344014800d0196 0x361598c750042 0x4e29b817b0555)) (q (w 0x18ba010c37f0dad 0x12841ec809d0c92 0xa626c84dd121a 0x3426a80230799) (w 0x3634e84d10e1a 0x1c40a780431499 0x24341ec88830946 0x219426c84dd01ae))) (q (q (w 0x37c112408186ca 0xb043d088c11422 0x17d40a8853700c6 0x2760cd800d09aa) (w 0x108c43482df10c1 0xc439c809d0186 0x2f540044225801a 0x1d7c00f819302f2)) (q (w 0x68c53989c509fa 0x112437b82810ad6 0x21d403180d90bea 0x8943c2885b0232) (w 0x3401884d518ea 0x1bc4105834884e3 0x82e43a85f50f0e 0x31d4112878504e2))))))) (q (q (q (w 0x30fc106422589aa 0x30c4348a1104de 0xc426a8739013a 0x36436a409d801a) (w 0x9c604e86ff041b 0x9c4105c20b0d9d 0x89663a8225013a 0x23d40bc88810ab1)) (q (w 0x502138c00d0bea 0xd1c10d81551282 0xab2126c22d049a 0x8a40bd82b384d6) (w 0x175414c86d5049a 0x342fa817905ea 0x544031814d0232 0x15641168232849b))) (q (q (w 0x9c4241824d01c2 0x26b40a880630bea 0x1eea138c6f5001a 0xab416182c704b6) (w 0x1b40bd86d51742 0x3447a817903de 0x1dc0a6803b00c6 0xa6626a870102a2)) (q (w 0x1b40bd82b30da9 0x26b414c8483049a 0x5441388063001a 0x53408c83730dea) (w 0x111c106800d135a 0x1b622084d50e02 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,147),(6,1826968),(9,8781438344758422855702),(11,5050889511132036023468452597211225),(12,14429937778),(13,102816686727334),(14,8671005642625155195053),(15,1117019716348928135),(16,75262384594584995663503430),(17,1581239),(18,616567892599378012461369319538),(20,4612199482117128380486),(21,65288783368158364753338506),(22,62870636635062723996123271),(23,62871559003791606865297543),(24,123160269013145),(26,75262421379957609262981179),(27,53199119357152700186869899),(31,292766415130648601),(32,58830448975883),(34,1532051),(35,9150621010532305518689),(36,139102583791803),(37,8671014676765061988487),(39,75264155639667351533183090),(42,39549299741043916203008645304509743243),(43,8117274542246028517515),(44,869290946961055897),(47,100609676410927),(51,213858971205649),(52,12550856879),(54,5050891987012114594241097090474073),(55,9866182799),(57,1117019163639423023),(60,9187491980682259013746),(64,517970588506718295),(65,1035927981530742806),(66,9150449853955188408377),(67,65288783350142316842197135),(68,118761685311602),(69,126451488317462),(70,842257801707143214),(71,8523400165938068603033),(72,128650578813027),(73,4543774792309250191219802957250696),(74,36574212297355938035589142),(75,563009333223759931),(77,9187577483647861055495),(78,1040454674191671411),(80,62679075708950),(81,136352328237113),(82,1139534415279661201),(83,1103506163989913714),(84,1035946122198278258),(86,9187577549624263778454),(87,1269907),(88,15100747921),(89,34760196374116495291465750),(90,118761685434482),(91,136904366006386),(94,25993897478173524536410118),(95,954879131560116373),(96,1017931725769457778),(102,4464630028179209642009),(105,391845606865551379),(110,2068966728099994729561739118305286),(112,1058442131310518414),(113,6863013050369298194547),(114,118211057508499),(118,1058442681200550027),(119,117659959230615),(120,1013416029835452470),(121,10200997911),(122,124257096065138),(123,999920074092601458),(124,136349643186268),(125,75263971167721363864731762),(126,8191345276106266869906),(127,1135043461982658740),(128,563016478237351991),(129,1008906381753581655),(130,139103925870706),(131,562985691509088281),(132,71939720181063231424790663),(133,15906463915),(134,126458267345050),(135,534854175943384603354314457224),(136,1058466873140813963),(137,1058470170803527855),(138,70726403662499259624120368),(139,69822329095781459772366963),(141,1035951065503817750),(142,842273746907775115),(146,2139948428184489377798),(147,517946396431958042),(149,35738087776304),(154,102265051635847),(156,1058442131310518411),(157,824243948322521147),(158,15034138776),(159,2398342468351689973774),(161,83571004416057),(165,139103322128538),(171,1004398935513636999),(173,292766414593712142),(177,864793393505951770),(181,100065222246415),(183,76171477274730076348792938),(184,222104838832168),(191,4575229427277948829724),(193,139101979648157),(195,869295894494912657),(200,9187519002829107961998),(202,224851805790218),(206,581892876117889761751952605299),(208,5050894465311299362994449282572462),(209,1058448728514027575),(210,616550663192622989585234452502),(211,36573769616031117488955448),(214,14361747503),(216,136902151053358),(218,5111697113467735219579908082303041),(219,1071983718196191401),(220,1121520016703488160),(221,1035913683047768086),(222,999920077984972914),(223,3911052058430999183366),(225,128657760149651),(228,32340684347767820887670790),(230,463903200903553035),(232,544998782736703544),(235,9298275991628773335127),(237,70730536237639808068935794),(239,864793393506443282),(240,76473598008653389694763123),(243,1071986469458272395),(245,1819489987612540975),(246,5030616993865876554747850454548614),(249,35737349513230),(252,119303521886230),(253,1053945129088679983),(254,34760417735044828238143503),(256,289709102242615255323354742794),(258,264938815628590130272194052114),(261,74961665961860312945393751),(262,12214525975),(263,105565599793199),(267,69823804974938738677637293),(269,1135012671697158205),(270,460533341909480699150574215178),(273,124258908258418),(274,9150625515234129346675),(277,8781483443984602022030),(281,76169041899136145770946608),(282,8191047976401876213782),(286,32989308665867),(288,1139547607875936437),(291,58830449238027),(292,126458267099283),(293,8191318250108308570227),(296,562982392705753130),(298,14361747482),(304,282266651374322594358569009170),(305,8781708649256550039720),(307,589328980236372976143908847750),(308,100617462112370),(309,102266796138547),(310,9150454352606544199696),(311,1040432131384664214),(313,102816619585650),(314,100617327632498),(315,100617462005910),(317,6510190606),(318,819754100241612915),(319,837768498751094899),(320,71935329310973804155158543),(322,544999333499256905),(323,75264118782209098832527513),(325,36572404385814732717015056),(326,1013428124397052057),(327,8191277716612352000139),(328,828762948696744074),(330,1116998272919207993),(331,1139534413333717165),(333,8670938101276738822258),(343,76171477274750968814780530),(346,138551351279664),(347,968390482211733654),(351,1121502420356177966),(365,15053106167432971214870),(370,224854087524367),(371,824258249356419210),(372,1035927976699158551),(376,10133921821),(377,14430134386),(380,1035946121862733938),(382,75264413894063489994137742),(383,1116998273120780461),(385,8671010163816297185394),(389,31339235852329),(391,5132066194896056859745973108596905),(394,15033565265),(396,105565599793200),(400,1121523313090437255),(405,34456784205994930580324394),(406,824194469963718682),(407,1053960520640577650),(408,563013732276854829),(409,1058464120469282930),(411,1842040971433844776),(414,1121523865665241272),(421,9187451429042750029978),(424,1004408280489803840),(425,1135043458425634998),(426,222656742391880),(429,102815948431406),(436,252569087638516508125154099210),(440,102816619495563),(441,9187451429042951356570),(442,8486502191235264069775),(443,9187451429042951356443),(445,1121502421832638609),(446,2515315931222653408423709325582380),(447,128104312660038),(450,1837521980120236061),(451,4243233054552609906714),(452,824194469963718685),(458,16980582613),(469,1139547610426310770),(475,122059885224090),(477,12550774806),(479,8670987630975894544551),(480,67404108485591896326234134),(481,9150620954452581605398),(482,1035927975759634514),(491,71939720181063231424790694),(494,1058470169796796589),(495,517973337956999210),(496,123709286916241),(497,105565599793213),(506,1121522765482598514),(507,14295916658),(509,136905640812658),(512,14161174642),(513,70730351765679526212878451),(514,1139540462661181597),(522,126456051392551),(523,299616249887908094504495095852),(524,7785363769252576936051),(527,1139532766281089229),(536,224308761469016),(538,139102651064474),(539,616567892562534070508934848722),(540,8191327264457341714579),(554,100609676501021),(555,262461424392744853085664690216),(556,8120967241),(557,1837521980254421017),(558,9003069580891253350514),(560,8486502191785355919569),(561,119311441690777),(562,123709890961623),(566,8523400165387843002538),(568,136904298930380),(569,8781492448434943303822),(572,139103321661585),(575,98967926202513),(576,75263823593769874975285383),(578,120960709116018),(580,79724190720046),(585,1139547610090717298),(593,34759827421229969580310534),(595,1837521980522823709),(596,435807790716356108556700885127),(597,136354475982937),(598,4575211411229903487004),(608,139103322153074),(609,9335106467315634643089),(610,1040428282691068039),(611,9187491980680044454033),(613,1013428677374115997),(614,1121515066619011186),(617,2332739567355529043142499535036462),(619,122599909056541),(623,19647221482718797465067526),(625,100065222516762),(628,1135036313881764015),(630,6510313549),(635,129208120270962),(637,15436898419),(638,15705333875),(640,999917328266371207),(641,62679075708983),(642,139104597393589),(645,129207784300683),(647,102816619380883),(650,968374535534567538),(652,1121523315976364201),(653,9187550532427432255689),(654,74961924229805188339589289),(655,8486502173637977514081),(657,1139547610358931637),(659,1035950522056359959),(662,1121514514984001650),(665,1053964373361049739),(666,56630687973431),(669,122059885223958),(672,130305751867434),(674,9335043359741347110937),(675,122601989398551),(677,136901614207129),(679,128108071297046),(681,105562780327950),(687,12483526800),(689,4021867631414115401768),(690,4575283464424284061736),(691,139104664068210),(700,9335169522659897999475),(702,134154512908402),(709,1139532765609566362),(710,134705409581170),(711,134704335839346),(712,124808731189362),(714,9003029023752843591794),(715,842271545871089778),(716,139104933027954),(720,1842007985212497967),(722,6899906538517992513686),(723,36272091640008665385730100),(724,112434676557185976996626482),(725,136905641074802),(726,118211057238130),(728,117268202845092329975832614),(729,1017935575871864946),(730,14362787866),(731,9298276030116244635762),(733,1121520016703463538),(734,118761685827698),(737,1269807),(747,1040455772025577647),(754,1139547609486778482),(755,1058472919313989746),(757,9335110969269618843763),(760,9335043393282626437235),(761,71031291772857637833588850),(764,213856219643910),(765,563016481592983602),(766,216055242899462),(768,213308745809960),(769,34456636623030742931537938),(770,222652312666118),(771,224851335921670),(772,224853617901608),(775,3579069218500345184266),(776,66526963794007),(777,1918682085339255078928),(778,15772426415),(779,544999333566095415),(780,3186983),(782,1135044009322422387),(783,1949911),(786,1121515066753458290),(787,7932937721842857205875),(789,1139547610359202005),(790,3186995),(791,213310893555784),(793,1058472920589369458),(794,71939609680748272357286003),(796,1121523864993980569),(797,136349106503695),(799,6863013045421294633075),(800,224306009833544),(801,139103053611165),(804,3187027),(807,1121520564580032626),(808,102266997989527),(814,35738087784477),(816,76171514150219770190430323),(818,8523368657785053610098),(819,88859811129698100147765288),(820,1139532765072941213),(823,79724190687278),(824,623996741539576004203577925746),(825,6899915549564329934963),(826,85771570872342),(827,100065222246422),(830,1044962122311065775),(835,35737282355225),(837,9150404801458388541468),(839,1116992773347090489),(841,623997043918442713819720876147),(842,117659959230487),(843,139102986526891),(845,544992183451983894),(847,1121514516997619865),(850,1035881796203896879),(853,1139547610090455154),(854,71031291772857638706036870),(856,1121496924475826326),(859,8670811983992216232071),(862,138546586230899),(863,16980476061),(864,1139547061005746291),(865,9150422813659485626426),(867,16040943662),(869,9335169522659562455155),(870,837755302261776400),(878,292764215570391063),(879,8265105217604838694970),(884,1121502421832769696),(892,37783175091511413495488558),(894,9298280536463375671411),(895,53332220239894),(897,1134992877668802648),(903,128655343083563),(908,1040432681274704047),(912,74055451198996002899206298),(918,8191178623677325320289),(921,292766415130648598),(922,8228076619823022727334),(923,14315218372491477352488),(924,1499200),(925,8338874179505261527154),(926,9335174026812032729202),(927,8191327264457543311495),(929,828762948495417479),(930,4612167936026800963631),(932,9187519001731743850610),(933,842269348861263986),(934,92919940562998),(935,481917598943272974),(936,66526963753040),(939,124259243802738),(940,1121523314097250473),(941,139103321694361),(942,3691192334),(945,68723839295544),(946,123708011421850),(947,118207835979890),(948,35738087735325),(951,139104932823154),(952,10537361542),(954,3099395317540793450536),(955,1121520564311597170),(956,1040455773166362759),(957,1135043453257449528),(958,4665503919203952728194609931534451),(959,106114617548960),(960,1040432131183337622),(961,16980353224),(962,9150593984536427307062),(963,9150593972441799458873),(964,9298276034515498328114),(965,9335174024060434964594),(967,6863017558368448749683),(968,842274847359058035),(969,842269349062525062),(970,1425423),(975,1103481976277581939),(976,1040432130981970062),(977,102816619380850),(978,9298280537012527595635),(980,1035930179346415643),(981,842273197487636595),(982,842274297670213779),(983,130304208887976),(985,139102986346610),(986,120959835725851),(988,16040878255),(989,1918659564040838266886),(990,481917598876090382),(991,71939720181062681064751242),(993,463901001343385614),(994,15435751495),(995,563013732344274973),(996,66524816007216),(997,16980344949),(998,1139532765609935048),(1002,139102986346675),(1003,950359589014364275),(1004,1139477232688496696),(1006,517946946456313882),(1007,131407344877615),(1008,71032583247638320201138330),(1009,139104060432587),(1010,1139547609688015048),(1011,79169199677487),(1012,95667175825457),(1013,5838856217),(1014,1013416029835419671),(1015,8670938089180433309847),(1017,9187519002831188582569),(1020,999917328870744214),(1021,123709554950301),(1022,123709622509772),(1024,9335174024612338540658),(1025,15101305032),(1027,1121530463070650568),(1028,15503966230),(1034,1013431976446238880),(1035,8523220017002955939900),(1044,1139539913240846490),(1048,118209782145162),(1049,1269782),(1053,563016481593032760),(1055,68723839270941),(1058,1121515066753458342),(1061,213009),(1062,3959660566),(1063,118211661627592),(1064,385050),(1065,1139541563380875469),(1067,180241),(1068,48384350666807),(1069,5838921754),(1070,10402586679),(1072,9150625516330956480680),(1075,68725987016733),(1077,100616656593031),(1079,1171478),(1082,5838921742),(1083,8486502191785355919560),(1085,999917878962176135),(1086,1121523865061089449),(1087,1121520017039089872),(1088,1139539913307725997),(1089,56630755123282),(1090,8781492448434943303819),(1093,15772475614),(1094,47832514355250),(1098,16980467917),(1104,69521425950599285541626006),(1105,66524816048153),(1106,13282196221657587712070),(1108,13355319343),(1109,1058467972317143179),(1114,999917878961111057),(1115,1179670),(1117,224855966466058),(1121,195164521971718),(1122,1013431975707648145),(1123,990879889488969755),(1127,5838921745),(1130,8523395679382683443335),(1131,517946396431925270),(1133,66526292623385),(1134,999917878962077719),(1135,8781492448984833540251),(1136,134697892724818),(1137,198463056855046),(1138,3874275662226906292268),(1143,56630687957006),(1144,123709823844512),(1149,9187482952041386860713),(1154,11878801468),(1156,1139531660124684344),(1162,5436432410),(1164,999917878961684551),(1167,1071983720075436198),(1168,12550815901),(1169,106114214764697),(1170,136345952133207),(1171,63475173277808086433841299),(1173,68723839295536),(1174,129205167038618),(1175,134704335314994),(1177,122060555894859),(1178,1237006),(1182,68725986951197),(1183,12415672380),(1184,14832697501),(1186,14966702233),(1189,9187519002281500024982),(1191,63227757641747),(1192,136903762043084),(1194,136903761952921),(1195,91816201085015),(1197,68725986951245),(1199,139103993299117),(1200,138548934877277),(1201,139102986543277),(1202,1139547610493149365),(1204,139104932823221),(1208,1237136),(1213,106114617385105),(1214,139104932937909),(1216,824256598410534972),(1217,224853819105294),(1219,68727597441077),(1225,1121530462131069129),(1226,35738087718959),(1227,999910181373714586),(1228,9335169523761758757043),(1229,563016481593065532),(1230,544992186337779753),(1231,1269774),(1233,32340979549721143571333138),(1235,1837521980254511180),(1237,1121523865060974745),(1238,1121523315305160857),(1242,139104932954293),(1249,111611974123661),(1250,102816082509963),(1252,1013428126947156118),(1254,1058448728716075162),(1256,6510313489),(1257,224854087524358),(1258,68725651284021),(1259,1747432393037717551),(1260,35738087759897),(1261,1819489987075645487),(1263,12550750365),(1265,129205167055002),(1269,106115020095641),(1274,12550750355),(1275,1139532765609918618),(1283,8486502191235264069766),(1288,1040432681274695830),(1290,138554371711148),(1291,9187577553473695580328),(1294,517946396499173414),(1296,1049460773398061206),(1301,139104597303507),(1302,1071985919098724522),(1303,126456051392554),(1305,385046),(1307,463901001410535438),(1309,66524816048183),(1310,1171482),(1311,129207717437594),(1312,5838921775),(1314,10469466139),(1315,12483526683),(1316,1425434),(1318,56630687907854),(1319,126449676271630),(1320,562985691509047338),(1321,164378196393990),(1325,824256600088977543),(1330,1053964372689502346),(1332,139104597393580),(1336,1139539913509036205),(1338,15772401839),(1345,968374537145409671),(1349,136345952157783),(1353,1013431976714305625),(1361,1058467972987986059),(1364,12214525966),(1365,8744797145060078903469),(1367,1053966022628491468),(1369,5369282607),(1376,517972787932479526),(1384,134704335896755),(1386,14295900304),(1388,8597218688323234226386),(1389,106115221545133),(1390,1071953480082833547),(1395,9187478466036227449016),(1398,15503966383),(1400,123705796829338),(1403,106115020071065),(1405,136902151151776),(1407,517972787999858726),(1412,1071953480081793039),(1421,15503990959),(1422,123709823729818),(1437,128656887865482),(1445,999920077112828061),(1449,8191349782456284315798),(1456,1058470170803429546),(1459,122059884806219),(1462,8523238036351483216022),(1463,71939609680763665520074886),(1467,1013416030842986649),(1468,517946396499173398),(1471,122608969900166),(1474,824254950418882710),(1481,963872585039691799),(1486,4966629423),(1489,151044402599570505968350543878),(1496,118207768879242),(1498,1237039),(1499,222654258888719),(1502,105562780344367),(1504,123708011569297),(1510,6863017558368784269427),(1511,1837537373954220104),(1517,129206240559238),(1520,102816284008587),(1525,213858971246598),(1527,9335110970919422763161),(1528,270248417060904986),(1529,106114617417881),(1535,213858702778378),(1537,17833574498879821769162758),(1540,544999330344738857),(1541,123709823795354),(1544,3691102215),(1546,32989308600349),(1548,2029367053930761338907),(1549,16624648692778191305195530),(1552,481918149437308975),(1553,13429788190844796633130),(1563,6493974569610130817105),(1573,1121523314298642585),(1574,517972787932512298),(1575,15053083652733704405030),(1594,1826902),(1597,138548934615096),(1600,9297978736459637071920),(1601,819734303528910902),(1609,261224173362364431),(1611,1121515067961442473),(1613,3959660558),(1617,12483526670),(1624,19647221518752543628550150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2559980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fc37084730695 0x215c03182810232 0x1b3c06c887510b6 0xc42fa806d0de2) (w 0x26b426a809d0e02 0x1b600682250882 0x1b841d3895506e5 0xd8414087590946)) (q (w 0x1bc4367835f06ce 0x10b421581190076 0x17d40a681510dfe 0x1c04112800d0062) (w 0x83403684d5013a 0x1b626a809d0e02 0x2de404ec34109a5 0x1c40918152844b))) (q (q (w 0xb340c586210bfa 0x54e12c8b79055a 0x9360a687b50855 0x278a138c63510c1) (w 0x20214cc1130922 0x54443a82e90f0a 0x18ec224811a8567 0xace27182b30292)) (q (w 0x1d4438d863b11dd 0x135403683150e02 0x1b7c04042d58e1a 0x235a16fc6e30dd6) (w 0xb7c38042e381b2 0x124435b86ac85d3 0xf7408983bf0b4a 0x1b8217ac50b001a)))) (q (q (q (w 0x3401882f505d2 0xb7a174c4d509f6 0x13ec00680310532 0xa6626a806d0e02) (w 0xa6437081a30d9d 0xc426a82e90e02 0x68e16a806d001a 0x38c14cc0070011)) (q (w 0x3401884fb0a16 0xb56040871681c7 0x38c10582df8956 0x1b40d183050e02) (w 0x233c34040e389aa 0x29c40bc41a38da2 0xbbc173878f0d26 0x4aa174c4fb001a))) (q (q (w 0x9ac36a888d013a 0x3401882070dea 0x14e437384d50e02 0x13ec28580e305d2) (w 0x276006803100da 0x2554315830f02f1 0x13a4516848712d2 0x2740f283dd0226)) (q (w 0x3401885f501c6 0x1e3a04ec06d09f6 0x17e2071c00d05d6 0xdfc422411381ae) (w 0xba600682ef0bb2 0x46c061802104ed 0x861b282e90882 0x53213bc28102a1))))) (q (q (q (q (w 0x84255428186ee 0x31d438b84d502f2 0x3401880e300da 0x860368c7505aa) (w 0x17645e6852512ad 0x110438b84ab05de 0x5dc26a806d001a 0x840368c7505aa)) (q (w 0x1c34006803100d2 0x1b5406c82768043 0x1c042fa86f50dce 0x26aa071c02109aa) (w 0x149c38d82810a9e 0x1c44714277801a 0x2b0443a88a50312 0x253c38f86d509e2))) (q (q (w 0x1124223827706ca 0x38c00680310882 0x13540108701013a 0x1c0403682d500da) (w 0x18c17e402189aa 0x17d406c88750502 0x2164220806d801a 0x86010870c813b)) (q (w 0x82071c5530d89 0x25ec2af402189a2 0xa06010800d04ef 0x672174cbf30019) (w 0x4642488133147a 0xa040f2831f13ea 0x1e420cec02105d2 0x840118adb03b2)))) (q (q (q (w 0xc5449e86b485eb 0x8400689eb02c2 0x5e437e851c82c3 0x12417a872b02c2) (w 0x13f426a82e90502 0x13440ce80210e1a 0xa020cec00d128a 0x34018802117e6)) (q (w 0x3457b81608503 0xbd40bc41618042 0x34018870d02c2 0xa0426a80490e56) (w 0x248c35341618042 0xc54159893d00da 0x11040b082f7030e 0x124395870d05aa))) (q (q (w 0x1c0400680310502 0x67426a80210046 0x9a415c402189a2 0x84006819b05c2) (w 0x61e55585ee82c3 0x4120cec22b1421 0x843d9856708ba 0x4e2fa8012820b)) (q (w 0x60c32189551001 0x60e010800d0ede 0x1a2a140c31509b9 0xd441a2808509ae) (w 0x291c42d42b38042 0xc40b086d50573 0xb5600684d50e02 0x2411180ab010d)))))) (q (q (q (q (q (w 0xbfc53880a701fe 0x142c00f848f01c2 0x98c0bc82170b2a 0x8426a85f509ee) (w 0x7e006855f0062 0x240f682750f01 0x2b7439a846d098a 0x17d40cd8179047e)) (q (w 0xf8c15940878042 0xc400f8087014f 0x7e16a800d0abe 0x1c02055c2ef0e31) (w 0x2ac36a84d50572 0xb540bc823f003e 0x7e006855f0062 0x90c0ab830307ad))) (q (q (w 0x13542fa81730326 0x2ae00680310042 0x1eca00fc55f003e 0x1e1464140ff897e) (w 0xace22486fe83db 0x7b406c88750c76 0x4141a941ed8e02 0x416006803102c2)) (q (w 0xa040aa805d028d 0x110423e89551282 0x7c05d8105099a 0x1763868021001a) (w 0x124424387210b7d 0x85c2ca8a710aaa 0x17d427b826303ba 0x34018802109aa)))) (q (q (q (w 0x12fc0c340bb82f2 0x1ca2082c00d0062 0x58618a81478ea2 0x1c040068031010e) (w 0x7c02e80bb09aa 0x13545548700830f 0x1ebc101822700c6 0xc42fa84bf0bde)) (q (w 0x5e40c38353001a 0x18020c3c01f00ba 0x215c12381210226 0x24ac4c3884b046e) (w 0x41433f84ef0e56 0x340188087042e 0x1c2c0bc81ef0e02 0x135438886e10de2))) (q (q (w 0x61c00f805d0176 0x135438081870416 0x1dc4026849a810f 0x250413a80090b22) (w 0x312c10b8191011e 0x8426a82ef0642 0x1dd2026c00d0062 0x36400981af0586)) (q (w 0x129400680310466 0x4e395831509b6 0x111c00988cf0cf5 0x1c0414086d50886) (w 0x1340c181ef09aa 0x21c02e8179003e 0x136c0198c368027 0xce0aa849f1282))))) (q (q (q (q (w 0x1b5401988c710b5 0x4c0aa805b047e 0x3401884d50e02 0x1740bc801f009a) (w 0x17a2009c70d010e 0x24ac3704033897e 0x15b4019872b028e 0x8b40db8b7f06ae)) (q (w 0x1c6418183150b1a 0xbac4358b6f011e 0x1c0401085f50e72 0xc40c9817309aa) (w 0x82a019c0ab001a 0x1354380803303da 0x7e00980ab003e 0xd7c22088590da9))) (q (q (w 0x7c3f98759135a 0x1c0400680310026 0x28ac2be401389aa 0x7e01082690ace) (w 0x7742b487e30aad 0xc42fa801f02f2 0x3b4004401f801a 0xce00680310486)) (q (w 0x93422488570d11 0x1340508708809b 0x2f6c019855f097e 0x2e1443580c301be) (w 0x340188021003e 0x7e00984d50e02 0xc4173890501d9 0x24fc148405b801a)))) (q (q (q (w 0x4e403f800904ea 0x86c02d817901c2 0x34018855f06a2 0x1c3202dc021003e) (w 0x17626a870102c2 0x1dc41d1805501d9 0x17d417082e70e86 0x249a02ac00d0062)) (q (w 0x100413a80df0252 0x8fc09c84a90012 0x1740aa805502f2 0x84006803100b6) (w 0x1c3450a804c80ab 0x245ed803303ce 0x2e1443580c301be 0x17d400f805502e6))) (q (q (w 0x1354380800d0062 0x270c05c8144803f 0x834026849117b6 0x7c26a8701001a) (w 0x15242f740338abe 0x134002848f0e76 0x1354380820d0066 0x157c25f895f003e)) (q (w 0x135438081030042 0x220400e4005803e 0x29a00ec00d0062 0x5e407f8033803e) (w 0x4c00f801d0042 0x4a405c8140803b 0x2401984bf02aa 0x74121815701da))))))) (q (q (q (q (q (q (w 0x160068031000a 0x1c0401082b30785 0x1354380820d09aa 0xce00f801d8026) (w 0x1934189818913a5 0x11141f883c10556 0x2542178257045a 0x8341b282a90686)) (q (w 0x1c4436787870652 0xcc37886e10e12 0x8400f80050e56 0x1354380800d0062) (w 0x28434040058026 0x1354380802110ae 0x11f450b401f8026 0x840ba862507f6))) (q (q (w 0xa42019c00d05de 0x8409c800904ea 0x23ea026c00d0e86 0xcc02681790486) (w 0xce00682ef0062 0x24056858d0a15 0x1d0c01086b104ea 0x136006803105de)) (q (w 0xcc02680c3003d 0x46a00fc0050026 0x140068033802e 0x1c0400f820d0026) (w 0x282002c02109aa 0x7c0028709041a 0x4c26a87010042 0x46c22483c2800b)))) (q (q (q (w 0x1360098716803f 0x12b202ac4d50955 0x1b9c204802908aa 0x220c22c83d50dea) (w 0x15439484dd09b2 0x13426a870106ca 0x7402ac70d0042 0x15426a87010416)) (q (w 0x17642208028803b 0x141c3c585250e56 0x28406182bd02f6 0x1354380804d06ca) (w 0x4c010800d05de 0xa2026c70d003a 0x124c395811b084e 0x3400b83c507d2))) (q (q (w 0x13427c87010042 0x74009800509aa 0x1b3c2a380a0800b 0x13400280178e12) (w 0x4c26a87010042 0x2409887a2800b 0x841398be114b6 0x1bfa009c00d0062)) (q (w 0x83426a8701124a 0x1400984d50e02 0x1400987010416 0x1b4018401d89aa) (w 0xa626a8701001a 0x4c380867703f2 0x13600e800509aa 0x1fc46f85970639))))) (q (q (q (q (w 0x7644428473047e 0x3401880210bea 0x13344d6817880ab 0x1bfc2208021001a) (w 0x13426a870100aa 0x1c04106801d000a 0x13600284d50026 0x11041af87590349)) (q (w 0x151c014809d0776 0x8400e804d0d9e 0x4c380800d0062 0x1b52026c4d5000a) (w 0xca02ac0050026 0x84006805501b2 0x4c26a804d0e02 0x13400b801d000a))) (q (q (w 0x1400987010042 0x9dc018400589aa 0xc2009c005001a 0x75c002800d12f6) (w 0xc417480130092 0x1426a8701001a 0xa435340138e1a 0x1c34381893d0882)) (q (w 0x157c18a80490e56 0xc4174801306f6 0x13540028023001a 0x230c27a400589a2) (w 0x66c137819c801b 0x53c06180630027 0x4043894017829a 0x110445a401d8d9e)))) (q (q (q (w 0x167c30b818c8043 0x196c32086210a56 0x8c400a86070bfa 0xc60028a748053) (w 0x5a019c06f0c7d 0x1fbc3d040178aea 0x5c36240498026 0x15d4009401790a2)) (q (w 0x136002888a8027 0x4e0cd80330025 0x10c2019c3d512b5 0xb44304805588b6) (w 0xb440f5405b8066 0xca406386050ec6 0x1b64958c8080bb 0x1372037ca5303a9))) (q (q (w 0x265a010c0050042 0x1b1203fc0050fc2 0x142fb40878062 0x69c5f58736811f) (w 0x56c06b8231045e 0x112403d86ff10a2 0x274c01989a6812b 0x54437f814d00ee)) (q (w 0x2fac16989d6813b 0x21440ad834501ae 0x324a053c07b1466 0xb2c39940ab84b6) (w 0x36404e40ad81b2 0x2e636c87110e5e 0x7605c86110039 0x4b424b828f109d)))))) (q (q (q (q (q (w 0x10cc20c40b9800a 0x1e8402987be8177 0x37e4d3843080a7 0xf6c01040e19176) (w 0x3b62ba82708043 0x48438f80290f79 0x11640ad827b0246 0x13fc03d80171466)) (q (w 0x1b1439486e70e1a 0xa602684fd01da 0x18645f588510ccd 0xc8c06a81a90c02) (w 0x28ec3998a1d064a 0x1b54051826b0f92 0x13fc01487290dce 0xca417888168053))) (q (q (w 0x1904229843081ff 0x1bd2081c03308b2 0x188c0c640298052 0xd1c03a8bb71746) (w 0x374102407582b6 0x73c16b82d300ea 0xc9c5f8865c80eb 0xec42d340dd823e)) (q (w 0xca426d80970bc6 0x169c1988608812f 0x110c04b84a505b6 0xb1c1618235088e) (w 0x3640a687330232 0x14cc0044097800a 0x41600280f781ee 0x1ad2089c00515d9)))) (q (q (q (w 0x3da08dc07b1936 0x3de00282f3097e 0x25043fc80e701f1 0x235408d8105093e) (w 0x1b1404a870105e6 0xa402684ff0226 0x25600286e70e52 0x1c3207cc1130d89)) (q (w 0x23942e54095812a 0xc8c05a84590882 0x1ccc1a281f50186 0x1b636a82cb00da) (w 0x2f3c16b89d31345 0x35c1948763130e 0x1bfc0da83d901a2 0x13fc00e875102de))) (q (q (w 0x1ca43808449012a 0x1d9c380401d809a 0xdbc07b8162820b 0x30c3b3843f0232) (w 0x1416582f30e66 0x2b436a40f78daa 0xa437380f70e02 0x2b602680950e52)) (q (w 0x2b4373806d0039 0x254394802909fe 0xb940a6401d8e1a 0x7437a402982a2) (w 0xf4c454843c803b 0x1b600284b309ca 0x110423481431211 0x12cc51980c300da))))) (q (q (q (q (w 0x28cc2128ab280db 0x7422084e507a6 0x32c409f4095800a 0x35c03d80ad829e) (w 0x25448482d31466 0x1ca4259806d0e02 0x13f407686c50dce 0x1ef2036c04d003a)) (q (w 0x1c7c3b18075002a 0x1ec0a781210e56 0x1ca4373806d1466 0xa7427f80ed0d8a) (w 0x5639c804d09fa 0x12cc179841f155d 0x1194332406d800a 0x1a7203ac4af0962))) (q (q (w 0x15144ca87e908f2 0x7425987290dce 0x1b408986c50e02 0x54036c01d009a) (w 0x1c3c194832a812b 0x1ec0ad872b045e 0x3b608986c50dce 0x5414e804d012a)) (q (w 0x7842f640158e72 0x5aa04ac0050966 0x1a2c64d80b101ba 0x741a280850d1e) (w 0x2ac0a640f7802a 0x4dc5bc82a902a2 0x3da055c29501e6 0x56405540f787c6)))) (q (q (q (w 0x7404a80f70daa 0x1b400a8353002a 0x5637a801506a6 0x305200ec6270a3d) (w 0x1f2c2c1406d864e 0x129c27640ab87d2 0xcd40b8860906aa 0x76002801c81ef)) (q (w 0x2f208dc2df0e01 0x2b4091812113b2 0x1b14519807b10a2 0xa7428f800b003a) (w 0x87200ec0050842 0xc940c0884b0246 0x28ec3998a1d0516 0x1cc36a80a304d6))) (q (q (w 0x5438b811b003a 0x293200ec6e70e52 0xfa41cb842f0292 0x1abc25f858b0932) (w 0x141b28119023e 0x7600e870c80e7 0x2f60e585610a7d 0x308a08dc4090ee9)) (q (w 0x198c33585a9060e 0x4a619183250c12 0x4c60e581f70a7d 0x4a40d981a915fd) (w 0x4a627883450692 0x137c3028065029d 0x184c03380c7018a 0xf8a032c1710c02)))))))) (q (q (q (q (q (q (q (w 0x19e002814317de 0x1a7429487e700c9 0x166c22085c7014a 0xf8c26485ed1212) (w 0xd2419283230e2e 0x5645498908814b 0x19c05283e30992 0x9740374067800a)) (q (w 0x8240f8803d001e 0x1b44268c9b0ed2 0xf43ad86b4807b 0x19c1a283470286) (w 0x7400a87290a72 0x56404a403d8dce 0x1a74036c3e300cf 0x574261406f85b2))) (q (q (w 0x1a1411b8064812b 0xf8c34e80950fce 0x1bc1a483250646 0x9740ef406580da) (w 0x1a7403386b50ed2 0xf4032834505b2 0x1cac394801d0dce 0xf62348700803b)) (q (w 0x158a032c6150d89 0xecc1a282d3035e 0xca42f081f71336 0x19e49587290b3a) (w 0x13c42c182850235 0xecc0fb80670e2e 0x266c0d782d30bc2 0xca42ce892b068a)))) (q (q (q (w 0x7400a87290dce 0x140c36c401d8dea 0x52c2c586ae80cf 0x162c35a406d800a) (w 0xaf2037c00505e6 0x28c04ac0050e5a 0xb0416980ad0d8a 0xde4256840d0b92)) (q (w 0x35c24b83e90852 0x127c1d780c30292 0x11243a88611046a 0x1ca408f806f0e02) (w 0x1400e81190dce 0x1ce039870880df 0x1cc57881590d39 0x1c0446d8015148a))) (q (q (w 0x1b41f4801d05e6 0x1ca40378119023e 0x524050406d8dce 0x1b4395406f949a) (w 0x30c06c810480db 0xaf4134822a80e7 0x3ac2b981991506 0x1a6423c8680814b)) (q (w 0x214404340ad8e12 0x127c1608908820b 0x2562248a8b012a 0x53c03180a51491) (w 0x53406182f3140e 0x107c1d2411b800a 0x1f3402887830236 0x30c3b382f30ff2))))) (q (q (q (q (w 0x1902028c005029a 0xf841e586830732 0x113422284e507a6 0x181c1b288830882) (w 0x53c4258071015a 0x2543ca40ad800a 0x3f44628684812b 0x212c05683e9155e)) (q (w 0x344065814f001e 0x1c3400284c10966 0x13e407a8729012a 0x1c040a780c3020a) (w 0x54395814d00a2 0xada007c06d003a 0x3f41cf8549080a 0x2a427c87830f9a))) (q (q (w 0x3043b380b50ff2 0x742da800505e6 0x54007814d0186 0xa6c231405180da) (w 0x30405a87f909f2 0x1aec38086a305e6 0x1b6c06e80d90192 0x53406180510dda)) (q (w 0x1b400e8015001e 0xe7c3e6400f800a 0xea402181be80a3 0xaba021c8ef07a2) (w 0x1ae400484b90746 0x1b4451869c80db 0x16b40de80e701d6 0x46417985150ece)))) (q (q (q (w 0x35c021406d800a 0x7c1b281490087 0x48429c87110e36 0x220c0a4860e812b) (w 0x1c4438d801f0066 0x13e42d985b707d2 0x1c040918119012a 0x176c194811f00da)) (q (w 0xe5c037401f800a 0x1ae400f84b5163a 0x1b438081190e36 0x7e2ed8329023e) (w 0x9a430081ef02f1 0xaf415d8beb031e 0x1b1404580c301ae 0xb0449581af014e))) (q (q (w 0x7c194834505a6 0x5408f806d0e02 0x1b9c194801d0bb6 0x2e74362401f801e) (w 0x13e424280a5072e 0x19c409a894106be 0x281c3fc8375087e 0x176c0a680c30ece)) (q (w 0x2282036c00505e6 0xa0c130406f800a 0xc4418981af01a2 0x1c044958345029a) (w 0x1b9c194801f00da 0x3c00e8015053a 0x54404f8c92803f 0x176c26781370552)))))) (q (q (q (q (q (w 0x28ea036c0c30d92 0x43403684b50436 0xbcc3b381bd076e 0x7400785db002a) (w 0x7c04286c90dd6 0x180a036c0050232 0xaa419d809f0d36 0x1c0406c808b868a)) (q (w 0x1bac00e800f00da 0x21436480150dc6 0x2160a6806d803e 0x219c24284bd0d51) (w 0x11a423186e1073e 0x32405a86910882 0x30427c80850186 0x1b24007801d002a))) (q (q (w 0x1b240368255003e 0x2ec43b3406d803e 0x13e434581190666 0x1b5406080dd17e2) (w 0x1c6a042c329068a 0xa54042870100ce 0x7c0368329068a 0x5600e8015001e)) (q (w 0x1b400a81010da9 0x3e37a800f003e 0x4c061886f0091 0x13f433e40138ae2) (w 0x1dc60840138026 0x7607482f8802b 0x18fa00fc19f0095 0x1c0478511126a)))) (q (q (q (w 0x1457686c500f6 0x19e25f8ca28097 0x682036c9630fc9 0x5e2042c00508d6) (w 0x2594042878300da 0x13427e85190096 0x12e002800f15da 0x1fa036c9411945)) (q (w 0x14bc0368ca3133e 0x1ec02486c480ff 0x3c2b8807f00c6 0x2403e804880ff) (w 0x252a024c5710c4e 0x4440028941176a 0x1f6362807b1946 0x2403e80490025))) (q (q (w 0x1fc007801f000e 0x125403180528027 0x1ad4096894102a2 0x2431f80ff0186) (w 0x15d429780070e56 0x175c05d80050336 0x3c27e819b0c4e 0xa644188116803f)) (q (w 0x31402e4049800e 0x328c05c804880a7 0x1ec007852f00da 0x12c009801f0d8a) (w 0x14c519401f8dce 0x1cac024869d0072 0x13f433e86c50c72 0x3c0258013003e))))) (q (q (q (q (w 0x2a8c01540138dce 0x83c03382ef12aa 0x1fac0618bbd0d3a 0x1b1403d8a33027e) (w 0x3c38085eb0062 0xac071401f800a 0x30c0a489551422 0x274177839f0746)) (q (w 0x1cac09e8a470496 0x1c0400b8119000e 0x1b9c00f8005001e 0x1f9200fc013002e) (w 0x100c62584bf0742 0x1c09e8a470496 0xae00b80050232 0xcc06b89d301bd))) (q (q (w 0xac024c72b013a 0x4c00f8701002e 0xeaa009c6e7001e 0x11ac332401f8bca) (w 0x13a015c35706b2 0x179c48f835d07ee 0xe8c3198009033e 0x3d43bb8263073e)) (q (w 0x12e2b884f70a32 0x1b1403d80670bd9 0x13e00785990226 0x14e002812d051d) (w 0x13c025829d01d9 0x53a009c013001e 0x269c26c404b8f52 0x1c7202ec49f009f)))) (q (q (q (w 0x269c040406d81be 0x1fe4998a4c80fb 0x13e027806d093e 0x15a025c4bf0095) (w 0xbb43c74057825a 0x2fc02b816c80db 0x12fc359405787e6 0x16242cd84f10bda)) (q (w 0xb041a283090b0e 0x30c503877d07d2 0x189c0a8814f1936 0xda04ac0050062) (w 0x1a1414c8179045a 0x27625f831902da 0x11fc01b80570a65 0x14342829902f2))) (q (q (w 0x1a7c04a8063013a 0x924291803104fe 0x4c37387170042 0xde007806d0c4e) (w 0x1c7c22089191581 0x1dd202bc00509b2 0x160c1b181b30512 0x24ac3b184a1017a)) (q (w 0x1cac2788ac115fe 0xfa40bd80570e3e 0x24503863f0a16 0x13ec13d81510186) (w 0x15e00286270492 0x6bc11c8beb0c51 0x24ac3b180bd065a 0x1c7c39584f10652))))))) (q (q (q (q (q (q (w 0x2204ac02100db 0x15c03b80950a16 0x13ec1038627006e 0x4c37387170492) (w 0x1a7406384de806f 0x28cc0ad8231045e 0x1b14143807b10a2 0x4c373800f006e)) (q (w 0x35c4e9807c806f 0x15e13d8151029e 0x1f409b83d502fd 0x2561b2894f03be) (w 0x181c04a803300f9 0x253c02b807700e2 0x1c0438b805786ca 0xde00986e7006e))) (q (q (w 0x162412783091301 0x53c0618a0707d2 0x13e203ec00502a2 0x2204ac4930062) (w 0x1944573409d8666 0x3ac04e84f90eae 0x1d9c1db84cf1282 0x2541fa801d092e)) (q (w 0xca409d800505e6 0xbcc04a86e70e56 0x7600780370026 0x1241cb80670931) (w 0x140a78a4f0232 0xf8c1778034812b 0x524065832d0d3a 0xd600787170142)))) (q (q (q (w 0x7438086e7012a 0x1d9a00ec0370026 0x25603d899f176a 0x12e2cc804b0bd9) (w 0x9ec025805d00fd 0x35c4e9804f000a 0x2144519827b0232 0x1ec37380950e02)) (q (w 0x3c00e86c5000a 0x1742009c0370026 0xbcc2cc85e515b2 0x4c386401d800a) (w 0x4a4098837c8027 0xf541c2403789e2 0x1c40fe86070946 0x54223894f085e))) (q (q (w 0xd9406c887510b6 0x12e37186c90102 0x13e12c80d90165 0x10da02ec39506b9) (w 0x1444a84071800a 0x166c1f4807108d6 0x13bc27e85850b12 0x14c0044051800a)) (q (w 0x1e0c3f280070d6a 0x3742ba87790a36 0xda2028c25900a2 0x48c09080671266) (w 0x1b14428807b0232 0x1421084ff00a2 0x3c00986e70daa 0x1b5402786e680a3))))) (q (q (q (q (w 0x14600980510e02 0x21dc40383e911c1 0xdb446e4053800a 0x1c0958009044a) (w 0x214c4a8805d000a 0x3c10385730a16 0x16c450e405d8a72 0x544288beb082a)) (q (w 0x1c7c01b811480cf 0x19c362805d0e2e 0x3c27d85db0b82 0x1763e58584806f) (w 0x4c36a80370dcd 0x15c368403780a2 0xdc380804b009e 0x1b5201bc01300a2))) (q (q (w 0x7c4601404b8026 0x1f7411e82c70586 0x4ac194876314a2 0x13e12c80150e56) (w 0xde01b804b0dce 0x942d5853b0cc9 0x2d42de80c30a1a 0x9600280c105e6)) (q (w 0x1a441db80c91065 0xbcc012846f12a2 0x22012c0050daa 0x1d2405c869d0a5a) (w 0x1c39586b5020e 0x9400f80dd0056 0x3c01b80130daa 0x53402486e6803f)))) (q (q (q (w 0x1bfc22083ab01b2 0x7c38086d501b2 0x7e00780370026 0x9638080d91011) (w 0x2724273836b1005 0x1406187ed01e6 0x12e00288088057 0x3cc025402b8056)) (q (w 0x62a028c02b08d2 0x6ac2fe86211466 0xec09082e30022 0x9641548151029a) (w 0x1b0c066401181b2 0x1ac33c80b10d22 0x4437580d902a2 0x1b5427f80510e02))) (q (q (w 0x170c60540118046 0x2c6c36282f300ea 0x2c6c36281ad0022 0xaa008c0230daa) (w 0x14012801108ce 0x1b52008c0230daa 0x4438640258046 0x5f40fa823a8023)) (q (w 0xe7461087bd0e9e 0x48c323862906d2 0x214413d89d317d6 0x96401080f900f6) (w 0x33c06c84ff067e 0x1e0c499402181aa 0x141af836b173a 0x1c0401086e68057)))))) (q (q (q (q (q (w 0x9b2008c01101b2 0x15d40bd822902a6 0x1dc09086c5055a 0x534519806300d6) (w 0x8627f825902a2 0xaac167897b0d21 0x15d4122822902f6 0x18c03586c50cf2)) (q (w 0x8437581511466 0x44c52440218022 0x1c0401087670232 0x8602580c301b2) (w 0x4600280111011 0x1c0405a846f0d39 0x8406180d90192 0x1b1403d81510022))) (q (q (w 0x46012800515da 0x30640c287450e39 0x73c36a8259070e 0x157435f86a68043) (w 0x1b4403d83df1936 0x306201dc1cf0046 0xec12c8387082a 0x4438f8021039e)) (q (w 0x100413c40218046 0xb7201dc4930d56 0xc2c12886370896 0x1cac5db82350566) (w 0x8c19f870d0106 0x46406c871f039e 0x1b1443a885b0242 0x150424c404b800a)))) (q (q (q (w 0x14600284bf0d7e 0x216c08c804b148e 0x1c0438f81cf004a 0x13e436280210182) (w 0xfba010c0110046 0x12e2c485850816 0xfbc325809b0001 0x1614100859b0816)) (q (w 0x1e2427880bd0b12 0x4412c87170e56 0x1c0202bc1210246 0x8c02b80c10092) (w 0x94386871f09f2 0x13c438b40498022 0x74c000864b0096 0x8c0608259024e))) (q (q (w 0x53406780d50e02 0x13e4024800190b6 0x12600880250e3e 0x1642c386ab0601) (w 0x2b440bb817315b6 0x12641dc856d0b36 0x1afc18683e90bda 0x291c028858b097e)) (q (w 0x46400884f90046 0x940248001000a 0x8438f801109f2 0x861cb8c4c8003) (w 0x10f2018c0310001 0x2e741af869d08de 0x9ec4e98647073a 0x30c0a480d50192))))) (q (q (q (q (w 0x1ca2024c0050246 0x71c0d787bb058a 0x6143e18a37143a 0x194c326804b09e6) (w 0x4840a489d30092 0x1c0406a85390246 0x9640008a3301b2 0x1b1442880310d8a)) (q (w 0x1cc51940018062 0x4024c8510232 0x9438680310d8a 0x54458482ac8003) (w 0xc60608700804b 0x43a000c0010dcd 0xf9c1c783830872 0xa34275881515aa))) (q (q (w 0x1fb438080b108d2 0x30c00080d901e6 0x14636a804b800a 0x57c33a40578046) (w 0x2de412282c1069e 0x53408f8259004a 0x45198064804b 0x196050870080b3)) (q (w 0x1d9202bc05700b1 0x1dfc08440598232 0x59c122826700e3 0x215c0a8867900c6) (w 0x15c00886c90096 0x532039c0010046 0x436a804b00b2 0x30403240598046)))) (q (q (q (w 0x13e402580250376 0x401180570022 0x1c2012c05900e6 0x5ac122826701e2) (w 0x943538c9b00c6 0x15c008807300b2 0x28ca012c0010046 0x1b5401286c50096)) (q (w 0x2f0436640258046 0x40a6815100d6 0x4402b80250aee 0x6011805100b2) (w 0x4607980d90079 0x16241f48b670a85 0x1421e4025800a 0x12e00284ea807b))) (q (q (w 0x10ea028c00509c9 0x141db4057800a 0x196002882880b3 0xdd2038c00510f5) (w 0x144fb4073800a 0x1fe0028a2080eb 0x2b62040c005140d 0x145324083800a)) (q (w 0x26e00288aa812b 0x11a04ec00516a5 0x142c54047800a 0x29e002873e813f) (w 0x2d2a054c0050a01 0x1420140ad800a 0x2e600281c28167 0x92a05dc0050901))))))))) (q (q (q (q (q (q (q (w 0x1426340bd800a 0x3160028460817f 0x1e2063c0050cd1 0x140de4079800a) (w 0x3365b086c4800b 0x1b12068c1e50d89 0x88436240df83c6 0x3a610f86c481c7)) (q (w 0x1b12075c2190d89 0x271436240ed8f72 0x3d654186c481e3 0xa1a07ec74b0d89) (w 0x273436240ff840e 0x1a603486c48203 0x1b12082cbe10d89 0x13a436241098be6))) (q (q (w 0x4463c986c4821f 0x1b12042c2070109 0x29436241138c4e 0x45637486c4814b) (w 0x20a08bc001001d 0x46e2ec85d5125e 0x46a08fc0010de9 0x36c2fc411b88de)) (q (w 0x1a7408d870101a6 0x16c40e682c10592 0x10541358a1d055a 0xa7408f87170dce) (w 0x74352870081a7 0xa74069873d09de 0x2fa00ec117010e 0x187433040bf82ba)))) (q (q (q (w 0x34e23381b911e2 0x14e437386f90e55 0x47a06dc11f003a 0x36c373829d00ce) (w 0xa40068c4e80cf 0x2fc40918717002a 0x115c12b82a1053e 0x1d8c49581af0586)) (q (w 0x170429c872b0652 0x47c0338117003a 0x3603380490dce 0x36400880b50e01) (w 0x1c72008ca330186 0xb2401f401d8a06 0x13400640298d46 0x401b870c801b))) (q (q (w 0x1c5a01bc0010dea 0x12cc02e803f8122 0x1b9c12c8037001a 0x402786f4806f) (w 0xde07c80370dce 0x48419183251835 0xe1c6108c190246 0x1b9c12c871f0e1e)) (q (w 0xde01b800d023e 0x3414e897d0075 0x3e427c403b806e 0x12600681170076) (w 0x1bd400fc001003d 0xec00684f90002 0x1c0201dc70d022e 0xdc14e80c1003a))))) (q (q (q (q (w 0x7600684f90076 0x7438f80970061 0x17043738037053a 0x3427c811f022e) (w 0x36386811f003e 0x1ad423d81590ff5 0x47c00686e701ba 0x41c34e401d822e)) (q (w 0x47c024801d0052 0xdc008401d8dce 0x1dd2006c00d003a 0x3436a40118ac2) (w 0x74009811e803b 0x14bc04240138002 0x2940ed80f4803f 0x1bc040807301f6))) (q (q (w 0x2ac062402985e6 0x119c02980510c3a 0x1ac259806c8063 0x44c03e803100ee) (w 0x1c5c37380010dea 0x3436a8087007e 0x18fa018c013022e 0x77c0bd80bf12e2)) (q (w 0x1c043e2894f1582 0x4043871f0062 0x1b5438b8013000e 0x1a52018c117001a) (w 0xac419e40378162 0xbcc2dd87570106 0x23c07684670052 0x1c045c980a08053)))) (q (q (q (w 0x126259876e8077 0x12410d83890d69 0x405f80b10076 0x76009811f003a) (w 0x291c23d81590995 0xf3c425869d07a6 0x28400e80cb0d0a 0xa438087c5006a)) (q (w 0x1bd43738717001e 0x4c00680010daa 0x2ef44ca400d8062 0x1b9c0098001017e) (w 0x45c08f820f001a 0x21fa006c00d0002 0x3e23382f3018a 0x154a006c0f90019))) (q (q (w 0x403d820f017e 0x6009800d022e 0x2006c609094d 0x12342f84013860a) (w 0x44fa8001063e 0xd34075808e803b 0xa6000835b0af2 0xc6c4fa879f14d1)) (q (w 0xa600080290f56 0x248425f87d50d95 0xcd42b240318002 0x28ec19c8543075a) (w 0x1c7c01f899d07be 0x1b5438b87290d6a 0x176c0e280310dea 0x27c08589988063)))))) (q (q (q (q (q (w 0x4bc0638921097e 0xa401840358002 0xc6000835b010e 0x1f6419c845301ed) (w 0xfc51d899d08b2 0x1c5c39486b50146 0x277c37a870d0daa 0x21c01480310002)) (q (w 0x150c1e389828053 0x1cac01f8103127a 0x1af42c140318daa 0x4bc04a83e9007e) (w 0x1c7c39480310d6a 0x71406f870d0002 0x277c00040318002 0x1f1c22980108077))) (q (q (w 0x1164433899d04a6 0xfc3c486bd0066 0x1ca436a87170e56 0x1c7c386803b0d6a) (w 0x4604380290062 0x93c38b84f10049 0xa6000812f1242 0x412081b102f1)) (q (w 0x714014871e8063 0xafc3ae869c8053 0x150c49e8315078e 0x1b54395803f0d6a) (w 0x7141ad80310052 0x44043870d0e3e 0x1eac01840298002 0xc7c00040318002)))) (q (q (q (w 0x1a7415f86848093 0x53436a80c91096 0x4401480490232 0x1c5c01080bc8053) (w 0x1c72010c001008a 0x994000404589e2 0x1760f48000809f 0x2033c0d10001)) (q (w 0x4cc000406b8b2e 0x1be097800080db 0x2039c3170001 0x4c12f4077863a) (w 0x2061ad800080fb 0x2041c0df0001 0x24b400040858f5a 0x25e32780008123))) (q (q (w 0x204fc0f10001 0x26c00040a18ce6 0x2965b680008137 0x2055c0130249) (w 0x3f400040b5823a 0x2b60568000817b 0x2060c1010001 0x7ec00040c58a1e)) (q (w 0x1a603480008197 0x2068c7a30001 0x41400040b98172 0x6e00d800081b7) (w 0x206ec2970001 0x43c00040df8212 0x3d6088800081e3 0x2046c08d0001))))) (q (q (q (q (w 0x31c00040e581ca 0x6600c8000818f 0x22a000c3710001 0x21c38f40138026) (w 0x31c25f86968117 0x12ec245809c818f 0x4640a685ef0186 0x26d4072827d00ee)) (q (w 0x1c0442e8020813b 0x150c2ae8397013a 0x1b5438b803f07be 0x22c0088087038a) (w 0x136c05589148043 0x2b4012849f04b6 0xe5c00a813700de 0x184a00ac5430736))) (q (q (w 0x20fc4ea89d1058e 0x5435a8961056a 0x1cac01f83df0ac2 0x1c3436a86f50e2e) (w 0xa4043808b0042 0x2a40294015838a 0x324380869d08de 0x1b5401f800910b6)) (q (w 0x2bc0368119029a 0x21c00880150092 0x1ac20082228023 0x364009401581ea) (w 0x1ca439580a310b6 0x4e36a86f50e2e 0x863ab8073065d 0x2541f487c5085d)))) (q (q (q (w 0x1b5406c885b0232 0x13e404180210e02 0x62010c011010e 0x217402440118022) (w 0x8400887010daa 0x31c01d401180d2 0x3d41fe80948043 0x1a5c58e402980ce)) (q (w 0x17ec02240538966 0x1ca403b824f004a 0x2841a640258e3e 0xfa40298024808b) (w 0x1240e28067012a 0x302a012c011013e 0x37a029c4af07ee 0x1c42db84f90136))) (q (q (w 0xbcc002814b08ca 0x52002c01100a6 0x9404640158106 0x14422083c480a7) (w 0x12cc58e83a5076a 0x142037c09507d2 0x10ba038cb1d1676 0x1a540e0802706be)) (q (w 0x1c045bb834d01de 0x9c0098700804f 0x38c07580e9017a 0x1c04008806f011e) (w 0xc04a83e9000a 0x124012808700a6 0x3cc0588684800b 0x4e36a814d1096))))))) (q (q (q (q (q (q (w 0x1600281190022 0x1c0427180370299 0x2bec08a8178804b 0x1fb445b40278102) (w 0x4436a802702ce 0xde0248027800a 0x46400880d30049 0xdc01380050062)) (q (w 0x53c079816a804f 0x9c0b38165029a 0x9e01b81190022 0xc60a680f30da9) (w 0xc2029c4670111 0x9c01b811900f2 0x3c2013c011000a 0x19c06080cd003a))) (q (q (w 0xc60548028803b 0xc438085350345 0x2c403888030daa 0x27c04a83e908f6) (w 0x4427d801d0092 0x119c1e287008063 0x3ac01740378882 0x2ca014c61f0052)) (q (w 0x1a141f08029000e 0x3cc0a8885700c6 0x1b5425788030062 0x12404084b500c2) (w 0xfa401b80710962 0x13ec00e809f012a 0x4a003c011000a 0x1e00880070232)))) (q (q (q (w 0x36c1f3858f1325 0x302c58e8071076a 0x232009c08f0d8e 0x17442c780950006) (w 0x4c4018077071a 0x3b405b86c707c2 0x1840164013811e 0x20c00a80eb02f2)) (q (w 0x5602480ed0102 0x54244866f00d5 0x325c0bc401580ee 0x5a402480810a96) (w 0x12d42588803002a 0x9c00980510096 0x1c04780ed012e 0xda009c011000a))) (q (q (w 0x4c238805907d2 0x138a009c011000a 0x3c028870107c2 0x1ac0298024801f) (w 0x464007848b0446 0x1b404780ed016e 0x4400280070026 0x1c2338024800f)) (q (w 0x1400880130232 0x28bc002c0f900d2 0x7fc3654007838a 0x1c024400f8d82) (w 0x4603d8004800f 0x4e12982c5054d 0x14ac32a864907dd 0x171c2c384070702))))) (q (q (q (q (w 0x5f415182a51076 0xb3460440158b3a 0x4c10982150392 0xa4c2824013802a) (w 0x1200ac1770196 0x1e003811910a2 0x1d200ec02b0009 0x1dc00787d7003e)) (q (w 0x1c0408c80150092 0x140a880d9029e 0x1b74109400f89fa 0x1c008800e802b) (w 0x3e003804d0daa 0x20fa008c04d000d 0x2ffc05589d70586 0xf41af8b9d0736))) (q (q (w 0x5438f869d08de 0x35406480cf0186 0x8441168044802b 0x1bd405c8049038a) (w 0x1cac0a78119002a 0x440a888750e02 0x1403d8005001e 0x1ca435e8012802b)) (q (w 0x33c27f872b0e3e 0x1443a815101aa 0x3c003801500f6 0x1e36a8011000a) (w 0x122007c0350075 0x6a008c06d00ba 0x2009c2ed032e 0x2ec03f829910fa)))) (q (q (q (w 0x225421a895106ba 0x54442880c30232 0x56002800700f6 0x16c1a2833700a9) (w 0x9ec02f8687045e 0x1ec395870d0d3a 0x8c07f80150dea 0x560038005009a)) (q (w 0xe2c1c980a90125 0x1941ae8061014e 0xc011800f086a 0x11c11681190122) (w 0x1c340f988510aa6 0x1c011807b0dea 0xe0268015000a 0x7cc4c385a10205))) (q (q (w 0x1cac386800f8e52 0x5400186f500f6 0xe00380050046 0x4343fe80a706b9) (w 0xa640a78119147e 0x134001801100f6 0x10a001c005000e 0x26438087170f8a)) (q (w 0xc03d8a3310a2 0xe0268539000a 0x1e0c14c89630175 0x25f40bc8001072a) (w 0x23c3ef8519003e 0x22008c4fd000a 0xc841778085016a 0x4400b813d0232)))))) (q (q (q (q (w 0x1c04787df0a32 0x26002800309fa 0x84169800d0d69 0xf422084d9082e) (w 0x7cc118822f003a 0x214408c81510186 0x3627f800508b2 0x2cc15e874d0001)) (q (w 0x1c0425581a70582 0x1bd414e84ff001a 0x30c394870d0046 0x214408c80c502a2) (w 0x114c0e84001800a 0x17e4300862f05a6 0xfc02380410016 0x8c404c84590002))) (q (q (w 0x9ec0a88851045e 0x1c7c004872903e6 0x8c03d86f50e1a 0x60018005000e) (w 0xbbc31c85130035 0x116c220869d007a 0x1a72004c70d0862 0x10c422d800901ce)) (q (w 0xd1419b870d0066 0x8c37a82310e56 0x144c01e4009800a 0x2e237863901ce) (w 0x6c005805b0d39 0x8bc11880090582 0x8c37a872b000a 0x1bd400281f30e1a)))) (q (q (q (w 0xe407040098046 0x214405c81190166 0x1cac03d870104f6 0x1040ca80548017) (w 0x9ec0a888510d3a 0x14004803f01fe 0x3c38f870d0e56 0x1cac37a870d0016)) (q (w 0x1c011800100f6 0x23a000c003000a 0x25f40bc40098fbe 0x13c3d2400b81ba) (w 0x23c00d82bb0a22 0x30c05f8c7b0582 0x1bd400281510aa6 0x2e009800b0046))) (q (q (w 0x3606e85790149 0x110423481430ef5 0x1812007c72900ae 0x1c0406b80950072) (w 0x1f42fd83e9001e 0x261c4ed89d70c5a 0x46404c800d0e56 0x7cc0a888510186)) (q (w 0x1414e800b0e52 0x1ec00480230dea 0xc00280070002 0x53c08c80d08003) (w 0xe002807b0002 0x12000c0010031 0x1b5400087011482 0x6))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h94 h95 h109 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2559980 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1114 82),(R u109 Z2109 109),Z3323⟩,⟨(R (R Z348 u79 79) u103 103),Z1288,Z2273,Z3912⟩,⟨Z598,Z1444,Z2610,(R (R Z4120 u56 56) u120 120)⟩,⟨Z926,(R u34 Z1813 34),Z2932,Z926⟩⟩,⟨⟨(R u65 Z128 65),Z1171,Z2170,Z3500⟩,⟨(R u1 Z424 1),Z1344,Z2341,Z3938⟩,⟨(R u15 Z630 15),(R (R Z1499 u95 95) u125 125),(R Z2645 u123 123),Z4159⟩,⟨(R Z964 u81 81),(R u109 Z1887 109),Z2969,(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),Z1213,Z2223,Z3641⟩,⟨(R Z510 u66 66),Z1394,Z2367,Z4023⟩,⟨(R Z720 u94 94),Z1617,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z720 u94 94)⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),Z3071,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1259 u17 17),Z2252,Z3816⟩,⟨Z542,Z1423,Z2468,Z4056⟩,⟨Z820,(R u39 Z1751 39),Z2762,Z820⟩,⟨Z1058,Z2052,(R (R (R Z3199 u61 61) u64 64) u190 190),Z1058⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1132,(R u34 Z2122 34),Z3328⟩,⟨Z400,(R u18 Z1303 18),(R u109 Z2306 109),Z3916⟩,⟨Z606,Z1453,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4135⟩,⟨Z937,(R u98 Z1829 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z937⟩⟩,⟨⟨(R Z164 u2 2),(R Z1180 u95 95),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3545⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2345,Z3945⟩,⟨(R u109 Z651 109),Z1504,Z2656,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),(R Z2991 u50 50),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1225,Z2229,Z3697⟩,⟨(R u15 Z518 15),Z1400,Z2371,Z4034⟩,⟨(R u15 Z735 15),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2732,(R u15 Z735 15)⟩,⟨Z1027,(R u39 Z1965 39),(R (R (R Z3094 u59 59) u64 64) u188 188),Z1027⟩⟩,⟨⟨(R u15 Z308 15),Z1265,Z2256,Z3848⟩,⟨Z554,Z1427,(R Z2485 u128 128),Z4062⟩,⟨(R Z824 u79 79),(R Z1770 u33 33),Z2788,(R Z824 u79 79)⟩,⟨Z1069,Z2064,(R (R Z3224 u125 125) u128 128),Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3445⟩,⟨Z404,(R u82 Z1322 82),(R u109 Z2317 109),Z3924⟩,⟨Z614,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2627,Z4139⟩,⟨Z949,(R u98 Z1839 98),Z2958,Z949⟩⟩,⟨⟨Z184,Z1187,Z2205,Z3560⟩,⟨(R u65 Z450 65),Z1370,(R u109 Z2357 109),Z3955⟩,⟨(R u109 Z663 109),Z1509,Z2682,(R u109 Z663 109)⟩,⟨(R u18 Z982 18),(R u34 Z1917 34),Z2997,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1236,Z2233,Z3756⟩,⟨(R u15 Z525 15),Z1406,(R u127 (R u109 Z2411 109) 127),Z4044⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2745,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1039,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z3118 u123 123) u128 128),Z1039⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1273,Z2261,Z3868⟩,⟨(R Z563 u79 79),Z1432,Z2499,Z4070⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1793 u97 97) u103 103),(R u127 Z2843 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1077 18),(R (R Z2089 u33 33) u45 45),(R (R Z3228 u94 94) u125 125),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1159,(R u98 Z2158 98),Z3493⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),(R (R u109 Z2326 109) u125 125),Z3934⟩,⟨Z618,(R (R Z1494 u94 94) u95 95),Z2639,Z4155⟩,⟨Z960,(R u39 Z1855 39),(R (R Z2964 u123 123) u125 125),Z960⟩⟩,⟨⟨Z194,(R Z1205 u56 56),Z2218,Z3613⟩,⟨Z486,(R (R Z1389 u95 95) u123 123),(R u109 Z2362 109),Z3959⟩,⟨Z701,Z1514,Z2700,Z701⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3007,(R u82 Z998 82)⟩⟩,⟨⟨Z276,Z1248,Z2240,Z3799⟩,⟨(R u15 Z531 15),Z1413,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z4048⟩,⟨Z816,(R u98 Z1736 98),(R Z2751 u125 125),Z816⟩,⟨Z1051,(R u39 Z2016 39),(R (R Z3122 u123 123) u128 128),Z1051⟩⟩,⟨⟨(R u39 Z319 39),(R Z1282 u81 81),Z2267,Z3902⟩,⟨(R (R Z587 u16 16) u140 140),Z1438,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4078⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1800 34),Z2912,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1094 18),(R u109 Z2097 109),Z3317,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),(R Z2114 u97 97),Z3324⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1290 18),Z2275,Z3913⟩,⟨Z603,Z1446,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4121⟩,⟨Z934,(R u98 Z1826 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z934⟩⟩,⟨⟨(R u65 Z129 65),(R Z1176 u95 95),Z2174,Z3505⟩,⟨(R u65 Z434 65),Z1349,Z2342,Z3939⟩,⟨(R u15 Z632 15),Z1501,(R Z2646 u123 123),Z4160⟩,⟨(R Z966 u81 81),(R u109 Z1898 109),Z2977,(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),Z1214,Z2224,Z3644⟩,⟨Z512,Z1395,Z2368,Z4025⟩,⟨(R Z721 u94 94),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z721 u94 94)⟩,⟨(R u82 Z1011 82),(R u98 Z1949 98),Z3087,(R u82 Z1011 82)⟩⟩,⟨⟨Z300,(R Z1260 u17 17),Z2253,Z3817⟩,⟨Z546,Z1424,Z2474,Z4059⟩,⟨Z821,(R u39 Z1752 39),(R (R Z2776 u50 50) u56 56),Z821⟩,⟨Z1063,Z2055,(R (R (R Z3200 u61 61) u64 64) u190 190),Z1063⟩⟩⟩,⟨⟨⟨Z88,Z1135,(R u34 Z2125 34),Z3352⟩,⟨Z401,(R u18 Z1305 18),(R u109 Z2309 109),Z3917⟩,⟨Z610,Z1455,Z2621,Z4136⟩,⟨(R Z940 u17 17),(R u98 Z1836 98),Z2946,(R Z940 u17 17)⟩⟩,⟨⟨Z172,(R Z1181 u95 95),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3546⟩,⟨(R u65 Z446 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2349,Z3946⟩,⟨Z652,Z1506,(R (R Z2670 u50 50) u56 56),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z2992,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1231 u120 120),Z2230,Z3703⟩,⟨(R u15 Z519 15),Z1401,Z2374,Z4035⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1649,Z2736,(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143)⟩,⟨Z1032,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z3096 u59 59) u64 64) u188 188),Z1032⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1267,Z2257,Z3849⟩,⟨Z558,Z1428,(R Z2486 u128 128),Z4063⟩,⟨(R Z825 u79 79),Z1780,Z2799,(R Z825 u79 79)⟩,⟨(R Z1072 u81 81),Z2067,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2151 98),Z3488⟩,⟨Z405,(R u82 Z1323 82),(R (R u109 Z2323 109) u125 125),Z3925⟩,⟨Z615,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2630,Z4140⟩,⟨Z950,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z950⟩⟩,⟨⟨Z185,Z1190,Z2211,Z3581⟩,⟨(R u65 Z452 65),Z1375,(R u109 Z2358 109),Z3956⟩,⟨(R u109 Z664 109),Z1510,Z2693,(R u109 Z664 109)⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z2998,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1239,Z2235,Z3774⟩,⟨Z528,Z1407,(R u127 Z2414 127),Z4045⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R Z1657 u95 95) u128 128),(R Z2747 u125 125),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1043,Z2011,(R (R Z3119 u123 123) u128 128),Z1043⟩⟩,⟨⟨(R u39 Z316 39),Z1274,Z2262,Z3895⟩,⟨(R Z564 u79 79),Z1433,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4074⟩,⟨(R u82 Z906 82),(R (R Z1794 u97 97) u103 103),(R u127 Z2847 127),(R u82 Z906 82)⟩,⟨(R u18 Z1081 18),(R u109 Z2091 109),(R (R Z3229 u94 94) u128 128),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1162,(R u98 Z2160 98),Z3495⟩,⟨(R u1 Z420 1),(R Z1337 u94 94),(R (R u109 Z2327 109) u125 125),Z3935⟩,⟨(R u15 Z619 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2641 u123 123),Z4156⟩,⟨Z961,(R u39 Z1868 39),Z2965,Z961⟩⟩,⟨⟨(R u1 Z205 1),(R Z1208 u56 56),(R Z2219 u123 123),Z3632⟩,⟨Z497,(R (R Z1390 u95 95) u123 123),(R u109 Z2363 109),Z3960⟩,⟨Z710,Z1515,Z2707,Z710⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R Z3015 u114 114),(R u82 Z1000 82)⟩⟩,⟨⟨Z287,Z1251,Z2241,Z3800⟩,⟨Z532,Z1418,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4049⟩,⟨Z817,(R u98 Z1739 98),(R Z2752 u125 125),Z817⟩,⟨Z1052,(R u39 Z2020 39),Z3177,Z1052⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1283 u81 81),Z2268,Z3903⟩,⟨(R (R Z588 u16 16) u140 140),Z1439,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4115⟩,⟨Z917,(R u34 Z1801 34),Z2920,Z917⟩,⟨(R u82 Z1103 82),(R u109 Z2102 109),Z3318,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1121 82),Z2117,Z3325⟩,⟨(R (R Z378 u16 16) u136 136),(R u18 Z1293 18),(R u109 Z2303 109),(R (R Z3914 u56 56) u120 120)⟩,⟨Z604,Z1447,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4122⟩,⟨Z935,(R u98 Z1827 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z935⟩⟩,⟨⟨(R u65 Z130 65),(R Z1177 u95 95),Z2179,Z3521⟩,⟨(R u65 Z440 65),Z1355,Z2343,Z3943⟩,⟨(R Z643 u45 45),Z1502,Z2647,Z4161⟩,⟨(R Z967 u81 81),(R (R Z1901 u97 97) u103 103),Z2978,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1216,Z2226,Z3665⟩,⟨(R u15 Z513 15),Z1398,Z2369,(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z722 u94 94),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2727,(R Z722 u94 94)⟩,⟨Z1023,(R u98 Z1950 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z1023⟩⟩,⟨⟨(R u15 Z302 15),Z1262,Z2254,Z3823⟩,⟨Z547,Z1425,(R Z2482 u128 128),Z4060⟩,⟨Z822,(R u39 Z1763 39),(R (R Z2779 u50 50) u56 56),Z822⟩,⟨Z1064,(R (R Z2058 u103 103) u120 120),(R (R (R Z3201 u61 61) u64 64) u190 190),Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1150 u31 31) u151 151),(R u34 Z2134 34),Z3417⟩,⟨Z402,(R u18 Z1306 18),(R u109 Z2311 109),Z3918⟩,⟨Z612,Z1464,Z2623,(R (R Z4137 u56 56) u120 120)⟩,⟨(R Z941 u17 17),(R u98 Z1837 98),Z2947,(R Z941 u17 17)⟩⟩,⟨⟨Z173,Z1182,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3553⟩,⟨(R u65 Z447 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2354 u45 45),Z3950⟩,⟨(R u109 Z653 109),Z1507,(R (R Z2673 u50 50) u56 56),Z4165⟩,⟨(R u18 Z974 18),(R u34 Z1911 34),Z2994,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1234 u120 120),Z2231,Z3706⟩,⟨Z522,Z1403,Z2375,Z4039⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2738,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1037,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3111,Z1037⟩⟩,⟨⟨(R u39 Z310 39),Z1268,Z2258,Z3854⟩,⟨(R Z560 u79 79),Z1429,(R Z2487 u128 128),Z4064⟩,⟨(R Z826 u79 79),Z1781,(R (R Z2802 u114 114) u120 120),(R Z826 u79 79)⟩,⟨(R Z1074 u81 81),Z2080,(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2154 98),Z3489⟩,⟨Z406,(R u82 Z1328 82),(R u109 Z2324 109),Z3929⟩,⟨Z616,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2632,Z4153⟩,⟨Z951,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z951⟩⟩,⟨⟨(R Z190 u66 66),Z1196,Z2214,Z3582⟩,⟨Z455,Z1381,(R u109 Z2359 109),(R (R Z3957 u56 56) u120 120)⟩,⟨(R Z665 u79 79),Z1512,(R (R Z2696 u114 114) u120 120),(R Z665 u79 79)⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z3003,(R u18 Z985 18)⟩⟩,⟨⟨Z244,Z1242,Z2236,Z3793⟩,⟨(R u15 Z529 15),Z1411,(R u127 (R u109 Z2420 109) 127),(R (R Z4046 u56 56) u120 120)⟩,⟨Z814,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2748 u125 125),Z814⟩,⟨(R Z1046 u17 17),(R u39 Z2013 39),(R (R Z3120 u123 123) u128 128),(R Z1046 u17 17)⟩⟩,⟨⟨(R u15 Z317 15),Z1277,Z2265,Z3896⟩,⟨Z565,Z1436,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4075 u56 56) u120 120)⟩,⟨(R u82 Z907 82),(R (R Z1795 u97 97) u103 103),(R u127 Z2850 127),(R u82 Z907 82)⟩,⟨(R u18 Z1087 18),Z2093,(R u127 Z3260 127),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1167,(R u98 Z2161 98),Z3496⟩,⟨(R u1 Z421 1),Z1341,(R (R u109 Z2328 109) u125 125),(R (R Z3936 u56 56) u120 120)⟩,⟨(R u15 Z620 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2642 u123 123),Z4157⟩,⟨Z962,(R (R Z1877 u33 33) u45 45),Z2966,Z962⟩⟩,⟨⟨(R u1 Z206 1),Z1210,(R Z2221 u123 123),Z3635⟩,⟨Z498,(R (R Z1392 u95 95) u123 123),(R u109 Z2364 109),Z4017⟩,⟨(R Z718 u94 94),Z1516,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z718 u94 94)⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),(R Z3016 u114 114),(R u82 Z1007 82)⟩⟩,⟨⟨Z288,Z1254,Z2242,Z3811⟩,⟨Z536,Z1420,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4050⟩,⟨Z818,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z818⟩,⟨Z1053,Z2026,Z3196,Z1053⟩⟩,⟨⟨Z329,(R Z1285 u81 81),Z2269,Z3907⟩,⟨(R (R Z590 u16 16) u140 140),Z1440,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4118⟩,⟨Z922,(R u34 Z1802 34),Z2921,Z922⟩,⟨(R u82 Z1108 82),(R u109 Z2103 109),Z3319,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1129,(R u34 Z2119 34),Z3327⟩,⟨Z384,(R u18 Z1299 18),(R u109 Z2304 109),Z3915⟩,⟨Z605,Z1452,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4123⟩,⟨Z936,(R u98 Z1828 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z936⟩⟩,⟨⟨Z139,(R Z1179 u95 95),Z2185,Z3524⟩,⟨(R u65 Z441 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2344,Z3944⟩,⟨Z650,Z1503,Z2655,(R (R Z4162 u56 56) u120 120)⟩,⟨Z970,Z1905,(R Z2989 u50 50),Z970⟩⟩,⟨⟨(R u65 Z227 65),Z1222,Z2228,Z3670⟩,⟨(R u15 Z517 15),Z1399,Z2370,Z4032⟩,⟨(R Z723 u94 94),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2730,(R Z723 u94 94)⟩,⟨Z1025,(R u39 Z1962 39),(R (R (R Z3093 u59 59) u64 64) u188 188),Z1025⟩⟩,⟨⟨(R u15 Z305 15),Z1264,Z2255,Z3847⟩,⟨Z548,Z1426,(R Z2484 u128 128),(R (R Z4061 u56 56) u120 120)⟩,⟨Z823,(R u39 Z1764 39),Z2787,Z823⟩,⟨Z1065,(R (R Z2060 u103 103) u120 120),Z3220,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3424⟩,⟨Z403,(R u82 Z1316 82),(R u109 Z2313 109),Z3923⟩,⟨Z613,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2626,Z4138⟩,⟨Z948,(R u98 Z1838 98),Z2948,Z948⟩⟩,⟨⟨Z174,Z1184,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3559⟩,⟨(R u65 Z449 65),Z1369,(R u109 Z2356 109),Z3952⟩,⟨(R u109 Z654 109),Z1508,Z2681,Z4167⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),Z2995,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2232,Z3745⟩,⟨(R u15 Z524 15),Z1404,Z2381,Z4041⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2739,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1038,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3113,Z1038⟩⟩,⟨⟨(R u15 Z314 15),Z1271,Z2259,Z3866⟩,⟨(R Z561 u79 79),Z1430,Z2488,Z4068⟩,⟨(R Z827 u79 79),Z1792,(R (R Z2805 u114 114) u120 120),(R Z827 u79 79)⟩,⟨Z1076,(R (R Z2086 u33 33) u45 45),(R (R (R Z3227 u94 94) u125 125) u128 128),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1156,(R u98 Z2157 98),Z3491⟩,⟨(R u1 Z411 1),(R u82 Z1329 82),(R (R u109 Z2325 109) u125 125),Z3931⟩,⟨Z617,Z1490,Z2633,(R (R Z4154 u56 56) u120 120)⟩,⟨Z952,Z1852,(R (R Z2961 u123 123) u125 125),Z952⟩⟩,⟨⟨(R Z191 u66 66),Z1199,(R Z2217 u123 123),Z3586⟩,⟨(R Z484 u2 2),(R Z1388 u95 95),(R u109 Z2361 109),Z3958⟩,⟨Z671,Z1513,(R (R Z2699 u114 114) u120 120),Z671⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z3004,(R u82 Z997 82)⟩⟩,⟨⟨Z275,Z1247,Z2239,Z3794⟩,⟨(R u15 Z530 15),Z1412,Z2435,Z4047⟩,⟨Z815,(R u98 Z1735 98),(R Z2750 u125 125),Z815⟩,⟨(R Z1048 u17 17),(R u39 Z2015 39),(R Z3121 u123 123),(R Z1048 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1280,Z2266,Z3901⟩,⟨Z574,Z1437,Z2525,Z4077⟩,⟨(R u82 Z910 82),Z1799,(R (R Z2855 u103 103) u120 120),(R u82 Z910 82)⟩,⟨(R u18 Z1089 18),(R u109 Z2096 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1168,(R u98 Z2163 98),Z3498⟩,⟨(R u1 Z423 1),Z1343,Z2329,Z3937⟩,⟨(R u15 Z621 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2644 u123 123),(R (R Z4158 u56 56) u120 120)⟩,⟨Z963,(R u109 Z1886 109),Z2968,Z963⟩⟩,⟨⟨(R u1 Z207 1),Z1211,(R Z2222 u123 123),Z3639⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),(R u109 Z2365 109),Z4018⟩,⟨Z719,Z1606,(R (R (R Z2722 u55 55) u61 61) u181 181),Z719⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R Z3017 u114 114),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1256 u17 17),Z2250,Z3813⟩,⟨Z541,Z1421,Z2465,Z4054⟩,⟨Z819,Z1746,Z2761,Z819⟩,⟨Z1057,Z2029,(R (R (R Z3198 u61 61) u64 64) u190 190),Z1057⟩⟩,⟨⟨Z332,(R Z1286 u81 81),Z2271,Z3909⟩,⟨Z592,Z1442,Z2594,Z4119⟩,⟨Z924,(R u34 Z1811 34),Z2922,Z924⟩,⟨(R u82 Z1109 82),Z2106,Z3321,(R u82 Z1109 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
