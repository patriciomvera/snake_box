import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s1640601 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816283967642) (lf 3473719) (lf 9518817198302440800262)) (node (lf 46731190542357) (lf 1679437) (lf 15369207836) (lf 46731190542357)) (node (lf 127005338427527) (lf 133606435250403) (lf 2031811) (lf 127005338427527)) (node (lf 132503030800529) (lf 132506722107568) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 10134610055) (lf 1135012671697354924) (lf 3359067) (lf 10134610055)) (node (lf 7969822186296669536392) (lf 132505178546321) (lf 1966115) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 128108608643271) (lf 16108011622) (lf 15637881001)) (node (lf 7852204085) (lf 139104664576213) (lf 7852204085) (lf 7852204085))) (node (node (lf 13624369291) (lf 1679555) (lf 3342701) (lf 13624369291)) (node (lf 106113677893785) (lf 1777863) (lf 128655075131446) (lf 106113677893785)) (node (lf 8633913990596238000266) (lf 132506789159081) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 828762948696850582) (lf 16980549869) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 10035389090457605750796) (lf 7047028807) (lf 16912613392) (lf 10035389090457605750796)) (node (lf 1876137) (lf 1558296054712582170) (lf 15436611686) (lf 1876137)) (node (lf 96768768688270) (lf 1639370194458083372) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115288703129) (lf 3440927) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 1597575) (lf 16980123835) (lf 3391803) (lf 1597575)) (node (lf 30238247673875) (lf 15906480331) (lf 16912711708) (lf 30238247673875)) (node (lf 8486285992611741450374) (lf 1876069) (lf 1966170) (lf 8486285992611741450374)) (node (lf 63225878470707) (lf 1666395090623021106) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 13356032135) (lf 12953460897) (lf 3539291) (lf 13356032135)) (node (lf 6107144219) (lf 12470512450370236071954) (lf 2064419) (lf 6107144219)) (node (lf 58827831877675) (lf 127558852821158) (lf 16644915306) (lf 58827831877675)) (node (lf 16443154611) (lf 136905641074869) (lf 16443154611) (lf 16443154611))) (node (node (lf 1171471) (lf 1876169) (lf 3539315) (lf 1171471)) (node (lf 105563922071696) (lf 1630359) (lf 12886425658) (lf 105563922071696)) (node (lf 15906218155) (lf 9150666052578913616040) (lf 15906218155) (lf 15906218155)) (node (lf 100617260679318) (lf 3162371) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7674638256168252850316) (lf 14564335817) (lf 13087473688) (lf 7674638256168252850316)) (node (lf 1026919682631073954) (lf 6241869901) (lf 2031808) (lf 1026919682631073954)) (node (lf 26941189365777) (lf 139104127639757) (lf 26941189365777) (lf 26941189365777)) (node (lf 136902151184553) (lf 3178789) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 1335443) (lf 16980074653) (lf 3522875) (lf 1335443)) (node (lf 12282159251) (lf 14832738445) (lf 1572899) (lf 12282159251)) (node (lf 7046832169) (lf 958565) (lf 15705350250) (lf 7046832169)) (node (lf 133603213631667) (lf 134156727894194) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 110512261177481) (lf 614467) (lf 3424615) (lf 110512261177481)) (node (lf 85772310036618) (lf 7852433491) (lf 15369355310) (lf 85772310036618)) (node (lf 129204361732267) (lf 1621353596925313064) (lf 2064624) (lf 129204361732267)) (node (lf 2007221) (lf 136905641238745) (lf 2007221) (lf 2007221))) (node (node (lf 3154255887) (lf 1026937276964864194) (lf 3187075) (lf 3154255887)) (node (lf 1368227) (lf 14564368537) (lf 128655343566906) (lf 1368227)) (node (lf 1941677) (lf 1630361895557480490) (lf 1941677) (lf 1941677)) (node (lf 101717107974297) (lf 3482023) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 5570224147) (lf 15638012041) (lf 16644243480) (lf 5570224147)) (node (lf 100617059377319) (lf 138553297895628) (lf 1597541) (lf 100617059377319)) (node (lf 132503030849709) (lf 132507057627309) (lf 132503030849709) (lf 132503030849709)) (node (lf 9150449853405433594024) (lf 3408175) (lf 9150449853405433594024) (lf 9150449853405433594024)))) (node (node (node (lf 1543626759) (lf 16980123821) (lf 3457359) (lf 1543626759)) (node (lf 119307817394327) (lf 1712209) (lf 1335386) (lf 119307817394327)) (node (lf 15637749927) (lf 2007269) (lf 2031717) (lf 15637749927)) (node (lf 8929061901273753084066) (lf 1675403389523623988) (lf 8929061901273753084066) (lf 8929061901273753084066))) (node (node (lf 10403045515) (lf 1663171) (lf 3309929) (lf 10403045515)) (node (lf 19193348118) (lf 16443482325) (lf 12886392886) (lf 19193348118)) (node (lf 129204361715851) (lf 136904835915977) (lf 129204361715851) (lf 129204361715851)) (node (lf 1396146124410372118) (lf 136905573990584) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 95667176464522) (lf 15503794375) (lf 100065222246416) (lf 95667176464522)) (node (lf 10773348927599370633250) (lf 136903762026649) (lf 1572931) (lf 10773348927599370633250)) (node (lf 1360113478899384334) (lf 129758144315562) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 136902151184567) (lf 3457297) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 12013756563) (lf 7181393995) (lf 102265050841116) (lf 12013756563)) (node (lf 127005875314855) (lf 761937) (lf 15705071722) (lf 127005875314855)) (node (lf 132504104607917) (lf 132507057856689) (lf 132504104607917) (lf 132504104607917)) (node (lf 172627285393434) (lf 3522863) (lf 172627285393434) (lf 172627285393434))))) (node (node (node (node (lf 1138823) (lf 12953542837) (lf 3506487) (lf 1138823)) (node (lf 954862087250813074) (lf 7315497035) (lf 128653330300956) (lf 954862087250813074)) (node (lf 127005875298439) (lf 8634112179769926238370) (lf 2064579) (lf 127005875298439)) (node (lf 132504104607889) (lf 1085497268139327664) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 11208351879) (lf 1135009372759752860) (lf 3391835) (lf 11208351879)) (node (lf 7969822190145161576584) (lf 114912656949392) (lf 1966243) (lf 7969822190145161576584)) (node (lf 15637749897) (lf 128108608413863) (lf 16644882534) (lf 15637749897)) (node (lf 12416622771) (lf 139104664576181) (lf 12416622771) (lf 12416622771))) (node (node (lf 13624500363) (lf 1745091) (lf 3482023) (lf 13624500363)) (node (lf 106113677893777) (lf 1777815) (lf 16107618358) (lf 106113677893777)) (node (lf 3020251149) (lf 136904835670185) (lf 3020251149) (lf 3020251149)) (node (lf 101167352135846) (lf 16980549853) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10035389090457605750792) (lf 4899528713) (lf 85772107743256) (lf 10035389090457605750792)) (node (lf 1482925) (lf 1558295504352788506) (lf 15705047146) (lf 1482925)) (node (lf 96768768655502) (lf 139104396091627) (lf 96768768655502) (lf 96768768655502)) (node (lf 136902151184565) (lf 3473695) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 1204363) (lf 16980074677) (lf 3440955) (lf 1204363)) (node (lf 3691192343) (lf 14832771277) (lf 11678277678) (lf 3691192343)) (node (lf 8486322021408760414342) (lf 827491) (lf 2031706) (lf 8486322021408760414342)) (node (lf 102816619602099) (lf 134706483585203) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7305658333200028598407) (lf 106115288670369) (lf 3318163) (lf 7305658333200028598407)) (node (lf 50029725442067) (lf 16309199059) (lf 2064547) (lf 50029725442067)) (node (lf 58827831894059) (lf 127558852591782) (lf 16913350762) (lf 58827831894059)) (node (lf 1515701) (lf 9150688575524852891828) (lf 1515701) (lf 1515701))) (node (node (lf 25839664226315) (lf 1745101) (lf 3309941) (lf 25839664226315)) (node (lf 105563922038928) (lf 118761350283414) (lf 13087752250) (lf 105563922038928)) (node (lf 1450157) (lf 58830516477995) (lf 1450157) (lf 1450157)) (node (lf 1515577) (lf 3293443) (lf 1515577) (lf 1515577))) (node (node (lf 7674638256168252850312) (lf 15638077641) (lf 10201284632) (lf 7674638256168252850312)) (node (lf 1368103) (lf 6241869853) (lf 2064576) (lf 1368103)) (node (lf 1369121227708629008) (lf 139104127639725) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 136902151184537) (lf 3227941) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 1597587) (lf 12953493661) (lf 3547567) (lf 1597587)) (node (lf 12282159239) (lf 183623811153990) (lf 1573027) (lf 12282159239)) (node (lf 11879653543) (lf 1876195) (lf 1966181) (lf 11879653543)) (node (lf 133602945163411) (lf 134156727763122) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 756688309946753158) (lf 680003) (lf 3457383) (lf 756688309946753158)) (node (lf 1279072873654468628) (lf 14832804051) (lf 16107552814) (lf 1279072873654468628)) (node (lf 129205167038635) (lf 136905372803303) (lf 16644980850) (lf 129205167038635)) (node (lf 1499191) (lf 136905641238713) (lf 1499191) (lf 1499191))) (node (node (lf 385039) (lf 1630279) (lf 3416479) (lf 385039)) (node (lf 1400995) (lf 16711885001) (lf 16107651130) (lf 1400995)) (node (lf 1433647) (lf 130307900334251) (lf 1433647) (lf 1433647)) (node (lf 136901614297269) (lf 3514795) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 5570453523) (lf 8560262142083443769480) (lf 16912678936) (lf 5570453523)) (node (lf 96218610196615) (lf 121510263619740) (lf 1876163) (lf 96218610196615)) (node (lf 106114751783081) (lf 9298226494919463764140) (lf 106114751783081) (lf 106114751783081)) (node (lf 9150449853405299277976) (lf 3440943) (lf 9150449853405299277976) (lf 9150449853405299277976)))) (node (node (node (lf 4764917767) (lf 16980123805) (lf 3490127) (lf 4764917767)) (node (lf 6789122479188201341064) (lf 663625) (lf 1335397) (lf 6789122479188201341064)) (node (lf 12416589993) (lf 1892455) (lf 2031845) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 139104933028083) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 11476787339) (lf 1728707) (lf 3391851) (lf 11476787339)) (node (lf 19193348110) (lf 16443416725) (lf 13087719478) (lf 19193348110)) (node (lf 129205167022219) (lf 136904835915945) (lf 129205167022219) (lf 129205167022219)) (node (lf 101717107957927) (lf 136904768684216) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 95667176464518) (lf 13490512007) (lf 12886081552) (lf 95667176464518)) (node (lf 1417379) (lf 136903761928345) (lf 1597632) (lf 1417379)) (node (lf 1360112928808026126) (lf 1062978719843958954) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 101717107875993) (lf 3375389) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 14161240211) (lf 6107521035) (lf 12886179868) (lf 14161240211)) (node (lf 127004935774343) (lf 193520221225040) (lf 1966147) (lf 127004935774343)) (node (lf 132503030833297) (lf 132506990739664) (lf 132503030833297) (lf 132503030833297)) (node (lf 172627285327898) (lf 3244337) (lf 172627285327898) (lf 172627285327898))))) (node (node (node (node (lf 1204359) (lf 12953542829) (lf 3522871) (lf 1204359)) (node (lf 954862087519248530) (lf 14027432139) (lf 16107405340) (lf 954862087519248530)) (node (lf 6715398561535624495238) (lf 8929260084949279064226) (lf 1876058) (lf 6715398561535624495238)) (node (lf 8855234388183685070992) (lf 1990771) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 13355835527) (lf 12953526449) (lf 3473755) (lf 13355835527)) (node (lf 7969822190145161560200) (lf 1728595) (lf 16241680498) (lf 7969822190145161560200)) (node (lf 1400875) (lf 127008828350631) (lf 16913317990) (lf 1400875)) (node (lf 1482931) (lf 139104933028053) (lf 1482931) (lf 1482931))) (node (node (lf 95118293082253) (lf 1679561) (lf 3391859) (lf 95118293082253)) (node (lf 106113677861009) (lf 1728711) (lf 16644489270) (lf 106113677861009)) (node (lf 11879686315) (lf 8855486620552901755048) (lf 11879686315) (lf 11879686315)) (node (lf 101167352135830) (lf 16980484317) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 114909770817679) (lf 14027399367) (lf 10939990040) (lf 114909770817679)) (node (lf 1876141) (lf 1810525) (lf 1966272) (lf 1876141)) (node (lf 96218677297294) (lf 132507057873101) (lf 96218677297294) (lf 96218677297294)) (node (lf 136901614280857) (lf 3490079) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 1335435) (lf 12550774941) (lf 3473723) (lf 1335435)) (node (lf 100615582834835) (lf 15906513101) (lf 12215148598) (lf 100615582834835)) (node (lf 1384489) (lf 860261) (lf 2064474) (lf 1384489)) (node (lf 133602945179827) (lf 133605898215603) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 9740205152083657170950) (lf 106115221553312) (lf 3375457) (lf 9740205152083657170950)) (node (lf 50031738724379) (lf 16309182611) (lf 12886327342) (lf 50031738724379)) (node (lf 58827831861259) (lf 127008761233574) (lf 16242311282) (lf 58827831861259)) (node (lf 16443187381) (lf 9298262528114529304756) (lf 16443187381) (lf 16443187381))) (node (node (lf 3154255887) (lf 1876173) (lf 3252619) (lf 3154255887)) (node (lf 352291) (lf 1777753) (lf 12482986042) (lf 352291)) (node (lf 15906250925) (lf 1630362445917470794) (lf 15906250925) (lf 15906250925)) (node (lf 31339772813337) (lf 3350935) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 7674638256168252833928) (lf 15638143177) (lf 128653061865496) (lf 7674638256168252833928)) (node (lf 56628540203047) (lf 139103053717661) (lf 1597530) (lf 56628540203047)) (node (lf 106114751783085) (lf 139104396091597) (lf 106114751783085) (lf 106114751783085)) (node (lf 136901614182553) (lf 3309861) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 873787397950750854) (lf 16980123829) (lf 3178821) (lf 873787397950750854)) (node (lf 819738705199775878) (lf 183623811153934) (lf 1335363) (lf 819738705199775878)) (node (lf 12416524455) (lf 1908965) (lf 1966309) (lf 12416524455)) (node (lf 133603213598867) (lf 133605831098546) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 900812294115631238) (lf 811075) (lf 3506535) (lf 900812294115631238)) (node (lf 10805813389) (lf 14832836821) (lf 16644423726) (lf 10805813389)) (node (lf 102816082649227) (lf 132506789404873) (lf 16913416306) (lf 102816082649227)) (node (lf 1396146674501828646) (lf 136905574121688) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 96216999387275) (lf 6912811079) (lf 3383707) (lf 96216999387275)) (node (lf 1466531) (lf 14564270233) (lf 16644522042) (lf 1466531)) (node (lf 1360113478899417126) (lf 129758144512202) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 106115288719529) (lf 3547567) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 12013707411) (lf 1663051) (lf 10940022812) (lf 12013707411)) (node (lf 127005338443943) (lf 138553297895580) (lf 15436636262) (lf 127005338443943)) (node (lf 132503030849705) (lf 9298240007367613317292) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531963) (lf 3457327) (lf 1531963) (lf 1531963)))) (node (node (node (lf 9597689991) (lf 16980025501) (lf 3539279) (lf 9597689991)) (node (lf 7969714099905612644488) (lf 663569) (lf 15436374118) (lf 7969714099905612644488)) (node (lf 11879653513) (lf 1612345848116297766) (lf 2064485) (lf 11879653513)) (node (lf 1482805) (lf 136905641320661) (lf 1482805) (lf 1482805))) (node (node (lf 13624270987) (lf 1859779) (lf 3457387) (lf 13624270987)) (node (lf 19193315342) (lf 1777875) (lf 12214550582) (lf 19193315342)) (node (lf 6862972516324592599178) (lf 136905372803273) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101717107957911) (lf 1121530463204868280) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 95667109314694) (lf 15503777927) (lf 16107307024) (lf 95667109314694)) (node (lf 1417385) (lf 1117012018828214424) (lf 1572954) (lf 1417385)) (node (lf 792729753094504590) (lf 129207784521898) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 136901614297257) (lf 3359007) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 14161436819) (lf 58829979607051) (lf 13087506460) (lf 14161436819)) (node (lf 100617059360903) (lf 1859683) (lf 1966275) (lf 100617059360903)) (node (lf 106114751733905) (lf 132506990739632) (lf 106114751733905) (lf 106114751733905)) (node (lf 1414162721943142426) (lf 3408183) (lf 1414162721943142426) (lf 1414162721943142426))))) (node (node (node (node (lf 1335431) (lf 12953542813) (lf 3359035) (lf 1335431)) (node (lf 1237015) (lf 14832738507) (lf 16644276252) (lf 1237015)) (node (lf 8486322024707362447522) (lf 8929278099347788546210) (lf 15435874394) (lf 8486322024707362447522)) (node (lf 1466419) (lf 1666395641519816754) (lf 1466419) (lf 1466419))) (node (node (lf 11208417415) (lf 12953526433) (lf 3490139) (lf 11208417415)) (node (lf 3959660571) (lf 63228026183699) (lf 2031779) (lf 3959660571)) (node (lf 58827026571307) (lf 127558852821190) (lf 16108044394) (lf 58827026571307)) (node (lf 12148170901) (lf 139104933028021) (lf 12148170901) (lf 12148170901))) (node (node (lf 112711552966797) (lf 1745097) (lf 3424627) (lf 112711552966797)) (node (lf 88521156264080) (lf 1728663) (lf 16912924726) (lf 88521156264080)) (node (lf 1417387) (lf 9150634525732254580904) (lf 1417387) (lf 1417387)) (node (lf 101167352037526) (lf 139104597410012) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 7674638247921714299016) (lf 15638012103) (lf 12886147096) (lf 7674638247921714299016)) (node (lf 1876149) (lf 6241869909) (lf 16241918066) (lf 1876149)) (node (lf 1450033) (lf 132507057873069) (lf 1450033) (lf 1450033)) (node (lf 106115288604825) (lf 3522847) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 1597579) (lf 16980074669) (lf 3506491) (lf 1597579)) (node (lf 12282175639) (lf 15906611405) (lf 12483584058) (lf 12282175639)) (node (lf 2751782921) (lf 893029) (lf 15436914790) (lf 2751782921)) (node (lf 133603213615283) (lf 134156727894226) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 110512261111943) (lf 1597507) (lf 3514795) (lf 110512261111943)) (node (lf 6107389979) (lf 5973385299) (lf 13087653934) (lf 6107389979)) (node (lf 102816082665643) (lf 1908841) (lf 2031856) (lf 102816082665643)) (node (lf 1482901) (lf 9298276040562678857908) (lf 1482901) (lf 1482901))) (node (node (lf 139279) (lf 1876181) (lf 3449251) (lf 139279)) (node (lf 811043) (lf 16711885013) (lf 15369453626) (lf 811043)) (node (lf 1417357) (lf 1630362445917470762) (lf 1417357) (lf 1417357)) (node (lf 106115288719541) (lf 3449251) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 1204243) (lf 14564270217) (lf 16107372568) (lf 1204243)) (node (lf 56628540137479) (lf 139103053652125) (lf 1876035) (lf 56628540137479)) (node (lf 97318524526737) (lf 139104396091565) (lf 97318524526737) (lf 97318524526737)) (node (lf 7084382990303170461848) (lf 3326245) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 2617319431) (lf 12953428125) (lf 3293509) (lf 2617319431)) (node (lf 1253401) (lf 183623811121166) (lf 1597603) (lf 1253401)) (node (lf 11342766217) (lf 1941733) (lf 16242221170) (lf 11342766217)) (node (lf 6863008549520194945170) (lf 2007157) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 900812294652502150) (lf 1630403) (lf 3539303) (lf 900812294652502150)) (node (lf 8117288054694580748428) (lf 16443449557) (lf 16912859182) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 132506789404841) (lf 2064632) (lf 129205167055019)) (node (lf 1396146674501730326) (lf 136905574121656) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 79174434898054) (lf 6912794631) (lf 83572547584016) (lf 79174434898054)) (node (lf 1859747) (lf 16711884953) (lf 16912957498) (lf 1859747)) (node (lf 1360113478899417102) (lf 129758144512170) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 106115288719513) (lf 3293449) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 12013723795) (lf 6107537483) (lf 100066027552796) (lf 12013723795)) (node (lf 100616656707719) (lf 138553297830044) (lf 15704342595) (lf 100616656707719)) (node (lf 132504104607919) (lf 132507057856721) (lf 132504104607919) (lf 132504104607919)) (node (lf 172627285393450) (lf 3506479) (lf 172627285393450) (lf 172627285393450)))) (node (node (node (lf 11208302727) (lf 16979959965) (lf 3162451) (lf 11208302727)) (node (lf 7969822190145161576596) (lf 132505178579089) (lf 15704809578) (lf 7969822190145161576596)) (node (lf 15637815465) (lf 1612345298024710182) (lf 2064613) (lf 15637815465)) (node (lf 3825639475) (lf 136905641320629) (lf 3825639475) (lf 3825639475))) (node (node (lf 11476885643) (lf 11953940565911115726914) (lf 3539307) (lf 11476885643)) (node (lf 88521223381137) (lf 14564352151) (lf 15369420854) (lf 88521223381137)) (node (lf 8633859947400709554314) (lf 136905372803241) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101717107859607) (lf 139104664527069) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1187857) (lf 1035937878814244998) (lf 16644177936) (lf 1187857)) (node (lf 1482921) (lf 1558296054712647706) (lf 1876160) (lf 1482921)) (node (lf 96768768688294) (lf 1941613) (lf 96768768688294) (lf 96768768688294)) (node (lf 136901614297241) (lf 3408159) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 15944596496403) (lf 112163810721930) (lf 10469720092) (lf 15944596496403)) (node (lf 127005875364007) (lf 63229100089443) (lf 16241942642) (lf 127005875364007)) (node (lf 132504104607913) (lf 132506990543024) (lf 132504104607913) (lf 132504104607913)) (node (lf 12550824107) (lf 3424567) (lf 12550824107) (lf 12550824107))))))
set_option maxRecDepth 65536 in
private def p1640601 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7229cc26904a1 0x113c1f943dd88aa 0x2e229dc43107e7 0xb54128453d815e) (w 0x101e22a840685ab 0xd22219c3d10865 0xa1429c453f8232 0xf9e1ea83e68a83)) (q (w 0xf8a2a1c0ed02a9 0xd522a2c3f50886 0x2ea2a3c239047a 0x65400a4549815e) (w 0x99412f454b81aa 0x153e0b8837c8a9b 0x15460b0803d06b1 0xdea2a9c1a3032d))) (q (q (w 0xb5c1dd455586c6 0x15661cd83928aaf 0x8b22adc4430831 0x10bc20d455d82fe) (w 0xf3e1e783fe8837 0x103a210c4550841 0x114c204445587a6 0x109a2b0c3df0abf)) (q (w 0x126400a445588aa 0x140c00a449989da 0x124c00a44ed8956 0x123c00a449389b6) (w 0xb4416a448f8996 0xb561e883f485a3 0xf1a201c3d30805 0xf82265c3170632)))) (q (q (q (w 0x100c0dc4563879e 0x123400a440387ca 0xf541fc448d8976 0xf4e1e983e487f3) (w 0x3a21f2c2d70771 0xfba255c51f0956 0xee21e6c0d9079a 0x4dc1ac43ef8736)) (q (w 0x15962af83fc8977 0xe422b3c1b903f2 0x114c21145698736 0x15b619985308ad7) (w 0xe6c1da456f8a4a 0x3d419b832a8ae3 0xfce1f983fe8ae7 0xfd41e883e30179))) (q (q (w 0x8dc11e832c87a3 0x122c257801487eb 0x69e0d3808487ff 0x122e1898319071d) (w 0xe022bac3d102b1 0x344084454d8a9a 0xdf413583468213 0x5cc0b1457786fe)) (q (w 0xc641db457981e2 0x9b41c0457b862a 0x5441ac457d84d2 0x113c223457f828e) (w 0x160608a8106888f 0x56a2c1c31706e5 0x11441e443f387e6 0x36400083e90793))))) (q (q (q (q (w 0x1616229844487d3 0x502137c26f0069 0x114c1f84587828a 0x41a204c4090b13) (w 0x37c111410781a2 0x4ac25a458b81ba 0xf54208458d89aa 0x35c189830487ab)) (q (w 0xfc020835c860b 0xec01e835c807f 0x10461b183568083 0xf1a2b2c5650369) (w 0x1624222458f86c6 0x1626221843c888b 0x5822c8c1b1078d 0x5822c9c1470296))) (q (q (w 0x6240fc45958226 0x10ee229843a8b2f 0x114420f459987fa 0x113c218441f882a) (w 0x113e15a82508863 0xdec1bf811f068d 0x11461598250868f 0xed41dd81ad0759)) (q (w 0xee409083448b37 0xb540ab459d876a 0x454084459f881a 0x168e0e485a1838a) (w 0x119623484650029 0x8fc00083c90829 0x10560d281968793 0x11a61e181b1075d)))) (q (q (q (w 0xeda0e4c1910391 0x52c11645a5865e 0xc0e18983028b4f 0xc6070803104a1) (w 0xbd617a824b05ed 0xed217bc2b9071d 0xee22d4c34305a6 0xe522d5c3b50242)) (q (w 0x114c1ef45ad8322 0x16be2b080ba88a7 0x9de13b827b0791 0x99613582650655) (w 0x2f213dc56103f5 0xa3c1b943c98ac6 0x15860bf837c86e7 0x108a2b1c3330701))) (q (q (w 0xb8429e842388a6 0x2a41704453815e 0x5341b945b184f2 0x10921b9c38106f6) (w 0x2e221ec43d0886 0x7401b45b3814e 0x59200ec06d00d2 0x6441c840698b2a)) (q (w 0x16d60ed81c68b2b 0x10122dbc33f076d 0x7741dd44058826 0x71401381088827) (w 0x4541dd45b98386 0xe422ddc33b0652 0xcb22dec39f031a 0xed229fc3270a7e)))))) (q (q (q (q (q (w 0xe6c1e345bf8666 0x49413a83588b83 0x171605781fc8b87 0xeec2e3c1190689) (w 0x172e05782e08b93 0xeba20bc417047d 0x17361c783950352 0x2ea2e7c1a50725)) (q (w 0x106620c844307c6 0x8fa2e8c04f052e 0x10bc213423f883e 0xd54021827e883f) (w 0x51c09e442786ae 0xccc1bd442f83fe 0x175602780ba8ba7 0x175e0e280270385))) (q (q (w 0xc122ecc1d90771 0x1d40d34305847a 0xc0e06b8302834f 0x4120cdc0d50335) (w 0xc641d5410581a2 0xeb618c83ac8757 0x4f2183c0d7060d 0x34c0a0413d81a6)) (q (w 0x4fe069813e8283 0x42a13fc23904fd 0x8dc12f410b81a2 0x66606a819884bf) (w 0xeba0cbc0d5032d 0x8e42a043af8632 0xd1618a83448a83 0xdd21a4c3150691)))) (q (q (q (w 0x3542a94375862e 0x160606885808aa7 0x11a22c3c0d30b0d 0x35421744698572) (w 0xcc61868330885f 0xd82188c3110731 0x8cc1544361861e 0xe6606a84148553)) (q (w 0x153213bc23104ed 0xf2c0004415846e 0xf2e1f580d88003 0xf6206cc3ed01b1) (w 0x11341e543d98886 0xf5e21583d68797 0x105a000c42b0001 0x34400a43eb8856))) (q (q (w 0x35e06b801481a3 0x52069c0d30029 0x36c00a40d581aa 0xfb624a801481b7) (w 0x5220bc49b0029 0x129400a442b893a 0x113625180148887 0x5223ac4750029)) (q (w 0x127c00a4495894e 0x1e00380e8802b 0x3a2006c00d01d1 0x125c07440118022) (w 0xc0e11e830281d3 0x11a2183c313060d 0x8f406b44698632 0x8be11783ec81af))))) (q (q (q (q (w 0x3a21f6c4f1082d 0x13d421540e989e6 0x10ae27f8442882f 0x11d2221c4fd0899) (w 0x140424a444d88fa 0x5627c801488eb 0x35223ec1bd0aa5 0xb8a24ac00d000e)) (q (w 0xdfa171c0af04f2 0x9e42294497851e 0x8040a3813e88a7 0x126e21180ba827f) (w 0xbda24ec36d068d 0x5342c142f78566 0x16fa24fc37b0702 0x2bc0fc44a3873a))) (q (q (w 0x129e2d781fa894b 0x34008800707fd 0x61c152839287ff 0x10fc1f380bc89e3) (w 0x7ca279c34d009e 0x13d60e481c501f2 0xdca20cc4190529 0x7a41ff43738666)) (q (w 0x34227cc4b103c6 0xfac21c44fd8046 0x8b40a5818487d7 0x10e61b3837c830b) (w 0xeae1e381b10755 0xaa21ffc4b107fd 0xbbc128423f847e 0xf3422042a985da)))) (q (q (q (w 0xf3607c85b485db 0xcd612c8335064d 0xdf2220c259064d 0xd52135c37f04d6) (w 0xaac1c744ff8602 0x15322dac2b70a9b 0x60c116454d8742 0x176e0a3813c8b7f)) (q (w 0xca22eec1a70141 0x109a133c32d04ce 0x109e18084ff050e 0x70a1d5c36d0755) (w 0x4940fb44ff8322 0x17861cb83b68bbf 0xca419380290209 0x178e19e82508053))) (q (q (w 0x179616982cf04a1 0x942220c3390881 0x8b22f3c2db05b2 0xa2c29c45e983d6) (w 0xcf42cd4539856a 0xda4128459b848e 0x17b60f583ba8bd7 0xeea2f7c1b10759)) (q (w 0xd8c19f837d0236 0x17ce16083268be3 0x2e22fac5bb0051 0x63c1c940b98116) (w 0xaf41c7418f873e 0x170410882f28bef 0x17ee1b282508bf3 0xee22fec1490279))))))) (q (q (q (q (q (q (w 0xccc08443a98752 0x77c2fa45ff867e 0x31c11645f58776 0x86410a83fe8c03) (w 0x181612382f28c07 0xe3a227c287089d 0x1582303c2ab073a 0xa1c2284609866e)) (q (w 0x17d619985f488a3 0xeea1d5c24b0755 0x7ea305c33b03da 0x61c0e1445588aa) (w 0x183e19f86028c1b 0x183c1c0817f0c05 0x12dc25984b5095a 0x180e2b086028c23))) (q (q (w 0x94427c82b7076d 0x183c301836d06de 0x12b425884af04d2 0x184425b84b3096a) (w 0x13e41e083bc84d3 0x9a4307860306de 0x12dc25984b5095a 0xffc1d383b684d3)) (q (w 0xef60bc817f09f2 0x12be1e385390769 0x126e054849b0b61 0x112a258c1e90775) (w 0xadc1d640018002 0xb7a259c3b70897 0x9e417044b5815a 0x44006848c896f)))) (q (q (q (w 0x5dc0af44f9897e 0x13e600384f88c07 0x592307c17102c1 0xca22c3c1630b0e) (w 0xa2413f461181ea 0x13e2309c35d06ae 0x79c11644bf897e 0x9c400e44f982fa)) (q (w 0x42a00ec06d0246 0x52c1bf406d8232 0x9c614783468247 0xcb230ac0a90175) (w 0x10c418e461781d6 0x186e14282a28c33 0x65a30ec07701a9 0x187e1ca838f0352))) (q (q (w 0x592310c0ff038d 0x412311c0d301a2 0x1896193832d0232 0x7da2b2c56503f1) (w 0x17f41aa44098812 0x15ec28d45fd86ba 0x18a60c481b48c4f 0xc2e11a830b07d1)) (q (w 0xcb2204c40902b5 0x1832012c023004a 0x15f42fd460d81d6 0x2ac03f80b28bf7) (w 0x2ae1cd859480ff 0x65a315c33d06f5 0xa1c0d2835b03fe 0x17921adc369078e))))) (q (q (q (q (w 0xe3c03e835b0476 0x65a316c39b0722 0x18b407383170bf2 0xe3c03e835b0b6a) (w 0x12521adc39b0722 0x154c0d18315041e 0xd6c1dc85ab076a 0xe441c7823b00fa)) (q (w 0xa241ae435b8736 0xf440ad428986ae 0x134c053848487a3 0x17e61b383568b6b) (w 0x4cc316c15106ad 0xee40d184950aa6 0x17dc1da83150b56 0xe441c7823b00fa))) (q (q (w 0x34003842a8bef 0x5b4003462f8a2e 0x1c247463182e6 0x57a247c4cf001a) (w 0x3400380d301a2 0xe427e463381d2 0x123a27ec16102be 0x44319448f8022)) (q (w 0x3400884928c67 0x160a249c4df000e 0x160e1be8381051a 0x7c231ac27909b9) (w 0x6ee08a81a30376 0x7c608d811502bd 0x5721b5c36b06ad 0x12220aec11b022a)))) (q (q (q (w 0x92c151463785d6 0x18ee17584788c73 0xa4a31ec36306f9 0x9e414a429384f2) (w 0x78c0f480068c7f 0x18de31b850c8c83 0x8b2321c1370c25 0x9c0b1464583d2)) (q (w 0x70c010c61d0042 0x9b42e34027838e 0x1722136c3b70772 0x9b41d682b7048e) (w 0x3661eb80d8875b 0x5021ebc2470c71 0x7c42e3c1630076 0x7c608d811501ba))) (q (q (w 0xe0a2e4c33306f9 0xb0c0e3461d8236 0x191e0f483b68c73 0xd3a324c2a104a1) (w 0xcec194464b8256 0x193e0ec81c28c9b 0x57a328c1d90775 0x1dc0cd403b8076)) (q (w 0xb2a329c1c70386 0x4e42a8465584be 0xee01d81628273 0x160c1db82b70bf5) (w 0x4640b142b78776 0xcfc2c14551823e 0x3400880148bf7 0x7a40f185110c82)))))) (q (q (q (q (q (w 0x195e02980bc8c83 0x13e2183c23d060d 0x8e42274659818a 0x114611d8450889f) (w 0x166a24ac0110929 0x33c185459b8492 0x173624585cc8617 0x9b2119c233047d)) (q (w 0x3742fd423f8af6 0x164001805a84db 0xd5c021827e80b3 0x3a424a405b86aa) (w 0xef60bb83bc892b 0xc72247c4cf091d 0x18cc1ff45fb85fe 0xe041bf831502a2))) (q (q (w 0x197614e84608cb7 0x57c01d81490281 0x197e142827e8293 0x712330c14906f9) (w 0xc5c02d4663834a 0xc4c333c24d0ccb 0x66c00281088cd3 0xc5418b837c8213)) (q (w 0x1ee03d83948337 0xd2619482670691 0xd5c1aa80430279 0x19b619983b68cd7) (w 0x19be1db81a90389 0xdd61ab828906e9 0x18c400680110c45 0x188e0b6817301d2)))) (q (q (q (w 0x1c006801108e9 0xb3c2ec44758a36 0x19c604781c48c63 0x35a21ec43d06a1) (w 0xc4c003800d0022 0x19d60c584948ce7 0xc1233bc01101a1 0xad41dc467981f2)) (q (w 0x52c01d467b874a 0x19fe04881c48cfb 0x19d2340c0ff0385 0x19d60e281c701f2) (w 0x1a0e19f84b30ca1 0x112e1db844b0775 0xedc32381e30ce5 0x74c0ee86728d0b))) (q (q (w 0x1a260f783b88d0f 0x4400680070029 0x3c40e340158a22 0x1c06941db83b6) (w 0x3cc0af45118022 0xdb415140f382fe 0x11fa345c37d0702 0x2ec2a4868d814e)) (q (w 0x1a4619980288d1f 0x11161c3844502a9 0xc741c3832f0bc1 0xbfc0768433088e) (w 0x7dc20b840d0816 0x6cc0a9812b0d22 0x180c1ff45e18312 0x123c20880150bc2))))) (q (q (q (q (w 0x15a431780d30412 0x1c0688673092a 0x3a43138011001a 0x12fa2f0c2150432) (w 0x1c06885e10386 0x189c00684950022 0x178610a821901d2 0x7e409580a70905)) (q (w 0x1a3c1ef855f03ee 0x180e1cd83b68907 0x1782346c0af0d19 0xf042b045b78b6e) (w 0x16de2f0833f0b6e 0x3b432585990369 0x123c32d81890b33 0x12fc1af81cb0412))) (q (q (w 0xbfc1bb837903b2 0x1c2158333082e 0x12542b4800d0022 0xdbc00a8673062e) (w 0x16dc0f481e306c6 0xffc1de815e86ef 0x3400380d301a2 0xc5c1b7801101d2)) (q (w 0xddc2db81e903c6 0x62417f859886f3 0xef4104848e877b 0xde40a98029082e) (w 0x542b4842b06ee 0x3424a8011000e 0xd8c1b784bf0ce6 0x78c0e5831706be)))) (q (q (q (w 0xa62db81e903b2 0xcc414182b107d5 0xe241c382610222 0x55418e831f06a2) (w 0xb5417f812b077a 0x161420085890866 0x3b40c481b507fa 0x44420886408223)) (q (w 0x18bc104848f036b 0xfb411784170ad2 0x12fc0e580d501a6 0x7a4074867303b2) (w 0x18ba06ac5b703c6 0x154c09e8569036a 0x76425f81cb03ea 0x16dc0f181e90ce6))) (q (q (w 0x82426741b582a6 0xc24277850f036a 0x7a40f180d5000e 0x89431e40d58b6e) (w 0x15a431781110c82 0x143c104848f0aa6 0x34184831509de 0x76425f81cb01aa)) (q (w 0x16dc0f181e90ce6 0x86c17983c681ab 0x4418c824f049a 0x78c0f4802901aa) (w 0x7640a986910b6e 0x16dc0f181e90ce6 0x5dc0cd86328053 0x7a40f1802907fe)))))))) (q (q (q (q (q (q (q (w 0x1302014c2190b6e 0x3b42ba40d58c7e 0x8be2cf81fa836b 0x98626280ed0a45) (w 0x592184c0a70171 0x4cc1b541658226 0x13ac1d384e88267 0xdae02985748663)) (q (w 0xc541da437782ce 0x90c2e643798632 0xe4a1dec23d0476 0x115417043eb8322) (w 0x2bc02680ba87db 0xff607a864c809b 0xffe1cf81e30771 0x27c04d801f04dd))) (q (q (w 0x16c204dc1ab035e 0x8c03641af8846 0x9be17584b480db 0xeea158c2b10621) (w 0x7b41b6833f0bce 0x48431e81f08623 0x10062af859683e3 0xdfc2be828f04a1)) (q (w 0x10ae16a815a8847 0xac61c382b10711 0x1a1222ac30106b5 0x1f40cb44bf8676) (w 0x13be1b1837e899f 0xfb2211c2b50845 0x5341ac43ed84f2 0xdc42f1414d828a)))) (q (q (q (w 0x1922287c37f0702 0x15d6287829f853e 0x18840e1803b0041 0x6a41d6402181fe) (w 0x5d40f843ad847e 0x9e01d802683e3 0x57a09cc13904fd 0x16660a58585828e)) (q (w 0x10e1aa80430bb5 0x167e0fd85c305c1 0x70a176c2ed06c1 0x15221b0c1a50356) (w 0x103c1e985b780a6 0x170e09580af03f6 0x8ba2edc0f10ca5 0x26c0e0422f8256))) (q (q (w 0xdf204dc1a501be 0x3f401341c1856e 0x15140ad42b78012 0x178619f81c08a8b) (w 0x178e1c5838d0bed 0x17222fbc5e70771 0x1782310c1510296 0x14c13445e182fe)) (q (w 0x4bc0b781608c5f 0x18fe0298156825f 0x1446074800d0a21 0xe9e1d381e50771) (w 0x1906008800d0161 0x32042c0850141 0xd8c29440a1841e 0x84406446498a5e))))) (q (q (q (q (w 0xcfc0c0837c8c97 0x19cc28883568303 0x196e1b485e68c9b 0x19cc14385e70b55) (w 0xd6c1ac823d0626 0x602342c5c10736 0x3440e141818622 0x212068c007001a)) (q (w 0x21634582470afa 0x93412782f30995 0xaee15d81a6849f 0x2a624280a90a11) (w 0x6ba325c64b09d5 0x149c02980bb05d6 0x2a624280a90a12 0x8020d7c2eb0935))) (q (q (w 0x124a349c5110c82 0x6041d38695841e 0x137c26d84e505ae 0x192e275864b09d2) (w 0xdf234bc21f0929 0x17fc1dd46998226 0x7140e185d70132 0x19b4181409983be)) (q (w 0x19e633c86528baf 0xd64277826b0c35 0x87c249469b86c6 0xb5c1d384e50be2) (w 0x9e427184eb09d2 0x116c064829d052a 0x15fc249469d89ba 0x13a40c082d7074e)))) (q (q (q (w 0x138c13a84e509d6 0x11ec17585b10b96 0x15ac2ad869d017e 0x13742a483df07c6) (w 0x137c26d84c900a6 0x56a05fc64b04d2 0xf4c30a4181824a 0x8f411b83268c97)) (q (w 0x1a4e24a86928d3b 0x1a7e135861b06fd 0x19cc0068691082d 0x10e2350c0070022) (w 0xcfc1dd443982f6 0xfbc08c86528d47 0x125406846a58776 0x1a9e2c6852881a3))) (q (q (w 0x7b4354c33f0aad 0xb2c001825e8d57 0x634338425f84fe 0xfcc0dc41d183a2) (w 0x7dc306815a87e7 0x71c00f85fe8c1b 0x7b435140a38146 0x1c008844c8bff)) (q (w 0x44221444d801a 0x2da221c00d000e 0x17da0a7c221029e 0xda62bd83c106d2) (w 0xe42021c04306ad 0x17f21abc38f099e 0x133e11e800f0472 0xeec2a085df06b1)))))) (q (q (q (q (q (w 0x124a2a0c4af074a 0x180c0f281ed0c42 0xd8c257855483cb 0x99430d44af8666) (w 0x1a840758439029a 0x15040e581ed0c52 0x1724199831b0312 0x1a820a6c3630ba6)) (q (w 0x15c20f6c31b041e 0xd0c128426585ae 0xe6c2d586948687 0x116a21cc2d70416) (w 0xa6414e837f02f6 0x4ac10784c88a83 0xa5420e83f902b6 0x17fc249836f0a82))) (q (q (w 0x137416b8279074e 0x13ac27080ed00a6 0x150627184e509d2 0x12e22b8c20f0929) (w 0x4cc02145418a82 0x15640c385648267 0x72c2bf8451015e 0xfbc2e084c9067a)) (q (w 0x4cc182843904ca 0xb5c1d385f10926 0x12e427080ed09be 0x13ac26e8363095a) (w 0x12b42a084e509d2 0x99616b85f48267 0x17220f2c33303c9 0x1a4419483110226)))) (q (q (q (w 0xf540a643118666 0x6241c38449080a 0x12bc1cb831105fa 0x7b416b860a829b) (w 0x12bc198814d0992 0x7942738311060e 0x4cc27584e909ca 0x4ce26d84df0972)) (q (w 0xb5c04780a30aad 0x4cc27484e503be 0x4ac2e240a3817e 0x4ce17585b0817f) (w 0x536095843d0b95 0x51608f81450a21 0x13320efc0ed0bf5 0x2fa0f2c0530d1e))) (q (q (w 0x9e41a8843f07aa 0x62409581ed85fe 0x134c28484c30623 0x14b429085270412) (w 0x6240f644058052 0x13542c6850b098a 0x148c29485330412 0x7b613480a3080a)) (q (w 0x17b41db82d90bdd 0x131c18884d685b3 0x4cc28643118a1a 0xcbc18e8435083e) (w 0xc4410382d90912 0x14d429580ed05fe 0x14dc0f584c70a4a 0x7b613480a303da))))) (q (q (q (q (w 0x28a16cc0a70175 0x185c0ad43118412 0x149c0148528880b 0xa405444398a56) (w 0x10a41ea81fc8153 0x163405781330312 0x2a426284d5090e 0x28c21c82690436)) (q (w 0x15bc0f585568153 0x7b418d80a90a6e 0xa428440a98146 0x28c054850b03fb) (w 0x14dc13285308153 0x14b4014853284cb 0xc1c05182650152 0x82413240a983da))) (q (q (w 0x28c18381ed0152 0xd5c06f83448153 0xfbc1cd860305b6 0x121a0f6c1eb0052) (w 0xfdc1e9821b05b2 0x14a42c6805302b6 0x148c26280ed09aa 0x9a4051830303da)) (q (w 0x8541ab41ed8152 0x86410a867284cb 0xc6e116817f05b7 0xc6e18d81e705b5) (w 0x7ac301833b05b5 0x47c0898328868b 0x11d21fbc1e7045a 0xa421ec219042a)))) (q (q (q (w 0x9961cd8264887f 0xfde1fb843f0a5e 0xfdc18d83450a5d 0x94c16a840487ef) (w 0x29c05d85d107c6 0x121c2c6845f053a 0x994134805309aa 0x29c25342658872)) (q (w 0x14c26a84870b1a 0x314132834504d2 0x7b421c83f70182 0x28c10480a90146) (w 0x6940d8839083db 0xb1c15e809e84cb 0xe7c2eb8264813f 0x17a40bf81790956))) (q (q (w 0x6bc286434583d6 0xd14060848900a6 0x9a405185370a56 0x149a054c1ed0152) (w 0x14c21a2c4d30256 0x135a054c1ed0152 0xa8c24f41ed8a92 0x926124824d062a)) (q (w 0x11d2117c0a7045d 0x86410a802902fe 0x12021cfc1d7045a 0x71404680d1014e) (w 0x3a40fd81f7030e 0x103416a863e811b 0x54247812b011a 0x59c10c82150436))))))) (q (q (q (q (q (q (w 0x14ba046c1d7045a 0x47c08986530c06 0x8b410a839f011a 0x44068408d83ae) (w 0x177433840d181d2 0x91c2be839f811e 0x194c08c81170d16 0x86c134808d018a)) (q (w 0x66c10c821501a2 0xfde05480a303ae 0x64c08c81170109 0xfdc0478671038e) (w 0x854068821b018a 0x9a4046819b0432 0x21605480a303ae 0x59c26a822f090d))) (q (q (w 0x86c0148529010a 0x216051826900a6 0x134c1a285b5094d 0x28c10d808500a6) (w 0x3142df408584d2 0x61c2d781f6811b 0x122404c812b014e 0x14c29b843909ae)) (q (w 0x214134822d0182 0x8be05180a903ae 0x26c075808706d5 0x59c134822906c2) (w 0x214046824901a2 0x75c117817f02f2 0x12aa04dc0a30152 0x4ac306422f8426)))) (q (q (q (w 0xf8c16a83df0abe 0xfde095840886c3 0x216042809b0a61 0x34408c808f038d) (w 0x92410285830406 0x34204dc1d7011a 0x5e40bf84058406 0x23410482490136)) (q (w 0x21405180a903ae 0x21618880848137 0x2a610182050955 0x21604d80850a61) (w 0x10a04dc3170085 0x8ba124c3630636 0x14da117c17f0296 0x8bc11181b107ca))) (q (q (w 0x214124822d0296 0xda4297422f8146 0x13e407482db0086 0x28c10a822d0296) (w 0xc6e20083de8623 0x16d430180bb0a5a 0x47c29784d30986 0x214188818500a6)) (q (w 0x86c134822f045a 0x8bc29841858146 0x3b42154185830a 0x12f40f2850707c6) (w 0x9842a2804c83cb 0xcdc0f284d508be 0x1a6c31e812505b6 0x10c114802900a6))))) (q (q (q (q (w 0x15fa026c26906c6 0xf920f2c3670d3e 0x8a60f282230362 0x98c016819d01b1) (w 0x12ac0a18017021e 0x184031815702b2 0x8a40b3817f02f2 0x17441f183d905aa)) (q (w 0x197424480a70176 0x135c254851d08c2 0x21404b804d0a6e 0x61406280530182) (w 0x196a00bc0a304d2 0x15641f786850476 0x7e42968125030e 0xf7c2af859703f6))) (q (q (w 0x145426185b50176 0x86410a852f09a6 0x61402980c1010a 0x14c400b80a304d2) (w 0x51c34d4017802e 0x10c062822b0ce6 0x7840f383630492 0x21400b81eb0a6e)) (q (w 0x5c0f5852f0146 0xc5c22140178146 0x14da016c6730cd6 0x81c10186930d56) (w 0x136104819b040a 0x18633986670d25 0x5fc0bc82070406 0x28c0428017009a)))) (q (q (q (w 0x184c3338510809b 0x81403040638ce6 0x14c2030c2070406 0x28c02680c58412) (w 0xb6c0214017802e 0x794068404d86c6 0x26c24a40d98336 0x69406c814b0ce6)) (q (w 0x8b404c85368137 0x75c046809b009a 0xddc0518085002e 0x7140e1808701d6) (w 0x9a40eb808d0136 0x1360518085002e 0xb4046c2190a61 0x75c0268671034a))) (q (q (w 0x1840518085002e 0x14ba016c0a3010a 0x155c06082230c7a 0x71c0898119045a) (w 0x37c0eb8085011e 0x28c00b802d01ba 0x186c123839e809b 0xa241c0823905a2)) (q (w 0x8240ff837506ba 0x44c08c8117060a 0x19c40e383cd0322 0x196407080dd011e) (w 0xb402681d7040e 0x5e0518085002e 0x1262016c5f30b75 0x46008800d000e)))))) (q (q (q (q (q (w 0x3e419d86030ca5 0x1861b18608809b 0x1422042c5150885 0x135204cc4d30b6e) (w 0x4204dc50b015e 0xc042dc40118a0a 0x1912051c5bd031a 0x157206cc17d0186)) (q (w 0x12542b4410f83aa 0x50e1b1866a822f 0x14320abc0df0cf1 0xa2c178417d83da) (w 0x24404980d6830b 0x75e0e78662831b 0x78626b812b0a55 0x1a0a0f2c207018d))) (q (q (w 0x19da0f6c1d501be 0x1e00680e9000e 0x1332074c39b047d 0xcdc2c142298c76) (w 0x8be06e817f0457 0x194a11cc3330ca1 0xfb2084c5b90212 0x14f423f4249815e)) (q (w 0x120422642618b66 0xb619d802c84c7 0x7b20e9c1d30cdd 0x66c2bb41ed8052) (w 0xda60ee86a48623 0xbb2026c1dd0099 0x39428742ed861e 0xdd60728574861f)))) (q (q (q (w 0x17821bbc57b0759 0x66c0e0439f8052 0xda606f83688383 0x108a026c0df0099) (w 0x5ec1ba43ad8336 0xdd6070839e82f7 0xe3a1cfc29d0529 0x3fc1a443cd8476)) (q (w 0xfb6027846087b3 0x10840fc84f10969 0x37c2ed4401880e 0x7540b98020880f) (w 0x2fe0c380be8043 0x982204c5c702bd 0x5cc116426187a6 0x108e0c9867e8843))) (q (q (w 0x1ae03580b500cd 0x2d60c885a10391 0x1904078815d09fd 0x804105820f0072) (w 0xe4a09ac191026a 0x32404e415d8556 0xaae24e8250813b 0x10460a181470821)) (q (w 0x9ca13fc28704fd 0x1ea018c3410062 0xbdc178407980f2 0x5761d0815c80f7) (w 0x64e0c982ad0729 0xe04139811d0065 0xca4089826c8067 0x187a08ec6910666))))) (q (q (q (q (w 0x4e11e823b0026 0x9ce189831706a9 0x1432215c36300b5 0x12e221fc52b096e) (w 0x6d602984e1036a 0xa5216fc0af05bd 0x4ac12443ed87da 0x92618986648257)) (q (w 0x110e122824705e1 0x117a226c17f0c89 0xa3c03d447f8baa 0x8ca03dc4270602) (w 0xa2c24b448184aa 0xdcc2518184891f 0x9c61458270830b 0x125e00280770ca9))) (q (q (w 0x30c1c185e90039 0xa44147828b0306 0x30e19f8412803b 0xfb2148c4970aa5) (w 0xbdc178801d0cba 0x9e421283030ab6 0xb94295843f030a 0x616286851f05ea)) (q (w 0xabc13b807303f1 0x10b42e582df05f6 0xf7c1ee855f0ad6 0x17442ea825704aa) (w 0x1474254865d08c2 0xa441dc4073815e 0xacc15c83930bb2 0x7600e807283f3)))) (q (q (q (w 0x1ec29281f905e2 0x2bc2758537030a 0xb9417a84430a1a 0xab40cb407383ea) (w 0x7e603b847c830b 0xe4212ac3790b39 0x10a417e83d5017e 0x2bc13c84b7029a)) (q (w 0xe440f18184817f 0x5362ec83b9071e 0x1082039c0730a61 0x84c10b867303ce) (w 0xec41c740c18182 0x122c1b9837b0606 0x61614782bd0a62 0x1ec292801d0a61))) (q (q (w 0xbc42758537030a 0x147c286853905ea 0x761728073056a 0xa94207841f04dd) (w 0xf642cc867280e7 0x74404781db01fe 0xb14193407b802e 0x23e18983150916)) (q (w 0xbca0c2c36304d5 0x109c180828f0a9a 0x76e122860483a3 0x15620f3c0530905) (w 0x13920fcc2c703f2 0x9161cd83b50666 0x68c24a814b091d 0x9542a6839105e6))))))))) (q (q (q (q (q (q (q (q (w 0xfbc0ed82450606 0x9161cd85ab06f2 0xc0c1c881a30d2d 0xde412282a90672) (w 0xe6c1da83ef0b56 0x97a0d1c01d09d2 0x19342bf828708a2 0x74412a83630356)) (q (w 0x16ac1bc83ef03b6 0xcf427242458736 0x7e40d182450552 0xe6c1f78379076a) (w 0x68e00e81f509d2 0x2fe28580bf0871 0x98c00881af0029 0x1824247817900a6))) (q (q (w 0x5604583d08023 0xb2c19083250cc1 0x5740d2819700ee 0x5dc24782f305ee) (w 0xe8c00882f2835f 0x9a405f83a1077e 0x7d417281af0023 0x187c24b8394835f)) (q (w 0x76c0fa81af0606 0xaac0bb8010835f 0xacc179828b091e 0x93c0d182e5035e) (w 0x65a008c1db003a 0xacc0ae8215092e 0x440e8827105e6 0x7412781a303ea)))) (q (q (q (w 0x7410d852f03b6 0x8416d40118346 0x123c17982f70606 0x11a405f402182ee) (w 0x74172802104d2 0x103c252850a8043 0x4640e3808704c2 0xb6c0c3863d03aa)) (q (w 0x16c1eb815d0306 0x9c41b1834705e6 0x74127802103a2 0x68c008852f03b6) (w 0x4600e81a30436 0xe6c2d582db0299 0x740fa81a30022 0x5c0bb83ac8023))) (q (q (w 0xa2c0ed82dd09d2 0x14bc00882b505e6 0x7410d84e88043 0x174c27240218042) (w 0xa2c15e838f0606 0xe6c15a82f3051e 0x2fe00e80110042 0xc0a0a6c0ad0801)) (q (w 0xe3c24a8183897e 0x85410c82bd0ab2 0xad4179824d017e 0x44010801d0736) (w 0xaa410d84de817f 0x84169801d017e 0xaf41c940bf8022 0xd542bf8673034a))))) (q (q (q (q (w 0x13941cd8555067e 0x5360a68484835f 0x2042b5823305bd 0xa6c059807f07be) (w 0x144c242846f0132 0xf6c21680af05f6 0x1fe0fa8385029a 0x124207864b0909)) (q (w 0x494074816303f6 0xd6405781e902e6 0x85403f82690c9a 0xb340d780290432) (w 0x137403fc2d70736 0xa04145828f050e 0x74415a82f3049a 0x84172801d017e))) (q (q (w 0xa1c03f81fd0022 0x934140828b051e 0xad417281d105e6 0x2fc0088021003a) (w 0xbbc12482a880ff 0x8416980bf00fe 0xbc2008c01d0022 0xe3c1e182410486)) (q (w 0x4400ec23d0476 0x8606e822a8023 0x4fa03fc0110991 0x24c0e440818a96) (w 0x4426a40938206 0x4410384d68133 0x1652059c4eb05ea 0xb1c0e440bf88d2)))) (q (q (q (w 0xcb207cc3eb01f2 0x32080c25d0202 0x22c32b4103841a 0x12ea09fc4c308de) (w 0xfaa0a6c28f050e 0x130a0d7c2b30572 0x1a220fcc52101da 0xacc15c818f0b56)) (q (w 0x81e01484d283fb 0x44059807f0132 0x11ec24d84e28457 0x90601d854a8467) (w 0x2cc115820909d1 0xa1c14783548487 0x7f2122c54d05e6 0x187430141fd856a))) (q (q (w 0xc0c2b48495067e 0x19cc08b42498ba6 0xa2c12484e4822f 0xbcc1e2820b041e) (w 0x1a4a0fec24f03fa 0xe9c124c5ab041e 0x8ac12781fd05ae 0x7f605982430736)) (q (w 0x7fc2d582bd0ab1 0x83c14383590d26 0xe6c17983c50416 0xad40c7824883ff) (w 0xd6c18981ff0566 0x90c1cd822b03fa 0x2cc11582090166 0x63e059822b0422)))))) (q (q (q (q (q (w 0x1a4a05fc303017d 0x5c60b886810356 0x2840f9842301b5 0x5c400b820b0d26) (w 0xaac1bd8093066e 0xa2c0d78191091e 0x63429f40db851e 0x3fc09a81c90592)) (q (w 0x2841e180f8826b 0x3e60c884f48143 0x20407c80910161 0x1ec09a820b0142) (w 0x2fc0ed824f0126 0x93c0ed82f301b6 0x63c03f81af0166 0x1ee059807f0422))) (q (q (w 0x6340e480f70169 0xd64105813b0d26 0xbcc1478287029a 0x6bc127824503a2) (w 0x844059818f041e 0x1ee059807b0132 0x2cc03d82090131 0xfbc15f81c480f7)) (q (w 0x6441f5820f0d0e 0x1fa040c39b0156 0x63c03d8081040e 0x4600e80110166) (w 0x7629680290a69 0x124028816104d1 0x1fe19f84b080f7 0x1fa040c1e30751)))) (q (q (q (w 0x37c19f81e90966 0x8f41e640918052 0x26607683f28127 0x16aa050c179061d) (w 0x126c23c40ab873a 0x42a059c4cd09a2 0x6a408440b58046 0x76411c85d90b72)) (q (w 0x7a40f18632817f 0x57c036816081b7 0x4d60d681ee81f3 0xdf40e0836d0bc9) (w 0x37419f81dd0186 0x48e1b78122829b 0x14ca034c13700d1 0x154097401d803a))) (q (q (w 0xa9c13e800080ab 0x9bc17082b101de 0x10cc20f8447063a 0xbfc206840f0816) (w 0x99427381890b2e 0x136424884e30606 0x11ec056819d09c2 0x7ea000c4eb043a)) (q (w 0xc14092839300e6 0x2b4000835506b2 0x11ec172844f09ba 0x8740d285910772) (w 0xcfc24981b10356 0xdec3158123065e 0x137c27584e90ba6 0x14e41dc400189ca))))) (q (q (q (q (w 0x1ce0d881ab0b22 0xb04195808b0369 0x9a400b83bb08ce 0x59c08981750236) (w 0x1394274833f06fa 0x29c2cb40ef8972 0xbfc1c3844907aa 0x139c34d818909c6)) (q (w 0xe5c1d2839b053e 0x136c26f84eb09d2 0x1b40af417189ca 0xee40f780170c1e) (w 0x6cc0b883c70a72 0x37426f84db00e6 0x13240a5837d028e 0x139431084e1041e))) (q (q (w 0x13ac10f847b09d2 0x3f40df865480db 0x104411940fd82be 0x9a40d18053060a) (w 0x9441dc82b301fa 0xb94145853909ba 0x51c26d84df078e 0x83c264814b04d6)) (q (w 0x87c27484e50c42 0x3f603684b909d6 0x10d420d86350529 0x1ec27182ff063a) (w 0x194c22d869b01d6 0xe6c1d9829f09ce 0x1b425c80fd074a 0x18841be84e1065e)))) (q (q (q (w 0x13940a3814b041e 0x137c26d80730532 0x18e2036c4e909d6 0xdf40ee80c30226) (w 0x1b4249833f01de 0x137c27584e900e6 0x712036c4e509b6 0xee400084b90586)) (q (w 0x6c40d581a50992 0x48c19f84930416 0x13a4272806d06f6 0x6ac1dc400189d6) (w 0xc5c27483310bca 0x427284db06da 0x179c2ff406d89d6 0x116c17f84f280e7))) (q (q (w 0xe0419482a109c2 0x22c12884e7060e 0xe941cd811b022a 0xed41dd82790972) (w 0x119c2f284dd0826 0x1b4249833f00e6 0xdb41b184db09c6 0xc5c1af84e506de)) (q (w 0x627484eb0002 0x1b607681890889 0x16a039c3330d39 0x58a03dc355050a) (w 0x6c42e740ef8c46 0x456098862c81fb 0x15e4078803b00ad 0x5c619b838082c7))))))) (q (q (q (q (q (q (w 0xeea0c6c2290165 0x57a09ac3b5026a 0x2d40af418f81d2 0x82400040b582c2) (w 0x68e01484c6833b 0x184a0d4c5a70001 0x81400041ab8602 0x6be14182ec835b)) (q (w 0x6ce00082190a6d 0x6d606e836f0621 0x8c411a834d09ed 0x13bc08f8554837f) (w 0x74601e865e8393 0x76e0c881ed0189 0x62c0ed82050929 0x6f600081bd0af6))) (q (q (w 0x112a0edc19d0a61 0xdda0f6c1dd067e 0x7740f681c70cea 0x6f40c58191092a) (w 0x7b610485368317 0x7b40ec86270315 0x10120c5c2050412 0x104a0f9c1d90c4e)) (q (w 0x7140f981190586 0x7640c5864f040a 0x73c23a418b83da 0x151c0a041c583aa) (w 0x75401d815f004e 0x3420f9c17301e2 0x93c0fec633044a 0x86410d821503e6)))) (q (q (q (w 0x24c01341ff8316 0x5cc07881d5080e 0x8641e0821503fa 0x62c0ff8027862e) (w 0x3c613480938a6e 0x15fc0fd834b0a55 0x186c053831d052a 0x1494197829900ca)) (q (w 0xdf41bf84d70912 0x3ac07f853104d6 0x5442c9815f0092 0x86410b822d028e) (w 0x10c42ad809303b2 0xf7c1f083e30abe 0xb6207fc16d0316 0x13320eac5930092))) (q (q (w 0x164c02481d50c2a 0x754347847883ab 0x62c10b85930092 0x176404940ff81fe) (w 0x24e0eb81b10586 0x88c15b80d902c5 0x3440b981f3004e 0x62c07881d90c4e)) (q (w 0x9e04980ff02a6 0x34416180c30a61 0x532049c1d90c4e 0x44c298826d099e) (w 0x62c0138093038e 0x24e0ec862701a2 0x189c068863906d1 0x30e04981d90316))))) (q (q (q (q (w 0x168c0c381e709a5 0xf040ab80430586 0x30c07b823f01d2 0xa41b4804d0436) (w 0x9c13480d10126 0x1360ec86270316 0x4240bd839d0c61 0x140c10b8621018e)) (q (w 0x6a406e80170432 0x1340ec818b004e 0x14bc026c04d011a 0xe84008858e811b) (w 0x13bc0a1829f02ae 0x14dc10d80c702fe 0x714068810f002e 0x62c280851b0366))) (q (q (w 0x236046804d004e 0xbac046812b0a51 0x135410d84870a16 0x62c134804d0a6e) (w 0xd840be404d804e 0x9a421c84d700a6 0x1340e780270316 0x132046c04d042a)) (q (w 0xc143354093842a 0x17940e983650666 0x38c06f80bf0586 0x28a05fc4cf01ce) (w 0x73c29b80bf01be 0x9c0468093009a 0x85429840278316 0x1162013c027009a)))) (q (q (q (w 0x14c0278269025e 0x6f40e3404d8092 0x35c11d85ac809f 0x13c0e1408d81a6) (w 0x2027c0f703ba 0x9c000401d803a 0x24e1cd838e804f 0xc2051c1e906e9)) (q (w 0x3740514031848e 0xc615080308147 0x70205fc05307a1 0x32405240c38666) (w 0x145c00883c6814b 0x32063c319062e 0x1172006c0630cd2 0x1884061406380a2))) (q (q (w 0xa7c02b407380e6 0xf7c2b5843e8187 0x2cc34686370d1e 0x1a2068c6370167) (w 0x942020c6430082 0xec1b6854b02ba 0x8412c825d0292 0x5d42b980f506fa)) (q (w 0x5141bd403b866e 0xa241b2807b06fe 0x1534303853680f7 0x35e02980d081a7) (w 0xfd412040d9842e 0x38e07a8611023e 0x1a6419440e78ae2 0x83c1b68495066e)))))) (q (q (q (q (q (w 0x8dc12c82510a5e 0x23c06980e70c4a 0xb2a073c5370322 0xee2074c38f0762) (w 0x7bc07482bd0716 0xb424a8327040a 0x6540c88095011e 0x15b4102813481e3)) (q (w 0x3c416082c50126 0x23c073802d092a 0xd404e40e78322 0x40c15d8055013b) (w 0xc9c2f6854b0592 0xb5c22080170d3a 0x3c6047802d092a 0x15415d80350149))) (q (q (w 0x125400b82050206 0x24c07883b309da 0xb5c2208195071e 0xd6073808f005a) (w 0x40c02a81a70139 0x8ec163854b040a 0x110416b8495006a 0x5c04780d3005a)) (q (w 0x83c2e6403581ce 0x69c06481bb013e 0x40c33e8055040a 0x15624a801701a6) (w 0x1542a5820f0779 0xd4073808f092a 0xd6073801701c6 0x22c0c384030cad)))) (q (q (q (w 0x19a02ac32d01d6 0x116423b8045808a 0x130414c829d0266 0x59c09281ab01aa) (w 0xb542ad815902b6 0x12f41ef83e30ad6 0x1854106847680cf 0x15425e804d00ce)) (q (w 0x13619680eb0322 0x156106861508c5 0x118c14c804508ad 0x9e40998295073e) (w 0x59c09281ab08da 0xb542ad815902b6 0x1541ef83e30ad6 0xc026846b00a6))) (q (q (w 0x3ec24a801f004a 0x97419680eb011e 0xd4080801704d2 0xb142b68326803f) (w 0x83c1d7820f072a 0xc9c1968119000e 0x7c1ca8391058a 0x15b200fc08f01a6)) (q (w 0xe5416283270ad2 0x4640d98006804b 0x94162832d064e 0x65a003c08f072a) (w 0x7c00382ad004e 0xd60748326804b 0x116346827b0d1d 0xe6c24a83370a5d))))) (q (q (q (q (w 0x120c0c6404d8652 0x52c0af826900a6 0x87c1a4807b028e 0xe6c0c3804d01ba) (w 0x34c009826704a2 0x1c00f8027011e 0x164a026c025071e 0x125408281230186)) (q (w 0x15419b869880ab 0x14bc19a825106da 0x23c069839b009a 0x2c0028013071e) (w 0x7c01280270c3e 0x124068404d800e 0x153a02ac593042e 0x414191853106e2))) (q (q (w 0x15c0b7858480cf 0xf9c09f409d8b0e 0xa640298297083a 0x85c065814b00d6) (w 0xdc06b8047016e 0x27400b826900ba 0x51c0d540378022 0x19c1948333006e)) (q (w 0x1254128803504a6 0x1342e6802d0882 0x2c03c807500ee 0x9c009861f000a) (w 0x23c00f8007004a 0x4c405a400781a6 0x454110401f801a 0x23402783ae804b)))) (q (q (q (w 0xe52016c1930b2a 0x16401582c7085e 0x96c1dd80310b02 0x2412885e5005e) (w 0x184c09e802d000e 0xd9c006833f01a6 0x14c4334807b00b6 0x3b402980148013)) (q (w 0x56246841708ca 0xae15681950729 0xac00a80090a6d 0x184c09e8125005a) (w 0xd9c006800701a6 0x5c334807b00b6 0x882004c53104d2 0x341ab83af0146))) (q (q (w 0x1ec007805b06ce 0x4ec06986690a62 0x106200ac0270012 0x8040a784d70d1a) (w 0x14dc05185e30196 0xc402980330532 0x9a400882bd058a 0x5c0058083007e)) (q (w 0x34c00782510682 0x1ec02d8367001a 0xd7413a85310cd2 0x240018027002a) (w 0xb2c08d8414802b 0x542e685e50776 0x9441a08027012a 0x24001800f0016)))))))) (q (q (q (q (q (q (q (w 0x3400380d3002e 0x19a403d805b06ce 0x28c01240038a62 0x34c0098357075e) (w 0xd9c00680030082 0x14c4334807b00b6 0x8c2c94003804e 0x9c00381070216)) (q (w 0x3bc317400981ba 0x18dc00080b30092 0x85c00480e50006 0x1400580568007) (w 0x6b40018000800b 0x14c405185368007 0x12ac28180098002 0x196423f40038006))) (q (q (w 0x3405c8470801b 0x2bc171842907ce 0x3600084c509aa 0xba42ad84810525) (w 0x114c1f182f905ce 0x582007c08b0a7a 0x11c400b8659000a 0x5fc26a8519001e)) (q (w 0x1bc0008523098a 0xa9430f800b0282 0x142c2948385001a 0xc1ab839b08ea) (w 0x52c0da400b800e 0x1c1ab839b0016 0xda2003c0270006 0x54424a400b857a)))) (q (q (q (w 0x14ba006c5690b82 0x1c01383570736 0x1ec21540078006 0xe1406380070a5e) (w 0x2c006400f8006 0x1c007809306b6 0xe1400180c70022 0x13f2001c003033a)) (q (w 0x804058803902ca 0x142c13c8648800f 0x6b4339400b8832 0x19cc02a800d8006) (w 0xc0400f400f8006 0xc339816d001e 0x18641f0400f804e 0x1494263817d01da))) (q (q (w 0xd9c0bc837d065e 0xc0401380530a62 0xbf4007826901b2 0x86400680030ce6) (w 0x3600080030ce6 0xdfc1c0835301f1 0x4e16780aa801f 0x170400985a90bd5)) (q (w 0xc4c11e80110736 0x6e2009c00d0006 0xe3416580870792 0x26c0054015830e) (w 0xa64104826900a6 0x84304803b02e2 0x28c0bf83130606 0x4001823d001a))))) (q (q (q (q (w 0xc11e80088017 0xa7c3004009801a 0x18f410d83a10242 0x4400481c90b1e) (w 0x5fc0018313047a 0x460058001001a 0x12400fc04509a9 0x18f434d8551024a)) (q (w 0x196411e80a30412 0xc00580170182 0x4006817f0022 0xb4400a84c68043) (w 0x1c075841506ca 0x3e40af80f30976 0x4dc02481d1000a 0x3c010858b00d2))) (q (q (w 0x4400b86590182 0x8f40bf800b0602 0x9c00680030626 0x4c29780058002) (w 0xcec1cd8646800f 0xc00383030a5e 0x240028001001a 0xffc15e80fc8007)) (q (w 0x10f429b40058006 0x400180df000a 0x162f385ec8007 0x158a003c03d04fd) (w 0x2004c5c9051a 0x22c29e400b8872 0x334067834e801b 0x37408c8408801f)))) (q (q (q (w 0x11c4014846e8023 0xa41a2401388e6 0x40f082690d4e 0x80c000401582a6) (w 0x113410184aa8043 0x7b400082050052 0x400a80c50002 0x960ed80148047)) (q (w 0x17c00081e50029 0x12aa015c0970046 0x7ac10282030d52 0x401280290026) (w 0x400a802b03da 0xb60d884aa8057 0x3b4292822f0cda 0x401282050a6e))) (q (q (w 0xfec0b5836a805f 0x84255810d0796 0xbc0db81b9033e 0x49c0668001040a) (w 0xac0ce851d0016 0x411383cf002a 0xf8432b40218046 0x68c26240218042)) (q (w 0x11ca011c001004e 0x22c104802b802e 0x54c01280230042 0x200ac0150002) (w 0x4c00040218152 0x150c29d81de8027 0x9601384c68047 0x120a017c5a50045)))))) (q (q (q (q (q (w 0x86c01484d5030e 0xc602980010412 0x88c07686210a49 0x9429b81f507ee) (w 0x264045802a8067 0x4010822f0a4a 0x940c3801502a6 0x149411784aa806b)) (q (w 0xfdc01980ed042e 0xc4012803509ae 0x6940c3800100a6 0x12fc33940318016) (w 0x1f41cd80930606 0x82410c83990332 0x4013852f0a62 0xc60188033834a))) (q (q (w 0x9c08e8003060d 0x149407680be806b 0x54c00a8537006a 0xd601280130116) (w 0x1224053827b0611 0x4101821309ae 0x25c0154037804a 0x2015c153006a)) (q (w 0x170c2854035887a 0xa4005820909aa 0x14bc015c0010056 0x9c0fc815a8073) (w 0xba01dc02b002a 0x44403681cb072e 0xc3421d83510462 0x150c17f802307e2)))) (q (q (q (w 0x2bc18d800c8047 0xac01384c2801b 0xf60158514805f 0x15a41cd8183022d) (w 0x224025830a807f 0xe1c0b481cd0032 0x55431481b902b6 0xca41db80eb072e)) (q (w 0x4340c480150676 0x6ba00cc00103d2 0xd441a78169039a 0x148417f80230222) (w 0x144c27d845d0032 0x2c01580150942 0x18c01d4019821a 0xb5c2dd40238056))) (q (q (w 0x111c00c80130046 0x102c16a8589079e 0x2140c481f7081a 0xfc00e830709a6) (w 0xac0188015007a 0x410482150432 0x19640094019805e 0x7dc20783d30612)) (q (w 0x38401f801d0312 0x542698085090a 0x85410c802b0062 0xbc000821b0412) (w 0xac29880390032 0x2042cd8250802b 0x21200cc02907fe 0xc14021402383c6))))) (q (q (q (q (w 0x1724128839d040a 0x12ac0bc836704d6 0x54c2f2807f0032 0x40148503002a) (w 0x78c25540198632 0xb2015c00103d2 0x15fa017c0010052 0x92c00080a1050a)) (q (w 0xbc19f85608063 0x5400c83650062 0x6600080290a06 0xa400c802b076d) (w 0x84335402f8002 0xe14182801502a6 0xac017833f0cda 0xd9400c80010052))) (q (q (w 0xc00e4021802a 0x140c2f280210063 0xbc18a80010052 0x4014802b0772) (w 0x51c2fc40198032 0xc12010c019002a 0x5e42e480210006 0x400a801906ce)) (q (w 0x40f480228033 0x82400684d28043 0x6426185310a12 0x740098001004e) (w 0x360a980170006 0x14dc00080610069 0x5e006852f002a 0x54c00082090821)))) (q (q (q (w 0x3429b852f002a 0x8e00684868033 0xb9428580ad0b3d 0x10dc1ea819d09aa) (w 0xcbc18e8435083e 0x541b182db0ac2 0x9c26280ed0a5e 0x5c291801905fa)) (q (w 0x3429b821b0046 0x6041ac40238002 0xa7c22f861b00a2 0xfe4011858f0742) (w 0x614197831d086e 0xb6c0bf81c90ac2 0x5429b83630a02 0x131429180ed0a5e))) (q (q (w 0xbf40008027001a 0x5c00c83050626 0x15440248044801b 0x14bc1ac8125076e) (w 0x123c143863309a6 0x85410d8219049a 0xf0c00682690412 0x560008227078a)) (q (w 0x5e1db867b0685 0x4104821b003d 0x86431980170092 0x89c00a8273042a) (w 0x9a41e285470002 0x49400383c3001a 0x9a41e281388033 0x18ca00fc015001a))))))) (q (q (q (q (q (w 0x85410c8273002e 0x9a41e285470786 0x540008227001a 0x154431e4015803e) (w 0x85410c84750a5e 0x5e00682690002 0xd6200ac019002a 0x9a41e28161000e)) (q (w 0x82003c015001a 0x1c11682190052 0x7c429740158002 0x1c116801508ea) (w 0x85410c800d04d2 0xa8a003c0010412 0xc0c284ef0756 0x13bc0f8822d00ca))) (q (q (w 0x18cc10480170a5e 0x9a410c80070996 0x560008215001a 0x12416b85510bd9) (w 0x9a418480bb0026 0x130c1e98001001a 0x86c24280a7004e 0x4014820909a6)) (q (w 0x49422a818e802f 0x103c2cb81fb003a 0x134c24280a7002e 0x5401480db0986) (w 0x9c00384cb0c66 0x82410a821b0432 0x1e00682690002 0x560bb81730109)))) (q (q (q (w 0x8640068269000e 0x9a2003c001042a 0x85410c800d002a 0x6841f440158002) (w 0x6c096812900e2 0x6fc1c48387061a 0x17ec18f834f001e 0x102c2198589088e)) (q (w 0x165c2b28567081a 0x624075835f021a 0x3d4291800b05fe 0x14bc008837d0292) (w 0x5400380010412 0x3e01a800d04d2 0x410d80a7090d 0x4a007c031001e))) (q (q (w 0xe1c1cb830907ca 0xbfc0c4840b088e 0x2c18383fd0a42 0x742cb840f07a6) (w 0x1c01980e1007e 0x86c242800d04d2 0x3c01480850042 0x29c00082150432)) (q (w 0x86c0078029090a 0xa426140078002 0x1c0008027098a 0x41048207000f) (w 0x4104800709aa 0x702005c537000f 0x3e405a80dd03d2 0x5dc0058007004e))))) (q (q (w 0x3e000800d04d2 0xf3c0db81cb00e5 0x4c04580bd07c2 0x3c1998009000a) (w 0x57c075819b0016 0x9a40bb81610092 0x140c0128001001a 0x160038531000e)) (q (w 0x12004c0070a61 0x1fc016400d828e 0x2c003802b0772 0x2600680010012) (w 0x24400980370955 0x494001800905ae 0x1c000800d000a 0x385310016)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640601 : (runProg 5 (evenMask 217) (s1640601,get4 s1640601 0) p1640601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h48 h55 h59 h61 h64 h79 h94 h95 h107 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u62 := (R u64 (R u63 (R u48 Z3267 48) 63) 64)
  have u60 := (R u64 (R u63 (R u48 Z3270 48) 63) 64)
  have u56 := (R u64 (R u63 (R u48 Z3272 48) 63) 64)
  have u32 := (R u64 (R u63 (R u48 Z3274 48) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have good : Claims4 f s1640601 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1499 u95 95) u125 125),Z3577,(R (R u1 Z18 1) u2 2)⟩,⟨Z472,Z1905,Z3954,Z472⟩,⟨Z962,Z2525,(R Z4100 u60 60),Z962⟩,⟨Z1227,(R (R Z2910 u119 119) u128 128),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z125 65),(R u94 Z1548 94),Z3733,(R u65 Z125 65)⟩,⟨Z615,Z2056,(R Z4009 u56 56),Z615⟩,⟨(R u82 Z1011 82),Z2623,(R Z4154 u56 56),(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),Z2997,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1731 98),Z3817,(R u65 Z238 65)⟩,⟨Z815,(R u111 (R u107 Z2201 107) 111),Z4045,Z815⟩,⟨Z1074,Z2692,Z1074,Z1074⟩,⟨(R Z1388 u95 95),(R u94 Z3221 94),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R Z377 u16 16),(R u34 Z1802 34),(R Z3917 u62 62),(R Z377 u16 16)⟩,⟨(R u82 Z909 82),(R (R Z2300 u47 47) u61 61),(R Z4073 u32 32),(R u82 Z909 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2779 u56 56) u62 62),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1432,Z3463,Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u94 Z1530 94),Z3591,(R u65 Z27 65)⟩,⟨Z515,(R u98 Z1937 98),(R Z3960 u62 62),Z515⟩,⟨Z966,Z2541,(R (R Z4129 u56 56) u109 109),Z966⟩,⟨Z1248,(R (R Z2938 u59 59) u61 61),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z130 65),(R u94 Z1646 94),Z3741,(R u65 Z130 65)⟩,⟨(R u15 Z622 15),(R Z2088 u43 43),(R Z4015 u62 62),(R u15 Z622 15)⟩,⟨Z1032,(R (R Z2642 u119 119) u123 123),(R Z4160 u60 60),Z1032⟩,⟨(R u82 Z1323 82),Z3007,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z300,(R u98 Z1737 98),Z3841,Z300⟩,⟨(R (R Z827 u79 79) u112 112),(R u111 (R u107 Z2214 107) 111),(R Z4050 u32 32),(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1109 82),Z2699,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3317,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z403,(R u98 Z1836 98),Z3927,Z403⟩,⟨(R u82 (R Z916 u66 66) 82),(R u48 Z2331 48),(R (R Z4077 u32 32) u60 60),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1185,Z2787,Z1185,Z1185⟩,⟨Z1438,Z3488,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z1536 94),Z3596,(R u65 Z31 65)⟩,⟨(R u107 Z554 107),(R u98 Z1949 98),(R Z3987 u32 32),(R u107 Z554 107)⟩,⟨(R u18 Z983 18),(R u34 (R u18 Z2561 18) 34),Z4144,(R u18 Z983 18)⟩,⟨Z1274,(R (R Z2960 u123 123) u125 125),Z1274,Z1274⟩⟩,⟨⟨Z186,(R u34 (R u1 Z1666 1) 34),Z3787,Z186⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z2125 34),Z4027,(R (R Z666 u79 79) u109 109)⟩,⟨Z1053,(R (R Z2673 u56 56) u60 60),(R (R Z4164 u56 56) u62 62),Z1053⟩,⟨(R u94 (R u82 Z1332 82) 94),Z3111,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 (R Z1745 u66 66) 98),Z3866,(R u39 Z310 39)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2253 107),Z4060,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2726 u55 55) u61 61),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨Z1423,Z3335,Z1423,Z1423⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1841 98),(R Z3938 u60 60),(R u1 Z421 1)⟩,⟨Z948,(R (R Z2376 u109 109) u112 112),Z4089,Z948⟩,⟨Z1212,Z2795,Z1212,Z1212⟩,⟨Z1442,Z3538,Z1442,Z1442⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u94 Z1541 94),Z3684,(R u1 Z99 1)⟩,⟨Z598,Z2011,(R Z3998 u109 109),Z598⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2587 82) 98),(R Z4149 u60 60),(R u82 Z1000 82)⟩,⟨Z1283,(R (R Z2991 u60 60) u62 62),Z1283,Z1283⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R u65 Z1692 65) 98),Z3799,(R u65 Z231 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z2160 98),(R Z4035 u32 32),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1065,Z2681,Z1065,Z1065⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3120 u123 123) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u107 Z1780 107),Z3901,(R (R Z350 u79 79) u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2265,(R Z4065 u32 32),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2750 u119 119) u125 125),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1427,Z3395,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z449 65),(R u39 Z1866 39),Z3945,(R u65 Z449 65)⟩,⟨Z952,(R u64 (R u48 Z2449 48) 64),Z4094,Z952⟩,⟨Z1223,Z2898,Z1223,Z1223⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z3543,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z1527 94),Z3578,(R u65 Z24 65)⟩,⟨(R Z509 u66 66),(R u34 Z1911 34),Z3956,(R Z509 u66 66)⟩,⟨Z963,Z2537,(R Z4102 u62 62),Z963⟩,⟨Z1228,(R Z2911 u128 128),Z1228,Z1228⟩⟩,⟨⟨(R u65 Z126 65),(R u94 Z1551 94),Z3735,(R u65 Z126 65)⟩,⟨Z616,(R (R Z2059 u103 103) u112 112),(R Z4010 u56 56),Z616⟩,⟨(R u82 Z1012 82),Z2630,(R Z4156 u60 60),(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2998,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1732 98),Z3830,(R u65 Z239 65)⟩,⟨Z817,(R u111 (R u107 Z2203 107) 111),(R Z4046 u56 56),Z817⟩,⟨(R u18 Z1082 18),Z2693,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u94 Z3222 94),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u16 16),(R u34 Z1803 34),Z3918,(R Z378 u16 16)⟩,⟨(R u82 Z910 82),(R (R Z2302 u47 47) u61 61),(R Z4074 u32 32),(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2781,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1433,Z3464,Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u94 Z1533 94),Z3593,(R u65 Z28 65)⟩,⟨(R u15 Z518 15),(R u98 Z1942 98),Z3982,(R u15 Z518 15)⟩,⟨Z967,(R u34 (R u18 Z2551 18) 34),(R (R Z4131 u60 60) u109 109),Z967⟩,⟨Z1262,Z2948,Z1262,Z1262⟩⟩,⟨⟨Z139,Z1649,Z3756,Z139⟩,⟨Z625,(R u107 Z2093 107),(R Z4016 u62 62),Z625⟩,⟨Z1038,(R (R Z2645 u119 119) u123 123),(R Z4161 u62 62),Z1038⟩,⟨(R u94 (R u82 Z1325 82) 94),Z3015,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z303,(R u98 Z1739 98),Z3848,Z303⟩,⟨(R (R Z828 u79 79) u112 112),(R (R u107 Z2220 107) u123 123),Z4052,(R (R Z828 u79 79) u112 112)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2719,(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1394,Z3325,Z1394,Z1394⟩⟩,⟨⟨Z404,(R u98 Z1837 98),(R Z3930 u109 109),Z404⟩,⟨Z917,(R u48 Z2333 48),(R (R Z4078 u32 32) u62 62),Z917⟩,⟨(R (R Z1208 u32 32) u56 56),Z2788,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z1439,Z3491,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 Z1538 94),Z3620,(R u65 Z32 65)⟩,⟨(R u107 Z558 107),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3988 u32 32),(R u107 Z558 107)⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2577 82) 98),(R Z4145 u56 56),(R u82 Z997 82)⟩,⟨Z1277,(R (R Z2961 u123 123) u125 125),Z1277,Z1277⟩⟩,⟨⟨(R Z188 u66 66),(R u34 (R u1 Z1668 1) 34),Z3789,(R Z188 u66 66)⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z2148 98),(R Z4030 u56 56),(R (R Z694 u16 16) u30 30)⟩,⟨Z1058,Z2678,(R Z4165 u60 60),Z1058⟩,⟨Z1341,Z3112,Z1341,Z1341⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1746,Z3875,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2257 107),(R Z4061 u56 56),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,Z2733,Z1129,Z1129⟩,⟨Z1424,Z3337,Z1424,Z1424⟩⟩,⟨⟨(R u1 Z426 1),Z1850,(R Z3939 u62 62),(R u1 Z426 1)⟩,⟨Z949,(R (R Z2377 u109 109) u112 112),Z4090,Z949⟩,⟨Z1213,Z2804,Z1213,Z1213⟩,⟨Z1446,Z3539,Z1446,Z1446⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u94 Z1542 94),Z3686,(R u1 Z103 1)⟩,⟨Z612,(R u48 (R u39 Z2016 39) 48),Z4003,Z612⟩,⟨(R u82 Z1007 82),Z2594,(R Z4150 u60 60),(R u82 Z1007 82)⟩,⟨Z1286,Z2992,Z1286,Z1286⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1694 65) 98),Z3803,(R u65 Z232 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z2163 98),Z4037,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1069,Z2682,Z1069,Z1069⟩,⟨Z1369,(R (R Z3122 u123 123) u128 128),Z1369,Z1369⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u107 Z1781 107),(R Z3903 u32 32),(R (R Z351 u79 79) u103 103)⟩,⟨(R u82 Z902 82),Z2269,(R Z4066 u32 32),(R u82 Z902 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2751 u125 125),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1428,Z3451,Z1428,Z1428⟩⟩,⟨⟨(R u65 Z450 65),(R u39 Z1867 39),(R Z3946 u32 32),(R u65 Z450 65)⟩,⟨Z953,(R u48 (R (R Z2457 u16 16) u47 47) 48),(R Z4095 u56 56),Z953⟩,⟨Z1224,(R (R Z2906 u119 119) u128 128),Z1224,Z1224⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z3547,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z1528 94),Z3579,(R u65 Z25 65)⟩,⟨(R Z510 u66 66),(R u98 Z1932 98),(R Z3957 u56 56),(R Z510 u66 66)⟩,⟨Z964,Z2538,(R Z4126 u109 109),Z964⟩,⟨Z1231,Z2912,Z1231,Z1231⟩⟩,⟨⟨(R u65 Z127 65),(R u94 Z1643 94),Z3738,(R u65 Z127 65)⟩,⟨Z617,Z2064,Z4012,Z617⟩,⟨Z1023,Z2636,(R Z4157 u62 62),Z1023⟩,⟨(R u94 (R u82 Z1319 82) 94),Z3003,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z287,(R u98 Z1735 98),Z3835,Z287⟩,⟨Z820,(R u111 (R u107 Z2207 107) 111),(R Z4048 u60 60),Z820⟩,⟨(R u82 Z1103 82),Z2696,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u94 Z3223 94),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z388,(R u98 Z1826 98),Z3921,Z388⟩,⟨(R u82 Z912 82),Z2329,(R (R Z4075 u32 32) u56 56),(R u82 Z912 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2782,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1436,Z3465,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u94 Z1534 94),Z3594,(R u65 Z29 65)⟩,⟨Z541,(R u98 Z1943 98),Z3984,Z541⟩,⟨Z970,(R u34 (R u18 Z2557 18) 34),(R (R Z4132 u62 62) u109 109),Z970⟩,⟨Z1265,Z2958,Z1265,Z1265⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1657 u95 95) u128 128),Z3758,(R Z165 u2 2)⟩,⟨Z628,(R u107 Z2106 107),(R Z4019 u32 32),Z628⟩,⟨Z1043,(R (R Z2646 u119 119) u123 123),(R Z4162 u56 56),Z1043⟩,⟨(R u82 Z1329 82),Z3016,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1740 98),Z3854,(R u15 Z308 15)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2223,(R Z4055 u109 109),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1397,Z3328,Z1397,Z1397⟩⟩,⟨⟨Z405,(R u98 Z1839 98),Z3935,Z405⟩,⟨Z935,Z2374,(R Z4084 u109 109),Z935⟩,⟨Z1210,Z2793,Z1210,Z1210⟩,⟨Z1440,Z3495,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u94 Z1539 94),Z3632,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z559 u79 79),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3991,(R Z559 u79 79)⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2583 82) 98),(R Z4146 u56 56),(R u82 Z998 82)⟩,⟨Z1280,(R (R Z2964 u123 123) u125 125),Z1280,Z1280⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R u1 Z1669 1) 34),Z3791,(R Z190 u66 66)⟩,⟨(R u94 Z711 94),(R u98 Z2154 98),(R Z4032 u60 60),(R u94 Z711 94)⟩,⟨Z1063,Z2679,(R Z4166 u62 62),Z1063⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3118 u123 123) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z329,(R u39 Z1752 39),Z3881,Z329⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2258 107),(R Z4063 u60 60),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2747 u119 119) u125 125),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1425,Z3339,Z1425,Z1425⟩⟩,⟨⟨(R u65 Z440 65),Z1852,Z3942,(R u65 Z440 65)⟩,⟨Z950,(R (R Z2378 u109 109) u112 112),Z4092,Z950⟩,⟨Z1215,Z2805,Z1215,Z1215⟩,⟨Z1447,Z3540,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u94 Z1545 94),Z3688,(R u65 Z115 65)⟩,⟨Z613,(R u48 (R u39 Z2020 39) 48),Z4006,Z613⟩,⟨(R u82 Z1008 82),(R (R Z2616 u55 55) u59 59),(R Z4151 u62 62),(R u82 Z1008 82)⟩,⟨Z1288,Z2994,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R u65 Z1695 65) 98),Z3806,(R u65 Z233 65)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u111 (R u107 Z2197 107) 111),(R Z4040 u109 109),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1070,Z2690,Z1070,Z1070⟩,⟨Z1370,(R Z3123 u128 128),Z1370,Z1370⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u107 Z1792 107),(R Z3914 u56 56),(R (R Z352 u79 79) u103 103)⟩,⟨(R u82 Z906 82),(R Z2275 u112 112),(R (R Z4069 u32 32) u109 109),(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),(R (R Z2752 u119 119) u125 125),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1429,Z3460,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z452 65),Z1872,Z3948,(R u65 Z452 65)⟩,⟨Z960,Z2488,(R Z4096 u56 56),Z960⟩,⟨Z1225,(R (R Z2907 u119 119) u128 128),Z1225,Z1225⟩,⟨(R (R Z1473 u31 31) u61 61),Z3574,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u94 Z1529 94),Z3589,(R u65 Z26 65)⟩,⟨Z512,(R u98 Z1936 98),(R Z3959 u60 60),Z512⟩,⟨Z965,Z2539,(R Z4127 u109 109),Z965⟩,⟨Z1235,(R (R Z2934 u59 59) u61 61),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z128 65),(R u94 Z1644 94),Z3739,(R u65 Z128 65)⟩,⟨(R u15 Z621 15),Z2083,(R Z4014 u60 60),(R u15 Z621 15)⟩,⟨Z1027,(R (R Z2641 u119 119) u123 123),(R Z4158 u56 56),Z1027⟩,⟨(R u82 Z1322 82),Z3004,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z293,(R u98 Z1736 98),Z3837,Z293⟩,⟨(R (R Z825 u79 79) u112 112),(R u111 (R u107 Z2209 107) 111),(R Z4049 u62 62),(R (R Z825 u79 79) u112 112)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2697,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3224 u125 125) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z402,(R u98 Z1828 98),(R Z3925 u32 32),Z402⟩,⟨(R u82 Z914 82),(R u48 Z2330 48),(R Z4076 u32 32),(R u82 Z914 82)⟩,⟨Z1182,Z2783,Z1182,Z1182⟩,⟨Z1437,Z3467,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u94 Z1535 94),Z3595,(R u65 Z30 65)⟩,⟨(R u107 Z548 107),(R u98 Z1948 98),Z3986,(R u107 Z548 107)⟩,⟨(R u18 Z973 18),(R u34 (R u18 Z2560 18) 34),Z4142,(R u18 Z973 18)⟩,⟨Z1268,(R (R Z2959 u123 123) u125 125),Z1268,Z1268⟩⟩,⟨⟨Z177,Z1659,Z3763,Z177⟩,⟨(R u15 Z634 15),(R u34 Z2119 34),Z4021,(R u15 Z634 15)⟩,⟨Z1051,Z2647,(R (R Z4163 u56 56) u60 60),Z1051⟩,⟨(R u94 (R u82 Z1331 82) 94),Z3017,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u98 Z1742 98),Z3861,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2252 107),Z4058,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2722 u55 55) u61 61),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z1421,Z3333,Z1421,Z1421⟩⟩,⟨⟨Z406,(R u98 Z1840 98),(R Z3936 u56 56),Z406⟩,⟨Z937,Z2375,Z4088,Z937⟩,⟨Z1211,Z2794,Z1211,Z1211⟩,⟨Z1441,Z3496,Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u94 Z1540 94),Z3639,(R u1 Z91 1)⟩,⟨Z565,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3992,Z565⟩,⟨(R u82 Z999 82),(R u98 (R u82 Z2586 82) 98),Z4148,(R u82 Z999 82)⟩,⟨Z1282,Z2965,Z1282,Z1282⟩⟩,⟨⟨(R Z191 u66 66),(R u98 (R u65 Z1689 65) 98),Z3792,(R Z191 u66 66)⟩,⟨Z719,(R u98 Z2157 98),(R Z4033 u62 62),Z719⟩,⟨Z1064,Z2680,(R (R Z4167 u60 60) u62 62),Z1064⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3119 u123 123) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u39 Z1765 39),Z3895,(R (R Z348 u79 79) u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2259 107),(R Z4064 u62 62),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2748 u119 119) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1426,Z3357,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z446 65),(R u39 Z1854 39),Z3944,(R u65 Z446 65)⟩,⟨Z951,(R (R Z2379 u109 109) u112 112),Z4093,Z951⟩,⟨Z1217,Z2897,Z1217,Z1217⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z3542,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 Z1546 94),Z3697,(R u65 Z117 65)⟩,⟨Z614,Z2053,Z4008,Z614⟩,⟨(R u82 Z1009 82),(R (R Z2620 u55 55) u59 59),(R Z4152 u62 62),(R u82 Z1009 82)⟩,⟨(R u18 Z1290 18),Z2995,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R Z1729 u2 2) 34),Z3809,(R u65 Z237 65)⟩,⟨Z814,(R u107 Z2200 107),Z4043,Z814⟩,⟨Z1072,Z2691,Z1072,Z1072⟩,⟨Z1375,Z3220,Z1375,Z1375⟩⟩,⟨⟨Z353,(R Z1795 u103 103),(R Z3916 u60 60),Z353⟩,⟨(R u82 Z907 82),(R (R Z2299 u47 47) u61 61),(R Z4072 u32 32),(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2753,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1430,Z3462,Z1430,Z1430⟩⟩,⟨⟨Z460,(R (R Z1900 u103 103) u109 109),(R Z3951 u109 109),Z460⟩,⟨Z961,Z2499,Z4098,Z961⟩,⟨Z1226,(R (R Z2909 u119 119) u128 128),Z1226,Z1226⟩,⟨(R u94 Z1478 94),Z3575,(R u94 Z1478 94),(R u94 Z1478 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640601 ok1640601)
