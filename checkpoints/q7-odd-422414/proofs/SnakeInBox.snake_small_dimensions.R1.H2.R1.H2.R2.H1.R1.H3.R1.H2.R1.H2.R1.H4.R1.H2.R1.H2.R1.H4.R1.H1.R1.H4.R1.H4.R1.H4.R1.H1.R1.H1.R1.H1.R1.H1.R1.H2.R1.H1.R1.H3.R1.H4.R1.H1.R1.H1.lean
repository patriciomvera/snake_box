import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2574475 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 172627285327898) (lf 136904768684216) (lf 141838208024582)) (node (lf 10403111059) (lf 6510223377) (lf 3318163) (lf 10403111059)) (node (lf 18143888220177) (lf 136903762026649) (lf 123157516910646) (lf 18143888220177)) (node (lf 1450033) (lf 8121032807) (lf 1450033) (lf 1450033))) (node (node (lf 13355901063) (lf 14228750536) (lf 3383707) (lf 13355901063)) (node (lf 12282175639) (lf 133605361344659) (lf 3482023) (lf 12282175639)) (node (lf 127005875298439) (lf 1810525) (lf 1753174) (lf 127005875298439)) (node (lf 102816619602099) (lf 129207851638955) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 95117487743115) (lf 14027399305) (lf 3473719) (lf 95117487743115)) (node (lf 828746454143238280) (lf 1761367) (lf 3539327) (lf 828746454143238280)) (node (lf 32438747504683) (lf 778327) (lf 1982578) (lf 32438747504683)) (node (lf 16443187381) (lf 64329148424243) (lf 16443187381) (lf 16443187381))) (node (node (lf 82209907429036952849072136) (lf 7315628109) (lf 3408207) (lf 82209907429036952849072136)) (node (lf 14698111115) (lf 66526963769431) (lf 126454038577176) (lf 14698111115)) (node (lf 1417387) (lf 15705358563) (lf 1417387) (lf 1417387)) (node (lf 66524279136281) (lf 1675405039931916340) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 9799024774) (lf 1532085) (lf 1056889) (lf 9799024774)) (node (lf 14161240211) (lf 1728595) (lf 3514795) (lf 14161240211)) (node (lf 160532187676712) (lf 9150562459341049888920) (lf 117660227125306) (lf 160532187676712)) (node (lf 11879702701) (lf 136904835915945) (lf 11879702701) (lf 11879702701))) (node (node (lf 92919001325703) (lf 5839052807) (lf 3309861) (lf 92919001325703)) (node (lf 12282159251) (lf 1744981) (lf 3277173) (lf 12282159251)) (node (lf 1384489) (lf 123709890977949) (lf 136354072559706) (lf 1384489)) (node (lf 133602945163411) (lf 7315742765) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1171471) (lf 6107537483) (lf 3440955) (lf 1171471)) (node (lf 972878684850651272) (lf 12617996333166656798742) (lf 102264245534736) (lf 972878684850651272)) (node (lf 58827831894059) (lf 106390194929471084095471648) (lf 58827831894059) (lf 58827831894059)) (node (lf 1396146674501828630) (lf 1666395641519685682) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 114910844559503) (lf 15906513101) (lf 3162451) (lf 114910844559503)) (node (lf 8043618171440365453450) (lf 103972048137830297449857048) (lf 100066027552796) (lf 8043618171440365453450)) (node (lf 1941677) (lf 1612345848116297798) (lf 1941677) (lf 1941677)) (node (lf 16711622839) (lf 136355885252788) (lf 16711622839) (lf 16711622839)))) (node (node (node (lf 4764852231) (lf 1417373) (lf 3187075) (lf 4764852231)) (node (lf 954862087250813074) (lf 63227757748243) (lf 3457383) (lf 954862087250813074)) (node (lf 12081004712) (lf 12765570287955625000986) (lf 128655343566906) (lf 12081004712)) (node (lf 11879686289) (lf 59930564976683) (lf 11879686289) (lf 11879686289))) (node (node (lf 5033287691) (lf 126457260597382) (lf 3440943) (lf 5033287691)) (node (lf 14429642887) (lf 14564368595) (lf 3187075) (lf 14429642887)) (node (lf 12416524455) (lf 1008927827197329564) (lf 133055940280416) (lf 12416524455)) (node (lf 1089973376486105234) (lf 1892527) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 3154239495) (lf 12175328519691929477130) (lf 3350935) (lf 3154239495)) (node (lf 50031738707979) (lf 118761685926086) (lf 128652524994576) (lf 50031738707979)) (node (lf 129205167022219) (lf 15101296856) (lf 129205167022219) (lf 129205167022219)) (node (lf 101717107859607) (lf 134706483585203) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 936845489248256136) (lf 1504253957957566534) (lf 3473751) (lf 936845489248256136)) (node (lf 14832345237) (lf 123709622509769) (lf 123155772080156) (lf 14832345237)) (node (lf 1360113478899384334) (lf 128108608643271) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 12416524441) (lf 13872528070710125199416) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 10134610055) (lf 178126521466952) (lf 3449251) (lf 10134610055)) (node (lf 47832446984211) (lf 133605361361107) (lf 3457387) (lf 47832446984211)) (node (lf 56628540203047) (lf 120960977617098) (lf 123159664394326) (lf 56628540203047)) (node (lf 32439284441139) (lf 1630361895557480490) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 11476787339) (lf 14564270279) (lf 3162419) (lf 11476787339)) (node (lf 84628054252200188107210772) (lf 16443449557) (lf 3408255) (lf 84628054252200188107210772)) (node (lf 15637815465) (lf 6510338135) (lf 136354877866086) (lf 15637815465)) (node (lf 12416622771) (lf 1657384043480219696) (lf 12416622771) (lf 12416622771))) (node (node (lf 11745239183) (lf 128656552321162) (lf 3293509) (lf 11745239183)) (node (lf 14698127515) (lf 118211594469526) (lf 102264782405656) (lf 14698127515)) (node (lf 1417261) (lf 63229100089443) (lf 1417261) (lf 1417261)) (node (lf 101167352037526) (lf 134156727763122) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 5570453523) (lf 1712209) (lf 3359067) (lf 5570453523)) (node (lf 1261718) (lf 119311441666201) (lf 123156980039726) (lf 1261718)) (node (lf 11879702695) (lf 127008828350631) (lf 11879702695) (lf 11879702695)) (node (lf 1531963) (lf 136904835801273) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1138823) (lf 1414162721943142426) (lf 1121530463204868280) (lf 1138823)) (node (lf 12013723795) (lf 123709085556881) (lf 3375457) (lf 12013723795)) (node (lf 53328528777241) (lf 136904298930377) (lf 126456051843126) (lf 53328528777241)) (node (lf 3288719405) (lf 8121032777) (lf 3288719405) (lf 3288719405))) (node (node (lf 13356032135) (lf 1630279) (lf 3375377) (lf 13356032135)) (node (lf 14429659287) (lf 981902380739747986) (lf 3506545) (lf 14429659287)) (node (lf 819750800968704134) (lf 53332555816989) (lf 123159932829786) (lf 819750800968704134)) (node (lf 133602945179827) (lf 1062978719843958954) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 112710479093899) (lf 15638143177) (lf 3506487) (lf 112710479093899)) (node (lf 972861642219094152) (lf 48934106488855) (lf 83572547584016) (lf 972861642219094152)) (node (lf 58827026571307) (lf 1843297) (lf 2031736) (lf 58827026571307)) (node (lf 1482901) (lf 63228563054643) (lf 1482901) (lf 1482901))) (node (node (lf 114908697059469) (lf 14027432139) (lf 3440975) (lf 114908697059469)) (node (lf 14698373275) (lf 53332287348761) (lf 128653061865496) (lf 14698373275)) (node (lf 1450157) (lf 16242229475) (lf 1450157) (lf 1450157)) (node (lf 12416639157) (lf 136905641320661) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 1105927) (lf 1532077) (lf 8658034785) (lf 1105927)) (node (lf 14161436819) (lf 63227757764691) (lf 3162467) (lf 14161436819)) (node (lf 1417385) (lf 9150593986187708924056) (lf 119859250413626) (lf 1417385)) (node (lf 97318524526737) (lf 128108541313192) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 900812294115631238) (lf 127008023060679) (lf 3326245) (lf 900812294115631238)) (node (lf 14429642899) (lf 6241820755) (lf 3375481) (lf 14429642899)) (node (lf 3825541159) (lf 123709890928797) (lf 1785946) (lf 3825541159)) (node (lf 133603213598867) (lf 15906472108) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 1140973575) (lf 7181393995) (lf 3473723) (lf 1140973575)) (node (lf 1269787) (lf 12617996332616565440534) (lf 119856431841296) (lf 1269787)) (node (lf 58827026554891) (lf 106390194929471083827036192) (lf 58827026554891) (lf 58827026554891)) (node (lf 1396146674501730326) (lf 1666395090623021106) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 792713258540826760) (lf 14027432077) (lf 3359063) (lf 792713258540826760)) (node (lf 1286173) (lf 123709622509781) (lf 102265050841116) (lf 1286173)) (node (lf 1433647) (lf 1612345848116297766) (lf 1433647) (lf 1433647)) (node (lf 136901614297257) (lf 2039929) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 9597689991) (lf 102266662387868) (lf 3293443) (lf 9597689991)) (node (lf 954862087519248530) (lf 12470404365078758055954) (lf 3309929) (lf 954862087519248530)) (node (lf 1368103) (lf 12765570287955624935450) (lf 136351925076026) (lf 1368103)) (node (lf 11879653521) (lf 1630362445917470794) (lf 11879653521) (lf 11879653521))) (node (node (lf 9597722763) (lf 1646665) (lf 3457327) (lf 9597722763)) (node (lf 14429905047) (lf 14832804051) (lf 3416479) (lf 14429905047)) (node (lf 15637749927) (lf 1008927827197264028) (lf 136354475212896) (lf 15637749927)) (node (lf 1482805) (lf 15705358510) (lf 1482805) (lf 1482805))) (node (node (lf 9731956875) (lf 129207314784459) (lf 3547567) (lf 9731956875)) (node (lf 10537361555) (lf 972895731106496662) (lf 136349106503696) (lf 10537361555)) (node (lf 837765199746654346) (lf 15101296848) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 828762948696850582) (lf 133605898215603) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 936845489248239752) (lf 1504253957957566478) (lf 3490135) (lf 936845489248239752)) (node (lf 990878240020267148) (lf 136904298930391) (lf 128653330300956) (lf 990878240020267148)) (node (lf 1360112928808026126) (lf 15638257831) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16711622825) (lf 13872528070710125068344) (lf 16711622825) (lf 16711622825)))) (node (node (node (lf 11208351879) (lf 1679561) (lf 3482023) (lf 11208351879)) (node (lf 47832446984199) (lf 133605361377491) (lf 3506539) (lf 47832446984199)) (node (lf 100617059377319) (lf 120960977617050) (lf 126458199326806) (lf 100617059377319)) (node (lf 32439284424723) (lf 15772442827) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 13624270987) (lf 15638012103) (lf 3359031) (lf 13624270987)) (node (lf 84628054252200188107210760) (lf 14564368533) (lf 3441023) (lf 84628054252200188107210760)) (node (lf 12416524425) (lf 794719) (lf 1884262) (lf 12416524425)) (node (lf 1482931) (lf 1657395038864932912) (lf 1482931) (lf 1482931))) (node (node (lf 11745222795) (lf 1679437) (lf 3342661) (lf 11745222795)) (node (lf 12550627475) (lf 1777753) (lf 117657945423896) (lf 12550627475)) (node (lf 7315234859) (lf 194621209362531) (lf 7315234859) (lf 7315234859)) (node (lf 100617260679318) (lf 1099011914909499570) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10134659219) (lf 794705) (lf 3391835) (lf 10134659219)) (node (lf 1261710) (lf 136903762043033) (lf 1425454) (lf 1261710)) (node (lf 11879702671) (lf 15503777959) (lf 11879702671) (lf 11879702671)) (node (lf 32439015923739) (lf 136905574121688) (lf 32439015923739) (lf 32439015923739))))) (node (node (node (node (lf 1204359) (lf 12550824091) (lf 1056863) (lf 1204359)) (node (lf 14161207443) (lf 123709085524113) (lf 3440993) (lf 14161207443)) (node (lf 53328528777233) (lf 123709622395033) (lf 136351656640566) (lf 53328528777233)) (node (lf 3288719401) (lf 13282196222757367775272) (lf 3288719401) (lf 3288719401))) (node (node (lf 13745036271623) (lf 5839069255) (lf 3375385) (lf 13745036271623)) (node (lf 118207768879239) (lf 1089988771796639890) (lf 3391859) (lf 118207768879239)) (node (lf 1035923583082487942) (lf 123709890978005) (lf 126458467762266) (lf 1035923583082487942)) (node (lf 133603213615283) (lf 1941613) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 918828891648401546) (lf 14564270217) (lf 3522871) (lf 918828891648401546)) (node (lf 972878684850667668) (lf 12617996333166656897094) (lf 85771570872336) (lf 972878684850667668)) (node (lf 58827831877675) (lf 106390194929471084095537232) (lf 58827831877675) (lf 58827831877675)) (node (lf 2007221) (lf 1666395641519816786) (lf 2007221) (lf 2007221))) (node (node (lf 97316511015049) (lf 14832738507) (lf 3457359) (lf 97316511015049)) (node (lf 120409073868947) (lf 66526426882073) (lf 136349643374616) (lf 120409073868947)) (node (lf 11879686285) (lf 16242262243) (lf 11879686285) (lf 11879686285)) (node (lf 12416639145) (lf 136905641320629) (lf 12416639145) (lf 12416639145)))) (node (node (node (lf 1543626759) (lf 1532061) (lf 1056865) (lf 1543626759)) (node (lf 15944596496403) (lf 47834460741651) (lf 3342691) (lf 15944596496403)) (node (lf 1482921) (lf 1794139) (lf 123157785346106) (lf 1482921)) (node (lf 11879702697) (lf 136355079848104) (lf 11879702697) (lf 11879702697))) (node (node (lf 900812294652502150) (lf 127008023044231) (lf 3359023) (lf 900812294652502150)) (node (lf 118209782145171) (lf 6241853525) (lf 3449251) (lf 118209782145171)) (node (lf 7046897705) (lf 123709890863261) (lf 126458870415456) (lf 7046897705)) (node (lf 837769598330101906) (lf 1925351) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 3154255887) (lf 6107521035) (lf 3506491) (lf 3154255887)) (node (lf 50031738724379) (lf 119311441748119) (lf 123154966773776) (lf 50031738724379)) (node (lf 58827831861259) (lf 123709890961617) (lf 58827831861259) (lf 58827831861259)) (node (lf 1396146124410372118) (lf 134706483716307) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 936828446616682632) (lf 15906611405) (lf 3408215) (lf 936828446616682632)) (node (lf 10537361557) (lf 136903762043093) (lf 117658213859356) (lf 10537361557)) (node (lf 25841409253391) (lf 1612345848116068390) (lf 25841409253391) (lf 25841409253391)) (node (lf 12416622745) (lf 66528306077753) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 10134560903) (lf 1515697) (lf 3326211) (lf 10134560903)) (node (lf 1237015) (lf 120410953392339) (lf 3342697) (lf 1237015)) (node (lf 30239724216359) (lf 12765570287405265141786) (lf 1523770) (lf 30239724216359)) (node (lf 797232803100295312) (lf 1630362445917470762) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 10403029131) (lf 5973352521) (lf 3506479) (lf 10403029131)) (node (lf 118209782145159) (lf 16443416787) (lf 3359103) (lf 118209782145159)) (node (lf 12416589993) (lf 995415378645057692) (lf 1835104) (lf 12416589993)) (node (lf 7852171315) (lf 8657936465) (lf 7852171315) (lf 7852171315))) (node (node (lf 9731956871) (lf 120410282221707) (lf 3178821) (lf 9731956871)) (node (lf 10537361547) (lf 118761685926038) (lf 1179664) (lf 10537361547)) (node (lf 1053937981860438154) (lf 15101264080) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 101167352135846) (lf 134156727894226) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1204243) (lf 1504253957957533710) (lf 3539287) (lf 1204243)) (node (lf 10403111055) (lf 123709622509721) (lf 136349911810076) (lf 10403111055)) (node (lf 97318524510351) (lf 15504007367) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711622809) (lf 13872528070709319761976) (lf 16711622809) (lf 16711622809)))) (node (node (node (lf 13355835527) (lf 1745097) (lf 3514795) (lf 13355835527)) (node (lf 10268893331) (lf 120410953375891) (lf 3285391) (lf 10268893331)) (node (lf 127005875314855) (lf 120960977551514) (lf 128657222615126) (lf 127005875314855)) (node (lf 63225878470707) (lf 15772442795) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 11476885643) (lf 14564335817) (lf 3408183) (lf 11476885643)) (node (lf 101715094462601) (lf 16443482325) (lf 3473791) (lf 101715094462601)) (node (lf 15637881001) (lf 6376087639) (lf 136355146301546) (lf 15637881001)) (node (lf 16443154611) (lf 1657395038596497456) (lf 16443154611) (lf 16443154611))) (node (node (lf 11745222791) (lf 6241755211) (lf 3162443) (lf 11745222791)) (node (lf 14698111123) (lf 53332287348821) (lf 119856968712216) (lf 14698111123)) (node (lf 7315267629) (lf 194621209395299) (lf 7315267629) (lf 7315267629)) (node (lf 1515577) (lf 133605831098546) (lf 1515577) (lf 1515577))) (node (node (lf 10403094675) (lf 6510223377) (lf 3473755) (lf 10403094675)) (node (lf 1228942) (lf 136904298930389) (lf 102266795671606) (lf 1228942)) (node (lf 11745452175) (lf 1044962122311188646) (lf 11745452175) (lf 11745452175)) (node (lf 172627285393450) (lf 136905574121656) (lf 172627285393450) (lf 172627285393450))))) (node (node (node (node (lf 1204363) (lf 102816283967642) (lf 25636634718) (lf 1204363)) (node (lf 12013756563) (lf 114912656949392) (lf 3490145) (lf 12013756563)) (node (lf 53328528744465) (lf 136904298930329) (lf 1490998) (lf 53328528744465)) (node (lf 3288719377) (lf 136904835915977) (lf 3288719377) (lf 3288719377))) (node (node (lf 40133852274697) (lf 6912925767) (lf 3178789) (lf 40133852274697)) (node (lf 118209782161559) (lf 1089990970819895442) (lf 3424627) (lf 118209782161559)) (node (lf 1035927981128999046) (lf 123709890977997) (lf 128657491050586) (lf 1035927981128999046)) (node (lf 133603213631667) (lf 7315742797) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 918828892453707914) (lf 1663051) (lf 3391803) (lf 918828892453707914)) (node (lf 972878684850667656) (lf 12617996333166656897046) (lf 100065222246416) (lf 972878684850667656)) (node (lf 32438747488267) (lf 106390194929471084095537184) (lf 32438747488267) (lf 32438747488267)) (node (lf 1499191) (lf 1666395641519816754) (lf 1499191) (lf 1499191))) (node (node (lf 114908697059465) (lf 14832771277) (lf 3490127) (lf 114908697059465)) (node (lf 120409073868939) (lf 66526963769369) (lf 1245208) (lf 120409073868939)) (node (lf 1417357) (lf 1892455) (lf 1417357) (lf 1417357)) (node (lf 12416639129) (lf 134706416484532) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 2617368583) (lf 1482909) (lf 3162371) (lf 2617368583)) (node (lf 46731190542357) (lf 63228026216531) (lf 3424615) (lf 46731190542357)) (node (lf 1482925) (lf 12765570287955625001034) (lf 126456320278586) (lf 1482925)) (node (lf 11879702673) (lf 1925227) (lf 11879702673) (lf 11879702673))) (node (node (lf 1812062219) (lf 117661167575174) (lf 3408175) (lf 1812062219)) (node (lf 12282159239) (lf 7852499029) (lf 3539321) (lf 12282159239)) (node (lf 11879653543) (lf 1008927827197329612) (lf 128657893703776) (lf 11879653543)) (node (lf 1089971177462849682) (lf 1925295) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 3154239499) (lf 7181262859) (lf 3522875) (lf 3154239499)) (node (lf 50031738707987) (lf 119311441649815) (lf 126453501706256) (lf 50031738707987)) (node (lf 102816082649227) (lf 123709823844560) (lf 102816082649227) (lf 102816082649227)) (node (lf 101717107957911) (lf 134706483716275) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 936845489248256140) (lf 14832738445) (lf 3424599) (lf 936845489248256140)) (node (lf 121506572230805) (lf 119311441764505) (lf 119857237147676) (lf 121506572230805)) (node (lf 1360113478899417102) (lf 1612345298024710182) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 16711622837) (lf 13872528070710125199448) (lf 16711622837) (lf 16711622837)))) (node (node (node (lf 11208302727) (lf 1507504) (lf 3350935) (lf 11208302727)) (node (lf 47832447000599) (lf 133605092925651) (lf 3391851) (lf 47832447000599)) (node (lf 30239724199943) (lf 121510733439131) (lf 119861129461846) (lf 30239724199943)) (node (lf 1466419) (lf 1630362445917274154) (lf 1466419) (lf 1466419))) (node (node (lf 10403045515) (lf 14027399367) (lf 3522863) (lf 10403045515)) (node (lf 7896026202252887867526) (lf 14832836821) (lf 3383707) (lf 7896026202252887867526)) (node (lf 11879653513) (lf 1008927826794610844) (lf 128658296356966) (lf 11879653513)) (node (lf 7852204085) (lf 8657936433) (lf 7852204085) (lf 7852204085))) (node (node (lf 96216999387271) (lf 129207314768011) (lf 3260741) (lf 96216999387271)) (node (lf 12550643867) (lf 118761685827734) (lf 85772107743256) (lf 12550643867)) (node (lf 1053944578930204810) (lf 1859683) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 101167352135830) (lf 134156727894194) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 3422773267) (lf 1504253957554880526) (lf 3178841) (lf 3422773267)) (node (lf 10335993998) (lf 136903762043081) (lf 1277980) (lf 10335993998)) (node (lf 97318524477583) (lf 15504007335) (lf 97318524477583) (lf 97318524477583)) (node (lf 9150418326558640242840) (lf 136905641107641) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 11208417415) (lf 1745101) (lf 3547567) (lf 11208417415)) (node (lf 10268893319) (lf 133605092909203) (lf 3375473) (lf 10268893319)) (node (lf 127005875364007) (lf 120410617757850) (lf 136353804124246) (lf 127005875364007)) (node (lf 11289920813158069854226) (lf 15772246187) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 13624369291) (lf 15638077641) (lf 3424567) (lf 13624369291)) (node (lf 119309428007049) (lf 14832803989) (lf 3506559) (lf 119309428007049)) (node (lf 1400875) (lf 778331) (lf 1917034) (lf 1400875)) (node (lf 1515701) (lf 1990771) (lf 1515701) (lf 1515701))) (node (node (lf 783705509597364358) (lf 6241787981) (lf 3359055) (lf 783705509597364358)) (node (lf 12550627467) (lf 53332287348809) (lf 123155503644696) (lf 12550627467)) (node (lf 11879686315) (lf 133606435250403) (lf 11879686315) (lf 11879686315)) (node (lf 31339772813337) (lf 2007157) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 12013707411) (lf 663569) (lf 3490139) (lf 12013707411)) (node (lf 10335993998) (lf 123709622493337) (lf 119858981978166) (lf 10335993998)) (node (lf 792729753094504590) (lf 1908841) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 172627285393434) (lf 136905573990584) (lf 172627285393434) (lf 172627285393434))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13e22a2c29b05a1 0x9c22a3c4cd030e 0x8822a4c27b0676 0x12b4218454b847a) (w 0x10b625b842c8a9b 0x108621084b5080d 0x12d22a7c4b70955 0x101c24184b5896e)) (q (w 0x12422a9c34b0aa3 0x15561b784918836 0x101c25ac4b50955 0x10ee2a7843a8aaf) (w 0x127a2a7c2630a95 0x12fc2034559896e 0x101c20f84c08ab7 0x157e05282d68abb))) (q (q (w 0x222b0c14902dd 0x12c421c45638356 0x67e084819f084e 0xfa221cc0b301fd) (w 0x8f416b45658382 0x6e40d64567846e 0xd4c158854e8ad3 0x15ae18e831b06a2)) (q (w 0x3f22b6c30506a9 0x28c07c456f8146 0x13ec02d80088ae3 0x15d624484868ae7) (w 0x7322bbc4a108c9 0x122423341fb83f6 0x10fa2bcc43508cf 0x12dc23c44198832)))) (q (q (q (w 0x113620e844c88f3 0x11fa2bdc4b3088d 0x354004444d889a 0x58c109457d81a6) (w 0x101a2c0c2170aff 0x157422244bb8976 0x106e20d84328abb 0x160e19d83410a31)) (q (w 0x3742c2c0e10011 0x107620e84428b0f 0x11aa237c4ad08dd 0x128425e446b896e) (w 0x5c4219c4070866 0x79c05080c08b13 0x10de20f84368b17 0x120a231c46f08c5))) (q (q (w 0x624088458d88d6 0x115410c458f89f6 0x42420b842a8b23 0x10ae02d80fa882f) (w 0x36c2c9c09d01f1 0x37c06d80088b2b 0x37c02d80fe8b2f 0xdc04380088b33)) (q (w 0x166e07e80f903ae 0x7340ff857b0879 0x167e06e80f88b3b 0x120c25bc4b708bd) (w 0x12cc23d45a184ea 0x14ca2d2c46d0b47 0x11c22d3c409081a 0x153421f45a98922))))) (q (q (q (q (w 0x71409c8110887f 0xc1c0b183ff0802 0x16ae0f3854d842e 0x70c15f80f10125) (w 0x31c1a880f180f6 0x3b404945ad8192 0xaec0e1807d01db 0x2842c585ad01f2)) (q (w 0xe041b6458b83ce 0xafc07780928b5b 0xd6429740ef80fa 0x12fe24484be8b5f) (w 0x802134c2690755 0x43c0fb45b18292 0x12b425345b38216 0x148a224c449094f))) (q (q (w 0x46429245b5867e 0x6fc10945b789fe 0x10fe21f81728b73 0x109c2ddc4b1081d) (w 0x52c2dec1090002 0xcec29745bf8286 0x129625984a48b83 0x24a2e1c14902e5)) (q (w 0x30406382090576 0x171e122802a8b8b 0x103e208840f0001 0x10460e5843b07e9) (w 0x10ba21dc15f02ad 0xcda2e4c4470966 0x43410945cb8566 0xcec29845cd8216)))) (q (q (q (w 0x173e19d85008a63 0x16d22e8c0e30635 0x67410145b58676 0x107e20f844e8ba7) (w 0x1432227c11906dd 0x17560cb819d040e 0x3ea22fc55908bd 0x175e01e85598072)) (q (w 0x12622ecc08501f1 0x6740ff44998942 0x17760a483968bb7 0x7f224bc4b3092d) (w 0xcec29645df883e 0x11a625884688bc3 0x1ca22ec4b108b9 0x7c07e45e3848a))) (q (q (w 0x179e14d831e8bcb 0x882247c4ad091d 0xadc11044ad864e 0x996132831a8bd3) (w 0x8822f5c0dd01fd 0x8822f6c2eb05e2 0x7041f345ef8606 0x12b20e0c3fb0802)) (q (w 0xb941f945f1864a 0x17d60cb82068be7 0xe2a2fbc37f0801 0x17e61fd83ff027a) (w 0x9a22fdc1390801 0x2ac004416982d2 0x17f619f852a84d3 0x6542ffc1bf042d)))))) (q (q (q (q (q (w 0x1b2300c10d021e 0x14c0378193005a 0x42dd84548c07 0x9c01284558432) (w 0x2e405d808f011a 0x6ec0d6408d8202 0xec41d78360811f 0x6640cd85bc8173)) (q (w 0x16ee0e283e88177 0xf5a302c2110221 0x18040dd86078172 0x182e0b182168c13) (w 0x81c306c2130b66 0x14c01c8601035e 0x183e07d800900b6 0x183c0e0823f0441))) (q (q (w 0xd541a88329064e 0x3e405980a3059a 0xa6c14a829d0b0e 0x14c07d42958bfa) (w 0xb4411b8220853b 0x17b4193832506aa 0x183e2fe8295064e 0x98c11e82eb0441)) (q (w 0x183c18c835306a2 0x76a14ac5fd052a 0xbcc300860d0362 0x38c06c829b05ea) (w 0x15416c85fd01f2 0xb5c002805d0036 0xa5405880fd003a 0xd541338350852b)))) (q (q (q (w 0x86c10f83090bfb 0x3ec04080fc8c1f 0x184e14282208c23 0x18561a9854f06a1) (w 0x148230bc1a7040d 0xd4214ac2950682 0x65230cc353047a 0xf7230dc60b0272)) (q (w 0x8e4117461d811e 0xcc410f83328c3f 0xcce140834a8663 0xf52251c4890945) (w 0x4f41ff4621857a 0x99418f462387f6 0x1896141835284cb 0xfce20384b507e5))) (q (q (w 0x12e225ac551068d 0x101c18786278b46 0x92412684548c53 0x93617982d48493) (w 0xc6c18c803f04b1 0xc7c1d08206807f 0xbfc11043a181c6 0xbf42f74305860a)) (q (w 0x1bc009802c8bdf 0x128c243462b80e6 0x128e06c80fa890f 0x722316c27b0691) (w 0x1074239455d8aba 0x101a317c1c9083b 0x119425084bd897a 0x3de02480f688cb))))) (q (q (q (q (w 0x85a250c1510c2d 0x4bc09246178326 0x101c25f84728c63 0x18ce25c8406897f) (w 0x11ca22dc45b0431 0x107c26044738912 0xb4231ac4070406 0x114c22246378462)) (q (w 0x25c0f0855c888b 0xb4401082d488a7 0x18ee22281cc8c73 0x100231bc6390c6d) (w 0xbcc2fc463d83d6 0x1906179834e8c7f 0x7540eb801f0249 0x191611382c48c87))) (q (q (w 0xb1a1b4c38106d1 0x752242c48508de 0x68c1eb464783ca 0x12cc319464987ca) (w 0x192e1008447888e 0xd52326c5510689 0xc9c18c464f85b6 0x4cc1c5465184a6)) (q (w 0xd12329c4010267 0x8622c6c2c90b1a 0x6f41f4445988b2 0xfd232ac3d507ba) (w 0xc041ff45578aae 0x11fe244847e8603 0x18da244c0e7063d 0x21c07c465785d6)))) (q (q (q (w 0x111e22381fe8cb3 0xc422a8c5510691 0xd52313c4070c4e 0x9c232dc353056e) (w 0x89c2a4465d844e 0xc4406580f88cbf 0x101c25c84b308f6 0x3e401b80fc88f7)) (q (w 0x12e62fe82208967 0x16ea330c1e907fd 0x10341994663857a 0xce619c858c8667) (w 0x2209c4130001 0x109c0844001882a 0x4262148108882b 0x101a10cc4570431))) (q (q (w 0x12c424544078982 0x86624e8218884f 0x1162209c4810825 0x114400044298902) (w 0x11460e286088003 0x118222bc24b0cb9 0x3340ff44598b46 0x12060e7856888c3)) (q (w 0x2da245c24b0c51 0x127607d80f90032 0x12c6103816102a9 0x9da260c0070112) (w 0xacc310458d88c6 0xf5c15a83dc8c13 0x16962d28314856b 0x35407d803301e5))))))) (q (q (q (q (q (q (w 0x18a604282a28c43 0x3cc03d81c30121 0x1194139407b81f2 0x1976196862488cb) (w 0x162a332c03902a9 0x3f4259805f0026 0x2cc16b46678142 0x19ae00280e88cd3)) (q (w 0x19b60d480a903ad 0x190414d82630631 0x8b416c4263864e 0x8a411282488c83) (w 0x19c61ef83c48cdf 0x19a2249c4290925 0xa1c1a746698446 0x19ce02a80fc869f))) (q (q (w 0x91c33ac0e30639 0x85c0c083bc8cef 0x6521f6c1dd07da 0xfd233cc21702c6) (w 0xfbc24f84ab07da 0x25407c43ed8956 0x19ee1ef83fe87df 0xb6233ec209035d)) (q (w 0xa24168467f803a 0x193613d864c8d03 0x3da341c0a305a9 0x88c34040f78196) (w 0xc3e2a4830f0d03 0xb5c1688085054d 0x32c14483108a93 0x157e116855e8d0b)))) (q (q (q (w 0x97e12f825d04e1 0x9c4018800d0001 0x1e4149400d84ea 0x44203cc3c7078a) (w 0xc41284293841e 0x1902018c27504e2 0x9741c940b5816a 0x105c24a425184c2)) (q (w 0xe4e11582d084c3 0xb5a1e3c485068d 0x19f41034417845a 0xc7404482a4890b) (w 0xc9c1298651092b 0x21c0eb4641843e 0x130604584c08d0f 0x3c606380f10191))) (q (q (w 0x152610e82370a91 0xc72114c2290491 0x69c0ea468984b2 0x1a3605884168d17) (w 0x1642347c27b0aa1 0xe12018c03108ba 0x36407c445d8926 0x1a4602480fa8927)) (q (w 0x76c0ec81b90361 0x1a5605781210d27 0x1a5e17b82ed0441 0x152a34cc1f5042d) (w 0xc622a5c2b704ce 0x7440914495892a 0xb5c1be801f0262 0x70611f81c083a3))))) (q (q (q (q (w 0x129c1e2469b843a 0x7141f3469d8976 0x1a860f984008d3f 0x1912351c2470745) (w 0x12fe25f8645851e 0xc3e25b8479061d 0x190a352c1e90801 0x8dc1aa46a7834e)) (q (w 0x105621384148d53 0xf141e581b507c1 0xf8611f83fa878b 0x2b614f80ad05a9) (w 0xc7a213c3e307a9 0xf6a355c2a101ca 0xa7c16a41cf839e 0x1abe170834a8d5b))) (q (q (w 0xa9a358c0650055 0x4bc09146b38562 0xccc24383bc8247 0xa3c16343338502) (w 0xb1614782c4890f 0x80235ac0a901f1 0xc9c24a444d889a 0x126a35bc5ef05e6)) (q (w 0xaf434f449b88ce 0xae41f3469f87fe 0xff235dc3fd0d73 0x2a40d846bd838a) (w 0xd1235fc1d503b2 0x5ac02f45a18b42 0x1b0e12583128d83 0x67a0a8c151040d)))) (q (q (q (w 0xcac110407780ee 0x38c18f419f865a 0x6c0bb81228d8b 0x5de15b84ac8247) (w 0xe62256c2b10c51 0x163432246298496 0x1694322458d844e 0x7c410b45a5851e)) (q (w 0xa4a363c1930c8b 0xf941eb46c98422 0x7416b41a5834a 0x59c02246cb81fa) (w 0x61c0b7404581e6 0x16c606685b08d9b 0x7b4367c1f10221 0x1b4e1d283ba8da3))) (q (q (w 0xb5a2f5c0ab0bd5 0x2c400446d58d66 0x1b6604180088daf 0x3f407d80b10b09) (w 0x17ae2c185b50bd6 0x242cfc0ab0b3d 0x16d42f5805b00ba 0x8e411846db8b06)) (q (w 0x1b7e16c82d50dbb 0xf72370c29b07b9 0x1b8e14d83d5037a 0xa6c37181ad07b9) (w 0x1b8e0a78484835b 0x9a2372c5870b69 0x2c407e46e78162 0x1bae0ed85ce8dd3)))))) (q (q (q (q (q (w 0x5c408c83ad0a59 0x10b636d84f9085a 0xd8c1d1827f0da5 0x10b424f8405075a) (w 0x7f2202c5830bce 0x17040a4816f0b92 0x175436d84f9080a 0x10162c185e70a62)) (q (w 0x14c216c6db0a8d 0x2ac2f580b10012 0x1434202858301f2 0x14c26685e7090a) (w 0x2ac004803b0072 0x3e405985cf0162 0x16d42f580490b06 0x1b9402a842c880b))) (q (q (w 0x1baa216c5eb080a 0x15ec10185d3032e 0x524216816f085e 0x32c02486db09f2) (w 0x14c400d80e30a1a 0x1b9400e82d90536 0x16d42f5840501ea 0x4640b842038b06)) (q (w 0x13e41d685e10a8e 0x7fc225841b0db6 0x14bc34985cf033a 0xb6414d85310406) (w 0x143402a801b003a 0x38c06e86e501ea 0x17ac02484050196 0x3e2101c5b50b06)))) (q (q (q (w 0xcec10144058156 0x10b611582208407 0x43409881b103ad 0x1322225c693024a) (w 0x6741e444f9830e 0x4fe09f85f48793 0x1b72298c04d02e1 0x160e16c82d5003a)) (q (w 0x94c18e826d0745 0x112c00d869284db 0x16d6152831e8897 0x170606e808501fd) (w 0x2bc2e4c0a90011 0x4fe09f81c88b9f 0x122415282b30639 0xc00380b68ba7))) (q (q (w 0x3fe2e780fe8bab 0x7640ea80af0db1 0x178608c852c8b9f 0x4922f5c10b0425) (w 0x75c0ea80af0b9a 0x1a4e04f80088b9b 0x89c13a46d3813a 0x1b7613f83bc8db7)) (q (w 0x1622219c43302e5 0x178428045898232 0x1b9613f84cc8bc3 0xe2c09c83f9042d) (w 0x7cc08846eb8486 0x15a40dc820b0ddb 0xf5404586eb07fa 0x15a2375c3ad07ae))))) (q (q (q (q (w 0xffc0dc81110416 0xf5c1ea808b0c46 0x9ec13941b98dd6 0x177e2ef84068c47) (w 0x3f2375c0e3040d 0x1bc604f86ef80ba 0x49a379c0dd0b25 0xa9a093c17f0762)) (q (w 0x2237ac3170566 0x21c0ed46f780ba 0x1bee15982a28df3 0x96618f826504b1) (w 0x4c609a813102fd 0x143209ac32309ed 0x2d42c146fd8b2e 0x1c0614d80e88dff))) (q (q (w 0x1c0e29482e709b9 0x1c16286832309d5 0x9c22f2c5e5024d 0x34c20242718496) (w 0x4c401e81568e0f 0x4c4093403d81f6 0x55e06d8404824f 0x22202c1ef0dd9)) (q (w 0x1bfa376c05300aa 0x38c004801d0daa 0x4d4295470981be 0xd442fe8334826b) (w 0x1c413580468e17 0xeac1d1470d80d6 0x9b601d803904da 0x9621d5c1370181)))) (q (q (q (w 0xcd22ecc0070bb2 0x14d2387c21b043a 0x1c3c30c4711826a 0x1c560f982168e27) (w 0x5fa327c2790c9d 0xa0c309405780ae 0x4ce12181328c27 0x194a38bc3fd07fe)) (q (w 0x1c5c1f382b9043a 0xcfc125846487cf 0x18cc2d186c288cb 0x4f4121838c8ca7) (w 0x5241ca413d87f2 0xfe62bc8170871b 0x88238cc49f0db9 0x7a40ea471b870e))) (q (q (w 0xd642aa84bc8e3b 0x144c17284d88aab 0xb8417284de8e3f 0x139417185328e43) (w 0xb9c26d44e58e42 0x79410b44db8a32 0x1ad2391c18d0e43 0x6c237cc0a90df2)) (q (w 0x6f60de83d10116 0x147a1b6c22706d9 0x14fa26dc4e509b6 0x22416a44e58496) (w 0xb4411d86368a3f 0x1c96120802a8477 0x1c9e16d840109b5 0x1ca6190831b0e21)))))))) (q (q (q (q (q (q (q (w 0x15aa112c22508b9 0x17b41aa472b8652 0x1cbe30981948e5b 0x80a0bbc2f102ed) (w 0xb342564203852a 0x12b604486f4852b 0x19ca243c33d090d 0xcfc22b46f5813e)) (q (w 0x152611e854888af 0x1a52316c40d0c59 0xcfc25f4695800a 0x1bfe00c86fe897f) (w 0x8922ecc0dd0bb1 0xc3014225844e 0x1936206864c8c07 0x9b22d2c33f0b49))) (q (q (w 0xbf435b426d806e 0xfb620483ec8d6f 0x188a162c33d0589 0xcec316433d8676) (w 0x18b600386e28c47 0x122a19dc33b0c99 0xd042c6448b867e 0xad41f483d68b1b)) (q (w 0x19fe00c867e8c9b 0x1af20bfc5e502fd 0xc8418d45e583de 0x1cc61ac836a8dc7) (w 0x1352335c0030cd5 0x6ec0eb473384fa 0x7940f181108e6b 0x6c400281248e6f)))) (q (q (q (w 0x1ce6113853a8363 0x1ad239dc01903b1 0x47c38b473d81a6 0x1cfe04483dc823f) (w 0x1d0629d83810a85 0x2a605486870d69 0x16c343c0d501f5 0x1d1602c80fc8e87)) (q (w 0xd3a2d6c2270b59 0xd3e10e821f0566 0x1823a3c0a101f1 0xe12012c0250096) (w 0xddc1eb404b84c2 0xe1609786be84c3 0x14f23a4c0350c05 0x3ea3a5c5370702))) (q (q (w 0x1d3e02d874d81c2 0x1d46326811d06c1 0x1a2a3a9c32d0bd9 0xf523aac6a7025e) (w 0x95c24447578536 0x1a2c00f81d68913 0x8e42f44759834e 0x121a2f4c2d505b2)) (q (w 0x6c39d475b85ca 0x8fc11e84008037 0x1b8e14486e2847f 0x1002352c6bb0d49) (w 0x7cc1c483fd0d72 0xd4409b80f08d73 0x25c20846bb842e 0x722208c1e105ca))))) (q (q (q (q (w 0x2bc004473b833a 0x1d7e21b85608ebb 0x1d8608281030985 0x9ca138c33f04e1) (w 0x14e22bcc16f0af2 0xc6a3b1c5050232 0x17a614d82650bd2 0x1d9611b823d0a89)) (q (w 0x3e22b2c2b90ac9 0x66c0e647678032 0x4ac0db81088337 0x6de1c486a08257) (w 0xaa1e4c28f0791 0x14da033c24100ce 0x113418945378232 0x164e0698592889b))) (q (q (w 0xdae1c0811906d5 0xa72350c05901f5 0xa841ec476981aa 0x1dae18383fe8543) (w 0x184a3b6c27b0aa5 0xd543b7c3510656 0xa8a3b8c65d060a 0x1b3a15ac3dd056a)) (q (w 0x1b3e10782170422 0x1dce1f281ef07fd 0x2da3bac61306a9 0x5c2e3477780ba) (w 0x6fc0e180c50182 0xd4c17f8612802f 0x67422345c786a2 0x45c08a80ba8ef3)))) (q (q (q (w 0x177a3bdc141028e 0x17bc1aa45df8292 0xd5419685ee8efb 0x80c210477f86a6) (w 0x1e0e10184068f03 0x106c3c2c2030979 0x1e2620486328f0f 0xdf23c5c1f50ed5)) (q (w 0x7f21b2c3ad06ca 0x68c321478d8292 0x1e4602682728f1f 0x7560dd81bf03a9) (w 0x1dba2eec24b0bb9 0x1e4e32e877f0bde 0xd4c14185ef06a1 0x15b6142856c8f2b))) (q (q (w 0x6ec086801703a5 0x74e0f286c8802f 0x6e2227c227089d 0x1aba3cbc3d107a6) (w 0x1002357c5430e66 0xfe436d479983ba 0x11241e443f98232 0x47435f44498bb6)) (q (w 0x10fe21f81cc8f37 0xdb23cec22706d1 0x152c079436d8232 0x1e860e283fe8f3f) (w 0xf2e0ce828f0795 0x11523d1c3e507f9 0x57c08844558516 0x1e9608c873082bf)))))) (q (q (q (q (q (w 0x14a23d3c38106d9 0x144c29e84f50b62 0x1ea639985528b63 0x1eae086810f0329) (w 0x130a3d6c2e70a25 0xd2413e84d305ce 0x41c26247af868e 0x150a26bc76109ae)) (q (w 0x1362173c4e705ce 0x1ccc1a547618f5a 0x139c17185208f5b 0x1eb617387ac8f63) (w 0x1a923d9c1930e29 0x43409781390d16 0xb8c27047b583ca 0x1ee602684ca8f6f))) (q (q (w 0x132c3dc818702e1 0x1ef63da87148f77 0x13543dfc10709cd 0x1f0e0ea86be8f83) (w 0x76416c80230dbd 0xdee1bd82d88047 0x191a3e2c2b907b5 0x14fa3a8c10d0ea2)) (q (w 0x1e6a3e3c5150292 0x8e4185479b821a 0x155a11cc2d505b2 0x1c14285430b8702) (w 0x84167861e8e0b 0xa040c383bc8043 0x1e3c10942cf8702 0x187e10b860b0326)))) (q (q (q (w 0x6c632181b10d7d 0xcca3c7c1a30221 0x8240884333830e 0x1a2c08e87c98416) (w 0x8241bb864c8f97 0x4421bbc1a70d16 0x1d443e4468b8416 0x14823e6c1a7075a)) (q (w 0x1abe21084830d5e 0x3fa3e7c2e10a41 0x494001801b01d2 0x2cc01181d90536) (w 0xc07440238cda 0x135c17387a881ff 0x13543df876c8fa3 0x1f4a3eac4db0fa7))) (q (q (w 0x4bc0ec80b30e4e 0x19e410b81390686 0x135c3b647d382d6 0x136417185088faf) (w 0x68c2f580228fb3 0x175c0a940238b9a 0x175e35e86a482a7 0x22199c33309a9)) (q (w 0x3f406a801b8036 0x1d0419945eb81f2 0x19b43ae85ea8667 0xcea35ec7690bd7) (w 0x136c1a1875d8e22 0x1d323eec3430fb7 0x4842e7474d80a6 0x2bc33947df8012))))) (q (q (q (q (w 0x1f863b48008815f 0x1f4c3f1c0af0e7a 0x17341b983fc8fcb 0x84c0dd81d5038a) (w 0x13da2e6c2170322 0x136c27384b50206 0x243a683430e22 0x64410987350166)) (q (w 0x173405480af042e 0x17360b587d30fca 0x1cd637680b301f9 0x3e407e80370035) (w 0x15fa3e9c73d0142 0x2843e98217002e 0x5c37a859a802f 0x1f5200bc5cd0142))) (q (q (w 0x5c0f481e70686 0x166e0e980168aff 0xb6411c83790f89 0x173607085e88473) (w 0x1f161a184db0665 0xf4c1be47d389ae 0x1f9601b805e8fab 0x1f9400287010169)) (q (w 0x2cc07c80fd006e 0x2d62cd816b0afe 0x1f9e00281250df1 0x3e407e803701d1) (w 0x1fae14d867e8fd3 0x3f401b80e90012 0x1f9c3e980b301f2 0x79c0b5859b016a)))) (q (q (q (w 0x2d600b81e503d2 0x242cdc0dd0d69 0x1fb605787d38e9a 0x79c05a87e30fba) (w 0xb23eec01703d2 0xb6035806f0482 0xa7c05682390df1 0x1f7405987350352)) (q (w 0x5c0f481e70686 0x644088406f816a 0x14c07d8035005a 0x1bc3f382398012) (w 0x78c0b580b5015e 0x1be00b81e503ce 0x2cc07c87e501f9 0x136c30287d6816b))) (q (q (w 0xd0c0b58695016a 0x7940f481e703c6 0x1aba3ebc06f002e 0x112c07e46af89ae) (w 0x15fc3eec0b30fce 0x5c0f2816b0fae 0x3743ae406f80de 0x78c0f286050d6a)) (q (w 0x7a40f3834309b6 0x1bc0578239002e 0x5c0f381e303ca 0xb6c13d85a08473) (w 0x22416c82d50446 0x3f42cf80490e22 0x8e4059873501f2 0x78c0f2806f0c0a))))))) (q (q (q (q (q (q (w 0x19a00bc343002e 0xd0436d40678026 0x8e608686b880df 0xb3a1a0c1f10d75) (w 0xac41a742cf8812 0x15fe0f486a4869f 0x1b0a01ec10b0079 0x8f434d433f867e)) (q (w 0x168601d85d2847b 0x55c07c870901f9 0xacc10f86888ba7 0x1ea2152c259054a) (w 0xd0c07c80a109b6 0x1a263ef87c48687 0x22199c7df0665 0xccc16d80c70026))) (q (q (w 0x36c34480a101fa 0x31e00b834301be 0x37c00480130b89 0x2842ca80f901fa) (w 0x5c10680c709ae 0x175c30d8216818f 0x1722063c16b018e 0x2bc07d80f900a6)) (q (w 0x442199c0af0b2e 0x31a1a1c2090f6a 0x22063c0170666 0x3e435a80190b42) (w 0x1d422e2c0e301f6 0x2435380df0942 0x19b43ac81a70f9a 0x1f2c3aa82168943)))) (q (q (q (w 0x31e00b816b018e 0x79c0f4820d0d5d 0x5a063c017018e 0x1cda063c0c70666) (w 0x7436a45c98416 0x174c00b45d78cfe 0x75a2e9c0c70166 0x2cc2e981a70b92)) (q (w 0xe1200bc017018e 0x1a442b040c78f56 0x5ac1d943858196 0x186e0c385608ba7) (w 0x2a2336c1930e41 0x3f43ee844b03ca 0x2a400d444b8166 0x2cc07c80fd006e))) (q (q (w 0x168600385a08037 0x117e36e845f00dd 0x1342344c57700dd 0x1f7a34dc149030e) (w 0x1e6c33c40a98152 0x1a9e00b85348d4b 0xc261aa865b0611 0x834389865b850e)) (q (w 0x5ac333860f0b8a 0x183c32d45c58d4e 0x85c06386788cb7 0x155a063c16b0b8a) (w 0x1484273874105ca 0x142235ac5430d5f 0x199c35a46b98e3e 0x31c0ee816b0d4e))))) (q (q (q (q (w 0x87401d85b4818f 0x199c07d865b00be 0x5ac34a859b0b0a 0x196c30287128b37) (w 0x78c0f286670b36 0x1714063816b0d4a 0xcce19980c78d4e 0x162c07e8065042d)) (q (w 0x13da032c0a103ce 0x7540d840a1819a 0x19b4057816b024a 0x2a2092c0c70666) (w 0x192a0d8c2130ed2 0x32c1d685150f8e 0x1c4c184806901f6 0xccc09281b1041e))) (q (q (w 0x85c0b180c700ca 0x31c05787d30d4e 0x9d4114827280d3 0x12f42ab85770706) (w 0x150c273852b05ca 0x2403a82210552 0x18ac024805304f2 0x8440b38713005a)) (q (w 0x85430780af0222 0x1a40ee81e30a42 0x1a9c06380650cda 0x155a032c0c70fda) (w 0xc141aa40698e82 0x31e0b18342815f 0x49608681390afd 0x7520d8c6c90425)))) (q (q (q (w 0x190c0e283fd06e6 0x58c06381b10376 0x5ac0f48217024a 0x89c292406580ca) (w 0x1ba0d8c2c9090e 0xddc3aa422984fe 0x14542ef853e8667 0xccc0978647032e)) (q (w 0xd0e0b58065042a 0x7140ea82610c85 0x8540b181110346 0x9861a1816b00ca) (w 0x14ec026827f08bd 0x19b429084d50e82 0xd0e0c08261075a 0xd0c33c86bd0c3d))) (q (q (w 0x8541998261075a 0x1452130c06502d6 0xcce13082170b92 0x8021a1c7ed0b61) (w 0x106c29f87c7070a 0xccc319857b097a 0xdde13082170b92 0x44426982110685)) (q (w 0x1da1a1c5c903ca 0x17cc2ef8201036a 0x148429f87c709ce 0x61c0c281830686) (w 0x7742ff83bf038e 0x15ec21084ab03ce 0x19410b85c90c66 0x196130833306ee)))))) (q (q (q (q (q (w 0x1de1aa85e30c55 0x85c0f381dd0d5d 0xeb413081838a86 0xb84286406580ca) (w 0x1c6426a41858a12 0x6040c783810842 0xec429d806509f6 0x6d62a1806509f6)) (q (w 0x71e1aa87250191 0x13ec1d881b50305 0x1724250406580ca 0x6d6104864c8307) (w 0x192130c7cf0a69 0xd3c15343338036 0x55c376858301c6 0x2cc29a80fd01f2))) (q (q (w 0x13ec00b834380ca 0xdde0c384ce869f 0xd0a0c1c183069d 0x3e439a80d70fa2) (w 0xd0e03280b302ae 0xd841a181a70369 0x1f220c1c183075e 0x29c0ec8217025e)) (q (w 0x29e032818303ce 0x14fc1ac866906d1 0x12ec24780650a82 0xccc0ee806905b6) (w 0xb520c1c5430a76 0x84419a8297039e 0xf7c3ab85fd06a2 0xb6c17383f10a6a)))) (q (q (q (w 0x444210830b0956 0x60c1b080650702 0x7940f381e303ba 0x60e2a1853b0666) (w 0x84c0dd83af0c85 0x85c3e18163025e 0x84a0d3c0a70306 0xebc30f860b0c02)) (q (w 0x69c1d78022836b 0x8e0c180a700ca 0x29c03283af0fb9 0x69e01181e50306) (w 0xd520e7c2970c6d 0x78e17887130eca 0xa6c32885ed0c6d 0xb6c0e7870a83cf))) (q (q (w 0x14d40f181e70616 0xebc27d80170a76 0x19401181dd034e 0x74c00d40238306) (w 0x8e0328023034f 0x60c03283af0895 0x1f9c3f441cf814e 0x78c0f281e70166)) (q (w 0x5c2998065036a 0x60c0e783af09f6 0x1940d38023014e 0x29e14d83188047) (w 0x1f9437f86b3082d 0x3e407e873501c6 0x19401180b302ae 0x1be4044837a8307))))) (q (q (q (q (w 0x2cc07c80b50e6a 0x60c03280230d2a 0x14380867e816b 0x15941ed4183806e) (w 0x2b40d482d906f2 0x60c004829f0df2 0x2cc07c80fd006e 0x19405a87cd0036)) (q (w 0x2b601183b10046 0x8b409e87d503b5 0x2433f84170242 0x1cf407c80d501fa) (w 0x88200dc0b30036 0x6c05a41218726 0xec4056802300ca 0x182432a401b8046))) (q (q (w 0x1961ac879c8047 0x1ba056c1850a25 0x37c21540b584f6 0xa2419083c6827b) (w 0x220c1c31f063a 0x21c39f418581be 0x6a604486de834f 0x11520dac2b70c6d)) (q (w 0x142eb41cf8522 0xbac14a865483a7 0xf8c31f41db85e6 0x95612a831883cb) (w 0xfa148c23d050d 0x2c4339425584aa 0xcce051874485cf 0xd0e10f8299007d)))) (q (q (q (w 0x11a1a7c0ab0d59 0x1b6036807102ca 0x3f2038c42d0a89 0x16e20b2c611016e) (w 0x3f21b4c2170b66 0xcfc2954379813e 0x284295437b8a7e 0x7400c82d68143)) (q (w 0x10e416b8231003b 0x33422643838166 0xe4e0a4824b0406 0xcbe10d821d065d) (w 0x3f406a801d00bd 0x13521e3c0a301f2 0xf6e10187330f22 0xfc610181190865))) (q (q (w 0x105e10186530a5d 0x1c3c1c180ff0461 0x8c207fc0b305ae 0xa141aa42318d96) (w 0xcb438d83fa8707 0xf843bf441b8656 0x1aa40cf43e18c7e 0x3fe05980ff05ae)) (q (w 0xb5a210c0830901 0x54a118c0b30462 0xf340e8415382c2 0xd541c3822b047e) (w 0xcb40cf841b0242 0xdc41ea41d18656 0x17ec38a422b87f6 0xec40e8437183e6))))))))) (q (q (q (q (q (q (q (q (w 0xaf411582d083a3 0xeb429f43d58566 0x80c187441b8916 0xd5c30484b8861f) (w 0x92c23e84990732 0x28429f837b0f8e 0x14ac190870f075a 0x10b60fc83b109f6)) (q (w 0x150c14484090835 0xcac19681d10242 0x4862958321085a 0x10ac26a83c70f7d) (w 0x1a3400480d50ed2 0xc3c2418623069e 0x14d41d6853f0496 0x14ac19081210662))) (q (q (w 0x74615984b88243 0xcb6387830f8c6e 0xf841e3c4090a85 0xe8c0c383cd0b12) (w 0x13ec1d980490076 0x35421586870072 0x2c40b485070012 0x13542b3853b01fe)) (q (w 0xb4414f832b0c26 0x80c0cf8355046e 0x3fe09081f9065a 0x2541f8811903f5) (w 0x3e4024801d0ae6 0x111418880cb01f6 0x141c31984070b46 0x80c29d83210462)))) (q (q (q (w 0x18dc2068289053e 0x48407f832f0a6a 0x80c2a840ff8a56 0x5a60c687148243) (w 0xc4400482890cfd 0xc8419d42318406 0x1a1407c431185b6 0xcbe3d98604865b)) (q (w 0x168c3c443a3841e 0x80c050854306f6 0xc2c0f08506879b 0xeb429d84090036) (w 0x1d4c2a184e7079a 0xb6c19082f305ea 0x14d21e6c20301fe 0x3fe07f83cd0622))) (q (q (w 0x80c29187030969 0xf36024856e8623 0xd1e101840d068d 0x3f42d180cb0461) (w 0x76c319859901f2 0x80c32a829f0e16 0xf8615986568463 0x11ea20dc0ff0a29)) (q (w 0xdd4011442d8406 0xa54216402385a2 0x25409f442d8512 0x92c1cc81e10196) (w 0x139c283837b05b2 0xd5c1ba85430a7e 0x1c2c17a842d0caa 0x18cc24b85a30642))))) (q (q (q (q (w 0xcc43e68407088a 0xbac011413f8406 0xf1c198813f0566 0xf8411883b28047) (w 0xc841e3802306c2 0x14ac198841b0e1e 0xc2c0f084d88047 0x80c2fe82db05ea)) (q (w 0x6c289850f09fa 0x138209fc203078e 0x17d2118c1e106d6 0x25405881cd0b2e) (w 0xdac19682d886d7 0xd5c1ce836f0446 0x76c196436b8406 0x14e20edc2030caa))) (q (q (w 0xcb6282876306d6 0x14ec28382310615 0x123c0ed8357065a 0x101c25d85a3088a) (w 0xebc27d83210c66 0xbd416d83c70036 0x4fc38582030662 0xeb41f0833501fe)) (q (w 0x4fe38783310046 0x180c04a86730011 0x10dc22287bb0396 0x13740f083f5095e) (w 0x55c38582db05ea 0x13ec29281190702 0x142c29484ff075e 0x6c133826f027e)))) (q (q (q (w 0xeb41f083c7066a 0xcc438780ff0046 0xf540f240238406 0xbcc387870b05e6) (w 0x12c2011c3310046 0x83428a413f8ac6 0x22011c02301fe 0xacc0da40ff829e)) (q (w 0x6d62068534829f 0x12ea0edc2bd0bf1 0x80c34741e58406 0xaf63c084828463) (w 0xd2a196c2030c4d 0x80c18943318406 0xd2610183488627 0xb221a2c2030689))) (q (q (w 0x80c16542c98406 0xb1e10182c68597 0x9ca18ac2030629 0x80c13a42738406) (w 0x9de101827684eb 0x15721a5c2030969 0x80c229436b8406 0xdd610183f286df)) (q (w 0x156a1cec2030c65 0x80c00643d58406 0xf861018634801b 0xc212fc20304bd) (w 0x80c2a940318406 0xfd6101855487e7 0x15e2203c2030d39 0x80c223441b8406)))))) (q (q (q (q (q (w 0x10ce10185de885b 0xfe221cc2030b11 0x80c32543f98406 0x112e10187ae888f) (w 0x5a226c2030ef1 0x80c03440178406 0xc2e101830a80d3 0x1eb20d8c2030361)) (q (w 0x80c2ab44538406 0x6e101801a88ab 0x60a22fc2030ed9 0x11cc16441838406) (w 0x11ee31782c68407 0xcc20e9c01903a5 0x4b4025447d84f6 0xb8415e83448097))) (q (q (w 0x1dec0b842bd8816 0x1e0c2168447086e 0xd4407780c28817 0x3be06f81508187) (w 0xcb20a8c45904e5 0x56c100432d851e 0x11660ce847a82b7 0x3de2c680f70b49)) (q (w 0xb2a017c02f081d 0x11cc165440f851e 0x12062bb878488f7 0x24a031c0630f3d) (w 0x7bc3d142bf857e 0x126624c878483df 0xd22045c08b035d 0x186411042818502)))) (q (q (q (w 0xdd21a1c6250686 0x22415144a183c2 0xd42151c2b3062e 0x1a6c27c42b38be2) (w 0x116a18bc17102e6 0x115a22dc2dd05be 0x80c1ea44578902 0x9ac0794203844e)) (q (w 0x12ae02e86e881e7 0xe6207bc24b01ed 0x1e1c0b844998932 0x12d633e80ee895f) (w 0xf8225cc63b0f05 0x78426943e1833a 0x31c10b44bb8986 0x107439d40c783d2))) (q (q (w 0x130412c441d8592 0x14d2072c00701ca 0x1bcc273433d867a 0x12f629a84f70206) (w 0x141618e85cb063d 0x130a284c5af0a59 0x1b8c163454585c6 0x15460f2846f0696)) (q (w 0xb2207c227081d 0x684345402d8082 0x9ec37240418f7a 0xb6001802c8343) (w 0x13c22a9c18f042d 0x1434291852f0726 0x9fc13a43938e22 0x155604b82c889e3))))) (q (q (q (q (w 0x64c0c8878f0f85 0x155e38e81e9042e 0x1dcc0f781330e39 0x10438e41338346) (w 0x1bd43a680088083 0x103414041a38de6 0x11f6206847c8503 0x155a016c10b0059)) (q (w 0x8740a74557818e 0x1e00384b4829f 0x18f2034c40900d1 0x7ac0ec837d0042) (w 0xf1a010c389023a 0x1024185411d880a 0x39e07385a083d7 0x1a2185c40d08bd))) (q (q (w 0x8b4004406987d6 0x17342f482d901ba 0x38c2b543898536 0x5460a883128813) (w 0x1c5a00dc3c70035 0x7540e285e506e6 0x7a407580c70b02 0x83c27b43138036)) (q (w 0x85c305812f0222 0xdce189801b03d2 0x1ce411484630591 0x1354290853b009a) (w 0xbcc1e78021081b 0xdc41fe84fb05b6 0x25438e81390e46 0x1afc2ab821703b2)))) (q (q (q (w 0x6d418984f7041e 0x6c0f483730082 0x10630581108043 0xc4c27b820f0042) (w 0x1d22010c01b03d2 0x12407d80a90e5e 0x19e417e82430b56 0x17940ea8717023e)) (q (w 0x58c08881c50cc2 0x12bc00d81e9042e 0x44c0e2811f09f6 0x6040b1811103aa) (w 0x8400d81e9042e 0x7a431085ea8153 0xc0c2c0819f0036 0xbf408680830122))) (q (q (w 0x764092871d0b56 0xdc40f48217025e 0x24600d80c70152 0x2a626685470a61) (w 0x24427d80170a69 0x7a42e7411f8042 0x4cc02041258036 0x49408d801b03d2)) (q (w 0xf9a020c11f0762 0x7a438b8041038a 0x47c092801b0762 0x1b7c0de87168083) (w 0x7a405981d703b2 0x2ce02080030036 0x14b428c87270405 0x19e404a80170272))))))) (q (q (q (q (q (q (w 0x10ac3a380f909f6 0x6c0f480d5042e 0x2cc02080910042 0x863d883f2802f) (w 0x24600181790c61 0x155c0ea80170425 0x31c10b81630122 0x5e020801b03d2)) (q (w 0x5e00b83b1023d 0xf6200dc73307e5 0x1ec419840418842 0xf8c11540918582) (w 0x31e272852a8167 0xc2c299411b867a 0x49615c83e8823f 0xa82097c49b04e5))) (q (q (w 0x16a416541338356 0x6f62f7840082f3 0x3f20eac2b703b5 0x6e20ebc09f0026) (w 0x220ecc3e50c92 0x95c16a831b0102 0x29e053829b0c72 0xc20edc3e30441)) (q (w 0x17b43b7403184ba 0xfe20f4c65d0e5a 0x9ca115c04d030e 0x90406442438496) (w 0x95e0a484468193 0x149c28b80650a49 0x179c011425d8a52 0x51c02783f08543)))) (q (q (q (w 0x66e04c819a809f 0xade14b82ef05a9 0xae628883590a1d 0x17c2177c19f06a5) (w 0x1dec22343138ada 0x1d9c2514331885a 0x11cc163433d81b2 0xace2b682b286e7)) (q (w 0x90a1e7c28f08b1 0xd521f2c27f009a 0x1041ff43e785e6 0x10614b83e305aa) (w 0x161214bc04d09a1 0xe2413280b10156 0x14c01643e98536 0x88405982d0805b))) (q (q (w 0x1edc29640538d2e 0x3ec21586f68167 0x137c208853285a3 0x1c1c00443f98a02) (w 0x1006173876907fb 0x72a1a0c3070681 0x104610b81dd0662 0x1e0c222840b0302)) (q (w 0x1e0c22284108817 0x11660f081ca8823 0x13ea22fc2e50aa9 0x1204138449b8762) (w 0x8c3b285f0895f 0x99e1338290896b 0x8aa148c6e10a81 0x1404266852d0342))))) (q (q (q (q (w 0x14b41c083f889a3 0xfe62d385330bc2 0x3ec2ea801900bd 0xf1a272c01701f2) (w 0x32c0a8451985e6 0x92c026827f09ca 0x64c26a85f10a56 0x5ac10b860b0222)) (q (w 0xc0c18383210a7e 0x4720a8c519078e 0x8240a8824b8416 0x149604b84e682a3) (w 0x5c290840d0a0e 0x9cc33b852a881b 0xb1a298c4b70486 0xe44146827308c6))) (q (q (w 0x4242df83b90852 0x23401381df0096 0x109424f802500c2 0x40412d85310846) (w 0x6f404b804d04fe 0x5c28384e709aa 0xd9c1f5814b0286 0x4a409c8193081a)) (q (w 0x148416d811109ee 0x82429f83070302 0x85c305851902a2 0x961e3824b041a) (w 0xf1c10483710d15 0x12e00b8506804f 0x6d43e38025004d 0x108432c8568804b)))) (q (q (q (w 0x3cc1104027802e 0x1863bf823f033e 0x1dd4309830700ed 0x4441058026811b) (w 0xf1c0dd8715042e 0x18410f81bc81e7 0x23c2c0808700fe 0x1392030c1bb002e)) (q (w 0x5ac1b882f3060e 0x4e40308205078e 0x58c1e381110326 0x6d40dd80f3042a) (w 0x1fe1ee854080c3 0x3ea084c12f072d 0xed41cb412f81d2 0x17c433a414384e6))) (q (q (w 0x7f20a5c1b70606 0x52c08841518176 0xf1c28a820b0412 0x1cac109414b836a) (w 0x54406581590c02 0x31c0a581f90402 0x9fc20d8247049e 0x940b5857b030e)) (q (w 0x14ec08b81150a7e 0x13540da804b0232 0x52c21786cc8297 0x4420a5c02509aa) (w 0x82c104811d0c2e 0x50c2f880c68377 0x179424b8467070e 0x44421784350f2a)))))) (q (q (q (q (q (w 0x6040b1819302de 0x6d429f83c7004a 0x106c1db81088287 0x23413c8325018e) (w 0x4740b3879500ee 0x52c0a182170e2a 0xf1c01281190a76 0x42629f81b50096)) (q (w 0xa241ab83c300fd 0x50c06383988287 0x12c030843f058e 0x11bc21784970a7e) (w 0x10c4179852105b6 0xd4c2f8802502e6 0x6d408483550606 0x14940254061878e))) (q (q (w 0xbcc29080610297 0x1860da83c706aa 0xa241398319018d 0xbf42a5854f058e) (w 0x9e40da83c705b6 0x17f40ed869e837b 0x14820edc3ff06a2 0x8fc0ed82f3037a)) (q (w 0x12c1e381cb03ba 0x7441a841bd836a 0x1484179824d0ace 0x1840de80950296) (w 0x10d420c846f08ce 0x9408481730862 0x1532012c1b5078e 0x6d4012806183ea)))) (q (q (q (w 0x13426a4025878e 0x7cc10b80250326 0x17c43354109878e 0xffc179830302ca) (w 0x71410487950ed6 0x4740888679041e 0x5ac08480fb002e 0x4261e380250092)) (q (w 0x59c07483250119 0x1e4c1058191005a 0x7d402684d50f2a 0x12430880fb0c16) (w 0x42408583c7004a 0xdc433c4025836a 0x1ecc0c88292805b 0x1844097408d878e))) (q (q (w 0x15ec05081fe8213 0x7740cf81c9087a 0xd441aa869f047a 0x42e2a0804b033a) (w 0x33c0a084130255 0x7f41e4811701a2 0x107c25281cd03fe 0x121c23a846d088a)) (q (w 0x652067c19d079e 0x33427b808d06e2 0x1122046c2170c16 0xb6c0b5808d0cf6) (w 0x13da046c04b019e 0x176c067c0cd0422 0x4740e4843d0af6 0x12c0ce808d03ba))))) (q (q (q (q (w 0x50c165408d8296 0x65c2488473089e 0x72c2ce84410886 0xeb429d8119044e) (w 0x12c0ee811d019e 0x33e012852b0296 0x764181835f0715 0x34608681ef0ee6)) (q (w 0x4ae16d83ad0819 0x34408883710326 0x1504067860b042e 0x14ac01282c1011a) (w 0xc3c25a81c0811b 0xeb41a88355029e 0x5e41b640cf85e6 0x4be025837f044e))) (q (q (w 0x11d422287990395 0x148409782270596 0x12c08c8025019e 0xb6c0dd840c825f) (w 0xa3c0a5853b025e 0x9406785210a82 0x4be2958025075a 0x82c088812b06e1)) (q (w 0x4bc06880250376 0x33c290808d0a2a 0x1a24238408d804a 0x89c26a82c9009a) (w 0xd4c3ca82db04f2 0x9e411540d186a2 0xc0c1c1877d09aa 0x52c06885f1064e)))) (q (q (q (w 0x12c29d80cf0a42 0xf1c012808d075a 0x2361448372804b 0x6d40128061078d) (w 0x1861d784fa804b 0xe62067c1970c0d 0x1502068c14d049e 0xf5c2a0412b8c9a)) (q (w 0x53634c83c6825f 0xc1c0e186f1038d 0x6240c781b50222 0x13ec0fa814d031a) (w 0xf1a0a6c3c7004a 0x13ea0a7c1c507fe 0x1ada0b9c02502f6 0x19ac2f884510c2a))) (q (q (w 0xc0c0b980fb02ca 0x8240a782f305fa 0x6d4088811d041e 0x5c0c68189031e) (w 0x5341e3802509f6 0x1c5400b817e829f 0x5ce1e3802509f6 0x89c08582db0839)) (q (w 0xf7429d85d90a82 0x14841d883af0172 0x12c04a80850156 0x14541e381dd01e6) (w 0x17402d80090416 0x6d410b811d02e6 0x3da0bcc02509f6 0x14fc2a0810b05b6)))))))) (q (q (q (q (q (q (q (w 0xebc05c83dd0a76 0x93429080970762 0x3e406e80890a56 0x17402d800902f2) (w 0x474105851502e6 0x139c02580f3042e 0xf1c01284fb036a 0x57a05cc14f029a)) (q (w 0x13ec10b818d0f42 0x58408e83c7004a 0x58408e40f38172 0x175408440f7842e) (w 0x5c107820901fa 0xf1c07981b5060e 0x7bc1d8838a8217 0x6240da81110606))) (q (q (w 0xf1c01284fb031a 0x33c0e4411d81e6 0x111410b81dd07ee 0xc1c0a582c908ea) (w 0x14ec0da804b044e 0x13ec290811d0762 0x3cc16d83c7004a 0x12c17981b48097)) (q (w 0x2e2025c0f3078e 0x1d3c21d40cf81ee 0x5d4025810b0c82 0x62405c818d0222) (w 0x3cc0da82f30bde 0x9427d80cf078e 0x6340c481110412 0x9601284fb019e)))) (q (q (q (w 0x9fc115404b8406 0x14f423285288173 0x9fc2ec80cf804a 0x16c02c800909a6) (w 0x3ce1d7804900ba 0xbd415980230b8d 0x42e0c7869881ef 0x9ca08ec02507a9)) (q (w 0x5b425c414b8cde 0x25401283e1033a 0x12407d80fd0196 0x53e14d8540829b) (w 0x15020afc3d90a81 0xf4c2a0416d8ac6 0x5d61df81ae82e7 0x15020bcc3bf054d))) (q (q (w 0xa7c2a0417f8532 0x6361e885408313 0xd220cac0250775 0x941a241af804a) (w 0x6ee1f18540836b 0xef20d5c1ab0a81 0x179c2a041bd804a 0x71e1df83628383)) (q (w 0xdaa0e4c0250695 0x941b741d1804a 0x76e012833883b3 0x1e020efc2630a81) (w 0x941ba41f3804a 0x806012878283fb 0xe720f2c02503c9 0x943c24203804a))))) (q (q (q (q (w 0x91e012848a8457 0x8f2125c3bf0929 0xefc2a4423d877e 0xa36355854084c7) (w 0x1502149c025097d 0x6e42a041ad835a 0xa6601283f28373 0x12120d2c1a50a81)) (q (w 0xefc316429b877e 0xa9e1df84ac853f 0x101a159c02507e9 0x9436e4339804a) (w 0xd263038540868b 0x8e2090c0250241 0x18742a04239877e 0xd7e012842c8697))) (q (q (w 0x10ca1b1c5e90a81 0xad42a0436b804a 0xdbe0128438856b 0x112a1bac025088d) (w 0x942264387804a 0x79e0f385408723 0x114a0f1c1e30a81 0x9422a4397804a)) (q (w 0x39e1df80e68733 0x74a0c1c0250305 0x69c2a041d3877e 0x8e0118540834f) (w 0xc421cec02507e1 0x1c42a04311804a 0xd3e1a7854080e3 0x15021dac7970a81)))) (q (q (q (w 0x94196413f827e 0xd961df8364865b 0x1502152c3bf0549 0xd0c2a043b78ee6) (w 0x7be0f785408687 0x1a1dcc0250931 0x9422b4007877e 0xef601285508777)) (q (w 0x82048c0250121 0xefc3594021804a 0xe261c485408787 0x150200dc0250035) (w 0x9411843c7884e 0x29e05385408463 0x1282150c2a10a81 0x4cc2a043c9804a))) (q (q (w 0x13e012804e8267 0x95a1e7c0250821 0x941984257804a 0xf4601284168663) (w 0x1502029c0530a81 0xadc2a040418082 0xf4e012840a856f 0x1502045c3bf0115)) (q (w 0x1fac2a043d587d2 0xf6601284ae87af 0x99a1eec4b50a81 0x942404267877e) (w 0x3de07b8540804b 0x792189c3130b8d 0x55c00443bf8832 0x12ac07d805b07c3)))))) (q (q (q (q (q (w 0x36c255818480b7 0xe04398405b80b6 0x143c3d284fc830b 0xb9c3f043e38a22) (w 0xfc6185850c87d3 0xfce05881d301f9 0x92a1fac1f30905 0x13ea125c3190562)) (q (w 0x9ac03d405d80ba 0x18c02242b18442 0x87c17582bb0baa 0xd4c07d80f90562) (w 0x11606c83290c32 0x121c031c46f03c9 0x85c05f8072843f 0xac0338378817f))) (q (q (w 0x7d41aa80f10482 0x57a015c341060e 0x65c0af4067810e 0x90606c872a81e3) (w 0x8a15dc5f70379 0x1c1409043198652 0x1341b743418a1a 0x13bc08084dc86f3)) (q (w 0x32c1af43ff8996 0x101e07c835f833a 0x1a0a0dac3f50369 0x20c1b143f585ea) (w 0x20e0d68291034e 0xce2078c3df01e1 0x14aa0d3c28b055e 0xe1a0d6c097043e)))) (q (q (q (w 0x37c14f421f8642 0xa601480c08517 0xa4628687d907e1 0xa6a157c5450999) (w 0x7142c04387802e 0x102e23d811c838b 0xa02130c2610a85 0x131c27f84e90646)) (q (w 0x5e401142818a02 0x139c0d6850682f3 0x103604b8458835b 0x3ec208c0cb04ad) (w 0x9d220bc0490827 0x124251414b8296 0xfe19b803e84eb 0x1b202bc18b00ad))) (q (q (w 0x584088406d848a 0x91631285ec8317 0x53c05386510bd9 0xc5401784768837) (w 0xbe12482e904ee 0xaba124c0b30a35 0x9de010801b04fa 0x1032157c05f01f5)) (q (w 0xf741a842e98232 0x6ec3098286862b 0x1e2c1aa85fd047e 0xd5211fc30703ea) (w 0x3e21eec2f5062a 0x8c1a8441d8162 0x7f407881d08843 0x25416d82cd01e3))))) (q (q (q (q (w 0x23e00b808e83fb 0x5920bcc1790df5 0x5c3064165802e 0xda600b83688847) (w 0x46a212c14f0635 0x97c22d4025804a 0x3604c82c3001a 0x65409683a708b9)) (q (w 0xdc4088412d837a 0x1e840fa821702c6 0xf041b942c383ea 0x25c1e481d1023a) (w 0x18c163437383c2 0x133c08384e080c7 0xe9e0658374858f 0xf0638383e909a9))) (q (q (w 0xcf418f803b0011 0x167c0a780d90946 0x41e08383c0863f 0x13da1e4c095080d) (w 0x102083c103020e 0x154c27d404185da 0x14d408384e685db 0x1bf414e8008820f)) (q (w 0xfa617381f902ae 0x14540a081470b79 0x5bc0b88117022a 0x44410081b3086e) (w 0xda40c081930322 0x3d403a8089049a 0x7a408480e90092 0x41c00b85070b0e)))) (q (q (q (w 0x9a407c40f585ce 0xf8207ac2e701ea 0x145207ac0f505ce 0x17b41a880230722) (w 0xd438986030506 0x1d3414e80cb01be 0x5c28380f50ed2 0x40427540f5820e)) (q (w 0x1341e941b38992 0x3f404a84c5049b 0x134c25d80f084d3 0xd4416d82cd05e6) (w 0x8c141c0950722 0x6cc1c882690202 0x35401b80e101fa 0x139c00b85070196))) (q (q (w 0xa0a134c10701ea 0x70415083ff019a 0x41c07c80170a0e 0x40413480fb0076) (w 0x139c07a80eb0366 0xb6179802c8383 0x6740e881dd0976 0x3ac08081b30382)) (q (w 0x5ac27380170a0e 0x9a407c809501ea 0x7840fe40eb820e 0xbac17982b109ea) (w 0xa841a8861906a6 0xec07580f909ce 0x141c083826901f6 0xb427a41c1802e))))))) (q (q (q (q (q (q (w 0x6740e881dd03c2 0x5c283816b0366 0xbac3a9807a805b 0xca4131819e8367) (w 0xb40d9835106aa 0x3d427380eb0382 0xcc08380f9012a 0x7aa016c26901f6)) (q (w 0x40426a403383c2 0x139c07a80eb89ee 0x5c419885148203 0x60400486e90092) (w 0x7061008437042e 0xdd40a081470175 0x506100841f03fe 0x4a4004800b0a2a))) (q (q (w 0x51e00b81c103ee 0x2e00581290281 0xac4065820f028d 0xbc4179875305de) (w 0xb4a0a0c70705d6 0xca40bc82370dce 0xd441aa832b033e 0xb408087070282)) (q (w 0xb608380170a0e 0x3d4016820d01d5 0x1074157402d89ce 0x406255800881eb) (w 0x3ac0a0c7430e0e 0x3ae273802d09f6 0x7a42dc8161024d 0xb9c2a9818f00b2)))) (q (q (q (w 0xb427d805b01d6 0xc3a016c017020e 0xbcc3ca83830762 0x3ae0f4818f06d2) (w 0x41e1a88383061d 0xc620a3c24506a1 0x4420bcc19f04c6 0xa605286d10052)) (q (w 0x14bc286875f0401 0x19140f883aa814b 0xdc004807d0222 0x19e0c4806680fb) (w 0x14108820b01d1 0x15bc2b8803707ae 0x67c0768028833f 0x28c15b8571000a))) (q (q (w 0xa603e856e800b 0xd3c17d812502bd 0x140048189010e 0xb42b8856f006e) (w 0xbe40eb86b0800b 0x17fc0e180c50182 0x7b408680a30ade 0x16002807d805a)) (q (w 0x28c10b81630051 0x6d429a40298ae2 0x1c4402f80bf04f2 0x59c2c183b105b6) (w 0x4442b78037042a 0xb5403e802903e2 0x15c404483f50146 0x242cf802d0b26))))) (q (q (q (q (w 0xb42b8856f006e 0xde17a80c28053 0x41427b849303a5 0xb9c00284d50a6a) (w 0x15bc0148013006e 0xb42b880a300fa 0xb5c1e182d8800b 0xb602283508053)) (q (w 0xde2f6817906a1 0xbd406a80430365 0x145412b853e8087 0xde01b872c808b) (w 0x84410786c70221 0x1a640c082ba80bf 0x42c27d407d83ea 0x14c10e8070810f))) (q (q (w 0x4415940898d2e 0xb6c1db400f801e 0x7340cb81428023 0x140a05fc119089e) (w 0x3c2062c4ff0526 0x78404b811d011a 0x3b60bf83c6811b 0x79404b846f0361)) (q (w 0xb7c01840c5818a 0x89c311827b05ba 0x2b41f840318cbe 0x3c60e7840a815b) (w 0xeea085c7110391 0x14a429c853d04f6 0xd74000848c821b 0x50e34082708003)))) (q (q (q (w 0xc94193817700e1 0x59e1e8852282c7 0x5160a2815d0729 0x188c16d8321014d) (w 0xb8423e40a788fa 0x87417b807082bb 0x8ec1fd40718436 0x17e4144867082ef)) (q (w 0xe0c2f841798c6e 0x77c044417f86a2 0x6ec1804089829e 0x67e2b0853e8313) (w 0x44c1bf822306c9 0x13240b8834509e2 0xc0c2f8411389f2 0xa1a0d8c17f0f2a))) (q (q (w 0xe720d9c3530c32 0x142a0dac11903f6 0x13220ddc50f081e 0x17c20e0c50f0172) (w 0x144a036c32700da 0xce28784d90066 0x13720dfc1bf03ed 0x14a42db86d3081a)) (q (w 0x7260ce878c8387 0x14ea0e7c51f01f1 0xf240e641d38232 0x105c2e141cd833a) (w 0x56a0ebc201086e 0x7320a2c145070a 0xb6c00e415b8232 0x2c417380fd0036)))))) (q (q (q (q (q (w 0x73200dc59f0012 0x6a407c41df83a6 0x6a61f980090156 0x4d20f5c76107e1) (w 0x11140ef41ed87fa 0x7c603085150402 0x7ee07c86ef0b0d 0xc2a0fec3ad03e1)) (q (w 0x8562a181ff85c2 0x13ea10ec3cb0a55 0x614051811903f6 0x616287851303d6) (w 0x40627d874f0201 0x80420f81850392 0x7f429f81e5091e 0x1d3c1af82a4830b))) (q (q (w 0x17640c280ad0766 0xf34121418583fa 0x7ee285827b03d6 0xb6c00480ab039d) (w 0x10aa0e7c4ab0616 0x72427d81cf06be 0x47423381fb039f 0x88e29f8201083e)) (q (w 0x88c29081ff0219 0xf12086c1fd030a 0x5de1f581770512 0xf7c19c814300f1) (w 0x86423484a902ee 0x9440bc82330b22 0x9ec31182db055a 0x15d423382b907e2)))) (q (q (q (w 0x125c0f284a7023a 0x107c0e782c10406 0x7f429f810d0402 0x93c00780f080f3) (w 0x188c16f800d04be 0x9ec113865f016a 0x15d4233850f07e2 0x1bc096400f823a)) (q (w 0x85c07d81810092 0x1cec1c881dd0196 0x188c15682df001a 0x15d4233830b04f6) (w 0x127c1008445023a 0x1e4290800f03e6 0x7f429f810d07d6 0x157c2c3400d8a6a))) (q (q (w 0x2b40fd82db0ae2 0x126a007c3f103d6 0x80420f80798392 0x119c006800f015b) (w 0x3e0fe853f023a 0x1d34024811309f5 0x161c00480fb05a2 0x15f434840b58b3e)) (q (w 0x2d428583410486 0x10dc08e84670d1a 0x2d60f9849f0402 0xb6c05a807d0521) (w 0x127c29f83f104f6 0x1e429f407d83e6 0x1f403cc201083e 0x14d400681fd001e))))) (q (q (q (q (w 0x4742ba80a6801b 0xb3c1e08710801f 0x1484007853b0c46 0x341d784fb03fe) (w 0x7cc24f811d0aea 0x160203ec5350a86 0xdfc02481ef0946 0x6040fa836d06de)) (q (w 0xc2a053c53b0d32 0x4742ba84670062 0xc4124830a8063 0xc340078521014e) (w 0x13ec0f2848f071e 0x3e006807d075e 0x61c02681d302e1 0x15d431187110782))) (q (q (w 0xc61008437023a 0x404d80bf0815 0x89c227804f0336 0x804222838f0232) (w 0x14ec03ec1e5091e 0x3c28a80310a42 0x14d400683af09f6 0x134052400f875a)) (q (w 0xc627d8547099a 0x9543a680a3043d 0x53c00d83610712 0x6e08e85750106) (w 0x6c13d82610531 0x6e006800f002e 0x53c1b083d5007d 0x5c020831f0106)))) (q (q (q (w 0x14542b084fa807f 0x2dc34c818102f6 0xcf406c804901f2 0x80421b80170946) (w 0x160400882988083 0x82008c1f504f6 0x104008802184f6 0x6c01f85d90a7e)) (q (w 0x7b2006c00f001a 0x15c42b780d5003a 0xb6c3888401072e 0x4742ba830b0c46) (w 0x1b22007c2150a42 0x68414c82db06e2 0x4d431140118802 0xb0a00dc11d0aea))) (q (q (w 0xe8c0d0829905b6 0xfe13d8090803b 0x6c0088521003a 0x34007811d0aea) (w 0x2402a8412801b 0x14342ec800f8e9a 0x3600685348023 0x6e27d811903ad)) (q (w 0x141a00ec07d0a41 0xdca006c017001a 0x14dc0e6409185ca 0x80420f84450392) (w 0x144c1c083e2814b 0x123c00b80a50a1e 0xa5c18b40a783ca 0x2d6100843703ae)))))))))) (q (q (q (q (w 0x138a05fc6b90065 0xd4206ac53d08be 0xcb2015c3070056 0x25c0dd40f18196) (w 0xca40f1410d89b2 0x144a089c41b03ce 0x184096c50f0f4e 0x4d60f2848f0a42)) (q (w 0xe041a2845f0985 0x123c3d34143844e 0x2e4269417183ca 0x26c000417182e2) (w 0xb6c027844f0096 0x4640cd817102fe 0x14841c783af09f6 0x7942478201088a))) (q (q (w 0x14ec0f88113026a 0x4d619980ea8097 0xd5416b8237050d 0x5c605182f50bfa) (w 0x7840de864f0731 0x5de0f9849f0702 0x7340e581e10a25 0x25405184e703a6)) (q (w 0xebc27d81a90966 0x4b2051c201088a 0x14ec1d784fb02b6 0x80422280a30a42) (w 0x22051c1e5091e 0x10c06581110016 0xcc03d80670422 0xbac13581250846)))) (q (q (q (w 0x13ec1ee81b305b6 0x51c1a883530c02 0x2e0518023075e 0x150c0f2848f0b59) (w 0x2c29084fb0232 0x138a005c3af0a76 0x4640eb853d02ee 0x1d3c378800880cf)) (q (w 0x28e08c80b480f7 0x123c03d84fb025a 0x14ec03dc6f303ca 0x49618981710a42) (w 0x20c2cf80a70201 0x150a080c01706c2 0x63c27d41438286 0x6040a1806702b7))) (q (w 0x148405f824106d2 0x127c08e84730202 0x19e29d812503e6 0x51c07b82a70d05) (w 0x3de0b882f50ae2 0x2f4074803500d5 0x1643b8818f013a 0xd63a285530d42)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4206335084793312657414),(2,1761313),(3,1058448728984215667),(5,74962071821773276305637431),(6,15033909280),(7,8080331509552153845807),(8,579423646311968041423822651439),(11,183),(13,783685165947248695),(14,71032287622289998031020079),(16,117657945514016),(17,121510666362994),(18,128657894621198),(19,12483764403),(20,8043748798918967836787),(21,136904298406032),(22,8302025745496058077336),(23,31608697295080418924138855075098418329493780447238),(24,8634085135078860652640),(25,74961887156134014706204727),(26,8302016720154391683217),(27,1013429777355866269),(30,8633913997743332073614),(31,1585350638228398112),(32,75263712908787536285024363),(33,8302012232499696214155),(34,128655343083546),(37,74962071821773276372746295),(39,463903200903553035),(41,75264155635162102235725938),(43,6457139642003507781767),(45,14429937839),(46,9597673518),(47,10537345169),(48,1925166),(49,48384350765078),(50,13208413755560050876503),(51,74962034928285128953643063),(52,126451958087736),(54,4564089396515685431133068344803466),(55,1504258906229702670),(56,9187519000632232583282),(59,68009751991583457846370444),(60,1053969314115706935),(61,41210814522698260173673975261094928439),(62,71028598223926864126599215),(63,124258908258418),(65,8338914727845095194738),(67,136899466502190),(68,9187519003931036016754),(69,950359589014364275),(70,4464625524579582271513),(71,12483715218),(72,544998782669348889),(80,119857236893723),(81,70729023284826201823567919),(82,8634112117636243841071),(83,74962034928263681496506415),(84,91282164305955031011942438),(86,1040394743022313527),(87,123709018439833),(89,8486511163792654278743),(90,8633913975195558076454),(92,463918594066341905),(93,17833685210871661313736710),(95,74961887282253500265218103),(97,68010047157495888950247560),(98,69521278227975674916429849),(99,15705260107),(100,7969934802677914607764),(103,9150639022727563444238),(104,1630361895557357579),(106,846825948905777046959218540599),(114,1053962721878720659),(115,8080637777418975797363),(117,8302003209355509563537),(118,1121520566727778418),(119,129205167079563),(120,698121170335785047),(121,136351187067000),(122,968369587732217994),(123,15101255833),(127,842269349062525062),(131,1035951623850614929),(132,981886983818297482),(133,8265123215509063139360),(134,6937153602760262602319494629507127),(137,8671005666267541201010),(141,1504330933436366862),(142,428),(143,1117015860943978528),(144,53332488618016),(145,100067437764751),(147,55919534564749182701256838),(149,1117016964482875506),(150,886440030015488375106337955887),(151,134155586650226),(152,833262149740863630),(153,1098998718152204402),(154,1013428126142029969),(158,12550791307),(159,70729060313450380912541810),(160,14429839517),(161,7464773560089695191001013038800944),(162,7343009794144497165333153146331181),(163,123709823836305),(165,100948663637102303664816142),(166,517946396431998991),(167,120410953375858),(168,777444178356398158001060528134),(169,12483674283),(171,14429937811),(173,11879456814),(174,1585333595798167584),(175,134154512908402),(177,8523409193480704680050),(178,117657945882758),(179,8634085152665811779610),(180,16711540905),(182,842271545871089778),(185,124808731189362),(186,819754100241612915),(187,8301579825352750268441),(191,123709756735633),(193,542278793642921171429886263318),(196,1121513417552896114),(197,12080996520),(198,134704335839346),(202,202317387923504),(205,11437373171306787553299),(207,11142887295272188502030),(208,15033565265),(209,14698094737),(210,1121520564580032626),(211,517967839459205205),(213,102816350888050),(214,8043600154840147886167),(215,1585320401323032608),(216,136904298946705),(217,123709823746192),(218,767553956373754371656273543182),(219,136904701575337),(220,9187577556224219463794),(222,202317119488048),(223,1116994424628641944),(224,69520097465202776488730671),(225,421991345715327032795353485264105259851823),(226,134702658158748),(227,15436898419),(228,11585073251074577981487),(230,1396179110363324454),(232,30790016974870),(233,126447528566823),(234,1121522765885251784),(235,58827831894054),(236,544983387359035417),(237,29319845722928921377816598),(239,11438017216840095686703),(242,420),(244,123709487816849),(247,136904768397426),(249,413),(256,432),(257,416),(266,136345952116768),(270,111833681612737175081148471),(274,36271648796553706417479720),(276,1504258906229186574),(277,424),(280,6510313504),(284,136904701190259),(286,136903225057395),(287,136904298406002),(288,15101288605),(289,1504261105521393678),(291,58830046847058),(293,8117553800061971415155),(294,2176963524517500731409),(299,58827831894042),(300,1053962723422060682),(302,886440030163260558108099764314),(306,120410617782426),(307,1121517817277055091),(310,8670987648567342129291),(313,183623811153934),(314,14698127375),(315,67707741789509096179425312),(320,871577495546406289803884019744),(325,842273197621600371),(326,986399381619105906),(329,517970588104065111),(330,119861331779735),(333,6899902032168378056819),(334,10335953035),(335,6899902034917157068915),(337,121510397894811),(338,70730241085215083955568755),(346,8338910223695174844530),(350,544988887400505424),(351,995394484165582994),(354,12618090910408166268998),(355,8486186900221437157409),(356,1540279456911376406),(357,1540278906820018198),(371,14429593735),(372,93696215596118192817561625),(374,12349218862),(386,123709622419609),(388,9150598488137800417432),(392,74961665939320318536138784),(393,123709756219537),(394,1013428677844279410),(406,517964540790104090),(407,136901278539921),(408,265742617739059226),(413,6510313560),(414,14698127495),(415,1558304301117038618),(417,8634089657373205602418),(419,1585320401323098144),(420,134152365400178),(421,8338874179505261527154),(433,986406526230118514),(436,1116994973981704344),(437,58827831918639),(438,13208337187767973240879),(439,463901001410535438),(440,16711876777),(443,1035907085977919535),(444,463901001410535441),(445,1558374128561127450),(451,842266599142604915),(454,13355929156955920621615),(456,63225878470682),(457,70730425570687812417355823),(464,8670992152169519997106),(467,10402357290),(474,9187537010630480781426),(476,58830449360938),(478,66194370657973198062354454),(479,311),(487,6493519656563501121558),(489,2176963524517500731406),(492,58829979648070),(493,1504281446889111599),(494,123709487784050),(498,1504261105521123345),(499,136904298914000),(500,1008924526581522528),(502,1855549573910167632),(503,1261591),(505,119861196939379),(508,614087780985137541250898649135),(514,16711622828),(516,123709823869115),(517,47834259308566),(519,12618090917005437362198),(520,85219332284463),(522,195166803951656),(523,58827831894031),(524,3449143),(527,3547451),(528,1013429777423065202),(529,1116994974250139800),(530,990912328974418034),(533,11745312907),(539,3547439),(546,3547447),(551,13208332681419566800943),(559,12618117929805699014681),(560,1414180314733232157),(563,3514703),(565,3383639),(567,3449175),(569,3514711),(572,3383643),(575,3514715),(580,1058466323049701515),(583,3449191),(584,3481959),(587,3416427),(589,1892398),(590,963870386151424146),(593,14698127502),(595,3449203),(600,8633918497494601515146),(603,3383631),(606,1008926723524419617),(608,1053958323832209555),(616,69521499588920502886522927),(619,702645114417979425),(621,1117015867252736089),(626,963865988104913040),(636,837748699420827695),(642,8265127745504016564378),(644,8634112177563386011744),(679,119311240405195),(681,12349464721),(684,11476877451),(688,11142315338119512449038),(696,14429667481),(698,3514721),(699,3481935),(711,98967926145070),(713,10537345171),(714,12550611091),(715,12550627462),(721,3416411),(728,777501306706093033125370069039),(732,102266997932188),(733,16645005524),(736,120410684416142),(744,120960977617083),(745,15705358383),(746,963870386017198219),(748,15705268371),(750,13355929156955450859567),(759,136904298930380),(760,123709890977992),(766,15101264077),(767,1482928),(768,12148129936),(775,1117016417008984216),(777,123709286916241),(781,11142315338119445094414),(785,193520556802080),(788,1630361895557619754),(802,11812544665),(813,9150598488137263153296),(817,16645005533),(818,1053937981860438159),(821,981886983818403975),(826,120960977551547),(828,101166748074128),(841,84122774159498),(844,16711549081),(848,11745312913),(849,1062978719843696715),(864,648596970684858415),(866,120410617757883),(868,1376413),(871,11812446361),(872,12416549017),(873,10268893322),(875,118207634620554),(876,98416425255046),(885,120409074057386),(887,11745280135),(888,11745304711),(890,10268844167),(894,1008891537675518010),(902,53199082445646305766228104),(904,123159933321309),(905,123709689503900),(906,16711549097),(916,1008921775722152029),(924,15435751495),(928,16644882537),(930,11745280145),(933,1117021365884239977),(934,14698029195),(935,14698274955),(941,103367622207080622914215958),(952,123705595469969),(955,64684246752438998931751055),(958,136904298856652),(969,136904298438801),(970,136904298954897),(984,117657945514073),(985,16711491729),(988,981863889644150799),(992,83572548182049),(1005,74961665939354407692075105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2574475,get4 s2574475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2574475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd64032821d0a25 0xf62032c5210a7e 0x135439c852b04fe 0x148401a853f00d7) (w 0x1d2c1b6403581ee 0x13ec096811903ae 0x19c0f2848f006a 0xd629d80f70a42)) (q (w 0x2f62fe828706a9 0x150c0f0806905b6 0x139c09a81410e26 0x1a4032853a80d3) (w 0x129c24780a709f6 0x19601a806703ca 0xda40c081770a85 0x1a601a84e70282))) (q (q (w 0x51c03480a309f5 0x8c1a882db0066 0x14ec01a806700ca 0x16401e81be8067) (w 0xd22033c0170aa6 0x60410b8663004e 0x127c03381b30286 0xd40f9860f00ca)) (q (w 0x47423980330a42 0x11cc11380d50036 0xcc29080bf023a 0xde200dc53b006a) (w 0x734013c4c909f2 0x11141d784fb0232 0x702019c1b10402 0xebc29084fb00fa)))) (q (q (q (w 0xce0d880330226 0x65413983a50d45 0x13ec0a98377029a 0x47423381c7075e) (w 0x9fc28781f3093e 0xd601981b1099e 0x13ec04b80cb0499 0x44c1d7852109ca)) (q (w 0x143c27084cf006a 0xce0d8802b0066 0xd63c980590211 0xbcc1f3826706a1) (w 0x7d40e2840280cb 0xbcc0834067860e 0xe2c033810d0a42 0x11cc3c987b30e26))) (q (q (w 0x7042904069823a 0x4640e6806900ca 0x80422283af09f6 0x64403b40698066) (w 0xcd40f7826f0222 0x1c4c0ea838b0c26 0x8fc3c987950f66 0x1f6179842080ef)) (q (w 0x13ec03b8027003a 0x14ec0198069075e 0x5c194802c803b 0xbf42a7824a804f) (w 0x1df2016c35106a6 0xb42f88327047a 0x3ea016c1b100ca 0xd4415180f90eee))))) (q (q (q (q (w 0xd2c09781c507ee 0x20c1d985d9011e 0x9c0168361002e 0x9e00e81b10056) (w 0xd43a280eb0ba9 0x25c1e7402d802e 0x149c29080cd0322 0x7bc27184f30222)) (q (w 0x46405281d700fa 0x19c28a802d09f6 0x1e4c3d987130716 0x1b22016c027003a) (w 0x1184293403382d2 0x13ec019806b09e6 0x194052819d0a42 0xb428a8201083e))) (q (q (w 0x59201ac01d004e 0x8a2033c0fb0cd6 0xcc26a80670092 0x1f429080a309f6) (w 0xb40158515006a 0x9c00e811d08ce 0x5ac0aa40278a76 0xce02c84fa805b)) (q (w 0x180201ac17d09f5 0x5ac260405982d6 0x20e0b5867880d3 0x13ea051c29f09f5) (w 0xf427d40a58de2 0x29e09384fa807b 0x13ea05fc13109f5 0x5ac33240cd8e8a)))) (q (q (q (w 0x3ae21584fa81ab 0x4fa080c16b0961 0x1a8427d410782d6 0x3960b580e48213) (w 0x13ea054c16b0151 0x5ac27240f381e6 0x3fe07f84fa821b 0x13ea02dc05b09f5)) (q (w 0xa2c27d4113827a 0x15e02b84fa824b 0x3d2093c6ef09f5 0x5ac01840f582d6) (w 0x4b63a784fa8063 0x1482097c16909f5 0x1bd40044131800a 0x1440da83d2826b))) (q (q (w 0x13c22780010136 0x4640cd81e5091e 0x11140ef8201088a 0xe3c28a80610402) (w 0x629d800d0262 0xaf438885930011 0x2fc04f81f6809f 0xcc17680a701fa)) (q (w 0x7da028c01702b6 0xbb42ff803d0346 0x29e00b815b0066 0x1ec037827509ad) (w 0x1be098811d08ce 0xb1c03dc0a50011 0x176405381a100de 0x3409680010a6a)))))) (q (q (q (q (q (w 0x1ee03d84d680df 0x240b0801f00ad 0x37406c80fd0b72 0x4b4084803305da) (w 0x1764020807a803f 0x14096806f003e 0x400685350a7e 0xf40c58050803f)) (q (w 0x56c01982ed0bfe 0x4c400f853f00d6 0x101201ec00d0002 0x2042ea80e90422) (w 0x42401982ed01fa 0x1ac0028017010e 0x400f853f007a 0x42e9800d0262))) (q (q (w 0x200fc3ad0003 0xc8c19f40018936 0x107c0e48514807b 0x400f853f0402) (w 0x3f407086928083 0x6042b0804901f6 0x67c0c086ce80a3 0xcf402480f9016e)) (q (w 0x10dc00284a301b2 0x342ec80010402 0x15e28a8017003e 0x176428a800f0001) (w 0x542007c01f0a7e 0xd5c08880d102b2 0x164028812b0c8a 0x107c21b800f09ae)))) (q (q (q (w 0x23c10184970402 0x45c0a480410bb2 0x14fc28a81d7022a 0x15c000800d003e) (w 0x1424e400f8a6a 0x5c037c41100d7 0x3ec024802480f7 0x3c02f807b01a6)) (q (w 0x3400f853f0a2a 0x2ec1b540258002 0x10dc1c680d1028a 0x80c24b8201083e) (w 0x164c04782b480bf 0x17c1ab87c100f7 0x3c0208005004a 0x14540eb8115022e))) (q (q (w 0x4006801f0a7e 0x9ec15e40258a6a 0x80420f85b10a6a 0x40068131003e) (w 0x3e00780250e22 0x5c3a6813500dd 0x135c0288698804b 0x961008437004a)) (q (w 0x176401280110061 0x3c29f80570a2a 0x460068001003e 0x1a640c084170ac1) (w 0x1f04012c201086e 0x83c28a8535065e 0x400f800f0a7e 0x1ec419d4031801a))))) (q (q (q (q (w 0x145401283930e22 0x14fc00780110062 0x340028001003e 0x112000c0170a0e) (w 0x12c000400d8142 0x3c0058000801f 0x74000400b875a 0x6c005c00b075a)) (q (w 0x4624d800f8002 0x6e3dc861b0995 0x14540058079001d 0x7e005853e803b) (w 0xdac0ac824f0175 0x4ac1ab82130772 0x23c120831300b2 0x45408b81490bb2))) (q (q (w 0x1454005801f03ae 0x74000800f0936 0x1241a6806c804b 0x5bc0bf83430e9a) (w 0xda4211818100b2 0x126c00f8149004a 0x3c10084370482 0x7428a80010016)) (q (w 0x6c1ab8628804b 0x3dc0a4877100f6 0x4400f800d0002 0x10dc24b8515003a) (w 0x2c01282030402 0xd6c0cc8414801b 0x177431481d90752 0x5242a1852b09ce)))) (q (q (q (w 0x80c24b81e90a42 0xdc02183508037 0x32c08680f50046 0x75c08a801b04ae) (w 0x135401181468037 0x1584024804d00ce 0x3400d83690302 0x740128011003e)) (q (w 0x410084370a2a 0x126a006c00f06ce 0x1941c880cb021a 0xcc405a400f8056) (w 0x126c044810d0196 0x1454013800b001e 0x400681b10056 0x5241d3810c8017))) (q (q (w 0x126c0508256801f 0x400680270f26 0x4600f800b0a2a 0x2b403e800f0935) (w 0x2c00f80110056 0x3400080270a2a 0x3c2000c0170a0e 0xfbc1de400b8642)) (q (w 0x137420784e0801b 0x460fc8000801f 0x96200dc20d0001 0x82410380a30116) (w 0x824000401d8002 0x960b68000803f 0x2013c0e30001 0x814000402b81be))))))) (q (q (q (q (q (q (w 0xde06b80008063 0x2020c0db0001 0x82c0004043840e 0x12e0d58000808b) (w 0x2028c5950001 0xe8400040578b2e 0x17e034800080b3 0x2033c28d0001)) (q (w 0xe1c0004069834a 0x4600886fc80db 0x2037c1570001 0x39c00040798912) (w 0x206080800080f7 0x2043c1070001 0x1744000408981de 0x23e33a80008117))) (q (q (w 0x2050c0e50001 0x1b140004007800e 0x29e14d80008147 0x2056c4090001) (w 0x1bac00040b58266 0x2fe07f80008177 0x202dc05b0001 0x49400040d18226)) (q (w 0x61f4800081a7 0x7415280350b81 0x184069802704b2 0x854290401d80b6) (w 0x174004403580b6 0x18409680fb0bb2 0xd429a40d3804e 0x68402784d6806b)))) (q (q (q (w 0x3ac079805d0036 0x16c290810901f6 0xdea01ac03501a6 0x1c44065811d08fe) (w 0x34c01a8061006e 0x440758008806b 0x117c26f8051014a 0x14cc08e822708e6)) (q (w 0x148428380350a5a 0x13b2008c01700b6 0xd628e8517007a 0x3c01ec2e30189) (w 0x49c04a809f001f 0x137437a84ca809f 0x69c01740d784fa 0x26c04b8099046a))) (q (q (w 0xf64123846708fe 0x14bc08e85090816 0x1404030828f0526 0xbe29682270a46) (w 0x1a6400f812f0b1d 0xbc07c8095001e 0x47423983eb0a42 0x13c02b400f80b6)) (q (w 0xbc08e8473001e 0x3e02d852107d6 0x114034812f0221 0x34c007806106c2) (w 0x1c4a007c0170022 0x17f408482870036 0x2e1a8800b06aa 0x2c16d87390589))))) (q (q (q (q (w 0x474239852104ba 0x16c030822b0922 0x10a005c01d001e 0x196c0128051017e) (w 0x3ec00d871300ba 0x3c084805b01a2 0x15a005c0d30016 0x540b24011814a)) (q (w 0x334022815b0e1a 0x16c389865b0066 0xdc069800f0022 0x442005c00b0056) (w 0x7c097800f808a 0xc415a400b8016 0x2e00b800a8023 0xc6a00ec01f001d))) (q (q (w 0x126c00540258be2 0x150c3ad84e68017 0x64360402f8a56 0xa2018c0fb01f2) (w 0x43c0164029845a 0xb604080a702ea 0xfa019c05501f5 0x2201fc5210aea)) (q (w 0x1c00440438ab2 0x148426d81ac809f 0x104013802880b7 0xb8c06b40298162) (w 0x6bc1a38035065a 0x4742ba847f02ce 0x28403d82a4806b 0x18601c80a680bb)))) (q (q (q (w 0x1a600b806f009d 0x4443d9823107f1 0x3e4042801f0e52 0x1ee005801b002e) (w 0x148403d827709a1 0x1a41d6800b002e 0x5c027804500a2 0x10e021806c80d3)) (q (w 0xa0409081d30151 0x10dc08e85750e22 0x10a036c1a10402 0x17c394407b80de) (w 0x148c14782470036 0x2c05085210a7e 0x4740218051007e 0xc201fc06900f6))) (q (q (w 0x2c01f80030066 0x1b2021c057007f 0xa4013800b006e 0x10c1738017007e) (w 0xcb409085228053 0x7c088405f8342 0x17e37a805e80d3 0xcb4291803d09b9)) (q (w 0xf41d68034807b 0xa4290871100be 0x32c01380370086 0x16a014c017007e) (w 0x7c08887b3097a 0x13c00d803100a2 0x5c0058007008a 0x3e407d8019000a)))))) (q (q (q (q (q (w 0x1ecc00740358052 0x16c018803d803e 0x3e400280170baa 0xb6030802c8063) (w 0x5c00e81230c89 0x274016401d81f6 0x2c01a805d0062 0x3e407d8005002e)) (q (w 0x41426540318052 0xd6098832d09de 0xd408186f509b9 0xcb402b852309de) (w 0x32c01380370e22 0xa601481310062 0x13fc26e80910a51 0xaa408e84670296))) (q (q (w 0x9e41428613004a 0x183c09d804700e6 0x1240c987b3042e 0x21403a801b000e) (w 0x1484022801f0222 0x3ec00c804f00de 0x43400b802901f2 0x5c005804f00de)) (q (w 0x1e07c80fb0032 0x2c14e86d90101 0x1c07c80fb0032 0x3e4055802c804b) (w 0x1c005801701f6 0x1e0058025021a 0x14402780170059 0x3e407d8019000e)))) (q (q (q (w 0x139a003c00b002e 0x2f429082db018a 0x96389801700ca 0xdc0128239001d) (w 0x1c013803d003e 0x15c00340258052 0x474239802e805b 0xb9c07e8521012a)) (q (w 0x1c013802d00aa 0xfcc32d402f804a 0x1c4c017802d004e 0x1c01b80270052) (w 0x1143684025804a 0x30c17f80930182 0xb404f80fd0026 0x7c0038041006e))) (q (q (w 0x1b5a003c029004a 0x53c037836300f2 0x2e42614013804e 0x3e2012c09709c2) (w 0x1092014c033016e 0x3ea016c00702c6 0x9c05d816101aa 0xc61df82e8805f)) (q (w 0x9c017804b00d5 0x6c403b402f8016 0x53c1328052806b 0x22a01bc00700e2) (w 0x6e419b80bb031a 0xe6c129839f01da 0xb2c11380b2807f 0x120c23580250306))))) (q (q (q (q (w 0xcc0d084d1035e 0xa241da80890012 0x23c05180670642 0x6c0058027007e) (w 0xce00b8521000e 0xa201fc01300f9 0x2b40868663016a 0x1c00b800b004e)) (q (w 0x120c31180008087 0x1c4400b81f300da 0xeb400d800b0026 0xf40364047800e) (w 0x2c1d680470066 0x14ca019c01b002e 0xc626f852d0062 0x42c013800d0a41))) (q (q (w 0x148426d83ad0062 0x6c0058033008e 0xc60138036801b 0x3e00f81b7001d) (w 0xce07d80490235 0xca01bc0c707b5 0xb6c1a38483096e 0x6c0188711001e)) (q (w 0x120c23c837a801f 0x1c4400780cb0c46 0x3e29a801b0062 0x3400780210a69) (w 0x3e006800b0ba6 0x53c39486230a69 0xf942664021804e 0x1c4418886230002)))) (q (q (q (w 0x7cc241801b0042 0x2c29f822b0aee 0x6006800f000e 0x47c0ae808d09bd) (w 0x148400381f30906 0x6007800109b6 0x2f416d87390591 0x9423780270e26)) (q (w 0x148401a81e5021a 0x6c00583ad007e 0xc403e400d800e 0x6c4086400f800e) (w 0x86007800b004e 0x3ec2ea8019010d 0x5c003800b01f2 0x60411281bc8033))) (q (q (w 0x11408881290e2a 0xfac16480630556 0x11bc0f9849f003e 0xc841a9827903ca) (w 0x96c273809706f6 0xf405e82db0bde 0x8438980190196 0x3c29082030b46)) (q (w 0xf9a007c00d0036 0x8600382f3062a 0x6401380410021 0x3400783610042) (w 0x9c016400d800e 0x7440f080ce801f 0xa54024815f032e 0x139c07c80fb012a)))))))) (q (q (q (q (q (w 0x8c1a9827906a2 0x14fc121852a8023 0x2c407e80490043 0x9e42dd801100ae) (w 0x8c1a8835305d6 0x8ac2bb83ad001e 0xfb2007c00d000e 0xb6c13c85430e82)) (q (w 0x4c011835106a6 0x3c006800703e6 0x442e9800a8023 0x64c386400f801e) (w 0x3f400f80150222 0x4632d804500aa 0xac01380570e26 0x4e00d83ad0032))) (q (q (w 0x12401480750295 0x3ec08685d50386 0x9e400b852101f2 0x3c00d8010802b) (w 0xac0208009001a 0x8ac20c8577002a 0xc24009800b03ca 0x10c38982210552)) (q (w 0x34007860f0036 0x5c2838001001b 0x21402c807e8003 0x9c03580f90096) (w 0xf426b84d0801f 0x400d81310016 0x1f6a008c3ad002e 0x4c400583f9000a)))) (q (q (q (w 0x5c000800f0036 0x3400883ad000e 0xba007c0170a0e 0x3c0008017000e) (w 0x139c171833a8023 0x1c4401980cb02ce 0x4400d822b0aee 0x340008131001e)) (q (w 0x14e2000c0170a0e 0x1b4c07c400d8172 0xdf2007c001004e 0x410b801d0272) (w 0x4409084d08023 0x86c0b98321045e 0x2ec28280a3063a 0x1b4401c803b0342))) (q (q (w 0x1484007874d00d2 0x15c407d8045013e 0x6c00b802701f2 0x4e0058001000e) (w 0x1bd4004802b0539 0x14d2004c00100a2 0x6c00987110242 0x174a009c0090342)) (q (w 0x86c136822f0022 0x2ec28280a302e6 0x1a436880390076 0x3c07d80450006) (w 0x4003801b004e 0xe00980050016 0x47423380370a69 0xc004800b075a))))) (q (q (q (w 0x25439c81da800b 0x24c1b880c105b6 0x1a640c48083026e 0x6c00581f5003e) (w 0x3e0008051000e 0x3c15e800d09a5 0x240d0800509a2 0x4c428380030e22)) (q (w 0x6c00b800b0026 0x2bc18280c88007 0x17c415f80450da2 0x6c00f80ad064e) (w 0x16000800300a2 0x82004c00909a9 0x119c002827f009a 0x241d6800b023a))) (q (w 0x61c1b7853a800b 0x3600580050012 0x2e004804d0015 0x2c00682290a05) (w 0x119c29080050012 0x5c00383dd023a 0x10006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h62 h79 h80 h94 h95 h96 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2574475 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z3122 u123 123) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R u56 Z2031 56),Z3756,(R u65 Z443 65)⟩,⟨Z788,Z2265,Z4041,Z788⟩,⟨Z1182,(R u56 Z2652 56),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z129 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3341,(R u65 Z129 65)⟩,⟨(R u79 Z544 79),Z2109,Z3830,(R u79 Z544 79)⟩,⟨Z963,Z2329,(R (R Z4123 u62 62) u126 126),Z963⟩,⟨Z1262,Z2745,Z1262,Z1262⟩⟩,⟨⟨Z276,(R u98 Z1838 98),Z3577,Z276⟩,⟨(R Z612 u80 80),Z2170,Z3886,(R Z612 u80 80)⟩,⟨Z1025,(R u63 (R u39 Z2399 39) 63),(R (R Z4166 u62 62) u126 126),Z1025⟩,⟨(R u82 Z1329 82),Z2922,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z378,(R u34 Z1922 34),Z3682,Z378⟩,⟨(R u79 Z659 79),Z2229,Z3934,(R u79 Z659 79)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1404,(R (R Z2991 u50 50) u62 62),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 (R u94 Z1527 94) 96),(R u63 (R u56 Z3269 56) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),Z2064,Z3763,(R u65 Z450 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2273,Z4054,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1210 96),Z2682,(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z175,(R u39 Z1764 39),Z3495,Z175⟩,⟨(R u79 Z550 79),Z2117,Z3847,(R u79 Z550 79)⟩,⟨Z970,Z2359,Z4131,Z970⟩,⟨Z1277,(R u56 Z2757 56),Z1277,Z1277⟩⟩,⟨⟨Z300,(R u39 Z1854 39),Z3593,Z300⟩,⟨(R Z617 u80 80),(R Z2195 u59 59),Z3902,(R Z617 u80 80)⟩,⟨Z1038,Z2459,Z1038,Z1038⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2935 u59 59) u61 61),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z389,(R u98 Z1943 98),Z3697,Z389⟩,⟨Z669,Z2249,Z3944,Z669⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2615 u55 55) u59 59),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u96 Z1427 96),(R (R Z3017 u114 114) u126 126),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 (R u94 Z1540 94) 96),Z3318,(R u1 Z101 1)⟩,⟨(R Z509 u66 66),Z2080,Z3789,(R Z509 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2299 u61 61),Z4060,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1222 96),Z2710,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1795 u97 97) u103 103),Z3539,(R u1 Z207 1)⟩,⟨(R u79 Z556 79),(R u98 Z2145 98),Z3866,(R u79 Z556 79)⟩,⟨(R u82 Z998 82),(R Z2378 u126 126),Z4138,(R u82 Z998 82)⟩,⟨(R Z1286 u81 81),(R u127 (R u119 Z2850 119) 127),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u39 Z319 39),(R Z1877 u33 33),Z3613,(R u39 Z319 39)⟩,⟨Z638,(R (R Z2217 u111 111) u123 123),Z3913,Z638⟩,⟨Z1069,(R (R (R Z2484 u80 80) u111 111) u128 128),Z1069,Z1069⟩,⟨Z1375,Z2948,Z1375,Z1375⟩⟩,⟨⟨(R Z404 u80 80),(R (R u39 Z1979 39) u55 55),Z3721,(R Z404 u80 80)⟩,⟨(R u94 Z716 94),Z2254,Z3952,(R u94 Z716 94)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2623,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u96 Z1437 96),(R Z3093 u59 59),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3333,(R u65 Z125 65)⟩,⟨Z528,Z2096,Z3806,Z528⟩,⟨Z935,(R (R Z2323 u111 111) u125 125),Z4115,Z935⟩,⟨Z1236,(R (R Z2726 u55 55) u61 61),Z1236,Z1236⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1827 98),Z3553,(R u65 Z232 65)⟩,⟨Z588,(R u98 Z2157 98),Z3882,Z588⟩,⟨(R u82 Z1009 82),(R u63 Z2388 63),Z4156,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R u56 (R Z2882 u55 55) 56),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1901 u97 97) u103 103),Z3639,(R u79 Z334 79)⟩,⟨(R u79 Z648 79),(R (R Z2222 u111 111) u123 123),Z3924,(R u79 Z648 79)⟩,⟨Z1076,Z2499,Z1076,Z1076⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z426 1),Z2011,Z3733,(R u1 Z426 1)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2258,Z4025,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u119 Z1162 119),Z2636,(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨Z1447,Z3117,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1473 u31 31) u61 61),(R Z3123 u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z446 65),Z2052,Z3758,(R u65 Z446 65)⟩,⟨Z790,Z2266,Z4044,Z790⟩,⟨(R u56 Z1186 56),(R u56 Z2664 56),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1746,Z3392,(R u65 Z130 65)⟩,⟨(R u79 Z545 79),(R Z2112 u97 97),Z3831,(R u79 Z545 79)⟩,⟨(R Z964 u81 81),Z2333,Z4124,(R Z964 u81 81)⟩,⟨Z1265,(R Z2751 u125 125),Z1265,Z1265⟩⟩,⟨⟨Z282,(R u98 Z1839 98),Z3578,Z282⟩,⟨(R Z613 u80 80),Z2179,Z3895,(R Z613 u80 80)⟩,⟨Z1027,Z2435,(R (R Z4167 u62 62) u126 126),Z1027⟩,⟨(R u94 (R u82 Z1331 82) 94),Z2932,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z383,(R u98 Z1932 98),Z3683,Z383⟩,⟨(R u79 Z660 79),Z2230,Z3935,(R u79 Z660 79)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u96 Z1421 96),Z2994,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u94 Z1528 94) 96),(R u63 Z3270 63),Z88⟩,⟨(R u65 Z452 65),Z2067,Z3765,(R u65 Z452 65)⟩,⟨(R u82 Z906 82),Z2275,Z4055,(R u82 Z906 82)⟩,⟨Z1211,(R (R Z2696 u114 114) u120 120),Z1211,Z1211⟩⟩,⟨⟨(R Z190 u66 66),Z1780,Z3496,(R Z190 u66 66)⟩,⟨(R u79 Z551 79),(R u34 Z2122 34),Z3858,(R u79 Z551 79)⟩,⟨(R u18 Z972 18),Z2368,(R (R Z4132 u62 62) u126 126),(R u18 Z972 18)⟩,⟨Z1280,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1280,Z1280⟩⟩,⟨⟨(R u39 Z307 39),(R u39 Z1866 39),Z3594,(R u39 Z307 39)⟩,⟨Z618,(R Z2196 u59 59),Z3908,Z618⟩,⟨Z1039,Z2460,Z1039,Z1039⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2938 u59 59) u61 61),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1944 98),Z3716,(R Z400 u80 80)⟩,⟨Z671,Z2250,Z3945,Z671⟩,⟨Z1129,(R (R Z2616 u55 55) u59 59),Z1129,Z1129⟩,⟨Z1429,Z3071,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u94 Z1551 94) u126 126),Z3325,(R u65 Z115 65)⟩,⟨(R Z510 u66 66),(R Z2086 u33 33),Z3799,(R Z510 u66 66)⟩,⟨Z917,(R Z2300 u61 61),Z4063,Z917⟩,⟨(R u96 Z1225 96),(R (R Z2721 u55 55) u61 61),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z221 65),Z1799,Z3540,(R u65 Z221 65)⟩,⟨(R u79 Z557 79),(R u98 Z2148 98),Z3875,(R u79 Z557 79)⟩,⟨(R u82 Z1000 82),(R Z2379 u126 126),Z4139,(R u82 Z1000 82)⟩,⟨Z1288,(R (R u119 (R Z2855 u103 103) 119) u120 120),Z1288,Z1288⟩⟩,⟨⟨(R u79 Z328 79),Z1886,Z3620,(R u79 Z328 79)⟩,⟨(R u79 Z645 79),(R Z2218 u111 111),Z3916,(R u79 Z645 79)⟩,⟨(R Z1070 u81 81),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1388 u95 95),Z2958,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R Z405 u80 80),(R (R u39 Z1982 39) u55 55),Z3722,(R Z405 u80 80)⟩,⟨(R Z719 u80 80),Z2255,Z3956,(R Z719 u80 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u119 Z2627 119),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u96 Z1438 96),(R Z3094 u59 59),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1735 98),Z3335,(R u65 Z126 65)⟩,⟨Z532,Z2102,Z3808,Z532⟩,⟨Z948,(R (R Z2325 u111 111) u125 125),Z4118,Z948⟩,⟨Z1247,(R u119 Z2738 119),Z1247,Z1247⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1828 98),Z3572,(R u65 Z233 65)⟩,⟨Z590,(R u98 Z2158 98),Z3883,Z590⟩,⟨(R u82 Z1010 82),(R u63 (R u39 Z2390 39) 63),(R (R Z4157 u62 62) u126 126),(R u82 Z1010 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R u56 (R Z2883 u55 55) 56),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R u79 Z340 79),Z1905,Z3641,(R u79 Z340 79)⟩,⟨(R u79 Z656 79),Z2223,Z3929,(R u79 Z656 79)⟩,⟨(R u18 Z1083 18),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2962 u123 123),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u56 (R u39 Z2019 39) 56),Z3735,(R u65 Z434 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2259,(R (R Z4033 u62 62) u126 126),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u119 Z1165 119),(R u119 Z2639 119),(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨Z1464,(R (R Z3118 u123 123) u128 128),Z1464,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z1479 94),(R u63 Z3235 63),(R u65 Z25 65)⟩,⟨(R u65 Z447 65),Z2055,Z3760,(R u65 Z447 65)⟩,⟨Z792,Z2267,Z4048,Z792⟩,⟨(R u56 Z1189 56),(R Z2671 u50 50),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z146,(R u39 Z1751 39),Z3432,Z146⟩,⟨Z547,(R Z2114 u97 97),Z3835,Z547⟩,⟨(R Z966 u81 81),Z2356,Z4127,(R Z966 u81 81)⟩,⟨Z1268,Z2753,Z1268,Z1268⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1840 98),Z3579,(R Z296 u66 66)⟩,⟨(R Z614 u80 80),(R Z2191 u59 59),Z3896,(R Z614 u80 80)⟩,⟨Z1032,Z2456,Z1032,Z1032⟩,⟨(R u94 (R u82 Z1332 82) 94),(R (R Z2933 u59 59) u61 61),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z385,(R u98 Z1936 98),Z3684,Z385⟩,⟨Z663,Z2233,Z3938,Z663⟩,⟨(R u82 Z1114 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u96 Z1425 96),Z2995,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 (R u94 Z1529 94) 96),(R u63 (R u56 Z3272 56) 63),(R u1 Z99 1)⟩,⟨Z460,Z2068,Z3774,Z460⟩,⟨(R u82 Z907 82),Z2276,Z4056,(R u82 Z907 82)⟩,⟨(R u96 Z1213 96),(R (R Z2699 u114 114) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R Z191 u66 66),Z1792,Z3536,(R Z191 u66 66)⟩,⟨Z554,(R u34 Z2128 34),Z3861,Z554⟩,⟨(R u18 Z985 18),Z2370,Z4135,(R u18 Z985 18)⟩,⟨(R Z1282 u81 81),(R u127 (R u119 Z2843 119) 127),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R u39 Z1867 39),Z3595,(R u39 Z310 39)⟩,⟨Z628,Z2200,Z3909,Z628⟩,⟨Z1043,Z2472,Z1043,Z1043⟩,⟨(R (R Z1367 u31 31) u59 59),Z2946,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1948 98),Z3718,(R Z401 u80 80)⟩,⟨(R u94 Z703 94),Z2252,Z3950,(R u94 Z703 94)⟩,⟨Z1141,(R (R Z2619 u55 55) u59 59),Z1141,Z1141⟩,⟨(R u96 Z1432 96),Z3086,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 (R u94 Z1643 94) 96),Z3327,(R u65 Z116 65)⟩,⟨Z512,Z2091,Z3800,Z512⟩,⟨Z922,(R Z2302 u61 61),(R (R Z4064 u62 62) u126 126),Z922⟩,⟨(R Z1231 u120 120),(R (R Z2722 u55 55) u61 61),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1810 34),Z3542,(R u65 Z225 65)⟩,⟨Z558,(R u98 Z2151 98),Z3880,Z558⟩,⟨(R u82 Z1007 82),(R Z2380 u126 126),(R (R Z4140 u62 62) u126 126),(R u82 Z1007 82)⟩,⟨(R u18 Z1297 18),(R u56 Z2873 56),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z331 79),Z1887,Z3632,(R u79 Z331 79)⟩,⟨(R u79 Z646 79),(R (R Z2219 u111 111) u123 123),(R (R Z3917 u62 62) u126 126),(R u79 Z646 79)⟩,⟨(R Z1072 u81 81),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z406,(R (R u39 Z1983 39) u55 55),Z3724,Z406⟩,⟨(R u79 Z761 79),Z2256,Z3959,(R u79 Z761 79)⟩,⟨Z1158,(R u119 Z2632 119),Z1158,Z1158⟩,⟨(R u96 Z1439 96),(R Z3096 u59 59),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1736 98),Z3337,(R u65 Z127 65)⟩,⟨(R u79 Z539 79),Z2103,Z3823,(R u79 Z539 79)⟩,⟨Z952,(R (R Z2326 u111 111) u125 125),Z4119,Z952⟩,⟨Z1248,(R u119 Z2739 119),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1836 98),Z3574,(R u65 Z237 65)⟩,⟨Z599,(R u98 Z2160 98),Z3884,Z599⟩,⟨(R u82 Z1011 82),(R u63 Z2394 63),Z4160,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),(R u56 (R Z2884 u55 55) 56),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1910 34),Z3661,(R u79 Z343 79)⟩,⟨(R u79 Z657 79),Z2224,Z3930,(R u79 Z657 79)⟩,⟨(R u18 Z1089 18),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1394,(R (R Z2964 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z437 65),(R u39 Z2020 39),Z3738,(R u65 Z437 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2261,Z4034,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u119 Z1171 119),(R Z2644 u123 123),(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z3119 u123 123) u128 128),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1499 u95 95) u125 125),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R (R Z2060 u103 103) u120 120),Z3762,(R u65 Z449 65)⟩,⟨Z795,Z2268,(R (R Z4049 u62 62) u126 126),Z795⟩,⟨(R u56 Z1192 56),Z2681,(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z159,(R u39 Z1763 39),Z3488,Z159⟩,⟨Z548,(R Z2115 u97 97),Z3837,Z548⟩,⟨(R Z967 u81 81),Z2357,Z4128,(R Z967 u81 81)⟩,⟨Z1274,(R u56 Z2756 56),Z1274,Z1274⟩⟩,⟨⟨(R Z298 u66 66),Z1852,Z3591,(R Z298 u66 66)⟩,⟨(R Z616 u80 80),(R Z2193 u59 59),Z3901,(R Z616 u80 80)⟩,⟨Z1037,Z2458,Z1037,Z1037⟩,⟨Z1341,(R (R Z2934 u59 59) u61 61),Z1341,Z1341⟩⟩,⟨⟨Z386,(R u98 Z1942 98),Z3686,Z386⟩,⟨Z664,Z2242,(R (R Z3939 u62 62) u126 126),Z664⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2594,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u96 Z1426 96),(R (R Z3016 u114 114) u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 (R u94 Z1538 94) 96),Z3317,(R u1 Z100 1)⟩,⟨Z472,Z2076,Z3787,Z472⟩,⟨(R u82 Z910 82),(R Z2297 u61 61),Z4059,(R u82 Z910 82)⟩,⟨(R u96 Z1216 96),Z2700,(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1794 u97 97) u103 103),Z3538,(R u1 Z205 1)⟩,⟨(R u79 Z555 79),(R u34 Z2134 34),Z3864,(R u79 Z555 79)⟩,⟨(R u82 Z997 82),(R Z2376 u126 126),Z4136,(R u82 Z997 82)⟩,⟨(R Z1285 u81 81),(R u127 (R u119 Z2847 119) 127),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u39 Z316 39),(R u39 Z1868 39),Z3596,(R u39 Z316 39)⟩,⟨Z637,Z2205,Z3912,Z637⟩,⟨Z1063,(R (R Z2482 u111 111) u128 128),Z1063,Z1063⟩,⟨Z1370,Z2947,Z1370,Z1370⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1949 98),Z3719,(R Z403 u80 80)⟩,⟨Z704,Z2253,Z3951,Z704⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2620 u55 55) u59 59),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u96 Z1433 96),(R Z3092 u59 59),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3328,(R u65 Z117 65)⟩,⟨Z522,Z2093,Z3803,Z522⟩,⟨Z934,Z2309,Z4114,Z934⟩,⟨Z1235,(R (R Z2724 u55 55) u61 61),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1826 98),Z3543,(R u65 Z231 65)⟩,⟨Z562,(R u98 Z2154 98),Z3881,Z562⟩,⟨(R u82 Z1008 82),(R Z2381 u126 126),Z4153,(R u82 Z1008 82)⟩,⟨(R u18 Z1303 18),(R u56 Z2874 56),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z332,Z1898,Z3637,Z332⟩,⟨(R u79 Z647 79),(R (R Z2221 u111 111) u123 123),Z3918,(R u79 Z647 79)⟩,⟨(R Z1074 u81 81),Z2488,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R (R u39 Z1984 39) u55 55),Z3725,(R u1 Z423 1)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2257,(R (R Z3960 u62 62) u126 126),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1161,(R u119 Z2633 119),Z1161,Z1161⟩,⟨Z1444,Z3113,Z1444,Z1444⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1739 98),Z3339,(R u65 Z128 65)⟩,⟨(R u79 Z543 79),Z2106,Z3826,(R u79 Z543 79)⟩,⟨Z961,(R (R Z2328 u111 111) u125 125),Z4122,Z961⟩,⟨(R Z1259 u17 17),(R u119 Z2742 119),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1837 98),Z3575,(R u65 Z238 65)⟩,⟨Z611,(R u98 Z2161 98),Z3885,Z611⟩,⟨Z1023,(R u63 (R u39 Z2396 39) 63),(R (R Z4161 u62 62) u126 126),Z1023⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2912,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨(R Z349 u103 103),(R u34 Z1916 34),Z3680,(R Z349 u103 103)⟩,⟨(R u79 Z658 79),Z2228,Z3931,(R u79 Z658 79)⟩,⟨(R u82 Z1103 82),Z2525,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1397,Z2965,Z1397,Z1397⟩⟩,⟨⟨(R u65 Z440 65),(R u56 (R u39 Z2021 39) 56),Z3739,(R u65 Z440 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2262,Z4040,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),Z2647,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z3120 u123 123) u128 128),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
