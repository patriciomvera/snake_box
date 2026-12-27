import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2573743 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128655075131446) (lf 141838208024582) (lf 141838208024582)) (lf 102816082649227) (lf 1089990970954121427) (lf 139104664576213)) (node (lf 783705509597364358) (lf 106114751733905) (lf 12765570287955625001034) (lf 3424531)) (node (lf 963870385950048390) (lf 66524816023607) (lf 1612345848116068390) (lf 3342663)) (node (lf 12953329821) (lf 127008023044231) (lf 13429788191944845393964) (lf 3391869))) (node (node (node (lf 11208351879) (lf 119859653066816) (lf 11208351879) (lf 11208351879)) (lf 11611234445) (lf 14832836821) (lf 13872528070710125068344)) (node (lf 5570256915) (lf 11289920813158069854226) (lf 12839352759550854397980) (lf 3227941)) (node (lf 50029725442067) (lf 1414163272303001642) (lf 62129454243881) (lf 3539291)) (node (lf 30239724199943) (lf 15638012041) (lf 16175194343) (lf 100065222246416))) (node (node (node (lf 1006739467) (lf 126458199326806) (lf 1006739467) (lf 1006739467)) (lf 131403519221931) (lf 118211661586583) (lf 139104664527069)) (node (lf 10182981059645284720658) (lf 1482805) (lf 139103053652125) (lf 3211569)) (node (lf 120409073868939) (lf 68723570860085) (lf 1117024664621465768) (lf 3391851)) (node (lf 127005875298439) (lf 5167996941) (lf 132507124990128) (lf 117657945423896))) (node (node (node (lf 42333143965709) (lf 138553901154406) (lf 42333143965709) (lf 42333143965709)) (lf 35737416605713) (lf 16711885015) (lf 14167680481138641338432)) (node (lf 47832446984211) (lf 1396146674501828646) (lf 14899970208) (lf 3277117)) (node (lf 990879889489084564) (lf 1441222253865271344) (lf 131407411962027) (lf 3473779)) (node (lf 15637749897) (lf 63227757764691) (lf 134156727763122) (lf 128653330300956)))) (node (node (node (node (lf 9799024774) (lf 105565599039546) (lf 9799024774) (lf 9799024774)) (lf 837765199746654346) (lf 1744981) (lf 139104933028021)) (node (lf 1187857) (lf 7084346957107568115856) (lf 121510733439179) (lf 3375389)) (node (lf 119307280507029) (lf 35737953542169) (lf 131407277777063) (lf 3244369)) (node (lf 12953329809) (lf 126458200121478) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 13356032135) (lf 133053792796736) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 16443416725) (lf 16712106216)) (node (lf 10403094675) (lf 133602945179827) (lf 14832853149) (lf 3162407)) (node (lf 6107127827) (lf 102816351084699) (lf 66528037642281) (lf 3162467)) (node (lf 10846928735012546469894) (lf 58829979607051) (lf 16040911023) (lf 119856431841296))) (node (node (node (lf 2885902347) (lf 136353804124246) (lf 2885902347) (lf 2885902347)) (lf 1071953480082866342) (lf 999917878962176150) (lf 16980476124)) (node (lf 99516339658901) (lf 4094107701) (lf 778331) (lf 3359031)) (node (lf 981886983818403978) (lf 68723839311925) (lf 1925227) (lf 3178861)) (node (lf 1035927981128999046) (lf 14832738507) (lf 64329148555315) (lf 131951596797976))) (node (node (node (lf 918820095555379338) (lf 138554169589866) (lf 918820095555379338) (lf 918820095555379338)) (lf 62126769446929) (lf 136903762043033) (lf 3260675)) (node (lf 47832446984199) (lf 100617327796375) (lf 63229100089443) (lf 3408193)) (node (lf 1812127759) (lf 12953452704) (lf 1071986469458493610) (lf 3277173)) (node (lf 58827026571307) (lf 50033618214931) (lf 68727597867123) (lf 138548935098396)))) (node (node (node (node (lf 4764852231) (lf 126456320278586) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 6241853525) (lf 1135041812513849524)) (node (lf 792713258540826760) (lf 63225610018867) (lf 999920078253867210) (lf 3359007)) (node (lf 972861642219094152) (lf 66524816023577) (lf 131407143297191) (lf 3408215)) (node (lf 1417385) (lf 7047028807) (lf 139104396091597) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 1785946) (lf 110511187370119) (lf 110511187370119)) (lf 26941189349391) (lf 47834326425623) (lf 2072701)) (node (lf 12013723795) (lf 102816619585683) (lf 121510733389981) (lf 3244331)) (node (lf 50031738707987) (lf 12550750362) (lf 132506789404873) (lf 3424615)) (node (lf 96218610196615) (lf 129206375243915) (lf 7584194609) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (lf 1450033) (lf 66526426882133) (lf 1958111)) (node (lf 1237015) (lf 12148170901) (lf 14967070935) (lf 3506487)) (node (lf 10478164980977407000588) (lf 95507501207548606221221916) (lf 1630362445917470762) (lf 3375473)) (node (lf 7046766631) (lf 14832738445) (lf 1666395641519685682) (lf 95667980976156))) (node (node (node (lf 1140973579) (lf 136355683172466) (lf 1140973579) (lf 1140973579)) (lf 106114751783081) (lf 16711885001) (lf 3350935)) (node (lf 118207768879239) (lf 100617260679318) (lf 15705358563) (lf 3547567)) (node (lf 157236471218190) (lf 1745097) (lf 68727060930667) (lf 3375481)) (node (lf 58827026554891) (lf 133605092925651) (lf 68727597867093) (lf 131953073193006)))) (node (node (node (node (lf 10134560903) (lf 136351925076026) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 14564368595) (lf 66528306077753)) (node (lf 1812127763) (lf 63225878470707) (lf 999919527894007962) (lf 3490079)) (node (lf 1946378259) (lf 33539064487963) (lf 1071984270166769830) (lf 3359067)) (node (lf 1368103) (lf 15638012103) (lf 1080994218401956012) (lf 3277185))) (node (node (node (lf 756688309946753158) (lf 1982578) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360113478899417102) (lf 12617996332616565440534) (lf 14020102025498824900700)) (node (lf 14161436819) (lf 837769598330101906) (lf 16980353229) (lf 3408175)) (node (lf 102814874558603) (lf 35738222026797) (lf 136905372803273) (lf 3211625)) (node (lf 127004935774343) (lf 1679437) (lf 132507192107185) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 62125695688745) (lf 14564384981) (lf 8658067521)) (node (lf 5838675991) (lf 1499191) (lf 14832836769) (lf 3391803)) (node (lf 121506840682651) (lf 35738222010417) (lf 131407546245291) (lf 3482023)) (node (lf 11879653543) (lf 7583899665) (lf 134706483585203) (lf 1277980))) (node (node (lf 3154239499) (lf 132503030849681) (lf 9150562459341049888920) (lf 3547567)) (node (lf 819738705199775878) (lf 31339772813337) (lf 57731273482279) (lf 3293509)) (node (lf 106113677893785) (lf 1468220762355195910) (lf 68726792478765) (lf 3539321)) (node (lf 102816082665643) (lf 133605361377491) (lf 13724936103172250435636) (lf 1490998))))) (node (node (node (node (node (lf 1138823) (lf 131953610063926) (lf 1138823) (lf 1138823)) (lf 129205167055019) (lf 981902380739747986) (lf 139104664576181)) (node (lf 79174434898054) (lf 132504104607913) (lf 12765570287955625000986) (lf 3178773)) (node (lf 1253401) (lf 31339772715033) (lf 1612345298024710182) (lf 3162443)) (node (lf 106113677861009) (lf 126458200129735) (lf 13429788193594314162220) (lf 3416479))) (node (node (node (lf 13355835527) (lf 126456722931776) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 16443449557) (lf 13872528070709319761976)) (node (lf 5570453523) (lf 11289920815357093109778) (lf 14832853205) (lf 3260709)) (node (lf 50029725442059) (lf 1414163272303001626) (lf 66527500755017) (lf 3342685)) (node (lf 56628540203047) (lf 1044953874296258696) (lf 16175194287) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 128657222615126) (lf 1812062219) (lf 1812062219)) (lf 131403519221927) (lf 122609976533143) (lf 139104597410012)) (node (lf 86321931657363) (lf 3825639475) (lf 9298154428528259072156) (lf 3162419)) (node (lf 837755303000948874) (lf 68723570860077) (lf 1080992019110232232) (lf 3441003)) (node (lf 819750800968704134) (lf 761933) (lf 132507124957360) (lf 119856968712216))) (node (node (node (lf 9887797121270329483274) (lf 131957099724906) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446957) (lf 14564384921) (lf 3162371)) (node (lf 3691175943) (lf 1396146674501828630) (lf 14899937440) (lf 3326269)) (node (lf 990879889489084556) (lf 1581232) (lf 131407411765419) (lf 3506547)) (node (lf 1044931881915957384) (lf 63228026200147) (lf 1099011914909499570) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 1523770) (lf 1105927) (lf 1105927)) (lf 1053937981860438154) (lf 5973385299) (lf 136905641074869)) (node (lf 26939175854093) (lf 8855234388183685070992) (lf 121510733439131) (lf 3391773)) (node (lf 720660063086346376) (lf 66524816023605) (lf 128108608413863) (lf 3342673)) (node (lf 864779649611399312) (lf 1646665) (lf 139104127639757) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 136352327729216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1062946280693907596) (lf 9003002018649834406036) (lf 16712106200)) (node (lf 12013707411) (lf 102816485367955) (lf 139103053766869) (lf 3211559)) (node (lf 3959644171) (lf 102816283967642) (lf 13282196222757367775272) (lf 3309923)) (node (lf 10847144907794660253702) (lf 1486246156249423882) (lf 1080995317913796782) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 138552827412566) (lf 5033385995) (lf 5033385995)) (lf 1071953480082866318) (lf 999917878962077846) (lf 139104597410012)) (node (lf 117108525703317) (lf 7852204085) (lf 778327) (lf 3408183)) (node (lf 981886983751221386) (lf 35738221912093) (lf 59930564976683) (lf 3244397)) (node (lf 1384489) (lf 15906480331) (lf 64329148424243) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 133057014022256) (lf 918828891648401546) (lf 918828891648401546)) (lf 91882494582086001678942224) (lf 16711885013) (lf 3285391)) (node (lf 100615582834835) (lf 100617260679318) (lf 194620672491619) (lf 3440961)) (node (lf 157231907782670) (lf 696397) (lf 1062978719843958954) (lf 3309941)) (node (lf 58827831877675) (lf 63227757748243) (lf 66528306159701) (lf 100067235512366)))) (node (node (node (node (lf 2617434119) (lf 128655343566906) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 7852466261) (lf 1135043461982617780)) (node (lf 792721505079378060) (lf 63225878454323) (lf 999920078253867162) (lf 3408159)) (node (lf 972865490711134344) (lf 94300641405253634983526424) (lf 1071984270166999238) (lf 3424599)) (node (lf 1482921) (lf 729161) (lf 139104396091565) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 1884262) (lf 92919001391241) (lf 92919001391241)) (lf 26941189316623) (lf 12617996333166656897094) (lf 68727329366077)) (node (lf 14161207443) (lf 133603213631667) (lf 139103053766813) (lf 3309867)) (node (lf 50031738707979) (lf 102816283967642) (lf 132506789404841) (lf 3457383)) (node (lf 127005338443943) (lf 129207314768011) (lf 8657969257) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 133055537627226) (lf 13624254603) (lf 13624254603)) (lf 35737416622125) (lf 66526426882121) (lf 1949918)) (node (lf 1677910035) (lf 16443154611) (lf 14967087321) (lf 3522871)) (node (lf 10478164998020038606868) (lf 95509714830349899919687724) (lf 1630362445917274154) (lf 3408241)) (node (lf 3825606697) (lf 15906480269) (lf 1666395090623021106) (lf 100066027552796))) (node (node (node (lf 1140973575) (lf 138554706460786) (lf 1140973575) (lf 1140973575)) (lf 132503030849705) (lf 14564270233) (lf 3449251)) (node (lf 118209782161559) (lf 12282282134) (lf 16242229475) (lf 3178821)) (node (lf 157236471185422) (lf 1745101) (lf 62129722712141) (lf 3424633)) (node (lf 10994520702001000833034) (lf 133605361361107) (lf 68727597867061) (lf 136351119769646)))) (node (node (node (node (lf 11208302727) (lf 138550948364346) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 14832804051) (lf 66527500640313)) (node (lf 3422740499) (lf 63225610002451) (lf 1810525) (lf 3522847)) (node (lf 1946378251) (lf 33539064422427) (lf 1071983720075411622) (lf 3391835)) (node (lf 30239724216359) (lf 13490512009) (lf 1135037413930401964) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 2031736) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899384334) (lf 122610110882003) (lf 14020102025498824900668)) (node (lf 7748434236364146507923) (lf 1089973376620331187) (lf 14832738461) (lf 3457327)) (node (lf 120407060603019) (lf 35738222026781) (lf 136905372803241) (lf 3309929)) (node (lf 100617059360903) (lf 630859) (lf 132507192074417) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 35737416622097) (lf 136903762043093) (lf 8658034801)) (node (lf 47832447000599) (lf 31339772796967) (lf 14899970264) (lf 3506491)) (node (lf 121506572230805) (lf 11806492703664571351088) (lf 130307900334283) (lf 3359091)) (node (lf 11342766217) (lf 184723054329872) (lf 133605898215603) (lf 117658213859356))) (node (node (lf 3154239495) (lf 106114751766673) (lf 51133398278171) (lf 3383707)) (node (lf 963853893275631750) (lf 66524279136309) (lf 56631493189671) (lf 3342661)) (node (lf 10805813401) (lf 1468229558448218118) (lf 68727060930637) (lf 3187075)) (node (lf 129204361732267) (lf 120410953375891) (lf 139104933028083) (lf 117659958689846))))) (node (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 129204361715851) (lf 1089988771796639890) (lf 134706483601589)) (node (lf 95667176464522) (lf 132503030800529) (lf 12765570287955624935450) (lf 3227925)) (node (lf 10330573028832560988180) (lf 66524279136297) (lf 131407277777123) (lf 3342667)) (node (lf 10805780625) (lf 117661167575174) (lf 139104396091627) (lf 3441021))) (node (node (node (lf 11208417415) (lf 128655746220096) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 16443482325) (lf 136905641238745)) (node (lf 82814444134824463330082835) (lf 102816619602099) (lf 14832853197) (lf 3309861)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 66527500754985) (lf 3318163)) (node (lf 56628003266567) (lf 1663051) (lf 16040943847) (lf 105562780467216))) (node (node (node (lf 2885804043) (lf 131955757547606) (lf 2885804043) (lf 2885804043)) (lf 131403384971431) (lf 999917878962176198) (lf 16980541676)) (node (lf 99516071190675) (lf 4094074931) (lf 1826911) (lf 3277107)) (node (lf 981870491076804746) (lf 68723570860061) (lf 1117020816129196200) (lf 3457387)) (node (lf 1035927981531660455) (lf 893005) (lf 132506990739632) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 133056611369066) (lf 86321394720907) (lf 86321394720907)) (lf 35737416572945) (lf 136903762043081) (lf 3187075)) (node (lf 5838659591) (lf 1396146674501730326) (lf 14765719712) (lf 3350935)) (node (lf 990878240020267148) (lf 1581216) (lf 1071986469458690250) (lf 3539315)) (node (lf 1400875) (lf 63227623530515) (lf 133605831098546) (lf 133051376877596)))) (node (node (node (node (lf 1543626759) (lf 117660227125306) (lf 1543626759) (lf 1543626759)) (lf 1053944578930204810) (lf 6241820755) (lf 1135043461982863540)) (node (lf 88520417992845) (lf 1466419) (lf 121510733373595) (lf 3490077)) (node (lf 7969714099905612644488) (lf 35737953443865) (lf 131407143526599) (lf 3293523)) (node (lf 368681) (lf 598087) (lf 139104127639725) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 138551351017536) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 1761367) (lf 136905574121688)) (node (lf 14161191059) (lf 133603213615283) (lf 121510733455517) (lf 3309863)) (node (lf 6107127819) (lf 12550815914) (lf 13282196226605859799080) (lf 3342691)) (node (lf 10847144912192706764806) (lf 129207314784459) (lf 1974385) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 126458467762266) (lf 5033517067) (lf 5033517067)) (lf 1071953480082833550) (lf 999917328870719638) (lf 1056863)) (node (lf 954862087250813074) (lf 4094074901) (lf 1827035) (lf 3424567)) (node (lf 1286173) (lf 68723839311917) (lf 58830516477995) (lf 3342701)) (node (lf 3288670247) (lf 13758980237) (lf 1666395641519816786) (lf 136349643374616))) (node (node (node (lf 918828892453707914) (lf 136355548954736) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783085) (lf 14564368537) (lf 3293443)) (node (lf 118207768879251) (lf 12282380454) (lf 194621209362531) (lf 3473729)) (node (lf 1288081172219478030) (lf 178126521466952) (lf 1071985919098699946) (lf 3342709)) (node (lf 32438747488267) (lf 12470404365078758055954) (lf 66528306159669) (lf 105564793733166)))) (node (node (node (node (lf 4764917767) (lf 131953878499386) (lf 4764917767) (lf 4764917767)) (lf 3020251149) (lf 7852499029) (lf 2039929)) (node (lf 792721505079378056) (lf 63225475784723) (lf 999920078253801626) (lf 3440927)) (node (lf 972865490711117960) (lf 1531963) (lf 1071984270166999206) (lf 3490135)) (node (lf 1482925) (lf 860233) (lf 132507057627309) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 1917034) (lf 110511187435657) (lf 110511187435657)) (lf 25841409253391) (lf 12617996333166656897046) (lf 68727329235005)) (node (lf 12013756563) (lf 133602945163411) (lf 16980353237) (lf 3326251)) (node (lf 102814874558611) (lf 102816283967642) (lf 136904835915977) (lf 3539303)) (node (lf 100616656707719) (lf 119860459298954) (lf 7584161841) (lf 138548129792016))) (node (node (node (lf 10403045515) (lf 136354072559706) (lf 10403045515) (lf 10403045515)) (lf 62125695688749) (lf 66526426882073) (lf 8658067577)) (node (lf 1677910023) (lf 16443154581) (lf 14967087265) (lf 3211577)) (node (lf 10478164998020038606860) (lf 95509714816837451367415836) (lf 1630361895557480490) (lf 3441009)) (node (lf 7046832169) (lf 1062970472097464460) (lf 134706483716307) (lf 102265050841116))) (node (node (node (lf 25839664226311) (lf 138555109113976) (lf 25839664226311) (lf 25839664226311)) (lf 106114751783057) (lf 16711884953) (lf 3482023)) (node (lf 118209782145171) (lf 100617260679318) (lf 16242262243) (lf 3195205)) (node (lf 1288081172219478030) (lf 14228750536) (lf 62129722712109) (lf 3449251)) (node (lf 10994736874783114616842) (lf 120410819158163) (lf 13724918087124272185396) (lf 102266795671606)))) (node (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 16443416787) (lf 13872528070710125199448)) (node (lf 5570224147) (lf 63225878437907) (lf 68725718605853) (lf 3178789)) (node (lf 3959660571) (lf 32439015923739) (lf 1908841) (lf 3440987)) (node (lf 56628003282983) (lf 15638143177) (lf 1135039063399170220) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 2064508) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360112928808026126) (lf 119311441748167) (lf 14020102025498824769596)) (node (lf 15944596496403) (lf 1089971177462849682) (lf 16980353181) (lf 3506479)) (node (lf 120409073885339) (lf 68723839311931) (lf 132506789159081) (lf 3342697)) (node (lf 127005875364007) (lf 6241755211) (lf 132507057856689) (lf 105563317338136))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 62126769446959) (lf 119311441764505) (lf 8658034753)) (node (lf 3691175955) (lf 31339772796951) (lf 122060556402848) (lf 3522875)) (node (lf 121506572230797) (lf 1441222253865304120) (lf 130307900334251) (lf 3391859)) (node (lf 15637749927) (lf 1728595) (lf 134156727894226) (lf 119857237147676))) (node (node (lf 9961448974183116652550) (lf 132504104607917) (lf 51133398212635) (lf 3244301)) (node (lf 963870386017198226) (lf 35737953558569) (lf 1612345848116297798) (lf 3162439)) (node (lf 106113677893777) (lf 127008023060679) (lf 68727060930605) (lf 3219847)) (node (lf 102815948431499) (lf 133605092909203) (lf 136905641320661) (lf 119858981978166))))) (node (node (node (node (node (lf 1204363) (lf 138550679928886) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 1089990970819895442) (lf 139104933028053)) (node (lf 95667176464518) (lf 132504104607889) (lf 12765570287405265141786) (lf 3424537)) (node (lf 10330573028832560988168) (lf 66524279136281) (lf 128108608643271) (lf 3178833)) (node (lf 12953329817) (lf 126457260597382) (lf 132507057873101) (lf 3473789))) (node (node (node (lf 13355901063) (lf 131954281152576) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 14832803989) (lf 136905574121688)) (node (lf 10134659219) (lf 100617462112403) (lf 16980353243) (lf 3326245)) (node (lf 3959644179) (lf 1414162721943142426) (lf 66528037642313) (lf 3514795)) (node (lf 56628540137479) (lf 58829979623499) (lf 16040943791) (lf 1179664))) (node (node (node (lf 5033287691) (lf 133055269191766) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 8191327264458147414166) (lf 16980541660)) (node (lf 99516339626131) (lf 7852171315) (lf 6376087639) (lf 3309875)) (node (lf 981886983818403986) (lf 35738221977629) (lf 1117024664621220008) (lf 3539307)) (node (lf 1035923583082487942) (lf 7315628109) (lf 1990771) (lf 128653061865496))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 119311441666201) (lf 3227907)) (node (lf 5838921751) (lf 1396146124410372118) (lf 1859683) (lf 3375425)) (node (lf 990879889489035404) (lf 12953452704) (lf 1071986469458690218) (lf 3178869)) (node (lf 32438747504683) (lf 63228026216531) (lf 2007157) (lf 136349911810076)))) (node (node (node (node (lf 2617368583) (lf 119859250413626) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 7852433491) (lf 1117027414004367540)) (node (lf 720655664502898824) (lf 32439284441139) (lf 122610245066907) (lf 3522845)) (node (lf 972865490711134356) (lf 66524816023593) (lf 127008828350631) (lf 3359063)) (node (lf 160532187676712) (lf 5973286983) (lf 130307900154029) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 1753174) (lf 40133852274697) (lf 40133852274697)) (lf 26941189349415) (lf 48934106587159) (lf 16712007896)) (node (lf 10403111059) (lf 133602810945683) (lf 139103053766861) (lf 3162411)) (node (lf 6107389979) (lf 12550815898) (lf 136905372803303) (lf 3359079)) (node (lf 100617059377319) (lf 120410282221707) (lf 62129722695729) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 128657491050586) (lf 10403029131) (lf 10403029131)) (lf 1071952929991475342) (lf 1777753) (lf 25636634718)) (node (lf 954862087519248530) (lf 7852236853) (lf 1827031) (lf 3473719)) (node (lf 10478020865789331144716) (lf 68723839311901) (lf 1630362445917470794) (lf 3285391)) (node (lf 3825541159) (lf 15906611405) (lf 1666395641519816754) (lf 138548666662936))) (node (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 132503030849709) (lf 136903762026649) (lf 3326211)) (node (lf 100615582834823) (lf 12282380438) (lf 133606435250403) (lf 3522881)) (node (lf 157236471218198) (lf 1679561) (lf 1941613) (lf 3252619)) (node (lf 58827831894059) (lf 120410953392339) (lf 68727329415221) (lf 1425454)))) (node (node (node (node (lf 4765048839) (lf 133053390143546) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 6241820693) (lf 66528306077785)) (node (lf 792721505079361672) (lf 32439284424723) (lf 990912328639266970) (lf 3473695)) (node (lf 1269787) (lf 33539064487979) (lf 1044962122311188646) (lf 3539287)) (node (lf 12081004712) (lf 14564270279) (lf 139104127393965) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 1966192) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899417126) (lf 12617996333166656798742) (lf 68726792364093)) (node (lf 14161240211) (lf 133603213598867) (lf 14832803997) (lf 3359023)) (node (lf 120407060603027) (lf 35738222026805) (lf 136904835915945) (lf 3178857)) (node (lf 127005875314855) (lf 128656552321162) (lf 13577380161132188991536) (lf 85772107743256))) (node (node (node (lf 11476787339) (lf 138553095848026) (lf 11476787339) (lf 11476787339)) (lf 35737416622121) (lf 66526426865689) (lf 8658067569)) (node (lf 3691192343) (lf 134152566751380) (lf 14967054497) (lf 3359035)) (node (lf 88521223397525) (lf 1581121) (lf 131407546245323) (lf 3457393)) (node (lf 7046897705) (lf 7583932433) (lf 134706483716275) (lf 105563585773596))) (node (node (lf 3154255887) (lf 132504104607919) (lf 136903761928345) (lf 3514795)) (node (lf 118209782145159) (lf 35737953558581) (lf 1892455) (lf 3227973)) (node (lf 88521223381137) (lf 1630279) (lf 68726792478797) (lf 3473785)) (node (lf 10994736881380184383498) (lf 133604958691475) (lf 13724936101522781667380) (lf 105565330604086)))) (node (node (node (node (lf 10134610055) (lf 117660629778496) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 14295916693) (lf 13872528070710125199416)) (node (lf 3422773267) (lf 11289668611578937106450) (lf 68725718491165) (lf 3195173)) (node (lf 6107144219) (lf 11584825526706189451290) (lf 66528037642343) (lf 3490139)) (node (lf 56628540153895) (lf 14564270217) (lf 16175194347) (lf 95667175669776))) (node (node (node (lf 900812294652559497) (lf 119861129461846) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524510375) (lf 119311441748119) (lf 14020102025498287898684)) (node (lf 46731190542357) (lf 1089973376486105234) (lf 139103053717661) (lf 3522863)) (node (lf 120409073868947) (lf 33539064504349) (lf 136904835670185) (lf 3359083)) (node (lf 127005338427527) (lf 7315497035) (lf 132507124990184) (lf 1245208))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 62125695688721) (lf 14564384969) (lf 8657969217)) (node (lf 5838659603) (lf 31339772698647) (lf 122060556402848) (lf 3244349)) (node (lf 121506840682637) (lf 1441222253865304112) (lf 130307900137643) (lf 3424627)) (node (lf 15637815465) (lf 50033618231379) (lf 134156727894194) (lf 126454307012636))) (node (node (lf 96216999387271) (lf 132503030833297) (lf 50033349713947) (lf 3244303)) (node (lf 963870386017198214) (lf 35737953558553) (lf 1612345848116297766) (lf 3211591)) (node (lf 10805813393) (lf 118210990497927) (lf 13429734148749316948012) (lf 3375485)) (node (lf 129205167038635) (lf 133605361344659) (lf 136905641320629) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fb243bc3f90889 0x1e923f6c25f04d2 0x1e7e3f6879f04ba 0x1cba3f6c0770471) (w 0x1e34348472f8f1a 0x5bc43dc6e710f3 0x21fe3c686e690fb 0x202440c12f02dd)) (q (w 0x19e4377488380ae 0x221608b832e8ddf 0x1d52443c7750ee5 0x144a3b9c7730eea) (w 0x119c1ba488989de 0x1ade3c686b688cf 0x147c30e488b8ee2 0x19ec3c5864e911b))) (q (q (w 0x22463c68770911f 0x1dc2449c78d0f15 0x1e3436b48958e5e 0x1be439286a48daf) (w 0x1cca44bc36d031e 0x226e28188998cea 0x193c449c8930ee1 0x1b2244fc88d113b)) (q (w 0x7742a348919122 0x228e3c687509143 0x1d2a34dc6790d35 0x16062c086a10ede) (w 0x8da452c203049d 0x6ec17948a78346 0x22ae35b87509153 0xcb2456c1170661)))) (q (q (q (w 0x9741b048af8566 0x22ce3ca864e9163 0x1a5a45ac6990cee 0x1f8a45bc6bb0eb2) (w 0xcec3ee48b98676 0x4bc0b848bb86ba 0x22fe0f78238917b 0x1b0a460c2b70011)) (q (w 0xa8434e86c38ef6 0xc0417042a1831e 0x231619e835a9187 0x19542f983410c75) (w 0x96429485b6918f 0x232e00d803c9193 0x233612580590ad1 0x233e32985110895))) (q (q (w 0x1912468c8b702e1 0x1b5c37348d38446 0x235e2c285be91ab 0x19f633e876f0d09) (w 0x1bda342c4cd09c1 0x6f428a48d98ede 0x2376234862e91b7 0x5ca46fc5850ac9)) (q (w 0x189a43dc35f10f6 0x19ec3bf48e18a72 0x238e14183688cf7 0xb94339c6730d99) (w 0x1a4633d86908d9b 0x1ba63c087830dd1 0x1b6238cc78d0e31 0x239e34988e58f06))))) (q (q (q (q (w 0x23a609a81390011 0x193a475c7190efd 0x12d41ba47918f22 0x117423348ed8972) (w 0x23be253868488cf 0x8ec478c6750d75 0x1c0a346ed8dda 0x132c41741478292)) (q (w 0x1b263c686c88293 0x1a6417286770da1 0x1c4e3ba871291e7 0x1e3438748f58d2a) (w 0x19cc34a470f8ee2 0x1aec3ac879291ef 0x23ee11d88f98c9e 0xd9a35fc6790d7d))) (q (q (w 0x12bc1ba48fd84da 0x24063c1878091ff 0x65a33bc6770d31 0x1df434f469983ba) (w 0x65a36ac18f0daa 0x19ac362490384da 0xdb2335c6a30546 0x19c435349058de6)) (q (w 0x1541274671831e 0x241e2fd862a8d4f 0x240a484c4cf0ca5 0x87c196490384e2) (w 0x17fc34c490b86c6 0xcb234cc62b0c5e 0x22486c32f00b6 0x80c124490f8402)))) (q (q (q (w 0x244e10185689223 0x63a48ac27706c5 0x239436545818b02 0x24662fd85de922f) (w 0x1c6a48dc4ef0acd 0x1c46388891d8f06 0x247e32c86551055 0x18bc29c88ed09b5)) (q (w 0x248e2fd86269243 0x249632d865f1055 0x249e422852f1081 0xd9a494c90306cd) (w 0x61c1b2492b84fa 0x19d434b8172925b 0x16a428c46bb8d76 0x6f4127492f837a))) (q (q (w 0x21741f3884c9263 0xcf419d87e89267 0xd7c43f878a926b 0xcec3ef478b8c9e) (w 0x147c280487f9022 0xc4e36a8312926f 0x194410086a70661 0x109c0ad80ce8d4f)) (q (w 0xb44067415b8152 0x1b5635d823a85a3 0x1f7a49cc1dd0b85 0x1e5249dc811023a) (w 0x22d40b947958e4e 0x24fe152832c927b 0x250607582b105dd 0x1d5a4a1c39d0b85)))))) (q (q (q (q (q (w 0x1e3439f47578cea 0x251e28e85c2928b 0x25261a281ef0649 0xd824a5c25b06c1) (w 0x1bb6326825b0dda 0x1d7a455c8ab0b6d 0x228c39f475f8eea 0x1e363c6875a8e7f)) (q (w 0xd7239fc73f0aa1 0x2132451c63d0dd2 0x1b2a4a6c7fd0346 0xcb24a7c75d0f06) (w 0x254e0f28951851a 0x188a33dc67b0eb5 0x1dec331475b8ee2 0x63c000869d12ab))) (q (q (w 0x25660f481f112af 0x1dc23aec7830eb9 0x7bc11e495b8f1a 0x219c180882492bb) (w 0x258614682ea92bf 0x198e33286630001 0x1742332c9010ea5 0xc1c36647538bd2)) (q (w 0xb9444886228d9b 0x1b643c186b89123 0xbfc18087cc8db3 0x235646a832492c7) (w 0x1fca4b2c28306c5 0xc9a3f9c81903de 0x19e436e49678532 0x1b762f4863c8cf3)))) (q (q (q (w 0x20724b4c1a30a05 0x1b5c3bf496b867a 0x19d633a86ce8daf 0x25b602d805d0ad9) (w 0x15b24a7c94f0ba1 0xd824b7c05700b2 0x147c3ad49718602 0x25ce28f86228eb7)) (q (w 0x191a4bac5850acd 0x161432149778bce 0x222e445862292f3 0x1244255c4ab11fd) (w 0x22ae455823891ff 0x111a4bdc4230c1d 0x191a4bec46701da 0x4fc249497f85a6))) (q (q (w 0x1d163ac87449303 0xc8a33ac6750e65 0x1e0c3a047338532 0x1d662f386448e83) (w 0x15524c1c41d0809 0x15bc324498589d2 0x262633c8320930f 0xb824c5c5310b7d)) (q (w 0x1094324498d8346 0x1c0e3bd8702931f 0x188a4c8c5e91079 0x96c3d749938a3a) (w 0x8b412e87f18fe2 0x1fc63cf87f0932b 0x18fa4b9c64d12e5 0xc1c41549978ae2))))) (q (q (q (q (w 0x106420d84da9333 0x26761fc84989337 0x136a398c7750e61 0xdd24cfc375094a) (w 0x129424849a1894a 0x26961a287d69347 0x269e01280290899 0x15124d4c42106e9)) (q (w 0x26ae2df85c103be 0x26b6211839f06e9 0x26be22c845f06e9 0x136a4d8c47106e9) (w 0x225427f49b3935e 0x26d620d8374912b 0x18824dbc4a31341 0x13a441249b988aa))) (q (q (w 0x245c17149bb9046 0x26f626284da922f 0x26fe28e85e70c4d 0x1d443bf85b70c72) (w 0x23c411c49c18c9a 0x259c14c89169387 0x44aa86f2922f 0xbc01686f386da)) (q (w 0x41408380bf017a 0x16a42d384f0805b 0xa3c14b8956805f 0x41627385de817f) (w 0xcd2083c2b305e9 0x108c32149558566 0x27160ef828a92cf 0x271e3d3825b0fdd)))) (q (q (q (w 0x11224e4c3970709 0x10942ee49cb87f2 0x273e1f98493139b 0x11224e8c4a70c8d) (w 0x1e824e9c44d072e 0x1fae3f589d580ee 0x242335c66b031d 0x169448d43d187a2)) (q (w 0x3d407b80089237 0x12641e4849293af 0x132c06c816e93b3 0x277615985e493b7) (w 0x1a4a153c2a705dd 0x62427049df8f06 0x193c449862093c3 0x1e3a4f1c5e91127))) (q (q (w 0x13bc2ee49e5923a 0x124402e83b693cf 0x23dc0b949e98926 0xd3c1ae49eb85c6) (w 0x176430749ed8cb2 0xf3c2cd49ef85a6 0x155418e85d293e3 0x27ce2b8854e863b)) (q (w 0xd924fac52f0b85 0x277c38d417982f2 0xdb446c87088e37 0xf7c379470987b6) (w 0x11b41ba48d987d2 0x9444a349df88e6 0xc441b08623128f 0x26c623589b093ef))))))) (q (q (q (q (q (q (w 0x170c2df822713e1 0x27ee169832c93f3 0x1c124fec11d02dd 0x41d5866f0dca) (w 0x280615985de93ff 0x280e2f3828d0bc1 0xb8a502c8b502dd 0x23d40b94a0791ee)) (q (w 0x81c4aa4a09886a 0x283629985149417 0x193a507c44f09c9 0x1e043c18a118f1e) (w 0x193c3ca87149427 0x22d44404795886e 0x285e1118208942b 0xbca50cca130c71))) (q (q (w 0x1e0c3c74a1b836a 0x1bec1b647818f02 0x1e3e07387948df7 0x65c2ce81b91419) (w 0x1c5639387148373 0x1e0632787810c7d 0x8223cac18509c5 0x19e43cb4a0d800e)) (q (w 0x287e3278327143b 0x1b4a510c6ef13d9 0xb8c3cb86d38de2 0x36c1838a238c9e) (w 0x11140138448944b 0x28a61a28322944f 0x1112515c44f09b5 0x1112516ca27070e)))) (q (q (q (w 0x11843154a2f889e 0x28ce23084da9463 0xbbc51ac025038d 0x1e4c3274a3785da) (w 0xbbc0c98a348f27 0x39c0b74a3585da 0x28ee1e784da9473 0x22743114a3d86ea)) (q (w 0x28fe28f84fc913b 0x194a520c0b305dd 0x14dc3174a438b4a 0x17fc15485de948b) (w 0x1bde37b836c948f 0xe12524c0e705c5 0x144c525c5150052 0x144c450851a949b))) (q (q (w 0x293e29786269143 0x28b2528c5fb0c85 0x4bc1934a5388c2 0x268e1d689a294ab) (w 0x178252bc1dd0a85 0x121252cc5ff0552 0x1be41b64a5b825e 0x179416986128df3)) (q (w 0x7442964a5d8bba 0x194a0e8c4fd0a06 0x135c1b24a5f8b3e 0x298e237862a94c3) (w 0x126238fc7270e3d 0x28743274a658282 0x299e2cf89aa943b 0x28b2215c0cb0855))))) (q (q (q (q (w 0x17c1da4a6988b2 0xc8a535c5670aca 0x12d43214a1d943a 0x45c2414a6d8c02) (w 0x193c4f2848294df 0x29c626684da93cb 0x16fa539c51d0c39 0x194426d4a758a5e)) (q (w 0x29e617f836094ef 0x29ee177802505d9 0xb42465c1db1195 0x13444ce40ab8156) (w 0x1fc61ab87f085a3 0x22324cec4cf1465 0x1324440488d8cb6 0x286e0778a1a9103))) (q (q (w 0x2464c65b1191 0x19bc000466d8cda 0x199e33380008cdf 0x292000c6690001) (w 0x1a740c740a58d02 0x1a0634f818e8cd3 0x63a34ec6a1031d 0x1a940c7469f8d46)) (q (w 0xdb637a836c831f 0x1982327c7970c9d 0x1e0c34546618f32 0x1a1e3ba86868d17) (w 0x1a32052c7750149 0x1bc4347468d8e4e 0x1a863bd87288d1f 0x1aa2351c77b0df9)))) (q (q (q (w 0x1dec35746a58ef6 0x1a063be86808d53 0x199a1b6c77d06d9 0x1dbc34e46678ede) (w 0x1abe3b786f68d3b 0x1a7a000c74f0001 0x1c94386469f8e9e 0x19b6392866c8de3)) (q (w 0x1ad237ac7250df1 0x1b9437146b58dca 0x19be372866e8dc7 0x2312372c41d13dd) (w 0x132c51c46f78cb2 0x1bf6265878e8df3 0x1bd2386c4cd0ca5 0x170a392c45308a2))) (q (q (w 0x89c0c887278a8a 0x1d3e4d587298b36 0x187a3b7c1251451 0x16dc31d877586b2) (w 0x223c3ab89010ee2 0x71a3bdc7931422 0x12ec270401b8036 0x1e0e24d84e08efb)) (q (w 0x28423c7c33b06b9 0xf3c2e04797923a 0x100c05c85de8f33 0x27be1c98896918b) (w 0x28a62918525112d 0xcba519c05b0415 0x223c3734a39816e 0x29fe4e3835e94fb)))))) (q (q (q (q (q (w 0x1b1a540c71b02e1 0xa0c0cb4a838cda 0x22cc33b89da950b 0x2a2608e8322950f) (w 0x9f45424a8b8676 0x2a36392818e950b 0x26aa547c11f0df1 0x106c4e64a918b22)) (q (w 0x177c20e85e4939b 0x2a562d086529527 0x16fc2e182270b35 0x39406f866e952f) (w 0x17f45274a9982e6 0x1a46348863e9537 0x138254ec0b30805 0x2a8625d8a9f82fe))) (q (q (w 0xd82332c6650c75 0xf742f04aa394fa 0x2a9e0cc8518954b 0x276a554c1eb112d) (w 0xa340824aab823e 0x1e062b88780820b 0x124a556c52f13f1 0xcba557c11707ba)) (q (w 0x12944ce4ab18566 0x2ad61c0844c9567 0x120a55bc46b1535 0x1c4421a4ab991d6) (w 0xf9c22a80d90906 0x294e2678a529577 0x18f253eca7d06b9 0x16242e04ab99572)))) (q (q (q (w 0x2afe14685d0957b 0x15b4560c2230b39 0x2b16068844a9587 0x2822563c0210011) (w 0x136a504c45501b2 0x15ec44b4ac9899e 0xa342e74acb8afa 0x2b3e3038646959b)) (q (w 0x1122568c1170df1 0x179c3154ad387ba 0x47c24e848295ab 0x290605c8a4095af) (w 0x45c56cc28d065d 0x2b763af871c95b7 0x59c0b180a90199 0x2b86337870095bf))) (q (q (w 0x10ae30083f10855 0x259a571c6710e99 0x15c431c49678842 0x1114059840695cb) (w 0x1d2c2bf40b38896 0x168429885128aff 0xe642df4ae786fa 0x22262d2888895d3)) (q (w 0x1592575c4ef14b9 0x2bbe2d28aed89de 0x17de31182cb0bed 0x188e30083f10bb9) (w 0x112a2fbc5f70c39 0x180c2ef4af181e6 0x2bd60db82f295e7 0x159257bc3cb076d))))) (q (q (q (q (w 0x235a57cc587075a 0x3dc55a48d78b3e 0xf1c1de854e95f7 0x2bfe338873c95fb) (w 0x194a580c37d0889 0xa345114b0389a2 0x2c1e2f48ae4960b 0x2c260a083b30929)) (q (w 0x125a585c03303c5 0x145224bc1410766 0x184a586c51b0732 0xf245354a35946a) (w 0x112a587c4ef15da 0xdfc1ba4b118702 0x2ba657484449627 0x2ba458ac39d11ad))) (q (q (w 0x1912574c59f0b0a 0x4e41984b178baa 0xd8258dc2071633 0x2c5c5354b1d8dce) (w 0x125405b8404962f 0x137622784dc963f 0x28e2590c33d0f15 0x2c962028b238172)) (q (w 0x2c9e197821f1465 0x2b2c187826706b5 0x18fc31e85f30be2 0x15940ff859c86b7) (w 0x133c27045f38ada 0x2cae22f84e29653 0x2cb61b8837d0165 0x2a5a597c4cf09c5)))) (q (q (q (w 0x2cc61b785a10a62 0x1252599c5910c91 0x1c05b8b35876e 0x13ca59bc9e9080a) (w 0x167c46b8a6b0a62 0xacc1764b398b0a 0x45405380ce9677 0x2ac19740a78226)) (q (w 0x140138145021a 0xd41d183890006 0x25dc449403586e2 0x12c425683748713) (w 0x15b41e78ac0895b 0x1ac40fa44b18aca 0xdfc2254ac18d3a 0x2cfe01481c2967b))) (q (q (w 0x144a5a0c5910c85 0x2ab259fc515167e 0x161c2df4aad8b42 0x2d1629c83749687) (w 0x116e232845b06e9 0x29325a3c0f71621 0xdd25a4c513072e 0x18ba237c47708de)) (q (w 0x14e431744778a5e 0x2d364da8a2c9697 0xd7258fcb1f0921 0x4dc2494b4f867a) (w 0x2d4619e835e826f 0x1ab25a9c6090c51 0x163432446ad8cda 0x2d5e304864696ab)))))))) (q (q (q (q (q (q (q (w 0xaf25acc58b0c91 0x2d6e1968331016a 0x17325aec5a509e5 0xcba5afc7910ebe) (w 0x45c5024b61854a 0x2d9629d862e96c7 0x26725b3c609032d 0x64c3084b698792)) (q (w 0x133c0594b6b8a86 0x2dbe2ff862a96db 0x17125b8c3ff0bc9 0x5ba5b9c59504fe) (w 0xf2c2484b7581ae 0x3442264b77879e 0x17fc15685e096f3 0x2df61a4835c96f7))) (q (q (w 0x19125bfc5fb0c89 0x16445284b818b26 0x23142ee4b8386ea 0x2e162d58652918b) (w 0x18aa5c3c1df0a85 0x1a04360460b8c16 0x181c315426b84d6 0x241438183aa8d83)) (q (w 0x2e262c686448e07 0x2e2e2c4827f0b81 0xcba567cacf06e9 0x541bd4b8d85a6) (w 0xdd21bdc4350866 0xdb437f4b8f96b2 0x98c133867086db 0x14940cf84fe8dff)))) (q (q (q (w 0x2e460738172833f 0x1dae37a876b0be9 0x23125c9c3c91351 0x2b4c2414b958bce) (w 0xff407a8448972f 0x2e6e2fe85dc9733 0xdd25cec6251189 0x259e2c28b1512ce)) (q (w 0x1ca25cfc507152d 0xcd2394c9ab0796 0xf244da4ba1856e 0x2e8e362829e936b) (w 0x228209bc3ff026d 0x1d8a1ffc513073a 0x179c2e84ba58e2a 0x2ea61b98598974f))) (q (q (w 0xcba5d5c3e70869 0x223c3ad4bad9182 0x2e3e4768b8e8eb7 0x23125d7c28d05d9) (w 0x18243154bb18c82 0x138423888ec9767 0x162c3214bb589c6 0x2ee60ef8368976f)) (q (w 0x191a5ddc0d713d5 0x180c3224bbd8c06 0x2f0633c8324977f 0x16442df86250c85) (w 0x2f0e11386448c87 0x18425e2c25106c5 0x2f263148bc78846 0x15aa5e5c1250905))))) (q (q (q (q (w 0x13bc4504bcd8bae 0x19a435481f6979f 0x2f4e100833097a3 0x20125eac4630895) (w 0x80c19a4bd78622 0x2f6e02d800897b3 0x201a5eec4ef0ad9 0xd1431f4bdf869e)) (q (w 0x2f8e0f2824a97c3 0x2f9629385291595 0x2f9e093812b0cdd 0x18f25bec30b16f9) (w 0x2fa61a4835d0596 0x2fae12982570cd1 0x235619e88d516a1 0x2fb6094812d0cd9))) (q (q (w 0x2fbe25d84b706e9 0xf142c14bf189b6 0xcdc184835c97e7 0x94c12b818e97eb) (w 0x12e45ef87d297ef 0x10642ee4bdf8976 0x1fc1264bf98846 0x2fee101833080ff)) (q (w 0x100a5fec4ef17f1 0x10844d04bff8832 0x30065a189b09343 0x2a72601c1b30a29) (w 0xab41964a9d8832 0x159c1e583b4980b 0x9ec1b34c078ada 0x302e15b832e9813)))) (q (q (q (w 0x31e063813502c1 0x2a60b180a902cd 0x722606c2270c91 0x13bc5614c0f83ba) (w 0xe741ba4ac395da 0xab42ff85de95db 0xcc405a832c9823 0x47c26481709827)) (q (w 0x252436b8996982b 0x131432946d7868a 0x30660cc823a982f 0x2dae3178b6b0c55) (w 0xaf260cc6bf1831 0x19d42814c1b85a6 0x9bc2e0467585ca 0x22344ad85cc983b))) (q (q (w 0x307e058800892b7 0x17942ee82d30571 0x11241cb83869843 0x30961fd8c23889a) (w 0x1792613c3f90bc9 0x30a61fc85dd05a6 0x1792615c21312ad 0x30b61fc8c290572)) (q (w 0x70a617c1bd05e5 0x70e289851b03ba 0x1592289c6d90649 0xdd236cc56d142e) (w 0xafc1774a1786fa 0x30c617981c70326 0x6760d2819d12ad 0x1e8a619c4e90b99)))))) (q (q (q (q (q (w 0xa642e84c3584be 0x179c33285b6986f 0x1996317862b0a3a 0xde261cc6a90cd1) (w 0x1d742e8436d86da 0x30f635f82369877 0x29e261fc29905c1 0x9f41b14a7984ba)) (q (w 0xe741cc844a9883 0x311656a863c9887 0xeb424a83cf0ad5 0x84011851a988f) (w 0xc840cc8bae9893 0x2ebe35f8679046e 0xc82625c52f0a29 0x19221a0c28f0682))) (q (q (w 0x6644b04c4d8b2e 0x313e274884e92c3 0x173a628c5710c75 0x14e42df4c5389d2) (w 0x2bb6576862898ab 0x17ec576858b0c89 0x315e2fd862b17f2 0x31662b383cb0ad9)) (q (w 0xeb4329843b1189 0x158e5fc85dd0ac6 0x207432f825d1155 0x316e35d823c9157) (w 0x200c42d80e70346 0x24403788ab108a 0x317e03b87a698bb 0x1fbc62e88371156)))) (q (q (q (w 0x131421d856f07a6 0xdd428e86530aca 0x77c0f085dd17f2 0x2312455c39d0a86) (w 0x129424a4c5d88c2 0xdd423088c518c3 0xaa631cbf9073a 0x11d423080fd0706)) (q (w 0x23e647c823c98cb 0x158c455865118c5 0x794101832906c6 0xae40ef8bf906ea) (w 0x2e41ce85430326 0x23ea2b1c5df0bba 0x311c62e48ab8346 0xe741ba8c590ca2))) (q (q (w 0x2fe462e48fb97f2 0x31760738434988f 0x1f0453cc65f14f1 0x1c4c3738c5d103e) (w 0x1fe40b8869510f2 0x11d4632806f106e 0x2c240a480090fde 0xf7462383f90916)) (q (w 0x2e40c982b9089e 0x169c32885df0bba 0x23ec1b1811718b2 0x295c0f081df0ac6) (w 0xe745fc83750a86 0x25e03380968ac7 0x23ee26683ad18c1 0x18a24c6c98d0fdd))))) (q (q (q (q (w 0x4743ec45638ac6 0x4743f14c479016 0x13344624c61902a 0x2fe42ee8a430876) (w 0x2be457645638ac6 0x297c2cf843b118a 0x10ee2ee8bf90ac6 0x158e2cf85890acd)) (q (w 0x136c27181590985 0x2bb612e881c8b13 0x193a21dc43b0c55 0x318e19e89899312) (w 0x7cc632c66d0d65 0x91c2d481c883e7 0x1545634c678496 0xcc4609824b0492))) (q (q (w 0x101a634c1f9158f 0x183a635c48b0836 0x1924636c645084a 0x31c60fc819698df) (w 0x31ce0dd80ef05e9 0x92260ec5a31839 0x88c2e04c758b46 0x31e6586838498ef)) (q (w 0x2d5263dc4ef0a35 0x100a636c58d18da 0x263c3074c7d8836 0x30762c98c1c931f) (w 0x7ec63fc58d0acd 0x7e41984c818b4e 0x18364c7860c9907 0x13b24c7cc430a89)))) (q (q (q (w 0x138a642c6710e5a 0x32263be8c87935e 0xeda645c3fd1845 0xbd2646c49913b2) (w 0x169c6034c8f8376 0x324e2d285189923 0x219264ac9911071 0x16e43224c978bd2)) (q (w 0x167c2d084f09933 0x327627487fe9937 0x80c64fc3cf0b31 0x3242650c6470c8a) (w 0x169c4524c918406 0x2a962f38aa4914b 0x328e1b783710985 0x327e3228c9f0c8d))) (q (q (w 0x329626684cf0805 0x329e2248a2701f1 0x9320d8c1b100fd 0x1944654c01f004a) (w 0x32ae17982ed183e 0x295a656c1fb0ac5 0x32be314862b073a 0x108c1b88a570c5d)) (q (w 0x27ba658ccaf0c22 0x8640e982c90786 0x195c2db863b0c72 0x27ec02d832e93df) (w 0x15c1064cb385a6 0x147c2db4cb5849a 0x138a65cc25d196f 0x11340a44cbb8312))))))) (q (q (q (q (q (q (w 0x133c5ea4cbd898a 0x32fe2c2864897ab 0x17124c5c5a11315 0x13344f44cc18a72) (w 0x331602e81429987 0x170a663c6090c89 0x141c34cc98a76 0x1542665c4070166)) (q (w 0xe5c4444ccd83de 0x142014ccf873a 0xbcc15c4cd1870a 0x335629a862e99a7) (w 0x335e2c3853106e9 0x138a66cc53506e9 0x226c3c94cdb830e 0x11543dc489b89d2))) (q (q (w 0x2e415f4cdd900a 0xbb266fc2d30bb2 0x16a44984ce185a6 0x338e12186529263) (w 0x339622283991459 0x922673c26d06c5 0x2c415f405780ae 0xbb2674c2f305da)) (q (w 0x169c3294ceb99c6 0x233610288cc99db 0x1aa02bc0570499 0x59c324804f07a6) (w 0x277c2714cef82c2 0x2eac5d285d299e3 0x7741264ba587ce 0xe643174cf383be)))) (q (q (q (w 0x194a67bc44519eb 0x1ad43824cf98b52 0x9ec14081968d6b 0x33ee25486848e0b) (w 0x268267ec4bb19e1 0x10fc54e4cff88be 0x31ae05b8c6a953b 0x2be243bc4d110ed)) (q (w 0x169c4894af98b3e 0x29d62d08a749227 0x296a5a8c65916a1 0x195436e4a5b8992) (w 0x265e32b89968dbb 0x2eaa62ec4cb18b9 0x3dc6474bab898e 0x10ae22e842a991f))) (q (q (w 0x22f256bc4c915ad 0x19545be48bd8992 0x2e462658b9096fb 0x32e2636c19518d9) (w 0x169c4664cb98cb6 0x33de2328cf6919b 0x300255dc4c71575 0x195c36b4c018b3e)) (q (w 0x227e32d889e8daf 0x28224f1c65513c5 0x19644514a098996 0x2d0e2cf8b429147) (w 0x194a5f4c65917d1 0x132c54c4d018b46 0x132e2658a869533 0x19923bdc6550ef5))))) (q (q (q (q (w 0x19744fb46658cae 0x214001808693ef 0x3f400280fe810b 0x3f626689a2810f) (w 0x2c1a07fc4bf0855 0x196446a442b8cb6 0x268e2d28ac291ab 0x2c3a543c59f1579)) (q (w 0xdbc59c4abd8b4a 0x2c1e2d28bce9587 0x318a587c6591641 0xcec3c54b218cb2) (w 0x2f3e11185989673 0x1f6333867f00f9 0x19fe54986130bbd 0x50e00180050285))) (q (q (w 0x318e40d834f1145 0x292e44484ef1495 0x303a681c4e909fd 0x832285c0290a16) (w 0x83612480570446 0x71a2cdc36f0b35 0x112a607c2bf000a 0x168c2e04d05870e)) (q (w 0x342600f82f29a0f 0x32ba2cdc59b0a89 0x151a685c2f3037a 0x21d2686c515161a) (w 0x822687c8610a3e 0x8262b3856500be 0x14aa688c6ab0351 0x10a40664aff95fe)))) (q (q (q (w 0x18a416982ee9a27 0x345e1a286dc9a2b 0x34662b38c590b39 0x346e42e851f10e1) (w 0x212a63ccc790a35 0x2a5a68ec8470bd2 0x170268fc5bf07a6 0x13543294d218b26)) (q (w 0x349605781449a47 0x18f2693c4cf1a01 0xf2475cad711d6 0x133424a403d8742) (w 0x34ae02a83309a53 0xcba696c0af065d 0x65449f8a339466 0x2bc0e382ea9a5f))) (q (q (w 0x129c32441c7800a 0xbba698c58505d7 0x167c2e04d3381e6 0x34de2c986489a6b) (w 0x34e633f81b709e1 0x170a69dc4cf1529 0x18345c04d3d8a7a 0x12ec4d7460d8b26)) (q (w 0x35060c483649a7f 0x2aee08f849d1575 0x65a6a1c3d90de9 0x10743084d45854a) (w 0x21bc2f4886a9a8f 0x1f9c24e88549a93 0x353634f86e09a97 0xd8a6a7c9b109b5)))))) (q (q (q (q (q (w 0x1740a24d5184e2 0x2eaa6a9cc130662 0x10945b54d5581b2 0x355e2ec8ca696d7) (w 0x2b1a6acc51f0c3d 0x1792563c2030b4e 0xfe42ee4d5b816e 0x357e1fc8a269abb)) (q (w 0x46e08d81190cdd 0x29926b0c13d0929 0x2d742b54a658766 0xa046a24b5d8ad2) (w 0x941774d6384f6 0xbba6b2c2b31676 0x359e01281b51a8a 0x1b963728c6b0c8d))) (q (q (w 0x112422683971351 0x35ae22a8baa9ad3 0x183a6b6c48b0805 0x2ea664f8c6f1752) (w 0x34226b7c48d1aa5 0x11d407d4d098042 0xa943084d7188c2 0x6ec1274d738566)) (q (w 0x35de2d3856c9aeb 0x35e645285a712dd 0x35ee5d4822718dd 0x346668c82270acd) (w 0x170a6bec6811a21 0x3d4177459b8b36 0x36060de82ec9aff 0xbbc17981b71a89)))) (q (q (q (w 0x36160db8c789b07 0x1b7632a8a130db9 0x2a962418aa50c79 0x22cc447871f0efe) (w 0x2f265e4862e9b0f 0x14cc2e14d898a76 0x114c30e4d8b8506 0x363632a8acb17ca)) (q (w 0x22426c7c18706d1 0x2246183845501b6 0x289a6c8c29905c5 0x364e5e38611083a) (w 0x365602d805f05a1 0x304a6cbc1af05e5 0x68c3fc4d9983f2 0x16f43144d9b9066))) (q (q (w 0x4743ee4d9d8c8a 0x36860b888bd1b3f 0x25945b38d9d06c5 0x1a525b3c36304fa) (w 0x17ec3144d9d8ebe 0x367e0978d9e9b47 0x25d26d2c5a1167d 0x14bc6d249758b3e)) (q (w 0x39c06b87c09b4b 0x1fd40f788008f83 0x36a608f87d49b4f 0x36ae3dd80d91019) (w 0x1f043dc80d90ff5 0x8e445b88bc8f83 0x1dc0d186d49b5b 0x1eec3d1881101ae))))) (q (q (q (q (w 0x36c603b87ac9b5f 0x193a6d6c0771b59 0x68c42f4c3d987a 0x7bc6d64db3900a) (w 0x36d62d085149b5b 0xfe44ec8d690925 0xe7443b4db789a2 0x141c6724db98732)) (q (w 0xdd45c989cd10ee 0x124c4ec82d11b72 0x136a5c9c3f909a2 0x195c3c94dbb897a) (w 0x36fe07382e49b7b 0x8ec11b80451855 0x370e08e8b749b83 0x230c27f85e70209))) (q (q (w 0x221c33987310c3e 0x37161568af2820b 0xd7a63fc1ff18fd 0xbfc1ae4dc784ba) (w 0x372e6b382f29b93 0x16726e6c29705cd 0x3c40044dcf87a6 0x34b40044dd181da)) (q (w 0xbb417780251966 0x1c6c56b4cb385a6 0x375603c866c9ba7 0x209a61bc3e7186d) (w 0x21626ebc9950f3e 0x8ec45f88010346 0x197c32e886c9bb3 0x37762b88ccc9bb7)))) (q (q (q (w 0x2a8a6efc0070571 0x7f44574aa38602 0x127432c88ea9bc3 0xacc2f048eb869e) (w 0x379605884489bc7 0x5c26f3c49b02c5 0x1db26f4c12f00ee 0x37ae16585f50dfe)) (q (w 0x37b60e080ef05e5 0x8dc11c800f0359 0x37be155832e835b 0x19c26f8c0130355) (w 0x226f9c30505f6 0x18cc2db4df5826a 0x1a940d64df78c3e 0x1d142a841ad8cd2))) (q (q (w 0x37ee6248c789bf3 0x198a6fecd2d05dd 0x14bc3144dff8256 0x380e23a862a9c03) (w 0x17022bfc69d0afd 0x2f043274cd799ae 0x381613781969783 0x15a2703c47509c9)) (q (w 0x33c2704c587075a 0x2a4c2014e0b9542 0x6641734e0d8bca 0x18fc2a584849c1f) (w 0xf742f38ab88a97 0x240448e8aa49573 0x2f8e0378be2954b 0x1a1625481810d09))))))))) (q (q (q (q (q (q (q (q (w 0x198a298c5310b85 0x277c2724e1181c6 0x34f669e83749c27 0x385625e817b09c1) (w 0x19a2207c40f0bf1 0x105c06046a58d4a 0x385e0bd84e4882f 0x191a70cc4cd0925)) (q (w 0xa6450e4e1b8bf6 0x387e32d8d589c3b 0x14b2710c25d161d 0x388e27f85030722) (w 0x17044a183cf06e9 0x49c14b8a1e9c4b 0x8f40b482e69c4f 0x6840cd89569c53))) (q (q (w 0x4ac1a18e291c57 0xd047138a1f0642 0x193c33c86d30d7e 0x37fe0938dfe9c4f) (w 0x3747084e2d8cd2 0x26260f789889c23 0x138425d89b109c5 0x34d62c28d349c5f)) (q (w 0x103e2e7840f0ba5 0x19c4350876d09d6 0x13bc62b4e318cd2 0x13ac2f685ce98af) (w 0x3752719c72b031e 0x79c11b4dd580f6 0x38d605c82b883cf 0x1cae2768dd50e55)))) (q (q (q (w 0x8742db83950a55 0x37540c7452b8432 0x38962108e249c6f 0x38e664984f50a2d) (w 0x31e271dc8b70471 0x89c2b44e3d89de 0x16545a24e3f843e 0x65a5a2c5c10b86)) (q (w 0x2202720c28504fe 0x32a460f4e4381a2 0x6f461782ed00ae 0x32bc1698cb09953) (w 0x15e02b8caa995f 0x1542655c4e90ba5 0x225f9c31717e6 0xe745c34e4581d6))) (q (q (w 0x19b25c3c9071b46 0xe743154e47802e 0x2d4e5a986090a86 0x39260ca8609193d) (w 0x2bca725c1df11ad 0x2b8c2c14af38552 0x393612e878a95c7 0x160a727c2511a69)) (q (w 0x155433883bf0e9a 0x164c53a4e51999a 0x395639e8e229ca7 0x131454a4e578ce2) (w 0x396e6ea8bf69cb3 0x32da72ec53d06e9 0x1dd632e851f0eea 0x33a2561cac311d9))))) (q (q (q (q (w 0x6646744e5f835e 0x398e4bd84da9cc3 0xbca732c9b109bd 0x12f43244e6781a2) (w 0x39ae0c284e09cd3 0x144e0f78513117d 0x28da02cc0591c7d 0x1fa2736c52f04ee)) (q (w 0x1f4a737c7e50bd2 0x2a0c1514e718602 0x25c612d89709507 0x15a739c90f0661) (w 0x80458c4e758376 0x39de10f83309633 0x65a47bc8f71b7d 0x35141964e799906))) (q (q (w 0x39f63368bf69cf7 0x1fba73fc2230661 0x27c5414e81849a 0x3a0e0d187ee9507) (w 0xd82742cc5f1279 0x281c37c4e8784ca 0x35341aa4a0781ce 0x1bd436382a286ab)) (q (w 0xcc402881648547 0x21ee03b887a8d8f 0x1fba6a6c34f0fb1 0xbdc334490f921e) (w 0x17642ed843a9d13 0x3a3629f862e9d17 0x2722747c27f1689 0x96c43d40238046)))) (q (q (q (w 0x3a466a8819690f7 0x1fba749ce7706c5 0x14dc28c4e959206 0x2fb603d8bec9d2f) (w 0x20ea74ccc5f0fdd 0x10946b94e9b8602 0x223c373894a9d3b 0x3a8617f87f89d3f)) (q (w 0x1ee64b18bd70f71 0x258e4b189990f79 0x158a4ccc42d0f81 0x17ec4624bd783fe) (w 0x3a9603b87ae9d47 0xcb21a5c34b0ce1 0xc043d04a339466 0x157c57b4ea78f66))) (q (q (w 0x35145194af780be 0x3aae53d80089d53 0x3ab63f1834f10dd 0x3abe3f1811f10a1) (w 0x1702758c6630e91 0x30641794eb38ca2 0x3ad634d8c149833 0x281275bc11d1409)) (q (w 0x34460c4eb9988e 0x287260cc93d0c9e 0x317c60c4ebb851a 0x3afe03b8c189d7b) (w 0x22f2760c1b719d1 0x2c3c5e086770462 0x3b0e097833d1166 0x193c34d8c4702e1)))))) (q (q (q (q (q (w 0xc6e18d82389d8b 0x3594763c90d0011 0x39c3fe4ec98566 0x25047644ecb907e) (w 0x3b3e33b8c149d9b 0x3b465f58e1105c9 0x512769cd45146d 0x159a76ac003000a)) (q (w 0x3b5e3288e7f03fe 0x2d8419881fd032d 0xcbc58d88c09db3 0x3b7616981969db7) (w 0x3b7e3f3834f10e9 0x3b8600180050295 0x3132771cb4b06e9 0x77467444c18982))) (q (q (w 0x219a772c62f120e 0x191c41e47f38fe6 0x3ba615982ee9dcf 0x2a8a3b5c3950ed5) (w 0x3aaa775c65d04ba 0x19445c54eab921a 0x3b0e32c8ec29717 0x3612726c65f1c99)) (q (w 0x18aa6c2c65109de 0x19dc45e4eed9ae6 0x2c160688b049ddf 0x301a6fdc6511bf5) (w 0xab41974c078ca2 0x20d42b888369de3 0x39c673887e69de7 0x192274dce9b0ff1)))) (q (q (q (w 0xf9c2e94ef58966 0x1bc0494ef78532 0x6e0ed801a8127 0x76e2ee8e350bbd) (w 0x19b250dca1b1b09 0x164453a41338266 0x4c609881329b0b 0x209a099c65118fd)) (q (w 0x3be628e851f11ae 0x3bee196828d05cd 0x295277ec36f160d 0x87c0cb4a5583de) (w 0x340a780c1df1dff 0x13a441a4f038346 0x3c1e0f28b5a9e0b 0x1eb275aceb50e41))) (q (q (w 0x1e9a784c8131bd2 0x356440c4de99bd2 0x327a785c811102a 0x4744a44f0d832a) (w 0x206443a87e71e1f 0x3c4e60a88309e23 0x3c5640588bf1069 0x3c5e40a81ef10c5)) (q (w 0x3c660c981950515 0x20520c1c18306c9 0x97c3d34c35986a 0x30543ec4f1b906e) (w 0x3c4e78987d49e3b 0x39161778a7b1c89 0x97c3d1811d0f39 0x7641b14f1f98c2))))) (q (q (q (q (w 0x213a791c2f31e43 0x1e043f04f099e12 0x6543018c9e9e4b 0x3ca61418d349e4f) (w 0x3cae197890d0289 0xcbc4868d2505dd 0x3af61288ebc9a4b 0x276a0bec36302fa)) (q (w 0x1f62796c7bf188e 0x3bcc41e4f2f823e 0x212468e863c9e63 0x654306463d9096) (w 0x167c2c282088c1b 0x3cce62081968413 0xbcc22680291845 0xbcc288844c9e6b))) (q (q (w 0x3cde5fc8a5c8a23 0x18ac31484650a85 0x202c440883088cb 0x3cee11383629e73) (w 0xbb2226c50f0899 0x1f62287c1931a72 0x297c23246d78dae 0x3c4443344659486)) (q (w 0x345668a8bc89a73 0x37a64058de91061 0x21aa788c28706c5 0x1f7a79ec86f13c6) (w 0x21a2737ce6f111a 0x30c279fc81b03de 0x3d0652082f30052 0x3b4a760c1931d81)))) (q (q (q (w 0xa946974ed39882 0x3cf679e886c9a5f 0x17127a1c1931b11 0x65c2c98f4584fa) (w 0x2d9c4c78c9b15e6 0x20c27a3c6530b42 0x5bc7a4c80b025e 0x2f0e5e18c9e9e97)) (q (w 0x28da45ac8b51e95 0xd8a7a5c2ed1e42 0x10744f44f4d9786 0x191c324860f0b2e) (w 0x119416982be8b2f 0x35ec1b14465946e 0xbcc0ec8d449e9f 0xa2a7a8c36305de))) (q (q (w 0x47c4074f53844e 0x3ac1534f558faa 0x32c66588ce8854f 0x303e51b8c0f19d1) (w 0x1eb43d78571196d 0x35246294f578f6a 0x325a6a4c86b10c6 0x17a46284c978ae2)) (q (w 0x216c430885d10b2 0x2a1e13e8a8690bb 0x1f72628cc5f1d89 0x3aa2762c9fd1102) (w 0x6dc1598a431216 0x15c450c490b9676 0x1960328de69d53 0x14560db81df0a29))))))) (q (q (q (q (q (q (w 0x2142468c8d10471 0x78401e4de7932e 0x373e1148dce807b 0x375a6afc4d11abd) (w 0x16945ee4dd7845a 0x266616c899897bb 0x39d246dc5a911b5 0x2d9c3064e758ca2)) (q (w 0x292e2d28a4a9eb3 0x22c2696c0b11a59 0x16a465448b18cbe 0x39b629d8e6c9953) (w 0x15a65bc65b196d 0x2d9c7a140578ca2 0x3d6e25a86469e87 0x382a0e3c0b5038d))) (q (q (w 0x634295417782ee 0x14463288510831b 0xd6a295cd6f0661 0x18047ad435b8cbe) (w 0x382e0c98ee49adf 0x2e924b8c65d12e1 0x197455144c7898e 0x20cc64a888c9547)) (q (w 0x352442d4ba5906e 0xdcc59a4d4990da 0x2cd664684050836 0xd8a772c223032d) (w 0x87c1054f5b9e32 0x3d7e4b281969ebb 0x11543e74f619a5e 0x124415a8cc49ec7)))) (q (q (q (w 0xd8a7b2c5e50926 0x144a75ec1891d7a 0x97c3d64513868a 0x3da60f78f171ecf) (w 0x343a7b5c3b516b9 0x35aa7b6c89d13c6 0x3af41b24f6f81b2 0x3dc603b8c149d7b)) (q (w 0x2f227b9c9fd0fd1 0x36827bac19303be 0x65a7bbc8b30cee 0x231c6424f7983b2) (w 0x231e2b88ddd1192 0x232642184550f8d 0x2132642c22d0b55 0x1fba7bdc7df024a))) (q (q (w 0x3df675e836304e2 0x1dce65b87731119 0x24460d785a71221 0x1dca7bfc2b10011) (w 0x256a3b9c5710bd2 0x16a4686495b89d2 0x80c73d4f81837a 0x1d544438ba49cf7)) (q (w 0x15c441e4755996e 0x2e8a3aac8330eaa 0x1d5441b4ba38002 0x1cfc65b4755906a) (w 0x1f3c39fc4e90ae2 0x21027c1c7c50f96 0x115442588470e7e 0x11543e4473f9f06))))) (q (q (q (q (w 0x9443aa4847908a 0x79449f89028eab 0x232442382510e7e 0x3db468d473f8eaa) (w 0x11543e24755913a 0x1cfc1b148419082 0x20ec75e81870fde 0x204422a87728e7f)) (q (w 0x203440d8817102a 0x276a3b9c8130f76 0x34743e7880d823a 0x211e65b889f0ae2) (w 0x2176430834510b9 0x227c4238c9710d1 0x211e737885d196e 0x32dc2b88f631095))) (q (q (w 0x210642388c91082 0x21143e48c6113b5 0x1dc43bf86771082 0x1dcc44788b30ea2) (w 0x36475b4773978a 0x1f3440c88418fce 0x60439f87731092 0x9b4563473f830e)) (q (w 0x2e923b9c7ef1cf6 0x1f3a422c88f0ee2 0x211e3db87cb1a2e 0x212c3ed83450c79) (w 0x136c24d884708aa 0x2114227888f0efe 0x21043e6463d9016 0x1dcc405863d1092)))) (q (q (q (w 0x6047be8ebd0e7e 0x3e043f7463d830e 0x3af431e8a4309ea 0x32a43f7463d9efa) (w 0x166e2cd85c08e7f 0x3af43b9cd010fdd 0x18f61b2863d1083 0x1fba2b3c5a70acd)) (q (w 0x1d5479e48459d7a 0x1fbc13b83668eab 0x240c1548cea908f 0xd8c75e863d0fde) (w 0x15c46d88c188c7b 0x212e44787510b6e 0x1eaa464cebf0f65 0x3afc7ab4ba59d7e))) (q (q (w 0x223c3a888c9174a 0xd9412887ef0312 0x34bc33f48c986c6 0xcaa5d2c2b309e2) (w 0xbb4068823f16c6 0xd8c48182a505de 0xddc562432b908a 0x91449f867e958b)) (q (w 0x7646074b639676 0x21743ef4c9799d2 0x27f43f0485d9022 0x217465b85711026) (w 0x1d44327869b0302 0xdb242ec88f0efe 0xf640078ceb8bd6 0x173c51f84ff0ae6)))))) (q (q (q (q (q (w 0x1ed42748cb7127a 0x21cc43488611a1e 0x1d4421680d110ba 0x35243c88731111e) (w 0x340a68bca110eba 0x21cc43488611a1e 0x345c67182f29a1f 0x9d4128863d051a)) (q (w 0x1c041bc4ce38656 0x1cc5f384ff0722 0x1ebc40a84e91136 0x1cc4435886310b6) (w 0x21ae502893d0f22 0x664435885d1a1d 0x338c17782ed01a2 0x1cc44648275085a))) (q (q (w 0xcac31e82510f22 0x9d61b1883b06ca 0x32da42ec18109c5 0x3dca435c571178a) (w 0xd94179818101a2 0x1a6c35f82370332 0xda40c487b49193 0x3cfc464825104be)) (q (w 0x62442548c99036 0x21ac1b281891ece 0x1d44327851f1192 0x390c42b484b911e) (w 0x240c1548c2905de 0x1a6c1b1881b09e2 0x390c42748c98c9e 0x240c1548c2905de)))) (q (q (q (w 0x21ac1b1881309e2 0x1d4442587ef1192 0x18f4327888f0d36 0x2eba425c2750656) (w 0x21ae0f788c70686 0x30a41778e431099 0x21ac3f789030552 0xd8c34d85c704a2)) (q (w 0x223c3ab87450efe 0x204442c8dbd0c9e 0x13c431e884b10c2 0x3572425c2750656) (w 0x212c41b486b8bce 0x231e1eb8d429097 0x2f8431d886b1a95 0xd92435c7e7068a))) (q (q (w 0x1dfc43588c98302 0x15c440c863d111e 0x212c43a886d10ce 0x9d619584f104ea) (w 0x212e1b18f19192d 0x317c60c8f1f02e1 0x624327869b10d7 0xcac67687ef06ca)) (q (w 0x33b43f7432b84ea 0x2f9e0c98e5e975f 0xbca4f7cacb13dd 0x3222565c0f31ef2) (w 0x18f419587ef02fa 0x360a0bec27519da 0x116420381411d26 0x70400488cf0a22))))) (q (q (q (q (w 0x194c17782b105e6 0x5f40c48e8501a2 0x32a213ac7ef0c7a 0x9d47c085a90a2a) (w 0x9d60be8a4309ea 0x9d43f7818918a1 0x2213ac17d19f2 0x3dc07a81971bc2)) (q (w 0x16a4774850f1a5e 0xcae52186530566 0x193c34d886b0fdd 0xfe4248450f8312) (w 0x14561a28a888a23 0x5f413a832b0a1d 0xd940be8cf90c7a 0x2c041ba417d9192))) (q (q (w 0x205c787886484eb 0x3dc43d1432b8fca 0x3682287c80f0faa 0x22cc33b850f18be) (w 0x273452e463d8312 0x21ae1fc8f65102f 0x5f2467c28d0cfd 0x34bc7a7417d9082)) (q (w 0x35ec120893e9513 0x30665bb86489603 0x31b473d82711221 0x194c58083629223) (w 0x24460be88451222 0xacc457824505d9 0x211448a89110ca6 0xfe42538f649223)))) (q (q (q (w 0x314625e84e09603 0x327a636ccb50491 0xde2644c24319c2 0xf5c4824ae195c2) (w 0x338e4818362996b 0x65a687c4f115e6 0x32243294d1799ce 0x2f9c68b819506c6)) (q (w 0x33b40be88451222 0x21146768d0f108a 0x2112420c84102fa 0x35fa420c84119f2) (w 0x8fc19648458562 0x35fa488cd4505da 0x2bb411b4c89856a 0xacc0178b629a1f))) (q (q (w 0x13c45b0867e96c7 0xcc2505c2b31416 0xcba68dc141040e 0x2bc0044d1d9efe) (w 0x352625984929a87 0x2dc26a5c4b30fcd 0x10646824b71856a 0x2812682c40706e2)) (q (w 0x21140044d7b9e5e 0x32ae1f38caa9b63 0x3a1a682cd051845 0x2a441ba4de1861e) (w 0xad452085e49523 0x82630682089c87 0x92272fc3111371 0x39be2d18273035e)))))))) (q (q (q (q (q (q (q (w 0x347273dca5f1049 0x26144344d1d97a6 0x21ce43088731e7e 0x4424c2ca411861) (w 0x221cbc3970736 0x844150439b9416 0x282e2d18c308543 0x356a742c05b115d)) (q (w 0xee40164d5b816a 0x3a1e245899c805b 0x112c1f7837f133d 0x52407b84610892) (w 0x1324418499f898a 0x31424cfc99f0993 0x30643094c518302 0x116422f89af1342))) (q (q (w 0xfe46af8c291aba 0x3ade0a4899f098a 0x2c4a5c2c4c51709 0x26bc513844b07de) (w 0x22a45c243ef898a 0xcaa589c14901ee 0x1d043ae88730ea6 0xbbc35c828d11ca)) (q (w 0xf2c2e282510476 0x317c0a18d29074a 0x138441d89e10302 0x2c4c1f784a51666) (w 0x267c0da898f0332 0x3adc17989a707ba 0x52426280f709e2 0x17a40f788648657)))) (q (q (q (w 0x8dc43986211016 0x1bac35b8945110e 0x171412883610dce 0x1ade32683a50796) (w 0x5fc62f86ed0f4d 0x113c35b8d290286 0x131425284e109b6 0x20ec195881d0622)) (q (w 0x136c23187bf1666 0x66458983ef094a 0x3adc17981b5131e 0x267c26280f709e2) (w 0x372a195c7ef0292 0x59235bc0f71882 0x17140c58225027a 0xa942ca8b73019a))) (q (q (w 0x3dc00282ef1ace 0xbcc0da898f06e6 0x118c4cf832b0d6e 0xfbc25284e109b6) (w 0x2c4c262814901ee 0x6d62628b131a02 0x3dc0da81c105e5 0x3f41f741b58292)) (q (w 0x6043be432b87f2 0x222c11d46b7898a 0x1adc40e8dd70622 0x147c62f87bf089e) (w 0x1fbc0cc8bd50896 0x2a8441988371076 0x3f40a182f31e82 0x193426283ef11f6))))) (q (q (q (q (w 0x3dc0da832b133e 0x163c5ae41438292 0x3dc1778d670652 0xfbc47d83ad05e6) (w 0x3dc0da832b0286 0x52407b88a90292 0xfbe2cf8c168287 0xafa0a1c1b50286)) (q (w 0x64c0c882f11b06 0x324c22f8a5f0a8e 0x50c0e08b470702 0x52407b81b50656) (w 0x13244cf8005098a 0x6d663187d48287 0x297215fccf706e9 0x273c4d784a70c5e))) (q (q (w 0x13145c989d90926 0xafc435432b87f2 0x124458084a50946 0x24195805d0276) (w 0x50c2628b7113ba 0x24d445142bf87f2 0x131467b41b5836a 0x169c2ce85688657)) (q (w 0xcac3098a35032a 0x128c1ba8d950bc2 0x241d98491094e 0x3f44d781431732) (w 0x13141fc82bf09e2 0x317c0b5432b8292 0x207449a83228b1f 0x2cac2c781891016)))) (q (q (q (w 0x129c1688117098a 0x163e1fc84c50922 0x163c3f785a7049d 0x28fc39a869b0cf2) (w 0x175c174862d1076 0xddc273832b051a 0x1545328d9501a2 0x20cc6dc82d10276)) (q (w 0x12442518375106e 0x50c5cc80090766 0x3f44d7844910ee 0x13141fc82bf09e2) (w 0x328c52b42d18292 0xcae0c0862f05da 0x163e15a83fd0bc9 0x22168c2d10991))) (q (q (w 0x3d4612462d8286 0x50c262862d0d6f 0x28ba316c4c90292 0x30cc30e837707ba) (w 0x1cbc3c68887147e 0x1934262877f0f0a 0x26ba35cc51f09d2 0x129c262843f1832)) (q (w 0x16640ca85968ddb 0x165e25384c50c92 0x129c26286ed09b5 0xd8c0c5477d8292) (w 0xbcc12188cb0122 0x13840a18c17130a 0x15409d84c5094e 0x28ec69484630282)))))) (q (q (q (q (q (w 0x19241b783af07a6 0x1df461184a70b2e 0xb443168143098a 0x524253899d0292) (w 0x150401c83a28277 0x90e64b83628073 0x12422cbc6b90855 0x10fc4d786b9875e)) (q (w 0x5244de843f898a 0x17a44ad477d8c5a 0x21ae22784611076 0x1df461183dd137a) (w 0x20dc0a48143098a 0xb4441c813b107a 0x165a3bec833106a 0x19ec61945978bd2))) (q (q (w 0x2b5433dc64d0c72 0x13143178ce507ba 0x20ec25289af0ae2 0x20e43be849b0b2e) (w 0x4ec41e883505a2 0x4ee0a48833106e 0x16c5ae858b1365 0xb4426284a71a52)) (q (w 0x524316813b0766 0x261421f84da8efb 0x1244694805b1aee 0x13cc0a184c51612) (w 0x18b409d82d10766 0x62442548738292 0x1e1c3ab8cb9103a 0x1e1e168864d0c72)))) (q (q (q (w 0xe40c581930485 0x6d618881b48073 0x12640c484410071 0x2d740da805b103a) (w 0x20cc27187870ade 0x26bc254849b106e 0x1fbc25184a506ea 0x346c61880f30f7e)) (q (w 0x12c42d38007098a 0x50c27983b310e6 0xb4441c883b0bd2 0x18b409d877d107a) (w 0x14fc23240398292 0x169c68d80390c5e 0x128c25889af06ea 0xecc3be8873094a))) (q (q (w 0xb4427984c50276 0x132431680070292 0x6544bd89d08073 0xdcc1e58b1e8277) (w 0xebc0a084948487 0x10fc4d78c3105a3 0x131435b800909b6 0x326c15f85a30286)) (q (w 0x10fe0a484c90072 0x311c4a488e702d5 0x62462f87d91016 0x3cc3df81b5103a) (w 0x131435b8a0b01a2 0x20d42d187ef0286 0x20e441e85e90b3e 0x132401c8c9b057e))))) (q (q (q (q (w 0x2b2c0c5416b8292 0x14f44b285c5050a 0x27c419782a5032e 0x5ac0a0833103fa) (w 0xdd42718b4b1076 0x129425184a9135e 0x167c21f849b094e 0x132435b80090072)) (q (w 0x305c0a184c50292 0x5ae1cc83868073 0x1f64405849d17c1 0x322400441b59062) (w 0xfe4249849100ba 0xafe0a48143098a 0x3d6c5448ec1032d 0xe42d285a90276))) (q (q (w 0x138415f818909b6 0x144c405443f898a 0x20d462387d91e36 0x2602220c83d18be) (w 0x1314168800907f6 0x62421f844088cb 0x16a43f785a50302 0x26bc23284e10072)) (q (w 0x50c0a484c509b6 0x17a415f88388287 0x18842f389d1107a 0xc441b086eb110e) (w 0x1efc0a1881d04ba 0x131426d844f08c6 0x20ec41b81490c9a 0x50e01c85a90fde)))) (q (q (q (w 0xafe0c4832f0881 0xafc40e83111161 0x1bbc3c68753051a 0x1efc21587890efe) (w 0x3cc41c83dd18d6 0xdf42258877088a 0xe426284d906ea 0x126c41a88370292)) (q (w 0x20f425484a3094a 0x13d445042bf894e 0x305a21fc3f9087a 0x1ae44f441438286) (w 0x138c15f87ee8933 0xe426285a90b4a 0x305c0a484a5135e 0xdd20a1c83b0286))) (q (q (w 0x267425284a319aa 0x52401c814308c2 0x6d677981b48287 0x202a0a1c1430991) (w 0xe215fc7d90a2a 0x124201cc1431cb2 0x1fe20a1c9e90766 0x35c6c845138072)) (q (w 0x22841c084651016 0x1de436989af08be 0x118c3df83070c42 0x193422785130292) (w 0x145a316c83b0bd2 0xe0435bc51d0332 0x97c23285b70476 0x6243d38c5f0882))))))) (q (q (q (q (q (q (w 0x1fbc53c881d0302 0x1afc3ab862d0b52 0x18843bc87770dde 0x193441e85e90ae2) (w 0x1efc18389af089e 0x144c41d814908c6 0x245a220c837106a 0x18b628981ef01ae)) (q (w 0xb4410586e50659 0x16a43f7862d1016 0x2ddc24a843f022e 0x110409d86490796) (w 0x20e441a84f51cb2 0xc1c4d7845f09c2 0x131426d84630f7e 0x144c0a4899d1076))) (q (q (w 0x139c57c83fe8277 0x18843b8878d0b9a 0x20f41ee843d0bd2 0x4ec2d28b8f01fa) (w 0x116422788390c9a 0x1efc18389af08be 0x20ec26284db08c6 0x4ee2898149133a)) (q (w 0x15542d189590fdd 0x11941d287290016 0xa6c1ee880b0922 0x314c61982910532) (w 0x1cbc4a2878d033e 0x20f42f486210ee2 0x117c227864d1666 0x118c3df8307135e)))) (q (q (q (w 0x267441d84c509b6 0x20d427485130292 0xdb2168c8331072 0x165c435838d081a) (w 0x5c4d783b9085a 0x1dc439784ff147e 0x1efc183844f12e6 0x147c289814908c6)) (q (w 0xdb641c883509d2 0xf74619838d19d5 0xdb441e86ed197a 0x28fc27f8377002e) (w 0x25cc3b8872f0f1a 0x13a416888370a3e 0x113c2168839106a 0x1efc18389af0772))) (q (q (w 0x20ec26284db08c6 0x20cc2898149133a 0x35c17242d18276 0x194c2d387ef0346) (w 0x20dc4b987790da6 0x20cc27982d115f2 0x26bc3df83070276 0x131426d844f08c6)) (q (w 0x5244ce883b0a26 0x124c0a18d428277 0x1314513844901fa 0x61c40e41438292) (w 0x144c18383010f7e 0x11240578ca685a3 0xe601c84c50926 0x2ad209dc13b0991))))) (q (q (q (q (w 0x2d4171800901a2 0x18842f385e1051a 0x1d1c3a186d3110e 0xc1c227864d098a) (w 0x2d628984630f7e 0x2d44f98e59106d 0x124c248805d074a 0x2d6262813b07f2)) (q (w 0xe422480ed0011 0x139c27880b51abe 0x20f44f4837314ba 0x124402e88351076) (w 0x131409d83f90926 0x30644f440398292 0x4ec1fc8039016b 0xcb201cc149098a))) (q (q (w 0x26740a4436d83ca 0x26bc0a140398072 0xe409d83f901fa 0x20ca01cc4c90292) (w 0x179c29a85710cf6 0x18ac317883707ba 0x4ee41d8b4b19ee 0x126c26284e305a2)) (q (w 0x50e41e88390072 0x221c17286b70c3d 0x3443c487850da6 0xdf441b844b0856) (w 0x126c32684c51662 0x17a441a85130072 0x168c74143ff907a 0x3441bb8a970cea)))) (q (q (q (w 0x13146b4844519ca 0x12944d78513094e 0x317a215c8330072 0x8ec40e843f8312) (w 0x9443f783610346 0x147454b85c50b46 0x1bbc35f87710c3e 0x19ec3b2878d0ade)) (q (w 0x20dc21583dd1866 0x144c24d864d0b2e 0x131425289af09c6 0xe4253883d0bd2) (w 0xffc41a883309d2 0x26bc2518375094e 0x131409d8039094a 0x13d441e88390936))) (q (q (w 0x128c1ba88350286 0xe425384a5135e 0xa644a782e68277 0xcbc3f7880b0346) (w 0x13cc06884b10b4e 0x14d462182d31066 0x122424585e70c22 0x33dc315862f07ba)) (q (w 0x138c168883b1696 0x144c41c84a7098a 0x128c2528375135e 0x290a0a1c13b0072) (w 0x2b1449b43ff898a 0x169c3f781a305ca 0x1dc4369872f182e 0x20dc28f861f0ef2)))))) (q (q (q (q (q (w 0x13141ff883307de 0x12944d785130c9a 0x20f42f481430276 0xfbe41c8039094e) (w 0x68c11e843f1a1d 0x97c4e043ff8a26 0x15ac0c4856f0f4e 0xffc45881e5103a)) (q (w 0x1b3c36488f10dce 0x169c3f781a305ca 0x13cc24480d10962 0x14d46728c431066) (w 0x20ec5a5862f106e 0x126c26284e307de 0x26bc253883d0a26 0xe425184a506ea))) (q (q (w 0x297209dc1430276 0x12941ba84a719ee 0x131401c83f90946 0x50c64d8b028287) (w 0x280c30f43ef8276 0x1cbc369877105c6 0xb4428f8a3f0e6a 0x20ea168c5130c9a)) (q (w 0xfbc41b82d119ee 0x344595814309ce 0x20cc1bb84c51ad2 0xdd44d7887706fa) (w 0xfe401c84a3094a 0x12c201cc1490276 0x4ee4e68a5d136a 0x18aa01cc0390991)))) (q (q (q (w 0xfcc4f4414396d6 0x25c43ce414986e6 0xfbe1a7899685a3 0x2d221ffca1710ed) (w 0x764664442b8a5e 0x11066d2852f1b6a 0x118454d83f114a5 0x106c21285e288cb)) (q (w 0x5264db8148884b 0x29aa258c5d90875 0xe444744c58b0a 0x144e4b187f68993) (w 0x165e32d865510dd 0x120c2f1cde7109d 0xe4480891d107a 0xc941a287d88c5b))) (q (q (w 0x367c762869311ca 0x195c436464d8072 0x195c41b46758caa 0x19d450981b50cf7) (w 0xe445a41b58072 0xe409784828d6f 0x1b3e440871b0d73 0x14e4068891f0d6d)) (q (w 0x6044fc8bef1886 0x3441ee86ce8dcb 0xe646218857088a 0x138c4fc86e517de) (w 0xe445946e58936 0x344569862c8ddb 0x1c6e01c8b0e8c5b 0x1ca6410833d0bc5))))) (q (q (q (q (w 0x1cbe01c8ebb1b0d 0x13bc1e789cd0985 0x3443264735957a 0x1c7c5e583dd0892) (w 0x1fbc4a481ef0db6 0x1f646cf88351a02 0xe4267883d1062 0x19362678a5f0936)) (q (w 0x4bc0f789c711a9 0x20f44188835103a 0x138c0c0817f0fde 0x133c18a86e50b46) (w 0x372406b887c8dcb 0x297c37247438072 0x293a326c64d099e 0xe476146e58bfe))) (q (q (w 0xe40d188f88e8f 0x1df63cb86b88eef 0x299a3c2ca2d07ba 0x38fc3cc4787879e) (w 0x2dbc0cb47898792 0x25ac397478d84fa 0x19d43cbc49b025e 0x284c39447998c9a)) (q (w 0x193433a849b0f32 0x21740da47298072 0x1cba0dac315099e 0x6d2425c345024a) (w 0x1e120dac7290c9a 0x19d424d8ca30e6a 0xe426781b50c9a 0x20c43cc84cf10ba)))) (q (q (q (w 0x20dc36b8834836b 0x294c55c862a8daf 0xe424d8ca3025e 0x195c32c88268e53) (w 0x1e5e32687970f0b 0x126c67c86d70fdd 0x193439a812f099e 0x1b5e3cb84cf10ba)) (q (w 0x141e31385070bb9 0xcac3ccc0d70fa5 0xf7466f86cf0f6e 0x138c5168345030e) (w 0xc5424d8ca30e52 0x1e5c36b8a31099e 0x133c42e864d036a 0xe43be41b58f2e))) (q (q (w 0x193433d81b48657 0x5fc27141b59062 0x1b5e2cb88748c9b 0x212a0dac1b51079) (w 0x20c441d87d90caa 0x6d424d84611a7e 0x1ca672687ee836b 0x20f23bec69b1179)) (q (w 0x24745cb41b5836a 0x367c35b8a1101a2 0x1e5e01c83151062 0x1e5a435c6cf1061) (w 0x1e5e0da84bd0936 0x2074439c65d1075 0x24946ed882690ef 0x1e5e43b879690fb)))))))))) (q (q (q (q (q (q (w 0x1792445c6410b7d 0x228e2248c210162 0x22ce192825117c5 0x22d601c88f302dd) (w 0x2a423cbc4cf0f2d 0xc2c33448cb8b3e 0x23e607b8b3c91e7 0x1e5a47dc58514cd)) (q (w 0x6d23cbc1b5120e 0x7bc193491791da 0x1c8434d86791e12 0xe418a812f0906) (w 0x36844738326924b 0x249442781ef1b3e 0xf74271818918be 0x13c42ef85dd051a))) (q (q (w 0x126c68087ef152a 0xae2492c0390f2e 0x251622485e101da 0x252641d865b106d) (w 0x253e433865b10c5 0x256e42a865b10a1 0x17844a280b101f1 0x20c24a2c449144e)) (q (w 0x25ae1ee89490656 0x25167868315128a 0x21024b9c27509e1 0x24944a289819292) (w 0xe43cb81b50936 0x249425e81b4924b 0x4bc5408482924b 0x316a4a2c03918be)))) (q (q (q (w 0x1f0c0f781a301ae 0x2514427884d0ffa 0x13c462f88a307ba 0x138c54a8189030e) (w 0x1e5c68087ef0936 0x21aa4a2c039062a 0x9f42e28ce507ba 0x25947a380d1032e)) (q (w 0x1e5c24d8945152a 0x6d449286030c82 0x251601c8eb890d7 0xc544b589731145) (w 0x21ac48b898106de 0x249430087970936 0x138a435c039036a 0x18f601c83150c7a))) (q (q (w 0x2c3422580250385 0x245e2d284ef06fa 0x249642f865b10b5 0x13f40d185b31005) (w 0x5d434a87310a06 0x228c068837709ce 0xe418a8449088a 0x1ae43be872082eb)) (q (w 0x4bc492817507ba 0x32ec62f863d12b6 0x1fbc24d88ed122e 0x1e5c4358a5f19da) (w 0x2ba41ba4175836a 0x140e2c2859f162e 0x5d60da84bd02e9 0x5d44208a5f1291))))) (q (q (q (q (w 0x5d601c879710d6 0x5d22d9c0d71169 0x5d60da8907099e 0x5d422fc45f11d9) (w 0x22e44134175836a 0x18f63dc8360836b 0x20723bec0390f15 0x1e643db479794fe)) (q (w 0x120c08f8d7b0f33 0x21ae01c8a11123a 0x247c43a865d1059 0x28041598a349147) (w 0xf742d1886b1173 0x2a5451684f11356 0x202c1e788a30936 0x5d465184cf0986))) (q (q (w 0x2f7c6cd82e090d7 0xcbc146881d0f72 0x24743698483022e 0xe424d8a110c9e) (w 0x193c3778796923f 0xb443f347978072 0x2f7c377869b182a 0x22e440e87970c9e)) (q (w 0x26ac2d187ef18be 0x6144058a9509e2 0x130c27183cf10d6 0x228c2678ca302ea) (w 0x326c5cf42d18072 0x106c4e68445145a 0x133c65182d106e6 0x1e5e3dc835c85a3)))) (q (q (q (w 0x247c32786ef103a 0x168c1ee87ef1172 0x2a5427889ab14ba 0x118c26183cf1016) (w 0x328c0ba82d10842 0xb4601c88a3099e 0x108601c87b914f9 0x20b441387811049)) (q (w 0x108601c88a30842 0x3ab45ef8eeb1dbd 0x108440e87818072 0x16c6d844218936) (w 0xacc457832f1daa 0x33e43f784c30842 0xb4426781751016 0x247479784828843))) (q (q (w 0x22e2435c0391422 0x21aa48fc65316c6 0x10842788a5d07ba 0x20f2210c49b1146) (w 0x18b4502495b9a9a 0x1fa2316c0391422 0x18b4757811f1e4a 0x126c40e895b0072)) (q (w 0x108423188a3099e 0x143448442d185a2 0x273422c8445145a 0x133c65182d10836) (w 0x1e1c4d78b4c85a3 0xc045104421899e 0x24c0b8462d8c9e 0x1e1e23184e28127)))))) (q (q (q (q (w 0x29a24b5c1751015 0x260626789738836 0x20743c0c7810f2d 0x176c19a47979146) (w 0x375c11c81e50ad6 0x45c3cb818518be 0x247437786bf0906 0x228c24d8a110c9e)) (q (w 0xe41e783c907ba 0x255408b89e4866b 0xcd432988b90ac2 0x1fbc45184cf0936) (w 0x130c1e783c91226 0x1364516803907ba 0x26044b58421099e 0xcd665182d10e6a))) (q (q (w 0x209c41185130eb5 0x193c37787811056 0x2cba3c0c0391146 0x2a741774335866a) (w 0x1e041598a350bc2 0x108419a844f08c6 0xf244b589130fde 0x1cd44c084c3079e)) (q (w 0x1ff2168cca305a2 0x13c44c0891f0c5a 0x228c2678ca3152a 0x21540ba880f10ae) (w 0xe416888210fba 0xcd450985e2866b 0x1f741a788a30936 0xe4168882110ae)))) (q (q (q (w 0x178e01c8e4c866b 0xf3c1e489130e51 0x10844c088510986 0x20841a783350e6a) (w 0xb4442b880f0fba 0xb4601c8ca302ea 0x247419acad70fb1 0x2b5a316c0391422)) (q (w 0x18b432a87e71d6a 0x1ca60c4883d18be 0x1b523c0c62d1079 0x1f344028db301ae) (w 0xe43c0883d0caa 0xda4128828718be 0xf7439484e308c6 0x1fbc5d2898114ba))) (q (q (w 0x328c6808a951936 0x133c168896b0ca6 0x111428688168e53 0x106e267841b08b2) (w 0x35ea22cc6750dad 0x14345bc86d78072 0x20f431683dd14ba 0x133c329841b08b2)) (w 0x837 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,126455515504777),(17,119311374540943),(22,5679582271037008922094170879959050),(23,16040878255),(26,315820256229609858803340839610314967425169),(28,95),(30,128103306305670),(43,1004403334030155942),(44,8781708622316568699019),(50,5903665253400680947805),(62,1697181528371671154694),(63,8781442908838572466311),(66,11678122127),(67,117659959230615),(73,86444690077015596121964570),(75,7563957791726800871560),(82,127242468005662085500534803),(83,65289816489413132611166344),(84,990879889489027212),(85,116560246309013),(89,73148203422957272563351750),(90,9335106465670394241234),(95,17833685210871661313736710),(99,8117409665079062012051),(126,129207314825421),(127,9335146994218279608473),(130,69955552220664109067963232467118645286),(131,1094477526070509718),(141,224852074258438),(152,1824007880823758854),(153,9335110971469245931693),(155,8966117539901095518355),(157,5111781311830805546181079336722632),(161,623997044361407791259945992392),(163,119859250954395),(164,8966171584196136050888),(173,121508115734677),(181,128108541304966),(186,1094496220117393467),(187,122056328028305),(188,12953297049),(190,76171477220687430374391902),(193,12953264273),(198,911232676960712175905661231149),(199,222104838832168),(206,31131758528153741401669642),(207,13208413748962376736809),(214,6125540256393235927987932551790632),(216,8781442908838773792903),(218,8855301932278463569979),(220,5111756551216299013700069774164103),(225,71939609680754869359984774),(227,8486326528306989719699),(232,891425031574052344718489616454),(237,9003105606937009897652),(243,11142099159290017587238),(249,17531121683048928624328710),(260,626472622208528154501192302766),(262,71939831077705953421156518),(289,73148756843296081651089613),(309,33851841631294956146851856),(314,69823657410009293121011916),(336,282266651374322594358569009170),(337,282275719203508000156018958354),(339,100617461899411),(351,1414232548045725746),(360,623996742166760800759678763164),(373,16980476123),(393,36269877760486248263516184),(397,91276150149420264703877134),(398,7505387856700126030729720984199195),(405,576511335945879611),(410,1558331241366511698),(416,11585118260682304167978),(421,15089729419808786939933),(426,37478951172067865624117276),(429,7708107968796173888456230609363004),(438,12550815787),(445,846849518089057878094811643976),(452,76472675234545006568734776),(459,905332936777318548),(461,5111781311830436381587432015020166),(488,8154384215269987958920),(503,114852565058373786924490781),(511,73450766923757856256327884),(519,921139219441970303187357696050),(523,10183021592041931055122),(525,5111781311830805514648184625004635),(528,74962293205222907937743048),(530,1094498969097773234),(533,75264524673637914204905686),(541,9187577560622870315190),(543,106113676992527),(544,75264524673637914204618926),(550,69823841904471627846181014),(556,138555110064257),(557,136903762043084),(559,139103053750487),(562,9187573055922389033160),(563,119311441690777),(567,136903761952921),(571,136905372786904),(587,8670960626972128403595),(588,8634076146574324023435),(597,139103053766856),(598,121510733349021),(600,75264598447100660375011507),(608,139101979648157),(610,76473450493254742402875596),(611,34760233285634986286137366),(612,3383424),(613,70374582861849),(622,122060555944025),(641,5132051341429416913487285288861900),(643,75264635376620353927921863),(645,128106460790951),(647,86446239720617425618026543),(648,8966117539901095993546),(649,9150449851754151936057),(650,1414199006430904349),(661,995407130629849244),(664,1085498367583789232),(677,517286689427102108695301729244003095109658),(689,1085496717980573866),(691,1062978719843737770),(703,33853944816841031007174696),(704,37480722275684918531293224),(708,76170517971993845298725019),(711,1094498968694874259),(715,138554572284025),(717,5111781311226268831380319266767016),(729,252231818252861465),(753,62126769537071),(761,623994324130717185556325417147),(763,7627107077052457967525339046019156),(773,136903694917813),(774,1139547061408899245),(785,1139544311555875029),(798,96723215973969597569703984),(801,76473745654672369502593229),(806,122060287484049),(807,28992077918),(816,14757976291497346990144),(817,213856219643910),(818,75263601827462591728287792),(819,218254266155014),(820,213308745809960),(821,34456525915544702910005266),(822,222652312666118),(823,224851335921670),(824,224853617901608),(825,3449143),(826,136355549028477),(827,3514655),(828,3547451),(829,16107184253),(830,2269453),(831,9298276039463032750258),(832,216057524879400),(834,14698422429),(835,3449113),(837,3416349),(838,3514653),(839,3547421),(840,10589007627788311298108),(844,1121529912374952103),(845,3547423),(846,218256548134952),(847,220455571390504),(848,3187043),(849,3187015),(850,162181455118376),(851,1004405532986228875),(852,3186987),(854,162179173138438),(855,218258695880776),(858,2711851),(859,119859250724886),(860,1558296054712647739),(861,166582320021518),(863,3547439),(864,139104932790485),(865,3186995),(867,8117409651884519751819),(868,3383607),(870,15532703475857474396182),(871,414381199000559638),(873,3547447),(874,3468204084480583057422),(875,85770497646614),(876,71939757254709658328088714),(878,4612231017210527318076),(881,3350845),(882,9187573055923462799541),(884,3121473),(886,3506304),(887,3547457),(888,3318099),(889,3099395317538511470598),(890,222656742391880),(891,11806479192865622130736),(892,157236001693722),(893,224306009833544),(894,576509136654090295),(895,1842034374364004401),(897,3911088087781599674378),(898,106114953126033),(900,46184589230096),(902,1949915),(903,3088727),(904,2842967),(905,3449175),(906,3514711),(908,3383643),(909,68723839295536),(911,3514715),(914,1824024375511933004),(915,74962293218733705410248872),(916,41875712506518261118133298200816353371),(917,4206317070396749398031),(919,601677549331022881359477039130),(920,3449191),(921,11585073225236054728730),(922,76171292811814381706494108),(927,127005875372078),(928,3416427),(929,4722659249834464329753),(930,3481963),(931,562999985562935343),(935,623996742093050394455605608648),(937,13651153631026661179442),(938,41875712504042078660114793304267882552),(939,3481969),(940,16980476021),(941,38690090848697360352739384),(942,3416435),(943,3449203),(949,36272091640020210794725428),(951,11585118278274758623261),(953,16175054894),(954,7627097171416228316220263823319101),(955,4722830383870988599310),(957,309521584107542002496432750657),(958,70373106745392),(960,1134992876595011666),(961,14899478621),(962,131954281291901),(963,122060220399769),(964,8892402629446767059117),(965,576512433712496688),(966,75264598474116759373095080),(967,11806492703664504242205),(968,28186771550),(969,28455207006),(970,122060287451281),(972,819740904289173527),(975,864786795631353905),(988,1116992773347090489),(992,117659959230487),(1013,819750799357165583),(1014,1360113478899417105),(1016,1080959577744744497),(1017,9150639005139001606187),(1030,1288077326143430681),(1056,9150584965792367902814),(1058,118210050842771),(1059,132504104468526),(1061,73446966471072129072193565),(1070,122060287778973),(1077,702631916788736082),(1081,16644055105),(1083,16644571265),(1084,3383583),(1085,38689094508320955268513809),(1086,136355549544577),(1087,8486340029205837258813),(1088,157236270161942),(1089,783720353071489158),(1090,12550815771),(1091,3449209),(1092,1094503917638443206),(1093,9335156015712863846621),(1094,13872496542763753201752),(1095,27717009502),(1096,38690090808156164995727385),(1097,4722911482202540408888),(1098,1697914241036337190),(1099,3099395317540793450536),(1100,3481959),(1101,38689869460746878073749542),(1102,4722911475605470642232),(1103,4464634545523806421080),(1104,74962256325246109491986630),(1105,138555109671041),(1106,1058448728514674830),(1107,11142297321521979711530),(1108,100617059221639),(1109,38689426680315922522431502),(1110,12550750235),(1111,133603213631658),(1112,1441214007528063023),(1113,777498282214116557287411892239),(1114,252231818252861462),(1115,2482463),(1117,792347517355773034457530327096),(1118,157236270161934),(1119,11142315338119512449038),(1120,1094477525801844870),(1121,11437526296992653131814),(1122,9003105606939157643476),(1123,222658688614417),(1124,1581213),(1125,76473708761182573487096008),(1126,1062978716488294539),(1127,9298276039463032750131),(1128,3468204084480851525646),(1129,139104596893867),(1130,4611978784841981575194),(1131,139104396075240),(1132,27506272503542194532073478),(1133,1044962122311065775),(1134,136904768675993),(1135,9335137999664885547210),(1136,1121530463808848073),(1137,132504104542368),(1138,3416379),(1139,2580767),(1140,102814874558598),(1141,4612208486017445404701),(1142,16980353224),(1143,16980336800),(1144,3481903),(1145,14315218372491477352488),(1146,2810143),(1147,1292580925569687590),(1148,8191327264457543311495),(1149,9335169526511544615112),(1150,106114617548960),(1151,9335052420824927125704),(1152,3416445),(1153,106114953126063),(1154,213310893555784),(1155,139104933011672),(1156,1949911),(1157,73450766937256008875434158),(1158,12550815883),(1159,842267148361449518),(1160,6899906539617705623720),(1161,1062978718233223343),(1162,16174817455),(1163,4929207435329477451757677033472174),(1164,1139547611231699122),(1165,1094504467595583658),(1166,3416411),(1167,5111781311830436557249261851861175),(1168,1139547611097448664),(1169,1139547611231748312),(1170,1117024664419311718),(1171,9187528005075795230806),(1172,106114953109664),(1173,132504104575136),(1174,1581209),(1175,1044962120432017583),(1176,1040432130981970062),(1177,8929260079443331440723),(1178,1134992872366907451),(1179,13208413754460270542886),(1180,1085498363892539559),(1181,1035930179346415643),(1182,70375052591118),(1183,102816619602090),(1184,102816619372691),(1185,1085498366644265136),(1186,102265051414550),(1187,132507123916849),(1188,16644964481),(1189,11806492703664302841873),(1190,8486484158686758821927),(1191,1117024664687747178),(1192,12550750259),(1193,12549775403),(1195,1918659564040838266886),(1196,32340684347767820887670790),(1197,138548934615101),(1198,11142315338119445266446),(1199,9150639008432972570679),(1200,100615380688935),(1201,1116998270905163831),(1202,16174817449),(1203,1139543212648243404),(1204,13208332681418425950255),(1205,1094496220117393594),(1206,1071985919098314891),(1207,1071985919098216587),(1208,11806461178466844139537),(1209,8486502194534135013576),(1210,1139543212648317098),(1211,16980344949),(1212,1139544862318485724),(1213,1117027414004408500),(1214,67103316034431699526033555),(1215,139102986346675),(1216,1035949424760234184),(1217,1103514963975757970),(1219,16980344941),(1220,38689574254271261716135983),(1221,132506990731465),(1222,11437765008663691845682),(1224,138546586230899),(1225,13873000952519625211960),(1226,1080943079768596527),(1227,14020088508102268911676),(1228,83568722632727),(1229,14899912915),(1230,16711909591),(1232,121510733488328),(1233,76171292834334579537576138),(1234,7084252354570109820987),(1236,121510599164104),(1238,134704738697353),(1239,14564384972),(1240,16711885004),(1242,121510196502728),(1243,14832853192),(1244,113643749955257344492765209),(1245,8634112159971199967296),(1247,136903694131305),(1249,1914056233065988110),(1250,8855486591412219510928),(1251,95667175825457),(1252,119311374540934),(1253,8966117539351138853014),(1254,133605831188693),(1256,16980541659),(1257,999917328870744214),(1258,819734300642893839),(1259,118209782145162),(1260,999919527894032538),(1261,157236001456153),(1262,1094498968359362743),(1263,14564294809),(1264,122060556214417),(1265,4612231017210527285304),(1266,4722789871818260496410),(1267,1099011915513651410),(1268,8634076146574324023500),(1269,3468240117676453838862),(1270,1441220604597829661),(1271,4237642504136466491769222900821201007961079848),(1274,1121528814340202672),(1275,931027632500577703823795560473),(1277,134702725243050),(1278,1288081174434127894),(1279,3911052058430999183366),(1280,1099011914909311159),(1282,70375052623894),(1283,391843957598208026),(1284,544983389170769934),(1286,837765199746654355),(1287,14765260889),(1288,27918336094),(1290,576512435457318934),(1292,4722929496601989464156),(1293,601709892007997355495731306649),(1294,4722789854223926706202),(1295,4722789853673566847002),(1297,4722789852024635015190),(1298,38690090763120168722120729),(1299,999917878962176135),(1300,36573880323514957748928556),(1301,14899970137),(1302,8486502191785355919560),(1304,16712106199),(1305,1053945129088696492),(1307,1035928531555958952),(1308,116011027546259),(1309,130307027828941),(1310,1067475171974742216),(1311,13208413754460270772294),(1312,14161469587),(1313,15772475614),(1314,136904701575337),(1315,1121529913046130869),(1316,1396163716999209010),(1317,8966176093294126874824),(1318,8781695141208057888968),(1319,1121530463808970968),(1320,1139547611231781084),(1321,1121522765482574024),(1322,11585037213481465954351),(1323,1080992019110232231),(1324,1121529911972389045),(1325,1558296054712582203),(1326,9298276039463033012434),(1327,16175161566),(1328,14967054529),(1329,136905573965977),(1330,8670969634171383144587),(1333,8781713157805590659276),(1334,139104530301141),(1335,12765845008632473411666),(1336,14765744344),(1337,13873000952519625441368),(1338,136905372827879),(1339,16040820952),(1340,11806425149669825175577),(1341,12282380423),(1345,34456525915544701768908806),(1346,132504104632497),(1347,132506923311277),(1349,1414166021082071069),(1350,36573289955642605348159528),(1351,1288079527045947421),(1353,133605831123122),(1354,16175128798),(1356,1842129483595890698),(1359,122060555919505),(1360,122059549286545),(1361,544987236320862256),(1362,69290938346567771454956415572857290778),(1363,1071984270166769703),(1364,264944558653512676857186967592),(1365,1288079527045734425),(1366,9298280541963685781725),(1367,999920078252826651),(1368,133603213631642),(1369,136903896260813),(1371,1121529914053157077),(1373,37783396492986990186438681),(1374,8966180598543021744346),(1375,1666430276203339858),(1376,32038452888361113923944458),(1377,9335142504913780318426),(1379,129205167063215),(1380,14765719767),(1382,1666430276203339874),(1383,1139547609688015048),(1384,157240565358647),(1386,16711876725),(1387,1558314196654506013),(1388,12550619187),(1389,12549775387),(1390,3039579),(1391,66498742309027761852973196),(1392,3173164278885084381190),(1393,37480832969660159670714408),(1394,114852675792886373922201692),(1395,1085494518957662409),(1397,76171477315286115515269330),(1398,105560699969583),(1399,1094504467595583690),(1400,8191327264457341984921),(1401,1139544311555612853),(1402,127005875314838),(1403,15906463915),(1405,8523395679382683443335),(1406,1630361895557636173),(1407,36271648864101102147436584),(1410,6604614492306805293111),(1411,74962367014719950362837190),(1413,8560081976655523029137),(1414,1071983720075436198),(1416,8523395679932774531207),(1418,1139543212648243401),(1420,102816082534539),(1421,129205166907531),(1422,1855553419583356976),(1423,73148203431966121018425546),(1424,4612109392530448465962),(1425,14161502355),(1426,1089988771796639931),(1427,8633918497494803005611),(1428,14765711520),(1430,73148535482366097423524041),(1431,14497276064),(1432,1135039612953878729),(1433,139104395952333),(1434,599233709365912283561411625098),(1435,599233709365916789913845137612),(1436,4722789856972705759261),(1437,133603213631654),(1439,71939646596776408078729384),(1440,1139544862318362829),(1441,132506923630797),(1442,9187564047073665220781),(1445,136905372664009),(1447,11806492736650255753272),(1448,1441220604597854256),(1449,9335174029561080225960),(1450,139103993299117),(1451,139104932823221),(1452,139103993299149),(1453,1089973926376145066),(1454,1090000867967975594),(1455,4722888963654916227154),(1456,102816619602074),(1458,136905372663977),(1459,139104932995265),(1460,136903627743435),(1462,8929206035155875692742),(1463,136905506881717),(1466,1288081174165667865),(1467,1067475172176052429),(1469,1121529911972421813),(1470,1441220608355999797),(1471,139104933011692),(1472,139104597450925),(1473,76473745663681218024734920),(1475,9335174031211019157681),(1476,139104597401773),(1477,1085496717779247249),(1478,134702725243034),(1479,139103993233608),(1480,157236001693710),(1482,8966135553199758278773),(1484,8966117537701804040339),(1485,1121529913046376658),(1486,616567590404861637347895853268),(1488,1094477525197996179),(1489,17531416866987303042629638),(1491,1666466560019677234),(1492,76473708765688922161709228),(1493,12618090910408166268950),(1494,1094477524124123270),(1495,15772401710),(1496,626471110866718633786099810516),(1497,139104932790453),(1498,139104932839584),(1499,1139544861915709645),(1500,128106058031264),(1501,3468240117676453863438),(1502,139104530170037),(1503,139104530301109),(1504,4722789854223926640666),(1505,1139544862251368625),(1506,1581105),(1507,1135041812513890484),(1508,1135044011537268916),(1509,104575551798932480008347677),(1510,74055672631994578025996458),(1511,1080994218401956011),(1512,32038674276311596202786826),(1513,102816082509963),(1514,118210788794518),(1515,1085496717980688557),(1516,1058448728716075162),(1517,94018647244934),(1518,1094503917571096746),(1521,1071953480081825807),(1522,37783396483989687744757812),(1523,1089973376687399081),(1524,14020966716625669070901),(1525,1747432393037717551),(1526,1824007880018452495),(1527,14832697501),(1528,122060287836317),(1529,60487216347533177735584826015986638892),(1530,11806492703664504217625),(1531,1819489987075645487),(1532,133605831155925),(1533,129205167055002),(1534,1094503917571219669),(1535,981904030141407378),(1536,1121528814138884313),(1537,8781695141208057569449),(1538,133603213615274),(1539,8670987650769452613770),(1540,106114483224721),(1541,133603213394067),(1542,139102986313901),(1543,73148498426729119549341864),(1544,1121529913046163637),(1545,12550750355),(1546,157236269916174),(1548,9335052421375286984909),(1549,1103514961828012178),(1550,139104395583661),(1551,98416425255046),(1552,8966135548799832473746),(1553,8486502191235264069766),(1555,1094498968963571890),(1556,1094498968963571893),(1557,18438037404183536125165574),(1558,73450582456316567458594962),(1559,127005875363990),(1562,8855274904080005603375),(1563,111829918476942290041921591),(1564,164380478373928),(1565,1878064824006098994),(1566,4722789847626051567654),(1567,11437499272096421175334),(1568,16174817453),(1569,1049460773398061206),(1570,114857140314786375599358012),(1571,12483526683),(1572,1071983720074961031),(1573,9187564047074940698790),(1574,139102986543277),(1575,8634058074443668545626),(1576,139103120662685),(1577,13651113095330943262770),(1578,1121528814340243657),(1579,1139547611231772903),(1580,1071985919098724522),(1581,3468199578132176617486),(1582,1540279456911474743),(1583,9664061455),(1584,1080966175620202523),(1586,164378196393990),(1587,55012618834602977764950150),(1588,1071959527463968941),(1589,133055739748507),(1590,71939720181063231424790694),(1591,1139547061408858292),(1592,842272098110234792),(1593,824256600088977543),(1594,1085464278964977830),(1595,1085498363892572331),(1596,8781690634858845749382),(1597,8966189605742276296870),(1598,995415378779332754),(1599,9335124487216131694765),(1600,1139539913509036205),(1601,102816082665626),(1602,1080995317913796655),(1603,122060220760224),(1605,73450730043779953600913542),(1606,8634076146023963771018),(1607,968374537145409671),(1608,8670987648018593210506),(1610,138554706436213),(1612,1139544862318518449),(1613,16175194339),(1614,8486321992267675230262),(1615,1139544862251368620),(1616,76473561182699992212930731),(1617,1135028616763613340),(1618,122609775304850),(1619,67103352950441142543122578),(1620,127005875372207),(1621,111829881547431942942285874),(1622,1085496717980590253),(1623,76171514204273412018692263),(1624,623997044361407791257596911796),(1625,134702725259445),(1626,1747458783464456209),(1627,13577348635934797389872),(1628,111225640025577860217970735),(1629,122060287778961),(1631,139104396075228),(1632,1121528814205739184),(1633,1053963273782313164),(1634,914332989407846546),(1635,139104932954293),(1636,1121528814339752105),(1637,4908912643605202259445476209877192),(1638,13355929156955920621615),(1639,1094503917571219657),(1640,8043744303020015943879),(1641,6862999541770311876754),(1642,136904701575369),(1643,72846562340434514563203248),(1644,1121524415823773900),(1645,122060287778969),(1646,9150404799260976144438),(1648,134702456807590),(1649,12953485487),(1650,8597218688323234226386),(1651,12953444525),(1652,1089973376687440038),(1654,15772401839),(1655,76472675432724834878128272),(1656,122059482202265),(1657,1071984816164249742),(1658,136903694819527),(1659,1121518367436062921),(1660,15503966383),(1661,14698152093),(1662,999920624049823897),(1663,121510733488343),(1664,16175055023),(1665,13208386729564038815782),(1666,599232500440088165882096926854),(1667,132506990280879),(1668,12282093703),(1669,9187577558970112794774),(1670,74962256325246109491724454),(1671,11142698173774585741350),(1672,14462490573459618586630),(1673,1103480874954039442),(1674,9298280542513306984598),(1675,106114953109672),(1676,76171182144862937689759914),(1678,842273747377537158),(1679,9298244511517399384205),(1680,1139543212849234093),(1681,15973720225),(1682,981887535386345628),(1683,16174997679),(1684,120960977551514),(1685,102815746875531),(1686,12550594707),(1687,1053945129424298158),(1688,139104396075227),(1689,118209782366361),(1690,139104396075184),(1691,139104395952301),(1692,777502516148493539412450148399),(1693,16175128791),(1694,8892402616801242251433),(1695,121510599254173),(1696,1581201),(1697,85222285721734),(1698,842273747646120104),(1699,1135041812513841332),(1700,9335052420824926757018),(1701,9335169515515353694236),(1703,136904097628364),(1704,12953444521),(1705,981896331747737756),(1706,12618090910408166268953),(1707,4969792058857104899106426718453906),(1708,113643749955257346237980728),(1709,133605830647955),(1710,1099011914909573335),(1711,1094495120471548039),(1712,8191345281055143190685),(1713,7121285486199533084817),(1714,133603213631623),(1715,842273747176317063),(1716,8191349782456284315798),(1717,103367622207080622914215958),(1718,8154424767462272884882),(1719,16980533461),(1720,1121515614361501830),(1721,9298262511619103187123),(1722,8781474434036232470663),(1723,1058470170803429546),(1724,8670987630975357599883),(1726,16322417233370934451429382),(1727,118209782366355),(1728,127005875388591),(1729,1040434330542112918),(1730,1139547611097522381),(1732,9298280542513910939817),(1733,1085498367583723689),(1734,62476251402708055010567876863376916520),(1735,12953452697),(1736,11437499272096421175318),(1737,76171366630310925731004551),(1739,100617059377302),(1740,102816082665619),(1741,126456051392551),(1742,3039519),(1743,119857236893723),(1744,10552519480648845975566),(1745,139104933011688),(1747,8633913996085943459883),(1748,837755298705260571),(1749,963872585039691799),(1750,3948013091778749390865),(1751,4665414768478992589989521761108015),(1753,9150620988537844391975),(1755,1094495120403939478),(1757,139103120851101),(1758,233104854622302),(1759,1396163716999208998),(1760,6125438744705404038538038238920710),(1761,10551960980966120595481),(1762,1139544311555645621),(1763,11806492730053185994799),(1764,11806492703664571342873),(1766,11437247068317056942099),(1767,138554573168781),(1768,118207768879242),(1769,1292601818639646749),(1770,222654258888719),(1771,1080969473349263407),(1772,747786514375139103323181146126),(1774,109412398870107956040917039),(1775,837769598330101899),(1776,11806492734451232350225),(1777,1099011913835569335),(1778,8191327264458147258515),(1780,10552519497144876122159),(1781,297140974715081595626671513649),(1782,127005875183751),(1783,102816485163155),(1784,10847144907794660253719),(1785,1842038771873669164),(1786,842259452384067718),(1787,62481180045575623294736281731837919280),(1788,1914089222441812010),(1789,8523413698179507732623),(1790,102816619577491),(1791,213858971246598),(1792,136905574195431),(1793,16712106137),(1794,1085466478122492072),(1795,136903962919065),(1796,8892402629446632841386),(1797,9335174016363987919017),(1798,8966135553199758000274),(1799,1396207697397170198),(1800,213858702778378),(1801,120959970574489),(1802,139103120367769),(1803,120960775856281),(1804,120960977617050),(1805,139104933011676),(1806,38689869402176441069002778),(1807,13872496542763753201720),(1808,4612194976866689835055),(1809,891425031574052344718489354278),(1810,1085498366912831664),(1811,316950432457173936011221524522),(1812,767614100285683728870908674075),(1813,16624648692778191305195530),(1814,2176950012070290743302),(1815,136904097136797),(1816,61479310120983581885907971940762877992),(1817,8195009592078595304595239553302568),(1818,950361788171845811),(1819,1918673077040220094479),(1820,1089998668676251814),(1821,1292559484488859662),(1822,73451025250240728497700998),(1824,132503232192657),(1825,133605830877331),(1826,100617260572810),(1827,1823996884365230090),(1828,1139547611030438069),(1829,1139543212647915689),(1831,139104396075057),(1832,492749472607348385689250130003689879191592),(1833,1139547611097522349),(1834,1010267275345448851108805279782),(1835,7261399777570449922909246547361830),(1837,2398310943704054120463),(1838,1085495617529675945),(1839,113643749955257344492838937),(1840,1089973376687439911),(1841,9150688575524450304180),(1842,1121518367771558048),(1843,12282282007),(1844,16980476061),(1845,122060555886737),(1846,75264524651099022461124785),(1847,1085468127255675049),(1848,9150404801458388541468),(1849,842269347921674374),(1850,1004403334030155911),(1851,102816216883354),(1852,842272098110210202),(1853,1085489568872742976),(1854,19646963250823611354791942),(1855,130304678666394),(1856,1071953479478657070),(1858,1094477526070419595),(1859,1121516718168629403),(1860,14314966166514163875880),(1861,9187573052623585460403),(1862,136903694819497),(1863,9187564047073665196177),(1864,106114953109676),(1865,106115422855322),(1866,106114953125934),(1867,9187550532425552830630),(1868,11678121999),(1869,136351656190009),(1870,9298262516566905512115),(1871,4722789856972504424465),(1872,100059920670745),(1873,76473745663672971553325268),(1874,1080943082922696719),(1875,9150404794861318774800),(1876,38690238436166247341867100),(1877,102816619577490),(1879,1080983767806246939),(1880,200662080110598),(1881,132506990665904),(1888,1089998115900416169),(1890,10552519480648845975574),(1891,102816283771014),(1892,133603213631634),(1893,981902378725490711),(1894,133603213631641),(1895,235851351302158),(1896,6287707926264115781526423093952522),(1897,72846267003352858871840936),(1898,119857237680263),(1899,8670987650767372263578),(1900,842273746907775115),(1901,8966176068550148702342),(1902,134702188298408),(1904,119859250946183),(1905,1121528812863652044),(1906,130304208887976),(1907,16376365180),(1908,133603213631638),(1909,4464621024277013389359),(1910,76171514087164425658622131),(1911,235851351547918),(1912,133603213615258),(1913,131957099831405),(1914,139104060399773),(1915,111829881506892948957519927),(1916,76473228925097594745315392),(1917,11437823592292419944470),(1918,74962367014719950362878150),(1919,98967926169768),(1920,128105185681579),(1921,108203104088588605979025455),(1922,128650578813027),(1923,1089973926376144939),(1924,708172432675303137889026293807),(1925,7626800101776549144912080545464376),(1926,1139544862251368629),(1928,16174817425),(1929,10552519497145681133582),(1930,11142887365091176865806),(1931,8855491099955487432747),(1932,1080963428250927248),(1933,131951059410991),(1934,157240632500238),(1936,12953395367),(1937,106115154387094),(1939,1139544312495554741),(1940,1139543212648046761),(1941,981887535050621074),(1942,1288131758479573079),(1944,138554573144173),(1945,132504104632488),(1946,8486502191235264340118),(1947,9298276039463033053394),(1948,157244794028054),(1949,15906381997),(1951,9298212957725321977899),(1953,1121529364297031849),(1954,1085497268139204781),(1956,14631256091),(1957,1035934029449674926),(1958,1139544862251368641),(1960,869297544702034070),(1961,8855504605810728960144),(1962,981886983817609243),(1964,1139543762806513837),(1965,1080970025589129360),(1966,1053939631262097546),(1967,132504104632492),(1968,72846414577305448548253868),(1972,594281947880267333963476230187),(1973,73148720008353628869181578),(1975,12618117945200271351833),(1976,1288079524361379857),(1978,1135044011536818345),(1979,8043483048054287196174),(1981,8486484144393913065499),(1983,842273747645841542),(1984,74962256293718160435437736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573743,get4 s2573743 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573743 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2974286c3dd0f01 0x116420d84f11302 0x106e4188ca30e52 0xf743dd84631459) (w 0x247434d848316ea 0x1fd408f8a110c9e 0x133c22c817d0faa 0x17c4151462d8072)) (q (w 0xb9429182c70136 0x68c44e898d1126 0x1f2442d8803060e 0x193c369844f10da) (w 0xc1c3ad42a38072 0x20ec3df88330ff2 0x171c15185f18072 0x1e62151c44f1226))) (q (q (w 0x61c62f893d182a 0x1164327869b0312 0x47c5ba47298072 0xa8c3f487cf100e) (w 0x1a6c39484e308c6 0x1fbc1dc81750c9e 0x130c1e483cf1226 0xe4267845902fa)) (q (w 0xa8e18385b282fb 0x5d424d817d0c59 0xb4465184211302 0x5f6418841b0e6a) (w 0x1f0a168c50d14a5 0x1ea44f6818505fe 0x1e2c447825b0dce 0x1f7441087fd069e)))) (q (q (q (w 0x118427182d110ae 0xe42678d010fde 0xf4401e85c485a3 0x62c0a280551c82) (w 0x34cc1978ee901ee 0x130c1e782d10566 0x294c1fe880b1822 0x11942718aad09e2)) (q (w 0x133c0be817508c2 0x196440e403d9946 0x1964410418b907a 0x62c01e42d190ae) (w 0x1f546e9850e807b 0x3b4a1e8c80f1036 0x5ca20dc62f0a76 0x1c8434d8c150f32))) (q (q (w 0x108601c883d066a 0x9442e2853b1e65 0x1f0c0d180d70daa 0x106c210884d0ffa) (w 0x1fbc62f83d11822 0xf46808189030e 0xf3c52984f107ba 0x119426184e3155a)) (q (w 0x11842678ca302ea 0x3c7201ec03902fa 0x2074779895b0d22 0x106e41e8c5f0f0a) (w 0x1fe44ad811f0e85 0x1e1440e87d90f7e 0x3a140a24421907a 0xacc5cc832f08cb))))) (q (q (q (q (w 0x202c20d81850842 0x5d424d8cf90fde 0x5f4230803d099e 0x1fbc3748dc68837) (w 0xb4467c834f07de 0x1f74410884f10a2 0x133c24d841b10ae 0x3cac40542d1807a)) (q (w 0xff4230862b0bb2 0x328c0ba82d114a6 0xf6457f42d182fa 0x152c31c85b7059e) (w 0x247448087570336 0x1a4c34b86d503d2 0x3c7408f80d711a2 0x1efc3fc8f1b0f4e))) (q (q (w 0x1f6441a8ef3106e 0x20dc32b803918be 0x185441e880b1216 0x33e43f7883109ee) (w 0xfbe0c38189099e 0x3bcc41b86570c71 0xcd438c877f0837 0x195c50c4421907a)) (q (w 0x215c42788510ae2 0x294c2f383dd0842 0x138c16883ef0c56 0x328c0ba849b007a) (w 0xe40be8461099e 0x1eac0d187a0807b 0x81c0a2832e85a3 0x2024475881a87df)))) (q (q (q (w 0x5d41f7880f0faa 0x6241f783d08843 0x15ac2d387ef0842 0x179c2ec85d50aca) (w 0x130c27183cf0c56 0x26041ee83fd136a 0x118401e873514a6 0x5d465184cf02fa)) (q (w 0x5f61568c70807b 0x2eb21e8cde5194d 0x3c458843ef9632 0xcc40be832e81e3) (w 0x6c61f781b102fb 0xe408b815d0125 0x1fe0df807e8127 0x41a0aec8e907dd))) (q (q (w 0x37d21f7c1c101ee 0x16e4578ab100b6 0x271c31e442187de 0x228c44786e7103a) (w 0x138c0bd817f0072 0xf4267891f1a7e 0x13c44e68d271016 0xcba261c1751a76)) (q (w 0x5ec5588c0b1aae 0x14e427185890c4e 0x133c25d846117de 0x273401e84c312d6) (w 0xf44648d3b09e2 0xcbc48e8a6e8987 0x143e01c8a110a1b 0x1fe22a5c4cf19f1)))))) (q (q (q (q (q (w 0x207441d88371dd6 0x152c3f7856b8072 0xf4261880b0842 0x33545f7442182ea) (w 0x3bcc2a8454b88c2 0x3a5a2c4c83d106a 0x10822d9c5a90366 0x138a210c03d0a96)) (q (w 0x152e0c084cf1a7e 0x17561988e930415 0x1086210854b0079 0xdfc2878b050895) (w 0x3a6c3fc8d3f17de 0x133c22c849b103a 0x202c0ae8d650072 0x13c44e68a5d07ba))) (q (q (w 0x5d401e84c30842 0x20dc65c883282bb 0x20f440e883b1de6 0x5743f7888f0ea2) (w 0xe4261842108b2 0x576418803d1192 0x1e1401c8ad51431 0x574230883d1de6)) (q (w 0x16aa1bfc49b0986 0x60432983671206 0x202c60884cf06fe 0x5740ba803d0986) (w 0x24220aec42109e2 0x5720bac15d0b4e 0x245a1bfc4cf14be 0x1694277813b1a7e)))) (q (q (q (w 0x147c6fb4421899e 0x20cc74d835b04ba 0x2844480883d106e 0x223c3b887510dce) (w 0xd6e41d803908b2 0xd6a082c3010209 0x20745f7838b0936 0x5d41bf84210fde)) (q (w 0x34fc42e803d02ba 0xe6a0bac03d099e 0x2fbc5cc88f911d2 0x133c0ba8a431a7e) (w 0x5d64b5815d007a 0x22ba1adcc5f0471 0x12c4653437f8ac2 0xcc4605832f0ac2))) (q (q (w 0x194c230815902f6 0x25ac2678e2f099e 0x57601e815d02ea 0x57447c805b12d5) (w 0xf4267846117de 0xe4286403d82ea 0x216c0d1880282bb 0xe6e2cf878882eb)) (q (w 0x97408286eb06c1 0x12c666789168843 0xb94261c0d70f7d 0x193c3d386d3030a) (w 0x1fbc54a8d9b1d3e 0x1fe42678d2709c6 0x3bac3f7450d8072 0x1bca287c03919f2))))) (q (q (q (q (w 0x12040918121074e 0x104c2ee83dd0906 0x41430f81a70bce 0x13c4419875b0a3e) (w 0x2844443891d0a1e 0xe2c28688370f22 0x3a6c3fc88ed08be 0x20ec3ec883510ee)) (q (w 0x133c24d8831103a 0x1e42082c039007a 0xe455141218072 0x69e1e885e48247) (w 0x12e467c84b106e9 0xf42778623099e 0x12e426785028903 0x1082258c03d096a))) (q (q (w 0x20cc28f87f91b36 0x207441d8e9b106e 0x133c67687ef10fa 0x12f408284810962) (w 0x3b540044105807a 0x1764196832f0402 0x23b401e442187fa 0x140e76a832e8963)) (q (w 0x336c7a680f90bb2 0x2a5413a844b07fa 0xdbc4d7837106fa 0x1efc08f82a281f3) (w 0x20ec3ec87f91b36 0x1fbc0c382a39062 0xdbc4d78d2709c6 0x10840d3450d81f2)))) (q (q (q (w 0x61c49441a79e9a 0x371428685ab034e 0xdbc4d780f909e2 0x4144b586530962) (w 0xe44f240f9807a 0x33b415187ee834f 0x41407c8481125a 0x3e6267803d097a)) (q (w 0x3e4082c461120d 0x2e040cb40f9807a 0x22bc47c8bda8547 0x163c476845f1562) (w 0x163c2328ab08843 0x12067428ab088cb 0x2eb477480f50289 0x11921f7c3ef0902))) (q (q (w 0x3e44b583ef09e2 0x11966b2805a87df 0xfbe07c896b07de 0xf4210837f1211) (w 0x133c07c896b07de 0x28b44b98cca807b 0x325441d40f9807a 0x323c07a800886ff)) (q (w 0xe40b743ef85ea 0x5ce01c817282df 0x5c2210c0390865 0xe40b641718072) (w 0x10ce01c848482db 0x10da241c0390905 0xe421c44378072 0x10d601c84348873))))))) (q (q (q (q (q (q (w 0x24f2242c039090d 0xe435d44878072 0x143601c86d48963 0x278a287c03913d5) (w 0xe44fe454b8072 0x163e01c8a228ac3 0x224a2ecc0391449 0xe43bd46238072)) (q (w 0x18e601c864e8c5b 0x1e4a31ec0391421 0xe450f464f8072 0x1aee01c8a048d23) (w 0x2c821bdc03906f5 0xe45e546d58072 0x1bae01c889a8dd3 0x2ce238cc03916bd))) (q (q (w 0xe444f47298072 0x1d0e01c8b748e6b 0x36823bdc0391431 0xe46d747818072) (w 0x1b7601c86dc8f0b 0x370a3c4c0391439 0xe46de478b8072 0x1e4e01c89888f23)) (q (w 0x2a923cbc0391c41 0xe471348178072 0x217601c8c3c90a3 0x2f0243ec0391155) (w 0xe443d488f8072 0x224e01c8eea90f7 0x387244dc0391775 0xe4784489f8072)))) (q (q (q (w 0x22ae01c88d09147 0x1d6a3aac0390ea9 0xe4754475b8072 0x234601c8de89173) (w 0x3dda475c03918b5 0xe476248f98072 0x227601c889c9217 0x2852420c0391081)) (q (w 0xe41c449178072 0xe2600f8d748073 0x26c248fcecf0dd9 0x68c28646438c86) (w 0x3e249ec0771253 0x11d43174955936e 0x161c70084f092d7 0x11c45c1818a92e7))) (q (q (w 0xf5402885689303 0x21c01580090762 0xaa415781c5010a 0x9dc13e803f032e) (w 0x14ec1c18981050e 0x170453a85bf09e2 0x17744d88c9b12e6 0x11d423884610bc2)) (q (w 0x1afc6cd823a8057 0xfe62f84350e2e 0xfc3fd8929124d 0x39b43f78c5f0f82) (w 0x113c2d6828704ee 0x62c128847508c2 0x13c460085870b82 0x176c70089b11936))))) (q (q (q (q (w 0xac1ee84711706 0xac38688c48057 0xd8c0c5402b88c2 0xd8a01fc6290b76) (w 0xfc01540858b76 0x1fd2015c4711706 0x16547a2403f8f0a 0x7142ff8f5e838b)) (q (w 0x11c45c189b10316 0x1702015c02b0c4a 0x2d2c1ba85870f1a 0x2d121c1cb650b3e) (w 0x17fc0cb43d584fa 0x1b940cb4595918a 0xf542ca84f10dcb 0x2d9426d899d099a))) (q (q (w 0xac53b802b0706 0x17ec4708b828707 0xae01583830316 0xac23585fd0c55) (w 0x23d421c402b9072 0x23b44d88b4a8707 0x14e447643d58972 0x60449547858c4e)) (q (w 0x65c691892a8f1b 0xf540c58b6f16ca 0x16523fdc8390056 0x27344db803d1882) (w 0x2d945a587fb1936 0x20e401583d50316 0xf541b2818a8ff7 0xae01587fb09b2)))) (q (q (q (w 0x26da3fdc4711341 0x37623fdc7fb1696 0x3d2c3e0803f0962 0x18a45e382d313f6) (w 0x7142e2820b04a2 0x2143f78c5f16ce 0x2cdc1e583af13c2 0x29c42358461163e)) (q (w 0x16842d1892d0ff6 0x133401585c70b3e 0x840e440858e1a 0x28dc1698c0e838b) (w 0xebe26b862a8393 0x20f441883e70669 0x20c2386c82f0963 0x22046d447fb810a))) (q (q (w 0x247425848f582de 0x2145b388f50d26 0x1dba258c1810056 0x2b5c14687210cf2) (w 0x3643db87cf05de 0x12c406887c11b56 0x60421687fb07ce 0x20bc5b3802b030e)) (q (w 0x3e607c84da8963 0x133c3fdc62f0a5e 0x3e2493c4611696 0x249c25840f9899e) (w 0x2143fd44b1810a 0x1fee2308b4b099e 0xbb46b38d2d01f5 0x31047a18d4505de)))))) (q (q (q (q (q (w 0x25ce10589fa924f 0x317c19681e51155 0x100405d81170fde 0x214315860b05aa) (w 0x1fec0c38927010e 0x3d0c0cb836304a2 0x12c4620802b0b8e 0x16ec32940878312)) (q (w 0x18a460089728177 0xd8c04384d70176 0xac2e38f43032e 0x3b1c00384b11882) (w 0x2140c085030962 0x2ec31440858962 0x2140cb82d3075e 0x171c7a18c4106c6))) (q (q (w 0x388a015c9150056 0x19ec41e40858332 0x80c6a98d76810f 0x100603b81728177) (w 0xd7c6e382510e7d 0x140e2308b2e8963 0x145a2ddcce10c55 0x145e29b8a451392)) (q (w 0x5c2305cc430a85 0x38ec0b9473f823a 0x1bca4b9c0770ff7 0x8da379c40d0142) (w 0x73c6154981839e 0x8e404c80490026 0x1afc0b981710476 0x27d2009c2c90d36)))) (q (q (q (w 0x14cc58549858b42 0x89c4c24989836e 0x75c57f498594ea 0x6b64c081ac931b) (w 0x1bbc1b0801306bd 0x260608b816c8027 0x391a4c7c69b0c71 0x10dc172818f0146)) (q (w 0x1b4c29482c7086a 0x18e444e86230e2a 0x267e32d858f0dda 0x18fc4d0c4c90efd) (w 0x26ae67e84e0934f 0x1a424d9c4c90dcd 0x197401c49b583de 0x26f60c28e128073))) (q (q (w 0x1fb24e0c34f1b8d 0x14ac5ae47ed84be 0x27265d58820938f 0x93a4e7c3dd1bc5) (w 0xba46a2824900b2 0x26e202cc5a70402 0x1c3e6b585e90e1e 0x145a4e7c5e7139d)) (q (w 0xf9c0d34517836e 0x29ac25c864893c3 0x2ea4f1c4cd0ca2 0x2ee2668c911632) (w 0x5b24f2c8e91db5 0x47450343838706 0x134c32149eb8532 0x232a321c65116ca))))) (q (q (q (q (w 0xdbc1b98b430a66 0x235e72e88d69197 0x27b640e865f106d 0x65a4f8c4e910cd) (w 0x315447649f396ae 0x1e124fac6510c92 0x190c4d889f30c82 0x21cc4fa85910b26)) (q (w 0x207432f8837103a 0x1e1640e8659107a 0xed2439ceb10b05 0x2b7437449f38792) (w 0x26c443b49f5986e 0x144e3dc851293f3 0x2cca3dcc4a7166d 0x62c4fc89fd8972))) (q (q (w 0x5fc26f49f993da 0xa641734a03897a 0x189e6728626940b 0x2b0a503c4a714e1) (w 0x14bc5264a0b894e 0x27e449088769423 0x62e0c589ed0f0a 0x18245228985032d)) (q (w 0x132458e4785949e 0x27b603b817090ef 0x121a4fcc3e70905 0x45c35d4a138316) (w 0x242c47a880e942b 0x26ce4d9835c9217 0xa8e5b28bb30545 0x285e2d1826f18d1)))) (q (q (q (w 0x1d7c2e7828d146d 0xe6c3244a198242 0x398427f439b8b26 0x20e427481210e62) (w 0x173c3af8120943b 0x287450b8a18943f 0xdd41cd883509d2 0x20cc317851d0a72)) (q (w 0x179c5b28bb3032e 0xa8c2fd88390c0e 0x173a151c18b0f0a 0x4843af829915aa) (w 0x28660c582a30ff2 0x1542470c8e10955 0x1d04324856f1e0e 0x182450c880b0c7a))) (q (q (w 0x287641c82a30316 0x285c0cb853b1115 0x1474317488b8c12 0x222c3f78d9b09fe) (w 0x202c09087311066 0xa8c3c2818b1432 0x39f2445ca1d1072 0x8dc3758011008e)) (q (w 0x7946cd87770aaa 0x222c2d18b5b0fde 0x18242e7829b0522 0x4843af88330bce) (w 0x193c478863d0e82 0xa8c40e87f90316 0x20e450c880b0f0a 0x241c41c84e90c56)))))))) (q (q (q (q (q (q (q (w 0x27ca445c7851066 0x159402f897911c2 0x20d44ba859f0b0a 0x31541ba48e19116) (w 0x238430386490792 0x20d42cf85850aca 0x2dfc27948e19116 0x222c41a858511c2)) (q (w 0x6bc02b47858f0a 0x33344c3883c80af 0xda440e488b9bba 0x22743ec831102fe) (w 0x133441884551556 0x1bb433b84cf105e 0x1fe474d8dbe91c3 0x360a4bcc199037a))) (q (q (w 0xb1c546498781d6 0x39c2c7899f0c3e 0x1efc4c387f91d36 0x16bc2b983a911c2) (w 0x2441a85510aaa 0x79410081f90406 0x221c41d84cd1062 0x98c133863d0e82)) (q (w 0x19cc4bc8c7909ce 0x1fc267882f0242 0x1944128825d0fde 0x1fc45e880a80ff) (w 0x25e4126806f0492 0x20c4328825d0fde 0x19dc128882f099a 0x133c09086730dda)))) (q (q (q (w 0xb1e0c4836880ff 0x179c31986451079 0x12d45d843a98ade 0x13bc26784cd157a) (w 0xd455587be917b 0x134c25e88ed0fb2 0x133c41784cd1062 0x7840c980a6806b)) (q (w 0x2aac01a87bf0a82 0x133c41784cd1062 0x1f6425a84d509a6 0x13dc4a4898f097a) (w 0x1fbc04981b0806b 0xd9c40e825d12b6 0x16c431f877b06fe 0x19dc41e849b04a2))) (q (q (w 0x24e31e89010dda 0x1fbc0028ec91b35 0x13cc48984ff13ca 0x2c6c53589f309ce) (w 0x13dc26686510976 0x8e403c87028363 0x13f40f287ef071a 0xe9427385691226)) (q (w 0x20e41ef84330276 0x1c3419a8ca3023e 0x147c24d882f0fb2 0x48439886ed0e3e) (w 0x15c41e2856f11e2 0x193c3ab8cb71de6 0x20ec41b89491062 0x15bc77981b1107a))))) (q (q (q (q (w 0x1cc43ab8093196e 0xd441e81210c9e 0x133441b86510a3e 0x13544a484cf1076) (w 0xf9c55f815c806b 0x1fe209dc83906fe 0x31740aec1171562 0x29243fc41b18906)) (q (w 0xf742f08de3051a 0x179c30b86190362 0x20dc779841b0b6e 0x6c64a4883b105e) (w 0x15bc4e68b950ef5 0x4ec0d88abd09de 0x19cc3af89010eae 0x193c04987150e3e))) (q (q (w 0x20f437681210c7a 0x25244178831106e 0xe9c38440938936 0x69c38f83df0866) (w 0x20e445e88350dda 0x1f641c5811f13c2 0x20cc04984bd11da 0x13344188651006a)) (q (w 0x2244a484cf105e 0x20f201ac4d50936 0x2fbc47687d91096 0xf7c1dd87090716) (w 0x27840d384331072 0x202c376812f0e3e 0x1334418849b006a 0x2244a484cf105e)))) (q (q (q (w 0x16dc03f881c806b 0x24dc1d4883306ca 0x6640c2880b0f12 0xbcc3df8de3051a) (w 0x34406c85e705de 0x1d5c3fc84370c3a 0x1bf438a88870e62 0x11fc37681210c9e)) (q (w 0xf9c41c83dd1076 0x133441884cf105e 0x1e2431a8ee680ff 0xa34405812f14b6) (w 0x3442f382ef1bc6 0x221c3fc84370c3a 0x48437e87150e3e 0xf9c41c83dd0dda))) (q (q (w 0x133441884cf105e 0x39c77487f88127 0x3a6c40e41b181a2 0xe3403f809283c3) (w 0x1fe41d8393072a 0x17843fc828d0bb1 0x5fc27284231bc6 0x2aac52d87d91016)) (q (w 0xf7437686770e3e 0x133c41783e71072 0x36fa049c4cd1062 0x1fe42f88307154e) (w 0xe9e41d87bf08aa 0x5fc272839d1562 0x1f641bb81171016 0x2aac21b843314b6)))))) (q (q (q (q (q (w 0x19dc38a871f0ce6 0x20c432886ed0242 0x36441d8455099a 0xdd4267882f0f7e) (w 0xf0c4de87bf0126 0x1fc38483b90776 0x20c41f383df1072 0x133c41d882f099a)) (q (w 0x36421a407f8112 0x10540d3409388aa 0x198c1bd812d0e6a 0x1c241ed87070d46) (w 0x108406f80e5071a 0x13941dc844f086a 0x24c3df8185137a 0xd403f86ed0e2a))) (q (q (w 0x133441888370112 0x2524267883b105e 0x1fe0388170806b 0x69c20a89050cc6) (w 0x1e9c1ec83d71062 0x19dc21a80e501be 0x17ac0d888388113 0x4b44058663120a)) (q (w 0x20ec4188089025e 0x37c3d383d907ae 0x8ea044c43501ca 0x1fbc1bdc19918be) (w 0x20cc2da8c2f05e6 0x48444387350c3a 0x1334044864f11e2 0x34462e87f91076)))) (q (q (q (w 0x1bb4267882f086a 0xea638a86ec8113 0xb241a540898112 0x1bec43b877d061e) (w 0x20bc229845107ae 0x5ec3ec883b099e 0x13940c3881d04d2 0x2263d38089089e)) (q (w 0x1d7c09d81171561 0x4ee090863d034e 0x4ec0d3c4bd10d5 0x133c41784cd1062) (w 0x48c3fc413b8936 0xcac405434b9076 0x4ec1a5432b9062 0x133424d832b04d2))) (q (q (w 0x1c7c0bc83348277 0x20740d3883d0dda 0x126c3d388310276 0xd2a044c089099a) (w 0x1e9c40e82691d9a 0x2241f38839125a 0x20bc41b8949006a 0x4ee2668831099e)) (q (w 0x69e3fc80e70d75 0x5440aa82cd0181 0x198c46c868300c2 0x305435b800d00e2) (w 0x12f447687d90716 0x133c41783e907be 0x20c4405812f0936 0x133437686770d1a))))) (q (q (q (q (w 0xcf41b2881c82a3 0x4bc0a8883d0e5e 0x126c26a813b1016 0x2241f388390f4e) (w 0x20dc4a480350f7e 0x133441884cf105e 0x24bc01189308277 0x151c44581e50fde)) (q (w 0x2bac57a88350b12 0x10c43fc8a3f1066 0x139c35b80d101ce 0x1394239846d14ba) (w 0x20e41ee883b02f6 0xd43df808907ce 0x202c09d882f106e 0x1d0409087311062))) (q (q (w 0x133c4a484cd0c7a 0x54624e884a8047 0x20e441e80230fb2 0xd43df808907ce) (w 0x133c41788371292 0x8e40584cd1062 0x1da42fb85271969 0x1c421780010cc6)) (q (w 0x1e9c60a86b7001a 0x20bc1f483df07ce 0x1bb433b8831099e 0x18c42668121110e) (w 0x25fc06482d68003 0x1e7c1bd42cd8c06 0x365c17981790fde 0x39c3fc82cd032e)))) (q (q (q (w 0x277c26086b701a2 0x43ec817b09ca 0x20ec32788f10046 0x1efc04483e71072) (w 0x20bc41b8949006a 0x4ec2668831099e 0x207413481228003 0x57435d40238f4e)) (q (w 0x20ec0d881790046 0x20bc04483e71072 0x8e2668831099e 0x1f6408f81b10d75) (w 0xf9c41c80010046 0x20c441b87bf0112 0x2524267882f099a 0xc1c4c94001806a))) (q (q (w 0xddc55887f9074e 0x45c6b584371072 0x1aec38a88870ce6 0x36435b86ed0242) (w 0x1944000810308aa 0x20bc2668831106e 0x64a484cf1076 0x5ba011c4ef0175)) (q (w 0x93a01ac12f0cee 0x6640f284e71bf6 0x1d8c17383270ba6 0xa6401a86d10db6) (w 0x20c4097865107ce 0x133c41780e7099a 0xeac35a81f48113 0x1214109804d077a))))))) (q (q (q (q (q (q (w 0x1c7c19383230d72 0x174c3b287630cf2 0xa643fc404d825e 0x1524026828d1b02) (w 0x20e41f384e709ea 0x1fe2026c22d105e 0x31e401382f30112 0x20c4328804d0a36)) (q (w 0x133c41c880b099a 0xef42a68702809b 0x3bdc0228411071e 0x10e435c8485064e) (w 0x23943ae816d18ba 0x1b2c33b87150e3e 0x39c14c82e70da2 0x1340cc81bd0ff2))) (q (q (w 0x20e41f3880b025e 0x133441884cf105e 0xef42748702809b 0x3bdc0228411071e) (w 0x10e435c8485064e 0x23943ae816d18ba 0x1b2c33b87150e3e 0x39c14c82e70da2)) (q (w 0x62a044c3e7025e 0x8fc34880bb86c6 0x4ee328856d03ca 0x179c0aec3af06c9) (w 0x18f42e8816d8316 0x6c638e891d0ebe 0xb361b284d70c5d 0x18f427f818b0a3a)))) (q (q (q (w 0x174c3b0875d1132 0xe9409d883509d2 0x4bc00081b1090a 0x20bc405819907ce) (w 0x4ee2668831099e 0x1aec5ab86571079 0xd941b184d51206 0x1334418880b025e)) (q (w 0x62c26587be8363 0x1bb40d8818a85af 0xa3417780d1006a 0x66404487f90276) (w 0x1334418880b0002 0x20cc41b84cf105e 0x18a423885428277 0x33a416985bb0363))) (q (q (w 0x18aa193c2ed17ce 0xd43b141b18362 0x1334418880b186e 0xe0a01ac4cf105e) (w 0x33cc263806f09f6 0x18ac31481b1089e 0x432880350bce 0x22414c83e7025e)) (q (w 0x133c417880b1066 0x1fe407384cd1062 0x4267882f064e 0x20e402684f30276) (w 0x1fe46cd8088809b 0x7240d840899066 0x11d41b482d68277 0x32c40ec8e0b09ae))))) (q (q (q (q (w 0x22409d819319d2 0x20c4405812f0002 0x133c4178839099a 0x20c2044c04d0fde) (w 0x4ee40584cd122e 0x6c626a8f530c91 0x20f41b283630312 0x72641b818b0cae)) (q (w 0x1efc1468ba71c05 0x1d7c06880d905de 0xf9c00081210276 0x20c4267882f1072) (w 0x13476081c9099a 0x5b409d404d8112 0x1343fc80e7006a 0x20e400084cf105e))) (q (q (w 0x2e245e18366806b 0xa04163404d8bf6 0x133c265882e8113 0x1334418880b025e) (w 0x42ff815c8277 0xebc026415d806a 0x2ee40cb404d8bf6 0x17ec6d1804d075e)) (q (w 0x57409d8657107a 0x441b892d0f7e 0x62c09d404d806a 0x126c70b413b809a) (w 0xcf40a8872f0fb2 0x380c23a85fb107a 0x4bc000813b0f7e 0xd426688311016)))) (q (q (q (w 0xd6026881d0316 0x1f62026c9db0f7d 0x13344188aab1192 0x1efa09dc4cf105e) (w 0x546000813b12d6 0x29220aec1f90fdd 0xcbc3fc828d05fe 0x1efc4ed81171562)) (q (w 0x1b4c0a8881d12d6 0xd400086390d36 0x20f20a8c4cf105e 0x20dc0a886571b46) (w 0xb340c541518002 0x72606c87be82db 0xb1e22784751756 0x5b437687150c5e))) (q (q (w 0x133441881511072 0x54600084cf105e 0x276a0b6c3a9058d 0x1622166c69b110a) (w 0x2c8c70642d786da 0x2072193c2b313ba 0x18e417f869b0276 0x133c41780d90b1e)) (q (w 0xcae1b2818a8277 0x11d43df84d70276 0x378c3fc85e1051a 0x40a88625006a) (w 0x2ffc2ed8a388277 0x133c01a84cd0276 0x18f43a082d68277 0xb5e41b883d0cae)))))) (q (q (q (q (q (w 0x22945ec806f1301 0x1fe46cd80e70fde 0x1cc427f81991676 0x20cc31c81210d36) (w 0x20f432b82d709de 0x4ec31589070bae 0x139c28e8001106e 0x133c417803502a2)) (q (w 0x13342358b9c8277 0x22462f42d7899e 0x366c3bb86bf1a1e 0x2cec41986390ff2) (w 0x165434c87ef0a6e 0x13340f281ff0406 0x195c31585fd099e 0xcd616b8907107a))) (q (q (w 0xd9e198896d180d 0x20dc2668651066a 0x40a8813b006a 0x383415981a6866b) (w 0x20bc26681171ab6 0x18ea1b6c657099e 0x11f435d437b9342 0x18f445c87410aa6)) (q (w 0x32921c1c65701ce 0xe0c3fc89dd1482 0x3bcc1b6833103ca 0x17f441e8335106a) (w 0xb5c31589070bce 0x133441888370276 0xd400084cf105e 0x45c026413b82a2)))) (q (q (q (w 0xa34272832f02f6 0x179c45c85d10936 0x1c5438682c70c56 0x1bb448e875d0cee) (w 0x20dc41e86570c7a 0x20e41f380350002 0x20c4267882f0276 0x65a026c835099a)) (q (w 0x14dc4768acf189a 0x54400082c78a6a 0x77c48181b085af 0x62c1b183650312) (w 0xb5c41984e90e32 0x54400085e70c12 0x20bc09d883907ce 0x20d42668831099e))) (q (q (w 0x62c37641b1809a 0x18ac269864685af 0x136000804d0362 0x18ac2698bb71361) (w 0x65c29f8b8e8363 0x4cc0d886070c12 0x1fe433b8ad08267 0xb4c65986ed065e)) (q (w 0x29ac19ac3730c22 0x4cc41e86570ca2 0x4ec267882f009a 0x54441b8035099a) (w 0x195c19a436d8002 0x20bc0268133107a 0x20dc01a813b099e 0x3b5a19ac00102a2))))) (q (q (q (q (w 0x17cc2ce83b512da 0x4cc328836d066a 0xd40a884cd009a 0x5b431543358002) (w 0x20f432b833502db 0xd400088370266 0x20e4266883102a2 0x134267882f0276)) (q (w 0x20c40b68000806b 0x20bc09d8839099a 0x179c38c4133899e 0x20dc41e86570266) (w 0x133c417883907ce 0x4ec27384cd1062 0x2d540cb4133806a 0x4cc0d888ed0c12))) (q (q (w 0xd427985350a6e 0x544000813b009a 0xd612e88768003 0xf9c026cc3b0c79) (w 0x354448883628267 0x37f4755413b99ce 0x296452080fa82db 0xbbc53d84cf125a)) (q (w 0x109c06741b18552 0xdb63a2864e866b 0xdee2b8865706f5 0x2a4c05b848f0805) (w 0xe0e156832f0bca 0x9221c5c227158d 0xaf20e2c24b038a 0x11cc3ca40b98172)))) (q (q (q (w 0xe9e73588ed0493 0x191201ac65f0069 0x15bc3ba43a98ade 0x27ec32243ab8bce) (w 0xef629888ec8773 0x1dc21ebc17b1355 0xb6c71143d98992 0x106e183862287d3)) (q (w 0x10867008bc708ed 0xcbc2f28d5b1ad9 0xcb410184f0884f 0x8f47b48c348863) (w 0x22ec41044378476 0x7ac4ab44398316 0x5c41928045001a 0x239437686770d76))) (q (q (w 0x1dc44fb44538c7a 0x2eac3fe447d8dce 0x23b426c83a288ff 0x138c71284e08747) (w 0x123e19e89a6890b 0x23ca25dc5e90ef5 0xd7c1ae826104ca 0x131e00086528983)) (q (w 0x124a265c4ef180d 0x2e2227dc491198a 0x65a293c58d179a 0x11844aa45319d1a) (w 0x91a2a0c4cf133a 0x3bc1748c1f00aa 0x154e12888768a9b 0x18f22cac18b0d75))))))))) (q (q (q (q (q (q (q (q (w 0xdb42aa45b18316 0x2064180880886db 0x1f7452d87d48aab 0x10e621c880e8b6b) (w 0x10e42da811f0865 0x18e431e86ef123a 0x16d61e3857e8873 0x8da2ddc2990d21)) (q (w 0xc1c3d945d984ba 0x239c28a45db8f36 0x17c64b387848bd7 0x123c31d84150be9) (w 0x17d6264877f067a 0x19a22fbc337031d 0x5a47088323066e 0x163c6ff8e888c23))) (q (q (w 0x19e405f86110d76 0x2fe1ab818b0c72 0x245a2dac21b0b69 0x107c0b2461181ae) (w 0x18d67258d348c2f 0x22aa346c1450661 0x764452469180ee 0x1ad610185a70496)) (q (w 0x26a231ac635032d 0x42e085810f073e 0xe7e2368473171d 0x3ea236c0770a19) (w 0x3ea365c4611c06 0x77c1b146d1933a 0x20669580808db7 0xd8c673821f1ac6)))) (q (q (q (w 0x1bf600f82a5032e 0xd8c6b188830101 0x7e37e8d51003e 0x62c03780d1090d) (w 0xe747764081803e 0xacc5e4854306e2 0x381463a4543854a 0x284a37ec2a51cde)) (q (w 0x13a450f401f803e 0x1c1e7a18ed28e07 0x3bfc0ef827302a1 0x3dfc1528e750712) (w 0x285419841518ca2 0x18bc29c80008713 0x2384c36f1362 0x190c000471d9a6e))) (q (q (w 0x23b438e8643832e 0x375c1ad472f854a 0x35cc1b9806c86b7 0x25404883af02fe) (w 0x18e40f286bf06b6 0x14dc29d84f3180e 0x2f24266819103be 0x1fbc0c582a50566)) (q (w 0x13cc210800080db 0x1b40cb81ff180e 0x1cbc2668d090032 0x3dfc15982a50e12) (w 0x13cc2f9406d82a2 0xdcc0cb83b50a6e 0xebc0a28d731d26 0x1b449383650302))))) (q (q (q (q (w 0x194407b80ef0562 0x1c243978bc9099a 0x1b615282b31efe 0x20ba0a8c9270001) (w 0x20e441a88331956 0x16c43ae83af9062 0x1b427a851b02a2 0xba4159828d099a)) (q (w 0x3dfc01380f701de 0x1064315406d8ca2 0xe8a0a8cd47080a 0x156477f864903be) (w 0xe8e32983310baa 0xf2c11385570b31 0x18e2202c6490922 0x1a6c41e88370cae))) (q (q (w 0x65c749811702de 0x3dc49380d11eea 0xacc7bf82a501de 0x260c202441986c6) (w 0x194c20c89d1094e 0xacc493806d0562 0xd8c7bf80ef01ee 0x3dd47498196880b)) (q (w 0x60420281450746 0xacc671836306ca 0x9c00c82a50562 0x39921d1c06d1efe) (w 0x10165f78aa102fe 0x63c2e880a10cd9 0x18cc186875d0086 0x16c435d84870692)))) (q (q (q (w 0x20943e3877d10ee 0x62c2b8857d10ca 0x62c26487508833 0x62c20c85b68923) (w 0x16a464683ae8833 0x146c57687ee8a37 0x16c43ae86bb022e 0x106624884190316)) (q (w 0x124604882210415 0xa3441b84191079 0x1b4077800b01a2 0x3dfc07b81510746) (w 0xacc5e4851d0562 0x2e0368653054a 0x54641489c9103d 0x3132163c2c71c71))) (q (q (w 0x90445644198972 0x28ec31281e30d76 0x106425c8c9f0c92 0x146e0c58419032e) (w 0x65c25e81f90d19 0xdd43dc853f09b6 0x146c4d8862f0d82 0x2c32982c70b56)) (q (w 0x34415282b10566 0x9c00c80f705d2 0x2e7bf83a300da 0x19044f981ff16b9) (w 0x14fc26d8197094e 0x18ac31786c106ea 0x12e45ac42c79362 0x317c0b942c7858e)))))) (q (q (q (q (q (w 0x373c1e68b5c8a37 0x155c048851a8aaf 0x155e4ad877c8a37 0x155c2eac25d106d) (w 0x7941ad8405103a 0x18e435f869b0a36 0x14fc0ef87ef0316 0x290c1638bc90a86)) (q (w 0xe8c00582e9114a 0x3dfc684801900da 0x6615282b301a2 0x644d8814309b5) (w 0xb1c5e485430a7e 0xa94159800b1486 0x45c59a400b80da 0x1d740c586bb075e))) (q (q (w 0xacc14684210b62 0x3dc06882a50562 0x2c52f8f7f0746 0x23b4599401980da) (w 0x6449084711362 0x1652005c06d0016 0x64476c811716ce 0x1ec438187aa8033)) (q (w 0xa1450980770f5a 0x1712036cb670316 0x50e0f189ad0b22 0x50c139806d0fdd) (w 0x14ec5b286290bce 0xacc1468019032e 0x2c17480d1054a 0x1b610086fc8033)))) (q (q (q (w 0x13d400c85a11895 0x11da00cc2e90566 0x2d7427983b112ce 0x6410389750b0a) (w 0xe2200cc00b0566 0x7f438380d10316 0x10845e4853b032e 0x1b415982a50032)) (q (w 0x21ea00cc2e90016 0x21843ef87ab069e 0x213a036c18b1046 0x1f820a1c85318a6) (w 0x47c3f281e398a6 0x47c42642c78286 0x1aec3ae82c70fbe 0x50a163c18b0b62))) (q (q (w 0x34720a1c5d107ce 0xe2600580030282 0x18a41d1c5e7058d 0xe8c5e143b183be) (w 0x2c641d885430747 0xa346718931048e 0x80417480d1054a 0x6415983890016)) (q (w 0xe24037801e8713 0x16cc279401f81a2 0x33b402c8d790886 0x7c00582e90566) (w 0xac4005800301f6 0x16620e8406803f 0x1fba00fc01f0fdd 0xe8a1c4c2a519c6))))) (q (q (q (q (w 0x194c0a0854d0b52 0x344159828d1a3a 0x33b4100801f0006 0x1fbc00582e90d4e) (w 0x150a00fc0190712 0x204498824703be 0xba415282b31792 0x20600582010032)) (q (w 0x2040058b19003d 0x81c4e3401f8fde 0xe260fe822a8103 0x19921d1cbc70d95) (w 0x20dc41e881d12b6 0x3bcc24b88308763 0x5bc3ec883d023e 0x20f44e0881c8843))) (q (q (w 0x21e437388370fb2 0xec606883b10842 0xec4210caed106d 0xc1d1862b1a8e) (w 0x3a7449686d08763 0x2c00183a30c56 0x110e15982b1054a 0x3a7400c83b1003d)) (q (w 0x2c00183a30c56 0x62c15982b1054a 0x4e436343b18886 0x35cc74e83b10852) (w 0xac415983a30c56 0xe8e0058003054a 0x5940b1817b0199 0x14609c833100a2)))) (q (q (q (w 0x3ec28b892d058d 0x3b9427a8d29133a 0xa34194820700be 0x192400180d10566) (w 0x191c30380510bce 0xac4152800b0746 0x344496859480a3 0x133c67b8a3c858f)) (q (w 0x16416380fb08c2 0x14419881170282 0xacc32386490c0e 0xe8c00580030562) (w 0x2042d584c680a3 0x18ac31786410a6a 0x14425e88ed08e2 0x6400582b30746))) (q (q (w 0xbcc005c01f045a 0x646c18cae8033 0xa9415981971b12 0x17b44ac401f8016) (w 0x3ee101856680a3 0x34bc1038d2d0011 0xb1e09d8197127e 0x1f9202bc27100ad)) (q (w 0xe8e14682a90ede 0x1fa21d8ceef0dd9 0x1cfa214c81b0e7e 0xa343c444438cee) (w 0x143224bc0d105de 0xe544c6451798be 0x2560bf80948a37 0x345a2a1c9b10c5d))))))) (q (q (q (q (q (q (w 0xbbc68581af05a6 0x1f622a6c84105e6 0x19dc40585610302 0x153406883650dda) (w 0x65c0d78c6c8a9b 0x159e2fd8bc28aaf 0x20f22d9c5eb0ac1 0x33a45218b87057e)) (q (w 0x23c441a823b0332 0x1a4c34b81ef11ca 0x311c62f873f1156 0x202c42081810fb2) (w 0xd942a687ef1e36 0x15341b18f19051a 0x3440cc8516857f 0x3c6c15f82ef05da))) (q (q (w 0xafe6a0854d0fde 0x1fbc2a6cf1b0a2d 0x3446a08199035e 0x1b6c6d145d19e46) (w 0x17460c985d119d2 0x202c3ec85b31079 0xbb414680d10302 0xd942e88f2105e6)) (q (w 0xafa2d9c2bf1292 0x290c60745d19292 0x3d4c0f78b7f106a 0x311c62f83631156) (w 0x3d6c4058f1b1192 0x17442d98d410fde 0x17ce72481968bd7 0x16cc2f58ced19ce)))) (q (q (q (w 0xafe15f80870ba2 0x3c522d9c11d0d21 0x1cfc34b88f1178a 0x317c40581810fb2) (w 0xafc52f87ef0312 0x195441d45d186ca 0x1aea303c8410bd7 0x34042e84497892e)) (q (w 0x135465f42bf857e 0x17ac40b45d186ca 0x127441c83a30362 0x174441e870d068a) (w 0x1a4c41a88e5123a 0x23243ec873f1b5a 0x1fbc3d3819718be 0x9dc13e82870506))) (q (q (w 0x20c4097836304a2 0xafc26684cf1016 0x21020d8c2bf0002 0x4ec0d842bf9292) (w 0xe8e2538144868b 0x20ba15fc001057d 0xbb2319c7bf01b2 0x142468a40198032)) (q (w 0x35a44174509995e 0x15343df80d918d6 0x10641138e930c92 0x2c2848f5106c6) (w 0x24b41a287ef0002 0x131c0cc83650312 0x2e0d882bf0032 0x131e17780d10a99))))) (q (q (q (q (w 0x6241a287ef0016 0xafc00c819906ca 0xacc263400b8362 0x62400c81990016) (w 0xd143f782bf06ca 0x390c6b8400b8362 0x7c1778d671936 0x310400c869916ce)) (q (w 0x194a15fc1b10016 0xd9434c82bf09ae 0x6c40058c410032 0xafc7a182c6857f) (w 0x310400f8d6705de 0x2c0d88b670032 0xcbc0e38144803f 0x16144b280811a8a))) (q (q (w 0x71e6208d31197e 0x71c41e801f0c0d 0x2c54a81b10302 0x2c0d88c411ec2) (w 0x71e1b2800b122a 0x65c09d85d11a5d 0x6c40058f5912ca 0x35140b6413b838e)) (q (w 0x2aec3df416d8362 0x24ac3c681870fb2 0x1944484882f0016 0x20c400f883b1072) (w 0x71c09d883d099a 0x1efc62f8a088277 0xa0c6c780890fde 0xf9c09d816d00ae)))) (q (q (q (w 0x20bc41c883b1062 0x71c3288909099a 0xbb200fc01f0016 0x15e32882831272) (w 0x5b413e8c77115d 0xacc005865100ae 0x3d2a02bc1b1003e 0xacc02b8a951a02)) (q (w 0x2e0d8800b003e 0x165200fcd2d1dd1 0x2ac408b80d10016 0x1c0c41440579dd2) (w 0x4ee0c588251046 0x136a0b6c19516b5 0x16620d8c3751286 0x13c20e3cbcf02da))) (q (q (w 0xafe61383f9089a 0x1442163c25d1e2d 0x17ec2ee42ed89a2 0xae015818a85df) (w 0x2cca1a2c5a11b15 0x19645a7444d895e 0x131e32f8dc6895f 0x3822284c2851311)) (q (w 0x16a460145118b3e 0x90e1e782428a9b 0x3ea2cac65d1bc1 0x1954387438b8716) (w 0x181e2678c868ba3 0x17c21dec5a10779 0x195c45c45f196ce 0x12c632f84b08cbb)))))) (q (q (q (q (q (w 0x202212c425084d 0x165c3aa40819636 0x10e60c58438884f 0x165e1ab818b06bd) (w 0x131232fc65b0eb5 0x195425d44c58b3e 0x123e32c848e8977 0x1fba220c5a10881)) (q (w 0x13343dc465984ee 0x109e30a84268ccb 0x2242348c4631abd 0x196c3d746998a3e) (w 0x19543d946a78f66 0x195440d46c78f6a 0x196c3f146cb9032 0x196c40c46d18fce))) (q (q (w 0x6bc3f746db902a 0x1bf60ff8c06835f 0x24ca246c48d13e5 0x50e026875d0286) (w 0x1ad2283c5fd0a0d 0x25fc0cb46b592de 0x1ad635a8c908e07 0x32b40cb85330a99)) (q (w 0x132c6ef867e8a9b 0x3e040fd838b1902 0xe2e277854d032e 0x16fa2a6c59d14d5) (w 0x31642c385c11e02 0x1f0c06b87fc8b0f 0xd9e32883668b7f 0x52c0a3804f02cd)))) (q (q (q (w 0x1eec1888818828f 0x132e0fd84ca8e0f 0x19441e983cd0ac9 0x1c263c08f12879b) (w 0x1792387c96d0295 0x20f2397c3fd056e 0x1d5640588310e8e 0x1efa02ac0550295)) (q (w 0x1c041414b8c22 0xb0c5414611800a 0x1d8617382e50eb7 0x1fd23b1c0d702e5) (w 0x130c3fc45558aaa 0x52e0a5880a8ecb 0x12ba3b7cf3b0c91 0x52c3fc477b8602))) (q (q (w 0xd3c40d414b9062 0x5823c0c9350faa 0x1a8c39b4147828e 0x1594772856c8d47) (w 0x17fc523843a8acb 0x11246a184928adb 0xbb41fc8a270766 0x15b42b243b3899e)) (q (w 0x1e1662e87f88bff 0x1243cac2111581 0x181a3cfc3230642 0x12dc69e46079542) (w 0x25e0198097137a 0x33623d8c909105d 0x30343dcc4b9096a 0xf9c3ac87188fcb))))) (q (q (q (q (w 0x5b4367803e8eb3 0x62413687ef0f82 0x1d640c5800b030e 0x10b410f822704a2) (w 0x13a4419403f87ce 0x4271803f0d9f 0x23b429c8c0d0936 0x89c5bf8c0d0fca)) (q (w 0x47c19589e0807f 0x12f43f0849b09aa 0x49419888128a73 0x5b44514759822e) (w 0x62413687ef0d36 0x120c0c5800b0e42 0x14e4271875913c2 0x87c1f3803f0fc2))) (q (q (w 0x129c1138b7f097a 0x1fba01fcc0d0936 0x1ff476587a9127a 0x62c005827b04da) (w 0x1ca4410448384a2 0x1f7440687c3125a 0x203c00c8b5a8a73 0x226427f81990a72)) (q (w 0x120c31c864f0d36 0x147410f819504a2 0x12f41138b7f085a 0x213c3f2884d09d2) (w 0xfe60684a7007e 0x89c241cb7f1071 0x2db4417403f807e 0x12d44768399007e)))) (q (q (q (w 0x3034253822716fe 0x1fe41f389f4807f 0x20e4418880b0fb2 0x2cc0408c0f105e) (w 0x13cc64089e31ed6 0x179c47685350732 0x6440ca803f0c8a 0x12d425e849b043e)) (q (w 0x129c1138b7f0972 0x31ba01fc62f181a 0x89c2538195007a 0x3caa113c03f181a) (w 0x29c08a80ab018a 0x4562668830814f 0x44c068898f11e9 0x4540c584d309aa))) (q (q (w 0x12d426680a7097a 0x29e25e84d309aa 0x42e182510e51 0x62c25e86510fb2) (w 0x23b440580a70742 0x56c5d64539903a 0x3b94085862f18de 0x135425c8d2d1826)) (q (w 0xc400483a109a6 0x29c29c88ed006e 0x314696810e82b7 0x134c26a800902b6) (w 0x29c47680310a72 0x3514080810a818b 0x2ae0ca8f2b0156 0x404457860d0001)))))))) (q (q (q (q (q (q (w 0xe84269810b0c5e 0x2ac0cb81fd066a 0x12e426a8031000e 0xdc26684cf096a) (w 0x29c29c88ed097a 0x3d52018c92d018a 0x13541b240379b3e 0x45425e86d6814f)) (q (w 0x133c31980a70316 0x164c4c540318062 0x1f6419d881c814f 0x23e4459835e8157) (w 0x18e433c86ef0676 0x1fbc0f78834818b 0x2ac0628585064a 0x202c3ec8001103a))) (q (q (w 0x62c32886390cf2 0x11da01bc4cd006e 0xdc32440c588ea 0x115423e40378062) (w 0x42e0f7888e8203 0xda087c0310edd 0xa0c000411586c6 0x2ef40878197022a)) (q (w 0x241a087c0370062 0xc1c41d41159362 0x1fe43df8b6713d6 0x1f64000880b1072) (w 0xdc00584cf105e 0x24b401b410f821e 0x2c16b4037821e 0x3d22087c6770ff2)))) (q (q (q (w 0x724087816f099a 0x1c72087c4cf105e 0x26e441d415b8062 0x258c09088870f7e) (w 0x368a0e4c9770316 0x17ec0ed84f10a6e 0x4520e4c2d90392 0x76e0188a510b16)) (q (w 0x65c0ed88cb0001 0x235a0edc031177a 0x40fec58514da 0x56c0cb81c903b6) (w 0xdc0188bbd1192 0x726267882f021e 0x62c2c782991071 0x43c4cc896303b7))) (q (q (w 0x23240e484cf105e 0xbfc3e54335806e 0xe8661b881d06bf 0x11de3e182ff1041) (w 0x16c40ed875d0742 0x133c41784cd1332 0xdc46481c9021e 0x2eac1af43a18bce)) (q (w 0x76c38a847702a2 0xe84315844f0dda 0x72419a88c90316 0x20bc266810f1332) (w 0x43e4058037099e 0x65a0a8c03702f2 0x8a4035810d0066 0x5840b38007015e))))) (q (q (q (q (w 0x25ec1b980cb028e 0x19c4de406b8c1e 0x5ec018816719de 0x1462033c037021e) (w 0xd6c0cc87f314e6 0x48435f88870476 0x113c77083850c72 0xdbc1e984e502c6)) (q (w 0x133c32885991bae 0x179c0c5817b099a 0x384a065cc5f045a 0x19240a880cb0b22) (w 0xc4087817b0c8e 0x3b840b140cb806e 0x1664239838507a6 0x77c13984e50a32))) (q (q (w 0x32c3f781b3041a 0x5ec26684cf0ca2 0xc43248037021e 0x13bc50d8c208197) (w 0x30c65284cf0196 0xdc087817b19de 0x32e01886470c02 0x4366cb810909c9)) (q (w 0x16441798199086d 0x317c08789df0212 0x308408687ef09ca 0x33bc0618ca509e2) (w 0x32c31c86bf0c02 0x56c0cb81510316 0x5ec324864700d6 0x13340188037021e)))) (q (q (q (w 0x1ac2c2800080d7 0x152035c0310c92 0xf4c04781630152 0x65c0358033137a) (w 0xc4266864902b6 0xce01b810f02f6 0x43c0ca80c900cd 0x381c0194055806e)) (q (w 0x43c0bd803100aa 0x33cc3f74033806e 0xc45ab8642806f 0xc44b2870280ab) (w 0x19c48a8a3280cf 0x1fe2033c0010066 0x2a6417806b8df2 0xcbc48681171c8a))) (q (q (w 0x62c37686770066 0x20e2061c4cf00ce 0x32641788310266 0x191c2f380c3051a) (w 0x1334033818b0062 0x397c3e140c3899e 0x62c41f882110aa 0x20ec7b787be8197)) (q (w 0x30c065882f1072 0x132437687710e2a 0x191c2f380670316 0x133c02a84cd0062) (w 0x19e0188001197e 0x1f8c3f387350fbd 0x16441418d3c8187 0x180432486510002)))))) (q (q (q (q (w 0x19c3238603032e 0xacc69241098062 0xcb42eb8366821b 0x34f4128834a821f) (w 0x180432480010b22 0x191c3018197103a 0x19c08486510062 0x1194086405580aa)) (q (w 0xcc266806700aa 0x353c018c0310e3a 0xc473184190067 0x3daa02ac647032a) (w 0x10642c681ff0102 0xe22033c055094e 0x106402789b1007e 0x36640fc8331028a))) (q (q (w 0xc463786530b56 0x15425384bd032a 0x3446b4404f80ce 0x20e44f086bb105e) (w 0xcc420381171062 0xc402782231826 0x126c20c800b0316 0x13e02a84a7096a)) (q (w 0x322033c9af1659 0xcbc469828d0bce 0x20bc4f081170662 0x20c441c88ed00ce) (w 0x129c24d84190062 0x278456d804c80cf 0x19c027408187ce 0x13e02a800b0316)))) (q (q (w 0x26c401f8cc111d9 0x154027860d0b26 0x12f41d1404f8832 0x2ac400f82230c92) (w 0x13e02788af0902 0xc443e9800b0fad 0x1c443744055860e 0x322a033c3e71756)) (q (w 0x1eda064c005099e 0x79c334405580aa 0x42617b82fd17d6 0x153a070c0e11b99) (w 0x13fa086c3bb078a 0x1122099c1d7039e 0x51e26783f108ba 0x54640984e91021)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966303),(5,1581239),(9,15975456864322124636174),(12,136901748514982),(13,126455515504777),(15,133603213631635),(17,8966176092743833968815),(21,136905372213377),(22,5679582271037008922094170879959050),(23,16040878255),(24,2072799),(25,139104932823244),(26,62126769504303),(27,1071984815761375278),(28,9335043359741414219832),(30,133605495619799),(31,1139547609419358381),(38,576524531696025650),(39,139100771770541),(40,2454461274771610029127131088437254),(42,702645112874147868),(43,16308986039),(44,1103514964244193426),(45,1094477526070435974),(50,5903665253400680947805),(51,284754017687192385712879280150),(53,157242377297946),(54,623991300118711864744724520982),(62,1697181528371671154694),(63,157231907741707),(64,56522004955947568431063127),(66,891425033308082321392344514600),(67,16913399937),(68,12953395345),(73,1540297598853333017),(74,792719855811936392),(75,596759036515835473191528243345),(82,127242468005662085500534803),(83,1139543212379676845),(84,157244525559834),(85,105563585749051),(89,73148203422957272563351750),(90,9335106465670394241234),(92,1089987120515678387),(93,1441921),(95,160950038792278780000107315206),(97,74962256289176073404088348),(98,136905372786841),(99,8117409665079062012051),(100,1094501167717859475),(101,931005870987166365753912754266),(112,11437373171306787553299),(120,8523395679932774555783),(124,1035947775559917768),(125,1062978719843836079),(126,129207314825421),(127,9335146994218279608473),(128,124528251822873570605277209),(130,139104933011671),(131,1094477526070509718),(132,960732746783178471124440047654),(133,4722848401019082498074),(134,199018786078797),(135,74055672627484382402666666),(138,139104933011660),(141,224852074258438),(144,3440768),(145,66524816007216),(152,1824007880823758854),(153,1612345298024603689),(155,8966117539901095518355),(157,73148646198845036336513074),(161,69290918202838283242896288751320490034),(163,1094492921246458006),(164,8966171584196136050888),(165,981886985563209856),(168,8634112156672665083962),(174,102815948431406),(181,128108541304966),(182,1089973926376087722),(183,19193348118),(184,19193348110),(185,19193315342),(186,8855473083357954695207),(187,122056328028305),(190,1094477525533655194),(193,12953264273),(197,1572993),(198,911232676960712175905661231149),(199,222104838832168),(206,31131758528153741401669642),(207,13208413748962376736809),(211,100064148774938),(214,6125540257300004097690147737665578),(215,100616656707630),(216,72846562281880571306672304),(218,8855301932278463569979),(220,5111756551216299013700069774164103),(225,71939609680754869359984774),(226,71939572589096243238879400),(227,73148867591322213893497014),(232,891425031574052344718489616454),(240,136352328237113),(241,916146356987535491015058538524),(249,17531121683048928624328710),(254,9335147008513407549609),(260,626472622208528154501192302766),(275,1139529467410391213),(289,8929291606847599067341),(292,122059280818321),(309,33851841631294956146851856),(314,69823657410009293121011916),(336,282266651374322594358569009170),(337,9335174030109896605879),(339,100617461899411),(351,601709589444483044662576472214),(355,72544183090809514660061227),(358,1950161454934712345),(360,8486322008206566809616),(363,3506368),(373,16980476123),(374,1094495670428688586),(375,1139547611231699154),(393,36269877760486248263516184),(397,91276150149420264703877134),(398,7505387856700126030729720984199195),(403,8966135553199758074039),(405,1310849),(416,11585118260682304167978),(418,132506654875817),(426,37478951172067865624117276),(429,11142914389993918423082),(438,576519582752784426),(445,563013732679901244),(447,138555110080629),(449,8966135555948537143477),(453,5030639291597622262496612872216744),(459,905332936777318548),(461,1139543212648145069),(463,139103993274521),(467,139103120334993),(468,16980541549),(469,7627097208897392872371151748735037),(471,111834567592453645356679218),(472,70374851567630),(473,8966176086696251818199),(476,1139540460647653546),(478,1139543212379840688),(486,1058470172212961421),(488,67103352950441142543343768),(490,139104932995293),(491,14899454105),(492,3088512),(500,59822521210098784730594229708680224808),(503,7932924208295196278922),(511,73450766923757856256327884),(512,157233317068817),(514,1121518366428995729),(519,921139219441970303187357696050),(523,10183021592041931055122),(524,16980222125),(525,4722911482202137485337),(528,131954280636463),(530,8966135554849025515698),(531,76171255940843675956478008),(532,10552672619533012271118),(533,75264524673637914204905686),(536,1035952721415782575),(537,1558296054712582170),(538,1540279456911474710),(540,65893541556476893261807672),(541,9187577560622870315190),(543,106113676992527),(544,9187564043226314096814),(545,235849203818510),(550,139104395944141),(553,316944991036607071517747134482),(556,138555110064257),(557,136903762043084),(559,139103053750487),(563,119311441690777),(566,216198623187353617),(567,136903761952921),(575,846816880043501910492797386774),(577,139104932954226),(578,1085498366979604640),(579,8590114830),(582,121509659238538),(583,563009333223759931),(584,579409137541858145247805128840),(587,824229104579993626),(588,8634076146574324023435),(597,139103053766856),(598,121510733349021),(599,1441220604597854264),(600,11806956639300933394492),(605,563016481593196636),(608,117277610995353481179004945),(609,10200997911),(610,9335137998015014060236),(611,1441214007528095791),(612,3383424),(613,601709892007997357694217724042),(622,122060555944025),(637,67103500542408130997485714),(641,16711868576),(643,75264598429080764441837767),(644,8892371075658583056529),(645,128106460790951),(646,216198623187353614),(647,252231819058135054),(648,1085496717511073962),(649,1116998272919207993),(650,1414199006430904349),(651,648544737774845974),(653,4427691511730084937772),(659,76473524266702093262626986),(661,995407130629849244),(664,1121515067961409708),(672,136904634458312),(673,16712007884),(677,563016481593032760),(678,623994324130717185557264957612),(681,97315369525304),(682,9150449853955188408377),(683,589330187723301519778324537516),(688,157234122432534),(689,1085496717980573866),(690,8781708649256550039720),(691,9335174031211019190449),(693,1117024661869609007),(694,1121529913650462901),(703,33853944816841031007174696),(704,37480722275684918531293224),(707,8892402629447102603444),(708,13356577748428912345130),(711,576491542320398358),(714,1441218405574451217),(715,175926223011888),(717,5111781311226268831380319266767016),(728,3408064),(729,2176931999321182937105),(730,33853944816850376856051752),(733,4722884429266077171738),(735,981884784526180375),(744,309521584070549423609117614102),(746,131945757810735),(748,11142342363015744405542),(749,9150269686871960772624),(753,62126769537071),(757,16644055165),(760,1139547611097555148),(761,9335174029561348587688),(762,7545373322991838050063339166851124),(763,14905261979072161218600),(767,75264598460616408066244776),(771,999917325514940561),(773,72544146395566073649102998),(774,1139547061408899245),(776,9866182799),(779,8117526775161846710412),(785,576527280542253112),(787,75264635318068610969821394),(790,37783396497502685851615297),(794,1139543212647940268),(796,3539072),(798,3408000),(806,122060287484049),(807,3473536),(812,132504104607790),(814,563013732679901276),(815,544997684231733304),(816,14757976291497346990144),(817,213856219643910),(818,76473487368719694414119116),(819,218254266155014),(820,213308745809960),(821,34456525915544702910005266),(822,222652312666118),(823,224851335921670),(824,224853617901608),(825,3449143),(826,136355549028477),(827,3514655),(828,3547451),(829,16107184253),(830,2269453),(831,9298276039463032750258),(832,216057524879400),(834,14698422429),(835,3449113),(837,3416349),(838,8043622682736641327242),(839,3547421),(840,1094495120403931271),(844,316949224232528772159135596569),(845,3547423),(846,218256548134952),(847,220455571390504),(848,3187043),(849,2957639),(850,162181455118376),(851,1117024658647949328),(852,3186987),(854,162179173138438),(855,218258695880776),(858,71939757254718454488228009),(859,119859250724886),(860,1558296054712647739),(861,8590147606),(863,3547439),(864,139104932790485),(865,3186995),(867,1135043455203942416),(868,3383607),(869,1135043458022514746),(870,15532703475857474396182),(871,126451555590243),(872,1117024659453255708),(873,3547447),(874,562985691509047338),(876,71939757254709658328088714),(877,1117024661466521658),(878,563016481593065532),(881,3350845),(882,75264598474125007253766312),(885,4722884455657577693222),(886,3506304),(887,3547457),(888,3318099),(889,28110587807869520008265734),(890,222656742391880),(891,11806479192865622130736),(892,157236001693722),(893,224306009833544),(894,71032730835103356953141386),(895,1842034374364004401),(898,106114953126033),(899,9150422813657874776121),(900,1288149352678916110),(902,12766281925974237085811),(903,71939757254718454420955282),(905,3449175),(906,3514711),(908,576524531696156754),(909,68723839295536),(911,3514715),(914,1824024375511933004),(915,74962293218733705410248872),(917,4206317070396749398031),(919,1094498968694907027),(920,3449191),(921,11585073225236054728730),(922,544999334170386520),(927,157234122432526),(928,3416427),(929,157233853972505),(930,3481963),(931,562999985562935343),(935,623996742093050394455605608648),(937,13651153631026661179442),(938,1135026965347573807),(939,3481969),(941,34456525938062699905761286),(942,3416435),(943,3449203),(944,6287829244992428595538186706436102),(945,157233853964302),(946,12215058455),(949,36272091640020210794725428),(953,16175054894),(954,7627097171416228316220263823319101),(955,4722830383870988599310),(957,11806479223652350386231),(958,70373106745392),(960,1135009371148263485),(961,14899478621),(962,1540331134025130066),(963,122060220399769),(964,576493741612089370),(965,1288061932712206361),(966,132504104575133),(967,11806492703664504242205),(968,28455182449),(969,4722848401019082522671),(970,32038452901873012317683722),(971,563012080190840879),(972,819740904289173527),(975,6368939076971017257972522568499240),(984,1949782),(988,1139547610560651485),(992,117659959230487),(1013,819750799357165583),(1014,1360149213027319825),(1016,1080959577744744497),(1017,9150639005139001606187),(1021,216198623455789070),(1058,118210050842771),(1059,132504104468526),(1064,38690238179429178918953002),(1070,576487143736950822),(1081,307042983687456023622700843014),(1083,70373106712624),(1086,4722830383871055749134),(1087,8486340029205837258813),(1088,157236270161942),(1091,3449209),(1092,1094503917638443206),(1094,13872496542763753201752),(1095,576493741612023834),(1097,544997681681326127),(1098,1697914241036337190),(1099,3099395317540793450536),(1100,3481959),(1101,252231819058159630),(1102,576527279736946744),(1103,4722884429816101527578),(1104,74962256325246109491986630),(1107,11142297321521979711530),(1108,100617059221639),(1111,133603213631658),(1112,1441214007528063023),(1114,252231818252861462),(1115,2482463),(1119,11142315338119512449038),(1120,1094477525801844870),(1121,11437526296992653131814),(1122,9003105606939157643476),(1123,222658688614417),(1125,9335169526511544410281),(1126,1062978716488294539),(1127,9298276039463032750131),(1128,1288149352678817839),(1130,4611978784841981575194),(1133,1044962122311065775),(1134,136904768675993),(1135,9335137999664885547210),(1137,132504104542368),(1138,3416379),(1140,102814874558598),(1141,211692274780913678),(1142,16980353224),(1143,16980336800),(1144,3481903),(1146,1288131758479073302),(1147,1292580925569687590),(1149,9335169526511544615112),(1150,106114617548960),(1151,9335052420824927125704),(1152,3416445),(1155,139104933011672),(1156,1949911),(1157,1288149352678916118),(1159,842267148361449518),(1162,16174817455),(1164,1139547611231699122),(1165,1094504467595583658),(1166,3416411),(1167,70374851321870),(1168,1139547611097448664),(1169,1139547611231748312),(1170,1117024664419311718),(1172,3800277003555106373646),(1174,1581209),(1176,1040432130981970062),(1179,13208413754460270542886),(1181,1035930179346415643),(1184,102816619372691),(1186,102265051414550),(1187,132507123916849),(1188,16644964481),(1189,11806492703664302841873),(1190,8486484158686758821927),(1191,1117024664687747178),(1192,12550750259),(1193,12549775403),(1195,1918659564040838266886),(1196,32340684347767820887670790),(1197,138548934615101),(1198,11142315338119445266446),(1199,9150639008432972570679),(1200,100615380688935),(1201,1116998270905163831),(1203,1139543212648243404),(1204,13208332681418425950255),(1206,1071985919098314891),(1207,1071985919098216587),(1208,11806461178466844139537),(1209,216198623455789073),(1210,1139543212648317098),(1211,16980344949),(1214,67103316034431699526033555),(1215,139102986346675),(1218,136905372786861),(1221,132506990731465),(1223,2351232),(1224,138546586230899),(1226,1080943079768596527),(1227,14020088508102268911676),(1229,14899912915),(1230,16711909591),(1233,76171292834334579537576138),(1234,7084252354570109820987),(1236,121510599164104),(1239,14564384972),(1240,16711885004),(1241,70373106745400),(1242,4722848400468722704410),(1243,14832853192),(1244,113643749955257344492765209),(1245,8634112159971199967296),(1247,136903694131305),(1249,1914056233065988110),(1250,8855486591412219510928),(1253,8966117539351138853014),(1254,133605831188693),(1255,1094477526070108243),(1256,16980541659),(1257,999917328870744214),(1258,819734300642893839),(1259,118209782145162),(1260,999919527894032538),(1261,157236001456153),(1264,4722884447410435317786),(1267,1099011915513651410),(1268,8634076146574324023500),(1270,157233317101585),(1271,4237642504136466491769222900821201007961079848),(1272,9150638968851158327395),(1273,121510666264714),(1275,931027632500577703823795560473),(1276,12765664863547799822362),(1277,134702725243050),(1278,16980517069),(1279,3911052058430999183366),(1280,1099011914909311159),(1281,1139532766012219537),(1282,11437499272096353927190),(1283,16980336856),(1285,1139543762806857949),(1286,837765199746654355),(1287,14765260889),(1288,75264524673637914204881096),(1299,999917878962176135),(1300,36573880323514957748928556),(1301,14899970137),(1304,16712106199),(1305,1053945129088696492),(1309,130307027828941),(1311,13208413754460270772294),(1313,15772475614),(1314,136904701575337),(1316,1396163716999209010),(1317,8966176093294126874824),(1318,8781695141208057888968),(1322,11585037213481465954351),(1323,1080992019110232231),(1326,9298276039463033012434),(1327,16175161566),(1328,14967054529),(1329,136905573965977),(1330,8670969634171383144587),(1333,8781713157805590659276),(1340,11806425149669825175577),(1346,132504104632497),(1347,132506923311277),(1349,1414166021082071069),(1350,36573289955642605348159528),(1351,1288079527045947421),(1353,133605831123122),(1354,16175128798),(1356,1842129483595890698),(1359,122060555919505),(1364,264944558653512676857186967592),(1365,1288079527045734425),(1367,999920078252826651),(1368,133603213631642),(1369,136903896260813),(1371,1121529914053157077),(1374,8966180598543021744346),(1376,32038452888361113923944458),(1379,129205167063215),(1380,14765719767),(1382,1666430276203339874),(1387,1558314196654506013),(1388,12550619187),(1391,66498742309027761852973196),(1392,3173164278885084381190),(1393,37480832969660159670714408),(1394,114852675792886373922201692),(1395,1085494518957662409),(1397,76171477315286115515269330),(1399,1094504467595583690),(1400,8191327264457341984921),(1401,1139544311555612853),(1403,15906463915),(1405,8523395679382683443335),(1406,1630361895557636173),(1411,74962367014719950362837190),(1414,1071983720075436198),(1418,1139543212648243401),(1421,129205166907531),(1426,1089988771796639931),(1427,8633918497494803005611),(1428,14765711520),(1432,1135039612953878729),(1434,599233709365912283561411625098),(1435,599233709365916789913845137612),(1437,133603213631654),(1439,71939646596776408078729384),(1440,1139544862318362829),(1445,136905372664009),(1448,1441220604597854256),(1449,9335174029561080225960),(1450,139103993299117),(1451,139104932823221),(1453,1089973926376145066),(1456,102816619602074),(1458,136905372663977),(1459,139104932995265),(1460,136903627743435),(1463,136905506881717),(1467,1067475172176052429),(1469,1121529911972421813),(1470,1441220608355999797),(1475,9335174031211019157681),(1477,1085496717779247249),(1478,134702725243034),(1480,157236001693710),(1485,1121529913046376658),(1488,1094477525197996179),(1489,17531416866987303042629638),(1492,76473708765688922161709228),(1493,12618090910408166268950),(1495,15772401710),(1497,139104932790453),(1498,139104932839584),(1503,139104530301109),(1505,1139544862251368625),(1506,1581105),(1512,32038674276311596202786826),(1513,102816082509963),(1514,118210788794518),(1515,1085496717980688557),(1516,1058448728716075162),(1518,1094503917571096746),(1521,1071953480081825807),(1522,37783396483989687744757812),(1523,1089973376687399081),(1524,14020966716625669070901),(1525,1747432393037717551),(1526,1824007880018452495),(1527,14832697501),(1528,122060287836317),(1529,60487216347533177735584826015986638892),(1530,11806492703664504217625),(1531,1819489987075645487),(1532,133605831155925),(1533,129205167055002),(1534,1094503917571219669),(1535,981904030141407378),(1536,1121528814138884313),(1538,133603213615274),(1539,8670987650769452613770),(1540,106114483224721),(1541,133603213394067),(1544,1121529913046163637),(1545,12550750355),(1546,157236269916174),(1548,9335052421375286984909),(1549,1103514961828012178),(1550,139104395583661),(1552,8966135548799832473746),(1553,8486502191235264069766),(1555,1094498968963571890),(1556,1094498968963571893),(1558,73450582456316567458594962),(1559,127005875363990),(1562,8855274904080005603375),(1564,164380478373928),(1567,11437499272096421175334),(1568,16174817453),(1570,114857140314786375599358012),(1572,1071983720074961031),(1575,8634058074443668545626),(1576,139103120662685),(1577,13651113095330943262770),(1579,1139547611231772903),(1580,1071985919098724522),(1583,9664061455),(1584,1080966175620202523),(1586,164378196393990),(1587,55012618834602977764950150),(1590,71939720181063231424790694),(1591,1139547061408858292),(1593,824256600088977543),(1594,1085464278964977830),(1596,8781690634858845749382),(1597,8966189605742276296870),(1598,995415378779332754),(1599,9335124487216131694765),(1601,102816082665626),(1602,1080995317913796655),(1606,8634076146023963771018),(1607,968374537145409671),(1608,8670987648018593210506),(1612,1139544862318518449),(1613,16175194339),(1614,8486321992267675230262),(1615,1139544862251368620),(1616,76473561182699992212930731),(1617,1135028616763613340),(1618,122609775304850),(1620,127005875372207),(1622,1085496717980590253),(1623,76171514204273412018692263),(1627,13577348635934797389872),(1628,111225640025577860217970735),(1629,122060287778961),(1631,139104396075228),(1633,1053963273782313164),(1635,139104932954293),(1636,1121528814339752105),(1638,13355929156955920621615),(1639,1094503917571219657),(1640,8043744303020015943879),(1641,6862999541770311876754),(1643,72846562340434514563203248),(1646,9150404799260976144438),(1650,8597218688323234226386),(1654,15772401839),(1656,122059482202265),(1657,1071984816164249742),(1658,136903694819527),(1660,15503966383),(1661,14698152093),(1663,121510733488343),(1664,16175055023),(1665,13208386729564038815782),(1666,599232500440088165882096926854),(1667,132506990280879),(1668,12282093703),(1670,74962256325246109491724454),(1671,11142698173774585741350),(1672,14462490573459618586630),(1673,1103480874954039442),(1676,76171182144862937689759914),(1679,9298244511517399384205),(1680,1139543212849234093),(1683,16174997679),(1684,120960977551514),(1689,118209782366361),(1690,139104396075184),(1691,139104395952301),(1692,777502516148493539412450148399),(1696,1581201),(1698,842273747646120104),(1700,9335052420824926757018),(1701,9335169515515353694236),(1704,12953444521),(1706,12618090910408166268953),(1708,113643749955257346237980728),(1709,133605830647955),(1710,1099011914909573335),(1711,1094495120471548039),(1712,8191345281055143190685),(1714,133603213631623),(1715,842273747176317063),(1717,103367622207080622914215958),(1719,16980533461),(1726,16322417233370934451429382),(1727,118209782366355),(1728,127005875388591),(1730,1139547611097522381),(1734,62476251402708055010567876863376916520),(1736,11437499272096421175318),(1737,76171366630310925731004551),(1741,126456051392551),(1742,3039519),(1743,119857236893723),(1745,139104933011688),(1747,8633913996085943459883),(1753,9150620988537844391975),(1755,1094495120403939478),(1757,139103120851101),(1759,1396163716999208998),(1760,6125438744705404038538038238920710),(1764,11806492703664571342873),(1767,138554573168781),(1768,118207768879242),(1770,222654258888719),(1771,1080969473349263407),(1774,109412398870107956040917039),(1781,297140974715081595626671513649),(1782,127005875183751),(1783,102816485163155),(1784,10847144907794660253719),(1785,1842038771873669164),(1788,1914089222441812010),(1791,213858971246598),(1793,16712106137),(1798,8966135553199758000274),(1799,1396207697397170198),(1800,213858702778378),(1802,139103120367769),(1803,120960775856281),(1804,120960977617050),(1805,139104933011676),(1807,13872496542763753201720),(1809,891425031574052344718489354278),(1810,1085498366912831664),(1812,767614100285683728870908674075),(1813,16624648692778191305195530),(1814,2176950012070290743302),(1815,136904097136797),(1816,61479310120983581885907971940762877992),(1817,8195009592078595304595239553302568),(1818,950361788171845811),(1819,1918673077040220094479),(1822,73451025250240728497700998),(1828,1139547611030438069),(1831,139104396075057),(1832,492749472607348385689250130003689879191592),(1833,1139547611097522349),(1834,1010267275345448851108805279782),(1835,7261399777570449922909246547361830),(1837,2398310943704054120463),(1843,12282282007),(1844,16980476061),(1845,122060555886737),(1848,9150404801458388541468),(1849,842269347921674374),(1851,102816216883354),(1852,842272098110210202),(1853,1085489568872742976),(1854,19646963250823611354791942),(1855,130304678666394),(1856,1071953479478657070),(1859,1121516718168629403),(1861,9187573052623585460403),(1862,136903694819497),(1863,9187564047073665196177),(1864,106114953109676),(1866,106114953125934),(1868,11678121999),(1872,100059920670745),(1873,76473745663672971553325268),(1874,1080943082922696719),(1875,9150404794861318774800),(1879,1080983767806246939),(1881,132506990665904),(1888,1089998115900416169),(1896,6287707926264115781526423093952522),(1898,119857237680263),(1902,134702188298408),(1905,1121528812863652044),(1912,133603213615258),(1914,139104060399773),(1916,76473228925097594745315392),(1917,11437823592292419944470),(1918,74962367014719950362878150),(1921,108203104088588605979025455),(1922,128650578813027),(1925,7626800101776549144912080545464376),(1926,1139544862251368629),(1928,16174817425),(1931,8855491099955487432747),(1932,1080963428250927248),(1939,1139544312495554741),(1940,1139543212648046761),(1942,1288131758479573079),(1944,138554573144173),(1946,8486502191235264340118),(1947,9298276039463033053394),(1948,157244794028054),(1951,9298212957725321977899),(1956,14631256091),(1958,1139544862251368641),(1961,8855504605810728960144),(1964,1139543762806513837),(1966,1053939631262097546),(1976,1288079524361379857),(1981,8486484144393913065499),(1983,842273747645841542),(1984,74962256293718160435437736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573743 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229a0adcc9d1001 0xc426d416183de 0x5e639e852c82cf 0x7da0e4c5a518f5) (w 0x23045ec41db8d66 0x83612489b683cf 0xdd2124cb8706c5 0x4a19acbfd199e)) (q (w 0x1f1a1a5c25b00ee 0x12421afc84313b6 0x50c31e43679eba 0x21546aa87cc8287) (w 0x13d21c4c84910e2 0x18e21d0c0571486 0x1c5421a43a38696 0x7e41378c748777))) (q (q (w 0xc41d343d38376 0x10d679b8a26874f 0xc2c187861b13dd 0x2c6f987d2886f) (w 0x1f543c083430fae 0xb1471943438c62 0x187c6ac852917ca 0x11762be85e90cb6)) (q (w 0xb241a1831506a1 0x1bd4371845d086e 0x1d7c2be857b0df6 0x1b7425d87510efe) (w 0x197432d84c90242 0x119c13a43438bd2 0x1f743ed84cd01fa 0x1c641ee83e307c2)))) (q (q (q (w 0x19c4204872d09d6 0x12ec164857d17ca 0x19743f0865b0dba 0x18740eb80550bd2) (w 0x17a439a865b0c42 0x196c2d680c307b2 0x1f42061c7e70bd2 0x1f5c1a5878101f6)) (q (w 0x138c0c281870f3a 0x1edc38c84cf09ce 0x114422b840b0fb6 0x1dc42b783930686) (w 0x132431c86dd0976 0x19743f080c3089e 0x1f9c2f486310cb6 0x41d088da8187))) (q (q (w 0x18b43ba851d0fbe 0x48c3ea86370fa6 0x9a43e8871b0efa 0x61c3ce87d70696) (w 0x1d4431c85ad030a 0x1e0c32d84c90ee2 0x30c2d680010bd2 0x2b243ed40fb8fce)) (q (w 0x30c24d87b708aa 0x3ec02a854b089e 0x229c39540c38fce 0x13b207dc1ef117e) (w 0x63c3508dd50eee 0x3ec12a82590cd2 0x138a07dc1ef1bba 0x117c59442558062))))) (q (q (q (q (w 0xc4270425584aa 0x9d60188bb484b3 0xd0e3d682691049 0x116c1ba85070889) (w 0xaa47064351899e 0xe4e3b685f48553 0x154436a86ff0b92 0x1e443a285710682)) (q (w 0xcf41bd86390cf2 0xe4e37f83928743 0x18e437782f7095d 0x145409784a087b3) (w 0xe4c39182990e66 0xcf431c86790dfe 0xe4e1ec848f0786 0xe842e4876b0b6d))) (q (q (w 0x1d5c1a085510daa 0x18e433c87910e8a 0xf0c19e837b082a 0x2aa21a0c571091e) (w 0xbf41e18341072a 0x1e443ab86f70b6e 0xdec20a86390dde 0xe4c2b8848f067a)) (q (w 0xdec20a85ad0cea 0x219c2b8848f067a 0x16b433a83d91032 0x1cc6ff43419032) (w 0x181a039c17302de 0x12f412c439382fe 0xe865fa8e2c872b 0x80c2d38d19158d)))) (q (q (q (w 0xf6652f8a328787 0x35821f0c0d708d9 0xc3443b43e38966 0xf142c0430d84ae) (w 0x102657b8648878b 0x35c35d831905c5 0x31b221bc6390da6 0xc432944458332)) (q (w 0x7e4027816c88a3 0x26cc18c858e88af 0x11761ab818b0d76 0xe2232c18719e1) (w 0x137a236c31108aa 0x2c40e44738952 0x11f62d28e3c88ef 0xc72240c1250fad))) (q (q (w 0xf942e9448f874a 0x1d2c33186af052a 0x16bc2c18ae30e92 0x11c008821b03aa) (w 0x340c11e885d0722 0x193c44c86390d7e 0xdb41df863d0eba 0x17a41bd429589d2)) (q (w 0x12462d187ee87cb 0xf2250c28d1b01 0x12d626784db094e 0x135670d87b91245) (w 0x1c6a26fc4bd09bd 0xcf462244eb84d2 0x7260e4883889db 0x3ea283c1ef10a1)))))) (q (q (q (q (q (w 0x1d1414c828f052e 0x18e432785070d7e 0xa3e613883881f7 0xa642dd8aaf0099) (w 0x30143018ca08a2b 0x9dc138826d032e 0xc4676451986c6 0x20ea294c277193e)) (q (w 0x1aea22ac82f08aa 0x61c3e0852d9292 0x182413b83650016 0x14a4169832f022e) (w 0x14a61b18271032e 0x146429481f902d9 0x87c1b145198016 0x5b6005816d043f))) (q (q (w 0x3d343e085fb0a59 0x87c19881170016 0x3d4c1b1452982da 0x149a296c1910c92) (w 0x14b40ac85290a56 0xcc419683650312 0x5660b68519043e 0x5b620c803108c9)) (q (w 0x5660b68c4102b1 0x17ec64f8c570491 0x18ba0b6cb6702b2 0x65c1b181df09b2) (w 0x182410fc36502b2 0xd940c48f528493 0x146410f819306c6 0x87e5b382490c8a)))) (q (q (q (w 0x1464519855908a1 0x5b40058b5b0c92 0x9260ac821f16ae 0x1c105858b0065) (w 0x2d5c5ad82491836 0x5b410f86470c92 0xce0ac85190016 0x5b63fd89530a1d)) (q (w 0x1a9c16886990f55 0x3a9403b879b0f66 0x68c18387c4843f 0x87c286816d1b66) (w 0xea20b6c00b178a 0x1d5c30e85b70bce 0x97c34a8697110e 0x1ffc0b9851f0cb6))) (q (q (w 0x1fac40287a11006 0x1fbc3e0816d19ba 0x2c0198519105e 0x87e00587f882db) (w 0x1a540f286731df5 0x317c0d1817311d6 0x226c14683d88493 0x1eac3e28077060e)) (q (w 0x56410f824910be 0x1fbc0b680310066 0x350400587c10a32 0x5640188a9482b3) (w 0xd8c12887fa82b3 0x1fbc62f87c103ca 0x5b628c81890016 0xcc408b8949034d))))) (q (q (q (q (w 0x564019882f02da 0xee2019c3650016 0x16e40cb8a330652 0xca0acc2830b3e) (w 0x4145ad4033925a 0x41600580331c92 0x1eba0b6c5eb1079 0x2562124c7b50cae)) (q (w 0x6841d4c29b0522 0xee617282e30336 0x2c40386571005 0x4140c543d98316) (w 0x218412f8928820b 0x106633d807710de 0x4160f28105010d 0x2c401865b1009))) (q (q (w 0x4144a4450f8316 0x54c20688c6820b 0x2f408c80a506a6 0x63c34f89590dc2) (w 0x62c1ab889b05f2 0x1a5432b81e903de 0x1a2c28681a10336 0x1dc06b81730d26)) (q (w 0x113c01689b08337 0xb6c1dc8839120e 0x1a5434386730336 0x35c03b81730a1a) (w 0x1f543d18c351e7e 0x6040c486570f76 0x369c78b86db030e 0x7bc0c5800b020a)))) (q (q (q (w 0xb6195883503e2 0xb940d18a951021 0xc40b986950ce6 0x1fcc3658077060e) (w 0x62401587bb0f46 0x7bc116818b030e 0x416016832b106a 0x4140f289511135)) (q (w 0x233c173419b80ee 0x65c1a284f11b66 0x19cc0f2800b180a 0x310403b81730d2a) (w 0xd160c5802d020a 0x36cc42f84e91c45 0x1ec21dcc18b0016 0x2f408c80a507d6))) (q (q (w 0x14340d082db12b2 0xee42d0836304a2 0x6043f383451072 0x5cc34a87310b5a) (w 0xb4183832b00ee 0xbe4338873d0316 0x66c181883503d2 0x2943188660814b)) (q (w 0xb418385ad06ae 0x7a417c869f0316 0xac0cd8303106a 0x1f32052c02d0656) (w 0x61c05ec7cf0caa 0x61c3df419b8316 0x62c19580a505b7 0xa1c0c385da814b))))))) (q (q (q (q (q (q (w 0x1a5433982e306c6 0x2d9c146811702de 0xbe60c5832d0662 0xbe40c4802b0d8d) (w 0x7940c58105014a 0xd8a052c02d0656 0xcc44848c4102b2 0x201432a88070066)) (q (w 0x1fd40c5800b0056 0xea082c18b0016 0x111c0888397003a 0x56606b82da8077) (w 0xcac0168105014a 0x8b40f2883503de 0x3264329402d8316 0xa0c13e8edd0062))) (q (q (w 0x195440240a58316 0x25cc06b8105900e 0x2c015819b0d8e 0x2940cdc3650316) (w 0x944016818b050e 0x9242618972814b 0xf64496832b0312 0x294128802d0316)) (q (w 0xaec6a08f188507 0xaee0c5800b0ace 0x62436885b30d4d 0x1b6c1b2818b0302) (w 0xb4116818b0576 0xaee14180a504a2 0x62426189730d4d 0x62c287832b030e)))) (q (q (q (w 0x2e41e842db84a2 0xb6c2b3892d08c2 0xaec0198bc305a6 0x294016818b0016) (w 0x29605d82830062 0x412141c11f1169 0x3862082c18b0016 0x35c3dd42bb894e)) (q (w 0xa1c128819a85b7 0x66e0c5802d0176 0x20e210fc21f0315 0xef46cd42f98bca) (w 0x35c3fd88eb04a2 0x2c3fc8cbb18be 0x12e40c584650f7e 0x19042ef43038062))) (q (q (w 0xd1671285c51936 0x94414385b30f4d 0x202c0338839068a 0xe74417803301b6) (w 0x1efc181844f08be 0x11943fc88310fb2 0xb40c5800b11da 0x12e424d8031014a)) (q (w 0x19e0cd84bd094e 0x35c4758a951b35 0x61c0c487bf18be 0xb400587f904b2) (w 0x66c03380310316 0x5260a4883880cf 0x1eda0cdcb270659 0x2c3e9892d0ec6))))) (q (q (q (q (w 0x24b416d42598316 0xb6e0c5800b0fea 0x94411c84430d79 0x9640b982db005a) (w 0x94411c86bd0cee 0x29405d819b005a 0x19440c58c51045a 0x5d2016c067010e)) (q (w 0x8f411c82d104be 0x5d60338948814b 0x62c016828118bd 0x66c21f83688337) (w 0x17ca0cdc02d0316 0x21c0cd817500ce 0x302462f417580ce 0x5d40c5843f0316))) (q (q (w 0x27b2016c451005a 0xb40434175916e 0x36743c5402d80ce 0x290c01640678b9e) (w 0x92406b84188337 0xa2c0ef85428493 0x19242c6858b06c6 0x966016822d0316)) (q (w 0xd8c317803f1389 0x924116825909b2 0x624015819b0f7e 0xc8a01fc18b0656) (w 0x87a0cdc33f0526 0xcac0158001007e 0xac018816c8057 0xa1c1f086c6807f)))) (q (q (q (w 0x41422c818b04a2 0x2f601580bd0176 0x282a082c65b0f91 0xb42c28cbf177e) (w 0xf741dd40bd817a 0x2f4015894882db 0xb401f8a42817b 0x92655e8838843f)) (q (w 0x96634e86df06a5 0xa0601f8a5f0059 0x143c0d18a431249 0xa04016803f017a) (w 0x1f0428640bd8056 0x68c353822700ee 0x2494128827b09b2 0x1924521836306ca))) (q (q (w 0xfc28781970b1a 0x62c005802b017a 0x9f469a427b805a 0xb40c5827b032e) (w 0x2a1c0cb427b817a 0x62c05e827b08b2 0x297a05ec02b005a 0xac0168459007e)) (q (w 0x41608287cc807f 0x97c34a86cd10d9 0x1dc1f080d702e6 0x68c19581890d4e) (w 0xac0c5850f124a 0xfc7948105043e 0xb40c5802b017a 0xb60188a428057)))))) (q (q (q (q (q (w 0xae0c5892d0055 0x191c1ce858b1351 0xfe30486290c8a 0xac3f789090a31) (w 0x27ec5e140bd8316 0x65c05e85a70482 0x2ec136827704e2 0x2f60c5802b0fde)) (q (w 0x20e414c84e900cd 0x253c79386d10bce 0x169c4928c511786 0x41428780310b52) (w 0x9b41388197125a 0x2ec13b80bd0db6 0x194c0c5802b0fde 0x2d9c72440678062))) (q (q (w 0x19c1368d51032e 0xd8c0c5802b0fde 0x3a443f740bb8316 0x41622d8bb2817b) (w 0x2ec033803f1765 0x1fbc0c58d51032e 0xf24034403f8056 0x15a4324815f011a)) (q (w 0x1634125822b119a 0xfc47e826d03f6 0xac3f780bb0b4e 0x19fc41c403f8316) (w 0xfe01f808680cf 0x1fbc01f89150315 0x24543f7402b8056 0x1a6015898e807f)))) (q (q (q (w 0x20e2043cba11071 0xac243408d8192 0x1df2064c0e70177 0xac40a8827036a) (w 0x62e4c286e482bf 0x18a0fdccf30c5d 0x10404580c10cfa 0x18fc5f483df0436)) (q (w 0x2b5c3be815502a6 0x1a24373834f093a 0x18f448e84c90efe 0x1bb433b8aab182a) (w 0xac08f86bb01be 0x5541e084328083 0x18f40208689123a 0x127408f834f0992))) (q (q (w 0x20f441887d90056 0xc440e84cf105e 0x16f46334041899a 0x8144b788a114d6) (w 0x2314004837106e6 0x19441c582d3055e 0x11f428581b309de 0x3bf42a64063899e)) (q (w 0x65a045c4ef0ca2 0x133c1c18bd70a66 0x7fc08740c189de 0x86c2bf410f899a) (w 0x24c4e789b882a7 0xacc16687170ef2 0x36418885d11072 0xcf4191421f8056))))) (q (q (q (q (w 0x28fc408422b825e 0x18144f3424b902a 0xbdc3cf425f95d6 0x317a136c1d30532) (w 0x246c41c42718e0a 0x9ee277856c84ef 0x331c019858b0209 0x350462f40339c92)) (q (w 0x9f61fc8838820b 0x20e2140c2ad1071 0x177441c4287855e 0xab62f088388517) (w 0x20e2157c4ef1071 0x171c27a42cd9182 0xc0e015836085b7 0x101a15ec5c70579))) (q (q (w 0x17ec41c432b8b8e 0xd16015861c867f 0x20e21a9c02b0c3d 0xfcc41c435787e2) (w 0xda61fb883886c3 0x16da1c5c3fd1071 0xac31d43b98056 0xace1598838877b)) (q (w 0x20e21e0c5fd1071 0xad441c42b7856e 0xd76015835c856b 0x20e21e8c5c709e5) (w 0xac2c743d994ba 0x41e083883887bf 0x20e21f0cd6f1071 0x171c05943eb95d6)))) (q (q (q (w 0xfc655b88388167 0x13221f9c8891071 0xac31143f78056 0x3fe07f883887f3) (w 0x4821fec02b0c71 0xac31e41218056 0x106601586ec880f 0x20e2221c02b0c9d)) (q (w 0x2a4c41c4447939a 0x117e01586ba88b3 0x2cda232caef1071 0x231441c447d8b8e) (w 0x12765b78838890f 0x20e225ccb071071 0xac5fa44c997f2 0x4de09b883889b3))) (q (q (w 0x20e2277cc2d1071 0x10ec41c44f39852 0x13d64d188388877 0x1baa285cc111071) (w 0x302c41c450f8056 0x149e01587188a33 0x20e2294c9191071 0x357c41c452b9496)) (q (w 0x14ce6ae88388a5b 0x20e229bc5c70c19 0x22bc41c45399402 0x153e59d88388a9b) (w 0x31ba2acc5c71b25 0x171c5d445678b8e 0x16066d188388ad3 0x20e22c1cb7b1071)))))))) (q (q (q (q (q (q (q (w 0xac3c4458f9842 0x16ce0158dc88b57 0x1e4a2dbcdb71071 0xac3be45b98056) (w 0x174670d88388b93 0x20e22ebcaf31071 0x171c65745db9c1a 0x636015818c8bbb)) (q (w 0x21722efcbdd1071 0xac4a545e18056 0x17ae015887c8bcb 0x2d6a2f9c02b111d) (w 0xac78545f58b8e 0x17f6015889e8bf7 0x3d62213c5c7084d 0xac44e46018b8e))) (q (q (w 0x181601589448c07 0x822303c5c717cd 0x171c12142098b8e 0x18262e38d048487) (w 0x3b02306cd651071 0x356c41c460f8b8e 0xf601e88388c37 0x20e230ec02b0eed)) (q (w 0x16c41c42ed85da 0x5f60be883880b7 0x1ada1ffc3ff1071 0x3a2c41c461f8056) (w 0xdfe2e3837e8c43 0x4a311c5c71649 0xac4f040138056 0x18ce2e38b348c53)))) (q (q (q (w 0x21da31bc5c70cc9 0x3a8c41c46398056 0xbbe17788388c77 0x1e3a31ec5c71835) (w 0xe0c41c463f8056 0x8e01188388707 0x114a2ddc02b0b75 0xac26044538056)) (q (w 0x190e015891e8983 0x20e21b6c02b06d9 0x2ac441c4425884a 0x71e2e381c68c9f) (w 0x125a02bc0571071 0x171c1d744978056 0x4ee2e3813a875f 0x20e215fc2bf1071))) (q (q (w 0xac026401f803e 0x1662e38058809b 0x20e232acb9b1071 0xac0d344cb8996) (w 0xece1d98838834f 0x20e20fec1fd1071 0xac4d9456d8ada 0x196e01589b48caf)) (q (w 0x106a330c02b15c9 0xac1d8441b8056 0x52e015814a8763 0x202332c72f1071) (w 0x17fc41c40818056 0x154e01585528bff 0xe8a186c02b0619 0x45441c43a38056))))) (q (q (q (q (w 0x19d67788838822b 0x42a154c2a91071 0xcd441c410b8056 0xd461a88838866b) (w 0x50e2e3802b0285 0x20e21c4c5c70711 0x79c41c467b8d22 0x19f64e5883883cf)) (q (w 0xd2a0a3c1471071 0xac1d0434b8056 0x2e62e380b88743 0x20e221ac4351071) (w 0xac21b4327864e 0x115e2e38456886f 0x20e214ac02b0529 0x135441c44b5896a))) (q (q (w 0x13b601584ec89ab 0x3ea283c02b0a0d 0xac28a40fb8056 0x62e0c588388057) (w 0x20e2031c0631071 0x30441c408b8116 0x43e08788388183 0x20e212fc25f1071)) (q (w 0x3a9c3d2427b84f6 0x8361068e6a8a2b 0xce418f82110b2d 0xbf417b82dd0cd2) (w 0x205218fc6790dde 0x295441241b5836a 0xcaa2e3c8211012 0x1464739467f9336)))) (q (q (q (w 0x1a1e14c83de8a33 0x1a2e22184e91bf1 0x340a348c833106a 0x146c1dc46958a3e) (w 0x1a5e0c98b528a37 0x204c4088f030fe9 0x1fdc14c813a8d33 0x1a8678187f68d3b)) (q (w 0x2092353c769081d 0x196a350c8230d42 0x45c22f46af8532 0x1aee38981208d6f) (w 0x11d424e46bd9756 0xab614682ac8d8f 0xbb2365c33d0cad 0x118c27246cd875a))) (q (q (w 0x1b5e0188e148da3 0x1e8236dc3c3167d 0x226422146df8746 0x1b8e180881c8dc3) (w 0x195a372c59305d5 0x39a2374c8090aaa 0x58441146eb8b26 0xcec2fe46ed8246)) (q (w 0x1cf41f4840e8bfb 0xbf434f86710ed2 0x95c72b43e985ee 0x71237bc1a30deb) (w 0x7160c885a303f2 0x154c0e286f70fdd 0x83c16c85ad0c72 0xa441f481210e62)))))) (q (q (q (q (q (w 0x202c32285e70b9e 0x164c10786310b5a 0x7e6090875f0e62 0x7e21cdc39b0989) (w 0xf441cd86151e0a 0x20cc620881d0dca 0x17f441141f98a6e 0xfa2262cf7b0fbe)) (q (w 0x4940f28975189e 0x18fc39983210602 0x83c31885ad0676 0x19e4377829907a2) (w 0x4843af873107fa 0x1bac62081f9098a 0x179c34e45fd8dca 0x16ec0f289750c8a))) (q (q (w 0xb642fe8821024a 0xf443728c410b26 0xe6c0f1412583f2 0x4942c986450bce) (w 0xa64090875f098a 0x310437583d103f2 0x120441041258dca 0x494729853683c7)) (q (w 0x7e61808656824b 0x42c73d895f0cad 0x34843f786510b3e 0x17421cdcc41183a) (w 0x367c1cd448187aa 0x49424086eb0dca 0xa5c03a89fe8737 0x10cc2f581ed00c2)))) (q (q (q (w 0x1bb445381550646 0x20ac0f188230f4a 0x19e448e88210fae 0x101c2e486bf0d1e) (w 0x120437586e507fa 0x9fc128849b024a 0x31041cd826f0fde 0x18405388ec80c3)) (q (w 0xd4a030c5930c92 0x31fc77c84e7112a 0x89c21240758b3e 0xd4c146851d0b8a) (w 0x1b4c443844f05c2 0x13c41fe812107f2 0x7e441181a300ea 0x1fbc37486450bce))) (q (q (w 0x34dc476898b183a 0x494240859300c2 0x27b2030cc4105b2 0xe9c3d2811f00d2) (w 0x20843eb806112c6 0x1fbc37586e503f2 0x31040928481183a 0xe9c1d1851480c3)) (q (w 0x20ac32b82d912c6 0x120460e87ef00c2 0x2072030cc41024a 0xd4c28e85c50aa6) (w 0x179c09088871076 0x4942c984830c8a 0x47c0ba40699882 0x39c442a8db30476))))) (q (q (q (q (w 0x1dc16c830106b2 0xec4182825880eb 0x1dc03a88211056 0xb244b183a70a2a) (w 0x262c60e87ef00d2 0x83c16c863111da 0x120c62086eb0dca 0x164c0308649024a)) (q (w 0xb8c6f882e080c3 0x1d605682f880d3 0xa3c30d80b10b6d 0x34422f40a789de) (w 0x2c62f382ac815b 0x2463c820505b5 0x496180835c823f 0x5d6508842b1695))) (q (q (w 0x78e3c089a51059 0x7b64cb8901080d 0xd120fcc21703ed 0x3dc4544227889e) (w 0x9660bf847281ef 0x202213fc0770175 0x165a147c815006a 0x1e0440442978fe2)) (q (w 0x3cfc3f641e383c6 0x122463e42ad90de 0xcae195803c860b 0x37aa1cdc59f0b0d) (w 0x7b432b85c9082a 0x359c00c41ed86f6 0x18e2212c19506f7 0x9b45a8442b85be)))) (q (q (q (w 0xc0a219c33d095e 0x2f42239c3011c9e 0xf44ce44818426 0x129c58a84da8913) (w 0x9cc12644c5899a 0x3b7408782b889cf 0x30436c42b985a6 0xdc41b984b9076a)) (q (w 0x133c2ed82b9090e 0x77415785a50ca6 0x7240df81c107e6 0x176a0dfc003000a) (w 0x2da41e484db0572 0x17fc1e0862506ea 0x16940df843b0a6a 0x141f981dd055e))) (q (q (w 0x70a0dfc1c90382 0x6fc2d282af19f2 0x18a15cc4cf0383 0xabc2c785db0c42) (w 0x116466b808a80c7 0x65c11f828704f6 0x18c00384cb180e 0xae40e080310046)) (q (w 0x77415785a50386 0x8e0df81c907e6 0xad430d807502c9 0xed44f98009079a) (w 0x18e26783270db2 0x1d665283050c2d 0x58c0b2817b1a25 0x2fbc29a86128117))))))) (q (q (q (q (q (q (w 0x1d4145808b088e 0x25b4154856500a6 0xc40208063000e 0x77415785a5099e) (w 0x6f400581bf07e6 0x8e52181c90046 0x3b742a1858d07d5 0xdd45868277036e)) (q (w 0x14e15785a518b2 0x18e018864109b5 0xfac522818b0db5 0x100c029858f00c6) (w 0xed424380070bb6 0x9dc1ba839906fa 0x169462c83350bbe 0x102029c023055e))) (q (q (w 0x2c387865302ca 0x188420f85391b9e 0x19541e084d506d2 0x316419a827707e2) (w 0x14c22384590b4a 0x151c2954063855e 0xe1203ac59d0322 0x177c1ab83b50006)) (q (w 0xdc401185a518b2 0xe12045c2af00a6 0x9dc2b181b91592 0x8c2d28c59066a) (w 0xabc029844706e2 0x58e031808b04be 0x151c17486db0b1d 0x64426784491a1a)))) (q (q (q (w 0x9dc0b1859d00ea 0xdc42d28c59066a 0x18c157805308b2 0x1c1da40638116) (w 0x169462c85df00c6 0x14c2238167055e 0xabc2d28c59066a 0x18e21e8cd080a7)) (q (w 0xfac4ce86250a55 0x8c15780630516 0x9c6694063805a 0x43c17c80050052) (w 0x65c2438cd1070a 0x15b4522899d09b6 0x9e0318023055e 0x33441c0838b0011))) (q (q (w 0x9241b7802707d6 0x8c15785a514d6 0x14c232805f005a 0x17c1b98a6a80bf) (w 0x1b6202fc2af0b4a 0xa42de80c1049a 0xe1429580031892 0x8c2d284db099e)) (q (w 0xb41b984f506e2 0x111c029805f0abe 0x3342014c2af0992 0x18c01383eb1592) (w 0xb40118375079e 0x2832013c02900be 0x3b7459f85db064e 0x170c24381d9047e))))) (q (q (q (q (w 0x2c341cc837d09ea 0x8c15785a506de 0x17c111855f005a 0x8e013802900a6) (w 0x9e2d481b309cd 0xe4a014c03d0ba1 0x55c0894053899e 0x192a02fc0cf019a)) (q (w 0x20ba031c423097e 0x18e203ac7bf13b6 0x25fc15e408b84d2 0x36fc021875a8183) (w 0x1b4c37c8b9105ce 0x30045b240cd8d36 0x1bc0fd410f8a76 0x11d45b2800082af))) (q (q (w 0x59663687ee82c7 0x59e3288cc90001 0x238c68f8adf0081 0x135c269846b0002) (w 0x19440b381df0c5e 0x58e01881630326 0x43e0b1810f0001 0xc0a0b1c2ff0d95)) (q (w 0x26ba0b3c26705fa 0x3f613e83b301fa 0x200c436877b1029 0x3320c5c86f104e) (w 0xff431c807b0466 0x5ba0d9c0e70176 0xd120dcc17317da 0x6fe29184fd071e)))) (q (q (q (w 0x2fea0e0c20712e9 0x1cfa0e1c6f9022e 0x17cc33b81c98462 0x1f8c40a841902be) (w 0x2bc046415f836a 0x2be266820c811b 0x23c44ae8e5b0bc1 0x13a443141d98886)) (q (w 0x7ee19e849683bf 0x1122106c4631591 0x2c41ef423f81da 0xc450140b187f2) (w 0x97e26783828493 0xa8a13bc4d10cf9 0xcac63e427b8016 0xa2e0188920850f))) (q (q (w 0x1ad2151c4d1057d 0x13340a442a98b4e 0xabe18a861e8293 0x165a15cc3a30f39) (w 0x1afc0b882bf8636 0xb5c1fe86770dde 0xc1608e85f285d3 0x2094409877b10cd)) (q (w 0xb9a18dc8691002 0x114c434432b8536 0xd5e13e8492866b 0x340a1b4c665014d) (w 0x45c056437d8dc2 0x10642e583ba8703 0xc1c06d841b07be 0xc426687548707)))))) (q (q (q (q (q (w 0x20f21c2c00b103a 0x794128881d11aa 0x1fbc0dd824f049a 0x2c418812f070a) (w 0x342401884cd0ca2 0xd341878668849f 0x1b9c5be85c90c72 0x93c405438587ee)) (q (w 0x20ec4c2837a849f 0x20f400087bf043e 0x11dc12780311bda 0x133441884cf105e) (w 0x45c56c83ae8727 0xc9c090875f08be 0x87c41d43b389e2 0x20f441788310f7e))) (q (q (w 0x7fc1bd800b103a 0x3bc1d983d1180e 0x2ea077c00301a2 0x3bc2a7421f98be) (w 0x133c2668031004a 0x20da012c393049e 0x1afc1288d0f0b82 0x7942ae83fd0bc2)) (q (w 0xc9c2a6819909e2 0x1334328800b020e 0x941c9824f099e 0xece01282f281df) (w 0x23a1dac24f1ace 0xcc462f814502fe 0x9447ae82250476 0x8b412780050006)))) (q (q (q (w 0x23e26683fd0d7e 0x317c04ac0950d19 0xc11b823b03ca 0xff435f824f000a) (w 0x8a47594225899a 0x317c40e80910baa 0x1400180948123 0x44204ac24f099a)) (q (w 0xdc41ce835f00be 0x14742a2811706fa 0x375c2e085c31cfe 0x24411e81e5012a) (w 0x6c010808f044a 0x2c41983b30332 0x8b41278651000a 0xff434d86bf004a))) (q (q (w 0x6541c980ef099e 0xed437e83b50322 0xf4412784cd0006 0xd9a02fc39301de) (w 0xbcc001801b0042 0x3d7411185c106b6 0x8b4328800b03ca 0x1bf41fe86bf004a)) (q (w 0x3bc1e8805f06f6 0xc266824f0726 0x14741be8834804b 0x89404a8dd70b86) (w 0x66400d8021011e 0x1bf441980250766 0x3bc1e8805f06f6 0x1944001800b045a))))) (q (q (q (q (w 0xe1c9824f099a 0xc3f783d30001 0xe04197401b849e 0x9341398d4505ea) (w 0x468481bb0ca2 0xc3f7824f0036 0x6e630815e8007 0x8619080490645)) (q (w 0x962d582dd08bd 0x1a2a02fc0451581 0x11c03e408f852a 0xc24167835c80fb) (w 0x4bc40440918bf2 0x4c1fe40959042 0x1fa406187e281df 0x44625686cc8187))) (q (q (w 0x57e26789d306e9 0x2bc20c8c34110e9 0x91c3f74225899e 0x8de13c87ee8453) (w 0x3ba123c8dd0f7d 0xdc41ff424d84ba 0x117a127c45b06a2 0x4428741298252)) (q (w 0x12c1b64011801e 0x133c417404b8092 0x9e6267845484e7 0x106433b8f4913b5) (w 0xb7613982cf899a 0x20f2191cb8d0c55 0x18a441043418062 0x133430f4351812a)))) (q (q (q (w 0x39fc73b85c086b7 0x45c0008323032e 0x9cc06c865108be 0x9e416e835f821e) (w 0x11fa13cc7bf089e 0x1c541c487c10706 0xce40d643678832 0x10640b680b0835b)) (q (w 0x17a406540b1860e 0xfdc00588570ee2 0x20ec01883670d7a 0x133c13c84cd04e6) (w 0x2065c27301b2 0x207432883f70202 0x9cc41d87f90016 0x32c058883a8203))) (q (q (w 0x9e4139810101b6 0x1af441840b18f7e 0x133413c827301b2 0x135c0638bfe8197) (w 0xb3c1af858309a6 0x32c05884cf0082 0x1adc19840c784e6 0x135c2358adf0442)) (q (w 0x10416e835f09a6 0x2c408780c7032e 0x31e266827301b2 0x1f6206dca610939) (w 0x20c40008aab0f1a 0xff434d80db032e 0x20bc05880cb021e 0x1efc06384cd099e))))))))) (q (q (q (q (q (q (q (q (w 0x30bc075811e8163 0x5cc03789311bda 0x6f405884cf0ca2 0x32e0688c2e818f) (w 0x39e206dc6ad0355 0xd6413640eb8646 0x183c7c041019b22 0x4d609a8dee823f)) (q (w 0x3aa0b6c0e71409 0x106433b816f022e 0x6ae13781c481d7 0x50e2f3828d0285) (w 0x39c5c8815701d5 0x3ae20c86770ca2 0x34420c8677018d 0xe8c3d340c7985e))) (q (q (w 0x55e06387ef103a 0x243a38b1b1015 0x20743868831107a 0x2e2c2848197054e) (w 0xc01880b102ae 0x106438f80c70fde 0x31e00084cf099a 0xaa46a2896d17b1)) (q (w 0x55e26686511922 0x3d2440e81fb1079 0xc465681571016 0x31e06383d1099a) (w 0x2d840cb8285012d 0x1e9c4058b8b11d2 0x20f41d1817b0e8e 0x1fbc40e870d1062)))) (q (q (q (w 0xc40588651018e 0x133420c871f0006 0xd1204bc001099e 0x20ec5f7817b141e) (w 0x1334058870d06fe 0x1dc438f84cf0062 0x293428e83f70832 0x133c3288b3102ea)) (q (w 0x31e04b82db0062 0x17342f38e0306fd 0x20c441a83e709d2 0xc405884cf105e) (w 0x20cc203875d099a 0x25e0008097018e 0x23941fb86e70865 0xdfc04040c7880e))) (q (q (w 0x139424d8bef1696 0x5ec35e835b089e 0x1fe4386883101ce 0x106438f80310162) (w 0x133c04b882f099a 0x24b405840818002 0xc0422e40818102 0x55e19e81ec812f)) (q (w 0x5d6040819302f9 0x160c09a8bff0939 0x10c209ac081099e 0x6f6040825f0502) (w 0x32641780c90ff1 0x2e42034c6a500d1 0x3d2424b41c591ee 0x202c266881d067a))))) (q (q (q (q (w 0x39c1ad41ed8682 0x7ee3fc84cf105e 0x2c0fd41ed83da 0xc02d41ed83da) (w 0x9c00040038102 0x45c6418175032e 0x39c05d845f00de 0x133c001882f0ff2)) (q (w 0x782013c04103da 0x20740d98001018a 0x1fbc001882f0ff2 0xc5405884cf004e) (w 0x9e040804103da 0x19c14681e107bd 0x106433b81c309e2 0xc41787f901ce))) (q (q (w 0x7b402081bd099e 0x9e0408031004e 0x2c4013847501d5 0x10400187f9105e) (w 0x6ca013c4cf03da 0x1fe418a881d03c2 0x2040208003105e 0x9c3f784cf03da)) (q (w 0x317c74780008063 0x1fe407386510176 0x9c3f78003105e 0x4d4267810f032e) (w 0x139425b84cd03da 0x2c40bd803108ea 0x6058892d0082 0xe11e82c70475)))) (q (q (q (w 0x2a52013c44f0c05 0x32c22f40318002 0x16e0008cec8083 0x20ba033c0011a01) (w 0x5fc242408180a6 0x19e03387ee8163 0x1a4c47284a10455 0x290a062c0cb1102)) (q (w 0xe9c3d140cb8002 0x1fe43bd883c81d7 0x43e40e880b1076 0x13042ca83390bed) (w 0x1fba09ac6630cda 0xe52062c747018a 0x20447a417582fe 0xe9c3dd84c31ad6))) (q (q (w 0x1ecc0ba87e6837b 0x7b601888368387 0x317a0fdc00119f1 0x2ac41e87ef02ea) (w 0x12c41d880c50082 0xff4377880b1e92 0x1e9a062c83103da 0x43c0458221874e)) (q (w 0xff437781e10296 0x31640e81ed018a 0x43ce83a30ee5 0x1cfc0208e98821f) (w 0x1061fe869b023a 0x7d20a5c1e10c71 0x432941f598ca 0xcdc13380688457)))))) (q (q (q (q (q (w 0x16c3f7425f8672 0x25e073809680b7 0x20f2136c0ab0b91 0x32a43f78d390dba) (w 0xff42e4867904a2 0x1074323426f83c6 0x11f4573837484e7 0x31422689e904e6)) (q (w 0x9ce00080cb05b6 0x20143f382991515 0x97c09242799032 0xa160f5832084bf) (w 0x47419d80250c7d 0x22012c3f70dce 0x4de00081370932 0x9ca153c1fb0fdd))) (q (q (w 0x9ba139c0c5094e 0x314065849b0952 0xaa600084da84df 0x1684154844f13ed) (w 0x1dc4373820d0f7e 0x451542c787ee 0xb3c1bf8344859f 0x293428e83f70ee2)) (q (w 0x9cc598826f058e 0x32c16d85a11076 0x14e0298c5e84df 0x118c01c83110f7d) (w 0xb1e2538a07089e 0x5cc302825918bd 0x96600084190cee 0x5cc62f8e6b0f7d)))) (q (q (q (w 0x37fc5f542dd8002 0x1d215fc171057e 0xafc62f81691cd6 0xe418582dd01ca) (w 0xb1c417846d059e 0x19dc1fb86e7094e 0x20ec1fe86bf0832 0xb6c08f87ef1016)) (q (w 0x406580c504de 0x20dc3cb883c857f 0x1fbc40582bf058f 0x32c16d826f023e) (w 0x9f405a411f903a 0xffa05ac001094e 0x9be25184a519fe 0x275c15a82a305e1))) (q (q (w 0x9bc24c813709f6 0x4de000827d15f6 0x9743f883a70f91 0xe9c03a42a38fde) (w 0xba462f8169056b 0x19dc23682dd0546 0x129c20c883b1016 0xc43f7882f018a)) (q (w 0x2d606580b503f6 0x43a151c0c5023e 0x11e41eb80af0082 0x5244db880b09b6) (w 0x10600081371662 0x7ec3f782c71015 0x47c06582a30082 0x1fe2020c477018a))))) (q (q (q (q (w 0x195c2aa8e71004a 0x9cc0f1810f8082 0x4de343880a823f 0xf5c0a4c5130986) (w 0x4020811f0ff2 0x15545158038823f 0x1041fe867904f2 0x2ac00080c5094e)) (q (w 0x5ec0a4410f821e 0x314477810f0ff2 0xf94403410f8082 0x5260f18279024a) (w 0x130c417817b0da1 0x644180813701ce 0xc6c0a484a90ff2 0x1b9c33c810f0316))) (q (q (w 0x31408f83f707fa 0x2d4087c0410196 0x26c22940b5818a 0x47454585610586) (w 0x195c2e48e7103a6 0x19e420c867703c6 0x118c13b411f87fa 0x117441780d10986)) (q (w 0x1fe40c88301012e 0xfdc373818b1016 0x3140878031016a 0x10640e80410196) (w 0x125204bc33b0609 0x408b811d1a96 0x3161ee848e816b 0x48c180889304bd)))) (q (q (q (w 0x1b9c42d87ff0532 0x43e090867307ee 0x154209bcd33105d 0x7620a4c1eb0af2) (w 0x49c149818b833a 0x1fcc08585b90256 0x225a0c8c8670fde 0x36ec3f341d9881a)) (q (w 0x7944b38001012e 0x7ee1e8897513fa 0x1d343b68bf3081d 0x1d7c19b83390ce2) (w 0xaec42a425f8242 0xa4c2298117025e 0x149c2e783dd053a 0x1542139c1210ebe))) (q (q (w 0x388a13cc1eb0436 0x1cf42d18c1d088a 0xb2c13c86710322 0x97c2e4825104e6) (w 0x219c27485ad0266 0x7ec090873110be 0xdf2149c81910ea 0x97c0ea82a3839a)) (q (w 0xa4c27486570c72 0x7ec43385b10e82 0x2064020885f0b5a 0x36403941fb90ea) (w 0x26bc3e687b3105e 0x136c36b866902fe 0x162c1dc852109c2 0x1f9c25e86490ade))))))) (q (q (q (q (q (q (w 0xcec19b833906b2 0x2eba149c0011032 0xfdc3a882930bc6 0xa4e00084190cee) (w 0xa4c045863f0385 0x70e1fb86e71032 0xdb400680470cd9 0xc6418b845f02e2)) (q (w 0x63c3b6840f053a 0x19dc19b83390ce2 0xa4e090875f0832 0x1ae41d280b510a9) (w 0x172c20a8453063a 0x1f342078091053a 0x1ecc37f83a70eda 0x172413982690596))) (q (q (w 0x1b9c43a81330526 0x1cc420c871f07ee 0x24627481210ebe 0x195c31c82670525) (w 0x70c43384e90122 0x7ec43685b10e82 0x10442f881910ea 0x1f7c1eb87c48123)) (q (w 0x13144f940b58002 0x8142c288fb0c92 0xf44104897511be 0x19b20e1c59f0082) (w 0x35406983a100fe 0x63c334826b00e6 0x1ed4227864c80e7 0x1494132860300ff)))) (q (q (q (w 0x2c43da41fb8002 0x9440fd80730746 0xf5c3e783110c72 0x16b40f183370672) (w 0x19dc1fb86e71036 0x1e52058c0010832 0x10a404b8231008a 0xc3c3e783d70fd2)) (q (w 0x195c2e4830b0622 0x206c20c86770162 0x130c6c841fb8002 0x70c0fd8860840b) (w 0x24402085490b3e 0x7ee36b87d88387 0xe9c3ce42098f7e 0x826188820884d7))) (q (q (w 0x149415142738676 0x1f843ef87b700e6 0x6c41b887268547 0x164400085a304a2) (w 0x1fe42ab81931a0e 0x16b410282a3097a 0x106433b83f70dce 0x18e412881210ce6)) (q (w 0x7ec60e85a3045a 0x13a40f78e508363 0xa8e3f087df03f7 0x1eaa15fc001153d) (w 0x12f415f87ad03f6 0x1fbc12d82570546 0xce413986390362 0x16b4048833b066e))))) (q (q (q (q (w 0x1042d887410386 0xa7422941b19016 0x25c5f1873e83f7 0x106433b85a30fb2) (w 0x72404b427384a2 0x9cc3f782530546 0x172420c86770b5a 0x72632b830f0616)) (q (w 0x195c0e4814d0411 0x16c43a0880b0362 0x5360e180910082 0x1fbc79f830d1ca1) (w 0x2c41eb85a30f9e 0x16b40f183370672 0x16c43a088691036 0xa7419a40b18002))) (q (q (w 0xf5c3f4811d1516 0xc2c188830f0f9e 0xff433c80b10cae 0x206c430886909d2) (w 0x24402081c3029a 0x8741e240b18002 0xc3c1ac8cb7029b 0x1f421c41b18616)) (q (w 0x126c3dd80d501a6 0xe9c124890b0e12 0x113c3d189d10c8e 0x17ec32f808b0bce) (w 0x1dc43a881b1051e 0x205420c867707ee 0x10440880910162 0x9a4075407d8a92)))) (q (q (q (w 0x34e32b85c90e0e 0x1e8c2ba83a31af9 0xc3c1ac83a7196e 0x1d4438383010616) (w 0x6a206ac0d307ee 0x2744355880f037a 0x179c2f687a30d02 0x17ec045826304ce)) (q (w 0x5c06a828f0c72 0x204c0a886950496 0x204440a80d300fa 0xfdc3b880b10122) (w 0x1cc420c87150cee 0x1f1203ec0410242 0x34e18887c90362 0x3561cf817b09bd))) (q (q (w 0x6d2075c0010fbe 0x34c07580d50362 0x202069c0010a92 0x22c25e87ab08da) (w 0x20642d87df0f8a 0x40da88b1175d 0x14944ca807281d7 0x387c1a982490f92)) (q (w 0x191c01c85e7089e 0x1b9c04080eb097a 0x106433b83f70ee2 0x18e419c83370676) (w 0x6d4045826a8103 0x5ec26e803881d7 0x34c04080eb097a 0x41fb87510676)))))) (q (q (q (q (q (w 0x25c02f873e8073 0x2a7a02fc4190cee 0x1e6c02f8055097a 0x1f24134825d04c6) (w 0x418783110616 0x1f8c134826a80ab 0x3414e81f480bf 0x2a2c1188211008a)) (q (w 0x19dc04b85610e7e 0x2061fe86790832 0x15404080d500bd 0x152401c86570b92) (w 0x1f402080b10122 0xe8c0d440398002 0x28fc00b879d0d56 0x13a434a83a70d02))) (q (q (w 0x1cc40da887f0fc2 0xc3c3df83010242 0xc443df86d70622 0x15619c83370676) (w 0x13f404bc0171a21 0x99c34a84e90d02 0x21fc3f0851f1162 0x99403940d3836a)) (q (w 0x1f240ba89950f5e 0x6d60ba87aa81ab 0x22c0da8a2b0cbd 0x81406984bd01aa) (w 0x106433b83f70dce 0xcec09087310ce6 0x15431c8339066e 0x1b5c07540d38002)))) (q (q (q (w 0x15619d805501a6 0x9743408097147d 0x1f14274869504f2 0x20204bc7c70f92) (w 0x17c08e8a8b03f6 0xc3c18583fd0cf2 0x25c36b85c90cae 0x4941858311061e)) (q (w 0xe402a86570b92 0x1b9c058809100fa 0x1d04090873107ee 0x1fa01cc0410b62) (w 0x78c0d884270116 0x21bc43083f70ea2 0x30a02ac0010a92 0x2043e787b502ee))) (q (q (w 0x195c2e4831104d2 0x104048854900aa 0x2c401c886f1036 0xab41ed40558002) (w 0x1aac2b9838d0352 0x19c43408cb70e16 0x1d44180830f06b2 0x21bc1fe86bf07ee)) (q (w 0xce419b801710d2 0xe3c37d407d9036 0x109c70f86ff0826 0x1dc419b807d0c72) (w 0x28fc34a881b07ee 0x1cc4430886909d2 0x35f203ec86f0242 0x178c185830f04c6))))) (q (q (q (q (w 0x1f432b85c9024a 0x1a5451f8017021a 0x21bc02a886909d2 0x1cc43a0803910c2) (w 0xfdc09085b10dce 0x5e05880910082 0x1d1c192821100e5 0x19e420c8677025e)) (q (w 0x1c6c0e9833d07fa 0xfdc37384d9095e 0xe8c13080728073 0x215425482bf0f66) (w 0xf5c3e684d90072 0x12bc0e980810fce 0x1b9c2d688190e36 0x420c867707ee))) (q (q (w 0x18e44a383528073 0xfdc2f487710e0e 0x127c0a94055802e 0x172436e83bd061e) (w 0xf5c0f187d50cae 0x167c2d6863100aa 0xe45be85e90efe 0x5c1fb86e70a92)) (q (w 0x74c2da40558002 0x1c6c25786dd077a 0x17a45be8055067a 0xfdc373877f0072) (w 0xe62a485ad002e 0x1560e9830900e5 0xb6408e819b0625 0x1f341eb811f0fce)))) (q (q (q (w 0x9e40c8822d00aa 0x19dc37386790e82 0xff42d8865703a6 0x1c6c20c83f709d2) (w 0x217c40c8867067a 0x16b400b86310082 0x1a7a02ac0010072 0x78c36283bd0af2)) (q (w 0xc0418783d7053e 0x1ce00086310e0e 0x28a42bb8afd0975 0x152c1a9834d0816) (w 0x173c05180730cae 0x1dfc3af874116fa 0x16c429386e70ee2 0x204c0a883f70242))) (q (q (w 0x89a039c5e91022 0x42e284db0a3a 0x1fe231882e80fb 0x126c1de856f00f9) (w 0x1b743b8877f04a2 0xcf42f483f70e36 0x10401c805500e6 0x25843a94039802e)) (q (w 0x11241bb83dd126e 0x1c9441780f3044a 0xc3c2bd857d031e 0x18b45be85550e0e) (w 0x1dc4398875f06a6 0x48428f844f0dce 0x204440a873507ee 0x4da02ac0010bd2)))))))) (q (q (q (q (q (q (w 0x1e7c1a2828d0e4a 0x216c3cb85af031e 0x4da039c21b067a 0x1e7c208828d1b1a) (w 0x1cc2bf8797111a 0xff433c87710ff2 0x195c185830103a6 0xef410d86dd078e)) (q (w 0x17a419e83f70efe 0x762039c71b1076 0x216c2748527037e 0x86c3df80730ae2) (w 0xc2c18883bd078e 0x1dc43bf873103a6 0x48438d86570dba 0x15419e85e907ee))) (q (q (w 0x5c02080391076 0xe60008a5e802f 0x25200bc0171039 0x3140008117092a) (w 0x4743eb84b31a92 0x1d7c4048117012a 0x42d887410242 0x1ce46581fc80ab)) (q (w 0x1f632483ab0c8d 0x1fe4053847309e1 0x1edc1d382b88103 0xf5c1d1879a8123) (w 0x19c0008091057e 0x9f44178093094e 0x45c00b82bb07ba 0x20f420c8715023a)))) (q (q (q (w 0x2467a4880b1076 0x4743db805f04d9 0x33ec0bd87be80bf 0x9f4417809300be) (w 0x45c15d83dd002e 0x202c41d84190e2a 0x17e41e80911e92 0x22c0388e11063d)) (q (w 0x32fa048c45f07fa 0x26c0c54093807a 0x196c03c83370672 0x20d40b881ef0216) (w 0x106422f86771066 0x19dc15a88d0812f 0x1fbc04b80930832 0x1eaa049c0011a02))) (q (q (w 0x24a04bc7c5074e 0x4d2049c041002e 0x6c4419407180e2 0x1b9c41b84c71162) (w 0x125a058c3f70ea2 0x1dc441b883300fa 0x10401e83f70ea2 0x17c405883b0126)) (q (w 0x1c411040c5802e 0x37c069c17100ea 0x117c373867701ca 0x31441783f70832) (w 0x31602f880b1076 0x49441b807d1065 0x1d44373803d0ff2 0x19dc05483f70ee2))))) (q (q (q (q (w 0x5c02080c50832 0x17c405883b0126 0x35c048809680fb 0x19dc0b8845f0ffe) (w 0x1f441e40918832 0x413e8f3480fb 0x3440b88c5f056a 0x1fbc20c845f0cee)) (q (w 0x3f2049c0011a02 0x2c43f740a9894e 0x308c2a480f71076 0x422f80d104fa) (w 0x2c460c83b68163 0x274c47f805d0956 0x117c06885b704fa 0x34c41d405d8002))) (q (q (w 0x5c400683f70dce 0x20bc06f84190cee 0x20f422f809300ba 0x17c00b80411016) (w 0x113c32f405d80fa 0x20bc0408277102a 0x20443fa855501ce 0x34400b80411032)) (q (w 0x57c1d684f08103 0x3fc13e80a705da 0x1f9c41787cd0966 0x201401280e701ae) (w 0xe9c3d0409381a2 0x1f0437c80df00e2 0x18c0af4071905e 0x23fc27d83ad0ab6)))) (q (q (q (w 0x274c04684f10956 0x9f405385b704ee 0x20404980710002 0xfdc373801700fa) (w 0x19dc0b8800d01a2 0x10402e845f0832 0x444233406380be 0x29c13b89d309e2)) (q (w 0x1fa441787cf04fa 0x201c01280e701ae 0x117c06880631036 0x17c00b804100ba) (w 0xe1202ec00100fa 0x1e46ea866317ee 0x17e1fb86e716fa 0x43ec83d70f7d))) (q (q (w 0x195c41d831100c7 0x174405833d023a 0xc2c04d82a080e3 0x117c2d585f303a6) (w 0xb6441d871b0cae 0x5c4058071067a 0x1dec3fc401780ba 0x202c1fb86e71076)) (q (w 0x5e40e805d002e 0x206a02ec03d09c9 0x1c63d187bb074e 0xbca03ec5d11079) (w 0x2a64068873d010a 0x1cc420c86770176 0x31c43440818242 0x24e36a8860811b)))))) (q (q (q (q (q (w 0x4ac03d8339017d 0x59c357824d0bc6 0x173a053c3f70dce 0x73c06d40b192ee) (w 0x9f4559824e818b 0x317c238840481a7 0x35600082590c0a 0x364409380c505cd)) (q (w 0xf0453140c58532 0x38c06e8ae081b7 0x1ec1d440e581ce 0x48433980bb05ce) (w 0x68c03d876081d7 0x19b40ed40438086 0x18742f580490422 0x3ce06e80e302d2))) (q (q (w 0x1b4c0b7804302e5 0x1e1c41740438d36 0x407384c302b2 0x1f6207bc00b0ff2) (w 0xabc22f811d0d0a 0x1fa07bc80b01ee 0x25a203fc4c301ce 0xfec11f40fd852a)) (q (w 0x407840ff8002 0x20ec4c88c5281e3 0x4313410b9066 0x3f607e8ccc821b) (w 0x4462948e3505dd 0x138a08fc0010895 0x422441258002 0x4d6000897c825f)))) (q (q (q (w 0x289a09bc00113b1 0x405941538002 0x57e0008a3a8167 0x2fc20b7c00116ed) (w 0x467241778002 0x6460008c8c8317 0x15620cdc00114c9 0x473541a98002)) (q (w 0x6f60008e2e836b 0x18220e1c0010485 0x424c41c98002 0x766000863283a7) (w 0xf5a0edc0010c15 0x421a41f58002 0x7f6000848483f7 0xea015c0010055))) (q (q (w 0x433f403b8002 0x82600083e2840b 0x492000c00106ad 0x169c3f7412588ea) (w 0x80e10187ee8423 0x82a0ddc1bb0fdd 0x8b4144420b845a 0x80610087ee8443)) (q (w 0x1fba112c2450fdd 0xbc3f742278482 0x8fe5e987ee805f 0x1fba120cc910fdd) (w 0x323c3f7424398e6 0x9261168440848b 0x1fba0bec17d0fdd 0xfbc3f7424b9a4e))))) (q (q (q (q (w 0x9661168a32849f 0x1fba0f3c1e70fdd 0x115c3f742618786 0x8b6116829684c7) (w 0x1fba0d5c1ab0fdd 0x181c3f742658a32 0x5e07b801684cf 0x3702135c0f71039)) (q (w 0x68c17380e101d2 0x1202139c31704db 0x20442f588a7008a 0xce41368e3084f3) (w 0xd416482790532 0x1b9c12e85e302ce 0xff436986bf07ee 0xee2136c1210ebe))) (q (q (w 0x18c4123851d029a 0xb2412e83f70ea2 0x534136882e829b 0x29e42f18167006a) (w 0xfdc37386310c2a 0x120a0a6c83704d6 0x15240a681150b16 0x38b208ac01700b6)) (q (w 0x2e440b686f9001e 0x59c17b8278829b 0x2054147825d0bc6 0xfdc37380f71012) (w 0x132123c3fd0d7e 0xddc1ee8501137e 0xb9c068811f025e 0x48439883fd0da6)))) (q (q (q (w 0x68c417811f88d2 0x218413687cf04f3 0x1b9c30a879714f2 0x6f2144c29907ee) (w 0x31c41e417f82fe 0x9ac08a85491016 0x9ac1448836818f 0x5c0638247022a)) (q (w 0x17441740c78a92 0x20ba02ec0e700fe 0x344073807f04ee 0x6f406a80ba837b) (w 0x20740f1822c81ab 0x130c02e818502f6 0x1b9c07b80d51e72 0x16c1fe869b07ee))) (q (w 0x1760638017022a 0x229c16482fd04e5 0x1b4c35f85c90c72 0x36c77140c787fa) (w 0xe402e40d588de 0xbfc21b85b280bb 0x36e1fb86e70f9e 0x2ec0cb00b9))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990912328974418034),(1,747788327911460495553596801038),(5,1581239),(8,517972787932028935),(9,1950094376000937998),(11,2031802),(12,136901748514982),(13,8855301948774091194415),(15,102816619323506),(16,1414163272303001611),(17,129208120197234),(18,35738087776285),(19,119305132638264),(20,1139547609553887346),(21,66499000275189672045895722),(22,16980467943),(23,16040878126),(24,1974503),(25,9335174029558597247157),(26,62126769504303),(27,1071984815761375278),(28,1974507),(29,534855084482477764892679110800),(30,121510666362994),(31,16174817326),(32,136354945564858),(33,130870426294835065087451158),(37,58830448975883),(38,63779392602162),(39,139100771770541),(40,2454461274771610029127131088437254),(41,118208036462607),(42,626455695180450689506892840987),(43,12550856818),(44,1103501769634365555),(45,1925166),(46,15772106807),(47,37783396267782814931476486),(48,139104395567159),(49,229400),(50,5903665253400680947805),(51,1974318),(52,6287799533827022899667315317899304),(53,157242377297946),(54,623991300118711864744724520982),(56,837737704304345104),(57,9335169526511544115314),(58,157244525314074),(62,136903962624114),(63,14563074071),(64,3711978096931407598737718757146634),(66,891425033308082321392344514600),(67,842266599142613106),(68,12953395345),(69,62126769504273),(70,623992506203507668607664840750),(71,307043890308155370335036063782),(72,626467179828154065944127692826),(73,76170812597398444479758378),(74,981890284365807643),(75,1139537156407230480),(82,747788327763868571996120236046),(83,34760786760002145347887151),(84,1139539913039601778),(85,105563585749051),(86,1237018),(87,14698094737),(88,13651730146204790308914),(89,8043753311868605218931),(90,126450682527768),(92,950359589014364275),(93,180238),(94,106114953084974),(95,160950038792278780000107315206),(96,9335043393282626437235),(97,9298276037809067155484),(98,51509917566327511716527197915302674438),(99,31133049881311941774147631),(100,14362787854),(101,1925351),(102,1072090531616993042837090254854),(105,1121523315506864242),(106,1121528812057862258),(109,9297843628467057811511),(112,11437373171306787553299),(114,324298209524637706),(117,284758549830665695489943715862),(119,35737349513230),(120,1040450275608043655),(121,32040334510305875408936983),(123,1581242),(124,1035947775559917768),(125,4612194984013112729647),(126,4036922185888840249218562394648995687376961574),(127,986407080079597715),(128,52178486666293327997505573863945519126),(130,12952395791),(131,842273746773524594),(132,960732746783178471124440047654),(133,111834936590385507417808946),(134,9187577553474769576146),(135,594280738806770214743078084667),(136,76473745587089785239273586),(141,224852074258438),(143,616559124972145320358714949670),(144,420),(145,66524816007216),(146,16711418009),(148,6107086867),(151,118761685926038),(152,1824007880823758854),(153,1612345298024603689),(154,7933045819780329840787),(155,120410617782426),(157,70730646814484620961644594),(161,74055340563570306096980055),(163,968391028141899890),(164,13356005718149585920045),(165,1116998272918495280),(166,6288255113594316382072922507149352),(168,8634112156672665083962),(169,118761685926023),(171,37783359595007339110342715),(172,106113677058071),(173,8634112154473641828406),(174,102815948431406),(175,15906570445),(176,91277847448039477437923375),(177,562985691509088281),(178,71939720181063231223414830),(179,1441214007528054825),(181,128108541304966),(182,11437499287489785290790),(183,130306826453197),(184,19193348110),(185,19193315342),(186,16979828881),(187,14497153181),(188,15053083657681976754216),(190,842265499630714926),(191,16711393425),(193,12953264273),(197,1049465171511795922),(198,111234457600773039487164461),(199,222104838832168),(200,1053962723422060682),(205,1058466323049701515),(206,31131758528153741401669642),(207,13208413748962376736809),(211,12214525978),(212,9298262513267900473459),(213,8892366574258851520558),(214,411078048215947592297046454630857218318378),(215,100616656707630),(216,7464233779847732975262144062267449),(217,34457595885251622315941935),(218,14765203601),(220,1824115085355114518),(221,100616522227758),(223,113652235457531251960594505),(224,9335137998015013806219),(225,1067473522573025395),(226,391843957598109710),(227,72544293987523164351414387),(228,69521278376613707965841523),(232,891425031574052344718489616454),(233,1053963273782313099),(236,70730241085215083955568755),(237,8855486620552029077654),(239,8855491060922825105507),(240,136352328237113),(241,1135012671697158205),(243,71031291678273249297186862),(246,1892464),(249,17531121683048928624328710),(250,1286297),(252,10994750418568285085706),(253,76171477238713925323776114),(254,132507124498592),(256,102815813951534),(257,129205167022126),(258,119860928594035),(260,1139531115805499549),(261,1053936882281431087),(262,14765711513),(264,16040943662),(271,9664061462),(272,7084346956007787855919),(274,131403116503086),(275,131403519189038),(276,792727004046802990),(277,238),(283,132503030603822),(287,102814673100846),(288,8670987648018592907310),(289,824256598612434990),(290,968374537145081902),(292,9187564043226314096687),(293,16174997550),(294,62126769430542),(295,7932924208294592069678),(298,16980304032),(300,1053945129088679983),(303,492749472769627473792103522737424108576808),(304,9298240006267967332398),(305,1139513521672708142),(306,842257801707143214),(307,837770147347193902),(309,1523776),(310,313090684633481316903372031697453972906031),(311,1040453024656056434),(312,869293696007659535),(314,16980582560),(315,986407080079573106),(316,616540385219934691463203799087),(317,1139547611097399479),(318,120410953375858),(319,3154296849),(320,102816485367922),(321,3357559653233391280150),(322,11585037196439035723821),(323,995415378645115026),(324,343046002743089533972910849754649573384239),(325,139104932995288),(327,8855301948767514066991),(329,2515315931222800982376299270463528),(339,1892398),(340,1802456),(345,102816619585650),(347,102816350888050),(349,139102919475354),(350,819754100241612915),(355,1135039051855257647),(358,842271545871089778),(360,8486322008206566809616),(363,3506368),(365,15705333875),(372,7083842490719061532686),(373,16980476123),(374,990912328974811250),(375,1139547610090717298),(380,124258908258418),(385,175926222979120),(390,35737282355225),(397,792357796619918106011788296298),(403,8338910223695779127410),(405,11437499269896189689875),(415,139104933027954),(417,8633940996796946661425),(418,1693419988130267224),(421,238048629874705),(424,65893541556454353273544768),(426,37478951172067865624117276),(430,175926223011896),(432,120410819158130),(436,8338914727844826472562),(438,58830449360938),(445,1121499123834781831),(446,517972787999858726),(447,138555109056627),(453,118211661160562),(459,905332936777318548),(461,1085496717980836020),(465,4362461201),(467,16979796113),(471,111834272426527470155358258),(478,1711436585663037500),(488,15436898419),(490,139104932995293),(492,9298276030116244635762),(495,30790016974870),(496,16980287602),(498,4612231017211802509372),(500,4126125166683064173642484422395012804478689324),(507,413),(510,432),(512,157233317068817),(515,416),(516,139102986526891),(519,921139219441970303187357696050),(523,10183021592041931055122),(524,428),(525,544999332492271641),(528,131954280636463),(530,1121499123834855559),(533,292764215570391063),(543,106113676992527),(545,424),(547,124259646742642),(552,2072814),(559,213014),(571,1499200),(577,139104932954226),(579,9003029041347177382002),(580,136903829151858),(582,121509659238538),(584,16175194158),(587,100609340956698),(602,139102718189682),(605,563016481593196636),(609,10200997911),(611,1441214007528095791),(618,1139547610426310770),(629,563012080190840849),(630,114857140314784724117102651),(633,1017933926738862194),(641,16711868576),(643,4612167936026800963631),(645,1121520564580032626),(646,216198623187353614),(647,517972787932479526),(648,1085496717511073962),(649,1116998272919207993),(650,9150449851753615007760),(651,648544737774845974),(653,7464223873909382567510261274902572),(659,63779392733266),(660,1139547610090455154),(662,986407080079450226),(664,1121515067961409708),(665,1099002568590942322),(667,1139547061341233267),(672,136904634458312),(673,16712007884),(678,102816619511922),(691,1139547061005746291),(692,76473708756678420748140659),(693,1117024661869609007),(703,33853944816841031007174696),(704,139104932921458),(708,13356577748428912345130),(715,175926223011888),(717,5111781311226268831380319266767016),(728,3408064),(732,481918149437308975),(735,981884784526180375),(739,777497074875311477968066723887),(740,4362567728),(744,139104932823154),(747,1139534962821079154),(748,11142342363015744405542),(749,8338910223695174844530),(750,76171514195260711783161971),(752,26391433527334),(753,62126769537071),(754,1441187618644942865),(757,463901001410535438),(760,1139547611097555148),(762,842273197957398643),(768,1139543209829310579),(770,12483526678),(774,102816619225202),(776,9866182799),(781,124255217016946),(782,463901001343385614),(785,963886882651332723),(794,1139543212647940268),(795,76473192153257771737383027),(796,4362534960),(797,76473745587107379573063794),(798,1103481976277581939),(801,6107144206),(807,102816619380850),(811,4362567736),(812,132504104607790),(814,563013732679901276),(816,14020088509751939129436),(817,213856219643910),(818,1017931725836279922),(819,218254266155014),(821,34456525915544702910005266),(822,222652312666118),(823,224851335921670),(825,3449143),(826,102816485163122),(827,3514655),(828,3547451),(829,986406526162886770),(832,216057524879400),(837,517973337956999210),(840,1053968764360294442),(843,1139547611030405301),(844,7261682063565781206096727329161263),(845,3547423),(847,220455571390504),(848,7261682063566002567025611843829807),(849,2957639),(851,990463861641951598581708652594),(852,3186987),(855,4243233054552609906714),(861,343),(863,3547439),(864,139104932790485),(865,3186995),(867,136901345615986),(868,3383607),(871,126451555590243),(873,3547447),(875,16979828889),(878,563016481593065532),(879,819734301381148719),(881,105561236906039),(887,3547457),(888,3318099),(889,28110587807869520008265734),(890,487304290122605574295806762269036482232358),(892,157236001693722),(902,12766281925974237085811),(906,3514711),(909,68723839295536),(911,3514715),(920,3449191),(928,3416427),(929,157233853972505),(930,3481963),(935,623996742093050394455605608648),(937,13651153631026661179442),(938,1135026965347573807),(939,3481969),(943,3449203),(946,12215058455),(962,1540331134025130066),(971,563012080190840879),(972,819740904289173527),(992,117659959230487),(1058,118210050842771),(1059,132504104468526),(1081,307042983687456023622700843014),(1087,8486340029205837258813),(1094,13872496542763753201752),(1097,544997681681326127),(1100,3481959),(1107,11142297321521979711530),(1112,1441214007528063023),(1121,11437526296992653131814),(1135,9335137999664885547210),(1140,102814874558598),(1141,211692274780913678),(1142,16980353224),(1143,16980336800),(1144,3481903),(1152,3416445),(1156,1949911),(1157,1288149352678916118),(1159,842267148361449518),(1166,3416411),(1174,1581209),(1181,1035930179346415643),(1184,102816619372691),(1190,8486484158686758821927),(1195,1918659564040838266886),(1196,32340684347767820887670790),(1197,138548934615101),(1204,13208332681418425950255),(1206,1071985919098314891),(1208,11806461178466844139537),(1215,139102986346675),(1218,136905372786861),(1224,138546586230899),(1230,16711909591),(1240,16711885004),(1243,14832853192),(1245,8634112159971199967296),(1249,1914056233065988110),(1258,819734300642893839),(1261,157236001456153),(1270,157233317101585),(1272,9150638968851158327395),(1276,12765664863547799822362),(1278,16980517069),(1304,16712106199),(1314,136904701575337),(1316,1396163716999209010),(1323,1080992019110232231),(1340,11806425149669825175577),(1346,132504104632497),(1350,36573289955642605348159528),(1351,1288079527045947421),(1369,136903896260813),(1382,1666430276203339874),(1387,1558314196654506013),(1440,1139544862318362829),(1450,139103993299117),(1459,139104932995265),(1470,1441220608355999797),(1480,157236001693710),(1489,17531416866987303042629638),(1506,1581105),(1514,118210788794518),(1515,1085496717980688557),(1525,1747432393037717551),(1531,1819489987075645487),(1545,12550750355),(1564,164380478373928),(1567,11437499272096421175334),(1583,9664061455),(1598,995415378779332754),(1602,1080995317913796655),(1615,1139544862251368620),(1617,1135028616763613340),(1628,111225640025577860217970735),(1633,1053963273782313164),(1635,139104932954293),(1638,13355929156955920621615),(1658,136903694819527),(1663,121510733488343),(1665,13208386729564038815782),(1671,11142698173774585741350),(1684,120960977551514),(1690,139104396075184),(1696,1581201),(1698,842273747646120104),(1727,118209782366355),(1730,1139547611097522381),(1736,11437499272096421175318),(1741,126456051392551),(1743,119857236893723),(1753,9150620988537844391975),(1759,1396163716999208998),(1760,6125438744705404038538038238920710),(1768,118207768879242),(1770,222654258888719),(1771,1080969473349263407),(1782,127005875183751),(1791,213858971246598),(1799,1396207697397170198),(1800,213858702778378),(1803,120960775856281),(1804,120960977617050),(1809,891425031574052344718489354278),(1812,767614100285683728870908674075),(1813,16624648692778191305195530),(1816,61479310120983581885907971940762877992),(1819,1918673077040220094479),(1828,1139547611030438069),(1834,1010267275345448851108805279782),(1843,12282282007),(1854,19646963250823611354791942),(1856,1071953479478657070),(1859,1121516718168629403),(1862,136903694819497),(1866,106114953125934),(1872,100059920670745),(1879,1080983767806246939),(1896,6287707926264115781526423093952522),(1898,119857237680263),(1914,139104060399773),(1921,108203104088588605979025455),(1926,1139544862251368629),(1928,16174817425),(1931,8855491099955487432747),(1942,1288131758479573079),(1944,138554573144173),(1956,14631256091),(1976,1288079524361379857),(1983,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573743 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xce419b81cd00d1 0x1b4c32b8639187e 0x1be2034c29907fa 0x3dc41289bb00aa) (w 0x15602e83fd0d36 0x2fc2748149081d 0x4ac06282f70ece 0x2e4437c8a491bfe)) (q (w 0xff4369869b01ce 0x1d7c14c84070e82 0x5ec3e240bf8242 0x1a4048893b05fe) (w 0x26ec16c883509d2 0x216a034c05d01ee 0x129c058806903be 0x174090875f11de))) (q (q (w 0x1efa034c80b0532 0x2fa048c0db02c6 0x20bc5c8816d001e 0x59c0488475021a) (w 0x1b4c34d83f70dce 0x179c2e983dd07fa 0x207404686cf0b9e 0x185414c81210ebe)) (q (w 0x17407b8017106e 0x1722034c0691016 0x1184086408d84d2 0x1d7c14c83ae8123) (w 0x179c00b80910242 0x1b3c2e985cf07ba 0x4843af8299106a 0x1a602e80691016)))) (q (q (q (w 0x256434f829b0d4d 0xc2ec82130022 0x147c29084c705ee 0x202440a828f0346) (w 0x20440a886991026 0xfdc37382d901ee 0x1d7c39883fd0d7e 0xe034805d0242)) (q (w 0x1a840b085af1999 0x208c41388251376 0x9b413c409185b2 0xa6443188590f8e) (w 0x1d0403480030122 0x1afc0908731080e 0x185407b805d07fa 0x218c4498a7910ce))) (q (q (w 0xc04883f70dce 0x1cc4203874100d2 0x1741fe86bf0242 0xd6461f40b181ee) (w 0xa642dc81a302c2 0x4c477a894c817f 0x146c0c781a10ade 0x97401a81670bb2)) (q (w 0x2fc42d810f10fe 0x1abc2dc83370672 0xa6404880b103de 0x1b9c16c80f70006) (w 0x1b4c35f83f70ea2 0x1d04090873107fa 0x18c4034805d080e 0x3dc04888088007))))) (q (q (q (q (w 0x48439883fd0d7e 0x1a402e84070e82 0x218c144831a8123 0xfdc37382d901ee) (w 0xc048806900ba 0x2fc04940b19016 0x202c058829903de 0x1b4c03480910006)) (q (w 0x312001c3fd0d7e 0x2e4437c812b001e 0x102007c16d01ce 0xa9c001404181ee) (w 0x191c2f3802a80d3 0x171c41687d70966 0x3ec0f786af023a 0x202441388250532))) (q (q (w 0x1a41fe867901ee 0x29c434402b80ba 0x141c43140918f2e 0x24614c809110de) (w 0x20541a58a7900e1 0x1a41fb86e707fa 0x29c71840718056 0x22c42f182f70672)) (q (w 0x18541fb86e702ce 0x4843af82990c62 0xcdc19c8e2a8127 0x16e4714812b024e) (w 0x24c4318f170d5e 0x13dc31880710532 0xac00180410da6 0x1a402e83fd0d7e)))) (q (q (q (w 0xc048880a8007 0xe02e80690056 0xae2b8834d0a35 0x17416c8e490221) (w 0xbc11540418006 0x146a034c0170082 0xfdc17b834d0ea2 0x224c12e80350bc6)) (q (w 0x1f840ab87e280e3 0x940fa80918fd2 0x1854135880b0006 0x24e02e8069002e) (w 0x58c3e381570f91 0x185404980a781b6 0x202c1358069002e 0xaa2034c05d0006))) (q (q (w 0x14142c04093807a 0xc228804109e2 0x20b2020c01700ba 0x2c6413882501f6) (w 0x9404881f5014d 0xc07b80410162 0x185402e80691016 0x9440b24003802e)) (q (w 0xa441aa40418332 0x246033800280d3 0xb8410c825700d1 0xff436986570c72) (w 0x7a412988a680d3 0x1a41a386f4814f 0x5441f486570c72 0x185431880030b5a)))))) (q (q (q (q (q (w 0x4843af87310346 0x5c1fe86bf014e 0x204c07b88091022 0xa141f4406980ba) (w 0x30fc02086388163 0xff4369806100ba 0x2c2020c0030922 0xff433c84e904be)) (q (w 0xa6420387410e62 0x2c617e81210ebe 0x26ec0f781a301f9 0x1d0439888251046) (w 0x82062c121080e 0x384063866306b2 0x42408f882f01d2 0x68c05f82e70f8e))) (q (q (w 0xff433c86d30d7e 0x242010c2ff0532 0x1fc097406980d2 0x1542e9882f07ba) (w 0x1d7c02e80f71376 0x364406882990242 0x10403483fd0da6 0x5d443f404180d2)) (q (w 0x17940d186570f56 0x3dc61f8041018a 0xfdc373863100ba 0x10603483fd0da6) (w 0x7ac345821d0641 0x103c09987690d3e 0x4ec41189bb0596 0x1cc41fe8679104a)))) (q (q (q (w 0xa2a02ac1210ebe 0x4042e4407f88c2 0x3c0a680b10672 0x19e4369869b01ce) (w 0x20bc17e82f707fa 0x15400185ad00fe 0x185403482990082 0x3dc02e8631002e)) (q (w 0x2d419d85b8801f 0xbfc007802110b2 0x1a414c804100aa 0x1854318805d01ee) (w 0x25fc088400f802e 0x13c400783d50a52 0x5c001805d05b2 0x14bc6c28542801f))) (q (q (w 0xe00b8003001e 0x3e4ce849b09d9 0x8606d81f50fd1 0x202c0b1802500c5) (w 0x9ac00180250042 0x8dc0fe40039016 0x4cc14940218922 0x21a41a1871a804b)) (q (w 0x1afc19b81ac8083 0x9741fe85e3006a 0xae164802a80ab 0x1fe202ecc7d0ba1) (w 0x76c31740638006 0x181203fc46100d3 0x1fc068899d0952 0x1fe00b806304ce))))) (q (q (q (q (w 0x18c230826700d1 0x62c3174069802e 0x1a407a8461040a 0x1a603f801700c6) (w 0x1fe0bf80af1e59 0x1722048c3fd0d36 0x9a404584e9004a 0x22643d3883509d6)) (q (w 0x202c04880258886 0x1a4417861504d6 0x22e419801700b6 0x276c24d81b50f79) (w 0x24607b809506a2 0x78c19d83a70f6d 0x242c6cf80d9092e 0xff434d80f702fe))) (q (q (w 0x1a6c41780630122 0x22c00b806907fa 0x185402d802480d3 0x3dc4058069103a) (w 0x9641b8833002e 0x3dc3d380ab0119 0x2acc0c5854280d3 0x20ba045c46104fa)) (q (w 0x1fe1fe869b00fe 0x20d40ab84a900f9 0x1fc405861500d2 0x5c02d808b04d6) (w 0x1222034c837004a 0x125a03ec069004a 0x3dc7a4817f0156 0x2361f0863a80ff)))) (q (q (q (w 0x5c031807f1015 0x55c41e407f80d2 0x23403f880b0082 0x1a407b807d04d6) (w 0x5c02d84f10c2a 0x202a012c837004a 0x375c62f826b05d2 0x5c01280f702fe)) (q (w 0x202c05585e28083 0x3dc020801b04d6 0x9d40f1401b804a 0x960bf80f70bc6) (w 0x1eda020c2a70035 0x317c0bf8025030a 0x23c418681cf0476 0x9601a825d0886))) (q (q (w 0x947188483058d 0x7bc18b851b0ade 0x15419b833b0672 0x202c2f180350e36) (w 0x13dc001826b04ba 0x110c3ab86150036 0x10400b81210ebe 0x6140924003906e)) (q (w 0x9603380028037 0x96c3d380af0ea9 0x9ac14581e30b92 0x5c01281f508ea) (w 0x20f2020c0f70006 0xc405827b001e 0x18c1fb877f08c2 0x1e9a001c01704d6))))))) (q (q (q (q (q (q (w 0x9ac79683a302fe 0x5c07b82d70cee 0x1040128003105e 0x327a007c3150007) (w 0x13a42c440178c7a 0x9641984430e8a 0x1560f28041906a 0xce00180330179)) (q (w 0xa031c3310005 0xaac0014069854a 0x1fe140800280fb 0xa048c1ff0005) (w 0x80c0014095840e 0x2c616680028157 0xa05ac1410005 0x4f400140bf827e))) (q (q (w 0x31e1948002818b 0xa06cc1390005 0xccc00140db865a 0x3a6197800281c3) (w 0xa7a07ac00f03ed 0xacc00140f7801e 0x3f60ae800281f7 0xa080c2010005)) (q (w 0xac40014109856e 0x43e4a08002821b 0xa083c1070005 0x304c0014087810e) (w 0x45628580028223 0x7ca08ec23f0005 0x904001411f801e 0x49e6a28002824b)))) (q (q (q (w 0xa095c19b0005 0x211400141318a9a 0x4f630680028273 0xa09fc8e90005) (w 0x188c001414182fa 0x5362fa80028293 0xa0a8c2590005 0x71c00141578c9e)) (q (w 0x15e02b800282bb 0x19aa00cc0190005 0x2f5c0014161801e 0x13e027800282c7) (w 0xa0b2c6650005 0x79c001416d8cea 0x5f60078ba282eb 0xa0c5c2610005))) (q (q (w 0x98c001419b864e 0x6b648780028343 0xa0dac00f03f1 0x99400141ab8356) (w 0x71e2128002837b 0xa0e6cf7f0005 0x82400141cf86f6 0x33600780cc83b7)) (q (w 0xa0d9c00f0365 0x7c00141c18382 0x7e00780f28007 0x1022007c00f0085) (w 0x174a021c1db0966 0x37404d809d02b6 0x56e19f8c9e81e7 0x9f41b481fb0011))))) (q (q (q (q (w 0x184c22381d283b7 0x13cc299827d03b6 0x76e0d3882e83a7 0x6bc00c41df822e) (w 0x79e2ee801883c7 0x7ae24886590b35 0x7be12881231075 0x15a20f9c9f110bd)) (q (w 0x62c012407d80fa 0xf440c5883507a2 0x25b4092402583ca 0x474092418b8422) (w 0xa402e41258316 0xa629482ef0212 0x74202ec4690f7d 0x42670880e50e6e))) (q (q (w 0x1cf2092c3d10249 0x73c0d6411b8236 0x3f40ad418b81fa 0xfec0c8415b80ce) (w 0x47403180ab035a 0x18dc0af8648839f 0x19c02041d1894e 0x1c543c2844f03a2)) (q (w 0x64420c83dd07ea 0x4740f280ab035a 0x64603181cf105e 0x73e25384091a51) (w 0x7640e7824b0081 0x1403181e50156 0x386208ec11d0322 0x5d20c8c4a306c2)))) (q (q (q (w 0x54c1ec84f10256 0x9f400082bb19fe 0x1b8c52441538322 0x20bc1fe86d30ff2) (w 0xa341b181759076 0x54c115822701d2 0x3a20a9c063023a 0x4940d6806700fa)) (q (w 0x5c074407d81fa 0x49403e800500ce 0x16fa00bc0fd02a6 0x106433b81730c86) (w 0x49400b805480fb 0x20c01b419182a6 0x19640f581890b86 0x3a0201bc491108e))) (q (q (w 0x12442e1859b03ba 0x144c013815e8107 0x170401081850e9e 0x147429e883b0c22) (w 0x12442e1859b0106 0x9440f083028043 0x64401b881d0042 0x5c08080fd035a)) (q (w 0x54c09283f70dce 0x9e09280548043 0x19dc0b9807d0f31 0x604041806f0832) (w 0xde4238659030e 0x3a202ac14b1039 0x9442cd8193057a 0x9c248803700aa)))))) (q (q (q (q (q (w 0x3f400b8021000a 0x5e0318153024a 0x3f400b816d0179 0x176c14681748043) (w 0xde14680e8804f 0x83428984c307bd 0xf4074828d0ff2 0x1560a980170042)) (q (w 0x1405584f1004d 0x8400b81bd00aa 0x7ca002c06302a6 0x118c2e687bf0836) (w 0x57c1ee844f0ff2 0x179c0ae81c302de 0x1d7c2538c9f0c92 0x207200bc0410242))) (q (q (w 0x20c32c87f903de 0x106433b817100de 0x79403380168043 0x162013c0ab01fa) (w 0x64c01d4055816e 0x15a41d382d500aa 0x20bc0208463193e 0x34420c867700d6)) (q (w 0x45c22f87f90986 0x20740f785c28077 0x2dc09a815902d6 0x3b540a289fd04aa) (w 0xec0fa84910042 0x117c41787f90986 0x106433b802700d6 0x79405580fd0202)))) (q (q (q (w 0x36a013c005022e 0x9c05f84a70182 0xf94401403b800a 0x1564028801100e) (w 0x5540a78743082d 0x1a0c109821500aa 0x5c0228663023e 0x340a681950582)) (q (w 0x45c0b8845f01e6 0x106433b83f70d12 0x9c02d81210ebe 0x14062803b0186) (w 0x5c0d58020802f 0x1408b805b0076 0x444102812e802f 0x20bc06884c308c6))) (q (q (w 0x45c03587f908be 0x106433b8027000a 0xf2c6614017802e 0x74c253864905da) (w 0x16c27881df04fa 0x44a010c005002e 0x118c5ea817b003a 0x1fe422f80d10986)) (q (w 0x45c0b28145035a 0x13c400b81db0202 0x16c00281170042 0x33c1cb8386803b) (w 0x36c03f8e171daa 0x130c2318bd5028e 0x45c22f80d10ff2 0x8401e801d000a))))) (q (q (q (q (w 0x5c02d84f102ca 0x16002811703b6 0x10200bcb670065 0x79407e8017007e) (w 0x5e031805b000a 0x760b680fd0179 0x1bc3fc8e0f0451 0x130c1fe86d30176)) (q (w 0x3841468e950ff2 0x5c0b6892d003a 0x45c28181da802f 0x117a00ec017000a) (w 0x45c00e81870eca 0x11842964017802e 0x45c24481da803b 0x11843c2882e8043))) (q (q (w 0x3a1c0974027889e 0x76c22f846101a2 0xce08e8005022e 0x1b040598cf50a81) (w 0x50c64f403b88c2 0x1401d882f01d2 0xee0d0803300b6 0xdc431783990165)) (q (w 0x18a01ec4610a82 0xec020803f83ca 0xf40ed403b80b6 0xcc002803b022e) (w 0x3f4298403380ce 0x45415489b700c6 0x14019822b005e 0xf7435d80268077)))) (q (q (q (w 0x1401d89b1026e 0x2c400e81da8077 0x45c154848b05f2 0xec05a822b005e) (w 0x76a00ec0050066 0xec08b801d08c2 0x21c143401d800a 0x56c17783e10ba2)) (q (w 0xee115802f0422 0x3abc3f486610fc1 0x5dc746814080ab 0x111c24385e700aa) (w 0x20c454782a90936 0x106448086770ff2 0x122441781db0b62 0x8440178067002e))) (q (q (w 0xcc00e803b0456 0xbfc3e3403b800a 0xa3423d82e30cba 0xbe40ed87f91062) (w 0x9c1ee8837107a 0x179c40e87150da6 0x121c3e0841907fa 0x11842358475011a)) (q (w 0x9c010803a804f 0x8ac108802f003a 0x1400b803300ce 0x13a41f38526800b) (w 0x5e4198831106a 0x3ea00ec24308f1 0x1407480690ad2 0x55c01280fd00b6)))))))) (q (q (q (q (q (q (q (w 0x102010c063000a 0x62c0cb80030d2e 0x78c02d81e501fa 0x840318003800a) (w 0x740af402180ce 0x1664122836f06e6 0x1405f82eb035a 0x8406380fd00b6)) (q (w 0x9146bf8008803b 0x126c4fc882e804f 0x1a42017c4190e3e 0x3422f40338ade) (w 0x3620c867702e2 0x20c4019802f0c91 0x4040f28117004e 0x8402d8005018e))) (q (q (w 0x8941274027803a 0x74013819b0456 0x40402d84f1000a 0x760128021018e) (w 0x7409e861b0011 0x40402d84f1000a 0x15a200ec0670042 0x16c00e80db00d2)) (q (w 0x41a012c005009e 0x6bc0cb4027815a 0x13c01285d7004e 0x14010811709e2) (w 0x7406d402580b6 0x6ec733845e804f 0x3640e4870c805f 0x34401781cd016a)))) (q (q (q (w 0x106438f811708be 0x940138021021a 0x740028131000a 0x36c001801d80ce) (w 0x8605a80088007 0x78c093804f03cd 0xc002801d01f6 0x712001c2a700ce)) (q (w 0x317c05240058602 0x65c044844311e2 0x32140f280030122 0x760a680030456) (w 0x15a2012c56b0005 0x1762013c5670446 0x7c0b8402f9b36 0x7440e401f8176))) (q (q (w 0xfc0178002803b 0x7600e844311e2 0xce10b8c390369 0xba00ec01d106d) (w 0xb82017c44311e2 0x82a01dc29105ee 0x2a1415e8d35000e 0x1e03180e90c02)) (q (w 0x741e881630c69 0xa442f6813a8083 0x3ac07980e312b2 0x68c292850f011e) (w 0x20ac3fb88250d42 0x1d7c22188991046 0x35c04b40558242 0x25c409182330176))))) (q (q (q (q (w 0xfdc3738db30346 0xa6c6ea40598006 0x16e4338bf71186 0x16c033c08f0a1d) (w 0x110c478861d114e 0x16e09086730076 0x3cc071825712b1 0x19dc05d85eb003e)) (q (w 0x19cc01d875f0832 0x7cc1f4406b8242 0x18e42e481230426 0x16b402d806b0462) (w 0x4843af84431132 0x25646ea823c80b7 0xb9414d8bf701c6 0xc0446181230396))) (q (q (w 0x16c42f8859032e 0x18c403080590076 0x484339844311e2 0x15bc2b340598006) (w 0x8bc009406f8d16 0x1643fc407d846a 0x1c318804100aa 0x17c2020c003003a)) (q (w 0x384439b40598736 0x72c07581f11c46 0x1844b48197011e 0x1fdc41289bb0346) (w 0x226431885ad1046 0x19c41a40618886 0x29c1f4407f8346 0x8c441a863909d2)))) (q (q (q (w 0x16b40d1807f00d6 0x110c44c88f10c2a 0x18c441981210ebe 0x6941df887280d7) (w 0x23c411e868b06da 0x1ac3fc407f8886 0x10430a805900c2 0x741e88003000e)) (q (w 0x10601c801c800f 0x7e20c8677003d 0x78401d8ed10245 0x1e40908673103a) (w 0xa4417d82e080b3 0x19b40cf818e80c3 0x38c0f881e909d2 0x2ec30e801f01e6))) (q (q (w 0x1843af84431132 0x1ae09086730346 0x1a2c2f0821b1c6d 0x13a414d819f12b2) (w 0x1ac03d88350216 0x19cc221889900c2 0xc0d181210ebe 0x7c43378e5480c3)) (q (w 0x187407980e303aa 0x4843af80bb0bd6 0x110c44c81a309fe 0x20cc030883a80d7) (w 0x15e4023895680c3 0x1874345836d0022 0xef41e386f28023 0x28c0be82c50dba)))))) (q (q (q (q (q (w 0x69400a850e808f 0x2ec0b8804b008e 0x173c3bf84190cee 0x22640df81210ebe) (w 0x11e1fb87710886 0x1c02080610ff1 0x39c01b82e68083 0x19cc0d18909105e)) (q (w 0x75c6df40378242 0x13fc711839106f2 0xda041c1a312d2 0x7441980030b3e) (w 0x7c274806a806f 0x4cc4ac8010803f 0xb94173809f0586 0x143c1c8810908be))) (q (q (w 0x20d441e84e91e06 0x68c00f807b00f2 0x110c44c86150b5a 0x20cc00181210ce6) (w 0x740208007006e 0x7543378178800f 0xdf411d80150722 0x1c3fc40118a1e)) (q (w 0xd9421f8238800f 0x18c0f2836304a2 0x76001844311e2 0x79441b802f1039) (w 0x7600e800300c6 0x6540a882d31e19 0x1061c880e4806f 0x110a035c1a30bc1)))) (q (q (q (w 0xe400e40879386 0x23606e832a8113 0x3c4410985971049 0x20c27487ad01ea) (w 0x19bc35887010e7a 0x23403d80770cce 0x11430a81a30b5a 0xfdc373806b0bd6)) (q (w 0x48433984431132 0x22403080031066 0x39f440e4045803a 0x23400f807b00f2) (w 0x48433985ad0582 0x11412883630346 0x7400380610c2a 0x11600188330112))) (q (q (w 0x1aa02ac05b00a9 0x8c4348403f807e 0x1854663801f0ade 0xd8c02a85ad0006) (w 0x114318803f04a2 0x7400388330346 0x1e3fc80030112 0x106433b810502e1)) (q (w 0x760018007022e 0xbc0b383490065 0x208c42d85e300e2 0xfdc373854910c2) (w 0x9740b38dc0803f 0x207441b803b098e 0x37403c801f0346 0x45c22f800d02e2))))) (q (q (q (q (w 0x7416b8677000e 0x110c47883f70dce 0xc01c81210ce6 0x1234324400d8ff2) (w 0x167c2c281c111be 0xb7c6e0401d87a2 0x3d200fc16705ee 0x207468784c70426)) (q (w 0x1efc6ea86b30306 0x1e46cd88370f4e 0x35c06e89ed02e2 0x117c33b86e711e2) (w 0x7420c83f70886 0x152400381170006 0x143a006c7f9001a 0x68c41a8f030082))) (q (q (w 0x117c22188991066 0x106433b817100f2 0xc0038117001a 0x7c2f140078ff2) (w 0x207441b84211162 0x1b9c03d845f01ba 0x361fe86bf07ee 0x7639d818d031d)) (q (w 0x20c403180430fb1 0x746ea81b90232 0x224c2f1816705ee 0x1b9c40e88371162) (w 0xff434d83f70ea2 0x13dc0068169022e 0x48a006c003000e 0x207441d80590466)))) (q (q (q (w 0x7e11982e4803b 0xc00682490039 0xd8a006c2db000e 0x8ac2d0803704e2) (w 0x360038003001a 0x9c05c805d025d 0x45c01b806301d2 0x35c0738171105e)) (q (w 0xff405d869b01a2 0x8ea00ec0310006 0x3400e40278856 0x1c06587f9000e) (w 0x760658006801b 0x18c0f28bc5010d 0x45c41b824d103a 0xc20c867702e2))) (q (q (w 0x1c46a0881c805f 0x317c41b883d1e62 0x3400384f7005e 0x1eca006c01d0006) (w 0xc4006401d815e 0x18a003c7f9000e 0x62006c0b5012a 0x6c441d402f836e)) (q (w 0xd42f187511066 0x14fc52b403387ee 0x65a01bc62f0032 0x118401b8697009e) (w 0x71c0d48a30806f 0xdc01e800d0012 0x11dc003400d8272 0xdc0198836806f))))))) (q (q (q (q (q (q (w 0xee2a480030c62 0xd3c07780530fb1 0xc263825d0066 0x152441b83fd0dde) (w 0x1c065800d08ee 0x199c06f845e801b 0x3d403186b1022e 0x1ec2f081e50426)) (q (w 0x20bc126819900f2 0x15242f1825d0032 0xc005881d106e 0xd72019c00d000e) (w 0xea01ec30b068e 0x2a3201dc0330196 0x22342bd857d061e 0xdfc65c8b7d0c72))) (q (q (w 0x108441b883b105e 0x1dc440e8833107a 0xff41fb86ef0ea2 0x2c00680330076) (w 0x360658003000e 0xd42f187510055 0x2074210883507ee 0x49c0a8402b907a)) (q (w 0x13dc017802b009e 0x185400680030016 0x3214115402b800e 0x34001802b005f) (w 0x197409f80648057 0x264441e895b0012 0xe9c08781851bda 0x178c3d383110f7e)))) (q (q (q (w 0x20ec41a83a3006a 0x340018007006e 0x34001802f0056 0xae0238526801b) (w 0xc4006c00d106d 0xaec2f38016805f 0x5244768b41022e 0x11ac4d8882f00ea)) (q (w 0x9ec230847108ea 0x1c01c84190cee 0xde200bc02f001a 0x340c71183910d46) (w 0x13a403d82330a1e 0xbd42f78acc8067 0x12c0088199033a 0x2ec0b880d10132))) (q (q (w 0x13a412982570066 0xff435f84190cee 0x46090875f0e62 0x1a0400c87390109) (w 0x18e41a683490266 0x48439886150b92 0x5c402580808033 0xce20c86770c2a)) (q (w 0x2bc711811b00e9 0xcc386807b0466 0x95c00887d9085a 0x1cc43d3801902fe) (w 0xe8c27486770e3e 0x20d441e84190242 0xbc00b8833103a 0x2c00186150072))))) (q (q (q (q (w 0x4600685ad000e 0x1d4a00bc0f50479 0x1ec02f80a1013e 0x4843af845f0176) (w 0x26c04e804c8033 0xee03d805e8067 0x173a01cc0390019 0x143c146801500a2)) (q (w 0x1fc0f2822f01c2 0x264025825304ae 0x2ec0b88013022e 0x1d7c20c867707fa) (w 0x19a00ac4e90242 0x340a01fc2310466 0x173c037861900fa 0x14dc0a8828d00d2))) (q (q (w 0x13a400a803f0c72 0x20cc41d883d106a 0xff409087310ebe 0x342d680070072) (w 0xdc008802f0006 0x10342bf84ba802b 0x3dc3a983ed06d6 0x2fdc5f586f10d86)) (q (w 0x2df4009825304ae 0x1aa400b40398dde 0x4c1298beb033a 0x13e41a240178d7e) (w 0x3dc3a985cf085e 0x1243618039047a 0x4c00b8beb025a 0x1afc20c867702e2)))) (q (q (q (w 0x4843af83f70ee2 0xcc1fe86ef16fa 0x13a401540138032 0xea009c5e90026) (w 0xdfc00980190066 0x5431888331076 0xc008802f006e 0x342d6800705b2)) (q (w 0x3606f8128800f 0x15a008c01d0f99 0x3a843df4013800e 0x3e00783fc802b) (w 0x1efc3fc883301ae 0x7b200bc003000e 0x20740018015006a 0x3c4194015802e))) (q (q (w 0x560098014802f 0x200cc0070911 0x5a000c00704de 0x2ea00bc003000e) (w 0x5400180d7020a 0x5400587f90f7e 0x1c00780028017 0x9dc0958dd0801f)) (q (w 0x1c005846904fa 0x260958008802b 0x20bc00bc0e7002d 0xae1a587a0803b) (w 0x1fdc41180e7001d 0x1b246cd82e4805f 0x20ec18088b10dce 0xc6eb85168067)))))) (q (q (q (q (q (w 0x35201ac00b015e 0x317c47581e50a22 0x39c41981a3006a 0x2bc06580070006) (w 0x5441787f90016 0x32c00c801c802b 0x170200ac7f9002a 0x167c2c280730442)) (q (w 0x2c1d380070006 0xc0198836806b 0xbc01a87f901ce 0x129c4178b55005a) (w 0xb600a80070152 0x9601880150049 0x118c13e80ff0011 0x2600580070cf6))) (q (q (w 0x14286825b0021 0x2bc62f806d0346 0x2c08180e703ea 0x2441787f90006) (w 0x540168025103a 0x1c2318092800b 0x8c00e80098016 0x163fc8007000a)) (q (w 0xb4428a82830f39 0x3b409740118f52 0x56003800b0716 0xa2002c0130009) (w 0x7c091401d800e 0x19cc05d883b03c2 0x7e001881d0242 0x3c0d9830110bd)))) (q (q (q (w 0x1c23a84d48047 0x83400540258016 0x1b5c0054029894e 0xc600385d0805b) (w 0x1fdc3d280e704fd 0x39c00f4033905e 0x118c25a401f905e 0x6ca01ac00b000e)) (q (w 0x39c05d80770a2a 0x1c0018035105e 0x2074012800b074e 0xe9c001881d0dbe) (w 0x129c00e40258016 0x100428a401d8062 0x19dc00380e70366 0xcc015800305ae))) (q (q (w 0xc61fe8003105e 0x1e943eb8f711041 0x230c12b8160806b 0x48c01e80a701ba) (w 0x4416887ad0f3a 0x1b9c00387b30f56 0x23c4090867307ee 0xb5c33b80350886)) (q (w 0x9c20040118006 0x23c4008807704b6 0xb5c33b80350886 0xa401a802b0006) (w 0xb5c1fe86770062 0xc01284f1003a 0xb400583a7000a 0x2bc10f80028023))))) (q (q (q (q (w 0x20bc3fc80e70016 0x2a00ec00701a6 0x7400c401b8036 0x1ea40dc818e804b) (w 0x1dc0b482fd05ee 0x1fe431c81a70cee 0x26146eb82d70192 0x944178197041e)) (q (w 0x291400e881d0036 0x2c00184750d8e 0x84000401d800e 0x2c23180f1002a) (w 0xc4057800a8003 0x24c00e8001002b 0x7c0058463000e 0x3e2000c7f9003a))) (q (q (w 0xaa413b81f51946 0x208c019800f01a2 0xc00080110fee 0x6c003800b08ea) (w 0x7e003808a803b 0x7c41780170dbd 0x7400d80030002 0x39c06640178032)) (q (w 0x1dc4ea807b05a2 0xff400b882f0192 0xc00080070036 0x1c0e98014802f) (w 0x5c00284f10022 0x7d43eb40058002 0x118c09783dd15ae 0x2084007882f01a2)))) (q (q (w 0x1fdc411882d005e 0x14004400f8016 0xc07380228013 0x3401d4007800e) (w 0x1c40287fd100e 0x3c004882f0192 0x5c2d8891d000a 0x4c00880030002)) (w 0x4496800a8003 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h92 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2573743 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4045,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1063,(R Z2111 u97 97),Z2997⟩,⟨(R Z347 u79 79),Z1225,(R Z2297 u61 61),Z3405⟩,⟨(R Z564 u79 79),Z1401,(R (R Z2619 u55 55) u59 59),Z3651⟩,⟨(R u112 Z819 112),Z1792,(R Z2778 u50 50),Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4069,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1108 82),(R u98 Z2154 98),(R Z3094 u59 59)⟩,⟨(R u1 Z424 1),(R Z1259 u17 17),(R Z2351 u48 48),Z3491⟩,⟨Z625,(R (R Z1469 u31 31) u61 61),Z2654,Z3741⟩,⟨Z934,(R u98 Z1841 98),(R u127 Z2837 127),Z3901⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4118,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1159,Z2211,Z3220⟩,⟨(R Z483 u2 2),Z1288,Z2375,Z3546⟩,⟨Z664,Z1507,(R Z2695 u114 114),Z3803⟩,⟨Z963,(R u34 Z1912 34),(R (R Z2909 u104 104) u128 128),Z3929⟩⟩,⟨⟨⟨Z262,Z4157,Z262,Z262⟩,Z1196,(R u112 Z2255 112),(R Z3290 u48 48)⟩,⟨Z528,(R (R Z1363 u31 31) u59 59),(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3602⟩,⟨(R Z720 u94 94),(R (R Z1631 u16 16) u31 31),Z2739,Z3839⟩,⟨(R u82 Z1012 82),Z2067,(R (R Z2961 u123 123) u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4050,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1070 u81 81),Z2117,Z3004⟩,⟨Z353,Z1229,Z2307,Z3451⟩,⟨Z595,Z1406,Z2627,Z3691⟩,⟨(R u112 Z823 112),(R (R Z1798 u97 97) u103 103),Z2783,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),(R u98 Z2163 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1265,(R u112 Z2359 112),Z3498⟩,⟨(R u15 Z631 15),Z1490,Z2665,Z3765⟩,⟨(R Z938 u17 17),Z1872,(R u127 Z2850 127),Z3908⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4122,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1177 u95 95),(R Z2219 u123 123),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z497,(R u18 Z1299 18),(R u63 (R u15 Z2398 15) 63),Z3572⟩,⟨(R Z668 u79 79),Z1513,Z2700,Z3810⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),Z2921,Z3936⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4161,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1202,Z2259,Z3323⟩,⟨Z532,Z1381,Z2499,Z3615⟩,⟨(R u15 Z735 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2750 u125 125),Z3847⟩,⟨Z1027,Z2077,Z2966,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),(R u34 Z2128 34),(R Z3016 u114 114)⟩,⟨(R Z402 u104 104),Z1239,(R Z2323 u125 125),Z3460⟩,⟨(R Z615 u92 92),Z1413,Z2639,Z3718⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2793,Z3883⟩⟩,⟨⟨⟨Z176,(R (R Z4104 u39 39) u103 103),Z176,Z176⟩,Z1132,Z2185,Z3177⟩,⟨(R u65 Z446 65),Z1273,Z2364,Z3521⟩,⟨Z637,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2679,Z3787⟩,⟨Z949,Z1888,(R u40 Z2875 40),Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4129,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1182,Z2226,(R u127 Z3260 127)⟩,⟨Z512,(R u82 Z1322 82),(R u127 Z2420 127),Z3578⟩,⟨(R Z693 u16 16),Z1521,(R (R Z2722 u55 55) u61 61),Z3826⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R (R Z2935 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4165,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1213,(R u112 Z2266 112),Z3328⟩,⟨Z547,(R (R Z1391 u92 92) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3620⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z1736 98),Z2755,Z3858⟩,⟨Z1039,Z2093,Z2977,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4063,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1087 18),(R u98 Z2145 98),Z3086⟩,⟨(R u1 Z417 1),Z1248,(R Z2328 u125 125),Z3465⟩,⟨(R u15 Z619 15),Z1453,(R Z2645 u123 123),Z3733⟩,⟨Z917,(R u98 Z1828 98),(R Z2802 u114 114),Z3890⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4111 u39 39) u103 103),(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R Z2196 u59 59),(R Z3198 u61 61)⟩,⟨(R u65 Z452 65),(R Z1282 u81 81),(R u112 Z2369 112),Z3538⟩,⟨Z652,Z1502,Z2690,Z3794⟩,⟨Z953,Z1905,Z2889,Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1189,(R u112 Z2250 112),(R u63 Z3268 63)⟩,⟨(R u15 Z519 15),Z1341,(R u112 Z2474 112),Z3591⟩,⟨Z701,Z1617,Z2730,Z3830⟩,⟨(R u82 Z997 82),(R u40 Z2030 40),Z2948,(R (R Z3949 u39 39) u103 103)⟩⟩,⟨⟨(R u15 Z314 15),Z1218,Z2273,Z3339⟩,⟨(R Z559 u79 79),Z1397,Z2598,Z3639⟩,⟨Z815,(R (R Z1768 u33 33) u39 39),Z2762,Z3864⟩,⟨Z1051,Z2102,(R Z2991 u50 50),(R (R Z4038 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1064,(R Z2112 u97 97),Z2998⟩,⟨(R (R Z348 u79 79) u103 103),Z1226,(R Z2299 u61 61),Z3412⟩,⟨Z565,Z1402,(R (R Z2620 u55 55) u59 59),Z3661⟩,⟨Z820,(R (R Z1793 u97 97) u103 103),(R Z2779 u50 50),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4073,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),(R u98 Z2157 98),(R Z3096 u59 59)⟩,⟨(R u1 Z426 1),(R Z1260 u17 17),(R u112 Z2356 112),Z3493⟩,⟨Z627,(R (R Z1470 u31 31) u61 61),Z2655,Z3749⟩,⟨Z935,(R Z1850 u104 104),(R u127 Z2841 127),Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4119,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1162,Z2214,(R (R Z3224 u125 125) u128 128)⟩,⟨Z486,(R u18 Z1290 18),Z2380,Z3553⟩,⟨(R Z665 u79 79),Z1509,(R Z2696 u114 114),Z3805⟩,⟨(R Z964 u81 81),(R u40 (R u34 Z1916 34) 40),(R (R Z2910 u104 104) u128 128),Z3930⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4158,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1197,(R u112 Z2256 112),Z3317⟩,⟨(R u15 Z529 15),(R (R Z1364 u31 31) u59 59),(R (R u112 (R Z2486 u104 104) 112) u128 128),Z3604⟩,⟨(R Z721 u94 94),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2742,Z3840⟩,⟨(R Z1021 u92 92),Z2070,(R Z2962 u123 123),Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4053 u39 39) u103 103),Z88,Z88⟩,(R Z1072 u81 81),(R u34 Z2119 34),Z3007⟩,⟨Z356,Z1231,Z2309,Z3452⟩,⟨(R Z612 u92 92),Z1407,Z2630,Z3696⟩,⟨(R Z824 u79 79),Z1799,Z2787,Z3880⟩⟩,⟨⟨⟨Z139,Z4077,Z139,Z139⟩,(R Z1126 u94 94),Z2166,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z440 65),Z1267,Z2361,Z3500⟩,⟨(R u15 Z632 15),(R (R Z1494 u94 94) u95 95),(R Z2671 u50 50),Z3773⟩,⟨(R Z940 u17 17),(R (R Z1875 u33 33) u39 39),(R Z2855 u103 103),Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4123,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1179 u95 95),(R Z2221 u123 123),(R (R Z3228 u94 94) u125 125)⟩,⟨Z498,(R u18 Z1303 18),(R u63 (R u15 Z2401 15) 63),Z3574⟩,⟨(R Z670 u79 79),Z1514,Z2710,Z3813⟩,⟨Z970,(R u98 Z1937 98),Z2922,Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4162,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1205,(R u112 Z2261 112),Z3324⟩,⟨Z541,(R (R Z1388 u92 92) u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3616⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u34 Z1723 34),(R Z2751 u125 125),Z3848⟩,⟨Z1032,Z2080,Z2968,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),(R u34 Z2131 34),(R Z3017 u114 114)⟩,⟨(R Z403 u104 104),Z1242,(R Z2325 u125 125),Z3462⟩,⟨(R Z616 u92 92),Z1418,(R Z2641 u123 123),Z3719⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1810 34) 40),Z2794,Z3884⟩⟩,⟨⟨⟨Z184,(R (R Z4108 u39 39) u103 103),Z184,Z184⟩,Z1135,(R Z2191 u59 59),Z3195⟩,⟨(R u65 Z447 65),Z1274,Z2365,Z3524⟩,⟨Z638,(R (R Z1498 u94 94) u125 125),Z2680,Z3789⟩,⟨Z950,Z1898,(R u40 Z2876 40),Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1184,Z2231,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u15 Z513 15),(R u82 Z1323 82),(R u112 Z2462 112),Z3579⟩,⟨(R Z694 u16 16),Z1522,(R (R Z2724 u55 55) u61 61),Z3827⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4166,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1215,(R u112 Z2267 112),Z3333⟩,⟨Z548,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3632⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u98 Z1739 98),Z2756,Z3860⟩,⟨(R Z1044 u17 17),Z2096,Z2978,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),(R u98 Z2148 98),Z3091⟩,⟨(R u1 Z420 1),Z1251,Z2329,Z3467⟩,⟨(R u15 Z620 15),Z1455,(R Z2646 u123 123),Z3735⟩,⟨Z922,(R u98 Z1829 98),(R Z2804 u114 114),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4112 u39 39) u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2197,(R Z3199 u61 61)⟩,⟨Z455,(R Z1283 u81 81),(R u112 Z2370 112),Z3540⟩,⟨Z653,Z1503,Z2691,Z3799⟩,⟨Z960,(R u40 (R u34 Z1906 34) 40),Z2892,Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1190,Z2252,(R u63 Z3269 63)⟩,⟨Z522,Z1343,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3595⟩,⟨Z704,(R Z1628 u31 31),Z2732,Z3833⟩,⟨(R u82 Z999 82),(R (R u40 (R Z2033 u39 39) 40) u48 48),Z2958,Z3950⟩⟩,⟨⟨(R u15 Z317 15),Z1222,Z2283,Z3341⟩,⟨(R Z560 u79 79),Z1398,Z2610,Z3641⟩,⟨(R u112 Z816 112),(R (R Z1769 u33 33) u39 39),Z2767,Z3866⟩,⟨Z1053,Z2103,Z2992,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1065,(R Z2114 u97 97),Z3001⟩,⟨(R (R Z350 u79 79) u103 103),Z1227,(R Z2300 u61 61),Z3415⟩,⟨(R Z588 u16 16),Z1403,Z2621,Z3670⟩,⟨(R u112 Z821 112),(R (R Z1794 u97 97) u103 103),Z2781,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1114 82),(R u98 Z2160 98),Z3111⟩,⟨Z429,Z1262,(R u112 Z2357 112),Z3495⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),Z2656,Z3756⟩,⟨Z936,Z1852,(R u127 Z2843 127),Z3903⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4120,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1168,(R Z2217 u123 123),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z488,(R u18 Z1293 18),Z2382,Z3559⟩,⟨(R Z666 u79 79),Z1510,(R Z2697 u114 114),Z3806⟩,⟨(R Z965 u81 81),(R u40 (R u34 Z1917 34) 40),(R (R Z2911 u104 104) u128 128),Z3934⟩⟩,⟨⟨⟨Z275,Z4159,Z275,Z275⟩,Z1199,Z2257,Z3318⟩,⟨(R u15 Z530 15),(R (R Z1366 u31 31) u59 59),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3613⟩,⟨(R Z722 u94 94),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2747 u125 125),Z3841⟩,⟨Z1023,Z2074,(R (R Z2964 u123 123) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1074 u81 81),(R u34 Z2122 34),(R Z3013 u114 114)⟩,⟨Z381,Z1235,Z2311,Z3456⟩,⟨Z613,Z1411,Z2632,Z3704⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1800 34) 40),Z2788,Z3881⟩⟩,⟨⟨⟨Z146,Z4078,Z146,Z146⟩,Z1129,Z2170,(R (R Z3121 u92 92) u123 123)⟩,⟨(R u65 Z441 65),Z1268,Z2362,Z3505⟩,⟨(R u15 Z633 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2673 u50 50),Z3774⟩,⟨(R Z941 u17 17),Z1886,Z2859,Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4127,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1180 u95 95),(R Z2222 u123 123),(R u63 Z3235 63)⟩,⟨(R Z509 u66 66),(R u18 Z1305 18),(R u127 (R u112 Z2411 112) 127),Z3575⟩,⟨Z671,Z1515,Z2719,Z3817⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4163,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1210,(R u112 Z2262 112),Z3325⟩,⟨Z542,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3617⟩,⟨(R (R u15 Z746 15) u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2752 u125 125),Z3849⟩,⟨Z1037,(R Z2086 u33 33),Z2969,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1082 18),(R u34 Z2134 34),Z3071⟩,⟨(R Z404 u104 104),Z1245,(R Z2326 u125 125),Z3463⟩,⟨(R Z617 u92 92),Z1447,(R Z2642 u123 123),Z3722⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1811 34) 40),Z2795,Z3885⟩⟩,⟨⟨⟨Z185,(R (R Z4109 u39 39) u103 103),Z185,Z185⟩,Z1141,(R Z2193 u59 59),Z3196⟩,⟨(R u65 Z449 65),Z1277,(R u112 Z2367 112),Z3525⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),Z2681,Z3792⟩,⟨Z951,(R (R Z1900 u97 97) u103 103),(R u40 Z2878 40),Z3917⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4131,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1186,Z2233,(R u63 Z3265 63)⟩,⟨(R u15 Z517 15),(R u82 Z1334 82),(R u112 Z2465 112),Z3582⟩,⟨(R Z695 u16 16),Z1525,(R (R Z2726 u55 55) u61 61),Z3828⟩,⟨(R u18 Z983 18),(R Z1955 u104 104),Z2946,Z3945⟩⟩,⟨⟨⟨Z306,Z4167,Z306,Z306⟩,Z1216,(R u112 Z2268 112),Z3335⟩,⟨Z554,(R (R Z1393 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3633⟩,⟨(R (R u15 Z750 15) u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2757,Z3861⟩,⟨(R Z1046 u17 17),Z2097,(R Z2989 u50 50),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4067 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),(R u98 Z2151 98),(R Z3092 u59 59)⟩,⟨(R u1 Z421 1),Z1254,Z2339,Z3488⟩,⟨(R u15 Z621 15),Z1464,Z2647,Z3737⟩,⟨Z924,(R u98 Z1839 98),(R Z2805 u114 114),Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4113 u39 39) u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2198,(R Z3200 u61 61)⟩,⟨Z460,(R Z1285 u81 81),(R u112 Z2371 112),Z3542⟩,⟨Z654,Z1504,Z2692,Z3800⟩,⟨Z961,(R u34 Z1910 34),Z2898,Z3925⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1191,Z2253,(R u63 Z3271 63)⟩,⟨(R u15 Z524 15),Z1344,(R u112 (R Z2483 u104 104) 112),Z3596⟩,⟨Z706,(R (R Z1629 u16 16) u31 31),Z2733,Z3835⟩,⟨(R u82 Z1000 82),Z2064,(R (R Z2959 u123 123) u125 125),Z3951⟩⟩,⟨⟨(R Z323 u39 39),Z1223,Z2285,Z3375⟩,⟨(R Z561 u79 79),Z1399,(R (R Z2615 u55 55) u59 59),Z3642⟩,⟨Z817,Z1780,Z2768,Z3868⟩,⟨Z1057,Z2106,Z2994,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4049,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,(R Z2115 u97 97),Z3003⟩,⟨(R (R Z351 u79 79) u103 103),Z1228,(R Z2302 u61 61),Z3434⟩,⟨(R Z590 u16 16),Z1404,Z2623,Z3689⟩,⟨(R u112 Z822 112),(R (R Z1795 u97 97) u103 103),Z2782,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4075,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),(R u98 Z2161 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1264,(R u112 Z2358 112),Z3496⟩,⟨(R u15 Z630 15),(R (R Z1473 u31 31) u61 61),Z2664,Z3763⟩,⟨Z937,Z1860,(R u127 Z2847 127),(R (R Z3906 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4121,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1176 u95 95),Z2218,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z491,(R u18 Z1297 18),(R u63 Z2394 63),Z3560⟩,⟨(R Z667 u79 79),Z1512,(R Z2699 u114 114),Z3809⟩,⟨(R Z966 u81 81),(R u34 Z1922 34),Z2912,Z3935⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,Z1200,Z2258,Z3321⟩,⟨(R u15 Z531 15),(R (R Z1367 u31 31) u59 59),Z2488,Z3614⟩,⟨(R Z723 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2748 u125 125),Z3842⟩,⟨Z1025,Z2076,Z2965,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4055,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,(R u34 Z2125 34),(R Z3015 u114 114)⟩,⟨(R Z401 u104 104),Z1236,Z2315,Z3458⟩,⟨(R Z614 u92 92),Z1412,Z2636,Z3716⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),Z2789,Z3882⟩⟩,⟨⟨⟨Z159,(R (R Z4103 u39 39) u103 103),Z159,Z159⟩,Z1130,Z2174,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1271,Z2363,Z3517⟩,⟨(R u15 Z634 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2678,Z3784⟩,⟨Z948,Z1887,Z2872,Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1181 u95 95),Z2223,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),(R u127 (R u112 Z2414 112) 127),Z3577⟩,⟨(R Z692 u16 16),Z1516,(R (R Z2721 u55 55) u61 61),Z3823⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨Z300,Z4164,Z300,Z300⟩,Z1212,Z2265,Z3327⟩,⟨Z546,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2525,Z3619⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 Z1735 98),Z2753,Z3854⟩,⟨Z1038,Z2091,Z2972,(R (R Z4022 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),(R u34 Z2135 34),Z3085⟩,⟨(R Z405 u104 104),Z1247,(R Z2327 u125 125),Z3464⟩,⟨Z618,Z1452,(R Z2644 u123 123),Z3724⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),Z2799,Z3886⟩⟩,⟨⟨⟨Z187,(R (R Z4110 u39 39) u103 103),Z187,Z187⟩,(R (R Z1151 u31 31) u55 55),(R Z2195 u59 59),Z3197⟩,⟨(R u65 Z450 65),Z1280,(R u112 Z2368 112),Z3536⟩,⟨Z651,Z1501,Z2682,Z3793⟩,⟨Z952,(R (R Z1901 u97 97) u103 103),(R Z2881 u55 55),Z3918⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1187,Z2239,(R u63 Z3266 63)⟩,⟨(R u15 Z518 15),(R (R Z1337 u92 92) u94 94),(R u112 Z2468 112),Z3589⟩,⟨Z698,Z1606,Z2729,Z3829⟩,⟨(R u18 Z985 18),(R u40 Z2027 40),Z2947,Z3946⟩⟩,⟨⟨(R u15 Z308 15),Z1217,Z2269,Z3337⟩,⟨Z558,Z1395,Z2594,Z3635⟩,⟨Z814,Z1746,Z2761,Z3862⟩,⟨(R Z1048 u17 17),Z2100,(R Z2990 u50 50),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4068,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),(R u98 Z2152 98),(R Z3093 u59 59)⟩,⟨(R u1 Z423 1),(R Z1256 u17 17),Z2349,Z3489⟩,⟨(R u15 Z622 15),(R Z1468 u31 31),Z2652,Z3739⟩,⟨Z926,(R u98 Z1840 98),(R u127 Z2834 127),Z3900⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4114,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1156,Z2200,(R Z3201 u61 61)⟩,⟨Z472,(R Z1286 u81 81),Z2374,Z3543⟩,⟨Z663,Z1506,Z2693,Z3801⟩,⟨Z962,(R u34 Z1911 34),(R (R Z2906 u104 104) u128 128),(R (R Z3928 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1192,(R u112 Z2254 112),(R u63 Z3273 63)⟩,⟨(R u15 Z525 15),Z1349,(R (R u112 Z2484 112) u128 128),Z3601⟩,⟨Z712,(R (R Z1630 u16 16) u31 31),Z2736,Z3837⟩,⟨(R u82 Z1009 82),Z2065,(R (R Z2960 u123 123) u125 125),Z3955⟩⟩,⟨⟨Z332,Z1224,Z2294,Z3385⟩,⟨(R Z563 u79 79),Z1400,(R (R Z2616 u55 55) u59 59),Z3644⟩,⟨(R u112 Z818 112),Z1781,(R Z2776 u50 50),Z3873⟩,⟨Z1058,Z2109,Z2995,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
