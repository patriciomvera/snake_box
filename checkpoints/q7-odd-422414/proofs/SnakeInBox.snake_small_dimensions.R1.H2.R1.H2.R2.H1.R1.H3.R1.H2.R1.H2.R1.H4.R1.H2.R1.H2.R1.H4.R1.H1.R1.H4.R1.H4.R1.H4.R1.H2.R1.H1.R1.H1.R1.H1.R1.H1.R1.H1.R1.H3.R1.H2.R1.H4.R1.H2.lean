import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s1778978 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3522823) (lf 141838208024582) (lf 141838208024582)) (node (lf 56628540203047) (lf 117657408552976) (lf 56628540203047) (lf 56628540203047)) (lf 1507488) (lf 15973802150)) (node (node (lf 24740957921293) (lf 3424567) (lf 24740957921293) (lf 24740957921293)) (node (lf 1360113478899417102) (lf 117658213859356) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 630859) (lf 16175194347)) (node (node (lf 1677910035) (lf 3490135) (lf 1677910035) (lf 1677910035)) (node (lf 133053390676114) (lf 126456320278586) (lf 133053390676114) (lf 133053390676114)) (lf 999917878962077846) (lf 1990866)) (node (node (lf 6107127827) (lf 3449251) (lf 6107127827) (lf 6107127827)) (node (lf 12416639129) (lf 1917034) (lf 12416639129) (lf 12416639129)) (lf 6241869853) (lf 1711438234393477180))) (node (node (node (lf 79187223900077411688054791) (lf 3408159) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 100067236438150) (lf 131951059927056) (lf 100067236438150) (lf 100067236438150)) (lf 1630279) (lf 66528037642313)) (node (node (lf 3154255887) (lf 3391803) (lf 3154255887) (lf 3154255887)) (node (lf 1071953480082866318) (lf 128653330300956) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 7583899665) (lf 16040943791)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (node (lf 1396146674501730326) (lf 136351925076026) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 66526426767385) (lf 8121131093)) (node (node (lf 10478164998020038606868) (lf 3416479) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1414163272303001642) (lf 128658296356966) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 14967070935) (lf 1056889))) (node (node (node (lf 13355835527) (lf 3178789) (lf 13355835527) (lf 13355835527)) (node (lf 58827026571307) (lf 102264782405656) (lf 58827026571307) (lf 58827026571307)) (lf 6912794631) (lf 1630362445917274154)) (node (node (lf 96216999387275) (lf 3547567) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702673) (lf 1425454) (lf 11879702673) (lf 11879702673)) (lf 12470404365078758055954) (lf 13577380161132188991536)) (node (node (lf 48929945346069) (lf 3391851) (lf 48929945346069) (lf 48929945346069)) (node (lf 101167352037526) (lf 131955757547606) (lf 101167352037526) (lf 101167352037526)) (lf 1558296054712647754) (lf 13872528070710125068344)) (node (node (lf 19193348110) (lf 3441023) (lf 19193348110) (lf 19193348110)) (node (lf 12550815914) (lf 133056611369066) (lf 12550815914) (lf 12550815914)) (lf 14899970208) (lf 3293443))) (node (node (node (lf 11476770955) (lf 3408175) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 128653061865496) (lf 129205167055019) (lf 129205167055019)) (lf 1663051) (lf 15772237994)) (node (node (lf 792721505079378056) (lf 3457359) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 63225610018867) (lf 128655075131446) (lf 63225610018867) (lf 63225610018867)) (lf 1540279456911474710) (lf 1990771)) (node (node (lf 1946378259) (lf 3482023) (lf 1946378259) (lf 1946378259)) (node (lf 31339772715033) (lf 126458467762266) (lf 31339772715033) (lf 31339772715033)) (lf 999920078253867162) (lf 16711876792)) (node (node (lf 1319065) (lf 83572547584016) (lf 1319065) (lf 1319065)) (lf 4094124061) (lf 1612345848116297766) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 1204359) (lf 1204359)) (node (lf 56628540137479) (lf 1179664) (lf 56628540137479) (lf 56628540137479)) (lf 1441952) (lf 15503769766)) (node (node (lf 25839664226311) (lf 3473719) (lf 25839664226311) (lf 25839664226311)) (node (lf 1360113478899384334) (lf 119857237147676) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 183623408467982) (lf 16175194343)) (node (node (lf 1677910023) (lf 3539287) (lf 1677910023) (lf 1677910023)) (node (lf 3825639475) (lf 128655343566906) (lf 3825639475) (lf 3825639475)) (lf 1777753) (lf 1990834)) (node (node (lf 6107127819) (lf 3187075) (lf 6107127819) (lf 6107127819)) (node (lf 16711622839) (lf 1966192) (lf 16711622839) (lf 16711622839)) (lf 6241755165) (lf 3129472))) (node (node (node (lf 11208302727) (lf 3440927) (lf 11208302727) (lf 11208302727)) (node (lf 126455515504774) (lf 133050571571216) (lf 126455515504774) (lf 126455515504774)) (lf 5839069255) (lf 66528037642281)) (node (node (lf 3154239499) (lf 3506491) (lf 3154239499) (lf 3154239499)) (node (lf 1450033) (lf 131951865233436) (lf 1450033) (lf 1450033)) (lf 1728595) (lf 16040911023)) (node (node (lf 5838921751) (lf 3424615) (lf 5838921751) (lf 5838921751)) (node (lf 1396146124410372118) (lf 1753174) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 16711885015) (lf 8121131061)) (node (node (lf 1812127759) (lf 3359103) (lf 1812127759) (lf 1812127759)) (node (lf 1414163272303001626) (lf 131956831289446) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 14832836769) (lf 1056881))) (node (node (node (lf 11208417415) (lf 3309861) (lf 11208417415) (lf 11208417415)) (node (lf 58827831894059) (lf 117657945423896) (lf 58827831894059) (lf 58827831894059)) (lf 56630687883271) (lf 1630361895557480490)) (node (node (lf 3288473615) (lf 3178821) (lf 3288473615) (lf 3288473615)) (node (lf 16174686383) (lf 131953073193006) (lf 16174686383) (lf 16174686383)) (lf 133605361377491) (lf 1974510)) (node (node (lf 31337759301641) (lf 3457387) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617260679318) (lf 133055269191766) (lf 100617260679318) (lf 100617260679318)) (lf 1558296054712647706) (lf 13872528070709319761976)) (node (node (lf 19193315342) (lf 3473791) (lf 19193315342) (lf 19193315342)) (node (lf 12550815898) (lf 133057014022256) (lf 12550815898) (lf 12550815898)) (lf 14899937440) (lf 3326211))) (node (node (node (lf 11476787339) (lf 3457327) (lf 11476787339) (lf 11476787339)) (node (lf 3288703019) (lf 131951596797976) (lf 3288703019) (lf 3288703019)) (lf 7181393995) (lf 7584194667)) (node (node (lf 14161207443) (lf 3342675) (lf 14161207443) (lf 14161207443)) (node (lf 63225610002451) (lf 131953610063926) (lf 63225610002451) (lf 63225610002451)) (lf 1540279456911376406) (lf 1666395641519816786)) (node (node (lf 1946378251) (lf 3391859) (lf 1946378251) (lf 1946378251)) (node (lf 66524279136281) (lf 128657491050586) (lf 66524279136281) (lf 66524279136281)) (lf 1810525) (lf 1711438234930479196)) (node (node (lf 1319057) (lf 85771570872336) (lf 1319057) (lf 1319057)) (lf 4094074909) (lf 1612345848116068390) (lf 3514795)))) (node (node (node (node (lf 9799024774) (lf 3490065) (lf 9799024774) (lf 9799024774)) (node (lf 10847144912192706764806) (lf 126453501706256) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12349472928) (lf 66528037642343)) (node (node (lf 3154255887) (lf 3506487) (lf 3154255887) (lf 3154255887)) (node (lf 1360112928808026126) (lf 1277980) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 925713) (lf 16175194287)) (node (node (lf 3691192343) (lf 3391835) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 131953878499386) (lf 1499191) (lf 1499191)) (lf 66526426882073) (lf 16309174450)) (node (node (lf 6107389979) (lf 3375485) (lf 6107389979) (lf 6107389979)) (node (lf 16711622809) (lf 1982578) (lf 16711622809) (lf 16711622809)) (lf 1827035) (lf 1958111))) (node (node (node (lf 13355786375) (lf 3490079) (lf 13355786375) (lf 13355786375)) (node (lf 126456052375686) (lf 136349106503696) (lf 126456052375686) (lf 126456052375686)) (lf 6912925767) (lf 1925227)) (node (node (lf 3154239495) (lf 3522875) (lf 3154239495) (lf 3154239495)) (node (lf 26941189365777) (lf 133051376877596) (lf 26941189365777) (lf 26941189365777)) (lf 63228026216531) (lf 7584194609)) (node (node (lf 118207768879251) (lf 3457383) (lf 118207768879251) (lf 118207768879251)) (node (lf 101167352135846) (lf 126458199326806) (lf 101167352135846) (lf 101167352135846)) (lf 14564384921) (lf 13872528070710125199448)) (node (node (lf 157231907782670) (lf 3383707) (lf 157231907782670) (lf 157231907782670)) (node (lf 1414163272302936090) (lf 133056342933606) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14899970264) (lf 8658034801))) (node (node (node (lf 13356032135) (lf 3326247) (lf 13356032135) (lf 13356032135)) (node (lf 58827026554891) (lf 1245208) (lf 58827026554891) (lf 58827026554891)) (lf 14362927238) (lf 15973834954)) (node (node (lf 10035244958226898321416) (lf 3293509) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16174686353) (lf 102266795671606) (lf 16174686353) (lf 16174686353)) (lf 119861130453138) (lf 16175186096)) (node (node (lf 101715094462601) (lf 3375473) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (lf 1558296054712582170) (lf 2040024)) (node (node (lf 157231907782670) (lf 3506559) (lf 157231907782670) (lf 157231907782670)) (node (lf 12550750362) (lf 136355548954736) (lf 12550750362) (lf 12550750362)) (lf 63229100089443) (lf 3350935))) (node (node (node (lf 13624500363) (lf 3522863) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 133051108442136) (lf 1433647) (lf 1433647)) (lf 58829979607051) (lf 7584194637)) (node (node (lf 14161436819) (lf 3359063) (lf 14161436819) (lf 14161436819)) (node (lf 11289668611578937106450) (lf 117660227125306) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 1540278906820018198) (lf 1666395641519816754)) (node (node (lf 3959660571) (lf 3424627) (lf 3959660571) (lf 3959660571)) (node (lf 66524279119897) (lf 131956025983066) (lf 66524279119897) (lf 66524279119897)) (lf 6241869909) (lf 1711438234930479164)) (node (node (lf 160532187676712) (lf 95667175669776) (lf 160532187676712) (lf 160532187676712)) (lf 12416589985) (lf 1612345298024710182) (lf 3547567)))) (node (node (node (node (lf 2617368583) (lf 3522845) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 128652524994576) (lf 127005875364007) (lf 127005875364007)) (lf 178126521466952) (lf 66527500754985)) (node (node (lf 139279) (lf 3522871) (lf 139279) (lf 139279)) (node (lf 792729753094504590) (lf 126454307012636) (lf 792729753094504590) (lf 792729753094504590)) (lf 7583932433) (lf 16040943847)) (node (node (lf 5838675991) (lf 3318163) (lf 5838675991) (lf 5838675991)) (node (lf 1396146674501828630) (lf 133053390143546) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 66526426865689) (lf 8121131123)) (node (node (lf 51131384569883) (lf 3391869) (lf 51131384569883) (lf 51131384569883)) (node (lf 136351858475160) (lf 2031736) (lf 136351858475160) (lf 136351858475160)) (lf 1827031) (lf 1949918))) (node (node (node (lf 11208351879) (lf 3522847) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 85772107743256) (lf 1400875) (lf 1400875)) (lf 5839052807) (lf 58830516477995)) (node (node (lf 385039) (lf 3350935) (lf 385039) (lf 385039)) (node (lf 62125695688721) (lf 136349911810076) (lf 62125695688721) (lf 62125695688721)) (lf 63227757748243) (lf 7584161841)) (node (node (lf 118207768879239) (lf 3539303) (lf 118207768879239) (lf 118207768879239)) (node (lf 101167352135830) (lf 128657222615126) (lf 101167352135830) (lf 101167352135830)) (lf 16711884953) (lf 13872528070710125199416)) (node (node (lf 19193348118) (lf 3408255) (lf 19193348118) (lf 19193348118)) (node (lf 1414162721943142426) (lf 131957099724906) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 122060556402848) (lf 3162371))) (node (node (node (lf 13745036271623) (lf 3309867) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736881380184383498) (lf 126454038577176) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 15436669062) (lf 15973834922)) (node (node (lf 6493974569610265067656) (lf 3342661) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1466419) (lf 1490998) (lf 1466419) (lf 1466419)) (lf 48934106587159) (lf 1974448)) (node (node (lf 1269787) (lf 3457393) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 1785946) (lf 31339772813337) (lf 31339772813337)) (lf 1558295504352788506) (lf 2039992)) (node (node (lf 1319069) (lf 3539327) (lf 1319069) (lf 1319069)) (node (lf 102816283967642) (lf 136355683172466) (lf 102816283967642) (lf 102816283967642)) (lf 57731273482311) (lf 3449251))) (node (node (node (lf 15944059559947) (lf 3309875) (lf 15944059559947) (lf 15944059559947)) (node (lf 1360113478899417126) (lf 136349643374616) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 14631395466) (lf 7584194605)) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 133603213631667) (lf 1523770) (lf 133603213631667) (lf 133603213631667)) (lf 999917878962176150) (lf 1666395641519685682)) (node (node (lf 6107144219) (lf 3375481) (lf 6107144219) (lf 6107144219)) (node (lf 66524279021593) (lf 1884262) (lf 66524279021593) (lf 66524279021593)) (lf 6241869901) (lf 1711438234930348092)) (node (node (lf 1368103) (lf 102264245534736) (lf 1368103) (lf 1368103)) (lf 1507504) (lf 15973802182) (lf 3383707)))))
set_option maxRecDepth 65536 in
private def p1778978 : Prog := (q (q (q (q (q (q (q (q (w 0x73217cc06500dd 0x9ac0f142fb830a 0x9b413541ff83fe 0x8d4123821284d7) (w 0x932109c10700fa 0x9ac12f423583f2 0xbec135c1e3049b 0x83e0fe820e85fb)) (q (w 0x78a102c2490409 0x8340fd82ff84ea 0xc0e03280708603 0x8e2182c0930141) (w 0xc1e139823984b2 0x766072814f03b1 0x7dc110430985ce 0x886134822883ef))) (q (q (w 0x78a0fac1f5046d 0x7e410d427184e2 0xc360fd82248617 0x82c11fc261047d) (w 0x9b411e430f8276 0x7de0fb820a847b 0x78c10d825904e5 0x87210dc0a30417)) (q (w 0x90c051821d83fa 0x7ee0fd820c8487 0x912036c30f00d9 0x174153424584d2) (w 0x92413a426d8582 0x1ca106c20d0493 0x7e412b42758602 0x3e404980ec83f3)))) (q (q (q (w 0x976130825c84af 0x6600c801b006d 0x74a00dc0b701e1 0x98c0f7403784be) (w 0x1f4000821103df 0x246048809500fb 0x86204ac26904b5 0x8a6114821184d2)) (q (w 0x77a0fec1fd0459 0x2040be422d838e 0xde0c2803684b7 0x642129c25904a5) (w 0x9a412842598126 0x846108825084c7 0x4fa128c19b03c1 0x984125416b82d6))) (q (q (w 0x5660b581588497 0x34a0b5c14503a1 0x7bc11942618116 0x1ba0f7c1070002) (w 0x9340e84233808e 0x9360e381d183c6 0x78c0a8824504dd 0x31c0fb807282a3)) (q (w 0x46c02f815483ef 0xc3e02e806e82ab 0x8360f1820d00e1 0x902188c0bf0385) (w 0x1ba186c0c7061a 0x9bc0f1406f8602 0x99e133826904df 0x4ec0f182490481))))) (q (q (q (q (w 0x92613381da8483 0x90211bc237020d 0x8c4113404b8096 0x33c009808a844f) (w 0x9cc0f14013819a 0x90613581d2819b 0x79a133c12504f9 0x5408a4269834e)) (q (w 0x3ba08ac17f0302 0x7d410a40ef80ca 0x6840f34107820e 0x8560b281e683eb) (w 0x65c0ca801d023d 0x47e0a18172803b 0x1c20cac30703c5 0x7b417d426b804e))) (q (q (w 0x5660b4815884e7 0x20b4c1f10001 0x804004400183e6 0x78e13b81e28013) (w 0x220f8c231040d 0x91c0b440098462 0x6117800082d3 0x55c09e806b0245)) (q (w 0x334122823f0472 0x5c209ec26f04e2 0x46c0a841f382b6 0x4d401e81c282a3) (w 0xc01d8260826b 0xee0fd82328007 0x79a100c05d01d5 0x5840aa42078346)))) (q (q (q (w 0x71609581c482ab 0x40a05fc0bf01e5 0x9c106422f8156 0x434013806c8463) (w 0x67c0ce821280db 0x67e0238274833b 0x3ca001c03d0005 0x384080403d816e)) (q (w 0x76e0cd81da8427 0x412123c0b50205 0x71c0ed4261816a 0x9de0b3817283b7) (w 0x4fc05b812b037d 0x99c159427d81e6 0x5fc00a808884cf 0x30406942fb8302))) (q (q (w 0x9c412e81ba8183 0x6ee0ad816c81a7 0x6da09ac1350381 0x3c044430781fa) (w 0xc4e0718100801f 0x7da01bc1ff006d 0x23c05041f7808a 0x5360a68140862b)) (q (w 0x5a20f0c0f903c1 0xe218bc06100c6 0x17c03843198162 0x87403f80a28637) (w 0x3b611480ec863b 0x302108c2110321 0x75c173408b8116 0x7c010807c8453)))))) (q (q (q (q (q (w 0x86092827e803f 0x29218fc1650269 0xbc13a40a58416 0x86e040821a8417) (w 0xc86162805d0555 0x2a405381ab0119 0x29e0d281b4811b 0xa2a054c1a9032d)) (q (w 0x2640544323838e 0x2a609282828133 0x532192c1850361 0x514148414d82ce) (w 0x6a40f343278592 0xca60d581e68353 0x942116c1e90459 0x7b417e425183d6))) (q (q (w 0x9360f4824c85fb 0x76a0f3c1a503cd 0x5d40bc41db83da 0xcae086817a82f3) (w 0x8b2196c1250519 0x61417b422d81f2 0x38c17342ed85da 0xcbe0e382d285ef)) (q (w 0x6720c9c11b0325 0x71c17241298252 0x71c179419d85ce 0xcce09981c08663) (w 0x602d80590001 0xa8a02cc1c502a5 0x54e038830300ba 0x71604982110609)))) (q (q (q (w 0x3ac049805d0551 0x54c104822101d2 0x3ae0d182fa81d3 0x84615a80930571) (w 0xad614880470579 0x60215cc025050d 0x7ac06643358346 0xce60178122866f)) (q (w 0xbc039433b821a 0xae0158168867b 0x1c219fc0b10205 0xf40df4341804a) (w 0x2840038084807b 0x1741504007813e 0x1661228058810b 0x4021a1c0770205))) (q (q (w 0x7e419b434580ee 0xae016802a868f 0xaf2016c30100e9 0x6ec1284075810a) (w 0x6ee08d8258810b 0x3b604980ed0609 0x9d2128c10d04b5 0x411b4259804a)) (q (w 0xaac02f82dc84b7 0x34618e80d080bf 0x342037c05d00dd 0x34613a81e3007e) (w 0x9406842dd805e 0x18603081ee8603 0xcaa0f7c31501e9 0x24c07743158102))))) (q (q (q (q (w 0x18c08e815681df 0xc7602e8256823b 0xac401780d10561 0xd260f2801c8657) (w 0x2bc13f805d04f5 0x964140434b8642 0x3fc05582dc84b3 0x11c012807285bb)) (q (w 0x8cc0128278869b 0xd04140434f80e2 0x146028806886a3 0x77a034c24d05c9) (w 0xb9a0efc2d5065e 0x38c0eb406980d2 0xd5612682f286a7 0xc06080150115))) (q (q (w 0xbd2001c13f0282 0xbf416f401586aa 0x22e17182e7033a 0x832060c07506a1) (w 0x66c192413f804a 0xa8a0a0c2870512 0x922106c30f05f2 0x6ec15442f98336)) (q (w 0x7b419241bb8546 0xb44198816a83db 0x4a20b5c29b05ea 0x6c40e581c901be) (w 0x1ca094c1cd03a6 0x2f401f821f0056 0x4bc05b80c3019e 0x83c06280d3037a)))) (q (q (q (w 0x354138825d03c6 0x2f607d80bc8057 0x30e14d834d0511 0xa3c067c025033d) (w 0x19c0ee40d384f6 0xa62033c19b03b6 0x19c07dc287019e 0x71c061834f01a6)) (q (w 0x7fc0f18265041e 0xa140678296825f 0x30c17e8269033f 0x4bc0f181c7041e) (w 0xa2c067829c8187 0xd2061c0c3025f 0x10406e80df003e 0x93410180530086))) (q (q (w 0x9405781ff04b2 0xa84169828105a2 0xb52061c0c30526 0x33e146829f019e) (w 0x3dc19340c38186 0x23c02b805d016e 0x4dc050834f037e 0x9d4185820f04ba)) (q (w 0x2bc06681e304e2 0xa6c13c81c7004a 0x2860a2828f053a 0x10c093825b06a1) (w 0x5240f18259041e 0xa8414082d1028e 0x33c06180a10526 0x2ac03580a28143))))))) (q (q (q (q (q (q (w 0x1fc08481b50276 0x67c0d1833502fe 0x33418580fb02ea 0x83c1a78271047e) (w 0x17401581f503c6 0x83c0e880d3069e 0x4bc05081e3038e 0x17407983268057)) (q (w 0x6fc1a780b700ae 0x9c409b81fb04ba 0x940e3827505fe 0xa3c14e814504f2) (w 0x1f2015c02b028a 0xd41a880ad00b6 0x14c10281fb003e 0x37406f80430082))) (q (q (w 0x94126827505fe 0x2f40ef401f8502 0x87c0988163037e 0x40b4823b046e) (w 0xd4418d805b00ba 0x99412e81470292 0x7c021804103f6 0x9d417f81ff04e2)) (q (w 0xa841698281004a 0x3140158293065e 0x1dc03d8079019e 0x9405f827e8003) (w 0x7e17f81fb00e6 0x17400f80bf0569 0x34c0fd834f00ae 0x1dc03d807905fe)))) (q (q (q (w 0xc44060401f8002 0x400f82ff03f6 0xc3a000c07b00ee 0x38c16e401f808e) (w 0x5140e840018002 0xa540ce82e70596 0x4015c10101aa 0x3840008100806b)) (q (w 0xd60008313006a 0x6440038121020d 0xb7a003c19b0126 0x72400382e104d2) (w 0x94c0c581850312 0xcdc12081d10616 0xb8c14a82bf028a 0x35406282e70596))) (q (q (w 0x66c0f6400781c2 0xc4405580068083 0xd400081030202 0x10e0128282800f) (w 0xb84066830b060a 0x91c08180ab057e 0x400381f50622 0x51414c4001806a)) (q (w 0xcb417a4007859e 0x21c0d58180806b 0xb440a2829a80a7 0x2ac02082de80b7) (w 0x954045800700b6 0x934176405b83fe 0x51414b406b8482 0x71c14e407d859a))))) (q (q (q (q (w 0x6140e7832f028a 0x3540b5806b00fa 0x7fc12f805b01fe 0x8ca02dc2e700f2) (w 0x1f6168829b0642 0x1be157804700dd 0x4ea043c0990561 0x9cc12f823d021a)) (q (w 0xb0415a8145038e 0xa4415e82c7058a 0x494191408b8592 0xa12050c2fd0133) (w 0x286050826d0462 0xa6c190804700d9 0x28417582d10512 0xa3c116829c80db))) (q (q (w 0xa8407c81de8143 0x5b40ad80a1028a 0x1b40a181ff04ca 0x1bc14f406d8116) (w 0x21c045806d05aa 0x1e403b800100b6 0x14c133405b80f6 0x16e000807b00b6)) (q (w 0xc9c0a280f9051d 0xa8407c82bc80db 0x79c158406d80da 0x16e02d806f8002) (w 0xae02d82130056 0x21200ac06b0029 0xa9a02dc14300da 0xb341608297003e)))) (q (q (q (w 0xb2400f82ae80d7 0x1ca036c2d5053e 0x9fc15a81290066 0xcc09440738522) (w 0x11c00f827504f6 0x7ec0ff825f04aa 0xcc038401f85fe 0x7c14080750252)) (q (w 0x7ec0ff825f04aa 0xcc0f6401f85fe 0xa6402e819b00e2 0x1cc00f8279051e) (w 0x7ec0ff825f04aa 0x1a00fc18505fe 0x1f4036801f00b6 0x7ec03b807b00d6))) (q (q (w 0x6a40ff82ff04ca 0xac00083110562 0x4158832900f2 0xb7c08f8036800f) (w 0x404015c0d5003f 0x11c17b8100808f 0xac402982e3000e 0x342000c06f0002)) (q (w 0xc0414640078572 0x16e1808284808f 0x11c02d83010281 0xac403d81ff04aa) (w 0x11e08080ab01fa 0xb7a00ac11f0029 0x1ae0ce81cf030a 0x7fc12f82e305ce)))))) (q (q (q (q (q (w 0xc4415882dd01aa 0xb8402082e280db 0x954020c0ab05be 0x1be17380ff03fe) (w 0x7fc12f806b05c5 0xb9c037806b81aa 0x1b603681a90622 0x3fa037c0ab0655)) (q (w 0xd1c0204047808e 0x2c401a804185c6 0x5201ac0ff008e 0x1ac01a401581aa) (w 0x10407f403585ce 0x58419982d8808f 0x1b415f406b83c2 0x9ec019830280e7))) (q (q (w 0x1ec03b80f90546 0xccc0b98143010a 0x83c13281430362 0x78c0ff803703f2) (w 0x40cd8073066e 0x61402380d5006a 0x3e40b080508067 0x1dc1548065041a)) (q (w 0x50c199817305b6 0x78c01b820f03e2 0x401982c30532 0x38406a803500da) (w 0xd0c1534033808e 0x66c0ff826500d6 0x401982c105d2 0xb8c020803500da)))) (q (q (q (w 0x9ac144403385ce 0x78c107807b0642 0xde03d8020806b 0xbc068834b00e1) (w 0x40403d81e3041e 0xcc03681a90562 0x9b41a082848083 0x1ec04c81cf030a)) (q (w 0x7fc12f81e3041e 0x11c0d482b0808f 0x10403680d50066 0x10400a806d006a) (w 0x4cc02b8158802b 0x9d40a98071007e 0xdc0f1820f005e 0x402080d5003e))) (q (q (w 0xcc00a81a90562 0xaa00ac2e300da 0x541a282e300ee 0x19c13d401585ce) (w 0x7e14582870646 0x15c00f80af03dd 0x874107826500e2 0x1ec01781e303fe)) (q (w 0xae00a82690562 0x17c0ac812b0079 0x25401f826b00ae 0x78c137820b041e) (w 0xcc4159807b0512 0x14c000802b05e6 0x49400f402b802a 0x7fc107826500e2))))) (q (q (q (q (w 0x1ec134802f03c6 0x5419480150562 0xc8409f8288803f 0x7c19482b100f6) (w 0x16200fc0150056 0x95c05b82db02c2 0x88407c805d01d2 0x6ea015c1530412)) (q (w 0x98c01582a90336 0x802015c1530412 0x7ec1a0403381f2 0x95c03d822b0512) (w 0xb1415582ef0642 0xbc199802a806b 0xac403d802104d2 0x400a801f0622))) (q (q (w 0xc441588269006a 0x541948015003e 0x7c0378104803f 0x5bc0ad82f88043) (w 0xb8c0ce82e10286 0x7c00a826900d2 0x3b2010c02101aa 0xafc07c805d005e)) (q (w 0x40c05582a505c2 0x8413483110562 0x54194801f002a 0x35408f8068803f) (w 0xc4403b80218202 0x1dc00f402b803e 0x71201ac021003f 0x66c017811b045e)))) (q (q (q (w 0xafc17182e105ae 0x7c01a82690666 0x54000802b0562 0x5617380150652) (w 0x9f200fc2dd0561 0xb940e3824d0286 0x9d4038803f00ae 0x7ec00f80d5005e)) (q (w 0xac4137809505fe 0x5d4003401f8002 0x9bc04a81c7037a 0xab401982c6800f) (w 0x3fc055805b000e 0x78c0fe8013016e 0xfc00140078562 0x7ec1268143067a))) (q (q (w 0xbc2001c2b105fe 0xc15682c7063a 0x78c0fe800701aa 0x7d403d80770562) (w 0x8400f80150002 0xe00a820705ce 0x7f407780b70385 0xccc16b400783c6)) (q (w 0xac415f82e1000e 0x400181f50622 0x600a81e7002a 0xbd2001c14b03a9) (w 0x292003c1e903d6 0x69c17d40138102 0x7e0728100802b 0x4ea010c30d0271)))))))) (q (q (q (q (q (q (w 0xae02480810486 0x2dc15b80490041 0x70c06a80e30256 0x75c0e082cb052a) (w 0x7540a1814b029e 0x10c015402185ca 0x43415b80ab016a 0xb2c14a8353036e)) (q (w 0x68c0a1814b05be 0x7540d282b103b2 0x2cc053402b842a 0xc1c0eb40338562) (w 0xde0f582e2806b 0x18201ec14b04ed 0x57c0ae8157023a 0x544087810b048a))) (q (q (w 0x10608d813d04de 0x4d4020812d05c9 0xb2c0f5801d05c2 0x10200ec2e305ae) (w 0x4240c14041825a 0x11e0e382488087 0x14603d80b10209 0x11a029c1e905cd)) (q (w 0x7a4000404783d2 0xa3202cc2e702ca 0x9c141405b83d2 0x6ca02ec33f004f) (w 0x7a4164405f83ca 0x14c02f800080c3 0x7940b3801c80bf 0x17c02c80070002)))) (q (q (q (w 0x1ec130400186a6 0x44c041817c803b 0xb0c0ba82c080b3 0x63c125825080bf) (w 0x654091801304e2 0x85c04b4067821a 0x26c031831700ca 0xb6009821b005a)) (q (w 0xaea01cc07b0071 0x14a031c29b0092 0x8d412840658296 0x1ae06480698446) (w 0x12416f808102ea 0x8414a82b701d6 0xdc0a7809d0002 0xb2c17080d500a6))) (q (q (w 0x1aa032c10100ca 0xa540ba80810092 0x35407282b705be 0x3ac01081010002) (w 0xb8404e800100a6 0x1b613b82ca80d7 0x242035c06500d6 0xaea037c0bb0172)) (q (w 0x892038c00103d6 0xa6c03180c70076 0x35402b80b703d6 0x40407a81d901e2) (w 0x1ac003806d00e2 0x1e047800100ca 0x1640898009049d 0x24413f8023002e))))) (q (q (q (q (w 0x35c06c80bb003a 0x1a406480cb01aa 0x2604080930092 0x84004801f0521) (w 0x2604982c100c2 0x17c004803d0595 0x7ac162802101d6 0x4003821100c2)) (q (w 0x1e1708093013a 0x182004c0450529 0x1c1708093006a 0x6c0fb4017806e) (w 0x5e0128017011e 0xd400b80db05cd 0x1a00bc037000e 0xa7a00dc037006a))) (q (q (w 0x5c00d807903d2 0xd402d4017800e 0xdc003801700f6 0x1c00082b6800f) (w 0x1e401a80e6800f 0x5e000810301fe 0x27400080eb05bd 0x6c04082b68037)) (q (w 0x64c16b401d8002 0x98c01081750056 0xb8400d809f0432 0x1c00b80ab003a) (w 0xd24003c03700a6 0x1c01b81f50056 0x1e01b803300a6 0x104170401784ea)))) (q (q (q (w 0x1c0b2834905ae 0x760b3831e8037 0x7fa00fc0070095 0x1c0f14021800e) (w 0x9600382708047 0x332015c00704dd 0xccc1724033800e 0xde0dc819c806b)) (q (w 0x4a01dc0070435 0x1c0164013800e 0x1e0038066805b 0xea00ec01d05c9) (w 0xd416540298052 0xa60578028807b 0x32400180490595 0x415b80d501ce))) (q (q (w 0x5e401e4041852a 0x415b8081062a 0x1fc021813a808b 0x10416581430092) (w 0xc2400181d5052a 0x415b82e70452 0xb9c0f980468083 0xa0c001803500f6)) (q (w 0xcec01482cb035a 0x6640d0811905c6 0xcc11c8165032e 0xb7c009808f0076) (w 0xadc158802f002a 0x53400440298002 0x424088802d007e 0x634158802f056e)))))) (q (q (q (q (w 0xb2c000801505be 0x400a82df021a 0x6bc0db82e2805b 0x204012824b02f6) (w 0xbc15b803b0156 0xb5a01fc0010562 0xb7c01f802d0052 0x6f200ac001002a)) (q (w 0x61c0bb803700de 0x92c15b8045006a 0x444000802504ba 0xa92014c00305ce) (w 0xa416b81550686 0x4c01f80ab0596 0xbc15b803b000e 0x4158802b048a))) (q (q (w 0xa0a003c01505c2 0x28c05580af0072 0x1fc044800f0016 0xac4011821d005e) (w 0x1c16f80eb05c6 0x7c01e400b8002 0x5cc0ad814303b6 0xa0c16b807b02e2)) (q (w 0x42419c81250236 0xb8c0f2800b0306 0xb7c07582fb0082 0x8e400a82e1000e) (w 0xcc1328227047e 0xadc0108023004a 0xca4003c0010562 0xc64003400b82ce)))) (q (q (q (w 0x45c008800d0152 0x64046400b8016 0x13c02a80050062 0x2c4073814d009a) (w 0x400580a900a2 0x1a001c003000e 0x2400b400583ce 0x415b800300f2)) (q (w 0xe0b3800505c6 0x26001805d000d 0xc004807b004d 0x1c0d581148007) (w 0x50c00f40078006 0x494141807b02e6 0x43415b800505c6 0x4165800705be))) (w 0x6c00e40018006 0x80030596 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1778978 : (runProg 5 (evenMask 217) (s1778978,get4 s1778978 0) p1778978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h94 h95 h96 h103 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u104 := (R u40 Z2011 40)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u126 := (R (R (R (R (R Z3225 u94 94) u118 118) u122 122) u125 125) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u97 := (R u114 Z4090 114)
  have u62 := (R (R u114 Z4152 114) u126 126)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s1778978 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3349,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z935,Z3907,Z935,Z935⟩,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z261,Z3575,Z261,Z261⟩,⟨(R (R Z1153 u31 31) u55 55),Z3950,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,(R u40 (R u34 Z1906 34) 40),(R u127 Z2834 127)⟩,⟨⟨(R u15 Z513 15),Z3722,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z4059,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R Z2221 u123 123),(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125)⟩,⟨⟨(R u15 Z631 15),Z3861,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u96 Z1426 96),(R u114 Z4144 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u62 Z2339 62),(R u62 (R Z3201 u61 61) 62)⟩⟩,⟨⟨⟨Z113,Z3462,Z113,Z113⟩,⟨(R (R Z964 u81 81) u84 84),Z3914,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,Z1746,Z2664⟩,⟨⟨(R u39 Z310 39),Z3591,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1179 u95 95),Z3956,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R u40 Z2030 40),(R u127 Z2847 127)⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,⟨(R (R Z1366 u31 31) u59 59),Z4063,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,Z2243,(R u62 Z2977 62)⟩,⟨⟨(R Z694 u16 16),Z3875,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1469 u31 31) u61 61),Z4153,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u127 Z2420 127),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,Z3924,Z1027,Z1027⟩,(R u39 Z1765 39),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z329,Z3620,Z329,Z329⟩,⟨(R u96 Z1216 96),(R u114 Z4027 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R Z2086 u33 33),(R Z2881 u55 55)⟩,⟨⟨Z569,Z3803,Z569,Z569⟩,⟨(R (R Z1392 u95 95) u123 123),Z4120,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R (R Z2297 u47 47) u61 61),(R Z3094 u59 59)⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z3883,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z4159,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3325⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3538,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1064,Z3935,Z1064,Z1064⟩,Z1852,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R Z404 u104 104),Z3684,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1239,Z4045,Z1239,Z1239⟩,(R (R Z2193 u47 47) u59 59),Z2912⟩,⟨⟨(R u15 Z619 15),Z3830,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1402,Z4127,Z1402,Z1402⟩,(R Z2325 u125 125),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3895,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u62 Z1510 62),(R (R Z2616 u55 55) u59 59),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,(R u114 Z3911 114),Z937,Z937⟩,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z306,Z3577,Z306,Z306⟩,⟨(R (R Z1154 u31 31) u55 55),Z3951,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u127 Z2837 127)⟩,⟨⟨(R u15 Z517 15),Z3724,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u18 Z1290 18),Z4060,(R u18 Z1290 18),(R u18 Z1290 18)⟩,Z2223,(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125)⟩,⟨⟨(R u15 Z633 15),Z3866,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u96 Z1427 96),(R u114 Z4146 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u62 Z2349 62),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z3915,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u39 Z1751 39),Z2665⟩,⟨⟨(R u15 Z314 15),Z3595,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1182,Z3957,Z1182,Z1182⟩,Z2064,(R u127 Z2850 127)⟩,⟨⟨(R u15 Z531 15),Z3787,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u114 Z4117 114),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R u112 Z2255 112),(R u62 Z2978 62)⟩,⟨⟨(R u15 Z735 15),Z3880,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1470 u31 31) u61 61),Z4154,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u112 Z2474 112),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,Z3929,Z1038,Z1038⟩,Z1766,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u40 Z363 40),Z3632,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u96 Z1217 96),Z4030,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2102,(R (R (R (R Z2906 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨Z573,Z3806,Z573,Z573⟩,⟨(R (R Z1393 u95 95) u123 123),Z4121,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R (R Z2299 u47 47) u61 61),(R Z3096 u59 59)⟩,⟨⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z3884,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z4162,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R (R u112 (R Z2486 u104 104) 112) u128 128),Z3327⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3540,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1077 18),Z3936,(R u18 Z1077 18),(R u18 Z1077 18)⟩,(R u39 Z1866 39),(R u62 Z2755 62)⟩,⟨⟨(R u65 Z447 65),Z3706,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1251,Z4046,Z1251,Z1251⟩,(R (R Z2195 u47 47) u59 59),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z620 15),Z3835,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1404,Z4128,Z1404,Z1404⟩,Z2329,(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3896,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u62 Z1519 62),(R (R Z2619 u55 55) u59 59),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3397,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z941 u17 17),Z3912,(R Z941 u17 17),(R Z941 u17 17)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2652⟩,⟨⟨(R u15 Z308 15),Z3578,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u114 Z3954 114),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,(R u40 (R u39 Z2021 39) 40),(R u127 Z2841 127)⟩,⟨⟨(R u15 Z518 15),Z3735,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,Z4061,Z1341,Z1341⟩,Z2233,(R (R (R Z2961 u122 122) u123 123) u125 125)⟩,⟨⟨(R u15 Z634 15),Z3873,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1439 96),(R u114 Z4148 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u127 (R u112 Z2411 112) 127),(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z3916,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u39 Z1763 39),Z2700⟩,⟨⟨(R u15 Z317 15),Z3596,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1185,Z3958,Z1185,Z1185⟩,Z2076,(R u40 Z2875 40)⟩,⟨⟨Z542,Z3789,Z542,Z542⟩,⟨(R (R Z1389 u95 95) u123 123),Z4118,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u112 Z2256 112),(R Z3092 u59 59)⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z3881,(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R (R Z1471 u31 31) u61 61),Z4155,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R (R u112 (R Z2482 u104 104) 112) u128 128),(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,(R u114 Z3933 114),Z1039,Z1039⟩,(R (R (R Z1794 u97 97) u100 100) u103 103),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R Z374 u16 16),Z3639,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u96 Z1228 96),Z4034,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R Z2112 u97 97) u106 106),(R (R (R Z2910 u104 104) u116 116) u128 128)⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,⟨Z1394,Z4122,Z1394,Z1394⟩,(R (R Z2300 u47 47) u61 61),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z3885,(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z4163,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,Z2499,Z3328⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3543,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z3937,Z1129,Z1129⟩,Z1872,(R u62 Z2767 62)⟩,⟨⟨(R u65 Z452 65),Z3716,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1256 u17 17),Z4054,(R Z1256 u17 17),(R Z1256 u17 17)⟩,(R (R Z2196 u47 47) u59 59),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u15 Z621 15),Z3837,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1410,Z4129,Z1410,Z1410⟩,(R u62 Z2335 62),(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3900,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,(R u96 Z1649 96),(R (R Z2620 u55 55) u59 59),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3458,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z961,Z3913,Z961,Z961⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2656⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3579,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z1176 u95 95),Z3955,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u40 Z2027 40),(R u127 Z2843 127)⟩,⟨⟨(R u15 Z519 15),Z3756,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1364 u31 31) u59 59),Z4062,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,Z2239,(R u62 Z2966 62)⟩,⟨⟨Z681,Z3874,Z681,Z681⟩,⟨(R (R Z1444 u84 84) u90 90),(R u114 Z4150 114),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u127 (R u112 Z2414 112) 127),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z3918,Z1023,Z1023⟩,(R u39 Z1764 39),Z2719⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3613,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1192,Z3959,Z1192,Z1192⟩,Z2080,(R u40 Z2878 40)⟩,⟨⟨Z547,Z3792,Z547,Z547⟩,⟨(R (R Z1390 u95 95) u123 123),Z4119,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u112 Z2268 112),(R Z3093 u59 59)⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z3882,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1473 u31 31) u61 61),Z4158,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R (R u112 Z2484 112) u128 128),Z3317⟩⟩,⟨⟨⟨Z146,Z3524,Z146,Z146⟩,⟨(R Z1048 u17 17),Z3934,(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R (R (R Z1795 u97 97) u100 100) u103 103),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z400,Z3641,Z400,Z400⟩,⟨Z1235,(R u114 Z4043 114),Z1235,Z1235⟩,Z2174,(R (R (R (R Z2911 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨Z618,Z3829,Z618,Z618⟩,⟨Z1397,(R u114 Z4126 114),Z1397,Z1397⟩,(R (R Z2302 u47 47) u61 61),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3886,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4165,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2597,Z3333⟩⟩,⟨⟨⟨Z249,Z3560,Z249,Z249⟩,⟨(R (R Z1151 u31 31) u55 55),Z3938,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,(R (R (R Z1900 u97 97) u102 102) u103 103),(R u62 Z2768 62)⟩,⟨⟨Z512,Z3719,Z512,Z512⟩,⟨Z1274,(R u114 Z4058 114),Z1274,Z1274⟩,(R Z2219 u123 123),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z622 15),Z3858,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1414,(R u114 Z4142 114),Z1414,Z1414⟩,(R u62 Z2337 62),(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨Z917,Z3902,Z917,Z917⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3341⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1778978 ok1778978)
