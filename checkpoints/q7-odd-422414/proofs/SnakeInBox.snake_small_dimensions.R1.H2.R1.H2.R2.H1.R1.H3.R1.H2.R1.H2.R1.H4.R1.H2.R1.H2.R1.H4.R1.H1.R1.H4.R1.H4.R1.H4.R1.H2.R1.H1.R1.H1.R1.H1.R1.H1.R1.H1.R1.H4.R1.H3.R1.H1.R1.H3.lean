import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s1996125 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66528037642281) (lf 14630559834) (lf 9518817198302440800262)) (node (lf 10773348927599370633250) (lf 8658067521) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1499191) (lf 3187075) (lf 1499191) (lf 1499191)) (node (lf 113813212455051) (lf 13825761358) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 43433863553039) (lf 8855504637150434525356) (lf 131956831289446) (lf 43433863553039)) (node (lf 58827026571307) (lf 3309861) (lf 58827026571307) (lf 58827026571307)) (node (lf 94298575369917379513745432) (lf 100065222246416) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 133055538421906) (lf 113261375242286) (lf 133055538421906) (lf 133055538421906))) (node (node (lf 12282159251) (lf 13577380161132188991536) (lf 12282159251) (lf 12282159251)) (node (lf 26941189349415) (lf 3506491) (lf 26941189349415) (lf 26941189349415)) (node (lf 68723570860085) (lf 12885426200) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 138550679928886) (lf 778331) (lf 778331))) (node (node (lf 1288081172219478030) (lf 16913440996) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1080961229026328720) (lf 3359079) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12953551024) (lf 105563585773596) (lf 12953551024) (lf 12953551024)) (node (lf 2007269) (lf 12885884992) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335435) (lf 59930564976683) (lf 131956025983066) (lf 1335435)) (node (lf 1368103) (lf 3187075) (lf 1368103) (lf 1368103)) (node (lf 1396146124410372118) (lf 3416479) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1679437) (lf 1876131) (lf 1679437) (lf 1679437))) (node (node (lf 113809185431691) (lf 1974447) (lf 131957099724906) (lf 113809185431691)) (node (lf 102815948431499) (lf 3408175) (lf 102815948431499) (lf 102815948431499)) (node (lf 33539064422427) (lf 15369109520) (lf 33539064422427) (lf 33539064422427)) (node (lf 1558297154224275530) (lf 126455514972206) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 6107144219) (lf 1666395641519816786) (lf 6107144219) (lf 6107144219)) (node (lf 1360112928808026126) (lf 3342661) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 106115557187757) (lf 1875992) (lf 106115557187757) (lf 106115557187757)) (node (lf 106994141352965631956762658) (lf 15369453626) (lf 106994141352965631956762658) (lf 106994141352965631956762658))) (node (node (lf 204817) (lf 1693423836756508728) (lf 204817) (lf 204817)) (node (lf 63225878454323) (lf 3457387) (lf 63225878454323) (lf 63225878454323)) (node (lf 680003) (lf 10469810204) (lf 680003) (lf 680003)) (node (lf 1612345848116297798) (lf 1876035) (lf 1612345848116297798) (lf 1612345848116297798)))) (node (node (node (lf 9597689991) (lf 1630361895557480490) (lf 15436914790) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 3449251) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101167352037526) (lf 3408255) (lf 101167352037526) (lf 101167352037526)) (node (lf 1695823) (lf 16107462768) (lf 1695823) (lf 1695823))) (node (node (lf 96766755176584) (lf 1892559) (lf 133057014022256) (lf 96766755176584)) (node (lf 3288703019) (lf 3359031) (lf 3288703019) (lf 3288703019)) (node (lf 1414162721943142426) (lf 9664659472) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794253) (lf 11677925422) (lf 1794253) (lf 1794253))) (node (node (lf 3959644171) (lf 134156727894194) (lf 3959644171) (lf 3959644171)) (node (lf 62126769446959) (lf 3473755) (lf 62126769446959) (lf 62126769446959)) (node (lf 139101174472877) (lf 16241279000) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 133053390143546) (lf 1876069) (lf 1876069))) (node (node (lf 319523) (lf 1711438235534524476) (lf 319523) (lf 319523)) (node (lf 92487031319405306755432466) (lf 3482023) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1867980) (lf 131951865233436) (lf 1867980) (lf 1867980)) (node (lf 15504007367) (lf 983107) (lf 15504007367) (lf 15504007367)))) (node (node (node (lf 13356032135) (lf 68726792478765) (lf 16242221170) (lf 13356032135)) (node (lf 1035923583015338118) (lf 3383707) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66524816023607) (lf 3539327) (lf 66524816023607) (lf 66524816023607)) (node (lf 7583948817) (lf 100067235512366) (lf 7583948817) (lf 7583948817))) (node (node (lf 12013756563) (lf 1974385) (lf 16912449656) (lf 12013756563)) (node (lf 11879686285) (lf 3359035) (lf 11879686285) (lf 11879686285)) (node (lf 103366643826842) (lf 1335320) (lf 103366643826842) (lf 103366643826842)) (node (lf 1679517) (lf 119858981978166) (lf 1679517) (lf 1679517))) (node (node (lf 102814874558603) (lf 68727597867123) (lf 102814874558603) (lf 102814874558603)) (node (lf 132504104607919) (lf 3514795) (lf 132504104607919) (lf 132504104607919)) (node (lf 4362543153) (lf 10940022812) (lf 4362543153) (lf 4362543153)) (node (lf 958565) (lf 119859653066816) (lf 958565) (lf 958565))) (node (node (lf 1368227) (lf 1056863) (lf 1368227) (lf 1368227)) (node (lf 837769598262853778) (lf 3408249) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 13893165191) (lf 11677319203) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 128656685744206) (lf 66528037642343) (lf 66528037642343))))) (node (node (node (node (lf 1138823) (lf 15638249700) (lf 15369715802) (lf 1138823)) (node (lf 1417379) (lf 8658034801) (lf 1417379) (lf 1417379)) (node (lf 1396146674501828646) (lf 3219847) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 129207314784459) (lf 14630469667) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 3154239499) (lf 1974507) (lf 133056342933606) (lf 3154239499)) (node (lf 58827831894059) (lf 3326245) (lf 58827831894059) (lf 58827831894059)) (node (lf 1515702) (lf 102264245534736) (lf 1515702) (lf 1515702)) (node (lf 1728711) (lf 119858445107246) (lf 1728711) (lf 1728711))) (node (node (lf 12282159239) (lf 16175177905) (lf 12282159239) (lf 12282159239)) (node (lf 1360113478899417126) (lf 3522875) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 68723570860077) (lf 13825064984) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 12482797626) (lf 778319) (lf 778319))) (node (node (lf 237593) (lf 1693423836756607080) (lf 237593) (lf 237593)) (node (lf 1466419) (lf 3424615) (lf 1466419) (lf 1466419)) (node (lf 12953518256) (lf 10469531676) (lf 12953518256) (lf 12953518256)) (node (lf 1892455) (lf 138551351017536) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1335443) (lf 1630362445917470794) (lf 133055537627226) (lf 1335443)) (node (lf 30239724216359) (lf 3293443) (lf 30239724216359) (lf 30239724216359)) (node (lf 101717107957911) (lf 3441021) (lf 101717107957911) (lf 101717107957911)) (node (lf 630859) (lf 15435874339) (lf 630859) (lf 630859))) (node (node (lf 113809185431687) (lf 1925351) (lf 133056611369066) (lf 113809185431687)) (node (lf 129205167038635) (lf 3457327) (lf 129205167038635) (lf 129205167038635)) (node (lf 1414163272303001642) (lf 128652524994576) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1558297154224275482) (lf 128654538260526) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 50031738724379) (lf 1666395641519816754) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450033) (lf 3457359) (lf 1450033) (lf 1450033)) (node (lf 106115557187741) (lf 15435874328) (lf 106115557187741) (lf 106115557187741)) (node (lf 1053968771944571042) (lf 126456320278586) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 532505) (lf 2072701) (lf 532505) (lf 532505)) (node (lf 32439284424723) (lf 3375473) (lf 32439284424723) (lf 32439284424723)) (node (lf 811075) (lf 15369207836) (lf 811075) (lf 811075)) (node (lf 1612345848116297766) (lf 15435874371) (lf 1612345848116297766) (lf 1612345848116297766)))) (node (node (node (lf 11208302727) (lf 1062978719843958954) (lf 15705350250) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 3482023) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100617260679318) (lf 3441023) (lf 100617260679318) (lf 100617260679318)) (node (lf 12322848423038629232654) (lf 16241680498) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 3422740499) (lf 1892527) (lf 16107110512) (lf 3422740499)) (node (lf 11879686315) (lf 3424567) (lf 11879686315) (lf 11879686315)) (node (lf 103916399648939) (lf 138548129792016) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072795) (lf 138550143057966) (lf 2072795) (lf 2072795))) (node (node (lf 6107127819) (lf 134156727763122) (lf 6107127819) (lf 6107127819)) (node (lf 62125695688721) (lf 3490139) (lf 62125695688721) (lf 62125695688721)) (node (lf 139101174472861) (lf 983064) (lf 139101174472861) (lf 139101174472861)) (node (lf 827491) (lf 12483231802) (lf 827491) (lf 827491))) (node (node (lf 352291) (lf 1711438235534458940) (lf 352291) (lf 352291)) (node (lf 102816619585683) (lf 3391859) (lf 102816619585683) (lf 102816619585683)) (node (lf 1630279) (lf 133051376877596) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 16912449603) (lf 15504007335) (lf 15504007335)))) (node (node (node (lf 1122438) (lf 68727060930637) (lf 1876088) (lf 1122438)) (node (lf 3825541159) (lf 3522847) (lf 3825541159) (lf 3825541159)) (node (lf 66524279136281) (lf 9663873040) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728595) (lf 102266258800686) (lf 1728595) (lf 1728595))) (node (node (lf 14161436819) (lf 7584194665) (lf 14161436819) (lf 14161436819)) (node (lf 12684992653) (lf 3391803) (lf 12684992653) (lf 12684992653)) (node (lf 102816283967642) (lf 11677319192) (lf 102816283967642) (lf 102816283967642)) (node (lf 2072733) (lf 15369420854) (lf 2072733) (lf 2072733))) (node (node (lf 120409073885339) (lf 68727597867093) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751766673) (lf 3162467) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115557171377) (lf 95667980976156) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876195) (lf 15369502784) (lf 1876195) (lf 1876195))) (node (node (lf 1400995) (lf 25636634718) (lf 1400995) (lf 1400995)) (node (lf 1089973376620322978) (lf 3424633) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15503777927) (lf 12215148598) (lf 15503777927) (lf 15503777927)) (node (lf 66527500755017) (lf 131955220676686) (lf 66527500755017) (lf 66527500755017))))) (node (node (node (node (lf 1204359) (lf 16108036324) (lf 126458467762266) (lf 1204359)) (node (lf 1876141) (lf 8658034753) (lf 1876141) (lf 1876141)) (node (lf 1396146674501828630) (lf 3375485) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 129207314800843) (lf 14631067738) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 3154239495) (lf 1974503) (lf 15436021862) (lf 3154239495)) (node (lf 58827026554891) (lf 3326247) (lf 58827026554891) (lf 58827026554891)) (node (lf 1573049) (lf 113259361976336) (lf 1573049) (lf 1573049)) (node (lf 1728663) (lf 11677769774) (lf 1728663) (lf 1728663))) (node (node (lf 1269787) (lf 132506990739632) (lf 1269787) (lf 1269787)) (node (lf 1360113478899417102) (lf 3547567) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 68723570860061) (lf 14630469656) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859683) (lf 113262180548666) (lf 1859683) (lf 1859683))) (node (node (lf 237585) (lf 13872528070710125199416) (lf 237585) (lf 237585)) (node (lf 32439284441139) (lf 3457383) (lf 32439284441139) (lf 32439284441139)) (node (lf 581699) (lf 113260167282716) (lf 581699) (lf 581699)) (node (lf 57731273482311) (lf 13825065027) (lf 57731273482311) (lf 57731273482311)))) (node (node (node (lf 89070240874630) (lf 1630362445917470762) (lf 14630715482) (lf 89070240874630)) (node (lf 30239724199943) (lf 3350935) (lf 30239724199943) (lf 30239724199943)) (node (lf 101167352135846) (lf 3359103) (lf 101167352135846) (lf 101167352135846)) (node (lf 1679563) (lf 15436374118) (lf 1679563) (lf 1679563))) (node (node (lf 96766755192972) (lf 1925327) (lf 15704457322) (lf 96766755192972)) (node (lf 6862972516324592599178) (lf 3522863) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1414163272303001626) (lf 131951059927056) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1558297154224209946) (lf 131953073193006) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 3959644179) (lf 134706483585203) (lf 3959644179) (lf 3959644179)) (node (lf 62125695688749) (lf 3359067) (lf 62125695688749) (lf 62125695688749)) (node (lf 139101174472891) (lf 15704342552) (lf 139101174472891) (lf 139101174472891)) (node (lf 1089997568963535010) (lf 128655343566906) (lf 1089997568963535010) (lf 1089997568963535010))) (node (node (lf 1946361873) (lf 1711438235534524524) (lf 1946361873) (lf 1946361873)) (node (lf 63225878470707) (lf 3441009) (lf 63225878470707) (lf 63225878470707)) (node (lf 11953940565911115726914) (lf 126454307012636) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 1612345848116068390) (lf 15704342595) (lf 1612345848116068390) (lf 1612345848116068390)))) (node (node (node (lf 11208351879) (lf 1941613) (lf 16107044965) (lf 11208351879)) (node (lf 127005875298439) (lf 3514795) (lf 127005875298439) (lf 127005875298439)) (node (lf 1515577) (lf 3473791) (lf 1515577) (lf 1515577)) (node (lf 113813011087502) (lf 1335416) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 12013707411) (lf 1695919) (lf 138554572243056) (lf 12013707411)) (node (lf 12684992683) (lf 3522871) (lf 12684992683) (lf 12684992683)) (node (lf 846779546229620890) (lf 10469212184) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1794205) (lf 105565330604086) (lf 1794205) (lf 1794205))) (node (node (lf 6107389979) (lf 133605831098546) (lf 6107389979) (lf 6107389979)) (node (lf 106114751783085) (lf 3539291) (lf 106114751783085) (lf 106114751783085)) (node (lf 864795044787617948) (lf 16912449560) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 860261) (lf 138550948364346) (lf 860261) (lf 860261))) (node (node (lf 417827) (lf 16980549821) (lf 417827) (lf 417827)) (node (lf 133603213631667) (lf 3424627) (lf 133603213631667) (lf 133603213631667)) (node (lf 56630151028807) (lf 10469965852) (lf 56630151028807) (lf 56630151028807)) (node (lf 1044962122311188646) (lf 119860592590926) (lf 1044962122311188646) (lf 1044962122311188646)))) (node (node (node (lf 11476885643) (lf 68727060930605) (lf 16913309820) (lf 11476885643)) (node (lf 7046897705) (lf 3178789) (lf 7046897705) (lf 7046897705)) (node (lf 66524816023577) (lf 85771570872336) (lf 66524816023577) (lf 66524816023577)) (node (lf 16309248211) (lf 105564793733166) (lf 16309248211) (lf 16309248211))) (node (node (lf 1220754) (lf 7584194609) (lf 1220754) (lf 1220754)) (node (lf 15906349229) (lf 3440955) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 12214255640) (lf 1548349) (lf 1548349)) (node (lf 138553096503452) (lf 131953610063926) (lf 138553096503452) (lf 138553096503452))) (node (node (lf 846763051944411276) (lf 68727597867061) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 132504104607917) (lf 3309923) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115490054320) (lf 100066027552796) (lf 106115490054320) (lf 106115490054320)) (node (lf 1908965) (lf 128655746220096) (lf 1908965) (lf 1908965))) (node (node (lf 1466531) (lf 8658067577) (lf 1466531) (lf 1466531)) (node (lf 1089973376418857106) (lf 3449251) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1663051) (lf 12483584058) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 13825409102) (lf 66527500754985) (lf 66527500754985))))) (node (node (node (node (lf 1335431) (lf 1925227) (lf 128657491050586) (lf 1335431)) (node (lf 15302230178) (lf 3162371) (lf 15302230178) (lf 15302230178)) (node (lf 1396146674501730326) (lf 3391869) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1053962173263995018) (lf 1876003) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 5301985295) (lf 1974479) (lf 138553901154406) (lf 5301985295)) (node (lf 90068884532266470469812234) (lf 3309867) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1531963) (lf 119856431841296) (lf 1531963) (lf 1531963)) (node (lf 14094483606) (lf 15369355310) (lf 14094483606) (lf 14094483606))) (node (node (lf 3959660571) (lf 1990771) (lf 3959660571) (lf 3959660571)) (node (lf 1360113478899384334) (lf 3293509) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 68723570745373) (lf 827416) (lf 68723570745373) (lf 68723570745373)) (node (lf 63229100089443) (lf 119859250413626) (lf 63229100089443) (lf 63229100089443))) (node (node (lf 532509) (lf 1693423836756607032) (lf 532509) (lf 532509)) (node (lf 63225610018867) (lf 3391851) (lf 63225610018867) (lf 63225610018867)) (node (lf 614467) (lf 119857237147676) (lf 614467) (lf 614467)) (node (lf 57731273482279) (lf 14630469699) (lf 57731273482279) (lf 57731273482279)))) (node (node (node (lf 2617368583) (lf 1630362445917274154) (lf 138553095848026) (lf 2617368583)) (node (lf 56628540203047) (lf 3416479) (lf 56628540203047) (lf 56628540203047)) (node (lf 101167352135830) (lf 3383707) (lf 101167352135830) (lf 101167352135830)) (node (lf 1941709) (lf 15704809578) (lf 1941709) (lf 1941709))) (node (node (lf 96766755192968) (lf 1925295) (lf 138554169589866) (lf 96766755192968)) (node (lf 8633859947400709554314) (lf 3309875) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1414163272302936090) (lf 133050571571216) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 12765570287405265141786) (lf 133052584837166) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 6107127827) (lf 134156727894226) (lf 6107127827) (lf 6107127827)) (node (lf 62125695688745) (lf 3391835) (lf 62125695688745) (lf 62125695688745)) (node (lf 106115557073053) (lf 16107044888) (lf 106115557073053) (lf 106115557073053)) (node (lf 1089999767986790562) (lf 131953878499386) (lf 1089999767986790562) (lf 1089999767986790562))) (node (node (lf 4362313753) (lf 14020102025498824900668) (lf 4362313753) (lf 4362313753)) (node (lf 63225610002451) (lf 3457393) (lf 63225610002451) (lf 63225610002451)) (node (lf 1876173) (lf 128653330300956) (lf 1876173) (lf 1876173)) (node (lf 1612345298024710182) (lf 16107044931) (lf 1612345298024710182) (lf 1612345298024710182)))) (node (node (node (lf 11208417415) (lf 68727060930667) (lf 16108003440) (lf 11208417415)) (node (lf 819750800901554310) (lf 3547567) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 35737953558553) (lf 3506559) (lf 35737953558553) (lf 35737953558553)) (node (lf 7583948873) (lf 16912769148) (lf 7583948873) (lf 7583948873))) (node (node (lf 12013723795) (lf 1080992568866095278) (lf 16241328242) (lf 12013723795)) (node (lf 12685025453) (lf 3211577) (lf 12685025453) (lf 12685025453)) (node (lf 103366643826858) (lf 286744) (lf 103366643826858) (lf 103366643826858)) (node (lf 2072781) (lf 12214362166) (lf 2072781) (lf 2072781))) (node (node (lf 102814874558611) (lf 2007157) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751783057) (lf 3318163) (lf 106114751783057) (lf 106114751783057)) (node (lf 1135011022429847708) (lf 10469269532) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 893029) (lf 113262583201856) (lf 893029) (lf 893029))) (node (node (lf 811043) (lf 139104597409980) (lf 811043) (lf 811043)) (node (lf 133602945163411) (lf 3375481) (lf 133602945163411) (lf 133602945163411)) (node (lf 56630151012359) (lf 138548935098396) (lf 56630151012359) (lf 56630151012359)) (node (lf 1908841) (lf 15369617486) (lf 1908841) (lf 1908841)))) (node (node (node (lf 3154255887) (lf 130307900154029) (lf 128658296356966) (lf 3154255887)) (node (lf 1400875) (lf 3195173) (lf 1400875) (lf 1400875)) (node (lf 66524279021593) (lf 10939924496) (lf 66524279021593) (lf 66524279021593)) (node (lf 16309182611) (lf 11677491246) (lf 16309182611) (lf 16309182611))) (node (node (lf 3691192343) (lf 7584161841) (lf 3691192343) (lf 3691192343)) (node (lf 1433647) (lf 3473723) (lf 1433647) (lf 1433647)) (node (lf 68723839311931) (lf 12482723864) (lf 68723839311931) (lf 68723839311931)) (node (lf 6376087631) (lf 12214796342) (lf 6376087631) (lf 6376087631))) (node (node (lf 1812127759) (lf 16443654372) (lf 1812127759) (lf 1812127759)) (node (lf 132504104607889) (lf 3342691) (lf 132504104607889) (lf 132504104607889)) (node (lf 12953551032) (lf 102265050841116) (lf 12953551032) (lf 12953551032)) (node (lf 1941733) (lf 131954281152576) (lf 1941733) (lf 1941733))) (node (node (lf 1859747) (lf 8658067569) (lf 1859747) (lf 1859747)) (node (lf 7852171315) (lf 3473785) (lf 7852171315) (lf 7852171315)) (node (lf 58829979639883) (lf 12886237248) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 138552290541646) (lf 66528037642313) (lf 66528037642313))))))
set_option maxRecDepth 65536 in
private def p1996125 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea170c30f05c1 0xbf4176443b85fa 0x7e413142ed85f6 0xa64186827a85f7) (w 0x10fe187830c887b 0xbec0f482e105ed 0xc3c15c42e183f2 0xb1c16b82a08883)) (q (w 0xb92221c16d0102 0x10fc17b42e58526 0xbec222c27b087f 0xa6e14b829a888f) (w 0x4da224c08f0185 0xc5c13d444b81ea 0x113605180c4862f 0x9ba227c1190205))) (q (q (w 0x114613e825d0282 0x114e06782010481 0xbb613482ed0481 0x115613e821703f2) (w 0xaca165c2f10595 0xc3c16642918522 0xa5614a82c08567 0xb4a160c3090575)) (q (w 0xe140064295852a 0xace1598304870b 0x3222bc3970019 0xdf4006437f86fe) (w 0x58c05b815686fb 0xa34164445982be 0x116e189827a8593 0xaaa22ec1b702e1)))) (q (q (q (w 0x55413b445f8526 0x55604281df03c2 0xac21c4c3890019 0xdec00642b1861e) (w 0xaac178831486f7 0x118606382ab84f6 0xc1a156c2970559 0x35404344638612)) (q (w 0x119620e83970766 0x119e03d807d026d 0x11a60ef81e104ed 0x21a233c467010e) (w 0xa8a1cbc41d072e 0x942146c081051a 0xc2416742a383c2 0xa0413e83e088d7))) (q (q (w 0x11be06e816088db 0x704206447182a2 0xe061c0800c88e7 0x11d60ed81e1049d) (w 0xbba04cc0790131 0x28c09742ef8526 0xbf417a4477828a 0x11e617b826885eb)) (q (w 0x414e8301050d 0x29605080a50102 0x322179c30905e5 0xa1c000447b8146) (w 0xc2415442878512 0xd4a23ec2bb0513 0xec208bc1170232 0xb0a23fc3d30146))))) (q (q (q (q (w 0x9641384297852e 0x1fc0ed81cc8587 0x11062208304839b 0x11e2240c21504dd) (w 0xbc4174447983f2 0x83a241c2bf05e3 0x120c09744858146 0xc241734483841e)) (q (w 0xa2614482e6890f 0x9ca173c08f0205 0x46c1f04489842e 0x122e17e82e287c3) (w 0xf64246c1b102e1 0x652247c3db0382 0x69a00cc0150032 0x79c106449182f2))) (q (q (w 0xaa417482410186 0xa64147829305d6 0x4bc15c82bb057e 0x28c13c8145042e) (w 0xa4e178820e851f 0x32154c0990225 0x32c0b142b98672 0xa6418282728577)) (q (w 0x9d613a82608533 0x942174c12302bd 0x3d40894339838a 0x8b40c681868927) (w 0x4ee07a813a830f 0x12560b180b702bd 0x99a0e5c1db0395 0x96424bc27b087e)))) (q (q (q (w 0x6a423583108933 0x93412f449b84f6 0x6a414c82cc849b 0x97e10b820a8353) (w 0xa660bf80490359 0xb3618d80650669 0xc401680110035 0x6e188827a8023)) (q (w 0x9bc016c3070612 0x1276016826c8063 0xc4224fc14b02bd 0x9ec13983070612) (w 0x128614b8318860f 0xad2251c27b0262 0x41418c82b5858a 0x514183410584f6))) (q (q (w 0xc1e0a2812c858b 0x262252c11502c5 0x5e086810f002e 0x9a2087c31504f5) (w 0x111608d8315888a 0x4c2253c3a702e1 0x6c41d144a980aa 0x12b602a81ac8957)) (q (w 0x9ea163c2c702d9 0x10fc13444af8382 0x93a21fc11b095e 0xbec0f48257038a) (w 0xc3c17e82f705c6 0x7e4141830d0626 0x12ce130824e8963 0xec414184b104f5)))))) (q (q (q (q (q (w 0xa92258c3a9075a 0x2440b6c16d0592 0x9a40f5825b023e 0xbf417b82e305f6) (w 0x12bc1868313061e 0xe941bc839f087e 0x7141d881f90506 0x5dc1d3826b0966)) (q (w 0xeb40df84b102ea 0xe8419d84ab0752 0xe9c0b88189045a 0xecc1d3845c8123) (w 0x2461118091023f 0x9ea0bac2d905a5 0x4b6096826b8942 0x6aa048c22b0121))) (q (q (w 0xc2416780498092 0xd6c0cd827b0622 0x6fc1d381710372 0x24411683a10746) (w 0xec2048c091033a 0xeb404882a58506 0x1fc0e540918446 0x3f603e80fc8397)) (q (w 0x73a03cc079012d 0x1ec056409780fe 0x2be03d80ae815b 0x3e207dc07d01f5) (w 0x78413040f980fa 0x8860ef8220839f 0x80a102c1dd0409 0x784126420383ba)))) (q (q (q (w 0x98614182fa849b 0x3c2053c073014d 0x1c4049407580ea 0x24e03b81c880e3) (w 0xb82078c28308a5 0x1cc05241c98506 0x1e003808680e7 0x202000c28b0001)) (q (w 0xa7c04040a5853a 0x20615080808517 0xb6a13dc31904f5 0xc0c145429d8602) (w 0x616b80008517 0x3214fc2d7058d 0x1ec006407f80fe 0x1f603e800c80f7))) (q (q (w 0x32041c0830019 0xe4c00642a1871a 0xb261c8800c858f 0x32167c3590019) (w 0xe3c00642d3872a 0x3618f800c85af 0x21a004c009010d 0x5ac049400b8016)) (q (w 0x76c04b408783a6 0x25e0f082748127 0xc1a13ac14d08cd 0x1c03e42d98096) (w 0x6e41ad407d8012 0x6c16082d905b7 0x46c01f81048583 0xb8e0e083a285c3))))) (q (q (q (q (w 0x38c07a82e10731 0xb040db83b285c3 0xcec17182e10736 0x72c12880e30746) (w 0xb061d884a70122 0x126a170c46b0035 0x11741d942fb82fe 0xb041d883a704fa)) (q (w 0x7ec0fe84428583 0x7600e80ae85fb 0xe9c057c45d039d 0x6c425342c18582) (w 0x8c41d042c18582 0x9cc15981ac8603 0x582159c1450096 0xb8414c4303829e))) (q (q (w 0x58406d801c85c3 0xb6a183c1370272 0x24425383ab05c2 0x94a048c2c10602) (w 0x38c19c42db8336 0x129c04884aa85c3 0xc060bd81a68123 0x129c04881b105c5)) (q (w 0xa9411283ac8123 0x582048c0910582 0xb0606582a5827a 0x6a610b817f0351) (w 0xc2184c0cb0949 0x86c2214031842e 0x2dc070421b843a 0x57a10ec16302be)))) (q (q (q (w 0x5240b0430d827a 0xc341ce430f81ba 0x118c08a811d04e2 0xcec12c801b0932) (w 0x47c1d88091075e 0x9b610b826c8623 0x58a189c0df02c1 0x10c180431981be)) (q (w 0x9b612c826c8603 0x92218fc22b0399 0x4da124c45b05ea 0x4e219cc0f50156) (w 0x3d400b435981ea 0x5600a807886b7 0x11e21bcc1150205 0xa54097438d887a))) (q (q (w 0xe3e071810c852b 0x47c188827d0761 0xc4614b812e823f 0x86e12e825b0435) (w 0x9ca1c8c11d077d 0x14c0004393828a 0x6e40b8404f809e 0x2c004837a872b)) (q (w 0xdee1dd80070776 0x12221ccc0db0605 0xe6e0a284770882 0xae0bc802b0329) (w 0x9040f580c10419 0x9e417782e505e2 0x5e610c826e8183 0x4ba137c19d04a9))))))) (q (q (q (q (q (q (w 0xa24107412f88fa 0xe7606983228513 0x40a1d0c2ad0185 0x2241c743a581da) (w 0xab414b80c30256 0x3940a0812a871f 0xea60e3824a8283 0xeae1e281990645)) (q (w 0xeb6013801f0649 0x1182155c2ab0191 0xb9c08f43af811e 0x2400382c685cf) (w 0x35400342c78832 0x24003837c8767 0xdfa1bec00b0792 0xf6c00380090016))) (q (q (w 0x10fe0e7825086ff 0xaca220c1990591 0xb7c04342b382fe 0x90c13b428d851a) (w 0x8860c782208487 0xca216dc25705b5 0x9da16fc3f70332 0x7e412042218442)) (q (w 0x914112820288a7 0x11860bf81ac8407 0x3f2233c0a30419 0xde088810d006e) (w 0x1f223cc1c10959 0x9f4161407d8016 0x11f613f84888587 0x12214cc1bf0531)))) (q (q (q (w 0x11d425940498382 0xe6e13f839a8913 0x1262223c283088d 0x75c10d449984fa) (w 0x86e0ea82fc83af 0xbea136c28304d9 0xf241be42fb837e 0xdf60e381ea85fb)) (q (w 0x3f607e80050131 0xff424dc1990661 0xa2c15b81208943 0x109c0fc84388243) (w 0x108c0fc84368517 0x2400582a0856f 0xb4a1d9c0d50766 0x106c00380090016))) (q (q (w 0x4e2252c0d50847 0x3d421f401d803a 0x12ae0a380808273 0x106c20c82590839) (w 0x115c12c82c6895b 0x1c004800b05a6 0x2c03f42d3895a 0x1fe0ed80070012)) (q (w 0x84a22bc19d049d 0x15c09a431f863e 0xb416140578296 0xb6c138402d84fa) (w 0x10f40ba83050356 0xd242464135862e 0x6ac0e083448357 0x2400582b88357))))) (q (q (q (q (w 0xae61a480070692 0x2c004800705ad 0x1c03d42c38826 0x1fc21f407b8016) (w 0x24003838085af 0xd9a16dc3f70016 0xa2422644af808e 0xab422642898146)) (q (w 0x120e05184828963 0x32257c055095d 0x1c15044b38012 0x1044150c0090016) (w 0xb1e00582c6896b 0x9ea1d0c3a104f5 0x9fc08744b18962 0x7ac12b82e0896f))) (q (q (w 0xa442458265089e 0x8c00042658876 0x8e10b84668003 0x112a170c0d702c1) (w 0x582054c1490152 0xa540d6444b81b6 0x96412e828c852b 0x314007807088cf)) (q (w 0x5f423c400f8186 0x30e178820c80e3 0x12da028c051050d 0x9ea061c2170186) (w 0x8240d640c58622 0xbbc25b417d84e6 0x82605c805c835b 0x422106c17f0905)))) (q (q (q (w 0x14202fc0c900be 0x23404580a5009a 0x4ac0a0805f0286 0xa5c15a82ad0946) (w 0x94000404d84f6 0x9604382dd0003 0x1132028c1c70185 0x5fc242401f803e)) (q (w 0x28c097844c80bf 0xa7c15780748117 0x45c1c8833c80eb 0x45c1f08340811b) (w 0x1ee004807a8187 0xb1a00ec01d026d 0x38c09640c98832 0xfd402583648213))) (q (q (w 0x7640ea8262822f 0x1c00584b2825b 0x4de23f842c825f 0xde20a0c0890741) (w 0x2c16741d581c6 0xb22143c009000e 0xabe00480070016 0x10041c183e70885)) (q (w 0xb2605184a8858f 0x11da167c30d04e1 0x10e41ba82dd808e 0xe741e7431187a6) (w 0xfec069832486f3 0xe0e0cc8332864b 0x112a1c8c14b02c1 0x36c211439d8292)))))) (q (q (q (q (q (w 0x1c1c243e182c2 0xaba004c00b0012 0x100c004400b882e 0x4be194812e8013) (w 0xabe06d80df0015 0xd54194c06306ed 0x100624c80c887f7 0xe5c03f84230272)) (q (w 0xf402e4443822a 0x1760a78008807b 0x94a19cc1490671 0x82223bc19d039e) (w 0x1f416b4209829e 0x4e40f981ca88f3 0x100421141f38926 0xc442164401872e))) (q (q (w 0x10d424c84308623 0xf54051842e8863 0x4dc028843288ff 0x10e421b8425085a) (w 0x10c6218843280a3 0x1e03e80070551 0xb0c06580a30281 0x9ac188414185fa)) (q (w 0x5c07e803684d7 0xaa610b849c81fb 0x1042188c36b050d 0x52414343a98752) (w 0x1022143c36b02be 0x17c1b2443788fa 0x11e2242c36706de 0x11ba041c3890106)))) (q (q (q (w 0x10441d94389829e 0x114e14184528767 0x118203bc07708cd 0x76403b41bf837e) (w 0x32416983a880ef 0x766071807d0586 0x5841d4c13d0059 0x12c1bb44618196)) (q (w 0x15e079805688cf 0x3ce18a84990515 0x11be198806906a5 0xcaa251c06906a9) (w 0xdca254c34d00d2 0xc721a8c35100c6 0x18c188431d80d2 0x128c19944b38572))) (q (q (w 0x12e602a808a8947 0xae225dc06306e1 0x52421144bd80c6 0x108a260c3e1097f) (w 0xc72261c3750732 0xd3a166c2cd00c6 0x5b218ec32d00d2 0x83c007818b02d6)) (q (w 0x96c10b80a30046 0xa2c10081f903fe 0xbdc18a8497025a 0x117c00d8487087a) (w 0x85c229400f821e 0x11440e9828c82db 0x62e10b802301e2 0x47a008c0bb0021))))) (q (q (q (q (w 0x3cc15b40bb8466 0x74e21880f3862a 0x11f2146c229023d 0xbe40b08463027a) (w 0x7e422a82690196 0x58c06a800a856f 0x114625d834e85f3 0x88c22ac1cb0271)) (q (w 0xd4c03183748977 0x131e08a81d2898b 0xc616182d30061 0x57c0a584bd050d) (w 0x1a41984287892a 0x13260e9846e897b 0x56c26481d307c1 0x110a0adc287022a))) (q (q (w 0xa1c0ad81610292 0x115419c82d682b7 0x10ca0adc15b01ea 0x5b400541d38942) (w 0x35406583b30586 0x2fc232800b035a 0x56c07e816d81aa 0x66411a83fc835b)) (q (w 0x35c0d684330662 0x131c0b1815b01fa 0x6b42528050835b 0xc0c1ba405182b6) (w 0x10f418282170726 0x10cc1e9842d0846 0x56c02881ad0872 0x85c15d845280a3)))) (q (q (q (w 0xaec186838e835b 0x55a143c3d508fe 0x57c05b81710372 0xa1c0d681630826) (w 0x6b621e82eb04f6 0x6b408f816d02c5 0x50c1c741ad82b6 0x47a0c5c0a30316)) (q (w 0x91c065818b0766 0xbc418281630716 0x12dc13d843d05de 0x6b421383cb083e) (w 0xe3a0c5c05102b6 0x5b408f830d0146 0xf3c13d84290196 0x62e0ad818b02c6))) (q (q (w 0xe341e5800f083d 0x56c080816d023e 0x3e0c580cb022a 0x4060c581150719) (w 0xdb40b0814f0541 0x85c21e83050726 0x109c20883cb083e 0x3e007815b0202)) (q (w 0x312080c1cf08ad 0x404204804b02fa 0xc142148435028a 0x40600d846b087a) (w 0x32c06a801f023d 0x53c1cc832d02c2 0x9ec156810106e2 0x3c21483cf0016)))))))) (q (q (q (q (q (q (q (w 0x3e028815b0396 0xe8200fc39306e9 0x47c09b802303ce 0x58406580d50482) (w 0xc1400f8423029e 0x12dc21e82ef05e2 0x10cc216821707a6 0x56c00784250872)) (q (w 0x7e0ad8458801f 0xe341e54051898e 0x75c1c94101822a 0xc5424b820103fe) (w 0xfac1b6843d060a 0x454080838d0716 0xb62080c15b003e 0x1024025813501c6))) (q (q (w 0x51413d8297091a 0x40420b83cf06e2 0x109a028c15b00a2 0x4540288435071a) (w 0xb4064401f803e 0x7c0af813d029e 0xb408a80f2805b 0x56c17c80fc805b)) (q (w 0xe5a016c02d098e 0x9a2028c15f029e 0x10f417b8051022a 0x7c01684350516) (w 0x100c0388212805b 0x6d40dc817103b6 0x11ac229809f042a 0x9ec00d82ef071e)))) (q (q (q (w 0x32c0af813d096e 0x47c17e84b502c6 0x1c6034832c80a3 0x125402882af0639) (w 0x10441ca405182c6 0x1c204fc115071a 0x27c005834f0732 0x3c117801f00a2)) (q (w 0xe641c1405182b6 0x107421a83ff08f2 0x7c016822d00a2 0x7e262800f801e) (w 0x108c1a983990979 0x20a007c00f003e 0x10421f807f0152 0x8ac07a81f30086))) (q (q (w 0x93c0f881a6803f 0x67423b81cf0216 0x2dc09e8030805b 0x3c115815f02c6) (w 0x58c157821c8063 0x10401883968083 0xc60af8163016e 0x454166839d0801)) (q (w 0x9c04540318062 0xb6c17e8145008e 0x32c06d83110586 0x58400881568083) (w 0x8c4020c11f0082 0x36c15280c480a3 0xddc23f8397008e 0x3c166805107aa))))) (q (q (q (q (w 0x3c1158031023e 0xb3402083fa8063 0xc4115801f0462 0xc60078233001e) (w 0xc0400684410701 0xf402d80590342 0x38405c80b300ae 0x1002006c14b02c2)) (q (w 0x57c08a800d0732 0x3c00f814b0462 0x12c4254400d8062 0xcba00fc3ad0756) (w 0x47c00f846101a6 0xccc06984b0803f 0x10c400f842f07aa 0x45408f8231075a))) (q (q (w 0x8ac007800d043a 0x50401b401f801e 0x454200403782c6 0x3408f8037007b) (w 0x8ac018801f0732 0x2141ca401f801e 0x12e4161403781c2 0x10609e814f00ba)) (q (w 0xeac020803702c1 0x874118802d075a 0xde08f800f0456 0x4f410b80550419) (w 0x34c0b0832b064e 0xdc0658379064a 0x8ac10e8231005a 0xc74251811f001e)))) (q (q (q (w 0x9c0da8040806f 0x58c06582fd05b6 0xa22020c39902be 0x1540bf84830582) (w 0xb6c0048217004e 0xbf400583970586 0xe641188041005a 0x47c00f822b006e)) (q (w 0x8cc018800f001a 0x13040e9400d801e 0x11c1cd401f8462 0xff40cc83310986) (w 0xec4219842d0462 0x8ac21c801f07a6 0x3c119800d001e 0xf40ec8016801b))) (q (q (w 0x88c187801b05e6 0xb74215400f801a 0xc4a00bc37307a2 0x47c00b82cd0752) (w 0x34111827b052e 0x3f200bc3fb001e 0x5c1c4800f007a 0xc3c211400f801a)) (q (w 0x7e111826a802f 0x5c00f83890845 0x894006800f0762 0x2f40ab400f801a) (w 0xb3418980df0406 0x5e007800d0976 0xb2400fc0e3087d 0x1f2016c27b052e)))))) (q (q (q (q (q (w 0x674137803188ea 0xbf4161802d0012 0x72c08f80170712 0x3400782230976) (w 0x34114800d044a 0x884042845c801b 0xb3406d84b2801f 0x340b081bb002f)) (q (w 0x54c0a884b2805b 0x112a016c00d005a 0x264249403782a2 0x7040e183f4807b) (w 0x115c0d981ce8083 0x85c06082fe808f 0x12b40fc8261038e 0x104c20c8417083a))) (q (q (w 0x5c4253841b0822 0x15e0e183f680a3 0x6c40284059891a 0x8d40d981cb008e) (w 0x89c02c404780b2 0x8941024047808e 0x5ec0ce809303ea 0x11e02380950602)) (q (w 0x6c4028c47502e1 0x614109405b833a 0x2140ef8057015a 0x16c0e68003091a) (w 0x8b402b405d808e 0x87c18f405782e2 0x5bc00340718156 0x17402b818300e2)))) (q (q (q (w 0x8bc021804700b6 0x11e023822b008e 0xa3a007c151001d 0x103c19380d3095e) (w 0x102420383c706ce 0x70420240578382 0x15c0c3802a80bb 0x93400381b9001e)) (q (w 0x11c02e80030226 0x10c0b880910922 0x3e0e0840e800f 0x1c00cc1870031) (w 0x442003c0470006 0x1c00c8043024a 0xe11a80470006 0x72c001845d0271))) (q (q (w 0x10400284910342 0x100a001c043008e 0x11c00180058382 0x1e11680408007) (w 0x102001c003008e 0xc0238019844e 0x11c11880408007 0x7041c240038006)) (q (w 0x10e0e084088057 0x6dc0b881a508e9 0x1c60d28488808f 0x1c2003c0070395) (w 0x11e02d8007008e 0x7140b981c908e5 0x94c12a81a704ae 0x1172038c0f7033e))))) (q (q (q (q (w 0x6e402b4083800a 0xa401e808305c6 0x6040d18195046a 0x1c4015800502e2) (w 0x16c023805d0086 0x2bc12740038006 0x16c002822d0006 0x16c020805b000e)) (q (w 0xc2c21d82628007 0x102a003c1f904f2 0x70420340298382 0x1e003826c8057) (w 0x104c20e84ad0836 0x5c420884170832 0x6c40d98003007b 0x1e12c8006808f))) (q (q (w 0x11e023822d00b1 0x1c00740578106 0x10c02e847300ae 0x11c01580030052) (w 0x89c0238041045a 0xc02c80408007 0x10402c80038462 0x7041dc40038006)) (q (w 0x6cc01e40038006 0x89c118822d0362 0x674028400780b2 0x64003c1b1000e) (w 0xadc068848e8033 0x85c0d5811b05da 0x10c0fc800304f2 0x3a001c00708e6)))) (q (q (q (w 0x174171800308ba 0x10400c8231046a 0x8b4003802b000a 0x58a001c0070082) (w 0x105c0b840058246 0x3e001843c800f 0x10d200cc0c30769 0x103a014c28304fa)) (q (w 0xae21783ff037e 0x101a01ec467081d 0x9fc1594041886e 0xf741eb83e3042e) (w 0xc1ef836107b2 0x9f413f84328087 0x1460018316808f 0xe541a1806f06c9))) (q (q (w 0xa5202bc3f707ae 0x166001817f00aa 0x16e1b080630681 0xcd202ec06706dd) (w 0x514062407180d6 0xd9408b80a304fa 0xc1fc83ff07fa 0x12c0a282948107)) (q (w 0x11141ae408b8006 0x24e0018375066a 0xb12045c17f0115 0x11c2048367042e) (w 0x4a423e40958006 0x5d4182820f037e 0x12dc18b843d05e2 0x5fc001821704fe))))))) (q (q (q (q (q (q (w 0xc08481348133 0x1660518058813f 0xbea02ec13f00ba 0x4fc04f40a98336) (w 0x23c15540ab80aa 0x2641b740ad8006 0xc0d4409986e2 0x17602e80ba815f)) (q (w 0x27e0a2804b013d 0x10e2059c1db087d 0x17402140b78052 0xc1158057044a) (w 0xf6403783668087 0x10e0218057868a 0x104c0578225082d 0xf6c115819b027e))) (q (q (w 0xe5420183f708ea 0xd82021c46d0086 0x1c202ec46d013e 0x2ac02e407180ce) (w 0x105a02bc05708da 0xbec1c684130446 0x10441a4819b023a 0xfdc23a841b07b6)) (q (w 0x10c02b83950806 0x262021c00308da 0x15e1128047013e 0x15c20382250129) (w 0x8cc08f822b0106 0xb407c40578006 0x2cc0cf827d00bb 0x20e00184750836)))) (q (q (q (w 0xff41b2827d013d 0x864242409587ea 0x88c10d811f06de 0xdc412e825b0452) (w 0xbdc08d81f904ce 0xcd41ae8093090e 0xdd41b6835706c6 0xb404f801b087a)) (q (w 0x22c21640938006 0x8a4111813706ea 0x49c049804704fa 0x864203408b812a) (w 0x7ec20482c70446 0xe3412e825b03fa 0x46c1c9827104d2 0x10f41dc846305ee))) (q (q (w 0x9f40a2802d0036 0x10341a28367080a 0x5c402b81890116 0x49c0218083072a) (w 0x5fc12f40438006 0x1be037837680af 0x84409881c5003d 0x49c114811f08fe)) (q (w 0x20e001842f007a 0xbc404180290035 0xb54168846b052e 0xffc217802b02fe) (w 0xc01e8439081e 0xe3408d83c08057 0x109c0148435005a 0xf8c015822b0446))))) (q (q (q (q (w 0xe5421c835500de 0xa60018043083a 0xae0e580a90911 0x5fc051813d0529) (w 0xdac20982770096 0xc0ef840307ee 0x9440cf805c807b 0x76c23a841b0506)) (q (w 0xc0db845d000e 0x10b41418428800f 0x1c0f081708087 0xa0c24d4007836e) (w 0x49c0aa845c80bb 0x2a4209406f8052 0x1ba041c3f708ea 0xf2037c0290376))) (q (q (w 0x8a408f845d03c2 0xa40dd80030052 0xa40378127000e 0xf41118006807b) (w 0x1e014806f024e 0x11b421c828507c5 0xf6038805a8053 0x1241b282fb06dd)) (q (w 0x126001801b08d6 0x80c02dc0df0599 0x1be01e81bd031e 0xd0a023c047016d) (w 0xdba038c36500c6 0x1c402b834d00c6 0xc00d848708a2 0xddc14c842e80e3)))) (q (q (q (w 0x714038408b87fe 0x22c024819b0912 0xc023801b08d6 0x65c163404980de) (w 0x96c0788041028e 0x624175830504ba 0x6f410b843d0552 0x89411984090122)) (q (w 0x103413e840706ce 0x80a037c003081e 0x24401383af0196 0x9f400683b90452) (w 0x63c202840f081a 0x1241fa806f037a 0xb82038c003007a 0x6640208327027a))) (q (q (w 0x102411b843d060a 0x103413e806f00e2 0xf402483f5081e 0x18c19f40418006) (w 0x96c03a404986be 0x41c0fd80ff0066 0x23c18a82e7092e 0xd3c21083bd0236)) (q (w 0xad4219841507de 0x9ca019c00304f6 0x96c0eb829f0956 0xdb40ff820104ba) (w 0xc5424b83eb0716 0xbdc0968305071a 0x942037c003087a 0x25c03f82130266)))))) (q (q (q (q (q (w 0x1bc08a815f092a 0xfec11782470066 0x2440c48007098a 0x6f40c6818f045e) (w 0x1240018047001a 0x8ac01e8223000e 0xa041ec400d8082 0x20c1ca4033881e)) (q (w 0x126014800d0083 0x23c148801f089d 0xe8c09c83b908b6 0xf641e3840d0452) (w 0x1240018033080a 0x7e00382250396 0xf4c13e82250055 0x1c1e283cd07aa))) (q (q (w 0x89422a82e88057 0x7c01580338296 0xcc1e3402b801a 0x3400f80070056) (w 0xae2018394803f 0x7c00680470081 0x8bc00fc00d0056 0xce1ca800c8057)) (q (w 0x7a020c0070792 0x46413240498446 0xf6c08a849e80df 0x116c148806f0206) (w 0x2cc0fc808f01c6 0x10441dd83a70836 0x7c1158033082e 0x11c006802b0082)))) (q (q (q (w 0xe5200fc0030092 0x3400f80f50166 0xf2422e400d8082 0x1e003800d003f) (w 0xdaa015c00308b5 0xce006845d00ce 0x3401983db08b9 0x1172019c00d0376)) (q (w 0xcc020c14d08d2 0x182003c00d000e 0xc0d7400d8006 0x12600181928067) (w 0x412030c0030931 0xc24b40678006 0x1c6001827a80df 0x43a00dc0030035))) (q (q (w 0xc08f40758006 0x22e00182488107 0x1272048c003088d 0xc14a40938006) (w 0x136001804c812b 0xe3204cc003075d 0xc154409f8006 0x2ae001828c8153)) (q (w 0xca001c0030059 0x10641ca402d808a 0x3414d8070808b 0x1160228350801b) (w 0x2be211828506fd 0x2ba00cc08d0031 0xa6014845d010a 0x2360bf829300e9))))) (q (q (q (q (w 0x1172049c2590125 0xfb2057c047082e 0x2ce0b3816b0416 0x58a024c0270091) (w 0xa0c21140b781ae 0x11c01b800b8016 0x11ba05dc0030173 0x2ec001831d0506)) (q (w 0x30613e83968177 0x89c05d40c38846 0x2ec23882da818b 0x9f41fe40bb818a) (w 0x31405d83ff0006 0x30606084be8177 0x2d403d807f0545 0x1ee1ac80f50276))) (q (q (w 0xf203fc0b90051 0x5340604017802e 0x2a613f80a8816b 0x27a05ac0b50051) (w 0x9f4049409f8506 0x2e60a181788127 0x5c2060c0dd0185 0x6cc13e81b1083a)) (q (w 0x106c0b840c58006 0x2ba062c1b1018a 0xa0c196405d80ba 0x16416140af8662) (w 0xc05a82fd0446 0x24189813d0176 0xc4c00880ab018a 0x2f4101405981be)))) (q (q (q (w 0xf52055c0dd02c2 0xae205ec3d304fa 0x2ac02c812f00d2 0xdd4141837080b3) (w 0xc03f805c8157 0x2ba001c0bb00b2 0x7aa01bc03708e2 0x29a02cc09d0136)) (q (w 0x14c0278055054e 0x2b404c800d0162 0xce02a8032801b 0x13e1a4806306d5) (w 0x28c22684490049 0x40568086804b 0x33c0528081053a 0x28c0118025019a))) (q (q (w 0x8e11683428003 0xd0a012c34908b9 0x58c1a04053844e 0x32c11a808301a2) (w 0x85c04f8241022a 0xbac029834f03f2 0x941aa827d001e 0xd4c1a5834d0686)) (q (w 0x8e01183430462 0x12340118191000d 0x96404840538692 0x11402ac45d06aa) (w 0xd2c02983530692 0x14c111834e80a7 0x1dc05440538456 0x3c402b808d0142))))))))) (q (q (q (q (q (q (w 0xbc400782eb042e 0xd1202bc28300ea 0x15e1a48057091a 0xd2402b845d06a9) (w 0xd4c1a7833b069a 0x14c0f18233044a 0x115c00340578046 0x24402ec257000f)) (q (w 0x14c0e580230322 0xd3c02b834b06a6 0xd3c1a4805480ef 0xd2c03b804506a6) (w 0x4fc138405580ae 0x3b4074812100ef 0xbd405c80590496 0x3c01583050916))) (q (q (w 0xd5413e806104b2 0xcdc02281c708ba 0xd4c1a58349068e 0x18613e807680b3) (w 0xd041a9827d059d 0xc14037811500c2 0xd4c19f827d001e 0x72c0c8835500ba)) (q (w 0x8c02b833f00b2 0xd2422e8053069a 0x2240ac80c680b3 0x92c071810d004e) (w 0x4541ad8045038e 0xac03782ad05ea 0xd341a5833b00e2 0xd041a9835504fa)))) (q (q (q (w 0x64037405d8452 0xd4c1aa827d00ba 0xcec01080988033 0xc19e80cb01b2) (w 0x91409e84808043 0x7dc18d802102ba 0xc1408a82630632 0x64007806f05ee)) (q (w 0x15402b834b0046 0xd5413e805300b2 0x11200cc353004a 0x6412b8259000e) (w 0x15c0e5802506aa 0xd4c011819100a6 0x6611a8082800f 0xbc413b821500bd))) (q (q (w 0x6fc04a82d1027a 0x132010c0a302fe 0x3ac00040238146 0xab417880ed01ca) (w 0x603880750046 0x9f423f841308b9 0xb0a011c0bf026e 0xa42148023061e)) (q (w 0x8c11c80428047 0x8c051801e8047 0x30a00fc0290082 0x7c0148047061e) (w 0x3bc0738072804b 0x7c01280bc8087 0x1a00fc0230146 0x78403e4023807e))))) (q (q (q (q (w 0x9601480dd0486 0xefa026c0c10051 0x132029c3c104fa 0x1360238025804a) (w 0x82401b80650155 0x3e401c80350016 0x13401280290006 0x9602680290082)) (q (w 0x9401ac1610051 0x3ec01d8030804b 0x5340a8803181f2 0x940148003008e) (w 0xc0a68030806f 0x8940e584888063 0x52407c80fb0076 0x9401480030186))) (q (q (w 0xc0294037806e 0x54401840398052 0x960128029006e 0xa4422483090749) (w 0x4ac15f82bd08be 0xc6047802901da 0xe4018843f0089 0x78c0e58025003e)) (q (w 0x1b41af401f827a 0xc8c19f82fd029e 0x2d200fc029003e 0x7e014801f0292) (w 0x894213827d0849 0x44061401f803e 0xa40608035003e 0xfda00fc45d0023)))) (q (q (q (w 0xd200fc01f044e 0x4401481bb00b6 0x240258020804b 0xbf418881b3012e) (w 0x5340a981510586 0x7c0148011004a 0x6ec00b80348013 0x11a008c009008e)) (q (w 0x54400540178012 0xa40088017003f 0x7c01440098012 0xa400182e90023) (w 0x5c1118008802f 0x5c1118046802f 0x35400540098012 0x24041803501b2))) (q (q (w 0x8a4008400b8052 0x2e00580090106 0x20c0058229008d 0x2e13480098012) (w 0x3a008c00900cd 0x24038400f8012 0x7e004802a802f 0x14200dc0090035)) (q (w 0x2403a40218012 0xa6004808a804b 0xb4a015c4570089 0x2404c4031848e) (w 0xde00480ac806b 0x3201cc07b0089 0x24000400d8012 0x2603483208003)))))) (q (q (q (q (q (w 0xee1ae80630679 0x1ac1da839906f5 0xcf4004833d0076 0xee17280248013) (w 0x6ec0db804f02e1 0x11f4231801a8083 0xdfc0358348808b 0xb2c0124047810a)) (q (w 0x740ea815e8097 0xad41e48045027a 0x12d404780170002 0x74404280bf0462) (w 0xc1dd83e9070e 0x89c1168413082e 0x106a00cc019008e 0x10420e401d8126))) (q (q (w 0xdf401540198032 0xeec04781e103b6 0xaa026c0470006 0x88c20b823d003a) (w 0x12d401a81e103b6 0xfdc04280270456 0xc1dd80830032 0x8c006401d808e)) (q (w 0xeec1f4838702ee 0x20c00c83f7004e 0xc11584b5040e 0x105a006c085008e) (w 0x7740f6823f048a 0x23c00f848b03be 0x9c1dd80350196 0xc041801907ee)))) (q (q (q (w 0x741cb4023808e 0x8c00684030366 0x36042822b096a 0x79401880430495) (w 0x76c026802b03fa 0xfa40e8808503c2 0x7c17a848b0776 0xfdc0bb80470006)) (q (w 0xdaa00ec41b0032 0x7420182990722 0x11ec06583c904ea 0x23c01a80370046) (w 0xab404280270776 0x20c00d846b002e 0x641fb80470006 0x4ba00ec00d0826))) (q (q (w 0x31c06580d3005e 0x22403c80150026 0x5c1568085004e 0x105c00c83f70106) (w 0xc00e8411044a 0x9b40154013808e 0x5fc20181b3072e 0x4c0fa81730092)) (q (w 0x1044112841b082e 0xb2c0068413003a 0x76c0078025060a 0xfdc04281dd03c2) (w 0xb7a006c0830032 0x48c05b400f8032 0x11c0068003001e 0x36114800c801f))))) (q (q (q (q (w 0x36006800f082d 0x34246400f872a 0x5ac12c8028801b 0x12c024401382d2) (w 0x5a40b38032802b 0x59c0b28014802f 0xec0f7401587ca 0x761cf8019811e)) (q (w 0x660b581650031 0x8941f582290039 0x5200ec16b02ca 0xe7c00c83eb0462) (w 0x840ba8016802b 0x8ec11780b2802f 0x9424582f103d2 0x540b58165003e))) (q (q (w 0x8cc00e83ef07d6 0x5c1e14015802a 0x11ac0168038802f 0xedc0b481670036) (w 0x5c00683e7002a 0xfc2006c00d07ce 0x3402083f30026 0x4e0078328801b)) (q (w 0x12000c00d0001 0x3606f80058006 0xb32002c0d70009 0x160028015801e) (w 0x41c15882f70015 0x8ac1b6808f03f2 0x24031803f06ea 0x20c00780070006)))) (q (q (w 0x4f4183400b800a 0x44022835f01c6 0xfc02080130002 0x20c1b483570012) (w 0x18c1b78003000a 0x46c007800b000e 0x18c001800906ea 0x1142000c007001e)) (w 0x540078001001a 0x4007803c8003 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1996125 : (runProg 5 (evenMask 217) (s1996125,get4 s1996125 0) p1996125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h79 h84 h90 h95 h97 h107 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s1996125 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2665,Z4125,(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u63 Z3268 63),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1341,Z3866,Z1341,Z1341⟩,⟨Z1882,Z3994,Z1882,Z1882⟩⟩,⟨⟨Z310,Z2802,Z4154,Z310⟩,⟨Z1027,Z3495,Z1027,Z1027⟩,⟨Z1415,Z3901,Z1415,Z1415⟩,⟨(R (R Z2115 u97 97) u106 106),Z4022,(R (R Z2115 u97 97) u106 106),(R (R Z2115 u97 97) u106 106)⟩⟩,⟨⟨(R u107 Z554 107),(R Z2881 u55 55),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1130,Z3595,Z1130,Z1130⟩,⟨Z1507,(R Z3925 u76 76),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2398 15) 63),Z4049,(R u63 (R u15 Z2398 15) 63),(R u63 (R u15 Z2398 15) 63)⟩⟩,⟨⟨(R (R u15 Z750 15) u31 31),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,⟨(R Z1231 u84 84),Z3784,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3946,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨(R u98 (R u82 Z2587 82) 98),(R Z4077 u124 124),(R u98 (R u82 Z2587 82) 98),(R u98 (R u82 Z2587 82) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2710,Z4129,(R u65 Z29 65)⟩,⟨Z917,Z3318,Z917,Z917⟩,⟨(R (R Z1367 u31 31) u59 59),Z3875,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1905,Z4004,Z1905,Z1905⟩⟩,⟨⟨Z330,(R u127 (R u119 Z2841 119) 127),Z4158,Z330⟩,⟨Z1057,Z3538,Z1057,Z1057⟩,⟨Z1455,Z3911,Z1455,Z1455⟩,⟨(R (R Z2297 u46 46) u61 61),Z4028,(R (R Z2297 u46 46) u61 61),(R (R Z2297 u46 46) u61 61)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z2933 u59 59) u61 61),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1155 u31 31) u55 55),Z3641,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1528,(R Z3933 u76 76),Z1528,Z1528⟩,⟨Z2512,Z4058,Z2512,Z2512⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R (R Z3096 u44 44) u59 59),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨Z1242,Z3806,Z1242,Z1242⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3953,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R (R Z2615 u55 55) u59 59),Z4088,(R (R Z2615 u55 55) u59 59),(R (R Z2615 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2726 u55 55) u61 61),Z4142,(R u65 Z115 65)⟩,⟨Z938,Z3333,Z938,Z938⟩,⟨(R (R Z1392 u95 95) u123 123),Z3882,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1958,Z4010,Z1958,Z1958⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u127 (R u119 Z2849 119) 127),Z4162,(R (R Z405 u80 80) u104 104)⟩,⟨(R u18 Z1077 18),Z3572,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z3916 u124 124),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u112 (R u110 Z2357 110) 112),(R Z4032 u124 124),(R u112 (R u110 Z2357 110) 112),(R u112 (R u110 Z2357 110) 112)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z2960 u123 123) u125 125),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1191,Z3738,Z1191,Z1191⟩,⟨Z1541,(R Z3937 u76 76),Z1541,Z1541⟩,⟨Z2541,Z4062,Z2541,Z2541⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R (R Z3200 u46 46) u61 61),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1260,Z3830,Z1260,Z1260⟩,⟨(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106),Z3957,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106)⟩,⟨(R u119 Z2632 119),(R Z4099 u124 124),(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2762,Z4148,(R u65 Z130 65)⟩,⟨(R Z966 u84 84),Z3341,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1401,Z3886,Z1401,Z1401⟩,⟨(R u40 Z2021 40),Z4017,(R u40 Z2021 40),(R u40 Z2021 40)⟩⟩,⟨⟨(R u65 Z449 65),Z2859,(R Z4167 u124 124),(R u65 Z449 65)⟩,⟨(R u82 Z1114 82),Z3589,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3921 u76 76),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u112 (R u110 Z2370 110) 112),Z4040,(R u112 (R u110 Z2370 110) 112),(R u112 (R u110 Z2370 110) 112)⟩⟩,⟨⟨Z652,Z2966,Z652,Z652⟩,⟨Z1217,Z3763,Z1217,Z1217⟩,⟨(R u16 Z1623 16),Z3942,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z4069,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R u63 Z3235 63),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1282 u90 90),Z3859,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z1790 107),Z3981,(R u107 Z1790 107),(R u107 Z1790 107)⟩,⟨Z2652,Z4109,Z2652,Z2652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2697 u84 84) u100 100) u124 124),Z4126,(R u65 Z24 65)⟩,⟨(R u82 Z902 82),(R u63 Z3269 63),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3868,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1886,Z3997,Z1886,Z1886⟩⟩,⟨⟨(R u15 Z314 15),(R u127 (R u119 Z2834 119) 127),Z4155,(R u15 Z314 15)⟩,⟨Z1038,Z3496,Z1038,Z1038⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z3902,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u108 (R u107 Z2198 107) 108),Z4024,(R u108 (R u107 Z2198 107) 108),(R u108 (R u107 Z2198 107) 108)⟩⟩,⟨⟨(R u107 Z558 107),(R u119 Z2889 119),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3596,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1509,(R Z3928 u76 76),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2402 15) 63),Z4051,(R u63 (R u15 Z2402 15) 63),(R u63 (R u15 Z2402 15) 63)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R Z3092 u44 44) u59 59),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1235,Z3787,Z1235,Z1235⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3947,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2594,Z4078,Z2594,Z2594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2721 u55 55) u61 61),Z4130,(R u65 Z31 65)⟩,⟨Z922,Z3325,Z922,Z922⟩,⟨Z1370,Z3876,Z1370,Z1370⟩,⟨(R u40 (R u34 Z1906 34) 40),Z4005,(R u40 (R u34 Z1906 34) 40),(R u40 (R u34 Z1906 34) 40)⟩⟩,⟨⟨Z333,(R u127 (R u119 Z2843 119) 127),Z4159,Z333⟩,⟨Z1058,Z3540,Z1058,Z1058⟩,⟨(R (R Z1469 u31 31) u61 61),Z3913,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z2299 u46 46) u61 61),Z4029,(R (R Z2299 u46 46) u61 61),(R (R Z2299 u46 46) u61 61)⟩⟩,⟨⟨Z628,(R (R Z2934 u59 59) u61 61),Z628,Z628⟩,⟨Z1182,Z3684,Z1182,Z1182⟩,⟨Z1529,(R Z3934 u76 76),Z1529,Z1529⟩,⟨(R Z2537 u97 97),Z4059,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z3177,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1247,Z3826,Z1247,Z1247⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3954,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R (R Z2616 u55 55) u59 59),Z4091,(R (R Z2616 u55 55) u59 59),(R (R Z2616 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2751 u125 125),Z4144,(R u65 Z117 65)⟩,⟨Z941,Z3335,Z941,Z941⟩,⟨(R (R Z1393 u95 95) u123 123),Z3883,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z1984 u55 55),Z4012,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨(R u1 Z420 1),(R u127 (R u119 Z2850 119) 127),(R Z4163 u124 124),(R u1 Z420 1)⟩,⟨(R u82 Z1103 82),Z3575,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1478,Z3917,Z1478,Z1478⟩,⟨(R u112 (R u110 Z2358 110) 112),Z4033,(R u112 (R u110 Z2358 110) 112),(R u112 (R u110 Z2358 110) 112)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z2961 u123 123) u125 125),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1192,Z3739,Z1192,Z1192⟩,⟨Z1542,(R (R Z3938 u76 76) u124 124),Z1542,Z1542⟩,⟨(R u34 (R u18 Z2551 18) 34),(R Z4063 u124 124),(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R (R Z3201 u46 46) u61 61),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1273,Z3835,Z1273,Z1273⟩,⟨Z1746,Z3958,Z1746,Z1746⟩,⟨(R u119 Z2633 119),Z4101,(R u119 Z2633 119),(R u119 Z2633 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),Z2767,(R Z4150 u124 124),(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100)⟩,⟨(R u18 Z972 18),Z3467,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1404,(R Z3895 u76 76),Z1404,Z1404⟩,⟨Z2064,Z4018,Z2064,Z2064⟩⟩,⟨⟨(R u65 Z452 65),(R u40 Z2871 40),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1119 82),Z3591,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3922 u76 76),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u112 (R u110 Z2371 110) 112),Z4043,(R u112 (R u110 Z2371 110) 112),(R u112 (R u110 Z2371 110) 112)⟩⟩,⟨⟨Z654,Z2977,Z654,Z654⟩,⟨Z1222,Z3765,Z1222,Z1222⟩,⟨Z1643,Z3943,Z1643,Z1643⟩,⟨(R u98 (R u82 Z2577 82) 98),Z4072,(R u98 (R u82 Z2577 82) 98),(R u98 (R u82 Z2577 82) 98)⟩⟩,⟨⟨(R u82 (R u65 Z862 65) 82),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1283 u90 90),Z3860,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u107 Z1792 107),Z3984,(R u107 Z1792 107),(R u107 Z1792 107)⟩,⟨Z2655,Z4110,Z2655,Z2655⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2699 u84 84) u100 100) u124 124),Z4127,(R u65 Z25 65)⟩,⟨(R u82 Z912 82),(R u63 Z3271 63),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3873,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1892,Z3998,Z1892,Z1892⟩⟩,⟨⟨(R u15 Z317 15),(R u127 (R u119 Z2837 119) 127),(R Z4156 u124 124),(R u15 Z317 15)⟩,⟨Z1039,Z3506,Z1039,Z1039⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z3906,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u108 (R u107 Z2200 107) 108),Z4026,(R u108 (R u107 Z2200 107) 108),(R u108 (R u107 Z2200 107) 108)⟩⟩,⟨⟨Z618,(R (R Z2911 u104 104) u128 128),Z618,Z618⟩,⟨(R (R Z1153 u31 31) u55 55),Z3620,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1510,(R Z3930 u76 76),Z1510,Z1510⟩,⟨Z2488,Z4053,Z2488,Z2488⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z3093 u59 59),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨Z1236,Z3789,Z1236,Z1236⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3949,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2597,Z4079,Z2597,Z2597⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z2722 u55 55) u61 61),(R Z4131 u124 124),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z934,Z3328,Z934,Z934⟩,⟨(R (R Z1389 u95 95) u123 123),Z3880,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u110 (R u98 Z1936 98) 110),Z4006,(R u110 (R u98 Z1936 98) 110),(R u110 (R u98 Z1936 98) 110)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u127 (R u119 Z2846 119) 127),(R Z4160 u124 124),(R (R Z403 u80 80) u104 104)⟩,⟨Z1070,Z3543,Z1070,Z1070⟩,⟨(R (R Z1470 u31 31) u61 61),Z3914,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z2300 u46 46) u61 61),Z4030,(R (R Z2300 u46 46) u61 61),(R (R Z2300 u46 46) u61 61)⟩⟩,⟨⟨(R u15 Z630 15),Z2948,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1186,Z3733,Z1186,Z1186⟩,⟨Z1530,(R Z3935 u76 76),Z1530,Z1530⟩,⟨(R Z2538 u97 97),Z4060,(R Z2538 u97 97),(R Z2538 u97 97)⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z3198 u46 46) u61 61),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1248,Z3828,Z1248,Z1248⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3955,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R (R Z2619 u55 55) u59 59),Z4093,(R (R Z2619 u55 55) u59 59),(R (R Z2619 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2753,Z4145,(R u65 Z126 65)⟩,⟨Z963,Z3337,Z963,Z963⟩,⟨Z1394,Z3884,Z1394,Z1394⟩,⟨(R (R Z2006 u104 104) u111 111),(R Z4014 u124 124),(R (R Z2006 u104 104) u111 111),(R (R Z2006 u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z440 65),(R u127 (R u119 Z2852 119) 127),Z4164,(R u65 Z440 65)⟩,⟨(R u82 Z1107 82),Z3579,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1494 u95 95),(R Z3918 u76 76),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u112 (R u110 Z2359 110) 112),Z4035,(R u112 (R u110 Z2359 110) 112),(R u112 (R u110 Z2359 110) 112)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z2964 u123 123) u125 125),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1210,Z3741,Z1210,Z1210⟩,⟨(R Z1547 u90 90),(R Z3939 u76 76),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z4064,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R u110 Z3222 110),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1274,Z3837,Z1274,Z1274⟩,⟨Z1752,(R Z3959 u124 124),Z1752,Z1752⟩,⟨(R Z2644 u123 123),Z4104,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2768,Z4152,(R u65 Z237 65)⟩,⟨(R u18 Z985 18),Z3488,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1413,Z3896,Z1413,Z1413⟩,⟨(R u107 Z2102 107),Z4019,(R u107 Z2102 107),(R u107 Z2102 107)⟩⟩,⟨⟨(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106),(R u40 Z2875 40),(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106),(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106)⟩,⟨(R u82 Z1120 82),Z3593,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1500,(R Z3923 u76 76),Z1500,Z1500⟩,⟨(R u110 (R Z2380 u106 106) 110),Z4046,(R u110 (R Z2380 u106 106) 110),(R u110 (R Z2380 u106 106) 110)⟩⟩,⟨⟨(R Z718 u80 80),Z2978,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1223,Z3773,Z1223,Z1223⟩,⟨(R (R Z1654 u95 95) u128 128),Z3944,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u98 (R u82 Z2583 82) 98),Z4074,(R u98 (R u82 Z2583 82) 98),(R u98 (R u82 Z2583 82) 98)⟩⟩,⟨⟨(R u82 (R u65 Z864 65) 82),(R u63 Z3265 63),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1286 u90 90),Z3861,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z1852,Z3986,Z1852,Z1852⟩,⟨Z2656,(R Z4112 u124 124),Z2656,Z2656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2700,Z4128,(R u65 Z26 65)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z3317,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3874,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R Z1903 u97 97),Z4002,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨(R u15 Z320 15),(R u127 (R u119 Z2840 119) 127),Z4157,(R u15 Z320 15)⟩,⟨Z1048,Z3524,Z1048,Z1048⟩,⟨Z1447,Z3908,Z1447,Z1447⟩,⟨(R (R (R u107 Z2222 107) u111 111) u123 123),Z4027,(R (R (R u107 Z2222 107) u111 111) u123 123),(R (R (R u107 Z2222 107) u111 111) u123 123)⟩⟩,⟨⟨(R u15 Z621 15),Z2912,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3639,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1520,(R Z3932 u76 76),Z1520,Z1520⟩,⟨Z2499,Z4055,Z2499,Z2499⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R (R Z3094 u44 44) u59 59),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1239,Z3803,Z1239,Z1239⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3951,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2598,Z4083,Z2598,Z2598⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z2724 u55 55) u61 61),Z4132,(R u1 Z100 1)⟩,⟨Z935,Z3331,Z935,Z935⟩,⟨(R (R Z1390 u95 95) u123 123),Z3881,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u110 (R u98 Z1948 98) 110),Z4008,(R u110 (R u98 Z1948 98) 110),(R u110 (R u98 Z1948 98) 110)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R u127 (R u119 Z2847 119) 127),Z4161,(R (R Z404 u80 80) u104 104)⟩,⟨Z1072,Z3560,Z1072,Z1072⟩,⟨(R (R Z1471 u31 31) u61 61),Z3915,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2302 u61 61),Z4031,(R Z2302 u61 61),(R Z2302 u61 61)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z2959 u123 123) u125 125),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1189,Z3735,Z1189,Z1189⟩,⟨Z1540,(R Z3936 u76 76),Z1540,Z1540⟩,⟨(R Z2539 u97 97),Z4061,(R Z2539 u97 97),(R Z2539 u97 97)⟩⟩,⟨⟨(R u16 Z789 16),(R Z3199 u61 61),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1251,Z3829,Z1251,Z1251⟩,⟨(R u98 Z1740 98),Z3956,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2620 u55 55) u59 59),Z4095,(R (R Z2620 u55 55) u59 59),(R (R Z2620 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2755,Z4146,(R u65 Z128 65)⟩,⟨(R Z964 u84 84),Z3339,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1400,Z3885,Z1400,Z1400⟩,⟨(R u40 Z2017 40),Z4016,(R u40 Z2017 40),(R u40 Z2017 40)⟩⟩,⟨⟨(R u65 Z446 65),(R u119 Z2855 119),(R Z4165 u124 124),(R u65 Z446 65)⟩,⟨(R u82 Z1113 82),Z3582,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3920 u76 76),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u112 (R u110 Z2369 110) 112),Z4036,(R u112 (R u110 Z2369 110) 112),(R u112 (R u110 Z2369 110) 112)⟩⟩,⟨⟨Z650,Z2965,Z650,Z650⟩,⟨Z1216,Z3756,Z1216,Z1216⟩,⟨(R Z1551 u90 90),Z3941,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z4067,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R (R Z3225 u125 125) u128 128),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1277,Z3858,Z1277,Z1277⟩,⟨Z1765,Z3960,Z1765,Z1765⟩,⟨Z2647,Z4107,Z2647,Z2647⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z2789,Z4153,(R u15 Z308 15)⟩,⟨Z1023,Z3489,Z1023,Z1023⟩,⟨Z1414,Z3899,Z1414,Z1414⟩,⟨(R u107 Z2106 107),Z4020,(R u107 Z2106 107),(R u107 Z2106 107)⟩⟩,⟨⟨(R u15 Z518 15),(R u40 Z2878 40),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1129,Z3594,Z1129,Z1129⟩,⟨Z1504,(R Z3924 u76 76),Z1504,Z1504⟩,⟨(R u63 Z2396 63),(R Z4048 u124 124),(R u63 Z2396 63),(R u63 Z2396 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z3015 u90 90) u106 106) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1228,Z3774,Z1228,Z1228⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3945,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨(R u98 (R u82 Z2586 82) 98),Z4075,(R u98 (R u82 Z2586 82) 98),(R u98 (R u82 Z2586 82) 98)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R u63 Z3266 63),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1297 18),Z3862,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1866,Z3988,Z1866,Z1866⟩,⟨Z2664,Z4113,Z2664,Z2664⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1996125 ok1996125)
