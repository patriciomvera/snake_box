import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 131956025983066) (lf 286727) (lf 286727)) (lf 1400973) (lf 7583965261) (lf 139104933028083)) (node (lf 122891) (lf 133053390676114) (lf 66526426882133) (lf 3326251)) (node (lf 118209782145171) (lf 103366643826842) (lf 1794263) (lf 133050571571216)) (node (lf 12953297049) (lf 1035945575395639430) (lf 129207851638955) (lf 102266795671606))) (node (node (node (lf 2617434119) (lf 133056611369066) (lf 2617434119) (lf 2617434119)) (lf 26391433527310) (lf 63227757748243) (lf 66527433523256)) (node (lf 9731956877) (lf 30790016876566) (lf 136903762043033) (lf 3342661)) (node (lf 7969822186296669536392) (lf 12953559227) (lf 827491) (lf 131951596797976)) (node (lf 1315106070263562274) (lf 15638143177) (lf 139104127639757) (lf 117660227125306))) (node (node (lf 109960827576454) (lf 35737416572945) (lf 7852433491) (lf 139104664527069)) (node (lf 12013707411) (lf 31339772715033) (lf 50033282596890) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 106115490054320) (lf 127558852821158) (lf 131951865233436)) (node (lf 100067236438150) (lf 1679437) (lf 132507057856689) (lf 131954281152576))) (node (node (lf 7453250302387237781643) (lf 63225610018867) (lf 48934106488855) (lf 3326217)) (node (lf 1677910023) (lf 136351858475160) (lf 8389369933) (lf 3219847)) (node (lf 414364153013288972) (lf 1679561) (lf 136905372803273) (lf 16643981347)) (node (lf 58827831861259) (lf 8707854109071898132620) (lf 134706483585203) (lf 16241942642)))) (node (node (node (node (lf 1204359) (lf 15435874405) (lf 1204359) (lf 1204359)) (lf 1941681) (lf 132505178579089) (lf 138555110105330)) (node (lf 385039) (lf 4094107701) (lf 66526426882121) (lf 3277107)) (node (lf 48932092846103) (lf 1548349) (lf 753752) (lf 10200834072)) (node (lf 12886179992) (lf 7047028807) (lf 129207784521898) (lf 117659958689846))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 96218744414351) (lf 102158438020455122562727954) (lf 136905574121688)) (node (lf 11879456905) (lf 100617327796375) (lf 977398781112287384) (lf 3162443)) (node (lf 3959660571) (lf 16980091067) (lf 1892455) (lf 10469269532)) (node (lf 56628540153895) (lf 6107537483) (lf 16980517101) (lf 128655343566906))) (node (node (lf 2885804043) (lf 12953460911) (lf 7852499029) (lf 139104597278908)) (node (lf 12013756563) (lf 66524816023605) (lf 121510733439131) (lf 3342697)) (node (lf 120407060603019) (lf 680003) (lf 66528037642343) (lf 11677319203)) (node (lf 3288670247) (lf 6241787981) (lf 132506990739632) (lf 14362001475))) (node (node (lf 10537279629) (lf 63225610002451) (lf 48384350666774) (lf 3178789)) (node (lf 3691175955) (lf 33539064487963) (lf 105181121517887267174711324) (lf 95667175669776)) (node (lf 121506572230797) (lf 1630279) (lf 136355549880520) (lf 105564793733166)) (node (lf 11745452171) (lf 5033746447) (lf 134156727763122) (lf 16913031292)))) (node (node (node (node (lf 1597587) (lf 16643981413) (lf 1597587) (lf 1597587)) (lf 1062952877965000844) (lf 131955422757008) (lf 2039929)) (node (lf 95667176464522) (lf 7852236853) (lf 8120901705) (lf 3277113)) (node (lf 10268893333) (lf 68723570860085) (lf 63229100089443) (lf 105563317338136)) (node (lf 352291) (lf 5973286921) (lf 68726792478797) (lf 128655075131446))) (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (lf 96768768655502) (lf 133605092909203) (lf 1121530463204868280)) (node (lf 1812111379) (lf 101167352037526) (lf 1794139) (lf 3277139)) (node (lf 50031738724379) (lf 139101174472861) (lf 57181517660198) (lf 105563585773596)) (node (lf 56628540137479) (lf 7181262859) (lf 62129722695729) (lf 138550948364346))) (node (node (lf 10403029131) (lf 132504104607919) (lf 14295916693) (lf 3187075)) (node (lf 10182981059645553156114) (lf 94300641405253634983526424) (lf 1810525) (lf 3309933)) (node (lf 837755303000948874) (lf 1728707) (lf 66527500754985) (lf 1597475)) (node (lf 3825606697) (lf 6241755149) (lf 1990771) (lf 1597541))) (node (node (lf 1171471) (lf 92487031319405306755432466) (lf 14564384967) (lf 3309861)) (node (lf 5838659591) (lf 32989308665882) (lf 121510733389981) (lf 9664225296)) (node (lf 8117414155484147122316) (lf 5839052807) (lf 58830516477995) (lf 119858445107246)) (node (lf 15771984011) (lf 4966629390) (lf 68727597867123) (lf 128657222615126)))) (node (node (node (node (lf 4764803079) (lf 133056342933606) (lf 4764803079) (lf 4764803079)) (lf 26941189316623) (lf 63227757764691) (lf 66527500640313)) (node (lf 44533509398543) (lf 31339772698647) (lf 136903762043093) (lf 3195205)) (node (lf 14563877013) (lf 68723839311901) (lf 133606435250403) (lf 119856968712216)) (node (lf 434211) (lf 15638012103) (lf 13429788193594314358860) (lf 138550679928886))) (node (node (lf 9740205152083657170950) (lf 62125695688745) (lf 8929206032956583854226) (lf 68727262249052)) (node (lf 3422773267) (lf 66524279136309) (lf 50033349713947) (lf 3244381)) (node (lf 6107127819) (lf 4362567736) (lf 128108608643239) (lf 119857237147676)) (node (lf 100617059360903) (lf 129207314768011) (lf 62129655578672) (lf 119859653066816))) (node (node (lf 13624270987) (lf 16174686353) (lf 16443416725) (lf 3293443)) (node (lf 116558702747794) (lf 136901614297241) (lf 6241869853) (lf 3309941)) (node (lf 981886983751221386) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 15435874339)) (node (lf 1400875) (lf 14832771277) (lf 63779392602162) (lf 15705071722))) (node (node (lf 3154255887) (lf 133603213598867) (lf 14430036119) (lf 3309863)) (node (lf 118207768879251) (lf 103916399648923) (lf 1135028616763703500) (lf 9664503824)) (node (lf 213006) (lf 118210990497927) (lf 58830449360938) (lf 131953073193006)) (node (lf 129205167022219) (lf 663625) (lf 68727329415221) (lf 138552827412566))))) (node (node (node (node (node (lf 286739) (lf 133055537627226) (lf 286739) (lf 286739)) (lf 1941675) (lf 7583965257) (lf 136905641320661)) (node (lf 3154239495) (lf 3825639475) (lf 5973401673) (lf 3178801)) (node (lf 118209782145159) (lf 103366643761306) (lf 1786070) (lf 136349106503696)) (node (lf 12953297041) (lf 1646665) (lf 129758144512202) (lf 105565330604086))) (node (node (node (lf 4764917767) (lf 136355146301546) (lf 4764917767) (lf 4764917767)) (lf 26391433494542) (lf 63228026183699) (lf 136905641238745)) (node (lf 9731956873) (lf 30239925518358) (lf 136903762026649) (lf 3162439)) (node (lf 1269787) (lf 106115557187741) (lf 860261) (lf 133051108442136)) (node (lf 1368103) (lf 15638012041) (lf 16980484331) (lf 119859250413626))) (node (node (lf 109961364447366) (lf 62126769446953) (lf 6241853525) (lf 139104664395965)) (node (lf 10403111059) (lf 66524279136297) (lf 14832853203) (lf 3178857)) (node (lf 102814874558611) (lf 1597507) (lf 127558852591782) (lf 133051376877596)) (node (lf 126456052433063) (lf 5436448843) (lf 132507057660081) (lf 133053792796736))) (node (node (lf 86321394720907) (lf 63225878454323) (lf 47834326425623) (lf 3178773)) (node (lf 3691192343) (lf 136352328261784) (lf 6241755165) (lf 83572547584016)) (node (lf 10537361557) (lf 1745097) (lf 136355549880550) (lf 16912449571)) (node (lf 10994520702000933650442) (lf 5436432455) (lf 133605898215603) (lf 16643981379)))) (node (node (node (node (lf 1597575) (lf 15704342629) (lf 1597575) (lf 1597575)) (lf 1548429) (lf 132505178546321) (lf 136355885498580)) (node (lf 96216999387275) (lf 3825639445) (lf 66526426882073) (lf 3309875)) (node (lf 252215324504653832) (lf 35738222026805) (lf 753744) (lf 95667712540696)) (node (lf 12886179984) (lf 5973352521) (lf 1941613) (lf 119858981978166))) (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 792729753094504590) (lf 133605092925651) (lf 136905574121656)) (node (lf 14026940553) (lf 828762948696850582) (lf 1117012018962530456) (lf 3244363)) (node (lf 6107144219) (lf 139100906021021) (lf 57731273482311) (lf 95667980976156)) (node (lf 30239724199943) (lf 7181279307) (lf 16175177933) (lf 131953878499386))) (node (node (lf 5033287691) (lf 11879702673) (lf 14564368595) (lf 139104060407996)) (node (lf 14161240211) (lf 35737953443865) (lf 14698569931) (lf 3178861)) (node (lf 120409073885339) (lf 811075) (lf 62129454243913) (lf 12214255651)) (node (lf 3825541159) (lf 7315529805) (lf 132506990543024) (lf 14362894422))) (node (node (lf 13758505101) (lf 63225878437907) (lf 47834259308566) (lf 3195173)) (node (lf 5838659603) (lf 33539064422427) (lf 139103053766869) (lf 100065222246416)) (node (lf 12684861581) (lf 5839069255) (lf 1925227) (lf 11677491246)) (node (lf 15772016811) (lf 5369315398) (lf 1099011914909499570) (lf 119861129461846)))) (node (node (node (node (lf 106662426919046) (lf 16912449637) (lf 106662426919046) (lf 106662426919046)) (lf 1433647) (lf 131955422724240) (lf 66528306077785)) (node (lf 95667176464518) (lf 1499191) (lf 5973286937) (lf 3277117)) (node (lf 12416393367) (lf 68723570860061) (lf 106993846205060452603936802) (lf 10201096216)) (node (lf 417827) (lf 3837319128084159971336) (lf 68727060930637) (lf 131953610063926))) (node (node (lf 11208417415) (lf 96218677297294) (lf 133605361344659) (lf 2072701)) (node (lf 1812127763) (lf 100617260679318) (lf 51133398278219) (lf 3293523)) (node (lf 3959644179) (lf 16980091037) (lf 57181517430822) (lf 10469531676)) (node (lf 88858040197222780681601030) (lf 99740291233316286277107722) (lf 62129722499121) (lf 12885450816))) (node (node (lf 13624254603) (lf 132503030849681) (lf 14832836821) (lf 3195139)) (node (lf 86321931657363) (lf 94300641436780481642561560) (lf 6241869909) (lf 3342701)) (node (lf 981870491076804746) (lf 1859779) (lf 66528037642281) (lf 14362001443)) (node (lf 3288670217) (lf 14027432139) (lf 64329148424243) (lf 15435874371))) (node (node (lf 1140973579) (lf 102816619585683) (lf 14564384919) (lf 3326245)) (node (lf 5838921751) (lf 32989308600346) (lf 139103053766813) (lf 13087408144)) (node (lf 1812127759) (lf 6912794631) (lf 59380809351242) (lf 11677769774)) (node (lf 102816082649227) (lf 1712209) (lf 66528306159701) (lf 131955757547606)))) (node (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (lf 25841409253391) (lf 63228026200147) (lf 66528238960728)) (node (lf 360297316978098184) (lf 30239992635415) (lf 119311441764505) (lf 3227973)) (node (lf 119309428007061) (lf 68723570810909) (lf 128658297348290) (lf 10201374744)) (node (lf 434217) (lf 13490512009) (lf 139104396091627) (lf 105565599039546))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 1744981) (lf 68727262249020)) (node (lf 5570256915) (lf 35737953558569) (lf 50583642456138) (lf 3318163)) (node (lf 6107389979) (lf 4362567728) (lf 128108608413863) (lf 10469810204)) (node (lf 127005875364007) (lf 981896882577490058) (lf 62129655382064) (lf 12885729344))) (node (node (lf 11476885643) (lf 132504104607889) (lf 1761367) (lf 3326211)) (node (lf 1237015) (lf 136902151184537) (lf 68725718605853) (lf 3342709)) (node (lf 1286173) (lf 1646787) (lf 136905372803303) (lf 15704342563)) (node (lf 32438747488267) (lf 15906513101) (lf 63228495937586) (lf 16107044931))) (node (node (lf 139279) (lf 102266796662930) (lf 972895731106496662) (lf 3326247)) (node (lf 100615582834823) (lf 103916399583387) (lf 995415378645057692) (lf 126453501706256)) (node (lf 180238) (lf 127008023044231) (lf 130307900334283) (lf 133052584837166)) (node (lf 1053944579064422538) (lf 925777) (lf 112434528969722038816768052) (lf 14630559834))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136354072559706) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1548465) (lf 5436416017) (lf 139104664576213)) (node (lf 122887) (lf 4094074931) (lf 8120901719) (lf 3244337)) (node (lf 819738705199775878) (lf 846779546229620890) (lf 6241853521) (lf 138548129792016)) (node (lf 12953264273) (lf 5436416071) (lf 129758144512170) (lf 12214362166))) (node (node (node (lf 4765048839) (lf 138554169589866) (lf 4765048839) (lf 4765048839)) (lf 25841342136334) (lf 102157552558725185994768402) (lf 136905641238713)) (node (lf 14026940559) (lf 101717107957927) (lf 136903761928345) (lf 3211591)) (node (lf 1946378259) (lf 139101174472891) (lf 893029) (lf 136349643374616)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 15906726093) (lf 12483076154))) (node (node (lf 1138699) (lf 62126769446929) (lf 7852466261) (lf 139104597410012)) (node (lf 12013723795) (lf 66524279136281) (lf 14832853195) (lf 3211625)) (node (lf 120407060603027) (lf 581699) (lf 127008761233574) (lf 136349911810076)) (node (lf 126455515504774) (lf 6241755211) (lf 132506789224625) (lf 136352327729216))) (node (node (lf 10537246859) (lf 32439284424723) (lf 48384350765126) (lf 3211543)) (node (lf 5838675991) (lf 1531963) (lf 8389369885) (lf 85771570872336)) (node (lf 12684861595) (lf 1745101) (lf 131957033582792) (lf 100067235512366)) (node (lf 10994736874783047434250) (lf 5436432399) (lf 134156727894226) (lf 16644595832)))) (node (node (node (node (lf 1204363) (lf 16107044965) (lf 1204363) (lf 1204363)) (lf 1941693) (lf 131955422757064) (lf 138554908754132)) (node (lf 96216999387271) (lf 7852204085) (lf 8120901717) (lf 3326259)) (node (lf 396347555212083220) (lf 35738222026781) (lf 720976) (lf 100065759117336)) (node (lf 12886147216) (lf 7047094345) (lf 68727060930667) (lf 12214640694))) (node (node (node (lf 10134610055) (lf 136355683172466) (lf 10134610055) (lf 10134610055)) (lf 96768768688294) (lf 133605361361107) (lf 136905573990584)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 1117012018962432152) (lf 3342667)) (node (lf 32437539397651) (lf 12953559197) (lf 57731273482279) (lf 100066027552796)) (node (lf 56628540203047) (lf 7181393995) (lf 16980484301) (lf 133053390143546))) (node (node (lf 2885902347) (lf 16174686383) (lf 14832804051) (lf 1139544861982818492)) (node (lf 14161436819) (lf 66524816023593) (lf 14698504347) (lf 3195245)) (node (lf 120409073868947) (lf 1630403) (lf 62129454243881) (lf 12482723875)) (node (lf 2751782921) (lf 5436448781) (lf 132506722107568) (lf 14630469699))) (node (node (lf 13758603405) (lf 92484965266054652776169490) (lf 14564384979) (lf 3227941)) (node (lf 47832446984211) (lf 32439015923739) (lf 121510733455517) (lf 102264245534736)) (node (lf 14832345229) (lf 6912811079) (lf 59930565173323) (lf 13087653934)) (node (lf 12550758539) (lf 5369315342) (lf 133605831098546) (lf 14362124374)))) (node (node (node (node (lf 1105927) (lf 128658296356966) (lf 1105927) (lf 1105927)) (lf 26941189349415) (lf 1728595) (lf 66528306077753)) (node (lf 95667109314694) (lf 31339772796967) (lf 8120901657) (lf 3350935)) (node (lf 14563877015) (lf 35738221977629) (lf 106994141352965631956762658) (lf 13087473688)) (node (lf 811043) (lf 14027399367) (lf 13429734148749317144652) (lf 133053121708086))) (node (node (lf 13356032135) (lf 1450033) (lf 8043744303020015894674) (lf 68727329366109)) (node (lf 3422740499) (lf 1515577) (lf 51133398278171) (lf 3342675)) (node (lf 6107127827) (lf 1581121) (lf 56631426072614) (lf 13087506460)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 62129454063665) (lf 13087801408))) (node (node (lf 10403045515) (lf 12953460881) (lf 16443449557) (lf 3227907)) (node (lf 117108525703317) (lf 106115288719513) (lf 6241869901) (lf 3285391)) (node (lf 981886983818403986) (lf 827465) (lf 108807456308923179341512744) (lf 14630469667)) (node (lf 7046832169) (lf 14832738507) (lf 63779392733266) (lf 15436636262))) (node (node (lf 1140973575) (lf 133603213631667) (lf 14430134471) (lf 3162407)) (node (lf 84023517546404981246148614) (lf 32438948806682) (lf 139103053717661) (lf 117657408552976)) (node (lf 1745010702) (lf 98531217821732469624815622) (lf 59380809351210) (lf 126455514972206)) (node (lf 129205167055019) (lf 663629) (lf 66528306159669) (lf 133055269191766)))) (node (node (node (node (lf 2617368583) (lf 138553901154406) (lf 2617368583) (lf 2617368583)) (lf 216198623455920142) (lf 63228026216531) (lf 66528238960696)) (node (lf 360314359609671692) (lf 30790016974886) (lf 136903762043081) (lf 3260741)) (node (lf 12416393353) (lf 11658900734477227950108) (lf 133056343859394) (lf 126454038577176)) (node (lf 827433) (lf 14564335817) (lf 132507057873101) (lf 12482797626))) (node (node (lf 110511187435657) (lf 62126769446959) (lf 5973385299) (lf 68727262117948)) (node (lf 5570453523) (lf 35737953558553) (lf 50583642456090) (lf 3162467)) (node (lf 50031738707987) (lf 4362534960) (lf 127008828350631) (lf 126454307012636)) (node (lf 127005338427527) (lf 1053954476615417994) (lf 62129386946608) (lf 126456722931776))) (node (node (lf 13624369291) (lf 1466419) (lf 48934106587207) (lf 3350935)) (node (lf 1677910035) (lf 105565532897432) (lf 8389369941) (lf 3252619)) (node (lf 51131384569883) (lf 1679555) (lf 132506789404873) (lf 16107044899)) (node (lf 58827831894059) (lf 14027432077) (lf 134706483716307) (lf 16107724912))) (node (node (lf 3154255887) (lf 133053390700723) (lf 1777753) (lf 3244331)) (node (lf 118207768879239) (lf 102816351084699) (lf 1135028616763703452) (lf 128652524994576)) (node (lf 1745010702) (lf 963880284776317062) (lf 130307900334251) (lf 136351119769646)) (node (lf 1450155) (lf 663569) (lf 112434676543674628493180980) (lf 126458467762266))))) (node (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (lf 1450125) (lf 7583965201) (lf 139104933028053)) (node (lf 3154239495) (lf 7852171315) (lf 5973401625) (lf 3162419)) (node (lf 1253401) (lf 102816283967642) (lf 6174736464) (lf 85772107743256)) (node (lf 10470228112) (lf 5973286983) (lf 129758144315562) (lf 13087719478))) (node (node (node (lf 9597689991) (lf 133057014022256) (lf 9597689991) (lf 9597689991)) (lf 97318524477583) (lf 102158438002440724053245970) (lf 136905641107641)) (node (lf 14026940557) (lf 101717107957911) (lf 1117012018962530504) (lf 3342663)) (node (lf 1946378251) (lf 12685107357) (lf 958565) (lf 138548666662936)) (node (lf 56628003282983) (lf 1663051) (lf 139104396091597) (lf 126456320278586))) (node (node (lf 1812062219) (lf 11216124826914795094032) (lf 5973385237) (lf 139104597409980)) (node (lf 14161207443) (lf 35737953542169) (lf 14832853147) (lf 3309929)) (node (lf 102814874558603) (lf 614467) (lf 1908841) (lf 138548935098396)) (node (lf 126456052375686) (lf 7315497035) (lf 132506990739664) (lf 138551351017536))) (node (node (lf 13758472331) (lf 63225878470707) (lf 48384350765078) (lf 3244315)) (node (lf 47832447000599) (lf 33539064487979) (lf 68725718556701) (lf 9663963152)) (node (lf 14832345243) (lf 116561924391106) (lf 136355080093896) (lf 102266258800686)) (node (lf 12550791339) (lf 5436399631) (lf 134156727894194) (lf 16912449603)))) (node (node (node (node (lf 1597579) (lf 16241279077) (lf 1597579) (lf 1597579)) (lf 1941645) (lf 114912656949392) (lf 138555110105300)) (node (lf 79174434898054) (lf 4094074901) (lf 5973385241) (lf 3211577)) (node (lf 396347555212083208) (lf 68723839311931) (lf 1859683) (lf 102264782405656)) (node (lf 319523) (lf 7047159881) (lf 62129722712141) (lf 126456051843126))) (node (node (node (lf 11208351879) (lf 138554706460786) (lf 11208351879) (lf 11208351879)) (lf 96768768688270) (lf 133605361377491) (lf 136904768684216)) (node (lf 1204243) (lf 101167352135830) (lf 1117012018828214424) (lf 3162451)) (node (lf 32437539397643) (lf 16980123837) (lf 57181517660230) (lf 102265050841116)) (node (lf 56628003266567) (lf 6107521035) (lf 1974385) (lf 136351925076026))) (node (node (lf 5033385995) (lf 106114751783057) (lf 16443416787) (lf 3162371)) (node (lf 7748434236364146507923) (lf 66524816023577) (lf 990912328639266970) (lf 3244397)) (node (lf 120409073868939) (lf 1663171) (lf 66527500755017) (lf 12885426211)) (node (lf 7046766631) (lf 7315628109) (lf 1085497268139327664) (lf 14631329882))) (node (node (lf 918820095555379338) (lf 92487031301390908245950482) (lf 119311441748167) (lf 3260709)) (node (lf 3691175943) (lf 32989308665898) (lf 139103053766861) (lf 105562780467216)) (node (lf 14832607389) (lf 6912925767) (lf 59930565173291) (lf 117659421818926)) (node (lf 15772115115) (lf 5369282574) (lf 2007157) (lf 126458199326806)))) (node (node (node (node (lf 1006706695) (lf 131956831289446) (lf 1006706695) (lf 1006706695)) (lf 26941189349391) (lf 50033618231379) (lf 66528305946681)) (node (lf 1187857) (lf 31339772796951) (lf 103972048106303450790821912) (lf 3178821)) (node (lf 12416393365) (lf 68723839311925) (lf 106994141370980030466244642) (lf 117657945423896)) (node (lf 335907) (lf 14564270279) (lf 13429788191944845590604) (lf 136351656640566))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 8929188018558074372242) (lf 68727329235005)) (node (lf 5570224147) (lf 35737953558581) (lf 51133398212635) (lf 3211609)) (node (lf 3959644171) (lf 35738222010417) (lf 128108608643271) (lf 117658213859356)) (node (lf 88859811120682653817520134) (lf 129206375243915) (lf 62129655578704) (lf 117660629778496))) (node (node (lf 11476787339) (lf 16174817457) (lf 16443482325) (lf 3260675)) (node (lf 116558434312338) (lf 136902151184567) (lf 8389369947) (lf 3277173)) (node (lf 981886983818403978) (lf 827469) (lf 108807751456828358694338600) (lf 827427)) (node (lf 7046897705) (lf 15906480331) (lf 63779392733234) (lf 15704342595))) (node (node (lf 1140973575) (lf 133602945163411) (lf 14430134423) (lf 3260711)) (node (lf 100615582834835) (lf 103916399648939) (lf 139103053652125) (lf 119856431841296)) (node (lf 213014) (lf 127008023060679) (lf 59380809154602) (lf 128654538260526)) (node (lf 129204361715851) (lf 7583965261) (lf 68727329415253) (lf 136353804124246)))) (node (node (node (node (lf 4764852231) (lf 131957099724906) (lf 4764852231) (lf 4764852231)) (lf 26391433527334) (lf 50033618214931) (lf 66528238829624)) (node (lf 360314359609671688) (lf 30790016974870) (lf 119311441666201) (lf 3293509)) (node (lf 14564139161) (lf 11658900736126696718364) (lf 133056612294850) (lf 128653061865496)) (node (lf 827445) (lf 15638077641) (lf 16175177963) (lf 13087752250))) (node (node (lf 83572548509830) (lf 62125695688721) (lf 6241820755) (lf 68726725247036)) (node (lf 10134659219) (lf 66524816023607) (lf 50583642390554) (lf 3309923)) (node (lf 50031738707979) (lf 12953526449) (lf 127558852821190) (lf 128653330300956)) (node (lf 127005875298439) (lf 1053962173196812426) (lf 132507057856721) (lf 128655746220096))) (node (node (lf 13624500363) (lf 32439284441139) (lf 48934106587159) (lf 3211529)) (node (lf 30238247673875) (lf 136352328261814) (lf 6241820701) (lf 3187075)) (node (lf 414364153013288980) (lf 1745091) (lf 136904835915977) (lf 16241279011)) (node (lf 58827026554891) (lf 15906611405) (lf 134706483716275) (lf 16241279043))) (node (node (lf 3154239499) (lf 133053122240658) (lf 5973401685) (lf 3309867)) (node (lf 118209782161559) (lf 103366643826858) (lf 1135028616763637916) (lf 131951059927056)) (node (lf 10537345169) (lf 1035937878814244998) (lf 130307900137643) (lf 138550143057966)) (node (lf 1548459) (lf 7583965201) (lf 112434676557187076642734132) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da2419c5250b2d 0x1bba41ac23f048a 0x20d641a86e9047a 0x14ba41bc3fb07d5) (w 0xd9a41cc3450696 0x1e4110483b873a 0x152424a871c907b 0x20a424a8720907f)) (q (w 0x210e09d81769083 0x14fa422c0c30601 0x127c1b348478a32 0x212e2a4861a9093) (w 0x68434f86bb0ce1 0x160a427c359109b 0xaba428c34f06a6 0xf4c41d4853856a))) (q (q (w 0x215e1f0836690ab 0x1b3a42cc13b02f1 0x165c336885b8dba 0x216c34d485d8342) (w 0x8ca2cbc3590b2e 0x6b410f485b83ea 0x3ec0dc82b090bf 0x218e13a82fe90c3)) (q (w 0x1d02432c23d0679 0x1d02433c80109b2 0x101c2864869861a 0x21b60ee822090d7) (w 0x16f2437c4850a19 0x21ce28688718c32 0x9e40094875867a 0x19a436f868690ef)))) (q (q (q (w 0xa72343c1a104de 0xddc0e24879857e 0xe541bf487b806a 0x21fe12685c890fb) (w 0x22062c5858d1002 0x220e11780590b0d 0x22160f5824d0b3e 0x191a443c0e302f5)) (q (w 0xce2444c1ff0406 0x166c2e3488b861e 0x223e250862e911b 0x1ec2448c6010bd1) (w 0x1e6a449c7c70646 0x224e44983310656 0x4a44ac5610c51 0x52400948978f96))) (q (q (w 0x1e7c3d18149828a 0x226e3e780129133 0x22640a58143028e 0x22763f480129133) (w 0x4a44fc7b50025 0x126c42448a18f3e 0x228e0dd822c9093 0x5560ab800d02a9)) (q (w 0x4a0abc25d05e1 0x7a411748a58f0e 0x1e2415f87f6914f 0x6ec15948a98f6e) (w 0x22b627783669157 0x22be3c484850f2d 0x19aa458c4a10c59 0x1a3e0d0868f0dc2))))) (q (q (q (q (w 0x1e02459c2d9055d 0x1a5c1ac48b58642 0x68432e8672916f 0xd64145884c8cbb) (w 0x19ce02a82328517 0xbfc06482a50026 0x18b2426c1e70606 0x7f417f48b98c02)) (q (w 0xbfa45dc3210682 0x8b245ec30100b6 0x7d42c348bf83ea 0x230e12883409183) (w 0x1612462c6010bcd 0x6ec11848c78a32 0x20742ad882a9193 0x233630086289197))) (q (q (w 0x233e3f9855b0fdd 0x8ca468c1bb0a85 0xc343a348d38376 0xc6419d48d5861e) (w 0x1d0c18687ac91af 0x1cac18c877e91b3 0xd341a9854491b7 0x204434782d091bb)) (q (w 0x7cc339830285a3 0x1a3e3b680128ce7 0x237e27b833302e1 0x172c2e4839f0acd) (w 0x1e9c094873c91c3 0x3dc13982ae91c7 0xe741d085cc91cb 0x1dbc242877c91cf)))) (q (q (q (w 0x7fc106858691d3 0x23b611d833c91d7 0x1e82477c58b0b91 0x7fc18348f18602) (w 0x1b7c32748f38602 0x684002866911eb 0x187247cc1df11ef 0x125430f48fb8a8e)) (q (w 0x23fe0ee822491fb 0x12480c23b0441 0x18ea327c6510c9e 0xc2419c46518bde) (w 0xaf415f87249207 0x241e2f8863c920b 0x14d2484c2c511f9 0x139431c490b835a))) (q (q (w 0x16c02e8588921b 0x24462c58584921f 0x103a489c63b03b2 0x24562e485cb073e) (w 0x245e02b80590b11 0x161248cc2bf0679 0xc24324491b8b36 0x101c2de491d8bde)) (q (w 0x1ed415f87e4923f 0x248e13385da9243 0x182a456c4eb1159 0x1b7c334492588aa) (w 0x1922493c1a10d5e 0x24ae26889298bde 0x24b60ff8205045d 0x10da497c26705e1)))))) (q (q (q (q (q (w 0x14442bc4931889e 0x24d62c5864a9267 0xa7249bc55d0b8d 0x162c2e34939835a) (w 0x24f622b864a9277 0x1a5c357c6df0d5d 0x25062a3852e927f 0x19224a1c6df0d51)) (q (w 0x8d42dd4945864a 0x1de411d86fe928f 0x252e109823d1293 0x18fa4a4c8351291) (w 0xb143e2494d8b1a 0x25462c685ba929f 0xd9a4a9c3130e61 0x159c2e3495588a6))) (q (q (w 0x256612e82b292af 0x18a24adc44d06cd 0x14443df495d8c1a 0x1594314495f8f7a) (w 0x258e2f7861c92c3 0x4a4b2c1c50565 0x23d434b49678e2a 0x23da47ac359000a)) (q (w 0x183a4b4c25f04ca 0x9d415946438c86 0x25b613a830692d7 0x173a4b7c3210605) (w 0x11543224971846a 0x25d61cb837c92e7 0x13f627e836509fd 0x13fe13a81ef060d)))) (q (q (q (w 0x1baa4bbc4570bc9 0x1dfa4bcc76500f2 0x40c009497b8c92 0x48c0bb497d8202) (w 0x2606072817692ff 0xbc24c1c2750bd9 0x17c430f4985861e 0x262626b84ba930f)) (q (w 0x262e1d483af11e9 0x26361cf83950a85 0x19124c7c5190bc9 0xc6419c4991841a) (w 0x26562f0860a9327 0x265e2bc82ed0bb5 0x10a4ccc58d0ae5 0x17324cdc02b0736))) (q (q (w 0x4ec25f499d8ab6 0x107c20b88f4933f 0x14bc2a681b29343 0x151c2e649a38a6a) (w 0xcf43108235134b 0x4ac25f49a7859e 0x8242e349a9875a 0xeb42bc49ab8b9a)) (q (w 0x26be0f48012935b 0x16ac1b349b1837a 0x26d647385c91367 0x5da4dbc07b02f1) (w 0x135c25f49b98252 0x26f604481789377 0x179a4dfc5a10b05 0x100c2db49c184ea))))) (q (q (q (q (w 0x168c30749c38a96 0x17b40e082a50c5e 0xe6421a85410bca 0x16141be897506c6) (w 0x167c2b449758a32 0x27124e3c603138b 0x179c22582a50c5a 0x27161b389c70bca)) (q (w 0x1de44e4c3fb0b6d 0x151c0e089c50aba 0x14643b6853f0a8a 0x135c31c49c58b16) (w 0x272e2f786050efe 0x11d41bb85e506ce 0x162c3b889c512ea 0x16242c283b9076e))) (q (q (w 0x25d600685190eda 0x25d42f681f904f5 0x1c2a4e2c00d0a32 0x36c071847b0936) (w 0x17a412e829e939b 0x273e071847b08aa 0xdbc4e8c48b08d1 0x41407189cf0ede)) (q (w 0xb144e28775001a 0x5da4e7c7650e16 0x274e0bf872b0256 0x1ba44eac07b02f5) (w 0x273c3b289cd13a6 0x1db44e2837f0ee2 0x167c4b049cf8a06 0x128c073870a93a7)))) (q (q (q (w 0x1dbc4ebc36f08d2 0x180c4e9847d0932 0x11a24ecc7750eca 0xdbc47489db81e6) (w 0x273c28089dd8ede 0x27143ba89d90efa 0xc1c3b349c58eca 0x276623e850c939f)) (q (w 0x277e301849913a5 0x277a4f0c0f302ed 0x1824efc603131e 0x1ba4038872b00c6) (w 0x14244db817909b2 0x1d9c2f2813b0afa 0x1dc423d84ff08aa 0x7e44b644ff8a02))) (q (q (w 0x11ec23e84fe93c7 0x1d9c09d817701b6 0xdfc280877113c6 0x25d227fc9c50eda) (w 0xfe4286497583e2 0x13543508359138b 0x1432d85090d2a 0x126c38580e101ba)) (q (w 0x1dac06d847b08fa 0x1dc421d87730e92 0x125428449e38a02 0x48c4f1817693cb) (w 0x1143b6837f09fe 0xfec3bc44ff92ea 0x1dfc2cd89e38a1a 0x1dc44f3c50909ae))))))) (q (q (q (q (q (q (w 0x11f422984cf13d3 0x27ae4ba860313a6 0x14224f6c4b10a05 0x1dc426789ef89a2) (w 0x27ac47489ed13e3 0x260438549eb89fe 0x180c4e984a313e7 0x11924fac9750246)) (q (w 0x196c34a86b50852 0x1dac07880eb000a 0x140c25881770e92 0x1dbc1b78123008a) (w 0x1dd421d85d111d2 0x1dbc4f589f512ea 0x36c42144ff89fe 0x5c4395497588f6))) (q (q (w 0x18e431d84db0612 0x181422c84570efe 0x15ec3b885e50bde 0x13fc1dc805300ba) (w 0x1c40bd44ff8b16 0x27d61b7846893d7 0x274c3ba847d13ad 0x277c2f2876f0a32)) (q (w 0x15f418349d78c06 0x1d9c09188770bda 0x1dc44e6884302ee 0x1db427f850106fe) (w 0x279e4f389f0939b 0x139428449f191d2 0x1dc40a4872b13ef 0x1dfc3b688e913da)))) (q (q (q (w 0x27c406485e90c0a 0x1db427f8013139a 0x80c2c449d793ae 0x25f41bf847a93e3) (w 0x3dc4e8870a93f3 0x4c13b80cf01b6 0x30c4b249d18eda 0x27e43b7836f13a2)) (q (w 0x115430184590efa 0x275c3b282770bd2 0x4c4f885190eea 0x27724b2c76d09fe) (w 0x9dc3b28775139a 0x17942f686030026 0x13fc4b2876d0af6 0xdf44e3853e939b))) (q (q (w 0x17941dd89cd0a02 0x1db427f89650af6 0xcac39544ff86ca 0x135c26c877f12cb) (w 0x25ee26b897b139b 0x1dc426781231301 0x114c385876f13da 0x180c4ef89d30946)) (q (w 0x275e26b850893a3 0x1ba24bdc4d112f5 0x83c03d840d015a 0x4ec0bc859f0412) (w 0xd4018896b0ece 0x27a423e847b0056 0x1c1b2876d12fa 0xae280877109fe))))) (q (q (q (q (w 0xfec4bec59f0ef1 0x17a413d897b0a16 0x14043b8802b1396 0xae27f80090b16) (w 0x9d42be88eb05fd 0x1a841ac49cb9306 0x25f24eec3f50d43 0x1ba24bec5ef1096)) (q (w 0x26044db870b02fe 0x1c4f3812302a2 0x1dbc3b289cb0012 0x1dbc1b788e913b6) (w 0x1dd427f89d10056 0xd943b683ba8057 0x180c4be877c82a3 0x54428088e90bca))) (q (q (w 0xac2bd85e50c06 0xae27f80070eea 0x14fc0a8c0350a81 0xac28c85e5138e) (w 0x1524297402b89fe 0x25f6079817a89ff 0x276a4e3c4d70a15 0xfcc1f549cb86de)) (q (w 0x277e18982f093a3 0x39e07382c5053d 0x18ba4f3c9a70ed1 0xfec28549e988fa) (w 0x27ee23e850893f3 0x25824fec3fb0b75 0x11f428349ff93f6 0x1df42a485b69403)))) (q (q (q (w 0xabc01981c49407 0x4ec17a4a05855a 0x282609189e0940f 0x1d9416c89410c55) (w 0x177c4b084a91412 0x282e28787750ede 0xac506c5a506cd 0x101c285402b8eda)) (q (w 0x284616c870a941f 0x2722509c58b1391 0x25845014a158a92 0x1dfc26b86390bde) (w 0x1dc41b383fb0b42 0x1db4280842b08da 0x1de43ba802b0b16 0x1a7c35d86d89407))) (q (q (w 0x100414683590bfa 0x270c2db861b0c42 0x1df447489d70a92 0x112c227877112c2) (w 0x16941b3843b085a 0x1db43b9876b1406 0x1dd4015858b0ba2 0x143c2974a038ef2)) (q (w 0xfc40b984c0942f 0x11ac07880eb1316 0x274c3be84650912 0x1dcc3a4876b06de) (w 0x113c225843b082a 0x10ac3b7842d0ee2 0x1db4501859d06ce 0xaba4e9c7750056)))))) (q (q (q (q (q (w 0x26443244a03818e 0x18041b3844d1323 0x28443b24a198b42 0x1a6e34d83589423) (w 0x162450dc3a70975 0x3cc14f4a1d8406 0x105426b8a1c943f 0x28643bf89d30a32)) (q (w 0x283250cc76d0056 0x1db450c8771085a 0xd41be4a0d8056 0x14fa50cc53f0a82) (w 0x23a42324a1d8ad2 0xac20a84750ede 0x14645068a1d06d2 0x156c314402b93a6))) (q (q (w 0xae2cf802a93a7 0x2802506c6010c89 0xb5c3b44a2187f6 0x28961b4847a9447) (w 0x2584513c4d113f5 0x271c3bf8601141a 0xac280877107f6 0x13444fc4a298ef2)) (q (w 0x268c00e85349457 0x1aec35f86790a2e 0x120c23f83590d3e 0x1d243b5850707de) (w 0x268e1fd836f0ee6 0x18ba516c3fb0a0d 0x1ec3744a2f8aca 0x25842688a209463)))) (q (q (q (w 0x28863bf8601141a 0x27b2519c0e50e15 0x12c1d949ed9452 0x1b7c41b83ef0d52) (w 0x120c23f83590d2e 0x1dcc3b583fb13b6 0x1dd41b787790ad6 0xab41878a228d2f)) (q (w 0x48c50581a305e6 0x268c26884cf0a6a 0x1a5c3b281ef0ece 0x161c28781d906de) (w 0x27b43b883b50b06 0xd9c1e0856b0ba2 0x1de4514876f0eda 0xac51087750056))) (q (q (w 0x1a7c1ac46978ef2 0x268e28785e48d53 0x1524425852f0bde 0x282e30785e493db) (w 0x28862a4836f0a5d 0x271a511c3fb13b1 0x12342cb4a2987f6 0x1dac28685b70922)) (q (w 0x1de41fd85490ee6 0x28a42b587750782 0x1de43be85010ee2 0x1afc28b852e946b) (w 0x12041ac869f0d76 0x1dac1b789ed0912 0x15ac2e887730e92 0x1de43be85490782))))) (q (q (q (q (w 0x1a5c51a876f0eea 0x156234bc76d06ce 0x1a7e2978535039e 0x283432383d511d5) (w 0x1ec1f649ed8c02 0xe9c51bc3fd146b 0x7f412c85870dd2 0x28e64e383f30b96)) (q (w 0xd9c34b89ed0efe 0x1d9a4f6c02b0eda 0x259609d812b12ca 0x271c3bf864b02f2) (w 0xf6420486e900f6 0xac4f6895707e6 0x27b634b876d06ce 0xfba51dc9410b8d))) (q (q (w 0xfcc20486e900f6 0x14043b7836f1476 0x28ee1da85830a1e 0x1dc249fc93f06b1) (w 0xd9c34b89ed1476 0x1a5e3ba802b0eda 0x28e24f6c3f3138d 0x180c24c89610056)) (q (w 0xe9c4cf4a398d2e 0x134419488eb0ece 0x180c0158a0d0c8e 0x28e43bf4a3b8d2e) (w 0x180c4ff4a399476 0x7f42e549ff89ae 0x28f64e383f31477 0x171c31483f31401)))) (q (q (q (w 0x142422e852f0a8e 0x161c1d384d71312 0x143c01589ff147a 0x1dbc34b86030bca) (w 0x12fa4ffc7751472 0x1d9c1d38a398262 0x13d4395832911d6 0x1dfc506864709a2)) (q (w 0x1a5c301802b13fe 0x1c2c072846893ff 0x18a251ec47d0946 0xdbc51e89419282) (w 0x27fc3b885010ede 0x1dd430185e50a1e 0xfcc28649ff8d2e 0x191251fc957147b))) (q (q (w 0x17c1dd4a4189d6 0x1dfa521c5850b06 0x291626884d70c8a 0x20dc28783a70b05) (w 0x1de2510c36f1442 0x23a43ba8a21147e 0x27fc015877d0ede 0x28fe51487789443)) (q (w 0x1914523c4d10a15 0xfec51f8a498efe 0x271c5244a4b8ef2 0x2926525895707e6) (w 0x1dfc51f89ed12ad 0x14043b88a490c0a 0xac34b89ff1442 0x27b619183008d2f)))))))) (q (q (q (q (q (q (q (w 0xfaa4ffc5470b91 0xdbc41b4a2186de 0x23a42a3861a9493 0x292e3be876d1432) (w 0x17c3b683bb0a02 0x17942f783650c06 0xac28c8583118e 0xc3c1774a4d8d2e)) (q (w 0xd043b38769149f 0x76431281fd03de 0x9dc0e04a5184ba 0x14fc2a080350026) (w 0x192c3bf8a0b14a2 0x17b402f81ff0bca 0x29341b383d5118e 0xac28c85830eda))) (q (q (w 0x156c2e346978d2e 0x29461b483ee949b 0xab2529c2bd0679 0x1d9a52ac2af0066) (w 0xb5c3164a5785e6 0x14761a9851c94b3 0x10d252dc0c101b1 0xd341c0443586a2)) (q (w 0xdf61a6837c8703 0xeea21cc3510871 0xd4421b43bb869e 0xdfe1a6837e886f) (w 0xefa1dec34f0779 0xd3c42a43bf869e 0x252619a894890ab 0x190a498c3511261)))) (q (q (q (w 0x6440f2464388ae 0x1556291855483cb 0xdd22fec5270bf9 0xd1c1d94375868a) (w 0x155e29185568767 0x17fa2acc5230ab1 0x149c2fd45ff8a4e 0x9c60c982708bf7)) (q (w 0x9b2137c19304dd 0x63c0d9426d8326 0x166629285988367 0x10a22cac5250b29) (w 0xd2421244298692 0x109e1a48426884b 0x6da0f1c19103c5 0x63c0da41b7831e))) (q (q (w 0x14560ca8514836b 0x145a289c1950a25 0xb5445a4517832a 0x237e03688de916b) (w 0x1a1a43ec34d10f9 0x1d8416846878326 0x23e60c888f885a3 0x26824c5c3471315)) (q (w 0x196400249a18692 0x196e32d80048cb3 0x12329c6530009 0x195c00246558caa) (w 0x195e33481a0800b 0x682334c66b0341 0x19bc0d0466b8cda 0x68633881a08cdb))))) (q (q (q (q (w 0xd62337c69906b1 0x1b7c35e43598d3a 0x1a6636f86a28ce3 0x1b3233ac6df0ce9) (w 0x1b84329469d8dc2 0x19a637086688ca7 0x1952337c6e10cdd 0x1b7433546558dba)) (q (w 0x1a6e36e869a8cd7 0x1233bc6d50ced 0x1b5433640058daa 0xd6636a83588cdb) (w 0x1962351c6bb0d65 0x1aec35446598d76 0x198634a86608d53 0x1a0233dc6950cf5))) (q (q (w 0x1a5434646818d2a 0x196e34a865a8d1b 0x144a28ac34b0a29 0xd2c28b45138696) (w 0x145629085148a2f 0x145a289c5210a25 0xd4c28d45178a42 0x1ace22789948d2b)) (q (w 0x4a35dc3530025 0xd0c00946bd8ea2 0x1b563e880128d9b 0x4a36ec7d50025) (w 0x1f7400946df8fc2 0x1d4639a80128dc3 0x4a4cac7e50025 0x1bcc0094a5d8fb2)))) (q (q (q (w 0x11ac0b983f094bf 0xeb45104a618982 0x8242b385cc9443 0x4c44ef4a6392ae) (w 0x2996153827a93bf 0x1302533c0e3053d 0x29ae09d8a69875a 0x12ea536c30d0671)) (q (w 0x3342f34a6f875a 0xf7c2e54a71886a 0x153c2a8884e94e7 0x29de02d815294eb) (w 0x32c4794a798602 0x29f632c868a94f7 0x119253fc12905e1 0x169c4ab4a8186de))) (q (q (w 0x25de22689769507 0x2a162f3844f0bd9 0x1de2543c13d03c5 0x193a544c7771332) (w 0x1aa445b867f150e 0x1241b8836b079e 0x15cc2bc84bb0982 0x1dac3b983ed07d6)) (q (w 0x1922543c3ad0e92 0x3ac32d4a8b841a 0x18fa546c17b01e2 0x274a547c31309b6) (w 0xdac47a4a918c06 0x136c4d44a9386e2 0x268e20a89a2952b 0x17a254bc50f0ae5)))))) (q (q (q (q (q (w 0x8d419d4a998c1e 0x2a7611a833c9537 0x38c4214a9f8b96 0x2a8e32d86b49543) (w 0xaba552c4150bd1 0xb1430f4aa785c6 0x1ec1ff83ec9553 0x2ab62ad89aa9557)) (q (w 0x1732557c25d10a5 0x2ace2ad8ab19536 0x25f255ac3250c95 0xdcc1f74ab780f6) (w 0x108c4c54ab980ee 0x2af625e84bf1577 0x18e255fc36907d5 0x38c0bb4ac18b16))) (q (q (w 0x277c2e984bc9587 0x162c4a345d38c7a 0x277e06d8176928f 0xd02562c3090675) (w 0xbc0094ac7856a 0x2b2e35486c69593 0x5e2566c65b0d91 0x1aa43684acf8256)) (q (w 0x1b142aa4ad18b2a 0x10409046698cd2 0x2b5609189b695a7 0xfba56bc593109d) (w 0x16342db4ad986de 0x181c2d1864495b7 0x2b7e303899095bb 0x28464c089e11421)))) (q (q (q (w 0x2862570c6070c89 0x167c2e44ae38ab6 0x2b9e2f7862c95cb 0x174a574c30f0675) (w 0x19122e9c4db0262 0x1244d04aeb8c16 0x15e441b83ed06e2 0x1d243b983ad150e)) (q (w 0x1a941ba4a8787f6 0x2bbe03883ec95db 0x2a4a578c07107e1 0x10541788465027a) (w 0x143c54285e504ba 0x15dc2b9836703c2 0x162c2d387670612 0x1124522897b0c92))) (q (q (w 0x1dcc3b684d109aa 0xeb42f787490ed6 0x2bce2cc857292f7 0x179434d850f0d9e) (w 0x105420b83f907ea 0xeb44bd84bb0a0e 0x16bc3bf876b0ee6 0xccc325497b8bde)) (q (w 0x1cac26885a715eb 0x162c54b4af789b2 0x10ac52285e5152f 0x1db457b83670c0a) (w 0x2be649f842695ef 0x273626889cd0c95 0x20dc1bac01f06e9 0x23d257dc3fb07da))))) (q (q (q (q (w 0x75c2aa4afd810a 0x2c0630f8aff8c36 0x1ddc1d685110ae5 0x1da2581c58b0b36) (w 0x196c3534b058672 0x2bec2118047003e 0x12ec25f883707da 0x13dc1b34b0787f6)) (q (w 0x2c2e3258b0989ea 0x1db409589650e56 0x286e50d858292cb 0x2c3634b8519082a) (w 0x16da587c2050c95 0x15cc57d88370a56 0x162c0158777075a 0x1b4a57dc4850922))) (q (q (w 0x114c4b94b118cba 0x265e4cb84c092e7 0xfb41f586a506e9 0x2c4e24885050cde) (w 0x154c2de81d10c39 0x2c5e23a8a1c962b 0x21d258cc58d0c71 0x6040bf8769106a)) (q (w 0x136424a872b0e16 0x2c6e1fd850b0a1a 0x165431c4b1d8efa 0x5e400d8abc963f) (w 0x5fc395812b02ee 0x1dcc28583fd0dd2 0x1b3c2ca4abd8e92 0xddc2ae853e8b2b)))) (q (q (q (w 0x2c86042865a8d9f 0x123424a8abd0e15 0x2af6284877d0922 0x2c4a591c50f0bad) (w 0x166c5818777075a 0x134c26a876b0ee6 0x2c0e24284d70efe 0x1ba4592c07b10b1)) (q (w 0x1dfc4e6817f0ece 0x1c2c26c872b09ae 0x1df4581877d092a 0x2c0e58e8779157a) (w 0x5fc0c189e70e15 0x14341f983fd0dd2 0x2af426c872b0efa 0x279e5818b1d0ef2))) (q (q (w 0x1de255ec3770a7d 0x1de2581c77d1636 0xd845214b1b93f2 0x4d43588426963b) (w 0x142c1fa84bf06b2 0x1dac3b983ad14de 0x2ca628c86ce964f 0x26244dd80bb084d)) (q (w 0x1afc28b852f07c6 0xfd41ac86a90d62 0x1dcc31c86130a16 0x166c3bf858b0ed6) (w 0x1ddc0158b290eea 0x1244242848d164e 0xe542e344278ef6 0x9643744b278732))))))) (q (q (q (q (q (q (w 0xfcc1fe85cb1657 0x2c0c213850b165b 0x109e3be89e711d2 0x2cbe2e5839f0b91) (w 0x1da2594cb290055 0x2cc611a825b067a 0xdd61f6837507d5 0x1db428c8b1d1619)) (q (w 0x96c2e64b0d8962 0x18e42d3877e963b 0x1db421d844106ce 0x109c2844b338b16) (w 0x11a400d83f0884f 0x211c3bb4b3586e2 0x2c4c1bb83ad166f 0x16dc2a385490eea))) (q (q (w 0x1a94282848515f6 0x1dac3b984910cde 0x1a962c584d309aa 0x2bee25a80b702ed) (w 0x196c57d81350981 0xfac1f683730092 0x1ddc1d685771626 0x162c35287790b36)) (q (w 0x121426b877f0e92 0x1dcc24886a10a0a 0x1a9626984d50ed6 0x2bd257dc5190b05) (w 0x136439584d10d4a 0x1dec47484d70efe 0x1a96213877d13ce 0x2c4e310828d0bf9)))) (q (q (q (w 0x2bda59cc42b0bc9 0xeb42b9850f0d9e 0x1dfc2c58b290eee 0x1cac2688af509ae) (w 0x1dec26b877f09b2 0x2bde2138b0313ce 0x186a594c6051671 0xcc45824b139626)) (q (w 0x17bc2fe86490522 0x1c2a59cc77f0c3e 0x60c3b482cf02fe 0xfac1fe86e91672) (w 0xd6436b8b130a56 0x15cc59483670706 0x169c3bb851b075a 0x1dcc3b6858b0b36))) (q (q (w 0x1354268877b0ed6 0x1dfc26c872b09a6 0x25c2295c77509ae 0x151c286833b07e6) (w 0xcc42f787690c36 0x14ac3258a450612 0x13443be8b0315ee 0x135c3bf84d90e56)) (q (w 0x14ae35289e7084e 0x25c623284b3106d 0x1dd428a8a87166d 0x1dcc35486bf0ef6) (w 0x2c4c2a3836f0ed6 0xda41b583590dae 0x13543b5877312e2 0x292a4b8c4d309ae))))) (q (q (q (q (w 0x1afc354838312f6 0xeb42b9850f0a2a 0x1dcc2c5859b0eee 0x1dfc26984d50ed6) (w 0x1de43ba877b09ae 0x1a94295876f12e2 0x2bd43be89e7084e 0x1dfc26c872b09a2)) (q (w 0x1dda4bdc42709ae 0x292e2c5859b0aee 0x192c4e6830914ad 0xfe44d080491496) (w 0x12d459a83eb07e2 0x25ec1b784650966 0x14ac3b789710ef2 0x13443be87490ee6))) (q (q (w 0x109c26b877f09aa 0xfc2213c6a513ce 0x1a8432d83b10102 0x3c428683f907ea) (w 0x1dac3b9859b0eee 0xa640d9452b8e92 0x14cc31081cd002e 0xfe42a7839307de)) (q (w 0x1dac3b9867706b2 0x153c144884e839b 0x261c30d863b03ae 0x73435884290be2) (w 0x162c295877f09c2 0x10fc3a4876b0ee6 0xdbc2328469016e 0xf241e283ea8727)))) (q (q (q (w 0x172412c840e8a57 0xd8c1b286778b8e 0x17bc30d854715d6 0x196a352c77d0c8a) (w 0xfac374804b00ee 0x171c1f9840b07de 0x255a03bc7490ed6 0x196a4b8c52907e6)) (q (w 0xfbc1f5804b0036 0x25ec03b897092f7 0x23a42348465016e 0x1dac3a4876f06de) (w 0x186c2a3854f0d42 0x1744352877f0be2 0x14ac0e686b10852 0x11a421f80b70726))) (q (q (w 0x1dac3b9836f08ca 0x1dbc26884270efa 0x17f430f407791d2 0x2c4c2aa819b03ae) (w 0x19bc35486c50db2 0x7362ae89aa8337 0x119423480b70851 0x1ddc2b983e30727)) (q (w 0x1dec28a81cd0056 0x153e1f9858b0eea 0x153c2f88aff130d 0x22dc36286bf0d5e) (w 0x1dfc26e866f0d52 0x1dcc1fc83f50b52 0x1dbc213877d0ed6 0x153e03b85af11d2)))))) (q (q (q (q (q (w 0x2dc214897b0d69 0x211a2aac46508d2 0x14324b8c02b0aba 0x1dda2a7c8e90a9e) (w 0xda41f189710ae6 0x1afc35785150726 0x1dcc1fc86a9116e 0x1dec2c587750ed6)) (q (w 0x26861eb83bc92e3 0x15524d5c3f90d51 0xcea4f3c3f906d6 0x96c30d87690c6e) (w 0x171c2e58547046a 0x14341f983fd0dd2 0x279c2d787730336 0x14320cdc76b0e92))) (q (q (w 0x2c020cdc19b0792 0x17c44e2866f0d8a 0x1744352877f09c2 0x1df43b587730336) (w 0x23a43b784d1084e 0x1de2a780770b5e 0x13743958af50efd 0x13442a7807709be)) (q (w 0x66e49f839280ef 0x1ac434b838306b1 0x1dcc2328393082a 0x1a5a2a7c77b0ed6) (w 0x1a963b68367085a 0x13a23bec2050b91 0x1792274c69b0d72 0xfec28646b9882a)))) (q (q (q (w 0x23a403b89e2927f 0x175405e842480ef 0xed42c14a4b8bae 0x12c1d94a578b3a) (w 0x1dc2543c3ef07d6 0x1dc2138aeb8a02 0x165e1e7859680ef 0x15ca57bc5490b6e)) (q (w 0x1a9257fc3cf078a 0x1dc2844b03876a 0x1aa43688b1e80ef 0x2c4e1fa850a8da3) (w 0x109c3b8850111d1 0x17c458c407780ee 0x23a652d8120884f 0x27c628c89f115f5))) (q (q (w 0x2cde2a283990a81 0xc0a59cc97f099d 0x20447a4b3b864a 0x2bec1ea8a42967b) (w 0x177c3234b3f8a32 0x2d0e13f83069683 0x2d161ce83a11119 0x7e45a3c1470605)) (q (w 0x151c29f87749693 0x16c430e4b4b86de 0x143c1b48b4a969b 0xfdc57f852b0b6e) (w 0x2d2e20a846495ff 0x29ea5a7c6170c79 0x211c3ba4a7b819a 0x2d4e0f7858896a3))))) (q (q (q (q (w 0x2d5619081ef0605 0xfde1fb85930b6d 0x5ea5abc4150bb1 0x17bc30f4b5981b6) (w 0x2d7613a82ac96b7 0xce25afc55d1119 0x1b6a5b0c61f123a 0x13942854b638cba)) (q (w 0x2d9e0ea855696cb 0xce2477c23511dd 0x13b41b34b69856a 0xfcc2854b6b89e2) (w 0x792559cab316db 0x16125b7c66b0cfa 0x166c5b8c64b03fe 0x2a1c4a188b696e7))) (q (q (w 0x120c1b783c516eb 0x2dde22183fb1492 0x1384565cacb0aad 0x14340ea838f09ba) (w 0x2de62db85bb0a16 0x2de25bdc2d70681 0x2df63bc83fb0b1a 0x2b9a5bfc6350ae5)) (q (w 0x18fa5c0c63d056a 0x2e162728b838626 0x150429f80350381 0x2e2614082b2970f) (w 0x142415a847d0c59 0x2cc42e74b8b8672 0x18a43178641056a 0x2e3615a833c9663)))) (q (q (q (w 0x1de437485611661 0xfcc1fd83fd08fa 0x1dc268850b0a12 0x3ac2354b31915a) (w 0x15841b34b8f8842 0xfe41fa8b3c9723 0x11941f583f10832 0x2cf61b78b35171e)) (q (w 0x2e4e24e849906cd 0x144c543845d0ba9 0x18d445b86711286 0x1434285847f0906) (w 0x18d61fd8b790b26 0x27ca4a1c55f1579 0x167c33b49f38246 0x156c4ae836306ca))) (q (q (w 0x137423f8506957b 0x2af431a8778972b 0x15ac308876b0ee6 0x1dbc03b85290efe) (w 0x18d63bd87710a02 0x2af629f83971431 0x15ec5cbca3d0b8d 0x128c1b3457b88fa)) (q (w 0x27cc2674b99894a 0x18aa4f9c44b0946 0x1c2c3b282d90c1a 0x119a5cdc0e501e6) (w 0x27cc5cd8b39082a 0x156c23e85010ede 0x1db42ad8abd0af6 0x11f44f1850100ee))))))))) (q (q (q (q (q (q (q (q (w 0x2bf22bdc7710c6a 0x2cf41f8847f0102 0xfd41fc836f171e 0x2a3435683b28c6b) (w 0x18d41f28179009e 0x1d243b5877307ea 0x1dc4280876f0ad6 0x2a1c270850a93c7)) (q (w 0x20404286550d56 0x1d243b589e307de 0x1dbc1b78b8f0ad6 0x278e3ba87710a02) (w 0x15ee3bf877b0af6 0x236c27689fb12b9 0x1ba412d87691566 0x13441f983fd0b9a))) (q (q (w 0x2572276c0770ab6 0x236e2ad89d308ae 0x20ee22983d91075 0x13442768a0111b5) (w 0x15844ae44ed80ee 0x4a417948db86c6 0x13442768b1a93e7 0x1dec3bf857b13c6)) (q (w 0x1df432544ed8ee2 0x14322bdc59b0ab6 0x17bc28785d508ba 0xda42af86290a7e) (w 0xe9c1da83eb06ce 0x278e280876f0eda 0x28062d188eb0c95 0xfec56e877b13c6)))) (q (q (q (w 0x278e03b857b0ef2 0x11f42cd855b172d 0x2bf6511877895bb 0x278e03b89e315ba) (w 0x280259cc2db0c5d 0x14043b78a49074e 0x14743b88b730ef2 0x13b43b889e30eea)) (q (w 0xcf412b876893c7 0x280615a8b2f046a 0x1db42768b3113c5 0x140450c44ed8ee2) (w 0x2de24f1c55b11b6 0x14a4308876b0ee6 0x2b2e0ea8aca967b 0x1de41fd858d1679))) (q (q (w 0x1dfc3b689e393c6 0x140455e4b3d80ee 0x2cf403b8b738ab6 0x2df43bb876d0a3e) (w 0x18443b587730a52 0x2cf63bf877700ee 0x83417f82e70ecd 0x162c10185750c76)) (q (w 0x17bc2eb867704ba 0x1dec4ae862906ca 0x2de646d877f0eee 0xdbc5bec5010edd) (w 0x1dc5bc85470a5e 0x1dec59e87750a22 0x98c2eb4b798eee 0x1a0432e81e30bf2))))) (q (q (q (q (w 0x18e25cbc7490ee6 0x1a8426e8b9b8bee 0x15d42db854d172e 0x16341d883ab1386) (w 0x1dcc3bc8a8907f6 0x2a263bb85110ed6 0xdbc1f18b7f1495 0x22dc36386af0d3e)) (q (w 0xfe41fa84dd0d52 0x11f4288850d0a12 0x1dd454485af16f2 0x1dac3b9877f167a) (w 0x1dc43bd80770c22 0x286259ec4ed0eee 0x18bc2d485011402 0xfaa5bcc76d0ab6))) (q (q (w 0x284231ac36f0c6a 0x18d41d384cf0246 0x18a42f785d5082a 0xdbc29785470c5e) (w 0x2df43a4876b0ee6 0x28463ba851100ee 0x25ea5bcc07716f2 0x26e45bfc46101d6)) (q (w 0x13a435083290ece 0x1dcc2c5858f0c96 0x110c31987490ed6 0x16ec57f8aca972f) (w 0x1dbc2418b970b6e 0x14a4308876b0ee6 0x1434285844300ee 0x2cf45bc877907f6)))) (q (q (q (w 0x1dec3b8876d0a3e 0x1dc428084ed0eee 0x13b43bb877b1422 0x2dcc57e4a118ee2) (w 0x19e257ec0770eda 0x73c01081b30cb2 0x2e3c4ed84690762 0xdbc31a852f0a6a)) (q (w 0x14443a4876b0ee6 0x2cf621f86a095ff 0x2bf43ba8aff16f9 0x1dc43bd8a1108fa) (w 0x13b43bb876d0a3e 0x147c4f180769423 0x278e3bf87770eda 0x11fc35486c70d3d))) (q (q (w 0x18d457f83ab0906 0x1d243b5877306de 0x2a242d78b7d0a22 0x1dc30889e30eea) (w 0x27ec3bf87770ef6 0x13b45088b3109a2 0x26fa276c7710eda 0xca43254635876a)) (q (w 0x9fa4f1c5a3137f 0xbfc508c3030192 0x2bf62d9863e9513 0x204042865b0d59) (w 0xdbc5c783ef150e 0xd94560867695ff 0x156c4e9895d0bde 0x9cc1594b318efe)))))) (q (q (q (q (q (w 0x135c46d8b3096e7 0x2cc603b84ed0efe 0xac4227853b08f5 0xb6407f862f0c5a) (w 0x2df620a847a96f3 0x2cc43bf8a3f09d9 0xd942cf8a429663 0x1de427684b10eda)) (q (w 0xad457386d0972f 0x1da44c4833d0836 0x160c11a825b074e 0x2e5c1b3859d0b96) (w 0x15ac3b587730eda 0xfd41fc83f309ae 0x1ba41fd87790ef6 0x13b403b89c707fa))) (q (q (w 0x271c1fd877911b6 0x1dfc03b8b310a3a 0x168c57a46d189da 0x2b9e2688b6c8dd3) (w 0x166c2bd855b0b8e 0x1caa598c0770af7 0x2e5e26884d90dd2 0x1b44598877913f2)) (q (w 0x2e5c3684b3189da 0xf4c51d4b9789da 0x166c2c18a430b0a 0x14745cb8b1b0eda) (w 0x13b425886d11662 0x290e1fd8ada8da3 0x23d2598c7770ef2 0xdcc1b6804d0b22)))) (q (q (q (w 0x144429785790ae6 0x26ec598855b0eea 0x1dcc537841b0846 0x1dec03b87490ed6) (w 0x13b426b8777075a 0x19dc3bc4b318a8e 0x17bc31c858b0b1a 0x2574314836306ca)) (q (w 0x13b426b877700ee 0x19de368877f1662 0x134426c8af50e55 0x10741c38b0692bb) (w 0x162c4ae8a6f145a 0x1de41fd88370b6e 0x1d243b585290ab6 0x151c33b83ad00ee))) (q (q (w 0x1dec27686d10eee 0x784211865a960f 0x27343508767132e 0x1dac3b984d509a6) (w 0x15cc2c585790e92 0x19fc09d81e2932f 0x12fc211804d0cb2 0xdcc1b6899714de)) (q (w 0x1dd4288852f0af2 0x1dec3a4876b160e 0x13b43688777075a 0x12fa583c5470cee) (w 0xe24565496592ca 0xfec41b85bb0b6e 0x1dcc2c585a90ef2 0x2e5e29486110ed6))))) (q (q (q (q (w 0x171c29f83f3157d 0x13545cb895c957f 0xb5c582495d89a6 0x175c17382670eca) (w 0x18a431785ef056a 0x15e42c589cd0ece 0x25743ba85110ae6 0x1b443bb83ad0ef6)) (q (w 0x2c1c03b867709da 0x273655f877892bb 0xd9c1e08b9712c9 0x107420d876f1286) (w 0x1db428f877b14de 0x13b43688777075a 0x2c1c314860712ba 0x273a33bc67700ee))) (q (q (w 0x17bc2eb825d05da 0x15e409181d90c52 0x19dc3ba8511097e 0x1dec03b8b0712ba) (w 0x13b43688777075a 0x1b4620d8aba8cef 0x19dc4aec47d13ad 0xccc326496589da)) (q (w 0x13642c5872b0c9b 0xfec51685b709a2 0x151c311855b0ef2 0x1dfc33b847d09da) (w 0x19da4e7c07712ca 0x2b743bc4abb9446 0x1dfc33b80771576 0x22343bc4abb92ca)))) (q (q (q (w 0x273255fc3f307f6 0x14fc1b488370b5a 0x19dc03b876d1726 0x27364e789650efe) (w 0x147c4e78abd0ced 0x17324e7cabb0eda 0x27344e74add87e6 0x27363b68abb0a3e)) (q (w 0x27341d68abb0eed 0x291428449cd89da 0x11f43b68b930b42 0x25943bf862309da) (w 0x2a024e7c0770cee 0x265c2844a45883a 0x1dfc297837306da 0x1ddc59883ad0a22))) (q (q (w 0x29143b78547139e 0x13b423e89cd0eea 0x14324e7c6770ef6 0x11f44b2877f157e) (w 0x19da4e7c9cf0cee 0xdb44cb467793f6 0x2aee28883ad06e6 0x14d41fc801d132d)) (q (w 0x19dc55d83eb07e2 0xeb428889650efe 0x27343ba89cf0eee 0x1a5a276c77b09da) (w 0x14641cb8abd08de 0x172a237c76d108e 0x7bc17f467787e6 0x2c0c4f8496584ea))))))) (q (q (q (q (q (q (w 0x22b450649978abe 0x273e12c85ce939b 0x732559c30f1565 0x121c2864abb873a) (w 0x2c0e16c870b157f 0x2baa582c2750601 0x2a043ba4b0792ba 0x1a9420a83b515f6)) (q (w 0x2bee3b886970056 0x146c1b78b4b0bc9 0x290c3bc855b0eea 0xe843118afb0eee) (w 0x11f403b876d0a8e 0x2c1c3b784ed12ba 0x28b426e855495f7 0x28ca598c3fb06de))) (q (q (w 0x11a420a8697094a 0x1dd41b7847d08ca 0x1dbc276807708de 0x2b2a237cafb160e) (w 0x2e542dd84e113ce 0x16345218b31145a 0x2ccc23249e787f6 0x25c42b984dd07c6)) (q (w 0xfcc1fa85c70b16 0x2aec55e850f13b2 0x11f42e8876d0eea 0x28ce3bb877f0ede) (w 0x66a2aacb950aa9 0xfe41fa850909ba 0x1de4519836f0aaa 0x2bec237877713ce)))) (q (q (q (w 0x1dfc4ae8b070ede 0x18443a4876b0ee6 0x11f403b84ed0ba2 0x13445458a0c88df) (w 0x11bc30089fb0aab 0x24ea237c07709da 0x135c283863907e6 0x156c4e985ef12bb)) (q (w 0x11bc03b8a2d0ef2 0x162c5864a3389ae 0xfec52185b70eee 0x1dc2a3855b0ef2) (w 0x2c6a545c4d709da 0xe1c1f54abb93a6 0x10f405d8af907f2 0x29bc2c88acb9376))) (q (q (w 0x162c5868777075a 0x1dcc55d85ef0c72 0x1dc27685d10ed6 0x28ce51984d708de) (w 0x146c35cc6b914dd 0x28fc3bf4abb8eee 0x14bc1f1850a947f 0x12ec1d385830a1e)) (q (w 0x2aec34b802b082a 0x13b43b68a3f0ac2 0x28cc3ba84d700ee 0x286a015c5470efe) (w 0xf8e34b84150bba 0x1ddc1d68acb14dd 0x15841b383c107c6 0x18e42c589f90ef2))))) (q (q (q (q (w 0x1db401585ef0c06 0x13b42e8876b0ee6 0x1dfc4eb84d700ee 0x1a5e514877e8057) (w 0x13b426b8a0107c5 0x10f41c38af89403 0x173a50dc50707d6 0x28ce1f983fd1656)) (q (w 0x16444dd80bb1436 0x28043bb83ad14de 0x18e42c586970ef2 0xac314862f0bde) (w 0x13b42e8876b0ee6 0x1dfc26b846f00ee 0x11fc1d486a88057 0x105423284bb0906))) (q (q (w 0x15ac28b85e50d7e 0x23d21d4c50f0ba2 0xfe41fa8047003a 0x26ec1f88417083e) (w 0x135c1d68a6f1442 0x15841f1441786de 0x17bc31c858b1636 0x14cc20b87770752)) (q (w 0x2a2c3ba836f0a5e 0x1d243b587730a8e 0xea626b807709da 0xf8e237862900ed) (w 0x14bc18b854d15ad 0x1afc16d85170ed2 0x120c24386a90e16 0xfec5168593172a)))) (q (q (q (w 0x1dcc3178a010ef2 0x1dc2e887490ed6 0xdbc2b5863d08de 0x162c2768b0d0eea) (w 0xea41f185ef0c72 0x11744e8441789ae 0x18e42c5895d0b8e 0x29bc2c6877909ae)) (q (w 0x18e420b8777075a 0xea426b83e30bde 0x2bac015c77f0056 0xdbc50b8a568753) (w 0x156c2b087750d4a 0x265c3ba43e38a8e 0x1a6c3558a8706de 0x28b41fb8b950906))) (q (q (w 0x15ac1f1877907f6 0x1dfc03b876b0ee6 0x1dbc276802b0ee2 0xce21fbc5470752) (w 0x12ee32e8417862e 0xb643b487650352 0xf04350870b05b6 0xd9c241847f090e)) (q (w 0xad420a842d08ca 0x1dcc3b6862d0bca 0x11bc03b87490ed6 0x13b401587710efe) (w 0x2cb41f5459386de 0x17bc31c858b0ada 0xdbc29785330b26 0x156c2b087750a36)))))) (q (q (q (q (q (w 0xfdc3bb8a430ef2 0x1dfc03b876d0a8e 0x2d421d4c3a90ede 0x142a1fbc36906de) (w 0x17bc31c858b1466 0xea44fc87790c52 0xea63bf846f00ee 0x265c3ba8b771661)) (q (w 0x1dac3b98a430eee 0x1dbc3bf85d10e92 0x1dc403b83a90a02 0x15b62a384ed0056) (w 0xe9c1f084091461 0x1cac03683eb07de 0xd9c2d5877f09ca 0xdbc29985930c06))) (q (q (w 0x1dd41f1851b0a8e 0x1344280876f0ab6 0x13b401587710752 0x1dc2b687790ac2) (w 0x14140cd43e38eda 0x1dd41b783e307f2 0x1dcc2b687790ab6 0x138426e85d10ed6)) (q (w 0xea4280876f0efe 0x13b4015877100ee 0x1aac241869a87c7 0x15ac1fb8a870a9e) (w 0xfde2e8876b0ee6 0x1da42a7c3170cb9 0x18bc2f782db0c76 0x1a840ea870b0c52)))) (q (q (q (w 0x279c1c785bb090e 0xfdc3bb8a430b1a 0x1d243b5877307f6 0x138426e85d10c22) (w 0xea4280876f0efe 0x13b4015877100ee 0x9c21fbc3e308de 0x72414e82a101da)) (q (w 0xce418783170cba 0x1a3416d8769067a 0x120c24386a10e16 0x1dcc58187650a1a) (w 0xad42e887490ed6 0x14043b783e30c5e 0xea43bf84dd09c2 0xac03b846f0ee2))) (q (q (w 0x25c42e340ed89da 0xd64358839306de 0x3b41f983f90a0a 0x1dbc1f183f70ef2) (w 0xea426e84e10a02 0x1dfc2e8876b0ee6 0xae276802b0ee2 0x2834323832b09f5)) (q (w 0x16a432340ed8c02 0x156c3b68aba8753 0x180431489f90ef2 0x1dc01584ed08de) (w 0xfde2cd8b2c87c7 0x22b41b385a71419 0xf8c3b8456d885a 0xfdc28d85e50ada))))) (q (q (q (q (w 0x1de42ad85610a16 0x1804314876d13f2 0x1dc276846f0056 0x13b401586010aaa) (w 0x29c42f2402b80ee 0xf8e059865880ef 0x28121fbc3210681 0xc4c2e9446f84ea)) (q (w 0x146e2d38b9889db 0x25822aac12302f1 0xd9a2c9c3630c0e 0x156c0e245d3889e) (w 0x176c14385fe8d1b 0x168c32342878baa 0x1a9612c85ca8d2f 0x2b7c1b346ab8b3e))) (q (q (w 0x22b457083668e17 0x5e40938a8c8e93 0x1db61b184fa8ecb 0x14c23b9c2430cb9) (w 0xbfa0d4c5510352 0x1b642fd4775864a 0xf544aa47778d52 0x255627986488ef3)) (q (w 0x1dda4aecb630bf5 0x17924b8c291088a 0x274621589978c06 0x25c631f89710c71) (w 0x166c5a2897306cd 0x279e13c830692e7 0x9b24adc3d512b5 0xe34297426d8d12)))) (q (q (q (w 0x280622584388d13 0x285e29f83a11439 0x193a50dc5ef0bb1 0x16d419e407380e6) (w 0xc022dac50d0c42 0x9741564a2190ee 0x191441d86289463 0x28fe2df86449467)) (q (w 0x10da538c0330209 0x8243234a8b819a 0x2b2e11a83409577 0x12f256bc4550c19) (w 0x31c0094adf8262 0xcac39640c78066 0x2b8626b84d90f32 0xa2a575c1f30605))) (q (q (w 0x57c0e883cd088e 0xc3419d415f82c2 0xa2e1fe850c82c3 0x275a1e6c2cf0f2d) (w 0x27dc3964447892a 0x2c0e28c858895f7 0x1e5a583c1d9045d 0xb3c19c4b0d892a)) (q (w 0x4cc09b865a9637 0x105e16484169657 0xc5c19c828d0c79 0x2cc611b8656965b) (w 0x2cce18582c70671 0x1baa5a5c2370341 0xb3432e4b5187fa 0x2dde0a5830296c7)))))))) (q (q (q (q (q (q (q (w 0x2e5601782270381 0x2e5e22a844b0bc9 0xc0a5cec08d0461 0x14645cb4b9f83ea) (w 0x14e42e282309743 0x2e96126822e9747 0x8ca5d3c44b0869 0x5ea5d4c23103fa)) (q (w 0x162c33b4bab81ca 0x16141eb83ba975b 0x12b25d8c589175f 0xc02255c4ab06c6) (w 0x82432544ad84f2 0x26625dac2051767 0x32417f49a39346 0x8142e54bb78606))) (q (q (w 0x2eee05c88f89773 0x175a5dec1a30445 0x9344704bbf84ce 0x2f0e1e9840e9783) (w 0x4a5e2c2bd0671 0x9ec2f64bc7818a 0x2d0e0f98b429793 0xac25e5c24515d1)) (q (w 0xc3c4784bcd8376 0x80c2e448f18612 0x2f460e08544979f 0x160a5e9c1dd043d) (w 0x23da5eac5890406 0x13ea5ebc1af034e 0x2f66324864707be 0x18a25edc23f0dd9)))) (q (q (q (w 0xa725eec5ef08fa 0x148447b4bdf84ce 0x95c1fb4be18696 0xbc018854497c7) (w 0x2f9e2a385b897cb 0x28c25f4c6010bc9 0x68c10f4a318346 0x26961f989a497d7)) (q (w 0x2fb612f831105dd 0x25625f7c5ad0c95 0x14ec0e249598346 0x2fce28887fe97e3) (w 0x175a5fac58d0c75 0x18044e04bf78a22 0x168c194864697f3 0x1794066827b17f7))) (q (q (w 0x16225fec6010bce 0x6221ebc58507ae 0xfec2de4bff8942 0x300e0d682249803) (w 0x5ea602c3a10ac9 0x30260718c078112 0xfb2605c1ad0445 0x27dc3a04c0d87f6)) (q (w 0x24fc3c94c0f9056 0x304e49f88169823 0x30563d581290e81 0xeea60bc59f0b09) (w 0x162460cc30300ba 0xd9c2168585041a 0x33413d81ef07ae 0x306e2f283510bce))))) (q (q (q (q (w 0x30762f284cb00ed 0xd8c60e842f1831 0x16242c2820d1836 0x33413d81ef07ae) (w 0xaa217c5e70bca 0x306e0918c19937a 0x301a60ecc070055 0xdbc1f84c1f81b6)) (q (w 0x161410683029843 0x78c32c867e9847 0x1c0412787c2984b 0x8b402a8ac8984f) (w 0xc0c5db8ac9845e 0x182a615c1e71853 0x30b6325864708ae 0x30be0dc80fb0565))) (q (q (w 0x30c62f38a850c1d 0x142a619c3ad0f71 0x30de2728c3587fa 0xdf261cc2a505bd) (w 0xdbc3db4c3b966e 0x32c2f44c3d8f7a 0x31061948a88987f 0x182a621c117019d)) (q (w 0x16a45e0493d927a 0x311e2d18584988b 0x24b41814c4983d6 0x24f43044c4b83ce) (w 0x135c26c87468c13 0x1d1424a8706927b 0x201424a8718989b 0x31462098856989f)))) (q (q (q (w 0x1722629c4d90e5d 0x1b0428a4c558b36 0x31661d683ea98af 0xaca62dc3ad07d9) (w 0x7b41814c5d8372 0x1ce4272880698bf 0x17c43804c61927a 0x18043234c638e0a)) (q (w 0x319e0fa8bb098cb 0x12b2552c5ef1549 0x6f41184c3f987e 0x16fc2064c6997ca) (w 0x8c2635c3db073e 0x2f1c636c02d0066 0x31c615882ad18df 0x2c241ec88ad09f5))) (q (q (w 0x7ac60b4c7388ae 0x31de13b851d18eb 0x31e63158c050c59 0x183422a8363145d) (w 0xd842094a2f98f2 0x121430f44118822 0x31ee1b2840e8827 0x31f610182090459)) (q (w 0x147263fc5490b71 0xcac5bb4c818bbe 0x320e192834096ef 0xfbc1c880190071) (w 0x661fe809f0a1a 0x27e3238c730c95 0x8ba1c8c55b0b91 0x117434f4c7380e2)))))) (q (q (q (q (q (w 0x32160ee857488bb 0xd9a643c3ad097d 0xe5c4234c898816 0xa943174c8b8742) (w 0xd9a646c55f166e 0x1740ac4c8f8abe 0x324e16b83f69923 0x14d2326cb090c99)) (q (w 0x121c3924c958a22 0x125438b4c97890a 0x178406682809933 0x327620a85ec9937) (w 0x325e64b8c990fed 0xaba64fc3ad1049 0xe8c0564ca19936 0x3296243871e9947))) (q (q (w 0xd02653c4870e45 0x8b2654c249065e 0x314140405780ae 0xa7a655c2b1055a) (w 0x220a656c2b904be 0x15c118488383ee 0x32be12285ba80af 0x32c626889350b75)) (q (w 0x196a659c3fb0f25 0x147a65ac6a100fe 0xd44063451f86a6 0x32662428c98818f) (w 0x256a3bcc34f0ef1 0x1814520495b86a2 0x31760818c5c9483 0x2be25f0c19517c1)))) (q (q (q (w 0x149c3bb4af98692 0x15b61a8856c8eef 0x2de2612c1911849 0x63c5eb4b798932) (w 0x29d62918a7497af 0x24604880070125 0x160c2c2805f0775 0x30fe13c8c3e8127)) (q (w 0xfda5a1c00d1685 0x26f43b34cb785c2 0x2e260dc8b888ecf 0x211c28c815106f9) (w 0xdf61ed840e82a3 0xd0265cc5110a61 0x14ec0e34cbb85c2 0x940d94cbd806a))) (q (q (w 0x6ce1fe8704804b 0x8b265fc3fd0dc9 0x4444f4cc18406 0xdbc2994cc3801e) (w 0x1c40d18230998b 0x33263608516998f 0x712665c3d30775 0x2072666c2810012)) (q (w 0x2942e54ccf86de 0x6ec4704cd1811e 0x335601682b099a7 0x26ba66bc1bb18f1) (w 0xac24d7ccc304ee 0x16c5644cc399ae 0x150459b856899af 0x20742a4883099b3))))) (q (q (q (q (w 0x33760fe88c699b7 0x337e40c85491059 0x1fe261dcc3b0a89 0x54a670c7f50be2) (w 0x7ac1164ce38186 0x339e1d1804299cb 0x33a674c167030d 0xa9417f40cf882a)) (q (w 0x324e12b8c9299d7 0x192a676c0ff055d 0x18241d44cef8b52 0x80c17f4cf18b52) (w 0x33d612483f699e7 0x33de41585f1104d 0x33e63a284db1009 0x1e5a67dc66d0d25))) (q (q (w 0x1740a94cfd8be2 0x187267fcbb70606 0xd3c5a94d018a92 0x32c2f64b5386a6) (w 0x49c092865a9a07 0x341e070865a9a0b 0x8ba684c3270605 0x30c1834d0b84a6)) (q (w 0xcc1574d0d855e 0x25425aec27516ba 0xdec2a14d0f87fe 0x3ec0904d118d2a) (w 0x33560178cd49a27 0xe761cf839d0c5d 0x24b268ac2750c19 0x8ca68bc30700aa)))) (q (q (q (w 0x345c17f4d198372 0x346e10280569a2f 0x1612686c2731a19 0x4041574d1d8412) (w 0x34860dd82ac9a3f 0x2a9625e8aa50c79 0x1422691c14d1591 0x2b5c3174d25890a)) (q (w 0xa7a694c62b1a4f 0xb743164d2b84ce 0x29ee53d85e89a5b 0x2d5c267812305e9) (w 0x2eda2b8c3a70ae2 0x169c2074b5783ce 0x1ba697c5c90b9a 0x192c108816d014e))) (q (q (w 0x2f542d481fb0b96 0x1be007834f06ba 0x169c053c09f0b95 0x181c28e806f06ce) (w 0x3ec0c3406f8c02 0x4a439c416d8562 0x34ce0bc88591a63 0xd0269ac55b170d)) (q (w 0x7741774d3784ae 0x34de1978d369a73 0x1ff269dc6010c55 0x4ec6984d3d8a22) (w 0x34fe1d6899e9a63 0x191a6a0c1ad17bd 0x18941d44d43864a 0x95c69b85c91a8b))))))) (q (q (q (q (q (q (w 0x17226a3c5a9065e 0x38c38b4d498c4a 0x27943874d4b81e6 0x353e4f287229a9b) (w 0x1e826a8c12b0e5d 0x1e226a9c70f01ca 0x352e6a5870d01ca 0x35560d680e30e39)) (q (w 0x206a6abc25d1409 0x21626acc797035a 0x2241f84d5b80f2 0xa826afc36f1abb) (w 0x12447b4d6181e6 0x2b0a6b1c223043e 0x7bc6234d658252 0x35a60ec821e9acf))) (q (q (w 0xcea6b5c2050459 0x9941514d6d847a 0x1340f24d6f8166 0x4a0f2c2ef05e2) (w 0x196207cc0f901fa 0x14b45ef4d7180fe 0x255439b452d8c3a 0x1f024aac7f90fd6)) (q (w 0x321241ac94b106a 0x3413d494b8b1a 0x35d6152822c9ae7 0xd7c5054d7785fe) (w 0x17a26bcc35306a2 0x6ec63e4d7b84ea 0x35fe03c81789afb 0x142a6c0c4dd0d51)))) (q (q (q (w 0x1244350840115ee 0x60464b4af7891a 0x123424886a89b07 0x361e1068c289b0b) (w 0x1b6a6c4c1d90aed 0xa442fe8d8b8ee6 0xce4310861d091a 0x14342c78d849b1b)) (q (w 0x2bf42854d858b6e 0x1374146877695fb 0x253431d833909c2 0x13743504d8f8b1a) (w 0x11143bb4d9189c2 0x142c31c85090802 0x363c18b87731b22 0x17ea4e1c58d1386))) (q (q (w 0x16222fdc28d1b16 0x12444e24d8f8772 0x36062708d809b27 0x36560df80fb0561) (w 0xce26cbc5d11955 0x5fc37a4d999152 0x36760dd8cd89b37 0x87c110801d036d)) (q (w 0x16e420088329b3f 0xc2c5b148338b7a 0x2d8e11e833b10ca 0x368616182b90cb9) (w 0x2be268bc1f31a2d 0x19d46cf4da38176 0x10b41b34da58cae 0x367c224884a9b4f))))) (q (q (q (q (w 0x195c24686750a12 0xb240ee8b630d42 0x2efa425c865059a 0x10926cfc7f519c2) (w 0x942984da98276 0x8ba012c54909fe 0x36b648b8dab83ee 0x1cda6d7c1830e6d)) (q (w 0x2f9461d4db18302 0x36d632d8d909b67 0x1cda493c9270849 0xc8c4a68db789ca) (w 0x2d3c2844db98612 0x364c32e8d91169f 0xce26ddc4170672 0x4dc3274b4f969e))) (q (q (w 0x36fe11a8ae89b7b 0x1eda6e0c55b0c55 0x24fc3f94dc39b32 0x1edc1878d989b8b) (w 0x4dc04288f69b33 0x99414b82f302f6 0x1d4c3f687c9149e 0x16526e3c2b7061e)) (q (w 0x4a439b45958cd6 0x372e10183909b93 0x371a6e6c58d0ae9 0x371e18783390576) (w 0x1e840ec87b70f12 0x161c1da87ea9b9f 0x11f45cc859d13ae 0xf4c2e54dd18f96)))) (q (q (q (w 0xd9c2cf824d0b0e 0x18b431786030ac2 0xad415e87171ba2 0x14ba6e8c7cb1116) (w 0xa540f24dd3870e 0x19ac287867d0a62 0xc3c31d858b0b0a 0x17bc2a382b70576)) (q (w 0xad4511862d0c5e 0x1fbc6e887f31116 0x1fc410987530fda 0x162c328842e9ba3) (w 0x3744328c8c70a32 0x1edc18787891b32 0x222c3db4d998fe2 0x19ac33e81e49ba3))) (q (q (w 0xadc18787530fda 0x99c3db8dd10576 0x84c6cc87890fea 0x151c6e9850c9b33) (w 0x36442e48247080a 0x162c2b787f30d0a 0x8d44e1866b0cba 0x371c574863b0c7a)) (q (w 0x84c3a987ed0f92 0x179c2f787ef061e 0x222c15f82bb056e 0x15ac3db87890d2a) (w 0x27644e9466b8ba2 0x18ec37a85ef07fa 0x29342e6858b04a6 0x9341c846858ab6)))))) (q (q (q (q (q (w 0x274c2f7863b0b16 0x1a141f9850d08fa 0x151c5ee850c8d0b 0x163452183fb0c76) (w 0x22a418786850fe6 0x36643db866b1116 0x17dc35884248cd7 0x4ec2eb85db0cda)) (q (w 0x17de18782f10266 0x3bc151801d02f5 0x17dc0f0813317c2 0x1d4c3f68a4f05e2) (w 0xaec15b8267061e 0x366433587f51ba2 0x1e843db87891b9e 0xbc414b8176803b))) (q (q (w 0x1fac09d82f08cd7 0x270e122891e8d0b 0xa8a527cc370e6d 0x6046a54bdd8346) (w 0xbcc0388b069b33 0x1c41184b0782f2 0x373e6a5817a9b8f 0x93c37a807b0302)) (q (w 0x374e0c186f49ba3 0x6046a5817b00f6 0x743d081290e6e 0x375e0c286f49bab) (w 0x5dc4db8dd99a96 0x7600e8dd51bb7 0x271a6eacc970c3d 0x101c5b24ddd880e)))) (q (q (q (w 0x378659586a09bbf 0x378e3c48bc50e2d 0x5ea6f2c0ef0c9d 0x195c32780ef00ea) (w 0x2ba419c8241056e 0x26140998137061e 0x1fb43e4817f0dea 0x7412e87890ea6)) (q (w 0xc3c6f14de78f42 0x37a653f87369bc7 0x7412e8de31bce 0x378e3d087b7061e) (w 0x8aa6f3c31314fd 0xa8c0ec81a31ba2 0x1e240bd807105de 0x379c39b81811a96))) (q (q (w 0x1e8400e825d1bc6 0x1d409988f68457 0x5ec0bb82c1008e 0x1bd41158311053e) (w 0x352c38b87890306 0x9746f387370302 0x1fb43a987a1003a 0x1fca00ecde30f92)) (q (w 0x18043168c650a36 0xcec15a88a9048a 0x1d63db87cb0672 0x16a43258b2f1611) (w 0xb0619987f88457 0x319432483df1731 0xad445486010c5a 0x1f2c11a82c1067a))))) (q (q (w 0x146e3db801d0ff2 0xb0247dc5ef11f5 0xba44db42c1803a 0x1fdc66081a310f2) (w 0x1e84324864b0c02 0x374600e87f90f12 0x1d46e884f30a05 0xb043db801d0ff2)) (w 0x1d60bf86f50a36 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(12,9740097065692600344590),(14,7896044233145682206806),(18,727945317275275029472891748392),(21,1425454),(43,96768768655499),(55,42041886293352739263389674453727576238),(57,117570471080872700977209350),(58,4929155430059472405825809212973142),(59,9003105606939157643476),(72,11678122127),(73,1062978719844090060),(79,9335115465721481019580),(83,76473450484228299546919088),(99,116009685147786),(103,6567734527056520831059),(115,544983387359035417),(118,626472924476854018960980017339),(124,968380582781444234),(164,986394981559394438),(168,8966176093294126874824),(170,119859250954395),(171,98410317701146),(175,1115162498626862568999740453831568170053509146),(176,35738087718941),(182,6789226069126859063431),(205,18943527403751223005433429638244778050),(208,1819509228529057826),(212,544992186337779753),(217,138548129792081),(218,10847144907794660253702),(219,10847144912192706764806),(230,132506654998729),(241,1342104577880973322),(242,10994736882480702701614),(277,9335137975472475209885),(310,14757656497436332810258),(311,11289920813158069854226),(312,11289920815357093109778),(323,112434676557185976996888658),(325,720913),(360,74957828291419568188227608),(428,14794739153262386675778),(442,12027736550504988753992),(446,130306155282576),(447,126457260597382),(448,126458200121478),(456,1121528814205984944),(457,102158438020457321854566470),(462,136903225057464),(468,139104597450940),(473,12175328519691929477130),(477,119860459298954),(478,128656552321162),(479,128657491845258),(486,9150404751430072582169),(491,129207784546474),(497,122406174359336165880971270),(507,106115422945456),(520,16107839632),(521,66528238821432),(523,68727597441077),(530,12470404365078758055954),(531,4612231017211802509404),(532,12470512453668838203410),(535,1099011915513610422),(538,981902380739747986),(539,1089988771796639890),(540,1089990970819895442),(547,68727597654041),(558,59817693976803354810692666100921557064),(567,8966153550553824026798),(597,136354006220952),(598,1094478076094660755),(605,123617277192009961124986914),(628,2515266406971510306941989988876316),(630,563013181447299101),(638,138553297944732),(639,544997684231815238),(649,194620672491619),(650,194621209362531),(651,194621209395299),(654,16242229475),(655,16242262243),(661,6241755206),(662,299616552599045912916256030775),(679,123617277192009961460531234),(682,1269774),(683,13282196222757367775272),(684,13282196226605859799080),(694,76473745663681217957617864),(696,4462672365603666491729591350550578),(701,1139547611097555175),(713,9335174029561080512725),(714,277331515939669825596508405794),(715,307042076882518961542083969090),(716,1639378441600868428),(730,544997683224911928),(745,1103497920874348738),(763,170160293141392262504530737056059163476002),(765,19940793260981850140194676532354359330),(766,13724936101522781667380),(767,13724936103172250435636),(772,1117027414004564156),(794,1139539913509396685),(801,136355885326525),(806,9335151509361906958493),(807,14351864145614343323654),(808,73450914551734946742902844),(809,14499438098204019736582),(810,14647012050793696149510),(811,1747451634491129890),(812,14942159955973048975366),(813,15089733908562725388294),(814,1842027226665910306),(816,3350793),(820,277330306866276256178634031138),(821,270248417060904986),(822,1805998429646946338),(823,14499591248083033849922),(824,3187043),(825,846779546028261515),(826,3186983),(827,132506990280785),(829,3350823),(832,3350827),(834,8043744233740648800306),(835,34458075451054643992657938),(836,463924643125338182),(838,9187564044322335940742),(839,783706608773414958),(842,15705358563),(843,139104597401788),(844,3187015),(845,14647165200672710262850),(846,3219821),(847,891353100192596835057327996998),(848,15052993570294320398402),(849,3318099),(850,132506990542993),(852,14942313105852063088706),(853,132506923434129),(855,3187027),(857,136355885244595),(860,9003105606931707560027),(861,124804368777350),(862,80273610948643),(870,80273610948675),(871,1085494518957662409),(872,284756435538809090376894529542),(874,80273610948709),(878,1035908187906162790),(879,1089951383434608754),(880,1080944184179867760),(884,139103993299101),(901,9335174018564219273410),(932,76473745632143924931395778),(936,702641815480746012),(946,15089828501748160110606),(947,102266258800666),(950,995415378108162204),(953,123616834470152191827386402),(954,1139516821147631786),(955,297140974714950986839901093940),(956,121510599155912),(958,132506990739645),(1049,13429788194143868878896),(1050,8855301942176215605295),(1051,7583907910),(1052,6980165699),(1053,121510599205058),(1054,26391433527313),(1055,8486186887577791701081),(1056,1117024659184681049),(1057,6107389974),(1058,846779546229465235),(1059,1094503917638443206),(1060,977399330331181209),(1061,11053866270076140232873250319093337630231622967330),(1062,58639839069356077190865030),(1063,247613398103517356856889901090),(1064,15839617219),(1065,100617260548153),(1066,119311240405195),(1067,584374197285134641396436189324),(1068,6107389966),(1069,1058448728514674830),(1070,307042076882518952194087387170),(1071,463901001410535466),(1072,828762948495417479),(1073,1094478076094898346),(1074,62126769504303),(1075,1080983767806247005),(1076,8855139778499468304443),(1077,7584022545),(1078,481917598943272974),(1079,8120885328),(1080,4464621021529240969264),(1081,544997682687975472),(1082,544997682688041008),(1083,8965991420966902775942),(1084,544971292731129894),(1085,968384434159337639),(1086,126457864577158),(1087,132506990739631),(1088,70125741106263291079778394),(1089,1062978716488294539),(1090,132506923163787),(1091,3691192334),(1092,16980541611),(1093,68723839295544),(1094,1139543212648366288),(1095,1121523864993988761),(1096,1139547611231568050),(1097,851266649557827642),(1098,1121530463808848073),(1099,963850593868234838),(1100,707150362641645626),(1101,981864992377716826),(1102,1134987379708313724),(1103,864771402066083904),(1104,837749804301860922),(1105,1040432131049119914),(1106,819735405792378934),(1107,96768768458891),(1108,9150548936445525671993),(1109,1040432131183337622),(1110,1139532216458084546),(1111,1117010367546597430),(1112,1121530462063755417),(1113,1121496924475826326),(1114,7121294494496553648182),(1115,14315123807345938333762),(1116,1139547611231617208),(1117,106115422945458),(1118,103366643826827),(1119,1058448728581857446),(1120,1062978718233223343),(1121,1085473625686343855),(1122,1139547611231699122),(1123,1094504467595583658),(1124,1040432131049119886),(1125,9298280537558256320614),(1126,1139547611231748312),(1127,9187528005075795230806),(1128,1044962120432017583),(1129,1040432130981970062),(1130,1134992872366907451),(1131,68723839205405),(1132,8929061886975671803965),(1133,9298280542513911234761),(1134,15503745190),(1135,1139523416203935892),(1136,1117025214578606256),(1137,1035930179346415643),(1138,842274297670213779),(1139,132505715417264),(1140,534854176828931903333271257224),(1141,15772238013),(1142,35737886384145),(1143,132506721296433),(1144,64684099083895969310842941),(1145,12550815898),(1146,2028448957264014187361744988487686),(1147,247607957051741242705001398278),(1148,2170465435547780508135207559380998),(1149,134705811759160),(1150,66528238567449),(1151,481917598876090382),(1152,292759817121046542),(1153,12684107832),(1154,1116976274834137143),(1155,563016481593065532),(1156,66528238559257),(1157,463924642386993199),(1158,68727262248989),(1159,129207784136843),(1160,129207784259693),(1161,8670987596886536847403),(1162,1085497266260017296),(1163,129207784038539),(1164,66524816007216),(1165,1139543212648317098),(1166,139102985822269),(1167,62129386684433),(1168,1116999922856960055),(1169,517967838720778295),(1170,136355885498585),(1171,2028463815567242959390476490522642),(1172,139102986403957),(1173,139100838338653),(1174,12685009038),(1175,517946946456313882),(1176,1103514963975757970),(1177,517972787932512298),(1178,139102986403949),(1179,1085497268072218825),(1180,463901551636135983),(1181,132506722107501),(1182,138548934844507),(1183,925784),(1184,9187577545770603921478),(1185,1121523315976626377),(1186,1139544860908855483),(1187,130304007086160),(1188,1080959577744744497),(1189,4612194984015730008111),(1190,563012083009683516),(1191,9150449786876590481433),(1192,563012083009585200),(1193,7084252354570109820987),(1194,73752371049700833052246044),(1195,9150670557827942711496),(1196,100615380688935),(1197,121510196502728),(1198,297140974715023048830643142690),(1199,8634112159971199967296),(1200,9187577558973267247304),(1201,134698295427128),(1202,1094503914685292727),(1203,684627416971264024),(1204,2028404386284037923460473700827142),(1205,1094477526070509718),(1206,1094477526070542490),(1207,106115422830746),(1208,20771621605574722358532351492748804162),(1209,9335137998014409965762),(1210,7969961829224420171835),(1211,133605831188693),(1212,819750799357165583),(1213,123615616849935886723506194),(1214,5838921742),(1215,1269782),(1216,5838684185),(1217,1094498968359362743),(1218,562985691509047322),(1219,563016481593032760),(1220,68725584314442),(1221,247615514018863101733507317766),(1222,127007620407462),(1223,1099011915513651410),(1224,16980541660),(1225,68723839270941),(1226,1116972981198831736),(1227,1121529913046376658),(1228,563012083009732682),(1229,13355909257),(1230,1121528813870252208),(1231,50583642390587),(1232,130307833028746),(1233,73753440677124285508771914),(1234,132502963167313),(1235,8892267458776856535065),(1236,58830046847005),(1237,14942313105852398665794),(1238,58830449500202),(1239,601696894284350887331099623488),(1240,8523269556600267137170),(1241,1085497816552898754),(1242,8892375597952794116272),(1243,213009),(1244,3959660566),(1245,68725584248858),(1246,385050),(1247,139104060407995),(1248,1099011914909311159),(1249,62129386823697),(1250,720969),(1251,8389353552),(1252,7584186472),(1253,56630755123255),(1254,76473745663678469178458306),(1255,1085497268139327633),(1256,1121529913046393045),(1257,1121530463808970968),(1258,180241),(1259,8389353560),(1260,1777744),(1261,48384350666807),(1262,15052993570294655942722),(1263,1237018),(1264,5838921754),(1265,139103993299131),(1266,8120926233),(1267,1094477525197996179),(1268,136904768421977),(1269,1171478),(1270,869297544366366874),(1271,1810520),(1272,133606435250378),(1273,32989308600349),(1274,56630755123222),(1275,8389328925),(1276,925788),(1277,1777756),(1278,7584186416),(1279,132506990280809),(1280,1089990971155439762),(1281,950360688727310483),(1282,1035929081647349934),(1283,50031738896426),(1284,10402586679),(1285,9298276039463033012434),(1286,1139547611231781084),(1287,7584055313),(1288,8929070911221921112234),(1289,15905726568),(1290,66528037666919),(1291,9150666051479267909830),(1292,8560329705974331408578),(1293,134697892593714),(1294,9150666051479267770566),(1295,47832514355250),(1296,73449401725068866288173190),(1297,1777777),(1298,972895731106103367),(1299,1810649),(1300,8389533787),(1301,1810545),(1302,7584055384),(1303,9298280542513844240568),(1304,101167351095335),(1305,76473745668182069678317762),(1306,5369315345),(1307,606225),(1308,414381198463688733),(1309,132506990543019),(1310,1712216),(1311,9335151512112900833489),(1312,1139544312226996437),(1313,68727060914280),(1314,517970588104065111),(1315,1810512),(1316,62129319895114),(1317,102158511920029105136517204),(1318,1121528814205984976),(1319,963856090553565201),(1320,13355319310),(1321,35737819283481),(1322,101167352135815),(1323,1085496717980950733),(1324,1121530462130938039),(1325,116560246309013),(1326,1053922586415644778),(1327,657604719695413264),(1328,409875400350056518),(1329,1117025214175772872),(1330,837771247530205330),(1331,30790016974873),(1332,58829979664410),(1333,58829979664443),(1334,35738087784477),(1335,58830046847058),(1336,819746951604134034),(1337,1085489020191482032),(1338,299613227610234533880162320418),(1339,981878737481195666),(1340,65893393987040003142942866),(1341,1099011912291991699),(1342,11326598117525976858630),(1343,32989308665885),(1344,56630755123282),(1345,76473708761179823231574216),(1346,133605831123122),(1347,12175328519692197920838),(1348,1089974476467519658),(1349,1089988771796639923),(1350,15089828501748159987722),(1351,563009333156601885),(1352,9187573055923462799573),(1353,2028456387322249135360833805762570),(1354,68726658129949),(1355,130307362480202),(1356,9298276039462093471922),(1357,11878801468),(1358,11878801464),(1359,1085497266527543352),(1360,50031738937369),(1361,12507189738243388162054),(1362,73448811145479500027363354),(1363,9150449852305653301398),(1364,544999332492271641),(1365,7583907857),(1366,136905372786896),(1367,100615380738099),(1368,1085495067504287804),(1369,75264524642054433703206971),(1370,1139540462862344379),(1371,5838921745),(1372,56630217678855),(1373,139104597016753),(1374,8560329705974532849858),(1375,5839126553),(1376,130300517449820),(1377,3691200537),(1378,12684107824),(1379,106115489988665),(1380,7158129430352400441490),(1381,106115490054193),(1382,13318846477486608433158),(1383,6107144206),(1384,277331515939669829996165791810),(1385,534850550051355962556565028998),(1386,1269777),(1387,138554908754137),(1388,56630687957006),(1389,563012083009781840),(1390,132506721845329),(1391,414381199000559645),(1392,6973711533054328791094),(1393,75264524642109967228797122),(1394,132506923630768),(1395,1810641),(1396,68723839295536),(1397,846779546028163211),(1398,14462706768234112671750),(1399,9597222986),(1400,9597173830),(1401,110016824881923523581935690),(1402,139104060407965),(1403,8275530163993799792220036462747714),(1404,282280555275775397087943393298),(1405,819740902477725750),(1406,563012082002788401),(1407,2332739578841431260239334627360802),(1408,108807788399861599707005000),(1409,1094503917571096746),(1410,1094478076094898330),(1411,792729745711652890),(1412,1139532215182966941),(1413,9335115460773275992221),(1414,1116992769119141913),(1415,139104060407985),(1416,1643868843061608482),(1417,753741),(1418,544999334170198057),(1419,74962256293718162583216328),(1420,563013732679901276),(1421,66524816048153),(1422,1085495067505336465),(1423,110016861793428818826592332),(1424,15089733908562725429258),(1425,124802355322930),(1426,6107389969),(1427,132506990485703),(1428,1139544311555875029),(1429,15089733922307694616582),(1430,68725651284021),(1431,132506990485680),(1432,117269494144196338226946082),(1433,35738087759897),(1434,48384350699527),(1435,127008761258150),(1436,1121523865061171353),(1437,1139516821147566234),(1438,123314123368387317909225538),(1439,73450951463264434129682626),(1440,9335147005764091478195),(1441,8929066404873044705419),(1442,1139543212648243401),(1443,846779545692643467),(1444,1058449279075721355),(1445,122105197422654854925770786),(1446,4464634545524208762929),(1447,563016480049340476),(1448,100065222467638),(1449,15772180667),(1450,129205569806490),(1451,103366643802259),(1452,1237006),(1453,134698295296056),(1454,1094477526137757831),(1455,9335137998015349522633),(1456,9335043359741414219832),(1457,1012671526310898963759201902626),(1458,8389263389),(1459,13282196222757367775281),(1460,12415672380),(1461,995415927595483293),(1462,1712220),(1463,262473513392659556898819031050),(1464,1139540463869247708),(1465,842273746773524627),(1466,2150183033198864495656684560629826),(1467,1139531114798727325),(1468,9187518998433074962585),(1469,1121502422705299632),(1470,972895730300797011),(1471,123615948967898105889701911),(1472,9187451394952519974969),(1473,563009333223710749),(1474,68726724976669),(1475,1044962122311057582),(1476,73146875099735434166681735),(1477,1121530453808390204),(1478,12415672368),(1479,63227757641747),(1480,9187564044324886380738),(1481,1121515618656944322),(1482,100067437764751),(1483,133605831155925),(1484,1121515617918664857),(1485,563013182588420181),(1486,792729752825897095),(1487,1058449279075868826),(1488,1094503917571219669),(1489,72846377854976078946623630),(1490,132502896590990),(1491,981904030141407378),(1492,11745411214),(1493,5838675982),(1494,132502963200081),(1495,8670987648019666911370),(1496,1058470171877130378),(1497,139102986404017),(1498,16980345009),(1499,103366643761299),(1500,132506990543037),(1501,17780452848007418070235588965379039238),(1502,91812442529806),(1503,522480785270726711),(1504,1117025214578606255),(1505,114912589840528),(1506,35738154885145),(1507,873796744135131270),(1508,8966135548799832473746),(1509,563012080190840849),(1510,1040432681274695830),(1511,132506721845419),(1512,8523413684433464967302),(1513,481917598943272998),(1514,15772434634),(1515,255045873673483133110011969546),(1516,9335151499467107565724),(1517,6862837375892594237487),(1518,91812912316438),(1519,517946396499173414),(1520,3652689535766555082758),(1521,132504104689848),(1522,127008760782983),(1523,128100688822320),(1524,1139547611231699154),(1525,91812442529834),(1526,562982392705753130),(1527,139102986543292),(1528,1049448126262599814),(1529,8634058074443668545626),(1530,563013732679901244),(1531,522480785875066930),(1532,9335174031210079281335),(1533,139104597401787),(1534,9335174031210683580598),(1535,1121515618656845980),(1536,7584153648),(1537,463901001343385614),(1538,131957033582809),(1539,385046),(1540,3691372569),(1541,463901001410535438),(1542,7583907854),(1543,1135039057962598488),(1544,131953609867318),(1545,131956831207512),(1546,1080966175620202523),(1547,132506923581610),(1548,1425434),(1549,1425563),(1550,1425430),(1551,1237039),(1552,56630687907854),(1553,1058470169796755610),(1554,19949416053143155257720838),(1555,8929021365024385925136),(1556,7158183480145401471146),(1557,873801694353686703),(1558,1139547061408858300),(1559,824256600088977543),(1560,1135043461848514738),(1561,981890279064297536),(1562,753681),(1563,8388845585),(1564,1116998273120755879),(1565,1040455773099180166),(1566,1035945574924869696),(1567,1099011912359174291),(1568,1139543759182545066),(1569,63475431626800710542344339),(1570,1139547061341700271),(1571,139103993348266),(1572,139103993348271),(1573,102816082509966),(1574,1116978479696125980),(1575,1117012564556595289),(1576,4868362679073686009366039065919628),(1577,837755298839748666),(1578,1139543212648366256),(1579,224308023312483),(1580,58829979648070),(1581,58829979648014),(1582,968374537145409671),(1583,103366643630219),(1584,138553096110173),(1585,9298248963432396005392),(1586,1139547611231781052),(1587,8670987648018593210506),(1588,1040455770549117063),(1589,15906709713),(1590,96768768532615),(1591,7158142941701373878410),(1592,58639691477384140665700490),(1593,96768768688143),(1594,132506923581615),(1595,72846451637424582888382611),(1596,1121530463741853880),(1597,117112015749264),(1598,15906234534),(1599,544997684567400496),(1600,134705611301043),(1601,1139516821147680944),(1602,486447590205251631),(1603,58830046847002),(1604,8892285521561663324305),(1605,1094503917571219657),(1606,75264155684704996470218931),(1607,9187528014428355788994),(1608,981896331680506002),(1609,1121528811319943351),(1610,517972787932479526),(1611,136353804386393),(1612,117657945710681),(1613,134704335896755),(1614,133605830836307),(1615,1135035757280059467),(1616,9039854957905986379926),(1617,70427603743407104456769676),(1618,1053925882802675799),(1619,1089954680358510679),(1620,139101174431919),(1621,1089973376754573478),(1622,544967994196271126),(1623,508966136890007569),(1624,9334899240155627520048),(1625,131953609809974),(1626,16617053857906804222925970537476907014),(1627,9150454358104572559512),(1628,517972787999858726),(1629,9150454358654328373400),(1630,128106460790951),(1631,85771571306524),(1632,130303940485286),(1633,75264635363083714307678358),(1634,57181517570086),(1635,96768767614991),(1636,224308023345251),(1637,119860794843274),(1638,8929260061856313491623),(1639,1135033558256771143),(1640,8892393589806684258438),(1641,74962293209700666021634215),(1642,101167351849095),(1643,7158129430351393734795),(1644,1117024664487215270),(1645,9298276032309361516649),(1646,1094504467595583665),(1647,9150675058121249792105),(1648,9298249001915302977622),(1649,981870491076845706),(1650,129204428857510),(1651,128103306305670),(1652,121506437988496),(1653,6936818046562217574567),(1654,968375087236792473),(1655,139104395952316),(1656,1139547061408899260),(1657,130304745889970),(1658,106115422945455),(1659,9298249016208954138736),(1660,9150566931049000927325),(1661,1427696060947824674),(1662,9150404784419448447030),(1663,8043694750228364476572),(1664,544999334170386488),(1665,1094498966211616915),(1666,15089733908563463725062),(1667,123615100178949695544115210),(1668,102815746990234),(1669,1085463728873414798),(1670,842274297670353043),(1671,563012083009323025),(1672,8634121186418619629703),(1673,65288783485251954930679943),(1674,9298262511619103187123),(1675,102816284008587),(1676,824254950485901447),(1677,103915594236043),(1678,129207784317098),(1679,968375087236792467),(1680,1040432681274720431),(1681,66195846802871445708161179),(1682,8120926295),(1683,9298280544163245916344),(1684,1135044011537268920),(1685,517946396499173398),(1686,9187577545776577298584),(1687,9335137996364001443984),(1688,119857236893723),(1689,119857236893710),(1690,9187564043226314096814),(1691,139104395731128),(1692,481918149437308975),(1693,1139547611231748280),(1694,8486484121854260568154),(1695,58830046847035),(1696,4243215040154167599151),(1697,1139544861982597307),(1698,9335174030111037423801),(1699,139104932995265),(1700,9187582063123052830896),(1701,117659959230487),(1702,837753101695549498),(1703,1089954680828477532),(1704,837755298705260571),(1705,963872585039691799),(1706,8486186851289478258711),(1707,1035929081647317043),(1708,9150620988537844391975),(1709,50031738871825),(1710,4966629423),(1711,56630687907887),(1712,47832514355238),(1713,16616688715105562351234600718490025990),(1714,32439284244505),(1715,139103993348283),(1716,94011465785382),(1717,103915594268838),(1718,62126769537071),(1719,265742617134981139),(1720,122406174417886808991981574),(1721,102266796662923),(1722,6826119564422446178474),(1723,56826413437437686773571754),(1724,138555110088899),(1725,1099011913835569335),(1726,130307631538351),(1727,3154329617),(1728,14942425704639981224002),(1729,1117010368285352025),(1730,1002768005996647468200628977730),(1731,8744630492082187133098),(1732,94015492808778),(1733,112736502093620529255030818),(1734,20605488388512722830974286035146907682),(1735,1058470171944239243),(1736,15053106169082238533698),(1737,991305),(1738,1040432681274515591),(1739,837770698042949747),(1740,963876435344465943),(1741,963856642188427280),(1742,9150666051479267631279),(1743,623994927707669796598669860919),(1744,15089981642828732096546),(1745,282280555275775397087943393307),(1746,2069053383902744701677382563856418),(1747,8966104024153404801218),(1748,102157404975764845696868370),(1749,1058442681200525451),(1750,1058470169058599051),(1751,963876432860856348),(1752,963876433397727260),(1753,1040455773099180175),(1754,2535548816574497813491397035114502),(1755,963856090553622614),(1756,529896674458650665234094448726),(1757,309521583517034499312787456034),(1758,117570471193471488425607174),(1759,97315168198715),(1760,1121530463808970936),(1761,9150548936445525671996),(1762,131955757350998),(1763,96768768655375),(1764,963856087936098331),(1765,1121528813869990059),(1766,563012083009732650),(1767,117659959230478),(1769,963876433666162704),(1770,9150548914451199721528),(1771,963876433397727248),(1772,7896075758337100275728),(1773,963876435343884314),(1774,68727060783121),(1775,68727060275217),(1776,2028448957264014187375489957715974),(1778,117570471175457089647689738),(1779,68723436568605),(1780,7895909072372584898610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d439b81610f6d 0x2c1a160c2350f42 0x1edc39b8129061a 0x1d603a82c10f42) (w 0x2c1a160cb2f1159 0xbc0e3451b8252 0x378e48187b69ba3 0x17bc3008dd50fed)) (q (w 0x13cc42187ea9bd7 0x378c6f586491bdb 0x352c00e87f90f42 0x1e243db8717057a) (w 0x37ae174829e9bc7 0x1d46f14def82ee 0x37c66b287369bc7 0x1e8403a87171bc6))) (q (q (w 0x75430e40758f12 0x8d419d87b69bc7 0x37d622085fe9be7 0x21aa33ac6750cad) (w 0x193a6fbc6f508fa 0xbd407480ef0092 0x37e609d884310b2 0x37cc1848bb30ff1)) (q (w 0x37ce19986489767 0x2f8463e80ef17b9 0x4dc19985d70c96 0xbc415d82b70266) (w 0x1fd413387b70672 0x1fe46f985ef0f12 0x21625eec7a1003a 0x4ec17a81d918e6)))) (q (q (q (w 0xfec2b88aee98e7 0x80c3f987f1045e 0x15c62eb85a90b46 0x27a62a389e90a19) (w 0x192c63985710fd5 0x1fd413386490bde 0x743fc83090f12 0x745d98bdd0f42)) (q (w 0x99c53f457180ea 0xc343c487f514ff 0x1d42b887370f6e 0x83c0b845718f42) (w 0x2f2406480c115df 0x192432585df1936 0x1d43fa4bb384fa 0x1d63c487a104ce))) (q (q (w 0x2f766f484f30d09 0x1f2415d8df90cad 0x1edc3c487530fda 0x195c1208d9a98e7) (w 0x1d4c3f687c91bf2 0x13cc3f58c73067a 0x2f74186830b0e6e 0x37c25eec7b70f12)) (q (w 0x2f7438b8d4b1bda 0x1e243d080750ae2 0xbd203ac01d0ff2 0x18043244571827e) (w 0x60464b886a97bb 0x93c37a82510fe6 0x366e26c850a98e7 0xd0415a89291ba9))))) (q (q (q (q (w 0x743fc83310302 0x1e82494c0750fee 0x1cc45b451b8a36 0x3a407784e302f2) (w 0x5dc2858491091a 0x61437a84070a1a 0x1d4c3f687c905c2 0x1ce09487f70f12)) (q (w 0x37562688c970a11 0x16a46f4cb2f014d 0x1cc3f94df18f96 0x4a44db40739be2) (w 0x93c37a8c730e6e 0x6144db86f498e7 0x37ce3d08df18252 0x37cc6b2cd650e2d))) (q (q (w 0x31cc3c489290e6e 0x291a494c7a100ea 0x1bd412887f3080e 0x283c37a4c73849e) (w 0x1cdc184851a9be7 0x1cc1a0451b8302 0x37540c087370a36 0x1fe403a892918e6)) (q (w 0x1cda039c7a1003a 0x35943d083311be2 0x1fe419887370f12 0x146e3d08075003a) (w 0xb6c3fa8d4b1a55 0x146c1a08bdd056a 0x1cc3d082490f12 0x24a603a801d0ff2)))) (q (q (q (w 0x1fcc268824f1be5 0x26e439b4c739a8e 0xd0416d8d4b1bda 0x1cc3d08c730a36) (w 0x743fc892900ea 0x20c077817a803b 0x2cc409981370c9e 0x1ce19c833b0cd6)) (q (w 0xce203ac30f16d1 0x26d2039c073056e 0x233c6e0862f08aa 0x146e3f787cb0fe6) (w 0x1ca335c23d15d1 0x1ce3a987ed0f92 0x1edc187876f0f12 0x24a600e87a10ff2))) (q (q (w 0x26d631e85ef1715 0x14c429a83890ab1 0x9946b782f09717 0x1afc28b81a898e7) (w 0x359632786590cae 0x172c47383df06cd 0x6044f987369adf 0x37b614c817a93e7)) (q (w 0x35926f8c2c311ed 0x97c176817d01de 0x3bc15c8df09acb 0x31cc6b282a3053a) (w 0x2caa6b2c1db035a 0x36445e88179002a 0xfc431f838506d2 0x231c1d3858b07da)))))) (q (q (q (q (q (w 0x35943f785191606 0x221c38b89f303b2 0x1d4c3f687c90112 0x1fe43fb876f0f12) (w 0x374a4f9c56b0ba2 0x6044944d6580f2 0xb0c0d2829c9be3 0x221c6f887169be7)) (q (w 0x27cc18987370112 0x24a400e876f0f12 0x23da4f9c7a10ff2 0x22411281ab034a) (w 0xbcc0998df1826e 0x2fb43a987ed0f92 0x37e63fc87f103ba 0x1cdc44381810e2d))) (q (q (w 0x99417a4dfb8626 0x35946fd4dfd8266 0x27cc6fc83130e6e 0x24a400e876f0f12) (w 0xa8a4f9c7a10ff2 0x37ee1128df982e6 0x37ec0d581a517c1 0x2fb46fe82f5026e)) (q (w 0x2446488863a9bff 0xb0c07480ef17c1 0x99c0d6852d0546 0x19740d28bde8587) (w 0xb0c28986c11b42 0x1fb42b589110622 0x76c0ec850f0ea6 0x1fc2161c2671bfe)))) (q (q (q (w 0x99c6ff82c303ba 0x27cc3fa8ce11b3e 0x743b787890fee 0x37c2161c7f90f42) (w 0xc463a987ed0f92 0x224112829b02f9 0x743b7831105ea 0x1fe43c48bed1bfa)) (q (w 0x4cc6de43118f42 0x24462c685b88a5b 0x2e2a4f9c2ed02f1 0x145c31d85310b62) (w 0x1b0c32b86bf051a 0x3bc0e8864f0cb2 0x88c4f982a3053a 0x18443a987ed0f92))) (q (q (w 0x6b463981db03ba 0x1e2432887ef0112 0x7743f881d90ba2 0x194417589bc8ca3) (w 0x1dbc3d083110ff2 0x14b432b4311803a 0x37ec0d581a50ca3 0x36c24f9c2f517da)) (q (w 0x221c38b892f0252 0x35940bc4bed8112 0x2fb418982eb0e6e 0xc443fa826713e6) (w 0x1d4c3f687c90586 0x1fe400e876f0f12 0x3792161c9290f42 0x145c298431181d2))))) (q (q (q (q (w 0x6ac0d289689253 0x124428349f383b6 0x359626b863c97db 0x25a432d8cc90351) (w 0x1cc3db41a984ca 0x97469c40738f12 0x2ff44628cc98fe2 0x18ac2a385310a1e)) (q (w 0x367e3c481ad0c02 0x1e826d8cc550fe5 0x1ce00e876f00e6 0x36f62eb8df50bb5) (w 0x19c46f2c6db0a26 0xadc6f8c6570cba 0x14645fe4df58576 0x37f603f896897fb))) (q (q (w 0x89410f801b046e 0x37fe43c82a105ce 0x1f246ff4e01835a 0x15026ffc7530fda) (w 0x23ee28c85e711f6 0x12c2cc823d10d9 0x1fc42bc8575078e 0x974173896911f6)) (q (w 0x1fb432e86d30f92 0x2eca701c30b0ea6 0x146447d8b371612 0xc3439b83090f96) (w 0x1fdc3db87a100e6 0xf8a5d9c2c31152 0x7742bc82f5009e 0x380c14f8bb30fe2)))) (q (q (q (w 0x68432b86710a2a 0x37fc0d181ab034a 0x38043f7830b0ba2 0x1edc03987f71152) (w 0x743b782c30c66 0x1fb43a987a10f12 0x76c2b843e38f92 0x17cc05b84250cb2)) (q (w 0x15c635185d70bb6 0x144c0ee852d05e9 0x68432b86710ae2 0xa7c5ef8df30356) (w 0x38041f187f504ce 0x1e243a987ed0f92 0x1cc185801d0ede 0x22a43fb87b70f42))) (q (q (w 0x2e64529871687c7 0x151c3f98629047a 0x143c34a85310b36 0x13d427b84f300ee) (w 0x1f2c3008c6517ba 0x12f25d9c1ad0a52 0x17bc2ff89550892 0x6c32c80b70bb2)) (q (w 0x88c36d81db05d6 0xcdc0d0865d043e 0x99c5ef82a30576 0x1f240d68bb30fea) (w 0xc2431987530fda 0x184418687370616 0x146464287f08bff 0x13d427980770a1e))))))) (q (q (q (q (q (q (w 0x18046328bdd0b16 0x2f4c6fa4bb38fde 0x2f4e133829d066e 0x1fac2bb84f31269) (w 0x255209fc13f009e 0x196409e80bb1436 0x144c0ee82f5027e 0x197433886db1b7a)) (q (w 0x6ac0d281a10cae 0x2ecc3fa826717a6 0x1d4c3f687c90bfe 0x1cdc18583090c66) (w 0x1cc1f18611061a 0x1dbc3c487a10f6e 0x3722039c2c3003a 0xad409ec3410662))) (q (q (w 0x89411a81730542 0x6b41f1c2f3043e 0x151c2a48db08bff 0x8c1118533046a) (w 0x8d462a49558036 0x152400f87f30446 0x145c29885350a8e 0x25541508da10d82)) (q (w 0x1fc42ff81db0352 0x6b43a987ed0f92 0x17fe0ee83e28353 0x76c15c895511ed) (w 0xbbc6f9829d0546 0x6b43a987ed0f92 0x255413381a892ab 0x6b463985ff0fe2)))) (q (q (q (w 0x7642d188c68353 0x1fbc2ff87f107c6 0x8d409e43e38352 0xa8c15a81730446) (w 0x17fe4c68936827b 0x3724198813f12d1 0x27cc47d82f30fe2 0x1fb43e4825d052a)) (q (w 0x6ac0d187ef0ea6 0x16e43f94955834a 0x150448d858b0a8e 0x8544f9c519118e) (w 0x34e417787f103b2 0x1fbc1f181a312aa 0x4f45ef43e38352 0x17d42eb413d84ce))) (q (q (w 0x255635f81a10a26 0x6ac4aa81330cb1 0xbbc6f981db027a 0x1fd4133892f1a72) (w 0x1fb43e481a907c6 0x1dbc3c487a10ea6 0x1fdc03982c3003a 0x1fcc12b8c54827b)) (q (w 0x25a20d4c5470a92 0x1f24150807f0036 0x1dba1f1c7530fda 0x1f241128dfd010e) (w 0x1e243d087530fda 0x1a52043c01d0ede 0x97463288c50b46 0x367c15a829d065e))))) (q (q (q (q (w 0x2f4e3c481ad0a52 0x16246cfc3a71819 0xa8c0b987f103b2 0x99c4978d3905de) (w 0x6b45e987f50a3a 0x351c3f987890a52 0x31942c58c8497a7 0x23146d8c50f065e)) (q (w 0x25dc3854df58fe2 0x33226fec36306ca 0x1dbc3d082c317fa 0x1fbc5fe8df5003a) (w 0x1dbc161807317a6 0x332609e87a1003a 0x176c1468441124d 0x367c2c4850f0bae))) (q (q (w 0x88c11c86850962 0x2f7c63982a302e6 0x1fc417887530fda 0x99c17781d91a72) (w 0x110619786968473 0x1fc428785d70bde 0x15042c58be68d0b 0x68c10a86850b0a)) (q (w 0x1fc417781d90472 0x33243fa82671a72 0x1e243d08bd30fde 0x351c3f9801d0ede) (w 0x4f603982c3027a 0x17f211cc0831ae1 0x187431086d9091a 0xf8c03f81d50cb2)))) (q (q (q (w 0x8d456382a10036 0x9941738225043e 0x18cc3a987c904be 0x6b43fb85d10612) (w 0x15ac0d4892887c7 0x5cc11241a98ba2 0x1fc40ee868585ea 0xa8c6d086c10352)) (q (w 0x1fb43fb83e3053a 0x9ea0d4c1ad0ea6 0x23142f283e3819a 0x31942d186950d2f) (w 0xb0c3d081a90c02 0x14a409e830900e6 0x6a600e876f0f12 0x195c34281db0621))) (q (q (w 0x249e1518df30572 0x1fb43e487f717be 0xb4a494c2670ea6 0x19b46b1869101be) (w 0x88c00d8c010a9a 0xad45658289035a 0x351c3f98bdf0546 0x1fd413389290c22)) (q (w 0x1fb43e481ad0352 0x1dbc3c487a10ea6 0x1cc19a82c3003a 0x21a06fc13d0612) (w 0x179c2f7861d03aa 0x1dbc10f825d0a32 0x17bc6f14087803a 0x162c025864712d2)))))) (q (q (q (q (q (w 0x1afa0d4cc850af2 0x1fc40d485150472 0x2b1c150801b010e 0xb9c112821f046a) (w 0x1d4c3f687c904ca 0x24a43fa87f70612 0x1cc09e80df0fde 0x1e843c4801d0ede)) (q (w 0x249c14e40878586 0x1d4c3f687c9010e 0x1fdc00e876f0f12 0x17bc5a640878f42) (w 0x12c323859910da 0x32142bc858b078e 0x197433886d30a2a 0x23ec3f889690cae))) (q (q (w 0x97412f82e7052a 0x18cc3a987ed0f92 0x6ac0d187ef0612 0x19220d4c5d1034a) (w 0x22b41b3825f8c0a 0x2cdc09d87eb0c6a 0x1662132c7cb0a32 0x17bc369861d0b62)) (q (w 0xf1c02786470cb6 0x18cc64285790b16 0x4bc09f873685a7 0x196c62b82d2825f) (w 0xa7c0b980b310da 0xc2409787530f92 0x1a4c096831e827f 0x195c336864f05a7)))) (q (q (q (w 0x4bc09f86358572 0x1f2417a82650fe2 0xcd431987530fda 0x4fe2e887ef0612) (w 0x77410a89f30fe1 0x1fbc0d4813f03b2 0x4fe0d281ab0346 0x2cc4aa81370cb1)) (q (w 0xbd43a987ed0f92 0x17cc21241a984ce 0x175c2ed8131025a 0x1b043498513063e) (w 0x25546d0866d0d46 0x15ac0d48deb195a 0xcd431987530fda 0x36a2096c26705ea))) (q (q (w 0xa4430f85d9091a 0x196c32786b50cae 0x1fb43e48d2b0166 0x4bc31a82670ea6) (w 0x1f2417a812d0fe2 0xcd431987530fda 0x4b63fa82670612 0x176436085f50cb9)) (q (w 0x25542b880b70a26 0x86c4aa865902fa 0x4b40ee81db05d6 0x69409f87f504ce) (w 0x1f243fb80870356 0x1e243d087530fda 0x1cc161801d0ede 0x37d2043c0df027a))))) (q (q (q (q (w 0x97413387f517fa 0x36c434b412d8f12 0x1e845fe86010fe2 0x1cc161801d0ede) (w 0x4fe06f87ef010e 0x1b2a0bec6c11bc9 0x7440eb88330622 0x7740ed817d0cba)) (q (w 0xa7415182890d0a 0x6a63a987ed0f92 0x376210ac1851a95 0x86e0b98221047e) (w 0x9963a987c91655 0x2f8218fc38d0aad 0x36f4097866d05a6 0xa2413286db02fa))) (q (q (w 0x1fb417a821b1bd6 0xcd431987890ea6 0x351c3f986110612 0x34aa097c7ef025a) (w 0x1b0432d8289016e 0xa442eb85d90a26 0x4bc0ee81db1be2 0x1fd40d481ab034a)) (q (w 0x1fb43e4812d027e 0x18cc3c487a10ea6 0x37c30887ef027a 0x351c3f9801d0ede) (w 0x7603982c3010e 0x35ba039c59b0b95 0x352c14f408788a6 0x135c09d8aa481bf)))) (q (q (q (w 0x5ec0428b2a825b 0x222c3fc412f82ee 0xc3c6dd413d8f42 0x1d4c3f687c9027f) (w 0x4f43fb82cd0f42 0x55c096417d8ff2 0x94c2e5412d8276 0x161c0388d9e82af)) (q (w 0x1c5a0d2c1eb045e 0x167c2e541a982fe 0x86e0f5858683b7 0x180c2df8367076a) (w 0xe743e5862d0c5e 0xad40ed83f313b2 0x1fe45748235027a 0x26ca132c17d0f42))) (q (q (w 0x26ca169c62d0c06 0x17342b082d3172e 0x2612169c7cb0b96 0x364432e8b2b0506) (w 0x1ec55c83ef06da 0x180c1b384090dea 0x142c286847d0c5a 0x1f2c3a987ed0f92)) (q (w 0xb4c1ce83f303a2 0x16bc28d85290d2a 0x1fe4574823504ca 0x5f409e82b50f42) (w 0x180c5cb862c84cb 0x19bc35b849685a7 0x16dc2c581a4892f 0x143423e862f0a8e)))))))) (q (q (q (q (q (q (q (w 0x2ba411a813d056a 0xfec3d087f902fa 0x16da0d2c2650fe6 0x6943f8858d13d2) (w 0xad413287f307f6 0x5f43fc8503027a 0x1e846df87f8827b 0x7f41048586834b)) (q (w 0x1e8457487f884cb 0x1e8403a87f88ae3 0x17342d58b908b7f 0x102464446358b96) (w 0xb4c348c6350d0b 0xb4e28d85290d2a 0x18b2349cd6d0fe5 0x10241b3860313b2))) (q (q (w 0xe7419d823b0dea 0x1f2c0ed83f30b7e 0xc3c0be813d0ede 0x76e0d287a10ff2) (w 0x222c37a82b505a5 0x76c3f881dd1202 0x1dbc04487cb0b5e 0x1e843fc817d027a)) (q (w 0x4f43b78693034a 0x4f63d087f9061e 0xecc1b683f907d5 0x7920edc6ad0d42) (w 0x4bc06d82af04ba 0x138426e81db0d02 0x2c1c09b813b136a 0x69419c82b50a36)))) (q (q (q (w 0x1d4c3f687c90ad6 0x5f43d087f9061e 0x4be2d7801d0ede 0x2e2c1c48d810d8d) (w 0xb4e2888c950a62 0x26d416981a31955 0x2ba415a81d10a36 0x4bc3f881a50672)) (q (w 0x1fe418787ed0f92 0x1fd40be86110f42 0x4be2d7801d027a 0x1a043b9826303c9) (w 0x4ec27084dd03b6 0x1f245838afd026e 0x1fd418787530fda 0xb4e11a856b0ede))) (q (q (w 0xb4c3f781bb1955 0x1e843fc85bf0ae2 0x1fcc00e876f027a 0x1d43d042d3825e) (w 0xab402b8c6e873b 0x17da1d9c1bb179a 0x2c1c176863b0bf2 0xecc3f785111b9a)) (q (w 0x1f2c3a987ed073a 0x1dbc3fa87a1061e 0x1fc42c6813d003a 0x90c11a87f905a6) (w 0x4be09787f30ae2 0x1eda169c2590319 0x17e448941a5834a 0x76c12e865d05de))))) (q (q (q (q (w 0x5e406d8137055e 0x1fb43e4808902f6 0x1e842b5801d0ea6 0x26d426b84e109ba) (w 0x147419c8ae903a2 0x6942df851b0a52 0x5f43d087f9061e 0x1edc097813d0fea)) (q (w 0x4f411e8570827b 0x34e209ec7b7025e 0x8d428d85291aae 0x1fe418785bf15d2) (w 0x1fc4109801d02fa 0x4f4335812f0f42 0x1edc09787f90f42 0x325c51e89a6825f))) (q (q (w 0x193209ec7f70e2e 0x1724597854712c6 0xcf439b82350b52 0x1f2c15a8339061a) (w 0x31c20bec7f70f42 0xecc62241a580ae 0x14442ed41db849a 0x1f2c0be81da85db)) (q (w 0x27a0bec7f3003a 0x5f43db41db965e 0x29b439b417d825e 0x172459786250c9a) (w 0x1f2c15a824d0b52 0x277c157439d8f42 0x31dc2b8c1290a37 0x6e419988970e6e)))) (q (q (q (w 0x220c5978c71013e 0x166c12683b300e6 0xe7400e87a10f96 0x17de12687f28b7f) (w 0x10d22fcc1a31981 0x2e5c13b88e70ada 0x18042f388b90bca 0x14c42d489fe8adb)) (q (w 0x1fd465585110346 0xecc3f786950ada 0x17dc3f887cb003a 0x5f43f9839d0b7e) (w 0x2a720bec12f0f6e 0x363419e439d856a 0xc2c32e8af68b7f 0x17de19c86210486))) (q (q (w 0x1f243f78549067a 0x18cc3d087530fda 0x19363fb856b056a 0xe7432681bb19c9) (w 0x3dc44b464d803a 0x191c2ef82b3185e 0x336428f82e303fe 0x6ec02b822d1982)) (q (w 0x19d40124681803a 0xce428882430616 0x1fbc2a485bf067a 0x7414987530fda) (w 0x1a02012c7a10fee 0x19343f88025073a 0x4bc31987b7056a 0x16fe3b7817d0b5e)))))) (q (q (q (q (q (w 0x31fc20082cd10b9 0xcec43a830b067a 0x1e843a987ed0c9b 0x15242fb46758ad6) (w 0x1dcc57b893e8bef 0x1fb43e485f70592 0x1fbc3fb856b0ea6 0x1fdc3d087ef0cea)) (q (w 0x19d61fd88748bef 0x1f2c2fb83b3046a 0x18cc3fb801d0ede 0x6841fd8d848bef) (w 0x15243a987ed0f92 0x1fbc01282c9059a 0x2aea012c7f70c66 0x177c11a833b0612))) (q (q (w 0xecc1568d9d0a3e 0x740dd85af0f96 0x16fc2fb87f1004a 0x1dbc0be812f0f6e) (w 0xf5444183ba804b 0x31945068205098a 0x16fe2d181eb0b0e 0x6ec2fbca9d0459)) (q (w 0x7ac2c285bf0a3a 0x1a0600e82b50b46 0xc241fd8cb10a15 0x1a5e11a86938676) (w 0x1a8e45c8c051a75 0x311a35bc1eb045d 0x1f2c48b8c710452 0x1a8c28e48338d6e)))) (q (q (q (w 0x742d786971066 0x16fc65546978d02 0x7434086970376 0x23144448d748b7f) (w 0x291c32546818c02 0x15d42c585b30d2f 0xc2436d8dbd05ce 0xcf419c8b330ee6)) (q (w 0x1fb434087f50a22 0x1c5c30886330ea6 0xad400e8a9d05b2 0x1fc43f786950f42) (w 0x319428f8db28b67 0x8c41168cc103fe 0xad42d981bb153a 0x100459e45b3803a))) (q (q (w 0x11f432e850d0a12 0x175c2ea862f04c6 0x17bc2a3854b0a9a 0x32ac0d18c790a62) (w 0x16bc3a987ed0f92 0x1e843f787f5003a 0x1fbc35187f50a22 0x92c6fb454d8b5e)) (q (w 0x6ec1d98cab1172 0x16fc3f885b30a9a 0x1f2c3b7817d004a 0x9609787b7003a) (w 0x5f62cd839d11c1 0x33742a6c20519e1 0x240c04f45b38b36 0x5f42d98073165e))))) (q (q (q (q (w 0x5f615a87cb0b36 0x1d4c3f6864d0fdd 0x5f443287f28b67 0x177c502417d856a) (w 0x7f4102891b0752 0x74012812f0426 0x166c3db817d11c2 0x33c22dfc025025e)) (q (w 0x16fc28e891b03fe 0x58439b45bf825e 0x27a0b0c7cb1612 0x19360398b2f03fe) (w 0x166c3e58cdd118e 0x32aa2a6c54d0d03 0x27c0ff891b0a72 0x15340398c55165e))) (q (q (w 0x1f2c2cd85bf0d02 0x4bc012817d003a 0x1344324417d8f6e 0xc340bf87368a9b) (w 0x1a060d185328b7f 0x1fdc31985b30f41 0x1fcc11e812f0ad6 0x16ce01287b702fa)) (q (w 0x336446381a31ad1 0x1fcc11e85190b46 0x175421f85089067 0x1a8428985f3091a) (w 0x2d8c20084030d82 0x14a441987f510ea 0x5f43f9823d0b66 0x1d4c3f687c90ad6)))) (q (q (q (w 0x9409787b70f42 0x11142fe417d8fee 0x1bd22d9c61d0c42 0x96443685fd80f2) (w 0x1e842d488e1046a 0x217658885989067 0x21d420084031095 0x20cc425c7f3047a)) (q (w 0xa4c3a987ed0f92 0x1fc43d087f7003a 0x15e41e385989067 0xb346d24875990a) (w 0x1fb419d830b067a 0x1fdc00e82930ea6 0x23ee29487a103ba 0x244e2ae840b0b99))) (q (q (w 0x5fc493cdc90f41 0x16fc3d081dd05e6 0x23ec11d86f5027a 0x212c41987a10fe2) (w 0x1f243fb817d0fe2 0xa4c3d087530fda 0x9409787b7003a 0x166c5628c64827b)) (q (w 0x1cdc0fe822a82fb 0x246c19d8309061a 0x1e843e5817d0a3a 0x1fac6cd873682fb) (w 0x102404f87490666 0x1cc59786f507e6 0x166c0be82350476 0x18041d4417d8f96))))))) (q (q (q (q (q (q (w 0xf1c0d3885c8b7f 0x14446428579043e 0xc2418585bf0fea 0x18cc3a987ed0676) (w 0x69e3d081dd0b5e 0x15b600e8b690ad9 0x19741e386d30b31 0x34e41318c850af2)) (q (w 0x1fb42b687f50a22 0x7742d786330ea6 0x69c11b82350f42 0x1fd428888748adb) (w 0xc2c32e85bf0da6 0x69c11b856d0612 0x5f43f8869503ba 0x1e843a987ed0fde))) (q (q (w 0x15ec0bec5af0c66 0x8d42d48390834f 0x2c9c50c456d8676 0x2ecc28f853f0b52) (w 0x15b4184830d0e6e 0x5f4294855b034e 0x231a0bec7a10f96 0x8f456241a783fe)) (q (w 0x4f40be87f30adb 0x15ee09780250f6e 0xad40388ca30c5d 0x11f419e82210dea) (w 0x7f410083f3080e 0x1614285850903b2 0x192c28e84d102c2 0x8f43d085a318ca)))) (q (q (q (w 0x2e322dfc17d0fe6 0x27ec31746d3847a 0x5842af86d31067 0x16fc2d1864b09a2) (w 0x1fcc11e87a10af6 0x1edc097813d02fa 0x1b6c6de4161804a 0x12c5eb865d04d6)) (q (w 0x15e4436821f0396 0x1f243fa8511067a 0x15ee0ee87530fda 0x37f45ee84f300ed) (w 0xc2c39b857b0c02 0x1fbc34a833b061a 0x8f430886330f96 0x15022bdc7f10fe6))) (q (q (w 0x5f43f9823d17d6 0x16fc2af8b0a8b7f 0x2f9c2a045bf8f96 0x16fc2c5821f0346) (w 0xc3439b8bb30a3e 0x15b42bd85291ada 0x8f40b087f103ba 0x9409e817d0fe6)) (q (w 0x9609787b70f42 0xb642af84a50c5d 0x1fcc11e8692827b 0x19743648b8a82c3) (w 0x87e044885882fb 0x5ec0d180db0561 0x224436456d844a 0x1d0c2f887468af7))))) (q (q (q (q (w 0x1a4e11d883c8b7f 0x1e64369c2bf0671 0xafc396483d8f8e 0x9c653e82709097) (w 0x217641884d71009 0x140a436c0290241 0x52c281487588b6 0x24a611d891891f7)) (q (w 0x25f24aac08912f9 0x2adc457496380f2 0x34224d9c45b0516 0x68c10e49e983ce) (w 0x36c18182b103b2 0x5e40bd83090246 0x27ce11d821d8676 0x27fe00581b90349))) (q (q (w 0x29f60f981471a11 0x27ce015807913e5 0x2b14552c1f3168d 0xac11a821c9573) (w 0x2b2e0fe8d08958f 0x2b1e0158079158d 0x27cc4ff8a7d1329 0x2ae44ca49f3890a)) (q (w 0x2b1c11a88e510c2 0x12143e289f30f8a 0x62c4d988e50516 0x25f46638d609367) (w 0x29f64eb86f693e7 0x1bfc2e582031a11 0x52c28683f307f6 0x52c5654ab994fa)))) (q (q (q (w 0x2ae60c58ab914fa 0x26cc3828703090a 0x79c47d8d089367 0x3424100817091f7) (w 0x1554565c327158f 0x23ec015807915ef 0x26cc08b845b0316 0x2b2c0a58a7c95fb)) (q (w 0x1c1438184850316 0x26ce4d9811715fa 0x29f624282bf15f5 0xa7c12e8ac50601) (w 0x2bec4f980f3046a 0x27dc3968a09090a 0x20f253ec48514fa 0x5dc09183010612))) (q (q (w 0xafc079829f04ba 0x20c241eca7d0f32 0x3040904a7d93ee 0x22c0518995178e) (w 0x1f944798c4b011a 0x34144ee850a958b 0x1f8c4be89e1010a 0x1e5c27287611022)) (q (w 0x29f423f84831062 0x26cc0bf883d0e8a 0x1cc424289f693bb 0x2bea57ec7c70f8a) (w 0x199c0a04afb890a 0x2e44eb81418caa 0x1ccc39481ab00fe 0x358414f817b02ee)))))) (q (q (q (q (q (w 0x2bec15f80f313ee 0x25543cc41ab890a 0x199e17281ab0cab 0x199c57dc9550f2d) (w 0x5fc57e89dd0056 0x92c11746679366 0x2c1e0f9808b13bb 0xbf41174b0b8ea2)) (q (w 0x5e406d8071055e 0x2c2a588c12302ee 0x2c2e43088e513ee 0x227259ecc610a11) (w 0x23942428b0b160e 0x2a6c1174b0b90c2 0x265418c81f30116 0x218458588310e8a))) (q (q (w 0x7641124b0b91ca 0xab41838b478346 0xce41668dba969b 0x261c19b821c96c7) (w 0x2d3413a874316c6 0x1cec399802b0112 0x48c4de4b4d8e52 0x2c2c0158b4d16c7)) (q (w 0x2d3624289f7090a 0x8345c6c2030605 0x2ece3b286a09723 0x137c27180891b26) (w 0x1214585802b0a12 0x1d1c3b188130fce 0x2cb41684b4d969a 0x41c46b8339046e)))) (q (q (q (w 0x1394585802b0526 0x2d3441887450632 0x325441142d182fe 0xb4457e4b0b86de) (w 0x26cc0bf866705a3 0x1cac1ce89f28ccf 0x27dc17281ab0e5a 0x1d0a395c2b5090a)) (q (w 0x27dc4798275130e 0x2041fc8db493e7 0x3c407585090a1a 0x27cc091817702f2) (w 0x1ccc39d87290e56 0x1cae24282b513ee 0x121439589f70e61 0x27ce5c885ca8e57))) (q (q (w 0xfcc1fd882b04b2 0x2040bc4b4d8a1a 0xfe43508bd38cb6 0x142428684df09c6) (w 0x48c0bb80f101d6 0x204c3b18747169a 0x1cae242872b0fce 0x1f1441889930e89)) (q (w 0x199c395c2b50e56 0x264a333c9b302fe 0xd2423549b3856a 0x8c40154b4d868a) (w 0x8d403881a30432 0x64c05c827097cf 0x3006193830097d7 0x5dc0bd8be71bf5))))) (q (q (q (q (w 0xcec11d86eb01e6 0xc0c0ec81e70056 0x5fc600825d064e 0x101c2c68cae980b) (w 0x31560f38c1c988f 0xc241818c5781e6 0x2d442864c6f980a 0x2402639c47d18e3)) (q (w 0x1bac0f3802b12f2 0xc0c0ec8c6f18ef 0x30160bf8c050612 0x90615d82410679) (w 0x8cc4bcc97902f1 0x48c17e80270052 0xbfc0f3897898df 0x12f2637c12318de))) (q (q (w 0x31bc0904c79883a 0x2294639817701b6 0x50c0b181651412 0x5fc6028123028e) (w 0x1e2c04c89c682cb 0x3cc19e81790dd6 0x2660a5812302ee 0x45c04c8903158d)) (q (w 0x2660bf8165056a 0x1e620b2ccfb0639 0x2adc382431d9412 0x26604c879902fe) (w 0x2c445e6824d145d 0x5dc03c80db0056 0x2c4613a812302f2 0x21b41584c0585b2)))) (q (q (q (w 0x297c55c80fb08fa 0x146c16c88e5180a 0x5fc091814702c6 0x464565416385b2) (w 0x2b2a55cc2d90c5a 0x301655c8d1501aa 0x199c0b18c019802 0x2c4415741638132)) (q (w 0x23940a3889d01f6 0x58c3828c0105b2 0x266333817f0132 0x1cb20b1c51907ad) (w 0x30060bb84e501e6 0x26d2637c5a50b0d 0x30044f0872d0632 0x31ce1b7890a9803))) (q (q (w 0x26433381231801 0xac11e882a9803 0x300418e4c7f8d22 0x30060f98750863b) (w 0x195a642c9fb0c59 0x2f9c1514c89856e 0x32b6625802a9947 0x25f4657c0710112)) (q (w 0xc0c0fa8c1c9993 0xc746644cdd8612 0xc6427289b499f7 0x33ec6abc72d1a77) (w 0x287a67dc0990cce 0x264c3964d6384ba 0x20945f085789ad3 0x4941f280850576))))))))) (q (q (q (q (q (q (q (q (w 0x142c14f8cdd024e 0x76418a817702f6 0xc24180825d0606 0x8141c84be181e6) (w 0x328c19d4cdd841a 0x2f84479825d02f6 0x142a5f0c74701e6 0x120c4ed4d6f8366)) (q (w 0x21432d86a106d6 0x5dc0bd8127024a 0x2f8426f84e301e6 0x1d1c3b188130fce) (w 0x35c6630850a97c3 0xdae1b5848308d1 0x33ec5f0cbe10f31 0x28ba18ec099063a))) (q (q (w 0x306267dc1bb1a16 0x34ec472875110c2 0xb6422d8503029e 0x21846004d758246) (w 0x9d44794c0191ca 0x4c01d8d129b0b 0x18b468a835f08b2 0x15b2689c2d911ca)) (q (w 0x764600802b0112 0x15b618483190606 0x22c0f98cfb0465 0x239443087511803) (w 0x1341124cfb85b2 0x3ac15881410346 0x5ec0bc80db01e2 0x1ca467d802b0112)))) (q (q (q (w 0x12c44da84e50e66 0x116c2b6818b0a06 0x35d46c282d905ca 0x48c63c88068adb) (w 0x344a67dc275105e 0x33ec0a78d7593f6 0x1a4612c869099f7 0xac431581bf0aca)) (q (w 0x3ec25284a315ae 0x53c44e8d130016 0x239413a8cfb18c2 0xb6428d4cfb85b2) (w 0x62c67d81230a37 0x32bc3b24cfb8ada 0xfe41fa847f0d42 0x204c3f3850b0a12))) (q (q (w 0x1dfa6c6c7470ec6 0x5e403880891896 0x128c63f4d9f82ba 0x2274689800b10c2) (w 0x31fe11a82d911ca 0x1a844e2c4831389 0x30040158089151a 0x367c19d8c7f008a)) (q (w 0x62c6c684df09c6 0x1d8c40987e705b2 0x33ec6c288f30e8e 0x199c04c831d0ada) (w 0xc760f78c6e8133 0x5fc3778ab70f05 0x23d2637c18b0adb 0x21463fc3f508fe))))) (q (q (q (q (w 0x142c2848127024a 0x1eec1b5817702f6 0x1cc427287b30e9e 0x1e0c2b680f30f8e) (w 0x286c55c456d8132 0x9d43e1841d1622 0x2b2a50dc2d904ba 0x44407d889f028e)) (q (w 0x44616c88e5055e 0x52c6024a1b9436 0x62c0888a1b0f72 0x264377856d0cce) (w 0x3ac1fc8c7e8223 0x3074285850901e2 0x9d46ba80451802 0xb643d9874f0f76))) (q (q (w 0x1f1c0bf873109ca 0x23cc06d897e808b 0x44416c8045055e 0x11633380990ada) (w 0x2d9204cc9e112f1 0x5ec079872d16a2 0xac088c0890caa 0x6140c08cf50adb)) (q (w 0x1214381465585b6 0x21ba333cc350a12 0x21ba4bcc745197e 0x25e427288310366) (w 0x6140c086678cce 0xc8418046558caa 0x286e5a8850a92f3 0x2ae61fe83fb0dfd)))) (q (q (q (w 0x2c461fb81fd12dd 0x6142858c931571 0x36445bf817a9803 0x1ca439d87330906) (w 0x32fc03d850d09ca 0x60460084e50dca 0x11841f74b7f830a 0x3016286817b1803)) (q (w 0x1c140d98c7f80f6 0x11432a818516fe 0x1140c281810cce 0x2dfe2428828808b) (w 0x79c649c6930055 0x315c3754cfb83b2 0x59c1818c6f19f6 0x315e022818b02de))) (q (q (w 0xa7a67dc4d11869 0x35d60798d13857e 0x36363e387991062 0x5fc6648d570f05) (w 0x315c0bf84fd098e 0x2f843e34cc9808a 0x5fc27e84c71992 0x2b125f0c04518ae)) (q (w 0x20f43a28a7d08fa 0x5fc57e84fd098e 0x30740228be118ae 0x20f40154a7d81e6) (w 0x6ae57e82e50356 0x36340d58a7d0f2d 0x97462b817f17c2 0x5bc0b383008357)))))) (q (q (q (q (q (w 0x13f426388f2907b 0x1140d58a7d907a 0x7646b18c768357 0x31bc0b781670606) (w 0x6ac15a80450316 0x358c6b48782958b 0x2bf450f879895fb 0xad412e8ac502fe)) (q (w 0x6ae0228a7d0356 0x3212562c4571a29 0x6ac56284d105b2 0x23ec6494ac5808a) (w 0x34940ec845b0e06 0x5bc181817f09a2 0x23ee562804502ce 0x134447d8d250f89))) (q (q (w 0x6aa47dcac5008a 0x2b1447d818b05a2 0x2b1447d818b0e56 0x2c420d5c04514fa) (w 0x195427e82d5098e 0x11602281ab0302 0x12a20d5c3fd138d 0x18b431584530742)) (q (w 0x12a60f389dc85a3 0xac32acd4b180d 0x89247dc45b0e57 0x11447d4a7d8112) (w 0x2b16044822091f7 0x79c1814afd846a 0x116c281814b17c3 0x2340094c57864e)))) (q (q (q (w 0x8ba637caa50952 0x315c47d4c778116 0x24141e6870c91f7 0x24144a78710879b) (w 0x11447d8188920b 0x253e0f78c1691f7 0x1c8262bc45f0bb1 0x30141f983fb0b96)) (q (w 0x342465781fd0406 0x116c24385030296 0x8dc0db4c93808a 0x1346af8221044a) (w 0x1a840a0867b009e 0x137427083f902f2 0x3c407585090a1a 0x31ba0dbcc070112))) (q (q (w 0x1c440db802b064e 0x1c2438d87130e2a 0x23ec139829305ca 0x1140c68c9302b6) (w 0x6de22d85030962 0x27a433dc0e51839 0x116c281814b036e 0x13a420c8466836f)) (q (w 0xdac284850d0792 0x116c28184b101ca 0x11439388130fce 0x6dc47d8275105e) (w 0x301a0dbc15b1926 0x6dc0c448fb81ca 0x2f7413f41b7808a 0x27a6195814302ce))))) (q (q (q (q (w 0x13a2637c2030c95 0x117c25e4c93887e 0x33262d485ca995f 0x192a6abc3291179) (w 0x358e58483670b4e 0x18b431786070ac2 0x1fc18888b69ad3 0x12fc567843d0786)) (q (w 0x142c284838b097a 0x363609584d902ee 0x10f41e180831969 0x12f425f8acf0846) (w 0x136428585090716 0x5fc39c40838256 0x87415a88ec996b 0x166c37e4d9f8476))) (q (q (w 0x1d6c0414da58dfe 0x208439f880b0fae 0x36c66c687449b53 0x5da679c32919e5) (w 0x4ac657c509195e 0x5dc25a84669b6b 0xc645a74dbb8a12 0x13cc1958c6e9b7f)) (q (w 0x37660c58dc996ee 0xc0a6f1c5471391 0x37961018991098e 0x28426f5c6010652) (w 0x37c61948a118406 0x37ce0d6836f1929 0x140c0228deb1be1 0xca46324deb88b6)))) (q (q (q (w 0x37de5b680ac9beb 0x22b40fe8201007a 0xca4325830309a2 0x44006814d012a) (w 0x37ac6fa827f0012 0x11422d85031bb2 0x376467980449bb3 0x192c26383009bd7)) (q (w 0x37646f583291bf7 0x3766022845b0a06 0x2e326f5c9550f05 0x2ae42864dfd8652) (w 0x380655c850a9bff 0x7f430381db0c69 0xca46fe83030752 0x380e1948cee83b7))) (q (q (w 0x1baa0edc1db098e 0xce411d8703057e 0x37f43254e058676 0x143415f8cb29c0f) (w 0x32ce57d84850c3e 0xc243698d6d0f25 0x32cc2f786491c13 0x8f433a4cb3898e)) (q (w 0xc0412e8d750f26 0x19d657d8cb31c12 0x24ae30f892b0a11 0x14241fa84df1765) (w 0x16a433a4bb38a1a 0x27bc32546758056 0x19d457d84850652 0x21d40158deb0056))))))) (q (q (q (q (q (q (w 0x268233ac0451bb2 0x24c4267805f0afe 0x52c3248bdd0c96 0x17e5bb84f30656) (w 0x27f22bfcb631bf9 0x15fc0154931847a 0x3ec0f68bc68aff 0x2e641b3803d0242)) (q (w 0x315c284403d85b2 0x2c00786df180e 0x97418180d9007a 0x131c27784570bde) (w 0x191c6328dfb09a2 0xb64472805f0c96 0xee42c3403d88b6 0x15fc194803c9343))) (q (q (w 0x239402f818b0056 0x116c281867505b2 0x37f4616403d808a 0x2b22bfc30104ea) (w 0x1034009803b19aa 0x218c305836306be 0x380c10785ad0412 0x192c32488e50406)) (q (w 0x27f62bf84c7029e 0x2c2e4168b0b1035 0x1144fe83290089 0x11401e8dc90316) (w 0x24aa4fec67510ea 0x315e4148b77890a 0x315c43284130f89 0x131c3248e030bde)))) (q (q (q (w 0x27f419482b50afe 0xac33a803d10ea 0x135c537403d808a 0x21d64e387b88ceb) (w 0x26ea4fec08907dd 0x177c2c44c57875a 0xbfc5db8cff04fe 0xac41a82209967)) (q (w 0x1c1426b86f699ab 0x2946528847a9aeb 0xd7430685e101f2 0x172c1f9840f06ca) (w 0x7640448cd50ac2 0x18b428184a10056 0x3e628184a1111e 0x14043db89010de9))) (q (q (w 0x7f40f6820301f2 0x224181830103b2 0x306c015803d064e 0x22456740f98316) (w 0x240640087410c1b 0x116452d4cd593f2 0x22456787309bb3 0x2db42e54deb8f72)) (q (w 0xac66a82591bfb 0x33560bf8c6102fe 0x27e45b686a50fe5 0x382623e89f68d4b) (w 0x1fe439b84e50d49 0x5fc5c88cd50a02 0x3e601e8c1b01f2 0x2cbc2e583d9081d))))) (q (q (q (q (w 0x8040b88e010d4b 0x306c5c8830303fa 0x48c5634c1b864e 0xc9c60d84d102f2) (w 0x3e408b802b0112 0x264c39b4ac78316 0x33563db87f91837 0x382e3a083191055)) (q (w 0x2b4706c05502a5 0x80c1078bb71c1f 0x8d41f98e0b0b96 0x219419e850b0612) (w 0x36343c14e118672 0x1d3c3d987b90e62 0x38467088d8d8f76 0x142c70582350ced))) (q (q (w 0x19de19c8865067a 0x33542808e111722 0x14046308deb0056 0x2b1c0bf802b19aa) (w 0xf407c82b5023a 0xfcc56085ca81f3 0x193c3654ac18a16 0x1ee40d586ee9c23)) (q (w 0x37b41114e138f8e 0x11ea70ac23b11da 0x1aa45a54e1786fe 0x246424683171c33) (w 0x1bdc15f89d70672 0x1bc437386f90e06 0x142c1fe83f907ea 0x1bac0d5878a9c37)))) (q (q (q (w 0x24a43824e1b9c36 0x386e70d88310f32 0x135c40289190f15 0x24643cc4e1d8476) (w 0x35d411d8e1d1062 0x3852709ce131c36 0x1edc3c486f50112 0x306a709ce130a02)) (q (w 0x306e3db87f91152 0x201439c82bf1325 0x20443b08db09c37 0x1ca470c4db18fc6) (w 0x12441fa87330e76 0x271c18c8317091a 0x36c448c8b4f13ae 0x36fc3cb4db19c36))) (q (q (w 0x1d1a6d8cdb10e5a 0x2246d88807159e 0x306c2808c611b1a 0xf407c8e1302fe) (w 0x267437d40f98056 0x8841128235035a 0x5e4091830303b2 0x380470a850b07e6)) (q (w 0xac0448a1b0056 0x36c661a86ee9837 0xcac7034c1b9836 0x381c4f48cf29c0f) (w 0xcac60d84d10c96 0x8aa4f4c0f90316 0x68c0d686fb11ba 0x8dc0b2828510f2)))))) (q (q (q (q (q (w 0xafc19e8339046a 0x385437386f90e06 0x56c31982e51436 0xac7008db10656) (w 0x13a250dc02b0112 0x14141f64c1b8ff6 0x21946d283ad1256 0x385438186f7057e)) (q (w 0x592703c4d10c96 0x23b419d82cd0592 0x1bac3cb8e138476 0x18cc703878d0e96) (w 0x386e25b83ec9c0f 0x1ee437783fd02f2 0xcac6e48a1b1c0e 0xb940c5808902b6))) (q (q (w 0x27a607c89e90056 0x5e250dc7cb03b5 0xcec4fc815d82ba 0x1fcc6e4c23d0112) (w 0x1edc28187371436 0x38765088cf29c0f 0x168c0f78cb30c8d 0x134470e864a9967)) (q (w 0x219415a88b913f2 0x102427d4e1f8942 0x9643038e218b96 0x388e70183a90b52) (w 0x1efc712c4d91351 0x387c713c7310f72 0x14046598e231202 0x381e0bf8e070652)))) (q (q (q (w 0x16a412c82c11c05 0x1f2c6e482c18fe6 0x137c3504e1f8056 0x387c39b4e2389c6) (w 0x1d1270fc7b70a06 0x372643282bf1b92 0x38a63c58acf0e59 0x38826e4c0891b92)) (q (w 0xea42d48e0308ae 0x2b3c4024e2184b2 0x1f3453787d69c57 0x14047104e2d8692) (w 0xac2808dc91202 0x38be18a865c9b93 0xac2808dc91b19 0x38ae71587449b93))) (q (q (w 0x1b4c7144e318112 0xc246c680891c62 0x387c01585011b92 0x3e44f4817f1c0e) (w 0x71207cc03d0056 0x12845bc80d510da 0x21b616c80ff0562 0x1edc37a807d1b3d)) (q (w 0x62c02f850293d3 0x159202fc2d911ca 0xd3443d853b1ad2 0x21b4195843908f6) (w 0x223c0c582750562 0x140467684a101fe 0xb644728ac700be 0x34ec3fc405f81f2))))) (q (q (q (q (w 0x21b60bf87370f6e 0x140c4368a1b02c1 0x17c01e802b0f6e 0x14ec21c847a82c3) (w 0x48401d81c516f2 0x9d431682b11bb2 0x33b425080ff111e 0x17c0bf81610a02)) (q (w 0xee07c82d911ca 0x3e202fcbbd0561 0x58601e802b13d2 0x1fe418c84e5169d) (w 0xad410e486d8fee 0x21ee044821d867a 0x123424883f50d51 0xc545a585090a16))) (q (q (w 0xac3a987ed0f92 0xfd41648e1893d3 0x142c19c848d0922 0x1d4c3f687c90a12) (w 0x1cdc43d89e90056 0x5724f4c02b02fe 0xb020aec33b0112 0x21b44f4815d047a)) (q (w 0x5840bf87370a06 0x3e43e587b70fee 0xf601d803d0056 0x8920b0cd9f0e05) (w 0x2d1c4b542c18346 0x318c560486d90c6 0x1c145a7830910da 0x21ec11a89490476)))) (q (q (q (w 0x27a6015808901fe 0x14044f48d9f1ae9 0x2240b0802b0112 0x3fc43649e98056) (w 0xb242fa861c90db 0x1a842e6865d0a8e 0x123424883f307ea 0x1be438085090a16)) (q (w 0x8ec11b86f10dce 0x21b4700821d046a 0x2b4a10ec02b0112 0x11ec1b180d5006a) (w 0xac435989250c16 0x252206ac0ff19da 0x35415a833d0b52 0x874268864b0c92))) (q (q (w 0xac195808910da 0xec07c89e902c2 0xac01e80890316 0x586280887481ab) (w 0x192467986b314a1 0x1434268847d0c96 0x5843e388930a16 0x22406a86ef07fa)) (q (w 0xec01582e50316 0x35607c803d01fe 0x33b40b0c30916d1 0x201a10ec27510da) (w 0x153a359c7391b7e 0x162c3508677059a 0x18e4246849107ea 0x1ca42df89d7138e)))))))) (q (q (q (q (q (q (w 0x2d3c18c87330e76 0x1d1c041882e8b7f 0x16fc3f388130ec6 0x224715821d0d66) (w 0xaa041c50118c2 0xca4710421d9c62 0x16fe43d823d1002 0x196c0ec80210449)) (q (w 0x48c05981390606 0x12441fa81790d42 0x1424285817b091a 0x224399873b0e52) (w 0x16fc1948089159e 0x8f470188008b7f 0x16fc268873902ba 0x8c1f8415d8a02))) (q (q (w 0x4e425b86a10cb6 0x5ec0bc8d930166 0x134c399873b0e52 0x16fc0ae84d909aa) (w 0x140410e85010112 0xec01580830056 0x3540bf80f9007a 0x140406a817f1bd6)) (q (w 0x32ba01dc02b007a 0x2d44602403d8276 0x94041c08912aa 0x1e0206ac03b0056) (w 0x4a40bc40f992aa 0x1cb410ec08902bb 0x5fc01580f912aa 0x35601d802501aa)))) (q (q (q (w 0x17a07ccdef0671 0xb642dfc17b01b6 0x354376823b00f2 0x1a8233bc03b0056) (w 0xfd45468bb308fe 0x1d9c602812707f2 0x2243d2879d0e9a 0xfe471141278056)) (q (w 0x1ace3b2850d0a12 0x19dc0bf81270e5d 0x1ba33bc03b004a 0x18b42b0855b0666) (w 0x15c2037c2d90c5e 0x6cc602457184ba 0x1d9e044833b061e 0x3c41fc8de102f1))) (q (q (w 0x5ec60284dd09c2 0xe42436c30f136a 0x21b4382437d86fa 0x8ec37886e70df2) (w 0x1d1a43ac0890ece 0x1ccc39d872910da 0x5fc04481790252 0x16fa436c02b10ea)) (q (w 0x188c4c848758112 0x252403784a51a5e 0x62c2798875046a 0x21b4015850305b2) (w 0xec01280d50cee 0x129616c887480df 0x1cfa43dcc1502f1 0x1cc09481a311fe))))) (q (q (q (q (w 0x36c1f981790562 0xac43d817b180a 0x8d411e808905b2 0x21b4037817f094a) (w 0x35401d80250056 0xccc677406f8cee 0x187c15a85be894b 0x21b614586ec8cef)) (q (w 0x21b40bf86b30e5d 0x1e743d284850112 0x1ace01287af0e9a 0x1c0c436c3fd1809) (w 0x21ec242867690f7 0x22418486490bde 0x19de3b384f30676 0x1d9e18483371255))) (q (q (w 0xb240bc852d1661 0x21ee603833901e2 0x121409f87050ece 0x1bc437386f90e06) (w 0x22433b823b046e 0x1acc28180250316 0xec01580d500de 0x5e4175822081ab)) (q (w 0x1d1209fc33b0112 0x2354186833716ee 0x5743a242eb8612 0x1cec394887a8cef) (w 0x1d9e0bc81290e66 0x21ee29385230c35 0xbac04487670ced 0x1acc06a817f027e)))) (q (q (q (w 0x1bc01d80250056 0x454346862e80df 0xb6415782ad14aa 0x45643686ee81ab) (w 0x4540bf815d0e61 0x1e6c012802b0112 0x2f0a037c03b00de 0x166c2c38073165e)) (q (w 0x3fc16c805e822b 0x17e11d8e150f02 0x17c3d789c71c25 0x1e943d186ed07fa) (w 0x56c04485010e9a 0x2ba4403405f8316 0x87c3c5413f8476 0x87c37b42eb9c2a))) (q (q (w 0x22428082eb0d67 0x11ec01a8bf085d7 0x223c31682b11936 0xbac07f82d919da) (w 0x306a175c02b0942 0xad41584767891a 0xf443b3486d8346 0x2746c9850b0a1a)) (q (w 0x4fc31987cd07fa 0x4fe10f823b100a 0x1d9e111886d0679 0x17c175813f0d65) (w 0xec01580890a02 0x17e037818b02b6 0x4fe3d1860d0e5d 0x4fc175c0891a65)))))) (q (q (w 0x140401d802b027f 0x17e02f817f00de 0x1ace04488590f71 0x140402f886d8f36) (w 0xee01d802b00de 0x2b4202fc55b0c5d 0x14fa037c6390796 0x1ca4dac353069a)) (q (w 0xf0c25f49e984b2 0x317a50dc4d50a16 0x240a94a518652 0x21947054ac1800e) (w 0xac78672 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(12,9740097065692600344590),(14,117660227911766),(18,117660630597718),(21,1425454),(29,12886327449),(30,50583642497083),(34,138551015710807),(43,96768768655499),(47,1121528813870317752),(55,20771540470983943131799324541116284994),(57,1139543212648169648),(58,101713214709819),(59,9003105606939157643476),(65,100065222516783),(67,8892326058356624605360),(72,11678122127),(73,1062978719844090060),(76,819750799357435930),(79,9335115465721481019580),(83,76473450484228299546919088),(99,116009685147786),(103,6567734527056520831059),(106,9187564016834813739161),(111,7896026202246511779890),(115,544983387359035417),(118,626472924476854018960980017339),(124,292766415130648598),(136,9297978754053366800431),(138,9335137998011658223760),(147,837765194041475101),(150,1094443435035164731),(151,1135024766727962710),(158,1121523314298642585),(159,119859250954287),(160,1825580289944514897476308764278790),(164,986394981559394438),(168,8966176093294126874824),(170,119859250954395),(171,1085497266528444561),(174,3959660558),(175,1115162498626862568999740453831568170053509146),(176,12685090881),(177,1094503917571121322),(178,307039355139028688265290203164),(182,6789226069126859063431),(190,2434166482140530021328044186452002),(205,18943527403751223005433429638244778050),(208,1819509228529057826),(210,7158165463547868733606),(211,1094504467595583677),(212,963856641651556376),(213,8389353489),(217,138548129792081),(218,10847144907794660253702),(219,1135012671764455511),(230,132506654998729),(237,9335174030110097948859),(241,1342104577880973322),(242,10994736882480702701614),(266,963876435344367639),(269,129758144315567),(270,3959808029),(271,6107389999),(277,9335137975472475209885),(284,14942159963120948363279),(288,35737819226129),(303,1139544311153205436),(306,15772238001),(310,14757656497436332810258),(311,11289920813158069854226),(312,2312358120432819174024336059219974),(323,112434676557185976996888658),(325,720913),(352,91812375379982),(353,1135024766325276758),(360,9187577548526832779416),(361,132504037499032),(373,119857236893743),(374,517972787932577842),(392,14351864157160289263626),(398,129206375235771),(399,13282196222757367849000),(428,14794739153262386675778),(437,5839069206),(442,12027736550504988753992),(446,75264524642100620440240272),(447,126457260597382),(448,126458200121478),(456,1121528814205984944),(457,102158438020457321854566470),(462,12416589889),(468,139104597450940),(473,8523269561548874842287),(477,119860459298954),(478,128656552321162),(479,128657491845258),(486,1116992773347090489),(491,129207784546474),(497,116010960470195),(507,106115422945456),(520,16107839632),(521,66528238821432),(523,68727597441077),(530,12470404365078758055954),(531,4612231017211802509404),(532,12470512453668838203410),(535,1099011915513610422),(538,981902380739747986),(539,1089988771796639890),(540,1089990970819895442),(544,139104597401793),(547,68727597654041),(558,59817693976803354810692666100921557064),(567,8966153550553824026798),(587,2434136767347830231678982132613144),(594,139104395952285),(596,102816082436238),(597,136354006220952),(598,1094478076094660755),(605,123617277192009961124986914),(628,2515266406971510306941989988876316),(630,563013181447299101),(638,138553297944732),(639,544997684231815238),(649,194620672491619),(650,194621209362531),(651,194621209395299),(653,1121496924475826202),(654,16242229475),(655,16242262243),(661,6241755206),(662,14351864159359312551942),(678,139104597016669),(679,123617277192009961460531234),(682,1269774),(683,13282196222757367775272),(684,13282196226605859799080),(694,9297978763949777223767),(696,828762940709953565),(701,58827831902255),(703,9335169497371264868506),(713,9335174029561080512725),(714,277331515939669825596508405794),(715,307042076882518961542083969090),(716,1639378441600868428),(729,112434676561689027270869044),(730,544997683224911928),(735,828762939971723278),(745,1103497920874348738),(763,788223404418801720),(764,130303940485159),(765,19940793260981850140194676532354359330),(766,963849490866233359),(767,1085497268072161446),(772,1117027414004564156),(774,6107291677),(794,9187564032779745771696),(801,136355885326525),(806,76473450484247541000306859),(807,14351864145614343323654),(808,247607957310049706232072331270),(809,14499438098204019736582),(810,117659959230511),(811,1747451634491129890),(812,14942159955973048975366),(813,15089733908562725388294),(814,1842027226665910306),(816,3350793),(819,1135043456009371735),(820,277330306866276256178634031138),(821,563012080190840879),(822,1805998429646946338),(823,14499591248083033849922),(824,3187043),(825,846779546028261515),(826,68726658130002),(827,1116978477548396558),(829,11677655065),(832,91816201084998),(834,1085484072456175761),(835,34458075451054643992657938),(836,463924643125338182),(838,9187564044322335940742),(839,783706608773414958),(840,1121528812595069073),(841,35737282363409),(842,15705358563),(843,139104060145744),(844,3187015),(845,14647165200672710262850),(846,3219821),(847,891353100192596835057327996998),(848,15052993570294320398402),(849,9335174031211019157688),(850,1085497267400867984),(852,14942313105852063088706),(853,132506923434129),(855,3187027),(857,981890276178485295),(859,129204428857486),(860,9003105606931707560027),(861,124804368777350),(862,80273610948643),(870,80273610948675),(871,1085494518957662409),(872,284756435538809090376894529542),(873,66524816048183),(874,80273610948709),(878,1035908187906162790),(879,1089951383434608754),(880,1080944184179867760),(884,139103993299101),(901,9335174018564219273410),(917,117659959410840),(932,76473745632143924931395778),(936,702641815480746012),(946,15089828501748160110606),(947,6752183906659150979086),(950,995415378108162204),(953,123616834470152191827386402),(954,1139516821147631786),(955,297140974714950986839901093940),(956,121510599155912),(958,132506990739645),(1049,136904768421980),(1050,8855301942176215605295),(1051,7583907910),(1052,6980165699),(1053,121510599205058),(1054,121508585685149),(1055,8486186887577791701081),(1056,1117024659184681049),(1057,6107389974),(1058,846779546229465235),(1059,1094503917638443206),(1060,977399330331181209),(1061,6715317470896962609180),(1062,58639839069356077190865030),(1063,247613398103517356856889901090),(1064,15839617219),(1065,100617260548153),(1066,119311240405195),(1067,584374197285134641396436189324),(1068,6107389966),(1069,1058448728514674830),(1070,1135043460169924701),(1071,463901001410535466),(1072,828762948495417479),(1073,1094478076094898346),(1074,62126769504303),(1075,1080983767806247005),(1076,8855139778499468304443),(1077,7584022545),(1078,981890284365807663),(1079,8120885328),(1080,4464621021529240969264),(1081,544997682687975472),(1082,101167351070767),(1083,8965991420966902775942),(1084,544971292731129894),(1085,8121000024),(1086,126457864577158),(1087,132506990739631),(1088,70125741106263291079778394),(1089,1062978716488294539),(1090,132506923163787),(1091,3691192334),(1092,16980541611),(1093,68723839295544),(1094,1139543212648366288),(1095,1121523864993988761),(1096,1139547611231568050),(1097,851266649557827642),(1098,1121530463808848073),(1099,963850593868234838),(1100,707150362641645626),(1101,981864992377716826),(1102,1134987379708313724),(1103,864771402066083904),(1104,837749804301860922),(1105,1040432131049119914),(1106,819735405792378934),(1107,96768768458891),(1108,9150548936445525671993),(1109,1040432131183337622),(1110,1139532216458084546),(1111,1117010367546597430),(1112,1121530462063755417),(1113,1121496924475826326),(1114,7121294494496553648182),(1115,14315123807345938333762),(1116,1139547611231617208),(1117,106115422945458),(1118,103366643826827),(1119,1058448728581857446),(1120,1062978718233223343),(1121,1085473625686343855),(1122,1139547611231699122),(1123,1094504467595583658),(1124,1040432131049119886),(1125,9298280537558256320614),(1126,1139547611231748312),(1127,9187528005075795230806),(1128,1044962120432017583),(1129,1040432130981970062),(1130,1134992872366907451),(1131,68723839205405),(1132,8929061886975671803965),(1133,9298280542513911234761),(1134,15503745190),(1135,1139523416203935892),(1136,1117025214578606256),(1137,1035930179346415643),(1138,842274297670213779),(1139,132505715417264),(1140,534854176828931903333271257224),(1141,15772238013),(1142,35737886384145),(1143,132506721296433),(1144,64684099083895969310842941),(1145,12550815898),(1146,2028448957264014187361744988487686),(1147,247607957051741242705001398278),(1148,2170465435547780508135207559380998),(1149,5838856217),(1150,66528238567449),(1151,481917598876090382),(1152,1080983767806246959),(1153,12684107832),(1154,1116998270905163831),(1155,563016481593065532),(1156,66528238559257),(1157,463924642386993199),(1158,68727262248989),(1159,129207784136843),(1160,563012083009781808),(1161,1085494517279621265),(1162,1085497266260017296),(1163,129207784038539),(1164,66524816007216),(1165,1139543212648317098),(1166,139102985822269),(1167,62129386684433),(1168,1116999922856960055),(1169,517967838720778295),(1170,136355885498585),(1171,963872585308356635),(1172,544971292731105297),(1173,1139514067938639928),(1174,12685009038),(1175,517946946456313882),(1176,62129655259183),(1177,517972787932512298),(1178,139102986403949),(1179,1085497268072218825),(1180,463901551636135983),(1181,132506722107501),(1182,138548934844507),(1183,925784),(1184,9187577545770603921478),(1185,1121523315976626377),(1186,1139544860908855483),(1187,130304007086160),(1188,1080959577744744497),(1189,4612194984015730008111),(1190,563012083009683516),(1191,132506923581627),(1192,563012083009585200),(1193,7084252354570109820987),(1194,5838921775),(1195,9150670557827942711496),(1196,100615380688935),(1197,121510196502728),(1198,297140974715023048830643142690),(1199,8634112159971199967296),(1200,9187577558973267247304),(1201,47832447180817),(1202,1094503914685292727),(1203,684627416971264024),(1204,2028404386284037923460473700827142),(1205,1094477526070509718),(1206,1094477526070542490),(1207,106115422830746),(1208,20771621605574722358532351492748804162),(1209,9335137998014409965762),(1210,7969961829224420171835),(1211,133605831188693),(1212,106115422896282),(1213,123615616849935886723506194),(1214,5838921742),(1215,1269782),(1216,5838684185),(1217,1094498968359362743),(1218,562985691509047322),(1219,563016481593032760),(1220,68725584314442),(1221,247615514018863101733507317766),(1222,127007620407462),(1223,1099011915513651410),(1224,16980541660),(1225,68723839270941),(1226,1116972981198831736),(1227,1121529913046376658),(1228,563012083009732682),(1229,13355909257),(1230,1121528813870252208),(1231,50583642390587),(1232,1062978719373934731),(1233,73753440677124285508771914),(1234,132502963167313),(1235,8892267458776856535065),(1236,58830046847005),(1237,14942313105852398665794),(1238,58830449500202),(1239,601696894284350887331099623488),(1240,8523269556600267137170),(1241,101713214709789),(1242,15571148995),(1243,213009),(1244,3959660566),(1245,68725584248858),(1246,385050),(1247,139104060407995),(1248,1099011914909311159),(1249,62129386823697),(1250,712777),(1251,8389353552),(1252,7584186472),(1253,56630755123255),(1254,76473745663678469178458306),(1255,1085497268139327633),(1256,1121529913046393045),(1257,1121530463808970968),(1258,180241),(1259,8389353560),(1260,1777744),(1261,48384350666807),(1262,96218677125262),(1263,1237018),(1264,5838921754),(1265,139103993299131),(1266,8120926233),(1267,1094477525197996179),(1268,1139543212648169617),(1269,1171478),(1270,869297544366366874),(1271,1810520),(1272,133606435250378),(1273,1085481871956377754),(1274,56630755123222),(1275,8389328925),(1276,925788),(1277,1777756),(1278,5369282607),(1279,828762948562706567),(1280,1089990971155439762),(1281,950360688727310483),(1282,1035929081647349934),(1283,50031738896426),(1284,10402586679),(1285,9298276039463033012434),(1286,1139547611231781084),(1287,7584055313),(1288,8929291588153753649331),(1289,15905726568),(1290,66528037666919),(1291,9150666051479267909830),(1292,8560329705974331408578),(1293,6107537434),(1294,9150666051479267770566),(1295,47832514355250),(1296,73449401725068866288173190),(1297,1777777),(1298,972895731106103367),(1299,1810649),(1300,8389533787),(1301,1810545),(1302,7584055384),(1303,9298280542513844240568),(1304,101167351095335),(1305,76473745668182069678317762),(1306,5369315345),(1307,606225),(1308,414381198463688733),(1309,132506990543019),(1310,1712216),(1311,9335151512112900833489),(1312,1139544312226996437),(1313,68727060914280),(1314,517970588104065111),(1315,1810512),(1316,62129319895114),(1317,102158511920029105136517204),(1318,1121528814205984976),(1319,963856090553565201),(1320,139100771532939),(1321,35737819283481),(1322,101167352135815),(1323,1085496717980950733),(1324,1121530462130938039),(1325,116560246309013),(1326,1053922586415644778),(1327,657604719695413264),(1328,409875400350056518),(1329,1117025214175772872),(1330,837771247530205330),(1331,30790016974873),(1332,58829979664410),(1333,58829979664443),(1334,35738087784477),(1335,58830046847058),(1336,819746951604134034),(1337,1085489020191482032),(1338,299613227610234533880162320418),(1339,981878737481195666),(1340,65893393987040003142942866),(1341,1099011912291991699),(1342,3154460710),(1343,517946946456313885),(1344,56630755123282),(1345,76473708761179823231574216),(1346,133605831123122),(1347,12175328519692197920838),(1348,1089974476467519658),(1349,1089988771796639923),(1350,15089828501748159987722),(1351,563009333156601885),(1352,9187573055923462799573),(1353,2028456387322249135360833805762570),(1354,68726658129949),(1355,130307362480202),(1356,9298276039462093471922),(1357,11878801468),(1358,11878801464),(1359,1085497266527543352),(1360,50031738937369),(1361,12507189738243388162054),(1362,846779546028187787),(1363,9150449852305653301398),(1364,544999332492271641),(1365,7583907857),(1366,136905372786896),(1367,100615380738099),(1368,1085495067504287804),(1369,75264524642054433703206971),(1370,1139540462862344379),(1371,5838921745),(1372,16107307089),(1373,139104597016753),(1374,8560329705974532849858),(1375,5839126553),(1376,119857237680263),(1377,3691200537),(1378,3221610538),(1379,9298239962826452434991),(1380,7158129430352400441490),(1381,990894732896059540),(1382,13318846477486608433158),(1383,6107144206),(1384,277331515939669829996165791810),(1386,1269777),(1387,138554908754137),(1388,56630687957006),(1389,563012083009781840),(1390,132506721845329),(1391,414381199000559645),(1392,6973711533054328791094),(1393,75264524642109967228797122),(1394,132506923630768),(1395,1810641),(1396,68723839295536),(1397,846779546028163211),(1398,14462706768234112671750),(1399,8744747586220979339412),(1400,9597173830),(1401,110016824881923523581935690),(1402,139104060407965),(1403,990894732896010254),(1404,282280555275775397087943393298),(1405,1116992771199787055),(1406,11878653994),(1407,2332739578841431260239334627360802),(1408,108807788399861599707005000),(1409,1094503917571096746),(1410,1094478076094898330),(1411,102816082436235),(1412,1139532215182966941),(1413,74962330094207448950431782),(1414,1116992769119141913),(1415,139104060407985),(1416,106115422945434),(1417,753741),(1418,544999334170198057),(1419,74962256293718162583216328),(1420,563013732679901276),(1421,66524816048153),(1422,1085495067505336465),(1423,110016861793428818826592332),(1424,15089733908562725429258),(1425,124802355322930),(1426,6107389969),(1427,132506990485703),(1428,1139544311555875029),(1429,15089733922307694616582),(1430,68725651284021),(1431,132506990485680),(1432,117269494144196338226946082),(1433,35738087759897),(1434,48384350699527),(1435,127008761258150),(1436,1121523865061171353),(1437,1139516821147566234),(1438,138553096110168),(1439,73450951463264434129682626),(1440,9335147005764091478195),(1441,8929066404873044705419),(1442,1139543212648243401),(1444,1058449279075721355),(1445,122105197422654854925770786),(1446,5839020054),(1447,563016480049340476),(1448,100065222467638),(1449,15772180667),(1450,129205569806490),(1451,103366643802259),(1452,1237006),(1453,134698295296056),(1454,1094477526137757831),(1455,9335137998015349522633),(1456,9335043359741414219832),(1457,1269807),(1458,8389263389),(1459,13282196222757367775281),(1460,12415672380),(1461,995415927595483293),(1462,1712220),(1463,262473513392659556898819031050),(1464,1139540463869247708),(1465,842273746773524627),(1466,2150183033198864495656684560629826),(1469,1121502422705299632),(1470,972895730300797011),(1471,1117024656500138071),(1472,9187451394952519974969),(1473,563009333223710749),(1474,68726724976669),(1475,1044962122311057582),(1476,73146875099735434166681735),(1477,108807751488354105707266086),(1478,130304745889946),(1479,63227757641747),(1480,15906332826),(1481,1121515618656944322),(1482,100067437764751),(1483,133605831155925),(1484,1121515617918664857),(1485,563013182588420181),(1486,792729752825897095),(1487,1058449279075868826),(1488,1094503917571219669),(1489,72846377854976078946623630),(1490,132502896590990),(1491,981904030141407378),(1492,11745411214),(1493,5838675982),(1494,132502963200081),(1495,8670987648019666911370),(1496,1058470171877130378),(1498,16980345009),(1499,103366643761299),(1500,132506990543037),(1501,17780452848007418070235588965379039238),(1502,91812442529806),(1503,522480785270726711),(1504,1117025214578606255),(1505,114912589840528),(1506,35738154885145),(1507,873796744135131270),(1508,8966135548799832473746),(1509,563012080190840849),(1510,1040432681274695830),(1511,132506721845419),(1512,8523413684433464967302),(1513,15089733908563262324742),(1514,15772434634),(1515,255045873673483133110011969546),(1516,9335151499467107565724),(1517,6862837375892594237487),(1518,1139547611231649980),(1519,517946396499173414),(1520,103366643802266),(1521,132504104689848),(1522,127008760782983),(1523,3288653839),(1524,1139547611231699154),(1525,282270278373146871828672757766),(1526,66526628151369),(1527,139102986543292),(1529,8634058074443668545626),(1530,563013732679901244),(1531,522480785875066930),(1532,9335174031210079281335),(1533,139104597401787),(1534,9335174031210683621558),(1535,1121515618656845980),(1536,400868200960679950),(1537,463901001343385614),(1538,5839126542),(1539,385046),(1540,3691372569),(1541,463901001410535438),(1542,7583907854),(1543,1135039057962598488),(1544,131953609867318),(1545,131956831207512),(1546,1080966175620202523),(1547,132506923581610),(1548,1425434),(1550,1425430),(1551,1237039),(1552,56630687907854),(1553,1058470169796755610),(1554,19949416053143155257720838),(1555,8929021365024385925136),(1556,7158183480145401471146),(1557,873801694353686703),(1558,1139547061408858300),(1559,824256600088977543),(1560,1135043461848514738),(1561,981890279064297536),(1562,753681),(1563,8388845585),(1564,1116998273120755879),(1565,1040455773099180166),(1566,1035945574924869696),(1567,1099011912359174291),(1568,1139543759182545066),(1569,63475431626800710542344339),(1570,1139547061341700271),(1571,563012083009462289),(1572,139103993348271),(1573,102816082509966),(1574,1116978479696125980),(1575,1117012564556595289),(1576,4868362679073686009366039065919628),(1577,837755298839748666),(1578,12550758422),(1579,68726658129946),(1580,58829979648070),(1581,58829979648014),(1582,968374537145409671),(1583,103366643630219),(1584,138553096110173),(1586,1139547611231781052),(1587,8670987648018593210506),(1588,1040455770549117063),(1589,15906709713),(1590,96768768532615),(1591,139102986404011),(1592,100065222524982),(1593,463924643527843887),(1594,132506923581615),(1595,792729753094332555),(1596,517964540790104090),(1597,117112015749264),(1598,15906234534),(1599,5839126545),(1600,134705611301043),(1601,1139516821147680944),(1602,136905573728348),(1603,58830046847002),(1604,117269494144199087408611362),(1605,1094503917571219657),(1606,75264155684704996470218931),(1607,9187528014428355788994),(1608,981896331680506002),(1609,2515266406971510302438390361505820),(1610,517972787932479526),(1611,136353804386393),(1612,117657945710681),(1613,134704335896755),(1614,133605830836307),(1615,1135035757280059467),(1616,9039854957905986379926),(1617,247725470584586255),(1618,1053925882802675799),(1619,1089954680358510679),(1620,139101174431919),(1621,1089973376754573478),(1622,102814673125422),(1624,9334899240155627520048),(1625,76473229042228024200052892),(1626,981868841137815580),(1627,9150454358104572559512),(1628,517972787999858726),(1629,9150454358654328373400),(1630,128106460790951),(1631,85771571306524),(1632,130303940485286),(1633,75264635363083714307678358),(1634,57181517570086),(1635,96768767614991),(1636,139104395854000),(1637,119860794843274),(1638,8929260061856313491623),(1639,1135033558256771143),(1640,8892393589806684258438),(1641,74962293209700666021634215),(1642,9298122889033457254456),(1643,7158129430351393734795),(1644,1117024664487215270),(1645,9298276032309361516649),(1646,136905372786877),(1647,9150675058121249792105),(1648,9298249001915302977622),(1649,981870491076845706),(1650,129204428857510),(1651,128103306305670),(1652,121506437988496),(1653,6936818046562217574567),(1654,968375087236792473),(1656,1139547061408899260),(1657,139104127246514),(1658,106115422945455),(1659,9298249016208954138736),(1660,9150566931049000927325),(1661,1810449),(1662,9150404784419448447030),(1663,8043694750228364476572),(1664,544999334170386488),(1665,1094498966211616915),(1666,15089733908563463725062),(1667,123615100178949695544115210),(1668,102815746990234),(1669,1085463728873414798),(1670,842274297670353043),(1671,563012083009323025),(1672,8634121186418619629703),(1673,544971292731129878),(1674,9298262511619103187123),(1675,102816284008587),(1676,824254950485901447),(1677,103915594236043),(1678,129207784317098),(1679,968375087236792467),(1680,1040432681274720431),(1681,66195846802871445708161179),(1682,8120926295),(1683,9298280544163245916344),(1684,1135044011537268920),(1685,517946396499173398),(1686,9187577545776577298584),(1688,119857236893723),(1689,119857236893710),(1690,9187564043226314096814),(1691,139104395731128),(1692,481918149437308975),(1694,8486484121854260568154),(1695,58830046847035),(1696,4243215040154167599151),(1697,1139544861982597307),(1698,9335174030111037423801),(1699,139104932995265),(1700,9187582063123052830896),(1701,117659959230487),(1702,837753101695549498),(1703,1089954680828477532),(1704,837755298705260571),(1705,963872585039691799),(1706,8486186851289478258711),(1707,139100771729547),(1708,9150620988537844391975),(1709,50031738871825),(1710,4966629423),(1711,56630687907887),(1712,47832514355238),(1713,76473450376141908490027165),(1714,68727262109756),(1715,139103993348283),(1717,103915594268838),(1718,62126769537071),(1719,138548129792092),(1720,138553096110160),(1721,102266796662923),(1722,1135026962529230864),(1723,56826413437437686773571754),(1724,138555110088899),(1725,1099011913835569335),(1726,130307631538351),(1727,3154329617),(1728,14942425704639981224002),(1729,1117010368285352025),(1730,133603213631642),(1731,8744630492082187133098),(1732,94015492808778),(1733,112736502093620529255030818),(1735,1058470171944239243),(1736,15053106169082238533698),(1737,991305),(1738,1040432681274515591),(1739,837770698042949747),(1740,963876435344465943),(1741,6107562013),(1742,9150666051479267631279),(1744,15089981642828732096546),(1745,282280555275775397087943393307),(1746,9335119933581074186256),(1747,8966104024153404801218),(1748,8929278059757248929839),(1749,1058442681200525451),(1750,1058470169058599051),(1751,963876432860856348),(1752,105562780696640),(1753,1040455773099180175),(1754,50583642497053),(1755,963856090553622614),(1756,529896674458650665234094448726),(1757,50033685356566),(1758,112434676557185976996626482),(1760,1121530463808970936),(1761,9150548936445525671996),(1762,131955757350998),(1763,96768768655375),(1765,1121528813869990059),(1766,563012083009732650),(1767,117659959230478),(1768,126456052375695),(1769,963876433666162704),(1770,136354274656408),(1771,963876433397727248),(1773,963876435343884314),(1774,68727060783121),(1775,68727060275217),(1777,15637291116),(1778,9335151509912937791675),(1779,68723436568605),(1780,9335137998562622144688),(1782,31339772698638),(1783,274752016621166614),(1784,9335142502711535517875),(1785,4243233078744013266991),(1786,1139547611231781051),(1787,6493907013966452818012),(1788,247725469846429711),(1789,9335115471218233794738),(1790,132506990280796),(1791,16107307096),(1792,16107307100),(1793,139104395952315),(1794,9150404794861318799407),(1796,14563647517),(1798,981870491076804751),(1799,4422080329850899015947756206391432),(1800,13466420430076284846086),(1803,69521204589670402100478086),(1805,418884798493450254),(1806,9335142502711602667702),(1809,15052993575241854238749),(1810,7181393949),(1811,1053962172458303552),(1814,128657490935875),(1815,123616354697178088592392221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3642569c32718bd 0x2f0c2e54b478a9e 0xfcc6024b77965e 0x5625bcc7410b96) (w 0x8425d9c0070012 0x13dc5f74bf18612 0x2e411c4bef8666 0x11ec003837e8173)) (q (w 0x199407a42398776 0x168c1998c649837 0x318e11e891898bf 0x892146c28d0c75) (w 0x28c60ee8d391462 0x1a32657cd150c59 0xeec2c3468d8052 0x14045f781ef0b46))) (q (q (w 0x34561fd895099df 0x12f25f6c3f917d9 0x3312368c4bf0da2 0x284417f4d2f835a) (w 0x34ee2e48a118406 0x14d26b4c4d71039 0x12432c4d8d86de 0x212e42587448093)) (q (w 0x213a6cfc1dd1359 0x36fe3fd87550f9a 0x1d7440687db109d 0x376610685c89b93) (w 0x378641284d70ffd 0xf8e2f283e30bcd 0x37ae1a9834f17a9 0x162c5a0cb4105fd)))) (q (q (q (w 0x147c2bc857303b2 0x8342c24e078a1e 0x172c12c86ee9c17 0x133a709c3f307fa) (w 0x2b342ac4e15882a 0xec41fc81af039e 0x2b645c78c950a5e 0x73e288836f1abe)) (q (w 0x6bc20cc41911e9 0x11941d883ab07f2 0x357c56c8b8f192a 0x281a0d7c36f090a) (w 0x1314325455983ba 0x2b3626c8730940f 0x1df62d4877d0751 0xfec3e085a91c25))) (q (q (w 0x2c2e6ac8b0a9abf 0x23fa2acc2670ab1 0x20644108089035a 0x1cba6acc7ad0f2a) (w 0x87c3d48e199c4a 0x155459d4e1f8302 0x224710c22103b2 0x387c714cc83046a)) (q (w 0x3012715c02b0076 0x740c280891572 0xac01d8d47180b 0x8840ec8a889c63) (w 0x320c11a80891c67 0x6b465c4e35864a 0x1e2c3fe85471c6f 0x3564280888f0ffe))))) (q (q (q (q (w 0xac01d8e351c62 0x25f45a84e319c56 0x2c2c71cc4850a1a 0x34cc3d14b0b8112) (w 0x224585801d0a02 0x38c47148181030a 0x2c2e715802b0076 0x1ea43c88d411029)) (q (w 0xeb447c85789a83 0x1e943d780230aa2 0x14c41a2826904c2 0x325414e8bdf0542) (w 0x1e02011c511035a 0x8e28880231b3e 0x8c3d385590f1d 0x72011cd591a82))) (q (q (w 0x1e8c714c0f30a02 0x38ae0d68bdf0542 0x22428081af0039 0x1e343a587850f2e) (w 0x34aa0d7ce2b0f16 0x1e9c3c787fd1c52 0x8c6ac8d41035e 0xc9470e8c2c8047)) (q (w 0x35061978cf0835f 0xad416d81af0045 0x6be015803b1616 0x140415180f30585) (w 0x2c2e3d487ff04ce 0x151c4478c730585 0x387c58585110a62 0x73c1614c73835a)))) (q (q (q (w 0xeb43c580890a02 0x774288894b0af2 0x1d2c3c287910f32 0x35643088c730f02) (w 0xc4c0c0873c839f 0x206440e82671a72 0x252e3d3878f102a 0x2c2c27681810e7d)) (q (w 0x176a276c7a9104a 0x99c17a85790972 0x2eec2eb44b983ba 0x185426b86d10af2) (w 0x1ec41b983ad0572 0xd1425c874d0f5e 0x75c2918c950712 0x12e60d685110a62))) (q (q (w 0x99c1128df905e9 0x14041614b0b83ba 0x12e458587a31be6 0x29f225cc1ad09da) (w 0xec4141826b17ae 0x14442f885790bae 0x1e443cb879903ba 0x12e43c0878d0f0a)) (q (w 0x252c0e780231ab2 0x14044aa87f0839f 0x18aa141cda90ffe 0xa0a25ccb3915ae) (w 0x1e2a276c1ad1972 0xdbc3c48501152a 0x1e6439685110a5e 0x1fba276c4ed0f22)))))) (q (q (q (q (q (w 0x2a543fe850112aa 0x1e3c40a881d0e7a 0x2a5440144ed89da 0x1d0c69787f50a02) (w 0x1e5440c8821105e 0x60425c854709da 0xa0c3c844b98056 0x164471287468507)) (q (w 0x6440ef865b0d42 0x15e42b980bb0836 0xdcc1d68a6f097e 0x60449e83450a22) (w 0x302a0efc1ad192a 0x22448687f311de 0x1cdc67087f90a92 0x23e220dc5470fee))) (q (q (w 0x175c18d822504d2 0x15442f8863d0112 0x2014403873918c2 0x37cc1b9841b0a02) (w 0x32541a285110a46 0x32541c481df035a 0x77e2918181035a 0x17c42eb825d1175)) (q (w 0x14440ef87970f32 0x60414184ed0972 0xac01d81af039e 0x140402287ee8637) (w 0x207439e8a950ffa 0x73c0c082830636 0x73e01d802b035e 0xc6e0c08a950e85)))) (q (q (q (w 0x14043fa84851395 0x2084417831b1006 0x73c3ca882d1032 0x73e0d7803b0972) (w 0x14c2141c1810505 0xa0c28881ad03be 0xac0d781cf05b6 0x34ec3c941df8076)) (q (w 0x18740fe85470a92 0x1e6445a85f11512 0xb940d781df0f2e 0x73c15a82db0046) (w 0x205a0efc02b0076 0x303431c83f31276 0x2241d684d718b6 0x151c3f785010ffa))) (q (q (w 0x17c44c3861d090a 0xa0c0ef881b103a 0x73c15a82db035e 0x1fd20efc03b0056) (w 0x321c401850101e6 0x1d0c27289790246 0xa74150825d0302 0x2064410882f035a)) (q (w 0xb6c01181df0f2a 0xac01d81cf056a 0x87c3d44023835e 0x14044aa801c835f) (w 0x6be3c881af0ffe 0x60471285590e5d 0xac0d7802b0076 0x77e712872c839f))))) (q (q (q (q (w 0xac0d781cf0302 0x8d42bd41cf8076 0x99c69c83090682 0x1404093801c8507) (w 0x336218dc72f0f46 0xc245ef81a319e2 0xa0c69c82b505b6 0x147c0c0831b04ce)) (q (w 0x73c01d81af0046 0x57439641af8056 0x6bc3c080890302 0xb0a0d7c02b0076) (w 0x1ffc18dc50112aa 0x60439c43898f22 0x4a407982c30a02 0xa0c17a82b51a56))) (q (q (w 0xa0e01581dd04ce 0xec141831b0f45 0x6bc0e783890056 0x6145a842838056) (w 0x68c2a2836907de 0x1e040ee8089044a 0xac01d83890506 0x73c0d780230a3e)) (q (w 0xfb47128cbe8047 0x2246d481af875a 0xa0e16d8e34839f 0xc941808df11859) (w 0xec04482830aaa 0x73a141c0230056 0xec0158181030a 0x1bd452787f8839f)))) (q (q (q (w 0xe2661a86f68637 0x11418d850118c2 0x73c01d8181030a 0x2082011c0230506) (w 0x73e0c087431c4a 0x200c28089550fe9 0x8c3ca802b039e 0x356c37e40238076)) (q (w 0x2240d741cf8f52 0x87439f41af839e 0xbac3d141cf8f52 0x7471c8afa8507) (w 0x106e04482830a02 0x12e670f8181030a 0x205440f8d011045 0x1eac68087ae89db))) (q (q (w 0x30343a045598f4e 0x15ee1d680891c4a 0xaa0d7c1af0835 0x12e601d8d470972) (w 0x22e22c8c43108f5 0x2ae40d782db13b2 0xec25c8181030a 0x380a011c0230056)) (q (w 0x12e612b85a90d4a 0x2ad4352c5551721 0x2ae4044850b09a2 0xc946f28d42916b) (w 0x61425c88b491df 0x8e01d80230056 0x35c2088c1110039 0xfcc08884b98a02))))))) (q (q (q (q (q (q (w 0x95c1a0820d0b96 0x6140c0802305b6 0xa0a45ac02b0076 0x22d40d748f9959e) (w 0xac01d8181030a 0x1eac0ee881e835f 0x73c2bd8282916b 0x243642c87b08af7)) (q (w 0x61408885010af5 0xac01d81af0302 0x1a942e541118046 0x1404630850b07e6) (w 0x1140c281810636 0xac01d808904ae 0x11ea0d7c1110046 0x12e418d457b88fa))) (q (q (w 0x6040c280451572 0x8c08881af0637 0x49c3d040238076 0x4460158a310e5e) (w 0x49e07f88e919d9 0x8d40d7c5bf0055 0x23a6197803a8973 0x22447484b90681)) (q (w 0xac011803b05aa 0xac434681208973 0x296c08880ff0942 0x1724597840f06ca) (w 0x22406a820d0b96 0x6041a08309039e 0xec01182d5030a 0xc2408840d58056)))) (q (q (q (w 0xd9423e81268223 0xfcc20780410a1a 0x23842e58b2f1b2a 0x73c06a8111041a) (w 0x61404483410302 0xac01d802305aa 0xac04481ae81ab 0x8c16a80d5046a)) (q (w 0x61401d40d58076 0x23fc5ed87aa8223 0x2245ac82b10346 0x6040e780890b7e) (w 0x44401d802305aa 0xfda06ac02b01aa 0xec011825705aa 0x53c528402381aa))) (q (q (w 0x73e27289f8835f 0x35401184b90635 0x7fc1a040238076 0xc6e12b811501ab) (w 0x103e2cf8b7711d5 0x7401581850105 0x23e465f40838076 0x140463080890a16)) (q (w 0x61418d802b0106 0x20e01d80230302 0xec0418c050055 0xa0c6998c528637) (w 0xc6c28082838a16 0x2ae401580890302 0x20e01d81850106 0x61419f864d0229))))) (q (q (q (q (w 0x34ca08acdeb0b36 0xb0e2b682c30a02 0xb0c3978b650f61 0x2242cf85cb07e6) (w 0x45401581850302 0x95c01d80230106 0x12c414141158076 0x60455c80890836)) (q (w 0xb6c08a802b0222 0x2382041c03b0106 0x2a2467f81119606 0x45619081ef0b3e) (w 0x167c26681111511 0x4541908b5503de 0x95c0c083f705b6 0x44601d80230106))) (q (q (w 0x7bc13284cd19fd 0x604190834116aa 0x456041803b0046 0x3802141c1810075) (w 0xb0e6598c61030a 0x1fdc3f7836909fd 0x11404880370fe6 0x1aec0c28113023a)) (q (w 0x2c0c2c481c30a1e 0x131c266814f13c6 0x2a245db82c30a02 0xc841418b5503de) (w 0xec011811505b6 0x103a022c1110106 0x36c60e4083840a 0x8c0c280828123)))) (q (q (q (w 0x2d6415740838076 0x295407b80128223 0x5b45e34115855e 0x2241f6416d8562) (w 0x20c55c88eb074e 0xec011802b030a 0xa0e04482228107 0x140c07f82b10346)) (q (w 0x20c1a082350056 0xb0e01d804505aa 0xd3c08a8bbd02d9 0x7f410482651342) (w 0x61411a80890586 0xac04181810682 0xec02282d50046 0x36c603868e8047))) (q (q (w 0x1165bf87f28077 0x1eac041c5711bcd 0x201a0b6c82b0e82 0x20e3d187390106) (w 0xb0e38c821f0e1d 0xc6e24380e51b75 0x2dec207c255030d 0x12e607287248837)) (q (w 0x61a263c40f0681 0x1c3a12dc34104b6 0x87647d8707043a 0x26f227fc2130046) (w 0x131c19284ff124e 0x205a263c2130046 0x24ac25c44ff86de 0x84c011808902f6)))))) (q (q (q (q (q (w 0x84c0118c97056a 0x12e626382d7065e 0x15b63fb8b5b11dd 0x2242b6892702f1) (w 0xad416b8c970972 0x84c0118503098e 0x131e5b1857e8973 0x131c09fc501027d)) (q (w 0x106a25cc32f0972 0x84c01184b9065e 0xcc45ad86488837 0x1c9447d87f68973) (w 0x84c0118c970972 0x2ae225cc50309e6 0xcc4263456d8306 0x15b428644c785ae))) (q (q (w 0x1eac10f88008adb 0x16a412b89148ae3 0x15b42bfcbef0306 0x16fe24a87ae8adb) (w 0x15b462782c3043e 0xb5c25c8501098e 0x106c1098023056a 0x1c0c24a86e28587)) (q (w 0x12e6284850b07fa 0x131e1a0823510e9 0xb0e20d83310586 0x1efc2808c5b0f71) (w 0x134424386e90f6e 0x1c446af850b0a1a 0xb0c04482130046 0x84c01182c30312)))) (q (q (q (w 0xff40c18d748587 0x106e258850d0a12 0x20c22b6c1830dc5 0x12e2326c727092a) (w 0x193426b868d8306 0xb5c10980230836 0x21d62588b3c8d1f 0x18fa2dfc5bf0e1d)) (q (w 0xeb4293844515a2 0x35941c583fb068e 0xc4c2858a391436 0x313432685bf0276) (w 0x12c463082130046 0xb5c347887590ea 0x23a60c186f68d1f 0xa2c47485011ba5))) (q (q (w 0x23e647d872691df 0x14341fe88fb0ad9 0x84c011868f11de 0x325c2808c4e8adb) (w 0x14046db87f891df 0x24ee284892b98c2 0x1c1a4a5c0e51371 0x8c47c84e511f6)) (q (w 0x1aac41549798426 0x25e428449a1904a 0x23bc2b689cb9276 0xb5c10980230d1e) (w 0x142426b81b28adb 0x135c25c468f8a1a 0x1bd2347c68f0c9a 0x278e1fe86f70a02))))) (q (q (q (q (w 0x1fe22b6c56d098d 0x27ca518c727090e 0x199c281814b04ae 0xb5c6ff89e308b6) (w 0x24aa4f1c50d07e6 0x14244f1818312f2 0x15b4109802311de 0x24f24bcc4c705ae)) (q (w 0x383a20dc5090836 0x83c5608bb719ce 0x2c742e58b910406 0x142c420825507e6) (w 0x106c0c1893d13f2 0x8c4bc84b10d1e 0x131c16b856d0426 0x131e6bf86f48837))) (q (q (w 0x84c011821d1275 0x1c1c0e78720843b 0x1fcc49589f88adb 0x15b6518856d090e) (w 0x142c49584e516f1 0x15b42d785cb07e6 0x8c28080891462 0xcb410e80830426)) (q (w 0x20e20d820d040a 0xfcc2e589f902d9 0x834041893d0a16 0x20e20d832d040a) (w 0x84c01188ef1395 0x20a0b6c32d10ea 0x5b2041c41b0642 0x106c04182d70642)))) (q (q (q (w 0x5b659287b08107 0x142210ec9f91001 0xfec420441b91de 0x21d6284850b0adb) (w 0x88a49dc4870e39 0x19ec097493d847e 0x84c01187110a02 0xb0c041879b0d66)) (q (w 0x1edc0db8300825f 0x1cc428083270296 0x1f1c26b84e50f72 0x1f043528e12836f) (w 0x6dc044850b13f2 0x20e09782c30106 0x21d2097c9f90f81 0x81c0b841b789a2))) (q (q (w 0xa2a161c32d0682 0x12e43478d75189e 0x12f2352c1830d1f 0x243440346b38276) (w 0x1ec409d8806921b 0x272e34a8c3092f3 0x5c24f1c3d909f1 0x1aea51cc32d00ca)) (q (w 0xa0a527c1010206 0x379c3a24283846a 0x209a52ac7af1062 0x36ba568c82b130e) (w 0x123c3504afb89ca 0x5e2581c4010806 0x20a2112c225009a 0x1fc1124b0b927e)))))))) (q (q (q (q (q (q (q (w 0x8965b1830280ff 0x20a568cad11051 0x15243104b1d866a 0x2d4662987a2967b) (w 0x1e8a5aac16716a9 0x2dde3978b638256 0x32aa5bcc0350389 0x2fda5bfca05199a)) (q (w 0x2eee413881f19ee 0x2ef64dc88430e71 0x1fca5ebc1671675 0x20025edc721090e) (w 0x121c3d04bdf929a 0x121c39b4c058e1e 0x35343d74c4d8e0e 0x265459e86e098a7))) (q (q (w 0x84c41a49958dba 0x2b4e0a38ad2906b 0x2112639cd471a81 0x2b4c6774845818a) (w 0x29ee13c8a7a9957 0x165a2cac5250b29 0x64c4b445978a4a 0x32ce2b58e0692d3)) (q (w 0x2b62115c3330455 0xd8c63d4ccd87fa 0x20a45dd881698f7 0x33be1a885e49777) (w 0x336e310898719b5 0x1d0c03cc079159d 0x1f2267bc7011006 0x4c43fe4cff969a)))) (q (q (q (w 0x31847004d3b8e7a 0x356613980129a83 0x30a23d0c4850f41 0x9b25a9c1f516a6) (w 0x336c66f4005800a 0x30544c0426d8c42 0xeca66dc7f30e42 0x2b426adc1bb11ba)) (q (w 0x27dc39b426d84da 0x357e24287f895a3 0x1c126bfcb1d0055 0x9241a04da980f6) (w 0x1d1a6dbc32d1b5f 0x1bb26ddc7b102ba 0x1e63d1872f00f2 0x1eba6e9c9771415))) (q (q (w 0x13644024de58f42 0x25664ac85349bd7 0x32e26f8c07b0e05 0x9cc68f4df38346) (w 0x381e44187a89bf3 0x36aa68fc2771a3d 0x18c0c44dab8116 0x5ac0564063815a)) (q (w 0x383e1878b1a82d7 0x2ae2709c4570bd1 0x253270ec74102fe 0xfec62c4e1f89ae) (w 0x38ae6ac83009c53 0x363a2d9cd8b0b65 0x10ac2f44d8b83ee 0x38c6167861e9b1f))))) (q (q (q (q (w 0x1422566cacd0f71 0x1c45ac4e35808a 0x68400d804896b3 0xb2416681790093) (w 0xc340bb833905e6 0xa3614683389c73 0xce417880db155d 0x38ee1868aaf82ee)) (q (w 0x1efa71ec08b1a15 0x38fe3de87c3192a 0xcf2541ca8306cd 0x1bc35486171696) (w 0x105c4c4850b0786 0x2626248848d09ae 0x2f02720cd0b0e01 0x5fc37b4e438b3e))) (q (q (w 0x2bae5758e2a9c8b 0x280a715c17f0365 0x28dc3764a03819a 0x392609484e89c8f) (w 0xe5e1cb839b0241 0x392e3e384e50e61 0x324a429c8530671 0x3246814c938692)) (q (w 0x35a66b487fc9a07 0x13e2726c5111359 0x108420c4e4f92ee 0x108612e8c9c8833) (w 0x1cba64ec1e70465 0x7cc1834e518632 0x363e3028d8e9ca7 0x17b2453c249114d)))) (q (q (q (w 0x395e13b8e558862 0x49a72cc2e30561 0xe641bf412785b2 0xd6c1a68a1c9cb7) (w 0xf541ef85829cbb 0x398618c894c9cbf 0x270e37589c30f25 0x1fc43f98e610ff1)) (q (w 0x445e44e618e6e 0x24a731c35306a2 0x24143c14e658b36 0x1efc0988c86920b) (w 0x399e3cd87b90e62 0x172a5efcbdf0ffd 0xeb45554e699982 0x1f1c2c68a8e9557))) (q (q (w 0x1f0439887b90f7e 0x39ae03d86e4951f 0x111e3e284470e21 0x302a736cc7b13c5) (w 0x39be3c888150112 0x39c63dc830f17bd 0x221a739cd3f1001 0xd8c27c4e7580f6)) (q (w 0x7743494e7786c2 0xf7c72746938dee 0x1dda727cb3f0a32 0x11141fa83f9165a) (w 0x11166b289d70a16 0x267a73cc0750c59 0x39f642c8e7b87ca 0xce273fc4d1138e)))))) (q (q (q (q (q (w 0xf645394b819702 0x2d3c5c0880494e7 0x134473f87b9061e 0x374e2878dd29d03) (w 0x278e5568a9113c5 0x3a0e1ec83df12ad 0x2c7658e8e430055 0x3a161ea826514e5)) (q (w 0x3a1e00480c51c2d 0x13441c4c1830711 0x39fe7408e7f09fa 0xb942858e7b1219) (w 0x39ee73f84d1100e 0x296473fce8704f5 0x3a0622684570bd2 0x28b458c861315b5))) (q (q (w 0x200440287ff07f6 0x3a26218827a8c27 0x39e631e85ef1cf1 0x33b2532c0c514c9) (w 0x14dc2f24e8b85b2 0x3a242f34e8d8c52 0x39ea52cca590bca 0xfec4004e7b944e)) (q (w 0x39ce739881e9d13 0x1c7a747c3ad1331 0x3a46537882313ca 0x3912749cc4f0a11) (w 0x14242858c4f07fa 0x142c1f28d32989f 0x3916268813b097e 0x191a74ac2530461)))) (q (q (q (w 0x177c6be88891ad6 0x3fc0dd8d9d0566 0xddc4ba4d6b8046 0x39ec35984151612) (w 0x25d274bc4d11c8a 0x17945848641164e 0xfec3598e73082a 0x134474b86950a16)) (q (w 0x2cba4bace451cf6 0x2d41784e9784a6 0x34c41868e3902ee 0x1fec3e68e398e72) (w 0x1ee462788050eaa 0x2cba4bac4d112ea 0x2ca427d4c4f8b36 0x2cfe59f851907be))) (q (q (w 0x1ee23b6c3610ed9 0x1fec3aa88051c72 0x94c4704e398f9a 0x391471c4e998b36) (w 0x36c5be86b29c73 0x39f42854b7d9086 0x94c6274e7d89a2 0xff41fd86f71002)) (q (w 0x39f4749850b0046 0x38e427b84f506ce 0x25d64ba8e7b09a2 0x224271cc2d90311) (w 0x8a532c47714ca 0xb741028889045a 0x14dc23d844d17b2 0x11ea73ec3e30a72))))) (q (q (q (q (w 0x38e473e4e8d9d1a 0x22e453286010c52 0x8145394e3985ca 0x258459484fb17b2) (w 0x18043b68e390d2a 0x20c4328e729c73 0x222455d822d0056 0x179c1f182a50666)) (q (w 0x2c242b0855f0d2a 0xad417284d11c72 0x25d430086291172 0x256c11c4e399cf6) (w 0x166c63288eb07aa 0x18043b68b3f12c2 0xe645be821c8473 0x38e411c8b090ac2))) (q (q (w 0x180445c862914ca 0x39ec17284d112ea 0x256e74385ec8733 0x1bdc07181850e31) (w 0x1e2c6988c3502ee 0x25d61cc84d11c8a 0x13440c181810971 0x313a25cc39912ea)) (q (w 0x6040db497584ae 0x31f404f8e68836f 0x25dc34a81bb065e 0x1db41288a7309f6) (w 0x27a5bece7b1afe 0x2cfc2cd8957065e 0x2df63b68e7b16fa 0x21d471cc2d51951)))) (q (q (q (w 0x20c0154e4589a2 0x12e45be83351c8a 0x8aa5bece7b0732 0x2df425c8d7f04a2) (w 0x2c2225cce7b0732 0x6dc5be497592ea 0x11ea25cc4b90732 0x14dc1b3844d14ca)) (q (w 0x319434a83df0abe 0x18a452c832f0882 0xe6425c86011172 0x13444fd8e7b05ca) (w 0x1db459f8e828733 0x14de43487c08973 0x12e2434c3cd0679 0x13e24b9c97309ee))) (q (q (w 0x1f6252cc35d06be 0x29643208583190e 0xd3c3e785e50276 0x13441cc835306a2) (w 0x1efc4d487308733 0x29bc2f789a294cb 0x20924d1c3ad1632 0x2b0a5bec7471352)) (q (w 0x1d143cb8e458256 0x2a5440f4e7b8e4a 0x3a6e0448c029cfb 0x2f82601c07d1805) (w 0x28da74ec16702de 0x1ea43768e9f875a 0x314a751ce9d1d43 0x1344751817f1d3a))))))) (q (q (q (q (q (q (w 0x28865528a209d4b 0x3a9627e83991d49 0xe647528be10f45 0x13f44f1816702de) (w 0x3a9e011818c9d4b 0x384a754c23510d1 0x3aa45398367089a 0x14e460f80369c27)) (q (w 0x17241bd80ab014a 0x2b4c5c888770b96 0x964539836712ee 0xac0b384471c26) (w 0x5fc6298b0502fe 0x5bc1cc84d11d4e 0x13f44f18e7702ce 0x23b437b40379d4a))) (q (q (w 0x1e2c74982bf02fe 0x1e8c3dc8805160a 0x278c752802b006e 0x59c0b7839909a2) (w 0x1c9a01bca2709fa 0x1c140bf80ab9812 0x1e645f0877f186a 0x59c01b87b1160a)) (q (w 0x13f41cc84d102de 0x2be409a8c86806f 0x29bc246849107ea 0x1c0c37c89d70a16) (w 0x6ae22d81ab0dfa 0x2e72222cb4f0889 0x6ac6b74447837a 0x1dfe43b88f28357)))) (q (q (q (w 0x29bc1f884151449 0x123457c49e3875a 0x202c4118989144b 0x5e409a89e30eb6) (w 0x11f41c583f501b6 0x14242858c071c5a 0x262604485d108b6 0x2e760df810312d5)) (q (w 0x16c6b7c1430025 0x29ca709c863160a 0x1a544bb84f9049a 0xb4c2e54e2d806e) (w 0x13e41ef83d90046 0x38b401b869512ee 0x3a40778140806f 0x22403f8c0702f2))) (q (q (w 0x1d543e6815b035a 0xe640c18ea280ff 0x36c4f186fc8283 0x142c603847d07fa) (w 0xac04489e38a12 0x504716c18309a2 0xdc1c4803709fa 0x3a3a01bc4fd09a2)) (q (w 0x1eac53784151ba6 0x50626887a90f62 0x1aea182c1d90609 0x2a9451083898286) (w 0x6f42b48d109ba7 0x5060a083271ba6 0x5044bb8b171415 0x1efc4d187c08283))))) (q (q (q (q (w 0x262441545698f8e 0x15a6015856913f2 0x15a24c4c47712d5 0xdc73b814109a2) (w 0x207a0a0c39909fa 0x142c537856987f6 0x1dcc4a84b17882a 0xc5c4cc85150d82)) (q (w 0x1eac1d6894d07f6 0x1ea43d287b10f36 0x5e24a6c5290e9a 0x48c119899980e2) (w 0x374c0de8be103ce 0x13442e8894d064e 0xdec0de85449a23 0x2a946b78a209ba7))) (q (q (w 0x34446e983271443 0xe642e884d1129a 0x1eaa4a6c4fd006e 0x2a963d487b11d1e) (w 0x15a21c4c1470711 0x15a61f883ef075a 0x178c2ef89fb1d19 0xe242568301020a)) (q (w 0x177c41e4d119c26 0x2a945ce82dd0c5a 0x27ec01183990a1e 0x143c55280231a22) (w 0xdc27e8141129a 0x13f40b784d10732 0xac2c6893082df 0x1ea43d8879b0f56)))) (q (q (q (w 0x34460a38d6e954b 0x178441e4d6f8efe 0x1514696803308f6 0x35bc552837b173a) (w 0x2a96552802315a6 0x35be3c98c090e41 0x25340b78a271549 0xdc27e83990282)) (q (w 0x6f46f185428283 0x2f7a0b7ca2106f6 0x1ffc2c6816f0612 0x24c43b8416f9002) (w 0x1ffc400858d02de 0x50440387a30f72 0xdc27e839909a2 0x5be30988068283))) (q (q (w 0x1ea41d681831c8d 0xc8c0b38be08c27 0x87430989319c5a 0x13f41cc84d10282) (w 0x8f440f4141806e 0x5fc0d546139cde 0x105426885d11d22 0x1a544bb84fd1416)) (q (w 0xdc268816f0282 0x1ea426889a282df 0x1efa0d5c7b10f56 0x28a440f46138c26) (w 0xc240918be0929b 0x268c3e08b811376 0x20aa4a6c94d075a 0x27ec4a649bb93f2)))))) (q (q (q (q (q (w 0x5bc1cc81ab1376 0x35ba4a6c4d1006e 0x8c4dd86131346 0x504268894d0056) (w 0x9d441e4613806e 0x13f401b81ab0c26 0xe640d589310732 0x25c20d5c03709fa)) (q (w 0x1f345168adb0a96 0xf041fd858d0ff6 0x25dc2e884d109f2 0x20043ff88070c22) (w 0x5bc0d587fd006e 0x14c201bc1410d2a 0x153c19e85170392 0x22dc35086170ce2))) (q (q (w 0xfd42468a7500de 0x364c5a78509082e 0x1e6c72787a70a16 0xdc2b585d109a2) (w 0x1ebc3ce87a50e9a 0x1be2d783990f62 0x114c58e8e7f0bd1 0x39dc727844d08ae)) (q (w 0x1bc1288a7309f2 0x28ac3d5406f806e 0x3532037c39900de 0x13441cc87af0046) (w 0x221c387406f80de 0x8d41848c288283 0xafc48c816f8672 0xf7c1ea88c08357)))) (q (q (q (w 0x1f040d587928a2f 0x30a22a5c9f91052 0x390c2a582490646 0x13e422684571af6) (w 0x13440fa8e4f0a2e 0x152e037803709fa 0xa72309c2351231 0x1422338c29f1aaa)) (q (w 0xf34338870d161a 0x1e0c48289388ce3 0x974338c6710f7a 0x13e422684570bd2) (w 0x134401580231d06 0xdc7278e770a96 0x39b42be89569263 0x25dc0b381830606))) (q (q (w 0x15f61918e8309f2 0x39dc03784fd1262 0x1e4a498c0371c9e 0xebc138494d93f2) (w 0x12fc00a8349017a 0xc040918d11097a 0x64c2e88309062e 0x4bc1e6833904ba)) (q (w 0xac01186711376 0x1bc27e839909a2 0x24c401b8e4f0a96 0x2f449881b6817b) (w 0x115c6bd40bd89fa 0x20f427e41b7889a 0x1bc05e827184ea 0x2f64fc87aa80df))))) (q (q (q (q (w 0xebe40b8e9b0f25 0x16542e582bb1539 0xc5c3d589710b16 0x27e41f983f507f2) (w 0x1e6c284850b088a 0x1e943ce87b10f02 0x115c69644458e9a 0x76457e8a72897f)) (q (w 0x13e41ef83d50b0e 0xc745c9454b897e 0x8c015854b0ef2 0x111473b84fd1d3a) (w 0xdc2b5806f0c22 0x152e26885d10732 0x13e45c9845712c1 0x27e41d745959cee))) (q (q (w 0x145c2c3802b03b2 0x152c2ca83df07aa 0xe642e884d1088a 0x393c03786110ad6) (w 0x2e4c74043af806e 0x393c73b806f09f2 0xaa222c3af006e 0x60c12886ed1806)) (q (w 0x161c0ec80bd14e6 0x1e0422283df07aa 0x13f41cc84d10f4e 0x2d541d780371c9e) (w 0xebe01b84fd075e 0x1c1dd82651bf9 0x17a4153847b06fe 0x13e422684570c5a)))) (q (q (q (w 0x39dc268859f1d0a 0x11147428b92888b 0xebc01b8e4f00de 0x1be1cc84d1017a) (w 0x6dc27c83d50639 0x1be1d7803700de 0x390c0118a670e31 0x113422b85e904ba)) (q (w 0x39dc3c58e8309f2 0x1ee415f821d1c9e 0x20143c5803709a2 0x39dc2be431d80de) (w 0x134418e821d1c9e 0xe643d1803709fa 0x1fc3b8431d80de 0x8a03fc7a30a2e))) (q (q (w 0x13e45c984bf1d3a 0x13f472787fd00fe 0x1e2c1cc87a3006e 0x13f45aa831d00de) (w 0xe6403787a3006e 0x1bc1cc87a304e2 0x14241fa8a24806f 0x2fb464380bb0a16)) (q (w 0x134422d87af14de 0x1ae2037c7a90f4a 0x2f203fc7a90d2a 0x18042688a2713a6) (w 0x1344037860100fe 0xe643d180370ba2 0x1ea470c87a280df 0x2f2138c39900ff))))))))) (q (q (q (q (q (q (q (q (w 0xe6401b84d10972 0xebe50a87aa863b 0x11346c784531cfd 0x1db459f831d09f6) (w 0x313a18ec06f006e 0x2c2405e83d5953a 0x13443cd82bf063a 0x1ebc3c0806f006e)) (q (w 0x183401544458732 0xc744ba80bc897f 0xe6401b84d1088a 0x240c632431d80de) (w 0x22e44b082b50b36 0x1e6c300876d144e 0x18042208bfd18be 0xdc1cc806f063a))) (q (q (w 0x111653287b8863b 0x1d1427cc9a91045 0x214074865a89fb 0x29ca28bc6a10102) (w 0xc241d4454b8c26 0x152c27d84570672 0x134427e854b857e 0x13f601b84d114ca)) (q (w 0x13f4402854b0f71 0x26a43a044fd806e 0x207a2a5c50b07f6 0x13f410e854b13f2) (w 0x77c3c544fd89a2 0xda0efc4fd0f22 0x302438844fd967e 0xeec1298daa8a97)))) (q (q (q (w 0x166c4ab88c118f6 0x165601181888afb 0x1db425c84fb0afa 0x5bc19e44b9806e) (w 0x6ae0fa81aa82df 0x30d403884a90e05 0x6ac4028745159e 0x391439041ab89a2)) (q (w 0x8c4fc88010e82 0x12e44a684d10356 0x77c27e831d09a2 0x134425c812e8357) (w 0x77c27e831d0356 0x79c63e8b408357 0xcac51081bd1ba6 0x2244f186f683bf))) (q (q (w 0xcf411a823b1226 0xac0118875079a 0x2c5c23d41df83be 0xde443a849f01fa) (w 0x77c5108c45043a 0x6ac01b832b1612 0x1c7a10ec4d1063a 0x1084338449f9812)) (q (w 0x302438c442194de 0x127e34a849f0842 0x127c3c584210f21 0x1a5410e802b0046) (w 0xc7458484d103be 0x12a20efc0370356 0x8761958a21011a 0x6ac18e8cab03bd))))) (q (q (q (q (w 0x1b3c43a41df806e 0x32cc01580230842 0xeb451b86ef043a 0x4ba10ec32b0f7e) (w 0x152a097c8c10b36 0xeec097802b0046 0x1ee43c1821d1692 0x13dc2688b0903be)) (q (w 0xdc18e81ab0656 0xc9453c8774825f 0x77e21885e10357 0x21d419282e104b5) (w 0xdc18e812f09a2 0xc941288c2a843b 0x8c1248c2a84b7 0xc740978325043a))) (q (q (w 0x1344346421d806e 0x8740c0812f043a 0x924614412f825e 0x2ca472f84fa843b) (w 0x31941048c288843 0x624011832903ce 0x127e01b812f063a 0x11347468ac10209)) (q (w 0x2edc3b68bd912c2 0x22e416d82031676 0xc946a183df1726 0x180418e849f1a8e) (w 0x8a24fc037025e 0x2aec1018d2d1852 0x13dc300832b1726 0x12e41018bd68973)))) (q (q (q (w 0x127c27b84f501da 0x3b601b831d025e 0x4be39789a90f51 0x102c3678a97126d) (w 0x35346228022863b 0x1ebc51b86ed063a 0x1ea41d680bd0f52 0x13443d182711612)) (q (w 0x218a138c0370732 0x27043218b0514ee 0x347c009431d9cae 0x9340118d5705c6) (w 0x9d45398a83173a 0x355a24fc3d9036e 0x9d455344b984ea 0x13f4080815289fb))) (q (q (w 0x2e746b584b90efe 0x13f434a831c89fb 0xdc3b684fb093e 0xc760768271036e) (w 0x2d7424fc02305c5 0xc741958e1318ba 0x3b401b827104ea 0x1cbc74c84be84e3)) (q (w 0x2cfc61a86ed017a 0x1e8c138803709a2 0x178c23d431d8732 0xb3c38780ff19da) (w 0x25cc5938093056a 0x3b401b859b07aa 0x2c2405e83990f5e 0x13443cd831d09ee)))))) (q (q (q (q (q (w 0x2f613880370732 0x3b418ec32912c9 0x9c405e83d5806e 0xac71c8c52817b) (w 0x2f401b83350106 0x9c6268839901da 0x14f4257c4af08f5 0x395c5b982d50d2a)) (q (w 0x6ac0ef8df90202 0x6dc13a8bd90eda 0xdc05e883d064a 0xf54076827104ea) (w 0x293c11c40bd84e2 0x94c03988831076 0x166c21080bd01da 0x1cbc3d184bf006e))) (q (q (w 0xe6401b80bd18be 0x1de44758bd88357 0x1bb40d5896108a6 0x317c3b68b3f186a) (w 0x18041cc84d100de 0x1aea037c037017a 0x10c45fc8b9d0972 0x1a520d5c6011af6)) (q (w 0x1bc5fc81ab063a 0xde01b80ed017a 0xa7c30f80db0af5 0x260c452834d1242) (w 0x974005800f0022 0xd442f285ef0bda 0x297a037c7e506a6 0x2f61d68a370306)))) (q (q (q (w 0x13ec05e85830fb1 0x1794320860100de 0xd743e7879f14b2 0xd7c0078011069e) (w 0xdc1a9800b06a2 0x40400940378732 0x349a037c2b318ba 0xe446e0855b0b52)) (q (w 0x3b60168d18817b 0x1e52080cd1b0ce5 0x8bc01541ab855e 0x77e1a98cee836f) (w 0x8e61a0832104f5 0xe92138c2570c69 0x1e8a18ec031004e 0x3744117412f825e))) (q (q (w 0x210c6a84399845a 0x79c10843d582ee 0x114e0bf87008843 0x12e624784930d41) (w 0xaa25fc4d30b2d 0xce415a82350766 0x147a27bc33b1ada 0x111c1168c3b03d6)) (q (w 0x5c40c444fd8496 0x2b403481888a97 0x142c1e785ba8af7 0x15842e9457d8802) (w 0x142a2e9c62f0c5a 0x1032306c3f509aa 0x37432d461387a6 0x3644027865a8c83))))) (q (q (q (q (w 0x3422338c50b07da 0x72c47b468d8296 0x884059804d0042 0xa240bd81790446) (w 0x19742a7828c8043 0x16a45dc42219b22 0xa362cf83908513 0x8619e80210675)) (q (w 0x37408680b102ed 0x1ae60068cd68163 0xcf419c81c90a9d 0x9941028a068ee3) (w 0x23c49647798b46 0x20f6046818c8eff 0x230608082a51a2d 0x3562498c07b0ddd))) (q (q (w 0x253615882af0372 0x1f024b0c1bb0a89 0x5342814965906e 0x1666708859892e3) (w 0x2e924b9c1eb1749 0x1eaa4bac24d179e 0x7842cc49a384ce 0x26ee2ad89b48b33)) (q (w 0x270637789190e05 0x1f62482c3cd1209 0x28fc31849e390a2 0x2ef41ea87a28c63) (w 0x166c428809e87ab 0x160c1e98092813f 0x281e1268c2a8b07 0x14fa50ac1ff0c95)))) (q (q (q (w 0xcf250cca19072a 0x7ac4ee487190e2 0x2896124823093bb 0x11aa513c1eb1c15) (w 0x5d6260817507d2 0x8b2516c3690a85 0x2b922e2c5c50a72 0x7d4126822d0a72)) (q (w 0x16346fa87f8947f 0x151c2dc8a4f8b16 0x11f451e4a598c52 0x79c190821c94bf) (w 0x29de16e862e843b 0x257253cccdd140d 0x398431d82b709ce 0x1fe419d82431326))) (q (q (w 0xc9c52783290e6e 0x16bc2e887530fda 0x1edc3f883090c22 0x69e10681a689cf) (w 0x1e240d3832109cd 0x86415041a7803a 0xb6c38b8d4b110e 0x345411a8341056a)) (q (w 0x1e2210cc76f0f12 0xb6c09187171586 0x2aec44483410606 0x1fc410c87f90c02) (w 0x8e210cc1a7003a 0xbfc5db8d1d0c4a 0x14640f7842f170e 0x8660d3801d0432))))))) (q (q (q (q (q (q (w 0x2e1c0b18603191d 0x8e628c81ef085e 0x19742dc86c9063d 0x35b419e83170576) (w 0xb4218bc23d12a2 0x1f2c168c8b91732 0x2e6416e431f8c02 0x31941ef831f14b2)) (q (w 0xc5c3fc860117ba 0x8f411c87f1149e 0x743b782190f6e 0x1e243e587530fda) (w 0x8660d386110a52 0x31943f88d0f0ff1 0x82437a88c70473 0x79c56482350496))) (q (q (w 0x69c10c8be116ae 0x1fc20d3c01d0f96 0x111c51042199a2a 0x264c01586f50e6e) (w 0x1edc454823d048a 0x8d40d3801d0f96 0x21ac6c18736862f 0x325c568431f9bbe)) (q (w 0xc7c37a81850306 0x370a18bc1a7062e 0x86418b83091b72 0x1fe43f881a7003a) (w 0x743e5821c8433 0x1dd40fe8cb6862f 0x1c5c1628a6704ba 0xc7e00e87f70f12)))) (q (q (q (w 0x61437a823f1c41 0x1dbc00e8089063e 0x86610c81a7062e 0x1f2c18bc1e702dd) (w 0x1edc631802b063f 0x22a400e87890fee 0x359a10cc1a70432 0x8c38b44e78a32)) (q (w 0x30c412e8a6710d7 0x69c3c484e70a32 0x21aa273c01d0432 0x1fdc3c484e7058a) (w 0x8245a941a7834e 0x7d446384e7841a 0x69e00e8219034e 0x1edc0f388a902dd))) (q (q (w 0x86600e87cb043a 0x82437a85850471 0xe6411a82050496 0x69c00e81e70432) (w 0x2fec6ee87f88433 0x1bd42668c810fd6 0x92c1328be105fe 0x7434a81f5040a)) (q (w 0x7d41cc81a70432 0x69c00e82190d2a 0x8e6044876e8433 0x88a435cb030a15) (w 0x6b43db895d847a 0x373a527c76f0f12 0x293e11c8a4f030a 0x6b4527893d0de9))))) (q (q (q (q (w 0x8e611c876f0f12 0x352c0c08ddf0e6d 0x1dbc2fe86f502f6 0x1fe41928e32927b) (w 0x1bd42fe823f127a 0x1fbc00e81a70ede 0x61432a42398472 0x6a211cc76f0472)) (q (w 0x235c19e8737057a 0x1fb401041a98f12 0x1edc11e87c90ea6 0x1dbc044876f0472) (w 0x8e410c87f48473 0x8fe29c862e8433 0x83411683990b0a 0x8e40fa8a89040a))) (q (q (w 0x24f645482b5003a 0x16e40d0838d1b01 0x2c6431d83370b76 0x1fc42c6862d0bde) (w 0x1f243a987ed127a 0xadc15d88a9056a 0x17443fc87b70f12 0x26fa10cca230432)) (q (w 0x125c1c789c90b16 0x137c27183fb0a1a 0x1f243f6801d09a2 0x1e2415e8219057e) (w 0x16e639b89f90f6e 0x1bd412281650675 0x18cc2dc815b02fe 0xaec15b87170432)))) (q (q (q (w 0x1e243a987ed057a 0x8663db801d05ca 0x90c0b282850539 0x1fb40ad8339067a) (w 0x16e631982e50ea6 0x1d4c0bc80810621 0x97418081230f92 0x90c32b829d0542)) (q (w 0xce419e8309062a 0x16e439b87530fda 0x743c487b70432 0xa840bf8d4a8b73) (w 0x264c12287370dea 0x8642dc87f9067a 0x375a10cc7890f6e 0x79c3ba45b99bbe))) (q (q (w 0x1cdc6a585b90ff2 0xa74150825d1b32 0x86411c8789003a 0x16e415a8cf48b73) (w 0x86610c801d0472 0x2e7a2a4c54915b5 0x81412786f515aa 0x7411c81f5045a)) (q (w 0x376a2dcc2190346 0x7411c8be10246 0xc946dc87f88eeb 0x743ba85b90fe2) (w 0x1fe42728e608b73 0x5fc19487758e6e 0xaf412287170dea 0x7418483390676)))))) (q (q (q (q (q (w 0x15ac3db85af0f12 0x79c544493d8b72 0x2f824dfc01d0472 0x164c61f84350992) (w 0x2f7430086950bca 0x16bc51189bf034e 0x69e00e856b0472 0x1aa471184010a15)) (q (w 0x124418a81a10cba 0x16d419c8243091a 0x1fb43fb88a91232 0x1edc3c487c90ea6) (w 0x21ac28443158b72 0x100c249850c8803 0x24f40d383148807 0x59414280de834f))) (q (q (w 0xaf452983390486 0x69c39b817f0e2e 0xb943c487530fda 0x18cc2dc87b7003a) (w 0x101c6588a0e81bf 0x37c37a81a7848a 0x37e49e85b90f6e 0x90c20084030441)) (q (w 0x1c5c15e8a530ee2 0x163462386f502fe 0x1fb406f87f90eea 0x16bc3c487c90ea6) (w 0x15ac2dc87b70432 0x8d46f6833c81bf 0x216c03881f5045a 0x1edc06f87f10346)))) (q (q (q (w 0x7411c82190b72 0x269431040df8f12 0x1f2c12d42198a1a 0x88600e80df0fe6) (w 0x720eac1d50cd1 0x88445487b7063e 0x79c1cc42218c22 0x1fcc126801d0473)) (q (w 0x1fdc53c825b81be 0x1fcc00e87cb0442 0x2af44e9422181be 0xc563fb855b0f96) (w 0x1f2c31388db15c5 0x2b5c02f431f8fee 0x88418a831f00bf 0xc5606f87f30fee))) (q (q (w 0x9443db88a90679 0x1872200c235063f 0x184420044039152 0x1722200c0df0fe6) (w 0x151c20145b99b0e 0x100461485b90642 0x37c3f9801d0f96 0x22a44c944018c22)) (q (w 0x100a334c6110f6e 0x79c20044038c22 0x88400e831519c2 0xc5614a8b8a8443) (w 0x1472110c22104b5 0x74110851f147e 0x131a110c0df0fe6 0x7bc544425b8246))))) (q (q (q (q (w 0x74190801d0a3e 0x131e0a584ce8803 0x1fda02fc05f1b81 0x147418486d319ba) (w 0x24a437a47718f6e 0x7242dc17f0eeb 0x1dc428f81ef1512 0x1fcc00e87890802)) (q (w 0x12ec25c440181be 0x1cdc0bf8717057a 0x1d4c3f684e109ca 0x18c225dc7890f92) (w 0x586303864902c2 0x5fc39b8e2f1c45 0x22a464b8d930672 0x12ec3fc81610fee))) (q (q (w 0x1f243a987ed046e 0x1fcc3e586850ede 0xcd423e84d101be 0x1fe40b087f6866b) (w 0x1e2419a81a91232 0x142c26887cb0d0a 0x37c3f9850d08fa 0x1fe20b0c22107e6)) (q (w 0x5843db8c7315f6 0xfcc06f87f30a16 0xc0454584ce82c3 0x1fac39b83230296) (w 0x142c26884d709ca 0xe9c3fc83f318f6 0xfcc37a807d07da 0x6219ac7f318e6)))) (q (q (q (w 0x198411d824114a6 0xe1c19a86a10f6e 0x142c2868443078a 0x1bd403e83ed07de) (w 0x1f243f6801d02c2 0x8843b780df0f12 0x3384201401987e6 0xcd60f7801c82c3)) (q (w 0x6a425dc5fd1815 0x198603e80208c63 0x173411a81a90dea 0x1fcc19a8c168ee3) (w 0x1fca19ac40101be 0x2842435c0df04ae 0x1fcc43585cb041a 0x21ae00e801901be))) (q (q (w 0x68c3f788cf0a81 0x1bd403e82231816 0x8d448c87f704b2 0x1fcc3c48cc90fe6) (w 0x1dbc00c840101be 0x100643587b70442 0x58471b88cf0fed 0x1fd406f87890a8e)) (q (w 0x1fe43b882210ede 0x1fc443587b70802 0x1f243a987ed066a 0x8843b780df0fe6) (w 0x30d437a40198032 0xb8455a818509a2 0x351c00e85a91a6e 0x15da0b0c0df0fe6)))))))) (q (q (q (q (q (q (w 0x1a143ba4221875a 0x1fdc45487cb153e 0x281c63286050ede 0x1f2c19485a90752) (w 0x6406f87f30f12 0x5860b087b7003a 0x113426480cb0869 0xcd64c987f88197)) (q (w 0x18b2200c32719a9 0xad421ac8a91c12 0x1fe419387370802 0x74190801d02c2) (w 0x58421a87f88803 0x14c42b78e9a886b 0xc84201444d835a 0x18ec22688cf0fee))) (q (q (w 0x37c0b087f90f12 0x17bc1848547003a 0x19a439b44038802 0x233c3fb8321064e) (w 0x5843fc80df003a 0x183c1b18566889b 0x1134294840102c2 0x23ac1e986348993)) (q (w 0x15843018367040a 0x1fcc3e587f10992 0x100c200801901be 0x100e12682388803) (w 0x37c3f984010056 0x10062268529003a 0x1fcc3e58a070045 0xb8400e840101be)))) (q (q (q (w 0xcd2226c4010682 0x1cda19ac7b702c2 0x1edc3c4833510b6 0x5ec05c829e866b) (w 0x105c4348b4b02ee 0x1f243a987ed1a96 0x1fdc0b087f90f12 0x1fdc19a88a90f6e)) (q (w 0x266411840b99152 0x105e503802a866b 0x1fcc3e5844d0172 0x1136200801d01be) (w 0x167c31a83dd0421 0x1f2c301836703de 0x10bc287853087bb 0x151c00e801907ba))) (q (q (w 0x6b43f985610802 0x37c22688cf0f12 0x1b408c817087bb 0xd9c38b814b16d6) (w 0x112c5d382bd0e6e 0x2f8c31687b7086a 0x97413c829d056a 0x1e243e585e70bca)) (q (w 0x6400e85610802 0x1bd221ac0df0fe6 0x18c43e5823b0d22 0x1fcc0b087f90f12) (w 0x2f8c3db80df119e 0x1a5421a86250c06 0x643c481ad07ba 0x233c3f9855b003a))))) (q (q (q (q (w 0x1f2c20b80df089a 0x100400e80df0fe6 0x1dbc12c84ba87bb 0x8d43c488cf049a) (w 0x100606f87f307ba 0x37c3f982570171 0xaa05cc40107ba 0x8d420080b9063e)) (q (w 0x2e606f87f307ba 0x142428684051b01 0xadc31781a108fa 0x1bd43fb82b50576) (w 0x1fb40d48919067a 0x2e43c487c90ea6 0x6a60b087f9046a 0x1fcc0d482570f6d))) (q (q (w 0x18c43fc41a981be 0x2b4218fc78902c2 0x18bc38b847d02fe 0xa743fb82b5057a) (w 0x2e40b087f910f2 0x8ec37a8789035a 0xa8a18fc25d063e 0xd021eec789042a)) (q (w 0xa7439b82b50646 0x6b41f9850b09ca 0x97418f87b70b9a 0x37c3f981610ff2) (w 0x1e240d480b9003a 0x10060bf8654863f 0x1bd411d85fd0445 0x10063c481ad0802)))) (q (q (q (w 0x264c15a88331151 0x1edc200873709ca 0x100605c81610ff2 0xa82202c297180d) (w 0x6b41ee8405042a 0x96c4f642158f12 0xfcc28584e50e6e 0x1fe420082150b9a)) (q (w 0x7406f87f302c2 0x85618f81a90172 0x80c106825b0605 0x37c3f985c9003a) (w 0x25e04b81a90172 0x1cdc1d3842d098d 0x135c27285730fd6 0x143c3f8850b09a2))) (q (q (w 0x244c3428a1902a2 0x162c1f980970dea 0x8543f785c90b9a 0x5843fc80190f96) (w 0x2e400e80df0fe6 0x79c2dc40198352 0x1fcc0d487cb0172 0x7400c876f01be)) (q (w 0x10f402588f48033 0x286c56f899f016e 0x4a40bb81790036 0x7628585090716) (w 0x25e23f84830d41 0x23da05cc1d905e5 0x4340e98017051e 0x5ec087833d0162)))))) (q (q (q (q (q (w 0x2c6187863e802f 0x2ec206fc5f10c71 0x144434f410d8a32 0x2ae41d68a34821f) (w 0x30a20a8c6ff103e 0x14442eb85ef1576 0x147402e8589103e 0x218c370825d104e)) (q (w 0x6ec40b8bb705fe 0x79c0dc87dd15d6 0x26cc15741618652 0x1f040b0882b05f2) (w 0x6a619387410642 0xabc12e8a2f1775 0x16141848339056a 0x1f040d4896d0a3a))) (q (q (w 0x6ec190820d03fe 0x1f7457541a982c2 0x1b8210ac1a90372 0x33aa0a1c143028e) (w 0x8d446b425b83ce 0x1f7467a8c290f82 0x50c12d81e70e82 0x20ac0d481b9042a)) (q (w 0x586158814382c2 0x17da0d4c7dd0439 0x1f040b08143056a 0xce20a1c1e70352) (w 0x25fc1834017802e 0x1f020b0c14301b6 0x8b411a82490676 0x50c18481610552)))) (q (q (q (w 0x5844bf830282c3 0x50e0f3814301b6 0x5863d782bf0f35 0x6a6400813b0f55) (w 0xbd210ac5a911c1 0xc846bb425b84ce 0xa3e67a824903ce 0xd1c1a585730fad)) (q (w 0x11ac21e8428860f 0xc2c0d0431f88d2 0x2044b4865905e2 0x5dc0bc80e901de) (w 0xaec328817887bb 0x5ec19e80ef056e 0xbc418586568803 0x3222185c1730622))) (q (q (w 0xc2c0bb829f0a5a 0x204042830b92d2 0x100619e84010576 0x74414e82e70671) (w 0x337c2de42e78392 0x105e0648e0c880b 0x21a21ac0a30241 0xe8465740879076)) (q (w 0x9d4694856506c6 0x1136126822c8897 0x8c201dc2730075 0x2ea401d44bb83fa) (w 0x3b201dcb590552 0xa9c01d89ff03fa 0x3b673e88008077 0x1b8a01dc03b0121))))) (q (q (q (q (w 0x196c04b44c7890e 0x15be0f9844c8993 0x16e601d82a90122 0x10e22fbcbf70e7d) (w 0xaa4339444f889e 0x112a2fec02b0076 0x16e41538b5911a6 0x2942225c03b03e6)) (q (w 0x112c2fe803b05f2 0x151201dcc1f0056 0x18b2225cc3b08f2 0x184a227ca01089e) (w 0x51c63045b9873e 0x8f44884147829e 0x1c8438f87270bfb 0x1fcc2fe87f08c27))) (q (q (w 0x243c61145fd8ff2 0x17c0e241f983f2 0x2b4c0c4405f8562 0x1c02f82d905ae) (w 0x62a02fc2750076 0x15bc56982a517c6 0x17e02f81f31c7a 0x40446081bb145d)) (q (w 0x2244ae456f84ea 0x184a318c5011202 0x18c42fe88fb0046 0xac2a380830056) (w 0x14e40fc82751a52 0x68c15281c51a52 0x15bc569800704ea 0x2b1c04145fd80be)))) (q (q (q (w 0xac40158ad3056a 0xec02f856f0bfa 0xa3e1478d7e80bf 0xda2b7c1f50b09) (w 0xad45ad45fd8a02 0xb542fe8c971952 0x191c32586091952 0x179426180768c27)) (q (w 0xcbc309407792ee 0x16fc42c88ee8c27 0xebc3d346318a1a 0xe342248e48875f) (w 0x21ec30f885902f2 0x188428483c9060e 0x1c41d786310ada 0x80c15a82d5045e))) (q (q (w 0x9242d48d7d0b46 0xa3c309858b1952 0x60c33b43af8c66 0x2aac477456d80e2) (w 0x15b438184070a1a 0x80c4148823045e 0xa3c3d785a90b46 0xebc65482d50492)) (w 0x75f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(11,2028458857761755621914343507148810),(12,14362787926),(14,30226540101139145859285021),(16,30225580753343826241011726),(17,1425561),(18,117660630597718),(21,1425454),(27,133605495619799),(29,1121499123834839191),(30,50583642497083),(34,1117024663345430617),(36,2028404384167974967734208441761807),(43,96768768655499),(47,9298280512273448853643),(49,515041091275998237371667669128),(55,64986920965243517535568010),(57,1139543212648169648),(58,101713214709819),(59,1099011914909589718),(60,8043618171439626534959),(63,1053962172055650362),(65,12281446447),(67,1085489020795371696),(72,1425559),(73,1062978719844090060),(75,15052993573043837698114),(76,819750799357435930),(79,9335137998013873062076),(83,76473450484228299546919088),(85,1134990677303025711),(88,563009333223759931),(92,94012271190042),(94,9187568552323835166896),(99,116009685147786),(101,121510397894811),(103,6567734527056520831059),(106,106115221553323),(111,563016481593196636),(115,544983387359035417),(118,8855491117548546424861),(124,292766415130648598),(128,102816082608267),(134,8966176092743498285194),(135,7301964597684779710421877654093894),(136,101167352135694),(138,7158165463548002771082),(147,616559429491433382307091914888),(150,1094443435035164731),(151,8634058113479888044090),(158,1121523314298642585),(159,118209983512623),(160,837753097467387918),(161,1080966727188471920),(163,1135009920837574749),(164,986394981559394438),(168,1080992563093962843),(170,119859250954395),(171,1085497266528444561),(174,3959660558),(175,1115162498626862568999740453831568170053509146),(176,9150449853946866901047),(177,1094503917571121322),(178,307039355139028688265290203164),(181,62871116281940435107168392),(182,1135009369000992785),(183,7158178969948300779576),(186,409875400349663254),(190,2434166482140530021328044186452002),(205,18943527403751223005433429638244778050),(208,1819509228529057826),(210,7158165463547868733606),(211,1139514067401580561),(212,1080983769819512859),(213,8929052891873461289014),(215,139102919286923),(217,138548129792081),(218,10847144907794660253702),(219,96768432914478),(230,132506654998729),(231,8389533725),(234,277330306866276256178634104866),(237,9335174030110097948859),(239,16376553667),(241,1342104577880973322),(242,10994736882480702701614),(252,129207784398987),(266,1139547061341700272),(268,1085464275340427320),(269,129758144315567),(270,106665581437103),(271,6107389999),(272,59380809293866),(274,103366643761199),(277,1139543209896444061),(284,1035930730847666351),(287,9187519005030346064039),(288,35737819226129),(301,517946396431958042),(303,1139544311153205436),(306,15772238001),(310,623996742129952887595940380728),(311,11289920813158069854226),(312,9187564032779745771713),(321,11878653990),(323,112434676557185976996888658),(324,139104395854013),(325,720913),(326,1121528814138876080),(327,12953542839),(352,91812375379982),(353,8117436688325892325524),(360,5132066197616877846160935923237048),(361,132504037499032),(371,2398342472200115019817),(373,119857236893743),(374,517972787932577842),(386,846779546229489707),(387,15704358979),(389,16616688747295328213806331075152134150),(392,14351864157160289263626),(394,7301964596777753263759890567290920),(395,873801143791657016),(397,6107619353),(398,8560262142083443318919),(399,102158438020456770957393938),(410,96768768655386),(428,14794739153262386675778),(437,5839069206),(442,12027736550504988753992),(446,75264524642100620440240272),(447,126457260597382),(448,126458200121478),(452,1022419930287661190),(456,1121528814205984944),(457,102158438020457321854566470),(459,7416487435122425118868),(460,1035927981665935530),(462,12416589889),(468,139104597450940),(471,9335169524309702402223),(473,8523269561548874842287),(477,119860459298954),(478,128656552321162),(479,128657491845258),(486,1116992773347090489),(490,119859250954262),(491,129207784546474),(494,247607957531442168560718463002),(497,1099011914909302966),(507,106115422945456),(512,30225580753349874091950114),(513,1085493966584332463),(514,74962330076129278296719408),(519,106114751627416),(520,16107839632),(521,66528238821432),(523,981883135527706767),(524,19109680895795185690677187267669344262),(525,136349643145306),(528,8707709982337003806860),(530,12470404365078758055954),(531,4612231017211802509404),(532,12470512453668838203410),(535,1099011915513610422),(538,65288783350142316842197135),(539,1089988771796639890),(540,1089990970819895442),(544,139104597401793),(546,8634058116778422927424),(547,1040428282691068039),(549,1040455769877831814),(550,132502896591014),(551,9187568539678109270162),(553,1089957431755030544),(558,59817693976803354810692666100921557064),(567,8966153550553824026798),(587,2434136767347830231678982132613144),(591,136352328261806),(594,139104395952285),(596,102816082436238),(597,136354006220952),(598,1094478076094660755),(599,614083247070718255807155339414),(604,15052993573043099418649),(605,96218744406158),(607,37480722275694266997604418),(611,684626314170916880),(612,2028461339989100619057313886584838),(627,130307900006575),(628,2515266406971510306941989988876316),(630,74962256307231153843945528),(635,8523269560994420498492),(636,9150638968849614725149),(638,8929264580848835149969),(639,1080990361923018823),(649,194620672491619),(650,194621209362531),(651,2028448957264014187373290934427663),(653,1121496924475826202),(654,16242229475),(655,16242262243),(661,6241755206),(662,14351864159359312551942),(667,8855301932278463569979),(676,4612231016111888195664),(677,66498004475290311619412108),(678,139104597016669),(679,123617277192009961460531234),(682,1269774),(683,13282196222757367775272),(684,74962256289192566078259256),(692,1080992559536848910),(695,1062978719843836079),(696,1080983769819512879),(701,62871226962402128585408648),(702,7583932464),(703,139104395731101),(705,1062978719844090065),(712,8966090515553142882451),(713,9335174029561080512725),(714,12886327452),(715,37480722275694266527842370),(716,168798665395774055638519414805783537401862),(729,168800160878696225431341351199923669180450),(730,544997683224911928),(732,131957033410763),(735,1116994972370542650),(738,72846377854976078946623658),(745,75264524574547725809893560),(763,70727916354087589706612764),(764,130303940485159),(765,19940793260981850140194676532354359330),(766,16309264599),(767,1085497268072161446),(772,1117027414004564156),(774,745549),(794,9187564032779745771696),(800,123615100178949695544049670),(801,136355885326525),(806,1135043455740772441),(807,14351864145614343323654),(808,247607957310049706232072331270),(809,14499438098204019736582),(811,1747451634491129890),(812,14942159955973048975366),(813,15089733908562725388294),(814,1842027226665910306),(816,30225580753343826241011729),(819,1135043456009371735),(821,563012080190840879),(822,1805998429646946338),(823,14499591248083033849922),(824,20771215873191845066701642312620032006),(825,846779546028261515),(826,68726658130002),(829,11677655065),(832,91816201084998),(834,1085484072456175761),(835,34458075451054643992657938),(836,463924643125338182),(838,120409073991837),(839,1135043460170186896),(840,1121528812595069073),(841,65891770313225160886804527),(842,15705358563),(843,139104060145744),(844,3187015),(845,14647165200672710262850),(846,3219821),(847,891353100192596835057327996998),(848,15052993570294320398402),(849,9335174031211019157688),(850,9298276025716922622104),(852,14942313105852063088706),(853,132506923434129),(855,3187027),(857,50583642456123),(859,129204428857486),(860,873795096478441611),(861,124804368777350),(862,80273610948643),(870,80273610948675),(871,1085494518957662409),(872,284756435575738605669514952710),(873,66524816048183),(874,80273610948709),(878,1035908187906162790),(879,1089951383434608754),(880,1080944184179867760),(884,139103993299101),(901,9335174018564219273410),(917,117659959410840),(932,76473745632143924931395778),(936,702641815480746012),(946,15089828501748160110606),(947,6752183906659150979086),(950,121510666248348),(953,123616834470152191827386402),(955,297140974714950986839901093940),(956,139103993290929),(958,139104597450984),(959,851276546505261190),(976,963872582959571002),(1050,1080969473349263407),(1051,7583907910),(1052,6980165699),(1054,864787345924284551),(1055,8486186887577791701081),(1056,1117024659184681049),(1057,6107389974),(1058,103366643605651),(1059,1094503917638443206),(1060,977399330331181209),(1061,9150404801458388541468),(1062,58639839069356077190865030),(1063,247613398103517356856889901090),(1064,15839617219),(1065,824256598410534972),(1066,119311240405195),(1067,584374197285134641396436189324),(1068,6107389966),(1070,1135043460169924701),(1071,463901001410535466),(1072,828762948495417479),(1073,1094478076094898346),(1074,62126769504303),(1075,1080983767806247005),(1078,981890284365807663),(1079,8120885328),(1080,4464621021529241034800),(1081,544997682687975472),(1082,136355549216860),(1083,8965991420966902775942),(1084,544971292731129894),(1085,8121000024),(1086,126457864577158),(1087,132506990739631),(1088,70125741106263291079778394),(1089,1062978716488294539),(1090,132506923163787),(1091,3691192334),(1092,16980541611),(1093,68723839295544),(1094,1139543212648366288),(1095,1121523864993988761),(1096,1139547611231568050),(1097,851266649557827642),(1098,1121530463808848073),(1099,963850593868234838),(1100,707150362641645626),(1101,981864992377716826),(1102,1134987379708313724),(1103,864771402066083904),(1104,837749804301860922),(1105,1040432131049119914),(1106,819735405792378934),(1107,106114617294987),(1109,1040432131183337622),(1110,1139532216458084546),(1111,1117010367546597430),(1112,1121530462063755417),(1113,1121496924475826326),(1114,8855491099955487432747),(1115,14315123807345938333762),(1116,1139547611231617208),(1117,106115422945458),(1118,103366643826827),(1119,1058448728581857446),(1121,1085473625686343855),(1122,1139547611231699122),(1123,1094504467595583658),(1124,1040432131049119886),(1125,9298280537558256320614),(1126,1139547611231748312),(1128,1044962120432017583),(1129,1040432130981970062),(1130,1134992872366907451),(1132,8929061886975671803965),(1134,15503745190),(1135,1139523416203935892),(1136,1117025214578606256),(1137,1035930179346415643),(1138,842274297670213779),(1139,132505715417264),(1140,981890832175677456),(1141,15772238013),(1142,35737886384145),(1143,136349643128921),(1144,64684099083895969310842941),(1145,12550815898),(1148,1134990677303287855),(1149,5838856217),(1150,66528238567449),(1151,481917598876090382),(1153,12684107832),(1154,1116998272919207993),(1155,563016481593065532),(1156,66528238559257),(1157,463924642386993199),(1158,1135026965348057102),(1159,129207784136843),(1162,1085497266260017296),(1163,129207784038539),(1164,66524816007216),(1165,1139543212648317098),(1166,139102985822269),(1167,62129386684433),(1168,1116999922856960055),(1169,517967838720778295),(1170,136355885498585),(1171,963872585308356635),(1173,138548934844502),(1174,12685009038),(1175,517946946456313882),(1176,105562780467215),(1177,517972787932512298),(1178,139102986403949),(1179,1085497268072218825),(1180,463901551636135983),(1181,1035911484024758359),(1183,925784),(1184,9187577545770603921478),(1185,1121523315976626377),(1186,1139544860908855483),(1187,130304007086160),(1188,1080959577744744497),(1189,47832715468825),(1190,58639802162356030840946826),(1191,132506923581627),(1192,563012083009585200),(1193,7084252354570109820987),(1194,5838921775),(1195,9150670557827942711496),(1196,6752183927553227538483),(1197,601708380666223871826343821459),(1199,8634112159971199967296),(1200,1040455772025577647),(1201,47832447180817),(1202,1080969468651814976),(1203,684627416971264024),(1205,1094477526070509718),(1207,106115422830746),(1208,117660294799507),(1209,132506923163790),(1210,132506721837198),(1212,1135026965348057115),(1213,123615616849935886723506194),(1214,5838921742),(1216,5838684185),(1217,1094498968359362743),(1218,562985691509047322),(1219,563016481593032760),(1220,8966086009753754329254),(1221,247615514018863101733507317766),(1222,127007620407462),(1223,1099011915513651410),(1224,16980541660),(1226,614090803520885369427733446712),(1227,1121529913046376658),(1228,1171482),(1229,13355909257),(1230,1121528813870252208),(1232,9298095841595022508138),(1233,8855274888140710928435),(1234,132502963167313),(1235,8892267458776856535065),(1236,58830046847005),(1237,14942313105852398665794),(1238,58830449500202),(1239,601696894284350887331099623488),(1240,8523269556600267137170),(1242,15571148995),(1243,213009),(1244,3959660566),(1245,136905372786883),(1246,385050),(1248,9150449830856921317392),(1249,8855256889684583260214),(1250,712777),(1251,8389353552),(1252,7584186472),(1253,9298276039463570030770),(1254,76473745663678469178458306),(1255,1085497268139327633),(1256,1121529913046393045),(1257,1121530463808970968),(1258,180241),(1259,8389353560),(1260,1777744),(1261,48384350666807),(1262,129204361502862),(1263,1237018),(1264,5838921754),(1265,15839289450),(1266,8120926233),(1267,1094477525197996179),(1268,1139543212648169617),(1269,1171478),(1271,1810520),(1272,133606435250378),(1273,1085481871956377754),(1274,56630755123222),(1275,8389328925),(1276,925788),(1277,1777756),(1278,5369282607),(1281,116010826260627),(1282,1035929081647349934),(1283,1085474175442182319),(1284,10402586679),(1285,9298276039463033012434),(1286,1139547611231781084),(1289,15905726568),(1290,139104060407979),(1291,9150666051479267909830),(1292,8560329705974331482306),(1293,6107537434),(1294,9150666051479267770566),(1295,47832514355250),(1296,73449401725068867697614982),(1297,1777777),(1298,106114617491598),(1299,129207784415407),(1300,8389533787),(1301,1810545),(1302,127558852329543),(1303,9298280542513844240568),(1304,1135024764043100249),(1305,76473745668182069678317762),(1306,5369315345),(1307,606225),(1308,8117436673482283974795),(1309,132506990543019),(1310,1712216),(1312,1139544312226996437),(1313,68727060914280),(1314,517970588104065111),(1315,1810512),(1316,62129319895114),(1317,102158511920029105136517204),(1318,1121528814205984976),(1322,9298276008122253246514),(1323,1085496717980950733),(1325,116560246309013),(1326,1053922586415644778),(1327,1777873),(1328,409875400350056518),(1329,1117025214175772872),(1330,8633941003392607019072),(1331,30790016974873),(1332,58829979664410),(1333,58829979664443),(1334,35738087784477),(1335,58830046847058),(1336,819746951604134034),(1337,132505983885488),(1338,299613227610234533880162320418),(1339,9187523502581048852632),(1340,9187564043224166654127),(1341,134156727574675),(1342,3154460710),(1343,517946946456313885),(1344,56630755123282),(1346,133605831123122),(1347,12175328519692197920838),(1348,1089974476467519658),(1350,15089828501748159987722),(1351,623994323983066653078063677499),(1352,9187573055923462799573),(1353,2028456387322249135360833805762570),(1354,68726658129949),(1356,9298276039462093471922),(1357,11878801468),(1358,11878801464),(1360,50031738937369),(1361,12507189738243388162054),(1364,544999332492271641),(1366,136905372786896),(1367,824194469963718682),(1368,1085495067504287804),(1369,75264524642054433703206971),(1370,1139540462862344379),(1371,5838921745),(1372,16107307089),(1375,5839126553),(1376,119857237680263),(1377,3691200537),(1378,3221610538),(1380,7158129430352400441490),(1381,990894732896059540),(1382,981890282352779328),(1383,6107144206),(1385,12550643851),(1388,56630687957006),(1389,563012083009781840),(1390,132506721845329),(1392,6973711533054328791094),(1395,1810641),(1396,68723839295536),(1397,58639839069354977142194310),(1398,14462706768234112671750),(1399,8744747586220979339412),(1400,9597173830),(1401,110016824881923523581935690),(1402,139104060407965),(1403,990894732896010254),(1404,282280555275775397087943393298),(1407,2332739578841431260239334627360802),(1408,108807788399861599707005000),(1411,102816082436235),(1412,1139532215182966941),(1413,136355548954712),(1415,139104060407985),(1416,106115422945434),(1417,753741),(1418,544999334170198057),(1421,66524816048153),(1423,110016861793428818826592332),(1424,15089733908562725429258),(1425,124802355322930),(1426,6107389969),(1428,1139544311555875029),(1429,15089733922307694616582),(1430,68725651284021),(1431,132506990485680),(1432,117269494144196338226946082),(1433,35738087759897),(1434,48384350699527),(1435,127008761258150),(1436,1121523865061171353),(1438,544997684231733304),(1441,8929066404873044705419),(1442,1139543212648243401),(1443,2535548816574497813508442351271970),(1445,122105197422654854925770786),(1446,5839020054),(1447,563016480049340476),(1448,981886983817895994),(1451,103366643802259),(1452,1237135),(1455,9335137998015349522633),(1456,9335043359741414219832),(1457,981886977240703003),(1458,8389263389),(1459,13282196222757367775281),(1460,12415672380),(1461,995415927595483293),(1462,1712220),(1463,262473513392659556898819031050),(1464,1139540463869247708),(1465,842273746773524627),(1466,2150183033198864495656684560629826),(1467,981886983817609243),(1468,126457193283751),(1469,1121502422705299632),(1470,9298212941232647929947),(1471,8929260061856649109678),(1472,9187451394952520015932),(1473,563009333223710749),(1474,68726724976669),(1475,1044962122311057582),(1476,73146875099735434166681735),(1478,130304745889946),(1479,63227757641747),(1480,15906332826),(1481,1121515618656944322),(1482,100067437764751),(1483,133605831155925),(1484,1121515617918664857),(1485,563013182588420181),(1486,8966158069546815512711),(1488,1094503917571219669),(1489,72846377854976078946623630),(1490,132502896590990),(1492,11745411214),(1493,5838675982),(1494,132502963200081),(1495,8670987648019666911370),(1496,1058470171877130378),(1497,119859250946183),(1498,16980345009),(1503,522480785270726711),(1504,1117025214578606255),(1505,114912589840528),(1506,35738154885145),(1507,873796744135131270),(1508,8966135548799832473746),(1509,563012080190840849),(1510,1040432681274695830),(1512,8523413684433464967302),(1513,15089733908563262324742),(1514,15772434634),(1517,1080981568514555993),(1518,1139547611231649980),(1520,103366643802266),(1522,127008760782983),(1523,3288653839),(1524,1139547611231699154),(1525,282270278373146871828672757766),(1527,16980222109),(1528,1062946280492335165),(1529,8634058074443668545626),(1530,563013732679901244),(1531,522480785875066930),(1534,9335174031210683621558),(1535,1121515618656845980),(1536,400868200960679950),(1538,963872585039945786),(1539,385046),(1540,3691372569),(1541,463901001410535438),(1542,7583907854),(1543,1135039057962598488),(1544,131953609867318),(1545,131956831207512),(1546,1080966175620202523),(1547,132506923581610),(1548,1425434),(1549,118477903405421912725274630),(1550,1425430),(1552,56630687907854),(1554,19949416053143155257720838),(1555,8929021365024385925136),(1556,7158183480145401471146),(1557,873801694353686703),(1558,1139547061408858300),(1559,824256600088977543),(1560,1135043461848514738),(1561,981890279064297536),(1562,753681),(1563,8388845585),(1564,1116998273120755879),(1565,1040455773099180166),(1566,1035945574924869696),(1568,1139543759182545066),(1569,63475431626800710542344339),(1570,1139547061341700271),(1572,139103993348271),(1573,102816082509966),(1574,963856092365529116),(1575,1139543212648112304),(1576,4868362679073686009366039065919628),(1578,12550758422),(1579,68726658129946),(1580,58829979648070),(1581,58829979648014),(1582,968374537145409671),(1584,138553096110173),(1586,1139547611231781052),(1587,8670987648018593210506),(1588,1040455770549117063),(1589,15906709713),(1590,96768768532615),(1591,139102986404011),(1592,100065222524982),(1593,139104463233217),(1594,132506923581615),(1595,792729753094332555),(1596,517964540790104090),(1597,14295900304),(1598,15906234534),(1599,5839126545),(1600,134705611301043),(1601,1139516821147680944),(1602,136905573728348),(1603,58830046847002),(1605,1094503917571219657),(1606,75264155684704996470218931),(1608,981896331680506002),(1609,307039356319764441215623823388),(1610,517972787932479526),(1611,136353804386393),(1612,117657945710681),(1613,134704335896755),(1614,102816082608270),(1615,1135035757280059467),(1616,9039854957905986379926),(1617,247725470584586255),(1618,1053925882802675799),(1619,1089954680358510679),(1620,139101174431919),(1622,102814673125422),(1626,981868841137815580),(1628,517972787999858726),(1629,9150454358654328373400),(1630,128106460790951),(1631,85771571306524),(1632,130303940485286),(1633,75264635363083714307678358),(1634,57181517570086),(1635,96768767614991),(1636,139104395854000),(1637,119860794843274),(1638,56630687440910),(1639,1135033558256771143),(1640,8892393589806684258438),(1641,74962293209700666021634215),(1644,1117024664487215270),(1645,8855401027965893673072),(1646,136905372786877),(1647,9150675058121249792105),(1649,981870491076845706),(1650,129204428857510),(1651,128103306305670),(1652,121506437988496),(1654,968375087236792473),(1656,1139547061408899260),(1657,139104127246514),(1658,106115422945455),(1659,8929206002165761327151),(1660,9150566931049000927325),(1661,1810449),(1662,9150404784419448447030),(1663,14361845782),(1664,544999334170386488),(1665,133605830647955),(1666,15089733908563463725062),(1667,123615100178949695544115210),(1669,1085463728873414798),(1670,842274297670353043),(1673,544971292731129878),(1675,102816284008587),(1678,129207784317098),(1680,1040432681274720431),(1681,66195846802871445708161179),(1682,8120926295),(1685,517946396499173398),(1687,468430991934283823),(1688,119857236893723),(1689,119857236893710),(1690,9187564043226314096814),(1692,481918149437308975),(1693,8486484144393913065499),(1694,8486484121854260568154),(1695,58830046847035),(1696,1135039062123708560),(1697,1139544861982597307),(1698,9335174030111037423801),(1699,139104932995265),(1700,9187582063123052830896),(1701,117659959230487),(1703,1089954680828477532),(1705,963872585039691799),(1708,7158178974346951868550),(1709,1040432681274704047),(1710,4966629423),(1711,1135024762164027481),(1712,47832514355238),(1713,76473450376141908490027165),(1714,68727262109756),(1715,139103993348283),(1716,1135033564565127261),(1718,62126769537071),(1719,1080963976328511535),(1720,138553096110160),(1721,102266796662923),(1722,1135026962529230864),(1724,138555110088899),(1726,130307631538351),(1727,12953510062),(1728,14942425704639981224002),(1730,133603213631642),(1732,94015492808778),(1733,1058470171944280203),(1734,56631426211878),(1736,15053106169082238533698),(1737,991305),(1738,1040432681274515591),(1739,837770698042949747),(1741,6107562013),(1742,9150666051479267631279),(1743,481939042305794095),(1744,15089981642828732096546),(1745,282280555275775397087943393307),(1746,9335119933581074186256),(1747,8966104024153404801218),(1748,138548129792015),(1749,1058442681200550027),(1750,1058470169058599051),(1751,106115490054319),(1752,105562780696640),(1753,1040455773099180175),(1754,50583642497053),(1755,106115221545117),(1757,1135009371148746766),(1758,112434676557185976996626482),(1759,65889777961274712714018856),(1760,1121530463808970936),(1762,131955757350998),(1763,96768768655375),(1764,72539681625894416395173928),(1765,1121528813869990059),(1766,563012083009732650),(1769,1040455773166362759),(1770,136354274656408),(1771,963876433397727248),(1772,132506721951920),(1776,1135035763588415581),(1778,1117010367815032890),(1779,68723436568605),(1780,9335137998562622144688),(1781,1117012562409136157),(1783,274752016621166614),(1784,136349106503695),(1785,752164366870970471),(1787,6493907013966452818012),(1789,9335115471218233794738),(1790,132506990280796),(1791,16107307096),(1792,16107307100),(1793,139104395952315),(1794,9150404794861318799407),(1795,71333486338788292274503738),(1799,563016478237351961),(1802,990912328102002771),(1803,69521204589670402100478086),(1805,418884798493450254),(1806,1080948030725300252),(1807,563012083009675324),(1809,15052993575241854238749),(1810,7181393949),(1811,1053962172458303552),(1812,62129588363334),(1813,1134993428028817489),(1815,123616354697178088592392221),(1816,544999332492353561),(1818,1117024663345430620),(1821,824194469896364058),(1823,73148646198845033249505318),(1824,73148904205551995882192912),(1825,1117025214511497391),(1826,50031470288921),(1829,1135012669683376192),(1830,517972787932651562),(1832,6862891425685662310458),(1833,842270998598467723),(1834,1094498968694833299),(1835,1094498968694874259),(1836,9150449852304847995030),(1837,128108541304966),(1838,1117024664487215299),(1841,133603750527158),(1842,9335137998015014060236),(1843,70730204092665337591070784),(1844,1085481871218172070),(1845,85771570872335),(1848,594281949061075163749771067451),(1849,8855491117547673845819),(1850,3691192337),(1852,75263601827451043970515003),(1853,9150404801464227528795),(1859,69521204589670402100715667),(1860,131956025802833),(1861,1121514516997619865),(1863,563012083009732699),(1865,1117012564556611674),(1866,1085463728604979342),(1867,1085497266058682513),(1869,56628540203050),(1871,7181393937),(1872,1053944577050501178),(1875,12886327440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c30485fd1ba9 0xb5419783af0c96 0x252c39243af9952 0x61440285010fee) (w 0x101e2728c350e06 0x60438188ef0515 0x101e20387450306 0x60c2b6cc350e05)) (q (w 0xa3c3d7840709ae 0x72309c3af1062 0x135c3b087e31022 0x20c420386130e8a) (w 0x101e14787af075e 0x1bb40478e9f1c0d 0xd040c2820d125a 0x9242df82d510c2))) (q (q (w 0x1ec426b8509051e 0x184e147802b075e 0x6ec15281eb1395 0x18c61248a25045e) (w 0x135c39184270e3d 0x9b432684951082 0xad416a863119a6 0xd040dd820303d6)) (q (w 0x101c4968a25045e 0x2162213c249075e 0xac309842700e2 0xecc16a841a884f) (w 0x2cf21d9c7cf0492 0xad416a880111de 0x92463e81a511c2 0x200a20dc7fd0f9e)))) (q (q (q (w 0x162c34a80df1862 0x2cf44008cd31c86 0xad416a82a511de 0xecc3fe88070492) (w 0x24b40388d328c27 0x106c3098db70682 0xece12487a30766 0x23ba20dcd25080d)) (q (w 0x142c28483fd1bae 0x101c1d985010836 0xef21d9c28f075e 0x30c30784cf06ca) (w 0x10cc13b82b30bd2 0xfcc2e58ab88567 0x23442a386208837 0x23740d282b50062))) (q (q (w 0xacc27e46138376 0x23c0c18c610a02 0x15c26886130026 0x92411681eb11ba) (w 0xb5447781bb144a 0x6ec46e8249034a 0x16946d384ce8567 0x1ae44418059074a)) (q (w 0xfe0478411007e 0xfc0c1893f19b5 0xd4c26888ef0956 0xe0472185630a3a) (w 0x1a540f5822d0372 0xecc15985010492 0xfe14783af080e 0x6141068883011d))))) (q (q (q (q (w 0x6e401f82d50682 0x92434a81eb045a 0xebc20383b30566 0xe064708dfe807f) (w 0x24ac0c2820d090a 0x92416a8db70682 0x28e422884368957 0xd0415281871862)) (q (w 0x1642678381041a 0x3c00680570d72 0x12ac28084d10492 0xe0221bc3af080e) (w 0x10dc04781b918fa 0xfc25588ef0492 0xebc20383b30566 0xe061fd882a807f))) (q (q (w 0x57221bc3fb17b5 0x13f649684ab80e2 0x354c0c28c370dd9 0x2b3c0bd87a30a02) (w 0x24b40388dbb09fa 0x32fa27ecca91b6e 0x3c43388707030a 0x140449389c501ca)) (q (w 0x5e40bd8d330266 0x1cbc39987290e76 0x24b40388dbb09fa 0x2dec27ecca91b6e) (w 0xb5e124828f05ae 0x13f612484fd0681 0x334a309c6a518c1 0x2ae4512822f0406)))) (q (q (q (w 0x23bc2868249007e 0xecc27e82d50c26 0xebc1478213084e 0x2eac383403f85ae) (w 0x60c4958dbb09ca 0xecc27e82d5007e 0x84c213828f075e 0x334c136403f85ae)) (q (w 0x289411786310406 0xb54477803f00e2 0xecc15984fd056a 0xb5c1d78407084e) (w 0xfe1248213051e 0x35fa136c48513e9 0x3b43a0403f807e 0x345c67140ed9056))) (q (q (w 0x92c015428f9156 0x370425182dc8567 0xb5634886031522 0x1baa16bc3ff07dd) (w 0x22403d802b0952 0x2f945d443af80e2 0x1f721d9c1bb1876 0x79c11744079376)) (q (w 0x13f601d82b0884f 0x4c35d83511305 0x1ef45fb87c28c27 0x6f459b46318f7e) (w 0x19a612985cc8cab 0x8a27ec4fd0559 0x17f403b46779a42 0x1a9600786b880ef)))))) (q (q (q (q (q (w 0x29e2273c4e70add 0x128409346b99376 0x1bd64da8a18824f 0x3a1a399c19116dd) (w 0xd442e940cd819a 0x75629181d48ba7 0x106216ac9bb05a9 0x6442cc44198692)) (q (w 0x1dbe0a78e528b33 0xd9c32483df18c9 0xf7e300855f0652 0x371a3b8c3290c91) (w 0x148c2984775846a 0x201467c84f88f13 0xaa27cc8310e8a 0x1ade03880890d6e))) (q (q (w 0x2e12419cd3116c5 0x2d94626458d8b1a 0x1f6241dc50d1462 0x281412e879f1a72) (w 0xfc75348418056 0x305c420868510b7 0x7fc1848c810c06 0x2dfc10682050b96)) (q (w 0x172a420ccdd140a 0x21a6106820514be 0x28c2420c8410c5a 0x141c23e847b1702) (w 0x9cc01d8c61089e 0x140441d403b8106 0xc24011802b0076 0x13f45bc832708de)))) (q (q (q (w 0x172c1f9884119ba 0x3374502820d040a 0x28340ef80868077 0xca45bf86011172) (w 0x83466e82050076 0x21e56c86dc8077 0x44237c685011d 0x11ec15485ec8a0f)) (q (w 0x1a5404387cb1077 0x4c1a7858706a2 0x21f41f980710a0e 0x21e0dc862d0c06) (w 0x18b441d84771941 0x133c64d81108a0f 0x1a5453985070a06 0x1a94442805906ce))) (q (q (w 0x180c43e8087001e 0x2cbc66e88690c5a 0x2e94038822d0372 0x83401d85cb03fe) (w 0x31c4c14087840a 0x34341578d170d76 0x8b40dc808704ea 0x21e01d820503fe)) (q (w 0xec0ff8b591749 0x297465c86de818f 0xabc139805f0dba 0x68c194856f018e) (w 0x151c0ff822d0372 0x834102803b0b92 0x31e66e80870a3a 0x2e94106820519a1))))) (q (q (q (q (w 0xec0ff822d0372 0x31c140800d040a 0x2e945ac8087055e 0x1ee201dc03b03fe) (w 0x2164063c7ff0d26 0x34cc03f41118112 0x1a4e699812e8a0f 0x140428346a598c2)) (q (w 0x231c104822e8dbf 0x374c00981f7122e 0x77c4c785190862 0x4346b98c309077) (w 0x36740f584e71892 0x161a420c51918ea 0x221412685cb1996 0x8ba434c59f03d6))) (q (q (w 0x28ea435c9171a3a 0x160e1eb859d0b06 0x24a43ec3f313f9 0xd9428088a98b3e) (w 0x20d404487669173 0xfc041899b0af6 0x210413d80230056 0x824006891703f2)) (q (w 0x27c420684790776 0x2a141b188b9143a 0xd94280809313a2 0x8bc048847a881b) (w 0x2ec4003891706fe 0x24c21582090406 0xd8c20683650a02 0x38c3c54091972e)))) (q (q (q (w 0x24243cc440d8e32 0x1e2a3b3c8310e4e 0x135c38c88051212 0x22e63b386391083) (w 0x11ec01880351939 0x71c33940fd81fa 0x1e6468988929183 0x2f9c48c48cf9062)) (q (w 0x1e2c0bd87b90546 0xc8c4678d65100a 0x201a191c30905ca 0xc8c630863d16fa) (w 0x11ec46080db0612 0x8c07e837f0026 0x3f628080cd04ba 0x298a191c8410ecd))) (q (q (w 0x1d9e285887507e6 0xd7c5e480fd0646 0x10ac2f285ef13a2 0x33459485010122) (w 0x3365cb8363150a 0x1c644778e310f71 0x193471887c681fb 0x217407e84d70e4e)) (q (w 0xd45d440fd8ece 0x3fc23d837f0062 0x33401f80fd0046 0x17bc4e88b9706c6) (w 0x2ca4280842b0bca 0x15c1268cd8819b 0xd7c72b81bb0026 0x3340118dd313a2))))))) (q (q (q (q (q (q (w 0x23c16f843481fb 0x743a342df9752 0x1f9c3b188130f62 0x2354728464d900e) (w 0x2954733864d169e 0x484020817f18c2 0x3406282df1872 0x8c6e980fd1792)) (q (w 0x2a1412e8b9706c6 0x10ac2f2845913a2 0x33459485010122 0x22e45d6850a81fb) (w 0x21d40c6832304b2 0x17942f789d10646 0x3f459485010856 0x193604486de85bf))) (q (q (w 0xb8c5e647678056 0x112e6e981bb0896 0x1f9e403821f0f61 0x14242df821f11dd) (w 0x3344e8844b0056 0x1e8a420c2df01fa 0x1f9c26b87191c1e 0x112c01548b98106)) (q (w 0xb7c420885d1172 0x2744594850101fa 0x32f451240fd819a 0x31ec04788750b9a) (w 0x32ea16fc249007e 0x112e01f822f03fe 0x60c349c5010d25 0x92416f844b00e2)))) (q (q (q (w 0xb0c04486a485bf 0xc8c16f802b05c2 0x11642f789d10bfa 0x2ca428080910bca) (w 0x11ec681800d0012 0x3f401f8bc9018a 0xb7e5cb842b150a 0x80c225c5c91c01)) (q (w 0x23c512822f0a76 0x31840118249030a 0x31423d82df0302 0xfc5e48009001a) (w 0x2ca45cb850101fa 0x3f6066842b150a 0x12a45d28ab9138d 0xc243398c29172a))) (q (q (w 0x21dc0f982751aca 0xc24369889285bf 0x1e6471287471442 0xb9416f88251062) (w 0x12a46d842df84ea 0x2e540a3824910f2 0x19cc1818c290346 0x51e0f9827504ba)) (q (w 0xc2431e8ad318c1 0x201c402878b028e 0xd7c6e9887705be 0x10ac2f285ef13a2) (w 0x9d406685010122 0x2465948a8501fa 0x1c9c3928b4f0e21 0x23f431e8830828f))))) (q (q (q (q (w 0xbe44b78905028e 0x9d4191830905ee 0x8960f6822483e7 0xdec2a2803308f5) (w 0x21dc0f9822485bf 0x244011802b05be 0x17942f780cd01fa 0x2e5c5948a8513a2)) (q (w 0x246280835f0856 0x13e40a38b1b14c9 0x21d410e8a070612 0x20ec5698c611d26) (w 0x183c43b847517a2 0x2442808d791416 0x380c43a40cd84ea 0x11ea07ec0cd0bfa))) (q (q (w 0xd9c2f08377142e 0x30420a3c5fd1322 0x1e5a0f9c4951552 0x1c82112c1f31812) (w 0xb7e38c871f1c52 0x13643a2832b1441 0x89401581f3100a 0x11d42f285ef05be)) (q (w 0x51c1b08a1d06d2 0x9e413a81050a02 0x2442fe8d671c06 0x12ba066c0fd019a) (w 0x3341ad8351069a 0x9e413a81050122 0x3f6311847a819b 0xd441a689b503be)))) (q (q (q (w 0x3f607e85e483e7 0x3f423685e10c59 0x14fc5e8821d05ba 0x9e413a810503e6) (w 0x62420783f6844b 0x87453b42df8c4a 0x11d42f282df170e 0x21dc569822508e2)) (q (w 0x9d408280cd03e6 0x2c1c0c540cd84f2 0x2ce443b810595a6 0x7ce2508023136a) (w 0x8960118cf50209 0x297444e8a430dc1 0x7cc2a38625044a 0x139c13c85e517d2))) (q (q (w 0x7ce06680230d72 0x21dc082c21d0209 0x33401181f306a2 0x8c007810483e7) (w 0x35e47018a1c820b 0x41443b835b069a 0x3360f980cd0bfa 0x416034832702e1)) (q (w 0x5e439681231595 0x30243c583af159e 0x7ce13a85fd0a02 0x22457b8acf0e0d) (w 0x35c2fe81f30e32 0x8c01582790122 0x33628080cd1ba6 0x7ce479812314d1)))))) (q (q (q (q (q (w 0x7cc4038a431001 0x378425e41f38a8e 0x23cc09181f30ffe 0xca4679864a83e7) (w 0x140420a81f2844b 0x17b423a853f0ab6 0x4320f9c5fd044a 0x183c0f9890f03de)) (q (w 0x3342f388f3044a 0x33604885fd0a02 0x92c104841107c1 0x2f440f480511592) (w 0x1465d98c9102b2 0x1bb43778ae90e09 0x92c55c8a3503e7 0x164453822f046a))) (q (q (w 0x16dc0d442df874e 0xf842c581791572 0x184038808b0822 0x1c0338bd105be) (w 0x1e8a030c53f0a8e 0x1ea2033c7ff11fe 0x19c09d84d714de 0x23144de89790112)) (q (w 0x26c4030801280cf 0xabc02888c51ba6 0xd9c23b85e70c4a 0x14fc2ad80911286) (w 0xd4421884750a8a 0x14042fe80cd0bda 0x144033802a80a3 0x11d42a281a3082a)))) (q (q (q (w 0x14628080cd0bda 0x21b42bd89491589 0xac1a08be50052 0x7f40ff80130046) (w 0xf4c1db81d903d6 0x189402889f102c6 0x2444a183670bce 0x11d42a2853f0ab6)) (q (w 0x3342f683510862 0x127c15740518a02 0x36fa030c03f1156 0x272415c848d0b1e) (w 0x187430d83fb162a 0x29ac402878b1002 0x1acc25f89c880cf 0x19c3eb87ff103e))) (q (q (w 0xdd46d086a682c7 0x1eac1d6861d07f6 0x1e943d487af0f02 0x15740b187a30e9a) (w 0xae62a385290706 0xa2419786850315 0x28745f785ad0c96 0x18cc22d82b906ce)) (q (w 0xd4420a84750a7e 0x18623b80610a02 0x30c403085a316e1 0x17b42f385ef00a2) (w 0x14606680910bfa 0x5c405682eb00f1 0x231c106820918d6 0x243c48b81f100a6))))) (q (q (q (q (w 0x2b40c6406193e2 0x1d9c03cc17100aa 0x17f4104820f18d6 0x84215cc03f0046) (w 0xae40b8805b0506 0x1d9c032802b0bfa 0x1a1408886ec8507 0x8f411d85710b96)) (q (w 0xc24102820d0676 0x18404181a30506 0x4c04880d719ce 0x8c0158351037e) (w 0x9ec01f85450376 0x14423a853f0862 0x18628085fd019a 0x33641548e5d028d))) (q (q (w 0x1d9a088c5a90b5a 0x7fc10288c71146 0x1804088864b0666 0x11e415841118bfa) (w 0x6fe2a085450c4a 0xa0e238853b0c5d 0xa0c07ec0fd0a7d 0x17940df82a9054a)) (q (w 0x6fc088860e837f 0x179402880cd0122 0x224283411180c2 0x7fc102822d0056) (w 0x16b466c864b0b06 0x2cdc1b3860111be 0x2442fe85011cc6 0x4445e480c11a06)))) (q (q (q (w 0x1842f28051019a 0xae61978c38837f 0x704144846f1259 0x1b3c1b385a70c96) (w 0x10d41e6833885bf 0xcbc496808f1c4e 0x192c23883090572 0xd8446f85ad143a)) (q (w 0xb7c0e08c49028e 0x17f42808601037e 0x2473185e50122 0x3140608d03001a) (w 0x33403081111792 0x3184349414780a2 0x24b419681bf80e2 0x28410842b98a02))) (q (q (w 0xbd2050c08f0452 0x5c4630812f1a62 0x28411781d90402 0x6fa050c5010bfa) (w 0x80c107822f02e2 0xb7412482b90142 0x2860e085fd0a02 0x4bc54788d50671)) (q (w 0x5fc3bf412f98c2 0x2ce4097806d02e2 0x7042fe85010142 0x7ac08640a1856a) (w 0x2842d5887e8423 0x70429d82830422 0xf82050c4710a02 0x2ea4047806b014a)))))))) (q (q (q (q (q (q (q (w 0x14041df85fd18fa 0x81443e816a80d7 0x1b41618171031a 0xac04a80430c9a) (w 0x1ae2fe806b0046 0x10c2bd88351589 0x8c01580950682 0x16e40ec81fd03fe)) (q (w 0x1ac4f8810d0422 0x2842a0855b0c4a 0x250c1b380fd06d2 0x30406281471416) (w 0x2f24004800d1a06 0x1842f281111cc6 0x1404066805104ba 0x2a8439040518122))) (q (q (w 0x1863c988010f56 0x7ac1cc406b93f2 0x2860fe8d1c812b 0x1eaa066c4d702d9) (w 0x256a07ec80110b2 0x28404a410d8862 0x22460640a180a2 0x8c280811180c2)) (q (w 0x7bc5ea83a70056 0x7e41d38110828f 0xac0a38bb10b12 0x28628080a10046) (w 0x4460fc81ef1761 0x7c410081590a95 0x35c01f85fd03fe 0x28472b81110046)))) (q (q (q (w 0x152a088c5010122 0x16144878053041a 0x35c0888bb10b12 0x2442fe85010046) (w 0x14e050803f1cae 0x2866998b7702f1 0x14c0f5886b1761 0x1c405040538a02)) (q (w 0x229474d86dc8223 0x10c413c85ec828f 0x14c2c188a882d7 0x219407e40538a02) (w 0x70601580830112 0x3f20f8c9891305 0x22418481f99ada 0x1941ca80790423))) (q (q (w 0x1961a6801306fe 0x1b403cc21102e1 0x1945d9837906ce 0x140402885fd0106) (w 0x395c04880d7007e 0x4a032c99b069a 0xac02b82310062 0x4bc23d834d00ca)) (q (w 0x1794505862705b2 0x395c02980910a02 0xac415a81f1007e 0x8c441e801280cb) (w 0xb640e0803f00ae 0xac415a8e570a02 0x7060f8806506a2 0x1044108c3a510ad))))) (q (q (q (q (w 0x23410080270453 0x8b466083bf0026 0x158c01180570462 0x11b423a81c105c6) (w 0x17f4280806506a2 0xfc02980510122 0x8a032c2b11cae 0x70617188e11982)) (q (w 0x11ea141c03f0319 0xd441a681df0c4e 0xb7c348818c85bf 0x24403281c105b2) (w 0x196158803f00a2 0x934011803f05a5 0xac19e80828383 0xb4c125818c85a7))) (q (q (w 0x562169c235007e 0x45c0b8405580aa 0x8cc03880550142 0x8140fe82d30046) (w 0xac415a8065040e 0x7c472b85010bfa 0x1541198c1c80cb 0x16e0b8815900b6)) (q (w 0x18a169c0690319 0xe7c42d8bc713d6 0x7fc2b2822d06b6 0xb4c02d8087040a) (w 0xfc28080510bfa 0x395c06b80db03e2 0x17b4153862f19ce 0x24423b8a0b08e6)))) (q (q (q (w 0x16e032810301fe 0x1d9c36f80711751 0x14c0f8805b00c7 0xaa423b85ec80b7) (w 0x21e01f818880cb 0x223c1d185e11c2d 0xb640938e8b0942 0x19402880910c1e)) (q (w 0x40e02d80230372 0x62c05481e918ed 0x4c152846d0242 0x40c0ef85e70bca) (w 0x36404380230372 0x19472b803f0122 0x92c700408780b6 0x1ff42a4880081b3))) (q (q (w 0x5b4403410389ae 0x36442e8de10206 0x92c5d28ab903e6 0x18ea06cc22f046a) (w 0x143419c81038c2e 0x1ee444083fd061e 0x19d440287a30dee 0x1ffc42c87a8824f)) (q (w 0xce42c5810282db 0xff41878bc10a1a 0x1e8c37b87b90ac6 0x5b433a8127100a) (w 0x364038808b121a 0xa9420a88b103d2 0x77c2f385e50026 0x395c280805300a2)))))) (q (q (q (q (q (w 0x16c01181b9007e 0x178472d847a81b3 0xb6474584a1111e 0x8c0dc80d90c1e) (w 0x16c03280510122 0x5c40f4815881b3 0x2282081c92d045e 0x1c4045889b10b2)) (q (w 0xb4c12581028117 0xfc0dc818d0116 0x56604481f8824f 0x2ecc141869100f1) (w 0xac0e280830016 0x17f428082d3024e 0x21c02d803f00a2 0x395c04880d901ae))) (q (q (w 0x834470815880f3 0x2ecc0b88309040a 0x49c01581c50106 0x35c03c803f05a6) (w 0x2442fe808701b2 0x16c72b850100a2 0x76453e802a80f3 0xc9c00988630372)) (q (w 0x712043c1a315a6 0x21c0a98ac11a2e 0x9d44c18d8506a2 0x140472b805b00f2) (w 0x28a43e3405b80a2 0xad419e87c10f72 0x2e4c23d85e10c5a 0x11b41d240798a02)))) (q (q (q (w 0xd9c03c8a0b0ac6 0x82417f841107c2 0x12a45038235040e 0x17f410e8c2b03ce) (w 0x92c1144087925a 0x35c206cc2070412 0x8441f9841102fe 0x3641cc82030402)) (q (w 0x60c6b8412794ee 0x8441f98411024e 0x3641cc82030402 0x36628085fd12ea) (w 0x17f406b81031a81 0xe7c1cc8201015a 0x2f2423680d90aca 0x21c1f1860f0012))) (q (q (w 0x140400383bf0066 0x14c0e1800b006a 0x71c014802f0122 0x125a093c05100b6) (w 0x33427087cd0ff6 0x1434221807b121a 0x2ae42858d75019b 0x8040568127020e)) (q (w 0xe0c308845b0732 0x11b406c8565073e 0xf8c30780091792 0x1c1df8033010e) (w 0xa401780350a02 0x16c0e181c70016 0x49e048805100a6 0x2ae40f980cd0a15))))) (q (q (q (q (w 0x1844280845b020e 0x24402d83e30c1e 0x5c46a040cd8706 0x81c12580cd01ae) (w 0x17f42b28127046a 0x3643128daf1766 0x183c0048bc908da 0x1c1df808707c6)) (q (w 0x2c0198029006a 0x24b4048850100a6 0x16c0e181c7005e 0x40c6b840cd80a2) (w 0x80400485fd01ae 0x93431a83f3174a 0x21c1f1860f019a 0xbc01a8007077e))) (q (q (w 0x71c00580330052 0x14428080530386 0x125a081c09100b6 0x14cc29883870a42) (w 0x110c6b481279072 0x5662a3850b0a1a 0xf041f98103020e 0x33412685d30c6a)) (q (w 0x11b430880d90c4a 0x21c1f18bc90c1e 0xa40178035077e 0x1c004800b0066) (w 0x116c0d181c3038e 0x140402980510122 0x18440ac400780b6 0x5b456d80fc8053)))) (q (q (q (w 0x2ea4038890d0a8e 0x140402980070046 0x1c9c56d871e8067 0x14c280803300c2) (w 0x222a019c54700b6 0x1e2c3d187b90532 0xd6486817b09ae 0x1c40448ba90055)) (q (w 0x95c1968340810f 0xf0401a8028819b 0x142c6308087019a 0x116c019856106ce) (w 0x398c003850100a2 0x16c1f1860f0c4a 0x10340bd40298122 0xd648684d70067))) (q (q (w 0xa408380870a16 0xa602d80070a02 0x11d4047800d1791 0x5fc20883a5063a) (w 0x340c02a40cd823a 0x40e02c83be81b3 0xf84208808d0115 0x14041b0806d021a)) (q (w 0x3341b3410d8bfa 0x12847318051021a 0x8c5d4810318fa 0x18942808053000e) (w 0x24402d83e30c1e 0x140415a82db025e 0x24402d83e30c1e 0x14c03140cd80a6))))))) (q (q (q (q (q (q (w 0x3541164063800e 0x35601182db0492 0x9c2035c50100d5 0x354731806b16da) (w 0x24402d83e30c1e 0x21c2808035000e 0x16c1f1860f01aa 0x23a01ac0070122)) (q (w 0x17b2035c009001a 0x7fc21881710182 0x1a4046822d0116 0x140406c85fd0496) (w 0x223c55c802880d3 0xf8c307824d019a 0x2ea4034818d00b6 0x2440318035000e))) (q (q (w 0xfcc7348ab8810f 0x5c408b888f0052 0x21c11681ff0402 0x2ea406c8069031a) (w 0x183c00385fd0a02 0x18c048805b07c6 0x30472a4063806a 0xd40c6406981ae)) (q (w 0x29da043c0630046 0x1841fd802913b2 0x18c01180870d22 0x398c1f1860f006a) (w 0xa602d80910a02 0xd60c681050311 0x2c34889f901d9 0x5c40a38c61030e)))) (q (q (q (w 0x8040f682e10056 0xc8458881d903ce 0x1442fe803512de 0x5ac02d850100a6) (w 0xd604880690052 0x1c40448c9d0055 0x21e64f880680c7 0xd4091806302f1)) (q (w 0x158a01ac029000e 0xf84424821100f2 0xc417f84110016 0x934047802d004e) (w 0x92410382050496 0xefc1cc8233046a 0x8c63e810103ce 0x17f40038029006a))) (q (q (w 0x140402980510122 0x21c606400780b6 0x142a014c82b004f 0x4ec62b40359aea) (w 0x8542d48b0e80a7 0x1442fe83e30c02 0x2834470405b800e 0x1442fe85a90382)) (q (w 0x283202dc05b000e 0x8ba031cbdd041a 0x8140ff87670222 0x316a03cc5010666) (w 0x1e8c3d487ab07f6 0x1a45d9854a819b 0x2441178023038a 0x83c101803f00a2))))) (q (q (q (q (w 0x17f403c864b0412 0x1b7a06bc501000e 0x83c048806902e2 0x1c2fe80790c96) (w 0x1a628080d900e2 0x24fc3dc824510e1 0x200440286f707f6 0xfc280817f10b2)) (q (w 0x1c406680690142 0x17f4003805b00c6 0x8c72c40698a02 0xfc034822f01ae) (w 0x1e432582090406 0x1a600385fd00c6 0x36c0328cc11839 0x1e4325820900d2))) (q (q (w 0x1872032c0070bfa 0x1c92034c61f107e 0x1a43cb88051542 0x2414030c55900c2) (w 0x180428080510bde 0x19402d800707c6 0x2be40578bc880d3 0x165c033841500f3)) (q (w 0x27e44e48525079e 0xd240b140678ba2 0x2f9c093406780ce 0xe1c6c983ef1036) (w 0x27242de83cf00ce 0x27e449f844307f6 0x2014306849680cf 0x18641c780918fc6)))) (q (q (q (w 0x5843c040cd8a46 0x19c22180cc81af 0x20a2066c9f9127e 0x3663c987c1057e) (w 0xf72076c0d7019a 0x20a40d4861d0aa2 0x20343ae87db0f82 0x4062ac88170f26)) (q (w 0x1e3c3de813b07b9 0x154c3fe87d30eb2 0xe3c04885231a02 0x110c2ac80670a46) (w 0x3b408089f9127e 0x18cc22d8069020e 0xf8c30080510bde 0x140402d800700ca))) (q (q (w 0x216428b884280d3 0x1f4c3ac878f0c1a 0x124424685230ffa 0x24630f861d1a02) (w 0x10fc1b684d500f1 0x29ac62c8c87082a 0x206c40888050276 0x1e62e883fb0122)) (q (w 0x39cc433818302a1 0x13b42ac80791002 0x219c0c0872080f3 0x1e4c4148e731212) (w 0x41c06640918f56 0x180403c80910c66 0xd02066c3e30bde 0x1432076c64b128e)))))) (q (q (q (q (q (w 0x4061fd89c90c32 0x12544fc806716a1 0x40443985b10c36 0x18cc1fd80ed0662) (w 0x1e404885fd056a 0x14042f7860108b6 0x3b41988e7a80cf 0x1ebc40283fb019a)) (q (w 0xad404885fd00ce 0x144034845b00f2 0x1941f185ef0c02 0x16e280800700b6) (w 0x399200ec4d90039 0x168c04940658b06 0x168450a40678a02 0x16c2fe806707ae))) (q (q (w 0x17f4031405b800e 0x299c3884067800e 0x8c48283390f06 0x1c7449c870c80d3) (w 0x299c47e879680f3 0x19242f7890500f2 0xb84194802b07ee 0x2ed4112825d04ea)) (q (w 0x8241cc40798046 0xca40f382750c96 0x16c0338079044a 0x1e2fe8051000e) (w 0x14628589b71ae9 0xeb42858a351ae9 0x92c55c805080b7 0xd4c2808c2b140e)))) (q (q (q (w 0x17f400385df0ee2 0x48c60c83030246 0x299c39340518606 0x271c47740678f32) (w 0xd0448280670a1a 0xe442e582e107e6 0x27e426b802880cf 0x301c6b78089081a)) (q (w 0x8c01580670a02 0x79c10181fd0d2a 0x9d412e805103de 0x17f400385df0ee2) (w 0xb74642887480a3 0x3802033c50118c2 0x8b401786bb160e 0x9e40338023125a))) (q (q (w 0x318410282f704ea 0x17f42ef87710a02 0x1c0288321064e 0x17242e28068805f) (w 0x1a5401783910b96 0xbdc184827504ba 0x144190820d040a 0x238443a402f800e)) (q (w 0x21542e5856480cf 0x18b43158499093a 0x25401182dd00ce 0x3184017851911d6) (w 0xc841938205041a 0x177c13a877100a2 0xbe00385fd0a02 0xdfc3078bff08f5))))) (q (q (q (q (w 0x10c41b083650bd2 0x17435d83bb19c6 0xc8419388eb1582 0x14040f7851905fe) (w 0xbc47985fd044a 0x26644964051800e 0x48c2ca81e705fe 0x11ea02ec02f11e6)) (q (w 0x19e31685dd13be 0x11f45c98a3d07c1 0x80401182dd00ce 0xbfc1bd81e70406) (w 0x2b4c1938389077e 0x23cc091835300ba 0x1a542fe802f0a02 0x17a202ec00700a2))) (q (q (w 0x3142033c62708da 0x54c215855f0306 0x17f453d85e90c52 0xefc1a9869511e6) (w 0x8041018501117a 0x22ec033832105fe 0x150c4228a7080d3 0x31845b6407988f6)) (q (w 0xdec1b3838907c2 0x180c312807906ee 0xe4403380690bba 0xefc101820103fa) (w 0xc8401188bd05fe 0xd4c02e821d1176 0xbc112850111e6 0x1c02886950bfa)))) (q (q (q (w 0x11ec22a860e80bb 0x8b4218853d0bd2 0xc9c102815319c6 0x14040f38d1705fe) (w 0x23cc2fe8225000e 0x23cc091805d1832 0x1c0288695005e 0xe241478c1880bb)) (q (w 0x23cc091805d173a 0x14434a802f0a02 0x36c1ea402f800e 0x14f4009843108f6) (w 0x61c51288a7088e 0x36bc03882e100ce 0xfc1a982b90d26 0x1c34a8249005e))) (q (q (w 0x8fa028c50118c2 0x17625080d505b6 0x36bc10681850895 0x1642033cc610492) (w 0xd4c45380130226 0x6f40338111000e 0x140401785390a7a 0x8c2033c0070d2a)) (q (w 0x126c54c40698222 0x19c034407988da 0x1e42808249005e 0x1c34a805100ba) (w 0x1bf469f86ec80a3 0x6cc51a405d986a 0x378426b8d75075a 0x39d438c406780ba))))))))) (q (q (q (q (q (q (q (q (w 0x604033878b0dee 0xbc28080510306 0x146404a4051807e 0x1c124805100d3) (w 0x60c0334051807e 0x60c699406780fe 0x367c6f0808900ba 0x1034603405d80ce)) (q (w 0xfc287805d00cf 0x21640a0878080bb 0x224033803f00ff 0x8c0158501007e) (w 0x6fa028c02f00a2 0x27ec23d40918a02 0x1a540488a250a7a 0x1c2f1824900d2))) (q (q (w 0xfc017827b018a 0x2462808c6100a2 0xbc048813f0055 0xac2c3805c8123) (w 0x83c036822f0776 0x1ac0c0833f0402 0xcb40c181710586 0x3406480c10122)) (q (w 0x17f4280805104f6 0x14601f802f000e 0xddc02ec11308f5 0xd041b382e1023e) (w 0x8242ee86050d2a 0x19245ee85a30b5a 0xfc028832f0c96 0x14600383530bfa)))) (q (q (q (w 0x1b619981111259 0x8bc29e8b5908f5 0x80c63e85dd1092 0x1b432586490b5a) (w 0xbc280802306a6 0x2ed42fe80070d2a 0x25440b6406d8bfa 0x2ae40f9807b01fa)) (q (w 0x201c02d88248123 0x92c55c809100b7 0x2012048c235049a 0xc3c40083910da6) (w 0x1e8c3dc86f71796 0x106c02d89c70f16 0x207c54a874080b7 0x172c744838107f6))) (q (q (w 0x3184048850b07e6 0x24434a805b02fe 0x14040bf80a080b7 0x2164750409380e2) (w 0x201415f888a818b 0x3363c587a30f72 0x464317890d018a 0x2b240508171022e)) (q (w 0x14e4038809300d6 0x80c1078c7d045e 0x1a541a985fd00b6 0x144011806d0122) (w 0x16e2808007005e 0xa431f84d70199 0x18a42ee805c8127 0x17600384a1111e))))) (q (q (q (q (w 0x5b407e8e8f1101 0x172402e80930052 0x8b403885390a7a 0xc240ff820d125a) (w 0x1a54036809100b6 0xbc003850f0a02 0x3f202dc02300a2 0x1ec0f9405d981a)) (q (w 0x99432583a700ba 0x8d41258209040a 0x8c02d806910d2 0xbc00385fd0a02) (w 0x1440c6405b80a2 0x288c23d405d80b6 0x3f421880bf00db 0x30c03640938a02))) (q (q (w 0x173407e809302e2 0x8342fe80a1014a 0x31f429e8539041e 0x80c117808b0862) (w 0x1a434a8447005e 0x140402e80070496 0x172c0528ba280db 0x24e12586950b92)) (q (w 0x9c0b68e8f0065 0x143c036809301fa 0x92c034805b005e 0x9e280800700ba) (w 0x1c62019c30f1789 0x1e42036c71f1c3e 0x1b4019878b1c3e 0x3a3c3d44033861e)))) (q (q (q (w 0x2a84388406d8f46 0x1b401987830f72 0x201c4d688248067 0x2004029881e8127) (w 0x25d404980330f56 0x8c4117853903b2 0x144287802700e2 0x1a434a802f00b6)) (q (w 0x1c280805d0496 0x22403f8066804f 0xbc28080270056 0x854030402780b6) (w 0x192c32282050bde 0x18c28086950b46 0x1df43e040338bfa 0x2d8449f85470bde))) (q (q (w 0x14e24a86210c3e 0x1ebc4028aa10f2d 0xb9c2bc405380a6 0xeb448c813b07ba) (w 0x1c24389870f0e4a 0x1c6c38887190e1a 0xcc28c80530e3e 0x1c03189050a1e)) (q (w 0xbc028805b004e 0x3072013c5010bfa 0x168c10486951ab6 0x192c19983d48067) (w 0xabc06d85010066 0x18c17189910bbe 0x8d435b40338bfa 0x1c3c393885915d2)))))) (q (q (q (q (q (w 0x1c12029c7110e32 0x22403d802b0496 0x6cc1fd89a080b7 0x2ba402d83ed07e6) (w 0x28dc0f9405b846a 0x16c041802b0496 0x15ac11a8265074e 0x1eac35586ec80b7)) (q (w 0x142c4fc83f307fa 0x1adc15986f680bb 0x1860bc89b70112 0x19fc345826f03c9) (w 0x38432786591662 0x15ac11a86b702f6 0xc3c5998133026e 0x1e8c3dc806115d2))) (q (q (w 0x1d543e687fb100e 0x216402d86b680c3 0x1ec426b805c80b7 0x14c030805b80b6) (w 0x140401982930ba2 0x4b440240538d2a 0xaa02ec30f1566 0x8d403880891192)) (q (w 0x1747388ae910b2 0x6ec048833480bb 0x20c3dc802b0276 0x1d40d2405d80ba) (w 0x18628081bb0122 0x19e34884991521 0xac33580c70ae2 0x135c42e87b900c2)))) (q (q (q (w 0x1bb202ec50100ba 0x1b474f87ab00ce 0x1743d187a90f5e 0x146428783530a02) (w 0xe44038802880bb 0x35f40dd80910462 0x1743f388310056 0x356a014c5190a02)) (q (w 0x22e45a7405d8122 0x1863f38083061e 0x18443d185bf13ad 0x17401587e700c2) (w 0x1464014861105c6 0xa601980530a02 0x11ec08d81710a0d 0x4c10081ff06f6))) (q (q (w 0x19140488057045a 0x178c13b807100aa 0x22ac5e68ba90bbe 0x140428c8d7d0376) (w 0x3fc01183530bfa 0x1e41b18e168067 0x9dc2f48e8b0c1e 0xa401980ff0862)) (q (w 0x1c0178051004e 0x15607f885280a7 0x11ec1b48ab907dd 0x169442480550bc6) (w 0x14c35d808b1106 0x8b411781b900e2 0x7ac43480ff06a6 0xa401180330d2a))))) (q (q (q (q (w 0x14040038051004e 0x14e1878a9b005e 0x1e8a02ac05b0f71 0x1a5402a805300b6) (w 0x14401485010066 0x14e0038027005e 0x201a02ac24b1b55 0xcc34a805300b6)) (q (w 0xbc02880270052 0x4a029c501000e 0x317410288831886 0x17740aa864b055e) (w 0x264437485a30bbe 0x3fc019869500a6 0x14401380290046 0xd4c2fe8501005e))) (q (q (w 0x2c943cd4007800e 0x8c2013c7b90dde 0xc643d84029838e 0x35d2017c8d50e5e) (w 0x29d40ea403382fe 0x14e165833c80a3 0x1aa435081a10ee6 0x974455405b892e)) (q (w 0x1744287851d0bb6 0x186079878e80bb 0x62033cb991671 0x1f02012c025007e) (w 0x23ac632406987f6 0x151c340406d8b46 0xf141a38b7480f3 0x182045c3eb00ff)))) (q (q (q (w 0x246233846506de 0x142428683f91b21 0x74459686568127 0x1cca052c33b0672) (w 0x2fe17882ef009a 0x2dda062c38b02bd 0x2240db40c79a62 0x122c4d340cd80e2)) (q (w 0x1c6415e87b881ab 0x3f611e85ba81db 0x1f12080c2d91b29 0x1f14186803f155e) (w 0x1d143d78129007e 0x140400e88048207 0x40c3cb89e1004a 0x4a440887610fc6))) (q (q (w 0x388a00ec7450f5e 0x40e285850d0906 0x7d41a9834f0b11 0xf0c1e58572820b) (w 0xe441ed899c821b 0x44e27a825e8223 0x45e3d485110f4d 0x217a08cc3990045)) (q (w 0x2a3404b411b83ba 0x47e6c28782823b 0x1804168412792fa 0x2e846458366825b) (w 0x4fe04f888c825f 0x5063ef86610e01 0x1c8a0a3c23b0cc1 0x11920a8c7f51302))))))) (q (q (q (q (q (q (w 0x135c06f4153890a 0x5660048b8882ab 0xcf419c823517e1 0x6e40f3844c82bf) (w 0x58e24285b482c3 0x1efa0b5c0fb02b1 0xbd20b6c6fd048a 0x28b41f7418b83b2)) (q (w 0x1d6a0c6c071044e 0x6860c88195135a 0x33da0d4cb330ca1 0x1fd439181810a02) (w 0x1e5460380f301c6 0x1dea0dbc77b007e 0x6fe39180e3180e 0x6dc0c2803f0f2a))) (q (q (w 0xe341fa8050836f 0x188428682910892 0xce46a7833d0c3e 0x1f0c16787df0ebe) (w 0x1fd2028c723092a 0x1c8c3bd850111f6 0xb1c2be805a8383 0x1f7c3af823d10ca)) (q (w 0x6dc3e1877b101e 0x16e24a8493091e 0x70e4eb854f0971 0x7162d48d450b9d) (w 0x1a1428586070a99 0x70c41781c507e6 0xce411a82370612 0x1f7c3af82b5067a)))) (q (q (q (w 0x1f0c3bd87e1101e 0x124c6d141c3836e 0x29bc643848f194e 0x253c26888210a12) (w 0x16a428e8b7f0c96 0x20b40e1880f017a 0x6dc30685af00a2 0x70440181bf0f2a)) (q (w 0x8d441783090e46 0x143426989aa80a3 0x2d2c32e84b90a12 0x8dc0288339058e) (w 0x183440787df0ebe 0x200c3e187230ef6 0x1a82028c1b70382 0x142428684d307f2))) (q (q (w 0x14205ec60d0972 0xb1c19e83390a9e 0x203c05e875f0cba 0x1c8c0e088030fbe) (w 0x14a028c1b70f86 0x329c02d4053846e 0x14c0288827127e 0x6dc3e187230ef6)) (q (w 0x203c3af814080a3 0x6dc3e187010476 0x1302028c0510ef6 0x16e09a8177016e) (w 0xce2028c02300a1 0x13944fb8b65018a 0x1d7c19b85b2816f 0x38c6f740c5901e))))) (q (q (q (q (w 0x14405c822e8283 0x20bc3a181290626 0x26dc61340b98f5a 0x4a411a805115d2) (w 0x1eb43a1882f0172 0x2e63d687430956 0xbca0abc58b02ad 0x2b0c39141b7861e)) (q (w 0x2e401f87950302 0x1f0a05cc63305ca 0x27a05cc0b9036e 0x26dc380409f989e) (w 0x6aa0dbc05104a6 0xad412e80db052e 0x6fe3f08de88357 0x14040a889b708a5))) (q (q (w 0x166c41082211006 0xb9446c81bf0b16 0x20bc1798309036e 0x50439141518172) (w 0x54463987c28283 0x5da0a8c0b9105e 0x1f0c17a833d0356 0x14412482350357)) (q (w 0xad416d8140836f 0x5060db83090682 0x90c07780810615 0x1f0c200817702f2) (w 0x203c3ef875f0282 0x1a1a0a0c151104e 0x5dc0d580dd0486 0x1f0c0a88827101e)))) (q (q (q (w 0x146c3918795007e 0x97414281410f2a 0x10120a0c2f505e6 0xbcc14280c507f6) (w 0xbd4413882d19be 0x1f0c05c81510282 0x5061c78a12818b 0x5d620f80eb02e9)) (q (w 0x8c401f81bb0189 0x5e44f080710f2a 0x3163d681b700a2 0x196c32581410d41) (w 0x110c00d808109a2 0xc2450d88590a16 0x200c1fd893f016a 0x14040bb82f505e6))) (q (q (w 0x20bc41380c50fea 0x1d7c3d680b902a2 0x7640f3880f0fbe 0x12a4380401b80a2) (w 0x1440bc89b700e2 0x33412587008173 0x14044018859136e 0x2e43d6801b00a2)) (q (w 0x25ec29580968173 0x27e40bb80eb08c2 0x1f7c3af83fb127e 0x1c472040c5901e) (w 0x5060288179136e 0x1fd40a080c5104d 0x11a200dc01b0172 0x2e6286817b07ce)))))) (q (q (q (q (q (w 0x13445b040c581ca 0x1d0c19387ac8283 0x209a0a8c12b0276 0xfcc1fd85470b9a) (w 0x20641b78ad90a66 0x1fd407987950376 0x5ec0a888030a02 0x7fc038822d0346)) (q (w 0x6c028892d040a 0x24fc1fd8c0082a3 0x120c6c880a48357 0x8ac4178093061e) (w 0x6043e181ab104e 0x3c454687230a5a 0x1f7c3af817301ca 0x4a43a18137101e))) (q (q (w 0x4ec40185010fea 0x5440288c2b0f5a 0x15e2052c01b0fc2 0xc7c1b783e90a2a) (w 0x76459586c10d6a 0x1adc06680851042 0x1f7c3af80a502f6 0x200c28087f50266)) (q (w 0x14461587ad0276 0x29600d87e102a2 0x1eb457481a7105d 0x209c3e183030e02) (w 0x93412481fd0496 0x48c0a880a5046a 0x1bd200dc0510036 0x12e2028caad0ab6)))) (q (q (q (w 0xa4442740a58c82 0x188430e838b091a 0x27c03941518672 0x69e2e08398813f) (w 0x34920c6c5470319 0x6342de41ab89a2 0x92c377823507fe 0x9340fe87c111a6)) (q (w 0x33940c6c03f0ed2 0x6de01f87690376 0xfc1168c69135d 0x140461941bf8376) (w 0x1efc0dd8c3b07e2 0x1da44b08369036e 0x147c5f28071007e 0x1da40dd8ba9036e))) (q (q (w 0x3dc17141c1807e 0x15a0e1c03f0026 0xb40e2c08f049a 0x12041d586a0805b) (w 0x18842bc8b2b0912 0x5400387b705ea 0x6fc0ec89af0a1e 0x1e6c12e824d045a)) (q (w 0x151c016896b1156 0x1efc3dd87b30e9e 0x1da40dd81c1036e 0xb615a803f0f8a) (w 0xb446880310389 0xb601f87690376 0xdf20dfc24d1ab5 0xb4556824d131a))))) (q (q (q (q (w 0xfc3b481bb037e 0x373432387c6805b 0x143c66085df03fe 0x227c6368c691156) (w 0x6ec116805703b2 0x7040db87bf0ed2 0x247a0e2c03f0f82 0x71e37787c10a8e)) (q (w 0x71c468836905ad 0xb43e08769046a 0x1ac0e2803f0dde 0x12ec469402d805a) (w 0xfc3b481bb005a 0x1f1a016c03f1262 0xe4463287c11b9a 0x1efc0e1820303fe))) (q (q (w 0x22ac0db81d91ab6 0x9dc0378c3b0a1e 0x8b402b81c1113e 0x63422381bb0f6a) (w 0xb601f8769005a 0x39e2037c1310e61 0x135445b418d861e 0x1ec37541b789a6)) (q (w 0x32c2f089448383 0x1e1c5048be08197 0xfc00c821d007e 0xfc39541c5864a) (w 0x80c61682db038a 0xc9462081fd0682 0x180465d41c7807e 0xc9401f888903fa)))) (q (q (q (w 0x2f741048cba83cb 0x7b6192803f156a 0xfc15a84130031 0x17bc0d5894483df) (w 0x6ae01f801903de 0x6ac3cb89630e05 0xfc015801905b6 0x2620d5c185038a)) (q (w 0x7f44b78123007e 0x640c281ab1906 0x7b204cc1c5007e 0x25bc641825519d2) (w 0x6ae0e3809903ca 0x2b0420b80431bed 0x83c268833f0eda 0x2f740b3818718ca))) (q (q (w 0xbfc0d5896f05c2 0xc940e3809903ca 0x27ec3144043807e 0x134402184eb07be) (w 0x1804220869503be 0xb845ee80cb17d2 0x79417f81ab12de 0xfc19281c70132)) (q (w 0xd141a38d5c8087 0x32e2f6801a8133 0x6a0b3c5d11859 0x1c00d41ab9122) (w 0x71e0948744838b 0xdcc34d868918b1 0x15e40f18c250cfa 0x279c00d41e3875a)))))))) (q (q (q (q (q (w 0x1f0429b833a83cb 0x13646da41ed8f56 0x3c40758bd283df 0x14240bb83f5012e) (w 0x1eec3d9874f0a16 0x49c0428d0483e3 0x142c28483f5012e 0x7c409181290f36)) (q (w 0x49e3dd87b30e9e 0x5cc682836b1c45 0x30f41c941f1810a 0x196c01686b5012e) (w 0x5dc4f080eb0f06 0x224040808503e2 0x1edc3dd87b30e9e 0x1e6a0f9c4e309be))) (q (q (w 0x5744be8123023e 0x1edc2e881f302f2 0x1edc39881ef024e 0x1c44be411f800e) (w 0x4b401182dc824f 0x191c10485ad1856 0x10c1a983290ee2 0xf1c31c4007800e)) (q (w 0x196c3568a870a56 0xfac1f7804b010a 0x4b609a81748097 0x74413382b7017d) (w 0x5d61268ce4817f 0x6a0f7c5d10501 0x17a400d41f38bca 0x8462f5801a83f3)))) (q (q (q (w 0x182a112c5190035 0x21dc00d42278ba2 0x8fe2e8851e8453 0x6a121c5df0035) (w 0x177400d42458bc6 0x9562e8827e8493 0x6a12fc5d10871 0x181400d426f8c02)) (q (w 0x9e6216801a84e3 0x6a13fc4330035 0x174413e427584ea 0xa06301801a84fb) (w 0x147213bc2770035 0x174449242838ba2 0xa3e423801a850b 0x6a14bca410035))) (q (q (w 0x17445a142a5885e 0xaa62e88608854f 0x33c2159c4ad0035 0x218c00d42b98ba2) (w 0xb4e632801a85a3 0x6a16bcd790035 0x273400d42df9792 0xb9e5fe801a85c3)) (q (w 0x6a175c5d11511 0x174451742f993e2 0xc0e4c7801a85ff 0x6a189c5d118e5) (w 0x174471f431d8d46 0xde01b801a8647 0x6a192ce630035 0x77c00d432b97d2))))) (q (q (q (q (w 0xcb6466801a83bf 0x6a16ac2d50035 0x1744227407780ee 0xcd62e886308663) (w 0x6a19fc6130035 0x265c00d43419b0a 0x18e031801a86bf 0x6a036c06d0035)) (q (w 0x4bc00d41138226 0x5662e88158825f 0x6a0b5c5d102d5 0x1c00d411f823e) (w 0x6e29b87aa800f 0x18f21b5ccdd1185 0x14442ba436d8bde 0xde669e857486ef))) (q (q (w 0xcd2110c2210f21 0x1eaa19ac78304ce 0x222c3cc437b927e 0x2d44285437d8f02) (w 0xe0469882f08703 0x380c184828907e6 0x38ba1c0c64b094a 0x1c0c04b833b0482)) (q (w 0x20443b087450f8a 0xe2628484850fc6 0xe361b38b090782 0x934210816917c1) (w 0xd741928bd109f6 0xe320b4c00b069a 0x95c1268b870aba 0x37a400c823504b2)))) (q (w 0x13441388169006e 0x9bc12e83810c86 0x51c3e241698196 0x1f8c40887610e06) (w 0x95c126802b1a4a 0x2cba0a3c4d104b2 0xa4c00c81470b52 0xa3c1c5115a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(3,76473745668177118855872626),(11,2028458857761755621914343507148810),(12,14362787926),(13,8855301948774091194429),(14,136351925371000),(16,30225580753343826241011726),(17,1425561),(18,14362820694),(19,981890284366463040),(20,8486322025807343632518),(21,1425454),(22,127005874454574),(23,1135009371148263485),(25,9298140884190311981072),(26,1135026962529124368),(27,121510666362994),(29,1121528811051483319),(30,50583642497083),(31,1581239),(33,139102583791803),(34,1117024663345430617),(36,2028404384167974967734208441761807),(37,2535588434585428005264581382651922),(40,1121528813870399702),(41,35737282355225),(42,129204361502859),(43,96768768655499),(45,6107512851),(46,8375646064413279936594),(47,9298280512273448853643),(48,1035927976699158551),(49,139104932823154),(50,1139543212648317146),(51,9187523495984113393817),(52,131954280898624),(53,9866182799),(54,1139547610694631538),(55,7084252335878412132379),(57,1139543212648169648),(58,101713214709819),(59,134155587002482),(60,128104312660038),(63,2150183034105780239313138690359366),(65,12281446447),(67,1135035763588563019),(69,262473514905490751869279600710),(72,1035927975759634514),(73,1837537374155505730),(74,1058472368484516015),(75,15052993573043837698114),(76,548911),(79,1139543212648005808),(80,119859250954254),(82,2028461336664185536115473922473990),(83,76473450484228299546919088),(85,1134990677303025711),(88,563009333223759931),(91,2535548808413990249662267819008026),(92,5906292758),(94,1837523629655998489),(95,19109802622433807865576990167013924910),(98,5906292761),(99,119859250954267),(101,124258908258418),(102,11812552719),(103,6567734527056520831059),(106,8892267458776789426201),(107,9150449853955188408377),(108,9150666030035837517881),(111,563016481593196636),(115,544983387359035417),(118,8043645190834743615543),(124,292766415130648598),(126,508966136890007599),(128,1121523313090437255),(129,15052993571943856226333),(130,129205704024239),(134,58830449418317),(135,7301964597684779710421877654093894),(136,1121528813870227632),(137,1139527816330846322),(138,7158165463548002771082),(139,8634112156672665083962),(140,1035927981665894553),(141,3948067134974747607087),(142,247614909666638259162269728778),(143,105563586183232),(147,9597280311),(150,6107619347),(151,8671010165468115255410),(158,1121523314298642585),(159,9335137998015416565948),(160,9334597487985141751864),(161,1080966727188471920),(163,626472622171544585562984693815),(164,986394981559394438),(168,20106683054458123760519796038631227426),(169,66526292623430),(170,563016481593196635),(171,1085481871150817389),(172,6863013050369096867955),(174,3959660558),(175,1062942979943571512),(176,1085470326815842439),(177,544997683157803064),(178,307039355139028688265290203164),(179,1139547061005811827),(180,344406467820005730075943046439541721153591),(181,6863013050369298194547),(182,8633940996796946661425),(183,7158178969948300779576),(186,132506923163814),(190,2434166482140530021328044186452002),(197,94012204007450),(198,9187451394952520015931),(205,18943527403751223005433429638244778050),(208,15704219683),(210,7158165463547868733606),(211,72846525437937515333279914),(212,2028404388097574177292112233701382),(213,1139547609016713330),(215,139102919286923),(217,138548129792081),(218,10847144907794660253702),(219,14315123812294747291714),(223,1085494516138827951),(224,100065222246415),(225,74960558986074154649862278),(226,1761394),(227,1116978477548396571),(230,132506654998729),(231,8389533725),(234,33853797224871843798065186),(237,9335174030110097948859),(239,16376160370),(241,1193230081073897613502191509277570225695506442),(242,842266599142613106),(246,8855301948774091194416),(247,102266595065971),(248,247616118592412820202649247759),(249,134155586912370),(252,134154512908402),(264,1099002567986659442),(266,1139547061341700272),(268,1085464275340427320),(269,129758144315567),(270,106665581437103),(271,6107389999),(272,8633895941007986835498),(274,129208120270962),(275,136355885252723),(276,7158178972145177116786),(277,1139543209896444061),(284,1035930730847666351),(287,15705333875),(288,35737819226129),(289,134705409581170),(290,124808731189362),(292,134705409843314),(298,100067571810419),(301,517946396431958042),(303,981901281160478835),(306,15772238001),(310,66527366406166),(311,139104933027954),(314,102816619585650),(315,100617327632498),(316,120410819158130),(318,102266796662899),(319,120410684416114),(320,136905641074802),(321,15436898419),(322,136355885293683),(323,112434676557185976996888658),(324,139104395854013),(325,720913),(326,1121528814138876080),(327,1058473471284658290),(331,1139540462795399282),(338,1099007516862759026),(339,6899902034917157068915),(340,1117027413601517683),(345,846779544618819698),(348,1139547061341356147),(352,91812375379982),(353,8117436688325892325524),(360,846779546565165170),(361,1139547610761625714),(362,75264524642091273383190642),(363,138555109695602),(367,8338874179505261527154),(368,76473745632143924662911090),(371,9335174026812368273522),(373,846779546498056307),(374,517972787932577842),(380,129208120066162),(383,9298280541413661147251),(385,1099007517198532722),(386,846779546229489707),(387,15704358979),(389,16616688747295328213806331075152134150),(392,14351864157160289263626),(393,139104395731059),(394,7301964596777753263759890567290920),(395,873801143791657016),(397,6107619353),(398,9335174029561080250482),(399,102158438020456770957393938),(401,70730646814484068185931814),(402,107214867447922),(405,1139547610090717298),(406,1139547610493419634),(408,9187460449436949430387),(410,579425458704555253046377447483),(415,6899906522572792053874),(416,102816619380850),(428,14794739153262386675778),(431,1121520566325100658),(437,9187564043224099520687),(438,134698563764284),(442,12027736550504988753992),(443,517973337956999210),(444,69521277926230652867002410),(445,131953878302778),(446,9297996782740225589302),(447,126457260597382),(452,5030512997834119892807245321658416),(456,1121528814205984944),(457,102158438020457321854566470),(459,7416487435122425118868),(460,1035927981665935530),(462,12416589889),(468,139104597450940),(473,1040455773099319471),(477,119860459298954),(478,128656552321162),(490,119859250954262),(512,30225580753349874091950114),(513,1085493966584332463),(515,136904701403248),(518,981884784526180375),(521,66528238821432),(524,2332724718724998253256490438705158),(530,12470404365078758055954),(531,102816149790862),(532,12470512453668838203410),(539,1080981568514367569),(546,8634058116778422927424),(547,1040428282691068039),(558,59817693976803354810692666100921557064),(587,2434136767347830231678982132613144),(594,139104395952285),(596,102816082436238),(604,15052993573043099418649),(611,684626314170916880),(612,2028461339989100619057313886584838),(627,129207784399023),(628,2515266406971510306941989988876316),(635,8523269560994420498492),(638,1121499123901980838),(639,1080990361923018823),(649,194620672491619),(650,194621209362531),(661,6241755206),(662,14351864159359312551942),(682,1269774),(683,13282196222757367775272),(692,1080992559536848910),(694,136349106503772),(695,1062978719843836079),(702,7583932464),(703,139104395731101),(710,563012083009413149),(713,9335174029561080512725),(716,20605305834445075151186452002658992134),(763,70727916354087589706612764),(764,130303940485159),(765,19940793260981850140194676532354359330),(767,1085497268072161446),(774,745549),(794,9187564032779745771696),(801,136355885326525),(807,14351864145614343323654),(809,14499438098204019736582),(810,1040455772226838663),(811,1747451634491129890),(812,14942159955973048975366),(813,15089733908562725388294),(814,1842027226665910306),(819,1135043456009371735),(820,1085495067505189009),(822,1805998429646946338),(823,14499591248083033849922),(824,20771215873191845066701642312620032006),(825,846779546028261515),(827,1040432681274720409),(829,11677655065),(834,1085484072456175761),(838,120409073991837),(839,1135043460170186896),(840,1121528812595069073),(842,15705358563),(843,139104060145744),(844,3187015),(846,3219821),(847,891353100192596835057327996998),(848,15052993570294320398402),(852,14942313105852063088706),(853,132506923434129),(855,3187027),(857,50583642456123),(859,15772024847),(861,124804368777350),(862,80273610948643),(870,80273610948675),(872,284756435575738605669514952710),(873,66524816048183),(874,80273610948709),(878,1035908187906162790),(884,139103993299101),(890,1044962122311319761),(901,9335174018564219273410),(932,76473745632143924931395778),(936,702641815480746012),(946,15089828501748160110606),(950,121510666248348),(951,986391134678147211),(953,123616834470152191827386402),(954,96218407903247),(955,297140974714950986839901093940),(956,139103993290929),(964,56631627628582),(976,963872582959571002),(1049,981886983817371675),(1051,7583907910),(1057,6107389974),(1061,9150404801458388541468),(1062,58639839069356077190865030),(1064,15839617219),(1068,6107389966),(1072,828762948495417479),(1075,1080983767806247005),(1076,132506923516079),(1079,8120885328),(1080,4464621021529241034800),(1085,8121000024),(1090,132506923163787),(1091,3691192334),(1092,16980541611),(1093,68723839295544),(1095,1121523864993988761),(1098,1121530463808848073),(1099,963850593868234838),(1100,707150362641645626),(1101,981864992377716826),(1102,1134987379708313724),(1103,864771402066083904),(1104,837749804301860922),(1105,1040432131049119914),(1109,1040432131183337622),(1110,1139532216458084546),(1111,1117010367546597430),(1112,1121530462063755417),(1113,1121496924475826326),(1114,8855491099955487432747),(1115,14315123807345938333762),(1119,1058448728581857446),(1125,9298280537558256320614),(1129,1040432130981970062),(1134,15503745190),(1136,1117025214578606256),(1137,1035930179346415643),(1138,842274297670213779),(1139,132505715417264),(1140,981890832175677456),(1142,35737886384145),(1144,64684099083895969310842941),(1145,12550815898),(1148,1134990677303287855),(1149,5838856217),(1153,12684107832),(1155,563016481593065532),(1157,463924642386993199),(1159,129207784136843),(1162,1085497266260017296),(1164,66524816007216),(1165,1139543212648317098),(1166,139102985822269),(1168,1116999922856960055),(1169,517967838720778295),(1173,138548934844502),(1174,12685009038),(1175,517946946456313882),(1177,517972787932512298),(1178,139102986403949),(1179,1085497268072218825),(1181,1035911484024758359),(1183,925784),(1184,9187577545770603921478),(1185,1121523315976626377),(1190,58639802162356030840946826),(1193,7084252354570109820987),(1194,5838921775),(1195,9150670557827942711496),(1196,6752183927553227538483),(1199,8634112159971199967296),(1200,1040455772025577647),(1202,1080969468651814976),(1203,684627416971264024),(1208,117660294799507),(1209,132506923163790),(1210,132506721837198),(1213,123615616849935886723506194),(1214,5838921742),(1216,5838684185),(1218,562985691509047322),(1219,563016481593032760),(1221,247615514018863101733507317766),(1224,16980541660),(1226,614090803520885369427733446712),(1230,1121528813870252208),(1233,8855274888140710928435),(1234,132502963167313),(1236,58830046847005),(1238,58830449500202),(1243,213009),(1244,3959660566),(1245,136905372786883),(1246,385050),(1248,9150449830856921317392),(1249,8855256889684583260214),(1251,8389353552),(1252,7584186472),(1255,1085497268139327633),(1257,1121530463808970968),(1258,180241),(1259,8389353560),(1261,48384350666807),(1262,129204361502862),(1264,5838921754),(1265,15839289450),(1266,8120926233),(1268,1139543212648169617),(1271,1810520),(1273,1085481871956377754),(1274,56630755123222),(1275,8389328925),(1276,925788),(1277,1777756),(1281,116010826260627),(1283,1085474175442182319),(1295,47832514355250),(1299,129207784415407),(1300,8389533787),(1301,1810545),(1304,1135024764043100249),(1305,76473745668182069678317762),(1309,132506990543019),(1310,1712216),(1313,68727060914280),(1314,517970588104065111),(1315,1810512),(1316,62129319895114),(1317,102158511920029105136517204),(1318,1121528814205984976),(1323,1085496717980950733),(1325,116560246309013),(1326,1053922586415644778),(1328,409875400350056518),(1334,35738087784477),(1335,58830046847058),(1343,517946946456313885),(1344,56630755123282),(1350,15089828501748159987722),(1353,2028456387322249135360833805762570),(1358,11878801464),(1361,12507189738243388162054),(1366,136905372786896),(1367,824194469963718682),(1368,1085495067504287804),(1371,5838921745),(1372,16107307089),(1375,5839126553),(1380,7158129430352400441490),(1382,981890282352779328),(1383,6107144206),(1385,12550643851),(1388,56630687957006),(1390,132506721845329),(1392,6973711533054328791094),(1395,1810641),(1397,58639839069354977142194310),(1398,14462706768234112671750),(1399,8744747586220979339412),(1400,9597173830),(1401,110016824881923523581935690),(1402,139104060407965),(1407,2332739578841431260239334627360802),(1408,108807788399861599707005000),(1411,102816082436235),(1412,1139532215182966941),(1413,136355548954712),(1417,753741),(1423,110016861793428818826592332),(1424,15089733908562725429258),(1425,124802355322930),(1429,15089733922307694616582),(1430,68725651284021),(1431,132506990485680),(1433,35738087759897),(1434,48384350699527),(1442,1139543212648243401),(1443,2535548816574497813508442351271970),(1446,5839020054),(1451,103366643802259),(1452,1237135),(1455,9335137998015349522633),(1458,8389263389),(1459,13282196222757367775281),(1460,12415672380),(1461,995415927595483293),(1462,1712220),(1465,842273746773524627),(1466,2150183033198864495656684560629826),(1473,563009333223710749),(1478,130304745889946),(1479,63227757641747),(1480,15906332826),(1484,1121515617918664857),(1485,563013182588420181),(1490,132502896590990),(1492,11745411214),(1493,5838675982),(1495,8670987648019666911370),(1503,522480785270726711),(1504,1117025214578606255),(1505,114912589840528),(1507,873796744135131270),(1509,563012080190840849),(1510,1040432681274695830),(1512,8523413684433464967302),(1514,15772434634),(1517,1080981568514555993),(1523,3288653839),(1525,282270278373146871828672757766),(1527,16980222109),(1529,8634058074443668545626),(1530,563013732679901244),(1538,963872585039945786),(1539,385046),(1540,3691372569),(1541,463901001410535438),(1543,1135039057962598488),(1544,131953609867318),(1545,131956831207512),(1546,1080966175620202523),(1549,118477903405421912725274630),(1550,1425430),(1552,56630687907854),(1557,873801694353686703),(1559,824256600088977543),(1562,753681),(1565,1040455773099180166),(1566,1035945574924869696),(1570,1139547061341700271),(1572,139103993348271),(1573,102816082509966),(1574,963856092365529116),(1578,12550758422),(1580,58829979648070),(1582,968374537145409671),(1584,138553096110173),(1587,8670987648018593210506),(1591,139102986404011),(1592,100065222524982),(1594,132506923581615),(1596,517964540790104090),(1597,14295900304),(1598,15906234534),(1599,5839126545),(1603,58830046847002),(1606,75264155684704996470218931),(1609,307039356319764441215623823388),(1610,517972787932479526),(1611,136353804386393),(1612,117657945710681),(1614,102816082608270),(1617,247725470584586255),(1618,1053925882802675799),(1622,102814673125422),(1626,981868841137815580),(1628,517972787999858726),(1631,85771571306524),(1633,75264635363083714307678358),(1634,57181517570086),(1635,96768767614991),(1636,139104395854000),(1638,56630687440910),(1639,1135033558256771143),(1644,1117024664487215270),(1646,136905372786877),(1654,968375087236792473),(1661,1810449),(1662,9150404784419448447030),(1663,14361845782),(1664,544999334170386488),(1667,123615100178949695544115210),(1669,1085463728873414798),(1681,66195846802871445708161179),(1682,8120926295),(1685,517946396499173398),(1687,468430991934283823),(1688,119857236893723),(1690,9187564043226314096814),(1693,8486484144393913065499),(1697,1139544861982597307),(1699,139104932995265),(1700,9187582063123052830896),(1701,117659959230487),(1708,7158178974346951868550),(1709,1040432681274704047),(1710,4966629423),(1711,1135024762164027481),(1712,47832514355238),(1713,76473450376141908490027165),(1722,1135026962529230864),(1726,130307631538351),(1728,14942425704639981224002),(1732,94015492808778),(1733,1058470171944280203),(1734,56631426211878),(1736,15053106169082238533698),(1737,991305),(1738,1040432681274515591),(1739,837770698042949747),(1741,6107562013),(1742,9150666051479267631279),(1746,9335119933581074186256),(1748,138548129792015),(1749,1058442681200550027),(1750,1058470169058599051),(1752,105562780696640),(1753,1040455773099180175),(1757,1135009371148746766),(1758,112434676557185976996626482),(1762,131955757350998),(1764,72539681625894416395173928),(1765,1121528813869990059),(1772,132506721951920),(1778,1117010367815032890),(1779,68723436568605),(1780,9335137998562622144688),(1781,1117012562409136157),(1784,136349106503695),(1785,752164366870970471),(1789,9335115471218233794738),(1790,132506990280796),(1791,16107307096),(1793,139104395952315),(1794,9150404794861318799407),(1802,990912328102002771),(1805,418884798493450254),(1806,1080948030725300252),(1809,15052993575241854238749),(1813,1134993428028817489),(1818,1117024663345430620),(1821,824194469896364058),(1825,1117025214511497391),(1826,50031470288921),(1829,1135012669683376192),(1830,517972787932651562),(1837,128108541304966),(1845,85771570872335),(1850,3691192337),(1860,131956025802833),(1866,1085463728604979342),(1867,1085497266058682513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082629 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea4108832904f5 0x846008835106a6 0xc9402189210825 0x71400c82110bde) (w 0x51e14981470fca 0x47c19c82bf0039 0xcbc2528e030612 0x51e2d481470c96)) (q (w 0x8462b08a330b9d 0x13bc0ef82050e92 0x51c031826f05a6 0x84445641478b52) (w 0x77e1d482050b52 0x77c39a8a7f0f3d 0x51c1d483090652 0x117452541df89e6))) (q (q (w 0xd6433786b10d8a 0xe2c2ea810d087a 0x1f5428585110a12 0xd0c3e8840713c6) (w 0x57a086c6110b5e 0x18bc377815f856a 0x173c12c81fd040e 0x158428583f307fa)) (q (w 0xac03e8c0a840f 0x22b203ec235049a 0x77c2f7810d040e 0xc4c2d484b109a2) (w 0x43626889fb028e 0x24ba0efc40b139d 0xd3c3cf84cf0246 0xa542eb421186a2)))) (q (q (q (w 0x1ea408b8cb90672 0x3852138c7a70f36 0x99c49785d90246 0x17bc14483d304e2) (w 0x15843a485470626 0x7fc141891b0422 0x16a4325830919ba 0x4344c881471c06)) (q (w 0x43432582050b92 0x35c19c410d8b52 0x240c15c42118f36 0x212a138c147021a) (w 0xa4c49782710252 0x43415c83330612 0x29fc3984271828e 0xccc184831304e2))) (q (q (w 0x8440a3810d0572 0xca418483130526 0x4360a3810d0572 0x59a0a3c3330571) (w 0x14445df41678652 0x101c4f187d50f3e 0x34d2138c5a90b5e 0x81a13dc391049a)) (q (w 0x15e2103cd470b52 0x321c2888123060a 0x1f541388255075a 0x2c2400887cf13c6) (w 0x2ab432385ef040e 0xccc2d482d30526 0x2b9c25284d1021a 0x129426889fb094a))))) (q (q (q (q (w 0x620a3c147040f 0x192c2688d25006e 0x43419985a9028e 0x34bc00c42558526) (w 0xa4c0ef80370a8e 0xadc08d816483bf 0x1c0c476823b0482 0x206c6b181df1c0a)) (q (w 0x1d843f287c51046 0x311401582551022 0x56c08682930c66 0x51c3258113040e) (w 0x24da08dc3330b52 0xd440b4416596da 0x191c086829306a6 0x5a62d48333028e))) (q (q (w 0x46c0b481651ac5 0x51c32584d10226 0x36c2089c5a90666 0x9642b6811b9232) (w 0x81c089809f046a 0x16a4199864b09a2 0xd7427d409f8afe 0x44c3b680a68227)) (q (w 0x16a4325864708ae 0x27c086832f04ae 0x1b2418a8dbc814f 0xaec336865d0dae) (w 0xc246f44113856e 0x1d340898a9d0672 0x18cc2d7879f0f4a 0x8dc0be41478b52)))) (q (q (q (w 0xac0d68789035a 0x16bc19e8a9d0472 0xa543c441658526 0x64c13081650226) (w 0xca432385ef0bae 0x16a431985af028e 0x1a4403e86fc828f 0x181c3ec85a91bd2)) (q (w 0x144408b83290c8e 0x19430885a9028e 0xbaa03ec10d0506 0x14443df89ad03b2) (w 0x1ee43cd87bf0652 0xa0c149806500fa 0x1e6a03ec10d014e 0x59c06b83090672))) (q (q (w 0x1ff20a3c5a90572 0xca432584d11352 0x1f43d388150e7a 0x16a4149814700ca) (w 0xa0c08680a7013e 0x1ef4186892e80fb 0x44a0a3cd3b0e7a 0x7643fd891b17e6)) (q (w 0xbbc15f81310322 0x16bc1868a6d125e 0x51c13382830c66 0x43404f80a700fa) (w 0x191c2f7833482cb 0x24bc0ec83091236 0x5943dc813104b6 0x43405385a90526)))))) (q (q (q (q (q (w 0x1cfa098c07d0506 0x1942fb41658a22 0x5a62d486470bde 0x246c15f81650225) (w 0x5a418481ff0672 0x4c439487310e76 0xa0c03e8267028e 0x29c04f86330b5e)) (q (w 0x8d41c8407d821a 0x44e19c833b1096 0xae42f78b2304f5 0x1ee2098c5a90c8e) (w 0x17bc30e82bf00de 0x151c0e38a471322 0xa2449785c907e6 0x4c41848cdd040a))) (q (q (w 0x27c2d4829304ce 0x1be053810d00fa 0x8fc09f876d0c95 0x16a413d855b19ba) (w 0xc2403782108263 0x1f409882b902ce 0x27c08685a90526 0xafc30e406f814e)) (q (w 0x4c62688dfc80fb 0x2b3403e8deb0225 0x27c08682930a16 0xfcc2e48547014e) (w 0x1f62d482150b96 0x2b9c2d4828905a5 0x1f6037807d00c6 0x134419d811b0f89)))) (q (q (q (w 0x964102864b05a6 0x29c2d4807d046a 0xe2400c407d80de 0x8140984037806e) (w 0x17bc1d485a90c8a 0x134401b407d80fa 0x96414982350782 0x13ec1ec85cb014e)) (q (w 0x192c086864708ae 0x1f418482d3013e 0xcb201bc06f0b52 0x14ac5ba406f8abe) (w 0x143423f84830a16 0x6425887850f1a 0x1f62b583fb038a 0x13741b38b5f0f31))) (q (q (w 0xf241f9819b0876 0x1e346928d930a1a 0x6425887870f0a 0x22bc1128a57038a) (w 0x71411280510f2e 0x364c1fa819a813f 0x1e343cb88af10de 0x71400c84b10f0a)) (q (w 0xa042878940814f 0x9e405384a306be 0x4360e28d4b0876 0xfcc20481c107dd) (w 0x14bc2a385c70227 0x46e52b859d0a1e 0x29c692843f1501 0x71400c8797115e))))) (q (q (q (q (w 0x18bc03a8782814f 0x15843c38b9900ce 0x43408d8367014e 0x1e3c6a587870f32) (w 0x71403e8793013e 0x2d1444a40678f02 0x29c2cd82e104de 0x1e4c04f878f00ce)) (q (w 0x3042033c78700fa 0x19c0e2801908c2 0x2463a8bd080eb 0x15741b3827905be) (w 0x894147807514ae 0x19c1b4836f0f1e 0x19e0e280190f0e 0x360467e86c71601))) (q (q (w 0x1d63cb87850f1a 0x8b46d981eb047d 0x20aa03ec1bb0462 0xfcc0d988cb0cd2) (w 0x30ec0fb823e813f 0xd9a053c8dd0026 0x43625389bb0222 0x36ca016c0830059)) (q (w 0x8b411881f5047e 0x267463d810c8107 0x2ab421b410d91ce 0x136c483411187e6) (w 0x46e3e387b90e62 0x4c601789530f8d 0x20c209fc2bf02c5 0xbc3cd41479abe)))) (q (q (q (w 0x31c25e402f8262 0x2a8c214413198c2 0x27d4235843d0176 0x5dc023808506de) (w 0x11242fd40bb82f6 0x2fd44fc83390676 0x59614c833c82c7 0xd0c04c821d0ed5)) (q (w 0xac0ee857882cf 0x5a63ce834b068e 0x15e40ec8af1045d 0x5f61a58347068a) (w 0x59e0b3816904a2 0x162c48c8a4d0fc5 0xfac183816987e6 0x1ecc2b58347068a))) (q (q (w 0x6460be823502ce 0xfac183821702d1 0xd1c1a2857907e2 0xac3d9856b0696) (w 0x21a20b3c1670322 0x59e0b387d70962 0x5a63e480f31699 0x59e0b387cd0a02)) (q (w 0xd140b38d5d0ed5 0xd2c4914167868e 0x7140b441918692 0x1eca0cdc19102d3) (w 0x173411a8251067a 0x1e740fa856f034e 0x5a414182930336 0x170c1cc419b82ce))))))) (q (q (q (q (q (q (w 0x6443ce81f50ade 0x59c0b482830526 0x242c3b541698336 0xd2c1a281690323) (w 0x33fa0b4c1670fa6 0x14bc14c8547111e 0xaf43f187130a6a 0x1f4c1a58345057e)) (q (w 0xfc20cdc2b502ce 0xd1c1a28535198e 0x1ecc12881ad8696 0x5a40b387d30336) (w 0x1f4c1a583450322 0x66c19e416982ce 0x14bc2a385c9046a 0xd2c2b9858b068a))) (q (q (w 0x59c3e981690fae 0x9443d9419b868e 0x151c2c585c90336 0xd1c1a2852f0ae6) (w 0x1f4c0b487d70696 0x59c3e9819102ce 0x29820b3c34b068a 0x5a61a48347068a)) (q (w 0x6461a38345106d 0x54a0cdc0990ed5 0x1f6a0a9c349068a 0x59e0b381918322) (w 0x1c4a0e3c59f0435 0x7763b5802311f6 0x22cc43082770d99 0x121c06d871305b2)))) (q (q (q (w 0x71c1dc846519fe 0x1e140ee8349068a 0x7143e4819102ce 0x774126817c83bf) (w 0x1f5c0e287c90322 0x54c3e4417d83be 0x5f43f14153838a 0x5a43e4415382a6)) (q (w 0x54e0e281530f9a 0x54c1a4834b0bb5 0x1ec12986f082a7 0x5a63e9817b035a) (w 0xd140b488370fb5 0x25640a94169868e 0xd2c1a2816901b6 0x66c3e981670f0a))) (q (q (w 0xcf43ba817a82a7 0x1f6c74a86f082d3 0xfc441b83fd00e2 0x6ec1a3834507d6) (w 0x2643b581670f0a 0xce408f409982a6 0x4e40bc4153805e 0x37468341678102)) (q (w 0x4d4590417d8132 0x59c0be817702f6 0x1d3c3dd8711017a 0x92c06641918132) (w 0x6b634285ca8337 0x1eaa0eec1c50a05 0xac46a541df8286 0x1e3401041f781b6))))) (q (q (q (q (w 0x224111818f02ca 0x19720ffc099180e 0xc24615405380a6 0x222c19c82350f46) (w 0x20aa103c7cf067a 0xaec3ae880d168e 0x18bc2a389c30b7a 0x142c19e833b056a)) (q (w 0x2592108c0991572 0x9341d38211187a 0x8d43bc824b04ca 0x3cc05d4095812a) (w 0x2643a787830f7a 0x312c0bf88e2842b 0x275403881230df6 0x3cc0bd81770176))) (q (q (w 0x2640e280230032 0x6546c68758842f 0xc5c1be421b831e 0x44c48a42238f0e) (w 0x934348863518fa 0x290c29987930346 0x18b431782810a8e 0x1e641b78223056a)) (q (w 0x85c3c3878f0f22 0x8c00c847d0436 0x77404a8215038a 0x11f400c84830046) (w 0x130c1954113838a 0x25434a811300c6 0x64241802303ba 0x54a04ac47d038a)))) (q (q (q (w 0xad4060858515de 0x8a400981eb144e 0x32c2af86550c5e 0x132c266828106ce) (w 0x362c1a783b5098a 0xb9c11282f9054a 0x85649d87ee8227 0x9dc1b3828103f1)) (q (w 0x4c4708b2f0506 0xed426581bb0372 0x31d40ba824d10d2 0x167c4288885038e) (w 0x94437801c82eb 0x38ec37741c78a02 0x4a44f086eb007e 0x71c65f83fd0dda))) (q (q (w 0x39aa0e3c501004a 0x332210bcda909ca 0x22cc0e04223849a 0x57412e89e101b6) (w 0x1bb46f381291372 0x8de65f83fd0366 0x5e409b811d0a19 0x138439d872f0e52)) (q (w 0x142c10b8dbb09ca 0x71c2808025046e 0x197c01c411d8132 0x27404d865303a6) (w 0xf44059813701e2 0x13a403d89b713aa 0x1cec39787290dca 0x47431981070962)))))) (q (q (q (q (q (w 0x143423f84830a16 0xe604c8501004a 0x20437386f90991 0x5744db80f101d6) (w 0x26e04c81291372 0x1d3404b807b0ec9 0x26404d87a50dda 0x1434285803909c6)) (q (w 0x2ae201cc501004a 0x47401c83f30446 0x26e0c380398046 0x2761868129155d) (w 0x8d40ec80cd02b9 0xc34094833b05e6 0x59c18881b6823b 0x143428483f90253))) (q (q (w 0x243c15341878132 0xe1c62c41c798ce 0x85e04c8505036e 0x29bc1fc843d116d) (w 0x59c18882170a16 0x71c40a81870c1a 0x71401187fd0506 0x1e3c03080190a02)) (q (w 0x71604c88090eb2 0xfc432983f915d9 0x2640bd80ef07da 0x88e09c813512fa) (w 0x312a11bc0991525 0x278411cc0710246 0x93c3e0423b92fa 0x1f0400d83388483)))) (q (q (q (w 0x95e0c2809a84ab 0x1f0415782b514d9 0x1eac06480c3007e 0x30e0a28741029a) (w 0x98c0e8804902b9 0xbc4179825503da 0x1eac406875d02ee 0x12604c801b0e82)) (q (w 0x48c4f085010fe5 0xdb2061c0c30f26 0x9dc3e081f9061e 0x1eac415827f007e) (w 0x16042bc881e8193 0x13440a2c4cf074e 0x20ac0ec850f0c7a 0xc2406581e50356))) (q (q (w 0x7e42f780c30566 0x44004800d0452 0x190c0a2415d84fe 0x7e428781d902ba) (w 0x8a406581e50566 0x30c00680110012 0x140471a414584fe 0xf944be415d89a2)) (q (w 0x6ac064850b0f26 0xe9c26784d102ba 0x1fcc06181d90af2 0x32c28781450a02) (w 0x1f02064c81f04fe 0x1bfc5ed830f030a 0x140461a85090c7a 0xfc40cd8ab883cb))))) (q (q (q (q (w 0x784015823707d6 0x133c1d38579116a 0x79426884e109ba 0x1d7405781ab1056) (w 0x14043f980c3101a 0x17bc28781450f56 0x9fc065881f03f2 0x18cc30740c98192)) (q (w 0x2cd41b283c10b32 0xe9c1de85790ae6 0x79604c80af001a 0x1140f2815d099d) (w 0x1fcc061881f0192 0x143c0a287ab0a02 0x32613f80cb03f2 0x36c15a82ab0f25))) (q (q (w 0x114136861f13b6 0x2c7a0aec7f31052 0x1b14363869d1b02 0x12c1fa83f90d3e) (w 0x57430881ab1056 0x205c27f85350346 0x17bc064856b044a 0x2bc06581f90a1e)) (q (w 0x9fc258880d0eba 0x12e04c85010fe6 0x68c61d80bb102d 0x1fcc079875d0546) (w 0x83c2c240c98132 0x289c0f584c502e2 0x12c412180c882bb 0x1e4c004825d0a02)))) (q (q (q (w 0x5ea064c04b04ee 0x15e43e081e10616 0x8941d3881f0586 0x2dac40b8371099e) (w 0x11f41d089f513b6 0x18b431587410396 0xa7c15a89b90546 0x4406481f30a1e)) (q (w 0x9fc061880d0eba 0x30412e81450f56 0x12c13b879301e6 0x32604c85010fe6) (w 0x3644dc81810e81 0x3cc073829f0e42 0x20a428087f30f26 0x12c12e82770192))) (q (q (w 0x303a025c1450f56 0x9f428081810086 0x12c06c82c50e42 0x140402288290526) (w 0x1fcc079825d053e 0x287c3f940c98a02 0x109c13e40d98a02 0x25f437f8071049e)) (q (w 0x3074079829313aa 0x12a2073c7f301e6 0x1fcc2868ab9024e 0x1f0415e87210046) (w 0x364025850101ce 0x18b423e827d04ba 0xa4c06480d9056a 0x330a064c25d0096)))))))) (q (q (q (q (q (q (q (w 0x143206cc02305b2 0x2f6c073c46907ce 0x1fcc39080e502f6 0x92c0358ba8824f) (w 0x21ba0a2c07d0376 0x364414809d1c3a 0x35643e087ab024e 0x1fcc0648793007e)) (q (w 0x340088bc70a02 0x305417840c98012 0x5c601f87ab0036 0x9cc3c989550055) (w 0x30c47941ab8fe6 0x12660a804883c3 0x6aa0f2c27d0095 0x30c180850116ae))) (q (q (w 0x1ec0cd86fe8357 0x3cc4aa802b02f6 0xbdc28087930fe6 0x240d581e11ab2) (w 0x2f52004c00d0022 0x175c288881f02ba 0x5c40a288170506 0x12c06181270046)) (q (w 0x3242f780c104ba 0x32600481e50a02 0x1242ec80d3019d 0x12c00480c3015e) (w 0x14ac28540098192 0x25c0da83f506de 0x39c32c865b0cf2 0x5dc0bd8137010a)))) (q (q (q (w 0x72c024c099180e 0x30e1d68af28097 0x196a064c0990251 0x26454640cf8132) (w 0x4a604c84e881a7 0x1aa20a2c09906b1 0x26445b415d8132 0x66e04c86a082e3)) (q (w 0x194a0d5c0990c9d 0x2644bd41b58132 0x78604c87768397 0x2caa0f2c09915fd) (w 0x2646c041ed8132 0x7e604c8d9083e7 0x14b2107c0990621 0x26471142558132))) (q (q (w 0x98e04c8bea84c3 0x82132c0990ec9 0x26425c40218132 0x9ce04c867084e3) (w 0x5a13cc0990615 0x26420040178132 0x9f604c849684f7 0x24a04bc099012d)) (q (w 0x26408140938132 0x2f604c80bc8207 0x120d4c0990351 0x26405b40058132) (w 0x54604c8150816f 0x2d1a0f1c09903c5 0x2640db427f8132 0x29604c80a4836f))))) (q (q (q (q (w 0x2ea0f8c09903e1 0xb9401240998132 0xa260ad88328177 0x1e043cc8bcb0dd5) (w 0x37ca147c7930f06 0x4743a342958a8e 0x2a0214cc03f0f8e 0x21bc1fc83f51926)) (q (w 0x357c14c815b0a12 0x140401288130962 0x11fc094415b85ca 0x142c286852b0906) (w 0xa9607289f48533 0xa6471587271462 0x204c258811d0e8e 0x1404012803f0f8e))) (q (q (w 0x35441842a785ca 0x27c60e40d587e6 0xfec41580d513ea 0x394518803f0f8e) (w 0x28c428680250e4e 0x7f46ad409f85ca 0xaae01182d911a6 0x8c1558b591799)) (q (w 0x333c15342b385b2 0x17c3b742a7903a 0xb6443088e50026 0xa9c3fc42b98046) (w 0xae43d882b30a02 0xaec13c42a78fd2 0x204c0c287c701f2 0x21404087b10ec6)))) (q (q (q (w 0x1fe43cc80f302f6 0x3e451880e681f3 0x1e64079817b1b52 0x23e2073c5010ff2) (w 0x3e63fc802b0046 0x36a2159c9f51039 0x3cc0bd80710952 0x39c3cc80f90ff2)) (q (w 0xad40b440e78a02 0xfc3e381bb09fa 0x19ec3fc80e50566 0x1c9c518809f0f62) (w 0x14043fc80e7054e 0xfec06a81de81cf 0x1fe4393809f157e 0x24fa04fc03f0f8e))) (q (q (w 0x35628080e7028e 0x1ec45e0820d140d 0x20ac41887e902b6 0x39c07c881d01aa) (w 0x94c02b415b8a02 0x3ec4ea889d0e0a 0x75207dc0db01ee 0xce419e83f90522)) (q (w 0x756437861f0c42 0x6ec07d8bcd056a 0x354415815b0a52 0xfc3e380f9013e) (w 0x51c41887f90ec6 0x75204fc50101ce 0x1e6415f87f90ec6 0x27c07381471062)))))) (q (q (q (q (q (w 0x3562d785290a02 0x3e628681850365 0x3e439382c50431 0x20c406a87c704a2) (w 0x1e6428080e7028e 0x8c05540d5813e 0x24fc41540ab8056 0x39c0a380ab01aa)) (q (w 0x2ae04f87990a02 0x3cc055826d1039 0x39c418809f0f32 0x5c204fc5010ff2) (w 0x14ac04b40ab8356 0x1b1a073c1cb01ab 0x75c2c7855702ba 0x6aa07cc5bd0b76))) (q (q (w 0x195a07dc1b70102 0x94c12041478356 0x6ce192801282b7 0x94280813b1135) (w 0x76412d82a301e6 0x15140d188a104ce 0x75635d8013069a 0x1e1c4b08bd503f5)) (q (w 0xd3c1a686bb03aa 0xbe40fd41d58026 0x1aec0ea81b312c2 0x6ce009834f069a) (w 0x76404482c111b9 0x4c1a689610056 0x79c5e841d58d76 0x4c0d986bb069a)))) (q (q (q (w 0x4e40be41b383aa 0x226c60389bd017a 0x259c5d588970a02 0xac36a86bd0046) (w 0x262a09cc02b0112 0x4b4530848308fe 0x4b61b78a45083a 0x199409680bd01e9)) (q (w 0xbd413581b5019e 0x228409d884304b6 0x76472687d903ea 0x4e400986d50d7a) (w 0x77444d81b30dba 0xcea07ac0850102 0xdda05bc319016e 0xbf46fd80cb0b16))) (q (q (w 0xd440ec84cf05f6 0x55c2bb412d869e 0x27e41f983e50fba 0x1fa409684d1148e) (w 0x1af43a881d9016e 0x41452e86bb0daa 0x3d409c807b0de6 0x4b600981b30dba)) (q (w 0x11fc24183f50155 0x225c284850b01d6 0x2264267850109a2 0x1b5435e8177025a) (w 0xb94258834f06a2 0x3d40428081113e 0xf9449940ab8026 0x134444b850b0132))))) (q (q (q (q (w 0x48c0b984cf0a02 0xd3c1a886bd0156 0x41452e81d90962 0x6cc36e813901ea) (w 0x93c01440ab8026 0x1bcc03880ab007e 0x4c0d9813900f6 0x9740b982f48053)) (q (w 0x2652055c0cb0132 0xad410184850b92 0xabc0fe87e50ace 0x36c12e87151166) (w 0x5dc17a89810f0e 0x4c1ad81d913c2 0x25a082c1b31142 0x133c4fa84d11626))) (q (q (w 0x33c082812302e6 0x1b5435e80ab171e 0x12c41a783510d76 0x4c07a8081010a) (w 0xdbc01488a103b2 0x225a014c1b30dba 0xa607a80290a02 0x1bcc055c2531991)) (q (w 0xfcc1fd83fd0fba 0x1b74280889715b2 0x4c01481390366 0x2c40c187b481eb) (w 0x13442aa84ce8163 0x2e0c0588750820b 0x94c2e5858b020a 0xfec1fe87dd0de6)))) (q (q (q (w 0x140444b8ad907e6 0x3d444e834f06a2 0x4e445080290dba 0x4e40f380130366) (w 0x2c64d187928053 0x3d611f89430e15 0x4160e38539117d 0x2792096c1e71145)) (q (w 0x2f209cc2cf0282 0x1d2c3c68157819e 0x301c60480e101ba 0x4d406741b382ce) (w 0x5f40bd8177010a 0x59c3a5878d017a 0x1be4373815683ab 0x64409a818303af))) (q (q (w 0x221c15e8177010a 0x59c0ea80e31cea 0x23a407641df820e 0x77c206878b13aa) (w 0x93c21341df820e 0x3b401580710dee 0x301c0bd89d507aa 0x3b6083840d0f16)) (q (w 0x1cec394813502ad 0x221c7228177010a 0x3b40b381d501c6 0x93c0c840ed83be) (w 0x9a4118816903ae 0xa7c03880850346 0x38c73a88870542 0x59c0d981d50056))))))) (q (q (q (q (q (q (w 0x93c3dc40e3820e 0x1bdc0d1823102d2 0x2754150802b00e2 0x10343c58c0702f6) (w 0x38e08380ed01c6 0x198c0e980d10215 0x2ccc09982550352 0x6e457587a30512)) (q (w 0xce40b4848f0612 0x1fec3e78017067a 0x48c01f87b90eaa 0x1d543fd814681a3) (w 0x21406882cb058e 0x1ee40bb817b0102 0x38c603802b007e 0x1e8a076c50103ba))) (q (q (w 0x4cc009873915a6 0x6e407680af024a 0x301c01581770f9e 0x3b628081dd01c6) (w 0x3b4085c4fd1b2d 0x34415a82cf100a 0x5dc0158081010a 0xfc3dc8c0702f6)) (q (w 0x34628081dd01c6 0xfd41f683c50a15 0xfcc4f98e8881db 0xcf43d183ed046a) (w 0x2940848137009e 0xfc3dc87550ff6 0x55e0b9812301c2 0x201c3d181ed0125)))) (q (q (q (w 0x9642e585a91722 0xa2c40083f30dee 0x3b40ab893f0a1a 0x1d543fd812302e6) (w 0x38428081dd01c6 0xde43ff415781a2 0x6ec0ec858b0353 0x94c68585cb00e6)) (q (w 0x20041f988071d2a 0x1fec49f850d0126 0x334637880680e7 0x8d418484d109c2) (w 0xfd419e83390a16 0x5f403980a50212 0x1bdc03880810056 0x55c4db8179137a))) (q (q (w 0x1d543dc80d101c2 0x774071803f0ff6 0x4d40d540738a02 0x5f40bd8177010a) (w 0x1aac6e4409382ce 0x30d44fc83f303ae 0x6846de84d7138e 0x400181970332)) (q (w 0x1b640498193032a 0x183405e815d02e2 0x124c247849502ce 0x210c04280048003) (w 0x91a001c16702f6 0x1a0c09d821f136e 0x4240d58005067a 0x1754211800301c2))))) (q (q (q (q (w 0x67c3ab89c90bae 0x148c2908525033a 0x59c14980010a4e 0x5e41f3852e8003) (w 0x204455684b51012 0x148443d880d0baa 0xe1f985270a46 0x1d8c3ae89e90dcd)) (q (w 0x2f40b880930342 0x134c1f983f90006 0x142449f850d0516 0x18340c8800113ae) (w 0x774071803f00e6 0x3d2000c1070a02 0x14040ee86e917de 0x1604286d08007))) (q (q (w 0x5e2039c12b159e 0x6ec0854005800a 0x8c16c850103ba 0x16a41f986968127) (w 0xa052caad19ba 0x29439087151456 0xfc0c480930002 0x2db455640038126)) (q (w 0x1c9c26b8a290e42 0x140404987190006 0x10ec34840038002 0xfe413e86e30e42) (w 0x271c4eb8c3513f2 0x1c5438d861109ae 0xdcc1f840938c1a 0x16c36581ab010a)))) (q (q (q (w 0x1c7c1d685110186 0x59c384872100ca 0xd9a02dc7270e32 0x9f42c9838317de) (w 0x366c269847d0e0e 0x16bc1fd89f9127e 0x1834049872700b6 0x1c6438d87150e3a)) (q (w 0xcc2032c2830c22 0x128472d847b1406 0x3fc16c8861111e 0x116c00180650046) (w 0xe000850103ba 0x36ac063818b022d 0x2a40bf84a9045e 0x114409080410146))) (q (q (w 0x176c12f801306c6 0x21841a884151406 0x4c56981ee8083 0xd8c1cb80c114b6) (w 0x10423d834d06fe 0x774676886104ba 0x10607f80230a02 0x8d4125833d004d)) (q (w 0x15a474483ee804f 0x17340668dad00cb 0xfc00981e9004e 0x1112049c34d06d2) (w 0x2b4c194816f1c96 0x139c42681e70026 0xd3415a803f0126 0x5bc0d183228127)))))) (q (q (q (q (q (w 0xd341b4803f16e6 0x173406680648147 0xda401f80a3004e 0x2b455c80348147) (w 0x1734032807100f6 0x28c0fe82011112 0x24c00683bb17aa 0xd8c1ca839b044e)) (q (w 0x8c72d837f06c2 0x361b482b50506 0x5640dc80311939 0x176a006c023001a) (w 0x139c0f3816f12be 0xfc62e815904ba 0x77414180ff0046 0x46c3e240318a02))) (q (q (w 0x5bc1848329064e 0xad401f81e7109a 0x1ee409d879a806b 0x17542f981e280cb) (w 0x1e9c08b87a90f5e 0x24e0b3813b0f4a 0x1e8c3ff82e905d9 0x19419c80930ffa)) (q (w 0x5ec07681790166 0x1ee4103880680cb 0x5fc6ba84bc8147 0x28c30681310126) (w 0xaa43238013015e 0x334496820303d2 0x84c032807100f6 0x774013841506a2)))) (q (q (q (w 0x2eba032c03f0046 0x1945ea81eb1b5a 0x10540188035004e 0xad4006847b06a2) (w 0x14040ee82830082 0x3fc0118003007e 0x23c0bf802e801b 0x15c154864702d6)) (q (w 0x8d4184812d0462 0x14040ee833d0672 0xad40dd802d007e 0x8c07f8d7d179a) (w 0x3182006c003001a 0xa1426889910066 0x11f4286850907fa 0xc28081dd001a))) (q (q (w 0x24fc4eb805a801b 0x9e38e82830e32 0x162c1f98e9712ad 0x135c06f89c70d1e) (w 0x1834390805b0c66 0x1c7414187190e4a 0x17d41648d008063 0xc41fd88710ee6)) (q (w 0x1c74013848d0336 0x364c30687090e36 0x172018c7250e32 0xdd406d8cd90966) (w 0x6dc19b869902d2 0x27e449f84f710e2 0x14a46c985af07f6 0x129438340338376))))) (q (q (q (q (w 0x271c6cd84d10e4e 0xc401987210a16 0x1c4438d87150e4a 0x7740018719007e) (w 0x34000845b0a02 0x94c1718d5a806b 0x1c8401a83fd0dc6 0x77422d80310066)) (q (w 0xfc38885010e32 0x3439287150e36 0x142a001c0010006 0xfcc4f940319c36) (w 0x48c38787210062 0x26f410f8235047a 0xc01580890042 0x1c64388871b0e12))) (q (q (w 0x4280803f001a 0xa740e481508007 0xc042e6825d0a8e 0x1b4c48c8309046a) (w 0x2e6a006c3f3057e 0x162c02d827d0a0a 0x172c141871d004e 0x1c64306871b133a)) (q (w 0xfec39083f907e6 0x7fc01540218e4a 0x34010823504a6 0x1c3c38381830e22) (w 0x1c6c091813b0256 0x1c64386860d0e12 0xff437183fb0e42 0x5dc06480048043)))) (q (q (q (w 0x1c2438d83f90042 0x1c7a002c7190e1a 0x5dc10782170dd2 0x13440b387090e36) (w 0x6da010c4d90e0e 0xfb400f83870356 0x7e09a84b707d6 0x142c28687270042)) (q (w 0x1c240b38005138e 0x1638687190e36 0x32d200fc167003d 0x86221817109c6) (w 0x840d581251969 0x1ec04080850dee 0x7740008003000a 0x33a010c50108b6))) (q (q (w 0x3bc074819b009e 0x840bd80ed07da 0x142c286801f0886 0x99c651827a8043) (w 0x9c62587a2804f 0x5cc37b81850f72 0xe1c1f7807100f6 0x8c091801f0042)) (q (w 0x7740008003000a 0x1434285845b0a02 0x1425480228043 0x116c0ee80010006) (w 0x6143dc40318a02 0x17bc32488068067 0x24bc2ec83090c6e 0x109401887a304ce))))))))) (q (q (q (q (q (q (q (q (w 0x14040ee845b0dee 0x1434285844309a2 0x1c40bb80e9136e 0x1bba018c6b502f2) (w 0x35d46d286ed1a86 0x7640ad85ef04b6 0x8cc2de81650bb2 0x68c5f3829b0462)) (q (w 0x12cc14385130a66 0x364c1c3838f07d6 0xc44e381b7042e 0x33c0d586c10db6) (w 0x3bc07480710102 0x840bb8179136e 0x400180050046 0x110c22d850103ba))) (q (q (w 0x882010c50d0a16 0x192c0ec81f50b16 0xc62688ae105d6 0x176201ac1b51835) (w 0x2d421182f1123a 0x2140188781006a 0x7c3cc817702f2 0x843c589c702ce)) (q (w 0x400180050046 0x143422d850103ba 0x1d8200fc50b09a2 0xad430b85ef1162) (w 0x6543a5829d0bae 0x14040ee8193031e 0x15cc434880a8043 0x17544e484b31b92)))) (q (q (q (w 0x6740cf83550ff6 0x148c290852506ae 0x110c010801f0a4e 0x14011850b0a1a) (w 0x14040ee80010006 0x21643c0401f88b6 0x80c10682eb019a 0x1e4c37582530b96)) (q (w 0xc00280230f16 0x116c28081dd0002 0x7c1fe83fb07e6 0x55443480868043) (w 0x1eac3cf82230456 0x5e4050874d0f5e 0x464066852910b2 0x80c106820905d6))) (q (q (w 0xc61fd858b0046 0x1ca01ac48d0a11 0x1d74406874110ce 0x61c24681708083) (w 0xc4002405b841e 0x7c22d80010006 0xc628081dd0042 0x66a02dc16700b5)) (q (w 0x4d406780fb006a 0x16c0bd8177010a 0xfec414880d0eba 0xd60b383f507f2) (w 0x8d412982511381 0x8c01880350b96 0x116c0008003000a 0x8400f83fd07e6))))) (q (q (q (q (w 0x8a018c50103ba 0x40018005049a 0xd622d850103ba 0x17344ce8203034d) (w 0xfcc01180350b96 0xc0028031003e 0x116c28081dd0002 0x2ae40bf80408063)) (q (w 0x400180050062 0x7c1fc83fb08b6 0x6a2018c50103ba 0xa0c0d381c703b2) (w 0x3401940358b16 0x267440287550ff6 0x361f986f704a6 0x5e41f28d890199))) (q (q (w 0x4143ff800d0246 0x162c2e683f5006a 0xff437b82530b96 0x332006ce8907e6) (w 0xce0bc825b03b2 0x1e8c019817f1a61 0x3a2437b8253001a 0x7c1fe80210062)) (q (w 0x400180050046 0x628081dd08b6 0x1432001c93f0e41 0x7e404b8469070a) (w 0x2140f6400589c2 0x1340278578801b 0x16bc0008436803f 0x16da018ca470043)))) (q (q (q (w 0x175428885bb16ce 0x1b1c652864b0b16 0x1c1c0ae86e90666 0x107428584d909aa) (w 0x11fc38d8c990e32 0x9bc01087170906 0xc42f78001192e 0x8d410180cc8067)) (q (w 0xccc2be80ed0c96 0xd638d87070252 0x10607584610395 0x10413281f102ed) (w 0x12c4285803504c2 0x1c6c01080310066 0x28c4241847f0e12 0x131a010c0010e2e))) (q (q (w 0x1c54303869119f6 0xc60008c970e2e 0x192c1028d490075 0xdc2d4870d0062) (w 0x28c464b802117b6 0x107435940218002 0x191a018c0010e2e 0xc46028329171a)) (q (w 0x845188c790246 0xc600087170e32 0x1584019c4370a15 0x18a438a8031115a) (w 0x28c4010899109a2 0xc623e8001192e 0x2644268803d0e2d 0x1c3c0008a310042)))))) (q (q (q (q (q (w 0x1c10182d0806b 0x1e03b83290c8e 0xc400380350e31 0x325c51880211322) (w 0x1b434a40078002 0x1c26288ad0abe 0x18a44c8803100ee 0x325c23e8a310042)) (q (w 0x140a003c7150002 0x17c6ac40218002 0x4dc00680d28063 0xc3c0c68aaf03f2) (w 0x1c2438d803f0e22 0x12a006c0010e2e 0x278469582a30266 0x343868d4b04ce))) (q (q (w 0x438b87090e36 0x1b1c1b7810e801b 0x1aac0ae8215194a 0xfcc21b83f50222) (w 0x30d428589f90dc6 0x120c23f871b1932 0xd60008c970e2e 0x10401bcc550d19)) (q (w 0x13940fc85050e0e 0x3014384871b006a 0x120c0038021001a 0x423e8c970e2e) (w 0x48c0388cac801b 0x1abc18f4035980e 0x14140b882370082 0x4cc0c684e103f2)))) (q (q (q (w 0x1c441878aaf026e 0x1c2438d847d007e 0x1c38b848308fe 0x325c00680210962) (w 0x66a01dc70f0002 0x2140f681f91626 0xec6a5817702f6 0x11fc384871b0e1e)) (q (w 0x400387170906 0x52c05b8c4c8077 0x9d400088f30246 0x1c2438d803f0e22) (w 0xec0068021000e 0x1b8c3488032807b 0x352c64b871513aa 0x18b41408001007a))) (q (q (w 0xdc62684e505ba 0xec01e8d4b08fa 0x464b8021001a 0x87460e4007800e) (w 0xf46a58715000e 0xaa003c0010076 0x162c10480fd1856 0x10dc28584d10c96)) (q (w 0x28c419481db17b6 0x8401f87b70f96 0x1c2438019004a 0x4a006c001192e) (w 0xc4479814d029e 0x9c4029802a8063 0x2cb421b83f502c2 0x1fb43a980250a16))))) (q (q (q (q (w 0x121c00c803f0f6e 0x26f406e82728067 0x79c0158c070112 0xcc49585050d1a) (w 0x343198031002a 0x1f2c3a987ed0042 0x121c2498019004a 0x1e0038001192e)) (q (w 0x18c196855f1159 0x5dc01a817a801b 0xb3c0a087f8802b 0x1fac3db89d70a12) (w 0x1422015c0010fee 0x261c3fc80318282 0x43fb87b7059e 0xc404f4033807e))) (q (q (w 0x1c06280328063 0xd66a580b88067 0x400380330032 0xfc003802a8067) (w 0x1ee416780168057 0x11c3aa87fb100a 0x3940bd81770636 0x5e015803f000e)) (q (w 0x6fa015c0991035 0x27d440d803f05c6 0x43fb800701ca 0x43fb80e5183a) (w 0xce201bc0071616 0x27dc39b814b11e2 0x5c0038139013e 0xb3c019802504ea)))) (q (q (q (w 0xdc000803f0f6e 0x187c31b83388067 0xf6167803b8a12 0xc2025c2a50f79) (w 0xc600382cf007a 0xcc018802d0095 0x5c01f8007006e 0xc600380b8802f)) (q (w 0x5c0008d4b0032 0x40188716802f 0x27a43904031802e 0xfcc1fe83fb0dc6) (w 0xce00b80070a1a 0x186c13f85471561 0x142428683f307f2 0x1c844c38037859a))) (q (q (w 0x1c6c00385f1127e 0x5c01ec7250e12 0xc0c2658bd48097 0x331438e404d844a) (w 0xdc2f78615009a 0x7dc0d1893f0e42 0x1c2438d8007056a 0x27c02587170e4a)) (q (w 0x27c01d80170002 0x1c01080310066 0xc600b87110e4a 0xce38b80070069) (w 0x5c018803f0002 0x1b8c12c8cc88063 0x143439083f307fa 0xd600b8007127e))))))) (q (q (q (q (q (q (w 0x1c4401a803d0e4d 0x7c0bc4037802e 0xdbc1f382370a2a 0x1ac405c839301d6) (w 0x13740f981450d7e 0x143428483f507f2 0x1c2438d800713ae 0xdc38f80010e2e)) (q (w 0xc400b80350e4e 0x400b8032803f 0x76c00bc01f007e 0x401087cb004a) (w 0x7e00080071b8a 0x43fc800713ad 0x1a341018a3a8063 0x1434093873707e6))) (q (q (w 0xc43f5893f13ee 0x4012801f0ff2 0x7e00380c5000e 0xa82018cc8d06cd) (w 0x44a019c1690346 0x4bc1af80cb0062 0x2f541a783b50996 0x27bc0314031844a)) (q (w 0x5c201ac017000e 0x13741fc83930d5e 0xde284850d0a56 0x5c0038a3d1559) (w 0xe00f80070006 0x2040bc804f1841 0x14ac1fc8a810832 0x27d4284850d01e2)))) (q (q (q (w 0xc38e801786de 0x1c5c384871b000e 0x77401dc01f0002 0xd401b8726807b) (w 0x12c401d871b000e 0x1c5c001871d06de 0xe00f803d0002 0x365415686731ab1)) (q (w 0xcf419d82b50612 0x1edc0dd8083046a 0x400c80250f96 0x3dc05340078006) (w 0xad44698d95179a 0x40bd816900e2 0x1f200fc1bb0006 0x117c02e8d9d049a))) (q (q (w 0x8c016801f01b6 0x379201ac0010006 0x1d843e280271896 0x1c407984851022) (w 0x22bc4f0812312fa 0x8c0008007006a 0xe7403e40358006 0xb400f80db179a)) (q (w 0x7e00180230002 0x1d437580ab013d 0x30446c985af07fa 0x142407983f30f2e) (w 0xc01180b90a1a 0x400f85030a52 0xc0118007006a 0xd63bc86b6800f))))) (q (q (q (q (w 0x277435b82350421 0x5ec0388973006a 0x7b4002809e8077 0x1e6c4fc8085006a) (w 0xec3e0874f0f76 0x5ec038817712e6 0x2672002c0010032 0x42ad824d0dea)) (q (w 0x4740bf872c806b 0x5ec00187810382 0x9a43d281468077 0xadc15d819304ce) (w 0x68c01d8d610546 0x5dc02380711752 0x400c817b010a 0x3e40e480488077))) (q (q (w 0x99c0998d2b0546 0x1efc3c1879b0f82 0xec3a787bb00d2 0x640bb86110a52) (w 0x1411f80350002 0x5ec09180711896 0x934146400582ee 0xfec04589f88077)) (q (w 0x1e342b5803b0f26 0xfec07389f88077 0xec11f80350f26 0x3cc075878d0e96) (w 0x11fc241800508c2 0x12c423e80010032 0x400f80230a06 0x62002c003000e)))) (q (q (q (w 0x14000801f0172 0x156c1268adc806b 0xd40798c110a1a 0x6400380030046) (w 0x160028001003e 0x1622003c337017d 0x46008834f0052 0x37c400fc4850171)) (q (w 0x8c0028e428053 0x1d3400b40358006 0x1e9c3d787a10f4a 0xc01184e7004a) (w 0xee00280010506 0xfec1b7852b03c9 0x11440d803d93f2 0x86c49f8049890a))) (q (q (w 0x205c40680168097 0x2ec10d804b0092 0x15ac00280350076 0xd600085030962) (w 0xee3c78ab70df5 0x12637581c11999 0x1e3c030802712f9 0x12e10d87bd1012)) (q (w 0x8a005c00b0021 0x14141800318ea 0xb6462482fe8023 0x1fa026c2830006) (w 0x27e41fd847f0906 0x1e941bd8a4906de 0x9ea027c7ab0f4e 0x2c43c98a1f000e)))))) (q (q (q (q (q (w 0x86c01e87c1101a 0xc01182130096 0x13c0008005004a 0x13401284b10ad6) (w 0x428180350022 0x139c0018023000a 0x1414180030046 0x1bec1fe8c7e800f)) (q (w 0x1e9c04e873d02fe 0x401280030f7a 0x14ca01ac0050023 0x1361b78ad9134a) (w 0x68c5d28071006a 0x945e08c7d0406 0x8c12680050002 0x151c4ba404f8006))) (q (q (w 0xdbc026853300e2 0x68c01a804d849a 0x8c02782d91b2e 0xd600080250006) (w 0x79c11682951bb1 0x1fbc3f8824d140e 0x400180230f96 0x83415c8bc0809f)) (q (w 0x14e0018a070652 0x84029804d0fa9 0x9340f3822d0346 0xd40018023009e) (w 0x1e9a01ac007000a 0x12e00080190096 0x68c118807115b1 0xfcc00c804b009a)))) (q (q (q (w 0x93408c82030b96 0x400280030046 0x9c0bd404f806a 0x5dc11c817a804f) (w 0x3cc3a5801680a7 0x8a02dc0f30f1a 0x13c01a80030806 0x6bc4a64035800a)) (q (w 0x5bc06d892b056a 0x27e40f380150d1a 0x943e587b70fe6 0x14ac20c404f8002) (w 0x27e41b7808508d6 0x121402287611022 0x5ec0bb80470906 0x5e10d801680bb))) (q (q (w 0x151c19989351391 0x18bc268873d05fe 0x206c4fc811d05b2 0xc3de88170f4e) (w 0x10406a89f880bf 0x1d8440883fb08c2 0x176242804500ba 0x365c2a381a31989)) (q (w 0x17c02e82d90c5e 0xd4001847d090a 0x5a02fc001000a 0x2200bcc1310f6) (w 0x17bc12e81ef127e 0x2c2c16c8cc31166 0x17c05c80db002e 0x1401a8503009e))))) (q (q (q (q (w 0x2600180230002 0xfec00a80410205 0x20243ac8c130e7a 0x18bc2308078802b) (w 0x17416c805309fa 0xc011800108fa 0x79c3468015127e 0x140c02780090286)) (q (w 0xd400080030046 0x16c05c4009800a 0x1e4c0798026802b 0x1f043ae880d0f56) (w 0x5c200bc0010032 0x21429781ab0a46 0x2e3c1d88ad90a22 0x29241fd803d0a56))) (q (q (w 0x9e10d89f906de 0x5423f8483002e 0xd402580210962 0x40048019000a) (w 0xc0e28052802b 0x2040d586c2802f 0x32544be869f0362 0x207c40687930a22)) (q (w 0x5c1b78027171e 0x8c242847f0906 0x8425880150006 0x6400380350436) (w 0x1e00280010012 0x1c05c805b1825 0x2400c8005006a 0x61400140058002)))) (q (q (q (w 0x264578c10800f 0x1400ac2570005 0x9e0c08002802f 0xfc19081e705d5) (w 0x9c00a4035800a 0x9c01a8016807b 0xc01180050042 0x5e6be8af4800b)) (q (w 0x2fbc5848b9900dd 0xd6002800300c6 0x6b2025c30f02c5 0x474425404f84a6) (w 0x1408f833901ae 0x22aa02dc02f00a7 0x111c00981c304ee 0x23741258057034a))) (q (q (w 0x13a02ec0050376 0x8c00285a9052e 0x72027c0210006 0x24029801b027e) (w 0x40128005023e 0x174192805b009e 0x1400180390046 0xb646ad40098042)) (q (w 0x6c00282d48037 0x7600180230496 0x3403184ef1731 0x1e4a006c0050006) (w 0x1e0439687910b1a 0x98c39d8278809f 0xa8c0e780850326 0x27840238be7182a)))))))) (q (q (q (q (w 0x9400280f312fa 0xadc15d833b0002 0xbc04f8153009e 0x6c192801d001a) (w 0x8c12580090062 0x1408f80030072 0x22bc63840098042 0x3cc014897c801b)) (q (w 0x1eba006c025001a 0x133c091886f130a 0x23c617825d048a 0x13c41f98bc3013e) (w 0x172c2ff822b00ae 0x94002824d122a 0x8400083b3005a 0x6ec5d488dd1afa))) (q (q (w 0x5a00dc0030046 0x84001802309e6 0x20a45e58702802f 0x5c04f886f0f5e) (w 0xb402e801b1572 0x401280030046 0x73200bc0090042 0x13445b5850b07e6)) (q (w 0x240bf800c8037 0x3600b80030002 0x9140a48059099d 0x23745b582770026) (w 0x4f41d982ab0cee 0x416c81010376 0x840018023000a 0x16400d84ce802f)))) (q (q (w 0x2b240de8249011e 0x372c0358c7d13a6 0x9344ba85c9021a 0x8c00080510ab6) (w 0x6e00280210006 0x37240f08bf502d9 0xcc0e88337056e 0xc011821101e6)) (w 0x2ae428584e10c22 0x76010809f000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,215),(1,152),(2,115),(3,1581201),(4,127006479433884),(5,1058470171944444042),(6,136354945564858),(8,1035933479895228518),(10,120409476776092),(11,136904701304989),(12,14362787926),(13,9187564043224166408336),(14,23021427557448894568742689401612705987974358638647),(15,8120885270),(16,218),(17,1425561),(18,14362820694),(19,1581213),(21,614087777147908495059185844246),(23,1135012671697158205),(24,75264303281177232946880626),(26,1139547610426130589),(27,37783138171015414153928774),(28,986390583445758096),(29,1035927979517853783),(30,14698422458),(31,1581239),(32,15089837520495373991959),(33,139102583791803),(34,1117024663345430617),(36,819734303931555894),(37,2535598340524442599377112110948386),(38,1085463724376645670),(42,129204361502859),(48,1035927976699158551),(51,71032472414033342697488407),(52,131954280898624),(72,1035927975759634514),(74,616563659883116681634249392217),(75,1837523629521952844),(76,4206321569051258929174),(77,120409006768272),(78,100609676501021),(79,16913227900),(92,5906292758),(108,9187577558970112614550),(118,630798),(138,7158165463548002771082),(142,4362559517),(143,105563586183232),(148,307039356319764441765379637276),(175,1062951228294660161),(186,132506923229359),(224,100065222246415),(269,15435751459),(276,7158178972145177116786),(285,102816081961015),(289,134705409581170),(314,102816619585650),(315,100617327632498),(327,76171181937670413842776118),(332,37480390162240046914650140),(363,138555109695602),(398,9335174029561080250482),(402,107214867447922),(405,1139547610090717298),(415,6899906522572792053874),(416,102816619380850),(437,9187564043224099520687),(596,102816082436238),(764,130303940485159),(819,1135043456009371735),(842,15705358563),(861,124804368777350),(884,139103993299101),(951,986391134678147211),(1072,828762948495417479),(1079,8120885328),(1085,8121000024),(1111,1117010367546597430),(1113,1121496924475826326),(1136,1117025214578606256),(1145,12550815898),(1183,925784),(1208,117660294799507),(1258,180241),(1261,48384350666807),(1262,129204361502862),(1344,56630755123282),(1371,5838921745),(1372,16107307089),(1411,102816082436235),(1413,136355548954712),(1458,8389263389),(1460,12415672380),(1559,824256600088977543),(1570,1139547061341700271),(1572,139103993348271),(1609,307039356319764441215623823388),(1681,66195846802871445708161179),(1733,1058470171944280203),(1737,991305),(1778,1117010367815032890),(1784,136349106503695),(1791,16107307096),(1825,1117025214511497391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2082629 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x120c00e8ab70ddd 0x37fc147847d08fe 0xc400080250036 0xc9401a80030046) (w 0x840048005002e 0x24001817f001a 0x454105815e8013 0x1aec26282770c96)) (q (w 0x1541a98587011a 0x7ac62485a313ba 0x8c0028039023e 0x1ba2006c0210006) (w 0x36010800d09e6 0x5e43789d50e05 0x4c13b8b690229 0xbc4ee8055011a))) (q (q (w 0xc0118039023e 0x1400682d70042 0x11846f883ee801b 0x5e00b850d10de) (w 0xc0118e431572 0x5fc0048001004a 0x19a006c003001a 0x1d84015401b81e6)) (q (w 0x12c4002801d803e 0x6c0108001004a 0x240008025000a 0x262006c021001a) (w 0x144ea86fb0dce 0x401280210962 0x9dc08a401f8012 0x218400280550026)))) (q (q (q (w 0xc16c80230006 0xd4c007800a8053 0x3641218d8a8017 0x22cc13b81750026) (w 0x2184010800b000a 0x3e001802305b2 0xa400780db003d 0x2e010800b001a)) (q (w 0x12c400180950171 0x2c00d8009001a 0x140108001004a 0x311401b809e8017) (w 0x1be4381836f090a 0x8c00283fd0df6 0x5c55c84b10006 0x2400080250042))) (q (q (w 0x3e0048010801b 0x94c47085f90099 0xa62008c001004a 0x208c1fd804b013a) (w 0x121402288110f8a 0xdbc10d84b11bca 0x40078011004a 0x2c010800d000a)) (q (w 0x4e00180230012 0x10fc01b809d0251 0x364c1fa80690f56 0x142449f8a8110f6) (w 0x440098b0b0a1a 0x8401284b106de 0x24002800f0002 0x3600680030046))))) (q (q (q (q (w 0xdc6c983f51925 0x47428685090122 0x1e04457879706de 0x3cc03087830f1a) (w 0x942588005003a 0x3400480010042 0x18bc23e8036801b 0x148418e8547013e)) (q (w 0x68c29a804d0a66 0xdbc04c80db0562 0x12c4011821b001e 0xc16c8001004a) (w 0x340048021000a 0x276c3c68036801f 0xcac04f80b908c6 0xc04a8091082a))) (q (q (w 0x1a5401284b1000a 0x840058001001e 0xcfa004c00d0012 0x25c41a0400b800a) (w 0x9d43b78c2f0016 0xc01180050002 0x7040bd400b8042 0xc11d8022801b)) (q (w 0x3e000800b0032 0x36004800b001a 0x234691822911e5 0x79c58384a90496) (w 0x840018023000a 0x3c0058787000b 0x25a006c009001a 0xff4076850d0082)))) (q (q (q (w 0x1d2c3c686eb0382 0x3cc3c3800501e6 0x40058019001a 0x5401040058012) (w 0x1c0024009800a 0x240218667000f 0xfc0008019004e 0x3c3964009800a)) (q (w 0x2ae4021809f16ca 0xb6c0c2836b0136 0xc01180270012 0x4002803f0042) (w 0x1401e80208013 0x8ec024803a8017 0x8c004800b000e 0x1401f80190006))) (w 0x2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h39 h48 h55 h59 h61 h64 h79 h80 h84 h86 h95 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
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
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4129,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u86 (R u82 Z1108 82) 86),(R u48 Z2025 48),Z2992⟩,⟨(R u39 (R u15 Z315 15) 39),(R (R Z1286 u81 81) u90 90),Z2226,Z3525⟩,⟨Z554,(R (R Z1496 u95 95) u125 125),(R u127 (R u111 Z2420 111) 127),Z3915⟩,⟨(R u80 Z815 80),(R Z1798 u103 103),Z2745,Z4034⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4159,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2080,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u80 Z381 80),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2259,Z3641⟩,⟨Z615,(R u86 Z1528 86),(R u34 (R u18 Z2551 18) 34),Z3936⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1839 98),Z2787,Z4054⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1199,(R u34 Z2125 34),Z3220⟩,⟨(R u65 Z440 65),Z1402,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3774⟩,⟨Z643,(R (R Z1654 u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3957⟩,⟨(R (R Z964 u81 81) u84 84),Z1905,Z2898,Z4075⟩⟩,⟨⟨Z244,Z1239,Z2179,Z3359⟩,⟨(R u15 Z517 15),(R (R Z1444 u84 84) u90 90),(R u48 Z2343 48),Z3868⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1735 98),Z2690,Z4013⟩,⟨Z1043,Z1955,Z2948,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 (R u82 Z1115 82) 86),Z2053,(R (R Z3013 u90 90) u114 114)⟩,⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1299 18),Z2231,Z3559⟩,⟨Z575,Z1500,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3920⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z4039⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1167,Z2089,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u80 Z396 80),Z1381,(R Z2271 u112 112),Z3661⟩,⟨(R u15 Z621 15),(R u86 Z1535 86),Z2594,Z3941⟩,⟨Z926,(R u39 Z1854 39),(R u86 Z2794 86),Z4060⟩⟩,⟨⟨(R u1 Z206 1),(R u86 Z1210 86),(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z449 65),Z1407,Z2309,Z3800⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),Z2652,Z3981⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z4081⟩⟩,⟨⟨(R u86 Z287 86),Z1251,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3488⟩,⟨(R u15 Z524 15),Z1453,Z2354,Z3900⟩,⟨Z706,Z1746,(R (R Z2699 u84 84) u114 114),Z4019⟩,⟨(R u86 Z1052 86),(R u39 Z1971 39),(R (R Z2961 u123 123) u125 125),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u86 Z1126 86),(R (R Z2061 u103 103) u112 112),Z3071⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1306 18),(R u48 Z2240 48),Z3585⟩,⟨(R u80 Z592 80),Z1507,Z2499,Z3925⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1814 34),Z2761,Z4045⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1180 u95 95) u119 119),Z2106,(R Z3123 u128 128)⟩,⟨(R u1 Z411 1),(R (R Z1392 u95 95) u123 123),Z2276,Z3703⟩,⟨Z628,Z1542,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3946⟩,⟨Z937,(R u39 Z1868 39),Z2872,Z4064⟩⟩,⟨⟨(R u65 Z225 65),Z1217,(R u98 Z2152 98),Z3318⟩,⟨(R Z484 u2 2),Z1418,Z2329,Z3816⟩,⟨(R Z665 u79 79),(R u98 (R u65 Z1694 65) 98),Z2656,Z3990⟩,⟨(R u18 Z981 18),(R u34 Z1923 34),Z2912,Z4089⟩⟩,⟨⟨Z300,Z1260,(R u111 Z2201 111),Z3495⟩,⟨(R u15 Z530 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2364,Z3904⟩,⟨Z722,(R u39 Z1764 39),Z2719,Z4024⟩,⟨(R u86 Z1059 86),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2966,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4155,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1135,Z2067,Z3091⟩,⟨Z363,Z1349,Z2252,Z3633⟩,⟨(R u80 Z604 80),Z1516,Z2525,Z3930⟩,⟨(R u18 Z887 18),(R u98 Z1828 98),(R Z2779 u22 22),Z4049⟩⟩,⟨⟨(R Z165 u2 2),Z1189,Z2115,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z423 1),Z1398,Z2294,Z3745⟩,⟨(R u15 Z633 15),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2624,Z3951⟩,⟨Z960,Z1898,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4069⟩⟩,⟨⟨(R u65 Z233 65),(R u86 Z1224 86),(R u98 Z2163 98),Z3325⟩,⟨(R (R Z510 u66 66) u90 90),Z1430,(R u48 Z2333 48),Z3848⟩,⟨(R Z670 u79 79),(R u34 (R Z1729 u2 2) 34),Z2673,Z4005⟩,⟨Z1023,(R u98 Z1942 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4094⟩⟩,⟨⟨(R u15 Z308 15),Z1280,(R u111 Z2214 111),Z3505⟩,⟨Z542,Z1479,(R Z2376 u112 112),Z3910⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1781,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4030⟩,⟨Z1069,(R u48 (R u39 Z2016 39) 48),Z2972,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4130,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u86 (R u82 Z1109 82) 86),(R u48 Z2028 48),Z2994⟩,⟨(R u15 Z317 15),(R u18 Z1290 18),(R u48 Z2228 48),Z3545⟩,⟨Z558,(R (R Z1497 u95 95) u125 125),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3916⟩,⟨(R u80 Z817 80),Z1799,(R (R Z2747 u119 119) u125 125),Z4035⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2083,Z3111⟩,⟨(R u80 Z384 80),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2265,Z3642⟩,⟨Z618,Z1529,(R u34 (R u18 Z2557 18) 34),Z3937⟩,⟨Z917,(R u98 Z1841 98),(R u86 Z2788 86),Z4055⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1200,(R u34 Z2128 34),Z3222⟩,⟨(R u65 Z443 65),Z1403,(R u111 Z2303 111),Z3793⟩,⟨Z650,Z1659,(R (R Z2645 u119 119) u123 123),Z3958⟩,⟨(R (R Z965 u81 81) u84 84),(R u34 Z1906 34),Z2901,Z4076⟩⟩,⟨⟨Z275,Z1242,Z2185,Z3412⟩,⟨(R u15 Z518 15),(R (R Z1446 u84 84) u90 90),(R u48 Z2344 48),Z3895⟩,⟨(R u80 Z698 80),(R u98 Z1736 98),(R (R Z2695 u84 84) u114 114),Z4015⟩,⟨(R Z1044 u22 22),(R u39 Z1959 39),Z2958,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4143,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u86 (R u82 Z1119 82) 86),Z2056,(R (R Z3015 u90 90) u114 114)⟩,⟨Z329,(R u18 Z1302 18),Z2233,Z3560⟩,⟨(R (R Z586 u16 16) u140 140),Z1501,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3922⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u34 Z1810 34),Z2753,Z4040⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1176 u95 95),Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u80 Z397 80),(R Z1388 u95 95),(R Z2272 u112 112),Z3665⟩,⟨(R u15 Z622 15),Z1536,Z2597,Z3943⟩,⟨Z934,(R u39 Z1855 39),(R u86 Z2795 86),Z4061⟩⟩,⟨⟨(R u1 Z207 1),(R u86 Z1211 86),(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1411,(R u111 Z2313 111),Z3810⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),Z2653,Z3983⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z4082⟩⟩,⟨⟨(R u86 Z289 86),Z1254,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3489⟩,⟨(R u15 Z525 15),Z1455,Z2361,Z3901⟩,⟨(R u80 Z711 80),(R u39 Z1751 39),Z2700,Z4020⟩,⟨(R u86 Z1053 86),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R Z2963 u125 125),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4151,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1129,(R (R Z2062 u103 103) u112 112),Z3085⟩,⟨(R (R Z351 u79 79) u103 103),Z1341,(R u48 Z2241 48),Z3602⟩,⟨(R u80 Z597 80),Z1510,Z2511,Z3926⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1824 u164 164),Z2767,Z4046⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1181 u95 95) u119 119),Z2109,Z3177⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),Z2281,Z3704⟩,⟨(R u15 Z630 15),(R u86 Z1546 86),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3947⟩,⟨Z938,Z1877,Z2875,Z4065⟩⟩,⟨⟨(R u65 Z227 65),Z1218,(R u98 Z2154 98),Z3319⟩,⟨Z486,Z1420,(R u48 Z2330 48),Z3817⟩,⟨(R Z666 u79 79),(R u98 (R u65 Z1695 65) 98),Z2665,Z3995⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),Z2922,Z4091⟩⟩,⟨⟨(R u15 Z302 15),Z1273,(R u111 Z2203 111),Z3496⟩,⟨(R u15 Z531 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2365,Z3905⟩,⟨(R u15 Z735 15),(R u39 Z1765 39),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4026⟩,⟨Z1063,Z2011,Z2968,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1141,Z2070,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R (R Z375 u16 16) u136 136),Z1355,Z2253,Z3635⟩,⟨Z607,Z1519,(R (R Z2537 u81 81) u114 114),Z3932⟩,⟨(R u18 Z891 18),(R u98 Z1829 98),Z2781,Z4050⟩⟩,⟨⟨Z172,Z1190,Z2117,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z424 1),Z1399,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3756⟩,⟨(R u15 Z634 15),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2630,Z3953⟩,⟨Z961,(R Z1900 u103 103),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4071⟩⟩,⟨⟨(R u65 Z237 65),Z1228,Z2170,Z3327⟩,⟨Z512,Z1439,Z2339,Z3849⟩,⟨Z671,(R u98 Z1730 98),Z2678,Z4007⟩,⟨Z1037,(R u98 Z1943 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4095⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1282 u81 81) u90 90),(R Z2220 u123 123),Z3506⟩,⟨Z546,Z1481,(R Z2377 u112 112),Z3912⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1792,Z2732,Z4031⟩,⟨(R Z1075 u81 81),(R u48 (R u39 Z2019 39) 48),Z2989,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4131,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 (R u82 Z1113 82) 86),(R u48 Z2029 48),Z2997⟩,⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1293 18),(R u48 Z2229 48),Z3547⟩,⟨(R Z559 u79 79),(R Z1498 u125 125),(R u48 Z2446 48),Z3917⟩,⟨(R u80 Z820 80),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z4036⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4161,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2086,Z3112⟩,⟨(R u80 Z388 80),Z1369,Z2269,Z3644⟩,⟨(R u15 Z619 15),Z1530,(R u34 (R u18 Z2560 18) 34),Z3938⟩,⟨Z922,Z1850,(R u86 Z2789 86),Z4057⟩⟩,⟨⟨Z194,Z1202,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z446 65),Z1404,(R u111 Z2304 111),Z3794⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3959⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z1910 34),Z2904,Z4077⟩⟩,⟨⟨(R u86 Z281 86),Z1247,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3424⟩,⟨(R u15 Z519 15),Z1447,(R u48 Z2345 48),Z3896⟩,⟨(R u80 Z700 80),(R u98 Z1739 98),(R (R Z2696 u84 84) u114 114),Z4017⟩,⟨(R Z1046 u22 22),(R u39 Z1962 39),(R (R Z2959 u123 123) u125 125),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4145,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u86 (R u82 Z1120 82) 86),(R (R Z2058 u103 103) u112 112),(R (R Z3016 u90 90) u114 114)⟩,⟨Z332,(R u18 Z1303 18),(R u48 Z2235 48),Z3561⟩,⟨(R (R Z588 u16 16) u140 140),Z1503,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3923⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u34 Z1811 34),Z2755,Z4042⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4165,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1177 u95 95) u119 119),Z2096,(R (R Z3120 u123 123) u128 128)⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),(R Z2274 u112 112),Z3670⟩,⟨Z624,(R u86 Z1540 86),Z2598,Z3944⟩,⟨Z935,(R u39 Z1866 39),(R u86 Z2799 86),Z4062⟩⟩,⟨⟨(R u1 Z211 1),(R u86 Z1212 86),(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨(R u65 Z452 65),Z1412,(R u111 Z2317 111),Z3811⟩,⟨Z663,(R u98 (R u65 Z1689 65) 98),Z2654,Z3985⟩,⟨(R u18 Z973 18),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128),Z4083⟩⟩,⟨⟨(R u86 Z293 86),Z1256,(R u111 Z2197 111),Z3491⟩,⟨Z528,Z1464,Z2362,Z3902⟩,⟨(R u80 Z712 80),(R u39 Z1752 39),Z2706,Z4021⟩,⟨(R u86 Z1057 86),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z2964 u123 123) u125 125),Z4116⟩⟩⟩,⟨⟨⟨⟨Z88,Z4153,Z88,Z88⟩,Z1130,Z2064,Z3086⟩,⟨(R (R Z352 u79 79) u103 103),Z1343,(R u48 Z2242 48),Z3613⟩,⟨(R u80 Z598 80),Z1512,Z2512,Z3927⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R Z2776 u22 22),Z4047⟩⟩,⟨⟨(R u65 Z130 65),Z1182,Z2112,Z3194⟩,⟨(R u1 Z420 1),Z1394,Z2283,Z3706⟩,⟨(R u15 Z631 15),Z1606,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3948⟩,⟨Z940,Z1886,Z2878,Z4066⟩⟩,⟨⟨(R u65 Z231 65),(R u86 Z1222 86),(R u98 Z2157 98),Z3321⟩,⟨Z498,Z1426,(R u48 Z2331 48),Z3823⟩,⟨(R Z667 u79 79),(R u34 Z1721 34),Z2670,Z3997⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4092⟩⟩,⟨⟨(R u15 Z305 15),Z1274,(R u111 Z2207 111),Z3498⟩,⟨Z536,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2374,Z3907⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1770,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4028⟩,⟨Z1064,(R u48 (R u39 Z2013 39) 48),Z2969,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4157,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1150 u31 31) u151 151),Z2076,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R (R Z377 u16 16) u136 136),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2257,Z3637⟩,⟨(R u80 Z608 80),(R Z1525 u22 22),(R (R Z2538 u81 81) u114 114),Z3934⟩,⟨(R u18 Z893 18),(R u98 Z1836 98),Z2782,Z4051⟩⟩,⟨⟨Z185,Z1191,(R u34 Z2119 34),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z426 1),Z1400,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3765⟩,⟨Z637,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2636,Z3955⟩,⟨Z962,(R Z1901 u103 103),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4073⟩⟩,⟨⟨(R u65 Z238 65),Z1235,Z2172,Z3328⟩,⟨(R u15 Z513 15),(R (R Z1441 u84 84) u90 90),(R u48 Z2341 48),Z3854⟩,⟨Z681,(R u98 Z1731 98),Z2679,Z4009⟩,⟨Z1038,(R u98 Z1944 98),Z2946,Z4096⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1283 u81 81) u90 90),Z2223,Z3521⟩,⟨Z547,Z1490,(R Z2378 u112 112),Z3913⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R Z1794 u103 103),Z2733,Z4032⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u48 (R u39 Z2020 39) 48),Z2990,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 (R u82 Z1114 82) 86),(R u48 Z2031 48),Z3003⟩,⟨(R u39 Z319 39),(R u18 Z1297 18),(R u48 Z2230 48),Z3553⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3918⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z4037⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1161,Z2088,Z3113⟩,⟨(R u80 Z394 80),Z1370,(R Z2270 u112 112),Z3651⟩,⟨(R u15 Z620 15),(R u86 Z1534 86),(R u34 (R u18 Z2561 18) 34),Z3939⟩,⟨Z924,Z1852,Z2793,Z4059⟩⟩,⟨⟨(R u1 Z205 1),(R Z1205 u22 22),(R u34 Z2132 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z447 65),Z1406,(R u111 Z2306 111),Z3799⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z2647,Z3960⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z4078⟩⟩,⟨⟨(R u86 Z283 86),Z1248,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3445⟩,⟨Z522,Z1452,Z2348,Z3898⟩,⟨(R u80 Z701 80),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2697 u84 84) u114 114),Z4018⟩,⟨(R u86 Z1051 86),(R u39 Z1965 39),(R (R Z2960 u123 123) u125 125),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4147,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u86 (R u82 Z1121 82) 86),(R (R Z2059 u103 103) u112 112),(R (R Z3017 u90 90) u114 114)⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1305 18),(R u48 Z2236 48),Z3582⟩,⟨(R (R Z590 u16 16) u140 140),Z1504,Z2488,Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2756,Z4044⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1179 u95 95) u119 119),Z2102,(R (R Z3122 u123 123) u128 128)⟩,⟨Z406,(R (R Z1390 u95 95) u123 123),(R Z2275 u112 112),Z3697⟩,⟨Z626,(R u86 Z1541 86),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3945⟩,⟨Z936,(R u39 Z1867 39),Z2859,Z4063⟩⟩,⟨⟨(R u1 Z212 1),Z1216,(R u98 Z2151 98),Z3317⟩,⟨Z455,Z1413,(R Z2327 u125 125),Z3813⟩,⟨Z664,(R u98 (R u65 Z1692 65) 98),Z2655,Z3987⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R Z2911 u128 128),Z4084⟩⟩,⟨⟨(R Z295 u66 66),Z1259,Z2198,Z3493⟩,⟨(R u15 Z529 15),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2363,Z3903⟩,⟨(R u80 Z713 80),(R u39 Z1763 39),Z2707,Z4023⟩,⟨(R u86 Z1058 86),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2965,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4154,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1132,Z2065,Z3087⟩,⟨Z353,Z1344,Z2247,Z3632⟩,⟨(R u80 Z603 80),Z1513,Z2513,Z3929⟩,⟨(R u18 Z885 18),(R u98 Z1827 98),(R Z2778 u22 22),Z4048⟩⟩,⟨⟨Z139,Z1187,Z2114,Z3196⟩,⟨(R u1 Z421 1),Z1395,Z2285,Z3726⟩,⟨(R u15 Z632 15),Z1617,Z2623,Z3950⟩,⟨Z941,Z1888,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4068⟩⟩,⟨⟨(R u65 Z232 65),(R u86 Z1223 86),(R u98 Z2160 98),Z3323⟩,⟨(R (R Z509 u66 66) u90 90),Z1427,(R u48 Z2332 48),Z3847⟩,⟨(R Z668 u79 79),(R u34 Z1724 34),Z2671,Z4001⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4093⟩⟩,⟨⟨(R u39 Z307 39),Z1277,(R u111 Z2209 111),Z3503⟩,⟨Z541,Z1478,Z2375,Z3908⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1780,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4029⟩,⟨Z1065,(R u39 Z2014 39),Z2971,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4158,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2077,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R (R Z378 u16 16) u136 136),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2258,Z3639⟩,⟨(R u80 Z610 80),(R Z1526 u22 22),(R (R Z2539 u81 81) u114 114),Z3935⟩,⟨(R u18 Z898 18),(R u98 Z1837 98),(R u86 Z2783 86),Z4052⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1192,(R u34 Z2122 34),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z434 65),Z1401,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3773⟩,⟨Z638,(R u80 Z1649 80),(R (R Z2641 u119 119) u123 123),Z3956⟩,⟨Z963,(R Z1904 u103 103),Z2897,Z4074⟩⟩,⟨⟨(R u65 Z239 65),Z1236,Z2174,Z3352⟩,⟨Z515,(R (R Z1442 u84 84) u90 90),(R u48 Z2342 48),Z3866⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1732 98),Z2681,Z4011⟩,⟨Z1039,(R u98 Z1948 98),Z2947,Z4097⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1285 u81 81) u90 90),(R u48 Z2224 48),Z3524⟩,⟨Z548,(R (R Z1495 u95 95) u125 125),(R Z2379 u112 112),Z3914⟩,⟨(R u80 Z814 80),(R Z1795 u103 103),Z2736,Z4033⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u39 Z2021 39),Z2991,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
