import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2575694 : Store4 := (node (node (node (node (node (lf 90119) (lf 25841409253391) (lf 12470404365078690807826) (lf 3342709)) (node (lf 122887) (lf 12416622771) (lf 827491) (lf 14630469667)) (node (lf 3959644171) (lf 33539064422427) (lf 1925351) (lf 14631329882)) (node (lf 127005875314855) (lf 1630403) (lf 3326211) (lf 127005875314855))) (node (node (lf 4764852231) (lf 3288719401) (lf 14295916693) (lf 138548129792016)) (node (lf 10403094675) (lf 30239925518358) (lf 15638257891) (lf 11677491246)) (node (lf 12684861595) (lf 1548349) (lf 133605898215603) (lf 128657222615126)) (node (lf 15637749927) (lf 6912925767) (lf 3162411) (lf 15637749927))) (node (node (lf 110511187435657) (lf 1466419) (lf 991305) (lf 133051108442136)) (node (lf 5838675991) (lf 66524279136297) (lf 108807751456828358694338600) (lf 12214640694)) (node (lf 352291) (lf 95509714830349899516968988) (lf 139104933028053) (lf 16242221170)) (node (lf 90068884478223274941366282) (lf 15638077641) (lf 3178821) (lf 90068884478223274941366282))) (node (node (lf 86321394720907) (lf 102816619585683) (lf 745501) (lf 128653330300956)) (node (lf 963853893275631750) (lf 136902151184567) (lf 15772442827) (lf 136351925076026)) (node (lf 1876149) (lf 139100905906333) (lf 8389566573) (lf 1876149)) (node (lf 7315234859) (lf 630859) (lf 3211609) (lf 7315234859)))) (node (node (node (lf 1335431) (lf 25841342136334) (lf 133605092925651) (lf 83572547584016)) (node (lf 96216999387271) (lf 12685090997) (lf 1876195) (lf 15436374118)) (node (lf 85232590957988797898440714) (lf 32989308665882) (lf 7315726385) (lf 15436636262)) (node (lf 8486285992611741450374) (lf 1459221259950293058) (lf 3211543) (lf 8486285992611741450374))) (node (node (lf 10134560903) (lf 4362477613) (lf 47834326425623) (lf 95667712540696)) (node (lf 12013723795) (lf 100617327796375) (lf 15504007367) (lf 11677769774)) (node (lf 1745010702) (lf 68723839311931) (lf 133605831098546) (lf 14630559834)) (node (lf 15637881001) (lf 127008023060679) (lf 3326251) (lf 15637881001))) (node (node (lf 1812062219) (lf 32439284424723) (lf 1549304248285069336) (lf 10940022812)) (node (lf 3691175943) (lf 66524279119897) (lf 1925227) (lf 133053121708086)) (node (lf 1400995) (lf 139101174472891) (lf 9298262528114529304756) (lf 16913309820)) (node (lf 102815948431499) (lf 7181279307) (lf 3342661) (lf 102815948431499))) (node (node (lf 918828891648401546) (lf 6863008549520194945170) (lf 1024029) (lf 11677319203)) (node (lf 1253401) (lf 106115288703129) (lf 1941613) (lf 117660629778496)) (node (lf 56628003282983) (lf 1581121) (lf 139104597409980) (lf 56628003282983)) (node (lf 11879686315) (lf 13758980237) (lf 3162467) (lf 11879686315)))) (node (node (node (lf 1597579) (lf 11745452199) (lf 120410953375891) (lf 102264245534736)) (node (lf 7674638247921714299016) (lf 1499191) (lf 1892455) (lf 16241680498)) (node (lf 120407060603019) (lf 103916399648923) (lf 852016) (lf 16241942642)) (node (lf 7046766631) (lf 1745097) (lf 3227941) (lf 7046766631))) (node (node (lf 13355835527) (lf 106114751783085) (lf 14430126230) (lf 10201096216)) (node (lf 14161436819) (lf 101167352037526) (lf 1908841) (lf 133052584837166)) (node (lf 1745010702) (lf 68723570860077) (lf 68727329415221) (lf 133055537627226)) (node (lf 32438747504683) (lf 1035937878814244998) (lf 3309875) (lf 32438747504683))) (node (node (lf 5033385995) (lf 92484965266054652776169490) (lf 50033282596890) (lf 105563585773596)) (node (lf 100615582834835) (lf 94298575369917379513745432) (lf 59380809351242) (lf 13087752250)) (node (lf 1384611) (lf 139100906021037) (lf 8121032761) (lf 138553901154406)) (node (lf 129205167055019) (lf 58829979607051) (lf 3162443) (lf 129205167055019))) (node (node (lf 1140973575) (lf 8929061901273685835922) (lf 106993846205060452603936802) (lf 12482723875)) (node (lf 1946378259) (lf 136902151184553) (lf 68726792478765) (lf 126456722931776)) (node (lf 56628003266567) (lf 4362534960) (lf 139104597409980) (lf 56628003266567)) (node (lf 12685025453) (lf 606222) (lf 3342697) (lf 12685025453)))) (node (node (node (lf 1105927) (lf 35737416622125) (lf 8043744303020015894674) (lf 126453501706256)) (node (lf 5570224147) (lf 30239992635415) (lf 57181517660230) (lf 16912769148)) (node (lf 981870491076804746) (lf 103366643826858) (lf 63779392602162) (lf 119861129461846)) (node (lf 3837174995301750325256) (lf 1630279) (lf 3162407) (lf 3837174995301750325256))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 712777) (lf 10201374744)) (node (lf 1677910035) (lf 66524279136309) (lf 66527500755017) (lf 105565330604086)) (node (lf 12953264273) (lf 35738221912093) (lf 13724936103172250566708) (lf 15436914790)) (node (lf 58827831894059) (lf 860233) (lf 3178813) (lf 58827831894059))) (node (node (lf 13624270987) (lf 100617462112403) (lf 120410617757850) (lf 119857237147676)) (node (lf 118209782161559) (lf 101717107974297) (lf 15906726115) (lf 15369453626)) (node (lf 1482921) (lf 106115557073053) (lf 16712106168) (lf 136355683172466)) (node (lf 8633913990596238000266) (lf 129207314768011) (lf 3162451) (lf 8633913990596238000266))) (node (node (lf 3154255887) (lf 7852171315) (lf 8634112179769926238370) (lf 1597475)) (node (lf 32437539397651) (lf 9150449853405299277976) (lf 139104127639725) (lf 138551351017536)) (node (lf 88859811120682653817520134) (lf 581699) (lf 3227907) (lf 88859811120682653817520134)) (node (lf 15906218125) (lf 63228026216531) (lf 3342701) (lf 15906218125))))) (node (node (node (node (lf 9518817198302440800262) (lf 26391433527334) (lf 12470512451469747699730) (lf 3252619)) (node (lf 3154239495) (lf 12685058227) (lf 860261) (lf 14631067738)) (node (lf 6107127819) (lf 32439015923739) (lf 1925295) (lf 1876035)) (node (lf 100617059360903) (lf 1663171) (lf 3350935) (lf 100617059360903))) (node (node (lf 2617434119) (lf 35737416622097) (lf 16443416725) (lf 85772107743256)) (node (lf 12013707411) (lf 101717107957927) (lf 15638257863) (lf 13087653934)) (node (lf 846763051944411276) (lf 35738222026805) (lf 134156727894226) (lf 133055269191766)) (node (lf 12416589993) (lf 5839052807) (lf 3195179) (lf 12416589993))) (node (node (lf 900812294115631238) (lf 32439284441139) (lf 598041) (lf 136349643374616)) (node (lf 3691175955) (lf 66524279136281) (lf 136904835915945) (lf 15369420854)) (node (lf 417827) (lf 106115557187765) (lf 139104933028021) (lf 16643981413)) (node (lf 90068884532266470469812234) (lf 15638012041) (lf 3195205) (lf 90068884532266470469812234))) (node (node (lf 95117487743115) (lf 133603213631667) (lf 8389353501) (lf 133051376877596)) (node (lf 963870386017198226) (lf 101717107875993) (lf 15772442795) (lf 138550948364346)) (node (lf 1026919682631073954) (lf 7084401006900703232156) (lf 8389500989) (lf 1026919682631073954)) (node (lf 4094042157) (lf 893005) (lf 3244381) (lf 4094042157)))) (node (node (node (lf 1597575) (lf 97318524510375) (lf 118211795902611) (lf 85771570872336)) (node (lf 79174434898054) (lf 16443187381) (lf 1908965) (lf 15704342563)) (node (lf 102814874558611) (lf 32989308600346) (lf 884840) (lf 15704342595)) (node (lf 1384489) (lf 1679555) (lf 3244315) (lf 1384489))) (node (node (lf 13355786375) (lf 4362477609) (lf 47834259308566) (lf 100065759117336)) (node (lf 14161207443) (lf 828762948696850582) (lf 15504007335) (lf 15369355310)) (node (lf 213014) (lf 33539064504349) (lf 2007157) (lf 15369715802)) (node (lf 15637749897) (lf 118210990497927) (lf 3309873) (lf 15637749897))) (node (node (lf 2885804043) (lf 63225878470707) (lf 1794139) (lf 95667980976156)) (node (lf 5838659591) (lf 66524816023593) (lf 59930565173323) (lf 136351656640566)) (node (lf 1466531) (lf 103916399665309) (lf 9298276040562678857908) (lf 128658296356966)) (node (lf 129205167038635) (lf 7181393995) (lf 3162439) (lf 129205167038635))) (node (node (lf 918828892453707914) (lf 8929061901273753084066) (lf 1567320846086275100) (lf 11678277678)) (node (lf 1677910025) (lf 136902151184565) (lf 8389501035) (lf 119859653066816)) (node (lf 56628540153895) (lf 35738222010417) (lf 16980541628) (lf 56628540153895)) (node (lf 12684992683) (lf 15906480269) (lf 3309923) (lf 12684992683)))) (node (node (node (lf 1335443) (lf 11745452175) (lf 133605092909203) (lf 105562780467216)) (node (lf 1204243) (lf 31339772796967) (lf 57731273482311) (lf 16643981347)) (node (lf 120409073885339) (lf 103916399583387) (lf 1990771) (lf 16643981379)) (node (lf 3825606697) (lf 1745101) (lf 3260709) (lf 3825606697))) (node (node (lf 11208417415) (lf 97318524526737) (lf 118211594469526) (lf 13087473688)) (node (lf 954862087250813074) (lf 100617260679318) (lf 8121032807) (lf 136351119769646)) (node (lf 10537345169) (lf 68723570860061) (lf 68727597867061) (lf 136354072559706)) (node (lf 58827026571307) (lf 1646665) (lf 3326259) (lf 58827026571307))) (node (node (lf 5033517067) (lf 92487031301390908245950482) (lf 14698561738) (lf 10469531676)) (node (lf 118207768879251) (lf 94300641405253634983526424) (lf 59380809351210) (lf 117660227125306)) (node (lf 1417379) (lf 139100906021021) (lf 66528238960696) (lf 133056611369066)) (node (lf 129205167022219) (lf 99740291233316286277107722) (lf 3195211) (lf 129205167022219))) (node (node (lf 1140973575) (lf 1482805) (lf 106994141352965631956762658) (lf 12483584058)) (node (lf 1946378251) (lf 136902151184537) (lf 8389501005) (lf 128655746220096)) (node (lf 56628540137479) (lf 12953559225) (lf 3162371) (lf 56628540137479)) (node (lf 11879686285) (lf 573454) (lf 3178861) (lf 11879686285)))) (node (node (node (lf 1006706695) (lf 26941189365777) (lf 8929188018558074372242) (lf 128652524994576)) (node (lf 3422773267) (lf 30790016974886) (lf 57181517660198) (lf 100067235512366)) (node (lf 981886983751221386) (lf 103366643826842) (lf 63228495937586) (lf 14362124374)) (node (lf 11879653543) (lf 5839069255) (lf 3211559) (lf 11879653543))) (node (node (lf 9740205143287027277830) (lf 106114751766673) (lf 991319) (lf 15369175064)) (node (lf 30238247673875) (lf 35737953558569) (lf 66527500754985) (lf 13087719478)) (node (lf 10470228112) (lf 68723839311917) (lf 139104933028083) (lf 15704342629)) (node (lf 58827026554891) (lf 14027399367) (lf 3277117) (lf 58827026554891))) (node (node (lf 11476885643) (lf 133602945179827) (lf 120410617757850) (lf 10469810204)) (node (lf 118209782145171) (lf 136901614297269) (lf 15906726091) (lf 126456320278586)) (node (lf 1876137) (lf 139101174472877) (lf 136905574121656) (lf 138554706460786)) (node (lf 1417261) (lf 981896882577490058) (lf 3277139) (lf 1417261))) (node (node (lf 3154239499) (lf 4094107701) (lf 8929260084949279064226) (lf 1597603)) (node (lf 50031738724379) (lf 1531963) (lf 139104127393965) (lf 14362001475)) (node (lf 100617059377319) (lf 614467) (lf 3260675) (lf 100617059377319)) (node (lf 8707709976289488486540) (lf 50033618214931) (lf 3285391) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 26391433527310) (lf 12470512453668770955282) (lf 3187075)) (node (lf 385039) (lf 12148170901) (lf 893029) (lf 1876003)) (node (lf 6107389979) (lf 270248416591036442) (lf 1892527) (lf 1876163)) (node (lf 127005875364007) (lf 1728707) (lf 3211529) (lf 127005875364007))) (node (node (lf 4764917767) (lf 4362477615) (lf 1761367) (lf 10200834072)) (node (lf 14161191059) (lf 101717107957911) (lf 15638257831) (lf 117659421818926)) (node (lf 1812127759) (lf 35738222026797) (lf 134156727894194) (lf 136353804124246)) (node (lf 15637815465) (lf 6912794631) (lf 3244331) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 63225610018867) (lf 991257) (lf 138548666662936)) (node (lf 5838659603) (lf 35737953542169) (lf 136904835670185) (lf 126456051843126)) (node (lf 811043) (lf 106115557187757) (lf 139104664330421) (lf 16644874360)) (node (lf 102816082665643) (lf 1663051) (lf 3227973) (lf 102816082665643))) (node (node (lf 95118293049483) (lf 133602945163411) (lf 1024077) (lf 136349911810076)) (node (lf 963870386017198214) (lf 136901614297257) (lf 15772246187) (lf 12885450816)) (node (lf 1368103) (lf 9298010295745849426076) (lf 68727262249020) (lf 1368103)) (node (lf 7315267629) (lf 14027432139) (lf 3342685) (lf 7315267629)))) (node (node (node (lf 1204363) (lf 11879702699) (lf 133605361361107) (lf 95667175669776)) (node (lf 1187857) (lf 16443220149) (lf 1941733) (lf 15704809578)) (node (lf 120407060603027) (lf 32438948806682) (lf 7248609328) (lf 15705071722)) (node (lf 3288670247) (lf 1745091) (lf 3178789) (lf 3288670247))) (node (node (lf 10134610055) (lf 4362477585) (lf 118211661586583) (lf 102264782405656)) (node (lf 12013756563) (lf 101167352135846) (lf 15503777959) (lf 126455514972206)) (node (lf 213006) (lf 68723570860085) (lf 68727597867123) (lf 126458467762266)) (node (lf 8560118009301034123400) (lf 127008023044231) (lf 3162419) (lf 8560118009301034123400))) (node (node (lf 5033287691) (lf 63225610002451) (lf 6107586635) (lf 100066027552796)) (node (lf 5838921751) (lf 66524816023577) (lf 59930565173291) (lf 138550679928886)) (node (lf 1859747) (lf 139100906021045) (lf 2039929) (lf 133056342933606)) (node (lf 129204227498123) (lf 6107521035) (lf 3211591) (lf 129204227498123))) (node (node (lf 1171471) (lf 8929043885775664726162) (lf 1859683) (lf 12214255651)) (node (lf 828746454143238280) (lf 136901614280857) (lf 7315742797) (lf 12885729344)) (node (lf 30239724199943) (lf 4362567736) (lf 16980476092) (lf 30239724199943)) (node (lf 11611234445) (lf 5033746447) (lf 3342691) (lf 11611234445)))) (node (node (node (lf 1597587) (lf 792729753094504590) (lf 133605361344659) (lf 117657408552976)) (node (lf 1812127763) (lf 31339772796951) (lf 57731273482279) (lf 16644333688)) (node (lf 120409073868947) (lf 102816351084699) (lf 63779392733266) (lf 16644595832)) (node (lf 7046832169) (lf 1876181) (lf 3309861) (lf 7046832169))) (node (node (lf 13355901063) (lf 106114751783081) (lf 14430027926) (lf 117657945423896)) (node (lf 954862087519248530) (lf 1515577) (lf 7047274569) (lf 138550143057966)) (node (lf 12953297049) (lf 35738221977629) (lf 13724918087124272316468) (lf 138553095848026)) (node (lf 58827831877675) (lf 598087) (lf 3211577) (lf 58827831877675))) (node (node (lf 11476770955) (lf 92487031319405306755432466) (lf 14698561690) (lf 13087506460)) (node (lf 100615582834823) (lf 94300641436780481642561560) (lf 59380809154602) (lf 119859250413626)) (node (lf 1482915) (lf 106115557138589) (lf 16712106216) (lf 136355146301546)) (node (lf 6862972516324592599178) (lf 129207314784459) (lf 3244363) (lf 6862972516324592599178))) (node (node (lf 3154255887) (lf 3825639475) (lf 106994141370980030466244642) (lf 12885426211)) (node (lf 3959660571) (lf 136901614182553) (lf 8389500973) (lf 133053792796736)) (node (lf 88858040197222780681601030) (lf 12953526449) (lf 3187075) (lf 88858040197222780681601030)) (node (lf 15906250925) (lf 4966629390) (lf 3244397) (lf 15906250925)))) (node (node (node (lf 1543626759) (lf 3288719405) (lf 8929206032956583854226) (lf 133050571571216)) (node (lf 5570256915) (lf 30790016974870) (lf 57181517430822) (lf 102266258800686)) (node (lf 1286173) (lf 103366643761306) (lf 134706483716275) (lf 15369683030)) (node (lf 12416524455) (lf 6912811079) (lf 3309863) (lf 12416524455))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 712729) (lf 126454038577176)) (node (lf 1677910023) (lf 35737953558553) (lf 8121032777) (lf 117659958689846)) (node (lf 12886179992) (lf 68723839311901) (lf 136905641320629) (lf 15705350250)) (node (lf 58827831861259) (lf 15638012103) (lf 3309885) (lf 58827831861259))) (node (node (lf 13624369291) (lf 102816485367955) (lf 745549) (lf 15369207836)) (node (lf 118209782145159) (lf 106115288719529) (lf 15906726059) (lf 128655343566906)) (node (lf 1482925) (lf 139101174472861) (lf 16712007864) (lf 138555109113976)) (node (lf 3288703019) (lf 1053954476615417994) (lf 3293523) (lf 3288703019))) (node (node (lf 122891) (lf 7852204085) (lf 8929278099347788546210) (lf 14362001443)) (node (lf 3959644179) (lf 33539064487979) (lf 1135037413930598604) (lf 14362894422)) (node (lf 96218610196615) (lf 680003) (lf 3285391) (lf 96218610196615)) (node (lf 1433647) (lf 63227757748243) (lf 3178869) (lf 1433647))))) (node (node (node (node (lf 1204359) (lf 26391433494542) (lf 120410953392339) (lf 3219847)) (node (lf 96216999387275) (lf 16443154611) (lf 958565) (lf 15435874339)) (node (lf 50031738707979) (lf 32989308665898) (lf 15705358510) (lf 15435874371)) (node (lf 6715398561535624495238) (lf 1859779) (lf 3162391) (lf 6715398561535624495238))) (node (node (lf 4765048839) (lf 3288719377) (lf 5839052823) (lf 10939990040)) (node (lf 10403111059) (lf 101717107859607) (lf 128108608413863) (lf 119858445107246)) (node (lf 1745010702) (lf 35738222026781) (lf 134156727763122) (lf 138552827412566)) (node (lf 12416524425) (lf 98531217821732469624815622) (lf 3309867) (lf 12416524425))) (node (node (lf 1138699) (lf 63225878454323) (lf 8120770585) (lf 10469269532)) (node (lf 47832446984211) (lf 66524816023605) (lf 1049465172316979368) (lf 128655075131446)) (node (lf 1368227) (lf 106115557187741) (lf 9150688575524852891828) (lf 16912449637)) (node (lf 96218878664843) (lf 6107537483) (lf 3293509) (lf 96218878664843))) (node (node (lf 112711552966797) (lf 133603213598867) (lf 630813) (lf 138548935098396)) (node (lf 963870385950048390) (lf 136901614297241) (lf 1062978719843958954) (lf 13087801408)) (node (lf 30239724216359) (lf 9298023808193998979228) (lf 16980541676) (lf 30239724216359)) (node (lf 7315365933) (lf 15906480331) (lf 3318163) (lf 7315365933)))) (node (node (node (lf 1335435) (lf 11879702695) (lf 133605361377491) (lf 100065222246416)) (node (lf 26389420032008) (lf 16443154581) (lf 2007269) (lf 16241279011)) (node (lf 102814874558603) (lf 103916399648939) (lf 884784) (lf 16241279043)) (node (lf 3825541159) (lf 1679561) (lf 3195173) (lf 3825541159))) (node (node (lf 11208351879) (lf 91880723694654925561987088) (lf 14430126278) (lf 105563317338136)) (node (lf 14161240211) (lf 101167352135830) (lf 1044962122311188646) (lf 128654538260526)) (node (lf 180238) (lf 33539064438813) (lf 66528306159669) (lf 128657491050586)) (node (lf 1400875) (lf 1035945575462789314) (lf 3277107) (lf 1400875))) (node (node (lf 2885902347) (lf 63225878437907) (lf 6107521051) (lf 102265050841116)) (node (lf 84023517546404981246148614) (lf 66524279021593) (lf 58830516477995) (lf 105565599039546)) (node (lf 10773348927599370633250) (lf 103916399599773) (lf 8121131113) (lf 136354877866086)) (node (lf 102816082649227) (lf 7181262859) (lf 3293511) (lf 102816082649227))) (node (node (lf 1140973579) (lf 8929061900174174208146) (lf 63229100089443) (lf 12215148598)) (node (lf 1269787) (lf 106115288604825) (lf 7315742765) (lf 15369502784)) (node (lf 56628540203047) (lf 4362567728) (lf 139104597409980) (lf 56628540203047)) (node (lf 15906218155) (lf 606278) (lf 3309929) (lf 15906218155)))) (node (node (node (lf 873787397950750854) (lf 1450033) (lf 8929206034056162730178) (lf 119856431841296)) (node (lf 3422740499) (lf 31339772698647) (lf 56631493189671) (lf 16912449571)) (node (lf 120409073868939) (lf 846779546229620890) (lf 63779392733234) (lf 16913031292)) (node (lf 7046897705) (lf 1026937276964864194) (lf 3326245) (lf 7046897705))) (node (node (lf 13356032135) (lf 97318524493969) (lf 118211594469526) (lf 119856968712216)) (node (lf 1237015) (lf 35737953558581) (lf 7047274537) (lf 102266795671606)) (node (lf 12953297041) (lf 68723839311925) (lf 13724936101522781798452) (lf 15435874405)) (node (lf 32438747488267) (lf 7047028807) (lf 3277113) (lf 32438747488267))) (node (node (lf 10403045515) (lf 102816619602099) (lf 14698496154) (lf 117658213859356)) (node (lf 118207768879239) (lf 106115288719541) (lf 58830449360938) (lf 12483076154)) (node (lf 1417385) (lf 139101174472885) (lf 136905574121656) (lf 138554169589866)) (node (lf 8633859947400709554314) (lf 120410282221707) (lf 3342667) (lf 8633859947400709554314))) (node (node (lf 139279) (lf 4094074931) (lf 133606435250403) (lf 12886237248)) (node (lf 6107144219) (lf 9150418326558640242840) (lf 110016824868412175078228012) (lf 136352327729216)) (node (lf 88859811084653856798556166) (lf 106115490054320) (lf 3195139) (lf 88859811084653856798556166)) (node (lf 15906349229) (lf 1728595) (lf 3309933) (lf 15906349229)))) (node (node (node (lf 2617368583) (lf 35737416622121) (lf 16443416787) (lf 136349106503696)) (node (lf 5570453523) (lf 30790016876566) (lf 56631426072614) (lf 105564793733166)) (node (lf 10537361549) (lf 102816283967642) (lf 134706483585203) (lf 126458199326806)) (node (lf 11342766217) (lf 56629748359175) (lf 3326247) (lf 11342766217))) (node (node (lf 92919001391241) (lf 797232803100295312) (lf 8120885273) (lf 128653061865496)) (node (lf 3691192343) (lf 66524816023607) (lf 8121032745) (lf 119858981978166)) (node (lf 319523) (lf 95509714816837451367415836) (lf 139104664576181) (lf 16241279077)) (node (lf 90067113590792198824411146) (lf 13490512009) (lf 3350935) (lf 90067113590792198824411146))) (node (node (lf 13624500363) (lf 133603213615283) (lf 1024091) (lf 126454307012636)) (node (lf 819738705199775878) (lf 106115288719513) (lf 130307900137643) (lf 133053390143546)) (node (lf 1876141) (lf 139100905971869) (lf 2072701) (lf 1876141)) (node (lf 4094009387) (lf 1679437) (lf 3342675) (lf 4094009387))) (node (node (lf 3154239495) (lf 7852236853) (lf 1876069) (lf 14362632278)) (node (lf 6107127827) (lf 33539064487963) (lf 1067481769849749676) (lf 14630469699)) (node (lf 100616656707719) (lf 811075) (lf 3293443) (lf 100616656707719)) (node (lf 26941189316623) (lf 63228026183699) (lf 3309941) (lf 26941189316623))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13da3afc40f085d 0x8b434f4761890a 0x8943094763844e 0x13da306c7630c1a) (w 0x1214285851103ca 0xde41bf84988ec7 0x4fc0a2849a8ecb 0x1da6116861e8ecf)) (q (w 0x18f23b5c0750409 0x1dbe259876d888a 0x1b843b8c1050255 0x29c18d47738e66) (w 0x1db63b6874e8eeb 0x1dde39681050db5 0x53c2e385e70b29 0x67415747798712))) (q (q (w 0x1df615a82ae8ef7 0x14423bfc40f08a5 0x41409647818966 0x171430185f48f07) (w 0x80a27bc38909ee 0x98c18c45f582de 0x1e1e11283708f0b 0x1e261b683270cb1)) (q (w 0x10d23c5c0b7055d 0x6e4102478d81ae 0x1b4c21d86e08f1f 0x1e4e2a885108f23) (w 0x99c00b479586e2 0x18142d647978296 0x16b60a782530b1a 0x152a3ccc2bf0535)))) (q (q (q (w 0xcb42b2479b8516 0x12fc286479d8a66 0xeec21a479f8442 0x1e8e25684348f43) (w 0x9a23d2c0bf025d 0xca41b647a78502 0x1be41a386e28f53 0x1eb617481628f57)) (q (w 0x1eac1ae83530d9d 0x1bf433f80168f57 0x1c0434180168f5f 0x1a6438b80168d07) (w 0x1b9c33b80168f63 0x1b4433980168cef 0x1eb617787ac8ce7 0x1ece1c1838508a5))) (q (q (w 0x1ed6246848f0acd 0x19be35d866f002d 0x1ba435e82bf0e49 0x1ee60c282b28f6f) (w 0x1eee35e843b0d95 0x163a3dec1a102c5 0x1efe0a785b50c0e 0x1eb23e0c2e7055d)) (q (w 0xd141a487490d32 0x1ad411881628f87 0x16ba3e2c7490d32 0x15f62c982550afa) (w 0x1f163e282350d69 0x19fe38e867f02c5 0xc623e3c5c10711 0x15a23e4c1490296))))) (q (q (q (q (w 0x1eb43e5c48d091e 0x1a640b147ad8f92 0xbbc3d686998e92 0x160c2cb47c985d2) (w 0x14ec2ac4583829e 0xddc0f483188b2f 0x14f43de47cd868a 0x51c2ac855d091e)) (q (w 0x1f3e24785248f7b 0xd2418d47d18912 0x51c0a582b28fa7 0xe041c284368fab) (w 0x1f6629d85248faf 0x197a3edc33d06dd 0x12723eec6db064e 0x1efc16947df8966))) (q (q (w 0x1a8c00b47bf8e86 0x1f5400b466b8cd6 0xa1405a47d58fae 0x122424785228fc3) (w 0x6260a381888fc7 0x1f9636d80f50cbd 0x1f9e1a182570631 0x1fa6245848f0aad)) (q (w 0x1fae0688261055d 0x1fb6352843b0d65 0xccc3f7c1b90615 0x55c0ae82f68fe3) (w 0x1fce089813a85ef 0x1fd635f816f0e59 0x1fde14082890635 0xc6c18f81eb03ad)))) (q (q (q (w 0x1fee30285728ff3 0x1ff60a780030b1a 0x8220d9c1b30376 0xafc37947ff8372) (w 0x15cc00148018eaa 0x14b428c45738aea 0x200e190836c8aeb 0x201615e82bf0c85)) (q (w 0x201e37081b90d65 0x11ee0a6848908f5 0xdc2404c4950535 0x89c288480b857e) (w 0x203e2958566901b 0x203a408c2870ad5 0x1152407c51509d2 0xa342a34813822a))) (q (q (w 0xc2240ac56d0ace 0x107c20d48178496 0x206e23784d69033 0x116a40ec4e90ad9) (w 0x176240fc383070a 0x20862e085d98c0a 0x1742411c4b10931 0x5243fc45d18c0a)) (q (w 0x15aa412c31f0ff3 0x85c28748278692 0x20ae16186f69053 0x143a416c40f08b5) (w 0x1dec0c4482f89d6 0xcc01b84368ef7 0x20ce05384309063 0xbe241ac2410565)))))) (q (q (q (q (q (w 0xa2c2a442f982ae 0xd8a41bc5550aba 0x11bc37943638506 0x203c26848398de2) (w 0x12c42958554901f 0x20f6258855c9077 0x15542ac81a9098d 0x21060ce8188907f)) (q (w 0x5a421c77b0565 0x1702313c6330c4e 0x17061c480030ff6 0x18ce282850308f1) (w 0x1fee12182490ff9 0x20da0a8c151002d 0xaca422c555091e 0x98c18f484784c6))) (q (q (w 0x212e1a2831c9093 0x11e2426c3210ad9 0x103c21844798912 0x10362068454909f) (w 0x6a62aa81a90ab1 0x4aa2bec57d029d 0x304095485181de 0x2156131852890a7)) (q (w 0x170242bc259055d 0xf7242cc3c7079a 0x216e22a845300ba 0x151a42ec33d06d9) (w 0x146a42fc2870a3e 0x1342430c4d70606 0xf2c26b486389d6 0xa1c146831890cb)))) (q (q (q (w 0x21a603b812c90cf 0xf6a435c0f50255 0x21b61c18397080e 0x1492437c0850259) (w 0x12d4285487184c6 0x21d603b812e90e7 0x212243bc0cd0255 0x2dc3b8487983a6)) (q (w 0x21f6036812e90f7 0x118435a83530c95 0xb8c158487f88be 0x17241c4488182fe) (w 0x220e25984988b93 0x10c2442c0cd025d 0x156201ac42f006a 0xec4217488785ce))) (q (q (w 0xcc0c44889806a 0xc32445c2ad055e 0x3bc43b488d820a 0x208e411855c911f) (w 0xfba448c2e70c51 0xb741564893878a 0x225e05582ae912b 0x226629e825b0a49)) (q (w 0xe22448c8910d35 0x33414e45c58b8a 0x2276146831a9137 0x10ca44fc53b0acd) (w 0x68426348a18732 0xe22452c55d1147 0xa1c2a545c78b8e 0xac2453c5230a52))))) (q (q (q (q (w 0x79427b48319062 0x22ae03b83f09153 0xc6a410c8210711 0xe841f748ad868e) (w 0x22c61948306915f 0xfca459c1650935 0x2dc45ac4350732 0xdc245cc12f116f)) (q (w 0xb842ac48bb857a 0x11ee1c3847a917b 0x11e23f0c0a30fc1 0x52c1374479829a) (w 0x61e0a3818684df 0x151a20cc3850831 0x123c2a44547891e 0x11f60a6847c8a93))) (q (q (w 0x9b21d7c381075d 0xe1420e426d8296 0x7560a481d4883b 0x75a0ecc14903b1) (w 0xe0c1ed41d78292 0x105e1c2841687b7 0x9c220dc3850835 0xe041d842718296)) (q (w 0x9ae0a5826a8763 0x1e6a134c14b04d1 0x123c2a5479b891e 0x13fe24684fe8a97) (w 0x131a1eec38307b9 0x123427e44c78916 0x1e9e0a587a689fb 0x18ca40cc3851031)))) (q (q (q (w 0x123c42f4633829a 0x7060a081c090bf 0xe9a29bc4870a6d 0xdec1e943a786f2) (w 0x70e0a081c287a7 0x14e2260c4830981 0x121c29a4539890e 0x9560a182548a6b)) (q (w 0x942129c14304a5 0x4fc0ba42518286 0x10161be840482eb 0x100a200c37d0801) (w 0x5040df440386fa 0x5e609f8178837f 0x11ca0bbc13f02ed 0x5142384473828a))) (q (q (w 0x11d60a2847488e3 0x1f22440c0d51101 0x50c2d647c38f86 0x1efe34987be8b5b) (w 0x21620d9c1410365 0x15fc00147c986f6 0x16062c080028aff 0xa2bbc5770005)) (q (w 0x15ec00145798af2 0x15ee2c6814e8007 0x53a2c6c58f029d 0x164c0a7458f8b22) (w 0x53e2ca814e8b23 0x17a21c4c5c30711 0x18142e545938c0a 0x161e30285868b2b))))))) (q (q (q (q (q (q (w 0x16822ccc6050b31 0x181c2d145a18c0a 0x170e30385d28b47 0x16322bbc6070aed) (w 0x181c1c4458d8c0e 0x15e630185788713 0x17122c7c6030b1d 0x17ec00145c58c06)) (q (w 0x16462fd85908007 0x17722e5c5e70b9d 0x179c2bf45cf8bce 0x171e2f385c68aff) (w 0x16a22cfc5bf0b3d 0x16fc2d945a98b7e 0x16062df85808b67 0x5a0a3c147002d))) (q (q (w 0x53400b415582aa 0x5260a48016829b 0x5a0a5c14b002d 0x1a2400b415382a6) (w 0x174e34880168b7f 0x5a2eec649002d 0x1a3400b45e78d2a 0x260048162802f)) (q (w 0x58a007c00f02c5 0x19ec0b140138026 0x11ce1bf847282c7 0x11d2238c37f08e1) (w 0x1204239447586fe 0x11c6240847088e7 0x11e223ac48108e9 0x122423e4479870e)))) (q (q (q (w 0x17a6244863288fb 0x5322fdc41f10bd 0x1c140b1414d870e 0x16fe38485be82c7) (w 0x17722e9c7110ba5 0x1c542f345dd8caa 0x5e38680168bcf 0x22ba301c3490f59)) (q (w 0xdac2a946058796 0x52a303c50d0aca 0xa72319c00f0012 0xf2c2284649817e) (w 0xdb233dc1050cab 0x12ec3bc4689864e 0x16c0eb468d8972 0x1c05588428d23))) (q (q (w 0xc6c02d81188d2b 0x3405788248e0b 0x20961fb867a8f5b 0x115a42cc57f0b61) (w 0x3d4184485f87ae 0x14a2460c327117f 0x1aba461c525083e 0x7dc27f48c590c6)) (q (w 0x3142c048c78ad6 0x160a464c12f0196 0x16042f6433b8676 0x85c1b848cb88e6) (w 0x233e05f8770919b 0x19aa468c5810bbd 0x234e00780130012 0x15b23bec2410ef9))))) (q (q (q (q (w 0x1dc44248d58692 0x2366089869c91af 0x115246dc19b0559 0x1fe442448dd87ee) (w 0xeb421b47f984c6 0x1cc1d283f291bf 0x238605f812a80e7 0x15aa471c4e91051)) (q (w 0x2dc09548e5883e 0x23a6190836e91cf 0x10d2475c2b506ed 0x9043c548ed816e) (w 0xe8c1cd87c88f17 0xe8e29585148737 0x1f22477c5c70bdd 0x3dc09648f1818a))) (q (q (w 0x23d603b812891e7 0x10c401a80a70cd5 0x114c22a805d11ef 0x1de247dc40711f3) (w 0xfca47ec4f509e6 0x13ac28548ff8742 0x231e46385669203 0x21dc44849038a82)) (q (w 0xf14229489190a6 0x241e1fb8430920b 0x1a52484c32906dd 0xa342a346958162) (w 0xc601884369217 0x242e2b3890b0ad9 0x100a469c6ab11a5 0x21fc2b648219042)))) (q (q (q (w 0x243601083a690ff 0x1142487c36d0d3d 0x1734486491190c2 0x11041c483f107de) (w 0x14440c985529227 0x18343ca4915897e 0x18a409a81330d3e 0x183623084450c96)) (q (w 0x1aca48bc18d029d 0x2ac20e460d8c1a 0xfba48cc435085e 0x1e32486c3f1121a) (w 0x36421a491b875a 0x247e29f8524923b 0x1602490c3e107dd 0xfcc1f7804d003a))) (q (q (w 0x24961f383dc9247 0x11aa493c35f11a5 0x10022f1c5c50bc6 0x24a628b8515013e) (w 0x114c22a83d911ed 0x1044088866a91ef 0xf4a495c45308ae 0x24b61f983ef009a)) (q (w 0x1e32497c0dd11bd 0xf641cb866b0752 0x24c635586a307aa 0x244c1e2891b1255) (w 0x109435086a90d5a 0x19aa48dc4450c52 0xf6447b878d0822 0x24cc06b892a9267)))))) (q (q (q (q (q (w 0x1abc4968399086a 0x17142ea891b08de 0x18a422086a10d52 0x192c23286a7088a) (w 0x1f1c2ec892908d2 0x1a8435484650a5a 0xe9a48dc441084a 0x17541e9892d0002)) (q (w 0xe242e289130b9a 0x1e3449540018882 0x119c490864b0732 0x23dc20889310002) (w 0x109435086a90992 0x1ab447d84450c52 0x133c18640018d4e 0x4ac491824f0a36))) (q (q (w 0xeb433581170d3a 0x3bc47384350732 0x114c22b83f70822 0x1aa42e48913078a) (w 0x110421286690d42 0x91c0df424f8d5a 0x77428c85a3029e 0x12fc2e685cb0096)) (q (w 0x243426a83f70a9e 0x216c285850f07e2 0x93c1ef83e307c2 0x1aa435180010d5e) (w 0x1acc22084250cd2 0x630686a70fda 0x142c28883e31151 0x13241d3c4b3049f)))) (q (q (q (w 0x168e35986a10d52 0x172e24c83990869 0x17361f183e109a1 0x142c28884ef122d) (w 0x24a4297854f0936 0x17342e387c70bb2 0x42d186af08de 0x19a435086a91236)) (q (w 0x110430687ed084a 0x103c47c40018d66 0x168c00086b08b47 0x630686a70fda) (w 0xfba2f8c5830be1 0x18362178399120a 0xfc23f6c7e101d9 0xd2418e48a9878a))) (q (q (w 0x23e6089831a91ef 0x10d2482c28d0a95 0xa0c1364913875a 0x246e18f831d122f) (w 0x4b403e84670b81 0x14fc12f85249263 0x24d6087831c9267 0x2bc20d493783a6)) (q (w 0x14242a9493988ae 0x1eb605887ac9277 0x53a49ec5010d59 0x72c18e493f8452) (w 0x13cc2854941868a 0x241e05b89069287 0x11544a2c3f70a31 0x25261208944928f))))) (q (q (q (q (w 0x4ba4a5c3c508ad 0xf7422b494d816e 0x106c00680af129f 0x98c156495190b6) (w 0x25562c1860092a7 0x7024abc2b506d9 0x1f1a2c7c58f0b4a 0xf844acc92d0ba2)) (q (w 0x256e45784390742 0x1194477c8ef0981 0x142c28781950772 0x257e170837692bb) (w 0x115c1fb83c5101d 0xa04137480f88aa 0x10d24b0c2b30562 0xad41b849638752))) (q (q (w 0xff4062842a92cb 0x25a6264895a92cf 0x1f1c28c824d0ae5 0x19ac06e85610d36) (w 0x10bc21a83f70822 0xe641d2839d00fa 0x25ae06e89128ac3 0x25b635086a912d1)) (q (w 0xf641f8856107dd 0x19a435086a9078a 0x192c18588d88ac3 0x6bc07784690ac6) (w 0x13a42b0845709ce 0x20dc258850b1286 0x23ec35886b50d56 0x1a9c4b686a50002)))) (q (q (q (w 0x11ee28086ad08f6 0x15622b0c0f50615 0x24e422948d98a92 0x25b614488d29273) (w 0x12c424983a30aa9 0xe7421783f7049e 0x1aa41e283ef0732 0x21ca4b7c4c90d42)) (q (w 0x17142f983b90ec6 0x248449685d50ba2 0x4ac05b84350732 0x1a944b7845701de) (w 0x132435086a912d2 0x174600086a70abe 0x1ab23b1c2f30ab9 0x11ec35885010ba2))) (q (q (w 0x1a84354895c88f7 0x4ba2e8c4910a9a 0x23ba047c08f01d6 0x43422a40eb832a) (w 0x24ac1eb866b0822 0x1ad427585d091df 0x145a2e8c6af0002 0x160c0df8531048e)) (q (w 0x172433486a90b52 0x142c28781dd096e 0xf3c1e4887309a6 0x1a8435488c509d6) (w 0x174435686af08de 0x174623d86b10d6a 0xf1422c80ef1121 0x14ac28a83f7115e)))))))) (q (q (q (q (q (q (q (w 0x1264258855d0aaa 0x20ec24c48918742 0x10d41fb83990a2a 0x3bc09580b70862) (w 0x444886a5101e 0x21aa41dc6ad08de 0xd441f7869d084e 0x150c49c88d3078a)) (q (w 0x159c2b685e30a82 0x130c28584e909da 0x157c35086a90962 0x224635284390d4e) (w 0x254427d884d06d9 0xbd42a088d30d3e 0x155415a828b05e6 0x1abc35188910aba))) (q (q (w 0x10f431480010d4e 0x224623d85d10d4a 0xd4432585610d39 0x145446984cd06c2) (w 0x15b429585430642 0x130c28584e90ace 0xa9c0c345618962 0x10d42578033033a)) (q (w 0x3bc1dc8930830f 0x115c285864b049a 0xf1426588ef0d36 0x10b41f783970566) (w 0xe641d683a9095a 0x145428c8241030e 0x15842ae85550a56 0x22e4306808107ee)))) (q (q (q (w 0x1aa4355889111f6 0x11f42e886690d42 0x1a9c23d86af0d46 0x1ac441d80010d62) (w 0x1a9c2e8847b0d5e 0xa9e1ae856c830f 0xeb62a182db0aad 0x10b627c83510ad9)) (q (w 0x11ee2a1834d0ad5 0xc6418e80ad04d9 0x17461e289388ac3 0x1f404085810bad) (w 0xe844b383f3125a 0x15ec2d081be8c1b 0x1ad422f81868d57 0x224613082b29077))) (q (q (w 0x15b2462c2db0ab1 0x249a477c4f906c2 0x234a47dc56b0352 0x12c42ae83ad05ca) (w 0xeb627484f90a16 0x53c13b88090a2d 0xbc434f822906da 0x171c258855d056a)) (q (w 0x21cc287850b0d36 0x1a8435484e9075a 0xc2a1d6c18b0cd2 0xf3422785a10382) (w 0xe743b083ef0be6 0x1574258824f0a16 0xdb41b782b50452 0x1a7c22e86a10d52))))) (q (q (q (q (w 0x15b434e832106ba 0x150c46983ad10fe 0x192c47788fb0a56 0x157c264845d08c2) (w 0x1ac40c3883b0002 0x1522127c5010d5a 0x234a1d6c4c702b2 0x192c2b6835f06c2)) (q (w 0x142c27483cd88c2 0x12c441d80010986 0xffc2c045f3830e 0x172434e8911037a) (w 0x1a84354845d10fe 0x134427484d70cd2 0x11bc24c83a5073a 0xf2c35885f30d5a))) (q (q (w 0x20ec0c3824f0d5e 0xedc07545f38962 0x13a41f7850f0a16 0x12442a686a10d52) (w 0xf340ce84ae81d7 0x157407583ef0732 0xb8448740eb88ba 0x145c17e824b0d36)) (q (w 0x15542ae852b056a 0x135c274887f0d3a 0x3ac356846f09a2 0xf2c351847d0d62) (w 0x20ec0c3824f0d5e 0x2312075c5f30002 0x72c18c41878a7a 0x1054294424f84c6)))) (q (q (q (w 0xf360fb856a876f 0x114a23ec4e90ad1 0x98c18d44af87ce 0x192e22f86b48be7) (w 0x24f234ec2410535 0xcdc1b646a38742 0x14044ad86ac9013 0x1a8435489010d5e)) (q (w 0x1a9c2d186a50d6a 0x1ab625880eb0c96 0x24b42ea84390b89 0x1a8435484c90d46) (w 0x78c19b85828b8b 0x14ac17985650d3e 0x65431485550aba 0xee4287843d0b92))) (q (q (w 0x1714357890109d6 0x119433486a10d52 0x42d186a50d6a 0x1ab4075864b0d4e) (w 0x15ac0fb896c8b47 0x14ec0d48559113e 0x600080eb0b46 0xdda075c0950afd)) (q (w 0x98c44545a3868a 0x1756077812c8b8b 0x18a61c88541107d 0x145428d82790a71) (w 0x192e481839684f3 0x156e29582b50ab5 0x19a6114822b0b05 0x12ee25d816b0935)))))) (q (q (q (q (q (w 0x16b2350c3490631 0x17fc29a46a384ea 0x255429a46a78b8e 0x1ab608b88788d53) (w 0x1abe20980db0861 0x9a235ac0cd0ee1 0x99c18f483b8506 0x23160de84d690ff)) (q (w 0x1572469c52b0a31 0x160a477c4c305ea 0xe4c27f48fb858e 0x243e12082ac9207) (w 0x15aa488c5430ab1 0x2c420d49278a86 0x24c610b83769257 0x155a49ec3c5115d))) (q (q (w 0x6bc269495b851a 0x1b341a9864c92bb 0xc724b4c45f08c2 0xc9c1b7496d839e) (w 0x25c616686ca92df 0x16024b9c3cb0d7d 0x20224bac0fd0202 0x87c2bd4809858e)) (q (w 0x40c2bf49778432 0xb141b6497981fe 0x87c0a7497b8646 0xa0c18f497d8432) (w 0x44c18e497f863a 0x115c05784529303 0x2616060812e9307 0x14924c3c2670635)))) (q (q (q (w 0xc624c4c25f0a7a 0x81a4c5c31d015a 0x29c22d498d82ca 0x20dc1d6883e931f) (w 0x20de143826c875b 0xd9a4c8c2bd06d9 0xc7a4c9c1f10506 0x2a40a549958552)) (q (w 0x148c1438268932f 0x13c42b249998a52 0x266e208843089e3 0x14a24cec40f0a51) (w 0x267e2078523050e 0x14a24d0c1df0ff9 0x268e207899f04d2 0x80a4d2c1cf1235))) (q (q (w 0xd0c13649a78372 0xaba4d4c31d063e 0x6240ac819d04de 0x5a43fe49ab92c2) (w 0x1fa43a2417182e2 0x26be125829a935b 0x26c61bf84810ff9 0x154a4d9c3bd0869)) (q (w 0x9042ba49b58a5a 0x26e629d8522936f 0x80c1838165121d 0x26ee2068396921f) (w 0x80a472c8e508a9 0xcb418349bd82ca 0x59441a432d8486 0x26fe2758564906b))))) (q (q (q (q (w 0x27062bb859b02f1 0x145a4e1c46f0e61 0x14ec43849c588de 0x27261888456938f) (w 0x18cc27c83510ad1 0x15543d382810916 0xe1405885590352 0x272e29d85250a46)) (q (w 0x4ba4e6c16f0411 0x274605f89cf810a 0x24e9c16f040d 0x24eac0ef10de) (w 0x276628189d7939e 0xfd24edc0b7139d 0x15fc2d349dd8742 0x242e949df837e))) (q (q (w 0x23524f0c741001e 0x8c400449e389d2 0x8c431949e5846a 0x7ac0ec49e7846a) (w 0x3c004867293d3 0x19da4f5c0130db2 0x73c00489ed8026 0x27b24f7c6ef038a)) (q (w 0x27b63778009001e 0x27c60c180d50565 0x27ce29288c30f35 0x27d637883a10dd1) (w 0x15824fbc2890631 0x7bc2b649f986a2 0x27f60f784fe93f7 0x28061c989ff8ada)))) (q (q (q (w 0x27da1e6c3cd0acd 0x67410a42818502 0x118433349f78346 0x17a42924a0388be) (w 0x19942228622940b 0x1ccc2228636940f 0x282e230864e9413 0x160c506c5ed08e5)) (q (w 0x28461e583ee941f 0x10c2509c3cb07e1 0x60c1594a158826 0x2866136831a942f) (w 0x286e1c9841d0861 0x1cd250cc7f71431 0x2876501865908d2 0x15a250fc52d0ea5))) (q (q (w 0x11bc3624a218a76 0x28961a683189447 0x37a513c23502c5 0x852514c431006a) (w 0x5f611b817d0112 0x15642a483911149 0xf640888456914b 0x28b6259850c9457)) (q (w 0xdda517c3531301 0xd342b44a318692 0xbc45184a338a86 0x28de0dc84d2946b) (w 0x115251cc2f10aad 0x1c1d84a3b8226 0x46a51ec41d1232 0x154035411b80ba))))))) (q (q (q (q (q (q (w 0xe3c1df8091026e 0x1ae17085a280ab 0x126a51fc46f093d 0x10fc2f34a4182ea) (w 0xb842ae443f8c4e 0x10ec21e86429487 0x291e2228634948b 0xa1c28f80b104dd)) (q (w 0xf061e084c69493 0x292e5228a470e49 0xab2526c3cb0ead 0x1f543d74a4f850e) (w 0x294e107837694a3 0x295621783bd1111 0xdda52bc43d0c7d 0x9ba52cc23106b6))) (q (q (w 0x296e15882ad0152 0x29760d7806d0429 0x297e15c82430539 0x143a034c3eb00d1) (w 0xef42ae43eb845a 0x97418d4a61885e 0x29962ae8a4a94c7 0x143a533c4551439)) (q (w 0x3d43264a69903a 0x17a61c385e894d7 0x291a451c48b1145 0x4c3194a478876) (w 0x285e06e8a168c67 0x216a4d8c1451361 0x1f8c4534a6d8f66 0x20861be8820914f)))) (q (q (q (w 0x1a9a1cac3950c51 0x5044ef4629890e 0x216e281885a8d4f 0x5c247ec48511f9) (w 0x120c3464171827e 0x25463d989508d1b 0x38e071800701c9 0x2692072c1630c65)) (q (w 0xbdc2d14633801a 0x277e36c89ea934b 0x152e461854b0a49 0x2582018c02d0061) (w 0x27a410a49eb8306 0x29be237849a93d3 0xdda538c02702e9 0xdda539c2d706ae))) (q (q (w 0x5433b4a7585ae 0x17b423a4a778022 0x195c234872694f3 0x29f61d0875094f7) (w 0xac253fc3b10869 0x71c0a94a81805a 0x29dc12d826513da 0x16342da82d094ef)) (q (w 0x1d44259875c85a3 0x4442f89ba9507 0x26ee2cd817490bf 0xab22f8c5f10981) (w 0xa1c157425984b2 0x12cc3ac4a858aae 0x12cc3aa4a878e9a 0x4c2df4a898e96))))) (q (q (q (q (w 0x8d411889e5001e 0x3c00985e69517 0xb84546c7450012 0x2a3e0d1823105ae) (w 0x112548c3f70ca9 0xa8c18c40458786 0x2a4e0bd82aa8547 0x1f9c348c6910635)) (q (w 0x1de254ac34302ba 0x36415742cf859e 0x2a6613189f2952f 0x2a6e2a5818108f1) (w 0x145254ec26312a6 0x66c4a94a9f87f2 0x14b43a44aa18b8a 0x2782551c7450e82))) (q (q (w 0x4c2f387b10a5a 0x2a965518009001e 0x852553c98b0bcd 0x4c0a642a38546) (w 0x12262448009001e 0x51a554c25701c9 0x8c42d14aab8026 0x2abe20f8548955b)) (q (w 0x2ac633284630e65 0xd0c3f3820b06ed 0x2ad62c885ba9567 0xdda55bc52d0d95) (w 0x154a55cc2f1046a 0x2bc2944abb8966 0x148e2078522957b 0x160255fc40f0069)))) (q (q (q (w 0x1602560c0f301e2 0x44c22b4ac3817a 0x2b1e2958522958b 0xc7c554834f0639) (w 0x8ec11e8aa89593 0xd1c08583168477 0x2b36053831e9597 0x98c4a98033055d)) (q (w 0x5fc55482ae959f 0x19a42e440338066 0x2b4e2fd856a95a3 0x15ac2b689030a8d) (w 0x2a02145c28b1207 0x95c2a44a81805e 0x7d42b64ad584c6 0x16344dd4ad79206))) (q (q (w 0x26ee1e2845a8b1b 0x2aa256cc0db055d 0x2b6e15782b10302 0x2b7617884c30ab9) (w 0x122256fc24b0539 0x28e62ab8a3905d6 0x7bc28284dd03ad 0x2b8e1a6831a95c3)) (q (w 0x20b244ec89d10e1 0x189a572c05b00be 0x2431d800f0026 0x2400b4ae78c76) (w 0x2ba639e8013001e 0x522575c1c51315 0x152a576c0130012 0x2bbe17082dd0912)))))) (q (q (q (q (q (w 0x1e0c578c0f50cb1 0x6e41834af3825a 0x2bde237872c95eb 0x18d2578c10515e1) (w 0x1b1a57cc0cd017e 0x193a57dc6b70372 0x30435e4afd81ee 0x16fa57ccaf90c56)) (q (w 0x1ce400780130012 0x278600989e095ff 0x2c0627483c509a9 0x1d7a581c40f08a9) (w 0x2141fa4b05877a 0x2c1e066829e87eb 0x81c101804b1341 0x2c2e07a88e09613))) (q (q (w 0x1e1a586c7610a19 0xe6401c4b0f859a 0x2c4e112836e9623 0x2c5604a82490541) (w 0xc1c184804f0381 0x63c13e814e962f 0xb841564b19890e 0x34c06b81489637)) (q (w 0x2c7e03d857e963b 0x1552590c56b0e4d 0x1d2a245c48f0916 0xfcc1f883a10796) (w 0x2c962758a369647 0xe1c1c2838d114d 0x2ca60548430964f 0x2cae2f484e303ad)))) (q (q (q (w 0x4b217cc15d05f1 0xcdc19d4b2d80ea 0x2cbe09a8a4a8677 0x1802598c4410b8d) (w 0x9fc29b8b338cd2 0x2cde1b68553166b 0x2cc628584ed1661 0xdb4232827d0c51)) (q (w 0x1722314c4eb0aca 0x2cee3348b3988ca 0x13ac4398629066e 0x9f45998534866f) (w 0x2cf623285c69667 0xdb259fc51314b5 0x4cc30a4b418f6e 0x298e0858a629687))) (q (q (w 0x160a5a2c02302ed 0x23f25a3c2c10572 0x4142004b498596 0x220c538849a9697) (w 0x16640bb4a718966 0xf8c27b4b4d8af6 0x99444b852889ef 0x2d4609a8656969f)) (q (w 0x195a5a9c44111f9 0x2d5e1a38b5588d2 0x11045acc5831671 0x1bf45024b5b9012) (w 0x2d7e080857296bb 0x195a5b0cb410dd1 0x13ac2694b6381ea 0x2d9e281872096cb))))) (q (q (q (q (w 0x24225b4c7a90dd1 0x19f438d86fb066e 0x1af43d482bf0e3e 0x2d9c28285130dd2) (w 0x16442ed8400866f 0x6d407e81050a36 0x2dae19488b10612 0x324150801f025d)) (q (w 0x6f40da80fd1362 0x1c6c458830916d6 0xadc12583290cfa 0xcdc3918b690576) (w 0x1b4c37486bd16ce 0xc2414a812a866f 0x1c64082830896d3 0x14a4461841896d7))) (q (q (w 0x2db609a8af88833 0x19fa5b7c3590cfd 0x2be409742ef85de 0x2dce09b861496e3) (w 0x4d457c812f00ee 0xcdc36980f50cae 0x2be409c861496eb 0x2de6095886916ef)) (q (w 0x2d6219bc33716ea 0x13ac4808873096e 0x2dee0b2821496eb 0x2dba5bec2a100da) (w 0xbac2ac4b6f86aa 0x3242b94b7f8a7a 0x2e0e45f86569703 0x3f408080810ae5)))) (q (q (q (w 0x2e1e19988be970b 0x2e261af83610cfd 0x1eda5c5c22d06dd 0x8b41b882b50b2e) (w 0x1c9c37481330c2a 0x14ec5a04b8d866e 0x195c19383370e4e 0x2e345ae86e90da6)) (q (w 0x200e40186e89683 0x200c2b5853b1495 0x18d415e83370e4e 0xa72401c6bd0dd2) (w 0x2e360958b5d85fe 0x154a401cb411005 0x16642bd4b41832a 0x5cc06482a08b33))) (q (q (w 0x14142bd871f0ae6 0x3f4080830703ba 0xdbc1b68309056e 0x92c33e871b0df6) (w 0x15aa5c7c18b0e46 0x251a5c7cb8f1712 0x2dac184894781de 0x14ac35e87230496)) (q (w 0xcdc39386e9171e 0x1c7a5c7c6d30d7a 0x2d9c5c8c46f0a0a 0x92c2b5852b0a2e) (w 0x1c9c19086bd0e46 0x200c5c786d3066e 0x1c8c12588be9727 0x195c37483270d7a))))))))) (q (q (q (q (q (q (q (q (w 0x22fe36988031726 0x2e22408c2831021 0x2d8429d856b0352 0x2d8619b8727171e) (w 0x2e0a1b1c1f706c5 0x1b4c45f824116c2 0x15c4099806896c3 0x28c0ae82870246)) (q (w 0x9c4135800d015a 0x4cc0fc806884d7 0x3405680a30246 0x15b428e8a491332) (w 0xc9c32b826b0ad6 0x1b4c45f8b610642 0x1a637483370e4e 0x90412588030e45))) (q (q (w 0x2512051c6bd0da6 0xaf414e426b8a56 0x1af4034863515f2 0x2812034c0a30dd2) (w 0x41c18640a38a76 0x28c1b1889e820f 0x9c629d856a8147 0x18521b1cb2f00d1)) (q (w 0x147607a813910d2 0x2c2c31a45718da6 0xd8c32b85711007 0xd8e36980690d7a) (w 0x19fc2b8c357124d 0x195a45fc2350462 0x200c369835d0a3a 0x1c9c1ae86570d7a)))) (q (q (q (w 0x14763698069066e 0xbcc3918af915bd 0x14741bb8271056a 0xd8c36988bf0d7a) (w 0x1a603483370e4e 0x143a19bc35b0cfd 0x324097436388fa 0x4042b9807f08fb)) (q (w 0xdbc5b4897701fa 0xadc1b6451d86da 0x894484451d8a3a 0x1c6c37d851c9007) (w 0x1a9435e851d8cfa 0x1b4c39386e90652 0x2c5418448bf80d2 0x1d45b94b0b8492))) (q (q (w 0xb040b3829a962b 0x3f4124830c96c3 0x82409282a09707 0x15cc10e857a971f) (w 0x814104816d02ce 0x1c6c37d8101010a 0xa640984b938cfa 0x2e4c18680850412)) (q (w 0xcb45c180690d4a 0x2e0e36987270d7a 0x2d7a5b9c22716e5 0xc0c0964b5f81fa) (w 0x1594284849a9727 0x15ec2f5827d08ea 0x3240c985730afe 0x81c5c982a10536))))) (q (q (q (q (w 0x6e433e871b0df6 0x5bc58581b1036e 0x1af4280871f010a 0x2e4e0dc87210a26) (w 0x1c9c5c9830110dd 0x1a435286d31706 0x2e4e5af857a9707 0x2e3c198816d02ce)) (q (w 0xcb61868307065a 0x18d440b80f516a1 0x4b25cac0850f4a 0xccc1808657162a) (w 0x1c8c125832d172a 0x19f438d86fb1706 0x1c9c03486a50d7a 0x2e0245fc8bf0da6))) (q (q (w 0x59c3fd4b158186 0x2e060d881b702da 0x1fec2c08a790975 0x164c2384a798492) (w 0x14743744b838af6 0x90457a451d8d7a 0x272c3ec8b958e42 0x155c258849b08da)) (q (w 0x2e5e35e816f0a76 0x1a4352851d0da5 0x2e6629c85168a3b 0x164c5cdc60108e2) (w 0xadc5cec57b0b06 0x11dc4e54b9f8576 0x2e8e03d87fa9743 0x824101801d043e)))) (q (q (q (w 0x2e963cc829f05fa 0x2e925d3c32502de 0xc9433e871b0df6 0x134112878e974b) (w 0x1fec280872109ae 0xc9438d86fb05fa 0x1440754ba98cfa 0x1c840dc84d7061a)) (q (w 0x11cc5d4829d0a02 0x59c0a7857b0b26 0xc942898ba502da 0x1edc5d3871f0646) (w 0x1a94374851d0e4a 0x19f436986bd00d2 0x41a075c6fb0e36 0x264200857f036e))) (q (q (w 0xc32083c5cf0a36 0x41c23881b916be 0x5b40a7857b0b26 0x92c14e89af16c2) (w 0x1bec5d380eb0e46 0x1a9435e867d0e36 0x1474191832500d2 0x1edc39286e90da6)) (q (w 0x26429c851881d7 0x18040db801d0afe 0x53c2c18203040e 0x26bc15082bb06d6) (w 0x5bc13887230496 0x157c33e871b0df6 0x153419183250642 0xdac4d38b9e974b)))))) (q (q (q (q (q (w 0x269e12583250536 0x2e7e028881d09a9 0x15fc04e88d31641 0x11c40dc830d173e) (w 0x160c2c986011732 0x5b40b3814f0af6 0x9c4391824b134e 0x19f438d86fb174a)) (q (w 0xc8c19283210abe 0x1ba428e80eb0a9a 0x1a435286bd0da6 0xd745b140eb917e) (w 0xa7c15a851d86ee 0x80c1048217024a 0x269e0b788d38616 0x126a590c0250fbd))) (q (q (w 0x17b45d2c4750966 0x29e4590829f168e 0x1bec4d381b70362 0x269e0b7867d0e36) (w 0x1ff2469c1b911a5 0x6dc0d882b91642 0xc1c5b0829b0542 0x5bc33e871b0df6)) (q (w 0x29e412589a694f3 0x269e0b78b0b11a6 0x1c8219bc357066d 0x1c7c4698a798a02) (w 0x85c28e48d3934e 0xa8415a8125040e 0x11cc2778a368a3b 0x2e7c2bf87fb0bd6)))) (q (q (q (w 0xc2c3908b6306ba 0x1bec1248b810a02 0x1c7c289867d0e36 0x29e2585c16702da) (w 0x234c5858b2195ea 0x26ba469c9a70e3e 0x145a28ec24b0a3a 0x17ac0a784710a5e)) (q (w 0x2c2c07e857e9617 0x6dc0d8851d02da 0x205c57a830716c2 0x269c46987230496) (w 0x1b4c33e871b0df6 0x22fc03486a50d7a 0x1fea28ec72501d6 0x1bec14f807b003a))) (q (q (w 0x1a92469c67d0e36 0x80c10e8ba30106 0x19f438d86fb0412 0x1a435286bd0da6) (w 0x1f6427c84788107 0xcdc33f82411442 0xad417582f10536 0x1af40b78491172e)) (q (w 0x2e064548456934f 0xa84077812516d6 0x269c391824b102e 0x28e24d3c6bd02de) (w 0xcde1ad83370986 0xcdc51084e9146d 0x1c7c3ec833788da 0xcda5b5c7210a76))))) (q (q (q (q (w 0x2e845ca43378a76 0x1a435286d3117e 0x269c38f8ba116d6 0x1a435288bf01d6) (w 0x2c825b5c51d0da6 0x1c7c5b587230496 0x1a9435e86d3134e 0x3ac45f851d00d2)) (q (w 0x269e03f8b1e8a3b 0x2c7e0f181b10405 0x15fc2a985ff0a6d 0x74469807b032a) (w 0x80c10b88eb053e 0x90c12482fd0412 0xc842af867d0df6 0x5bc58f87250a26))) (q (q (w 0x144c2648ba491a7 0xc3409282089643 0x1c845cac1b916d7 0xa845a385ed1642) (w 0x1c9458f88d30536 0x234e0b7867d0e36 0x234a590c0b104d1 0x3ac45f86d304e2)) (q (w 0x1a9435e851d0642 0x6dc58a48d380d2 0x2d8415c857b16d6 0x2c7c4d78b978542) (w 0x19f438d86fb0e4a 0x2ec16a4ba38496 0x12dc2c88b090b6e 0x5bc103801d0a22)))) (q (q (q (w 0xa8415a893104f6 0x2e8c2a68b1f135e 0x5bc46987230496 0x1b4c33e871b0df6) (w 0xda403486a50d7a 0x2ee28e832101d6 0x14ac2a981950105 0x80c12084770a4a)) (q (w 0x2d02041c0690d4a 0x1342b487fb0a56 0xb5651b84d709d2 0x16de23989a70bd5) (w 0x74041872105aa 0x80c10b88eb053e 0x1bec12482fd0412 0x2c7c190867d0e36))) (q (q (w 0x1c7c5d187230e4a 0x1a94075851d0176 0x22fc36986bd00d2 0x20c5cb829a8107) (w 0x19f438d86fb163e 0x147403486a50d7a 0x232a041c6d30e4a 0x1e3c26a8a37009a)) (q (w 0x24ea16ac1e303ce 0x15a43c788cb8a56 0x28dc26b84e9009a 0x1fec2bd859308e6) (w 0xa4c280872105aa 0x1bec121824905fa 0x1c7c190867d0e36 0xb56289816702da))))))) (q (q (q (q (q (q (w 0x232e27488cb0ad1 0x1e3c2c08a0d146e 0x1bec14e8125012a 0x234e1908b9f0cfa) (w 0xd02475c32f16a1 0x15cc49dc5bb01f2 0x18d4475857b0b22 0x234c506c2c30572)) (q (w 0xc342808721173e 0x157c33e871b0df6 0x144c38f832106d2 0x234c0dc8a7891a7) (w 0x59c0b6871f05aa 0x2c2c080857e85ab 0x49404a820503c6 0xc3433e871b0df6))) (q (q (w 0x3e420048d38496 0x11c41a0851b01f6 0x16442e785ed0b76 0x18d44758b0b168e) (w 0x234c5ae8a5f0586 0x157c33e871b0992 0x3e6125830d06d2 0x15ec13f8b4b0a31)) (q (w 0x16042b981e30bbe 0x2b7c09280950f1e 0x92c33e871b0df6 0x3e43908b9f141a) (w 0x19f438d86fb061a 0x92c19083690abe 0x14bc2c140f98e46 0x26423885190bda)))) (q (q (q (w 0x15fc0988b0b020e 0x6c418082011616 0x92c07c81b9036e 0x5b40b382d50e46) (w 0x1c6c37d87250106 0x1a9435e86d30cfa 0x147407588bf00d2 0xcdc39040838176)) (q (w 0x92c3918ba10fb2 0x9c207cc6bd0482 0x20c45f851d0642 0x41e2f68b9a81f7) (w 0x160c0c981970a21 0x9ec5b581b9020e 0x1c6c58f829b0542 0x89c5bb41318cfa))) (q (q (w 0x25d2100c125040a 0x143a16ac67d0df6 0x14be0f1833783ce 0x14bc2c8893b1361) (w 0x18040838b99173e 0x8045ae827b05aa 0x1af433e871b061a 0x153419083690abe)) (q (w 0x2b7a083c71f01f2 0x17b42c0827b0132 0x9fc28b851908e2 0x6e40db81b1173a) (w 0x4c40b68167020e 0x1bec07c80fb0e46 0x1af4369867d0e36 0x153438f851d0abe))))) (q (q (q (q (w 0x20c03486a50176 0xa72034c0eb117e 0x1ea4393408395f2 0x8a45ba40bb8da6) (w 0x141438f85030e42 0x19f438d86fb1212 0x3ae39286d3058e 0x1bec484821916b5)) (q (w 0x1a94165867d0e36 0x2ec369872501d6 0x12d431440bb8e4e 0x1c7c39084eb0a16) (w 0xca437d85050a06 0x2ec2a686d30e4e 0x178422440bb8a26 0x2c4c35240eb8712))) (q (q (w 0x1c9c19480bb01f3 0x26c35140bb8da6 0xfba07dc30b060e 0x175c2e483d3073a) (w 0x4c62378b64820f 0x8a45ba85310ac9 0x1c7c39084eb1212 0x1c6c37d85050a06)) (q (w 0x5b639183290cfa 0x1b4c0b688030d49 0x2ee37480bb0e4e 0x5b62ac82871149) (w 0xaba100c78b0611 0xdc210cc0f511ce 0x3443d742d5966e 0xc8c2cc8a7087a7)))) (q (q (q (w 0xdb4237822b0452 0x1c7c25982d506e2 0x1a4148867d0e36 0x29a228ec6d30e4a) (w 0x126a297c36f0642 0x1a452d8165107a 0xa0c2b545918e3e 0x96c48f45998a86)) (q (w 0x14de29b85528b77 0x1e52314c0750c29 0x2d8c36946a3844a 0x20f611289648f17) (w 0x140c35282250a5d 0xb1c598893e8a5f 0x1474259836f0596 0x1bec35285050e3e))) (q (q (w 0x22fe392867d0e36 0x22fe45f86a30e49 0x141428e836b0f29 0x147645f87250d4a) (w 0xb3403c8b430c69 0x234e36983710f1e 0x4b4097802316bd 0x234c4bb80850412)) (q (w 0x1c9433e871b0df6 0x6e419386570646 0x157c45f851d0da6 0xd8a28ec52f0e42) (w 0x1c8c5c885910a86 0x23a41b882b50b2e 0x5ec2cb8a5a86c7 0x1a45c4835f05ca)))))) (q (q (q (q (q (w 0x2e442a18590917f 0xad439185590b23 0x1c8437e836d0146 0x147445f83210a0a) (w 0x28e05d86e90a5e 0x15ac15a85910e45 0x17222c8c36d04e2 0x15b433484e910e6)) (q (w 0x2e442c883230b9a 0x19f438d86fb0e46 0x28c138871f0da6 0x14bc390850506c6) (w 0x28e37480bb0a3a 0x3e619086e901f2 0x15ac2a189bd14b5 0x1e1c15a8597044a))) (q (q (w 0x28c35281b901f2 0x1b4c29787210a3a 0x28e05d86e900d2 0x2ee14182890559) (w 0xeda07cc0850f05 0x48422a436384ca 0x14760bd8a5a876f 0xac2297c54314b5)) (q (w 0x8240978165016e 0x22fe042878e8b23 0x15062a084db1271 0x1b34469c2bf06d9) (w 0x24ee15f864c91d7 0x1cca12ac85904a9 0x24fe3ae885988be 0x22124bbc8510635)))) (q (q (q (w 0x73c49a49bd810a 0x15e42c58108926b 0x162e077886e8213 0x952506c07d0259) (w 0xfaa12ac1430136 0x2ad419f43eb89d6 0x15ea51bc277067f 0x2040844a5f856e)) (q (w 0x2dc4284a7180fa 0x2ad621d866494f3 0x2ad4234843b0eb9 0x4bc21383f2956b) (w 0x2c2e57c89ce9613 0x2141024b1f8002 0x18aa59bc2171663 0x26164c28b419136))) (q (q (w 0x25c640289710c55 0x2016402882b0c5d 0x2bb2415c0c1139d 0x1562576c163001e) (w 0x3b25a1c54305da 0x46217ac03f05ea 0x1d025a5c013001e 0x1a4418c4b518fc6)) (q (w 0x27863a089e08d23 0x137e02f84df1249 0xab2492c2250a1d 0x2141f94b5b828e) (w 0x28421180b496bb 0x188422f86168143 0x108e21187e096c7 0x1b325b5c1af0409))))) (q (q (q (q (w 0x1ca42f14b759016 0x2e5e23385c89713 0x8225cdc8f30e65 0x19925cec141027e) (w 0x3b25cdc0851736 0x3d40964b9f93b6 0xdb25d1c0851743 0x2145844b8d971a)) (q (w 0x8625d3c001174b 0x6e418642198482 0x2eae0c08a5a9753 0xdb2180c3010409) (w 0xac247dcb9711f6 0x81c1b88165056a 0x2ebe0428af2975b 0x2ec638c80cd0d7d))) (q (q (w 0x2ece0078aa915c5 0x3925dac33b1671 0x41435b4bb7850e 0x2d6e0a58b5a9773) (w 0x1d525ddc45d0ef1 0x25d459c4bbd900e 0x16262c480ce977f 0x202a5e0c2750f7d)) (q (w 0x9f42b24bc3844a 0x2b5656a8558978b 0xbb6176853d0ab1 0x19fa29ec3a1093d) (w 0x24ec3324bc78696 0x1d5c22f872e9277 0x2f2e057831a9793 0x223222cc3f708b1)))) (q (q (q (w 0xf44228488d8372 0x7a457643d18206 0x6bc2ea88f6979b 0x5bc53745d5840a) (w 0x2f4609a865e979f 0x22fa5e9c1350cc1 0x198245fc377042e 0x1b525eac6dd1746)) (q (w 0x2aec3704baf975e 0xd5c2444bd78db6 0x2a325ecc4c306b6 0x15aa1adc35b06ae) (w 0x3d43f84bdb86ae 0x2e9e5d386d28fe3 0x1fb606c87ed152d 0x2f760ac815d047d))) (q (q (w 0x282a5efc0d914f5 0x19725d7cbaf15e6 0xe644414be188d2 0x4b455a878a97c7) (w 0x2dc4e7866a97cb 0x2ebe0428bae8cd7 0x2f9e1c183d902a1 0x2e1a5f4c0b710d5)) (q (w 0x3e431642198432 0x243414beb8c6e 0x21ba5f6c013001e 0x4fc4e04bef8f16) (w 0x89c2888207097e 0x1ccc08286e09383 0x2fb63958bec97e3 0x3e45f9c4450dc1)))))))) (q (q (q (q (q (q (q (w 0x1a825f5ca0917d6 0x1f2c5548bf595da 0x1914222875c97ef 0x2fce5f9862c97f3) (w 0x19925fdc1370c2d 0x117c5fc4bfd88d2 0x191421e872697ff 0x2ff65fe875c9803)) (q (w 0x188a601cb2d0c29 0x6945214c0588d2 0x302621e863c980f 0x296a605c227040d) (w 0x26b40724c0d8176 0x304607287d8981f 0x21fc42a84e30ff1 0x3840068695014e))) (q (q (w 0x254c56782af0302 0xd1412747f984c6 0xb601688469827 0x5fc0708695131d) (w 0x263e16e8895055e 0x14a40bf841501c1 0x305616e8895055e 0x28ec18d88e51255)) (q (w 0x37441848e58226 0x114c1c183d902a6 0x20c620787e301ca 0x29ec10b8b6f06ed) (w 0x24ae3938721105e 0x1d7a5b7c4ab0a51 0x10da60bca430946 0xab221bc2b1095a)))) (q (q (q (w 0x214422d44ad96de 0x2dbc1eb8a6c96df 0x305c59384ad132e 0x103c4978437016e) (w 0x24ae0fe85071256 0x1c844178b7314f5 0x27cc270845296e7 0x306e15284309833)) (q (w 0x29b260cc40f1832 0x23a3cdc79b0726 0x195c09b8615044e 0x1c9c3698b87010a) (w 0x90412d82651062 0x20ac49585011116 0xb8460c408f83fa 0x1e6c60d85269063))) (q (q (w 0xb84525840f1062 0x263a047c0e9011e 0x22f2270cc1509c2 0x22a422945279492) (w 0x292c04285271063 0x23c0fe850109c2 0x20ac3938b7301d2 0x36c5f38b6e89c3)) (q (w 0x103c21880b701ba 0x265c02e84549153 0x2dc60b8b6f164e 0x141c4978437095a) (w 0x22a420782dd03fa 0x20ba047c08f09c2 0x8f409d4437844e 0x55c0ac836506ee))))) (q (q (q (q (w 0x1c6407c86d2847b 0x29842638a42895b 0xb8444588bd1492 0xdda270c50103fa) (w 0x73427381f703ea 0x1b4e22f8698839b 0x52c0e6892b97da 0x48a0e6c1fd1116)) (q (w 0x7ce1ac837703e6 0xac4497c0370869 0x7cc50e498f81ba 0x263c0e6811b1256) (w 0x222c12d85210166 0x1384593850103fa 0x7ea08dc4090826 0x28741ac806506ea))) (q (q (w 0x24bc15941cd829a 0x138c26c81cd01ba 0x73616b89f315de 0x48a0f9c4451519) (w 0xd6403284d98b16 0x7e41ed84e680cb 0x19426c81ed00ce 0x73429081f306b2)) (q (w 0x46c16b80b3143a 0x138407484130812 0x196047882b095a 0x19e5f987711411) (w 0x13840328431016e 0x20ac04784ad01d2 0x46e2528a4280cb 0x141c29381cd9636)))) (q (q (q (w 0x290c251842e83db 0x28220f6c1ed0a0e 0x7b407481f397fe 0x1940fe882b095a) (w 0x2b740334065811e 0xb740c082b1016e 0x55c3de889483db 0xec421741f985ba)) (q (w 0x3740fc852714c2 0x29242ab41f985ba 0xabc15884310342 0x7b60f682dd03f2) (w 0x7ca0fcc1370479 0x3a4256806503da 0x1cd2032c08f1056 0x187a047c6e3020a))) (q (q (w 0x11140f6c755086e 0x2a6c44a423d97f2 0xb5c57743db82b2 0xddc1a38a1c8947) (w 0x171455087f91152 0x98c60984a30a02 0xb840e6888a8947 0xd144bb41cd84c6)) (q (w 0x2dc0e6854b0912 0x73613184a3152a 0xb8454c84ab08f1 0x73413182af108e) (w 0x290c54e41cd8946 0x73416e88950342 0x19413184a3152a 0x8f2032c0e903fa)))))) (q (q (q (q (q (w 0x12940b641cd81d2 0x1fa415782b11486 0x2e1c332423d85c2 0x292a251c6e10eba) (w 0x258415980b10862 0x3a403289db047a 0x9bc0588430895b 0x10d452544d9855e)) (q (w 0x12b42808189006e 0x1944ed823d03fa 0x276c11e81cd01d2 0x11145fe41cd80ca) (w 0x1944ed823d026e 0x7b43ae41cd839a 0x8f60ac8baa83db 0x2dc4d586950861))) (q (q (w 0x290c30f8075025e 0x296c0bf81a114ca 0xb7411e815903fa 0x73422282dd03f2) (w 0x2a520e6c06501d2 0x46c15844ad84ae 0x2aa411d85a28237 0x139e50d84fc89c3)) (q (w 0x290c263839111b1 0x13f6170888b04ae 0x14864e78085116d 0x1fe607485279496) (w 0x22a6393845f0e31 0xb8408dc9db0235 0x1fe246cc0e90a4e 0x1940fe88d909fa)))) (q (q (q (w 0x276c56d48d9839a 0x24ae16e815b02ae 0x107c22a8a551151 0x152458d8311071a) (w 0x290c2ac88a506ee 0xb740ad8159180e 0x73446c892b0ff2 0x210a032c82b00ca)) (q (w 0x2aaa0e6c0e50012 0x58e00781630012 0x2faa1c6c7a30561 0x15265258431081e) (w 0xb842a447f98b2e 0x19407489db0ff2 0x1564252852e8a93 0x22fc3aa452f9486))) (q (q (w 0x8f42978bf306b6 0x14be222850101d2 0x151c27d841f14d9 0xd6c5f5856b0ada) (w 0xb5c17082dd151a 0x111428080e90a5e 0x9ba1adc54900ca 0x1c13744fb850e)) (q (w 0x296c0d081891116 0xb8452185590a86 0x19407481fd0a4e 0x5221adc35b0a92) (w 0xe1434a82dd159e 0x138c2dd885515da 0x16c3e585071826 0xd243c282630636))))) (q (q (q (q (w 0x1abc4b585e689c7 0x2b8451084451496 0x16c07481fd09c6 0xd243c282630636) (w 0x2352271c06506b6 0x2c6c554852783ea 0x257c56e8a43094a 0x10c2252c3490f96)) (q (w 0xc64297c2a515a6 0x15b45258a3103de 0x12b42528ad71206 0x12961a481fd0a02) (w 0xabc158819b1551 0x15261a487cb1462 0x152416b82dd0399 0x1294283842d13b6))) (q (q (w 0xd243e580e903fa 0x196271806506b6 0x1fc40e6c1370c45 0x191431f84370c12) (w 0x7d411f435b8c5a 0x12963c58c02847f 0x193c271c0f70da9 0x1a5606888568c9f)) (q (w 0x27022c8c0750b21 0x6dc04a878b8046 0x1644096812f040e 0x12441488075044e) (w 0x2f74146895e836f 0x10c14280ec8b23 0x10dc39347f984de 0x18fc21b860890af)))) (q (q (q (w 0x215c30a44378c8a 0x10c3f648578e42 0x10240c083a9026a 0x25ac21882b1086a) (w 0x10ec21b885701b2 0x4dc503418183da 0x18b4322863f0fe2 0x194280811b0302)) (q (w 0x140403281810272 0x2c43fc41818236 0x25ac21a84310752 0x10ec42b80d9152e) (w 0x7b611e81ed086e 0x6040f6813906b5 0x60603285010236 0x182452184b11019))) (q (q (w 0xf0c5cf41ed80ca 0x156444584c70846 0x7b40fe8a43026a 0xd944af423d8302) (w 0x4d411e8157034a 0x61e0f68a43030e 0x7b63f488a514b5 0x61c0f685911179)) (q (w 0x7320c3c18103fa 0x7e44458241170e 0x61c09c862d0c8a 0x61e0c0806503fa) (w 0x18f40e6c4b31019 0x194321860903f3 0xdc05889aa847b 0x2a5c21a84310562))))))) (q (q (q (q (q (q (w 0x4d411e403781b2 0x2f921adc1870302 0xac40c48baf157e 0x904251843b17be) (w 0x2140c081fd1116 0x90421d84a28753 0x66c15882ad17be 0x5640ab836506ee)) (q (w 0x6040c3823d0752 0x67c3f6435b86b6 0x36421882b10812 0x4d455a84a48753) (w 0x8f40fe835b006e 0x188a0c0c181030e 0x18b432281370432 0x60409c818100ca))) (q (q (w 0x61e2758a2c8303 0x156210cc6210c36 0x13ac50f423d9492 0xf0e29689be86b7) (w 0x108e3a8874d0e96 0xb7c2808137086d 0xea21bc0650302 0x8840cc82070036)) (q (w 0x14cc2c2814f02d2 0x250c2a983890b8e 0x18f42598441039a 0x189431c82b5086e) (w 0x76c17086430c62 0x191416e82d715ce 0x6e032818105be 0x81c08080fd0f15)))) (q (q (q (w 0x1d4113812f025a 0x191400d8c048077 0x6e032818105be 0x190c31881b703f1) (w 0x4dc304862d0b2e 0x5a6032801b026a 0x5a403a898d14b5 0x4dc10b860917ba)) (q (w 0xd7409a81fd06ee 0xea00dc0650036 0x190c09b8609039a 0x18c4316801b05c2) (w 0x6e0328291026a 0x18b400d8ba30c45 0x3641c6403b80ca 0x5945ca416985be))) (q (q (w 0xabc1588bd50482 0x18420c0c9cf016e 0x6045d341998272 0x6c0fe850102d2) (w 0x2fba0b4c03b05be 0x2eba0c0c01b174a 0x60406c8431081e 0x196200dc03b0036)) (q (w 0xda0dbc86b0ee2 0x6c0b4803b05be 0x203a00dc18103fa 0x85c417403788de) (w 0xb841a3803b86ee 0x191400d85010c7e 0x1943228c0500ca 0x254c3e687bc82d3))))) (q (q (q (q (w 0x30120c0c2e104c6 0x13f4603895f068e 0x191432181690302 0x5a600d806503fa) (w 0x2ff208dc2df0235 0x46e0b4811b026a 0x179c43c81171735 0x1fac0d08a4307b6)) (q (w 0x98c4a98acf0b8a 0xb7c09a811b03fa 0x299a0c0c01b02d2 0xc4406c85591032) (w 0x22941bb8b1b0562 0x1fac27e8159180e 0xb7c09a81fd0fd2 0x4d40c08bfd0036))) (q (q (w 0x292a08dc11b02d2 0x153430480751172 0x30120b4c0650236 0x19140b48181826e) (w 0x1e8c53d416980ca 0x4d421d8bdf0562 0x68608d816905be 0x3920fcc43b17bd)) (q (w 0x25021c6c69917c2 0x95c09a838d0b16 0xb7c0d081fd1116 0x18621edc01b02d2) (w 0x3bc09680750432 0x138410b81e91096 0xf6c1c6815f0b46 0x4d40fe888b04ae)))) (q (q (q (w 0x68400d816905be 0x108453341a18236 0x3b41bb87e10622 0xabc158819f0336) (w 0xb7c09a843b17be 0x68408d801b02d2 0x5a621d8a7a8237 0x28c40fe823f11a9)) (q (w 0x23da0cfc01b0236 0x15b456b84dd10a2 0xd242a480b71486 0x254c0d2815702b2) (w 0x6c518819f0336 0x6bc598419f8236 0x85c0cf823b0d42 0x6c1a487cb1462))) (q (q (w 0x162c47b419f8236 0xb74573856d03de 0xd240cf82d705be 0x6e00d80650236) (w 0x195a032ca570e41 0x1120cfc623087a 0xa3c05040458356 0x68609f8b188143)) (q (w 0x2a2a10cc34b14c5 0xb6c542423f8e72 0xd2e0548774851f 0x1521c6c2571139) (w 0x120c2f840558776 0xf6e0a086aa8777 0x2e22210c48509ed 0x50c3fd44378dfe)))))) (q (q (q (q (q (w 0x13861a988e4894b 0x5b227bc7e91149 0xb5c559416d8fd2 0x106c1c9894e89fb) (w 0x1184305441b88aa 0x7bc57645338c2e 0x16160728bf48a93 0x2b2a2c8c1e903ad)) (q (w 0x1d447945a384c2 0x171630e87310cc6 0x17c61a283431519 0x1cb2305c3471301) (w 0x120450746238742 0x13ac592879f0f3a 0x1bfe28280008d57 0x292a3bac2610295))) (q (q (w 0x4d40b4478b85be 0x4d452241699496 0x5a60b4872517fa 0x23cfc3ed09a9) (w 0x13f44a947a38a06 0x10ec39347cd8a96 0x1fe645982ac8fe3 0x10ba3fdc01b0001)) (q (w 0x139c0fd442f8702 0xc6408f8113054a 0x71409d85a31096 0x8fc0c38ae8823f) (w 0xc5a09dc235042e 0x2dc105834310a2 0x4ec12b82af055a 0x21f410a4187955a)))) (q (q (q (w 0xac418780b703f7 0x2a944df420b855a 0xd0c105817b15d2 0x2ab40c383770642) (w 0x52c0e781fa830f 0x95c4f380b701ba 0x59415682b104c2 0x1d44541846f0936)) (q (w 0x1d6c3a487170eae 0xabc53c83168417 0x1d1411a8aa90be2 0x2ac44e482ac862f) (w 0xddc1a385f102f6 0x134c1e281af062e 0x1d5423784eb10c6 0x82c0c387590e9e))) (q (q (w 0x61e3fd8169155a 0x2bfa09dc2310275 0x82e55285530966 0x5a408f84450301) (w 0xad416e820b068a 0x1fec0c382d70276 0x4bc1cc88ec823f 0x2a0c036846f0932)) (q (w 0xa8c3ad87570ea2 0xd140e2811f0462 0xad43fd81690416 0x47e0c382dd05ae) (w 0x4bc04a80bd0af1 0x6fc03685a5025a 0x218c26982a300a6 0x11bc27581db038a))))) (q (q (q (q (w 0x1d545478a8d0be2 0x1c4c3ae874f0c86 0xb7408f87590d26 0x7f417d818705ae) (w 0x98c3e640538ff6 0x140c23c80531532 0x12cc53740538ff6 0x27845548739017b)) (q (w 0x2ab40bd8a8d15d2 0xac40b282570ff6 0xb7c54b826301b2 0x2029c16900a6) (w 0x14e02985030236 0x46e0fe813b0f89 0x47e10b87810ed9 0x1d7409dc82f0ea9))) (q (q (w 0x127208fc217023e 0x59415480b11142 0x6061418a5b04de 0x2ba443583590cc1) (w 0xd5433041878dba 0x240436e818710d6 0xabc15680b702f6 0xc8421184b30302)) (q (w 0x11bc0c087f8830f 0x1d6c3ab87511506 0x12dc25a87788303 0x6d460681650936) (w 0x159426985310b9a 0x1b843aa84eb08de 0x1a4c38987430e9e 0xc840c081870eb2)))) (q (q (q (w 0x5a402987fb06ee 0x36410782b08303 0x5a40c087fb023e 0x14b42228640823f) (w 0x2fa421a41818aa6 0x12cc0c08bf8830f 0x1db408f82b505be 0x24a20c0c11f05be)) (q (w 0x1f1c0a785d90a62 0x12d422f85cd167a 0x1d0c3898693096e 0x2a3448081db08de) (w 0x1d643ae874f0eaa 0x47c16b82dd0302 0x240208fc169084a 0x21ec39a41818966))) (q (q (w 0x46c12d899f055e 0x802105c6e308f2 0x2fe2100c86b01ea 0xc841008667026a) (w 0x82e371820b06ee 0x267c157887b0e5d 0x1b7423c811b04b6 0xa8e222863e8237)) (w 0xc841008661026a 0x60436e811b06ee 0x5a400d80010416 0x8dc11f00a6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(13,12953509935),(22,8965959893569615552647),(24,118211594018951),(25,68915671629080378624761991),(26,14430126215),(27,9335038874285540991079),(29,869298094524571755),(34,128103306305670),(41,9298276032313992634551),(42,497712046973484638866670493838),(50,128657222991978),(51,1117012566838804502),(52,117660227911766),(53,9187347846252058771629),(57,6912352263),(65,7896026202246511779890),(71,1135026965348057115),(80,134700644655253),(81,117660630597718),(93,103916131229862),(94,544998784011919398),(113,117659959230615),(114,1026919683100868776),(117,36271464324604971379605528),(124,6107389999),(125,2312442300960211771139970346336296),(131,1010191112391569780620843827210),(132,1825580289944514897476308764278790),(141,5111781309110353314476665837920359),(143,76171477310781966064820407),(152,563013182521401386),(157,1117021358837923888),(163,873790146729820294),(164,873792345753075846),(165,873796743799586950),(166,124804368777350),(167,14905419600110310195234),(168,873791246241448070),(169,873793445264703622),(170,873797843311214726),(177,1026919682631073959),(180,138555109851329),(182,76171514204267911373545639),(184,2089335797133173826439968242941962),(186,10846928735012546469894),(187,10847144907794660253702),(188,10847144912192706764806),(190,788223404620783751),(192,68727597785191),(195,118210788024349),(196,1035923583082487942),(204,869296992932020240),(207,117658214400028),(208,1819518574713471015),(212,16712106153),(217,2170465435547780508135207559380998),(219,119857236893718),(223,10994520702001000833034),(224,10994736874783114616842),(225,10994736881380184383498),(230,66527366078481),(234,837765199746654346),(235,1053937981860438154),(236,1053944578930204810),(246,623997044361362731071933178036),(249,138555109884056),(252,9297983257653598675065),(253,792729753094504470),(268,102816485187731),(285,68915893003520062491336849),(286,1121512318175740083),(287,8486371567602402451558),(295,8966176069101918019757),(296,11289668611578937106450),(297,11289920813158069854226),(298,282270278373146871828672757766),(300,828762948898177171),(308,837769598330101906),(309,134704335314994),(310,1089971177462849682),(311,1089973376486105234),(312,139104933011644),(316,13724936103172116332626),(320,102816753819818),(325,626472622319213121990771024044),(327,1121523862846480534),(337,128653061988458),(339,139104060186781),(359,20106601865395866816070293120356728857),(360,2028399433919380983149711151349784),(362,307045703955143728854485893154),(374,136905506594969),(375,64684652625860011387723862),(378,9187239741167089385617),(379,1116994424628682904),(380,1116998273120706712),(384,2250768515762013560846),(406,2535548808413768866215935795871778),(411,4094033965),(413,123617277192009961460531234),(415,2515266397298923014271456770277404),(421,103366643605651),(429,8929278042715825545325),(433,1094498968963309715),(452,1769969634238857282),(454,8966135536155247419546),(458,139104932905173),(461,30226503189641548538331154),(465,134697892724818),(467,37481164997557534188961858),(468,73450176470303365563383961),(470,76171514204267914326606024),(471,126458200129735),(472,126457260597382),(475,120410617651357),(477,297137347494716228791800496162),(480,128108541386920),(481,563016481593188412),(486,16980541613),(488,58829979664395),(489,64684283546847403920375894),(493,247605539200129040543652315146),(494,128656552321162),(501,68726657916945),(506,4966629423),(512,1522266157846519826),(513,1522279351986053138),(514,1522279352254488594),(518,133605361361050),(523,1089990970954121427),(524,8966135553199758000274),(525,73148646149317537614151818),(526,1089990970819895442),(528,4575283480918300835884),(534,139103993028781),(535,14430126275),(539,8043338911974282559516),(543,9150269687976908865623),(556,120410080493651),(568,194620672491619),(569,194621209362531),(570,194621209395299),(572,15705358563),(573,139104932552885),(574,3691102215),(580,124806650757288),(581,2040037),(593,9298276008122253246514),(594,2028404386284037923462673126735878),(598,8633945524040772264110),(599,130306826453197),(605,544992186337779753),(608,13282196222757367775272),(611,128108541313192),(620,73147945024407458219982998),(623,15906463915),(624,9335142492817742848157),(625,981886977240703003),(632,563013732276863021),(635,76171514204267911373553831),(637,1103514962096447634),(638,7121285486199667286183),(639,130307833036972),(654,73146875104243433854066857),(656,1761327),(657,1099011914909573335),(659,1139516821147623597),(663,76473708644063141632073907),(665,119857237590032),(666,1675405039932162100),(667,112434676561689027270869044),(668,1675407239156768820),(670,56631426211878),(672,626472924550668027300486537430),(675,1117027414004367540),(676,1067478468093370536),(677,9298276039463032750258),(685,136904767873081),(688,8929070911221921120426),(696,139104932602037),(697,14351864145614343323654),(698,563016481592983602),(699,14499438098204019736582),(700,14647012050793696149510),(701,14315123789751604543522),(702,2312442300355490579888528234397714),(703,14942159955973048975366),(704,15089733908562725388294),(705,15089887040847405711394),(706,76472970675220451356410024),(707,3186967),(708,118477903405421912725274630),(709,1269807),(710,2028374673607142817089751238328326),(711,2150183021712667094620374800023562),(712,1053939631262097546),(713,3187043),(714,3187015),(715,139104933011640),(716,139104932503731),(719,3350823),(720,3186987),(724,3350827),(726,282280554095039643588122443794),(729,3350835),(731,282281160218219465731658104847),(733,1139544311555612853),(735,1035908187906162790),(736,247610980104277135816631861254),(737,3219787),(738,8929206002165761327151),(739,1824012829767303234),(740,1837523628649414722),(741,968356390236905570),(742,7181451341),(743,3318099),(744,1089991520709935179),(745,1089951383434608754),(746,9334921798832674430990),(748,3187027),(750,702641815480746012),(753,37480390162233999063793692),(755,1116972981198831736),(756,1859759),(761,1094478076094898330),(762,463901001410535466),(765,136355885244595),(769,9334921798841869369497),(770,58830785044567),(771,4612231017761222754369),(773,986394433816969373),(774,284758249370291901884415885346),(785,1035947767103152199),(787,684627416971264024),(788,963849490866233359),(793,8929066404873044705419),(804,30790016974873),(805,76473745623141673478979778),(807,981886983817609243),(810,58829979664410),(820,15089887047994768236578),(821,783709358089388166),(823,819735405792378934),(825,837749804301860922),(827,864771402066083904),(829,58829979664443),(831,963869287847886934),(833,981864992377716826),(836,35738087784477),(838,299613227610198499584645627938),(840,8633923006042299809964),(842,828762948898070675),(844,1135006073687965820),(846,98410049232934),(848,1139516821147631786),(849,8120705071),(851,163425616307353245215308726278),(852,297140974715023031237920227362),(853,2535600816404299786668238061273122),(854,8966176086144348250251),(855,133605092679827),(858,50033618018359),(873,1135006073687965787),(895,1892398),(898,65893393987040003142942866),(943,133605361377478),(944,13429788191944845393964),(945,136904768495769),(946,6980165699),(947,6980165667),(948,1116971880478679089),(949,26391433527313),(950,136354878128230),(951,126454038732905),(952,6107389974),(953,1117012566838542358),(954,7158178974346951868550),(955,1035947773545725979),(957,69519986937908557633470598),(958,100615380738099),(959,133605361377482),(960,8121016368),(961,6107389966),(962,1094478076094898346),(963,4362534959),(964,8043483027161620111416),(965,1117010368285581495),(966,118210788794503),(967,481917598943272974),(968,136353804664890),(969,8120639536),(970,8120705072),(971,8965991420966902775942),(972,544971292731129894),(973,76171477324292764208873657),(974,563016481123033141),(975,486447588393173007),(976,118211527385238),(977,1925166),(978,3691192334),(979,837771247731761298),(980,68723839295544),(981,851266649557827642),(982,1053958323832209555),(983,963850593868234838),(984,1134987379708313724),(985,1794243),(986,2072805),(987,9150548936445525671993),(988,1040432131183337622),(989,136353804632118),(990,1121529910227468455),(991,614054529363309102598229131288),(992,1121496924475826326),(993,7121285487298574753916),(995,1747451636102004802),(996,30226503135596701259284486),(997,16980418748),(999,133606032556210),(1000,16309330098),(1001,1139516821147631770),(1002,7932924192900087103622),(1003,14430003350),(1004,1139547611231699122),(1005,68723839205405),(1006,8486340029205837258813),(1007,66527366266918),(1008,116560246309013),(1009,16309330130),(1010,1035930179346415643),(1011,869297544702107818),(1012,16711983288),(1013,842274297670213779),(1014,64987585052536518210691208),(1015,481918149437284378),(1016,138552827412601),(1017,986391133134454928),(1018,8486484158686758821927),(1019,102816753819802),(1021,12953510062),(1022,2028404384168011861222355525255174),(1023,481917598876090382),(1024,9150639008432972570679),(1025,68723839295535),(1026,1116998270905163831),(1027,9150422825756194070571),(1028,68727597441077),(1029,66524816007216),(1031,9335038874285540991074),(1032,16980025523),(1033,120410617634963),(1034,9335169527061367521492),(1035,517946946456313882),(1036,1103514963975757970),(1037,517972787932512298),(1038,16980082797),(1039,14698438810),(1040,34458075595186876176728082),(1041,1121497469198024774),(1042,116005658124347),(1043,139104597057723),(1044,1450092),(1045,5838856217),(1046,1094495120404332698),(1047,8389484592),(1048,14698561550),(1049,118211594117267),(1050,100615380688935),(1051,1103514961828012178),(1052,8634112159971199967296),(1053,851282596369686674),(1054,12415672367),(1055,1121530463070748872),(1056,1035929630799093894),(1057,8486326530506415587462),(1058,1135044011537268948),(1059,1094477526070509718),(1060,1094477526070542490),(1062,16980475965),(1063,133605361377430),(1064,1269782),(1065,5838684185),(1066,1094498968359362743),(1068,136354072600696),(1069,986403780806852783),(1070,68723839270941),(1071,8966144560947828834443),(1072,34760565358550211042435099),(1073,68726658187338),(1074,58830449500202),(1075,134702725243050),(1076,213009),(1077,3959660566),(1078,68916704768357243251392650),(1079,385050),(1080,1099011914909311159),(1081,7248601161),(1082,180241),(1083,5838921754),(1084,8966176068551893532811),(1085,10134183995),(1087,1094477525197996179),(1088,100616656593031),(1089,66527366496326),(1090,5838921742),(1091,136905573720217),(1092,1035946125889700034),(1093,8486331036855090659496),(1094,481935191867539503),(1095,10402586679),(1096,842273746773524627),(1097,1663046),(1098,869295345343209638),(1099,950360688727310483),(1100,1121529913046130869),(1101,47832514355250),(1103,139104933011692),(1104,118211594076231),(1105,128108541313191),(1107,9298276039463033012434),(1109,606225),(1110,869297544366366874),(1111,6912925770),(1112,562985691509047338),(1114,14429634574),(1115,14428594190),(1116,1761294),(1117,35737819283481),(1118,136905573802167),(1120,35738087735325),(1121,133605831123122),(1122,481939041164943371),(1123,139104597393612),(1124,15089828501748159987722),(1125,9334899244554747576369),(1126,11878801464),(1127,50031738937369),(1128,12507189738243388162054),(1129,66524816048183),(1130,139104060186811),(1131,5838921745),(1133,828762948696940713),(1134,14698102867),(1135,1040449725516660871),(1136,3691200537),(1137,1941681),(1139,1237018),(1140,12684107824),(1141,9297978736459637071932),(1143,136904701190297),(1144,247615514129543566175764668422),(1145,6107144206),(1146,1745010705),(1147,1139516821147566234),(1148,986391685037965469),(1149,20106601855490533076177847230549737501),(1150,37782953577460690936201250),(1151,6912925710),(1152,8389484648),(1153,76473708765685620539818156),(1154,1135043461982617789),(1155,14429085719),(1156,68723839295536),(1157,1139547061408858324),(1158,1468229559387766856),(1159,55617339480852336189235242),(1160,139104932528309),(1161,127008022642823),(1162,8121122857),(1163,1089975025887764626),(1164,1089990971021230278),(1165,8929066404872709161106),(1166,118210789040281),(1167,1139544311555596466),(1168,630854),(1169,15089751940554494763026),(1170,7248289839),(1171,139104932561077),(1172,12470521474612927873110),(1174,1486246157188956230),(1175,118208708395143),(1176,106115490054193),(1177,1139544311555645621),(1178,846779546028187787),(1179,1058449279075721355),(1180,1089991520709935306),(1181,9150404801458388541468),(1182,13623943255),(1183,138555109884024),(1184,1058452027854921882),(1185,8389460045),(1186,116006262300722),(1187,986352097786478619),(1188,116010490167411),(1189,14698102859),(1190,1237006),(1192,8929278094399113953484),(1193,1094477526137757862),(1194,13761721467540317995042),(1195,12415672380),(1196,32040223973968167777648706),(1197,1121523863249158325),(1198,94015492808802),(1199,1121502422705299632),(1200,8929061901822569136274),(1201,127008023060630),(1202,12415672368),(1203,63227757641747),(1204,851283146124779574),(1206,846779546028163211),(1207,35738087718941),(1208,1116992773347090489),(1209,981884781506158646),(1210,15089733922307694616582),(1212,14942272563556993163270),(1213,35738087759897),(1214,122105197422654854925770786),(1215,102816485294234),(1217,14698496147),(1218,6715299437806151417870),(1219,1094478076094660755),(1220,1121529913046163637),(1221,103366643761299),(1224,35738154885145),(1225,9298023808193931911324),(1226,6899906535768877908119),(1227,873796744135131270),(1228,8966135548799832473746),(1229,120410952876179),(1230,1094498968963571890),(1231,1094498968963571893),(1232,16616688737389691836617105506075492358),(1233,73450582456316567458594962),(1234,74960522101592658407694488),(1235,14942159963120948363279),(1236,73147133372170714242826386),(1238,15369437304),(1239,517946396499173414),(1240,29922832695026112912244742),(1241,128107534688406),(1242,563016481593163832),(1243,806213060897169490),(1244,1139547611231699154),(1245,120410617364555),(1246,5838921775),(1247,68727262240828),(1249,8929205975224974860378),(1250,522480785875066930),(1251,9335174031210079281335),(1253,9335174031210683580598),(1254,463901001343385614),(1255,385046),(1256,3691372569),(1257,463901001410535438),(1258,1425563),(1259,1425430),(1260,1925142),(1261,1237039),(1262,56630687907854),(1263,837768498281513018),(1265,139101174456429),(1266,8412584591307564245127),(1267,564559297937638673671957897362),(1268,579413066993516285054074077322),(1269,73146875099735434166681735),(1270,864790096045736000),(1271,58035339234529919429312576),(1272,824256600088977543),(1274,1035945574924869696),(1275,833262149740863630),(1276,76473487157030168680571050),(1277,139100838797483),(1278,130307833036971),(1279,1139539362276933803),(1280,1139539362880913579),(1281,16912711771),(1282,1099011912761753775),(1283,136349912072220),(1284,136354072821850),(1285,102265051111482),(1286,213003),(1288,7181393990),(1289,7181393934),(1290,133605092409491),(1291,968374537145409671),(1292,73146948904731627220058258),(1294,16913219740),(1296,1139547611231781052),(1297,8486321992267675230262),(1298,1139513522210095274),(1299,7195099482442733838508),(1300,968389380820631698),(1301,129207314391179),(1302,66527702081584),(1303,1139531114798727325),(1304,1139516821147680944),(1305,1139547610761617589),(1306,9335174003719671251113),(1307,2515266397298923009767857142906908),(1308,9187577554575019221164),(1309,120410617634973),(1310,73148498570861901959028936),(1311,517972787932479526),(1312,727940178971584243636778631174),(1313,136904768495799),(1315,14362542201),(1316,134704335896755),(1317,16644751512),(1318,1135035757280059467),(1319,1103483076057931942),(1320,6752183951195412414550),(1321,869298094524981415),(1322,1049465171444646082),(1324,1139516820946280621),(1325,8929061902373466046630),(1326,792729752825061391),(1327,960671696029278924051612762146),(1330,127557711626392),(1331,138552559239322),(1332,16980082736),(1333,819740898048262171),(1334,128657559011532),(1335,517972787999858726),(1336,222849156487367541195838472207),(1337,1139516820879220912),(1338,869298094457921712),(1339,4929100957977402469016370397888576),(1340,1269911),(1341,138552827674710),(1342,1135033558256771143),(1343,1035946125218201734),(1344,101167351849095),(1345,1135043460975263849),(1347,1117025763930816617),(1348,1117021365884239977),(1350,1116991675178483832),(1352,116005658124314),(1353,6789226075725204103318),(1355,968375087236792473),(1356,76171477315281164759933111),(1359,522480785270988887),(1361,1135043461781430389),(1363,74960337634145321691955320),(1364,8412557571359201657000),(1366,869297544769167533),(1367,1135041812513841332),(1368,1117012564825317496),(1371,9150404784419448447030),(1372,1121502422705234089),(1373,66528238952504),(1374,1094498966211616915),(1375,133605361377415),(1376,15089733908563463725062),(1377,123615100178949695544115210),(1378,120410080764061),(1379,1094498968963571829),(1380,68915671624569631903293594),(1382,842270998262898835),(1383,1094477526137757831),(1384,247610980104277152861344112674),(1386,76171514069136283052466355),(1387,76473708765685620539818161),(1388,968375087236792467),(1390,136904701386921),(1391,517946396499173398),(1393,1139513522210095258),(1394,1094495120404078731),(1395,810742502202212376),(1397,846779546028318867),(1398,1026919682631098536),(1400,119857236893723),(1401,119857236893710),(1402,481918149437308975),(1403,8486484121854260568154),(1404,117659959230487),(1405,8633913996085943459883),(1406,837755298705260571),(1407,1035926881885814886),(1408,130305751867434),(1409,133605361377434),(1410,1094502817254269129),(1411,47832514355238),(1412,712718),(1413,117659959230511),(1414,110016824854900275073646636),(1415,66524815941657),(1416,6124994650490130194503),(1417,4362567727),(1418,14351864157160289263626),(1419,90068884541281916531621932),(1421,1121502422369714342),(1422,7932973744041330139274),(1423,117659959410840),(1424,950361788171845811),(1425,1053968762749509646),(1426,563008783870550063),(1427,138555110088899),(1428,118211594313875),(1429,124806113878154),(1430,3154329617),(1431,136353804722333),(1432,3221610538),(1433,297140974715023038385618296866),(1434,307044495029306080585079726114),(1435,11878653994),(1436,1837537374155374658),(1437,309515235623463854381348560930),(1438,1824026575273263170),(1439,6863017558368784269427),(1440,6715299437806151417880),(1441,139104932503705),(1442,10847144907794660253719),(1443,123617129618052973334986786),(1444,2535600814891851077938504544976930),(1445,68916815309192502525001883),(1446,2069053383298060412922936460328966),(1447,1094498966614499475),(1448,15369650290),(1449,37783396465951646178148386),(1450,117658214178902),(1451,7896075762192169803862),(1452,309515235623463847233986035746),(1453,7158165463545855164550),(1454,573487),(1455,14351864159359312551942),(1456,544965794837422121),(1457,138553096011792),(1458,68726658187306),(1459,117659489091670),(1460,270248417060904986),(1461,94011465785358),(1462,963876435344465943),(1464,117659959230478),(1466,9297978736459637071920),(1467,7896075758337100275728),(1468,963876435343884314),(1469,792729753094307879),(1470,53199193189111658608508943),(1471,136905506693301),(1472,14698102798),(1473,262474119626695491017844785186),(1474,14351864159359312551951),(1477,4362567697),(1478,292766415130648598),(1479,2029367053930761338907),(1480,7895994656711577985110),(1481,2028404386283927211470834052063238),(1483,1837523628380930077),(1484,112434676557185976996626482),(1486,3154403342),(1488,3959660558),(1492,481917599077490714),(1494,6752183906659150979086),(1496,981902378725490711),(1497,626466575550026989830371754123),(1498,309515235623463854381952466978),(1499,1103507265045233832),(1500,837769592356388891),(1501,247615513576100700573386735650),(1502,9150639005139001606187),(1503,309515235623463851081605537798),(1504,614054529363309102048473317400),(1505,66524816007215),(1506,563009331076210741),(1507,64684505060910222651138134),(1508,138554170359914),(1509,950362888019001491),(1510,1026919682966642856),(1511,4243233079294842822703),(1512,1035934027435786268),(1513,1053948425945301020),(1515,9150620990736599302200),(1516,76473745618639724662497469),(1517,139104597057717),(1518,99517682008208),(1521,109409527980130),(1528,1117012566838542363),(1529,136351925338170),(1531,626455997486016870419141066920),(1532,138555109343356),(1533,981890832175677456),(1534,138555109376120),(1536,138552827641980),(1540,126454038577239),(1541,25841073528846),(1543,6789212565475876470904),(1544,626472924476817994559859818664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575694,get4 s2575694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e43558331121d 0xabc43d872c8403 0x411f825b133e 0x1a1c28982170402) (w 0x82e22f872c8403 0xc842b2852b0a46 0x1d2c275820106ee 0x5a408d87510db6)) (q (w 0x46e08f805308f2 0x46c16f81810545 0x8fe03b86208403 0x46c16f820117f1) (w 0x46e08d82df0eda 0x806291840f0f35 0xccc2b28ac71561 0x103c1db425b8cca))) (q (q (w 0x117c10b873306ee 0x1cca151c4eb0a1e 0x1d740b4845f0402 0x1b840b4825b0546) (w 0x46c3ae875509d6 0x14e0298479023e 0x147208dc01b0f45 0x8c41bb411f82b2)) (q (w 0x23f4285416986b2 0x14e08d80528403 0x14c12dc5050ff5 0xa8e16e811e80a7) (w 0xd2456b820d0fcd 0x13f453c82aa862f 0x2aa456b8ae306ea 0x1f2c3fd82350462)))) (q (q (q (w 0x28c21aac0530692 0xd5602983550f16 0x15b42a4852f0d41 0xc5c5188a7505ba) (w 0xd5428183490f96 0xb7602987fb0a06 0x8440e2889517ed 0x98c3c28479123e)) (q (w 0xd243fd82dd0a06 0x236c44542dd80a6 0x19fc21d8a8c862f 0x10ec3c0871e86ab) (w 0x2e5c037858086b3 0x21ac09680cb018a 0x199430f843901ea 0x1a4c38987430dc2))) (q (q (w 0xddc10b83590e4a 0x4e409a835506ae 0x14c52c811f1496 0xd5e3c582dd0ff6) (w 0x1e4418381af03f5 0xac41208321016e 0x8d40bd889506ee 0x292c16f8a5906aa)) (q (w 0xd5c28184790b76 0xd563fd82dd00a6 0x10c412083f70a35 0x11bc06c82df152e) (w 0x1b7c36d86dd0c5a 0x11bc05b85ca86af 0x281c320863f10d6 0xe640b287de86b3))))) (q (q (q (q (w 0xb7c21a82b106eb 0x2dc43a43b781b2 0x12643048399086a 0x18fc1ac846f026e) (w 0x111425983b70c82 0x17ec5ed8afe86b3 0xb7c54b843114b2 0xd5c1ac876d01b2)) (q (w 0xd5428182a3088a 0xd5e16e80530ff6 0x127a1acc0ef101d 0xfdc1cc851b106a) (w 0x2822211c431086a 0x3643b8812b06b2 0x1b842378423016e 0xd5c3a787590eaa))) (q (q (w 0x1fec1aa850305ba 0x29644ef435780a6 0x18b416f81350752 0x13340398a4086b3) (w 0x154c48a80fb045e 0x14ac190859d0b56 0x13bc2b3856d0b8e 0x142c28884e909da)) (q (w 0xedc3b2863f0c72 0xa44222844106b2 0x144c28181fd06d2 0x392039c4b300a6) (w 0x4d454b83a914b2 0x3ee39c876d05be 0xefc4f381ad01c9 0xec41c08a59160a)))) (q (q (q (w 0x1f8c21882a50552 0x103c4ce8abf0ebe 0x187a0d6c6af0b76 0x19941f8813700ee) (w 0x1d5439983cb08c2 0x3ec0d6850300e6 0x11e416e83570b76 0x14c3fd83550a06)) (q (w 0x1ce0b28a6e80a7 0x2b62029c25b00a5 0x71457640fb84c2 0x8be1c2842e835b) (w 0x108a16ec1350c79 0x12cc4da42df88de 0x11143b68bf90c82 0x19dc587862686ab))) (q (q (w 0x254c108886686af 0x17a45028a990a96 0x152a1accb2704c6 0x98c43c8479071a) (w 0x98c3bd88468703 0x181c13d8b48871b 0x18bc2968b1306aa 0x1dbc31286310c82)) (q (w 0x4222844117f2 0x240431f43a980a6 0xd542a8844517f2 0xd5428183a886ab) (w 0xd5c428838086ab 0x1abc42180b70002 0x14c1aa826306b2 0x202433443559496)))))) (q (q (q (q (q (w 0x18bc4a185c91212 0x1dbc31c86250c62 0x11142208bf317f2 0x22421aac05306aa) (w 0xd5e06887eb1082 0x36421889491085 0x1be437a86e90a5a 0x1a2c38588fc8753)) (q (w 0x10ec35183a8876f 0x36452843a98002 0xd5402983a88847 0x1be40c086f28753) (w 0x2b4451641818de2 0x250c347870f0e9a 0x121c2a7852d06b6 0x13ac303435b8882))) (q (q (w 0x1c7c39084b3085f 0x2a1c2178752893f 0xad459d8370885f 0xdfc2408241152e) (w 0x10bc28a8519028a 0x127c06c843107ee 0x110421d880906b6 0x1d5c06c82de86b7)) (q (w 0xd6c3a8875b0fe2 0xea402985030302 0x2a645ad418186aa 0x7e216fcb27029a) (w 0xd5c16f8381021e 0xd540c08359071a 0xb7e192836e83f3 0xd6615980b112c1)))) (q (q (q (w 0xd6e37c845f0dd5 0x10c420780010d46 0x60421d80a301b2 0xdfe029835503f2) (w 0x1724158866912c9 0x1f7c4a1848102ca 0x12cc3b287670932 0xe64220820b1012)) (q (w 0x10ec05180d9086a 0x284439a420b80a6 0x140c1ad820b0eae 0x103c21a839906fe) (w 0x10ec05180d90862 0x14c1aa81f90302 0x7e626584988303 0x82e18e83511765))) (q (q (w 0xd5618f8ae313dd 0x2d2c0bd89f712a5 0xd341a8811700ae 0x98c0e78785063e) (w 0xe06222862e86ff 0xea632884610dd5 0x1942217c10f022e 0x184a24fc4610266)) (q (w 0x1baa0e6c001039a 0x7245d9449f893e 0x4cc3f641c98416 0x101c0e482e3007e) (w 0x19dc21781cd093e 0x1ba41ab80d90862 0xe0437886ef0876 0x2d7201fc18100a6))))) (q (q (q (q (w 0x82e21a81cd8732 0xfc1abc6a30001 0xc6c1308148807f 0x3641e9442f863a) (w 0x1b6c3b8872c87a7 0x14c3518380893f 0x10ec05144e78002 0xfc02984e701b2)) (q (w 0x1476099861889cf 0x139c21d820b0145 0xfe01f800100a6 0x114428584cb074d) (w 0x28a265c4410966 0x189a273c43b0862 0x146a291c0a707a6 0x1184375852f91ba))) (q (q (w 0x1bd428186f308de 0x98c12086f10ca2 0x7ea298c1cf063e 0x195a0fdc0b70552) (w 0x2e5a2a4c71908c2 0x19f437d871b0cd2 0x1f7c57f454b8cae 0xac41cc816502f6)) (q (w 0x10ec220854b086a 0x7ec1b682b5058e 0x14c40e7836f042e 0xc841a9834d06a2) (w 0x14c0e7831d063e 0x10d42658be283f7 0x10ec27380a307ee 0x1b943b88105016e)))) (q (q (q (w 0x2582298c6cf0dda 0x2c0c2a5c43506ea 0x1114051862f01b2 0x1bc429886eb0876) (w 0x19a2a7c00d0abe 0xb52033c0b701b2 0x25841588513056a 0x1f7c44181650902)) (q (w 0xc2216ac4b30ece 0x1e5404b86690646 0x11743e385c90ae6 0x127c3c18105003a) (w 0x1c1c39b86db0e5a 0x10d41cc82d50d0e 0x10ec22080a300ce 0x19e023800d00a6))) (q (q (w 0x18fc320846f10c1 0xf141ec83f7081e 0x2fcc095845708aa 0xb5224fc0b701b2) (w 0x127c16ac4350732 0x28c222800d0abe 0xfba24fc0530876 0x36421a83991296)) (q (w 0x10ec051849f0eda 0x14c2a7855f00ce 0x1476116851c893f 0xfc0c081fb093d) (w 0x211c4e1872e83f7 0x59424084cb0a06 0xfdc1cc87df1106 0x239c2a48431086a))))))) (q (q (q (q (q (q (w 0x127e25987650876 0x132e32f84610e59 0x157c0878117093e 0x103c2a5449f81de) (w 0x2dc21d84e70146 0x1bc4298812b0dd6 0x239c16a4531801a 0x23ea16ac43b0146)) (q (w 0x8ac114865f0fba 0x1a1c03387950222 0x14c416a87370e0e 0x1104029800d01de) (w 0xfc0c0855f093e 0x36c448406783f6 0xd540bd843b0dd2 0x2a4a0fdc67704c2))) (q (q (w 0xd441b68013056a 0x10bc1e98ae30642 0x1bf431a871d04c2 0x3ec5ad42d58f5e) (w 0x10bc190836d056a 0x10ec22282d5045e 0xd620fdc05303f6 0x1abc273843506ea)) (q (w 0x108c31342d581b6 0x10ec22280a305aa 0xdc428e865e85ab 0x2b6439682b508c2) (w 0x36427380b10822 0x16fc21d876d0146 0x7ec16ac2d50de2 0x19c01f818100a6)))) (q (q (q (w 0x11142918a50807f 0x161c06741818876 0x23cc09587c7003a 0x1c6438d865708ba) (w 0x10ec22284410862 0x132c14884b30eca 0x24c07781150216 0x19c0c080af014e)) (q (w 0x14c03382d5007e 0x1bcc32a86ea807f 0x33e036894c80cf 0xc8433289370275) (w 0x8943ae8b130fb6 0x2e6427789548277 0x1d643aa846f09a6 0x90413181af03a6))) (q (q (w 0x1e1c18d831d04f6 0x1d0c3498b130642 0x4ec2af81c90316 0x4ee359874f0e8a) (w 0x4ec5898321085d 0x2eea09dc6b30e2a 0x60628884b7096a 0x1d0c38986930e66)) (q (w 0x1b845898323064a 0x1acc02986f7044a 0x135c24b820283f7 0xf643aa8bbd07de) (w 0x8940fd8457078a 0x1d3c02986f70d66 0xfc02986f70276 0x12dc4038b0c83f7))))) (q (q (q (q (w 0x5c42fb814f0406 0x1e0c22e807b134e 0x24c3a187130d26 0x2c4c19183251006) (w 0x1bdc35982250dc2 0x22bc392417180a6 0x260c22a83c50822 0x7ec2f381710e66)) (q (w 0xfc37b874f0276 0x2b245fe413b80a6 0x21c10a817b0392 0xdbc10b822d0c3e) (w 0x1bdc3a2831d0642 0x4ec0e7803f00a6 0xaac0bd801282e3 0x190c3df80d104e6))) (q (q (w 0xad407d8725087a 0xdbc1b682290456 0x10bc18f8321038a 0x1bdc38a87450522) (w 0x5c42f3826100a6 0x602068c13b007e 0x1a4c1b783250646 0x14c37b87430e26)) (q (w 0x1ccc06886e10e9e 0x23c445740fb807e 0xefc04841718872 0x28c21a83b10f42) (w 0x1e0c05b801d02e2 0x187c04380610ee6 0x199407d8217045a 0x1d0c349873308c2)))) (q (q (q (w 0x1b8409d80530dee 0x3ee01f874f01a2 0xfbc0518399030d 0x199422b83c5115e) (w 0x2f141b6413b8dc2 0xca4275866902e3 0x178c2e489591212 0x60621c83a11242)) (q (w 0x14441f184b50bc5 0x2efa0c3c9090a1e 0x4ac32180810886 0x1a4c05b80d9025e) (w 0x48a0e4c7430e26 0xabc26c8283050a 0xdb415a81c91606 0x1b8402986f70652))) (q (q (w 0x1d5401b87588393 0x115c22a83d9081e 0x187c03081c90eba 0x6040518187045a) (w 0x3ec225813b023a 0x1bdc3a187130d26 0x344370874f00a6 0x2644104037807e)) (q (w 0x1f2400e842a81f7 0xe8447f88af089a 0x1d0c34987330872 0x1c9401b85e70126) (w 0x19a209dc03f0e9e 0x2e5c1b6830904ea 0x61e193896f01ea 0x6020e4c1330c3d)))))) (q (q (q (q (q (w 0x4ec2258439030e 0x1d0c38986930e4a 0x1b843a780530dee 0x1f22068c03f01a2) (w 0xfcc1f783b30102 0x1ccc48c83990762 0x1abc21884110816 0x179c04980d101b6)) (q (w 0xfc3a18693006e 0x19942308732806f 0xfc087811701a3 0x3142e0410f806e) (w 0x1ccc22e87730196 0x11c3a187130d26 0x8ac5e0413b8872 0x25bc184836d0452))) (q (q (w 0x4443328853064e 0x1b8407787250276 0x2dc54884308277 0x4ec37080ef0ee2) (w 0xa4402986f7021e 0xfc3998755006e 0x1ccc07c86e08277 0x60428186b28303)) (q (w 0x4ee01f810f0276 0xdb418480b70ef9 0x199419381818256 0x61e02986f70dc2) (w 0xfc087813b0222 0x342087c03701de 0x43c2f3810b022a 0x94a085c037007e)))) (q (q (q (w 0xc2c18683f90646 0x1604026804b08a2 0x32c2e385c90b62 0x117421c87730f06) (w 0x1d0c38986930e4a 0x1ccc370809301de 0x14c37b82910862 0x43c2f380af014e)) (q (w 0x4ee01f810b006e 0x42c09d810d030d 0x3bc01f810f0bce 0xe4453f4037806e) (w 0x51428d403f883a 0x28fc379410b8286 0x10c2086c6f10dea 0x3e4000403f807e))) (q (q (w 0x4ee4b6842e821f 0x19420c3c0b1112d 0x2af20fdc6f908d2 0x11bc43240ad815a) (w 0xa161fe85c08507 0x14a216ac1cf063d 0x114a132c2650826 0x36c4cd435587ae)) (q (w 0xdd6208881286b3 0xeda1aac35514d9 0x13ac26a43b789d6 0xe1400a8998877f) (w 0x201435c43d7870e 0x4bc03b861687fb 0x2fc31d440b8ee2 0x1dc3d244238d86))))) (q (q (q (q (w 0x11361738a96885f 0x218a24bc48b107d 0xeac3c6449f8796 0x139e09a80de8997) (w 0x273228ec50513ad 0x5bc3074523810a 0x71407245318c32 0xf2c455454984be)) (q (w 0x153e5948a288a97 0x152618e85490635 0x4b22c3c3f71141 0x73c0a445a380da) (w 0x16ee22f86e28b57 0x1b522f8c2251661 0x1c1435045f79416 0x68c2cb46078692))) (q (q (w 0x18262448c108347 0x184e2f9805b0f09 0x1b6a312c351049d 0x1c82313c65f0666) (w 0x2bf2318c3cb1646 0x158231cc12b0ee2 0x1aae518834905d6 0x1aac17587cb0359)) (q (w 0x6b65188349146a 0x1562355c4430b91 0x143a357c2db149e 0x265410a46b387c6) (w 0x131a372c1cf022e 0x2e42c046ef9366 0x1c1e0898ac88e0b 0x80a2e0c09d0b81)))) (q (q (q (w 0x63c4d0470b831e 0x81404a804f0046 0x9ec097812d040e 0x160c19d81708ecb) (w 0x65c1dd41719672 0xdc43b2836e832f 0x1dae113876a8ecb 0x2b323b7c1e30b05)) (q (w 0x2ac22a477984c2 0x9840a3477b822a 0x1df615882af0306 0x11423c5c52d0df1) (w 0x11bc3aa478d87f2 0x28c23d867e8f37 0xa0614085608f43 0xc2a3dfc3510639))) (q (q (w 0xff23e2c1e703c2 0x2143d143fd92e2 0x1bf611786fc8f9b 0x146220bca3d082d) (w 0xfe421547dd920e 0x6dc31c86d48fbf 0x18c631883f0836f 0x18e60a0814509ad)) (q (w 0x114409483ed0855 0x1f8e09a80a28253 0xc721a7c34f178d 0xa244ad47e7868e) (w 0x1c9c1a88a208fd7 0x19fa3f6c4e909d6 0x13ac3f687271466 0x257418c47ed89d2)))))))) (q (q (q (q (q (q (q (w 0x1c843f6846d04be 0x1a40ac898908ee 0x97c25087ea84bf 0x1aa212fc0691312) (w 0x8ac42e8565056e 0xd4432b872706de 0x19fc1a787ed03b6 0x1534289867d0e36)) (q (w 0xd1437487210642 0x2c4c37441db82ae 0x1c9c29589be868b 0xc8417883490aae) (w 0x76c33f84c3068a 0x141435285010e42 0x97c03486bd0642 0x97e15a855c83b7))) (q (q (w 0xa7a1a2c82f0e41 0x18d457c87a503fe 0x85c1bb82b505e6 0xd3e35286bd105e) (w 0xd3c23bc2710e4d 0xd3e28081db0e42 0x11dc250c225105d 0xd3c37485010e42)) (q (w 0x76e28281db0d4a 0xd3e37482250dfd 0xd3c2348b2f0cad 0xd3e393834503b6) (w 0x1a8434881e91349 0x18d416186490482 0x1a41a487250d7a 0x185411385d483d3)))) (q (q (q (w 0x1a404281e90272 0xd3c0ed85050d4a 0x1ba45e186fe83d3 0x76c0f486bd0e4a) (w 0x21435241db8a02 0x1ba4112820683d3 0xd3e35286bd02de 0x7a41a7813916e1)) (q (w 0xd3c6058614869f 0x7a435286bd02de 0x11de09a8b54869f 0x1a94314812f15f2) (w 0x2f745b585608987 0x130c3938a310692 0x1a9430a8629044e 0xd3c38f806903b6))) (q (q (w 0xd3c09c8b0a869f 0x1c6c3b2434f8d4a 0x1ba411286fb0cfa 0x9b21a7c6a5069e) (w 0x2141a744c38162 0x2143b2434f8d4a 0xad43c386a48bab 0x27ec14046a9869e)) (q (w 0x18543148c0a8fd7 0x1c7c0b78b0b0272 0x1ba435286bd03b6 0x7a409746298d52) (w 0x1fac3e141e995f2 0x157c1a7862903d2 0x1a435486e90692 0x89c5bb829e83d3))))) (q (q (q (q (w 0xad435286bd0406 0xba41774629869e 0x7a423b872685df 0x2dc2354ca4708ef) (w 0x7fe352847703fe 0xbac57681cb0689 0xa04354872505e2 0x5bc38f81db03fe)) (q (w 0xd3c352871d0d7a 0x72e03481e90e4e 0x1a7418c41db8c52 0x1a41a782b50d7a) (w 0xdcc0ed81af0396 0x1e1c37441cb869e 0x1a941a782b50396 0x9dc04b857c8397))) (q (q (w 0x8a41b6829b053e 0xad40edc3710456 0xbec35e867d0e36 0x76a0f4c0690dd2) (w 0x76e17d867d0e36 0x157439384b11201 0x1edc28187210b2e 0x1af439181e903b6)) (q (w 0x76e37480690396 0x143a0f4c5030395 0x1564295856506d6 0xad40f4872109d6) (w 0x7fe39386e90f6e 0x1e8451f88ef0e3d 0x15b42fc83510ec2 0x144427481e50cd2)))) (q (q (q (w 0x3ac1dc83b50a16 0x19f438d806908ce 0x157c15b82bf0df6 0xaf431a81db03fe) (w 0x195c3db86e90d7a 0xdbc19b833e83b7 0x4740998615045a 0x18d40ff855f03b6)) (q (w 0x1c6c15e82bb056e 0x1a417d86bd0cfa 0x9dc14d41db8dd2 0xdc40f1822b067e) (w 0x19f438d811d06da 0x2c520ffc55f05f6 0x1bec33e812d00fa 0xa7c120831b01de))) (q (q (w 0xcd4115857b0536 0xdb41b8832103c6 0x7fc32b867d0e36 0x1a435e86e903b6) (w 0xa7c0998af883ff 0x217411686570c2a 0x76c0ff872706e2 0x143a0edc6bd0dd2)) (q (w 0x180c518821713c6 0x11a439386a1038a 0x9045b6865715f2 0x1af4034829b053e) (w 0x1c920ffc1db0396 0x8d433f85430f26 0xd24518856b042e 0xea19bc2b5155a)))))) (q (q (q (q (q (w 0x1c8419b872716ae 0x1a40e581ff056a 0xee0e5850303b6 0x20a0edc0ef16f1) (w 0x8d41bb82b505de 0x90438e86bd0a92 0x76c18e81c50636 0x2bb20ffc0690396)) (q (w 0x15ac14389031572 0x2e4426942ef838a 0x1c8c177872709d6 0xc6c18e81af03fe) (w 0x1a40e5871d03b6 0x1c9a0edc1e90e42 0x1a40ed834916ae 0x1c7c2378b9883b7))) (q (q (w 0x19fc2cb88ef0e46 0x29ec2af8351069a 0x18d430a86010266 0xadc149822d0cd2) (w 0xad43db82bd057e 0x1a4190836d06de 0xec35e867d0e36 0x1c8a01dc1db0dd2)) (q (w 0x207426941e99722 0x7a40348561035e 0x7a613889270396 0x110419a8583172d) (w 0x202c1b6822b0452 0x19f438d87250f6e 0x76c37486bd0df6 0x20a0f4c03b03d2)))) (q (q (q (w 0x8ac114833f04ee 0x18d415e88bb06da 0x1c6c0f486570266 0x1a417d86bd0cfa) (w 0x1a62af81db0dd2 0x1a430a822d14d1 0xee01d81db0dd2 0x8ac114844302e1)) (q (w 0x185409986351176 0x1c9c53d84eb07d6 0x1bec33e871b0076 0x2d9c0ed86e90d7a) (w 0x219c2b4403b8396 0x1e43b24069869a 0x5c61e584d48107 0x4b409780c91581))) (q (q (w 0x76e1fc86548397 0x1baa0f4c6bf0d8e 0x220c37841ff8f12 0x740da87fc8527) (w 0x4ac096830b0096 0xbbe21c85c8857b 0xcde208840f04d9 0x208a1a2c505006d)) (q (w 0x1b3a1a7c3a108de 0x1b521b9c6e1057e 0x92c18641ff83fe 0x11de112820287d7) (w 0x14d619485350ac9 0xaec1928b930259 0xdc41b780c9056e 0xc8c2bd4543825e))))) (q (q (q (q (w 0x15a60928b150612 0x4ac14e8b5f14bd 0x2042b4c4a50ad2 0x150c19282bb00fa) (w 0x198a2a1c36f06e2 0x1eb422a457d826a 0x1ac13645f9822a 0xc7418d859103ae)) (q (w 0xf4e06a83d28b23 0x11602283c10121 0x1574263839115a9 0x1856130866a8783) (w 0x14142df834f0df9 0xa9430a8503002e 0x9840a582630ba6 0x164411d87f2869f))) (q (q (w 0x98413183491462 0x2abc2ac423b84ae 0x28ec00d813c8b23 0x35413182570b22) (w 0x4f22c8c2a5069e 0x136c2b344e189c2 0x136e22a84571032 0xc442b685410ad5)) (q (w 0x8ec27044db89b6 0x98c3f4859109b6 0x37406a82a504c2 0x106a11dc34f03fa) (w 0x2dc130826310a2 0x8ec000850301ba 0x24045e4423b869e 0x854187856d1802)))) (q (q (q (w 0x142c28884e9042e 0x42818a650962 0xa9454082a913b6 0x8ec1a780dd01aa) (w 0x9861d087de8477 0xd3e39889c50e5d 0x3dc33189c50cc1 0x3dc396434f869e)) (q (w 0x14ac095834f0cbe 0x3940d2855c81ef 0x33c372834f83e2 0x1412b81170276) (w 0xa943f4823b0022 0xa943f4834e8277 0x8ec0e7821504ae 0x3dc2ab434f8552))) (q (q (w 0x3dc2b544db834a 0xd3c49a84db0782 0x2dc1208505042a 0x8ec0e782a50552) (w 0x140c06782630276 0x3de20f841c819f 0x33e4ed80cf0001 0x296a07bc0f70ab1)) (q (w 0x2bb209dc19b0346 0x4aa0d1c19d0fee 0xc5a152c12f170a 0x95c16b84ad0a02) (w 0x129c45142a994e6 0xc5e06782b085af 0xb21a7c2e11636 0x7ac1a5402d805e))))))) (q (q (q (q (q (q (w 0x12243e7402f8ef2 0x98c42481eb0346 0x21520d1c289033a 0xf060a4814d070a) (w 0x2ac0178b2b10a9 0x17ca017c00d0ef2 0x98c15782b30346 0x17a4255838c8347)) (q (w 0xbc15981a3015a 0x1bd2017c263000e 0xe3637986f1138a 0x1872253c15d13f1) (w 0xc5c15644ab8272 0x12b62038454862f 0x3540bf82e30555 0x5fc17283168557))) (q (q (w 0x136e1a988f882ff 0x2222270c2d90d29 0x8bc52a4541845e 0x155e0a0858e845f) (w 0xa122c7c37d0b81 0x122c1d6428586fa 0xeb62a6803686fb 0x12222c8c2db1221)) (q (w 0xb52244c351069a 0xcc427842d5822e 0xfcc311871889e3 0x16122f9c6310b83) (w 0x138a2c2c3490f96 0xb8409d44e395e2 0x209dc15900a6 0x58c156461582f6)))) (q (q (q (w 0xb842a689ad181e 0xef416b416380a6 0x58c2cb82a2855b 0xa8e02982e114b2) (w 0x58a16bc59100a5 0x14c035895f0686 0x28c415187fa80d7 0xa8e02982e114e6)) (q (w 0xb8452c82d702c5 0x1fec151813b00a6 0xaa429381628277 0x4ec18b819b041e) (w 0x4ee02982e10546 0x4ec17086af03d9 0x14c1a787fb0a0a 0x83e4f4895e8337))) (q (q (w 0x26b4540811b13ca 0x2dfc1a782e10a9a 0xa8e02987fb0336 0x83e029834f041d) (w 0x1772154c231144d 0x83c234808b026e 0x140c5ad87b10552 0x2a40cd8b7f0546)) (q (w 0x14c1708b1b0562 0x2d3a045c7fb0276 0x17720cdc05305c2 0x5a40cd87b108d2) (w 0x14c1708b7f02c6 0x22c0c1817b0276 0x66e3fd850508f2 0x13dc2ac828d14a5))))) (q (q (q (q (w 0x22c3fd85050336 0x140c02982e10276 0x11a40cf408b8ff6 0x1bbc147419b9802) (w 0x7b40ac812f016e 0x56609d805305c2 0x564045840f06a9 0x30431e415980ee)) (q (w 0x197c38f8135025e 0x30609d875108d2 0xac414387bd09ed 0x5a407088bd055e) (w 0x1c9c23486570fc6 0xb840ac80c111fe 0x22c006800500a6 0x1dc09d801b0002))) (q (q (w 0x30600d80010a06 0xb84157823d0861 0x46c2f9894d00a6 0x290a060c0770182) (w 0x186c02989010962 0x4281813b0c42 0x58a00dc0c10036 0x1fec556817b09fa)) (q (w 0x14c170801b062e 0x5ec11c806a8037 0x14c17083170ff6 0x114521406b8036) (w 0x5ec146816300c6 0x22c04380050ab2 0xb8411c813912be 0xd92022c01b00a6)))) (q (q (q (w 0x11405d8215038e 0x8e4043895f026e 0x6c045813b00a6 0x6e12d87fb00d6) (w 0x11631b80bf0d7d 0x10e07681390085 0x14e579864f0259 0x18e20982670a51)) (q (w 0x1ada035ca4d0e69 0x238c1bb408b86e6 0xe0437b40bb8ada 0x9c40fb889e8183) (w 0x46e15f87a881c3 0x8b41b8413b8e66 0x3063c380c082b3 0xb3a0b1c9f701d9))) (q (q (w 0x1d6a0b4c4470592 0xc2c18683290496 0x71e06686c4833f 0x28e051801b0075) (w 0x265c053814d0a51 0xd41ec843108aa 0x25620f6c77f081e 0x7de1f783e106f6)) (q (w 0x155a107c3b91671 0xc1c027823d83ba 0x84c18e425b8612 0x1b1c405875484cf) (w 0x1e0437b428d8de6 0x11bc441428f8de2 0x2bc432742a38742 0xabe29d81a88553)))))) (q (q (q (q (q (w 0x4ac06688690c1d 0xb3e5dc86be8593 0x1cb216bc2af0c11 0x1ccc39787190546) (w 0xb8621c8b968547 0x18221a7c3b50b91 0x165c157848b0512 0x1024218428984e2)) (q (w 0x1b7423786da86cb 0xe0651186c686e7 0xec1dec8770f75 0xf663d3831d01de) (w 0x70a223c1b90be9 0x103c01844f78b4e 0xa2607082888063 0x114227ec4b3179d))) (q (q (w 0x20a293c3f9020a 0xcf432f40838446 0x2a7c38d42238ea2 0x121c24087290e7e) (w 0x17ce00389ea8bbb 0x106405780ab0345 0x802055c26310aa 0xb1c16582018aa2)) (q (w 0x143c13d876e8833 0x2d1c32645518aca 0x154432884f50036 0x110459c8419122a) (w 0x14b432986470cb6 0xa7404c84008aa3 0x6c13b864d0aea 0xcec0f186510b06)))) (q (q (q (w 0x24a423889bf105e 0x17642a98abb097e 0x2ce459e87c70bd6 0x11942a8843b0882) (w 0x194c323865b1406 0x1546332852d0abe 0x6e43c785f50b6d 0x269c4e684728aeb)) (q (w 0x8842bd814f0b26 0x6e45928575043a 0xd245e586068aeb 0x16de5ec8a388b27) (w 0x26e429284131075 0x1982209c2710a76 0x2194345452588c2 0x14d22ecc141028a))) (q (q (w 0x1cca29ac6690c02 0x15c30f882d0a96 0x9942f38059010e 0x1663ac84790eaa) (w 0xc437087830e65 0x1d640368059005a 0x16646682148063 0x1bda132c2b50dee)) (q (w 0x4cc251454b82b2 0xbe42a5861f0ada 0x9940ec81eb03de 0xac44238241056a) (w 0x140c180dd142e 0x144c1a280310036 0x5040a284d28063 0x4d41ba85c483df))))) (q (q (q (q (w 0x33405f87230c82 0x1ac400d86c9139e 0x2fc4e786b084cb 0x6c364864105f3) (w 0x1b22132c2650272 0x15ea17cc01b05f2 0x82410281670436 0x3cc4d48b15035e)) (q (w 0x1c3c347812f025a 0x198c00d86c90e7e 0x4e409a861d00ea 0x9cc35882f90c82) (w 0x1d600d826504da 0x4ac05f81390c81 0x3ce077801b0d92 0x1ac40798b2d0c39))) (q (q (w 0x12aa03ac07501de 0x1872079c6b1165a 0x4e418f81af0ed6 0x1d407980ef0d62) (w 0x6c3d286c880eb 0x21403a864101e7 0x44c45640758d62 0x3ce04280f282cf)) (q (w 0x3cc3208ba10af9 0x1ac403a86df010a 0x3ce22e86aa80eb 0x86e095809908a1) (w 0x1c3c34782250ba9 0x1d437a86b10e7e 0x86e07f821a80eb 0x15b2132c50300e9)))) (q (q (q (w 0x33c01b42f989be 0x2144282891b063e 0x1d4002800d039e 0x8ec52544a3816e) (w 0x2a448b80dd01aa 0x3bc18f831d132e 0x8ee05b87110256 0x1f1c239839d1421)) (q (w 0x113c2b985eb09ae 0x1cc407f845d12f2 0x1d4c39f870f0d1e 0xfa41f2809088e7) (w 0x11cc22b809187ba 0x4ac02480ef0052 0x21d430e812f0102 0x1dec23943e5816e))) (q (q (w 0x12404083e50ba6 0x834109812b025e 0x2dc03a823b035e 0x8ee03a85030946) (w 0x4a61fd80c50251 0x1f4040821b0b01 0x28441a783cb1426 0x117439f870f0d1e)) (q (w 0x8521a7c2650ea6 0x1c1435543e5835e 0xee40fc887287d3 0x20409583e901d6) (w 0xf141e7845701de 0xe641f783f31242 0x1cc439f870f0d1e 0x7e63a6854d069e))))))))) (q (q (q (q (q (q (q (q (w 0x24842e684930a15 0xa943e343fb89da 0x1cfc387868f076a 0x11ce11d86df016e) (w 0xfbc1e2885108ad 0x7e421a80b708e6 0x14143a683fb0e46 0x1d4c03a834f0e62)) (q (w 0x10942e888ae83f3 0x14143a6839503f2 0x7e61a7873100ea 0xf1422984071029) (w 0x1b7a239c4e90e82 0x10d405b823b054a 0x1f1c23983ef0732 0x1d3454383fb0a16))) (q (q (w 0x1cc439f870f0d1e 0x10ec3918441069e 0x1d4c03a85050eb2 0x9f41b641f983f2) (w 0x8ee334833b137e 0x21141c9841f10b5 0x1cc403a87110aaa 0x1d6c48084b1069e)) (q (w 0x2a1a152c75303f2 0x1d6c48082a50a0a 0x99403a875303f2 0x60c0c283ac80eb) (w 0x6c282869e830b 0x9961e2886083f3 0xa9653785090405 0x21d219dc46f093d)))) (q (q (q (w 0x146a1a7c077116e 0x11743e343fb8136 0x11ce4e58074883f 0x15d2196c1b90659) (w 0xcb412582430492 0x124e4ce80748493 0x128e125894707d5 0x183a145c28b0ad5)) (q (w 0x2d04044864911ea 0x15c120879715f2 0x84c133831901de 0xe3c1d740578076) (w 0x54446a803909fe 0x5464998585015a 0x183a133c9850075 0x99c44d84ab80ee))) (q (q (w 0xebc02a801b0076 0x1f4c12087970072 0x6c15a80e302a2 0x69c0ce855f0f86) (w 0xd241bb89330b0a 0x67402b8215039e 0xad42af87c30b0a 0x24cc1a4850306ee)) (q (w 0x15600d85050bd2 0x2bac18c827107b1 0xddc00d8055038a 0x223c2a440558692) (w 0x15e00d86bb02ae 0x26e402b87c3087d 0x2c1c28011002a 0xec1bb8055070e))))) (q (q (q (q (w 0xd243e5855f0036 0x161429f856a8017 0xd2400582350462 0x6c164803a8017) (w 0xc6c07782390023 0x16144138349050e 0x7441454015846a 0x541bb81ad0502)) (q (w 0x5600583490036 0x2c00a81c5094d 0x6c58f400b8036 0x10ec01d40158016) (w 0x15e00589d480ab 0x6c3b589bd0c1d 0x15c47b81af0002 0xec00580150272))) (q (q (w 0x123c5db400b8036 0x15e2948074802b 0x20ca071c3490d21 0x2c3e986070b26) (w 0x676252830682a3 0x82410282270a61 0x6b60fe8506834f 0xc22102c53f17b5)) (q (w 0x1cca118c32b048e 0x115211ac7551426 0x15cc20f4267866e 0x8d45088081073a) (w 0x1d3c34987430e26 0x1ccc3aa83cb0436 0x1cca11ac2670a06 0x10aa133c7550c0a)))) (q (q (q (w 0x58a140c8a707ee 0x187c32180870082 0x1bdc5468b8b087a 0x23dc42f83510fc2) (w 0x99c2068281145e 0x1c9407380cd0742 0x21fc3a78745046a 0x2124365897f063e)) (q (w 0x11c002831d0642 0x4ba020c5030bd2 0x2243b4408796fa 0x24bc044c217042a) (w 0x21c05b80cd0e4a 0x1b2c190836f042e 0x212418e831f0482 0xd245fe40878dee))) (q (q (w 0x1e5c18e8087068e 0x10638a831f0082 0x1bdc0c1808911d1 0x1c02089170036) (w 0x2265538087863a 0x19941a9833b0eb9 0x1d3c020807508c2 0x115439940898112)) (q (w 0x179c05887550112 0x18ca044c503010e 0x1040438089068a 0x1a9c1d28a108083) (w 0xc7a043c3cb09ae 0x21fc03a40418082 0x2c650a80748113 0x39e37c83c30de5)))))) (q (q (q (q (q (w 0x58e05180ab0075 0xfc2094c0ff0251 0x8d60428b5d0736 0x64c12582b704b5) (w 0xa06207807484cf 0x151a137c51304dd 0x1e5c03a42c98a26 0x9b6289826c860f)) (q (w 0x1d2195c5130839 0x102403a43378a76 0xe6e20a8074870f 0x1d21ecc51f00e9) (w 0x144c485426384c6 0x103628989188813 0x1d2207c8c300e9 0x144c4a844158ebe))) (q (q (w 0x10fe2898938883b 0x258226fc9a300e9 0x271c03a45078a26 0xdf6289837c8a3f) (w 0x1d2294c98900e9 0x144c50c4531930e 0x14fe3ec80748a77 0x1d22a3ca0500e9)) (q (w 0x2afc03a454994ee 0x15562898aa28a97 0x1d22bacacf00e9 0x1e1403a457d90e2) (w 0x171651080748b27 0x2b5a2e8c5131205 0x266403a45d38a26 0x17ae57280748bab)))) (q (q (q (w 0x1d2127c24f00e9 0x226403a46079606 0x9c613880748c13 0x5b22cbc59700e9) (w 0x144c2b0416d8a26 0x136628984d88ac3 0x43208fc513023d 0xd8c03a410d8a26)) (q (w 0xfe289803e86c7 0x1d21bfc37f00e9 0x1dfc03a40ad815a 0x184e30980748c3b) (w 0x1d2311c62500e9 0x212403a43d787ae 0x106e289841a8c4b 0x1d220bc513082d))) (q (q (w 0x144c41b46299372 0x3de28980f68c63 0x1d21c6c5130719 0x68c03a43c18782) (w 0x18ce289891a8347 0x1d2017c02f00e9 0x1f4403a402d805a 0x129e28984a68c6b)) (q (w 0x1d2070c0e100e9 0x7b403a42d785ae 0x67e289819e83db 0x1d2157c2af00e9) (w 0x104c03a406380c6 0xc601880748827 0x17ca2eec5130bb9 0xa2403a45f38a26))))) (q (q (q (q (w 0x190635680748513 0x1d2324c84f00e9 0x144c27d436586ca 0x130e28984c289f7) (w 0xa2a055c0ab00e9 0x81403a428b8a26 0xbb61768074840b 0x17d203ac16300e9)) (q (w 0x17bc0a784c103c2 0x14441f183b90b8e 0x1d0c3898693124a 0x7741b74163844a) (w 0xa542bd8325060a 0x1bca182c2bb056e 0x130637586cf111a 0x144e37882830dd5))) (q (q (w 0x14c629885ab0639 0x8ce11b8233001d 0x134a11bc46f09a5 0x1cca269c17115ee) (w 0x2f3c35b45ef8876 0x1ae2327c6dd0db6 0x194e37886f3179e 0x1b3232bc24b1751)) (q (w 0x274a331c6b70f52 0xdb4367407980f2 0xa745a2829a8cd7 0x1adc3c186be8cfb) (w 0x137c05686068cff 0x19bc0538648815b 0x187422a805d0a96 0xe845ae40a78502)))) (q (q (q (w 0x140428186c50d36 0x1f2226fc0a70076 0x2dc5d6461d8872 0x1a461fc85188d1f) (w 0x2d4234ac3cb0e65 0x18d60b086351642 0xdc34dc0dd0be5 0x8ac11d820e8d3b)) (q (w 0x1a1423f882f1202 0x5840ad89ed0e06 0x1cf43da869902be 0x57c0b0815b0a06) (w 0x2c4c2b18924841f 0x57c0b0815b13da 0x1d222b1c20f0002 0x2c4c19085630ade))) (q (q (w 0x1234247820f0002 0x57c0b0815b13da 0x56c3da86d2841f 0x83a246c16102be) (w 0xb0c4d6448f826a 0x18ec211829d056a 0x19740b38241091e 0x1b0c246872b08d2)) (q (w 0x1ed434c820f0036 0xb0e0b0815f02b6 0x1e7425e84f116b1 0x1a1423f87450aaa) (w 0x142c41781950e06 0x6c16186350db2 0x1ed434c84eb041e 0x122c0b0815f02b6))))))) (q (q (q (q (q (q (w 0x1a1415c82008847 0x57c34c86c30e06 0x155448a815b02c2 0x6c16186350f6a) (w 0x122c3a28441041e 0x2aec280873882b7 0x122c3a2855502b6 0xb0c31a84230e7a)) (q (w 0x56e3da820f0036 0x1d7203cc22700f1 0x10ec37b415f8fe2 0x806408826882c3) (w 0x83e00d800509cd 0xb0e2a9852d02bd 0x21b21cbc15b072d 0x56c009442382b6))) (q (q (w 0x3e0ad800e8027 0x192a004c15b0011 0x56c072447f82b6 0x122e0ad89e681cb) (w 0xca246c15b1551 0x56c576403382b6 0x12f60ad8706891f 0xb5a273c15b1799)) (q (w 0x56c1bf42d782b6 0x56e0ad823286ff 0x10ac04e88d10809 0x4ac02480810742) (w 0x2ccc1b7409d825e 0xc5a119c9bf06da 0xce0ae82db0066 0x242216dc29706e1)))) (q (q (q (w 0x101619487a904ce 0xde61bd837907dd 0xdee1ea842308a9 0xf56019817f091d) (w 0x108e03e81030259 0x2e61bc80b91585 0x1556264883909ad 0x164a0bfc17f0011)) (q (w 0x21a430c41218242 0x12642c3851a8ac7 0x161e408826c8adf 0x18d611582bb06e1) (w 0x8a41158461067d 0xb6c36087648c77 0x273c0428207027e 0x1e0436242db86f2))) (q (q (w 0x58a325c2250d96 0x9ec3258bc30576 0x12620b1cb130f0e 0x5fa25cc4b9076a) (w 0xf7c1cb40338066 0x51429e868682ff 0x302438f453d827e 0x107c1da8a108c97)) (q (w 0x96459f465d86f2 0x242468a2484b3 0x1a6604286fe8d0b 0xbbc0bb83a11241) (w 0x2042bf85810b3a 0x273c095812f0202 0x1f0401b469f86f2 0x34c21846a58f72))))) (q (q (q (q (w 0x6ce1bc81b28d53 0xa2bcc3790af1 0xde42bf400386f2 0x16061bc85808aff) (w 0xe9a356c3791191 0xde42f143a786f2 0x171e1bc85c68bc7 0x1722357c3790f8d)) (q (w 0xde41c445c986f2 0x15ce1bc85728713 0x248a2bbc3790aed 0xde430646b186f2) (w 0x1af61bc89748c1b 0x1a32353c3790d4d 0xde4560468d86f2 0x1b261bc8b3c8d87))) (q (q (w 0x41a369c3791671 0xde44d3410786f2 0x1b7e1bc8b148db3 0x2d7a252c3790949) (w 0xde421046e586f2 0x1bd61bc8b968843 0x952084c3790211 0xde4538425586f2)) (q (w 0x1c0e1bc87648df7 0xaf2355c3790d55 0xde42b442bd86f2 0x72e1bc81ca8ad3) (w 0x3aa2a1c3790a85 0xde417740eb86f2 0x5a61bc816885df 0x20a170c37905c1)))) (q (q (q (w 0xde420c408386f2 0x3ce1bc80f28833 0x922382c37916a5 0xde4043424986f2) (w 0x1c1e1bc8bb4810f 0x107a0cec3790339 0xde41f4441f86f2 0xcb61bc832c87d3)) (q (w 0x189204ec3790139 0x47427141218242 0x36006820e86f3 0x1602107c01b0a91) (w 0xc041b744e380fe 0xccc1854301825a 0x2bec32686b70d9a 0x12c403943338002))) (q (q (w 0x178a039c55d04b2 0x1aba12cc9210872 0x18c05645498ae6 0x7860f086a68c4b) (w 0x1c3e1e5886509a2 0x1c9c046823f11fd 0x1c4e49082ee8e23 0x31e06384270d62)) (q (w 0x9841d089670df5 0x1c6e1e788c48e2b 0x5d60ba83890b35 0x155a2cdc6df0af5) (w 0xfac3c183250096 0xadc15d824b0612 0x1c8e2b9857a8e3b 0x15b2392c4eb02e1)))))) (q (q (q (q (q (w 0x27f428281d703d6 0x75e0a4838b0a02 0x1c02393c0851061 0xe2c1c2817114da) (w 0x14043d8801709d6 0x5c60a481af03ae 0x2dc3eb80cd0f5d 0x5a395c16f0542)) (q (w 0x1cac00085030e4a 0x27fa341c81f0d06 0x1c5c187838b0a06 0x15c12083150d06) (w 0x5c42df83c10cde 0x5240a68385035e 0x1a0c39580008d07 0xf0402b866f0482))) (q (q (w 0x16fc0a48385029a 0xa9411b43c182e2 0x16fc0d78522854b 0x19da291c00102e2) (w 0x148c35d801b0be2 0x148e0d781490002 0x135c1e587b30e01 0x148c281801708de)) (q (w 0x16fc0a481af0782 0x15b438b43c182e2 0x5c42df81af0262 0x5241c589fd002e) (w 0xf0428181d903d6 0x1c5c314834483d7 0xe1402b82411162 0x7ac1eb8057041e)))) (q (q (q (w 0x6bc28181d902ae 0x19cc0a48385029a 0x18a401b41d98782 0x90433b88b10e2e) (w 0x5341eb80570036 0x19da0a6c673070a 0x7ae00d8b3f107a 0x7ac337824b0e55)) (q (w 0x5740ab8189029a 0x19cc0ec800103aa 0x16fc0a481af0782 0xee40cb414982e2) (w 0x5361b7837104f6 0x108c22086df083d 0x55e22f86970e8e 0x4ac04080ff0b01))) (q (q (w 0x1b0407980b9025e 0xfc20b8c4230cda 0x3fc2b9418987c2 0x2e4097812b0102) (w 0x79c0a641978846 0x1c0a0eac5110a1e 0x79e04281d9844a 0x7ae37581050d9d)) (q (w 0xed4107c573083d 0x113c1f783f10042 0x162213dc42301fe 0x1dc404083458aee) (w 0x1aba1c5c4230f06 0x199a1e0c4230dbe 0x2e0c28b43e18aa2 0xd7c007444f96c2))))) (q (q (q (q (w 0x2bc195435f86c2 0xd8610a8000815f 0xb9c2ae82ad0a0d 0x20c2156c0d9123a) (w 0x4e4140861b00ee 0x1d5c22f872f00ef 0x1d5a283c2f30b2e 0x694273452388d2)) (q (w 0x24441a48a310ac2 0x6c09a86610a46 0x696283876305e6 0x21ac00b800d0cc1) (w 0x10c401a80b701a6 0x1b74125851907ee 0x15642958507034a 0x3600d86c705e6))) (q (q (w 0x15ec2d38b610381 0x12c19786df0afe 0x30c1f588170462 0x21ac5d080f50192) (w 0x1a2c36e8bd30496 0x1d5400d86c70e76 0xba407640d3801a 0x28416484350056)) (q (w 0x15ac5008b1d002e 0x1f4c0a8805b022a 0x11a43ab83490d42 0x34c006870d0482) (w 0x10c200bc1350cc2 0x15ac58e852b128a 0xd2435087d300b6 0x18c41a584308057)))) (q (q (q (w 0xd2401588270bf6 0x198400b85230036 0x3438680d3026a 0xae22083a6802f) (w 0x16e3b8845d0781 0x4aa00bc01700ed 0x1de22e827b0782 0x28639d868b0882)) (q (w 0x1d5400b80d38e5e 0x3600d86c7001a 0x1b1c00688770e41 0x3d45e940178036) (w 0x2f4a00bc6dd002e 0x5c005875708d2 0x1604177400d801a 0x140148090802f))) (q (q (w 0xfbc1cc843501be 0x115c22a83c50822 0x1b430d80ef0472 0x2fc3d2842f0256) (w 0x18fc032801b0d8e 0x20435e4029801a 0x24605b864880cb 0x1a2c0798197083d)) (q (w 0x18fc221872f0e76 0x1b1a014c029001a 0x3431f801b13a2 0x1d5a006c0290002) (w 0xa6295852d0ad6 0x24a44d7849508e1 0x17b437a845d067e 0x53c2c185cf0b8e)))))))) (q (q (q (q (q (q (q (w 0x9143ee829c81bf 0x154c0ca870701be 0x110439d868b0052 0x10ec390800d0de6) (w 0xa341b681e30642 0x1534148800d0de6 0x37e07f812a8053 0x8600f8021147d)) (q (w 0x3b6027805109ad 0x1c2a0a8c24b0541 0x109c35841978326 0x71400041a5818a) (w 0x1a0404e872c8383 0x8e604e874e838b 0x1672146c7071321 0x5de0bb82c98afe))) (q (q (w 0x542133c36b04cd 0x24843064151819a 0x10ec3a782e98742 0x235c30c432f8a7a) (w 0x12ac47f434b8d8a 0x73c08b804086d7 0x248414243a78bce 0x1d0c1d080810856)) (q (w 0x12421c843b0d26 0x1c4a142c12f0256 0x109e213841f834a 0x10ec14286930e86) (w 0x15cc24186ae850b 0x23fc23780810932 0xba44908967079e 0xf3e29e83a1115e)))) (q (q (q (w 0x1b8a217c57f12f9 0x125639a86cd0d6a 0x7a2273c8030809 0xca411941e990ee) (w 0x148e234864c8a0f 0x8e226fc0cd09bd 0xbba11cc43b0d26 0xdac1a54551834a)) (q (w 0x193423086be8697 0x1adc22083c086d7 0x15de22e86d70dc2 0x10c22c4c6df0cb9) (w 0x23a2cbc6c7104a 0x1b0411e459d88be 0x94c36c85b0847b 0x1bfa2d3c277012e))) (q (q (w 0x141408745b18d46 0x173e43786fe8b8f 0xc8c025822b0b35 0x150c3c18771064a) (w 0x1b2c1258309061a 0x17ee08287430d26 0x173a02dc44100b5 0x534288460d83d6)) (q (w 0x19c413d85ce829b 0x1cca341c5c70dae 0x18ea2d8c6830b62 0x202c1b6829d04ee) (w 0x1b8433886d70aee 0x248231dc45f0d6e 0xc9c21a84370732 0x110405180b70652))))) (q (q (q (q (w 0x1b5421d8b8d06da 0x12142864683857e 0x16c430646b58906 0xb142c186aa8b63) (w 0x24245ba42c588ca 0x1c2e40586e08c1b 0xdee515837b08ad 0x20435e846505dd)) (q (w 0x15a2389c12f0256 0x8a4115807d0102 0x53238bc543025e 0x79c000414d85be) (w 0x5e2392c50305bf 0x5e60c680230592 0x1b2c332824b1181 0x8940a642c98dc2))) (q (q (w 0x1cae00086930dc2 0xc0604282250601 0x141400086a30e55 0x141439547318922) (w 0x1bd419a86688e57 0x120c242850a8e73 0x1e3c0bc87fe8e7b 0x2144e7810101fa)) (q (w 0x124414881f90b9e 0x11042e441798cea 0x64433e45cf88ca 0x167c5a38553135e) (w 0x14b4278832d0b9e 0x1f436f41918496 0x178c3578ba110d6 0x13c434c818889e3)))) (q (q (q (w 0x11040bc86b90322 0x19d42d8844b0922 0x1bcc37b86cf0dda 0x1caa0bcc5010e62) (w 0x2da434441918922 0x1c9a193c0f5064e 0x10ec051459f8502 0x1414000859f0cfb)) (q (w 0x6460c881790b62 0x11da2cfc6070145 0xa040514689827e 0x16c40bc81611062) (w 0x5860c881f9010a 0x19609780650255 0x19406480c30b01 0x173c2e684f08d33))) (q (q (w 0x2b4236871b0d32 0x1b3c37686750896 0x19f422086b90de6 0x140437b85b102f2) (w 0x79a0b0c19102c2 0x79a0bcc7430d26 0x1cba0c8c6d70ce2 0x19ec0ff446d8a4a)) (q (w 0x17cc0c3803e83ff 0x7fc15a886f0002 0xaa421883f708da 0x61e2fb81b7016e) (w 0xeb20ffc5f30001 0x1dc42f7446d8d36 0x128e29584a28a4b 0x50432c865b00b5)))))) (q (q (q (q (q (w 0x17dc16483eb064e 0x28da164c2910552 0xa0c25d829d03ba 0xdcc2bb880b11a6) (w 0x1b8436e808b0db6 0xa4436a86d70ce2 0xb26164811d02c2 0xcd619a85830de9)) (q (w 0x9922d8c0ef08ad 0x2dec000426587ee 0x1e540f284208bdf 0x12cc370850b0882) (w 0x157c0b086e10db6 0x17cc01b44218992 0x1dcc3658001016e 0x1b0401545f382f2))) (q (q (w 0x433e846d0d8a 0x5842af85f30d46 0x17ee2fd87328bef 0x1cae372873d0af5) (w 0x1cac0968a5d07d5 0x59409f8023031a 0x85c5c68323064a 0x202c15f88d30f32)) (q (w 0x92c0b180010bf6 0x8e0b085f70522 0x41437287290af5 0x108426480228bef) (w 0x1b7c3728a0c8843 0x3241b683230af6 0x1c5c13382290456 0x28c34e86cb0a86)))) (q (q (q (w 0x1d0c0bc82e90002 0x99e370874f0d26 0xaa395c44b0992 0x1cac264855f0dae) (w 0x1cc60b086db0842 0xcbe236832f0145 0x8ac06483231699 0x1c5c46987990452)) (q (w 0x1a1c362824b1016 0x1cf4015473f8e6e 0x4197873f0057 0x112c264855f0d46) (w 0x58439884210e56 0x19f423683568843 0x58414885f30e57 0x17ee2fd86e08be7))) (q (q (w 0x10842af82c90d6d 0x5d436f80648593 0x17341d286af0b92 0x4fc115871b0932) (w 0x2f43ca84b308de 0xb24011873d0e7e 0x17cc0b185fb0882 0xa14051402382c2)) (q (w 0x1d3c0bc80010d3a 0x178a164c1610e56 0x234c25d8229066a 0x1adc22085cd1016) (w 0x1b8436e86db06e6 0x179219ac6d70ce2 0x1c6c2e6846b0d32 0x1d54365846f064e))))) (q (q (q (q (w 0x5d224cc6930e9e 0x220c2e6822b004e 0xe0405e84410a22 0x5d625986c70d82) (w 0x2dc014846f0add 0xafc21d829d0146 0x1cfc25981750496 0xb240b183350932)) (q (w 0x112c0b084210abe 0x85c1f240238046 0x5d638886208053 0x14b422084190aa5) (w 0x1b8437186db0966 0xac3ae42c98ce2 0x99a19ac4c90ea2 0x1a741ab426788be))) (q (q (w 0x139c35f435782c2 0xd5c22f83e58e52 0x584133843b0146 0x200c197800086af) (w 0xcd41ab844b04ce 0x8c26481610592 0x19b42208418865f 0xcbc194836d057e)) (q (w 0x584164833504ce 0x173a133c4c90046 0x12ec38342c98b66 0x27c164825111a6) (w 0x145440484b90a2e 0x1b8c36d83730a5a 0x27e36b86710dc2 0x9460af891d17f1)))) (q (q (q (w 0xb0c05b83f70865 0x92c15f829d0a36 0x220c1cc82510d9a 0x1d743ab846f1506) (w 0x21cc36942518ea2 0x1d5411d84eb0587 0x8ee3a186930e9e 0x15941e1868b0e09)) (q (w 0x64c11d852d1012 0x94419489090f52 0x99c0118161013e 0x27e276850a8047) (w 0x8ee077845703d5 0x584378802b0ded 0x8ea128c0230992 0x3bc0f5845504ca))) (q (q (w 0x11b435c423b8d9e 0x27d422083c10002 0x27c3768675010a 0x99637884b30de6) (w 0x423684f10d71 0x19d404289f50882 0x27c13286cf0dda 0x4ac37884b30526)) (q (w 0x20e4379823b025a 0x58401186f704a2 0x12741cc891c84a3 0x53c5a3818f0d72) (w 0x28c36486d30c5e 0x154c21d8441088a 0x1e7423283310d1a 0x1b3c37686750aca))))))) (q (q (q (w 0x1b94437414f8a5a 0xeb434e80190002 0x1abc2e48b470d72 0x250c22080a309ea) (w 0x1bb433a843b029e 0x1bc455d84b30d9e 0x1bdc128852d02c2 0x1b5c13d40238046)) (q (w 0x1e620a7c6d50ce2 0xbfc06485f702d6 0x234c5c681e30646 0x414340880b057e) (w 0xd94265817e82d7 0x282405183d30d5e 0x64372843b0882 0x1a0438083ad000a))) (q (q (w 0x1cb40b582cf0e52 0x5840a781050e66 0x24f4051414f8046 0x3bc3a785b10c0e) (w 0x5fe0c282b082d7 0x5ac128c6070cf9 0x584011814f01de 0x2774092809c829f)) (q (w 0x99606e83ac82d7 0x2842133c0cd0b3d 0xac0c2803d1622 0x1b6c37083ad17e6) (w 0x64443480010c22 0x4b4036812b016e 0x3d8daa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,1805962143481282566),(4,98967590600839),(5,139102583791803),(6,15705055338),(7,98967590600843),(8,117660697362458),(9,98967590600851),(10,134702188298408),(11,30226355566126819415506950),(13,1581239),(16,517972787932028935),(17,136352328269939),(20,788221203784802347),(21,68177841963111),(22,842273745229897842),(23,102816619323506),(24,614088990132466720600023302258),(25,1121499123834781831),(26,14430126215),(27,136354878382214),(29,14362787926),(30,5030607100017005722084987783036954),(31,69521278376613707965841523),(32,74961887160650264221007992),(33,495234353174107023802549567622),(34,981884784526180375),(41,119859250954254),(42,14362787961),(43,124258908258418),(44,6457126129003991146552),(45,4464562475832187478050),(49,1017931725836279922),(50,224854087581718),(51,8634058116773456642074),(52,1139540460647653546),(53,1135035763588563019),(57,616550361403957515835134533735),(58,1017933376915390550),(59,450409995348402210),(60,56628540203025),(65,450395700019347473),(67,2170472872860861672912885133754378),(68,842266599142613106),(69,9150449853955188408377),(71,1135026965348057115),(72,120410952581143),(78,4206321569051258929174),(79,7181500493),(80,1053908840372461623),(81,14362820694),(83,986406528108871734),(85,8338910223695779127410),(86,8338914727845095194738),(87,981901281160552563),(88,118207567519858),(92,1841990940970115082),(93,139101174464696),(94,544998784011919398),(96,1116998270905155631),(99,450407795184123927),(103,1121499123834839191),(104,136354072854648),(105,1053962167693164599),(111,6107086867),(112,139104932438130),(113,76473192036149335736828076),(114,98968060395688),(115,76170960576705790703304764),(117,4427668984937130295320),(118,58830448975883),(121,224307083698201),(123,9187460449436949430387),(124,6107389999),(125,34458075595186876176728087),(131,123314344774361545485942794),(132,222846737750257574251306500102),(133,7718191139),(134,70730646814484068185931814),(135,11677687867),(141,563016478237351991),(143,6863017558368448749683),(144,842273747042017394),(148,6107619347),(152,563013182521401386),(157,74961444159522582003408951),(163,873790146729820294),(164,94018043199622),(165,873796743799586950),(166,4427677980590371897378),(167,1116998273186930715),(168,517961789863288870),(169,873793445264703622),(170,873797843311214726),(171,1134973632658202647),(172,4362534929),(173,810745251450986635),(175,138555109851260),(176,136354945564858),(177,1117019163639423023),(179,986394433817034909),(180,36573695734462185159802905),(181,34458186293667915832246299),(182,76171514150199426742018163),(184,100061665476633),(186,1135024763506229351),(187,252553672137058329290067755014),(188,136347495440431),(190,788223404620783751),(191,828762948495392889),(192,824194469963718682),(194,100617059360889),(195,4746653365566952287872490845470835),(196,630798),(200,102258943934511),(203,31339235852329),(204,869296992932020240),(205,138552827674776),(206,2028389531003566467373077434023942),(207,76166569679625006266794010),(208,1819518574713471015),(209,842273745968218226),(210,224855966629911),(211,8486322008206566834190),(212,16712106153),(214,15705358383),(217,264949393471234821048244518918),(219,119859250954262),(223,10994520702001000833034),(224,102815948431406),(225,10994736881380184383498),(226,8486484121303363805206),(227,1035927976699158551),(228,1116979029519302672),(229,1842002486446235662),(230,1630255),(234,4427677980590506115106),(235,9335092926828998901894),(236,450395700019347470),(237,517972787127312410),(240,32945368614000418885812230),(243,54979943850018),(244,8634058111278113284122),(245,981890284365807643),(246,1058466323385303154),(247,7248633891),(249,138555109884056),(251,477436542123049030),(252,127005874454574),(253,138551351279680),(255,6863013036624194723886),(256,1139512972521398418),(258,139101174407282),(261,14429634607),(263,30226503122065010582437894),(268,102816485187731),(269,6107512851),(273,9298194926832661831741),(279,128108541436114),(280,517946396297633818),(281,309521281802273096545872609314),(282,3689758690139911241746),(283,517973337956999210),(284,9150620951152436109334),(285,58035302048270407935983643),(286,3691661007475349764659511394893834),(287,138548129792015),(292,37782879916581337575055394),(295,8670816494190054449266),(296,986390583311278194),(297,11289920813158069854226),(298,34456525915544701768908806),(300,4575242939726568144924),(301,2150183024130998385228195511517224),(303,16712007737),(304,517970588104056854),(305,102816619585650),(306,1035946124077359225),(307,8080511658485520719895),(308,837769598330101906),(309,134704335314994),(310,819754100241612915),(311,837768498751094899),(312,139104932561010),(316,13724936103172116332626),(317,54981688573979),(320,120410953375858),(321,517972787932651562),(322,136347160207447),(324,16980582514),(325,76473708729631534552023155),(326,309515235623459345283357622297),(327,1117019164310503472),(329,8486367031561879601216),(337,74962034928281280326819930),(338,4243233078741328805926),(339,139104060186781),(340,119859250954267),(341,824256599686324359),(342,75263565208732507506360435),(343,139104932405362),(350,2170465433734650055646644197867538),(353,1837537374692499556),(354,309515235365168893407090982937),(359,981886985562406939),(360,2028399433919380983149711151349784),(362,986391134678147211),(363,1139547607003398258),(365,100059920597039),(366,1035934027704221720),(367,95664223035426),(368,224307083665437),(372,4243228575144587485218),(374,136901345615986),(375,224307083665484),(378,9187239741167089385617),(379,1116994424628682904),(380,139101845553323),(384,4362559535),(386,7869822533871926741820352751681559),(387,7158178972145177116786),(395,1121499123901980838),(403,35738087776285),(405,981901281160478835),(406,309517352276634317415055220770),(409,623992508823287660575994593306),(411,139104933027954),(413,563013182521401435),(415,2515266397298923014271456770277404),(418,212942008510136900825406062598),(421,1035927979517730870),(423,1761297),(426,128657559011467),(428,120410953146515),(429,138553096405056),(431,1139514620849135755),(432,792727004046802990),(433,1017933924591100018),(437,119858982518838),(441,8634112156672665083962),(442,120410953179283),(444,119859249913883),(445,8670956121172806443162),(446,9298280535914895179891),(447,76471457997163812218822770),(448,8634112154473641828406),(451,118211795902578),(452,216060746367048),(453,27506235501955558878150674),(454,70730646814484620961644594),(458,139104932905173),(459,116561924391106),(461,120410684416114),(465,134697892724818),(467,614087780800692631159679533176),(468,119859653607488),(470,126456119214201),(471,126458200129735),(472,126457260597382),(475,8633639236377707446312),(477,297137347494716228791800496162),(478,1117010367546581018),(479,68726657990698),(481,563016481593188412),(486,16980541613),(487,8486020244494430691400),(488,58829979664395),(490,9187320822454533054599),(491,107214867447922),(492,134704335839346),(493,247605539200129040543652315146),(494,128656552321162),(496,1135043456009134108),(498,539796867865422256148159406139),(500,30225949548601065989029894),(501,517946396431958042),(506,4966629423),(509,517967838720516115),(510,1116998272919207993),(512,1522266157846519826),(513,1522279351986053138),(514,309519770349819128640803627054),(516,1139547061006008435),(517,119856431587350),(518,981902930495455347),(519,124259109585010),(521,76473745587105728426328178),(522,120410953269362),(523,8486484175187554664563),(525,70730241085215083955568755),(526,8634062632476437217395),(527,450407796190756887),(529,745483),(531,54981420138519),(534,139103993028781),(535,2028401908288117789427740214116358),(539,8043338911974282559516),(543,986405980367044723),(547,3948067134974747607087),(550,1121514516997619865),(551,1349352994639156642906103900454243700136312866),(556,120410080493651),(568,194620672491619),(569,9335174026812032729202),(570,194621209395299),(571,35737282363430),(572,15705358563),(573,139104932552885),(574,3691102215),(575,9335174026260800667842),(580,1139535512979595432),(581,58640023505268317957251218),(582,842273747646120104),(583,98967590625448),(585,1017933926738837618),(586,9298140900135176994903),(587,136905574105288),(591,68726658187355),(592,68726657916975),(593,9039890947661952901162),(594,247605841542286926641138581510),(595,9334894774494520754291),(597,100065222246415),(598,120410953392282),(599,130306826453197),(606,8080516178031825715357),(608,70730204092665331416711215),(609,950359589014364275),(611,128108541313192),(617,8486484121854327742506),(620,64986625821844686924595315),(621,1139531114798792861),(623,8670956103025092648983),(624,100617461899411),(625,15089648340169805389834),(627,37783175091530655351660599),(635,14905446625006609326090),(637,1103484175300837491),(638,4464630038625643847727),(639,130307833036972),(643,309521281802273096545872601122),(649,69521278273011672465014826),(654,1892374),(655,9335174021861613166706),(656,1761327),(657,100066028134454),(658,1117012560194265110),(659,517963990765748283),(660,1121520564580032626),(663,986372988507799602),(664,58639839069350577686233202),(665,119857237590032),(666,20771621605574722358410737808524582946),(667,112434676561689027270869044),(668,1675407239156768820),(669,56826413437437135541125235),(670,15435751459),(671,1139547610090455154),(672,126458267320520),(673,3689641581156973805602),(675,1098984973653106802),(676,30225949719742799295889414),(677,120410952753266),(679,968389380820852888),(680,450407796593410071),(682,69520318695538267999698986),(683,262473513392659557448776220682),(685,136904767873081),(688,6936818044912748806259),(689,126453501706266),(692,16616668450029234759063359578326515718),(695,64985297345479569671209010),(696,139104932602037),(697,1751918947952836614),(698,842274297670066290),(699,74960263824607592638070807),(700,1787947744971800582),(701,14315123789751604543522),(702,1099002566443196530),(703,1823976541990764550),(704,1841990940500246534),(705,15089887040847405711394),(706,9334921798841533825192),(707,1139510773296545907),(708,32342455433363877276082186),(709,1269807),(710,2028374673607142817089751238328326),(711,247613095872062435605732212742),(712,139104932520117),(713,846779546565165170),(714,3187015),(715,70730093367145103488409654),(716,139104932503731),(717,247604632505755320172889169930),(718,1135026965347786779),(719,986390583311220822),(720,3186987),(721,1171482),(723,282268767068293895154347204623),(724,3350827),(725,7158178969948368552070),(726,282280554095039643588122443794),(731,626472924513724994056789401772),(733,138550948094010),(735,1035908187906162790),(736,1035947775424675854),(737,3219787),(738,1139547610761625714),(739,15502893115),(740,224307083575368),(741,968356390236905570),(742,7181451341),(743,224308761665636),(744,76473708729631534216478835),(745,76473708729631534216519795),(746,8338874179505261527154),(748,15704219683),(750,119861129666661),(753,4575242939725829963804),(755,1116972981198831736),(756,1859759),(757,986406527370879090),(759,792727002435403815),(760,4362461226),(762,463901001410535466),(763,539759690702924679678257225734),(764,1053962721878720659),(769,9334921798841869369497),(770,58830785044567),(771,120410952908914),(772,1121520564311597170),(773,986394433816969373),(774,9297978734806611484720),(777,846779546564911218),(778,100616656707630),(782,30226503189641546055172102),(785,9335110950026084720754),(786,8338914727844826472562),(787,8486340029207381065789),(788,1139547610090717298),(792,1103481976277581939),(793,6899902032168378056819),(794,4362526761),(796,7181254691),(797,74960263824607593108029496),(800,8670956105778502656114),(804,120410952876146),(805,126458199736422),(807,579425458483194323611368767535),(809,579425458704555252495883436079),(810,58829979664410),(811,4243233054552609906714),(814,213312437256283),(817,9297996782740225589302),(820,15089887047994768236578),(821,864793387063525432),(823,819735405792378934),(825,837749804301860922),(827,864771402066083904),(829,58829979664443),(830,14362820729),(831,981886985562406926),(833,8043618152194549227575),(834,76471457997162163891142791),(836,35737282363427),(839,6751801091344908345358),(840,522480784801194034),(842,1117012562409250891),(844,1842004686878818314),(845,7932937721842857205875),(847,247614304170548639289955237906),(848,1139516821147631786),(849,8120705071),(850,6752310067928904155270),(851,17531121683048928624328710),(852,118211594100883),(853,224307083575321),(854,1842020078632157194),(855,213311967297608),(856,1842010732783394834),(857,630832),(858,827440),(862,1842004685469474822),(865,1841990941238583302),(873,224308761493576),(876,1823983689890152463),(879,1751930493898776586),(887,1049465171444301974),(890,224307083542557),(893,27202970916779489044348943),(894,1597526),(895,1892398),(897,3689641575109122867214),(899,37782621536066815012438050),(901,9150422765828649181232),(903,264948790447220592726694248454),(905,4612136426222840463382),(906,2332732146364311439159080280834063),(907,3689641581156973690902),(909,58830449238027),(910,19109802622441666067871925993745006618),(913,247603725516224686323537100806),(914,129199327682594),(915,14698561583),(924,30225802114279857715429405),(926,101),(945,136904768495769),(947,6980165667),(949,3154460689),(950,136354878128230),(952,6107389974),(954,7158178974346951868550),(955,1035947773545725979),(958,58639802162356030840946826),(961,6107389966),(963,4362534959),(965,9298023770806375309376),(966,517963990765748250),(968,136353804664890),(970,8120705072),(972,544971292731129894),(973,9150638968851158327395),(975,486447588393173007),(977,1925166),(978,3691192334),(980,68723839295544),(981,851266649557827642),(982,1053958323832209555),(983,963850593868234838),(985,1794243),(989,136353804632118),(991,1139513521673158810),(992,1121496924475826326),(994,59927343505434),(996,30226503135596701259284486),(998,1925135),(1001,1139516821147631770),(1002,7932924192900087103622),(1005,68723839205405),(1010,1035930179346415643),(1011,869297543829495962),(1015,481918149437284378),(1018,8486484158686758821927),(1019,102816753819802),(1024,9150639008432972570679),(1025,68723839295535),(1028,68727597441077),(1029,66524816007216),(1032,16980025523),(1033,120410617634963),(1035,517946946456313882),(1037,517972787932512298),(1043,139104597057723),(1044,1450092),(1045,5838856217),(1047,8389484592),(1048,14698561550),(1052,8634112159971199967296),(1062,16980475965),(1068,136354072600696),(1073,68726658187338),(1076,213009),(1077,3959660566),(1079,385050),(1081,7248601161),(1082,180241),(1083,5838921754),(1088,100616656593031),(1089,66527366496326),(1090,5838921742),(1091,136905573720217),(1094,481935191867539503),(1095,10402586679),(1097,1663046),(1101,47832514355250),(1111,6912925770),(1112,562985691509047338),(1114,14429634574),(1116,1761294),(1123,139104597393612),(1125,9334899244554747576369),(1127,50031738937369),(1129,66524816048183),(1130,139104060186811),(1135,1040449725516660871),(1136,3691200537),(1139,1237018),(1141,9297978736459637071932),(1145,6107144206),(1147,1139516821147566234),(1151,6912925710),(1152,8389484648),(1154,1135043461982617789),(1156,68723839295536),(1158,1468229559387766856),(1161,127008022642823),(1171,139104932561077),(1174,1486246157188956230),(1176,106115490054193),(1181,9150404801458388541468),(1183,138555109884024),(1184,1058452027854921882),(1186,116006262300722),(1189,14698102859),(1195,12415672380),(1201,127008023060630),(1203,63227757641747),(1204,851283146124779574),(1209,981884781506158646),(1213,35738087759897),(1215,102816485294234),(1221,103366643761299),(1225,9298023808193931911324),(1239,517946396499173414),(1240,29922832695026112912244742),(1242,563016481593163832),(1243,806213060897169490),(1245,120410617364555),(1246,5838921775),(1247,68727262240828),(1254,463901001343385614),(1255,385046),(1256,3691372569),(1257,463901001410535438),(1260,1925142),(1272,824256600088977543),(1286,213003),(1288,7181393990),(1289,7181393934),(1291,968374537145409671),(1294,16913219740),(1298,1139513522210095274),(1300,968389380820631698),(1303,1139531114798727325),(1304,1139516821147680944),(1311,517972787932479526),(1316,134704335896755),(1317,16644751512),(1331,138552559239322),(1333,819740898048262171),(1335,517972787999858726),(1342,1135033558256771143),(1344,101167351849095),(1345,1135043460975263849),(1348,1117021365884239977),(1350,1116991675178483832),(1371,9150404784419448447030),(1372,1121502422705234089),(1373,66528238952504),(1378,120410080764061),(1390,136904701386921),(1391,517946396499173398),(1395,810742502202212376),(1397,846779546028318867),(1402,481918149437308975),(1404,117659959230487),(1405,8633913996085943459883),(1407,1035926881885814886),(1408,130305751867434),(1411,47832514355238),(1412,712718),(1417,4362567727),(1419,90068884541281916531621932),(1422,7932973744041330139274),(1424,950361788171845811),(1428,118211594313875),(1434,307044495029306080585079726114),(1435,11878653994),(1441,139104932503705),(1453,7158165463545855164550),(1454,573487),(1457,138553096011792),(1458,68726658187306),(1460,270248417060904986),(1469,792729753094307879),(1472,14698102798),(1479,2029367053930761338907),(1484,112434676557185976996626482),(1486,3154403342),(1488,3959660558),(1492,481917599077490714),(1496,981902378725490711),(1508,138554170359914),(1511,4243233079294842822703),(1512,1035934027435786268),(1515,9150620990736599302200),(1517,139104597057717),(1518,99517682008208),(1528,1117012566838542363),(1533,981890832175677456),(1534,138555109376120),(1540,126454038577239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202c3358b3517ad 0x8c01e86b70116 0x1b8433886d7029e 0x140c018403d82c2) (w 0xbba018c1790002 0x1f41f78581078e 0x1ccc34987430742 0x4ac3c1801d018a)) (q (w 0x1ccc3a780310146 0x8ac11485688063 0xc120bcc54300fa 0x4ac0ac806f0dbe) (w 0x233c33286430392 0xc43658783064e 0x5843a186930e66 0xc601e814f0046))) (q (q (w 0x56635f86550d8d 0xc320e4c7cd0259 0xad412083710052 0xeb40bf8185142e) (w 0x4ac05b812d00da 0xc40b0886f0002 0xc433e814f007a 0x1b1402d872c8053)) (q (w 0x16e015873d0d0e 0xfdc0ac867b0d05 0x4ac05b80b10baa 0x28a0c2c4c908f2) (w 0xa402d8185077a 0xf4018802302c2 0x16042ef4029829e 0x192433e40318806)))) (q (q (q (w 0x4ac05b86e1007b 0x16e0118029029e 0x12bc120884d0611 0x72423c83dd0926) (w 0x181c140845300ba 0xbbc1e488ae80bb 0x1d3c3aa807d0b02 0x52a0c2c7430d26)) (q (w 0x612164c05706aa 0x4b400e81c90876 0x4ac02e80a3018a 0x4ac05b803c80bb) (w 0x16c02e875d007b 0xa40a7802302c2 0x160202dc8590053 0x1761d685cf0032))) (q (q (w 0x1720a7c1910f45 0x19c436a810301fe 0x1ca402e41858dae 0x41408080fd0d02) (w 0x16c0e48185060b 0x18ea0c2c1610052 0xb3c08d86d5057e 0x19c42bb86d4861b)) (q (w 0xc2c165823c8647 0xca430687a90236 0x1324437807d0646 0xc34096812b1012) (w 0xa42af818500b6 0x40c0b9825480b7 0x22c43b8b071136 0x58436d86d50d6e))))) (q (q (q (q (w 0x157c2ce408b8046 0xc422841858daa 0x7403e83cb0436 0x1b740c2812b025a) (w 0x16c01486710daa 0x2018c4250046 0xeb40bf8019085e 0xb1c166863701b2)) (q (w 0x1ca4484836d056a 0x40407e87330d02 0xca40c08329020a 0x16e01481610062) (w 0x60408283050e65 0x58402d87910652 0x41409d405b8052 0xe2c35f40d9859e))) (q (q (w 0xc245b48143012e 0xff407480d90256 0x109401883290f52 0x22a018c05b0052) (w 0x1afa045c6e11012 0x36443b80e988be 0x16c01880a30116 0x252c0b540318052)) (q (w 0x181c05180ef0896 0x19c4011803101de 0x17202dc1610db6 0x31433886d700fa) (w 0x4b405b86490146 0x8c014805b0256 0x1760b086e10062 0xbba045c0ef0c0d)))) (q (q (q (w 0x8e423281250d5a 0x40422586930e86 0x2c5a06cc08b0146 0x94c45881dd1006) (w 0x15e400185a50b5e 0x242429e82390196 0xa44194836d058e 0x2bd40bf80008277)) (q (w 0x32c00185af04a6 0xa4429e8239016e 0xca41b682c7056a 0x3f4080844b0276) (w 0x36604580d90146 0x4ee24384850ac9 0xc4011816101b1 0x10c206cc02900ba))) (q (q (w 0x5ae140812b016e 0x9d40ee813b0b59 0xc241858193018a 0x28c484836d0256) (w 0x17419480d902d6 0xc401480230522 0x4bc04d86fa80bb 0x16c095409b853a)) (q (w 0x24601880230122 0x16c04888770145 0x2da202dc05d0d6e 0xca41b680a70116) (w 0x246066809c8117 0x112c349874f0d96 0x17402d808b0146 0x8c01881610052)))))) (q (q (q (q (q (w 0x36408d87ba81b3 0xc402e805b0116 0x722014c0230052 0x83a018c02903d6) (w 0x19c03e84410132 0x1e0c00e86ed0cea 0x7ac37b86eb0ee2 0xc601480310d9e)) (q (w 0x1bdc01e80ef04a1 0x8e01480230062 0x1c0a014c09f0b91 0x6242354031973a) (w 0x1a64092803d8bca 0x41434087290e2e 0x16e1bc82cf0202 0x1b5202ec22505b5))) (q (q (w 0x1a040a640678b76 0x40c882250b8e 0x22e248854d0a0a 0xed41dc89011259) (w 0x8a06cc5c30712 0x20423e408b8116 0x36e06d80b08237 0x10e423281a50b91)) (q (w 0x53c07c87a282c3 0x86c211857282d7 0x28441e5865d074a 0x1b5c33886db0dba) (w 0xec41ca840c82ff 0x1cec07941858766 0xfdc1c585810cf6 0x176401f84310126)))) (q (q (q (w 0x1e0c05b801d00fa 0x5fc14884250ee2 0x5ac0bf810f0d36 0x31400b410f8116) (w 0x1e0c22e804d003a 0x53c0c4c5270ee2 0x5fa0a7c3f90216 0x1774085814f0312)) (q (w 0x22c08780a307f2 0x1a043948724821f 0x1cd40c285e2829f 0x12c42ad41858e52) (w 0xca448089bf0f52 0x61c08e81848313 0xf3a0c2c0230d36 0x72605181878872))) (q (q (w 0x11bc2e68189030a 0x79c000814f0e5e 0x1b5439686810e52 0x43e011808b021e) (w 0x1d1c34b85510ee1 0x16ea0c2c45d08be 0xfa41c541eb8512 0x1f404087710436)) (q (w 0x1d1c34b83f108ba 0xa2422f842500d6 0x61211ec1eb0522 0x7ac11e80a30512) (w 0x5ae087802302d6 0x153414485070e69 0x1cbc34087290daa 0x43c0b58023029e))))) (q (q (q (q (w 0x85c0d78b7a821f 0x1c742a1819f0536 0x1d1c34b80010496 0x1b422f886f0d9a) (w 0x105a0a7c783020a 0x10c407583950766 0x28c05b80bf02d7 0x117443b80670256)) (q (w 0x19c436a86b704f6 0x1f220c2c54d0dae 0xfbc08580930766 0xe641fb832b082e) (w 0x1cf41ca84350862 0x2dc01184c9029e 0x24e3b88783003a 0x46c0bc805b0259))) (q (q (w 0xf9434087290d7e 0x314085861c80b7 0x28c2ee83f90f1a 0x1e0c0828093003a) (w 0x8c0c2805b0ee2 0x24e264810f0116 0x5e20a7c1eb0da9 0x7436687470d2e)) (q (w 0x67e3b8878308be 0xa2424a41eb8512 0x53a11ec0a308be 0x5e445a41eb83d6) (w 0x1c5c06480b71762 0x7ac34087290d7e 0x43c0118093029e 0x176439e81788127)))) (q (q (q (w 0x1dc400e80b70b2e 0x4140f480a30f06 0x3ac25a856e83d7 0x173405b8bb1019a) (w 0x92c38b80bf08de 0x1a0439486bf00b6 0x15340c281eb0e5a 0x24c087808b0046)) (q (w 0x11e4209819e80b7 0x1cd20c2c23d029e 0x1c5c2838bb10826 0x1a0439486bf0e5e) (w 0x11e402d814f030a 0x22c011854d0126 0x141416f405b821e 0x1442045c6710dae))) (q (q (w 0x120c0184093844a 0x404282250126 0x101c2a040318a0a 0x1c4c09281808127) (w 0x14f439b87510652 0x163c1fd8580821f 0x2e4097812b0102 0x1b741b985cd0d56)) (q (w 0x18b402385030886 0xd6434d82ad0ce6 0x40e486710dae 0x112c01186db0322) (w 0xd7c0bd8214808f 0x18422b812300be 0xb9408f405f8222 0x17e02f813c80c3))))))) (q (q (q (q (q (q (w 0x1d2c33483bb0051 0x18f4281897b0886 0x8ac1148001055a 0x1cdc343814d03ce) (w 0xf32014c3590a9a 0xdb417f85190a56 0x136400783f7056a 0x4b405b87d50862)) (q (w 0x18434d8359025e 0x186c0ad805e8223 0xfdc295851508de 0x140c0078355079a) (w 0x51c15a805880bf 0x2cc02f8b5b0292 0x1134088806d072a 0xd3c1ac859104de))) (q (q (w 0x16c01880470052 0x16601180610d36 0x110c48486690da5 0x1a2c31f875712f6) (w 0xfa403286aa80bf 0x6242e686970c8a 0x1cf4156805f08de 0x22e4040807d0a06)) (q (w 0x11c014835900b2 0xa6011805b0062 0x11c01483010001 0x131a014c05b0062) (w 0xe542ae841d071e 0xb9c584810f0a06 0xb8412c40599812 0xbba02fc3a10e7a)))) (q (q (q (w 0x17c19484650276 0x2c24040807d0b02 0x16202fc3a112ce 0x1cdc0f3800100c2) (w 0xa4051853d00be 0x16c2258023008e 0x17c37e40298062 0xa438486d10cf2)) (q (w 0xa6018805b0896 0x7b423c854b0591 0xc406d80478502 0x27202cc05b0052) (w 0x1b6c030c3a1083e 0x43a059c53d0dae 0x2c2439e828900c2 0x164051853d0166))) (q (q (w 0x16c01480310896 0xa602d87b30046 0x4aa018c2811061 0x160417040598136) (w 0x46c4b3807d0e2a 0xe84066888510ee 0x1b5c33886db0d6e 0x1a7c2408b9880c3)) (q (w 0x3f40c782b70c02 0x21dc0a8889b00ca 0x1d5a04dc24b019a 0x1c4a087c73b080a) (w 0x33404d83290276 0x1af450685808137 0x1c4c17789670196 0x1b0436683a108ca))))) (q (q (q (q (w 0x18429e809b0d8a 0x7541b741118146 0x5e435e812c823f 0x17400041238236) (w 0xc942b441478a0a 0x764589810100fe 0x51a0adc6350cae 0x4fc04d41478052)) (q (w 0xfdc1d1409b82a2 0x1920a8c541092e 0xecc2e480eb0172 0xe042e6871b02a2) (w 0x79c00085030d8e 0x153436086b70cda 0x1b0c47040b9884a 0xecc2e485e301d6))) (q (q (w 0x1b741b985cd02a2 0x64408d80010a06 0x112c2a686d70ce2 0x51c05c84250abe) (w 0x5ee011805b0052 0x26bc24d84b104bd 0x60609f81450d0e 0x1cf40bc81230079)) (q (w 0x112c091c11b064e 0x12bc2b341798abe 0x146c29583f7118e 0x6040bc41858a2e) (w 0xa402d80b902f6 0x17a05cc023028e 0x18404d86c50cda 0x15340a380b90146)))) (q (q (q (w 0xa402d844b0046 0x1b3440186fe80bf 0x186014805f0d6e 0x43a04dc6970245) (w 0x1cf40f381230312 0x1a2c5b286968173 0x2e4087c141028a 0x184225808b0a02)) (q (w 0x186011805b00be 0x19b436681610e25 0xdea045c6c10d6e 0x91c1d9830901de) (w 0xb1436382d30892 0x193411485b50bc2 0x119406c81930312 0x198c19484691212))) (q (q (w 0x1b0435b866d0d9a 0x2e6212844b0a9a 0xdf206cc28d01d5 0x18d406c83b30126) (w 0x1b5c33886e308ca 0x24e05c84250a9a 0x1cf404d818909cd 0x44405c844b0126)) (q (w 0x8c2a6805f00c2 0x802030c02900b6 0x24e314853f0736 0x1b0404981610d99) (w 0x11e405380a30cda 0x29c051809d09be 0x24e22586c50cda 0x26e0c7813f02ed)))))) (q (q (q (q (q (w 0x2e63b88bfb036d 0x104c13880e10b6d 0x19c070c01b066e 0x102c04680b880cf) (w 0xd3c09c8b62811b 0x10c41fb867b008a 0x140400680b70036 0x19e0708067011a)) (q (w 0x46c06f845d002d 0x12436b86710daa 0x334097812b011a 0x14a00bc0670146) (w 0x404280f917f6 0x1474191834f0a0a 0x1e42029c0170036 0x14c05180cd0a4a))) (q (q (w 0x4e42554017802e 0x1adc0b887830c56 0x6c00b80538d7e 0x10d40e68000802f) (w 0x28c05b80678a0a 0x18b2046c08d019a 0x184407980e18272 0x1b5c06f88750b02)) (q (w 0x3da075c4230ce2 0x10c44898043014a 0x18b44b182f315ba 0x2dc06680bf0146) (w 0x23436a811b01d6 0x37c1074017802e 0x110408d84230aee 0x1b5c33886e10daa)))) (q (q (q (w 0x5e00d8017011a 0x5e00b801b00a5 0x10e1cc894b07e9 0x443780ef086a) (w 0x33405180b70a0a 0xa8200bc51d002e 0x92c56f80fd0136 0x19c21380a280a7)) (q (w 0x6c33686c1016e 0x8d200bc51d002e 0x19e066812701fe 0x1b1c57d8b650d99) (w 0xcb43a8408d8702 0x2e3c09f816f0e6e 0x6e4046824b0cae 0x13a4153864c811b))) (q (q (w 0x1b1404282371742 0xf204dc1b90036 0x40409f8699010a 0x92c32b8b8f01ea) (w 0x2342af81b90136 0x112c00d8017001a 0xd042bf85bc807b 0x1fc03d8097048e)) (q (w 0x1dc444687ef0f8a 0xb3c33f8237023a 0x1b14336836b0d7e 0x5c00d81b906d2) (w 0x22343fa8b8e8137 0xf404d824b0cae 0x5c00d808d0abe 0xcca01ec00d0372))))) (q (q (q (q (w 0x1dac307813714d6 0x6c000800d0372 0x14fc1cd8268811b 0x26e21d86cb0c52) (w 0x2b4051808d040a 0x11e4000803d0036 0x9243a8408d802e 0x4ec3a340a58e6e)) (q (w 0x87415082ff094a 0x294223816f0442 0x3340068101021e 0x4442807f10ee) (w 0xa9c580845681bf 0x88410e84a481d7 0x111c0b782a101ef 0x37c075865f0cb6))) (q (q (w 0x21ac077810100fe 0x2340668877110a 0x2b4051800d0372 0x6c23c8001007a) (w 0x169c3f7408d802e 0x19b433f87711752 0x3400d82cf0d7e 0x37e0468001007a)) (q (w 0x23c34087290491 0x120424d40f9820a 0x50c05280f70906 0xa6403d81b90406) (w 0x4ac5d4812d0192 0x1fc07b40a581f2 0x5bc4e68729171e 0x1ddc0828101088e)))) (q (q (q (w 0x65425240f98372 0x47406885370906 0x16f42ff81e30682 0x1ec36c853f0406) (w 0x9041218299052a 0x4b406180c90286 0x3e40958ba90fde 0xda406f80a50abe)) (q (w 0x340dc801708f2 0xf60468001007a 0x2361e284590a35 0xe0409888630606) (w 0x28a052c0ef0d8a 0x3405280ad0116 0x6c366801708f2 0x12ac09b85228117))) (q (q (w 0x1b34045812d0036 0x14fc3dd408b8036 0x14ac52485190926 0x3ac2b583f70606) (w 0x3d4326835d08aa 0x2132052c01b01de 0x34611b830b09d2 0x10a413f88830a71)) (q (w 0x37e184851b0a2e 0x15ec25b809f05dd 0x16042fe80df048e 0x3440de81b50ae6) (w 0x4b400e855f018a 0x12dc39140df8256 0x145c2b7809904fe 0x3e605b83090a36)))))))) (q (q (q (q (q (q (q (w 0xbf415e84b70b95 0x6d407c8097048e 0x37c05180d1037a 0x1b0400b86c50702) (w 0x7405b801b0cda 0x28a068c12b025a 0x34405682050136 0x3423c808b014a)) (q (w 0x18aa045c01b002e 0x183c03783e9026a 0x1dc422e801d026e 0x19b4360836b0cfe) (w 0x1be00d808b0d7e 0x22e00b82dd0fc9 0x11bc04dc4010a35 0x2fc35e85df0116))) (q (q (w 0x3f408280cd0192 0x8da052c10f0496 0x145c0d084ef036a 0x7c2bf805308de) (w 0x2940978adf0542 0x3f408081fd021e 0x43c04e40538496 0x10f404580cd020a)) (q (w 0x6c02980ad0146 0x1bc01e800d08f2 0x1ca43694053802e 0x4bc03880b88117) (w 0x21cc04586bd0192 0x1ddc047868109d6 0x1bc006810500a6 0x1bbc3b14053802e)))) (q (q (q (w 0xb7431340718e9e 0x176c04d846f0ea2 0xfac0a081bd0006 0x112c05688170496) (w 0x1d42045c0a30036 0x1b4a047c72d08be 0x12c26a40a58b02 0x21cc39480a5009a)) (q (w 0x2e609684eb08be 0x191423081350ccd 0x3408780b90e6a 0x4ac05f80c90186) (w 0x32405f808b011e 0x14c43b812b0186 0x5c037800d08f2 0x14fc09a82f680a7))) (q (q (w 0x292427f80bb0a32 0x115c2b583e70a56 0xd74153830307ee 0x6c3f280eb08aa) (w 0x22e077801708f2 0x346125846f0a5d 0x191a04ec1050139 0x27206fc14101d6)) (q (w 0x34405680a3019a 0x3bc07a80df0036 0x22e00b84790116 0x1ccc2e6846f0511) (w 0xad44398abb086e 0x15b405d852b09d2 0x1ddc154835d0ad6 0x5c07a81050116))))) (q (q (q (q (w 0x2ae4038408b8abe 0x63428640718e9e 0x15ec16084bf135e 0x1c409a865f0462) (w 0x120423784cd0c7a 0x15cc00185db0136 0xc840ef8141037a 0x2b440b824b07d6)) (q (w 0x1c6051801b0896 0x1cb431e846117a1 0xd04230809a813b 0xc13f85b90bb6) (w 0x5040de85170dbe 0x92c1f5846f03be 0x3240618877102e 0x1bd421b40bb8256))) (q (q (w 0x1104259809f0b02 0x1a04394873300fa 0x104c2ea83f70cf6 0x1c404e80bb0162) (w 0x2dc06180c9017e 0x21dc095812d0146 0x1bc029855f0116 0x5c23c801b06d2)) (q (w 0x140c01ec03d001a 0x9f44a2883080a7 0x26bc0d881931362 0x11c40b789cd13a6) (w 0x1af42f685df0136 0x40407e8125173a 0x334064844b0992 0x4125803d139e)))) (q (q (q (w 0x14c000886f00a6 0x185c09c804480df 0x1ddc3fa80790542 0x5c000801b020a) (w 0x4037886f0496 0x3dc2fa406f80a6 0x99c4e740718606 0x1d8a045c86f01de)) (q (w 0xae424d8bf10962 0x17b414d85f708ea 0x1af418181b10442 0x32402289cd13a6) (w 0x5c3fa8777024a 0x27608286810036 0x4bc150807f00e1 0x1ddc3fa8729013a))) (q (q (w 0x5c00d81050202 0x1324037808b10de 0xf60298001007a 0x3bc16780851701) (w 0x6c000886f0002 0xd1201ec03d00a6 0xed437a405387d2 0x1b5c0bf810907e6)) (q (w 0x30c0648581024a 0x1b741b980ed0d6e 0x9340f0406f8ce2 0xf1428d84d709a2) (w 0x1b5422a845707ee 0x841b986b702fe 0x1b6c36e801b025e 0x3b40378017007a)))))) (q (q (q (q (q (w 0x5c00d86dd06e6 0x8607781fd007a 0x9ec36a80b30b3d 0x1be07786710dae) (w 0x8601e80170042 0x2fc31688690331 0x6c35b80210256 0x9140d94021807a)) (q (w 0x4bc150807f049a 0x2fc3b1862c80e3 0x12dc37082a500e2 0x1b5c32780bd0962) (w 0x6c35b816f0dba 0x38204ec0170db6 0x1b6c03c8611017e 0x1e600d86b7002e))) (q (q (w 0x27e01e80210002 0x1fc03d827504a9 0x4ac09782a1053e 0x40b7809d013e) (w 0x6c35b86db0042 0x13da00bc03d002e 0x274c02781dd0afe 0x30c0648125139a)) (q (w 0x1e8c01e80788043 0x1441f8403d802e 0x2762027c07d025a 0x7da00bc017007a) (w 0xf621c83a10e7a 0x1aa2028c43b127d 0x165448640798822 0x2c84314407f8cba)))) (q (q (q (w 0x12a420a409d8a7e 0xfdc4dd84d6813f 0x74400040b18a36 0x3460c180008167) (w 0x206fc1cf0001 0x84400040e18426 0x3d6106800081d7 0x1eb207bc5e90001)) (q (w 0x122c00040f983fa 0x3fe0be800081fb 0x2082c9f10001 0x285c00041118a8e) (w 0x48e55c8000823b 0x2f72092caeb0001 0x1df4000412783fa 0x5860fe85f8828b))) (q (q (w 0x20bbc2d50001 0xdfc00040418082 0x38e0fe80e282f3 0x20bdc5ab0001) (w 0x1a94000417d8a62 0x61d3800082ff 0x6060f6803d0075 0x8ba0c1c0170045)) (q (w 0x6262ae855904d6 0x636589832104e1 0x31c15a81890075 0x92c0b7829b0542) (w 0x1b3c33a86ed0de2 0x145a063c291002e 0x14420c4c4870902 0x1e1c112825f0962))))) (q (q (q (q (w 0x60c3d18289018e 0x5c03086ce818f 0x117c34c8106831f 0x1bc437c8465009e) (w 0x132400b8675020f 0x63c1258189018e 0xea0c8c01700c2 0x1bc0a7887703da)) (q (w 0x644148818307ae 0x19d4376810680df 0x41e06384c9002e 0x112c26481810ea1) (w 0xca409d8716829f 0xadc12d82950286 0x4ec3d489090326 0x1324148814f0652))) (q (q (w 0xf5c063801700b6 0x1bc08381910522 0x41c045805a818f 0x64400b80c700de) (w 0x14f4048875080df 0x1be280806e8117 0x175c2e483b51259 0x31e02786988123)) (q (w 0x2ea083c39108fd 0x1bc437988390476 0x1842af806f002e 0xb0a05dc18f002e) (w 0x1be437984eb018e 0x1820a7c6750de2 0x62405d814f002e 0x1bc00b818f0496)))) (q (q (q (w 0x1d54015874a8177 0x20e404688628057 0xfc2046c6f90de6 0x146c1ff80870096) (w 0xf2c26884ef0506 0x1bac19d86f2810f 0x2ea0a7c6f10df2 0x128c2b540bb8dfe)) (q (w 0x2bd426086f90642 0x1bcc12582490372 0x5c36786750dda 0x17a0c0c06f0176) (w 0x1b8a02fc181002e 0x60436e818f8942 0x64605d805f00de 0x43c401815b0ead))) (q (q (w 0x17c0c8824b0312 0x17e0c0806f0176 0x27205dc1410d11 0x17c148853f0b32) (w 0x240204ec18301ee 0x153411987070772 0x1b3c36b86710306 0x5c3678635002e)) (q (w 0x17c03786dd0dc6 0x894385409d813a 0x3de00b86cf013a 0x3dc00b818d0d9d) (w 0x1b740c7809d00be 0x27400b86cf00de 0x3de00b8146813b 0x56e02f82890305))))))) (q (q (q (q (q (q (w 0x119406383b90b91 0x1bb433a809d1202 0x1bc0ad86f90de6 0x22c01d40c7802e) (w 0x5c02d844b015a 0x31c0ad805f0522 0x1272045c06f08f2 0x14243a58173073e)) (q (w 0x141c2ab819d076e 0x242408782290a6a 0xaec15b83290276 0x1ea45b481010f52) (w 0x27402f808b0652 0x56c06381830a9a 0x17e06380f700de 0x200c3ab84470ea1))) (q (q (w 0x31c0ad809d044a 0x532045c06f00be 0x15340ad809d021e 0x22c248806f0306) (w 0x17e02f80c7044a 0x1be37b878b0719 0x41a045c01706b5 0x18435c409d8726)) (q (w 0x24a030c05f002e 0x1ae4011805b028e 0x28a02dc05f002e 0x2c2405b8399086a) (w 0x17e04289cf16ba 0x1cc27d40938f46 0x18bc173888702fe 0x2dc00e81ff07d2)))) (q (q (q (w 0x19d411d812b025a 0x7e437880230dda 0x20e42e6804f002e 0x17c00b86f303f2) (w 0x184014809300c2 0x6940324061802e 0xee402386d30146 0x1b3c045890106c6)) (q (w 0x1bcc37386ed0cea 0x24c01486f908f2 0xa24030805b002e 0x5c011802903f2) (w 0x5e02f806100b6 0x10fa011c0e90d99 0x1a4c08f4029878a 0x1d4202dc2250d46))) (q (q (w 0xbec00b405f82ea 0xa2c07a8a3080c3 0x19600b83490382 0x262c039c6310ad5) (w 0x5c1a480650d42 0x136c40885d08117 0x1bd2049c01706a6 0x1104051c3ed0396)) (q (w 0x20e42aa86510526 0x1bdc35c86750dda 0x8dc2748408815b 0x234c2208738818f) (w 0x1d3c39b865f1016 0xfdc08580c70d8a 0x31a07ac455095a 0x8a42cd40c7835e))))) (q (q (q (q (w 0x202c31a812b009e 0x1b143a786870e6e 0x17442a28273018e 0x3d407783130ad6) (w 0x31e00b81af0126 0xec21d82850e9d 0x6bc04980ad018e 0x202a049c55f0056)) (q (w 0x22c04940c78e72 0x24e00b81c10f46 0x1bd40f285a9037d 0x1104259828f0a16) (w 0x1bc40568651009e 0x2b603086f70dda 0x234c11582c70b19 0x1584190836f06da))) (q (q (w 0x13a424284ef00d2 0x1d9c013850b002e 0x11bc25980bd1106 0x161c5128a8c80d3) (w 0x21a4000861f01fe 0x129c02080ef022a 0x31c4694001802e 0x1b1434387370cbe)) (q (w 0x28bc000844100d2 0x157c01580ad002e 0x19a2000c017145e 0xb1c3ca86f50cda) (w 0x2034c441057e 0x63d1808b0126 0x13ac26a83c51589 0x904058846f0ea2)))) (q (q (q (w 0x24e00b811302ce 0x31e3a781310eb9 0x1d5c54488011369 0x28a07ac6c70eaa) (w 0x220c24286cd0d2e 0x11bc11b813109ae 0x11a43a840a38882 0x31c080c0a301ef)) (q (w 0x6bc006809307c2 0x16414c80b08127 0x1d4415f846f017a 0x18422586cd0df2) (w 0x1cdc31a870680b3 0x4c41e186c50de2 0xfdc085844100b2 0x4041f0811308aa))) (q (q (w 0x24c00b80f5018e 0x182c00b4059835e 0x25407686a68127 0xd84036812d025e) (w 0x594013821703ba 0x12cc05e88830a22 0x40407b806108de 0x24c1f08bfd004f)) (q (w 0x1e8c0008059001a 0xf0c47580e681db 0x18d402783da81cf 0xcf411186cd0146) (w 0xf8405681890672 0x1584089824104e6 0x39c190831d0632 0x5c03080f500b2)))))) (q (q (q (q (q (w 0x44c23483e08147 0x16405180410eba 0x1e8c00080ed002e 0x192c23780b08003) (w 0x44c09a81670482 0x48c2c24059802e 0x28e00b85710692 0x104400a853b0ab1)) (q (w 0x59c02c84550246 0x6bc0068113068e 0x191200ac0170382 0x238402cc23f0272) (w 0xf1422b80ef025a 0x1b343a8846f09ae 0x11a432f40b1835e 0x2c407bc13101db))) (q (q (w 0x7040518015035e 0x5c00087a3001a 0x5c25380a2802b 0x9e436f85fc8147) (w 0x114c07783f70256 0x11bc26b83c508ae 0x1b3434b8751009e 0x115207bc0f70163)) (q (w 0x5c4bf831f0986 0x1b3405f8058820f 0x196c06180a480b3 0x43e234801d0c9a) (w 0x13ac087887301d9 0x16407b81410096 0x41c077812d0256 0x3400a80930146)))) (q (q (q (w 0x56000854d0f46 0x160c00f82b7160d 0x21dc44282ef0d86 0x1cdc32f84ed09de) (w 0x206c26a86390d8a 0x5a00fc03b0aaa 0x97400b405984ae 0x3b61a180168147)) (q (w 0x5a087c34d002d 0x2cc00b413b83a6 0x51e18380168167 0x5a08bc117002d) (w 0x44c00b4115822a 0x53618a80168227 0x5a0adc311002d 0xc7400b41658632))) (q (q (w 0x5ce18d801682cf 0x5a0bac353002d 0x1840e1417f863e 0x60e03081be8303) (w 0x5a0c7c263002d 0x37c00b41918382 0x64e1a4801681bf 0x5a0cac30f002d)) (q (w 0xc4c00b419986a2 0x67e3018016833b 0x5a0d0c0610f55 0x3e400b41a58fee) (w 0x6c64a0801681f3 0x5a0dac42d002d 0x25a400b41b788f6 0x6f640980168373))))) (q (q (q (q (w 0x5a044c089002d 0x262c00b41bf8a3e 0x70e46a80168383 0x5a0e4c529002d) (w 0x18435341cb91ee 0x73e5188016839b 0x5a0e8ca2f002d 0x15f400b41d3891a)) (q (w 0x78603083da83ab 0x5a0f1c593002d 0x49400b41e5849e 0x7ae3508016824b) (w 0xcfa0fbc219002d 0x18408441f980c2 0x7f641380168213 0x5a0ffc613002d))) (q (q (w 0x51400b4201958a 0x80e25e8016828b 0x5a102c7e7002d 0xdd400b416182c2) (w 0x5de0bb8016841b 0x5a107c4db002d 0xc5c00b42118912 0x33e06780168427)) (q (w 0x5a0d1c1a3002d 0xb400b42158c66 0x8662538016805b 0x5a031c063002d) (w 0x190400b42238fa6 0x2ae05580168457 0x5a005c00b002d 0x25fc00b40418082)))) (q (q (q (w 0x8c63118016845f 0x5a0bcc179002d 0x38c00b42358aea 0x5ee0bd801681c7) (w 0x5a0bec17d002d 0xf5400b423b8eea 0xce0198016847b 0x5a090c121002d)) (q (w 0x1a1400b423f8f7e 0x5e01780168487 0x82017c0610e1d 0x184043402180c2) (w 0x4f458e82f480c3 0x161c247820f016a 0xd42038191036e 0x21e06f820d0292))) (q (q (w 0x364100839d1125 0x1d5c23484650cc2 0x1c841a7861b010e 0x1d2c39d863505d2) (w 0x112c37986c70d16 0x54000854d0f46 0x5d417c8200816b 0x115c0ce856c836f)) (q (w 0x8dc26b84e9078a 0x7a106c1af08de 0x8b430c80870052 0x1bc43438635023e) (w 0x542a6820d0d8a 0x1e8c04e80b5035e 0x80200ac001036e 0x2c427584d5078a))))))))) (q (q (q (q (q (q (q (q (w 0x2d400a801f81ee 0x560d780010a9a 0x119c06185810121 0x3bc08d804f0256) (w 0x1a2c39d8661020e 0xa60e8844b0d8e 0xfb451f82990309 0x4ac096846f09ae)) (q (w 0x2bfa043c10701de 0x158c31e80ff1686 0x86405f80870b7e 0x3bc0958115022e) (w 0xeac0a84087820e 0x21c1c0866f086a 0x4ac05b8115022e 0x71a043c10701de))) (q (q (w 0x143a048c12b030e 0x146a04ec4ef03ba 0x30c04b80990702 0x26604e81cc812f) (w 0xec043809d8096 0x74014844b0122 0x3bc0958097025a 0x11a43304029820e)) (q (w 0x12c0e640878eae 0x21c04e801e8123 0x7408980290a9a 0x3bc0958097025a) (w 0x1e8c0008015020e 0x1d541df875c8003 0x124c0a68606802b 0x1eec0668238803f)))) (q (q (q (w 0x7c014c03b0896 0x21e3d184790002 0xcdc29f81950ad5 0x10ac4808a7c813b) (w 0x6ac1d78039016e 0x5242ae84b1098a 0x65402b83f70736 0xbc409180e101d6)) (q (w 0x724247803b001a 0x37c00f8191013a 0xf43a5403988f2 0xf4275879e807b) (w 0x11541fb842b14fa 0x33443b888501de 0x10e4383403d8896 0x1b0436686c70466))) (q (q (w 0xe401e86b90cda 0x153400f803b035e 0x2740e4848f0316 0x1e8c04384790322) (w 0x189402340398002 0xa24014403d88f2 0xa600087a3007a 0x51a01ec06d0bdd)) (q (w 0x124c30381170a96 0x11e00087a308f2 0x1eec447843b0081 0xf415040578076) (w 0x1b3201ec0cd110a 0x3f401e806d8a46 0x1bca043c2410126 0x264c1b781a1105e))))) (q (q (q (q (w 0x1ae2049c321042e 0x1b0436686c70466 0x21c049803d0cda 0x5fc04483210482) (w 0x1b201ec54d02ce 0xf4077811310ee 0x11c02b81c90076 0x1e8c23c80390052)) (q (w 0x11bc3b640018002 0x9040e9851b05c6 0x47406e83f70562 0x37c0c8841b08aa) (w 0xa601b80d1000e 0x3bc0a688e70565 0x3442af802b0052 0x26dc3aa4039806e))) (q (q (w 0xa408e83f70056 0x1c06f841b08aa 0x11a40af4029806e 0x44c08e803d87c2) (w 0xdc01c8029029a 0xe60828a4a8053 0xdc014818f003e 0x7e00087a308f2)) (q (w 0xdc08e82ab1495 0x11e0cc82428053 0x4740898029007a 0xa601b816502fe) (w 0x146c15a836d1071 0xc8413283f70562 0x1040b3841b08aa 0x174c1b0403d8036)))) (q (q (q (w 0x85c1b8806e80af 0x1b62d1836100ae 0x1bc06e87db02bd 0x15c158821707c2) (w 0x1b415a8a8106c2 0xf4077811302b6 0x344014824100b2 0x6c01b8005000e)) (q (w 0x124c01c8036800b 0x11e400f8005031e 0x84a002c7a30002 0x4f200fc2e50c2a) (w 0x5ec24781f709c2 0x7c00d8191047a 0x2d6a014c001000a 0xe600d867712ae))) (q (q (w 0x47408280470335 0x454190801f0072 0x80c0b2817f02ee 0x40028029003e) (w 0xad40b682128073 0x8fc190808d06da 0x74c120801b02ce 0x15b40fd403d803e)) (q (w 0xd8410b81f506e2 0x51406882b50b46 0x3bc08b815b0476 0x80c3d1801b007a) (w 0xe40e980cf0052 0xe60008005003e 0x7c4068802d06c1 0x18240bb836702a6)))))) (q (q (q (q (q (w 0x63c0df836303c6 0x7c01482030072 0x6c3d18479000a 0x1e6c3a740018002) (w 0xa61d685e6800b 0x6440bd80a30ba1 0x1cf40348732805b 0x5d41b6893b08c2)) (q (w 0x157c01585130642 0xe401681728073 0x43d1808b035e 0xb40038072805b) (w 0x22c0d7803902e6 0x782003c0010f46 0xdb40ee82c7009e 0xac01c80ad06de))) (q (q (w 0x5d4120818b0312 0x85410c80130642 0x104117816702fe 0x157c3d1808b000e) (w 0x4c436640078002 0xa0c3a8402d8d8a 0x134c1f184eb0bc6 0xe606381890882)) (q (w 0xf8401ec13503e5 0x340638101008f 0x18d40fc40578f46 0x50c27584ef0d9a) (w 0x404073803904ee 0x134c24280c7029e 0x6bc02b805981ea 0x15e00080070f46)))) (q (q (q (w 0x104013c027008d 0x59a023c7a3001a 0x3d402080e70642 0x1c02b80470f46) (w 0xf6401a40078002 0x88c005817d0ad6 0x6e435f40478326 0xc840ba83a911a6)) (q (w 0x1bac33a807680af 0x1a622086b90dda 0xf6421d803500e9 0x15c0be81730ad6) (w 0x402380b308f2 0x16240954047800e 0x1b2c399804f04f6 0xac02387430d26))) (q (q (w 0x11e059855f0002 0x40e580570081 0x2872023c04702ce 0x2414088403d807a) (w 0x13c052406d832a 0x1522037c7290e6a 0xe5c05083d107be 0x30c21a83ab00de)) (q (w 0x1e6414e813f016e 0x110439e8019057e 0x5434a875480df 0x5cc120802300de) (w 0xe1c01e835b00da 0x18c0bd803507ee 0x6bc00380510076 0x402380b308f2))))) (q (q (q (q (w 0x41028a1c800f 0xd6a00ac007008e 0x4011801511a6 0x59c1908041008e) (w 0xa6405e4007800e 0x4ac0808039011e 0x19400680c70046 0x6bc000800701de)) (q (w 0xa0c35f40158166 0xafc46540358d8a 0xa0c39940399016 0x144c01a80390e9e) (w 0x1642af802b09a6 0x6bc059819d002a 0x24fa00ac001000e 0x54006808b004e))) (q (q (w 0x592013c0010f46 0xd602b81c100e6 0x3240278097005d 0x1b2c00287330256) (w 0x3bc2af802b006a 0x400387a3002a 0x77c1b74015804e 0x12c04b81cd03ba)) (q (w 0x53c095812d0192 0x9c00a802300b2 0x1c07780010f46 0x1b7c32e8044802b) (w 0x4dc02681350956 0x6bc06f84d50232 0x3bc096812b03de 0x7ac1ec8430804f)))) (q (q (q (w 0x3bc09580b7004e 0x11e4031800d000e 0x13a40fe87a30e7a 0x54000800b0386) (w 0x1b7c1e486ae804f 0xe40f784d5009a 0x8a404840358882 0x7440580c3006a)) (q (w 0x10ec22e80fa806b 0x4b401a86bf02b2 0x1a4220873d0256 0xd62af802b00ae) (w 0x1ccc095804f0b11 0x1cf401a86930d96 0x54013855f0056 0x400380ef0f46))) (q (q (w 0x2e40ab8734802b 0x32406184b30ece 0x2e43ae40278256 0x32406180270d26) (w 0x34c3aa40278256 0x54011808f004e 0x1c07780010f46 0x172436185e2800f)) (q (w 0x11bc2e681510766 0x1ca4396872f0236 0x9ea00ac6bf0d02 0x54013c73d0bb2) (w 0x9e200ac7a30abe 0x11bc2fe85db0802 0x1cbc02786df0006 0x25c35f86810e5a))))))) (q (q (q (q (q (q (w 0x10942a6816a806b 0x1cf422e812b016e 0xe405f81708073 0x4ac096801d006a) (w 0x157c2a68425002a 0xf3c39640158f46 0xfe4085827a803b 0x17740f48439003a)) (q (w 0xa243d180150076 0x2ba00ac001000e 0xba01ac431072a 0x13c08d802f8436) (w 0x1d443ab806b08de 0x60a01cc7a30e6a 0x21cc0ee86af0b42 0x13c09884eb105e))) (q (q (w 0x1ca4396872f08ca 0x8c01c845f007b 0x4dc1ad40398f46 0x196443984b701b2) (w 0x119427589010c2e 0x1cbc39a834f08d2 0x10942a686810e5a 0x15cc32e40418e7a)) (q (w 0x1ac211811b0436 0x117c39e86970eae 0x9c0e240418082 0x10401d8877019a) (w 0x5401c87a30046 0xba003c0070002 0x1d443ab806b08de 0x9042b740158846)))) (q (q (q (w 0x11bc2598265023a 0xdc399872d0546 0x13c10d80988073 0xdc00c83cb0506) (w 0xf2c21d807e8083 0x10639e84410082 0x141e5804f005d 0xe401b80190082)) (q (w 0xae2af802b000b 0x401580051791 0x2412002c7a3000e 0x5ec0ff812102f2) (w 0x103c08e80db0052 0x140c780ab03aa 0x1c00087a308f2 0xb9c21e8ae6800b))) (q (q (w 0x2d6c3d7815502a6 0x8f40bd402b803e 0x3bc0bf402f8322 0xde05b80cf0256) (w 0xfc0198035047d 0x492019c02f006e 0xcc009c0130332 0x1ac2019c01f0b22)) (q (w 0xe8413082ef0252 0x1d2c397872108ba 0x7201ac73d0d16 0x18200ec7190872) (w 0x6640b280398482 0xaca007c46f001e 0x3c01580d10072 0x4c017803708de))))) (q (q (q (q (w 0x3e3d18035003e 0x3c38f802703b5 0xcc2c88035003a 0xf439a400f8f46) (w 0x28441d280148027 0x2f24009846f093e 0x1e8c000800f011e 0x2872007c007000a)) (q (w 0x2ac06d802f0242 0x43d184790a7e 0x1c002800f031e 0x1cd4098872e8003) (w 0xb436340058e5a 0x3e0d78166800f 0x1932000c6ff0001 0x4e36686bf08c6))) (q (q (w 0x69a00ac2eb06ed 0x130c594401d810a 0x7e111800b04da 0x4dc27284571439) (w 0x7c0d78001003a 0x170200ec001035a 0x2141f081bd11e6 0x5fc26180a90862)) (q (w 0x72c0008205042a 0x2a0c5e7401f803a 0xae36687510eae 0x1704348852b0351) (w 0x10c401d8085037a 0x39412084c30152 0xb60d8821502fe 0x81410a80f914cd)))) (q (q (q (w 0x7400f802d0396 0x84096401d8002 0x86042801f825e 0x1bdc35c84fd0de5) (w 0x1324010402d8de2 0x1ae4010c6f10cea 0xea017c001003a 0x1c405b80cd086a)) (q (w 0x43425b8399054a 0x5bc01786f30ca6 0x7437886b90dda 0x76000805d0002) (w 0x1b04017c1e70d71 0x16840c040338cda 0x9142ef809a806b 0x3340d985810676))) (q (q (w 0x6ec03880970192 0x20e40b78131096e 0x1bb437c86f30ca6 0x1d4201bc6f10cea) (w 0xa6a01cc74b105e 0x6ca01ec245056e 0x32410f8a6f0906 0x4bc4e9801f012e)) (q (w 0x7a01ec141007a 0x2cdc0e7401f973a 0x24c42fa403f835e 0x87427a850e8083) (w 0x1160c4852d089e 0x238435986c30d55 0x4dc10b863d0cbe 0x1143a780150272)))))) (q (q (q (q (q (w 0x1a1c3a8876b0c32 0x62407682730082 0x28c0a5803f0032 0x5cc0d7813b0482) (w 0x74076822f034a 0x8ba00cc4c90002 0x17c40104041835e 0x400e822f035e)) (q (w 0xd42bd40198032 0x13d40b482d08043 0x2aec0cb850b09e6 0x19b43658ab70966) (w 0xfc36685590d82 0x6940b981af050e 0x9cc1b480ed045e 0x19b436086c5005e))) (q (q (w 0x66000801d0032 0x574071828717b5 0x104098800c806b 0x12006c0350056) (w 0x13541e2845708be 0x1043a8874b09d6 0x17d2002c035001a 0x3b400a82170082)) (q (w 0x3c427186aa801b 0x238435987a50092 0x1a1c39b863d0cbe 0x49c09c8137001a) (w 0x3b40028015042e 0x249c0b1802c800b 0x79c01b400d821e 0x565e784830282)))) (q (q (q (w 0x77c00a807b0041 0xaec23b803d0d6a 0x89458987870176 0x9cc006816f006e) (w 0xe4493874e801b 0x2c4c3c382bf0642 0x1400686f1044a 0xd40078006800b)) (q (w 0x19b4360802f01da 0x740008019000a 0x2002c0010b16 0x133c04d4007810a) (w 0x6cc1f8827b048a 0x4b406686ed0442 0x30c0dd80030bb6 0x4bc0648001173a))) (q (q (w 0x41048207044a 0xf1422b86ea8007 0x45ce83f104f6 0xa640c4812d01de) (w 0xa5c3c3812f0006 0xe000812f0006 0xc39d81d90de5 0x10c2001c001173a)) (q (w 0xc01a82230986 0x334096803b01de 0x1c000812f016e 0x10c4b983f48007) (w 0x2c00084350732 0x21bc05b86b901de 0x1b04336812f03b2 0x21400186c70002))))) (q (q (q (q (w 0xe00285010002 0x2003c9cf0001 0x9c31b400d8416 0x5609a8a1c801f) (w 0x2dc442800d0075 0x360008085025e 0x11a4013804f0211 0x640128b5c8033)) (q (w 0x19b44e7812d012a 0x21428086cd0002 0xc00680050002 0x21434789ce8007) (w 0x14840004005844a 0x16040798344803b 0x1ba2010c0950206 0x6c00280851612))) (q (q (w 0xe00e80030002 0x40b1849100b5 0x4f40ba856a804b 0xa22015c003066e) (w 0x304000402d8006 0x68a015c02b07fa 0x273c09680b701de 0x404280030002)) (q (w 0x181a015c02b005f 0xc0fd835b0226 0xd402e8000806b 0x2be4003402b8056) (w 0x1a015c02f0056 0x1c9c0004035817e 0xf642a740378502 0x70c0fe84dd03d6)))) (q (q (q (w 0xac001800b0036 0xf600182708073 0x6c0b082811451 0xc015800b0002) (w 0x2744007886e807f 0x18ac22286ca801f 0x401e803f001e 0xe401581930036)) (q (w 0x117c0188636801f 0xc600080850006 0x6c0188b090075 0x191400080850056) (w 0x3a2018c00f006a 0x4415803b014e 0xc431586cd0006 0x3e015800f0036))) (q (q (w 0xb5c10884f90b89 0x3c00182ed055e 0xc600181ec8057 0x1e01d80cd000d) (w 0xce00080330062 0x8ac00b80d516b5 0x3c0c787c105ce 0xda01ac0330006)) (q (w 0x7ea01bc0070006 0x8c40f2832106da 0xb640d180090226 0x8d406a8881056a) (w 0xcc11580170052 0x3c0018501006a 0xc01584728013 0x740038022802f)))))))) (q (q (q (q (q (w 0x152003c0170012 0x9400386f7003a 0xb22003c02f000e 0x3c2a5828100f2) (w 0x20bc36640098006 0x11a40c686cc802f 0xc35c80010c9a 0x5c0ba8270803b)) (q (w 0x1b1c35c8225003a 0xdc0018001000e 0x3c0998012800f 0x1b0433680830c1e) (w 0x3435c802d0002 0x1a8c3654007800e 0x4003800d0d72 0x51c0b24007805e))) (q (q (w 0x72a006c00303ae 0x2c00181170bd6 0x35c46f4013800e 0x5841408013001a) (w 0x14040c9800f0002 0x2e003800b0006 0x4d428782270a65 0x400581c309d2)) (q (w 0x2e003800f0272 0x13a40cf8829039d 0x3c00381c3036a 0x2e000800b035a) (w 0x360038139001d 0xe001809f0011 0x1b32008c011000d 0x32c062866d0032)))) (q (q (q (w 0xec008812f019a 0x1404005801b0006 0x1c0068001010a 0xec4de85228007) (w 0x3c09a803100be 0xc00580070036 0xd2a008c001001a 0x6c004803b110a)) (q (w 0x11e4000800d010a 0x600380110006 0x40078015000d 0xe1c280018016) (w 0x2003c3830001 0xc41840098cf2 0xc2c5845a8017 0x1bf2001c6ff000e))) (q (q (w 0x1cf4004800100ce 0x6c00286e6800f 0xc38080070d76 0xe37f8001010a) (w 0x7c4e7802110dd 0x23fc5ae8a13074a 0x2c38080090e7a 0x21400080030e12)) (q (w 0x2c5098700800b 0x1ecc00040078002 0x197436f80528017 0x1174013812b0436) (w 0x2c38083cb0c0a 0x1c24003807d0102 0x143d1870d0006 0x873d0012))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h39 h48 h55 h56 h59 h61 h64 h79 h80 h95 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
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
  have u46 := (R (R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u44 := (R (R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u108 := (R u44 Z2223 44)
  have u110 := (R u46 Z2329 46)
  have good : Claims4 f s2575694 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1141,(R Z2086 u42 42),Z3849⟩,⟨(R u39 (R u15 Z318 15) 39),(R u82 Z1316 82),(R u34 (R u18 Z2551 18) 34),Z3997⟩,⟨(R u15 Z632 15),Z1455,(R u127 (R u119 Z2843 119) 127),Z4084⟩,⟨Z952,(R u98 (R u65 Z1689 65) 98),Z3327,Z952⟩⟩,⟨⟨(R u1 Z101 1),(R u56 Z1189 56),(R u98 Z2152 98),Z3917⟩,⟨(R u65 Z437 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u119 Z2621 119),Z4020⟩,⟨(R u80 Z700 80),Z1500,Z2958,Z4119⟩,⟨(R u82 Z1000 82),(R u39 Z1763 39),Z3517,(R u82 Z1000 82)⟩⟩,⟨⟨Z185,Z1235,(R u48 (R u44 Z2240 44) 48),Z3937⟩,⟨(R u15 Z519 15),Z1403,Z2671,Z4042⟩,⟨(R u18 (R u1 Z836 1) 18),Z1526,Z3003,Z4148⟩,⟨Z1046,(R u98 Z1837 98),Z3632,Z1046⟩⟩,⟨⟨Z275,Z1273,(R u48 (R u46 Z2333 46) 48),Z3956⟩,⟨(R Z560 u79 79),Z1427,(R u119 Z2738 119),Z4063⟩,⟨(R u82 Z914 82),Z1546,(R u46 Z3194 46),(R u82 Z914 82)⟩,⟨(R u18 Z1083 18),(R u46 (R u34 Z1910 34) 46),Z3726,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2093,Z3895⟩,⟨Z332,(R u82 Z1325 82),(R u98 (R u82 Z2577 82) 98),Z4006⟩,⟨Z643,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u56 Z2872 56),Z4092⟩,⟨Z966,(R (R u34 (R Z1729 u2 2) 34) u42 42),Z3424,Z966⟩⟩,⟨⟨(R u65 Z116 65),(R u56 Z1197 56),Z2185,Z3922⟩,⟨(R u65 Z446 65),Z1381,(R u119 Z2632 119),Z4026⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1504,(R (R Z2964 u123 123) u125 125),Z4125⟩,⟨(R u82 Z1011 82),Z1780,Z3525,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1247,(R u44 (R Z2247 u42 42) 44),Z3942⟩,⟨(R u15 Z529 15),Z1410,Z2700,Z4047⟩,⟨(R u82 (R u65 Z862 65) 82),Z1530,Z3016,Z4152⟩,⟨Z1057,(R u39 Z1855 39),Z3641,Z1057⟩⟩,⟨⟨(R Z296 u66 66),Z1282,(R u48 (R u46 Z2345 46) 48),Z3981⟩,⟨Z565,Z1432,Z2753,Z4068⟩,⟨Z924,Z1606,(R (R Z3225 u125 125) u128 128),Z924⟩,⟨(R u82 Z1103 82),(R u98 Z1938 98),Z3765,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u119 Z1168 119),Z2103,Z3902⟩,⟨Z402,Z1341,Z2594,Z4012⟩,⟨Z653,Z1479,(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184),Z4098⟩,⟨(R u18 Z974 18),(R u98 Z1736 98),Z3491,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1210,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3926⟩,⟨(R u65 Z452 65),(R (R Z1392 u95 95) u123 123),Z2647,Z4031⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1509,Z2972,Z4130⟩,⟨Z1025,(R Z1795 u103 103),Z3560,Z1025⟩⟩,⟨⟨(R u1 Z212 1),Z1256,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3946⟩,⟨Z541,Z1415,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4052⟩,⟨(R u82 Z901 82),Z1535,(R u44 Z3091 44),Z4157⟩,⟨Z1064,Z1872,Z3661,Z1064⟩⟩,⟨⟨(R u15 Z305 15),Z1287,Z2511,Z3985⟩,⟨(R u15 Z619 15),Z1438,Z2762,Z4073⟩,⟨Z936,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R Z3229 u110 110) u128 128),Z936⟩,⟨(R u82 Z1113 82),(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),Z3800,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z88,Z1184,Z2112,Z3912⟩,⟨(R u1 Z421 1),Z1355,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4016⟩,⟨(R Z666 u79 79),(R (R Z1495 u95 95) u125 125),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4114⟩,⟨(R Z995 u148 148),Z1746,Z3498,(R Z995 u148 148)⟩⟩,⟨⟨Z139,Z1216,(R u48 (R u44 Z2228 44) 48),Z3932⟩,⟨(R u15 Z513 15),Z1398,Z2655,Z4035⟩,⟨(R u80 Z820 80),Z1514,(R Z2991 u42 42),Z4142⟩,⟨Z1038,(R u44 (R u34 Z1813 34) 44),Z3598,Z1038⟩⟩,⟨⟨(R u65 Z233 65),Z1264,(R (R Z2327 u110 110) u125 125),Z3951⟩,⟨Z548,Z1423,(R u119 Z2727 119),Z4058⟩,⟨(R u82 Z907 82),Z1540,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4165⟩,⟨Z1074,Z1898,Z3697,Z1074⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1297 18),Z2537,Z3990⟩,⟨Z624,Z1446,Z2788,Z4078⟩,⟨Z941,(R u34 (R u1 Z1663 1) 34),Z3321,Z941⟩,⟨(R u82 Z1121 82),Z2076,Z3817,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2088 u42 42),Z3854⟩,⟨(R u39 Z319 39),(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),Z3998⟩,⟨(R u15 Z633 15),Z1464,(R u127 (R u119 Z2847 119) 127),Z4088⟩,⟨Z960,(R u98 (R u65 Z1692 65) 98),Z3328,Z960⟩⟩,⟨⟨(R u1 Z102 1),Z1190,(R u98 Z2163 98),Z3918⟩,⟨(R u65 Z440 65),Z1369,(R u119 Z2626 119),Z4021⟩,⟨(R Z722 u110 110),Z1501,(R (R Z2959 u123 123) u125 125),Z4121⟩,⟨(R u82 Z1007 82),(R u39 Z1764 39),Z3519,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1236,(R u48 (R u44 Z2241 44) 48),Z3938⟩,⟨(R u15 Z524 15),Z1404,Z2682,Z4043⟩,⟨(R u18 (R u1 Z838 1) 18),Z1527,Z3004,Z4149⟩,⟨Z1048,(R u98 Z1841 98),Z3633,Z1048⟩⟩,⟨⟨Z276,Z1274,(R u46 Z2339 46),Z3958⟩,⟨(R Z561 u79 79),Z1428,(R u119 Z2739 119),Z4064⟩,⟨(R u82 (R Z916 u66 66) 82),Z1547,(R u46 Z3197 46),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1087 18),(R u46 (R u34 Z1922 34) 46),Z3745,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1156,Z2094,Z3896⟩,⟨(R (R Z348 u79 79) u103 103),(R u82 Z1329 82),(R u98 (R u82 Z2583 82) 98),Z4007⟩,⟨Z650,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184),Z4093⟩,⟨Z970,(R u98 Z1731 98),Z3445,Z970⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1200 56),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3923⟩,⟨(R u65 Z447 65),(R Z1388 u95 95),(R u119 Z2633 119),Z4027⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1506,Z2965,Z4126⟩,⟨(R u82 Z1012 82),Z1781,Z3550,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1248,Z2276,Z3943⟩,⟨(R u15 Z530 15),Z1412,Z2706,Z4048⟩,⟨(R u82 (R u65 Z864 65) 82),Z1532,Z3017,Z4153⟩,⟨Z1058,(R u39 Z1866 39),Z3642,Z1058⟩⟩,⟨⟨(R Z298 u66 66),Z1283,(R u46 (R Z2354 u42 42) 46),Z3982⟩,⟨(R u44 Z574 44),Z1433,(R u56 Z2755 56),Z4069⟩,⟨Z926,Z1617,(R (R (R Z3226 u110 110) u125 125) u128 128),Z926⟩,⟨(R u82 Z1107 82),(R u98 Z1950 98),Z3773,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u119 Z1171 119),Z2106,Z3903⟩,⟨Z406,Z1343,Z2597,Z4013⟩,⟨Z654,Z1481,Z2912,Z4099⟩,⟨(R u18 Z981 18),(R u98 Z1739 98),Z3493,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1211,(R (R Z2220 u108 108) u123 123),Z3927⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),(R u56 Z2652 56),Z4032⟩,⟨(R u80 Z814 80),Z1510,Z2978,Z4131⟩,⟨Z1027,Z1799,Z3561,Z1027⟩⟩,⟨⟨(R u1 Z213 1),Z1259,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3947⟩,⟨Z542,Z1418,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4054⟩,⟨(R u82 Z902 82),Z1536,(R (R (R Z3093 u59 59) u64 64) u188 188),Z4159⟩,⟨Z1069,Z1877,Z3663,Z1069⟩⟩,⟨⟨(R u39 Z307 39),Z1288,Z2512,Z3986⟩,⟨(R u15 Z620 15),Z1439,(R u56 Z2767 56),Z4074⟩,⟨Z937,(R u80 Z1644 80),Z3317,Z937⟩,⟨(R u82 Z1114 82),(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),Z3810,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1185,Z2114,Z3913⟩,⟨(R u1 Z423 1),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4017⟩,⟨(R Z670 u79 79),(R (R Z1496 u95 95) u125 125),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4116⟩,⟨(R u82 Z997 82),(R u39 Z1751 39),Z3500,(R u82 Z997 82)⟩⟩,⟨⟨(R Z163 u2 2),Z1222,(R u48 (R u44 Z2229 44) 48),Z3933⟩,⟨Z515,Z1399,Z2656,Z4037⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1515,Z2992,Z4143⟩,⟨Z1039,(R u98 Z1826 98),Z3602,Z1039⟩⟩,⟨⟨(R u65 Z237 65),Z1265,(R (R Z2328 u111 111) u125 125),Z3953⟩,⟨Z554,Z1424,(R u119 Z2729 119),Z4059⟩,⟨(R u82 Z909 82),Z1541,(R (R Z3121 u108 108) u123 123),Z4166⟩,⟨Z1076,(R Z1900 u103 103),Z3703,Z1076⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1299 18),Z2538,Z3992⟩,⟨Z628,Z1447,Z2799,Z4081⟩,⟨Z948,(R u34 (R u1 Z1666 1) 34),Z3323,Z948⟩,⟨Z1126,Z2077,Z3823,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2089 u42 42),Z3866⟩,⟨(R u39 (R u15 Z320 15) 39),(R u82 Z1322 82),(R u34 (R u18 Z2560 18) 34),Z4002⟩,⟨(R u15 Z634 15),(R (R Z1468 u31 31) u157 157),(R u127 (R u119 Z2850 119) 127),Z4090⟩,⟨Z961,(R u98 (R u65 Z1694 65) 98),Z3352,Z961⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1191 56),Z2170,Z3920⟩,⟨(R u65 Z441 65),Z1370,(R u119 Z2627 119),Z4023⟩,⟨(R u15 Z735 15),Z1502,(R (R Z2960 u123 123) u125 125),Z4122⟩,⟨(R u82 Z1009 82),(R u39 Z1765 39),Z3521,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1239,(R u48 (R u44 Z2242 44) 48),Z3939⟩,⟨(R u15 Z525 15),Z1406,Z2693,Z4044⟩,⟨(R u18 (R u1 Z840 1) 18),Z1528,Z3010,Z4150⟩,⟨Z1051,Z1852,Z3635,Z1051⟩⟩,⟨⟨Z281,Z1277,(R u48 (R u46 Z2343 46) 48),Z3959⟩,⟨(R Z563 u79 79),Z1429,(R u119 Z2742 119),Z4065⟩,⟨Z917,Z1551,(R (R (R Z3199 u61 61) u64 64) u190 190),Z917⟩,⟨(R u18 Z1089 18),(R u98 Z1932 98),Z3749,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u119 Z1159 119),Z2096,Z3900⟩,⟨Z353,(R u82 Z1332 82),(R u98 (R u82 Z2586 82) 98),Z4008⟩,⟨Z651,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4094⟩,⟨(R u18 Z971 18),(R u98 Z1732 98),Z3488,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1202 56),Z2211,Z3924⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),(R u119 Z2639 119),Z4028⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1507,Z2966,Z4127⟩,⟨Z1021,Z1792,Z3553,Z1021⟩⟩,⟨⟨(R u1 Z207 1),Z1251,(R u46 Z2281 46),Z3944⟩,⟨(R u15 Z531 15),Z1413,Z2707,Z4049⟩,⟨(R u82 (R u65 Z866 65) 82),Z1533,Z3071,Z4155⟩,⟨Z1059,(R u39 Z1867 39),Z3644,Z1059⟩⟩,⟨⟨Z300,Z1285,Z2488,Z3983⟩,⟨(R Z615 u108 108),Z1436,(R u56 Z2756 56),Z4071⟩,⟨Z934,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R Z3227 u110 110) u125 125) u128 128),Z934⟩,⟨(R u82 Z1108 82),(R u39 Z1971 39),Z3774,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1176 u95 95),Z2109,Z3907⟩,⟨(R u1 Z417 1),Z1344,Z2598,Z4014⟩,⟨Z663,Z1490,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4100⟩,⟨(R u18 Z983 18),(R u98 Z1742 98),Z3495,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1213,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3929⟩,⟨(R Z510 u66 66),Z1394,(R u56 Z2653 56),Z4033⟩,⟨(R u80 Z815 80),Z1512,(R Z2989 u42 42),Z4132⟩,⟨Z1032,(R u44 (R u34 Z1801 34) 44),Z3582,Z1032⟩⟩,⟨⟨(R u65 Z226 65),Z1260,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3948⟩,⟨Z546,Z1420,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4055⟩,⟨(R u82 Z903 82),Z1538,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4160⟩,⟨Z1070,Z1886,Z3665,Z1070⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1290 18),Z2513,Z3987⟩,⟨(R u15 Z621 15),Z1440,(R u56 Z2768 56),Z4076⟩,⟨Z938,(R u80 Z1649 80),Z3318,Z938⟩,⟨(R u82 Z1115 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3813,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u56 Z1186 56),Z2115,Z3915⟩,⟨(R u1 Z424 1),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4018⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),Z2947,Z4117⟩,⟨(R u82 Z998 82),(R u39 Z1752 39),Z3505,(R u82 Z998 82)⟩⟩,⟨⟨Z172,Z1225,(R u48 (R u44 Z2230 44) 48),Z3934⟩,⟨(R u15 Z517 15),Z1400,(R u56 Z2664 56),Z4039⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1516,Z2995,Z4144⟩,⟨Z1043,(R u98 Z1828 98),Z3603,Z1043⟩⟩,⟨⟨(R u65 Z238 65),Z1267,(R u48 (R u46 Z2331 46) 48),Z3954⟩,⟨Z558,Z1425,(R u119 Z2730 119),Z4060⟩,⟨(R u82 Z910 82),Z1542,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4167⟩,⟨(R u18 Z1077 18),(R Z1901 u103 103),Z3704,(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1303 18),Z2539,Z3995⟩,⟨(R u15 Z630 15),Z1452,(R Z2800 u120 120),Z4082⟩,⟨Z949,(R u34 (R u1 Z1668 1) 34),Z3324,Z949⟩,⟨Z1129,Z2080,Z3842,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2091,Z3868⟩,⟨Z329,(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z4005⟩,⟨Z638,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4091⟩,⟨Z964,(R u98 (R u65 Z1695 65) 98),Z3422,Z964⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1192 56),(R u44 Z2179 44),Z3921⟩,⟨(R u65 Z443 65),Z1375,Z2630,Z4024⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),Z1503,(R (R Z2961 u123 123) u125 125),Z4123⟩,⟨(R u82 Z1010 82),Z1770,Z3524,(R u82 Z1010 82)⟩⟩,⟨⟨Z194,Z1242,(R u44 Z2243 44),Z3941⟩,⟨Z528,Z1407,(R Z2696 u120 120),Z4045⟩,⟨(R u82 (R u65 Z859 65) 82),Z1529,Z3015,Z4151⟩,⟨Z1052,(R u39 Z1854 39),Z3639,Z1052⟩⟩,⟨⟨Z293,Z1280,(R u48 (R u46 Z2344 46) 48),Z3960⟩,⟨(R Z564 u79 79),Z1430,(R Z2751 u125 125),Z4066⟩,⟨Z922,Z1552,(R (R (R Z3224 u110 110) u125 125) u128 128),Z922⟩,⟨(R u18 Z1094 18),(R u98 Z1937 98),Z3756,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u119 Z1162 119),Z2102,Z3901⟩,⟨(R (R (R Z378 u16 16) u40 40) u136 136),(R u82 Z1334 82),(R u98 (R u82 Z2587 82) 98),Z4011⟩,⟨Z652,Z1478,(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184),Z4097⟩,⟨(R u18 Z972 18),(R u98 Z1735 98),Z3489,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1203,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3925⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),(R Z2644 u123 123),Z4029⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1508,Z2969,Z4128⟩,⟨Z1023,(R Z1793 u103 103),Z3559,Z1023⟩⟩,⟨⟨(R u1 Z211 1),Z1254,(R u46 Z2285 46),Z3945⟩,⟨Z536,Z1414,Z2719,Z4050⟩,⟨(R u18 (R Z900 u2 2) 18),Z1534,(R u44 Z3085 44),Z4156⟩,⟨Z1063,(R u39 Z1868 39),Z3649,Z1063⟩⟩,⟨⟨(R u15 Z302 15),Z1286,Z2499,Z3984⟩,⟨Z618,Z1437,(R u56 Z2757 56),Z4072⟩,⟨Z935,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R Z3228 u110 110) u125 125),Z935⟩,⟨(R u82 Z1109 82),(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z3799,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1182,Z2111,Z3908⟩,⟨(R u1 Z420 1),Z1349,Z2610,Z4015⟩,⟨Z664,(R Z1494 u95 95),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4102⟩,⟨(R u18 Z985 18),(R u98 (R Z1745 u66 66) 98),Z3496,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R (R Z2222 u111 111) u123 123),Z3930⟩,⟨Z512,Z1395,(R u56 Z2654 56),Z4034⟩,⟨(R u80 Z817 80),Z1513,(R Z2990 u42 42),Z4141⟩,⟨Z1037,(R u34 Z1802 34),Z3585,Z1037⟩⟩,⟨⟨(R u65 Z231 65),Z1262,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3950⟩,⟨Z547,Z1421,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4057⟩,⟨(R u82 Z906 82),Z1539,(R (R Z3119 u123 123) u128 128),Z4161⟩,⟨Z1072,Z1887,Z3670,Z1072⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u18 Z1293 18),Z2525,Z3988⟩,⟨(R u15 Z622 15),Z1444,Z2778,Z4077⟩,⟨Z940,(R (R Z1654 u95 95) u128 128),Z3319,Z940⟩,⟨(R u82 Z1120 82),Z2064,Z3816,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1187,(R u98 Z2151 98),Z3916⟩,⟨(R u1 Z426 1),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4019⟩,⟨(R u80 Z699 80),(R (R Z1499 u95 95) u125 125),Z2948,Z4118⟩,⟨(R u82 Z999 82),Z1756,Z3506,(R u82 Z999 82)⟩⟩,⟨⟨Z184,(R Z1231 u120 120),(R u44 Z2233 44),Z3935⟩,⟨(R u15 Z518 15),Z1401,(R u56 Z2665 56),Z4040⟩,⟨(R u18 (R u1 Z833 1) 18),Z1525,Z2998,Z4147⟩,⟨Z1044,(R u98 Z1829 98),Z3613,Z1044⟩⟩,⟨⟨(R u65 Z239 65),Z1268,(R u48 (R u46 Z2332 46) 48),Z3955⟩,⟨(R Z559 u79 79),Z1426,Z2736,Z4062⟩,⟨(R u82 Z912 82),Z1545,Z3177,(R u82 Z912 82)⟩,⟨(R u18 Z1081 18),Z1905,Z3706,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1306 18),Z2541,Z3996⟩,⟨(R u15 Z631 15),Z1453,(R Z2802 u120 120),Z4083⟩,⟨Z951,(R u34 (R u1 Z1669 1) 34),Z3325,Z951⟩,⟨Z1135,Z2083,Z3848,Z1135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
