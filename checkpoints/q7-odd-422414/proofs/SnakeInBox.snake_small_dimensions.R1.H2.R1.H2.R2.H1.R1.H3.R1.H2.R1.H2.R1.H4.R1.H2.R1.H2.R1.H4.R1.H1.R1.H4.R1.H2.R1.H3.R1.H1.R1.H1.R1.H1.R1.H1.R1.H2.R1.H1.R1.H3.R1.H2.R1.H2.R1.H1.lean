import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11216124826914660876304) (lf 16443416725) (lf 3457359)) (node (lf 114910844559501) (lf 8120639541) (lf 123709890863261) (lf 117657408552976)) (node (lf 1269787) (lf 118211393151111) (lf 7584194605) (lf 131956025983066)) (node (lf 1368103) (lf 53331750412361) (lf 1990843) (lf 1368103))) (node (node (lf 13355901063) (lf 102816619602099) (lf 66526426882133) (lf 3473755)) (node (lf 12013707411) (lf 1414163272303001626) (lf 53332555800609) (lf 1245208)) (node (lf 981870491076804746) (lf 14027399305) (lf 132506990739664) (lf 136355548954736)) (node (lf 7046897705) (lf 132506252353743) (lf 3449251) (lf 7046897705))) (node (node (lf 13624254603) (lf 12416622771) (lf 51133398278219) (lf 3244397)) (node (lf 954862087250813074) (lf 499757) (lf 1612345848116068390) (lf 117659958689846)) (node (lf 1812127759) (lf 6241787981) (lf 16309313747) (lf 1812127759)) (node (lf 102266125508746) (lf 63228026216531) (lf 3178789) (lf 102266125508746))) (node (node (lf 1140973575) (lf 1396146124410372118) (lf 53332555817037) (lf 3375485)) (node (lf 118209782161559) (lf 178126521466952) (lf 66528037642281) (lf 119860592590926)) (node (lf 6509830173) (lf 43435743043599) (lf 134706416484532) (lf 6509830173)) (node (lf 8707709976289488486540) (lf 1089988771796639890) (lf 3350935) (lf 8707709976289488486540)))) (node (node (node (lf 9799024774) (lf 16174686377) (lf 48934106587159) (lf 3162451)) (node (lf 6493974569610265067656) (lf 101717107974297) (lf 995415378645057692) (lf 1179664)) (node (lf 6107127827) (lf 1035941177416278150) (lf 15906472108) (lf 1835104)) (node (lf 11342766215) (lf 62127843434513) (lf 7315628093) (lf 11342766215))) (node (node (lf 756688309946753158) (lf 102816619585683) (lf 66526426882121) (lf 3318163)) (node (lf 14161207443) (lf 12550824107) (lf 123709890896033) (lf 100066027552796)) (node (lf 1286173) (lf 50033081294923) (lf 132506722107568) (lf 1286173)) (node (lf 15637749927) (lf 123709085556881) (lf 3383707) (lf 15637749927))) (node (node (lf 11476885643) (lf 12685090997) (lf 12765570287955625000986) (lf 3457393)) (node (lf 1677910023) (lf 103916332548268) (lf 127008828350631) (lf 131953610063926)) (node (lf 1288081172219478030) (lf 14027432139) (lf 2007157) (lf 1288081172219478030)) (node (lf 4094042157) (lf 12470512451469814947858) (lf 3309861) (lf 4094042157))) (node (node (lf 9961593089371192508422) (lf 100617327796375) (lf 6241869901) (lf 3359103)) (node (lf 963853893275631750) (lf 14228750536) (lf 132506789404873) (lf 131955220676686)) (node (lf 123705863938193) (lf 12322848423038629232654) (lf 66527500640313) (lf 123705863938193)) (node (lf 11476983951) (lf 5973385299) (lf 3473729) (lf 11476983951)))) (node (node (node (lf 4764852231) (lf 1080961228892078224) (lf 12617996333166656798742) (lf 3408215)) (node (lf 7674638256168252850312) (lf 136901614297241) (lf 6376087639) (lf 85772107743256)) (node (lf 85232590957988797898440714) (lf 5973286983) (lf 62129454063665) (lf 1884262)) (node (lf 12282290311) (lf 101553310987325458780586000) (lf 208914457788476) (lf 12282290311))) (node (node (lf 1812045835) (lf 1089973376486105234) (lf 53332287332377) (lf 3309923)) (node (lf 99516071190675) (lf 1548349) (lf 15101198496) (lf 119857237147676)) (node (lf 6936696433977169445004) (lf 120410416455883) (lf 64329148424243) (lf 6936696433977169445004)) (node (lf 15637881001) (lf 132505178546321) (lf 3326235) (lf 15637881001))) (node (node (lf 86321394720907) (lf 16443220149) (lf 14832853203) (lf 3309941)) (node (lf 5838659603) (lf 4094107697) (lf 127558852591782) (lf 119859250413626)) (node (lf 270365) (lf 14832771277) (lf 8121131093) (lf 270365)) (node (lf 11879686315) (lf 118211795902611) (lf 3211569) (lf 11879686315))) (node (node (lf 13892722831) (lf 101167352037526) (lf 6510321693) (lf 3473791)) (node (lf 1253401) (lf 56630687899719) (lf 136905372803273) (lf 123159664394326)) (node (lf 123156108116112) (lf 114363102478534) (lf 1693419987324829752) (lf 123156108116112)) (node (lf 11812520078) (lf 7852466261) (lf 3178821) (lf 11812520078)))) (node (node (node (lf 10134610055) (lf 32439284424723) (lf 14430126230) (lf 3211609)) (node (lf 3422773267) (lf 1116994424494424216) (lf 778327) (lf 117657945423896)) (node (lf 120407060603019) (lf 14027399367) (lf 1657386792259289136) (lf 1966192)) (node (lf 1035927981128999046) (lf 114912858316945) (lf 3227907) (lf 1035927981128999046))) (node (node (lf 2885902347) (lf 7852171315) (lf 66526426767385) (lf 3457383)) (node (lf 99516339658901) (lf 499771) (lf 1884387) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 119860459298954) (lf 16443662563) (lf 8117414155484147122316)) (node (lf 163830185680906) (lf 1728595) (lf 3440927) (lf 163830185680906))) (node (node (lf 918828891648401546) (lf 31339772796951) (lf 14698504347) (lf 3424633)) (node (lf 100615582834835) (lf 175925887434800) (lf 62129454243881) (lf 131953878499386)) (node (lf 6509830169) (lf 15906480269) (lf 136905641320629) (lf 6509830169)) (node (lf 11879686285) (lf 120410953375891) (lf 3359035) (lf 11879686285))) (node (node (lf 1187857) (lf 3825655849) (lf 123709890977949) (lf 85771570872336)) (node (lf 828750302635278484) (lf 118211393167559) (lf 1117020816129196200) (lf 136353804124246)) (node (lf 1417385) (lf 113813011087502) (lf 136905574121656) (lf 1417385)) (node (lf 7583703085) (lf 16443416787) (lf 3342661) (lf 7583703085))))) (node (node (node (node (lf 1138823) (lf 11879686289) (lf 1098999269653364884) (lf 3490127)) (node (lf 114909770817673) (lf 3825541145) (lf 1008927827197329612) (lf 119856431841296)) (node (lf 3959660571) (lf 127007486173319) (lf 1639371844329504812) (lf 133055537627226)) (node (lf 56628540137479) (lf 62127843434569) (lf 1794235) (lf 56628540137479))) (node (node (lf 13356032135) (lf 100617462112403) (lf 53332287348809) (lf 3490139)) (node (lf 14161191059) (lf 1414163272302936090) (lf 12986944728738600517664) (lf 131951596797976)) (node (lf 981886983818403986) (lf 15638012041) (lf 132506990739632) (lf 136355683172466)) (node (lf 11879653543) (lf 123709085573265) (lf 3482023) (lf 11879653543))) (node (node (lf 10403045515) (lf 12685058227) (lf 51133398212635) (lf 3309933)) (node (lf 954862087519248530) (lf 499741) (lf 1612345298024710182) (lf 119858981978166)) (node (lf 1288081172622163990) (lf 7315529805) (lf 16309313715) (lf 1288081172622163990)) (node (lf 1417261) (lf 50033618214931) (lf 3195173) (lf 1417261))) (node (node (lf 5301739535) (lf 101717107957927) (lf 6510321755) (lf 3391869)) (node (lf 118209782145171) (lf 1679561) (lf 13282160193960348811304) (lf 123159127523406)) (node (lf 6509830169) (lf 12322848423588720623686) (lf 2039929) (lf 6509830169)) (node (lf 11879669927) (lf 1089990970819895442) (lf 3375425) (lf 11879669927)))) (node (node (node (lf 1105927) (lf 16174686353) (lf 48934106488855) (lf 3277139)) (node (lf 7674566190327676371080) (lf 136901614297269) (lf 6510338139) (lf 131951059927056)) (node (lf 3959644171) (lf 1035945575462789254) (lf 1974385) (lf 131956428636256)) (node (lf 15503532199) (lf 62128917192781) (lf 208914994790492) (lf 15503532199))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 48934106505241) (lf 3375457)) (node (lf 14161240211) (lf 12550824091) (lf 15101296848) (lf 102265050841116)) (node (lf 33537051025421) (lf 50033081278475) (lf 1085497268139327664) (lf 33537051025421)) (node (lf 12416589993) (lf 132505178579089) (lf 3244303) (lf 12416589993))) (node (node (lf 13624369291) (lf 12416622741) (lf 12765570287955624935450) (lf 3482023)) (node (lf 3691192343) (lf 103916332548252) (lf 127558852821190) (lf 136351656640566)) (node (lf 1318945) (lf 14832738507) (lf 8121131123) (lf 1318945)) (node (lf 7315267629) (lf 12470512453668838203410) (lf 3326245) (lf 7315267629))) (node (node (lf 9731956875) (lf 828762948696850582) (lf 6241869853) (lf 3383707)) (node (lf 963870386017198226) (lf 1630279) (lf 132506789404841) (lf 133054732320846)) (node (lf 123705863905425) (lf 114912858300615) (lf 1693419988130267224) (lf 123705863905425)) (node (lf 96768433111182) (lf 6241820755) (lf 3506497) (lf 96768433111182)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 12617996332616565440534) (lf 3424599)) (node (lf 1204243) (lf 136901614280857) (lf 6376087631) (lf 100065759117336)) (node (lf 102814874558611) (lf 7047028807) (lf 1657386792527921232) (lf 131956831289446)) (node (lf 15503646887) (lf 101553901283135817486237712) (lf 3129438) (lf 15503646887))) (node (node (lf 1812062219) (lf 1089973376620322962) (lf 66526963769417) (lf 3342691)) (node (lf 117108257235091) (lf 4094124085) (lf 123709823778976) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 63228563054643) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 132506252353681) (lf 3375389) (lf 15637749897))) (node (node (lf 95117487743115) (lf 16443154581) (lf 121510733439131) (lf 3342709)) (node (lf 3691175943) (lf 4094107681) (lf 127008761233574) (lf 123157785346106)) (node (lf 6509830173) (lf 15906513101) (lf 8121131061) (lf 6509830173)) (node (lf 12684992683) (lf 133605361361107) (lf 3162419) (lf 12684992683))) (node (node (lf 13892706443) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3506559)) (node (lf 101715631349911) (lf 56629748359175) (lf 136905372803241) (lf 126458199326806)) (node (lf 123156108083344) (lf 936862535504150670) (lf 16712106216) (lf 123156108083344)) (node (lf 11409866894) (lf 7852499029) (lf 3195205) (lf 11409866894)))) (node (node (node (lf 11208351879) (lf 63225878470707) (lf 14430027926) (lf 3342681)) (node (lf 5570256915) (lf 33539064487963) (lf 778319) (lf 119856968712216)) (node (lf 120409073885339) (lf 15638012103) (lf 132507057856721) (lf 1982578)) (node (lf 3288670247) (lf 123709085573321) (lf 3293443) (lf 3288670247))) (node (node (lf 5033385995) (lf 4094107701) (lf 103971162662587912732344344) (lf 3211625)) (node (lf 117108525703317) (lf 4094124077) (lf 1982691) (lf 136349911810076)) (node (lf 2214813719) (lf 1679437) (lf 16443662547) (lf 2214813719)) (node (lf 12550774955) (lf 50033618231379) (lf 3473695) (lf 12550774955))) (node (node (lf 918828892453732493) (lf 1396146674501828646) (lf 990912328639266970) (lf 3449251)) (node (lf 118207768879251) (lf 175925887434784) (lf 66527500755017) (lf 133053390143546)) (node (lf 270353) (lf 1695823) (lf 134706483601589) (lf 270353)) (node (lf 15906250925) (lf 133605092909203) (lf 3391803) (lf 15906250925))) (node (node (lf 82209907429036952849072140) (lf 3825655833) (lf 121510733455517) (lf 100065222246416)) (node (lf 828746454143238280) (lf 127007486189767) (lf 1117024664621220008) (lf 123159932829786)) (node (lf 1482921) (lf 1712209) (lf 16712007864) (lf 1482921)) (node (lf 3288670225) (lf 14295916693) (lf 3162443) (lf 3288670225))))) (node (node (node (node (lf 1204359) (lf 16174686381) (lf 1761367) (lf 3539279)) (node (lf 114910844559497) (lf 8120639529) (lf 1008927827197329564) (lf 123154966773776)) (node (lf 6107144219) (lf 127008023044231) (lf 132507057627309) (lf 136354072559706)) (node (lf 1324114368224616454) (lf 62128917192783) (lf 16242131130) (lf 1324114368224616454))) (node (node (lf 92919001391241) (lf 133602945179827) (lf 66526963769431) (lf 3539291)) (node (lf 10403111059) (lf 12685107379) (lf 12986944728738600452128) (lf 133051108442136)) (node (lf 981886983818403978) (lf 1044949476249747592) (lf 1085497268139327664) (lf 981886983818403978)) (node (lf 12416524455) (lf 132505178595473) (lf 3514795) (lf 12416524455))) (node (node (lf 11476787339) (lf 12148170901) (lf 50033349713947) (lf 3285391)) (node (lf 954862087519273109) (lf 103916399665309) (lf 128108608643239) (lf 123157516910646)) (node (lf 1288081172622163982) (lf 7315628109) (lf 16309182643) (lf 1288081172622163982)) (node (lf 3288703019) (lf 63227757748243) (lf 3227941) (lf 3288703019))) (node (node (lf 5301723147) (lf 101717107957911) (lf 53332555816989) (lf 3416479)) (node (lf 118209782145159) (lf 1745097) (lf 13282196222757367775272) (lf 126457662455886)) (node (lf 88521223381137) (lf 12322848423588720623630) (lf 66528306077753) (lf 88521223381137)) (node (lf 11879669903) (lf 1089990970954113170) (lf 3408193) (lf 11879669903)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 12617996333166656897094) (lf 3342675)) (node (lf 7674638247921714299016) (lf 101717107875993) (lf 6510338127) (lf 133050571571216)) (node (lf 6107127819) (lf 1646665) (lf 62129722695729) (lf 133055940280416)) (node (lf 100616656707719) (lf 62128917192777) (lf 208914994790460) (lf 100616656707719))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 66526426882073) (lf 3490145)) (node (lf 14161436819) (lf 12550758555) (lf 15101296800) (lf 113260167282716)) (node (lf 85837127663781805736280084) (lf 1486230763086635018) (lf 1990771) (lf 85837127663781805736280084)) (node (lf 15637815465) (lf 132506252353737) (lf 3457297) (lf 15637815465))) (node (node (lf 13624500363) (lf 16443187381) (lf 12765570287405265141786) (lf 3391859)) (node (lf 5838675991) (lf 103916332482716) (lf 127558852821158) (lf 113262180548666)) (node (lf 2214830105) (lf 15906480331) (lf 66528306159669) (lf 2214830105)) (node (lf 7315365933) (lf 120410953392339) (lf 3162407) (lf 7315365933))) (node (node (lf 113809185431691) (lf 101167352135846) (lf 6510321749) (lf 3408255)) (node (lf 963870386017198214) (lf 47834058006599) (lf 136904835915977) (lf 136353267253326)) (node (lf 88521156264080) (lf 114912858267791) (lf 1693419988130267192) (lf 88521156264080)) (node (lf 11812552870) (lf 7852433491) (lf 3522881) (lf 11812552870)))) (node (node (node (lf 9597689991) (lf 32439284441139) (lf 118211661586583) (lf 3490135)) (node (lf 1812127763) (lf 136901614182553) (lf 778331) (lf 102264782405656)) (node (lf 120407060603027) (lf 5973352521) (lf 1657386792527921200) (lf 133056342933606)) (node (lf 15503515783) (lf 123709085573325) (lf 3162371) (lf 15503515783))) (node (node (lf 2885804043) (lf 1482805) (lf 53332287234073) (lf 3359079)) (node (lf 99516339626131) (lf 4094124077) (lf 23757373539) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 120410416439435) (lf 1666395641519816786) (lf 8117414157133615939732)) (node (lf 8560118009301034123400) (lf 8855378520966094717072) (lf 3359007) (lf 8560118009301034123400))) (node (node (lf 112709673787531) (lf 9002857885867424759956) (lf 14832853195) (lf 3252619)) (node (lf 5838659591) (lf 4094042145) (lf 1908841) (lf 126456320278586)) (node (lf 2214797329) (lf 15906611405) (lf 13724918087124272185396) (lf 2214797329)) (node (lf 15906218155) (lf 120410819158163) (lf 3424567) (lf 15906218155))) (node (node (lf 13892706439) (lf 1515577) (lf 123709890978005) (lf 3539327)) (node (lf 101715631349897) (lf 56630687948871) (lf 132506789159081) (lf 1753174)) (node (lf 368681) (lf 114363102478478) (lf 136905574121656) (lf 368681)) (node (lf 1450033) (lf 7852433429) (lf 3227973) (lf 1450033)))) (node (node (node (lf 13355835527) (lf 63225878437907) (lf 118211594469526) (lf 3359067)) (node (lf 5570453523) (lf 11584825526706189451290) (lf 1843297) (lf 123155503644696)) (node (lf 120409073868947) (lf 13490512009) (lf 132507057856689) (lf 2031736)) (node (lf 3825606697) (lf 132505178595529) (lf 3326211) (lf 3825606697))) (node (node (lf 9597722763) (lf 7852204085) (lf 103972048106303450790821912) (lf 3309929)) (node (lf 117110136316053) (lf 4094124061) (lf 1892455) (lf 102266795671606)) (node (lf 2214813711) (lf 5436448843) (lf 134706483716307) (lf 2214813711)) (node (lf 11611234443) (lf 63227757764691) (lf 3490079) (lf 11611234443))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 1810525) (lf 3187075)) (node (lf 100615582834823) (lf 175925887369248) (lf 66527500754985) (lf 136351925076026)) (node (lf 6509830161) (lf 44535523139599) (lf 136905641074869) (lf 6509830161)) (node (lf 12684992653) (lf 1089990970954121427) (lf 3506491) (lf 12684992653))) (node (node (lf 88520417992841) (lf 8120639543) (lf 121510733389981) (lf 102264245534736)) (node (lf 828750302635278472) (lf 127008023060679) (lf 1941613) (lf 126458467762266)) (node (lf 1482925) (lf 53331750412365) (lf 136905574121656) (lf 1482925)) (node (lf 7583703081) (lf 16443482325) (lf 3342667) (lf 7583703081))))) (node (node (node (node (lf 1204363) (lf 11879653521) (lf 48934106587207) (lf 3244369)) (node (lf 114910844690577) (lf 8120639513) (lf 1008927827197264028) (lf 126453501706256)) (node (lf 3959644179) (lf 963883583378350214) (lf 16108069036) (lf 126458870415456)) (node (lf 12282306727) (lf 53331750412305) (lf 7852630109) (lf 12282306727))) (node (node (lf 110511187435657) (lf 102816485367955) (lf 53332287348761) (lf 3244381)) (node (lf 12013723795) (lf 12685107371) (lf 12986944728738332016672) (lf 136349643374616)) (node (lf 981886983751221386) (lf 1663051) (lf 132506990543024) (lf 981886983751221386)) (node (lf 11342766217) (lf 132506252353741) (lf 3547567) (lf 11342766217))) (node (node (lf 13624270987) (lf 16443154611) (lf 12765570287955625001034) (lf 3375473)) (node (lf 1237015) (lf 103916399599773) (lf 128108608413863) (lf 1490998)) (node (lf 1288081172622131214) (lf 7315496973) (lf 1099011914909499570) (lf 1288081172622131214)) (node (lf 7315234859) (lf 63228026183699) (lf 3260709) (lf 7315234859))) (node (node (lf 5301723143) (lf 101717107859607) (lf 6241869909) (lf 3539325)) (node (lf 819738705199775878) (lf 1745101) (lf 136905372803303) (lf 1687630)) (node (lf 123705863938201) (lf 12322848423588720590862) (lf 66528305946681) (lf 123705863938201)) (node (lf 11879637135) (lf 1744981) (lf 3440961) (lf 11879637135)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 12617996333166656897046) (lf 3359063)) (node (lf 7674638256168252850316) (lf 136901614297257) (lf 794719) (lf 136349106503696)) (node (lf 6107389979) (lf 5436416071) (lf 62129722499121) (lf 136354475212896)) (node (lf 127005875314855) (lf 62128917192721) (lf 208914994659388) (lf 127005875314855))) (node (node (lf 1138699) (lf 1089971177462849682) (lf 66526963769429) (lf 3514795)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 123709823778976) (lf 117658213859356)) (node (lf 85837127663781805736280076) (lf 1486237360156401674) (lf 64329148555347) (lf 85837127663781805736280076)) (node (lf 12416524425) (lf 123709085524113) (lf 3244315) (lf 12416524425))) (node (node (lf 7453250302387237781643) (lf 12685058197) (lf 121510733439179) (lf 3424627)) (node (lf 3691175955) (lf 103915929829532) (lf 1044962122311188646) (lf 117660227125306)) (node (lf 2214830097) (lf 13758980237) (lf 7852679253) (lf 2214830097)) (node (lf 7315234829) (lf 133605092925651) (lf 3244331) (lf 7315234829))) (node (node (lf 9731956871) (lf 101167352135830) (lf 6510321741) (lf 3441023)) (node (lf 963870385950048390) (lf 56630151028807) (lf 136904835915945) (lf 119861129461846)) (node (lf 123156108116120) (lf 113813078204559) (lf 1693419988130136120) (lf 123156108116120)) (node (lf 11812552846) (lf 6241853525) (lf 3547567) (lf 11812552846)))) (node (node (node (lf 13355786375) (lf 63225878454323) (lf 14430126278) (lf 3539287)) (node (lf 5570224147) (lf 833265998702641304) (lf 6376054863) (lf 113259898847256)) (node (lf 102814874558603) (lf 7047094345) (lf 1657386792527724592) (lf 136354877866086)) (node (lf 127005875298439) (lf 132505178595533) (lf 3187075) (lf 127005875298439))) (node (node (lf 5033287691) (lf 3825639475) (lf 66526963769369) (lf 3424615)) (node (lf 117108525670547) (lf 4094124061) (lf 23757471843) (lf 1277980)) (node (lf 8117414157133615939724) (lf 113263389532298) (lf 1666395641519685682) (lf 8117414157133615939724)) (node (lf 1400875) (lf 8855446076609772716176) (lf 3408159) (lf 1400875))) (node (node (lf 112710479126669) (lf 1499191) (lf 14698569931) (lf 3375481)) (node (lf 5838921751) (lf 3825606689) (lf 66528037642343) (lf 1523770)) (node (lf 270361) (lf 14832738445) (lf 136905641320661) (lf 270361)) (node (lf 12685025453) (lf 133604958691475) (lf 3522871) (lf 12685025453))) (node (node (lf 927820697673220230) (lf 3825655861) (lf 123709890977997) (lf 83572547584016)) (node (lf 720660063086346376) (lf 47834057990151) (lf 1080992019110232232) (lf 133055269191766)) (node (lf 160532187676712) (lf 114363102445710) (lf 16712106168) (lf 160532187676712)) (node (lf 3288702993) (lf 14832804051) (lf 3293509) (lf 3288702993)))) (node (node (node (lf 11208417415) (lf 11289920813158069854226) (lf 53332287348821) (lf 3391835)) (node (lf 10134659219) (lf 1414163272303001642) (lf 53332555800657) (lf 126454038577176)) (node (lf 120409073868939) (lf 15638077641) (lf 132506789224625) (lf 133057014022256)) (node (lf 7046832169) (lf 114912858284177) (lf 3350935) (lf 7046832169))) (node (node (lf 11476770955) (lf 7852236853) (lf 1794139) (lf 3342697)) (node (lf 117110136348821) (lf 499765) (lf 1612345848116297798) (lf 113261912113206)) (node (lf 2214780943) (lf 6241755211) (lf 134706483585203) (lf 2214780943)) (node (lf 12550758539) (lf 63228026200147) (lf 3522847) (lf 12550758539))) (node (node (lf 1140973579) (lf 1396146674501730326) (lf 53332555817045) (lf 3219847)) (node (lf 118207768879239) (lf 175925618933792) (lf 66528037642313) (lf 117661569302606)) (node (lf 794657) (lf 44535523106831) (lf 136355885498580) (lf 794657)) (node (lf 15906349229) (lf 981902380739747986) (lf 3522875) (lf 15906349229))) (node (node (lf 97317584773263) (lf 3825639449) (lf 123709890928797) (lf 113259361976336)) (node (lf 828750302635262088) (lf 127008023109831) (lf 7584194637) (lf 1785946)) (node (lf 12081004712) (lf 62127843434573) (lf 1990875) (lf 12081004712)) (node (lf 7583703057) (lf 14832803989) (lf 3359055) (lf 7583703057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c961bc831906e9 0x178c2dac66b0b69 0x1c1c26b870e8e4f 0x1cae21b869e8e53) (w 0x19ac2f1472d89ae 0x1c2c21b86a28e5f 0x43c0a147318e42 0x1c41cc83748e67)) (q (w 0x17b62d385ec8e6b 0x1cac383473785be 0x16942f5472b8e2e 0x196239cc5bd05be) (w 0x43c36946598cb6 0x1cf624784a68e77 0x1b5239fc4d70ad5 0x18aa3a0c6fd021e))) (q (q (w 0x19a42c947438b6a 0x19ac33445a98b52 0x164c3a3c62b0e8b 0x17623a5c4a70e93) (w 0xe3c34345d98cd6 0x18a42e4474d8e26 0x1d3e17081770bee 0x195a31cc5a30c71)) (q (w 0x1d462c987458e8a 0x195c2b647538e7e 0x1d5e13a826e8eab 0xdda3acc1a909f5) (w 0x19ac323475b8032 0xe641cf82e88ebb 0x364116826e8733 0x1d862d385be8ebf)))) (q (q (q (w 0x19d23b1c6730b25 0x16fc3b2c5930b4e 0x1d9e063826e8b7f 0x1a123b4c10f0289) (w 0x14623b5c15f02b6 0x191c16f84a70ad2 0xdda3b6c5e30c56 0x19742e9476f8746)) (q (w 0x87e0bb821f0b82 0x13e22e9c27d04b5 0xb623b8c31b098e 0xc6420d47738572) (w 0x18d63ae86348eeb 0xc64184839705d1 0x56406581468ebb 0x17662ec85e28eef))) (q (q (w 0x17d23bcc4e70a45 0xb84313877b8caa 0x64c266447388e6 0x1df6273857a8c4f) (w 0x18b23bfc3a10961 0x1e062f5862d8c5e 0x12c23c1c64b0c01 0x18bc3014785875a)) (q (w 0x16862d085d48c07 0x17922eac7430949 0x223a1c6630cca 0x19ac30e47878232) (w 0x176e33285da8c3b 0x1e2608981170011 0xdc23c5c39b05d1 0x11dc3c5478d85fe))))) (q (q (q (q (w 0x19be33785928f17 0x48a3b2c7650bad 0xba2091c125000e 0x126436f4125872a) (w 0x196c30943958936 0x183a3c7c5b90c27 0x64c139460f8cd6 0x1b0421286ca8f23)) (q (w 0x199433147938d8a 0x16962d285bc8f2b 0x16f6362827d0e1d 0x172a3cbc5f105c1) (w 0xb722cfc1770b3e 0xf6420c45cb8f02 0x17fe33585fe8f33 0x1844335c6650c3d))) (q (q (w 0x130e29984c28c23 0x14ce1b387830b75 0xd2c23b8123009d 0x126424a86ee8247) (w 0x1e760c984d08f37 0x1343cfc19303e5 0x1cc1bb83750616 0xb7439786688f43)) (q (w 0x1cbe16186698b26 0x1c123d1c2c30d6d 0x135c26047a5892a 0x1ea639c81468f4f) (w 0x30a3d5c48f0e11 0x41437d40c3848a 0x6fc0f747ad8d66 0x14a23d8c0730f5f)))) (q (q (q (w 0xf4420c47b38eba 0x148c18f84f88f6b 0x40c35a47b78a4e 0x18bc33947b98daa) (w 0x1eee2df81468ce7 0x1ef606c822904dd 0x1bea3dfc5a30c91 0xeda3e0c6b308d6)) (q (w 0x193a3e1c2e505ce 0xd2419c464f8cb6 0xb6a3e2c37706f2 0xa823a1c58f0e86) (w 0x16522ecc2db0bb2 0x42e087c78cba 0x199432647c982ee 0x1f2e13e871c8c9b))) (q (q (w 0x2135c21304d5 0xc2a2cac5970b2a 0x152c29b45978632 0xde42cb83748f9b) (w 0x7c40e881c08b2f 0x9f435347cf83e6 0xe7417447d184f6 0x169e2d385de8fa7)) (q (w 0xb7a2efc54b0b1d 0x168c2f447d584fa 0x17a60db81f28b47 0x7ba2d1c5a30c91) (w 0x7ba324c1d303ae 0x86c15047d78346 0x1f6e2d3829e8fb3 0x17ea304c65d0c11)))))) (q (q (q (q (q (w 0x11d43c545fb8cba 0x1f7625684b10f17 0x106a3efc3a10955 0x196c31b47e185f2) (w 0x196e17f83788c6f 0xdc23f1c47705d1 0x5f410847e585f2 0x149c0d684f88fcf)) (q (w 0xfdc17447e98a42 0x15ec12685608fd7 0x11d43f147ed8ae6 0x15dc0d884f68fc7) (w 0x18d426047ef8ae6 0xe6c09246358a32 0x43e385f0824b 0x8643e445f185c2))) (q (q (w 0xeb41744215842a 0x12c41a884ac8433 0x172e2e584a28f8f 0x121624282e7090d) (w 0x15da243c38f094d 0x1d3a3f8c5730362 0xa141fa8347039e 0x4bc2c785910502)) (q (w 0x16cc33082db025a 0x3340a1412d8bc6 0x88c137412f8932 0xd1e33285b6839f) (w 0xfd62c987450add 0x1d2425145b38a96 0x1fce335866c8e8b 0x122c2318593088e)))) (q (q (q (w 0xca419585f08feb 0xb0c082812c8fef 0xb0c16d412d82a2 0x12b40b483b48ff3) (w 0x1fee17382e50956 0xb23fec3550a11 0x5e0d78017063a 0x187a0d7c4e70a51)) (q (w 0x1dec303431d868e 0x17c21a3c39105c2 0x8621c8c3c30776 0x76c3fe4219874e) (w 0x5fa1d3c5290a42 0x62c00483bb837a 0x40c0a1461f832a 0x19dc0a786908ef7))) (q (q (w 0x107617f841c8fff 0xdd23ebc7d703e5 0x17f2400c04b0086 0x4196859d0bc2) (w 0x1d963b2825c865b 0x192c338c6710b25 0x50a300c3690c02 0x13ac26645bf8b7e)) (q (w 0xe042534803831e 0x164c3398614900b 0x164a403c4110ce7 0x11c43a248098cda) (w 0x203623187449017 0x164c33186650cd9 0x118c332c58b0cc7 0x17e62fc82e08cdb))))) (q (q (q (q (w 0x1852403c0d7100d 0x5ac25846158c5e 0x20462d38674901f 0x10622ebc5ef0bad) (w 0xdc22f7c4170042 0x15da409c375003a 0x641bc48158522 0x17bc1848416902f)) (q (w 0xdc4409830a9033 0x8c01082709037 0x207e06b8142903b 0x20861aa83530955) (w 0x13bc26681a50af5 0x20960c784cc9047 0xc1a2fac5f505c1 0x209e26584cd0046))) (q (q (w 0x134a181c30309a5 0x15ca3acc4cb0eb2 0x6a427b482989ce 0xb82416c57b1057) (w 0x12542c945f78bee 0x20c61d58526905f 0x164a311c62f0c45 0x35c12e462f9022)) (q (w 0x20ce02c81389023 0xa8241ac0bb0805 0x1d1c252462f8c5e 0x12923a3c463105e) (w 0x1fcc22447498e92 0xbfc20b47f38b26 0x20de2738520905f 0x51241cc0630289)))) (q (q (q (w 0x30a299c0630a66 0x123c3bb40a18142 0x1cce24a87328187 0x48a3bbc47f0ff5) (w 0x122c40641238902 0x14ce24d85328917 0x23a3c48f0e8d 0x1674000459b8b36)) (q (w 0x62cc80008b3b 0x5da2ccc5c102ed 0x17140bb45c18b86 0x17162e381768b87) (w 0xb820bbc5c902ed 0x19d42c942e18be6 0x16b632585ac8b27 0x17022e3c65d0b99))) (q (q (w 0x197c17045c18cbe 0x632a800085c3 0x17d22e1c6550b85 0x19142e245c98caa) (w 0x166e314859a8b8b 0x16c22e6c6290bed 0x17842ce45b18bc2 0x17860d487708b3b)) (q (w 0x48a2f9c499103d 0xc3d0412386ae 0x17de24c88068beb 0x18a621484210b99) (w 0x1134209814106d1 0x19c433586130f06 0x14a2322c8090cde 0x14240ed817909f2))))))) (q (q (q (q (q (q (w 0x15b232ac7e90c97 0x195c28a858d05a2 0x20242d487bf0f2a 0xadc16d42d18ce2) (w 0x197e33588088cbb 0x1d3a33ac3150e9d 0x178a26dc4db09ba 0xcc440d44dd8b52)) (q (w 0x1e8608285f28ee3 0xddc1b880470671 0x14a40ed85088ff7 0x3442ce48078a42) (w 0x167a406c14701aa 0x155c414481f8582 0x20f61e7882e9077 0xb7241fc4dd05bd))) (q (q (w 0x167430648418bc6 0x210e27383a68c1b 0xdd23abc2130ead 0xf1c3fb48458662) (w 0x211e26e82da878f 0x7d42c884fd0a4d 0x212e3c183689093 0x106a426c5310b1d)) (q (w 0x6c004484f818e 0x1d9e109876690a3 0xbb617b82ed0fed 0x73428185cd0c85) (w 0x170431d84e285ef 0x214e1e688188c77 0x215628084ff0e9d 0x106242bc4e7104d)))) (q (q (q (w 0x15242bb48598772 0x21762c7827510b7 0x146242fc2b90cd1 0x11222d1c2df0b46) (w 0x138a430c10508d6 0x58c16d44e38342 0x105c05483e290c7 0x190428148658836)) (q (w 0x219e27484ca8c83 0xc64290486985fa 0x38420d486b8636 0xd0419f836290db) (w 0xdc006859c90df 0xf2a006c36706c6 0x25e2068411012e 0x15ba438c34d066d))) (q (q (w 0xcba271c56b09c6 0x21ce1b38363006e 0x106a43ac2b90b19 0x167c31f487785d6) (w 0xb6c3c084a290f3 0x9601281b48f03 0x13320dac0a101f5 0x106a43dc4d30636)) (q (w 0x17540a1487d860a 0x22062f182de90ff 0x1dca441c219095d 0x12aa442c1fd050a) (w 0x117425648878432 0x14ae27e852a9113 0x1032445c0d50fed 0x159c2c7488d85ea))))) (q (q (q (q (w 0x4b6235812c911f 0x215414281fd05b1 0x16442c785530aa2 0x224627f85128aa3) (w 0xc64432489386fe 0xbf4432489585ca 0x1354295489785ca 0xb8c27488068a57)) (q (w 0x226e06388589133 0x11f623e847b05d1 0x6e62e185cf0371 0x8c22e7c3850e91) (w 0x227613982710482 0x15d244fc27505bd 0x34420948a184ea 0x13c417448a3878a))) (q (q (w 0x229e27684ca914b 0x1fb243ec0e510f9 0x13c43f648a987fa 0xae416d48ab85ca) (w 0x22be15c82dc915b 0x1fb2458c54f0b15 0x1642459c2e5063e 0x193c29a48b58a1e)) (q (w 0x8a413945358cde 0x15da45cc0e3116f 0xd2c25548bb8516 0x5ec2b048bd8692) (w 0xefc1e348bf89ee 0x19cc1e0888c878f 0x22362ac88ba8ce7 0x132a45dc4f1100d)))) (q (q (q (w 0x15742bb48c185fe 0x8042e085d09187 0xc043ad841a8403 0x17460fe859e8b83) (w 0x1d6e17282f910c9 0x1072462c04506e9 0x2cc05748c781c6 0x17460fc85d09193)) (q (w 0x1552465c0d7028d 0x8fc1f885cd0ca2 0xf6c0718418847f 0x164411f858a87e3) (w 0x19461a68520847f 0x22ea3e9c3970fa5 0x1f9245dc2e9073a 0xd3432547e5873a))) (q (q (w 0x194632888068c97 0x1faa325c64b0fd1 0x1d442b847eb8696 0x23360cb83028ea3) (w 0xbfc20d80a9105d 0x229e17d88a6919f 0x129c2b8851105bd 0x16a431686590bc6)) (q (w 0x103a253c7630cde 0xf0420645118782 0x234609284b08ae3 0x104a469c1250955) (w 0xa8a308c4470c22 0x9442ba48d58b4e 0x7c054800891af 0xc06180841a91b3)))))) (q (q (q (q (q (w 0x172e16184710b95 0x215246dc2870d95 0xdd2270c4df09c2 0xa1c3c048dd80e6) (w 0x42c2ce4781886e 0xafc16d48df820e 0x8f42c748e18502 0x166a11ec2bf05b6)) (q (w 0xba2471c109021a 0x12ac472c48108fe 0xacc13f82da91cf 0x23a603781f084ff) (w 0x7ba475c20b03dd 0x1cc1bc48ed840a 0x1f5c0cc81f291df 0x23ce0e081ec91e3))) (q (q (w 0x12ba47ac20b03e1 0x44c09a48f78746 0x6a40cc48f9816a 0x23f60c581ec91f7) (w 0x4cc09a81dd00b1 0x41424a814491ff 0x240e17d82e89203 0x22482c0730011)) (q (w 0x22a42b9490781ca 0x1fb445f87ee9153 0x2426123822e917f 0x242e20b88d90835) (w 0x22486c51f03dd 0x5e40e0490f814e 0x1243e788f10332 0x64c138491191e2)))) (q (q (q (w 0x245617f84d29227 0xeda48bc2f9117d 0x86c12d43b786a2 0x246e17f841a9233) (w 0x106a48ec33306e9 0x74269491f8636 0x152c2b649218036 0x201c18d83769247)) (q (w 0x139c266439d873a 0x12c423f8124924b 0x24a61a58338924f 0x5fa495c31b0615) (w 0xff425541e183c2 0xe2428c492d8aee 0x1b3408186ac925f 0x24ce08186b29263))) (q (q (w 0x1f6e15c87db0b25 0x7bc0f6804310a1 0xabc2c0822e90a3 0x24de0df8008926b) (w 0x114c49cc3f707c5 0x24ee1a9850888a7 0xc1a291c5230a52 0x6940f6493d90f6)) (q (w 0xbac269493f8356 0x250e1fb83de9283 0x1ba24a2c41b07bd 0x1a6a4a3c387071e) (w 0x13e24a4c705086e 0x864294494b923e 0xbac4258620929b 0x6441394621888e))))) (q (q (q (q (w 0x253e26385729097 0x254623184710d61 0x1c6a4a9c54b0dd5 0x152c34649558a96) (w 0x12b43e384888d1b 0xabc053893492af 0xcac194839092b3 0x256e15681f28653)) (q (w 0x1624aec2a7127d 0xb94244405986ae 0x25443e0495f85c6 0x25864af84ac8f83) (w 0x258e20c85ef01cd 0x2596490819503e1 0x13320c4c18911d1 0xba24b3c5810976))) (q (q (w 0x7c21d4c3a9075e 0x243c4b4c019003e 0x1584172882c92d7 0xd0433a482d8aee) (w 0x144c0e4819d0476 0x8ee28a858d0b16 0x129233ac1e304d9 0x1140e0496d870a)) (q (w 0x6940bc893f03e2 0x135c28a493f8356 0xb9410c889892df 0x25ce1d882e892e3) (w 0x25d625683fd12ad 0xf8c43280050611 0xe8c038837492ef 0xb2c0be82cc92f3)))) (q (q (q (w 0xc2c1a587fa8597 0x9ec41f42cd9036 0xf04308497b82c6 0x25f6011890a8c23) (w 0xc7c27d497f8006 0x260e0ef87b69303 0x1a724c2c451082d 0x1c3a4c3c425085a)) (q (w 0x261e4c386a7084e 0x91c29f80ad0461 0x262613481f28a7f 0x243618f890d09ed) (w 0x262e17282e70769 0x91c136498d8956 0x105c18d8818931f 0x1c2421386a09323))) (q (q (w 0x265602281ec9327 0x9c413680a70461 0x26564ca81f08463 0x6b44cbc1a903e1) (w 0x24ac48683769333 0xe76171839c9337 0x267617183390e49 0x15ea4cfc4f30a45)) (q (w 0x1afa4d0c4170636 0x114a4d1c6c9070a 0xb1447c44538156 0x1446248851091f3) (w 0x2182425c0e51095 0x126c41c4861892a 0x1da624a87689073 0x232a451c4991145)))))))) (q (q (q (q (q (q (q (w 0x123c3b148cb8932 0x19ce2498672934b 0x267a0b0c1610b95 0xb8c3b845cb82f2) (w 0x203624c880c8ee3 0x3b2322c49b0c89 0x15c2075c0eb000a 0x12344b640ed8922)) (q (w 0x58e0b187808ae3 0x266a308c4910c21 0x16ac03447818fae 0x64444e496d8002) (w 0x8c26388fa9337 0x19e41c386ac933f 0x26540ea81c0934f 0x24ac1b849a983da))) (q (q (w 0x26b617185089357 0x7c24d7c2f50981 0x12da4d8c05d0302 0x135429144b78c66) (w 0x26ce1b684d28c67 0x1eda4dac3090835 0x9c24dbc193030e 0x26b427c49b98032)) (q (w 0x26ee4ce830a935b 0x13ea4dec04910a1 0x12aa27dc4cd10f6 0xb9417383f7076a) (w 0x21e643c84e4937f 0x270634283890dc5 0x1c8a4e1c22304d9 0x1c72391c71509ae)))) (q (q (q (w 0x134a4e2c71109ae 0x1444378493d927a 0x1bda386c70d0df6 0x156c2a346f78a96) (w 0x48605281208ab7 0x1f7a4e3c3230059 0x9ba4e4c37108aa 0x64c27d49cb81c2)) (q (w 0x273e110817e939b 0x1c7a4e8c3f90ac1 0x152c36549d38a96 0x275e1fe88be93ab) (w 0xaba4ecc4d70ad9 0x9ba4edc2c50442 0x277600f818d139e 0x26e24efc5d10bf1))) (q (q (w 0xc7c2bd49b98036 0x8ac110856093c3 0x276e08b89da8457 0x9ba4d6c9ad0a45) (w 0x64c13649e381c6 0x198e33185de93cb 0x215427084290ad5 0xa2c147817e89c3)) (q (w 0x15841fc85ee93cf 0x105c227837093d3 0x27ae24a869a889f 0x1da44f6c1030d61) (w 0x43c4f649ef828a 0x35c065869893db 0x27c606384188d33 0x1b3a4f9c1050d55))))) (q (q (q (q (w 0x1b024fac695019a 0x1a6634c8693019a 0x1b060aa81590d09 0x224fbc0d704bd) (w 0x39a4fcc0db01be 0x1c00182930516 0x4c402b848293f7 0x185438649fd826a)) (q (w 0x11401e81e08e1b 0xd9c17a871083c3 0x28060ab869e93ff 0xd9a41fc27d107d) (w 0x117409b4a0385ea 0x281e23685cc940b 0x207a431c28710c5 0xe2c448481f857e))) (q (q (w 0x22d645a87489123 0x2826237846d0bf1 0x2012505c81f0b19 0x11bc50348058866) (w 0x28362968230940f 0x15aa181c1950605 0x4c0c24a0f862e 0x13344cc84fa8027)) (q (w 0x14542b2858c830b 0x284602e83768acb 0x7ba3d7c06b0f5d 0x1d43e74a1380e6) (w 0x1d40c881f0942b 0x19844478744942f 0x20142cf8a090b52 0x16a431588e105b6)))) (q (q (q (w 0x23622cfc5a90bc6 0xcd41ba488f866a 0x42c2ca48d980da 0x15d627385749433) (w 0x148a2e1c5c30c81 0x149a320c77903aa 0x23542c94a1b8766 0x2876102817e91ab)) (q (w 0x57c4234a1f8412 0xe8c2584847891e 0x12b423f83a89443 0x1a043578a238962) (w 0x57c0ad81510de2 0x7fc49746f18296 0x28961c38748925f 0x7aa513c05d03e1))) (q (q (w 0x12c2514c05d0302 0x34c2ca4a2b8752 0x43c231887e945b 0x15fc3cd448f891e) (w 0x277e1c589de90ff 0x166247dc01b11f5 0x13c44a645c78b8e 0x28be1d484b2929b)) (q (w 0xdd2518c04d0f9d 0x28621dbc725076e 0x28ce2cc8a19820e 0x1392516c0cf1459) (w 0x73428b8515062e 0xae442344e58392 0xb8430c843c8a2b 0x14a428288a485c3)))))) (q (q (q (q (q (w 0xeac4b9443d8a4e 0x5fa30cc43d0757 0xd8a4b9c20f041a 0x17e419782ef0702) (w 0x26544b5432f8bfa 0x25ae0c9891304da 0x28d62bb82471059 0x61c479c99511e5)) (q (w 0x20960d88824946f 0x4da51cc1810981 0x9241364a3b82ca 0x9d44b542438486) (w 0x22bc16d8a3d83ea 0x216c2c64a3f8572 0x29060c3823090b7 0x1aa2521c16b0959))) (q (q (w 0x118c3824a4584fa 0xb14163817e948f 0x292e1e085369493 0x16be00085af0221) (w 0x26c2526c07503e1 0x13cc29449b183ea 0x9e40fd82de949f 0x294e03987d694a3)) (q (w 0x166252ac03f0271 0x19c2d74a5784ee 0x75c3bc4a5980ca 0x81c0c441df83be) (w 0x296e03a81f28313 0x1a2a191c3230055 0x251e4a3867f070a 0x7ba52ec3fd0455)))) (q (q (q (w 0x1a4a52fc1bb0406 0x7c246dc7d111b6 0x15da530c207030e 0x10242244a638526) (w 0x1d143b185bf0c46 0x1a3c13e867a94cb 0x21c6026887094cf 0x1c02534c4630d05)) (q (w 0x15ea535c6b9020a 0x43c5324a6d84ea 0x29be08785be94cb 0x1b0a538c18f0461) (w 0x2402539c6ef01ae 0xd0c17b4a758b4a 0x112a17bc58b0b1e 0x20243a4866b067a))) (q (q (w 0x207c504433d88c2 0xc00281268687 0x11ec05d813294ef 0x29ee115857694f3) (w 0x112253ec21b0c5d 0x15da1e3c44b078e 0x5fa53fc2930ab2 0x15745314a818526)) (q (w 0x291652286ba94c7 0x2a0e35f827d0dd9 0x4ca542c4630dfd 0x25020eec2c903ba) (w 0xef42f842c98302 0x25060e8817e877b 0x1c4438c89d90e39 0x1b644ec86dc950f))))) (q (q (q (q (w 0x57433c4a898daa 0x6d44e5415382a6 0x53c35941b581c2 0x1c1408786dc829f) (w 0x1a5421b86dc9517 0x5740ac8676951b 0x4dc1ff80c082b3 0xe143a541378262)) (q (w 0x99c20a84d2951f 0x14e029808c9523 0x1c7a549c11908b5 0x223c3c64a958b66) (w 0x1d644c0882f112e 0x223e27d82ff1182 0x1c824c0c17b14e1 0x1a3439f4a71952a))) (q (q (w 0x1a36347874d0d16 0xbfc41783f910c9 0x2a5626b87508e9b 0x1b4254bc4eb0a45) (w 0x73a54cc6ab020a 0x151420c41cf81b2 0x28254dc0e11396 0x272c20c80f907f6)) (q (w 0x20b411840a181c2 0x1dec39986b08463 0x2a7e0d684cc953b 0x11c44d34aa1831e) (w 0x1bd24d3c7450e96 0x109c36749939326 0x109c3574aa38d2a 0x152c3a944278d22)))) (q (q (q (w 0x23c190802c954b 0x6cc4e343218112 0x125e24b8a02938f 0x2532402c48d1009) (w 0x594511494d85ca 0x124624889fe9407 0x18020bac17509c9 0x83430c44e58926)) (q (w 0xf1e24983c68c03 0xd92197c48d065d 0x254c39f448d870e 0x1a32249c6e90dca) (w 0x7540bf4619871e 0x1dee066877a8d1b 0x27fe34181550d35 0x28aa0aac1550cf1))) (q (q (w 0x552553ca4308ea 0x1bf20aac7ff029a 0x104428887ff85ea 0x2aae1c484969553) (w 0x1b4a556c2290011 0x1c8a367c6cf084a 0x1a7a391c7510b66 0x1eda557c6f3085a)) (q (w 0x53c34249ad935a 0x1c8c538414f82a6 0x1a7c3bd86b482a7 0x1aaa379c6f30daa) (w 0x1c02391c6d31016 0x26b23bdc48b0afe 0x6a4479480b9306 0x213a479c523135a))))))) (q (q (q (q (q (q (w 0x5ec520498385d6 0x8ee42a823a9483 0x245448d81a9111d 0x25c417441a99182) (w 0x231a447c47508ee 0x1b3c36e48c787b6 0x29c611489e28d9f 0x1d2a243c15d090d)) (q (w 0x186633786590c32 0x1b6436a8aa50db5 0x2ace0c389949563 0x195c35284d71245) (w 0x16a421b872b0e62 0x38c3cc472b82a6 0x234028816e8f33 0x2a94352408d8122))) (q (q (w 0x24614386a30d3e 0x218a352c57f0da1 0x2a9636c86a30572 0x24624e80910e55) (w 0x244395c4370d41 0x2a5255ac5810123 0x118c37e869b050e 0x1d142f18aa50afe)) (q (w 0x2ad4048815f0b52 0x217c47085d08123 0x22442a885f90942 0x16a43df85e30cc2) (w 0x1cc439686710572 0x2442178433151a 0x28ea048c49d156a 0xac415744a180a2)))) (q (q (q (w 0x297c0fa89cf0cd2 0x124c3d8880114a6 0x2a3c32b837b00d6 0x6fc2d4874b0c32) (w 0x1ef413a81528927 0x57c04884930012 0x122c2c187008927 0x2a1a249c49302be)) (q (w 0x14dc10989cb04ea 0x38420c83b90e36 0x195c21289550dea 0x14de404864d0b52) (w 0x124e2c080910926 0x217c2a5850f0b19 0x19a230cc7150572 0x17e40bb85d1056a))) (q (q (w 0x18643a983f30b9a 0xa14140838b071a 0x54c3a587450cc2 0x124c558815f0b52) (w 0x72c0af86688b9b 0x11b42b5858d09b6 0x195c330828108de 0x1c4c2d481530cc6)) (q (w 0x173415c871f13a6 0x1b6a0a9c4931562 0x159c2a582db0572 0x9cc056889c8b9b) (w 0x54c29b80908c33 0x14de24586a482a7 0x7f40fc88e10e9d 0x178c237846d071a))))) (q (q (q (q (w 0x16a43a2874b10be 0x124c0a9815f0a6e 0x1ac028808e8927 0x57c3bd408f82ca) (w 0x227a0a9c1530926 0x6042fc82710ba2 0x238426b87a71122 0x191c31b871102be)) (q (w 0x10bc2d4866f0bc6 0x38420d82eb0866 0x2440a984250dea 0x29bc37040918e32) (w 0x106437a41538d9a 0x7d44ca4493884a 0x2a3439989488a6f 0x4c2326c0c701c2))) (q (q (w 0x9c04546a582ca 0xae423188b48e3f 0x1cb62d4866110be 0xc82048c0910e39) (w 0x2164224416f82de 0x31c398c7630c46 0xbd4375477b8b7e 0xf8c17289b48dd7)) (q (w 0x10cc09686ae8f7b 0x16a44a88745084a 0x1bdc27e866c825b 0x109450f8995136e) (w 0x2440df89db0916 0x4b637f812d0b02 0x1ada02dc39700b5 0x4b44a8877b020a)))) (q (q (q (w 0x1bde02688c48cdb 0x287242cc06b11d5 0x1740f981ef030e 0x2872448c0c70f76) (w 0xb9418487b114a6 0x224420c841b07c6 0x276c09680070122 0x1bfc2c0866d037e)) (q (w 0x122c21286f4825b 0xb7c0fa87b28cdb 0x106420d83d109ba 0x252c538827501c6) (w 0x2407188b7030e 0x1bfc09680910cda 0x10443758714825b 0x1ef420c44dd8a22))) (q (q (w 0x1bae08787308cdb 0x1baa38ac4250915 0x118c3b185a50c9a 0x1b5c38a86f50916) (w 0x82455946eb825a 0xb8c1a687e88e2b 0x22398c7fb06e2 0x72c26d47b387e2)) (q (w 0x217c470856b0b1a 0x178c236854b0572 0xd042d486610cae 0x7b23dec74b0e8a) (w 0x1d3a448c209030e 0x10bc219846f050a 0x198c16d858d0396 0xae442f87bd11c2)))))) (q (q (q (q (q (w 0x16a433085e30a96 0x1bac36887030dfa 0xc3c2604703825a 0x1a0a26dc4db0e9e) (w 0x60426d81f7011e 0x23e0fa837b132a 0x1a6c047875f0011 0xb6c4318275050a)) (q (w 0x1f04237846d11c2 0x1d2c42f85e30c6e 0x12742d4866f0e8a 0x1bd4212808f8572) (w 0x149226dc6d10dfa 0x252c27e83cf0eba 0x19342c684930836 0x19842d281f50ace))) (q (q (w 0x1d8c047885f108e 0x1ecc38a82b90b52 0x1bf4368870309b6 0x23e048812d0dd6) (w 0x1632096c59f12a5 0x23a26dc56b0a56 0xae436b45258b06 0x282a295c5cd0b1e)) (q (w 0xc5c2908a0909fa 0x16cc2b5828509aa 0x195c1bd86610a96 0xdc409645218b52) (w 0x136c0e189a90bc2 0xa1447985270a52 0xae442f82db03ea 0x19842f185210db6)))) (q (q (q (w 0x195c3a5837b0e8a 0x25542b5412d8b52 0xdec096865109aa 0x4b62d4874b0cae) (w 0x165c1ba83cd0fa5 0x244292812c8a43 0x19f4031848c825b 0x7bc0fa885f0d9a)) (q (w 0x11c026833511d6 0x1cc290448d864e 0x21cc07088768a43 0x1e5c2fd86a10dce) (w 0x116c29087630c06 0x14ac22e849f08de 0x10bc21b843f091a 0x16a433085e30866))) (q (q (w 0x1e6400487630c06 0x149409684250dea 0x23c2bf8091011e 0x10de3e98370825b) (w 0x123608e811f0011 0x1d2c4d3837b1001 0x1486024811910b2 0x71410f854b09b5)) (q (w 0xb6c11b81f5033a 0xae4317866911aa 0x178c32b866106f6 0x12742d487230e96) (w 0x14840048093022a 0x1236246810104ae 0x5c40fa889f0141 0x178c395885910a2))))) (q (q (q (q (w 0x127421286f50b52 0x1bd43cc81190092 0x1bd43cc8009084a 0x244381848d084a) (w 0x10c2cb40a1825a 0x15fc050412d8096 0xef2047c15f011e 0xe9446c40a1878a)) (q (w 0xf16047871c877b 0x177416d87570541 0x643e7448d8bd6 0xc2bf8583113a) (w 0x1eaa24ec191000a 0x126c37044db8fba 0x64450a4521892a 0x55c34b45258006))) (q (q (w 0x167e002899a8a57 0x1bf22e6c49d0f35 0x39418045fb892a 0x127429085cd0603) (w 0x173624a8700893b 0xdda1b8c12506e1 0x10541b8464d808e 0x168a1b8c7ab079e)) (q (w 0xdc236dc4d7050e 0xf3c09284150c9a 0x1cc29043718f56 0xff44c485468c9b) (w 0x239c32681230912 0x1bdc20b84ab05f2 0x241b885810f56 0x1936290849d01c6)))) (q (q (q (w 0x1fba2adc2250ab5 0x61c1dd46eb8aae 0x1b6c0fa899503de 0x14dc36d43bb8296) (w 0xff40aa854704d2 0x1e941dd84ad08fe 0x105c1b6855b0dd6 0xdec1d1839b024a)) (q (w 0x27ac25c83710c9a 0x17ec29080090b9a 0x12743d580e301c2 0x10620aac57f0f36) (w 0x23721b8c125079e 0x10641e782e90666 0x12741b883f10012 0x1e6c3d581550fc2))) (q (q (w 0x5562bf85210afe 0x1bfa1b8c49d0011 0x126c37343bb892a 0x126e42988be892b) (w 0x7ba24cc4990de9 0x6040f9455b83ea 0x1c6426b855b0c6a 0xdb422d83710092)) (q (w 0xf3420b82eb06d6 0x12ac1bd84990f32 0x1eac25581250f56 0x105c17c82e886e3) (w 0x1eac23b847508a2 0x17341b8871c8b9b 0xdc624a87110932 0xdac22d878702d9))))))))) (q (q (q (q (q (q (q (q (w 0xf3420c841701c2 0x1e6426d83a3024a 0x12743d584990956 0x4944d587ec89b7) (w 0x245c20b45cd8f56 0x11d422884550b9a 0x55424e87ab09b6 0x11444c844db86e2)) (q (w 0xb9445987ed0956 0xdc426d83950936 0x5561dd81550f56 0x27221b8c8b30769) (w 0x1e6c3b888071256 0x5543d583a1093a 0x1fa41aa86548937 0xba21aac73105f2))) (q (q (w 0x11dc23a84550fca 0x126c0aa87ab0fbe 0x5fc106805289b7 0xa2c0b6800900da) (w 0x15dc07180e1002e 0x12241fb83fd0832 0x239c279877f0ff6 0x12743ef83a709e2)) (q (w 0x6d200bc7ab0742 0x1fc015816d0522 0x22f441083750a4e 0x13c4473801705ce) (w 0xe841aa83a709e6 0x1dfc26d849d0936 0x5e3d581550fbe 0x12ac3d54053872a)))) (q (q (q (w 0x11444c883a680ff 0x5c0aa852100fe 0x214c10c41b580a6 0xeb402980170a42) (w 0x5e3d58155036a 0xddc02388cf0011 0x5c24e878d05fe 0xbf44c240538932)) (q (w 0x1fc23b847505d2 0x148424c80170f56 0x64c00b405380a6 0x133428f899480ff) (w 0x12743cc800900fe 0x148400b84bb072a 0x15fc02987ab0742 0x14c3d583a10a42))) (q (q (w 0x5561e6812480ff 0x5c02987ab105e 0x2a442bb41b5892a 0x106c25d882f0352) (w 0x1fc17f81b50e9a 0x116a0dac495002e 0xdac3cf87cf0092 0x14c0c984d306da)) (q (w 0x12ec3cd8017092a 0x3cc2bb89cc841b 0x1cc30c899901d2 0xfe400481930c4e) (w 0x12ec256820d07aa 0x6d43cd8583024a 0x1fc029849d0f56 0x24e203fc017092a))))) (q (q (q (q (w 0x5c467882f0f16 0x1e6a0dac0530f56 0x14c3d581b50f16 0x49203fc07f092a) (w 0x14c24a8017107a 0x1fc43f807f0f56 0x14e4128980802f 0xdb41b5891108b5)) (q (w 0xf342f7882f082e 0x12ac2c18017024a 0xeec24c87ab092a 0x1fe07980e6802f) (w 0x11dc17482f9089d 0x1eac00b849508ea 0xba418c8984836b 0x1eac00b847508ee))) (q (q (w 0x5e1dd8499036a 0x1a5a0dac9d70fdd 0x15243a1420d885a 0xd562bd857304ea) (w 0x20620d1c1a30b95 0x6fc478436b879e 0xeee18c8416872b 0xc642b9853b082d)) (q (w 0x74402743d5863e 0x76410841d183b2 0x114622486fe889f 0x242a23ac0170cd6) (w 0x26a42934477933e 0x236c15c8742892b 0x243c06d85470a92 0xc241ed84c90832)))) (q (q (q (w 0x1f3c485897f0012 0x16040a5895f08ba 0x182c0ce85c48933 0xf24457823d038a) (w 0x27416d858f07da 0x178c15082a3013b 0x16d42ed879508ea 0xae44f689ef0b6e)) (q (w 0x160436b852d0793 0x6420d43ed802e 0x1741f6449b803a 0x101436b8499093b) (w 0x12660a5858108ba 0x52c1aa84770f9d 0xa8223bc5810572 0xae41518475013a))) (q (q (w 0x16d42f187950bb6 0x5c1e4409d8b6e 0x101423b805d0793 0x126436b814b0a5a) (w 0x156a23bc58108ba 0x178c15188af036e 0x12662db85b50bb6 0x12260db81230911)) (q (w 0x14ec20d807f0aed 0x1fe42188190612 0xb6c541806314cd 0x10641dc84750bca) (w 0x27b424c8a9d018e 0x1792264c0170572 0x258c16d83b908ea 0xfb4264816b11b6)))))) (q (q (q (q (q (w 0x27b40a584050572 0x1774311845087db 0xfb2228c0170546 0x101424e800708ba) (w 0x11421f6c14b08ba 0x106c1dc899f0bd2 0x126454e80c70832 0x11d600b82b913da)) (q (w 0xee41fb848908a1 0xae423a835488a3 0x1741f6814b08ba 0x14b422e84050792) (w 0x160423b86d70296 0x15142f0827286ab 0x9ca1f6c4190836 0x1064004854512fe))) (q (q (w 0x106223ac3f1120e 0x27454e80c708a2 0x101415c83c900ba 0x27b42c0852d08ba) (w 0xd540a58475002e 0x19e21aac5810dae 0x2a721e4c15b02a2 0x27600b89ed013a)) (q (w 0x1ada0a6c14d0d41 0x31c04e845182a2 0x1064202845d0a5a 0x2761aa895707ee) (w 0x1b5a0a6c14d0d6d 0x1a0a04ec581013a 0x5c53787bb00c6 0x31c23ac6e706ab)))) (q (q (q (w 0x11de0a5809d02d2 0xae436387d105b5 0x122600b85930bda 0x12242b9831b11c9) (w 0x11dc20c841b0a76 0x11de04e814b02ce 0x54e00b835502a5 0xd5600b810f0891)) (q (w 0xee43b186230dfe 0x239400b8319082e 0x27422e84770962 0xd5223bc5810dae) (w 0x54a244c733063a 0xe9c472891f018e 0x12c40a584a902d2 0x15420a9c47f0432))) (q (q (w 0x178c38e87190572 0x1ccc2db85b50f2a 0x1d8441c86888933 0x10641dc83550c4a) (w 0x1bfc0878499018e 0x7fc3b944998dce 0x16d42f187190d12 0x268406382750e66)) (q (w 0x31c48f449d8832 0xee429d84890ae6 0xc3424c86ff093a 0x52c254816911ce) (w 0x160404e815308ba 0x27fc32f83548913 0x105c07083b90932 0xc3418c877507aa))))) (q (q (q (q (w 0x12c41d48017076a 0x120423f845d0912 0x160404e815308ee 0x58a04ec5810dae) (w 0x1c2438e86a10572 0x21243b94153802e 0x16a415c85e30cc2 0x43c22e877a82c7)) (q (w 0xfb2186c0170dc2 0xd560708a9b0522 0x58e00b85bd02c5 0xea600b810f0ef5) (w 0xea437d8a250d05 0x1dac22e830d002e 0x1b0434e430d813a 0x236c423415982b2))) (q (q (w 0x23aa0b1c1630572 0x1804001849b0382 0x26441ed83f700fe 0x5940b1884309e2) (w 0xc34242858108ba 0x22a03fc3a7013a 0x29dc0938043138e 0xa5c125824913fa)) (q (w 0x14ec241857706ae 0x13cc4c883db07ee 0x160422e81631086 0xe9c04e830d090a) (w 0x9f428a407f80fe 0xea437d86c30e0a 0x180454085768117 0x13cc4c883f70a76)))) (q (q (q (w 0xe9c03f808b1086 0x1fe04e830d08ba 0x1bea045c48f0e11 0x1064063808b0e92) (w 0xdec1a8848307ee 0x5c04e845d00fe 0x22e0af86e280ff 0x1bea093c15f0e11)) (q (w 0x49c03f416382be 0xfdc300407f813a 0xd561aa815286af 0x22344c8835702fd) (w 0x11741aa884309e6 0x274186807f074e 0x57c0ab869c86ab 0x384414815286af))) (q (q (w 0xfdc1fe84191032 0xd541a883b10906 0xc3404e845d00fe 0x1ba439686e080ff) (w 0x1c020a9c0170dc6 0x54c00b83a90b9e 0x1174384815f0e12 0x160436b809d00fe)) (q (w 0x27600b885e80ff 0x1ac20a9c0170cbd 0x5c3a2430d82a2 0xea62ac882886ab) (w 0x5c1c385d51071 0xf5614889ca8763 0x1d221edc0170b51 0xe1438043ed802e))))))) (q (q (q (q (q (q (w 0xebc40744778dc2 0x11fe0ad867e875f 0x12060af81510d65 0x1ab2241c8db05bd) (w 0x5e454b448990c2 0x12760ca88e88933 0x106420d83b90c41 0xe1438c44a9802e)) (q (w 0xc140ca84d28993 0x5c264836689b7 0x14861fb88188a2b 0x19f229dc3fd0fdd) (w 0x57c387454580c6 0x163e0af86c48ab7 0x25da2d4c0170fe5 0x148603f88190a42))) (q (q (w 0x51c12f81f51451 0x17b43b085d705be 0x38c00445c5802e 0x17622e6c2731096) (w 0x244c13982750426 0x5c0a145cf8326 0x51e00b81468287 0x128a206c0170819)) (q (w 0x5c0a244a3802e 0x52600b8148828b 0x1122225c0170895 0x5c2234449802e) (w 0x129600b84a4888f 0x104a208c0170821 0x5c2074413802e 0x113600b844c881f)))) (q (q (q (w 0xd922eac0170ed9 0x5c1b34365802e 0xd8e00b836286cf 0x1eea1b4c01706d1) (w 0x5c3d445d9802e 0x178600b872e8bbb 0x1d922d9c0170b65 0x5c1fa45e5802e)) (q (w 0xb4600b82d087eb 0x19ba2c9c0170b25 0x5c40445e9802e 0x17ee00b87628bdf) (w 0x21ca305c0170ce1 0x5c0064621802e 0x25e00b8096801b 0x21ba2dfc0170b7d))) (q (q (w 0x5c3a54625802e 0x193600b87da8c6b 0x14d20b0c01702c1 0x5c4bd4535802e) (w 0x19be00b87528cbf 0x27ba332c0170cc9 0x5c3314671802e 0x18be00b862e8cc7)) (q (w 0x19a233cc017107d 0x5c5324669802e 0xcf600b833c8d3b 0x29f2360c01711a9) (w 0x5c54a46db802e 0x1c8e00b8aa88e07 0x1bca395c0171539 0x5c3a846f3802e))))) (q (q (q (q (w 0x23e00b808e8e5b 0x24226ec01709b9 0x5c5474091802e 0x129e00b84a68e5f) (w 0x121a3a1c01714dd 0x5c1e24487802e 0x6b60d68994802f 0x14821e2ca750bf5)) (q (w 0x185420845218fc6 0x1d263c784128e8b 0x6e0f7801b0331 0x7c23a5c7e30955) (w 0x1d360cc899500ee 0x1d460f688fb03dd 0x1b7c37083c10911 0x124624886f48913))) (q (q (w 0x1d4e0a1873313e5 0x21e23abc063028d 0x1d7628c8517039a 0x27423afc98306cd) (w 0x1d8e414877d049a 0xa5a3b2c0510265 0x68c4b34297849a 0x263c2bb41a389ce)) (q (w 0x12ec49e476d8516 0x278a24ec203093a 0x38c3da42238446 0x12941a285168ef7) (w 0x1dfe1c5862b0c8e 0x1e1e1be84610949 0x13da3c5c0810421 0x40c0a2478d923e)))) (q (q (q (w 0x1e6e0d58a408f1f 0x1e96145898f0ae9 0x1ea6001800701d1 0x1eae2da862b0e79) (w 0xfae1f5809b0be1 0x921ecc3d90839 0x960c784eb051a 0x63e41b81db035d)) (q (w 0x164a0edc1010291 0x19842a8428d8ec2 0xae42c983db0bda 0x15463ca85ee883b) (w 0x27da3d9c0071379 0x17b42c947b58bae 0x1ef60358a5e8f77 0x1f123e8ca5b1209))) (q (q (w 0x7a43e247db85d6 0xdd402d804e8fbb 0x9bc0c88aac80b7 0x64c26947e984e2) (w 0x8e01187c48fe7 0x3161ee80c5015d 0x1132404c3c10b51 0xc74226480f8782)) (q (w 0x18143b08144863b 0x1fc40e9817e904b 0x2a020e9c5770492 0x6c0f64295852a) (w 0x20de10d86d88037 0xa8a2bec2930af9 0xf720e3c1cd038e 0x20941b241cd92ee)))))) (q (q (q (q (q (w 0x20961ed88808547 0x104a41ec3c10891 0x1974359483f8782 0x1d4c36848438da6) (w 0x1eec16d472b8e56 0x209c18c84ca8ea7 0x216613e89f69093 0x217e28c83db0c8d)) (q (w 0x145a430c2f1097d 0x55c097451783fe 0x218e30a8412825f 0x1ab2437c5510b19) (w 0xd8420946ad82a2 0x149a1b0c44d0292 0x23942564873874a 0x118c25147858f0a))) (q (q (w 0x21ce105887290f3 0x15ea43fc24911ad 0x23f214bc573052e 0x240a440c18b153e) (w 0xe641ba83770662 0x22d6056822e8663 0x133a45ec38f0949 0x133e0f8852906da)) (q (w 0x1e120cfc19f0c75 0xf6c3aa463b82ce 0x1d440bc85228eab 0x180c2fd47858036) (w 0x233e2e5801a918b 0xdda018c0310b5d 0x26408841e783ce 0x4462a885908133)))) (q (q (q (w 0x154620f84230bf1 0xdfe1c1837f0bf1 0x19a22d7c47107d9 0x1d142fd48d583fe) (w 0x44246bc2f50e8b 0x152c33241118572 0x23761d687e291b3 0xa2290c5210955)) (q (w 0x69403e801501ea 0x15ec19284d106ee 0x5627682fb0962 0x1ae2014c1510cb9) (w 0x56c41240f582a2 0x7b40fa882485f7 0x1346490879e864b 0x178232ec2510aed))) (q (q (w 0x11ac35b46b982a2 0x3b4539841091d3 0x241e13e86dc91f7 0x1b6235dc1510d75) (w 0x1552487c701021e 0xae4088858d07e6 0x5121f9c3db0cc2 0x9dc13c82b51466)) (q (w 0x2094334876101a6 0x16622aac5930bb2 0x50451682a10566 0x245e50c8a569223) (w 0x85448885bf0bca 0x19403385930b4e 0x155415a82791223 0xf6c2f182dd05be))))) (q (q (q (q (w 0x3ec03e80f88aab 0x35c3a488ca80fb 0x9940d6857a8e93 0x251c4e041ad84d2) (w 0x51c2dd87bf0a32 0x7d438c896709aa 0x174063896b0efa 0x16ee035876b00e6)) (q (w 0x15ec27b82e514f5 0x28740f6491f84ca 0x6b42dd891f1273 0x6fc13482650442) (w 0x8844488938835b 0x29744c6822a8b77 0x6fc13285bb0aee 0x1ac03981ad04d2))) (q (q (w 0x8ae15481f2835b 0x9944dc891f84d2 0x20fe17a883e84cb 0x247a132c2651559) (w 0xf8a0d6c265035a 0x2704385426587f2 0x19642f4491f928e 0x251e2a58a4a9273)) (q (w 0x1a724a4c28d0ed1 0x20ec300469d88c6 0x252e1c483668c03 0x254a4a8c2910af5) (w 0x1e7c09649538b02 0x28dc0bf412d8092 0xde41a4837692ab 0x16fc3b3862e8693)))) (q (q (q (w 0x255e263882a8ecf 0x10324afc1ad04e1 0x109425149638772 0x354095803092ef) (w 0x18c3ab807b012a 0x257c13640319072 0x2560c6828f00f7 0x73a00ac39b0029)) (q (w 0x83c012412b8512 0x6360b58a20804b 0xec20e7c2e50dd5 0x2b420c420f82ba) (w 0x4b6021812c815b 0x21021d8c40511f5 0x23a375c1470b6a 0x29c056408f8ac6))) (q (q (w 0x2b6001812c814f 0x1de40d786011275 0x18060fa8a26825b 0x105a420c05d0f89) (w 0x1ffc377453d8a7a 0x1a6a248c49106ce 0x40450246ef819a 0x255a3ffc44d088e)) (q (w 0x16bc21348fb8636 0x231424844278c6a 0x11261dc84488923 0x16be34d80cb0d85) (w 0x1b720eec1dd0269 0x1b32462c695050e 0x15ea49dc6e1021e 0x2a640a24957898e)))))))) (q (q (q (q (q (q (q (w 0x1c03b46718ce2 0xe1c1f6495f800a 0x241c35e415d82ba 0x1b2413e8720920f) (w 0x25fe13e88ac92f7 0x512064c0c9028d 0x36c05747ab8f56 0xae416186aa81b7)) (q (w 0x260e23186e09303 0x7ca4c2c2f50819 0xe1437347d18fa2 0x1741b449898a32) (w 0x263e1c286d8931b 0x28e24cdc209149d 0xe0450449a189aa 0x16624d3c4a30e7a))) (q (q (w 0x6742c8823d0396 0x6e24d5c2dd05b6 0xa8414f8039038a 0x26d61a284728073) (w 0x17ea4dcc3d502d9 0x1c72288c5110c2a 0xc23eac6c70faa 0x17ec33485ad0b4a)) (q (w 0x92c07b40318c16 0x27b454c40f781fa 0x26f60ad867a8b5b 0x1aa24e0c15b0d05) (w 0x22aa4e3c9011196 0xd4c0d748ab8a5a 0x220c3b549c98ef2 0x109431a48838296)))) (q (q (q (w 0x275e301836893a7 0xc8a1d7c3af0fc5 0x56c34541b38366 0x56c31d86768647) (w 0x26dc0f8468b82ae 0x1bd409786a093b7 0x27ae16186b493c7 0x251e34189470d1d)) (q (w 0x1c362fd86350e19 0x1f14010822b04e5 0x160c00180750322 0x9cc0d889ce8457) (w 0x55c35349ef84e2 0x27ce2c084ba8d4f 0x20604380810261 0xc0c8822b0f9d))) (q (q (w 0xd2c409422b80ea 0x4bc35149ff86a2 0x1c9c3994a05921e 0x1f4c3984727915a) (w 0xc03983949417 0x6ec10281ec872b 0x6341e44a158322 0x13a512c14d0902)) (q (w 0x200419980550dee 0x143c088405580da 0xc2400c09d07da 0x5ec3f3403183fe) (w 0x24840ca81848fcf 0x13340d884fa944f 0xb64286858c8363 0xa142b4823a9453))))) (q (q (q (q (w 0x7fc344423b8502 0xc6429e88688ad3 0x20ec414880705d2 0x79a18cc4e71392) (w 0xbfc46089150a3e 0xd261a482e883cf 0xeb610c83ad06d5 0x20621b5c2e506d5)) (q (w 0xbfc1a443bb8776 0x153c25a85348693 0xcac2cd87f70c62 0x245417f87dc896b) (w 0x174432983f28a6b 0x5a60b48a2287e7 0x14f63538a030d1d 0x18c625688dd0961))) (q (q (w 0x133a329c27f1465 0x133e275818b0412 0x51a3eec1e30a45 0xa4c12a4807818e) (w 0x272602e814491bb 0xd8251bc29104dd 0xd9a1b0c3c301a2 0x28e639783850816)) (q (w 0x1f1251dc2410f21 0x1902525c379009a 0x9f43a9464189ce 0x295e18b819e949f) (w 0x22da427c84f0bb1 0x64c0474a5d8326 0x267c1bb4a658322 0x132a537c52903e2)))) (q (q (q (w 0x29d60d784e706da 0x179253bc27b0ea5 0xa6e2df87530536 0x287a53dc4790959) (w 0x29f64f2896b044a 0x1c6a2bfc57f0e35 0x52c44445818b02 0x221c1e783ba9113)) (q (w 0x1952540c7df0956 0x84c4f24a879042 0x7fc0ad809c951b 0x15b416b8518951f) (w 0x2a560c989949523 0x217615c885d1159 0x1d7c3ab4a9788ba 0xd441b8475f80c6))) (q (q (w 0xdc614b898686a3 0x118622f84610f2d 0x1bb24c3c21b0c99 0x1c1254cc68f00c6) (w 0x104c1e0869b085a 0x32c35044118822 0x14fe29f8418885b 0x282a54dc3a106e9)) (q (w 0x13e627c82e50636 0x2aaa10ac215053d 0xa340a2429f80c6 0x164a146c1f300ba) (w 0x296a505c2610bae 0x16447c4a5b8046 0x44c16280b50262 0x52c1e4805982fa)))))) (q (q (q (q (q (w 0xf240a58aa691f3 0x19844264a9d829a 0x21361ed862f0b52 0xea60c783a902fd) (w 0xe0c28c82d70e59 0x137e1ed864709be 0xa0414288550ac9 0xb662fc85d105b2)) (q (w 0x170a2b2c15b0d0d 0x55c33b4a9f8396 0x271438c4aa582b6 0x43c15c82a0938b) (w 0xd8608483608543 0xe2176c2ed06c9 0x2a9e0ce821b04ee 0x2a4e19a847d1525))) (q (q (w 0x1c6a112c2250e35 0x151c38d45598ab2 0x157e296855e8a8f 0x12ea2b0c52d0ac1) (w 0x150438d44bb8a5a 0x150e2a1871a8a83 0x8ba29cc5390e35 0x14b41f1422f8a5a)) (q (w 0xf3e1e7871a87c7 0x1c6a1e9c3d30e35 0x14b41ee43d787ae 0xf8629683e087bb) (w 0x16121f2c52d07c9 0x14b411945858a5a 0x155e2ab871a8467 0x1fb2116c22d0e35)))) (q (q (q (w 0x14b443247ed8a5a 0x20ee41d871a90cb 0x22ca44bc52d112d 0x14b444a48b38a5a) (w 0x2236446871a912b 0x22723adc52d0eb5 0x14b445f489d8a5a 0x22a629688a8917f)) (q (w 0x20b2229c52d08a5 0x14b44f4482d8a5a 0x28d62968a3493d3 0x6a2118c52d0461) (w 0x14b452041a98a5a 0x137629684dc9483 0x18620e7c1cf0e35 0x14b433646198a5a))) (q (q (w 0x14e29680528cdb 0x6d203fc07f0e35 0x14b43b141b58a5a 0x1e6e296879a8ec7) (w 0x12720e6c52d0399 0x14b4062449d8a5a 0x24262968908818b 0x1c6a4e8c52d13a1)) (q (w 0x14b4132412d825a 0x231e463871a84cb 0x1c6a1f8c3f10e35 0x14b42cf43ad875a) (w 0x22d629688b48b3f 0x1c6a18cc3190e35 0x14b4386436b86d6 0x29f653e871a8e1b))))) (q (q (q (q (w 0xd42540ca810e35 0xea438d43518a5a 0x14b653f871a8753 0xb721d7c3af1485) (w 0x166415a829d038a 0x17b413c827704b2 0x38429f429d8b4e 0xb76148857707aa)) (q (w 0x15b229fc9bf07c5 0xf443f645998c66 0x81c101817e8c67 0x26fe0248a548e37) (w 0x295637d84250e09 0x160c53fc1cd1031 0x75428482e705c6 0x152414a85769553))) (q (q (w 0x2a1421286650e3a 0x19cc41089930e12 0x142437f8aa90dea 0x13f437381d50b06) (w 0xb9c1f04aa98e22 0x7543fe850908b6 0x7042c28049000e 0x152c43a4aab83aa)) (q (w 0x1b5c1ed866109fa 0x19c06448759552 0xf542ce86a106ae 0x87423686c7065e) (w 0x193408882130436 0xcec1a985210e12 0xbc21f850905c6 0x180c2d281d50382)))) (q (q (q (w 0x2aa455586d70bf6 0x13f40db86e70e22 0x161443a871d10e2 0x1db44e640c99552) (w 0x14c0f8868d0a3a 0x11425d81930c4e 0x44605a8138808b 0x87649281e30c81)) (q (w 0xcbe36e89870d95 0xf5648382b910dd 0x1d523eec7dd0999 0x1354197854b07aa) (w 0x141c022821d0fba 0x32425d81b709fa 0x1474266404583aa 0x6fc022432f9352))) (q (q (w 0x1f0446c871c808b 0xd4c2c184fd0956 0x25940048111043a 0x1f74275868d0a3a) (w 0xd6428380c90976 0xab415387fd0a12 0x1160ea80450382 0x199c2f6845105b5)) (q (w 0x26fc4c088e90b22 0x1a3412487fd0496 0x16040ea81c1127e 0x1b02064c4fd008a) (w 0x1b4435882bd13da 0x92412589bf0192 0x1ff40db893f0d1a 0x16042bf81d50382))))))) (q (q (q (q (q (q (w 0x89433a40c9808a 0x1c5453e868d135a 0x75428385810382 0xf560fa88f2857b) (w 0x84c06389450a8d 0x1524363825b04be 0x15fc2c9856d0bae 0x6044cf84c5000e)) (q (w 0x141c26a851d132a 0x142417385810382 0x11406482bd03aa 0x1dcc36b40c98cae) (w 0x32429181f5098b 0x75428385810bc6 0x1312064c3db008a 0x3242c985ed07aa))) (q (q (w 0x1142c081d50a0e 0xaf413e86c68193 0x1c7402280c904ea 0x9d43dd84c48193) (w 0x1564320857503ea 0x14241a9899b0d1a 0x16040ea85070192 0x228426242bd808a)) (q (w 0x26a42f681f50a3a 0xc15e81990b26 0x1a3444685590382 0x14241a985811336) (w 0x1140ea85070192 0x3261e286b6808b 0x4e4051809f0831 0xc2c37f88830192)))) (q (q (q (w 0x10dc1ac82e30ffa 0x24038805d05ce 0xa9c2c182ad1026 0x1bdc1a683750382) (w 0x7540228509072e 0x31c3c889c68193 0xaf648081470d5e 0x10943c884ab0d89)) (q (w 0x104c0768749018e 0x11ac2c540ed8782 0x184c07686af0a96 0xaf42db85b90f2a) (w 0x1e4453940ed8b02 0x12ac3e042bd818e 0x51c2db87950b16 0x23e4076854b057a))) (q (q (w 0x126438e868d0222 0x12ec0648535043a 0x160c2c082a70552 0x1c40f28009055a) (w 0x204c0e082eb00ba 0xd6437b843706ea 0x14241738397069a 0x1140ea84fd0ffa)) (q (w 0x277a064c1d50a0e 0x86c2f240ed871a 0x177c4da858c83ab 0x54435442e38a96) (w 0xd34501858e869b 0x239405d8a2e869b 0xd344de4027804e 0xd340ab8692869b))))) (q (q (q (q (w 0xd6615c875286a7 0x1d7a1eac9270959 0x1fa21bc5b50bfe 0x225453f449988f2) (w 0x13ae4358866898b 0x6a283c1bd1425 0x210a0bcc1790376 0x18b425245098b7a)) (q (w 0x147638782df0bd6 0x4e12e801304b5 0x22b229ac15f0e0d 0x18f4271455984ea) (w 0xc5e18b88608aeb 0x1b2c50389d50ae9 0x163e4cc817e8aeb 0x247a2dcc3f707b9))) (q (q (w 0x5fa2efc37b035e 0x8143be8829049a 0x291c387424d8412 0x17ae13e82da8bcb) (w 0x20f22ffc8630bf5 0xecc258446b88d6 0x167e072859e8c83 0x145a333c0ed07d9)) (q (w 0x31c0ed4517871e 0x1b400441db80ba 0x160c1f246758ed6 0x8ac074468d8b02) (w 0xcd447740e98152 0x1b41cc83728d27 0x52c468876a86e7 0x52c09983c88d5f)))) (q (q (q (w 0x2a447780088e0f 0x43c18e47498602 0xabc33e831d8e66 0x1d5634186690562) (w 0x4e40b983fb0249 0x111c2d6845d0ffe 0x54e0a983b9089a 0x50c14180610ca5)) (q (w 0x17b43b082df028e 0x1a6c36882b50b26 0x2a9415882af02a6 0x184552866880c3) (w 0x9a43aa83770082 0x12c0f781f503e6 0xc040048335009a 0xc9c0708aa50152))) (q (q (w 0x18606383b90e92 0x2a403080470011 0x22030c7490602 0x7ca0a9c0a90602) (w 0x54c030806d04ce 0x54e3a48153009a 0x20ac2bc80170e11 0xfe418081f30f3e)) (q (w 0xe8c1cc83a5073e 0x184036815306ee 0xc040048749009a 0x3a607480618152) (w 0x2a407480dd0011 0x54e0b48aa481d3 0xde2141c357029a 0xcd45128a7b0cea)))))) (q (q (q (q (q (w 0x4ca180c14b0006 0x52c3b58051015a 0xf4383439f88a2 0x12c099403d8086) (w 0x12b41cf40438082 0x250c1ef83fb0296 0xc7436941338602 0x16b42df43018df6)) (q (w 0xc042568167073f 0x24341338579002e 0x17d43cf81f314a6 0x4cc00183b9018e) (w 0xfe417289430f52 0x2a4030868d07be 0x3a4023804d064e 0x10e0b3804280c3))) (q (q (w 0x1a4c074806111dd 0x14c4e6406181d2 0x31c2ff86f480a7 0x18420a82eb0772) (w 0x3a60b2876480c3 0x64010845706f1 0x4ce03080a901de 0x84001833906f1)) (q (w 0xb9c03080ef0032 0x4ce054813307be 0x5963428a690949 0x6605480190011) (w 0x23bc099841506f2 0xc0622b8133082a 0x1af222bca4b03e5 0x284a2bcc6c3063a)))) (q (q (q (w 0x12ec0f380731496 0x1c1413e829a83cf 0x17142c9429b863a 0xa6e2bc829b120e) (w 0x1cc18eca4b11e1 0x15da0f3c90b03ce 0x1ef40d4817f13f6 0xe7a2bcc3950316)) (q (w 0x12c07485790902 0x79c3e1806d06f2 0x242c00f80e70ff6 0x2a41328061018e) (w 0xfdc1fd82e70976 0xc04099841510ca 0x10540398456803f 0x7e099801f0602))) (q (q (w 0x7c19c88170011 0x105443282e70152 0x176200fc1330602 0xc720f3c0c71422) (w 0xc7600185d900ba 0xd2418f85411181 0x79c1e7831d00e6 0x105400f8301018e)) (q (w 0x1daa0f3c0610266 0x4cc00f83cf0732 0x1c7c174431d83ce 0x1b41b983330082) (w 0x7c1e7831d0ed6 0xc0738133082a 0x1840f3814b0152 0x2406f8158803f))))) (q (q (q (q (w 0x10442085d88083 0xc0420a80a9018e 0x1f12020c133003e 0xc0400f804100e2) (w 0xdda00fc133082a 0x643e2804182aa 0x6600f8133082a 0xf41e4804306f1)) (q (w 0x6a41ca829a807b 0xf425680f30aee 0xf3c1fd83f90976 0xe8c09283a10fd6) (w 0xddc193804d0736 0x39c03988ef0082 0x105400f80190006 0xee406380610266))) (q (q (w 0xf842bf40198152 0x12e42a3401f87be 0x106279857a807b 0x10e3db85051359) (w 0xf2a030c0b90261 0x17fc1f4809b0c1a 0xcc03382f511ae 0xd9a036c5d90b7e)) (q (w 0x277403d409b85da 0x246a054c17d0516 0x4d206fc82f0032 0x22ba073c47d022a) (w 0x3ce15c88ad154e 0x51a099c20903e1 0x17b43b082df0c02 0x2a404a817e826b)))) (q (q (q (w 0x1940868144812b 0x4ce0c581328153 0x1b7a0aac28902fd 0xbea097c697025e) (w 0x1ce40a2415983fe 0xa260eb821083cf 0x103a14dc3d11191 0x2a3c36942ed87d6)) (q (w 0x199a17dc6850e16 0x38c1ec430185aa 0x1c844bf86d8863b 0x81421e431f8d92) (w 0xcc31285f08667 0x1fdc2728447089a 0xd261e084290842 0x1c2a1b9c9c31419))) (q (q (w 0xde6191815f1406 0x18d202bc0570d49 0x1a8a1afc74506be 0xdbc3e7439b82ae) (w 0xe6a1b7c7f30326 0x18b4246437986f2 0x17ec301809a8737 0x59c1ea409b86f6)) (q (w 0x2de05b88fe873f 0x181c054805f0725 0x117c23085c9145a 0x166003805880bf) (w 0xdd21c9c3a10759 0x1cc31389950a3e 0xcd42bf84bb0326 0x10140398596875b)))))))))) (q (q (q (q (q (q (w 0xf221e5c3350006 0x1b4a1ecc76b0d16 0x1eca1efc5bf1266 0x116c1f0c66903ea) (w 0x31c1ef83ed08ba 0x53c4c083cd0832 0xdec3e983cd1526 0x1f941de8a9b06ea)) (q (w 0xcd41d683cb0dea 0xf820a7c58300e6 0x8421d6ca251302 0x40c36043cb8f36) (w 0x6dc35b86d707c3 0x1f5c2278a1287d3 0x53c19a83e9009e 0xfa61d680731302))) (q (q (w 0xfae19a80030b2d 0x31c29d809107bd 0xfac1e6845b0832 0xf7e17483350006) (w 0x6f41fdc76d02fd 0xf7c3cf8193139a 0x1cd453089790e4a 0x289403984bb07d2)) (q (w 0x53c2bf8335075a 0x22fc04882fa875b 0xfac1e688d30732 0x11f400c86190326) (w 0x1cc39283751526 0x53c2bf83350006 0xf22048c583075a 0x124478414f9442)))) (q (q (q (w 0x1cc19a865b0006 0x198c28e42fb8122 0xffc454825504ea 0x2604165845d07fa) (w 0xf340bf8a9308b6 0x1f4c104851f0ed6 0xdd41bd8725077a 0xe542bf80070466)) (q (w 0x24417d88f1037a 0x1cc00183350cb6 0x2604334423383ea 0x11f41d6ca250597) (w 0x1cc0fa83350e4a 0x1f521efc091072a 0xf341cc88bf0d5e 0x164c2f683df08b6))) (q (q (w 0x15fc1ba87250466 0xcd417d80910cb6 0x116a119c1f500e6 0x1c943f18125079a) (w 0xf7e19a807306ea 0x11740a583ed0a11 0x1f0c549845b0112 0xdd41bd8725079a)) (q (w 0x69441681a7007e 0x164c2f6819902f6 0x23bc4ca899f0a46 0x8cc00188f1037a) (w 0xe5417d857f07be 0x24403983350cb6 0xb6c0ff8a668113 0xae42c985ed0cd2))))) (q (q (q (q (w 0x164c2f686d7063e 0x20b404483990ed6 0x267c0d2817b0a46 0xf7c11989950332) (w 0xbec2bf88f1037a 0xe541ba88ef0006 0x24403983350cb6 0x47c08c83ac8113)) (q (w 0x116a08cc7b303ea 0x1c3e183b7003e 0x22419a807306ea 0x267c291401f8232) (w 0x35c3c94199932a 0x1bd430b840d0826 0x9d407d88da834b 0x643b181a50e6e))) (q (q (w 0x16c54980bf0772 0x6640fa851f0fba 0x24447782eb02fe 0xdd43e9857f0976) (w 0x2242cb81330056 0x2a6c3b580030e4a 0x1cc19a8119077a 0x16c102850680b7)) (q (w 0x13c3eb878a80b7 0xb2a027c07303a2 0x3dc1258131029a 0x157407781d30aee) (w 0x8441cc8087010a 0x13340c284ef0b1e 0x744027803f03c6 0x165c1ba800703ea)))) (q (q (q (w 0x24404485830006 0x46419a857f0976 0x1202027c05b00e6 0x4ce0a5832114f2) (w 0x3a434c83710e89 0x2fe37a847d017e 0x2f407d808301f1 0x1d4c13a80ef02de)) (q (w 0xe6409980bf1302 0xdd4175872512f2 0x23bc048899f0b06 0x1c4ca861f0316) (w 0xfc00180890b2e 0xcd408c804f03de 0x35c2ff403f80e6 0x116c1dc86c7009f))) (q (q (w 0x16c01f801f0fc6 0xbac04486f50232 0xcd403988ef0e4a 0x25fc38e401f8122) (w 0x16e36386d7007f 0xd9a041c05d100d 0x21dc3d3408990ee 0x2fe0c987a48123)) (q (w 0x191c0d082b30eb9 0xf6c42f88250cd2 0x15bc298825c81d3 0xd7c2ec40ef84fa) (w 0x64c03888f48233 0x1be03788f48267 0x20fa0b7c0cd0ced 0x1b4436686d513ea)))))) (q (q (q (w 0xbd44518a588333 0xde407a41a1907e 0x18bc12c85be81eb 0xd601a81b8834b) (w 0x69e15d81c70b21 0x20220e3c29101f1 0x107c3fb41d188ba 0xf041b086450846)) (q (w 0x18542d282f50ce6 0x17ea0e9c5fb0c46 0x1b22119c2f513ae 0x28ec4894259906e) (w 0xd9419f83ec84bb 0xaee2fd860306fa 0xb2e0a28067078d 0x17e2df814500be))) (w 0x44188859508c1 0x424221836306ca 0x2fb8152 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(6,123624987840968476690931730),(9,93702598165047054264844328),(10,1121523315909451977),(11,1117019163707097185),(12,14161666199),(13,1035927981665894568),(15,14698537099),(17,8043712753078981705863),(18,8892371075658583056529),(19,68007981018575742270840969),(20,175925820325917),(24,279801652919531071513886457873),(26,234211372765085711),(28,94902890714778204033654824),(30,1099004767009914994),(31,1441288224160276512),(32,136905372401833),(33,9150670554527729844392),(34,15906488491),(39,47834259308599),(41,74962256293718160636829811),(42,936862535705043083),(43,61964384938171274156474513),(44,6899897523071393882256),(45,1441288232684142624),(47,31608162070392665428455667255600327139171900850202),(48,56826191963904516446953612),(54,34458186293667916167774230),(55,132502292406407),(61,1121499123901980838),(62,6789090952341408063631),(63,995415378846400626),(64,63173310847859545213141137),(65,157240297381920),(68,12323393397626606575630),(69,123159127375905),(70,554660008236408864685138469000),(71,1035928528602734689),(72,108206793631067478386597926),(74,1121499123834781831),(75,846853145309220565352855535686),(76,85232590958001442349342730),(77,63169731774145141888139278),(78,3959816224),(80,34759827421229969580310534),(83,14429872275),(84,1288079526508888075),(86,963884131992952971),(91,4462657536921223530864991035064458),(95,1121528813870047413),(97,1288082823433101326),(98,296761785104262134830914751935056557793395),(100,1941675),(109,64987511238522682488291475),(111,15503909071),(115,66196068168295132548989075),(116,297139765346391497843291848736),(117,117659959230615),(118,4169401056007138213937),(119,931024605758256128664122351638),(121,11807330400682985840672),(122,16107044897),(123,815239503753166984),(136,66497856869814173953056908),(140,3579064714900919287830),(144,981870491076845706),(145,68010231737543660301041803),(146,123709286916303),(147,1835041),(149,100617461899411),(150,9187564043222958350450),(151,10552501493742019657754),(153,1085494517682331793),(154,1950149901874888726),(155,465519862336850895076083253388),(161,157232310468630),(162,157232310468622),(163,157232310435854),(164,157231907782670),(166,10470228001),(167,1013423726350532641),(169,123705595461665),(170,833266547921584281),(172,7583760401),(174,53332488609809),(176,53332219920413),(177,123159932780577),(178,106393737249296278226206736),(180,15100780689),(183,684626314036174864),(186,111234457600773039487164461),(187,222104838832168),(188,1035930730847666349),(194,9150666051479267491982),(196,11342585991),(198,123708950913169),(199,1121528813870252205),(204,56829162313820535711506753681273577530),(207,33853797224871843798065196),(208,56826829551951518652948248394123624463),(209,1121528813870080169),(210,2213875032562933694490),(211,14020939676883748233242),(212,74962256293718162583183475),(214,1121499123834839191),(215,1121528813870252208),(216,9150666051479267647654),(217,128102769434758),(218,9187559539076595515507),(220,234211372765085706),(227,9187302795410364612756),(230,69521278363136448215449715),(231,1121528264047370354),(232,995358745675096090),(233,34760417780098970413555718),(234,517946396499173398),(237,157240565883023),(238,66497783078335928956305556),(239,1121528813870096557),(240,71333560143779537324466315),(243,252227969559511054),(256,4132304886632550826000),(262,7600743172038122463310),(263,436899746691629073),(266,6368825186185023938097789209231366),(268,132506252378321),(270,1121528813870399659),(271,34456378341592113233592338),(273,968375087236817043),(274,100617462112370),(277,13893034119),(278,100617327632498),(279,819754100241612915),(280,616566683599636299254683041907),(281,463918595677175822),(285,7708226809830834997905606192988217),(286,1711543786435682336),(287,940870701837821535947617566792),(289,103916131229862),(294,136905372786865),(300,8855274924974552252467),(302,127005875413142),(306,1103501769634365555),(309,828762947891413043),(319,1441184319908610073),(321,1245217),(324,1080967826297389200),(326,93469628694554),(330,136901614207129),(331,1121523862779265176),(333,64987621918987124745617555),(334,1072173342002614473207792746519),(335,12322934004626561294353),(336,172629432950834),(337,2951834876848168452110),(349,436892599731879950),(350,8523377664432269901847),(356,127008760193063),(357,7018421859325961128904144206430234),(358,569519219266552935536223912070),(360,544999334170427496),(364,63145794518835847095676071233095958580),(366,1121514517198987417),(368,36271058496239748084465688),(369,7707615265637301317279372867502108),(374,56826383301802037027020098710056026118),(379,114852233012468613651243080),(381,55501069833355360575853292907055546395),(384,34155733486840923138981937),(385,127008761307271),(390,119857237147681),(395,13208332681419567013961),(396,9187564043225575850098),(398,8523382168583600005267),(401,131951059927073),(402,93469628891168),(404,27506272503543844001349638),(406,2878034390303264292870),(407,8892398123648451821734),(408,8523382166934332252302),(409,1121528812595183789),(414,436899196801646618),(417,436900295977967656),(419,29017319088589939268976656),(420,471006293541859169428238257925715126272006),(422,100065826226209),(424,75264487703576477149823091),(425,12214255649),(426,53332488683552),(427,15033630753),(428,3959881760),(432,104584702257691367991533587),(436,1504245711217672206),(437,1035946126091075698),(439,69823804943422887336272010),(441,6863017558367844589683),(447,1837530776011939919),(456,27506272503542194532073478),(457,8892366595151787335794),(458,1035941726299537547),(460,116562259992721),(461,106694455764894935777804314),(462,132505044328590),(463,123708950945945),(467,132506722214096),(468,9187564043225106022514),(469,132505379938449),(471,123709756219537),(472,103371201177185291808202822),(477,1035946125889773774),(482,50029926785038),(484,10470162465),(485,72542412189929220567335027),(487,118211795902578),(489,120410819158130),(490,123708950970525),(491,117112149532786),(492,16174415905),(493,413),(494,981902380739747955),(496,32989308600349),(497,981901281160478835),(498,981902380672106611),(502,53332488618016),(504,118209782112370),(505,36271980955053816499568689),(506,66528238829624),(509,1121496924073296038),(519,1540279456911474710),(520,846825948315481241548315213846),(521,1540278906820018198),(526,544997683493404731),(531,7895909108658951815200),(534,10200997911),(539,15237978922789741264913),(547,1558296054712647754),(548,1558361475721682970),(549,1558296054712582170),(550,1558295504352788506),(552,1277985),(553,121510196109427),(565,12765664862997775097882),(569,29017651170518961222123548),(570,8043708236829399711766),(571,8855419053355559501905),(574,121510733349021),(575,113259361976353),(576,15033663521),(577,11807033199947459985440),(578,123160135155868),(579,1585329197751664657),(580,104580127140965141401460814),(581,53332421574688),(583,3579078221850168524822),(584,8486484176278274039822),(585,945838393240854617),(586,1085481871889268902),(587,12322888959833724805134),(588,8302030246898272804978),(589,14429577351),(590,69823362217045024662757491),(592,66497856761726133561598091),(593,1585320401323098144),(594,1585320401323032608),(595,4464621025927824343072),(596,64985297241889629805297678),(602,2332729671694044334416522490560518),(603,27381350499),(605,1859699),(609,108203104070562660382826534),(610,69521278376647797054750835),(612,131947905556559),(615,1085494518957596841),(616,1040455771018838151),(621,127008761372807),(622,846820507706404471567714803734),(623,4464621020979418177569),(624,7626485627525553365355790273511464),(625,931039717331005828323848421448),(629,1085497268072366281),(636,74962293196215708481609896),(637,9150666051479267508390),(643,113811266052235),(648,517963990832963606),(650,12323505958480165519374),(651,1657386792527863825),(656,8486515702034012422344),(657,132506721845420),(658,113811937222791),(661,113259898847265),(662,136901345615986),(665,2951834874649145196561),(666,126458870415393),(667,11141210161),(668,16443531378),(669,9187559539076595622088),(670,9150598456795812077584),(671,594279228978066643760893263987),(673,15235178610),(674,837748700830187535),(680,1837521980254511180),(682,355816809846669344),(683,136905641074802),(684,175934276067360),(685,136354475212833),(687,136355885252723),(688,134704402956403),(690,126453501706273),(692,9664602161),(696,12987016787981905813536),(698,511825889608644089368301604118825305440310),(702,1121530463204581529),(703,1794162),(704,1532018),(706,14631256179),(713,432),(714,213856219643910),(715,8486466158039661658246),(716,113647919167146770964578360),(717,222652312666118),(718,224851335921670),(719,968376186748067955),(720,3449143),(721,4169432579003828797472),(722,3514655),(723,3547451),(724,50583642456090),(726,119859250954267),(727,981884784526180375),(728,3350811),(729,66528171720760),(730,3383583),(732,995415378779332723),(733,8892172917275649982630),(734,1117015865104793657),(735,2147696662),(736,118211460325511),(737,4132561606655254822952),(739,162181455118376),(741,136905372336297),(742,968374537145335946),(743,69822218266648745949265946),(744,224857711607857),(745,1396182408629731366),(746,124523824041332732282142752),(747,3547447),(748,2147663886),(749,3416379),(750,252227969559478286),(751,75264155675692297979297873),(752,3221487645),(754,1117015867520909405),(756,420),(757,1441218405239021600),(758,3547457),(759,416),(761,1288077325875019802),(762,7896143326083057901707),(763,48384350666807),(764,224306009833544),(765,428),(767,47834259308566),(769,3514703),(772,3187027),(773,424),(775,3383639),(776,34760011924705551143452694),(777,3449175),(778,3514711),(780,7785363769252576936051),(782,3383643),(784,100957481194278136622710854),(785,3514715),(786,1504253408134668358),(787,127558852821175),(788,1824024375511933004),(790,3514721),(791,32989308665882),(792,132506252435616),(793,9187523502032567820403),(794,53332220182560),(795,3449191),(796,3481959),(797,132506251927705),(800,132506251952273),(804,12684992654),(805,9150670554527931392200),(806,3959832618),(807,3449203),(808,132506722107595),(810,9150670554527931400392),(812,3449209),(814,136901882740917),(815,53330005327897),(817,66528171753532),(818,7785513052),(820,4026925088),(821,3416411),(822,569518312461471699435135221875),(823,544999334170386520),(824,10552519497145680920590),(825,4243215057748501389391),(828,66524144861216),(844,117659959230487),(846,436899197472956448),(851,136349643374625),(854,113260167282721),(860,393245),(861,136349911810081),(864,32989308600346),(871,9150593984536695742522),(877,517946946456313882),(885,270242368068960270),(887,981868287690989591),(888,14362001441),(889,708171223601909577270332014624),(891,114363102224523),(897,544997684231733304),(902,554663031952743786333545431062),(906,132503433453707),(909,12081045649),(913,846820508149126327687409426454),(915,409860005442093078),(916,9150621011627119288416),(917,10552519497145680920598),(918,66527433523256),(919,508960090113040416),(920,74962293182698311858643142),(921,1288079525166710806),(925,1008908577555570715),(926,1585320401054597152),(927,13872496542763753201752),(928,1035947773545725979),(929,50031738748950),(930,48384350666774),(931,53332421509152),(933,123709756670152),(934,69520835506151446361014406),(935,3099395317540793450536),(936,1049465169229775018),(937,4026990624),(939,1288072926284922897),(940,9150666051479267770566),(941,981902930159935603),(943,100955858443749603603120145),(944,3547423),(947,6789226010846232313882),(948,1288079525166710798),(949,15033565217),(951,1013423728900579470),(952,8486488679886492393677),(954,118211527385238),(955,1080987619922919581),(956,1121528814205984944),(957,118211795673235),(958,136905372786872),(959,15200626076826045120544),(960,70428415458710186940809350),(961,3481935),(962,1085493966248738986),(963,12986944727088460570656),(964,102814874558598),(966,8855486620552029077654),(967,1288061931168702478),(968,127005875388566),(969,9150593984536427307062),(971,213310893555784),(972,120410953146515),(974,127558852591799),(975,127005875323022),(976,10551947485560401297437),(977,1278013),(979,13208413754460270542886),(980,117657945956491),(981,3579064711049474424846),(982,1008926173768187931),(983,102816149545099),(984,113812004274315),(986,1950106471165780006),(988,1035930179346415643),(991,3481969),(992,123159933321309),(994,981898531508961418),(995,15101173920),(996,1918659564040838266886),(997,16643465271),(998,1666398390298755122),(999,102265722617994),(1000,113810863341714),(1001,132505379938511),(1002,1441288232414609440),(1003,11409891470),(1004,11585073225236054728730),(1005,981898527750832199),(1007,132506252443855),(1008,118211393167510),(1009,123709890977992),(1011,131953543487632),(1012,842274297670189194),(1013,121510196502728),(1014,136904768651379),(1015,1121530463741853896),(1016,16712106153),(1017,127008761233591),(1018,53332421525578),(1019,27506161805062804009533446),(1020,175925618802717),(1024,508960090381312032),(1025,1085494518957400233),(1026,12987052816778052313120),(1028,517964540790104090),(1029,9150670554526656102568),(1030,15090724729618744590346),(1031,12765664862997775466522),(1032,1396163716999209010),(1034,136905573720217),(1036,1035946125889749192),(1037,8486466158589753508040),(1038,109413756493959),(1039,27448025128),(1040,15906644173),(1041,136904701657257),(1042,3758489632),(1043,8560329705974331457736),(1044,136905574195431),(1046,75264487744095128156168307),(1048,1085497266327126161),(1049,4462635249165255837419295248351370),(1050,9003002017000365203609),(1052,1288072926284955665),(1053,1121528813870293106),(1055,103367400792108542871592982),(1058,986402681496641678),(1059,6510051384),(1060,8560329705974331482318),(1061,118209782366343),(1062,4243165518150721036314),(1063,118210787803150),(1064,96768433021074),(1065,8486488680436583743688),(1066,4169455099202062680104),(1067,75264524642109967228846280),(1068,1396182410777255974),(1069,1711504759947362364),(1070,14020966784795389943840),(1074,981902930495455347),(1076,1085494518957662409),(1078,118210789040281),(1081,132506990534801),(1084,1585320401255989280),(1085,127008761258150),(1086,127008022913159),(1087,136904768463029),(1088,127008761004201),(1090,1441218408795824169),(1091,132506252443860),(1092,15100256289),(1093,225331384385924658206475477010),(1094,136901480063090),(1095,1085494518890602715),(1096,132503433461929),(1097,1657386792259280973),(1098,981902930294153331),(1099,1040451375120064627),(1100,132506654998729),(1101,14429085719),(1102,6863013045421294633075),(1103,175934275977248),(1105,1540294300318351379),(1106,1121528814004502732),(1107,1121523315976560841),(1108,136904768725107),(1109,136905372541043),(1110,175925820325920),(1111,175925820260384),(1112,1711431087567896661),(1113,136903225057395),(1114,950359589014364275),(1115,842273746773524627),(1116,968376736504135827),(1117,1121528812595175628),(1118,12987016787981905428497),(1119,9187559539075991535731),(1121,136903493353653),(1122,1116994972370288697),(1123,8523364149785433104498),(1125,1288077325875019790),(1126,1040455772629557383),(1127,9187564042673605443754),(1129,123709823811791),(1130,62126433763345),(1131,463919145969901590),(1132,66528171884636),(1133,136351656902713),(1134,75264635128894884081246356),(1135,224854087524358),(1136,175929981050912),(1137,222657211752454),(1138,123709890822301),(1139,123709018407069),(1140,10469744731),(1141,132502560841870),(1142,132502762373262),(1143,113813011087499),(1144,1035927981263011974),(1146,132502292406414),(1147,1013430876330262673),(1149,131957033328807),(1150,127005405561001),(1153,1040448076048335047),(1154,113809252540550),(1155,1116994974383554617),(1156,1103481976277581939),(1157,118210788909194),(1159,1080983769819512859),(1160,23878461900911795373342735),(1161,127005942538390),(1162,1040455773166624934),(1163,17833759015862354661564422),(1164,11437499272096421175334),(1166,936862535705018507),(1167,1080987069696835665),(1168,127008760782983),(1169,1693419988063158328),(1170,1121528813870399654),(1172,121510666264714),(1173,1049465171377447046),(1174,1121520016569270456),(1175,1657386792259280913),(1176,927843788289327131),(1178,56826413423925238221193362),(1179,102815814008966),(1180,377),(1181,981897980947316763),(1182,8523413693231168536710),(1184,98967926169768),(1187,916150590515426508145647042576),(1188,50031738748942),(1189,12322933991431280402446),(1190,1121528813467541680),(1191,1121530463137620135),(1192,136904768413849),(1193,927844335696650318),(1194,837770148085891244),(1195,1121523314164433063),(1196,56826413423925238221193367),(1197,102815478538382),(1198,103916399698089),(1199,113259563843727),(1200,1013429776415981724),(1201,1540347076943732806),(1203,127558852501670),(1204,11812397191),(1205,127005942538416),(1206,2877773149089082458118),(1207,13577348635934797389872),(1208,132506655137993),(1209,132503232192657),(1210,1103505618394939548),(1211,12987052816778924843040),(1213,1117024661197946937),(1214,118208708296839),(1215,1441218405171912736),(1216,12483526717),(1217,981897974974750798),(1218,12618036865563303231567),(1220,13577731441902855397424),(1221,1080981022584717456),(1222,1504280895925338182),(1223,8855274878243026100282),(1224,1049465171444646094),(1225,123159664853081),(1227,128104917180558),(1229,136905372598441),(1230,981898531710288010),(1232,1612416770911297606),(1233,8855364996965891448886),(1234,3506273),(1235,15054128484548048707616),(1237,14316384944985047793696),(1238,9150670554525783654568),(1239,13208337187767973437478),(1240,3288653839),(1241,8523413690482456576143),(1243,9150670557824788332711),(1244,75263565195218960382132368),(1245,569518312424582741825109966982),(1248,119856431841313),(1250,136355549855849),(1252,157239759601690),(1253,968375087236792473),(1254,9150666051479267631272),(1255,842273747646120104),(1256,134704335847539),(1257,544988887064903712),(1260,13872496542763753201720),(1261,9150670557824788332686),(1264,136903225057464),(1265,157244525314074),(1266,127005942538418),(1267,136901614297260),(1268,1103500118286458995),(1269,126454307012669),(1270,119857236893723),(1271,8597025012095827361942),(1272,14430126103),(1273,1859771),(1274,963872585039691799),(1275,1396163716999208998),(1276,118207768879242),(1278,4543799557155107736773363735101585),(1279,121509928083591),(1280,126454038577185),(1281,123705595469969),(1282,86447051521488350125883479),(1283,222657614946376),(1284,224306882388040),(1285,30239925518358),(1286,6863017558368784269427),(1287,13872496542762075299913),(1290,1085470326815826055),(1291,113811735838855),(1292,213858971246598),(1293,1085497267669303441),(1294,132503232192680),(1295,16174710961),(1297,123705796829329),(1298,13892812833),(1299,1117024664487215239),(1300,114859759302076631938990136),(1301,123709286514833),(1302,213858702778378),(1304,914332990414569614),(1305,2176950012070290743302),(1306,75264487744095128089059443),(1307,1121496924475826326),(1308,826978101976098343806891646990),(1310,127005874397233),(1311,1441278886632972320),(1312,837770698042974323),(1313,123709823328401),(1314,1116992773615460380),(1316,103916399558813),(1317,981898531509198990),(1318,113811265994887),(1319,66524480462880),(1320,1441182120080048145),(1322,9150593986729276547159),(1323,33853797224876791600390188),(1325,8043712754728249147527),(1326,1040434330541932691),(1327,102815948218510),(1329,136903493329049),(1330,100616522113121),(1331,1116992772810154000),(1333,1080983767806246939),(1334,16712007737),(1335,8892267506062165672078),(1336,968376736571383955),(1337,981902378725490711),(1338,75264524642109966758838415),(1339,32989040082969),(1342,1085494516138827890),(1343,69521278376647796853375091),(1344,8892366595152122929266),(1345,1117005969499996217),(1346,14630527069),(1347,74962293214230107460862152),(1348,931005871798895159290219675704),(1349,1117012566838542363),(1350,127005942538291),(1351,7583784977),(1352,931042135182645058132087799841),(1354,127005875372171),(1355,14020966784804046987296),(1356,1117005966950203407),(1357,1085491219147604110),(1358,123709756244001),(1359,4132561606655254863912),(1360,1040455771018895529),(1361,7896044216647773003834),(1362,10201727009),(1366,842273747645841542),(1367,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf41c0838500bd 0x17e2fd86230b4a 0x65e0cb830509a5 0x2502182c15f0da5) (w 0x6ae0f881f30356 0x49c23c814b0959 0x239218fc127153a 0xf54256807f112a)) (q (w 0xcd615c86628643 0xed21afc16908a1 0x1dd40a583638f8e 0x1b6c16981d486cb) (w 0xb4c03f84ac85a7 0x19f40878365018e 0xc7c4e0814b02b6 0xd7c55283c90c76))) (q (q (w 0xd960ad868885a7 0xd4c070877506c5 0x2a941e4863b05a6 0xb4e093814b06be) (w 0xf3c01ec5570079 0xd3407081c686bf 0xa84109835f0db6 0x120405d814b0572)) (q (w 0x37c2f785db021e 0xc443d340bb86ae 0x7ac30d81810876 0x1cb411c81b70ba2) (w 0xb5416b862f0d82 0x1464548807103ea 0x18dc05d855b0e52 0xf6c2f486470cae)))) (q (q (q (w 0x14d40af870b021e 0xe941cc83e701be 0x1dac182816301e2 0xdec18f840506ae) (w 0xe7c1e440bb85a6 0xb4c05d83a3154a 0xbe400c84168177 0xb5c4b740198fc2)) (q (w 0x52c258812681e3 0x23ec44e40bb8176 0x38443682910af6 0x2e41628130838f) (w 0x4c6514856c8173 0x53a0f5c5830641 0x53e0a58283073e 0x7ac2284239824e))) (q (q (w 0x49c05d814b0962 0x7ae0ad8a668177 0xa0e2df889b0b51 0x982169c36d082d) (w 0x58437d42d581ae 0x102c00641618d62 0x1b437e400d81a2 0xbe615c8a7685af)) (q (w 0xca42ce84b7062d 0x184c077840e862f 0xbb2077c6590b42 0xc3c00880330682) (w 0x16fc2ec83550c2a 0x1c3437d85fb0e8a 0x7d40d740118a22 0x18243cb41af86f6))))) (q (q (q (q (w 0x18942368381012e 0xd5431a86130f06 0x8ca04bc5e90c16 0x28403281450076) (w 0x1e0c3128381130a 0x18d406a87610c26 0x164c2f4860b06aa 0x1bea01dc2f511ae)) (q (w 0x3542ce42ed8e76 0x5e61028178861f 0x18d218fc77f0141 0x2a3c3684321871a) (w 0xe2401843298d06 0xf6c2f180f28063 0x12ca079c5ef0bb6 0x52c2ff813b03a2))) (q (q (w 0x13542b541d18782 0xd362f986c68683 0x1bb21afc1ab1225 0x4a1b1c57112ee) (w 0x13c447240138b8e 0x64c12e835e86cf 0xfb41ae844a84bb 0x17447a8a9886bf)) (q (w 0x31c02e825c86e3 0x17ec2d285bf028a 0xeb651f86d086f3 0x16940a2846306bd) (w 0x25fc362435f8bf6 0xede08786d6876b 0x15b41608439033d 0x23143a988250b66)))) (q (q (q (w 0x152c1ed86570d2a 0x14dc004419f8dba 0x31c07280e30dd6 0xef60c985cf06e2) (w 0xf1e36582b90fb1 0xf260a5864107b1 0x1a6a1e7c0c70b9d 0xc340ab83d58c76)) (q (w 0x9744af889c87bf 0xa8413a8a8c87d3 0x1ccc2db85db0e4e 0x66e0cd801287d7) (w 0x944b5849d02a9 0xfaa012c20b0326 0x55608782b9079e 0x1b34376897f0d7d))) (q (q (w 0x1b7448385b2879f 0x1cc525879e87d7 0xbfc46385250012 0x22c31d86ac87ff) (w 0xe143a344058a56 0x17ec311835e8817 0x17b41d6435f821e 0xe3c2ea43ad8b26)) (q (w 0x37c367438f83fe 0x25ac3f38a0c881b 0x19f40ac82750326 0x12ec029440f8db2) (w 0x164c2f68a3e8873 0x241c25386d28877 0x1a6a21ec40d0dba 0x1a52221c9c11406)))))) (q (q (q (q (q (w 0xde2227c67d031a 0x16a1d6c3ad076e 0xeb402dc5930bda 0xede21e86d8875b) (w 0x10f63628793094d 0x1a5222bc0751209 0x1a8222fc67d1406 0xd960ab83651406)) (q (w 0x1443d4824300c1 0x1e7c12e871b0092 0x1260c981f10f9e 0x1862288365024d) (w 0x117c2284243875a 0x1221b2c15702b6 0x10841a3404980e2 0x1243b543ad8852))) (q (q (w 0x12622880bb0296 0x12921f4c19307d1 0x198a230c37d08de 0x1236355898108e2) (w 0x1276105855912d5 0x1d7a259c7990d9d 0x164c2fd87610c06 0x12e62b3823a896f)) (q (w 0xad415981fd0025 0x237c23085508027 0xf6c2df80670c56 0x244208cc5d90232) (w 0x15542ec81f903fa 0x3be06b80ee89cb 0x52c1ec83b3095d 0x85e10b84e0895f)))) (q (q (q (w 0xd4c0f581d50cf9 0x1b7424686d283d7 0x19a451e8752891b 0xe141f644ef9302) (w 0x13ce36686d30db2 0xf1a17ec2fd0fe5 0x169c52281030cc6 0x12344c085930ea6)) (q (w 0x189a1e3c4ef08ba 0xfaa246c4bb09d2 0x35c08c43eb8d9e 0xed2284c6cb0e1e) (w 0x18ac1e7850912ee 0x1bd41f583db0bc6 0xed625d8869091a 0xd8e4bb83630e41))) (q (q (w 0x18ac17e86f50e12 0xed402d84bb07b6 0x117412183c708fa 0xc1419a855a85fb) (w 0x2217ec45d05fa 0x19f4158887d0942 0xd540ae86630966 0x1b741bc81010da6)) (q (w 0xbc04c87cc866b 0x124c43e80090772 0x16c431e84e30966 0x38419a8a09140e) (w 0x1b4c094843f097a 0xf6c32b83790a96 0xbe36e85e90c9e 0xbc3678341104d))))) (q (q (q (q (w 0x195c4708805033e 0x152c1ed85ed0c5a 0x1b743698593134a 0x12ec28584bd0d9a) (w 0x26620a8618805f 0x51c0cfc0c707d1 0x18142f68761093a 0x26422d832706d2)) (q (w 0x64c08082eb06e2 0x1bb415c83bd0fe6 0x28c43cf43358976 0xcdc10588308683) (w 0xcbc1a0804700ee 0x2994080809908b6 0x12ec0cb83790fe6 0xc9c4c68340808f))) (q (q (w 0xbac04c86e308b6 0x1fcc0c980470202 0xbf425d833506f2 0x11e2fd86030486) (w 0x203404cc551134d 0x464230810b0282 0x18ac376870f06f2 0xcbe2fd85a507b6)) (q (w 0x9d43f9881d060d 0x209c26a832f1246 0xf6c32b80470dea 0xbf4277802f0976) (w 0x212444c402f8486 0x12ec017886909d2 0x11e1c384b6805f 0x10e4017c02f00b5)))) (q (q (q (w 0x17ac0fe834285fb 0x1af427988050cf2 0x178c36686d30db2 0x66a197c3db0c56) (w 0x17ac48c82b50566 0x1b244bd82590cf2 0x17a42d083db0bc6 0xfbc25c88ac8337)) (q (w 0x178c40285710e5e 0xf6c33086470c56 0x4a12cc4bd0336 0x1afc42382df0436) (w 0xf6c2f182591506 0x12f40cd85e90b42 0x86c00985ea84b3 0x96436285bd0cf2))) (q (q (w 0x168438e832f0336 0xbf41ed85e90bc6 0x92009c4bd005e 0x35c0ea40258176) (w 0x1bc41a9802f8b7a 0x14a0cdc0bb060a 0x1dac0af819b004a 0x4e25d801306ae)) (q (w 0x20142fc842f134d 0x10ec36e402588c2 0x7c18e800884b3 0x258c22d42b3919a) (w 0xde41b782eb0202 0x17ec30a801f0fe6 0x18ac212897708ba 0xacc37a871d07b6))))))) (q (q (q (q (q (q (w 0x1c2412184bb0026 0x7242a68a568567 0x19e42f583f50e5a 0x103435e89070c6a) (w 0x15d20e4c4bd0da6 0x1094077854b141e 0x142c25e89d312ee 0xf6c32b862b0bd2)) (q (w 0x1b1215ac0df0dea 0x37c37a82b5005e 0x164c2f682b30392 0xbe009850b0e3a) (w 0xcc41f380ed115d 0x1c44e983db0bc6 0x10f41c782810cf6 0x17a421280ef0d92))) (q (q (w 0x86c40840ef87b6 0x1c7407786c50b7a 0x17a42d082b3076e 0x90c01781a90dea) (w 0x22017c0130976 0x66a077c19306e6 0xbc0af80130092 0x4c2bf82428027)) (q (w 0xadc0d280288027 0xa61ed85e30206 0x13ba017c0d3028d 0x126121801308f2) (w 0x12ac20c83cd0431 0x2a54004419b81c2 0xa1c41281f50f32 0x12ec0cb819b0d42)))) (q (q (q (w 0x66e02e89da832f 0x147c0cd819f0bb1 0x209c25583b30a36 0x9644b88049032e) (w 0x14c12180130976 0x126121857f0976 0x12ba0cbc0c70bb1 0x90c25d8053111e)) (q (w 0x90c2bf80490026 0x25c43f187de8093 0x14c02480130486 0x126121857f0976) (w 0x1c4198405380b6 0x7541d786948337 0x55c1a987cb03d6 0x2ec37880d702b6))) (q (q (w 0x4c029804906a6 0x23dc55240138486 0x15fa024c14b073e 0xf82009c2430026) (w 0x272c37a4053856e 0x14c01a878e833f 0x2a7a01ac5fb0b4a 0x674140858d068a)) (q (w 0x2743a986630cc2 0xae42a5850b07b6 0x9aa0e4c71d0dae 0xee43d387cd0302) (w 0x384436841905d6 0x14040bb86290dea 0x241c462828509fe 0x15b416888e104ea))))) (q (q (q (q (w 0x178c32b86370c9e 0x19bc1ed85e909ae 0x7562a586d50db2 0x15ac1098629033d) (w 0x1c4c28681770072 0x67a0f5c1cb0572 0xe41f7821309c2 0x1b1c0f585c30e7e)) (q (w 0x6742c985a70cae 0x1d4c140827d04ea 0x16340e58663068a 0x152c15c83db0cc2) (w 0xa1c350809d0e3a 0x1c740ea82b90ea6 0xbda01cc0130392 0x67e25284a3062a))) (q (q (w 0x1d9a0e4ca6504e1 0xe42bf41cb84ea 0x94005859c83ab 0x72c3a941eb811e) (w 0x7d450b808e8397 0x6341944243813a 0x90c176863b121e 0x96615c81ca8487)) (q (w 0xca2135c64b1535 0x3e407e890f004e 0x9e2d6863b02ce 0x38401381c905d9) (w 0x1d4c13a82870d36 0x72c15c810f0e0a 0x9aa013c6d70572 0x243a07cc3a1073a)))) (q (q (q (w 0xbb4519863b03f2 0x18ac03681eb01aa 0x42c2d6809d033a 0x1a6c47086fd020e) (w 0xf6c2f188ad050e 0x90c49d406d821e 0x1c14143869b00da 0x178c45685ad021e)) (q (w 0x1b5c15c81cb07b6 0xe400980270dea 0xe62318282804f 0x9e0ea802700b5) (w 0xd8441f80d50691 0x180c2d2867305ea 0x16e2fd86230c2a 0x1c12036c127004d))) (q (q (w 0xb8a07ec717107e 0x1d0441f86d10572 0x1c8c07e84290842 0x544378813b1276) (w 0x18541ed866102be 0x26a083c0bb0bf6 0x19cc0e883ef027e 0xbd4404883f06c2)) (q (w 0x1bc438b87050dda 0x17ec31186150b4a 0x280c500409b8176 0x7260a885650d6a) (w 0x746009802700da 0x10a40eac4210475 0x1c042a5866f13b2 0x1bc40e8805b07be)))))) (q (q (q (q (q (w 0xf6c33086570c8e 0x1b4083809b0176 0x85a0f5c013004e 0x119c26b82d1110a) (w 0x2024374854b0f9a 0x1b8437284050782 0x41c04d81eb0d9a 0x195c2f1806d0de2)) (q (w 0x2ec2f4864f07b6 0x113a083c013004e 0xeb20f5c15702b6 0x16343378a9109fe) (w 0x1c0426b82b90a96 0x7ac087821787be 0x56c37887411516 0x195c323806d02be))) (q (q (w 0x2ec00983db0cc2 0x7ae083835b004e 0x8ee35d839f0d4d 0x2ec37888891011) (w 0x90c10b86d08487 0xd6c0f5823b0392 0x191c32b8661020e 0x4c05d86f107b6)) (q (w 0x1b4013815f02b6 0x235c2148390820f 0x8cc09f806700ca 0x72605d86f1089a) (w 0x26142ff84291115 0x11a423381c90882 0x188c2d2861506c2 0x2ec37882f50bf6)))) (q (q (q (w 0xe4400787a68393 0x102421484070292 0x1c0c2c380f0801f 0x10a426f40f18e7e) (w 0x4c20a4c0bb0de2 0x14f2098c2810aa6 0x9c036845102b6 0x8cc222841283d7)) (q (w 0x113c49d421785ea 0x4ec09e810f042e 0x1b40ab815b0de2 0x2ec2fd861503a2) (w 0xc5c24b413d804e 0x235c195813f01aa 0x17a431b85fb0c06 0x85e05d86f10786))) (q (q (w 0x9c03683c901e9 0xcac00782168467 0x191c05d86f11126 0x18dc26b85a507b6) (w 0x188c22585a90bd2 0x280c097400f8bf6 0x1694228800f08fe 0x7440f5813d0bf6)) (q (w 0x9c05d810700da 0x4c416c400f8466 0x3c436684290572 0x3c23484670392) (w 0x195c32385e30de2 0x8cc09e83db0cc2 0x9c05d81d103d6 0x28140c68322801f))))) (q (q (q (q (w 0x87a0c6c0bb0de2 0x4c417884290bee 0x2214150841d034e 0x16a41e1845f0572) (w 0xf6c33086570bc6 0x2a42098c5930b4e 0x10a41a385130b0e 0x4c4234846701e2)) (q (w 0x57c0ab815b0de2 0x2ec1ed86570c8e 0x3c0c684d706b6 0x11440f5813d0792) (w 0x16940e8806d020e 0x3c2007c0270bf6 0x224c20e847307de 0xf6c32b86470292))) (q (q (w 0x3c22140f189ae 0x1b4013845102ae 0x5240ea866e801f 0x195c32386d91512) (w 0x2ec37883db0cc2 0x41c07880f4820f 0x11e4257843f02be 0x9c0368151153a)) (q (w 0x7ac2a58013001e 0x108442a401383a2 0x19bc16882810852 0x1b3444284d713b2) (w 0x152c0e880130dd2 0xf6c32b85e30de2 0x2a7423c84af0176 0x7ac007802700da)))) (q (q (q (w 0x11e4024800f0afe 0x3c013806d153a 0x4e4cd83a8801f 0x93418c4027801e) (w 0x12429c88488093 0x161401384e71052 0x17c3744027801e 0xb7a024c477121e)) (q (w 0x86c150406d83fa 0x164c1c285a70d9a 0x1264d184770092 0x1b6436482b90db5) (w 0x1d1c36840f1921e 0x106430e844881eb 0x1bd425280c70c56 0x43c34e8463091e))) (q (q (w 0x7e40698916820f 0x1554272875303fa 0xae408386c30db6 0x41c370413181ea) (w 0x12407880f50262 0x3c64c786cc8093 0x2002083c3110c41 0x3c41af86e91306)) (q (w 0x9e4036413188ee 0xbe033802e80db 0x9c37f81310e8d 0xee43fa40278e12) (w 0x176437a835d1032 0x17ec30a8747107e 0xf9c00587f68263 0x106c25481cd0612)))))))) (q (q (q (q (q (q (q (w 0x3540e9413d9032 0x31c0a0813d0dea 0xb2c45581090262 0x1d1c2d286230702) (w 0x1b5436684630bf6 0x4f614582228263 0x43c15c84631099 0x149a0a4c00f0262)) (q (w 0x19f444684fd12e6 0xdec1be8381047e 0x1d1c245815d0cc2 0x158c366846307b6) (w 0x576199817e82af 0x69e446818d9336 0x12940e4c0c70735 0xdac0d3837b091e))) (q (q (w 0xae434e84630dea 0x9c0a48157021e 0xdec0d34149801e 0x1a0c1d581a682af) (w 0x22bc21b85e2834f 0x4040ee85ac839b 0x178c13f874e83a3 0x16d41778431067e)) (q (w 0x14cc3d582a3041e 0x7ec06081d1028a 0x18c0b981cd03ee 0x1a6c0ab81a700f2) (w 0x3c44686d105ba 0x1bf403f836b07e2 0x52401385850dc2 0x17e424f800c80f3)))) (q (q (q (w 0x108c20f846110ba 0x178c31586610c06 0xbd41ed85fb012e 0x161403c86f505ae) (w 0x52436886fd0dc2 0x1d1a006c00f004e 0x724247407981e2 0xe204bc3850ae2)) (q (w 0x25c38c40c1821e 0x1e408782b908c6 0x1a7437a40798dce 0x1bfc0068078812f) (w 0xbb412c86d2801b 0x324293400d801a 0x4c609886d080f3 0x3a078c0f101e9))) (q (q (w 0xe437a40f58262 0x17ec2d2810f069a 0x9c02486ff01ea 0x30436b4027801a) (w 0x5fa024c6d7012e 0x14b40208a330386 0x9d40d2827904ee 0xae417c88ad0d36)) (q (w 0x169401783db0bc6 0x1b4436186e10bf6 0x30407840418092 0x10407880970082) (w 0x3400780270dfe 0x28b414e88ac804f 0x1d0c4a485e300ca 0xbb436283db0b26))))) (q (q (q (q (w 0x9c36986e30df6 0x274420c400d801a 0x9d43be40279052 0x178c51f86d68083) (w 0x82c046404987b6 0x1c5401686890756 0x11c427805d0012 0x1e642cf82dd0612)) (q (w 0x3402488ab10a6 0x237c04c402d801e 0xaec2ec814501aa 0x17ec2d283db0c56) (w 0x4640a081ca811b 0x154401d40978572 0x1bd404b808c8077 0x2902016c6d7005a))) (q (q (w 0xe14044408d851e 0x180c2ec80c70e32 0x28640e540898bf6 0x19842f182b91356) (w 0x1744504409987b6 0x1a8413f8435013a 0x178c38c872f038e 0x224033809907b6)) (q (w 0x3401686d70f32 0x28e42ec4089801e 0x1c4c04b85fb0c06 0x35446f803a812f) (w 0x169415d85d9028a 0x118401d40998bf6 0x26403380650b3a 0xf6c31582f51146)))) (q (q (q (w 0x1bd404b85fb0c2a 0x12401686d70112 0x15fc006402d8dce 0xb6384802d001b) (w 0xb436b80f30d8d 0x196105812c805b 0x11da016c02d0019 0x92044c73d10f2)) (q (w 0xd3c09c40258b3a 0x2662ab8576812f 0x1a2060c20d0dd9 0x16ac5048571117a) (w 0xc82000c0010b3a 0x1c453740698866 0x20fc36640f1874a 0x22207ac6d50da2))) (q (q (w 0x2261b185e5084a 0xe9a08cc7470d85 0xe843a584ab09e2 0x4e605d86f08263) (w 0x12c425688b30369 0x1fbc1fc88be8293 0x32c09a41578832 0x22942bd40cb84f6)) (q (w 0x82c07840998132 0x5b41b3829681e3 0x22ac42982e8834f 0xecc3af867c8387) (w 0x1b34455852106f6 0x17f408385f8838f 0x3ce07986d6820f 0x288c34441c9824e)))))) (q (q (q (q (q (w 0x56e0a5845102b6 0x12b2079c0f30392 0x178c01f41cd8a76 0x20d201fc6d707b6) (w 0x66c2ab847b07a6 0x60c17984c08337 0x85442a850d0e22 0x7e41f9846d0372)) (q (w 0x18dc2c985a71002 0x9dc15c809d0bd2 0xf6c2f188ad04f2 0x7462bf890e8373) (w 0x22b40d2810b0372 0x158c36b80f30572 0x42e1ed85e3001e 0x18d40cd81070dcd))) (q (q (w 0x2a1435b86a10d12 0x11b4231846f0a1e 0x23541f985d108e2 0x180c04e85631002) (w 0x692083c2b90bf6 0xae43a980f303a2 0x1d4c13b81070dae 0x3cc007810b0572)) (q (w 0x49c38486d705f2 0x59c54b84ac820f 0x41c36b80290d6e 0xf6c33085e3007e) (w 0xfc17c86a0807f 0x56c083403f8dae 0x6bc412403f807e 0x6dc46741078c6a)))) (q (q (q (w 0x95c04e864d03ea 0xfc00786d70436 0x42a0adc1270217 0xc320cdc15b06ca) (w 0xf641508a230c62 0x164c2d3815b007e 0x66c10d810b0296 0x266c03c801a8217)) (q (w 0x149c27e885a8037 0xf6c3308099072e 0x42c01f800d04ea 0x22b415c809d03ea) (w 0x3c36b83db0bc6 0x266085857e801b 0x43c04c83d50d61 0xae417c88ad034a))) (q (q (w 0xf6c2f1803f0052 0x22ea006c00d0dae 0x32014c7d30ee2 0xf240064099824e) (w 0x1daa006c03f0132 0x29441a1406580ca 0x19f427e858b0846 0x4b43bc85490dea)) (q (w 0x20940fa88290632 0x3401f81070ea6 0xf6c33085e3001e 0x3400786d30082) (w 0x1041ac81c9007e 0x194006803f001e 0x3c01f800d0392 0x20ec10c80128083))))) (q (q (q (q (w 0xfc006800f01e6 0xca4380400d8082 0x4e02e80711292 0x200201fc00d0d8d) (w 0x8c2020c719150a 0x9d40f781c102fa 0x178c04e88ad03ea 0x1b5c2c2801f07b6)) (q (w 0x272032c00f007e 0x1c438c80998ad2 0x2552032c6d700ca 0x104384409d8a0e) (w 0x106032857f0dae 0x2f4042808701fd 0x25041e583990522 0x7c40de86f70f52))) (q (q (w 0x23412e879f0f9e 0x2160c984bb122a 0x103c077827506b1 0x8ac042807100e6) (w 0x21e0078041007e 0x8940bf85431045 0x6f43d4829113ca 0x2f612e879f0f9e)) (q (w 0xfc0c9857f07fe 0x3ce00780870082 0x9d406381350b25 0x115c11689e50f22) (w 0xfc0c9808701e6 0xd2020c1270082 0x1d4c0e281fd046e 0xadc02986690c5e)))) (q (q (q (w 0x29b441240358206 0x3ce0fa8781010f 0x3fe3ad877b117d 0x48a04cc0990dad) (w 0x234c09282e90dee 0xfc40e780190012 0x3c01f80650a4a 0x26ec3e240198082)) (q (w 0x27402680f2820f 0x149400c8597020e 0x194007857f111a 0xfc40044019807e) (w 0x27d2026c0730a4a 0x1d842ec8671073e 0x17402680130b26 0xfc032857f0032))) (q (q (w 0x4e020814f0082 0x660a387690ddd 0xa44473816d0961 0x1c4039836d01de) (w 0x149425d80850fe6 0x1040078015007e 0x64c05e40158026 0x7fc15e86ea809b)) (q (w 0x1c040048683045a 0x1c403981550572 0x15fc36b804d00ba 0x4c00780df002a) (w 0x102009c03f0a4a 0xba2009c013029e 0xba200ac8ab1186 0x3ea020c8ab0ef6))))))) (q (q (q (q (q (q (w 0x15ec2b081b30166 0xa4440a812b01b2 0x1b4c5518634809b 0x1acc08181ca80cb) (w 0x19405b8981084e 0xdec1d2804d02e6 0xc2c22a845906ee 0xe7445d80410b2e)) (q (w 0x3c2c2801f0012 0x19601f85250026 0x161403283971089 0x149400440658026) (w 0x21601f8585003e 0xb9408a847d016d 0x2de4fa85d88167 0x1694066878f0d21))) (q (q (w 0x2cc05b85fb0bb2 0x13402081730dea 0x5fa00fc01f1176 0xe5c0148333027a) (w 0x1c4042801f05ce 0x234292806500ba 0xfc009800f0b0a 0x4c00785850262)) (q (w 0x5fc102809c803f 0xf2014c0130e2a 0x1f4c0c6403d87ae 0x24446822d007a) (w 0x3c115888d0052 0x7e01f8013003e 0x4c00784bb1249 0xa601f801f0326)))) (q (q (q (w 0x1e740d5836d031d 0x3c27380bf13ce 0x7c0c9802914fa 0x4e11c8013007e) (w 0xe641bb80551205 0xa63288374803f 0xf61d088ab0e95 0x1372016c0130059)) (q (w 0x1c8a020c6e10182 0x10417a80fd155e 0xf343f640418822 0x1b9a026c4190f1a) (w 0xd435b40558026 0x1d5c344403582d2 0x1b5c02a803500cb 0x13406385930ec2))) (q (q (w 0x3c016803f011a 0x1e34319866c809b 0xfc2cf808d0832 0x2160268013001e) (w 0x1ddc29f89910fd9 0x4c016872b02d2 0x1d8404280c701c6 0x134007803f0b26)) (q (w 0x18944c089aa809b 0x10ac05081290b2a 0x17fc0d0803300ce 0x1a542df85d911ae) (w 0x19f445183af13ea 0x4c366803105ea 0x17b430587830dea 0x18541ed86610b26))))) (q (q (q (q (w 0x19fa018c43f0bf6 0xa7c3444085951e 0x1bd40188035010a 0x4c026860b0f06) (w 0xebc3794031805a 0xc4c074403582d2 0x18c1c4892f1296 0x1b9401a868703fe)) (q (w 0x158c01680310daa 0x1d8430587830f7e 0x4c007804d0b26 0x28dc51a82708063) (w 0x3d406389f50522 0x4c2fd86150dea 0x27b44c081ca810b 0x2760168169011b))) (q (q (w 0x962050c031007e 0x2140508329021e 0xc4007804d007e 0xfc04e857f0e32) (w 0xc638c80990dae 0xc4024c049007d 0x12c41a884ac8063 0x3740c88270809b)) (q (w 0x2660938030810b 0x205452183fd1455 0x52c04c8a23029a 0x340188353001e) (w 0x27843e382e88133 0x2a9425882911316 0x3c0a580130ed6 0x264006803106a6)))) (q (q (q (w 0x23c532806e8063 0x8dc41c820080df 0x18bc3b081c5033a 0x164c02987530cd2) (w 0x2a02029c103056e 0x14c354407f80fe 0x4c00686bd0d7e 0x9c2006c0310a16)) (q (w 0x14e0c089b1032e 0x4c36689af0da9 0x24c44d787b88133 0x18e402980990ece) (w 0x1bd4009860b0cd2 0x254416e84d51302 0xc431d800d0522 0x22a2006c00f005a))) (q (q (w 0x12ac290849909e2 0x19b2029c0310026 0x167c33e8475018e 0xeec3af83cd0ef6) (w 0x14c1bd82190726 0x1d84018801302d2 0x14e30587830b26 0x3c0188013038d)) (q (w 0x208450d4099805a 0x18c40b681c30416 0x23400780310026 0x1e0c2c987610132) (w 0x3402a80530c16 0x3e007802d007e 0x4c007857f00fd 0x2da007c02d0062)))))) (q (q (q (q (q (w 0x33435040538a8a 0x164c3b086890eae 0x268424a407f8dea 0xd41d9852905ea) (w 0x182c31c807f0416 0x1bd42c9876100aa 0x4c0cc40358062 0x5bc23a407f8dea)) (q (w 0x82c0228a1a811b 0x174031808d11d6 0x15401a807f0032 0x1d842fd86150026) (w 0xd601886f50b26 0x116009893b025d 0x27d402981690e55 0x5a42d64053801a))) (q (q (w 0xae403181cb011a 0x15fc02280530032 0x164c3b0803f006a 0x1bd4016800d0026) (w 0x49a006c049001e 0x3e1ec814b0c82 0x274a006c031001a 0x1c743738689070e)) (q (w 0x1a6c41f869e8027 0x1f2c49140198d2e 0x195c363871d138a 0x160c006402d87b6) (w 0x22f42c485168063 0x18ac2b486890cd2 0x3201ac3db0c8e 0x89c006403f8442)))) (q (q (q (w 0x126162800c808b 0x32029c2ab0019 0x4740064055823e 0x23608d800c80ff) (w 0x3204cc1170019 0x44c006409d855a 0x2ce157800c8143 0x3205bc5810019)) (q (w 0x6ec00640bd854e 0x3060df800c817f 0x32066c2a90019 0xa9400640dd8452) (w 0x3be163800c81d3 0x32079c7b10019 0x256400640f592b6 0x40e45b800c81fb))) (q (q (w 0x32085c9670019 0x273c006410f92ba 0x4564f9800c8227 0x3208bca5f0019) (w 0x29c4006411b8f12 0x47e45c800c823b 0x32091c7e90019 0x292400641298346)) (q (w 0x1ee03d800c825b 0x32097c1ad0019 0x254c00641318b76 0x56e3d7800c82ab) (w 0x320b7c9ef0019 0x2854006418d872a 0x66e52e800c8333 0x3202cc0590019))))) (q (q (q (q (w 0x5e4006419d926e 0x686556800c82f3 0x3204ac0950019 0x24d400640b98172) (w 0x68e3eb817e801b 0x1ea067c0cf0d8d 0x1ea0d2c28f030e 0x8c52641ad946a)) (q (w 0x25f40f8402380ea 0x268c08c40758936 0x6be1e086fe8233 0x16fc311880f14e5) (w 0x1c020d9c6f50bf6 0x7d42ff83c1063e 0x1f14005802305d6 0x1740198423020e))) (q (q (w 0xf6c06b88cb0022 0x121a005c5930ec2 0x25b42ce833d0aa2 0x29cc06880d50d92) (w 0x50c2f98145006e 0x164c3b086f50366 0x15c2008c3db0c56 0x1d841c2872f05f6)) (q (w 0x180c1ed862b0b26 0xcb43fa40238bf6 0x1d1c1c584190772 0xd6c2ec80c701a6) (w 0x98201bc10d0212 0xc9c0c187f50986 0xdec1c683750002 0x5043e282eb0e8e)))) (q (q (q (w 0x175c0c6803700ba 0x18e41ed862b0b26 0x1bfc08681090c16 0xe438c87110d8e) (w 0x2c36340018dfe 0xd6c00086f50022 0x605b8031031a 0x1bfc3a384c90dcd)) (q (w 0x57c01880010017 0x135449140018e12 0x9f433c81f50a46 0x1c740bc83db0cae) (w 0x4605b86c70002 0xcec1e083bf05c1 0xde19383390fea 0x33c069810d0f91))) (q (q (w 0xdd402e85d9028a 0x197c1608279006e 0x6c0fa8669104a 0x1d1c11e837b062a) (w 0x158c0c6848b08c6 0x19842c987610bda 0x4401886ff07b6 0x1c2405b86c70002)) (q (w 0x4600080f10ed6 0x153c16085030cc9 0x165432185f91356 0x17c08488e30b3a) (w 0xbc23187470702 0x142c37380a90f0e 0x18ac2c987610bda 0x1bfc05b83db0cc2))))))))) (q (q (q (q (q (q (q (q (w 0x401887090d8e 0x20fc05b40018022 0x22c2fd80d70c2a 0x4e41a9853502c6) (w 0x601880110002 0x4384822b002d 0x5e093800a8023 0x44a009c0130de9)) (q (w 0xc42580750412 0x1bc00980038332 0x1c74037876b011e 0x440008031002e) (w 0x207c33440118e12 0x13042fc80ed09b2 0x1ec3fa8181077e 0xddc145832705d6))) (q (q (w 0xe2c1c6817f06ea 0x8f4038811706f6 0x1c44542803507da 0x19842c985ed034a) (w 0xf6c30586ff0c72 0x1e0443f40138e32 0x44c06080ad0166 0x1c408b817f020e)) (q (w 0x45a00bc22b034a 0x5c3b5403580e2 0x3240f740378176 0xe6105807110e6) (w 0x12fc1df852f033d 0x135419382eb088e 0x142c014837506ee 0x188c1ed86610c56)))) (q (q (q (w 0xdec30586390bf6 0x1dec0ae402987da 0x264a02fc1a5027a 0x684063805f146e) (w 0x17403985d90012 0xfb41aa837b0052 0xe5c48e40298456 0x23b40bf828b002a)) (q (w 0xfea00ac073034a 0x1be0d280bf03d2 0x1c4437f8a850051 0x400880370026) (w 0x672009c7090062 0x2a014c0bf012a 0x22005c0130062 0x82c1bd815b00be))) (q (q (w 0x11c542868907da 0xea01bc0030dce 0x1bd441f8361061e 0x1b9c3c380a90e22) (w 0x185431180370dfe 0xf6c2fd87610c56 0x44018800b0b26 0x49c38480130002)) (q (w 0x11944044001816e 0x51c1e285ae8017 0xdd2008c5fb0b4a 0xf4409288d30fd6) (w 0xde02e83c48027 0xee37a86990821 0xe8407c81e500f1 0x1aa2023c001005a))))) (q (q (q (q (w 0x265c4d6405f885a 0xa6c2af40798a46 0x9d4158804504aa 0x19a40bf89f90162) (w 0x7d4104848305be 0xf6c2f180c1017e 0xecc5438a1a8117 0x26b403c84f512be)) (q (w 0x1f52047c0010a46 0x674016808f03ea 0x11c1ed85e3017e 0x1d60608074808f) (w 0x16940a3801100bd 0x178452240118bf6 0x178c24182df0c76 0x35c363405f87b6))) (q (q (w 0x740a3841b0dea 0x7d403c896900ba 0x1694023802d00be 0x7600080bf0bf6) (w 0x11e27c83a70fbd 0x1e140fa86790d8d 0x7600e871d005a 0x169437a88cb0d8d)) (q (w 0x7405b405f8bf6 0x1e60558264803b 0x23e0c68a5b11e1 0xd3204ac53f0831) (w 0xd32055c6f50202 0x33e37a85fb0b4a 0xb2068c7db0825 0x7600e80010792)))) (q (q (q (w 0x2da016c08d1539 0x174068401d803a 0x1b1c1e0805f01ae 0x6342fd86150dfe) (w 0x20cc0b6408d8dea 0x12ac0ce80db0746 0x10044f482e707f2 0x1fbc45f81b50aba)) (q (w 0x2f4046875b0292 0xc40c680bf019a 0x55a046c001003a 0x17c2ec875b018e) (w 0x74046808f00ba 0xfe43f7408d8062 0x34644a83bb098a 0xb94454831b10c9))) (q (q (w 0x34606885210956 0x1bfc373883f0e21 0x185436380d701a7 0x23406886f50bf6) (w 0x2360188001003a 0x1e425582d3011d 0x1d6c3f781b5013a 0x1e62fd85a50156)) (q (w 0x40403c80d1019d 0xc400e8001011a 0x2c400980da80f3 0x7940bf819d019a) (w 0x2cc12480fa811b 0xf8c053817f0146 0x1740cb841907ee 0x236000808d011e)))))) (q (q (q (q (q (w 0x23422981210831 0x69c473802b0036 0x1d6c25584b10b82 0x3c40c681790062) (w 0x7400083a11336 0x27fc19c408d80f2 0x22ac3ef82cd1036 0x634047c0310742)) (q (w 0x23403c8001003a 0x1d4403a874c811b 0xfe42b987f10a3e 0x148440c8a7f0766) (w 0x15f400c40759156 0x78c0bf80cb0aba 0xa5a051c2090a3e 0x82428f817f14c6))) (q (q (w 0x27da053c1790f0a 0x298c0c0801904f6 0x28c2e5817f03e2 0x5e40008219014e) (w 0x164c2eb85fb0c2a 0x82c03284888033 0x22ac00c801b11ce 0x19ac36385fb0b4a)) (q (w 0x33c0a0805d0bde 0x1e403a86f500be 0x234000801d0062 0x52c0a44019816e) (w 0x7400c83c90037 0x202200cc0b70002 0x684136401d91d2 0x7d40bf80f3030e)))) (q (q (q (w 0x3bc3a9866904ea 0x19611582b10092 0xa6400980b5015d 0x38c3ad818703d2) (w 0xe7c05b85cd023a 0x8ac0ce80c10002 0x31c08140758032 0x41c02e81e9028e)) (q (w 0x304066819d00ea 0x8ac2fd85a50062 0xa1c35040758032 0x68407981f505be) (w 0xe7c03a871d0166 0x17b4115800100ca 0x5fa032c0190b26 0x4c0c380af0496))) (q (q (w 0x267406385cd023a 0x41402e85bf020e 0x3340ce86ff078a 0x8ac00080bf0182) (w 0x6403286b70062 0xa1c4e586a08027 0x2cc158875304ea 0x9bc04181ee80eb)) (q (w 0x1d4c334827503ea 0x17ec2d280b30562 0x7d43d1866880f3 0x1e40d080f30107) (w 0x6411580650026 0x1bc07f81068027 0x2dc11580c1033a 0xdb40d540658032))))) (q (q (q (q (w 0x157420c841704ce 0x22fc13284ab0af6 0x1d6c3f781b509ee 0x2360d280b701fe) (w 0xa2c4b081cd0189 0x28dc091816d0012 0x41c02e8147018e 0x2dc2fd85a50456)) (q (w 0x5c03280b3025a 0x6940188001011a 0x3ca051c0190026 0x69405980a30512) (w 0x4046801700ca 0x5e00c80130062 0x3743e882631469 0x2dc0098065002e))) (q (q (w 0x40a780310032 0x17340f480f88027 0x8ac06081a10002 0x79429440178032) (w 0x30400b81071256 0xe8439880190456 0x224402340178002 0xe8400c8031002e)) (q (w 0x4f408340178002 0x3040ce806f02fe 0x640d2822b017e 0x239c0d089b8808f) (w 0x8ac3ad80150962 0xf402380390742 0x5600c80b70002 0xe605b808f0001)))) (q (q (q (w 0xe4039839d0be9 0x4c1d08017002a 0x1a22009c0190002 0x1fe40ac86b702d2) (w 0x4072812304ea 0x164c2f680bb0e32 0x24434340158032 0x5a43d140178d1e)) (q (w 0x9d43a98159002e 0x47c08e80e30302 0x182c31c8015033a 0x2ec06087190002) (w 0x16c25a40158032 0x1244226809b0706 0xf0409f813b01aa 0x188c30a813901a6))) (q (q (w 0x5e37f86e70bf6 0x124201cc9470d01 0x1bd201ec0630712 0x9d409180c70082) (w 0x185405b87530083 0x278a023c0190bf6 0xafc160817711c6 0x11e2fd85a5008e)) (q (w 0x1bfc09c8361002d 0x188c30a85a50dce 0x31c09a40178bf6 0x196136827304ea) (w 0xdfc28784671161 0x174402380670922 0x2dc1ed866103fa 0x11c02082de808f))))))) (q (q (q (q (q (q (w 0x164c2f686150256 0x8d400c80b70bf6 0x11e0c880088083 0x1940c3817f0082) (w 0x1b9c37f80c1017e 0x5405b80170b26 0x6400987190062 0x62401c40178002)) (q (w 0x5c10981130342 0x1b9c2f4864f007a 0x2fc0608015016e 0xc400c87190026) (w 0x214070866c802b 0x5e13a82870d42 0x7b40c882690cd9 0x37400b882503ea))) (q (q (w 0x2dc38e80bb00ea 0x7bc01b86b6802f 0x19a40c381f5025a 0x9b201bc2b100ca) (w 0x3bc0bf8187021e 0xdc0a886b70092 0x44a01bc5930166 0x682020c2070406)) (q (w 0x1040ad81ed0322 0x1b9c01e80390083 0x5c37f80370426 0x5405b85e90c9e) (w 0x6438c80130062 0x185406986f4802b 0x9bc2fd80c70062 0x44c05b828b027a)))) (q (q (q (w 0x69405f802902fe 0x94441640178032 0x1d4c03282750aee 0x201bc2b10b26) (w 0xdc059401b8036 0x98c1924037816e 0x6c01b81ad04ea 0x6400a8017016e)) (q (w 0x78c4d640158026 0x164a00bc0bf030e 0x16c37a403780ca 0x1c7437387110dfe) (w 0x5c01b81a10006 0x2dc1e480c10062 0x4c00c8001002a 0x19a40fa880a8007))) (q (q (w 0x117446c40178562 0xdec32a82e5110e 0x13f402e86e70922 0x26dc02181ef0cda) (w 0x4c450f819104d2 0x5c059803f01ba 0xc38e88910062 0x5405b83c90026)) (q (w 0x862001c0190002 0x27c29382550aba 0xa2c03d826f03c6 0x5fc06480cd017a) (w 0x69400080bf0052 0xf2403c40138032 0xc00980190002 0x24b41744017802a))))) (q (q (q (q (w 0x240f085050a36 0x98c4a681ef0af6 0x287c08980e90322 0x5c01f80dd0262) (w 0x5400181a50026 0x227a001c0190002 0x274001401583ea 0x7d44e481ee802f)) (q (w 0xa62fd85a50cd2 0xde13981db01e9 0x23bc17587a713d5 0x1c64004804b0132) (w 0x60438e80190456 0x9bc00a81ee8073 0x16fc0a280c700ba 0x5c0018101002b))) (q (q (w 0x164c2f685fb0b4a 0x11c01b403d8032 0x54435b80a10132 0x17ec2d28003007a) (w 0x2ec01440378032 0x1f440d08039015a 0x5c00181010456 0xdc06e860b0c72)) (q (w 0x64414640298032 0x1bfc00e86f48073 0x68402a80990cda 0x4042df80c70072) (w 0xa400180dd002e 0x26a01cc019006e 0x4e401681af0f9a 0xdc10980290072)))) (q (q (q (w 0x40400085e90c9e 0x52014c0b70006 0x164c2f685fb0b4a 0xa41e480030202) (w 0x560008019002e 0xfc06e8a1f10a1 0x6400b8029002a 0x6c01e40158006)) (q (w 0xa00bc0b7002a 0x5fa00bc01700a6 0x17413788ed0516 0x16942df8145018e) (w 0x14c0d281010bf6 0x5400b83c90026 0x600c80010006 0x29543c983c1009d))) (q (q (w 0x17ec30a86f50762 0x292c0f484d28007 0x12ec0d4800305d6 0x1c12001c0010062) (w 0xb0c36387a10bd6 0xb2412f40138d6e 0xe7c34c88db0076 0x17b42eb80130d8e)) (q (w 0x17ec2c985a50c2a 0x12ec00081a90dea 0xc0a780030062 0x289c0ce4003816e) (w 0x1d4a009c4bb0002 0x5e08c80158f96 0x1742b6851502a9 0x4085818509aa)))))) (q (q (q (q (q (w 0x8d41a183008033 0xbac00c818b02fe 0x129c21788970eb2 0x12ec000806d00d2) (w 0x164c2f685fb0c06 0x9f401883db0cae 0xbc01240198cf2 0x6438086e90152)) (q (w 0xc42fd862d0b4a 0x1bb420587048033 0x1bd400b80190e42 0xc438480890232) (w 0xc2fd862d017e 0x1ada00bc0130126 0x19e42b481690ff2 0x1c742c985ed04fa))) (q (q (w 0x5e00b87190d8e 0x24f438e818110b1 0x5c05d813906a6 0x164c2eb8013000a) (w 0x2dc00180010976 0x5409684508007 0x45415888810d8e 0x1600080030166)) (q (w 0x6a437a80d71415 0x13ec0c086c70976 0x1410980011102 0x1b1a009c4bb0006) (w 0x164c2eb871d0ba6 0x12ec00084fb0302 0xb5436340158426 0x5600a8004802f)))) (q (q (q (w 0x8bc0f9820712bd 0x540bd818b11fa 0xc00280010026 0x7a45254003816e) (w 0x292a002c2ff122a 0x26ca009c1f1098e 0x148c293801303d2 0x29540b04015817e)) (q (w 0x31c07b86988033 0x5c43e080190c22 0xd2c08888870dea 0xc9c19c834f05ce) (w 0x42c175851f06ea 0x7d40f281e31496 0x13ac002802b002a 0x30401880c9017a))) (q (q (w 0x2fc267817f01e2 0xc25d8303033a 0x195c2cc40198002 0x67405f83db0116) (w 0x152c25d800109b6 0x1b1c38e800304fa 0x9f449c89228037 0x209c26a871d0d8e)) (q (w 0x406484eb0036 0x3c00c84bb0006 0x37c00040198006 0xac452786c68037) (w 0x9600c80b30e3a 0xa645a80fd0831 0x7d412d818103d9 0x9f42c986790bae))))) (q (q (q (q (w 0x9410986c70e3a 0x2dc001800f0032 0x1b12007c09d0007 0x35c15e86a90016) (w 0x1b1a005c6f50b7e 0x1ada00cc5930196 0x7bc0fa811b0d72 0x51437a805d09b6)) (q (w 0xc0808001069a 0x17ec2d284bb001e 0x1fc02a8008804b 0x46c35b846b061a) (w 0x17ec31181390202 0xc00084bb144e 0x284428402b804a 0xf241ec84810416))) (q (q (w 0x3c00180250056 0x2a844b54003816e 0x4540c989cd0362 0x1be2007c0010006) (w 0x183c32c84111246 0x7d416f85e30bce 0xc406483d9002a 0x24f406c82750266)) (q (w 0x244f285cd018e 0x13540b782eb0042 0x200c26687f30226 0x64c05f80c10976) (w 0x560008003001e 0xf6406382750bb9 0x7d4105879113ca 0x1e7c0f6813100ba)))) (q (q (q (w 0xc0078193002a 0xa5a001c0b70002 0x208c009857b052a 0x40018031017e) (w 0x15741ee400f8976 0x4e0228255015e 0x31c34c82950162 0x14007805d0bb2)) (q (w 0x208c0bf80bd0062 0xc05f80010976 0x4c1298576800b 0x12ec411817f0836) (w 0xc05e8031017e 0x400189570002 0x5940318982801f 0x59c38485df07da))) (q (q (w 0x17ec316805700b2 0x5d40fc8668802b 0x16742cd863f02ee 0x54535848900ce) (w 0x191c019825f04f2 0x16fc2ec86230bae 0x17ec2c983db0d8e 0x13b4174886501d6)) (q (w 0x8d42b184bd0996 0x1405e80310126 0x5fc2ae809f018e 0x2fc00084bb1046) (w 0x27c12a89570006 0x5fc05e8045001e 0x2fc00084bb1046 0x1b1a007c1810006)))))))) (q (q (q (q (q (w 0xa5a00ac5930f6a 0x5437a890b098e 0x6040078275052a 0x425d88230182) (w 0x1a5a007c003017e 0x180c08c80c30a2a 0x5a42fd87090b4a 0x94c03e80118022)) (q (w 0x12ec411817f0aee 0x40018031017e 0x27e4008401580ba 0x17401880c1002a) (w 0x5414a8010802b 0x24f4175805d00ee 0x1400784d303e2 0x12ec0ce80c10062))) (q (q (w 0x1605f80010006 0x157417480570fcd 0x114009825501d6 0x25c19c400f816a) (w 0x20405783750b72 0x3c14a87e701d6 0x2f40188045016a 0x1adc08286fe801f)) (q (w 0x12aa005c0310016 0x14641bd83751252 0x2c38c83db0c8e 0x1140608031001e) (w 0x2fc411817f033a 0x133426a887b03ea 0xc06f84bb03c6 0x2e000800503ca)))) (q (q (q (w 0x1c2432389890e31 0x1a82007c1f507b6 0x12c43f3801902d6 0xf6c323851906f6) (w 0x2c007871903ea 0x140f184cd09aa 0xc25d882302fe 0x17fa002c0bf0002)) (q (w 0xbac36380d7035e 0x136c26980310dea 0x2e25d8001032a 0x39c4fe855d11b9) (w 0xd5c3b580b50092 0xc0a788a70902 0x3e0a580450002 0x27400580610009))) (q (q (w 0x5fc4828648800b 0x1408a8881001a 0x9042bb400b8002 0x4b40598909001b) (w 0x100a008c1151102 0x9142014013849e 0x157424280130166 0x4c4a7876e8027)) (q (w 0x44108801f0aba 0x24079807303e6 0x37c1f2800b02fa 0x400181151102) (w 0x21a005c031000a 0x460f987c5098e 0x7bc009c05d00bd 0x7d40098010802b))))) (q (q (q (q (w 0x4001801b002a 0x2c0038031000a 0x46124865c8017 0x6042c985d7002d) (w 0x22d420c86f5127a 0x3bc05980fd0426 0x425d888102fe 0x29aa009c00b000a)) (q (w 0x51437f87ad0046 0x1b9c0bf864900ba 0x2ca00cc5fb0b4a 0x4c00c801b8052) (w 0x1400084bb1102 0x176200cc0310016 0x1ac02e853f13e2 0x7e16780090c92))) (q (q (w 0xb6c485827512ad 0x1c0bf81d703da 0x12ec44082b1003e 0xc2c985ed0002) (w 0xc400280190036 0x52003c0130016 0x1c0bf80b303ae 0x1400084bb1102)) (q (w 0x5610980168027 0x1bd449e81810026 0x12ec2c980070bae 0x32003c00b0002) (w 0x1c00880b3048e 0x7ba003c0050006 0x16940a2805d0106 0x1c080811b0bf6)))) (q (q (q (w 0x4544904007800a 0x68a005c19503e6 0x1daa006c03500e2 0x2ca006c00d029e) (w 0x6040968011802a 0x114409c85930bae 0x12ec440800d127a 0x1400580070176)) (q (w 0x74186400d8002 0x3408080310236 0x1400580070272 0x14405c400d8002) (w 0x289400483570ed6 0x260a5800f029e 0x60409c80490021 0x12ec05d8009127a))) (q (w 0x164c2eb84510002 0x140058007001a 0x25d42bb40098002 0x46c240814d0526) (w 0x52c00680090062 0xc002800b000e 0x2c0b70002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,230),(1,248),(2,1966262),(19,75264524642103917632733299),(24,219),(32,100617327820945),(38,75264487721589223304855667),(55,136901479981199),(61,136901547188390),(74,4868335443788469519644026452705395),(89,103366039781530),(91,114),(116,1548467),(126,6936795525814429106327),(148,136905372786857),(150,12684951709),(151,136901480046743),(155,465519862336850895076083253388),(166,10470228001),(169,123705595461665),(183,1049439330035351702),(199,1121528813870252205),(205,127005875159187),(210,16711606441),(213,101716906524814),(239,1121528813870096557),(243,252227969559511054),(270,1121528813870399659),(294,136905372786865),(427,15033630753),(605,1859699),(616,1040455771018838151),(657,132506721845420),(721,4169432579003828797472),(750,252227969559478286),(787,127558852821175),(1000,113810863341714),(1017,127008761233591),(1064,96768433021074),(1067,75264524642109967228846280),(1085,127008761258150),(1113,136903225057395),(1142,132502762373262),(1167,1080987069696835665),(1294,132503232192680),(1338,75264524642109966758838415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x9c07e80a510a1 0x23b44598a7510ae 0x5fc0c781df040a 0x2dc25d821d0252) (w 0x93429140078002 0x14273800702fa 0x5ca002c0010006 0x76409b8307012a)) (q (w 0x5bc02080e90fa2 0x1344148819b04e6 0x189c018887b0fe6 0x1bc05b81ed0976) (w 0x64c03d828b0356 0x1e00280010006 0x1c097812d0165 0xa2c0d5806f034a))) (q (q (w 0x4001819300f6 0x13448f4007800a 0x1043e8816d0b46 0x1774063819b04e6) (w 0x189c26a8007029a 0xa4413a80b70976 0x1bc0f681f500ba 0xc03d828b0356)) (q (w 0x1438c80010326 0x2602e81e6800f 0x9d4004815306ad 0x1bc0f681f50522) (w 0xa2c0d580070202 0x140c9800300f6 0x5340f340098002 0x9d400381010012)))) (q (w 0x7b40fa805d0522 0x1ec14581ab00de 0x400281930006 0x6ac03781ed143a) (w 0x64c0d2807b0516 0x8003000a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h32 h53 h55 h59 h61 h62 h79 h95 h96 h97 h108 h117 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u87 := (R (R (R Z4029 u23 23) u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1205 u23 23),(R u98 Z2163 98),Z3684⟩,⟨Z395,(R u32 Z1407 32),Z2370,Z3907⟩,⟨Z618,Z1790,(R u62 Z2768 62),Z4129⟩,⟨Z917,Z2016,(R u127 (R u125 Z3163 125) 127),Z917⟩⟩,⟨⟨(R u65 Z129 65),Z1262,Z2226,Z3738⟩,⟨(R u65 Z440 65),(R (R Z1470 u31 31) u61 61),Z2448,(R (R Z3935 u53 53) u117 117)⟩,⟨(R Z666 u79 79),(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),Z4163⟩,⟨(R u18 Z985 18),Z2045,Z3333,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1316 82),Z2281,Z3813⟩,⟨(R Z509 u66 66),(R u62 (R u32 Z1515 32) 62),(R (R Z2619 u55 55) u59 59),Z4039⟩,⟨(R u15 Z735 15),(R u34 Z1916 34),(R u125 Z2955 125),(R u15 Z735 15)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2076,Z3488,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1367 u31 31) u59 59),Z2331,Z3873⟩,⟨Z548,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2665,Z4104⟩,⟨(R u32 Z793 32),Z1971,(R (R Z3016 u114 114) u126 126),(R u32 Z793 32)⟩,⟨Z1126,(R Z2114 u97 97),Z3613,Z1126⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u87 Z1215 87),Z2174,Z3697⟩,⟨Z400,Z1423,(R Z2380 u126 126),(R (R Z3913 u53 53) u117 117)⟩,⟨(R u15 Z631 15),(R Z1795 u97 97),(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R Z4136 u53 53) u117 117)⟩,⟨(R u87 Z949 87),Z2021,(R u62 Z3197 62),(R u87 Z949 87)⟩⟩,⟨⟨(R Z188 u66 66),Z1273,Z2231,Z3756⟩,⟨(R u65 Z447 65),(R u125 Z1491 125),Z2476,Z3944⟩,⟨Z671,Z1854,(R (R Z2910 u119 119) u128 128),Z671⟩,⟨(R u82 Z1000 82),Z2052,Z3341,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1325 82),(R Z2299 u61 61),Z3829⟩,⟨(R u15 Z517 15),(R (R Z1548 u96 96) u126 126),Z2636,Z4046⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1932 98),Z2965,(R (R u15 Z750 15) u31 31)⟩,⟨(R u18 Z1087 18),(R Z2088 u33 33),Z3495,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z323 u23 23),Z1381,(R u62 Z2337 62),Z3880⟩,⟨(R Z560 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2679,Z4110⟩,⟨Z818,(R Z1984 u55 55),Z3091,Z818⟩,⟨(R u87 Z1167 87),(R u34 Z2119 34),Z3617,(R u87 Z1167 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1234 u96 96),(R Z2195 u59 59),Z3718⟩,⟨Z404,Z1430,(R u63 Z2394 63),Z3918⟩,⟨Z643,(R u34 Z1801 34),Z2878,(R (R Z4153 u53 53) u117 117)⟩,⟨(R u87 Z960 87),Z2033,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u87 Z960 87)⟩⟩,⟨⟨(R u1 Z199 1),(R Z1286 u81 81),Z2236,Z3773⟩,⟨Z488,Z1500,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3951⟩,⟨Z718,Z1880,Z2922,Z718⟩,⟨(R u82 Z1011 82),Z2056,Z3449,(R u82 Z1011 82)⟩⟩,⟨⟨Z275,(R u82 Z1332 82),(R u125 Z2308 125),Z3848⟩,⟨(R u15 Z525 15),(R u32 Z1617 32),(R (R Z2645 u119 119) u123 123),Z4055⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1942 98),(R u62 Z2977 62),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u82 Z1103 82),Z2094,Z3546,(R u82 Z1103 82)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z1392 u95 95) u123 123),(R u62 Z2345 62),Z3884⟩,⟨Z565,Z1754,Z2690,Z4115⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),(R (R Z827 u79 79) u96 96)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u34 Z2131 34),Z3632,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1247,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3726⟩,⟨(R u1 Z423 1),(R Z1446 u96 96),(R u63 (R u15 Z2401 15) 63),Z3929⟩,⟨Z653,(R u98 Z1826 98),(R (R Z2884 u55 55) u64 64),(R (R Z4158 u53 53) u117 117)⟩,⟨(R Z967 u81 81),Z2041,Z3321,(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1297 18),Z2243,Z3789⟩,⟨Z497,(R u62 (R u32 Z1504 32) 62),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3957⟩,⟨Z722,(R (R Z1903 u97 97) u117 117),(R u125 Z2943 125),Z722⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),Z2064,Z3463,(R (R (R Z1046 u17 17) u23 23) u53 53)⟩⟩,⟨⟨(R Z296 u66 66),Z1344,(R u125 Z2322 125),Z3860⟩,⟨Z541,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2654,Z4061⟩,⟨(R u15 Z784 15),(R u98 Z1950 98),Z2995,(R u15 Z784 15)⟩,⟨(R u82 Z1114 82),Z2103,Z3589,(R u82 Z1114 82)⟩⟩,⟨⟨Z353,(R u32 Z1399 32),Z2359,Z3896⟩,⟨(R Z614 u108 108),Z1777,(R Z2697 u114 114),Z4122⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R (R Z3121 u108 108) u123 123),(R u82 Z906 82)⟩,⟨(R u32 Z1197 32),(R u98 Z2151 98),Z3641,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u87 Z1211 87),(R Z2166 u108 108),Z3686⟩,⟨Z397,(R u32 Z1411 32),(R Z2376 u126 126),Z3908⟩,⟨(R u15 Z621 15),Z1791,(R (R Z2776 u50 50) u53 53),Z4130⟩,⟨Z937,Z2017,(R u127 (R u125 Z3166 125) 127),Z937⟩⟩,⟨⟨(R u65 Z130 65),Z1264,Z2228,Z3739⟩,⟨(R u65 Z441 65),(R (R Z1471 u31 31) u61 61),(R Z2458 u64 64),Z3936⟩,⟨(R Z667 u79 79),(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z4165⟩,⟨(R u82 Z997 82),Z2046,Z3335,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),Z2285,Z3816⟩,⟨(R Z510 u66 66),(R u62 (R u32 Z1516 32) 62),(R (R Z2620 u55 55) u59 59),Z4040⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1917 34),(R u125 Z2956 125),(R (R u15 Z747 15) u31 31)⟩,⟨Z1076,Z2077,Z3489,Z1076⟩⟩,⟨⟨(R u15 Z309 15),Z1369,(R u62 Z2332 62),Z3874⟩,⟨Z554,(R u98 Z1735 98),(R Z2670 u50 50),Z4105⟩,⟨(R u32 Z796 32),(R Z1979 u55 55),Z3071,(R u32 Z796 32)⟩,⟨(R u87 Z1156 87),(R Z2115 u97 97),Z3614,(R u87 Z1156 87)⟩⟩⟩,⟨⟨⟨Z88,(R u87 Z1218 87),Z2179,Z3703⟩,⟨Z401,Z1424,(R u63 Z2385 63),Z3914⟩,⟨(R u15 Z632 15),(R Z1796 u97 97),Z2859,Z4137⟩,⟨(R u87 Z950 87),Z2025,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u87 Z950 87)⟩⟩,⟨⟨(R Z190 u66 66),Z1274,Z2232,Z3758⟩,⟨(R u65 Z450 65),(R u125 Z1492 125),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3945⟩,⟨Z679,Z1867,(R Z2911 u128 128),Z679⟩,⟨(R u82 Z1007 82),Z2053,Z3385,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1328 82),(R Z2300 u61 61),Z3830⟩,⟨(R u15 Z518 15),(R (R Z1549 u96 96) u126 126),(R (R Z2641 u119 119) u123 123),Z4048⟩,⟨Z777,(R u98 Z1936 98),(R u62 Z2966 62),Z777⟩,⟨(R u18 Z1089 18),(R Z2089 u33 33),Z3496,(R u18 Z1089 18)⟩⟩,⟨⟨(R u87 Z329 87),(R Z1388 u95 95),(R u62 Z2339 62),Z3881⟩,⟨(R Z561 u79 79),Z1746,Z2680,Z4111⟩,⟨Z821,Z1985,(R (R Z3092 u59 59) u64 64),Z821⟩,⟨(R (R u87 Z1176 87) u95 95),(R u34 Z2122 34),Z3618,(R (R u87 Z1176 87) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R Z2196 u59 59),Z3719⟩,⟨Z406,Z1436,(R u63 Z2396 63),Z3923⟩,⟨Z650,(R u34 Z1802 34),(R (R Z2880 u55 55) u64 64),Z4154⟩,⟨(R u87 Z961 87),Z2034,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u87 Z961 87)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1287 u81 81),Z2240,Z3774⟩,⟨Z489,(R u32 Z1501 32),(R (R Z2487 u108 108) u128 128),Z3952⟩,⟨Z719,Z1882,Z2932,Z719⟩,⟨(R u82 Z1012 82),Z2057,Z3451,(R u82 Z1012 82)⟩⟩,⟨⟨Z276,(R u82 Z1334 82),Z2309,Z3849⟩,⟨(R u15 Z529 15),(R u32 Z1618 32),(R (R Z2646 u119 119) u123 123),Z4056⟩,⟨(R u15 Z781 15),(R u98 Z1943 98),(R u62 Z2978 62),(R u15 Z781 15)⟩,⟨(R u82 Z1107 82),Z2096,Z3553,(R u82 Z1107 82)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z1393 u95 95) u123 123),Z2351,Z3885⟩,⟨Z597,Z1756,Z2691,Z4118⟩,⟨(R (R Z828 u79 79) u96 96),(R Z2007 u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R Z828 u79 79) u96 96)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 Z2134 34),Z3633,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1248,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3732⟩,⟨(R u1 Z424 1),Z1453,(R u63 (R u15 Z2402 15) 63),Z3930⟩,⟨Z654,(R u98 Z1828 98),Z2897,(R (R Z4159 u53 53) u117 117)⟩,⟨(R u18 Z971 18),Z2042,Z3325,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1299 18),Z2245,Z3794⟩,⟨Z498,(R u62 Z1509 62),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3959⟩,⟨(R u15 Z725 15),Z1905,(R u125 Z2944 125),(R u15 Z725 15)⟩,⟨(R u87 Z1051 87),Z2065,Z3464,(R u87 Z1051 87)⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3861⟩,⟨Z542,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2655,Z4062⟩,⟨(R u32 (R u15 Z785 15) 32),Z1958,Z3001,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1115 82),Z2106,Z3591,(R u82 Z1115 82)⟩⟩,⟨⟨Z377,(R u32 Z1400 32),Z2362,Z3901⟩,⟨(R Z615 u108 108),Z1778,(R Z2699 u114 114),Z4124⟩,⟨(R u82 Z907 82),Z2011,(R (R (R Z3122 u108 108) u123 123) u128 128),(R u82 Z907 82)⟩,⟨(R u32 Z1199 32),(R u98 Z2152 98),Z3661,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u87 Z1212 87),Z2170,Z3688⟩,⟨Z398,(R u32 Z1412 32),(R Z2378 u126 126),Z3909⟩,⟨(R u15 Z622 15),Z1792,Z2795,Z4131⟩,⟨(R (R Z940 u17 17) u23 23),Z2019,(R (R u125 (R Z3175 u117 117) 125) u126 126),(R (R Z940 u17 17) u23 23)⟩⟩,⟨⟨Z184,Z1265,Z2229,Z3741⟩,⟨(R u65 Z443 65),(R u125 Z1480 125),(R Z2459 u64 64),Z3937⟩,⟨(R Z668 u79 79),(R Z1850 u108 108),(R Z2908 u119 119),(R Z668 u79 79)⟩,⟨(R u82 Z998 82),Z2047,Z3337,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1322 82),Z2294,Z3823⟩,⟨(R Z511 u66 66),Z1532,Z2624,Z4041⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1922 34),(R u125 Z2957 125),(R (R u15 Z748 15) u31 31)⟩,⟨(R u18 Z1077 18),Z2080,Z3491,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z315 15),Z1370,Z2333,Z3875⟩,⟨Z558,(R u98 Z1736 98),(R Z2671 u50 50),Z4108⟩,⟨Z814,(R Z1982 u55 55),Z3086,Z814⟩,⟨(R u87 Z1158 87),(R Z2116 u97 97),Z3615,(R u87 Z1158 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,(R Z2191 u59 59),Z3706⟩,⟨Z402,Z1428,(R u63 Z2390 63),Z3915⟩,⟨(R u15 Z633 15),Z1799,Z2872,Z4138⟩,⟨Z951,Z2028,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z951⟩⟩,⟨⟨(R Z191 u66 66),Z1277,Z2233,Z3762⟩,⟨(R u65 Z452 65),(R u125 Z1493 125),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3949⟩,⟨Z694,(R (R Z1875 u33 33) u53 53),Z2912,Z694⟩,⟨(R u82 Z1009 82),Z2054,Z3395,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),(R Z2302 u61 61),Z3835⟩,⟨(R u15 Z519 15),(R (R Z1550 u96 96) u126 126),(R (R Z2642 u119 119) u123 123),Z4053⟩,⟨(R u15 Z778 15),(R u98 Z1937 98),Z2969,(R u15 Z778 15)⟩,⟨(R u18 Z1094 18),Z2091,Z3498,(R u18 Z1094 18)⟩⟩,⟨⟨Z330,(R (R Z1389 u95 95) u123 123),(R u62 Z2341 62),Z3882⟩,⟨(R Z563 u79 79),Z1751,Z2681,Z4112⟩,⟨(R (R Z824 u79 79) u96 96),Z1991,(R (R Z3093 u59 59) u64 64),(R (R Z824 u79 79) u96 96)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u34 Z2125 34),Z3619,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1236,Z2211,Z3722⟩,⟨(R u1 Z417 1),Z1440,(R u63 (R u15 Z2398 15) 63),Z3924⟩,⟨Z651,(R u34 Z1810 34),(R (R Z2881 u55 55) u64 64),Z4155⟩,⟨(R u87 Z962 87),Z2039,Z3317,(R u87 Z962 87)⟩⟩,⟨⟨(R u1 Z206 1),Z1288,Z2241,Z3784⟩,⟨Z491,(R u32 Z1502 32),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3955⟩,⟨Z720,Z1893,(R (R Z2933 u59 59) u61 61),Z720⟩,⟨Z1021,Z2060,Z3460,Z1021⟩⟩,⟨⟨Z277,Z1337,(R u125 Z2310 125),Z3854⟩,⟨(R u15 Z530 15),(R u32 Z1620 32),Z2647,Z4059⟩,⟨(R u15 Z782 15),(R u98 Z1948 98),(R Z2989 u50 50),(R u15 Z782 15)⟩,⟨(R u82 Z1109 82),Z2097,Z3575,(R u82 Z1109 82)⟩⟩,⟨⟨(R u87 Z345 87),Z1394,Z2356,Z3886⟩,⟨Z608,Z1763,Z2692,(R (R Z4119 u53 53) u117 117)⟩,⟨(R u18 Z890 18),(R (R Z2008 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),(R u18 Z890 18)⟩,⟨Z1182,(R u34 Z2137 34),Z3635,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1254,(R (R Z2222 u111 111) u123 123),Z3733⟩,⟨(R u1 Z426 1),(R Z1468 u31 31),Z2435,Z3931⟩,⟨Z663,(R u98 Z1829 98),Z2898,(R (R Z4160 u53 53) u117 117)⟩,⟨(R u18 Z981 18),Z2043,Z3327,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1303 18),Z2247,Z3799⟩,⟨Z501,(R u62 Z1510 62),Z2594,Z4034⟩,⟨(R u15 Z726 15),(R u34 Z1906 34),Z2946,(R u15 Z726 15)⟩,⟨(R u87 Z1052 87),Z2067,Z3465,(R u87 Z1052 87)⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),Z2329,Z3866⟩,⟨Z546,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2656,Z4063⟩,⟨(R u15 Z786 15),Z1962,Z3007,(R u15 Z786 15)⟩,⟨(R u82 Z1119 82),(R Z2111 u97 97),Z3595,(R u82 Z1119 82)⟩⟩,⟨⟨Z384,(R u32 Z1401 32),Z2364,Z3902⟩,⟨(R Z616 u108 108),Z1780,Z2753,Z4127⟩,⟨(R u82 Z910 82),Z2013,(R (R Z3123 u108 108) u128 128),(R u82 Z910 82)⟩,⟨(R u32 Z1200 32),(R u98 Z2160 98),Z3670,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u87 Z1214 87),Z2172,Z3691⟩,⟨Z399,(R u32 Z1413 32),(R Z2379 u126 126),Z3912⟩,⟨(R u15 Z630 15),(R Z1794 u97 97),(R (R (R Z2801 u114 114) u117 117) u126 126),Z4135⟩,⟨(R u87 Z948 87),Z2020,(R u62 Z3194 62),(R u87 Z948 87)⟩⟩,⟨⟨Z185,Z1267,Z2230,Z3745⟩,⟨(R u65 Z446 65),(R u125 Z1482 125),(R Z2460 u64 64),Z3938⟩,⟨(R Z670 u79 79),Z1852,(R (R Z2909 u119 119) u128 128),(R Z670 u79 79)⟩,⟨(R u82 Z999 82),Z2051,Z3339,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),(R Z2297 u61 61),Z3826⟩,⟨Z512,Z1534,Z2630,(R (R Z4045 u53 53) u117 117)⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z1924 34),(R Z2962 u123 123),(R (R u15 Z749 15) u31 31)⟩,⟨(R u18 Z1083 18),Z2083,Z3493,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z318 15),Z1375,(R u62 Z2335 62),Z3879⟩,⟨(R Z559 u79 79),(R u98 Z1739 98),Z2678,(R (R Z4109 u53 53) u117 117)⟩,⟨Z816,(R Z1983 u55 55),Z3087,Z816⟩,⟨(R u87 Z1161 87),Z2117,Z3616,(R u87 Z1161 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,(R Z2193 u59 59),Z3716⟩,⟨Z403,Z1429,(R u63 (R u15 Z2392 15) 63),Z3916⟩,⟨(R u15 Z634 15),(R u34 Z1800 34),Z2875,Z4139⟩,⟨Z952,Z2031,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z952⟩⟩,⟨⟨Z194,(R Z1285 u81 81),Z2235,Z3763⟩,⟨Z455,(R Z1494 u95 95),(R (R Z2485 u111 111) u128 128),Z3950⟩,⟨Z695,(R (R Z1877 u33 33) u53 53),Z2920,Z695⟩,⟨(R u82 Z1010 82),Z2055,Z3445,(R u82 Z1010 82)⟩⟩,⟨⟨Z244,(R u82 Z1331 82),Z2307,Z3837⟩,⟨(R u15 Z524 15),(R (R Z1552 u96 96) u126 126),(R Z2643 u119 119),Z4054⟩,⟨(R u15 Z779 15),(R u98 Z1938 98),(R u62 Z2971 62),(R u15 Z779 15)⟩,⟨(R u18 Z1095 18),Z2093,Z3521,(R u18 Z1095 18)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z1390 u95 95) u123 123),(R u62 Z2343 62),Z3883⟩,⟨(R Z564 u79 79),Z1752,Z2682,Z4114⟩,⟨(R (R Z826 u79 79) u96 96),Z1997,(R (R Z3094 u59 59) u64 64),(R (R Z826 u79 79) u96 96)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u34 Z2128 34),Z3620,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1242,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3724⟩,⟨(R u1 Z421 1),(R Z1441 u96 96),(R u63 Z2399 63),Z3928⟩,⟨Z652,(R u34 Z1811 34),(R (R Z2883 u55 55) u64 64),Z4156⟩,⟨Z963,Z2040,Z3318,Z963⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1290 18),Z2242,Z3787⟩,⟨Z492,(R u32 Z1503 32),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R (R Z3956 u53 53) u117 117)⟩,⟨Z721,(R (R Z1901 u97 97) u117 117),(R (R Z2935 u59 59) u61 61),Z721⟩,⟨Z1023,Z2063,Z3462,Z1023⟩⟩,⟨⟨Z288,Z1341,(R u125 Z2319 125),Z3858⟩,⟨(R u15 Z531 15),(R u32 Z1623 32),Z2652,(R (R Z4060 u53 53) u117 117)⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1949 98),Z2994,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u82 Z1113 82),Z2100,Z3579,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z348 u79 79),(R u32 Z1395 32),Z2357,Z3895⟩,⟨(R Z613 u108 108),Z1764,(R Z2696 u114 114),Z4121⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2009 u111 111) u119 119),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1196 32),(R u98 Z2148 98),Z3639,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1259 u17 17),Z2224,Z3735⟩,⟨(R u65 Z434 65),(R (R Z1469 u31 31) u61 61),Z2446,Z3934⟩,⟨Z664,(R u98 Z1837 98),Z2904,Z4162⟩,⟨(R u18 Z983 18),Z2044,Z3328,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1306 18),Z2276,Z3800⟩,⟨Z504,(R u62 (R u32 Z1513 32) 62),(R (R Z2615 u55 55) u59 59),Z4038⟩,⟨(R u15 Z729 15),(R u34 Z1910 34),Z2948,(R u15 Z729 15)⟩,⟨(R u87 Z1063 87),Z2070,Z3467,(R u87 Z1063 87)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1366 u31 31) u59 59),Z2330,Z3868⟩,⟨Z547,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2664,Z4103⟩,⟨(R u32 (R u15 Z787 15) 32),Z1965,(R (R Z3012 u114 114) u126 126),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u82 Z1120 82),(R Z2112 u97 97),Z3596,(R u82 Z1120 82)⟩⟩,⟨⟨Z387,(R u32 Z1406 32),Z2368,Z3906⟩,⟨(R Z617 u108 108),Z1789,(R u62 Z2767 62),(R (R Z4128 u53 53) u117 117)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2014,(R u127 (R u125 Z3162 125) 127),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1202 32),(R u98 Z2161 98),Z3680,(R u32 Z1202 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
