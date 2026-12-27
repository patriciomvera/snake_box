import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2542921 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117660629778496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218125) (lf 1712273) (lf 3285391)) (node (lf 3154239495) (lf 16443220149) (lf 16711885013) (lf 3506497)) (node (lf 3959660571) (lf 35738222026805) (lf 1908965) (lf 3187075)) (node (lf 1482925) (lf 118210990497927) (lf 68727329415253) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (lf 4362477615) (lf 120410953375891) (lf 3490073)) (node (lf 1204243) (lf 101167352037526) (lf 120960977617050) (lf 3408215)) (node (lf 120409073868939) (lf 106115557187765) (lf 8121032745) (lf 85771570872336)) (node (lf 100066833784994) (lf 15638143177) (lf 9298262528114529304756) (lf 1876131))) (node (node (node (lf 109960827576454) (lf 835685) (lf 109960827576454) (lf 109960827576454)) (lf 32439284424723) (lf 16443449557) (lf 3211559)) (node (lf 15944596496403) (lf 66524816023577) (lf 139103053766813) (lf 3359079)) (node (lf 8117414157133615890572) (lf 1581121) (lf 7315742765) (lf 138548129792016)) (node (lf 15637815465) (lf 6241787981) (lf 1121530463204868280) (lf 14630469678))) (node (node (node (lf 13624369291) (lf 16912449642) (lf 13624369291) (lf 13624369291)) (lf 8929061901273753084066) (lf 118761685926086) (lf 3473719)) (node (lf 5838921751) (lf 33539064422427) (lf 14765719760) (lf 3359091)) (node (lf 319523) (lf 614467) (lf 1990771) (lf 16643981336)) (node (lf 94569476931722) (lf 14027415695) (lf 139104597278908) (lf 12214681654)))) (node (node (node (node (lf 1204363) (lf 12885737536) (lf 1204363) (lf 1204363)) (lf 26941189316623) (lf 50033618231379) (lf 3416479)) (node (lf 1187857) (lf 31339772796951) (lf 51133398278219) (lf 3195205)) (node (lf 6107127827) (lf 68723570860085) (lf 57731273482279) (lf 3416479)) (node (lf 1368103) (lf 5436416071) (lf 112434528969722038816768052) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 14362132566) (lf 10134610055) (lf 10134610055)) (lf 3288670225) (lf 1089988771796639890) (lf 3408159)) (node (lf 5570224147) (lf 31339772813337) (lf 51133398229021) (lf 3539287)) (node (lf 981886983818403978) (lf 139100906021045) (lf 136355080077480) (lf 100065222246416)) (node (lf 3288670247) (lf 58829979623499) (lf 66528306077753) (lf 1335402))) (node (node (node (lf 2885804043) (lf 16241279077) (lf 2885804043) (lf 2885804043)) (lf 92484965266054652776169490) (lf 1761367) (lf 3359023)) (node (lf 1237015) (lf 136901614297269) (lf 14832738461) (lf 3342697)) (node (lf 157231907782670) (lf 1441222253865304112) (lf 139104127393965) (lf 376856)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 68727329366077) (lf 868398))) (node (node (lf 24740957921293) (lf 3825639475) (lf 118211594469526) (lf 3359035)) (node (lf 117657878806662) (lf 1414163272303001626) (lf 14497218720) (lf 3506547)) (node (lf 1368227) (lf 1679561) (lf 1666395641519685682) (lf 10469359644)) (node (lf 4094042157) (lf 13624729743) (lf 25636634718) (lf 105565599039546)))) (node (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (lf 1360113478899384334) (lf 63227757748243) (lf 3547567)) (node (lf 10035389090457605750792) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3211591)) (node (lf 50031738707987) (lf 68723839311925) (lf 1612345848116068390) (lf 3359103)) (node (lf 30239724199943) (lf 7047094345) (lf 136905641320661) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 105564995944616) (lf 6241820755) (lf 3522847)) (node (lf 10403094675) (lf 31339772715033) (lf 12839352759550854397980) (lf 3490139)) (node (lf 10478164998020038606868) (lf 106115557138589) (lf 58830516477995) (lf 117657408552976)) (node (lf 3825541129) (lf 13758980235) (lf 13872528070710125068344) (lf 16644333688))) (node (node (node (lf 9597722763) (lf 16912449637) (lf 9597722763) (lf 9597722763)) (lf 133602945179827) (lf 12617996333166656897094) (lf 3506479)) (node (lf 3691192343) (lf 136902151184565) (lf 9298154428528259072156) (lf 3457387)) (node (lf 157236471185422) (lf 106115557105825) (lf 8657936489) (lf 548888)) (node (lf 58827831877675) (lf 15906513101) (lf 14020102025498824769596) (lf 102266795671606))) (node (node (lf 95118293082253) (lf 7852204085) (lf 66526426882073) (lf 3506491)) (node (lf 31337759301641) (lf 103916399648923) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 368681) (lf 1876181) (lf 134156727894194) (lf 117658213859356)) (node (lf 12684992683) (lf 1712209) (lf 1056889) (lf 12483076154)))) (node (node (node (node (lf 4764852231) (lf 835651) (lf 4764852231) (lf 4764852231)) (lf 3288719405) (lf 118211795902611) (lf 3490065)) (node (lf 7674638247921714299016) (lf 100617327796375) (lf 121510733373595) (lf 3342667)) (node (lf 102814874558603) (lf 68723570810909) (lf 7047274569) (lf 3473791)) (node (lf 88858040197222780681601030) (lf 13490512009) (lf 139104933028053) (lf 14630469667))) (node (node (node (lf 40133852274697) (lf 14630600794) (lf 40133852274697) (lf 40133852274697)) (lf 1466419) (lf 14564368595) (lf 3260709)) (node (lf 14161207443) (lf 66524816023605) (lf 14832853149) (lf 3514795)) (node (lf 121508719763613) (lf 139101174472861) (lf 1630361895557480490) (lf 9664512016)) (node (lf 11342766217) (lf 5436448843) (lf 136905641107641) (lf 12482723886))) (node (node (node (lf 10403045515) (lf 16643981414) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 119311441748167) (lf 3309875)) (node (lf 3691175955) (lf 1116998273120764072) (lf 14832836817) (lf 3441009)) (node (lf 12953329821) (lf 106115490054304) (lf 1657395038865129552) (lf 1875992)) (node (lf 90067113590792198824411146) (lf 15906480269) (lf 139104664395965) (lf 119858981978166))) (node (node (lf 918828892453707914) (lf 12685058227) (lf 136903762043093) (lf 3375425)) (node (lf 10330573028832560988168) (lf 103366643761306) (lf 860261) (lf 3424633)) (node (lf 1482915) (lf 56630687883271) (lf 2007157) (lf 10469818396)) (node (lf 11879686285) (lf 1712333) (lf 3187075) (lf 133053390143546))))) (node (node (node (node (node (lf 1138823) (lf 119859653066816) (lf 1138823) (lf 1138823)) (lf 8707709976289488486540) (lf 14027432081) (lf 3293443)) (node (lf 9731956875) (lf 9002857885867424759956) (lf 16711885001) (lf 3522881)) (node (lf 6107144219) (lf 35738222026797) (lf 1941733) (lf 3219847)) (node (lf 1876141) (lf 14430036103) (lf 68727329415221) (lf 376867))) (node (node (node (lf 10134560903) (lf 119861129461846) (lf 10134560903) (lf 10134560903)) (lf 3288719377) (lf 133605092909203) (lf 3391773)) (node (lf 1812111379) (lf 100617260679318) (lf 120960977551514) (lf 3424599)) (node (lf 837755303000948874) (lf 106115557187757) (lf 108807751456828358694338600) (lf 9663963152)) (node (lf 92370185240710) (lf 14564270217) (lf 9298276040562678857908) (lf 835619))) (node (node (node (lf 109962438189190) (lf 1876070) (lf 109962438189190) (lf 109962438189190)) (lf 63225878470707) (lf 14564368533) (lf 3326247)) (node (lf 46731190542357) (lf 66524279021593) (lf 16980353237) (lf 3408231)) (node (lf 1812127759) (lf 35738222010417) (lf 68726792478765) (lf 10469212184)) (node (lf 12416524425) (lf 7315529805) (lf 136904768684216) (lf 827438))) (node (node (node (lf 13624500363) (lf 136355683172466) (lf 13624500363) (lf 13624500363)) (lf 8929043885775664726162) (lf 972895731106496662) (lf 3506487)) (node (lf 118209782145171) (lf 32439015923739) (lf 120960776274080) (lf 3391859)) (node (lf 352291) (lf 680003) (lf 64329148424243) (lf 16912449560)) (node (lf 1417261) (lf 1712327) (lf 139104060407996) (lf 133053121708086)))) (node (node (node (node (lf 1335435) (lf 12885770304) (lf 1335435) (lf 1335435)) (lf 25841409253391) (lf 63227757764691) (lf 3449251)) (node (lf 44531361898505) (lf 30239992635415) (lf 50033349713947) (lf 3227973)) (node (lf 3959644171) (lf 33539064438813) (lf 56631493189671) (lf 3441021)) (node (lf 30239724216359) (lf 5973286983) (lf 112434676543674628493180980) (lf 12482723875))) (node (node (node (lf 11208351879) (lf 14362165334) (lf 11208351879) (lf 11208351879)) (lf 4362477585) (lf 1089990970819895442) (lf 3440927)) (node (lf 3422773267) (lf 35737953558569) (lf 68725718605853) (lf 3359067)) (node (lf 981886983751221386) (lf 103916399599773) (lf 128108407095464) (lf 102264245534736)) (node (lf 3825541159) (lf 58829979607051) (lf 66528305946681) (lf 16241279011))) (node (node (node (lf 5033287691) (lf 16242221170) (lf 5033287691) (lf 5033287691)) (lf 92487031301390908245950482) (lf 48934106587207) (lf 3408175)) (node (lf 1677910035) (lf 106115288719529) (lf 16980353181) (lf 3359083)) (node (lf 1288081172219478030) (lf 1441222253865271344) (lf 138554371768524) (lf 12214255640)) (node (lf 1400875) (lf 15906480331) (lf 68727329235005) (lf 16241279022))) (node (node (lf 42333143965709) (lf 4094074931) (lf 1777753) (lf 3391803)) (node (lf 117659959222418) (lf 1414163272302936090) (lf 1859683) (lf 3539315)) (node (lf 1400995) (lf 1745097) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 7315267629) (lf 1663119) (lf 8658067577) (lf 12482797626)))) (node (node (node (node (lf 1006706695) (lf 14362001475) (lf 1006706695) (lf 1006706695)) (lf 1360112928808026126) (lf 63228026183699) (lf 3383707)) (node (lf 10035389090457605734408) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3342663)) (node (lf 50031738707979) (lf 35738221912093) (lf 1612345298024710182) (lf 3383707)) (node (lf 56628540203047) (lf 14027399367) (lf 136905641320629) (lf 1335363))) (node (node (node (lf 13356032135) (lf 14630559834) (lf 13356032135) (lf 13356032135)) (lf 97318323159184) (lf 7852433491) (lf 3178789)) (node (lf 12013707411) (lf 66524279136297) (lf 14832853205) (lf 3539291)) (node (lf 88521223397517) (lf 139101174472885) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 7046897705) (lf 14698504331) (lf 13872528070709319761976) (lf 16912449571))) (node (node (node (lf 10403029131) (lf 16913309820) (lf 10403029131) (lf 10403029131)) (lf 102816485367955) (lf 12617996333166656897046) (lf 3522863)) (node (lf 5838675991) (lf 136902151184553) (lf 6376087639) (lf 3285391)) (node (lf 1288081172219478030) (lf 106115288670369) (lf 7315726417) (lf 14362001432)) (node (lf 32438747488267) (lf 14027432077) (lf 14020102025498287898684) (lf 105565330604086))) (node (node (lf 112710479126669) (lf 4094074901) (lf 66526426865689) (lf 3522875)) (node (lf 48929945346057) (lf 846779546229620890) (lf 15302680738) (lf 3252619)) (node (lf 10773348927599370633250) (lf 125358554317000) (lf 134156727763122) (lf 119857237147676)) (node (lf 11611234445) (lf 5436448785) (lf 8658034753) (lf 15369453626)))) (node (node (node (node (lf 2617434119) (lf 868419) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 133605361361107) (lf 3522833)) (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 120410684874907) (lf 3244369)) (node (lf 120407060603019) (lf 68723570745373) (lf 7047274537) (lf 3506559)) (node (lf 88859811084653856798556166) (lf 14564335817) (lf 139104933028021) (lf 14631067738))) (node (node (node (lf 110510650499207) (lf 133055537627226) (lf 110510650499207) (lf 110510650499207)) (lf 32439284441139) (lf 14832804051) (lf 3309861)) (node (lf 12013756563) (lf 66524279119897) (lf 139103053766869) (lf 3162467)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 1941613) (lf 9664544784)) (node (lf 15637749927) (lf 6241755211) (lf 136905574121688) (lf 12885426222))) (node (node (node (lf 11476787339) (lf 16912449638) (lf 11476787339) (lf 11476787339)) (lf 133602945163411) (lf 119311441748119) (lf 3359031)) (node (lf 5838659603) (lf 1531963) (lf 14832836769) (lf 3457393)) (node (lf 12953329809) (lf 106115489988768) (lf 1657395038865129520) (lf 835608)) (node (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 139104127525053) (lf 12214640694))) (node (node (lf 1171471) (lf 16443154611) (lf 14564384969) (lf 3408193)) (node (lf 1269787) (lf 846779546229620890) (lf 893029) (lf 3449251)) (node (lf 1417385) (lf 12027664485213765386246) (lf 68727597867123) (lf 10469851164)) (node (lf 15906250925) (lf 14027432081) (lf 3195139) (lf 136351925076026))))) (node (node (node (node (node (lf 1204359) (lf 12885729344) (lf 1204359) (lf 1204359)) (lf 26941189349415) (lf 14027399313) (lf 3326211)) (node (lf 9731956871) (lf 1499191) (lf 1117012018962530504) (lf 3547567)) (node (lf 50031738724379) (lf 35738222026781) (lf 2007269) (lf 3375485)) (node (lf 1876149) (lf 117661167575174) (lf 68727597867093) (lf 1335342))) (node (node (node (lf 11208302727) (lf 14362124374) (lf 11208302727) (lf 11208302727)) (lf 4362477613) (lf 133605361344659) (lf 3522845)) (node (lf 1812127763) (lf 1515577) (lf 120410617757850) (lf 3473751)) (node (lf 981870491076804746) (lf 106115557187741) (lf 136904835670185) (lf 10939924496)) (node (lf 100066766635142) (lf 8560262142083443769480) (lf 2039929) (lf 1335398))) (node (node (node (lf 1138699) (lf 868453) (lf 1138699) (lf 1138699)) (lf 63225610002451) (lf 16443482325) (lf 3162411)) (node (lf 116558702747794) (lf 94298575369917379513745432) (lf 14832803997) (lf 3424615)) (node (lf 6375563279) (lf 11806492703664571351088) (lf 8389501005) (lf 286744)) (node (lf 15637881001) (lf 7315628109) (lf 1121530463204868280) (lf 1876014))) (node (node (node (lf 7453250302387237781643) (lf 138554706460786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8929061900174174208146) (lf 118761685926038) (lf 3522871)) (node (lf 118209782145159) (lf 11584825526706189451290) (lf 14765719712) (lf 3424627)) (node (lf 417827) (lf 811075) (lf 1666395641519816786) (lf 10469269532)) (node (lf 3288703019) (lf 1712271) (lf 1139544861982818492) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 133053792796736) (lf 1335443) (lf 1335443)) (lf 1360113478899417126) (lf 63228026216531) (lf 3482023)) (node (lf 44533509398543) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3293509)) (node (lf 6107127819) (lf 68723570860077) (lf 1612345848116297798) (lf 3473789)) (node (lf 56628003282983) (lf 7047028807) (lf 112434676557187076642734132) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 133055269191766) (lf 13355835527) (lf 13355835527)) (lf 106114751766673) (lf 1089990970954113170) (lf 3473695)) (node (lf 5570256915) (lf 35737953558553) (lf 68725718556701) (lf 3391835)) (node (lf 51131384569883) (lf 139100906021037) (lf 59930565173291) (lf 105562780467216)) (node (lf 3825606697) (lf 12175256454401242972170) (lf 13872528070710125199448) (lf 16241680498))) (node (node (node (lf 2885902347) (lf 16643981413) (lf 2885902347) (lf 2885902347)) (lf 92487031319405306755432466) (lf 48934106587159) (lf 3440943)) (node (lf 47830433718291) (lf 136902151184567) (lf 139103053717661) (lf 3391851)) (node (lf 157236471218198) (lf 106115557171377) (lf 138554371768492) (lf 12482723864)) (node (lf 32438747504683) (lf 13758980237) (lf 14020102025498824900700) (lf 16643981358))) (node (node (lf 86321394720907) (lf 7852171315) (lf 66526426882133) (lf 3440955)) (node (lf 117659959222406) (lf 1414162721943142426) (lf 63229100089443) (lf 3277173)) (node (lf 1466531) (lf 1876169) (lf 134706483585203) (lf 102265050841116)) (node (lf 7315365933) (lf 1630351) (lf 1056893) (lf 117660227125306)))) (node (node (node (node (lf 1543626759) (lf 14630469699) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 120410953392339) (lf 3375377)) (node (lf 6493974569610265067656) (lf 101717107957911) (lf 121510733439179) (lf 3162443)) (node (lf 102814874558611) (lf 68723839311917) (lf 1908841) (lf 3408255)) (node (lf 56628003266567) (lf 14564270279) (lf 139104664576213) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 15369715802) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 105564995944592) (lf 7852466261) (lf 3195173)) (node (lf 10403111059) (lf 66524279136281) (lf 14832853197) (lf 3244381)) (node (lf 103914654638235) (lf 106115557073053) (lf 1630362445917470762) (lf 9664503824)) (node (lf 11879653543) (lf 119860459298954) (lf 136905641238745) (lf 16912769148))) (node (node (node (lf 11476770955) (lf 868454) (lf 11476770955) (lf 11476770955)) (lf 133603213615283) (lf 12617996333166656798742) (lf 3162419)) (node (lf 47830433718279) (lf 864792845495992488) (lf 778331) (lf 3375473)) (node (lf 106113677893777) (lf 869298094524989600) (lf 7315726385) (lf 14630469656)) (node (lf 58827831894059) (lf 15906611405) (lf 139104664527069) (lf 12214362166))) (node (node (lf 774704907479523466) (lf 7852236853) (lf 66526426767385) (lf 3277117)) (node (lf 48932092846103) (lf 103366643826858) (lf 1876069) (lf 3375481)) (node (lf 1384611) (lf 1630279) (lf 1099011914909499570) (lf 10469810204)) (node (lf 15906218155) (lf 5436416017) (lf 1056833) (lf 12483084346)))) (node (node (node (node (lf 4764917767) (lf 16241279043) (lf 4764917767) (lf 4764917767)) (lf 3288719401) (lf 120410819158163) (lf 3424531)) (node (lf 7674638256168252850312) (lf 101167352135846) (lf 120960977617098) (lf 3342673)) (node (lf 120409073885339) (lf 95509714830349899919687724) (lf 66527500754985) (lf 3539327)) (node (lf 88859811120682653817520134) (lf 15638077641) (lf 136905641074869) (lf 1876003))) (node (node (node (lf 110512261177481) (lf 136354072559706) (lf 110512261177481) (lf 110512261177481)) (lf 63225610018867) (lf 16443416787) (lf 3326245)) (node (lf 14161240211) (lf 35737953443865) (lf 121510733455517) (lf 3309923)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 8389501035) (lf 133050571571216)) (node (lf 12416589993) (lf 7315497035) (lf 136905574121656) (lf 548910))) (node (node (node (lf 13624270987) (lf 16241279082) (lf 13624270987) (lf 13624270987)) (lf 133603213598867) (lf 119311441649815) (lf 3408183)) (node (lf 3691175943) (lf 33539064487979) (lf 14832771233) (lf 3482023)) (node (lf 105563922071696) (lf 106115221553312) (lf 1657395038864932912) (lf 868376)) (node (lf 102815948431499) (lf 14027415751) (lf 139104597410012) (lf 15369420854))) (node (node (lf 3154255887) (lf 12685090997) (lf 16711885015) (lf 3440961)) (node (lf 1946378259) (lf 102816283967642) (lf 958565) (lf 3473785)) (node (lf 1482921) (lf 14430052551) (lf 66528306159701) (lf 133051376877596)) (node (lf 12684992653) (lf 1712329) (lf 3227907) (lf 138550948364346))))) (node (node (node (node (node (lf 1335431) (lf 15369502784) (lf 1335431) (lf 1335431)) (lf 26941189349391) (lf 1728595) (lf 3350935)) (node (lf 79174434898054) (lf 31339772796967) (lf 1794139) (lf 3178821)) (node (lf 3959644179) (lf 68723839311931) (lf 57731273482311) (lf 3391869)) (node (lf 1026919682631073954) (lf 1646665) (lf 68727597867061) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 15369683030) (lf 13355786375) (lf 13355786375)) (lf 4362477609) (lf 981902380739747986) (lf 3359007)) (node (lf 3422740499) (lf 35737953558581) (lf 1810525) (lf 3490135)) (node (lf 981886983818403986) (lf 139101174472891) (lf 136355080077512) (lf 9664053264)) (node (lf 1384489) (lf 1663051) (lf 66528306077785) (lf 868387))) (node (node (node (lf 1812062219) (lf 1876074) (lf 1812062219) (lf 1812062219)) (lf 63225878437907) (lf 14832803989) (lf 3309867)) (node (lf 116560313360530) (lf 106115288719541) (lf 16980353229) (lf 3457383)) (node (lf 6375530511) (lf 1441222253865304120) (lf 8389500973) (lf 1335320)) (node (lf 15637749897) (lf 14027432139) (lf 2072701) (lf 835630))) (node (node (node (lf 15944059559947) (lf 138555109113976) (lf 15944059559947) (lf 15944059559947)) (lf 1482805) (lf 118761685827734) (lf 3211577)) (node (lf 100065692762246) (lf 1414163272303001642) (lf 14765654176) (lf 3473779)) (node (lf 811043) (lf 11953940565911115726914) (lf 1666395641519816754) (lf 10940022812)) (node (lf 4094009387) (lf 1663175) (lf 1056863) (lf 138550679928886)))) (node (node (node (node (lf 89070240874630) (lf 136352327729216) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899417102) (lf 50033618214931) (lf 3514795)) (node (lf 10035244958226898321416) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3342661)) (node (lf 6107389979) (lf 68723570860061) (lf 1612345848116297766) (lf 3539325)) (node (lf 56628540153895) (lf 5973352521) (lf 139104933028083) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 106114751733905) (lf 1744981) (lf 3490079)) (node (lf 82814444134824463330082835) (lf 66524816023607) (lf 68725718491165) (lf 3440987)) (node (lf 10478020865789331144716) (lf 139100906021021) (lf 59930564976683) (lf 9664225296)) (node (lf 3288670217) (lf 14698520779) (lf 13872528070710125199416) (lf 16643981347))) (node (node (node (lf 5033517067) (lf 16644874360) (lf 5033517067) (lf 5033517067)) (lf 102816619602099) (lf 47834326425623) (lf 3457327)) (node (lf 1677910023) (lf 136901614297257) (lf 139103053652125) (lf 3441003)) (node (lf 157236471218190) (lf 106115557171361) (lf 130307430383788) (lf 12885426200)) (node (lf 58827026571307) (lf 14832771277) (lf 14020102025498824900668) (lf 16912449582))) (node (node (lf 112711552835723) (lf 4094107701) (lf 66526426882121) (lf 3473723)) (node (lf 48929945346069) (lf 103916399648939) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 1859747) (lf 1745101) (lf 134156727894226) (lf 105563585773596)) (node (lf 11879686315) (lf 114362766901390) (lf 8658067521) (lf 119859250413626)))) (node (node (node (node (lf 2617368583) (lf 1876035) (lf 2617368583) (lf 2617368583)) (lf 35737416622125) (lf 133605092925651) (lf 3457297)) (node (lf 7674566190327676371080) (lf 101717107859607) (lf 121510733439131) (lf 3244363)) (node (lf 120407060603027) (lf 68723839311901) (lf 8121032807) (lf 3441023)) (node (lf 56628540137479) (lf 15638012103) (lf 139104664576181) (lf 14362632278))) (node (node (node (lf 13745036271623) (lf 14630568026) (lf 13745036271623) (lf 13745036271623)) (lf 105564995911824) (lf 7852499029) (lf 3227941)) (node (lf 12013723795) (lf 35737953542169) (lf 16980353243) (lf 3318163)) (node (lf 121506840682651) (lf 139101174472877) (lf 1630362445917274154) (lf 15369109520)) (node (lf 12416524455) (lf 1679437) (lf 136905641238713) (lf 12214255662))) (node (node (node (lf 13624254603) (lf 16241279078) (lf 13624254603) (lf 13624254603)) (lf 102816619585683) (lf 12617996332616565440534) (lf 3277107)) (node (lf 47832447000599) (lf 1116994424628740264) (lf 778327) (lf 3408241)) (node (lf 10805813393) (lf 106115490054320) (lf 8657936433) (lf 827416)) (node (lf 58827026554891) (lf 14832738445) (lf 139104664527037) (lf 117659958689846))) (node (node (lf 918820095555379338) (lf 12416622771) (lf 14564384981) (lf 3350935)) (node (lf 10330573028832560988180) (lf 103366643826842) (lf 827491) (lf 3408249)) (node (lf 1417379) (lf 56630687899719) (lf 133605831098546) (lf 15369207836)) (node (lf 12685025453) (lf 1513254010118275088) (lf 3162371) (lf 12483117114)))) (node (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 133605361377491) (lf 3424537)) (node (lf 7674638256168252833928) (lf 101167352135830) (lf 990912328639266970) (lf 3359063)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 8121032777) (lf 9663873040)) (node (lf 100616656707719) (lf 14027399305) (lf 9150688575524852891828) (lf 1335397))) (node (node (node (lf 92368641532038) (lf 138553095848026) (lf 92368641532038) (lf 92368641532038)) (lf 63225878454323) (lf 14832836821) (lf 3162407)) (node (lf 14161436819) (lf 66524816023593) (lf 139103053766861) (lf 3342691)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 7315742797) (lf 136349106503696)) (node (lf 11879653513) (lf 5167996941) (lf 136905573990584) (lf 14362001454))) (node (node (node (lf 11476885643) (lf 16643981418) (lf 11476885643) (lf 11476885643)) (lf 6863008549520194945170) (lf 118211661586583) (lf 3424567)) (node (lf 5838659591) (lf 33539064487963) (lf 14564335777) (lf 3539313)) (node (lf 1335331) (lf 581699) (lf 1657395038596497456) (lf 16241279000)) (node (lf 102266125508770) (lf 1712331) (lf 139104597409980) (lf 12214648886))) (node (node (lf 3154239499) (lf 16443187381) (lf 136903762043081) (lf 3473729)) (node (lf 1946378251) (lf 1548349) (lf 1876195) (lf 3539321)) (node (lf 1876137) (lf 13490512007) (lf 66528306159669) (lf 136349911810076)) (node (lf 15906349229) (lf 14027399313) (lf 3260675) (lf 12885450816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eea434c41f08c1 0x1cb2435c2230456 0x21b643587270442 0x21be1af83650a19) (w 0x157a438c39b06e5 0x1f4107487390da 0x21de38986c090eb 0x19e4313c7130c4d)) (q (w 0x21ee37d864c90f3 0x53243ec7130cf1 0x1844341487f821e 0xd2c30786808d07) (w 0x3ec17b46818c5e 0x220e37d86f89103 0x1bec36c48858cfa 0x184437f48878df2))) (q (q (w 0x1922444c6310b62 0x145c2d6488b8e26 0x20dc08787f4911b 0x184c38885e8911f) (w 0x224e38986f49123 0x1bd244ac7130e21 0x2234286889790ee 0x1c4c33448998a2e)) (q (w 0x227630686c69137 0x225437a489f8a26 0x2234450c5e9112b 0x229643e86489147) (w 0x21c2449c8930cb5 0xec400748a7878e 0x22a61be838306e6 0x1c44455c7130da9)))) (q (q (q (w 0xdca456c5e90abe 0x18c21fdc3fb07fe 0x1ae430c46318c22 0x22be0c9820c8c33) (w 0x1b52458c2c10eb5 0x96417a48b39116 0x22de110834a916b 0x183c45cc71b0bd1)) (q (w 0x1b7431648bb8c5e 0x43c0a748bd8c9e 0x14411b8202917f 0x2c0c3805b0106) (w 0x21ce28b88729183 0x3a461c1d5041d 0x1952462c16d04ba 0x5cc12586330e02))) (q (q (w 0x231e157828c8cab 0x173a464c27f0b45 0x232e2f585870612 0x233610e85210ab5) (w 0x119a467c0250085 0x156a468c3930736 0x145c469c5b3110e 0x53a46ac5eb0a7a)) (q (w 0xbfc44048d7917a 0x236e13b825e91b3 0x23760f881f50bbd 0x84246fc89b0cf1) (w 0x12dc40848e18c9a 0x10e445348e39006 0x128427284e7114f 0x1bcc34548e58946))))) (q (q (q (q (w 0x12c41b386b50d17 0x1ad62c785728963 0x239e40883250ff9 0x239c19c832f0fd1) (w 0x23a63cb800e91cf 0x197a475c6130e09 0x1c2433d48ed8c16 0x46c00748ef8e0e)) (q (w 0x1c4c3554117822e 0x132c19c814091e3 0x23d6384866a91e7 0x1e6c00748f78c52) (w 0x23e63da800e8f37 0x3a47dc791001d 0x564479478d8f1a 0xd740fb833c91e7))) (q (q (w 0x181c34748fd86b2 0x240631e836711ff 0x130c481c3fd06e5 0x241627284e9098e) (w 0x17a2481c4b51205 0x130c1b947178e2e 0x7ec1ad4907898e 0x128a484c3370bc6)) (q (w 0x243625f890b875e 0x193a487c4b711c9 0x244e10889118c1a 0x192410849158cfe) (w 0xa9414849178c26 0x4a400481269233 0x4a61fc8372824f 0x135c418491b900e)))) (q (q (q (w 0x247e26b8800923b 0x196a3d0c7a1001d 0x248e33c89218e26 0x13ec29949258522) (w 0x22240a4492789ee 0xa4430786629113 0x14142ee49298c5e 0x1bec351492b8a06)) (q (w 0x1154496c62b0d47 0x24c6389869e925f 0x3a499c8ed0c55 0x1b7438c47898f12) (w 0x84449ac5e90c9e 0x194e3088652926f 0x24ee35489398422 0x20043eb82af105d))) (q (q (w 0x24fe25f8372927b 0x18ba4a0c7090e0d 0x6ec0c3460f8c1e 0x250e0e085bc8c5f) (w 0x195a34fc87d0d3d 0x180631c824d0c02 0x1e5e4138797030d 0x251628185050bbd)) (q (w 0x1ed642987b5030d 0x181e0b986070c79 0x16fa31ec3b30945 0x7bc17a49478b1e) (w 0x18ba4a4c32306ae 0x16fc2e185050b26 0x14142b8462f82d2 0x253619382f69297)))))) (q (q (q (q (q (w 0xa8a4a7c42108c9 0x19724a8c16902da 0xa4c174895391ea 0x255e2c7857092ab) (w 0x1a844acc7090d59 0x256e49981488d43 0x203a4aec58f0b75 0x1a924afc5f10bea)) (q (w 0x21ec32f46a5913a 0x25861e484e690f7 0x1efa4b1c47d0b85 0x135c413496589ae) (w 0x1834316815092cf 0x1354411464f8c9e 0xecc24e496989ae 0x215c206883692d7))) (q (q (w 0xc1c182878092db 0xd2443e871092df 0x25c618b87118bd2 0x25ce3fa83050ef1) (w 0x25d63b483170f9d 0x25de3bd831710c1 0x14424bcc4d51079 0x135c417497b8a2e)) (q (w 0x25fe340815092fb 0x3a3c2c785001d 0x14142b7495192a2 0x193c108498189fe) (w 0x68e0b481a28c9f 0x54238dc6b90e35 0x93c17a49839176 0x14142de49858642)))) (q (q (q (w 0x183436d49878a02 0x262e38986ca9313 0x221c2d9498d8dea 0x754175498f8ab2) (w 0x60416b4991861e 0x87c1a5499382f6 0x87c48a834a932b 0x22cc2ad49978bce)) (q (w 0x1b9637d86e49333 0x1b82365c8ab0d95 0xe0c01a47138e26 0x1f640c988369157) (w 0x265e0c989969337 0x1b524cec98b0e09 0x8e417a499f8e26 0x1b824d1c1cb1343))) (q (q (w 0x1bd42d946e191d6 0x14f428b898e91d7 0x9f417b498f8bce 0x250437b49a584ee) (w 0xd1a4d3c5af0b9a 0x237c17449a98cf2 0x21ee43d82129357 0xbdc17e81f103c1)) (q (w 0x26be38085f6935b 0x26c60b980010c66 0x1b8a4d9c1cf03ae 0x1c4c37a49b58e12) (w 0x1b8c38486c2936f 0x217c157880a8dc7 0x26ee1d385329373 0x24dec2ad0ea5))))) (q (q (q (q (w 0xa3a2fbc5f90bee 0x1bd411c86130cb6 0x26fe4a086d68bf3 0x16ca4e0c57b0ad1) (w 0x192a449c2911126 0x271633589c38e12 0x1d824e3c2c10ea5 0xbaa4e4c2ad055e)) (q (w 0x7543e648df91be 0x2d400749cb8ff6 0x90c17649cd8052 0x27460c98212939f) (w 0x1742308c6110ce5 0xc3c3b946738af6 0x27560c9851293a7 0xd2a4ebc89b0e09))) (q (q (w 0x145c47549d9855e 0x276e28b85b291d7 0x277636d860d0cfd 0xbfc2f049df8696) (w 0xad43a949e18af2 0x24fe25d893e93c7 0x11042cf49e5893a 0x3444ad828e93cf)) (q (w 0x47c250495b856a 0x27ae4a982e693d3 0x19bc4f6c6dd0da1 0x1774140859e93df) (w 0x90c17449f18bc6 0x14dc4f782ea93e7 0x1c2436649f583aa 0x27e62bc85de93ef)))) (q (q (q (w 0x27be17589ef0a69 0x178a4fdc43d0851 0x184417349fd8a76 0x22ce459820e93ff) (w 0x1a52366c9c30d99 0xd9c1d686870e02 0x240e25989028d2b 0x26b24e1c4e509d2)) (q (w 0x280617e89ad82d6 0x1782501c3a3013d 0x179c4ed4a05864e 0x281e29e85d293b7) (w 0xdca504c2b5101d 0x11a4232837d08ee 0xebc00784211417 0x201c26a88030766))) (q (q (w 0xecc4014a0d8f22 0x283407188fb09aa 0xdf42334a0d923e 0xf742334a0f88f6) (w 0xdcc21c843b09c2 0x200a508ca0f1416 0xdcc1d78a1389aa 0x119c234843908f6)) (q (w 0x2834017891f0066 0x234448d4a0d900e 0x10e40158a0d07de 0x247c019846708d2) (w 0x14f42ae4a15805e 0x1b1637d86c4942f 0x246a4ccc9990421 0x12d42704a1987fa))))))) (q (q (q (q (q (q (w 0x10541be845906e6 0xdcc23d83a49437 0x68c25a81bb0372 0x286e20a8a1b0946) (w 0x1641f7845909c1 0x23ec50c8a1b092e 0x286e4038421082a 0x12d41f7837d06e5)) (q (w 0x2876252896b00b2 0x138250fc4b506e5 0x1272510c4770966 0x3c0718a0b096a) (w 0x139250eca21143a 0x12cc24f811702ba 0x28742008a1908ee 0x285426a88031436))) (q (q (w 0x247c3c88807141a 0x2836187876e822f 0x286450984b30939 0xbc0198468942b) (w 0x288e21f8372943b 0x69608b87910349 0x2896015803307dd 0x284a50aca15034a)) (q (w 0x289e50a891f082a 0x28645128a1b1425 0x28565138a15123e 0xdca50dc0b508c9) (w 0x135440183af1442 0x247c40383dd06fa 0xf242504a21942a 0x28744538466944f)))) (q (q (q (w 0x288450a891f100e 0x156a453c1a5005e 0x2876106850f0a5a 0x182c32486c10db2) (w 0x276c37a86f90c26 0x26415a851710da 0x11f41e6874f101e 0x202c23581b51422)) (q (w 0x1eec23388090342 0x1e4440385e7114e 0x45c3e9891f0312 0xbc0158a21142a) (w 0xdca08bc1a5004a 0xf7c27041a18882 0x11dc23d8372834b 0xad415087d28d83))) (q (q (w 0xe0c23448a7854a 0x119c1d188aa9423 0x1084454837311f6 0xecc3c88807082a) (w 0x45c4038a0b075e 0x120c1b948a9875e 0x284c454891e9157 0x247c36084629153)) (q (w 0x22a41f48807092a 0x247a1f4ca13075e 0xebc1f484e10d82 0x22a41f088071426) (w 0xfa60bd82d887c3 0x15a2231ca1909c1 0x22a62bd85b1136e 0x26de1f08a1907dd))))) (q (q (q (q (w 0x83c50ac1d50fd1 0x5744368649023a 0x23ec37a80850c26 0x229c405805913b6) (w 0x139c40487bb0946 0x1d3c2358421022e 0x11f44db807b101e 0x286420a83e108ce)) (q (w 0x247c1f0849d082a 0x10ec1b941179426 0x1b0425a8a128c93 0x247c08b880708ce) (w 0x170c13f85a0822f 0x283c48f48a78b76 0x201c25984b506e6 0x142429a49b79006))) (q (q (w 0x192c368855b041a 0x184c304860d0daa 0xbac334866b0cde 0x7542f3830f0a7a) (w 0x127422c891e8c13 0x45c1f089b709c2 0x12cc50f41179006 0x19a649c86fe87c3)) (q (w 0x16c208bc4d5022d 0x5ec11a46d188e2 0x10545054235846e 0x13544018a1907f2) (w 0x45e08b8807123e 0x13a4007808302b9 0x2e424a83ef0052 0x1e441fe837d08c2)))) (q (q (q (w 0x12cc1b984b9022e 0x8de40384b50d82 0x24e640484ed1015 0xfba4dbc953051d) (w 0x11dc360891b075e 0x23ec018846108f6 0x1e4440389cd016a 0xf761ee84608f23)) (q (w 0x246e1d786c109c2 0x45c4038791093e 0x8dc2504791846e 0x2734030849c939b) (w 0x118a3c8c2370f22 0x8dc3c8845b082a 0x248436a4117822e 0x14542bc85ba846f))) (q (q (w 0x1c142ad85cd08c7 0x28723c8c5e70daa 0x183436a864d0d8e 0x197c33086130c16) (w 0xad428b82910cb6 0xb52305c1930bce 0x45c509460d84ee 0x16fc0e2852a822f)) (q (w 0x7042e146138b76 0x197e111860a8cb7 0x156a08bc117123d 0xff4094491f8a12) (w 0x64c33489da8253 0xa7c0db81a28cd3 0x3a509c2a3139b 0xf8c23047478e8e)))))) (q (q (q (q (q (w 0x26da510c4e9143b 0xd6a4dbc9cf0486 0x1a1a514c35d04fa 0x1a1e1b38001135e) (w 0x30c0608039006e 0xd6201bc0f701f2 0x30e46d825f04f2 0x26be11d82411361)) (q (w 0x28ae2ec82810b45 0xb5a0bac175001d 0x28b61ad8359037a 0x28be2dd8505114d) (w 0x13924f7c1d513dd 0x1214518c4e9079e 0x1772519c36906de 0x28d61b984410a9e))) (q (q (w 0x25861da83df12c1 0xbf24e7c9c5139d 0xb2c1ac4a3784b2 0x28ee19182f89473) (w 0xd62480c90102e5 0x139251ec35d03ee 0x177251fc4e70736 0x163c2ee4a418882)) (q (w 0x1efc26987c09487 0x1edc1568748948b 0x292629285ba948f 0xdca279c4ff09e5) (w 0xa8a01ec17f007a 0x107c2324a4b84b2 0x293e222856e949b 0xd22528c41b0942)))) (q (q (q (w 0x12dc2f049ab9356 0x16ec0e285be94a7 0x11a41ca8464838b 0xa3c491834a94ab) (w 0x295e03e87289247 0x18040b94a598f6e 0xf3c1eb80988c03 0x289e51384a494b7)) (q (w 0x297605d82f10245 0x297e26b80d30299 0x18a2530c2590aed 0x100c2734a638e12) (w 0x22542d84a6582b6 0x299e2bd88958bd2 0xbaa534c9590e29 0x11f42324a6b91ee))) (q (q (w 0xa3c499815094db 0x9ec2b6859e94df 0x14e4171856a94e3 0x29ce29e853285c7) (w 0x9e01383990085 0x1a6a531ca630d59 0xfdc345c3670d16 0x103c20486868d37)) (q (w 0x1c6638c85e8881f 0x1b1e3638a758dba 0x532455c4811155 0x840214a778202) (w 0x15c2010c09f0136 0xbfc17c4a7984b2 0x534499828e94f7 0x114c49681509267))))) (q (q (q (q (w 0x29fe45d814c94fb 0x68a497c92f0299 0x1c542f44a81836a 0x1c1c542c7091507) (w 0x29fa544c5cf150f 0x1c6c3534a8b821e 0xcbc3b4471b8bd2 0x1c1c3848714951b)) (q (w 0x2a3e54385cc8e0f 0x1d22347c68f06cd 0x1b1c2864a9188e2 0xfc427046c78a2e) (w 0x2a5624086129527 0x2a5e3db82b50e91 0x174a353c6b90d4d 0x1c72383c5e90e0e))) (q (q (w 0x2a662f482ed0c22 0x2a6e44688870ab1 0x199254ec7c70a2e 0xa3c38e86658d0a) (w 0x35c15a8a9f8bd2 0x2a8e18787689543 0x2a96230803108c9 0xd72553c30f05d1)) (q (w 0x29d436d4aa9854a 0x1aba53ac5590db7 0x118237cc6f90df6 0xc41504aab88d6) (w 0xb3c2e14aad8066 0x2ac623e8612955f 0x1382559c47d09c1 0xbc0d14ab588d6)))) (q (q (q (w 0x2ae614e829f156f 0x2ada55dc10f1531 0x2ade14e829f02fa 0x184a55ec48509c1) (w 0x3840a64abf887a 0xf541e884e09583 0xdcc4558abe9587 0x228645085b2957f)) (q (w 0x1432562c2c10e91 0xb2c14e4ac78a2e 0x2b2e05c829e9593 0x19aa566c9bf0b99) (w 0x2a16175866b950a 0x17b43e789071485 0x6ec2954acf8f8a 0x1a36346836695a3))) (q (q (w 0x15bc2bb827b0b45 0xd9c47f864295a7 0x40c54687b88c87 0x1ae435848ff821e) (w 0x2a3609084a48d63 0xa3a355c87d0d55 0x1b1c3e3487d81c2 0x2b5645187c68d8f)) (q (w 0x1f1a56bc66b05d1 0x130c2ee4ad9958e 0x17a4534848e95b7 0x13a256ec10514d3) (w 0xbda56fc4e7087e 0x241c2ee4ae1864a 0x2b96081848e95c7 0x17a438a87090d5a)))))))) (q (q (q (q (q (q (q (w 0x13243b484a70d5b 0x2b9e156834a8e2b 0xa72574cad50f99 0x1f32575c29f005e) (w 0x2b3e5678aed8be2 0x233a577c2cd0b7d 0x5bc27948cf8372 0x9960b6826489e7)) (q (w 0x16822cfc5050b3d 0x5b413145a18a0a 0x77e0b581de84c7 0x9820f0c16b03c1) (w 0x5b412f426182da 0x232628288c884bf 0x153a2d1c5050b45 0x1404294454f8a06))) (q (q (w 0x149e28085268a53 0x152a295c5010a55 0x140c2a6454b8a06 0x236e0b688da8a9b) (w 0x279a578c34110d9 0x141453849e78a0a 0x28ae2228a2a94e3 0x162a446c5f11119)) (q (w 0xd841d6458b89fa 0x76e0b181da875b 0x1632291c4f90a45 0x13f42c4458d89fa) (w 0x9360b2824c8b13 0x922125c1650495 0x5840cc424982ca 0x7660b181d88333)))) (q (q (q (w 0x66a0cec1610339 0xd7c1bd419b82c2 0x13c60b384f086f7 0x21fa277c16709dd) (w 0x17c4466487f89aa 0x22662f88898919b 0x1952061c16d0185 0x58c4d9465582ca)) (q (w 0x103e1b1840e9367 0x24b8c5ef12e1 0x181400046038c06 0x17ee2fd80008c0b) (w 0x22fec5fd0001 0x187405740018bfe 0x17fe3198172815f 0x5ca30ec63502e5))) (q (q (w 0x18e40b946338c6e 0x5ce31d81728c6b 0x17a21b3c68906cd 0x1c2431145e98e3a) (w 0x187e37d861e8c47 0x185a057c6fb015d 0x1ae431046178dba 0x186e342861a8c43)) (q (w 0x1aea312c6850c49 0x1c0431f46378e02 0x18ee38086448c73 0x18722fdc7030bf5) (w 0x1c0c1b3461d8e06 0x17f637985fc86cf 0x2319c6f30c65 0x1b4c31a40018da6))))) (q (q (q (q (w 0x180e35b86028c6b 0x181231fc6b70d19 0x5a400746058cee 0x5e60bc800e82d3) (w 0x3a0b7c16f001d 0x5ac007415f82be 0x5b60b6800e82d7 0x3a0bbc177001d)) (q (w 0x1e7c00746458f26 0x1a163d2800e8cef 0x3a344c7ad001d 0x1ec4007468d8ece) (w 0x1ae63d4800e8d6f 0x61a007c725001d 0x2c0c34007800e 0x3600681868017))) (q (q (w 0x13ba0c3c36509e1 0x13dc0c344ef86ca 0x13be27b84ee830f 0x28aa278c43d14e1) (w 0xf442a746bb8a0a 0x1b7626b8ac08da7 0x18fa379c5f110e5 0x2a7237dc46f08da)) (q (w 0xfc43e4853d1522 0x1f3450e87bf0bd6 0x164422284e10f9e 0x15bc2bc84410b2a) (w 0x2b8c3e7470189e6 0x145c2ac853b0a7a 0x1f34381c7c90f8a 0x10f438c8989157e)))) (q (q (q (w 0x1c263e387c506e6 0x1c242f88abf0f99 0x10e452284e107e2 0xdcc380843b082e) (w 0x41455347018f8a 0x1c76279856e8e13 0x1da2392c3430b5d 0x6923b3c4ab02b2)) (q (w 0x12cc2b7849d0882 0x1f141b987010836 0x940d1470189e6 0x1e7e05f85708f27) (w 0x1e96005800702d9 0x15bc3cfc79f084d 0x1eb60878a5e8f53 0xfc438147b18e92))) (q (q (w 0x1da426484e70e07 0x2a0c4c488f50e12 0x34454f48738e32 0x13543e04a2b856a) (w 0x28ae51587b694e3 0x139a54ec23904b2 0x1f3c2638ae307a2 0x29c454e87b910e6)) (q (w 0x8e43e087c50e92 0x1c0c38a84e090e7 0x101c26a87191312 0x1c561d383ee8e07) (w 0x43c0a7849300f6 0x2a9e1828346953b 0x28ac12c8a9d0f71 0x8e445c860f0d62)))))) (q (q (q (q (q (w 0x116426f874909aa 0x2fc21388730e06 0x1c041b784f30ae2 0x1c7420387c70f82) (w 0x123c08287688e07 0x1f32439c4a70992 0x183c3d847038e06 0x1f1430947b19172)) (q (w 0x35c50987b69457 0x2fc45c86a708a6 0x109c3a480050172 0x11ac23e87bf148a) (w 0x1c0c38e84071456 0x1f32381c70106de 0x28ae38185f11456 0x1f34515847d0f3d))) (q (q (w 0x13cc381856f0be2 0x1382381c70106de 0x2b4c263879f87f2 0x2402515c36f0f8a) (w 0x13cc515438f871e 0x135456a4a2b8e02 0x1f342bc846b0f82 0x2242515c7031456)) (q (w 0x1f0454ec70509aa 0x2bce29e85cc9583 0x15e43e484a71582 0x1c0c515858f0f9e) (w 0x14ca560c7010f3e 0x103c0b983ab0a86 0x65c28583770c7e 0x115420481ab0552)))) (q (q (q (w 0x35c2298a9f0526 0x1a9c33282590f6e 0x22e42f487b913ee 0x29143a487b11506) (w 0x2b04235847d0f7e 0x1ef43e185770472 0xedc3e384f30f06 0x1f3c3e487c10e02)) (q (w 0x65e3818a2b0b1e 0x129c2648aa30ba1 0x150e02f81e08813 0x168c17b82f50302) (w 0x284a3d8c9070d76 0x492515c0050172 0x2802551c2f700be 0x19e2560c009017a))) (q (q (w 0x1f143d84af59122 0x2bde1ba83ee8f63 0x1ec43dc8a9d0811 0xdbc3e289070f9e) (w 0x1e7c2b685790f82 0x1ec63808703032e 0x25642e888d9091d 0x1f044488a830e0a)) (q (w 0x135425387cf080e 0x135443948d98f82 0x1ee4204870511e2 0x1f3c20387c111b2) (w 0x21ce36d855c8813 0x1ec42c784090f3d 0x65c2b685790e02 0x116c14f44098e06))))) (q (q (q (q (w 0x16c424282a5152e 0x1f3423588910dea 0x1f04380836f09aa 0x1c0c0cb856d0af2) (w 0x28ac3db47b18812 0x22e4353845301ae 0x1efc52284270e92 0x102423587b108fa)) (q (w 0xdbc0cb84070ada 0x1f3a0cbc7030e02 0x2bb42c784098bda 0x236630186588f63) (w 0x65e38187b1032d 0x22e4381c60f14bd 0x1272522c7490f63 0x1e7a54bc4b5075e))) (q (q (w 0x1c6c229479f896a 0x2a7612c87b701ae 0x1c6c57cc0d308a5 0x11ac3a489650e37) (w 0x101c20f87bf0f3e 0x1e7e3808197152e 0xf445674a9795da 0x12741e58ace95f7)) (q (w 0x297c07d890a959f 0x2be43548631096a 0x1efc3a48acf080e 0x2bec2708ab308d6) (w 0x12d43cf85e7152e 0xa3a0cbc701032e 0x10ec52747018cca 0x15c421e85768f3f)))) (q (q (q (w 0x29cc4f687189217 0x1d9c4354a4f8f92 0x1b54382855d0b9a 0x17840ff854e8ecf) (w 0x181a54bcadb10d7 0xcd41ad4acf862a 0x2bee57a834a95b7 0x139a57ec0b9084d)) (q (w 0x100e264840302ae 0x16ca4dfc9bf0b9d 0x15ca442c34b110a 0x1ec0a74aff880e) (w 0x2c0e0818a5e9603 0x2c160ac87490ed2 0x1c1e3e4853d0e0d 0x21ca583c3270bc5))) (q (q (w 0x6d414e48738a7a 0x291607d8a449613 0x1282585c0fb14bd 0x2c3622980fb080e) (w 0x183c35380d314be 0x26b451b4b0f9172 0x1be444649ad84b2 0x1be62068471091e)) (q (w 0x2b642e689410d85 0xdd43e484ed0a7a 0x40c37c87bf08c2 0x10ec21f84a70e92) (w 0x12cc3e084c50ed2 0x1f3c0cb87cb0af6 0x1f1c3e283730986 0xdcc25987c109aa))))))) (q (q (q (q (q (q (w 0x1ab237cc7cd0f8a 0x184a356c7bf081a 0x1f141b98445087e 0x40c3d846f98df2) (w 0x123a56cc7690e92 0x1d240818a5f14c6 0x2aa610a8aa89623 0x17443848563091d)) (q (w 0x114c34f834a9627 0x1d2423882c101a6 0x55c0ac886d0f76 0x2b141a5469f95b2) (w 0x2b6621e85e0958b 0x1392499c2431265 0x103434f4b158df2 0x119a34fc1970f96))) (q (q (w 0x40c0a683e30192 0x2c5e27081590ed2 0x100458b86f30f8d 0x13841f8869f0f7e) (w 0x183c44886d50df2 0x1a7e3e68b151172 0x10343a4846b0e35 0x1f141b984770f7e)) (q (w 0x1a7e34f81970f96 0x1bce23880d314f9 0x13b4446898d14e5 0x854048498d8af6) (w 0x2c5e15280f106ba 0x119455280b50f09 0x105424e84a100c2 0x1be43e283731633)))) (q (q (q (w 0x291652284a09637 0x2914203871b0e91 0x1be458d87bf1522 0x2a2629e8a889637) (w 0x1a7c3e08b1b0f99 0x2c7609a815c9637 0x1efa58fc3f109cd 0x2c6c23b8439148a)) (q (w 0x1f141b9869f0f82 0x2c644b2469f8df2 0x11dc4b24a4594e2 0x1f141b9869f148a) (w 0x1514480469f8df2 0x8542af45458a8e 0x291615285a906ba 0xd741ac81f70465))) (q (q (w 0x1bd452285b29633 0x291637a85ad0daa 0xdcc34f84811629 0x2afc24e4b158f8a) (w 0x34c4c14abf87be 0x15e444887669637 0x100439383f1152a 0x1f043e4853d09c2)) (q (w 0x1a7c24086f9162a 0x17723b3c7c506e6 0x2a562cc886b90d6 0x1a7c37c87670f9e) (w 0x128a3b3c7c506e6 0x138258ac3a701f6 0x2afe1b98481157e 0x1a7c3e286f90ece))))) (q (q (q (q (w 0x101c1d3849c8ecf 0x2c8e18387109643 0x2c4e25581051625 0x27761a589dd0abd) (w 0x1d9c53887c5157d 0x123a34fc6f90d3e 0x28aa37cc1030956 0x21b45624767817e)) (q (w 0x167a515c1590f76 0x55c5154abf8502 0x2b1611c82f69457 0xd6a592c6e50d5d) (w 0xb42344b27842a 0x177455f85e29653 0x12262448564957f 0x133626684cf06e5))) (q (q (w 0x133e55f843f1481 0x119c23080b90855 0x16cc138858a9483 0x165420b856e8b17) (w 0x162e2c585ac9657 0x9222cbc5970ae1 0x5541ad42898512 0x114c203856e965b)) (q (w 0xf141dd8532965f 0x1b2630386c88777 0x782598c57b15e5 0xbe2599c2fd065a) (w 0x232455b4b35864e 0x9e41314ab78b46 0x2ce617e82f9166f 0xd2a59dc38106e5)))) (q (q (q (w 0x2f42144b3d8cf2 0x2fc5604b3f8946 0xbdc0f785429583 0xdac1c98a409683) (w 0x2d1612c829c9687 0x278644a89e1068d 0xd5a54ec4071539 0x9dc1324b47859a)) (q (w 0xd2a5a4c2a30542 0x11e41b94b4b854a 0x1114453447988fe 0x10fc1e78870969b) (w 0x21c62d085be879f 0x54259fcb3f0939 0xd1a079c09101e6 0xc1c1a44b4f860e))) (q (q (w 0x166c16485bc96a3 0x166c19485e096a7 0xbe405d826296ab 0x14542ac4b5785ea) (w 0xdac1ce88a696b3 0x2d76302869896b7 0x7662ff863b03b1 0x2d7e38b86e50ac9)) (q (w 0x16fa5b0c2570545 0xa042d04b638592 0xdac1b7869e96cb 0xf1c1e48ab296cf) (w 0x14ac0be85a0878f 0x1d24206871a96d3 0x2d8a38dc47d0f7e 0x10942bb4b638b26)))))) (q (q (q (q (q (w 0x2db60ff85e096d7 0x12725b7c0d10299 0xbda5b8c3d50796 0x9542b94b7384b2) (w 0x2a7c3db4b758b26 0x2dde11c80c9052a 0x2ae25bcc32306ad 0xc0734b7b84b2)) (q (w 0x2c4e1878b1296fb 0x14d42c0804f0d29 0xebc59f46958b9a 0x2e060d4890096ff) (w 0x2e0e1b585990c25 0x1e1604280830f09 0x2dfa54aca9506e5 0x14f434a4b8586de))) (q (q (w 0x1c143de87c3149e 0x1f2454189f71122 0x2e1e1dc8b588d2b 0x2902580c0fb1601) (w 0x2e2e1b58b8986fa 0x181a1b3c3670d21 0x16ba5c6c225044e 0x3840a84b8f850e)) (q (w 0x2e4e13486549723 0x16225cac2cd06b1 0x288a5cbc63f0dde 0x15e43d44b998792) (w 0x15e43538b2e9737 0x2e5a597cad51172 0x11925cbc275086a 0x15ba5cec42301c6)))) (q (q (q (w 0x2e5c2e64b9f8b22 0xa542ba4b978ba6 0x2e8e27987a89743 0x19225d2c27904bd) (w 0x195c1244ba78792 0x195e11c856a8493 0x178a5d4c63f0ddd 0x1a9c3744bab8796)) (q (w 0x15e42c78ae8975b 0x2ebe1b7854e95d3 0x3ec1788ad70f71 0x7fc11c854f121a) (w 0x17742f0857105fe 0x114a5d8c4f315d2 0x10342284bb3881a 0x2ed62bd8ad488a3))) (q (q (w 0x2ede1be842308c1 0x29f6069840d14f9 0x2c42475c89111d5 0x22ec5804b11881a) (w 0x2c0625a8b7e9177 0xddc2c080cd0d0d 0x11442b28453003a 0x11f43df8749081a)) (q (w 0x1e0c3de87c308d6 0x16041c48b80803b 0x143c2ad827503ce 0x1c1c2e685590a1a) (w 0x138451784a70a2a 0xeac1d48535003a 0x1b944fb89411312 0x1c6452786a70d8a))))) (q (q (q (q (w 0x13b445c87171506 0x1e0c3de87c30f96 0x1f1c3e28b670252 0x763e787c90a7a) (w 0xd2c3dc8b73148d 0x17a43838683060e 0x4dc09c87bb10da 0x129c268815702b2)) (q (w 0xda424184e909c2 0x2d9c094801d032e 0x763e087cf0f8a 0x15ec5988489149d) (w 0x1c5c37287c109da 0x743e68a831282 0x12263e787c90f8e 0x11ac23d8b9b15a9))) (q (q (w 0x743e684f316ce 0x1e0e24487cb032e 0x13a42708a2b09a1 0x1f2c0cb83690f06) (w 0x1f342f486830912 0x1f145b38129003a 0x11f425a8b3e803b 0x2ed43e644899156)) (q (w 0x2d9c3e2846b0912 0x13b452783a7003a 0x1f3c3e487c70f96 0x28bc5c386948f07) (w 0x2cc434f87cd070e 0x1e0c27084a7096a 0x1c6452789411312 0x4a43e584ed1506)))) (q (q (q (w 0x14f43e387c516ce 0x7424387cf0f92 0x1d240698b2e8d2b 0x120c23d87cd0f7e) (w 0x1a540cb84f308d6 0x107c1be84608f07 0x2d641f98b969457 0x1ef43e185a50b76)) (q (w 0x28be2e68579070e 0x2a7451784710f99 0x15bc2b887490e4e 0x1eec3dc857902b6) (w 0x26244ba830f0b9a 0x2a0c38c87071282 0x12e43b48a2b0f7e 0x1e0c27484e1094e))) (q (q (w 0x7434a8561032e 0x1f3c3e484f30a7a 0x763e28b670252 0xfba34ac46b0e35) (w 0x23fc0a7870780f6 0x241c4f885e10796 0x1f145b381290d3e 0x1c6e2f48631003a)) (q (w 0x1edc393c2390539 0x1d2420682b50ad6 0xa9438d847b0f7e 0x143c2d983750312) (w 0x13b428b85790d8e 0x2b5436286e51106 0x1f3438b87c90f8e 0x11ac3e087cb0d2a))))))))) (q (q (q (q (q (q (q (q (w 0x1f045c586ac8d2b 0x1da43e58907094e 0x4a434a84e10996 0x1a5600e87c516ce) (w 0x11ec2798ae90f51 0x65c00e8b6708d6 0x2ddc50746ad8d2a 0x16fc3d48571054a)) (q (w 0x65c00e8b670b1e 0x1b1e27986ad0d2a 0xdf4230840715c9 0x1ea45488ae88e37) (w 0x22e4358871b0f7e 0x1da427986c70f9a 0x1ab427084a70996 0x1f043e28b670252))) (q (q (w 0x1a5634a8197003a 0x6040ff859f14a5 0x12dc4558abf0a9e 0x116445d83ee8d5b) (w 0xebc4868b3f093a 0x1a5425b84e10d5a 0x1f145b38129003a 0x12dc270846b1762)) (q (w 0x2d9c094801d0d2a 0x120c483401d8f8a 0x29ba34ac4e909ce 0x199414846ad81a2) (w 0x56458887688d8f 0x22ee204801c8f07 0x2c1431586a315f1 0x25d62fa87ba91ff)))) (q (q (q (w 0x1f2c273840d11fe 0x241c1fc87bf0e92 0x120c455847d032e 0x22ec3e0801d0f8a) (w 0x23fe00e8aed08d6 0x1f2c5c587830f7d 0x129c47f89050f82 0x1e0e3e288bb120e)) (q (w 0x1ea40a68a630e35 0xb343db84f301a2 0x40c3c1858f0b7e 0x130c25387c10e92) (w 0x132c3b487c5120e 0x25d445d88ff09c2 0x1c6e00e8aed003a 0x13742f88a950f99))) (q (q (w 0x241438d83f907fa 0x743e288bb11fe 0x1da605f84288e37 0x120425b819716fd) (w 0x1f3c24188ab08fa 0x1c6c00e87c50bda 0x22ee1fc88aa8f07 0x1e0e00e878315d9)) (q (w 0x102627084b70811 0x12cc2f68a950f9d 0x10241fc812907fa 0x1c6c3c18aed0f8a) (w 0x7ec2ef401d803a 0xd642228b648813 0x11042d0471b8b7e 0x123a47fc5bd0f07))))) (q (q (q (q (w 0x2e40b44975820a 0xe0c2334a2f805e 0x1f94238874a948f 0x2a4616087e4949f) (w 0x151254ec30f0ba5 0x195256ac51f0a42 0xc441a34ae58156 0x86c2ff4ae98572)) (q (w 0x237c5a84aed842e 0x13141b94af9860e 0x2c462708b058992 0x2cbe10b821b02e5) (w 0x2d6617c827905f9 0x1f74006800b0f11 0x10e42b74b67800e 0xcbc2f14b778882))) (q (q (w 0x2e06069874a96ff 0x17825c3c439084d 0x10fc50f4b9784f2 0x128c05e849c943f) (w 0x2bf621c8afc9737 0x2d9a2c5cba90b15 0x10042734b678fba 0x2b6e1168ada9753)) (q (w 0x9a5d8c33106b1 0x9e04b809b037e 0x221611085171109 0x225e2d988970a21) (w 0x2ed60fb81fb0bc5 0x2ee604280830f11 0x1e263c488c516d5 0x2eee17c80bb05e9)))) (q (q (q (w 0x2ef608184d5029d 0x281a4f7c30f13dd 0x2efe187899113ae 0x2f061c1808507dd) (w 0x8425e1c93f0941 0x2d342dd4bc58312 0x229c5b48612969b 0x267e4cf855896d3)) (q (w 0x2f122e0c5790b81 0x9ec1314bc58ca6 0x18ce3198696978f 0x28be2308a2f08cd) (w 0x159a21fc43f0941 0x81429a46e38dc6 0x22744f6855b0a1e 0x22ca5e4c5e71312))) (q (q (w 0x1c32459ca1703aa 0x10fc1b94bcb9792 0x11a42328395144e 0x237e46f8348887f) (w 0xd2a491c2ad1245 0x2dc0b64bcd924a 0x2f4620f8576979f 0x107c2b7827b0aed)) (q (w 0x2f560f389b097a7 0x107c5e9825f0aed 0x248e2f3892297a7 0xbaa5e6c2ad1799) (w 0x10e42334bd7938a 0xb9a5ecc3831422 0x273c10749c5938a 0x6dc132829e939f)))))) (q (q (q (q (q (w 0x2f6e5a481a302fa 0x2f760ca818d1361 0x1caa5efc4ed0ac9 0x13cc2bb4be18446) (w 0x15e44df855a97c7 0x26fe2e185bf0a2a 0xdea5f2c987109d 0x15a21b3c35f06ce)) (q (w 0x194c1064be7936a 0x2fae121828c97d3 0x832573c22115cd 0x13dc4d848a5914a) (w 0x2d741d64bed86ca 0xe841cb846696bb 0x9f41a782d497df 0x2d925f8c5bf038a))) (q (q (w 0xac5a44bf38bb2 0x27141094bf597b6 0x2cce59982f6938b 0x2a34214843b0945) (w 0x2fe625384a297ef 0x177c5fdc1fb0a9d 0x6243934bfd86ae 0x194c308820d05ce)) (q (w 0x2ffe21d84288e4f 0xdac25d8ad91785 0x8ec18482e68977 0x13a4262812895b3) (w 0x300e49082909803 0x178a602c621006d 0x22ec34a4c078a92 0x302e45d84e69813)))) (q (q (q (w 0x80c0054c0d89ca 0x304629e85ce981f 0x26c2609c3950709 0x159a033c06700d2) (w 0x24d4109406989da 0x24de0c98936926b 0x17a2573c5f515cd 0x1c34449ff93fe)) (q (w 0x1e3260ac84b0016 0x343f9800b000e 0x125c21d842a982f 0x177c222859e9833) (w 0x3447d4c1b8bc6 0x307640380070016 0x23262b8890b1191 0x2d5a60fc27d05e9))) (q (q (w 0x10ec2134c21865a 0x309646e81e09847 0x307a5b6cb6d0bb9 0x1afc0c34c1f84ee) (w 0xf4c0a046bf8c0e 0xb52613c4c909ce 0x10641b942d5838a 0x269413182f68833)) (q (w 0x30ae2bd885c9853 0x30b63a0857b0e79 0xbf2617c57b1075 0x163c2044c3184c6) (w 0x30d62c785de9867 0x1e261bc4ed0fbd 0x30e604a809d07a6 0x153a61dc32106b1))))) (q (q (q (q (w 0x307c1ac4c3d87aa 0x15e457f4c3f8642 0xda41b584d095ff 0xd72621ca3f1883) (w 0x30f42f04c4585a6 0x311e13f8c3d8bbe 0x3126253846b09c9 0x312e2328aa501cd)) (q (w 0x16f42df83a115a1 0xdac56885c2989b 0x110662685a10882 0x6b413783c1071d) (w 0x173c2e6855903d2 0x156a1c7c5ed0ab6 0x313e11083c18a2e 0xa2613480a70511))) (q (q (w 0x178a628c32706ad 0x1840914c53920e 0x315e1698c5098ab 0x128262cc15d09d1) (w 0x14f453a4c5b823a 0x11e45c34a758bda 0x317e0ea853498bb 0xa72630c2cd16f1)) (q (w 0x227c38c4c63859a 0x11c43a6489f89da 0x11c435b4c658ff6 0xb342e14c678e8e) (w 0x31ae165835c98d3 0x992636c471101d 0x31be13d856d017e 0xa72638c8e309c1)))) (q (q (q (w 0x31bc14f4c7384f6 0x31d61668aef08ca 0x99263bc00b02d1 0x31e6150829d016e) (w 0xdbc261854f0bc9 0x2ecc5d6856a98f7 0xe5c2e14bad881a 0x15c03c4c7d88c2)) (q (w 0x3206080876a98ff 0x320e116822f16cd 0x4a2642c4b911c9 0x13a2643c4e708ee) (w 0x2e043eb4c898d82 0x287e23d8a1e9703 0x2bf2369c1fb0da5 0x11145f94afd88b6))) (q (q (w 0x306605e8c1897e7 0x2d42568c50115a1 0x17b450b4b518bde 0x1e9600687a4942f) (w 0x281a339c5eb0ce5 0x134c5d94a078bda 0x1be626a86f89767 0x22fa5a1c39b1685)) (q (w 0x17ac57448bf89aa 0x2e4626b8b9095d3 0x313a5f6c16717d9 0x11fc63e4c4f8be2) (w 0x2b4e4c08ad298fb 0x2efa5c1c3711705 0xdc425d4bbf8bda 0x31364c38c4c8977))))))) (q (q (q (q (q (q (w 0x299a451c5f11145 0x135c3794a678bd6 0x151627d85448de7 0x29f256ac4f915a9) (w 0x5845ee4a7d89aa 0x1ec626b87b097bb 0x2912244c4810911 0x17b44df4a458be2)) (q (w 0x3ac00280ec937f 0x3b6269845081d7 0x2cc2228c47f1715 0x17bc57c447f8be2) (w 0x2c8e2f78b2295f3 0x22ca442c5f51109 0x7d42a748b38bda 0x322e4c98b789663))) (q (q (w 0x323603084990769 0x15c260bc7f3182d 0x2ca2647c90b0b46 0x140914b298052) (w 0x3443a64c918006 0x1fb264ac7d11927 0x1d3407d87b106fa 0x138425b87fc992f)) (q (w 0x55c0938c970bde 0xe541c9815b0fd2 0x3266276850e992f 0xd5a64dc53f1201) (w 0xb1c1ab4c9d9326 0x2bbe4558aee993f 0x99613280050345 0x14d2650c0290541)))) (q (q (q (w 0x3a2651c8110a7a 0x199c1624ca58006 0x129c58f42c58c3a 0x216c28b88668ccf) (w 0x32a63208198994f 0x103a291c6c90a45 0xa042de440f86ee 0x2b36566855a8d93)) (q (w 0x218a655c30f0ce5 0x217a656c8570a2e 0x1782657c8550a2e 0x3435b4cb18676) (w 0x32ce42780070016 0x20b465ac57b1061 0x32e62bc8574996f 0xbda65dc43d08c9))) (q (q (w 0x150c17b4cbd816a 0xc840c089850a87 0x32fe25b8b06930b 0x323a660c2591191) (w 0x10342b24cc389e6 0x331e0ad8358998b 0x1512664c03101d1 0x6d45a2454587ea)) (q (w 0x15ec4294b7b96f6 0x3052665c84f1096 0x3435b88f90af6 0x333666580070016) (w 0x1c005800d02dd 0x93c3d24ccf89fe 0x334e006816899a3 0x15aa66ac43d0b41))))) (q (q (q (q (w 0x335e50384ed0dc2 0x33663bf84ab1079 0x19d20ecc1e703b1 0x22ac2704cdb8c6a) (w 0x15ec3f24cdd875e 0x492670c7e319bf 0x338e5dd82f900c2 0x1f5a672c0d31765)) (q (w 0x11145b44ce7949e 0x33ae28b85ae99d3 0x2a92676c41f0add 0x3f43024cef883e) (w 0x15e46764cf181fe 0xbe41958cd099e7 0x8bc6684cf585fa 0x4541794cf7845a))) (q (q (w 0x2d417e4115864a 0x2d14017829e85e7 0x334414f4cf984b2 0x3a267dc02f033e) (w 0x6046234cfd88fa 0x13c460c85e099ff 0x11a41ca8a229a03 0xbfc17a4a2388ca)) (q (w 0x34162388bb29a07 0x30f460d8baf0b3d 0x126624c8ce2975f 0x170a650c02b1941) (w 0xfba671c39d0736 0x93c2d04d0786fe 0x1b8c28745a184b2 0x2ebc0fd8c1a8dc7)))) (q (q (q (w 0x342e30e8ca89a13 0x19ca686c3a70949 0x2a1c33946e18dc2 0x2bfc2e84a878bd6) (w 0x22443588705091e 0x23fc6344aff9172 0x343e07282a091ff 0x1e0e2de87830b85)) (q (w 0x15ec28b8bcb0b9d 0x224a688c53d0bda 0x224e15a847101ae 0xbda689c243051d) (w 0x135c3a94d158652 0x346625a8c889a2f 0x13b423f85171795 0x15e45ef4bcb8a7a))) (q (q (w 0x1d843c88aef0e26 0x1c7c0ae82231796 0xa43a380e70106 0x2e424a853d07de) (w 0x283c2308749080e 0x21a43af875d1a32 0x1d8c68b86c106fa 0x12cc25a84b706e6)) (q (w 0x1d6c25387590972 0x346626a87549797 0x240c68c4bcb9796 0x1d1a5e5c7591796) (w 0x1c3ac800b001a 0x1c35c4d1b8eb2 0x3476423800d0016 0x347e006800702d5)))))) (q (q (q (q (q (w 0xb341658ccf191d 0x348e08087729a43 0x1dea692c14f117e 0xb9c17481d50202) (w 0x163c2de4d2791ea 0x348e0878d229a53 0x177a695c32705e9 0x3443a94d2d864e)) (q (w 0x7543f04d2f81c2 0x40c3b64d318fa2 0x1d3406987ec9a67 0x2e066978b809a6b) (w 0x64c69bc0d10eb5 0x83c45e88be9a73 0x34f6005800e9a77 0x2c00680070d09))) (q (q (w 0xd626a0c8431a7f 0xad43ad4d438666 0x30560068c149a8b 0x34403e81930c9d) (w 0x351e3a6872b0fea 0x7546a4c07d0e75 0x34ee03e8d3a9a97 0x21625f4cbe90bd1)) (q (w 0x34ea6a6c7e50326 0x107c21f4d3b83aa 0xe4c1cd8868887f 0x21a62f687188727) (w 0x2f526a7c0e10521 0x3546108820d0092 0x277e11089df189d 0xd22452c8a50689)))) (q (q (q (w 0xab41a34d538442 0x6ac13881729aab 0x1fc3014d5789fa 0x87c03e897e9ab3) (w 0x141428085ba92ff 0x16c0288c0e9ab7 0x357e0de82309abb 0x2bea6b0c53d18bd)) (q (w 0x9642b94afb855e 0x359605b84649ac7 0xfa26b3c22d06b5 0x2e0449943e98302) (w 0x1f40a749338fae 0x2b3a6b5c10f1ad3 0x2e343784acf8622 0x31e22c4c2710b12))) (q (q (w 0x161c35f4d6d8ac2 0x271c1a54d6f8af6 0x83c00b819c9ae3 0x6c0cd419d841a) (w 0x17fc31c819c8337 0x35d64f685349ae7 0x262c1758b150a71 0x42c2fb4b159136)) (q (w 0x35e608087709aef 0x35ee29e8d7510d1 0x267629a899d0b9d 0xfea6bec40109d1) (w 0x35fe27484e5098a 0x2b5a6c0cb810299 0x360e4118969021e 0x36162bb890b084d))))) (q (q (q (q (w 0x14be2e9852f0921 0x1e5a6c3cb810521 0x5644724d89866a 0x3ec08087710972) (w 0x183c6c04d8b904e 0xdbc5804d818ce2 0x36261988d889603 0x362e0878d8b1045)) (q (w 0x36362c982d10b7d 0xa3a6c7c0dd0bed 0x364e3eb8d919702 0x13826cac1f90275) (w 0x10cc2c64d978252 0x18e631c85fe9b33 0x5026cdc4b712d1 0x163c2f044438886))) (q (q (w 0x367e1218ad69b3b 0x1e5a6d0c5f119d5 0x8845914da3866e 0x369e0ea882a9b4b) (w 0x64c4144da9841a 0x19e44458da91b57 0x1f5c3f6822116a2 0x36a640088310f7e)) (q (w 0xa324f5c9eb0519 0x8326d6c2b30316 0x62c17f81d5164e 0x84c0a18292964f) (w 0x84c14581529b5f 0x35de0838d768517 0xc340c8818b0bfe 0x2a641738ad91b5e)))) (q (q (q (w 0x17a430886650ca6 0x36c64e888289b5f 0x36ce175866f1222 0x139c6dac4a7140d) (w 0x1f4398815b0802 0x226c382882b1b66 0x362c3df87d705d6 0x36ce41887ed1b52)) (q (w 0x1fc0408b27135d 0x183c329882b0516 0x204c45c85e91532 0x1efc3eb8795104a) (w 0xc3441785eb1b16 0x36cc187877102b2 0xa2e6d487ed1062 0x88c03e88b31055))) (q (q (w 0x139c1f884010e62 0x56414589690972 0x1fb46d9830f0ee2 0xa2e6d488310f7e) (w 0xa2a459c0d91b1d 0xa2e3f687bf1b4e 0x2c9e47a85ed1505 0x19443078b8102a5)) (q (w 0x22aa0a9c7d71b62 0x1cc46c7cd7d0806 0x1dc40ac815300fa 0x209c59382eb061e) (w 0x12d445541539b16 0x2c9e0ad8d7d181a 0x36ce0ac84b91819 0x1dc46d8830f17ad)))))))) (q (q (q (q (q (q (q (w 0x2c9c3988db300fa 0x1f5c413815312d2 0x62c4d741539b16 0x36c60e681d30322) (w 0x1efc1458da702a5 0x54e3f68da91062 0x27fa145c2d106b1 0x22ac27449ff83aa)) (q (w 0x131426481291b53 0x13a426488aa9b6f 0x36642b54db989ce 0x1bc42778d998ace) (w 0x36ee2ff86070c6e 0x159a6d1c3331b45 0x1af40b984ef0afe 0x36f6279895689df))) (q (q (w 0x2a526dfc9ff1055 0x37061b5836f0f3e 0x35626e1c93f0bc1 0x2fc12f4d598102) (w 0x61c6ac86bc9b8b 0x1e544098d588d7b 0x274444589a89b8f 0x7544528b2f1b8e)) (q (w 0x209411d82411056 0x22960c985f30f2a 0x64c4528da713d5 0x8344458b3c914b) (w 0x64c2f982dd0442 0x5144e848a5914a 0x17a441581d505da 0x1974332891111ea)))) (q (q (q (w 0x64c45288c70cc2 0x200449e88290be6 0x1fb43eb87bf105e 0x23d46c582ea914b) (w 0x50c148493d8c96 0x17a447a866505d6 0x19946c349a99506 0xbac4a9829093a3)) (q (w 0x84c4d48145028e 0x2ea249ec1d5127a 0x1f40a4495382b6 0x36ac49e49a98e62) (w 0x24f62f887d71056 0x2ad24f5c9d10fad 0x15e42ca85b10252 0x209c4b48d9b14a6))) (q (q (w 0x27ac37f8ba98bd2 0x24f417f8dab105a 0x20bc2f887d70486 0x1efc3eb87ed13c6) (w 0x24f6452882f02a6 0xb9c33688ed1b21 0x1f5c4f18da70fae 0x199437a8ba893d7)) (q (w 0x27ac17f8d931242 0x1f5c3f689e30be2 0x24f441781530f7e 0x180c0c984ee93d7) (w 0x74c0e68dad051a 0x199406e80d903aa 0x17a454f8a99136a 0x1f44ad44ef9506))))) (q (q (q (q (w 0x366c4a987530e62 0x2ea42f884ee9753 0x1e5441288131b16 0x1efc416882f0fae) (w 0x229449e89eb13c6 0x54c3eb87ed105e 0x2e044928d5489df 0x1dc2452c7d70ea6)) (q (w 0xbfc1828d9d0996 0x1f5c6d588a4924b 0x1f5a452c5f5124a 0x20044528801137a) (w 0x2a7c1108922914b 0x1f5c12187531702 0x55c26588e49247 0x43c39887711046))) (q (q (w 0x24cc03e80fb0202 0x90c4138b8114de 0x26f449185e70fae 0x1f5c3f688a5105a) (w 0x200427781530f7e 0x294c2618ba2914b 0x163c1698da31b3a 0x15bc212825e9247)) (q (w 0xccc27989570f52 0x22ac24084c71b3a 0x209c2c78923128e 0x97e45284ef02a6) (w 0x1f5c5c08da7136d 0x2e044d449239b16 0x12dc33889530c1e 0x1f5c1218d8313e6)))) (q (q (q (w 0x64c6dd49339b16 0x23b40ea81cd0526 0x18a431589cf136a 0x90c03e82230292) (w 0x56c2008694927b 0x2e04158893d0e62 0x248c499826f0ea6 0x171c3ca8827104a)) (q (w 0x248e6c587d70b4a 0x362c3eb8d8113e5 0xbb2499c9230bce 0x197632e88f51b4e) (w 0x26d448888c31b75 0x18b403e82230616 0x53439887710c52 0x1e54412815b02b2))) (q (q (w 0x9bc158819306b2 0x19746898293054a 0x24cc17f87531702 0x171c6c589230bce) (w 0x20b43eb82430b4a 0x1fb427788a504be 0x83a0a9c1530f7e 0x754173425f917a)) (q (w 0xb9c0558b928617 0x13b46bd44ef85d6 0x22966d287be8cbb 0x248e626827b0881) (w 0x24ce13f827d0bbd 0x1c4249ec4ed0ad5 0xe842df49a985fe 0x2d4c2cd89b78a56)))))) (q (q (q (q (q (w 0x166c13c8c3c939f 0x9442cb49e38302 0x27ce4e389de93d7 0x36625a9c2210e21) (w 0x2f7430382470de2 0x230c10681ab0096 0x26d4488834b0a72 0x2a0c38c867913ee)) (q (w 0x204c41684ed1122 0x2e4e0ea8795104a 0x37046ce84c10f51 0xc043b88b930b1e) (w 0x13cc3888303060a 0x16942e388271052 0x30f25c9c82b0442 0x145c4564ba98b36))) (q (q (w 0x2a0c4fb8538915b 0x9f414e4d8189da 0xe40484d8384f2 0x10040ab8db88073) (w 0x118e23185ce8123 0x35c657a85f31ae1 0x17cc28b87250781 0x16644558d968e4b)) (q (w 0x290c2ee8d8b9602 0x365a6c8c4b7104e 0x22ac2724d939706 0x1fb445288309b4f) (w 0x51457c48a59002 0x1efc41581d51186 0x5165a886791116 0x5146d6c2210f7d)))) (q (q (q (w 0x20043f68831114a 0x17d44d48b92828b 0x20bc2f98d70914b 0x26a64008dad1002) (w 0x20043f688a50f7d 0x20046d689a9028a 0x16bc0c684ee914b 0x2c54441820d09da)) (q (w 0x19e433e888b1136 0x177417f85790692 0x27cc29d85410bc6 0xa1441288290a2e) (w 0x1efc0ea85e702a6 0x22944158969096e 0x19f63f68801028a 0x2c544c4891f0419))) (q (q (w 0xd2433c867f1116 0x362c52949a983aa 0x14ec4d482ff124a 0x36443df88291056) (w 0x19f441784b7104e 0x51440087ed12d2 0x20046d688a50bce 0x7545eb88c2828b)) (q (w 0x1e5c6d18d668cfb 0x54c0a282c70596 0xd741178da2914b 0x22960a288a506b2) (w 0x24963be857b0f01 0x15a2126c8d90499 0x7c419f48d9881a 0x84a4d4c2f705fa))))) (q (q (q (q (w 0x93245ec151117a 0xc7a126c1650156 0x1f4390431f99b6 0x2de40f78a3a93e7) (w 0x2e4e20686f8962b 0x2ef42068be70c51 0x336e5f985be97af 0x2a464e48a910e95)) (q (w 0x27264e48a090e9d 0x1ea2504c00b1a3d 0x33c43474d1f8b1e 0x362e03e873e9ae3) (w 0x98c00481e11775 0x150e2a182f49b23 0xa7260ac84b1829 0x1640924dad82d2))) (q (q (w 0x2f165e282a09b83 0x2f126e3c2a50b85 0x2f164c185e90192 0x16b26e4c23915ad) (w 0xa826e5c4fd09f2 0x83a6e6c189054a 0x37341a54dcf85c2 0x3843ec4dcd8422)) (q (w 0x140924dd19046 0x334468a4dd38006 0x3469e4d158016 0x140954d3d800e) (w 0xbfc101412b8006 0x375e2cc85be9bab 0x36b26ecc21f1a75 0x272c42f4dad82da)))) (q (q (q (w 0x17cc1108afa9bb7 0x377e56a855e9bbb 0x25a43dc87b0525 0x17d45a94de180da) (w 0x16862d085be96a7 0x32ca6f1c25505ed 0x1a326f2cb67055e 0x379e0058007001a)) (q (w 0x1e4a6f4c4c10bc5 0x2fc46d47938372 0x180a46dc56f0ae2 0x1dba088c1110226) (w 0x2f417b411391ce 0xbd411c829291cf 0x102e20586869bd7 0x9643f481d51575))) (q (q (w 0x103c22a4abb8472 0xeac249440f88a6 0x7bc50443ab821a 0x37be0c98c989bdb) (w 0x15aa6f8c327175d 0x35ac39d448b8916 0x33ac42f4df38fee 0x33ac3fd4df590aa)) (q (w 0xccc6674df78fea 0xccc6594df9866e 0xccc61e4dfb866e 0x4044c84dfd8302) (w 0x37fe3fd88670efe 0x38060be81810465 0x1c824e2c1d51389 0x380e111872b0202))))))) (q (q (q (q (q (q (w 0x20e26bccd790fd9 0xc8c6b34df39be6 0x381e03e89829c0b 0x1f45e24e098e62) (w 0x8bc1638cb29c17 0x38361ad8359045a 0x3400580070f35 0x384606987609c1f)) (q (w 0x384e41e810f0ff5 0x3ca707c8351c1d 0x34aa079c6310c36 0x2514668861b9412) (w 0x1cde39b8d3c9c2b 0x1c7a69ec07d0e55 0x53c70bca5f00fa 0x35a66b487309c33))) (q (q (w 0x23fa077c0ef0261 0x5f40da81c1168a 0x2c0c3c04b458596 0x305270dc7631062) (w 0x360c63c4e1d94ce 0x4f422380c69c3f 0xcd4596413b8276 0x2cb65f287a4827b)) (q (w 0x554710c22d06a9 0xcd41988c149c47 0x29fc3518b0c9c4b 0x129c5874b0d8e2e) (w 0x1dec09e8d1c961f 0xcd41988e0e827b 0x38a63d289569c4f 0x34a44a383a10a55)))) (q (q (q (w 0x2405a89ac9c57 0x33e414f8e2d81d2 0x1f453e4e2f84b2 0x21fa53ec83f0e82) (w 0x292a718cbb3125a 0x26146614e338052 0xbdc25d87689987 0x12ee08e84c118b6)) (q (w 0x1da619a83531b29 0x20fa6cac3351c45 0x31da711c7fd021e 0x36540aa83590662) (w 0x2b6e0aa8ada98ef 0x1f4399810f0e55 0x34826cac151029a 0x13cc6604d21858e))) (q (q (w 0x38d612c829f059a 0x38763da8e1d1965 0x19726ffcdff10bd 0xa8232ec85f1396) (w 0x272e4c3829f1246 0x38de492888d0ef1 0x38e63fe81d510c1 0x219c431865d10b1)) (q (w 0x38ee3b384648cbb 0x21c24c2c24f1309 0x23fc295836b0742 0x21c61668ab9049e) (w 0x284a71ec4ed10bd 0x1fb271fc7a5000e 0x125c6e94dbf9b7e 0x1c6694e41826e))))) (q (q (q (q (w 0x102461e4cd38016 0x251c57e856e8813 0x6d41ab4e438b1e 0x167a722c29d1572) (w 0x5aa65dc9e71976 0x1d9c583835b1c82 0x78453081f503de 0x22d417b805f09e6)) (q (w 0x391e1938e4184b2 0x32ee65d8a230bc1 0xa7c15081b519a1 0x3926193894518a2) (w 0x35a2725c1fb0465 0x40c3f74e4d9af2 0x377c2ae4e4f8eda 0x19ae3358dfe9bbf))) (q (q (w 0x37fe7008281168d 0x31e21aac21506a9 0x2ae2728c9870882 0xcc0d14e5384f2) (w 0x2ae41328c789cab 0x1cec29e83c084cb 0x27fc39d4e578e82 0xd541e04e598e56)) (q (w 0x22444ff86d505fe 0x305c3da88430a7a 0x94459687a51a3a 0x21521aacab90472) (w 0x217a72dc7f513fe 0x30aa72ec7fb13fe 0x15ec6084c2b8a7a 0x397e42d885710aa)))) (q (q (q (w 0x1dca730cd590cb1 0x2a3a731ca7710fe 0x235c1074a8f8a7a 0x379e3bb8de691af) (w 0x36b2710c3231c41 0x37fc2de4e658766 0xe7c0214e6791fe 0x1ada04ac0950136)) (q (w 0x32321cfc68511d6 0x5846ab4c8d8792 0x33fe13e8cfe9aaf 0x32f21d5c4d50755) (w 0x17d445b4cbd816e 0xf062f883c09cd3 0x2d6a54bc4c3152d 0x13e42914b5b86da))) (q (q (w 0x7660b181d88a47 0x36c26b7c1671add 0x17d44ef4db182ca 0x26be0b289ae93bf) (w 0x12ea47fc2cd11fd 0x126417c44bb865e 0x11064c384408933 0x248a688c4ed1a21)) (q (w 0x134c2074923930e 0x377e2f58dde881f 0x2a5a2c5cdcb0b15 0xe6c5ad4a978b2a) (w 0x35be27e8d6e96b7 0x2eb26b5c4d51ad5 0x17cc57d44d389a6 0x21ce2f6887295f7)))))) (q (q (q (q (q (w 0xbda55dc4d51575 0x14f439d4bad852a 0x3b44094e6b8ab6 0x2822736c35f103a) (w 0x1e9430d4e6f83ea 0xa6e0c4829a8c37 0x39c61998e01193d 0x230a739ce650945)) (q (w 0x78273ac82b0446 0x8bc6354e7783de 0x350e1638d4298d7 0x27fc56b81050ef5) (w 0x161416185449cf3 0x16cc2ad855f0b0e 0x2c6c3b145458b5a 0x39ee616857b00fa))) (q (q (w 0x397c70c812d08fd 0x38de6538e3710aa 0x1d0c58dc07d1635 0x4b42e74e7d8e42) (w 0x1d72096c53d08fe 0x38da73fc73b1636 0x18c473d85ad1146 0x22442f486f50e0a)) (q (w 0x1cf458d875e9c6f 0x19c0474e379c6e 0x33c06582bb0586 0x3824533861501e2) (w 0x1cc403e82231122 0x20944098771105a 0x38dc3a988310f2a 0x1d8458d882e80cf)))) (q (q (q (w 0x19e033808f8e7e 0x40411c82fd18c9 0x38642b481cb01f6 0x18c4372844d041e) (w 0x17a438b89831222 0x15ec03e82230e32 0x1d0c3af87630e3e 0x35c46b440f188e2)) (q (w 0x3cc31880cf07e6 0x1f411185e91c12 0x1dc4398847308ea 0x1d4c3ca88251026) (w 0x19e047806701e2 0xbda078c15902b6 0x358c58682590d76 0x1f420387330e56))) (q (q (w 0x1a9c307815108a6 0xd3c14f40f39172 0x32469a825905ee 0x1cfc238871e8577) (w 0x544079807d089b 0x3ec08181010576 0x22e473e860f1c32 0x3ce078815902b6)) (q (w 0x183c0648e351c99 0x1cc403e88b91306 0x56c0ac80f101e6 0x2cd40fa8df081e3) (w 0x1272079c3271836 0x2c3627082bb87be 0x47c52989e713f6 0x26140798327096e))))) (q (q (q (q (w 0x183c70c8d689637 0x3cc6b4c0fb1172 0x35c6078815b130a 0x34d46f8ce070e55) (w 0x386473e8e078202 0x382645c860f1c9a 0x35c60ac815b1ae2 0x39f43078e071c31)) (q (w 0x96c62a4e079172 0x38662bb84a1093a 0x5640ad8e471c11 0x38ba078c0f11ae2) (w 0x34c53b4d71859a 0x38de2538a929c5f 0x2c045038a751156 0x40c3a087331cfe))) (q (q (w 0x260c53f8e7d00fa 0xbfc06488910e0a 0x2d140dd8b470542 0x261c73388710a2a) (w 0x3c40ad8159059a 0x2bbc6ff8e509c9b 0x5647268e0695df 0x3244e54dff82b6)) (q (w 0x37fc398807d1306 0x272e0ad80f1059a 0x78412b8ca51c91 0xc9c59a82f7162a) (w 0xb344e5815b1ad2 0x56c0ac8e0901e2 0x56c0ac8e089397 0x3c607889cb1ae2)))) (q (q (q (w 0x7544e5c2230e75 0x1f4111867c994b 0x14f436d83c09ad3 0x13a456f84848db7) (w 0x2a1c6248a669ae3 0x1dc42558a869893 0x20c441788231b12 0x12ac3b64d8985fe)) (q (w 0x103456e4dff8fde 0x2b7641e8cd90ff6 0x1e5c703c4711129 0x393668d8ccd1966) (w 0x219a1cfcc67073d 0x45256ec77f15ba 0x299c653411584ae 0x297c3b14c679142))) (q (q (w 0x297c3af4e6794ce 0x225465b8e671cfb 0x134408a813b01f6 0x13a42738adf08d6) (w 0xd6416382a51466 0x20fa733c8b90c1e 0x110c2724e1b9c36 0x19c0948443898a)) (q (w 0x7e40f7808f1cce 0xd6c16582330306 0x3412733c0f106b2 0x32cc3cb8e7f81a6) (w 0x8b47078c151a36 0xd6c38b86a31cce 0x3c41ac82c70596 0x20b4581877c9ccf)))))))))) (q (q (q (q (q (w 0x2c0c6f34e818ebe 0x31ac7078d1b0f2e 0xc8c192832100ce 0x3c445c8e670c1e) (w 0x3a0e03e8bbc9ccf 0x3a163a0883f0f02 0x1cf441d8e830ef9 0x377e1f88dde9d0f)) (q (w 0xc2427487510e8a 0x11ac632847108da 0x20fa744ca671892 0x3a243b187fd0f5a) (w 0x1fb46b588229d17 0x1eb441d48238e62 0x208c745875f0ff2 0x854726822d011e))) (q (q (w 0xd6c15282cb058e 0x1b5473380f106b2 0x1eb645c860f1122 0x2c64411c1b518f1) (w 0xb2c7264d6b86ba 0xcd46b58e4d854a 0x3c473380670662 0x10046b84d6b8f5a)) (q (w 0x39fc68d4c439886 0x1a8c62183311c4e 0xa946244c438e2e 0x8b456d835d1c36) (w 0xbfc45c860f1886 0xcc419a8cb29887 0x2b766c48c4315ba 0x2b7441d8e251d01)))) (q (q (q (w 0x183c3d68d6b18d6 0x1eb673380f11172 0x7bc51d811d00cd 0xd641ad82cb0466) (w 0x19a56ec7ad01e2 0x1e5a56ecadd064a 0x8b470e8d1b08e2 0xd641ad82a5058e)) (q (w 0x11c45874c4398d6 0x346c3da8797150e 0x310c17f83230642 0xc846594b0f98d6) (w 0x2c3c7068d6b8646 0x1eb40788add18d6 0x12e42038c5a95bb 0x1cf403e80670de6))) (q (q (w 0x19e431882d0ebe 0x310c19183211829 0x2b74431806718d6 0x377a033c7ad01e2) (w 0x1fb427484730612 0x11ac3a987951026 0xc266248a671d12 0x20c43b18e7b0da1)) (q (w 0xd6c15282150612 0x224437a86d506b2 0x3804411408f811e 0x3c4033835d1632) (w 0x393419a8e088613 0x19c0478309058e 0x129c4a9408f81e2 0x1e02184c2ff150e))))) (q (q (q (q (w 0x34c19886f394ee 0x20c43b187fd0f6a 0x22e430781f70612 0x1ff471787808613) (w 0x312456d88310ec6 0x28a41ae82a51c9a 0x183c62182ff0612 0x23c63580671172)) (q (w 0xcc4659430981e2 0x34c53b877f15b6 0x20bc3b087fb1c1a 0x3c40478c6b0612) (w 0x23e03388b90c1e 0x139c1f88cad1489 0x34c53b877d0972 0x20b443187f908e2))) (q (q (w 0x1eb4078808f0ebe 0x19c45c860f1122 0x340b48c6280cf 0x2d1459680070016) (w 0xb344c385a50642 0x70447f408f83ee 0x3463b416982fa 0x394c19e8c79000e)) (q (w 0x23c0fb89871632 0xb341ae8169172a 0x1572033c06701e2 0xc2629d85db163e) (w 0xc9c6a1882306b9 0x176e03380f106b2 0x1eb645c860f1a49 0x12dc411c4cf09c9)))) (q (q (q (w 0x25d42538822948b 0xc245228e0f081a 0x224454186d512b2 0x368c60b8c151bce) (w 0xcdc19c82150bb6 0x350c1ac835d064e 0x1782184c0f100ce 0x10222edc4e513ce)) (q (w 0x208e2ed84c30b3e 0x19c6a18d0906b5 0x58c3434add81e2 0x35454284a9009e) (w 0x39b44ba8493019a 0x11c42068d05020a 0x2a0c4ac87170d46 0x383c2a78a44819b))) (q (q (w 0x13e428f857d019a 0x28cc23888a1112a 0x305468d8c171bce 0xcdc19c8dfb1b46) (w 0xb2c56e82ff064e 0x19c6a18309054a 0x6d466940cd81e2 0xd74193833718f2)) (w 0x3341668987172a 0x19e07880671a86 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,770094),(16,62871522110316105037914252),(19,7674741838959682371724),(27,3122240455364105195389349438561857214248787978),(28,82209907541635740163252238),(30,954875282531164297),(51,73147908162443954744967215),(52,13651113095330943262770),(71,76171513983568989845381297),(72,136904499765393),(74,53198934889708114599313542),(87,127242468005662085500534803),(97,7121280982050149761170),(117,14362787991),(118,12618090910408166268998),(119,703177750891737809656326856727),(120,64684652616842363819245615),(121,76473708765663080484339866),(136,122407096840672632358789126),(137,7084400972808057208860),(138,7121285486198928941203),(139,12885680192),(147,119859250954395),(148,15302557905),(149,119859250946183),(150,7707632599821088315954114960007195),(157,56826155070416369027793036),(158,58337312416998296243748892),(162,117660630597718),(169,117660227911766),(175,80273610948643),(180,76171514204247570341306537),(181,94018043199622),(182,98416089710726),(183,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(188,99515601338502),(195,194621209362531),(203,16309092398),(204,10846928735012546469894),(205,10847144907794660253719),(206,747804643539490373091471999016),(208,1103507267595632840),(209,11275657350),(210,14765719755),(226,136905573990569),(236,247606446115881703097323814922),(237,10994736881380184383498),(239,12483657899),(240,11544125578),(282,12886352016),(283,3023159),(292,14757656497436332810258),(293,11289920813158069854226),(294,282270278373146871828672757766),(303,1292559484488859662),(304,1089973376620331187),(305,1089971177462849682),(306,8929061902373466046632),(324,1378133375638200343),(325,1121502422705283232),(333,828762948696719399),(349,120960977617105),(354,2028399433919380983149711151349784),(362,75264635255001721431572660),(369,7505387856700126030729720984199195),(377,842270998262898835),(389,11585037196439035723823),(399,2515266397298923014271456770277404),(426,2810224681546904050134610706679281257083027503),(435,30226318708690562383929350),(445,1468220762355195910),(455,4237642504136466479389822913818292476390613026),(457,1094495120404390089),(463,614062390369869467383799406648),(469,1558304301049856011),(470,1486237360156401674),(477,1630361895557636173),(480,1657391190574424112),(483,136903627743435),(487,125359158403281),(494,972895731106586827),(496,125359158419656),(500,136352328261805),(509,125358554357905),(513,13758603409),(516,139104597016753),(517,156546505898354161178027518096747805097990),(519,465523393786755840861655188370248951742470),(524,8412683687543608770707),(543,8966144560948835467414),(544,9298280542510085734567),(545,959370085461631116),(550,1116971878398484496),(552,1121529362753708233),(561,940909693458729988911014944828),(572,1121521666105204940),(575,14020088512500852416604),(580,9187568545176204550346),(581,111829881506892948152139803),(588,8154375214670621786268),(600,247616118703174372530829410332),(605,9335142492817742848157),(614,1139536064882999453),(615,9335169527061367455961),(617,34760233285634986286137366),(631,52174511276858908223245567086349860904),(632,136355885244595),(633,227),(657,297137347494716228791800496162),(659,16644907208),(660,16644907176),(661,15638003880),(663,517286689427102108695301729244003095109658),(673,103366643826860),(674,4193041014238048305398968373240165719806779409),(677,16913375436),(678,16913375404),(679,15906472108),(708,2434178864865468816027776591470626),(709,511805950012342414503419243233543486767170),(710,13724936103172250435636),(715,1139544311555596466),(719,1117027414004367540),(720,623997043402050974995499638963),(721,1135043461982617780),(736,1121523865061097589),(749,76473708765677923958423712),(756,28992077918),(763,14351864145614343323654),(764,1697955469567909910),(765,14499438098204019736582),(766,14647012050793696149510),(767,14315123789751604543522),(768,2312442300355490579888528234397714),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,2535566150758210876561710335107098),(773,2454436512343604176851522820448278),(774,864792845495984296),(775,3514655),(776,3547451),(777,1121530462936432840),(779,3481873),(780,3514641),(781,76472970675220451356410024),(782,14499591230488700059682),(783,3449113),(784,3514649),(785,3416349),(786,3547421),(787,3383583),(791,9187573042176412975271),(792,3547423),(793,12212194965348715659298),(794,14794739135668052885538),(795,3187043),(796,10884029392041627942946),(797,3186987),(798,120960977158283),(799,14942313105852063088706),(801,10884029409635961733186),(802,80273610948675),(804,1026942225236984008),(807,3468204084480583057422),(809,3547439),(810,282280554095039643588122443794),(811,1666430276136091730),(813,1121515066820534441),(814,9298276038910592090206),(815,2454436512343604176850971588214801),(818,3547447),(819,10738180177),(820,2454426606405180004670481329676302),(821,623996740063539192896611401775),(825,14020088512500852293692),(827,80273610948709),(830,32340979549718945017839630),(832,1292603466162044976),(833,3547457),(834,80273610948710),(836,1089951383434608754),(837,12433555911827564068930),(838,702641815480746012),(839,15052993570294320398402),(842,1139547610224918688),(845,30226244908203468663570448),(847,112163608854574),(848,2842967),(849,3449175),(850,2941271),(851,3514711),(853,2842945),(854,3468240117676453863438),(856,3514715),(858,1139547611231568050),(859,1116972981198831736),(860,80273610948714),(861,136355885326525),(862,282281160218219465731658104847),(863,282281160255261575416230772770),(864,125358889951436),(866,3449191),(867,1950089428668301334),(868,1121523863249158325),(869,3023211),(870,2973999),(872,113643749955257344492765209),(873,15906513073),(877,38690238458680946675400752),(878,157236001693722),(880,13688047119174080364604),(881,35063091988392191935791142),(882,3449203),(889,86447493964088853504942102),(892,1558314196654506013),(893,122408203798455938494070850),(896,1950089428668399638),(897,235851082842137),(899,114362766901263),(900,11585118278274758623261),(904,576512433712496688),(905,3383667),(906,114362498007115),(907,28186771550),(908,28455207006),(909,623997044361322215168565248160),(910,16376553682),(914,931042135182645055383241498685),(915,1072111691360620170398830813226),(923,810742502202146832),(931,80273610948632),(947,14161469587),(948,58337496888945382551404692),(961,9298280542513306992820),(962,80274080784430),(964,601707171482019217629267410998),(966,837749804301860922),(968,1020137855972980806358955425840),(969,1368201),(971,963869287847886934),(973,981864992377716826),(975,133605831188693),(976,125903880405126),(978,1026919683100868776),(980,9003105606939157643476),(982,8043483048054287196174),(984,70374582861849),(986,1135006073687965820),(1041,76473708765660331235483808),(1076,28455182430),(1077,139104597278924),(1078,12886081585),(1079,196819561537603),(1080,76171514204247570609791144),(1081,563008783602286640),(1082,1360113478899417105),(1083,3383655),(1084,2629919),(1085,16624574905800796888285198),(1086,1396163716999209010),(1087,157236270161942),(1088,103366643826715),(1089,3449209),(1090,4464575984982204809263),(1091,3088753),(1092,316949224343141665562605830158),(1093,3383599),(1094,1693419988130259032),(1095,119859250511899),(1096,27717009502),(1097,38690090808156164995727385),(1098,4722911482202540408888),(1099,316949223900487379383126261798),(1100,4464634540025912688710),(1101,3383611),(1102,3481959),(1103,38689869460746878073749542),(1104,4722911475605470642232),(1105,544999333499224152),(1106,9335016373882610393174),(1107,76171514204269013838266580),(1108,316950433453550335714759475250),(1109,136904500256972),(1110,4722911475055714762800),(1111,11142297321521979711530),(1112,66527299117113),(1113,14351864157160289263626),(1114,1094478076094898346),(1115,1441222253865271343),(1116,28723642462),(1117,136904500256977),(1118,3468199578132176617486),(1119,157236270161934),(1120,584376614398814023617080320139),(1121,11142315338119512449038),(1122,1094477525801844870),(1123,11437526296992653131814),(1124,9298276039463032791218),(1125,14020088512500382261301),(1126,1657391190573965353),(1127,13423141001),(1128,118211527385238),(1129,38690090826179911568785456),(1130,37783396456964790304571440),(1131,3468204084480851525646),(1132,13651113095329869389874),(1133,9003105606937009922230),(1134,139104596893867),(1135,38688024574646132289126426),(1136,1891538234929102862),(1137,995401079087382592),(1138,1026941676017680538),(1139,950362888019001491),(1140,963850593868234838),(1141,4722911475055714828344),(1142,3449143),(1143,3121473),(1144,3383643),(1145,1139516819134120076),(1146,3416379),(1147,2580767),(1148,1134987379708313724),(1149,864771402066083904),(1150,76169447916704787734986908),(1151,76171514204269011489185972),(1152,2028448957264014187371642338213922),(1153,125359158419665),(1154,139103523504288),(1155,139103523545288),(1156,1139531664957218976),(1157,133605831123122),(1158,139102919434394),(1159,1139536064748454042),(1160,3481903),(1161,1914056233065955342),(1162,1445681871819423758),(1163,1860013037537509390),(1164,1396217593001721878),(1165,8412706209940530413771),(1166,138552827412575),(1167,111225898257474144967196711),(1168,3383607),(1169,9298280542510085726375),(1170,9298248970029465772060),(1171,199018786103370),(1172,1292563883072208918),(1173,16980418780),(1174,2810143),(1175,3468384250458057949206),(1176,3383639),(1177,139104060121269),(1178,4722789847075960176654),(1179,38689426680315922522431502),(1180,105560834596928),(1181,1544761063621574670),(1182,13651108587333000773682),(1183,1139536064883155144),(1184,3416445),(1185,1121530459983323305),(1186,16980418748),(1187,1139547611231617208),(1188,869297544769192109),(1189,133606032556210),(1190,1139516821147631770),(1191,986407080079573139),(1192,824241204979908742),(1193,14765531281),(1194,18136064257745605194104854),(1195,1139547611231699122),(1196,3416411),(1197,4464359791306752598030),(1198,1139547611231748312),(1199,16644571265),(1200,119860391837834),(1201,136904768676024),(1202,14362075182),(1203,15369683039),(1204,14631485535),(1205,120960977617035),(1206,1089990963436904531),(1207,1134992872366907451),(1208,563001634830286877),(1209,837755299443515453),(1210,104575551798932480008347677),(1211,1134992875118403645),(1212,136354072559711),(1213,1612355193964904486),(1214,136353804124255),(1215,38689094508318756245258257),(1216,16309330130),(1217,70375052591118),(1218,106115422937269),(1219,16711983288),(1220,3481969),(1221,3383659),(1222,37783396492995787353686090),(1223,309521583775455566025487679544),(1224,94905289007684416478355482),(1225,136351858475181),(1226,11806492703664302841873),(1227,255044362479333145473217339406),(1228,38689611192788807533772814),(1229,981884780365078567),(1230,316950433269051380226706604074),(1231,1670905837747241040),(1232,103366643761203),(1233,103366642786347),(1234,102816753819802),(1235,316950433453554850310979813432),(1236,76169411027718040785748122),(1237,38688024574646132423393306),(1238,1094477526070411402),(1239,2028404386284037923462673126735878),(1240,2028404384168011861222355525255174),(1241,2170465435547780508135207559380998),(1242,3416435),(1243,1121530463271714984),(1244,1116998267818156087),(1245,1630414672786972770),(1246,963817603619823671),(1247,75263602093181566812913712),(1248,13651153631026661179442),(1249,125359024177312),(1250,32340979549720044529565710),(1251,963836846482661433),(1252,136352327213111),(1253,79171951140911),(1254,824256599552082054),(1255,9335173998771600531624),(1256,15975844238212045660198),(1257,8043483046404751335483),(1258,13208332681418425950255),(1259,3121467),(1260,11806492734451232464944),(1261,13872496535615719538744),(1262,4722834901215719391280),(1263,4464598511226678870063),(1264,6490997537324055928356931486883896),(1265,139104932503731),(1266,9335079442422691348680),(1267,1117027414004408500),(1268,990912328639144083),(1269,1139544311555612853),(1270,3481963),(1271,309517654766519280688571850778),(1272,76473708765686722736128212),(1273,702640709861343247),(1274,32644945066126123295170586),(1275,3416427),(1276,139104060145781),(1277,1103514963975757970),(1278,139102986403949),(1279,38689574254271261716135983),(1280,102816283836554),(1281,65591900464948588764602508),(1282,1139544860908855483),(1283,1711436585058926652),(1284,1026919682631098536),(1285,1026938926634991766),(1286,7084252354570109820987),(1287,14430052502),(1288,118211594076295),(1289,100617260548230),(1290,7084387452663326171179),(1291,1657393389530382384),(1292,116562259869760),(1293,972895731106144403),(1294,118761685926097),(1295,1026942225773961431),(1296,118761685926048),(1297,8412710711340798935190),(1298,114362766647431),(1299,120410617782426),(1300,106115020226720),(1301,1094495120471548105),(1302,9150454358654328406176),(1303,972895730300936330),(1304,14497194144),(1305,136353804820640),(1306,76472970796834135580672172),(1307,1094477526070542490),(1308,869298094457823392),(1309,869297544030929050),(1310,106115221528736),(1311,14765596832),(1312,8929206035155875692742),(1313,1139547611231781084),(1315,118761685434503),(1316,1121530462131003561),(1317,1094477526070509718),(1318,1094495120471548054),(1319,1116992769119412278),(1320,1094498968963555482),(1321,139104597270716),(1322,118211594494102),(1323,819734300642893839),(1324,100065222246415),(1325,8154384215269987958920),(1326,851278746333962378),(1327,157236001456153),(1328,1094498968359362743),(1329,2842911),(1330,120960037953681),(1331,4612231017210527285304),(1332,4722789871818260496410),(1333,1292566082363932698),(1334,136903627784342),(1335,3468240117676453838862),(1336,14630510638),(1337,1630371791766306890),(1338,563008784273490000),(1339,1288081174434127894),(1340,1099011914909311159),(1341,102815746965565),(1342,5111707005503254189253835098546201),(1343,70375052623894),(1344,11879637126),(1345,27918336094),(1346,4722789854223926640666),(1347,4612231017210527318076),(1348,4722929496601922355260),(1349,576512435457318934),(1350,986403780672577675),(1351,4722929496601922355292),(1352,136351656190009),(1353,14765719633),(1354,9335174022963339559112),(1355,139104530112716),(1356,4722789853673566847002),(1357,316949224343231763948600229968),(1358,114852675792881974466011165),(1359,4722789852024635015190),(1360,38690090763120168722120729),(1361,65893393987040003142942866),(1362,118761685926023),(1363,11806492703664504242205),(1364,106113609965617),(1365,118211594469465),(1366,109413756493959),(1367,1121523865061089449),(1368,1121530462936424648),(1369,136903963369680),(1370,14765654105),(1371,9298276040561604878514),(1372,101167352135848),(1373,4929100957977402257311998371430447),(1374,9150575970139932065992),(1375,9335169527061367455956),(1376,14161502355),(1377,15906570445),(1378,103366643630131),(1379,1612355193965133894),(1380,869295345343209638),(1381,950360688727310483),(1382,38690238436163498361454640),(1383,123617277192009961460531234),(1384,15638003879),(1385,9298276039463033012434),(1386,309521583849251543470790049826),(1387,4722789854223926706202),(1388,11585118260682304167978),(1389,106114483200145),(1391,14295892128),(1392,869297544366366874),(1393,1139544861982884040),(1394,282280554095039643588122443803),(1395,1441187618577834009),(1396,1441220608355999797),(1397,101167352135815),(1398,117269494144196338226946082),(1399,41875732786448054575388451247045927056),(1400,9664208945),(1401,14020102025498824892508),(1402,21542994014),(1403,114362766442567),(1404,4611978784841981575194),(1405,544987236320862256),(1406,119861331779735),(1407,4929066279031579845472555744329754),(1408,133055605555405),(1409,1288079527045734425),(1410,125359158263965),(1411,1139540462862344379),(1412,828762948696940713),(1413,157240565358617),(1414,120960977666258),(1416,1026939476256555165),(1417,63145348290971402350547985950191345693),(1418,869297544769151130),(1419,5517293305408403032455648127361038),(1420,869295894427861136),(1421,626472622208429063762303475895),(1422,864795043109757072),(1424,120960976576587),(1425,563001634830377008),(1426,3039579),(1427,1121521666239242385),(1428,118211594018951),(1429,1139544311555875029),(1430,6789212565475876470904),(1431,122105197422654854925770786),(1432,15906472107),(1433,1139513522008572042),(1434,1139516821147566234),(1435,1089975025887764626),(1436,8929066404872709161106),(1437,8412683688093364576391),(1438,1855553419583356976),(1439,8929215044004330766538),(1440,846779546229678251),(1441,1089990971021205705),(1443,1121502422705299632),(1444,8929061901822569136274),(1445,1441253594174595120),(1446,76171514204269013838307544),(1447,11806492736650255753272),(1448,1441220604597854256),(1449,51681409073199),(1450,1139547609687875765),(1451,8929070911221921120426),(1452,102816485294234),(1453,1135044011537080521),(1454,222852179429249994760906686470),(1455,4722888963654916227154),(1456,842273746773524627),(1457,1121529912375042229),(1458,1135041812513849533),(1459,819754099772031030),(1460,76171514204266814009671880),(1461,1094498968963268755),(1462,139104597278893),(1463,1288081174165667865),(1464,130306826453197),(1465,1094478076094898330),(1466,1121529911972421813),(1467,133605831155925),(1468,869297544769175725),(1469,1094477526137757873),(1470,100065692762251),(1471,1139540462862295197),(1472,14362787863),(1473,139104932790485),(1474,1089992070801309901),(1475,981904030141407378),(1476,8929206035155875692745),(1477,1089990971088363721),(1478,15089887047994768236578),(1479,930969599633468175430514532391),(1480,157236001693710),(1481,12765709912188457246749),(1482,1121502422705299616),(1483,1139544860908757171),(1484,1026942225639629000),(1485,120960977551507),(1486,1094493471136735379),(1487,1121529913046376658),(1488,73753441132041179422449815),(1489,1099011914372661460),(1490,851282596369686674),(1491,1026942225236975816),(1492,1139547607540342956),(1493,1139531665762771132),(1494,6936818046562217443479),(1495,9335169527058145902764),(1496,869295895300276381),(1497,12618090910408166268950),(1498,139102986313901),(1499,1094493471136882835),(1500,819735406262214710),(1501,103366643761299),(1502,157236269916174),(1503,37782879880552540019073050),(1504,968388282651123847),(1505,9335079442422691332250),(1506,55617339787116352303915022),(1507,1103514961828012178),(1508,1052281678337774491418489511983),(1509,14831837208),(1510,38688024552122086167093270),(1511,98416425255046),(1512,1094498968963571890),(1513,73450582456316567458594962),(1514,16616688737389691836617105506075492358),(1515,35063091929836597465554958),(1516,118211795402887),(1517,8929061901821495361670),(1518,2089335797133173826439968242941962),(1519,13651113095330943262802),(1520,837748699420827695),(1521,16309174450),(1522,15369437304),(1523,1878064824006098994),(1524,4722789847626051567654),(1525,11437499272096421175334),(1526,29922832695026112912244742),(1527,128107534688406),(1528,9187577545776375972001),(1529,134706416558269),(1530,8929061901821495361679),(1531,599229175598864247485581377675),(1532,120410080493661),(1533,15906472113),(1534,9335151491769251102904),(1535,1089992620221554834),(1536,1026942225572167837),(1537,1860017436120891414),(1538,4783645972654636619433760449874160146444328970),(1539,1139531665762648237),(1540,1139547610224992416),(1541,1121521666306547872),(1542,136904500281504),(1543,4787213223945863495938016134922379),(1544,14020102025498824892476),(1545,119311374540934),(1546,1089970077414260850),(1547,837768498281513018),(1548,133055739748507),(1549,9335169527061367193780),(1550,864790096045736000),(1551,102816753819818),(1552,76473487157030168680571050),(1553,995415378779332754),(1554,139104596877450),(1555,923341288442667156),(1556,73146948904731627220058258),(1557,1089939837421527149),(1558,9298248963432396005392),(1559,8929205985121787617370),(1560,73146911988722732079726738),(1561,9335174031207529062573),(1562,1139547611231781052),(1563,819718361281486902),(1564,435806883542358030672054009992),(1565,869297544769216672),(1566,139104597016748),(1567,869297544567799968),(1568,1135028616763613340),(1570,1121502421899878560),(1571,1139514072234369196),(1573,972895731106365586),(1574,136905573728423),(1575,13577348633185682464815),(1576,1139516821147680944),(1577,1139540463399272636),(1578,914332989407846546),(1579,9335174003719671251113),(1580,972891881607495824),(1581,990912328639144093),(1582,75264044968212307621019794),(1583,13355929156955920621615),(1584,9187347846252058771629),(1585,1121502422369714342),(1586,1116994968142667834),(1587,623996737923559247210774986808),(1588,1121523865061171383),(1589,869295344739156113),(1590,9150449800622499168281),(1591,134704335896755),(1592,7969930294126457864256),(1593,1103483076057931942),(1594,75263602232830543892242582),(1596,8929061902373466046630),(1597,1139544860439052460),(1598,1121514518809747640),(1599,918845935957803149),(1600,819740898048262171),(1601,7121262966551994310710),(1602,1026941122302419098),(1603,1026941675883913376),(1604,1026938926500774048),(1605,9150454358104572559533),(1606,14832722075),(1607,9298276039463032750258),(1608,102265051635847),(1609,102258474147863),(1610,102266795671575),(1611,60755865077534504210538554),(1612,13208386729564038815782),(1613,18112901908010467452966108524538298402),(1614,9150454358654328373421),(1615,869298094457921712),(1616,101167351849095),(1617,109417084698887048829337642),(1618,648550785223090219),(1619,138555109113961),(1620,14462490573459618586630),(1621,114852565094406981989916701),(1622,136355683123305),(1623,16643866729),(1624,626471412470831097305934168220),(1625,1116991675178483832),(1626,9298122849998177460310),(1627,9298249001915302977622),(1628,1094498968359288949),(1629,42041866003511565813735943893478178966),(1630,103366643605651),(1631,1139540462795235515),(1632,76171477315281164759933111),(1633,76171477315263022818058418),(1634,13651113095330339184727),(1635,106115490054289),(1636,117661100073106),(1637,1135043461781430389),(1638,76171477310752275358351477),(1639,124806650757288),(1640,8412557571359201657000),(1642,1135041812513841332),(1643,309519770386726142432055361586),(1644,9150566931049000927325),(1645,9187568541327712297144),(1646,9187505490383374778571),(1647,9150404784419448447030),(1648,9150675031733708955702),(1649,136903225057464),(1650,12618090910408166268953),(1651,1117010367546597430),(1652,623997044472097261801946415304),(1653,13872528070710125191224),(1654,1099011914909573335),(1655,1094495120471548039),(1656,15089733908563463725062),(1657,1094498968963571829),(1658,68915671624569631903293594),(1659,68915893003520062491336849),(1660,1094477526137757831),(1661,68915671629080378624761991),(1662,1121515614361501830),(1663,16980058293),(1664,76473708765672976156090523),(1665,102816283967549),(1666,103367622207080622914215958),(1667,936859786657513607),(1668,9335169527058145902769),(1669,2028374673607142817089751238328326),(1670,120410617364555),(1671,968375087236694151),(1672,309521584070621490001866096687),(1673,11437499272096421175318),(1674,626466575550026989830371754123),(1675,14362075160),(1676,14630510616),(1677,98967590600728),(1678,98967590600810),(1679,76473745663672971553325268),(1680,76171292622637906039029932),(1681,119857236893723),(1682,10552519480648845975566),(1683,15385287152004944511023),(1684,1139547611231748280),(1685,1139516821147631786),(1686,1139544861982597307),(1687,14361747479),(1688,837769589873303595),(1689,837755298705260571),(1690,117660226895895),(1691,6845554711),(1692,30239724199959),(1693,3948013091778749390865),(1694,837748699420811279),(1695,1026919682631073894),(1696,98967590600806),(1697,1139516820879220896),(1698,66527299051575),(1699,56220363697743739476115503),(1700,79171951124495),(1701,648550785088839695),(1702,1116992771199459367),(1703,1396163716999208998),(1704,3367548648892260790728930442054176270729756678),(1705,1441222253865304111),(1706,11806492703664571342873),(1707,1819518574713471015),(1708,14942159963120948363279),(1709,16711983320),(1710,584376614251204040031361687691),(1711,105565532856492),(1712,13356005718149585920047),(1713,1099011913835569335),(1714,972895731106341011),(1715,869298093786661009),(1716,3947873480190233624593),(1717,9150454359204419666040),(1718,6863017558368784269427),(1719,37783396502000237560561704),(1720,1117010369292337312),(1721,411078048925814595148352666896638757109794),(1722,1914089222441812010),(1723,14351864159359312551942),(1724,963872585308356635),(1725,563008783870836778),(1726,14496825489),(1727,1026939473034977425),(1728,38689869460746878073782314),(1729,103916131229862),(1730,8966135553199758000274),(1731,11437945196079495962662),(1733,1116971880478531599),(1734,1121529912375124149),(1735,1121521662279524497),(1736,73146948904729977818603692),(1737,1139547610225017048),(1738,86446239720610825192726550),(1739,125359091286228),(1740,921139219441970303187357696050),(1741,139103053725791),(1742,1139547611231649980),(1743,38689869402176441069002778),(1744,1693419988130259000),(1746,563001634830377007),(1747,1121521666306441376),(1748,1121521665501135008),(1749,963817602948653095),(1750,828762946549137542),(1751,174245343079428345645767602044337928880162),(1752,247607957310063223079140941863),(1753,1121521666239242397),(1754,1711489362825142332),(1755,1121521666373189789),(1756,1121521665500774557),(1757,4125806661722910743014263376384913609589063714),(1758,139104933011634),(1759,529894556587544706431093981231),(1760,981870491076804751),(1761,9335151504965135564988),(1762,950361788171845811),(1763,136904768684089),(1764,6604510890821396422682),(1765,1693423836756484184),(1766,6491118844266153752437046743785486),(1767,91276150149420264703877134),(1768,981902378725490711),(1769,119857237680263),(1770,8707655931444491026493),(1771,1139547609419653304),(1772,3948013095078022471697),(1773,136351925076011),(1774,544987236320862255),(1776,62870046285209169762017416),(1777,1094478076094881946),(1778,74960116241692341310070841),(1779,810742502202245148),(1780,1139540462795194525),(1781,93698687838172068329078806),(1782,1026919682966642856),(1783,108203104088588605979025455),(1784,56220363850885918217330710),(1785,86446239720610825998417967),(1786,13873068506513700372536),(1787,113648177466575609580175416),(1788,1139535513248047272),(1790,139104597057717),(1791,8043618171438351753274),(1792,12148154512),(1793,6862891436129948917787),(1794,869297544030847121),(1795,38690090862203210962501657),(1797,55617339787116352303915025),(1798,74960522106096806716907640),(1799,981883686357368922),(1800,136347495620631),(1801,1117012566838542363),(1802,626455997486016870419141066920),(1803,10552186176340115013647),(1804,601707171519056836361146785948),(1806,5111781311526360184714158991409208),(1807,8929075414271926919334),(1808,7121285486748886106257),(1809,1135026965348057115),(1812,626472924476817994559859818664),(1813,1139547611231355048),(1814,8966081492959718727814),(1816,4243161012903638163478),(1817,8965959893569615552647),(1818,9298253493974487982230),(1819,14496276561),(1820,1135009369000632363),(1821,972895729294164115),(1822,1116958686003912803),(1823,8412539555310954938518),(1824,9335146982121974227127),(1825,76473745663672971553079447),(1826,869298094525046962),(1827,1139544309341053111),(1828,76471679376112044857458838),(1829,130304007536784),(1831,981886983817609243),(1832,76171514204243722117767348),(1833,851281496925184168),(1834,13356040359),(1835,911200036553914424471782293520),(1836,460557220666457443136086335504),(1837,56219773437981969334288431),(1838,614074479259067663112592572463),(1839,114857251112344407899947068),(1840,11326598124673876246543),(1841,10552519480648845975574),(1842,8080588236176491692166),(1844,175926222979119),(1845,111226488643368591183708176),(1847,1067478468093370536),(1848,1139516820879220880),(1849,66499000581471836478521478),(1850,91281794974710057079545870),(1851,11879669898),(1852,386275981351664060314912440367),(1854,1288162541986045978),(1857,1288079524361379857),(1858,86447494243329625943932975),(1859,86447125308448151752818735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542921,get4 s2542921 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542921 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3482066c0f11471 0x35612c88b503de 0x6741dc83650c85 0x75450b8d610a6e) (w 0x161468e819d8a7a 0x13e429085170a3e 0x22544c4891113da 0x305c23888691142)) (q (w 0x1ed465987971a36 0xc2616382a5050a 0x148428f83f31201 0x151443985870b0a) (w 0x319439587f70da2 0x1ff43f887eb0f16 0x1b543f6874d0ff6 0x672254c8910dea))) (q (q (w 0x148428b851f0b0a 0x228444a8dcb194e 0x27dc44886f50daa 0x148638c89111506) (w 0x13a43b183f110e5 0x190e290846b08e2 0x216429e891f1ac1 0x7545f4864310ce)) (q (w 0x2a0c4fb88910daa 0x1a1e23888ea8c87 0x190c42f875d10aa 0x20ac29e83c08c87) (w 0x190c418882f1052 0x1afa321c8910daa 0x358446688cb09ee 0xa1432146bf8a7a)))) (q (q (q (w 0x78c11684a90c87 0xa9406a82150612 0x334078835b06b2 0x1b6c3fb40cd80ce) (w 0x11c42a240d58ffa 0x206c3ae86d50dea 0x27fc44888610f4e 0x36fc72d851701aa)) (q (w 0x31ac72c8e5d042a 0x6d4564823901e2 0xbfc033834d16f6 0x3c41aa40d5819a) (w 0x7dc1a68b7b01aa 0x348206ac067019a 0x1fd2184c2590646 0x1ff43fd82a511aa))) (q (q (w 0xc243f68c650fee 0x33407880d506ba 0xa9445044a980ce 0x5cc1dd863e8a8b) (w 0x161c2c28d6f140e 0x2a0c44a870513ee 0x151428b851f1122 0x31940f184a9043a)) (q (w 0x1fac3c58c170fee 0x1fb43fd87fd0fe2 0xb2c1528a2905fe 0x3c406a835d0612) (w 0x190a254c067019a 0x3541ae84a9054a 0x1a1c35f454581e2 0x1cc4391871f0e76))))) (q (q (q (q (w 0x27dc44887050daa 0x13dc32a46439506 0xbac6b088cb0156 0x1a1e29e89ff03aa) (w 0x2b5431f84af1539 0x161445081730a3e 0x1d7436884710b0e 0x1e9c40d8845027a)) (q (w 0x1bd432186871056 0x27dc47a88910e0a 0xcd4335413d9506 0x12be18482cb1966) (w 0x27fc175826d15c9 0x218471c87630da2 0x12bc09e88511062 0xa14111821d0432))) (q (q (w 0xa9451482ff0ac2 0x23d444886f50596 0x3c41ae83091506 0x12a42a28067019a) (w 0x280c01040cd81aa 0x1aec3d4402189d2 0x2ddc1b98a3f096e 0x35627989051466)) (q (w 0x4f64ff8e791071 0xd64033817f01a9 0x35607880cd0596 0x22d41ad81ef1c29) (w 0x1d32184cd43064e 0xa943f687fb1c0e 0xc241ad84090af2 0x3341ac806701aa)))) (q (q (q (w 0x341cf44a981e2 0x363cb80070016 0x241423588951b15 0x1bd44888df51186) (w 0x3411688910e32 0x14142bc8215054a 0x350c06a835b0812 0x12a407880cd06b2)) (q (w 0x1aec4728e0e801b 0x15c407d81050a0a 0x27fc0ea8239150a 0x37e460b8d1d1bce) (w 0x3417f83370672 0x3c46a180d50612 0x20da006c067019a 0x139a033c779020a))) (q (q (w 0x221c44640cd896e 0x13b44ce40d58782 0x20b441588290a7a 0x5b2078ccb71062) (w 0x4124439f84ae 0x22846338cac8003 0x12a62bd87628493 0x397a257c10114bd)) (q (w 0x16ba28fc85b061e 0x12ac492438f871e 0x173c61785d30b9e 0x190e006801c8a8b) (w 0x19ae53a8e37140d 0x15621fac3f50c7d 0x262417f8a070cce 0x1bdc37e835b1282)))))) (q (q (q (q (q (w 0x14f446a85b3042a 0x35245e246678a2e 0x224436a855b0a7a 0x1b6e705873e8da3) (w 0x395a443ce0b0e71 0x1b6c44388a19c16 0x232e0ad88910daa 0x239610a8353003a)) (q (w 0x1b4429e8c6b1a39 0x224436a85170782 0x1ed463588a09203 0x224436a82151202) (w 0xc8c19082ff1cbe 0x2286448870506b2 0x22846b58c6b0db5 0x228610a88e506b2))) (q (q (w 0x28842338c191759 0x11ac27484e507c6 0xa9432188e50492 0x287c41e4901869a) (w 0xfc45de84e709d2 0x22e4439807d0c1e 0x217c3bf8e0d0e7e 0xd34480884f10ce)) (q (w 0x190c47282151142 0x13c13781d89143 0x14d42e785af0356 0x2504441850f0a66) (w 0x1b5c36c88771316 0x13b42bd855b0daa 0x1f2c3e485170a7a 0x1f0c3e687cf0f8e)))) (q (q (q (w 0x214c54788468daf 0x12e45a183731996 0x13a427284a7098a 0x31c61349019462) (w 0x213c0f78373022a 0x11dc23d82491c3a 0xb1c165890108d6 0x22841928359054a)) (q (w 0x190c10a88e50dae 0x304439d411585b6 0x56c1118741185a 0x228644887051196) (w 0x22840ad82230e7d 0x2286465835705fe 0x1de403e812d029d 0x145c2d388550e72))) (q (q (w 0x30ac2d7412d995a 0x1bd436a812d0ab6 0x22e430788910e0a 0x143c00f8366825b) (w 0x157c1f98ac70b4f 0x1d04276847508e6 0x218442d8763194e 0x1b54096886510a2)) (q (w 0x4b638b86c51122 0x88c39c8c2d19d5 0x224412486f5025a 0xa94224815902b6) (w 0x33c434c83ac825b 0x29cc1f981d7032a 0x83c108814f177a 0x27dc488860f10e6))))) (q (q (q (q (w 0x1c6445c822300fa 0x13b43bf873f1506 0x216442f815902b6 0x218c3d7881f10ce) (w 0x45432188a1025a 0x34746668a88825b 0xbfc19182cb0f6a 0x4b4514835b06ba)) (q (w 0x330a08ac01d022a 0x88c39c412d84b2 0x4560968114832b 0x14f45038bf90a89) (w 0xd74450801c8a8b 0x31e40da82649143 0x232c0be8e529197 0x228645088e506b2))) (q (q (w 0x147e3fa851f0ef1 0xeb2349c69306f5 0x45445048e5890e 0x24060ac89009143) (w 0x564335830f1249 0x1fe42ac83f109d2 0x1b542bd8c2b10ba 0x16bc124846b0e0a)) (q (w 0x29da48fc8910dea 0xdd449284670192 0x1ff42768ac71202 0x16bc48f886510c2) (w 0x17a431886430a2e 0x1c5c36288910dea 0xa9408a824908d6 0x240428f491f9142)))) (q (q (q (w 0x247c23588910e0a 0xa9408a86430492 0x147e08a865d1142 0x174c2bc8ced1bfd) (w 0x5545f0465d8b9e 0xd5c17f86870cba 0x233410a821906ba 0x1a1e2b0853d0782)) (q (w 0xa840ac80c90de5 0x83417f818906b2 0x1bce31886530e4e 0x88c1ae815b0e81) (w 0x38e437988a1842a 0x56c36846f38ffa 0x1b04264833c8da3 0xd6427484e703ee))) (q (q (w 0x8542af83f10da2 0x272c36848cd908e 0x5f41aa46d182b6 0xd641ae81f7119a) (w 0xa1437986870da2 0x17a4308851709e6 0x27dc44887050daa 0x454321801d1506)) (q (w 0xc3439343558a3e 0x85400e81d50d7e 0x1de2186c7a30ac2 0x33b441b84ab02b2) (w 0xbfc50385cf0af2 0x1c14186835d06ae 0x17a4448898913da 0x1fd442a88690a7a))))))) (q (q (q (q (q (q (w 0x13cc321835510b6 0x20da186c51f022a 0x2a7425585cf19e6 0x7543934355861e) (w 0x13a2368c01d0d0f 0x23ac2af846b07e2 0x1bce44886d50a2e 0x11d423981710339)) (q (w 0x21543ad85210d7e 0x1e8c420885b0fea 0x1b5438289f70de6 0x17a44488a830ca6) (w 0x158408a8285003a 0xd4c10a82a50a3e 0x2e842324171861a 0x1fbc37c8407033b))) (q (q (w 0x220c2d7857919da 0x11ac36a86d911e2 0x145c15288d50782 0x12b42e645218a7a) (w 0xfcc1fa44ad8b0a 0x40c1d4849087e7 0x11d4676868f0fde 0x16bc2d985790b96)) (q (w 0x1b5436c88f11106 0x5cc30383f30ab2 0x1fac3f8853d0632 0x197429082290f16) (w 0x564395876d095a 0x14f428b82a502b6 0xb1c60b81e30e9a 0xcd432e43a98596)))) (q (q (q (w 0x190c1d4835b05fe 0x14f40b8851f09e6 0xc3416582c7182e 0xfcc0b943a9822a) (w 0x13a40ad872b0452 0xfc42c2858708d6 0x156c2ac85af0b66 0x1c3438589891106)) (q (w 0x1e2c60b81e30752 0xa9408a87f10fd6 0x145c18682cb058e 0x23445f42298a7a) (w 0x56418787730e42 0x11ac53a866b02b6 0x16bc2bc8ced09d2 0x1c1423583f10ab6))) (q (q (w 0x29d44c486310dea 0x21a42f4889111d6 0x13cc321853d0452 0x145c18682a50a3e) (w 0xc3c25580ee8453 0x5643bd810f1cc6 0x8e42ba40ef9072 0x13443bd84170e12)) (q (w 0xd6c51884e5066a 0x15e4676883901de 0x184437a846b0b5e 0x224447586310c4a) (w 0x1fdc3ae8d1d0bd2 0x45427986430452 0xb2c16382a50a3e 0x3be28b8171061a))))) (q (q (q (q (w 0x56c0ac8e850f9d 0x134420b819c8453 0xd6c51884e5066a 0x16bc2bc8ced0452) (w 0x23ac31886f508d6 0x3bc3da85e91122 0x147c27986430a2e 0xc3416582c7054a)) (q (w 0xcd469f40ef82e2 0xd543bc815906b6 0x215429e88910e0a 0x3bc42d88430fea) (w 0x147c08a84f30c86 0x5c418682cb058e 0x173c6798cd881df 0x5c63bf830f153a))) (q (q (w 0xd7417f82150da1 0x1fec2f4815906b2 0x35842848be8833b 0x8542ad801d1bb6) (w 0x32cc19a815906b6 0x5c40ce82c70596 0x22444c489ed0e0a 0x14f43fd864310d2)) (q (w 0x3bc42c886710be 0x3be08a84f30a3e 0x1cac00e8be11c15 0x5c670088ca822b) (w 0x12720cec2390e11 0x4041744229883e 0xb1c5d8430d861e 0xd562558caa858f)))) (q (q (q (w 0x1fbc3b68e830e55 0xa546808cba8753 0x2de42a48e6f1a56 0x2ebc60d8d0902f6) (w 0xc9c4a2898501e6 0x20dc1e0883c81e7 0x3bc079864287eb 0x124607783271c82)) (q (w 0x5c61a9815b02e1 0x350c465834d1045 0x5c624880ef02e2 0x33c27d853f06cd) (w 0x317c563847308ea 0x379c27688eb14ee 0x35046598d1b182a 0x22e43078c171a3a))) (q (q (w 0x1c5c3628a8313ee 0x11841f184e086cf 0x167c21e84c308eb 0x2e2c48344ad93ce) (w 0x294c2f084db0a13 0xd9c0c1851f895a 0x327c15282cb02b2 0x3422480ef06ae)) (q (w 0x14860b88491003a 0x1a1c0ea8e031509 0x1cec1118e0a8b0b 0x17a40ad81150b0a) (w 0x148417f834f0672 0x1486248801d01de 0xcdc15282cb06cd 0xd6c6a1835d0672)))))) (q (q (q (q (q (w 0x112407781710a42 0x5c6248801d001a 0x314a1b3c8cb06b9 0xf04230853b06fa) (w 0x221c451898908d6 0x15e428287190db6 0x341ab82150812 0x3862290c01d01de)) (q (w 0x2c2455c4587896e 0x167c2b685208b3f 0x5c41ab840902b6 0x283c483452181de) (w 0x30f42f082950306 0x2f0c69145cb8ae2 0x15b41768a0f01f6 0x18962828239052a))) (q (q (w 0x9ac125872f1cc1 0xbb403e8165014e 0x348c6928e63150a 0x37d40ea862517a2) (w 0x183c30888831bee 0xa1445c85e90e2e 0x15e415284f30ac2 0x161e20f858682cb)) (q (w 0xf9c2a4806f07b5 0x282c094890712a2 0x1e945078a1108d2 0x141414a825b0ada) (w 0x56c0b285ca80df 0x34279852102b2 0x3bc0b88491003a 0x183c2c28df282cb)))) (q (q (q (w 0x7408a88b90bd2 0x34279815b0b0e 0xbfc19c834f003a 0x3bc0b8849102ca) (w 0x183c11783a8822b 0x161c09e88b9182e 0xbfc19c859f0472 0x341ac835d147a)) (q (w 0x3bc6a18491003a 0x241c273413d89e6 0x1414482812908f6 0x27fc60b41659656) (w 0xbfc19b82391a3a 0xb2c0b285cb0ae2 0x7400684f3027a 0x4546a181710922))) (q (q (w 0x14ec06a400d81de 0xc22077c5790bc6 0xd6c1ac8d090596 0x176a08acd43064e) (w 0x359a09ec4cb0672 0x1b4c2f14165866e 0x132c19c84e706b6 0x9ac0d481d882e3)) (q (w 0x159c2878535009e 0x14f4276898d0b9e 0x145c3e186d70f92 0x1bd4389898b10ee) (w 0x1f1c44686f71282 0x6a63e687cb0af6 0x22120ecc0e3129d 0x23ec3a383098582))))) (q (q (q (q (w 0x6e40d1434f8d0a 0x9644e68a4a8373 0x2bda248ce2d07cf 0x38c509452187e2) (w 0x11142b9458584ae 0x95c4e68b608b0f 0xbe41968d148bb7 0x18940ee8d148c4b)) (q (w 0xbdc12b816a8c4b 0x95c599464385f2 0x19ae4588e688cbb 0x6e654081b90131) (w 0xb62343c4170ae5 0x5d66d6817502f2 0x1dfa35fc4c10941 0x96c5b546d18982))) (q (q (w 0x1b6e180824a8daf 0x1d52379caf51329 0x103449e47278582 0x203444f880a8f87) (w 0x1d9c2bb47c79012 0x19e44f047c984b6 0x245fb48239122 0x190e32182f900c6)) (q (w 0x2e5a443c0bf1595 0x2f42bb48cd84f6 0xebc24f48f18176 0xa6e152829a893f) (w 0x2892205c4110815 0xa8c485849b0252 0x26aa480c4f30aee 0x2db4658491f8bce)))) (q (q (q (w 0x15c42828900924b 0x135c0a2490189e6 0x259c6488db3127b 0xde1db8036929f) (w 0xc44cac12907dd 0x2404485849b0052 0x13cc4b3825914c2 0x118c5e44901929e)) (q (w 0xd2433d867f1282 0x8842f383170a7a 0x259c6cd8d9288c7 0x20b42768462933b) (w 0x135c41487711056 0xa7417883569357 0x2614438844102d2 0x24744d58117059a))) (q (q (w 0x240458088ab133a 0x253c08e896712ca 0x2da45618c529203 0x145a4494f86e6) (w 0x272c17882a29397 0xcc1c08d5b129e 0x11946778467082a 0x240648080e508fa)) (q (w 0x10f4558494f92d2 0xe040958a4b0856 0x11942338d5b0066 0x24044a780e508fa) (w 0x135c4154901800a 0x272e1d788aa929f 0x1dc24e6ccdd0945 0x135c6bc87ed177e)))))))) (q (q (q (q (q (q (q (w 0x12e4501c91d13c3 0x273450fc4a7096e 0x28864b38a510252 0x28ce1668b2715dd) (w 0x12e40d2c1a50945 0x247451981171356 0x288458088ab133a 0x259c48084f3129e)) (q (w 0x28cc49e4a2192ca 0x21c408b4a3992ce 0x2d341b989ab0a4a 0x24740d284b30972) (w 0x26b458088ab133a 0xc510896712ca 0x12d4251499d9202 0x10541c08373078e))) (q (q (w 0x11f423284671ab6 0x25a4480899d01ca 0x39423e8a468703 0x4a21c0c3811203) (w 0x26764e184e716ee 0x2672077c0ef0bc1 0xf024cec4b902b2 0x20c436a8d9b13fa)) (q (w 0x19f4304888b05fe 0x253c03e82231cea 0x129c501467d8202 0x1cc40ad8953114a) (w 0x20a43f687710cfa 0x259c279899d09ae 0x253c4b2838112fa 0x10e4214467d927a)))) (q (q (q (w 0x366c0d288a58942 0x247418780f0834b 0x179c6488771034a 0x263a078c7ed000a) (w 0x11ac1f8891d054a 0x270c273813d06ce 0x3c425c8159058e 0x135c41487ed03aa)) (q (w 0x25941c0897d12ce 0x3c633e893d129e 0x4b209ec15902e1 0x4b607883811c8e) (w 0x1a415282391c89 0x2f2437e86e70b5e 0x14f428b84ed05fe 0x32dc414882d1a22))) (q (q (w 0x4b458d84d7123a 0xe044be85e712ca 0x2af2096c0f1129e 0x125c24d81291a0e) (w 0x96453089ad1216 0x3c44b383810006 0x11ac4e3888482e3 0x1384200815c834b)) (q (w 0x6944e18d9b0976 0x25f408b896501e2 0x277a0d2c9670702 0x69448e853d138e) (w 0x25f40b884d71052 0x4b408b894f0702 0x33e20b8c4f312ca 0x14f448e43679982))))) (q (q (q (q (w 0x135c41481a513be 0x45c4a7838112fa 0x292c65082a5025a 0x2594078802b0052) (w 0x107c50840f182e2 0xfba096c0f101ca 0xdcc0b8c3af17ea 0x283c1c18bd90252)) (q (w 0x24ac07880e5000a 0x1bf20d2c12d096e 0x2234276853d1792 0x212c4298ccb0a2e) (w 0x1a7c4278843108e 0x19f623585e70d82 0x1433e83f902e1 0x119c507812d0702))) (q (q (w 0x5c607880e50706 0x2a9423384151675 0x6940b8469f8d82 0x2f04079815c82e3) (w 0xf2c27384a3023a 0x1a7c1b78abf07a2 0x3941c084b71256 0x6960b8812d01e2)) (q (w 0x83c432852d0ad5 0x145c2f388d511a6 0x1bd438986ff0ca6 0x30b4034469f93b6) (w 0x1c4c34f82230e7a 0x218234fc9db0dea 0x1c4c34f885d1382 0x1f3a34fc9db0dea)))) (q (q (q (w 0x216a0d4c5e70352 0x179c34f88571152 0x75c0658b5c8d3f 0x27b4107814914e6) (w 0x1bac37386530c62 0x1d8411184ed0ad6 0x2164433885f10c6 0x1a7c3d7881f0e7e)) (q (w 0xa8c15282390352 0x289407d807b1942 0xebc2518bc107de 0x19f41db84b507f2) (w 0x4b424383810022 0x283c0d2817105b6 0x119c2358a11080e 0x3c607880e50706))) (q (q (w 0x38fc0638335184d 0x4b61b78159058e 0x25a20b8c96f123d 0x105c59d41a581e2) (w 0xb1e3608aa508ce 0x182219ac3370b95 0x20fc39982231a46 0x135441c87ef0ee6)) (q (w 0x182626a88368b97 0x172c0ad89611781 0xb2c71f812d066a 0xa8c150825109e2) (w 0xe0427980050006 0xfe450880f10c12 0x3941638369032e 0xcdc71f4335834a)))))) (q (q (q (q (q (w 0x20fa278c9eb0bc6 0x13c42e5469f89aa 0x25841e58ba702b6 0xcd40cf8a25025a) (w 0x182427980050006 0x65c1fc8a1101e2 0x69407282c706d2 0x13541848754825b)) (q (w 0x25e40cb812d022e 0xda407886090702 0xe0c233846b058e 0xb62096c1a501ca) (w 0x67c2738dd302b2 0x292c2cb8b33120e 0x4b467c825906ce 0x283c27983810006))) (q (q (w 0x4a40028a110856 0x69407280f117b2 0x65e26a8834825b 0x2842078c0f1025a) (w 0x4b60028bd90856 0x13cc07887c901d1 0x23e457986b8834b 0x304c27042c78bce)) (q (w 0x106c02c812907de 0xecc4b3896b0946 0x284c0b68a1f066b 0x3c44b283e70f92) (w 0x6960d284f3129e 0x12cc5698c7d06e5 0x399424e84b7096a 0x1b5c4c080f1052a)))) (q (q (q (w 0x25aa1b3c41f0aee 0xd9c505816d096a 0x15dc36b898101e2 0x6960d284f3083e) (w 0x303a1b3c4d50f35 0x18c72283530596 0x70c04c438180ae 0xa741f482d91abe)) (q (w 0x15c1c0815d0372 0xb2c6ae405d80ba 0x20c0ae8e4506a6 0x132c2ea805d07de) (w 0x27ac48284e10d76 0x25a4071836712ae 0x17628280f1034a 0x31a46318c4115a1))) (q (q (w 0x149455741b982b2 0x8d4101800b0703 0x152c268813902ae 0xf1c0318057174e) (w 0x152c1c088c0878f 0x57426481391622 0x6e41e383ef0106 0x2adc5598b6309d2)) (q (w 0x2bf422f812900ba 0x15c42bb890b0a0a 0x6944b480e306ce 0x72202ec4f301e2) (w 0x152406a800b042a 0x20c1ed80410a76 0x15bc1f7857900a2 0x1b0457e85270762))))) (q (q (q (q (w 0x1384235847b08ba 0x390c595892b0252 0x1b0457e89808083 0x1ccc6918d688273) (w 0x135441c87c10fde 0x56c5fe82ff0373 0x21bc3454381920a 0x13ec1e1887707ee)) (q (w 0x277c4ee84730cf2 0x88404488851cd2 0xe0408b815d0582 0xdf448284610ada) (w 0x2f2c4838139070e 0x145c02084cb098e 0xa6414a8e4312f2 0x17453889eb04b2))) (q (q (w 0xd9c30485e709e6 0x25a40cb80f101c6 0x16543434041834a 0x11dc57e8ad28273) (w 0x105c6cb438188fa 0x1fbc6918170878f 0x11d20b8c22109aa 0x25a40cb8381078e)) (q (w 0x27721e3c041034a 0xf1a23ac5170582 0x274c3f743c789e6 0x5640ad84d50372) (w 0x20e443f87f689a3 0x277c33c853d0c4e 0x45c11082c10696 0x15b42df897909a2)))) (q (q (q (w 0x29c402e8259052a 0x182406485e709d2 0x1041c0869f1a32 0x65c1e3879f0252) (w 0x45a02ec1a512d2 0x29c426884f182e2 0x8e41be8b1109d2 0x1742bb8a6108c2)) (q (w 0x65c1c0879f0252 0x6944b480410d3e 0x11d2020c4f3078e 0x1644558405d8bce) (w 0xdd444c89788703 0x11ac23e857909d6 0x2e742b9857708d2 0x45a1e3c25b0846))) (q (q (w 0x6e447984758612 0x65c48385e105fe 0x13242e5452794e2 0x1a7c53884d109ce) (w 0x31c29384750ae7 0x284c53882510ada 0xfbc028808307ce 0x11f422c89791a32)) (q (w 0x105c1b983b108d6 0xf1c1b38197141e 0x6944b480410c12 0x241c27043c781e2) (w 0x1a7c71a84d088eb 0x29c411c81708b2b 0x45c07883e71426 0xdcc5188b110b2a))))))) (q (q (q (q (q (q (w 0x65c1e38475082e 0x6944b48041141e 0x2214165811682e3 0xa8453882a500de) (w 0x62423b82510b46 0x223437a887712f6 0x11a41ba857908d6 0x15bc232847d12f2)) (q (w 0x10430481710aee 0x282a037c1a512d2 0x5c61fc8129082e 0x65c0b884f300dd) (w 0x1060d289690082 0x190c17e832303c1 0x20a44c6882c80df 0x12dc48e81a589ae))) (q (q (w 0x2e425284a1074e 0x22ac074897d016a 0x25a4580896708d6 0x165626b88e8878f) (w 0x129c5e7806f13c1 0x128425b891d0972 0x25a42ca80b50172 0x25940788041129e)) (q (w 0x168e26b88288b2f 0xb042e5c53d13bd 0x25f42cb8643822e 0x12dc48e8bcb0b46) (w 0x165405a80b90942 0x165e078894f12d2 0x28e44d5806f022d 0xf1c5e78b010b2e)))) (q (q (q (w 0x247425c8041129e 0x2d405c84a1096e 0x25944b480f10b2a 0x2ec50f84a080df) (w 0x259450987670bb6 0xf1e4a7896901e2 0xe3a2cbc11f0cb9 0x262c44186d50e0a)) (q (w 0x263453984730d9e 0x13b429e85170bce 0x165403783c6871f 0x4845fb406f81e2) (w 0x3a45ed43c78012 0xecc1e3800901e2 0x1be020896900de 0x153c19c81231219))) (q (q (w 0x34ac25685dd0bc2 0x5ac0bb816d02f2 0x5d20bcc0f1096e 0x1bc020817901e2) (w 0x2e0c0948ab282eb 0x24ac037817508fa 0xebc5054175896e 0x5d407184211736)) (q (w 0x5d603784b71256 0x178417f83390371 0x254c73884ad0bb6 0x283c483804101e2) (w 0x5e60cb806f01c6 0x346429d82c113bd 0x29c43b38465099e 0x38c50789070c12))))) (q (q (q (q (w 0x282a0dcc979032e 0x45a20cca0f0832 0x1bc02081790372 0x241c20c83f91566) (w 0x65c1b380e3141e 0x5d603780f102ea 0x127420a845b1b2d 0xdd42038aaa82f3)) (q (w 0x220c5638bdf0b5a 0x1c1438588770e26 0x6e628b84ed0bce 0x5e43a383a7071d) (w 0x191433b815f0f42 0x129c4a8857b01e2 0x23e42bd81b9058e 0x1272163c0f10d72))) (q (q (w 0x4a420a838f87ba 0x11ce23e8ab307bb 0xfbc08b84630f09 0x270c24a8c6302ba) (w 0xff4517846102da 0x2d345b4868d072e 0x11f423984b30972 0x23e427682c70d6e)) (q (w 0x1a2434287a10d72 0x5d4037804101e2 0x214c4c6884e858f 0x1064421884b108e) (w 0x19f2231c3a7075e 0x11ec2318b9b096a 0x38c0ec846b08fa 0x5d40378041058e)))) (q (q (q (w 0xb1e26a883a83b3 0x118e07180bf1425 0x29c42ed84d10c85 0x139c68c860901e2) (w 0x65c071841907f2 0x20e22cac06f0d3e 0x15cc278464389aa 0x284c2ed80270472)) (q (w 0x132430483ed14e2 0x118c23484db07ae 0x10641fc86430b2a 0x1bc07180f1032e) (w 0xd9c07181751c76 0x9e03781d901e2 0x9c4bc847d16d1 0x38c507841906de))) (q (q (w 0x5d40ec819706ce 0x9e037804101e2 0x2f6a071c4d50e65 0xecc0bc84a30242) (w 0x12dc495800901e2 0x5d6013806f0082 0x13b429e89ef0f89 0x211c42987f30eee)) (q (w 0x3ec0bc88431096 0x48408d8bdb0946 0x1bc02080f10946 0x9c1d981750012) (w 0x14a401f83a482f3 0xcf4465835683b3 0x7c678869286cf 0x22744708149158e)))))) (q (q (q (q (q (w 0x1bac37386e50c62 0x1d04276856b0446 0x20843c088650f9e 0xf021ebc85b0f66) (w 0x215c3e5873d0446 0x1c3438989891382 0xf5c29e8a070e0a 0x219c66b886287af)) (q (w 0x27021ebc3d710b2 0x217442f88610dc2 0xbf417f823907ae 0x5ec165836705f2) (w 0x20c0ae81d902fa 0x101c60c807b00b6 0xe1c1be846107de 0x4a41b986c109d2))) (q (q (w 0x9c224804101e2 0x76603780c9094e 0x213c1b3c1b908fd 0x212c42388531996) (w 0x1040ec83d79086 0x28ca0ecc4a700de 0xfbc041815d10e2 0x229c4e1837d0a4a)) (q (w 0x11f46ad812906e6 0xecc0ba804103b2 0x12e425984b5004e 0x17320ecc06f02f2) (w 0x179c665884f0372 0x6e6429853d1096 0x6e41f6c47d1ab5 0x283c1b98843108e)))) (q (q (q (w 0x129c25a84b303b2 0x5d4037804102f2 0x5e62038bde82eb 0x2b320dcc57b06cd) (w 0x279c29341d98bce 0x3140ae8b351ce2 0x77c68c846b12f2 0x254c0ac80f3024e)) (q (w 0xf642738309022e 0x133c68c81290a92 0x11ac23b847b0d82 0x182401380090082) (w 0x25e40378a71032e 0x153c2ee40f382ea 0x39c428f84ad066e 0x17468c41278082))) (q (q (w 0x49c02ec11710da 0x13841f8840107f2 0x65c30480f3120a 0x3ce0ba897900de) (w 0x3ca093c47b1715 0x5d40938197120e 0xf6a079c04100de 0x16c0288a3b0a9a)) (q (w 0x88c07141df80b2 0x1a7c32188d501c7 0x25042a2436794e2 0xd5c36182ff05e2) (w 0xa840c48a8112f6 0x11745098367054a 0x13440ef83ef06ea 0xc2408b895302b2))))) (q (q (q (q (w 0x4a41d884e714e2 0x11ac23b86c11a32 0x1bc02080f10bce 0x190c0cb8609004e) (w 0x5d4079869f12f2 0x15ec0bc8460804f 0x29c40ac8e8707c6 0x18c4389805d0802)) (q (w 0x10042ac86df0daa 0x179c27084e507e2 0x1bc013853d0a2e 0x1a7c30489790082) (w 0x9e0ba864301e6 0x9c34f84a70371 0x1824037897901e6 0x5d43218041058e))) (q (q (w 0x2e0c0948474804f 0x10f450e8ab280bb 0x2ac402e8b69088a 0x49c0cb802708fa) (w 0x9e020817500de 0x214c665853d1535 0x10628b85e7108e 0x179c29986cb0ab1)) (q (w 0x14f44cf8bde80df 0x279c52940f18bce 0x12dc267818103fe 0x12dc267854f01e7) (w 0x88448a41759602 0xf4426741799cd2 0x1cc20efc47d0d82 0xf66111836789ae)))) (q (q (q (w 0x34aa1f1c15b022d 0xa4220cc3271a02 0x1b02231c19301a2 0x256c3ad4469875e) (w 0x12b6068875c88eb 0x210a267c0d11111 0x2d462540418082 0x11ec1d7867c89a3)) (q (w 0x26241e08e5e89e3 0x19ec33f8ddb1282 0xb6c1838b5115f2 0x1f3c4e489968a3f) (w 0x147c3f3885b0e82 0x45c1ed8af10a76 0x48c20181590266 0x3ec01385e705b6))) (q (q (w 0x21b4305413389ce 0x1d34201815901a2 0x1f443fa87f70ff6 0x35228fc0270246) (w 0x2ee4394853d0446 0x3563f08ce10fbe 0x1d6c2bd82b5099d 0x522267c5e710ae)) (q (w 0x18c43898bdf095a 0x15ec44686ff0dea 0x197c39e44ad899e 0x217434480d11782) (w 0x35426784ad0ebe 0x244a06ac07b004e 0x52439f862d0446 0x1adc6a680d11782))))))))) (q (q (q (q (q (q (q (q (w 0x52601387e50ec2 0x3445e0865f0e81 0x1f9c42d876311f2 0x6a40a480d510c2) (w 0x1ec02c867d0266 0x101c22c80fb07de 0x13c45cd849d0946 0x2acc23d846b004e)) (q (w 0x215c121847481ab 0x3be01380ef0fbe 0x3ba099c1490f99 0x56409a811715e2) (w 0x3ec16d81230806 0x47420c815c81df 0x6a628f87b88293 0x5243c28bc1069d))) (q (q (w 0x4cc07781a90832 0xfbc03d805903c2 0x1274251845901f6 0x139c23486c11736) (w 0x2acc06a892b01e6 0x134423240d588d6 0x1382077c0270942 0x135c3eb40d581aa)) (q (w 0x11ac0d24133804e 0x259c58088ab12fa 0xe9c06a894f123a 0x135c0a94149893a) (w 0xe9c0d241a9804e 0x11ac0a48439167e 0x259c58088ab12fa 0x5d406a894f123a)))) (q (q (q (w 0x3544b38b011156 0x10442740d589c2 0x106235847d0d82 0x1be29e84ed00dd) (w 0xfc41fc8041071d 0x145c078414981aa 0x213c66588471086 0x105409488531096)) (q (w 0x3541f88149080e 0x5246ad84728293 0x3541f883f90082 0x1b4c64e854e8083) (w 0x5260ae8327160e 0x10449581df07b9 0x135c65b404181aa 0xd3e1d983c6834b))) (q (q (w 0x20b40378b2101e1 0x3541f884d70a2e 0x253c4be81a5123a 0x1be02085a30082) (w 0x3c64b289ab022d 0x184a1e3c2bb01a9 0xff41e3841d13f6 0x259c06a88bb0252)) (q (w 0x6a2037c06f0082 0x12ec0a441a98082 0x10041fc80270352 0x1044b38175120a) (w 0x1bc54a80d500de 0xff41fc804112ce 0x13543ec404181aa 0x2f24538406f804e))))) (q (q (q (q (w 0x14f42bd888d0dfa 0xb1c30484ed0a2e 0x1043218979156a 0x143c5c7806881ab) (w 0x1b6443b87131106 0x145c27685590daa 0x3541f8853d0c12 0x15ec03785e70c86)) (q (w 0x35602082c712f2 0x1a7a0a4c4d50fdd 0x39a06ac04101aa 0xad468c41758052) (w 0x10f450e41a980de 0x11f40948b5b0c26 0x354559819712d2 0x29c206ac04112d2))) (q (q (w 0x1bd443b850f0326 0x182427689db0a2e 0xb1c270846b0352 0x1044bc864300de) (w 0xf1e02089691566 0x5245838b7f02b9 0x1a42ac82430a76 0x1bd437e87131312)) (q (w 0x179c43585790b5e 0x6a420083f100de 0x3541fc86c1120a 0x145c1638643032e) (w 0xf1c4bc89690c12 0xfe4360805d0082 0x65c4b483c707fa 0x3ba020c04101aa)))) (q (q (q (w 0x107c24e898108d2 0xad468b405d8082 0x277c1f140d58266 0x2594077c0d507b2) (w 0x3542d1853d11aa 0x24744be894f09ce 0xaea0a4c46b00ba 0x52415dc1290836)) (q (w 0x52602e89670082 0x259c02082bb09c1 0x127202ec05d0292 0x104495841f1236) (w 0x1ec334414980ba 0xdd40ad83ef07b2 0x64c4428897022e 0x179c2d189650a2e))) (q (q (w 0x361a15dc0d50266 0x168c1e3c9650326 0x15e42d886ff0cca 0x179c15d83af10d6) (w 0x13842358133004e 0x25f402e84e701aa 0x4d452e41498292 0xfe454b8128826b)) (q (w 0x17449581490577 0xe3c559405d8082 0xcd20a4c41f08fa 0x10402e81490006) (w 0xe3e03e8210866b 0x252417f81e105e9 0x16f42bc856d0b9e 0x250436285110a2a)))))) (q (q (q (q (q (w 0x48c1c7864b0c9a 0x25940c985e702b2 0xa944a7853d0266 0x72c68185ce871f) (w 0x16f429a85790ada 0x1b542ad85150a0e 0x192c44589f71282 0xdd41f7807b0422)) (q (w 0x48c1b383d9071e 0xab408b815902b6 0x25940c985e7054a 0x253c29e8d170266) (w 0x157404582108247 0x45c0ad836707b2 0x188433c80f91cd2 0x198c49089891222))) (q (q (w 0x14f409182910cc2 0x25940c9894f0bce 0x9c0998b811a2e 0x255c09a8d9c8117) (w 0x13cc19a808b123a 0x272c5cd849d0b46 0x303427089cd08d6 0x174020814912ce)) (q (w 0x22ec2c886128117 0x259c04583fd0252 0x176020805d0292 0x1bfc332846314e1) (w 0xad4235860913b6 0x25a455989791a32 0x22e270805d00de 0xa3c2d782391971)))) (q (q (q (w 0x199444181a90bce 0x145c2ac86df0db2 0x13cc1c0853d12f2 0x2a5c064869f0c12) (w 0xfe40948171082e 0x190c04583f107fa 0x25a403781970bce 0xfba020c04100ba)) (q (w 0x1184210849502ea 0x1761b9837d141e 0x1b02045c2b50eb1 0x12d425b84a707ae) (w 0xf5a091c47d0082 0x9c02e81359ab6 0x12cc25a84b7094e 0xdca02ec0410246))) (q (q (w 0x107c4c086c11456 0x10425984b500ba 0x129c09a890280bb 0x17402084d9096e) (w 0xe4c4c083728247 0x12d402e8123083e 0x2bca02ec0410966 0x16c4091c6f71282)) (q (w 0x11ac5e582b5129e 0x247409984a70bce 0x4d602e8041096e 0x253a06ac05d01a9) (w 0x168c28b85af0246 0x69448e84a70bce 0x35402e8041096e 0x8541ab80f08247))))) (q (q (q (q (w 0x16fc2bc8b6503b2 0x14f428a84b9094e 0x25f445588a7129e 0x12cc25a89670246) (w 0x10425b805d123a 0x2e04601879081e3 0x64c08b815b07b2 0x3c415289651356)) (q (w 0x13a42d1894f0a7a 0x9c091897d1156 0x247409984b9094e 0x12d44b38903096e) (w 0x15c2078c05d0082 0x168c27989db0bf2 0x11ac09a8b810af2 0x3540788133004e))) (q (q (w 0xf0206ac05d12fa 0x21dc36a84e901de 0xdd44b2819312f6 0x1044b389030266) (w 0x2662091c05d0b46 0x13a44b280ef0326 0x125409183ef00f6 0x168c279851715a6)) (q (w 0x12cc2f3894f0a7a 0x240c25b891d0266 0x25f4078804112ce 0xf1a06ac05d01aa) (w 0x15e42e6870f0cca 0x179c2e185bb054a 0x247409984a7004e 0x35445585a3096e)))) (q (q (q (w 0x1740208967096a 0x48e48b879081df 0xf6409ac22107c5 0x259c48188ab09d2) (w 0x259402084b501aa 0x12541f7414980ba 0x15e403d856f034b 0x64c0a481d90246)) (q (w 0x3bc28a839712ca 0x129c4a7853d09e6 0x168c25b891d0266 0xdcc07880d51156) (w 0x259c48184b3096a 0x182202ec05d0082 0x25e425386430372 0x49c483869f058e))) (q (q (w 0x174020819712d2 0x3be02e81a881ab 0x269a078c37d120d 0x8dc14641238bce) (w 0x15c407182390ab6 0x48c08b857902b6 0x129c2f381a90b96 0x25e428b80d50082)) (q (w 0x17429e806f0326 0x199c11081168247 0x11ac5e582b511a6 0x179c29e812309d2) (w 0x25e428b806f0082 0x38c305412380ba 0x39a408b815b1796 0x6a414889210cf2))))))) (q (q (q (q (q (q (w 0x11ec50789050192 0x64c091869f120e 0x10430484f314e2 0x25a44bc806f032e) (w 0x1c0208bc05d0c86 0x156411c86df01de 0x182427985170aea 0x1114064869f0a7a)) (q (w 0x4a40b88905082e 0x45c1f884dd09b2 0x65c02085e70c86 0x25a406a897900de) (w 0x33a430940d580ba 0x84409a80e281df 0x38e02e806f0326 0x170c15281470521))) (q (q (w 0xfbc1ba85110a2a 0x199443b80e300f6 0x1c3c38283c90ca6 0x11140c985cd06e6) (w 0x1824538853d0af2 0x129c2f386430c26 0x25a423e84e900de 0x65c483869f01aa)) (q (w 0xfba037c05d0082 0xc01480e3876a 0x2e2c5db8a0f01ce 0x9c037836906fa) (w 0x1744b480d508fa 0x4a42228612804f 0x35423e802707fa 0x10402e8969032e)))) (q (q (q (w 0x2740fc8078804f 0x18342b84041812e 0x1f4202ec5bf038a 0x1be3f0876b1322) (w 0x3562c78bf11b39 0x2ac208bc6c11209 0x48e23e8d5b088a 0x1f4a099c0271121)) (q (w 0xa423341359392 0x3443ac402d805a 0x43c24741478fba 0x21fc5318149804e) (w 0x6a601388b8832f 0x2c8a0dcc0a70ca9 0x1aac1a541d9804e 0x9c6e48afe846f))) (q (q (w 0x9c0c98934858f 0xc3c08282c6866b 0xd9e20284e8858f 0xace159818f0521) (w 0x36e21c7cd5b0c25 0x196c622439382b2 0x17c443343c785a6 0xf66160875887af)) (q (w 0xf7601389290299 0x13cc2b8829500b9 0x356c4a3890717de 0xbb202ec58f0b76) (w 0x17c442f43e391ee 0x10662f8883c880b 0x21621b3c15b06cd 0x3441ee441d8be2))))) (q (q (q (q (w 0x108623d890687bb 0xf5a22cc22f1889 0x40c5b743d78bda 0x9c3b0877f0fca) (w 0x119e4778d5288c7 0x11a639c81930e51 0x161a239cd651895 0x119c50344758876)) (q (w 0x17b42fa881088cf 0x12b65738762892b 0x2bea25dc0270e2d 0x102464544cf804e) (w 0x34aa268c327187a 0x29a226ac3271546 0x333c71444d7804e 0x14461f48cf889e3))) (q (q (w 0x17e5b9805f1169 0xd561aa89d70e11 0x5420a6c0270299 0x9c0a74151804e) (w 0x52e013814a829f 0x1232247c027091d 0x9c22a448d804e 0x115e013845688ab)) (q (w 0x124a229c02708a5 0x9c4c14493804e 0x149e013864e8a3f 0x29ba2a2c02712e1) (w 0x9c533454d804e 0x15d60138a768ae7 0x2a822c3c027153d 0x9c44a4595804e)))) (q (q (q (w 0x16c601385e88b47 0x1c622e5c0271505 0x9c54c45cd804e 0x17a60138a7e8bcf) (w 0x722fcc0271625 0x9c4ba401d804e 0x182e0138a748c13 0x2d7a306c027113d)) (q (w 0x9c4514613804e 0x19160138b6e8c87 0x351a327c0271a49 0x9c543465b804e) (w 0x197e0138ad68cbb 0x35ea330c02710d1 0x9c2974667804e 0x19a601389fe8a5f))) (q (q (w 0x369233dc02710e5 0x9c388467d804e 0x1a1e0138dae8cff 0x2fa2345c0271b01) (w 0x9c49b468d804e 0x1aae0138a848d3f 0x377235bc02712fd 0x9c35646bb804e)) (q (w 0x1b0e0138b528d5b 0x37ca365c0271b3d 0x9c46b46cf804e 0x92601382488da7) (w 0x2a3a36cc02711d5 0x9c45e46df804e 0x1b9e01387ac8dc3 0x3652375c0271cc5)))))) (q (q (q (q (q (w 0x9c00646f7804e 0x1bce01386f2801b 0x22b237ec0270f8d 0x9c49746ff804e) (w 0x1c260138a8a8e03 0x208a385c0271be1 0x64c2934027804e 0x1152387c07d0e1b)) (q (w 0x94459647118d4e 0x196e32d87d08e27 0x35c0c9893b08a9 0x1c5e2c881c488ab) (w 0x1dbc3f4830f0615 0x115a38cc8111016 0x1b1c3544747925a 0x1b1e1f084e08d53))) (q (q (w 0x34ca3b3ccdb09c1 0x12323c2c14d10fe 0x1c344144791874e 0x1f4398479b8fae) (w 0x1e862f687b48f3f 0x5423d6c2d305a2 0x48c09447b980fa 0x31cc2df412387fa)) (q (w 0xc9c04747c18592 0x1f1e0728a468f8b 0x53a3e6cbef0a55 0x47467a47cf8202) (w 0x97e12f81508fdb 0x24074482380fa 0x6ac10648438006 0x6c0d58bd490d3)))) (q (q (q (w 0x84410780a5009a 0x18c43298151029e 0x6cc291401b84de 0x148e4348d72814b) (w 0x1a0c1a5801b0691 0x3dc051814c8037 0x194c6e640a38196 0x8bc60a48738d06)) (q (w 0x18c42d8487786ba 0x2226634800c910b 0x842445c1fd0041 0x20c6f048919b62) (w 0x225e4a085ca912b 0x179a44cc6830b61 0x17cc013489f83aa 0x17ce18b8d52804f))) (q (q (w 0x134a43ac22310e9 0x2ecc40144d38472 0xbce12b82f29147 0x1d3a453c0d30e9d) (w 0xbfc6da48a998da 0x22e664683ee915b 0x103426b48bd89ba 0x1d1e3a3814a89af)) (q (w 0x44e08781030225 0x1d8a249ca630925 0x17452048c181a6 0x356c09484e1096e) (w 0x1384078849512be 0x12544af8d5b0252 0x257c5c1849480bb 0x257c23e805d1197))))) (q (q (q (q (w 0x234e2fa8a1880bb 0x316246ac5f51019 0x235e24a84e10996 0x17d4400840d11c5) (w 0x2d5a470c4950b8e 0x17d460e48e9983e 0x235c46588d291d7 0x234e5c081509197)) (q (w 0x232c46bc48312bd 0x12dc49588aa91df 0x125446583af12be 0x139c58e8d9c91e7) (w 0x128c4958129167e 0x1744af84b70902 0x23ce47984951196 0x244e2fa880706e5))) (q (q (w 0x64c06b86a908a5 0x9f447582cf0fa6 0x114a354c95f054a 0x64c06b850f0d4a) (w 0xa7406484d28d4b 0x145435287d30542 0x15243548c4d0b7a 0x131c4af85e10bba)) (q (w 0x134e2068809092a 0x159437486a719c9 0x103427684d30af2 0x202c2798d1f11aa) (w 0x125423588090f76 0x200447784811226 0x1d3c479880300ba 0x134e4af88cb0bea)))) (q (q (q (w 0x1dba2a4c5f50fd1 0x17d440146a58bea 0x232e2fa874e8d53 0x3ec081890d0d51) (w 0x17d440048eb892a 0x347c20688d491df 0x23ce47784950d52 0x101c47989cb0939)) (q (w 0x13cc31586a308a6 0x23bc47580d314be 0x120448986a51196 0x55c4af847d0906) (w 0x134c27084e708d6 0x134a475c4951256 0x358c16a44d38802 0x23542c7894716ea))) (q (q (w 0x2564247840711c2 0x12544778a5f0c52 0x232c354895f094e 0x23ce2c7871c85ab) (w 0x65c20388e111aa 0x23bc16a80d30a92 0x235c465810300ba 0x257c48986a50d52)) (q (w 0x12dc26184c70996 0x134c24a88eb094e 0x4d6548813480bb 0xb56265815709c9) (w 0x30c224ac2f10bc5 0x123a269c00900c6 0x8e407d8569164a 0x1a9617a82f90a93)))))))) (q (q (q (q (q (q (w 0x174354c1331679 0x235615286a89197 0x147a46bc07d029d 0x3ec2f448e180f6) (w 0x226644c834691d7 0x1bae37587850fdd 0x23be2b386e50975 0x16fa489c0d11799)) (q (w 0x1b5248ac59b183e 0x56c1ae49178266 0x11c406984529237 0xb1e25582c6923b) (w 0x173a48fc6a708ad 0xcb46034921912e 0x24b602e81a89253 0x1aa2497c5790c25))) (q (q (w 0x2e5408a49358442 0x24de5f385ca822b 0x24ee0b181670a71 0x53a322c1030c89) (w 0xc9417c493d8f3e 0x37b46198b56929f 0x20bc41882d10f2e 0x54c41385f10bda)) (q (w 0x21e40a6495b837a 0x1b2613e86c890f3 0x8c60be81810461 0x1e5a4afc0fb0299) (w 0xd5a4b0c3210646 0x27b42e6496585a2 0x1c5e5bb871692cf 0x248629e85ed1241)))) (q (q (q (w 0xd62489c2211225 0x1d4a4b0c22f12c2 0xd72489c8011226 0x1e7c4b0c15b12c2) (w 0x17448949698f7e 0x1f5c0c9815312d2 0x26f40bc49138f7e 0x1efc3eb81931002)) (q (w 0x5e6489815312c2 0x1cc41118b810f35 0x5e648987bf02f2 0x20a2489cb8104bd) (w 0x9ec6fe417982f2 0x25ae05f826292c3 0xa944b8c5f51269 0x26924bac7bf02f2))) (q (q (w 0x256c3cb85e901f6 0xc9c1ad8e05045e 0x5e44ba88011702 0x25d4400815b02a6) (w 0x88c3cf879a82a7 0x306a3cdc7bf0e62 0x1e6a4adc8e903ea 0x23a20a9c1531702)) (q (w 0x1e6e0f781fb186a 0xa943eb89d10b61 0x54c41885ed02f2 0x1efc6d587d682a7) (w 0x9ac300415382a6 0x17842cc812882f3 0x14ec696460189c2 0x1f5e0c08ba88f7f))))) (q (q (q (q (w 0x1c962bc853b0e49 0x168a4bac9331835 0x2f421345a3856a 0xf5a4bcc43b092e) (w 0x17324bdc05d027a 0x32945f0497d9222 0xeb24bfc2110426 0x7444d849838772)) (q (w 0x53c1758049002a 0x23d40d4860f0bd2 0x6f46f640498b96 0xe924c5c35b06b2) (w 0x137626e890709b6 0x26c2388c7110351 0x6bc00981e904e6 0x3e41a580a301ee))) (q (q (w 0x28f402e401382a2 0x3de5c489068147 0x3e624e8c550941 0x17fa0d7cb7b1a11) (w 0x1d1a0f4c3190636 0x33fc5d7427381a6 0x4e00983468633 0x172a18dc05d0bd1)) (q (w 0x259c29c474780ba 0x1fec15787e88a73 0x2636081877a92cf 0x8324c7c2d706ad) (w 0x23c1ae49918442 0xc32047c2cd172a 0x17b40d4430d91ee 0x27c0288078932f)))) (q (q (q (w 0x31841314051813a 0xbe417b8e7703c2 0x26660688708813f 0xd640de827f1829) (w 0x56c39e499d86b6 0x269e03e86d2933f 0x149a4d5c0bb1b81 0xf9455949b180fa)) (q (w 0x3144077802901d2 0x95c12c81c10a4a 0xf966348295130e 0x21c02c8b3510e1) (w 0x1e945bc81ef19ee 0xa4127825907ca 0xa467e8295130e 0x32428f408784ae))) (q (q (w 0x21e043805d00f6 0x14ac1b583a10b41 0xf9612782590f06 0xbe22d0c4ed11dd) (w 0x10e42df48ef91d6 0x285a4deccd50852 0xf2c5fd49c38442 0x1cca4e3c5e3093a)) (q (w 0x1f44b48e871766 0x12ec28f86310d46 0x1d8a4b4c01d0b62 0x17b4432883114fa) (w 0x56c235801d12d2 0x24844c685e892d3 0x248441c498d8bda 0x1f45eb498d931a)))))) (q (q (q (q (w 0x20fc3a087811393 0x15e44c688651062 0xbfc00e89690b7e 0x12824b4c15b064a) (w 0xbc4292896907c2 0xd7459688ff137a 0x16946308c5106ae 0x261c07280c90472)) (q (w 0xe7c12b824f052a 0x5a41f248ff84b2 0x5a647f829504b2 0x294c25b89fb138d) (w 0x39412c825702d2 0x5a647f87c5073e 0x5640b48125013d 0x96447f87c5172a))) (q (q (w 0x369a04fc24f04ae 0x5a6582840302ae 0x1c6f681f711dd 0x1744c380c90382) (w 0x9643c1839f013e 0x180a003c24f052a 0x11c0b98569015a 0xc442e482bd136a)) (q (w 0x1aa43a385e90a3e 0x206c405875d0cfe 0x14f42a3885d0f4e 0x245a188c05d09f6) (w 0xc442ad454780ba 0x1c5429b431180ba 0x7411082071016 0x1743a389f70a3e)))) (w 0x172602e855907e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,623997042332009209932635365514),(5,1026919682631073931),(6,136352395354240),(7,657604719695413264),(9,29233222134318968871025431756740292259702395551754),(13,8782600301256811104263360223657998),(14,46),(16,7674638260567306018956),(19,9335043359741414219832),(22,118761685377159),(27,3122383375952297372136621685297776514333548554),(28,82209907541635740163252238),(30,954875282531164297),(32,515044717463179285298995609736),(36,174242352316368503129464844244816872292370),(40,515044718053547161499015979144),(46,1572993),(47,1094478076094898315),(51,981870487519322139),(52,13651113095330943262770),(55,777482566437148365988521435162),(67,9187320822455002652815),(69,125902202019895),(71,9298280515572252205216),(72,136904499765393),(74,53198934889708114599313542),(79,75262753556496865658331274),(81,101166680899713),(82,297137347494716231541116469282),(87,127242468005662085500534803),(97,7121280982050149761170),(102,139102919458976),(106,76473745663669672883962017),(113,8043717277023332319370),(117,14362787991),(118,12618090910408166268998),(119,76171514204266814345248968),(120,1139536064883122375),(121,9335169527060226580653),(123,626470808303199817154495701204),(124,8117553796211801292946),(136,122407096840672632358789126),(137,7084400972809869197339),(138,9334921799391759491232),(139,1139536064480379040),(145,1121521666373640401),(147,133055538454729),(148,15302557905),(149,119859250946183),(150,1089990971020722311),(153,3383424),(154,136352328237113),(156,1139544310817661106),(157,56826155070416369027793036),(158,16980123805),(162,117660630597718),(163,15369420823),(164,1558296054712647739),(165,157231907782670),(166,19193348118),(167,19193348110),(168,19193315342),(169,14362787926),(175,80273610948643),(178,1139516820207960209),(180,1121521664963879057),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,1094500068206715030),(185,14905419600110310195234),(186,100065692762255),(187,95117554827398),(188,2312442301262406305528384630046738),(195,194621209362531),(202,79171682705455),(203,414381199000559638),(204,10846928735012546469894),(205,10847144907794660253719),(206,11585361491348481859613),(208,1103507267595632840),(209,11275657350),(210,8154447284910452949134),(212,3506304),(215,626472620216036572120250482865),(220,282280554095039643588122443799),(226,136905573990569),(236,68723839295536),(237,10994736881380184383498),(239,76473487341698646607061201),(240,11544125578),(244,117270416639030957860732957),(276,1094495670428688586),(280,12886384817),(282,12886352016),(283,1562819443804274736),(292,76171477310723684632821816),(293,11289920813158069854226),(294,282270278373146871828672757766),(303,216198623455789070),(304,1089973376620331187),(305,1089971177462849682),(306,8929061902373466046632),(313,3210102802479558369294),(324,1378133375638200343),(325,1121502422705283232),(333,824256598410469415),(345,11437526317883373985814),(349,139104530235601),(354,2028399433919380983149711151349784),(355,8965694149300729634845),(362,139102717714577),(369,7505387856700126030729720984199195),(377,842273747041968275),(388,4464575984982204735513),(389,11585037196439035723823),(390,1292601816491900957),(392,7464525955155880335988119681810438),(396,9335169527058145943724),(397,12885114902),(399,2515266397298923014271456770277404),(410,4722830383870988599310),(423,1089991520709730443),(426,37783396492986988307562525),(435,118760746262673),(445,1468220762355195910),(448,9187573048775563452616),(455,136905573990600),(457,1121521665501044893),(463,842273747645841542),(468,86446239720617425618026543),(469,1558304301049856011),(470,1486237360156401674),(477,1630361895557636173),(480,1657391190574424112),(483,1121515067424448672),(487,125359158403281),(491,16913465473),(492,125902202085433),(494,252231818252861465),(496,125359158419656),(497,1292565532004139034),(498,76171513956544643033620648),(499,1094477526070378630),(500,136352328261805),(502,16711983319),(505,14942313105852398583825),(506,13577920650811833794608),(509,125358554357905),(513,13758603409),(514,16644055146),(516,139104597016753),(517,19109680895795185690677187267669344262),(519,465523393786755840861655188370248951742470),(524,136354072633434),(526,16644055142),(528,1139536064883138775),(543,8966144560948835467414),(544,9298280542510085734567),(545,959370085461631116),(550,1116971878398484496),(552,1121529362753708233),(553,1540279456911474710),(554,2089306092919755649107823954173966),(555,1540278906820018198),(556,1121502421430042769),(561,10552654602935479500891),(563,38690238395622303004590127),(564,819734300173066256),(569,972895731106365619),(570,133605495578802),(572,1121521666105204940),(575,14020088512500852416604),(580,9187568545176204550346),(581,111829881506892948152139803),(582,1558296054712647754),(583,1558296054712647706),(584,1094492369746059398),(585,1292583126337929242),(586,9335115471767922434203),(588,8154375214670621786268),(591,990912328639291546),(596,1134973634403524632),(598,11807051182454293848111),(599,1288077326143430681),(600,247616118703174372530829410332),(605,3440768),(614,1139536064882999453),(615,66524816007216),(616,9335169528157993132214),(617,73147502307052189104947339),(618,76472601740338977031028882),(619,4722884447410435317786),(622,76473118406817720896331912),(631,52174511276858908223245567086349860904),(632,76473745663674068514472104),(633,227),(644,76473487341699196429992151),(648,74962366798520776748540039),(655,8590114830),(656,111060204527687),(657,411078048925822023393198867443441444667426),(659,216198623187353614),(660,16644907176),(661,15638003880),(663,63145347830456800377835441619514777626),(668,576519582752784426),(673,103366643826860),(674,68723839205405),(675,3023040),(676,54105149440898290397438034),(677,16913375436),(678,252231819058135054),(679,15906472108),(697,563016481593032760),(698,157234122432534),(706,968376736503980166),(707,576491542320398358),(708,2434178864865468816027776591470626),(709,511805950012342414503419243233543486767170),(710,13724936103172250435636),(714,4722911466257004249113),(715,9335038892432046579850),(719,101167352135857),(720,4722888963655520280626),(721,4722911482202137485337),(723,59485062437019639940397353019881619527),(728,3539072),(736,1121523865061097589),(740,911183717826300101302065438742),(741,3408000),(742,3473536),(749,842273745699758214),(755,576493191252230170),(756,8590147606),(761,11806492736650255654941),(763,14351864145614343323654),(764,7708172398800220013494626989596701),(765,14499438098204019736582),(766,14647012050793696149510),(767,14315123789751604543522),(768,9335174022963339657404),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,12765561280206010277917),(773,68726658236496),(774,4722884455657577693222),(775,3514655),(776,3547451),(777,576524531696156754),(779,3481873),(780,3514641),(781,76472970675220451356410024),(782,14499591230488700059682),(783,3449113),(784,3514649),(785,3416349),(786,76472970648196653763477643),(787,3383583),(791,9187573042176412975271),(792,3547423),(793,12212194965348715659298),(794,14794739135668052885538),(795,3187043),(796,10884029392041627942946),(797,3186987),(798,120960977158283),(799,14942313105852063088706),(801,66528238952536),(802,1288079524898250777),(804,1026942225236984008),(807,1288149350664855566),(809,3547439),(810,282280554095039643588122443794),(811,1666430276136091730),(813,6863008529720864538671),(814,563016481593065532),(815,576493741612089370),(816,3473533),(818,3547447),(819,68726658187306),(820,4722848401019082522671),(821,1441218408057675823),(825,14020088512500852293692),(827,80273610948709),(829,68726658039856),(830,68723839295535),(831,70373106745392),(832,1292603466162044976),(833,3547457),(834,80273610948710),(835,21270183481367067735327128900281384994),(836,1089951383434608754),(837,4722884455657577725994),(838,576487143736950822),(839,15052993570294320398402),(841,1837515931799576582),(842,1139547610224918688),(845,30226244908203468663570448),(847,4722830383871055749134),(848,2842967),(849,3449175),(850,465521978325785433122104107090),(851,3514711),(852,70373106712624),(853,576493741612023834),(854,252231819058159630),(856,3514715),(858,1139547611231568050),(859,4722659247634904170513),(860,80273610948714),(861,66524816007215),(862,282281160218219465731658104847),(863,1139531116342124698),(864,125358889951436),(865,4362567727),(866,3449191),(867,1026941126060933320),(868,136904768463029),(869,4722884429816101527578),(870,2973999),(871,10552519497144876220463),(872,9335169515515353694236),(873,216198623455821838),(875,1094498968963309715),(876,576527279669837880),(877,757653760826863226768471777298),(878,157236001693722),(879,576529479565664348),(880,211692274780913678),(881,35063091988392191935791142),(882,3449203),(883,981870489264152590),(885,1288149352678916118),(889,576496490189807633),(891,10552519497144875737110),(892,1558314196654506013),(893,122408203798455938494070850),(894,8929088893177320439846),(895,576527279669772336),(896,396364600662245398),(897,235851082842137),(899,114362766901263),(900,70374851567638),(901,6862837384138931429398),(902,3800277003555106373646),(903,3800277003555106373649),(904,576509136654090262),(905,73449032767664997121982584),(906,114362498007115),(907,1121529913046376617),(908,777502514082242013876017578031),(909,623997044361322215168565248160),(910,16376553682),(914,931042139757982528364947710013),(915,981851245260578873),(923,810742502202146832),(931,3408064),(947,9187568538578396356792),(948,58337496888945382551404692),(961,9298280542513306992820),(962,1288131758479073302),(964,601707171482019217629267410998),(966,837749804301860922),(968,1558357077675171922),(969,1368201),(971,963869287847886934),(973,626472922447491476327232839853),(975,963849490866233359),(976,1135006073687965825),(978,1026919683100868776),(980,9003105606939157643476),(982,9298280515572117897345),(984,70374582861849),(986,1135006073687965820),(988,157233317068817),(991,1139544859096866925),(992,1121515066753458342),(993,111829881547431942942285874),(995,118761685704839),(996,133605830877331),(998,128107534418070),(999,157234122432526),(1003,139104932561077),(1014,68916852234211894783967389),(1041,216198623455789073),(1057,14362534027),(1076,11142090152090762821673),(1077,139104597278924),(1078,12886081585),(1079,196819561537603),(1080,76171514204247570609791144),(1081,1072111387911986405949902807054),(1082,166029410254865),(1083,599221316474133020535635976306),(1084,21542158358),(1085,16624574905800796888285198),(1086,1396163716999209010),(1087,157236270161942),(1088,103366643826715),(1089,3449209),(1090,2351232),(1091,116010826260627),(1092,1044953873759264896),(1093,62871116281949232743841937),(1094,1693419988130259032),(1095,119859250511899),(1096,50180385245266858240042181398203031566),(1097,38690090808156164995727385),(1098,7674566196924947456136),(1099,3121280),(1100,70373106745400),(1101,3383611),(1102,3481959),(1103,4722848400468722704410),(1104,9298028309041088176175),(1105,846816880412436791966988501014),(1106,73148129640485127040745618),(1107,105558955261975),(1108,1116998266677551168),(1109,136904500256972),(1110,1711489367120257131),(1111,11142297321521979711530),(1112,66527299117113),(1113,14351864157160289263626),(1114,1094478076094898346),(1115,1441222253865271343),(1116,995409880146993294),(1117,136904500256977),(1118,995404380105826446),(1119,157236270161934),(1120,138546787311639),(1121,11142315338119512449038),(1122,1094477525801844870),(1123,11437526296992653131814),(1124,9298276039463032791218),(1125,105557478801456),(1126,139102986346675),(1127,13423141001),(1128,118211527385238),(1129,157244525559822),(1130,101713416036400),(1131,157233317101585),(1132,13651113095329869389874),(1133,9003105606937009922230),(1134,139104596893867),(1135,38688024574646132289126426),(1136,9597616150),(1137,995401079087382592),(1138,1486308278656393226),(1139,950362888019001491),(1140,8929070911222122463402),(1141,10402922518),(1142,3449143),(1144,133605830647955),(1145,139104933011666),(1146,3416379),(1147,2580767),(1148,1134987379708313724),(1149,864771402066083904),(1150,76169447916704787734986908),(1152,136903627563143),(1153,125359158419665),(1154,139103523504288),(1155,139103523545288),(1156,1139531664957218976),(1157,133605831123122),(1158,139102919434394),(1159,1139536064748454042),(1160,3481903),(1161,7896026145071303049230),(1162,9335174016364055011498),(1164,1396217593001721878),(1165,106115221553297),(1166,1540297598853333017),(1167,1932092074401251350),(1168,68727262240828),(1169,9298280542510085726375),(1170,76473561092630749182853276),(1171,199018786103370),(1172,1139531665762640045),(1173,16980418780),(1174,3506368),(1175,1103452285168271442),(1176,3383639),(1177,139104060121269),(1178,70373106712623),(1179,576524531696025650),(1180,105560834596928),(1181,199018785882147),(1182,10552501459652729757722),(1183,1139536064883155144),(1184,3416445),(1185,1121530459983323305),(1186,16980418748),(1187,1139547611231617208),(1188,869297544769192109),(1189,133606032556210),(1190,1139516821147631770),(1191,869297543829495962),(1192,824241204979908742),(1193,14765531281),(1194,18136064257745605194104854),(1195,1139547611231699122),(1196,3416411),(1197,5132063721130307070606631761248429),(1198,1139547611231748312),(1199,19194404886),(1200,139101174407347),(1201,136904768676024),(1202,1121502422705283248),(1203,9150449853946866901047),(1205,1089987120515678387),(1206,1089990963436904531),(1207,1134992872366907451),(1208,4362534959),(1209,837755299443515453),(1210,9335169527061367193785),(1211,1134992875118403645),(1212,121510397894811),(1213,16644284545),(1214,2482304),(1215,11142671169219251716110),(1216,16309330130),(1217,1486237360491945994),(1218,106115422937269),(1219,16711983288),(1220,3481969),(1221,8412584595705812050080),(1223,74960522106096258303525032),(1224,1360122824748253222),(1225,136351858475181),(1226,1026937276830630030),(1227,3506301),(1228,576510784042360857),(1229,981884780365078567),(1230,74055635544825806093287538),(1231,1089977223501201424),(1232,103366643761203),(1233,103366642786347),(1234,102816753819802),(1235,216198623455821841),(1236,76169411027718040785748122),(1237,981883135527706767),(1238,1094477526070411402),(1239,2028404386284037923462673126735878),(1240,216198623187353617),(1241,2170465435547780508135207559380998),(1242,3416435),(1243,1121530463271714984),(1244,1116998267818156087),(1245,1630414672786972770),(1247,75263602093181566812913712),(1248,13651153631026661179442),(1249,13577366647032892629039),(1250,32340979549720044529565710),(1252,287236849089221406439034298385),(1253,1121521666239439051),(1255,9335173998771600531624),(1258,13208332681418425950255),(1260,11806492734451232464944),(1265,139104932503731),(1266,9335079442422691348680),(1267,1117027414004408500),(1268,990912328639144083),(1270,3481963),(1272,76473708765686722736128212),(1273,702640709861343247),(1274,32644945066126123295170586),(1275,3416427),(1276,139104060145781),(1280,102816283836554),(1282,1139544860908855483),(1283,1711436585058926652),(1284,1026919682631098536),(1285,1026938926634991766),(1286,7084252354570109820987),(1287,14430052502),(1288,118211594076295),(1289,100617260548230),(1290,7084387452663326171179),(1291,1657393389530382384),(1293,972895731106144403),(1294,118761685926097),(1297,8412710711340798935190),(1298,114362766647431),(1299,120410617782426),(1300,106115020226720),(1302,9150454358654328406176),(1304,14497194144),(1306,76472970796834135580672172),(1307,1094477526070542490),(1309,869297544030929050),(1311,14765596832),(1312,8929206035155875692742),(1313,1139547611231781084),(1316,1121530462131003561),(1317,1094477526070509718),(1318,1094495120471548054),(1319,1116992769119412278),(1320,1094498968963555482),(1321,139104597270716),(1322,118211594494102),(1323,819734300642893839),(1324,100065222246415),(1325,8154384215269987958920),(1327,157236001456153),(1328,1094498968359362743),(1329,2842911),(1330,120960037953681),(1333,1292566082363932698),(1334,136903627784342),(1337,1630371791766306890),(1340,1099011914909311159),(1341,102815746965565),(1344,11879637126),(1350,986403780672577675),(1353,14765719633),(1355,139104530112716),(1363,11806492703664504242205),(1364,106113609965617),(1366,109413756493959),(1367,1121523865061089449),(1368,1121530462936424648),(1372,101167352135848),(1373,4929100957977402257311998371430447),(1376,14161502355),(1377,15906570445),(1378,103366643630131),(1379,1612355193965133894),(1383,123617277192009961460531234),(1384,15638003879),(1385,9298276039463033012434),(1388,11585118260682304167978),(1389,106114483200145),(1391,14295892128),(1392,869297544366366874),(1393,1139544861982884040),(1395,1441187618577834009),(1396,1441220608355999797),(1397,101167352135815),(1398,117269494144196338226946082),(1400,9664208945),(1403,114362766442567),(1408,133055605555405),(1409,1288079527045734425),(1410,125359158263965),(1411,1139540462862344379),(1413,157240565358617),(1414,120960977666258),(1418,869297544769151130),(1419,5517293305408403032455648127361038),(1420,869295894427861136),(1428,118211594018951),(1430,6789212565475876470904),(1431,122105197422654854925770786),(1432,15906472107),(1434,1139516821147566234),(1435,1089975025887764626),(1436,8929066404872709161106),(1439,8929215044004330766538),(1440,846779546229678251),(1443,1121502422705299632),(1444,8929061901822569136274),(1445,1441253594174595120),(1447,11806492736650255753272),(1448,1441220604597854256),(1450,1139547609687875765),(1451,8929070911221921120426),(1452,102816485294234),(1459,819754099772031030),(1462,139104597278893),(1464,130306826453197),(1465,1094478076094898330),(1467,133605831155925),(1468,869297544769175725),(1470,100065692762251),(1472,14362787863),(1473,139104932790485),(1474,1089992070801309901),(1475,981904030141407378),(1477,1089990971088363721),(1478,15089887047994768236578),(1480,157236001693710),(1481,12765709912188457246749),(1482,1121502422705299616),(1484,1026942225639629000),(1487,1121529913046376658),(1489,1099011914372661460),(1490,851282596369686674),(1493,1139531665762771132),(1495,9335169527058145902764),(1497,12618090910408166268950),(1498,139102986313901),(1499,1094493471136882835),(1501,103366643761299),(1503,37782879880552540019073050),(1504,968388282651123847),(1507,1103514961828012178),(1512,1094498968963571890),(1513,73450582456316567458594962),(1517,8929061901821495361670),(1518,2089335797133173826439968242941962),(1520,837748699420827695),(1521,16309174450),(1522,15369437304),(1525,11437499272096421175334),(1526,29922832695026112912244742),(1529,134706416558269),(1532,120410080493661),(1535,1089992620221554834),(1536,1026942225572167837),(1538,4783645972654636619433760449874160146444328970),(1540,1139547610224992416),(1541,1121521666306547872),(1545,119311374540934),(1546,1089970077414260850),(1547,837768498281513018),(1548,133055739748507),(1549,9335169527061367193780),(1550,864790096045736000),(1552,76473487157030168680571050),(1553,995415378779332754),(1554,139104596877450),(1556,73146948904731627220058258),(1558,9298248963432396005392),(1562,1139547611231781052),(1563,819718361281486902),(1564,435806883542358030672054009992),(1565,869297544769216672),(1566,139104597016748),(1567,869297544567799968),(1570,1121502421899878560),(1571,1139514072234369196),(1573,972895731106365586),(1574,136905573728423),(1575,13577348633185682464815),(1576,1139516821147680944),(1577,1139540463399272636),(1579,9335174003719671251113),(1581,990912328639144093),(1582,75264044968212307621019794),(1583,13355929156955920621615),(1585,1121502422369714342),(1589,869295344739156113),(1591,134704335896755),(1592,7969930294126457864256),(1594,75263602232830543892242582),(1596,8929061902373466046630),(1597,1139544860439052460),(1599,918845935957803149),(1600,819740898048262171),(1601,7121262966551994310710),(1602,1026941122302419098),(1603,1026941675883913376),(1604,1026938926500774048),(1607,9298276039463032750258),(1608,102265051635847),(1609,102258474147863),(1610,102266795671575),(1611,60755865077534504210538554),(1612,13208386729564038815782),(1613,18112901908010467452966108524538298402),(1614,9150454358654328373421),(1616,101167351849095),(1617,109417084698887048829337642),(1618,648550785223090219),(1619,138555109113961),(1620,14462490573459618586630),(1622,136355683123305),(1623,16643866729),(1625,1116991675178483832),(1626,9298122849998177460310),(1630,103366643605651),(1631,1139540462795235515),(1634,13651113095330339184727),(1635,106115490054289),(1636,117661100073106),(1638,76171477310752275358351477),(1639,124806650757288),(1640,8412557571359201657000),(1642,1135041812513841332),(1647,9150404784419448447030),(1649,136903225057464),(1650,12618090910408166268953),(1651,1117010367546597430),(1653,13872528070710125191224),(1654,1099011914909573335),(1655,1094495120471548039),(1657,1094498968963571829),(1660,1094477526137757831),(1661,68915671629080378624761991),(1662,1121515614361501830),(1664,76473708765672976156090523),(1666,103367622207080622914215958),(1667,936859786657513607),(1669,2028374673607142817089751238328326),(1670,120410617364555),(1671,968375087236694151),(1673,11437499272096421175318),(1678,98967590600810),(1681,119857236893723),(1683,15385287152004944511023),(1684,1139547611231748280),(1685,1139516821147631786),(1686,1139544861982597307),(1687,14361747479),(1688,837769589873303595),(1690,117660226895895),(1691,6845554711),(1692,30239724199959),(1693,3948013091778749390865),(1694,837748699420811279),(1696,98967590600806),(1697,1139516820879220896),(1698,66527299051575),(1701,648550785088839695),(1702,1116992771199459367),(1703,1396163716999208998),(1704,3367548648892260790728930442054176270729756678),(1705,1441222253865304111),(1706,11806492703664571342873),(1707,1819518574713471015),(1708,14942159963120948363279),(1709,16711983320),(1711,105565532856492),(1712,13356005718149585920047),(1718,6863017558368784269427),(1720,1117010369292337312),(1722,1914089222441812010),(1723,14351864159359312551942),(1726,14496825489),(1727,1026939473034977425),(1729,103916131229862),(1730,8966135553199758000274),(1734,1121529912375124149),(1735,1121521662279524497),(1736,73146948904729977818603692),(1739,125359091286228),(1740,921139219441970303187357696050),(1742,1139547611231649980),(1744,1693419988130259000),(1748,1121521665501135008),(1750,828762946549137542),(1752,247607957310063223079140941863),(1755,1121521666373189789),(1756,1121521665500774557),(1757,4125806661722910743014263376384913609589063714),(1758,139104933011634),(1761,9335151504965135564988),(1762,950361788171845811),(1763,136904768684089),(1767,91276150149420264703877134),(1768,981902378725490711),(1769,119857237680263),(1770,8707655931444491026493),(1771,1139547609419653304),(1772,3948013095078022471697),(1773,136351925076011),(1777,1094478076094881946),(1778,74960116241692341310070841),(1780,1139540462795194525),(1781,93698687838172068329078806),(1783,108203104088588605979025455),(1787,113648177466575609580175416),(1790,139104597057717),(1792,12148154512),(1793,6862891436129948917787),(1794,869297544030847121),(1800,136347495620631),(1801,1117012566838542363),(1803,10552186176340115013647),(1807,8929075414271926919334),(1808,7121285486748886106257),(1809,1135026965348057115),(1813,1139547611231355048),(1816,4243161012903638163478),(1817,8965959893569615552647),(1820,1135009369000632363),(1822,1116958686003912803),(1825,76473745663672971553079447),(1828,76471679376112044857458838),(1829,130304007536784),(1831,981886983817609243),(1832,76171514204243722117767348),(1834,13356040359),(1844,175926222979119),(1845,111226488643368591183708176),(1847,1067478468093370536),(1848,1139516820879220880),(1849,66499000581471836478521478),(1851,11879669898),(1854,1288162541986045978),(1858,86447494243329625943932975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2542921 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f440582210039 0xc462a383110b92 0x7822e4c3cd18fd 0xbe40f9c09903e6) (w 0x157c17f874107e2 0x7411086c300fa 0x20442f4851f01f6 0x32411c85470622)) (q (w 0xc40118ca10022 0x14541cf809f00ba 0x93c14a82590f06 0x30244824007800e) (w 0x4a445d8b828623 0x12dc26383b48a8f 0x203445188008f8b 0x72410a867f1147))) (q (q (w 0xbfc19685b50f4a 0x12ec2f185dd0d46 0x11ac45589cb0796 0x151c1f787c509c2) (w 0x24a20e4c05d130e 0x72400345b5898e 0xa64064824f04b2 0xc401180e51942)) (q (w 0x1e1cf809f052a 0x20e204fc47901d1 0x1dea0e4c83b00d2 0x724081877d00d2) (w 0x1de4081883680d3 0x1d1c2f489b500d2 0x10340e4406980ba 0x1b0c3e541c98ad2)))) (q (q (q (w 0x2bc433f48ef901a 0x245e21e842a91ff 0x375a494c2211021 0x33f42df49698902) (w 0x335450e80e8931b 0xc4c68cfd0ece 0xa5412c8257000e 0x7041f24767849e)) (q (w 0x9643c1876706ae 0x11423b3c24f052a 0x18040748907096e 0x9643b3832719fa) (w 0x261c003800304ae 0x22e43124767852a 0x261c6718525072e 0x271e4118738937b))) (q (q (w 0x26f449f84cd00d1 0x16fc2bc85c3130e 0x4fc2518068899b 0x3ec17c805500c6) (w 0x39ca02ac05d0bd2 0x1524e6c0030242 0x166426680c9018e 0x32411c85bf0af2)) (q (w 0x96412782950ece 0xe1202ac257000e 0xf44629438588ba 0xda41d8838507de) (w 0x261c0018055013e 0x15612b8295000e 0xe1403283d307dd 0xc04f83690762))))) (q (q (q (q (w 0x2fcc4e6806880cb 0x32403285bf0af2 0xbbc1788987065e 0x1c3b3823900aa) (w 0x238412c8257052a 0x1563b3805d0192 0x19652d809f01dd 0x1382034c00319f9)) (q (w 0xc03280690802 0x39ac3a04065930e 0x194436851f00fa 0x14940e381330daa) (w 0x32412b83e50382 0x1e0c28a805d000e 0x1d9c00e824f052a 0x1e043805504b2))) (q (q (w 0x53202ac86d0d51 0x183c45f40658192 0x1f3c3c040698352 0x34c0a840878ffa) (w 0x3be30787ce813f 0x32414f82390cbd 0x1dbc5818800838f 0x4a46dc42578e9e)) (q (w 0x2961c880a4870b 0xe460db89a51411 0x15621e8c3a714e5 0x23a1e9c389071a) (w 0x22f2047cb95064e 0x2a0472a8b071942 0x5ec0478a3b10e2 0x1bda047c2cd16f2)))) (q (q (q (w 0x12840d483e58c1e 0x136c67e80b50172 0xd740dd88891236 0x341668a811572) (w 0xa6401780c9003a 0x387c0fb8712805f 0x16946358b9506ba 0x340ad8c63059a)) (q (w 0x13362c784088533 0x15d2292c1d51045 0x14943bd430d861a 0xc36385830d0e42) (w 0x149671c88230e81 0x56411c80c90619 0x31e4266830d8a4a 0xb345a382151c02))) (q (q (w 0xa640068c630192 0x532385c01d005e 0x2f847018ca507c6 0x56411c80c9061a) (w 0x272c64884a2861b 0x251c721898d09b6 0x564279830d0b1e 0x2dc00682cd130e)) (q (w 0x318c166870b1c3e 0x740178299001a 0x17442538c0a861b 0x19a443043e3912e) (w 0x34a42bc83e30ffa 0xbfc70f81c10b7a 0x2e541ae8b19078e 0x318c11c8299061a)))))) (q (q (q (q (q (w 0x341668987005e 0x2284106402f803a 0x1ff4173866f1222 0x33cc39942999c72) (w 0x12ac27585cf0f3e 0x2efc6b0853d095e 0x1f439d87210e3e 0x27b430787050426)) (q (w 0x19bc338889b1222 0x2f846528e0305ce 0x8346a5897e861b 0xf8c693864a87c7) (w 0x149c23e8d3489d7 0x1cac29e807d137e 0x56418684eb0fee 0x7dc596430d82b6))) (q (q (w 0xc341ae81b50e17 0x6242d282ff0532 0x11f463a42998472 0x34d44d8430d801a) (w 0x1f404f47138e56 0x27e39087430ee2 0xc3c3b184af1061 0x1944307809f09d6)) (q (w 0x56c0ac871307c6 0x27e5a38b95042a 0x27c13c82991245 0x8e41508189003a) (w 0xc3400682cd053e 0x88c275409f805e 0x385c10942998e62 0x19bc33889110c1e)))) (q (q (q (w 0x13ac6528e0305ca 0xce45ca42998532 0x25f41f142e582b2 0xa6417f8b47042a) (w 0xa7c11c8189003a 0xb3401782a1061a 0xb96006809f05ca 0x31ac0b28d431659)) (q (w 0x6d458c44eb82b6 0x2f84389476786ba 0x27c27582e50e27 0x62414f801d0b4a) (w 0xc3400682cd0542 0x9e4385402f805e 0x16945ca835d18d6 0x9ec626409f859a))) (q (q (w 0x56c2cf835c85cb 0x17c4659430d859a 0x31ac6a1816509d7 0x27a2cfc3d702b6) (w 0xbc2cf830d02b6 0x11f414c8712813f 0xa7c11c8189003a 0x2abc17f83390542)) (q (w 0xa840da81bb06ae 0x194214cc2cb013e 0x27d439d430d87ca 0xf8c70182230aae) (w 0x12841ed83a7061a 0x2d405c80751156 0x137c67e88430e26 0x3240bf817b08fa))))) (q (q (q (q (w 0xbfc19c85d90bae 0x1d9c1ab8c4d155e 0x67c0da81bb003a 0xbc165809f0312) (w 0x324448640758532 0x390c38b837319fa 0x251c1d0817f09e6 0x34a40e083570672)) (q (w 0x1d46318c79016e 0x1d6165817d0532 0x1d9c1ab81590679 0xb2c0bd817d036a) (w 0x742f685248377 0x56419e8b47042a 0xa84064817d02f6 0x27c03a802f0376))) (q (q (w 0x4a41c941bb8596 0x6ec1e388fd0902 0xb2c0bf817d00ea 0x17645d18c7880eb) (w 0x4a427380cd0842 0x31e2066c359120a 0x6d4066836f152e 0xf5c165817d06ba)) (q (w 0x376c43a40cd82fe 0x88c4d341b5803a 0x1dfc080801d1bb6 0x1fec39f80cd02b2) (w 0x27c01780750be2 0x1f3c4bd877e80eb 0x6d403e86510c1e 0x742f887fb0e7e)))) (q (q (q (w 0x6d60698196819b 0x33604f80cd005d 0xb347388e2b04c9 0x6ee0668075013e) (w 0x1b4a14cc59b1bf9 0x1e04080807d1c72 0x7458c822302b2 0x17b40dd87fd0e82)) (q (w 0x27c03a80cd059a 0x11343cf402f805e 0x4044d3407580fa 0x33669d885c813f) (w 0x4920ddc1c70bd1 0x178c5b987c9096e 0x71e0ee81f512ea 0x20bc03e840d04e5))) (q (q (w 0x17c439f876110c6 0x77607d88bd06ea 0x1dfc43189c9105d 0x28142bc85f10e7e) (w 0xf5c20c89ab03ba 0x2c320eec23902b2 0x282c0ee84b701e6 0x22d459a82951a02)) (q (w 0x740ac81c71a56 0x13cc2da8327128a 0x167c73882cb09d6 0xc9c08a800d07ae) (w 0x3142079c00d07ae 0xc9c73880f3035e 0xbc00683d70b3e 0x3ce00382a0801b))))))) (q (q (q (q (q (q (w 0x248a08ac2cd18c6 0x7bc04741af859a 0x6bc7248c5103f6 0x3408a82cd000e) (w 0xc9c220408f805e 0x23c4a489850a86 0xbc0068115059a 0x210c05a8a00811f)) (q (w 0xa7c317847d19fa 0x23c12c8cf91292 0xbc00682cd022a 0xcc0188a4a801b) (w 0xae0158e32805f 0x23e17981f11979 0x7c41c88ccf1295 0x9f40db8259146e))) (q (q (w 0xbcc04781e0816b 0x2d45b941158012 0x2d612c829f0546 0x456002811507cd) (w 0x36140d7c49b1329 0x15c42828a611216 0xac0178259038f 0x1f1c2dc82d883bb)) (q (w 0x6dc05a811503ba 0xa7c2b8827f0546 0x13cc00683e704b2 0xac0d78dd2816b) (w 0x298412c890b005e 0x117c4ca41af89e6 0x3a40308059036f 0x298448581af02ee)))) (q (q (q (w 0x26a40c1811509e6 0x60419682590656 0x68c6c14177801a 0x21e46a941af82fa) (w 0x117c282899483bb 0x4e42798a610ae2 0x4640308059067e 0x9640d78177001a)) (q (w 0x7209cc0b50922 0x3ec09c88fb03ba 0x32408a800d00ba 0x3a209cc2ff016a) (w 0x15c44858505036e 0x16c03184f314c2 0x45409c8a3702d6 0x200202dc259016a))) (q (q (w 0x26b209cc74f0f62 0x45412c84f3038e 0x394015802f0006 0xc6a015c0b500b6) (w 0x2dcc07d80c9001a 0x297a015c0b50056 0x24d409c402f8d02 0x2ae415280fb00ba)) (q (w 0x5ec00e800d05ee 0x20343e1880280b7 0x2d640588091002 0x1a2a09cc05d1269) (w 0xbe425281cb074e 0x2d42b584071616 0x16c425d86310dca 0x1d3c400880d09da))))) (q (q (q (q (w 0xa9409c880b1012 0xac11c800d00ba 0x20242d0880c8273 0x2e120bbc05d1016) (w 0x60461041af897e 0x71e0908688836f 0x77659881b70a9d 0x370a0e3c11f038d)) (q (w 0xa720f8c36b0b32 0x242cb40f381e6 0x67c16780f284b3 0x2141fd88b884e7) (w 0x140c73742cb86fe 0xbce2c7856e859b 0x1612186c36f152d 0x17bc5a7431b800a))) (q (q (w 0xcfe2fa8d528657 0x7c21b7c7ad00b9 0x142ed41f186e2 0xe862fa85f28723) (w 0x119a1c0c36b0701 0x18426943db8bda 0xf960fb879a87c7 0x1b7a0eec1dd0a95)) (q (w 0x17c437f43e78bda 0x102e1b1840a889b 0xb2a1c2c7dd0709 0xcb44ad42cb86d6) (w 0x9262f8824888cf 0x12461a0805d0691 0x1b621b7c36f07ad 0x17437e449b8be2)))) (q (q (q (w 0xe061b88380897f 0xb2a164c2c9139d 0x13640ef42cb86da 0x119e0c0846683bf) (w 0x922269c05d1575 0x24a400e42498b4a 0x14961ba845689b3 0x13822abc5171125)) (q (w 0x264c4a445858576 0x167e0ac84e48b2f 0x16863e7810114d5 0x17c43bf81010ff5) (w 0x176e2f8873e8baf 0x186a2f7c0c902a1 0x18222f9c327128a 0x172c20684a712b2))) (q (q (w 0x1dcc25787548beb 0x186e2f8877e8c13 0x3ca317c5f10ff5 0x3bc32846818312) (w 0x1a262f6878081df 0x25b236cc1831155 0x72649b89b50392 0x53a36fc8cd0f49)) (q (w 0x1fea37ec48f14c6 0x28b237fc74d0582 0x393c0a7470b864a 0x9742bb464f8c9e) (w 0x34428f47138846 0x1d9e134824c8e2f 0x1baa3b8c0d102a1 0x259c3e84783910a)))))) (q (q (q (q (q (w 0x1eb634188b68f37 0x7fe6ce81ff1485 0x1be23d8c0d10e9d 0xc5c3fe47c9880e) (w 0x22e2421c96f0eda 0x3c423048719356 0x128c5ff84a481e3 0x1f7c06b875a90f3)) (q (w 0x5140068152910b 0x22262c88372828b 0x132c16a8a3f0341 0x100c2008c888343) (w 0x96c2118be285ab 0xd5612183548847 0x103407680f508ad 0xe761ce852a81eb))) (q (q (w 0x217a44bc07d0bb5 0x228640587e113b2 0x1ebc40f8c9b10bd 0x13e428b851b0a32) (w 0x184a45ec55f0aba 0x196a45fc40d13f2 0x745c081b7032e 0x22fc02e800d02b6)) (q (w 0x7bc0fb81fb042a 0x271a0cbc40d0892 0x56c442865b03aa 0x103402e800d0d4a) (w 0x19c17c87f48d4b 0x15e435284d701f6 0x65c27685df003a 0x7dc0fd821509d2)))) (q (q (q (w 0x12dc26584a703de 0x30d40bd839d176a 0x1fda033c1f703f6 0x65e07d810505f2) (w 0x7431881b70d9d 0x17400686b302b6 0x13a40cb84d7091e 0x7bc20680670ef6)) (q (w 0x7ec61a839d0996 0x5ec25384b703ee 0x1c3c00e4067976a 0x8b43ec8dd10e66) (w 0x65e10a805d001a 0x177c5ab85b701e5 0x143c0c486090fde 0x16c42e68631113a))) (q (q (w 0x14540f78181032e 0x7dc0fd8c350892 0x20e441b84ed0996 0x19e5da84b700ce) (w 0x24b43af81030e05 0x34ec32d4197845a 0x8d439e800d036e 0x7bc10a801d032e)) (q (w 0x132c3be84b71076 0x7ec61a885d176a 0x20b2033c06703ee 0x624371439d9482) (w 0x16dc17a80f30472 0x54c2ef84ed0af2 0x14540a288291056 0xe5c033839d1482))))) (q (q (q (q (w 0x130c0f78183120e 0x12dc0fb81fb186a 0x33439e4067976a 0x20ec10a87cb032e) (w 0x2ed4265877d096e 0x3360fb81fb186a 0x203402e88d50b85 0x65c00681b6832f)) (q (w 0x7bc10a80cd0ff2 0x19c0fb81fb186a 0x60c1a98310819b 0xd4e3508456832f) (w 0x65e03381970b85 0x1dcc20681b50e85 0x2ed425b84cb094e 0x17d43548802836b))) (q (q (w 0x1742e182a5036a 0x3340338215032e 0xba0cbcbb5096e 0xbe407d880300ba) (w 0x7bc10a87ef0eaa 0x340fb8bb5096e 0xbe03385c3054a 0xd2c46c89a10fd1)) (q (w 0x1acc35786830dca 0xbc2068103091e 0x15e425381ef042a 0x7dc0fd8bb50bbe) (w 0x170c152800d00ba 0x10342a4402f80ce 0x1db43b982f905ea 0x132c25381ef005e)))) (q (q (q (w 0x2ed42ef8579096e 0x1db2017c1f703f6 0x8dc24741b5836e 0x7bc0db42378206) (w 0xe760fb81fb186a 0xea211bc4a7046d 0x8b400e85b10c62 0x12dc10a82370fd2)) (q (w 0x30d40da840d073a 0x7bc5da84cb03f6 0x1bf211bc02f03ee 0x1cac00e810300fa) (w 0x129c11b805d045a 0x30d40da840d073a 0x7bc5da84cb03f6 0x19c6e3802f03ee))) (q (q (w 0x6d40db87ee836b 0x7bc0668197005e 0x12dc0fb81fb186a 0x232c400402f976a) (w 0x170c1528153001a 0x3dc0338215005e 0x7dc0fd8183186a 0xbe5da84b70986)) (q (w 0x241a033c807120d 0x176a066c4cb0eee 0x348c72740f782ca 0xd6c0178a2c832f) (w 0x6d60068181066e 0xf6117803d00a1 0x712028c05d0f05 0x75435541c58b1e)))))))) (q (q (q (q (q (q (q (w 0xe760ad8232846f 0x16d40c188ab0c01 0x2bc42ae43a9865a 0xfc402e81770802) (w 0x3402e85cd1312 0xbd411c853b0af2 0x138419685e303ea 0x6045b683a913ce)) (q (w 0x24f426b83f48753 0xe642dd8099195a 0x26ac45c89071826 0x8842ad85151ba6) (w 0x183c3728989016a 0x60c0d484bb0b9a 0x1754253800d00ba 0x7407d820103f6))) (q (q (w 0xcb417c82f50472 0x132c25b853b03ea 0x117443841fb8752 0x60c0fd8a2301e2) (w 0xbd4261842b0b6a 0x7d41968bbb05f2 0x4a41d484cb096e 0x7ee1d484c30306)) (q (w 0x14ac1cb89bd01c5 0x21cc152807b0b86 0x12dc006805d1cd2 0x5dc00e82210d06) (w 0x3c402d85b10472 0x4a40bd8391122e 0xea426184b70af2 0x1b640c1800d00ba)))) (q (q (q (w 0x6040fd8c1b0bbe 0x16a071c5b5065a 0x23c003891701e2 0x306c2ef86d901c6) (w 0x16d40c1818103f6 0x1e1d484b7065a 0x7d40b58c350a21 0x1c45a805f022a)) (q (w 0x137202dc00d065a 0x23e0c1817b0a52 0x38e0fc80970469 0x21b410181cb0d19) (w 0x174071809d00ee 0xcc0478129003a 0x60c15081890f26 0x328426584c70986))) (q (q (w 0x1de0068c3507d2 0x16c26584b700a1 0x14603b80c9001a 0x1dba03bc5a70a19) (w 0xad4160876b001a 0xb4461d408f8e86 0xee41e1853281c7 0x6cc0d5850e81e3)) (q (w 0x356c13e84f0822b 0x6ce6ce8947038a 0x1fd20fdc8db0b7d 0x1f82100c7f709da) (w 0x88c00e4235986e 0xe5e0ea88ae84fb 0xe1c408880715c5 0x14f429d86430af2))))) (q (q (q (q (w 0x18fc6ab8c98870f 0x1ffc40283870b16 0x17425d86c51106 0x1504321849b0a2e) (w 0x17721c3c53f0a7a 0x1234408853b11c6 0x14f41c38433086e 0x15e402e85cb12b2)) (q (w 0x1ab21c3c8090c86 0x1742d8439980f6 0x2db41e5854e8753 0x191c0ed43b98bba) (w 0x10ce20f8b2887eb 0x37ba0d9c1ff0365 0xc846f141ff8a2e 0x154c4dd83ee88af))) (q (q (w 0x14fc205445d87e2 0x1a2c299845303ae 0xfbc3a783a701a6 0x443c788050802) (w 0xe340d486a71002 0x22740c48c990c1a 0x1742e689ed0066 0x34405880d09da)) (q (w 0x24bc2dd4033810a 0x203c019846b0896 0x326430685150a2e 0x202c27688010312) (w 0x1742e6889d101a 0xe943634033801a 0x200c20080310046 0x159411c840d0546)))) (q (q (q (w 0x201c2dd857902ee 0x2034404880b09da 0x16321d2c46b001a 0xe9c3038a730de2) (w 0xffc60e83ef03c6 0x9b421a838f1492 0x112c309856b0af2 0x3264286818d06ea)) (q (w 0x16943e083a50a2a 0x1eec042878f100a 0x2034404880b09da 0x26d42e689ed113a) (w 0x11ac006805d0b96 0x21aa0c6c00d1152 0x2ecc45181af11c6 0x15ec15088110192))) (q (q (w 0x126c44682a50af2 0x203409986f51012 0xe96006805d1002 0xbc440883d110f1) (w 0x8e409c805b016a 0x2d2415182cf19a2 0x13b43dd88070542 0x3440688091016)) (q (w 0x272c5398c708273 0x2ecc45183ef074e 0x100409c80c90062 0xcc0c683a5101e) (w 0x172c35389ed136a 0x202427681a90b9a 0x17440687bb1016 0x200447d8085100e)))))) (q (q (q (q (q (w 0x11c41c34033801a 0x1dbc29b8091101e 0x1d3c1f784af074e 0x100404288070062) (w 0x1eec3f4880b03aa 0x17344f681a90c1e 0x321209cc00d00ba 0x404401876f02ae)) (q (w 0x8e444f80fb09a6 0x1eec40581390546 0x343f4880700ba 0x4e600688010056) (w 0x7f440880510bc5 0x14ec29e81570b92 0x85429b809d0132 0x7542e6868d13da))) (q (q (w 0x289400e83a71016 0x100409c8189004a 0xac3f4808500ba 0x3447d8033001a) (w 0x10040ab8ade8067 0x75443a872c80a3 0x3402e85cd1222 0x74006880b0fd2)) (q (w 0x1cb407d88d6813b 0x2f742c188e28273 0x201428f844f0c1a 0x34208805d0ffe) (w 0x75c250807d090e 0x5dc3458407039e 0x21e411c83a70ad6 0x183c39681391402)))) (q (q (q (w 0x1742e589b5125a 0xac406880909da 0x2004019809d003a 0x52a09cc00d1016) (w 0xeac00080ab01b6 0x1034309826d00fa 0x13b409c80b51006 0x183c35889b51012)) (q (w 0xac406892d0b96 0x1ffc02e8285003a 0x1cb447d80110f1e 0x2004019809d05b6) (w 0x216a019c00d1016 0x27629b868b0a7a 0xef40f686330759 0xc4c3bc40b589f6))) (q (q (w 0x14d427b84ed0a46 0x12c0b081ab016a 0x16c4329820f0d1a 0x2d613785cd13da) (w 0xeb439c83bf0125 0x1a6408a81b11306 0x13f420886051366 0xbd411c85670ad6)) (q (w 0x58c0e5853103ae 0x26d42e6889d016a 0xbfc354826f0b96 0x6a049c3610cfe) (w 0x4e639e80b580fa 0xd8404988490f56 0x207409c40938b62 0xbd420886568273))))) (q (q (q (q (w 0x1a2c08a81cb1366 0x26d42e6889d09da 0x1cbc39c818d8b96 0x24f42d8813911ae) (w 0x19fc17f86a904de 0x249c2e689ed1276 0x3ec08e893d0126 0x24e2e689ed090e)) (q (w 0xd94291818d0271 0x14e40f1879f09f6 0x72c0f0820f0a6e 0x19fc13782ff05f2) (w 0x194c00e82850d52 0x17344f6893b0b62 0x21e41d3800d00ba 0x4402e82850126))) (q (q (w 0x74496860f0c32 0x884015800d0066 0x2d2049c033003a 0x1e9c39d80b5843e) (w 0x16c4049881b108a 0xcc00e800d00ba 0x12e445284e28127 0x7415287ac831b)) (q (w 0x233c01182a10b62 0x8e006805d0076 0x22f429985530a19 0x297c3ad403b89da) (w 0x73c01d41ab9052 0x227409986d5013a 0x1d7201dc5cd13da 0x20b204ec82b14be)))) (q (q (q (w 0x27401d81b19cfa 0x1384242842f0356 0x183c17c849901f6 0xe9c006805d0352) (w 0x39dc0f9403b8442 0x7ce51282a083db 0x78c45e845d1931 0x10bc01a818919f6)) (q (w 0xec242837506e2 0x27b444e81330daa 0x126427082210b9a 0x2740d884ed03e6) (w 0x183c17c80fb0356 0xac006805d0352 0xec42988aa8077 0x13840d884ed14e6))) (q (q (w 0x3ec0d5809d0932 0x1b0c17f826f05f2 0x17344f681a90c1e 0xe9c015800d00ba) (w 0x8c04282a503e6 0x1742d88683116e 0x257c17c403b801a 0x183c06486c305fe)) (q (w 0x78e006805d0352 0x13b464c8a73194d 0x3ec0d5809d0362 0x248c36182ff05f2) (w 0xdfc01a8189053e 0x78c0f9803b074e 0x7445b82a503da 0x6a430780850046))))))) (q (q (q (q (q (q (w 0x27b444e85b10d06 0xac006805d0b9a 0x4740ab818c8047 0x10040158b010046) (w 0x1b0a011c0330126 0xd600e81ed14f6 0xc61f7803103e5 0x1f141dc89e709c1)) (q (w 0xee001829d049e 0x1f14003892b0dbd 0x67c003cab90056 0xc401580030076) (w 0x9cc003403b810a 0x100415280310076 0xc0028093010a 0x1e00180050046))) (q (q (w 0x16c434188b70039 0x1c011c00d00ba 0x1e00280030066 0x20643d188410169) (w 0x3314412403b8e72 0x13f427b88331092 0x3402e80548127 0xa9400180050066)) (q (w 0x2760e485ca80ab 0x1cc440987950169 0x7400180050066 0x172c4da80930b62) (w 0xac003800d00ba 0xc401481f2831b 0x1ce43e1873a8063 0x206c3d3801a8357)))) (q (q (q (w 0xec0d587c300fa 0x205405a87328077 0x63402e803b0f32 0x140198af1003a) (w 0x26d404985b10006 0x1c006805d0b96 0x1eac09c403b8056 0xcc578801d0076)) (q (w 0x24c2d88003000a 0x3402e85cb136a 0x2baa01dc0070056 0xee02a803b0472) (w 0xc2402ac66b10b1 0x3402e85b10d06 0x4e600180050066 0x218c41e8ce50ec1))) (q (q (w 0x15f434d418d905e 0x313c44683770786 0x1d7c0768221089a 0x4e43aa87530ea2) (w 0x24b43538089031a 0x24c09986f50daa 0x15401d85cb136a 0x17400385b10d06)) (q (w 0xc0028033001a 0x313c1e1869a8273 0x11bc2368221089a 0x39a20c6c7530ea2) (w 0x15aa0c6c18d0582 0x4246a880010a16 0x9bc15e80f5008e 0x1b0c7348a5f0036))))) (q (q (q (q (w 0x1ebc3b0840d0442 0x20bc40f8863107a 0xa1402a8139031a 0xc00280330022) (w 0x1a9c307808905b6 0x16c43298683125a 0x26d404981330daa 0x1c006805d0b96)) (q (w 0x46015801d0076 0xd41da88b91755 0xcb42cc83fb07de 0x140198923189a) (w 0x2ab401d80850006 0x33ec0128cf9000e 0x441398ab901e6 0x140118032804b))) (q (q (w 0x9601282a50006 0x1a9c6ad846b19c9 0x1d6453c8c15125a 0x14140c18827106a) (w 0x34012818509fe 0x1e0088273000e 0x38e441f810f0bcd 0x2d42d8402583b2)) (q (w 0xee69a85e8806b 0xed202ac2a50045 0xc042c4e10792 0xbfc47f40898252) (w 0x3402e8169027e 0x65c32f803a81eb 0x2e641e680f51086 0x8e404484831156)))) (q (q (q (w 0xcc095800d00ba 0xc400280c70006 0x163c5f185050252 0x142c884270b26) (w 0xc002803300aa 0x14213871d0077 0xdac240838e8113 0x38c201dc03b0112)) (q (w 0x20d442580d308d6 0x2263f987591ab6 0x183c0cb80910ded 0x3d602e892d0bd2) (w 0x5f416482390049 0xa9463c829d0442 0xcc006805d0046 0x9600e8003000a))) (q (q (w 0xa9455c82e504c9 0xcc0128023033e 0x8e01d8003000a 0x340118d3501e9) (w 0xec00e81450112 0x272c01840239202 0x138435482a5130e 0xcc003802300ba)) (q (w 0x3400180051202 0x1aa41528e50804b 0x151c1c785910b3a 0x3402e88ab06e6) (w 0x261a01dc3f907fa 0x210c1a440899696 0xec01284b70972 0xcc2d886830112)))))) (q (q (q (q (q (w 0x1740118003000a 0x964808007001a 0x16fc2bc85d109b1 0x4cc3828899054a) (w 0x129c012800d00ba 0x1401984b71086 0x1c01184b90006 0x12bc3bb403b9202)) (q (w 0xec45587590fe6 0x183c0a284b50972 0x8c006805d0352 0x4a01dc901000e) (w 0xa940698a5f0216 0x205c3f989870eb2 0xc2009c4f50f3a 0x11ac00989cb00aa))) (q (q (w 0x18840a2803b09c2 0x16c434181a90c1e 0x8c00180050066 0x2404003800d00ba) (w 0x4c2008af08027 0x144808033004a 0x8546ea40138006 0xea2011c34b068e)) (q (w 0x3945084025801a 0xbfc02f88428063 0x23c67587788077 0x15ec2f881330dea) (w 0x22bc35e40558efe 0x61a02fc1d51186 0x5cc31b8d59066a 0x17c10c821d0bfe)))) (q (q (q (w 0x135202fc1d51ac2 0x23ea044c32711ce 0xb5207ac8f90cfa 0x1c463d412b82ae) (w 0x100c1fd81a10886 0x215a038c4cb09ce 0x34441141398d3e 0x219459a875f0396)) (q (w 0x343f181390bda 0x2ec3e5822300fa 0x388443b41398e7a 0x1d7c1cc8c38827f) (w 0x8bc16981c30e16 0x343f182a5182a 0x4e40ad813f1c0a 0x4e611c800904a6))) (q (q (w 0x23b4149819310ad 0x343f187cb0c56 0x54403e899e827f 0x1f2c0688359027e) (w 0x9dc59b82390fc6 0x1d7c006813904c6 0x3438b87e28273 0x2994455413f8ebe)) (q (w 0xa2c4c5416989ca 0x6361118822830f 0x61c0ad873d01a2 0x219469583270396) (w 0x4fc2f885ed10c6 0x4e400687e31096 0x17a209fc7cb0ebe 0x19143be83251102))))) (q (q (q (q (w 0x34409c85b10c62 0x20ec3af800d0fc6 0x218c1888864833f 0x68642585f10bda) (w 0x71c50282cb127d 0xc9c4a68165133a 0x2fe42e941ab9096 0x172c29e83e31282)) (q (w 0xbfc190885d1402 0x6ac43288eb05ee 0x34409c81a1033e 0x1f439e800d0fc6) (w 0x56c3af87cb027e 0x1f2c09f807d0e7a 0x4fe4ce85e08273 0x56c39e82231a75))) (q (q (w 0x1fe43e5885d0342 0x1d7a0cfc83b0272 0x67c00687e31332 0x67e41d81390ff2) (w 0x18b44888891013d 0x75443a41ab8f9e 0x544316891110ba 0x1f8c3e580d100fa)) (q (w 0x6c609c87f9001a 0xce40aa8adb027d 0x56c0d0413f8982 0x219456c805e82ab) (w 0x404083877d027e 0x17a448889ed11ea 0x3440aa85cd0b96 0x1f8c424881d0f56)))) (q (q (q (w 0x4fe42e81d5001a 0x1cf20aac4b712a5 0x1fe43e581b1027e 0x4e63af819f0272) (w 0x79c3fc86810419 0x4e440687cb0606 0x20343e582170cfe 0x4e402e85cd1222)) (q (w 0x86c15e86a8827f 0x68602e8132833f 0x1df20d8c13911dd 0x32c2f480fd0122) (w 0x1fc04085ff0bee 0x1f8c431801b027e 0xab416082b70686 0x1cf40cf884b054a))) (q (q (w 0x1eac40e8849016a 0x20343af805d0b62 0x24d40d887cb0272 0x4e4406805d0f96) (w 0x17a416f828e8273 0x4fe2d8866501a2 0x2b3c49082711131 0xad424d41b1971a)) (q (w 0xb042388026838f 0x78e1d382e28393 0x72c25188ad05f1 0x14f45398535074e) (w 0x32642aa868c83db 0x168a0f9c5cd113a 0x7a4339421988d6 0x101c25085f7094e))))))))) (q (q (q (q (q (q (q (q (w 0x3ec07f80fd0032 0xb0c0a68151123a 0x15cc38286310d4e 0x4cc2d881a90e22) (w 0x1f543ed87d90ed6 0x3423582190f0e 0x7a600684d081ff 0x884185874f0e9a)) (q (w 0xbfc11c855b003a 0x2b8c2f085710a76 0x16c42bc86d50c22 0x13cc23586430266) (w 0x17c423d89070eba 0x11f43b087590a2e 0x246c38f42198eb6 0x7411082230e9e))) (q (q (w 0x126c2ad82a5042a 0x4cc36a85170a7a 0x11ac10c87630bd6 0x11f43b0875b0eba) (w 0xf4c29d89f08433 0x1d8c03b8ac7120e 0x15ec2be86d5113a 0x145c32181330b9a)) (q (w 0x11ac22487570be2 0x1d6436083b708f6 0x4e423e876108ee 0x1d6c10c813909da) (w 0x313c00e40778eba 0x876095871e8433 0x190a10fc57b1241 0x4d419542538af2)))) (q (q (q (w 0x9ce25b850884db 0x1d0a145c69f0eb5 0xaf609582a38202 0xd24115871f0376) (w 0xb2e3a7805d0eb2 0x1d0c2af84cb1525 0x17403b83050686 0xaf436542d58e9e)) (q (w 0xb2c115874b0e3e 0x170c28a82d50692 0x1d3c03b8759054a 0x17409986d50cf2) (w 0x1d0c115821c857b 0x1743ac8aa70d52 0x145c3ad421d8e9e 0x1d8409a82cb05aa))) (q (q (w 0x19e410e82a5057a 0x4e402e81330daa 0xaf611581d8843b 0xa9436582cb0e95) (w 0x4ac3a18aa70202 0x4cc33c82bd0e3e 0x1d6410e8763060e 0x1d3409c874f00ba)) (q (w 0x17409a8898843b 0x1d540648a4c857b 0xb5428b87608597 0xd2c3b182a5128e) (w 0x19e436a8b51067e 0x1d3c02e82210342 0x1d6c03b821d0e9a 0x1b0c00e41a1803a))))) (q (q (q (q (w 0x341a16ac74f043b 0x265c01686b10f22 0xac23080e7080e 0xdf41fe8bb7141e) (w 0x1d6425c8b050eaa 0x1d8c25381a100ee 0x1d3c16a83170e86 0x12e45828b8b0ec6)) (q (w 0x1d8c16a83170e86 0xb63a780770eb2 0x1d6448380771715 0x2f0216ac02d096e) (w 0x39c0ae80030f8a 0x2edc50781170056 0x132c48382d507fa 0x1dc3ac802d098e))) (q (q (w 0xd400e402d8342 0x45e3ab87510e8a 0x17408b84010e3d 0xb403b84e10e9e) (w 0x1f4111828a805b 0x343a585f1022f 0x68600e802d0ec2 0x1dc145c15b1af9)) (q (w 0x68438f42d5805a 0x24542f941a185aa 0xc9c0c383c7036a 0x35456181dc836b) (w 0xbe206ac00d160e 0x39c6e98d8d059a 0x30d40e28bb7141e 0x39e25b8327001a)))) (q (q (q (w 0x35448384b71716 0x1dc3ac81b502b2 0x1d2206ac1a1005a 0x1d2c0ad871f022e) (w 0x1d8c2f6802d001a 0x48c274411781aa 0x68403b8759022e 0x1d7413e867a822f)) (q (w 0x13841f880d50ec6 0x45c272815b0e3e 0x197a06ac02d00ee 0x1d8a08bc5ed061e) (w 0x4e4121811704e6 0x404270800d0e96 0x1d641c9874300ee 0x68606a874d005a))) (q (q (w 0x342c784f303f5 0xb1c16585e8836b 0x6d43b185ed0202 0x1d641c987430342) (w 0x3543a6802d00ee 0x4e412181168343 0x1d2c2a383810ec6 0x1d0c0808129001a)) (q (w 0x1d640d081230b3e 0x3543a6802d00ee 0x15d40648170822f 0x1d343ac81590e86) (w 0xb406a85b10c62 0x5c608b87610be2 0x11d43b1819d0e85 0x4a44828755160a)))))) (q (q (q (q (q (w 0x5c4272890307fa 0x1dc3ac85b10c22 0x1d842f880d50e9a 0xd543a14171822e) (w 0x240c58287630eaa 0x1d2c3ac83fd120a 0x1d8406a874d001a 0x13940b88139022e)) (q (w 0x1c7a0b8c02d00ee 0x157c0b8815b04fa 0x1d6c28b81330daa 0x45c3b085f107e2) (w 0x235c00e4171805a 0x1d842f885b10c62 0x4040ad871f022e 0xb427481590e86))) (q (q (w 0x1dc0b880d50e9a 0x5c60ea8686822f 0x90c11d824100bd 0x17340b8865313da) (w 0x2f4409c405f8b62 0x6360c6873282e3 0x13741ba8353091d 0x129c07d8dd3007e)) (q (w 0x1a9c292419d896e 0x15a401f86e909ba 0x25346148239000a 0x2e040c6840d033a) (w 0x5640ad84b7003a 0x2c1c60d83570b6e 0x7d44c581ef0af2 0x4e40db81cb11ba)))) (q (q (q (w 0xc9c4a2800d02a6 0x3272002c17b0302 0x3446e81ef0b1e 0x17c46a6403f864e) (w 0x176c488807d0422 0x8540a685e90c5a 0x2e042c785d50406 0x67447984d0833b)) (q (w 0x3ec006801d02b6 0x494029830d084e 0x28ec1938bbb027a 0x28b201fc005007e) (w 0x341ac835b07ca 0x3272029c181064e 0x345838d9d1c96 0xfc092c17b064e))) (q (q (w 0x12dc002805302b6 0x14029815b024a 0xc9c2c78c3c800b 0x24131403f800a) (w 0x166c5ab854303c2 0xfc0028327001a 0x315c0de8942824b 0x67600281250be6)) (q (w 0x31441ac815b1c95 0x34b40ce817d04ee 0x3120cec327024a 0xa0a058c4470162) (w 0x136c2e240c585a2 0x17cc62b81bd0382 0x61c09b80b1018a 0x4940ce82f705ea))))) (q (q (q (q (w 0x2c60028327128a 0x14062c3270a85 0x2f1c00481e0824b 0x28145aa8b57024a) (w 0xc9c006803f0162 0x268c2a6403f800a 0x155c39c40b184be 0x1c7c39f85db08d2)) (q (w 0x64c6a2412580fa 0x49429380b11a9a 0x23b41528d4e8163 0x65431583570326) (w 0x4940588151042a 0x15e43df40b1801a 0x220c4c485ad0ab6 0x17c4111862b0c5a))) (q (q (w 0x1ca43ef81510a2e 0x2c45278a590fca 0xc9c0a9801d1702 0x37aa058c00d007e) (w 0x1b8431581cb11da 0x28b2092c19302a2 0x2c40ad8359188e 0xfc0028327001a)) (q (w 0xfe0068b80800b 0x150c5d7827b1879 0x1f440ea809e8163 0x743b587290fc2) (w 0x147c0808d3c826f 0x61e28f89f30bd2 0x64c00e81d510a9 0x74c0e689af0526)))) (q (q (q (w 0x740ea881b108a 0x1d720cec62b11da 0x6740c58d4f0562 0x740ea862b11da) (w 0x56c34a8404833b 0x211c03e873b0802 0x251c2108d9c8343 0x36ec0ce813902a6)) (q (w 0x64c2d288471c72 0x23d417482ff136a 0x35dc105814b0c52 0x58c0e6818b0bfe) (w 0x206c4228db10322 0x7416d8d3103aa 0x52e2f6805d001a 0x2d5c0d980e7120d))) (q (q (w 0x1409e87d708fa 0x52a073c00d064e 0x1ab40a5c2a50552 0x68406881ab0a4e) (w 0x1d743bd873b194a 0x343f0815902b6 0x39c3fb881b108a 0x211c20285ed10c2)) (q (w 0xfea0cec05d0396 0x36c409c897f061a 0x211400687e10486 0x72c07387f71036) (w 0x211c0ce869500ba 0x6762f68861080a 0x674149814b051d 0x18ac31688ed1222))))))) (q (q (q (q (q (q (w 0x1f840d080d102a2 0x218407387f7001a 0x72c42384050bda 0x18ba0a5c75d00ba) (w 0x1fcc188814b03aa 0x17ca0cec14b03aa 0x23a412a81bd00a6 0xc9c695835906b6)) (q (w 0x72c02e800d033a 0x14c23e83d680a7 0x68661f805c833b 0xde432686a3081d) (w 0x64c06b84550422 0x1d04428885b00fa 0x17400687e702a6 0xf841db883f0357))) (q (q (w 0x8bc2f687631156 0x28c10a87a102fe 0x52c0eb816306ba 0xf5c241805d08d6) (w 0x6aa0dbc053033a 0x20fc70288ab076e 0x17b43d088530ec6 0x11ac0a581d702c6)) (q (w 0xf5c02e81b705a6 0x6ae10a8053033a 0xbe44bc898107c1 0x341a681ab11d2) (w 0xf5c0db848300ba 0x6ae0e58053033a 0x6ac1ad832306dd 0x38c029805d036e)))) (q (q (q (w 0x6ae029805d07ae 0x5043318c050d11 0x2eec11c80c7051e 0x22ac06b83b705ea) (w 0x20843f387630e82 0xd6c0fc85ed10a2 0x1e840c183231c0a 0xa941eb848105a6)) (q (w 0x11ac0a581d702c6 0x6740a981ab0342 0x72c029805d001a 0x1e840bf8c0a818f) (w 0x72c02981ab0342 0x14c1eb80c70146 0x13946ad8122818f 0x174006815309d2))) (q (q (w 0xc8c3d0412387ae 0x340d08b57078e 0x1d020a0c3d700ba 0x8f44d9419d8bda) (w 0xa3c0c58191048a 0x17b43f341a18522 0x5020d5c05d001a 0x1c0c33141418396)) (q (w 0x48c3b180d7051e 0x1e8405182a50356 0x1741eb8d8d078e 0xbd407d82390bda) (w 0xf1c3d083231476 0x31c1eb81411b1a 0x28e02981cb00ba 0x14c05185ed1c71))))) (q (q (q (q (w 0xc9c4a280e680a7 0x34406a40a380ba 0x88c38640c79702 0x6742f6807d10b6) (w 0x28c0ad81ab018e 0x17400681cb00a6 0xc9c092841c8147 0x35603e805d07ae)) (q (w 0x17400685f10fc9 0x48c06380d48247 0x340ad80a30bb6 0x18fa051c05300ba) (w 0x1ac21883f30072 0x2bc18e812f0262 0x26cc33a80c101fa 0x1ab415481730c6a))) (q (q (w 0x7540b1805d0682 0x62c31585ed039e 0x18a431185270322 0x3440a8862d0c2e) (w 0xdc455403980fa 0x68409c81b508d6 0x187c4768039050e 0x1f40a885270c56)) (q (w 0x1cac5f08e3901a2 0x56c2f6874d0eda 0x1fcc3f5862f02b2 0x340518d310fe2) (w 0x75c0ea816300ba 0x1d8a01bc0530296 0x34408b40398bda 0x21f4147815300a7)))) (q (q (q (w 0x1f4107864d11da 0x674035c05d001a 0xd64152836f045a 0xdc0d582150472) (w 0x31c3a640a380ba 0x674411809f01a2 0x28c0ac815b0d12 0xdc02e800d0356)) (q (w 0x331c70040a3842a 0x34266826105a2 0x27c2ed40af80ba 0x5640ad861b0183) (w 0x27c30d40d580ba 0x2cc275876901ee 0x30c13b81bd0176 0x2bc31780d506b2))) (q (q (w 0x85401b805d001a 0x3451640af8146 0x176a061c05d0167 0x30c0ad80c71046) (w 0x85402e800d0246 0x11f44b584728187 0x102413d80c3099a 0x17400680af000a)) (q (w 0x3642051c0a3006e 0x174006826108ce 0x32f453640af84ee 0x98c4b580af000a) (w 0x9dc02e800d04c2 0xb3407381b4815f 0xb4c6ce8c3509b6 0x1ae111806a8187)))))) (q (q (q (q (q (w 0xdc06181230bb6 0x251402e815b054a 0xd6c1ab8277015e 0x2be051823900ba) (w 0x56c0d5806b0339 0xd6c1ab82a500ba 0x28c11c803700ba 0x45c5c0406b815e)) (q (w 0xfec01040a381a2 0x139c263803c8043 0x216a01ec05d07f6 0x1f40ce40af8bda) (w 0x56c06ac87b0187 0xdbc0a9835d01c2 0x25ac19180b714da 0x174006826104c6))) (q (q (w 0x6ac1eb82790472 0x56c06380d481cf 0x34191836f06ba 0x8206ac1ab00ba) (w 0x5ec0fe819d02b6 0xe4c43d833d00fa 0x2e7c0a9812901c2 0x2dc05f8a6d1302)) (q (w 0x64c07380d5174a 0xf5c0d584f3015e 0x8e401b805d001a 0x2552010c06b04f2) (w 0x2964390872b0202 0x17400686e100fa 0xb9c47b88d681ab 0x39e31785d70bb6)))) (q (q (q (w 0x8e401b815b11e6 0x9e4130833905fe 0x1ac1938ba5017e 0x39a07bc05d001a) (w 0x1e9407b8c45007a 0x98405f830d1302 0xc9c19c8337174a 0xdc02e800d0042)) (q (w 0x1ac13c82ff0472 0x186c060862e8043 0x26043d2822f11e6 0xce45d28261017e) (w 0x9e401b800d064e 0x840fb805d042a 0x1f4489403d80d6 0x11f405fc05d001a))) (q (q (w 0x6741eb805d078e 0x7dc01e87a1045e 0x174010821506a2 0x860358279006e) (w 0x2faa01ec4b70941 0x244447688af1552 0x90c173866f0cda 0x4e2035c19300ba)) (q (w 0x1f42d040c19192 0x3de0ad8a2881cf 0x306a092c5770271 0x1b3429a412f8ac2) (w 0x4c60c984ed0426 0x50602e800d131d 0x52e328860f0c9d 0x186c2ed8223013d))))) (q (q (q (q (w 0x150c317813d02b6 0x8401b817b05a6 0x27e02e835b06ae 0x253426a80891435) (w 0x3ec4a64089800a 0x1ca411186d3026e 0x8401b805d001a 0x32fc2dc8088826f)) (q (w 0x150c0fa88dd1326 0x17409e800d1a56 0x65c0ca86d28113 0x16e46cb418b806e) (w 0x294c13f814103e2 0x1741ab8945096e 0x84c0c9818a8343 0x4dc327862d1222))) (q (q (w 0x6840ad813d006e 0x1741ab835b0112 0x34aa04fc09f0042 0x1dc43a141379682) (w 0x62e02e800d0ed6 0x1740dac00d1929 0x854077820e836f 0x62c0a881b7006e)) (q (w 0x85410786510c1e 0x8404f8137006e 0x2fa04fc05d027a 0x8cc0ce81c112c6) (w 0xdc1b7835902b6 0x2fe10a805d07ae 0x1740ac85ed010d 0x3be2f68860810f)))) (q (q (q (w 0x13a427284450251 0xd641eb85050b72 0x2fc0f782f5010e 0x83c328860f0042) (w 0x17404f8037042a 0x32642a881308317 0x2bc2b881930272 0x1934362818b09e6)) (q (w 0x8401b8215041e 0x3be04f80ef0356 0x1944063860f010d 0x17400682130dc2) (w 0x2ba043c1ab006e 0xd6c04380af8326 0x17404f81ab01de 0x2be05781aa813f))) (q (q (w 0xf5c274847d11a5 0x1944307805d001a 0x2bc04380370426 0x6ac06b8038818f) (w 0x35e45d83d68073 0x139451888890e35 0x35c4c3805d0b7e 0xa44152898719c6)) (q (w 0x192206bc1ab07ae 0x23442728a311ab6 0xe40a9847d14da 0x21c06380d70192) (w 0x2bc109864d11da 0xf5c01b805d001a 0xb9c1218c808073 0x4e402e800d05d6)))))))) (q (q (q (q (q (w 0x90c0c989c4810f 0x305c5b38d1d1a82 0x83c1118468815f 0xdc02e800d0426) (w 0x14d42a88dee818f 0x1fdc3e882010fea 0x23d44fb86c5010e 0x254c063864b0c9a)) (q (w 0x2bc16985bd0bb2 0x3427989570272 0xc9c17f8021006e 0xe419983370672) (w 0x1222043c05d013e 0x52c25b8d971396 0x25a41ae815b018e 0x4e405782d30382))) (q (q (w 0x8400684f312ae 0xcdc19c832705fe 0x17404f80390666 0x176a043c0870a02) (w 0xdc02e815b01ce 0x4144878418815f 0x64c20e40c781f6 0xbac33789110426)) (q (w 0x186c0bf80af018e 0x21c091862f09d6 0xc9c19c83370666 0x17404f82ff0072) (w 0xfe451a4039806e 0x28fc48484e509ce 0x21e1eb805d1256 0x1074203806b0249)))) (q (q (q (w 0x19c4358848f09e6 0x12dc20c810505d6 0x18bc0578087094e 0x186c0918021006e) (w 0x21e02e83d7027a 0x4dc0c0817b0281 0x27e02e83270a86 0x5ec0a0822d112d)) (q (w 0xbfc01c805d0302 0xf5c010809f010e 0xd641ce8356815f 0x31e02e84eb04fe) (w 0x35e02e822f112d 0x35c1ad815b112d 0xbfc0578c3d018e 0x1741eb809f010e))) (q (q (w 0x1c02043c0390042 0xfbc0c68375021e 0x178c2a783cb035e 0x136c32d81531702) (w 0x170c235847d09be 0x85405f81c11b7a 0x150c1ac835702b6 0x1ec0108037001a)) (q (w 0x21c02e82d30072 0x1f4188819c813f 0xe41a8822f015f 0x2fe043805d02fe) (w 0x1cac068824301a9 0x1f4234871f0e52 0x30c6de83270272 0x2fc1ae815b02b2))))) (q (w 0x34169809f05fe 0xe4010803700ba 0x1f439b409f810e 0x1740ad80c30532) (w 0x2fe04f80870072 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(2,139102583791803),(3,117660295028871),(5,1026919682631073931),(6,1581239),(7,657604719695413264),(8,1117010367882911879),(9,16711606407),(13,8782600301256811104263360223657998),(14,46),(16,12013543471),(17,792352958149339777471309422648),(18,3539127),(19,9335043359741414219832),(21,16308986039),(22,14429978648),(23,1139547609419358381),(24,118211594346631),(25,963870935370252352),(26,38689315873756188189671441),(27,8657428523),(28,8657428494),(29,76171292577585963893006397),(30,139102919475354),(31,14362877975),(32,515044717463179285298995609736),(36,174242352316368503129464844244816872292370),(40,14295474321),(41,14428856343),(42,1116978477884399644),(45,139100771770541),(46,1572993),(47,2596457946619690480110059970224162),(50,19194372122),(51,1139532215182950464),(52,70374851567630),(53,3245504959874820509390674046869546),(55,777482566437148365988521435162),(56,9335079425376905306257),(58,9150548910051005161487),(59,14564384792),(66,981903479982874762),(67,16644055087),(68,9334899280843732566145),(69,125902202019895),(71,85770027606044),(72,136904499765393),(73,1666464917665529957),(74,53198934889708114599313542),(78,73148055443625734130294834),(79,94569342443567),(81,12214263831),(82,297137347494756763937762803746),(87,75264044706963391554904079),(88,9335169527058145960108),(89,1116998823077904544),(90,1072094763337013074250831249425),(95,94568805572655),(96,9298276030114432434290),(97,1134986279591993359),(98,1139516821147631788),(102,139103053611036),(113,1121502422638174368),(117,14362787991),(118,12618090910408166268998),(120,1630361895557537869),(121,1121499123901980838),(122,76169410843047363365789743),(123,106115020226705),(124,8117553796211801292946),(127,2419893577950377951107130200768787271030874134),(136,122407096840672632358789126),(137,7084400972809869197339),(138,1612345298024603689),(139,1761304),(146,124258908258418),(147,133055538454729),(148,15302557905),(149,125358755258513),(150,1089990971020722311),(151,9335169523759611019379),(153,3383424),(154,136352328237113),(156,1982578),(157,56826155070416369027793036),(158,16980123805),(159,4722641234886266380313),(162,14362820694),(163,15369420823),(164,1558296054712647739),(166,19193348118),(167,19193348110),(168,19193315342),(169,14362787926),(170,139102919336081),(175,80273610948643),(178,1139516820207960209),(180,9187505490381629554833),(181,94018043199622),(182,98416089710726),(183,124804368777350),(184,1017933926738837618),(185,14905419600110310195234),(186,100065692762255),(187,1089976670725079090),(188,2312442301262406305528384630046738),(195,6862891436135250518038),(202,79171682705455),(203,119859250954267),(204,10846928735012546469894),(205,10847144907794660253719),(207,576496489585778713),(208,9335038892981332803713),(209,11275657350),(210,8154447284910452949134),(212,3506304),(216,8295822478326470177329435659010082),(217,1139547611231650008),(218,106115354804247),(220,282280554095039643588122443799),(221,6789226048229694988314),(226,1139547611231617193),(227,544992185666691097),(228,9335043359741347110937),(236,68723839295536),(237,10994736881380184383498),(239,9335142497765746729169),(240,11544125578),(241,7505387883296789250697935456788507),(244,1139547061542723771),(246,940943845724080294949532033122),(249,316947410696243420819762790438),(255,108203325485547936780050479),(256,102262299713594),(268,1657391190574424129),(270,532540),(271,563016481593188412),(276,1094495670428688586),(280,12886384817),(282,100063276458038),(283,4722848401019082498074),(292,1135040155125219384),(293,11289920813158069854226),(294,282270278373146871828672757766),(297,134698295418968),(299,10552501486045706805312),(300,1139531114798833811),(305,1089971177462849682),(306,8929061902373466046632),(310,96723216019022086316499003),(324,1378133375638200343),(325,14497095825),(332,139104932602037),(333,824256598410469415),(337,85765866610712),(345,11437526317883373985814),(349,139104530235601),(350,1116998272918495292),(354,2028399433919380983149711151349784),(356,1139547607204798632),(369,7505387856700126030729720984199195),(377,1139547611231699154),(388,4464575984982204735513),(390,16980533461),(392,139104932888736),(396,9335169527058145943724),(397,118210050842771),(399,2515266397298923014271456770277404),(410,4722830383870988599310),(415,175926223011887),(423,1089991520709730443),(435,118760746262673),(439,138550881648769),(445,1468220762355195910),(450,9187433411894656081974),(455,136905573990600),(456,102816619348115),(457,1121521665501044893),(459,91277847448039477437923375),(463,842273747645841542),(464,1441220604597755933),(470,1486237360156401674),(477,1630361895557636173),(480,1657391190574424112),(487,125359158403281),(489,1657395038864875591),(492,125902202085433),(493,4612167954169413992495),(494,252231818252861465),(496,125359158419656),(499,68727262240860),(500,136352328261805),(502,16711983319),(506,14905446625006609326090),(513,13758603409),(528,1139536064883138775),(529,133605092679827),(537,1094495120403849351),(543,8966144560948835467414),(544,9298280542510085734567),(550,66527366348848),(552,1121529362753708233),(553,1540279456911474710),(555,1094480824873951386),(556,1121502421430042769),(561,10552654602935479500891),(564,819734300173066256),(572,1121521666105204940),(575,14020088512500852416604),(581,111829881506892948152139803),(584,175926223011888),(585,1292583126337929242),(586,9335115471767922434203),(589,66527366414392),(591,990912328639291546),(596,1134973634403524632),(598,11807051182454293848111),(600,247616118703174372530829410332),(605,3440768),(607,1089976667638071334),(615,66524816007216),(631,52174511276858908223245567086349860904),(633,227),(655,8590114830),(656,111060204527687),(657,411078048925822023393198867443441444667426),(663,63145347830456800377835441619514777626),(668,576519582752784426),(673,103366643826860),(674,68723839205405),(675,139104932888785),(677,16913375436),(679,15906472108),(697,563016481593032760),(698,157234122432534),(706,1139544311690133720),(707,576491542320398358),(708,2434178864865468816027776591470626),(710,13724936103172250435636),(714,4722911466257004249113),(715,9150454358104572575917),(719,120960776151197),(728,3539072),(730,139101979762861),(736,1121523865061097589),(741,3408000),(742,3473536),(755,576493191252230170),(756,8590147606),(759,19194372110),(761,9334921798841533825192),(763,14351864145614343323654),(764,7708172398800220013494626989596701),(765,14499438098204019736582),(766,14647012050793696149510),(767,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(773,68726658236496),(774,4722884455657577693222),(775,3514655),(776,3547451),(777,576524531696156754),(782,14499591230488700059682),(786,76472970648196653763477643),(787,3383583),(792,3547423),(794,14794739135668052885538),(796,10884029392041627942946),(797,3186987),(798,120960977158283),(801,66528238952536),(802,1288079524898250777),(809,3547439),(810,282280554095039643588122443794),(814,563016481593065532),(815,576493741612089370),(816,3473533),(818,3547447),(819,68726658187306),(820,4722848401019082522671),(827,80273610948709),(829,68726658039856),(830,68723839295535),(831,70373106745392),(833,3547457),(834,80273610948710),(838,576487143736950822),(839,15052993570294320398402),(841,1837515931799576582),(847,4722830383871055749134),(849,3449175),(851,3514711),(852,70373106712624),(853,576493741612023834),(856,3514715),(858,1139547611231568050),(859,4722659247634904170513),(860,80273610948714),(861,66524816007215),(863,1139531116342124698),(864,125358889951436),(865,4362567727),(866,3449191),(868,136904768463029),(871,10552519497144876220463),(872,9335169515515353694236),(875,1094498968963309715),(877,757653760826863226768471777298),(878,157236001693722),(882,3449203),(883,981870489264152590),(885,1288149352678916118),(889,576496490189807633),(891,10552519497144875737110),(892,1558314196654506013),(893,122408203798455938494070850),(895,1116994966531817529),(899,114362766901263),(900,70374851567638),(905,1094498968694907027),(906,114362498007115),(908,777502514082242013876017578031),(914,931042139757982528364947710013),(915,981851245260578873),(931,3408064),(947,282270278373169389826809610246),(962,1288131758479073302),(964,601707171482019217629267410998),(966,837749804301860922),(971,963869287847886934),(973,9150449853955188408377),(976,1135006073687965825),(978,1026919683100868776),(980,9003105606939157643476),(984,105557411684375),(986,1135006073687965820),(988,157233317068817),(992,1121515066753458342),(995,118761685704839),(996,1558361477936275485),(998,128107534418070),(999,157234122432526),(1003,139104932561077),(1014,68916852234211894783967389),(1057,1135009371148263485),(1076,11142090152090762821673),(1077,139104597278924),(1078,12886081585),(1079,196819561537603),(1081,1072111387911986405949902807054),(1082,166029410254865),(1086,1396163716999209010),(1087,157236270161942),(1089,3449209),(1091,116010826260627),(1093,62871116281949232743841937),(1094,1693419988130259032),(1095,119859250511899),(1097,38690090808156164995727385),(1098,7674566196924947456136),(1100,70373106745400),(1101,3383611),(1102,3481959),(1103,4722848400468722704410),(1104,96723216019022086518161456),(1107,105558955261975),(1109,136904500256972),(1111,11142297321521979711530),(1112,66527299117113),(1113,14351864157160289263626),(1116,995409880146993294),(1117,136904500256977),(1120,138546787311639),(1122,1094477525801844870),(1123,11437526296992653131814),(1135,38688024574646132289126426),(1136,9597616150),(1137,995401079087382592),(1138,1486308278656393226),(1142,3449143),(1144,133605830647955),(1146,3416379),(1148,1134987379708313724),(1149,864771402066083904),(1153,125359158419665),(1155,139103523545288),(1158,139102919434394),(1160,3481903),(1163,1103514964244193426),(1164,1396217593001721878),(1166,1540297598853333017),(1167,1932092074401251350),(1168,68727262240828),(1170,76473561092630749182853276),(1173,16980418780),(1174,3506368),(1176,3383639),(1177,139104060121269),(1179,576524531696025650),(1180,105560834596928),(1183,1139536064883155144),(1186,16980418748),(1190,1139516821147631770),(1191,869297543829495962),(1192,824241204979908742),(1193,14765531281),(1195,1139547611231699122),(1196,3416411),(1198,1139547611231748312),(1200,139101174407347),(1202,1121502422705283248),(1205,1089987120515678387),(1208,4362534959),(1209,837755299443515453),(1211,1134992875118403645),(1219,16711983288),(1220,3481969),(1224,1360122824748253222),(1229,981884780365078567),(1241,2170465435547780508135207559380998),(1242,3416435),(1243,1121530463271714984),(1244,1116998267818156087),(1248,13651153631026661179442),(1249,13577366647032892629039),(1253,1121521666239439051),(1258,13208332681418425950255),(1265,139104932503731),(1266,9335079442422691348680),(1267,1117027414004408500),(1268,990912328639144083),(1270,3481963),(1275,3416427),(1280,102816283836554),(1283,1711436585058926652),(1284,1026919682631098536),(1286,7084252354570109820987),(1287,14430052502),(1289,100617260548230),(1290,7084387452663326171179),(1291,1657393389530382384),(1297,8412710711340798935190),(1299,120410617782426),(1309,869297544030929050),(1311,14765596832),(1312,8929206035155875692742),(1320,1094498968963555482),(1321,139104597270716),(1322,118211594494102),(1323,819734300642893839),(1324,100065222246415),(1327,157236001456153),(1330,120960037953681),(1334,136903627784342),(1337,1630371791766306890),(1340,1099011914909311159),(1350,986403780672577675),(1368,1121530462936424648),(1376,14161502355),(1378,103366643630131),(1379,1612355193965133894),(1384,15638003879),(1385,9298276039463033012434),(1392,869297544366366874),(1395,1441187618577834009),(1396,1441220608355999797),(1398,117269494144196338226946082),(1403,114362766442567),(1409,1288079527045734425),(1410,125359158263965),(1418,869297544769151130),(1419,5517293305408403032455648127361038),(1431,122105197422654854925770786),(1434,1139516821147566234),(1436,8929066404872709161106),(1439,8929215044004330766538),(1451,8929070911221921120426),(1452,102816485294234),(1459,819754099772031030),(1464,130306826453197),(1467,133605831155925),(1470,100065692762251),(1472,14362787863),(1473,139104932790485),(1475,981904030141407378),(1477,1089990971088363721),(1478,15089887047994768236578),(1480,157236001693710),(1481,12765709912188457246749),(1495,9335169527058145902764),(1497,12618090910408166268950),(1504,968388282651123847),(1513,73450582456316567458594962),(1517,8929061901821495361670),(1518,2089335797133173826439968242941962),(1522,15369437304),(1525,11437499272096421175334),(1526,29922832695026112912244742),(1536,1026942225572167837),(1547,837768498281513018),(1548,133055739748507),(1550,864790096045736000),(1553,995415378779332754),(1554,139104596877450),(1558,9298248963432396005392),(1562,1139547611231781052),(1566,139104597016748),(1573,972895731106365586),(1574,136905573728423),(1575,13577348633185682464815),(1576,1139516821147680944),(1581,990912328639144093),(1582,75264044968212307621019794),(1583,13355929156955920621615),(1591,134704335896755),(1601,7121262966551994310710),(1602,1026941122302419098),(1603,1026941675883913376),(1604,1026938926500774048),(1607,9298276039463032750258),(1609,102258474147863),(1611,60755865077534504210538554),(1612,13208386729564038815782),(1617,109417084698887048829337642),(1619,138555109113961),(1620,14462490573459618586630),(1623,16643866729),(1626,9298122849998177460310),(1630,103366643605651),(1636,117661100073106),(1638,76171477310752275358351477),(1639,124806650757288),(1647,9150404784419448447030),(1649,136903225057464),(1651,1117010367546597430),(1654,1099011914909573335),(1655,1094495120471548039),(1661,68915671629080378624761991),(1664,76473708765672976156090523),(1666,103367622207080622914215958),(1669,2028374673607142817089751238328326),(1670,120410617364555),(1671,968375087236694151),(1673,11437499272096421175318),(1687,14361747479),(1688,837769589873303595),(1690,117660226895895),(1691,6845554711),(1692,30239724199959),(1696,98967590600806),(1703,1396163716999208998),(1704,3367548648892260790728930442054176270729756678),(1706,11806492703664571342873),(1708,14942159963120948363279),(1709,16711983320),(1711,105565532856492),(1718,6863017558368784269427),(1720,1117010369292337312),(1722,1914089222441812010),(1723,14351864159359312551942),(1726,14496825489),(1727,1026939473034977425),(1735,1121521662279524497),(1740,921139219441970303187357696050),(1742,1139547611231649980),(1744,1693419988130259000),(1748,1121521665501135008),(1750,828762946549137542),(1755,1121521666373189789),(1762,950361788171845811),(1767,91276150149420264703877134),(1768,981902378725490711),(1772,3948013095078022471697),(1773,136351925076011),(1778,74960116241692341310070841),(1780,1139540462795194525),(1783,108203104088588605979025455),(1787,113648177466575609580175416),(1792,12148154512),(1794,869297544030847121),(1800,136347495620631),(1801,1117012566838542363),(1809,1135026965348057115),(1820,1135009369000632363),(1822,1116958686003912803),(1829,130304007536784),(1844,175926222979119),(1851,11879669898),(1858,86447494243329625943932975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2542921 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35044a282ff00d5 0x333c4ab81390622 0xa642f98c1716ce 0x8401b805d001a) (w 0xde05f809f010e 0xd6414089b70d91 0x17401b836f0f42 0xde05f809f010e)) (q (w 0x8b41ad84011115 0x5ec02e80c302b6 0x1740b280ae80d7 0x11a41ee409f8306) (w 0x296403e81970e3e 0x2240d0805d001a 0x4f40bd8357054a 0x17404f815b066e))) (q (q (w 0x21c01b806b0042 0x136c2f140218072 0x56c0108e4b005e 0x5ec0358337013e) (w 0x21c01c805d006e 0xbe35a81388043 0x4e201bc0531a5d 0x15c409c4039991e)) (q (w 0x86010801c80a7 0x842d8405d91c2 0x147a043c66500d7 0x87c40540898042) (w 0x840d4409f9022 0x10342bd8612815f 0x2b1c3fa40bf8042 0x31e20f81388187)))) (q (q (q (w 0x4e206ac2510271 0x231409c40d78ade 0x3be010834a81cf 0x98a091c0210689) (w 0x158421541318ac2 0x4f62c78138826f 0x16b20a0c0210b65 0x842d7414b8042)) (q (w 0x62e20b813882cb 0x10a20c6c41b0271 0x1584216419d8ac2 0x6a621281388343) (w 0x15720d5c56d0271 0x842ac41af8042 0x6f6010855a836f 0x17420e0c0210b9d))) (q (q (w 0x97409c41cd8042 0x74e12d8138839f 0x157a0eec021068d 0x15844f341ef8042) (w 0x7de528813883e3 0x161a0fccad30271 0x842ca41fb8042 0x80e186813883fb)) (q (w 0x4ca116c5611481 0x8425d41338042 0x8ee01085ca8467 0x179a120c0210b99) (w 0x842f442518042 0x96e01085f884ab 0x4e212ec561167d 0x15845c5425f8f52))))) (q (q (q (q (w 0x98e5bb813884c3 0x4e2139c56108a1 0x15845ed427797a6 0x9ee3c4813884f3) (w 0x183213ec5611831 0x158422042818042 0xa1e01086128507 0x30b214cc9570271)) (q (w 0x33bc09c42a98ac2 0xb1e67681388563 0x4e2165c5611999 0x30d409c42cd94f2) (w 0xb4e010889285a3 0x340216ac561175d 0x8432f42e58ac2 0xc2e0108d5485cf))) (q (q (w 0x14ba186c43f0271 0x8433443118042 0xc76010867e8627 0x1a32191cd9d0271) (w 0x8434f43258042 0xcce01086aa8657 0x2d5a19bc0210d6d 0x846fb43398ac2)) (q (w 0x9262b08248867b 0x1b9a132c56104c9 0x158409343418042 0xd1601086f2824f) (w 0x4e21a3c561097d 0x8438443498dae 0x4b62b0812c8697 0xd3a0efc56103bd)))) (q (q (q (w 0x23c409c434d8ac2 0xcd60108334869f 0x6a114c2290271 0x84354401b8042) (w 0xd4e010887286a3 0x4e2179c2f30271 0x84024435592ba 0xd6e01085388093)) (q (w 0x4e2015c02b0271 0x840dd436f8b0a 0x5de2b081768377 0x2ce21b9c02107a5) (w 0x8449b43778ac2 0xdfe2b0891686f3 0x227a1c0c0211131 0x8403443878042))) (q (q (w 0x7160e2813880d3 0x4e21ccc4230271 0x84450439d8e26 0xee01d8138874b) (w 0xd20cfc021033d 0x115c09c40358042 0x8de01082368753 0x2762b080210139)) (q (w 0x4e2049c5610125 0x8405a41b38366 0x8e0108022816b 0x4e21d5c56112d5) (w 0x8409f42bb8576 0x4e62198138827f 0x6c21dbc02111bd 0x840f941b18042)))))) (q (q (q (q (q (w 0x3fe01080fe83e7 0xc6202fc02100bd 0x158405843198ac2 0x8601081868163) (w 0x5920c3c1330e09 0xc4417543b98af6 0x41608284ab061e 0xc4612084ed1ae9)) (q (w 0x32621dfc1330cf1 0x2940de43c38a2e 0x5f416440a5835e 0x1fd46f787d08593) (w 0x37bc3e943c78fee 0xf2e3768d988793 0xf2640483c91015 0x10821e6c243070d))) (q (q (w 0x136c1ac43d18fba 0xa9417f83170fa6 0xf443f385730cba 0x11ac253847d0fca) (w 0xbfc36143d18ed6 0x74235830887a7 0x45c3ef847d0fca 0x16d419380b08613)) (q (w 0x1f9c66f86428163 0x1b0418487d30162 0x11f43f2846b0fba 0x4d401340b18fbe) (w 0x1f4418286c2804f 0xc2600e80b10ed6 0xf445328a590f9d 0x1f7436080af0c1e)))) (q (q (q (w 0x1f4c05887d10ed6 0x2e0412a40b18612 0xf4617f831c8613 0x2bc3538b811765) (w 0x2c43ec815308d6 0x127421c825c87af 0x1f940e4874a84bb 0xf5c25b80b102a6)) (q (w 0xf760588b808393 0x1f4c00285750fa1 0x1dac05781c90c1e 0x9744e583dd0162) (w 0x2c43ee83d7096e 0x128407d82548393 0x12d4229840704bb 0x2ecc3ec87dd1156))) (q (q (w 0x54c23580af0d4e 0x2c45c080b107af 0x1d2c07f813487c7 0xf8c3f2857319be) (w 0x2bc35383dd1766 0x54c23581c90fce 0x2c5c0a840b18162 0x320c3948a590aa6)) (q (w 0xbfc19881c106ba 0x1d2c09a815906b2 0x1bd4382860f0296 0x4cc05782a50c2a) (w 0x11ac2d2857b0ae6 0x3ec24f40ff8162 0x114c3ec840714be 0x2bc30786a71766))))) (q (q (q (q (w 0x54c5c084c90e96 0x3fc3f2847d1156 0x3fe058846b0fba 0x11f45c0847d07ad) (w 0x101c12e87d88297 0x2bc353891d1766 0x132c23581531702 0x1f9c0a587e50e96)) (q (w 0x1f4a0e4c0b101fe 0x77c2738159004e 0x52c3f284cb08d6 0x3fc3f387dd0392) (w 0x1a8c11940278162 0x101c06b40b19766 0x52e5c0808881ff 0x52a0e4c1571afd))) (q (q (w 0x22541da83ef00f6 0x35c425c83950746 0x100c0e4840109ce 0x1f740ab812b1b1e) (w 0x2e0452c80888297 0xc1c1c041df8296 0x564643859e84bb 0x13241fe8c888663)) (q (w 0xcc60ac8331160a 0x4d439483450f6d 0x1f740ef83310fa6 0x300427241df8296) (w 0xd6601387dd068b 0x1f4c39480350f6d 0x1f6c1ac815902ae 0xd121acc7d50f0e)))) (q (q (q (w 0xd160ac83931176 0xe121aec7dd1b6d 0x77c1ae84e50902 0x1e1c3ed803483bf) (w 0x1f4c0a587290faa 0x52e3db81df02b2 0xcaa066c0cd0bc9 0x227412041df80fa)) (q (w 0xa3c0cd828c86bb 0xd3c05b830c8337 0x1b0213bc27702e2 0x312c0638a270fba) (w 0x9dc0b881cf018e 0x289a1a7c7dd09e6 0x7e425a8b71092a 0x5c4063847d0d82))) (q (q (w 0x48413d82b104c6 0x13cc1a787dd04ee 0x7c62dc81f084c7 0x2ba13dc2af03b9) (w 0x87c3da42b1923e 0x27e04f880e869f 0xe164218a0d1021 0x20d20c3c187140d)) (q (w 0x12dc49543938162 0xf5e29e8310872b 0xc1c18280cd10a5 0x140c282836d05fe) (w 0x24ac265833a819b 0x60c28281850bbe 0xb343f9433b8a06 0x189c498887f1766))))))) (q (q (q (q (q (q (w 0xb321b6c50509fe 0x77406687f30726 0x1e5c069836d0cf2 0xfb43ac846b054a) (w 0x141427f8d5b130e 0x60c0bf8835183a 0x141c0a0436d830a 0x8e4150856b054a)) (q (w 0x3240768a130346 0x103442780110162 0x1e5c27f8505059a 0x8cc37286a31106) (w 0x6140bf81831a82 0x177c17f81228023 0x2fc14388530b56 0x884008884709da))) (q (q (w 0x10340998679003a 0x140c28284ff059a 0xdb44278835183a 0x6140c187971a82) (w 0xfc40db401182fe 0x183c52f87588163 0x443f9810f015e 0x5fc0c188350f2e)) (q (w 0x8e40294011830a 0x43c28284ff05ce 0xcec1a78846817f 0x5fc60e87f3019a) (w 0x213c05f8183030a 0x6140bf8c1d019a 0xdb441a87f30306 0x11ac1ec8140817f)))) (q (q (q (w 0x13b45638375045a 0x30741b88517108e 0x220c008836d109e 0x2fc16682330d8a) (w 0x60c6a084ff0a0a 0xa42008c18502fe 0x30741f68de5028e 0x1f740c1818502fe)) (q (w 0xa944c38de4817f 0x3b60c1817f030a 0x21c6a780bf104d 0x6140bf8c1d01da) (w 0x21e00887dd0306 0x6146a081930039 0x443ee818302fe 0xf641c04011810e))) (q (q (w 0x1fcc06683ed109e 0x6140c1817f183a 0x2fe15281ba810f 0x5fc0c2821d1839) (w 0x8e41bc41238306 0x47462d82f7080e 0xbfc18b87770972 0xe543da82cb0246)) (q (w 0x6140bf8c1d010e 0x141416383ed0306 0xe02043c4ff0022 0xa1407687f3019a) (w 0x60c0c2817f183a 0x5fc1c08c1c8247 0x7ea0a0c1850306 0x1ddc08e80e1158a))))) (q (q (q (q (w 0x1ed40a082ff062e 0xa140768123072a 0x21c3cb8011183a 0x3b60bf81850306) (w 0x307408ec9710039 0x48e0c1817f030a 0x5061b888870339 0x15120a3c4b918b5)) (q (w 0xe543da8c1d0442 0x1ddc0c2818302fe 0x48c1528141028e 0x1f7427f8505059a) (w 0x74008808701da 0x1fcc066821c8023 0x6140bf8c1d0022 0x39409640118306))) (q (q (w 0xa940458be4810f 0x22e008800d0fba 0xa42066c22303bd 0x4400687dd0116) (w 0x19946a08193006e 0x343ee806b003a 0x6140c1817f0022 0x17420083ee8023)) (q (w 0x324044405d8192 0xa9419b408b80f6 0x3447d800f1b5a 0x3b603e8088801f) (w 0x2b4414e80f318dd 0x1cfc2df8ce30b86 0xa94076871f0582 0x21b422d80c906a2)))) (q (q (q (w 0x3b43964123801a 0xfbc00e8123025b 0x34064805d0116 0x22e006812c80bb) (w 0x1bdc091c10f0925 0xbe2096c7330e56 0x22c076812d07a2 0x3c1d9806300c2)) (q (w 0x34203801d10da 0xb041c0400f874e 0x3b6091887e8117 0x1f1c05c80c9001d) (w 0x23ea007c05d08b6 0x1f1c00680b9023a 0x1baa08ec2a508b6 0x8c33c86270122))) (q (q (w 0x8e00882990a96 0x8c130837f071d 0xa943e082cf0016 0x2e00884f305fa) (w 0x10c49982610181 0x357c04c81c305b2 0x1fa2011c3e90a9e 0x101c005880301da)) (q (w 0x13cc01182fd001a 0xe9c3e3800d07be 0x15c1d983b10106 0x25c43f4400b80c2) (w 0x2e4064800a8047 0x3c14a829708b6 0x474031805d023a 0x10ec270400b80ba)))))) (q (q (q (q (q (w 0x65c12a4057845a 0x4402b802b0392 0x116c06483b307be 0x2c6d6800f00ba) (w 0x2e05c845b0f8e 0x1004007c1a509c1 0x1a8c229846b00ea 0xa40a280890466)) (q (w 0x740748013000e 0x2c05c84070192 0x65c02886f68053 0x7405782550c1e) (w 0x68421380c90056 0x2e00580290172 0x2e4005845f1991 0x1ce46f7873a8017))) (q (q (w 0x1ee439d40298e52 0x1f433d874080a3 0x210c3f4405782a2 0x2c075405d870a) (w 0xa1c2e0873e80c7 0xa427683c30a2a 0x8cc36280cd0e76 0x19940c989190326)) (q (w 0x38e443a402980d6 0x1054094800e80eb 0x2141f7400f8022 0x6540148a58810b) (w 0x183c02880570112 0x10ec435801d015e 0x4a41fc818b087a 0x3c04283f10802)))) (q (q (q (w 0x3240ba8011080e 0x117c22d800b0172 0x2e40058b7d00c6 0xa6008812a801f) (w 0x24fa02bc011120d 0x4409440638022 0x2660088ab0810b 0xf3a05cc01108f1)) (q (w 0x443d240c18022 0x3ae00889e481d3 0x3172076c0111205 0x4467d411d8022) (w 0x4a60088a228247 0x2822095c0110619 0x44312412d8022 0x51e00883e08283))) (q (q (w 0x32220bac0110fd9 0x44642417f8022 0x24600880908307 0x151a0c2c01106dd) (w 0x44038418b8022 0x67600882ba80e3 0x36a20b4c01102d1 0x4419841a18022)) (q (w 0x6ee0088344834b 0x1622008c01104ed 0x61c1c0831d086e 0x7541ad41c39242) (w 0x1fac1b28361003a 0xd8c1af82b08393 0xd941af89d483bf 0x88e3de881906ba))))) (q (q (q (q (w 0x1f52116c0d30ea1 0x206a111c2230056 0x77a0e4c2230392 0x16ea0efc813045a) (w 0x1454563881f08fa 0x8cc2bc86c510de 0xd8c1b2835f050e 0x7260ef88190392)) (q (w 0xd6a0efcb810561 0x8ac1a842239272 0x8b616087628457 0x1d9a020c3a30081) (w 0x2e441498d4f008e 0x72431886650dba 0x976156825c84c3 0x98213bc13512e1))) (q (q (w 0x1ac1a880810412 0xe02130c0e10112 0x13cc0b840bf817e 0x6b427740bb8176) (w 0x1a0c308849103ba 0x13942628084852b 0xd400e429789d2 0x131c273429d8392)) (q (w 0x7244d9417f82fe 0xb2e0e486fa8577 0x180a166c1c90bf9 0x72430242cf8392) (w 0xc360e4868e85b3 0x17ea198c1c90bed 0x72425843378392 0xd160e48bdc8677)))) (q (q (q (w 0x35621a7c1c91aa1 0x724459435f8392 0xd8e0e48d7686c3 0x442126c1c90499) (w 0x72400d41118392 0x1260e480488037 0x2d201ac1c90069 0x72400040b58392)) (q (w 0x17e0e4805e8003 0x165a0e4c27f03e1 0x17436141f1801a 0x31bc06a89250e32) (w 0x8ec47a8a130472 0x125c005802b0006 0x2e00e800d0236 0x53c06acdcf0921))) (q (q (w 0x1ac30786830ca6 0x61c405427f925a 0x12e425b88e300ba 0xecc25184a7090e) (w 0x8721b2c00d0056 0x12dc1b284b90076 0x57201dc3b30946 0x1740d082e7192e)) (q (w 0x21425b88b903f2 0x46c07c80fb001a 0xdac1b4802b0012 0x16427981250472) (w 0x1fda042c03b0016 0x5763f487fd07b6 0x1c140e6833f1021 0x574174889b0cf2)))))))) (q (q (q (q (q (q (q (w 0x35c09285790472 0x129c07d84f3003a 0x3ac02e800901f2 0x3400583b3010a) (w 0x2e01d811b0056 0xee006805d0439 0x1fa400682371015 0x3402e801d0076)) (q (w 0x404199403b81f6 0x12940078278810b 0x2c1d980090006 0x35a01dc03b01af) (w 0x51a01dc03b0236 0x49600780f9941e 0x4841d984a3151a 0xee005803b069a))) (q (q (w 0xecc09084b70945 0x35e06b803b8076 0xdf445c839b08c1 0x192031c27d00c6) (w 0x3ec05782790c1e 0x2c004800301ae 0xdd40ef40038076 0x1f6c14e87288017)) (q (w 0x54a01dc7d30f0e 0x3b407c83ef0016 0x12942518407001e 0xea005c0030766) (w 0x54c044803f01c2 0x2c041807b0006 0x2c09284a48017 0xc22005c3b30c7a)))) (q (q (q (w 0x48427980fb0022 0xeb201dc0030016 0x317c1ad86990a7e 0x1f8469887d105b2) (w 0x38406d8787046a 0x178a01fc23b13ee 0x1f9c29d82ff00c6 0x1bc3e88c5f05d6)) (q (w 0x3ec11a87e11a62 0x1ac30880590236 0x2c090823b13ee 0xa0202cc01d0006) (w 0x64c16c85190d26 0xf343fa878b078e 0x16406c80d10eba 0x53c00a803f02a6))) (q (q (w 0x8cc12a860f0d8a 0x114243803b015e 0x2c090801d01f6 0xc3c19940038006) (w 0x34c43b587d10fce 0x31c250400b803a 0xfe1ae8c988077 0x17fa022c34b1079)) (q (w 0xc741a88315057e 0x166099867915d2 0x1f32031c57901fd 0x202a032c355038a) (w 0x7cc188406f942a 0xadc13a81dc8107 0x32c16740d78b1a 0x200c08787e881db))))) (q (q (q (q (w 0x3fe00d806a81f3 0x169432e84ab00a9 0x4861af81728237 0x1e02092c3370d21) (w 0x13cc0fc405580aa 0x26c0df804282bb 0x2f409b4043812e 0x5f41188094812f)) (q (w 0x3540238344812b 0x194c0998679064a 0x88407f40bd80d6 0x4de084825481ff) (w 0x5e00b80190501 0x11200cc1ad10d1 0x1daa022c47101a6 0x34e0a587d91726))) (q (q (w 0x6860b181610425 0x70a0dfc14b0ed5 0x18e40cd41c3860e 0x71610b82948337) (w 0xe020eec2210421 0xa40a241df80ba 0x84648e874c83e7 0x84e125835f0cb1)) (q (w 0x1e1210bc3610bfd 0x1d3401b8d0503e6 0xe1c3d3812083e7 0x13ec0de41218caa) (w 0x754291421d89f2 0xc04113819a8463 0x26420cdc27b0606 0xd8c576416182c2)))) (q (q (q (w 0x3560a780d50342 0x3ec08086d10945 0x78e20381e28497 0x215442087a30461) (w 0xabc35d819a8463 0x1e8c3ef8243099e 0x23b409986791082 0xf441e419b8466)) (q (w 0x8fc02480fb021e 0xa1c2b38407048e 0x8cc37287af109a 0x7440f5853484eb) (w 0x5402582ce83a3 0xb7412a814f06b6 0x1bc46cc824705be 0xc04181860702e6))) (q (q (w 0x8cc37280af0c1e 0xe9c125883c84f3 0x10dc02482e30292 0x366406b82470ac6) (w 0x9c45c686f10ec2 0x45413c831d04ea 0x19e443387af109a 0x1b1405786b10266)) (q (w 0x35e27682330dca 0xe041a8822704f1 0x27dc42f84ed01ae 0x1ebc42c87fb0e8e) (w 0xdc68940d7909a 0x92e37f83808293 0x19043f781f30331 0x15fc395861d14a6)))))) (q (q (q (q (q (w 0x8ac11282270af2 0x1bfc0118351067a 0x8041e180c3003e 0x1fd412582ff0fee) (w 0x1bd406b87f10f16 0x2bc353860f0266 0x2c2061c2330d8a 0xb2c12940b18a76)) (q (w 0x132c29d853f0bca 0x23c1e0814502e6 0xb43ab87450eb6 0xb0415f83430eba) (w 0xc1417f81330daa 0x32a2047c3030602 0x187428681f3803e 0x39a411383c309da))) (q (q (w 0x1dec3b287750a2e 0x55c038425392e6 0x2c42f240718e72 0x3684235857909c2) (w 0x8ac03885170936 0x19e40a482530996 0x23b409986f50daa 0xc1417f82330d8a)) (q (w 0x23c1a883030602 0x18740f98ac680e3 0x13b41e181d10442 0x1d743ab87450eb6) (w 0x9ec15c82c1057e 0x30c0388381063a 0x1b14099867901ae 0x1c63a389f70466)))) (q (q (q (w 0xe240cc807507ed 0x7bc34e86410a7e 0xd0c303861d0782 0x4cc36a82af057e) (w 0x1ecc428806b0ca6 0xc0c180801f10c2 0x14fc0db40758ffa 0xe2c186408f81e2)) (q (w 0x9246d08b8d086a 0x1bd4180807506a2 0x1ecc42887fd0266 0x21842768ac70786) (w 0x1d611986c510b6 0xae415f82251a15 0xe0418e827b0d86 0x2b1c00f808f00ea))) (q (q (w 0x329c43084ed0786 0x1c442d88510f66 0x19e436a86c513ee 0x35c09982330e8e) (w 0x14641b9850c803f 0x6c41dd8581061a 0x14f427681871242 0x22744f681ad10be)) (q (w 0x19840ec83811312 0x1ebc42c87fb060e 0x1bfc0b24071909a 0x1fd409985170dea) (w 0xb2c0a240758af6 0x1d6c016888d02e6 0x13ec1e281eb0e8a 0x6b415c82c10382))))) (q (q (q (q (w 0xe0432e86f50e0a 0xc1c2bd813303b2 0x7e00f807100ea 0x79c12a82170589) (w 0x14cc188804f05c2 0x9bc11986c5022a 0x3ec25180f8805b 0x5cc06780ec80e3)) (q (w 0x13c17081e704aa 0x4542998311005a 0xb613782330d8a 0x130435f81e300e1) (w 0x3ec07c81010ede 0x27dc11986e50fd2 0xd143dd404f8e8e 0x9440258247047e))) (q (q (w 0x12e40488050446 0x72038cc5f0039 0x1c42a0804b03aa 0x2bc307804f029e) (w 0x8cc36285170a1e 0x20243a389f71272 0x203c408880b0fd2 0x14f4016404b803e)) (q (w 0x24e4405809f1b42 0x4cc3a386f513ee 0x20243f488050f1e 0x203c025857b0b8e) (w 0x1c942f0401f803e 0x92c016c2ff0bc6 0x4cc36a86f50996 0x388c0cb87fb0fea)))) (q (q (q (w 0x1c60c788c68097 0x55c2008a3f1ae1 0x1cca014c4cb0052 0x1e644198029053a) (w 0x388c0cb804b021e 0x178c3928a528097 0x1bd425b824b05fe 0x1ff43fa81330daa)) (q (w 0xc0c05e40758ff6 0x376c36182210602 0x2164083884d003a 0x101c48e8144811f) (w 0x12e43b184a10076 0x2c606a801c813f 0x1c7c3ab87450539 0x51448e82a30052))) (q (q (w 0xf4203801f018e 0x23c05786a701f6 0x1e02014c04b00ea 0x2bc3538029013e) (w 0x12c03a8101011e 0xb2014c0fb003e 0x1fd41258a0f00ae 0x4cc37a86d50ffa)) (q (w 0x34d43fd82550192 0x95201ec02904aa 0x1dfa025c1451c22 0x5fc39f830502ae) (w 0x376c0ce8dd9076e 0x20f400e822110be 0xa400f88670096 0xafc0dc404b807a))))))) (q (q (q (q (q (q (w 0xc0c016823080eb 0x1b0c4b882210602 0xa145078057003a 0x194c09986f50daa) (w 0x313a016c0c900d6 0xafc118812109f6 0x25c411083010606 0x36c047c01d0d86)) (q (w 0x194c0a7802d028a 0x1ac12a86d50c1e 0x7c1428133015e 0xb6014803d0096) (w 0xc04181807504a1 0x1b0c69889710fb6 0x12c00f801d0d76 0xa40168255007a))) (q (q (w 0x1d613b801c805b 0x12c00e822d12e1 0xc43c6402d805a 0x12e00180c70176) (w 0x31c018816d02e1 0x1b6a04fc3490006 0xd7c1c382370cb2 0x27a05ec7af10be)) (q (w 0x3ac030803102de 0x31c0958a550176 0x72030c2550192 0x36c0478285017a) (w 0x194c0a78061028a 0x1ac12a86d50c1e 0x1861428133015e 0x23e2047c8c10289)))) (q (q (q (w 0x31c09580310176 0x954064808f0006 0xa400f803d00c2 0x13cc008403d805a) (w 0x95400f802d1702 0xe02014c029007a 0x14f410c402d8e4e 0x1fd43fb81330daa)) (q (w 0x20f201ec0290ff6 0x2fc183810f005a 0xb6014803d060e 0x1861598179051d) (w 0xd8412680710bfd 0x434084806101ba 0x184649825480c3 0x1e6c574827b062a))) (q (q (w 0x1fec3fa87ef0fa2 0x8cc47687f10f16 0xb401481330cf2 0x4cc33c826d003e) (w 0x77a016c02d0052 0x18601d86ff0972 0x7dc0fc84070421 0x3ec030814509e6)) (q (w 0x7c01680290b8e 0x18605786a70ff6 0x162025c04b0255 0x1fc1af8331165e) (w 0x166099867915d2 0x954064804b1a69 0x12e016801f00c2 0x1863bf84bd02b9))))) (q (q (q (q (w 0xec030808b022d 0x71201dc0fb018e 0x764142801d1bb6 0x186426830700d6) (w 0x1c627e84fb0381 0x7040e683c50675 0x114c1c5846d0b56 0x7dc0fc84070562)) (q (w 0x1a9c24385c709e6 0x4cc3828071015e 0x50c06f80b08117 0x18415c80710116) (w 0x19e4382860f0ca6 0x4cc057806b0702 0x3ec080803b028a 0xc1c016801f0b8e))) (q (q (w 0x27a01dc0290096 0x1c432a406189e6 0x1c1406d826903ca 0x9541738333035a) (w 0x5140ec81330702 0x12c183803b00c2 0xb4014801f050a 0xf418382bc805b)) (q (w 0x512014c029005a 0xbfc024402d914e 0x9c416180cb0bc2 0x190c24d874f0af2) (w 0x283c033818508d6 0x32440588050f1e 0x2542016c7e9005a 0xed40a283991782)))) (q (q (q (w 0x1cc0368a5f0fa6 0x55c04d874f006e 0xfc410a808d0e5a 0x14f4305876f0782) (w 0x145c0168811020a 0x1c1430786b10c22 0x1ac064807b0daa 0xd2c0348133015e)) (q (w 0x7c40180f91016 0xa4404880f0fd2 0x4604f8010805b 0xce3e983490065) (w 0x40425084b90edd 0x24743a7403b81f6 0xee01d8407007b 0x51401d86dd0065))) (q (q (w 0x183c35380030022 0x203c01684f3015e 0x4600f80290fd2 0x6a00fc40d0079) (w 0x3ba014c6530342 0xd12016c2ab044e 0x1eca019c10b020e 0x58c0b387a70cce)) (q (w 0x13941b381468077 0x3ec0ac8182807b 0xf60ad803c8093 0xf40b48483028d) (w 0x9ac109814e807b 0x8dc12a860f014e 0xdea025c0af070e 0x38406e80d9024a)))))) (q (q (q (q (q (w 0x91411e82ba80c3 0x23b404482930102 0x9a412640678466 0x64c04082930522) (w 0xb3c1fa4047808e 0xcd4195804d03ca 0x13606c80dd0286 0x19940a6804702a1)) (q (w 0xa2c52c40478c62 0x3401383590682 0x1d5402281c680e7 0x9541a5888f1c26) (w 0xdc0248254808b 0x51a024c00d0296 0x35f44a984b50082 0x8403d815b0802))) (q (q (w 0x8602480030112 0x40439481550015 0xdc698876b10ea 0x194c0248021036a) (w 0x2e00e800d00d6 0x1fd43a681c70ff5 0xdc2358145008a 0x5640dd8297034a)) (q (w 0x86005800d0296 0x1e1c3f080730095 0x9540da801d006e 0x840058197001a) (w 0xa646e282f28017 0x101c686835a8043 0x10611986e50ad6 0x42022c51705a5)))) (q (q (q (w 0x13dc2b340118016 0x19f4256404989fa 0xc2a039c1330cf2 0x19e43b182ad027e) (w 0x64c149408b8266 0x23e11081bc811b 0xf2a02bc05709c1 0x5c15d8635048a)) (q (w 0xa9c0ee899103ce 0x64c28b851b067e 0xf1c3fb87e90046 0x1e2c3f887f50402) (w 0x4cc33c82850016 0x1b94362806b0ca6 0x317a00bc01d0466 0x24e41e483970aaa))) (q (q (w 0x27e14288091016 0x4cc33c8ae70eb9 0x27dc00e8017013e 0x194c11986c50476) (w 0x2faa058c00b00d6 0xc4c0c983970686 0x37a44cd40bb8486 0x5cc0c8853b0222)) (q (w 0x25c40168991014a 0x2ec0cd89730442 0x58417f83010606 0x2c40ea83cd0626) (w 0x5c1218049013e 0x1b5433c82850016 0x1ac33286530266 0x27dc11986e50d8a))))) (q (q (q (q (w 0x5e2e3801d0476 0x194c005809f0fd1 0x27dc11986c500d6 0x1c1a016c01d0476) (w 0x1261ba83a707e2 0x275453989c303ba 0x8043fb87fd0326 0x194c09986d50fea)) (q (w 0x27dc11986c500d6 0x5c016801d0476 0xb4039801c813f 0x58200bc09f002e) (w 0xc54052402d82c6 0x8841d240738a7a 0xa644f18020813f 0x13cc00b82850043))) (q (q (w 0x3641a740b18022 0xa9c15586530102 0x1ac07f8193008e 0x1e2c3fa89710d86) (w 0x2c3f482210fe2 0xc5436a80a48177 0x25c43618133054e 0x72052c6bb0442)) (q (w 0x17a05dc0170176 0x202c05d88050f1e 0x7400580b11022 0x2c405d808b00bf) (w 0xec0e1875c8117 0x4cc38280710b4a 0x2c400b825d060e 0x17c05d808b0022)))) (q (q (q (w 0x17e33e8860802f 0x202c408893914e5 0x9cc0c5805680e3 0x2c037405788fa) (w 0x25c414d899080df 0x9e432980188117 0x8d403586c312e2 0x843f087db0f0e)) (q (w 0x1f4c00885a509e6 0x7469887d10016 0x1f4c33e80170fce 0x7400b800b0fa2) (w 0x1cac048805c8043 0x9405a831d0163 0x1e2c3f887e90442 0x7400880210016))) (q (q (w 0x1cb4048876e816b 0x184403e895904b6 0x9403487470e0a 0x2c40888030266) (w 0x2d400e80110042 0xd405886c2804b 0x1e2c008801d0016 0x32450940698fe2)) (q (w 0x13c17682550472 0xf5c3a3881111ea 0x2024405806f1272 0x4c00e800b0fd2) (w 0x3662027c0210022 0x1fc1af80010dde 0x26d413780018102 0x2843a386c301fe))))))))) (q (q (q (q (q (q (q (q (w 0x1fc410080230f1a 0x169400b800b0f16 0x840088013003a 0xb742b340b18006) (w 0x69c192857917da 0x9940508189189a 0x20403f8dad1ada 0x26d41808303054a)) (q (w 0x1d1c361897104fe 0xc00982210016 0x4401082c9003a 0x2c602785c70162) (w 0xf5c05080810575 0x1ff43c680ff022a 0x1fc43fb87f50402 0x1b0c13782330d8a))) (q (q (w 0xc9205dc01d12e2 0x1fc4288e39068a 0xc0c33e82310142 0xb405d80f504fe) (w 0x1b0c4b8865304de 0x88400b800b00d6 0x4c02780b1003a 0x28600180210022)) (q (w 0x4dc20980a70ad5 0x3fc4da826f0002 0x8c3f787470d86 0x2c3c587f10402) (w 0x7400885a5002e 0xc0418180328047 0x1b0c0ea804b064a 0x1a140af86770442)))) (q (q (q (w 0xd2435c88fb0f1a 0x4c00b800b0006 0xce279801d0022 0x12e711804b00bd) (w 0x6ca039c26f00e5 0xba05dcb871846 0x14a017c1d30352 0xc017816f02da)) (q (w 0x1dea017c13d0026 0x4400e86cf0122 0x13b400c827880a7 0x66035865303aa) (w 0x24c016823100a6 0x194c18283010606 0x1b0c4b889b50c1e 0x8c3a380af00d6))) (q (q (w 0x5c00580b100ae 0x8842e380110b4a 0x62011c01d009e 0xec02f885b10a2) (w 0x9433e86c312e2 0x442d280b50142 0x1dba00cc023003a 0x1cb4048805d010a)) (q (w 0x2c3f4806f10ea 0x4400e806b0ca6 0x3c50780988017 0x80c27982f304be) (w 0x960178023827a 0xbe00c80330041 0x8400c80250015 0x19f4025400b8022))))) (q (q (q (q (w 0x1ac329802d00d2 0x64012801d002e 0x2c01780110042 0x219a008c2db0017) (w 0xee200bc85907ae 0x217c4308caf1372 0x6609986f50fc2 0x2a010c24f0015)) (q (w 0xca400540258642 0xce073800a805f 0x2a01dc11f0015 0x464005404b85e2) (w 0x14e17a800a809f 0x2a02ec2f90015 0xbdc005405f85f6 0x1be197800a80d3))) (q (q (w 0x76a042c2fd0015 0xc9c00540998022 0x2c60e7800a8143 0x2a05ac2ef0015) (w 0x2b0400540bd865a 0x30e4f4800a817f 0x2a065cb350015 0x28ec00540cf98a2)) (q (w 0x35e008828881ab 0xc7a06fc1230015 0x2c5400540e18022 0x3ae702800a81cf) (w 0x2a076c31b0015 0xe4400540ef8282 0x3d60f4800a81e3 0x2a07cca010015)))) (q (q (q (w 0x5d400541018672 0x41e4a7800a820b 0x2a084cae10015 0x32f4005410b8a86) (w 0xae015800a821b 0x2a087c1f10015 0xddc00540f381e6 0x45612c800a8223)) (q (w 0x2a02dc05b0015 0xea40054119873a 0x4864a6800a823f 0x2a003c0070015) (w 0x7b40054005800a 0x38e071800a8247 0x2a092cb590015 0xe7c00540c5818a))) (q (q (w 0x4ae00882608017 0x11a026c0110099 0x4400040478022 0x2a411a856a8003) (w 0xc8a008c0d9014e 0x2162025c04b092e 0xf5c3f3413f9c7a 0xbfc02e41418fbe)) (q (w 0x11945c180968287 0x12cc0c684a0812f 0x20fc1eb8838828b 0xc5c2484147906e) (w 0x1f4c0a5876b0fce 0x374408181be8293 0x54c044814f1722 0x7ea0a6c0af0c1e)))))) (q (q (q (q (q (w 0x1f820a8c037056a 0xf5c39c41418282 0x87c3f341558e76 0x5220acc7e50fc2) (w 0x12c1794149877e 0x72c02e404b8532 0x53c00a825482bb 0x202a00ac0af0c1e)) (q (w 0x724067415f9946 0x242328e77184a 0x1409883ab016e 0x118c41e40cf8242) (w 0x48408d87628243 0x15400181470c8a 0x1a408480f905fe 0x1a6057860f0282))) (q (q (w 0x7841ab817b05ad 0x2d409880091cee 0x1a606781cb00d2 0x30c513812902a5) (w 0xeac05b82a510fa 0x3e407382390262 0x4b205ac00303c2 0x39e0ad80eb08b2)) (q (w 0x83a075c07d02a9 0x3a140758335032a 0x1a405a80e70376 0x183c06781cb0282) (w 0x23b41208911015e 0x26a034c01d0466 0x1e41ef83eb02b6 0x1e60048a27094a)))) (q (q (q (w 0x484232815100ed 0x12a203bc0af0c1e 0x1dc0a9809d03fa 0x183c11780790242) (w 0x3540748107015e 0x56408880b7017e 0x21411c810105fe 0x20e203bc0690196)) (q (w 0x1cfa03cc21f0236 0x37ba04dc859019a 0x27642d8861194e 0x1e432e84a70185) (w 0x56403b809b013a 0x40408882ff017e 0x227403480cb020e 0x1f9a03bc01d0482))) (q (q (w 0x2e040464079813a 0x281c09487e710b6 0x1162046c0c3144e 0x2e04028409d82b6) (w 0x289c2538129011a 0x1c14057860f0186 0x7411988ed0266 0x82c075405185fe)) (q (w 0x54c069814d0526 0x2bc3588a6d1702 0x144742823311da 0x2fc11c80b7013a) (w 0x404088808501d2 0x183c065810701aa 0x740348077015e 0xa3469c81fa80a3))))) (q (q (q (q (w 0x1d3a034c23311da 0x1f4c401876f0c8a 0x183c17f806f0d86 0x782037c01d125a) (w 0xb5203bc0bd0006 0x1dc042c12f03ea 0x1dc037808480ef 0xf5c404406f80a2)) (q (w 0x5c0a080790d76 0x74120889d0032 0x5e03781cb00a2 0x66044804d029d) (w 0x202a026c1430d85 0x202440787d303fe 0x74120889d009a 0x19a00bc01700a2))) (q (q (w 0xf2428d80830f62 0x1f4c40281931016 0x90444e80511012 0x22bc3ad404d803a) (w 0x2b9c0ae801d0442 0x244436182ff0cf2 0x7402681330482 0x72c055804080df)) (q (w 0x4dc02e82550fb2 0x8d43f080010022 0x5c2d2801b00de 0x1d1c4da806b0b8e) (w 0x904488802d00a2 0x1b0c4b8826f05fe 0x1b540268221043a 0x22ba000c01d0266)))) (q (q (q (w 0x18ec04c401b82ba 0x13603080668083 0xa0428c851b03ae 0x202c1e4819307ae) (w 0x20243c788051022 0x216a037c241113a 0x6c039c85500e6 0x1b0c4b8802d05fe)) (q (w 0x4cc36a806f0442 0xa0200dc2411222 0x270c539820b0092 0x8d40a087e101fe) (w 0x1f6c3ef87e70fa6 0x1d1c4fb801b0f0e 0x6e2d281330daa 0x12611e82a70519))) (q (q (w 0x14400e80010035 0x15fc0bb4001802e 0x4406e82bb047a 0x64c28e808300ce) (w 0x1f4c402880b0792 0x90444e8809101e 0xaea00bc2330dca 0x37410d803f09f2)) (q (w 0x22419580190022 0x12437280af0c1e 0x660b1823311da 0x6e10582050051) (w 0x31201fc0410bfd 0x3da020c18112c2 0xf5c457873b042a 0x8e401b82928093))))))) (q (q (q (q (q (q (w 0x33402481cb00be 0x90444e891100f2 0x104012823311da 0x254c39c40498326) (w 0x129c120891110ea 0x1c1442d885508fe 0x72c09240518266 0x104024885900a2)) (q (w 0x25940ad8e008093 0x126012804901c6 0xa040eb838d00c1 0xd0c10e80671bde) (w 0xb4155809f1322 0x1f5c00b86c31cd2 0x4cc36a8679005e 0x64c120889d1222))) (q (q (w 0x58c28d804c802f 0x37bc1c684f903ae 0x64c1408241113a 0xbc03f803e805f) (w 0x264400c821d03ce 0x1b0c734802d0556 0x1b5433c806f0442 0x64c12089110266)) (q (w 0x216200bc267002e 0xabc17f80730fae 0x202411086c31cd2 0x19e402480170f46) (w 0x50200bc1330daa 0x66012804102ba 0xdd41f8871506b5 0xf0c563844d0416)))) (q (q (q (w 0x9603d8241113a 0xfc41d38af70501 0x5044e18a730036 0x943f287d70fce) (w 0x3fc11082ff00f6 0x1f8400c87d30d86 0x1e1c3ed87df046a 0x1ac36a89ed002e)) (q (w 0x400e81330482 0x1cd402c873e8003 0x95200bc07d0e46 0x95200cc0fb1a6e) (w 0x6e00080fb006e 0xb60b181610f1d 0x35c13780251b31 0x19e473486c30442))) (q (q (w 0x1f4c11986e50266 0x19643f087df046a 0x954008835f0dde 0x3ec0a782330dca) (w 0x7403586310002 0xbe2e3801b0f0e 0xc4404b83bd11c9 0x4040e5808506b6)) (q (w 0xbc00280a10082 0x1f843ef8027046a 0x4416686970192 0x1fc11986e504aa) (w 0x1e1c0358631029e 0x3ec00e801b002a 0x148428940118002 0x82c10381af074e))))) (q (q (q (q (w 0x1b540a0853d14e6 0x27dc11986c50266 0x1f843ef82350476 0x53c00887e700f6) (w 0x3ec03586310036 0xa82000c01d0002 0x17bc1a9401181be 0x2ac4e040158c62)) (q (w 0x2240408059015a 0x6e11986e504aa 0x9e05380a906f1 0xbe10382090105) (w 0x5ec2bc81131879 0xc07781771006 0x3c450988fb0472 0x2240a780c901f6))) (q (q (w 0x2bc3078013001a 0x45447d40378b8e 0x95a01fc00d0006 0xfc40180570122) (w 0x7401b807d0e5a 0x2bc3078013001a 0x88400a40378002 0x9c12a401580d6)) (q (w 0x79c1a780e101fa 0x68c4c88579034e 0x9bc0798189189a 0x25c43618221054a) (w 0x340358653005a 0x13e427d808e807f 0x54040803f0093 0x4c00e85c7006e)))) (q (q (q (w 0x5600081330daa 0x23ec005803b01f1 0x200a01bc00d0006 0x284c09182390916) (w 0x2240a780c901f6 0x1c14057860f001a 0x27dc11986e50266 0x148450b403b8476)) (q (w 0x1ec1058207068e 0x24e41d383d70076 0x4c00e80711012 0x8ec4fb81330daa) (w 0x4006880b1022 0x36c09b403f802a 0x68c0be8282809b 0x744b882a501e6))) (q (q (w 0x400a803f0026 0x6c01380588027 0x2044178831196a 0x200400f8802802b) (w 0x2bc353800d101e 0x5ac086808a8037 0x1b0c17f80530396 0xdc005c00b003a)) (q (w 0xc64150401f8006 0x2240a780c90226 0x171c057860f001a 0xdc0178024806f) (w 0x203c1e1818900b6 0x8cc362800d1016 0x57c105803a805f 0xf0c017881100e2)))))) (q (q (q (q (q (w 0x202c40488031272 0x8cc362800d101e 0xb52017c23b13ee 0x8602d810b0042) (w 0x9201bc8b110b1 0x96433886109da 0x10040ab806d0085 0xaa401381368077)) (q (w 0xec00b873f0e66 0xdc01283a100aa 0xa9417f8dad0042 0x1b0c110807b0102) (w 0x3b434180ff12e2 0x4cc36a8049006a 0x34016802f024e 0x1ac329801f003a))) (q (q (w 0x194c00f801a804f 0x4009802700d6 0x861e980208037 0x55c03680950275) (w 0x1cca004c04f0012 0x5e0408017009a 0x15400b80090015 0xbfc01b80250742)) (q (w 0x1b0c110807b002a 0xd434180ff12e2 0x24c006802d0042 0x7c11986e5004e) (w 0x6c00e806b0ca6 0x343a004c0010026 0xf0c24d8189054a 0x34407880b1012)))) (q (q (q (w 0xb9429689768017 0x16a402e8105011e 0x15ac2b481cb027e 0x5ec0c48239041a) (w 0xbfc0088d0f053e 0x25c43618221054a 0x1b9436a806b0ca6 0x101c07280870466)) (q (w 0x2c09980070062 0x2400387c708d6 0x400e82330d8a 0x11c03540018026) (w 0x25c2004c0d1000f 0x64c022400b855a 0x1d3c3e98809101e 0x2022008c13512e2))) (q (q (w 0x743a787d30012 0x8a004c0010056 0x4279813d058e 0x4d44b880088027) (w 0x4015801d0026 0x243425b886a8027 0xbcc05880bb0096 0x4279813d0532)) (q (w 0x54c00e80110026 0x46000802b0026 0x1ac36a80490051 0xab409540138266) (w 0x29200ac01d0002 0x1d143b1875d0a7a 0x8a200ac01d002a 0x4e41d783ef0182))))) (q (q (q (q (w 0x312c01980b90706 0xac063811902e2 0x52001c0030002 0x56000801d000e) (w 0x2400a82210291 0x13cc00181531702 0x44000802b003a 0x2c003875a802b)) (q (w 0xd3a005c001003a 0x1fc15b8315068a 0x1b0c09b86530102 0x1ac044819f12e2) (w 0x1d2c3ef87d90fce 0x88400587870fb6 0xaac1a7400b803a 0x5241378d3901b2))) (q (q (w 0x194c0408049005a 0x25c436180130daa 0xac005813300d6 0x2400e82210002) (w 0x22005c0150022 0x4015800b00ea 0x2e0ad803c8013 0xf54007811d00c9)) (q (w 0xc8c168800305e6 0x1427981190142 0x312007c0010012 0x26a008c009021e) (w 0x1a408b815b056a 0x10405080b3000a 0x3c0088239003a 0x190c3f240138012)))) (q (q (q (w 0x312c23580130fbe 0x3d42bc80110356 0x142798119001e 0x16004800d0002) (w 0x1ce4081800b106d 0x954023807d0ef2 0x3400e80a30112 0x6ec000800900d6)) (q (w 0x1f243ec400f8012 0x464001847d1896 0x340a5876b0002 0x2c52b40038012) (w 0x2e0458180890fb2 0x52c3b5800302a6 0x8ec05789590c1e 0x1f9c3a584f3003a))) (q (q (w 0x14004800d001e 0x4003801c8007 0x47c11c8038800f 0xad4279801900d2) (w 0x28c003875b10b2 0xc0028001003a 0xf9a003c009001a 0x1f6425586f900c6)) (q (w 0x7e2005c00d04c6 0x101c07d87d9028a 0x339c2298a5f1606 0x1f8400581531702) (w 0x183c0a5876b09e6 0x8ec05786a312b2 0x1c3a587e70466 0x3400080050006)))))))) (w 0x12 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h56 h59 h61 h76 h79 h95 h97 h103 h111 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2542921 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4068,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1121 82),(R u112 (R u103 Z2046 103) 112),Z3324⟩,⟨(R u15 Z317 15),(R u82 Z1332 82),(R u112 Z2261 112),Z3618⟩,⟨(R u15 Z621 15),Z1501,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u82 Z910 82),Z1781,Z2971,Z3960⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4101,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1191 56),Z2103,Z3437⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨Z664,Z1527,(R u56 Z2665 56),Z3896⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 Z1839 98),Z3016,Z4004⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z4141 u115 115),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1247,(R u98 Z2157 98),Z3500⟩,⟨Z460,Z1413,Z2365,Z3784⟩,⟨Z723,Z1606,(R u56 Z2757 56),Z3917⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),(R Z3121 u123 123),(R Z4024 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4161 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1283,(R (R Z2217 u111 111) u123 123),Z3577⟩,⟨(R u15 Z531 15),Z1455,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3833⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),Z2912,(R Z3938 u76 76)⟩,⟨(R (R Z1072 u87 87) u117 117),(R u103 Z1988 103),(R (R Z3226 u125 125) u128 128),(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4073 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1135,Z2065,Z3331⟩,⟨Z353,Z1344,Z2281,Z3633⟩,⟨(R u15 Z631 15),Z1507,Z2598,Z3875⟩,⟨Z917,(R u34 Z1800 34),Z2989,Z3984⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4118 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1201 56),(R Z2114 u97 97),Z3462⟩,⟨(R u1 Z421 1),Z1397,Z2338,Z3724⟩,⟨(R Z668 u79 79),Z1533,(R (R Z2695 u115 115) u120 120),Z3901⟩,⟨(R u18 Z971 18),Z1860,Z3086,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4147,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1256,Z2170,Z3536⟩,⟨Z512,Z1424,(R u112 Z2370 112),Z3800⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R Z1630 u16 16) u31 31),Z2799,(R (R Z3922 u76 76) u87 87)⟩,⟨Z1021,(R u98 Z1936 98),Z3195,(R (R Z4029 u87 87) u117 117)⟩⟩,⟨⟨Z261,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1470 u31 31) u61 61),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3840⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),(R (R Z2935 u59 59) u61 61),(R Z3943 u87 87)⟩,⟨(R u18 Z1087 18),(R u103 Z1997 103),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4050⟩⟩⟩,⟨⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R (R Z1154 u31 31) u55 55),Z2080,Z3339⟩,⟨(R Z378 u16 16),(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3644⟩,⟨Z637,Z1513,(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z934,(R u34 Z1811 34),Z2994,Z3988⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1230 u87 87) u120 120),(R u34 Z2122 34),Z3467⟩,⟨(R u65 Z437 65),Z1402,(R Z2351 u48 48),Z3739⟩,⟨(R Z694 u16 16),Z1538,Z2719,Z3907⟩,⟨(R u18 Z984 18),(R u103 Z1882 103),(R Z3094 u59 59),Z4014⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4151,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1265,(R Z2191 u59 59),Z3542⟩,⟨(R u15 Z518 15),Z1433,Z2380,Z3806⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1646,(R u56 Z2870 56),(R Z3926 u76 76)⟩,⟨Z1032,(R u98 Z1943 98),(R Z3200 u61 61),Z4034⟩⟩,⟨⟨Z287,(R u18 Z1303 18),Z2233,Z3595⟩,⟨Z573,Z1479,Z2512,Z3849⟩,⟨(R u18 Z890 18),(R u98 Z1742 98),(R (R Z2960 u123 123) u125 125),Z3950⟩,⟨(R u82 Z1107 82),Z2011,(R u63 (R u56 Z3269 56) 63),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4091 u115 115),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u56 Z1186 56),Z2094,Z3397⟩,⟨Z402,Z1381,Z2311,Z3670⟩,⟨Z652,Z1519,(R u56 Z2653 56),Z3884⟩,⟨Z938,(R u98 Z1829 98),Z3003,Z3997⟩⟩,⟨⟨⟨Z159,(R Z4128 u117 117),Z159,Z159⟩,Z1235,(R u98 Z2145 98),Z3493⟩,⟨(R u65 Z447 65),Z1407,(R u112 Z2359 112),Z3763⟩,⟨Z713,Z1542,(R (R Z2726 u55 55) u61 61),(R Z3912 u115 115)⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),Z3113,(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4156 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,Z2198,Z3560⟩,⟨(R u15 Z524 15),(R Z1446 u76 76),(R u112 Z2472 112),Z3828⟩,⟨(R u112 Z819 112),(R (R Z1655 u95 95) u128 128),(R u56 (R Z2880 u55 55) 56),(R Z3933 u76 76)⟩,⟨Z1044,(R u98 Z1950 98),Z3222,Z4040⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1319 82),Z2252,Z3614⟩,⟨(R Z590 u16 16),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R u82 Z903 82),Z1766,Z2965,(R Z3955 u115 115)⟩,⟨(R u82 Z1114 82),(R u112 (R u103 Z2039 103) 112),Z3318,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4069,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1126,(R u112 Z2052 112),Z3325⟩,⟨(R u103 Z330 103),Z1337,(R u112 Z2266 112),Z3619⟩,⟨(R u15 Z622 15),Z1502,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R u82 Z912 82),(R u103 Z1790 103),Z2972,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1192 56),Z2106,Z3452⟩,⟨(R u1 Z411 1),(R (R Z1393 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨(R Z665 u79 79),Z1528,Z2671,Z3898⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z1840 98),Z3017,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4142 u115 115),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1248,(R u98 Z2158 98),Z3506⟩,⟨Z472,Z1414,(R u112 Z2367 112),Z3786⟩,⟨(R u15 Z735 15),Z1617,Z2762,(R Z3918 u76 76)⟩,⟨(R u82 Z1010 82),(R u34 Z1917 34),(R (R Z3122 u123 123) u128 128),(R Z4026 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4165,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1285,(R Z2218 u111 111),Z3578⟩,⟨Z554,Z1464,(R u112 (R Z2483 u111 111) 112),Z3835⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),Z2922,(R Z3939 u76 76)⟩,⟨Z1076,(R u119 (R u103 Z1990 103) 119),(R (R Z3227 u125 125) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4074 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1141,Z2067,Z3333⟩,⟨Z360,Z1355,Z2294,Z3635⟩,⟨(R u15 Z632 15),Z1508,Z2610,Z3876⟩,⟨Z922,(R u34 Z1801 34),Z2990,Z3985⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4119 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1202 56),(R Z2115 u97 97),Z3463⟩,⟨(R u1 Z423 1),Z1399,Z2339,Z3733⟩,⟨(R Z670 u79 79),Z1534,(R (R Z2696 u115 115) u120 120),Z3902⟩,⟨(R u18 Z972 18),Z1872,Z3087,Z4011⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4148,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1259,Z2172,Z3538⟩,⟨(R u15 Z513 15),Z1425,(R u112 Z2371 112),Z3801⟩,⟨(R (R u15 Z746 15) u16 16),(R (R Z1631 u16 16) u31 31),(R (R Z2800 u117 117) u120 120),(R Z3923 u76 76)⟩,⟨Z1023,(R u98 Z1937 98),Z3196,(R Z4031 u87 87)⟩⟩,⟨⟨Z262,(R u18 Z1293 18),Z2223,Z3591⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1471 u31 31) u61 61),Z2488,Z3841⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨(R u18 Z1089 18),(R u119 (R u103 Z2000 103) 119),(R u63 Z3265 63),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4081,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1155 u31 31) u55 55),Z2083,Z3341⟩,⟨(R Z379 u16 16),(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3651⟩,⟨Z638,Z1514,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z935,(R u98 Z1826 98),Z2995,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1231 u87 87) u120 120),(R u34 Z2125 34),Z3488⟩,⟨(R u65 Z440 65),Z1403,(R u112 Z2356 112),Z3741⟩,⟨Z699,Z1539,(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨(R u18 Z985 18),(R u103 Z1893 103),(R Z3096 u59 59),Z4015⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1267,(R Z2193 u59 59),Z3543⟩,⟨(R u15 Z519 15),Z1438,(R u63 Z2394 63),Z3823⟩,⟨(R (R u15 Z750 15) u31 31),Z1649,(R u56 Z2871 56),(R Z3929 u76 76)⟩,⟨Z1037,(R u98 Z1944 98),(R Z3201 u61 61),Z4035⟩⟩,⟨⟨Z288,(R u18 Z1305 18),Z2239,Z3596⟩,⟨Z574,(R Z1494 u95 95),(R (R (R Z2537 u97 97) u115 115) u117 117),Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2961 u123 123) u125 125),Z3951⟩,⟨(R u82 Z1108 82),(R u56 Z2027 56),(R u63 Z3271 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4093 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,Z2096,Z3399⟩,⟨Z403,(R Z1388 u95 95),Z2320,Z3691⟩,⟨Z653,Z1520,(R u56 Z2654 56),Z3885⟩,⟨Z940,(R u98 Z1836 98),Z3004,Z3998⟩⟩,⟨⟨⟨Z174,Z4130,Z174,Z174⟩,Z1236,(R u98 Z2148 98),Z3495⟩,⟨(R u65 Z449 65),Z1410,Z2361,Z3765⟩,⟨Z718,Z1547,Z2753,(R Z3913 u117 117)⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R (R Z3118 u123 123) u128 128),(R Z4019 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4157 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1277,Z2200,Z3572⟩,⟨(R u15 Z525 15),Z1447,(R u112 Z2474 112),Z3829⟩,⟨(R u112 Z823 112),(R (R Z1656 u95 95) u128 128),(R u56 (R Z2881 u55 55) 56),(R (R Z3934 u76 76) u115 115)⟩,⟨Z1048,Z1955,Z3223,Z4042⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R u112 Z2254 112),Z3615⟩,⟨Z618,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u82 Z906 82),(R Z1768 u39 39),Z2966,(R Z3956 u117 117)⟩,⟨(R u82 Z1115 82),(R u103 Z2041 103),Z3319,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1130,(R u112 Z2055 112),Z3327⟩,⟨(R u103 Z333 103),Z1341,(R Z2273 u76 76),Z3620⟩,⟨Z628,Z1503,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R u82 Z914 82),(R (R Z1796 u97 97) u115 115),Z2977,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1197 56),Z2109,Z3458⟩,⟨(R u1 Z417 1),Z1394,(R (R Z2328 u111 111) u125 125),Z3721⟩,⟨(R Z666 u79 79),Z1529,Z2693,Z3899⟩,⟨(R (R Z969 u87 87) u115 115),Z1850,Z3071,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z194,(R Z4143 u117 117),Z194,Z194⟩,Z1251,(R u98 Z2160 98),Z3517⟩,⟨(R (R Z507 u66 66) u76 76),Z1415,(R u112 Z2368 112),Z3787⟩,⟨(R u15 Z739 15),(R Z1628 u31 31),(R u56 Z2767 56),(R Z3920 u76 76)⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),(R Z3123 u128 128),(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z244,Z4166,Z244,Z244⟩,Z1286,(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨Z558,(R Z1468 u31 31),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3837⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2933 u59 59) u61 61),Z3941⟩,⟨(R u18 Z1077 18),(R u119 (R u103 Z1994 103) 119),(R Z3229 u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1151 u31 31) u55 55),Z2076,Z3335⟩,⟨Z363,(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3639⟩,⟨(R u15 Z633 15),Z1509,(R (R Z2615 u55 55) u59 59),Z3877⟩,⟨Z924,(R u34 Z1802 34),Z2991,Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4121,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1222,(R Z2116 u97 97),Z3464⟩,⟨(R u1 Z424 1),Z1400,Z2348,Z3735⟩,⟨Z681,Z1535,Z2707,Z3903⟩,⟨(R u18 Z981 18),(R Z1874 u39 39),(R Z3092 u59 59),Z4012⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4149,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1260,Z2174,Z3539⟩,⟨Z516,Z1427,Z2374,Z3803⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1643,(R (R Z2801 u117 117) u120 120),(R Z3924 u76 76)⟩,⟨Z1025,(R u98 Z1938 98),(R Z3198 u61 61),(R Z4032 u87 87)⟩⟩,⟨⟨Z275,(R u18 Z1297 18),Z2226,Z3593⟩,⟨(R (R Z563 u76 76) u79 79),(R (R Z1473 u31 31) u61 61),Z2499,Z3847⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z2948,Z3945⟩,⟨(R u18 Z1094 18),(R u119 (R u103 Z2003 103) 119),(R u63 (R u56 Z3266 56) 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,Z2091,Z3392⟩,⟨Z400,Z1370,Z2307,Z3661⟩,⟨Z650,Z1515,Z2647,Z3882⟩,⟨Z936,(R u98 Z1827 98),Z2997,Z3995⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,(R (R Z1232 u87 87) u120 120),(R u34 Z2131 34),Z3489⟩,⟨(R u65 Z443 65),Z1404,(R u112 Z2357 112),Z3745⟩,⟨Z700,Z1540,(R (R Z2722 u55 55) u61 61),Z3910⟩,⟨(R u82 Z997 82),(R (R Z1903 u97 97) u117 117),Z3111,Z4016⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4153 u115 115) u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1268,(R Z2195 u59 59),Z3553⟩,⟨Z521,(R Z1441 u76 76),(R u63 (R u15 Z2398 15) 63),Z3826⟩,⟨Z817,(R Z1653 u95 95),(R u56 Z2872 56),(R Z3930 u76 76)⟩,⟨Z1038,(R u98 Z1948 98),Z3220,Z4036⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1306 18),Z2243,Z3602⟩,⟨Z575,(R (R Z1495 u95 95) u125 125),Z2541,Z3858⟩,⟨(R u82 Z901 82),Z1746,(R Z2962 u123 123),Z3953⟩,⟨(R u82 Z1109 82),(R u56 Z2030 56),(R u63 (R u56 Z3273 56) 63),(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4097,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1189 56),Z2097,Z3405⟩,⟨Z404,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3696⟩,⟨Z654,Z1522,Z2656,Z3886⟩,⟨Z941,(R u98 Z1837 98),Z3007,Z4002⟩⟩,⟨⟨⟨Z186,Z4131,Z186,Z186⟩,Z1239,(R u98 Z2151 98),Z3496⟩,⟨(R u65 Z450 65),Z1411,Z2362,Z3773⟩,⟨Z721,Z1551,(R u56 Z2755 56),Z3915⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4159 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1280,Z2205,Z3574⟩,⟨(R u15 Z529 15),Z1452,(R u112 Z2476 112),Z3830⟩,⟨(R (R Z824 u76 76) u79 79),(R (R Z1657 u95 95) u128 128),(R u56 (R Z2883 u55 55) 56),(R (R Z3935 u76 76) u117 117)⟩,⟨Z1057,(R u103 Z1985 103),(R (R Z3224 u125 125) u128 128),Z4043⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1325 82),(R u112 Z2255 112),Z3616⟩,⟨(R u15 Z619 15),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3862⟩,⟨(R u82 Z907 82),(R u103 Z1777 103),Z2968,Z3958⟩,⟨(R u82 Z1119 82),(R u112 (R u103 Z2042 103) 112),Z3321,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4072,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1132,Z2064,Z3328⟩,⟨(R (R Z347 u79 79) u87 87),Z1343,Z2276,Z3632⟩,⟨(R u15 Z630 15),Z1504,Z2597,Z3874⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z2978,Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1200 56),(R Z2112 u97 97),Z3460⟩,⟨(R u1 Z420 1),Z1395,Z2329,Z3722⟩,⟨(R Z667 u79 79),Z1530,(R (R Z2694 u115 115) u120 120),(R Z3900 u87 87)⟩,⟨Z970,Z1852,Z3085,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4144 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1254,(R u98 Z2161 98),Z3524⟩,⟨(R (R Z509 u66 66) u76 76),Z1421,(R u112 Z2369 112),Z3789⟩,⟨(R u15 Z742 15),(R (R Z1629 u16 16) u31 31),(R u56 Z2768 56),(R Z3921 u76 76)⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),Z3177,(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨Z249,Z4167,Z249,Z249⟩,Z1288,(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1469 u31 31) u61 61),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3839⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2934 u59 59) u61 61),Z3942⟩,⟨(R u18 Z1081 18),(R u119 (R u103 Z1996 103) 119),(R u63 Z3235 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4077,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1153 u31 31) u55 55),Z2077,Z3337⟩,⟨(R Z374 u16 16),(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3641⟩,⟨(R u15 Z634 15),Z1510,(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨Z926,(R u34 Z1810 34),Z2992,Z3987⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1225,Z2117,Z3465⟩,⟨Z429,Z1401,Z2349,Z3737⟩,⟨(R Z692 u16 16),Z1536,Z2710,Z3904⟩,⟨(R u18 Z982 18),(R u103 Z1880 103),(R Z3093 u59 59),Z4013⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4150,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1262,Z2185,Z3540⟩,⟨(R u15 Z517 15),Z1429,Z2375,Z3805⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1644,(R (R Z2802 u117 117) u120 120),(R Z3925 u76 76)⟩,⟨Z1027,(R u98 Z1942 98),(R Z3199 u61 61),(R Z4033 u87 87)⟩⟩,⟨⟨Z283,(R u18 Z1299 18),Z2231,Z3594⟩,⟨Z569,Z1478,Z2511,Z3848⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z3946⟩,⟨(R u82 Z1103 82),(R (R u103 Z2006 103) u111 111),(R u63 Z3268 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1184,Z2093,Z3395⟩,⟨Z401,Z1375,Z2309,Z3665⟩,⟨Z651,Z1516,(R u56 Z2652 56),Z3883⟩,⟨Z937,(R u98 Z1828 98),Z2998,Z3996⟩⟩,⟨⟨⟨Z146,(R Z4127 u115 115),Z146,Z146⟩,(R (R Z1233 u87 87) u120 120),(R u34 Z2134 34),Z3491⟩,⟨(R u65 Z446 65),Z1406,(R u112 Z2358 112),Z3756⟩,⟨Z701,Z1541,(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨(R u82 Z998 82),Z1905,Z3112,(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4155 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1273,(R Z2196 u59 59),Z3559⟩,⟨Z522,(R Z1444 u76 76),(R u63 (R u15 Z2401 15) 63),Z3827⟩,⟨(R u112 Z818 112),(R (R Z1654 u95 95) u128 128),(R u56 Z2874 56),(R Z3932 u76 76)⟩,⟨Z1039,(R u98 Z1949 98),Z3221,Z4039⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1316 82),(R u112 Z2250 112),Z3613⟩,⟨(R Z588 u16 16),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨(R u82 Z902 82),Z1754,(R (R Z2964 u123 123) u125 125),Z3954⟩,⟨(R u82 Z1113 82),(R (R Z2033 u39 39) u48 48),Z3317,(R Z4060 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,Z2102,Z3434⟩,⟨Z405,(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3716⟩,⟨Z663,Z1525,(R u56 Z2664 56),(R Z3895 u76 76)⟩,⟨Z951,(R u98 Z1838 98),Z3015,Z4003⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4132,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1242,(R u98 Z2154 98),Z3498⟩,⟨(R u65 Z452 65),Z1412,Z2363,Z3774⟩,⟨Z722,Z1552,(R u56 Z2756 56),Z3916⟩,⟨(R u82 Z1008 82),(R u34 Z1912 34),(R (R Z3120 u123 123) u128 128),(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4160 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1282,Z2211,Z3575⟩,⟨(R u15 Z530 15),Z1453,(R u112 Z2479 112),Z3832⟩,⟨Z830,(R u34 (R u1 Z1663 1) 34),(R u56 (R Z2884 u55 55) 56),(R Z3937 u76 76)⟩,⟨(R (R Z1071 u87 87) u117 117),(R u119 (R u103 Z1987 103) 119),(R (R Z3225 u125 125) u128 128),(R Z4044 u115 115)⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1329 82),Z2257,Z3617⟩,⟨(R u15 Z620 15),Z1500,(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R u82 Z909 82),(R u103 Z1779 103),Z2969,Z3959⟩,⟨(R u82 Z1120 82),(R u103 Z2044 103),Z3323,Z4065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
