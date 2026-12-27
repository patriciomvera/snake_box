import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2499505 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128657222615126) (lf 90119) (lf 90119)) (lf 12416524425) (lf 6510223433) (lf 3293443)) (node (lf 5301723143) (lf 3959873587) (lf 53332287332377) (lf 3293509)) (node (lf 963870386017198226) (lf 8389107741) (lf 7181492323) (lf 3277173)) (node (lf 270353) (lf 13490512009) (lf 130307900154029) (lf 11678277678))) (node (node (node (lf 4764917767) (lf 16644874360) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 6107619411) (lf 3440927)) (node (lf 7674638256168252850316) (lf 12685090997) (lf 12765570287405265141786) (lf 3293523)) (node (lf 3959660571) (lf 21475328048) (lf 128108608643239) (lf 3383707)) (node (lf 1400995) (lf 120410416455883) (lf 203417436569650) (lf 117659421818926))) (node (node (lf 900812294652502150) (lf 15906349229) (lf 7852433491) (lf 3309867)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 68725987057749) (lf 3318163)) (node (lf 837755303000948874) (lf 1630279) (lf 13282196222757367775272) (lf 123154966773776)) (node (lf 56628003282983) (lf 7315497035) (lf 1135041811574325428) (lf 128655075131446))) (node (node (lf 13624500363) (lf 3288719377) (lf 12617996333166656798742) (lf 3391803)) (node (lf 5838659603) (lf 1414163272302936090) (lf 778327) (lf 3391851)) (node (lf 2214780943) (lf 127008023109831) (lf 129207851638955) (lf 15369175064)) (node (lf 6715398561535624495238) (lf 12322848423038629232654) (lf 1711436585663037532) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 15369715802) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 114912858316945) (lf 3449251)) (node (lf 96216999387271) (lf 102816485367955) (lf 66526963769369) (lf 3293511)) (node (lf 10330573015638421454868) (lf 103916399599773) (lf 1876195) (lf 3375481)) (node (lf 2214830097) (lf 1044949476249747592) (lf 7315726417) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 1812127763) (lf 16443154581) (lf 14698561690) (lf 3424599)) (node (lf 6107127827) (lf 581699) (lf 127558852821158) (lf 3506559)) (node (lf 1384611) (lf 120410282221707) (lf 8389599349) (lf 126455514972206))) (node (node (lf 5033287691) (lf 25841409253391) (lf 16443416787) (lf 3457327)) (node (lf 117108525670547) (lf 136901614297241) (lf 68725987057693) (lf 3514795)) (node (lf 1286173) (lf 56630687948871) (lf 1049465172316979368) (lf 136349106503696)) (node (lf 56628003266567) (lf 15906480331) (lf 206716307144808) (lf 113262180548666))) (node (node (lf 95118293049483) (lf 401449) (lf 14430126230) (lf 3350935)) (node (lf 5838921751) (lf 12550758555) (lf 53332555800609) (lf 3375473)) (node (lf 1288047087359016974) (lf 963883583378350214) (lf 129758144315562) (lf 95667980976156)) (node (lf 1384489) (lf 936862535504150670) (lf 16980541676) (lf 117661569302606)))) (node (node (node (node (lf 1335443) (lf 138553095848026) (lf 1335443) (lf 1335443)) (lf 58827026554891) (lf 123709085556881) (lf 3383707)) (node (lf 113811198697607) (lf 4094074931) (lf 1794139) (lf 3244363)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 1892455) (lf 3539321)) (node (lf 88521223381137) (lf 58829979623499) (lf 202317388120144) (lf 15436374118))) (node (node (lf 13356032135) (lf 4094042157) (lf 120410953375891) (lf 3309861)) (node (lf 5570256915) (lf 170427993702422) (lf 53332555817045) (lf 3342681)) (node (lf 85232590957988797898440714) (lf 630857) (lf 1908841) (lf 10939924496)) (node (lf 1482921) (lf 129206509461643) (lf 8389566517) (lf 102266795671606))) (node (node (lf 9597722763) (lf 1360112928808026126) (lf 1761367) (lf 3391797)) (node (lf 954862087519248530) (lf 1116994424628740264) (lf 6510338139) (lf 3342691)) (node (lf 6936696433977169445004) (lf 98530627489893313900199942) (lf 59930565173291) (lf 95667712540696)) (node (lf 10847144912192706764806) (lf 1695823) (lf 16712106216) (lf 15369453626))) (node (node (lf 1171471) (lf 97318457409704) (lf 66526426882133) (lf 3473729)) (node (lf 118207768879251) (lf 4094124077) (lf 12986944728738332016672) (lf 3482023)) (node (lf 1288081172219478030) (lf 5436416071) (lf 8389501035) (lf 113260167282716)) (node (lf 7046832169) (lf 1712209) (lf 139104597409980) (lf 126457662455886)))) (node (node (node (node (lf 1543626759) (lf 136354475212896) (lf 1543626759) (lf 1543626759)) (lf 10994736881380184383498) (lf 1008921229187940496) (lf 3522841)) (node (lf 114910844690577) (lf 11363716799950764785684) (lf 50033349713947) (lf 3490127)) (node (lf 828750302635278472) (lf 1532079) (lf 1612345848116297766) (lf 3391869)) (node (lf 88521156264080) (lf 58829979607051) (lf 7852548179) (lf 100067235512366))) (node (node (lf 110511187370119) (lf 12684992683) (lf 119861130453138) (lf 3309863)) (node (lf 12013723795) (lf 12416639127) (lf 68725718605909) (lf 3539291)) (node (lf 120407060603019) (lf 1876169) (lf 66527500755017) (lf 9664225296)) (node (lf 1876149) (lf 1053962173263995018) (lf 13724936103172250435636) (lf 119858981978166))) (node (node (lf 11476787339) (lf 3288719405) (lf 47834326425623) (lf 3473719)) (node (lf 3691192343) (lf 33539064422427) (lf 6376087639) (lf 3178857)) (node (lf 846763051944411276) (lf 127007486189767) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 127004935774343) (lf 43435743043599) (lf 16712007864) (lf 138550948364346))) (node (node (lf 5301739535) (lf 3691421747) (lf 66526426882121) (lf 3178821)) (node (lf 118209782145171) (lf 68723570860061) (lf 15101198496) (lf 3424627)) (node (lf 6509830173) (lf 7047094345) (lf 8389500973) (lf 126454307012636)) (node (lf 15637749927) (lf 5436465225) (lf 3187075) (lf 119861129461846))))) (node (node (node (node (node (lf 548871) (lf 136353804124246) (lf 548871) (lf 548871)) (lf 15637881001) (lf 6510223377) (lf 3326211)) (node (lf 5301985295) (lf 3691405331) (lf 66526426865689) (lf 3342661)) (node (lf 963870386017198214) (lf 95509714816837451367415836) (lf 1594332549051342914) (lf 3309941)) (node (lf 6509830161) (lf 15638077641) (lf 139104127393965) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 16913309820) (lf 4765048839) (lf 4765048839)) (lf 129204361715851) (lf 50033618214931) (lf 3473695)) (node (lf 7674638256168252850312) (lf 12416622741) (lf 120410684874907) (lf 3342675)) (node (lf 6107144219) (lf 21475328032) (lf 128108608413863) (lf 3408255)) (node (lf 1466531) (lf 129206509478091) (lf 203417436438578) (lf 119858445107246))) (node (node (lf 1138699) (lf 15906218125) (lf 6241853525) (lf 3326251)) (node (lf 46732801122323) (lf 136901614297269) (lf 53332555767837) (lf 3375457)) (node (lf 981886983818403986) (lf 47834058006599) (lf 136904835915977) (lf 15369109520)) (node (lf 56628540153895) (lf 6241787981) (lf 2039929) (lf 136351656640566))) (node (node (lf 7453250302387237781643) (lf 401453) (lf 12617996332616565440534) (lf 3440955)) (node (lf 47832446984211) (lf 1414162721943142426) (lf 778319) (lf 3457387)) (node (lf 1812127759) (lf 118211393151111) (lf 129758144512202) (lf 136349643374616)) (node (lf 8486285992611741450374) (lf 114912858300615) (lf 1711436585663037500) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 126458467762266) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 123709085573321) (lf 3482023)) (node (lf 113809185431687) (lf 819754100241744018) (lf 66526426767385) (lf 3342663)) (node (lf 10330573015638421454856) (lf 139100906021037) (lf 1908965) (lf 3424633)) (node (lf 6509830173) (lf 1663051) (lf 7315726385) (lf 14631067738))) (node (node (node (lf 13355835527) (lf 136355146301546) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 120410953392339) (lf 3195173)) (node (lf 3422740499) (lf 1499191) (lf 14698496154) (lf 3490135)) (node (lf 3959644171) (lf 614467) (lf 1044962122311188646) (lf 3539327)) (node (lf 1417379) (lf 129206375243915) (lf 8121131093) (lf 128654538260526))) (node (node (lf 2885902347) (lf 1360113478899417126) (lf 14295916693) (lf 3506479)) (node (lf 99516339658901) (lf 136901614280857) (lf 105180088500219139439820828) (lf 3539297)) (node (lf 103914654638235) (lf 47834057990151) (lf 1117020815994978472) (lf 138548129792016)) (node (lf 56628540137479) (lf 15906513101) (lf 206716307144792) (lf 117660227125306))) (node (node (lf 95118293082253) (lf 401425) (lf 14430027926) (lf 3375425)) (node (lf 47832446984199) (lf 846779546229620890) (lf 12986944728738600517712) (lf 3408241)) (node (lf 1288081172622163990) (lf 1035941177416278150) (lf 1062978719843958954) (lf 100066027552796)) (node (lf 3288670247) (lf 114363102478478) (lf 139104597409980) (lf 119860592590926)))) (node (node (node (node (lf 89070240874630) (lf 15369764960) (lf 89070240874630) (lf 89070240874630)) (lf 58827831861259) (lf 123709085524113) (lf 3211535)) (node (lf 783705509597364358) (lf 7852171315) (lf 51133398278219) (lf 3342667)) (node (lf 720660063086346376) (lf 851282596235411612) (lf 57731273482311) (lf 3187075)) (node (lf 123705863938201) (lf 58829979639883) (lf 202317388120112) (lf 15704809578))) (node (node (lf 84122371432583) (lf 7315267629) (lf 119861130461395) (lf 3326245)) (node (lf 5570453523) (lf 170427993604118) (lf 53332555817037) (lf 3359067)) (node (lf 102814874558611) (lf 1459212463857270850) (lf 8121032807) (lf 95667175669776)) (node (lf 1876137) (lf 129207314768011) (lf 68727597867093) (lf 12214362166))) (node (node (lf 10403029131) (lf 11745452175) (lf 48934106587207) (lf 3359031)) (node (lf 1237015) (lf 1531963) (lf 6510338135) (lf 3359079)) (node (lf 720662262378037388) (lf 98531217785703672605851654) (lf 59930564976683) (lf 100065759117336)) (node (lf 127005338443943) (lf 44535523139655) (lf 136905574121656) (lf 126456320278586))) (node (node (lf 1140973579) (lf 97318323159184) (lf 53332287348809) (lf 3506497)) (node (lf 100615582834823) (lf 4094124061) (lf 1843408) (lf 3539313)) (node (lf 1318945) (lf 5973286983) (lf 7315742797) (lf 117658213859356)) (node (lf 11879653543) (lf 53331750412365) (lf 139104597409980) (lf 128656685744206)))) (node (node (node (node (lf 2617368583) (lf 138553498501216) (lf 2617368583) (lf 2617368583)) (lf 129204361732267) (lf 1728595) (lf 3244315)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 12765570287955625001034) (lf 3539279)) (node (lf 1269787) (lf 1499311) (lf 1612345848116068390) (lf 3416479)) (node (lf 123156108116120) (lf 99739700883462732043010058) (lf 7852417075) (lf 102266258800686))) (node (node (lf 92919001391241) (lf 15906218155) (lf 1744981) (lf 3162411)) (node (lf 14161207443) (lf 101717107859607) (lf 68725718605901) (lf 3178845)) (node (lf 120409073885339) (lf 1745101) (lf 66527500754985) (lf 113259361976336)) (node (lf 1026919682631073954) (lf 1679437) (lf 139104933028053) (lf 123157516910646))) (node (node (lf 13624270987) (lf 3288719401) (lf 12617996333166656897094) (lf 3506487)) (node (lf 5838675991) (lf 32439015923739) (lf 6376087631) (lf 3211625)) (node (lf 846764701413179532) (lf 113812943986823) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 127005875364007) (lf 12322848423588720623686) (lf 136905574121656) (lf 13825065027))) (node (node (lf 3154239499) (lf 32439150206995) (lf 48934106505241) (lf 3195205)) (node (lf 118209782145159) (lf 4094074909) (lf 15101198496) (lf 3473779)) (node (lf 2214797329) (lf 7047159881) (lf 13429788191944845393964) (lf 128653330300956)) (node (lf 12416589993) (lf 6510223439) (lf 3195139) (lf 123159664394326))))) (node (node (node (node (node (lf 1161964988953346054) (lf 138552827412566) (lf 1161964988953346054) (lf 1161964988953346054)) (lf 15637749897) (lf 101553310987325458780586000) (lf 3350935)) (node (lf 81605370723237347941498886) (lf 3959840787) (lf 66526963769417) (lf 3162439)) (node (lf 963870385950048390) (lf 103916399665309) (lf 126459139874978) (lf 3342709)) (node (lf 794657) (lf 14027399305) (lf 1067481769849749676) (lf 12483584058))) (node (node (node (lf 11208302727) (lf 128658296356966) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 5839151123) (lf 3490079)) (node (lf 1204243) (lf 16443187381) (lf 14698561738) (lf 3359063)) (node (lf 50031738724379) (lf 175925887369248) (lf 127008828350631) (lf 3441023)) (node (lf 1859747) (lf 113813212455051) (lf 203416228479026) (lf 123156980039726))) (node (node (lf 1812062219) (lf 1433647) (lf 7852466261) (lf 3359023)) (node (lf 86321931657363) (lf 101717107875993) (lf 68725987057741) (lf 3408225)) (node (lf 981886983818403978) (lf 56630151028807) (lf 136904835915945) (lf 126453501706256)) (node (lf 30239724199943) (lf 7315628109) (lf 66528306077785) (lf 138550679928886))) (node (node (lf 86321394720907) (lf 3288702993) (lf 118211661586583) (lf 3522875)) (node (lf 3691175943) (lf 12685107371) (lf 1843297) (lf 3244397)) (node (lf 6375563287) (lf 127007486173319) (lf 129758144512170) (lf 138548666662936)) (node (lf 8486322021408760414342) (lf 114912858300559) (lf 1711436585662906428) (lf 15704342595)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 114912858284177) (lf 3514795)) (node (lf 113811198713999) (lf 837768498751226002) (lf 103971162662587912732344344) (lf 3162443)) (node (lf 84122774184073) (lf 139100906021021) (lf 1941733) (lf 3449251)) (node (lf 6509830169) (lf 50033081294923) (lf 7315529777) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 138554169589866) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 118211795902611) (lf 3227941)) (node (lf 5570224147) (lf 30239992635415) (lf 120410617757850) (lf 3539287)) (node (lf 6107127819) (lf 680003) (lf 127558852591782) (lf 83572547584016)) (node (lf 1482915) (lf 129207314800843) (lf 8121131061) (lf 136351119769646))) (node (node (lf 5033385995) (lf 1360113478899417102) (lf 16443416725) (lf 3522863)) (node (lf 117108525703317) (lf 136901614182553) (lf 105181121517887267174711324) (lf 3162467)) (node (lf 103914386186389) (lf 56630151012359) (lf 1925227) (lf 85772107743256)) (node (lf 10846928735012546469894) (lf 14027432077) (lf 206716307046488) (lf 119859250413626))) (node (node (lf 112710479126669) (lf 97318524526737) (lf 118211594469526) (lf 3408193)) (node (lf 84023517546404981246148614) (lf 1548349) (lf 12986944728738600517664) (lf 3441009)) (node (lf 1288081172622163982) (lf 1035945575462789254) (lf 129207784521898) (lf 102265050841116)) (node (lf 7046766631) (lf 114363102445710) (lf 16980541628) (lf 123159127523406)))) (node (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 10994520702001000833034) (lf 1008921229322191048) (lf 3244303)) (node (lf 1187857) (lf 4094074901) (lf 51133398278171) (lf 3359055)) (node (lf 828750302635278484) (lf 1135011022429913260) (lf 57731273482279) (lf 3219847)) (node (lf 123705863938193) (lf 50033081278475) (lf 202317387923504) (lf 16644333688))) (node (node (lf 92918464454791) (lf 7315365933) (lf 117661972979858) (lf 3162407)) (node (lf 10403094675) (lf 1396146124410372118) (lf 68725987057755) (lf 3391835)) (node (lf 120407060603027) (lf 1679561) (lf 7047274569) (lf 100065222246416)) (node (lf 1482925) (lf 981897982156300426) (lf 68727597867061) (lf 113261912113206))) (node (node (lf 13624254603) (lf 792729753094504590) (lf 48934106587159) (lf 3408183)) (node (lf 1677910035) (lf 33539064487979) (lf 6510338127) (lf 3424615)) (node (lf 846764701413228692) (lf 98531217821732469624815622) (lf 58830516477995) (lf 102264782405656)) (node (lf 100616656707719) (lf 44535523139599) (lf 16712106168) (lf 128655343566906))) (node (node (lf 1140973575) (lf 1466419) (lf 66526963769431) (lf 3522881)) (node (lf 118207768879239) (lf 8389107771) (lf 15101198496) (lf 3359091)) (node (lf 2214830105) (lf 7047028807) (lf 7315742765) (lf 119857237147676)) (node (lf 12416524455) (lf 5436465229) (lf 3129438) (lf 136353267253326)))) (node (node (node (node (lf 4764852231) (lf 15436914790) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 5839167571) (lf 3359007)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 12765570287955625000986) (lf 3244369)) (node (lf 1946378259) (lf 12483739822) (lf 1612345298024710182) (lf 3539325)) (node (lf 123156108116112) (lf 99740291179273090748661770) (lf 6644457523) (lf 11677491246))) (node (node (lf 110511187435657) (lf 12685025453) (lf 5973385299) (lf 3195179)) (node (lf 14161240211) (lf 12282290327) (lf 51133398229021) (lf 3244381)) (node (lf 120409073868947) (lf 1876181) (lf 8121032777) (lf 117657408552976)) (node (lf 1368103) (lf 5436448843) (lf 139104933028021) (lf 15369420854))) (node (node (lf 11476885643) (lf 3288719377) (lf 103366625961301253300994070) (lf 3522871)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 778331) (lf 3309929)) (node (lf 2214813719) (lf 127008023060679) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 127005338427527) (lf 12322848423588720623630) (lf 2072701) (lf 14362001475))) (node (node (lf 5301723147) (lf 3959857203) (lf 66526426882073) (lf 3227973)) (node (lf 819738705199775878) (lf 8389107765) (lf 15101198496) (lf 3506547)) (node (lf 270361) (lf 14027399367) (lf 139104127639757) (lf 136349911810076)) (node (lf 11879653513) (lf 5436465169) (lf 3227907) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 123159932829786) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 123709085573325) (lf 3416479)) (node (lf 113809185431691) (lf 11289668611578937106450) (lf 53332287234073) (lf 3211591)) (node (lf 1253401) (lf 139100906021045) (lf 128658163130530) (lf 3252619)) (node (lf 2214830105) (lf 15638012041) (lf 1135037413527748780) (lf 13825761358))) (node (node (node (lf 10134610055) (lf 136354877866086) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 6107586579) (lf 3522847)) (node (lf 1812111379) (lf 16443220149) (lf 120410617757850) (lf 3408215)) (node (lf 3959644179) (lf 21475229728) (lf 127558852821190) (lf 3473791)) (node (lf 160532187676712) (lf 129207314784459) (lf 2007157) (lf 15369355310))) (node (node (lf 2885804043) (lf 26941189349391) (lf 7852499029) (lf 3440943)) (node (lf 117108257235091) (lf 136901614297257) (lf 53332555702301) (lf 3490145)) (node (lf 981886983751221386) (lf 56630687899719) (lf 136904835670185) (lf 128652524994576)) (node (lf 56628540203047) (lf 14027432139) (lf 1693419988130267224) (lf 12482797626))) (node (node (lf 112709673787531) (lf 3288670225) (lf 14430126278) (lf 3277117)) (node (lf 5838659591) (lf 12685107355) (lf 53332555800657) (lf 3285391)) (node (lf 6375563279) (lf 127008023044231) (lf 1062978719843958954) (lf 10940022812)) (node (lf 8486322024707295297670) (lf 114363102478534) (lf 1711436585126035516) (lf 16912449603)))) (node (node (node (node (lf 1335435) (lf 136354072559706) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 123709085573265) (lf 3547567)) (node (lf 113811198697611) (lf 1482805) (lf 103972048106303450790821912) (lf 3195211)) (node (lf 101715631349911) (lf 139100905971869) (lf 2007269) (lf 3473785)) (node (lf 6509830161) (lf 58829174317131) (lf 7047094321) (lf 1876131))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 120410819158163) (lf 3260709)) (node (lf 3422773267) (lf 170427993702438) (lf 120410617757850) (lf 3211609)) (node (lf 6107389979) (lf 811075) (lf 127008761233574) (lf 85771570872336)) (node (lf 1417385) (lf 120410416439435) (lf 8389566549) (lf 138550143057966))) (node (node (lf 5033517067) (lf 1360113478899384334) (lf 134154714497172) (lf 3277107)) (node (lf 954862087250813074) (lf 833265998702641304) (lf 105181121531399715324264476) (lf 3309923)) (node (lf 103914386186381) (lf 56630687883271) (lf 59930565173323) (lf 10939990040)) (node (lf 10847144907794660253702) (lf 15906480269) (lf 136905641238713) (lf 123157785346106))) (node (node (lf 918828891648401546) (lf 97318524493969) (lf 53332287348821) (lf 3440961)) (node (lf 100615582834835) (lf 4094124085) (lf 12986944728738600452128) (lf 3457393)) (node (lf 1288081172622131214) (lf 1646665) (lf 1941613) (lf 10469531676)) (node (lf 3288670217) (lf 113813011087502) (lf 16980476092) (lf 15369617486)))) (node (node (node (node (lf 1006706695) (lf 128657893703776) (lf 1006706695) (lf 1006706695)) (lf 10994736874783114616842) (lf 941365585509941392) (lf 3211543)) (node (lf 79724190736521) (lf 7852236853) (lf 51133398212635) (lf 3457359)) (node (lf 828746454143238280) (lf 1532087) (lf 1612345848116297798) (lf 3375485)) (node (lf 123705863905425) (lf 58829174300683) (lf 202317119488048) (lf 16912769148))) (node (node (lf 92919001325703) (lf 11879686315) (lf 119860996235410) (lf 3211559)) (node (lf 10403111059) (lf 12416639143) (lf 53332555816989) (lf 3490139)) (node (lf 102814874558603) (lf 1745097) (lf 7047274537) (lf 102264245534736)) (node (lf 1876141) (lf 1053955576194228362) (lf 66528305913909) (lf 117659958689846))) (node (node (lf 10403045515) (lf 1450033) (lf 48934106488855) (lf 3424567)) (node (lf 1677910023) (lf 33539064487963) (lf 794719) (lf 3457383)) (node (lf 846764701413228684) (lf 118211393167559) (lf 1630362445917470794) (lf 10201096216)) (node (lf 127005875314855) (lf 44535523106831) (lf 136905574121656) (lf 136351925076026))) (node (node (lf 3154255887) (lf 32439284441139) (lf 53332287348761) (lf 3547567)) (node (lf 118209782161559) (lf 33539064504349) (lf 1843360) (lf 3391859)) (node (lf 270365) (lf 5973352521) (lf 8389501005) (lf 123155772080156)) (node (lf 11342766217) (lf 53331750412361) (lf 3162371) (lf 138552290541646)))) (node (node (node (node (lf 2617434119) (lf 15705350250) (lf 2617434119) (lf 2617434119)) (lf 129205167038635) (lf 6107603027) (lf 3408159)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 12765570287955624935450) (lf 3162451)) (node (lf 1946378251) (lf 4094042145) (lf 128108608643271) (lf 3359103)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 203417436569682) (lf 113261375242286))) (node (node (lf 900812294115631238) (lf 15906250925) (lf 6241820755) (lf 3244331)) (node (lf 14161436819) (lf 828762948696850582) (lf 68725718605853) (lf 3342685)) (node (lf 120409073868939) (lf 125358554317000) (lf 8121032745) (lf 119856431841296)) (node (lf 30239724216359) (lf 6241755211) (lf 1117027413064843444) (lf 126456051843126))) (node (node (lf 13624369291) (lf 401455) (lf 12617996333166656897046) (lf 3359035)) (node (lf 3691175955) (lf 1414163272303001626) (lf 6376054863) (lf 3359083)) (node (lf 2214813711) (lf 118210990497927) (lf 130307900334283) (lf 123155503644696)) (node (lf 127005875298439) (lf 12322848423588720590862) (lf 68727329366109) (lf 14630469699))) (node (node (lf 3154239495) (lf 32439284424723) (lf 66526963769429) (lf 3260741)) (node (lf 963853893275631750) (lf 8389107757) (lf 1859683) (lf 3539315)) (node (lf 6509830169) (lf 15638012103) (lf 139104127639725) (lf 138548935098396)) (node (lf 15637815465) (lf 6510223437) (lf 3260675) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c6135825f0e65 0x20ce1fd84d507b5 0x20d61f7837d07d5 0x165a41bc34108cd) (w 0x1c8436948399062 0x1876390861c9077 0x14cc40c483d8cd6 0x1c84335483f902a)) (q (w 0x210e41e83249083 0x614422c12f02d5 0x211e40787d709a2 0x2126046840907d5) (w 0x19ca33ac60f0ce9 0x212e31283270c1a 0x19bc385c70d0e15 0x213613583268cdf))) (q (q (w 0x1912427c12f0f9d 0x135c27848518e42 0x171a42ac18510a7 0x4bc3e948578a66) (w 0x187436148599016 0x1c7c2fa485b82de 0x1c84361485d8c22 0x2186390871e90bf)) (q (w 0x21962fa88638d86 0x1c8432f486789e2 0x21a630586d68cbf 0x2184384486b8a3a) (w 0x1912436c5f510c3 0xeb425246459082 0x21c60fc854a90df 0x1ba2439c02707d9)))) (q (q (q (w 0x21de38f88758e42 0x21e6204840d067d 0x1b9243dc60f0c4d 0xccc2bd867d0e0e) (w 0x21fe0e3824a90fb 0xc9a440c8510dd1 0x1ca42fa488384be 0x17d4307872a910b)) (q (w 0xbcc3ba46278c4e 0x3d423548878646 0x222e097816c9113 0x14cc41c488d830a) (w 0x135c26e88069073 0x2246107824c911f 0x224e0c281810e81 0xc8244ac66b064d))) (q (q (w 0xdf4235489785ea 0x1b4e43a86d29133 0x21d60bf80d902dd 0x93a44dc65f0cd5) (w 0x1c1c33e46478c8e 0x132c19986bd113b 0x76e0ed8528913f 0x1b1638c871b0d89)) (q (w 0x1b1a450c7890025 0x228e33986c78d92 0x1a62452c6f10d2d 0x192e32586998d92) (w 0x4a304c6090cad 0x1aca32bc1350272 0x22a636188a78e42 0x187c330c71b0cc1))))) (q (q (q (q (w 0x1f3c186881a9157 0x1e1432b87cc915b 0x1e2e3c580128caf 0x195c09d8133026e) (w 0x22be3cb80128caf 0x4a458c78d0025 0x181434147858f0a 0xf9a459c6330666)) (q (w 0x1c942fa48b586c2 0x22de1d084aa8e4b 0x93c45cc60b0c91 0x340a148bb8ce2) (w 0x101c19f4143828a 0x22f62708804828b 0x22fe27184e10fd1 0x194a3c7c78f0025))) (q (q (w 0x230633586538e42 0x143c2f448c38566 0x1c3435448c58a1a 0x1184463c6210d53) (w 0x232e39086a49193 0x4a310c6090c41 0x1bc439347838f06 0x93c2fa8649119b)) (q (w 0x1936307864c8c93 0x1f0a467c2810569 0x23463dd87b708ea 0x1c62469c8cb0d85) (w 0x183431248d58e36 0x189642086a48c1b 0x1a963fe87890375 0x6ea3c4c6790665)))) (q (q (q (w 0x18ca3cbc8230f2e 0x168a302c1a70c0a 0x12a2303c6070dee 0x10c423446338176) (w 0x236614082de91af 0x1a5246dc8bb0649 0x237636186958e42 0x1a9c46fc71b0d69)) (q (w 0x23861ab83ec8d4f 0x1e82311c8a50c45 0x13843fe48e389c2 0x239e271879e91cb) (w 0x23a627084dd0ff1 0x1dfa475c3af0949 0x1c7a476c2f505e6 0x21062fa83251082))) (q (q (w 0xc043d748ef8602 0x137440748f18ed2 0x23d6299851a91e7 0x200a47bc4e30fe9) (w 0x212c0b748f989c2 0x23f63c0801291f7 0x1fea3c3c7870025 0x205247fc4e109ae)) (q (w 0x140440b490189ae 0x204a482c4d71207 0x135c3c6490789ae 0x242621684688f1b) (w 0xa320f1c19f03c5 0x1b24394490b853e 0x2436313816e8e53 0x243e285850f0ba5)))))) (q (q (q (q (q (w 0x141a488c60b0ddd 0x1eb2489c05f0ad2 0x201a48ac7a108ea 0x245e3bb881b097e) (w 0x246611c82410ad1 0x246e28683cb0b0d 0x247619b833b0831 0xfb236fc7210dbd)) (q (w 0x83c170491f86ca 0x974193492185f2 0x97445d83269247 0x1be638686f89177) (w 0xf1c1dc46638cc6 0x1bd639086f4924b 0xb42390c36307d9 0x1792168c1af036a))) (q (q (w 0x71c40549278b52 0x71c45d49298f72 0x24ae37a86e89177 0x24b637b871b0ca9) (w 0x1732497c2030711 0xfc41f649318e12 0x24d638985f69267 0x24de0d380050c52)) (q (w 0x172a104c2090422 0x1c6c37b42118b56 0x24e649682b08def 0x1914192493b8b42) (w 0x17dc0024645849a 0xdf41b645f78bf2 0x1bae46a86ea8bf3 0x168a49ec02f07d9)))) (q (q (q (w 0x17e41f5493f8b52 0xa0415845f987de 0x250e17683229283 0x1eb24a2c89b05c1) (w 0xb8a4a3c7d7041e 0x183c33249498502 0x19960e3851c8c1f 0x14160d285090a09)) (q (w 0x15b24a5c60b0cb1 0xaba4a6c05d00be 0xeb41f7494f8a2a 0x254e49685a292a3) (w 0x255602c805b0ad9 0x1fb2305c60b0ce1 0xeb44abc4d709c6 0x169c2f44959911e))) (q (q (w 0x182e30586ee92b7 0xbb42f646ef864e 0x1d7a4afc5a712bb 0x135c3dd496189ae) (w 0x259614085a492c7 0xac23c6c78d0025 0x256a4b3c3231182 0x1e924b4c59f0ade)) (q (w 0x169c2f6496b89ae 0x4f609e84a892db 0x1b8a4b7c4d7102d 0xa9c2f446e38de2) (w 0x252c36b49718bde 0x1b8638d86e09297 0x17ba4b9c4490869 0x183c16e49758ade))))) (q (q (q (q (w 0x2206440824c85bb 0x1a3234fc7130d3d 0xe6c33c868d8e26 0xeb425749778666) (w 0x25ee2dd85ec92f3 0x11aa4bec35708d5 0x16524bfc4f307c6 0x1c3436a49818ae2)) (q (w 0x1c361b083ee8dab 0x11a24c1c05707d5 0x6d41394985816e 0x26261b1846c930f) (w 0x11ac1e3837d067d 0xa942e0498b89e6 0x119a4c6c5d10bb2 0x25a42ab498f87c6))) (q (q (w 0x14c42d385d092d3 0x175410185489323 0xecc25749938ba2 0x5162058144932b) (w 0x158c2b6823b1235 0x266645c824c932f 0x179a3a7c74f0025 0x19e2308c6110e2e)) (q (w 0x19e61998005126a 0x9de13b827f126d 0x10da0d4c1a90025 0x143c4c6427f817a) (w 0x22cc0d349358ba2 0x266e17685ee9167 0x137e3cf84df0f41 0xfba4cec40309e1)))) (q (q (q (w 0xe9c255499f80be 0x174410185d49343 0xac446083269347 0x1e6403b87349183) (w 0x269e2f687ae934b 0x26a627080db02d5 0x187a4d5c5250a09 0x21842e549ad8e36)) (q (w 0x26be2d488618bea 0x1c8a4d8c86509d9 0x17d424d89b391be 0x26de26884b5136b) (w 0x26e61c683950cf1 0x26ee1c1837d0a59 0x17a2455c8ab05c1 0x17c1db49bd8482))) (q (q (w 0xc8a4dfc4a9094a 0x65420b49c18602 0xcec19b84f309ee 0x157416d85a49387) (w 0x184630886b285b7 0x15c42ab46b38936 0x118446984f0938b 0x1ad64d686b4938f)) (q (w 0x1014199889d0d39 0xe4c091849e880b 0x2276090816a8d3b 0x26b619f842b0769) (w 0x1bf24c1c05f1305 0x272635b859f0d92 0xe7430186690d25 0x15f42b149cb800a))))))) (q (q (q (q (q (q (w 0x164a4e7c3a3139b 0x18c40d3853704d2 0xbfc19986810d82 0x17842f38445052e) (w 0x16424e8c6e90e2e 0xac24e9c5350802 0x5ba4eac16b0c42 0x16424ebc45f118e)) (q (w 0x23240b549d987f6 0x276e1fb84f09193 0x1da24eec1f303c5 0x5fc3a849df82f2) (w 0x17d439486aa93c3 0x17d24f1c4610e53 0xc343b449e58e46 0x12d425b87af13cf))) (q (q (w 0x269e25a89a713d3 0x1c8a4f5c4b51361 0x17d438cc7190e36 0xcca4f6c5e10e47) (w 0x277c0b546838d06 0x178a4f7c11b0276 0x233436b49f18e2e 0x1b5e29985170bea)) (q (w 0x13aa466c3f109dd 0x145a38fc71f10be 0x1aaa369c5910da6 0x1c642f346ab8d92) (w 0x3a44f147198bea 0x278e307872a90bf 0x19724f9c5f505c6 0xac4395865d8cee)))) (q (q (q (w 0xbc23449f58bea 0xb242eb49f788ce 0xfac01583e68baf 0x27ee01383ee93f3) (w 0xb7a4c4c98906c6 0x197415a49fd85f2 0x27dc1b5846693ff 0xf9c4fc836c9403)) (q (w 0x28161fd85949407 0x1d42436c86d10ad 0x3a40b54a078592 0x282e1e584f29413) (w 0x1d4243bc8770be9 0x14cc28b4a0d832e 0x14a40fa85d8941f 0x281c3cc4a118a8a))) (q (q (w 0x19f633e8332940f 0x1bae2c886eb0bc1 0x149c294803106d1 0xd942974a138a62) (w 0x149c438852e942b 0x285e01483ec90e3 0x278250cc8f10645 0x1e063c0801301e2)) (q (w 0x129250dc12f05c5 0x6543994a1d874e 0x2886097849e943f 0xfc41fe8a1f09f9) (w 0x1a063408332943f 0xc8a511c4dd0be9 0x8cc43e4a25830e 0x28a60bc84ec944f))))) (q (q (q (q (w 0x122423480f10ea1 0x1c7e38f85f49457 0x4bc09189e70f35 0x1ade36486b693cf) (w 0xac2364c9e30be9 0x1b5c3d449e381d2 0x21b643687a88daf 0x15942b180610769)) (q (w 0x1b2636482de945b 0x13ba517c5e90f5d 0x218e25a8a2310c6 0x26ce2fa89b30939) (w 0x119a511c3491065 0x1e40b64a3186c2 0x1a5c1a083de9467 0x1c9c06986f108d6))) (q (q (w 0x1a5e03c85f5121a 0x1bc61f8840f1071 0x782146c1a30519 0x67c0f341e1833e) (w 0x16fe28785be83cf 0x141a2e0c50f0b81 0x68c1454507834a 0x89e0d082268517)) (q (w 0x16120f2c19f03c9 0x142c2a445858a1a 0x152e285854a8a93 0x242a2c3c50d0b0d) (w 0xca41aa490b8346 0xe7e195839e86ab 0xe6a1cec32b0739 0xcb4214439b8656)))) (q (q (q (w 0xd4e19483528853 0x21d21a8c32906a1 0x3c4484487589ae 0x211626e88449213) (w 0x272a446c4d71119 0x69448949cb8656 0x134e26989c69227 0x27aa4dcc32b1371)) (q (w 0x135c43149c789a2 0x27ae26b89ee90c7 0x12300c6010009 0x17ec00246038c06) (w 0x17f62fe80048bf7 0x69a002c5ff0009 0x18ac0d345ff8c52 0x18ae31681a68c53))) (q (q (w 0x69a316c62f034d 0x194414c41a78c62 0x18be33d83328533 0x17d2199c67f0665) (w 0x1c9c2fa46318e56 0xa6638d82988beb 0x1b3230cc6770c31 0x1c4c34246518e26)) (q (w 0x18d638986348cef 0x18f231dc7130c75 0x1c54347463d8e2a 0x17ee38a85fa8cf7) (w 0x18ba314c7150c51 0x1c1c2fe462f8e2a 0x18ae383862a8bfb 0x1233ec7070cf9)))))) (q (q (q (q (q (w 0x1b9c31640058dce 0xcce37383328c5b 0x1a8233fc6c10d11 0x1b0430046858d82) (w 0x1a0636086808c03 0x180a321c6690c85 0x67c00946038cd2 0x6b60d68012833f)) (q (w 0x4a0d2c1a50025 0x68c00941a18342 0x6ae0d580128347 0x4a334c7910025) (w 0x1e5400946898ece 0x1a863c980128d1f 0x6ea009c7310025 0x3c0dd400b8016))) (q (q (w 0x4600881ba801f 0x141a0ddc32f0a05 0x138450445038a12 0x1b0602e89128a0f) (w 0x1e62366c4e110bd 0xd041f346e7857e 0x118c0b183e08e0f 0x237c35488a50942)) (q (w 0x1c4e4f287250bea 0x78a38ac12513f9 0xbcc191471b804a 0x1cae42e866a8e4f) (w 0x1652398c8770b29 0xe8450147678c16 0x1e4e32e82b08f23 0xf9c3cac05b0771)))) (q (q (q (w 0x1b8c2fa485f87da 0x1612489c7ab138a 0x238a4f7c5ed0482 0x20c42ca49fd9462) (w 0x28d61f8840f1413 0x28de07380e10c05 0xbfc3024a3982de 0x20c4478832485ff)) (q (w 0xd2c1a186789477 0xbd43058324947b 0x12fc308869c947f 0x18462ee876911e2) (w 0x13e2509c4ff1425 0x1d9c1924a41832a 0x290e39583268ecf 0x23f2522c6030d45))) (q (q (w 0x291e00780110016 0x1c62524c8311485 0x1cc238cc7ab0ae2 0x20c442047318ae2) (w 0xbd409d879a9497 0x29364e083230ed2 0x46c527c41b0951 0x294e1e384a494a3)) (q (w 0x5aa52ac6271351 0x286252bc8850c1a 0x19d41914a198cea 0x1274353845e94b3) (w 0x1a9e210847d01b6 0x127252dc72b0645 0x237c2f287150b36 0x21744f287170cc2))))) (q (q (q (q (w 0x1baa38ac12505f2 0x189419346eb8ade 0x1d4423e80db08be 0x5cc0ca81931062) (w 0x1d4409186a68c4b 0x19d419346a7832e 0x127441886b914bb 0x1da40b986a70246)) (q (w 0x2952353c4210c4a 0x105c0cb87510246 0x212c2834a5f82e6 0x5cc18b88310f32) (w 0x39c03989ca94c3 0x128444e816d01c2 0xc94335861d114e 0x29843cd883105e6))) (q (q (w 0xf4420787330246 0x1da435384bd14be 0x13cc27b81730c4a 0x12f63d684210a9a) (w 0x17b2353c56f0ac5 0x11a417688f10892 0x295c33580d30646 0x270c3b4812310ba)) (q (w 0x13dc0b987a7067e 0x275614089d494c3 0x5cc530840f1491 0x12f43d084f309ee) (w 0x15b411d8586897b 0xd844384a638ac6 0x1c7433a89c094cb 0x16a425f83010bca)))) (q (q (q (w 0x266c3d7471d82e6 0x28d438e8a4b0ade 0x18943b48a5f081e 0x217437481730842) (w 0x1c76069846a8c4b 0x103c41c8a650f51 0xfc431287a114c2 0x1ba428187a709e6)) (q (w 0x12f43d684f710ba 0xf7402284a0897b 0x292e2d3859e8c4b 0x1a0436e4a5f89fe) (w 0x167c50985c68dbb 0xc8c4af85ca9427 0x1ab446586750e12 0xc5c06c879894c3))) (q (q (w 0x29a602d88fc94cf 0x11f43a881971491 0x2dc47e4a6b82e6 0x17c536c46913ee) (w 0x29be21584a50952 0x2862538c7a7067e 0x106c22f86ad14c2 0x36c52a811b0952)) (q (w 0x105c4e181970ea2 0x29ac0b987a7067e 0x13dc2798a710f42 0x103c0b98a489433) (w 0x5b403883ee9493 0x295622d811b0682 0x13dc2798a491431 0x260c4fc88fc9433)))))))) (q (q (q (q (q (q (q (w 0x28643d64a618946 0x28ca25ec4bd0f46 0xc5c3cc46278c4e 0x5ec4d44a198f36) (w 0x29c626e87a294d7 0x1ea226fca6f09bd 0x19c448886f113fa 0x137c2078733109a)) (q (w 0x13cc27b817314e2 0x137c21588e289bf 0x1e9c19f84bd14e2 0x15dc45944bd8f5a) (w 0x23542f144df8af2 0x21de43b85908de3 0x1e6a4fec5710b21 0x12fc38a8a5714ce))) (q (q (w 0x65c3b487510246 0x13dc0b984171386 0x1e8c3d3833f09e6 0x15fc1508a468e2b) (w 0x268c2ea85e90bda 0x1eba533c7a70b76 0xcfc25e8a670e2a 0x15c430847158f4e)) (q (w 0x1e9c19f879f1386 0x27be4f785e88c23 0x18443d78a738b76 0x1eac3d3833f097a) (w 0xc9a308c7a30e2a 0x1a2c1a947159062 0x29242794a758c06 0x12a2308c61109ee)))) (q (q (q (w 0x19ac1914a498236 0x1da442e830114ef 0xcfc27b81731386 0x46c2554a798f4e) (w 0x29e653c87ae94f7 0x1e9c19f84bd14ce 0xbb42f68a7894fb 0x112442e866b0646)) (q (w 0x13dc0b98a7d137e 0x29e63d3833f0c22 0x29ac503c507140d 0x46c526866b0c3a) (w 0x112425587af0baa 0x5cc43783ad14ce 0x103c3998a6f0f42 0x16ec2f44a4d89e6))) (q (q (w 0x15bc2b887af14d7 0x1eac42e86e9146a 0x13cc27b8a79149a 0x12f43d3833f0c22) (w 0x18461c584a4897b 0x118c1ed8a358836 0x1c9444286a90d32 0x298e1d68a62949b)) (q (w 0x165a53cc41b08d1 0x238a53ec3270c16 0x29c43d3833f14de 0x16a451744bd897a) (w 0x5cc38a4a2f8b4e 0xa9e15385be94ff 0x126a53fc19514fd 0x1c2c50949c99392))))) (q (q (q (q (w 0x284e43687250df2 0xa9e2f482a70bdd 0x17ba523c7a7148d 0x28bc50949e993d2) (w 0x2a0605486029427 0xe4c2ad84a10096 0x26e431286029507 0x2a0c0dd85a50156)) (q (w 0x1a0c3678a130ade 0xd2c25984b10d02 0x117c27583490686 0x1b8434c86c708b6) (w 0x221435486f911be 0x1e741fd872513ca 0x18963d084210f3e 0x13aa4dac3931369))) (q (q (w 0x1b1c22d849b07a6 0x279444286a911be 0x18943d24a138e4a 0x741aa46258f5a) (w 0xfec1ee88331507 0xbb411582e0950b 0x269c2f681a70f36 0x167a4d3c5a70b5a)) (q (w 0x125c0dd89a70926 0x1a1c3678a850726 0x14fc29e862f0d02 0x1e742c885950a66) (w 0x183c1fd84b10966 0x1a6439286f90c62 0x269e42e86e9110a 0x269c2b78a2f10c1)))) (q (q (q (w 0x19e2543c4510f5a 0x2a1c3d24a898102 0x1c7a312c6250f3e 0x1e943128a8787f6) (w 0x284a312c7af0f3e 0x18943d14a138842 0x2a2e4a185ee8c4b 0x19d4545856f134d)) (q (w 0x11d427487ad0c62 0x180c34549a78f5a 0x109c0258a8d803a 0x127c41983dd150a) (w 0x237c1c989b50ab6 0x221434c89e50dc2 0x1145464a8f87f6 0x20cc1ee8a85084e))) (q (q (w 0x2a361fd849b093e 0x2041ef802102e1 0x167c21384991372 0xe3434086cf0376) (w 0x17142998a8f151a 0x11d4242879d0b22 0x1be4318887b08fe 0x1a644f288df0e4a)) (q (w 0xfec42e86e9110a 0x2a3e0c284ee8933 0x2a4644286c707f6 0x1e8c3cf89a70f3e) (w 0xf740af84ee9527 0x237c34c86c7093e 0x2a561c989e5110a 0x2a5e44286c7151d)))))) (q (q (q (q (q (w 0x2a1441985130b21 0x1b8434c86e90aae 0x2a664f2888510ba 0x1ebc3d28a930c49) (w 0x2a4e16d84a08c4b 0xf741ed86871505 0x2a6e24284e70c5e 0x27b254ec18d0645)) (q (w 0x172254fc56f0b52 0x14cc0dd4aa18a7e 0x69c14885a10b92 0x15dc34086cf1542) (w 0x11fc2f085e50af2 0x1be438588d5090a 0x16a439289e5150e 0x2a8e2b885e09543))) (q (q (w 0x235425a85a91542 0x124c54d4aa193ca 0x16b42cf88610842 0x1a0436781a70376) (w 0x14cc29f853d04c6 0x1a641fd85910b2a 0x244439286f9110a 0x2a9625884b30bea)) (q (w 0x124427283d10c49 0x13963ce87ad1542 0x167c312c41b08cd 0x17143d481bb06ba) (w 0x15ec11985970a66 0x19f434086e50d9e 0x1892119c36f0f3a 0xe34419849b0682)))) (q (q (q (w 0x245423f83fb0466 0x1adc34c8a950f5a 0x1e7455087250df2 0x12641fd888509ca) (w 0x1eb42fa8911150e 0x2a844d387ae8467 0x126611987ad0f3a 0xcdc153856f1549)) (q (w 0x2a843d7823309ca 0x69a2bdc79d0f5a 0x165c2d686e583d6 0x14cc28088570a32) (w 0xfec54c8a850aea 0x2444392870b0daa 0x11454049a78bea 0x269c210845f0942))) (q (q (w 0xe4c41983dd003a 0x1a0c34384990af6 0x12cc258862f0d02 0x1adc272836f0466) (w 0xfec44286990d56 0x10da119c7ad0f3a 0x126623584670176 0x782272c33706ba)) (q (w 0x149a2bdc02d01ee 0x2a0c1ed49a786ba 0xd9c4444a8187ba 0x118400c83e09507) (w 0x124c4194a858696 0x3dc2354a9588b6 0x2a861ae852c9533 0x2a961e183bf07b5))))) (q (q (q (q (w 0xf6c02480190c05 0x11842128aa787be 0x1afc33e834308b6 0x1e740c584cd0d7a) (w 0x2aae1878a469553 0x169c51785ed0afe 0xac43cc852d03ae 0xd040b0845f0b36)) (q (w 0xefc552876907ba 0x17342988aa9098e 0x1aa4318865d10c2 0x13c434c87250e16) (w 0x1ebc1fd88850d8e 0x1eb43d08915135e 0x166422f4aad8466 0xefc1ee855702c2))) (q (q (w 0x1aa44308aa9078a 0x1a644f286e10e4a 0xfec44286c709e2 0x19f435e84cc9553) (w 0x2ab455487aa8d7b 0x1e8448a89af0f52 0x116a554c2330f5a 0xd2442b86d70b32)) (q (w 0x1e843d68aa90a22 0x1c9438586a9122a 0x167c27f85268b33 0x21b42e383410a62) (w 0x166421f844708b6 0x1c9435486f90e16 0x16663d687a1122a 0x16842cf80b30851)))) (q (q (q (w 0x12a41d98a6c90af 0x4e447e4aa9894a 0x2ab625284ab0862 0xf7c1ed8049073d) (w 0x2ac64d787ac955f 0x69c299867f1501 0x62c35e83bf04c6 0x16442ca853f0a7a)) (q (w 0x21842d68a2f0ade 0x17d448886990f3a 0x221436383fb09e2 0x166422887ad0422) (w 0x8cc55887250e16 0x1e0407a89e08423 0x23f41ae88888f03 0x1e9c1d383b3067e))) (q (q (w 0xe2c5418aac93c3 0x11443ce87a91536 0x2a0e244875108fe 0x2224558c43111f9) (w 0x2ab2559c3b31552 0xd042358ab301ea 0x2a0c28087ab155e 0x1e7433e869109ce)) (q (w 0x12243a8848508fe 0x13243b484c50f46 0x221437c869910ae 0x16a43c4869f0e4a) (w 0x1214228879d098a 0x41aa4a8388fe 0x1a1c348839f155e 0x1214317867d1536))))))) (q (q (q (q (q (q (w 0x2ab21cfc4e708fe 0x2a943b483411112 0x10c44f0839f098e 0x11443ce854d1552) (w 0x1ea453784890ea2 0x34c0b5439f8f46 0x16942aa89f293c3 0x1e6c52b8aa7050a)) (q (w 0xd041b388fd027e 0x10c408d89e108d6 0xe2c25284ab0836 0x11443ce86831536) (w 0x139c274847f090a 0x1c9437c863110f6 0x15563d488850d32 0x18f40d3827d0429))) (q (q (w 0x19fc023822b0b46 0x106c2e2853f0d0e 0x16541ee8a810ab6 0xf141df89bf0b22) (w 0xe7c3d585550776 0x139c242845107a2 0x279437087250df2 0x17d448888850d32)) (q (w 0x1e8c2cc87ad0422 0xf14513439f8466 0x14cc2aac5910b2e 0x1eb43ce854d0c7b) (w 0x289e1a0846a8cff 0x2a6e1e283bf0aad 0x16442cb85750dc9 0x215c2d685c50a32)))) (q (q (q (w 0x2a6c34087890d3e 0xe7c33f87ab0a02 0x1b5437c86e11222 0x2a0c39289e50bea) (w 0x8cc2cc84510f3a 0x844273847f090a 0x2cc52242118f5a 0x72c2cf85a110ae)) (q (w 0x145c28e80430b8a 0x3dc1a088fd0f32 0x28ac234846713ee 0x1d4423f84750f3a) (w 0x14c44d340b38912 0x15bc2be8591067e 0x184441942338ac6 0x2a421cfc4670682))) (q (q (w 0xecc25542118422 0x14a2308c13f0b33 0x17ba33fc52f06fe 0x132451446e585ce) (w 0x19e2514c13b0ed2 0xd9c2354a4580fa 0x2aa61af833e9507 0x2ad607a80f111f9)) (q (w 0x2ade25580bd0869 0x2ae619d83a7143a 0x26e255dc2f51081 0xd2422d4abd81ce) (w 0x126c0948abc957f 0x289255ec49d08c6 0x28ea478c76911e2 0x62639987690312))))) (q (q (q (q (w 0x6260c488f11419 0x16cc26f82690641 0x16ce2f385e50b6a 0x16420c4ca7f0311) (w 0x13da2dac3f50aee 0x1e9431886750312 0xdf424c41898422 0x34c53c48f1866e)) (q (w 0x28961c584aa941b 0x28ee1e5833b054d 0x62453cca0b054d 0x12f419d82110f4a) (w 0x282253fc2110f4a 0xfc420985f51222 0x624153856f09e6 0x29fc19b82110f4a))) (q (q (w 0x2f41db84aa8313 0x8464df8435001a 0x29fe1fe826b0b2d 0x21844afc95f0645) (w 0x2b06506849c90c3 0x85a561c5431319 0x13ba562c62b0c7e 0x1a343c4486590ca)) (q (w 0x11cc1a483bf155e 0x288e22183fb1446 0x1502563c2850b45 0x130426286dd8dba) (w 0x13bc27881f106f6 0x244436385910b2a 0x179a564c5f5110a 0x132417c84ef0d8a)))) (q (q (q (w 0x2b2e01881e08d8b 0x12ac20d838b12d1 0x2b2c29349698952 0xdec4594acb8a52) (w 0x2b365088aca9167 0x13ba567c35d08d5 0xadc5654ad187f6 0xade2948a110bb2)) (q (w 0x16940ef82830f31 0x6ec052842511fa 0xd0c3c486510bee 0x10ec537852f0f42) (w 0xcfc1a0801d00fa 0xe9c1d9883307ba 0x16d42b785630716 0xadc29885430b22))) (q (q (w 0x14442a6879d0f4e 0xa143cd4ad387f6 0x109407085a513d6 0x1f421d87890bee) (w 0xf7419f8343003a 0xe2c1d387a11066 0x1e9c25284a908ce 0x2a3a4f5c3fb0f3a)) (q (w 0x27ac20d859f0bbe 0x150c28f85910b6a 0x1c9437c81890a62 0x18342fa8911114a) (w 0x13fc1fd88850d8e 0x27ac2628a8695ab 0xe2c419834108a6 0x11243d0859f094a)))))) (q (q (q (q (q (w 0x174419b8a6f0b4e 0x2b4c27f8ad5131a 0x1be43d781890f4e 0x17d448888a50e4a) (w 0x27ae3d288850c1a 0x2b4e21280e108c5 0x10741fb83f31489 0x2b4c22d83db07c2)) (q (w 0x13ba522c349150a 0xf7c0b084f11446 0x22942a68349149a 0xfec44286c70bea) (w 0x168c14185f69447 0x12042ef87990f12 0x23f427884ef01f6 0x1d4420d84310f02))) (q (q (w 0x1f4559846708d6 0xf741a0834d068a 0x158c1c583b31066 0x14c42c885b50ade) (w 0x1e743d38a6f131a 0x288c3d083fb0f5e 0x1b1c4f587a90a0a 0x221437c88a51222)) (q (w 0x6243ce87250bea 0x89a4f5c7a30f4a 0x15b42c08a4d80ba 0x150c2934a858ac6) (w 0x269e2a189a695ab 0x119a56bc0fb1505 0xcfc47e835d0862 0x2b663d383a70766)))) (q (q (q (w 0xf84237807d1511 0xfdc1a48ad3148a 0xba45264a4587e6 0x2a2609082e0949b) (w 0x174256dca910f49 0x114c2a182b714be 0xe2c1d383db067e 0x2ade55b84a494bf)) (q (w 0x1e8455b8a5f10a9 0xb42964a5f8f4e 0xcfc54183670a86 0x2b663d383a715b2) (w 0x268c48c82a1148d 0x167c2d385ed0baa 0x106c56c823309fe 0x299c3d38a5f073e))) (q (q (w 0x24642f7423387f6 0xb3452349198afe 0x14c42e885d90b7a 0x11dc23987510aaa) (w 0x1e7427784f10886 0x1b1c1194a5f8bba 0x221437c88a51222 0x8ce0c487250bea)) (q (w 0x174256cc57d067d 0x155429885131496 0x1e0427884ef0902 0x119c23587510836) (w 0xf6c1a083451566 0x15343ce838b0766 0x29342b64ab387f6 0x2acc526c4ab1232))))) (q (q (q (q (w 0x17743ce8a230f42 0x244445287250df2 0x1e8c44286c70bea 0x8cc3d485050312) (w 0x8ce4f587a30f4a 0x170c3ce81851591 0x2ac423349eb8a22 0x2ac617a83229447)) (q (w 0xdec36ec1f10db9 0x27aa559c5910b2a 0x2b260c487af07f6 0x2b7621881350951) (w 0x2b7e55683a911fa 0x2b263d785711591 0x1eaa570c2f50649 0x11244df4ac99592))) (q (q (w 0x16c413e85a095c7 0x2b963218605042a 0x1a0c26085af0bc1 0x1654115853715ca) (w 0xe3c4e985590b22 0x244c1fd8571072e 0x1c5c37485010f3a 0x1b8439286f910ba)) (q (w 0x2b243d487ab13ca 0x2b2611987a50f5e 0x1aac34c8a4507b5 0x26a45034a458692) (w 0x29141c584ad0236 0x17442d3859f0836 0xd2428b85310bb2 0x145a256c60d0f3a)))) (q (q (q (w 0x106c1a0859f1322 0x295c069846908d6 0x12b43d089690236 0x1be436a88850312) (w 0x14044f286e10e4a 0x2272256c7a9030a 0xc2c419879b08ae 0x16f455b8a470716)) (q (w 0x17a42f786bd0b76 0x15142c8856f0ae6 0x1e8c2ee879d0a62 0x1e84239844307f6) (w 0x8442c18a8a940f 0xa9416685bb148e 0xf4450385d90ba2 0x1d440c487a30f56))) (q (q (w 0x19ac3d287a108ee 0x221434c860d0dd2 0x2b241fd84f109de 0x1e94119885d0d86) (w 0x1da4544879a854b 0x291c2a883110616 0x169c2de82ed0b3e 0x16442b785e90bde)) (q (w 0x7822a8c5310a8a 0x14ac01681f50576 0x154415b4a0788d6 0x1ba4152839f0836) (w 0x1be4442869910ba 0xfec4f286610e4a 0x8cc3d585031592 0x6140c487a50f46))))))))) (q (q (q (q (q (q (q (q (w 0x1eac3d284ad0f4a 0x8ce3d18ac90466 0x129425483a914d9 0x16f416185d2854b) (w 0x7343008638873f 0x15461d389cc895b 0x174e2bf830b0bdd 0xc1e2de83070bd9)) (q (w 0x1b92522c5310b21 0x2632544c9a10afa 0x1cca564c3370706 0x2b9655c84110d2e) (w 0xc04477858d0bcd 0x23be0b9885d0e2e 0x18ee2ff863b0429 0x2b92522c5711489))) (q (q (w 0x13cc1f884f702e6 0xf72572c2330f46 0xe2c442869900f2 0x1ccc19b83f1156e) (w 0x13cc57284bd0826 0x1ccc34b82330f46 0x5cc57284bd0826 0x8cc27983f109ee)) (q (w 0x1ccc34b8ab695cb 0x5cc19d8411078e 0x1e8c27983f109ee 0x1be42cf46978466) (w 0x1ea42808ae78e4a 0x17442ec85a7140e 0xe0c1be841b0422 0x1a5c25e89bf066e)))) (q (q (q (w 0x13cc57287ab0a06 0x1e8c119818907a2 0x8ce03c88fa8423 0x2a4234bc5310a4d) (w 0x8443d287af096a 0x2b06560816a940f 0xd2c1fd8aa708c5 0x6ec2d280af1372)) (q (w 0x1b3c34184210a22 0xe363ce838d0d02 0x2b962bf83110bdd 0x1b3c2e881bb1495) (w 0xd0c2aa86810a62 0x2b9452f84e9152a 0x12cc25884b70ed2 0x14442ee854d0f3a))) (q (q (w 0xe32274c3fb0842 0x127424d847308de 0x1adc37c84e91426 0x1b0c37486990d56) (w 0x108442e88850e4a 0x1e942a682110312 0x13fc508438d940e 0x169c2de859f148e)) (q (w 0x17b44d18aaa89d3 0x19ac2be8a8a8aab 0x6341ae885d067e 0xb340fa87510a5a) (w 0x16f452385450bb2 0x299c3b48ae50aaa 0x1e8454b87a7096e 0xfec0c48211071a))))) (q (q (q (q (w 0x291a1c6c7a5140e 0x14c42ec839f058e 0x284e2b7857f0b22 0x1682545c2c70bb1) (w 0xc8c0d38291129e 0xb343a8818d04c6 0x1e6434085310bb2 0x284c4e985950b22)) (q (w 0x253e0f4879d0ade 0xc8a509c03b0231 0x253c2f782ed030a 0x169c2de8a4707f6) (w 0x12dc3b48ae50aaa 0x6243d284b30962 0x2174374866b140e 0x84439286f90c12))) (q (q (w 0x291a1c6c38d0f52 0xe3454845558b7a 0xcec25e438d8f4a 0x2ac553494f866e) (w 0x1b44340834308c6 0xe542564a918d9e 0x2ac0f5801f055a 0xd24231851b07b6)) (q (w 0x167c2d18a910376 0x287c2cb85910bbe 0x1e7425c84bf0ed2 0x1da2256c5b50842) (w 0x164427e8a1f11de 0x2174374856f0796 0xfe41e98abc897f 0xf7a1e9c4210936)))) (q (q (q (w 0x17dc1a184630032 0x9a413185ff09be 0x2bc1e985970b22 0x167c2d285af0b62) (w 0x1343ce856309fe 0x108424d838b093a 0x1adc56184bd097e 0x1c9436a86f9095a)) (q (w 0x1ba444286990d56 0x1e9c4c6853110ba 0xe340c487af129e 0x26e21e9c2110a9a) (w 0x17842c885af07f2 0x146c054801f0d4e 0x1ea4282834908c6 0x127424d838b07a6))) (q (q (w 0x1adc36a86f9095a 0x1ba438b86990d56 0x14c442e88850e4a 0x6242a687a7131a) (w 0x10843d7838d129e 0xf1c27943d38422 0x12fe51f8596895b 0x282c256851f0ac5)) (q (w 0x124424c837f097a 0x253c3d3898d0422 0xe340c483d30f42 0x15240d885c089fb) (w 0xdfc27e85af9326 0xf4c3d0898d0932 0x62410884910f4e 0x15921e9c38d129e)))))) (q (q (q (q (q (w 0x13a42cf823909fe 0x15f42f785e90b4e 0x13fc51644fd897a 0x169c274859f0afe) (w 0x13f419a85430ba2 0x12441e887250df2 0x10841e98189071a 0x3743cc44e98422)) (q (w 0xb2c16180dd8ea2 0x291a27ec5bd0baa 0x15f42bf84bd0a8e 0x9d415686e68d4f) (w 0x34c2d385cf0b46 0x13f435385e9037a 0x146e298851b0842 0x37616382cd01b9))) (q (q (w 0x15ac092838b0941 0x174c11c87690f36 0x291c2bf85ef15ca 0x108427e85d901ba) (w 0x1b5437c84630a36 0x221439286ab0d6e 0x13a43d485050692 0x6241c682110842)) (q (w 0x5cc4a140dd87a6 0x12f42be84f70bde 0x13a447884f289d3 0x844248885d0cd6) (w 0xe341e980dd0f42 0x17442d38aa281bb 0xc3c1888a46871b 0x12dc3b485ef07a7)))) (q (q (q (w 0x10841b98a8c89d3 0x15bc27489b5150e 0x15141fd88330b22 0xe4c0c4879d0a22) (w 0x1ba42988a070f4a 0x221435b869910ba 0x13f610880dd0f56 0x2a4c10984270c05)) (q (w 0x12c44f486830f36 0x15bc2ae879d0966 0x18944da451b8aae 0xd341a287a10a36) (w 0x140428b83410692 0x1be437084fd0f52 0x1c944f286b70daa 0x3743d58393110a))) (q (q (w 0x14c450387a50422 0x16441ba86dc89fb 0x15bc1fd88330b2a 0x173e28885c30f3a) (w 0xd0427481f50a55 0x12cc2ec85cf1066 0x2a743a844e98962 0xb5414087990592)) (q (w 0x17442ec85a70b42 0x15742b789e90f36 0x13a43d485010aae 0x1ba434c86f90dc2) (w 0x221439289e50cd6 0x1eac1c9850310ba 0x281c3d2821101ba 0x13a656d84fd0312))))) (q (q (q (q (w 0xd041a484990f41 0x14ae1f884f289fb 0x165c27984111061 0x1ba427484bd0a56) (w 0x624298854310ba 0x62406e8503056e 0x145c2c485568313 0x1a6436a86e107b6)) (q (w 0x13f4442872513ca 0x253c0c487a90a02 0x3743d5839309d2 0x17b206ec2110922) (w 0x62625b876907a6 0x84625b8ae50ed1 0x2afa25ec18d09d9 0x63427844e98842))) (q (q (w 0x13a639484e889fb 0x277a2e7c56f0bd5 0x3640b545d387a6 0x1b761e484a48d4f) (w 0xb243a8847709f9 0x1b9e1fd89fc89fb 0x13bc2c885d30b9d 0x1c1a2e7c6c30dd2)) (q (w 0xcec55b47078716 0xf9c28f88ef94c6 0x5b24a1c3ad1406 0x106c25789df8236) (w 0x1b0c43d88cb08b6 0x61403884ed0d96 0x1e7c1f383eb0682 0xd8429349e981ba)))) (q (q (q (w 0x25de0278976940f 0x116c24d83f10e0d 0x1b0c35586b709d6 0x3743cf885d110a) (w 0x1c40b647078842 0x28fe1d08ab6943f 0x272c345833106a5 0x8402680a90c06)) (q (w 0x117c22d849b093a 0x13ac36188cb114e 0x2a1e11d82268663 0xd043d485010a2d) (w 0x2a461f388b5151b 0x106c5188a8d08cd 0x2a441c589b7151b 0x271e0c289c69527))) (q (q (w 0x1d44112890911f9 0x141419f88750ada 0x27e445a835700e2 0x8963d383e707d6) (w 0xeec2b1856f13a1 0x22d411287a90a0a 0x16744fa42258f3a 0xd0406989d18a2e)) (q (w 0x28c423384690f52 0x8941c589b70836 0x4bc3cd83170f32 0x6142778ac106ee) (w 0x3743cf8a930f56 0x217436189c70a62 0x1b5444286b70c1a 0x21cc23542258e4a))))))) (q (q (q (q (q (q (w 0x8943d7487386c6 0x16244e889b6844b 0xae4431838b0f32 0x15c43d58563030a) (w 0x28c428287a90bb2 0x119c1a080dd0f3e 0x2634224846901a6 0x15bc39286d50f4e)) (q (w 0x169c42e87170bc2 0x8963d782250ba2 0xcfc4dbc5bb1325 0xd5c28285630afa) (w 0xcfa4e3c3e7116a 0x106c233835714ce 0x271c1c583a30936 0x2a3424d49d18f4e))) (q (q (w 0x22ca546ca910716 0xc8c19389b10462 0xae43cc8279030a 0x106c20f83bb08d2) (w 0x167c2d0833f03da 0x14041a083570a3a 0x169c2dd87a90932 0x14c42e885d9140e)) (q (w 0x27443d58503151a 0x3743cf879d0f4e 0x217433582250922 0x1be436a88850d6e) (w 0xcdc4db42258e4a 0x26de04383ee9167 0x1e9411283f1152d 0xd845338498844b)))) (q (q (q (w 0xcfc1f189cc93a3 0x14ba478c8f10932 0x281c2a2846b0af6 0x21c47e457b86c2) (w 0x1a341ce49cd8116 0xef4547468d8f12 0x1343ce854d0d1a 0x6140388a388d1b)) (q (w 0x3743cf879d07d6 0x176427e8acc9473 0xd3c28b44fd948a 0x2bc2e885f70a62) (w 0x14042cf85a50b4e 0x169414985b8948b 0x153c5594a938b3e 0x29143d484fd1526))) (q (q (w 0xccc3808a3907e2 0x140c1c887890d06 0x3743ce868d0f56 0x1b0c23784730b86) (w 0x1b54306885d0dd2 0xe2c38387250df2 0x1adc24d849d009a 0x12f2199c421110a)) (q (w 0xccc3d0439188ee 0x13ba112c7a5044a 0x2734399818310b6 0xf9c1f783f100e2) (w 0x34c06e879f075a 0xe844668a908667 0x14c436186d5031a 0x21743928751067e))))) (q (q (q (q (w 0x140c2bd89a7140e 0x10ac23583330f56 0x1e8451883610862 0x12f606e879f0f4e) (w 0x21ba2a7ca67156d 0x17444c6857b8892 0xf9c1ac854f1286 0xfba346c3ad0f4e)) (q (w 0x298c2e889cd0a3e 0xcec224842f123a 0x1a342a7886f156e 0x114406e879f075a) (w 0x1e9411287a3097a 0x17641648acc8a9f 0x1c0613486048d1b 0x178434182310b62))) (q (q (w 0x1c642b883ff0b26 0x11dc3a8868d0a62 0x1c5c3ce847308de 0x217436186e909fa) (w 0xc7c2c944fd8f56 0x1a3429887190ae2 0x13f44d8818d0ea2 0x13f63d5885d0dd2)) (q (w 0x28fa2d8ca73067d 0x150c2d885e18676 0x1eba15bc503056e 0x153c28182b709fa) (w 0x1e7c3d384bd08a2 0x8943d187a501ba 0x10c417484ae897b 0xfac02c88fd044e)))) (q (q (q (w 0x293448d44af90e6 0x15b411d84af09fb 0x1eaa257c3ad0ac6 0x288a1c6c7af071a) (w 0x2a4428b83af0682 0xcfa2a7c8730a02 0x106c2338357054a 0xe342d385bb0b3e)) (q (w 0x1e9c2a785310ba2 0x180a152c7ab0a02 0x16943cc80430506 0x106c07b87810d16) (w 0x8c233846b06a2 0x145c28c834106e6 0x26c238cc7a10f3a 0xfc4152485b8f02))) (q (q (w 0x1c5c36a86f9151e 0x12bc42e87250d86 0x1e8c06e879f0f42 0x280c19b8ab6854b) (w 0x15b411d84fd075a 0x12be28283ad0ac6 0xd041f3838b1225 0x1ebc1c685310a2e)) (q (w 0x1c5c28080dd0f3e 0x1eac39286d510ba 0x13f6535833e871b 0x163417685d30649) (w 0x15bc33585cf0bd6 0x180c02581708b9f 0x107421284590d06 0x15cc2e785a70b3e)))))) (q (q (q (q (q (w 0x15742b784fd0a8e 0xe2c1d080710aae 0xd3c1a383e707da 0x1e9c29885170682) (w 0x140406e879f0f3a 0x1be436a88850c1a 0x21744f286e10e4a 0x70c0228936868f)) (q (w 0x295c159890d0396 0x8a413c80e9030a 0x16845238799084a 0x16f416482cd0b3e) (w 0xd1c2e885d90b4e 0x1e741c683910ea2 0x182442e86c30a02 0x12bc3d587250df2))) (q (q (w 0x1ea428282a508a2 0x8a606e879f0f46 0x1b0c11483f1151d 0x1e9411284bd10ba) (w 0x21cc53483ec844b 0x10c4114c361116a 0xeb447742a59462 0x116c0108352868f)) (q (w 0x2ec235438d88be 0x8a651883610452 0xe463d089150e0d 0x1e7c11287a50452) (w 0x34c0b744af81ba 0x15f415344bd80e2 0x28bc4e445cf867e 0x27341f7838b0abe)))) (q (q (q (w 0x21c448e842d09fe 0xd84272841b0932 0x1e8c3d687a71462 0x245421083308ba7) (w 0x12bc1f885d30f42 0x3743cf879d0a22 0x1e8c2a682250f4a 0x1ebc2168ad88663)) (q (w 0x12f454f88fd08d2 0x15b40c2835700b2 0x1e9c1f383eb0ac6 0x12be06e879f10e6) (w 0x106c2348a2b10b5 0xe2c1d8849b11fa 0x3743cf8873095e 0x12be44286b70c1a))) (q (q (w 0xf8c1d8878108d5 0x13bc2c8856f0ac6 0x3743cf84af07e2 0x17d448888850d8e) (w 0x1ea428285330722 0x8943d687a50662 0xfc438f43318f46 0xcdc1ab84988723)) (q (w 0x12f602c83ea895f 0x158a2e9c3b10ada 0xeb41528505153e 0xcca152c0dd0f3e) (w 0xd84518846b0862 0x158a199c0dd0f3e 0x1ea428285330dd6 0x16a415283f10666))))) (q (q (q (q (w 0x3743cf83ad0f5a 0xccc2828a4c854b 0x1e7c1d682a50f5e 0x27a43d042a581ba) (w 0x1e7c1d689150722 0xa943d2822501ba 0xa9619882250f4a 0x126421689cd1239)) (q (w 0x1d42198c3611462 0xcce244846b156a 0x12ac1c8c0bd14c1 0x29522f5c3ad10de) (w 0xeb443784ab0836 0x374114879e8dd7 0xe0c1128a648e0f 0xa942818a070e0e))) (q (q (w 0x1c1e3d380dd0f3e 0x26c238fc42b1461 0x31c0604781830a 0x1c1c48a87808183) (w 0xd42063c2250f4a 0x146431780230d0e 0x14cc20083ff0b56 0x3743ce86d710da)) (q (w 0x1c1e39286d50f52 0x13aa236c41b08d9 0x217436185010e0e 0x1e0622887ad0f52) (w 0x3743cf85331519 0x1c9436a88850d6e 0x216e3d687a30f52 0x106c2cf85c50a9d)))) (q (q (q (w 0x216c24887810166 0x1b5428080dd0f3e 0x1eb43d487250df2 0x1d4429987188167) (w 0xfc427584ef0912 0x140406e84510166 0x1be436a885d0d86 0x2ce3d687a90e4a)) (q (w 0x217438485330b99 0x245438cc7a90a9f 0x2ce3d587ad0166 0x2ca3c0c62f0d0d) (w 0x8943d282a5018e 0x31e13187008167 0x70e29d81c30a31 0x5ba112c59b0561))) (q (q (w 0xe2c1f542a581d2 0x1c0600e83528a77 0x273447e83b107d5 0x23361d183e690b7) (w 0xd8445a879507d9 0x23be07488448f2b 0x1692143c64f050d 0x274c4bb464f84ea)) (q (w 0x244c37089110ab2 0x1e7428089e50bea 0x244e3d5857101ba 0x1aa423087011219) (w 0x1240b647018e4a 0x246e109812b0ab6 0x1e2433b8a370e01 0x130427384010d06)))))))) (q (q (q (q (q (q (q (w 0xde428b4701898a 0x14145428a6286f3 0xd8c1f780271506 0xeb42558aad0276) (w 0xb456f833e9287 0x8a4235852f0706 0x1ea41b08a0714de 0x1e9c4a185031226)) (q (w 0x13243b484c50982 0x2cc3d784b50f46 0x250e06e879f0f4a 0x27344bbc36507dd) (w 0x2f409c891d11fa 0xd1c2558ab70a0a 0x27262f5886f075a 0x1e6c22d8a29149d))) (q (q (w 0x448d867706a6 0x13c420087010f12 0x1e8c26284c10f3a 0x3743d280b3096a) (w 0x183442e86c30ae2 0x279437088850d56 0x139c4f589148003 0x244c2b887a90002)) (q (w 0x250c3d089c90f56 0x131426080dd0f3e 0x13243b484b50f46 0x63d787a50166) (w 0x1b0c43d88cb0dd5 0xfc43d284f10d96 0x17ae06e879f0bd6 0x14b2375c2130ab9)))) (q (q (q (w 0xfba380c1df06ca 0x8a41b083b10662 0x5ac4f385f08f5f 0x21c406984490abe) (w 0x12bc23589f70932 0x21ec4e887a707de 0x43d183610d96 0x2622489c0dd0f3e)) (q (w 0x27341f2891d086e 0x8a43d788fd1226 0x28623d7c0dd0f3e 0x28c243ac88b10ea) (w 0x244e1b0846b0176 0x3743cf87a10f5e 0x13c41f882288f5f 0x3743cf87a10f5e))) (q (q (w 0xf242f747af8f4a 0x13c41f888b50f2a 0x21740fc86c307a6 0x1ebc281852f0a4e) (w 0x1e943d184b70ed2 0x1e7c1b080b30002 0x14b23cac7a101ba 0x273439041f383e6)) (q (w 0x6440aa472190b6 0x5b43a889e7018a 0x113a3d7c07110ea 0x299c3d6886d0b4e) (w 0xd5c19f842d0192 0x1ebc1f583ed0746 0x1da400087a70e42 0x3743cf80b3096e))))) (q (q (q (q (w 0x13c41f888850c1a 0x2174361899d0e66 0x8c28b40c98f4a 0x155c28d85890a32) (w 0x140438c8a930926 0x221435b87a90bba 0x1b544f286f70dc2 0x100434087030e4a)) (q (w 0x1e9425984b10f3a 0x1c1c3d644938166 0xcfc1718a670b3a 0xe8c1ab80470942) (w 0xfac1f686030716 0x5b442280710032 0x294099811b0f36 0x124c3d587210192))) (q (q (w 0xfc420087330d06 0x1adc33084f1133a 0x22144f286c30c1a 0x43ce87a710ba) (w 0x12dc3b484b10966 0x1e7c3d087a50166 0x3263d1879501ba 0xfbc3d683b10665)) (q (w 0x8a424c833114ce 0x18f2198c7a506c2 0x271a199c4e7090a 0x12bc19f88f10746) (w 0x1ba419987ad14ce 0xcc43d4850510ba 0x17743ce87a70a9a 0x2cc3d287a30962)))) (q (q (q (w 0x1752198c0dd0f3e 0x7e401681e10576 0x1264235844910e2 0x28c4272852f0a4e) (w 0x11a215dc7a706c2 0x167c20d849513c2 0x1eb429885d10b4e 0x140405986d70a2e)) (q (w 0x279437b88850c1a 0xcce3d487250daa 0x146429986251525 0x19dc38183510046) (w 0xd041b987890d02 0x42ee879d0666 0x1e9405984b10966 0x1bdc28080dd0f42))) (q (q (w 0x1ea439286d513ca 0xcc43d585030576 0x3743cf87a10192 0x171a064c7a30002) (w 0x277c3d742bb8e12 0x116a198c071139a 0xfb2199c3410e52 0xfc439983410662)) (q (w 0x1aac278899d08b6 0x217444286c30c1a 0x1da400080dd0f3e 0x10843d280b3096e) (w 0x1762198c7a30192 0x622249c545059a 0x16420c4c2110aaa 0x14c442e86e912ea)))))) (q (q (q (q (q (w 0xf4c0c485030d1a 0x2cc25b87690926 0x1ba452f41898f4a 0x1534108885d0d86) (w 0x84605987a50002 0x14044f286f71525 0x6243d482110f56 0x11dc34087510e06)) (q (w 0x139c23a891508e6 0x32422884210662 0x1e743d184b30962 0x42ee80b30f4a) (w 0x23f40138a828193 0x10c425583ef00ae 0x1e7c1b0886f075a 0x15c1f7418981ba))) (q (q (w 0xb41d088b711fa 0x29bc489846b067e 0x281c29782290706 0x1e9c1b081890a06) (w 0x62606e879f0192 0x17ac55b8a671229 0x3743cf87a5075a 0x6243d080010192)) (q (w 0x8a61ac8ad48423 0xbcc17043318b62 0xc5c301879b0426 0x141c0b5879901ce) (w 0xf0c20086830d7a 0x1b0c306866109e2 0x1e7442e888513ca 0x1eac24885dd0f4a)))) (q (q (q (w 0x1e84212841d0422 0x106c254811b0312 0xf4e00080c90166 0x25b224ac11b143d) (w 0xa9c2e385850482 0x21c442e83370e12 0xcc43d685270a62 0x84428180010f4e)) (q (w 0x3743cf83e70742 0x6243d083330192 0xfc4433433387a6 0x2452199c7a50666) (w 0x6241088333056e 0x32400087a50f4e 0x145a0c4c0dd0f3e 0xfc41f683410b12))) (q (q (w 0x1b5427884950aae 0x1c94361860d0dc2 0x140442e888513ca 0x12a4437838b0f56) (w 0x3743cf87a5094a 0x8460c487a90192 0xe4215bc3ad1499 0x1bdc278896907e2)) (q (w 0x21744f286c30dc2 0x1e9415b87ab0a02 0x3743cf80c90002 0x8440c487a90a0a) (w 0x37415b879e8423 0x62428280010192 0x1764164831c856f 0x15bc29887510dca))))) (q (q (q (q (w 0x24542ab851708ee 0x29b41c583410f42 0xe444c183eb07da 0x23ac53643338a02) (w 0xf4e1e5833e8723 0xfbc2d3837d0bd2 0xe4420d84a30b3e 0x295a1c8c7a714de)) (q (w 0x1a043818a9308aa 0xe443d0847508e6 0x17743d2879d0666 0x1c9436a82110886) (w 0x25a424a811b1536 0x1bdc00085010dc2 0x221430680b313ca 0x6243d482b70f56))) (q (q (w 0x606e879f0192 0x13c42e6858f064d 0x2174363870b0cd6 0x2059c8850e4a) (w 0x117a000c7a5030a 0x108422d40c98842 0x8460a284fa8313 0xade06d842113ad)) (q (w 0x253c199c14509e5 0x1e9c06e879f0002 0x3762de85d48003 0x12721c8c60f05c1) (w 0x2ec0cf4125824a 0xd8c2354495805a 0xfbc20483b889cf 0x14f429f84de8a37)))) (q (q (q (w 0x1556305898089bf 0x17ae093812b0c05 0x2b82312c2fd0645 0x1802346c2f5128a) (w 0x212236bc129025a 0x3c3c147078746 0x1c6600587bd0022 0x15a2390c08f07dd)) (q (w 0x1244e547298796 0x12ac05e84a48e67 0x1e5618785ec8ea3 0x1c623ccc8dd07b9) (w 0x103c27c47198f7a 0x55c05a815a89f3 0x8f411f85ee8f37 0x1e8e0fc81e48f3f))) (q (q (w 0x1e9609184dd02d9 0x23fc44784311309 0x1e4e06987928f4f 0xfb23d4c25704a9) (w 0x1e323d5c3630116 0x1eb647f80f901f6 0x12a23d7c46711fd 0x16bc4c64849930a)) (q (w 0x216e49585908b5f 0x1e3419f83cb0ba5 0x23fc483836306ae 0x21b64ac89570ac6) (w 0xaca315c62b0d21 0x17442d3859f125a 0x8f40f282548d23 0x11aa43ac313035e))))))) (q (q (q (q (w 0x1472478c467092a 0x12a228ec2b31296 0xd8c3c6888f0f4e 0x23ac4ab88ff0f5e) (w 0x12923d3c88f12ae 0x83c44047af8742 0x15c25548819302 0xfbc01388fd8f1a)) (q (w 0x1e9c218891588d6 0x246e4ab88ff111e 0x1b4c298898d107d 0x10ac48385dd0ae2) (w 0x135c47f888f0f4e 0xc6c4b1492b9202 0xb7c107828112d6 0x167c37f860f05c2))) (q (q (w 0x17a42f785a705da 0x24ac40d87a70836 0x12ac08d813f0f9e 0x1e34436896f120a) (w 0xd841b189010a0a 0xfc41e5891b0682 0x10ac19f843112ae 0x241c44788ff0f4e)) (q (w 0x23f41f5486d89ae 0x10c44ab886d10e6 0x21b647f888f0f4e 0x255c43683571229) (w 0x223c47f87a70862 0x25ac03b88ba90db 0x11ac3d689630632 0x5ec47889bb1202)))) (q (w 0x22244b0840d0e82 0xd5c21883af0f1a 0x241c3d3842b067e 0x255c43683a109ae) (w 0x45dc8ff111e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,1805979735667326982),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(89,544988887534731296),(96,64383048328715367900954771),(99,27447951409),(100,12617996334815991488534),(110,139104932528309),(146,104575551798932480008347677),(158,120410617634963),(161,119859250954395),(162,1026944424327389391),(196,12617996334815991488582),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,222104838832168),(212,92918531571846),(213,95117554827398),(214,99515601338502),(221,194620672491619),(225,13208413748962376736809),(237,1044962122311065775),(240,819750800968704134),(241,1035923583082487942),(242,1035927981128999046),(243,1035927981531652230),(249,1044962120431968425),(260,264939117601768096700259516422),(264,1026944424327372960),(274,1396180211485564950),(275,837765199746654346),(276,1121523315976560841),(281,3468343696618384703505),(315,163425918870881067947998134278),(319,119860996235419),(323,14757656497436332810258),(325,100067639189650),(326,102266662445202),(332,15385107008019447037972),(338,10551960996359283408910),(339,139104865845460),(347,28413114464729798856089614),(349,1855549574715605080),(360,136351858475181),(365,916185040805901156987932467227),(366,1950091627960090666),(383,1842040971165335592),(387,139104932552885),(408,626472924144790113134568923340),(409,125359426797775),(419,9298217483321558614223),(424,12027664488512367419398),(425,12027736546106405347334),(426,12027736550504451858438),(444,13208332681419164295238),(454,6937391252185562137352696987500616),(456,1950091627960025114),(461,12175256455500821782538),(462,12175328513094859710474),(463,1139547610493149365),(489,1067478470241165512),(514,237709877973728782491457175568),(532,12470404365078758055954),(566,118210788769875),(585,136904701190297),(586,116009685147786),(588,119861197570246),(598,15101173963),(599,119861197529289),(606,936862535503929483),(607,4612154436773059362848),(617,29319698144468883111936022),(623,37783396465973088802586676),(626,127008224501961),(627,118211392749703),(628,3800452667582825816143),(636,123708950970513),(638,9335174027361922941128),(641,1917155),(642,1884387),(643,1288077325875019802),(653,579421832554398342737652990090),(654,3800470670434248212502),(661,1843281),(669,114363101986891),(676,128108541313192),(677,136355079848104),(679,66527366463576),(680,1139539913509396685),(682,1445724207043969072),(701,1103511116020621519),(706,130307833036972),(707,138554371571884),(716,129207314366603),(727,9298280535915969020104),(728,9335174026262411313352),(729,940931148534689183821977894972),(730,1657393389329047629),(735,136355885252788),(736,138554908508340),(743,9335169523212539822280),(745,1058470171206344843),(747,1121530463204597913),(752,120410886234317),(757,1842008535437893638),(762,3473502),(763,1751936540138881030),(764,8486466158039661658246),(765,1769950938648363014),(766,1787965337157844998),(767,213308745809960),(768,1823994134176808966),(769,1842008532686290950),(770,224853617901608),(771,229255959691314),(772,3449143),(773,3023169),(774,3514655),(775,3547451),(776,129207314636939),(780,3547417),(782,3383583),(784,2547999),(785,2744607),(786,175930249486368),(787,423381797829820433),(788,216057524879400),(789,181972664418344),(790,220455571390504),(791,1769960838145835074),(792,3539038),(793,120406859243667),(794,3186983),(797,17531343052985563827470346),(798,61147003124510512802437668565143846978),(801,3350827),(802,2213825487468602064910),(803,1891538234929102862),(804,423364756406321166),(805,2744623),(806,3547439),(807,203421664428114),(808,3187043),(809,3383607),(811,707150362641645626),(814,3547447),(815,3383611),(816,3416379),(817,3039547),(818,13208332681418425950255),(820,1035908187906162790),(823,3088705),(826,3547457),(827,3187015),(828,25390246441301874783109126),(829,3219787),(830,1787975236655317058),(831,127008761258150),(832,1824004033674281026),(833,1837514832556392514),(834,3318099),(836,702641815480746012),(838,4611951757196500664346),(839,1116972981198831736),(840,75264192001658714507755542),(842,3383631),(843,127008761233513),(844,3514703),(846,104576031423286146071388189),(847,3187027),(848,1053922586415644778),(850,963869287847886934),(851,10551960978765553811481),(852,3449175),(853,3514711),(857,309517654286876930768894509116),(858,2842911),(859,3514715),(862,307037240588872625725987373084),(864,1062974871619985547),(866,309517654397566396361548759069),(867,3514721),(868,423371354281492506),(870,48384350666807),(873,3984965150913935835206),(874,3449191),(875,1824007881293520902),(878,130306826453197),(879,3383659),(880,3416427),(881,3481963),(882,139104060137627),(883,13577366647034503503951),(885,13355924648406880313355),(887,24763564064),(888,1878069771875745852),(890,3383667),(891,3416435),(892,3449203),(896,1044962121035997319),(899,1058459725644292241),(901,3449209),(902,1040449725315760270),(905,28413114460223453604167750),(906,175933538566176),(908,819754099772031030),(909,1035923583082487945),(910,14430027799),(911,1040451924875976911),(912,932356186829086859),(913,3121246),(914,3440734),(915,175925820129309),(916,1058460825156141226),(917,2629726),(920,563008783602286640),(921,32039412254177976394047494),(935,684627416971264024),(936,14698496147),(947,486432744248049696),(960,1472723262739382338),(961,819735405792378934),(962,837749804301860922),(963,927821796849270862),(964,1747442840008982594),(965,981864992377716826),(966,1008886590141939807),(967,125903880405126),(968,69521315265630145689002184),(969,238054401302578),(970,139104596959389),(971,1135006073687965820),(972,13023824698389683585038),(973,846764701413171340),(975,16979992749),(977,1049465169229701254),(978,1288079523354746894),(979,15034105951),(980,788223404419432497),(981,968388282986668167),(982,1008906931979501663),(983,120410617798861),(1048,11678122033),(1049,1504255607157899334),(1050,113813011112078),(1051,14430126151),(1052,13577587343758350671952),(1053,3383655),(1054,2629919),(1055,1117019166458323040),(1056,51681073430560),(1057,157783945510944),(1058,1288079525166710806),(1059,86447346669393527331102742),(1060,120410953367699),(1061,19260637216),(1062,21475098641),(1063,1008908577555570715),(1064,3383599),(1065,1585320401054597152),(1066,193520556769360),(1067,111838108835818465202454612),(1068,1035947773545725979),(1069,203966655561808),(1070,3383390),(1071,8634058125577939419334),(1072,11807055684406600204320),(1073,563003285842821152),(1074,436900847076114464),(1075,436900846807679008),(1076,3481959),(1077,1914086473058533414),(1078,15034040415),(1079,129207314825423),(1080,9150625517433353994438),(1081,118211460325511),(1082,38219138714800128892264596842663231622),(1083,59380607991888),(1084,1026937277300465809),(1085,3547423),(1086,307042076882446894601391849516),(1087,11142297321521979711530),(1088,37782879826509344557883406),(1089,21475221536),(1090,3506270),(1091,11806898077660827050016),(1092,118210788794503),(1093,10551960998558575099918),(1094,1288082825849298958),(1095,15034171487),(1096,11142315338119512449038),(1097,15033565217),(1098,27649245216),(1099,175930249535536),(1100,118211527385238),(1101,2629947),(1102,10551960980964577091606),(1103,237712598388891330331636416540),(1104,963850593868234838),(1105,2892097),(1106,3481935),(1107,3383643),(1108,2892123),(1109,1292566082363932698),(1110,8264992611671437213754),(1111,1134987379708313724),(1112,1008886590141939808),(1113,1139547610359300309),(1114,1040449725382910154),(1115,120410416455834),(1116,3481903),(1117,123159329595487),(1118,138552827412575),(1119,14362984543),(1120,247725470517559318),(1121,176475307556886),(1122,2072805),(1123,2810143),(1124,28413003779752411122581526),(1125,3383639),(1126,1058460275534569670),(1127,1396148323769171990),(1128,9150593984536427307062),(1129,2892119),(1130,3416445),(1131,120410952876179),(1132,1414163272303042586),(1133,2213825487468333629454),(1134,2892111),(1135,3416411),(1136,968388282987126926),(1137,117659421892654),(1138,15369683039),(1139,113261375381550),(1140,14631485535),(1141,120410617798795),(1142,138548934582331),(1143,10551947485560669921312),(1144,118210788909194),(1145,136354072559711),(1146,1612355193964904486),(1147,136353267253343),(1148,136353804124255),(1149,423364755399557134),(1151,15034138719),(1152,126458870415455),(1153,1053965465020031072),(1154,1053965465020031071),(1155,15369764959),(1156,118211795427475),(1157,134702658117778),(1158,51679194169358),(1159,16711983288),(1160,3481969),(1161,127008023109779),(1163,9298167939323382202461),(1164,139103993151661),(1166,123159598211216),(1167,1040445877024571527),(1168,94905289007684416478355482),(1169,175925014822929),(1170,1053962173599539338),(1171,1711436585998450748),(1172,8486484158686758821927),(1174,3039543),(1175,7674750867052342616200),(1176,226507516346456),(1177,113812742193233),(1178,138555177107668),(1179,19949194683205422220918790),(1180,203963098349590),(1181,522471436536135702),(1182,936862532081139847),(1183,1666400589724663858),(1184,170428262178838),(1187,9150422825756194070571),(1188,1414162722278686746),(1190,129207784136843),(1192,1058466322848465038),(1193,170981843419186),(1194,129207784038539),(1195,15034073183),(1196,129207650312287),(1197,16980476021),(1198,16980541501),(1199,175938839945248),(1201,123157516902454),(1202,1666385743700254775),(1203,270246217567698966),(1206,16980082805),(1208,16980476085),(1209,134704537428114),(1210,16980082797),(1211,1040445326933213319),(1212,1058466323049865370),(1213,139104932765884),(1214,118211393167510),(1215,1013428127551545494),(1216,1657393389530382384),(1217,114363102093451),(1218,118211594117267),(1219,99517681959056),(1221,8412728725739442626710),(1223,968389382633021643),(1224,16711065705),(1225,1121530463070748872),(1226,1058466323049431179),(1227,1135036313881944266),(1228,1914056233065988110),(1229,16980475965),(1231,932353984919879819),(1232,129207314784410),(1233,16712106153),(1234,819750799357165583),(1235,1121523315976626377),(1236,1288077324331466777),(1237,15235342503),(1238,564565645462391544464620978314),(1239,68727597678680),(1240,436900847076180000),(1241,423388948615282714),(1242,3948026620722459328591),(1243,932356186828841099),(1244,27506161805062804009533446),(1245,127007620407462),(1246,139104597024941),(1247,1053962723422486732),(1248,175930249314333),(1249,123709354000541),(1250,1630371791766306890),(1253,32039412254177976394006534),(1255,1139539913509298381),(1257,1657384043413250121),(1258,3468253628474128023574),(1260,1657384043480358991),(1261,106389051217824415813804064),(1262,1035925232752582790),(1265,170430141227058),(1266,3407966),(1270,563013732344250460),(1271,139104597393612),(1272,1855551773738893372),(1273,423370803921633306),(1274,51680737902614),(1275,14430126215),(1276,114363102478471),(1277,932356186828890247),(1278,1657393389530579024),(1279,1950088878576943126),(1280,1035946125889749192),(1282,1657384043010449456),(1283,1044962122311327951),(1284,1657420330048520272),(1285,15906644173),(1286,14429085719),(1287,1612355193965133894),(1288,136904701657257),(1289,6789163015433339715729),(1290,1040455772629418119),(1291,936862535235461255),(1293,1414180314733232170),(1294,129207314825421),(1296,12765570287955624935483),(1298,14698102859),(1299,14429634631),(1302,8707921672962785788108),(1304,127008023134415),(1305,10551960991959693344785),(1306,14697521227),(1309,139104865624269),(1310,215426957192795951299997876234),(1312,123709018054801),(1313,6308626464),(1316,14698561563),(1317,203426093613138),(1319,14698102867),(1320,14697521179),(1321,120410617815245),(1323,51679194202134),(1324,29058629664),(1325,6308724768),(1326,29058531360),(1329,9298217483321558556876),(1336,119858445148206),(1337,1139547610627612876),(1338,252563344724350999821138608134),(1339,27649343520),(1340,1139547060267811021),(1341,14698496027),(1342,57179973746720),(1343,202317119479825),(1344,6775131975356348764950071230414920),(1345,127008022642823),(1346,71032730754029767500349595),(1347,1067455377946534026),(1348,1139539913039519931),(1349,136904768413865),(1353,112443752373287389384835154),(1356,118210789040281),(1357,1630361895557636173),(1360,1044962121573015718),(1362,12322848430735546228806),(1363,8296332500252484433236495423430674),(1364,8412683688093364576391),(1367,6775141880085588885621298107613254),(1368,175930249535520),(1371,120410886275274),(1372,129207314858189),(1373,563001634427633696),(1378,32038452888361113923944458),(1379,1666395639304904723),(1380,1135044010597556425),(1381,8560329705972183711912),(1383,127008023060630),(1384,12986944728738600443936),(1385,1540282755446259731),(1387,127008022913159),(1390,120410952933523),(1392,1441220604195110944),(1393,9039958558841304105164),(1394,139103992914077),(1395,63778251849810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499505,get4 s2499505 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499505 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c14089390b49 0x258c069841b1176 0x2404482846b0f5a 0xcfc1ab88f11376) (w 0xebc483842b0742 0x223c3d384d712ae 0x1eb6436895911fe 0x21ca45dc9c51035)) (q (w 0x21b41d7878d0f5a 0x223c3d3843112ae 0x230c193478d91fe 0x2e605c81a28f4f) (w 0x2b820d1c92507d9 0x129a2aac26b0aaa 0x7e40f047ad876e 0x11aa0f0c5270a5e))) (q (q (w 0xa04157486d86c2 0x223e12f824a90e7 0x158a461c3830bb1 0x14ba47ec56d150e) (w 0xd840f048ff86c2 0x7240e089369203 0x2416280859e8393 0x168a483c6630b45)) (q (w 0x15bc2b449158502 0xca43c083509237 0x92e326824a8f03 0x14242858a071039) (w 0x24ae1d88502924b 0x18a49cc37f08d5 0x246a4a1c23b0486 0x14ea48dc595040e)))) (q (q (q (w 0x71c40a453b87e2 0x252e27b878c928b 0x15b24a7c6751099 0x1cea1e4c5650792) (w 0x24324abc08300ee 0x25143dd49598106 0xfec3cc84f0928b 0x1e66074845e89e3)) (q (w 0xb7617a82dd0c61 0x258610a86010c81 0x1f44007800b0f09 0x19fc1b449638022) (w 0x25ae1a0852e92d3 0x25be10d857f0ac9 0x262625a84b70efd 0x263640784890eb9))) (q (q (w 0x1db205fc0bf0519 0xf6a4cec7cf096e 0x10b419f49c78726 0x1dd426488109393) (w 0x14043df49cd9312 0x245e4e6891693a3 0x10462088413067d 0xecc209c1390955)) (q (w 0x97c2998592939b 0x277e01e811293af 0x5024f0c6770bfd 0x1be42d249e780be) (w 0x27ae2dd89a293d3 0x12a2501c393093d 0x241b54a198276 0x21da50fc4370932))))) (q (q (q (q (w 0x83c2ac48778ae2 0x28a62a285289447 0xfaa515c2bd08d5 0x2341f54a2f875a) (w 0x21ac2fa4a37881e 0x11f43aa486b8a02 0xe0c2a54a398fae 0x11d423e875e947f)) (q (w 0x1d8c23b8818948b 0x12243ad4a45948a 0xa7c05f4a478ff6 0x29145238802817f) (w 0x119c1bf8a00853f 0x291e224843686ff 0x1a9a526c14507d5 0x142c2e8417582ea))) (q (q (w 0x190c34946a78a1e 0x18bc00181d08c87 0x150436c86db0c6a 0x25d42ca400383da) (w 0x1b662be85ee83db 0x15a252ac3fb0f69 0x4843b54a5f840e 0x1ca61e3872894c3)) (q (w 0x1e62510c4dd1441 0x1364064479989c2 0x1b0628486c08193 0x28ca34ec4db0d39) (w 0x13744454a3389c6 0x29962708ad29117 0x2212152c4e10549 0xcf44594a6789ae)))) (q (q (q (w 0x13a626d84e8867b 0xada3c8c3350f21 0x138c38942b789ba 0x40400481028e27) (w 0x40e26c81888203 0x13c20c4c4d515a1 0x136c4da44d989aa 0x17f430a808489e3)) (q (w 0x22ce3e889628c2b 0x258e00380090281 0x12aa4dac5010a31 0x148c3d14a69875a) (w 0x19fc2a547a38062 0x14cc417454b8a52 0x184113467f9052 0x1fb2535c5650ac6))) (q (q (w 0x161a536c74107fa 0x1a3a537c5650792 0x2084005800f0022 0x25a64b4852e950f) (w 0x2a3600383b10bf1 0x2a3e40380c90ff5 0x1572548c5a91009 0xe1c0204a958726)) (q (w 0x20842d488228083 0x1a3c2d488ae870f 0xe1c005800f0022 0x3c00881a4952f) (w 0x67a54ec5090016 0x8b431d4a9f8022 0x18b631686669547 0x25da333c5330b91)))))) (q (q (q (q (q (w 0x47430149778122 0x35c301411d823e 0x47e09d84aa81af 0x1a0a09dc6c10ac5) (w 0x8fc2b24aab818e 0x1c8c4934aad94de 0x221434c83e08e47 0x2ace0b984fa924f)) (q (w 0xb8a4dec9bd0bd9 0x129408d841b120e 0x2c0d049078956 0x2c3c34ab58022) (w 0x2af63f78011001e 0x2afe3f881c70f69 0x201a560c1210ee9 0x2b02561c7ed0726))) (q (q (w 0x3643ad4ac1825e 0x83c3e0475b81d2 0x2c4584acd8f62 0x1db2568c00f0022) (w 0x36c3e54ad38246 0x36c3db4ad58eaa 0x1d0256cc75b0ea6 0x2b4256dc17b02fe)) (q (w 0x2c3344ad19026 0x2b7e40e800f0022 0x192e126864b07b9 0x18c22adc38b0ab5) (w 0x3a4159424b8496 0x97c37789d695d3 0x2bae12f83248ddf 0x161a576c17d0645)))) (q (q (q (w 0x3d40d043cf879e 0x20c3f64aef81e2 0x2a3e3558a8e95e3 0x209248ac4211229) (w 0x93c44887c1038e 0x2740fe8270904b 0x2b644ea41fd8142 0x130434042718f6e)) (q (w 0xbfe17e82fe93ab 0x2bce4748347117d 0x2bd626284c10d05 0x276a57bc3b30ad9) (w 0x13144ea49db890a 0x28560ee8a1493ab 0x167a57cc01f039d 0x2345174afb8836))) (q (q (w 0x2bf603883ec945f 0x73a48fc08b123d 0x21f20e7c5ff0c6a 0x1b8c2ac487d878a) (w 0x2bfe25a84ee8ab3 0xd52580c3ad0ea1 0x19b2581c6030d16 0xebc24a46f18de2)) (q (w 0x27e61d689f8960b 0x28a2583c12b0bed 0xb2c2ea4a2983a6 0xe461c886309613) (w 0x296e26b818514b5 0x5964a0816505bd 0x2c2e45f83ad11d1 0x1cf2586c26b0e79))))) (q (q (q (q (w 0x6042aa4b0f89f2 0xfc4207873d1623 0x19ac0ae83229627 0x57642e86c913ea) (w 0xa04329865f02c9 0x5cc0c08b0e82cb 0x22fc0b2866b0646 0xbd452d87fb02ba)) (q (w 0x5963e587b70502 0x5cc0c284f70ff5 0x1e462038790961f 0x17da57fc40315fd) (w 0x81c12a4b1581ca 0x2aaa58cc1bd162f 0x1c458b43ff87fe 0x4bc25587f89557))) (q (q (w 0x11042dc4b1b8236 0x2c7e31a85fe963b 0x2c8612b878d1485 0x2c84591c19309ed) (w 0x2c96591878c9643 0x1f2c3db828102b9 0x6f4157415d964a 0x27cc038820704aa)) (q (w 0x2214306812f1116 0x21ca593c6310cba 0x81c0388255037a 0x12a408d89f302da) (w 0x168c20d8b270ff2 0x18c437b860d0cba 0x169c14089e5110a 0x2c840ae82ed0bda)))) (q (q (q (w 0x20143db87cb164a 0x1b440dd415d82ca 0x13dc0cb8b0c9643 0x19844f283250f1a) (w 0x48416f865f0cd6 0x1dcc17987b70502 0x1f2a0aec7cb02ba 0x259a586c7b70502)) (q (w 0x23024b3c7b715b2 0x2c963db8ad904ae 0x952138ca4904e1 0x1c410387ff03ba) (w 0x5a417188a10a02 0xeb408d81351002 0x22fc25484a5075e 0x106c13888450ff2))) (q (q (w 0x17b42d385a10b46 0x198437b88450ff2 0x250432d86550c1a 0xbb41798773164a) (w 0x1f2c0ae8ad912ce 0x2c340b288050f6e 0x46c46c415d961e 0x5a614086c882cb)) (q (w 0xc72138c5470bb5 0x97c55d415d82ba 0x1dce2a185d88bb7 0x94612881630569) (w 0x2c524b3c127160d 0x19440dd4a4981be 0x1a142144b078bfe 0x168458e85a48853))))))) (q (q (q (q (q (q (w 0x181432887050376 0x16b42d04b0d8bfe 0x2c5636781a70376 0x12aa58ec25f0641) (w 0x572592c56d00ba 0xb1c3524b278636 0x1abc24742c78586 0x8fc2b4448f8c5e)) (q (w 0xc6c3d0423f846e 0x176c3e546af82ba 0x2cae28085a49653 0x45a596c0ef1141) (w 0x97c5214b2f807a 0x1e34599c6af1663 0x2cde2de85ec966b 0x1dca59cc25f1081))) (q (q (w 0x1b842ae47738592 0x2cd259dc50113ca 0x20123fdc7fb030a 0x21c2594c6af1652) (w 0x2bec2524b3587c6 0x23a45798b0b09fe 0x97c570866b0dea 0x2ca435787cb100a)) (q (w 0x13ea579c8031522 0x1bc45704afb832e 0x2bcc400825f0ae2 0xbd440186af1522) (w 0x222a357c7cb100a 0x103c52046f18106 0x290658d87ca9007 0x15bc2c989910bc5)))) (q (q (q (w 0x81c46a89110ad2 0x2b84346866d0ce2 0x2c2c52082f504be 0x201459387a11652) (w 0x13ca346c6af0f96 0x22fc40088051626 0x1fec3e5868d1652 0x1abe20784f28d1b)) (q (w 0xa9a4c8c8e91665 0x290645f85e90af6 0x83c448816705c1 0x17bc1768a411002) (w 0xc9433588510cbe 0x26442f782ed04be 0x1a343e58b270f42 0x14ac2ca41679666))) (q (q (w 0x15bc19386711222 0x1e8412f87fb02ce 0x16ec1994167964e 0xcca295c7fd0bd2) (w 0x2a463fe8a41867a 0xb1c3a889730ba9 0x14ac2bf83ad10de 0x17842818330858f)) (q (w 0x264445f8a91058e 0x1ff43468b3302ce 0x13da0b3c7fb02ba 0x2c3c0b342c7832e) (w 0x20bc25a880e82cf 0x17f430d81308663 0xca419684628263 0x99e13383268a57))))) (q (q (q (q (w 0xa44181c62d0605 0x179625a85e48bfb 0x4c22c0c5810ad1 0x176230dc07d0102) (w 0x134a2a3c33f0a8e 0x134e1a1847307ee 0x18b620183fb0e75 0x2432346c5450a59)) (q (w 0x20c0b747fb80f2 0x26460078ab48ffb 0x1272548c5bd1611 0x192255ac6b708aa) (w 0x1a1c1a94649838e 0x221455a8a568d0f 0x97c5024ab59362 0x2bce1d98568940b))) (q (q (w 0x2d605a844d01a1 0x3463a584b50e7d 0x130e26384c30d05 0x295a263c12f1569) (w 0x91c4454ab5825e 0x221455d83910c1a 0x1ee2589c12f05ea 0x19e23fcc7f901d2)) (q (w 0x18343d24b1b8252 0x237c1de849e8f4b 0xef625989e510ca 0x2bd2593c06b02ad) (w 0x240a34b2985fe 0x4bc3d84b33800e 0x2cfe0368152967b 0x442593c311164d)))) (q (q (q (w 0xc3c0aa4b418196 0x4d43c34b438196 0x251c4154b458272 0x284e1628a12928f) (w 0x165a076c61701d9 0x13fc4b5461789be 0x2c262d38b0892d7 0x2d1e188830f1165)) (q (w 0x16925a4c0cd0229 0x1c6a5a5c2810842 0x1a5c4ec41f783ee 0xb3454e46978682) (w 0x151e19e85468e37 0x286a5a6c41d0cf1 0x12dc34e4a1b841e 0x4b41cc84a08d3b))) (q (q (w 0x8de11b89908733 0x1a763ea869d0ed9 0x1f5a5a7c1c71369 0x1d2a5a8c7d30cce) (w 0x220639b87471102 0x1f225a9c88b0fb1 0x5e444e4b558106 0x2d661d981a896af)) (q (w 0x372244c4890fad 0x12243aa40dd8586 0x60c0bf872c8587 0x12261d688fc82ff) (w 0x20425adc3fb10cd 0x4bc4084b5396a6 0x1a40ac4b5d8fb2 0x1cfc097873680d3)))))) (q (q (q (q (q (w 0x2d7e0b7816b00ee 0x20b226cc08309b1 0x26da5b0c7d9041e 0x2c1445a49b78762) (w 0x21c451f8a3109ca 0x14441b08925140e 0x112424c48b58a96 0x2a7a582c3611462)) (q (w 0x24c254fc00f0016 0x4bc3f5493190ba 0x5bc0b5808316aa 0x16fc2c18ae296ab) (w 0x1f322dfc5ed0bde 0x48c3e64ae3933a 0x16525b1c76d0247 0xc40f146178c2e))) (q (q (w 0x2d9e201898096cb 0x2da644e88450ee9 0x15b25b5c57113d9 0x11dc3e54b6d8342) (w 0x8140204b6f8eaa 0x81612183ce8083 0x2d1a05ac2a90169 0x136c4e34243861a)) (q (w 0xf3e26b8b568553 0x276a1ccc4dd0731 0x134457f44d589aa 0xce619c8ac889a3) (w 0x13da26bc19109f1 0x138c4ac49c78322 0x249e26d892692b3 0x280a313c4e30c4d)))) (q (q (q (w 0x8ec4c844db89b6 0x276e2b888168477 0x280e3a4847d0e59 0x29ba295c52b0fb9) (w 0x11d43e74ac98482 0x141434aff8f96 0x206c23a8804800b 0x14640118780850f)) (q (w 0x1c761a0871c8a33 0x22d2402c68b06a1 0x281c47f886d03f2 0x22d609082de83f3) (w 0x2b42503c899082d 0x2a1e3528a8708ea 0x29ba57fcaff0fad 0x3e446b4b478342))) (q (q (w 0x2d5e0c6875491af 0x12aa546c0871519 0x3dc5964b71875e 0x1f2455a87ea965b) (w 0x614598800096e7 0x3140c8811096eb 0x554187801096ef 0x2de6062803b164e)) (q (w 0x2bda5bdc191164d 0xc6c5ba4af78446 0x2df644c836a96eb 0x26e25bfc03d0139) (w 0x1cac4914b818102 0x12f603084bc8e57 0x2182491c4211655 0x45a430c85d0cd6))))) (q (q (q (q (w 0x15c2fc43818702 0xe041b64b2b80be 0xe06150831286db 0x59a5a6c4251699) (w 0x2b5c5c1c4e1062e 0x2e1e2708166970b 0xcfc2d78a0b0bdd 0xc5c4b14b898f1a)) (q (w 0x13dc3538b890296 0x11a4235842b06be 0x2e143c68b8301f6 0x258c18b8b3292c7) (w 0x2cce270880092c7 0xd7c19f84ad0955 0x11a423586a70856 0x258c3c68b8301f6))) (q (q (w 0x1faa5c2c8e912c7 0xd8c5c5c4dd09c6 0x2e1407d8b8d88d6 0x3ec273496392c6) (w 0x105a5c7cb83170b 0x13cc215835f0822 0x2e463c689bf08d6 0x2e3c5c8833b14f1)) (q (w 0x3ec4b1878d118a 0x138c3f749639706 0x11ac2158aa89723 0x138c3f84aa993ee) (w 0x1f242aa87f69727 0x97c27188810fe6 0x5cc1f8841112ae 0x2e443c684f709e6)))) (q (q (q (w 0x2aa418d88e70676 0x3ec4b18b8f1722 0x15aa440c3171706 0x14345c88227075a) (w 0xe9c542456b836e 0x1c2b58aa91342 0x2e0c07d88810a0a 0x2e0c56b831b062e)) (q (w 0x202a440c8e90ad7 0x1374408496389ba 0x3ec2b58b8c950b 0x137440440fb9102) (w 0x1e1e27187868ad7 0x1e2a404c4e30fed 0x14cc53e488189ba 0x2e3e279878c971b))) (q (q (w 0x22825cac4dd0f99 0x13843ff4b9789c2 0x23ac4b989ee9733 0x3447488bf0bc2) (w 0x2e7609f84aa9737 0x25f64be89c908d1 0x3e44be840709e5 0x2e0c3c6856b1716)) (q (w 0x263c25240f99102 0x25f60a2842b1103 0x1e1c4c7c78d09e6 0x235c5c180fb0f1e) (w 0x1374406478f9706 0x1e3c07d80f8901b 0x1e3e26e873e81f3 0x12ac21580571499)))))))) (q (q (q (q (q (q (q (w 0x1e3446283af11d6 0x6d412085be9393 0x26fc21582a70b0a 0x1e342798a3b0483) (w 0x4e418880688b0b 0x2a2c0cc80cf001e 0x662034c00d073e 0x16c41d484ab0272)) (q (w 0x13dc20880690706 0x3dc2c2833d09e6 0x3e44e4878d118a 0x29e412040699706) (w 0x13cc5be846a819f 0x3ec3c689c900d2 0x1f42034c0f91706 0x1d0c40f88231622))) (q (q (w 0x260c1f8840f028a 0x12ac215813f0f1a 0xebc0348b8311d6 0xea4252424181f2) (w 0x1b7c28089c4873f 0x16162b885910dd2 0x24122dfc4e30fe5 0x1ba425286f50836)) (q (w 0x16a42c285910716 0x27262df85710a66 0x16bc51dc42b1401 0xfc44e488f70672) (w 0x2e4c5c8878d09e6 0x1a45c189c99012 0x141459240698482 0x1a607c80690766)))) (q (q (q (w 0xfc420788311719 0x258c27b84f302e6 0x23cc3c68b8b0636 0x112c089424180d2) (w 0xcf40a28b8e949b 0xae42ec4a798f1a 0xfc41a086d30a62 0x1124279846908ce)) (q (w 0x29e454285af0ae2 0x203428082411326 0x2e2c257856b12c6 0x906034878d1706) (w 0x13dc47981730ddd 0x88c2c38a71067a 0x101c0a289430ade 0x25544a685630ada))) (q (q (w 0x15ac12083b10ba6 0x3e403489631716 0x2412034c5050f1a 0x1e3a07cc57110b6) (w 0xce420b424184c2 0x105e18b8b948573 0x23fa2e9c3a91739 0xd8448988f1034a)) (q (w 0x1e1c218813c8da7 0x138c3e4413d8ba6 0xe7e1cf89be8ba7 0x1cea377ca2b0a59) (w 0xecc252478f89c6 0x242c2ea485b937e 0xecc09d84aa9287 0x26042ca85bf0ade))))) (q (q (q (q (w 0x235c33887871222 0xfc407d817315c2 0x174c5c588bf171e 0xc6c473825f062e) (w 0x7b209dc78d09ee 0x191442882ed0dd2 0x10ac20889571122 0x1e342df839f041e)) (q (w 0x2e2c5c888bf07e2 0x3dc50341ed84be 0x10442b481991416 0x12ac215805d0272) (w 0x1e1c0f683b3094a 0x2e3c3c6817311ae 0x3ec5c58b91117e 0xc6c47383170ba6))) (q (q (w 0x1e3427b813b1012 0xd741c186ee8277 0x1916215814483db 0x984377c4e10e79) (w 0x1f2e27087ca940f 0x1e345c7871f0289 0x1c7e0348511124a 0x5cc2968531097d)) (q (w 0x13dc20b82bd1062 0x1c7c542846b0636 0x103c03483f106c2 0x105e3c68b8f0276) (w 0x2e0a545c1731295 0x1c7c09d4417882e 0x15bc17687668e3f 0x17a42f688310ecf)))) (q (q (q (w 0x13dc58281730636 0x103c1f880690e3e 0x1e3420b8b8f0276 0x2e5c1f187508e3f) (w 0x140c2d88b9b10e2 0x101c205806901f6 0x23943c68b8f0276 0x1a620b871f11d2)) (q (w 0x15ec2f687670bd1 0xc6c4188a8b00d2 0x1c7c47488e5028a 0x4ec20783f1082e) (w 0x1ed2034c78d171e 0x1eb207dc06909c6 0x21c209dc00d016e 0x22fc19a813d06ce))) (q (q (w 0x294c4df44179722 0x16fc1f8855489c7 0x138c21584110f1e 0x5cc3c68b91117e) (w 0x33e067878c8aab 0xbb42d1866311b1 0x17a42f7811b0b4e 0xcfc1e38a0b0956)) (q (w 0x1c7e140878d134e 0x2e2425582ed02c9 0x25020b2c335078e 0x59419f889901a6) (w 0x169437f865d0c1e 0x33c38f8b930a02 0xa0427b85551012 0x106c28185bf01f6)))))) (q (q (q (q (q (w 0x1e3445f84e30856 0x149a0b2cb91171e 0x105c19f835d0706 0x14ba20bcb91117e) (w 0x4f45418367005a 0x17744e484170572 0x138c21584110a06 0x1e345c78b91117e)) (q (w 0x12aa20bc1650ba6 0xcfc1e38a0b0dca 0x2e4445f878d134e 0xb3401b81168aab) (w 0x2d40cc800b01ea 0x264c255830d0616 0xcd41e3813d1712 0x2e445c784f70822))) (q (q (w 0xde183878d117e 0x169c482894f0dfd 0xdc19f83830ba2 0x33c0b985551726) (w 0x174c20b880909ee 0x106c28185bf02ca 0x138c21584110f1e 0x1e345c78b91117e)) (q (w 0x216c05b8786806f 0x27dc2348a1d0952 0x297c48340b5917e 0x33e3c683c71416) (w 0xcfc37f87931131 0x16a414080cf127e 0x26841748568827b 0x5963c683c71416)))) (q (q (q (w 0x71c2e4870b0c8d 0x2e4c4ab82610a66 0x125418c852d11ce 0xcfc554838306fa) (w 0x174c308878702ca 0x3ec47b85a9027a 0x10443c784310836 0x22fc01b80b50856)) (q (w 0x4f63c68b8f1722 0x34c140826b1181 0x6841748a830ba6 0x26842d7856900ba) (w 0xae419c83c71416 0x10ac208878f027a 0x13dc0b980b50862 0x3ec5c888bf0f1a))) (q (q (w 0x4f62ee8037171e 0x99429985ad160d 0x16442d185a503e2 0x195448886f70b2a) (w 0x226406989410cb2 0x23dc15385cf0ade 0x1e3c45f854d07e2 0xa043c68b910822)) (q (w 0x256c067416581f6 0x254a067c78d1416 0x34c2e889410b4e 0x33c19f88990706) (w 0x106c07d828102ca 0x4f440480b50856 0x22fc01b8b91171e 0x9840e387a6819f))))) (q (q (q (q (w 0xc6429688e71726 0xe0c1be80d3092a 0x2a243c3833f1552 0x1e3c06785d30c22) (w 0x5cc218842b0822 0x4f440484f7016a 0x22fc3c68b8f006e 0x172201bc0fb1722)) (q (w 0x1bb433a870b12be 0x13843db40b58de6 0x22045c740cf80d2 0x14cc07c40fb806e) (w 0x20841c3881f103a 0x106c21581451046 0xfc428181f901f6 0x3ee01b878d171e))) (q (q (w 0x298c21585090289 0x263a09ec40710de 0x2e3c09e80fb0d4e 0x25f207dc78d006e) (w 0xdc5c780fb118a 0x16a445e40fb8f1a 0x102c59a84a4827b 0x2e3c07d850311ca)) (q (w 0x2e5a0b2c0370f1a 0x9961b283e3173a 0x21c215cc3af1739 0x102c0b2842f04ca) (w 0x2e3c28188e5028a 0xba601b80fb0f1a 0x14cc2c28a3501f1 0x4f445e8b8f07e2)))) (q (q (q (w 0x3e607d8b3311f2 0x3e45cc82e9170d 0x246c12640f981f6 0x1bfc37d864d1222) (w 0x2444718a070b3e 0x9940d2895100e2 0x103c1f88b870c22 0x2c2c3a8878d171e)) (q (w 0xdc437841b01f6 0x3e41a3850509fe 0x3ec01b88f9027a 0xc6444188e281f3) (w 0x16443798675170e 0x12941f185270a62 0x15c44a5817307e2 0x9961358a7c827b))) (q (q (w 0x25cc174c5d10a62 0x5141f8813d085e 0x5cc45e840f0dde 0x140c07c88e51296) (w 0x1e345c780fb1666 0x9ac4c0413d806e 0x14044e286df0dd2 0x1bbc1f884a50716)) (q (w 0xdc5c788bd081e 0x4f45cc8b330f1a 0x25cc4c9430781f6 0x102c09e8307085e) (w 0x239401b8b8f028a 0x4f63c680f901f6 0x5cc09e857b05d1 0x5141f880f91296))))))) (q (q (q (q (q (q (w 0x103c07d86ef11ca 0x3e601b878d171e 0x20e209ec0fb170d 0x2e642998319016a) (w 0x27bc224813d02ca 0x514203840f07e2 0x2e3c27b817311f2 0x1e3407d88e501f2)) (q (w 0x198c2d2413d806e 0x253427f828111b2 0x46c06787cb0282 0x17b4176814b05ce) (w 0x33e3a884ab0836 0x4f4585886f0af6 0x3ec472814509ee 0x1e3407c8037171e))) (q (q (w 0x2c2c067886e827b 0x4f44a585b10b76 0x3ec472814501f2 0xdc5c7840b080e) (w 0x13743dc40378f1a 0x1c2c2e440cf80d2 0x258c29985910dda 0x2e3c1f881f90ae2)) (q (w 0x2e2c474880d0a06 0x3e601b88f30b52 0x1c5207dc84d0e6d 0x11ac01386d3011e) (w 0x5cc4748b8b06c2 0x14b429885c8827b 0x23a45c5836111e2 0x1c3409e84f682cb)))) (q (q (q (w 0x19d438481650762 0x106c2cf86ff0dea 0x1e340fc8a3109fe 0xdc5c588f311d2) (w 0x34c4a080fa82cb 0x1594110878d12fe 0x15bc1208a710ac6 0x197448885910b2e)) (q (w 0x1724388870f0cea 0x33c47484f702e6 0x5944b185330a0a 0x16a407c83f1081e) (w 0x1e345c788f3150a 0x3f207cc0371716 0x11ac2ea802d021e 0xd84582891311fe))) (q (q (w 0x3ee4748b8b00d2 0x71c53883191729 0xd0449d82810a3a 0x1124234846701a6) (w 0x258c4c985010b4e 0x33c406850301f6 0x15ac47481450672 0x20c2067cb8b0f1a)) (q (w 0x1c342b08a7d0f52 0x14c429080fd004e 0x11ac2ea85d1021e 0xd84582891301f6) (w 0x2e2c0b988e900d2 0x119c1f1899680d3 0x1a428289930892 0xfc42078145019e))))) (q (q (q (q (w 0x3e4279833909ee 0x15ac5c588e90f1a 0x20dc50740cf806e 0x11242e487091076) (w 0x101c0a289ef0b4e 0x2034280856b019e 0x23a40fc89630a66 0x1e345c788f30a06)) (q (w 0x29e207cc0371716 0x140c27b80f901f6 0x1e34067856b1716 0x1c8450440f9806e) (w 0x9c33886d31222 0x15bc2af870d027a 0xd84582846b0bd2 0x13dc20783f103f2))) (q (q (w 0x33c47480f9171e 0x3ee01b8b8b0f1a 0x158c2b780b50b21 0x141427b817307e2) (w 0x23cc07d89630a66 0x1e3406780f9171e 0x296437940b5806e 0x17b42b782ed0b22)) (q (w 0x5cc23384490bd2 0x258c29980b507c6 0x5141f888f301f6 0x33c4748b8f09ee) (w 0xdc5c5878d0ad6 0x2d40348a78816b 0x2e3c1f8840f09ee 0x2e2c2b580cf01f2)))) (q (q (q (w 0x2d1a01bc78d006e 0x1ec2034c1a50356 0x2d63e0876b1242 0x33e3da8a7f0e69) (w 0x1ec207cc5490bb1 0x158a07dc7c5097e 0x9c235410f8796 0x5dc397402b8056)) (q (w 0x1e439f413d8302 0x2dcc01b8ab5121a 0x4bc24e4165806e 0x3641194241806e) (w 0x6543aa873704d6 0x8ce01b81730326 0xb9e42286b50481 0x5fe0bf8adb0ebd))) (q (q (w 0x205a174c1850fd9 0x5dc3ba4307830a 0xce60be874c8617 0x264a1c1c185100d) (w 0x5dc19c43878d4e 0x105e1fd87ea8673 0x201a26ec3931389 0x60439d44e18de2)) (q (w 0x14761af888889c7 0x14240d9850b1595 0x6140bb87768aab 0x31407881128ad7) (w 0x16fe0bb877e8b0b 0x174e3a281c70e69 0x14ba308c1d30d19 0x206a0eec36703ba)))))) (q (q (q (q (q (w 0xdc3fd464793b6 0x198e0c288188cb3 0x26ca338c1850f75 0x6f412a468d806e) (w 0x5bc159825700e2 0x19d443d865d064e 0xdc0b546df806e 0x5be01b816e82d7)) (q (w 0x13b222dc03708b5 0xdc0b644ed806e 0x5c601b817082db 0x127224fc037093d) (w 0xdc24d449d806e 0x13be01b84ee8937 0x1182275c03709d5 0xdc2314461806e))) (q (q (w 0x117e01b845e88c7 0x1172250c0370941 0xdc1ee445d806e 0xf7e01b83de87bb) (w 0xf821edc03707b5 0xdc48643e1806e 0x1bb601b88fa8dcb 0x26c2359c0370d65)) (q (w 0xdc4d746ef806e 0x1bee01b889c8deb 0x2172387c03713e9 0xdc3184711806e) (w 0x1c5601b87248c63 0x221238fc03713c9 0xdc2fa4725806e 0x1d9e01b8aae8beb)))) (q (q (q (w 0x2a9a3c3c0371501 0xdc4f9478d806e 0x1e4e01b8a568f1f 0x1b123d4c0371549) (w 0xdc00046c5806e 0xe3601b838c8003 0x219a3d6c0371575 0xdc16e47b7806e)) (q (w 0x49601b812485bb 0x21aa3e5c03710ed 0xdc57347fb806e 0x203601b88649013) (w 0x192a0bac03702e9 0xdc4f6464b806e 0x1c8e01b8722903f 0x290a364c0370d91))) (q (q (w 0xdc3984837806e 0x176e01b85da8e63 0x2cea41cc0371081 0xdc125483b806e) (w 0x131e01b84c68497 0xef2324c0370c91 0xdc1c843bd806e 0x210601b8b128723)) (q (w 0x2ce2426c0371661 0xdc0b4485d806e 0x153e01b854e82d3 0x2da2432c03716d5) (w 0xdc5af4867806e 0x21c601b893090d7 0x14aa43bc03716a9 0xdc5ba452b806e))))) (q (q (q (q (w 0x1cae01b872a9103 0x2ca442c03716b5 0xdc46440b3806e 0x226601b8ab49113) (w 0x21823fec0370ff9 0x1e943924037806e 0x218635b87248f4b 0x118a44ec6ab08c1)) (q (w 0x237c24e48bd918e 0x2114569461f8c3e 0x1dc39e48bf82d6 0x230603c816e8e7b) (w 0x54a38ec71d07bd 0x121c34148c780ca 0x121e2f584818902 0x2bac464c31b0001))) (q (q (w 0x27c035819a91c7 0x66e04183de813f 0x175415f8317017d 0xfcc25984ee817f) (w 0x239e090816c91cb 0x214a474c0d50c05 0xfec479c61d0d86 0x2c433c48f78ffa)) (q (w 0x12c30140b1887e 0x93c12680a9003e 0x187442887fd02da 0x27c05147fd8106) (w 0x424053816a813f 0x21ec31840a781aa 0x16ca47dc17111f3 0x18c438886750e2e)))) (q (q (q (w 0x235438f45b385ea 0x241e2be8568920b 0x1e3a265c6bf0995 0x23741ef490d841e) (w 0x2baa46ec3fb10a6 0xe8c48349138602 0x68e0d183ee8747 0x1282483c4210d19)) (q (w 0xa842f6491b8842 0x1282490c5bd0baa 0x21ec0b646b58d6a 0xb2c4c8469b8d36) (w 0x65427b42cb859a 0x24c62108462832b 0x174249dc0831191 0x287c219437f86fe))) (q (q (w 0xf743118a328867 0x1a6e34d83dc8c47 0x1294254838b0236 0x253e50685a29297) (w 0x20943e986490f61 0x254e388866a904b 0x1c9c3bb49578646 0x22fc3e6495b8f9e)) (q (w 0xf1c516486790ce 0x5f43d3495f8ac6 0x97c53e47a781b2 0x244648885f492c7) (w 0x16521c6c4210719 0x190c10b497d84d6 0x8b402783bf073a 0xb8c16f82410942))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc37e860f0d6e 0x118a171c12f0b4a 0x181c38f46438d56 0x12841cc8b1a8c0f) (w 0xd0c46f84bb0972 0x1c4c38f84f10696 0x108438983290726 0x20c0b843438726)) (q (w 0x5c41ec84628697 0xc6400044b98942 0x1bf6062815289e3 0x17d237fc51f0ba1) (w 0x1c444f847138dc6 0x21324bfc57111bf 0xad23d0c7a1161e 0x103c57d498f8506))) (q (q (w 0x265e20184ee9327 0x2d9a4d7c3fb10a5 0xc643d049b184d6 0x1a64392415d82ba) (w 0x26ce1c984a08f43 0x19744e4c0e91281 0x24142f346b98d72 0x10f402486788bcf)) (q (w 0xef40928a21015a 0x18340b680190d6e 0xddc09087930e4a 0x24da092c80d0dde) (w 0xb8402380190416 0x1c94306879302da 0x1a0a1bbc71f0cc2 0x188a330c46f08e6)))) (q (q (q (w 0xfd4341462380f2 0x132440643f987f2 0x227644e87248993 0xa5449b49058692) (w 0x4240f780170462 0x5bc0858327014e 0x29e17a85e6802f 0x12a2084c5a9103d)) (q (w 0x1c9a085c4a513ce 0x5c19141ef82ee 0xa56389855c802f 0x179e08187f908c1) (w 0x1c4e3e6830b110d 0x18c2443c1770ef9 0xa043c7493793fe 0x182e3058a0493b7))) (q (q (w 0x8e62f782390ac9 0x292416f82ef0bfd 0x183c13b870f02c6 0xb5419142778c62) (w 0x156a4f2c1eb055e 0xeb4592455b8ae2 0x2de05b863293cf 0x2baa319c0d91131)) (q (w 0x6444ef460b8c16 0x270e4e1841493bf 0x26ba4f6c3ad1069 0x36437649af8586) (w 0x27c60798b2c8ddb 0xf824f9c13302a1 0x210c51949f58106 0x248c3f4484384d6))))) (q (q (q (q (w 0x1fa63f587f30fe2 0x27fe0c2817d0ebd 0x117a481c9031029 0x281638a86a9149e) (w 0x24c24c0c25f1301 0xcf40a249318692 0x28261d58568940f 0x15ac4498137118d)) (q (w 0x6144094a1d82e6 0x18b63168a6c9027 0x287e0b9809b1125 0x24ae47f892b0e19) (w 0x222a110c2210ac9 0x1c595488b91f2 0xfbc1e383ec91f3 0x78c5b28a16878f))) (q (q (w 0x1dc501873c83c7 0x9042cd85e48e7b 0x179604683ec8483 0x214a501c61d14ed) (w 0x10ac2544a1788ea 0x103c21589be945b 0x143411d49bf8822 0x28d61f883de8477)) (q (w 0x216a1cfc8eb073d 0x5f4376485b91d6 0x4ee05d813a8ddb 0x179a058c32d0161) (w 0xcb45a645e788a2 0x270e19b89c291d7 0x19622d7c6a70b5d 0xcec4e14a438302)))) (q (q (q (w 0x293e1a084629387 0xfaa512ca2507b9 0x48a1e9c83507a6 0x15c436241239582) (w 0x2b0c09786228d8b 0x188e3a083d1100e 0x294e02b805b0955 0x1ee252bcb570f9d)) (q (w 0x56a52cc75d01b2 0x14e0a3814300a6 0x50e3f5812f0f91 0x51a4d9c12f1365) (w 0x188c3e74a5f80ae 0x15aa311c7ed102e 0x20da536c17302ae 0x20fc2e44a7184d6))) (q (q (w 0x12dc0924a779032 0x29e6306816c824b 0x20e2479c8f302d9 0x67408c4a7f84d6) (w 0x2a0625a87f6833b 0x23b43b683010fb1 0x14e02981548603 0x116a476ca810fd5)) (q (w 0x8ec2b6445b8692 0xebc209423b8ac6 0x2a1607487be9503 0x27ca544c5a912fd) (w 0x148c05f49f3818a 0x3dc164846b08d2 0x2a2e27c813c817f 0x44a430c86109b5)))))) (q (q (q (q (q (w 0x2d8a151c1190546 0x187c0b54aa59582 0x2a9e17987708c3f 0x18343da8a330e69) (w 0x28ce3c9872501d2 0x210a554c20f0721 0x60439a48438302 0x2ad60c0873e955f)) (q (w 0x25f255dcb3d0f71 0x146428b4ac187fa 0x1fd444288188a33 0x215423984c29597) (w 0x15fc11c4ad389de 0x1d340c5875e8473 0x6340c387768317 0x14043e941878316))) (q (q (w 0x27443e0418b8faa 0x2b6e23a87b693a3 0xf7a1f0c69907c1 0x4bc2504ae180f2) (w 0x24442cb4ae78842 0x8d4315839a9223 0x97452e42358782 0x205c48188ba84bb)) (q (w 0x1c943db8a8e8783 0x209c50b88148c57 0x5f43b147ff8ffe 0x24440c2883e8ec7) (w 0x2d843c748bb84be 0xafc0048942942f 0x250e18b82c901e6 0x230c2ea844d067d)))) (q (q (q (w 0xf1c3538117822e 0xc6c16480f303c6 0xc40ea81df0052 0x1e4a226c943004a) (w 0xbd450b48c395aa 0x206a4a1c11b1186 0x250bc7cf0bb6 0x2a3e18d8a5d909a)) (q (w 0x244257dc8311221 0xc6c582c00104be 0x1c06380853107e2 0x113622689ff151d) (w 0x45a380c70109e6 0xc401281e3078e 0xc6c15f802903aa 0xb2448780f30e02))) (q (q (w 0x2416485d51216 0x2a940ca886a8053 0xc639287930c1a 0x29043b28b5d1351) (w 0x1c04392860d0bb6 0x401481670d4e 0x2b5401841178636 0xc6c0008029022e)) (q (w 0xc60b984f68053 0xc9a014cb850052 0x208bc7430302 0x1dc3a541d584be) (w 0xb5432687ad049a 0x46c4a186311186 0x42c25483250326 0xe1c22481730af6))))) (q (q (q (q (w 0x45c19f8a0709ee 0x1c043c881d50002 0x2e1418b80290636 0x13cc20586af0012) (w 0x9c49e402992a6 0xa6014844c822f 0x44a0eac2c11681 0x1ac04e8879019a)) (q (w 0x78c509800a83c7 0xcc2b5881303aa 0x3cc0b988930116 0xd6c01c838883c7) (w 0x78e0f189fe8073 0xb062f689bd0625 0x15aa1adc0310ad5 0x4f42b5840f1566))) (q (q (w 0x102e0bb86888713 0xe9403384bd00c5 0x29a031c0871306 0x19e3d6880d0b1a) (w 0x255a0d8c1b1130d 0x1624084444d8602 0x12f638886c309d6 0x25fa275c6f50ef9)) (q (w 0x1be442b81bb05fe 0x1724333853f0e2a 0x1b3c34f87110e12 0x121457a89d50f12) (w 0x130426284eb08ea 0x16a42ee876f1312 0x2c522c4c7770efa 0x199c29f84df0522)))) (q (q (q (w 0x1a042bc85a90b92 0x1c8c08486f90aee 0x16a4432876f0e2a 0x1214388870909bf) (w 0x16243bb877d08fe 0x1c4425e82ba8af3 0x16a43bb85890af2 0x14f42e442bb8efa)) (q (w 0xc041108768897b 0x5cc0cb872f04ba 0x1d3440484ff09ee 0x12f426f8483087a) (w 0x1c8c08487090ade 0x1dec27587110c62 0x1df42d485dd10ca 0x29c439741098576))) (q (q (w 0xaec27b8173032e 0xefc3c38770832f 0x1cbc3458683081e 0xc9c5388625018e) (w 0x1c9434c866b0ede 0x1c24333848b0906 0x13dc0b985a90e22 0x1d3423e84f307e2)) (q (w 0x1df40cb86f50212 0x2b242b241098576 0x8861c4844c832f 0x126a15dc26b0e8d) (w 0x1bfc233443d9152 0x205c43087ec88fb 0x5ac03a89668907 0x279c244407582de))))))) (q (q (q (q (q (q (w 0x1e4c05684a08913 0x122e39286b70252 0x3643c982d70561 0x132225ec6310cba) (w 0x38425c44c987f6 0x115c1ef44238846 0x137e44283fb0973 0x13ae1f780610345)) (q (w 0x255a2bcc8e90901 0x2441f742ff85fe 0x7ca048c3ad06c6 0xb5c38741f383fe) (w 0x5c20ffc79312ae 0xe2c16d42d7825e 0x1626254841b0956 0x21a44da858b0495))) (q (q (w 0x654396424b8bea 0x1abe3d082a88d13 0x5a237fc42b1295 0x2174464470185e6) (w 0x1d3413586888e87 0x1c4433581ef106e 0x6043d646898062 0x1a243aa476984d6)) (q (w 0x1dde48984f08d13 0x1d7226ec50109b9 0x27ba37fc7a50dfe 0x20c27847878892) (w 0x10443ac874d0dfe 0x1a243b0840f032a 0x1bfe27983f10062 0x1654379825d09e1)))) (q (q (q (w 0xc344ba425d84d6 0x1cb40cc83f104ba 0x1bfc01884f309ee 0x1cac278425d8d12) (w 0x6543bb874c8b2b 0x18c433a85950e5a 0x5cc12e87650d12 0x1c74460425d89ee)) (q (w 0x12cc3c4459580f2 0x13fc5a546898962 0x1ed237fc7150df2 0x9723a6c73500f2) (w 0x140454a476181b2 0xbdc13e82de8eef 0xb5e04182d685ef 0x1d6a2a3c90f0a8d))) (q (q (w 0xde4357475b8ec2 0x258431f834d0cfa 0x1b541c98295042a 0x29e439242158e2a) (w 0x14f629e887086f3 0x58c08e84d30985 0x20c1bc463f8102 0x1fac42087c88cfb)) (q (w 0x1cb23b0c67d0fee 0x2aea396c18102fa 0x1c943068a33054a 0x10842d488088f23) (w 0x4bc17a82de8f4b 0x12ec2bb881e85bf 0x4b41ca84a08977 0x108e0948422872b))))) (q (q (q (q (w 0x1b123d6ca0f0fa5 0x92449b46c582f2 0x1762124c9db0502 0x9b400740bf817e) (w 0x14042ac426d84de 0x11d4407426f8bea 0x1fec3e94559900e 0x51c0ab481f8faa)) (q (w 0x14cc4da479b8f36 0x218603889329083 0x1f543e98b4f0f61 0xffe20083fe90d3) (w 0x22a63e788850f91 0x2432460c2810e1d 0x2040b848c38502 0xd9c0ec852c91d3))) (q (q (w 0x242e176883883b3 0x1c5201ac0350135 0x243e064890d8d52 0xc82489c0491235) (w 0x5dc3b5493792a6 0xc5611e8314927b 0x2abc33889c71279 0xc40c687ba8ce3)) (q (w 0x1b920c6c6710ea6 0xbd44ab493d80e2 0x1ec40c687c51287 0x65453887349297) (w 0x1a542ca4953831a 0x14c406749758c3a 0x177e2ef880c819f 0x255a4c1c0770c91)))) (q (q (q (w 0x19bc191498785da 0x2be4157466f8b92 0x222c3dc49898562 0x92447d49a98f62) (w 0x1dd40bc8806936b 0x6fc12d824e93ab 0x281e0b08a490bfe 0x2022240c6030901)) (q (w 0x1e0a20ec41d088e 0x1eea223c1350272 0x29060c687b5110a 0x1c52538c4731371) (w 0x24543dd4a798df2 0x234c4294915900e 0x25ae4b585a4952b 0x295c3e78b6f1151))) (q (q (w 0x1d4c23b8a4094af 0xcc440c44778f76 0x1d4e21086068663 0x199a557c2b30f71) (w 0x9ba564c7150e16 0xbb45444af98ae2 0xbd42f98822960f 0x1436286850f05da)) (q (w 0x2ba2287c22f0431 0x255a411c7150c12 0x13c2286c7d10a1a 0x1434585c83704be) (w 0x2b262d48ac88a1b 0x23143cb86a71042 0x2c460d981b9036e 0x1ef429481bd15d1)))))) (q (q (q (q (q (w 0x1a94588881d03b6 0x6e40d9850b0a12 0x1a9638a8609036e 0xacc27a81611469) (w 0x14a429381bd0682 0x142c40e89250fde 0x14243de850d02e6 0x1c54304870b0cce)) (q (w 0x6e454b85f5114a 0x20840d988c5036e 0x2b7a293c6a50d4e 0x208429381db0cce) (w 0x1c5438586a7152e 0x6e40d9850b0a12 0xaca0edc8c5036e 0x2b7c0e3864902c2))) (q (q (w 0x1ef438a86090aaa 0x76c000825f0a1a 0x14260db81b90366 0x142e01980f30231) (w 0x1e5c18b88970fa1 0x76c000825f118a 0x19ac28481b90366 0x55a0d9c1b70e22)) (q (w 0x228c19341b7960e 0x76e23a80b28373 0x25f2284c3ff1019 0x204c28645278806) (w 0x9844c141b38366 0x14360c288b084c3 0x10e2294c893010e 0x10f427742b98572)))) (q (q (q (w 0x21c43c83e8887b 0x1d3c0be86e487d3 0x34c1f78071010e 0x155607b8b850176) (w 0x6cc0b982111125 0x1c42aa80d30dca 0x1c406986e48423 0x5cc0a9813c8d4b)) (q (w 0x15c02886a50d4f 0x846108844b0aaa 0x844352c31b0125 0x1b92108c555170a) (w 0x8441f7455580ee 0x1ad609786b48423 0xa543358247064d 0x1d1c28086e50e22))) (q (q (w 0xe2c00987450762 0x28ac49547978aaa 0x84439687970da6 0x34c05d8b8501ee) (w 0x1ad635a88448f2f 0x1a923cbc7971191 0x8445c2879700b6 0x44408a168d4b)) (q (w 0x112418b831b13de 0xfb4207887913fe 0xe94352808701ee 0xec60d982110762) (w 0x21e43cbcafd0dc9 0x1e1435a878b0856 0xec43a7817d062e 0x3dc108838b0d4a))))) (q (q (q (q (w 0x2ec20d80d3170a 0x103c14f42118366 0x1c54354845f0e7a 0x59c18d80010dca) (w 0x3fc0148317022e 0x84405d841b01a6 0x11242a485d681ff 0x103c43c840d150e)) (q (w 0x1aa400983ed08be 0x1b9438a872b00e2 0x6b40d581a90836 0x27c418d80010366) (w 0x2ec06980ff01e6 0x254428140ff8422 0x10e414fc0270a5e 0x2ec07f852f034a))) (q (q (w 0x1cb207fc4950422 0xec64ff8339032a 0x102c45884d70025 0x6140c083b101e6) (w 0xfba07fc0bb01fe 0x1c1d784f70a52 0x144353440b82e6 0x17c0a944d780ae)) (q (w 0x102c21c452980aa 0x201c35a87ce8817 0x175e0c985288a93 0x1a9605d82110871) (w 0x1e4a1f4c1b307d1 0xebc20580d314f6 0x84405d80ff0d4a 0x846321872481ff)))) (q (q (q (w 0xebc0698a7b02d5 0x190e54083888817 0x118c356887b0816 0x106c06982b902ce) (w 0x3fc23280bb0682 0x102e0c888c68573 0x119405d82b90871 0x84445042b981fe)) (q (w 0xbc15c83410836 0x34c05d80ff08ca 0x418c822081ff 0x5cc0c989ef109a) (w 0xf1c0a2844909ee 0xbc4a88101022e 0x3fc05d8105004e 0xcdc20c41018366))) (q (q (w 0xf1c0808117086a 0x2ec082802f004e 0xcdc1c3422181fe 0xae605d843512e6) (w 0x20e2143c287105d 0x117a19bc25504ae 0x20ac40b8475152a 0xc3423a83c08833)) (q (w 0x2bfc2b5866302aa 0x23440ae81731282 0x27144f78286886b 0x10d420c87ff0a02) (w 0x1aac32e86e108be 0x1c94318871f0d86 0x21e422584490e22 0x106c06982b90442)))))))) (q (q (q (q (q (q (q (w 0xf1c080895102ba 0x128c1c5811707e2 0x414013802f07de 0xa7c0d980ff0176) (w 0x2ec082802f005a 0xe2c21e410181fe 0xbc08b83ef07e2 0x40421c402f804e)) (q (w 0x12d401741018176 0x1f3403a8788822f 0x2d7425a84c50fbe 0x1edc22180d10c1a) (w 0x1d640687250f26 0x1e5a110c93d07dd 0x12640698893123a 0x164214fc10108ca))) (q (q (w 0x14cc37480711266 0x1a3c38886e50ade 0xae60d2833d0aca 0x15bc1c582ed0d65) (w 0x1e142b2856d05d6 0x12d430f82e70236 0x1e2c56f82b9115e 0x6ac0d686d31162)) (q (w 0x2bbc0d481a50172 0x2ec20d80d301ea 0x2e608084650932 0x46c17581591549) (w 0x8140da828b0f26 0x14142b28a6f032e 0x1d7424387cc835b 0x2d7408b84c50fbe)))) (q (q (q (w 0x34c3c9880d0f6e 0xae60698549002a 0x18c432e8929155d 0x1d943f3848085cf) (w 0x10663db88630966 0x96c12c8279034d 0x251443f86d704a2 0x126c20c87bb0fc2)) (q (w 0x197402282e70916 0x1b943c986b70c9a 0xc6400087250c62 0x94600a80d30572) (w 0x202c41481171029 0x34c0d6820704a2 0x1eac1f884990896 0x9c1f7838b053e))) (q (q (w 0x3fc05c80fd08ca 0x45e20d81010176 0x1e4c24580450831 0x34c00a802f0dca) (w 0x152418c8b04805f 0xbe1f880d3005e 0x202437485df0b21 0xbc40388110e22)) (q (w 0x23fc29684ff0a62 0xfc424a841b022e 0xfbc1c5829f0f56 0x3fc05c80fd004e) (w 0xbe08084650176 0xcf447f855f0bd1 0x201c4c687b6822f 0xc6444c82c2835b))))) (q (q (q (q (w 0x6b43db8a5d01a6 0x6b45858548835b 0xfbc1c5802f022e 0x3f43d5802707e2) (w 0x3fc20d80d30172 0x119424c80bb148e 0xbe24a829f0202 0x40401780f50a19)) (q (w 0x26dc01789ff0176 0xbe0808465053e 0x15b205cca5312a1 0x9c05c81a1034a) (w 0x2ec0178951075a 0x5ba017c10108ca 0x1c401388b1030a 0x4a05cc0bb01a6))) (q (q (w 0x45e3c1866904c2 0x1c9430680b907dd 0xaca0d6c10108ca 0x946318865d038e) (w 0x1d1440a81830aa9 0x96e4d286e48307 0x24040c18251031a 0x1c1f487210002)) (q (w 0x119407f80d3035a 0xbc08085030856 0x9440bf825a835b 0x408b818301ea) (w 0x120c1c0bb01a6 0xb6c0228293015e 0x1b943c988090b4a 0x6343e089d1002a)))) (q (q (q (w 0x1c5437c87b30f06 0x1f1a002c71f0dc2 0x155c11789610632 0x265a117c2450aba) (w 0x205c09886030986 0xa0411787e50e8e 0x1c4436185a50506 0x1c7c37087150df2)) (q (w 0xc644a0818a845f 0x1b943c98045045e 0x34c00a80f502fe 0x140c47f86310cba) (w 0x6ac1398254802b 0x1400a81a10352 0x1c9430680b90306 0x124405d841b01a6))) (q (q (w 0xe8419f836f0716 0xebc24a88ff0856 0x3fc0178503035a 0xfb2002c1b30202) (w 0x21e4392860d0172 0xebc2158465000a 0x160d98101035a 0x563dc86b50f61)) (q (w 0x5600a86df0c61 0x79a05ccaa50f25 0x5fe01683191202 0x102c0bf856b0171) (w 0x247404383ef00be 0x23c401680fd10be 0x140c05d80ff01a6 0x1264225833b005e)))))) (q (q (q (q (q (w 0x17e002810108ca 0x2e60b985290ad5 0x1c84275838b002a 0x102c433417f811e) (w 0x1441f7418390d6 0x2b8a028c1530a52 0x27540b8849d0492 0x5cc0c68051154a)) (q (w 0x15c4cf40518306 0x1c9430686b700a2 0x1c07e817f0002 0x112c05d841b01a6) (w 0x40400284650932 0x27a2028c0ff005e 0x1e1428087150502 0x1e0c0bfc6a10cd2))) (q (q (w 0x106c02883b913f6 0x119424c833b0176 0x40402f88ff000a 0x14607f802f0a06) (w 0xcec1dc80d30441 0x1408084650932 0x27ec2864183805e 0xcec05d83b90306)) (q (w 0x40400284650932 0x27043ba4183805e 0x19ac48b849b1022 0x27bc39286b70e22) (w 0x1b9403883ef0716 0x26942e982b28353 0x46c03b81a90816 0x197450e87930dca)))) (q (q (q (w 0xc6407e80010c62 0x23fc0288183000e 0x140c19d844b00be 0x106c0698499148e) (w 0x1423280ff0176 0xcfa002c02f0202 0xfa41d2805516fe 0xbe0d98879010e)) (q (w 0x23400981810dc9 0x2ec0698071004e 0x14632283ec8027 0x40423280130346) (w 0x142009c1b3000a 0xee41f740518366 0x15602883ed080e 0x9c07e89930125))) (q (q (w 0x3fc05d801300aa 0x4e002810108ca 0x15b202ac4f30009 0x6840d2805507ca) (w 0x9e00980bb004e 0x18c400081730dbd 0x1b4c3c1811709ee 0x3fc05d80d30342)) (q (w 0x9c00283ed081e 0x17b202ac10108ca 0x95c55680311216 0x56202fc50504aa) (w 0x13dc0b98199130e 0x103c02f821b00de 0x6cc0a284490896 0xb3c2ea8a3e80bf))))) (q (q (q (q (w 0x158412a81b103e6 0x51c02f852d11fe 0xf1c1f789510632 0xfb40a28449081e) (w 0x1cb4193405f8366 0x1c44335840f04be 0x15407a805f0002 0x1254009802707da)) (q (w 0x40423280ff0176 0x5cc52e4013800a 0xfba013c00509ee 0x15626b813d0bae) (w 0x112c02a83190029 0xe2c030840f028a 0x23c390805107da 0x4c00380fd004e))) (q (q (w 0x3fc0808465000a 0x6cc05d841b01a6 0x214c469845c800b 0x5600284668027) (w 0xa1a013c64d0c61 0x1462e485cd0b52 0x262a02ac1b3067d 0x6cc4d6405f8366)) (q (w 0x460d9801080c3 0x2a007c1b3001d 0x6cc27e400b8366 0x1de0d985b080df) (w 0x1042043c1b30b9d 0x6cc4c840938366 0x4060d982ca81ff 0x21e208bc1b3046d)))) (q (q (q (w 0x6cc4df41458366 0x5660d98a9e828f 0xcca0c1c1b307a5 0x6cc13641998366) (w 0x6a60d98b788343 0x3a40f7883d0df5 0x3a429541ab82ee 0x1443641ad8fba)) (q (w 0xcbc4b241b39462 0x1e844fa41e7865a 0x79e53c81e683e7 0x7ce195832903e5) (w 0x1f1a110c0e90421 0xca433241e783ce 0xb1c3ab422f865e 0x6140be87390fc2))) (q (q (w 0x6cc3f142378302 0x1b543ed81ad045e 0x1e7438a81f30d52 0x1f1a0d6c1e70632) (w 0x1ecc4ab82f3062e 0xbcc45a41e7835a 0x1f840c2884c83e7 0xe9c03084a8845f)) (q (w 0x6b418d87b280c3 0x1ce2117c22f0f3a 0x79c395876f032a 0xc6c3ce8237045e) (w 0x5b20d6c1ad0f66 0x35a0f3c07d025a 0x2c0a06bc1ad01aa 0x2a40108375009a))))))) (q (q (q (q (q (q (w 0x136447b88dd11e6 0x860d683fb0106 0x20da054ca0302d5 0x11b2117c26b0302) (w 0x8de28b85a50682 0x27e2124c84b02d9 0x43e53183ad021e 0x152128c3f309dd)) (q (w 0x1d440a0425b8856 0x10ac04942618956 0x42e00684f30216 0x5aa060c42d0181) (w 0x11cc03a426d9156 0x2c422f40758f6e 0x63c0dc899684e7 0x6b418f8508831f))) (q (q (w 0x9a418184b70373 0x1b340ae428784c6 0x1d2a14fc34106c2 0xa5c3a942b9832a) (w 0x7453a42c38522 0x84423980450252 0x108448786e50f26 0xdcc2e342cb835a)) (q (w 0x19e2167c5390a2e 0x126c25080450f52 0x11e423889b9124e 0x1a2216dc1ad0842) (w 0x18341fb81e71492 0x6b439287b70dde 0xca60d68a3c85cf 0xcae158862102d5)))) (q (q (q (w 0x2fa196c9391541 0x80408a40bf8592 0x80606281930b0a 0x1eda0ecc54503b1) (w 0x2242197c89d07ae 0xe1427d4027804e 0x8062c28201007e 0x19d443d8619002d)) (q (w 0x32415b86ad00e6 0x3c42344017835a 0x8260d682088193 0x180a15bc1ad0c01) (w 0x6b431e4333835a 0xd860d686bc867f 0x1e221c2c1ad0d01 0x6b434143a5835a))) (q (q (w 0xf1e0d6862e8773 0x17ea1e9c1ad0bed 0x6b43c643e5835a 0x10460d6889e87d3) (w 0x17aa20cc1ad0dad 0x6b40e4442d835a 0x4760d6811c8393 0x292221ac1ad15e9)) (q (w 0x6b44b34439835a 0x11760d6887c887b 0x4c2232c1ad0985 0x6b430d4131835a) (w 0x121e0d686168903 0x1ff224dc1ad0b65 0x6b41bb449d835a 0x9de0d6827686ef))))) (q (q (q (q (w 0x123a202c1ad0809 0x6b4330448f835a 0xfe60d683f8896f 0x1852092c1ad0249) (w 0x6b41ff44c3835a 0x135e0d68ad287ff 0x2ca210ac1ad0429 0x6b434444d9835a)) (q (w 0x13f60d6857889d7 0x281a284c1ad0c7d 0x52409141ad835a 0x4960bc81248247) (w 0x5a0b2c2d302c9 0xb64126401782f6 0x19d4326816d064a 0x5e639286310c1a))) (q (q (w 0xe240bdc3010e85 0xc96090839085b3 0xb6618b8a8105b1 0x60c2f782ed10b9) (w 0xebc252842b06b6 0x15c09c800105b2 0x12244f7452996e2 0xa6c15082bf0a4a)) (q (w 0x178409c85ed0582 0x23e41f78ab70892 0x14a416c84a5000a 0x2dc402b83af062e) (w 0x21d42f742d98636 0x1294215818312e2 0xb6402e81390632 0x23c00383af0e1a)))) (q (q (q (w 0x1f040c683768893 0x1b240b4827d050a 0x6f40f2881f03d2 0x279c19b8341000e) (w 0xc0408d87210a0a 0x1741c483190892 0x23c1d7870d05b2 0x7961d784ab0272)) (q (w 0x7a656c8a451111 0x27bc226419d833a 0x3420384a512e6 0xebc04781e507d6) (w 0xc6609c8389027e 0x25cc2e887a3066d 0xc0402e800d073e 0x141a19bc13f0272))) (q (q (w 0x1c821cfc0e9117a 0x23c0f282d9066e 0xcde09c8389075e 0xcdc203c5e100ed) (w 0x7941d7808f106a 0xb4401f819c866f 0x25c42f78313035e 0xfac41a8183028a)) (q (w 0x1e1a01fc15d020a 0xd04252803f0676 0x46c1d7808f0e42 0xe24003800d027e) (w 0x79419b83190272 0x1b143dd403f85b2 0x1f043d8876b0f8a 0x129420d8221033b)))))) (q (q (q (q (w 0x1c841a08319007e 0xebc04783eb07e2 0x4fc16c81e502ba 0x4540f4403f8272) (w 0xa840d88a370132 0x12942f682c10896 0x15ec11f85d10b0e 0x26ac1e5818304aa)) (q (w 0xfc4f385690a3e 0xfac39083410712 0xebc04785f902ba 0x4fc09c805d0236) (w 0xb64003800d020a 0xfe1d784ab03ca 0x23e3dd89970e69 0xe6a04cc50513cd))) (q (q (w 0x288c14a86930ae6 0x1f0456687b10666 0x1b8407480e113a2 0x15bc4cd41058e3e) (w 0x1ec451182e10f8a 0x27443e08acd016a 0x18c430781390236 0x2dc409f871f0dc2)) (q (w 0xfc000809905b2 0x14d440287fa816b 0x1f4c43481c70666 0x1c043bd41af9186) (w 0x2d406f81af0faa 0x1b540b68019020a 0x1c9438a87930c1a 0x46c021849107a2)))) (q (q (q (w 0x26401f80010272 0x2d616c8b71027e 0x6ba082c8f916e1 0x1f5403f81c7131e) (w 0x19744da88fb0fa6 0x6c638a86d50c62 0x1dec12c82f70359 0x5840d788250faa)) (q (w 0x11440d880df01ca 0x193430786d5020a 0x2d40c686310e2a 0xb6402183d10132) (w 0x4e408d803f0002 0xe4204ccb71027e 0xe7c56687b112ba 0x34252841b12e6))) (q (q (w 0xd0408d803f0002 0x1c340ae864307de 0xb6402b83af0132 0xe4205acb71027e) (w 0x1dac3d887c505f2 0x1e4a082c001159a 0xfc05a810501d2 0x190c09f81390236)) (q (w 0xebc04c870d02ba 0x2d616c8b7100ae 0x46c1cf841b10dd 0x57432183ef0682) (w 0xebc05a82d90e1a 0x41604c8b7100ae 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,297137347494770285183347638311),(2,14161666199),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,240186967199498103152342990870),(10,118211393142935),(11,3357703786012780707857),(16,259998239437394745123934691360),(19,481917598943272974),(20,136903090692231),(21,14429577351),(23,64080706283422559432220811),(24,1843233),(26,53198971783196262018416775),(27,139096341807136),(28,8560226112736668622983),(31,120410416210059),(32,128103306305670),(40,113648325319804159288877160),(41,65893393982526506971332754),(42,14228750536),(47,1013428127887089814),(48,581898015085780434982102319242),(49,936862535705043083),(51,563003285909757984),(52,1135036308512653446),(55,1139547610761756872),(58,5111707018197713083905046296657942),(59,1139547610627539144),(67,1139547060938899656),(71,106393737087166692446355488),(72,8670956121173276352647),(73,123709286916241),(76,126458535731339),(79,554660008236503444125805297800),(83,68726725247035),(84,32987496529942),(88,28110587807869520008265734),(89,66526963761184),(90,128657558986891),(91,14698078355),(92,1008917926894460961),(95,1121523315238166681),(96,64987621918987124745617555),(99,27447951409),(100,118211594100883),(103,13577853090225319968822),(104,9298140877039728304144),(107,224851805790218),(110,139104932520117),(118,118477903405421912725274630),(124,1121522764475728040),(125,623978001565526999981395148832),(127,98967590625448),(128,1121498023584948377),(129,1540281106246066246),(130,120410415915063),(132,136349911851036),(133,68010157995603360797040779),(135,9298217483321558556807),(139,98967926169768),(142,224852074258438),(143,120410080764061),(145,119859249913883),(146,53332421337117),(152,27202970889757340920266758),(157,8634062628077853401235),(158,10470162465),(161,981897980947316763),(162,116562259992721),(163,70730462468695505940086929),(172,98967590600871),(174,14362787926),(178,8043708236829399711766),(179,14362820694),(180,32989308706842),(181,157232310468630),(182,157232310468622),(183,157232310435854),(184,157231907782670),(186,1288059731944095769),(188,265738769448304654),(189,1135009372960948256),(191,579425458483032206671180611639),(193,1067469673812541582),(195,123155772538913),(196,1585320401323024416),(197,1053968769124950074),(198,12214255649),(199,53332488355857),(202,15100780689),(203,1135036313881780394),(204,15101231311),(205,1504246261309030447),(206,623992510225258228974476722230),(207,91819019944070),(208,810745251450986635),(209,8634058125027579117706),(210,124804368777350),(211,222104838832168),(212,626446022704158281875865084041),(213,47832715681821),(217,15503909071),(219,48362825755855628606054507),(220,3579082727648953532465),(221,194620672491619),(225,13208413748962376736809),(228,31131758528153741401669642),(231,30829527068746484547903494),(234,55315034689386229911437448),(236,1121523315238051975),(237,66526963752992),(238,1040455773166362759),(240,8523413684433464967302),(241,1008920128266493985),(243,1288079526508888075),(246,1040449725449969847),(247,21475319837),(249,172627285393437),(251,126455515504777),(252,1117019716349255887),(254,62870562861605474578579596),(255,32439284269078),(256,4564074523401344310263866176176262),(258,16913375373),(260,32340684347767820887670790),(264,47834259308566),(266,1193230080741448620356065272052773300587347978),(272,47834259308599),(274,1396180211485564950),(275,837765199746654346),(276,1121523315976560841),(279,17),(281,68008940267284168001929271),(282,269898132273184108093777444874),(283,916183835864812461557218558002),(284,139103993348269),(285,1058470170803470504),(288,7708172341677331189938844569395251),(289,1139514620849135674),(292,26390426763278),(293,4021872149856814186534),(296,12986944727638216384544),(301,986406530055766216),(302,123709487775768),(304,986399381552070794),(306,57179973615633),(307,175924612169745),(310,2213875024315052933142),(311,59380809392170),(312,1121530461124231337),(313,56826383301802037027020098710056026118),(315,17833685179344263221166086),(319,119860996235419),(323,307038449551585720255304335409),(325,100067639189650),(326,102266662445202),(330,58830449360938),(332,15385107008019447037972),(335,8523328116590300037175),(337,815239503753166984),(338,1288077325875019790),(339,139104865845460),(340,12322906976431257542726),(347,222652312666118),(348,1135030811692597264),(349,128652524994609),(353,50033618034741),(355,15100747921),(357,30831187478398743689297942),(359,113652235457531251960594505),(363,10551947481162623344662),(364,120410416275595),(365,57495885442114227014381814801655545862),(366,68723436568618),(367,1414199008578461746),(369,262472910368757936162890727470),(371,29319808829436374234169367),(372,123159127375905),(383,224858516815904),(384,138550948626493),(385,37478951172067865624117276),(387,128657893703713),(389,119857237147681),(394,1135011022429913265),(402,32989308600349),(404,26297235985448724523532298),(405,247725469443768342),(406,1040449724912812182),(407,29319698144468330805903375),(408,9298276029017134923869),(409,224851335921670),(412,10470228001),(414,139104932905173),(415,7464233779847474707328816963518536),(417,563008783401017423),(419,9298217483321558614223),(421,1288072927291588630),(424,12027664488512367419398),(425,12027736546106405347334),(426,12027736550504451858438),(429,1277985),(432,37480131907821365445066780),(438,569517102945257196904988704902),(443,264937304471315608136763785234),(444,2147696654),(447,9187577553474702426318),(448,851282596570955932),(449,123159932780577),(450,222656742391880),(451,136905574105288),(452,13892812833),(454,846849518089044367295929499720),(456,32989308600346),(458,1558295504352829451),(460,1558304301049856011),(462,12175328513094859710474),(463,3210102802481504583706),(465,1139539912234213546),(466,213310893555784),(472,1245217),(476,224306009833544),(478,436899196801646618),(480,109417084888105861599985738),(483,216059672625224),(484,129207784546474),(487,1288082823701569558),(489,213856219643910),(493,1504246261309063238),(494,1504246261309063182),(495,1504246261309030414),(496,1932087675817869326),(498,216055242899462),(500,123624987840968476690931730),(508,224306009874511),(511,436895348779548721),(514,29017319088589939268976656),(515,76473745623136726347800776),(517,5792971277609987088523),(520,29017651170518961222123548),(521,120410080518283),(523,981897974974726225),(524,222657211752454),(526,53882311598165),(529,104584702257691367991533587),(532,14942268070955837972498),(534,224854087524358),(537,8486484175187554713800),(538,1837537373954220104),(540,213858702778378),(542,213858971246598),(547,8080493645739030790198),(550,138550948626464),(557,12618036865563303231567),(558,37480722275694266527842348),(559,1540279456911474710),(560,1540279456911376406),(561,1540278906820018198),(562,1837521980522823709),(566,118210788769875),(571,8265069186610876833846),(574,9187577554025263587538),(576,27203745788116975902408719),(577,70730425516595134570651674),(579,111225787635546051230203952),(580,8670987648569691291822),(581,50032745381907),(583,36271058496239748084465688),(585,136904701190297),(586,116009685147786),(588,119861197570246),(589,563016480049397819),(590,15238852620565615075360),(591,1558296054712582170),(592,1558295504352788506),(598,15101173963),(599,119861197529289),(603,1837521980254511180),(604,100948589850123809736286222),(605,68727262109773),(606,274752016553869337),(607,4612154436773059362848),(609,23575750664013640577925126),(611,3579082731498989117472),(612,563003285037121565),(613,123313975794438577060413468),(616,12987070831177366765585),(617,3579060206902842753046),(618,12987052816778052313120),(619,123323420545417065324085277),(620,4612122918723365871656),(621,12765628834750780792858),(622,13356005718149921726543),(623,100948884998028436179181582),(624,708169410360348741612343779360),(625,113259361976353),(626,127008224501961),(627,118211392749703),(628,463920795304517711),(629,1747449987975569480),(630,1585320401323098144),(631,1585320401323032608),(632,1531950),(636,123708950970513),(638,29319734988387194905903110),(641,1917155),(642,1884387),(643,1288077325875019802),(644,240188478356759084248898691087),(645,6789226065828122861703),(646,1008886590141939745),(647,10994750418568285085706),(652,7261360160768925175141195976376392),(653,579421832554398342737652990090),(654,118210990121095),(659,202317388062737),(669,113808983597131),(670,8120893513),(675,9335174024061777281193),(677,1117019716348870822),(679,8121016408),(680,1139539913509396685),(684,9150593986729276547159),(685,1630414673927823402),(693,15033663521),(701,1103511116020621519),(704,1058458625931321514),(706,7932820613957418115208),(708,916185044938224044823510736923),(714,100955858443749603603120145),(716,129207314366603),(727,1135044010731798728),(730,1657393389329047629),(735,138548935098401),(736,138554908508340),(745,8486322008206566809616),(749,68723436544032),(752,120410886234317),(754,936862535235526801),(755,12618554831197564493894),(762,424),(764,8486466158039661658246),(766,37478951172067315868303388),(767,213308745809960),(770,224853617901608),(771,7785300018),(772,3449143),(773,3984933612519854301216),(774,3514655),(775,3547451),(776,1121523314097250473),(782,3383583),(785,4746638510286148794871171936550944),(786,175930249486368),(787,43432856993809),(788,216057524879400),(789,67707889642654075285930006),(790,123159127916625),(792,432),(793,409860005374984217),(794,3186983),(797,17531343052985563827470346),(801,120410415915041),(803,1135035763991093344),(804,463901001410535438),(805,24181431311148993462222862),(806,3547439),(807,203421664428114),(808,3187043),(809,3383607),(811,707150362641645626),(812,43432856961041),(814,3547447),(815,3383611),(817,136354475212833),(818,13208332681418425950255),(819,206716307144807),(820,1035908187906162790),(823,544999333566054432),(824,100065826226209),(826,3547457),(827,3187015),(829,3219787),(830,43433863675930),(831,1135043460975263849),(834,3318099),(835,14462706763836066160646),(838,50583642456090),(839,1116972981198831736),(840,75264192001658714507755542),(842,3383631),(843,111229698818180833809653831),(844,3514703),(845,2951834876848168452110),(846,856725236208822016331158773818),(847,3187027),(848,1053922586415644778),(852,3449175),(853,3514711),(855,481935193277063238),(859,3514715),(860,190771106373687),(864,129757607059595),(867,3514721),(868,32989308665882),(874,3449191),(876,139103993176252),(878,130306826453197),(879,15975668591229441146902),(880,3416427),(881,3481963),(882,2147663886),(883,13577366647034503503951),(885,13355924648406880313355),(886,30239791194126),(887,53332488683552),(888,10551947481162623344672),(890,8389599320),(891,3416435),(892,3449203),(893,1288061931168702486),(894,5903665253401217884300),(895,1022367149031120951),(899,1058459725644292241),(901,3449209),(902,1040449725315760270),(903,3691397142),(904,413),(905,1441271740009513050),(906,420),(908,819754099772031030),(909,9187500967539676381337),(910,12323393359143632035854),(911,416),(913,68727597662268),(914,428),(915,175925820129309),(916,129206643695786),(917,3154378769),(918,10201727009),(920,68726658039856),(921,32039412254177976394047494),(934,927841588460568591),(936,14698496147),(941,123705259122711),(944,76170370343981556345077786),(945,136349643374625),(947,827043686533867342118183862342),(948,8389091345),(953,1121523314298642585),(955,13355924651156800397354),(960,25995004526041467670028294),(961,819735405792378934),(962,837749804301860922),(967,32438948806682),(968,539804123671144482981326094350),(969,2147696662),(970,139104596959389),(972,1540279456911474743),(973,65893393982526506971267210),(975,16979992749),(978,563016480452206679),(979,30239791300633),(980,1504253408134668358),(982,108207347195519275251580986),(983,120410617798861),(987,53332220182560),(997,68726658236496),(1012,916146359718113035518801985586),(1020,981902378725490711),(1021,58830784872486),(1025,123708950945937),(1028,7785431122),(1030,53332488618016),(1039,8634112156669644849190),(1041,5838921766),(1048,11678122033),(1049,1504255607157899334),(1050,113813011112078),(1051,393248),(1052,4026925088),(1053,58830784905258),(1055,1117019166458323040),(1056,1612355194233610278),(1057,43434736042001),(1058,1288079525166710806),(1059,86447346669393527331102742),(1060,120410953367699),(1062,385056),(1063,1008908577555570715),(1064,3383599),(1066,193520556769360),(1067,111838108835818465202454612),(1068,1035947773545725979),(1069,120410617774219),(1070,4026916896),(1072,113812741693455),(1073,563003285842821152),(1074,68727262240860),(1076,886435798775119776134115835951),(1079,129207314825423),(1080,8121024600),(1081,170428262178854),(1083,86446239810705904330080278),(1085,3547423),(1087,11142297321521979711530),(1088,1499233),(1089,21475221536),(1090,53332220174368),(1091,136349911810081),(1093,50031738748942),(1094,1288082825849298958),(1095,166029410254886),(1096,11142315338119512449038),(1097,15033565217),(1098,27649245216),(1100,50031738748950),(1101,2629947),(1102,48384350666774),(1106,3481935),(1107,3383643),(1108,8265069188805604884512),(1110,8264992611671437213754),(1111,1134987379708313724),(1112,1008886590141939808),(1113,837768498281513018),(1115,120410416455834),(1116,3481903),(1117,9150621011624904220705),(1119,10552375365460568571926),(1120,3959873558),(1121,481917599413035034),(1124,1499182),(1125,3383639),(1126,1058460275534569670),(1127,1396148323769171990),(1128,9150593984536427307062),(1130,3416445),(1131,120410953146515),(1132,1414163272303042586),(1133,2213825487468333629454),(1135,68727262249020),(1136,968388282987126926),(1137,175934141857824),(1138,12986944727088460570656),(1139,1288061931168702478),(1140,1288072925882269703),(1141,3210107309380807507974),(1142,9298140911124588765262),(1143,10551947485560669921312),(1146,1612355193964904486),(1149,1745010702),(1150,8670987639222433071242),(1153,1053968771675086944),(1154,463919145969901590),(1155,50583642497050),(1156,118211795427475),(1157,12683968544),(1158,343),(1159,50033685356566),(1160,6979977264),(1161,12765556774403601195019),(1162,916143336960679957706798981179),(1164,139103993151661),(1165,1558295504688332826),(1167,1040445877024596103),(1168,16980582581),(1169,13651072556336153288754),(1174,3039543),(1175,7674750867052342616200),(1176,12618036867212570648598),(1178,138555177107668),(1179,491568),(1180,128107534688406),(1181,12281569295),(1183,1666400589724663858),(1184,170428262178838),(1185,8389091360),(1186,8486511180284925698087),(1187,9150639005139001606187),(1188,1414162722278686746),(1189,138550948839478),(1190,129207784136843),(1191,1666450067412107287),(1193,123707273224246),(1194,129207784038539),(1195,491552),(1196,43433863675926),(1197,11806925115755695177760),(1199,8707921672962785812686),(1201,57179973738528),(1204,8523413693231168536710),(1205,13651631037323959394354),(1206,16980082805),(1207,1139539913509036205),(1208,16980476085),(1210,15237978922789741264913),(1211,1040445326933483655),(1212,1058466323049865370),(1213,139104932765884),(1215,68727262240828),(1216,1657393389530382383),(1218,118211594117267),(1219,1548320),(1220,93702598165046504173453352),(1222,9150566928848098377817),(1226,1058466323049431179),(1227,1585320401322639377),(1228,1914056233065988110),(1230,8264979100320718872634),(1232,129207314784410),(1233,16712106153),(1234,819750799357165583),(1235,1121523315976626377),(1236,8043618185727237685262),(1239,871584747920597216432744775712),(1240,1657393389530521617),(1241,12765628834200420999227),(1242,265742617738952726),(1244,27506161805062804009533446),(1245,127007620407462),(1246,16980541613),(1248,175930249314333),(1249,117112015798429),(1250,1630371791766306890),(1251,123705595469969),(1252,170430141259831),(1253,32039412254177976394006534),(1254,129207314391179),(1255,1139539913509298381),(1256,1053968768856514614),(1257,1657384043413250121),(1259,1657391190574424111),(1260,1657384043480358991),(1261,32439284351002),(1262,1035925232752582790),(1263,7416298266895443984529),(1264,179773641162792),(1265,170430141227058),(1266,792375319070627035314632597536),(1267,1058470171944542347),(1269,139104932765865),(1270,1058466322848489614),(1271,139104597393612),(1273,56826413324833400894414988),(1275,14430126215),(1276,1058466322915647623),(1278,1657393389530579024),(1279,15033630753),(1280,1035946125889749192),(1282,986372986695770134),(1284,1062978718434410635),(1285,15906644173),(1286,14429085719),(1287,1612355193965133894),(1288,136904701657257),(1289,6752269527285920612497),(1290,1040455772629491847),(1292,120410617634973),(1293,11585037213481465954351),(1294,1008909130801438753),(1295,8264934056631018258465),(1296,1558296054712582203),(1298,12323411414224139313166),(1299,14429634631),(1300,1121523315976298665),(1302,120410953392282),(1303,8670956117324985655441),(1305,7600878292671192629274),(1307,1013423729169260689),(1308,9150422813659485626426),(1309,8486488680436583743688),(1312,1008919578443186230),(1313,5301780497),(1315,134704805863570),(1317,203426093613138),(1318,7859263322892843270280),(1319,1540340479806816278),(1320,14697521179),(1322,927841585306673206),(1323,8265105228604317564986),(1324,981884784526180375),(1325,794684),(1326,1425440),(1327,981886983751221391),(1328,819740898048262171),(1330,188022327394323),(1331,3506273),(1332,129207314800794),(1333,8707921672960638042284),(1334,1008909680959914017),(1335,1135036313881641130),(1336,1967619063543171568573044056276998),(1337,1139547610627612876),(1339,13873068562596041228384),(1341,14698496027),(1342,57179973746720),(1343,4026794001),(1345,127008022642823),(1346,1035927976699158551),(1348,68727597785148),(1349,1013423726350532641),(1350,8671005660219421368459),(1351,1499168),(1352,139104932503705),(1353,112443752373287389384835154),(1356,118210789040281),(1357,1630361895557636173),(1358,124806650757288),(1361,18438258805648117498970122),(1362,119859250954267),(1363,927827290380279867),(1364,481918149437284378),(1365,792729752825061391),(1368,175930249535520),(1369,15101198369),(1370,119856431841313),(1371,120410886275274),(1372,129207314858189),(1373,981886985562406939),(1374,927840490828922958),(1375,8486430115490425069607),(1376,202317387915281),(1377,8265123242997524987979),(1378,32038452888361113923944458),(1379,1666395639304904723),(1380,8389599335),(1381,9150593980134220038176),(1383,127008023060630),(1384,1008905284121591904),(1386,963872585039691799),(1387,127008022913159),(1389,544988887064903712),(1390,120410952933523),(1392,1504246261309030417),(1394,139103992914077),(1395,1558295504688332859),(1396,170430141227046),(1397,175925887361056),(1398,21475328025),(1400,1008919572671488015),(1401,1062978719373934731),(1403,1058470171944280203),(1404,68726658228266),(1405,95667176144976),(1407,9150593984536695742522),(1408,129207314800787),(1412,136901345615989),(1414,7504798598752546588746912274677800),(1415,14362001441),(1418,1000367381845491118793814278184),(1419,792729752825872427),(1420,792729751214448679),(1422,21475328047),(1423,162181455118376),(1424,224307486441571),(1425,15100780697),(1427,9334831712004035788945),(1431,7416419864085382987921),(1435,139104932561077),(1439,7563885732483294199953),(1441,9334867740801054752921),(1442,8080601732130087682126),(1444,7859141725703172726934),(1448,13873068562593491091514),(1449,86447494243346117275418638),(1452,8670956114573656211590),(1454,1135026965348057115),(1462,8670987639219748421766),(1464,120410416038027),(1467,55616380669045303061651592),(1469,9334831710354567012497),(1472,27506161805062804009533455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2499505 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe20789a506f1 0x1eec56d85d10f85 0x60c2bd8105027e 0x2d44f385690a3e) (w 0xfac0ae83f10c86 0x15c04c870d07de 0xfc5b8811b00ba 0x2db201fc3af05b2)) (q (w 0xfc0d2803f1602 0x11bc1b040998ea2 0x203442a87a908e6 0x1c4436185f5114a) (w 0x6140ca881a816b 0x6043a541058b7e 0xf0c0584105820a 0x8942e540b186e2))) (q (q (w 0x60e19786e4827f 0x12020d6c22f0e6d 0x6be498834914ca 0xa620d8c3970dd5) (w 0xbbc2db80c304f6 0x18dc1f283c70c52 0x11c56240c3839a 0x7961e985fe839b)) (q (w 0x7a64fc83ad0131 0x896035831102b5 0x9ba11fc2c90229 0xf84392424b8496) (w 0x88c57942598692 0x9be06c832a8447 0x9ba13dc0470985 0x226c19142998502)))) (q (q (q (w 0x10e427542c191b2 0x1b1c0f384d505a3 0x31c1dc42d98c1a 0xf741df880c85c3) (w 0xbde392869907e6 0x741b983d309d5 0x4a424b83db07ba 0xf9407642f983ce)) (q (w 0xb9c23f83a481db 0x1c9430681e70872 0x3d401982a28627 0x10c409a89788547) (w 0x426084877e8633 0x89606282250021 0x1f3a197c3a90955 0x26a013c817004e))) (q (q (w 0x24ba051c0a3079a 0x1ac02a800b06be 0xac04e433780da 0x224a1afc1730066) (w 0xd7e0b9835f09f6 0xd7c1bcc4fb13fd 0x5cc1bc435f82e6 0x44c066833686f3)) (q (w 0x224c01982a30232 0xd7c1bc80f509ea 0x13ec2b5433782e6 0x205219bc173066e) (w 0x6143e7435f830a 0x5cc27b889286f3 0x27fc0ca8338872f 0xc1a19cc3970066))))) (q (q (q (q (w 0x17bc08287310e52 0x45c12b83cb07e2 0x4640fd800b047a 0x147402a80a30546) (w 0x3d408980cd0056 0xcdc2b589ff0672 0xae01881731126 0x273409c81b7060d)) (q (w 0x224c2b5817300ca 0x10c409a84a68147 0x3d4209850c81eb 0x15aa082c56b0056) (w 0x61440d411795ba 0x83c041864a836f 0xfc412b81a10002 0x15401e809d0136))) (q (q (w 0x32c06682e9060e 0xfc1d9805b0752 0x45c28680650172 0x15ac4ff802b02e6) (w 0x4141c583791126 0x55c065831480b7 0x16a04dc0650816 0x5141f5405b8062)) (q (w 0xf3437e8436813b 0xc3c00740b98676 0xf2c20a41058622 0x686066840a822f) (w 0x26c02c810d143d 0x1b0420a87290816 0x1944ff817312be 0x3c428688930ad6)))) (q (q (q (w 0xdf4015805b022e 0x2e202cc03113fe 0x11a420a833b04fe 0x15ac4ff817300b2) (w 0x166018805b06fa 0xfc402c86af060d 0xc4174805b0706 0x2a744af40598682)) (q (w 0x2a4408b8ae50926 0x26c4e182a68137 0xfc41a086af060e 0xac1b5838305d2) (w 0xc44ff856b06fa 0xdf402c811700b6 0x34c46040598062 0x2a640c6837908d6))) (q (q (w 0x16601889ff00b2 0x8fa04dc5a7070d 0xbd40b4867101ee 0x3340b9833d036e) (w 0x27fc0d9812f0ad6 0x12341b988f48173 0x31c12a86b1037a 0xe444388293040e)) (q (w 0x23412b831f0d92 0x20fc00085970b92 0x1b5405c86631176 0x1c4438a86e90e12) (w 0x6cc1af8185025e 0xe0c08381450876 0x11444ff889306f2 0x2e602c83f100b6)))))) (q (q (q (q (q (w 0x103c3968b230279 0x2acc02cc0590172 0x41e04680008173 0x436000831b0319) (w 0x11a402a80bd167d 0x2f607880c51212 0x102c18a8a5f0141 0x2f2050c06500a6)) (q (w 0x314078817313be 0x45c1008892822f 0xd6c078802b02e6 0x11a40668436822f) (w 0x230417680d302b6 0x634097817302d2 0x45c286806506f2 0xe0c449856b0056))) (q (q (w 0x28209ec0b900b6 0x45402982a1020a 0x284c2348437019a 0x16402d817301ee) (w 0x2e428688930ad6 0xec409e802b022e 0x32c182815080b3 0x2861ab805480b7)) (q (w 0x2e618b828b05d5 0x27cc2868137043a 0x5cc0da806b0612 0x15ac4ff80590056) (w 0x16c05c406b9126 0x237a05cc17300b2 0x2a241838a090ade 0x268c33140f78b52)))) (q (q (q (w 0x1704035800f01ee 0x287207bc1b70676 0xc344ff85c1019a 0x12d453b41058ad6) (w 0x28c391838309ca 0x9c2051c5c30b52 0x1c240518663059a 0x287406680550e22)) (q (w 0xc340db80f7020a 0x3c00680b905da 0x27fc2b5813700b6 0x36035817300b2) (w 0x4dc00682e514d9 0x44a006c56b00b2 0x31402d80110076 0x34286813301e2))) (q (q (w 0x27fc02c802b02e6 0x3603588930ad6 0x15400882890181 0x3c406289df0076) (w 0x1b428685850266 0x224c035800d00ca 0xac0b989ff0ad6 0x2c8c545400d80b2)) (q (w 0x32008c1730762 0xa6c0a8400d8062 0x247c1b2851a8057 0x28343464007800e) (w 0x239418940598f26 0x16e38886c31132 0x1ae1d2867706a5 0x20b2051c0810859))))) (q (q (q (q (w 0x2e62d385a90bda 0x215c43985150375 0x1b4423284b30606 0x69c3028685070a) (w 0x9e44a782b08183 0x17240f884d90182 0x1bdc38887090172 0x1214318865d0e3e)) (q (w 0xbb423a880108fe 0x163c2e440b98462 0x3342d681b8819b 0xc9c4ab80b9101a) (w 0x1c44384866b08fe 0x33609487928173 0x3c600d801d0ff5 0x3de025804d0529))) (q (q (w 0x416070845707d1 0x117a08bc6110001 0x1c2c30486a9027e 0x1141e18272826f) (w 0x1bbc3558371003a 0x1c9444e87930dca 0x4f6487862b100e 0x7437780b10f6d)) (q (w 0x117c3c986e5008a 0x1fb423087250d56 0x2c639289050d56 0x2c43f881831029) (w 0x4fe26c89568163 0xdc41c6867709d5 0x1bbc3db86ab0206 0x13412c41038e4a)))) (q (q (q (w 0x116c475807d02da 0x1aa445287a907ee 0x1bbc3db80e710f6 0x241431887150bea) (w 0x10843e6404d8692 0x213c40341518502 0x246c399816c82b7 0x1c9435b860d077a)) (q (w 0x7c607488ce836b 0x1f3c0fdc9c90f75 0x265a100c6310cba 0x8761e984c309d6) (w 0x12dc07080e70665 0x40e08182cb077a 0x8f6074804d0f69 0x202211fc8850fe1))) (q (q (w 0x8f405842718b4e 0x2c411e823e84e7 0x1cfc3b487cc8163 0xf94343423d9022) (w 0x84400e8373047f 0x254c3b5427f921e 0x40c489888a8513 0x1adc3dd87b11576)) (q (w 0xb2c0ad41038e4a 0x183408180e90a0e 0x25a2081c15d0e4a 0x4943b5400b8016) (w 0x3a43fc87bb0f62 0x49655281670f26 0x6ae3dc81ab0ee9 0x12da145cb1f1311))))))) (q (q (q (q (q (q (w 0xbd4554429b820a 0xa8e37888c88543 0xb9640683d5093d 0x1f5c3d884d50625) (w 0xc1639286c711ca 0xcc425a82d90f89 0x18340b6879305ca 0xc143e742d98e4a)) (q (w 0xc3e1638736860b 0x1daa189c2c70eb5 0x84c13b431583de 0x21cc07282f103d6) (w 0x222c160883713b6 0x50c3f987b51132 0xc7e318865d0f92 0x1444198c1b30205))) (q (q (w 0xce60d98166866f 0xd5e3eb86f50fb1 0x2a21adcb231471 0x4521b5caa50602) (w 0x208ac0c501de 0x4bc1b8c31b0cfa 0xe361b887ec86fb 0x1c3c4318279050d)) (q (w 0xfec41b830512ae 0x1f5c3d887cf08fe 0x17fa1cdc8a90f92 0x11c13483af8872) (w 0x222c44c82f105de 0xa04364878f106e 0xf0e09787c30763 0x16e02d848505cd)))) (q (q (q (w 0x2f421b844b00a5 0x14e0c8846909ca 0x27642e28ac71371 0x106c357883308ba) (w 0x98c23584690682 0x1bdc04080d302ce 0x11fc41b86990dd2 0x22644068adb090a)) (q (w 0x1c94388871f1116 0xf0c2ee83fb110a 0x1c9435b82d8817b 0xb4205ec12f017a) (w 0x9ac124818f00e6 0x121406980530e76 0x1d641768aa702ce 0xb040ed80b30656))) (q (q (w 0x1fd43da82810532 0x2a3c1cd812f017a 0x63e1348276817b 0x394445883700fa) (w 0xa04160832b05e2 0x4bc05e87ed0f76 0x14a05eca8f0736 0x1cfc06982d185da)) (q (w 0x1c3c4ab871302ce 0x76c33a826b131a 0x18c441b88850502 0x1f3440788070f72) (w 0x2f654780bd0fd6 0x238c335861d0545 0x1d6c0ca88be8547 0x8bc3068737058e))))) (q (q (q (q (w 0x63a16cc7b10e4a 0x1d344ab883705e2 0x1d6c4a98314831f 0x1f4040818f058e) (w 0x18c444588990cea 0x63e05e8a8f05b2 0xa645538b230eb1 0x4bc0c787b50582)) (q (w 0x63e05e8a8f05b2 0x15bc56081950e7d 0xbd455288110bde 0x1f34471837105da) (w 0x1c4437486310cea 0x2964163873e85b3 0xb643dc8941045e 0x1fac3e686310cba))) (q (q (w 0x225205ec0bd031e 0x6cc57f418f84d6 0x19d4441800085b3 0x6543be42e78636) (w 0x2cc3e743158e92 0xf4419b432b8fae 0xcaa19bca8f017a 0x76c19c42d985b2)) (q (w 0x2f419b880f100e 0xe7c4018aa4866f 0x6cc1a081670842 0x1cdc207808d07da) (w 0x1ec44268001045e 0xce605e8a8f066e 0x6cc0b388ef0511 0x18c44ab887b05e6)))) (q (q (q (w 0xcdc54780bd0672 0x59c0ca81aa8513 0x1f34117873f0366 0x2f454783370512) (w 0xccc59085a4817b 0x2c7412680e705aa 0x4578825f0696 0x61458785110636)) (q (w 0x18c443d864d0cea 0x3a446041ab801a 0x6ac19bc18d0513 0x1bdc21189b3072a) (w 0x1c7c43d86ab0d6e 0x56c21086310e4a 0x2c3c17483790706 0x6ae05e800d030a))) (q (q (w 0xce639b82c70ea9 0x6ec3d2841d099d 0xf4c19986bb0da2 0x416b80e70737) (w 0x108c4d983950636 0x21ec28884e30e92 0x12841df86ab0c62 0x241c21087250d6e)) (q (w 0xe56097800d161e 0xe7e44389c70ec5 0xdcc00e847100d5 0xd2c108890f02e2) (w 0x12841df863110f6 0x241c21087250d6e 0x2244027839a80d7 0x58407380e1049a)))))) (q (q (q (q (q (w 0xc6c000825f00d6 0x12841df8395073e 0x1c94483864d0d6e 0x10840bb81850c62) (w 0x5f40d58339025e 0x2f40068b0f0302 0x271c3ae43958a22 0x5f41ca830b156a)) (q (w 0xce2185c1ab017a 0x3a40be81811182 0xc2c0c6800d161e 0x272a0bec0bd0356) (w 0x384448824d009e 0x97c035816101ce 0x128418d83bf0002 0x1c94483864d0d6e))) (q (q (w 0x2c3c21085110c62 0x198c1bc83d1001a 0x23452783ee80d7 0x196c000838b0d56) (w 0x1ae44a089b50942 0x1084035818d01d2 0xde41c1889302b6 0x2f40068185161e)) (q (w 0xc405e406b82fa 0x16c44c406b80d6 0x1eec46880b280b7 0x32e065840a817b) (w 0x5f61f984c509dd 0x85c0d5c2b70c81 0x21ec34c85948617 0x262219cc6310e4a)))) (q (q (q (w 0xe5631c8b15125a 0x11a421889cd0f05 0x250c3fb439b9506 0x273403084aa873f) (w 0xe54056842880c3 0x30414885a30562 0x9a422e89d90b8a 0x1ba432e86f704c6)) (q (w 0x20dc4ab848508fe 0x18c438f880d15b6 0x1f5c426832b0e22 0x2a3c3d887cf07f6) (w 0x1ac24885110bba 0x31a056c7c90a9a 0x20dc33584350c4a 0x2214388880d090a))) (q (q (w 0x1f3c1fd80ad0fb2 0x255a056c7c90fae 0x9a437b8b0d05de 0xa0441b871f04c6) (w 0x27841aa40c18f86 0xd8417b87a90102 0x9a44ab81ef05de 0x20dc335869904c6)) (q (w 0x1c9456d848508fe 0xfec442880d0e22 0x12442888a8f0182 0x1774056806b0a9a) (w 0xcb45a280608523 0x6f406987711506 0x197c439894103e6 0x215a196c2810ca6))))) (q (q (q (q (w 0x262432a86f712da 0x194431a869f0376 0x9a417682ef0bfe 0x19ac193832304c6) (w 0x2cc0b3847f065a 0xc6c3da828103b6 0xa443fa884d0002 0x1ac2a684910a22)) (q (w 0x250c4174291815a 0xa04177828a865b 0x98c134894b12ae 0x213431888370cba) (w 0xa440568511151e 0xbbc134828a8523 0xd5641b828b85e2 0xe56140884d0646))) (q (q (w 0x197454783cb8f76 0xa4438886310cd6 0x12da056c511015a 0x204361842d02fa) (w 0x1b940c187110f26 0x1f404082768307 0x20dc372826304d2 0xf364bb80988523)) (q (w 0x4da1eac3ad14ba 0xf34000413781d2 0x1ac1ea80ac879b 0xf560de888e815b) (w 0x7b604381ed09e5 0x7b403489cd02f5 0x1d44252842b15ae 0x152a0bdc06b015a)))) (q (q (q (w 0x2b5c5ac81a5033e 0x1ac0bd83b311ae 0x1cac1878ad482f7 0xc6c00087c912b2) (w 0x5e20bdc0ad02f6 0x24ec18d800104be 0x654553417982f6 0x4395885d0e76)) (q (w 0x2b40bd81790636 0x3042ee832c82f3 0x12544dd40c18fae 0x12a402f80870766) (w 0x17e2798a2d0956 0x46c08586270e6d 0x5042518984810f 0x8cc02f808704c2))) (q (q (w 0x10ec049408789ee 0x1a8c27a81bb10ae 0x31c39b82330da2 0x16a437c82fd0602) (w 0x1c544ab8837045e 0x1f243d880870fb2 0x30403580ad0922 0x1144288854d02f2)) (q (w 0x1dac1798956810f 0x189c163872e8217 0xb0414c82f304ba 0xa6412e417b8216) (w 0xb020cfc9530326 0x67c0bd87b5154e 0x17e02f84f70236 0xc0409082c11295)))))))) (q (q (q (q (q (q (q (w 0x10c4034417b8212 0x34c235836708d2 0x5ec4a989cd1182 0x21c02f806b015a) (w 0x17e0bc806b015a 0xde1638a39006d 0x524043c2830901 0x11343c986e50e1e)) (q (w 0x3a45218737006e 0x5ee24887c90f62 0x7fa0cfc9530215 0x9760cf81ed81d2) (w 0x30402f816702f6 0x1ac2a681790a22 0x1c4124405f815a 0x46c4bb883107de))) (q (q (w 0x264255840f06ca 0x2b402f83ad03d2 0x11c4194405f80d6 0x12a420d821108be) (w 0xd2c08d812b024e 0x2b639286ab0c1a 0x2b408d83f51449 0x1c9434c860d0696)) (q (w 0x14fc22a8870815b 0xb540dd81d10b4a 0xadc19086cf0c72 0x83405680e101ce) (w 0x2bc412f824d049e 0x1be4326831b0002 0x1c4438a86310cd6 0x1ac2a685110556)))) (q (q (q (w 0x343318379161e 0xcdc02f82e9030a 0x17c0068379161e 0x3060198a4c815b) (w 0x21bc04c8ab7000a 0x5cc03580ad075a 0x17c44989ff001a 0x203202fc05f0062)) (q (w 0x2b63e487cf07f6 0x34c1e788c10ed5 0x5e6392860d08d6 0x4e4254832f04b5) (w 0x7ca0e8c68f0377 0x1f5c3e1877d0502 0x2254428824c841b 0x1fd44a3808304be))) (q (q (w 0xd740e8424d8002 0x774234846b0862 0xa4406980e902ce 0x1f5c3e1824d041a) (w 0x18c430785030fea 0x119417d80c683a3 0x12ac03283b6849b 0x64432b83bb02ae)) (q (w 0x774126876d06c2 0x1cdc13482ed09b2 0xc8c57f84430002 0x13544d7818f106e) (w 0x1f3c45480ad109a 0x19ac28184910f92 0xb820abc7110d86 0x74c2c1800f051e))))) (q (q (q (q (w 0x10ac12a8055054e 0x98425584a500ba 0xf7c3d4838b00e2 0x5e41a0835d1066) (w 0x110c1fd87250d32 0x95c38886c30312 0x1a5c3d4405d910a 0x5241b04179878a)) (q (w 0x110c24885dd00ba 0x1c4444286c30312 0x524558836080bb 0x40bc805d089a) (w 0x11d4426889502ce 0x13540c488850886 0x19ac281806b0922 0x1a6438886e90d86))) (q (q (w 0xa2a02ec05f0e4a 0x213452d83270502 0x1c44335805d0f6a 0xf2c28887150c12) (w 0x19ac30481d102ae 0x144454787110e2a 0x2c3a02ec05f00d6 0x55e0068379066e)) (q (w 0x4041825f004d 0xba40c281570636 0x118a02ec05f00ba 0x1a2c20d847306a6) (w 0x46c21684a9140a 0x7c428382a50036 0x183440c87c301d2 0x1c5430487250d56)))) (q (q (q (w 0x11d409b80bc8323 0xb640c881fb0e2a 0x59c38a8609151e 0x140c035851103f2) (w 0x2f602e83d100be 0x2244176815f1551 0x31409a825f02aa 0x78c18d850d0002)) (q (w 0xc1c31881570c9a 0x5cc4ff83790ad6 0x17401f805f017a 0xbb4554405d80d6) (w 0x1c4433581ee817b 0x556072816e826f 0x28e37280a30f25 0x28c07280df0665))) (q (q (w 0x1e425c86588323 0x1c9434c87c90e6e 0x20c2ed87f680f3 0x2a3c018805c83a3) (w 0x1e4c04387c883a7 0x524460870f0dca 0x51a0f7c75b010f 0x59c39b84f31416)) (q (w 0x1ba43e4817b1582 0x18c4307820d0e22 0xbb42f7856f03a6 0x1ac02e805f12ae) (w 0xa44189872e828f 0x2a9c179810b1582 0xbb42f7856f028e 0x74c38886e912ae)))))) (q (q (q (q (q (w 0x64c0f7410b80ba 0x124427b810b12a6 0x42e0e9805d00d6 0x1d6a0a3c3010645) (w 0x51c4a980871646 0x1244388866b0216 0x1ae0e9805d00d6 0x1743eb80370359)) (q (w 0x140c03581f902ce 0x7e40b3825d00be 0x17c0e9806b0a06 0x254c226403780ba) (w 0x42e0e9803700ba 0x1f5c3ea8a890fb1 0x4260848301026e 0x59c02e835b06ad))) (q (q (w 0x424281806b03f2 0x3a40ff805f006e 0x140c0fc81670216 0x130a01bc05f00d6) (w 0xda035c045015e 0x1cb201bc05d0062 0x1760b98b2309f2 0x1f343e4869d0f9d)) (q (w 0x42e24188068213 0x1dd20a3c2f30649 0x236409b8aa700b6 0x2a94084895b041a) (w 0x1adc388866b0556 0x16e318860f0e4a 0x70c387822b0bf9 0xc1441b83230eee)))) (q (q (q (w 0x1f5c3ea87d30316 0x19ac15587cd0f92 0x1b8438a86d50e22 0x16c0a480370e3e) (w 0x42618f87ea80b7 0x18141c2846504a1 0x16220bdc2fb034e 0x16b414341938236)) (q (w 0x20dc1918b5108fe 0x19ac38481a78656 0x1f5c3e787cd0e22 0x1f0a0e9c5dd006e) (w 0xcfa0f7c84d1192 0x62426a847f07f6 0xc6c3df87b51482 0x17740f7884d0002))) (q (q (w 0xdc38886e90d86 0x7e61e1880e83df 0x276a0fdc43d0bfd 0x7ac0fd816d1556) (w 0xbbc17881bd003e 0xc8c157825703fe 0xa044268001106e 0x1c4433581ef003f)) (q (w 0x1c5430487250c1a 0x8ac4f28ac483d7 0x29dc4ed88370b5a 0x79c000831b0f76) (w 0x56c40c87ed09c2 0x1c2433581eb100e 0x1824392860d0e22 0x6d20f3c0370e2a))))) (q (q (q (q (w 0x220c10b41b581c2 0x11c17882b70c82 0x1f0c4ed816901be 0x4bc44580191102) (w 0x1c44335880f108e 0x14620f5c7250c1a 0x12c42ce859b059e 0x11c51084a10f1e)) (q (w 0x1adc38887090092 0x12638a86d50e4a 0x122c309867b0739 0x12442684c3010a) (w 0xef40c78019036a 0x2aec299888b1132 0xdc38887bf0f72 0x19ac0f58881003e))) (q (q (w 0x1824392860d0e22 0x1cca00fc3d10e2a 0x241c57380e1077e 0x9a40e640498032) (w 0x276c42685ad04c6 0x2a3c3dd8a77106e 0x201c0ad88191116 0x1c4438481e7003e)) (q (w 0x7e0e9854d006e 0x10f4042c07d02d9 0x255c17785ff0872 0xa44131826901ca) (w 0x418d87c3106e 0x18343eb87f5109a 0xc6c3e141b58e4a 0x15b453d820713b6)))) (q (q (q (w 0x1f5c0da8489075a 0x121419f41b58a0a 0x2b444286e908fe 0x17743e483fb0e22) (w 0x1f4c00f81b50a9a 0xfc451741cd806e 0x1ba40c785910e6e 0xeb42b1856f0e22)) (q (w 0x1f4c29981cd0912 0xdc00f81b50a0a 0x39417781ce839b 0xc8c157826304d2) (w 0x1efc14088370522 0x1824388866b0fe2 0x11fc19f41cf8e2a 0xfec442818909aa))) (q (q (w 0x6e41ff833e83a7 0x2cc177847f090a 0xc6c0e788370646 0x15342ee884d0002) (w 0x1ba4335801f036a 0x6e601b81cd0e22 0x7ae282831b0911 0x276c0f7c11b14d1)) (q (w 0xfc40f4420d8f7e 0x83429981e98b22 0x15b42b7820703d6 0x1ba40dc83ad0ac6) (w 0x6d428281cd0e22 0x9620dcc037003e 0x106c1c5821102c6 0xd2408d84a90956))))))) (q (q (q (q (q (q (w 0x15bc1fc8590839b 0x16ac17685f1018e 0x20dc19185a70b5a 0x205429987ed14ee) (w 0x1ba4335801f036a 0xdc0dc87110e12 0x158c2b781e883d7 0x14cc37481eb075a)) (q (w 0x6d40dc88150e22 0x7e00f80370a0a 0x1ec20dac1f90fad 0x16e00f85dd00b6) (w 0xee406184390145 0x145c54d834d074a 0x140413182690362 0x210441b847f0a66))) (q (q (w 0x79c4428189039e 0x4240da84d500b6 0x1c443618a8f109a 0x1c7c37087150daa) (w 0x1f3202dc037003e 0x1c2433587d7034e 0x99c13b41098e22 0x276c10582130986)) (q (w 0x222c07280df1186 0x20ac42387c3025e 0x1834388866b101e 0x122c26141a78e4a) (w 0x68c1f780430716 0x10e03883d1048a 0x283c078834114ba 0x1efc3dc89d11352)))) (q (q (q (w 0x63c38a86d50f82 0x22042ee8109034e 0x7c388805b07a2 0x84c26141a3806e) (w 0x2e40fd89db02da 0x2cc17780e501be 0xc8c158826304d2 0x68c1408837109a)) (q (w 0x220408481a7031e 0x19ac2ee805b07a2 0x1824392860d0e22 0x16e01b801f0e2a) (w 0x122c1e9841f0749 0x6c44d983451536 0x1adc3f6810b1586 0x42640b88070e4a))) (q (q (w 0x15d417782850391 0x275c42e8a1b00f6 0x411780428217 0xd0401181090216) (w 0x2054507888b1082 0x56c40b87cf1032 0x1ba402d8903100e 0x183c38a86d50e22)) (q (w 0x7c38f86e10c62 0x5ec1b04043806e 0xc8c0e1847f04c6 0x22a426a8a9b106e) (w 0x62c3e480ad0f62 0x19ac3eb87d50fa6 0x1c5436a87110d86 0x13340c886be80b7))))) (q (q (q (q (w 0x110c09b81b11536 0x2b2c3e185010312 0x1b0c413882b0fea 0x8c06140ad8e22) (w 0x6c454d826304d2 0xfec0c48911141e 0x1ed44e8884109aa 0x1b8438886c30f82)) (q (w 0x30e38a86d50a66 0x34c05c8501046d 0xac4059c0b302ce 0x14cc061828103b6) (w 0x213402d80ad039e 0x1b5430485dd151e 0x1c7c37087150df2 0x10c2488037003e))) (q (q (w 0xa5c4f0835080b7 0x2d44242802304c6 0x70c41b832303b6 0x1ec419587ad1082) (w 0x1f5c3ea87d30316 0x1b5438887090cd6 0xe844f740ad8e2a 0x16942d3841b094a)) (q (w 0x1f0c28082810b42 0x1c5437c88271056 0x19ac1ca87be8173 0x30e38a86090e22) (w 0x10ec2428a9b0f01 0x5143db8adb101a 0x8d2084c3d107e2 0x70414a82ef00f6)))) (q (q (q (w 0x4242f28a5c8217 0x210450783410046 0x1b843e0873513a2 0x30c388818f0e3e) (w 0x8e01b87150daa 0xa040ed80b303fd 0x2e406185330046 0x16c1e88881015a)) (q (w 0x7c38a86f90daa 0x2c5a011c043006e 0x42cb855d04ae 0x1fb442683d707b2) (w 0x16e03887110dd2 0x275c107810b10b9 0x59a056c7110dd2 0xc6c23587bb0a0e))) (q (q (w 0x16c1e880ad0002 0x5b41a081bd01a6 0x283c420883f0f26 0x1f3c40c88150326) (w 0x12440118903102e 0x1b5437c86e10086 0x1c9438a871f0c1a 0xeba00fc037003e)) (q (w 0xbbc178804713ca 0x20dc3e283231292 0x2d745a988991102 0x1834388866b1022) (w 0x183c38a86090e4a 0x90416f40238c62 0x19b432f88a711aa 0x1e12021c2f50cd6)))))) (q (q (q (q (q (w 0x16e01f83190122 0x1f64056cac90fa5 0x24403440b38fae 0x2c041a38489007e) (w 0x1ba40e987f70046 0x20a441787110d86 0x250c059854d0a0a 0x8e00f80370166)) (q (w 0x16a429982f50cdd 0x1f3c40c88151036 0x8e00f80370046 0x169402880d308d9) (w 0x22043e282810e1e 0x140433f8a0f0682 0x1c24414882f105a 0x1c5437c86d50e22))) (q (q (w 0x15c44e9843480a3 0x2ac4028409185fe 0xdc05987110cd6 0x206a011c023003e) (w 0x7c01187cf1286 0x8bc3938314803f 0x7c388866b0fae 0xbb44b68b508047)) (q (w 0xdc388870912ae 0x8bc0ca874480a3 0x169c33340b38ef2 0x1c4438480b30bda) (w 0xc2a059c2f305da 0x8ac0238019050a 0x1bec47381f3048e 0x183c392860d028e)))) (q (q (q (w 0x2cc4ab40b98c62 0x14400f80370046 0xc0411782b88047 0x1c44335801f0646) (w 0x250c3eb401f8046 0x8c4a180ac8047 0xdda00fc01f006e 0x1e4c36480ab04fa)) (q (w 0x1461c583ee8047 0x2b61fd82f90311 0x152059c40304c9 0x9da061c14511c2) (w 0x20dc03e826904c6 0x16625a80588213 0x1c3c37280af0901 0x24c407382da815f))) (q (q (w 0x183427483490846 0x1c9435b86ab0d32 0x17e404688fc8217 0x78c449800d151a) (w 0x3c40738170811b 0xa1426786bb07a6 0x248c1cc87a5083a 0xba404688171206)) (q (w 0x246c1c583bf0216 0x241c30686b70df2 0x5dc0ab87250e2a 0x1f3c01b835f0a0a) (w 0x2c3c21081850cc6 0xe0c0ad801f001a 0x7c018801f030a 0x2c3c23c853c811b))))) (q (q (q (q (w 0x110c2a7410b801a 0x42c2da849b0822 0x42e29987110dd2 0x51402a80390a19) (w 0x46452680c50406 0xec01f80050226 0x12ac56882e90742 0x12a45a18b27039a)) (q (w 0x27fc0068b0f02e6 0xe608d88930ad6 0x14145448347060d 0x42c17481b7001a) (w 0x5dc01c81b705ea 0x614331835f0922 0x18341a588c88073 0x4e4019850c8217))) (q (q (w 0x12ac3a884a5149a 0x58412c838b156e 0x5cc0ab810b01a6 0x224c2b589ff0e4a) (w 0x1fb404687cf0072 0x2c3c01b835f030a 0x1432085c01f001a 0xb1411240c18182)) (q (w 0x6a40778b430222 0x78c2868135018a 0x224c2b589ff02e6 0x6dc0858157007e) (w 0x23aa085c01f011a 0x23a4231807d08f2 0x4461a48171120a 0xe2c2a98567060d)))) (q (q (q (w 0x15bc088816104b2 0x16a439185e3078a 0x1c5c0068b0f0a0a 0x1c94355860d0e22) (w 0xbd41c8820706be 0x143458086468223 0x55c2d481e30bc6 0xbd42ee87110e2e)) (q (w 0x42c08882e9007e 0x6143e786630072 0xe6046801f006e 0x7e01c8031003d) (w 0x17b201cc5bb00a9 0x8e407f408d930e 0x12642be851f0aca 0x2342de85bb00aa))) (q (q (w 0x23600f85450a86 0x165c131846f08b9 0x1edc27784d313b2 0x28cc100814302c6) (w 0x1b0c316831b0f22 0x59c57d87110dd2 0x17743168531011a 0xbb436c408d8a9a)) (q (w 0x154088c9570217 0x2342e885bb09ca 0x2b4043408d803e 0x1edc3a6814302c6) (w 0x80409287911466 0x183434c88310636 0x1c4439288370d86 0x21e316808d02ce))))))))) (q (q (q (q (q (q (q (q (w 0x1cd43da89750dd1 0x1abc39d408d819e 0x165c13582bb0e7e 0x592067c7110dd2) (w 0x1edc067807908ae 0xc6c13b808c819f 0x4bc34d807d0102 0x1cdc39f873b0726)) (q (w 0x20c413482630576 0x33c0b38a7d0166 0xaa439d408d8a62 0x8bc34c82bb0e7e) (w 0x12641a08725106e 0x211408283b88167 0x1e439f873b11ca 0x183434c846f08e6))) (q (q (w 0x1c943db822f0d86 0x16ec05981670e22 0x21c311808d0ba2 0x210a03cc01f0c5a) (w 0x56c3a0881b05ea 0x2b82043c7cf0fda 0x1a6447680d108ae 0x1c943db880d00ea)) (q (w 0x23b42ca80d080eb 0x1c94406860d0d32 0x1e4043807502ce 0xb443ac40758c5a) (w 0x18cc0b480d30ee2 0x50c03cc899026e 0x21e20b83fb0f92 0x27a046c25f0491)))) (q (q (q (w 0x2af404680710f3e 0x15141f883fb0286 0x10403a801f0002 0x37405f831b15ae) (w 0x7c03a808714aa 0x2360ad838c8083 0xa4444580190211 0x201c046809f8f76)) (q (w 0x10602087cf0fda 0x418d83fb0205 0x2ce2888417109a 0x1fb40ad83710401) (w 0x10602081670166 0x13f41e984eb09d9 0x1874363884501aa 0x19ac339807b00fe))) (q (q (w 0x1f240a187590492 0xfec200825f1106 0x2fc20b831b0002 0x1541dd808d003e) (w 0x1042e885bb09ca 0x21c52a408d803e 0x1fb404f8806810f 0x234043809f8f9e)) (q (w 0xb243af408780ea 0x21dc06d85d90166 0x1c94306831b0002 0x24543e7408d82ce) (w 0x1be42e880b30b4e 0x21c04681670e2a 0x1d52020c01f0082 0x90c06980d900a6))))) (q (q (q (q (w 0x1a644ce82f902d6 0x22a4392880d0c1a 0x1332043c7cd0f62 0x58c046c6bf05ee) (w 0x203414881910886 0x2aec095812f0f6e 0x86c07f40b38246 0x95408487c112e2)) (q (w 0x15bc20d85231366 0x95c2c8846908d6 0x1adc038808101a6 0x222c44c89110dd2) (w 0x151429887110e4a 0x34c0298a58817f 0x5a4148877505da 0x2cc05f87b9026e))) (q (q (w 0x2a3c2ee8545010e 0x255c085850280a7 0x21e54780871452 0x3b423480a5148d) (w 0x42427e845101a6 0x18340b6807d0102 0x2cc39287b70f26 0x16ec02a83bb010e)) (q (w 0x13942ee80530ba2 0x7c03a8041151e 0x50c03c87b480a7 0x2a3c02987eb0f92) (w 0x2a3c04f831d00ea 0x1ec4056850680a7 0x2e0444540758f9a 0x18343dc842315ce)))) (q (q (q (w 0x1e639286b70d56 0x1d403c80b30a0d 0x1a6430687110d86 0x1edc239846f0e4a) (w 0x1e608187ea80eb 0x59c03c8075013d 0x17740208a8f00a6 0x10c47140418a22)) (q (w 0x1f243fb88ed05ea 0x14e20b83fb0087 0x201c40d82f50545 0xc9a03ac7cf0fda) (w 0xb9c365407984d2 0x1f343ec84b509de 0x12fc1ba8434810f 0x412f849d0336))) (q (q (w 0x1a5436384ef0636 0xbd4471866b0ce6 0x21e043837d1022 0x14c04380430fd5) (w 0xa0416f404380ea 0xfec30787c90fee 0x14e52a84170c62 0x1d63e688630fb1)) (q (w 0x20443e28b5d0761 0x27c02980751286 0x1f22020c0410086 0x27f43b3404387f6) (w 0x19ec1e3837306f6 0x21e040815480a7 0x1b2c43d871d02dd 0x2c6205fc6c30d2a)))))) (q (q (q (q (q (w 0x20dc4a482af04ae 0x1d843e280010502 0x222c097807100b2 0x18c430787150c12) (w 0xcf41b7843280b3 0x34c06c8469091e 0x110c03a879302ce 0x2b447281890a0e)) (q (w 0x1f243d888a90086 0x1c4436185c30f9a 0x2b639286990c1a 0xf6c052836f1371) (w 0x11a41a084370866 0x12c41fd833d08d6 0x1c9435b869905ca 0x34c00f8059025e))) (q (q (w 0x16644c888b0032 0xbbc178804703c9 0x1e446c89db01be 0x4bc00c80590f6a) (w 0x1c4433588991116 0x5b202cc6310c1e 0x1ee404381090166 0x18344a184170fd6)) (q (w 0x29c43da40b38e4a 0x246c058846f01c2 0x16400c816701d2 0x2cc44c888b025e) (w 0x7c39286b7015a 0x2a3c04f8a8f0082 0x17bc2c18abc80b3 0x4e4197409f966e)))) (q (q (q (w 0x13625b804c815b 0x1c9434c84df0dc9 0xfec26b80b48163 0x2ce1a487110d86) (w 0xccc059817d0099 0x2994058808100fa 0x1aac38886c30692 0x12dc009404d8e4a)) (q (w 0x49c0b1842d0652 0x1e4a009c07d0102 0xfcc26b4081815e 0x1f40d7833311d6) (w 0x21c2398a650422 0xd2407482a50a0e 0x1f4c3e487b104e6 0x1aac30687110d86))) (q (q (w 0x250c41640af8e4a 0x10b404283328167 0x60c25b8a6501ce 0x1f14139834902fa) (w 0x1c4436182890f7e 0x21639286ab0c1a 0x34c0de841b0d21 0xd74567852d08ce)) (q (w 0x90c1c040b58a86 0x25ec2bf85d51346 0x33e02a806f0b76 0x1e14129803501fd) (w 0x24640a0814f0296 0x88c4b885690ea2 0x15f41d389a10db2 0x13fc28180b5019e))))) (q (q (q (q (w 0x33e2a880ce806b 0x12ac21883a90f09 0x9e44c440d18952 0x10e41f285ff0c6e) (w 0x5b43c9807d01be 0x33c03b80d10236 0x98c01a81dd134e 0x1e4043883704ae)) (q (w 0x19ac30686090002 0x1c9438a884d0e6e 0x1ec402183390e22 0x144402c8a8f0f92) (w 0x5341c04035803e 0x10ac227857f0baa 0x1bc2dd897b145a 0x15444d3806f80aa))) (q (q (w 0x2a609080a880fb 0x2dc0d281d91539 0x1dac1cd89cd15ca 0x2484281854d0172) (w 0xc44530802281a3 0x1dc2c185ef05da 0x28a44d387c10e32 0x449080d100fa)) (q (w 0x1c4444a884d04d2 0x106c23e40d1803e 0x13fc2d085a50b4e 0x424216816c81ab) (w 0x36e392860d010e 0x62422184cd0d7e 0x269c03b83bb110a 0x1c4436185dd0922)))) (q (q (q (w 0x1be414080d5026e 0xc4404f40dd8e2a 0x28a44d38abd00ee 0x27c2de8794813f) (w 0x3743b8884d0002 0x4dc14080d500fa 0xd438a86f901a2 0xd600f8059151e)) (q (w 0x4c2cf84ff02f1 0x20cc22b84530f26 0x169c2dd8ab70716 0x124c5488719137a) (w 0x11dc23780b10312 0x1ed43d88a4114aa 0x1a6438886e90d86 0x59c38a86f90e4a))) (q (q (w 0x22cc5bd876c8027 0x124c54887370a12 0x1f2452b86590312 0x7c08d87110d86) (w 0xa9428381ff02ce 0x1c94306801301d2 0x16400f803502ce 0x144c42b4013951e)) (q (w 0x11743d486a313b2 0xbbc1788361018e 0x169c4ab88370e4e 0x1c6402a89a306de) (w 0x12442a6896f0aa2 0x1ba433585050bba 0x1c5437c87250d32 0x248419e87bf08a2))))))) (q (q (q (q (q (q (w 0xd638886c30312 0x27e1c3841b1495 0x35c05140b19402 0x2c41b783b9091e) (w 0x1f044e88a9b0362 0x6240008443006a 0x1ed43d88a41109a 0x1be438886c30b86)) (q (w 0x20201ac4510e2a 0x20dc3aa824d01b2 0x22cc2a382cd12ae 0x33c4b7855106de) (w 0x1b0c0c489210922 0x5d2051c01f0e22 0xee41b0848f023a 0x62c54d80b106de))) (q (q (w 0x422180a30faa 0x22a442680870312 0x177424885c30f92 0x1c9430687110d86) (w 0xd422887150df2 0x4c282871f0dc2 0x28e00f8059151e 0x42406d84430119)) (q (w 0x1c4436188850312 0x1c943068087026e 0x2c62ee8491011b 0xb344ab84bd0eb1) (w 0x15444908abd0a8e 0x31e09b877115ca 0x106c4f786dd0bd1 0x33e2d085a50b4e)))) (q (q (q (w 0x1fc406387f30a02 0xd405182810162 0x1c7c37087150df2 0x4c2828a8f00b2) (w 0x1343da4035803e 0x59c05781ed0f7e 0x1642488013006a 0x216c0d24013951e)) (q (w 0x10ac23489f7016e 0x24d42a18054806b 0x2c5c1364035806a 0x12ac0d2811b0112) (w 0x2ec054876b0376 0x11ac233825701a6 0x14c4290851f01f6 0xcd419d83a7126a))) (q (q (w 0x1ec43e282f5006a 0x295419c87350a06 0x130400140358f6a 0x236c2bb818906f6) (w 0x97c30580bf0042 0xbd4228808312c6 0x8621888488007 0xeda026caf700d2)) (q (w 0x129c09d80fd0342 0x1a602a842b08d2 0x1b9c37986751561 0x1e0a041c9350a62) (w 0xcec04140898862 0x1f040ce844700d2 0xd44d381dd009a 0xce439a80030002))))) (q (q (q (q (w 0x1ed43d887c514aa 0x144400980590b86 0x2a0a001c01f151e 0x46c32b879301a6) (w 0x13243b680b500c2 0x140c27f84910fb2 0x11a406981fe806b 0x1be414085a50836)) (q (w 0x1f22030c4ff0e2a 0x150201ac061006a 0x1343ea87cb06f6 0x13040ee80530db6) (w 0x5f403c81890002 0x1f644548043109a 0x19ac28884910b86 0x1a6438886e90d86))) (q (q (w 0x16400980350e4a 0x23201ac003003e 0x124401a80439286 0x1f22001c0590006) (w 0x4c0018035873e 0x60c0be829a8007 0x1ec43e28a4114aa 0x1a6438886c30f6a)) (q (w 0x1324040404d8e4a 0x14e14480e90fb2 0xbd453f801b0985 0x1fdc0f881d1024e) (w 0x141c02280530f92 0x1834304804d054a 0xc0b387250e2a 0x4c54780590922)))) (q (q (q (w 0xdbc51d85ae8007 0x1f6403c8189027e 0x10c38886c30cd6 0x242021c94b0922) (w 0xd2029c06700f2 0x29fc26140358086 0x2afc022812705ea 0xa9428387f70036)) (q (w 0x2bc026808503e2 0x1834304803502ce 0x4c00187250e2a 0xe5478059003e) (w 0xa7c37288610f6d 0xb401281188087 0xc2a012c52f03c2 0x276c06f8047045a))) (q (q (w 0x5b4016c01902d2 0x1861768390809b 0x822034ca27103d 0xa0c13c824b069e) (w 0x21a415a881f0a6e 0x1f543d887d3038e 0x20638a86d50c12 0x1f4c3e689310f91)) (q (w 0x13443ec4083921a 0x322042c7cd0e6e 0x914113408d8862 0x28e122831c8123) (w 0x2054c2530001 0x9140f040af8e0e 0x2de51b80008163 0x29aa05dc24503f9)))))) (q (q (q (q (q (w 0x2bdc00040bf848a 0x34612289dc8193 0x206ac24503ed 0x28a400040d78dbe) (w 0x3b64b7800081bb 0x207dca150001 0x25dc00040fd8446 0x602d8000820b)) (q (w 0x2c3a012c2450049 0xe42ea405b801a 0x2a7400540398a86 0x27b4054856c8017) (w 0xcf402a84af075a 0x1aa054c505139e 0x141c15289e30396 0x197443d87d3045e))) (q (q (w 0x197457489c90c62 0x872035c3d10c62 0x4a42108211003a 0x29a409e87cd08e6) (w 0xa94074811b008a 0x1c4436187cf0a0e 0x5741e8863110f6 0x1ac0ae41098556)) (q (w 0x1ae00f82ab0152 0x1d7a085c0130f9d 0x8406c88b10a3a 0x324063806f0522) (w 0x141402c80130aa2 0x31e035810b003e 0x574064c0130401 0x31e03582ab018e)))) (q (q (q (w 0xde406cc28900b5 0x6aa063c0c70217 0x6411682190156 0x21cc15782b3008e) (w 0x660e3864910fe 0x21cc17781bf1619 0x643e9828105e2 0x17742a6825f163a)) (q (w 0x197432687110cd6 0x31c38a86f90c62 0x13ca00cc01f0b86 0x1652049c7370126) (w 0x24e3e4809307fa 0x169c1c389390ba1 0x34c234841b0c0e 0xcf404982811282))) (q (q (w 0x18c432e887b0032 0x1ac00f87250d32 0x20c52882108157 0x18c443d80e90a0e) (w 0x20e3e987c90692 0xaac055815d00d6 0xaac055815d03da 0x1ae42680190062)) (q (w 0x6603580310031 0x1d4061843b07fd 0x1cdc00080af020e 0x20dc117876d05fa) (w 0x19ac3ec89c114b6 0x1f3c00181090e22 0x10f402640018032 0x8c417780e50bfe))))) (q (q (q (q (w 0x21ec52d883703fe 0x206c03c804d8c62 0x1534388866b1286 0x262000c0010032) (w 0x9da035c3ad021e 0xbc45a9807b00fe 0x19ac57585db00f2 0x1ee318887b0e22)) (q (w 0x29b2000c84d0001 0x46c2b28197040a 0xbd416e8169040e 0x641bc8281036e) (w 0x6b2000c0010a0a 0x6b203fc4f3081e 0x1fc00040ab9006 0x13dc119844c80ff))) (q (q (w 0x6403f80af8f92 0xb43c9407f8002 0x21ec4a18b5316ba 0x9ac15c402d8c62) (w 0x250c09b88370efe 0x66000801900fe 0x600c80310001 0x2bb200cc1ef0a0d)) (q (w 0x1c443358765097a 0x17e02f800080ff 0x18c432e835512ad 0x183400c40c38502) (w 0x5741558a670192 0x17c000807d0033 0x6cc00940c78556 0x11bc14340138002)))) (q (q (q (w 0x20dc09e87cd0586 0x428880c314b6 0x4c155815d01d2 0x28c06380138bba) (w 0x2d403740c78556 0x45a037c00100be 0x24640d28a9d06ce 0x3f44b8826101ea)) (q (w 0x28c037857d074e 0x13fc155805f0002 0x2d41558018816b 0x6cc0204019818e) (w 0x16ec4de40418002 0x152063c4e500aa 0xe42ec40c993d6 0xaac05180128073))) (q (q (w 0x248456840138032 0x402f80dd01da 0x3d61d683cc8033 0x57407482910fda) (w 0x40518019016a 0x6600987cf0556 0x3740768a9115a1 0x9bc3af800100be)) (q (w 0x3f63e7828102b6 0x3a4210829105c5 0x3f427f804102ba 0x1f3c1408019100e) (w 0xaac051854d0026 0x1f427f806e8027 0x32200cc00100be 0x614009404189ca)))))))) (q (q (q (q (w 0xe4572871a80df 0x326548800d1572 0x16f45488795030d 0x16840a8880881fb) (w 0x3b2084c7150df2 0x3f45088ad10146 0x4c000805f0556 0x3242b540ed80de)) (q (w 0x4c000805f13fe 0x1bfc40340c981da 0x1bc3e780ed0192 0x2a009c01300b6) (w 0x24840ac823b075a 0x2e03e82391422 0x14bc1da83e309e5 0x248400781590476))) (q (q (w 0x37407f400f9422 0x15f41e480bf12e2 0x2e11c800b001e 0x7d42dd89bb00a9) (w 0x15142ec89a309e6 0x3c05a8ab8801f 0x4c490800b153a 0x208a007c05f0002)) (q (w 0x13cc0ae89bb037a 0x16ec1d380550032 0x4c00789bd1232 0x3e155800100be) (w 0x42200cc9211539 0x268c0ae806f8b4e 0x4c00584ff0082 0x402f800f0556)))) (q (q (q (w 0x2c00c81110083 0x1f6000805f0026 0x3c27f810902b9 0x1042be85e90b4e) (w 0x402f800b0032 0x1f200cc0130556 0x26f200cc019001a 0x31c0ae84ff00de)) (q (w 0x4c005800f0032 0x2e155800100be 0x6400584ad1231 0xc3e7400b8026) (w 0xb2009c379001f 0x1ea00cc00b0a9a 0x3d4000402d8016 0xaac19887cc8083))) (q (q (w 0x1041e880010a22 0x66020801880bf 0x30a020c84d00be 0x4288800f109a) (w 0x412020c10b0082 0x17e1d680990146 0x5ac2318129047d 0x1cc335861d1196)) (q (w 0x11ec37683270036 0x1d5413580170f4e 0xdac0ca8b230e6e 0x2c1e8851101d2) (w 0x57402f87cd0842 0xaac00080410366 0xcc019002f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129208052826167),(1,1008919578711695392),(2,14161666199),(3,70730683825116388485349511),(5,139103993020471),(6,1761313),(7,1008919578711375904),(8,15101190177),(9,123159128260666),(10,118211393142935),(11,8670902062024829100064),(12,8670902062024627699744),(15,2031802),(16,14698602643),(17,3947873480189763911706),(18,571996609764393329138481700911),(19,70730425426523139070091278),(20,136903090692231),(21,54710497992602620552970380),(22,71032435520477571353796640),(23,64080706283422559432220811),(24,1843233),(26,41875732756734773955332108150454886432),(27,16644890810),(28,1139547610426212536),(31,14698537099),(32,129207650172983),(33,571990866776062484439521034262),(36,7017976193658078948318875018780687),(38,32040113153880590454685728),(40,113812742193227),(41,911220587591777012878607343648),(42,14228750536),(44,1008926177124368416),(45,704545),(46,123708950945825),(47,8671010166567828144310),(48,103907808591898),(49,936862535705043083),(51,563003285909757984),(52,70730646918105897646899238),(53,1135036313882026191),(58,76170370253860637745037344),(59,1139547610627539144),(60,21475172384),(63,9297843628466655125536),(64,579425458483194308215118880790),(65,69520835524116909220356128),(66,871585958027161600006392594464),(67,1288072927828508679),(68,66196621674212228617781302),(70,120410952900755),(71,106393737087166692446355488),(72,837764100167647279),(73,6775032977332139567266593595932704),(77,136904634335349),(78,954876934013198478),(79,13651712137310282252386),(80,968390482010407111),(81,12483739695),(83,68726725247035),(84,76473745627646373356232750),(85,1013423728095371322),(86,120410281844875),(87,76170628598398589017186336),(88,8523413684433464639535),(89,1135035756071837728),(91,1013423729169014830),(92,477413999382888477),(93,62870489020577737673375791),(94,851239157404917786),(96,37222704557682281503701266400101351457),(97,459399601276174368),(101,6678428504497019035787),(102,50029926727699),(103,13651730153908351025202),(104,1035925232282550319),(106,126455045496879),(107,15975646010008781717526),(108,3959873569),(109,1842015682263703584),(120,58830784421895),(122,1058472920723611694),(123,58830448975883),(124,1121522764475728040),(125,1040455772629164078),(128,1121498023584948377),(129,4543799557759496958653334488203296),(131,113809185431598),(132,8043618149446307209271),(133,123157785010209),(134,3624255521),(138,6789226065828391362707),(143,120410080764061),(152,27202970889757340920266758),(155,483357),(162,116562259992721),(172,98967590600871),(174,14362787926),(182,157232310468622),(191,579425458483032206671180611639),(197,1053968769124950074),(198,12214255649),(202,15100780689),(204,15101231311),(207,1013409975676354592),(217,15503909071),(219,138553498501153),(234,55315034689386229911437448),(242,1918659564040838266886),(260,32340684347767820887670790),(264,47834259308566),(266,1193230080741448620356065272052773300587347978),(272,47834259308599),(276,1121523315976560841),(279,17),(286,1135026965348221018),(312,16442474578),(317,23575750776604730840965126),(319,2069031110956782516391790958993418),(323,307038449551585720255304335409),(324,5838954551),(326,102266662445202),(328,355816809846538262),(330,58830449360938),(336,563008781253206042),(338,1288077325875019790),(347,222652312666118),(349,128652524994609),(357,30831187478398743689297942),(363,10551947481162623344662),(372,123159127375905),(385,37478951172067865624117276),(387,128657893703713),(409,224851335921670),(414,139104932905173),(417,563008783401017423),(421,1288072927291588630),(431,126458870415393),(438,569517102945257196904988704902),(444,123157785034785),(447,9187577553474702426318),(449,123159932780577),(451,136905574105288),(452,13892812833),(459,1179681),(460,1558304301049856011),(465,1139539912234213546),(466,213310893555784),(480,109417084888105861599985738),(490,166037463359530),(494,1504246261309063182),(508,224306009874511),(514,29017319088589939268976656),(515,76473745623136726347800776),(521,120410080518283),(524,222657211752454),(526,53882311598165),(529,104584702257691367991533587),(542,213858971246598),(550,138550948626464),(579,111225787635546051230203952),(585,136904701190297),(592,1558295504352788506),(599,119861197529289),(605,68727262109773),(609,23575750664013640577925126),(611,3579082731498989117472),(613,123313975794438577060413468),(620,4612122918723365871656),(621,12765628834750780792858),(622,13356005718149921726543),(627,118211392749703),(632,1531950),(641,1917155),(642,1884387),(643,1288077325875019802),(645,6789226065828122861703),(646,1008886590141939745),(647,10994750418568285085706),(659,202317388062737),(669,113808983597131),(684,9150593986729276547159),(685,1630414673927823402),(693,15033663521),(704,1058458625931321514),(716,129207314366603),(745,8486322008206566809616),(752,120410886234317),(755,12618554831197564493894),(762,424),(764,8486466158039661658246),(770,224853617901608),(772,3449143),(774,3514655),(792,432),(797,17531343052985563827470346),(803,1135035763991093344),(806,3547439),(807,203421664428114),(814,3547447),(817,136354475212833),(818,13208332681418425950255),(820,1035908187906162790),(826,3547457),(844,3514703),(848,1053922586415644778),(853,3514711),(859,3514715),(864,129757607059595),(867,3514721),(874,3449191),(880,3416427),(881,3481963),(882,2147663886),(892,3449203),(903,3691397142),(904,413),(906,420),(911,416),(914,428),(916,129206643695786),(941,123705259122711),(953,1121523314298642585),(955,13355924651156800397354),(962,837749804301860922),(969,2147696662),(972,1540279456911474743),(973,65893393982526506971267210),(983,120410617798861),(1012,916146359718113035518801985586),(1025,123708950945937),(1028,7785431122),(1050,113813011112078),(1051,393248),(1052,4026925088),(1053,58830784905258),(1058,1288079525166710806),(1062,385056),(1068,1035947773545725979),(1074,68727262240860),(1076,886435798775119776134115835951),(1081,170428262178854),(1085,3547423),(1094,1288082825849298958),(1095,166029410254886),(1097,15033565217),(1100,50031738748950),(1110,8264992611671437213754),(1111,1134987379708313724),(1112,1008886590141939808),(1115,120410416455834),(1116,3481903),(1120,3959873558),(1124,1499182),(1126,1058460275534569670),(1128,9150593984536427307062),(1149,1745010702),(1153,1053968771675086944),(1157,12683968544),(1159,50033685356566),(1167,1040445877024596103),(1169,13651072556336153288754),(1176,12618036867212570648598),(1179,491568),(1183,1666400589724663858),(1185,8389091360),(1186,8486511180284925698087),(1189,138550948839478),(1190,129207784136843),(1193,123707273224246),(1194,129207784038539),(1195,491552),(1204,8523413693231168536710),(1205,13651631037323959394354),(1213,139104932765884),(1215,68727262240828),(1216,1657393389530382383),(1226,1058466323049431179),(1228,1914056233065988110),(1235,1121523315976626377),(1236,8043618185727237685262),(1240,1657393389530521617),(1250,1630371791766306890),(1251,123705595469969),(1256,1053968768856514614),(1261,32439284351002),(1265,170430141227058),(1271,139104597393612),(1279,15033630753),(1292,120410617634973),(1295,8264934056631018258465),(1330,188022327394323),(1331,3506273),(1332,129207314800794),(1335,1135036313881641130),(1337,1139547610627612876),(1343,4026794001),(1346,1035927976699158551),(1350,8671005660219421368459),(1351,1499168),(1353,112443752373287389384835154),(1357,1630361895557636173),(1358,124806650757288),(1361,18438258805648117498970122),(1362,119859250954267),(1368,175930249535520),(1373,981886985562406939),(1394,139103992914077),(1396,170430141227046),(1400,1008919572671488015),(1404,68726658228266),(1412,136901345615989),(1422,21475328047),(1425,15100780697),(1431,7416419864085382987921),(1444,7859141725703172726934),(1467,55616380669045303061651592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2499505 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xaac000805f0059 0x10401880170032 0x144406180ae802f 0x5c020800b0002) (w 0x102000c2ab0146 0x52000c0010062 0x119a005c4e706c6 0x563d78a730142)) (q (w 0x2c01f80210f09 0x106c218817e802f 0x14c35040198002 0x19ac45788b10cd2) (w 0x1fa010c7110dd2 0x84046802d9286 0x2c00b8019002a 0x5e01f801f0002))) (q (q (w 0xe2c14a820701ad 0x3a4283811b0956 0x18c443d818b0faa 0xaac00b815d0002) (w 0xaac4f1815c8033 0xa0400b86310cba 0xa240ae40178032 0xc48180ce8033)) (q (w 0x4c14087150df2 0x10fc26540218002 0x29c06d85a5071e 0x206c3f689030782) (w 0xaac01a81370c8e 0xa04248871f0dc2 0x7c00087150df2 0x1fb201ac0130042)))) (q (q (q (w 0x57400180e90522 0x4c01080b3006a 0x5e00082ab002e 0x107c4ab8287106d) (w 0x169c2d0880904f2 0x1c5437c84af070e 0x17743e680010316 0x106438185b88043)) (q (w 0x9e43cc844501e2 0x108408482a50a0e 0x1774010815d1246 0x1aac318887b0556) (w 0x170c38a86f90e4a 0x43ea818b0fa6 0x41c29d40218f9a 0x1f640428075138a))) (q (q (w 0x62c3ea87cf0042 0x1c7c37087110d86 0x8600b801f0002 0xa04280809b0b41) (w 0x9ea01ac7150df2 0x276c11780df01ca 0x202c42c8845111a 0x134318887b006a)) (q (w 0x106388866b00f2 0x10440a8035102d 0x6400083d1095e 0x8400b801f0556) (w 0x5e085801700b2 0x22dc20d827113dd 0xab403440198952 0x141c3c9815d01a6))))) (q (q (q (q (w 0x4318887b0556 0x33c00c811b0043 0x438a86f90316 0x57419e80928033) (w 0x21ec155801f0106 0x6439286990c62 0xbf45514019802e 0x27140278957006b)) (q (w 0x1e400c87d915f2 0x19ac3e9818b0faa 0x438f86e10e22 0x7c19e81988033) (w 0x271c3ad4041802e 0x20dc148877b0576 0x30a026c7f3026e 0x402680538a02))) (q (q (w 0x1c5437c80cf0082 0x6414080170002 0xb4591844c80b3 0x6600c8059002e) (w 0x169c0ae84af070d 0x2a92016c5a11246 0x7c01680210156 0x1f4c38a86f90556)) (q (w 0x1f3400087d50316 0x17ca010c0170032 0x11c1ee858d1216 0x110421385a7042a) (w 0x1c9434c85a50b42 0x15bc3bb87150df2 0xe4c2ab85730aea 0xfe202cc71f0dc2)))) (q (q (q (w 0x136c25083dd087e 0x18ec30280f7008e 0x155c2ba805904f2 0x843e487770726) (w 0x1b8439286b70d32 0x1f540c587d30e3e 0x19ac03c80190f9a 0x1cda010c0010e22)) (q (w 0x1f2405b803514fe 0x271426e838b009e 0x1e401087d915f2 0x1f4c0c587d50f9a) (w 0x1c7c37087110cd6 0x8600c80170002 0x8f409b88030ee9 0x30c280801f005a))) (q (q (w 0xa0405987150df2 0x10415580170032 0xa42016c0210002 0xaac0ae87e901d2) (w 0xdfc38a86f90502 0x168420d85a7003e 0xa0402680530b4a 0x8401687150df2)) (q (w 0x6600080170032 0x5e00c8031002d 0x71c4394019909a 0x169414988088043) (w 0x38c44784590412 0x71c332853701d6 0x62c43487d50102 0x18c432682ab0fa6)))))) (q (q (q (q (q (w 0x438a86f90daa 0x2a14460402d802e 0x6402d802d0042 0x5c318865d0556) (w 0x3a00cc037002f 0x1f32010c0170366 0x8a4165802d880e 0x140c00780e907a2)) (q (w 0x1f3c00b85110002 0x6401082ab02ba 0x24c19d8076801f 0x140c4d381b30002) (w 0x1c9434c863110f6 0x3c00c80170002 0x1084066827e801f 0x140c1e88229005a))) (q (q (w 0x98c0f2402d8a22 0x278c41b828304f2 0x11401687c9010e 0x5c07482a50a0e) (w 0x1e4318865d10f6 0x57400087110cd6 0x30c00c800f0556 0xde2007c0170a22)) (q (w 0x6606c817309ee 0x13644bf400f801e 0xad4108859b10ca 0x294261801b003a) (w 0x1f34239803f0f0a 0x141c1658043008a 0x840ae80e9054a 0x4c4d883d101f6)))) (q (q (q (w 0x144428182ab0f9e 0x18c432e887b0dd2 0x1e400787d90faa 0x5c00087110cd6) (w 0x113440187368003 0x3c00080af045e 0x6400b85110186 0x19a000c2ab0146)) (q (w 0x1eec3e287b9096a 0x182007c0010f62 0x274534897b0236 0x81c2938735020e) (w 0xeb42b1856d0ade 0x1240ae401380d6 0x1ee43c9816d0152 0x1ba40098abb001e))) (q (q (w 0x299c388860d0d6e 0xf4400087b10f76 0x23242a68505003e 0x2a6c20e83a4801f) (w 0x5b404780e7087a 0x4e03881070dca 0xfc00580890029 0x145c2c588368017)) (q (w 0x5638a86d50682 0x5e206822f0e69 0xe2c2ab801507d9 0x4c38f86e1106a) (w 0x178402a836f002e 0x1ec419e800b02ba 0x1b1c30689d10f82 0x1b8400087bf0e4a))))) (q (q (q (q (w 0x2e00f800f0e3e 0xe6454983330e09 0x131c21080e10962 0x4e44c87150df2) (w 0x574257809f08d1 0x3c444c80d30026 0x177400589a90f72 0x1f043dd87b10b86)) (q (w 0x1efc39286b713a2 0x3c00f87150df2 0x2324000894b0002 0x101c55887c48017) (w 0x140c11487110cd6 0x1ee2007c1b301ea 0x1ec40d9800f0206 0x144400f83d10002))) (q (q (w 0x408688c90016 0xbcc05c88388017 0x1dac2a680010f62 0x3e000800b12a6) (w 0x1ec441c82690045 0x1dac17981210002 0x1f043d8800b12a6 0x4344648001001e)) (q (w 0x3e051800b8002 0xe2009c84d0015 0x233402a40158592 0x2d2401e836d028a) (w 0x14340778b77018a 0x340b98029151a 0x27fc16488930ad6 0x18c5728090802f)))) (q (q (q (w 0x2c00a83a30812 0x97c49b4019803e 0x6dc1bc82f50016 0x224c00f80170032) (w 0x4c00789ff0ad6 0x17e2008c0130022 0x61412f802700e2 0xa41af883b0716)) (q (w 0xc1c107800f001a 0x7c005801106f2 0x2f43cd40178026 0x1b41c18063025e) (w 0x8a400a84070812 0x5cc005801f002e 0x27fc0078389001a 0x140c18383791126))) (q (q (w 0x27200ac0130022 0x2d245bb8153012e 0x143407780c5026a 0x224c0b98029007e) (w 0xa8200bc9ff0592 0xde40058383025e 0x540db8011060e 0x156c00b40198026)) (q (w 0x1b8400a81b70032 0x3c1c4801f0e3e 0x2c0088307041e 0xe2402e801306f2) (w 0xc3dd400b8026 0xe547800b0002 0x2324000819f0f61 0x434001c84d0006))))))) (q (q (q (q (q (q (w 0x34450f400f8002 0x106c4ca401181aa 0xd2449882110706 0x4e02d87250d56) (w 0xafc146829d0055 0x2554008801301a6 0x2c1748173129a 0x27fc164835f0ad6)) (q (w 0x14342828001031a 0xe0c1c584128023 0xc1c10787771076 0xba428680650022) (w 0x1b8c1bc856b0016 0x5cc285835f0bea 0xc0c689ff0592 0x3e2008c01f0002))) (q (q (w 0x3145bb8b2f0076 0xb242b5801101de 0x4001818d13fe 0x5cc27b800f003e) (w 0xe5c00140118006 0xafc27f864e8027 0x15c065401592d2 0x1ca42c080bb02b2)) (q (w 0x6f40eb888f040e 0x2b41c18421002a 0x5cc5a480550756 0x22e400782c9001a) (w 0x16c38a86f90bea 0x40c687730016 0x1944ff801f0022 0x5600980030ad6)))) (q (q (q (w 0x1b0416b85990705 0x97c29885930ade 0x34c15e89690a5a 0x1ba4007850d002a) (w 0x1c9430683790e22 0x6343b9836905d2 0x4c00f80110002 0xc006800b13fe)) (q (w 0xb242b58173022a 0x27fc00f8001031a 0x75414640158006 0x77c0798033057e) (w 0x40c681730012 0x83c1ea852e8013 0xda400a83070a06 0x17d445c87730012))) (q (q (w 0x15ac0098011001a 0x27fc164800b06f2 0x7c0008003031a 0xc0b984f7001e) (w 0x2001c2d30003 0x4cc0004009843e 0x3e17580008017 0x2008c30d0001)) (q (w 0x13c40004013862e 0x5e1848000802b 0x200cc0031159 0xc181401b9432) (w 0x7e0018130803b 0x2001c0030a1d 0x10841104001823e 0x5742f3855911a2))))) (q (q (q (q (w 0x1eea010c7250d56 0x213400a402393c6 0xa613a800e804f 0x174c4a281950ef1) (w 0xc1a015c015038e 0xac574402d8062 0x16c0c281770302 0x9c38a8609031a)) (q (w 0xa610380288057 0x206a019c9990be9 0x25ac53240358062 0x71400f8283084a) (w 0xcc127804b037a 0x3a41748af10696 0x193439286ab0c1a 0x16c38a86f90c62))) (q (q (w 0x5cc24884f7003f 0x9c12f8177030a 0x46c0144037802a 0x2bc41a5870f0066) (w 0xc42b582e90032 0x1c9430680e90bba 0xc2c9401980b6 0xadc29686410a62)) (q (w 0x8440de81c50682 0x108c019824f025a 0xe0c578834b0842 0x1aac30680e905d2) (w 0x18c432687250d6e 0x13dc02d87110dd2 0x5cc0c2825f006e 0x153400a8027031a)))) (q (q (q (w 0x63412f801e8007 0x124427b8177030a 0x7e013801502e6 0x6fc019822d0039) (w 0xd0c1c1401d84f2 0x26041f884fb05d2 0xb412f8019006a 0x16c38886e902e6)) (q (w 0x7c0138185002a 0xac013818d0006 0x1406040038026 0x5cc02a801b085e) (w 0x27fc2b58893007e 0x4c28180b0800b 0x141ac840d123e 0x5400083ad0742))) (q (q (w 0x9c2b588930006 0x4009802a8003 0x1601880268003 0x158400740018002) (w 0x1434058800b0a06 0xbc0a2891f07ce 0x44387897b04ea 0x15ac4498173002a)) (q (w 0x8441a0818d13fe 0x2e013805b0842 0x260048017001d 0x13fc54e8b090b3d) (w 0x940808a6e801f 0x1c3c13a8009001e 0x1c5437c81730926 0x10841088341031a)))))) (q (q (q (w 0x1c4028400980b6 0x1c9435b88fb0942 0x2c40458006801f 0x3c08d80090a06) (w 0x3a410883410016 0x15ac4498003031a 0x541c1842113fe 0x4c000802700b6)) (q (w 0x2c740af801c800f 0x97c007802315d2 0x19d432e834108ea 0x343188021121e) (w 0xe0c210856b0292 0x16c0c680e90cc6 0x9e420284868013 0x16a449f825f0976))) (q (q (w 0x241b9847508e2 0x6340748021121e 0x1084449809507a2 0x1c4437486630706) (w 0x3402d87150df2 0x9c00a80070026 0xac00280030002 0x26)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h17 h28 h32 h50 h55 h56 h57 h59 h61 h79 h95 h96 h97 h108 h110
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2499505 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4119,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1010 82),(R u56 Z2028 56),Z3325⟩,⟨(R u15 Z318 15),(R u57 Z1248 57),Z2236,Z3639⟩,⟨(R Z561 u79 79),(R u32 Z1516 32),(R u57 Z2499 57),Z3847⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1829 98),Z2789,Z3982⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4150,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,(R u57 Z2076 57),Z3463⟩,⟨Z403,(R u82 Z1325 82),(R Z2302 u61 61),Z3704⟩,⟨(R u15 Z621 15),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2624,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4023⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1120 82),(R u34 Z2125 34),Z3524⟩,⟨Z455,Z1423,Z2341,Z3756⟩,⟨(R Z665 u79 79),Z1746,(R Z2671 u50 50),Z3909⟩,⟨Z924,(R u34 Z1911 34),(R Z3016 u121 121),Z4045⟩⟩,⟨⟨(R u65 Z239 65),(R u56 Z1192 56),(R Z2195 u59 59),Z3591⟩,⟨(R u15 Z525 15),(R (R Z1471 u31 31) u61 61),(R u63 (R u15 Z2401 15) 63),Z3803⟩,⟨(R u15 Z729 15),Z1789,Z2745,Z3933⟩,⟨Z964,(R Z1984 u55 55),(R (R Z3198 u61 61) u64 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z2041,Z3333⟩,⟨Z332,Z1267,Z2242,Z3649⟩,⟨(R Z588 u28 28),Z1534,(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u32 Z791 32),(R Z1850 u108 108),(R u56 Z2871 56),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2086,Z3488⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3719⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨(R u82 Z901 82),Z1887,(R u57 Z2966 57),Z4028⟩⟩,⟨⟨(R u1 Z207 1),Z1141,(R u98 Z2151 98),Z3540⟩,⟨Z492,Z1430,Z2345,Z3763⟩,⟨Z671,Z1763,(R Z2696 u120 120),Z3916⟩,⟨Z936,(R u98 Z1937 98),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4053⟩⟩,⟨⟨Z281,(R u56 (R u32 Z1200 32) 56),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3613⟩,⟨(R u15 Z531 15),(R u95 Z1487 95),Z2448,Z3826⟩,⟨(R (R u15 Z745 15) u31 31),(R Z1794 u97 97),(R (R Z2750 u119 119) u125 125),Z3943⟩,⟨Z970,(R Z2006 u111 111),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z2052,Z3341⟩,⟨Z345,(R u18 Z1293 18),Z2276,Z3665⟩,⟨Z612,Z1546,Z2594,Z3864⟩,⟨Z814,Z1860,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4006⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),Z2103,Z3495⟩,⟨(R u1 Z424 1),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2330,Z3732⟩,⟨Z643,(R u34 Z1719 34),Z2647,Z3899⟩,⟨(R u82 Z907 82),Z1894,(R u57 Z2972 57),Z4034⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1155 u31 31) u55 55),Z2170,Z3564⟩,⟨(R Z510 u66 66),(R Z1442 u96 96),(R u63 Z2385 63),Z3774⟩,⟨Z718,Z1768,Z2707,Z3922⟩,⟨(R Z941 u17 17),Z1958,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4058⟩⟩,⟨⟨Z300,(R (R Z1230 u96 96) u120 120),Z2226,Z3617⟩,⟨Z542,(R u32 Z1502 32),(R Z2460 u64 64),Z3830⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1800 34),(R u56 Z2755 56),Z3949⟩,⟨(R u18 Z983 18),Z2011,(R (R Z3228 u110 110) u125 125),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4139,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1048 u17 17),(R Z2063 u120 120),Z3439⟩,⟨Z399,(R Z1311 u28 28),Z2294,Z3686⟩,⟨(R Z616 u108 108),(R u127 (R u95 Z1594 95) 127),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨(R (R Z824 u79 79) u96 96),Z1872,(R u57 Z2920 57),Z4017⟩⟩,⟨⟨Z176,(R u82 Z1107 82),(R (R Z2116 u97 97) u121 121),Z3505⟩,⟨(R u65 Z446 65),(R u95 Z1373 95),Z2335,Z3741⟩,⟨Z653,(R u98 Z1737 98),Z2655,Z3904⟩,⟨(R u82 Z914 82),(R Z1903 u97 97),(R Z2991 u50 50),Z4040⟩⟩,⟨⟨(R u65 Z232 65),(R u56 Z1186 56),Z2185,Z3577⟩,⟨(R u15 Z518 15),Z1455,(R u63 Z2394 63),Z3793⟩,⟨(R Z722 u110 110),Z1778,(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨Z953,Z1971,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4064⟩⟩,⟨⟨(R u15 Z309 15),(R u57 Z1239 57),Z2231,Z3632⟩,⟨Z554,Z1510,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3837⟩,⟨(R u15 Z781 15),(R u34 Z1811 34),(R u56 Z2768 56),Z3955⟩,⟨(R u82 Z1000 82),(R u56 Z2017 56),Z3318,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4122,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1011 82),(R u56 Z2031 56),Z3327⟩,⟨(R u15 Z320 15),(R u57 Z1251 57),Z2239,Z3641⟩,⟨(R Z563 u79 79),Z1525,(R (R Z2511 u17 17) u50 50),Z3848⟩,⟨(R u15 Z786 15),(R u98 Z1837 98),Z2799,Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1065,Z2077,Z3464⟩,⟨Z404,(R u82 Z1328 82),Z2320,Z3706⟩,⟨(R u15 Z622 15),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2630,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4024⟩⟩,⟨⟨Z194,(R u82 Z1121 82),(R u34 Z2128 34),Z3525⟩,⟨Z469,Z1424,Z2342,Z3758⟩,⟨(R Z667 u79 79),Z1751,Z2681,Z3911⟩,⟨Z926,(R u34 Z1916 34),Z3071,Z4048⟩⟩,⟨⟨Z244,(R u56 (R u32 Z1197 32) 56),(R Z2196 u59 59),Z3593⟩,⟨Z528,(R (R Z1473 u31 31) u61 61),(R u63 (R u15 Z2402 15) 63),Z3806⟩,⟨(R u15 Z735 15),Z1790,(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨Z966,Z1985,(R (R Z3199 u61 61) u64 64),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z2042,Z3335⟩,⟨Z333,(R Z1285 u121 121),Z2243,Z3651⟩,⟨(R Z590 u28 28),Z1535,(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R u32 Z793 32),Z1852,(R u56 Z2872 56),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),Z2091,Z3489⟩,⟨(R u1 Z420 1),Z1341,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3722⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3886⟩,⟨(R u82 Z902 82),Z1888,(R u57 Z2968 57),Z4029⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3542⟩,⟨Z497,Z1436,Z2351,Z3764⟩,⟨Z700,Z1764,(R Z2699 u120 120),Z3917⟩,⟨Z937,(R u98 Z1943 98),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4054⟩⟩,⟨⟨Z287,(R u56 (R u32 Z1202 32) 56),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3614⟩,⟨Z532,(R Z1498 u125 125),(R Z2456 u64 64),Z3827⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1795 u97 97),(R Z2751 u125 125),Z3944⟩,⟨(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4134,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1043,Z2055,Z3384⟩,⟨(R Z347 u79 79),(R u18 Z1297 18),Z2281,Z3670⟩,⟨(R Z613 u108 108),(R Z1547 u96 96),Z2597,Z3866⟩,⟨Z816,Z1866,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4008⟩⟩,⟨⟨Z172,(R u18 Z1089 18),(R (R Z2111 u97 97) u121 121),Z3496⟩,⟨(R u1 Z426 1),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2331,Z3733⟩,⟨Z650,(R (R u34 (R Z1729 u2 2) 34) u50 50),(R u56 Z2652 56),Z3900⟩,⟨(R u82 Z909 82),Z1898,Z2977,Z4036⟩⟩,⟨⟨(R u65 Z225 65),(R u95 Z1169 95),Z2172,Z3572⟩,⟨Z512,Z1447,(R u63 Z2388 63),Z3784⟩,⟨(R Z719 u110 110),Z1769,Z2710,Z3923⟩,⟨Z950,Z1959,(R (R Z3119 u123 123) u128 128),Z4059⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1234 u96 96) u120 120),Z2228,Z3618⟩,⟨Z546,(R u32 Z1503 32),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3832⟩,⟨Z777,(R u34 Z1801 34),(R u56 Z2756 56),Z3950⟩,⟨(R u82 Z997 82),Z2013,(R (R Z3229 u110 110) u128 128),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4140,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1053,Z2064,Z3445⟩,⟨Z400,(R u82 Z1319 82),(R Z2297 u61 61),Z3688⟩,⟨Z618,(R u127 (R u95 Z1597 95) 127),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R (R Z826 u79 79) u96 96),Z1874,(R u57 Z2922 57),Z4018⟩⟩,⟨⟨Z184,(R u82 Z1109 82),Z2117,Z3517⟩,⟨(R u65 Z447 65),Z1375,Z2337,Z3742⟩,⟨Z654,(R u98 Z1739 98),Z2656,Z3906⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,Z3003,Z4041⟩⟩,⟨⟨(R u65 Z233 65),(R u56 Z1189 56),(R Z2191 u59 59),Z3578⟩,⟨(R u15 Z519 15),Z1464,(R u63 Z2396 63),Z3794⟩,⟨(R Z723 u110 110),Z1779,(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨Z961,(R Z1979 u55 55),(R (R Z3123 u108 108) u128 128),Z4079⟩⟩,⟨⟨(R u15 Z314 15),Z1241,Z2232,Z3633⟩,⟨Z558,(R u32 Z1512 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3839⟩,⟨(R u15 Z782 15),(R u34 Z1813 34),(R Z2778 u50 50),Z3956⟩,⟨(R u82 Z1007 82),(R u56 Z2019 56),Z3319,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z4123,(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,(R u82 Z1012 82),Z2033,Z3328⟩,⟨Z323,(R u57 Z1254 57),Z2240,Z3642⟩,⟨(R Z564 u79 79),Z1532,(R (R Z2538 u97 97) u121 121),Z3849⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 Z1838 98),(R Z2802 u120 120),Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,(R u57 Z2080 57),Z3465⟩,⟨Z406,(R u82 Z1329 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3716⟩,⟨Z628,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2636,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),Z1882,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4025⟩⟩,⟨⟨(R u1 Z205 1),Z1129,(R u34 Z2131 34),Z3536⟩,⟨Z486,Z1428,Z2343,Z3759⟩,⟨(R Z668 u79 79),Z1752,Z2682,Z3912⟩,⟨Z934,(R u34 Z1922 34),Z3085,Z4049⟩⟩,⟨⟨Z275,(R u56 Z1198 56),Z2211,Z3596⟩,⟨(R u15 Z529 15),(R u95 Z1475 95),Z2435,Z3813⟩,⟨(R u15 Z737 15),Z1791,(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨Z967,Z1988,(R (R Z3200 u61 61) u64 64),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,Z2044,Z3337⟩,⟨Z336,(R Z1286 u121 121),Z2245,Z3661⟩,⟨Z593,Z1536,(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u32 Z796 32),Z1854,(R u56 Z2875 56),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2094,Z3491⟩,⟨(R u1 Z421 1),Z1355,(R (R Z2327 u110 110) u125 125),Z3724⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨(R u82 Z903 82),Z1892,(R u57 Z2969 57),Z4032⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1153 u31 31) u55 55),(R u98 Z2163 98),Z3543⟩,⟨Z498,Z1440,Z2354,Z3765⟩,⟨Z703,Z1765,Z2700,Z3918⟩,⟨(R Z938 u17 17),(R u98 Z1944 98),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4055⟩⟩,⟨⟨Z288,Z1211,(R (R Z2222 u111 111) u123 123),Z3615⟩,⟨Z536,Z1500,(R Z2458 u64 64),Z3828⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1796 u97 97),(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨(R u18 Z974 18),(R (R Z2009 u111 111) u119 119),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4105⟩⟩⟩,⟨⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R Z1044 u17 17),(R Z2058 u120 120),Z3385⟩,⟨Z353,(R u18 Z1305 18),Z2283,Z3680⟩,⟨(R Z614 u108 108),(R Z1548 u96 96),Z2598,Z3868⟩,⟨Z818,Z1867,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4014⟩⟩,⟨⟨Z173,(R u18 Z1094 18),(R (R Z2114 u97 97) u121 121),Z3498⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),Z2332,Z3735⟩,⟨Z651,(R u98 Z1735 98),(R u56 Z2653 56),Z3901⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),Z2978,Z4038⟩⟩,⟨⟨(R u65 Z227 65),(R Z1178 u119 119),Z2174,Z3574⟩,⟨(R u15 Z513 15),Z1452,(R u63 Z2390 63),Z3787⟩,⟨(R Z720 u110 110),Z1770,Z2719,Z3924⟩,⟨Z951,Z1962,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4060⟩⟩,⟨⟨(R u15 Z305 15),Z1235,Z2229,Z3619⟩,⟨Z547,(R u32 Z1504 32),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3833⟩,⟨(R u15 Z778 15),(R u34 Z1802 34),(R u56 Z2757 56),Z3951⟩,⟨(R u82 Z998 82),(R u56 Z2014 56),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4142,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,(R u57 Z2067 57),Z3460⟩,⟨Z401,(R u82 Z1322 82),(R Z2299 u61 61),Z3691⟩,⟨(R u15 Z619 15),(R (R u95 (R Z1600 u79 79) 95) u96 96),(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨(R (R Z827 u79 79) u96 96),Z1875,(R u57 Z2932 57),Z4020⟩⟩,⟨⟨Z185,(R u82 Z1113 82),(R u34 Z2119 34),Z3519⟩,⟨(R u65 Z450 65),(R u95 Z1384 95),Z2338,Z3745⟩,⟨Z663,(R u98 Z1742 98),(R u56 Z2664 56),Z3907⟩,⟨Z917,(R u34 Z1906 34),Z3004,Z4043⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1190 32),Z2192,Z3579⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),(R u63 (R u15 Z2398 15) 63),Z3799⟩,⟨(R u15 Z725 15),Z1780,(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨Z962,(R Z1982 u55 55),Z3177,Z4081⟩⟩,⟨⟨(R u15 Z315 15),(R u57 Z1242 57),Z2233,Z3635⟩,⟨(R Z559 u79 79),(R u32 Z1513 32),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3840⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1826 98),Z2787,Z3959⟩,⟨(R u82 Z1008 82),(R u56 Z2021 56),Z3321,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z2039,Z3331⟩,⟨Z330,(R Z1256 u17 17),Z2241,Z3644⟩,⟨Z565,Z1533,(R (R Z2539 u97 97) u121 121),Z3854⟩,⟨(R u32 Z789 32),(R u98 Z1841 98),(R Z2805 u120 120),Z3994⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,(R u57 Z2083 57),Z3467⟩,⟨(R u1 Z411 1),(R u82 Z1332 82),(R (R Z2324 u110 110) u111 111),Z3718⟩,⟨(R u15 Z630 15),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1886,Z2965,Z4027⟩⟩,⟨⟨(R u1 Z206 1),Z1132,(R u34 Z2134 34),Z3539⟩,⟨Z489,Z1429,Z2344,Z3762⟩,⟨(R Z670 u79 79),Z1754,Z2693,Z3913⟩,⟨Z935,(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64),Z4051⟩⟩,⟨⟨Z277,(R u32 Z1199 32),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3602⟩,⟨(R u15 Z530 15),(R u95 Z1476 95),Z2446,Z3823⟩,⟨(R u15 Z739 15),Z1792,(R Z2749 u119 119),Z3942⟩,⟨Z969,(R (R Z2005 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4131,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,Z2046,Z3339⟩,⟨Z342,Z1288,Z2247,Z3663⟩,⟨Z597,Z1545,(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨(R u32 Z797 32),Z1855,(R u56 Z2878 56),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4167,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),Z2097,Z3493⟩,⟨(R u1 Z423 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3726⟩,⟨(R u15 Z634 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u82 Z906 82),Z1893,(R u57 Z2971 57),Z4033⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1154 u31 31) u55 55),(R (R Z2166 u108 108) u110 110),Z3559⟩,⟨(R Z509 u66 66),(R Z1441 u96 96),Z2355,Z3773⟩,⟨Z705,Z1766,Z2706,Z3921⟩,⟨(R Z940 u17 17),(R u98 Z1950 98),Z3112,Z4056⟩⟩,⟨⟨(R Z296 u66 66),Z1214,Z2224,Z3616⟩,⟨Z541,(R u32 Z1501 32),(R Z2459 u64 64),Z3829⟩,⟨(R (R u15 Z749 15) u31 31),Z1799,Z2753,Z3947⟩,⟨(R u18 Z982 18),(R (R Z2010 u111 111) u119 119),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4136,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1046 u17 17),(R Z2060 u120 120),Z3424⟩,⟨Z380,(R u18 Z1306 18),Z2285,Z3684⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1592 95) 127),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨Z821,Z1868,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4016⟩⟩,⟨⟨Z175,(R u82 Z1103 82),(R (R Z2115 u97 97) u121 121),Z3500⟩,⟨(R u65 Z443 65),(R u95 Z1372 95),Z2333,Z3739⟩,⟨Z652,(R u98 Z1736 98),(R u56 Z2654 56),Z3902⟩,⟨(R u82 Z912 82),(R Z1901 u97 97),Z2981,Z4039⟩⟩,⟨⟨(R u65 Z231 65),Z1182,Z2179,Z3575⟩,⟨(R u15 Z517 15),Z1453,(R u63 (R u15 Z2392 15) 63),Z3789⟩,⟨(R Z721 u110 110),Z1777,(R (R Z2721 u55 55) u61 61),Z3926⟩,⟨Z952,Z1965,(R (R Z3121 u108 108) u123 123),Z4063⟩⟩,⟨⟨(R u15 Z308 15),Z1236,Z2230,Z3620⟩,⟨Z548,Z1506,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3835⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 Z1810 34),(R u56 Z2767 56),Z3952⟩,⟨(R u82 Z999 82),Z2016,Z3317,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4144,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1058,(R u57 Z2070 57),Z3462⟩,⟨Z402,(R u82 Z1323 82),(R Z2300 u61 61),Z3697⟩,⟨(R u15 Z620 15),(R u32 Z1620 32),Z2623,Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4022⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1115 82),(R u34 Z2122 34),Z3521⟩,⟨(R u65 Z452 65),(R Z1391 u123 123),Z2339,Z3749⟩,⟨Z664,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2665 56),Z3908⟩,⟨Z922,(R u34 Z1910 34),(R Z3015 u121 121),Z4044⟩⟩,⟨⟨(R u65 Z238 65),(R u56 (R u32 Z1191 32) 56),(R Z2193 u59 59),Z3589⟩,⟨(R u15 Z524 15),(R (R Z1470 u31 31) u61 61),(R u63 Z2399 63),Z3801⟩,⟨(R u15 Z726 15),Z1781,Z2732,Z3931⟩,⟨Z963,(R Z1983 u55 55),Z3194,Z4083⟩⟩,⟨⟨(R u15 Z317 15),Z1247,Z2235,Z3637⟩,⟨(R Z560 u79 79),(R u32 Z1515 32),Z2488,Z3841⟩,⟨(R u15 Z784 15),(R u98 Z1828 98),Z2788,Z3960⟩,⟨(R u82 Z1009 82),(R u56 Z2025 56),Z3323,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
