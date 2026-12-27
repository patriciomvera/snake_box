import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136902151184537) (lf 4501537041969656250418) (lf 141838208024582)) (node (lf 7674638247921714299016) (lf 1646665) (lf 2048222) (lf 7674638247921714299016)) (node (lf 270365) (lf 6241853525) (lf 102266258800686) (lf 270365)) (node (lf 62125695688721) (lf 128108608643239) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13356032135) (lf 4362575931) (lf 1675405039932162132) (lf 13356032135)) (node (lf 1237015) (lf 129206509461643) (lf 3178821) (lf 1237015)) (node (lf 1368103) (lf 14967005383) (lf 133053121708086) (lf 1368103)) (node (lf 12550824083) (lf 136355549880520) (lf 12550824083) (lf 12550824083))) (node (node (lf 13624270987) (lf 516143) (lf 545000433883349048) (lf 13624270987)) (node (lf 119307817394327) (lf 495439944778039310) (lf 95667175669776) (lf 119307817394327)) (node (lf 58827831894059) (lf 16711885013) (lf 136352327729216) (lf 58827831894059)) (node (lf 2007189) (lf 1126029664986939562) (lf 2007189) (lf 2007189))) (node (node (lf 113809185431691) (lf 178126521466952) (lf 8255266875) (lf 113809185431691)) (node (lf 102265051635850) (lf 132505178595529) (lf 1245208) (lf 102265051635850)) (node (lf 4058562945784431853582) (lf 1827023) (lf 131957099724906) (lf 4058562945784431853582)) (node (lf 100617260679318) (lf 7449960495) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 9799024774) (lf 4501284810151336230938) (lf 134706483716307) (lf 9799024774)) (node (lf 3422773267) (lf 14027399367) (lf 3293443) (lf 3422773267)) (node (lf 270353) (lf 16443416787) (lf 126455514972206) (lf 270353)) (node (lf 106114751783057) (lf 127558852821158) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 109960827576454) (lf 12953559227) (lf 16712114389) (lf 109960827576454)) (node (lf 3691175955) (lf 14027432139) (lf 3342663) (lf 3691175955)) (node (lf 100617059360903) (lf 122060287918278) (lf 1523770) (lf 100617059360903)) (node (lf 133603213631667) (lf 4501501009324950700074) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 86321394720907) (lf 292768064666468384) (lf 136904835801273) (lf 86321394720907)) (node (lf 7969822186296669536392) (lf 999913480378728590) (lf 113259361976336) (lf 7969822186296669536392)) (node (lf 129205167055019) (lf 16711884953) (lf 131955220676686) (lf 129205167055019)) (node (lf 65424767508503) (lf 7584194637) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 113811198697611) (lf 14228750536) (lf 138004951548090) (lf 113811198697611)) (node (lf 121506840682645) (lf 132505178546321) (lf 133051108442136) (lf 121506840682645)) (node (lf 97318524510351) (lf 5906235424) (lf 136355548954736) (lf 97318524510351)) (node (lf 66524279136281) (lf 62129856716849) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 2582715319200744800263) (lf 138001260109995) (lf 1126034063570518226) (lf 2582715319200744800263)) (node (lf 12013723795) (lf 15638077641) (lf 3178789) (lf 12013723795)) (node (lf 88521223381137) (lf 16443482325) (lf 136351119769646) (lf 88521223381137)) (node (lf 131954281685166) (lf 66528037642343) (lf 131954281685166) (lf 131954281685166))) (node (node (lf 5033385995) (lf 4362592315) (lf 7986896999) (lf 5033385995)) (node (lf 100615582834823) (lf 15906513101) (lf 3318163) (lf 100615582834823)) (node (lf 100067236438150) (lf 122059885166742) (lf 133053390143546) (lf 100067236438150)) (node (lf 1548467) (lf 130307900334251) (lf 1548467) (lf 1548467))) (node (node (lf 1140973575) (lf 106115557105825) (lf 1121530463204868280) (lf 1140973575)) (node (lf 3959660571) (lf 5436465229) (lf 131951059927056) (lf 3959660571)) (node (lf 128655344124075) (lf 1810525) (lf 1917034) (lf 128655344124075)) (node (lf 4353710854812276670486) (lf 15906717900) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 927837190414786698) (lf 1468229558448218118) (lf 67077457805372) (lf 927837190414786698)) (node (lf 8117414157133615939732) (lf 1080978823225868432) (lf 105563585773596) (lf 8117414157133615939732)) (node (lf 96768768688270) (lf 194621209395299) (lf 96768768688270) (lf 96768768688270)) (node (lf 12416639129) (lf 132506789224625) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 11208351879) (lf 1126003273486450842) (lf 1126033512673722546) (lf 11208351879)) (node (lf 14161436819) (lf 1663051) (lf 3326247) (lf 14161436819)) (node (lf 88521156264080) (lf 14564352151) (lf 1490998) (lf 88521156264080)) (node (lf 1378164161762451474) (lf 136904835915977) (lf 1378164161762451474) (lf 1378164161762451474))) (node (node (lf 11476770955) (lf 4228341807) (lf 66528440393785) (lf 11476770955)) (node (lf 12282159239) (lf 1695823) (lf 3187075) (lf 12282159239)) (node (lf 3825541159) (lf 8120901705) (lf 126456722931776) (lf 3825541159)) (node (lf 1515669) (lf 138004481532075) (lf 1515669) (lf 1515669))) (node (node (lf 3154239495) (lf 106115490054304) (lf 1007723) (lf 3154239495)) (node (lf 102814874558611) (lf 5436465169) (lf 100065759117336) (lf 102814874558611)) (node (lf 1433647) (lf 14832795852) (lf 128658296356966) (lf 1433647)) (node (lf 101167352135846) (lf 7584211023) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 114909770817679) (lf 13893165191) (lf 974911) (lf 114909770817679)) (node (lf 34087008157718) (lf 14295916691) (lf 128653330300956) (lf 34087008157718)) (node (lf 35737416622125) (lf 16242262243) (lf 35737416622125) (lf 35737416622125)) (node (lf 136901614297241) (lf 132506722107568) (lf 136901614297241) (lf 136901614297241))))) (node (node (node (node (lf 1138823) (lf 1531963) (lf 138005152948451) (lf 1138823)) (node (lf 7674638256168252850316) (lf 5436416071) (lf 3162371) (lf 7674638256168252850316)) (node (lf 2214797329) (lf 7852466261) (lf 105564793733166) (lf 2214797329)) (node (lf 62126769446957) (lf 128108608413863) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 7305658333200028598407) (lf 4094124061) (lf 136905641320661) (lf 7305658333200028598407)) (node (lf 1677910035) (lf 113263389532298) (lf 3195205) (lf 1677910035)) (node (lf 56628540203047) (lf 14967005335) (lf 136351656640566) (lf 56628540203047)) (node (lf 16308986035) (lf 1925227) (lf 16308986035) (lf 16308986035))) (node (node (lf 11476885643) (lf 1581121) (lf 545000433883217976) (lf 11476885643)) (node (lf 6789122479188201341064) (lf 495439394686681102) (lf 100065222246416) (lf 6789122479188201341064)) (node (lf 58827026554891) (lf 14564368537) (lf 1687630) (lf 58827026554891)) (node (lf 1098981675520901268) (lf 1126029114627145898) (lf 1098981675520901268) (lf 1098981675520901268))) (node (node (lf 96216999387271) (lf 1679561) (lf 16846315755) (lf 96216999387271)) (node (lf 102264984453258) (lf 114912858284177) (lf 126454038577176) (lf 102264984453258)) (node (lf 4058562945784431820814) (lf 6174736464) (lf 133056611369066) (lf 4058562945784431820814)) (node (lf 1515577) (lf 7449927759) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1105927) (lf 4501284810151336165402) (lf 138005018599603) (lf 1105927)) (node (lf 10134659219) (lf 14564270279) (lf 3326211) (lf 10134659219)) (node (lf 532513) (lf 14295916693) (lf 128654538260526) (lf 532513)) (node (lf 132504104607919) (lf 127558852591782) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 109961364447366) (lf 106115557187741) (lf 8121147507) (lf 109961364447366)) (node (lf 3691175943) (lf 14832738507) (lf 3293515) (lf 3691175943)) (node (lf 127005875364007) (lf 122060287918230) (lf 126456320278586) (lf 127005875364007)) (node (lf 133602945163411) (lf 4501501008774590709802) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 112710479126669) (lf 292768064398032928) (lf 136905574121688) (lf 112710479126669)) (node (lf 7969822190145161576584) (lf 999913480378695822) (lf 1179664) (lf 7969822190145161576584)) (node (lf 129204361715851) (lf 136903762026649) (lf 133054732320846) (lf 129204361715851)) (node (lf 4353710855362368127014) (lf 7584194605) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 113811198697607) (lf 1630279) (lf 67077994807388) (lf 113811198697607)) (node (lf 121508719763613) (lf 941365585509941392) (lf 136349643374616) (lf 121508719763613)) (node (lf 97318524477583) (lf 1859683) (lf 136355683172466) (lf 97318524477583)) (node (lf 66524816023593) (lf 132507057856721) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 9597689991) (lf 138001260044443) (lf 1126034063570518194) (lf 9597689991)) (node (lf 14161207443) (lf 14027399305) (lf 3309861) (lf 14161207443)) (node (lf 106113677893785) (lf 16443416725) (lf 102266795671606) (lf 106113677893785)) (node (lf 131953275027600) (lf 62129454243913) (lf 131953275027600) (lf 131953275027600))) (node (node (lf 5033517067) (lf 4362592311) (lf 7986896951) (lf 5033517067)) (node (lf 10268893319) (lf 15906611405) (lf 3342691) (lf 10268893319)) (node (lf 126455515504774) (lf 1777753) (lf 136351925076026) (lf 126455515504774)) (node (lf 1466517) (lf 138004616011947) (lf 1466517) (lf 1466517))) (node (node (lf 3154255887) (lf 106115288670369) (lf 136904768684216) (lf 3154255887)) (node (lf 3959644179) (lf 5436465225) (lf 136349106503696) (lf 3959644179)) (node (lf 128654538793098) (lf 761941) (lf 1966192) (lf 128654538793098)) (node (lf 101717107957911) (lf 16108069068) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 927837190414786694) (lf 13893181639) (lf 1007735) (lf 927837190414786694)) (node (lf 8117414155484147122316) (lf 1728595) (lf 113260167282716) (lf 8117414155484147122316)) (node (lf 96768768655502) (lf 133606435250403) (lf 96768768655502) (lf 96768768655502)) (node (lf 16711622839) (lf 132506990739664) (lf 16711622839) (lf 16711622839)))) (node (node (node (lf 13355835527) (lf 1126003273486385306) (lf 2007157) (lf 13355835527)) (node (lf 7748434236364146507923) (lf 1486246156249423882) (lf 3162411) (lf 7748434236364146507923)) (node (lf 105563922071696) (lf 14967054535) (lf 126456051843126) (lf 105563922071696)) (node (lf 12550856883) (lf 136905372803273) (lf 12550856883) (lf 12550856883))) (node (node (lf 13624254603) (lf 516155) (lf 66528440164409) (lf 13624254603)) (node (lf 819738705199775878) (lf 61028331806735) (lf 3219847) (lf 819738705199775878)) (node (lf 3825606697) (lf 5973286937) (lf 128655746220096) (lf 3825606697)) (node (lf 2007225) (lf 1126029664987136202) (lf 2007225) (lf 2007225))) (node (node (lf 5301723143) (lf 106115489988768) (lf 1007675) (lf 5301723143)) (node (lf 102814874558603) (lf 7583965201) (lf 102264782405656) (lf 102814874558603)) (node (lf 26941189316623) (lf 121510263619740) (lf 131956831289446) (lf 26941189316623)) (node (lf 101167352135830) (lf 7584210991) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 114910844559497) (lf 127007486173319) (lf 909375) (lf 114910844559497)) (node (lf 34087008157710) (lf 16309182611) (lf 133051376877596) (lf 34087008157710)) (node (lf 35737416622121) (lf 4353927054535982596166) (lf 35737416622121) (lf 35737416622121)) (node (lf 12953526425) (lf 1085497268139327664) (lf 12953526425) (lf 12953526425))))) (node (node (node (node (lf 1204359) (lf 33539064422427) (lf 138005152948435) (lf 1204359)) (node (lf 7674638256168252833928) (lf 5973286983) (lf 3187075) (lf 7674638256168252833928)) (node (lf 270361) (lf 14564368595) (lf 113261375242286) (lf 270361)) (node (lf 62126769446953) (lf 127008828350631) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 84122371432583) (lf 4362575917) (lf 16712114419) (lf 84122371432583)) (node (lf 1677910023) (lf 128656552321162) (lf 3293509) (lf 1677910023)) (node (lf 10846928735012546469894) (lf 14161600663) (lf 105565599039546) (lf 10846928735012546469894)) (node (lf 16308920467) (lf 58830516477995) (lf 16308920467) (lf 16308920467))) (node (node (lf 13624369291) (lf 292768064666533936) (lf 545000433077911608) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 999913480378728646) (lf 102264245534736) (lf 7969714099905612644488)) (node (lf 10994520702001000833034) (lf 16711885001) (lf 126457662455886) (lf 10994520702001000833034)) (node (lf 1499191) (lf 1941613) (lf 1499191) (lf 1499191))) (node (node (lf 113809185431687) (lf 1745097) (lf 16846315707) (lf 113809185431687)) (node (lf 1286173) (lf 132505178595473) (lf 128653061865496) (lf 1286173)) (node (lf 4058562945234340462606) (lf 6174736416) (lf 136355146301546) (lf 4058562945234340462606)) (node (lf 35737953558553) (lf 7449927727) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 2617434119) (lf 138001394393267) (lf 138005018468531) (lf 2617434119)) (node (lf 14161191059) (lf 15638012103) (lf 3350935) (lf 14161191059)) (node (lf 4362346525) (lf 14832836821) (lf 131953073193006) (lf 4362346525)) (node (lf 132503030849681) (lf 127008761233574) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 5033287691) (lf 12685107357) (lf 8121147495) (lf 5033287691)) (node (lf 100615582834835) (lf 15906480331) (lf 3342675) (lf 100615582834835)) (node (lf 127005338427527) (lf 118761350283414) (lf 128655343566906) (lf 127005338427527)) (node (lf 133603213598867) (lf 138004616012003) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 112159850864778) (lf 106115557171377) (lf 136905574121656) (lf 112159850864778)) (node (lf 7969822190145161560200) (lf 999912930287337614) (lf 126453501706256) (lf 7969822190145161560200)) (node (lf 129205167022219) (lf 136903761928345) (lf 136353267253326) (lf 129205167022219)) (node (lf 4353710855362368126998) (lf 132507057873101) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 783705509597364358) (lf 56630151028807) (lf 67077994807356) (lf 783705509597364358)) (node (lf 6936696433977169445004) (lf 1080978823360118928) (lf 100066027552796) (lf 6936696433977169445004)) (node (lf 96218744414351) (lf 63229100089443) (lf 96218744414351) (lf 96218744414351)) (node (lf 66524816023577) (lf 132507057856689) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 11208302727) (lf 846779546229620890) (lf 1126034063570387122) (lf 11208302727)) (node (lf 12013756563) (lf 15638143177) (lf 3326245) (lf 12013756563)) (node (lf 106113677893777) (lf 14967054547) (lf 105565330604086) (lf 106113677893777)) (node (lf 1466419) (lf 136905372803303) (lf 1466419) (lf 1466419))) (node (node (lf 9597722763) (lf 4362592303) (lf 7986798647) (lf 9597722763)) (node (lf 12282175639) (lf 14832738445) (lf 3309941) (lf 12282175639)) (node (lf 126456052375686) (lf 8120901717) (lf 113262583201856) (lf 126456052375686)) (node (lf 2007219) (lf 138004481728715) (lf 2007219) (lf 2007219))) (node (node (lf 5301739535) (lf 869298094524989600) (lf 2056315) (lf 5301739535)) (node (lf 3959644171) (lf 62127843434569) (lf 85772107743256) (lf 3959644171)) (node (lf 128655344099466) (lf 761933) (lf 1982578) (lf 128655344099466)) (node (lf 101717107859607) (lf 7584211051) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 88520417992841) (lf 15503794375) (lf 1007727) (lf 88520417992841)) (node (lf 8117414157133615890572) (lf 185823102918674) (lf 1277980) (lf 8117414157133615890572)) (node (lf 96218677297294) (lf 15705358563) (lf 96218677297294) (lf 96218677297294)) (node (lf 106115288719513) (lf 132506990739632) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 11208417415) (lf 1126002723126591642) (lf 8121131123) (lf 11208417415)) (node (lf 10537345173) (lf 129206509478091) (lf 3162419) (lf 10537345173)) (node (lf 105563922038928) (lf 14967054487) (lf 128655075131446) (lf 105563922038928)) (node (lf 12282388627) (lf 131957033582792) (lf 12282388627) (lf 12282388627))) (node (node (lf 10403045515) (lf 4228309039) (lf 66528305946681) (lf 10403045515)) (node (lf 1253401) (lf 495439944778072134) (lf 83572547584016) (lf 1253401)) (node (lf 1400875) (lf 8120901657) (lf 131954281152576) (lf 1400875)) (node (lf 1548437) (lf 1126029664987136170) (lf 1548437) (lf 1548437))) (node (node (lf 5301985295) (lf 106115221553312) (lf 8255332459) (lf 5301985295)) (node (lf 85772310036618) (lf 132505178595533) (lf 105563317338136) (lf 85772310036618)) (node (lf 2287612463763440320526) (lf 14832795804) (lf 133056342933606) (lf 2287612463763440320526)) (node (lf 828762948696850582) (lf 7449960551) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 114910844690577) (lf 15503777927) (lf 67078129041470) (lf 114910844690577)) (node (lf 34087008124942) (lf 133055135768722) (lf 136349911810076) (lf 34087008124942)) (node (lf 35737416622097) (lf 4353927054535982596134) (lf 35737416622097) (lf 35737416622097)) (node (lf 16711688377) (lf 1990771) (lf 16711688377) (lf 16711688377))))) (node (node (node (node (lf 1204363) (lf 4501284810151336230954) (lf 138005152948403) (lf 1204363)) (node (lf 1812127763) (lf 5973286921) (lf 3227907) (lf 1812127763)) (node (lf 4362346513) (lf 14832804051) (lf 1425454) (lf 4362346513)) (node (lf 62126769446929) (lf 127558852821190) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 110511187435657) (lf 4362575901) (lf 16443662549) (lf 110511187435657)) (node (lf 3691192343) (lf 6241755211) (lf 3342661) (lf 3691192343)) (node (lf 10847144912192706764806) (lf 14966907031) (lf 113262180548666) (lf 10847144912192706764806)) (node (lf 102816619585683) (lf 4501501009324950700106) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13624500363) (lf 292768064666533920) (lf 136905641238745) (lf 13624500363)) (node (lf 7969822190145161576596) (lf 936862535504150670) (lf 105562780467216) (lf 7969822190145161576596)) (node (lf 102816082649227) (lf 14564270233) (lf 128656685744206) (lf 102816082649227)) (node (lf 65424767508519) (lf 7584194667) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 113811198713999) (lf 1745101) (lf 16846250171) (lf 113811198713999)) (node (lf 121506840682651) (lf 132505178579089) (lf 131951596797976) (lf 121506840682651)) (node (lf 97318524510375) (lf 6174670880) (lf 133057014022256) (lf 97318524510375)) (node (lf 66524816023607) (lf 7449731119) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 4764917767) (lf 138001394393259) (lf 133605898215603) (lf 4764917767)) (node (lf 10403111059) (lf 14564335817) (lf 3244315) (lf 10403111059)) (node (lf 4362346521) (lf 16443449557) (lf 133052584837166) (lf 4362346521)) (node (lf 132504104607889) (lf 1908841) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 2885902347) (lf 12953559197) (lf 8121147447) (lf 2885902347)) (node (lf 10268893331) (lf 14832771277) (lf 3211609) (lf 10268893331)) (node (lf 127005875298439) (lf 122060287819926) (lf 131953878499386) (lf 127005875298439)) (node (lf 1515699) (lf 130307900334283) (lf 1515699) (lf 1515699))) (node (node (lf 1171471) (lf 106115557171361) (lf 136905573990584) (lf 1171471)) (node (lf 1269787) (lf 1712209) (lf 128652524994576) (lf 1269787)) (node (lf 102266259726474) (lf 1117012018828214424) (lf 1884262) (lf 102266259726474)) (node (lf 4353710855362368028694) (lf 16108069098) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 927820697673220230) (lf 56630151012359) (lf 67077994676284) (lf 927820697673220230)) (node (lf 8117288054694580748428) (lf 1080978823360086160) (lf 102265050841116) (lf 8117288054694580748428)) (node (lf 96768768688294) (lf 194620672491619) (lf 96768768688294) (lf 96768768688294)) (node (lf 12953526455) (lf 132507057660081) (lf 12953526455) (lf 12953526455)))) (node (node (node (lf 10134610055) (lf 1126003273486450858) (lf 1099011914909499570) (lf 10134610055)) (node (lf 14161240211) (lf 15638012041) (lf 3309863) (lf 14161240211)) (node (lf 106113677861009) (lf 14564352199) (lf 113261912113206) (lf 106113677861009)) (node (lf 63225878470707) (lf 132506789404873) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 10403029131) (lf 532543) (lf 2039929) (lf 10403029131)) (node (lf 12282159251) (lf 8707854109071898132620) (lf 3252619) (lf 12282159251)) (node (lf 1035927981531652230) (lf 5973385241) (lf 1572928) (lf 1035927981531652230)) (node (lf 1548473) (lf 138004481728683) (lf 1548473) (lf 1548473))) (node (node (lf 5301723147) (lf 106115490054320) (lf 1007731) (lf 5301723147)) (node (lf 10404224881745549475850) (lf 7583965263) (lf 95667712540696) (lf 10404224881745549475850)) (node (lf 4094009387) (lf 761885) (lf 2031736) (lf 4094009387)) (node (lf 100617327796375) (lf 7584211047) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 97317584773263) (lf 15503843527) (lf 974959) (lf 97317584773263)) (node (lf 1812127759) (lf 16309199059) (lf 126454307012636) (lf 1812127759)) (node (lf 1450033) (lf 16242229475) (lf 1450033) (lf 1450033)) (node (lf 136902151184567) (lf 132506990543024) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 13355901063) (lf 1548349) (lf 8121131093) (lf 13355901063)) (node (lf 14295441557) (lf 113813212455051) (lf 3350935) (lf 14295441557)) (node (lf 19596148776) (lf 14564253847) (lf 131953610063926) (lf 19596148776)) (node (lf 16308953267) (lf 136355080093896) (lf 16308953267) (lf 16308953267))) (node (node (lf 11476787339) (lf 516151) (lf 545000433883349080) (lf 11476787339)) (node (lf 101715631349911) (lf 495439944778072078) (lf 85771570872336) (lf 101715631349911)) (node (lf 32438747504683) (lf 12691900403601361141784) (lf 133053792796736) (lf 32438747504683)) (node (lf 2007229) (lf 1062978719843958954) (lf 2007229) (lf 2007229))) (node (node (lf 96216999387275) (lf 630857) (lf 8255332411) (lf 96216999387275)) (node (lf 102265051635858) (lf 114912858316945) (lf 113259898847256) (lf 102265051635858)) (node (lf 4058562945784431853606) (lf 14832730268) (lf 136354877866086) (lf 4058562945784431853606)) (node (lf 101167352037526) (lf 7449960527) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 7674566190327676371080) (lf 1035941177416278150) (lf 2056415) (lf 7674566190327676371080)) (node (lf 1318945) (lf 7852433491) (lf 100067235512366) (lf 1318945)) (node (lf 62126769446959) (lf 4058752127208773959718) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711622809) (lf 4501537042520553046066) (lf 16711622809) (lf 16711622809))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15b60c081870a05 0x15b4260817f098d 0x15be1ec82bc8adb 0x15c61eb83d90a89) (w 0x14222b9c28f04d1 0x14322bac55b07b6 0x15d62ba83d707ca 0x15de2b4833d09cd)) (q (w 0xb222bcc03f00d9 0xd3a2bdc06705be 0xdcc1c3457d851e 0x16061a382688aff) (w 0x160e11a823309fd 0x3f22c2c10b06d1 0xf5c23e4587846e 0x162e0f181da8b13))) (q (q (w 0x15ca2c6c0170595 0x1646165858f8552 0x164e16f82e304d1 0x5d22cac29f04d1) (w 0x4f410d45978292 0x166e09e815e8b33 0x76a2cec17f0495 0x8e4281459f8142)) (q (w 0x168e11f85148b43 0x14a22d2c0b3065d 0xf742ad45a788c2 0x164416645a987aa) (w 0x10b4217851a8b23 0x148c21a855e8b57 0x5040b045ab8b56 0x8d411885008b5b)))) (q (q (q (w 0x16c60d680088b5f 0x10b42aa83730a9d 0x12e424e45b38856 0x66608f81990922) (w 0x12761468383073d 0x91a2dac2210489 0x114a2dbc10b0442 0x8dc12445b98692)) (q (w 0x16f611882488b77 0x3642dfc0db0011 0x129a2e1c5290b83 0x171624a8261091a) (w 0x16022e3c2770589 0x4ac0b745818686 0x38400380de8b93 0x38609581e081bf))) (q (q (w 0x144a2e5c349089d 0x115c23745cd8452 0x128625082608b9f 0x123608f848d0929) (w 0x85a24ac425089d 0x140a2e8c2190086 0x5241e045d3847a 0x10bc2a045d588ce)) (q (w 0x62c12b45d78a2a 0x176e1b983bc8bb3 0xb2c162804100d9 0x177e0d881d88bbb) (w 0x14022d3c5a70aa1 0x177a280c2410476 0x4ac1c545df8256 0x178e09581748bc3))))) (q (q (q (q (w 0x13e22f2c45708f9 0x90428145e7844e 0x51c0b84503846e 0x9040b145e980d2) (w 0xbe617c832a8bd7 0xa441cf45ed8686 0x15822f7c3f707ea 0x85a2f8c3dd07ae)) (q (w 0x17d611485f38336 0x17de05681a703b5 0x17e6147829507f1 0xb3414782a905e1) (w 0xf84286428f8596 0xf5428545fb8ac2 0xf4a2fdc5fb07b6 0x99c17845fd8562))) (q (q (w 0x107422142f184ca 0x180613d82ca8bff 0x82a301c227048d 0x822302c2230282) (w 0x48c2a74607832e 0xcf422146098a32 0x182e16782ca8887 0x424884b90905)) (q (w 0xe3c220460d823e 0x18460bb81628c1f 0x120e24284830001 0x110a242c36d0751) (w 0xf1c238444383d2 0x185620e846e8c27 0x73a30bc1770491 0x5dc12546198242)))) (q (q (q (w 0x7940f384ea8c37 0x166610f85988c3b 0x59230fc2e104d1 0x48c0b146218246) (w 0x18960f3824a8c47 0x7320e5c1970395 0x1002313c1e9014e 0x5f426842f385e6)) (q (w 0x5640bf86298a1a 0x18a62b686288c57 0xcba316c1e90a81 0x9dc166462f84e6) (w 0x7401083308c63 0x18d613982c48c67 0x7431bc021065d 0x18ee1cf83f28c73))) (q (q (w 0x9a231ec2790661 0x6ec229463f860e 0xe7422546418896 0x19160a581748c87) (w 0x96a323c13303c1 0x962324c25d036e 0x19360d7864b8362 0x872327c1a903c1)) (q (w 0x171408f46518352 0x194e20d846e8b8b 0xd761ae826706bd 0x16921afc2db06d1) (w 0xc4420845a58b02 0x110e21784428cab 0x195e23281a90831 0x11f232cc19d03b5)))))) (q (q (q (q (q (w 0xa241c5465b8856 0xacc1e8465d8522 0x19861ca83f88cbf 0xfca331c11304b1) (w 0x118c17e46658cbe 0x6d40df82168ccf 0x19ae02a80fa8cd3 0x19b611d80d101f1)) (q (w 0xe44222c33d0889 0x19c623284808cdf 0x21404180130055 0xd8413b83308ce7) (w 0xb2c00c85dc8ceb 0x19e6216847c8cef 0x106233dc1a90825 0x3f233ec411036a))) (q (q (w 0x534328467f80aa 0xb4c1b4468188c6 0x1a1616c83688d07 0x198a343c35706c9) (w 0x27c06446898456 0x129e2538260813f 0x120227fc23f09fd 0x43c123468b88c6)) (q (w 0x1a3e02780fc8d1b 0xcaa348c2cf06cd 0xb32349c329003e 0x9fc1944695802e) (w 0x7409946938d26 0xd8a34bc1d903b6 0xdcc33e436385ae 0x1a6e1d083868d33)))) (q (q (q (w 0x1052225c3950895 0x98234ec425033e 0x10b421f44a5894a 0x6ec34b469f8722) (w 0x1a8e08283648d43 0xa8a352c33306c9 0x1a9e1de83bb008e 0x1202354c2770651)) (q (w 0x118c34c46ab86c2 0x1ab61ca83f28d33 0xb02357c1ed048d 0x740ec46b184d6) (w 0x7dc22746b383b6 0x171e1b085c68d6b 0x176a314c2430c51 0x2bc2f645db88c6))) (q (q (w 0x18f61b0863c8bdb 0x177a118c2310b69 0x116c302424d849a 0x16de11b85b68b6b) (w 0x7322efc23f0c4d 0x12240004605847e 0x122e24580008913 0x47a000c4870001)) (q (w 0x124c08f44878922 0x9862518260823f 0x982248c4b90935 0x12dc00042618976) (w 0x124e25884aa8003 0x1292244c4b10911 0x127c24c449b8962 0x122e24f848a8933))))) (q (q (q (q (w 0x19aa11cc2390b69 0x10b4337449f8212 0x12961ee847c8947 0x54a255c2b307ed) (w 0x8842de44b18086 0x12e61838654896f 0xb1425dc0410549 0xf441f945b58596)) (q (w 0x896112848c8c4f 0x77a211c4230895 0x186c1fb4655825e 0x19ae0fd82588c37) (w 0x11f2337c3950cc9 0xf6423e46b78866 0x1aee00c80088d73 0x222cfc1950b3d))) (q (q (w 0x107434f46bd8082 0x1b060f1824a8d7f 0x1712361c45f08f9 0x9721e4c3cb0792) (w 0x10c423e45c58326 0x1b1e20d844e8d8b 0xcbc194809305f9 0x9d41cb83868d93)) (q (w 0x1b360da82188d97 0xe1a367c18f04b5 0x7c40ed46d184ea 0x1b560c783f88da7) (w 0xa6a36bc3730775 0xb616082bd005a 0x120214dc10b048d 0x6cc06442bd88aa)))) (q (q (q (w 0xe3414683888db3 0x1b7616b83688db7 0xdcc36b82ab0d4d 0x1b5e13e832e8d4f) (w 0x1b7e10e81b10435 0x22370c0db0435 0x8c2371c0b3015e 0x1202372c18503d6)) (q (w 0x10f423746e788ce 0x7ac0c28244887b 0x11c4237841f0792 0x99413a86c883d7) (w 0xf2605080fc848b 0x97220fc1e3048d 0xb5c1b346e9831e 0x1bb60fb82568dd7))) (q (q (w 0x4c2377c18f07ed 0x1bc61c483870042 0x1bce0f081af03bd 0x163a37ac333089d) (w 0xf341dd458f860a 0xd141a082688777 0x1be619985848def 0x1b5a1ccc3990da1)) (q (w 0xd2c13446d18172 0x80412e434b869a 0x1bee1ca8640869b 0x15ce18682af0ae5) (w 0x51237ec39b0c81 0x7820a2c4870922 0x7cc2274491834e 0xc640ed46ff884a))))))) (q (q (q (q (q (q (w 0x1c0e08783648e03 0x86232ac0b10ca9 0x68c20a47058352 0x112a384c4250e0f) (w 0x6a434b470b884a 0xe661b983988e1b 0xe1a387c3cd04d1 0x6fc12c471184ee)) (q (w 0x9e42c6832e8e27 0x1c5603082cc8b1b 0x2238bc30904d1 0xe54099471980c2) (w 0x114c0fc86f08e37 0x1c7e22e84a48e3b 0x171c2c686bd0595 0x6fc10c472184ee))) (q (q (w 0x24c1974723836a 0x1c8635482770e42 0x1c9613282730d91 0xeea393c03f0591) (w 0x10742e743bb853a 0x1ca600c81308b9f 0x1082395c1f704b1 0xc0e181849b096a)) (q (w 0x11aa210c2a10591 0xab41f943038606 0xfce16e83950b8e 0x187a25ac29d0589) (w 0xb8431a461f85ba 0x171c25d82ca85c3 0x6b410e44bb84ee 0x6960d284148c6b)))) (q (q (q (w 0x1c7231fc2ab0c7d 0xe2a38ec373072a 0xbf2396c12f04f6 0xd0417e472f860a) (w 0x25c04786748e63 0x1cd60ea844e8e67 0x1cde1c382950d35 0xe1a2d8c5b10431)) (q (w 0x6fc2264739872a 0x17fe23c85fe8e77 0x11ba39ec2950741 0xdcc34d46c78d8e) (w 0x7404980088e7f 0x1d0e13c832e8e83 0xcba3a2c1ed0a45 0xb7c15246b18d62))) (q (q (w 0xc142c842df859a 0x1d1e31e8279065e 0x184a3a4c33d06bd 0x185c0b8461388b2) (w 0x1d2e0bf82488c2f 0x1d3606980d50915 0x1d3e0bc817b090d 0x1d460bc817b023d)) (q (w 0x15ea3a9c4310d85 0x5ac098457b853a 0xc1420847558032 0x18c0b94757861e) (w 0x1d6e0c681708eb3 0x1d5a1f7c3ef02e1 0x1a4166475d86e6 0x1d8609a81748ebf))))) (q (q (q (q (w 0x5d23b1c02102e9 0xaa4152476582aa 0xef415682a28ecf 0x8bc33542a38786) (w 0x1dae0d682188ed3 0x19ca3b6c22f04b1 0x104a042c085052e 0x85a339c1a3084a)) (q (w 0x18ea3b7c21b012a 0x134077463b8566 0x9e403282ca809b 0x1dce09081628ee3) (w 0x19023bac36b0755 0x1d041974777873a 0x18641c647798652 0x1dee397832e8c33))) (q (q (w 0xb2a3bec0910011 0x163c19747678ece 0xa2c13f458f8596 0x18323bfc3310656) (w 0x61c25b460d82ae 0x1e0609581de830f 0x742221c41d0885 0x4c41c647838242)) (q (w 0x18f4182832e8263 0x9dc1c6478584f2 0x4c613b81308f0f 0xcc23c4c1330de5) (w 0x163c33a478b8ef6 0xe2a2c7c2770c62 0x6c1c6478d84ee 0x4840b2478f8032)))) (q (q (q (w 0x1e4e090815e8f23 0xa923cac3950711 0x17e43874797876a 0xef415683c28e1f) (w 0x17402984c88f33 0x160c2e985148f37 0x174e02e80fc8b07 0x131a3cec17f0b75)) (q (w 0x344279479f8212 0x42c3cf47a18a4e 0x1e641e983bc8f3f 0x5bc01e86ba877b) (w 0x8ec28943d382e2 0x90427f46bb847e 0x86c3b783d289ff 0x168e11b85a28f33))) (q (q (w 0xf423d1c1fb03e2 0x1e961fa83f90562 0x85a2d0c5a10a49 0x15223d3c1af036e) (w 0x13523d4c2d905b6 0x13823d5c4fd067a 0x16823d6c557067a 0xcf434245a18b5e)) (q (w 0x1a1609481e08b5f 0x852151c4670545 0x11943b547af835e 0x1ec61ab84f48ed7) (w 0xcf42ff47b386ca 0x1e2e232878a8bff 0x9623dac46702a5 0x173412c47b78452)))))) (q (q (q (q (q (w 0x8fc26c87a30b9b 0xa8a3dcc2030b46 0x5241e142a38292 0x1ef611f851e8f77) (w 0x1dac23280970829 0x168c10185cc8f7f 0x1d243dc45cd847e 0x62426181fd0a46)) (q (w 0x13fc2d1818b0f7a 0x13fc0c484c30206 0x168c2e6823f0f72 0x40e2d1822904b6) (w 0x130e0b781490f49 0x119c23283790711 0x5c00e81728b9b 0xdda3dcc77d0e93))) (q (q (w 0x1ef61e083bf08c6 0x113422782950739 0xbb413182ee8f83 0xbae13382ea85db) (w 0x862177c16703b1 0x6d40df86690086 0xe541fa47c388fe 0x6bc2ec84fe8f8b)) (q (w 0xba413447c78336 0x1a4035877c8f93 0x1f2e0b981d903be 0x1cf21bdc43106f5) (w 0xa2c2bf47cd8892 0xe5c134428b852a 0x7dc0ec4295879a 0x1f3e14883a0872f)))) (q (q (q (w 0x7623e8c1f708a5 0xa3434947d3836a 0xfc0b747d58652 0xc3c387403f82e6) (w 0xc3e22987a5089a 0x1c3e100822b04b1 0x9a23ebc1490cd1 0xac41e047d98852)) (q (w 0x8e606882388fb7 0x88e11180d10411 0x1aea2d6c3e10b59 0x118c3ae41038206) (w 0x18c61b086308ebb 0x1c3a3b4c1130ed1 0xd84354470f8226 0x18d623286348d53))) (q (q (w 0x1dc2170c36105c1 0x1194339477186c2 0x1e161b087848ce7 0x1632342c0b90d09) (w 0xd84392458d86c2 0x1e2e23f878a8e4b 0x163a25dc3610975 0x434343458f86c2)) (q (w 0x1a1e23186a6821b 0x1672353c3d508f9 0x10bc30c459d846a 0x1c400180728c33) (w 0x1ce1a2872480e3 0x1f1a392c1ad0f7d 0x115c32d47bf8362 0x1f7608786ae8f8f))))) (q (q (q (q (w 0x1a9a3a3c3610e8d 0x10c438f46a788b2 0x1f7e09486f28e3f 0x4d23f0c22708dd) (w 0x5523f1c0210706 0x95a3f2c16f007e 0x98c1e847e783de 0x1fae1dc81708fd3)) (q (w 0x95c3f6c1b103b5 0x5c0ef47ef83de 0x1fa63f4839e8fe3 0x77c3f9c12b0f81) (w 0xe2436d83a08feb 0x1fde0f782588db7 0x7623fcc3950899 0x6d40ed47fb833a))) (q (q (w 0xe3c22247fd889a 0x200604780dc8fff 0x148a401c2290bb1 0x1dac29081fd0bfe) (w 0x136440181e3049e 0x1aec047823f015e 0x7bc081424f816e 0xaa081c18b04ba)) (q (w 0xd0435a402b852e 0xa44173839f04d2 0xe43d2802b0102 0x46402f81710296) (w 0x62c01f812b0e92 0x240df822f016a 0x7bc2ec818b0e92 0x8fc28c8103049e)))) (q (q (q (w 0x1aec3d188028073 0xe3c23c84448103 0x148c0f184d90986 0x1764040818b03fa) (w 0x93e11f86bb0452 0x1e940c587e90bdd 0x5c40a482918316 0x7f4127812d0032)) (q (w 0x1aec11485d90316 0xe7e1728118849f 0x78c29187ff0f49 0x11e411485d903fa) (w 0x8fc04084d90316 0x1efc10a44458d76 0x1eba261c6bb007a 0x1764261800901b2))) (q (q (w 0x5c412786bb0456 0x8a43b744c38316 0x119c127805f0012 0x1aec222814902e2) (w 0x52426181190316 0x20408186bb088a 0xe40c587ee8103 0x1efc28040398102)) (q (w 0x1ed410c40818072 0x40e003808f042a 0xe1c1bc831d0dcd 0x11340998425063e) (w 0x76400e871b0fa2 0x14040fb808103b6 0x862040c03909fe 0x93e11485f50962)))))))) (q (q (q (q (q (q (q (w 0x130428885af0a09 0x18c407f824109ae 0x740998579008e 0x111627f81d903b6) (w 0x111410a80db0231 0x63c12c80810a02 0x76400e800904ae 0x13fc0f781db0206)) (q (w 0xe428087bf0452 0x14043df81db016a 0xe601c84ff03de 0x85a040c0b503b5) (w 0x4ac36d444588ca 0x5160ab81448963 0x1e620abc23f0a31 0x1baa260c4670292))) (q (q (w 0x29424544c381fe 0x93e0cd824e89af 0x15e6116819b0429 0x77a222c1a90889) (w 0x66c0ed45af803e 0xdd413e838a8bff 0x1c6e00c87f08d77 0x15e23b5c12902e9)) (q (w 0x1fa43d2457981b6 0x1e6605b81da8edf 0x112a3d1c12b03b1 0xe5418e84530376) (w 0x1ed620e87e08f5f 0x150a3dfc1b703b5 0x8ec10547e186c2 0xf941f085588fd3)))) (q (q (q (w 0x1fc606884f48fdf 0x8ec2d647ff81f6 0x20161ca86f09007 0xfa303c45f0c0d) (w 0x11742964807826a 0x10cc0e6445f88be 0x10cc0e541cd832e 0x11fc31c41cb8476)) (q (w 0x202611d81608c73 0x202e1f0814100a6 0x822406c2e507f1 0x79434642098476) (w 0x7fc0f980ba8d1b 0x17aa407c0070006 0xd62408c3e700ba 0x3b607880ed0096))) (q (q (w 0x14f2409c23b08f9 0x15622b6c62b0ada 0x58c2d6851d0246 0xf9c1f085468c57) (w 0x6460c88082902b 0x105240bc18904b5 0xd4c24d48198352 0xd541a984a68937)) (q (w 0xce619c86829037 0xb2a24dc3550935 0x1943004683809e 0x20760a581708c03) (w 0x1d9240fc06902e1 0x10e4123482180d6 0x10e4239846e8873 0x11be06a84828873))))) (q (q (q (q (w 0x91a241c1770461 0xf02411c2210476 0x9a2412c3cd053a 0x79c4114827804e) (w 0x20ae02781729053 0x20b621281fd089d 0xba41a5842304d1 0x88a1a5c66105ce)) (q (w 0x1762111c45b0476 0xfe2417c1b1035e 0x4d2149c2970526 0x8ec30342978032) (w 0x20c61f2847c8c0f 0x12da419c23b086a 0xacc134483582fe 0x203241bc3f70bf2))) (q (q (w 0x34c237480d831e 0x962243c48708df 0xc3441b483983fa 0x10e621c847c906f) (w 0x98613084af067d 0x1f2219fc1e30535 0x2240cc42e785ce 0x22611d820b040e)) (q (w 0x1e040ec803f0f71 0x8ec3a941998256 0x82e0da87c0840f 0x3f407d800f08dd) (w 0x12be2cf80f8801f 0x1d4e0d881b703b1 0x13ea187c30f07e9 0x17c42ac47b9883a)))) (q (q (q (w 0x79c12345a98b52 0x1f2622c85508be3 0x189241dc4570aa9 0x16640b0483d82fa) (w 0x4840ae45998492 0x28410d81df027a 0x3ec07e821f019e 0x1b820aec47f0492)) (q (w 0x123c06b46e1828e 0xf240ed40018002 0x123e0b9850681af 0x5dc027812102b6) (w 0x20fe11384f282b7 0x592420c7b106cd 0x1ac0ba4843805e 0x211e1ea8552908b))) (q (q (w 0x1522424c1b5089d 0x1342425c3df07aa 0x1ea63d484c905ae 0x21361f383e50a89) (w 0x8622e8c47f0ba1 0x39e23f80eb01ce 0x3ae1b482d90a85 0x1d1630e874509b1)) (q (w 0x187630e862d09b9 0x3f2311c3e50c45 0x54a0adc62502b6 0x18b623f82170ba2) (w 0x1522427c3510d49 0x73a428c3e707b6 0x1bac2a9415b82b6 0x11fc11686cc839f)))))) (q (q (q (q (q (w 0x1e6c2c180fb019e 0x3fc1a4844f0a0e 0x1b3608d836103fe 0x2bc04b827f0659) (w 0x1f0c39180dd000a 0x113c0e7839b072a 0x7fc1a4847f0b72 0x444391c7b10fc2)) (q (w 0x1b361b080ff0d9a 0x214e1b382d90995 0x132c2ab883d0a31 0x180a41ec0ff0a6e) (w 0x180e2ab84f503ce 0x146242ac2270871 0x20f408885370c06 0x160c28380ff0d9a))) (q (q (w 0x1b360cd80808c07 0xcb241ec60303f2 0x77a42bc38305fa 0x78c0ae47738ee6) (w 0x1e420aec79b0496 0x1e46222864f027a 0x141c0ae817d0995 0x1e4605a879082bb)) (q (w 0xd8430180ff02b9 0x107a0aec5370a06 0x6a43c88081043e 0xf9c42a84f48f23) (w 0x89c2e748559076 0x155c3c8885490b3 0x1f841f387b100ba 0x20f4281850701fe)))) (q (q (q (w 0x14dc0ae81110c06 0x140e33684f282bb 0x180e07e80a10ee5 0x1dce07d846f0e9d) (w 0x81607d820502c1 0x2023c8c17d096d 0x77a41ec1f91092 0x58c125812103c6)) (q (w 0x14a43c884ca90ab 0x1e460ae850701fe 0x1f8242dc3e70fc1 0x13f242ec7ff00ba) (w 0x14a242fc4ed085e 0x168428380ff10ba 0x14dc3c8811102ba 0x16861ca845282bb))) (q (q (w 0x11f23c8c10b0b75 0x68c316485d846e 0x218611b824a8c5b 0x8dc0ad48638216) (w 0x11fc2cc415b8216 0x154422e85548b33 0x21960cd869688bb 0x219e001800501c5)) (q (w 0xd623ecc7d9089d 0x20d42a448698622 0x15340f3815a90d7 0x56e08582370ba6) (w 0x81608582370409 0x21b61ca81ff0b71 0x31a42dc85b0a0d 0x1662437c1db0366))))) (q (q (q (q (w 0x42c11b80fb019e 0x21c60e388108b33 0x1666283805d0b31 0x21ce2a781231021) (w 0xafc091828304e1 0x4f401881650586 0x89410d80010952 0x80c23f821f044e)) (q (w 0xd2c2aa421b819e 0x217421a84330a9e 0x216c28c85530996 0x16640be817f02ee) (w 0x9c6283885b0fc2 0x609188430001 0x2ac00080e50e45 0x153c07e80fb0152))) (q (q (w 0x116441d85510e3a 0xd2410183610216 0x154c28c827100ba 0x216c3f0859902fe) (w 0x4ca000c2370a0e 0x540d4831310ae 0x16e422780cb018e 0x7e40ef81db0bee)) (q (w 0x5741a48001016a 0x79c43140018aae 0x576215854a81cb 0x3ea138c1a90da5) (w 0x56c05480ab0436 0x1741b0810b0536 0x5ec28c82370a0e 0x14640f3842f01ca)))) (q (q (q (w 0x421b85070fc2 0x8dc2f840a990b6 0x15520adc10b01cb 0x2d442e842b04e2) (w 0x642d80010152 0x405a82711075 0x2ac3b940018152 0x42c11b85d3040a)) (q (w 0x1f84294850700ba 0xe5419f85b88153 0x1d2c41985530a9e 0x42c11b85070152) (w 0x14a428c845b0a52 0x216c2ab8349107a 0x7c40cf80808153 0x2a600080a8840b))) (q (q (w 0x206c169800f0581 0xf9c08582370872 0x5e43a7848d00ba 0x1f84110879102f6) (w 0x405485070a52 0x2a622d8528801f 0x22000c001001e 0x822007c5d10d66)) (q (w 0x8d423e42098b3e 0x9c640a847c8437 0xa0e2a383c70a91 0xb0e28b81e70a99) (w 0x14da189c4250ff1 0x175c23e40018002 0xd2e212844c867f 0x13c221cc3e50cf1))))))) (q (q (q (q (q (q (w 0x10c428d44598202 0x9c428344a98866 0x14c4230856284e3 0x10cc28c445f88be) (w 0x158e10085b889e3 0x13d402e81010ffd 0x14622ccc5290a86 0x12fa2cfc557085e)) (q (w 0x31a25fc1010212 0x15822f8c323062a 0x21022fbc52f0282 0x8a433546798f52) (w 0x2d436c80808cd7 0x1b6608b86e88da7 0x149a38ec1b10101 0x45c335472380ba))) (q (q (w 0x1d2e21885588cd7 0x13fc28387690b31 0x404336474f8002 0x116c22b85308ee7) (w 0x20ce11482568f23 0x1ec441ec8530fc1 0x1a24114825901fe 0x7ec000874f0cd6)) (q (w 0x7d438e466b8002 0x13ca3a7c0010cd6 0x58c1f385270446 0x77c0ca81210f36) (w 0x140428380b50102 0x5dc12c81170cc6 0x19ac0fa874f04ae 0x19ac0fa86cd0002)))) (q (q (q (w 0x372000c3610002 0x137206ec2190ba2 0x76a279c10b020a 0x66c10c85d11002) (w 0x40426a45d188fe 0x1e8407c4663820a 0x140e28185268cd7 0x1d3e26f833d0a99)) (q (w 0x14ca3d0c2410b31 0xcf425e4801867a 0xd9c3a782d909a6 0x200426d484186ca) (w 0x16661b085989003 0x5dc3f083e70c05 0x3fc08a86038f36 0xd840f7825704b2))) (q (q (w 0x4542e845998b32 0x95c12c85990c06 0x1fda2ccc1ef06c2 0x1ad22ccc59901fe) (w 0x6c40df81db063a 0x1eb43d945d18b32 0x166411781590002 0x1a9435a45d18ba2)) (q (w 0x1a961cf83f68c07 0x198a2e8c1ef0ba1 0x42e88843845e 0x15da2ccc59902b2) (w 0xd941b3874f05ae 0x42408284bc8aef 0xa0e14184708ba3 0x166629b82410b31))))) (q (q (q (q (w 0x1202374c1150dd1 0x150a42bc2430b32 0x174c335485b8ba6 0x843bf466b8482) (w 0x16b23bfc1df0662 0xe722d6c0530302 0x15da431c44d068a 0x1eb407545778f62)) (q (w 0x8bc12a40eb8996 0x150c408817704ab 0x76409080eb022a 0x41405e80ea90eb) (w 0x103438086b490ef 0xe0420b4879880a 0x111c1c3487b889a 0xe0c3e8487d8652))) (q (q (w 0x21ec201887d063e 0x100e43c81db072e 0x21ee0eb831f0719 0x21ec0ef83830661) (w 0x102c20386b5089a 0x1e82201c8790806 0x67c08280bd10ea 0x215c12185990806)) (q (w 0x216e120885a880f 0x7bc2034875820a 0x21e60cf8696880f 0x103443a80a10efd) (w 0x90c2cc81590d2e 0x101e0f7840710ae 0x21e243dc1b50899 0x16640ac88570806)))) (q (q (q (w 0x1dcc3d544038486 0x1dce3d883651002 0x1eae07e80530995 0x20060508241020a) (w 0x12ec2e382ad07ed 0x21e6172818f0977 0x1dcc43ec1150ed9 0x20040508105017a)) (q (w 0x2f43d644038806 0x120420686748ee7 0x18f420684809003 0x76c0ef88010266) (w 0x21fe39b832e9003 0x16640ac84031001 0xd62201c4070486 0x10b42994407855e))) (q (q (w 0x7bc20148018a56 0x2dc05c80088807 0x166433884029103 0x8bc3f344038486) (w 0x17162e281930232 0x1f42335c1050cd5 0x220e1ca8739063e 0x18c2442c46910ad)) (q (w 0x21d400482a10d1e 0x2e405b81590d2e 0x21d612081050142 0x1576215842d0ab9) (w 0x1a9243ac1ef10e9 0xfac12b825d045e 0x9dc38885dd07e2 0x2f4121859902b2)))))) (q (q (q (q (q (w 0xfae00e840306f2 0x2212352c4690901 0x21d444248878806 0xde43c348758806) (w 0x2226218856a910b 0x414120818f0f55 0xa84004488b8142 0x1dc08a866b0592)) (q (w 0x2e444585c500fa 0x2f4121859902b2 0x1d4c12c87e70142 0x21d40e9809103ae) (w 0x1cc43bf4077910e 0x1e241f880210cee 0x6743fe86b50ff2 0x6c4376818f036a))) (q (q (w 0x7dc0ed81df02b2 0x19ae0fb85c483a7 0xe0c1a086670661 0x6d40ce87fd0d6a) (w 0x12040fb81db03be 0x7dc0ed81d30416 0x74e12185990d4a 0x67433a82770ef5)) (q (w 0x26433a473183b6 0x19dc3c2861e8eff 0x21dc39881330042 0x77c20181d302b2) (w 0x1cc6121859900ee 0x1cc40c781b104ad 0x187a398c07703b6 0x9dc33b832f060a)))) (q (q (q (w 0x7bc39846778cea 0x18ce3bd86328e63 0x1dee299822309f9 0x15da43ac0770de5) (w 0x7bc3f68259022a 0x1dc0e9873101d6 0x1fb605e81050806 0xc141da857d0b8d)) (q (w 0x19d413b832f0e6e 0x90c2cc84810fda 0x2f4201807703a6 0x1f1c2b3457d8e62) (w 0x1f1e3e3854a8acf 0x4cc00280210c65 0x16640ac88750afa 0x15f620180770486))) (q (q (w 0x16643f6827710fd 0x1cc42be83790486 0x18ce201807703a6 0x134c2b285ad0ad1) (w 0x157423e47ed8a66 0x1dc0e982410fda 0x15f42fd840308be 0x117e31981590e62)) (q (w 0xd5c3dc869f09ed 0x1dec1b2815f0bee 0x96412b811502ee 0x8419781b10666) (w 0x77c0ca81210266 0x414121859903b6 0x117c0f781590bf6 0x74c398857d0c66))))) (q (q (q (q (w 0x1de201824100ee 0x1a6a0afc2a10e29 0x74e13b8737048a 0x76a1abc0210f11) (w 0x117e0fb819b1106 0x117c07586e90f65 0x90c2cc86e706f2 0x1dc201810503de)) (q (w 0x7541f5457d817a 0x166420186e7110a 0x77a1f5c0770486 0x19dc3c345f78cee) (w 0x5642be887907d6 0x166420186e706f2 0x21921f5c0770486 0x22242af457d83ee))) (q (q (w 0x7bc432455d8aba 0xfae03b815907d6 0x7dc2e2887d0f65 0x1f1c2a645c582b2) (w 0x1b742b385688c67 0x171412088510c66 0x2f4082840307d6 0x1b9c1bc81d28acf)) (q (w 0x16642e285670c67 0x100c08280bd0486 0x11f22b3c3eb00ee 0x11742be85c58aba) (w 0x15d412185990dce 0x117423e467782b2 0xfac2b386768d37 0xfae03b84030482)))) (q (q (q (w 0x152a0aec15d0a99 0x1dca2a5c5450862 0x1dc373837908be 0x90c2cc840307d6) (w 0x117c2be87ac88bf 0xfac03b80bd02b2 0x10a41c186c888bf 0x113c3e8819b072e)) (q (w 0xccc121859903ee 0x174c05086b08acf 0x15a43a7805d05ae 0x90c2cc88510ace) (w 0x100c08280bd0482 0xfac19e833300ee 0xc2436440bd88be 0x7dc22782770d52))) (q (q (w 0xcba2b3c2430b32 0x159c319467784ee 0x100c1218599017a 0x117c1f5833300ee) (w 0x15ac2ae85e4817b 0x117c05e85750afa 0x1dc201824102b2 0x11f203bc3eb067a)) (q (w 0x9dc2c840bd8fde 0x12fc3b484bc87d7 0x1dc27044038212 0x159e3b487b288bf) (w 0x210c12c457588be 0x1da425f457d81fe 0x1d4c0a087928c67 0x1da412084f909de))))))))) (q (q (q (q (q (q (q (q (w 0x96412e81770afa 0x1a2c2ba80ff0202 0x154227cc2430b32 0x166434584f907c2) (w 0x44c12a44f98486 0x3fc38e872a84ab 0x13ea2bec45f0aea 0x1da43d884fd0b9e)) (q (w 0x3fc0808259043e 0x1dc2be84e10aea 0x196c27544f989f2 0x12f443e84d489fb) (w 0x139c27285ad0472 0x1e4423e423989b6 0x204206832a8aeb 0x17dc3d0457d816a))) (q (q (w 0x16643b48159016a 0x1dc27086d90486 0x90c2cc868a8b9f 0x19ae0ac866a8cb7) (w 0x113c33581150e25 0x90432d84e909fa 0x136c22d84f90666 0x1dc2e784e707b6)) (q (w 0x344257822289d3 0x136c274866309aa 0x27a068c0770482 0x91404c86670052) (w 0x2d404086d10656 0x120419982430b32 0x13e406882430b32 0x1c7412c40998cb6)))) (q (q (q (w 0x2d4437409f822e 0x34404f8098848b 0x13942d684bc8133 0x1b4a04fc4db09ce) (w 0x1b4419782750052 0x27e199809f016a 0x173c04c82410471 0x45c12240d180ee)) (q (w 0x90c2cc809f01a2 0x13e419980770482 0x180a04cc0990b9e 0x1a5c20187b1036a) (w 0x1dc0ac845f0ed2 0x8bc395409f8132 0x65411184d5022a 0x1a5a068c4db0d2e))) (q (q (w 0x34408b872b0362 0x26403b8159013e 0x138c22d8438813f 0x1dc12084db09d6) (w 0xcbc1ab81de80ef 0x1ec41b28333016a 0x5643b484bf01a3 0x27c03b82430b32)) (q (w 0x8409942398132 0xd5e120847c84eb 0x1de04f809900ed 0x1dc08b864b0d2d) (w 0x1de11c809902b2 0x1da04cc22309ed 0x19b427a407783de 0x8e60fa86cc813f))))) (q (q (q (q (w 0x48412b879b0c21 0x77c106811704ee 0x2d40408245065e 0x166412083650666) (w 0x7d434487b10486 0x20642b807708be 0x205436c80b50bed 0x56437380810bf6)) (q (w 0x7d403b82430b32 0x564068408188be 0x7d434482430b32 0x206040807708be) (w 0x7d404080ff0f6d 0x154a03bc07708be 0x119440c40818c26 0x7d60ac856c81a3))) (q (q (w 0x1c22121c4650cf5 0x7cc3fe424588ca 0x40e04881028807 0xfaa21cc2330d19) (w 0x8ec3ff43eb86c2 0x117e11e862288b7 0x1892257c23b0c55 0x90407d42338466)) (q (w 0x74e1b081d2897b 0x10461b984630821 0x12ba0e6c23b0399 0x8dc14d44af8fde) (w 0x135612085d28537 0x17ea175c26505d5 0xf8c2a444e98dce 0x13e623e85710ab6)))) (q (q (q (w 0xa227ec76f0bdd 0x9343fb42938526 0x141c0c586488adb 0x16b634585a88ae3) (w 0x173e2b6812b0fc9 0x174e29683dd0a55 0x17de2a783dd0aa1 0x180e34582910a0d)) (q (w 0x157422e84e906ad 0x4e4019814486af 0xe9c1d4846d0882 0xf1c1b6841d06fa) (w 0x1424287850b0722 0x11742ae850d0a22 0x1b9c274820306ae 0x5163cd84bc8067))) (q (q (w 0x852019c6710065 0x1e640ec81670b7e 0x94408c819b0d0a 0x1edc01988330312) (w 0x14a2019c23903de 0x94601982398476 0x11f21abc2db0995 0xcc2d385a904a2)) (q (w 0xe9e216854e84a3 0x1dc283425184a2 0x117621688128753 0xb22128c2510aad) (w 0x14a2236c7bd02d2 0xcc2ba44bd8066 0xce2ae84bd0476 0xcc25ec3d70a9d)))))) (q (q (q (q (q (w 0xce128868b0aa6 0x9462a783d70aa5 0xea2274c4bd08f9 0xcc37383790962) (w 0x14c420e83fe8a13 0x142e3c8823b08f2 0x10ac298866d09f5 0x140a27dc79108fa)) (q (w 0x1a428584fb07b2 0x1c6c050877d032a 0x5bc129878103b2 0xdac1bc83b70bc6) (w 0xea409584810962 0x154c019850901fe 0x76420586da89f7 0x22040f045038256))) (q (q (w 0x94c258803f0816 0xea4240812b0a06 0x192227dc03309f6 0xcc27d83a90ada) (w 0x14260f7876c89f7 0x1e04440806901d5 0x94c0c480ff0226 0xedc2f1816f0ada)) (q (w 0x12c424084fb06f2 0x13ee1d480330256 0x173c129803f1101 0x102c338850303c2) (w 0x120425884fb06e6 0x155c01983a90256 0x2f605e85068067 0xa42205c0a109a9)))) (q (q (q (w 0xf7c2a242918dce 0xcc14883a889f7 0x7bc02780d68523 0x1a941d98171105e) (w 0x12040c585ef0072 0x3fc14880330752 0xcc1d481590ae2 0xcc1d481590c06)) (q (w 0x35c0f7819881af 0xce01983a90316 0x85a06bc7f10fd1 0xa460cd81d902ce) (w 0x14c2281c19b03b1 0x142e297852b0d7e 0x2072286c1ab0f31 0x1afc29f405f80be))) (q (q (w 0x8dc287c5390a7a 0x43c26d45118066 0x4cc327410f8a4a 0x136c0f684a28a63) (w 0x8ec292852f0a56 0x8843ee44a38066 0x11f22b6c4e70a8b 0xcf435f45758b5a)) (q (w 0x137429c853d0a7e 0x191a26ec033046e 0x1a6a2dfc1a7016e 0x180e373855d0b52) (w 0x36c3d944dd89ba 0x137633884dc8c23 0x184e11d82370a49 0x17f416446238066))))) (q (q (q (q (w 0x52c15080690f7a 0x143c25e856c8bfb 0x1eb43c885c50a16 0x138a25ec0330c46) (w 0x200421685390a8a 0x128c01982bd0aea 0x14f2251c4dd097a 0x9ac1bd44bd846e)) (q (w 0x2d4197839106da 0x8dc29c853f0a76 0xccc25e847b0dce 0x180c25180330a22) (w 0x1574274426b8ce2 0xcc13586130f22 0xe9c23e437b8aa6 0x184c15e85ad0723))) (q (q (w 0x9ae019826b06f6 0x16721bdc0610841 0x1242210c47d0876 0x69c10e443b816e) (w 0xfa4125421d8292 0x11621f4c47d06d2 0x42c29a44598216 0x1246085853888f7)) (q (w 0x1fa251c10b0a6d 0x11943284027804e 0x9ae1358556897b 0x1c9a26ec5f708f9) (w 0x8dc41844e9808e 0x153c21680330a6e 0x13d43d888588a17 0x1446216885c8a1f)))) (q (q (q (w 0x119c1e182a10a85 0x51c28885f707c6 0x14dc1bb850b0a0e 0x13721e1c54f0066) (w 0x8dc21683c30d02 0xf0e01985370a9e 0x142e1e185bf0011 0x876233821d0011)) (q (w 0x142c10e85f70721 0xcc29b83c3046e 0xb241f783be843b 0xefe0a582a100d2) (w 0x150a1e1c23b0721 0xefe2fb83e3077e 0x141c216823b1061 0xf0a1f7c54f0a52))) (q (q (w 0xddc2a78009077e 0x78c32c426b84d6 0x88405b823b048e 0xfbc13585370a52) (w 0xefe10e85290066 0x153c22e868b0bed 0xaf410e83bf0a52 0x14ac1f18526843b)) (q (w 0xf0e27d8558877f 0x1eca162c61f0589 0x143c2aa445d81b2 0x142e308821c89f7) (w 0x874285845d0011 0xcac05a84e088bb 0x117622e833d0666 0x2406d84fb0a6d))))))) (q (q (q (q (q (q (w 0x874019845d012e 0x11743c883ee88bb 0x37c13585c287df 0x1c22e879107de) (w 0x162c123426b843a 0x23c29b85290442 0xcc11c8009012a 0x256135845d043a)) (q (w 0xf0c1ee83e30a8d 0x24021866884d7 0x119432b8243012e 0x8761ba8095043a) (w 0xe9c30985a709b9 0x2543458033043a 0x25401984a2812b 0x876172837a812b))) (q (q (w 0x155a1bdc4b906b1 0x4a441043c3812a 0x88411384ee87df 0x1e1417e863c88bb) (w 0x1f340ee44ef800a 0x7763c3840f0716 0x149a207c0410595 0x197c1fb44fb896e)) (q (w 0x143e0c385288a17 0x2ea0e6c0a70399 0x51c3b040bf817e 0x14ae30e85148a23) (w 0x14fe42583d90ac1 0xcba040c0810aa1 0x113a00dc01b002e 0x9fc202832f017e)))) (q (q (q (w 0x118c23f866f0d26 0x103424e81e0817f 0x103623f832b065e 0x150c07e80550995) (w 0x15942a284e4893b 0x1c0a2acc23b0a76 0x15b629b84e10f5a 0x142a175c2eb080d)) (q (w 0x7e4206450b831e 0x103623f80b50afa 0x15d61a888530a85 0x29c33f457d81fe) (w 0x8ec28c84cb09c2 0x16763cf85748b17 0x13262a3880b0991 0x162a2d6c1411011))) (q (q (w 0x62c28384c90ed2 0x1da42e844c982ee 0x162c28484c88b17 0x15f42ce865f07ee) (w 0xbae23182eb06ba 0xcfc11087450535 0x8ec22a855907be 0x5dc43985188993)) (q (w 0x5543ad83f70a0e 0xd64001801b0566 0x1f5417d8307017e 0x444264866f0736) (w 0xbac1ae846508fe 0x6e23186650a86 0x38c01e802b00fd 0x6e40db80ed10ce))))) (q (q (q (q (w 0x10141ac844f056a 0x19bc3ea82fb060e 0xd74232847f0992 0x118c332854305d6) (w 0x79c2db401b8036 0xae28c85570a6e 0x1f5420281ff089d 0x199400d802b0cde)) (q (w 0xd44348846308fe 0x1514270401b8946 0xae11d85570a6e 0x118c33286ff081a) (w 0x112c015407f8036 0xc441958693016a 0xabc1748359060e 0xbac23f801b00fe))) (q (q (w 0x63c08a86488037 0xd74175801b0057 0x14d411082828037 0x128c2318455039e) (w 0x20e203fc01b06a2 0xd440e740bf845e 0x1da426f40ed8a86 0x1da42704283820a)) (q (w 0xd7407682e9820a 0x1194294801b00fe 0x1fe2cf847c8037 0x20629b82210101) (w 0xd4419984a306c9 0x67c25740ed8036 0x111c12c80e90386 0x1da41a7866f0892)))) (q (q (q (w 0x62c283879b045e 0xac332883702ee 0xabc131835d08c6 0x3b400d830d06b2) (w 0xd74141884e8057 0xd441b1855281d3 0x3b401580e90666 0x6e23285290036)) (q (w 0x1202015c8290a31 0x9941ac40e98036 0xf7c2a140ed84c6 0x10f414d42838aa2) (w 0xacc1bd42eb86ca 0x1b1a1b1c68706e6 0x12aa1bdc29b03c6 0xdec2ab440d855e))) (q (q (w 0x14dc251822105d6 0xdee10180a906a2 0x10f629a83e30a71 0x150c255c3e30a9d) (w 0x19bc2118406895f 0x132631985d0880f 0x1252284c2af0c75 0x132a129c40d04a6)) (q (w 0xd9c16782d90a16 0x1b3c265449586a2 0x8bc24a80ff0212 0x21224ac54306ba) (w 0x63c08a83fb069a 0x21615a82b3055e 0x21021a6c4350a31 0x1934374876901fe)))))) (q (q (q (q (q (w 0xc1c1888415035e 0xd741a8850906b2 0x6c24a836301da 0xf1437743fb86f6) (w 0xb4c16c83030996 0xd9c1b282cf05a2 0x214434844e8607 0x42427084cb0402)) (q (w 0xfec21b8303020a 0xff41a8837b0a86 0x2161ae82030152 0xc0e425853f0a8d) (w 0xdee04283510101 0x153c28384c30b9d 0x1ae42cf842d00ee 0xdec2a185530aae))) (q (q (w 0x80c054823b06a2 0x60422f437b810a 0xdec1b184f88303 0x80c05480850036) (w 0x9b401643fb8476 0x1a1c08f854f0926 0x97c16a83c50796 0xd4437281eb08e2)) (q (w 0x150c1ec83a30476 0x154c10180a90442 0x6c1b1402d8aae 0x153c21683fa83d7) (w 0x7ae1bd855703d6 0x20212fc1050dd5 0x21400d835106c6 0x3b4329864285ab)))) (q (q (q (w 0xd4429b822105aa 0x2140f582030152 0x1bac07f883885ab 0x7ac16a8351045e) (w 0x2142a9854306ba 0x7ae12f84e0810b 0x154a16ac17f0aa5 0x20f216bc54305ae)) (q (w 0x20441b818d0f3e 0xd3c000857306a2 0x21418680e901da 0x142401685368103) (w 0xd3c3b4808106c6 0xd64076801b06ba 0x1382016c085061a 0xd2419983510d46))) (q (q (w 0x153a016c085005a 0x1eb41b24081869a 0x3a625186ea810b 0x17421a6c59f0d71) (w 0x7aa1bdc0ff102e 0x45440b43cb8002 0x10d60a0877487f7 0x11c632786370a61)) (q (w 0x39a249c1ed09c1 0x16c224ac4810346 0x4b43ac44c38dc2 0x142e06c800889f3) (w 0x13e42e0822d0985 0x14a42518575031a 0x14fe1ae802d0036 0x101e3378573080d))))) (q (q (q (q (w 0x151609780b90c9d 0x111438280430a15 0x11162a2822d0087 0xbaa2a3c23500fd) (w 0x151c2a28043043e 0x15441ef85290aae 0x150c29b84070a0e 0xd74016801b06a2)) (q (w 0x14922a2c53f0f92 0x42c19f45478216 0x1f242c18507102a 0x151c222853f0a8a) (w 0xb41ae85450036 0x18c041433f880e 0x1b840888009031a 0xbac16c821f0996))) (q (q (w 0xabc15a84a306ce 0x14dc1a883590ada 0x86c28340638aae 0x155c17d842d00c6) (w 0x14dc29484b90cfa 0x150c29486730a9e 0x6c19f826b06ea 0x18e3e4835d005a)) (q (w 0x20e115862d0901 0x20c0c5849504b5 0xb4294801b0456 0x1aea031c35d00c6) (w 0x4b41c640838742 0x142c261425b84fa 0x3a42a9427d8dc2 0xcfe03183510a86)))) (q (q (q (w 0x9f4096808304b5 0x13fc1a640838456 0x3b4041850700ee 0x6c2a185290aa6) (w 0x18c3e4835d005a 0x1ea41b34083867e 0x7ae38781ea869b 0x20c2a185290aa6)) (q (w 0xd740168351067e 0x90c0ab408380c6 0x10b435c846b0836 0x154c2ab854f078e) (w 0xd442a185290aa2 0xdd403187c9005a 0x51c00440838106 0x150c1a880e88487))) (q (q (w 0x150c294855303d6 0xb41a880630106 0xaac2ea406386ba 0xc4438340838566) (w 0x1a4a0f5c359060e 0x7aa186c307061a 0x8141a741eb8a12 0xf040a6888108e2)) (q (w 0xc341ac82b30556 0x6c031836301da 0xc1c18880d0861b 0x33c3cf81448623) (w 0x1efc00c87050322 0x142419185310c9e 0xd7418680e70a0e 0xd6415a82af01da)))))))) (q (q (q (q (q (q (q (w 0xd8c18886a101a2 0x660d4801b00c6 0x10341e081770b35 0x912068c2ab0566) (w 0x912073c359060e 0x94c41c4145862a 0x516115814501ce 0x64604181f30e19)) (q (w 0x6a61b180ed03d5 0x6c1a884a3039e 0xb4294854300c6 0x1da41bd86ea839f) (w 0x6a42a983cb0456 0x6c1a881cf0d16 0x14a42a1806306ba 0x3442a941a9805a))) (q (q (w 0x20c283812301d2 0x39c1f1852906a2 0x6c2d183630a9e 0xb4294854300c6) (w 0x1a2a068c1a90a32 0x138412f8553028a 0xd440d480d10e1e 0x14a42a1806306ba)) (q (w 0x64400c40d1805a 0xd64041801b06c6 0xb429480d10622 0x20c283807700c6) (w 0x14a4068831106b2 0x3ea00cc02d00c6 0x10cc2b5401b80ba 0x10ac291402d885e)))) (q (q (q (w 0x1592016c02d0a42 0x22031c54d07be 0x20e0f08685016e 0x11fc0cd87a703b5) (w 0x39e00b876a81a3 0x16ba074c701082d 0x116c29441458042 0xfc03781728323)) (q (w 0xa5c0b841a9826a 0x4842f541cf82de 0x8ae02480ee83d7 0x94e19b833b094d) (w 0x94a12fc4790495 0x1cc3bb42978e9a 0xaae06780f880e7 0x5dc157c1990a0d))) (q (q (w 0x9243ce824703c6 0xad602785868567 0xc360f987d3089d 0xb2a17ec30905f9) (w 0x1bdc3ec431180c2 0x6760ce8798866f 0x3f217cc0b705f1 0xcfe029833b8212)) (q (w 0xd661b080b90e85 0x114c227839b0e2d 0x1e0410581da86bb 0xdee07f835e86c7) (w 0x114a1cdc3610595 0x28c24543c7863e 0x101e09586f28797 0x10360f987d30ff1))))) (q (q (q (q (w 0xbc00681390c19 0x3ec0b18161010e 0x36125824901fa 0xda2043c3610ced) (w 0x11cc23b84790842 0x114c146839c8273 0x41a481f9065e 0xa36034800882c3)) (q (w 0x1d9c1664417908a 0x1f02210c16d0837 0x6dc10a442d837e 0x86010841a888b) (w 0x14da22dc7450a55 0x115423e446b846e 0x12563d5850688e3 0x1b0a04fc09f0a51))) (q (q (w 0xb0c29a44b98476 0x6fc0d884148587 0xa4412b44c388fe 0xfda148c22908fe) (w 0x107c22744ff85ca 0x14260db873a883f 0xd2a12fc87104bd 0x4b4422434b83fa)) (q (w 0x14863aa82ca8a17 0x11f2295c3e108f9 0x10cc40945318b52 0xa460f782908a7f) (w 0x6022a2c4310aa9 0xf84409418180a6 0x32403a80c68a8f 0xb9c30f807080eb)))) (q (q (q (w 0x1566000832e80e3 0x138a2b5c24101f9 0xaa43ed456d820a 0x15d611a85368ae7) (w 0xde22bec2410035 0x160e3c386310542 0x93c0a681030011 0xa4423f85f50452)) (q (w 0x7bc0cd81db0d66 0x11fc3558018829b 0x93e34786448033 0x12c2148c5890aa5) (w 0xc34322819f06f2 0x161e0f7812b0f46 0xef411c85a90b89 0x1f9c1bb81670f22))) (q (q (w 0x6d40d8819f0fea 0x77c0ed8781105e 0x6c60f7814d08fe 0x2a42a783a70521) (w 0x62c0a685570472 0xa460a680a88473 0xef4294823b0a61 0xc341bb854502ce)) (q (w 0xa44191831d0d3a 0x8e40c5814d08fe 0x1552148c54f0362 0x130c35a85570c2a) (w 0xc8c18e87b10152 0x95c10f822f037e 0x6c40f7814d0522 0xa4605a81b0829b)))))) (q (q (q (q (q (w 0xf4076803501e5 0xc3400483a10b0e 0xc9c18e80b90bc2 0x6240d982910232) (w 0x1e8c12687fb0316 0x6c40a6812b0332 0x1f0411c40ed83de 0x97412c81bf049a)) (q (w 0x5640f780ed0ae2 0xc4a0a6c3a901db 0x3a437f41b183e6 0x3a60f9819f084a) (w 0x1cc11cc31f051d 0xcc095816b0312 0x119412b850700e7 0xe42fa822908fe))) (q (q (w 0x1202148c46b03aa 0x904148431381da 0x8a423542918a86 0x3c03e84e8864f) (w 0x141408181930012 0xc9c12c825702ce 0x740eb81d50522 0x1f623580390482)) (q (w 0x1f423581ef03b1 0xccc1bd407d8336 0x1d4c18684c50e56 0xe429787cb0312) (w 0x1f4280823b0a4e 0x40e235803303ee 0x6fc376842500e5 0xcc01c81f70fe6)))) (q (q (q (w 0x149c081850108d6 0x1404076807d0476 0x1f60ab846b00fa 0x40e01981f706c5) (w 0xe40c9c31308fe 0x141c235815700fa 0xdd407440398482 0x1d4c0df87f280fb)) (q (w 0x75e01981f704ae 0xc3411c80170519 0xcc03983970122 0x10943f940738312) (w 0x75c039819f072e 0xcc0fb81030a86 0xb3415482ca80e7 0x1ce03983a88123))) (q (q (w 0xca081c20901f1 0x19c16541d783ee 0x30418f839f0232 0x6fc11781db0d6a) (w 0x75c12e85d9105e 0xea42a180330316 0xe5a039c14d00e6 0x2dc19840c18336)) (q (w 0x177205bc27705f6 0xad40ba41198622 0x76623387ba83af 0x10a0f7c46504f9) (w 0x9043d5404388ca 0x8e61f286208413 0x19d208cc0030231 0x8dc00641dd83ba))))) (q (q (q (q (w 0x8d611a8854801b 0x8e204ac4370129 0x9dc0ee4237847a 0x58605a816083bb) (w 0x20aa11cc395061d 0x164c3b8423d82ee 0x9f6027841a8483 0xa4602585810189)) (q (w 0x9dc00183eb0ef1 0xaa609887870f1e 0xca15ac4090651 0x1fc42944033829a) (w 0xe341db8764829b 0x1df438d801f01ce 0x1e8c3c080c10902 0x7e01981f70256))) (q (q (w 0x7dc0da88630619 0xe5c1d480ed003e 0x1e6400440e78066 0x3b400f81f70416) (w 0xea407381290066 0x141c1e48192803f 0x1cc02a823b00ee 0x1baa073c5290996)) (q (w 0x51c2a985790f62 0x39c039801f0752 0x62421686ec81cf 0xea4073803303ee) (w 0x3fc216872a81cf 0x39e01981f701ce 0x1bac297823b049d 0x1bdc01a82b706a2)))) (q (q (q (w 0xde41d683b50c8a 0xc3407f831f071a 0x6240cf872b05da 0x3b40cc8481049a) (w 0x3040ef80a10752 0x7dc03982b9072e 0x7e073801f0066 0x39c00f812b0751)) (q (w 0x1ce19987b2803f 0x176411781bf0d6a 0x141c0c5825d01fe 0xcc0fb801f00ee) (w 0x7c22c8190803f 0x11ac00f81568067 0x306331836480ef 0x52c2ed82950779))) (q (q (w 0x96c073c57f0012 0xdcc17d832105ee 0x153c076c47f0822 0x6461f3850707c6) (w 0x1a6417d832101cd 0xdcc12d847f084e 0x141c0c884ab01cf 0x150c1b0828307ce)) (q (w 0x29c28c419186c2 0x1174175419389c2 0x3d2105c53703ef 0xde07180df006e) (w 0xce283805d0065 0x37e26d81ed0a65 0x93627081050109 0x16642a687dd09bd))))))) (q (q (q (q (q (q (w 0xd8400085070066 0x1062127c01f08d6 0x21aa0d6c2fb035a 0x97602e872308f6) (w 0x1ba0b1c46b02c5 0x155a14ac005000e 0x3e215bc22705d6 0x1eb436e42ed8326)) (q (w 0x37623f80dc861f 0x14d2060c6f50181 0x56c2ab431189f6 0x8842a987c502b7) (w 0x14a429b84cb030e 0x88421c41878a32 0x149c29a84df0627 0x200c29443218a2e))) (q (q (w 0x9742a8855302fe 0xc9e02e854884bb 0x7bc07a80250521 0x2740008019045a) (w 0xc8c20a41ef8222 0x11fc3d180e10376 0xaac0794291833e 0xaae0c4864881e7)) (q (w 0x3fc08a818f0aed 0x6ec0df825704b2 0x96407f842501d6 0x1f22194c1bb037e) (w 0x19e21a8c0a90fae 0x43b481170bb2 0x96407f83610652 0x93208bc1bb037e)))) (q (q (q (w 0x141a126c22f0f62 0x1a8c3d883fb09aa 0x414053833d049a 0x93628c855709c2) (w 0x150c12685d101d5 0x1ec408a849c849b 0x96407f83650326 0x7f419983150986)) (q (w 0x55c1b0824d105a 0x68c1118528822b 0x1b64265424d832a 0x5341b3849f05ae) (w 0x8a406e42598a86 0x93420a82fb04b2 0x7ec1b0847f09ea 0x3720fdc7690f62))) (q (q (w 0x55c0fd424d8e4a 0x12fa08bc117022a 0x1da408b80ff0556 0xd9a08ac1150002) (w 0xd843d8811785ae 0x40c6811508b2 0x30c18e80cc82af 0xc5419180ca8187)) (q (w 0x30c0e081b3082a 0x204c26240c388fe 0x217a065c36705b2 0x2a406585d7056e) (w 0x11640c883610622 0x372066c7b1022a 0x6ce17d85f1037a 0x172c06681a3082a))))) (q (q (q (q (w 0x55c08d817708fe 0xd1c01441bd822a 0x3743718005018e 0x6fc0e081b50f86) (w 0x217c11382488053 0xa418880cb0bae 0x6f421283510f62 0x6441b0847f0186)) (q (w 0x5dc000845908d6 0x32e08a81570236 0x105406682fb01b9 0x6ec0db81af03fe) (w 0x11fc0bb81570196 0x6ec0db824c8197 0x68c0d940cd8346 0xa420a4157819a))) (q (q (w 0x68c06680c302ae 0xa4c1a6402988fe 0xccc0638749019b 0x11641b081c106ca) (w 0x30c3d880cb0002 0x332063c1150236 0x4c0b940cd86c2 0xf3c0c34013802a)) (q (w 0x4c0d4829301da 0x11641b080c3018e 0x46c01480cb0002 0x4c0664015822a) (w 0x105418a8323018a 0x540dd81af0372 0x422c847f0f62 0x4e08a811b0196)))) (q (q (q (w 0xfc1c087a5022d 0x11641ba84f90012 0x17bc08b40158f62 0xd8407681cf0762) (w 0x32c000811508b2 0xbec0d240298f62 0xa400a40c588fe 0x32c000811506c2)) (q (w 0x82a00ac0c50026 0x6540d1877b0152 0x45422c80150826 0x7da00ac7b108fe) (w 0x7fc2e540298152 0xa42ab4015802a 0xe140b940298a6e 0x2bc1ba832d00ea))) (q (q (w 0xa406e82fb035a 0x6ec0da80130196 0xd9419981bf0382 0x11fc00084250f62) (w 0xa608a8459002a 0x1d4012813502e5 0x39c02f86e30192 0x1ec41b283330052)) (q (w 0x4c00a81bb0382 0x45422c80010196 0x45422c80848027 0x107a00ac7b10026) (w 0x11ac23f8415062a 0x54212811508b2 0x940d780c0804b 0x543d884250026)))))) (q (q (q (q (q (w 0x11740d180dc8027 0x10940628013043e 0x4e08a8537002a 0x428384f30035) (w 0x86410b80cf0292 0x11fc05487e1045a 0x1f24009811508d6 0x146200ac0a90346)) (q (w 0x10e4270401b82b6 0x14a4110801b0b96 0x6d408a85190a6e 0x3c2012c1af0346) (w 0x5423e4029806e 0x167c0c8811508d6 0x113c0ff82ec802b 0x542128245062a))) (q (q (w 0x11ac1168219019e 0x454009847f004a 0x10942e584e0802b 0x208c00d843903c6) (w 0x146429b85290442 0x30a00ac015022a 0x109c0dd804b104e 0x94261841501ea)) (q (w 0x13cc04e879f01fe 0x640098115002a 0x6dc014401b88fe 0xc8c17d85f103de) (w 0x1e7c279809d0036 0x454009801501fe 0x1742a140138032 0x4f4094850702ca)))) (q (q (q (w 0x6441b080d10086 0x784090801f08d6 0x67c19181db036e 0x16cc1ba40158026) (w 0x2a4209855708fa 0x67c19181db0376 0x11ac18a86ff08fe 0x6e0c88013003e)) (q (w 0x5dc188805d02c5 0x166412e82e707f2 0xa441b983810a0e 0x13cc0c883610036) (w 0x48417b801f040a 0x76c0dd841303c2 0x4c0cf847f0646 0x54014811d002a))) (q (q (w 0x6e417d8205003e 0x67c19181db036e 0x166200ac0190026 0x141c1278033107e) (w 0xc5437f83610522 0x76c0db801501ba 0xbec009819f0646 0x6dc00a80dd0036)) (q (w 0x67c19182fb03b6 0x13cc07540158026 0x27c02480f28037 0x3c05088810036) (w 0x6ec0e0850d03b6 0x5426184150d3a 0x67c102846b09e6 0xd8400c8013003e))))) (q (q (q (q (w 0x1194355400f88fe 0x52c20b81748027 0x1e8c09580ad0efa 0xb4c40d40158f02) (w 0xb8200cc36506d2 0x6e139861f081e 0x14b2012c60f07f1 0x40a014c52f07aa)) (q (w 0x3c240403383c6 0x1982021c465006f 0xcaa025c7c50562 0x17e00782f70686) (w 0x2161258231021d 0x20ea056c00f0d15 0xa2c13440af801e 0x7c27940c18eba))) (q (q (w 0x31611384f68187 0x1cb2063c05309a1 0x77427740c9872a 0xc1b088810dae) (w 0x1cba064c0c9025e 0x18f437b84b500fa 0xd841ac80b904f2 0xd6203ec0c9000a)) (q (w 0x1f603e82dd0dee 0x32e0ed839d10f5 0x18a415c80390d81 0x2e41a280cb00fa) (w 0x56403e80c906b2 0x32e05c87468193 0xb2a064c0c900ca 0x9e4147802300f6)))) (q (q (q (w 0x5cc1b083590172 0x8e03e806b0252 0x8e01180c90a0d 0xccc120835f098d) (w 0x14f41ac80b90f0a 0x8e03e801f0046 0x8c061834906b1 0x1ee00183ee8047)) (q (w 0x10e05480431075 0x1f615084e90781 0x30e00180690a21 0x86a064c2750ab1) (w 0x2c43ef40cd8272 0x3461f986f68163 0x9a414482b50d95 0x9a41cc800f0c4e))) (q (q (w 0x12c37b84230896 0x16b429d40dd872a 0x13cc190805d04be 0x141c10181c508ee) (w 0xd240bb83730696 0x374385839501a2 0xe5437884330aaa 0x92c29b40d1838a)) (q (w 0x10943fc81e308f2 0x3440c6818b0ba2 0x3740bb870b0692 0x1482068c4330aaa) (w 0x9dc388878707e2 0x3440e2859e81cf 0x3b600e874681a3 0x3c63c381310e52)))))))))) (q (q (w 0x2092079c09104d1 0x11b40a740f588c6 0x3d414e83cd07ee 0x71404040f585ba) (w 0x1552068c0d10207 0x9dc0794037806e 0x3c35482f701e7 0x45618f8640821f)) (q (w 0x45e3c382770841 0x3f407c805108dd 0x1dc23e40518476 0x168442486968237) (w 0x4e60b387a4825f 0x53e00e80170b2d 0x12c35681670ae5 0x4b879a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966702233),(6,4058576456583313883150),(7,1990879),(9,16309149883),(10,581901641567992283501677453446),(12,224306278293536),(13,8892330559207405854859),(15,1581239),(16,70730351734161475378430087),(17,136903090692231),(18,72845455270016133740003384),(19,62871558931738411075223692),(20,1080992565912526906),(21,819721656997470240),(22,136355683680375),(25,453122928903613940359953121306),(27,2048114),(28,639039),(31,96768768655499),(33,123),(37,619045284167350264563475275943),(38,544755278406032920444406988938),(40,1751932692787806225),(47,133604958216342),(49,1117021364273741935),(56,1085484072456011919),(57,14563901472),(58,65288783350142316842197135),(59,63),(61,8634008573885799587975),(62,75566571647585086510588043),(63,1116992771334193214),(64,15436529783),(65,824256600089084042),(66,58035302214880501988524080),(67,127008090218646),(68,302091826185366834919793573928),(72,999912930488664206),(74,1035949972367917177),(76,1035913683047768114),(79,102265050628118),(84,1523835),(86,1990891),(87,1826939),(88,100617059246215),(91,8966158073396448387219),(94,8634112150076065235006),(95,136902150979741),(96,1094503917571219660),(97,8486434621845811880075),(98,1035913683047817277),(99,1080943082922696719),(100,8486475147094625820822),(101,113811735560327),(102,302093943761135730210118164512),(104,132499137585207),(107,702628616106106922),(110,1121529914053157040),(111,9150422813657874776121),(112,1040432131183337622),(114,544971293066715168),(115,72846304045479037058334897),(116,136905506963639),(117,1117005967487270944),(118,113810661818503),(120,1040455772629549230),(121,8523395677733214814350),(122,4929222291819169870857984336674954),(129,15436013623),(134,5906112541),(135,8966158070097913643150),(138,136904768544919),(139,579425762190568947732821926026),(140,8191291231262276436107),(141,8188248174),(143,27112341544),(151,9187564034977158324398),(152,8523413689381267292294),(156,8892384613395902849191),(162,109413756493959),(166,12483526683),(167,1058448728514551943),(174,1117025762320244814),(175,8670969627573507727499),(176,9187559539074045165721),(192,508963386433069073),(201,12215058455),(204,1040432681274704047),(206,12349530259),(216,1121529914053157047),(229,517946396499173414),(230,517946396499173401),(233,9150675063626660593871),(235,6457126128998823493654),(236,1058470170803527855),(245,752161614132011022),(250,1080969473349263407),(259,63229301415995),(260,79167991578646),(270,8892389111500119351435),(273,3959832605),(274,224854490456104),(277,66496823744058005491163275),(281,544971292731113504),(282,453131393155261185790444830734),(283,463901001343385614),(284,1121528813870055600),(286,96218407903247),(289,842269349062525062),(296,16108011631),(297,224306345377817),(298,869295894964707481),(301,127008761045127),(304,4427619444241717592088),(309,128658297176175),(312,8634004063685008343102),(318,8634076139426088566799),(321,15705161839),(325,1094503917571219657),(326,932341339932188806),(330,113259563843727),(331,3283862751129385508870),(333,4362567736),(337,8670987641421523443850),(340,69823805010981830958432430),(343,1040432681274703918),(345,69822218100018308717183008),(350,1818747),(353,9150512907648506642489),(354,8892330559207405863110),(362,131945757810735),(363,16107814993),(367,579423041480217957366827696266),(372,12953296929),(373,4501550540121939869728),(375,6789226075725338370219),(376,131955691233424),(377,7785075503138874343474),(380,999917878827737235),(382,134706416476306),(385,131957100494959),(390,136903694672038),(391,1116976278055542816),(393,35738087776281),(403,1080977167783157775),(411,136902889504952),(412,66525755678752),(413,34086336995342),(415,34088014757905),(427,9664602193),(428,118761148833927),(430,9187564034978970435768),(456,1035894992625582142),(461,114363102445710),(477,9224457533572756660429),(479,1035941176476033082),(481,1117019166324744326),(483,1121523863920246935),(485,1841985993033465862),(489,792729753094414482),(500,302093037066671931799896522784),(505,1121528813870244045),(509,869298093920854161),(513,136904768413846),(515,127005875363990),(517,83018429882400),(518,1121528813870047398),(525,8634076139426088599690),(538,68611041764138978644549679),(540,35738154885145),(541,102816619479187),(542,1035941176878686272),(545,66528171450393),(546,842274847090622618),(556,12886179873),(557,1116998272919207993),(559,463901001410535438),(566,4787230567801684267853193982386351),(567,213858971246598),(568,137996629033022),(573,113262583201825),(577,97311141617720),(578,36876480744838482845556778),(579,265736569955246086),(580,222652312666118),(581,224851335921670),(582,27447885864),(583,96768164479022),(584,126456722931745),(585,83571004416057),(586,783705504160677910),(588,3350823),(589,27179851848),(591,43434870259729),(592,213310893555784),(593,1572897),(594,549504032906731582),(595,224306009833544),(596,126456051982451),(599,15436726383),(600,9150666051479267631279),(602,8670969628123868012742),(603,35738087718944),(604,64878904459323),(605,8892384612848361922736),(606,1094477526070542490),(607,10470162465),(608,1058449279075877039),(612,12953190433),(618,43433863675926),(619,1841985993033531402),(622,1053968764830138430),(628,999913480378474635),(631,133054799724679),(632,12214788211),(633,12886147105),(638,1117025214444388528),(639,1085497266461343889),(641,102816686727334),(644,16712007869),(645,1040445325121503367),(647,837731657460219921),(661,549504032906395695),(671,549502383840256055),(675,549504032906371119),(677,1089997567486255182),(686,136355684073591),(689,136904768495769),(691,106113140457504),(693,25840670916622),(694,126454038577185),(695,508950743660183622),(696,132504104468526),(698,12885418031),(700,842273747042017419),(701,8670969627573977735313),(702,43433863675930),(704,14564294809),(705,8929264576999940276363),(706,5906235457),(710,118761216139399),(711,127007485771918),(712,8191331766408306016398),(713,116562259992721),(714,954876934080757899),(719,16644489335),(720,1121528813870317752),(722,999911280751091847),(723,15704998011),(724,131957100691567),(725,136354878374007),(730,8634076139976448901318),(732,136904768422041),(733,35738154827808),(734,292766965087731744),(739,127007553347786),(740,1040432131049119914),(741,136905573728409),(742,1130531065322496166),(744,10201727009),(745,1053968769125048378),(748,1085473625686343855),(751,545000429789265945),(753,1040432130981970062),(754,64878904459326),(755,1053928081825734717),(756,932347939015483531),(758,122060086124691),(759,1117025214578606256),(761,1126003273486491818),(763,15705358447),(764,132505715417264),(765,131957100232815),(766,72544220182542367950495883),(767,102816686727318),(768,8523395675534191108231),(770,531455546046693398),(771,517946946456313882),(772,126456051392551),(773,999912930018443345),(779,52896777140671973016698912),(780,571996609764109536384279568406),(781,72846488431768659466584096),(783,132505379938511),(791,999917878425231510),(792,127007486197902),(793,106113140916257),(794,1094477525197996179),(796,138003206168711),(799,121510196502728),(800,16712007896),(801,9187577558973267247304),(804,12953452704),(810,1040432681274515591),(814,127007620407462),(816,1121528813870252208),(817,10470228001),(824,16309272763),(826,127007687565462),(833,999913480378695695),(837,16309379294),(839,78619242397718),(842,8191286724913869807751),(851,64878770217022),(852,127008090243279),(854,1121528814205984976),(855,4464404833902377828377),(859,549502383840280631),(860,549504033309188158),(862,111610229284998),(866,549502383840616510),(868,1089993170111594694),(874,1085495067505336465),(878,62128313196576),(879,137451504222362),(881,10268893322),(883,15772401851),(891,16711885004),(892,14563278913),(893,136905372786904),(894,136905372664009),(901,1121529914053157080),(904,127558852821199),(908,932325396946477190),(911,63229100089406),(912,1040453574210486479),(919,133055471313042),(921,127007485812883),(922,9187577545775973195927),(923,9150666051479267909830),(924,1121528813870399686),(926,136355549880537),(927,74962367014719950362837190),(928,116009685147786),(931,113809520967815),(933,1053968764628787306),(934,224854087524358),(936,222105711288367),(939,1126033512673779925),(943,8191286724913870004363),(944,8486322025257252274310),(945,896312544523829383),(947,70730351734181270345859210),(948,12953297049),(952,114363102011527),(956,999917877820973194),(958,98416425255046),(959,1040445325389774995),(960,1040432681274695830),(961,6161743979463571816470),(963,127008761307302),(965,1130512370671730834),(966,127558852665510),(967,127008760782983),(968,16241868923),(970,1121528813870399654),(971,1130528314731618442),(974,508942496047685664),(975,12886081569),(977,1040432681274720431),(978,132506856521904),(979,137451504345258),(982,16644243545),(983,1121528813870375063),(984,1278045),(986,4501550552768135569437),(996,1917051),(998,131957033476281),(999,136355549880529),(1008,1826894),(1009,128106460790951),(1010,1053944579198673062),(1012,549472143847800858),(1013,9261323982526869790862),(1015,128658296397871),(1016,10469466139),(1020,1121530463808970936),(1021,101167352037523),(1024,1117019163908300858),(1026,9187564043226314096814),(1027,8486322025807343607942),(1030,1085495067438227601),(1031,136901614035083),(1032,43433930907686),(1033,67078129041467),(1034,128656685785135),(1039,932341891634380939),(1041,35738087784480),(1044,544971292999606304),(1046,136905506881729),(1047,132504104624303),(1050,508942495980576800),(1053,1982587),(1055,927827290380312637),(1058,932341341542989959),(1059,16107036779),(1062,126457662529583),(1064,131955220668463),(1069,113252852039702),(1072,35737886392352),(1075,12483518599),(1078,136905372786841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55e16680470835 0x1e920adc3cb04a5 0x4ac04a4163872a 0x5ac3c341298252) (w 0x7c29b416b8b1e 0x6460cf87a2830f 0x6a0d1c3d909cd 0x1a2c2aa401b84ca)) (q (w 0x6a608484d2834b 0x15520d6c4650aa9 0xe3c40641b38ce2 0x63e0c784fe8377) (w 0x1d7a056c0ad0aa9 0xd8413b8009008a 0x5240ab41bd8e66 0x73e1b0827900d6))) (q (q (w 0x1ac0e780ed1089 0x1b9c2b240ed90ce 0xe433885550e3e 0x6f42af83610572) (w 0x76e2528564839f 0x6f20e7c005039d 0x7642b241bd8a16 0x19c42aa83770e3e)) (q (w 0x157c15c8039008a 0x764076800883b3 0xe434740ed837a 0xe430b41bd8572) (w 0x8a42a0821f0572 0x119c2f941d9837a 0x178c2af83dd0aca 0x10c15c803908fa)))) (q (q (q (w 0x69c10a41dd83b2 0x1a40358009039e 0x5d20d3c1d903ba 0xae401c81bd0f06) (w 0x8540ca81a70a46 0x8442241a783b2 0xe407c402180d6 0x69e0d380cf0572)) (q (w 0x6f615c803908e1 0xae401c846703b5 0x9dc20d41d988aa 0x12ea0edc46708fe) (w 0x13ac0b585ed0c3e 0x15a40d380a1014e 0x6f426983d5020e 0x1e8c29181db00ce))) (q (q (w 0x1c114820d0a82 0x119c1bc856508fe 0x7642af81cf0c6a 0x8543be877e820f) (w 0x140ec855f020e 0x1112002c1cf000e 0x1b7c0e780050342 0xd840764005839e)) (q (w 0x41e36f800501db 0x157a010c0210011 0x5ae15c80390e3e 0xe1c16583f10f9d) (w 0x1a440f816b04ee 0x15542b283790042 0x41c23f846508ce 0x178c2ae4005800a))))) (q (q (q (q (w 0x119436f4021897a 0x140348021005a 0x142c31a8008820f 0x41c00285ab005a) (w 0x4ac21d800882d7 0x12f4010855d00d6 0x16002810702d6 0x1600281cf01d9)) (q (w 0x198a010c7c90235 0x154a05fc0ff017e 0x14dc2e884cb0a1e 0x41e03b86b881db) (w 0x15520b5c19f0aa9 0x118c2aa419f884a 0x6f61b98554834f 0x15520e7c3fd06f1))) (q (q (w 0xbec2aa41d985ee 0x776202855483b7 0x15520f0c3fd08d1 0xff41bb41ab8356) (w 0x7de1fe86c883df 0x15520fdc73f0aa9 0xa2c2aa42038eae 0x82e1fe855c840b)) (q (w 0x152a0e9c3fd03a5 0xff40ae420d87fa 0x85e1fe879082bb 0xb210cc3fd09dd) (w 0x1c2c2aa402d87fa 0x89e41685548437 0x20ea0d8c1b10aa9 0xff4397423187fa)))) (q (q (q (w 0x9061fe85828477 0x1552122c3fd05f9 0x2dc2aa40e981d2 0x4e0098554816f) (w 0x1552007c00f0aa9 0x43c2aa40c18182 0x17e02f8554821f 0x155206ec0dd0aa9)) (q (w 0x6442aa40f581ea 0x8e60c582388323 0x153a124c1e5048d 0x4f422a83c5090a) (w 0x7c0c58806849b 0x9ac126424f8006 0x1d2c08d424d8766 0xecc126845504d6))) (q (q (w 0x9660958082849b 0x58a12ec3b30aa1 0xe220b1c79502ce 0xecc0f041398272) (w 0xb403b827082cf 0x9340e78455100a 0xecc0b383cf028e 0x4bc18f840284bf)) (q (w 0x4be1ca873903e6 0x11c4132c3e10a0d 0x155a138c5070aea 0x4bc13882738856) (w 0x51c1e7825f003e 0x9341d981cf02ce 0xb4238412f84ba 0x54c108825902c6)))))) (q (q (q (q (q (w 0x5541e7824d039e 0x11020b3c3b3025e 0xf7c031841d0586 0x58c016825d02ce) (w 0x4e41c7821104b2 0xf3c12681cf02a6 0x59e1d9812f02aa 0x11f4031841d0049)) (q (w 0x11540b3825703c6 0x9640b1802d0562 0x54c09c83ed0422 0xf441e7824d039e) (w 0xecc0978155041e 0x120c3f2402580ee 0x11541c8812b030e 0x544294828300ee))) (q (q (w 0x1fc01281ad0766 0x1dc1d984550506 0x13f40b582ee80ff 0xf3c0d681510322) (w 0x87c06b412f8766 0x13840c585d904aa 0x14640f381e90a6e 0x1fc0f1812f0a52)) (q (w 0x6b40a8813d08aa 0x155c1d98025079e 0x35e1ba80e880ff 0x34423e40e98362) (w 0x3a414185290a32 0x6b41e7807700fe 0x961d98455004a 0x12a415c803909b9)))) (q (q (q (w 0xb24108816d0106 0x13a40aa81ad02a6 0xf4423f82ad05ba 0x45c22a83b3004a) (w 0x5540a981ad039e 0x11fc1e882dd09d2 0xecc1e780250766 0x1fe4238550804b)) (q (w 0x13b208bc04f0c15 0x1da428a412f8202 0x1362085c12f0216 0x1922085c10b020a) (w 0x13243cf412f81fe 0x54611f86b68273 0xda2080c10109e9 0x28411a4153859e))) (q (q (w 0xde0d6803682cf 0x8620b5c07b0129 0x7e42dc40b98172 0x190c39a82408363) (w 0x6c2ca82c483d3 0x164c163401b86c2 0xd84166421180c2 0xc641ac80930e32)) (q (w 0xd64049828c847f 0x1e7c2b5424d8632 0x7c050824d0a0e 0xd84166804f047e) (w 0x90432e810e847f 0x7c3cf8208821f 0x187c07642418142 0x11f421881b303b2))))) (q (q (q (q (w 0x10c15c80390a9e 0xb2c00f80b506c2 0xd6400480470bc6 0x90428380930632) (w 0xf0a076c361047e 0x75407685a906ba 0xa8402381750bc6 0x24412085070012)) (q (w 0xd8418c8359047e 0xd6404986bd0126 0x22076c23f0632 0x6ce049831906b2) (w 0x43c18486430785 0xb2c2c982e505c6 0x75418c835906c2 0x43e0d980ed00c2))) (q (q (w 0xf0a0d9c4310a9d 0x74a0eac39d08a2 0xd641b081d503d2 0x7640e783090632) (w 0xb2c2c982e505c6 0x3b4030810f06c2 0x3f2076c23f0542 0x3b4004410f8d06)) (q (w 0x3b6049831906b2 0x75601d804501dd 0x3b20f4c1110455 0x14425040ed864a) (w 0xc0426583550a52 0x1faa028c36706d2 0x27a115c4810316 0x38c115811d009a)))) (q (q (q (w 0xc2e880a1029e 0x13604980bb002e 0x141c2e880a10411 0x163416682f1009a) (w 0x24c07680bb002e 0x7dc183830b04ce 0xd8418c8325015a 0x38e08980ee809b)) (q (w 0x24150868f0599 0x3be1b082b90072 0xb3401e803501c5 0x1e7c25f80090542) (w 0x28402680b301de 0x7dc183830b0126 0xd8418c8325015a 0x138414b8528806b))) (q (q (w 0x3e41b3836906aa 0x2c05082b90072 0xd43b882cf0dce 0x24c07686e30176) (w 0x65c294403d86c2 0x141c2b6812303a2 0x1e5c1dc88450f0e 0x10cc15c803908ce)) (q (w 0x2ec00b82cd0902 0x3b408580930dc6 0x7dc1338741007a 0x2b41b08319064a) (w 0xd8401a815f0142 0x31c19d4035864a 0xcfc266403d89a2 0x1a40ab881e809b))))))) (q (q (q (q (q (q (w 0x73c1b0813101ce 0x38e0ab8760818f 0x1de4063813700d2 0x4c409b40c786c2) (w 0x74c40785ca81df 0x30e00e80ef0186 0x27c22c8189103d 0x1140f480ef0186)) (q (w 0xbc403082cd008e 0x7405d85b5018e 0x91407680a10ef2 0x99c01a81cf0126) (w 0xc940fb83070616 0x5d200ec3610632 0xe405e806902ae 0xd8419287c90572))) (q (q (w 0x73c00e87870952 0x1a5200ec0ed006a 0x74152800906c2 0xc940fb82670126) (w 0x7601a83610632 0x9c31f40138026 0x18410880490222 0xe408740458b26)) (q (w 0x11e1b080a10572 0x13c10480e30a0d 0xc15c803901fa 0x3cc14080508093) (w 0xb3c2c9804900d2 0x164c24a836103b2 0xae401c8013008e 0x740ec80350142)))) (q (q (q (w 0x133a009c0ed064a 0x12608480478a56 0x1463af809d03a9 0x12fc02880490a0d) (w 0xd8415c80390b26 0x740ec80350f92 0x24c00180bb064a 0x126076801301fe)) (q (w 0x13401e8181008d 0x3fc25f80510a0e 0x9a201ec2b90072 0x84414f803b004e) (w 0x1c8401e802780c2 0xc641b080a10092 0x76400d80350f92 0xc05d8325003a))) (q (q (w 0x4c08580ff0126 0xa7c1ad401b81da 0x6c09c8211008a 0x2ec192801d03b2) (w 0x4c04980ed0006 0x9e2c980268037 0x80422781dd0901 0x1e7c00d842f0352)) (q (w 0x4c07f810b004e 0x3b404980030176 0x764192831906c2 0x2cc2e84013803a) (w 0x9f407e401b8012 0x28400d82b90072 0xd419283610126 0xc941cd401b8026))))) (q (q (q (q (w 0x740ec801b0b26 0x6c00b80088037 0x1642009c0130126 0x5e1b0831f0686) (w 0x7c00187690175 0x7606888128037 0x171c1fb82ad0b01 0x4c04340278e42)) (q (w 0xd637b80138d52 0x8b4260403987e6 0xf60fe82388077 0x69c0de83bb0181) (w 0x11b2022c0130462 0x80c154404786c2 0xd840d381bd0026 0x13603587468093))) (q (q (w 0x146125823d01f9 0x73a030c0a309ad 0x1232043c1ad08ce 0x46a049c17902f6) (w 0xcc123409d84d6 0x1d9c318403380ee 0x2ce13b87368147 0x2f6009834903a5)) (q (w 0x222061c07701f5 0x1dc2de82470276 0x31e0f281cc8113 0x1582068c0770491) (w 0xc4c29740e386da 0x3be0f0848081db 0x59207cc07701f1 0x1dc07e40fb80ee)))) (q (q (q (w 0x42603b824681fb 0x127a085c07703a1 0x1dc30d410f80ee 0x44e03b86188223) (w 0xfa208ec0770d4d 0x1dc159413780ee 0x21603b80848273 0x14aa0a7c0770d5d)) (q (w 0x1dc362415f80ee 0x60603b85e482cb 0x6a028c07700a1 0x21c3d3401b800e) (w 0x2de1b080b680ef 0x46a073c36101cd 0x8ec33a41a987be 0x1fbc08d41ad8026))) (q (q (w 0x100c0f983c6839b 0x756105811a83a3 0x76601f87e30f49 0x46a0eec5a70235) (w 0x28407e41e18152 0x7a61f3811a83cb 0x1032100c23102c9 0x1f407a42038256)) (q (w 0xb742e382dd079a 0x1f614e81a7001e 0x218207ac04f0185 0x205408d420982ee) (w 0x7a611881e88423 0x46a115c3e70ae1 0xf8c10042398086 0x8f6215811a8477)))))) (q (q (q (q (q (w 0x6640a581af0105 0x154a0ccc5c90256 0xd8411fc54307b2 0x1bdc025838a8483) (w 0x153c37d83950636 0x150c1f383e30a0e 0x9041b0847f0506 0x101c05a80ea8097)) (q (w 0x1462075c04b06c2 0x8ce2ab85370466 0x8cc07584b70879 0x62c0c6804b06c2) (w 0x3ae1b0823f02ee 0x141c120c3e70a85 0x3ae1b080eb048b 0xa0c1f181990a9d))) (q (q (w 0xd8407582450a86 0x11dc2ef84e081d7 0x14da0ccc5190aae 0x65c0cc87691052) (w 0x9163f885570a32 0x13d2123c2210c0d 0x91c29b87690446 0x91428c81970332)) (q (w 0x3ae007804b01d6 0x1ec427a87b50a6d 0x13042ab803b0452 0x2bc14183e70a0e) (w 0xd8400787e10096 0x43a01dc0eb0a52 0x52426586df019e 0x8fc1f38507031a)))) (q (q (q (w 0x14a423f82830a86 0xee1b080eb0076 0x46a025c20d0235 0xee01d80af815e) (w 0xd9a075c31d0619 0x43e16882bf054e 0x6660bb8751055d 0x1e02106c17f0019)) (q (w 0x77a111c12b01d6 0x1e742a940eb81d6 0x100c29483950442 0x2042122c1f30bfe) (w 0x48412287af05aa 0x88c283818701d6 0x153c2ab87e103e6 0x10ac21984310a32))) (q (q (w 0xb0201dc00f0076 0x2d420340eb85ae 0x4bc0c486328447 0x601d84a30002) (w 0x3c00f802d015d 0x401d84f3017e 0x3c11581a2801f 0x3fc1b0810509be)) (q (w 0x601d800109e6 0x138a007c4330301 0x9941f284e50092 0x4240403b8a0e) (w 0x2fe090810a815f 0x4a07fc2e90201 0x46a00bc58f002e 0xc0c08d41018206))))) (q (q (q (q (w 0x128a090c231020b 0xccc00940ff81fe 0x6260008330825f 0x68e23d823b0921) (w 0x8320c6c18d0a0d 0x9ec16f420d87b6 0xeaa115c0030c02 0x14da017c02f0062)) (q (w 0x342018c4f5021a 0x52c0eb40d18442 0xf742b2410d8142 0xf7428e41d78abe) (w 0x91624487508477 0x146a0afc15f0aa1 0x222123c51f07ae 0x50625b814102f2))) (q (q (w 0x9261b8848b0965 0x141a125c1710a0d 0x126c0cc415f82be 0xbac19c81e30a32) (w 0x12dc110829b01ca 0x14a429b85570152 0x8f429941998946 0x9562498822849b)) (q (w 0x53e2ab814f09c1 0x1e043fd810d0011 0x95409581f10162 0x4a058c5570a52) (w 0x6f40d383bb0182 0x1a40ab85e28183 0xfc0d58008821b 0x2184050817701c2)))) (q (q (q (w 0x6440f1812b00a2 0x434004403f80f6 0x3ba028c00100f6 0x12d203dc0010162) (w 0x5c2c0834300e2 0x40098277029e 0x1ec0af85290442 0x1c602185570856)) (q (w 0x14613b80b700a1 0x150c03880c1007d 0xfc0a08506807f 0x88403880c10aa2) (w 0x6642a181c50086 0x155c01585370a52 0xfe07f85290a6e 0x155a038c8510199))) (q (q (w 0x8c401f823f047a 0x37c32a801480f7 0x141c097813703c6 0x14bc12683db0052) (w 0x8c401f85330856 0x4bc09b401580f6 0x154c11081388053 0x5601f80150163)) (q (w 0x154c28c81e70051 0x1ec118803f0aae 0x14dc07f8015005a 0xa601f8552802b) (w 0x1c42838223061d 0x150c2ab859f05ae 0x2b42d3407188e6 0xa40388015020e)))))))) (q (q (q (q (q (q (q (w 0x4a014c543007e 0x19400440718166 0xb6c08c82cb0996 0x428380cd059e) (w 0x2dc39b81bd00a2 0x155c2a9801304ee 0x10c00a803f08ee 0x1fc08d40658052)) (q (w 0x10c00a80ad00f7 0x2ea021c03f00ca 0x163c00b80a3000e 0x5e00080670456) (w 0x1c2021c0430b3d 0x169c03d4065837a 0xfc014804300ca 0x5607f8537002a))) (q (q (w 0xa6168835506cd 0x123401fc2530031 0x85c08d40438052 0x19e02e820c80cb) (w 0xce425383350031 0x1fec004407b8052 0x540ea40a38256 0x2de000816a8167)) (q (w 0x2ca060c23b0a35 0x2ce00a84af0462 0xac00080b90129 0x14a40598557002a) (w 0x2ce128811a8057 0x9ac3f780b70a0d 0x2e641480c0816f 0x46a015c02b0a6d)))) (q (q (q (w 0x77a060c0151002 0x2b2066c0010252 0x3862d380df8056 0x302086c1a50b4d) (w 0x16ac08d40c181c2 0x2c122850681c3 0x138405a8095019a 0x12dc08481e303da)) (q (w 0x88406a80d30aae 0x30411080330002 0x2a407080a9002a 0xac0d2400b802a) (w 0x400580150ba6 0xce1f2854e8057 0x17c2c0862f04d1 0x75c05b80b880bf))) (q (q (w 0xac005801501be 0x1bea005c0ff0a6e 0xae35683cd0dee 0xac16786f90c81) (w 0x4077800b072a 0x11340f180848057 0xe543308177033e 0x216005821b0692)) (q (w 0x16840f1820901b9 0xb3c37c800b0056 0x14a2015c02b010a 0x54428c40858162) (w 0x2c601580a9010a 0x42042c02b0109 0x121c142828700b6 0x208c21c81c704c2))))) (q (q (q (q (w 0xd4c07c85850442 0x6140c1836706aa 0x2a421b81070b76 0x14a411085530016) (w 0x4740e481088023 0x146400880ad0aa2 0x150c29482210aa6 0x21401580b105ae)) (q (w 0xae0f9819c8023 0x44042c2010a9d 0x2b4074800a8163 0xe941bf40b78162) (w 0x9b4092856f0112 0x122425084970726 0x60c0c2806708de 0x19e06980d50b76))) (q (q (w 0x16e02d826f01d5 0x7e4140814504fd 0x56c19784e104c2 0x30c02b86dd0666) (w 0x16c03380f90142 0x8841b3835506a6 0x154c29481c5086e 0x2a42a782d70a86)) (q (w 0x400580ad0aa2 0x15e00880b70162 0x46a02dc4a90235 0x15c00880a90102) (w 0x15e1a286fc8023 0x27c265822f07f5 0x135428380fd00aa 0xd240c940558a86)))) (q (q (q (w 0x7c02a822700cf 0x15400f859e80ab 0x154086811a80ab 0x146202ac00f0002) (w 0x15602a8081803e 0x407e811706d1 0x19c009408984ee 0x4c1a080f280cf)) (q (w 0x3c04040b18002 0x1e3c21a8506801f 0xa640208009009a 0x19d42a885c703b6) (w 0x28405682cf0b1e 0xccc007808906d2 0x7ea020c0550026 0x4c3e48045040a))) (q (q (w 0x154007804104ee 0x7c033400f8a52 0x13c07e8055001e 0x9dc00780350122) (w 0x19d2007c00100aa 0x10623b847505e6 0x28439e80bf0f19 0x14641b581970082)) (q (w 0x11dc00f801303a6 0x1fa020c529001e 0x1040078071037a 0x1160a984ba8083) (w 0x4c19981cf01ce 0xebc0c7404d803e 0x1c098806d058a 0x19d40d68219060a)))))) (q (q (q (q (q (w 0x9dc009801f0b1e 0x110c27040078002 0x6c37180558aae 0x1c00dc0a1013e) (w 0x10400f8519009a 0x187c013834e800f 0x4c2fc8675060a 0x62c00d80278002)) (q (w 0x7c28c8041000e 0x9940248550800f 0x694022401b803e 0x4c199801b0316) (w 0x40078041000e 0x6e2b38054800f 0x30c1b382bb0a85 0x1eb43b4814d0f62))) (q (q (w 0x1c040800f0036 0x1063b4814c8037 0x1c00d81a50505 0x3ba003c001001e) (w 0x1fc007401b8002 0xccc0a984b4808b 0x1140098277006a 0x3c11f8001000e)) (q (w 0x1260038039008b 0x216c053856309bd 0x13600f83e70a2e 0x124026803d0a0d) (w 0x1c0078045072a 0x3e2308550800f 0x12e2003c0ff000d 0x1d8c3b0403d8952)))) (q (q (q (w 0xbd2022c001059a 0x12620083ff05fe 0x1c2d481010101 0x7c01e400f801e) (w 0x400781a5000e 0x64a007c00704a2 0x552020c01f0082 0x3f40278171049e)) (q (w 0x3c02080070316 0x18e422485ee8083 0xfd410f81350bb2 0x120409e80250fd2) (w 0x30c027817102e6 0x4003818b003e 0x1060078041004b 0x141c00381030a8d))) (q (q (w 0x19e0038100809b 0x1544020804d0a31 0x8bc2ec4041803e 0x5343b4805503fa) (w 0x402081a5001e 0x96040800f004a 0x72c09f813b023d 0xdbc091823708be)) (q (w 0x122425984ad0092 0x65c05580f70e9a 0x42a024c0d301aa 0x12408185070c12) (w 0x65c08185070746 0x138c3b480988093 0x29c0cb853f07ca 0x3e400380250a0e))))) (q (q (q (q (w 0x94020801f0092 0x17c01d4049800e 0x29c033884d00fa 0x141c003801f0142) (w 0x6ec1be403b8002 0x153c2a186090996 0x3f402c80530492 0x13541d18007003e)) (q (w 0x141c06a80d30066 0x12401d80070206 0x3e40078041004a 0x10402480250076) (w 0xf9401e400f801e 0x3c0d285070a36 0x10400f8007004a 0x415e80ff0002))) (q (q (w 0x176428340078a52 0x962198064801f 0x40201dc0a90201 0x4197403d8b4e) (w 0x12600082c88083 0x1692026c0010bd9 0x40fb40538002 0x166000857a80ab)) (q (w 0x1de202fc0010dcd 0x404a40658002 0x1b600085fc80cf 0x872038c0010785) (w 0x417c407d8002 0x6000815680ff 0x141a040c14b0a0d 0x1ac28340898292)))) (q (q (q (w 0x246096850680d7 0x141a04ac16f0a0d 0x5d428340998316 0x29e0a38506813f) (w 0x141a055c12b0a0d 0x1a428340b782da 0x2e60b4850680d3 0x17ea05fc5e90a0d)) (q (w 0x56409940c182b2 0x16602c85068187 0x141a066c3d30a0d 0x178c28340d38546) (w 0x376417850681ab 0x141a06fc4b10a0d 0x1b42834047808e 0x38612d850680db))) (q (q (w 0x582041c0830a0d 0x1e8c28340eb82b2 0x3c60ac80f081df 0x141a064c1590191) (w 0x90c2834005800a 0x3de0b1850681e7 0x141a07cc1d90a0d 0x5c28341018406)) (q (w 0x28e0518506802f 0x141a022c0450a0d 0x81c289405180a2 0x2a083c2470a36) (w 0x40c059400b800e 0x9e402940b38152 0x1a4040804480a7 0x11c1fb40458542))))))) (q (q (q (q (q (q (w 0x11e1e682dd053a 0x22081c0c709c1 0x14da026c04d00a6 0x1340818053800e) (w 0x11c294805704d2 0x714022800b0166 0x116056803b0066 0x1c29283bf0021)) (q (w 0x134257853e809b 0x1c0d180450152 0x54022c0ad008a 0x11401a8015800e) (w 0x40e11f8024809b 0xccc0a9404d809a 0xa7402280130b8e 0x1c02c879f009a))) (q (q (w 0x154a026c103009a 0x134012805987b6 0x31c43684e0804b 0x54022802500a6) (w 0x156a00ac0ad0a52 0xc0c008402581c6 0xd240094045800e 0x31e00a81dc809b)) (q (w 0xc0c02680d109c9 0x14c05980c707aa 0x34600a85290016 0xc0c059804d0015) (w 0x139a063c015018e 0x14c06380e381da 0xd5c1b440c781a2 0x9dc00980170666)))) (q (q (q (w 0x14c00a80070022 0x31c0e284770166 0x13602680e2802f 0x31c23b80170022) (w 0x14c00580070166 0x5c060803c802f 0x20d4294403d802a 0x2a00bc01700a6)) (q (w 0x5c0228053009a 0x3fc00a8053007a 0x542fb803a802f 0x1c00e85248077) (w 0x7600a85a7002e 0x7400380390021 0x3fc005803b002e 0x5c01c800a803b))) (q (q (w 0x7400a82830076 0x41a00bc519002b 0xac004401d802a 0x74005806d0046) (w 0x742d481e0803b 0x35c056801d8366 0x7600b800b003a 0x20401dc1f30145)) (q (w 0x1a401d403d81aa 0x7400b8023007a 0x2c201dc01b0016 0x14201ac03504c6) (w 0xec00e8017015a 0xee02b8336803b 0x5c00e804703e6 0x1bdc03f8268807b))))) (q (q (q (q (w 0xf4005404580ae 0x2b4074401b8036 0x5c00e801b0016 0x74080800a8037) (w 0x20d400dc0170036 0x762a980530a52 0x7201ec04f0069 0x59429c401d81fe)) (q (w 0xf340224047800e 0x132c03e84ff0012 0x8c25b817702fa 0x2c00e801b002e) (w 0x6c2948033008e 0x1fbc0f040458152 0xe40d9801b008a 0x2b400dc00b003a))) (q (q (w 0x74005801701d2 0x12200bc0ff0036 0x1c008401b853e 0x8fc0298007802e) (w 0x3240ef4011802e 0x4607f8010803b 0x760fc83490039 0x5c02984af000d)) (q (w 0x540808518808b 0xa401f40118022 0x14c1208006802b 0x11400580170022) (w 0x2e0d0800781fe 0x1a008c229000d 0x119c0034017845a 0x11e0448006808b)))) (q (q (q (w 0x1a024c0db000d 0x364003404d8426 0x14e10a800680a3 0x1a02bc20f000d) (w 0x2fc003406d814e 0xde01b800680fb 0x1a02fc05f000d 0x34c003407f8f16)) (q (w 0x2262e680068103 0x1a051c19b000d 0x15e4003407780ee 0x2a62818006814f) (w 0x1a056c6df000d 0x3cc0034005800a 0x1e04380068163 0x75a035c06b0195))) (q (q (w 0x8c402d408780ce 0x7f4008800e80b7 0xdc2fb805a801f 0x19c002405b80be) (w 0xc038406780d6 0x7bc02380670102 0x82001c03700b6 0x16c001806b010e)) (q (w 0x14400440678416 0x19c04e40498092 0xdc00187c90416 0x5dc06285ba8007) (w 0x24058807d014e 0x7c29c80230056 0x16a4118811b0862 0xb7400d406780be)))))) (q (q (q (q (q (w 0x2403481f30076 0x3fc03380230056 0x212001c05b0006 0xdc02f800304d6) (w 0x6e02680ae8007 0xa010c02d0041 0x82015c1cf03a6 0x11c010403b8606)) (q (w 0xec02f802a8043 0xee01b802b80be 0x2026c0e50a6d 0x11c13b8787016e) (w 0x60018047039e 0x146202dc0630235 0xa0c0104063809a 0x20fa010c001008e))) (q (q (w 0x2b2033c5e70352 0x44a034c021008a 0x9c2c080a108b6 0x12ec28c801105ba) (w 0x1413b801301ce 0x18a002c003039e 0xb4002805b043e 0xec029801108ae)) (q (w 0xea002c0690042 0x284302401181ba 0x79c10480f900fe 0xb42ab85370a32) (w 0x3840ca800b0012 0x140018011015e 0x3fc01d8069039e 0x2600d8005806e)))) (q (q (q (w 0x4604780970311 0x2406780f50495 0xc01580e7000a 0x1b52010c05f039e) (w 0x132013c57100f2 0xe0c013853700ce 0x92c04a84570022 0x146400180cd00a2)) (q (w 0x92c0668557052a 0xac0168009000a 0x8ca002c02100be 0xac00281770132) (w 0x2ba002c03701fe 0x1406f8009800e 0x28c04140118006 0xc00280ab00da))) (q (q (w 0xfc41f681108043 0x1e7c0f180770712 0x254051818d01de 0x2ac0c3801f0042) (w 0x1600180050022 0x624223808d0385 0x73c1c3800b0082 0x140578057008e)) (q (w 0xc5c04d40118006 0xe0c22684530382 0xc002800b0022 0xe1c22380548023) (w 0xc02381cf0852 0xe0c1e34021800a 0x4404581c30042 0xc05780570016))))) (q (q (q (q (w 0x1f340204011800a 0xc5c3204021870e 0x8604d80210706 0x9e1c387cd00c9) (w 0x8401383830229 0x2c03680110372 0x140018047039e 0x860c980fc8023)) (q (w 0x1422781c100ea 0xd240104027809e 0x9c37180208057 0x82013c04f00da) (w 0x1bc015802703fe 0x4008848f009e 0x600280b100da 0x405c80350009))) (q (q (w 0x11c09040018006 0x13c4082401189e2 0x600080108043 0x11c0e780e10005) (w 0x4407f80008023 0x2f405d40018036 0x2b40038011835a 0x113a003c0010006)) (q (w 0x5c0db81bf00e6 0x14003800b00a6 0x11409040078002 0x400384f1015a) (w 0x73c3998010800f 0x1e003800300be 0x8c4003805f0041 0x27c004878e800f)))) (q (q (q (w 0x3fc00340098122 0xdc00180010012 0x6d40d787f88003 0x14c0248030800f) (w 0x3c37d8333000e 0x22407b80910a12 0xe5402f80af039e 0xc0028001006e)) (q (w 0x140f980a88003 0x600180010156 0x12a4000805f0399 0x84400040038462) (w 0x1602f84570866 0x402f81cf01e1 0xe28c8003000a 0x5fc02e816709a9))) (q (q (w 0x34049807a800b 0x140c340078ad2 0x4001854310a2 0x6c41c180a8800b) (w 0xccc273804103f2 0x139a004c01904a6 0x641298009016a 0x152408482250052)) (q (w 0x400f853d02f6 0x2d41c180408013 0x139a005c3490362 0x78c054800b0086) (w 0x40bc817b0012 0x3400f853d0a92 0x7c29e800110a2 0xbc030803e8013))))))))) (q (q (q (q (w 0x43c07e857d09ce 0x2144004802501d6 0x15842a484570002 0xc9c2a4853d000e) (w 0x2144001801f000a 0x8d2002c05f0002 0x74439c400783ca 0xc02f81cf072a)) (q (w 0x50c07d4005800a 0x29424c8061024e 0x17426a817b002a 0x102c00e84e3000e) (w 0x1740c0874b0862 0x61c025805f038a 0x1402f881508ae 0x2002c0030002))) (q (q (w 0x1e002827303d2 0x402f88150301 0x16003800502ba 0x1e00081eb0f0d) (w 0x1f340fa819d0e31 0x4c01a8711000e 0x73c011801f0002 0xc002805f007a)) (q (w 0x2a2003c0050072 0x400381f30186 0xe00180050046 0xe400180590001) (w 0x40018033000a 0xc13982388007 0xe3c199843e800f 0x15943888013083a)))) (q (w 0x1402f81cf0fde 0x1c1f084770006 0x1b80ff0002 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h45 h79 h84 h86 h90 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u48 := (R (R (R Z4124 u45 45) u109 109) u112 112)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u62 := (R (R (R Z4132 u45 45) u109 109) u126 126)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u131 := (R Z3343 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1439,(R Z2938 u185 185),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z402,Z1799,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z402⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 Z2128 34),Z4018,(R u48 (R u15 Z781 15) 48)⟩,⟨Z1192,Z2624,Z1192,Z1192⟩⟩,⟨⟨(R u65 Z130 65),(R u62 Z1504 62),(R (R Z2989 u26 26) u50 50),(R u65 Z130 65)⟩,⟨Z512,Z1894,Z3632,Z512⟩,⟨Z917,(R u107 Z2207 107),Z4047,Z917⟩,⟨(R u90 Z1267 90),(R (R Z2699 u84 84) u114 114),(R u90 Z1267 90),(R u90 Z1267 90)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R u15 Z1573 15) 63),(R (R Z3093 u64 64) u188 188),(R u65 Z233 65)⟩,⟨Z598,(R (R Z1983 u47 47) u167 167),Z3900,Z598⟩,⟨Z1038,(R u107 Z2252 107),Z4077,Z1038⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z2750 u119 119),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z330,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3139 63),Z330⟩,⟨(R (R Z668 u79 79) u109 109),Z2043,(R (R Z3930 u45 45) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨(R Z1153 u151 151),(R u127 (R u107 Z2425 107) 127),Z4158,(R Z1153 u151 151)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2821 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1470 u157 157),Z2946,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z423 1),(R u98 Z1826 98),Z3325,(R u1 Z423 1)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z2151 98),Z4028,(R u48 (R u15 Z786 15) 48)⟩,⟨Z1216,(R (R Z2642 u119 119) u123 123),Z1216,Z1216⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 Z1527 90),(R u90 Z3007 90),(R (R Z190 u66 66) u84 84)⟩,⟨(R u15 Z524 15),(R u98 Z1932 98),Z3651,(R u15 Z524 15)⟩,⟨Z960,(R (R u107 Z2217 107) u123 123),(R (R Z4055 u45 45) u109 109),Z960⟩,⟨Z1274,(R Z2722 u181 181),Z1274,Z1274⟩⟩,⟨⟨Z275,(R (R Z1630 u64 64) u160 160),Z3117,Z275⟩,⟨Z615,(R Z2008 u119 119),Z3906,Z615⟩,⟨Z1064,(R u107 Z2259 107),Z4110,Z1064⟩,⟨Z1351,(R u62 Z2767 62),Z1351,Z1351⟩⟩,⟨⟨Z342,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3175 u109 109) u126 126),Z342⟩,⟨Z710,Z2056,Z3937,Z710⟩,⟨Z1158,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z4163,Z1158⟩,⟨Z1404,Z2869,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1491,(R Z2959 u123 123),(R Z113 u131 131)⟩,⟨(R u65 Z446 65),(R u98 Z1837 98),Z3488,(R u65 Z446 65)⟩,⟨Z814,(R u98 Z2160 98),Z4032,Z814⟩,⟨(R (R Z1230 u84 84) u86 86),Z2652,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z212 1),(R u63 Z1557 63),(R u63 Z3029 63),(R u1 Z212 1)⟩,⟨Z546,(R u98 Z1943 98),Z3756,Z546⟩,⟨(R (R Z964 u81 81) u84 84),(R (R u107 Z2222 107) u123 123),Z4062,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2733,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u15 Z305 15),Z1646,(R Z3121 u123 123),(R u15 Z305 15)⟩,⟨(R u15 Z621 15),(R u48 Z2013 48),Z3914,(R u15 Z621 15)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2329,(R (R Z4128 u45 45) u109 109),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1367 u155 155),(R (R (R Z2804 u86 86) u114 114) u126 126),(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1770 u33 33) u43 43),(R (R (R u62 Z3201 62) u64 64) u190 190),(R Z350 u79 79)⟩,⟨Z720,(R Z2063 u112 112),Z3946,Z720⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u90 Z1423 90),Z2904,(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1496 u95 95),(R Z2964 u123 123),(R u65 Z126 65)⟩,⟨(R u65 Z452 65),Z1852,Z3506,(R u65 Z452 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R u107 Z2200 107),(R (R Z4040 u45 45) u109 109),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1259 u17 17) u26 26),Z2681,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R u63 Z1568 63),Z3075,(R u65 Z226 65)⟩,⟨(R u107 Z558 107),Z1958,Z3866,(R u107 Z558 107)⟩,⟨(R u18 Z972 18),(R u48 Z2240 48),Z4073,(R u18 Z972 18)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2746,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1655 u95 95) u128 128),(R u63 (R u62 Z3126 62) 63),(R u15 Z317 15)⟩,⟨Z650,(R u48 Z2020 48),Z3923,Z650⟩,⟨Z1129,(R (R (R Z2376 u109 109) u112 112) u126 126),Z4153,Z1129⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2814 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z388,(R u107 Z1790 107),(R u63 Z3243 63),Z388⟩,⟨(R (R (R u15 Z747 15) u47 47) u143 143),(R u107 Z2094 107),Z3956,(R (R (R u15 Z747 15) u47 47) u143 143)⟩,⟨Z1184,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1184,Z1184⟩,⟨Z1430,(R (R Z2910 u119 119) u128 128),Z1430,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1447,Z2943,(R u65 Z24 65)⟩,⟨Z403,(R u34 Z1800 34),Z3317,Z403⟩,⟨(R u15 Z782 15),(R u34 Z2131 34),Z4019,(R u15 Z782 15)⟩,⟨Z1197,Z2630,Z1197,Z1197⟩⟩,⟨⟨Z139,(R u62 Z1510 62),Z2994,Z139⟩,⟨(R u15 Z513 15),(R (R Z1900 u97 97) u109 109),Z3633,(R u15 Z513 15)⟩,⟨Z935,(R u107 Z2209 107),Z4048,Z935⟩,⟨(R u90 Z1268 90),Z2700,(R u90 Z1268 90),(R u90 Z1268 90)⟩⟩,⟨⟨(R u65 Z237 65),Z1606,(R (R Z3094 u64 64) u188 188),(R u65 Z237 65)⟩,⟨Z612,(R (R Z1984 u47 47) u167 167),Z3901,Z612⟩,⟨Z1039,(R u107 Z2253 107),(R (R Z4104 u45 45) u109 109),Z1039⟩,⟨(R u90 Z1337 90),(R Z2752 u119 119),(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩,⟨⟨Z332,(R u98 Z1735 98),(R u127 Z3161 127),Z332⟩,⟨(R (R Z670 u79 79) u109 109),Z2044,Z3934,(R (R Z670 u79 79) u109 109)⟩,⟨(R Z1154 u151 151),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z4159,(R Z1154 u151 151)⟩,⟨Z1394,(R u63 Z2823 63),Z1394,Z1394⟩⟩⟩,⟨⟨⟨Z88,(R Z1471 u157 157),Z2956,Z88⟩,⟨(R u65 Z434 65),(R u98 Z1827 98),Z3327,(R u65 Z434 65)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z2152 98),Z4029,(R u48 (R u15 Z787 15) 48)⟩,⟨Z1217,(R (R Z2645 u119 119) u123 123),Z1217,Z1217⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1529,(R u63 Z3019 63),(R (R Z191 u66 66) u84 84)⟩,⟨(R u15 Z529 15),(R u98 Z1936 98),Z3668,(R u15 Z529 15)⟩,⟨Z961,(R (R u107 Z2219 107) u123 123),Z4059,Z961⟩,⟨Z1277,(R Z2726 u181 181),Z1277,Z1277⟩⟩,⟨⟨Z288,(R (R Z1631 u64 64) u160 160),(R (R Z3118 u123 123) u128 128),Z288⟩,⟨Z616,(R Z2009 u119 119),(R (R Z3908 u45 45) u109 109),Z616⟩,⟨Z1065,Z2265,Z4111,Z1065⟩,⟨(R Z1363 u155 155),(R u62 Z2768 62),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z345,Z1746,(R (R (R u62 Z3198 62) u64 64) u190 190),Z345⟩,⟨Z713,(R Z2059 u112 112),Z3938,Z713⟩,⟨Z1161,Z2488,Z4165,Z1161⟩,⟨Z1412,Z2897,Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1493,(R Z2960 u123 123),(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R u98 Z1838 98),Z3495,(R u65 Z447 65)⟩,⟨Z815,(R u98 Z2163 98),Z4034,Z815⟩,⟨(R (R Z1231 u84 84) u86 86),Z2653,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z1560 63),(R u63 Z3031 63),(R u1 Z213 1)⟩,⟨(R u107 Z547 107),(R u98 Z1948 98),Z3774,(R u107 Z547 107)⟩,⟨(R (R Z966 u81 81) u84 84),Z2223,Z4063,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2735,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u15 Z308 15),Z1649,(R (R Z3122 u123 123) u128 128),(R u15 Z308 15)⟩,⟨(R u15 Z630 15),(R u48 Z2016 48),Z3916,(R u15 Z630 15)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u62 (R u48 Z2341 48) 62),(R (R Z4129 u45 45) u109 109),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1370,(R (R (R Z2805 u86 86) u114 114) u126 126),Z1370,Z1370⟩⟩,⟨⟨(R Z351 u79 79),(R u107 Z1777 107),(R u63 Z3237 63),(R Z351 u79 79)⟩,⟨Z722,Z2064,Z3949,Z722⟩,⟨(R (R Z1180 u95 95) u119 119),Z2525,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u90 Z1424 90),(R (R Z2906 u119 119) u128 128),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1497 u95 95),Z2965,(R u65 Z127 65)⟩,⟨Z455,(R (R Z1877 u33 33) u45 45),Z3517,Z455⟩,⟨(R (R Z827 u79 79) u112 112),(R u107 Z2201 107),Z4044,(R (R Z827 u79 79) u112 112)⟩,⟨(R u90 Z1262 90),Z2690,(R u90 Z1262 90),(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z227 65),(R u63 (R u15 Z1569 15) 63),Z3081,(R u65 Z227 65)⟩,⟨(R Z559 u79 79),Z1968,Z3868,(R Z559 u79 79)⟩,⟨(R u18 Z981 18),(R u48 Z2241 48),Z4074,(R u18 Z981 18)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z2747 u119 119),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1656 u95 95) u128 128),(R u63 (R u62 Z3128 62) 63),(R u15 Z318 15)⟩,⟨Z652,(R u48 Z2031 48),Z3924,Z652⟩,⟨Z1135,(R (R Z2377 u109 109) u112 112),Z4154,Z1135⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2815 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z398,Z1791,(R u63 Z3245 63),Z398⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R u107 Z2106 107),Z3958,(R (R (R u15 Z748 15) u47 47) u143 143)⟩,⟨Z1187,(R Z2615 u179 179),Z1187,Z1187⟩,⟨(R u90 Z1432 90),(R Z2911 u128 128),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1455,Z2944,(R u65 Z25 65)⟩,⟨Z405,(R u34 Z1801 34),Z3318,Z405⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z2145 98),Z4022,(R u48 (R u15 Z784 15) 48)⟩,⟨Z1200,Z2636,Z1200,Z1200⟩⟩,⟨⟨Z172,(R u62 Z1515 62),(R u90 Z2995 90),Z172⟩,⟨(R u15 Z517 15),(R (R Z1903 u97 97) u109 109),Z3639,(R u15 Z517 15)⟩,⟨(R Z938 u17 17),(R u107 Z2211 107),Z4050,(R Z938 u17 17)⟩,⟨(R u90 Z1271 90),Z2719,(R u90 Z1271 90),(R u90 Z1271 90)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1628 u64 64) u160 160),(R (R Z3096 u64 64) u188 188),(R u65 Z238 65)⟩,⟨Z613,(R Z2005 u119 119),Z3902,Z613⟩,⟨(R Z1044 u17 17),(R u107 Z2257 107),Z4108,(R Z1044 u17 17)⟩,⟨Z1341,Z2753,Z1341,Z1341⟩⟩,⟨⟨Z333,(R u98 Z1736 98),(R u127 Z3163 127),Z333⟩,⟨Z671,Z2047,Z3935,Z671⟩,⟨(R Z1155 u151 151),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z4160,(R Z1155 u151 151)⟩,⟨Z1400,(R u63 Z2824 63),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1480,Z2957,(R u1 Z102 1)⟩,⟨(R u65 Z441 65),(R u98 Z1828 98),Z3328,(R u65 Z441 65)⟩,⟨(R u48 Z793 48),(R u98 Z2154 98),Z4030,(R u48 Z793 48)⟩,⟨Z1218,(R (R Z2646 u119 119) u123 123),Z1218,Z1218⟩⟩,⟨⟨(R u1 Z207 1),(R u90 Z1532 90),(R u63 Z3023 63),(R u1 Z207 1)⟩,⟨Z541,(R u98 Z1937 98),Z3706,Z541⟩,⟨Z962,(R (R u107 Z2220 107) u123 123),Z4060,Z962⟩,⟨Z1280,Z2731,Z1280,Z1280⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1643,(R (R Z3119 u123 123) u128 128),(R (R Z296 u66 66) u86 86)⟩,⟨Z617,(R Z2010 u119 119),Z3912,Z617⟩,⟨Z1069,Z2269,Z4112,Z1069⟩,⟨(R Z1364 u155 155),Z2782,(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨(R Z347 u79 79),Z1752,(R (R (R u62 Z3199 62) u64 64) u190 190),(R Z347 u79 79)⟩,⟨Z718,(R Z2061 u112 112),Z3944,Z718⟩,⟨Z1167,Z2499,Z1167,Z1167⟩,⟨Z1413,Z2898,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1494 u95 95),(R Z2961 u123 123),(R u65 Z117 65)⟩,⟨(R u65 Z449 65),(R u98 Z1839 98),Z3496,(R u65 Z449 65)⟩,⟨Z817,(R u107 Z2197 107),Z4035,Z817⟩,⟨Z1235,Z2678,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z221 65),(R u63 Z1562 63),(R u63 Z3036 63),(R u65 Z221 65)⟩,⟨(R u107 Z548 107),(R u98 Z1949 98),Z3848,(R u107 Z548 107)⟩,⟨(R (R Z967 u81 81) u84 84),(R u48 Z2235 48),Z4067,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2743,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1653 u95 95),Z3124,(R u15 Z309 15)⟩,⟨(R u15 Z632 15),Z2017,Z3918,(R u15 Z632 15)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u62 (R u48 Z2343 48) 62),(R (R Z4130 u45 45) u109 109),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1375,(R u63 Z2808 63),Z1375,Z1375⟩⟩,⟨⟨Z384,(R u107 Z1780 107),(R u63 Z3238 63),Z384⟩,⟨Z723,(R (R (R Z2086 u33 33) u43 43) u45 45),(R (R Z3951 u45 45) u109 109),Z723⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1426,(R (R Z2907 u119 119) u128 128),Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1499 u95 95),(R u62 Z2966 62),(R u65 Z128 65)⟩,⟨(R u90 Z497 90),Z1881,Z3553,(R u90 Z497 90)⟩,⟨(R (R Z828 u79 79) u112 112),(R u107 Z2203 107),Z4045,(R (R Z828 u79 79) u112 112)⟩,⟨(R u90 Z1264 90),(R (R Z2696 u84 84) u114 114),(R u90 Z1264 90),(R u90 Z1264 90)⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1571 63),Z3087,(R u65 Z231 65)⟩,⟨Z565,(R (R Z1979 u47 47) u167 167),Z3895,Z565⟩,⟨Z1023,(R u48 Z2242 48),Z4075,Z1023⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z2748 u119 119),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1657 u95 95) u128 128),(R u63 Z3135 63),(R u15 Z320 15)⟩,⟨(R (R Z666 u79 79) u109 109),Z2040,Z3925,(R (R Z666 u79 79) u109 109)⟩,⟨(R Z1150 u151 151),(R (R (R Z2378 u109 109) u112 112) u126 126),Z4155,(R Z1150 u151 151)⟩,⟨(R Z1391 u123 123),(R u63 Z2817 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z399,(R u107 Z1792 107),(R (R (R u63 (R Z3247 u47 47) 63) u64 64) u191 191),Z399⟩,⟨(R (R (R u15 Z749 15) u47 47) u143 143),(R (R Z2115 u97 97) u109 109),Z3959,(R (R (R u15 Z749 15) u47 47) u143 143)⟩,⟨Z1190,(R Z2616 u179 179),Z1190,Z1190⟩,⟨(R u90 Z1433 90),Z2912,(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1469 u157 157),Z2945,(R u65 Z28 65)⟩,⟨(R u1 Z417 1),(R u34 Z1814 34),Z3321,(R u1 Z417 1)⟩,⟨(R u15 Z785 15),(R u98 Z2148 98),(R (R Z4024 u45 45) u109 109),(R u15 Z785 15)⟩,⟨Z1202,(R (R Z2641 u119 119) u123 123),Z1202,Z1202⟩⟩,⟨⟨Z185,(R u62 Z1516 62),(R u90 Z3001 90),Z185⟩,⟨(R u15 Z518 15),(R u34 Z1910 34),Z3641,(R u15 Z518 15)⟩,⟨(R Z941 u17 17),(R u107 Z2214 107),Z4053,(R Z941 u17 17)⟩,⟨Z1273,(R Z2721 u181 181),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1629 u64 64) u160 160),Z3111,(R u65 Z239 65)⟩,⟨Z614,(R Z2007 u119 119),Z3903,Z614⟩,⟨Z1063,(R u107 Z2258 107),Z4109,Z1063⟩,⟨Z1350,(R u62 Z2755 62),Z1350,Z1350⟩⟩,⟨⟨Z336,(R u98 Z1739 98),(R u127 Z3165 127),Z336⟩,⟨Z701,Z2053,Z3936,Z701⟩,⟨Z1156,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z4162,Z1156⟩,⟨Z1401,(R u63 Z2826 63),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1482,Z2958,(R u1 Z103 1)⟩,⟨(R u65 Z443 65),(R u98 Z1836 98),Z3445,(R u65 Z443 65)⟩,⟨(R u48 Z796 48),(R u98 Z2157 98),Z4031,(R u48 Z796 48)⟩,⟨Z1228,Z2647,Z1228,Z1228⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1538 90),(R u63 Z3025 63),(R u1 Z211 1)⟩,⟨(R u107 Z542 107),(R u98 Z1942 98),Z3726,(R u107 Z542 107)⟩,⟨Z963,(R (R u107 Z2221 107) u123 123),Z4061,Z963⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2732,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z300,Z1644,(R (R Z3120 u123 123) u128 128),Z300⟩,⟨Z618,Z2011,Z3913,Z618⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2275 u112 112),(R (R Z4127 u45 45) u109 109),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1366 u155 155),(R (R (R Z2801 u86 86) u114 114) u126 126),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨(R Z348 u79 79),Z1765,(R (R (R u62 Z3200 62) u64 64) u190 190),(R Z348 u79 79)⟩,⟨Z719,(R Z2062 u112 112),Z3945,Z719⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u90 Z1421 90),Z2901,(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1495 u95 95),(R Z2962 u123 123),(R u65 Z125 65)⟩,⟨(R u65 Z450 65),(R u98 Z1841 98),Z3505,(R u65 Z450 65)⟩,⟨Z820,(R u107 Z2198 107),Z4038,Z820⟩,⟨Z1248,Z2679,Z1248,Z1248⟩⟩,⟨⟨(R u65 Z225 65),(R u63 (R u15 Z1563 15) 63),Z3071,(R u65 Z225 65)⟩,⟨(R u107 Z554 107),Z1955,Z3854,(R u107 Z554 107)⟩,⟨(R Z969 u81 81),(R u48 Z2236 48),(R (R Z4069 u45 45) u109 109),(R Z969 u81 81)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2744,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1654 u95 95) u128 128),(R u63 (R u62 Z3125 62) 63),(R u15 Z315 15)⟩,⟨(R Z643 u45 45),(R u48 Z2019 48),Z3922,(R Z643 u45 45)⟩,⟨(R u18 Z1081 18),(R u62 (R u48 Z2345 48) 62),(R (R Z4131 u45 45) u109 109),(R u18 Z1081 18)⟩,⟨Z1381,(R u63 Z2811 63),Z1381,Z1381⟩⟩,⟨⟨Z387,(R u107 Z1789 107),(R u63 Z3241 63),Z387⟩,⟨(R u15 Z735 15),(R u107 Z2093 107),Z3955,(R u15 Z735 15)⟩,⟨Z1182,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1182,Z1182⟩,⟨Z1427,(R (R Z2909 u119 119) u128 128),Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1500,(R u62 Z2977 62),(R u65 Z129 65)⟩,⟨(R u90 Z501 90),Z1882,Z3613,(R u90 Z501 90)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R u107 Z2205 107),Z4046,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 Z1265 90),(R (R Z2697 u84 84) u114 114),(R u90 Z1265 90),(R u90 Z1265 90)⟩⟩,⟨⟨(R u65 Z232 65),(R u63 (R u15 Z1572 15) 63),(R (R Z3092 u64 64) u188 188),(R u65 Z232 65)⟩,⟨Z597,(R (R Z1982 u47 47) u167 167),Z3896,Z597⟩,⟨Z1025,(R Z2247 u43 43),Z4076,Z1025⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z2749 u119 119),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z329,(R u34 Z1719 34),(R u63 Z3137 63),Z329⟩,⟨(R (R Z667 u79 79) u109 109),Z2041,Z3928,(R (R Z667 u79 79) u109 109)⟩,⟨(R Z1151 u151 151),(R (R (R Z2379 u109 109) u112 112) u126 126),Z4156,(R Z1151 u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2820 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z401,(R Z1795 u97 97),(R u127 Z3255 127),Z401⟩,⟨Z777,(R u34 Z2125 34),Z4017,Z777⟩,⟨Z1191,(R Z2617 u179 179),Z1191,Z1191⟩,⟨(R u90 Z1436 90),(R Z2934 u185 185),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
