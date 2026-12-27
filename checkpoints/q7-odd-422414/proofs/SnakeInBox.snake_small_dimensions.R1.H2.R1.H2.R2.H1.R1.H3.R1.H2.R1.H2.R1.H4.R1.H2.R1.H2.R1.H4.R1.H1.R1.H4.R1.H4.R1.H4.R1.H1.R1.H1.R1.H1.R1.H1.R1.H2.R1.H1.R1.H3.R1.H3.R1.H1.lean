import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2574470 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1482931) (lf 106390194929471083827036192) (lf 117660227125306)) (node (lf 936845489248256140) (lf 1679561) (lf 1666395641519816754) (lf 936845489248256140)) (node (lf 12550643867) (lf 114912656949392) (lf 3383707) (lf 12550643867)) (node (lf 58827831894059) (lf 136904298930389) (lf 3309923) (lf 58827831894059))) (node (node (lf 13356032135) (lf 828762948696850582) (lf 1612345848116297798) (lf 123159932829786)) (node (lf 15944596496403) (lf 5973352521) (lf 68727597867061) (lf 15944596496403)) (node (lf 990878240020267148) (lf 133605361344659) (lf 3506479) (lf 990878240020267148)) (node (lf 1417357) (lf 12765570287405265141786) (lf 3416479) (lf 1417357))) (node (node (lf 13624270987) (lf 16711622837) (lf 136904835915977) (lf 138553901154406)) (node (lf 10268893319) (lf 7181262859) (lf 13872528070709319761976) (lf 10268893319)) (node (lf 1368103) (lf 1761367) (lf 3178821) (lf 1368103)) (node (lf 1450033) (lf 68725718491165) (lf 1179664) (lf 1450033))) (node (node (lf 9731956875) (lf 1532077) (lf 1062978719843958954) (lf 9731956875)) (node (lf 31337759285257) (lf 14832738445) (lf 1056831) (lf 31337759285257)) (node (lf 3825541159) (lf 66526963769431) (lf 3539287) (lf 3825541159)) (node (lf 11289920815357093109778) (lf 8265136760400524181660) (lf 117658213859356) (lf 11289920815357093109778)))) (node (node (node (lf 9799024774) (lf 1482901) (lf 15101296848) (lf 1523770)) (node (lf 3422740499) (lf 1630279) (lf 134706483716275) (lf 3422740499)) (node (lf 12550627467) (lf 50033618231379) (lf 3178773) (lf 12550627467)) (node (lf 129205167055019) (lf 123709622395033) (lf 3309929) (lf 129205167055019))) (node (node (lf 92919001325703) (lf 100617260679318) (lf 15638257891) (lf 133055537627226)) (node (lf 954862087250813074) (lf 14564270279) (lf 139104664576213) (lf 954862087250813074)) (node (lf 1261710) (lf 1744981) (lf 3408183) (lf 1261710)) (node (lf 25841409253391) (lf 990912328639266970) (lf 3441023) (lf 25841409253391))) (node (node (lf 24740957921293) (lf 9150418326558640242840) (lf 136355079848104) (lf 1982578)) (node (lf 118207768879239) (lf 129207314768011) (lf 136905574121656) (lf 118207768879239)) (node (lf 56628003266567) (lf 12617996332616565440534) (lf 3408207) (lf 56628003266567)) (node (lf 97318524526737) (lf 123709890977949) (lf 100065759117336) (lf 97318524526737))) (node (node (lf 11745222795) (lf 1482909) (lf 139104127639757) (lf 11745222795)) (node (lf 828746454143238280) (lf 1504253957957566534) (lf 8658067553) (lf 828746454143238280)) (node (lf 12416524455) (lf 66526963769417) (lf 3440987) (lf 12416524455)) (node (lf 102816619585683) (lf 9298167940976408625308) (lf 128653330300956) (lf 102816619585683)))) (node (node (node (lf 9597689991) (lf 31339772796951) (lf 194620672491619) (lf 119861129461846)) (node (lf 12013707411) (lf 6912794631) (lf 134156727894194) (lf 12013707411)) (node (lf 120409073868939) (lf 50033618214931) (lf 3490077) (lf 120409073868939)) (node (lf 1053944578930204810) (lf 9150593986187843240088) (lf 3391859) (lf 1053944578930204810))) (node (node (lf 900812294652502150) (lf 66524279136281) (lf 15504007335) (lf 128657893703776)) (node (lf 30238247673875) (lf 15638143177) (lf 1117027414004367540) (lf 30238247673875)) (node (lf 53328528777241) (lf 14564368595) (lf 3522871) (lf 53328528777241)) (node (lf 11142112669538808283150) (lf 1810525) (lf 83572547584016) (lf 11142112669538808283150))) (node (node (lf 918828892453707914) (lf 1414164371814629402) (lf 1630362445917470762) (lf 138554706460786)) (node (lf 118209782145171) (lf 5436448843) (lf 70926889492573) (lf 118209782145171)) (node (lf 127005875314855) (lf 972895731106496662) (lf 3539279) (lf 127005875314855)) (node (lf 11879653521) (lf 121510733389981) (lf 123155503644696) (lf 11879653521))) (node (node (lf 82209907429036952849072140) (lf 2072733) (lf 1925351) (lf 82209907429036952849072140)) (node (lf 972878684850651272) (lf 1712209) (lf 3293443) (lf 972878684850651272)) (node (lf 15637815465) (lf 136903762043093) (lf 3318163) (lf 15637815465)) (node (lf 837769598330101906) (lf 6376087639) (lf 138548935098396) (lf 837769598330101906)))) (node (node (node (lf 11208351879) (lf 11437260579666835849238) (lf 15705358563) (lf 1753174)) (node (lf 12013756563) (lf 126457260597382) (lf 133605831098546) (lf 12013756563)) (node (lf 10478164982626875817996) (lf 133605361361107) (lf 3326245) (lf 10478164982626875817996)) (node (lf 11879686315) (lf 51133398278171) (lf 3449251) (lf 11879686315))) (node (node (lf 9597722763) (lf 16711622839) (lf 1908841) (lf 128658296356966)) (node (lf 47832447000599) (lf 6107537483) (lf 70926621024345) (lf 47832447000599)) (node (lf 1417385) (lf 16443449557) (lf 3506491) (lf 1417385)) (node (lf 11879702671) (lf 51133398294557) (lf 119856431841296) (lf 11879702671))) (node (node (lf 1140973575) (lf 12550824091) (lf 15906726091) (lf 1140973575)) (node (lf 118209782145159) (lf 14832771277) (lf 1711436585663037532) (lf 118209782145159)) (node (lf 819750800968704134) (lf 118211594469526) (lf 3408215) (lf 819750800968704134)) (node (lf 63225878454323) (lf 139103322218701) (lf 133051108442136) (lf 63225878454323))) (node (node (lf 114908697059465) (lf 4228309039) (lf 1990771) (lf 114908697059465)) (node (lf 50031738707987) (lf 5436416017) (lf 3449251) (lf 50031738707987)) (node (lf 32438747504683) (lf 123709622509721) (lf 3473761) (lf 32438747504683)) (node (lf 1482805) (lf 53332555735073) (lf 123157516910646) (lf 1482805))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 123709890961617) (lf 119859250413626)) (node (lf 936845489248256136) (lf 1745097) (lf 1666395641519685682) (lf 936845489248256136)) (node (lf 14698127515) (lf 123159329734800) (lf 3522823) (lf 14698127515)) (node (lf 58827026554891) (lf 123709622493337) (lf 3342691) (lf 58827026554891))) (node (node (lf 13745036271623) (lf 101167352135846) (lf 1612345848116297766) (lf 126458467762266)) (node (lf 29139004497941) (lf 7047094345) (lf 139104933028083) (lf 29139004497941)) (node (lf 10403111055) (lf 981902380739747986) (lf 3522863) (lf 10403111055)) (node (lf 1941677) (lf 121510733439179) (lf 3359103) (lf 1941677))) (node (node (lf 11476885643) (lf 12416524441) (lf 136904835915945) (lf 1917034)) (node (lf 12282175639) (lf 129207314784459) (lf 136905641107641) (lf 12282175639)) (node (lf 30239724216359) (lf 12617996333166656897094) (lf 3293509) (lf 30239724216359)) (node (lf 26941189365777) (lf 123709890978005) (lf 136349106503696) (lf 26941189365777))) (node (node (lf 9731956871) (lf 1532061) (lf 1941613) (lf 9731956871)) (node (lf 84628054252200188107210772) (lf 5436432455) (lf 778303) (lf 84628054252200188107210772)) (node (lf 7046832169) (lf 53332287348761) (lf 3178841) (lf 7046832169)) (node (lf 102816619602099) (lf 9298167940976811344028) (lf 119857237147676) (lf 102816619602099)))) (node (node (node (lf 1105927) (lf 2007221) (lf 15101264080) (lf 133053390143546)) (node (lf 3422773267) (lf 5839069255) (lf 134706483585203) (lf 3422773267)) (node (lf 14698111115) (lf 63227757764691) (lf 3375385) (lf 14698111115)) (node (lf 129205167022219) (lf 136904298930329) (lf 3391851) (lf 129205167022219))) (node (node (lf 110512261177481) (lf 1515577) (lf 128108608643271) (lf 136354072559706)) (node (lf 954862087519248530) (lf 14564335817) (lf 139104664576181) (lf 954862087519248530)) (node (lf 1228942) (lf 6241820755) (lf 3424567) (lf 1228942)) (node (lf 11142112670088899674150) (lf 120960977617050) (lf 3473791) (lf 11142112670088899674150))) (node (node (lf 95117487743115) (lf 1531963) (lf 1925227) (lf 2031736)) (node (lf 118209782161559) (lf 119860459298954) (lf 136905573990584) (lf 118209782161559)) (node (lf 56628540137479) (lf 119311441748119) (lf 3440975) (lf 56628540137479)) (node (lf 11879702697) (lf 139103053766869) (lf 102264782405656) (lf 11879702697))) (node (node (lf 11745222791) (lf 2072757) (lf 139104127639725) (lf 11745222791)) (node (lf 972861642219094152) (lf 1504253957957566478) (lf 8658034785) (lf 972861642219094152)) (node (lf 15637749927) (lf 66526963769369) (lf 3473755) (lf 15637749927)) (node (lf 133603213631667) (lf 6510338139) (lf 1277980) (lf 133603213631667)))) (node (node (node (lf 10134560903) (lf 30239992635415) (lf 194621209362531) (lf 123159664394326)) (node (lf 10403111059) (lf 127008023060679) (lf 134156727763122) (lf 10403111059)) (node (lf 8043618171440365453450) (lf 12470512453668838203410) (lf 3522845) (lf 8043618171440365453450)) (node (lf 1417261) (lf 9150562459341049888920) (lf 3424627) (lf 1417261))) (node (node (lf 1812062219) (lf 12416639157) (lf 127008828350631) (lf 1835104)) (node (lf 47830433718291) (lf 14564270217) (lf 1135041812513849524) (lf 47830433718291)) (node (lf 53328528777233) (lf 14832804051) (lf 3391803) (lf 53328528777233)) (node (lf 97318524510351) (lf 53332555817037) (lf 85771570872336) (lf 97318524510351))) (node (node (lf 1171471) (lf 1414164371814563866) (lf 1630362445917274154) (lf 138555109113976)) (node (lf 12282159239) (lf 7315529805) (lf 14020102025498824900700) (lf 12282159239)) (node (lf 100617059360903) (lf 118761685926038) (lf 3293523) (lf 100617059360903)) (node (lf 797232803100295312) (lf 139103053766813) (lf 126454038577176) (lf 797232803100295312))) (node (node (lf 82209907429036952849072136) (lf 1135009372759752860) (lf 1925295) (lf 82209907429036952849072136)) (node (lf 1269787) (lf 6510223437) (lf 3326211) (lf 1269787)) (node (lf 12416524425) (lf 119311441764505) (lf 3375457) (lf 12416524425)) (node (lf 1089973376620331187) (lf 778331) (lf 100067235512366) (lf 1089973376620331187)))) (node (node (node (lf 13355835527) (lf 11437260579116744491030) (lf 16242229475) (lf 133055269191766)) (node (lf 14161240211) (lf 126458200121478) (lf 2007157) (lf 14161240211)) (node (lf 10537361557) (lf 133605361377491) (lf 3408175) (lf 10537361557)) (node (lf 1417387) (lf 12765570287955625001034) (lf 3187075) (lf 1417387))) (node (node (lf 10403029131) (lf 101717107875993) (lf 66527500755017) (lf 1884262)) (node (lf 47832446984211) (lf 7181279307) (lf 66527500640313) (lf 47832446984211)) (node (lf 1482921) (lf 14564368533) (lf 3522875) (lf 1482921)) (node (lf 11745452175) (lf 68725718605853) (lf 123154966773776) (lf 11745452175))) (node (node (lf 3154255887) (lf 12550758555) (lf 130307900334283) (lf 3154255887)) (node (lf 7896026202252887867526) (lf 15906513101) (lf 16980549853) (lf 7896026202252887867526)) (node (lf 1035923583082487942) (lf 1777753) (lf 3424599) (lf 1035923583082487942)) (node (lf 32439284424723) (lf 123709890863261) (lf 136349643374616) (lf 32439284424723))) (node (node (lf 114910844559503) (lf 1515697) (lf 64329148424243) (lf 114910844559503)) (node (lf 50031738707979) (lf 6510223377) (lf 3482023) (lf 50031738707979)) (node (lf 58827026571307) (lf 136903762043081) (lf 3490145) (lf 58827026571307)) (node (lf 7852171315) (lf 106390194929471084095537232) (lf 126456051843126) (lf 7852171315))))) (node (node (node (node (lf 1204359) (lf 1515701) (lf 123709823844560) (lf 123157785346106)) (node (lf 936845489248239752) (lf 1745101) (lf 1666395090623021106) (lf 936845489248239752)) (node (lf 12550627475) (lf 123159329702032) (lf 3375377) (lf 12550627475)) (node (lf 58827831861259) (lf 136903762026649) (lf 3424615) (lf 58827831861259))) (node (node (lf 40133852274697) (lf 101167352135830) (lf 1612345848116068390) (lf 128657491050586)) (node (lf 46731190542357) (lf 7047159881) (lf 136905641320661) (lf 46731190542357)) (node (lf 10335993998) (lf 1089988771796639890) (lf 3162419) (lf 10335993998)) (node (lf 1433647) (lf 121510733439131) (lf 3383707) (lf 1433647))) (node (node (lf 13624369291) (lf 16711622825) (lf 136904835670185) (lf 136355146301546)) (node (lf 14429659287) (lf 120410282221707) (lf 136904835801273) (lf 14429659287)) (node (lf 30239724199943) (lf 12617996333166656897046) (lf 3342661) (lf 30239724199943)) (node (lf 26941189333009) (lf 123709890977997) (lf 138548129792016) (lf 26941189333009))) (node (node (lf 96216999387271) (lf 2072763) (lf 68726792478797) (lf 96216999387271)) (node (lf 84628054252200188107210760) (lf 5436432399) (lf 210015311609918) (lf 84628054252200188107210760)) (node (lf 7046897705) (lf 66526426882073) (lf 3359067) (lf 7046897705)) (node (lf 133602945179827) (lf 9298167940976811278492) (lf 123155772080156) (lf 133602945179827)))) (node (node (node (lf 4764803079) (lf 1499191) (lf 1859683) (lf 136351925076026)) (node (lf 10134659219) (lf 6912925767) (lf 133605898215603) (lf 10134659219)) (node (lf 14698373275) (lf 47834460741651) (lf 3490073) (lf 14698373275)) (node (lf 837765199746654346) (lf 136903761928345) (lf 3457387) (lf 837765199746654346))) (node (node (lf 110512261243017) (lf 31339772813337) (lf 15638257831) (lf 138553095848026)) (node (lf 954862087519273109) (lf 15638077641) (lf 139104933028053) (lf 954862087519273109)) (node (lf 10335993998) (lf 7852499029) (lf 3473719) (lf 10335993998)) (node (lf 11142112670088899674126) (lf 120960977551514) (lf 3506559) (lf 11142112670088899674126))) (node (node (lf 112710479093899) (lf 32439015923739) (lf 59930564976683) (lf 2064508)) (node (lf 12282159251) (lf 128656552321162) (lf 136904768684216) (lf 12282159251)) (node (lf 100617059377319) (lf 119311441649815) (lf 3457359) (lf 100617059377319)) (node (lf 11879702673) (lf 121510733455517) (lf 117657945423896) (lf 11879702673))) (node (node (lf 783705509597364358) (lf 1417373) (lf 130307833036972) (lf 783705509597364358)) (node (lf 972878684850667668) (lf 1504253957957533710) (lf 3162371) (lf 972878684850667668)) (node (lf 12416589993) (lf 103972048137830297449857048) (lf 3490139) (lf 12416589993)) (node (lf 133602945163411) (lf 6510338135) (lf 133051376877596) (lf 133602945163411)))) (node (node (node (lf 11208302727) (lf 11437260579666835947558) (lf 194621209395299) (lf 126458199326806)) (node (lf 12013723795) (lf 127008023044231) (lf 1099011914909499570) (lf 12013723795)) (node (lf 1286173) (lf 120410953392339) (lf 3178789) (lf 1286173)) (node (lf 7315234859) (lf 9150593986187843141784) (lf 3375481) (lf 7315234859))) (node (node (lf 5033385995) (lf 12416639145) (lf 15503777959) (lf 136354475212896)) (node (lf 30238247673863) (lf 8560262142083443769480) (lf 1135043461982617780) (lf 30238247673863)) (node (lf 53328528744465) (lf 16443416787) (lf 3440955) (lf 53328528744465)) (node (lf 97318524477583) (lf 68725987057755) (lf 102264245534736) (lf 97318524477583))) (node (node (lf 1140973579) (lf 11584834533905444192282) (lf 1630361895557480490) (lf 1140973579)) (node (lf 14429642887) (lf 14027432139) (lf 1711438235534524508) (lf 14429642887)) (node (lf 127005875364007) (lf 972895731106496662) (lf 3375445) (lf 127005875364007)) (node (lf 1466419) (lf 139103322218709) (lf 128653061865496) (lf 1466419))) (node (node (lf 114908697059469) (lf 4228341815) (lf 1892527) (lf 114908697059469)) (node (lf 50029725442059) (lf 5436448785) (lf 3350935) (lf 50029725442059)) (node (lf 15637881001) (lf 123709622509769) (lf 3408225) (lf 15637881001)) (node (lf 1089971177462849682) (lf 778327) (lf 1425454) (lf 1089971177462849682)))) (node (node (node (lf 11208417415) (lf 101717107957911) (lf 16242262243) (lf 136353804124246)) (node (lf 14161436819) (lf 1646665) (lf 68727597867123) (lf 14161436819)) (node (lf 121506572230805) (lf 120410953375891) (lf 3440943) (lf 121506572230805)) (node (lf 1450157) (lf 12765570287955625000986) (lf 3375485) (lf 1450157))) (node (node (lf 10403045515) (lf 136901614297257) (lf 66527500754985) (lf 133056342933606)) (node (lf 47832446984199) (lf 7181393995) (lf 13872528070710125199416) (lf 47832446984199)) (node (lf 1482925) (lf 16443482325) (lf 3350935) (lf 1482925)) (node (lf 11745419407) (lf 68725987057693) (lf 126453501706256) (lf 11745419407))) (node (node (lf 3154239499) (lf 102816283967642) (lf 15772442827) (lf 3154239499)) (node (lf 1253401) (lf 14027432077) (lf 16980484317) (lf 1253401)) (node (lf 1035927981128999046) (lf 53332287348821) (lf 3473751) (lf 1035927981128999046)) (node (lf 63225878470707) (lf 139103322218653) (lf 138548666662936) (lf 63225878470707))) (node (node (lf 792713258540826760) (lf 1507504) (lf 63228563054643) (lf 792713258540826760)) (node (lf 10537361555) (lf 123709085556881) (lf 3514795) (lf 10537361555)) (node (lf 58827831877675) (lf 119311441666201) (lf 3514795) (lf 58827831877675)) (node (lf 7852204085) (lf 106390194929471084095537184) (lf 1490998) (lf 7852204085))))) (node (node (node (node (lf 1204363) (lf 16443187381) (lf 15101296856) (lf 126456320278586)) (node (lf 1204243) (lf 14228750536) (lf 134706483716307) (lf 1204243)) (node (lf 14698111123) (lf 1728595) (lf 3522833) (lf 14698111123)) (node (lf 102816082649227) (lf 136904298930377) (lf 3457383) (lf 102816082649227))) (node (node (lf 92918464454791) (lf 101167352037526) (lf 1612345298024710182) (lf 1785946)) (node (lf 10182981059645553156114) (lf 14027399367) (lf 136905641320629) (lf 10182981059645553156114)) (node (lf 1261718) (lf 1089990970819895442) (lf 3309875) (lf 1261718)) (node (lf 26941189349415) (lf 120960977617098) (lf 3408255) (lf 26941189349415))) (node (node (lf 15944059559947) (lf 16711622809) (lf 128108541313192) (lf 138554169589866)) (node (lf 100615582834823) (lf 129206375243915) (lf 136905574121688) (lf 100615582834823)) (node (lf 56628540203047) (lf 12617996333166656798742) (lf 3359055) (lf 56628540203047)) (node (lf 11879702701) (lf 139103322218715) (lf 85772107743256) (lf 11879702701))) (node (node (lf 11745239183) (lf 16980074669) (lf 68726792478765) (lf 11745239183)) (node (lf 119309428007049) (lf 5436399631) (lf 8658067577) (lf 119309428007049)) (node (lf 11879653543) (lf 66526426865689) (lf 3391835) (lf 11879653543)) (node (lf 133603213615283) (lf 9298154428528259072156) (lf 126454307012636) (lf 133603213615283)))) (node (node (node (lf 79187223900077411688054791) (lf 31339772796967) (lf 63229100089443) (lf 138550948364346)) (node (lf 10403094675) (lf 5839052807) (lf 134156727894226) (lf 10403094675)) (node (lf 120409073868947) (lf 63228026216531) (lf 3391773) (lf 120409073868947)) (node (lf 1053937981860438154) (lf 8265118743802991411352) (lf 3482023) (lf 1053937981860438154))) (node (node (lf 900812294115631238) (lf 31339772715033) (lf 15504007367) (lf 126458870415456)) (node (lf 1237015) (lf 14027399305) (lf 139104933028021) (lf 1237015)) (node (lf 18143888220177) (lf 102762974726248130400632852) (lf 3506487) (lf 18143888220177)) (node (lf 11142112670088899641358) (lf 120410617757850) (lf 3539327) (lf 11142112670088899641358))) (node (node (lf 918828891648401546) (lf 1414164371814629418) (lf 1630362445917470794) (lf 136355683172466)) (node (lf 14429642899) (lf 1679437) (lf 1121530463204868280) (lf 14429642899)) (node (lf 100616656707719) (lf 118761685926086) (lf 3490127) (lf 100616656707719)) (node (lf 11879686289) (lf 139103053766861) (lf 119856968712216) (lf 11879686289))) (node (node (lf 44533509398537) (lf 2072749) (lf 138554371571884) (lf 44533509398537)) (node (lf 972878684850667656) (lf 1504253957554880526) (lf 3187075) (lf 972878684850667656)) (node (lf 11879653513) (lf 123709622509781) (lf 3539291) (lf 11879653513)) (node (lf 133603213598867) (lf 794719) (lf 136349911810076) (lf 133603213598867)))) (node (node (node (lf 10134610055) (lf 11437260579666835947542) (lf 133606435250403) (lf 128657222615126)) (node (lf 14161207443) (lf 117661167575174) (lf 1099011914909499570) (lf 14161207443)) (node (lf 10478164982626875818004) (lf 133605092925651) (lf 3309861) (lf 10478164982626875818004)) (node (lf 7315267629) (lf 9150593986187708924056) (lf 3424633) (lf 7315267629))) (node (node (lf 5033517067) (lf 12416639129) (lf 1044962122311188646) (lf 138553498501216)) (node (lf 47830433718279) (lf 1663051) (lf 2039929) (lf 47830433718279)) (node (lf 160532187676712) (lf 14832836821) (lf 3473723) (lf 160532187676712)) (node (lf 11879702695) (lf 53332555816989) (lf 117657408552976) (lf 11879702695))) (node (node (lf 25839664226311) (lf 12550824107) (lf 15906726115) (lf 25839664226311)) (node (lf 14429905047) (lf 14832738507) (lf 1711438235534458972) (lf 14429905047)) (node (lf 127005875298439) (lf 118761685827734) (lf 3359063) (lf 127005875298439)) (node (lf 32439284441139) (lf 123709890928797) (lf 1245208) (lf 32439284441139))) (node (node (lf 97316511015049) (lf 4228341807) (lf 15705358510) (lf 97316511015049)) (node (lf 50031738724379) (lf 6510223433) (lf 3416479) (lf 50031738724379)) (node (lf 1400875) (lf 136904298930391) (lf 3440993) (lf 1400875)) (node (lf 1089973376486105234) (lf 1843297) (lf 119858981978166) (lf 1089973376486105234)))) (node (node (node (lf 13355901063) (lf 101717107859607) (lf 1892455) (lf 138552827412566)) (node (lf 7748434236364146507923) (lf 5436416071) (lf 68727597867093) (lf 7748434236364146507923)) (node (lf 14832345237) (lf 133605092909203) (lf 3457327) (lf 14832345237)) (node (lf 11879686285) (lf 12765570287955624935450) (lf 3391869) (lf 11879686285))) (node (node (lf 11476787339) (lf 12416622745) (lf 1621361843598065704) (lf 136354877866086)) (node (lf 10268893331) (lf 6107521035) (lf 13872528070710125068344) (lf 10268893331)) (node (lf 12081004712) (lf 14832803989) (lf 3547567) (lf 12081004712)) (node (lf 792729753094504590) (lf 68725718556701) (lf 128652524994576) (lf 792729753094504590))) (node (node (lf 3154239495) (lf 1532085) (lf 129207851638955) (lf 3154239495)) (node (lf 13745439023113) (lf 15906611405) (lf 139104597410012) (lf 13745439023113)) (node (lf 1384489) (lf 48934106603545) (lf 3490135) (lf 1384489)) (node (lf 11289920813158069854226) (lf 9298167940976811344076) (lf 102265050841116) (lf 11289920813158069854226))) (node (node (lf 936828446616682632) (lf 178126521466952) (lf 1666395641519816786) (lf 936828446616682632)) (node (lf 10537361547) (lf 123709085524113) (lf 3547567) (lf 10537361547)) (node (lf 32438747488267) (lf 136903762043033) (lf 3162467) (lf 32438747488267)) (node (lf 12416622771) (lf 106390194929471084095471648) (lf 136351656640566) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa1a32ac31b069d 0x166428e46578556 0x18cc1b585d68cb3 0xdf4143465b8c96) (w 0x15de2cc85768cbb 0x168c27245978b2e 0x16942b945018a02 0x19862d285a28cbf)) (q (w 0x1004331c4e50ae6 0x161e27d85868ccb 0x195a330c6610b29 0x51c0d5466785aa) (w 0x189c1db85ea8cd3 0x19b62d684e48cd7 0x19be27284ff0b5d 0x22338c1810359))) (q (q (w 0x166c292467383de 0x77e09b81df0a2a 0x12d2292c0d70259 0xaac1ab4675840e) (w 0x10d41ab4677854e 0x19ee0ff81f08cf3 0x101c20483310ccd 0x4fa33ec3ad0756)) (q (w 0xe24205467f847e 0x1a0e062812a8d03 0x22342c0c5024d 0x15ea343c5f300d2) (w 0x163c2a6457b8afa 0x153e2be854e8a9b 0x13e429546898a42 0x15962d2856489f3)))) (q (q (q (w 0x14ca345c4fd0a71 0x1a2c2b6468d8b42 0x1a3e2b2859c8d17 0x9f4348c19d04e5) (w 0x9fc27a85448d27 0x16a427245458a32 0x19be33785308b53 0x1a561ec83d5050d)) (q (w 0x197233fc2430cfd 0x13ec28f465d86e6 0x1a5e085800889f7 0x13f42974699820e) (w 0x102433383a689fb 0x16642ad469b878e 0x155e2d285568d3b 0xa1c25882db09bd))) (q (q (w 0x147c2c785aa8d3f 0x1a860d7851f89ca 0x1a8e11b80c301d1 0x6bc291c4ff0a45) (w 0x1a742a546a58ac2 0x1aa61e782868d4f 0x167a355c5570ae5 0x71c09f46ad8b42)) (q (w 0x1ac62a0827e8d5f 0x13d609b84f50a31 0x49a28cc0690251 0x1ad608286b3817e) (w 0x1aba35bc4a30995 0xfc12e46af8396 0x41400446b98252 0x1a409646bb8212))))) (q (q (q (q (w 0x26400446bd8212 0x4ac0938225007a 0x14a2360c0d70d7f 0x86c12886c38d1a) (w 0x1b1e25184908d8b 0x151a364c107024d 0x16842b345478b4a 0xe74365c5590b4b)) (q (w 0x1b3e187839c8d9b 0x4fa295c6590a55 0x1334105865982e2 0x9f41c5819d0996) (w 0x2aa369c2370da3 0x1b56104833f023e 0x1abc0db82010445 0x1b5604686d48daf))) (q (q (w 0x1b6607880ef080e 0x23c08dc11b0155 0x1b64093833b0412 0x1b6611b80c30d46) (w 0x18f436dc30f0c45 0xcfc08e80aa8c7b 0x103c318411d811e 0x16b62be85ac8dbb)) (q (w 0x1b7e31984eb0c95 0x179431b83bb0c41 0x4e409e82488dc3 0x164e2cc85928dc7) (w 0x51c31146e58a6a 0x81413946e78bee 0x1bae2ca84c08dd3 0x354376c0cf0011)))) (q (q (q (w 0x14ae29581b08ddf 0x1454378c59b09d9 0x60c379c1370002 0x16842c846f582f6) (w 0x1bde0c081b08b23 0x97c37cc33b0155 0xba37dc0e901de 0x13b400046fd8566)) (q (w 0x127424144ed89de 0x1bfe0cc819089df 0x9ca380c33307d1 0xeaa381c1390276) (w 0x13fc29d4705821a 0x14ee0a3842689ff 0x852383c49b09bd 0xfc09447098d86))) (q (q (w 0x1aa2386c0430e17 0x1c3e1d386a98796 0x1632388c097024d 0x77412847138b1e) (w 0x1c5e0c084528e2b 0x93a2c5c5a10b15 0x51c10a471989fe 0x1c7615980848e37)) (q (w 0xeba38fc01d0255 0x16642c247218636 0x16661e282868b0b 0xeaa391c337050d) (w 0xdd4143472585ae 0xe1c143472786de 0x133410384b28e53 0xf0c2cc4207898e)))))) (q (q (q (q (q (w 0x1cae04d81268b33 0x6fa396c365097d 0x75412e472f8336 0x132c0ba84468e63) (w 0x5c42664733898e 0x8940b4815a8e6b 0x70413e47378452 0x13dc29982528e73)) (q (w 0x13de0c081ad0a36 0x9f239dc3f30c4d 0x4f40e9873d840a 0xc403f473f8276) (w 0x1d06030808103a2 0x9fc00086f10a81 0x28401280230a83 0x4bc07180e5014a))) (q (q (w 0x1bc610081f0814b 0x1d0e23a84730831 0x1d160eb81db0de5 0x136e26d820b0969) (w 0x8043a3c7430921 0x6f40ad47498e7e 0x8d41ac8229086a 0x24360809b0132)) (q (w 0x1b060958127007a 0x1b8c3a5c19d04f9 0x7d412e874d84e6 0x1a4030803f0e7e) (w 0xa1a3a7c1290012 0xf143a78207055a 0x102c20383c9078e 0x49c06b80c50696)))) (q (q (q (w 0xc6c18a831d0d32 0x18409443158e76 0xd3c1538286863b 0x1c9c1e283c30816) (w 0x1d3e39d8315078a 0xb54155836f050d 0x1d3c1d38409080e 0x8a218ac73b062a)) (q (w 0x1cfc34f874d03ee 0x40c18d83a50812 0xddc1988127021a 0xd6439d837506f2) (w 0x14035801900c6 0x354095801b06ae 0x7ac1144315862a 0x102c16c84068d3f))) (q (q (w 0xa0414283930e77 0xce423684de8e9f 0x24c0954751850e 0xfd430c47538252) (w 0x199c2034315862a 0x7ac12e47558812 0x15162a281368eaf 0x1d6620482ab080d)) (q (w 0x74a3adc33909bd 0x137a3aec74b02e2 0xab4205475f8946 0x184407b85e08ec3) (w 0xae01582868ec7 0xf923b2c2a9052d 0xeb21f1c3e3050a 0x123a1e7c3cf0586))))) (q (q (q (q (w 0x5d426543e5867a 0x1c941d74767898e 0x1da61bb864a8e4b 0x12fa3b5c2fd0811) (w 0x1274330c4e50cc2 0x1dbe33183fc8edb 0xe6c3b8c5a50b4d 0x13a41da877389ca)) (q (w 0xafc2a0477587d6 0xddc1a947778572 0xe9c02282cc8ef3 0x122c25840458756) (w 0x117c12e477b8406 0x150222fc10d075e 0xa1a3bec3110612 0x1ca23bfc3890706))) (q (q (w 0x163c2b547298702 0xaf422a839b0b1a 0x20400880308b1b 0xed41cf458f810a) (w 0x1e0e08181288f03 0x492337c66f042d 0x13f42af478580c2 0x13923c3c21709fb)) (q (w 0x14c09245ab8b56 0x156c2bb83fc824b 0x15de0c587568ab7 0x9f23abc2f70801) (w 0x59c0ad478983a2 0x13942d6855e8f17 0x1e362d384e48b5b 0x89a3c7c3bd0edd)))) (q (q (q (w 0x1dba11dc14f0476 0x16842d34791876a 0x134c2cfc4e50b3e 0x168c32f83fa89a7) (w 0x157e2be855e8b47 0x139412a84ff0b5d 0x197e14c834e84ab 0x19ba298c53f0a61)) (q (w 0x1e5605c87938462 0x1e5e1a7801f06a5 0x197a3ccc22b04f9 0x8f4266465f8f2e) (w 0x1e761bb87328f37 0x56a3cfc3770809 0x1e861118225003a 0x88a3d1c28d0685))) (q (q (w 0x25c11247a5846a 0x129c0f284908f4f 0x14cc2d0878c8f53 0x4aa3d5c2530a67) (w 0x102a3d6c053015e 0xf141d347af86b6 0x5ac22347b18586 0xfea3dac4cd0f67)) (q (w 0x9fa355c3470d56 0x80c25a427f8a86 0x13922a1c48f0932 0xe1426545a38b46) (w 0x15b62be856c8f6f 0x197a3dcc111075d 0x26409347bb86de 0x14ce29982508f7b))))))) (q (q (q (q (q (q (w 0xffa3dfc3d509bd 0x1dc41ce47c18cc6 0xcdc205477189ca 0x1a5426f47c38812) (w 0x1f1e14682e88f8b 0x49a395c0970e55 0x16842b3839d01e6 0x4aa2b3c4e50b4e)) (q (w 0xa1a2d3c127007a 0x8e426547c98e76 0x136e19e84da8f97 0x1e02063c0c70475) (w 0x9d4362423b87d6 0x1e061f587908d8b 0x2355c3ed0d55 0x13cc00044f189e2))) (q (q (w 0x3e281800e8003 0x4da279c515026d 0x155419741378a2e 0x13962d784e4865f) (w 0x1432281c5a10a1d 0x15f4288450d8afa 0x141e29f85068a1f 0x3a288c53f0a25)) (q (w 0x166c2bf400f8a7e 0x14562b885528a27 0x9fa278c57109e1 0x14f4000427f8ae2) (w 0x145e19a877a8003 0x1e0229ec27b0dad 0x82c3a4453f89d2 0x155615e87c68aa7)))) (q (q (q (w 0x9422b8c5a50a91 0x87433d457d81ee 0x166e04e84908aff 0xc8a2d0c0190451) (w 0x1e322cdc48f0b36 0xaf43b945af8b4a 0x10ec21e85448daf 0x49c00b80da8e93)) (q (w 0x66c0c747738252 0x26c3c0c25d0ef7 0x167426a4791800e 0x1dea3e6c5010f8f) (w 0x1dee1d6825d058a 0xf923e7c6a705dd 0xcd424c43e58666 0x1b2c1d043358922))) (q (q (w 0x1f460d1846c8d97 0xa2c2a047bf8f7e 0xe409047d3851e 0x4fa3eac0ff0252) (w 0x25c19147d784da 0x23410480a88fb3 0x160a3edc1270242 0x1f7620980018002)) (q (w 0x63a3efc3db0ed5 0xc1c24947e1807e 0x1f9600281128fc7 0xe7a3f3c0530255) (w 0x33411247e98b5e 0xf1420447eb83da 0xc6c16a83a68fdb 0xd623cfc3c50f3e))))) (q (q (q (q (w 0xa4417647ef852a 0x1a3c1ce429180b2 0x1fc6122813e8d1f 0x7043cc47f38482) (w 0x3dc34784d48feb 0x15f423d839c8fef 0x2e41a247f989aa 0xa3c14587768ff7)) (q (w 0x162613f85888ffb 0x4aa202c3010809 0x4341d647ff80c6 0x200e04980089003) (w 0x74a3fbc3bb0fed 0x49a402c27d033a 0xc1c1a94807815e 0x202e24d84ca9013))) (q (q (w 0x1fe61dd80f70ff1 0x7d2258c20b0961 0x5bc0e9480d84be 0x1b6411b827d033a) (w 0x204600d8358901f 0x137a3e6c49d0f99 0x3141a944b18962 0x49607981249027)) (q (w 0x12c43adc3370eb5 0xd3c04b8326902b 0x127426a481786ae 0x3cc183839c9033) (w 0x207606283569037 0x207e2548317091d 0x4fa255c4ab0921 0x9bc09f482183a2)))) (q (q (q (w 0x2096134813e9047 0xd3a06cc0d90fdd 0xb241d647ef8526 0x20a614a8356904f) (w 0xc92415c80d04b9 0x1ec4416c3ad0136 0x20be14283c50586 0x1e42418c0990449)) (q (w 0xa341a34791813a 0x3bc36a80f09067 0xa0c15388168dab 0x20d616683ac902f) (w 0x88a07ac0f50ef9 0x234055483783d6 0xa1a046c0ef01e2 0x20a21e6c3d1079a))) (q (q (w 0x40c09343d181aa 0x20ee02981289073 0x8a411381ff03ed 0x20fe0698157107b) (w 0x2106115835b0995 0x210e1bd8371050d 0xa1a422c0430319 0x9f21c2c38d070a)) (q (w 0xb6432b4847848e 0x20b41d34657866e 0x212612384cc905b 0x740b4821f02b1) (w 0x1182425c357086e 0xb0c1e7846904b6 0x213e238841a909b 0xa0c103c2ad040d)))))) (q (q (q (q (q (w 0x16a42c9847e90a3 0x20b4333840888ff 0x215610584b290a7 0x101a42bc2450999) (w 0xc3c3d148598d2a 0x1d7a42dc5ad0f47 0x8e4266485d8d52 0x1d9c102882290bf)) (q (w 0x1182430c4a30996 0x7ac3d04863881a 0x219e0b8844690cb 0x12b614184ad0e65) (w 0x131a3fdc3630ff5 0xf341d64869855a 0x21ae0b7808c879b 0x12c614384690961))) (q (q (w 0xf822cbc59707f9 0xb5c391486d8506 0xc7c068835290df 0x21c618f835281a3) (w 0xba439c3610801 0xcc4193487580ee 0x5660b3815890ef 0x1f4626f82db0fa1)) (q (w 0xd1243cc41308a9 0x197440e487b861e 0x207618783428cbb 0x94a43ec0cd024d) (w 0xf14416468b8d16 0x12c243fc72906ee 0x75411144b18d2a 0x12be25784ca9103)))) (q (q (q (w 0x220e26f8657098d 0x102c20483870d29 0x15bc2988218910b 0x221e1e384088adf) (w 0x215226cc6ad09b1 0x12ca42ac4cb067a 0x222e26488898672 0x7da446c20b0991)) (q (w 0x223e1118227019a 0x2062210c4150841 0x22462ba86ad09c2 0x4ac0b780771009) (w 0x3dc1ce489381de 0x225e0d2806c912b 0xe7a0c4c18904b9 0xbec1ff4899857a))) (q (q (w 0x22760c5825c9137 0x227e1ed83d7050d 0x562450c10d075d 0x123a0acc019036a) (w 0xc8a0dac3390662 0xc3c36648a38662 0xcc43ec46cd903a 0x207615e84548fb3)) (q (w 0x1f3e14687cf0f45 0x1b2e18786cb0f45 0xe461c882830729 0x7441cac24304f9) (w 0x229613688248f47 0x79e0f384a70921 0x229e130825f027d 0x13e09081a1009d))))) (q (q (q (q (w 0xd5a354c6a90755 0x35400448a990ee 0x22b604a80089157 0x1264247820303e1) (w 0x22c606786c8915f 0xd4c459c2a90531 0xc6c24c48b586b2 0x123c1018498916f)) (q (w 0x7c424c48b98636 0x20aa45cc31b1172 0x35409548bb830e 0x22fe2068454917b) (w 0x49a384c70904a1 0xfbc31948c1819e 0x231614982869187 0x4ec0b481f70449))) (q (q (w 0x120a463c83d02b6 0x5dc39848c983ba 0x120a398c1ab0436 0x77410a48cb8b22) (w 0xd4c00d88b2842b 0xb7c23048b386b2 0x20f2466c2c3075a 0x4b2463c8c70032)) (q (w 0xeb2467c107012e 0x221e9c10307a6 0x234e06988d1819a 0x1ee419283330759) (w 0xc00380da91ab 0x4b6469812c91af 0x6ac12781411101 0x22b20a0c52309fe)))) (q (q (q (w 0x6ae113822301a6 0x18ba440c3330649 0xc6435448d3828e 0x4e413946a9850e) (w 0x34c381815a91b3 0x93a381c2250446 0x2246dc27503ae 0x237e05f88dd8182)) (q (w 0x11e02380490de5 0x7c2024c40f0901 0xb5c100846104ae 0x118216bc46909be) (w 0x95e26f83a304ae 0x116426e82590759 0x166c264867b04ae 0xb5c14388430562))) (q (q (w 0x128c248848f013a 0x99c09f41b5836a 0x132c3b3867b03fe 0x1244247809d036a) (w 0xa3417641b58946 0x99e28f81b084af 0x17e216bc1470d41 0x131413e43a391a6)) (q (w 0x1206158844702e2 0x1376326878f0bd5 0x1fc228fc71b0be9 0x132433d81ff04c2) (w 0x1244247809d0902 0x98433d448188e2 0x1d9c26581ff027e 0x1204248848f013a)))))))) (q (q (q (q (q (q (q (w 0x18ec14682ee83ff 0x1a8638c84e48903 0x4aa38cc10d04b9 0x1fc6060871b80d6) (w 0x572469c1070d65 0x4fa0aec1bf08ea 0xcd433a48e184c2 0x6409548e38922)) (q (w 0x239e035800891cb 0x26411448e980d2 0x165e2cb84be91d7 0xc8a3fbc30f0fed) (w 0x1c9416648ed8666 0x68c26f42cd875e 0x5b40b481be8347 0xed41db85f091df))) (q (q (w 0x23ce35d860491e3 0x44a47ac0d91165 0x4c42ef48f78636 0xdac2e348f98b96) (w 0xdac2e748fb8bde 0x11d445a48fd8c56 0x1b0606b86c091ff 0x23d418d87d70225)) (q (w 0xc41e812b024e 0x1b0411a8233000a 0x1b0406b88e501ae 0x239604d88fe8d83) (w 0x57238fc71f02b9 0x10c47788ff84f6 0x4a406780d50012 0x1b0413b85f30256)))) (q (q (q (w 0x2394093490184ea 0x24040358687019e 0x9d436082770be6 0x13d42c184128be7) (w 0xba615e82e88d0f 0x642360c0fd1181 0x64609488ef0086 0x1822472c31f1169)) (q (w 0x23bc0ae45f38be6 0x230608288c082bb 0x17cc0dd825b0251 0x35406b88fe9203) (w 0x23a4480812b11de 0x2247fc5f31182 0x23d2480c06100c6 0x434004801b1152))) (q (q (w 0x90409f49038212 0x178c1de862c920b 0x13842cb48f191e2 0x9e42fe459789c6) (w 0x96411489078bea 0x35409581270032 0xf9a484c5f311fe 0x2436203890b8e76)) (q (w 0x42409380d7120d 0x23fc48488c10012 0x156c43d45f38be6 0x20c16e80508ab7) (w 0x242603188ff80fa 0xfc466846f08c1 0x1be407448cd8082 0x1be6060802901de))))) (q (q (q (q (w 0x1df212dc25b037d 0x1aba487c2bf0572 0x7412d86af84be 0x241c03581290256) (w 0x24460b780e884b7 0x244e00481090251 0x245608281bb04b9 0x245448bc8ad024d)) (q (w 0x241c0348009020a 0x414094490784b6 0x241c12d8912922b 0x1f8a12dc907122a) (w 0x42400447e38936 0x1c38882cc920f 0xa0414183e69227 0x1b8647886e0922b))) (q (q (w 0x9f2478c9150eb1 0xbc43d74919848a 0x19603281be8f5f 0xbf448dc2ff050d) (w 0x1ece15887b2923b 0x1ed248fc4c90996 0x247c25983390506 0xc0c14083048967)) (q (w 0xc16244841a8607 0x22623dac2450991 0x1122490c78d0b4a 0x112626281750562) (w 0x6ba262c18108a1 0x110414349238d12 0x249e11c8222924b 0x1fa613b80f70fd1)))) (q (q (q (w 0x24a630683650b95 0x24ae1b083650ba1 0x24ac2ed83630c69 0x184c1b585cc9257) (w 0x24b611a827c8b9b 0x23ac43e492f8396 0x2740fb48eb819a 0x1092245c2030916)) (q (w 0xa141804425851a 0x173430e49318506 0xabc01745cd9256 0xa6614c83549257) (w 0x1732292c6bb0a49 0x1b82499c35b099a 0x208249ac3b10756 0xf2433e4821839e))) (q (q (w 0x24e6393840a926f 0x230a49dc91d03a5 0xd2c3ec4315862a 0x206627388188fb3) (w 0x1ffa461c3f110f5 0xfcc2aa493d8182 0x205e15588168aab 0x216a41fc005107d)) (q (w 0x5c47a485b87e6 0x1be609d86f891eb 0x1d02489c1071225 0x139c3b647418006) (w 0x16361f9858c8edb 0x2332365c3f30d95 0xe0443f48cd807a 0x50613b814090ff)))))) (q (q (q (q (q (w 0x22ea3fdc3ed0ff5 0x1437c48bb800e 0x1b5e1f986d68df3 0x1f3a1f8c3f10d99) (w 0x16c17646cd87ea 0xfb61f6828d05f6 0x1f3e19a84b50921 0x17f2408c0171021)) (q (w 0x1c7c0df427584ea 0x1c7e120888c837f 0x1f9249fc3b10755 0xbec2e247e58006) (w 0x250e17d85b29283 0x56a4a2c2010449 0x9f24a3c1f7000a 0xa3432049498472))) (q (q (w 0x253600b82269297 0x247a4a7c0fd10f9 0x26c24c415582aa 0x25264a4827492a3) (w 0x4fa4a9c155044d 0x34c00480690e5e 0x1cf44758235107a 0x1cbe13a824b04fa)) (q (w 0x20f609585a711cd 0x20f410e882311c5 0x9f439e88eb046a 0x1d0c4a482750e5e) (w 0x334418887c843b 0x1a407f8128819b 0x87c0de812a8e5f 0x6f613a821d04fa)))) (q (q (q (w 0x101210ec0670255 0x87e14182850666 0x17d2202c0c3024d 0x1ca0dec277037a) (w 0x1242011c02300b2 0x59c44748318862 0x239e100870291c7 0x2213bc2770be9)) (q (w 0x4a24a4c1ab02a6 0x255e03489558216 0x186e30d849d0c3d 0x9d24acc5f30449) (w 0x6f613b81bd0a7a 0x106213ac0cb0449 0x165a13bc7cf02a2 0x1c9a4adc36b077a))) (q (q (w 0x59c41b495d87b6 0x1274324495f90ca 0xeec31549618c9a 0x28c02349638bde) (w 0x28608c81170142 0x1ee2051c31b091d 0x213c23041198592 0x20dc00e82248f73)) (q (w 0xaa4391484f83d6 0x230a391c35306b2 0x644a6496586ca 0xab415584cc929b) (w 0xeec347881892cf 0x24fa271c30f09c6 0x155c4b2468f860e 0x1f3627387cc927f))))) (q (q (q (q (w 0x16741ce87e309a9 0x1f8e33685010ada 0x222c42f496987e6 0x132444484cc9117) (w 0x1b52444c2450886 0x25ae13e840702de 0x24124b6c1dd042d 0x223dac4c90f6a)) (q (w 0x8d409f490581a6 0x25c625184c892df 0x16c221fc589087d 0x8522c4c1330262) (w 0xfcc1744215837a 0x6b434482ea85d3 0x17fc0a3863e8d13 0x1c9439183aa8bff))) (q (q (w 0xaac32a47238636 0x6f42994973854e 0x25d619c86748a67 0x86a4bbc017024d) (w 0x7f409b497983b6 0x110c42b416182c2 0x215e18788c883fb 0x1e61578079005d)) (q (w 0x2112464c1470c71 0x2116230884d08e6 0xe7a426c3390725 0xda43ab468b8d16) (w 0x1d5e07e86b286d3 0xc724bdc0670251 0xc84249497d81fe 0x26060de850092ff)))) (q (q (q (w 0x24724c1c38b0995 0x102c4c2c40707ae 0x1c24c3c7df0efe 0xcd41914047808e) (w 0xbec3e040718932 0xe7a19ac5e1077a 0x132a226c4d7089a 0x1dba4c4c4a70482)) (q (w 0x2474205498b8b9a 0x263e03580da931b 0x8040f880950f79 0x3a400a86fc9323) (w 0x56102820901da 0x225237ec2db0efd 0x6f438a4993876e 0x10241c1891c8e2b))) (q (q (w 0x7742994995880e 0x26660a18744932f 0x266e0bc817f028a 0x1a823d5c1bd0f55) (w 0x109a350c1bd0302 0x6f4384499d882a 0x267e394840a8e13 0x102420583db0e51)) (q (w 0x268e13588229343 0x1ed24d2c1c1035d 0x9ac0f849a78886 0x26ae18a85009353) (w 0x16aa4d6c31509c9 0x1bf440a49af862a 0x1bf61e38409080e 0x10da4d8c2471305))))))) (q (q (q (q (q (q (w 0x93a20ec471083a 0x7943d049b38302 0x247c10184b2936b 0x26de20784848407) (w 0x1adc4b882b110cd 0x12ae0f284aa90cf 0x26e610082050445 0x223a38bc2bd0e2d)) (q (w 0x1ca44c249bb829a 0x101a4dec7df1342 0x26fe20482fd0e52 0x22144df82ff0d29) (w 0x270e17f86809383 0x80409d80150441 0x271611a89a2802b 0x271e32983b50c55))) (q (q (w 0x78613f852703c1 0x133213fc28d0a75 0x170a222c287088a 0x149e44d83fd06c2) (w 0x226e2f7894310e5 0xef4329894110e5 0x1702293c5271136 0x128c2cd487385f6)) (q (w 0x272643986649137 0x272e2e283b50b71 0x248e0a3892304ad 0x273638a86e510ad) (w 0x223a4e7c1d50a65 0x14ac10d49d182a2 0x10960a384248a57 0x132a4e9c6570241)))) (q (q (q (w 0x3fc3c249d58416 0x77418784848f0b 0x3e407d84f093af 0x1116256844493b3) (w 0x4fa256c4a70991 0x269413e41998332 0x16dc19a861e934b 0x181c1f685b4866b)) (q (w 0x16de135813e87db 0x250a4edc4431345 0x277633289410f1e 0x190a4efc4e90c99) (w 0x89a4f0c6090302 0x74a4f1c1670186 0x224f2c13b027a 0x25c444749e78592))) (q (q (w 0x18ea4f4c1510886 0xdac2d849eb851a 0xff41ff82fb0b86 0x171c09a85b293db) (w 0xdac32945898b12 0xef42f5436b8bba 0xd8c30f49ef8c9a 0x73c09f49f18bba)) (q (w 0x27d60e8891893e7 0x59c0b888371115 0xff24fbc2350276 0x24624fcc3f70cb6) (w 0xed42ee49fb93ee 0x272e4e581350b9e 0xfdc2e688730b46 0x175c09885ea8b47))))) (q (q (q (q (w 0x27fe4dc888e93fb 0x18ac31688910c51 0x187430d84d49123 0xed4313461b8c3e) (w 0x280e04983ae9403 0x89c1ac80211169 0x10d621a83588043 0x19d4142833d0089)) (q (w 0xb2e16584608ceb 0x1252502c23312dd 0x122c2644a078672 0x894113802102d6) (w 0xff4500864c82d7 0x4ec13b87a49403 0x19343b6864884ef 0x183c0c086469413))) (q (q (w 0x274609d89d09417 0x1baa504ca090c95 0x276c4b846eb8a02 0x10bc40f8396941b) (w 0x207e1a983590552 0x128c35b87d9091d 0xd6415483968d6f 0x9ac0fb42a986a6)) (q (w 0x7c1a6876483ef 0x13242448437003f 0x7f42218227124e 0x1f342f6434d82a2) (w 0x12cc44745ed8bde 0x283e471827c8ecb 0x26d41394a11900a 0x26d613e874b03a2)))) (q (q (q (w 0x251e3d08947111d 0x122509c1e5027d 0x2856324864312c2 0x285e41b8151114d) (w 0x20dc12f84310f9d 0x9dc453443183d6 0xcd241bc1eb08e2 0x149e28085730a4e)) (q (w 0x229e26e83610c31 0x262e1fb86e11315 0xc4a681130259 0x84113831b02b6) (w 0x1802010c7eb01ae 0x250a096c1bd07da 0x23ea1f6c941077a 0x27744f6836b077a))) (q (q (w 0xdae28085730b12 0x17044e481350bad 0xfdc11380d70b9a 0x6944028151069a) (w 0x23ee0de8608869b 0xd8c30c434d869a 0x19e411349418bae 0x19e61ad85cd01ae)) (q (w 0x1f5409488cd07bd 0x2a414081ab01fe 0x217c2528305071e 0x9b413487eb0992) (w 0x1992054c22701ae 0xf3447d88730b46 0x6ac07f81290082 0xa6c0548391056a)))))) (q (q (q (q (q (w 0x1e940b7834d0606 0x89c06b893301a6 0x9f40b883f702ce 0xd3423b81a5100a) (w 0x162426e40a9834a 0x8215ac0a90537 0x175a0b5c0d702d6 0xad42c4833506c6)) (q (w 0x6941a680a902d6 0x2364010416b91f6 0xdaa010c70303ca 0x10042bc854d025a) (w 0x21cc0b580210b9a 0x16240d2834d07ee 0xd8c2f040a98152 0x1c340c6412d8b8e))) (q (q (w 0x6941348a1082d7 0x239c3b2418d8152 0xad432d84dc856b 0xc0e446888a856b) (w 0x132c105842d111d 0x162418184dd06b6 0xc16054818d11f6 0xfdc18286790535)) (q (w 0x23ec15a818d11f6 0x694054818d0b12 0x253400440a987ee 0x49c09580ff031b) (w 0xa6e4be87eb120a 0x1c0a15ac9fd1315 0x7944dc820b1062 0x69413e81cf04e6)))) (q (q (q (w 0x2552182c0a90536 0x55c0d5433580c2 0x34c3ff434d8012 0xe3c4be8008871f) (w 0x15e60548391929e 0x82c381842d0991 0x73c13982011372 0x17b42f845a384fa)) (q (w 0x17342eb876f0262 0x180a2f6c3f70dc2 0x183430085df09c6 0x17b40de860f0c16) (w 0x18419a812901e6 0x9cc4a280d70012 0x3341c7827d039e 0x2a418285790b46))) (q (q (w 0x35c09540a9834a 0x27f43b743059202 0x4ac01e818c89c7 0x15e64a780c3024e) (w 0x15e413e80150d21 0x24f435f45798186 0x2a605480c30af2 0x2a42bcc26d1409)) (q (w 0x18240de84dc8b47 0xfdc2e685a30b12 0x17b60548239046e 0xd641548433140d) (w 0x19e608587228553 0x16241fb85cd09b9 0x1afe24684368d23 0x28e18d86750145))))) (q (q (q (q (w 0x36233ac03d00d9 0xf433a800511ee 0x17b406b81270256 0x23aa06cc5a3034a) (w 0x44a381c00502b6 0x49c095870d807a 0x1f5618d88108ecb 0x4ac01e81130012)) (q (w 0x6f434880d7024e 0x168c06c87030c12 0x8d411c8237034a 0x41c43e40d98152) (w 0x1a4619a80090b47 0x4c42cb485f871e 0x6f42e5860d0bbe 0x26c249849b056a))) (q (q (w 0x8ac00481ed10fa 0xe4442f86e1071e 0x8dc1fb85cd01b2 0xc215ac0a90472) (w 0xc603e8081055e 0x4a401d8a05039e 0x8d411b82b500c2 0x1f606c838f0152)) (q (w 0xc7c06882a911d5 0x1f406b830503da 0x2a411c823707ee 0x27cc018407d81b2) (w 0x2403081290076 0xe3c03e87030103 0x8dc11981a501b2 0x256a03ec0a9046a)))) (q (q (q (w 0x182c30685df093a 0x3660de85cb0c1e 0xaa609386750255 0x36426e42b581ae) (w 0xad42e687d70b12 0x8ac1fb81a5107e 0x8d411c82370466 0x4aa1c8c07d0152)) (q (w 0x165e06b8703118e 0x8d40d283910bda 0x3621c8c07d0152 0x138a06cc1bd11f2) (w 0x36443e81070dc2 0x8ac11982350fae 0x8e411b83f70b9a 0xe3c040807d0152))) (q (q (w 0x8dc11982350722 0xd6c50440818152 0xc14093809b06a6 0x1f5c06c808101ae) (w 0x8e411a807d0722 0x2a41158233046e 0x1e6008807880fb 0x942040c0d712b1)) (q (w 0x6f412940a9837a 0x93e0de824e84a3 0x19c2129c1bd0af9 0xfd412b4391837a) (w 0xfd61f5899284af 0x25aa2bec13b1111 0xfbc1b445ed8486 0xfbe0de84f686d3))))))))) (q (q (q (q (q (q (q (q (w 0x1a2a10fc331043d 0x81400a44f7837a 0x81613c82d6802b 0x95216bc23d13d1) (w 0xfac2ad4255837a 0x14ae13c852a87d7 0x1fe22adc2391115 0x4e40c8460b837a)) (q (w 0x28609780a08323 0xda2338c1bd12d9 0xfcc44c436989d6 0x1a2e0de89b287e7) (w 0x21423dfc4a90f7d 0x4ec16b47f98556 0x2116234884485af 0xbaa428c2791245))) (q (q (w 0x10446a488985f6 0x49c481812a9117 0x258426a488d9182 0x285431d48998c96) (w 0xa1441a48d58c96 0xc9616683250666 0x96411248359116 0x15d4356889891b3)) (q (w 0x17341fe88e78c9a 0x1cb2481c3f70dc2 0x175c325861912c2 0x186c43d8650920b) (w 0x22442ab86ad1132 0x137450085730aea 0x49c05780c30b9a 0x280226ec3f70dc2)))) (q (q (q (w 0x155e1fb86e111ce 0xd6c07780110011 0x240c061812b0aae 0x1f426e8109020a) (w 0x4a443e883481df 0x4437d44dd821a 0x49c09581090012 0x3bc2c480c30d6a)) (q (w 0x3be03e826309ba 0xc0e181875d04f9 0x2342077c1a501de 0xe3c094812700c2) (w 0x4fa26ec38f0d76 0x3ba2abc25f13ee 0x1942077c07d09ba 0x224423183eb09ae))) (q (q (w 0x1ab429387b90c36 0x23442ba818b0082 0x2bc06185cd07fa 0x1b840948127002e) (w 0x34c46c43eb87ee 0x1f407783eb0d76 0xfae37c880481df 0x21f400b888b0011)) (q (w 0x149e0868129024e 0x49c08483eb0011 0xfae2c480c30d6a 0x6941f5830301dd) (w 0x137403e852704c6 0x15dc13b40ef80fa 0x20dc00488650212 0x9de3f5884f03d6))))) (q (q (q (q (w 0x3bc50b895f04f9 0x2812077c07d034a 0x1f4077830384c2 0x204400d88a881df) (w 0x35c446807c87d7 0xc0c112457781de 0x3bc06b857703d6 0x3be132807d80fa)) (q (w 0x27222bbc9e511c5 0x744328c609037a 0x9ac09f827d01de 0x224a37dc07d04de) (w 0x9f41ad85cd0186 0x88404781f68ebb 0x162435180c3024e 0x9c40e8816702de))) (q (q (w 0x1d7437d813f04fa 0x1f41fb826b04de 0xfea0fbc1a501de 0x9c42c4422190e6) (w 0x1f44e281f68d47 0x1bee119813e83ef 0x20d6079883b0721 0x9bc4478167027d)) (q (w 0x7dc11c827d04d6 0x190a077c07d01de 0x69423b41f78d42 0x173411b875c9077) (w 0x213e0e8892c8ebb 0x9f440289e30b11 0x8dc351487b84e2 0x213c09f487b90f6)))) (q (q (q (w 0x21ec328488d84de 0xfdc03e875d04ca 0x1f4135888d034a 0x9f450688668ca3) (w 0x1f407786510472 0x231c11a80cc81df 0x194606b812b0b2e 0x194441f888d0ce9)) (q (w 0x49c095826b04ca 0x3340c6475d81ae 0x35c093812b007a 0xc6c1388112831b) (w 0x4ac01e80091022 0x1c0a43dc0d7024e 0x99443d831f103e 0x8dc11a80d70eba))) (q (q (w 0x3bc0c68239031a 0x1f60d283f700fa 0x173a077c0071115 0x153412b475d8fee) (w 0x207e03e86328fef 0xe4a1a6c0cd0699 0xc04445c40b0f86 0x149c13188f1111b)) (q (w 0x207c0d2880f0e9e 0x22363a7888c8a4f 0x16742e5893f0c05 0x22463e68819037a) (w 0x18b44b281bd0b59 0x16b644885dd0c1e 0x149c13e85771009 0x26042ca4577834a)))))) (q (q (q (q (q (w 0x207c4078609120a 0x15dc1158527034a 0x24a43ae85c68a4f 0x6f43b8457786ca) (w 0x18ac4b1860d061e 0x15941dd86ce8ebb 0x6f42ca85df0c06 0x12fe24e876d097e)) (q (w 0x12fe25f849d0aed 0x16ba2b2c3bb0f99 0x12fc3ae4577837a 0x17840de8564897f) (w 0x18743008611114a 0x137429345658c3e 0x4ac03b827c89bb 0x1de06182370db2))) (q (q (w 0x6940ad89b9128d 0x149c26e884f071e 0x9cc4be834c82b7 0x180c1dd85de8c03) (w 0x187c4f087aa8c3f 0x1eaa2d6c64b0b5a 0x16b62d6860f1416 0x183418785771129)) (q (w 0x16b22bbc62b12c6 0x3cc324856508e2 0x222c057807b0252 0x9a410088f1044a) (w 0x1374427815b0c02 0x9f40ce852700ee 0x149c1c78691103e 0x3cc25f864c82b7)))) (q (q (q (w 0xc4030800910fa 0xe3c09f826d0342 0x8ac119856504f6 0x1dc26e884f02b6) (w 0x217c324881f0a4e 0x15dc32940778a4e 0x2534095415b8bde 0x1041d440d381a6)) (q (w 0xcc4004810b0252 0x22321c7c4070726 0x1dfc20543a98eb2 0x13760ce8556897f) (w 0x149e09d81710ab5 0x26e22abc8a504e5 0x1e8410584c9085a 0x67426e85570402))) (q (q (w 0x69411c827d0a4e 0xa34311407780ee 0x95a2abc3471186 0x994507455b85e2) (w 0x9bc09f807704d6 0x208a2b2c07704d6 0x9ac2b28577846a 0x10c44af407780ee)) (q (w 0x7de0fb86088863 0x10c40b387a503aa 0x15960d2807704f6 0x82c4dc88310f41) (w 0x9ec0ce813f03ca 0x15962b281a500ee 0x15341a387af04ad 0xa342d485ab0d3a))))) (q (q (q (q (w 0x18642e0863b00b6 0x89c0578609037a 0x1f442781670c66 0x11c40d2827b0862) (w 0x26d22d6c0770aca 0x11c42d688050536 0x69413d84310aca 0xc0c304429b80ee)) (q (w 0x942218c29b04fa 0x1a3432189e1106a 0x6f42d584fb0f1a 0xa6c13e83030862) (w 0x135e1e084d68acb 0x22c375816303bd 0x9440c983650942 0x7dc09f85d70e5a))) (q (q (w 0x192c326861913c2 0x1e342ca868d0aca 0x83421881bd0a02 0x8d4115873d08f2) (w 0xa6c13e8303046e 0x1c742c7408b80ee 0xafc3f441638816 0x14541e084ed0626)) (q (w 0x13cc2a280b3016e 0x127c1a38343026e 0x1a7421e843b0942 0x16a42f586eb0cc2) (w 0x64c1368365051a 0x4fc2eb863b037a 0x192c32686190c12 0x8dc181808b08e2)))) (q (q (q (w 0x1cf413e822b046a 0x22e03b84790536 0x1e940ea826503ed 0x22c11a827d02ce) (w 0x2ce045826b1046 0x2de2f380f70c45 0xd6c0d4855b0815 0x2dc1468347084e)) (q (w 0x16142a681410ec6 0x16ac27285330d3a 0x166c20681bd0b52 0xa0c3ac83c709b6) (w 0x2da09bc609111a 0x14cc34e87631066 0x21120a0c1bd0b52 0x10243878301091a))) (q (q (w 0x5041e389e7075a 0x17b4063835b0712 0x7b40578633026e 0x18243d2822703aa) (w 0x9f413881c102ce 0x1f409c8235109e 0x1dc059847104ca 0x22c13588230116)) (q (w 0x18541b285d280ef 0x176440c85dc8117 0x2cc1b2861a8167 0x6f406c86048167) (w 0x9f4130896e818f 0x1dc2fa86af0e7a 0x71c0e586fa81b3 0x18cc2c488a6826f))))))) (q (q (q (q (q (q (w 0x5060e6864b11f6 0x5613980c30029 0x30e0e681c70282 0x8dc2e680c71411) (w 0x30e061827d0456 0x31e0e381cb104a 0x1cf413e826d12dd 0x17d406c80c3018e)) (q (w 0x168c1c740c380ee 0x182c1d886270eb2 0x19342f586091032 0x167434685a50c92) (w 0x34c47d85010f1a 0x30c03b85f5026e 0x23a44aa40c781b2 0x56c2d180d30012))) (q (q (w 0x4dc063864f0c3a 0x209403b80d90bea 0x1dc2fa81c70396 0x102c49580f0818f) (w 0x71c0e68014826f 0x3642fa81cb114a 0x2ca00ac0c700ee 0xd6c20383b10b3e)) (q (w 0x30c32588fb1412 0x9f411b822b01b2 0xc0c13b4015802a 0x30e12f87ce8167) (w 0x31e0f580b30e86 0x1e0a06cc01511f6 0x17ac313887300ce 0x18cc332878f0a7e)))) (q (q (q (w 0x36403b85f50c9a 0x1cf409f41418b9a 0x17040e6884f04da 0x175c319813513fa) (w 0x50603b85f50282 0x4a4085821f0645 0x7944748009092a 0x9cc06680d30416)) (q (w 0x106413e81cd038e 0x1dc06385f508e6 0x135a00ac141002a 0x127c0c9874908ca) (w 0x1cb409f84c10942 0x541158233046a 0x14042ce85950bd6 0x190c31d864d01b2))) (q (q (w 0xd9403b85f508e6 0x5630c864b0bae 0x9f40e581c71049 0x17d400a8579018f) (w 0x14f413e401580ee 0x17d423a8015046e 0x205c143401580ee 0x102c20383d70792)) (q (w 0x63400a40cd8e76 0x43410f832681a7 0x49c46089011166 0x5406b86330256) (w 0x2cc2fa807d01b3 0x54c03485248167 0x17cc0f482271292 0x362040c0d70102))))) (q (q (q (q (w 0x49c182810106d6 0x5406b80811182 0x7ac06140818166 0x2cc23984190102) (w 0x9840a6813e8103 0x32c11381e30166 0x54040823704ea 0x11941e084d28103)) (q (w 0x76406687490bd6 0x182432d84bd06ce 0x258432185d711aa 0x64c31d86490c9a) (w 0x16542c8835b027e 0x23ec280878d1412 0x8cc1158081002a 0x192c0698235046e))) (q (q (w 0x3dc22687aa8167 0x193405186270776 0x1694280859d0c86 0x17aa051c1bd0f1a) (w 0x4fc05180c384da 0x34c11982350c12 0x2cc0408419002a 0x80423987a08147)) (q (w 0x27fc0ce816704e6 0x2ce04080a304fa 0x5405984730041 0x165a010c0a30102) (w 0x28c040801508e6 0x102a059c021046a 0x32e1ba88f112e6 0xc6c3d887270cbd)))) (q (q (q (w 0x1f8c0ea8252819b 0x33431383bb01ee 0x18cc27284ff0196 0x842f986090bd6) (w 0x11cc2fa807d002a 0x193404080a30166 0x20609d89ba8043 0x5401085790319)) (q (w 0x28e11a89d08043 0xd62059c31b074d 0x21dc41440d3885e 0xc14086867511ea) (w 0x35c46081270256 0x10d206cc0150042 0xad418288eb0136 0x8441f80d7024e))) (q (q (w 0x204206cc0d9002a 0x50601e800511ee 0xd6421989750929 0xc7c47580d103da) (w 0x4ac01e81410012 0x20dc0c680d7024e 0x11d4010801501b2 0x1afc11441418042)) (q (w 0x20a40ab82950892 0x3fc09580091022 0x35c0c6894f024e 0x55e3f7828682a7) (w 0x8400a815301b1 0x5601084750282 0x150a010c35b1011 0x8d404040d987ca)))))) (q (q (q (q (q (w 0x50613280148103 0x5042fa865100ed 0x56e381887a82a7 0x6a62fa818d00ed) (w 0x54c0d4823502b5 0x50400a85f500ee 0x18641b0863282a7 0x72c13e415b8c96)) (q (w 0x20604089a28353 0x766137892f027d 0x11cc20c80810956 0x2060a0801502a6) (w 0x20405189a30029 0x23aa051c01504ca 0x35c43d831f086a 0x9942fa80770146))) (q (q (w 0x20423a80150102 0x206084851880ef 0x1262051c3170925 0x26da0a0c1ed0642) (w 0x2743d34153861e 0x7a604c895083bf 0x197a0f5c09b1169 0x141f541f7866e)) (q (w 0xa0423487c48453 0x28e25480a28467 0xddc1b787d90a85 0x94e252879c846f) (w 0xc0213ac2c5074d 0x9d402242778ff2 0x1c9c16d881484eb 0x1b94242429b86ee)))) (q (q (q (w 0xb1606a87fe856b 0x12c4393831b0f61 0x31410e430386de 0xa1418c8044860b) (w 0xc6606788708627 0x1421b5c10b104d 0x1fe03f8083033e 0x4aa0cfc8c50ca9)) (q (w 0xd3a1c7c75301b6 0x1b8c37443c1854e 0x30409543eb84fa 0x19c436187148863) (w 0x10d6273864c8867 0x10f632383f30c59 0x6e00d801706ad 0x13da224c4e70c95))) (q (q (w 0xaf4232c31501ee 0x6f44e787e2890b 0x22fc4574495862a 0x12ae3c683070b16) (w 0x12f6140828307bd 0x92c0de84ab0ee9 0x51c13344ab862a 0x24843184267862a)) (q (w 0x25414c44c1862a 0x1f2c265867b000a 0xa66199833d0926 0x190a24ac0f70929) (w 0xa9c1a783070dae 0x1cec205891b0602 0x17ac1eb81bd0892 0x134e22483b1092a))))) (q (q (q (q (w 0x9342eb80af0f25 0xc1c255881306a6 0xfcc319864b0bfa 0x1e342d282bd0dae) (w 0xc5418c81bd0892 0xc5422480770c86 0x12ae31383b109a6 0x242a269c2ff0815)) (q (w 0x2454238865f0666 0xd9c33044d78956 0x1ddc2eb849f0462 0xe741cd80f9018a) (w 0x17041a78291060e 0x247414e8677054e 0xbc431d85fd050e 0x19b42a7878d0b4a))) (q (q (w 0x7c21b3c315037a 0x11c41b3439b863e 0x135c1eb83db0816 0x112403b84ab0762) (w 0x8821b3c64b062a 0x18cc004865b12fa 0x49c00b80c5062a 0x3cc336857b0252)) (q (w 0x169432f8307073a 0xc540de84490f1a 0xf8c1d8865f063e 0x12ac1b38471097a) (w 0x249426342218c4e 0x26821b3c3d707b6 0x1212255c79d10d2 0x92c32185eb13c2)))) (q (q (q (w 0x139e04a857e89af 0x131a27bc19b02d5 0xf9619e83e50852 0xa4c4b384871095) (w 0x55c1b382938882 0x11d41f283e7050e 0x245414c890c87cb 0x140618a89808533)) (q (w 0x12ac28ac49b0f8e 0x1cec20583e50532 0xf96110824b0762 0xf8c13481fd0fad) (w 0x12ac28a87328957 0x8841d883e5097a 0x55c149840a87cb 0xf5c1ed889f06ce))) (q (q (w 0x131c215848e82af 0x245415689a08527 0x24621b3c79d098e 0x55a1edc2450e6a) (w 0x11c426b415788ea 0xec423a85f502ae 0xf9427486330442 0xa66125829882af)) (q (w 0x102c4b382450fad 0xd9c2538299113e 0xf94274863302ae 0xa4c1a741578442) (w 0x189a110c333067a 0x1f220abc64d02ae 0xd9e32f82998666 0x1f021f2c4350ca5)))))))) (q (q (q (q (q (q (q (w 0x12542f5442b862a 0xddc4ae86270892 0x246221ac1570762 0xc1c40844ab8396) (w 0x131e18a839d0012 0xfea28ac3150b5e 0x18c2bd85b905f6 0x3f428a80090cda)) (q (w 0x31409380f301fe 0xec41cb83150d06 0x12f41f1835b037a 0x10d431984e9066e) (w 0x27d42c7451582ae 0x15ec1fd88731042 0xec413483150cda 0x13a417082d9037a))) (q (q (w 0xf7c25e83e306b6 0x14541bf8633066e 0x49a0abc157086a 0x1a0c06288b31036) (w 0xf7e3c685a5062a 0x9a421ac9f50fad 0x6a612181a8897b 0x22ba0abc1570c99)) (q (w 0x145618c835301ae 0x149634082a70cb9 0xc5431088fd0edd 0xfcc07b85ea8a7b) (w 0x6f43c685a50ab7 0xa044364565862a 0x15b444a85ea8af3 0x15fe18a81bd0cda)))) (q (q (q (w 0x159636f85650c61 0x14561a7842f0a29 0x159443985890f81 0x159618a81bd0dbe) (w 0x159431085890a79 0x241ab80c50e82 0x9ac0f88491085e 0xccc1f082d905c2)) (q (w 0x6f41d883d10a2a 0xc6436f80770496 0x26a42484357862a 0x92c18c83570832) (w 0x1a5418a86df00ee 0x6042c6435782ae 0x10342fa86430c4e 0x7c418384910e8e))) (q (q (w 0x1d9415380d7069e 0x9ac12583190816 0x1d1c1cd848e87a3 0x15e21cdc4750832) (w 0x55c1d8835707a2 0xd5c138815686af 0x8c42b7435789b6 0x17f42eb8147112a)) (q (w 0x6f4325863b0bd6 0xd3c1838627062a 0x102c3b282a7015e 0x11c423985250bea) (w 0x1a541ec83b10632 0xf46125815706ae 0xc1c31386df0afd 0xf442bc84710cbe))))) (q (q (q (q (w 0x55c13883570762 0xd5c068887a86af 0x55c43081570496 0xd5e1ba869481a3) (w 0xf460ab80d10c66 0x49c18f80d303d1 0xf7c12580c50eca 0xc541fb86df037a)) (q (w 0xcdc1d88579072e 0x9c41e883f701a2 0x254a068c62702ae 0x11d411c84190d6e) (w 0x17d4251826b0736 0x55c12583b109ae 0x55c138862701a2 0x914433827c81a7))) (q (q (w 0x24621cbc26f027e 0xe5a1cdc13f1042 0x3440ab847104d6 0x3cc26340d181a6) (w 0x1af4093812b0b4a 0x243412d82370f1a 0x34e18a8543063e 0x18220abc3330f75)) (q (w 0xc542b3423781a2 0xd3c21780d8872f 0x175c3c985fc81b3 0x124c0ea864b062a) (w 0x10bc1ac80af09b6 0x24341bc825b0a86 0xe5a1e8c3e3106e 0x24341e883070fb2)))) (q (q (q (w 0xf8c41b825b0762 0xccc1b780d8872f 0xf9206cc3e3072e 0x36606c83978892) (w 0x11dc18a801501a5 0xe5c06c841902ae 0xf8c11b89150762 0x127c0f040d38c4e)) (q (w 0x86421d81fb0112 0x51c375851f0cc2 0x175c31d85fd0462 0x1394298835b0c96) (w 0x96c2398479062a 0x17d416780d10c9a 0xe5c00a83e708e6 0x243418a83e306f2))) (q (q (w 0x11c40ab80d10c12 0x5648a83e301a6 0x24341bb822104a5 0xf8c00a8377122a) (w 0x2263398780802b 0xc5417782bd0c85 0x344131860881a7 0x61c0044015802a)) (q (w 0x36619981f681a3 0x55e31d81470bf9 0x1cca0c3c9df0c65 0xc542d441e1867a) (w 0xc5433189f883ef 0x8864d5857283f7 0x5600a8265046d 0x219a11bc3150ee1)))))) (q (q (q (q (q (w 0xc541a1416d82da 0xd0e18a840084a7 0xe7a1e8c31507f9 0xc541ce439f862a) (w 0xf7e18a83fe873b 0xd1a1f0c31507f5 0xc541a44347862a 0xd1618a83448693)) (q (w 0xbaa1d0c3150741 0xc5417642eb862a 0xbbe18a82ee85db 0x1db21f1c3150edd) (w 0xc5433743e5862a 0xff618a879487f7 0x1e321ffc3150cc1 0xc543364401862a))) (q (q (w 0x95618a8254885f 0xa42224c3150c15 0xc542404291862a 0x127e18a86648903) (w 0x11fa263c3151129 0xc54344447f862a 0x145618a87cc89cb 0x113228fc3150a65)) (q (w 0xc54350444d862a 0x81618a82048a4b 0x1eaa299c31510a1 0xc544f6453d862a) (w 0x159618a89f88a87 0x1f22b3c315132d 0xc54504407d862a 0x155e18a85568adf)))) (q (q (q (w 0x1e3a2bcc3151111 0xc54271457f862a 0x1de18a807689c7 0xbd402a80590ef9) (w 0xa3415e855505de 0x1662d2839e80ab 0xd1a18ac0f707dd 0x1e1c1a245558abe)) (q (w 0xeec232458d89c2 0x51c352834688cb 0xe722c7c4e10172 0x5c11445978b4a) (w 0x166e1e388168453 0x167e15e818109c9 0x49c095803d0699 0x8841f045a98472))) (q (q (w 0x6ba110c4eb06c2 0x147c29e85231336 0x47407544eb935a 0x42444e411d880e) (w 0x16b616d87b88b57 0x1cda12ac18104a9 0x15c417545a18b42 0x16be209881c8ae3)) (q (w 0x18222ecc30f046d 0x65412845f383ba 0x16360ee858c832b 0x49636681250d95) (w 0x1062300c91d0811 0x134c42c460b8852 0x3ae05580ea8c2b 0xe72019c03309d9))))) (q (q (q (q (w 0xc3c1a4461b861e 0x12561dd84948c3b 0x100230fc55f0691 0x15344d746479196) (w 0x19461da83d08c9f 0x2aa03ac07513a5 0xaac075465d867e 0x90425640eb8506)) (q (w 0xaae38989ae8483 0x12b629185310e61 0x1a52330c09d03e9 0xa1a331c9951386) (w 0x19963b583130eb2 0xc8a336c23107fd 0xc8e19983a50136 0x6c21d2c3b50855))) (q (q (w 0xef4215466f93c2 0x155421743bd89d2 0xb740904555851a 0x19d603588bc8243) (w 0xd1a340c77d04a5 0xe7c30c85690d3a 0x16641cb862706ee 0x1a261ad83b10d2a)) (q (w 0xf1c2ac80590c4d 0xe1c30c8397068e 0xb9c172868906ea 0x2bc07983b106b6) (w 0x4ac09484090816 0x109a02cc05305e2 0x17d420a82e58292 0x11c423985130c76)))) (q (q (q (w 0xc2448786430d62 0xbbc1ce83f305a2 0x15642a685870b4a 0xb461a383f10aba) (w 0x13b420981831039 0x60c00042e78a26 0xb4c22784530826 0xc2418882e70d62)) (q (w 0x1c4c34e83451186 0x15ac2b486430bea 0x18ec1cf847108ea 0xb44147828d05c6) (w 0x18641cb83c70c4e 0x16414e8375070e 0x1ac2168c35b0762 0x230c184831105ce))) (q (q (w 0x17d4389869d068a 0x11d42b585690c86 0xb8c31d839f08e2 0xa7e147829f051a) (w 0x13c415185810841 0xc4415e82bf121e 0x109c02188628547 0xa8c00581490012)) (q (w 0x11cc1ce863b0bea 0x190c2c385a508e2 0xfc415e855d0ab2 0x186414f8689068e) (w 0x189c16782df06ee 0x16644378287072e 0x2bc07982d10d2a 0xec43a9812b0252))))))) (q (q (q (q (q (q (w 0x26841cb404386b6 0xe5a0a4c40907ba 0xb4e1e38599070e 0xb9e1bb8357072d) (w 0x11dc20c81e91079 0x7b40894421824e 0x108423982650b42 0x107c14683f10c92)) (q (w 0x108609385a70c4e 0x108431d85770699 0x2e42d385fd04d6 0xd6c1d882d1015e) (w 0x10c173861905a6 0xe242eb87c30292 0xbc420584090d2a 0x3dc132860885a3))) (q (q (w 0x189c0a485eb05a2 0xbc4204840b05a6 0x137446b806c85a3 0x4fc48c81b91042) (w 0x5c1cb825f04c2 0x10341724421824e 0x18ec2fa84610546 0xe74238847302ee)) (q (w 0x161c2d2864304a2 0x15742ac82bd09fe 0xfc41a386890ac2 0x108430480f7053e) (w 0xd6c1d88127015e 0xb9c30c86270bd6 0xb3c48a886f0086 0xb4c3e183e705be)))) (q (q (q (w 0xe5c1c584090292 0xa8e178840b05a2 0x163c0e0891902c5 0x17d4154828d0bfa) (w 0x11c4239863b0e6e 0x1024173861906b6 0xaa6205838b0bae 0x15ac23a854d0901)) (q (w 0x135c15e83f30bea 0x5241d882a90c86 0xb9c30c82d30c4e 0x1f9404c84090816) (w 0xb4c0a486090226 0xf4079840b0812 0x2e414f82ee8553 0x16a42b585fd0a9a))) (q (q (w 0x190c23b82bd07e6 0x243c2cb429f80b2 0x2e41a386890ab2 0xfc4324869f0bfa) (w 0xa7c238863b051a 0x18c00c85c105f2 0xaa435d800b00d6 0x16415180f30246)) (q (w 0x1864313835b0762 0xb3c48a804305ce 0xb4c3e183e705c2 0xe2c2eb84090292) (w 0xbc420582d1072e 0xdd418140198c66 0x16615e81248087 0x16aa092c2ab08a9))))) (q (q (q (q (w 0x161c13f4149901a 0x16c411885c2853f 0x8e426e827c8547 0xd1c27e86708553) (w 0x21401c80508557 0x1e4416640838106 0x1772087c007021e 0x18dc2f8813111a6)) (q (w 0xeb438083ae85a3 0xb7e36e862e85a7 0xd12172c3630b61 0x7dc34e83e30d1e) (w 0xc0e146861c85cf 0x189216ac2d50b59 0xc2024c6290092 0x250431940318096))) (q (q (w 0x78e0f188e08097 0x78e0f1826513f5 0x126241830f0091 0xc21cec8730c65) (w 0x73413e40318006 0x59c0b6888e87e3 0x113e05c83468843 0x994154448386c6)) (q (w 0x73c50989fe8553 0x249c11c827d03a2 0x9f40b3880489af 0xe5c42789a289bb) (w 0x9043d9892689fb 0x249a0f2c1e51312 0xd841e841e383c6 0xce414d88528ad3)))) (q (q (q (w 0x222b5c407110e 0x234c2bbc93d066a 0x165e251848e8b1f 0x19a22d0c2850f7d) (w 0x13a432845a984f2 0xc609c80308b5b 0x211226bc2a909ad 0xa0c06c42c38586)) (q (w 0x167e0de859e81b3 0x15fa075c2af01d5 0x1c0a4457f89d2 0x10dc00f879a8293) (w 0x110c0a8823d044e 0x5463f98396803f 0x3ba11ec27904cd 0xddc02140ef8222))) (q (q (w 0x446201829a8087 0x22133c4b70add 0x1c8c1ac8107052a 0x1da13cc31b0cf2) (w 0xf1c1cb42958dbe 0x1da14dc29500ee 0x43433e4443872e 0x137428b82228c3b)) (q (w 0x1a6c11a892f09be 0xc04498813f05b6 0x101c135875909fa 0x110c03b888704de) (w 0x17d2111c29b052a 0xe5c02d826b03b2 0x76603b84fd0b82 0x110a14dc571073d)))))) (q (q (q (q (q (w 0x9c41cb444384ca 0x37c1a344dd80ee 0x144434e811700e6 0x15442a583b10a0e) (w 0x95c3ac8365025e 0x186444685d7051a 0x18ec325818d0db2 0x5bc2cf864308e2)) (q (w 0x24bc13e85f50382 0x642e081d9046a 0x3dc14a83f709fa 0x88c31384dd0bd6) (w 0x208c22180770c12 0x1de03b839704d6 0x4ec03b82390841 0x37c16b807681bf))) (q (q (w 0x8e413e826b027e 0x16c2e040df80ee 0x1c7c216891e822f 0x37c34989b90416) (w 0x8e408a82a90e96 0x9a42f5418d80ee 0x9f43a58167027e 0x7660c680770472)) (q (w 0x78c06fc26f01bd 0x78c06f81868447 0x88a06fc07703b2 0xd1a111c07703b2) (w 0x16c12b828d0d4e 0x170400c86190c76 0xd6c1bb8489003e 0x24bc1ed84c90bea)))) (q (q (q (w 0x89c057892702e2 0x223c26b827d07ee 0x37c0c685eb04d2 0x1dc11c81d903c6) (w 0x7663a5813e81bf 0x6342f5826901be 0x1d0206fc0770472 0xd3449d872905c2)) (q (w 0x1c7c15886d30c02 0x4fc10587cb0702 0x1dc11c827d033a 0x82c48f8155100a) (w 0x9f40ce813f1372 0x15520aac0770472 0x186431d818d837a 0x2bc244801f0c12))) (q (q (w 0xddc49382270992 0x59c293817106b6 0xaa413e815507b6 0x88c06f80770472) (w 0x125413685e4803f 0x4e425988650c0a 0x17d403e8637027a 0x8e406f801f0446)) (q (w 0x284c101415580ee 0x88c03b82390f42 0x12cc3f5800882cf 0x5540b3813b029e) (w 0x55611180770472 0x89420c845d1405 0x240f681df0282 0x88c09d814f0966))))) (q (q (q (q (w 0x59a0a0c0770472 0x55431081410e96 0x17d403e80770472 0x8e40d580df003e) (w 0x8e40d5414180ee 0xd340a0414f80ee 0x1a4a0a0c0770472 0x79409f826d04c2)) (q (w 0x53411180770472 0x5360a08475029e 0x88c0a6820b0965 0x1dc23a8239123e) (w 0x247a0a0c141029e 0x89411388b50916 0xc03b823901ae 0x24cc0c640d78282))) (q (q (w 0x5c4302862f0c26 0x17d440280af00fa 0x9f428c8405024e 0x37c03b823901fe) (w 0x35e06b8141003e 0x181431084950bc9 0xef4096414d8c6e 0x1e2a096c49f13e2)) (q (w 0x9ca0a7c003036e 0x53c26b89b901ae 0x8e4154827d033a 0x1de0a0822300ee) (w 0x37c2fa807d0c65 0x7e03b8475003e 0x1de24f83ed07c5 0x191c2c880490c79)))) (q (q (q (w 0x1f627384928093 0xd8c4f883b50b9d 0x35e1a0834307be 0x12d206fc4a50525) (w 0x7bc4bf41418672 0x5561468252829f 0x59e1d68881075d 0x2122016c02d0119)) (q (w 0x2e42e9408d870a 0x6360aa83450bf6 0x13320d5c3070689 0xcdc0f041b78e52) (w 0x304008812a837b 0x129c3d481fe83bf 0xd4c40183aa83c3 0x2cc18d87970592))) (q (q (w 0x796252828683c7 0x26120f6c5330c75 0x7fe3ef89390e4e 0x90c3bf802d0d29) (w 0xf641ea83dd0276 0x80e15e82ea805b 0x20e0e8802b0105 0x3c2111c4a30ecd)) (q (w 0x60429e40f1855e 0x89e3468714844b 0x18ea111c223027d 0x1924313864302a6) (w 0x1c8400a41538c32 0x8e600288e4846b 0x94e0bf805d0479 0x7a2149c0bb12f1)))))))))) (q (q (q (q (w 0xdcc1a94295882e 0xd8424f42a9862e 0xb5e44f84088563 0x14f219bc9c30b31) (w 0x88219cc51f1336 0x4d424f4343876a 0x25dc3c1434d85f6 0x12420043738206)) (q (w 0xe162af83448093 0x1ed21dec30f0b19 0x8cc0d1841913b6 0xe0425183d91136) (w 0x136c24941a38e52 0x3cc34243d58de2 0xfb61bb840a87bb 0x12941a9807d0995))) (q (q (w 0xf0432f407d862e 0xf0602d85be862f 0x1c9406a80cf0d2d 0xc2202c31b04f2) (w 0x37c1a7403180c2 0x23ea06fc843050e 0xe9212dc01f04b6 0xe2c2f6434f89d2)) (q (w 0x8ac19c8218874b 0x13ac0e0842184fa 0x1082216c9ad0a62 0xd1a210c9ad0a62) (w 0x10fa221c28d06c2 0x5960b282a50976 0x113a152c2310431 0x193c174443f86ca)))) (q (q (w 0x544b9859885d3 0x9dc2cd8300889f 0xe64323427785b2 0x12740ee85150ace) (w 0x25f4360800885b3 0x235c3c24399858a 0xecc17983e08917 0x8540d3824e8767)) (q (w 0x22dc32441a783ba 0x3ae06080ea894f 0x12ce2eb80b90bf9 0x4a446b801700d9) (w 0x25ac01f024e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,195164521971718),(7,130868802688602808906743815),(10,133605495619799),(12,8657829969),(13,118761685377159),(15,183),(16,118207567044691),(17,82209907429036953385967623),(21,954875282531164297),(22,1139534415615303833),(24,792728652374745227),(25,1751915099662180358),(33,9335110970919221928151),(34,1053963273782313164),(35,370240508544743051130977787889309098033158),(36,40213893525859268897552254628077748274),(37,123159664853081),(39,66498447057536491931697290),(42,826976288808747869547623153681),(44,45338961468627338333454423),(50,6494042137350181625991),(56,8966135553199758000274),(58,65591937160266257146192015),(59,623968933220035436399846473760),(60,114910240563337),(62,9187573042178493685946),(63,62871669594184056575180936),(64,12550791307),(65,64080743203938902759145617),(68,73450877460084016599351430),(69,8486466127797655748697),(70,136904768585881),(80,703177749083817277195007696902),(81,1139544310817661106),(82,5679292589441038684265956960772106),(84,172627285393434),(89,1094495670428688586),(91,8486484144393913065499),(97,1417244),(99,12349464733),(101,9298253511568553222300),(102,73450914547254989904601288),(104,842269349062525062),(105,1504330924509675534),(107,7140032168157253376597763792961568),(108,126458670014677),(111,75264598429080214484648136),(117,63173790476715710720655495),(119,8929210537654111821963),(120,7969934802677914607764),(122,225331384349017657608021172230),(135,1053962721878720659),(136,9335142496116479287505),(139,9664061455),(140,1058466323049701515),(141,954862087452139666),(142,68010047157495888950247560),(144,8117508757464802345108),(146,4722848421910810181674),(150,5111697105610750441275393653063712),(155,557138306461838821665126088838),(160,1135043461982658740),(164,1090000314990772363),(166,623995230308496479277219315808),(167,1099011914439549075),(168,138550881648769),(169,111834567592453645356679218),(170,1540287703315832914),(171,126456051392551),(172,100067437764751),(173,136354475982937),(174,55919534564749182701256838),(176,1819518574713471015),(177,68009751991583457846370444),(178,472926894779105337),(179,8929210537655118545042),(181,102266259734699),(182,9335174031210347634857),(195,16913268865),(196,1058448728716075162),(198,103371643899063401802555474),(200,8633913997743332073614),(202,1414190210337841178),(204,98967926169768),(207,73450766923757856256327884),(209,76473745663672421797535958),(211,777520040665255826518918438959),(212,11745435801),(213,1540347076943732758),(218,9335174031210683580598),(219,1121523865665241272),(222,1121522765885251784),(223,6715407572583371309198),(236,12349505704),(239,10268778631),(240,1121529913650462901),(241,8966176086696251818199),(242,1121531013698781384),(243,1121529913046163637),(244,133605830647955),(245,8486470633048497086598),(246,69516444721628212988600334),(251,28186771518),(253,74959009202819501327368224),(254,136904701575337),(255,123709487816849),(257,1504261105521393678),(258,4722830383871055749134),(259,76171514204260216671445193),(266,11437499272096421175334),(270,11745280145),(271,123709354041488),(272,4464548965584940433470),(273,9335174031209408135340),(274,576519580135317530),(275,1878064270491967514),(276,1089990971020664967),(281,1139544861915750605),(282,1094496219915960474),(283,4722780864068645797914),(284,1094501167717859475),(285,12765709902292852490266),(286,4722830383870988599310),(288,136905507012789),(295,172627285393450),(296,172627285327898),(297,4722830386070548766731),(298,4722848400468722704410),(299,1504258906229702670),(301,63),(307,9298248950785797242936),(314,1053963273782313099),(315,75264561508573768171790480),(316,1094501717742641302),(319,13208332681419566800943),(328,1504258905759424519),(329,93694961032858202682998803),(330,1094503917570711699),(332,1013431426690474184),(333,3394610781114079592462),(335,15680196387296646717487),(337,9150269686871960772624),(338,93696215411453014768295958),(340,1094492921246458006),(341,284752808613717738307371589654),(344,38690090776630969282052128),(346,1418697111117643826),(353,76473229078273864857125019),(354,14429593735),(357,71335294344911141041684618),(358,1053962723422060682),(360,76170591763440750052737057),(361,76170591763467142023053466),(362,1090000316467355818),(363,123709018407069),(364,316950433453550337362684764215),(367,8634112177563386011744),(370,5608458770086332391440),(371,4442229027421021012352150330933270),(372,4722848418062922203198),(373,183623811153934),(374,183623811121166),(375,183623408467982),(385,12618090917005437362198),(386,118209245290641),(393,1094503367077224661),(394,32342123247851515010064398),(395,1035946675981140177),(396,133605160050835),(398,10335953035),(401,121510397894811),(402,73148646149317537614151818),(407,124523639479311455545344020),(410,14698029195),(411,1013431426891325585),(412,4722632225487384272922),(417,37783396411922196894187582),(418,1540279456911474710),(419,1540279456911376406),(420,1540278906820018198),(422,4722803380416172728337),(423,4612122917624391122976),(427,1139534415615697111),(435,8486515705333084250312),(436,1585333595798052896),(437,129207382007947),(441,14698127495),(450,1932092624492707862),(455,963870386017124486),(456,11142315338119512449038),(458,11812544665),(459,16913465473),(460,14429692049),(461,136901278662801),(462,15033565265),(463,1558296054712582170),(464,1558295504352788506),(465,8486511180284925698087),(466,136904298537113),(468,9150598491436737560720),(473,12987084341976249335885),(478,2616715592586410537187815752917014),(480,1053921484755820559),(486,986399382491603098),(487,1139539913039519898),(488,12987084341976316444704),(489,139102919409821),(490,74962366929137810527404178),(493,16711876777),(494,14429659163),(495,12987084341976316379168),(496,12987084341976316444752),(497,4722803382616941117472),(498,4612231017210124419128),(501,76171477058551796005568664),(502,136904298914000),(503,3947868970543292301326),(504,12349464721),(505,1558304301117038618),(506,12765583798204147130397),(509,4722645736836559159318),(510,38690090731581227435180057),(511,4722911482202137542712),(512,27918336062),(514,1094501717742641357),(526,1089998668676251814),(528,435793581742343532655805677590),(530,13208337187767973240879),(533,4722803382616404246560),(534,316931390584224901643884478478),(535,28723642430),(536,10268819591),(537,4243016880121228509206),(538,136901278539921),(542,104581381609640741120475162),(543,12618117929805699014681),(545,12618117938603604238358),(546,76473745605120677899600041),(548,7708172398800220013494626989596701),(550,7708172342585058639872490431930394),(551,1094498419341975761),(559,8670992152169519997106),(562,4612095886679368613917),(575,4722888963654916128830),(576,1504328725218017294),(577,12618009843414642122777),(578,3948017612971300962333),(581,7896026205001734037643),(586,8965694149300729634845),(591,4722803380417380991008),(595,1017933926738837618),(597,16711540905),(598,8782746394501797724944706228764694),(599,1139547609419415733),(600,76473708765686172778922184),(601,100065759387671),(602,963865988104913040),(606,16711393425),(607,123709018439833),(608,579423642954255266904088756250),(610,13355929156955920621615),(611,12765561280206010277917),(617,123709555286161),(620,1878069771875745884),(621,16645005533),(625,47153715351683030309339198),(626,24181246789665060838260750),(627,102266997989527),(630,213856219643910),(631,13651153631026661179442),(632,222652312666118),(633,213308745809960),(634,224853617901608),(635,12483674283),(636,3449143),(637,3481903),(639,3547451),(640,27717009467),(641,3416349),(646,3514649),(647,3514653),(648,3547421),(649,3187043),(650,563016481593065534),(652,11745312907),(655,70372704010266),(657,3547439),(658,576519580135342127),(661,16624574905800796888285198),(664,3547447),(665,31133049948863736691679246),(669,13208332681418425950255),(670,70372703944730),(671,4612122917624927993888),(672,3099395317538511470598),(673,871584746666182607667114770464),(674,3099395317540793450536),(675,3383631),(678,3481935),(679,3514703),(681,16308936848),(682,4722830402015614976022),(683,103371644061172647422779414),(685,12765849519378926362683),(687,3514711),(690,106394622395765445926551584),(691,576523978181894170),(692,106390195037559124419862560),(693,9335156016261747146971),(694,3514715),(695,9298276038904014946360),(699,120406792093841),(700,1504255606821888014),(701,3514721),(702,1135044011537260713),(703,4612122915973915475997),(706,3449191),(707,3481959),(708,702645114417979425),(709,3416427),(711,14698094737),(712,3416435),(713,3449203),(715,1139547611231699154),(716,123709890977992),(720,1139544312092827861),(721,14698340499),(722,3416411),(723,1228939),(724,11142297321521979711530),(725,129205167079563),(726,12987070831177367224352),(727,109420847483397314911625258),(731,16979951784),(742,1117015867252736089),(748,38689869393186286123597850),(758,123709555024025),(761,102262299353139),(767,9150620988537844391975),(773,15705383139),(778,139103322177681),(781,12765664863547799822362),(782,123709823869115),(783,1932092074401251350),(803,4722888963653842223154),(810,1094495120471548102),(811,14832836817),(812,128105185681580),(813,136354475475033),(814,995394484165582994),(816,1089987120515678387),(817,139103321661585),(818,8966171585845470650513),(819,119311240405195),(821,119857237205085),(822,38690090862199910749888537),(823,91282533294834617466273806),(824,11437499272096421175318),(825,1094477525801844870),(826,14429839495),(827,118211527385238),(829,837771247731761298),(830,123709823869082),(831,12416549017),(832,6936809416135599331503817682403334),(833,14429659278),(834,14429667481),(835,4206317070397085155368),(837,1414189110826254383),(838,3416379),(841,1135009373028253852),(842,139103322218696),(844,14698111110),(846,3449175),(849,1139494278272917537),(852,9335146996416699236506),(853,316941969902780279295553617942),(854,3416445),(856,213310893555784),(857,10336018579),(858,12550611091),(860,102816283836555),(861,12550627462),(864,14429692051),(866,2176963526167573512214),(867,1139547611231699122),(868,14698070163),(872,136904298659993),(874,995414277253963912),(875,4722848418613416312894),(877,8486484121853924925523),(879,16644833409),(880,1135030266030686301),(883,8486484158686758821927),(884,1135009373095297180),(886,118207634555014),(887,14429642890),(888,102266796662930),(889,1918659564040838266886),(890,32340684347767820887670790),(891,91277847263391892178780174),(892,828755250638954631),(894,9335169527060629250201),(895,1053944579265749130),(898,120960977617083),(899,139104060407925),(900,2176968032516785356826),(901,11476877451),(902,8043618171440365453455),(904,14161232019),(905,3481963),(906,1414193508872806426),(907,13355929156955450859567),(908,120409074057386),(909,11745280135),(911,16712007861),(912,1094495120404332698),(913,1094495120403939478),(914,120410617782426),(915,123709622509772),(916,136904298930380),(917,1728659),(918,113643749955257344492765209),(919,11745337483),(924,1507377),(925,15101264077),(926,1482928),(927,12148129936),(928,7674746338161263214731),(929,1859759),(930,17833685210871661313736710),(931,134156727500975),(933,1507501),(934,76171477058551796274004120),(935,1117016417008984216),(936,76473192157763020095291564),(937,1204366),(938,123709823811787),(939,10537345171),(940,15101296841),(941,139104060383445),(943,1139547611231781084),(944,128108205899977),(946,981886983818363026),(948,123709622509688),(949,123709823754385),(953,963870386151424146),(955,3357685765020355543046),(956,1121520016703504534),(957,579422437386234018282077536410),(959,123709622419609),(960,8633918497494601515146),(961,14698127502),(964,12349415569),(968,1053958323832209555),(972,1441849),(975,9187573047126564462797),(977,11342651537),(982,188431),(984,1058469622188753101),(986,136905574121644),(987,1121530461929537689),(990,12013715603),(999,9298276039463032750258),(1000,1139544861848600785),(1001,3210111812980367835146),(1002,1094495120403849351),(1003,12080971933),(1005,8117522241875204046988),(1006,4206317070394803175430),(1008,1053937981860438159),(1010,981886983818403975),(1011,1228815),(1014,123709756670157),(1016,11745304711),(1017,16711622828),(1018,466993),(1019,1914086472320417806),(1020,1135044011537080521),(1021,12618009843415447429145),(1022,3357699280767241740306),(1024,120960977551547),(1026,101166748074128),(1027,1261591),(1029,136903694680181),(1032,118211594018951),(1033,118761685926041),(1035,1089990971021205705),(1038,1630361895557619754),(1040,12081045649),(1041,16980017320),(1042,11544101021),(1045,8929066404872709161106),(1046,8929215044004330766538),(1047,8929282601297611768013),(1050,11142315338119512449051),(1052,14698127510),(1053,15705358383),(1056,136905572950073),(1057,136903762043084),(1059,16711549081),(1062,9150688561780017922200),(1066,9298280542512569057464),(1067,111829918476942290041921591),(1069,38689869442725882091987006),(1070,9335174031210750632136),(1072,139104933011672),(1077,534854176828936418478844510361),(1082,7379494858986439647366),(1084,109420847483397314911485994),(1087,9187568543526937108682),(1089,9335174031760506552529),(1090,139104932864208),(1091,139103322202320),(1093,9150598488137800417432),(1094,9150598488137263153296),(1099,648596970684858415),(1103,123709890822301),(1104,120410617757883),(1105,981904030141407378),(1106,1376413),(1109,118207634620554),(1110,98416425255046),(1111,8966135548799832473746),(1112,14698602643),(1113,1035946125889290383),(1115,1094498968963571890),(1116,73450582456316567458594962),(1117,8929066404873044705419),(1118,14429569159),(1120,14429937811),(1121,12618090910408166268950),(1124,8634112112688173015079),(1126,76170997623370205348618379),(1127,120410684416142),(1129,14698094739),(1130,111834936590392112474538034),(1131,963870386017198219),(1133,1414162722278776874),(1134,84122774159498),(1135,10268893322),(1136,12550832296),(1142,995415378779332754),(1143,833262149740863630),(1144,1135030815786868892),(1145,1008891537675518010),(1148,6862891440531216744481),(1151,53199082445646305766228104),(1155,102814740267142),(1156,53199082445646305497776263),(1159,3357699280217485934598),(1160,6789199049178161004692),(1161,15705268371),(1163,98416626581638),(1164,16711549097),(1166,123709286916241),(1172,9150422813659485626426),(1176,14295900304),(1178,9298167934925336166493),(1179,123709756252314),(1180,123709488234700),(1182,10268844167),(1184,117657945514073),(1189,1135033558256771143),(1195,14698274955),(1198,1013431426757615773),(1202,103367622207080622914215958),(1203,136903225057464),(1204,601692661014597148005957615642),(1208,1139547611231748280),(1213,11745312913),(1214,10537279627),(1217,1121530462734844057),(1219,123705595469969),(1220,136905506881717),(1222,123709555376273),(1223,64684246752438998931751055),(1224,12483739827),(1226,123709823328401),(1228,146093549247474162481982685190),(1229,2176963526717933445159),(1230,108211921663782136048042022),(1231,136904298856652),(1232,136904298856605),(1233,2072744),(1234,11142662116940020236302),(1235,1121530463137398953),(1237,27717009470),(1238,28992077886),(1239,28455206974),(1240,136905574064281),(1246,136904298438801),(1247,136904298954897),(1248,139104932864145),(1251,9298276025712023183453),(1253,76170370100764090078830625),(1254,35063091929836598069747738),(1258,136903694680245),(1259,111829881506892948957519927),(1260,1824007880823758854),(1263,16912490593),(1264,128655343083563),(1269,15435751495),(1271,138548934877277),(1274,16711491729),(1278,85772108308513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574470,get4 s2574470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a25dc26513c1 0xa6a26bc4bb06ee 0xaf402d84b501e6 0xa6e31385c1034a) (w 0x14b226ec26102a1 0x16c0f6429f853e 0x640f6c5fd0b82 0x1372274c01f0c32)) (q (w 0xc3419744dd8976 0x3840128545077e 0x141401180730dea 0x96097805b02f6) (w 0x80c25a810d0c4d 0x170402d81a50a8e 0x294116802480e7 0x12cc16780730a16))) (q (q (w 0x17f42eb80190b82 0x132424d864d050e 0x17ac0af817103a2 0xd6c1fb8183027e) (w 0xe2c0e0801f0c32 0x97c3218381070e 0x9f43a584bb09ae 0x12ec1cb84dd04c6)) (q (w 0x97c1ed88e0804b 0x7c2fe40e1872e 0x12ec01280e082f7 0x9632181810c12) (w 0x944f08265030d 0x139c3de867a804b 0x48414340e1803e 0x4864d08967113e)))) (q (q (q (w 0x263448e838b02c5 0x10241ec80828307 0x984070430d923a 0x80448c827d027e) (w 0x9944c840e1872e 0xefe00f80e1065f 0x6da197c01f065d 0x2640488121050a)) (q (w 0x80400f86f10d26 0xddc1c584b48123 0x9641cb81a507b6 0x4fc0e881710122) (w 0x9ec0ce832f072e 0x4fa048c201077e 0x165c090c419134e 0x1bc40f9809d0946))) (q (q (w 0x1b7c0c3826504de 0x2460488201003e 0x13e42d487f50429 0x93c29b853509f6) (w 0x8620dbc14703ba 0x13ec27c81b10f5a 0x7ce27085370a6a 0x4a2100c4990c91)) (q (w 0x266410b42158226 0x1384259828f0432 0x195413b428f803e 0x18641bb840b080e) (w 0x189c1768289051e 0xe5c15e86090032 0x190c4ef818702f6 0xcbe00c82ea851f))))) (q (q (q (q (w 0x142a1dfc4d10141 0xd6c1bb80a500e6 0x98c09f85eb03fa 0x61c1cb826104be) (w 0x277c00c85d70b82 0x1f72039c2bb0582 0x1cc30481dd03b6 0x18ec0a2820f0426)) (q (w 0x1ce160817b028e 0x7f41c385991001 0x1824130825f027e 0xaf43138073049e) (w 0x942298451056e 0x18ec3218187072e 0x162c346817b028e 0xa6c2cc877a80e7))) (q (q (w 0xddc1c3872901e6 0x4fc2f581fd077e 0x694130825f04c6 0x50c32183970122) (w 0x5ec0a3863b028a 0x642eb85c1030e 0x29632684d113be 0x774289803510f1)) (q (w 0x94412784f30e8a 0x119c052860911b6 0x190c012864d00e6 0x5ec0a381450286) (w 0xd62c5868d0a06 0xa3a039c745049d 0x29632182c10f32 0x294130815104f9)))) (q (q (q (w 0x7040e1801905d6 0x146c2948549035a 0x9427085c1006a 0x1e2409f403593be) (w 0x296130825f02a2 0x16640e1c2bd0c4d 0x1c7c2a78441065e 0x6b409f8521137e)) (q (w 0x13840e0819d03a2 0x190c4ef8397004a 0x70c32141db830e 0x13fc0d386088387) (w 0xbac27285510a62 0xccc24986490386 0x60c17883c3067a 0x5440d089bf02c6))) (q (q (w 0x76c13e89190456 0x51c31d8035014a 0xe5c048802509c2 0x80201ac18702f6) (w 0x69e183840d08fa 0xd140d381c308a9 0x190c0bd80910a56 0xd6c34e851b0b16)) (q (w 0x6c428e83770c32 0x10242cc802509c2 0x61c01a840b070e 0x7c25941db872e) (w 0xddc30c81db041f 0x76e0c383970816 0xc1c17583a70385 0xe0432b8667068a)))))) (q (q (q (q (q (w 0xbc40c3839706b6 0x1cec0f288548387 0x18620f2c4cb080e 0x259c0f283770386) (w 0xe5c27082190456 0x101a0e1c18702f6 0xddc3bc86770532 0x70c057820f0c32)) (q (w 0x13e434e854f03b6 0xd40d8851d0a42 0x61c1cb802509c2 0x13343b081e4806b) (w 0x61c01a82470716 0x1ce40d64035872e 0x13840e1c53709f6 0xb6c42e41db804a))) (q (q (w 0x77431386490d52 0x94412780f301ee 0x17f430485eb03b6 0x9400f824712ce) (w 0x79601a827104ca 0x3cc07b83ad0c4d 0xe0c201866707de 0x17ac1ca85ed0382)) (q (w 0x1b7c3218609027e 0x9bc138826503ca 0xc520f2c03504d6 0x221c1ca86270382) (w 0x190c304813f0bd6 0x182c4b8428f8dbe 0x77432482998d8e 0x17f430481db049e)))) (q (q (q (w 0x7c0f2828f048e 0x9c41328091004a 0x76e01a826b04de 0x19240ee81c3049d) (w 0x182409f82450532 0x9400f84e10bfa 0x9ac13782650122 0x55c0d84091806a)) (q (w 0x70e012801f09c2 0x3dc31383c70cf9 0x10720f2c6df01e6 0x189c4468751080a) (w 0x80c3ac84070512 0x70c05083b105da 0x76c2e085d70032 0x15340af86df07ee))) (q (q (w 0x5a40ba85390a1e 0x190c1f781c104fa 0x14dc27d81b1028a 0x9bc09f81e504a2) (w 0x182413885eb04d6 0x94270803504ca 0xc320b4c09102f6 0xf1c1d384070662)) (q (w 0xcbc15b82bd0c4e 0x94429b854d02d2 0x4fc2f583f703ca 0x24436f86430c12) (w 0x994138826f04d6 0x45a01ac025006a 0x101c3a886df0ed6 0xe5c01a875904de))))) (q (q (q (q (w 0x121431340918dbe 0x182404883b1078e 0x9c42f58643004a 0xe5c13283970dbe) (w 0xd40e88116804b 0x246012824504fa 0xe1c1c785990fc9 0x26fc4c184cb06ee)) (q (w 0x2014134820b04be 0x4a400f8151027e 0x14c0d280910b6e 0x60a048c025006a) (w 0xc40d081130786 0x26fc4de8261039e 0x1d2c123805b0b82 0xd402987530252))) (q (q (w 0xc60488139004a 0x2460c3826f0735 0x5a60c389191045 0x61c1358091022d) (w 0x9601a80250062 0xc636384a30241 0x192201ac1c10729 0xf6c40240318062)) (q (w 0x27d40e788248123 0x1d4c10a4121872e 0x2a407b862682eb 0x85c2f585290d1a) (w 0x21543fc822b113e 0x77427084070816 0x5820c1c64902f6 0x3ec07c817909e2)))) (q (q (q (w 0x2a41278857028a 0x14c427f85910436 0xef446185610ab2 0x74a07cc1dd09c2) (w 0x3dc2f5812107b6 0x2732090c27d0e96 0xd6c0d281211016 0x30a07cc17b01f2)) (q (w 0x1a3438a80c381ee 0x8ac0a882170a52 0x5ec27081dd01f2 0x69c1a440f9841e) (w 0x7542c3855f04fe 0x864362852d0a5e 0x11c431d8147051a 0x138411581510186))) (q (q (w 0x94313820f02f6 0xe1c20b84468187 0x4ec120898903c2 0x58623884e88243) (w 0x704090813f03a2 0x1924061874b04fa 0xfdc012834101f2 0x113c10340c38c4e)) (q (w 0x101c20580d906ce 0x58206cc37708e2 0x9840a8827d0382 0x30c3048025014a) (w 0xfdc01280d90c32 0x22142018222814b 0x48422b826f09be 0x30e00f81b50946))))))) (q (q (q (q (q (q (w 0x1ca4132816b05a9 0x221401280c3034a 0xf6c09f40f9814a 0x270439f80f90243) (w 0x29413781a5014a 0x24c4333887e814b 0xf1c44389c1080e 0x1fdc2ae40c38186)) (q (w 0xa342e0834700b6 0x10244df835b05e2 0x2c05040f9880e 0x71407980090a22) (w 0x12d408581070aa2 0xbc402d82570a66 0xe1c269899f0b82 0xf242cc83c50bd6))) (q (q (w 0x186410780f90762 0x30c0bd863b01b2 0x940d280a508e2 0x2961cb80a18bae) (w 0x29206cc3070709 0x11c401240f984d6 0x3e412481d882c3 0x10ca07cc0a1003e)) (q (w 0x5ec13e81e50456 0x864118864a82d7 0x5ec0a384e109f2 0x6bc02b85c08363) (w 0x9f40e081d10e8a 0x5ec0af84e10456 0x39202bc17902fe 0x108c21384b9001a)))) (q (q (q (w 0x13cc3a28513082a 0x14bc2c3850d0c96 0x147402b82190a5a 0x9422584e10362) (w 0x7740eb814702be 0x360bc817f02f6 0x125c10c840d053d 0x12a4198822b0c32)) (q (w 0xc3430a827d0146 0x3e409c84e103a2 0x58431d8147014a 0x1ce42d4405782f6) (w 0x14dc0f984fb0456 0x1704097800d04a2 0x7540ee864900ae 0x58431d81470d8a))) (q (q (w 0x99430481e502f6 0x28407c82710bd6 0xc6c3b2400d814a 0x269202bc8b30472) (w 0x1c2429b822b09f6 0x15c32481dd0e2a 0x2e430c812b00a6 0x18240f2800d015e)) (q (w 0x18ec0a384e104ca 0x9c42f5817b02c2 0x362eb80a1014a 0xde430c80350a65) (w 0x16c0bd802d080e 0xe5c33180190b82 0x268c31d83f7001a 0x660128471072e))))) (q (q (q (q (w 0x3400c82470da1 0x3409e8168801b 0x643f9827c8033 0xb600a875e8033) (w 0xd625786590999 0x11ac23487f31086 0x15e0068187004a 0xd63f98035030d)) (q (w 0x2d4058822d0de5 0x1b14384817902fe 0x182407b81dd036e 0x61c13882650bd6) (w 0x7c00685fd028e 0xdfc09f85d702be 0x340c3803504d6 0x15c016864904de))) (q (q (w 0x61c238863b0032 0x660068627004a 0x1112016c2c3079d 0x217420d40359086) (w 0xd41408469005a 0x9bc13587f3027e 0x94238800d030e 0xe740f640198032)) (q (w 0x341378186805b 0x704410802c806b 0x7c30c827d04d6 0xd43f981870032) (w 0x1b7c0128471001a 0x11cc2fa400d801a 0x268a012c00d0033 0xb600685f50396)))) (q (q (q (w 0x246201ac1d50e8d 0x9f202bc9a3005a 0xd2c3b240a1805a 0x101c3ac888d116e) (w 0x7c33d874709b6 0x9423a841904ca 0x1cac138800d0bea 0x9bc05085a1061a)) (q (w 0x268c1ca802504e2 0xea2050c02d00ae 0xc3426d84e70472 0x16842478499115e) (w 0x994138826f003e 0x342fa84750832 0xe54050827d004a 0x28601680571346))) (q (q (w 0x2e430c88b30321 0x175c23a816b015e 0x994138827d0bd6 0x15c4d18395004a) (w 0x1924016800d0bea 0x103c15a40a38142 0x11d40f2863b0e2a 0x342fa85eb0c86)) (q (w 0x77402b802504e2 0x28c18380a10c92 0x115202bc6df004b 0x15a050c1850582) (w 0xb4135802502d2 0x96132860902f6 0x1922016c7cf0c91 0x941cb40578922)))))) (q (q (q (q (q (w 0x4da052c8470147 0x4fc1c582090fe2 0x72c0e381cd030e 0x342fa8247014a) (w 0x28a052c0a3004a 0x17d2058c20b0996 0x21fa05ac00d0372 0x1f942cc85530eaa)) (q (w 0xe1c05a8129071e 0x97c05883770702 0x61c09f815104d2 0x7c0e581c7039a) (w 0x28c012800d0bea 0x7c0df40b1814a 0x28c00685f51232 0x60c1ad82aa816b))) (q (q (w 0x18ec4898649051a 0x11d423987430932 0x2bc04b80cf0c32 0x28c11580e102f6) (w 0x1a400482610c12 0x9f40a880b500d6 0x9400685f5030e 0x60c1ad805881cb)) (q (w 0x126431d86430c92 0x2e423a84730e86 0x26c31387790c32 0x240728127020e) (w 0x182405a806b00d2 0x38413e815104c2 0x17d40c385d702f6 0x2940518025001a)))) (q (q (q (w 0x27540cc40598162 0x342fa827d0396 0x1640cd81510146 0x66c0a840a5804a) (w 0x235c0ba40b184fa 0x7c134825f0256 0x28c05281870716 0x11d422340b5804a)) (q (w 0x61c09f83870482 0x342fa81cb038e 0x38605280a3004a 0x8ac2618035042d) (w 0xd1c2b0853104fa 0x5ec146838b041e 0x38423a863b030e 0x138400685f50c32))) (q (q (w 0x2941ad80a3004a 0xd41bb8186806b 0xd605280a3004a 0x2c602c80250161) (w 0x2d441789570dfd 0x72c09f81b3006a 0xddc39481c700b2 0x2c405180a5030e)) (q (w 0x97c012800d0bea 0x2c40e581c7027e 0x1554006c00d0bea 0xd611c8648804b) (w 0x10ba02cc1cd108d 0x1ff417540a3801a 0x2c618d8648814b 0x192205ac4930c91))))) (q (q (q (q (w 0x19cc32440e1892e 0x3e6244864881cb 0x192209bc48d0c91 0x11e40fa4151890e) (w 0x5a623c832682c3 0x19220b5c00d07a1 0xc8432441838946 0x66618f8648830f)) (q (w 0xf820d8c00d07bd 0x3426a41b3801a 0x6de2528648836b 0x19220dfc1ef0c91) (w 0x341f141c38e42 0x74e00683fa838b 0x1aaa0ecc00d07f9 0x168432441db801a))) (q (q (w 0x7963cf864883c3 0xffa0f6c00d1355 0x344d641ef801a 0x7d600681f683e7) (w 0x26ba0fbc00d0801 0x3436b4207801a 0x8560068448841f 0x1fe210bc4791059)) (q (w 0x11e440b422388f2 0x91623c882e8473 0x12c2127c00d10b5 0x34280428f88f2) (w 0xa6e45c86488533 0x192214fc00d093d 0x11e441541e783ce 0xad623c88ba8557)))) (q (q (q (w 0x192215dc00d08fd 0x34215430d8d8e 0xc6e006872c862b 0x192218fc4790af9) (w 0x3428f4321915e 0x344b48648864f 0xcce3918648865f 0x113219ec4790df9)) (q (w 0x342924397801a 0x1c603886488737 0x14f2102c00d0409 0x342a143a9801a) (w 0xefe0068564877b 0x99a1e7c00d0acd 0x11e42b7426788f2 0x336066864887a3))) (q (q (w 0x2352065c0cb0c91 0x3427143df88f2 0x3be23c80ee87c3 0x442114c4790451) (w 0x7a4324411188f2 0x5600a864883d3 0x192211ec00d0479 0x2cc32443138626)) (q (w 0x67e0cf86488167 0x192211bc00d046d 0x3424a43198632 0x22432443e38c92) (w 0x5b60b686488113 0xc921f7c00d0bb1 0x165c324432588f2 0xfee4c4864887ef)))))))) (q (q (q (q (q (q (q (w 0x19221fec6650c91 0x3409242418482 0x52623c8148824b 0xb9a1ffc00d0ad1) (w 0x3406b42e7801a 0x4b6006812c81af 0x15aa16ac47905a9 0x9e4324440188f2)) (q (w 0x340a6864884f3 0x1de0068076829b 0x59a207c00d0c8d 0x11e40a9416788f2) (w 0x7ee00681fa82a7 0x19220f1c1e30c91 0x3412a4235846a 0x105e006866c84ab))) (q (q (w 0x94a0a7c14f0c91 0x342104253801a 0x89600682248837 0x192219cc00d0671) (w 0xf543244295852a 0x107600684c087ab 0x12206fc0df0c91 0x1922024c479001a)) (q (w 0xaa4324407d80fa 0x1086006842c8553 0xd32211c4790cc1 0x1014324434d801a) (w 0x68e0d18648880b 0xac2213c7d50c91 0x3417442b1801a 0x10ae227864885d3)))) (q (q (q (w 0x192213bc47904ed 0x3416c442d90c2 0x3600683b285b3 0x53219bc3371329) (w 0x1a343028115042a 0x96c0fb86ad0b4a 0x5362f286370c42 0x2210fc21f02d1)) (q (w 0x4a403483b39182 0x19d448340698cea 0x942034c069020a 0x94607b83bb072e) (w 0xfba1cbc49b0369 0x4c42bf442f81ee 0x354114812a8867 0xe9c19882168883))) (q (q (w 0x111603585f4842f 0xb743ed44498012 0x1d4027444d850e 0xa141b7833b11ae) (w 0x10240948127089a 0x13e08183c90eb2 0x1d6461869d03e9 0x212142c5730365)) (q (w 0x10c2073c27d01ce 0x1b54157802f00f2 0xe941c582470816 0x1e604c80b4805f) (w 0x24da157c1d50169 0x3dc315433b8206 0x4bc2e743a58bde 0xc9a218c5b90bc6))))) (q (q (q (q (w 0x49c193c1dd01e6 0x114e0ae827c889f 0x16ec2e8812f0bc9 0x4cc2da44558b12) (w 0xde440944578bbe 0x7a404a833288d7 0xaba0f4c29b094e 0xcb415d429b8936)) (q (w 0x8c41f242af8616 0x2e403a862d0c56 0xf94108840e8577 0x176c1878075093a) (w 0x8462e485cf0bba 0xad2185c3b10779 0xa4074432d8212 0xb9617285ba8053))) (q (q (w 0x18d21dec30f0ff5 0x7c1554479938e 0x82e105869288fb 0xe6a23fc3bb0c35) (w 0x2bc10e448583ba 0x122630f80a2890f 0x52246c1dd09dd 0xaec2fe416982d2)) (q (w 0xa92108c25b0422 0x3cc11242a58172 0x14c247c1290577 0xb8c05e83468923) (w 0xbdc11b839f121e 0x28c2b6855f07f2 0x29605282ec85c7 0x11217bc0530f05)))) (q (q (q (w 0x126c42043e987d2 0x1d620781d300ea 0x1fa032c1c900c9 0x66c09f407f8566) (w 0xace3b587268393 0x2c40f187b10e4d 0x7141db862683c7 0x17c02e84ec838b)) (q (w 0xfe6088840680bb 0xbbc1d080330ac5 0xb92019c77706da 0x96c096807705f6) (w 0xb9612d80a2825b 0x7b20f9c25b03e5 0x96c14f42ef84b6 0xdb6132864c853f))) (q (q (w 0xe8608380cf0665 0x19321cbc3970169 0xec424d8183036a 0x103e0c381070756) (w 0x1ab420789170169 0x61c003800503ee 0x18ea207c25b020e 0x96c166802508e2)) (q (w 0xd940c38107000e 0x192c30c88d30bae 0xe840838127015e 0x96c0e94187881e) (w 0x1c45686c88743 0x1ad4056440f800a 0x27c104833f023e 0x704042409f8e0a)))))) (q (q (q (q (q (w 0x14c17581ad05e2 0x12d4015812904b6 0xae38c8177034a 0x1934319804b0865) (w 0x96c2eb83cb0786 0x13ec051854f0056 0x33c12d85eb040e 0x97c131813f00a2)) (q (w 0xadc0cd809f017e 0x228438287190e4a 0xb32015c107000e 0x1c01585f50312) (w 0x12c1a6402b820e 0xaa04fc5d70c66 0xae20781070e22 0x2bc0e9822b018d))) (q (q (w 0x17f40ee8107024e 0x61c01586090b46 0x4b431940ad84b6 0x11a08fc619018f) (w 0x1fb44cf40238046 0x9ac08f802305e2 0x7040e581c7027e 0x8bc116864b04fa)) (q (w 0x17040e981d90456 0x25ec05780530c32 0x21c09381291162 0x175c14c8505020e) (w 0x168c2fe81dd11a6 0x17ac0c3802b0c12 0x1702011c25b015a 0x17ac011812f12f6)))) (q (q (q (w 0x234c2eb8107015a 0x55c23882cc8047 0x49c05780970436 0x7d427c8107000e) (w 0x18242d185fd03ba 0x8c2fa81870056 0xd740b2402384b6 0x109401282190572)) (q (w 0x153c31d81570902 0x13e410385870146 0xae12d85fd03ea 0x292023c2030c85) (w 0x2b612d80a30a9e 0xde417886190fce 0xee431984070812 0x189c04383b10cd6))) (q (q (w 0x3f42f58023017e 0x126c070411f8d66 0x193413f81b5081a 0x59610e86630bea) (w 0x243c289814b1339 0x1f9c12b82f90d62 0xa5431d81650b82 0xafc15c86430fa6)) (q (w 0x15b42c3839f07e6 0x81c184859d0a9e 0x10bc11b81ed0146 0x189c043846b0c32) (w 0x26c04c80f3017e 0x8c00286bb0c12 0x17f435980fd0bd6 0x52e12d811f003e))))) (q (q (q (q (w 0xd6c0ad824701d9 0x62612d83ee82cb 0x7140f682e30509 0x3cc313834102ca) (w 0x59612d86330bd6 0x28c144854f01a5 0x189c01a8359052a 0xf3c12d80230136)) (q (w 0x4ac02981650c32 0x182404780f3017e 0x3f401180050d76 0x47c00f85fd0d66) (w 0x27f40b540358296 0x18cc02580d38cd6 0x278407d83a8823f 0x3423883090fa6))) (q (q (w 0x12c01587fb0906 0x15cc12585d70c66 0x12cc051855f03da 0x3612d820d0c32) (w 0x259418d849b0169 0x344de864b0462 0x25c04a80530bea 0x21c093812912f6)) (q (w 0x7b42ca80fd0bae 0x8c31380a30abe 0xd436086190966 0x27a006c25b041a) (w 0x144c2d7402b84b6 0xbd43e986b1030a 0xc2423880ad0c86 0xd14012828b13d6)))) (q (q (q (w 0x28c2af88c3068e 0x96c31382070e26 0x2b417889a0812b 0x2541b2835f0c96) (w 0x1704015812900a6 0x1b0430c84b3001a 0x189c01a85d7010e 0x5ec10680fd0046)) (q (w 0x34c01083f4801b 0x17ac3138633023e 0x541ec83d08043 0xbb411882f10812) (w 0xd6c39382890c96 0x96c1a983590ef2 0x49c0ba809b00a6 0x1c06780a30a9e))) (q (q (w 0x3412580350bae 0x96c00f85fd0046 0x102c17880ac8057 0x170404a835b06be) (w 0x14c21085f500ce 0xac30c84b302ea 0xd42eb8087000e 0x342f580f70496)) (q (w 0x7c2fe80230c4e 0x12c0e2402b84b6 0x8204ac25b0c66 0x7b405185730ada) (w 0x27f404a80cf04b6 0x342f5802b0c66 0x1822006c0350046 0xf82010c00d1182))))))) (q (q (q (q (q (q (w 0x8402582630cd6 0x182401a80230c66 0xa92015c25b001a 0xe5a04ac25b028e) (w 0x9943268127012e 0x27e0068609020a 0xd7c20582f10149 0x157c04f88c306b6)) (q (w 0x7b4051859d0a9e 0x2bc32686190776 0x49c13280531182 0x8c31380870252) (w 0x182408280350bae 0x96c2f5802b001a 0x4140038005122e 0x1824131800d0c12))) (q (q (w 0x10ac203400d801a 0x24e41ec84088057 0x6dc48e8300813f 0x26c4205873b12ce) (w 0x6ba051c38b048e 0x96c0d640ad84b6 0x52e12d821881fb 0xf920b2c25b0435)) (q (w 0x96c29f418584b6 0x6be12d81d8835b 0x7d20dac25b03dd 0x96c0fb41c584b6) (w 0x76612d820683a7 0x93a0f6c25b041d 0x96c18a41ef84b6 0x7de12d851483eb)))) (q (q (q (w 0x99a103c25b065d 0x96c2bf420d84b6 0x86612d83e0841f 0x88210dc25b046d) (w 0x96c337422184b6 0x9612d8024845b 0x12b2092c25b0249 0x96c173422f84b6)) (q (w 0x1de12d8076846f 0x105a0fdc25b03f5 0x96c149424f84b6 0xa2612d841a84cf) (w 0x122149c25b0839 0x96c1a1404984b6 0xa6612d8420852b 0xba215cc25b05b1))) (q (q (w 0x96c15842bf84b6 0xb6612d84328563 0xd3a171c25b0911 0x96c37b42e784b6) (w 0xabe12d82ae85d3 0x1d2152c25b0549 0x14c40a5407584b6 0x17f42fa815703e6)) (q (w 0xfec0fe88e084b7 0xe820fec2310c96 0x17f40fe86bb100e 0x8c43b441fd803e) (w 0x193416c83a10c66 0x49c057826506b6 0x17ac34285d703fa 0x7c2fe82630d76))))) (q (q (q (q (w 0x8ba0fec00303aa 0x55c0f9822b0e72 0x17d400f85fd04b6 0x1aec0fe86b8845f) (w 0x8ba0fec00d0012 0x2bc35d81fd00d2 0xde4015840a83fb 0x1aec0fe8126845f)) (q (w 0x34e32d80d283fb 0xc1c10d83bb06d9 0x354079812b1022 0x43431382630bd6) (w 0x354093421b83fa 0x101a0fec21b03fa 0xa6c1d0421b802a 0xd6c1a581b5836a))) (q (q (w 0x7c378425b815e 0x5a60b488ec8537 0x1d32175c01f071d 0x4e404142ed803e) (w 0x4e600f83ea8107 0xe84172847b0709 0xbd611880b9049e 0x174a18ac55f05c9)) (q (w 0xea218dc5bd026a 0x2f4340432f81e6 0x175c4f5843e867f 0xd0e2f985fc8683) (w 0xebc1a6c0410011 0x2c4081878306e6 0x1274127434f9162 0xd76057844e86b3)))) (q (q (q (w 0x17d203ec37100f9 0xe644fe435f87e2 0x4d62eb81350b82 0xdb613483db0fad) (w 0xaca09ac1350c65 0x1bca1abc61506ae 0x183a1b8c17902fe 0x50c1b8860d06b2)) (q (w 0x148c07e80ad028a 0x7cc0fc801506b6 0x1ec09f84090816 0x4e40e081d1039e) (w 0x21c04d877906ae 0x5d408980530246 0x7c2fe869903fe 0x1ee16281350bae))) (q (q (w 0xb1403d86ed024d 0x1ec16283b280f7 0x541e7860880f7 0x1d0417e8727080e) (w 0x3cc084803b11e2 0x25f419a831d06ae 0x4d400f85fd00f6 0x16d409785de8077)) (q (w 0x48e02d829880f7 0x7e609580af0b66 0xddc2e182a30369 0xf3c203835b0696) (w 0x4bc00a82fd815e 0x4ac03d83cf03f2 0x3cc07f803d0216 0xec2eb801f0bfa)))))) (q (q (q (q (q (w 0x3dc17e41f9826a 0x17f40e182350862 0x10409a8127003e 0x1ec09781f90252) (w 0x70e2eb803b022a 0xa8c048c3770121 0x70c0ee83a10456 0x17f408a812f00f6)) (q (w 0xec0d285d7003e 0x4d40fc8127015e 0x17bc118825a822b 0x10241b78377089a) (w 0x175c11a84070eb2 0x4a40208115024e 0x7c2fe813503f2 0x8c404885ee8387))) (q (q (w 0x1ec0ee83a10456 0x1ee00f85fd034a 0x2461b7895d0fb5 0x102c1e48239113d) (w 0x70c03d8091080e 0x2bc01d85d7022a 0x4a401c8135024e 0x4bc2f5403983f2)) (q (w 0xec2eb807b8b82 0x2b419c8608822b 0x70400488bd00a6 0x2b60f9852304fa) (w 0xea40bc817f0e89 0x2a60f984ff0152 0x57c004800b0c12 0x2b600f80ad0492)))) (q (q (q (w 0x2e005815f0151 0x113407982690159 0xdd41bb895d05ae 0xd42056c6c106de) (w 0xf240b482a70dde 0x101c20583d7113e 0xe408a86c1015a 0xe609a801f0bfa)) (q (w 0xec01c826300f5 0xd6c0c240398bae 0x2b633a80088077 0x1ec08ac72f0d82) (w 0x1ee01c85f50bae 0x4be1ad8707049d 0xd5c374819b02b9 0xfc40e6806703fe))) (q (q (w 0x17d4034807b058a 0xe600f81350072 0x26fc269847506cd 0x7fc0e6813906ee) (w 0x4d6159840680f7 0x32433f8029027d 0x3260d4813e8053 0x4fc1ca82431221)) (q (w 0x9c437c408f811e 0xf4036867f027e 0x9ac13786850d06 0x1a6408941698072) (w 0x9bc3f8808f04e2 0xf4062816900d2 0xe413586850d06 0x5e6047800882d3))))) (q (q (q (q (w 0x9ac0b482c504de 0x1a14341803d018a 0xf40bc41698072 0x1e60cc807882f3) (w 0x1413682610225 0x1a0c342803d084e 0x5fc08d802882ff 0x3141548685000a)) (q (w 0xa60bc8682800b 0xc641bf81410169 0x1400481990132 0x5a43428683007a) (w 0x77c43a40058072 0x82407680e906fa 0x4ec06286830e7a 0x1404cc039047e))) (q (q (w 0x9f40ce8028800b 0xa12014c685018a 0x39c178814d05de 0x11d41ad86e100da) (w 0xf413d81a11166 0x90c09f88c10d06 0x3141a980990052 0x1d5c342809b08d6)) (q (w 0x2445881690072 0xe43428683007a 0x8ac01d801a8053 0xec1e7860c8077) (w 0x47201dc69301e6 0x20e4114403d86f2 0x171431b81330be2 0xf41628169000a)))) (q (q (q (w 0x26434180290022 0xf601c8685018a 0xea036c2290d05 0x4340818693048e) (w 0xf403686830d0a 0x5a400280990052 0x1600f85fd0072 0x242014c04f080d)) (q (w 0xe61bc80ff009a 0x4fa01dc00d0011 0x9b4134803d8f46 0x9ac137803c809b) (w 0x13e02c85f4807b 0x210c06f8283033d 0x1b61ad83fa80b3 0x9fc0b281d5034d))) (q (q (w 0x7bc2fd4091828e 0x3640da40998bee 0x26e11880b905ca 0x71405c869d0aad) (w 0xd0c0a940998132 0x105206cc1d30b22 0xffc32540018002 0x3b623a85f481cf)) (q (w 0x59207fc0f3046d 0x1f44443411b849a 0x188209dc3c70802 0x65c228414d8526) (w 0x110c31d415382fa 0x8cc0a882c282d3 0xdec0cf41518f62 0x16620bcc2810506))))))))) (q (q (q (q (q (q (q (q (w 0x1620bec40709a6 0x189a02cc0b103ca 0x6dc3db417f8b5a 0x65e1c88642830b) (w 0x5f44df83870b31 0x10243ac83008333 0x68618381b4833f 0x46e0a3811b0479)) (q (w 0x180a070c45b01c1 0xc540d3c6070606 0xf1403f85988353 0x6de1d881f480ff) (w 0x1b9c46f82a50b9d 0x77434541c38c56 0x7741ae816483bf 0xfdc04e829a83cb))) (q (q (w 0x1244174409d861a 0x6520fcc1f30a46 0x175a0a9c153106a 0x8e01180090fe2) (w 0x79423981570be9 0x7c0f985310c12 0x8260a381e483ff 0x4ac03b835b0035)) (q (w 0x6e1b980d5058a 0xcd41b5839d036d 0x33c0f5812680ef 0x2da06ac4410012) (w 0x7941e7814704e2 0x14c423985f50c12 0x1b9c0f241b783e6 0x7cc298801f0c06)))) (q (q (q (w 0x42c164816683d7 0x11c40ff4007800e 0xd840bf864c82cf 0x2b20ffc0e708f2) (w 0x18240ef85f512ae 0x59c32181f309fe 0x8a61938324815b 0x2b4304847712ae)) (q (w 0xea056c1671226 0xc9c28c42358cea 0x18240ef85f5046a 0x36432181f309fe) (w 0x2b60b3801f015a 0x8a64ab89130451 0x3b2011c9570045 0x7cc27f823583be))) (q (q (w 0x190c0568609046f 0x121c1ce40ad82ce 0xb942af82b102d2 0x2421388bc82cf) (w 0x1d9203bc077030e 0x61e00680c504e2 0x34e0c3827101a5 0x61e172857b00ee)) (q (w 0x2f419582530a81 0x55430482f30176 0xac407381690c76 0x15ec1b4855f06c2) (w 0xe642f5415585ca 0x193417383e3073a 0x61c0b4c6090c4e 0x17d40aa861900ee))))) (q (q (q (q (w 0x18cc32580ad08e6 0x11741ea80b2830f 0x7c0f480b11162 0x8fe13580c88167) (w 0x5b64d1816d1231 0x6e458801b0011 0x14c12087830d25 0x91c21282050872)) (q (w 0x93631d88470382 0x157c14684830bad 0x1864126863b05ca 0x17d40e2858500ee) (w 0x2b40c3816d08e6 0x2f404882e280ef 0x9fc12982670002 0x14c42258147051a))) (q (q (w 0x2460e2858503e6 0x18240b486190c76 0x5b423985f500ee 0x11c431980ad030e) (w 0x1141d883be80ef 0x106413c8405018a 0x17d2022c1e90162 0x1864325816702aa)) (q (w 0x59e2bb839c82ab 0x9c41ca824310d5 0x59c14f835b027e 0x3fc112416984de) (w 0x5a42e686090966 0xc4c0aa84750bea 0x11430c80e70762 0x190c00f82e50af6)))) (q (q (q (w 0xc2022c91304d6 0x244c14d804504de 0xc6056807704d6 0x116172857b01a5) (w 0x186407382710cd5 0x116172857b008a 0x5b4214826f0f69 0x11204ec09d0306)) (q (w 0xc6056809d0062 0x18ca013c0271211 0x31418540318062 0x106413c8275066a) (w 0x15ec0f480b10036 0x56c14f401b85ca 0x27bc1b98008808b 0x39c022839d066a))) (q (q (w 0x15ec489801b0c32 0x1dc018801f05ca 0x10141f4401b815a 0xd3c0f480b10832) (w 0x17d2022c01f00fa 0x7040dc86090722 0x14c09380db108e 0x7c3c183730206)) (q (w 0xa7a03ec1f30a46 0x91c0b3869300da 0x193410785ea80db 0x190c03e806d0096) (w 0x2b400d80451226 0x8ea00dc0770062 0x6b415e865b07ba 0x7fc30c864d0c4e)))))) (q (q (q (q (q (w 0x190c172856d0af6 0xa7c1ad836c808b 0x17aa036c399073a 0x1824313864d04a2) (w 0x7cc27f82e50ada 0x211a056c2ef0b3a 0xd6c09040d39042 0x674069839d053e)) (q (w 0xe72069c269108e 0x186406980d7086a 0x15ec056826900da 0x6c022864305ca) (w 0x123a00dc03100ee 0x6c319403180c6 0x1a1438686828037 0x1b60488618808b))) (q (q (w 0x6e00f801b0bf9 0x1de2ee83bd0c59 0x11434280c5011d 0x23e19e81b6808b) (w 0x10e1e38043080d 0x2bc14782a706a9 0x87c33889310222 0x343048357013e)) (q (w 0x14c404785d70462 0xf3a048c04303e6 0x244021860d074a 0x116410b404384e2) (w 0xf1c203840109be 0x794494818c8123 0x7ac187801f028e 0x7cc29882e50abe)))) (q (q (q (w 0x34e1b282f4815b 0x24405685d30c7e 0x10c30c84730bea 0xa440544043811e) (w 0x18242a783a50b86 0x18fa047c2e5049e 0x4fc0af808f049e 0x1c9c17882330936)) (q (w 0x17d41ad83790bae 0x4d4138826f04d6 0x5423984070812 0xe9a047c0430166) (w 0x21343ad833101c2 0x5440f8877f050e 0x1d6433e826f020e 0x7c1e3826b080e))) (q (q (w 0x9ac2f688228123 0x10344f5853a8153 0x1a543aa846908c2 0x2a41c483830efe) (w 0x186423985f509ee 0x2a604781c50b0a 0x18ea056c26f047d 0x2ce00d80a98152)) (q (w 0x2e4000805f0531 0x176c1d2825304ce 0x51c13f83410c1a 0x14c42c284730bea) (w 0xb940f981c50abe 0x18ec06bc6190896 0x23c04882710166 0x792047c01b0086))))) (q (q (q (q (w 0x13fc29881df1192 0x9bc02240b383e6 0x8e434a404584d6 0x27a070c09f0276) (w 0xfcc31c40ff87f2 0x3fa088c623016e 0x2cc30440e181c2 0x4ec07080d881ff)) (q (w 0x2b423b40e1803e 0x7a420387590726 0x78400f8419078e 0x14c0bb8452815b) (w 0x268c10183a90396 0x4bc31583a50c8a 0x1c9c178860905b6 0x101c20485d70cea))) (q (q (w 0x153c00a804508ee 0x2b4138801f05ca 0x9bc064404581c2 0x7e41e0822c8193) (w 0x18ea090c1f30a46 0x17d43048121028e 0x1752097c6630192 0x131a0a8c645087e)) (q (w 0x171c2e785b100aa 0x18ac02a85c282ab 0x55405c843f0692 0x4fa02ac28d02a2) (w 0x15417f80838106 0xa743ac83b10222 0x1d3c1378609050e 0x11430c8055825e)))) (q (q (q (w 0x7841358271015a 0x153c2af856d01c2 0x11600d808f05ca 0x10b2047c1a30859) (w 0xddc1ab840704ee 0xbc203411187da 0x11cc27b402f8716 0x622097c19f05aa)) (q (w 0x12d40f5815181e6 0x4bc1d884730bea 0x221408886190186 0x30c04789c1005e) (w 0x3dc113408f8222 0x2642e385cb0b9e 0x30e00f840706b6 0x4be2e580b9034d))) (q (q (w 0x1a5423682ad1105 0x74c13880c307b2 0x774024849b04de 0x27040178619025e) (w 0x44404e813b0abe 0x12604782e5110a 0x32a022c01b008a 0x23e0f180cd0792)) (q (w 0x1ec439383171271 0x17fc32084ef060e 0x79423985f5028e 0x14c400f860903ba) (w 0x30e0e2859303e6 0x1cfc180837301d5 0x234c19b84bf0012 0x51c2ff81af0ba6))))))) (q (q (q (q (q (q (w 0x17d430481dd03ca 0x1864003824508e6 0x7cc298801f0186 0x1bc05e800e800f) (w 0x9fc12b82050002 0x27ac08b85c104a6 0x7cc298814704ce 0x7142c282e50a9e)) (q (w 0x9405e8000801f 0xd6c012c25304fe 0x51c133800f02fa 0x186422584730bea) (w 0x7142c281f30a62 0x18ec003808f0c12 0x1be00d8045000f 0x1ea04ac0950bad))) (q (q (w 0x85431540c3860a 0x1832065c60d0ca6 0x3360f2814b0462 0x17fc30382b90c81) (w 0x3142eb80cd028e 0x3540f585a7015e 0x14c400f84730bea 0x123432040c583e6)) (q (w 0x336303863f0db6 0x17d406ac2090c11 0x186406680eb88e6 0x164c0f98531018a) (w 0x2c00440c5838a 0x9b401c80f3027e 0xbb430487db00f2 0x67c1b782dd0282)))) (q (q (q (w 0x102439f85f5045e 0x542398135080e 0xf8c326400b818a 0x3c4c386270bd6) (w 0x17d430480c50896 0x11cc31d800b0c32 0x6c022806f0073 0x103423782ca80f3)) (q (w 0x35c13f826d0916 0x1824225801f001e 0x18643a781c50b0a 0x17407d82988223) (w 0x1194053850909da 0x38c0a2828b0eee 0xc4418484a11336 0x6bc11882a5087e))) (q (q (w 0x174c0c6824f0172 0x18fc31186410116 0x13dc30480790222 0x2c30c84730bea) (w 0x14342af8531018a 0x6c00f82e503e6 0x190a005c04500de 0x8a02ec14703f2)) (q (w 0x51c090402381ba 0x8c2fa860900df 0x1e619b863b0047 0x7a430481dd07bd) (w 0x7c0e285930832 0x3761a0864a814f 0x1862071c1cd0be9 0xb942af80a701ba))))) (q (q (q (q (w 0x7c06c407980f2 0x94439785ea814f 0x1824313864d0012 0x44632180fb801a) (w 0x13fc172856d0fe2 0x4be177859d03e6 0x4bc2fa805d0c11 0x102a02ec63b00f2)) (q (w 0xd6c097c73b0602 0x17ac0658231041a 0x175c061811511e2 0x7cc27f82e50ada) (w 0x17d405382ef0b3a 0x29e02e807901fe 0xb942b686750221 0xbbc2ce81f309fe))) (q (q (w 0x1bc2fa40c380f2 0x5430481350186 0x1e631d8079014e 0x1e430c805d01b9) (w 0x2c02ec2e50abe 0x1822005c0450036 0x14c4075407983ca 0x12cc0a540a783e6)) (q (w 0x17d434981470456 0xcec239873f0c32 0x14c400f80a7011e 0x18ec0cc802f03e6) (w 0x2e40798122811f 0x19c0ba40c38bea 0x9dc20340cb937a 0x133a06ec37707da)))) (q (q (q (w 0x3ae1c582470416 0xb8409f81cf02c5 0x111c48e83e70482 0x26fc4fa88f1037a) (w 0x86a07fc0a3137a 0x1824036811186ee 0x23c05384730bea 0x37419384b480db)) (q (w 0x8542f389bd005e 0x13fc172856d08e6 0x181c177859d03e6 0x1b4320808f0c46) (w 0x12d406185bc814f 0x3fc23985d30c32 0x181c05380a30222 0xa2036c08f00da))) (q (q (w 0x85a014c01f0792 0x101c20483810cce 0xf14111899e811f 0x66406e808f0b32) (w 0x49c4c78128811f 0x82c26184070646 0x244c14d832100ae 0x106400f81e908ee)) (q (w 0x6640178029011e 0x1ec46b402980da 0x15e00f80cb043a 0x3dc0e780b90511) (w 0x17a409f86250c32 0x7e408882410baa 0x15c2fa81470166 0x23c422380eb0c12)))))) (q (q (q (q (q (w 0xa403689bd13ea 0x1ee25588a480af 0x15c00f80dd01b1 0xbaa047c06d0052) (w 0x3ea053c1290fca 0x1ec32180a700d6 0x23c088806f0bea 0x15b402b802f0c12)) (q (w 0x16740f984ff05ca 0x18ec014806d05de 0x6c022800b0053 0x1160d581b48017) (w 0x17d202bc1a5031d 0x6ec2fa406780ce 0x1be0e385f480d7 0x1e4203dc1a50e7d))) (q (q (w 0x694402408f834a 0x30e15a85f48167 0x17d2065c7f10be9 0x5742fa40d98322) (w 0x45647785f481d7 0x1f82091c21d0be9 0x14642fa4135834a 0x5560d287808297)) (q (w 0x17d2044c1a50111 0x694087415b92f6 0x5760d284b4821f 0x17d2068c0d10be9) (w 0x2042fa406980d2 0x57e19685f48103 0x17d2032c0650be9 0x8a42fa41638e36)))) (q (q (q (w 0x5a64ab85f482cf 0x17d2064c0c90be9 0x12ac2fa40fb81f6 0x5de002861882eb) (w 0x60e13583951045 0x3360f281470199 0x220c3c27108a9 0x1734012418f927a)) (q (w 0x18240f282670b1e 0x7cc0e285310b0a 0x51c00d8177000a 0x14c40f2800e804b) (w 0x3e0a381f30c12 0x112c00d8177004a 0x25432540258032 0x3a04ac1f30a62))) (q (q (w 0x6c0bb8095007a 0x3e22580190c76 0xa62012c0250c75 0x405e805f0236) (w 0x7142c2825304fe 0x7cc298814704ce 0x7cc29880cd0003 0x6401ec1c50b26)) (q (w 0x3c012844b0c12 0x3e31d801b02ee 0x88437087570011 0x5dc0008604804b) (w 0x1e40b6405f8036 0x3c0a381f30a62 0x179c09885d280f3 0x25631784bd0b1e))))) (q (q (q (q (w 0x3c00d801900f2 0x7cc29880d480f3 0x35613885ea819b 0x5b406685bd0266) (w 0x6c03c80190c66 0xfd406a4079801e 0x7ac06686db0c0e 0x1e400c863302da)) (q (w 0x6c0bb81d30b4a 0x7940004079801e 0x5dc0f985310c12 0x25422581470036) (w 0x25600d800f0032 0x112c30480cd0001 0x33600d81770032 0xf3409f838d07b5))) (q (q (w 0x9a415b810304da 0x16c09985790bce 0x33431785bd0636 0x64172854f012a) (w 0x1d2007c00f0036 0x27641e74075861e 0x51c0a284110b02 0x49a04ac1e513ae)) (q (w 0x183c05783b502a2 0x14c40f580950352 0x2560e2859303e6 0x18bc1d181e500bd) (w 0x14c4225801f0c0a 0x18ea02fc01903e6 0x17c04a86090002 0x112c03c800f0032)))) (q (q (q (w 0x922000c01b02ee 0x3ac09581150182 0x7c071806706be 0x3642c78248801f) (w 0x38c033835f0e7a 0xbdc2c4405f803e 0xb942a7802304ae 0x32c004402382ee)) (q (w 0xe74011831b00f3 0x4319891300be 0x1622011c01b02d2 0x59c04e405f80f2) (w 0x66c00e806480f3 0x40c09586e90012 0x56c033835f020e 0x1f402f401d82d2))) (q (q (w 0x182403c801d1226 0x190c00281690046 0x76000801b0c66 0xd7c13580d9027d) (w 0x1a8a011c26f00ce 0x18cc011826b0192 0x3a011c0010036 0xd7c39e80d90392)) (q (w 0x189a007c0e300ce 0x3c326839d052a 0x5dc00e86330c96 0x3e00d80010046) (w 0x235c089826d0fe5 0x19c1af812b0126 0x1400f804f02b6 0x17e06580fa809f)))))))) (q (q (q (q (q (q (w 0x13c02f88a50b11 0x18cc321800f02ea 0x7cc27f82ef0b3a 0x400e81d30b4a) (w 0x7e2007c0230036 0x3c00f860902ae 0x11c4000c0010c86 0x60768000801f)) (q (w 0xd3200ec3b707e5 0x8e1e9878306e6 0x234c011857708ad 0x13fc0ef8608809f) (w 0x4007864303e6 0x8c02788f880bf 0x9c00440238c0a 0xcd4137813f03a2))) (q (q (w 0x42c46e402784e2 0xe4402981290256 0x61c0c1804f8382 0x7cc2918023004e) (w 0x6c00086431226 0x112011c00f04d6 0x8941cd83a50426 0x7442e6827d0456)) (q (w 0x1a74137813f0f46 0xe42013c1f9038a 0x16240c181c1022e 0x182413880270c66) (w 0x9ac01181f30a46 0x3c3218177000a 0x8e02f801b0002 0x65c0e083951149)))) (q (q (q (w 0xdcc029812701b6 0x148c00287830206 0x6c489800103e6 0x9e304801f001e) (w 0x419a80310011 0x3c32189130c12 0x2840c980728063 0xb41ca840d027e)) (q (w 0xc42c4807b009e 0x162c0f984ff0a46 0x17c489829b03a6 0x7e40a181450302) (w 0x3c32180230c12 0x18cc01380010036 0x11600287728063 0x3400f80658576))) (q (q (w 0x3c3218609009a 0xe6a006c0010036 0x131405081530e8a 0x162c0f984ff0a46) (w 0xa6c038404d83a6 0x272c0d940738eae 0x13420680730b9a 0x17c002800d073a)) (q (w 0x51401882ef0ae6 0x8c30481f90286 0x400d800f0c86 0x156c313400d8c66) (w 0x190c30481d30b4a 0x8c00686e1001e 0x63c032400d8062 0x211a011c01f066a))))) (q (q (q (q (w 0x148c0118589009e 0x1824489863303e6 0x3c0068643004e 0xe42011c01b0002) (w 0x148c42381c10922 0x25040d9402783e6 0x10d41ce80271396 0x9a413886090c66)) (q (w 0xbbc2b98643000a 0x6c000800f001a 0x9c08f40318046 0x15cc01180310c12) (w 0x3c321800d05de 0x600d80050002 0x17f2006c5cd0431 0x2a4000c01f0002))) (q (q (w 0x14c05c8298801f 0x35c05380b70ba6 0x9c40bb8609001e 0x2c00280430122) (w 0x2007c0190002 0x2003c00f000e 0x6e00780070072 0x63411880b90341)) (q (w 0xf431f808b0ba6 0x314304801b0032 0x7c172855f000e 0x2c0bb80050896) (w 0x1b2003c471001e 0x1c23880010092 0x2b41388054800f 0x153c070826b03c2)))) (q (q (q (w 0x1c172856d0abe 0x2c0bb80050002 0x4003805c8017 0x3e076800b8016) (w 0x9bc48e874f0105 0x3cc19c401b86ae 0xff433e80238242 0x2c09d83c701da)) (q (w 0x9e3048001000e 0x13fc00781df0c85 0xc6304800703e6 0x18942f480f70671) (w 0x6540eb84f48073 0x16042c189d904aa 0x189c38b881d0826 0x5140a180390302))) (q (q (w 0x7cc27f86630242 0x182420f81d30b16 0xc413880ed004e 0xf600080070016) (w 0xce424d824f0749 0x67c1ad82db09be 0x542eb809f080e 0x57415d8038802b)) (q (w 0xf400d8121002a 0x3b413581e104e2 0x1c30480270062 0x190a00ac00b0002) (w 0xb043a2401b800e 0x9cc092839b0326 0xcdc03d802d081a 0x244c14d833b002a)))))) (q (q (q (q (q (w 0x7e40a181450302 0x3b430480070036 0x9e01880010016 0xcd4029840300fd) (w 0x1ec07e817d07fa 0x9c09c82ed0382 0xcec076801b0302 0x2c00a81f30a46)) (q (w 0xc43048001000e 0x20742338686804f 0x193446d86270e2e 0x74c2c581f309fe) (w 0x6c0fc81430302 0x18240188027001e 0x2e00a800b083e 0x18942ea80b900e9))) (q (q (w 0x13fc30481dd046a 0x4ec06e81f30c32 0x2704024802f013a 0x3e0058001000e) (w 0xf3c079815d01d9 0x57200ac02f01ba 0x5407680590046 0x18240078029000e)) (q (w 0x40058199005e 0x604197815c800f 0x18c030803a802b 0x12140518111014e) (w 0x3c01489bd01da 0x1c30480010016 0x5407640238036 0x8c01782370222)))) (q (q (q (w 0xa430480070036 0x17f40058001001e 0xec40a84001803e 0x2f40a28164800f) (w 0x189c08b80468017 0x173c18185d2801f 0x6e1258000802b 0xb32011c2630001)) (q (w 0x97c12e80c30846 0x97c00040278002 0xb60c580008053 0x2018c0e50001) (w 0x4240004039821a 0xf612c80008077 0x2021c1010001 0x9740004047820a))) (q (q (w 0x13613280008093 0x2027c2610001 0x1aec0004055837e 0x17622f800080b3) (w 0x202fc08f0001 0x11f4000406183ce 0x6e00d88f280cb 0x2036c1190001)) (q (w 0x554000407381de 0x1e6044800080eb 0x203dc5ab0001 0x524000407d821e) (w 0x20e450800080ff 0x2044c2ab0001 0x53c000408b8c3a 0x24638c8000811f))))) (q (q (w 0x2049c0d10001 0x204000406980d2 0x2560af80008103 0x233a000c1fd0001) (w 0xb34013832500d6 0x1a400c80950072 0x186402681fe804f 0x1122035c2ef0ae6)) (q (w 0x640b481291226 0x1a403580958072 0x942c4406b8c66 0x192c2228023073a) (w 0x18640ad81290296 0x1ac026809500d2 0x4b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761394),(2,1761313),(3,995380737518297175),(5,11437373169107428827143),(6,74961665921308123076501596),(7,12323479003407216934959),(10,846820508149292975717028659222),(12,1925166),(13,123155705282656),(14,12765628837499559452698),(15,183),(16,1761427),(17,157),(18,1117015863225753646),(19,120408737996846),(20,181),(21,1013428677844279410),(22,15771984011),(23,136904298406032),(24,98415552807026),(25,31608697295080418924138855075098418329493780447238),(26,1253523),(28,1794203),(29,1269899),(30,1466523),(33,1286299),(34,819739804778512417),(35,1269907),(36,11946770586),(37,123159664853081),(38,253),(39,173),(42,12013690994),(43,1053936882281431087),(44,1269894),(46,1058470721700380850),(47,128657021624367),(48,136904365744242),(50,93468824322163),(51,9731956782),(52,1761326),(54,129207314825355),(55,11879686190),(56,8338910223695174844530),(57,986405975736017011),(58,1053940179675463727),(59,6937208072120736654353789046415415),(60,8633769856713981050927),(61,15772041355),(62,128657558495279),(63,129204831215731),(64,1138734),(65,14698561738),(68,819748601005752435),(69,15101296859),(70,136904768585881),(71,134155116634226),(72,14698299562),(73,94018043166766),(74,1794094),(76,69521278227975674916429849),(77,4464625524579582271513),(82,100948663637102303664816142),(88,120410953375858),(89,101166345224239),(90,134154512908402),(99,623989487541639186445048143904),(101,10268762158),(105,544998782669348889),(110,1121520016702963827),(111,75264155635162102235725938),(113,11879456814),(115,12987624773931600896032),(118,1892398),(120,7969934802677914607764),(122,225331384349017657608021172230),(124,134705409581170),(127,76171514150221969347453042),(136,1121520016904872050),(142,68010047157495888950247560),(143,12987516754069185331352),(145,10067517486),(150,5111721881941108215357835066400800),(151,123709555277968),(154,1053936882281472047),(155,124808731189362),(160,1135043461982658740),(165,10335903790),(166,8634085152665811779610),(172,100067437764751),(173,10335952942),(174,963854992854351919),(176,819754100241612915),(177,10067435566),(181,1585320401323098144),(186,16711491630),(187,704545),(188,9187519000632232583282),(189,54),(191,12987489681336278122528),(194,1121513417552896114),(196,517964540790104090),(204,136904298946705),(216,1585320401323032608),(217,1585320401323098192),(225,421991345715327032795353485264105259851823),(226,420),(233,416),(236,424),(237,29319845722928921377816598),(246,58830046847058),(247,517970588104065111),(249,432),(250,53332488618016),(251,68727597850716),(253,1116976276981907488),(256,124258908258418),(259,6567603902872359231514),(264,623996741244247920398138277975),(272,544988887400505424),(279,123709487784050),(286,463901001343385614),(343,517967839459205205),(351,58829979648070),(354,14429593735),(360,76170591763440750052737057),(361,76170591763467142023053466),(364,563003285641076761),(367,8634112177563386011744),(369,47834259308566),(370,428),(373,117657945882758),(375,413),(398,10335953035),(399,1135044010798555251),(402,70730241085215083955568755),(409,986406526230118514),(410,14698029195),(415,56826342736982829723679274457268150282),(418,1540279456911474710),(419,1540279456911376406),(458,11812544665),(462,15033565265),(493,16711876777),(502,136904298914000),(505,1558304301117038618),(530,13208337187767973240879),(542,104581381609640741120475162),(543,12618117929805699014681),(544,119861196939379),(546,9597673518),(554,1008892088639684641),(575,104576695600647841765367834),(576,1504328725218017294),(601,100065759387671),(607,123709018439833),(620,1878069771875745884),(621,16645005533),(636,3449143),(664,3547447),(678,3481935),(679,3514703),(687,3514711),(694,3514715),(701,3514721),(706,3449191),(716,123709890977992),(722,3416411),(742,1117015867252736089),(814,995394484165582994),(831,12416549017),(846,3449175),(880,1135030266030686301),(892,828755250638954631),(901,11476877451),(914,120410617782426),(925,15101264077),(935,1117016417008984216),(959,123709622419609),(1053,15705358383),(1059,16711549081),(1093,9150598488137800417432),(1094,9150598488137263153296),(1099,648596970684858415),(1105,981904030141407378),(1109,118207634620554),(1110,98416425255046),(1126,76170997623370205348618379),(1131,963870386017198219),(1135,10268893322),(1144,1135030815786868892),(1151,53199082445646305766228104),(1166,123709286916241),(1178,9298167934925336166493),(1182,10268844167),(1189,1135033558256771143),(1202,103367622207080622914215958),(1269,15435751495),(1271,138548934877277),(1274,16711491729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1a402c80cb0019 0x25401280430dc2 0x52c0044025809a 0x174401a80cb0036) (w 0xb94146855f087e 0x17f4012862f0c6a 0x6e00f80690c32 0x185c308801d0bc1)) (q (w 0x961b18098803b 0x2bc0608015802a 0x24f42dc406b82c6 0xca04ec2fb0b9e) (w 0x2e405d82a1055e 0x7b42a7856d017a 0xb9416f82e3057e 0x6418781ef0c62))) (q (q (w 0x18bc14686210bf2 0x5d4037813e8067 0x2bc00a88470052 0x12dc30c8033024e) (w 0x5603482e50abe 0x157c00a806b00b1 0x186425b803305ca 0x5d409f401580d2)) (q (w 0x6420c804f00c2 0x7c00d8095002a 0xc0401188f0802b 0x102c39d804d02b6) (w 0x22003c407000e 0x2bc0938163008e 0xc3c003835b068a 0x157c30c80810c4e)))) (q (q (q (w 0x9c00a806905ca 0xd40498048800f 0x23c4222888d0062 0x13404081290046) (w 0x1c00a815b00d2 0x32c02c4007812a 0x23fc00982ea8033 0x19c091804f01c6)) (q (w 0x1a402688f1111a 0x10c04a80150032 0x4fa003c0070076 0xf40384015809e) (w 0xa40ba80148033 0x52003c01f000e 0x16641d5401b8052 0x1e0768006804f))) (q (q (w 0x1772018c9ef01cd 0xce316865312ca 0x4a40938017112d 0x58409e80568093) (w 0x4a202bc0750112 0x12c0bf406180c6 0x15ec2af85fd00ee 0x1c2c004404b8c32)) (q (w 0x1a603f800880cf 0x1ae30c85cd0421 0x740c483630139 0x15b40a681b102d6) (w 0xc9200ec2e50af6 0x222037c07d00e6 0x840344071807e 0x7ec3194073803e))))) (q (q (q (q (w 0xa449a813f13ea 0x31c0118127012e 0x1cc30c804d0046 0x7c034804f006a) (w 0x196033806480e7 0x1b84033c1f50c65 0x192040c39d00ef 0x17c49a40898042)) (q (w 0x188418781ed0046 0x1f402686190c86 0xd403e804b000e 0x22402682e500ca) (w 0x12e00f800700e6 0x12c00180610091 0x17e02c804b800e 0xe4021804d0101))) (q (q (w 0x19602f82c50096 0xe740c481f50c41 0x1f6014813e80e7 0x173a039c93d00e5) (w 0x960c48621004a 0x1cc01284710039 0x19402686190dc2 0x3cc01c804300be)) (q (w 0x176a00ec01f0096 0x7dc31a85ef05b2 0x27d403585cd05a2 0x25c0148935027e) (w 0x1a40118049006a 0x7c003807f009e 0x4a400b8005009a 0x52012c01d024e)))) (q (q (q (w 0x124025c02913ea 0x13400f88d700d6 0x15a024c127000a 0x5641ca405780e2) (w 0x6e094801f0036 0x1bc02480bf00ad 0x1400f8007004a 0x9600e81270252)) (q (w 0x6242f181330b71 0x24f42e7404982ee 0x18842f180490262 0x10c370818900b2) (w 0x13401280f30072 0x18aa00ec01d02ee 0x962fb85cf01a6 0xca4172854f014a))) (q (q (w 0xbc417f891d004e 0x1d3c0b98051010a 0x14c0e889f504fa 0x25c043802300fe) (w 0x18640278029027e 0x4a400b80690042 0x57400f801d024e 0x7c00380690042)) (q (w 0x9e0938129002e 0x1c18e88ad00e9 0x9c0938129002e 0x49c06780568093) (w 0x9c003801f0252 0x9e003804902ba 0xd4034801f00ad 0x49c0948017004e)))))) (q (q (q (q (q (w 0x1772013c007003e 0x2642f585cf08fe 0x374097861906b6 0xb942b688f1003e) (w 0x12418f80148093 0x12c014804301e6 0x740138039009a 0x12602c8026802b)) (q (w 0x157c2b6847f0065 0x2bc2f582e5004a 0x18c162812b0c32 0x13400f80f30092) (w 0x5401380430072 0xe4220888c804b 0x13447880250092 0x9c0218039003a))) (q (q (w 0x13c33f4015802a 0x4741c180ab01d2 0x124060812b0022 0xa401380470086) (w 0x22aa008c01d002a 0x2c4010833300da 0x36c09340158072 0x4d4094401d80c2)) (q (w 0x8601c80910336 0xe401080550089 0x66407f4021800e 0x2c439280de804b) (w 0x442013c01102f2 0x23c00e4015802a 0xe4045815d09b6 0xce008801f000e)))) (q (q (q (w 0x9a000c0110001 0x12c09640278072 0x8c3198619009a 0x26c2e840438002) (w 0xbbc2b9864b0062 0x186402680110046 0xc602180010b9a 0x252c1dd803d040d)) (q (w 0x189c097835b068e 0x3cc01c85eb11e2 0x7140ae84b30d3a 0x540268619004a) (w 0x8c00f800708e2 0x9c08840158022 0x6640ae40258022 0x9e01280070072))) (q (q (w 0x4a446b801700f1 0x7c0088007024e 0x1024178800e802f 0x7642a680070762) (w 0x10f410386268087 0x3cc025803d0086 0x74c2d28027002e 0x540088025009a)) (q (w 0xddc01583ec804b 0x11c00c40278022 0x106401380170072 0x560088015004a) (w 0x4c09f81d111fd 0x13c031812b0052 0x1644788013911a 0x11c400b803b0072))))) (q (q (q (q (w 0x29200bc04d0046 0x70c029801d010e 0x49c094815d11ae 0x66178801f0c32) (w 0x5400080230025 0x6401d80470012 0x7140ec84f90a9a 0xca44458017000e)) (q (w 0x8c01988f1050e 0x54000874f009a 0x7c2fe80310003 0x25c02e82008027) (w 0xe4022812700aa 0x8c0258454802b 0x1b8400640178026 0x8c0268633000a))) (q (q (w 0x4400f8013002a 0x7c2fe8001002e 0x7c0088020801b 0x47a006c00d0026) (w 0xbbc2b980050046 0x17f40008013001a 0x237c0934001803e 0x10da006c0010072)) (q (w 0x413e801b02e2 0xeb41d880668027 0x3419a8041073a 0xc7200ac0390252) (w 0xd449e80090076 0x5403b40178002 0x5c1ce8023009a 0xa5c009883a802b)))) (q (q (q (w 0x20c09b8281119a 0xfc020809105a6 0x13c001807d0cfe 0x13401c800d0252) (w 0x1c00080110046 0x3a001c015000a 0x1c23882e50a9e 0x160018017073a)) (q (w 0x252c2ba846309b1 0x2bc0ed81b308c2 0xd6c163849b01f2 0x1324074802d00f6) (w 0x1be400483db011a 0x2cc0b781710156 0xa442381851076 0x440118007048e))) (q (q (w 0x192a004c001006a 0x1431980090442 0xc3708017073a 0x8c026801502ee) (w 0x12fc3bf80f08007 0x166432e804f0cfe 0x8c014808b078a 0x160008003006a)) (q (w 0x7b2004c0170b81 0xbe41dd83f301ea 0x193400785eb0c86 0x240bd800b0c4e) (w 0x186423880b503aa 0x14c4172856d0a9e 0x228c014814103e6 0xb3c0178007006a))))))) (q (q (q (w 0x134478812f0efe 0x8c0028017045e 0x2e00180010022 0xd1c01b843b067d) (w 0x27ac2408425047a 0xb942af854f0c76 0xb3c0e2835b0b0a 0x134478812f0efe)) (q (w 0x192c00286270046 0x2c008822f0c32 0x40018017005e 0x16c0034001800e) (w 0x42fe40038012 0x1f0006 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h56 h59 h61 h79 h80 h94 h95 h96 h111 h120 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2574470 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u94 (R u82 Z1319 82) 94),Z2460,Z4054⟩,⟨(R Z403 u80 80),(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),(R Z403 u80 80)⟩,⟨(R u79 Z647 79),(R (R Z2060 u103 103) u120 120),Z3341,(R u79 Z647 79)⟩,⟨Z1038,Z2261,Z3773,Z1038⟩⟩,⟨⟨(R u65 Z130 65),(R Z1388 u95 95),(R (R Z2615 u55 55) u59 59),Z4124⟩,⟨Z460,(R u34 Z1810 34),Z2978,Z460⟩,⟨(R Z719 u80 80),Z2109,Z3542,(R Z719 u80 80)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2302 u61 61),Z3875,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1433 96),Z2681,Z4157⟩,⟨(R u79 Z543 79),(R u39 Z1868 39),(R Z3096 u59 59),(R u79 Z543 79)⟩,⟨Z917,Z2170,Z3632,Z917⟩,⟨Z1182,Z2349,(R (R Z3914 u56 56) u120 120),Z1182⟩⟩,⟨⟨(R u79 Z328 79),(R u96 (R u94 Z1528 94) 96),(R Z2751 u125 125),(R u79 Z328 79)⟩,⟨Z579,(R u98 Z1949 98),(R u63 Z3236 63),Z579⟩,⟨(R u18 Z972 18),Z2229,Z3724,(R u18 Z972 18)⟩,⟨(R Z1260 u17 17),Z2377,Z3950,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u94 (R u82 Z1331 82) 94),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u1 Z420 1),Z1746,Z2947,(R u1 Z420 1)⟩,⟨(R u79 Z658 79),Z2065,Z3412,(R u79 Z658 79)⟩,⟨Z1064,Z2267,Z3799,Z1064⟩⟩,⟨⟨Z175,(R (R Z1393 u95 95) u123 123),(R u119 Z2621 119),Z4130⟩,⟨(R Z509 u66 66),(R u98 Z1827 98),Z2997,(R Z509 u66 66)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2117,Z3574,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1141,(R Z2324 u111 111),Z3883,Z1141⟩⟩,⟨⟨Z261,Z1444,(R (R Z2699 u114 114) u120 120),(R (R Z4162 u56 56) u120 120)⟩,⟨Z547,Z1898,(R (R Z3119 u123 123) u128 128),Z547⟩,⟨Z936,(R Z2196 u59 59),Z3682,Z936⟩,⟨Z1211,Z2359,Z3923,Z1211⟩⟩,⟨⟨(R u79 Z340 79),(R u96 (R u94 Z1538 94) 96),Z2787,(R u79 Z340 79)⟩,⟨(R Z612 u80 80),(R (R u39 Z1979 39) u55 55),(R u63 Z3267 63),(R Z612 u80 80)⟩,⟨(R u82 Z998 82),Z2240,Z3737,(R u82 Z998 82)⟩,⟨Z1273,Z2381,Z3956,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1344,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4114⟩,⟨(R u65 Z440 65),(R u39 Z1765 39),(R (R Z2960 u123 123) u125 125),(R u65 Z440 65)⟩,⟨Z664,Z2077,Z3456,Z664⟩,⟨(R Z1074 u81 81),Z2272,Z3835,(R Z1074 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),Z1404,(R u119 Z2633 119),Z4136⟩,⟨Z515,(R u98 Z1839 98),(R Z3015 u114 114),Z515⟩,⟨Z790,(R u98 Z2145 98),Z3579,Z790⟩,⟨(R Z1155 u55 55),Z2329,Z3895,(R Z1155 u55 55)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1470 u30 30) u61 61),(R (R Z2722 u55 55) u61 61),Z4166⟩,⟨Z554,(R u34 Z1906 34),Z3191,Z554⟩,⟨Z952,(R Z2218 u111 111),Z3688,Z952⟩,⟨(R u96 Z1225 96),Z2364,Z3931,(R u96 Z1225 96)⟩⟩,⟨⟨Z377,(R u96 (R u94 Z1542 94) 96),(R u127 (R u119 Z2843 119) 127),Z377⟩,⟨(R Z617 u80 80),Z2011,Z3325,(R Z617 u80 80)⟩,⟨(R u82 Z1009 82),Z2252,Z3756,(R u82 Z1009 82)⟩,⟨(R Z1282 u81 81),(R u63 Z2394 63),Z3960,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1366 u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u65 Z449 65),(R (R Z1795 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),(R u65 Z449 65)⟩,⟨(R Z695 u30 30),Z2096,Z3496,(R Z695 u30 30)⟩,⟨(R u82 Z1103 82),Z2283,Z3861,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1427 96),Z2647,Z4153⟩,⟨Z522,(R u39 Z1854 39),Z3088,Z522⟩,⟨(R u82 Z906 82),(R u98 Z2157 98),Z3595,(R u82 Z906 82)⟩,⟨(R u119 Z1165 119),Z2336,Z3908,(R u119 Z1165 119)⟩⟩,⟨⟨(R u39 Z307 39),(R u94 Z1479 94),(R u119 Z2729 119),(R u39 Z307 39)⟩,⟨Z558,(R u98 Z1942 98),(R (R Z3202 u30 30) u61 61),Z558⟩,⟨(R Z964 u81 81),(R (R Z2222 u111 111) u123 123),Z3718,(R Z964 u81 81)⟩,⟨Z1242,Z2369,Z3937,Z1242⟩⟩,⟨⟨Z386,(R u63 Z1571 63),Z2912,Z386⟩,⟨Z637,(R u39 Z2018 39),Z3333,Z637⟩,⟨Z1025,Z2256,Z3761,Z1025⟩,⟨Z1288,Z2450,Z4041,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z2472,Z4055⟩,⟨(R Z404 u80 80),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),(R Z404 u80 80)⟩,⟨(R u79 Z648 79),(R (R Z2061 u103 103) u120 120),Z3349,(R u79 Z648 79)⟩,⟨Z1039,Z2262,Z3774,Z1039⟩⟩,⟨⟨Z146,(R (R Z1389 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z4127⟩,⟨Z471,(R u34 Z1811 34),Z2992,Z471⟩,⟨(R u79 Z761 79),(R Z2112 u97 97),Z3543,(R u79 Z761 79)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2307,Z3880,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1437 96),Z2682,(R (R Z4158 u56 56) u120 120)⟩,⟨(R u79 Z544 79),Z1886,Z3113,(R u79 Z544 79)⟩,⟨Z922,(R Z2191 u59 59),Z3639,Z922⟩,⟨Z1185,Z2356,Z3916,Z1185⟩⟩,⟨⟨(R u79 Z331 79),(R u96 (R u94 Z1529 94) 96),Z2753,(R u79 Z331 79)⟩,⟨Z588,(R u39 Z1959 39),(R u63 Z3246 63),Z588⟩,⟨(R u18 Z983 18),Z2230,Z3725,(R u18 Z983 18)⟩,⟨Z1262,Z2378,Z3951,Z1262⟩⟩⟩,⟨⟨⟨Z88,(R u94 (R u82 Z1332 82) 94),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4062⟩,⟨(R u1 Z423 1),(R u39 Z1751 39),Z2948,(R u1 Z423 1)⟩,⟨(R u79 Z659 79),Z2067,Z3432,(R u79 Z659 79)⟩,⟨Z1069,Z2268,Z3803,Z1069⟩⟩,⟨⟨Z186,Z1394,Z2623,Z4131⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),Z2998,(R Z510 u66 66)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z2122 34),Z3575,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1151 u55 55),(R (R Z2325 u111 111) u125 125),Z3884,(R Z1151 u55 55)⟩⟩,⟨⟨Z276,Z1447,Z2700,(R (R Z4163 u56 56) u120 120)⟩,⟨Z548,(R (R Z1900 u97 97) u103 103),(R (R Z3120 u123 123) u128 128),Z548⟩,⟨Z937,Z2200,Z3683,Z937⟩,⟨(R u96 Z1213 96),Z2361,Z3924,(R u96 Z1213 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u96 (R u94 Z1539 94) 96),Z2788,(R u79 Z343 79)⟩,⟨(R Z613 u80 80),(R (R u39 Z1982 39) u55 55),(R u63 Z3270 63),(R Z613 u80 80)⟩,⟨(R u82 Z1000 82),Z2242,Z3738,(R u82 Z1000 82)⟩,⟨Z1274,(R u63 Z2385 63),(R (R Z3957 u56 56) u120 120),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1355,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4115⟩,⟨(R u65 Z443 65),Z1780,(R (R Z2961 u123 123) u125 125),(R u65 Z443 65)⟩,⟨Z669,(R Z2089 u33 33),Z3458,Z669⟩,⟨Z1076,Z2273,Z3837,Z1076⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1421 96),Z2636,(R (R Z4137 u56 56) u120 120)⟩,⟨Z516,(R u98 Z1840 98),(R Z3016 u114 114),Z516⟩,⟨Z792,(R u98 Z2148 98),Z3591,Z792⟩,⟨Z1158,Z2331,Z3896,Z1158⟩⟩,⟨⟨Z300,(R (R Z1471 u30 30) u61 61),(R (R Z2724 u55 55) u61 61),Z4167⟩,⟨(R u79 Z555 79),(R u34 Z1917 34),(R Z3198 u61 61),(R u79 Z555 79)⟩,⟨Z960,(R (R Z2219 u111 111) u123 123),Z3704,Z960⟩,⟨(R Z1231 u120 120),Z2365,Z3934,(R Z1231 u120 120)⟩⟩,⟨⟨Z378,(R u94 Z1551 94),(R u127 (R u119 Z2847 119) 127),Z378⟩,⟨Z618,(R u39 Z2013 39),Z3327,Z618⟩,⟨(R u82 Z1010 82),Z2253,Z3758,(R u82 Z1010 82)⟩,⟨(R Z1283 u81 81),(R u63 (R u39 Z2396 39) 63),Z4017,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1367 u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4121⟩,⟨(R u65 Z450 65),(R (R Z1798 u97 97) u103 103),Z2965,(R u65 Z450 65)⟩,⟨(R u94 Z703 94),Z2102,Z3538,(R u94 Z703 94)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2297 u61 61),Z3866,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u65 Z225 65),Z1428,Z2655,(R (R Z4154 u56 56) u120 120)⟩,⟨Z528,(R u39 Z1855 39),Z3091,Z528⟩,⟨(R u82 Z907 82),(R u98 Z2158 98),Z3596,(R u82 Z907 82)⟩,⟨(R u119 Z1171 119),Z2339,Z3909,(R u119 Z1171 119)⟩⟩,⟨⟨(R u39 Z310 39),(R u94 Z1481 94),Z2732,(R u39 Z310 39)⟩,⟨Z562,(R u98 Z1943 98),(R u94 Z3222 94),Z562⟩,⟨(R Z966 u81 81),Z2223,Z3719,(R Z966 u81 81)⟩,⟨Z1247,Z2370,Z3938,Z1247⟩⟩,⟨⟨Z389,(R u96 (R u94 Z1643 94) 96),Z2922,Z389⟩,⟨Z638,(R u39 Z2020 39),Z3335,Z638⟩,⟨Z1027,Z2257,Z3762,Z1027⟩,⟨(R u18 Z1297 18),Z2456,Z4044,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 (R u82 Z1325 82) 94),(R (R Z2482 u111 111) u128 128),Z4056⟩,⟨(R Z405 u80 80),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),(R Z405 u80 80)⟩,⟨(R u79 Z656 79),(R (R Z2062 u103 103) u120 120),Z3392,(R u79 Z656 79)⟩,⟨Z1043,Z2265,Z3787,Z1043⟩⟩,⟨⟨Z159,(R (R Z1390 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z4128⟩,⟨Z472,(R u34 Z1813 34),Z2994,Z472⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z2114 u97 97),Z3553,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1129,Z2309,Z3881,Z1129⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1438 96),Z2693,Z4160⟩,⟨(R u79 Z545 79),Z1887,Z3117,(R u79 Z545 79)⟩,⟨Z934,(R Z2193 u59 59),Z3641,Z934⟩,⟨Z1188,Z2357,Z3917,Z1188⟩⟩,⟨⟨Z332,(R u96 (R u94 Z1530 94) 96),Z2761,Z332⟩,⟨Z590,(R u39 Z1962 39),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z590⟩,⟨(R u18 Z985 18),Z2233,Z3733,(R u18 Z985 18)⟩,⟨Z1265,Z2379,Z3952,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1341,Z2488,Z4063⟩,⟨(R u65 Z434 65),(R u39 Z1763 39),Z2958,(R u65 Z434 65)⟩,⟨(R u79 Z660 79),Z2068,Z3437,(R u79 Z660 79)⟩,⟨(R Z1070 u81 81),Z2269,Z3806,(R Z1070 u81 81)⟩⟩,⟨⟨Z187,Z1397,(R u119 Z2627 119),Z4132⟩,⟨(R Z511 u66 66),(R u98 Z1837 98),Z3003,(R Z511 u66 66)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z2134 34),Z3577,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1153 u55 55),(R (R Z2326 u111 111) u125 125),Z3885,(R Z1153 u55 55)⟩⟩,⟨⟨Z282,Z1464,Z2710,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u79 Z550 79),(R (R Z1901 u97 97) u103 103),(R (R Z3122 u123 123) u128 128),(R u79 Z550 79)⟩,⟨Z948,Z2205,Z3684,Z948⟩,⟨(R u96 Z1216 96),Z2362,Z3929,(R u96 Z1216 96)⟩⟩,⟨⟨(R Z349 u103 103),(R u96 (R u94 Z1540 94) 96),(R (R Z2802 u114 114) u120 120),(R Z349 u103 103)⟩,⟨(R Z614 u80 80),(R (R u39 Z1983 39) u55 55),Z3317,(R Z614 u80 80)⟩,⟨(R u82 Z1007 82),Z2249,Z3739,(R u82 Z1007 82)⟩,⟨Z1277,(R u63 Z2388 63),Z3958,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1363 u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4118⟩,⟨(R u65 Z446 65),Z1792,(R Z2962 u123 123),(R u65 Z446 65)⟩,⟨Z671,Z2091,Z3488,Z671⟩,⟨(R u18 Z1083 18),Z2274,Z3858,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1425 96),(R u119 Z2639 119),Z4139⟩,⟨Z520,Z1850,(R Z3017 u114 114),Z520⟩,⟨Z795,(R u98 Z2151 98),Z3593,Z795⟩,⟨Z1161,Z2332,Z3902,Z1161⟩⟩,⟨⟨(R u39 Z304 39),(R Z1473 u61 61),(R (R Z2726 u55 55) u61 61),(R u39 Z304 39)⟩,⟨(R u79 Z556 79),(R u98 Z1932 98),(R (R Z3200 u30 30) u61 61),(R u79 Z556 79)⟩,⟨Z961,(R Z2220 u123 123),Z3707,Z961⟩,⟨Z1235,Z2367,Z3935,Z1235⟩⟩,⟨⟨Z383,(R u63 Z1566 63),(R u127 (R u119 Z2850 119) 127),Z383⟩,⟨Z627,(R u39 Z2015 39),Z3328,Z627⟩,⟨(R u82 Z1011 82),Z2254,Z3759,(R u82 Z1011 82)⟩,⟨(R Z1285 u81 81),(R u63 (R u39 Z2399 39) 63),(R (R Z4030 u56 56) u120 120),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1370,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4122⟩,⟨(R u65 Z452 65),Z1799,Z2966,(R u65 Z452 65)⟩,⟨Z704,Z2103,Z3539,Z704⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2299 u61 61),Z3873,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u65 Z231 65),Z1429,Z2656,Z4155⟩,⟨Z532,(R u39 Z1866 39),(R Z3093 u59 59),Z532⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3613,(R u82 Z910 82)⟩,⟨(R u119 Z1174 119),Z2345,Z3912,(R u119 Z1174 119)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1499 u95 95) u125 125),(R u119 Z2738 119),(R u39 Z316 39)⟩,⟨Z565,(R u98 Z1944 98),(R u94 Z3223 94),Z565⟩,⟨(R Z967 u81 81),Z2224,Z3721,(R Z967 u81 81)⟩,⟨Z1248,Z2371,Z3939,Z1248⟩⟩,⟨⟨(R Z400 u80 80),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2932,(R Z400 u80 80)⟩,⟨(R u79 Z645 79),Z2052,Z3337,(R u79 Z645 79)⟩,⟨Z1032,Z2258,Z3763,Z1032⟩,⟨(R u18 Z1303 18),Z2458,(R (R Z4046 u56 56) u120 120),(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4059⟩,⟨Z406,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2946,Z406⟩,⟨(R u79 Z657 79),Z2064,Z3399,(R u79 Z657 79)⟩,⟨Z1063,Z2266,Z3789,Z1063⟩⟩,⟨⟨Z173,(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R (R Z4129 u56 56) u120 120)⟩,⟨(R Z484 u2 2),(R u98 Z1826 98),Z2995,(R Z484 u2 2)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z2115 u97 97),Z3560,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1130,(R (R Z2323 u111 111) u125 125),Z3882,Z1130⟩⟩,⟨⟨Z249,(R u96 Z1439 96),(R (R Z2696 u114 114) u120 120),Z4161⟩,⟨Z546,Z1888,(R (R Z3118 u123 123) u128 128),Z546⟩,⟨Z935,(R Z2195 u59 59),Z3680,Z935⟩,⟨(R u96 Z1210 96),Z2358,Z3918,(R u96 Z1210 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u94 Z1535 94),Z2762,(R u79 Z334 79)⟩,⟨Z611,(R u39 Z1965 39),(R u63 Z3265 63),Z611⟩,⟨(R u82 Z997 82),Z2239,Z3735,(R u82 Z997 82)⟩,⟨Z1268,Z2380,Z3955,Z1268⟩⟩⟩,⟨⟨⟨Z113,Z1343,Z2499,Z4064⟩,⟨(R u65 Z437 65),(R u39 Z1764 39),(R (R Z2959 u123 123) u125 125),(R u65 Z437 65)⟩,⟨Z663,Z2076,Z3452,Z663⟩,⟨(R Z1072 u81 81),Z2271,Z3830,(R Z1072 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),Z1402,(R u119 Z2632 119),Z4135⟩,⟨Z512,(R u98 Z1838 98),Z3004,Z512⟩,⟨Z788,Z2140,Z3578,Z788⟩,⟨(R Z1154 u55 55),(R (R Z2328 u111 111) u125 125),Z3886,(R Z1154 u55 55)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1469 u30 30) u61 61),(R (R Z2721 u55 55) u61 61),Z4165⟩,⟨(R u79 Z551 79),Z1905,(R Z3123 u128 128),(R u79 Z551 79)⟩,⟨Z951,(R (R Z2217 u111 111) u123 123),Z3686,Z951⟩,⟨(R u96 Z1222 96),Z2363,Z3930,(R u96 Z1222 96)⟩⟩,⟨⟨Z372,(R u96 (R u94 Z1541 94) 96),(R (R Z2805 u114 114) u120 120),Z372⟩,⟨(R Z616 u80 80),(R (R u39 Z1984 39) u55 55),Z3318,(R Z616 u80 80)⟩,⟨(R u82 Z1008 82),Z2250,Z3741,(R u82 Z1008 82)⟩,⟨Z1280,(R u63 (R u39 Z2390 39) 63),Z3959,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1364 u59 59),Z2525,Z4119⟩,⟨(R u65 Z447 65),(R (R Z1794 u97 97) u103 103),(R Z2963 u125 125),(R u65 Z447 65)⟩,⟨(R Z694 u30 30),Z2093,Z3495,(R Z694 u30 30)⟩,⟨(R u18 Z1089 18),Z2275,Z3860,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1426 96),(R Z2644 u123 123),Z4140⟩,⟨Z521,Z1852,Z3071,Z521⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2154 98),Z3594,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u119 Z1162 119),Z2333,Z3907,(R u119 Z1162 119)⟩⟩,⟨⟨Z306,(R u94 Z1478 94),(R u119 Z2727 119),Z306⟩,⟨(R u79 Z557 79),(R u98 Z1936 98),(R (R Z3201 u30 30) u61 61),(R u79 Z557 79)⟩,⟨Z963,(R (R Z2221 u111 111) u123 123),Z3716,Z963⟩,⟨Z1236,Z2368,(R (R Z3936 u56 56) u120 120),Z1236⟩⟩,⟨⟨Z385,(R u63 Z1568 63),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z385⟩,⟨Z628,(R u39 Z2016 39),Z3331,Z628⟩,⟨Z1023,Z2255,Z3760,Z1023⟩,⟨(R Z1286 u81 81),Z2435,Z4040,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1375,Z2594,Z4123⟩,⟨Z455,(R u34 Z1800 34),Z2977,Z455⟩,⟨(R u94 Z716 94),Z2106,Z3540,(R u94 Z716 94)⟩,⟨(R u82 Z1114 82),(R Z2300 u61 61),Z3874,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1432 96),(R (R Z2673 u50 50) u56 56),Z4156⟩,⟨(R u79 Z539 79),(R u39 Z1867 39),(R Z3094 u59 59),(R u79 Z539 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2161 98),Z3620,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1176 u95 95),Z2348,Z3913,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 Z319 39),(R u96 (R u94 Z1527 94) 96),Z2745,(R u39 Z319 39)⟩,⟨Z567,(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),Z567⟩,⟨Z970,Z2227,Z3722,Z970⟩,⟨(R Z1259 u17 17),Z2376,Z3945,(R Z1259 u17 17)⟩⟩,⟨⟨(R Z401 u80 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2933 u59 59) u61 61),(R Z401 u80 80)⟩,⟨(R u79 Z646 79),Z2055,Z3339,(R u79 Z646 79)⟩,⟨Z1037,Z2259,Z3765,Z1037⟩,⟨(R u82 Z1316 82),Z2459,Z4048,(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
