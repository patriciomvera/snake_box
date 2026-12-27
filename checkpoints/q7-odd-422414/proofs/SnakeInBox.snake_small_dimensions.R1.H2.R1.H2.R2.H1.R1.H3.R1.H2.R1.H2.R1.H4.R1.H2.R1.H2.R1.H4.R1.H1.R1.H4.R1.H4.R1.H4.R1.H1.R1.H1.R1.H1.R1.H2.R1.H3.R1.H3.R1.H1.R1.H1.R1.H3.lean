import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2082594 : Store4 := (node (node (node (node (node (lf 286739) (lf 92487031319405306755432466) (lf 57731273252903) (lf 9664225296)) (node (lf 3154370575) (lf 102816283967642) (lf 112434676543674628493180980) (lf 102266258800686)) (node (lf 7969822190145161576596) (lf 5973286921) (lf 3391773) (lf 16912449632)) (node (lf 12282290311) (lf 16443482325) (lf 3162451) (lf 12282290311))) (node (node (lf 2617434119) (lf 1499191) (lf 15638257865) (lf 10201096216)) (node (lf 7674638256168252850312) (lf 105565801365660) (lf 136905641107641) (lf 12214599734)) (node (lf 12550627475) (lf 6241787981) (lf 3162411) (lf 12550627475)) (node (lf 1400875) (lf 53332287332377) (lf 3490145) (lf 1400875))) (node (node (lf 1812045835) (lf 35737953558553) (lf 1941613) (lf 10469687324)) (node (lf 12013756563) (lf 1597507) (lf 139104664527037) (lf 12885450816)) (node (lf 8117288054694580748428) (lf 183623811121166) (lf 3473719) (lf 8117288054694580748428)) (node (lf 1433647) (lf 1728667) (lf 3342697) (lf 1433647))) (node (node (lf 86321394720907) (lf 16711622809) (lf 64329148424243) (lf 827422)) (node (lf 47832447049751) (lf 1745101) (lf 3482023) (lf 16241279043)) (node (lf 105563922071704) (lf 12470512451469814947906) (lf 3547567) (lf 105563922071704)) (node (lf 26941189365777) (lf 139103053652125) (lf 3219847) (lf 26941189365777)))) (node (node (node (lf 1597575) (lf 133603213598867) (lf 1612345298024710182) (lf 9664503824)) (node (lf 95667109314694) (lf 68723839311931) (lf 139104933028053) (lf 11677646894)) (node (lf 1269787) (lf 13490512009) (lf 3440927) (lf 133056342933606)) (node (lf 127005875364007) (lf 48934106488855) (lf 3359063) (lf 127005875364007))) (node (node (lf 13355786375) (lf 1396146674501828630) (lf 16712016073) (lf 126454038577176)) (node (lf 3422724115) (lf 1581121) (lf 136904768684216) (lf 136351656640566)) (node (lf 33537051025429) (lf 14027432139) (lf 3408175) (lf 33537051025429)) (node (lf 102816082649227) (lf 103972048106303450790821912) (lf 3260771) (lf 102816082649227))) (node (node (lf 2885902347) (lf 66524816023605) (lf 16980484301) (lf 133051376877596)) (node (lf 116558702747794) (lf 811075) (lf 139104597409980) (lf 12885729344)) (node (lf 8117414157133615890572) (lf 5436448785) (lf 3211577) (lf 8117414157133615890572)) (node (lf 1360113478899417102) (lf 68725987057749) (lf 3482023) (lf 1360113478899417102))) (node (node (lf 112160656171146) (lf 4094124059) (lf 134706483585203) (lf 16912449566)) (node (lf 100615582834823) (lf 6912925767) (lf 3211529) (lf 16912449603)) (node (lf 417827) (lf 1089987672217763986) (lf 3260741) (lf 417827)) (node (lf 11879702673) (lf 193520556802136) (lf 3375485) (lf 11879702673)))) (node (node (node (lf 106662426919046) (lf 3825639475) (lf 127558852821158) (lf 138548129792016)) (node (lf 10035389090457605750792) (lf 35738221912093) (lf 138555110105300) (lf 133052584837166)) (node (lf 32437673615379) (lf 15638143177) (lf 3178789) (lf 138554706460786)) (node (lf 1515687) (lf 1540278906820018198) (lf 3539287) (lf 1515687))) (node (node (lf 11208417415) (lf 100617327796375) (lf 15906660555) (lf 10469228572)) (node (lf 3422773267) (lf 175926223011888) (lf 207816020082746) (lf 13087752250)) (node (lf 10478164998020038606860) (lf 15906611405) (lf 3522863) (lf 10478164998020038606860)) (node (lf 102266259726474) (lf 136354006204616) (lf 3408231) (lf 102266259726474))) (node (node (lf 11476770955) (lf 106115288719513) (lf 15906513073) (lf 11677319198)) (node (lf 30238650343447) (lf 1859779) (lf 3187075) (lf 138551351017536)) (node (lf 157232243359758) (lf 53331750395921) (lf 3277117) (lf 157232243359758)) (node (lf 792729753094504590) (lf 68725987057693) (lf 3252619) (lf 792729753094504590))) (node (node (lf 2080514063) (lf 11584825526706189451290) (lf 134156727763122) (lf 12885426211)) (node (lf 10330573028832560988180) (lf 127007083520135) (lf 3490065) (lf 15435874390)) (node (lf 30239724199943) (lf 7852499029) (lf 3342663) (lf 30239724199943)) (node (lf 12953460881) (lf 13060808269526108487714) (lf 83572547584016) (lf 12953460881)))) (node (node (node (lf 4764803079) (lf 7852204085) (lf 1908841) (lf 95667712540696)) (node (lf 114910844559501) (lf 106115557187741) (lf 1693419988130136120) (lf 105565330604086)) (node (lf 10537361555) (lf 1486229663507824650) (lf 3309861) (lf 10537361555)) (node (lf 1908913) (lf 66526963769431) (lf 3318163) (lf 1908913))) (node (node (lf 84122371432583) (lf 100617260679318) (lf 15839543498) (lf 102265050841116)) (node (lf 12013707411) (lf 106115490054320) (lf 8389369917) (lf 126456320278586)) (node (lf 103914386186389) (lf 5436432455) (lf 3326259) (lf 103914386186389)) (node (lf 3288702989) (lf 1810587) (lf 3539303) (lf 3288702989))) (node (node (lf 11476885643) (lf 136901614297241) (lf 15570960560) (lf 548894)) (node (lf 47830836371475) (lf 1679555) (lf 3293443) (lf 1597536)) (node (lf 106113677893785) (lf 1728595) (lf 3440961) (lf 106113677893785)) (node (lf 96768768655502) (lf 16980353229) (lf 3473785) (lf 96768768655502))) (node (node (lf 3154239499) (lf 102816351084699) (lf 66528306159701) (lf 16241279011)) (node (lf 119307817394327) (lf 5973286983) (lf 3522841) (lf 827488)) (node (lf 10847144912192639614982) (lf 16443416787) (lf 3440975) (lf 10847144912192639614982)) (node (lf 1466419) (lf 860261) (lf 95667175669776) (lf 1466419))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 1612345848116297798) (lf 13087408144)) (node (lf 96216999387275) (lf 1548349) (lf 139104933028083) (lf 105564793733166)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 3522845) (lf 16241279077)) (node (lf 15503646887) (lf 14832803989) (lf 3277139) (lf 15503646887))) (node (node (lf 4764917767) (lf 31339772796951) (lf 1908967) (lf 13087473688)) (node (lf 7674638256168252833928) (lf 138551351550138) (lf 136905574121688) (lf 12214640694)) (node (lf 12550627467) (lf 7315529805) (lf 3309867) (lf 12550627467)) (node (lf 32438747504683) (lf 66526963769417) (lf 3514795) (lf 32438747504683))) (node (node (lf 1812062219) (lf 66524816023607) (lf 1639370194458083372) (lf 10469769244)) (node (lf 14161436819) (lf 581699) (lf 139104664395965) (lf 13087801408)) (node (lf 8117414157133615939732) (lf 183623408467982) (lf 3506487) (lf 8117414157133615939732)) (node (lf 26941189316623) (lf 1663131) (lf 3244397) (lf 26941189316623))) (node (node (lf 112710479093899) (lf 1531963) (lf 7718199347) (lf 15435874334)) (node (lf 47832446984199) (lf 116561924391106) (lf 3514795) (lf 16241942642)) (node (lf 105563922071696) (lf 12470512450370236071954) (lf 3178821) (lf 105563922071696)) (node (lf 35737416622097) (lf 1135028616360984732) (lf 3277179) (lf 35737416622097)))) (node (node (node (lf 1204363) (lf 102266796662930) (lf 128108608643239) (lf 126453501706256)) (node (lf 1187857) (lf 33539064438813) (lf 138555110105330) (lf 11677728814)) (node (lf 17044376608787) (lf 14564335817) (lf 3473695) (lf 136354877866086)) (node (lf 127005338427527) (lf 1540279456911474758) (lf 3424599) (lf 127005338427527))) (node (node (lf 10134610055) (lf 1396146674501730326) (lf 2040041) (lf 133051108442136)) (node (lf 1812127763) (lf 35738222010417) (lf 1024115) (lf 138550679928886)) (node (lf 51129237069837) (lf 14832771277) (lf 3440943) (lf 51129237069837)) (node (lf 12550791339) (lf 103972048137830297449857048) (lf 3309923) (lf 12550791339))) (node (node (lf 5033385995) (lf 66524816023577) (lf 16980484301) (lf 136349911810076)) (node (lf 1237015) (lf 1630403) (lf 139104597278908) (lf 126456722931776)) (node (lf 17044242358287) (lf 6510223433) (lf 3277113) (lf 17044242358287)) (node (lf 1360113478899384334) (lf 53332555767837) (lf 3277173) (lf 1360113478899384334))) (node (node (lf 1171471) (lf 3959840811) (lf 133605898215603) (lf 11677319203)) (node (lf 83573018345606) (lf 5839052807) (lf 3260681) (lf 16913031292)) (node (lf 811043) (lf 1744981) (lf 3293509) (lf 811043)) (node (lf 1450159) (lf 193520556802128) (lf 3391869) (lf 1450159)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 114908697059469) (lf 68723839311917) (lf 2039929) (lf 136351119769646)) (node (lf 32437673615371) (lf 14564270217) (lf 3195173) (lf 138555109113976)) (node (lf 1368201) (lf 1777753) (lf 3211609) (lf 1368201))) (node (node (lf 13355901063) (lf 101167352135846) (lf 15906660523) (lf 10469269532)) (node (lf 5570256915) (lf 175926222979120) (lf 2072701) (lf 12482953274)) (node (lf 103914654638235) (lf 14832738445) (lf 3162419) (lf 103914654638235)) (node (lf 3288703019) (lf 119311240331416) (lf 3424615) (lf 3288703019))) (node (node (lf 10403045515) (lf 136902151184567) (lf 15839592656) (lf 12214255646)) (node (lf 47830836387863) (lf 696397) (lf 3227907) (lf 704579)) (node (lf 157232243326990) (lf 14027432081) (lf 3350935) (lf 157232243326990)) (node (lf 96768768688294) (lf 12839492372788570325020) (lf 3375481) (lf 96768768688294))) (node (node (lf 3154255887) (lf 103916399648939) (lf 133605831098546) (lf 1597475)) (node (lf 10330573028832560988168) (lf 109964519030918) (lf 3391763) (lf 16241279062)) (node (lf 56628540203047) (lf 6241820693) (lf 3162443) (lf 56628540203047)) (node (lf 1581233) (lf 16309346531) (lf 85771570872336) (lf 1581233)))) (node (node (node (lf 1543626759) (lf 4094074901) (lf 1621353597059760200) (lf 100065759117336)) (node (lf 6493974569610265067656) (lf 139101174472891) (lf 13872496542763149099064) (lf 12214362166)) (node (lf 102814874558603) (lf 1679563) (lf 3326245) (lf 102814874558603)) (node (lf 1908921) (lf 53332287348761) (lf 3375457) (lf 1908921))) (node (node (lf 10268844169) (lf 1515577) (lf 15839543466) (lf 105563585773596)) (node (lf 10403111059) (lf 106115490054304) (lf 68727329235005) (lf 133053390143546)) (node (lf 121508719763613) (lf 5436399631) (lf 3359031) (lf 121508719763613)) (node (lf 7315267629) (lf 14832787659) (lf 3178857) (lf 7315267629))) (node (node (lf 13624500363) (lf 12953526425) (lf 1990771) (lf 1597470)) (node (lf 47832446984211) (lf 1745091) (lf 3326211) (lf 1597541)) (node (lf 106113677893777) (lf 63227757764691) (lf 3473729) (lf 106113677893777)) (node (lf 96218677297294) (lf 14832738461) (lf 3506553) (lf 96218677297294))) (node (node (lf 25840603750407) (lf 103366643826858) (lf 68727597867093) (lf 16643981347)) (node (lf 119307280490633) (lf 7047028807) (lf 3162395) (lf 15435874400)) (node (lf 12282355879) (lf 14832836821) (lf 3457359) (lf 12282355879)) (node (lf 32439284441139) (lf 893029) (lf 100065222246416) (lf 32439284441139))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 1612345848116297766) (lf 9664380944)) (node (lf 96216999387271) (lf 35738222026805) (lf 136905641320661) (lf 11677491246)) (node (lf 7969822190145161576584) (lf 14564270279) (lf 3359007) (lf 16643981413)) (node (lf 15503515783) (lf 16443416725) (lf 3293523) (lf 15503515783))) (node (node (lf 10134560903) (lf 31339772698647) (lf 136904835915977) (lf 10201251864)) (node (lf 1204243) (lf 138551150198940) (lf 136905574121656) (lf 126456051843126)) (node (lf 837755303000948874) (lf 5436448781) (lf 3375405) (lf 837755303000948874)) (node (lf 32438747488267) (lf 53332287234073) (lf 3539297) (lf 32438747488267))) (node (node (lf 2885804043) (lf 66524279136281) (lf 2072813) (lf 10469810204)) (node (lf 86321931657363) (lf 614467) (lf 139104127525053) (lf 12885606464)) (node (lf 8117414157133615939724) (lf 1712209) (lf 3522871) (lf 8117414157133615939724)) (node (lf 11142049619144025096206) (lf 120960373571738) (lf 3309933) (lf 11142049619144025096206))) (node (node (lf 112710479126669) (lf 4094124083) (lf 134706483716307) (lf 16241279006)) (node (lf 84023517438318590189256710) (lf 1630279) (lf 3547567) (lf 16643981379)) (node (lf 319523) (lf 16309199059) (lf 3195205) (lf 319523)) (node (lf 35737416605713) (lf 53332555800657) (lf 3309947) (lf 35737416605713)))) (node (node (node (lf 1597579) (lf 133053122240658) (lf 127008828350631) (lf 133050571571216)) (node (lf 10035389073414974177288) (lf 35738221977629) (lf 136355885498580) (lf 11677769774)) (node (lf 17044376608779) (lf 15638077641) (lf 3490079) (lf 138553901154406)) (node (lf 127005875298439) (lf 1540279456911474710) (lf 3473751) (lf 127005875298439))) (node (node (lf 11208351879) (lf 1396146124410372118) (lf 1908937) (lf 136349643374616)) (node (lf 3422740499) (lf 1441187618913452080) (lf 1024059) (lf 105565599039546)) (node (lf 51131384569883) (lf 15906513101) (lf 3457327) (lf 51131384569883)) (node (lf 11745452171) (lf 136903762026649) (lf 3342691) (lf 11745452171))) (node (node (lf 5033517067) (lf 11511308765289750364184) (lf 15906709713) (lf 138548935098396)) (node (lf 17044108140563) (lf 1663171) (lf 139104060407996) (lf 133053792796736)) (node (lf 1288046537603203086) (lf 5436416017) (lf 3391803) (lf 1288046537603203086)) (node (lf 1360112928808026126) (lf 68725987057741) (lf 3309941) (lf 1360112928808026126))) (node (node (lf 1140973575) (lf 3959840795) (lf 134156727894226) (lf 12214255651)) (node (lf 100065692762246) (lf 6912794631) (lf 3326217) (lf 786518)) (node (lf 1315106070263595042) (lf 5973385299) (lf 3342661) (lf 1315106070263595042)) (node (lf 12953460911) (lf 193520556769360) (lf 3416479) (lf 12953460911)))) (node (node (node (lf 1006706695) (lf 7852171315) (lf 127558852591782) (lf 10200793112)) (node (lf 114909770817679) (lf 68723839311901) (lf 1693419988130267224) (lf 138550143057966)) (node (lf 10404224881745549475850) (lf 8560262142083443769480) (lf 3227941) (lf 10404224881745549475850)) (node (lf 1908903) (lf 53332287348821) (lf 3244381) (lf 1908903))) (node (node (lf 13356032135) (lf 101167352135830) (lf 15906463915) (lf 95667980976156)) (node (lf 5570453523) (lf 106115557171361) (lf 8389566557) (lf 12483035194)) (node (lf 121506840682651) (lf 15906480269) (lf 3277107) (lf 121506840682651)) (node (lf 4094009387) (lf 1810643) (lf 3457383) (lf 4094009387))) (node (node (lf 11476787339) (lf 12416639129) (lf 15839592624) (lf 12482723870)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 3260675) (lf 1597526)) (node (lf 1288046537603203086) (lf 14027399313) (lf 3375425) (lf 1288046537603203086)) (node (lf 792729753094504590) (lf 16980353237) (lf 3424633) (lf 792729753094504590))) (node (node (lf 25840603750411) (lf 103916399648923) (lf 2007157) (lf 704547)) (node (lf 119307280507029) (lf 1646665) (lf 3293463) (lf 16643981398)) (node (lf 10846928735012479320070) (lf 7852433429) (lf 3342667) (lf 10846928735012479320070)) (node (lf 1450129) (lf 133056343859394) (lf 9663922192) (lf 1450129)))) (node (node (node (lf 2617368583) (lf 7852236853) (lf 1621361843598295112) (lf 102264782405656)) (node (lf 7674566190327676371080) (lf 139100906021021) (lf 1693419987324829752) (lf 13087719478)) (node (lf 10537361547) (lf 1663115) (lf 3162407) (lf 10537361547)) (node (lf 1908873) (lf 66526426882073) (lf 3408225) (lf 1908873))) (node (node (lf 1138699) (lf 35737953558581) (lf 15839346858) (lf 10469531676)) (node (lf 12013723795) (lf 106115489988768) (lf 14020088509751603462204) (lf 136351925076026)) (node (lf 121508719730837) (lf 183623811153990) (lf 3408183) (lf 121508719730837)) (node (lf 4094009357) (lf 14832787611) (lf 3211625) (lf 4094009357))) (node (node (lf 7453250302387237781643) (lf 16711688377) (lf 7852679251) (lf 704542)) (node (lf 30238650327047) (lf 1679561) (lf 3350935) (lf 15435874371)) (node (lf 106113677861009) (lf 47834460741651) (lf 3506497) (lf 106113677861009)) (node (lf 1450033) (lf 16980353181) (lf 3539321) (lf 1450033))) (node (node (lf 2080497671) (lf 103366643826842) (lf 68727597867061) (lf 16912449571)) (node (lf 6789122479188201341064) (lf 5436416009) (lf 3244315) (lf 16241279072)) (node (lf 11745419399) (lf 16443449557) (lf 3490127) (lf 11745419399)) (node (lf 32439284424723) (lf 958565) (lf 102264245534736) (lf 32439284424723))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 1612345848116068390) (lf 9664462864)) (node (lf 79174434898054) (lf 35738222026781) (lf 139104664576213) (lf 13087653934)) (node (lf 7969822190145161560200) (lf 15638012103) (lf 3408159) (lf 16912449637)) (node (lf 100617059360903) (lf 48934106587159) (lf 3342675) (lf 100617059360903))) (node (node (lf 11208302727) (lf 1396146674501828646) (lf 16712016103) (lf 10201333784)) (node (lf 1812111379) (lf 138551351550108) (lf 136905573990584) (lf 133053121708086)) (node (lf 1286173) (lf 6241755149) (lf 3359023) (lf 1286173)) (node (lf 10994520700901422022666) (lf 66526963769369) (lf 3162467) (lf 10994520700901422022666))) (node (node (lf 5033287691) (lf 35737953542169) (lf 1941709) (lf 126454307012636)) (node (lf 117108525703317) (lf 680003) (lf 139104597410012) (lf 12885688384)) (node (lf 8117414155484147122316) (lf 6510223437) (lf 3178809) (lf 8117414155484147122316)) (node (lf 1360113478899417126) (lf 1810525) (lf 3285391) (lf 1360113478899417126))) (node (node (lf 112159850864778) (lf 4094124075) (lf 134706483716275) (lf 16643981342)) (node (lf 100615582834835) (lf 5839069255) (lf 3383707) (lf 16644595832)) (node (lf 352291) (lf 16309182611) (lf 3227973) (lf 352291)) (node (lf 12953460911) (lf 1585320401323098192) (lf 3342715) (lf 12953460911)))) (node (node (node (lf 1597587) (lf 133053390676114) (lf 127558852821190) (lf 136349106503696)) (node (lf 10035389090457605750796) (lf 68723839311925) (lf 138554908754132) (lf 126455514972206)) (node (lf 32437673631771) (lf 14027399305) (lf 3522847) (lf 136355683172466)) (node (lf 1450151) (lf 1540279456911376406) (lf 3490135) (lf 1450151))) (node (node (lf 13355835527) (lf 101717107957911) (lf 16712016073) (lf 138548666662936)) (node (lf 5570224147) (lf 175926223011896) (lf 942139) (lf 12482797626)) (node (lf 51131384569869) (lf 14027432077) (lf 3506479) (lf 51131384569869)) (node (lf 12550758539) (lf 136903761928345) (lf 3359079) (lf 12550758539))) (node (node (lf 9597722763) (lf 12953526455) (lf 15906709681) (lf 286750)) (node (lf 17044108140551) (lf 1728707) (lf 3162371) (lf 136352327729216)) (node (lf 157232243359766) (lf 6510223377) (lf 3522875) (lf 157232243359766)) (node (lf 96218744414351) (lf 53332555702301) (lf 3342709) (lf 96218744414351))) (node (node (lf 25840603766799) (lf 3959775259) (lf 134156727894194) (lf 12482723875)) (node (lf 1253401) (lf 98531217821732469624815622) (lf 3457297) (lf 827478)) (node (lf 1368103) (lf 6241820755) (lf 3162439) (lf 1368103)) (node (lf 11879702673) (lf 1859683) (lf 3383707) (lf 11879702673)))) (node (node (node (lf 2617319431) (lf 4094107701) (lf 127008761233574) (lf 10200834072)) (node (lf 114909770817677) (lf 95509714816837451367415836) (lf 1693419988130267192) (lf 102266795671606)) (node (lf 102814874558611) (lf 1663051) (lf 3260709) (lf 102814874558611)) (node (lf 1515697) (lf 53332287348809) (lf 3293533) (lf 1515697))) (node (node (lf 1188989885655097350) (lf 101167352037526) (lf 15235375275) (lf 100066027552796)) (node (lf 82814444134824463330082835) (lf 106115557105825) (lf 8389566525) (lf 12483076154)) (node (lf 86322065875085) (lf 8707854109071898132620) (lf 3309875) (lf 86322065875085)) (node (lf 4094042157) (lf 1810635) (lf 3506535) (lf 4094042157))) (node (node (lf 13624270987) (lf 16711622839) (lf 15839396016) (lf 12885426206)) (node (lf 30238650327059) (lf 1646787) (lf 3285391) (lf 786499)) (node (lf 88521223381137) (lf 114912656949392) (lf 3408193) (lf 88521223381137)) (node (lf 96768768688270) (lf 14832803997) (lf 3449251) (lf 96768768688270))) (node (node (lf 2080497675) (lf 103916399583387) (lf 68727597867123) (lf 786467)) (node (lf 88520954929289) (lf 5436416071) (lf 3490073) (lf 16912449622)) (node (lf 10847144907794593103878) (lf 14564368595) (lf 3359055) (lf 10847144907794593103878)) (node (lf 12953460881) (lf 827491) (lf 9663963152) (lf 12953460881)))) (node (node (node (lf 4764852231) (lf 7852171285) (lf 16712016103) (lf 105563317338136)) (node (lf 7674638247921714299016) (lf 139101174472861) (lf 136905641238745) (lf 12214517814)) (node (lf 12550643867) (lf 6241755211) (lf 3309863) (lf 12550643867)) (node (lf 1044936280432230536) (lf 66526963769429) (lf 3440993) (lf 1044936280432230536))) (node (node (lf 1006739467) (lf 66524279136309) (lf 15168258218) (lf 13087506460)) (node (lf 14161207443) (lf 106115221553312) (lf 139104664527069) (lf 138550948364346)) (node (lf 6936696433977169445004) (lf 183623811153934) (lf 3424567) (lf 6936696433977169445004)) (node (lf 90673421238059478307651596) (lf 1728715) (lf 3309929) (lf 90673421238059478307651596))) (node (node (lf 1155085) (lf 136902151184537) (lf 7852679219) (lf 786462)) (node (lf 47830836371463) (lf 1745097) (lf 3449251) (lf 15436636262)) (node (lf 88521156264080) (lf 63227757748243) (lf 3522881) (lf 88521156264080)) (node (lf 35737416622125) (lf 139103053717661) (lf 3187075) (lf 35737416622125))) (node (node (lf 3154239495) (lf 103366643761306) (lf 112434528969722038816768052) (lf 100067235512366)) (node (lf 7969714099905612644488) (lf 7047159881) (lf 3326235) (lf 16643981408)) (node (lf 15503581351) (lf 14564368533) (lf 3539279) (lf 15503581351)) (node (lf 63225878470707) (lf 1892455) (lf 105562780467216) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba38ac30b05c5 0x17bc28247178bde 0x14aa38dc5550e33 0x17bc2aa471d8bae) (w 0x125c27085d88e3f 0x13942af47218b6a 0xacc271855c8abf 0x42413e47238a1a)) (q (w 0x1c9e2eb85d48e4b 0xacc24b87298ab2 0x126427285dc8e57 0xfcc207472d8a1e) (w 0x1cc62f785268e5f 0x1cce0a987190ba5 0x175439ac5d70b3d 0x1cde24c83ed0bab))) (q (q (w 0x54c39cc7190b35 0x1cf62f785d28e77 0x174a39fc5ef0b35 0x13842da47418e2e) (w 0x1d160c882348e87 0x1c7c29347478472 0x1cf639e853a8e3f 0x143a3a4c59b07d9)) (q (w 0x1d2e0a8850f89ca 0x76a278c5a309e1 0x5cc0e3474d8356 0x1d460d0827e8e9f) (w 0x149c0a881c90212 0x8d2273c4e70a0a 0x61c11b4505840a 0x119421c452781d2)))) (q (q (q (w 0x14b42e4850a8ea7 0x19440d586548eab 0x1d6607382348eaf 0xb343adc2d10871) (w 0x1d7e10480108ebb 0x89a299c5df0a65 0x15c21e47618486 0x1d540a8476383ae)) (q (w 0x99c1348765839a 0x1c9614187248ecf 0x114a3b4c0d102a5 0x111421c476b888a) (w 0xac438d81528edb 0x1b4414c86be8edf 0xa7c14e86ac8ee3 0x10a425147718ee2))) (q (q (w 0x1dd636a80108ee7 0x15742d0c5a30b41 0x15ea3bcc3eb0eef 0x7cc15f477b8b92) (w 0x15f62d1857c8efb 0x137c29f477f8a5e 0x1e0639c83ea89bf 0x1e0e08c811d0021)) (q (w 0x1c022a6c5ed0a99 0x1e0a3c2c6b5053a 0xac23c3c11f0d62 0x1bac00847898ef2) (w 0x1e3636180108f17 0x423c7c6d90021 0x13742b647918d62 0x14b23c9c51b05aa))))) (q (q (q (q (w 0x156c0e584e189c2 0x3400781248a5b 0x1e5e2f7853a8f2b 0x15523ccc7290931) (w 0x17842b2479b8f2e 0x150a3cec2d50b26 0x1434115879f89c6 0x1e8e2eb858a8f43)) (q (w 0x1e9e1c787a58a12 0x174c3d4c5ef0b11 0x1eb626f85088f57 0x1ebe286879f0459) (w 0x423d8c0bb01d9 0x139429847b38d3a 0x1ed63d185788a63 0x1bd23dbc341071e))) (q (q (w 0x1ee6362869f0486 0x1aa23ddc3d905c5 0x1ef6350869f0732 0x17aa3dfc7a90b35) (w 0x138c28645eb8bda 0x1b1c12186fe89c7 0x1784289450d8d42 0x5322a4c16d0a92)) (q (w 0x135c29a47c18f4e 0xb5226bc5170402 0x137428d47c38ac6 0x120c25344dd82da) (w 0x1f16091827e8a37 0x9f23e3c1950951 0x16413d47c98536 0x1ddc15847cb84fa)))) (q (q (q (w 0x1a2c0d4878e8f9b 0x1f460d581d28f9f 0x10ea3e9c1ed0571 0x14b415847d587e6) (w 0x15de2f785768faf 0x1f6e1a087d98b36 0x1c323eec393071d 0x120c25147df883e)) (q (w 0x1f8e3bd850a8fc3 0x107c37847e58682 0x1fa622584568fcf 0x12a229fc71d0a7d) (w 0x4f4064471d8332 0x1f940a9413d8706 0x1fae3d381528fcb 0x76a3f6c7b70cb9))) (q (q (w 0x81432a47ef8312 0x19a425584ad0cca 0xa24143864c8fe3 0x192414386ba8fe7) (w 0xb2c16884168feb 0x1c8e39181528fef 0x9323f2c7e50fd9 0x1fb638285498a92)) (q (w 0x1b123fcc6870021 0xf6c0a047b78f6e 0x1ff60d481d68ff7 0x1ffe0e5875502a5) (w 0x762400c19508b1 0x20160bd880383ce 0x1ae4331810f0c8d 0x39c1018234900f)))))) (q (q (q (q (q (w 0xc2c18884589013 0x1a241cc86929017 0x203e0f182b2901b 0x204602880550135) (w 0x732409c555055d 0x177c26748158a7e 0x5b40018511102f 0x206e20c84969033)) (q (w 0x126223cc4790931 0x11dc333481d874e 0x20860ee8456903f 0xac240fc81f0cd1) (w 0xa411c1c90e3e 0x1272267c4d1099e 0xaba268c22b0e7a 0x90c316473d8506))) (q (q (w 0x90c34148258482 0xa0c3a848278cfe 0x1396272854e8ea3 0x20722a7c2450931) (w 0x5cc204481d848a 0x15402b843e9053 0x20b612182b29057 0x131a417c4450875)) (q (w 0xa0c265483188ea 0x1114263483388ea 0x20de1218656906b 0x20e636182430dcd) (w 0x8a23ddc3d50f75 0x20ee157879b8f36 0x20f61e384750995 0xda241fc18f03ad)))) (q (q (q (w 0x93c15c484186f2 0x211621084529087 0x1602423c3810999 0x106420145818bbe) (w 0x15ce2ef85729093 0x132a425c4190939 0x914367484d8536 0x16ce2eb85b2909f)) (q (w 0x2146229819908ad 0x126229fc53f038d 0x7e41404853873a 0x215e20c84a890ab) (w 0x2166251819b094d 0x4242dc4e10391 0x137c114485d8c46 0xc40b856290bf))) (q (q (w 0x7f440c481785aa 0x130c248486183f6 0xaf40cb82ba90c7 0x219e102823890cb) (w 0x5b2434c2050501 0xdf426347938f26 0x21b618282f290d7 0xfa23e6c7cd07d1)) (q (w 0x1bc2fd486f8736 0x135c0b648718cfe 0xe3226bc21508be 0xfa2439c14f0f4a) (w 0x9d409248758e72 0x34c0a741258182 0x21e6102847290ef 0x21ee18683030829))))) (q (q (q (q (w 0x54a43ec3f308d9 0xaba43fc2290f5a 0x11a42464881852a 0x1e663cc82ae9107) (w 0x1162442c1f308a9 0x1efc1f64887883e 0xaea445c38f1113 0x106422c488d82b2)) (q (w 0xacc24e81dd111f 0xfb2449c24b1123 0x225e0a888958e72 0x53a44cc071069e) (w 0xe6c3d3489b821e 0x76a44ec87701a6 0x112421c483f907e 0x228618e843e913f))) (q (q (w 0x6bc10548a387e6 0x2c1f988a308e6 0xfb43ec833c9147 0x8a43cf858e914b) (w 0x1eb63d682288f3f 0x1064252823b0451 0x168c2a185b70806 0x19fc453c38f0b1e)) (q (w 0x35430c48a983f2 0x1a2417488a9075a 0x11c41f788590726 0x1a3c33f848508da) (w 0x162c39a83e89153 0x22ae070838f0e6b 0x19441e382e9101a 0x22a41e286890d16)))) (q (q (q (w 0x22a633f88a30d1e 0x22b61c687a502a5 0x229a457c895029d 0xe4c1d6861901aa) (w 0x121423881f910b2 0x53a453c67f0d1e 0x22ce07088b18f4e 0x1a2440681090ca2)) (q (w 0x1a2417488a70d16 0x16421f83ef0cfe 0x228e451868f1152 0x1042453c1af10d1) (w 0xfcc0c188a98846 0x22de1a583ec916b 0xf5445cc4ad0d29 0x22f634088bb878a))) (q (q (w 0x194245fc8a3114e 0xeb43458619113a 0xba4084848510b2 0x1022460c8b50d1e) (w 0x163c2d185b702ea 0x147c2c383630716 0x136426d85990aa6 0x1a1406f80d90006)) (q (w 0xf432888b10cd6 0x203434482e90212 0x8841b5845b0d16 0x1a3c02c843f07de) (w 0x1a2445f88c1116a 0xa020bac31d1146 0x22f43af84730866 0x12b434048a38d0e))))))) (q (q (q (q (q (q (w 0x121c34a8121117b 0x4445180c108e2 0x22f2451c68702ea 0x121c34a84730ebe) (w 0x228c343843108da 0x42444e417582ea 0xba434583c50ca2 0xeb41bd86190d12)) (q (w 0x228e347848510b2 0x22f60c08255046d 0x219a446c2991119 0x15b416a48bf8302) (w 0xa9a460c3470adb 0x121c119811f049e 0x11c4018827b0502 0x21e410288bf0866))) (q (q (w 0x22e624388b8917f 0x186445ec0e91179 0x194445d8109113a 0xba433f88bf0d02) (w 0x4240a748bb8d12 0x230e1e383e8917f 0x142446188bf0789 0x162c2f785d70b36)) (q (w 0x1944070838f0b12 0x1a24174880d1176 0x1a3c0ba88a30d16 0x21e445c86808b17) (w 0xa6431a45d788da 0x126425e882707a2 0x16242f785d30bd2 0x38413f838f0506)))) (q (q (q (w 0x20342eb867f0416 0x1a24345865105d2 0x121c34986950786 0x11b42398475090a) (w 0x1a3c2c58431086a 0x16260ba80070882 0x10422c5c1851151 0xfcc2c545d7806a)) (q (w 0x10fa0bac1750b12 0x1cfc29d458987de 0x17a611483e90a77 0x222a2f7c06b02a5) (w 0x168c2c748a381aa 0x16942af88809173 0x15162b085449177 0x95c25448c3845a))) (q (q (w 0x231e1c983e8918b 0x5d4464c44705c5 0xba41c541758d0e 0x2336070814e9197) (w 0x5d434383651191 0x169c2ef856282eb 0xd94171456385aa 0x23460cb8236919f)) (q (w 0x109c20881910951 0x159e2b382d491a7 0x103c208803505e5 0x235620f84a2806b) (w 0x10f246bc483098d 0x235a46cc1a1062e 0x1efc1f348db8f76 0x15ac16a48dd871e))))) (q (q (q (q (w 0x237e248846c8ad7 0xaba418c3c71061 0x175424a48e18496 0x23961a9845691c7) (w 0xfaa473c41d0805 0xd3c038833f0fb2 0x23ae215845291d3 0x15ec2e4850b02a1)) (q (w 0x23b603883410af7 0xd4c1e285f90212 0xba447583450656 0x23be18d86890ca2) (w 0x17e403887db07d9 0xd141a9839905d2 0x2144344868b0ca2 0x1a1c17188ef0d26))) (q (q (w 0x1a0a477c68f02ea 0xf5446b48f18562 0x23d6069888a91e7 0x168c22985b71091) (w 0xe3c445858f068a 0xe4c1d6861901a6 0x23de07082288b1f 0x12b434082050cfe)) (q (w 0x16d42e4854103f2 0x129c20c823b0806 0x1944174858f0946 0x23cc34a86890d16) (w 0x1214236847107de 0x163e477868f02ea 0x131a2dac3451149 0x22ec1f448f387aa)))) (q (q (q (w 0xfb439f85ae9177 0x1a3c22a84190806 0xc5c45245af83ea 0xfbc2d7473f8872) (w 0x21441a283570e7e 0x1a2c406868f05d2 0x5d447782e10d12 0xa6413e458f8b1e)) (q (w 0x23be13981b08b5f 0xfb247cc31b05c5 0x108c01a48fb868a 0x163e2c783f30d0e) (w 0x1e6247ec1090501 0x1c40a848ff8496 0x8d401882329203 0x241612984a69207))) (q (q (w 0x3221fac2d107e9 0xb2c17949078172 0xda6167836885e7 0x21b2420c2cf1081) (w 0xe04431486d8596 0x106e1fc841a90c7 0xbba240c3fd0901 0xb1418c42ef8586)) (q (w 0x69e0b381a68633 0x11fa20ec3f90839 0x5a4100447f87fa 0x110e1fd84428403) (w 0xd821b1c2c706c5 0x5940bc4361858e 0x5de0b2817682f3 0x1fb20b5c16b07e1)))))) (q (q (q (q (q (w 0xff426b43f18cf6 0x1fb61cd88a289af 0xa26cc4d90005 0x134c00144db89b6) (w 0xe26a800289a7 0x5b205bc4f3016d 0x144c0b644d58a22 0x144628a816c89e7)) (q (w 0x5b2289c51702d9 0x14940df416d8a32 0x14562b282d4837f 0x12c216ac56905a9) (w 0x179425845178bc6 0x12c62f384b08a33 0x2da280c5ed0a01 0x172427740b78bda))) (q (q (w 0x13de2d184f689df 0x140a27cc56109f1 0x177c2d345038ac2 0x15862ef856e8a4b) (w 0x147227dc5df09f5 0x177c290451d8bbe 0x13ce2f084f28a43 0x134a28ac5e10a29)) (q (w 0x174428844d38ba2 0x15962e885668a23 0x13aa2b3c5c70b51 0x171c00144eb8b8e) (w 0x144e2e385128007 0x13d216ac5c705a9 0x16642c244f58b32 0x15be2cc85968ad3)))) (q (q (q (w 0x15aa26cc59909b1 0x154c276456b8b32 0x13fe2a984fe89db 0x136a29cc5530a71) (w 0xb240b544db8aa6 0xde4441416b87ee 0x154e168801087ef 0x422c2c6730021)) (q (w 0x1b6c00845978582 0x168e32d80108b33 0x422d3c6df0021 0x18fc00845a98dc6) (w 0x172637380108b8f 0x135a2e8c6030021 0x233c2c744d782d2 0xc6c21c45df8d0e))) (q (q (w 0x178e14382ae8bc3 0xac22f2c07110fd 0x1eac1c645e78abe 0x1c9c24e45ed8932) (w 0x1514114463f8a12 0x1eae3da83428db7 0xde6237837908e5 0xd0a2f2c0e10bc9)) (q (w 0x36426d47b58af6 0x1372441c15301be 0x121446a48a38526 0x23560c68236919f) (w 0x1272484c4db0b59 0x77420c82b30e52 0xcfa394c45708a6 0xa6c266457b8af6))))) (q (q (q (q (w 0x24361ac838c9217 0x133423a82830f31 0x1b41768340921f 0x24462af82ae80db) (w 0xaf22f6c0d50bd9 0x26614c81450132 0x42489c0c70285 0x9142f64915805a)) (q (w 0xabc41984988bdb 0x1ea42af85d3122f 0x15ac2e249198b22 0x1c43e045c58886) (w 0x118424c47c185d2 0x1554449491b8452 0x247628487190e4e 0x131a48fc23b1101))) (q (q (w 0x7e413e49218912 0x249620c84529247 0xbba493c48d098d 0x1f440b4929803e) (w 0x24b615786829257 0xf7e1ef83e105c5 0x249c435c37b10d5 0x110e2e18442925f)) (q (w 0x114a2e1c421081d 0x1152498c3070606 0xcf2499c457061a 0x1162494c33f1252) (w 0xfcc46f493583ee 0xe3c00d8342926f 0xfcc21c493985d6 0x127410c84809277)))) (q (q (q (w 0x7d41ab493d892a 0xb7c170845308aa 0x11d424a8419124e 0x136a49fc693098e) (w 0xd0419e80470036 0xe3c05783629283 0x25042c349438716 0xe2c1c780af06c6)) (q (w 0x5d4210872e815f 0x108c498872e928b 0x24ec243831b05c6 0x251e3438445098e) (w 0x160c2c782f505a9 0x1a341c5894306b2 0x1fe24a4c6910d0a 0x7d42fc494b85e2))) (q (q (w 0xd141a78457129b 0x24fc2ed85a107da 0x20341e38695088a 0x254620d8494929f) (w 0xf4a4a9c4310789 0x17822b2c5650b2a 0x7dc15f4595888e 0xcf402383188bc3)) (q (w 0xc6c2ef40478682 0x1cbc4a284211276 0xd6439a838a92ab 0x1ddc1f4473585ca) (w 0x24442d24957855e 0x24dc16f858e9223 0x256e01e84ce92b3 0x25761a284230ed5)))))))) (q (q (q (q (q (q (q (w 0x253e34884ab129d 0x24cc498818f0829 0x1c9c49f87bb0842 0x25744a783e70b3e) (w 0x1a544068687088a 0xf1249fc6910956 0x15d24a7c123063a 0x21424aec0471282)) (q (w 0x25861a2895f888a 0xba44b084450e7d 0x1a2449f868f07ea 0x1a442558695101a) (w 0x24fe22e838c8e7f 0x10fc0ba81af1295 0x177a4b1c3f31276 0x258c18d831d1296))) (q (q (w 0x256425683670d02 0x251e4aa89470d2a 0xbc60c682f1082d 0x24ea4a3c9470e7d) (w 0x25641dd8735128a 0xeee1e3880d0d12 0x251620b83070821 0x11b425f83b71275)) (q (w 0x1cd44aa44bf87e6 0x251c1e383bb097e 0xeee39f880d0d12 0x12fe34188271231) (w 0x9f239ac29b04fd 0x1daa261c4710986 0xc624a3c345085a 0x2bc2ba807705a6)))) (q (q (q (w 0x1ea44a0810902a2 0x3641e2850f0aee 0x222c18b85a50b36 0x251e4a388a507da) (w 0x12b434a858f0ca2 0x116c33586850d02 0x12424a5c68f05d2 0x11c42c782df128e)) (q (w 0x116c3358685040a 0xeec4a5868f05d2 0x1944344880d0e7e 0x10c44928402928f) (w 0x163c16f88df07de 0x255622284cc924b 0x249425f89598536 0xf1418b833d068a))) (q (q (w 0x143c3bd8743117e 0x3841c785910b1a 0x252c32889470cfe 0xba439f880d0d26) (w 0x12fe34483bb0d1e 0x218c492c11f04f9 0xb7416f847107c6 0x12b4340858f040a)) (q (w 0xa1c3e649478d2a 0x252c0f986829297 0x258e222893303ba 0x19fa424c8490ed5) (w 0x203434489471156 0x3841c748ab878e 0x166c10287a90cfe 0x258c34083e90986))))) (q (q (q (q (w 0x22ac3dd83dd0c6a 0x12fc1e383b90ca2 0xba439f880d0d0e 0x12fe34483bb0d1e) (w 0x18d4261c3d107d1 0x12dc15748ab823e 0xd1422949478932 0x10cc201841907da)) (q (w 0x1244140846f07de 0x24d24b1c68f040a 0x12542fc88270832 0x12d41a2834f0932) (w 0x1e8c2cf83e907da 0x258c34987a90ba6 0x1a5425686811156 0x16343a1873f06ca))) (q (q (w 0xd641c587a30b3e 0x1a3c174880d097e 0x20d21ddc6890776 0x205a340c4450ea6) (w 0xefc340469380ee 0xed425f873f0776 0x83414043bb897e 0x1cfe3c0814e897f)) (q (w 0x1d4e18583110ed5 0x6bc413c11b04fd 0x258e1ac838a9157 0x1a3a4b2c2e9071d) (w 0xeec34549678e5e 0x25a610282328777 0xaba4b5c4210ed5 0xf5c17148339066)))) (q (q (q (w 0x77447843d787b6 0xb8c2148933110a 0x10e424482830636 0x1a1c2228835099a) (w 0x15ce2b987c291e3 0x10a43b5496d808e 0x7dc22b496f868a 0x25ce1c984a692e3)) (q (w 0xe424bac23b0949 0x1a4a1afc35f01b2 0xd0c1ad834b068e 0x24e41af838b067a) (w 0xc1401a469385d2 0xeb41714939881e 0x1dc4954977875e 0xd7c3498343072a))) (q (q (w 0xd7e1a3834b05d2 0x1a4e1bd832b0e29 0x1c5622a81970951 0x1a0a495c445083e) (w 0xfb444285a50bce 0x114c14181dd068a 0x111420f84cd08aa 0x97c25449798726)) (q (w 0x15f41af833c92f7 0x239a1afc2e91172 0x227a473c56b0b7e 0x24ac1dd489f8636) (w 0x157418b835e9257 0x1a3422288f10872 0xd7e1dd866b0d0a 0x95c30c87ed0cfd)))))) (q (q (q (q (q (w 0xfd41af466b84c2 0x24ac347869106bf 0x23c634a868b0d12 0x9ec13f80c10419) (w 0x1a4425588f092fb 0x10a433584a891e3 0x25bc495868f05d2 0x1a241dd86870f76)) (q (w 0x1a54328868b11e2 0xeea335c6910956 0xd7c34748f192f2 0xd7e348868911e2) (w 0x5bc11681830cfd 0xba4231868f082a 0x23d42a287a9071a 0x1a242d2859b01a6))) (q (q (w 0xebc18883e70c32 0xf1c3dd896f060a 0x1a54335839306be 0x1a1c34586510956) (w 0x221a1afc6910776 0x109c462466b868a 0x1114215871491e3 0x24ae20c876a8e2b)) (q (w 0x98430c80d50cfd 0xd1422c496f84ae 0x21b6019886c92f3 0x1a1e34383f31271) (w 0xfb24bfc36708e5 0x3440a747778eee 0x235607488d49303 0x10e24c1c20504f9)))) (q (q (q (w 0x16343a1840307de 0x24ec34782e90716 0x5d42ef83590636 0xe4c20c83110b1e) (w 0x19420bac68906be 0x163c1d7861901a6 0xe4c1c5838f06b2 0x177e1c983ec8b1f)) (q (w 0xd141a7894d08b1 0x163c3d1859f0bbe 0xeec343868f05d2 0x5d4344835f0d16) (w 0x15d4169804682eb 0xb941748966808f 0x158e2b1816a8b1f 0x11622efc96f11b9))) (q (q (w 0x98430c4687832e 0x1a1c1a285df0736 0x10ac344858f0952 0xeec1af868b02ea) (w 0x1a3e44489488bbf 0x15fc4bd855f1259 0xe5c1cd896d0c32 0x8ec34383450d1e)) (q (w 0xf34344858f0952 0x10ac2ef84b90792 0x116c342868d0d2a 0x5d434583bb06be) (w 0x5d424188588b1f 0x5d61dd858f06be 0x1eec171844b11ad 0x149426a435f86ca))))) (q (q (q (q (w 0x248417143bb82d6 0x434441458f8f76 0x21ac1d845df82a2 0x54a30cc4450ea6) (w 0x17541f446878196 0x118623082288bab 0x1daa346c0e102a5 0x173423f468f868a)) (q (w 0x48c45346958ad6 0x2226242846c9107 0x133a46ec36508d9 0xb8a490c4d50162) (w 0x21ae222875310d6 0xa02442c4231109 0x15ac2e6492d8412 0x25361cc83ec9293))) (q (q (w 0x249a471c8e307d9 0x12a2493c2e10896 0x125a4b3c42704c2 0x11dc3cc496d843a) (w 0x131c34984a292df 0x261e068887e930b 0x2626171833108a5 0x114a4c5c25d0951)) (q (w 0x263622584c7093e 0x12944c7c37d091d 0x264e1f784049323 0x265626a8521034d) (w 0x22ea4cbc1af04fd 0xf443e648bb87a2 0x92c3544999852a 0x26762d283ea9337)))) (q (q (q (w 0xd024cfc1ab0501 0x16400849a18aee 0x26961f9843e9347 0x1a5a4d3c34f07d5) (w 0x92c4ab49a9895a 0x44c26d4957874e 0xa3c15749ab8222 0x77c26a49ad8492)) (q (w 0x1fa61a987e8935f 0x17ea4d8c1df02d9 0x47c13f49b3869e 0xf140848898936b) (w 0xdf41bb846c936f 0x26e604281d886ef 0xdda4ddc1ab04fd 0x34c3f549bd87e6))) (q (q (w 0x26fe0f781d88fd7 0xafa49ec9491279 0x27060f8894984b6 0x270e14e81170285) (w 0x1d0624e8741080d 0x26f449c831105c5 0x5fc0e949c587e6 0x9fc060827a938f)) (q (w 0x80425684809393 0x14de10a85370b9a 0x12ac35a82050df9 0x5bc0e545cd895a) (w 0x13424e6c5311397 0x103c20b841902de 0x27461948356939f 0x11ca4e9c0bd0021))))))) (q (q (q (q (q (q (w 0x6d440c49d58416 0x27660d484be93af 0x1aca4edc189046d 0x2776141828904fa) (w 0x103c4efc195082d 0x278e0d8843e93c3 0x21524f2c3dd0c81 0x71a42ac22d0342)) (q (w 0x1e5c113471f8e3e 0x69440c49e78aaa 0x5cc37d49e98346 0x27b620f841093d7) (w 0x1e4a447c345111d 0x202c46449ef8526 0x9cc1da84ca9193 0x30c10583bf087e))) (q (q (w 0xefe241846f08da 0x27c603980810be9 0xa9a4f9c2e90681 0x1a824fac141057e) (w 0xba43f549eb93d6 0x27e6070838c93ef 0x1c024fdc0810cb9 0x1c8a4fec6b5095a)) (q (w 0x65c25249ff81a2 0xb8c217880b1403 0x11b416783770b2a 0x2816070887e9407) (w 0x1972501ca0310b1 0x20432b4a0785d2 0x148e26c85229413 0x75c0e980531229)))) (q (q (q (w 0x282e13f89c9122b 0x8e2506c2e90cc5 0x124211cc18701d2 0x1262507c46f06f2) (w 0x251417945d58baa 0x284e1f984169423 0x285636582e90d89 0x74a50bc3f30821)) (q (w 0x105a50cc1970322 0x1f641f64a1b85ca 0x2876106827a8fb3 0x122e24588470919) (w 0xcfa246c2e106ad 0x111422a48478aee 0x28861a783ec943f 0x222a511c4830991))) (q (q (w 0x19a512c34505d2 0x4fe09f81430666 0xafa199c1ab087d 0x5f44dc4a2784ba) (w 0x28ae153827e9453 0x7a40be808503a1 0x279e4f382ac945b 0x28be015803103b1)) (q (w 0x8dc1198a3193a6 0x28d63dd84cc9467 0x1f1a51bc1950949 0x28e651b848f06fa) (w 0xfd2246c2df0919 0xa744da4a3b88ce 0x28f614d82b8936b 0xd041808019006d))))) (q (q (q (q (w 0x28fe1a7809107da 0x1992520c41f08a9 0x1a4c3b54a43895e 0x2916215865b0e2a) (w 0xfb2523c25d1479 0x1a3e2ae85a10d1e 0xa0c15881dd08a9 0xe4c222868f099a)) (q (w 0x28f2347c42b148a 0x1284347865703e6 0x1c5432f8a45106a 0x19542418a428943) (w 0x1322347c8590942 0x127c41a4a49888a 0x1a3c32d84290f76 0x114446b8a429497))) (q (q (w 0xaba228c76b0caa 0xfb42d2855f12ea 0x195c12e84a492eb 0x1224265828312ea) (w 0x115422582e30cbe 0xd141c9865b08a2 0x1a3c250876b0616 0xb8a228ca451496)) (q (w 0xc1439744a186aa 0xc742d143058622 0x25d63bf81ca8d1f 0xbca522c1d90361) (w 0x19a22c5c3f30b16 0x63c22c4a4b895a 0x162c4a283070606 0xe742f6430787e6)))) (q (q (q (w 0x1cbc1f989de8b17 0x1952183c3070bdb 0x12a433349df9496 0x8ca526c3930732) (w 0x20343454a4f84a6 0x1aa41ce861a901b 0x21741ce85c894a3 0x295612984a894a7)) (q (w 0x295e1cc839d0c4d 0x295c316839b0dfd 0x1bb41d3862494b3 0x79c12782be94b7) (w 0x11a4061820e94bb 0x2986174840694bf 0x296652c8a5b0de9 0x298e315839b0df9))) (q (q (w 0x83a532c05503a5 0x299e11b8233017a 0x1d8a534c3990d9d 0x29940ec4763835a) (w 0x72446c833e94cb 0x19442fa89f1069e 0x29ae183866491b3 0x12a4252837d1191)) (q (w 0x6640ca81d89193 0xe4c2548a5894db 0x29c6040815494df 0x542539c08102a5) (w 0xa1c3c44a758102 0x27060ae89c08f13 0x23ca52bca5714b5 0x117c29b48f3890e)))))) (q (q (q (q (q (w 0x1a561fe86948a6f 0xd7a47ac39b11e9 0x2c4ec435f859e 0x2660ad809893b3) (w 0xba41a780730681 0x124614d849094b7 0x1cbc1f985d705e5 0x29de2d083e88baf)) (q (w 0x17ca53cc34f0c21 0x5bc0ec4a7b869e 0x12b437b4a7d80d6 0x2a06174870c94ff) (w 0x8da541c3ed0cbd 0x16448a4a858056 0x16e02d81b0950f 0x2a2e21d8a898872))) (q (q (w 0x16e3ea805b1275 0x105a3eac18f14cd 0x242d14a119422 0x282c4e481d700a6) (w 0x2682546c1ab04fe 0x1a24d0c59b05d2 0x2ec13e4069866a 0x210e0f98842951f)) (q (w 0x25a2548c43308a9 0x144c2a84a93831e 0x2a5612e87d28aa3 0x136a54bc1ab1415) (w 0x136a54cc10d0216 0x22e41c840cf819e 0x202429385a29537 0x2a7e04281da953b)))) (q (q (q (w 0x8d2550c20504f5 0x2a8e10289690062 0x40a245c48b0991 0xb45424aa581d2) (w 0xc3418584a8950b 0x123e102848e861b 0x74a553c18703b5 0x20ac3a6471d8e3a)) (q (w 0x2aae0c482329553 0x2842556c183046d 0x10dc1e24aaf8306 0xb7423983e31563) (w 0x3e407583b3017e 0x2954252837d131e 0x6540c0829b0532 0x63c15f8277046a))) (q (q (w 0x12ac33240bf849e 0x2ace1e8865e86fb 0x12ac3328a91141d 0x63c14d8669017e) (w 0x48c2d140bf832a 0x8d405f82810176 0xd0205fc181049e 0x25a41be4ab5868a)) (q (w 0x2fc14d8669049e 0x2fc14d87f0817f 0x2ade4c88a54817f 0x21a55cc3990cb9) (w 0x48448a4abb9056 0xfbc5038408957b 0x5f415f80951576 0x1f440eb8a1902de))))) (q (q (q (q (w 0x198c13186510eae 0x1022328c1f3060e 0xc1c33183ef05d2 0x2be17480ae9577) (w 0x280c333847b1572 0x19440b9865d1576 0x11d433283070cc6 0x115422084bd0956)) (q (w 0x194c141864f0cb2 0x1ea42bb81f3017e 0x16742f5859b0e2e 0x197c1e8834507d6) (w 0xa64318829b0cd2 0x125423d80ae8ca3 0x198c255865d0732 0x106421584230cce))) (q (q (w 0x15dc3d487270ca2 0xd141f5859b0b3e 0x19a41e8864f0cb2 0x197c14c86310536) (w 0x17d41a780ae8ca3 0x11ec122861502ba 0x17ac39384bd093a 0x16742cf85770f52)) (q (w 0x19741cc83e90b36 0x12ac331864f0cb2 0x108c22082bf0cce 0x115c20c819b0856) (w 0x194c141865108b2 0xa6c33483d1017e 0x197c0f982990c62 0x10645038406817f)))) (q (q (q (w 0x12ac53546518952 0x281e46384a88e2f 0x2ae6252898f0951 0x134255dc25d084e) (w 0x1346122839d01aa 0xab255fc1ff0451 0x6f43c9452d8a5a 0x23c15883eb064e)) (q (w 0xe5427785550b36 0x22642858719072e 0x2b06038834f1202 0x6f418083950f25) (w 0xac41f683eb064e 0x15542cd808f0122 0x246285871909de 0x6f612a817b046d))) (q (q (w 0x115422c844b06ad 0x3416689e28603 0x8dc074815e8f27 0x2b0e24184a493c7) (w 0x10ac562c1f3143d 0x2b261a982e2958f 0x1c22565c0730399 0x1892566c6b9095e)) (q (w 0x57a567c0e101a2 0x34c3594ad187ba 0x1a7a569c61d0caa 0x2b3e567861b01a6) (w 0x1dfe0e4877f067d 0x2b5635481730e15 0x1e5256bc72d1301 0xac23c3c0090f0e))))))))) (q (q (q (q (q (q (q (q (w 0x1e56363860703c6 0xba456cc0810685 0x2b76070822a95b7 0xab256fc10f1301) (w 0xc5c2c44ae18e3e 0x2b8e1748adb0812 0x8da572c241055d 0x7f41164ae78302)) (q (w 0x109c4c54ae98156 0x2bb604087fe95d7 0x2b72577c4ab0df9 0x1bc3914af18a8a) (w 0x3843764af383c6 0x14e42e74af58cbe 0xb3c16d88de8a73 0x8142384af785a2))) (q (q (w 0x25c6222897095f3 0xeea57dc06f02a1 0xf242b543bb88fa 0x228e14788a295fb) (w 0x2bfe1e683c90ad9 0x2bf245bc3a3116d 0x116c5334afd879a 0x103c18180349603)) (q (w 0x2c0e0638368806b 0x1372582c1230ee9 0x6bc3e24b07847e 0x2c260d681d68f8b) (w 0x2bfa3fec0830ff9 0xf443204b0b89b6 0x137423e84bc961b 0xd1c1cf856d0b8a)))) (q (q (q (w 0x155c2f583eb07d2 0x2c3e2ae85a1116e 0x5cc37883f31151 0x44c26748a982de) (w 0x2c4e20f84a49623 0x2c561f9817f13d9 0x10f2221c5110885 0x1812288c4470636)) (q (w 0x12b43594b17869e 0x2c6e0b7822c9633 0x76258ec1591291 0x1e6c5724b1f80d6) (w 0x1a7c3128acf0482 0x133e06e84ce8f37 0xd544bb88cf05c5 0x2b0a467c88706a6))) (q (q (w 0x8ec3dc8ae58856 0x2c8e36282af1643 0x206a592c423143d 0x1bd43dc8b2788ea) (w 0x111446b84c708aa 0x15643938b190dee 0x1bdc141813b1646 0x255437b4b239632)) (q (w 0x2c6437b83dd1632 0x2c8e0f58b231653 0xd4c0828a2f010d 0x121c53282e30762) (w 0x66c0ca8a6d033a 0x115449984c711ae 0x1bdc22286d508ae 0x13144994a2f9632))))) (q (q (q (q (w 0x1bdc36a8a2f07be 0x28be59181eb1632 0x2ca2591c39f0ad9 0x24043024a2f945e) (w 0x155438c865d03d2 0x43c36282870562 0x1acc32e8a2f0c82 0x20d437b4b2b83ba)) (q (w 0x24cc3dd4b2d9632 0x28be51782a0965f 0x2cc64aa8445165d 0xed42384b338daa) (w 0x1bdc5178b32966b 0x542517cb2b1632 0x9b40a74b2b8e32 0x15543cd8b378e32))) (q (q (w 0x90432e8acf055e 0x217a3cdc69f0c4a 0x9a40a7850904ca 0x1a7c120879b10bf) (w 0x28bc312865d159e 0x15523cdc6b30d8a 0x12bc3794a2f966e 0x2cee2228a409673)) (q (w 0x12a259ecb390d65 0x112c59fc42b12ee 0x1e6c59c4b4184c2 0x11d441a479b8d66) (w 0x2d1624184ca9687 0xae45a3c19b143d 0x2c6437b829f1693 0x296456b4b4b8f36)))) (q (q (q (w 0x132c23a825b0c4a 0x190408786f50d3e 0x1acc58c86f71696 0x2d363cd82b90476) (w 0x2792597c6d5165d 0xfa42d2850f15be 0xf1c34f862514b2 0x24cc51a4adf8dda)) (q (w 0xdc0dc808c969f 0x125c0368a3f160e 0x115444284190de2 0x1bbc41a84750982) (w 0xe8c038834f0cea 0x13bc28487271132 0x1c642cd850b0ef6 0x14542b684e91202))) (q (q (w 0x1c642cd83eb079e 0x226448083a3073e 0xafc0ae8605069e 0x1bbc36980ef04b6) (w 0xde37b86b3021e 0x91456b84751659 0x43c01b862514b2 0x1a7c5a58b4d0c82)) (q (w 0x1acc58c879b03ce 0xde32e86f50dda 0xfac2d2850f1201 0x2362628b2e80db) (w 0x2b7c046825b0571 0x1bdc3cd803703ce 0xde32e86b31632 0x120c2198a3703a5)))))) (q (q (q (q (q (w 0x12bc37983bf11ae 0x1bdc01b81e704ba 0x2363cd86b31632 0x146c56183110f75) (w 0x97425786f30373 0x1e6c01b808d0daa 0xde3598b190dee 0x1b543f388c91481)) (q (w 0x5ac204408d8de2 0x102417d841c89d3 0xcc417142fb880a 0x206a20ec4571016) (w 0x8940a9479b8e4e 0x1d403d88188fcf 0x2c4240dc173039a 0x35c2674ad78222))) (q (q (w 0x2b7e0b58404899f 0x1aca588c16b05f5 0x77c0e34a7f94fe 0x7ec0fe826b1036) (w 0x155439887970ec2 0x20c240dc173055e 0x206c32e4831888a 0x1bbc36986f50f72)) (q (w 0x206e34f86c50cea 0x1a2432e80810ec9 0x1d96136826b006e 0xdc344869f02e6) (w 0x10a446d4b198d66 0x1b540ee8445143e 0x25dc22488da965b 0x146c3128b2f875e)))) (q (q (q (w 0x2cb44f3823b0482 0x206c25786f31632 0x1a7c35986d502e6 0x1b1453f80370d12) (w 0x1d843b286b29037 0xabc2aa87970d3e 0x1d9636287b90dea 0x2514171848711b9)) (q (w 0x227c3b288dd82de 0x1b5425786f307e6 0x206c3788a7f0d66 0x2c661f983be8ecb) (w 0x1bc43b284af0de6 0x1d9653f86b31036 0x218240dc3710901 0x14fc3b0407980f2))) (q (q (w 0x2cb61ee89548a7f 0xa1c32082831651 0x1d9636286b30eca 0x2112594c14b0cb9) (w 0x23cc564487b90f6 0x1114564c4571266 0x1b540f086051697 0x1d432e4b4d83ba)) (q (w 0x6c5a6886116a3 0x1bbc36981cd038e 0x2b125a9c1730cea 0x8c4844b558832) (w 0x2426202840702d6 0xe7c2b385cb0901 0x101424b849d02d6 0x2d6639385b316af))))) (q (q (q (q (w 0x2d4e0b98b530455 0x1e5c3a185d316ad 0x2d642958b530a82 0x5cc37986f50966) (w 0x1ec32e4b5383f6 0x71c5a88b4d10c2 0x19d437786d3039a 0x2d440aa865c96b3)) (q (w 0x5ac2d582ed09b2 0x16cc2718405080e 0x1b4c5ac852b0a5e 0x9b40fe81730cea) (w 0x2d541358b530446 0x1bb43b284af0de6 0x1acc01b868914fe 0x26ac32e41558d3e))) (q (q (w 0x1b4c13881cd003e 0x82c23741fd8cea 0x19d43698909014a 0x5cc20283ef0de6) (w 0x2d4e01b86890d3e 0x2d4c17680b709b1 0xd840fe81a504de 0x87c2d585ad0ad2)) (q (w 0x2d5c0b58475073e 0x10142038497093a 0x13843a1854d0ba6 0x89c2a0853d0f2e) (w 0x1bb425986750da6 0xdc344869f02e6 0x1bd435984af16aa 0x2de0aa8a7f0eca)))) (q (q (q (w 0x13941168b2904e1 0x5ac20285b90a8a 0x71c5a68b070b5a 0x1bcc33a86ef039a) (w 0x13d407241fd82e6 0x5ac48485ab0226 0x10142038ae90046 0x137c2d98271045a)) (q (w 0x7f4294852b0a9a 0x9140b986750da6 0x8b4267865c8047 0x5ac20285b90a8a) (w 0x68c58384d50b5a 0x2dc11f8023034a 0x1b4c0b98b5502aa 0x1a2434f86750dde))) (q (q (w 0x1bd43b28a7f006e 0x2182011c6b3095e 0x1b4c1158b510036 0x125a05bc6750dde) (w 0x2dc3cb85d30836 0x71c5a684dd0b82 0x1a2433a86ef039a 0x2de17a869f03f6)) (q (w 0x41408181590191 0x32c397830904b6 0x207411584190c4a 0x14ac39384df092e) (w 0xb8c182869f016e 0x1bc436a83f3113e 0x1e403f8688816f 0x1b4c0e681c7169a))))))) (q (q (q (q (q (q (w 0x1a7c35986750dde 0x1e653f80370d12 0x1e429784e314e1 0x11d41b380b70446) (w 0x9ac237847306f2 0x1a2434f81f904da 0xfcc3768a7f006e 0x12bc37986f10cba)) (q (w 0x1a2203cc7650d66 0x684417407f8102 0x1bcc1f980b7839a 0x17c0df40e5895e) (w 0x2d3426681450882 0x135414f83dd02b2 0x4240878ad70c82 0x19d437786d304e2))) (q (q (w 0x37456780d713d2 0x137c113822d047e 0x14a429587310a9a 0x1bbc369807901ca) (w 0x29fc344869f0cea 0x1d9432e807f0dea 0x12bc37980230de2 0x227c46e80370d66)) (q (w 0x1bcc01186f107e6 0x29fc35986d5095e 0x1ec03a84d88047 0x29fc563802280bf) (w 0x2d5456f40238eca 0x121c265407988b6 0x1972072c7bb05c6 0x2cb4320415581ae)))) (q (q (q (w 0x2d5a0d1c2830516 0x1e5c3a185d312da 0x13620d2c2270a82 0x8b45a881550036) (w 0x16e42988545039a 0x2c1c0b685ad00f2 0x2d540d181a5047e 0x19d437786d302e6)) (q (w 0x6e37984b30d3e 0x1d9c0b7894501c9 0xfcc44f865d00fe 0x1a2436a801b0de2) (w 0x1d943768a7f006e 0x8c13382650506 0x6e35984af0de6 0x1bd412e81b91689))) (q (q (w 0xa0c25786f30036 0x1acc36a87650046 0x111422b401b94fe 0xde567865c8047) (w 0x14b203cc37b0839 0x72203fc1e300de 0x2bf44d840e58eaa 0x68e25586f282ab)) (q (w 0x69628a85930751 0x8da0dcc3530941 0x155406587311396 0x28c20dfc2b10ede) (w 0x6244ed823314ca 0x7ee04081be838f 0x7f60bd87631465 0x7f210fc1eb168d))))) (q (q (q (q (w 0x6c36a844503d6 0x8fe5328a3283fb 0x7f653f821f03f9 0x1dd2145c5950b1d) (w 0x66456142ed81ce 0x2d1418883de85eb 0x1a22184c51b1586 0xf1c41a41fd83fa)) (q (w 0x125c41883ea86c3 0x15642ae87270b42 0x106451a8283055e 0x8c50f8933068a) (w 0x1bd436a8445032e 0xcfa1d4c6ed0476 0xe7c2b2831f00e6 0x16841f583ed0746))) (q (q (w 0x49c2aa855d0aee 0x1b4c14182a10562 0x12cc36286ed0dde 0x2792250c34514fe) (w 0x128426683c70f12 0x664302876b068a 0x1b1437686b303ea 0x7f40ee8a7f088a)) (q (w 0x18140f184a089cb 0x20d424382e306a6 0x24cc51a82a107be 0x1bd436a84e50046) (w 0x7f453f84450d8a 0xfd4544882e87bf 0x11140fe81c107be 0xd5442243df94fe)))) (q (q (q (w 0x16e222805a8943 0x16c00d83a90fa9 0x7f41ef8b250382 0x101a1d4c6c514fe) (w 0x1cc30243df82de 0x10841aa845889cb 0xe4c12b851a8843 0x235c14183c70f9a)) (q (w 0x2ce4222801b1446 0xd4c2c744f58d66 0x8c49986050a53 0x111427a81dd03c6) (w 0x1b141d486ed0daa 0xb8a0feca7f03fa 0xebc25443a99226 0x25fa27ac259084a))) (q (q (w 0x5ec533453d840e 0x5bc06582368ad3 0x164e46484548b1f 0x1b440f180730391) (w 0x1d8e12182ae8b57 0x1f323b2c6d10d56 0x1c4346476783c6 0x1f5625a87988f13)) (q (w 0x75a3a4c34f0e91 0x271c35248318356 0x21161a789f30356 0x90c15782831519) (w 0x2114346865710c3 0x166c2af850f0aee 0x106431f48458b4a 0x1ac4228a208c7f)))))) (q (q (q (q (q (w 0x232638c8748908b 0x1aa433388dd8d1a 0x211603588451213 0xac411e81e502d9) (w 0x2bfc57e88a3055e 0x1c642cd855507d6 0x199c1a781e58d1a 0x1c1433d86cf0e26)) (q (w 0xe641cb87bd0dca 0x2116418806b108a 0x722416c1e31059 0x14c43a8c2b10ea2) (w 0xd3c1f685a50abe 0x194c0f1806f1227 0x168451049458d32 0x237432b496d8aba))) (q (q (w 0x23764f8896d105a 0x251646e811f1289 0x2514333806f1211 0xd4411e89ee928b) (w 0x3840f287230ede 0x199c0f1806f06a3 0x1c1433d86cf0e26 0xe5c1ca87bd0dca)) (q (w 0x21140ba89450732 0xa0c2f3484582c6 0x6ac1f6827f0b4a 0x1a6408f81dd069e) (w 0x90c4b682b292ff 0x1c439d83ec92db 0x25b432b80e1069e 0x244a4b6c1dd12fe)))) (q (q (q (w 0x1a64329806f023e 0x7744b6817511ba 0x199c03889089227 0x1c41a849099226) (w 0x19ec36787130cce 0xe543de86e50e0a 0x7744848399072e 0x6f21a8c163108a)) (q (w 0x24260a988458196 0x8dc0d0816f0389 0xa0c08480cb04fe 0x143c158815102a6) (w 0x24220e2c55f0a62 0x169451048c99192 0x5d40f18913838a 0x1c5c331496d9192))) (q (q (w 0xfb42cd857713e6 0x2a724b6c96d069e 0x5d40eb81a900e2 0x25b64b6806b13e2) (w 0x54c36580cb1559 0x5d4287857714b6 0xfb446485a50b36 0x25b432b834f00e2)) (q (w 0x240c3823e9193 0x25fe0bd8a6492db 0xfb24e5c96d0f16 0x7142d289e594f2) (w 0x272c0ba806f03c6 0x202446486d10cd2 0x209e0d488269193 0x209c54e80711211))))) (q (q (q (q (w 0x32c2f781da9213 0x1e340c781bd0352 0x242414182b10cae 0x28842d2855f0a1e) (w 0x17be29381dd1012 0x32c484c06b0edd 0xa0c0c781bd03b6 0x244a4e5c1a9104e)) (q (w 0x244e0ba81dd00de 0x244c0c787f10465 0x1b322f7c8c90bde 0x63c4b489138956) (w 0x17be46485ef0da2 0x1b9c464c17b047d 0xe2425c876e93df 0x16941a783eb0682))) (q (q (w 0x78c03781c50afe 0xe6433389ef02ea 0x149c4e585c893df 0x10524e5c1dd1012) (w 0x27cc1a0870b05ca 0x15fc0cc818f069e 0x272c0ba806f038a 0x1c4c33389ef03ba)) (q (w 0xd442f783990d9e 0x12ec1f449cb82c6 0x166c25dc499055e 0x142438c87270aaa) (w 0x15542e984ba93df 0x12ee2a187970b42 0x28c63468a7d15b9 0x25bc3cc847d0401)))) (q (q (q (w 0x9f400182830a6a 0x10c00e81f90162 0x233456e82290212 0x12ec2fa80e10d1a) (w 0x98c2fd824313de 0x17fc30885f70c02 0x25fc2e840038732 0x1414306496f92da)) (q (w 0x143c0a984ab0196 0x12ac30645058b4a 0x11640ca8a3392d2 0x27c428283ed068a) (w 0x14162fa896f0bf2 0x2024282818f1465 0x183c1cc80030bf3 0x183a4b7c9cb0c22))) (q (q (w 0x9541a880038006 0x20c3d9435192de 0x75c4e48a2d12df 0x18c24e4c1e90356) (w 0x90c4f788cd1176 0xe644dd81091392 0xfa409682ae9393 0x138c2d08555119a)) (q (w 0x67a4e5c5430f2e 0x14240b787271096 0x90c4e58a3115ba 0x2724355864d0cd2) (w 0xe640f4803b054e 0x27260b7874c9097 0x2242519c2a704f9 0x1c641a287270aaa)))))))) (q (q (q (q (q (q (q (w 0x22460a788af0a12 0x1a341c7833b07d9 0x157438c87a90b42 0x9f414187650aaa) (w 0x8a40fc88910212 0x19a412180e11396 0x2a5a538c6ab0c9a 0x29f637381e9054e)) (q (w 0x29fe1a881571096 0x1b341f9836b11bd 0x161c50a84ab06c6 0x42c1ac801f1532) (w 0x1a3446689f9071e 0x16942cd850f0f52 0xe641e880e107d2 0x1b44367863b0d32))) (q (q (w 0x7e33886c10cae 0x37c06c810d09b1 0x204544c15302a2 0x9242d2816d0a1e) (w 0x266445d83e903be 0x19b434d863707a2 0x452546c3990d46 0x2c4269c4d309fa)) (q (w 0x18cc0b880750163 0x8a40a9814f0c7a 0x27bc25d88bb15ba 0xe64546824301c2) (w 0x18c412188ba82e3 0x13f61cc81710ca6 0x8a408481f91465 0x3844e58891151b)))) (q (q (q (w 0xe6427e8a709123 0x42c02f49cb84c6 0x26c4287868d119a 0x22ec1f4823d0b4a) (w 0x1a32538c3d11332 0x12ac23f4a9d8102 0x15ac2e78323097a 0x77c11e89b109ba)) (q (w 0x166c15883eb1102 0x141c38c85eb0aaa 0x29c41cb8395153a 0x1aa433383d1052a) (w 0x1c1433d87130c96 0x29fc0ba89cb0dca 0x11fe1a88157003e 0x6a4041817b03b5))) (q (q (w 0x16a22e7c5c703b7 0x12ac0bd896914ca 0x20242e7899903ba 0x76c3c545cf8a4e) (w 0x149c40483990b9e 0x22fe06588be8b9f 0x149c2e781db0b91 0x12ac32441db9012)) (q (w 0x28cc538c2050b9f 0x54c3aa81cc94ff 0x5bc06581a115bf 0x2ba611982350502) (w 0x29c60ba808114e2 0x48c2e38aa30b9d 0x76c404863114e2 0xa9c4cb85a88b9f))))) (q (q (q (q (w 0x20241028997917a 0x2c1e0d785a294e3 0x26c2538ca711465 0x19e438186e109b2) (w 0x32c06c8235040a 0x5440a7807500f6 0x48c55185a280f7 0x29c4084807b0cca)) (q (w 0x9242d2850f0956 0xf444cc88bb07d2 0x76c0ba88090b9e 0xd6457c407b8732) (w 0x29c61028a328b9f 0x1e2a594c1af1455 0x202459ccb29117a 0x22dc1a587da968f))) (q (q (w 0x1ec5a347db85ce 0x6341fa843e968f 0x3a411a823704f2 0x48c1e1878b1546) (w 0x1ee404807b168e 0x8145a3c08115d1 0x12ac3874b4d82ea 0x199c0ed8b4d16a3)) (q (w 0x76e0ab807b0e26 0x1b9c55181230021 0x1ec38981db16a2 0x244a0edc80902ae) (w 0x22fc5194913840a 0x16942878913046a 0x18ec1e8839907d2 0x195c45fc6cf0da2)))) (q (q (q (w 0xd440ab847f03b6 0x18d40cb8a3088ff 0x12ec13184fd0c6e 0xe6445d863113de) (w 0x22ec53f44bb8476 0x157c393894689fb 0x18d611d85a50b3e 0xfb403b834b1615)) (q (w 0x37c06c863507d2 0x13f4084814f02a2 0x191431986310976 0x8ec45d89ef0c7a) (w 0xf0457c44bb8732 0x126423a84770d9a 0xfa4519859f0e4e 0x18ec00f83d11226))) (q (q (w 0x12ee1cc823b0976 0x1b441cc823b1121 0x95435544fd8c9a 0x12ee25d866909fa) (w 0x2a740cb8a311019 0x205a27ec23b0d52 0x37c06c8325007e 0x4240a781510262)) (q (w 0x13f45a882051466 0x1e5c28085a107d6 0x15741cb83950e32 0xa5445d85550aae) (w 0x192c333888107a2 0x1c1433d86cf0e26 0x11fc11d84bb0dca 0x197a01fc35102ae)))))) (q (q (q (q (q (w 0x1c643c443518bca 0x9f414182af0aaa 0x47c1a881f90cbe 0xd4636386a10a1a) (w 0x5bc0f1806f0ffd 0x8d411987cf0196 0xa0412a88bd1012 0x1b1c32f86070b9a)) (q (w 0x13f638d815088ff 0x1c041a8811f08fd 0x11fe0b1803f0c0e 0x2332280c4ab0401) (w 0x155438c8797151a 0x1a8428680e11102 0x1c0436386430cbe 0x3a45a387ce8aaf))) (q (q (w 0x17964048281046a 0x18d638085cd1465 0x8d407481230f1d 0x1c042e6880d9012) (w 0x55c2ab863504aa 0x161a01fc03f08fe 0x2cc1b1811509fe 0xb0c16383908167)) (q (w 0x5a40b2822c88ff 0x5a60d5817482cb 0x5bc0e181d902e9 0x208a0e1c1dd00d6) (w 0x5d443884ff83c6 0x161e0d085fb0356 0x1a34438c9f102d1 0x78c0ba48918b0e)))) (q (q (q (w 0x5a24a3c6090356 0x16041b180011362 0xf2417b8afd0f86 0x27e41c783ed079a) (w 0x8f4070847f07d2 0x61588947055e 0xfac0dd83230b89 0x77c0b441bb897a)) (q (w 0xc8c0b284dc8647 0x129c23a81bb15fe 0x41c98397072a 0xac4157823d128e) (w 0x1e8c2aa859b08fe 0x142438c85eb09be 0x161c07088910a0e 0xa0413e82830956))) (q (q (w 0x59621584588003 0x7741f68323868a 0x10ac25445c58562 0x1714518c393128f) (w 0x171638c85550b36 0x1ac4f8883f02e9 0x17162e288910d1a 0x10fc2ca82cd12ed)) (q (w 0x10ac25284a908ce 0x42e286a70b0e 0x28c41f440018956 0x1a342c3c7190b36) (w 0x9342af880e8b8b 0x6ac2a585a502ea 0x17ec4d9851307d6 0x124c2e286a30cda))))) (q (q (q (q (w 0x78c072868c9123 0x9fc438889081cb 0xa0c149828f0972 0x55c53fc0ef0002) (w 0xb8a546c11f007e 0x2d3618d8b0b8852 0x129c2428469078a 0x293632d8393149a)) (q (w 0xc5c3d489630789 0x258e1f688a50b36 0x1d5c14189f109fd 0x2934140827d0342) (w 0x47c1a782e912c6 0x12ac38b86650cc6 0xfc1318a8d0bea 0x1eb446644ff82ae))) (q (q (w 0x10c0584a4d81c2 0xfc13084fe8163 0xa5e2a8829689ff 0x15461c987df0951) (w 0x1dec2cd89f307da 0x1c4346850b0e32 0x55c308803f14f2 0x98427f86ab0cd2)) (q (w 0x65411b44ff807e 0x2a3625384a501f2 0x263c4a34b5384b2 0x263e12c820516a6) (w 0x8d411980f90f8d 0xfc12c898f16af 0x1bc3b744ff89fe 0x40c242890696b3)))) (q (q (q (w 0x111c21e4b5b894e 0xf0c13c894712ee 0x154c21f4b5d8012 0x30413c8b5d16bf) (w 0xfc0918b5d8786 0x2d8e153827a96c3 0xfee25e83fb0375 0x164a2c3c5871199)) (q (w 0x2d9e0ee8b658856 0x6ac0ba80811046 0x6842c38637052a 0x2da617488288b0f) (w 0x14240ba86470b66 0x18dc46681ab07e6 0xfbc168858707a2 0x7d45b2458788e6))) (q (q (w 0x16a45b6c00916d7 0xf0409085870956 0x161e0848b6300b2 0x13fc0b1803f16c2) (w 0x15462a883e896c3 0x105c24f803316b5 0x12925b7c4670822 0x5cc3868b6f0fbe)) (q (w 0x8b40b78a9f02ea 0x2dbe01c81f904f2 0xd1c1ca82e911cd 0x1cfc1f485510696) (w 0x154638386e90926 0x98c1cb856b0a31 0x1f7a473c7070dd2 0x12a4473838f05d2))))))) (q (q (q (q (q (q (w 0x2a040c2841491cf 0xe4c24f838f05ca 0x15441e583cf11ce 0x2dbc239847107de) (w 0x137c070864d08b6 0x166c28485b30f46 0x61608488cd0e32 0x5cc0ee87df033d)) (q (w 0x2040e681c902de 0x2d8c0d081ab02ea 0x1aac466850b09c2 0x6160c2820d0212) (w 0xf04090878b0072 0xfc5b086ab0246 0xfc13084ff02c6 0x129c22389768aa3))) (q (q (w 0x9e421f843d08ce 0xc9422148e78cb6 0xfac25e823d03be 0x17ac44082b10262) (w 0x16c42af85030b42 0x5cc20485b90b6e 0xfbc23a8b630eae 0xba4473847308e2)) (q (w 0x42413187170cc6 0xa5455986610c9e 0xf041be86690c62 0x984098c6690786) (w 0x13fc01f85510ca6 0x16940e188c2864b 0x70e1c983e90f9a 0x110e28582ab10b5)))) (q (q (q (w 0x5d4040815310fe 0xa0c13f81a10356 0xe5434a81ba8a07 0xfac1f4834b068e) (w 0x17ac2aa859b0562 0x28aa0ddc5070e32 0x2040ba85518356 0x8f40dd85b18d1a)) (q (w 0x18f432285031076 0x1a5651981f901c2 0xe54253847507f5 0xac41f48393072e) (w 0x1e8c2aa859b08fe 0x141c28487190bd6 0xf141668b4c87f7 0x129c254848508d2))) (q (q (w 0xfec34681c31466 0x28cc0fc8695052a 0x70e070849308b6 0x192414a83fb0b61) (w 0x70e07081c30956 0x191a42dc1ab153d 0x216c0ba8173119e 0x8b4158816f03ba)) (q (w 0x142438c84df0aaa 0x8242e385b10012 0x3845198b2903f2 0xf4425584b90c92) (w 0x13fc0b183250386 0x6ac51641c3807e 0x54a2d8c08102ea 0x11ac50148c387f6))))) (q (q (q (q (w 0x25dc18d83c508d2 0x16c446180cb16b6 0x8243d980090072 0xa541e88a331652) (w 0x70c25586a70c6e 0x13fc0b18325007e 0x12a20e1c03f04c2 0x25dc1718a9f885e)) (q (w 0x11a41e2831b1567 0x10ac2524469890a 0x196c519846988d2 0x13fc01f84ab0cca) (w 0x5d25a6c1c3064a 0x5bc0b9801110b6 0x89c3318b290412 0x1e5c32d87170cca))) (q (q (w 0x18c444081630aaa 0x8ec51981f90956 0x70c19284ff169a 0x2d861e88630969b) (w 0x70e0e18b4d0ca5 0x20443f84430d19 0x384281444381c2 0x2042e24b4d83f2)) (q (w 0xa9c13f81ab02ea 0xa0c49185028b8b 0xe5c1a5888a8a07 0x26c43b742e785ce) (w 0x9fc0d581750102 0x2d3441d823d054e 0x19f43838a3303f2 0xf3c173856b01c2)))) (q (q (q (w 0x1c1c37485c50796 0x984491c0e10c9a 0x13fc19281c30d56 0x70e0e18669007e) (w 0xe1400880391549 0x2024253848f05b6 0x1240e6432584b2 0x2a8c2e34aa582de)) (q (w 0x22f42d44b4d8c92 0x2dbe12c8809040a 0x168c0a783d107f5 0x2dbc11a80cb01d2) (w 0x4240918b4d052a 0x2d3625582591012 0x12ac5a68a71132d 0x1e2a4cbc2591012))) (q (q (w 0x202411a80e90246 0xfd25a6c99704b2 0xf0c21f878b11aa 0x2d3410282790246) (w 0x2ce44cb82591012 0x70c12c8809132e 0x1a320e1c03f09fe 0xd3c03883eb0e72)) (q (w 0x1b2c1c9896689ff 0x1dec2cd89f307da 0x1c4346850b0e32 0x55c32b85ff069e) (w 0x265e0b187398d32 0x119c3d18973071d 0x10fc284823b142a 0xf0c0a78a4d134a)))))) (q (q (q (q (w 0x7e4070810904f2 0x24130846892e7 0x8244b98b290f1a 0x20a40ba44698cae) (w 0x16cc0d586cb142a 0x14245b183ef07e6 0x4241e0814f08e6 0x12ac36684691466)) (q (w 0x1a6439c865701c2 0x11a60e186d1007e 0xfc489825916ad 0x70e0e184690da2) (w 0x2d62234c4df1635 0x7e458d473983c6 0x137c0d5828103a6 0x1ce428481dd02ea))) (q (q (w 0x1c4281868d0ede 0x2bd432f8163023e 0x70c35086c70c0e 0xba429284e88a07) (w 0x8f437d89af02e6 0x16cc2aa8881119e 0x1dbc284871903ba 0x19dc37c80810d1a)) (q (w 0x1bf407082950db2 0x48c516875e89d3 0x12ac37e86d91456 0x2d8c292c7010356) (w 0x12ac27481750356 0x140c0ab86430cbe 0x1c04363803f0d42 0x2a8c3c745038386)))) (w 0x17342f286fd0246 0x70c380865f0956 0x140c01f82591012 0x7f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,22746704601116304392393326884278120489669521539103),(1,5111781296415045738971128576794640),(13,12483739734),(15,623996740285017230763056881728),(17,16980246704),(26,1044962122311278786),(27,100065759379479),(31,76170444067908013807312983),(35,1837652272113909830),(45,1139544311891181742),(47,122406174417886809864421391),(52,130302598029450),(54,3579082725447916797969),(60,995414828620726448),(61,23021416341734270991076299172786219886512903479361),(63,19647258430253989441560593),(70,1121497474097004630),(72,3200293065054567012813739536248985118822244366),(76,66498631687124958158471313),(87,56831271426894235268499945912483201058),(88,163425616491775641710397349894),(89,34457485285851971472023562),(91,11142972955474262278158),(95,106115557187614),(103,1012654900665982928595003260938),(114,215421213909578445938898378766),(146,851278746333962378),(152,23021427492106870256321020876292274580715850883102),(158,121508719665298),(159,56825417187140972093505674),(170,170157800778040553344717729201773397532706),(178,16711811248),(180,12550758446),(181,23757471843),(182,1819509228529090594),(184,30243101269526589175596356855149223967),(186,1425454),(187,1324114368627269638),(188,1324114369164140550),(194,6957799532303535395471080415064288518050113500462946854396859343366971423),(209,16241369174),(210,2434136767347830231678982132613144),(211,1342104577746755594),(220,116562259886225),(221,3200327097113337269127989346208660406762176564),(222,100617059246230),(223,455617245211614282398937899022),(226,8782746403573205529156259024199694),(227,8523269561548874842287),(237,2810231487028109251840368735832946092725166145),(242,11419096710951620922172700932881846857446371500046),(253,55617339503370884081901599),(254,12886425686),(256,11289920815357093109778),(271,16980058287),(284,824256600088977543),(287,7158165463547868733606),(325,9335174027361788690626),(331,307039355139028688265558638620),(362,14794739153262386675778),(371,53332153016342),(374,6752197464743073595478),(375,12027736550504451858438),(376,1040455772226904199),(377,13423403142),(378,1139547611231355057),(381,13283268087715086483494),(384,1139538262496772240),(386,133606166700233),(387,1990887),(388,76473745663655377353769117),(390,136903225057464),(396,181424519471114),(401,16711549009),(402,5111783779548679231942298262708362),(409,124258371461295),(424,614076294824792143568011190289),(431,1139547611231576264),(432,16980541533),(433,1522279351851835410),(436,133055135768722),(443,133605831155925),(444,133605831123122),(446,16241369118),(468,4462635252792845092617313580171417),(477,309521584144439989845096759330),(479,1139547611231699126),(491,121509458231453),(495,1612380482799722566),(504,74957828291419568188260376),(506,16242229475),(507,136355885244595),(509,47691105124374883174325268776204337174),(525,197919140266056),(526,8154438278260953989296),(528,127007083331729),(545,215421214130975408019552419871),(552,16980582430),(560,93696068076206599713513494),(564,1896107256035295254),(572,13872496542212319518776),(575,188022327369750),(576,13724936101522781667380),(581,1139547061408858300),(582,14295900304),(583,9298262511619103187123),(584,9150688559029829476539),(592,129757875871889),(600,224308694499386),(605,41875712380232054804386023727495389271),(607,8929066404872709161106),(609,1585335794821431325),(615,117570471175457090184601610),(616,4464580488031405129753),(617,163425615864559321056148537350),(618,1747451634491162658),(619,526953045662466066),(620,14942159955973048975366),(621,15089733908562725388294),(622,1842027226665943074),(623,3449143),(624,3481903),(625,3514655),(626,79170608947215),(627,124828527693181698831540238),(628,2776651054120411202542239552152652441790439453),(629,3285257),(630,3350793),(631,3481873),(632,3514641),(633,1769969632628015138),(634,1121523314298642585),(635,3514649),(636,3547417),(637,3186971),(638,176473696845838),(639,3579082729297818148881),(640,11289970354952994185234),(642,31074436817978732938094577220573659152),(646,1116998272918749241),(647,3547423),(648,1679530),(649,1805998429646979106),(650,14499591248083033849922),(651,219910647988282),(652,222109671243834),(653,1139547611231617208),(654,3186983),(656,3186987),(657,11031450212346624032774),(658,623979815139061684867953729632),(659,828762948495417479),(660,76473745632138427104772241),(662,19647258430254539801411598),(664,3547439),(665,3186995),(667,1819518576525467666),(668,3055923),(669,2892087),(670,133605830877331),(671,299601136580997818730529767462),(674,3547447),(676,297135834677153679078179749912),(678,3416379),(679,13872496542762075086873),(680,9298023807094151676058),(681,124804368777350),(683,623996740285039763058804392023),(687,3547457),(688,3187015),(689,34458075653734221088358466),(690,307039356319737415769300418588),(691,3285347),(692,1089973376754573487),(693,14942313105852063088706),(694,15052993570294320398402),(695,3318109),(697,12212194982943049449538),(699,3383631),(701,360328654200455182),(702,3514703),(704,3187027),(706,80273610948643),(707,1544941846653661029501412987817426111463463428685010837535),(708,13557383267),(709,4464634531228745654297),(711,101167350997015),(713,1121523863584702640),(714,1851597),(715,80273610948675),(716,80273610948709),(720,3514721),(721,80273610948638),(723,1035908187906162790),(724,1089951383434608754),(725,91283197404676953634848785),(727,869297544366366874),(728,842252853971247119),(729,3449191),(730,941305654340567110),(737,127008761258182),(738,2810232848157576935586062081542329324072787999),(739,702641815480746012),(740,1116972981198831736),(742,100617327452256),(743,1099011912292032595),(744,657604719695413264),(746,4464634536726975152184),(747,133606233923784),(751,1012721393541574235948121825294),(752,106115221422225),(753,1441187618846343197),(755,238048629981232),(756,29319845722911877269700630),(757,3416445),(758,16309346502),(759,2810155262947090614546431172758010517900681233),(764,3793266213131320988862211062169616),(780,16980574425),(794,76169411027719688576778336),(799,1292661194280861752),(808,108208048306936699987214366),(821,136904701247569),(832,1139544311153189066),(835,157240296464398),(838,1288077325875011598),(839,111610229211166),(841,121510599205058),(842,1544899193732812200370807788415578157926593809238651559964),(877,1950089428668399638),(906,16980582616),(907,15503171614),(908,3383583),(909,2629919),(910,9187451427393683931302),(911,1445681871819456550),(912,1616858794464968760),(913,2398328957551734079502),(914,102816283074587),(915,3449209),(916,8707800018039761018936),(917,4464634540573453647920),(918,1292599621294161976),(919,133606233923782),(920,3383599),(921,207260022390798),(922,1139516821147566234),(923,4464634536726706651192),(924,2398346971400487747601),(925,194065882857486),(926,175934544551992),(927,3579082725447916797974),(928,36573843430029008950460454),(929,3481959),(930,100617260687510),(931,12282380438),(932,226505905602577),(933,238046348001294),(934,102816082608270),(935,11142297321521979711530),(936,792372905941800154085466693646),(937,16980320457),(938,2482463),(939,94012136865822),(940,828762948696744083),(941,15839346883),(942,1933507),(943,8965991420966902775942),(944,11437526296992653131814),(945,1441218405574606903),(946,96723363592974675926261820),(947,29319845722916825407545361),(948,1288059732078305294),(949,16980443344),(950,16980394186),(951,2398346971950243561486),(952,851266649557827642),(953,136905573990601),(954,80273610948694),(955,176478126538832),(956,176478126571600),(957,3481935),(958,12953518240),(959,2951812344557387202574),(960,157786428899408),(961,106663165255814),(962,851266649558089786),(963,107214867226682),(964,1288077325875011601),(965,1134987379708313724),(966,864771402066083904),(967,80273610948704),(968,837749804301860922),(969,124257901691054),(970,11806780977473848311855),(971,3383607),(972,4464634531777360658488),(973,1896143544348737592),(974,12728703817006916894786),(975,1544765462205054998),(976,1292563883072208918),(977,3449175),(978,2810143),(979,1292581477405999126),(980,3383639),(981,188571210792974),(982,1292563883072307222),(983,1292563332980850710),(984,100065961238662),(985,819735405792378934),(986,333304857412976654),(987,58031686328785630658740238),(988,1116998272918667321),(989,139103053611202),(990,136351656386614),(991,2892119),(992,31133086873863885886242833),(993,14315123807345938333762),(994,12617998475),(995,136903694680231),(996,1139516821147631770),(997,103366643826827),(998,3579082729848245289008),(999,6899852479376994861102),(1000,102816149790886),(1001,106115490054319),(1002,37783396393906147640705080),(1003,2398346971951317434382),(1004,184174707933264),(1005,544988887064846350),(1006,1540350375411367958),(1007,1135044010932404326),(1008,1139547611231748312),(1009,2744607),(1010,396360752371515406),(1011,10551794345579810906126),(1012,139101979672721),(1013,3247018808625449869326),(1014,3579060207452397428761),(1015,1040432130981970062),(1016,138550747488286),(1017,1134992872366907451),(1018,8929061886975671803965),(1019,15503745190),(1020,783706608773414958),(1021,7563885732483294199948),(1022,842269899086766219),(1023,1771099121151404851214),(1024,13960085671),(1025,106114617491598),(1026,106115154436238),(1027,1035930179346415643),(1028,842274297670213779),(1029,14564270256),(1030,56524071293059637779308640),(1031,1441187618644942865),(1032,6494024117452704669832),(1033,226503757889592),(1034,1400645325454360590),(1035,2028448957264014187361744988487686),(1036,247607957051759257103510880262),(1037,13724936101522781741108),(1038,13872496542762679066649),(1039,1135043453391888414),(1040,15839395889),(1041,2398346971951317467150),(1042,1116976274834137143),(1043,846779546028187787),(1045,15167774859),(1046,11806461178466844139537),(1047,16980394154),(1048,102816149790862),(1049,11807055738833969094712),(1050,16980541660),(1051,864757652734271518),(1052,1116999922856960055),(1053,2398346976349900914710),(1054,139100838338653),(1055,11745443982),(1056,134706416476306),(1057,12953551031),(1058,100617059246103),(1059,227054520451086),(1060,13209008281837885997126),(1061,23020791914062566294126521312022847723814878109761),(1062,1139544860908855483),(1063,9150449786876590481433),(1064,1933520),(1065,13872496542762007986201),(1066,93698650796001910482845718),(1067,136903694680169),(1068,16712106200),(1069,842269348726972551),(1070,684627416971264024),(1071,2250768520160596975638),(1072,792338148918752470254725029918),(1073,136355885326525),(1074,12953551008),(1075,1094477526070509718),(1076,1094477526070542490),(1077,139102785208514),(1078,14564253847),(1079,1585320401323089945),(1080,102815813992463),(1081,3247018815222519644182),(1082,157786428899416),(1083,1288077324264357913),(1084,1094498968359362743),(1085,129757875871910),(1086,134156727935186),(1087,2066283061724846407694),(1088,1441220604597829661),(1089,133603213631627),(1090,15839584449),(1091,136904701509808),(1092,1121529913046376658),(1093,3579064714900986707990),(1094,869297544769020057),(1095,11812020305),(1096,1526505505524488342789431024158163173921692493258598580238),(1097,113650833896797565388070937),(1098,157786428866640),(1099,3579064711049407315982),(1100,436897544447148049),(1101,1288061931101593622),(1102,3579060201952221806617),(1103,16980394189),(1104,15167996043),(1105,15089999657227778498594),(1106,436897547735875654),(1107,1094477526070411403),(1108,1094421992142397479),(1109,103366643654795),(1110,3247018815222519611406),(1111,3579064711049407315990),(1112,3247018808625449877526),(1113,3247018808627060531226),(1114,16309346487),(1115,193522167455817),(1116,3514711),(1117,4612122915974116999197),(1118,12282175623),(1119,343045835818860992656294989149569322319903),(1120,123314123386402266510065730),(1121,338951812232699151307181940703424116080654),(1122,136904768684215),(1123,193528609906780),(1124,873799495061995695),(1125,1540287703315832914),(1126,1288077325875011610),(1127,75264598429068667330437265),(1128,100617193570454),(1129,136904701657304),(1130,1040432681274515591),(1131,1139547611231781084),(1132,827035228849661836432723279902),(1133,9335174031210750476482),(1134,3894579207206020018974475038351377),(1135,9298276039463033012434),(1136,1441218405574606873),(1137,4464634540575601393744),(1138,129756130836625),(1139,5050921691226012431959555369541662),(1140,436899746356125713),(1141,16712040656),(1142,360326455177199633),(1143,851278747542053002),(1144,136904701575351),(1145,139104530301141),(1146,3579060207452397232153),(1147,11437373169657520209951),(1148,116561857282242),(1149,193528073035864),(1150,102816283967515),(1151,4464634531777360658457),(1152,157232243359761),(1153,101167352135815),(1154,1121530462130938039),(1155,116560246309013),(1156,5276061572045281157142),(1157,1139540462862344379),(1158,1540347076943732758),(1159,626471715292707876371197075512),(1160,194068164870200),(1162,7158129430352400441490),(1163,931027632943218496799532130360),(1164,103674724075314193145274424),(1165,7626953570371634206016490371997718),(1166,10589367913558135283737),(1167,1441253593973268509),(1168,2028404384168270133653786572439558),(1169,23021427492106870256321020572990908520783403212831),(1170,103366643826845),(1171,1139547061408727245),(1172,100957333674372041076719688),(1173,16980246633),(1174,1094477525197996179),(1175,9335169527061367455961),(1176,15839338695),(1177,15839338672),(1178,127557309046929),(1179,9298276039463368556754),(1180,1044962122311344322),(1181,133606502359242),(1182,511805285337479959051515661745160391819330),(1183,12618099930801560543254),(1184,1012735900393173226457181380626),(1185,103375628089503363965288518),(1186,337592013250731047249431068704931729235985),(1187,16711876792),(1188,106114684551321),(1189,29319845722916825340444701),(1190,1585333595798167632),(1191,120960373448843),(1192,113652309244507546731610184),(1193,1067477921022230682),(1194,16980345020),(1195,4464548965583463874585),(1196,139102986444987),(1197,14352192925980401221638),(1198,826968127563246703680042491922),(1199,2072784),(1200,2072657),(1201,66496602112876855356424262),(1202,1540287703315832854),(1203,136904701575321),(1204,1094477526137757862),(1205,139103724765385),(1206,828762948562706567),(1207,55012581810496695578968118),(1208,139102181138577),(1210,1508732266602610702),(1211,1121515617918664857),(1212,15570698321),(1213,1121523865061171353),(1214,1089974476467519658),(1215,100617126535307),(1216,1288059732078313497),(1217,1094478076094898330),(1218,76473745668182069678317762),(1219,2066283061724846432270),(1220,8560284662281073656002),(1221,136904768684225),(1222,9335174018565091754189),(1223,76171513956544093009223833),(1224,9298280542513307263160),(1225,1612413468148555814),(1226,30225285546889652440678410),(1227,5050795415296416854775703093829696),(1228,4612122915974116933661),(1229,9150404751430072582169),(1230,237501021913168),(1231,102816284008602),(1232,1589827299149742094),(1233,873792346357121158),(1234,133606166577322),(1235,193520556802065),(1236,102266796220470),(1237,123615100291544634567647238),(1238,1441220608355999797),(1239,117269494144196338226946082),(1240,122105197422654854925770786),(1241,819734303528853558),(1242,139100771664029),(1243,66498668621096019569139729),(1244,792729752825897095),(1245,103366643802266),(1246,133606166700245),(1247,96218408689806),(1248,12953264273),(1249,76472675500278829288685715),(1250,1094501717608333506),(1251,127005405601962),(1252,102816082411559),(1253,41874576552913337690645148595244245039),(1254,1950150451093954574),(1255,571996609764109550677930729494),(1256,114912589840528),(1257,873796744135131270),(1258,8966135548799832473746),(1259,2028404386888390116771249403281414),(1260,8929066404873044705419),(1261,1040432681274695830),(1262,6567734513308464062525),(1263,16912957470),(1264,15503999174),(1265,55617339958289979032076423),(1266,12987642814170781196376),(1267,19647258430258388293517350),(1268,2028404386283927224983282201542662),(1269,1035927976296177703),(1270,136904701657254),(1271,86745039788356957804961848),(1272,9664061455),(1273,1504258906229702670),(1274,5111711970866040685487522242003084),(1275,3800425643782212624398),(1276,12617969311018801094687),(1277,5771747343),(1278,16912957536),(1279,19647110851798349423779854),(1280,136905574121649),(1281,136905574211810),(1282,3209985700644520189966),(1283,12987629351754437238876),(1284,105557411618831),(1285,7158183480145401471146),(1286,126449676247070),(1287,1135043461848514738),(1288,127008760971398),(1289,133606166544550),(1290,126456722677824),(1291,133606233923750),(1292,12416573610),(1293,127008760971335),(1294,8929070911221921038482),(1295,16980443312),(1296,193520556769297),(1297,1139547611231781052),(1298,7711202946904431976470),(1299,136902151110816),(1300,96768768483463),(1301,9298023807093816131738),(1302,96218677125255),(1303,1445687919401754646),(1304,16711614553),(1305,9298023807094353002650),(1306,1139540461520175292),(1307,136905573728423),(1308,1135044011536875687),(1309,134705611301043),(1310,1139516821147680944),(1311,7140235206648326674794321335689230),(1312,136905037242544),(1313,16240828446),(1314,6862981522973755818122),(1315,1139547607875936432),(1316,16980541628),(1317,16911917086),(1319,1121502422369714342),(1320,9150404799260976144438),(1321,74959009283906837427200087),(1322,1121523865061171383),(1323,10201538649),(1324,16644243545),(1325,12322888965331752443921),(1326,106115154436256),(1327,134704335896755),(1328,1612345848116207654),(1329,1089954680358510679),(1330,96768768655499),(1331,1089973376754573478),(1332,9150449805020680085568),(1333,15503081502),(1334,15637799054),(1335,127555698098265),(1336,76171292618135405923106970),(1337,157233317142550),(1338,157233317142554),(1339,235851754471512),(1340,1134986279256858705),(1341,702640713217220636),(1342,623996740285039759210514096248),(1343,2776697339003455126024576035678481505086611487),(1344,1135033558256771143),(1345,193519952723998),(1346,101167351849095),(1347,7158129430351393734795),(1348,1002817873227291193748928831502),(1349,129757540204718),(1350,9187577528183787102361),(1351,846779546229465235),(1352,127558583976107),(1353,1094477526137757873),(1354,136902151209135),(1355,873801694353686703),(1356,123615100178952994481725446),(1357,1932092074401251350),(1358,1288077325875142687),(1359,136903694819512),(1360,1094478076094898346),(1361,1094477526137757831),(1362,11142585547498675355659),(1363,824254950485901447),(1364,1017916331868340363),(1365,1040432681274720431),(1366,127005942538390),(1367,127008761110662),(1368,1022438075786420378),(1369,9187433423991565910169),(1370,183632468164622),(1371,76171514204269011489194167),(1372,1135044011537268920),(1373,1135044011537260737),(1374,7158178970498392998043),(1375,11437499272096421175318),(1376,136129065422557340740153045025876504428561),(1377,1139547611231748280),(1378,16980443329),(1379,16980582593),(1380,9335147005761876787345),(1381,1360112928808026129),(1382,133056343523430),(1383,100065758928919),(1384,1139532212565377168),(1385,102264782405655),(1386,9150620988537844391975),(1387,117570471193471488694116358),(1388,1504242962169978911),(1389,12322888959833321889823),(1390,11437373169657520111647),(1391,1734183115005848895502),(1392,19647258430254539801444390),(1393,886466019706627002018637856799),(1394,139104933011640),(1395,101167351906439),(1396,463045192032744552131226492942),(1397,136904701575361),(1398,216198623187427350),(1399,16241369184),(1400,15975272211790069809183),(1401,2398328957001978265617),(1402,6442901527),(1403,138555110088899),(1404,1099011913835569335),(1405,1288055334031802385),(1406,122408351372412926619615298),(1407,123315045737123898500644930),(1408,837770698042949747),(1409,8929174477518729814162),(1410,842258352268427350),(1411,842267148361449502),(1412,96768768458891),(1413,1121524414548639938),(1414,702630267856855126),(1415,53337808931681922090703361708397002786),(1416,108816533228413648200589350),(1417,136905574113464),(1418,136905507004591),(1419,79171347464273),(1420,1139547611231740086),(1422,106114684526745),(1423,96768768655375),(1424,9335146981571814932537),(1425,1010195645752699359689353789506),(1426,16980435120),(1427,1693488165703065656),(1428,9298023807092876591243),(1429,227051231723534),(1430,16980082845),(1431,9335174031209475358873),(1432,139101241573552),(1433,139100838821974),(1434,134156727853234),(1435,1860019085119840278),(1437,139104932913328),(1438,16241868886),(1439,1121508470421913753),(1440,1139547610828783769),(1441,16980344949),(1442,1139547611231649980),(1443,56524071293059637711331359),(1444,139101174464688),(1445,1139544309408071825),(1447,1139540461117472944),(1448,136355683213432),(1449,1121530459916083353),(1450,16980123753),(1451,9187307311656053514393),(1453,5050921695457142097615672568889480),(1454,75262532182054981627748490),(1455,909820593016225926),(1456,702630267856855070),(1457,9298023807094353117340),(1458,136902218285232),(1459,136902218285105),(1460,13208332681419566800943),(1461,136902218285201),(1462,136901546877063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082594,get4 s2082594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75a0e1c4690a11 0x2baa15bc27f056e 0x1ac34644698726 0x1ac0b788028a07) (w 0x7e4070868d045a 0x2c4c23384108bcb 0x19de1cc83e888cf 0xfa4414c3990c1d)) (q (w 0x29ec4a64913934e 0x29e44a649738c96 0x244c4b983d10e26 0x293612d87d2934f) (w 0x182a575c1f316c9 0xe4c4bd841f069e 0x286a58dc3eb07d2 0x191c1a08a1b87e6))) (q (q (w 0x2c6c1e88a7b0c92 0x166c116816f02e6 0x142c38c84df0ef6 0x2ce6070868d0a12) (w 0xb9435284270e5d 0x166c2bb834114b6 0x1a9c1e88b4d87d6 0x2ce431b85fb1366)) (q (w 0x25ea59cc1f913e2 0x2d661f483930856 0xcfc35283171349 0x1a9c03889f30356) (w 0x15dc2f285fb1366 0x16942cd850f0a8a 0x29ec51883ec8bcb 0x5d42f28b5907a2)))) (q (q (q (w 0x179612f84ab1672 0x1c3417287df0829 0x8b44f9834102de 0x142428584df0ef6) (w 0x29e407080710d1a 0x7e42f286ab0c22 0x25ec20c8a608bcb 0xfa458d839302e6)) (q (w 0x142438c85b30b36 0x2d34353497b8d1a 0x27c44bd85fb1366 0x233443888fc92f7) (w 0x6ac47e49a58d1a 0x143c4d285fb1202 0x25ec0ba8b590b4a 0x13fc30848fd8956))) (q (q (w 0x23f647e897b8d56 0xe4c1f987c7082d 0xd041f6864705ca 0x1c643bd859b13e6) (w 0x19244d280710a16 0xf4431b85f314f6 0x11a438649a58956 0x1dec2cd89f307da)) (q (w 0x1c4346850b0e32 0x2694355861114f2 0x5740ac85e511fa 0x239c15b446984be) (w 0x5d43ab831704f6 0x27cc52d833d00d6 0xba41f5859b0aee 0x12ac3318665069e))))) (q (q (q (q (w 0x2fc5b085f50e2e 0x98c12f84690cd2 0x5d212fc15d02b2 0x27c44388109056e) (w 0xade34688cd00d6 0xd0435282e50bd9 0x26cc353807113e6 0xade25582b70bf6)) (q (w 0xadc35587890c21 0x16942cd850f0aee 0x29340ba42b7934e 0xfa42cd857714b6) (w 0x17d438b83990cc6 0x19a405f866716c2 0x5740ac825f056e 0xade1c4834084bf))) (q (q (w 0x27cc0658aad0e11 0x166c287857702a6 0xf441f584698b4a 0x1924306834f00e2) (w 0x1c322f2c2050956 0x54c4f980cb155a 0x16942cd850f0aee 0x278a473c0710f13)) (q (w 0x21044a7878b1472 0x239c1f68393120a 0x8142f2861114f2 0x944404815d02b2) (w 0x16a22f2c03f04be 0x17945ab48e78956 0x179601f825f04a2 0x1bc402c80502e9)))) (q (q (q (w 0x1c423448fd80d6 0x12ac30689a7069e 0x29e43c44469840a 0x11a430888fd134e) (w 0x1ac4f8880488d3 0x269c2d2850f02a6 0x11a43c4c2350196 0x9440ae81590bca)) (q (w 0x268a2f2c03f04be 0x8d413e827b01d2 0x179405f865b0fe2 0xfc12f82511012) (w 0x119e20f84668bcb 0x1bea402c1e70fa1 0x5bc345817308ce 0x119e577816f100a))) (q (q (w 0x7b43e9827303a5 0x137c233822c900b 0x1c04038868d0a12 0x197c35080e10c0e) (w 0xe14236446783f2 0xe4c1ac8103126e 0xcc014838f0722 0xfcc508841705ca)) (q (w 0x5cc40281748053 0xa4577480582de 0x8b40b788050df6 0x1a3428484df0f46) (w 0x181c380846700e2 0x7e432f86a101c2 0xfcc4f6402984b6 0xc5c0d0858888cf)))))) (q (q (q (q (q (w 0xba456d81cd0812 0x127c49c458982e6 0xfcc2338a030f8e 0x1e741d544678db2) (w 0xd241c7839106da 0xd264f982e9069a 0x12ac37d84670df9 0x142c3d1877b0692)) (q (w 0x124c038868d0a12 0x1c0436b86f901de 0xf121a4c6a101c2 0xd640d581ed157a) (w 0xd0c1c88175062e 0x38436c82e90b12 0x9f21a6c60700e2 0x11bc1bc83c10922))) (q (q (w 0xd3437d83f308e6 0x1e8c2d984e10ef6 0x1c434685090a16 0x1c041a48aef0c0e) (w 0xa432f86a10c0e 0x96c01f815d0bca 0x1734380434d807e 0xde657487ce86db)) (q (w 0x3a440688fd0502 0xdb41288809046a 0x1794303865f069a 0x105201fc03f02ba) (w 0xa3c448434d884e 0x21c407780010526 0x265c4bd83ab878e 0x4ec09a827f078e)))) (q (q (q (w 0x13fa233c03f02c6 0x5a2248c03f078e 0x9fc24887bd128a 0xfc0b1813b026a) (w 0x14ec114416988ce 0xe6412185e88923 0x1b44355871301c2 0x119c0b4800289ff)) (q (w 0xa5404088c28007 0x124c1dc83c70d2a 0x15440ba80e10956 0x2db43c641698772) (w 0x5a436682091652 0x10720b4c4ab0772 0x208c1bd869303ba 0x6ac065817516b6))) (q (q (w 0x16c451588c30342 0x2ca43d980090072 0x18dc35382950412 0xf1c25581690d32) (w 0xfc00181570772 0x5a42e286aa82d3 0xc0ab83b9078e 0x212c0ba4169807e)) (q (w 0x5c600f826302e2 0x2a7420eca7d02e9 0x20ec255823d0376 0x192c354829501c2) (w 0x13fc0b886e50e0a 0xc0ab8169003e 0xe0fc803f078e 0xf6c1eb8977153d))))) (q (q (q (q (w 0x5c632d816302d3 0x1d0c45c87dd0ca1 0xba411685410a86 0x2664198882088cf) (w 0x2d6c1c9869312ee 0xe40b984670196 0x28ac59485a30eae 0x1c5c33286630412)) (q (w 0x55c09886310956 0x7e401f826302e2 0x194c32d86570cd2 0x21840ba40398006) (w 0xacc2fa88dd03ba 0x1694318855f02ae 0xe6412183e91176 0x195c32980390cce))) (q (q (w 0xfc1e380030cd2 0x4ec09a827c8007 0xe41dc8a328073 0xe01f80030073) (w 0x1bc414413184c2 0x7642d0817507d2 0x2814114806b0a86 0x1f440ba417181c2)) (q (w 0x5c42fd87bd128a 0x8ec01f83c702ae 0x4c40cb819103f2 0x20420e41718006) (w 0x58c25d86a9140a 0xc11d81f902e2 0x157c43041318262 0x23741f481750b4a)))) (q (q (q (w 0x9840cb86670732 0x195c1e381570bea 0xe64130866682e3 0x194c0b886311176) (w 0xe409886690cae 0xe01f80030476 0x2d4c098c381091d 0x17ba0b8c03f0006)) (q (w 0x17442e482098732 0x244a20ec527104e 0x1bc0f181c50b4a 0x17e2233c3990c1e) (w 0x13fe0ab80030bde 0x13fc1cc84670d9d 0x55c20e8175078e 0x107601f80030276))) (q (q (w 0x82630882090e25 0x9540ab8003083a 0x1076001820302e2 0x58c00181db117d) (w 0x1c4a0edc171083a 0x13fe25d846796a2 0x1074001820503b6 0x5c601f803902e2)) (q (w 0xe40b887f10005 0x9445464003807e 0x5c423487f082e3 0xfc0ac815d0262) (w 0x4c6001825f04a2 0x3e405f87c70f11 0x4c411a823304fa 0x57412f82510772))))))) (q (q (q (q (q (q (w 0xe01f800302b2 0x6ac345806f01c9 0x4d413f86070342 0x197c363813b02ae) (w 0x1a2a072c03f0006 0x190c255852509d2 0x197c363870102c6 0x1a82072c0e50006)) (q (w 0xc38080e50b9a 0xd440ab860681cb 0x3942e680030aae 0x2bba072c0030e02) (w 0x39401c413188e2 0xdb40144039807e 0xd2443181308053 0x9f432f83b50e02))) (q (q (w 0x22f41bc40e58772 0x9f415a80e51012 0xee403880290502 0x197c01c815d0c0e) (w 0x20ea001c03f0006 0xeca014c24101aa 0x129c252837b0622 0xfe0fa84588073)) (q (w 0x19417140e58856 0x20944cd861a8263 0x2094427861e826b 0x2b3c06a861482e3) (w 0x97e255862e83b7 0x1dbc15782471361 0xad60698a72848f 0xd260f4817b03b1)))) (q (q (q (w 0xd460bd88d103b1 0x3140a3844900cd 0x2d14266820d0016 0xec130810280cf) (w 0xde60da81c8828f 0x168424c883d07d1 0x10762ac855d0e4e 0x157c0e2823b101d)) (q (w 0x95411a446983c6 0x11d41e385d48a4b 0x16c626484cd0a77 0x47c033c06704f9) (w 0x17160b183dd053a 0x25da2f2c4450005 0x17be23685e985a2 0x27a2fcc31b0789))) (q (q (w 0x1ec4015844d0332 0x98401d81470952 0x169c17488b2828f 0x24165840f0f66) (w 0x51c1c98977093e 0x1a426584890192 0x10cc08483b90242 0x112413d827d0f96)) (q (w 0x13341dc827c828f 0x120c59a88d6893f 0x10ac0fa84548ca3 0xc2e285e50d17) (w 0x78c03988228bcb 0x1be61a280228d2b 0x20b23abcb410d15 0x1dde1cc834f0eee))))) (q (q (q (q (w 0xf123b3c2830ecd 0x13341fb8435886a 0xa7408f84cb04fa 0x199a1fbc9b507ba) (w 0xfa3c4c6a9153a 0x12741f68419068a 0x15642ae87270b42 0x1e761cc8243055e)) (q (w 0x1eec11684a115a9 0x1b9c24f84cd03f2 0x27cc38547cf8d52 0x115c22a83450846) (w 0x1f3c141876f03ba 0x142428584df0ef6 0x199c3c4808101c2 0xa0c3ce47898d52))) (q (q (w 0x16c61cc82430b62 0x108c1f689a10d49 0x1f3e22b8455068a 0x16c4329808103ea) (w 0x5d422287890732 0x117420d893c8fbb 0xd1c28a85bd12a2 0xfb41f4836f05d2)) (q (w 0x1e8c2cd89f9071e 0xe6428487190e4e 0x1a64070868d0fb6 0x1b0432b8a090d9e) (w 0x5d425987dd0d92 0x1f76222849e8a2b 0x1c642aa82af0506 0x38443f868d03f2)))) (q (q (q (w 0x1b1c350850d0102 0xfdc0b185150cbe 0x14560ba80030bca 0x2d1426688410869) (w 0xf7414e811f0996 0x96455945e5936a 0xedc1ec83810eb6 0x10f21c0c4cd0992)) (q (w 0x1114345475b863a 0x20360748ae6900b 0x1f143c7482584b2 0x17944028162904f) (w 0xc28a82591012 0x20f65a084549053 0x122a420c3b912a9 0x213e102884b888a))) (q (q (w 0x2d7a420c84104fa 0xf0c13b82751206 0x289433148618246 0x1540c78183013e) (w 0x199c2d1839900a2 0xa0406580f7168e 0x8144b48aa3046a 0xc74008409f9012)) (q (w 0xfd421f8871859a 0x202411b88bd0306 0x1174384489184e6 0x12541c7838d05d2) (w 0xfd441748bf8732 0x1dbc0ee819f0846 0x11143ad48dd8102 0x8c446e85a311fb)))))) (q (q (q (q (q (w 0x224406580f701d2 0x2024001828304e6 0xa045a38b0681ef 0x218404f80f71206) (w 0x202400181751082 0x1f14406878c813f 0x23f43c640f79012 0x21845a388bd04e6)) (q (w 0x5d404f865701ee 0xc41483f702c6 0x209a04fc5151012 0x23f207bc809117a) (w 0x2d1c3c7880d84e6 0x197c07b8861117a 0x14540ba8809013e 0x27e28a82550006))) (q (q (w 0x241a07bc2950edd 0x1f9c0e54385870a 0x157c298850f101e 0xbe40d2451583c6) (w 0xfb418f83c9034b 0x169419f834107d6 0x1f9e1a785150afe 0x1a7c37b865d0c0a)) (q (w 0x3bc36986ef0d8a 0x5d44f88493013e 0x69a414c09f0dda 0x5cc0e681510092) (w 0x23429085310a1e 0x7740ef89af0b4a 0x22ec4cc83e9047a 0x19d437789470726)))) (q (q (q (w 0x98404086f707a2 0x1b1434f865d0c82 0x55c376808d84c6 0x20a60ba809f1052) (w 0x2bfc34a804d09b5 0xcfc45b83eb0972 0x15fc2d280d701ba 0x27c428a834f15e6)) (q (w 0x197430286f50f72 0x1bb4362869f0dee 0x23f636986ef0cea 0x43406e8347102d) (w 0x5440a983eb0216 0xe7c1d187190b42 0xf4445d85550aba 0x1ee432080811102))) (q (q (w 0x1a7c37b865d0dea 0x1b4c37786750d8a 0x23f40ab86ed0217 0xe7e0ba809f1052) (w 0x14544ce43a38b8a 0x6d414b45c5869e 0x19e14e80669053 0xac40e482491051)) (q (w 0x20a62af8531101e 0xe8c47ec3f702c5 0x1b645a043a3873e 0x139e2738554920b) (w 0xaca49bc6d50ead 0xd1c59144e789ce 0xfac1f48a9912f7 0x1c642d08151116e))))) (q (q (q (q (w 0x2cc24cbc5550aba 0x1b54273899b83ba 0x15b24cec1750102 0xfa24d0c3cf0796) (w 0x26844bdc3eb12f6 0x54445b80dd1532 0x157438c85a102a6 0x267414182af0aaa)) (q (w 0x1ee432e86410102 0x1bb4362869f0dea 0x5d436986ef0cea 0xe8c0ab8937133b) (w 0x2d1a1cfc09f073e 0x96432e811f131e 0x5d41cf809f02c6 0x20242f281628747))) (q (q (w 0xe8e1cf83a304b2 0x29c44c7caa31609 0x96440486f70346 0xe7c04f893702ae) (w 0x228c34a43a38746 0x28fa4d1c27f0342 0xa0c158855b09de 0xfac57f84ed1346)) (q (w 0x11a42bf85a5116e 0x1b4c077865d023e 0x1bb41a786750dde 0x1b140b181e300e6) (w 0x273411b49a38c0a 0x23f437b49a58b4a 0xe8c37a839f1346 0x219a47ec09f02ea)))) (q (q (q (w 0x3dc06587458e8a 0x3de10281750102 0x8ec404898f168d 0x3dc0ef8b0f1102) (w 0xf4425586f3040a 0x1bbc36986f7052a 0x3de0ba86f50cea 0x13742d288b712f5)) (q (w 0xa44273823b038a 0x25ee0408283051a 0x265c39880210395 0x25ec158876f0aaa) (w 0x774599497b8102 0x25418e805c931f 0x2ba41398023012e 0x22f440487750246))) (q (q (w 0x7744c7805d84aa 0x19d437786d312f6 0x197404081570c82 0x22dc4d0409782ea) (w 0x54438c84dd0b36 0x2041468291025a 0x8426d89a0931f 0x72c45b80ab021a)) (q (w 0x1c6439885a102a2 0xac43b785550aba 0x22da4c7c081131e 0x5442b587190b36) (w 0x204146812d1362 0x25524cbc3cb079e 0xf1c4c781dd00ba 0x197404080f7012e)))))))) (q (q (q (q (q (q (q (w 0x1bd447e81570c82 0x1bbc33a86ed0d8a 0x27c0ba839f0da6 0x78c414405d8746) (w 0x7d44008236812f 0x38439c409f84aa 0x181c35a8289073f 0x2421d1c7010d42)) (q (w 0xb9c0f24801847a 0x1afc0f2c0e1069e 0x19bc35786b70bfa 0x99c39c48298d2e) (w 0x12b427086110b56 0x27c4070868d0a16 0x23f625686aa8b57 0xe8c4f888290b56))) (q (q (w 0x16ae4ef83a383fa 0xd3c0f1880115e5 0x1adc2fe80e10d1a 0x1a5c35a866f0d5e) (w 0x99c0e4480193e2 0x268e0f187391053 0x18342c48b190c15 0x16cc270877b1346)) (q (w 0x1a34284850b095e 0x20d24e6c9f101c2 0x12bc35389e38906 0x27b640083dd139a) (w 0x11442d581fd02c6 0x16ae02e81750b56 0x25d60b9897513e5 0x1c641fd8555123d)))) (q (q (q (w 0x2041e8829502a6 0x195435f863901c2 0x10842eb491f8d2e 0x1dec2c487df0e1a) (w 0x77438885b309c2 0x12b425785090a16 0x384040868d0ede 0x23f43f98a4b1407)) (q (w 0x107c503491f923e 0x8ec26e86b91342 0x19bc3ff872302e6 0x1ae2503c6b70d5e) (w 0x26840b983eb0cd6 0x77415584dd15ba 0x19bc1468291140e 0x38417386b70d5e))) (q (q (w 0x1c642cd850909be 0x2302335c0810d1a 0x26841f483eb072a 0xabc0ef823d09ba) (w 0x15542cd866b0ede 0x38434682e70e32 0x1abc35b86390102 0x19ae34b86550cde)) (q (w 0x99613382650885 0x138428485b30b11 0x204346850b0ef6 0x146c1a985e89183) (w 0x2cec3848023077e 0x77411d88c1077f 0x1554132876f055e 0x20434684af0e32))))) (q (q (q (q (w 0x27ca2f4c45101c2 0xefc01188c1868a 0xabc0ee823b095e 0x1dec2aa82b1077f) (w 0x43c0a8850b0e32 0x194c31b8081050e 0x5d448f866b0bd2 0xa1c5014a0782ae)) (q (w 0x197c35a86430bd2 0x55c0ba8a070d42 0x16ae02e81fd0b56 0x268c30782650ec5) (w 0x142c38c84e10aaa 0x268e4f880e10d1a 0x226413782690d29 0x268c35085fb0f7a))) (q (q (w 0x20060fe8801140f 0x199c2fa87770cbd 0x5d440086530eef 0x20062d5805d03fa) (w 0x12644fc80b509ad 0x14240ef87270f46 0x90c3468723140a 0x38435e80810732)) (q (w 0x1c4c2aa876489af 0x20434684ad0e32 0x1c3a4fcc4d70fe6 0x20e4512c4451592) (w 0x15540ee82af0486 0x12bc13287190ede 0x135c4fc80810d1a 0x2cdc409483981c2)))) (q (q (q (w 0x1ad40408a0510be 0x204e07088390a1a 0x77c41cc4dd1341 0xabc15883e90492) (w 0x54438c85550b36 0x204143810f0fb6 0x1a5c35487bd0c6e 0x1a8c336869b0d42)) (q (w 0xfa2409c1fd1026 0x157423a85a106c2 0x22ec15787990cd2 0x195414383990486) (w 0x18c4333865f0ca6 0x16ac40081571026 0xd8602e81fd02ea 0x16ae58c85890d95))) (q (q (w 0x1b342d984e10ef6 0x12bc284850b0da2 0x195c34c868d095a 0x1a3432b480180e6) (w 0x1cc1f685a50a1e 0x20043678399069e 0x17fc356869902ea 0x1741b086c703fa)) (q (w 0x1b442d586cc9003 0x16cc50484ad095e 0x142c3bd84e10a12 0x195c34c810f119a) (w 0x27e65a189508b57 0xf2c2b585bf05d2 0xfa419082f7078e 0x7c1cc88b3115e)))))) (q (q (q (q (q (w 0x1b0436485ab0d9e 0x166c284872701c2 0x18ec08788cd0e32 0x20040ab86570d32) (w 0x5d41b086c70d5a 0xfb200fc05d03fa 0xbde1c980f9134a 0x251a1b0c19514cd)) (q (w 0xd3c0f1825905ee 0x5d42fe801f00e6 0x148c0d342f780ba 0x7340a880490a47) (w 0x16940b785310a1e 0x8dc06f80d903be 0x3e4461899907d2 0xf4414a89470726))) (q (q (w 0x204357866f04b2 0x146c1b045ab82ea 0x9641c983618952 0xfa41a589a09003) (w 0x138c2d085df07da 0xa3414885489187 0x26962ae82b10566 0x299c35c816f14c1)) (q (w 0x12a428d8419083e 0x264c35c4a2b84b2 0xd7c589841908da 0xfd21afc4831586) (w 0xd7c50f882f083e 0x8dc0b781cd0342 0x77451580f9075e 0x230c29785b7134a)))) (q (q (q (w 0x3bc2d586bf1002 0x19bc12c84930442 0x55c31c86b70d5e 0xbdc0ba86550102) (w 0x3e600f805d03fa 0x2b0217bc259128d 0x19f4308835f84d2 0xa2414286e90e0e)) (q (w 0x16ae4f88259037e 0x78c400c4ad0c21 0x1fcc0fd45ab8b56 0xc8e19189f29327) (w 0x1c343ef84f50bad 0x544285877b0646 0x12bc3268711021e 0x264c0ee8081095a))) (q (q (w 0x5d412c85ab02ae 0x1b84381835e8647 0xa145a2860d0cf2 0x27c40df84af0506) (w 0xebc215830086bf 0xf741af81dd05ee 0xc8c0ba825902c6 0x1740fe801f01f2)) (q (w 0xed41ec85ee85ef 0x1fd45a2851b0906 0x2040df84af0506 0x964572435f84b2) (w 0xd144f98708876b 0xed422280231482 0x19221dac50b0ef6 0xed40a8810f15ca))))) (q (q (q (q (w 0xd7c0ee8081095e 0x5d419182f702ae 0x7c12c805d03fa 0x114452542f781f2) (w 0x1bf207cc0f905ee 0x6fc25782830612 0x1b64303816303c6 0x8c1a9897685ef)) (q (w 0x77425786fd0a36 0x55c3218287037e 0x204256870105ee 0x1b6400f825902ea) (w 0x197c02e80f90d6a 0x60c53340f981f2 0x15541378b2a85ef 0x163a184c2b11046))) (q (q (w 0x203c0e581530476 0x16942af85310a1e 0x55c2fe834f07da 0xc8e04089990c72) (w 0x26c41afc50f1511 0x22ec1f482490b4a 0x17f40ab863907a2 0x1abc337832303c6)) (q (w 0xc8e04083990d6e 0x49c1f680970b49 0x19bc2fe8163069e 0xfa204bc0810d6e) (w 0x268406583b58e76 0x8ec0b784dd046e 0xacc0e5828d0522 0x15dc55a42918562)))) (q (q (q (w 0x106c2cd845905d2 0x12741f485bd0832 0xa34155899709e6 0x20446185db0fb6) (w 0xa360ef81dd0732 0xd7e1f4835f0b49 0x9244d884dd1342 0xa440ef828d055e)) (q (w 0x18e4461855d0a5e 0x1f6c191809702ae 0x1abc35b83990102 0x25e0fe86bd0cde) (w 0xc8e28584e11051 0xc8e191826902a1 0x163e4f8830913e2 0x11d420c834511c5))) (q (q (w 0xf7441a8a1f0046 0x183c1cc84ad0c22 0x58c2c781dd03c6 0x7c07c809703fa) (w 0xc8a0b1c05d02ea 0x20418443238102 0x18fc50f43238646 0xe64040826902a2)) (q (w 0x1fcc14382ab0c96 0x23cc47c458f83ba 0x1c3c222843d1266 0x9c438984af0342) (w 0xabc1f88211095a 0x141c38c854d0aaa 0x1b9c325810f02a2 0x92441c83e88423))))))) (q (q (q (q (q (q (w 0x157438c82af0b36 0x1f6c08788c302a2 0x1ba4383867d0c9a 0x1be41f642718732) (w 0xe640ee87190b36 0xfb4124891087e3 0x8c56b8345135e 0x43c31e86450c66)) (q (w 0xfc40a9815101be 0x8441cc84ad04e2 0x7740ef858f0102 0x25c0b181570646) (w 0x1740fe817501de 0x25e07c801f0442 0x9a40e487551201 0x190c0ab860704ce))) (q (q (w 0x2041848081050e 0x1c045a586fc82c7 0x78c30384ad095e 0x1b6435a816303ba) (w 0x25e02e8175012e 0x14c42bb844511b1 0xd3c1f685a50b36 0x199c2fa8a4b0732)) (q (w 0x7f407c80970caa 0xd14495416380ba 0xfb4133c93d0423 0xf2c39385a1116e) (w 0x12bc2ac855d079e 0x12b415887cd0cd2 0x196433082870732 0x58c0ab86310cce)))) (q (q (q (w 0x7f407c80970caa 0x2d2c33240f980ba 0x196c2568669095e 0x3e40ee81e30bea) (w 0x25c02e81750caa 0x146a04bc0970cbe 0x1b4436680f9965e 0x7c12c84ad095e)) (q (w 0x17404b86ad0d86 0x5bc50d86ca803f 0x15dc0e68a5b0682 0x16942cd86cd0a62) (w 0x22641f6826f095e 0x99a0b1c399069e 0xfa41f683cf0796 0x1c6436887270b36))) (q (q (w 0x54425684af0a12 0x17fc0ab863b021e 0xe6450487db02c6 0x7f40ba801f0d9e) (w 0x1ab436386c10d92 0x25c32b805d012e 0x8c49989d0803f 0x8da02ec445087a)) (q (w 0x72c159816f0476 0x1c642708555012f 0x1a8c2a441638a16 0x1bc0f181be84cf) (w 0xb44165840e837f 0xc261bc829684e3 0x241a1bcc4b90fa9 0xdfe08280fd06fe))))) (q (q (q (q (w 0x16643ba81e50f15 0x17443d985970b0a 0x407086aa83cb 0x10ac2c981dd0ede) (w 0x608f81750102 0x6842218a7f0d55 0xa0c13e827f03f2 0x47c00481750002)) (q (w 0xd040d283ec87e3 0x1a7c3f386f6834b 0x20436986ef0c0a 0x4fc1418000881f) (w 0x2040f2800f018a 0x5d4249840f023e 0xeac355413f81de 0x6840288443028a))) (q (q (w 0xa0c13e827f03f2 0xfc409f800d0002 0x7c0778493081e 0x183a000c11f02ea) (w 0x2812028c6a9073e 0x90c4f7413f8486 0x25142fd86110d1a 0x12e42e241e58732)) (q (w 0x1aa4307871300a2 0x1bca0f2c08103ca 0x12e4255807f1152 0x1ee403fc6f70b8a) (w 0x40f286050d3e 0x19a000c1750102 0x19e08f83f707ba 0x794302807f0d3d)))) (q (q (q (w 0x19c000823b04c2 0x67a000c1750102 0x732033c16f0856 0x1d440ee806710aa) (w 0x1c6426f84e10aaa 0x38434685090a16 0x85c149826680cf 0x9fc0d084e71046)) (q (w 0x124269407f8cda 0x67e2aa871902a2 0x1dbc15881e581b2 0x2d9c03f82831046) (w 0x124c13180090026 0xe7e355869b0cda 0x20441d5c00f0f65 0x9fc03f81dd16ce))) (q (q (w 0x7921f8c6ab0926 0x208c3b782b101be 0x2d9c00683aa83cb 0xe7c1f8828303ca) (w 0xec033866d0d36 0x49c040826301de 0xbec177439f823e 0x12c3bf83430696)) (q (w 0x54c05584d3044a 0x138c2be816b02a2 0x16b42b885c10b66 0x724451852b0a5e) (w 0x20413184e71046 0xbbe36a8b66844b 0x8340d0845b0449 0x1c0ba827d04fe)))))) (q (q (q (q (q (w 0x35c0cf42258026 0xa0c411876f0562 0x2041318013044a 0x3143ba422582ea) (w 0x32c26780fd007a 0x14bc26a84e302a6 0x8f441181c90526 0x1b4c13f84e70342)) (q (w 0x67a17dc6750dde 0x1dbc15880d701ba 0x89417d82831046 0x1a7c37b803b05de) (w 0xe7c36986ef0cea 0x49c0ba808104c6 0x35e1308493023e 0xf742f280c51385))) (q (q (w 0x5540dd40d781ae 0x19ec389823d03ca 0x110c17386e50e0a 0x384346813f140a) (w 0x29dc29741558102 0x67e0f281c90972 0xaac25c84b70ba9 0x134c0258ada844b)) (q (w 0x5440a981790156 0x14c42878577039a 0x14741f485a50b36 0x2044d889af15fa) (w 0x92423e879882f3 0x67c112817905df 0x1aac3de86a90fb6 0x554351866d0d36)))) (q (q (q (w 0x7e410681a108b6 0x204131827d04fe 0xfdc08f812702ea 0x6ea0aac013000e) (w 0x1c4c4d884ab15fa 0x90c11e87050cf6 0x1e8c2aa847f055e 0xb9c3b785090e32)) (q (w 0x67e04080e10d1a 0x69c2d280490e95 0x5e457e852107d2 0x77c04089b1135e) (w 0x7943ed82ef02f3 0x1a6c35587bd0d52 0xa0c0cf86a30cda 0x204131801302aa))) (q (q (w 0x5561fb812702ea 0x1d440fc82ab1409 0xa0c270855504fa 0x1a340cf850b0e32) (w 0x22ac3af41a78102 0x37c1da41bb84fa 0x2044d8817915fa 0xa0c0f282ef02f3)) (q (w 0x12ac3538af70376 0x1aac3de86a90fb6 0x69c351866d0d36 0x5d4040826302aa) (w 0x35c1fb811f024e 0x31c40583b082ab 0x21fc06580fd020a 0x9f427381f903ba))))) (q (q (q (q (w 0xe4c1bc83e8834f 0x16840a980cb020a 0xabc2aa855d0e32 0x1bdc01d81a70506) (w 0x55434f86f50f72 0xfdc08f81750102 0x69e00f800101ae 0xd541a983d70751)) (q (w 0x8f636a811f08b2 0x134c02488a90399 0x5440a980ab01ba 0x12ac38c87310de6) (w 0x8f414182af0aaa 0x1b4c33a869f0dee 0x8ec0aa819b032e 0x406b83f7034e))) (q (q (w 0x5d40408263003e 0x256c2e84001824e 0x2ac06f86010bee 0x13ac0a88153147e) (w 0x151c2a584f109c6 0x169410b824d0a5e 0x139c41181c90afe 0x35e1108081038a)) (q (w 0x35c0f188ab0ba1 0x3bc13f81a1117a 0x47c12c88090926 0x345b3415582ea) (w 0x18042fb85d103ca 0x55414181bf104a 0x2024093808104c6 0x2bf20aac17504b2)))) (q (q (q (w 0xfac1f6816d05f2 0x15fc2d2828f0682 0xd3c23481bf0526 0x1bbc33a86050dee) (w 0x5d404081550da6 0x55612c88090bca 0xf40258adb0b4d 0x2ac0658115155a)) (q (w 0x151c0a8815309f6 0x14bc10b824d09c6 0x208c0e484e70afe 0x8840408263038a) (w 0xc942158990807b 0x68401e81dd1022 0x202424980ef04fe 0xec12c8b47040a))) (q (q (w 0x456166843e807b 0xf120b6c0110aa6 0xc341eb89f51606 0x18404d80a300ae) (w 0x7ec0ee816d001a 0x20242f2828304e6 0x47c45e8b47040a 0xf5a0b6c03b04b2)) (q (w 0x1540a2809d061a 0xf436a877500c2 0x22f401d816d04fe 0x96440485e502aa) (w 0xf608f812702ea 0x78c30783990a09 0x12e4489405583ba 0x1540e281fb0b4a))))))))) (q (q (q (q (q (q (q (q (w 0x20412a88090412 0x2bfa02ac3f702ea 0x22dc1f581bf1146 0xd3c23485a504aa) (w 0x19d430286f50dee 0x20402a86d30dde 0x401e83f702ea 0x19dc3874055803e)) (q (w 0x7ec2d284ab0972 0x239a0aac081038a 0x5560aa81dd1022 0x9fc0aa88ab0f15) (w 0x26b20aacb47040a 0x1b8438181790abe 0xfb425585a50cf2 0x239c03080a3068a))) (q (q (w 0x2045a887db0732 0x27d20b6c1dd024e 0xd541eb82e3018e 0x3403080a306a6) (w 0x7ec0ee816d0f16 0x2d1c10281550506 0xec12a88bd1012 0x47c110817504c6)) (q (w 0x8140d1415587ee 0x55437b8255168e 0x401e83f700aa 0x60ba801f023e) (w 0x12e413385c50be5 0x85c0b381b5052a 0x20427381c90562 0xf4414a83fa807b)))) (q (q (q (w 0x1562fd85f301c2 0x78c15882830079 0x142c270849300aa 0xac201ec7190aaa) (w 0x78c4078091042e 0x29e4374867d0e0e 0x1c642aa80810c22 0xfac2d089a480ab)) (q (w 0x17ec4d983d103c6 0x1a34351866d0c6e 0xf62498081007a 0x26cc047812f07d5) (w 0x13c42d086370bf6 0x724411852f0886 0x77402e40918102 0xa0c13b82b1025f))) (q (q (w 0x1c6402a855512aa 0x20408483b902a2 0xc4c180405582ea 0x184421580670952) (w 0x5560ee81e30bf6 0x9fc0fc81a10121 0xadc461409184fa 0x1a8c34d86371366)) (q (w 0x15740b380e10aee 0xac4411876f0aaa 0x1540aa80910506 0x5d404080ef007a) (w 0xf2c0d2403d84c2 0x17142bf85a5079e 0x1a7c320834f0a2a 0xf436986ef0c0a))))) (q (q (q (q (w 0x40ba808101de 0x2d742c3403d8926 0x9d45b140558966 0x6143c5415584ee) (w 0x48409183c10d56 0x1334106814682cf 0x4841dc8167168a 0x15609180550076)) (q (w 0x9dc15384450879 0xf400083c300aa 0x1fc0048b6680ab 0x20401d806707e2) (w 0xa9c07784b30926 0x248c35540678966 0x7c02a8067100a 0x98401e800102ea))) (q (q (w 0x15449b808c80ab 0xf60008175007a 0x2552028c76300a1 0xee402880558506) (w 0x1c642cd89a70aaa 0x5d4040810902a2 0x17ec3de889880cf 0x1c4a033c10900ce)) (q (w 0x272c0cf864b052a 0x11142d8878880ff 0x208203fc17500fe 0x263c046c345088a) (w 0x1aa41f483ed1396 0x19b434d86370f7a 0x166c033807f0d46 0x20408481510e32)))) (q (q (q (w 0x19e01e800102ea 0x17dc304828d0c1d 0x1d44028897303c6 0x13842aa859b08fe) (w 0x142428587190f46 0x5d404080e10d1a 0x2444c7876680a3 0x17ec3de86a903c6)) (q (w 0x1a8c336869b0c6e 0x1f3a028c17500a2 0x14bc222875103ba 0x1aa446189cb0aba) (w 0x19b434d86370f7a 0x19c028807f0d46 0xf400081750102 0x1444ce810a80a3))) (q (q (w 0xf60008175007a 0x16142cc81e31349 0xdfa028c5c70ba2 0x3a44818237004e) (w 0x5442718050804f 0x6fa028c1090246 0x19e2e385d1052a 0x88424980511651)) (q (w 0x1e2a03fc1750102 0x19e0ba807f00ce 0x1fe215800d1079 0x35c0ee81e30ba2) (w 0x2024249817501de 0x24613f81a104b2 0x7ec2e881dd00fd 0x19c0488283037e)))))) (q (q (q (q (q (w 0x5d404080ef00a2 0x9c40484930442 0x7c000803d04b2 0x12ac3b6878a80a3) (w 0xf0c2a988790b52 0x19e40483c10246 0xb3416c83e30789 0x4203fc2cf05b6)) (q (w 0x202403f80919652 0x35e12c802700ce 0x1a2a085c4450701 0x26e044809b00d2) (w 0x77404d800d0ead 0x42c14181fb0076 0x964013805101ae 0xf40008175003e))) (q (q (w 0x19e013806680a3 0x12ec32588810e25 0x1c642aa80670476 0x2102033c10902a2) (w 0x19c12a812110c2 0x19e0ba8081003e 0x7c40480270121 0xf4028806700fe)) (q (w 0x81427f407f8002 0x144033807f1466 0x2d1a03fc001007a 0x7ea048c175109e) (w 0x2441418273025e 0x2372048c175168e 0x224406582310076 0x244420828304e6)))) (q (q (q (w 0x2460ba8b47040a 0x24204dc8c30ab9 0x144033807f04aa 0x1bda028c03d0002) (w 0x4ac0a840678346 0x13c427183eb011e 0xd3c23489a50b4a 0x1fe110808103c6)) (q (w 0x19c03f87570c09 0x1dd40918b47040a 0x124c12c8809004e 0x1b5433a86ef01de) (w 0x22f43ba407f8c82 0x25ea048c1230242 0xe1408340d7931e 0x1eec22284c7125e))) (q (q (w 0x814011803b06aa 0x77404886d5168e 0x1bd406b81e30c0a 0x1bbc33a864100fe) (w 0x1fc07b82550da6 0x401e80510c82 0x2c2a000c175003e 0x25dc25484a70912)) (q (w 0x1ecc1448a02807b 0x14600487870f16 0x40408380250f61 0x96032813712ee) (w 0x31c5598447066d 0x2cfa03fc2a30292 0x144012807f06a6 0x47408c83b90786))))) (q (q (q (q (w 0x5d400081fd0746 0x1e4a012c261003e 0xa8c0a2405185a2 0x50c0638ab280ff) (w 0x5a403f80650546 0x7c1d1802504c2 0x96000805102ea 0x10f2048c2610079)) (q (w 0x4741e181b11682 0x66405140d780a2 0x146c328844d01f6 0xda42fc40f79586) (w 0xb8403287fb01ee 0x3de1ee820b007a 0xec0328977020d 0xf7407b80c50282))) (q (q (w 0x944f680d704c2 0x7f40ba801f00a2 0x96459f40258002 0x306060875881af) (w 0x2b0a01ec2590079 0x8dc10780f7832a 0x18c0a080f5046a 0x9641b088bd0022)) (q (w 0x64c07e406387c2 0x18c06280e7046e 0x3d625685fc80c7 0x1e2a085c8010bf9) (w 0x340078791095a 0x35e06b811d8012 0x1fc19a832f10a1 0x22f43c180d707b6)))) (q (q (q (w 0x964031407f823a 0x14401e88bd0f06 0x400f802500fe 0x5d448f83a2804b) (w 0xe24476406383fa 0xa1c08787391132 0x273431b85fb1366 0x15541df89a480ff)) (q (w 0x142c38c84e30ef6 0x18dc143810f02a2 0x1fc2f486a30cda 0x3bc03180810cd6) (w 0x124c00081fd02ea 0x12ac35d4063804a 0xa545b381fa80ff 0x4740ba86bf0c72))) (q (q (w 0x2d9c4c940d784b2 0x9640ba811d01ae 0x112c15084cc81af 0x35c028803d07b2) (w 0x96000802500c6 0x1d9201ec4d70d2d 0x12b42aa871304ca 0x23f4040868d0e32)) (q (w 0x18e0fe8175007a 0x1dba06bca2f1075 0x3be070808104ca 0xaba095c6e71449) (w 0x4ac121885f01ae 0x38407781dd095e 0x3644f440d79346 0x1dbc411824901be))))))) (q (q (q (q (q (q (w 0x133423a82830f32 0x19b43518445106a 0x20435487bd0d36 0x12bc5a586a681df) (w 0x3bc0ee81e30bf6 0xf41ee80d700a2 0x18e03181fd02ea 0x18c4098a070079)) (q (w 0xaca01ec1fd02ea 0x1a1c04b4063883a 0x16942af85310a1e 0x26640f284b907d2) (w 0xe6411240978102 0x26c41e8835e81af 0x35c177808102f2 0x1f6c1cc8221012e))) (q (q (w 0xa4418440978102 0x255206bc55f0a62 0x35c2d283e9078e 0x19bc14180630492) (w 0x1afc04086b70d5e 0x79404d82b081af 0x2043ed839901ae 0x19bc35786b7012e)) (q (w 0x143c343809e8137 0x126439b85dd068a 0xa341558297043a 0x20435b86af0cde) (w 0x78c2fe81df0732 0x8dc55284d8813f 0x54c06580df01b2 0x35e298850f02a2)))) (q (q (q (w 0x15ac20c83710929 0xfb41a2834708b2 0x35c2d285dd07d2 0xe6411d82491362) (w 0x3be0ee80810fb6 0x168424e888f07d9 0xabc2ac855d0e4e 0x77404f80ef81de)) (q (w 0x1af41cc80970136 0x25e33786af0d6e 0x4aa04dc32302e9 0x7742568713095e) (w 0x26c0ba81e30c1e 0x159204fc175012e 0xfa2095c34706e2 0x1c9c2cd84991036))) (q (q (w 0x9a40a885090e32 0x1c1c28985cb095e 0x542097c3990cfa 0x132c13484750e5a) (w 0xa24155812f07ba 0xe64141858f050a 0x3ba097c08103be 0xe6433e87070dd2)) (q (w 0xba44a840ef83ba 0xf4c1b783710716 0xfb41f483471342 0x16f42c885a50bba) (w 0x13cc26e856f01ae 0xe6411d82491362 0x35e04087db03be 0x230c1f6812b07d1))))) (q (q (q (q (w 0xabc3cc855d0b42 0x2043ed839901ae 0x17dc5a5867881af 0x1be4452412b8ce6) (w 0x238a09bc2c3058a 0x35c1fe83f90df2 0x12b4077812b026e 0x7740f1812f095e)) (q (w 0x25c04f83990136 0x40fe8025007a 0x9bc0a8400182ea 0x42012c1631046) (w 0x290201ec7cb1206 0x1bec20f84110866 0x774116816f02e6 0x142437f876f09be))) (q (q (w 0x384346813f0886 0x25e0d081f90102 0x80c38085e507ed 0x9fc04b86a10b9a) (w 0x47c376817504fa 0x1bec467850c812f 0x1dec2aa8589055e 0x181c0ee85b309c2)) (q (w 0x1dbc284850b0e32 0x1a84070868d0e72 0x2ba204dc0810db2 0x1bf404d85cd04aa) (w 0x25c14187850956 0x20413186ed023e 0x287204bc1750002 0xee409081a1168a)))) (q (q (q (w 0x2d3a04fc7510392 0x1b6404f81dd120a 0x4fc0fc87dc813f 0x13840ba809f0dfe) (w 0x1a3438c85550a16 0x1e5204fc0010d42 0x1c04255829509d2 0x1c642aa809f0aae)) (q (w 0x5d404086a10d1a 0x209a04fc0010c86 0x27c12a8809004e 0x13a204fc001003e) (w 0x1d5c38040d78956 0x1554157850d01ae 0x1a3439c87190c0e 0x20436c86a101c2))) (q (q (w 0x55431a40d78506 0x21844068b4681df 0x95445e88090f1e 0x190c04f80d701de) (w 0x43768175012e 0x27e40a822c812f 0x12bc37e82650135 0x2cb4321409b8d42)) (q (w 0x12b43808283050e 0x94065876e81af 0x78c5a58606804b 0x92077c6d903ba) (w 0x1c04077808101ae 0x9625786fd095a 0x26a06bc3f3155d 0x1bb404b86b5004a)))))) (q (q (q (q (q (w 0x3f2000c00102ea 0x9842c940258076 0x26e0fa842b012f 0x14fa077c9f10cb6) (w 0x68438b866302e6 0x47c13e827f03f2 0x199c1cc89990c62 0x197432a86530cd2)) (q (w 0x106401f40ef81de 0x14ac2fa85b3080e 0x25d40e58345069e 0x1c5c331817305d2) (w 0x3bc32e86530cd2 0x18a077c00102ea 0x114433383990486 0x3bc00086530cba))) (q (q (w 0x196c3f8803c80c7 0x4201ec2591012 0x47c13e8203117a 0xe644cc86311156) (w 0x197432d86690cce 0x1f142d1403d807a 0x96440485e5004e 0x3a407385a2804f)) (q (w 0x2a8410281af0a4a 0x9c095c84b01df 0x195400f8001007a 0x25a013c00100c6) (w 0x5cc17484070832 0xf632d83070cc6 0x2392031c261128d 0x25dc0314097888e)))) (q (q (q (w 0x4de04b865b025f 0x1ea4057413f8002 0x12d424c40af8aee 0x2bc2cd85d307ce) (w 0xd141aa82e306d6 0x5cc3a0841908b2 0x12ac38b866305d2 0x51633382430732)) (q (w 0x193c32d8669027e 0x25c329865d0cb2 0x40ba81e30bea 0xd5451a413f83ba) (w 0x17d409f8023088a 0x9c0f181dd0cb6 0x2982013c00102ea 0xe6424e413f82e6))) (q (q (w 0x3bc1be41478486 0x9c00086550cd2 0x1954228812a81df 0x9e000802701de) (w 0x17d44f8834f12e9 0xf42f385b881df 0x19a414184ab0cca 0x7d4077403d8cba)) (q (w 0x5d401e87170cc6 0x432e86530cd2 0x38c02284d8807b 0x2b8429680ad0a6e) (w 0x198c0b987610456 0x207c23d8665060e 0x15643cb87270932 0x90c1cc82ad0aaa))))) (q (q (q (q (w 0xa0c0ba803d0cce 0x194c33486590c9e 0x17d201ec0010cba 0x40ba81e3026e) (w 0x25c0a2803d03ba 0xf40ee81e30bea 0x193c32c86530cd2 0x40ba865d0cb6)) (q (w 0x1a4c0a0403d804e 0x199c3ce8776808b 0x5d4228865d0ca6 0x1a204bc2830002) (w 0x115c05180a1009e 0x38e17486b880d3 0xf601e8097004d 0xeb40c7848f0465))) (q (q (w 0x10ac0318593094a 0xf432d809784b2 0x229c1be40ef8002 0x202408f85a30cd2) (w 0x18c4095c255117a 0x199c1cc86691332 0x8ec03d41378cba 0xe6433486311176)) (q (w 0x78c2fa812b0cce 0x5d4077865d026e 0x1a203dc03d0002 0xd3c2fa81f50076) (w 0x15742d083ed068a 0x2c9433140ef8562 0x21843dd896305d2 0xec034834506aa)))) (q (q (q (w 0x3bc0ee81e30bea 0x202422886670732 0xa0c32e865b04aa 0x40ba807b053a) (w 0x195401e8027003e 0x452580278002 0x19942228a22807b 0x252c318407b895e)) (q (w 0x111426683c707ba 0x1ec333899b0732 0x98c0fe80010cb6 0xf203dc03d004e) (w 0x279a077c00108a2 0x287c0ee8ae104d6 0x5cc17487410832 0x12bc33283070cc6))) (q (q (w 0x199c1cc86530486 0xf14073868e8257 0x28ec2328783046a 0x2a2c41a8255117a) (w 0x1114183865b07ba 0x12bc33282630542 0x40ba80ef0256 0xa0c013826303fa)) (q (w 0x197a013c03d00f6 0x1daa000c0270002 0x9e20f8445130a 0x162201eca9b0a85) (w 0x24203dc6571412 0x1d0c03d40918d86 0x16442c685310ef6 0x24644f809080f7)))))))) (q (q (q (q (w 0x146c2dc823b15e1 0x2441f783f516d2 0xe3c1c983990d9e 0x5cc3638a1500f6) (w 0x1a6432b80e10d96 0x1d0c57140918d8a 0x27c2a081a10ef6 0x27e0708173045a)) (q (w 0x16dc1a3857d13e5 0xfbc2c18b6905aa 0x7e405a847306c6 0xe5c1ca8359013e) (w 0x38450a838f0722 0x1b343628a0900f6 0x1b2404886d10956 0x1a0c32b86c70d82))) (q (q (w 0x1ee00086990d96 0x2461a182e513c1 0xf9c18b83c70789 0x7e4116409f867e) (w 0x24e446940b584f6 0x403d86c3084e 0x105417287e481df 0x259c0c783450726)) (q (w 0x38420f8a1f0ed6 0x1b3425586d10d8a 0x195c34c80ef07e6 0x43418a0900f6) (w 0xd14495849481df 0x166c1c683ed08ba 0x142438c87270f46 0x1b1407083990d1a)))) (q (q (w 0x2824346412b8d9e 0x16a09bc6c50d06 0x282409586cd04c6 0x1b1c34c86570d06) (w 0x24419c83ec80b7 0x1e8c3bd859b071e 0x177c284850b0e32 0x1ab425883f70c76)) (q (w 0x1b14070839900b6 0x12cc09586cd07e6 0x1a6436386c10ce2 0x1b3c3418a090cae) (w 0xb7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,105564794462273),(1,1135009921240342615),(13,12483739734),(15,105564794527897),(17,16980246704),(18,6789122479188201341073),(19,1139547611298848962),(20,3210026235790281293849),(26,1044962122311278786),(27,100065759379479),(28,1121530462466408600),(30,1400667318371532822),(31,15570960529),(34,537329150581987266542282375308),(35,1837652272113909830),(40,13087752366),(42,16980344893),(45,76473708716122934491856960),(46,139100033466512),(47,122406174417886809864421391),(49,16711876761),(51,16913416278),(52,7674638256168991072392),(54,3579082725447916797969),(60,995414828620726448),(61,1035933479626719385),(63,133053390233658),(70,16979206193),(72,1504329284301963278),(75,9298280516122008019097),(76,66498631687124958158471313),(77,136902218031249),(79,871610740711171653697918337038),(87,8376917447770183825685918350065698),(88,163425616491775641710397349894),(89,34457485285851971472023562),(90,93698687838172068329078806),(91,11142972955474262278158),(95,106115557187614),(96,828762947153240211),(103,1012654900665982928595003260938),(107,133606166421638),(113,1035930174715650106),(114,16711811217),(119,1121501872546758809),(122,102264246083600),(123,1139547611231355047),(124,9335174031207931773081),(133,138550948528144),(138,15168200874),(142,16913031354),(146,851278746333962378),(151,136902889455769),(152,7822320313841489158285),(154,1116992773347090489),(155,10552402396952125693983),(158,121508719665298),(159,13208337187767973240879),(163,113643491624268673533354039),(178,16711811248),(181,23757471843),(184,1116998270905163831),(186,1425454),(187,1324114368627269638),(209,16241369174),(220,116562259886225),(221,73449401725068866489630854),(222,100617059246230),(225,1292624905967648790),(227,8523269561548874842287),(237,819738700904062999),(254,12886425686),(256,11289920815357093109778),(264,16979402833),(271,16980058287),(284,824256600088977543),(287,7158165463547868733606),(291,549949476092469864297625101024408415420430),(303,138548666589208),(312,15571148995),(325,9335174027361788690626),(331,307039355139028688265558638620),(346,1288077325338140697),(371,53332153016342),(374,6752197464743073595478),(376,1040455772226904199),(377,13423403142),(378,1139547611231355057),(379,1089998115900424375),(386,133606166700233),(387,1990887),(390,136903225057464),(396,181424519471114),(401,292766414593712159),(409,124258371461295),(420,100617059180686),(422,136904701427878),(424,100617059221646),(432,9335174016363987927223),(436,133055135768722),(438,138550747488352),(443,133605831155925),(444,4612231005115496538168),(477,309521584144439989845096759330),(491,121509458231453),(495,1612380482799722566),(506,16242229475),(507,139104865443997),(525,197919140266056),(528,127007083331729),(538,1067474072060125338),(552,16980582430),(560,93696068076206599713513494),(563,138555110080632),(572,13872496542212319518776),(575,188022327369750),(576,13724936101522781667380),(581,1139547061408858300),(582,14295900304),(584,1589801458478759958),(591,1139540460714811570),(592,129757875871889),(600,224308694499386),(607,8929066404872709161106),(609,1585335794821431325),(616,4464580488031405129753),(617,163425615864559321056148537350),(618,1747451634491162658),(620,14942159955973048975366),(621,15089733908562725388294),(623,3449143),(624,3481903),(625,3514655),(626,79170608947215),(630,3350793),(631,3481873),(634,1121523314298642585),(635,3514649),(636,3547417),(638,176473696845838),(640,11289970354952994185234),(641,1288108114348269599),(646,1116998272918749241),(647,3547423),(648,1679530),(651,219910647988282),(652,222109671243834),(653,1139547611231617208),(657,163425616233561760373040824326),(659,828762948495417479),(660,76473745632138427104772241),(664,3547439),(665,3186995),(667,1819518576525467666),(668,3055923),(669,9039899958162292932664),(670,133605830877331),(674,3547447),(679,13872496542762075086873),(680,9298023807094151676058),(681,124804368777350),(687,3547457),(688,3187015),(689,34458075653734221088358466),(690,307039356319737415769300418588),(691,3285347),(692,1089973376754573487),(693,14942313105852063088706),(694,15052993570294320398402),(697,12212194982943049449538),(699,3383631),(701,360328654200455182),(702,3514703),(704,3187027),(709,4464634531228745654297),(713,1121523863584702640),(714,1851597),(720,3514721),(721,80273610948638),(723,1035908187906162790),(724,1089951383434608754),(727,869297544366366874),(729,3449191),(730,941305654340567110),(737,127008761258182),(740,1116972981198831736),(743,1099011912292032595),(746,4464634536726975152184),(747,133606233923784),(751,1012721393541574235948121825294),(752,106115221422225),(753,1441187618846343197),(757,3416445),(758,16309346502),(780,16980574425),(827,1585333595798208599),(832,1139544311153189066),(838,1288077325875011598),(841,121510599205058),(842,292766964282376209),(877,1950089428668399638),(906,16980582616),(908,3383583),(909,2629919),(910,9187451427393683931302),(911,1445681871819456550),(912,1616858794464968760),(913,2398328957551734079502),(914,102816283074587),(915,3449209),(916,8707800018039761018936),(917,4464634540573453647920),(919,133606233923782),(920,3383599),(921,207260022390798),(922,1139516821147566234),(923,4464634536726706651192),(926,175934544551992),(927,3579082725447916797974),(929,3481959),(930,1094477526070608022),(931,12282380438),(932,226505905602577),(934,102816082608270),(935,11142297321521979711530),(937,16980320457),(941,15839084683),(942,1933507),(943,8965991420966902775942),(944,11437526296992653131814),(945,1441218405574606903),(948,1288059732078305294),(949,16980443344),(950,16980394186),(951,2398346971950243561486),(952,851266649557827642),(953,136905573990601),(954,80273610948694),(956,176478126571600),(957,3481935),(958,12953518240),(960,157786428899408),(965,1134987379708313724),(966,864771402066083904),(967,80273610948704),(971,3383607),(972,4464634531777360658488),(973,1896143544348737592),(975,1544765462205054998),(976,1292563883072208918),(977,3449175),(978,2810143),(979,1292581477405999126),(980,3383639),(981,188571210792974),(982,1292563883072307222),(983,1292563332980850710),(986,333304857412976654),(987,58031686328785630658740238),(988,1116998272918667321),(989,139103053611202),(990,136351656386614),(991,2892119),(992,31133086873863885886242833),(993,14315123807345938333762),(994,12617998475),(995,136903694680231),(996,1139516821147631770),(997,103366643826827),(1000,102816149790886),(1001,106115490054319),(1003,2398346971951317434382),(1004,184174707933264),(1007,1135044010932404326),(1008,1139547611231748312),(1009,2744607),(1012,139101979672721),(1013,3247018808625449869326),(1014,3579060207452397428761),(1015,1040432130981970062),(1016,138550747488286),(1018,8929061886975671803965),(1019,15503745190),(1020,783706608773414958),(1022,842269899086766219),(1023,1771099121151404851214),(1025,106114617491598),(1027,1035930179346415643),(1028,842274297670213779),(1029,14564270256),(1035,2028448957264014187361744988487686),(1036,247607957051759257103510880262),(1038,13872496542762679066649),(1045,15167774859),(1046,11806461178466844139537),(1047,16980394154),(1048,102816149790862),(1049,11807055738833969094712),(1050,16980541660),(1051,864757652734271518),(1053,2398346976349900914710),(1055,11745443982),(1057,12953551031),(1058,100617059246103),(1059,227054520451086),(1060,13209008281837885997126),(1062,1139544860908855483),(1065,13872496542762007986201),(1067,136903694680169),(1068,16712106200),(1069,842269348726972551),(1070,684627416971264024),(1073,136355885326525),(1074,12953551008),(1075,1094477526070509718),(1076,1094477526070542490),(1077,139102785208514),(1078,14564253847),(1079,1585320401323089945),(1080,13624295558),(1081,3247018815222519644182),(1082,157786428899416),(1083,1288077324264357913),(1084,1094498968359362743),(1085,129757875871910),(1086,134156727935186),(1087,2066283061724846407694),(1088,1441220604597829661),(1089,133603213631627),(1090,15839584449),(1091,136904701509808),(1092,1121529913046376658),(1093,3579064714900986707990),(1094,869297544769020057),(1097,113650833896797565388070937),(1098,157786428866640),(1099,3579064711049407315982),(1101,1288061931101593622),(1102,3579060201952221806617),(1103,16980394189),(1104,15167996043),(1105,15089999657227778498594),(1107,1094477526070411403),(1108,1094421992142397479),(1110,3247018815222519611406),(1111,3579064711049407315990),(1112,3247018808625449877526),(1113,3247018808627060531226),(1114,16309346487),(1115,193522167455817),(1116,3514711),(1117,4612122915974116999197),(1118,12282175623),(1119,7627032835108397413463904974725142),(1120,1504317181419773966),(1122,136904768684215),(1123,193528609906780),(1124,873799495061995695),(1125,1540287703315832914),(1126,1288077325875011610),(1128,100617193570454),(1129,136904701657304),(1130,1040432681274515591),(1131,1139547611231781084),(1133,9335174031210750476482),(1135,9298276039463033012434),(1136,1441218405574606873),(1140,436899746356125713),(1141,16712040656),(1143,851278747542053002),(1144,136904701575351),(1145,139104530301141),(1146,3579060207452397232153),(1147,11437373169657520209951),(1149,193528073035864),(1151,4464634531777360658457),(1152,157232243359761),(1153,101167352135815),(1156,5276061572045281157142),(1157,1139540462862344379),(1158,1540347076943732758),(1159,626471715292707876371197075512),(1160,194068164870200),(1162,7158129430352400441490),(1163,931027632943218496799532130360),(1164,103674724075314193145274424),(1165,7626953570371634206016490371997718),(1166,10589367913558135283737),(1168,2028404384168270133653786572439558),(1170,103366643826845),(1171,1139547061408727245),(1172,100957333674372041076719688),(1174,1094477525197996179),(1176,15839338695),(1177,15839338672),(1178,127557309046929),(1180,1044962122311344322),(1181,133606502359242),(1183,12618099930801560543254),(1184,1012735900393173226457181380626),(1185,103375628089503363965288518),(1188,106114684551321),(1190,1585333595798167632),(1191,120960373448843),(1193,1067477921022230682),(1195,4464548965583463874585),(1196,139102986444987),(1198,826968127563246703680042491922),(1199,2072784),(1200,2072657),(1202,1540287703315832854),(1203,136904701575321),(1204,1094477526137757862),(1205,139103724765385),(1206,828762948562706567),(1207,55012581810496695578968118),(1208,139102181138577),(1211,1121515617918664857),(1212,15570698321),(1214,1089974476467519658),(1215,100617126535307),(1216,1288059732078313497),(1217,1094478076094898330),(1219,2066283061724846432270),(1220,8560284662281073656002),(1221,136904768684225),(1222,9335174018565091754189),(1226,30225285546889652440678410),(1231,102816284008602),(1232,123314123386407213708361757),(1235,106394770402078996147478615),(1236,102266796220470),(1237,123615100291544634567647238),(1242,139100771664029),(1243,66498668621096019569139729),(1244,792729752825897095),(1245,103366643802266),(1246,133606166700245),(1247,96218408689806),(1248,12953264273),(1250,1094501717608333506),(1251,127005405601962),(1252,102816082411559),(1255,571996609764109550677930729494),(1256,114912589840528),(1257,873796744135131270),(1258,8966135548799832473746),(1259,2028404386888390116771249403281414),(1260,8929066404873044705419),(1261,1040432681274695830),(1262,6567734513308464062525),(1263,16912957470),(1264,15503999174),(1265,139104933011676),(1266,12987642814170781196376),(1269,1035927976296177703),(1272,9664061455),(1273,1504258906229702670),(1275,3800425643782212624398),(1276,931039722201414643092218904648),(1277,5771747343),(1278,16912957536),(1279,19647110851798349423779854),(1280,136905574121649),(1282,3209985700644520189966),(1284,105557411618831),(1285,7158183480145401471146),(1286,126449676247070),(1287,1135043461848514738),(1288,127008760971398),(1289,133606166544550),(1290,126456722677824),(1291,133606233923750),(1292,12416573610),(1295,16980443312),(1296,193520556769297),(1299,136902151110816),(1300,96768768483463),(1302,96218677125255),(1306,1139540461520175292),(1307,136905573728423),(1308,1135044011536875687),(1310,1139516821147680944),(1311,7140235206648326674794321335689230),(1313,16240828446),(1314,6862981522973755818122),(1315,1139547607875936432),(1316,16980541628),(1319,1121502422369714342),(1320,9150404799260976144438),(1321,74959009283906837427200087),(1322,1121523865061171383),(1323,10201538649),(1324,16644243545),(1325,12322888965331752443921),(1326,106115154436256),(1327,134704335896755),(1329,1089954680358510679),(1330,96768768655499),(1331,1089973376754573478),(1332,9150449805020680085568),(1333,15503081502),(1334,15637799054),(1335,127555698098265),(1337,157233317142550),(1338,157233317142554),(1340,1134986279256858705),(1341,702640713217220636),(1344,1135033558256771143),(1345,193519952723998),(1346,101167351849095),(1347,7158129430351393734795),(1349,129757540204718),(1351,846779546229465235),(1352,127558583976107),(1353,1094477526137757873),(1354,136902151209135),(1355,873801694353686703),(1356,123615100178952994481725446),(1359,136903694819512),(1360,1094478076094898346),(1361,1094477526137757831),(1363,824254950485901447),(1364,1017916331868340363),(1365,1040432681274720431),(1366,127005942538390),(1367,127008761110662),(1368,1022438075786420378),(1371,76171514204269011489194167),(1372,1135044011537268920),(1373,1135044011537260737),(1374,7158178970498392998043),(1375,11437499272096421175318),(1377,1139547611231748280),(1378,16980443329),(1379,16980582593),(1381,1360112928808026129),(1382,133056343523430),(1383,100065758928919),(1384,1139532212565377168),(1385,102264782405655),(1388,1504242962169978911),(1391,1734183115005848895502),(1397,136902218358968),(1398,216198623187427350),(1401,2398328957001978265617),(1402,6442901527),(1403,138555110088899),(1404,1099011913835569335),(1405,1288055334031802385),(1406,122408351372412926619615298),(1408,837770698042949747),(1412,96768768458891),(1414,702630267856855126),(1416,108816533228413648200589350),(1418,136905507004591),(1419,79171347464273),(1422,106114684526745),(1423,96768768655375),(1424,9335146981571814932537),(1426,16980435120),(1427,1693488165703065656),(1435,1860019085119840278),(1438,16241868886),(1443,56524071293059637711331359),(1444,139101174464688),(1450,16980123753),(1456,702630267856855070),(1461,136902218285201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ae34c81370cad 0x11cc21f8279013d 0x2441ac83170672 0x1dec2cd838d071e) (w 0x142428587190f46 0xe6409586c507e6 0x1b3435686c501c2 0x16c36884ab095a)) (q (w 0x1b1c50480ef0d9e 0x432b86990d06 0x6bc450405b80f6 0x95445e88090f1a) (w 0xfd436684af0d5a 0x1e3203dc00100b6 0x1ab455188091106 0x3e4048c6d1095a))) (q (q (w 0x16c00082590d86 0x1e3418e876c813f 0x2da077c0e901ce 0xc3c08240b789c2) (w 0xb8c20c87530ed6 0x11b423a8487092a 0x17642c6838b06b2 0x3bc11b816f016e)) (q (w 0x1b2c17486c3113e 0x1d0c42440b78732 0xe3c3db858d068a 0x27ca077c6cb05d2) (w 0x14c42be81cb011a 0x5bc20485b90b6e 0xfbc07780cb046e 0xe6436582e9016e)))) (q (q (q (w 0x1b1c00f82550122 0x1ec04f8a090d9e 0x1b14000868300b6 0x774576401f8002) (w 0xbcc0c1834c80f7 0x23612c88d509ea 0x7a048c4ad0d59 0x2432046c05b011a)) (q (w 0x1314284894f0f46 0x6bc065843d02a6 0x1e34556831d0f8a 0x12ac35686d11012) (w 0x7c02d88d5095e 0x1b3c36283990d9a 0x282432b86c7011a 0x1ab2000c0010d06))) (q (q (w 0x954000408d895e 0x2354557400180b6 0x7c00083f300b6 0x542000c05b04aa) (w 0x5742f0401f821e 0x27e040865480b7 0x290a05bc77d0001 0x11941e240ef860e)) (q (w 0x6c441a892700b2 0x24cc21b87bb06ae 0x2b1c028805d0046 0x1760f984451516) (w 0x207cc1590549 0x17407c82b903e6 0x17600080b702ba 0x2de4d084ed147d))))) (q (q (q (q (w 0x3e625784ad0e21 0x1fe07c807f0d7d 0x176000825b00b9 0x3e614c81590579) (w 0x148a095c25b1479 0x37602680ab01ba 0x5440a9833f0366 0x143c2bb81cb039a)) (q (w 0x22a42d2859b0a62 0x12ac1a786f307d6 0x181433a86d307a2 0x98c32086f70d3e) (w 0xae405f89c113e2 0x4ac15f800301f2 0x4ac15f80030dda 0x40ba81f304b6))) (q (q (w 0x7cc15c40f980ba 0x48c45381a28257 0xafc00186f70eea 0x94440488bd03e6) (w 0x94402e812b0536 0x299a000c00101f2 0xe0c184271586 0x20d202ec1f30045)) (q (w 0x1eec17183f5090e 0x2c9422280511516 0x57c3f4805d06aa 0x70400081f3057e) (w 0x7c40af40518536 0x402882bb0572 0x1952028c24f0382 0xa7c421405d9486)))) (q (q (q (w 0xad4362405180a2 0x1592095c50f01f3 0x1fa421682e306d6 0xd2c2ff81f512f2) (w 0xfb41f48347069e 0x1b0c36486c10966 0x5161cd86c4826f 0x49c09585a5026e)) (q (w 0x402886570c3e 0x5141f6412b8382 0x25e40ce8068826f 0xd141a785ff03ea) (w 0x3e438c859b026e 0x195c30f812b02c2 0x1460e0800100a2 0x1a631782b50cd1))) (q (q (w 0x184a07ccb0d0ded 0x1a41e88b61056a 0x192a095c1c10002 0xe6c510413787a2) (w 0x1874257862a828b 0x18bc1cd86f68293 0x4de09b871282ab 0x5863028afb0cb9)) (q (w 0x289a0b1c1f302c9 0x58a0b3c1f102b6 0xf120b1c3ed068a 0x297c103813b10e2) (w 0x63c2528ab7144e 0x8dc11a81950302 0x29d40a981090196 0x59c4f88299049e)))))) (q (q (q (q (q (w 0x59c32d8aea82cf 0x93c0b185a50a1e 0x10ac52a41679086 0x1af20b3c1670726) (w 0x11d424a8169895a 0xd641e2843108da 0x142439387a3071a 0x2c5c53c80cb02a6)) (q (w 0x56c11b8a6713e2 0xafc20c81950266 0x93c0f9845708b2 0xfb41a288430532) (w 0x59c52c83e9078e 0xafa0b3c1c10002 0x7320b6c1f102b6 0x2b4c11b816f04de))) (q (q (w 0x143c0a981510196 0x40b385a50a62 0x27c442182990382 0xa644ef824f02da) (w 0x4ac07c41679086 0x1a603486f68257 0x8140658a39046d 0x4240408b4702a6)) (q (w 0x58c2d2850f14ea 0x59c15280bf049e 0x10ac53741639086 0x93c0e0800102c6) (w 0x25a406588be82c7 0x10640ca8423046e 0x1c9c3d1824f126a 0x4ac1a289a70a12)))) (q (q (q (w 0xfa41f680f9026e 0x29644218167054a 0x3e60e0800102c6 0x81437982b50c55) (w 0x1a412784ab168e 0x16942878a750212 0x59c15280bf01f2 0x1a60e080011086)) (q (w 0x1b3207cc39b0c51 0x12ac1728a150bda 0x195c1cd8a090fd6 0x144034861f0da2) (w 0x1a436281c10002 0x10bc1d9405180a2 0x1a6561851b06ee 0x27da095c2a900a1))) (q (q (w 0xbdc1fa41638102 0x5b61a7860c82cf 0x211a0bcc4ab0ded 0x8da0c2c59b069e) (w 0x18ba0ceca3d031e 0x29ea0cfc61d095a 0x76a0d1ca7907a2 0x2f454741a58442)) (q (w 0x6c612b8360834f 0xcfa001c2570005 0xd3c4f941b3869e 0x6fe25786b4836b) (w 0x19520e2c11f0b5d 0x2043f541db895e 0x7ee25785fc83cb 0x12bc30e42098c1a))))) (q (q (q (q (w 0x83e069889a8417 0x11b210ec77b13e5 0x6fc37e4225859e 0x92623f86d2847b) (w 0x1ad2126c17b0fa1 0x71a128c6b30732 0x198a12cc1890fee 0x1ae43148647041e)) (q (w 0xe6437b42658de2 0x54c54142678e02 0x17742ed850f0b42 0x9be12782f684d7) (w 0x1ae213bc24f0ad1 0x12bc35e4285895e 0xa260f382be850f 0x2172146c0831611))) (q (q (w 0x1d12148c78d0496 0x1c7c15842a1840a 0xaa625786cc8547 0xaae062815701f9) (w 0xab61fa82311551 0xa0215bc1ad1141 0xaaa15ec1ab0406 0xb3400842ab8076)) (q (w 0xaf615e81ab087e 0x74a16ac1eb12fd 0xbbe0f582d982f6 0x38e54084ad01c5) (w 0x762154c2a90d59 0x6a414042f7832e 0xde0d2803685f3 0xb44167800f13a9)))) (q (q (q (w 0x5c60b88698834b 0x273a17dc4ad0da1 0x6141f54301848a 0x1b20c2c34f00e6) (w 0x96c144406d869e 0xcac229428982b2 0xc263d0814e860f 0x24ca187c1ef0841)) (q (w 0x2cdc36d4313888a 0x62e0c589b8863b 0xd32192c7e30ed1 0x45c008432b82fe) (w 0x344539411b8236 0x7741418a0a865f 0x2044c34335855e 0xce63d08a72866f))) (q (q (w 0xcd4159435781a2 0xbd60cb82f4866b 0x1664c180591541 0x774035816f03a9) (w 0x151415981530456 0x2a9a0eac55f0a1e 0x75c0ba435f8056 0xd8e215898a86c3)) (q (w 0x194a112c2d10449 0xe4201bcacf006e 0x281435243778f4a 0x74a1bec6f10cc6) (w 0x1c40a9437f832a 0xe160b787fe8703 0xe261d083a50ad9 0x15a21c8c4fd055d))))))) (q (q (q (q (q (q (w 0x20456f439f832e 0x1400580ea8743 0xdcc05388168747 0x12401089d686e7) (w 0x5440e581c90156 0x85c287853102a6 0x8402484da842f 0x5440e581c90156)) (q (w 0x20438c873114e6 0xacc10b82b08043 0x29c0a740498abe 0x1c22053c0cd01e2) (w 0x1a4c08340ab9576 0x2c54341c98282 0x50407d80a2842f 0x6ac41f40fb80ca))) (q (q (w 0x1ac1d2c1750283 0x155441988528753 0x92c28487190e4e 0x1c9c2aa89168757) (w 0x8021dac5090e32 0x1aea1dfc4810a72 0x1fbc38443c18356 0x54c1c7806b05d2)) (q (w 0x16942cd850f0f52 0x9360f5824c87a7 0xada1edc4b300fe 0x20244ed85a907ea) (w 0x6ac50c43e18a4e 0x1b340ee890887cf 0x1cd40e387ef0506 0xadc09183f504fe)))) (q (q (q (w 0x20241f085a90196 0x6ac37183e70a4e 0xf2c2b541c78cca 0xf4c173886f079e) (w 0x71c3158a6301a6 0x146437986650c92 0x1c443708703136a 0x1bf40d5826307b6)) (q (w 0x34c1d58152838f 0x95c035862b0e1e 0x5ec2b481d904aa 0x1bcc1ee82770d9a) (w 0xf3e0e3807f0cca 0x76411d806b0721 0x1b343fa817b0ad2 0xf3c324810f04ee))) (q (q (w 0xe7c0e386650d76 0x2ec14041c7838e 0x9de10182350406 0x8d21c8c4750b9d) (w 0x144363439f84ae 0x46e08d81ba80a3 0x4254830d0765 0x10ac22a81eb032e)) (q (w 0xf3e1aa85288377 0xf4e2158a0108b1 0x9c21edc4510ccd 0x4d40b843e1883e) (w 0xfbe50a87b682e3 0x190a145c4450515 0xfc636386b50bc6 0xfe6222875d1469))))) (q (q (q (q (w 0xe321fdc2571191 0x21da1fec39d01a6 0x157c28782af0e4a 0x103e12787d2880f) (w 0x107630980d30701 0x108611b886d0951 0x6ac0f68a19057d 0x110e1f586ec886f)) (q (w 0x6ac226c1eb138d 0x11a612d888c88cb 0x112239c11f0035 0x14cc28040458126) (w 0x84c0db829709aa 0x1c640528555055e 0x54c43f872301da 0x3fc11d80cb0056))) (q (q (w 0x1a7c33a86ef020e 0x11a4362812704c6 0x24e035865d0036 0x1840cb81b90145) (w 0x1b540768011020a 0xec04980c5018e 0xc5409840a582ae 0x65c0cd81b90146)) (q (w 0x294015802f020a 0x55c36a8093018e 0x842b640938076 0xacc24c855506e2) (w 0x3ec4bb86f50f72 0xd2c1a383c703ea 0x17741f683e9068a 0x1bbc36a80490b4a)))) (q (q (q (w 0x1bb40ab86d30cea 0x11cc00d84690d8a 0x108c22c40218726 0x3f406383b08093) (w 0x28a052c19b0622 0x6e2051c06506a6 0x1160ab8045018e 0x29424e80cb0e65)) (q (w 0x1ee402284590832 0x1b5405189770dea 0x6c234803b02ae 0x24c1c9806b08e6) (w 0x8434440458cba 0x24c02281dd03d2 0x1cf2010c65d00d6 0x1a4c4bb81430f72))) (q (q (w 0x5d2022c6c50daa 0x6440658a7305ee 0x143c022810701fe 0xfb406385a50abe) (w 0x28c05083450372 0x1bb40ab86d503ea 0x11cc00d84690076 0x2482022c0210cba)) (q (w 0x8ac00e80430426 0x143c2a281530452 0xf1c1f5873f0b4a 0xabc14181b70286) (w 0x7405840938566 0x54c0a782290456 0x24c2aa87190f2e 0x65c06580a1068a)))))) (q (q (q (q (q (w 0x1bbc08380ff0476 0x98c34f86d30cea 0xec3768157024e 0x11cc00d84690d8a) (w 0x1141c980210cba 0x31c36a81b88127 0xcc18a40a38126 0x194082801105c6)) (q (w 0x2740cb819900c2 0x31c06280a30142 0x8402283930126 0x8601d81570daa) (w 0x23ea01dc3830191 0x120c3f083d30726 0x18601782f2808b 0x832032c0010765))) (q (q (w 0x13940e540938186 0x197401b8338813b 0xeec24b40a18d3e 0x1e5c3a185d3080a) (w 0x6ac19a40a38a82 0x2c60d5897c814b 0x182061c1ab105d 0x1240ec84130606)) (q (w 0x6a030c42302fe 0xfd2062c0670186 0x31600d80c508ca 0x106c2dd85611251) (w 0xc5c24c849705fe 0x20d41e38442818f 0x1bd43dc80c708ea 0x1c542bb87270b42)))) (q (q (q (w 0x21ac2aa85590aba 0x1b141a283290562 0x2214141876b03ba 0x1b544be8423164a) (w 0x6c21e83f507fe 0x106439540c7888a 0x32622b845303ba 0x133424586930e29)) (q (w 0xfd4211876b088a 0x3ec141869481f7 0x1b1436a81f50c0a 0xfd40628689164a) (w 0x122a063c0c70342 0x11140638ac70536 0x1e6c2ac40c78036 0x31e063806681f7))) (q (q (w 0x9041c488a3055d 0xf4432080210c4a 0x1b4c33a86ef079a 0x47c04c40fd8d3e) (w 0x4240b040998c82 0x452c879881ff 0x18141e786f50f72 0x11d436282830d2a)) (q (w 0x6c41a8959099a 0x68422286890daa 0x1bb40c28604820b 0x4141e383d50372) (w 0x20bc2228439062e 0x31434486d500ce 0x257c03340c5818e 0xa6c5a44067818a))))) (q (q (q (q (w 0x11c2062c1f30036 0x2a5a063c84d077a 0x6c36a810583d6 0x216434983d2820f) (w 0x1bb448880448263 0x1b142158ac30476 0x115c1a28442808b 0x168441a83c7098a)) (q (w 0x1143dc82af0aba 0xa0c06286c500ce 0x3ec157404583d6 0x130437a87b908aa) (w 0x7ac02284750906 0x1b1403381070506 0x207405b4045818a 0x1cc45b81e307d6))) (q (q (w 0x13bc2d086050dda 0xd140dc85770e4e 0x15542ac855b0aba 0x130415786410192) (w 0x1b543778283053a 0x20b205bc4750da6 0x6e430286ed0ef2 0x133406483c7068a)) (q (w 0x452c40c98daa 0x11d42ac87270932 0x116207dc4830dea 0x18140ee81078372) (w 0x3ec0a1c82d0566 0x32422582e3085a 0x121c37a87b9016e 0x1a7c36a84750906)))) (q (q (q (w 0x314362801b00ce 0x50a05bc0450d12 0x7d458b40c98daa 0x1bb41f5834508b2) (w 0x10b4064855d0b42 0xcc41e386d505c6 0xf5434484c90996 0x4c437a40c98996)) (q (w 0x90c06440fb8daa 0x1892064c4cb01f6 0x197400080810ed2 0xabc2aa87190d12) (w 0x1b1434f80c90506 0x19c05b8b21018a 0x14d2022c045018a 0x2b4100816b0ace))) (q (q (w 0x5cc113822b080a 0x9140008624815b 0x1a7c21586f50382 0x54c0008036816f) (w 0x316272865d0382 0x16cc24b847d0159 0x130a064c72709be 0x3140ae86ed14b2)) (q (w 0x2dc06485090b3e 0x19c22d82630d3e 0x1bd420c80450dee 0x6c0cd82bf0856) (w 0x190421186f103e6 0x7ac1bf40b78532 0x1bc2062c1750356 0x3242ac40fb8846)))))))) (q (q (q (q (q (q (q (w 0x1a7c36287b9055e 0x1bdc033845b04c6 0x32637a801b008a 0xa0c20c801b016e) (w 0x6c062842b01f6 0x28c39080ac816f 0x324149828f096e 0x1ee454b868902e6)) (q (w 0x66c37882b90d8a 0x19d437786f50846 0x116c131869f0daa 0x6c02286f700ce) (w 0x66421580b70832 0x17044168b108147 0x228c2d985550b5a 0x1d3c151852b0e62))) (q (q (w 0x1bbc0b9827b0342 0x7d430281dd0cea 0xfcc0c78410815b 0x2de05180670de2) (w 0xa0c062c4e50fad 0x77437b81f5015a 0x19c22d81730d8a 0x2dc0f9801b008a)) (q (w 0x2b60f586890d3e 0x8ec25488c70dd9 0x16843b082270dea 0x12e4295852f09be) (w 0x7d406284e50396 0x2dc0b980ad03f2 0x7ac34481f30d8a 0x11437b869f03ba)))) (q (q (q (w 0x8ec2c940ad8146 0x137c3b082270dea 0x5cc36a81cb0a56 0x1a7c05680a313f6) (w 0x3f41f540b783f2 0x1bdc2aa859b07da 0x37419f40c9808a 0x15dc0a88153039a)) (q (w 0x1bb406487190e62 0x27ec22c83450cba 0x2dc0ef81e30c0a 0x6c13186d30cea) (w 0x1a7c0b980ad0146 0x16e02d8036816f 0x1a7c113822d0476 0xf1c1e880988193))) (q (q (w 0x1164376834507d6 0x1bdc06485430b42 0x2b4051801b008a 0x1340f089948133) (w 0x1cc0d981cb039a 0x15dc2f584bd0432 0xf441f5859b0b3a 0xae414182990c82)) (q (w 0x14c42a282270476 0x181413186750dde 0x2962026c173068a 0xa6458e82b904ba) (w 0xfac1f683d10c82 0x1154220804d0b4a 0x2643768459068a 0x1bdc0fc80b70d8a))))) (q (q (q (q (w 0x2b4051801b008a 0x312026c69f02e6 0x1ce0b9808b03c6 0x8431282410141) (w 0x1b1403986050043 0xf44320811f0b5e 0x11641a283eb0972 0x6c02286f70b4a)) (q (w 0x1a7c0b980ad0146 0x86010869e80e7 0x8430281e30139 0x86298869f02e6) (w 0x12943028485020d 0xac411d87b903c6 0x8432082951102 0x1bdc03386d50d8a))) (q (q (w 0x157c05680a3008a 0x29cc32e402180e6 0x96c05040998446 0x32404c822b00b6) (w 0x2b2a02dc69f02e6 0x181407f82810342 0x143c2a2802100b6 0x5cc00d80730a62)) (q (w 0x8602686ed0d3e 0x116436a83f30069 0x28c05680210de2 0x45c153402180ce) (w 0x1d7c3ba84370502 0x1164146817d012a 0x6ac0eb81d3152e 0x1b5403380450146)))) (q (q (q (w 0x6c0108689015a 0x75c10b8086809b 0x1ee401b81d480b7 0xa640e485a50d8a) (w 0xf8c09e813b07d6 0x1bb424683c5078e 0x13c235865d0b26 0x24b43af882b00ae)) (q (w 0xcb434f805b133e 0x115454b8459068a 0x28640eb802d009a 0x28c0d581d30326) (w 0x2b436a8067008a 0x6e00d80210d12 0x861ca83970ad9 0x1162aa85d31125))) (q (q (w 0x1a5a026c39b07d9 0xd744ae404f895e 0x1ea4057838b05a6 0xba41f6859b0aee) (w 0x6dc10d881880af 0xacc05380f1002a 0x16e157815301e6 0x19e478886d0655)) (q (w 0xac2039c10f0c91 0x9044ff409589fa 0x27607482ec8133 0x2922050c93f10a5) (w 0x162a051c9590a76 0x5d2056c45f08c6 0x2040ba40b794e6 0x3841bb868c818b)))))) (q (q (q (q (q (w 0xd1c2b184028193 0x1dec3a183410696 0x1e6349807881bb 0x3ee0ba812b06d9) (w 0x19e03382050559 0x80c07ec00101d5 0x4416685530666 0x8c43a640ff8406)) (q (w 0x41e11780ff150a 0x197c37689f70c4d 0xc343b541178df6 0x8141888ab90622) (w 0x4c61178a9f045e 0x1bcc3488a6302c5 0x4ee38486650c56 0x1bdc3178a8103c9))) (q (q (w 0x4f6380866902aa 0x4ec0ba84ab0516 0x3a409881070012 0xd3410280ff07ea) (w 0xce07f80330462 0xbba07fc39b0be1 0x19c01941078352 0x1407e406782ea)) (q (w 0x80c01980670382 0x29cc3f18ad88067 0x4c61fb815e80cf 0xae40ce81f10066) (w 0x103c12780010576 0x79c16c413b8536 0x4ec421827301f6 0x4ee0d5843a81f7)))) (q (q (q (w 0x69c3c7812b0ff1 0x3ec48182350f96 0x9dc0d083a08287 0x50c0ba80bf01fa) (w 0x8cc0b7890302f6 0x93c07d82350196 0x5ec127823e817f 0x1d7411f40fb83ce)) (q (w 0x3f60f3817b049e 0x93c2b48225047d 0x50e26081e702f6 0x58635884af0dc5) (w 0x103a08ac2d10229 0x61605f80fd0286 0x93c2b48af7047d 0x115a0cec1e702f6))) (q (q (w 0x34c0a941a9868a 0x1ae4256870c8367 0x2fc0c2819c836f 0x3c0ac80ea830b) (w 0x50c152896d046e 0x79c0bd80fd01f6 0x29740c28253081e 0x4ac4fe40fb817e)) (q (w 0x3f607d80bf02ea 0x50e0c782f514cd 0x494235895311ad 0x120c1d180690072) (w 0x4527823714ce 0x50c15c829f01f6 0xe607e8253017e 0x3dc26081671515))))) (q (q (q (q (w 0x50c15c8039146e 0x94c05f80fb01fa 0x1a6095865e8073 0x45c05f88b504dd) (w 0x1a4040800114b2 0x4ac07d81750072 0x17ea01cc0fb02ea 0x3541c7406980e2)) (q (w 0x6ca07bc39b017f 0x17cc309864100de 0x54c569801f0c62 0xce019823681f7) (w 0x442a982cf10f1 0x18208bc1a701fb 0x7bc22c406183d6 0xce0198232824b))) (q (q (w 0xca095c7a9127d 0x5660c0814384ae 0x183a02cc059022d 0xd9c075411780e2) (w 0x19bc35784d282cf 0x9a402180150252 0x54c05380f301e2 0x157c28784f9055e)) (q (w 0x34c439838d0b22 0x60614e89248253 0x119a0c2c48308d9 0x9c449c419d888a) (w 0x6ce12e8aea834f 0xd2013c3e1004d 0x10c346403584e2 0x2a41df41c989a6)))) (q (q (q (w 0x3c4114821506ea 0xe7406a82450a9e 0x174c2c8854509f2 0x24641c640a98f52) (w 0xa6c063827c839b 0x7561cc85d4818f 0xbe2094c39d0251 0x7741c241238246)) (q (w 0x20dc32941df8102 0x78e0ee8b1e83c3 0x79630e824b0d79 0x21a0fac18f11a1) (w 0x199a005c0070016 0x7a451441e183c2 0x84e1d481528403 0x20ea10ac3810c0d))) (q (q (w 0xf411642178486 0xb841958064807b 0x6ec4c6421985ba 0x21ac22282e107b2) (w 0x1fa10dc07f0dc6 0x86c25786b110d6 0xda44db82088447 0x86417980070402)) (q (w 0xf6444f806507ea 0x88c16e82e10636 0x86c2578655047a 0x2912104c39300fe) (w 0x10541798005005e 0x109c2548191032e 0x112421e889f07ea 0x82403f82dd0636))))))) (q (q (q (q (q (q (w 0xba41958acc8433 0xe6c03587eb05ca 0x6440cb814903b2 0xb8c21784a904c2) (w 0x82403f88590912 0x2cf402e81610432 0x25841f64209847a 0xe6c15a87190b36)) (q (w 0x1fc0ba80010292 0x17611e8b3d00ba 0x1364116851f02ed 0x44417482eb0a8a) (w 0x222c2d2811304da 0x1b8407083ed115e 0x172088c4af0cf2 0x118c1c6405d8412))) (q (q (w 0x17443587e08293 0x5de21482dd05ae 0xfa104c9a90d55 0x262210cc42906aa) (w 0xc1a10dc37b0d26 0xf5c24283e30662 0x10ac02e821b0946 0x7f401c801a8437)) (q (w 0x120c11287ba83fb 0x1c1c25686b68447 0x36406f84d2844b 0xfac2d2850f02a6) (w 0x23a4038834f0096 0x8642fe422780da 0xb7c1f18127044e 0x1abc4ef89fd05ba)))) (q (q (q (w 0x86c1e381fd0cde 0x5dc11141278d62 0x49e02e812702ef 0x1cba0bbc17700b9) (w 0xb9407183d7084a 0x1ea444d838f0c9a 0xfa42d2859b0a1e 0xf1c0cf815501a6)) (q (w 0x12b408e805d03fa 0x5dc4fe89df024e 0x88e1f988d2824f 0x5dc08e84290435) (w 0x89e09382610952 0x49c11383af0435 0x29e2093c177023a 0x166c1f6838101ea))) (q (q (w 0xe3c2c887a90a1e 0x149c100820901c2 0x82207ac9df13fa 0xf1408480c11166) (w 0x277c130812706ce 0x30602e8b1501c6 0x30400881ad0a21 0x19458a80e301ea)) (q (w 0xeb41d7839300ba 0x4744bb831b03fa 0x7ac0b2406584c2 0x42444e89de8183) (w 0x23d41a288ea81eb 0x3d41e2843113be 0xd9444489fd033e 0x1941d989bd01c6))))) (q (q (q (q (w 0x277a07ac05d024e 0x1940cf839302c6 0x17407a8305036e 0x194060817480cb) (w 0x1960fe80f50616 0x3d61a782190215 0x277a0b2c41907bd 0x3d447a417791ea)) (q (w 0xb8a07ac1fd13be 0x114c2518447090a 0x19408e805d068a 0x27f421580f502ee) (w 0x38a07ac19f03fa 0x1940fe80f50446 0x19403140f580ba 0x22e44b2406581ea))) (q (q (w 0x19409389e281eb 0x7ac464405d80ba 0x49e15a821280cb 0x5de035808106c1) (w 0x122022c39d0089 0xd240ba404983e6 0x1a6450485ff0427 0x60c019421980d6)) (q (w 0x53c06583508437 0x1af400f806b021e 0x23340fe42278c96 0x1af408782270d52) (w 0x1af400f80c50c96 0x6ac08a40c58c96 0xe32113c0a5022b 0x8be3d4879708c2)))) (q (q (q (w 0xd3c038821d0a15 0x2724356421d8702 0x10c269423180d6 0x29c1158abf003a) (w 0x13e42a28769029e 0x130c24c85dd0a1e 0xd143b586d108ee 0xe9c33886c107da)) (q (w 0x2afc118423381a2 0x143c2a287690456 0x1064119423181a2 0x8c42d285dd093a) (w 0x5c434c86cf074e 0x1dac36842318c3e 0x207424e84770832 0x8ce1a283a70bba))) (q (q (w 0x1d411ec2fd06e5 0x3cc078822b003a 0x13e42a28769029e 0xfa419082330a1e) (w 0x19c436086c907da 0x14da00ec0d1074e 0x8a440e847900be 0x15143938769014e)) (q (w 0x16942cf850f09f2 0x3441188175003a 0x187c1d386710d82 0x760b886990d9e) (w 0x142c3bd89f30d89 0x430f405f82a2 0xd3c2ff8085113a 0x1b1432b806b00be)))))) (q (q (q (q (q (w 0xbc5098a150d96 0x1eac4654075805a 0x862ba80210632 0x1e8c465805d14d1) (w 0x841a389f30af2 0x219c35689ab0226 0x1b0436480c90d32 0x216c2ff40218ce2)) (q (w 0x187c10e805d0002 0xe641cd83870d9e 0xd3c3ec89f28193 0x187c00080850bfe) (w 0x1d401080c90fd6 0x195c015801300d6 0x284c50a86cb0d8a 0x4e363802d005e))) (q (q (w 0x8602981190f19 0xbea017c75f133d 0x4840f786ad0046 0x1e340448087068a) (w 0x1ac084805300be 0x1b4203ac0130cae 0x17fc25681ef0046 0x187c1a2834f0002)) (q (w 0x1b1c087889d00be 0x27ca02fc3ff142a 0x16cc3bd84030422 0x159c284850b02d6) (w 0x1b4425885170bbe 0xffc50a86710d82 0x4041802e8193 0x21bc1a7861f0bfe)))) (q (q (q (w 0x1c643bd859b13e6 0x4c361806b0a16 0x32c15041198d8e 0x5ae34681530d32) (w 0x5ac06483d10231 0x18ec03a805f0d5a 0x1b1c32b845b00d6 0x106401f85fe80bf)) (q (w 0x27cc06e8345069e 0x142c08c877b0792 0x1ab408d816b0ee2 0x1b24361845b00d6) (w 0x285436380130d82 0x15c1f7403f87fe 0x1b3c1cc895f068a 0x98c256805d0da2))) (q (q (w 0x1b0422d806b007e 0xffc36386570ce2 0x86009805f0042 0x20ac508817f0111) (w 0x4c01086cb07e6 0xbd452340138d8a 0xfe1cc838a8043 0x3da02fca5711fd)) (q (w 0x3e437d407585ca 0x3260f388308113 0x1bcc14c81b3134d 0x8ec2cd82b9147a) (w 0x1b8c539887f0e32 0x183403780390d4e 0x384379406f83e6 0xe4353806f01bb))))) (q (q (q (q (w 0x1a440fc86fd0cca 0x2ae0b980aa80df 0x960ae825b0049 0x7c41168a3d0155) (w 0x1c3c197850909be 0x34419b823b048a 0x2e403780250c56 0xe43538691017a)) (q (w 0x130a012c66503f2 0x9143d6406f8732 0x832055c0d11302 0x1bca012c039004a) (w 0xad433240b994c6 0xfa42d286f30a1e 0xf444ac871081f3 0x1bf405c80f9078e))) (q (q (w 0x192434880010c56 0x5b2012c025038a 0xe9c1f6834512e2 0x1fc02e859b0e1e) (w 0xe435387690e32 0x431540b98102 0x1a4401286650172 0x56c43240258dfa)) (q (w 0x243c41a40b9853e 0xf1c1bc8711088a 0x12dc524871081f3 0x17544ab84750506) (w 0x18ac12583a701f2 0x221a012c0250d9a 0x10541a2816f00f6 0x166c172841f07da)))) (q (q (q (w 0x58c38c87eb0e12 0xe6c06982b50102 0x18ac34886f30cca 0x9637e80250e1e) (w 0x1ee1748399071d 0x1aea012c0010049 0xac3a641199376 0x91411540318062)) (q (w 0x2fe1ce80be8237 0x19920aec31307f1 0xfd421c83170af6 0x94536842300d6) (w 0x111450f8023068a 0x12b4388802503d6 0x846131805c82d7 0x940e380dd0d4d))) (q (q (w 0x5ae0b586ba81bb 0x92118c0250356 0x28640124233889a 0x12a42278176849f) (w 0x22cc18b83930f6a 0xba421f813b0e1e 0x8cc38483f500f6 0x53c28487a3049e)) (q (w 0x940e380dd0d4e 0x5ac37982310dfa 0x9b44cf86ba8277 0x1a9c26f822d03f2) (w 0x3740a981c70a12 0x75c0e9806b02de 0x5ae09d8109004a 0x17413487630e1d))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c0d585550d76 0x73c0a9823f0e32 0x4ec01286e300d6 0x9b410b870e839f) (w 0x1a9c35d805d04d2 0x73c01281c71062 0x55c4a486cd02d6 0xf020abc0dd0276)) (q (w 0x764035887f04da 0x95435381911432 0x940ab823b01ba 0x920abc60d0276) (w 0x4ec08786bb07ce 0x7e40e1815282d7 0x6ac4cf806b03a6 0x1a9c07081c39062))) (q (q (w 0x42410085a91012 0x1aec37980250ffa 0x19240b5813b021e 0x15ca0abc60d02ae) (w 0xc7c0b5c319072a 0xcfc1f583ed0096 0x142c38c877b0b36 0x5b417380710702)) (q (w 0x55c04580dd0de6 0x1bf409d87030dc2 0x104193816a8097 0x23c19f83eb07da) (w 0x1c64277877b0b36 0xd3c03883810a16 0x1040f4860c8083 0x1b8406e86f305ce)))) (q (q (q (w 0x1bf409d80250e06 0x12e025804183ba 0x42401282690231 0x10c059408b8506) (w 0x1ce03986ba811f 0xa40b680b90d99 0x43c13681110c92 0x1bcc53189bb0d76)) (q (w 0x940e081c70d4e 0x18ac37e813b0212 0x1da403588028053 0xe415c86a70322) (w 0x12c01440b3804a 0x267a014c13b0116 0x90441d805d03f2 0x1b8c1fd86a701a2))) (q (q (w 0x18ac09d8109004a 0x3e2045c0410096 0x1c3c4ab824b074e 0x12c31586fd0116) (w 0x1ca05cc0290506 0x2e4366829b053e 0x1fc014c13b0052 0x1694287812680e7)) (q (w 0x19243798a630986 0x1c4437e80730532 0xe435380d10052 0xfa2039c04b0c56) (w 0x1c9c2cd8499096a 0x1c3c2848719074e 0xae454a80b30476 0x18ac37e802500e6))))) (q (q (q (q (w 0xa438880410096 0x944dd807e8083 0x96014813b0212 0x255c12583a706f1) (w 0x94141808b0e1e 0xa438880410d9a 0x9637e804b0c56 0x18422684231521)) (q (w 0x94332402983d6 0x6640cd8258804b 0x11941548189142e 0x962020c0390d06) (w 0x7240a7404b83d6 0xfcc2ca89c480c3 0x22e509802480e7 0xa6c54b40b385ca))) (q (q (w 0x1004393849a8173 0x53445983090a12 0x1ac36f84750cb6 0x9e40ec8417018e) (w 0x1b9c165823b0322 0x614004800d14a6 0x35400782d1059e 0xa6c15c825b0c46)) (q (w 0xe405c869d0036 0x261c32d40c78212 0x7643e4806b03f2 0x188c50c8191018e) (w 0xa6c15c823b04b6 0x79c05c80390d3a 0x2e401c80b08173 0x7c456840b18536)))) (q (q (q (w 0x2e614d8865148e 0x219413e811f02bd 0x31e52381f10536 0x31c04982790869) (w 0x8405c890b12fa 0x2d2010c29b0072 0x2b7c28481a109be 0xda049c17302a6)) (q (w 0x3d42a140b58072 0x1a8431382450456 0x5d437f89eb0df6 0xe400d802114b2) (w 0x28a05cc0b50162 0x28e14d870b048a 0xcbc115824507b5 0xe3c2c8850f0a8a))) (q (q (w 0x5d4051817305d2 0xe400d802114b2 0x28e05c80b50162 0x18a430a80810125) (w 0x2c40ba829b0146 0x58c3294093816a 0x2c400d8a5902ea 0x24c352861b0042)) (q (w 0xd3c44540938072 0xd1402440a385d2 0x29cc38c859b07da 0x19fc35080370ca6) (w 0x2c401c801b14a2 0x199a05ac0930042 0x4244668615015a 0x151411481f904fa)))))) (q (q (q (q (q (w 0xb941c785910a1e 0x25f424584330826 0x6440cd8a17004a 0xa6c0f882b90476) (w 0x6c52c80370072 0x2d404980390042 0x24c01081308127 0x2010c29b10ca)) (q (w 0x1bd2010c0210162 0x7ac0e9409381c2 0x24c3d783808163 0x1aa4333828103f2) (w 0x63c3fe860f02de 0x74a058c0b110d2 0x74a05ac1e702fa 0xb441840b983ba))) (q (q (w 0x1ac049876e805b 0x1aa401681d10172 0xb613f828310d2 0x1c6408b868d0de9) (w 0x7741588555145a 0x1aa43338283005a 0x2d4367886904fe 0x1b9c14080b10ebe)) (q (w 0xb4177820c805b 0x7a40e14007800e 0x199c04386f501c2 0x172410186a90282) (w 0xb41fa82b7000e 0x276c10640078502 0xa04043800b0062 0x66450b8a190282)))) (q (q (q (w 0x1c4e381e902fe 0x41c4ec402d8356 0x5fc0cc8a17005a 0x1e0d58007138e) (w 0x1b9c00382750209 0x79c04a86ce805b 0x199c005891503ba 0x1c08486e700d6)) (q (w 0x6ac016827b0506 0x21409085c8805b 0xb60038053005a 0x2682029c92d0049) (w 0x1f40a58a9905ce 0xff41c888528127 0x81420385910bba 0x1e041c04095804a))) (q (q (w 0x20432d40b1869e 0x2e62378024816b 0x92063c4710049 0x1d7c01240dd87e6) (w 0x3e6235802481eb 0x92082c4830049 0x8140124107890e 0x46624280248223)) (q (w 0xfd2098c2070049 0x21e4012413b88b6 0x53646f80248297 0x920a7c72f0049) (w 0x24ec012415791e6 0x5ae340802482bf 0x920b6c45b097d 0x175c0124185941e))))) (q (q (q (q (w 0x6665498024831f 0x122a0e1caa30049 0x2be401241c788b6 0x73e46d80248393) (w 0x920cec45b0339 0x21f401240d781ae 0x1fe22d807e83a3 0x920ebc2a10049)) (q (w 0x69401241f18a7a 0x8064348024834b 0x92101ca170049 0x3f401242059306) (w 0x16602c802481fb 0x920b3c1670049 0x116c0b042078446 0x4e009802482c3))) (q (q (w 0x92017c02f0049 0x1cc012420d9106 0x4540b6802e804b 0xe6c44a402f8356) (w 0xa644324073856a 0x24c42e1415b82b6 0x250c3d28150842f 0x26ac26d858100ee)) (q (w 0x36406f856d0f86 0xb8c4b586aa81b3 0xd1406c836b0792 0x19dc45b83ed0642) (w 0x1a7434d866d0d46 0x36606e85950036 0x11140ab821705c5 0x63a06fc0dd0b2a)))) (q (q (q (w 0x12540a6841905be 0xd640e8847501be 0x167c3d487270716 0x1aa43de80d90b36) (w 0x1a7406e802511a6 0x1d4c3b940258036 0x36622281cf020a 0x7bc34c83230cfd)) (q (w 0x8c2fd81dd03ee 0x1ef402b8345069e 0x94352820901b2 0x1a5c34e869b0cda) (w 0x53a012c6a10036 0xba4352808b032a 0x9600d802505ca 0xd1453c87df0249))) (q (q (w 0x10602880408117 0x3aa06cc0ff0c0d 0x1c4a07fc009001e 0x7e405c410584ce) (w 0x5bc172840d007a 0x46e06a811a807b 0xd5a063c475018d 0x1b1c32f89eb0482)) (q (w 0x3ca0a6c6a10c4e 0x3c619080f1047a 0x20456c83250c41 0xb0c01486850002) (w 0xa0c0ae414f858a 0x90c159876303ba 0x53e0a78658831f 0x7740f682b30d81))))))) (q (q (q (q (q (q (w 0x12741a2841908b2 0x157c2cd85d307da 0xe641c585910f52 0x18020e7c2c70586) (w 0x1c41a28419024a 0x1d0c1a1833d0806 0x384124858d0ef6 0x1b4c16482c50586)) (q (w 0x1ba2092c14f0dba 0x1d343b586af095a 0x5bc03583450832 0xd0c19e84090806) (w 0xb0c2c6877b0e86 0x19620fbc2c9058a 0x2b6432c4125824a 0x16dc2be82c50586))) (q (q (w 0x5cc16182c90812 0x53c36e81250d0a 0xb1c161803e824b 0xb040f583fa807f) (w 0x19a0a7c1250d36 0x1a14000862101a6 0x19640a782c50586 0x7dc36e40678da6)) (q (w 0xfc0e7823b0096 0x49434d86d70da6 0x12c56c86848097 0xb0c01f858d0ef6) (w 0x1b5c32c86d3058a 0xfc03386e4807f 0xacc0f18152807f 0x42025c55f0a1e)))) (q (q (q (w 0xadc08a82bd0242 0x843634067830e 0x33406741258e02 0x7a40bb40cd807e) (w 0x53e0dc8456819f 0x115c03583450af5 0x1ed20b9c17b03b2 0x7bc17481fb00e2)) (q (w 0x111418b817303fa 0x93403f82850eda 0x28d20b9c0290276 0xac40b7828310f6) (w 0x77459241778396 0x13842aa844502ee 0x27c0a8850b0e32 0x12bc046807f02c2))) (q (q (w 0x27e0b981750072 0x221c22b80450339 0x97c3808073068a 0x42558b250dee) (w 0x117c24841518382 0x91406885d507d2 0x69c4694161874e 0xda0b9c42b01ba)) (q (w 0x10520c3c0cb046e 0x109c12b81830842 0x6cc16d83b28307 0x6760f983631016) (w 0xf9c0d587c70e39 0xb945368414834f 0x1ea4346838f00d6 0x5fc2d2859b0a1e))))) (q (q (q (q (w 0x3740c2417f81c2 0x80c59380b88367 0x8ac0fc816f01ba 0x2e626f87270452) (w 0x18a0d7c1af105d 0x22437840638726 0x197c52d85f48113 0x44f8826501f6)) (q (w 0x1bea07dc1fd02ea 0x1c4014895f1182 0x181c480850b0ef6 0x1ad4321810f13fa) (w 0x70600081fd0cbe 0x1c2c4038399112d 0x166c4a680c48397 0x3162bf85770a1e))) (q (q (w 0x22c20e5c9f30395 0xe64174810f00ae 0x182c2fe85f70be6 0xfc0e58071022e) (w 0x76602b80a2839f 0xc5c143844502bd 0x31409b81cb0af6 0x45c087834f00da)) (q (w 0x1af4333864b0c1e 0x72a036c1c103fa 0xfb42cd85770052 0x37c0e740c58732) (w 0x1c430181fb0216 0xfb42cd8577018a 0x76433140c58732 0x76c32785f514d6)))) (q (q (q (w 0x31601f8399018a 0x7f403681c10002 0x7ec06f810a82bf 0x21142fd410b8c06) (w 0x182c17488b31162 0x17f42fa810f0216 0xe640af8a7b069e 0x70400081fd00da)) (q (w 0x1074318406d80ba 0xe0400f8ad28217 0x51430a401f80e2 0x92c1f841458cbe) (w 0x31c429415f8d8e 0x2ac12281f903fe 0xd640af80390d42 0x1c64456826b0aaa))) (q (q (w 0x85437f8071021e 0x296402686b50c86 0x1b40a280d300ba 0x6fc06f407183fa) (w 0x43c3e086fb13fa 0x34c36c86b50c86 0x514038834f03fa 0x1b402e8a5903fa)) (q (w 0x3bc06280fa80e3 0x197c32a8667069e 0x143c2bb810b003e 0x1740fe85a50b36) (w 0x2884313401f80da 0x17452c801f00e2 0x1ec4fc401f80da 0x22bc1a581fd0c1e)))))) (q (q (q (q (q (w 0xf2c2b585bf00ba 0x166c1f483c70346 0xd2c1a387270f46 0x83c45785090e32) (w 0x18242f9810f01a6 0x3642f885fd0bea 0x7f4036801f0c0e 0x654019401f807e)) (q (w 0x84a036c257118a 0x502038c06b0102 0x31e34680c580d6 0x7a06cc8631561) (w 0x1c6c34640ef9382 0xfc2b240fb8ec6 0x51601f89408217 0x134a0afc03f15f9))) (q (q (w 0xfc05741a3807e 0x16e01f805a815f 0x18202bc03f00ad 0xfc0494061807e) (w 0xfe01f80f08127 0x7f2078c11f0401 0xe402841c184c6 0x10601c804080a3)) (q (w 0x49a0e5c39b02c5 0x1bac032412781a6 0x1b44125862f0002 0xe3a032c23b0072) (w 0x1140a987a90676 0xd140698713123a 0xe4368805d008b 0x73e0fe862f02aa)))) (q (q (q (w 0x16c125805d0e25 0x44c2af850f09f2 0x73c1f688af0b4a 0x1c1c317815501a6) (w 0x1b4413181fd0cfa 0x84435f41cf8072 0x105204bc6eb012e 0xba43ef888703be)) (q (w 0x1fac09e834505ca 0x204317815500e6 0x38438081750002 0x76637b86690d56) (w 0xffc045817f0099 0x77e28780c68117 0x31654080c50fd5 0x1bdc31781550116))) (q (q (w 0x77c2c8408b8cd2 0x18c0efc0e1071e 0x22a0f1c6ab1502 0x1c0435581d912ce) (w 0x25dc0d5851083d3 0x76404581e303d2 0x1bdc37586ab00ba 0x50a045c7010cd2)) (q (w 0x31637b80c50312 0x3140ba81830279 0x18bc0aa81cf0d7e 0x1c04334808b012e) (w 0x18bc02280728117 0x41437b81750002 0x62402540978e02 0x23d40268a810b4a))))) (q (q (q (q (w 0x11406980390da2 0x1c4c37b862f0496 0x1ea022c0390da2 0x11438987a9108a) (w 0x41401c86d1012e 0x1c3433487010116 0x19424e40c58dee 0x29e40f784590832)) (q (w 0x166c2e983ed068a 0xe436880970e26 0x19a4380808b020a 0x7bc5324065818a) (w 0x3a41c0878b0c22 0x2792062c0cb01ce 0x1c64532859b03de 0x39c07480c50f16))) (q (q (w 0x1140328189037a 0x19a401c86d1012e 0x11604581050e02 0x51c205804b0bb9) (w 0x11641798419139e 0x29e40f7830f0316 0x1bdc0708105068a 0x1aac12187010cd2)) (q (w 0x1960458713008a 0x166c2cf822f0171 0x19404bc3ed0e6e 0x41438987010486) (w 0x11435580e10116 0x25a032c6f70cd2 0x25e37b86ab01c2 0xfb2062c9c114f1)))) (q (q (q (w 0x1aac38080c502fe 0x140c4df40c58dee 0x13442ee816f0a1e 0x29e422c8419093a) (w 0x18bc1228097068a 0x19436881ed018a 0x1c4c38086690dee 0x114355808b020a)) (q (w 0x281423180b880cb 0x1da41228509115a 0x5d400080810c5e 0x19a437b806501c2) (w 0x1aac04581050e26 0x59422c4065808a 0x5d403581ef137e 0x143c3a18a730d1a))) (q (q (w 0x16442c68611068a 0x2a0403d821d1116 0x1aac07080650e1a 0x22c3898105008a) (w 0x11637b86690e02 0x8d2032c245007d 0x16608881c300b2 0x246a045c0e10439)) (q (w 0xc44ed40978486 0xe3c00c80608063 0x138c45c80f3014e 0x34447b854309ee) (w 0x29c00a81a28033 0x278200ac04301e6 0x10e00885530596 0x186174839b0fd5)))))))) (q (q (q (q (q (q (w 0x1e3c000885d0eea 0x2d402185a70b46 0x2252021c1750022 0x45402140a78732) (w 0x1db408e40438022 0x4416685530086 0x2d60d6875a8087 0x86a062c345112d)) (q (w 0x6c2001c00304ae 0x7bc0ba40d180da 0xd142d0804c81d3 0x47625a854e820b) (w 0x55452c83930e29 0x17452c413d8c4e 0x4f4259825e8287 0x29641c9806c827b))) (q (q (w 0xd1407241478286 0x189c05883eb0be2 0x5d453987190b36 0xdc1c98143034e) (w 0x2c652c8615028e 0xf944f982070111 0x204285877b0162 0xdc0d3817514e6)) (q (w 0x18941c98143028e 0x4f452c86150c4e 0x6c03681fc8163 0xe4c52c80b10736) (w 0x51e2558044827b 0x4f425587150e01 0x215a0aaca590726 0x2240a6813f04ba)))) (q (q (q (w 0x5d428485b3040e 0x1b435081a7024e 0x29641c9865f0286 0x4f437681550162) (w 0x26ec28780b68113 0x255c1f482830b4a 0x33a058c3c70772 0x54c0ba86050356)) (q (w 0x2c41da8a730702 0x4f6125865d03fa 0x32c09fc1f51649 0x1b1437b813d0287) (w 0x1d1a0aac6f50072 0xedc266816591de 0x11140d7882f0186 0x32c0aa813b0eda))) (q (q (w 0x1b1425586f7027a 0xe437a81fd0dda 0x166c4b0804c82ab 0x424003417f8e32) (w 0x1e15a887702ea 0x1bfc33386bd02fe 0x4262558045095e 0x1cdc190812d0215)) (q (w 0xd6c22e805f0baa 0x1adc173809f0252 0x12bc25581bf03b6 0x4ac2cd409f8496) (w 0x17a085c86f03aa 0xf1c0e6845d00aa 0x12ac02280890216 0x1e8c05040558496))))) (q (q (q (q (w 0xad40ba40a18e4e 0x15436c865f014a 0x92c05085090ab2 0x42404f80558112) (w 0x1e9a04fc0890082 0x1af4385800705d2 0xf1c48c40a18cce 0xa140f2807b0216)) (q (w 0x12bc04481bf011a 0x12bc02a80a0811b 0x30c0ba40a58112 0x28404680a500a2) (w 0xe4044809f0276 0x2362558045095e 0x30c4178165038d 0x27e09d8445035e))) (q (q (w 0x2340658ad3027e 0x55425584af008a 0x524114408d8112 0x5c4052c4df0f46) (w 0x1aa400380210a12 0xdc00d86670d7a 0x24c43f4109895e 0x58412280190156)) (q (w 0x76c33786b7015a 0x13e25781bf009e 0x154363801d0cad 0x114084804f0042) (w 0x23400d80370956 0x13e402d401d8112 0x1694089855f0a1e 0xfa2027c04d115e)))) (q (q (q (w 0x4142ae403f807e 0x156222818f0e52 0x35a00cc1f90031 0x157c4704005800a) (w 0x16e02682830b4a 0x37a046c24b0129 0x84c08b40938dce 0x1c2c03081cb00d6)) (q (w 0x25637a86670126 0x12b402240ab803a 0x91a055c6bd0156 0x8140ba828300e2) (w 0x183c078811f0356 0xd2c1a7813702be 0x15542cd804d07d2 0x19ec38280070e32))) (q (q (w 0x199c06980390d9e 0x2ac04a80450dea 0x312038c01d0112 0x3343948077021a) (w 0x1904258813d088a 0x7040fe84b30302 0x256125865d0cea 0x277402f84b512ad)) (q (w 0x11445d8641023e 0x7f40888089012a 0xe4362824b003a 0x4b4047409580e2) (w 0x143c43b815304d2 0x17c2ea85dd06de 0xd640e884750932 0x29ac069824b0252)))))) (q (q (q (q (w 0x20d2020c0890082 0x1cdc00f847507ba 0x55c39483450372 0x92c02fc4450eba) (w 0x23e00e80710112 0x34c3f5821d0431 0x23c32b8a150d96 0x10401c82210112)) (q (w 0x10600e8071012a 0xde44ab84b703a9 0x114048808f8496 0x1c401c80890082) (w 0xd1402d4041812a 0x1142228729093e 0x16e088824b011e 0x16c02880130749))) (q (q (w 0xe400e80890082 0xb8a020c09500e2 0x227c083878f05e2 0x37400281d103e2) (w 0xf7432140518db2 0xe3c4588919021e 0x1bea02dc65f0dda 0xd6402d82e900a2)) (q (w 0x23435a89fd0252 0x74044865f01a6 0x1b1c37f824b0dda 0x1e7a020c0390082) (w 0xb9446680f704da 0x37405c83010a12 0x174a028c24501aa 0x273a038c5dd063a)))) (q (q (w 0x5c032408d81ba 0x166c079822b07d2 0x1ea408984f90a8a 0x3dc45988f50b22) (w 0x7e43cf80f6802f 0x374046818505ca 0x822032c24501aa 0x74044813500be)) (w 0x37a04ac0410d52 0xd144b840ab834a 0x28c47a85fb015b 0xc585d2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,139104932913335),(2,127005875069042),(3,86447346529745652783767577),(5,9866182799),(9,105562713768000),(10,3189387694263515032369334504629069220740775951),(11,11053721301619061488093166188639214806018258313238),(12,29743261473151712329543623216120168473),(13,1491030),(14,136349643333657),(15,12483526800),(16,16980123835),(17,16980246704),(18,6863008513227921547287),(19,139104933019879),(20,1892527),(22,1116995523670302840),(23,56523997470041351178502278),(24,8523238036351483240583),(25,1121499123901980838),(26,127558852821201),(27,12215058455),(28,1581239),(29,121506505072786),(30,4949479931739378680936744920473622),(31,32156158261736723930597767144552402561002314481670),(32,136351724011545),(33,9799024774),(34,2064508),(35,1837652272113909830),(36,15503851713),(37,130872677081342682534764566),(38,1585320400987488281),(39,1115169304108169202560255507446465353897680918),(40,38383912832131136337429886497234083865),(41,842266599142613106),(42,5131749240533077823745815998816281),(43,282281462375986494279235420183),(44,846779546632380530),(45,5131749240230846292280965241176086),(46,2039994),(47,626453879393640028883032481848),(48,3800466176178858958862),(49,16711360601),(50,41875712476771427972918637207063289881),(51,1017916332405285031),(52,819734300642762767),(54,136903694704823),(55,12987070844371909402653),(56,13909110774745033596950),(57,3579060207450853728281),(58,12618469216075332902937),(60,121510599082160),(61,12618117938603604238358),(63,16912957555),(68,1245273),(69,3800466176180469620753),(70,571988144442542135725045243926),(71,37783396411920547626623001),(72,105565599539264),(73,1139547060669710450),(74,74960263689502902821765145),(75,7626953570371634206016490975977494),(76,2398324453952106733582),(77,136902218031249),(78,824242854582894678),(79,76473708711616586152329331),(80,614087777147791399817660538902),(81,3800466176732372844561),(82,127243685661941273557655574),(83,1292599620019085392),(84,849264348114804446113095409689),(85,1139537711801483378),(86,139101174112337),(87,1022572930636008767783925579810),(88,4482875548555297003960490411630614),(89,127004734013511),(90,15839125643),(91,157241839968278),(92,127247965455200005283831830),(95,12618117929805699014681),(96,16711811247),(97,139103389049007),(98,344397826641041628952763857015894490423318),(99,10552379879505288159263),(100,106115422871694),(103,788223403009237007),(104,139104932790455),(108,74962440743135703331070106),(110,15504007282),(111,139103724650610),(113,1135033562417520711),(114,16711811217),(116,11879456814),(119,106115355607193),(122,7158178972145177116786),(123,12618009843414642122777),(124,124808731189362),(125,36573216069578322816000014),(126,6899906522572792053874),(127,13087473815),(136,102816619585650),(138,13087760559),(140,136905641074802),(141,11437526309087280939033),(142,113643639274780257918836761),(145,102816284008587),(146,102812659482688),(147,1288132303603884057),(151,136902889455769),(152,100617327632498),(154,1116992773347090489),(157,15436898419),(160,12550791310),(161,139103724560407),(162,123624987840963526472687634),(163,2064499),(165,1017928977057505394),(166,8486367065100608340015),(167,1062966073312542865),(168,124527882608765619505848351),(171,139104060350578),(172,136901748514951),(173,106115422724241),(174,16980082864),(177,3800425643783286415385),(179,950343094393421938),(180,136351925117048),(181,1139531666165416050),(182,6899902032168378056819),(184,1116998272919207993),(185,16711999602),(186,1425454),(187,53175245745565932745649492820238917646),(188,16912375894),(193,16711999671),(195,101166211072023),(204,842274297670410354),(206,16711688344),(207,138550948593688),(210,107214867447922),(211,136903694704815),(212,15839133777),(217,1135043461042815090),(218,12322888965331752198158),(219,138553901662310),(221,136905037086929),(222,100617059246230),(225,842274297670066290),(226,106115422896285),(228,1098993770350174322),(229,3800466176179932749849),(232,134155922456690),(235,102816619348082),(237,12483190814),(239,56523738823774312923062303),(240,1116998272918429726),(248,124257096065138),(254,1523798),(257,127558852329586),(260,138550948839478),(261,102264782872600),(262,102816619257970),(270,3800466176178858934289),(271,16980058287),(274,16912957541),(275,1441254696840339512),(284,824256600088977543),(296,102262702284858),(303,138548666589208),(315,842274297670353043),(324,106114617417881),(328,58034047809302028981575737),(341,6789108968389319221393),(346,1288077325338140697),(347,15168037003),(362,12282355851),(390,136903225057464),(393,16980189360),(409,124258371461295),(431,824254950485975175),(444,4612231005115496538168),(446,8486321985117426696206),(448,157232243326993),(463,136901480038550),(464,211692274780987414),(465,10201784459),(466,12550520878),(469,86749762600709384632279065),(474,86749762600709384699387960),(499,12550873263),(552,16980582430),(564,106115422724249),(592,129757875871889),(623,3449143),(624,3481903),(636,3547417),(646,1116998272918749241),(647,3547423),(674,3547447),(679,13872496542762075086873),(680,9298023807094151676058),(699,3383631),(713,1121523863584702640),(714,1851597),(720,3514721),(730,941305654340567110),(780,16980574425),(827,1585333595798208599),(906,16980582616),(908,3383583),(909,2629919),(915,3449209),(932,226505905602577),(934,102816082608270),(949,16980443344),(950,16980394186),(977,3449175),(978,2810143),(980,3383639),(989,139103053611202),(991,2892119),(1000,102816149790886),(1013,3247018808625449869326),(1014,3579060207452397428761),(1016,138550747488286),(1029,14564270256),(1048,102816149790862),(1070,684627416971264024),(1077,139102785208514),(1082,157786428899416),(1093,3579064714900986707990),(1103,16980394189),(1113,3247018808627060531226),(1117,4612122915974116999197),(1118,12282175623),(1141,16712040656),(1146,3579060207452397232153),(1190,1585333595798167632),(1191,120960373448843),(1199,2072784),(1200,2072657),(1207,55012581810496695578968118),(1208,139102181138577),(1212,15570698321),(1231,102816284008602),(1248,12953264273),(1256,114912589840528),(1257,873796744135131270),(1263,16912957470),(1272,9664061455),(1278,16912957536),(1286,126449676247070),(1290,126456722677824),(1292,12416573610),(1295,16980443312),(1333,15503081502),(1334,15637799054),(1337,157233317142550),(1365,1040432681274720431),(1366,127005942538390),(1374,7158178970498392998043),(1378,16980443329),(1401,2398328957001978265617),(1402,6442901527),(1408,837770698042949747),(1450,16980123753),(1461,136902218285201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1a6406280ab0d49 0x824329801d012a 0x224020801b006e 0xd144af8044812b) (w 0x1af4333804f095a 0x112027c7050cf6 0x13c02ac08f00aa 0xdc00d8089026a)) (q (w 0x112027c0950082 0x183a055c4ad01be 0xba405188f5015a 0x12b402280ab0e16) (w 0x2ae36786bd0cce 0x14404680a900e9 0x285400b4051848a 0x91433886c90d5a))) (q (q (w 0x2a403d86b8802f 0x1c45aa849c80eb 0x914028801700ea 0x25c42fa40178966) (w 0x198c44580a3068a 0x5c5358a0d0cae 0x164427c8014802f 0x3dc45987eb00de)) (q (w 0x2e417285090b3e 0x562568245011a 0x1f427c859b007d 0x23d42c887a900ee) (w 0x38c07b88b30fd6 0x894256866f002a 0x91400b804513be 0x6c044804f0156)))) (q (q (q (w 0x10400e81a5006e 0xeac0934015812a 0x224058808f008a 0x194c35480370036) (w 0x108c01a8048802f 0x7bc418403581ba 0x17ec0358175007f 0x1a94051806102c6)) (q (w 0x7400b8699006a 0x6c01b8653002a 0x24a00bc0890082 0x6201ac4b300a2) (w 0x1940d988bb0cf6 0x661318035008a 0x4d400c80550141 0xdc00d801d0112))) (q (q (w 0x5c00a82630082 0x7404480348033 0x5c02080370036 0x3dc0b780b2806b) (w 0x142426f87a3045a 0x1940d9800703f2 0x6c00e8089006a 0x5c00a8041006e)) (q (w 0x2a450a80f6800f 0xd613184b30042 0x4c36581630749 0x5bc26f811a8093) (w 0x7b406381d30a12 0x1bc323404f8356 0x1c640fc859b038a 0x20415a81cb06fa))))) (q (q (q (q (w 0x13c0ba40518036 0x114122804900a2 0x1c050801b006a 0x6c00e80890032) (w 0x541318041006e 0x4741f44007802e 0x1ea4054859b0ba6 0x199c5358a0d01ee)) (q (w 0x6c00e8089000e 0x5c00a82630082 0x80c1ac803c800f 0x1b1a00ac08d03a2) (w 0x1bec174805b158a 0x127423a8419002a 0x1ad44fe80710a9e 0x5637f82450cbe))) (q (q (w 0x1bea00bc0c7016d 0x127408d80bf0802 0x1c9c26f87a30172 0x5c00a4019848a) (w 0x1bfc00c85090cbe 0x22401b80070d42 0x1e020801b003a 0x56555803113a5)) (q (w 0x54422281dd02ed 0x142c38c84e10aaa 0x540ba8a730102 0x18543118aad0746) (w 0x258444540158416 0x1894044862905d2 0x12843dd4019800e 0x2bcc1da85f1088a)))) (q (q (q (w 0x8ec1f3817514e6 0x2241058019002a 0x189c30a862d0c46 0x25c1c64015800e) (w 0x142439384df0f46 0x97a00cc20b002e 0x22400c861b002a 0x1c30a862d0c4a)) (q (w 0x29cc0748022802b 0x16442f883450a1e 0xba403d80a31116 0x6406f86288033) (w 0x18943118089003b 0xc600386270c5a 0x72405d80d904ed 0x8d40b3885d0296))) (q (q (w 0x44400381c300b2 0x1efc03d4035841a 0x6cc1bc862907d2 0x67c08880350476) (w 0x18b40448031008a 0x1c31386150c4a 0x188c00e4031802a 0xde443a8016803b)) (q (w 0x5c400e8045033e 0x22400a80310c36 0x189c30a86250c5a 0xda00ac0070c3e) (w 0x82c04f80150286 0x5401b80cb000e 0x140c68290803b 0x18a44b08056800b)))))) (q (q (q (q (q (w 0x61c11a8131000a 0x189430b80890476 0x32c00386270c5a 0x1600e8015006e) (w 0x18b404481d700bd 0x32c003861f0c4e 0x1400e8015006e 0x76003825e800b)) (q (w 0x1400e81d7033d 0x1c00a80cb006e 0x18a410580de800b 0x22430a80370032) (w 0xe4312862d0c46 0x1c00280210c4e 0xd3c0ad85f0802b 0x166c03783ed0c26))) (q (q (w 0x18b40cf80170e32 0x185431780390c36 0x18940448627006e 0x1c00a80050072) (w 0x140c1801a800b 0x227c435806c800f 0x1b540fe801b000a 0x1e0bc80070276)) (q (w 0x34200ac05d0009 0xc09d889f10d6 0x3c0214003800a 0x564001800d001f) (w 0xe0a38015000a 0x1341a2844511d5 0x1409387190b36 0x90405285088033)))) (q (q (q (w 0x6409286a1024e 0x34c00180150966 0xe0a38089000e 0x6840d583a102e9) (w 0x8d40b780eb04ee 0x1412b81590066 0x1e00d81fd0222 0x7f400380cb03ad)) (q (w 0x164a003c0030036 0x75c0cc819501fe 0x1412b805d0066 0x1a9200cc003002b) (w 0x1e8c1c782e902e6 0x1404481270a12 0x27c404c401d81a6 0x2dac06081dd02ea))) (q (q (w 0xecc16b830d1016 0x10ac25284a90232 0x25e40394031800a 0x65c0cd83e702ea) (w 0x5cc024801d0062 0x1c002801900ba 0x77a00ec0890006 0x53437d817505d2)) (q (w 0xc0b9801d0d42 0x14003801900ba 0x5bc11540038112 0x114402240078096) (w 0x6600180050956 0x7600c800314d5 0x222a018c4510009 0x66406584330352))))) (q (q (q (q (w 0x95c1cf81f104ee 0x1fc410681590022 0x14044803100ba 0x1974506865b0cbe) (w 0x4600e80190006 0x28c1a280e50be9 0x198c50680370fda 0x4400d86530cbe)) (q (w 0x7400180050112 0x12ac01080448007 0x140ce80028023 0x111424481ba8007) (w 0xc12f80270ed6 0x1c5200cc005083e 0x14311859510d6 0x6409d800304be))) (q (q (w 0x640b980048033 0x5600c8014803b 0x1742c8850f002d 0x5430d8037071e) (w 0x185400e862905d2 0xc31280050112 0xc01480008007 0x5c0678068800b)) (q (w 0x89a00ac1ab02a6 0x5e00d80150e36 0x66001809d0379 0x7600182551601) (w 0x7200cc0190035 0x21c3a6401d82f6 0x6ac03381bd06be 0x7615b8003003a)))) (q (q (q (w 0x1ae434b808b0bf9 0x504005816c8043 0x9e0d583330786 0x6400e813b0042) (w 0xc000813b056e 0x9a010c005095e 0x435a801d803a 0x8409d84af0006)) (q (w 0xc5c2da4021800a 0xba403f876d0046 0x6435c86bd04a2 0xc000813b056e) (w 0x2f40c882aa8033 0x19c4cf8551005e 0x20c43e88abd010a 0xc0d581150186))) (q (q (w 0x1ad2011c1ef056e 0x7bc01184af0032 0xc00080050276 0x45409740198042) (w 0x8609d85950006 0x9e2fd80690369 0x172004c009001d 0xc00080190042)) (q (w 0x72007c1db000a 0xc000800f0046 0xa007c0050276 0xa24007801981de) (w 0x440018001001e 0x39c021400f801e 0xc0de88bd05aa 0x1e2a280068023))))))) (q (q (q (q (q (w 0x760ab81ef029d 0x86385821d0c1d 0x4600180110001 0xac09981390201) (w 0x29b40b58087078a 0x287c0ae80b513a2 0x87c222895f0626 0xc000861903d6)) (q (w 0x7e007801f07ba 0x72011c0e10049 0xc000800f088a 0x3c00881a5003e) (w 0x164403d81b6803b 0x40b48243000e 0x24402281fd0006 0x7f400780230412))) (q (q (w 0x740228011000a 0x744fe801d13be 0x260068008800f 0x26004809b0005) (w 0x3f2003c05d000d 0x39c0eb400d801e 0x4440918239001a 0x360018001001e)) (q (w 0x461a780a70701 0x7601f808512dd 0x3d200fc02d007d 0x3c01f80850106) (w 0x1ec3d280148047 0x3400d80030002 0xd3c2cd894c802b 0x9601385fb0aee)))) (q (q (q (w 0x6ac00e812100a5 0x760018001001e 0x6c35486a5004a 0x960028007001a) (w 0x8400880150c15 0x3ea008c00d0036 0x9ec03580130506 0x44011803f003e)) (q (w 0x400781150356 0x9407080050006 0x46003800d0036 0x12d41a2876b0089) (w 0x12644a686770832 0x157439385a1093a 0xc00082270ab2 0x784006801b0732))) (q (q (w 0x3400886570cce 0x2bd400b4011800e 0x1b1c32f86a10a1a 0x3400180010022) (w 0x15dc3a44011800e 0x72009c0270bf6 0x1a940318013001a 0x34002801b0006)) (q (w 0x182a009c011000e 0xfb4174834f0012 0x1e8c2cd8063071e 0x406385090e32) (w 0x38400880050006 0x1c006801b0026 0x4e1a280c08013 0x15dc0578145008d))))) (q (q (q (w 0xfb4445859b01b6 0x3c00180010026 0x283433186530c9e 0x24031800d0036) (w 0x4400380050006 0x77c1c981a68013 0x197c37d86a105d2 0x400280110012)) (q (w 0x1c006801b0006 0xa003c019000b 0x2004c0051382 0x1c00280030512) (w 0xec03c8102800f 0x3b415b80f9129e 0x5f40c9899f010e 0x79c00587d1157a))) (q (w 0x6ac0648a1908d2 0x40028039001e 0x45400380090006 0x380030002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h39 h55 h56 h59 h61 h79 h84 h86 h90 h95 h109 h117 h120 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u120 (R u117 Z2834 117) 120) 127)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have good : Claims4 f s2082594 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1260,Z2604,Z3904⟩,⟨(R u39 Z320 39),(R (R Z1499 u95 95) u125 125),Z2990,Z4018⟩,⟨Z614,(R u34 Z1814 34),Z3452,(R Z4140 u112 112)⟩,⟨(R u84 Z951 84),(R u98 Z2160 98),Z3697,(R u84 Z951 84)⟩⟩,⟨⟨(R u1 Z102 1),Z1341,(R u120 Z2679 120),Z3926⟩,⟨Z404,(R (R Z1547 u86 86) u90 90),Z3113,(R Z4041 u112 112)⟩,⟨(R u109 Z663 109),(R u34 Z1916 34),Z3517,(R u109 Z663 109)⟩,⟨Z1023,Z2236,Z3762,Z1023⟩⟩,⟨⟨(R u1 Z199 1),Z1400,Z2753,(R Z3950 u107 107)⟩,⟨(R u65 Z449 65),Z1659,Z3221,Z4065⟩,⟨Z719,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3577,Z719⟩,⟨Z1129,(R u111 (R u109 Z2315 109) 111),Z3800,Z1129⟩⟩,⟨⟨Z275,(R u84 Z1440 84),Z2922,(R Z3973 u79 79)⟩,⟨Z531,(R u98 Z1739 98),Z3335,Z4097⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2085 u45 45),Z3620,(R (R Z826 u79 79) u112 112)⟩,⟨Z1185,Z2375,Z3868,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1280,(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨(R (R Z352 u79 79) u103 103),Z1504,Z3003,(R Z4023 u107 107)⟩,⟨Z618,(R u98 Z1829 98),Z3463,Z4155⟩,⟨Z961,Z2179,Z3716,Z961⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1364 u31 31) u59 59),(R u120 Z2690 120),Z3934⟩,⟨(R u1 Z414 1),Z1606,(R (R Z3122 u123 123) u128 128),Z4048⟩,⟨Z677,(R u98 Z1932 98),Z3538,Z677⟩,⟨Z1063,Z2247,Z3771,Z1063⟩⟩,⟨⟨(R u1 Z211 1),Z1407,(R u117 Z2787 117),Z3958⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1669 1) 34),(R (R Z3225 u125 125) u128 128),Z4071⟩,⟨Z723,(R u39 Z2015 39),Z3582,Z723⟩,⟨(R (R Z1153 u31 31) u55 55),Z2341,Z3830,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u61 Z1457 61),Z2948,(R Z3980 u79 79)⟩,⟨Z546,(R u39 Z1763 39),Z3352,Z4101⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2114 u107 107),Z3637,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u84 Z1214 84),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3873,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u18 Z1290 18),(R (R Z2642 u119 119) u123 123),Z3917⟩,⟨(R Z378 u16 16),Z1514,(R (R Z3017 u90 90) u114 114),Z4031⟩,⟨Z630,(R u98 Z1839 98),Z3488,Z4166⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2196 u47 47) u59 59),Z3724,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),Z1381,(R u117 Z2732 117),(R Z3940 u79 79)⟩,⟨(R u1 Z423 1),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4052⟩,⟨(R Z695 u16 16),(R u98 Z1948 98),Z3543,(R Z695 u16 16)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2270 u107 107) u112 112),Z3786,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z1426,(R u120 Z2901 120),(R Z3963 u79 79)⟩,⟨Z518,(R u98 (R u65 Z1695 65) 98),Z3318,Z4078⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2026,Z3602,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R Z1176 u95 95),Z2345,Z3854,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 Z309 39),(R Z1468 u31 31),(R (R Z2961 u123 123) u125 125),Z3987⟩,⟨(R Z588 u16 16),Z1782,Z3397,(R Z4118 u107 107)⟩,⟨Z934,(R u34 Z2134 34),Z3651,Z934⟩,⟨(R u84 Z1225 84),(R Z2513 u53 53),Z3895,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1303 18),Z2647,Z3922⟩,⟨Z395,Z1529,(R (R Z3094 u59 59) u64 64),Z4035⟩,⟨(R u109 Z651 109),(R (R Z1877 u45 45) u53 53),Z3495,(R u109 Z651 109)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2229,Z3756,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z172,(R (R Z1393 u95 95) u123 123),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3945⟩,⟨(R u65 Z440 65),(R (R Z1654 u95 95) u128 128),(R u61 Z3187 61),Z4059⟩,⟨Z703,(R u39 Z1959 39),Z3561,Z703⟩,⟨(R u18 Z1088 18),(R u111 (R u109 Z2306 109) 111),Z3792,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1430,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z3967 u79 79)⟩,⟨Z525,(R u98 Z1731 98),Z3325,(R Z4086 u112 112)⟩,⟨Z815,Z2064,Z3616,Z815⟩,⟨(R (R Z1180 u95 95) u119 119),(R u109 Z2363 109),Z3862,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z316 39),Z1490,Z2968,Z4011⟩,⟨Z598,(R u34 Z1801 34),Z3439,(R Z4133 u112 112)⟩,⟨(R Z941 u20 20),(R u98 Z2151 98),Z3683,(R Z941 u20 20)⟩,⟨Z1235,(R u34 (R u18 Z2557 18) 34),Z3900,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,(R (R Z2615 u55 55) u59 59),Z3905⟩,⟨Z329,Z1500,Z2992,Z4019⟩,⟨Z615,(R u98 Z1826 98),Z3458,Z4147⟩,⟨(R u84 Z952 84),(R u98 Z2161 98),Z3703,(R u84 Z952 84)⟩⟩,⟨⟨(R u1 Z103 1),Z1344,(R u120 (R u84 Z2680 84) 120),Z3927⟩,⟨Z405,(R (R Z1548 u86 86) u90 90),(R (R Z3118 u123 123) u128 128),Z4042⟩,⟨(R u109 Z664 109),(R u34 Z1917 34),Z3524,(R u109 Z664 109)⟩,⟨Z1025,Z2240,Z3763,Z1025⟩⟩,⟨⟨(R u1 Z205 1),Z1401,(R (R Z2776 u53 53) u56 56),(R Z3952 u112 112)⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),Z3222,Z4066⟩,⟨Z720,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3578,Z720⟩,⟨Z1135,(R u111 (R u109 Z2317 109) 111),Z3813,Z1135⟩⟩,⟨⟨Z282,Z1447,(R u61 Z2931 61),(R Z3975 u79 79)⟩,⟨Z532,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3337,Z4098⟩,⟨(R (R Z827 u79 79) u112 112),(R Z2089 u45 45),Z3632,(R (R Z827 u79 79) u112 112)⟩,⟨Z1190,(R Z2381 u112 112),Z3870,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1282 u81 81) u90 90),Z2624,Z3912⟩,⟨Z353,Z1508,(R (R Z3013 u90 90) u114 114),(R Z4025 u112 112)⟩,⟨Z619,(R u98 Z1836 98),Z3464,Z4156⟩,⟨Z962,(R (R Z2191 u47 47) u59 59),Z3719,Z962⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1366 u31 31) u59 59),(R u120 (R u84 Z2691 84) 120),Z3937⟩,⟨(R u1 Z417 1),Z1617,(R u63 (R u61 Z3125 61) 63),Z4049⟩,⟨Z680,(R u98 Z1942 98),Z3539,Z680⟩,⟨(R u117 Z1064 117),Z2249,Z3773,(R u117 Z1064 117)⟩⟩,⟨⟨(R u1 Z212 1),Z1413,(R u120 Z2793 120),Z3959⟩,⟨Z512,(R u98 (R u65 Z1689 65) 98),(R (R Z3226 u125 125) u128 128),Z4073⟩,⟨Z735,(R u39 Z2016 39),Z3585,Z735⟩,⟨(R (R Z1154 u31 31) u55 55),Z2342,Z3847,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R u61 Z1465 61),Z2958,Z3981⟩,⟨(R (R Z560 u79 79) u107 107),(R u39 Z1764 39),Z3355,Z4102⟩,⟨(R u18 (R u1 Z840 1) 18),Z2117,Z3639,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3874,(R u120 (R u84 Z1215 84) 120)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),(R Z2643 u119 119),Z3918⟩,⟨Z383,Z1515,Z3071,Z4032⟩,⟨Z632,(R u98 Z1840 98),Z3489,Z4167⟩,⟨(R u84 (R u82 Z999 82) 84),Z2223,Z3726,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1389 u95 95) u123 123),(R u117 Z2733 117),Z3941⟩,⟨(R u1 Z424 1),(R (R (R Z1631 u16 16) u31 31) u64 64),Z3177,(R Z4054 u107 107)⟩,⟨Z700,(R u98 Z1949 98),Z3553,Z700⟩,⟨(R u18 Z1077 18),(R (R Z2271 u107 107) u112 112),Z3787,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1427,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z3964 u79 79)⟩,⟨Z519,(R u34 Z1723 34),Z3321,(R Z4081 u107 107)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u120 Z2053 120),Z3613,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2354 u45 45),Z3858,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z310 39),Z1478,(R (R Z2964 u123 123) u125 125),Z3990⟩,⟨(R Z590 u16 16),(R (R Z1794 u103 103) u107 107),Z3403,(R Z4121 u107 107)⟩,⟨Z935,(R u34 Z2135 34),Z3661,Z935⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u117 Z2525 117),Z3896,(R u120 (R u84 Z1226 84) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1305 18),(R (R Z2670 u20 20) u56 56),Z3923⟩,⟨Z400,Z1530,(R Z3095 u59 59),Z4036⟩,⟨Z652,(R u117 (R u109 Z1886 109) 117),Z3496,Z652⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2230,Z3758,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1394,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3946⟩,⟨(R u65 Z443 65),(R (R Z1655 u95 95) u128 128),Z3196,Z4062⟩,⟨Z713,(R u39 Z1965 39),Z3572,Z713⟩,⟨(R u18 Z1089 18),(R u109 Z2307 109),Z3793,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1437 84),Z2912,(R Z3968 u79 79)⟩,⟨Z528,(R u98 Z1732 98),Z3327,Z4089⟩,⟨Z817,Z2067,Z3617,Z817⟩,⟨(R (R Z1181 u95 95) u119 119),(R u109 Z2364 109),Z3863,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z317,(R (R Z1495 u95 95) u125 125),Z2977,Z4013⟩,⟨Z606,(R u34 Z1802 34),Z3441,(R Z4135 u112 112)⟩,⟨(R u84 Z948 84),(R u98 Z2154 98),Z3684,(R u84 Z948 84)⟩,⟨Z1236,(R u34 (R u18 Z2560 18) 34),Z3901,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,(R (R Z2616 u55 55) u59 59),(R Z3907 u107 107)⟩,⟨Z332,Z1501,Z2994,Z4020⟩,⟨Z616,(R u98 Z1827 98),Z3460,Z4149⟩,⟨(R u84 Z953 84),(R u98 Z2163 98),Z3704,(R u84 Z953 84)⟩⟩,⟨⟨(R u65 Z116 65),Z1349,Z2681,(R Z3929 u107 107)⟩,⟨Z406,(R (R Z1551 u86 86) u90 90),(R (R Z3119 u123 123) u128 128),Z4044⟩,⟨(R Z665 u79 79),(R u34 Z1918 34),Z3527,(R Z665 u79 79)⟩,⟨Z1037,Z2241,Z3764,Z1037⟩⟩,⟨⟨(R u1 Z206 1),Z1404,(R u120 (R u117 Z2781 117) 120),Z3953⟩,⟨Z486,(R u34 (R u1 Z1666 1) 34),Z3223,(R Z4068 u107 107)⟩,⟨Z721,Z2011,Z3579,Z721⟩,⟨(R Z1150 u31 31),(R (R u109 Z2327 109) u125 125),Z3816,(R Z1150 u31 31)⟩⟩,⟨⟨Z288,(R u61 Z1454 61),Z2946,(R Z3978 u79 79)⟩,⟨Z534,Z1746,Z3339,Z4099⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2096 109),Z3633,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1196,Z2446,Z3871,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1285 u81 81) u90 90),Z2636,Z3915⟩,⟨(R Z375 u16 16),Z1512,(R (R Z3015 u90 90) u114 114),Z4026⟩,⟨Z620,(R u98 Z1837 98),Z3465,Z4157⟩,⟨Z963,(R (R Z2193 u47 47) u59 59),Z3721,Z963⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1367 u31 31) u59 59),(R u120 (R u84 Z2692 84) 120),Z3938⟩,⟨(R u1 Z420 1),(R (R Z1628 u31 31) u64 64),(R u63 (R u61 Z3128 61) 63),Z4050⟩,⟨Z681,(R u98 Z1943 98),Z3540,Z681⟩,⟨(R u117 Z1065 117),Z2265,Z3774,(R u117 Z1065 117)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1418 u20 20),(R u120 Z2897 120),Z3960⟩,⟨Z513,(R u98 (R u65 Z1692 65) 98),(R (R Z3227 u125 125) u128 128),Z4076⟩,⟨(R (R Z746 u16 16) u47 47),(R u39 Z2018 39),Z3591,(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2343,Z3848,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z307 39),(R u61 Z1466 61),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨(R (R Z564 u79 79) u107 107),(R u39 Z1765 39),Z3359,(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u34 Z2119 34),Z3641,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u120 Z1217 120),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3875,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1297 18),(R (R Z2645 u119 119) u123 123),(R Z3919 u79 79)⟩,⟨Z388,Z1516,(R (R Z3092 u59 59) u64 64),Z4033⟩,⟨(R Z643 u45 45),Z1850,Z3491,(R Z643 u45 45)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2224,Z3745,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1390 u95 95) u123 123),(R u117 Z2736 117),Z3943⟩,⟨(R u1 Z426 1),Z1644,(R u61 Z3183 61),(R Z4056 u112 112)⟩,⟨Z701,(R u98 Z1950 98),Z3559,Z701⟩,⟨(R u18 Z1081 18),(R u111 (R u109 Z2303 109) 111),Z3789,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u84 Z1428 84),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3965 u79 79)⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),Z3323,(R Z4082 u107 107)⟩,⟨(R (R Z750 u31 31) u47 47),(R u120 Z2056 120),Z3614,(R (R Z750 u31 31) u47 47)⟩,⟨(R Z1178 u119 119),(R u109 Z2361 109),Z3860,(R Z1178 u119 119)⟩⟩,⟨⟨Z314,Z1479,Z2965,(R Z3995 u107 107)⟩,⟨Z595,Z1799,Z3428,(R Z4122 u107 107)⟩,⟨(R Z938 u20 20),(R u34 Z2137 34),Z3670,(R Z938 u20 20)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z2538 u81 81) u114 114),(R Z3897 u79 79),(R u120 (R u84 Z1227 84) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1306 18),(R (R Z2673 u20 20) u56 56),Z3924⟩,⟨Z401,Z1536,(R (R Z3096 u59 59) u64 64),Z4037⟩,⟨(R u109 Z653 109),(R u117 (R u109 Z1898 109) 117),Z3498,(R u109 Z653 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2233,Z3759,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z194,Z1395,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3947⟩,⟨(R u65 Z446 65),(R (R Z1656 u95 95) u128 128),(R Z3203 u64 64),Z4063⟩,⟨Z716,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3574,Z716⟩,⟨(R u18 Z1093 18),(R u109 Z2309 109),Z3794,(R u18 Z1093 18)⟩⟩,⟨⟨Z244,(R u84 Z1438 84),(R u61 Z2918 61),(R (R Z3970 u79 79) u107 107)⟩,⟨Z529,(R u98 Z1735 98),Z3328,Z4091⟩,⟨Z820,Z2068,Z3618,Z820⟩,⟨Z1182,(R u109 Z2365 109),Z3864,Z1182⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1496 u95 95) u125 125),Z2978,Z4015⟩,⟨Z612,(R u34 Z1812 34),Z3445,(R Z4138 u112 112)⟩,⟨(R u84 Z949 84),(R u98 Z2157 98),Z3686,(R u84 Z949 84)⟩,⟨Z1247,(R u34 (R u18 Z2561 18) 34),Z3902,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,(R (R Z2619 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨(R (R Z348 u79 79) u103 103),Z1503,Z2997,Z4021⟩,⟨Z617,(R u98 Z1828 98),Z3462,Z4151⟩,⟨Z960,Z2174,Z3706,Z960⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1363 u31 31) u59 59),(R u84 Z2682 84),(R Z3931 u112 112)⟩,⟨(R u1 Z411 1),(R (R Z1552 u86 86) u90 90),(R (R Z3120 u123 123) u128 128),Z4047⟩,⟨Z671,(R u34 Z1923 34),Z3536,Z671⟩,⟨(R Z1048 u53 53),Z2242,Z3765,(R Z1048 u53 53)⟩⟩,⟨⟨(R u1 Z207 1),Z1406,(R u120 (R u117 Z2782 117) 120),Z3955⟩,⟨Z498,(R u34 (R u1 Z1668 1) 34),(R (R Z3224 u125 125) u128 128),(R Z4070 u112 112)⟩,⟨Z722,(R u39 Z2013 39),Z3581,Z722⟩,⟨(R (R Z1151 u31 31) u55 55),Z2329,Z3823,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u61 Z1456 61),Z2947,(R Z3979 u79 79)⟩,⟨Z541,(R u39 Z1751 39),Z3341,Z4100⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2109 109),Z3635,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u84 Z1213 84),(R (R Z2456 u47 47) u64 64),Z3872,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1286 u81 81) u90 90),(R (R Z2641 u119 119) u123 123),Z3916⟩,⟨(R Z377 u16 16),Z1513,(R (R Z3016 u90 90) u114 114),Z4028⟩,⟨Z621,(R u98 Z1838 98),Z3467,Z4165⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2195 u47 47) u59 59),Z3722,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z127 65),Z1370,(R u84 Z2693 84),Z3939⟩,⟨(R u1 Z421 1),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u61 Z3137 61) 63),Z4051⟩,⟨Z691,(R u98 Z1944 98),Z3542,Z691⟩,⟨(R u117 Z1069 117),Z2269,Z3784,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z221 65),(R u84 Z1425 84),(R u120 Z2898 120),(R Z3961 u79 79)⟩,⟨Z517,(R u98 (R u65 Z1694 65) 98),Z3317,Z4077⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u39 Z2020 39),Z3596,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1167,Z2344,Z3849,Z1167⟩⟩,⟨⟨Z308,(R u61 Z1467 61),(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨Z565,Z1770,Z3395,(R Z4116 u107 107)⟩,⟨Z917,(R u34 Z2122 34),Z3642,Z917⟩,⟨(R u120 Z1218 120),Z2488,Z3881,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1299 18),(R (R Z2646 u119 119) u123 123),Z3920⟩,⟨Z394,Z1525,(R (R Z3093 u59 59) u64 64),Z4034⟩,⟨Z650,Z1852,Z3493,Z650⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2228,Z3747,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R (R Z1392 u95 95) u123 123),(R u117 Z2745 117),Z3944⟩,⟨Z429,Z1646,(R u61 Z3184 61),Z4057⟩,⟨Z702,Z1955,Z3560,Z702⟩,⟨(R u18 Z1087 18),(R u111 (R u109 Z2304 109) 111),Z3791,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u84 Z1429 84),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z3966 u79 79)⟩,⟨Z524,(R u98 Z1730 98),Z3324,(R Z4085 u112 112)⟩,⟨Z814,(R (R Z2059 u103 103) u112 112),Z3615,Z814⟩,⟨(R (R Z1179 u95 95) u119 119),(R u109 Z2362 109),Z3861,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z315 39),Z1481,Z2966,(R Z3999 u112 112)⟩,⟨Z596,(R u34 Z1800 34),Z3437,(R Z4123 u107 107)⟩,⟨(R Z940 u20 20),(R u98 Z2145 98),Z3680,(R Z940 u20 20)⟩,⟨(R u120 Z1228 120),(R u34 (R u18 Z2551 18) 34),Z3898,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1308 18),(R u120 Z2678 120),Z3925⟩,⟨Z402,Z1542,Z3111,(R Z4039 u107 107)⟩,⟨(R u109 Z654 109),(R u34 Z1910 34),Z3505,(R u109 Z654 109)⟩,⟨(R u84 Z1021 84),Z2235,Z3760,(R u84 Z1021 84)⟩⟩,⟨⟨(R u1 Z195 1),Z1398,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3948⟩,⟨(R u65 Z447 65),(R (R Z1657 u95 95) u128 128),Z3220,Z4064⟩,⟨Z718,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3575,Z718⟩,⟨Z1100,(R u111 (R u109 Z2313 109) 111),Z3799,Z1100⟩⟩,⟨⟨Z247,Z1439,(R u61 Z2919 61),(R (R Z3972 u79 79) u112 112)⟩,⟨Z530,(R u98 Z1736 98),Z3333,Z4092⟩,⟨(R (R Z825 u79 79) u112 112),Z2080,Z3619,(R (R Z825 u79 79) u112 112)⟩,⟨Z1184,Z2374,Z3866,Z1184⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1497 u95 95) u125 125),Z2989,Z4017⟩,⟨Z613,(R u34 Z1813 34),Z3449,(R Z4139 u112 112)⟩,⟨(R u84 Z950 84),(R u98 Z2158 98),Z3688,(R u84 Z950 84)⟩,⟨Z1248,Z2594,Z3903,Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
