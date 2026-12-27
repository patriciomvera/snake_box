import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2570664 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126453501706256) (lf 141838208024582) (lf 141838208024582)) (lf 3288702989) (lf 5436416017) (lf 132507192074449)) (node (node (lf 1140973575) (lf 1785946) (lf 1140973575) (lf 1140973575)) (lf 63225610002451) (lf 122609976631447) (lf 136904768684216)) (node (lf 1253401) (lf 101717107974297) (lf 121510733389981) (lf 3162411)) (node (lf 30239724199943) (lf 1630279) (lf 1080992019110232232) (lf 3244381))) (node (node (node (lf 11208351879) (lf 133051108442136) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417126) (lf 63227757748243) (lf 1666395641519685682)) (node (node (lf 97316510998665) (lf 131956025983066) (lf 97316510998665) (lf 97316510998665)) (lf 1482805) (lf 8120901705) (lf 8658067577)) (node (lf 3959644179) (lf 9150449853405433594024) (lf 63229100089443) (lf 3522871)) (node (lf 819750800968704134) (lf 5973352521) (lf 131407411962027) (lf 3539303))) (node (node (node (lf 900812294115631238) (lf 1425454) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446959) (lf 1089990970819895442) (lf 68727597867093)) (node (node (lf 14161207443) (lf 136355683172466) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 1558296054712647754) (lf 3350935)) (node (lf 981886983818403986) (lf 12953542837) (lf 131407277777123) (lf 3506497)) (node (lf 15637815465) (lf 1486246156249423882) (lf 62129722466349) (lf 3391859))) (node (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (lf 132504104607917) (lf 9003002018649834406036) (lf 2039929)) (node (lf 3691175955) (lf 35737953558581) (lf 999919527894007962) (lf 3391773)) (node (lf 12953297049) (lf 864793395117523100) (lf 66528037642343) (lf 3342667)) (node (lf 96218878664843) (lf 7315628109) (lf 16175194343) (lf 3359103)))) (node (node (node (node (lf 9799024774) (lf 136349106503696) (lf 9799024774) (lf 9799024774)) (lf 1417387) (lf 132505178546321) (lf 1085498367919587504)) (node (node (lf 9961448974183116652550) (lf 1982578) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 102816619602099) (lf 999917878962176150) (lf 14020102025498824900700)) (node (lf 119307280507017) (lf 136902151184567) (lf 995415378645057692) (lf 3359023)) (node (lf 10847144907794660253702) (lf 1468220762355195910) (lf 59930565173323) (lf 3408225))) (node (node (node (lf 13356032135) (lf 102265050841116) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 12470512453668838203410) (lf 134706483585203)) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 136903762043093) (lf 8658034801)) (node (lf 6107389979) (lf 1531963) (lf 133606435250403) (lf 3309881)) (node (lf 1384489) (lf 14564270279) (lf 1071986469458690218) (lf 3342697))) (node (node (node (lf 2885787659) (lf 1490998) (lf 2885787659) (lf 2885787659)) (lf 35737416572945) (lf 6241853525) (lf 13724936103172250435636)) (node (lf 7748434236364146507923) (lf 1396146674501730326) (lf 122610379350227) (lf 3547567)) (node (lf 1279072873654468620) (lf 12550840477) (lf 131407277777063) (lf 3195205)) (node (lf 8560118009301034123400) (lf 129207314768011) (lf 132507057873101) (lf 3309941))) (node (node (node (lf 7453250302387237781643) (lf 136351925076026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030800529) (lf 48934106488855) (lf 13872528070710125199448)) (node (lf 5838921751) (lf 66524816023607) (lf 8389369947) (lf 3408159)) (node (lf 12886179992) (lf 1581121) (lf 66527500754985) (lf 3227987)) (node (lf 129204227498123) (lf 15906480331) (lf 16040911023) (lf 3473791)))) (node (node (node (node (lf 4764852231) (lf 102264782405656) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 131955422724240) (lf 1085497268139327664)) (node (node (lf 95667176464522) (lf 126458199326806) (lf 95667176464522) (lf 95667176464522)) (lf 133602810945683) (lf 1777753) (lf 139104664527069)) (node (lf 14564139161) (lf 106115288703129) (lf 14967070935) (lf 3522863)) (node (lf 127005338443943) (lf 127008023044231) (lf 1630362445917470794) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 119857237147676) (lf 84122371432583) (lf 84122371432583)) (lf 1071953480082833550) (lf 120410819158163) (lf 134156727763122)) (node (node (lf 5570224147) (lf 138553901154406) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 136903762043033) (lf 8657969217)) (node (lf 120407060603027) (lf 172627285393434) (lf 1892455) (lf 3473723)) (node (lf 7046832169) (lf 15638077641) (lf 1941613) (lf 3244397))) (node (node (node (lf 2885902347) (lf 128655075131446) (lf 2885902347) (lf 2885902347)) (lf 97318524526737) (lf 14564368595) (lf 139104664576213)) (node (lf 117108525703317) (lf 101717107859607) (lf 122610245066955) (lf 3162383)) (node (lf 1286285) (lf 16980074653) (lf 131407143297191) (lf 3342661)) (node (lf 58827831877675) (lf 128657491845258) (lf 130307900154029) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 119859653066816) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827363070096) (lf 1540279456911376406) (lf 136905641238745)) (node (lf 100615582834823) (lf 66524816023605) (lf 6241820701) (lf 3522847)) (node (lf 1417385) (lf 1441222253865271344) (lf 132506789404841) (lf 3359063)) (node (lf 129205167022219) (lf 14027432077) (lf 62129722695729) (lf 85771570872336)))) (node (node (node (node (lf 10134560903) (lf 119856968712216) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 63228026200147) (lf 64329148424243)) (node (node (lf 44533509398543) (lf 136353804124246) (lf 44533509398543) (lf 44533509398543)) (lf 133603213598867) (lf 5973401625) (lf 139104597410012)) (node (lf 1946378251) (lf 136902151184553) (lf 193522637176920) (lf 3326259)) (node (lf 100617059360903) (lf 1646665) (lf 131407546245323) (lf 3342691))) (node (node (node (lf 92919001391241) (lf 133051376877596) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688749) (lf 133605361344659) (lf 66528306159701)) (node (node (lf 12013707411) (lf 138554169589866) (lf 12013707411) (lf 12013707411)) (lf 2007221) (lf 977398781112287384) (lf 3227907)) (node (lf 120409073868947) (lf 12550824091) (lf 1612345848116297798) (lf 3375425)) (node (lf 11342766217) (lf 8560262142083443769480) (lf 68726792478797) (lf 3457393))) (node (node (node (lf 11476770955) (lf 105565599039546) (lf 11476770955) (lf 11476770955)) (lf 132503030849705) (lf 16443449557) (lf 136905641074869)) (node (lf 1677910023) (lf 101167352135830) (lf 999920078253867210) (lf 3162391)) (node (lf 19193348118) (lf 16980123821) (lf 1044962122311188646) (lf 3424585)) (node (lf 10994520702001000833034) (lf 7315497035) (lf 1080994218401956012) (lf 3375485))) (node (node (node (lf 774704907479523466) (lf 133053792796736) (lf 774704907479523466) (lf 774704907479523466)) (lf 63225878454323) (lf 122610110881991) (lf 136905574121688)) (node (lf 118209782145159) (lf 94298575369917379513745432) (lf 105181121517887267174711324) (lf 3260709)) (node (lf 1368103) (lf 1679561) (lf 136905372803241) (lf 3211609)) (node (lf 1053944578930204810) (lf 1712209) (lf 13577380161132188991536) (lf 105562780467216))))) (node (node (node (node (node (lf 1138823) (lf 128652524994576) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 7583965201) (lf 132507057660081)) (node (node (lf 3154255887) (lf 1884262) (lf 3154255887) (lf 3154255887)) (lf 11289668611578937106450) (lf 118211661586583) (lf 1121530463204868280)) (node (lf 10268893321) (lf 136901614297269) (lf 139103053766813) (lf 3244331)) (node (lf 56628540203047) (lf 56630687899719) (lf 1117020816129196200) (lf 3342685))) (node (node (node (lf 13355835527) (lf 136349643374616) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417102) (lf 63228026183699) (lf 1666395090623021106)) (node (node (lf 114910844559501) (lf 133055537627226) (lf 114910844559501) (lf 114910844559501)) (lf 3825639475) (lf 5973286937) (lf 8658067569)) (node (lf 6107127827) (lf 9150449853405433594008) (lf 194620672491619) (lf 3178809)) (node (lf 1035927981531660455) (lf 7047094345) (lf 131407411765419) (lf 3178857))) (node (node (node (lf 900812294652502150) (lf 131953073193006) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688721) (lf 5973385299) (lf 68727597867061)) (node (node (lf 12013756563) (lf 138554706460786) (lf 12013756563) (lf 12013756563)) (lf 31339772698647) (lf 1558296054712647706) (lf 3449251)) (node (lf 981886983818403978) (lf 12953542829) (lf 128108608643271) (lf 3522881)) (node (lf 12416524425) (lf 129207314784459) (lf 13429734148749316948012) (lf 3424627))) (node (node (node (lf 11476885643) (lf 128655343566906) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 1761367) (lf 66528306077785)) (node (lf 5838659603) (lf 66524279136309) (lf 1810525) (lf 3490077)) (node (lf 12953297041) (lf 1135012671697354924) (lf 62129454243913) (lf 3211601)) (node (lf 129204361732267) (lf 7315496973) (lf 16175194287) (lf 3383707)))) (node (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 11611234445) (lf 131955422757064) (lf 8892402629997261095088)) (node (node (lf 96216999387275) (lf 2031736) (lf 96216999387275) (lf 96216999387275)) (lf 100617462112403) (lf 972895731106496662) (lf 1711438235534524524)) (node (lf 12416393365) (lf 101717107875993) (lf 1135028616763703452) (lf 3408175)) (node (lf 10847144912192706764806) (lf 1468229558448218118) (lf 59930565173291) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792729753094504590) (lf 120410953392339) (lf 133605898215603)) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (lf 12416622771) (lf 119311441764505) (lf 1056889)) (node (lf 50031738707987) (lf 32439015923739) (lf 15705358563) (lf 3359035)) (node (lf 3825541159) (lf 15638012103) (lf 1071986469458493610) (lf 3391851))) (node (node (node (lf 1812062219) (lf 117659958689846) (lf 1812062219) (lf 1812062219)) (lf 62126769446953) (lf 5973385237) (lf 139104933028083)) (node (lf 10182981059645284720658) (lf 1396146124410372118) (lf 121510733439179) (lf 3383707)) (node (lf 1286299) (lf 16980074677) (lf 128108608413863) (lf 3227973)) (node (lf 1400875) (lf 128657491853515) (lf 132507057873069) (lf 3342709))) (node (node (node (lf 9887797121270329483274) (lf 138550948364346) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132504104607889) (lf 47834326425623) (lf 13872528070710125199416)) (node (lf 84023517546404981246148614) (lf 66524279136297) (lf 6241869853) (lf 3440927)) (node (lf 12886179984) (lf 1441222253865271344) (lf 13282196226605859799080) (lf 3277139)) (node (lf 102816082649227) (lf 13758980237) (lf 1080995317913796782) (lf 3506559)))) (node (node (node (node (lf 4764917767) (lf 105563317338136) (lf 4764917767) (lf 4764917767)) (lf 1417357) (lf 1728595) (lf 1990771)) (node (node (lf 95667176464518) (lf 128657222615126) (lf 95667176464518) (lf 95667176464518)) (lf 102816619585683) (lf 5973401685) (lf 16980549869)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 14967062742) (lf 3162419)) (node (lf 100616656707719) (lf 117661167575174) (lf 1630362445917470762) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 1071952929991475342) (lf 133605361377491) (lf 133605831098546)) (node (node (lf 3422773267) (lf 131957099724906) (lf 3422773267) (lf 3422773267)) (lf 1515701) (lf 136903762026649) (lf 1056833)) (node (lf 102814874558603) (lf 172627285327898) (lf 57731273482311) (lf 3506491)) (node (lf 7046897705) (lf 15638143177) (lf 68727060930667) (lf 3342701))) (node (node (node (lf 5033385995) (lf 131953610063926) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 14832804051) (lf 139104664576181)) (node (lf 954862087519248530) (lf 100617327796375) (lf 122610245066907) (lf 3244303)) (node (lf 1810589) (lf 12953493661) (lf 1071984270166999238) (lf 3162439)) (node (lf 32438747488267) (lf 1679437) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 1540278906820018198) (lf 136905641238713)) (node (lf 118207768879239) (lf 35737953443865) (lf 8389369933) (lf 3178789)) (node (lf 1482921) (lf 1581233) (lf 136904835915977) (lf 3424599)) (node (lf 837765199746654346) (lf 15906611405) (lf 62129722499121) (lf 95667175669776)))) (node (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 63227623530515) (lf 63228563054643)) (node (node (lf 10035389090457605750792) (lf 138552827412566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 837769598330101906) (lf 66526426882073) (lf 3129472)) (node (lf 3959660571) (lf 136902151184537) (lf 193522637176912) (lf 3359031)) (node (lf 127005875364007) (lf 5436416071) (lf 130307900334283) (lf 3424615))) (node (node (node (lf 110512261177481) (lf 136349911810076) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622121) (lf 1089990970954121427) (lf 66528306159669)) (node (node (lf 14161191059) (lf 133057014022256) (lf 14161191059) (lf 14161191059)) (lf 16443154581) (lf 1117012018828214424) (lf 3260675)) (node (lf 120409073868939) (lf 12550758555) (lf 1612345848116297766) (lf 3408193)) (node (lf 15637749927) (lf 1663051) (lf 68726792478765) (lf 3482023))) (node (node (node (lf 13624254603) (lf 1523770) (lf 13624254603) (lf 13624254603)) (lf 132504104607919) (lf 16443482325) (lf 1117027414004367540)) (node (lf 3691192343) (lf 101167352037526) (lf 999920078253867162) (lf 3244315)) (node (lf 19193348110) (lf 16980123805) (lf 1071984270166769830) (lf 3195211)) (node (lf 10994736874783114616842) (lf 6241787981) (lf 1135037413930401964) (lf 3391869))) (node (node (node (lf 918828892453707914) (lf 136352327729216) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225475784723) (lf 122610110881943) (lf 136905574121656)) (node (lf 819738705199775878) (lf 94300641405253634983526424) (lf 139103053766869) (lf 3309861)) (node (lf 30239724216359) (lf 1745097) (lf 132506789159081) (lf 3359067)) (node (lf 1417261) (lf 7583965261) (lf 13577380161132188794928) (lf 1179664))))) (node (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 12396716465226405969936) (lf 132506789224625)) (node (node (lf 3154239499) (lf 1917034) (lf 3154239499) (lf 3154239499)) (lf 11289920813158069854226) (lf 122609976533143) (lf 2072701)) (node (lf 12416393367) (lf 106115288719529) (lf 139103053717661) (lf 3309867)) (node (lf 56628003266567) (lf 56629748359175) (lf 1117024664621220008) (lf 3318163))) (node (node (node (lf 11208417415) (lf 138548666662936) (lf 11208417415) (lf 11208417415)) (lf 1360113478899384334) (lf 12470404365078758055954) (lf 134706483716307)) (node (node (lf 11879456905) (lf 136354072559706) (lf 11879456905) (lf 11879456905)) (lf 7852171315) (lf 8120901657) (lf 1056893)) (node (lf 3959644171) (lf 9150449853405433495704) (lf 194621209362531) (lf 3211577)) (node (lf 1035923583082487942) (lf 99135754527527676485877768) (lf 129207851638955) (lf 3211625))) (node (node (node (lf 1138699) (lf 102266795671606) (lf 1138699) (lf 1138699)) (lf 35737416605713) (lf 6241820755) (lf 13724918087124272185396)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 1558296054712582170) (lf 3482023)) (node (lf 1286173) (lf 12953542813) (lf 128108608643239) (lf 3547567)) (node (lf 15637881001) (lf 120410282221707) (lf 13429788193594314162220) (lf 3178869))) (node (node (node (lf 13624369291) (lf 131953878499386) (lf 13624369291) (lf 13624369291)) (lf 106114751733905) (lf 48934106587207) (lf 66528305946681)) (node (lf 3691175943) (lf 35737953558569) (lf 6241869909) (lf 3522845)) (node (lf 12953264273) (lf 1135009372759752860) (lf 62129454243881) (lf 3260753)) (node (lf 102815948431499) (lf 14027432139) (lf 16040943847) (lf 3408255)))) (node (node (node (node (lf 1543626759) (lf 85772107743256) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 114912656949392) (lf 1085498367919390896)) (node (node (lf 96216999387271) (lf 2064508) (lf 96216999387271) (lf 96216999387271)) (lf 133602945179827) (lf 999917878962077846) (lf 1711438235534524508)) (node (lf 14563877013) (lf 136901614297257) (lf 1135028616763637916) (lf 3457327)) (node (lf 100617059377319) (lf 127008023060679) (lf 59930564976683) (lf 3473761))) (node (node (node (lf 1122313) (lf 1277980) (lf 1122313) (lf 1122313)) (lf 1071953480082866342) (lf 133605092925651) (lf 134156727894226)) (node (node (lf 1812127763) (lf 133056342933606) (lf 1812127763) (lf 1812127763)) (lf 1482931) (lf 136903762043081) (lf 8658034753)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 16242229475) (lf 3391803)) (node (lf 7046766631) (lf 13490512009) (lf 1062978719843958954) (lf 3457387))) (node (node (node (lf 2885804043) (lf 119858981978166) (lf 2885804043) (lf 2885804043)) (lf 62126769446929) (lf 7852499029) (lf 136905641320661)) (node (lf 117108525670547) (lf 101717107957927) (lf 121510733439131) (lf 3178761)) (node (lf 14832345243) (lf 12550774941) (lf 131407143526599) (lf 3260741)) (node (lf 32438747504683) (lf 119860459298954) (lf 139104127639757) (lf 3252619))) (node (node (node (lf 86321394720907) (lf 1572928) (lf 86321394720907) (lf 86321394720907)) (lf 7084346957107568115856) (lf 1540279456911474758) (lf 13872528070710125068344)) (node (lf 100615582834835) (lf 66524279136281) (lf 68725718605853) (lf 3473695)) (node (lf 12886147216) (lf 175930450911288) (lf 136905372803303) (lf 3293523)) (node (lf 129205167055019) (lf 14832771277) (lf 1974385) (lf 3539327)))) (node (node (node (node (lf 4765048839) (lf 1245208) (lf 4765048839) (lf 4765048839)) (lf 1941677) (lf 50033618231379) (lf 64329148555347)) (node (node (lf 95667109314694) (lf 131955757547606) (lf 95667109314694) (lf 95667109314694)) (lf 133603213631667) (lf 5973401673) (lf 16980549853)) (node (lf 1269787) (lf 136901614280857) (lf 6241853521) (lf 3277107)) (node (lf 127005875314855) (lf 126457260597382) (lf 1630362445917274154) (lf 3162467))) (node (node (node (lf 92919001325703) (lf 128653330300956) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 120410953375891) (lf 2007157)) (node (node (lf 5570256915) (lf 133056611369066) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 136903761928345) (lf 3162371)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 57731273482279) (lf 3522875)) (node (lf 11879653543) (lf 14564270217) (lf 62129722712141) (lf 3285391))) (node (node (node (lf 9597722763) (lf 136351656640566) (lf 9597722763) (lf 9597722763)) (lf 106114751783081) (lf 16443416787) (lf 139104933028053)) (node (lf 1237015) (lf 828762948696850582) (lf 122610245001371) (lf 3522833)) (node (lf 1812127759) (lf 16980123829) (lf 1071984270166999206) (lf 3211591)) (node (lf 58827831894059) (lf 5436448843) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 112711552868493) (lf 128655746220096) (lf 112711552868493) (lf 112711552868493)) (lf 32439284441139) (lf 122610110882003) (lf 136905641107641)) (node (lf 118209782161559) (lf 66524816023593) (lf 6241755165) (lf 3195173)) (node (lf 1482925) (lf 696397) (lf 136904835915945) (lf 3490135)) (node (lf 1053944579064430763) (lf 15906480269) (lf 62129454063665) (lf 100065222246416)))) (node (node (node (node (lf 13355786375) (lf 128653061865496) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 63228026216531) (lf 1666395641519816786)) (node (node (lf 9731956873) (lf 126458467762266) (lf 9731956873) (lf 9731956873)) (lf 1089971177462849682) (lf 8120901717) (lf 1958111)) (node (lf 6107144219) (lf 136901614182553) (lf 193522637144144) (lf 3424567)) (node (lf 127005338427527) (lf 5973286983) (lf 130307900334251) (lf 3457383))) (node (node (node (lf 110512261243017) (lf 138548935098396) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688745) (lf 981902380739747986) (lf 68727329415253)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 1794139) (lf 3293443)) (node (lf 837755303000948874) (lf 102816351084699) (lf 1612345848116068390) (lf 3440961)) (node (lf 12416589993) (lf 58829979607051) (lf 68727060930637) (lf 3506545))) (node (node (node (lf 10403045515) (lf 117660227125306) (lf 10403045515) (lf 10403045515)) (lf 132503030849681) (lf 14832803989) (lf 1135041812513849524)) (node (lf 5838675991) (lf 100617260679318) (lf 999920078253801626) (lf 3277083)) (node (lf 19193315342) (lf 16980025501) (lf 1071983720075411622) (lf 3244363)) (node (lf 10994736881380184383498) (lf 7315529805) (lf 1135039063399170220) (lf 3416479))) (node (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (lf 32439284424723) (lf 119311441649815) (lf 136905573990584)) (node (lf 963853893275631750) (lf 94300641436780481642561560) (lf 121510733455517) (lf 3326245)) (node (lf 56628003282983) (lf 1745101) (lf 136904835670185) (lf 3391835)) (node (lf 3288703019) (lf 5436448785) (lf 13577380161131920359472) (lf 117657408552976))))) (node (node (node (node (node (lf 1204363) (lf 133050571571216) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 132505178579089) (lf 1085498367919587536)) (node (node (lf 3154239495) (lf 1966192) (lf 3154239495) (lf 3154239495)) (lf 11289920815357093109778) (lf 999917878962176198) (lf 68727329366109)) (node (lf 14563877015) (lf 106115288719513) (lf 139103053652125) (lf 3326251)) (node (lf 56628540137479) (lf 56630687883271) (lf 1925227) (lf 3375457))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 1360112928808026126) (lf 12470512451469814947858) (lf 134706483716275)) (node (node (lf 7674638247921714299016) (lf 138553095848026) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825639445) (lf 103972048106303450790821912) (lf 8658067521)) (node (lf 6107127819) (lf 9150449853405299277976) (lf 194621209395299) (lf 3277113)) (node (lf 1035927981128999046) (lf 14027399367) (lf 1071986469458690250) (lf 3309929))) (node (node (node (lf 1006739467) (lf 105565330604086) (lf 1006739467) (lf 1006739467)) (lf 62126769446957) (lf 7852433491) (lf 13724936101522781667380)) (node (lf 14161436819) (lf 1396146674501828630) (lf 1558295504352788506) (lf 3514795)) (node (lf 1279072873654468628) (lf 16980123835) (lf 131407277777095) (lf 3178821)) (node (lf 15637749897) (lf 129206375243915) (lf 139104396091627) (lf 3277173))) (node (node (node (lf 13624500363) (lf 133053390143546) (lf 13624500363) (lf 13624500363)) (lf 132504104607913) (lf 48934106587159) (lf 66527500640313)) (node (lf 5838659591) (lf 35737953558553) (lf 6241869901) (lf 3359007)) (node (lf 10470228112) (lf 1135012671294636188) (lf 66527500755017) (lf 3162451)) (node (lf 129205167038635) (lf 14832738507) (lf 16040943791) (lf 3441023)))) (node (node (node (node (lf 2617368583) (lf 100065759117336) (lf 2617368583) (lf 2617368583)) (lf 1450157) (lf 131955422757008) (lf 1085498367650955440)) (node (node (lf 79174434898054) (lf 119861129461846) (lf 79174434898054) (lf 79174434898054)) (lf 133603213615283) (lf 999917328870719638) (lf 1711438235534458972)) (node (lf 12416393353) (lf 136901614297241) (lf 1135028616360984732) (lf 3506479)) (node (lf 96218610196615) (lf 118210990497927) (lf 58830516477995) (lf 3490145))) (node (node (node (lf 9740061028098951421958) (lf 117658213859356) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1071953480082866318) (lf 133605361361107) (lf 134156727894194)) (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 119311441666201) (lf 1056881)) (node (lf 102814874558611) (lf 172627285393450) (lf 16242262243) (lf 3440955)) (node (lf 3825606697) (lf 14564335817) (lf 1071985919098699946) (lf 3178861))) (node (node (node (lf 5033287691) (lf 126456051843126) (lf 5033287691) (lf 5033287691)) (lf 106114751783085) (lf 7852433429) (lf 136905641320629)) (node (lf 99516339658901) (lf 101717107957911) (lf 121510733373595) (lf 3244301)) (node (lf 1286293) (lf 16980074669) (lf 131407143526567) (lf 3293509)) (node (lf 58827026571307) (lf 128656552321162) (lf 139104127639725) (lf 3375481))) (node (node (node (lf 95117487743115) (lf 117660629778496) (lf 95117487743115) (lf 95117487743115)) (lf 8855301943827497320616) (lf 1540279456911474710) (lf 13872528070709319761976)) (node (lf 118207768879251) (lf 35737953542169) (lf 8389369941) (lf 3490079)) (node (lf 160532187676712) (lf 175930450911280) (lf 132506789404873) (lf 3342675)) (node (lf 129204361715851) (lf 15906513101) (lf 62129722695761) (lf 83572547584016)))) (node (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 63227757764691) (lf 64329148555315)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 133602945163411) (lf 8120901719) (lf 16980484317)) (node (lf 1946378259) (lf 106115288604825) (lf 1585337443753328720) (lf 3309875)) (node (lf 127004935774343) (lf 126458200121478) (lf 1630361895557480490) (lf 3309923))) (node (node (node (lf 110512261111943) (lf 131951865233436) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622125) (lf 133605092909203) (lf 68727597867123)) (node (node (lf 5570453523) (lf 136355146301546) (lf 5570453523) (lf 5570453523)) (lf 1482901) (lf 1117012018962530504) (lf 3187075)) (node (lf 120409073885339) (lf 12550824107) (lf 56631493189671) (lf 3350935)) (node (lf 12416524455) (lf 15638012041) (lf 62129722712109) (lf 3375473))) (node (node (node (lf 10403029131) (lf 138550679928886) (lf 10403029131) (lf 10403029131)) (lf 97318524493969) (lf 14832836821) (lf 139104933028021)) (node (lf 1677910035) (lf 101167352135846) (lf 120410684874907) (lf 3178773)) (node (lf 157231907782670) (lf 12953428125) (lf 8781695141208057757862) (lf 3342663)) (node (lf 58827026554891) (lf 6241755211) (lf 132507057627309) (lf 3219847))) (node (node (node (lf 112711552966797) (lf 131954281152576) (lf 112711552966797) (lf 112711552966797)) (lf 63225610018867) (lf 119311441748119) (lf 136904835801273)) (node (lf 118209782145171) (lf 66524816023577) (lf 8389369885) (lf 3227941)) (node (lf 12081004712) (lf 178126521466952) (lf 136905372803273) (lf 3539287)) (node (lf 1053937981860438154) (lf 8707854109071898132620) (lf 13577380161132188991568) (lf 102264245534736)))) (node (node (node (node (lf 10134610055) (lf 131951596797976) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 50033618214931) (lf 1666395641519816754)) (node (node (lf 14026940559) (lf 128657491050586) (lf 14026940559) (lf 14026940559)) (lf 1089973376486105234) (lf 5973385241) (lf 1949918)) (node (lf 50031738724379) (lf 7084382990303170461848) (lf 1859683) (lf 3506487)) (node (lf 127005875298439) (lf 7047028807) (lf 131407411962059) (lf 3506535))) (node (node (node (lf 900803498022609030) (lf 105564793733166) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416622097) (lf 1089988771796639890) (lf 68727329415221)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 51133398278171) (lf 3326211)) (node (lf 981870491076804746) (lf 102816283967642) (lf 1612345298024710182) (lf 3473729)) (node (lf 11879653513) (lf 1486237360156401674) (lf 68727060930605) (lf 3539313))) (node (node (node (lf 11476787339) (lf 119859250413626) (lf 11476787339) (lf 11476787339)) (lf 106114751766673) (lf 16443416725) (lf 1135043461982617780)) (node (lf 47832447000599) (lf 1515577) (lf 990912328639266970) (lf 3375389)) (node (lf 10537345169) (lf 16979959965) (lf 1908841) (lf 3260747)) (node (lf 102816082665643) (lf 5436448781) (lf 16175194347) (lf 3539325))) (node (node (node (lf 1140973579) (lf 1753174) (lf 1140973579) (lf 1140973579)) (lf 63225878470707) (lf 122609976631495) (lf 1121530463204868280)) (node (lf 963870385950048390) (lf 106115288719541) (lf 139103053766861) (lf 3309863)) (node (lf 56628540153895) (lf 14228750536) (lf 1117024664621465768) (lf 3490139)) (node (lf 7315234859) (lf 7583965257) (lf 132507192107217) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fa463c433090d 0x1fe241fc243049a 0x1fce41f87f30482 0x14e23fcc3af06fd) (w 0x20c111483f8702 0x1b9e3f186e69193 0x23360ac88cb8e72 0xdba467c4a51035)) (q (w 0x129440f48d19196 0x4a40ac48d3917a 0x235e452886911ab 0xdc446cc6c90e85) (w 0x233e46788ae91b7 0x1bbc1b886c70e81 0x237e3e987d091bb 0xebc25d48e18e7a))) (q (q (w 0x2396294855291c7 0x1c22473c4af06fd 0x1f4c3c547098fc6 0x23a628e87d18fa2) (w 0x158433448eb8cda 0x2274094886091db 0x23c6373878691df 0x23d628e88f382ba)) (q (w 0x1b1c47bc7eb0d35 0x57447dc6ef11f3 0x1b2c3f0869a91fb 0x1472480c7cf11ff) (w 0x1f8c3f0490391e2 0x14743f0c69b0f0e 0x241e3f1872a920b 0x242645584031001)))) (q (q (q (w 0x5bc3a787850df5 0x19b2486c3771217 0x1b143ce490f9202 0xb62488c53f0f3b) (w 0x240c0ac4913836e 0x245648088ec9207 0x161248bc2df05b1 0x10cc26c49198376)) (q (w 0x24761f287f89237 0x1bc248fc3f706fd 0x24860ad86f18d92 0x882491c1ed0465) (w 0x66416d49258306 0x18942d3492781e2 0x24ae38487b69253 0x20da496c24106e1))) (q (q (w 0x1bb2497c8a109d6 0xb62498c70d0f76 0x100c28e493381aa 0x24de079848c926b) (w 0x88a49cc12902b5 0x199c2fe493b83aa 0x1e1c3db83710a3a 0xa6400446678e72)) (q (w 0x1c4e3ea8712927b 0xa160b782850de6 0x197a49fc2e90589 0x6c0214941856a) (w 0xa41c681a49287 0x251e1d38394928b 0x16aa4a4c2530c11 0x172c4a5c22f00c2))))) (q (q (q (q (w 0x12324a6c1e304a6 0x56a4a7c69f0aa2 0x36c0ae49319262 0x254e155829a92a3) (w 0x181a4aac9070e71 0x1c3411249578b8e 0x12c434049598d8a 0x2576325863092b7)) (q (w 0x5724afc5df0d3d 0x21aa4b0c36f1196 0x21624b1c87d068a 0x258e4b1835b06a2) (w 0x25963ed87dd0f11 0x1e3a4b3c5770cf1 0x25ae3a089698f22 0x1b0c38e496d8a36))) (q (q (w 0x1c76478851a8d87 0x25be3ed87dd0e75 0x25c609881350011 0x1e1c3bdc7e30ef5) (w 0x25d6363873292e7 0x1ba44bbc7dd0e59 0x25d64ba877e92f3 0x224bdc97110bd)) (q (w 0x25ec4bec12f0266 0x25fe3bd87d892f7 0x239a3f3c7e70d35 0x66c11648e78956) (w 0x260e4b5836e9303 0x1cfa4c2c6c50e19 0x1c0a0495992b2 0x1f8c38d41418286)))) (q (q (q (w 0x1c6e470866c8287 0xcc24c3c1430e71 0x1b1c38f498984e6 0x1dce3e987729317) (w 0x1baa3b8c7e30ee1 0x1b243df47e38d86 0x1ce23a1c7430bfa 0x26361b787bf91fe)) (q (w 0x1a6c38687bb0fd1 0x1c424c8c225131f 0x78411747118d92 0x26560cd82dc9327) (w 0x21524cbc4ff06fd 0x1e1a4ccc84b092e 0x1f743ed499b8ee2 0x1b1e36386ee933b))) (q (q (w 0x5da4cfc4b10cf9 0x1cac19849a18376 0x1bd2365c7390d96 0x1bd60b787250fae) (w 0x5da392c30f05b1 0x1d1c1bb472b849e 0x5bc36086fc9347 0xddc153890a8d83)) (q (w 0x1bf6325867c854f 0x2682395c2550e55 0x242e33e86810c9e 0x224d2c7e10a35) (w 0x10d424449a783d6 0x26ae0f6822c9353 0x18ba4d6c1ed0b55 0x14a42d449af8c96)))))) (q (q (q (q (q (w 0x26ce3ee877c9363 0x19e24dac5e90d3d 0x1aac43d49b78c96 0x15c42ad49b98d66) (w 0x1bb40ae49bb8322 0x8ca386c70d0d8a 0x7ac11949bd8336 0x27062b0853c937f)) (q (w 0xbea46ec8dd02b9 0xabc06946f58dea 0x270e4a3860e855f 0x183430483b10b05) (w 0x218408d8832938b 0x1fae3c887ea938f 0x1aac45e46ef8dde 0xa4c16c49c98d5e))) (q (q (w 0xecc30749cb81da 0x1b143dc49cd875e 0x82410a85aa939f 0x274e1f785dc93a3) (w 0xc8a4eac1d50665 0xdc2191c32502e6 0x1f4c3e14325847e 0x18241f785da8f87)) (q (w 0x5d419049d78c1e 0x6f413649d982e2 0x276e0db81a284db 0x2776346896f06d9) (w 0x277e42681831139 0xdb24f0c73906d9 0x8240fb46cb8d96 0x1f5435a49e3867e)))) (q (q (q (w 0x5bc00086f313cb 0x27a60e781d713cf 0x19b231cc6390cd9 0x1f743e049eb894a) (w 0x27b60ea82268f83 0x27be45b82e910e9 0x1ad635b86b50001 0x188235bc6350d15)) (q (w 0x81c0fc49f18c6e 0x1cb43ee870a93e7 0x27d6229850e8e17 0x27de17382e91045) (w 0xd924fcc9550665 0x1cd24fdc17102e6 0x18dc34646c98d92 0x27ae17689ea8e6b))) (q (q (w 0x1f624fec1830a7d 0x280619889ff920e 0x280e03180650b5d 0x182430683b10819) (w 0x17c03085ae940b 0x28261748370940f 0x1cfa505c5c70b51 0x18d434c46c58d8a)) (q (w 0x283e0e58232941b 0x1b143dc4a1182f2 0x284e2e386988d8b 0x13644cbc4fb132d) (w 0x4e421a84e0942b 0x18742d88a0c942f 0x286609c84da941b 0x8ba3d6c7bb0f59))))) (q (q (q (q (w 0x196a50dc209041e 0xcc250ec6990572 0x1f743d54a1f84fe 0x288622a843e8f57) (w 0x722511c5210b2d 0x1b241974a25876a 0x28a62b78606944f 0xb12495c92b0445)) (q (w 0x8d43074a2b8306 0x1d9e3ea8766945b 0x18dc4464a2f8e8e 0xeb41d581c89463) (w 0x210c11f88049467 0x16cc34748438fe6 0x28de0e5833e946b 0x138251cc2ed10f5))) (q (q (w 0x16cc2fd4a3b8866 0x1e6e3e9879a947b 0x123a51fc9130349 0xdfa520c0250052) (w 0xea42444a4388ae 0x291e1f384da948b 0x181c30681c10b05 0x11641da837e9493)) (q (w 0xdfc22b84da9497 0x293e13982dc949b 0xdfa528c171064d 0xad432e4a5388a6) (w 0x72252ac6790d02 0x148443a4a578abe 0x28342c84a5990e6 0x2976155831e94b7)))) (q (q (q (w 0x19e433e81c50b01 0x29860db81a494bf 0x1a3a531ca3f05b9 0x27943a34a658fb2) (w 0x14aa3a3c3770002 0x279a4f2c5e90bce 0x197a533c27504fa 0x18ba534c6950572)) (q (w 0xa5416e4a6b8a3e 0xb7c2af867a94db 0x29c6164853b14df 0x1842539c295067d) (w 0x116434c4a75846a 0x223c08f882e94ef 0x29ee2be867894f3 0x21f201dc03b06fd))) (q (q (w 0xe4a53ec6a50d66 0x260c28c4a7f8752 0x142c1be850c9307 0x143635989828a17) (w 0x12223dec7910f79 0xf0c26e49838866 0x239c49b4a8189fe 0x2a0e22d862c926f)) (q (w 0x19e2542c42f09b6 0x19f2543c57d095a 0x123a544c679038a 0x17944d84a45948a) (w 0xf8c102890c9363 0x1a3c17882f5089e 0xdb40a381490d1a 0x1b7e39c86df0fb2))))))) (q (q (q (q (q (q (w 0x564545c8f10a31 0x291e52384e0951b 0x18ca547c0dd02b1 0xa2c16c4a91852a) (w 0x2a563ee86e89527 0xcc454bc97902b5 0x2a6e31b890e9533 0x1f9254ec7e10a31)) (q (w 0x1a6c2608a9f9366 0x1b7a550c6a509d2 0x156a36fc6ad023a 0x18b2551c3b1074e) (w 0x25e41994aa58a52 0x136403283ce954f 0x1f8c0ae4aa989b6 0x5da555c2c70fc7))) (q (q (w 0x1a9c1b64aad842a 0xac4314865a955f 0x1ab438d836c8cb7 0x165c19586228e37) (w 0x157c31a86689563 0x2ad613386089567 0x10a55bc5b30b21 0x183a55cc01d075a)) (q (w 0x2a543be4abb8ada 0x1df609484c511aa 0x105620f84150e8d 0x1eec20fc7e90d35) (w 0x1fa608d81588f77 0x158425288e90cdd 0x2a5627484c491d3 0x25ce26189730a31)))) (q (q (q (w 0x1bbe34d86ef02b5 0xf0435f87370ec1 0x17342d343c18002 0x1e3e3de878e957b) (w 0x17da3dec2950c5d 0x1dd255fc56307fe 0x5624c5c2c71316 0x13ac54e4ac191f6)) (q (w 0x2b160f88a729587 0x692563c4e31539 0x1f9434d4ac9836a 0x1f6c566c7dd1597) (w 0x2b460948ac0959f 0x1dd2569c07d11f9 0x1fae238869b0fd6 0x298a56ac4f71539))) (q (q (w 0xc2c16d4ad7817a 0x13a454e4ad98326 0x1f6c3ee87e495b7 0x1f9656786888fb7) (w 0x5623a8c75106ed 0x23e43bf4add822a 0x2b7e27489a491f3 0x1dd2570c5790cf5)) (q (w 0x3a43f547758f22 0x1a6c3ed868e95c7 0x2b960f8893c8fb7 0x2b9e14d800703e5) (w 0x1a6c19a86c90fd9 0x1e4c46c8aae95d3 0x1c863a2872095d7 0x2bb634d82c70fda))))) (q (q (q (q (w 0x2bbe24380270911 0x121a578c30f0cf9 0x1ee2579caef072a 0x6923dcc5f70f76) (w 0xb5c16c87bb804a 0xb640b987ba95eb 0x3a40ac47bb85ae 0x2406480866e95ef)) (q (w 0xb6a57cc5610a71 0x1dcc2374afb837a 0xb5a3c5c78b15fb 0x30416c4aff860a) (w 0x15540db86809603 0xa343174b038aea 0x179434f4b058c9e 0x1d2e3a58376960f))) (q (q (w 0xb1a584c7870a31 0xa41c94b0b81d2 0x1572586c5530aaa 0x1cb248cc5531232) (w 0x2b36199872d959a 0x19e2587c3370535 0x192c34c4b118ada 0x2c5609483349627)) (q (w 0x2a7258bc47b1215 0x2c6e2718b198922 0x1a0458ec1bb0b01 0x193c1468630963f) (w 0x2c8e09484c49643 0x121c24780f50975 0x1d3e3a78376964b 0x197a593c3c309b1)))) (q (q (q (w 0x2ca631686330562 0x19a2595ca4105b5 0x101c3064b2d8fa2 0x14fc0d6856a965f) (w 0x28bc1bb41ad8a72 0x1dfe3c8877e945f 0x1382598c45709b1 0x3442304b338276)) (q (w 0x1cb6396833081a3 0xf32575caeb0a31 0x2cd62d485a700ce 0x2a7e34d8a9f0985) (w 0x2cde19b820903e5 0x14ea59cc56d0c0d 0x9416b4b3b82f2 0xc2433e4b3d85b2))) (q (q (w 0x250e0dc8942967f 0x28ea157c0b9055d 0xda44214a3b8a22 0x29a622d8a689087) (w 0x1472476c6a911d9 0x1aac4f54b418d66 0x2b660788ad893d7 0x24d24a6c5e31299)) (q (w 0x1a9c4c649358d5e 0x23a635588e89687 0x2333c6ad0ccd 0x1afc00046bd8d7a) (w 0x1ae635c80008d7f 0x5ba000c6bb0001 0x1bdc0b746bb8de6 0x1bde37c816e8de7)))))) (q (q (q (q (q (w 0xdda0b7c6fb02dd 0x1d341bb46f98e92 0xe963ac83a486ef 0x1b8234dc7ed0d35) (w 0x1f4c1d246e18fba 0x1b8e3c886e2874b 0x1b9236ac7450da9 0x1f543ca46e58e8a)) (q (w 0x1d163ea87528df7 0x1b62368c7d50da1 0x1f5438046d98faa 0x1d263eb875a8e03) (w 0x1da237cc7d70df1 0x1f3435c474d8f9a 0x1bce3e686f28d73 0x1d7a3a5c7cd0e95))) (q (q (w 0x1ed43b247538f6a 0x63da80008eb3 0xdda37bc7b50ded 0x1e143b643778f6a) (w 0x1af63c286bc8eb7 0x1c1a3a7c7850e9d 0x1cdc38c47078e6e 0x1afe39b86be8e33)) (q (w 0xdaa32dc4550cb5 0x1a9456d47378d4e 0x1d963528ade8ebf 0x8440b885830c1d) (w 0x47c19847698bb6 0x1e1616789528edb 0x1e46565899d0d15 0x18ba3cac01b0349)))) (q (q (q (w 0x18323dac43d018e 0x15a448647cd87e6 0x30453147d38ace 0x3144f147d5800a) (w 0x23641b747d7800e 0x1fb636285fa8fbb 0xcc256dc6bd0e2d 0x99c0bb4adf8236)) (q (w 0x114c5414b4584c2 0x18bc22a86329507 0x2d262f0869e968f 0x181c30782110bb5) (w 0x176610a85d89697 0x2d3607380e30d7d 0x19345884b4f82ba 0x2d4e3df837096a3))) (q (q (w 0x1e625aac0c10879 0x1fb41b74b578d7e 0x2d6654b83328fdb 0x2d6e1b888e10cdd) (w 0x9cc5aec4130c61 0x29ae1398a6a96bf 0x225b0c273122d 0xb5a5b1c0f701f2)) (q (w 0x104c26d4b65836a 0x11bc5b4c11516cf 0x1b1c3ba80dd151e 0xa544f14b6b91ee) (w 0x2db61c8848e93c7 0x2aba5b7cacf0d19 0xc640bb4b718f7e 0xdb25bac31316e7))))) (q (q (q (q (w 0x35456047bf8f7e 0x16bc10685dc96ef 0x2dee06f846e96f3 0x24ca5bec0210011) (w 0x18d430e4b7f84e6 0x16fc2de890c9703 0x2e16139861e9707 0x2e1e35f87570715)) (q (w 0x19542ecc5d90d31 0x2e2e32a86989713 0x19f25c6c4130911 0x1d0c1b84b8f8c6a) (w 0x47427684c28e87 0x1f5606387d49723 0x123a5c9c381091d 0xf9c2d34b958046))) (q (q (w 0x109e5178426972f 0xdfa517c6bf0ead 0x342283c5050a0e 0x1eca068c651085a) (w 0x115c53b47b38d82 0x2e662d9868894ef 0x123424380c10881 0x170e3d885c29737)) (q (w 0xe342f0856f0aa5 0x2e7e1c68552973b 0x2e861d583a70c0d 0x2e8e30683b10c11) (w 0x169a472c5e511c9 0x2e9e2f28ba58a52 0x191e33782a90c8d 0x2ea6328842d0c59)))) (q (q (q (w 0x18ba323c6470cd1 0x65416d4bab8ca6 0x11c40588428975b 0x1e0427c4baf88da) (w 0x2dc21247818e96 0x169a5d8c61f0c3a 0x255a5d9c5c90786 0x3e45b649578bbe)) (q (w 0x2ed606a815896db 0xf5e1f083d70b21 0x25ae1b6896b0a31 0x2e625dbc5110d3d) (w 0x4d451d4b998c6e 0x4ec1e484dc9773 0x4ec1e484de9777 0x2efe1578112977b))) (q (q (w 0x2f062ae83ab0aa9 0x2f0e19f834f03ed 0x1eee32f89410f75 0x284a5e2c4f70a31) (w 0x24a62ef85c71252 0x14a45d283e71669 0xcfc156829c978f 0x2f2e5d084869793)) (q (w 0x255a5e6c71d02b1 0x2f2c5e7c3af0766 0x10fa5e5c5df0b8e 0x1a325e8c4dd018a) (w 0x13b436f4bd38cca 0x1f5e06387d68dbf 0x2e6a2dec5bd0bed 0x2d2a5eac37b071a)))))))) (q (q (q (q (q (q (q (w 0x2f5e1bc85e10ade 0x18825ecc0d51719 0x2f761398bdb8826 0x28725efc0d511f9) (w 0xf3c26e4be18ba6 0x2f9614a82d697c7 0xdfa5f3c2df06d9 0x76a5f4c50109fa)) (q (w 0x2e3a5f5c6f30e06 0x6825c7c68d05be 0x174c34c4bed8052 0x104c1dd8a5a97df) (w 0x154a52dc4db09ba 0xa7a5f6c55517da 0x2fc616e82db0556 0xb7c5f9c4910cf9))) (q (q (w 0xdc25fac36d153a 0x15dc1bf4bf785be 0x12b4254837e97f3 0x2ff603181f297f7) (w 0x2c325cfc573173d 0xdfa5ffc5530752 0x1fe2259c4b50966 0x29523fcc45707da)) (q (w 0x19f252ac37b0aee 0x2f4426c4c018cba 0x300e2e6837e97a3 0xb6a602c31b0d01) (w 0x136a603c48d0a96 0x3d40b441318262 0x195c181867a9813 0x303635e86fe9817)))) (q (q (q (w 0x16b255ec3c31579 0xf0c54085cd0676 0x304603e80a6981f 0x303e55e869d181d) (w 0x1872609c5e50a59 0x148460ac7e70f86 0x306614982dc982f 0xb6c22a854b0915)) (q (w 0xc3c07a86810cfa 0x3076181867c9837 0x197260fc4130915 0x4545604c218572) (w 0x309618686809847 0x6f43404c278aea 0x177c614c5790c12 0xfe43074c2b8b8e))) (q (q (w 0x29fe0138a7e985b 0x3072617c4790aa5 0x10e43194c1d8c9e 0x30ce4cb8b129863) (w 0x30d62eb82630c21 0x136261bc0db02b1 0x2c4a61cc3f307d2 0x30e45fd4c3b89fe)) (q (w 0x18c261ec4330a22 0x1a7a61fc64f051e 0x30f461d4c418bd6 0x174c5894c3b97f6) (w 0x10bc4cb8c3d86fe 0x1ed63da862c9887 0x2e7a622c29515e9 0x130a623c5290bca))))) (q (q (q (q (w 0xc07d4c4982aa 0x31362e4837e9897 0x313e1bd865514bd 0x31462bc856d0349) (w 0x187431182a50c91 0x187632a837e854b 0xdfa5bdc49916f5 0x2e2c1bf4b899712)) (q (w 0xb7c33f4b8b932e 0x4645a74c538c6a 0x2fa426e4c5582b6 0x11b4009838a98af) (w 0x1f4428c438b88de 0x1d5637c87548fa3 0xd6462cc35502ed 0x31761bd850898b7))) (q (q (w 0x317e123824b0d81 0x5fe2b4817f0a75 0x572630c619058d 0xa8c1424c6381d2) (w 0x1d3c3e4864498cb 0x31a61f38a4298cf 0x31ae47b877f0989 0x1222636c13b1589)) (q (w 0x18b2637c43701ee 0x31ce2168c718c9a 0x171c5e78a7706fd 0x236e46d879298eb) (w 0x235263bc1bd0c1d 0x16c43054c7981d2 0x1da61f487688c17 0x292263dc2ad0535)))) (q (q (q (w 0x15c455a47698ed2 0x31fe14c833e98fb 0x294a148c2910c61 0x1d3c3e44a5387ce) (w 0x4c621c81308f93 0x2462640c4510881 0x1472641c5530766 0xdf45f04b2d965a)) (q (w 0x15d418e868097c3 0x15d4186867a990b 0x322617886c0990f 0x147433785f506e1) (w 0x23fc4b488df0e72 0x17f22fac8f70fce 0x1074237466f8f1e 0x323620e846c9917))) (q (q (w 0xb5a4bac9750665 0x1c643a84c8f84e6 0x195c33e47198506 0x324e5ba867a9923) (w 0x325634c87f90cf1 0x1a0264bc7210591 0x116432e4c998632 0x147264ec67b1937)) (q (w 0x47c2614c9f8cde 0x9406080089943 0x215c1a888269947 0xa9a652c4e909d6) (w 0x6bc10083df0896 0x2baa100c149028e 0x1e1c49a42a789ee 0xbdc42a444b91fe)))))) (q (q (q (q (q (w 0x329e252880e95d7 0xdba654c1ed067d 0x209a4b6c4e912da 0x1b5c0654cab95aa) (w 0x1b1451e40cb8d6a 0x129417b896a8daf 0x48409286be92d7 0x32be178836c995b)) (q (w 0x32c61b682a90d19 0x32ce11b823b0d75 0x32d609181270d79 0x5ba65bc4eb0a19) (w 0xcfa65cc2370476 0x11443164cbb855a 0x2341184cbd88b2 0x330611f896c997f))) (q (q (w 0x8ba661c5291979 0x114421e4cc584a6 0x1dde3ee8776998f 0xf02664c99b1681) (w 0x27cc1194ccb809e 0x31426c49f38462 0x6442aa4ccd89ba 0x2d562288b54999f)) (q (w 0x16bc2d483e90799 0x191e3e4864699a3 0x2d6a3e4c6b311ed 0x69a5adc2410ac2) (w 0x14a45bc4cd38376 0xecc1bf4b79974a 0xa3c327862e974b 0x335e0c8822c99ab)))) (q (q (q (w 0xd0c66cc34102ed 0x3376107860c99b7 0x28d266fc11d02b5 0x136a4eac9d513fe) (w 0x5e41124ce1932e 0x19fe31a867e99c7 0x1232671c71119c5 0x8ba651c4871946)) (q (w 0x180e2ed8603041a 0x33960b882531389 0x24ae51e81d51255 0x2932673c3e50819) (w 0x27e41b74a4d948e 0x83c156836693f3 0x33ae640848c99d3 0xa6a676c0bf0011))) (q (q (w 0x33be319862d0562 0xe52678c5bb0d15 0x123c2448cf38752 0x18ca67bc43519eb) (w 0xac43194cf98866 0x18ca67dc4330c5a 0x33f62198cfb0536 0xdba67fc1eb1791)) (q (w 0x1a7a36bc24d0dae 0x66c16d4d018bc6 0x341610686089a07 0x154c2ae81bb0341) (w 0x1772684c38d1a0f 0x1c2c1974d0b87e6 0x34361c6837e8e17 0x5cc0db829f05b1))))) (q (q (q (q (w 0x279a687cbf1034a 0x2752688c18502fa 0x90c3fb4d1389ee 0x1d563aa83889a2b) (w 0x88268bc7c10c41 0x9fc1624d198e22 0x34761dd85969a37 0x347e1d983ab0919)) (q (w 0x1ae35c86cf00d5 0x3082367c0a70ff5 0x8c6794c218d2a 0x16b2679c48f0912) (w 0x34861e184dd07e6 0x89a691c2150bb9 0x8c2ae470b8e16 0x192c3164d258042))) (q (q (w 0x10fc22984dc9a4f 0x5e46474d299666 0x34ae2b68554991f 0x3132696c275065d) (w 0x5e45274c4d939a 0x34be290889e949f 0x187a698c5b30d15 0x192c3de4d338a42)) (q (w 0x254c5d2867a9a6b 0xab458785ac974b 0x34de2e6869907ce 0x1a6426583370b59) (w 0x16bc34e84dc9a73 0x1664268869e9a77 0x1a5c19c8d3a8b33 0x254c69c8599066e)))) (q (q (q (w 0x2fec1d987b50cf6 0x18b40638d3706fe 0x166665e864b0c5e 0xaac69bc34f02ed) (w 0x166433e8a8912a6 0x192c317862d018e 0x16a41f485ae8b33 0x1c3638682269a73)) (q (w 0x5a269dc0830ff5 0x29f456a4d3d8962 0x1d7c4404d3f905a 0x36c47e4d41911a) (w 0x3516120886c9a87 0x29f42fe84030ff5 0x263e4c782269a8f 0xecc2c08173161d))) (q (q (w 0x2c3e317862d018e 0x35024c8c1831321 0x1a7424885991a42 0x32f41d9837f1a72) (w 0x3506074846e9a43 0x5cc14d83391a41 0x2c3c2c0862f018e 0x12e2587c62d0766)) (q (w 0x262c5bd4d218222 0x212443f881501be 0x262e515884081bf 0x10cc69084b501bd) (w 0xb7c65e841304e6 0x18bc3168b0f0cf6 0x221c35787e681bf 0x2dca4c5c98b0d86))))))) (q (q (q (q (q (q (w 0x220a515c2ab0686 0x1a7c2f388491316 0xb7c06f87b508ea 0x18b41398b0f0cf6) (w 0x20b206fccbd0c5e 0x20da4c5c85b0236 0x5da587c8650236 0x17442ba8b73855a)) (q (w 0x13445d38b7917fe 0x2c1c2f284750f6a 0x32f4317862d0b32 0x6f433d40df81be) (w 0xdfc2be89cd16f3 0x16bc66a81e702ee 0x1ed45d984d1174a 0x37c4af85df08ea))) (q (q (w 0x18bc31680c7197a 0x177c2e585a881bf 0x2aae0748aaa96f7 0x1fce43b87f31a8d) (w 0x237435386b1117d 0x1bb44e787f31086 0x16a23f9cd3b02ba 0x254c0f38ba5842a)) (q (w 0x2a2433e82ab02ee 0x18bc31680c701be 0x348605387f2974f 0x18405387f31081) (w 0x8542d683cd0686 0x179c2af82df0b32 0x10cc1d883b706f2 0x179452f8d1f01aa)))) (q (q (q (w 0x5dc4a981e716f6 0x31c544867d0556 0x37c33c862f0c5a 0xf323f9cba70d3a) (w 0x1fcc10b85ad00b6 0x297c1bc8433041e 0x79c5bd8ba70bca 0x19f4155817712a6)) (q (w 0x18bc31680c71512 0x7c69047f381be 0x3a44374d2181aa 0x1bc41b6815d108e) (w 0x1f453e869b11b2 0x83c4208d210056 0xb7c1e48a2b0012 0x254c15581770abe))) (q (q (w 0x17e24edc9db018e 0x29c69d4a2b9a8a 0x8542d64d2180fa 0x1fcc3da821313b6) (w 0xdec1d583b70762 0x2e9c2f385e514be 0xaac0bb81e716f6 0x19f4544867912a6)) (q (w 0x18b4063859901be 0x348c2d440df8c5e 0x289c34d47f39a72 0x76435e870493b7) (w 0x8ac2f481a6974f 0x1745be4d23845e 0x5da5bec22f045a 0x3c416e4d4583be))))) (q (q (q (q (w 0x178c6724d478332 0x18bc5a3894099cb 0x352e2f1822c9a93 0xcfa3e8c7d10cd9) (w 0xb341904d4d8412 0xe4a6a7c1b70556 0x14a42aa4d519782 0x6f40db822c9aa7)) (q (w 0x355e229843c9aab 0x1a62085c10b0191 0x196c2668d59842a 0x8cc0f189f2899b) (w 0x356e2ea8ce48cb7 0x78c6aec5cf0b51 0x179c34f4d5f8bce 0x6f40db822a9ac3))) (q (q (w 0x359620188869ac7 0x359e27484eb1079 0x18ba6b4c1111945 0x12944064d6b93ca) (w 0x129440c4d6d9076 0x100c4744d6f914a 0x35ce2f089cc9ae3 0x20a26bac2ab05b9)) (q (w 0x171c3044d7789d6 0x35ee21b8cf49af3 0x35f62708a47079d 0x33426bfc19905b9) (w 0x17942ad4d818bce 0x20c427b88a69b07 0x28c44444d859ace 0x362631b88b49b0f)))) (q (q (q (w 0x362e2ef85e10a55 0x28ea6c6c521109d 0x6dc1184d8f80c2 0x36060f68d809b23) (w 0x16ba491c5e71245 0x18d45ae4d9383da 0x28961d98a2496bb 0x3ea6cac1ed1aa9)) (q (w 0x32fa6cbc48915de 0x22c0044d99831e 0x8aa6cec08d1b37 0x95c0c78d9f811a) (w 0x7c01282309b43 0x33b46d2c69d1b47 0x2dea6d3c2db05ae 0xecc58e4da983c6))) (q (q (w 0x2c7a6d5c67b0cfa 0x36ac32e845906f6 0x36b6351868a963f 0x36be1e4813509b9) (w 0x103e20783790821 0x8b2208c37d0819 0x36c634e820d0422 0x36ce118805f03f1)) (q (w 0x6f40db81711aaa 0x36de2b085f89b6b 0xae45094db98482 0x28a62f08a289b77) (w 0x36f62b685e10c11 0x160a6dfc0650279 0x160e30686110bc2 0xb6a6e0c6b31539)))))) (q (q (q (q (q (w 0xc6433d4dc388f6 0x371e204837e9b8b 0x1ee26e4c13709b5 0x331a3dcc6a30b66) (w 0x7542c94dcb97f6 0xecc1d488e49b9b 0x2f04166868091cb 0x1aac4624dcf8ae6)) (q (w 0xb9c5a94dd18d4a 0x244420f4dd38d66 0x47c63549118a42 0x3756184868098d7) (w 0x375e24b84991045 0xa7a6ecc4a5102d 0x376e1588629018e 0x375e6eb8dd91131))) (q (q (w 0x376640a849910fd 0xb626eec2b105ad 0x17a44de4ddf9bb6 0x121c1d58af2937b) (w 0x378e02f822c9bc3 0xb6c16b80bf053d 0x252e0f7894a9bcb 0x33026f1cde30461)) (q (w 0x11646264cc18d4a 0x313634089d70cf6 0x379e0e081bb0461 0x1a026f4c57913ad) (w 0x375a6f5c4870756 0x5da6f6c4910d02 0x36126f7c52b0322 0x209a6f8c4e309b6)))) (q (q (q (w 0x21435f4df38236 0xdf425c4df58ea2 0x11dc5aa4df786f2 0x308622d8c2096ab) (w 0x2eca463c511118d 0x179c4d64bb38bbe 0x2ce62f08b38935b 0xdba63ec5e118f9)) (q (w 0x101c61a4df98d4e 0x26ee2f089ba986b 0x1cd251ec6a31479 0x1a8c51a4dfb8d42) (w 0x335e2f48cd6946b 0x35fa6bcc5df1af1 0x12ac0684d7f81f2 0x12ae3508cae81a3))) (q (q (w 0x252a657c6a91b71 0x1acc1b6494b8bce 0x37ae2568dea9b73 0x1b5a4eac6a313a9) (w 0x1abc68946d78d62 0x37a60b88de89a27 0x2a6a48ac6a91229 0x12a460d4a9b8d42)) (q (w 0x277635389dc9837 0x32c24b5c6ab12d5 0x1abc5154cb18d4e 0x2cb63558b2c9457) (w 0x24a6fec6a10f21 0x2afa048c0910006 0x141406840938d5e 0x14163548b9881a3))))) (q (q (q (q (w 0x2f1a55fc00719fd 0x1acc4b64b998bca 0x2f1e35389da92db 0x24aa5adc6b116b5) (w 0x1b4c044492b8d46 0x197c3174cff8d72 0x7c5ca4dff968e 0x38060cc8bf0972b)) (q (w 0x380e00180050279 0x14ea702c4e309b5 0x8340fc4e078a42 0x8c2704c22d1bc6) (w 0xf32705c07d02f2 0xbfc0bb4e0d87ca 0x140d24e0f860a 0xe542464e11853e))) (q (q (w 0x385600f82da9c27 0xb6c70bc19b1b55 0x386e0318b7c9c33 0x16162aa8bc10b09) (w 0x387645885611189 0x16a42d3806703e5 0x38862a7862e9c3f 0xb6220ac3830829)) (q (w 0x1772711c67b0562 0x2302712c5a91a72 0x1572713c8ad0ac2 0x18dc44d4d519aa2) (w 0x2f409f4e29912e 0x38b60f18d4a9c57 0x25fe5c8897f0d19 0x1ea717c3b70085)))) (q (q (q (w 0x63416a4e3187ea 0x38d607a82d89c67 0x14aa71bc2951a91 0xa545f28dff032a) (w 0x31140da8be49c73 0x38f614481769c77 0x22ea71fc4550cb9 0x2292720c8bf0c6e)) (q (w 0x19aa721c83b09da 0x3143194e458ac2 0x3926219862c9c8f 0x1afa725c43315dd) (w 0x1afa08bc119022e 0x18d4724411981b2 0x393e1e48b329c9b 0x8ba728c34d1c79))) (q (q (w 0xcfa729c5e304ba 0x2341194e559ca2 0x16ac60985ac9caf 0x396605e833e9827) (w 0x9416c4e5b85b2 0xb6272ec29517ca 0x397e01281931c7a 0x290a730cc5f0ea1)) (q (w 0x290e244848f0752 0x1a0270ac0211c29 0x1972731c3b1075e 0x286a732c2950512) (w 0x8ca733c33f00ba 0x83c6f14e698332 0x396e1498e5a9cd7 0x16a2736c5e70b5d))))))))) (q (q (q (q (q (q (q (q (w 0x2922737ce250422 0x3dc16c4e718b62 0x39d60cd82d69ce7 0x38f2702c4131c09) (w 0x39de16c82db032a 0x354273cc7b71479 0x2b3c6fd4e7b832a 0x2d743464acf8d42)) (q (w 0x1dfc3ec8b5d8986 0x37ea73ec8f711fe 0x37526fdc51912ca 0x3a062bc8e7f993a) (w 0x1a02741c13916f9 0xb1a742c67b1936 0x27c0474e8784fe 0xfbc2e585d50c06))) (q (q (w 0x98430780070c12 0x5dc18f81a101f6 0xad40db82d1004a 0x12143408b110ab6) (w 0x180e2b685e108f6 0xc0c744c30d02ed 0x3a3615c87bc9d17 0x3a3e03180671475)) (q (w 0xb6a4acc95906d5 0x5da748c30b031a 0x14444404e93860a 0x178c0c7822c9d2b) (w 0x20c5ac4e9784ce 0x212274cc85b1316 0x184274dc8830306 0x111c3aa4e9d87ca)))) (q (q (q (w 0x187c1cf83d908d6 0x165c2c982cb0c46 0x1b0c3e1853f0a76 0x1cc4397879d0f5a) (w 0x222413f8521065e 0xa6c441852b135e 0x5e40c981971092 0x1cbe005885b110a)) (q (w 0xcc3fd835b1d31 0x216c0ea872f0392 0x22140fc8e971082 0xc6413383471af2) (w 0xd540bb80090af2 0x46c418403386b2 0x1cc60ad89390e5f 0x20d274cc35902ed))) (q (q (w 0xcbc19881d50236 0x3a7e39886e912ee 0x3241398ea190b6 0x4340a08d3b0876) (w 0x101c0b384b1020e 0x398c666884106fe 0x184448e869d0bc6 0x1a4c3258655156a)) (q (w 0xd1c33d86810d2a 0x99c2bc8d7906b6 0x192c33d40c998b6 0x5040348032821b) (w 0xd640fa8ce70192 0xd1c2f180911af2 0x1844731840d07e2 0xd6c33d8693156a))))) (q (q (q (q (w 0xce62d857904ce 0xcc510869d1429 0x398c67386810962 0x19ec3498ab50c22) (w 0x15e40b3810d0192 0xce1ad8c5b04ce 0x1844731840706fd 0x15e413386930caa)) (q (w 0x4a439740c998b6 0x3245708c5a83eb 0x17845f640338066 0xfc62ef8a0a8193) (w 0x322019cb750065 0x178c42040c98ada 0x3a406d88168877 0x21140ea88508e5f))) (q (q (w 0xce1ac80329417 0x2412570c6ab1349 0x4744144b758d56 0x204406e885c999b) (w 0x203c06e884a9cc7 0x36c40d472f8e5e 0x346434d4ea38306 0x21540c188ae9a33)) (q (w 0x3a9e04189389d4b 0x10cc5238a4309b5 0xecc4634ea98a22 0xebc4634eab8756) (w 0x150c6f04ead874e 0xdfc6348a83118e 0x136c5238a3b1d56 0x107a757c4330a22)))) (q (q (q (w 0x3a41644eb18d46 0x3ad60da82329d67 0x24fc29d863514d5 0x237c361879b0cd6) (w 0x2d6e17b8b5a94d7 0xdba6aec1e71ab9 0xb9c1b64eb78482 0xcc402881da9d73)) (q (w 0xfd42ee41db865e 0x6ac154816e9d77 0x3afe18482d69d7b 0x3b0607780f30011) (w 0x3132761c5751931 0x1af2762cdbd0ada 0x20c46e4ec7810a 0x18d45f94ec9847e))) (q (q (w 0x22a2765c68d0a32 0x89449d88510306 0x3b3e2d98dcc9d9b 0x25fa768c2e916a5) (w 0x5da4bfc4ed0d4e 0x2ff2769c315063a 0x169c2d68c0f0bce 0x303e14a863097fb)) (q (w 0x3b564f285a103ed 0x36c2528c17514a1 0x20c0ad4ed78336 0x3b6e277874e9db3) (w 0x16f276ec2f71b71 0x23449e45bd87f6 0x1f2a76fcde30462 0x1340ee4ee198be)))))) (q (q (q (q (q (w 0x94412b81769dc7 0x13cc27787509dcb 0xaa477086449dcf 0x3ba61e485ae9dc3) (w 0x3b8e1108ee30449 0xb6a76dc4f31db5 0x3792775c19f01e2 0x2a141bf4eed8c26)) (q (w 0x88c007818a950b 0x379c2c2418b8442 0xb8c3604eef8aaa 0xf240044ef185d6) (w 0x3bd60c681769de7 0x5da733c1eb1ccd 0x347277bc34f0696 0x7bc1174d1d8396))) (q (q (w 0x164a77dca071df3 0x13a428d4efd8f5a 0x3c066928d509dff 0x2e0a781c6bf1dcd) (w 0x1d42782c49d0942 0x13dc4174ef19de2 0x1f645e98a9c9e0f 0x2f4e47f89e111fe)) (q (w 0x347619f8d1d09b9 0x19ea784c1250d69 0x1bcc2e14f0b8ada 0x1bce08d882e8b87) (w 0x3c366de820d13ad 0x14ea787c25302ed 0xf0c2d547d38fa6 0xeac3034f118b92)))) (q (q (q (w 0x2d1c21e4f139492 0x16342624f158c66 0x2a2c46a4f178d1e 0x26cc5ae4a8b89d2) (w 0xd5c0bb4b5d933a 0x3c6e03e82309e33 0x8aa78ecdb319ad 0xd4c78c4f1f82f2)) (q (w 0x193c189867c9e43 0x1a8c2018efe8627 0x3c8e27b89a49dff 0x1ad2792c6a30806) (w 0xe843a34f2781ca 0x11c22780ab001a 0x146428d868d07be 0x5240a3815b02b2))) (q (q (w 0x1b8c36389690fb2 0x13dc1988733120e 0x2f32055c6a50236 0xf7e352812909d2) (w 0xd74227c35f02ed 0x3cae21384c29e53 0x3982796c2df0f7d 0x2e8c4cb4f2f87f6)) (q (w 0x334e0108cd29e63 0x1922799cdd7121d 0x12cc3404649888e 0x3cd618e85d30af2) (w 0x1cb25edc63517b5 0x1aa47224f3784fe 0x3cee20189a49e73 0x3cf62d883f91671))))) (q (q (q (q (w 0x2fd279fc2411685 0x1a3431a869b11b2 0x14fc1cf856a97eb 0xfcc1bf4f418a76) (w 0x24e27a1c60d139a 0xb0c0ae4f458de2 0xbac0bd82c49e8f 0x89c0aa82ca82f7)) (q (w 0x3c260908f0885d7 0x3847934f498d76 0x1ea42938f409e4f 0x13a43464f4b8f32) (w 0x276e0ea89da9e9b 0x192630f86490c45 0x28a62f08aa31451 0x5bc291863b0c3d))) (q (q (w 0x15d46494aa38f2e 0x3b1e0438ec69927 0x131a7a7c0c70535 0x3b1c3cb4f51809e) (w 0x177c30647978a4a 0x5ba7aac5c71ea7 0x115c7a14f579d8e 0x3d664ed88929e87)) (q (w 0x3d6e6c1852f0ab1 0x3d76274812916b9 0x35427afc6b30f7d 0x3b6c65c4f618a52) (w 0x4a44c48f5c9ec7 0x3d762bc81769313 0x129a7b2c1e30b55 0x2fe2253c6f90ef2)))) (q (q (q (w 0x1de6306860f0bae 0x1de45fcc4071b8d 0x371e0ea832e8ef3 0x3d9e134826302ed) (w 0xccc19780b318c9 0x2fd63598bf498cb 0x1c1c62f827903b5 0x378c6d18cec83b7)) (q (w 0x1c1e0cd8d0305ae 0x2fd26d1c26302d9 0x2c7a5fac8ff0fb2 0xcc27b4cdab0562) (w 0x378c6d34b7f96fe 0x3dae29086229b4f 0x227b6cbb31715 0xecc33e4f6f81da))) (q (q (w 0x302e60586570b02 0x14f25d5c28d1755 0x1ecc2e24f7182f2 0x1bce379885c8f67) (w 0x1a027b9c2411319 0x3dd61878573096a 0x3dde56587ab0b2d 0x1ea47a04f798a42)) (q (w 0xab415982d69ef7 0x3dfe0e286089efb 0x30c27c0cec71971 0x52c26d4c31852e) (w 0x3e160c68de49f07 0x37927c3c6571bc9 0x31343044f8982f2 0x124102806a989b))))))) (q (q (q (q (q (q (w 0x1a3c06b80d907c6 0x26743f481490666 0x1e2437886e50d92 0x209a024c11b0f26) (w 0x2b6c143406b85d2 0x231427488a4840b 0xf8e0a189e0850f 0x212443682e90f7d)) (q (w 0x9344c646e59116 0x1b9653e86e495b7 0x21227c5c4630a25 0x125c4454f8d98c6) (w 0x282611f8a089f1f 0x21047c8c23f1319 0x6644d38e549f27 0x4dc4e58da7031a))) (q (q (w 0x3e4e4368f8b1f26 0x3e4a7cac1991b4d 0x3c40044f9394fa 0x3e661a481769f2f) (w 0x3e4c7cdc2351319 0x39527c9c86d14fa 0x3e4c3724f9d8266 0x1b9c4f04f9382d6)) (q (w 0x318c7058eb293c3 0x3e4e7c987fa9c17 0x5da7cfc6c715ed 0x3e8e0b58fa1869a) (w 0x3e8a7d2cf8f0a31 0x3e4c37283010616 0x125c1748caa9f27 0x32ac7cd8e0a9f47)))) (q (q (q (w 0x3e8c24b83e313c2 0x8241b34cab94fa 0x32ac4464e0b867e 0x32ae7c9815f1116) (w 0x21ec415849715a9 0x1b6c0964fa390fa 0x2cc3af86db8d72 0x5740ac8181010a)) (q (w 0xf8c1538eb3058e 0x212417480e913c2 0x222c194888d092e 0x29f47d18cab1082) (w 0x2b720c0cf9302be 0xb6419f86e701aa 0x9441b78e3d0e72 0x8cc117818d046a))) (q (q (w 0x249c00481eb0116 0x32e2163c9cb14fa 0x2b5441649e18d7a 0x34fe24b8d3e9957) (w 0x22327d3c413181d 0x32c437a4d3f9a7e 0x1ce43ec823b046e 0x40447f8b430f7e)) (q (w 0xb1c42082bd14fa 0x34fc462883b09ee 0x29f40c08fa302be 0x20b20c0cf9302be) (w 0x125c16f8a7d054e 0xa9c56a882a854f 0xa9e446849714fa 0xa9c43d8b711189))))) (q (q (q (q (w 0x3e4c0af818105be 0x11c065418194fa 0x5240a386430c82 0x2abc39d86e113ba) (w 0x5dc2bc8852808f 0x5ba065c7f5049a 0x32c17081479db6 0x267476540cb8406)) (q (w 0x52637387870dd2 0x1fea153c6c70f91 0x14744248c630132 0x23fc39c878706de) (w 0x1a2c0d780ca8133 0x23fc39c87d906de 0x125433e86810c6a 0xa9c5fa80990922))) (q (q (w 0x8c442040998f7e 0x1f40bc821f0197 0x2cc10242a7846a 0xd241a68098840b) (w 0xb1e2bc860e8133 0x29f40c0815f0131 0x1b862488b088133 0xdc237acd3b11f9)) (q (w 0xc747d04b098492 0x22340c08099062a 0xb6c0dd8e508133 0x19f433d810716e3) (w 0x34ec4b04cb1861e 0x35411688411086 0x6ec0e0857905b6 0x1a041a683371c7a)))) (q (q (q (w 0xa541448cb11936 0x1a02421c30f02be 0xd241a681071342 0x29f442182d905ae) (w 0x26604c8181061e 0x34e2421c08312c1 0x17442d549a18a52 0x32c62bc8c4c8ba3)) (q (w 0x1aea69fc9a71081 0x7b472b4e5185c2 0x3b2e27b882c9caf 0x60404c8a7d17ea) (w 0xdfc2be86808133 0x8541078dbc8303 0x3e4e6c289a497eb 0xd9a04cc0991119))) (q (q (w 0x98c3bc4fa38512 0x1de604188fc84c7 0x19f27d4c8f118c5 0x2644364fab9632) (w 0x210e11f88428133 0x21227d6c9b31721 0x34ec47e8faf81d2 0x11ba7d9c8411f63)) (q (w 0x1a944464fb5816a 0x1e1c27b8fa49f6f 0x3ee6373882d111a 0x3eee41684f71119) (w 0x3ef63f08fa59f4a 0x336c6f38b191809 0x23ec4248c6300fa 0x5940b08fb31f76)))))) (q (q (q (q (q (w 0x32c61338cb09633 0x10258ccfb71631 0x37447de4041876e 0x2c660b08b19076f) (w 0x38f27d9cd650ff5 0x3ef660283430af2 0x5da7dfc56d13ad 0x3f0e0dd8fc18572)) (q (w 0xd0c0838c05167e 0x3ef27e2c2d905ae 0x146c28c8fb30922 0x3f1e0dd82da9f7b) (w 0x18d459f867b020e 0xc1c1a18e3d0d1a 0x3f2e39588409f93 0x3ef43c4899d1f91))) (q (q (w 0x58476586a502ca 0x2c641838fc5111a 0x4745464b198132 0x58458c83b6951b) (w 0x15d42ad40998132 0x3b2e1fe87469633 0x39927dec2e91115 0x1ce41924fc588b6)) (q (w 0x13a44404fc991fe 0x12e27e7c5191f9b 0x19f433d84570766 0x3f4e2748b6e9fa3) (w 0x77c7eac251045d 0x27dc575880e9faf 0x27dc51c8812901f 0x28e60f38b7a93ef)))) (q (q (q (w 0x2bae12b818d0461 0x3f660c68afb0461 0x3f6e32b83150cf9 0x130a7eec64b0f69) (w 0x5da7efc77f08ce 0x1d927f0c64b1512 0x6d45f64fe38806 0x3f9679389a297db)) (q (w 0x337c22183d5010a 0xe8437884c3098a 0x269434d8a9d1366 0x4742758ac11596) (w 0xf540438df49fcf 0x131466f84230886 0x26cc1d086f10986 0x2b2c4d2869b153a))) (q (q (w 0x225c6fac11d09d6 0x22d46fa88349fd3 0x3fb624b8ac29fd7 0x1a7476882a711f9) (w 0xc2c18081769fdf 0x23dc7ef8ac09fe3 0x3fc416c4fdf953a 0x2a362758a8c9fe3)) (q (w 0x2b043ba84bf08dd 0x3b2a25fc8f7153a 0x146c093849d0942 0x1b9c4b4815b0a32) (w 0x1ce43a080e501c2 0x28260418a091d92 0x19ea765c35102d5 0x273c515855f1da6))))) (q (q (q (q (w 0x3fce120836f0e7e 0x174c79684b30cf9 0x21043498ff3110e 0x1a7404c834f0b62) (w 0x15e413486089fe7 0x221c0bb8ff58d3a 0x3fcc1a5834f1ee6 0x1a7404c88411d96)) (q (w 0x3ecc4824ff390da 0x3fe67d989a49fef 0x3bdc79acf351fe9 0x3b2c35986af10ee) (w 0x3b2e34e80991fe6 0x3fce40482e90fe9 0xba41f18fef0591 0x3fbe424888b01d2))) (q (q (w 0x21b27fac57b0c1d 0x3b2c7f7c9b91fde 0x3ff61e485aa9ff7 0x2cf40044fff8d3a) (w 0x1e2a800c13b0672 0xfe4548851d0826 0x16402f80a70a56 0x125c0da819503e2)) (q (w 0x40c44581770012 0x397416c833f01aa 0x1664e5829517ca 0xbc41ed84f10fa5) (w 0x2dd454e879b046e 0x14843f3898d0f7e 0x3ba43c5c889110a 0x39dc0bc852d1106)))) (q (q (q (w 0x1e2a801c69d05b6 0x263447e8883054e 0x1e2e34e852f1cf6 0x104c120877708dd) (w 0x1a5c2e38bbd110e 0x400c06a878b1ffe 0x5dc24b8ad90012 0x272c231888b105a)) (q (w 0x26419b834b069e 0x7c43c547778d3a 0x20b40bb8009092e 0xcfc06a84631116) (w 0x1643bb82d9167a 0x21041a7834b2002 0x272c34e809906a2 0xd440b589b910da))) (q (q (w 0x3e2c34e80991d96 0xc2c77b40599ff6 0x1a7404c8ffb00b2 0x1dde3b2888c80b3) (w 0x1d94438478b9d2a 0x3f9c4164e7b90fa 0x57c765ce951092 0x3a547e9888c9f17)) (q (w 0x3fee288887e9fcf 0x400640584e90ffd 0x3f9a157c45f055d 0x144c258867d0c6a) (w 0x3f9e02c8ffb14fa 0x18d43448f3d0a35 0x220c588899d12d2 0x2644443873b0e82)))))))) (q (q (q (q (q (q (q (w 0x13a411f8fe3064a 0x2234424886d0ff6 0x29f42898d3b1d2a 0xb7c02c8ffb1082) (w 0x2282088cfe70222 0x21fa79ec837023a 0x57c53e88411d96 0x1eba088c0590222)) (q (w 0x3d1c1124fe38d6a 0x236438886f1064a 0x122a192c69b047e 0xba45044f47872a) (w 0x21b444587fb09d2 0x144c74a888d1092 0x34ec1924a0994fa 0x1444437884b0ffa))) (q (q (w 0x11a425ca7d1412 0x56c0ac808701c2 0x47455787390dce 0x21b4445882d05d2) (w 0x361474a888d1092 0x212c0af887f0a22 0x210402c81010222 0x21b419287fa808f)) (q (w 0x4464208d3b1092 0x21b2192c9310445 0x446088884b8d66 0x20dc4508df51175) (w 0x28267c5887e9263 0x12c479a8fdb1a6d 0x1acc357886f10ee 0x13c43a84a099412)))) (q (q (q (w 0x26e47c544f589ea 0x11c0888a0910fe 0x221a023c0591082 0x2dc40b541118bfa) (w 0x21fc71a80f512b6 0x2826023830f00b2 0x122a02cc05910fd 0x69460d854b0882)) (q (w 0x6ec15781130062 0x256c14a867d05b6 0x144471a84b101ea 0x272c504815f00b2) (w 0xb6a018c047061e 0x3e443fd4a0999c6 0x2dc60bc822694fb 0x26e453eca7d1081))) (q (q (w 0xd3c7f84c1b8062 0x306e60d886c99c7 0x36144458bd31119 0x338a79ac9b90a22) (w 0x20b46fa8889052a 0x57c07a88411d2a 0x3e2e71e8ff099c7 0xc44dc8ce31e69)) (q (w 0x306c0af804700b2 0x4a47ef403190da 0x1664c58ac0808f 0x23f434d80d51411) (w 0x9cc49987e89413 0x2dfc3f449338292 0x338e139872c9837 0x3cd610e898b1599))))) (q (q (q (q (w 0x3cd4377c98b0ddd 0x28260418a089e6b 0x2eba7efc1951bc9 0x7545664baf8736) (w 0x1b1c10e89389fcf 0x4a447b8b43159a 0x400e4c5815a9fe3 0x40164438f551109)) (q (w 0x29f40af8f351319 0xc6018884110b6 0x29f627a8c8906d9 0x1a02644c1b50c11) (w 0xb5c59e810718a2 0xc279ac30f05b2 0x339a018c86d0d66 0x171c2d58f551746))) (q (q (w 0xb7c16d50078d3a 0xdbc10e8332a013 0x1a02805c7410e66 0x3a4426500d8ada) (w 0x261c759500f911e 0x13124c3c6b306e2 0x2b2c4d289b307aa 0x38f457a501189ce)) (q (w 0xc002813ea027 0x223c7f4882ea02b 0x39540f281769fd3 0x4e400450178692) (w 0x5da80dc13b2033 0x339c306501d8562 0x15e4340501f9746 0x1bf40dd8de4a043)))) (q (q (q (w 0x139c48650238d02 0x240999016a04b 0x122c0018394a02f 0xa3471a5027879a) (w 0x90476850298602 0xc2c5d6502b8d5a 0x3fc63538ff0975b 0x89a7b9c6b11ee5)) (q (w 0x1c440ea89db191e 0x399433e4c8f8d36 0x7140db8554a05b 0x1a74780502f8d3a) (w 0x334634e8cd09e03 0x19f2810c31d2041 0x2cba818c3150c9e 0x22c2597c69d0b92))) (q (q (w 0x16cc443503389d2 0x3e644165035910a 0x1ae035883a9f33 0x19ea81bcfbd1091) (w 0x263281cc31d0aea 0x6e43ca503b8d66 0x22e4274889e8f2b 0x16a41048e1ea07b)) (q (w 0x31c4a9503f8d3a 0x18ba820c62d0c5e 0x20aa821c62d1e9e 0x313c0c0496392c6) (w 0x411e13982caa08b 0x34e2824c41309bd 0x105c3a34ae595ca 0x4136313867aa097)))))) (q (q (q (q (q (w 0x1056237841508e1 0x20aa58ac1d51629 0xef4263504f89d6 0x5847655051824e) (w 0x5da765c4bd0a26 0x414e0e08207840e 0x3b2e4208ecb0061 0x217a82ac1831c0d)) (q (w 0x3ec443f85110e62 0x1bc40b081651a76 0x210401883470d36 0xcc4434ecb9d96) (w 0xc4355888b0d5e 0xd0c0bb4ecb9d96 0x31ae2758c6a9f63 0xc282bc11b02b5))) (q (q (w 0x26443f5059868e 0x22cc01988b6a0b7 0xc6c4ad505d9172 0x3a9e75387faa0bf) (w 0x1a6c378816510b6 0x418e7c6887ea0c3 0x1a6c37888810a22 0x418683081651a76)) (q (w 0x22a44598e45116d 0xc48308840a0cb 0x419e355888aa0c3 0x337a834c73110b5) (w 0x18ba38ec4eb0e3a 0x32ac446506b8572 0x41b62888f929957 0x41867658fb720c1)))) (q (q (q (w 0x41be35786a5117d 0x41c642d893b1109 0x41ce43281d51165 0x3ec283ac93910d5) (w 0x1a3a83bc69d1bd2 0x1f641fc888d1ce2 0x39c634e88ff134a 0x15ec43f85111b0a)) (q (w 0x1a744eb81770ae2 0x85430650799ba2 0x361434e89a507f2 0x374483c887f0a22) (w 0x1a7404c816120ee 0x3b2c0188341168a 0x41b443f4b45a0c2 0x59404c8fb320db))) (q (q (w 0x41845a2906f02c2 0x2d16018869d1d96 0x323e4208c8f10b5 0x2efe07a8bbf1c69) (w 0xcc4429067191d 0xc1c42081651a76 0x323a765cb450062 0x34ec4428031060e)) (q (w 0x2d14018884102ca 0x1e4c0ea8a26991f 0x41cc5878b58944f 0x34ec64786af10ca) (w 0xc40b081651d96 0x2a5c1974b599082 0x3cd40ea811b04e6 0x374482e886b107a))))) (q (q (q (q (w 0x34ec64786ab0d4a 0x17b45ac884102c2 0x2a5e0188b4502ca 0x1c2a647c1650061) (w 0x3454432470b83aa 0xb6c13981790e16 0x345669d8bdf05b2 0x1c244358e7910c9)) (q (w 0x9cc0bc82250e16 0x34545ef82d905b6 0x221469d8fb320de 0x323c0188b45060e) (w 0x2a5e4208b59152e 0xb6c5acc0f510fd 0x275c1a081770376 0xc1c34e83430132))) (q (q (w 0x9841338cd8991f 0x2d141a38c8f04c3 0x38f25a2ca970062 0x416454b4c8f8686) (w 0x221c12187fa9a2b 0x1a7404c906c9cf3 0x5840b28fb320de 0xc454b8b451a2a)) (q (w 0x18c31284de952f 0x10340f98a1317c2 0x2e8c2d28209132e 0xcc34e90071eaa) (w 0x20b25a2c5c7207e 0x407c4e84d1599be 0x35da765c69d0b96 0x269436388810e62)))) (q (q (q (w 0x17ec443501f91ee 0x1abc44350598b62 0x41b634e8cb0a0bb 0x1a745d18c7d1ce1) (w 0x23fc532888c98fb 0x37446c28c7d0b62 0xd040bb906d1ff6 0x1a741a1809902c2)) (q (w 0xc447d84a65868e 0x41841308a65062e 0x336c01842618062 0x3ecc3c54311a0c2) (w 0xb40bc8a568f17 0x90c04d82250bfa 0x56c79e83730ff6 0x1c4437886d5139e))) (q (q (w 0x3ecc28d87930f1a 0x34ec18b816120de 0x9846c2834702ca 0xd1c420831102c2) (w 0x416a016d0610062 0xb428883470d3a 0x1ff2016c03120c2 0x3b2c0bb409b9e4a)) (q (w 0xc46107817684c3 0x572130c2ad04c2 0x374447e43739f72 0x316c4208d3b1e6a) (w 0x59413082d901aa 0xc454b802d060e 0x2d6459f837284c3 0xab416c80d5020e))))))) (q (q (q (q (q (q (w 0x34ec0b083070572 0xdce837884102ca 0x1b5616c8b3d1edd 0x1ba44bb833110b5) (w 0x1e364c58d3b02b6 0x8247ff86d504e6 0x9841b98177042a 0x316c420816502c2)) (q (w 0x2a5c01683070a26 0x5843c642618062 0x98471a827302ca 0xc40168841060e) (w 0x2234055882c84c3 0xc466d826086e7 0x34ec7d9901e84c3 0x5841b28d791392))) (q (q (w 0xb6c0da81bb12b6 0xc1c54b851301ea 0x9840b2817102e6 0x1e36018802d1082) (w 0x1bb44e78e790221 0x7244e4855f02ba 0x35408381032046 0x3ecc69d817305b6)) (q (w 0x1c3c36390028207 0x40c0bc8e79044a 0x5cc0b883651a76 0xd940b28307168a) (w 0xb4420878d02c2 0x5cc0b88031152e 0x41642d5410384c2 0x273c4c282230396)))) (q (q (q (w 0x1a747d9815d0dda 0x43477989c91a76 0xb6c6f280d501da 0x8d413381c1036a) (w 0x1e340b083650206 0x5c40b98307152e 0x2104130816515b2 0x2efa081c031005a)) (q (w 0x239c673811186f6 0x38942d78d390c1e 0x6e42968347066e 0x2eb414a81b50376) (w 0x1a7407a8e3505b6 0xc1c0b0816502e2 0x2b1456788968e1f 0x41b427b813b1132))) (q (q (w 0x264417889b0012 0x272c56c81710d3a 0x1c3c289830702c2 0x3aec0344099868e) (w 0x2409d81f11ffe 0x3bcc0b883470132 0xc1c4e5870f0a26 0x594048810315b2)) (q (w 0xc454b802d04c2 0xc649980aa805b 0x26645f883710ca 0x217c4188031114d) (w 0x1a746178b028063 0x126406e84be8207 0x205406e805884c3 0xd1c43f8219005a))))) (q (q (q (q (w 0xbfc1828e98897f 0x1e36252888a8e1f 0x2b0c74a4933902a 0xb449984bf105a) (w 0x262c3964a578432 0x11ec16c827310b6 0xd1c1aa8c5b2046 0x12fe25f8a570612)) (q (w 0x295e452812910d1 0x1462532c4a510d1 0xd6c25f4a979266 0xc0c64844bf90da) (w 0x217453c83309587 0x2d16274888c94f3 0x12944624c2f8a32 0x1f8454b4c7d904a))) (q (q (w 0x39c663e84e91923 0x2042765cd851539 0xb44994a6594ca 0x3a5443f4f258432) (w 0x3cf60b187fe9e6b 0x3ec66eb85111add 0x36142888f071135 0x20544c58a8e9e0f)) (q (w 0x3ee606e87e8951f 0x14627fdc4f71075 0x1f846174fff9f76 0x39c610c802d1ce2) (w 0xc280fcdd91ffd 0x12444640319b0a 0x147282cc85b105a 0x13a463e505b9f66)))) (q (q (q (w 0x126444d5061952e 0x3fec462506d904a 0x41868308c2e9ff7 0x56440a80dd1e69) (w 0x137c70f83cea0ef 0x114400380bd0bba 0x144c07e8fd106fa 0x3c2c2b9847b0972)) (q (w 0x2cf459f867b0a8a 0xae47be82d915ea 0xf3e34e8175055a 0x8640168511203d) (w 0x2a3c79a40318062 0xb401887930de2 0x1afa018c3570432 0x1d440428087015e))) (q (q (w 0x127c49c80ab0fd2 0x205442d882d0292 0x183404c83fb111a 0x146428d83f90742) (w 0x359c10c802d0d3a 0xeec4e888848133 0x4a419984c503aa 0x1e1c364877b10b6)) (q (w 0xc46b380990f26 0x5dc1ab820f042a 0x864016869d079e 0xb47d88ffe8063) (w 0x3c9428c40998432 0x2663f080991ace 0xd5c04c43cf86a6 0xc41e7809982ee)))))) (q (q (q (q (q (w 0xc2404c403199b6 0xb1a018c03105fe 0x147482d83f904ce 0x1c2c44240998d3a) (w 0x144426f8e631de6 0x75469c889e858f 0x217c1978bfb0396 0xa5c0a982c70a26)) (q (w 0x19ec73f8ddb0c4e 0x6ec0c982731baa 0x35416d82d902f2 0x1a7483b815d022a) (w 0xc140b98219005a 0x1b240b18d3b068a 0x58c04c87930de2 0x14446ec40998062))) (q (q (w 0x26410c802d1102 0x19ec23d8fc68133 0x41d2163c305167e 0x1e24378899d1e9a) (w 0x2d1428d43cf8f26 0x12446ea85791f66 0xb1c31a83cf185e 0x34ec04c84bd0a26)) (q (w 0x2661a2803102c6 0x1da42cd86b70c59 0x1dcc237841309be 0x57437486eb133a) (w 0x34ec79a888d01aa 0x52c0b182db1bca 0x16c40dd85710af6 0x1a74133860d0c1e)))) (q (q (q (w 0xd14018830502e6 0x1464271851d07f2 0x86401680991f62 0x2647d8816320b6) (w 0x22043f08219005a 0x407a04cc0991ce2 0x26410c802d0fc2 0x1ade44083cf8a22)) (q (w 0x1bae6b381491119 0x564385c11d1059 0x6ec16d80d50dd6 0xc1428c84911baa) (w 0xc435b80991ace 0x2674346888c8dd7 0x18d437587890ed3 0x12f46b38513058e))) (q (q (w 0xc601880990d6e 0xb41e78d851921 0xc601880990432 0x379204cd0351119) (w 0x35c444142c79efa 0x205444587fb110e 0x223481a868e879f 0x2264714868c8d6f)) (q (w 0xc443646eb9136 0x2c140bb4031897e 0x48478144bf9b16 0x2b041ff8085010e) (w 0x34ea3c4c88711fa 0x138c5b54d6782c6 0x2a2c4404d71953a 0x3ecc47a4a8b90b6))))) (q (q (q (q (w 0x356462c48f59a76 0x15f425c4e638c96 0x39c608686fd197a 0x31fc54885a113c5) (w 0x3f400387d5017a 0x397434f82d9032a 0x398a4f1c29517ca 0x162731c64b1fa2)) (q (w 0x407e47a8f2582c6 0xc46b8c4991ae1 0x416e130888106d2 0xf6c46f844d0c8d) (w 0x1f9c2b0891507fe 0x387a323cb75153a 0x29b270fc5df0b8e 0xd5c4175077803e))) (q (q (w 0x5dc44d885d0156 0xdfc3388c34a0f3 0x30d66f58c7315e6 0x197c534837d1551) (w 0x5dc1ab8167186a 0xa3483c8e490866 0x2d242958af504e6 0x37ac54b4c7392be)) (q (w 0x1b9c05387870086 0x3545e6815907f2 0x97c037805d19ea 0x5340b3813d1c06) (w 0x138426c811509c6 0x2407c8b2a8087 0x10cc0bb80430792 0x123c0148cf48087)))) (q (q (q (w 0x23c454b406f85b6 0x136408a84e302b2 0x5362a78632827b 0x150482648f19d7e) (w 0x37542a388c69657 0xb6c2a8848ea0f7 0x11f623e85588aa3 0x392483d867105a6)) (q (w 0x156621988f11656 0x13820a6c14d05ad 0x115c287413d827a 0x23c624888f502c6) (w 0x231c1c6854d1509 0xf140328aa911e2 0x15640a68ced027a 0x10cc5b6855101aa))) (q (q (w 0x86434f85eb10fe 0x562478c3690062 0x32f45944a859316 0xdec22c8af2a0f7) (w 0x250422d84d8a0fb 0x41fe6a486310b3e 0x2fa465e859f09b1 0x33d4701838f0976)) (q (w 0xb3c754848f0912 0x10cc34f8b0720fe 0x153465e84ba8b3f 0xb3c2478489071a) (w 0x41f683e8940a0ff 0x25041be845b1551 0xa5c021887e9283 0x23c45838af5051a)))))))))) (q (q (q (q (q (q (w 0xc4080905b18e6 0x167a021c21906d2 0x2cc425d459f8612 0x1224004838d00ca) (w 0xb3c5b68ea9091e 0x18b4318852b052e 0x21fc219859f1282 0xda401880430612)) (q (w 0x21fa021d05b0202 0x52c0a984db0866 0x167e0b8817306ca 0xe5437386e1118d) (w 0x4542718deb02b2 0x3bcc51d84d9027a 0x1bc06a80f901ee 0xc14370c433160e))) (q (q (w 0xc42cf804291e3 0x24aa021d05b06d2 0x167e04184030486 0x2cfc33d84ad0b01) (w 0x2354440492b8612 0x1e4c3788b3190b6 0x58c6c2851918e7 0x3546ea849111ea)) (q (w 0x376c6f5806f0b02 0x8641848af51256 0xda40188b070bbe 0x97c10980a69257) (w 0x420e1ab8166a103 0x123447181772102 0x385416d80290036 0x31cc54b48e381f2)))) (q (q (q (w 0x5dc1ab8c739b0a 0x69416d80d5210b 0x86457a828d11c6 0xc434f892b160e) (w 0x2202843c42d06d2 0x1bc43bd90691892 0x31cc54b87930f0e 0x58c1e74c499b0a)) (q (w 0x421c62482df0bbe 0x24ac58381010826 0xc482d887f0d3e 0x35ba843c04306d2) (w 0x23d45328c7d07be 0x31ce63981631f66 0xda4018806f01aa 0x361482c8a96a113))) (q (q (w 0x25c12f80a700e2 0x12ec1be840b079e 0x123c244838f1572 0x5dc1678cf519e6) (w 0xb7c17f907d0c62 0x2c1c49590872112 0x10c43f81010bbe 0xda4018869f20b6)) (q (w 0x69400183d080e3 0x180428582db07ee 0x84c10a84771b96 0x376c59f867b06ae) (w 0x1a7c5a484bf15ea 0x375212fc4370612 0xb6475f8b550a92 0x152416d43cf8612))))) (q (q (q (q (w 0x376c59f867b08ee 0x1a7c12f85eb079e 0x30d40b3425f8612 0x362c25f862d06ae) (w 0xc2434f81011692 0x37542a38486879f 0x12fc338847c897f 0x5341698b2b0c5a)) (q (w 0x97c1e785eb0aa2 0x217a12fc69f0612 0x1ba443588291f5a 0x1df21e7d0691d3e) (w 0x216c03488810776 0x36140a083cf00fa 0x5dc1ab82130412 0x69400482db01aa))) (q (q (w 0x2bd4139828d11c6 0x10b421b84130432 0x229c6b78fce879f 0x404624447da0c2) (w 0x153c8358dfe897f 0xa3478c454785ae 0x97c20984bf0a8e 0x1c410c905b10fe)) (q (w 0xda4018869f0086 0xbfc1ab8e928a8f 0x238e83a88a68efb 0x104c25f877d0a8d) (w 0xc482d887f04be 0x10c038821906d2 0xf3c17f8f188a8f 0x40420984bf0a8e)))) (q (q (q (w 0x416c43f807104be 0x8641b480310086 0x3541469084879f 0x97c0808551029a) (w 0x10c82d887f00e2 0xc434f83cf0432 0x116424344bf86d2 0x3524318854d0cbe)) (q (w 0x40425f82ff20fe 0x21fc038825f0d3e 0xda4018804320b6 0x2bca25fc3cf0432) (w 0x14ac594837b197a 0x1c412f83cf097e 0x416c021887f0432 0x11f2038c3690062))) (q (q (w 0x2a2a12fcd3b11e6 0xf3e080888d1266 0x27ec248816311e9 0xc45a48c731d86) (w 0x65416d80d506d2 0x362c31944bf860a 0x242c248847711ea 0x1a7c182817115fe)) (q (w 0x151e06a83690062 0x1df66ed8b55167d 0x23d413385790391 0xe5401f84870922) (w 0x151c169877d1bd6 0xda401880d501f2 0x376c33d4547860a 0xb6c03781bb0efb)))))) (q (q (q (q (w 0x27ec0b1854705b2 0x12fc18283690062 0x151e0b189fa897f 0x97e25f80d504be) (w 0x257c1e583e91d39 0x89c0e580691cf2 0x11f43c98711044a 0x5440a58d3b0122)) (q (w 0x2410c89fb0a8e 0x5e40dd8193036a 0x97c16c82db052e 0x12fc18283690062) (w 0x416c080887f00e2 0x4a445340438086 0x167c404407190d6 0x31f425288d3116e))) (q (q (w 0x1fa46b6425f94ca 0x2b7453944bf94ca 0x2a443c985a10de2 0x35424884770a32) (w 0x1bc456e459f8d3e 0x2a5c0048793158a 0xd146c2859f1baa 0x278c47881bb01ee)) (q (w 0x39745f28b07188a 0xd0c70782d901aa 0x10cc5aa459f852a 0x14ac6ea8a9113c6) (w 0x6540dd8e3905b2 0xd0466d830515fe 0x86402182950b3e 0x10e08083690062)))) (q (q (w 0xa7a2cfc35302cd 0xc45a445a1855a 0x420c0bb48f186d2 0x35479281010b3e) (w 0x97e080825e91e7 0x24ae1848e231cfd 0x86462880050b41 0x3da42a4869e8b43)) (w 0xb6416d892b0b42 0x16861b480310612 0x1bc442d8ea71101 0x278e080847d0f26)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(22,14966702233),(24,1004403330808021039),(25,139104932995265),(29,954875282531164297),(32,1049431081818857606),(33,76171292622636802835341337),(35,576511335945920571),(36,874024357973806524243017670672),(44,102265051414550),(53,9150404801458388541468),(55,69521425950599285541626006),(56,1135026965348057115),(72,11678122127),(73,1657386792527913033),(76,138554573144173),(77,7895855050621090185245),(85,68723436568605),(100,75264524642109965081100456),(101,1071953479478657070),(104,9335146994218279608473),(111,9187577560622870315190),(129,75264192600716641060970665),(133,63475431626800710542344339),(134,1139547611231748280),(136,534855084150508445653022220424),(139,224852074258438),(140,1841985993033531402),(152,8966117539901095518355),(158,614085362949156999536569221142),(160,119859250954395),(161,3383607),(163,4612104892778641981480),(164,10589552595780158595164),(166,73451062125702930522103986),(183,222104838832168),(189,11437526291494759424041),(191,13208413748962376736809),(192,9187451442788792991913),(197,747804643539490373091471999016),(214,891425031574052344718489616454),(237,67963150245879735727764341935806201900),(250,119857236893723),(256,5760432135305891093627553429299226),(258,34456525915544701768908806),(259,98967926169768),(303,5111781310923889586304005343404057),(304,70374851797017),(305,9187564047073665196177),(310,7084382987553988771984),(322,34456378341592113233592338),(323,1135043460169924701),(328,1099011913835520147),(338,921139219441970303187357958226),(339,130845172359183),(343,134702188167317),(355,1089973376754573478),(373,767614100285683728870908674075),(392,12081045672),(393,1121529912375124149),(401,1116998273120780440),(402,216198623455821838),(441,138548934565938),(443,220457719136328),(453,103375185313602399407587400),(466,127243279833567804797796360),(475,138555109376087),(480,3911052058430999183366),(487,76171477202669179882381334),(491,1630361895557636173),(495,562999986569568278),(497,170982648586296),(504,1139543212648317098),(519,16107839632),(520,117112015749264),(522,6936839127603273488371326264623110),(527,3473536),(531,34457559077345613054541842),(541,16175194158),(549,70376328200209),(551,139100301885597),(574,12987642871351694524544),(595,36271058496239748084465688),(597,1441220608355999797),(601,136903761952921),(607,86447346525261848728248342),(614,76473708662090184122540187),(634,224306613780509),(642,114852565094406983399596124),(643,139103053611165),(645,138553297944732),(646,50583440990256),(675,1135013221453078673),(680,591805162435817274344616681622),(684,41377150586144356225180814489798762647),(705,74962293209714411527602344),(706,74962256325246109491724454),(716,9335174031210683580598),(719,106115020030096),(720,5111783787406918433879270116818991),(734,13577380167729594302541),(737,33853944816841031007174696),(744,8781708637711677890730),(748,9335151511563212128460),(762,4722911480552870125624),(769,75264524642108318028071063),(773,8892402627796626964589),(782,1139547611365736648),(796,113643749955256794804297784),(803,38690201565196648218157144),(804,921139219441970303187357696050),(813,71937949244090909535092874),(819,15200662114419358572592),(823,13023977838920633810992),(831,1121523865061097589),(845,3539072),(858,213856219643910),(859,14020660535082456449116),(860,218254266155014),(861,213308745809960),(862,222652312666118),(863,224851335921670),(864,224853617901608),(865,3449143),(866,3023169),(867,3514655),(868,3547451),(869,4722659249284775821338),(871,7674638246272312606736),(872,3186959),(874,828762948696744074),(875,4612194984014522097681),(876,3186967),(877,27202970889757340920266758),(879,124523971651310819905904669),(880,4929207432609283672639675867267200),(881,3514653),(882,138555109671094),(883,3383583),(885,940910601334199779887437021270),(887,102265051414542),(888,3547423),(889,963872585308356635),(890,79173427519510),(891,220455571390504),(892,216059672625224),(893,3187043),(894,1139547611231617208),(896,3186987),(899,8781690611767021273263),(900,3383599),(901,10469728283),(902,211692274780913678),(903,139101174440119),(904,3547439),(905,3186995),(908,207996898847108949220239237138),(909,544999332492353592),(910,576510785451433998),(912,3547447),(914,1121496924475826326),(917,106114953126063),(918,70372704010266),(919,117659959230487),(920,1288149350664855566),(922,14020102025499160502364),(923,1441220604597829680),(929,38689795660247138023440432),(930,3187015),(931,3099395317538511470598),(932,3219787),(933,218258695880776),(934,3252563),(935,222656742391880),(936,224306009833544),(937,3285323),(938,3173218324833016274950),(940,3285329),(941,3318099),(943,8389353560),(946,8389353552),(947,3187027),(948,1878139591669481564),(950,1414180314733232157),(952,3383639),(953,3449175),(954,3514711),(955,16912179280),(956,70371898474513),(957,3383643),(958,9187523499831867146419),(959,3514715),(960,37480131907821365445066780),(962,837771247530205330),(964,594249909095315097812084318230),(965,1135039062459736208),(966,16643727385),(967,3023201),(968,70377133736044),(970,126455515504777),(971,4206317070396749398031),(973,3449191),(974,3481959),(981,3416427),(982,3481963),(985,37480832969660159670714408),(986,9003105606939157643476),(988,563012083009781840),(989,623996742240588306150480822446),(990,1099011914909311159),(991,8590467128),(992,3416435),(993,3449203),(996,3506241),(998,8892402621749313249456),(1000,4722911482202406191160),(1001,7261402250730260869058943500255270),(1002,1035943925054292115),(1003,1053958323832209555),(1005,70377133670492),(1006,238052857880624),(1008,2891904),(1009,20871036942),(1010,576529479565672540),(1011,3440768),(1012,157234122432534),(1013,576509136654090262),(1014,4722875449006535221296),(1017,9298240007917839073450),(1020,14832836817),(1031,1116992773347090489),(1055,1612398074985767010),(1057,576496489585623057),(1061,1572993),(1123,1094495120471548102),(1124,1360113478899417105),(1125,2629919),(1126,21542158358),(1127,1117019161626460249),(1128,157788509052976),(1129,1117024659184681049),(1130,157236270161942),(1131,10552654622728702066710),(1132,3547457),(1133,1589841041568497712),(1134,4722659247634971279374),(1135,3449209),(1136,3088705),(1137,10552672637127211581454),(1138,1094503917571219657),(1139,119311441690777),(1140,4464621029225822355481),(1141,4722911482202137690168),(1142,13872496542763753201752),(1143,1035947773545725979),(1144,8892371081157080514607),(1145,7121280974351689056281),(1146,8855085744101576269846),(1147,3506304),(1148,2842752),(1149,2351232),(1150,8590114830),(1151,3383424),(1152,576527279736946744),(1153,576509136183967766),(1154,8590655568),(1155,3383611),(1156,1080990364070625361),(1157,9187573042176412975271),(1158,3099395317540793450536),(1159,576527280542253112),(1160,4722884455657577693222),(1161,824256599686439062),(1162,544999334170386520),(1163,100617260548153),(1164,74962256325246109491986630),(1165,8966117539901095993546),(1166,119311240405195),(1167,71334740879533037279838348),(1168,29058351118),(1169,1058448728514674830),(1170,11142297321521979711530),(1171,828762948495417479),(1172,76473524293741835720483018),(1173,76171514204269011489185942),(1174,11806492730053185962031),(1175,1080983767806247005),(1176,73148867505710934919086127),(1177,16644243545),(1178,193521630511121),(1179,8191322754810400415879),(1180,157236270161934),(1181,11142315338119512449038),(1182,1094477525801844870),(1183,11437526296992653131814),(1184,623996742240606326048964624569),(1185,109962371203209),(1186,7933005284633293947047),(1187,126457864577158),(1188,8892402629997260824749),(1189,1062978716488294539),(1190,1085496714558021771),(1191,8523395679932774670486),(1192,157233853964302),(1193,837771247731761298),(1194,2629947),(1195,1139543212648366288),(1196,38688024556625686398550030),(1197,1121523864993988761),(1198,1139547611231568050),(1199,16175161566),(1200,576496489652731918),(1201,864759302471499804),(1202,3121505),(1203,1121530463808848073),(1204,3514721),(1205,66526628028441),(1206,562999986569617456),(1207,3121473),(1208,120407060603014),(1209,4722780864069048614938),(1210,190769227186202),(1211,3416379),(1212,2580767),(1213,707150362641645626),(1214,102814874558598),(1215,4612208486017445404701),(1216,8781690611216795689130),(1217,8966117539351138853014),(1218,3481903),(1219,3210026233591258021926),(1220,126042102344548467646095419),(1221,12483526683),(1222,8590467120),(1223,576486593645559822),(1224,4722830383871055749134),(1225,8781442908839042203787),(1226,1040432131183337622),(1227,139103053766856),(1228,1117010367546597430),(1229,2892119),(1230,3416445),(1231,1121530462063755417),(1232,8966189605742276354218),(1233,213310893555784),(1234,8590688336),(1235,842269349062525062),(1236,8191340775807120490643),(1237,8781708627814328426662),(1238,1062978718233223343),(1239,1139547611231699122),(1240,1094504467595583658),(1241,3416411),(1242,15503966383),(1243,1139547611231748312),(1244,16644571265),(1245,1085494517078286505),(1246,1040432130981970062),(1247,8781492448434473517195),(1248,13208413754460270542886),(1249,72846562326922064265871494),(1250,74962293218737005958398120),(1251,1035930179346415643),(1252,16644964481),(1253,842274297670213779),(1254,1085498366644265136),(1255,3481969),(1256,130857655943341),(1257,1135039063399211180),(1258,37783101309053561691562010),(1259,76171219038350535755694252),(1260,1116998273120780461),(1261,576519580135342127),(1262,563013731270271032),(1263,8486484158686758821927),(1264,19646963250823611354791942),(1265,623996741244265930399473328153),(1266,16040878255),(1267,1918659564040838266886),(1268,32340684347767820887670790),(1269,1693419988129865753),(1270,11142315338119445266446),(1271,9150639008432972570679),(1272,13651153631026661179442),(1273,71939720181062681064751242),(1274,1135028616293875868),(1275,1116998270905163831),(1276,4722659249284238884890),(1277,138550948733084),(1278,13208332681418425950255),(1279,3121467),(1280,209460924923930),(1281,1071985919098314891),(1282,8892402629995381784720),(1283,1071985919098216587),(1284,6789226048228889583633),(1285,8633913996085943459883),(1286,111834973357709642949214290),(1287,1071952929722843179),(1288,1071952928111419431),(1289,1139544862318485724),(1290,9335052420824927125704),(1291,8191340775256492564627),(1292,8191345281055680061587),(1293,130853629173902),(1294,9335169527061367455956),(1295,1414193508872806426),(1296,1103514963975757970),(1297,13355960682153647882282),(1298,8006792252681929171110),(1299,1589829496293703727),(1300,1085497268072161446),(1301,13577668391508340703279),(1302,1085498367650955313),(1303,179771359182854),(1304,138546586230899),(1305,7416487435123968778406),(1306,1711436585461702748),(1307,102816283836459),(1308,1085496717980688557),(1309,1094495120404332698),(1310,13577366650333239574576),(1311,69519986937908557633470598),(1312,999917328870465671),(1313,8191349782456284315798),(1314,999917328870744214),(1315,999919527894032538),(1316,74962293218737005958660296),(1317,134704738697353),(1318,8191340776356541169818),(1319,100615380688935),(1320,1116998273120706712),(1321,121510196502728),(1322,9298280542513911234761),(1323,1117012566838542363),(1324,8634112159971199967296),(1325,61484137663793644405439341881795108962),(1326,7084382990303103352984),(1327,9187577558973267247304),(1328,1035929630799093894),(1329,8486326530506415587462),(1330,1116994972370542650),(1331,17833685210871661313736710),(1332,16645005533),(1333,69955552220664109067963232467118645286),(1334,1094477526070509718),(1335,136905573081145),(1336,7261870236196289693586831184281622),(1337,1094477526070542490),(1338,1085497268139327537),(1339,139104060383445),(1340,94908720584037112887296050),(1341,1121530462131003561),(1342,6490688022392029055048647350485021),(1343,119311374540951),(1344,9335110969269954388122),(1345,133605831188693),(1346,157242646298646),(1347,1121530462063894697),(1348,136905573990569),(1350,576510785988304918),(1351,1288131758479573079),(1352,1094498968359362743),(1353,828762948898046099),(1354,1558314196654440474),(1355,1585403418477854812),(1356,32438948675598),(1357,563016481593032760),(1358,8590688344),(1359,576511335945879578),(1360,68725584314442),(1361,8195009592078595304595239553302568),(1362,1099011915513651410),(1363,157783878352922),(1364,8634076146574324023500),(1365,391843957598208014),(1366,15906275496),(1367,175930249584696),(1368,7505387856700126030729720984199195),(1369,13873055053439984148568),(1370,8892402629997260972201),(1371,13356005721448725102666),(1372,109412682498185),(1373,9187564047074940551344),(1374,9335124487216131956941),(1375,8929066404873044705419),(1376,8590147606),(1377,1139547609419407541),(1378,8966176068551893532811),(1379,14832107608),(1380,1035925232752582790),(1381,3408000),(1382,70372703944730),(1383,68727597850716),(1384,70374851567638),(1385,9597616150),(1386,70377133506589),(1387,69519986937908556828139654),(1388,100616656593031),(1389,70376328011793),(1391,172627285393437),(1392,8120926288),(1393,576509136654090295),(1394,601710798849949524908637053062),(1395,56221766037669437796352171),(1396,576493191252230170),(1397,8781474434036165386382),(1398,576491542320398358),(1399,999917878962176135),(1400,1121530462130856089),(1401,8486502191785355919560),(1402,8486331036855090659496),(1403,157236001693722),(1404,13208413754460270772294),(1405,824256049930616982),(1406,1896063827473743894),(1407,869295345343209638),(1408,950360688727310483),(1409,9187550532427432263849),(1410,1121529913046130869),(1411,15772475614),(1412,11806492703664302792721),(1413,1396163716999209010),(1414,8781695141208057888968),(1415,1080966175620202523),(1416,1121530463808970968),(1417,1139547611231781084),(1418,11585037213481465954351),(1419,616567590035877197583085789335),(1420,9187550532425552830630),(1421,14832836736),(1422,1080992019110232231),(1423,623997044361407791257462669479),(1424,1121529911972389045),(1425,1558296054712582203),(1426,614085362801592058547415859383),(1427,8670969634721743126733),(1428,9298276039463033012434),(1430,544999333566283856),(1431,8892389112049741201553),(1432,157244794028054),(1433,8191340772507713495179),(1434,8781713157805590659276),(1435,98417969029258),(1436,1121528814205984976),(1437,1612380482799722594),(1438,101167352135815),(1439,1121530462130938039),(1440,193519952724033),(1441,8389140528),(1442,16912195675),(1443,133605831123122),(1444,16175128798),(1445,76171219038350535755956428),(1446,224855966539786),(1447,1842129483595890698),(1448,9187573055923462799573),(1449,70373106712624),(1450,119861331779735),(1451,195164521971718),(1452,100615582834774),(1453,36574175471422335386771481),(1454,1032515441575166157706788298778),(1455,134156726722611),(1456,100615380738099),(1457,118209782145162),(1458,828762948696940713),(1459,999920078253408339),(1460,999920078252826651),(1461,67103500542363044443512857),(1462,8523395679382683443335),(1463,70377133736028),(1464,1360178899841269774),(1465,12013895848),(1466,8120893520),(1467,10134487066),(1468,1121530463204548777),(1469,1085496717980573866),(1470,8781442908838840983698),(1471,11585384041230308163607),(1472,1666466560019808338),(1473,37783101318056363772248104),(1474,1666430276203339874),(1475,3763460089243790032902),(1476,76473745650166570851860680),(1477,9335174027361318961352),(1478,999917878961684563),(1479,114857140314786375599358009),(1480,1558314196654506013),(1481,999917328870326343),(1482,999917328870269063),(1483,8781713157805590683853),(1484,8966180598543021744346),(1485,73148203422957272563351750),(1486,1085494518957662409),(1487,9187550532427432255689),(1488,1085498367919333575),(1489,1085498367919333552),(1490,1071985919098462378),(1491,17531121683048928624328710),(1492,1139544311555875029),(1493,1139544311555612853),(1494,1040432130579177622),(1495,6937420966373134871370592548429897),(1496,916177787583101432530488442964),(1497,1085496717980950733),(1498,19194372122),(1499,15973703895),(1500,8966104026352293486731),(1501,8670969634721742938251),(1502,8670960626972128403595),(1503,534855084556336815274632355976),(1504,1071983720075436198),(1505,76473192009122789901680778),(1506,1585337445967921181),(1507,562985691509047338),(1508,8929066404872709161106),(1509,76473450479736795956920521),(1510,576511335207223318),(1511,1139543212648243401),(1512,73148203431966121018425546),(1513,576529479901085761),(1514,73148535482366097423524041),(1515,9298244509318174605513),(1516,999917878961135639),(1517,1666466566462398514),(1518,1666447872617250931),(1519,10134487054),(1520,9335169527061703000269),(1521,70730351792736861997449354),(1522,1094477526137757862),(1523,175934276632641),(1524,121510733349021),(1525,32038452888361113923944458),(1526,589329584920792334981152489639),(1527,1139544862318362829),(1528,8929061901822569136274),(1529,136905573728345),(1530,136905372786861),(1531,1441253594174595120),(1532,132505379938449),(1533,136903762043084),(1534,5132034008455146133830219586699419),(1535,8781695141208057913558),(1536,76171514204260216671240372),(1537,1139541013624946888),(1538,1121523865061171353),(1539,576949881964397217394233630870),(1540,968379485283123351),(1541,626472924366146514227314466984),(1542,162179173138438),(1543,1099011913835569335),(1544,7674638247921580048399),(1545,1090000867967975594),(1546,576524531696156754),(1547,4722888963655520280658),(1548,842273746773524627),(1549,94911229206121492787732506),(1550,1121529912375042229),(1551,972895730300797011),(1552,16443654365),(1553,10402922518),(1554,1121523865061089449),(1555,1121523315305275561),(1556,9187564047075276161193),(1557,9335174030111171870889),(1558,1085498367650693201),(1559,1585405615890194520),(1560,1094498968963309715),(1561,9335174031210750632136),(1563,157233853972505),(1564,1067475172176052429),(1565,9335174031209609765079),(1566,76473745663681218024734920),(1567,1121529911972421813),(1568,1080992568866226350),(1569,76473745663681217957617864),(1570,73450729886136926427529384),(1571,9187573052624927908041),(1573,819738705199775883),(1574,623997044324505297010300420268),(1575,9335174029561080512725),(1577,1121523865060548665),(1578,1842129483596013582),(1579,8191340768109532520602),(1580,139101174333608),(1581,16980123816),(1582,995415378108162204),(1583,1842034374364004401),(1584,93696068076206599713513494),(1585,157236001693710),(1586,777460801234050365134383431720),(1587,36272091640008665385730100),(1588,121510599155912),(1589,576510785049026589),(1590,8966176086144348250251),(1591,8966117537701804040339),(1592,1121529913046376658),(1594,1139543212648243404),(1595,8892402627796627038377),(1596,1288079527045980215),(1597,102266796662930),(1598,1135043455740772441),(1599,1094477525197996179),(1600,1089990971155439762),(1601,74962256325246109492125894),(1602,1121523315305160857),(1603,1121530463137489065),(1604,8892402629997260775591),(1605,12618090910408166268950),(1606,12618090910408166268998),(1607,869297544702091432),(1608,136349643440220),(1609,9187577554022981533865),(1610,9335174031760506552529),(1611,1950089428668301334),(1612,1121523865061171369),(1613,1135041812513890484),(1614,76171514204269013099806900),(1615,4722875446808048959536),(1616,12765561280206010277917),(1617,8191327264457341853834),(1618,842273192118280246),(1619,819738703186042934),(1620,1058448728716075162),(1621,138548935131224),(1622,224854087524358),(1623,111225640025577860217970735),(1624,623997044324505275569823645865),(1625,1747432393037717551),(1626,222657211752454),(1627,409875948964806685),(1628,1819489987075645487),(1629,102816485294234),(1630,133605831155925),(1631,8781442908838572466311),(1632,4612095889978306191377),(1633,1094503917571219669),(1634,8892402596458196713614),(1635,981904030141407378),(1636,188572150399041),(1637,3911052058430999224326),(1638,837755298705260571),(1639,8781695141208057569449),(1640,8670987650769452613770),(1641,1049465169229701263),(1642,1121529913046163637),(1643,1040428282691272873),(1644,106115422847144),(1645,12953542824),(1646,1085498367919390893),(1647,157236269916174),(1648,9335052420824927109274),(1649,98414881103898),(1650,9150670557827942441133),(1651,114912589840528),(1652,1135012671227568284),(1653,599230082440861471039386992786),(1654,98416425255046),(1655,8966135548799832473746),(1656,14020102025498824892461),(1658,8486502191235264069766),(1659,69521425968616430548181126),(1660,1094498968963571890),(1661,1094498968963571893),(1662,73450582456316567458594962),(1663,1697181528371671154694),(1664,16175055023),(1665,1040432681274695830),(1666,8892402627794479456427),(1667,71939609680754869359984774),(1668,589329282504820461436558229638),(1669,1135039063399309484),(1670,1040449725651321031),(1671,599232499111764944048062873734),(1672,31131758528153741401669642),(1673,37783101309035418944249882),(1674,157240632500238),(1675,1878064824006098994),(1676,576487143736950822),(1677,11437499272096421175334),(1678,7342781988398347997290846757937250),(1679,1049460773398061206),(1680,7674638245172531814415),(1681,55012618834602977764950150),(1682,1071983720074961031),(1683,1139547611231699154),(1684,4908892835657731691631724427624587),(1685,9187564047074940698790),(1686,1414162722278776874),(1687,8634058074443668545626),(1688,14020102025498824941675),(1689,13651113095330943262770),(1690,9335174031210079281335),(1691,139100771745960),(1692,1071985919098724522),(1693,9664061455),(1694,1121515618656845980),(1695,842267148361449518),(1696,1540279456911474743),(1697,70372435369998),(1698,842272098110234792),(1699,824256600088977543),(1701,1085464278964977830),(1702,102816283992218),(1703,1116998273120755879),(1704,8781690634858845749382),(1705,8966189605742343676070),(1706,1071958427885191337),(1707,995415378779332754),(1708,139104597278893),(1709,9335169526511208620205),(1710,9335124487216131694765),(1711,1139539913509036205),(1712,15772401839),(1713,833262149740863630),(1714,16106790929),(1715,106113408557071),(1716,67103315980378056556748938),(1717,1099011915781652655),(1719,1117012564556595289),(1720,999919522390138905),(1721,1085494518353567920),(1722,833266548525547670),(1723,837755298839748666),(1724,1139543212648366256),(1725,73450730043779953600913542),(1726,8634076146023963771018),(1727,968374537145409671),(1728,8670987648018593210506),(1729,1058473471284658342),(1730,138553096110173),(1731,138554706436213),(1732,8929278042715825545322),(1733,16175194339),(1734,8486321992267675230262),(1735,8966104026349072146571),(1736,8781483441785578791054),(1737,8781708649256550097071),(1738,8781708627814932406441),(1739,67103352950441142543122578),(1740,8781442908838773792903),(1741,788210208870621318),(1742,96217066512527),(1743,6494042137350181625991),(1744,788223404620783751),(1745,1085473075192242328),(1746,1004399485672153223),(1747,71939314343690258917744806),(1748,1085496717980590253),(1749,9187577558973266985127),(1750,1711436585663078508),(1751,8670969634721742692491),(1752,1067475718978773158),(1753,589330187723269991831885406374),(1754,8781704123665549222057),(1755,111225898316026438285582384),(1756,21475369016),(1757,1139543212648267957),(1758,1121528814205984944),(1759,914332989407846546),(1760,6174736449),(1761,8228225256203448934566),(1762,1121530463204679849),(1763,1414189110826254383),(1764,8191345281055680061597),(1766,13355929156955920621615),(1767,616566079173800141666003640499),(1768,16913465473),(1769,35737819283481),(1770,1121523865061171383),(1771,136353804386393),(1772,14362542169),(1773,134704335896755),(1774,1103483076057931942),(1775,9039854957905986379926),(1776,8597218688323234226386),(1777,1071953480082833547),(1778,8929061902373466046630),(1779,1071984816164249742),(1780,76171514199768713148104873),(1781,9187478466036227449016),(1782,1044952773643403353),(1783,8634098642579275219111),(1784,9298158927726081425501),(1785,819740898048262171),(1786,576523980329312285),(1787,119311374590104),(1788,175930249584688),(1789,4722929499351238279256),(1790,68727597858924),(1791,9298276039463032750258),(1792,73146875099735434166681735),(1793,102265051635847),(1794,999919524135018579),(1795,13208386729564038815782),(1796,71939831077705953421156518),(1797,76169411027718040785748122),(1798,119860794843274),(1800,599232499111751435999570624679),(1801,69521425955105635021537414),(1802,101167351849095),(1803,75264635363083714307678375),(1804,75264635363083714307678358),(1805,8781442908837834277003),(1806,9298276032309361516649),(1807,76473450479738993033724076),(1808,9003105614086855344295),(1809,9187523484988258820246),(1810,76171182144862937689718954),(1811,9150675058121249792105),(1812,9298249001915302977622),(1813,981870491076845706),(1814,8892389086209204658342),(1815,1049431082355728518),(1816,1067447680156934282),(1817,6789226075725204103318),(1818,968375087236792473),(1819,76171477315281164759933111),(1821,73450729886136926427553966),(1822,842273747646120104),(1823,1135041812513841332),(1824,9298249016208954138736),(1825,9150566931049000927325),(1826,113643749955257346237980728),(1827,1094498966211616915),(1828,1099011914909573335),(1829,8966117539351138852999),(1830,1094498968963571829),(1831,8670969634171383144587),(1832,14314966166514163875880),(1833,1085463728873414798),(1834,6899906535768945041562),(1835,71939757079054428111249543),(1836,842270998262898835),(1837,842274297670353043),(1838,1094477526137757831),(1839,6899911046515666509959),(1840,34155253799430815851380785),(1841,626472924476754926023403176088),(1842,9298262511619103187123),(1843,8781492450084345192587),(1844,8781474434036232470663),(1845,1071952930192801931),(1846,1058470170803429546),(1847,76171182144862937689759914),(1848,626472924476808980763803721880),(1849,968375087236792467),(1850,1040432681274720431),(1851,8523238036351483216022),(1853,1135026965750349888),(1854,73448811159008440918695962),(1855,623997044361371742119478616244),(1856,5111783787408689352836095596200105),(1857,71939166783244619765596315),(1858,9298280542513306992820),(1859,11437499272096421175318),(1860,1121498024323219628),(1861,136901614297260),(1862,1094498966815826101),(1863,1094495120404078731),(1864,824254950418882710),(1866,14967038042),(1867,8892199934474763706503),(1868,139101174399144),(1869,126456051392551),(1872,70730204065627240038522894),(1873,8486186851289478258711),(1874,9150620988537844391975),(1876,1094495120403939478),(1877,1094502817254269129),(1878,1094495120404390089),(1879,1094502817254269082),(1880,28455182449),(1881,1396163716999208998),(1882,8781447412438468468878),(1883,1441222257086570543),(1884,1441222253865263129),(1885,1135039063398908045),(1886,1819518574713471015),(1887,1121502422369714342),(1888,118207768879242),(1889,1121523315305357481),(1890,623997044324505296460544606380),(1891,222654258888719),(1892,4722659247634904170513),(1893,1135026963334824024),(1894,747786514375139103323181146126),(1895,109412398870107956040917039),(1896,576527277119430704),(1897,136901614207129),(1898,1076485117055426698),(1899,8744797145060078903469),(1900,157233317101585),(1901,222659493994568),(1902,175929981149209),(1903,601710797078850408706309669009),(1904,297140974715081595626671513649),(1905,747805852612901954708832616486),(1906,98967926202513),(1907,224308761436232),(1908,8781708649257690808459),(1909,1040432681274515591),(1910,6863017558368784269427),(1911,614090803816416128956676489358),(1912,36573105438660073663946796),(1913,1058466322579603590),(1914,824257699600760999),(1915,16980074664),(1916,8781708621766947094667),(1917,8781708649254805168267),(1918,1914089222441812010),(1919,1585335795895197713),(1920,8523413698179507732623),(1921,4612104892776360001542),(1922,37783396483989686670753832),(1923,1135029712113606742),(1924,213858971246598),(1925,1121530463808970936),(1926,5111783787106347402141972267663531),(1927,1085466478122492072),(1928,8892402629446632841386),(1929,74962293218737005958660295),(1930,8966135553199758000274),(1931,7708172342585058639872490431930394),(1933,1071953480082833423),(1934,4827792911429812183138106617438374),(1935,792729753094307879),(1936,12953387165),(1937,70377133441053),(1939,213858702778378),(1940,16979919005),(1941,57491423240200901257642513571950837778),(1942,12416188481),(1943,34155253821948813988233265),(1944,76473450493255291823153328),(1945,74961296707188076745490488),(1946,14966014038),(1947,576523978181894170),(1948,13872496542763753201720),(1949,70376328232977),(1950,981890832175677456),(1951,68727060570159),(1952,891425031574052344718489354278),(1953,8892402621749917253808),(1954,238050374803470),(1955,69521204589670402100478086),(1956,2176950012070290743302),(1957,8276109519629990815796426610901030),(1958,1711438235534524507),(1959,950361788171845811),(1960,12765556771654822125579),(1961,1085497268340654256),(1962,1139543212648169648),(1963,1918673077040220094479),(1964,70730056230427389671653423),(1965,1089998668676251814),(1966,1121528814004240556),(1967,532536),(1968,73451025250240728497700998),(1969,37782363281649782474809391),(1970,8781713157803979694253),(1971,132503232192657),(1972,623997044361407791257462661287),(1973,13651108587333000773682),(1974,626472924403067052012930293960),(1975,824242854582894726),(1976,1612380482799722566),(1977,7583834159),(1978,1121523314298642585),(1979,576519582752784426),(1980,4722884455657577725994),(1981,1010267275345448851108805279782),(1982,12282405030),(1983,8892402629994106716329),(1984,2398310943704054120463),(1985,999920078253867165),(1986,73146875104243433854066857),(1987,626472924550667999259517182118),(1988,8929061902373466046503),(1989,6899906536868456636566),(1990,157242377297934),(1991,16643727447),(1992,70373106638865),(1993,1135026963334824016),(1994,71939314343690258917744775),(1995,824242854582960266),(1996,102815881297948),(1997,11879317569),(1998,6899906535768945041547),(1999,235851083079706),(2000,102816418168989),(2001,76169411027719690120429724),(2002,12987642871347533578327),(2003,1099011912292032595),(2004,194069641224206),(2005,1121530459982921820),(2007,12214525975),(2008,1117015313335664729),(2009,16107307089),(2010,12617969311015109836819),(2011,2064513),(2012,1288077326143430681),(2013,16912711773),(2014,136343804387383),(2015,623997044324505298112966164652),(2016,16443080872),(2017,134705812177063),(2018,9298262516566905512115),(2019,1049439880529387670),(2020,576496490189807633),(2021,106114953125934),(2022,14630756445),(2024,9187577548526832779416),(2025,70377133736027),(2026,8781438404139701903502),(2027,8781492448434943303822),(2028,8781474434036165427342),(2029,1139547609419391129),(2030,76473745663672971553325268),(2031,73148535320217816925634729),(2032,9335174031209408135340),(2033,200662080110598),(2034,3099395317540994605066),(2035,576519580135317530),(2036,73148055830957293189120047),(2037,73148645865543478868140079),(2038,576527278864523293),(2039,1117015316020772951),(2040,562999985562935343),(2041,9150404794861318774800),(2042,8892402614602017669289),(2043,131951060058200),(2044,131951060058204),(2045,1135043456009175133),(2046,8781713157805120503947),(2047,1585405617769545816),(2048,1135026962529230864),(2049,157242646298638),(2050,1139525066746101866),(2051,76473450479737343095160976),(2052,100616455241785),(2053,129359785358014605865205775),(2054,1121528813870317752),(2055,981902378725490711),(2056,70374851715098),(2057,69520134538887693346373800),(2058,119857237680263),(2059,6899906534668695126150),(2060,986391133134340230),(2061,120409073868934),(2062,134702188298408),(2063,72542670457830107710349334),(2064,1121528812863299737),(2065,626472923480504640305651679401),(2066,28110882991803498058055720),(2067,4665494015986939928317479913848982),(2068,1094492919233421465),(2069,544997681681326127),(2070,623997043402050974995499638963),(2071,1040455773703315625),(2072,1121529912375025817),(2073,1135033556780425307),(2074,131957099831405),(2075,136351656190009),(2076,1121530463137374361),(2077,532528),(2078,1135035763588415581),(2079,8707921672963121168558),(2080,9003105606937009922230),(2081,9003105606937009897652),(2082,626472924366146531820909822121),(2083,1396214294466838550),(2084,990912328102002771),(2085,284752506234715910802440798214),(2086,9187573050975391776947),(2087,864776896603971648),(2088,1558304301049856011),(2089,128105185681579),(2090,108203104088588605979025455),(2091,157234122432526),(2093,7121267441558278758425),(2094,1966209),(2095,1121523864994062489),(2097,157244525559822),(2098,7626800101776696917023053826572344),(2099,2031745),(2100,1288149352678916110),(2101,133605830860978),(2102,1135024764043100249),(2103,16913399937),(2104,11142887365091176865806),(2105,8855491099955487432747),(2107,8965959893569615552647),(2108,623986464452462022159904718898),(2109,9298276039463033053394),(2112,7674714824508743729288),(2113,106114483159184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570664,get4 s2570664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a2e1b4803112bd 0x35f256ec2ad05b1 0x41e400384350186 0xc44f18add053e) (w 0x9cc82d85a106d2 0x10c54588f305b2 0x15442a5860893c7 0x31c10a81a5091e)) (q (w 0xa7c83c8365000a 0x278c1358163055a 0x86416c82db04e6 0x10c47983690062) (w 0x2a6c44b426ba0b6 0x278e44d88991bae 0x140638b4919e9 0x222a545cbf105ba))) (q (q (w 0x124444688891536 0x23c40d28029091a 0x9ac16f89e31516 0x16841b480310432) (w 0x40482d804311e6 0x2314055883a84d7 0x33d44f140ab90d2 0x1406382df160e)) (q (w 0xc45f882db05ba 0x10c47985a106d2 0x42024f1c10120b6 0x12ec1be81770816) (w 0x123c2448ab9128a 0xa7c00380c7012a 0xc4583409585b2 0x38a448a494586d2)))) (q (q (q (w 0x22646eb88951122 0x22fc54d88ba9517 0x58c1b9885a9573 0xbfc2cf82d904e6) (w 0x3fec024883a86e7 0x2232024c869118a 0x3ffc02488891536 0xb7c7fb809702c6)) (q (w 0x12441b9829f05b2 0x140148a8b091a 0x8644f18945034a 0x23cc2d083690062) (w 0x9ac080905b0086 0x12412f8ff68093 0x10c47985a104d6 0x3ffc2528ffa8093))) (q (q (w 0x16840b187e1152e 0x124021810111e6 0x21ac0ea88b88093 0x216c3c4888c84bf) (w 0x9ae3f085190a3a 0xfec1ff849f0ea1 0xffc781888c86e7 0x1440ad459f910e)) (q (w 0x1a6c3638711044e 0x2a6a2d0c08511ee 0xb6c435886705be 0x16840ad8179024a) (w 0x364363859f010a 0x23dc4828a9d01ae 0x343a135c88b04d6 0x167e3ea8bf10052))))) (q (q (q (q (w 0x13722d0c1731fbd 0x18442ef85db07d2 0x1e1c28e83f90c1e 0xf3e0ae83cf0dce) (w 0x343c3ea806f10fd 0x86469d83cf01aa 0x5c482d83690062 0x54c0a585470b42)) (q (w 0x39fc0c989fb04ce 0x5cc1828de50376 0x1bd21e7c0430092 0x151c58f826b01aa) (w 0x5cc6f285a1079e 0x9ae02483050086 0x35468787d50911 0x3754404808311fa))) (q (q (w 0x37940c981bb1bda 0xc142d081730432 0x9ac25285470922 0x4041b480310092) (w 0xd0c80940498086 0x9aa1e7c30904d7 0x361c487426b8432 0xd042a48e7e87d3)) (q (w 0x323c75f83090d3e 0x176e66d80488a8f 0x22f237ac34502cd 0xecc60047899572) (w 0xa2473f858106f6 0x3a023f0c30915ea 0x32aa433c30502e6 0x12602488f3868a)))) (q (q (q (w 0x25162488ec31115 0x11542488de11bb1 0xc46ea867d0cba 0xc140b9849106d2) (w 0x12942ed89450f1a 0x10e08080430092 0x2172024c0d500b1 0x2c5444245db9eb2)) (q (w 0x1a6c364885b1102 0xc42ed806f0866 0x176e16c827306d2 0x176a32ec43300dd) (w 0x316c182835b0092 0xc434f85e112be 0xa7a024c34706d2 0xd6c02c45db86aa))) (q (q (w 0x1bc53c478d81aa 0x1f54061835b09b6 0xb641398355053e 0x138c364878d0e1e) (w 0x8644788a9d0d36 0x10c02483690062 0x126021834720b6 0x40402480331265)) (q (w 0x15645aa40498086 0x150473182db0c5a 0x43437e85750a92 0x19467645418c96) (w 0x10cc0a6813d09b6 0x20b209ec0f901aa 0x4f40a6c881151a 0x1b9c3c3851909c6)))))) (q (q (q (q (q (w 0x21fc47a8163150a 0xc434f854101aa 0x65474c413d86d2 0x4f416c82db051a) (w 0x216c0948880827b 0x4f6387813c8a83 0x22042acc4eb1059 0x416c080813c8f1b)) (q (w 0x17aa09ec0430092 0x58c0a6869f0dc2 0xc410c887f11ea 0x18b2370c0d506d2) (w 0x23c632586fd16aa 0x416c080870f0dc1 0x1b8609e80430092 0xda4018865d10fd))) (q (q (w 0x251647d8b308cbb 0x2c3c49789731141 0x20b41e08c6a93c7 0x2dd41fd885b1102) (w 0x35c06c888b13c6 0x24022835b128a 0x36ac1ac81770326 0x21fc03784131bb6)) (q (w 0x8642f585870cba 0xc434f804920b6 0xb6c09e804306d2 0x1b8416c8297051a) (w 0x4f43878042827b 0x19762b08900827b 0x24ca370c3091265 0x4f437084910dfa)))) (q (q (q (w 0x3e1a09ec0430202 0x278e6ea867d0a92 0x29e602480d5203d 0x2a2e47a81630299) (w 0x1a7c2a885490ef9 0x416c1b4803110fe 0x152653c82db05b2 0xd540bb80952105)) (q (w 0x152416d819f0b42 0x29e409e81010432 0xda4018804310fe 0x10c387905b0092) (w 0x12444f1869e812b 0x40437081011266 0x10c1b48031012a 0x15c0534095827a))) (q (q (w 0x2477984dd00ba 0xb5c57a81b9036a 0x147427183f90bb6 0x2a1437387870a32) (w 0x3dc47a8a8b02c6 0xc410c80d501f2 0x1f542ed454986d2 0xc42a482d900de)) (q (w 0x864620821906d2 0x21fc38783690062 0x2bd4002829e80df 0x195c6f281bb034a) (w 0x24cc1848dd50cfa 0x40410c806f0922 0x4f4024804320b6 0x35dc42f4049812a))))) (q (q (q (q (w 0x10c1a3804880df 0x1262b889d68087 0xf3a04ac1290661 0x47442f413d90ce) (w 0x41c49545499052 0x2a4a2a8c56d1baa 0x3cec40445a181da 0x20522edc8bd1ff6)) (q (w 0x2c7c6f240438086 0x1c3e01481a48dc3 0xb6c21681b9177d 0x24a3bec0f50912) (w 0x1c9c37b83770b7e 0x2404320864305f2 0x15842de87cf11da 0x379217cc8ff0f6e))) (q (q (w 0x200a1bbcaf51c22 0x34ca2dfc7f713b6 0x1c9e45d88b31c82 0x34c2414c5b31b11) (w 0x22c445688a90c6e 0x301c4ad48f59156 0x584021492b81ea 0x59469d86ee93c7)) (q (w 0x20c2377c04313c6 0x296a4f1c7e911aa 0x65466d4a5b8a42 0x3543bc4a7997ca) (w 0x15440b28e771012 0x15461838a790686 0xda401885470ddd 0x58465584911d86)))) (q (q (q (w 0x5840b285da8a8f 0xc1c53c85510a8e 0x222a2a3c6ef0086 0xb640dd81071baa) (w 0x86414a8be5188a 0x1bbc02183070a8e 0x1f64346880a8aa3 0x24c44d288ff0806)) (q (w 0x28847e28df109b6 0x41c07a867d0c6a 0x3afc16d833902ca 0x272c3f08173163e) (w 0xda40188219027a 0x222c377830702c2 0x4f62a380430aa2 0x21fa2a3c4210db5))) (q (q (w 0x125c5ac82db129e 0xc1c0b08cab0922 0xda4018813d0086 0x10c183826b0aa3) (w 0x4441ca426b8dde 0x21fc16d848d0372 0x23f4248849701aa 0x5840b28d3b11e6)) (q (w 0x4f42a886ef060e 0x9ac56c83690062 0x10e37783470086 0x2252088c1651029) (w 0x20da09ec81f0932 0x2282135c7f10806 0x2b541354551946a 0x112c45f426b920a))))))) (q (q (q (q (q (q (w 0x20ba135c26b1016 0x38ba225c80d0932 0x85c71845db838e 0x85e10b8eba8ddf) (w 0x3f623bcc5111c95 0x1a747ca47e18d3a 0x40e2ba81028fe3 0x24b2479c3031c45)) (q (w 0x1a8c2de492d8d62 0x1c1e2f487068b7b 0x369a498c6a91b6d 0xcc433494f8d3a) (w 0x2886186902290cf 0x3f4a475c6ab11d5 0xcc6584a798d4a 0x52635281489517))) (q (q (w 0x3d32549c5e71cad 0x5cc5104ab98d4a 0x2c563568ed09443 0x2622595c5cd17f9) (w 0xdec20849898d4a 0x220c6c388ec8823 0x1c9c4554bfd910e 0xdf45f14727917a)) (q (w 0x2f8e6be843f08a6 0x30065ca802319d5 0x165a603c20d02ed 0xa5c6df4c358c36) (w 0x310631984db09b2 0x3872624c9cf1261 0x372254dc9011536 0x47c44e4c518826)))) (q (q (q (w 0xa4c0044c6b9066 0x217624b885c98e7 0x2a6e4808a9b1c4d 0x2ff647f87cf17f9) (w 0x32c60218d611081 0x33ae40f8fb9106d 0x2102679c7071081 0x35260218d319a02)) (q (w 0x1e226b6c5e70b51 0x58c41947899536 0x24264828ad51212 0x218440d8fb91065) (w 0x33ac4324a9b9122 0x3ee441d4ceb912a 0x362644c882310d2 0x40043fe8b6b0fdd))) (q (q (w 0x23fc3c38a9d126a 0x375c655816302a6 0x1d7c6b888a08ffb 0x2dae45f8895103e) (w 0x2daa484c9091161 0x20ba3fecdd70ffa 0x226a04dc4970136 0x9ac04d8b6b892e)) (q (w 0x9aa04dc16102ca 0x59404d8895092e 0x3fec51a409b82c2 0x26c46288bd116e) (w 0x1ff40b088ff0fb2 0x26e02188411ac2 0x26a135c6471161 0x2cec16b409b9a92))))) (q (q (q (q (w 0x2cee02188408ffb 0x35c629d80150ea9 0x8aa6d3c3410e55 0xcdc06a8db795a6) (w 0xd0477a82d705b6 0x372e59d83431b4e 0x372c6eac30519b5 0x242646789089b97)) (q (w 0xb4c0638b930a79 0xab46f2829f02f2 0x1fa41ab88349727 0x1d526f2c86302ee) (w 0x1a2c1ed839b0c82 0x442d98a350f72 0x1fa41a988348c83 0x23f432088631bca))) (q (q (w 0x3540bc818d0a7a 0x15845c982d905ae 0x1f6434d86f108c6 0x19063f3879b11fe) (w 0xb5c22281790fa5 0x14841398279182a 0x2b3c34585b90b76 0x3904459872710ca)) (q (w 0x1e6c47a86411176 0x2b2c3f387d90f82 0x2e4c3fe464191fe 0x387429087e70f36) (w 0x230c45f88b91162 0x15942b1890c8eab 0x74416381790a76 0x164c31f863d07ae)))) (q (q (q (w 0x1e743d6868b0d1e 0x3ac42d985210fb2 0x22bc43488b711fe 0x1d5432088c1117a) (w 0x159604d8dcb1676 0x2082320c17d1219 0x19ac3c48637094a 0x158463e88ff0f9e)) (q (w 0x159416f8789060e 0xb7c3c488cf11a6 0x15964458565060e 0x40023aacd851469) (w 0x1ee43aa81630806 0x18d47248a350ac2 0x1d5604d85b30d16 0x2dfa3c4cc7d0c8d))) (q (q (w 0x1b2437887e90236 0x5843c447d38d36 0x184c43587d3107a 0x200c25289348f13) (w 0x20d40b08163103a 0x1e243aa88630fa6 0x14ac47f87870fb2 0x22723aac5651b96)) (q (w 0x1a2c31a8e4909d2 0x16cc47f87d9146a 0x26c3aa88b11152 0x306a3aac5650a56) (w 0x1b243788837161e 0x2dd23c4c8650d36 0x58c46988051aca 0x372c3aa878902c2)))))) (q (q (q (q (q (w 0x129420187ee8eab 0x3614347478982c6 0x39243dc85b30f12 0x1f3c3ec866b0c6a) (w 0x14ac04d88ff0cba 0x1d5418382df0aca 0x129432e47898ac2 0xc1c16f8789103a)) (q (w 0xc1c484888d0eaa 0x10cc4a047898eaa 0x3c5c56647d39c92 0x1f4c45084ed023e) (w 0x23fc3ec88b3117e 0x3fda3e9cacb1366 0x1f4c41b816311a6 0x1d54183878910ca))) (q (q (w 0x15946e5852b0136 0x1a2c7268e428eab 0x138c7c147898d1e 0x100c45289a50866) (w 0x22f40b188091dfe 0x1f643c488ff0f0e 0x22dc2d9809b11fe 0x15943aa88c5117a)) (q (w 0x2d7c650409b8a56 0x1596483877b0662 0x36b23aac1731f09 0x32c404d47899706) (w 0x1f4e4da8b3a8137 0x12445c6409b8136 0x31045418b288ffb 0x1f46f348c18866)))) (q (q (q (w 0x26e6a4809a91eb 0x26a484c3050ea9 0x2d9457a4941868e 0x2dfe6d9822c96cb) (w 0x26c1ac875518b1 0x1afa5c6c9411676 0x2a6a5c9c4f500fe 0x2a6e6758d890cba)) (q (w 0x25a432e89351001 0x243260dcdd711ee 0x18e431d890507fa 0x22ec40285670ad2) (w 0x3ccc4808c1b1156 0x18e66eb87e711be 0x18e445e89351011 0x5dc0fd8a9b02c6))) (q (q (w 0x23dc4b486c71bae 0x240651783888c73 0xbfc18383050c71 0x18e64a08b8d05be) (w 0x225645e84971129 0x23dc363835b151d 0x28bc0b28ff6945f 0x22643238890945f)) (q (w 0x22663098685145e 0x1b1c0b1816519d5 0x226448288f71f66 0x217642e88689133) (w 0x1b2419781cb1b6d 0x9cc06a885d0d36 0x9540c68aff05b6 0x375c183835902ee))))) (q (q (q (q (w 0x35842958bab1132 0x26c4a08b3b0c72 0x226627588a48c73 0x2cec4a0890918b5) (w 0x191c44149098136 0x242430986851116 0x10cc6204a2f8136 0x138c7d98163125e)) (q (w 0x24245178a9d120a 0x18e46b0852b1282 0x5e44e0492f9676 0x123416d89418702) (w 0x14fa517c0f5060e 0x104c1c08623149e 0x24ca54dc489091a 0x12443f3879b145e))) (q (q (w 0x5843be8e98945f 0x1df624888cf060e 0x2eac3be8a2f1115 0x18e46b0852b1212) (w 0x1df6497809b1676 0x24440bb8bab1175 0xb6c1c08179031a 0x3d4183848d06b2)) (q (w 0x14ac45588b311a6 0x3584497877d0922 0x352404d8b3b0c72 0xa4c739409b8fa6) (w 0x18e60b0881a860f 0x378a3bec5211535 0x2df46c747d3831a 0x3be2484ce8f045e)))) (q (q (q (w 0x3dc4d4492f8116 0x29c03681689353 0x28be0dc81a480db 0x37fa0a8c151014d) (w 0xa544f28d6b0572 0x14ac7468dfe95ff 0x29b25c6c295158a 0x205251fc295147e)) (q (w 0x23fc39c886d1dba 0x3dc5314c1b8136 0x16cc6d64c418526 0x272c5308c1898b3) (w 0x32e44c64c1981da 0x33ae54e8cb19db6 0x2f745314d498ace 0x18dc5eec0f50912))) (q (q (w 0x359643e887910de 0x210424b84911ee6 0x35926c4cacb0f82 0x36226b2c4970922) (w 0x2f7444a4d898136 0x1f046c48e411176 0x2ff42488c1b1596 0x21d431b8c5897bb)) (q (w 0x24c262cc87d10f2 0x20a42de88ad1cc2 0x128424e86630c6e 0x24c62d98dfc9053) (w 0x24c445a4d899126 0x317c77385049263 0x38d416f837120ca 0x104c498862104e6)))))))) (q (q (q (q (q (q (q (w 0x20a46c480f50912 0x128424b84910956 0x1f643e787b70e72 0x141656587c111fe) (w 0x22e43bec0f50ef9 0x141445888c316d6 0x124404d8d6118b2 0x2b2c3e088ff0fb2)) (q (w 0x305a282c7e70f36 0x3d424488b30826 0x390445d88951ac2 0x12445ee85051156) (w 0x3b2a282cc1b17fa 0x245c681330276 0x28fc60c8b59092e 0x306c282869f15fe))) (q (q (w 0x2256332836c9053 0x22ee16e80c717e1 0x26c498cf7310d9 0x6bc6244aff9082) (w 0xbe432e8eb10b66 0xbe6439887d10ea 0x92c12384ab028d 0x2dd45a1873907fe)) (q (w 0xbe413588ff153a 0x40415e8aff1ac2 0x26c60d85050c26 0x20dc0af8fb284d7) (w 0x9ac45f8b7515aa 0x4ac35a426b9836 0x270426189a3030a 0x273c3ce877f0b7a)))) (q (q (q (w 0x3ac402284e911ee 0x216400488710ac2 0x21047b9887310fa 0x104c63784a1093a) (w 0x1224219848d0702 0x124424b887f01ea 0x306c414850504d6 0x317c5fb412b8136)) (q (w 0x16f40bc875105b6 0xbe625585611382 0x227445484e91469 0x1edc3ec879b05f2) (w 0x127447f87e70e72 0x124424683810942 0x223424b887f01ea 0x10cc0958d6110da))) (q (q (w 0x125c43f80f50912 0x306c282826b0922 0xf64320412b8136 0x1a3c29e87370406) (w 0x1e6c33186650c86 0x1f9c53c87390fb2 0x12744208aa111fe 0xbe627488ab0942)) (q (w 0x198c34785890a71 0x1f9c53c87d90f36 0x35844598aa111fe 0x22ac45084e905f2) (w 0xe040958877117e 0x122424684130866 0x124424b887f01ea 0x26c60d850504d6))))) (q (q (q (q (w 0x3c5434a84dc8257 0xcfc29580670f7a 0x358c5f2426b958a 0xd3c02e8177031a) (w 0xa540f5833f0696 0x1c14a826a85f3 0x20646fa882084d7 0x37d44564505901a)) (q (w 0x2efa2c4c833113a 0x3bdc4cb830b007a 0x2184568889c807b 0x19060af88008b7b) (w 0x124424b848910fd 0x2b2451780a68e6f 0x28be237887e9053 0x36da564caff110d))) (q (q (w 0xb6a57fc0d505a6 0x2bfc1b682df1dea 0x263447f82350e72 0xd2c1a7886d03d6) (w 0x2bfe04d81eb067e 0xffc27286d11345 0x2dd454e89350112 0x2632368c8ff0f0e)) (q (w 0xbc4226875118be 0x16f249ac65d122a 0x227449c86d1001a 0xfec1ff893510c2) (w 0x23dc3638b75153a 0x35407a84be8da3 0x299446a8d6e897f 0xb6a5acc0d501ea)))) (q (q (q (w 0x2efe4e0817917ce 0x268c35a80af0661 0x24e4094800d2022 0x2efc430889d0b7a) (w 0x21fc5ac848d0702 0x124424b849d0942 0x23fc39c80450da2 0x1a6c36488f70d8e)) (q (w 0x220a2dec7e70f36 0x2a741fd83ff126a 0x148455846d196ea 0x104c219881d1042) (w 0x137426d83bb0792 0x12fc53285031582 0x23dc36380d501ea 0x2ac656587c10f56))) (q (q (w 0x2ac42468381177d 0x1f9c3cd88ff0e72 0x125c43f84a50922 0x21b42de86d11106) (w 0x16f657f82190136 0x1b462f381ef1dd1 0x16f656485bd0255 0x1f9c39c879b177d)) (q (w 0xffc49a4aff91fe 0x24d65ba8a9d07f6 0x2ddc246838115fd 0x24d4248849710fe) (w 0x45404d886d1106 0x10b431845bd8b7a 0x5dc16f8e3295ff 0x3dbc1a5834f06da)))))) (q (q (q (q (q (w 0x205e00488170526 0xdb416f83070011 0x24d424b84a5102e 0x26c47f873910da) (w 0x91c1ff8a7c902f 0x26345ba8a9d0e72 0xc2c71a4a7d91fe 0x29f424b88cf1122)) (q (w 0xd3c0bb88330352 0x24149834b06a2 0x205e04d881710e6 0x1cdc24689411175) (w 0x21fc00480f718de 0x21b449a8491092e 0x205c44187e70f36 0x16f4564812b0136))) (q (q (w 0x7b4149833e8257 0x205e82788708b7b 0x1b640754935953a 0x337c56089a3001a) (w 0x1b1c447882f2022 0x140c26d40eb91ee 0x250603e8bde8db3 0xb7c11a822b05b6)) (q (w 0x3bdc0c68f5f131a 0x10040444a7d83d6 0x1afc35c87510da6 0x221a564c00d01c6) (w 0x109a095c88b0256 0x1ff42614bbf8162 0x1ff647b877f153a 0x24ba5eec26b1719)))) (q (q (q (w 0x3543fe492f8bce 0xd446174bf79582 0x384a5fec8ff0f0e 0x306e220837b08a2) (w 0x3fa424b85591539 0xcfc5bd8fa2985f 0x2102624c1f107e2 0x3fb44154c2f985e)) (q (w 0x29f46c24c5990de 0x1b7c53e8b6a98df 0x2a7424b84a1105e 0x30bc62c88ff18de) (w 0x1d1a36fcbdd0136 0x323407380e30706 0xd444614a7d9916 0x13943af877514fa))) (q (q (w 0x23dc4b4851909ce 0x38c1cd8746985f 0x22b46458c8d01ce 0x13945ba8775185e) (w 0x23dc4b4851909ce 0x22b41a8889a915b 0x1f6437548ad8ebe 0x2dac27486eb91fe)) (q (w 0x22b424b8351185f 0x220436f8bdd008a 0x14143be88388dbf 0x2fdc24884a5023a) (w 0x1e6c3e18559153a 0x21043f385891fd6 0x13ac637882a8a0b 0x20e43be88348ab3))))) (q (q (q (q (w 0x129408e880d1066 0x156454e8bf70922 0x31243f3879b0f86 0x26c62485050a5a) (w 0x141629686df0256 0x28222acc35110f9 0x162611f8fc905be 0x1d7c406c3511119)) (q (w 0x204c3428d64915b 0x24ca2acc4a50ab2 0x1e6c2908a9b01ea 0x282624887e70f86) (w 0x282481e87351171 0x1cd61a888ff0fb2 0x2826403815f1041 0x282439a8641119d))) (q (q (w 0x22b425285590b12 0x26c42087e70f86 0x394a2acc5050dbe 0x63478745898116) (w 0x23f403e8233045e 0xe52320c5e301aa 0x1224246844106f6 0x4ac5fe84910c82)) (q (w 0x7ac1a486df000e 0x204a282c5050ab2 0x29a2acc4a51aca 0x257c28246df8072) (w 0x1c2c56045058256 0xd440f58a3f01aa 0x141414a8b8d067e 0x125c37545059102)))) (q (q (q (w 0xa4c5e18d85153a 0x310400446eb8012 0xe6c31d87188e17 0x11b40548c150c46) (w 0x22c40048521083a 0x139c81e889b1186 0x2a745ba875f09ca 0x1f9c3e188f70eea)) (q (w 0x2a424b8c2e8153 0x10747b540a9857a 0x1bac1a880a88e33 0x257c282870b0652) (w 0x2a60958d010256 0x7da2dec5bd0011 0xcfc1048d0112be 0x141409580a9052a))) (q (q (w 0x12ac6a486688153 0x1ce43f388df0c6e 0xbdc7af41f791fe 0x340460c88190dd7) (w 0x141405488710012 0x2512054c12b0136 0x306c67a450581aa 0x22b64af812a8e6b)) (q (w 0x2212504c2f51611 0x298c1398b0993b6 0x2a4420885b0a0a 0x1ff609487fc8a0b) (w 0x1412584cb0910b5 0x5da282c12b1a02 0x255c1af8a490af6 0x1bc1fc85c71b76))))))) (q (q (q (q (q (q (w 0x2a745ba886b09c6 0xdc25eec5df0ebe 0x1a343a786651972 0x12ac55089a507aa) (w 0x23fc3ec873909d2 0x3c4a5fec4a1093a 0x251c5fe886b0b8e 0x2d6439b848d0826)) (q (w 0x1b1c5ee849110ba 0x4ac2ef885911ee 0x1ff25eec09b1082 0x13a447b86c716b2) (w 0x2f743af849710fe 0x1ff644680a90a0a 0xfe45098ab312ad 0x2a745ba88df09c6))) (q (q (w 0x2e841ca4ab38fce 0x125c43f8b59091a 0x23dc55986c70922 0x4ac2ef87fd0b8e) (w 0x1f4a054c0a90a0a 0x358405447d384b2 0x1f5431940a98a0a 0x8241f84505852e)) (q (w 0x8b25acce1f0ffb 0x178c12c8ba1831a 0x2ff62e58ce497bb 0x12ac56784a11ec5) (w 0x23fc39c81f71686 0x33ac3ad8bae9833 0x2d0c27784ab1972 0x1ce424b8905153a)))) (q (q (q (w 0x306e47b877511fe 0x32e43328edb0d19 0x1ce45a184ab06da 0x30be25088ff0fb2) (w 0x21d2054c0a91101 0x138c6284c4192be 0x2b5454e8c151056 0x21cc43a85211893)) (q (w 0x11b2628c09b10f2 0x372433484130a66 0x20ac27187cf0eea 0x2a7447f88f71892) (w 0x21e431b886f15aa 0x4ac62885df176e 0x21e431b88730152 0x305c43a4c498136))) (q (q (w 0x1224209895f10e6 0x1294437881301ea 0x18dc6248491092e 0x4ac04d887910fa) (w 0x225c0fb889a982f 0x33aa44dc46f1122 0x24146c386690746 0x1ce41b682f10f9e)) (q (w 0x21044468c4991fe 0x31667cd822e98a3 0x1c694806100ce 0x157c3054c6f8bc6) (w 0x28da305c6690d16 0x22d400485950526 0x8d430586370d0e 0xfe43e787d90f56))))) (q (q (q (q (w 0x241447f8acb131a 0x305c26e83bb153a 0x2b1c054812b0bc6 0x138c3d58d1c8d0f) (w 0x2a7456582930a42 0x2445888c31172 0x4ac6288c6f0d0e 0x182a343cc170152)) (q (w 0x1f3c3ec82351b0e 0x241447f898d07f2 0x4ac343888d0bbe 0x3dac45c460b982e) (w 0x9cc62488b11186 0x13742098067067e 0x1f9c27187c309b6 0x2a43858841153a))) (q (q (w 0x3162343c60b182e 0x10d400481eb00c2 0x2a7427184db09ba 0x2a409586870bc6) (w 0x4ac4af860b182e 0x12ac658868c8c17 0x128424b8b6b1c52 0x1a1e47f87d90e72)) (q (w 0xcfc13986211111 0x136c26e841300ce 0x1f0c3ec868d09c6 0x31f245ac8ff0fce) (w 0x22c446188b90efa 0x1c2c1b68665116a 0x1ce43cd87c30d0e 0x2a442088ff0fce)))) (q (q (q (w 0x1df63058491182e 0x14842718b671829 0x225c7148893159e 0x222245acb6b1122) (w 0x18426e84e3159e 0x28de2f181eb18b2 0x14843cd87c31535 0xa243f386411537)) (q (w 0xcfc45888c31172 0x26a400481eb146e 0x2a4095877d116a 0x182c24b8491182e) (w 0x21045db86868c83 0x182c09586410bbe 0x39b2305c0a9182e 0x182c2de81ed0792))) (q (q (w 0x182e054852d0c82 0x1f0c3d58a5b10e9 0x1f9c5658ab309c6 0x19064398879153a) (w 0x222431185212009 0x19c19f82731106 0x1b7c41046878826 0x8d434346df900e)) (q (w 0x13743eb8009131a 0x138c1fc87c309b6 0x17b454e89050fce 0x4ac054860b0c82) (w 0x182c0958ab30136 0x3d454d87e68d0f 0x21e443788131882 0x224a3bec49110e6)))))) (q (q (q (q (q (w 0x269429083f91eaa 0x1b043b384f51762 0xdb433282f11966 0x8dc11d87390f86) (w 0x263447f87e7046a 0xd444488897105e 0x128424e8497097a 0x9cc71a881c89eb)) (q (w 0x199460a86210a42 0x23fc39c836d05be 0x233a449c7e70f86 0x140c4448893007a) (w 0x138426e841308a6 0xf64af84a50922 0x188450e85ff0dbd 0x136c209842b1dee))) (q (q (w 0xfe430845ff8d3e 0x132c34b89a51bc2 0x8fc33285ff09c6 0x9cc4c6836d046a) (w 0x184033805b067e 0x1f9c39c87c3007a 0x1df427a870b11fe 0x124424b84a51082)) (q (w 0x182c054809b0d0e 0x1a5c798403d8256 0x4ac680803c8997 0x13d621a8008807b) (w 0x21d423683c910fe 0x104c60a85210a66 0x19a427184db09ba 0x23fc3e78637153a)))) (q (q (q (w 0x21f42ac88f70eea 0x21cc3f387c310f2 0x226c06a8d0e8ab3 0x104c42088f70eea) (w 0xfa617b83e88bff 0x209440d8c191041 0x17fc68780f507d2 0x21040548559000e)) (q (w 0x22e21f4c09b007a 0x17fe0fb825f1ef2 0x22c46fc84ab1ec5 0x17fc60d88c28c17) (w 0x21fc236839b0c16 0x1dd439c8905153a 0xfa427a88ff11ee 0x136c26e84130776))) (q (q (w 0x210425e8a9d09c6 0x2a404d803d0ab2 0x182c0fb888887d3 0x104c236888d0736) (w 0x1ce43ba84e309b6 0x23fc47b8a9d120a 0x3bca0fbc84110fe 0x2b1c26d84dd086a)) (q (w 0x2a42ac83e903ee 0x225434641f78136 0x1234331883e87d3 0x209429080f5182a) (w 0xfa445888c31172 0x138426e841309c6 0x23fc3ec87390922 0x22e21f4c7e70f36))))) (q (q (q (q (w 0x22c4461825f1446 0x1eac1f483bb185e 0x125c43f84a51596 0x26a477984e087d3) (w 0x13d6248849710fe 0x1f6439c88950d11 0x13742d884e3111a 0xf2447f85df0b4e)) (q (w 0x21fc4d483e90012 0x14b40fb8491092e 0x2a401e85591082 0x2c020fbc09b0256) (w 0x34040fb43e9818e 0x8d45a141f78256 0x178c0308067045e 0x208452d881c8ab3))) (q (q (w 0x3d451745ff9036 0x1f54687460b81aa 0x104c17b85ff0c16 0x2a7427184db0f7e) (w 0x23dc3ba80a90c82 0x2b2c3d587e70f86 0x4ac0fb852d16b2 0x233a2ffc09b007a)) (q (w 0x2468780f51562 0x12fa305c4911352 0x21fc26d87370a06 0x182c43f4641892e) (w 0xf42ff8497094a 0x4ac68080a903ee 0xea41d68112807b 0xea65c6800883ef)))) (q (q (q (w 0x12f44468c1b10d9 0x21b21d6c84110fe 0x4ac004888d0ab2 0x10e421983ad0136) (w 0x184c04d84db09ba 0x303a1d6c0a9007a 0xea61d4843914d2 0x12fc29584fd1651)) (q (w 0x21fc219848909ea 0x23dc24884970d8e 0x2a401e83a9153a 0x9aa1d4c3ad09c6) (w 0x29cc4af8bc31d1e 0x8fc2df43ad852a 0x20a41398d3b044a 0x210416d82d902f2))) (q (q (w 0x1efc16f869b0e22 0x1374030805b10da 0x1dd443f846f01aa 0x26c1d6843311ee) (w 0xfe400484db0826 0x21fc24b89051566 0xea426d84390866 0x16e09580a9007a)) (q (w 0x125c43f84330c81 0x138c47b8a9d0d8e 0xea409583ad00b6 0x4ac68080a9007a) (w 0x15ec01d83b8807b 0x2a609d800880b7 0x3d421d4c1351955 0x7f414243ad883a))))))))) (q (q (q (q (q (q (q (q (w 0x20bc53e8832850b 0x12fe27284eb1072 0x27a43ae83bf0b2d 0x39c0718ac90d72) (w 0x1484560815b09e2 0x228c44f8831111e 0x1dd436384bf113a 0xf6c56587ab11ee)) (q (w 0x1cd225fca9d120a 0xbc425f84f196ee 0x4cc49a87bf05ea 0x26c0048115008a) (w 0x280c00444bf807a 0xf409584bf0bbe 0x245c3df44bf8a5a 0x2f4097809b126a))) (q (q (w 0x12fe01e84bf0186 0x2b043bf80b10985 0x20bc47b80eb09d6 0x4cc27880eb911e) (w 0xf408a82bd0012 0x128424e84a5092e 0x122407544f1897e 0x13c405e80c5025e)) (q (w 0x124401e8115057a 0x128424e84a5092e 0x3ae01e901b097e 0x343a097c5e314c5) (w 0x12fe680811516ee 0xf425f80c315ad 0x3ae0958d0101d6 0x16c308826d1c75)))) (q (q (q (w 0x9b61fb837f0af6 0xfe425fc9331209 0x3d45aa848304da 0xd3c349812f02ee) (w 0x29a46ff869f05f2 0x2403280570572 0x1ef45a380c5087a 0x4ac04d82951522)) (q (w 0x15e29580eb007a 0x502061c0c31c8d 0x15e01e80570296 0xf2062d0331139) (w 0x22054c0570152 0xd82136c4970752 0x11bc06a812f099a 0x19409a84d90826))) (q (q (w 0x2a743b984e30012 0x9b45d584970fce 0x26c095803d00ae 0x21fc34f852b01d6) (w 0x40ec40940a98152 0x3d411a8a9d094a 0x290c7558ead0c22 0x138c27f89970d22)) (q (w 0x19409a84d91182 0x10cc7248a910012 0x30c095809b0152 0xf4075852b00ae) (w 0x1084825403d915a 0x2a601e888a80af 0x3aa2075c9771311 0x2d84198412f81ee))))) (q (q (q (q (w 0x9b63a0873306da 0x39721d4c01f13e5 0x6f46a244219c6e 0x300221ec2310466) (w 0x7ac19f44cd800a 0x13d63288afe89e3 0x18ca2acc99302ed 0x17fe14b85bf886e)) (q (w 0x182e003813b1a51 0x1362320c0f719ed 0x4ec26e4663878a 0x25e40ab4665878a) (w 0x1a1e1d5839482af 0xcca331c6631551 0x3434463469183ea 0x2a2452e862e8d2f))) (q (q (w 0x9043a146df8cfa 0x1cd62e38b348e17 0x214a39bc9f7108d 0x1d0e42b885113aa) (w 0x130a2a8c551113d 0x4a45fb477d8252 0x4a46718e7c8fab 0x3ae406d88cc9043)) (q (w 0x20c63278b109053 0x208241fc8f90ef9 0x60c4c7482189c6 0x23414b80089127) (w 0x225e5f3867c912b 0x2b2c7af899d171d 0x1f361f687cc9137 0x22b609489750ef9)))) (q (q (q (w 0x3d1a410c6a51041 0x220245ac005017e 0x15e461248219042 0x2086410888c9183) (w 0x1e12466c4370535 0x57c40a48cf817e 0x245e1878e3491f3 0x18b249ac0eb0dd1)) (q (w 0x121c4bcc6790a86 0x263e0f985aa9313 0x2a7249bc38f126d 0x2c43f449939ade) (w 0xe84221882d084e 0x1df428d85192022 0x23dc4d986c712d2 0x138c4d4c1291596))) (q (q (w 0x8c24eac9b90c26 0x118c4ea49f784ba 0x12745df877c93ab 0x251454e90111366) (w 0x141c09483991596 0x184c27184631116 0x27544dc83291042 0x177c5d149d59102)) (q (w 0x2ea42844a1d8b8e 0x288e5cc852907e6 0x1df251bc37918b9 0x2b443bf80d5183e) (w 0x4142464a4391ee 0xc3c4a989af0a86 0x1bf44c4843702d2 0x20844ea864b0cf2)))))) (q (q (q (q (q (w 0xc3c0b441058652 0x18bc21b89531313 0x1bf4082852b15e6 0x20844ea8a370c96) (w 0x10dc3c241058652 0x347c2958de10c5e 0xca408285070ae6 0x275432586790dfa)) (q (w 0x27441b041059042 0x297c52982b30bbe 0x2c1c3258329146e 0x1acc43b47858dfa) (w 0x22043ea89538d5e 0x37843c285070aee 0x19e42718105160e 0x41641089d50c96))) (q (q (w 0x1e1624088cf12b9 0x83c104822d0059 0x15141598361063e 0x19e44c4869d2082) (w 0xca437e864b1512 0x5dc10787cc8fab 0x2ea431785090556 0x28dc3ea852b14be)) (q (w 0x1a743258a890dfa 0x24b43628a2a8fab 0x18bc155844e8d8b 0x1f5428385730a56) (w 0x192c33c86fd1512 0x113e082882113aa 0x27441f38a53204d 0x28dc51182b302ee)))) (q (q (q (w 0x1a743258a890dfa 0x254c52188808fab 0x1f5428385770756 0x19e40828785089e) (w 0x138c4ea864b0dfa 0x26a082c8210652 0x2334316444fa0ce 0x26d434f852b1ad6)) (q (w 0x419c4d488808f0b 0xd6c30984e308c6 0x316a3eac1051042 0x4143ea864b1512) (w 0x370443641059042 0x419c58d81048fab 0x26260828d3d119b 0x7543c986c90d21))) (q (q (w 0x254e4a985188d23 0x4a404a8b5f0985 0x1e1c3bd87930d92 0x20d408f85649353) (w 0x1462348c7870d22 0x1a4634889d5a0ba 0xc2429588f11c31 0xcc1aa8785136a)) (q (w 0x324c29547858c96 0x1e1423a862d02ee 0xd541ac86911082 0xca427189890066) (w 0x2334410864b0922 0x20842838881020a 0x1a4608288cd095a 0x20ac08f89751941))))) (q (q (q (q (w 0xab431884130a1a 0x274411a81770396 0x177c7aa85790b56 0x1e16325849112ae) (w 0x15960fa85651059 0x12443c289a912a5 0x1e1c4ea47858c96 0x12443c280330aca)) (q (w 0xfcc1f388810c96 0x115c271850907da 0x1a4408288cd1042 0x41446684ad0a0e) (w 0x2e4441641059042 0x141e08e8c3687db 0x1596411883b10aa 0x1a22348c96f1d6d))) (q (q (w 0x1e1681a88870d46 0x1fd2410c77b0fb2 0x122466c8010306 0x142a024c5e102e2) (w 0x67465f495382a6 0x262681b8f5e92eb 0x29b2213c49d084d 0x262443649a981f2)) (q (w 0x416082885a9313 0x27564248dd31029 0x2124521cd431029 0x212252dcd3b14a7) (w 0x21b444588872056 0x298e407895894bb 0x65453ec48114d9 0x40d42c94a9b981e)))) (q (q (q (w 0x2c62558c88d110a 0x1572559c5e90322 0x2b1e2f48391033a 0x2042348c6911469) (w 0xf9c4d64ac992a2 0xba45354ad787e6 0x114c22b8af294d7 0x114c22d8c0e95ff)) (q (w 0x22ac0c1885288a7 0x26cc0708f2a88b7 0x2b0480883a1093a 0x4745708a9d1596) (w 0x26ce440888b105a 0x138c4dc861308c6 0x2c066f1893c95c3 0x2122570cae11091))) (q (q (w 0xb40b449b39366 0x2b841a881049633 0x2340154ae192a6 0x2d1e8338c909637) (w 0x26ca5afc16109c6 0x184c271846320ce 0x4124d9cae116be 0x2a2418a89531a6e)) (q (w 0x192c0b484b10dfa 0x25724d9c9531366 0xd1c4d9495d88ea 0x4141a88953020a) (w 0x29a43de49b392a6 0x90417b88da94d3 0x222c4438815152e 0x5a246dc9b910da))))))) (q (q (q (q (q (q (w 0x38840bb8be50616 0x254c34a834b069e 0x26cc082869f052a 0x29a62958a689373) (w 0x26e64d981051372 0x2a6a570c2b302ed 0x29a41a58d370d2a 0x26cc08289531372)) (q (w 0x26e64a9810506a2 0x221c0ac88cb1d6d 0x2102534c84110da 0xc2c0bb48db91b6) (w 0x236c8148e351537 0xa54271850915ae 0x254c4af834f08a6 0xd444d981051372))) (q (q (w 0x28fa46dc953020a 0x5dc5b18a6d0326 0x2b5c2d5834b03e2 0x288c28483f307ce) (w 0x254c4d9834f08a6 0x41446d83510d3a 0x254c1a389531372 0x2d5416c4453820a)) (q (w 0x303c1a78e8b0dfa 0x114c082864b052a 0x222a082c9531366 0x3dc00444539b0e) (w 0xb62284c2dd1afe 0x5dc71e88db8566 0x6346aa82da92a7 0x39a24a9c69d12a6)))) (q (q (q (w 0x1a7473549b3803e 0x32742bc8c989373 0xcc0b985790632 0x2b5e74d82ca9447) (w 0x3f82418c83102ed 0x19345444b5f8566 0x8c00b83b896c3 0x21fc555884896cf)) (q (w 0x2e3601081a69557 0x2e3e6a58cd3045d 0x2234440841d07d9 0x23546664b9190fe) (w 0x3a6c1134b9982b2 0x219c66c4bab930a 0x3d025e1c3431763 0x26d42c04bf782f2))) (q (q (w 0x7e00f84cc9803 0x133624f84a30ea1 0xdb416f823519e5 0x19f2607c36f1d6e) (w 0x56a60bc3031bba 0xa2c7394c199196 0x146c1f085fa8517 0x17ee1fd87870f6e)) (q (w 0x1afa60dc4e31469 0x14443204c2f81ae 0x31262f18cc48c83 0x2fea628c1371ca9) (w 0x23043048c4d0ba6 0x31660b88579061a 0x3176001800701f9 0x31be22280b50e8d))))) (q (q (q (q (w 0x2aea649c1ab0441 0x175466e4abb8bc2 0x2ce41088aba9933 0x23dc4b48516993b) (w 0x32c61f78c128a2f 0x2ba265fc0071c35 0x1ab43df4cc583aa 0x232612188c8999b)) (q (w 0x286a669c77108dd 0x2340b64cdd811e 0x33ce0458fd699d7 0x399a67bc2931cb1) (w 0x343634e89b9059a 0x343e149833d17c5 0x347609c80c11af9 0x31ca68fc5e90ab9))) (q (q (w 0x34a616d82d90332 0x3c541b3815309b9 0x9ae14a852b04d6 0xb6269ec6351f4d) (w 0x66c2ae4d43861a 0x23c461d86fc9a8b 0x352620e8a9e91e3 0x144a6b1c30105b1)) (q (w 0xb40b64d658272 0x15e45bc860e9adf 0x12cc8104b798d3a 0x36263ba8c8c9b0f) (w 0x258e094811d12c5 0x19f2263c41d098d 0x36b632b8d8f8566 0x17126d9c2591081)))) (q (q (q (w 0xf9c1e64dc19fc6 0x5dc0f18c489b97 0x94c6828c489bbb 0x1cde40787369a0b) (w 0x19e26f2c23f1011 0x37f65888df59bc2 0x14ba707c5c71ed9 0x26dc2f08b031856)) (q (w 0x2fd40bb4c2b8af2 0x384658886571856 0x3b3443089911089 0x386e42588fc9c27) (w 0xadc004843108c1 0x278c5cc885e8863 0x2e667af881693c7 0x38762d383e51669))) (q (q (w 0x346270fcf2d0cf9 0xf643d9823b02fa 0x1eac0ea8dcd0b2e 0xd3c42d417d9596) (w 0x34045fb894e9c47 0x5f43f388410f36 0x1484107834f10b6 0x1b043d487fd110a)) (q (w 0x1efc16f82f305de 0x220c2f686850cc2 0x192c296888903f6 0x5dc425886d1c3e) (w 0x5f670888c11586 0x1f9c3cd8f890a75 0x1f9a713c8890a42 0x389a714c61f0f86)))))) (q (q (q (q (q (w 0x157c3fe8885069e 0x5f440a830f0d02 0x230456181771106 0x21b470f864b0a5a) (w 0x21fa0bec84b1c22 0xe0406a846b0916 0x157c16f853915da 0x1f9c3cd86790cfa)) (q (w 0x187c31186350826 0x1f9c3e1888304fe 0x212c708817d1092 0xfe45168b528ffb) (w 0x15dc34189a505be 0x21b442584e3132e 0xd3c61481768d07 0xf9453a898c945b))) (q (q (w 0x5dc26c8aa90af2 0x1a4c516834f0d3a 0x195c3fe885b0b0e 0x212c31a8c150826) (w 0x244253ac88910da 0x2e6c42083811d36 0x2224441869d0bc6 0x2e6c3498a2c9737)) (q (w 0x29d4440841d10fe 0x195432b87fd10b6 0x38444258635182a 0x225c34a817d1112) (w 0x212c43688ff0e72 0x31c1a7829a8ffb 0x18b43178fdb1da6 0x5f437e864b0dbe)))) (q (q (q (w 0x222429087fc8dbf 0x220c2c3852b0dbe 0x1a0c6e546df9c22 0x171c2d380671426) (w 0x1b7c44283f10bbe 0x15e47cd8d788d07 0x1a0c32b820902ee 0x2214425886d07e2)) (q (w 0x2f9c37e46578dbe 0x23fc39c86570a5a 0x195e4258e1110da 0xc34341c18d129d) (w 0x2c341d385528dbf 0x225e1c185388ffb 0x11ba516d03710d9 0x216a53ac49b01ba))) (q (q (w 0x2d7241fc881107e 0x78c7ea44ed89da 0x1a743958230961b 0x268634e89a096bb) (w 0x21025cdca1b02ed 0x1f7c3454be783be 0x11ca3efc88d206a 0x3a45604c298eea)) (q (w 0x212c47b4dcb9092 0x373e34e8dce9c23 0x18c268bcd171595 0x2e9270fc2b9055a) (w 0x1a02713c69d03c6 0x8b253fc2db14fe 0x14622a2c6050a8a 0x1244806460589d2))))) (q (q (q (q (w 0x15c42f0860e9c5f 0x117622e80d29c63 0x12e21c9c0230725 0x1a8c3c84e33805a) (w 0x38e631a87918b66 0x2e361178b8d0459 0xa7271dc4b30df9 0x100c28d429d818e)) (q (w 0x390e46c836c9c83 0x391e2e683c31359 0x8c42ab83a70725 0x178c2b881911c62) (w 0x155e15f8f408727 0x4032725c2ed121d 0x241264dcf0b1936 0x2fe43074e4d8922))) (q (q (w 0x395e5fc86109ca7 0x39661478d8b20d5 0x2c4221804f0e8d 0x1dfc8088ca11646) (w 0x23dc363815b001a 0x2a741d0811b1582 0x7444f34b23934a 0x56c199804d001a)) (q (w 0x25dc47b86c71582 0x12543a84ca19596 0x6f410347518926 0x14744cd8c8a9cc3) (w 0x1a94791499b8932 0x39a64258ada9cc7 0x1f92735c24d1685 0x10044d14e6d8c6e)))) (q (q (q (w 0x14a46684e7387fa 0x13646df84da9cf3 0x8cc04582709b7f 0x212c56042719bc6) (w 0x39fe4258aca9cfb 0x3a0643482e910b1 0x3a36450812910c9 0x3a4e0b885d51389)) (q (w 0x882574c27f15d1 0x96466b4e9d8482 0x2b7c08d815699af 0x3a7e63a865682af) (w 0x10a21f1c3e31d0d 0x10a623884730886 0x1f6c345844d0c89 0x29a239c8ff0fb2))) (q (q (w 0xee1bf803b075e 0xcc2322c8fb1271 0x3c247284ea782aa 0x299c7538ac115da) (w 0xda4425869b0d92 0x4e43eb8d7c9ca3 0x36c56847d7800e 0x3d540e089569d4f)) (q (w 0x8bc0da892292af 0x44a755c1ed0bce 0x184706409d813a 0x1ec1e18c129d5b) (w 0x27d427046ef8dde 0x338c16c49f589ba 0x3ac63fc8f4299c7 0x3541a3906f11f9)))))))) (q (q (q (q (q (q (w 0xa54647886700fa 0x323c4258940991f 0xdec1d9902c9283 0xa2414a8e850b02) (w 0x2f747878d4a9d77 0x179c6c94ecb8512 0x38a62908e289b27 0xf3a719c47b1c65)) (q (w 0x2bac0b643cf90ce 0x1fc45ae89b3040e 0x3c470a82d30512 0x1fc6167869d18e6) (w 0x994433c35102d1 0x9941a8816684cb 0x3a1469b83b30392 0x6416982950766))) (q (q (w 0xa2463980f1059e 0x39942be8d3684cb 0xb3c132867d0d02 0x3872132c28906f6) (w 0x21fa4e9c69d13a6 0x222444288830e32 0xe0c63747199102 0xf5c042862308e2)) (q (w 0x2b043d587c10ee6 0x39fc3f38a9d11fa 0x376429083471096 0x22244418885111a) (w 0x35413984bd1e6a 0x31cc07c80f10016 0x31cc07c8513052a 0x3b4607c85129d9b)))) (q (q (q (w 0x3ed436d4ee998e6 0x2b543f380850ee6 0x3edc47e8ac11bb2 0x1a1477484bd1e6a) (w 0x2c06a83291d9a 0x1b6e63980f901e2 0x1dcc042854708dd 0x2b543f388fd1582)) (q (w 0x1bbc36745478d4a 0xcdc1a881c11086 0x1954357867b0062 0x5dc1bf88870816) (w 0x22346ae8abd1c1e 0x3cd44448dd90a8e 0x3541448329097a 0x1a7400c8e150016))) (q (q (w 0x14b416780f104ca 0x1b6c639829501f2 0x6663980f90a26 0x227444882611035) (w 0x223c24c854684cb 0x6442045479032 0x3f147e840198fe2 0xdbc4b78ab88d9f)) (q (w 0x19f42488caa8db7 0x1f0c444861f0c6a 0x41bc7688c510fce 0x5dc2b681e7069e) (w 0x3d6c2ba851f0a5e 0x9cc34e80190aba 0xb4c1678289052a 0x19f200ccc73004e))))) (q (q (q (q (w 0x10fe71f843f08a2 0x3724837804302d1 0xa541498289087e 0x31cc07880f90d9e) (w 0x39f2228c019059e 0x136c08a84511786 0xa4c14a86cf087e 0x3c407c80d50512)) (q (w 0x114600c82cf18e6 0x3c4228834710cd 0x3814237445198e6 0x1b3e3f38773153a) (w 0x248c3958d0f0455 0xb4c4208289052a 0x31cc07c82cf1c2a 0x2f8a377c4510032))) (q (q (w 0x35414982951846 0x248c425801901f2 0xb4c22886ef1082 0x11461678c731c2a) (w 0x48c30286bf0ea1 0x151e2a388a28ddf 0x181409e83fb0ddd 0x25a456085470eca)) (q (w 0x212c47e808511ee 0x229c8368c8a8a8f 0x1f9c3b985471186 0x266c43745479096) (w 0x90443c88711026 0x37b409e855f0bfa 0x1c6209ec84b0a3a 0x212c377c7e70f86)))) (q (q (q (w 0x2141fd84148fe3 0x221c6ec888110fe 0x1fc44af813d11fa 0x23dc4e7877312d2) (w 0x212c132841f0fce 0xd3c2a3887e827b 0x2c06a82950652 0xa240bb80f901e2)) (q (w 0x4f45a48f5b0aea 0x6422880f10016 0xb4c63980f9004e 0x9cc14a80d5059e) (w 0x1a7c2f486ee827b 0x212c09e88411246 0xb3c70a82d304e6 0x114400c8c7301f2))) (q (q (w 0xcdc1154019852a 0x41bc021413d8e56 0x210420ac34704cb 0x6409e82951786) (w 0xb3c1698c731c2a 0xf9465840198512 0x151e0b88ef688a3 0x200c4038e291001)) (q (w 0x212c1348e1b0106 0x101c30846ef8066 0x424525803f0ba6 0x210201fc1c9076a) (w 0x18d401f82590dde 0x5dc2bc88c10cf6 0xa2414a82730a8e 0x6400182d301aa)))))) (q (q (q (q (q (w 0x7ac765403f859e 0xed62f08d2a8213 0xb4c14a852f007e 0xf1c63a900c807f) (w 0xfc42e38c130a5a 0x6414a803f03e2 0x12cc07e403f859e 0x37c454e440797f6)) (q (w 0xd340b480f5087e 0x326c1e7884b0672 0x38cc2bc81770922 0x4242bb840706fa) (w 0xa4c00c800305a6 0xb3c14a803f1d0a 0x136c38c443f8512 0x39fc56087c1022a))) (q (q (w 0x212c06a80fd005a 0x14b45bd83cf1812 0x19f471f8fc51f3a 0xc1498273087e) (w 0x3a142bc817703ca 0xa54144803f1936 0xb4c00c82cf0212 0x228c699889e807f)) (q (w 0x20e469988348213 0x2272084c109023a 0x1f040848833023a 0x4264258e7f1582) (w 0x796425898d10d9 0x8ac11a8289027a 0xf3e169801903d6 0x210221fc4550881)))) (q (q (q (w 0xb4c1448c8f027a 0x8ac0e08eba827b 0xa547428941137a 0xfc16982cf0512) (w 0xfda220c01903d6 0x1a4c1e7806100aa 0x19ec20784071842 0xa540e082570d02)) (q (w 0x3bdc01f80030526 0x21042208019059e 0x212c16980d51b6e 0x4f4420801903d6) (w 0x4f6357804280ab 0x15721e7c4771665 0x1a746a88441890a 0x1bb44e78a2a8a8f))) (q (q (w 0x22340ac90350086 0x182a377d06f110e 0x3bdc7ce850b079e 0x304c34f85eb0aea) (w 0xecc1f383f31c66 0x19f433d840708ae 0x3f21e7c0031842 0x38fa1f9c02d0a22)) (q (w 0x101c613867d1dee 0x19945dd84db0bd6 0xfce00183f30d3e 0x10fe640843f0cf9) (w 0x5dc1098ad300d1 0x3541e585eb184e 0xf3c1f9906f0d3e 0x15410c8339066e))))) (q (q (w 0xa4c1448019007e 0x19f4732837d052a 0x10541b343cb859e 0x2c1c22bcebb02e2) (w 0xa2401f80550796 0xf1c60943cb859e 0x309c2be85eb06fe 0xf2c77b86550d26)) (q (w 0xfc00c82950d3e 0x19f419b80550432 0x4221e5c2cf0d02 0x1a4c613852d0b52) (w 0x42631a83471dee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(12,9187320822455002652810),(15,8929224050653896237191),(22,14966702233),(24,1004403330808021039),(25,139104932995265),(29,537330057645358923178858102924),(30,74961887318280646809354361),(31,9187564019034172579991),(32,1049431081818857606),(33,106115154051119),(35,576511335945920571),(36,9298244509318174343337),(42,9187320822455002652718),(43,34759827421229969580310534),(44,102265051414550),(45,4888595568657767060404891605606545),(53,9150404801458388541468),(54,515041091275998237371667669128),(55,981886983817895994),(56,1135026965348057115),(72,11678122127),(73,1657386792527913033),(74,172629432950834),(76,138554573144173),(77,1117014766332076160),(78,65288783350142316842197135),(84,9150621010532305518720),(85,9298276008122253246514),(97,133605830647955),(98,1135033564565127261),(100,75264524642109965081100456),(101,1071953479478657070),(104,9335146994218279608473),(111,9187577560622870315190),(117,1878134643665625147),(129,9187519004481060266153),(130,133605495619799),(132,23112771416589053013822368328633777841068652773398),(133,63475431626800710542344339),(134,1139547611231748280),(136,12953198616),(139,224852074258438),(140,1841985993033531402),(149,74962256289212361784475776),(151,8966104026351018393747),(152,8966117539901095518355),(158,106115153928239),(160,119859250954395),(161,3383607),(163,4612104892778641981480),(164,1292669994602045532),(166,981870489264390166),(168,7674638254518985408648),(171,265739867751890958),(183,222104838832168),(189,11437526291494759424041),(190,9335174030109896605879),(191,13208413748962376736809),(192,9187451442788792991913),(197,747804643539490373091471999016),(214,891425031574052344718489616454),(237,67963150245879735727764341935806201900),(242,1572912),(250,119857236893723),(251,7416487435122425118868),(256,5760432135305891093627553429299226),(258,34456525915544701768908806),(259,98967926169768),(267,138554573168781),(303,9298212957725321977899),(304,70374851797017),(305,9187564047073665196177),(306,1135039060446208047),(309,181855564736495486060202245082006979393195116038602891),(310,129361814882706616601763866),(312,4868367622369997219398796692471947),(322,282266651374322594358569009170),(323,1135043460169924701),(325,968375087236817043),(328,1099011913835520147),(334,1089987120515678387),(338,921139219441970303187357958226),(339,130845172359183),(343,134702188167317),(355,1089973376754573478),(373,767614100285683728870908674075),(380,9335146978823103701131),(387,968376736571383955),(392,12081045672),(393,1121529912375124149),(401,1116998273120780440),(402,216198623455821838),(441,1837530776347484185),(443,599232499111769452597506064552),(453,103375185313602399407587400),(457,72846304045474636931391657),(466,127243279833567804797796360),(468,589330187723265483283046154375),(470,104576326557677773400432651),(474,1121528813870399654),(475,138555109376087),(480,3911052058430999183366),(485,616561242916943702409132343447),(487,2776772210429564798668904710569165645858095243),(491,1630361895557636173),(495,562999986569568278),(497,38689869271571501918117910),(500,116010826260627),(502,1558331241366511698),(504,1139543212648317098),(505,186346028628695689840564056343766623752795562678829195),(515,9187455941986816770182),(519,16107839632),(520,14295900304),(522,1080970025991856175),(527,3473536),(528,76171477315281164759916679),(531,299615947176828843780154654738),(532,846853145309220564801958363154),(536,604181238171991177669813289094),(541,16175194158),(542,71937986182618902122774670),(543,9187568539678109270162),(544,71939609680768615469858967),(549,963856092365529116),(551,136354341593271),(552,1090000316467355818),(553,138555110080629),(555,343046002946022590496169205020506390233135),(557,8855473083357954695207),(558,995394484165582994),(569,112434824153659314663161908),(574,12987642871351694524544),(595,36271058496239748084465688),(597,1441220608355999797),(601,136903761952921),(607,136349643440208),(611,12765664862997775466522),(613,9335137999663945965744),(614,224306345377817),(630,1032515441575166157706720682010),(632,842270998598467723),(634,1139544310817661106),(642,8966153571994233585811),(643,1288079524898250777),(644,7932924208295196278922),(646,50583440990256),(651,70374918914128),(672,14631256091),(674,596759038619043557608443469994),(675,8523413698176286384262),(676,981886983817609243),(680,114856808354507320143347802),(683,59822521210098784730594229708680224808),(684,71937727887666724293689483),(690,86447346507247450219020379),(705,74962293209714411527602344),(706,74962256325246109491724454),(708,1085463728873414795),(716,9335174031210683580598),(719,599232500034174211926862971030),(720,828762948898070675),(734,71031291808897980798419078),(735,1094498968694833299),(737,33853944816841031007174696),(744,8781708637711677890730),(748,9335151511563212128460),(749,128103306305670),(762,4722911480552870125624),(765,1855553422804754480),(767,1094498968694874259),(769,75264524642108318028071063),(770,1585337445967945816),(782,1139547611365736648),(796,1035934027704221720),(800,8486488680434569994374),(802,70374851567630),(803,38690201565196648218157144),(804,921139219441970303187357696050),(811,1139547611097399488),(813,71937949244090909535092874),(814,4722911480553876947000),(817,8634076146574324023435),(819,15200662114419358572592),(823,13023977838920633810992),(831,1121523865061097589),(833,8228076619823022727337),(835,128108541304966),(840,38690238422652148918001711),(843,73450766923757856256327884),(845,3539072),(858,213856219643910),(859,14020660535082456449116),(860,218254266155014),(861,213308745809960),(862,222652312666118),(863,224851335921670),(864,224853617901608),(865,3449143),(866,58032608792108797467754543),(867,3514655),(868,3547451),(869,4722659249284775821338),(871,67103463356140921245327382),(872,1058470171944280203),(874,828762948696744074),(875,4612194984014522097681),(876,9335052420824926757018),(877,4722929496600848375856),(879,9187482952041386860713),(880,5111783787408652625982233968566452),(881,3514653),(882,138555109671094),(883,3383583),(885,8120705049),(887,623994323982908978705278910486),(888,3547423),(889,963872585308356635),(890,106115422683280),(891,220455571390504),(892,216059672625224),(893,3187043),(894,1139547611231617208),(896,3186987),(899,1040432681274704047),(900,3383599),(901,38689795660247138023440431),(902,211692274780913678),(903,1035937327380496551),(904,3547439),(905,3186995),(909,544999332492353592),(910,576510785451433998),(912,3547447),(914,1121496924475826326),(915,7505115550093248009750285254524978),(917,106114953126063),(918,70372704010266),(919,117659959230487),(920,1288149350664855566),(922,76473450493254742402875596),(923,1116998272919207993),(929,5111761502067953406028900836171802),(930,3187015),(931,3099395317538511470598),(932,3219787),(933,218258695880776),(934,3252563),(935,222656742391880),(936,224306345467980),(937,3285323),(938,8929061902373466005673),(940,3285329),(941,3318099),(943,8389353560),(946,8389353552),(947,3187027),(948,1878139591669481564),(950,1414180314733232157),(952,3383639),(953,3449175),(954,3514711),(955,16912179280),(956,1094495120471548039),(957,3383643),(958,1558296054712647739),(959,3514715),(960,37480131907821365445066780),(962,14020606488581078155356),(964,940872213068905544127873450024),(965,1135039062459736208),(966,14631010397),(967,3023201),(968,68727262290027),(970,126455515504777),(971,4206317070396749398031),(973,3449191),(974,3481959),(981,3416427),(982,3481963),(985,37480832969660159670714408),(986,9003105606939157643476),(988,563012083009781840),(989,623996742240588306150480822446),(990,1099011914909311159),(991,8590467128),(992,3416435),(993,3449203),(996,3506241),(998,1085498366912733360),(1000,4722911482202406191160),(1001,8892402600856377434251),(1002,12885655640),(1003,8634076146022420430995),(1005,70377133670492),(1006,238052857880624),(1007,15939121918748249817204),(1008,8228072111824878878862),(1009,20871036942),(1010,576529479565672540),(1011,3440768),(1012,157234122432534),(1013,576509136654090262),(1014,4722875449006535221296),(1017,9298240007917839073450),(1020,14832836817),(1022,8781695141208057888977),(1030,12550643836),(1031,1116992773347090489),(1035,981890282352779328),(1040,12803121379716247748700),(1044,576496490122526745),(1048,75264598474125007253766312),(1055,981886981938839634),(1061,1572993),(1070,1117010367815032890),(1097,4722830383870988599310),(1098,73448995856160250357997706),(1099,13208337187768711700553),(1100,1117012562409136157),(1101,9187451396604002271297),(1110,414381199000559658),(1114,69521204589670402100715667),(1117,8929174493463661822102),(1120,1121528812863414441),(1123,1094495120471548102),(1124,1360149213027319825),(1125,2629919),(1126,8486322008206566809616),(1127,102266997989527),(1128,157788509052976),(1129,1117024659184681049),(1130,157236270161942),(1131,10552654622728702066710),(1132,3547457),(1133,100617462104214),(1134,4722659247634971279374),(1135,3449209),(1136,3088705),(1137,10552672637127211581454),(1138,1094503917571219657),(1139,119311441690777),(1140,4464621029225822355481),(1141,544999332492476472),(1142,13872496542763753201752),(1143,1035947773545725979),(1144,76473745663672971351752855),(1145,1121523862846480534),(1146,1071984816164249615),(1147,3506304),(1148,10537279512),(1149,2351232),(1150,8590114830),(1151,3383424),(1152,3173164278885084381190),(1153,576509136183967766),(1154,8590655568),(1155,3383611),(1156,601710798259604159010306146443),(1157,9187573042176412975271),(1158,3099395317540793450536),(1159,576527280542253112),(1160,4722884455657577693222),(1161,824256599686439062),(1162,544999334170386520),(1163,1121514516997619865),(1164,74962256325246109491986630),(1165,8966117539901095993546),(1166,119311240405195),(1167,71334740879533037279838348),(1168,29058351118),(1169,1058448728514674830),(1170,11142297321521979711530),(1171,828762948495417479),(1172,76473524293741835720483018),(1173,616563963221529386191005606041),(1174,1441214007528063023),(1175,1058442681200550027),(1176,12885827631),(1177,16644243545),(1178,1292666692107460667),(1179,8191322754810601742471),(1180,157236270161934),(1181,11142315338119512449038),(1182,1094477525801844870),(1183,11437526296992653131814),(1185,109962371203209),(1186,119859250724886),(1187,126457864577158),(1188,8892402629997260824749),(1189,1062978716488294539),(1190,1085496714558021771),(1191,8228076619823022727334),(1192,157233853964302),(1193,67404514350054094482522262),(1194,2629947),(1195,1139543212648169641),(1196,38688024556625686398550030),(1197,1121523864993988761),(1198,76473745663671322218782898),(1199,16175161566),(1200,576496489652731918),(1201,864759304283488283),(1202,3121505),(1203,1121530463808848073),(1204,3514721),(1205,66526628028441),(1206,562999986569617456),(1208,120407060603014),(1209,4722780864069048614938),(1210,8781690607368437637255),(1211,3416379),(1212,75264635376620353927921863),(1213,707150362641645626),(1214,102814874558598),(1215,4612208486017445404701),(1216,8781690611216795689130),(1217,8966117539351138853014),(1218,3481903),(1219,3210026233591258021926),(1220,16644571318),(1221,12483526683),(1222,8590467120),(1223,589330793994077818007768629386),(1224,4722830383871055749134),(1225,9150566928850178768986),(1226,1040432131183337622),(1227,139103053766856),(1228,1117010367546597430),(1230,3416445),(1231,1121530462063755417),(1232,8966176092743834116266),(1233,213310893555784),(1234,8590688336),(1235,842269349062525062),(1236,8966085996559346221191),(1237,8781708627814328426662),(1238,1062978718233223343),(1239,1139547611231699122),(1240,1094504467595583658),(1241,8781474434036232544391),(1242,15503966383),(1243,1139547611231748312),(1244,1004398935782244491),(1245,1085494517078286505),(1246,1040432130981970062),(1247,8781492448434473517195),(1248,13208413754460270542886),(1249,72846562326922064265871494),(1250,74962293218737005958398120),(1251,1035930179346415643),(1252,16644964481),(1253,842274297670213779),(1254,1085498366644265136),(1255,3481969),(1256,130857655943341),(1257,623994324019996187069093912748),(1258,100065759207472),(1259,76171219038350535755694252),(1260,1116998273120780461),(1261,576519580135342127),(1262,563013731270271032),(1263,8486484158686758821927),(1264,19646963250823611354791942),(1265,1288149352678916118),(1266,16040878255),(1267,1918659564040838266886),(1268,32340684347767820887670790),(1269,1693419988129865753),(1270,11142315338119445266446),(1271,9150639008432972570679),(1272,13651153631026661179442),(1273,71939720181062681064751242),(1274,76170517976490847184847002),(1275,8892402596457726746766),(1276,4722659249284238884890),(1277,138550948733084),(1278,13208332681418425950255),(1279,3121467),(1280,209460924923930),(1281,1071985919098314891),(1282,8892402629995381784720),(1283,1071985919098216587),(1284,11806492734451232350225),(1285,8633913996085943459883),(1286,111834973357709642949214290),(1287,1071952929722843179),(1288,1071952928111419431),(1289,1139544862318485724),(1290,9335052420824927125704),(1291,8191340775256492564627),(1292,8191345281055680061587),(1293,130853629173902),(1294,1139543212648112304),(1295,1414193508872806426),(1296,9335174016363987919017),(1297,1121529364297031849),(1298,8006792252681929171110),(1299,1589829496293703727),(1300,1085497268072161446),(1302,136352328237113),(1303,1540348726211133462),(1304,138546586230899),(1305,7416487435123968778406),(1306,1711436585461702748),(1307,121510666248348),(1308,1085496717980688557),(1309,1094495120404332698),(1310,13577366650333239574576),(1311,73450729886136376067539078),(1312,999917328870465671),(1313,83571474096142),(1314,999917328870744214),(1315,999919527894032538),(1316,74962293218737005958660296),(1318,8191340776356541169818),(1319,100615380688935),(1320,1116998273120706712),(1321,100065759723534),(1322,9298280542513911234761),(1323,1117012566838542363),(1324,8634112159971199967296),(1325,819738704729866287),(1326,1117024661869609007),(1327,9187577558973267247304),(1328,1035929630799093894),(1329,5030488237823817948158127096774670),(1330,1116994972370542650),(1331,17833685210871661313736710),(1332,8855301942175141675030),(1333,8539496120686536751460355525763110),(1334,1094477526070509718),(1335,136905573081145),(1336,7261870236196289693586831184281622),(1337,1094477526070542490),(1338,1540297598853333017),(1339,139104060383445),(1340,8389558363),(1341,1121530462131003561),(1342,73450471757835527735664806),(1343,75264192524140601371189414),(1344,9335110969269954388122),(1345,133605831188693),(1346,157242646298646),(1347,1121530462063894697),(1348,136905573990569),(1349,75264524673617020665036969),(1350,576510785988304918),(1351,1288131758479573079),(1352,1094498968359362743),(1353,8670811983992216232071),(1354,1558314196654440474),(1355,1585403418477854812),(1356,32438948675598),(1357,833266548458487961),(1358,8590688344),(1359,576511335945879578),(1360,68725584314442),(1361,8195009592078595304595239553302568),(1362,1099011915513651410),(1363,157783878352922),(1364,8634076146574324023500),(1365,963870379573919758),(1366,15906275496),(1367,175930249584696),(1368,13356577748428912345130),(1369,1121523314097250473),(1370,8892402629997260972201),(1371,13356005721448725102666),(1372,208915598835803),(1373,1121528813870252208),(1375,8929066404873044705419),(1376,8590147606),(1377,1139547609419407541),(1378,8966176068551893532811),(1379,1040455773166362759),(1380,10552375363259330912270),(1381,3408000),(1382,70372703944730),(1383,68727597850716),(1384,70374851567638),(1387,93700237342093039540494358),(1388,100616656593031),(1389,70376328011793),(1390,101167352160406),(1391,172627285393437),(1392,12416549032),(1393,576509136654090295),(1394,601710798849949524908637053062),(1395,56221766037669437796352171),(1396,4722884429266077171738),(1397,8781474434036165386382),(1398,576491542320398358),(1399,999917878962176135),(1400,1121530462130856089),(1401,8486502191785355919560),(1402,8486331036855090659496),(1403,157236001693722),(1404,13208413754460270772294),(1405,824256049930616982),(1406,1896063827473743894),(1407,8486502194534135013576),(1408,601710797078850408706309668998),(1409,9187550532427432263849),(1410,1121529913046130869),(1411,15772475614),(1412,1053944575976423471),(1413,1396163716999209010),(1414,8781708621217057087630),(1415,1080966175620202523),(1416,1121530463808970968),(1417,1139547611231781084),(1418,66524816007216),(1419,616567590035877197583085789335),(1420,122608432824476),(1421,59848285179029953738506375),(1422,1080992019110232231),(1423,623997044361407791257462669479),(1424,1121529911972389045),(1425,576511335945691165),(1426,614085362801592058547415859383),(1427,8670969634721743126733),(1428,9298276039463033012434),(1429,626468692609219500911581560987),(1430,544999333566283856),(1431,8892389112049741201553),(1432,157244794028054),(1433,8191340772507713495179),(1434,8781713157805590659276),(1435,98417969029258),(1436,1121528814205984976),(1437,106115154428032),(1438,101167352135815),(1439,1121530462130938039),(1440,193519952724033),(1441,8389140528),(1442,16912195675),(1443,16644243548),(1444,16175128798),(1445,76171219038350535755956428),(1446,224855966539786),(1447,1842129483595890698),(1448,9187573055923462799573),(1449,70373106712624),(1450,119861331779735),(1451,195164521971718),(1452,9335137998015013798062),(1453,36574175471422335386771481),(1454,8228117150570334437518),(1455,9335174031209408176300),(1456,1121529912375287977),(1457,118209782145162),(1458,8486331036855090684078),(1459,8560262142083443318919),(1460,999920078252826651),(1461,1135024762164027481),(1462,8523395679382683443335),(1463,70377133736028),(1464,1360178899841269774),(1465,12013895848),(1466,8120893520),(1467,10134487066),(1468,9187577559522553233577),(1470,8781442908838840983698),(1471,71939720181063231424790694),(1472,1666466560019808338),(1473,37783101318056363772248104),(1474,1666430276203339874),(1475,3763460089243790032902),(1476,76473745650166570851860680),(1477,9335174027361318961352),(1478,71939572589096243238879400),(1479,596759038619039029267589882026),(1480,12766281925974237085811),(1481,28110181767801028426719238),(1482,999917328870269063),(1483,8781713157805590683853),(1484,981890282352779320),(1485,1071955679106105486),(1486,1085494518957662409),(1487,9187550532427432255689),(1488,8781474434586324058281),(1489,1085498367919333552),(1490,1071985919098462378),(1491,17531121683048928624328710),(1492,1139544311555875029),(1493,15680768390626126675982),(1494,1040432130579177622),(1495,6937420966373134871370592548429897),(1496,75264561580615967167668396),(1497,1085496717980950733),(1498,19194372122),(1499,15973703895),(1500,8966104026352293486731),(1502,8670960626972128403595),(1503,34457559077345613054541847),(1504,1071983720075436198),(1506,1585337445967921181),(1507,562985691509047338),(1508,8929066404872709161106),(1509,76473450479736795956920521),(1510,576511335207223318),(1511,1139543212648243401),(1512,73148203431966121018425546),(1513,576529479901085761),(1514,73148535482366097423524041),(1515,9298244509318174605513),(1516,999917878961135639),(1517,1666466566462398514),(1518,1085468127255675049),(1519,10134487054),(1520,9335169527061703000269),(1521,599233709365912283561411625098),(1522,1094477526137757862),(1523,102815948431406),(1524,121510733349021),(1525,32038452888361113923944458),(1526,589329584920792334981152489639),(1527,1139544862318362829),(1528,8929061901822569136274),(1529,136905573728345),(1530,136905372786861),(1531,891425033308082321392344514600),(1532,132505379938449),(1533,136903762043084),(1534,9150670557278186627245),(1535,8781695141208057913558),(1536,8855486616152975990952),(1537,1139541013624946888),(1538,1121523865061171353),(1539,130304208887976),(1541,626472924366146514227314466984),(1542,162179173138438),(1543,11806956639301940420673),(1544,7674638247921580048399),(1546,576524531696156754),(1547,1121515066753458342),(1548,21542158350),(1549,1711489362825191531),(1550,1121529912375042229),(1551,972895730300797011),(1552,16443654365),(1554,1121523865061089449),(1555,1121523315305275561),(1556,1932092074401251350),(1557,9335174030110903435433),(1558,1085498367650693201),(1559,1841985993033465862),(1560,1094498968963309715),(1561,9335174031210750632136),(1562,109412029908191688335450154),(1563,157233853972505),(1564,1067475172176052429),(1565,9335174031209609765079),(1566,76473745663681218024734920),(1567,1121529911972421813),(1568,1085489568872742976),(1569,76473745663681217957617864),(1570,73450729886136926427529384),(1571,9187573052624927908041),(1572,1085463729074946190),(1573,819738705199775883),(1574,623997044324505297010300420268),(1575,9335174029561080512725),(1576,8080516178031825715357),(1577,1121523865060548665),(1578,1842129483596013582),(1579,8191340768109532520602),(1580,75264524673629115225866409),(1581,16980123816),(1582,117657945956491),(1583,1842034374364004401),(1584,93696068076206599713513494),(1585,157236001693710),(1586,777460801234050365134383431720),(1587,36272091640008665385730100),(1588,121510599155912),(1589,8486484144393913065499),(1590,8966176086144348250251),(1591,28110587807869520008265734),(1592,1121529913046376658),(1593,842273747645841542),(1594,1139543212648243404),(1595,8892402627796627038377),(1596,1288079527045980215),(1597,102266796662930),(1598,1135043455740772441),(1599,1094477525197996179),(1600,1089990971155439762),(1601,74962256325246109492125894),(1602,1121523315305160857),(1603,1121530463137489065),(1604,8892402629997260775591),(1605,12618090910408166268950),(1606,12618090910408166268998),(1608,136349643440220),(1609,11142090152090762821673),(1610,9335174031760506552529),(1611,1950089428668301334),(1612,1139543212849496237),(1613,76171514204273961841655988),(1614,1121528813870252205),(1615,4722875446808048959536),(1616,38689574096640875436392466),(1617,8191327264457341853834),(1618,842273192118280246),(1619,819738703186042934),(1620,1058448728716075162),(1621,138548935131224),(1622,224854087524358),(1623,111225640025577860217970735),(1625,1747432393037717551),(1626,222657211752454),(1627,409875948964806685),(1628,1819489987075645487),(1629,102816485294234),(1630,133605831155925),(1631,1071953480082743435),(1632,4612095889978306191377),(1633,1094503917571219669),(1634,4722848400468722704410),(1635,981904030141407378),(1636,188572150399041),(1637,3911052058430999224326),(1638,8120705080),(1639,8781695141208057569449),(1640,8670987650769452613770),(1641,1860035030454779926),(1642,1121529913046163637),(1643,1085494515534741673),(1644,106115422847144),(1645,12953542824),(1646,8781438404137957015686),(1647,157236269916174),(1648,9335052420824927109274),(1649,6789226060328886296602),(1650,9150670557827942441133),(1651,114912589840528),(1652,1135012671227568284),(1653,864787345924284551),(1654,98416425255046),(1655,8966135548799832473746),(1656,14020102025498824892461),(1657,8781492448434943303819),(1658,8486502191235264069766),(1659,842273747041968275),(1660,1094498968963571890),(1661,1094498968963571893),(1662,73450582456316567458594962),(1663,1697181528371671154694),(1664,16175055023),(1665,1040432681274695830),(1666,8892402627794412347534),(1667,71939609680754869359984774),(1668,589329282504820461436558229638),(1669,1135039063399309484),(1670,67404514359065691985125515),(1672,31131758528153741401669642),(1673,37783101309035418944249882),(1674,157240632500238),(1675,576524531696025650),(1676,576487143736950822),(1677,11437499272096421175334),(1678,70730351788215666627207306),(1679,1040455772025512102),(1680,7674638245172531814415),(1681,55012618834602977764950150),(1682,1071983720074961031),(1683,1139547611231699154),(1684,6899911046515867697290),(1686,1414162722278776874),(1687,8634058074443668545626),(1688,16175054894),(1689,13651113095330943262770),(1690,9335174031210079281335),(1691,139100771745960),(1692,1071985919098724522),(1693,9664061455),(1694,1094477526070108243),(1695,842267148361449518),(1696,1540279456911474743),(1697,1121496924475957398),(1698,8781690634857772146863),(1699,824256600088977543),(1700,4722884447410435317786),(1701,1085464278964977830),(1702,102816283992218),(1703,1116998273120755879),(1704,8781690634858845749382),(1705,8966189605742343676070),(1706,1071958427885191337),(1707,995415378779332754),(1708,139104597278893),(1709,9335169526511208620205),(1710,9335124487216131694765),(1711,1139539913509036205),(1712,15772401839),(1713,824258249557745814),(1714,1004420377198420115),(1715,106113408557071),(1716,67103315980378056556748938),(1717,1099011915781652655),(1718,1062978719843737770),(1719,122608432824464),(1720,7261360160768925175141195842125895),(1721,1085494518353567920),(1722,833266548525547670),(1723,837755298839748666),(1724,1139543212648366256),(1725,73450730043779953600913542),(1726,8634076146023963771018),(1727,968374537145409671),(1728,8670987648018593210506),(1729,1058473471284658342),(1730,138553096110173),(1731,1121528812057993369),(1732,15827824379233628250182),(1733,16175194339),(1734,8486321992267675230262),(1735,136905573990581),(1736,8781483441785578791054),(1737,1058470170803527855),(1738,8781708627814932406441),(1739,67103352950441142543122578),(1740,8781442908838773792903),(1741,788210208870621318),(1742,96217066512527),(1743,6494042137350181625991),(1744,788223404620783751),(1745,1085473075192242328),(1746,1004399485672153223),(1747,106115422888111),(1748,1085496717980590253),(1749,9187577558973266985127),(1750,139104932790453),(1751,8670969634721742692491),(1752,1067475718978773158),(1753,132503030800430),(1754,8781704123665549222057),(1756,21475369016),(1757,1139543212648267957),(1758,1121528814205984944),(1759,67103500542408130997485714),(1760,307042983687456023622700843014),(1761,8228225256203448934566),(1762,1121530463204679849),(1763,1414189110826254383),(1765,100064148774938),(1766,13355929156955920621615),(1767,616563963369134864528970277043),(1768,16913465473),(1769,35737819283481),(1770,106115422953655),(1771,136353804386393),(1772,14362542169),(1773,134704335896755),(1774,8892389088408227872910),(1775,9039854957905986379926),(1776,8597218688323234226386),(1777,1071953480082833547),(1778,9150233644881339097135),(1779,1071984816164249742),(1780,76171514199768713148104873),(1781,9187478466036227449016),(1782,1044952773643403353),(1783,8634098642579275219111),(1785,819740898048262171),(1786,75264635318068610969821394),(1787,119311374590104),(1788,175930249584688),(1789,4722929499351238279256),(1790,75264635367608206870896850),(1791,9298276039463032750258),(1792,73146875099735434166681735),(1793,102265051635847),(1795,13208386729564038815782),(1796,71939831077705953421156518),(1797,76169411027718040785748122),(1798,119860794843274),(1800,3506368),(1801,6125867125761287662362824324538382),(1802,101167351849095),(1803,75264635363083714307678375),(1804,75264635363083714307678358),(1805,12885082126),(1806,8781713157805590659281),(1807,16309174453),(1808,9003105614086855344295),(1809,16979959866),(1810,76171182144862937689718954),(1811,1058470172212715693),(1812,4722888963655520280626),(1813,981870491076845706),(1814,8892389086209204658342),(1815,1121528813870055513),(1816,1085494517749383337),(1818,968375087236792473),(1819,76171477315281164759933111),(1820,134698563936363),(1821,9335174031208602861721),(1822,842273747646120104),(1823,1135041812513841332),(1824,1585337445162647569),(1825,238052857880632),(1826,113643749955257346237980728),(1827,9335110967619747274927),(1828,1099011914909573335),(1829,4722911482202137485337),(1830,14563672144),(1831,8670969634171383144587),(1832,160950038792278780000107315206),(1833,8892402627796895400081),(1834,6899906535768945041562),(1835,8892393620597640659089),(1836,1094507216642728117),(1837,842274297670353043),(1838,1094477526137757831),(1839,6899911046515666509959),(1840,101716906614955),(1841,8389263389),(1843,8781492450084345192587),(1844,105560700100625),(1845,68727060570129),(1846,4722929499351238410332),(1847,76171182144862937689759914),(1848,626472924476808980763803721880),(1849,213310893596689),(1850,1040432681274720431),(1851,8523238036351483216022),(1852,73450914551757489952866442),(1853,1135026965750349888),(1855,3408064),(1856,9150449853946866901047),(1857,71939166783244619765596315),(1858,9298280542513306992820),(1859,11437499272096421175318),(1860,1121498024323219628),(1861,136901614297260),(1862,1080983769819512859),(1863,1094495120404078731),(1864,824254950418882710),(1865,76473708761184222754242733),(1866,14967038042),(1867,8892199934474763706503),(1868,139101174399144),(1869,126456051392551),(1870,11142342363015744405542),(1871,9335174030111171772608),(1872,70730204065627240038522894),(1873,8486186851289478258711),(1874,9150620988537844391975),(1875,576510784042360857),(1876,1094495120403939478),(1877,1058448728514699406),(1878,119860794843279),(1879,1094502817254269082),(1880,1085498366912831664),(1881,1396163716999208998),(1882,8781447412438468468878),(1883,1441222257086570543),(1884,1441222253865263129),(1886,1819518574713471015),(1887,1121502422369714342),(1888,118207768879242),(1889,1121523315305357481),(1890,623997044324505296460544606380),(1891,222654258888719),(1892,4722659247634904170513),(1895,109412398870107956040917039),(1897,136901614207129),(1898,1076485117055426698),(1899,8744797145060078903469),(1900,157233317101585),(1901,222659493994568),(1902,175929981149209),(1903,601710797078850408706309669009),(1904,297140974715081595626671513649),(1905,747805852612901954708832616486),(1906,98967926202513),(1907,224308761436232),(1909,1040432681274515591),(1910,6863017558368784269427),(1911,614090803816416128956676489358),(1912,36573105438660073663946796),(1913,1058466322579603590),(1914,824257699600760999),(1915,16980074664),(1917,8781708649254805168267),(1918,1914089222441812010),(1919,1585335795895197713),(1920,8523413698179507732623),(1922,37783396483989686670753832),(1923,1135029712113606742),(1924,213858971246598),(1925,1121530463808970936),(1926,5111783787106347402141972267663531),(1928,8892402629446632841386),(1930,8966135553199758000274),(1933,1071953480082833423),(1934,4827792911429812183138106617438374),(1935,792729753094307879),(1936,12953387165),(1939,213858702778378),(1940,16979919005),(1943,34155253821948813988233265),(1946,14966014038),(1947,576523978181894170),(1948,13872496542763753201720),(1950,981890832175677456),(1951,68727060570159),(1952,891425031574052344718489354278),(1954,238050374803470),(1956,2176950012070290743302),(1957,8276109519629990815796426610901030),(1959,950361788171845811),(1961,1085497268340654256),(1962,1139543212648169648),(1963,1918673077040220094479),(1965,1089998668676251814),(1966,1121528814004240556),(1967,532536),(1968,73451025250240728497700998),(1970,8781713157803979694253),(1971,132503232192657),(1972,623997044361407791257462661287),(1975,824242854582894726),(1976,1612380482799722566),(1977,7583834159),(1978,1121523314298642585),(1979,576519582752784426),(1981,1010267275345448851108805279782),(1982,12282405030),(1983,8892402629994106716329),(1984,2398310943704054120463),(1989,6899906536868456636566),(1990,157242377297934),(1991,16643727447),(1992,70373106638865),(1993,1135026963334824016),(1995,824242854582960266),(1996,102815881297948),(1999,235851083079706),(2000,102816418168989),(2002,12987642871347533578327),(2004,194069641224206),(2005,1121530459982921820),(2007,12214525975),(2008,1117015313335664729),(2009,16107307089),(2011,2064513),(2013,16912711773),(2014,136343804387383),(2015,623997044324505298112966164652),(2016,16443080872),(2017,134705812177063),(2019,1049439880529387670),(2021,106114953125934),(2022,14630756445),(2024,9187577548526832779416),(2030,76473745663672971553325268),(2032,9335174031209408135340),(2034,3099395317540994605066),(2035,576519580135317530),(2039,1117015316020772951),(2040,562999985562935343),(2041,9150404794861318774800),(2042,8892402614602017669289),(2043,131951060058200),(2044,131951060058204),(2046,8781713157805120503947),(2049,157242646298638),(2051,76473450479737343095160976),(2052,100616455241785),(2053,129359785358014605865205775),(2054,1121528813870317752),(2055,981902378725490711),(2056,70374851715098),(2058,119857237680263),(2059,6899906534668695126150),(2060,986391133134340230),(2061,120409073868934),(2062,134702188298408),(2064,1121528812863299737),(2066,28110882991803498058055720),(2071,1040455773703315625),(2072,1121529912375025817),(2074,131957099831405),(2075,136351656190009),(2076,1121530463137374361),(2077,532528),(2078,1135035763588415581),(2079,8707921672963121168558),(2080,9003105606937009922230),(2081,9003105606937009897652),(2082,626472924366146531820909822121),(2083,1396214294466838550),(2084,990912328102002771),(2086,9187573050975391776947),(2088,1558304301049856011),(2089,128105185681579),(2090,108203104088588605979025455),(2091,157234122432526),(2094,1966209),(2095,1121523864994062489),(2097,157244525559822),(2099,2031745),(2100,1288149352678916110),(2102,1135024764043100249),(2103,16913399937),(2104,11142887365091176865806),(2105,8855491099955487432747),(2107,8965959893569615552647),(2109,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c297854708ad 0xf2c34e81090006 0x8641e783f30cfa 0xcdc19c82930512) (w 0x35400c82cf00aa 0x115e01f8273052a 0x5dc285c34302d1 0x115c3f9852d184e)) (q (w 0xf2c34e802d0212 0xfcc06a82730cfa 0x86419c8337079e 0xb3c00c803f00aa) (w 0x42614a82930512 0xf2e41b8a8d1141 0xf2c43682410a19 0x41bc084849101aa))) (q (q (w 0xcdc1e783f31b0a 0xfc02a82190672 0xb3c14a82930032 0xfc02a84150512) (w 0xd1c425814c8797 0x35408484910796 0xce419b83cf07e6 0x6401f80550432)) (q (w 0xa541498289059e 0x42649888868033 0xfc02a8019068a 0x220412086da8033) (w 0xfe443888d10da 0x15634e81f10fe5 0x53616d8c9b0349 0x7c618685791d09)))) (q (q (q (w 0x5a21e5c23516a5 0x53418783091f42 0xa5400c800303e2 0xd0c0b5414d8512) (w 0x7ac2c489531f42 0xa2414a81f1029a 0x66c58f414d8032 0x7ac4a989b91a1a)) (q (w 0xf3e00c8289052a 0x641448e8905b5 0x105673b8f6887e7 0x6414a83f3059a) (w 0xd0c084884087e7 0x5360a683cf07e6 0xc340f8841505b5 0x64144829502ee))) (q (q (w 0xf3e31d89e883e3 0x2e821f9d06f1675 0xa2434e817704aa 0x37441a183371676) (w 0x7b46b64289868e 0xd1c0f88288882b 0xd0477a42898686 0xec03e870c88af)) (q (w 0xde472d807b0396 0x12e407e8c5d02ce 0x19ec23d864d068a 0x6ec0da8e85184a) (w 0x2cf44208cd902e6 0xb416c80d502f2 0xa2475f834308ae 0x2cea01dc3470612))))) (q (q (q (q (w 0xec22b83471ba2 0x375414482d70686 0x1a745db81048077 0xa2635587d081fb) (w 0x2a0c31684c90f69 0x634182894e8993 0xd54182c17704aa 0x3d147d8454786b2)) (q (w 0x1aac5ba869b14ca 0x1996591882e8c17 0x1b6e17f82ad1c69 0x9cc146876d1071) (w 0x1c345da82d88e1b 0x1e4c20e86f10d92 0x199424b851912e6 0x358a332c12905fe))) (q (q (w 0x1b6c332470d851a 0x151c4458dd102c2 0x151c6e88c908ccb 0x2d1442083050cca) (w 0xec42d88410a8e 0x1b6e01d885a8ccb 0x191238cc69d1435 0x1c642a38dd100fa)) (q (w 0x151e42086650db6 0x19961ac8fb711f5 0x1a7450d807d20ad 0xec1ab882d10b6) (w 0xbfc56e46658cca 0x1e1c5e2882c8db7 0x1c6624b8a850dce 0x2232379c6f31581)))) (q (q (q (w 0x222c6e886f30e32 0x3541aa83530076 0x3eec0a447198db6 0x3edc3798a8f111a) (w 0xec38c8b3f020e 0xd4c1aa86db01aa 0x37ea083c2ff0572 0x374445388a31f62)) (q (w 0x387c59f888b0a8e 0x120423d80f51e0e 0xae408384630a22 0x1b6c10c835506a6) (w 0x41c3328304820f 0x1a745458264820f 0xc2408381771082 0xcc09e88868293))) (q (q (w 0x4f608388410292 0x10c35283591119 0x4f609e81071082 0x10a0a4c0d519c5) (w 0x4f4083884120ce 0x9960838b3a827b 0x419c17fc0331f6d 0x41ba132c265060b)) (q (w 0x4f6132813d06aa 0x2b82132c4e9008d 0x349432d4353836e 0x66c2f48d510006) (w 0x11644e684b88a8f 0x12e62f08f0b201a 0x2212135c06704d5 0x3584443888d0f22)))))) (q (q (q (q (q (w 0x18d4158817706b2 0xb6c16c8e19031a 0x55a32dc09b0612 0x9cc169822b00fa) (w 0x38e470b415781aa 0x358444281571d7e 0xd5c446882d0412 0x26c184824f06b2)) (q (w 0x55e443885b0cb6 0xc240c68fc11c2d 0x3002332c1570136 0x305c158867b0766) (w 0x3afc18482550e56 0x376436742b18136 0x220426d843310fe 0x52c0a98fb307be))) (q (q (w 0x22341b2816302c2 0x2bf43f3414b90b6 0x21fc248862d0826 0x52c47886fd0c96) (w 0x3df41638d610a56 0x55c33282b10e0e 0x196c06a809b0612 0x5dc0c68b7e8297)) (q (w 0x41740a58b3a82af 0x26e6e8809a8297 0x52c42083050085 0x1df430c8ab88087) (w 0x5260a48ac08563 0x10e0a58d010085 0x10c083813d1675 0xfcc083c3470087)))) (q (q (q (w 0x7c422b82d68297 0x26c184814b0686 0x26e021803b020e 0xb6a083c54b1639) (w 0xc2475f814b8032 0x21fc18286ce858f 0x2a445aa84772036 0x35472f869d1b16)) (q (w 0x124401981f105b2 0x26c1a182c71216 0x1a7a0f8c3090086 0x2ec402181f10076) (w 0x113c04d80430686 0x277201dc0430076 0xd3c446834d1f76 0x2d240b88af505be))) (q (q (w 0x18d401d886d1a02 0xa5434f8d8b0c5e 0x406c367887e8087 0x3545aa84771bda) (w 0x397416c85791182 0xdb476e82df1116 0x5dc42588ff0e72 0x362c5488e590086)) (q (w 0xec4368101052a 0x9ac539409b8d3e 0x38d40048f150276 0x26c40a830b15b2) (w 0x3964282804302ee 0x257c6808b491b16 0x10e14a803b0d3e 0x9e014802714d9))))) (q (q (q (q (w 0x33da04dc02120ed 0x126c38d41f18412 0x3a3c65a888084d7 0xb1e06a8c5d02b2) (w 0xc16539820906a5 0x21f40ad84ed0dd1 0x30641b6882b10e2 0x3b5454843099096)) (q (w 0x1c67b80c103e2 0xb6418282dc8183 0x153c51f41f1852a 0xb740f880c313ca) (w 0x30614a80050182 0x38c40a8d6910fd 0x1c0c35c815901ae 0x1c2474e8ee3009a))) (q (q (w 0xdac0fd87390dce 0xacc120817712b2 0x2c2c3888710da 0x2984295870f0006) (w 0x212c4f2854f1082 0x1a7c02183290076 0xb640db82df02f2 0x7c408a829505ba)) (q (w 0xd4e2d685ea860b 0x19d42468f1509ae 0xcec1a782150842 0x9c54881f10182) (w 0x18bc15a8177033e 0xa5416e82d9036e 0x25fc41640278d3e 0xd3c440886d111a)))) (q (q (q (w 0x240bb81330276 0x304021803b004e 0xb740db81f10d3e 0xad431a8a910826) (w 0xa5416c83050c5e 0x22044bf888c804f 0x25f480d882d069e 0x9c0cc886d02ee)) (q (w 0x18bc2098635056a 0x7c40db83051522 0xa5401d82dd05b2 0x406c16f8e5c804f) (w 0x13b439c888106da 0x22340ac86e90dce 0x454425886d105a 0xd3c14a834d1c16))) (q (q (w 0xc1606a803b02ea 0x3df46b58e210349 0x29a21efc1730572 0xd4a1f9c84b13ca) (w 0xfcc317869305f2 0xec099806506ce 0xf7c021830501aa 0xcec08a82950d3e)) (q (w 0x1a7c0608009004e 0x2b140f585ea80cb 0x3040328a730012 0x62a032c69f0086) (w 0x29cc0e582c70dfe 0x25840ac8087022a 0xdac39c86e70e12 0x6545f282df0616))))))) (q (q (q (q (q (q (w 0x5dc00482410352 0x17a4420888710da 0xaf41ef80650a62 0x30414a803b1096) (w 0x1a7c013830501aa 0x34f453a40658086 0x1ce424d87710e36 0x904186836b1116)) (q (w 0x21b40bb881510fe 0xb7c01d884b110e 0x222a099ce5d1082 0x21fc31a830d04d6) (w 0x35ac4368177102a 0x3e416f82b30266 0xc140328e5d01e2 0x1a7c02182950076))) (q (q (w 0x38a443c4027804e 0x10e425887510e6 0x23b2032c4ff17c1 0x2c6c0b54133892e) (w 0x9ae2f1860e8317 0xb5a163c4970a31 0x395c401414b8296 0xbe6120823f1166)) (q (w 0xb52135c57904d5 0xc1607881930616 0xd4e0c9830d0295 0xdae328842f0c61) (w 0x212a1efce750059 0x178c3e9413d827a 0x1086288891a87e7 0x354a227c0330cad)))) (q (q (q (w 0x3f426444578bca 0x126e3528bc488ef 0x1902264c3010b41 0x1ac475b44d7800a) (w 0x14162f4897489db 0x18122a7c6af1c81 0x177c78845a18d4a 0xc609e80308b5b)) (q (w 0xf22f5c5e9199d 0xde449b403d8d56 0x17ee35785fa8c0b 0x282230cc0071a39) (w 0x85420a46418d5a 0x195e1e18b2a882b 0x327a32dc3191515 0xdec57f46658d5e))) (q (q (w 0x1a4635186908d5f 0x22d2351c5e3171d 0x1a9c1f140c7818e 0x1b6e0198e9e87c7) (w 0x1ada2a2c5e10a89 0xdec02d46b7a0de 0x1b161b486c480b7 0x10c2379c6b1181d)) (q (w 0x9641c944318572 0x17d635985f48727 0xbe2358c6b10e15 0x1acc5e942f9846a) (w 0x1ab63568a6a8dff 0x226a01fd06f007d 0x212c1b746b38d66 0x1b9c39c836f86d2))))) (q (q (q (q (w 0x179c117470b82ba 0x198401e471983da 0x196e0b8865a807b 0x1cd2354c6a90cb9) (w 0x1a84736471b8bbe 0x1a9e35387da8d43 0x242239ac3031815 0x102402d476d800e)) (q (w 0x8fc468815a80b7 0x12c43bc44098106 0x1df60af880a8ee3 0x334a3e8c5750a55) (w 0x13c23e9c7390922 0x95c0b544f18276 0x201e11a8f1a8fe3 0x2102405c625090d))) (q (q (w 0xeac083481b831a 0x41b4731844a820f 0x2fd476243ab920a 0xec6b7482f8bc2) (w 0x193434f8bf9106f 0xddc10a820f0c1a 0x20e65fa817102ea 0xfe4421c84b1209)) (q (w 0x1682433c4910076 0x21c443a8859144e 0x25a428e486f90fa 0x330444f47338e66) (w 0x200e6e388b91006 0x217c11f84e90a19 0x1ccc401886b0fee 0x200e433860c8e67)))) (q (q (q (w 0x20e433e8215041e 0x122c359906c9073 0x361421f85170922 0xc414980191096) (w 0x14441d542938076 0x210401d884b0526 0x1c3c1a68c45005a 0x1a7c0b88bf50296)) (q (w 0x83c30683f91072 0x2fd40b88af5042a 0xec4258b088527 0x2bd41398c451082) (w 0xa4c2ef8bf502e2 0x3854053816a887f 0x52c1a68795034a 0xa4c300843f06ee))) (q (q (w 0x84c10781750076 0x21ba109cbf502e2 0x1fe45fc84d90e66 0x24741fc84911096) (w 0x116430882730076 0x18242ef869d0d02 0x18a44208215041e 0x3a146228af50cf6)) (q (w 0x5c45fa81750426 0x362c08287b48427 0x29dc2bb8eb1132e 0x192c37e810d1626) (w 0x5d4109834f06ee 0x8545fa820f02e2 0x83c2f188028427 0x23a149c213042a)))))) (q (q (q (q (q (w 0xb4c319437797f2 0x19341bb443f8916 0x377a26cc1990cfa 0x19f4680843f0902) (w 0x35401d8e1a887f 0x144c26f8ddb05b2 0x14ac3e6843f1a02 0x32fc4a6806106fe)) (q (w 0x19f4326894709b2 0x6645d18bf50526 0x824624807d1a96 0x85410985e30c1a) (w 0x399c0044293841e 0x178c14982951cb6 0x83c1048d4b0332 0x233c31842138426))) (q (q (w 0x10fe32689788527 0x56c746824120e1 0x220226cc6e70e12 0x1cc4374888d01d6) (w 0x281c755451790b6 0x348c1088b728c03 0x6440f78a071362 0x2b1c68f80090336)) (q (w 0x14a421b847f0c5e 0x3602108c69d154a 0x16746aa46018c02 0x38342d546b38c12) (w 0x78c4a682530c1a 0x13d41bf45ab8b96 0x38246f185d3127a 0x1824024838d0722)))) (q (q (q (w 0x15c412c89bb0322 0x3ac39d470f8d3a 0x24d449c47339bf2 0x1ed602a8d808f2b) (w 0x8ba2eec5dd1669 0x181a3e6ca071cde 0x172470e860d20a6 0x8c24548039a72)) (q (w 0x206406d884c9073 0x209406d885690cf 0xa421e811290df 0x3cc245801d0046) (w 0x21ac591883c887b 0x21b437f8879914e 0xbdc43440ab8156 0x144428b48119022))) (q (q (w 0x22461748f5e911f 0x220444dca791119 0x1444216862d0c6a 0x129414448a39752) (w 0x1dec1f6888c8513 0x36144c98a970f0e 0x157468381911f42 0x2ca46e8841308fe)) (q (w 0xa5445185110d3a 0x17ac0e08b0087db 0x1a7457245eb8322 0x15c46448554916b) (w 0x1a741a785d302ee 0xdfc3008d089187 0x1a746ae88b502ee 0x22d614a88a30a22))))) (q (q (q (q (w 0x18a41c68c830915 0x3f434e85d906fe 0x12947258848871b 0x18d4468c8151116) (w 0xde448c847f0c5a 0x3ec34e89c9071a 0xdfa476c299052a 0x22d44768b9d1186)) (q (w 0x122a1f6c3ed1146 0x142a45ac62d0ce2 0xfb408181771f42 0x3e84679816a87db) (w 0x5dc016869d0686 0xb42f583ed127a 0x20b21f6c69d07da 0x1c7c3638507069a))) (q (q (w 0x144406d8881208e 0x212434e855d02f2 0x65c0bb8815052a 0xb434e83910aba) (w 0x130a0cbc3ed158e 0x220444684e91042 0x454317863507db 0x15b428884131a9a)) (q (w 0x1a74319847f0aa6 0x79c73c450b869e 0x197c285869d1406 0x6ec0bb8d4d069e) (w 0x18bc23f85530aba 0x144434e81970c66 0x15b41f641979146 0x18d42098541135e)))) (q (q (q (w 0x18cc23f85530c5e 0xfb634e8511032e 0xdfc1f682091341 0x6ec0bb88a3173e) (w 0x18cc23f855d0aa6 0xb419343ed8d3a 0x142e01d899505b2 0x19ac27384e51de1)) (q (w 0x2204424888b107e 0x15bc4e487e711be 0x5aa2b7c55f0732 0xd7c64c835917f2) (w 0x5dc0fd856f1232 0x1a742ae85530376 0x142c288841308fe 0x11fc2a9855d0376))) (q (q (w 0xfb46ff84810d3a 0x228c319862f0c6a 0x1ccc42d43ed832e 0x13a44b5450b9102) (w 0x2234440888b102a 0xb3401884750cfa 0x66c0168ddb1082 0x11fc21b829b0aba)) (q (w 0x1a74288819707da 0x15740ca81771ab2 0x10dc23f8ddb0536 0xfb40cb80fd0d3a) (w 0x2054275896a8adf 0xc4440888b105a 0x17ae288802d1082 0xd7c104820f1302)))))))) (q (q (q (q (q (q (q (w 0xb6a38fc69d0c96 0x15542ae8673090a 0x152c34047338d3a 0x22d42a9482188f2) (w 0xb4c1668821116b 0x1cce316869d0e66 0x40bc0ca844105b5 0x1ccc32f871f02ee)) (q (w 0x18b41f688a30d3a 0x272446844418ade 0x7d455387308e3f 0x71c089871e8e67) (w 0x192c31a81770ae2 0x34ec75048c38aaa 0x83c5fc822d1082 0x16144018c990412))) (q (q (w 0x9cc461817106be 0x16165e0837f0c96 0x7140bb83590641 0x15542ae84790b0a) (w 0x2e445185110d3a 0x65c2208cef017e 0x15bc316864b07da 0x40bc74c8d4e8643)) (q (w 0x32641bb8a1a8b0b 0x32221bbc1770342 0xdfc2e983770ae2 0xb438f4377973a) (w 0x232c398471f8322 0x216c04e880f06da 0x286c03e808f10da 0x246423c858506b2)))) (q (q (q (w 0x357c1c6837906be 0x272438f81770342 0x1a74325832106ee 0x18b431a88a30a22) (w 0x2fc05c8007000a 0x65c2b7844119de 0x1a7445a40b987da 0xd5c03e888e8643)) (q (w 0xc7c1bbc69d1436 0x1b2c436438d8342 0x1616837885b03ea 0x30142c2815f19b9) (w 0x684288869d071a 0x175c4a4438d85be 0x6842a58821071a 0xfda0d0c4790d3a))) (q (q (w 0x27cc0478075013e 0xf4407e869d1b62 0x344c41640758a22 0x221c0fa8885111a) (w 0xfa1c6c51110b6 0x1d4420838d06ae 0x82473c40758a22 0x6842aa856d00ea)) (q (w 0x2e7c0bb837f0642 0x2fc05c8b290206 0x11046778005000e 0x9cc2b7862d0c6a) (w 0x144434e819707da 0x85459a40759146 0x1a740b8858106f2 0x40e5b7883c8173))))) (q (q (q (q (w 0x1bb20cbc11d1101 0x40c0cb815b1756 0x11fc004802b00fa 0xcdc3198481086e) (w 0x41bc6c2836500aa 0x72c338890b1082 0x5dc0e3869d1c4a 0x1d406f86730172)) (q (w 0x41bc52941038a22 0x1cc10b8b34832f 0x65c03e8d3b014e 0x5dc0e381c10206) (w 0xb442080b913a6 0x2e603a85110d3a 0x22844328ea7103d 0x78c5c6410390a6))) (q (q (w 0x414c73741a182ee 0x1a740d042178d3a 0xabc2df80d28343 0x22843ca88648643) (w 0x1ddc4404365917e 0x57c1f6cfb3071b 0x65c76081130642 0x1f428880df1146)) (q (w 0x6ec0e38de71bc6 0x19cc05c82170342 0x37c34e80750ce2 0xfd41f585a68173) (w 0x29c7fb42178d3a 0x95c7fb43eb80fa 0x5dc4e9821707d6 0x12445fd8d3903c6)))) (q (q (q (w 0x1444837869d0d02 0x1a747308e6e87d7 0xfd46c881a087eb 0x6fc0bb44418d3a) (w 0x250c69c823103c6 0x256c1f58bfb095a 0x1a7403e84410d02 0xfd44ad816c87d7)) (q (w 0x39bc103872b04ae 0x256c52944418d3a 0x31c319454ba0de 0xc74529456f886e) (w 0xfac22081a10a96 0x65a1f5d06f00ea 0x274c0e183f51a42 0x14440b885dd042e))) (q (q (w 0xcdc57341978d3a 0x65c34084750c66 0xb434e81711c4a 0x5da0cbc3eb1082) (w 0x65c0bb8ba50412 0x334205cc69d0172 0x1543da8197966e 0x2e46ff865f2086)) (q (w 0x5da05cc8a30a22 0x1eec0f3821786a6 0xa543de8cd10012 0xec1b1435380aa) (w 0x2e42ff835307d7 0x82428888a300ea 0xd8a1a9c69d0fe6 0x14443da83f59c4e)))))) (q (q (q (q (q (w 0x2e605c803b06a6 0xd4e34e87cd19a1 0x1ed4821803b07e9 0xfd605c86350a22) (w 0x2cdc02a83eb2085 0xfd4317869d1c4a 0x2e9202ac0b90c6a 0x65c02a869d03d2)) (q (w 0x2e431a862f07ea 0x16c0b640558a22 0x196c1bf8bfb071e 0x172c0bb88a3005a) (w 0x15434e8803166a 0xa6431940b98a22 0x1c445b84197886e 0x24469d87930056))) (q (q (w 0x11d4240805b08fa 0x2ca46e88037071e 0x65c00480b906fe 0x228c66881f30396) (w 0x200c59a85cb02ee 0x210401685110d3a 0x2b141b1402b80aa 0x2cd42e58a030076)) (q (w 0x1a7402a85111006 0x374452940378056 0x196c0b640919a76 0x11d423f805b0122) (w 0x228c1bf802d1082 0x200c59a85cb02ee 0xdc34e80550a22 0x122c0de89c28123)))) (q (q (q (w 0x2445948bfb0d02 0xdfc2bd803701f6 0xb40158003000e 0x172c0bb80751146) (w 0x15434e8803166a 0x2fe40b6402b8a22 0x197c6c3865b04d6 0x180412c88a32086)) (q (w 0x2cd42e581770056 0x1a7428880551006 0x241858cea806f 0xec1f985ff129e) (w 0x96401b818d0462 0x2cd42e581770056 0x1a7402a85111006 0x23040da8dc28057))) (q (q (w 0x1a746f48037861a 0x2460da8afa80ab 0x2444eb81c51f8d 0x1a7402a8b290902) (w 0x1504377405582e2 0x210459486810abe 0x55c06a847b0902 0x144434e8be505b6)) (q (w 0x228c015805502e2 0x22047f8888c8173 0x55c420803110b6 0x5c434e830d1c6e) (w 0x223479f888681f7 0x21040f9c03103d3 0xac02a818d04d7 0x29f454840559146))))) (q (q (q (q (w 0x1a040e080b8871f 0x12043198b29059e 0x2e602a88a308f6 0x2e404880fb05b5) (w 0x156015851100aa 0x378c11880230011 0x19d424581f31082 0x228c34e862d1652)) (q (w 0x2205cc2db0bfe 0x1a746f1823119d6 0x17fc187826b0076 0xee448f40fb85b6) (w 0x7e41058017081e 0x38241e88009011a 0xb46f18231045a 0x11fc07d83270afe))) (q (q (w 0x144434e80b908ea 0xac03a88a301fa 0xe3c02a85ff0076 0x382401640b985b6) (w 0x3ee34e8327138a 0x5b20f9c03b02d9 0x5dc07d830f04c6 0x1d4451869d0172)) (q (w 0xe3c02a803b0056 0xec6d140b985b6 0x2e207dc253005a 0xd9205cc0550622) (w 0xc403e870b0482 0x210441b8ced00da 0x8242c0822d0762 0x1d434e8213041e)))) (q (q (q (w 0x3541c7803b0a22 0x1a042ed805502ee 0x2ca423d8633059e 0x3e407a88a30902) (w 0x784119406d8172 0x120431940b993e6 0x13a441f41e185a6 0x1e54431420b9102)) (q (w 0x82c4464213913e 0x4f4288862d0826 0x18a4343848a8417 0xc3c48b84b112b6) (w 0xb40cc820b0cbe 0x1b40f080751146 0x5b46cd8a1a8417 0x7a2135c03b0332))) (q (q (w 0x210401881f304c6 0x15434e817704d6 0x17fc451820b00da 0x8544e281e883e7) (w 0x9ac4208031041e 0x82c0f981770d3a 0x1b402a85ff00ea 0x405473381a483e7)) (q (w 0x7c40bb8fa1027e 0x1b40f081f3052a 0x144434e85ff00aa 0x1a74682405580ea) (w 0x14f41ce84a680db 0x24143cd8449018a 0x3162af89a50fce 0x68c0d380211435))))))) (q (q (q (q (q (q (w 0x5c402a80750d3a 0x31633080c48347 0xd9205cc69d0171 0x22342af82130f72) (w 0x68c01680b900fa 0x20720d2c5110056 0x69408188250f72 0x157c02a802b0a22)) (q (w 0x21c41618aae834b 0x223447e84e9109a 0x21020f9c69b11b2 0x1f469d820b8172) (w 0x9ae0b88f208427 0x9ac1e981f30189 0xdfc4d28d850426 0x118c0d2857704c6))) (q (q (w 0x144401580750d3a 0x154821865f0346 0x219c47e40c59146 0x269444684e9034b) (w 0x7ce34e82630426 0x229c4358ea710ad 0x40c4d2903d0f72 0x1444062810103e6)) (q (w 0x410c32f81a30056 0x3162af88a300aa 0x11fc047800719dd 0x57c20783b916ce) (w 0x1841e84103821e 0xfdc6ce840e821f 0x3f41bc80770ade 0x1dc081837e80ef)))) (q (q (q (w 0x43c6d884b100ea 0xac0d1802d0172 0x410c32f86730a22 0xc2203bc8a300aa) (w 0x161442d827303ea 0x144416f831b00ee 0x228c02a90430cbe 0x68c01680b900fa)) (q (w 0x1da437440778056 0x1f40f4820a8207 0x3614436810320d2 0x84c28b410f9096) (w 0x1a7408781f384c6 0x18d40d1802b0a22 0x228c02a90430cbe 0x7ce34e81f2821f))) (q (q (w 0x93c105c2090459 0x2052109c69d005a 0x1d0c440824f9d4e 0x7d403e8b5d1082) (w 0x41bc109888f10b6 0x14446c2810f03e6 0x410c32f81a30056 0x43e1ab88a300aa)) (q (w 0x7ce0028007011d 0x84e34e82510415 0x1dc4ad8fb30189 0x154821865f04a6) (w 0x68c109816d1096 0x1a7410588a3021e 0x43c0b640778346 0xfa062c077005a))))) (q (q (q (q (w 0x1dc42080c504c6 0x410c31a865f021e 0x15445185110d3a 0xd0c1a68168807f) (w 0x83c5c64077807e 0xfc03b802d03be 0x15403a869d02e2 0x1de3b28880807f)) (q (w 0x57424e81271fc9 0x1b1c03e888b02b6 0xff43af82311bd2 0x96403b88f70802) (w 0x5dc4468fb70ff6 0x1de34e88811092 0x154288802b0f16 0x22062c02d007e))) (q (q (w 0x95c1188de3011a 0x5dc016869d021f 0x3160cb803f018a 0x8120d1c6a51485) (w 0xb2c16482058546 0x205406d8ac10427 0x1c840d18085010e 0x60c30986a50d36)) (q (w 0x41bc32d8dd08347 0x68c44142639096 0x210442481a3911a 0x5dc0cb8329021e) (w 0x1d402a803f018a 0x1dc1f6410f8d3a 0x43c42481a31082 0x154288802b00ea)))) (q (q (q (w 0x1de0628329007e 0x1ada062c69d04c5 0x3f34446410f933a 0x2b2c4ce86b70347) (w 0x6d44eb8263a0de 0x1dc0bb869d0376 0x1de01f802b0a22 0x26743c287912079)) (q (w 0x1444443888d1596 0x34ec709426ba0de 0x96413487111082 0x3146f4869b046a) (w 0x197c13581770d3a 0xfc03b90430c6a 0x1d4451802b00aa 0x1a8c72981f28057))) (q (q (w 0x328201fc259045e 0x216c396827504fa 0x6a4424854120ce 0x192c0bb8511110a) (w 0x3a4a02ac02b2086 0x410c3258055041e 0x15601580750d3a 0x175407d8b131389)) (q (w 0x1d407e869d02e2 0x182c46b40778056 0x38443638bf91a76 0xfe401d8841005a) (w 0x6ec0e282db01aa 0x1a743068609138a 0x26343058de481f7 0x16c3078d3b07f2)))))) (q (q (q (q (q (w 0x5dc23a847f0af6 0x4f4349862d06fe 0x174c4208031005a 0x1a7403b815701f6) (w 0xac28888a300ea 0xdfc5fc8ff480b7 0x16c02a40fb8d3a 0x9a407a816c80b7)) (q (w 0x16c0bb803b0122 0x5da02dc05500ee 0x16c3258c3d150e 0x228c07e805500ee) (w 0x3b7440f40558056 0x1a6c46c8f73117a 0x21c202dc13d0062 0x2634363885911aa))) (q (q (w 0x8d404880d511ee 0x1a7402d884102ae 0x16e0b8803b027a 0x1de01680f51d21) (w 0x5b670886c71661 0x1dc02a851100b5 0x9ae23a8a2080b7 0x16e015805b1a4e)) (q (w 0x9b2167caad1625 0x21b483481f50d8e 0x8b403e81e110b6 0x83c10485eb045e) (w 0x4f4288869d06be 0x1914440413d8076 0xb4e47d906883c3 0x3f4167813d02ed)))) (q (q (q (w 0x211202dc02b00b6 0xba445e413d9d02 0x222a184c85310ee 0x221c188c8831c8a) (w 0x1f9c46f8635145a 0x410c32589c900ea 0xc9e02a802b00b6 0x20b41abc4eb1645)) (q (w 0x27ac40a836582c2 0x2204424885b1116 0x27243f388df064e 0x16c82186350c96) (w 0x156015851100aa 0x237c18883651459 0x222c48a87e71266 0x2204441885b110e))) (q (q (w 0x18d403a85111392 0x200c38d405ba086 0xc465788868623 0x3543db87e11082) (w 0x191456888ff00fa 0x2044532865c864f 0x2204193886510b2 0x23a2193c03b1392)) (q (w 0xc9c441436585ee 0x173c0bb80771116 0x14441888b350b62 0x20e43f043278d3a) (w 0x35fc07c84bb0c52 0xf1c0bb800900ee 0x1a642d3903f0412 0xc9c1bc8d390b9a))))) (q (q (q (q (w 0x228c07e805b0bfe 0xac02a831100ea 0xb3a02dc69d0a22 0x16c693859904d6) (w 0x15601580fd00aa 0x349c16784751511 0x16e01580fd0c96 0x1cdc135cf5f10d9)) (q (w 0x44c01c816a864f 0x34c193802d1aaa 0x1ef41a38351066e 0xac451869d0c5e) (w 0x120402d8055032e 0x17475a8b7c871f 0x62a02ec33f027e 0x7ac004818f006a))) (q (q (w 0x65c288869d00ba 0x18a423f848100aa 0xac1a8802d071e 0x154015834700aa) (w 0xac1a38326827f 0x4fc02d80550317 0x4fc4898a6c827f 0x154240838f0c52)) (q (w 0x2fe41d3840c827f 0xe3e304860f0ba6 0xcdc1918d550059 0x3b7a1d8c69d068e) (w 0xec401543c78d3a 0x4fc548863300b6 0xd1c3f843b180aa 0xb434e8de306a2)))) (q (q (q (w 0x18cc49e805487a3 0x8bc045816a87d7 0x6d41a8834707db 0x3cc1f581eb07a2) (w 0x4fc015869d005a 0x16c0c543d180aa 0x15409f8a9107a2 0x204c40b82888317)) (q (w 0xd1c39b8f5f10f6 0x18d4288802b06a2 0x16c02a8a910c5a 0x10f41ca4289827e) (w 0xb41a8832103ee 0xec40c5848b0512 0x228c34e813f0c5a 0x1d602a802b00ea))) (q (q (w 0x8b41f6818f07d5 0xcdc1a883470fe2 0x1d423a86330d3a 0xc9c016802b00aa) (w 0x2a4402d802b068e 0x34dc03a847500aa 0x11f2015c02b00aa 0x3ec202ac8ff0f0e)) (q (w 0x324202dc9050eca 0x3614425831f1f56 0x212c7fc40758a22 0x8b4010800919e6) (w 0x1a7403a802d1436 0x33a419b82950532 0x189c77b85111b0a 0xac0bb8343069a))))))))) (q (q (q (q (q (q (q (q (w 0x1d601683268043 0x36f430686090a8a 0xa5434e852b0042 0x3bdc10a8ce9066e) (w 0xac0bb8343069a 0x21b472187928043 0x4fe4258737152e 0x12b448e860d0b01)) (q (w 0x4fc33e867b0952 0x27440d0802d063e 0x8546c280210a52 0x3bdc1a1834d19d2) (w 0x144434e8627052a 0x56a010c02b02ee 0x1f431886350206 0x399c0048a1b086e))) (q (q (w 0x212c08a869d1632 0x144480a834f1b0a 0xd340bb80211a9a 0x860bb834302ee) (w 0xdda081c4590cbd 0xb4a09fc1770042 0x3edc127418b80fa 0x220442d803b1092)) (q (w 0x1b1c56488448343 0x216a144c8f70c8a 0xb40d0424f849e 0xd640108511027e) (w 0x854589413f82ee 0xd7c0c58a1a8343 0xb409f869d1096 0x62e0bb80210a22)))) (q (q (q (w 0x8d4446850b10d9 0xc7e44888a485a7 0x317a075c0eb10b5 0x3ac73f432185c2) (w 0xd36440888d01d7 0xd321bbc2e9155d 0x1444010813f0316 0x21b441488148317)) (q (w 0xec642588490a82 0x93e440824f1091 0x8409f818b0761 0x14440b6418b8a22) (w 0x356431382d901aa 0xd3407e81a114a2 0xb4c105416d8a22 0x66c4ca86270d32))) (q (q (w 0x3f4288869d1dae 0x782105c0f5005a 0x1a74425822f00fa 0xb4105852b03c6) (w 0x5dc09f818b02da 0xb4c01085110056 0x216c2888021027e 0x94449741e18042)) (q (w 0x252c085800885a7 0x50416c8d7f041e 0xd7c2e786270c4a 0x82c29581e11ab2) (w 0x62c0b6802d01ea 0x14440bb8021027e 0xb72010c02b01fa 0x6345758b63112a))))) (q (q (q (q (w 0x3662085c0210d3a 0xe5209fc2570d3a 0x289425d41419466 0x57c19181410916) (w 0x19445ef8257027e 0x1f4589869906c2 0x8b411881ed0b3a 0x212c0b880fd0d3a)) (q (w 0x2421b810b0a52 0x95c497802b027e 0x57c1b041418042 0x6dc0868171064e) (w 0x24bc08581410376 0x14620a0c02104ae 0x56c37387870f1a 0xde41ca848b0922))) (q (q (w 0x38ac34989ad079a 0xd4463f8631022a 0x1c640f6893d00fa 0x14a442585110282) (w 0xac09f8009086e 0x5060108257125e 0x5b60f6897d18fd 0x62e42586450349)) (q (w 0x212c0c5828910bd 0xd9c0b6815f0a22 0x4fc004810b02e2 0x5040108257125e) (w 0x14440af83b082db 0x122c24887d48317 0x14446c28379072a 0x122c1d3840a834b)))) (q (q (q (w 0x69403d88e7014e 0x6e40c5816901de 0x5b403e87190462 0x42c29481710d3a) (w 0xac09f8009086e 0x5040108257125e 0x183c2ce86a280f7 0x122a0b6c69d1ea6)) (q (w 0x1d94248807116ee 0x193439b418b920a 0x122c2308aaf01de 0x62c24888a710e2) (w 0x33421b80fd120a 0x212c28888ff0e72 0x95c07d837b072a 0x2d82066c021027e))) (q (q (w 0x3347c9418b8952 0x31c24580bd1952 0x2421b884b0a22 0x4fc1bd83950282) (w 0x2cbc07d816d07f2 0x42c015852900f6 0x39340108257125e 0x212c03d816d07f2)) (q (w 0x24bc015810b0a52 0x300a03dc02104ae 0x192c589818b150e 0x1cf205ec02101fa) (w 0x5e42b0836d0d5a 0x1fd440488011fe6 0x1fb411a824d045a 0x31c1848f5e818f)))))) (q (q (q (q (q (w 0x16c42ce886d1096 0x3912063c5290d32 0x20147f9836d11c2 0x221a066c8091002) (w 0x21b442580cd1cd2 0x1a7405e80c70c6a 0x1ec015852901fa 0x12fa063c511071a)) (q (w 0x212c4b6888d017a 0x70482640cd849a 0x5c474586df05ae 0xd9445240fb831a) (w 0x1fba085c89d1032 0x334404880106ca 0xac29485110216 0x22f44698b74819b))) (q (q (w 0x3ec4368fb3019a 0x847d980c700ee 0x3dfa063c07b0056 0x6345ee894f0b3a) (w 0x238a066c2590d3a 0x24a4424828706ee 0x1ce436384910916 0x23fc47b8905134a)) (q (w 0x3ee42580fd0a22 0x21b46d2802303da 0x8c42d2808f00fa 0x42e34e8d4b1bc6) (w 0x122c06a87e30595 0x3ea0a0c2730c56 0x50465486310902 0x2df403e83af1092)))) (q (q (q (w 0x172401f822f081a 0x39ec32f859d0b36 0x63c6bc86091386 0x1a7408581790376) (w 0x3340b684110a22 0x14a401080c704b2 0x313201fc07b0056 0x1a742bc80bd0d66)) (q (w 0x8412c81710056 0x1ec1fc803e80f7 0x31c12c80cd02da 0xfe01585290042) (w 0x16e482805b18f9 0x1ee433876510dd 0x284a03ac03f00e9 0x2f9416b83630c4e))) (q (q (w 0x31e0b881bb038a 0x29cc4be81931351 0x18241b383630b3a 0x3f434e80c71af2) (w 0x1d401081710056 0x189c509805a80eb 0xb4294884b16ca 0x1ec46e405b837a)) (q (w 0x23aa03dc84b1cf6 0x23747528ea3194e 0x1cdc425886d14c6 0x1cdc03d8a130c6a) (w 0x8d41348d3b00b6 0x8407e851100ea 0x2104016802b0a52 0x9a452d405b807e))))) (q (q (q (q (w 0x2f7c24540758042 0xdfc54483a70c4a 0x2fe42e48d3b17f6 0x1a7403a860f0c12) (w 0xb4420802b1096 0x840c58579007e 0xdc62c407580b6 0x8434e805b00ea)) (q (w 0x18340e08606806f 0x24cc3af405b8d3a 0x15e42888881111a 0xfe44ab803f005a) (w 0x15203ac021006e 0x2fec340407b9096 0x1d430781bd00f6 0xfe44ab805b0b92))) (q (q (w 0x84288869d006e 0x1efa01bc03f005a 0x212c424881505ce 0x24cc5ad405b90da) (w 0x220c44388151116 0xfc016805a80eb 0x2a246d58dc280f7 0x350c58b82d6818f)) (q (w 0xac74580c70c4e 0xc2063c02102e2 0xfc420802d00ea 0x14a401b807b018e) (w 0x54469d40378056 0xdb439c84d900fa 0x176434c83ef06c2 0xd8201fc84b03d2)))) (q (q (q (w 0x1241c78461029e 0xc42ad8479007e 0x210416f81c50386 0xb6c313862b02ae) (w 0x1a7404882dd14da 0x6540b880fd0a22 0x8401580370a56 0x205417b888a807f)) (q (w 0x1a642d888870d8a 0x2104313803103d2 0x7040e28de305ae 0x309c2ad855f0ae2) (w 0xfc23d848516c6 0x3f434e8077032a 0xac01b852b0042 0x2acc23c8680807f))) (q (q (w 0x93a03ac5750093 0xfc425807b8a22 0x2d4c40386448123 0x22044368a2d10b6) (w 0x36d40c880751096 0x144434e8091005a 0xac01b852b0042 0x243c4454091807e)) (q (w 0x122c31a8491145a 0x72421b85430c62 0x141401c83c70012 0x3b04048803f1096) (w 0x14ac01081911bc6 0xe634e802b006e 0x44a048cfb31085 0x5ac0488491029e))))))) (q (q (q (q (q (q (w 0x3b0401c808f006a 0x64434e8de30462 0xac01080370a56 0x44c0a7816a806b) (w 0x95c2ad848508f2 0x1a7401a81c1037e 0xdc29580210322 0xd601f83270056)) (q (w 0xd401cc2df04d5 0x24646c87de806b 0x212c048836d10d9 0x2a2431a89b705be) (w 0x15d403a8ab308f2 0xdc2958021006a 0x9044ea40358056 0xb4420888710da))) (q (q (w 0x12fa01ac03f006a 0x183c1fc8bf90316 0xb9c76487fb04d2 0x2124436881501b6) (w 0x15c4387802d1082 0xdc295803f006a 0x84015869d1096 0xfe483384be806b)) (q (w 0x14ac3878e31005a 0xac010865b04ce 0x15201bc0350d3a 0xd434e865b0a22) (w 0x59a01fc021018a 0x284c1ad865117f2 0x8407e803f12ae 0x21a201fc037006a)))) (q (q (q (w 0x122c2488733165a 0x3b04047807d0046 0x18942af8de70396 0x35e4803894b0c6a) (w 0x14441a385c71426 0x59434e865b01fa 0xb40b683f902c2 0xac01b85290076)) (q (w 0xd40108267007e 0x239c0a088488047 0x1740bc89c30b92 0x1a8c6a58e97135a) (w 0x7b403e8ead03e6 0x5b401189fb1d56 0xfc016816502c2 0x1a7413380370a52))) (q (q (w 0xec010802b0a22 0x3147fc4023806a 0x8c28881651b0a 0xde010803502c2) (w 0x1a742958def1e39 0x31ac199403f82e2 0x1e6c364806f0a7e 0x5e43f3869b134a)) (q (w 0x122c1bf83811466 0xfdc312865111ce 0x169476080790d32 0x14440e581ef0b3a) (w 0x5840b8851f01fa 0x27240b28fb3081e 0xfc29480bd0046 0x95418b8037068e))))) (q (q (q (q (w 0xd40158021005a 0xee424081f680bb 0xdfc06988e70c62 0x252c27a85cd0d26) (w 0x63c0f9808f0536 0x8b411781bb0372 0xdc1a3803f00ba 0xc5c12a8161081e)) (q (w 0xac34e802d02ca 0x8c01a803b0042 0x8c4e4807b006f 0xd1c05e80350076) (w 0xd1c01a405d806a 0x1e64e4824e80eb 0x1e42ba864b1b89 0x144402e852b00ea))) (q (q (w 0xd401d80210056 0x29e2011c0370046 0x1d7c2488a890c6a 0x31401b84e91922) (w 0x220444680210046 0x36b2010c0230a22 0x8e01082ad12ba 0x8418984751c3d)) (q (w 0xac62d88c48057 0x1aac352802102e6 0x841aa888c8057 0xde3428054806b) (w 0x30fc3af88671289 0xdc189849108ea 0xd401580210a22 0x130c2218bbe806f)))) (q (q (q (w 0x278c83481552022 0xe8447b877f0d8e 0x3a5402ac75f134a 0x1a146c2861308c6) (w 0x144401081610682 0xae01b80350056 0xd643c80551101 0xde23a84810225)) (q (w 0xda02ace1f0041 0xacc0108055056e 0xac0b580a50042 0x156015816a806f) (w 0x17644088ad10b5 0x17403781f51599 0x120404e822f0396 0xacc15b841308ea))) (q (q (w 0x1a7415686310696 0xac42580210a22 0x17602a8037005a 0x7ac43c80eb1101) (w 0x1414004808b045e 0x1be6c2884b0a56 0x8445c681ed0069 0x5cc34e861308c6)) (q (w 0xb4015884b0042 0x144402e8d85006e 0x8421b8290806b 0x1a7401a806e80eb) (w 0xdc016802b0a22 0xd603a805d00aa 0x18bc139828f0155 0xac4258021006a)))))) (q (q (q (q (q (w 0xd6288805d1b0a 0x8401a8315133d 0x204a01ac0210572 0x31f45578565094a) (w 0x23dc54e87390d8e 0x264c39b884b11fe 0x361401a802b1096 0x258c54f40378a22)) (q (w 0x1cdc42589931ebe 0xab431884131732 0x1cdc01b86850ca6 0xd401580210a22) (w 0x18c423a8d8e806b 0xde01a80210c9e 0x212c01b82ab1f55 0x3614010864f0056))) (q (q (w 0x8e28880350046 0xd3201ac31f1099 0x8c1ae802b0a22 0x109a01bc021051e) (w 0x222c8088a9f01c2 0xe8456088811092 0x8a02aca9d134a 0x68a02ec0210692)) (q (w 0x1444010802306ba 0x193c4cf881880df 0x2abc01a8eb905be 0x212c4268871114e) (w 0x84015802306ba 0x104c41f40238a22 0x4a402a40358c62 0x212c309864f10b6)))) (q (q (q (w 0x1ce4011806f006a 0xdc425846311fe 0x17428880210056 0xa3424088da8047) (w 0x8470f80210046 0x8e04c85f88043 0x16ba015c7450f45 0x2201ac5a7180e)) (q (w 0xde18084c9124e 0xd202ac3c91771 0x3dc202ec5291606 0x3504424406f8abe) (w 0x1e60f7827080eb 0xcbc02881fd17d5 0xe84100407b8662 0x29612c86828123))) (q (q (w 0x124424b877910fd 0x2f629088828157 0x287a062c1f50a91 0x2bdc42440c792ee) (w 0x3ae5168aaa819b 0x3baa07dcd710a71 0x846bd40fd861e 0x3a447c5410b800a)) (q (w 0x53e3098a548283 0x5461ea83dd0b21 0x55e0d981ab0a75 0x5ae6de83ef1575) (w 0x1a7a0b6cb5f0df9 0x2ecc401418b8042 0x696820867c8327 0x21820dfc6a50fc9))))) (q (q (q (q (w 0x21420e1c8630a42 0x2e3401641c59b1a 0x75449241c98d3a 0x7de0328c7483c3) (w 0x772100c7a90ad5 0x10cc5ca420b8e0a 0x6840b642118a22 0x171c5cb871a82db)) (q (w 0x6d406442678bbe 0x3f42135c3b51b7a 0x102138c64b1c76 0x23941bf4041838e) (w 0x125c5ba41c79986 0xa2627b8a34850f 0x263a148c0051c01 0x904332429b93a2))) (q (q (w 0x77c1298d4a856f 0x17cc35343138332 0x210218bcb43134a 0x41ec577431f9e7e) (w 0x34940ce8eee8647 0xd3624b85f4864f 0x1e221aac4970d51 0xa421b1c2f105ea)) (q (w 0x24943cb436581e2 0x14921b6c1d51276 0x5bc37d8ec71126 0xdb411c823d0d76) (w 0x2e721b6c1d51d9e 0x2d2c1bf83a71016 0xdfc62385e10042 0x2fec5a88b11136e)))) (q (q (q (w 0x19f21c6c56d02d6 0x10b432684890526 0x31dc34042938042 0x10b4579438f8af2) (w 0xe56010837b0952 0x349c317843718f5 0x10fc24343a78c96 0xebe0108bfb06fe)) (q (w 0x1c621d8c5e91a89 0xd0c4eb43b59b4e 0x23d468a43c78bc6 0x58466d869b0de2) (w 0x15e46e883c70bc6 0x1bd434283c719b6 0x18342d887da879b 0x15e46f38dd1013e))) (q (q (w 0xf340b18d8519b6 0x178c25e8685078e 0xf1e337851a813f 0xf3662f87cb08e5) (w 0x5740ac80811e11 0x17cc7828b2c87a3 0x179c3f943eb8be2 0x125c24d43ed83da)) (q (w 0x246371809087df 0x27da1facced1951 0x96c04f43f78bc6 0x2ce41148450813f) (w 0x284a114c5c902d6 0xf74633440b8996 0x32742b687fc881b 0xaae1558994881f)))))))) (q (q (q (q (q (q (w 0x1332213c1cb0455 0xaa43df442d985e 0x3c3221bcc5f0f22 0x127454e443d8ada) (w 0xff40b78edb0e9e 0x12ac32082450802 0xf2122c8ff0e72 0x360a1fec1990336)) (q (w 0x21b20dac1c1036a 0x3b4528443f8076 0x110601d81f90012 0x20aa221c5e51ec1) (w 0x306c26e4449823e 0x188a228cab70776 0x1ad43a5827b0836 0x17143d987af0f62))) (q (q (w 0x4410181b10be2 0x89c68c839f009e 0x1e7434d87111c0e 0xf6456587c1083e) (w 0x1e4213dc5211eee 0x233c340441b8c6e 0x11ce08e881888c3 0x11d627284e71345)) (q (w 0xa4e5fd829306fd 0x9fc13a827d06d9 0x107c4ed87110f5a 0x2fec34b436d8d36) (w 0x222223ec50109fa 0x2da468b447f99f2 0x2122240c27f15d2 0x1aac28e44878076)))) (q (q (q (w 0xa0413b89e8894b 0x12ee3198888894f 0x12ea25fca67065d 0x130e209851f0c36) (w 0x88c466824308b5 0x2fb42aa44cb844e 0xbfe17f884a89b3 0x2c4a27ac51112bd)) (q (w 0x195c540450b820a 0x14965fd90448a2f 0xbfe83382ff20b9 0x22222a1c11b1075) (w 0x18bc4444545a086 0x6960d288888a93 0x152e57b82ff11f5 0x22222b2c2ff0d35))) (q (q (w 0xbfc47e410b8216 0x21d420d88768ad7 0x3274418456f90fa 0x15ee6f386808ae3) (w 0x78c1a94585863a 0x166634e89be86a7 0x170a2cdc69d1301 0xb8403d459d8406)) (q (w 0x38b203dc1af04fe 0xc2c05245a584a6 0x10ce2198888814b 0x222214fc613053d) (w 0xa3c444428d851a 0x16be3278888851f 0x22222dfc6531111 0x18c444445c58c5a))))) (q (q (q (q (w 0x14a629488888b9f 0x14ba2ebc93d1111 0x189c444452f8c26 0x17ae31588888bbb) (w 0xdc22ffc6251111 0xbfc28e437185fe 0x146617f85188a3b 0x2222300c64b1111)) (q (w 0xbfc33646078ca2 0x186e17f86688c17 0x2222312c2ff0cd5 0x10e4444442f885e) (w 0x17de17f85f68873 0x1a3a313c2ff0d11 0xbfc2fc462985fe 0x18ae17f868a8bf3))) (q (q (w 0x1a3228dc2ff0a35 0xa54444462d85fe 0x18be3268888852b 0x222214cc2991111) (w 0xbfc2fe4297852e 0x18c651d88888bfb 0x2a72296c6130a59 0x2ca4444463385fe)) (q (w 0x192e17f8aec8c83 0x240a326cb131111 0x2c84444464f85fe 0x194e17f8ae28ca3) (w 0x243a32bc2ff11fd 0x344444465b85fe 0x197617f87e681a3 0x23da332c2ff1595)))) (q (q (q (w 0xbfc20f466985fe 0x19ae5418888883f 0x2f52336c2ff1581 0x231c444466f8c26) (w 0x19ce61d88888ce3 0x2222341c61317a1 0x307444446879886 0x1a2e65e88888d13)) (q (w 0x2222098c1311111 0x33ec444468d99fa 0x1a6e3098bf08d1f 0x2222351cd351111) (w 0xbfc48240df81be 0x1aa666a88888d4b 0x3082355c613157d 0xbfc48846ad8c26))) (q (q (w 0x1ade3098b1e8d67 0x2222362c2ff1829 0x35ac44446cb935e 0x1bb63bc88888dc7) (w 0x2692377ce491111 0xbfc5e646f585fe 0x43608688888df7 0x2222382ce8f1111)) (q (w 0xbfc396470b9866 0x1c6675788888e1f 0x276a38dcea91111 0x2c14444471f85fe) (w 0x1bf637e88888e57 0x3462396c6131ed1 0xbfc023473185fe 0x1cce17f900a808f)))))) (q (q (q (q (q (w 0x404239bc2ff1321 0xbfc566474385fe 0x1dde17f8fa48ed3 0x1c72130c2ff04c1) (w 0xbfc79b471d85fe 0x191e17f86468ef3 0x167a370c6130dc1 0x184c393459f8c26)) (q (w 0x1e1673888888e4f 0x1d5202cc2ff00b1 0xbfc09547558c26 0x1e2661888888257) (w 0x2b42136c2ff04d9 0x184c032478b85fe 0x7e309801e80cb 0x22223c6c6131175))) (q (q (w 0xbfc054476d8eda 0x4be09788888153 0x20a2061c0c31111 0x414444479585fe) (w 0x1e5e17f8892820b 0x2222210c4211111 0xbfc54f46978d2e 0x1ec617f89448f5f)) (q (w 0x288a229c61308a5 0xbfc3ee47b38c26 0x1eee17f8d488f6b 0x2f8a3dec6131eb5) (w 0xbfc5a947bf8c26 0x1f367ee88888f97 0x22223eacd271111 0x184c71f47db936e)))) (q (q (q (w 0x1f7e17f8ae88fbb 0x3a9a3f1c2ff1941 0x115c44447e585fe 0x1f9e17f8f7688af) (w 0xb1a1abc2ff06ad 0xbfc36742c785fe 0x1fae17f87ea8d9f 0x2222132c2ff04c9)) (q (w 0x11dc4444027804e 0x52617f814888ef 0xeaa021c6130085 0x7c444443ab85fe) (w 0x1fb63098bc883e3 0x22223f7c6131901 0xbfc65547718ee2 0x30606088888fe3))) (q (q (w 0x22223f9c2ff1a2d 0xbfc204436b86d6 0x26e04d88888813 0x22223fec2ff19e1) (w 0x684444480198e2 0x200e17f8dca8343 0x2222402cfe11111 0xb3c444405d80ba)) (q (w 0x202e17f8ada859f 0x1912407c2ff1989 0x84444464585fe 0x93e17f824e8043) (w 0x2222055c0ab1111 0x65c444405580aa 0x8e17f8022832f 0xf2a0c5c18b1111))))) (q (q (q (q (w 0xe9c44443cb85fe 0x204617f8f90874f 0x3f9a138c2711111 0x71c444481385fe) (w 0xf1e17f83c6838f 0x222218bc2ff062d 0x184c14843af875e 0xd9630983648523)) (q (w 0x22220b6c16d1111 0x260c444481998da 0xa76309829c9043 0x22221c6c38d1111) (w 0xbfc1e643238646 0xe561ca8888879b 0x7da114c6130451 0x84444441f78c26))) (q (q (w 0x184e17f89f88423 0x91221bc2ff086d 0x110c444424585fe 0x9ee17f827a8887) (w 0xdb2149c2931111 0x11f4444436d85fe 0xbfe17f848088fb 0x2222240c50b1111)) (q (w 0x40c4444450b8ae2 0x1c3638688888ae3 0x1aec19681fd06dd 0x236417282e10582) (w 0x9343e5432d8d92 0xcc12d882e8d77 0x96e0e587de8067 0x35f2414c6570fb1)))) (q (q (q (w 0x148477e482f8866 0x125c4524831883e 0x185e30b862a906f 0x381a41cc9ff0c55) (w 0x5cc39a483f8ac2 0x218482a88448e6b 0xffc797484390c6 0x217e27186329097)) (q (w 0x21be423827f0085 0x21cc43a9055108d 0x222613f880e90f3 0x1972447c4910c65) (w 0x56a449cc8b0ee6 0x11d435a8127075a 0x39c5ba86330736 0x1dfc363889301c6))) (w 0x3ad8cd2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(12,1121499123834839191),(15,8191336271652905345139),(16,14967038066),(17,111230473644551594700505136),(19,122058341539954),(21,2957639),(22,14966702233),(24,122607827943471),(25,9187564043224099520687),(26,8781708649256550039720),(27,824258249356419210),(28,1573049),(29,1581239),(30,1035949972367917177),(31,579424553153906724231464738985),(32,128102769434758),(33,70730646814484620961644594),(35,50583642497083),(36,616564265785057208372462739625),(42,8670956121169920614514),(43,34759827421229969580310534),(44,12483526678),(45,12886392984),(46,616566079321396612253883990130),(50,9335169526510470668403),(53,9150404801458388541468),(54,8892375601248845799566),(55,1612416770911297606),(56,1135026965348057115),(58,1540331134025130066),(59,1004420926685913241),(60,4868367635366576983066464839057547),(61,6368961373794592712843636861444142),(72,1062180362284592680363953987610),(73,1657386792527913033),(74,172629432950834),(76,138554573144173),(77,842273745229897842),(78,65288783350142316842197135),(79,72846414577305448010981467),(82,8892335046861966876825),(84,1117019166324744326),(85,986362543550120025),(92,70730388533078430749868174),(94,126451555590243),(96,1076463127560872050),(97,124255217016946),(98,119859250954267),(99,1878064270491967514),(100,75264524642109965081100456),(101,1071953479478657070),(102,157242377297946),(104,9335020892325443477618),(111,9187577556224219463794),(117,9150548936445525377038),(125,886396504000112936418603008072),(126,1121523313090437255),(129,1135043461982658740),(130,121510666362994),(131,131957033328807),(132,16107700271),(133,1035946121862733938),(134,1139547610493157490),(135,1878139599186640988),(136,12953198616),(139,224852074258438),(140,1841985993033531402),(149,9150666050929243381894),(151,8080642278820318175346),(152,8191345281052122964082),(153,13872496542763753201751),(158,9150449853955188408377),(159,1004398935513636999),(160,6899906538517992513686),(161,3383607),(163,4612104892778641981480),(164,101167351160858),(165,1121499123901980838),(166,76171514118675878886400139),(167,9298280541962477576307),(168,1630361895557537869),(171,1612345298024603689),(181,1121528813870227632),(182,1139547609688113266),(183,222104838832168),(189,11437526291494759424041),(190,9335174030109896605879),(191,13208413748962376736809),(192,9187451442788792991913),(197,15973671026),(201,8892402629447102603444),(203,1017931725836279922),(208,1139547609687761010),(209,16913219677),(210,75264635300050911911919730),(214,891425031574052344718489616454),(218,1058472919314079913),(223,68727262249052),(225,8634112156672665083962),(226,8634112154473641828406),(227,1058472920589369458),(228,69521462695449952620183705),(237,67963150245879735727764341935806201900),(240,91277847448039477437923375),(242,1572912),(244,138554571759663),(248,842273745968218226),(249,9866182799),(250,119857236893723),(251,76473708761182572748939379),(256,15053083657681976754216),(258,34456525938062699905761286),(259,98967926169768),(261,14905446625006609326090),(264,986406525491798130),(265,6287829244992428595538186706436102),(267,9187320822455069933703),(276,616566986015761317176639021171),(290,4612230998516883136529),(295,119859251167384),(301,770178762158825498),(303,9298212957725321977899),(304,6107619353),(305,138554573144282),(306,68725584355387),(307,9335137998015014084826),(309,75264524664630714949877934),(310,15791237168294919626778),(312,76473745564587181741637746),(317,2515303550009019421672902249234470),(322,282266651374322594358569009170),(323,8120885328),(324,1711436585461702685),(325,968375087236817043),(326,100617462112370),(327,102816485367922),(328,6863013050369096867955),(329,9187446934790850691186),(330,102816619585650),(331,100617327632498),(332,102816350888050),(333,71939794188730202393526410),(334,950359589014364275),(335,837768498751094899),(338,921139219441970303187357958226),(339,130845172359183),(341,8523229028602338467990),(343,134702188167317),(344,940939006552489657315124273203),(347,4169432583403486060591),(355,193522167414871),(359,9335174018562608398450),(361,1058442131310518411),(373,767614100285683728870908674075),(380,584378429263391017159820189743),(383,549711876442984031727257051178),(386,824256599686324359),(387,968376736571383955),(388,9150666030035837517881),(392,76473450493254742402875572),(393,8892172917275381571719),(395,68727060791361),(399,95665901150273),(400,15089945594790259646513),(401,623996741539576004203577925746),(402,216198623455821838),(403,74962256325246109491781767),(406,1072173342223984410392617238551),(422,544997683157803064),(425,623994324019996187069093634221),(426,544997684231725112),(427,6107389981),(433,7707625170971742303089255634182201),(434,6863013050369298194547),(437,1139531116543623282),(438,4612194984013112729647),(439,21475369008),(440,175926222979120),(441,1837530776347484185),(443,1441220608355999799),(453,103375185313602399407587400),(454,9187564043225575850098),(455,9187564047073933918377),(457,8892371099301103132841),(458,1121522765482598514),(466,127243279833567804797796360),(467,76473745587105728426328178),(468,589330187723265483283046154375),(469,1135024764311765072),(470,4464630029828544454727),(471,75264155635162102235725938),(472,1040455772025577647),(474,1058452027854938254),(475,138555109376087),(480,3911052058430999183366),(483,508963938672181296),(485,11878801464),(486,309521281802300122541683277873),(487,2454461274771610029127131088437254),(488,1752057489169498129),(491,1630361895557636173),(495,8523400165938068603033),(497,37783174906860530037088278),(500,116010826260627),(501,309521584107542003042698534952),(502,9298240006267967332527),(503,1585335796432035869),(504,1139543212648317098),(505,1085468127255666827),(506,71031291772857638706036870),(507,1085463728604979342),(510,999899734335611001),(515,9187455941986816770182),(516,35737282232337),(517,76473561187231633413726384),(518,297140974715063581229235896372),(519,75264524673637914204881069),(520,14295900304),(522,1058470169796796589),(525,563016481593237611),(527,424),(528,990912328974811250),(531,792729752825872427),(532,846853145309220564801958363154),(534,3283862732437419278342),(535,120410819158130),(536,66499000725603519040667782),(537,120410953375858),(539,15089999664377422684209),(540,120410684416114),(541,16175194158),(542,623997044324505298112966164651),(543,1499200),(544,5030616993865876554747850454548614),(545,8671010163816297185394),(548,7084252335878412132379),(549,963856092365529116),(551,139104932995288),(552,7708211985079540732558256110395490),(553,138555109056627),(555,1058473471284396146),(557,8855473083357954695207),(558,995394484165582994),(560,9187523502580646174871),(569,981868283596857368),(570,213311497658440),(571,1099002568859426930),(574,75264155662188648540119154),(575,1017933926738837618),(576,9335174027361251942514),(579,1581110),(589,193522435817501),(594,193522167382096),(595,284758549830683712087677796358),(597,1441220608355999797),(601,136903761952921),(604,75264524642103368145567896),(605,124258908258418),(607,777444178356398158001060528134),(609,97863179329587),(611,12765664862997775466522),(612,100617461899411),(613,747788327763868571996120236046),(614,224306345377817),(619,1035948325248360595),(620,71939646596776408078753966),(630,175929444278319),(632,986391134678147211),(634,132506923524311),(642,1040428282691068039),(643,1288079524898250777),(644,7932924208295196278922),(645,75264524642104469267742834),(646,50583440990256),(651,76473229078275515064361132),(652,23623073880),(653,23623073872),(654,23623041104),(658,626472924366146531271154008233),(660,129208120270962),(662,15436898419),(663,15705333875),(672,14631256091),(673,1116978477548396571),(674,9003029023752843591794),(675,69823804974938738677637293),(676,134155586650226),(677,5838921754),(679,193521630543889),(680,114856808354507320143347802),(683,59822521210098784730594229708680224808),(684,71937727887666724293689483),(690,432),(693,180238),(695,76171182126824892633342016),(696,1121515066619011186),(701,75264413894068438199246990),(705,74962293209714411527602344),(706,75264413894063489994137742),(708,1085463728873414795),(716,8228090126223186968715),(717,8523400165387843002538),(718,33853944816841031007215656),(719,569516196250901509626647462003),(720,193522435842136),(722,1085496714558021798),(725,8892402629446565486765),(726,1085496717511073962),(727,136905640812658),(734,71031291808897980798419078),(735,139104664068210),(737,33853944816841031007174696),(738,134155586912370),(743,134154512908402),(744,8781708637711677890730),(747,842271545871089778),(748,9335151511563212128460),(749,128103306305670),(750,134705409581170),(757,124808731189362),(762,544997683224911928),(763,1657386792527921232),(764,1657386792527921200),(765,226506979254320),(766,1657386792259289136),(767,134705409843314),(768,139104933027954),(769,75264524642108318028071063),(770,999917328266371207),(771,139104664330354),(773,1693419988130136120),(777,292766414593671194),(779,14020088509201847705651),(780,8634076146022420242579),(781,1693419988130267224),(782,1139547611365736648),(786,1693419988130267192),(787,1711436585663037532),(788,208915598770268),(789,208915598835820),(790,208915598835804),(791,136905641074802),(792,986406529451376754),(793,753752),(796,1035934027704221720),(800,9298276030116244635762),(802,6107389966),(803,4575337528514627559512),(804,921139219441970303187357696050),(805,30790016974870),(806,1139547610761887858),(807,48383880544278),(808,1121511768218574962),(809,48384350666807),(811,413),(813,66528238829624),(814,420),(817,8634076146574324023435),(818,416),(819,15200662114419358572592),(820,428),(821,124259646742642),(822,213014),(823,69823657419017042332819571),(824,986407080079966322),(825,9335174018015335997554),(831,1121523865061097589),(833,67103500542410331765948531),(835,76473745654661923538010226),(836,1121515066753458290),(837,124259378307186),(838,68312389450507019835555954),(839,1017933926738862194),(840,4612194984015327404079),(843,69823546729544850863652978),(845,6863013045421294633075),(848,563016481593196636),(849,9335174021861613166706),(850,720976),(851,68726725247041),(852,1121520564580032626),(853,6899902034917157068915),(854,16443482227),(855,1035949974918717653),(856,4169432579004432842799),(857,517972787932479526),(858,213856219643910),(859,623997044287575753677314777203),(860,218254266155014),(861,62126769504273),(862,222652312666118),(863,224851335921670),(864,224853617901608),(865,3449143),(866,63779392733266),(867,3514655),(868,3547451),(869,1139547610090455154),(871,8191340741713736687638),(872,1058470171944280203),(874,828762948696744074),(875,4612194984014522097681),(876,9335052420824926757018),(877,1139547611097555148),(879,9187482952041386860713),(880,5111783786803820583133962007117939),(881,1099009712664731762),(882,138555109671094),(883,3383583),(885,8120705049),(886,986407080079450226),(887,1099002568590942322),(888,3547423),(889,1441278886633414721),(890,753744),(891,220455571390504),(892,216059672625224),(893,50582903799830),(894,1139547609419415666),(895,68727597662273),(896,3186987),(898,986406527370879090),(899,1040432681274704047),(900,3383599),(901,9335174027361318928498),(902,824258247879999602),(903,3959832602),(904,3547439),(905,3186995),(908,1049459124130234482),(909,986406526230118514),(910,50033148010510),(911,58827831918639),(912,3547447),(914,1121496924475826326),(915,7505115550093174195750185911320626),(917,1121520564311597170),(918,623997044287575753677247668339),(919,117659959230487),(920,26391433527334),(921,15790705693509902614543),(922,9335174029561080242357),(923,463901001410535438),(929,6107537434),(930,3187015),(931,3099395317538511470598),(932,3219787),(933,218258695880776),(934,3252563),(935,222656742391880),(936,224306345467980),(937,3285323),(938,6863017558368448749683),(940,3285329),(941,3318099),(943,8389353560),(946,8389353552),(947,3187027),(948,3959767066),(950,71939166909345409331716210),(952,9187464955233519591538),(953,3449175),(954,3514711),(955,1585405623943790679),(956,63225878470682),(957,3383643),(958,1134993428028817424),(959,3514715),(960,37480131907821365445066780),(962,626472923849565622568469332082),(964,1017933924591100018),(965,6107389974),(966,7785363769252576936051),(967,3023201),(968,68727262290027),(970,35737819103257),(971,463901001343385614),(973,3449191),(974,3481959),(981,3416427),(982,3481963),(983,50583642456090),(984,14631256086),(985,1121528811319795827),(986,29058670640),(988,563012083009781840),(989,517964540790104090),(990,1044962120431878259),(991,579423041849184339849221587059),(992,3416435),(993,3449203),(996,3506241),(997,4362534960),(998,76473745587107379573063794),(1000,1121524965713928361),(1001,1445774783236685846),(1002,1139547610090717298),(1003,8634076146022420430995),(1005,1139547610493419634),(1006,1135041810433212531),(1007,517946396431958042),(1008,8228072111824878878862),(1009,3947868972741845794834),(1010,50031738937369),(1011,58830449360938),(1012,157234122432534),(1013,48384350666774),(1014,6899902032168378056819),(1015,981904029939548275),(1016,16912711768),(1017,63779392602162),(1020,14832836817),(1022,1711436585663029293),(1024,1121520566325100658),(1025,12214525978),(1026,9335174016363585175666),(1027,1071952929722081295),(1029,7583834129),(1030,12550643836),(1031,481917599077490714),(1032,4362461201),(1033,58827831894042),(1035,981890282352779328),(1036,8670956105778502656114),(1037,100616656707630),(1040,8191340775807120490610),(1044,381),(1047,70730351788231059991249010),(1048,517973337956999210),(1051,1117012560395837527),(1052,173181470933100),(1055,108203325485551235583762470),(1057,7261682063565781206096727329161263),(1061,4169342507561641214001),(1070,1117010367815032890),(1071,1810520),(1075,981884784526180375),(1079,579425458704555253046377447483),(1084,7261682063566002567025611843829807),(1092,4243233054552609906714),(1095,1777756),(1096,8120705079),(1097,517963990832963606),(1099,13208337187768711700553),(1100,1117012562409136157),(1101,16912384091),(1124,1360149213027319825),(1125,2629919),(1127,102266997989527),(1130,157236270161942),(1131,10552654622728702066710),(1132,3547457),(1135,3449209),(1136,3088705),(1139,119311441690777),(1143,1035947773545725979),(1145,1121523862846480534),(1148,10537279512),(1152,3173164278885084381190),(1155,3383611),(1158,3099395317540793450536),(1162,544999334170386520),(1168,29058351118),(1169,1058448728514674830),(1170,11142297321521979711530),(1171,828762948495417479),(1173,616563963221529386191005606041),(1174,1441214007528063023),(1175,1058442681200550027),(1176,12885827631),(1177,16644243545),(1180,157236270161934),(1183,11437526296992653131814),(1187,126457864577158),(1190,1085496714558021771),(1191,8228076619823022727334),(1192,157233853964302),(1194,2629947),(1197,1121523864993988761),(1199,16175161566),(1201,864759304283488283),(1202,3121505),(1203,1121530463808848073),(1204,3514721),(1208,120407060603014),(1211,3416379),(1213,707150362641645626),(1214,102814874558598),(1218,3481903),(1219,3210026233591258021926),(1220,16644571318),(1221,12483526683),(1226,1040432131183337622),(1227,139103053766856),(1228,1117010367546597430),(1230,3416445),(1231,1121530462063755417),(1233,213310893555784),(1235,842269349062525062),(1237,8781708627814328426662),(1241,8781474434036232544391),(1242,15503966383),(1244,1004398935782244491),(1246,1040432130981970062),(1248,13208413754460270542886),(1250,74962293218737005958398120),(1251,1035930179346415643),(1253,842274297670213779),(1255,3481969),(1260,1116998273120780461),(1263,8486484158686758821927),(1264,19646963250823611354791942),(1265,1288149352678916118),(1266,16040878255),(1267,1918659564040838266886),(1268,32340684347767820887670790),(1270,11142315338119445266446),(1271,9150639008432972570679),(1272,13651153631026661179442),(1273,71939720181062681064751242),(1274,76170517976490847184847002),(1278,13208332681418425950255),(1280,209460924923930),(1281,1071985919098314891),(1282,8892402629995381784720),(1285,8633913996085943459883),(1286,111834973357709642949214290),(1287,1071952929722843179),(1288,1071952928111419431),(1289,1139544862318485724),(1290,9335052420824927125704),(1291,8191340775256492564627),(1292,8191345281055680061587),(1293,130853629173902),(1294,1139543212648112304),(1295,1414193508872806426),(1300,1085497268072161446),(1302,136352328237113),(1303,1540348726211133462),(1304,138546586230899),(1306,1711436585461702748),(1307,121510666248348),(1308,1085496717980688557),(1310,13577366650333239574576),(1312,999917328870465671),(1314,999917328870744214),(1315,999919527894032538),(1316,74962293218737005958660296),(1318,8191340776356541169818),(1319,100615380688935),(1323,1117012566838542363),(1324,8634112159971199967296),(1326,1117024661869609007),(1327,9187577558973267247304),(1331,17833685210871661313736710),(1335,136905573081145),(1336,7261870236196289693586831184281622),(1340,8389558363),(1341,1121530462131003561),(1343,75264192524140601371189414),(1348,136905573990569),(1353,8670811983992216232071),(1354,1558314196654440474),(1356,32438948675598),(1357,833266548458487961),(1360,68725584314442),(1361,8195009592078595304595239553302568),(1364,8634076146574324023500),(1367,175930249584696),(1368,13356577748428912345130),(1369,1121523314097250473),(1370,8892402629997260972201),(1373,1121528813870252208),(1377,1139547609419407541),(1383,68727597850716),(1387,93700237342093039540494358),(1388,100616656593031),(1391,172627285393437),(1392,12416549032),(1397,8781474434036165386382),(1400,1121530462130856089),(1401,8486502191785355919560),(1403,157236001693722),(1404,13208413754460270772294),(1409,9187550532427432263849),(1411,15772475614),(1413,1396163716999209010),(1414,8781708621217057087630),(1415,1080966175620202523),(1416,1121530463808970968),(1418,66524816007216),(1420,122608432824476),(1426,614085362801592058547415859383),(1427,8670969634721743126733),(1432,157244794028054),(1433,8191340772507713495179),(1440,193519952724033),(1441,8389140528),(1443,16644243548),(1444,16175128798),(1446,224855966539786),(1447,1842129483595890698),(1451,195164521971718),(1452,9335137998015013798062),(1457,118209782145162),(1461,1135024762164027481),(1462,8523395679382683443335),(1465,12013895848),(1468,9187577559522553233577),(1470,8781442908838840983698),(1471,71939720181063231424790694),(1472,1666466560019808338),(1473,37783101318056363772248104),(1474,1666430276203339874),(1475,3763460089243790032902),(1476,76473745650166570851860680),(1477,9335174027361318961352),(1478,71939572589096243238879400),(1480,12766281925974237085811),(1481,28110181767801028426719238),(1485,1071955679106105486),(1489,1085498367919333552),(1491,17531121683048928624328710),(1494,1040432130579177622),(1495,6937420966373134871370592548429897),(1497,1085496717980950733),(1502,8670960626972128403595),(1507,562985691509047338),(1509,76473450479736795956920521),(1511,1139543212648243401),(1515,9298244509318174605513),(1516,999917878961135639),(1517,1666466566462398514),(1518,1085468127255675049),(1523,102815948431406),(1524,121510733349021),(1525,32038452888361113923944458),(1527,1139544862318362829),(1529,136905573728345),(1530,136905372786861),(1531,891425033308082321392344514600),(1532,132505379938449),(1533,136903762043084),(1534,9150670557278186627245),(1535,8781695141208057913558),(1539,130304208887976),(1542,162179173138438),(1544,7674638247921580048399),(1547,1121515066753458342),(1551,972895730300797011),(1555,1121523315305275561),(1556,1932092074401251350),(1557,9335174030110903435433),(1558,1085498367650693201),(1562,109412029908191688335450154),(1563,157233853972505),(1564,1067475172176052429),(1568,1085489568872742976),(1572,1085463729074946190),(1573,819738705199775883),(1575,9335174029561080512725),(1576,8080516178031825715357),(1577,1121523865060548665),(1578,1842129483596013582),(1579,8191340768109532520602),(1584,93696068076206599713513494),(1585,157236001693710),(1586,777460801234050365134383431720),(1587,36272091640008665385730100),(1588,121510599155912),(1589,8486484144393913065499),(1591,28110587807869520008265734),(1593,842273747645841542),(1596,1288079527045980215),(1598,1135043455740772441),(1602,1121523315305160857),(1603,1121530463137489065),(1606,12618090910408166268998),(1609,11142090152090762821673),(1610,9335174031760506552529),(1611,1950089428668301334),(1612,1139543212849496237),(1617,8191327264457341853834),(1618,842273192118280246),(1620,1058448728716075162),(1622,224854087524358),(1625,1747432393037717551),(1626,222657211752454),(1627,409875948964806685),(1628,1819489987075645487),(1629,102816485294234),(1635,981904030141407378),(1636,188572150399041),(1637,3911052058430999224326),(1638,8120705080),(1643,1085494515534741673),(1645,12953542824),(1647,157236269916174),(1648,9335052420824927109274),(1650,9150670557827942441133),(1651,114912589840528),(1654,98416425255046),(1657,8781492448434943303819),(1658,8486502191235264069766),(1663,1697181528371671154694),(1664,16175055023),(1665,1040432681274695830),(1669,1135039063399309484),(1672,31131758528153741401669642),(1674,157240632500238),(1677,11437499272096421175334),(1684,6899911046515867697290),(1686,1414162722278776874),(1687,8634058074443668545626),(1688,16175054894),(1689,13651113095330943262770),(1692,1071985919098724522),(1693,9664061455),(1695,842267148361449518),(1699,824256600088977543),(1702,102816283992218),(1704,8781690634858845749382),(1706,1071958427885191337),(1707,995415378779332754),(1708,139104597278893),(1709,9335169526511208620205),(1711,1139539913509036205),(1712,15772401839),(1713,824258249557745814),(1714,1004420377198420115),(1715,106113408557071),(1721,1085494518353567920),(1722,833266548525547670),(1723,837755298839748666),(1726,8634076146023963771018),(1727,968374537145409671),(1728,8670987648018593210506),(1730,138553096110173),(1731,1121528812057993369),(1732,15827824379233628250182),(1733,16175194339),(1737,1058470170803527855),(1738,8781708627814932406441),(1739,67103352950441142543122578),(1742,96217066512527),(1743,6494042137350181625991),(1744,788223404620783751),(1748,1085496717980590253),(1750,139104932790453),(1751,8670969634721742692491),(1752,1067475718978773158),(1753,132503030800430),(1756,21475369016),(1757,1139543212648267957),(1758,1121528814205984944),(1759,67103500542408130997485714),(1760,307042983687456023622700843014),(1766,13355929156955920621615),(1767,616563963369134864528970277043),(1769,35737819283481),(1771,136353804386393),(1772,14362542169),(1774,8892389088408227872910),(1776,8597218688323234226386),(1777,1071953480082833547),(1781,9187478466036227449016),(1785,819740898048262171),(1786,75264635318068610969821394),(1787,119311374590104),(1788,175930249584688),(1790,75264635367608206870896850),(1793,102265051635847),(1795,13208386729564038815782),(1802,101167351849095),(1803,75264635363083714307678375),(1804,75264635363083714307678358),(1809,16979959866),(1811,1058470172212715693),(1815,1121528813870055513),(1822,842273747646120104),(1827,9335110967619747274927),(1831,8670969634171383144587),(1832,160950038792278780000107315206),(1834,6899906535768945041562),(1839,6899911046515666509959),(1840,101716906614955),(1841,8389263389),(1845,68727060570129),(1849,213310893596689),(1855,3408064),(1857,71939166783244619765596315),(1859,11437499272096421175318),(1861,136901614297260),(1862,1080983769819512859),(1864,824254950418882710),(1865,76473708761184222754242733),(1869,126456051392551),(1870,11142342363015744405542),(1874,9150620988537844391975),(1877,1058448728514699406),(1880,1085498366912831664),(1881,1396163716999208998),(1886,1819518574713471015),(1889,1121523315305357481),(1891,222654258888719),(1897,136901614207129),(1899,8744797145060078903469),(1900,157233317101585),(1901,222659493994568),(1904,297140974715081595626671513649),(1906,98967926202513),(1907,224308761436232),(1909,1040432681274515591),(1910,6863017558368784269427),(1913,1058466322579603590),(1915,16980074664),(1917,8781708649254805168267),(1919,1585335795895197713),(1920,8523413698179507732623),(1924,213858971246598),(1925,1121530463808970936),(1935,792729753094307879),(1939,213858702778378),(1940,16979919005),(1946,14966014038),(1948,13872496542763753201720),(1950,981890832175677456),(1951,68727060570159),(1952,891425031574052344718489354278),(1956,2176950012070290743302),(1957,8276109519629990815796426610901030),(1959,950361788171845811),(1961,1085497268340654256),(1962,1139543212648169648),(1963,1918673077040220094479),(1966,1121528814004240556),(1967,532536),(1970,8781713157803979694253),(1971,132503232192657),(1975,824242854582894726),(1977,7583834159),(1978,1121523314298642585),(1981,1010267275345448851108805279782),(1984,2398310943704054120463),(1990,157242377297934),(1991,16643727447),(1995,824242854582960266),(1996,102815881297948),(1999,235851083079706),(2000,102816418168989),(2004,194069641224206),(2007,12214525975),(2009,16107307089),(2013,16912711773),(2014,136343804387383),(2015,623997044324505298112966164652),(2017,134705812177063),(2021,106114953125934),(2039,1117015316020772951),(2046,8781713157805120503947),(2049,157242646298638),(2052,100616455241785),(2054,1121528813870317752),(2055,981902378725490711),(2059,6899906534668695126150),(2060,986391133134340230),(2062,134702188298408),(2064,1121528812863299737),(2066,28110882991803498058055720),(2074,131957099831405),(2075,136351656190009),(2076,1121530463137374361),(2077,532528),(2084,990912328102002771),(2088,1558304301049856011),(2090,108203104088588605979025455),(2091,157234122432526),(2095,1121523864994062489),(2097,157244525559822),(2105,8855491099955487432747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd244ac3c30841 0x1e7420f48a387f2 0x21b47de8db8914b 0xd64456c56511b2) (w 0x15dc64a8610916b 0x180427f820f1716 0x22d62ea88b50342 0x146245dc11b0ef1)) (q (w 0x1e1c271844f0922 0xafc30f48c18cae 0x218c0e18e071ebe 0x1f0c3cd886110b2) (w 0x45482448c38cba 0x9fc3bc8621118f 0x18d464c83e51186 0x157c1ac865d0f86))) (q (q (w 0x14b41f885771716 0xd3c2ea8bf50412 0x230e4608d59116a 0x188408a841319c1) (w 0x2104421827f0ef2 0x15dc461869d0bc6 0x1e6c31a82bd0abe 0x14b41f8865d0f86)) (q (w 0xd3c6ac8bf50412 0xbe2310c8b51182 0x9fc437836f0e3e 0x20443fb42f9857a) (w 0x178c42082f910b2 0x1884308860917f2 0x14b41f8856511b2 0x83c10486350caa)))) (q (q (q (w 0x23041a78d5917ea 0xbe645a83590baa 0x188642c813d1ebd 0x1de47af811b00d5) (w 0x22d417c835f057a 0x210e1748db88fef 0xd643fb88bb1055 0xaf431088b506be)) (q (w 0xbe617c834f06b2 0x44a041c0830e6d 0x155c32440418082 0x1bdc36087c70f52) (w 0x2e322abc2e105ca 0x77e0b885e303be 0x1882324c5211109 0x31ac3bc4621869e))) (q (q (w 0xfc469785568def 0xcbc174811f0396 0x1a142f68db9143e 0x236413f852d03f6) (w 0x1f0c3cd85650d92 0xd7c71186f70cba 0x47c3bc432f85f2 0xbe41ac832f10e2)) (q (w 0x148441a411f9c46 0x3d7c1f882e90aae 0x1bdc08f882b0412 0x388c32e879b0f86) (w 0x7ec34285ed0a5a 0x47e17c835906be 0x40ec03582351b79 0x138c37a406b9ebe))))) (q (q (q (q (w 0xba42248870865f 0xcbc6ac86350c4a 0x18241fc855f0a86 0x2fd41078c99143e) (w 0x47c2f0835f0baa 0x197446f85650d92 0x146a224c35905f2 0x189431a869909c6)) (q (w 0x1cf43a088df12d2 0x21a409e88591b72 0x4f62f086090abe 0x150e31288e11b71) (w 0x32641fc84490279 0x17845fa834f041e 0xd642ea82bd023e 0x4f61748542823f))) (q (q (w 0x362c31984910349 0x694451860c834b 0x17540d084e30c02 0xd7c17c81f48893) (w 0x31044f78f5e83eb 0x210434e85df1026 0x150e1ac8d5b1d26 0x205c09e889900d5)) (q (w 0xd7c17c82bd0dea 0xfe4304855f06b2 0x7d42a185e10c1a 0x204c420406b8baa) (w 0xca40d28c98827b 0x6960d084e30c02 0x6840d287f9089d 0x83c08f82bd00d6)))) (q (q (q (w 0x69611a903a80d7 0x1ac1ac82bd0c41 0xd3c107844880d7 0x1ae08f82bd00d6) (w 0x5c42c183f9065d 0xd7c17c8a37041e 0x1ac31a85d50d32 0xaf41a7820f0892)) (q (w 0x2ec25d406b823e 0x117c15d82af01a6 0x1cfc4e785f88177 0x1c6a069c4ed0482) (w 0x1a3423f80c3017e 0x47e06a866c8187 0x1c2c3008bcf12cd 0x113436241f58b8e))) (q (q (w 0xe8c44b42af882e 0xe2e20e838a86b3 0x8b478081e30a5d 0x66c0bb869d0462) (w 0x35440f7852e845b 0x31c41343a38012 0x19943dd8d7709d6 0x12dc0b5837e818f)) (q (w 0x10466b98abb0822 0x403458882b502ed 0x19a220bc25904a6 0x20a451a44499852) (w 0x12de2d9883088bf 0x3d7a0a4c2df0291 0xba41a6454385be 0x160e07c8290869b)))))) (q (q (q (q (q (w 0x17e2041c2430105 0x2dac46245d58b62 0x1a36664846e8c43 0x100c51e878f1dfd) (w 0x64e2ef81928def 0x3d7c81d844d1dc1 0x52a22fc79108be 0x1cfe0ba83031cbe)) (q (w 0x37e23c7ccd702ed 0x2e223ddcaaf00f6 0x172c7b244fb89f6 0x1fde12c82308f8f) (w 0x1bc41b8880702b9 0x40642de47f991b2 0x85a2dec1990da2 0x143c55442178e7e))) (q (q (w 0x46606b81188e7f 0x4b41df87530db9 0x20c43f383d900a6 0x17a40c887f6825b) (w 0x1d4e01085128dbb 0xdc23fbc2511b3d 0xdfa403c15b1196 0x1abc26d46598cb2)) (q (w 0x4443fd48298856 0x286c65d81768223 0x21be2f381ed1d56 0x81244bcc6f08dd) (w 0x318c1658eb30096 0x816378872115ee 0x365222bc57508ad 0x1a744d548998d3a)))) (q (q (q (w 0x15ee03e857a9147 0xc340ca8a7f0ab5 0x4322adc5750d3a 0x1f323c2c7850fa2) (w 0x2594313468b8d16 0x1f362948b028c4f 0x8120c5c5e50315 0x15943e58087043e)) (q (w 0x2e1a2f2c0e90ad6 0x125402581230022 0x224c2b5866d0892 0x61c53847d1883a) (w 0xe7430d489381ca 0x146a1cec5670a72 0x31a42e844f789ee 0x824138852b0766))) (q (q (w 0x68423b810d0dfa 0x36ea104c69d0c02 0x301c306426784ce 0x9c634e82531892) (w 0x2124631807d1435 0xb42b286f10d3a 0x318a1d9c02110fe 0x212476981770af6)) (q (w 0x159437884778d3a 0x21fc01685710766 0x4072010c4910042 0x37c26884bb1c4e) (w 0x17634e852900ba 0x173a06fc69d0b55 0x14b414b837f0c5e 0x66400489c51746))))) (q (q (q (q (w 0x37c1e184d10336 0x1f1c6d485a504a6 0x1a742e58171129a 0xece24b84a481bf) (w 0x3d7a252c2871115 0x2e4c16341498292 0x9b4363896920ae 0x38c424803b10da)) (q (w 0x21fc06a80e901ce 0x262c416885b0a22 0x1fec4c584010cda 0x9b443644019116) (w 0x35407488490076 0x100428e864f12d2 0x216c4c5888b092e 0x2b7a200c51110fe))) (q (q (w 0x354424872504e6 0x1bc436487e915ee 0x216c416898b0aca 0x1006200851110fe) (w 0x280c355416782ce 0xc4229cc69d1b02 0x5947d9426784ce 0x159e0b281668623)) (q (w 0xdbc6dc81af18c9 0x38622bdc8d90d92 0x1af22d2c02d061e 0x2c2c1658ebd030e) (w 0x3e0439845cb81d2 0x174620f898513da 0xf8e17380db07c5 0x1a7a317c5211165)))) (q (q (q (w 0x1fc20240c18182 0x1f1e077848880ff 0x210422d8c970ac9 0x1444410445b90a6) (w 0x5f601d817c9043 0x285a45ac5e71619 0x5cc01f48bb8a22 0x10f62f0843c807f)) (q (w 0x103a193c5e9064d 0x1444417440f8bc2 0x20a62888828905f 0x16aa03cc5e700f1) (w 0xca43d845ab8bc6 0x146c27384cc8f63 0x1b5c3fa48c19682 0x214c428884710ae))) (q (q (w 0x231614082ca9187 0x210450587691089 0x81c1d1828c9197 0x340c38383df01da) (w 0x26f40cd855b01fa 0xb4288869d061e 0x240a684f0840f 0xb418789271396)) (q (w 0x233621984da829b 0x381a0cbc1970185 0xf6c63748a5914a 0x318430548d18736) (w 0x34ec2b5460b85d2 0x236e452888491a7 0x237638f80d5149d 0x238638782c10cd9))))))) (q (q (q (q (q (q (w 0x1fa2d0c4cd0b41 0x11d437c86b50ec6 0x205203fc4e509ce 0x20c2176c88b05da) (w 0x7bc7fe44e784f6 0x5ac5fd8b108df3 0x238e34e8efa8ec7 0x5ae0b58bfb2019)) (q (w 0xad60b582b50ec5 0x1260de81c10091 0x1ef42a982290a5d 0x1a7420b847917f6) (w 0x6f62b685110ea6 0xcd20e0c2ab1a05 0x212413f893f1422 0x241c0ad807d1116))) (q (q (w 0xdc20a1c6e70286 0x50e0a18739206e 0x210a114c07916c5 0x20b2155ca1f12aa) (w 0x36e4436433582c2 0x11e61a18a2d082f 0x68c27583511059 0x154e28884631e6a)) (q (w 0x1bd47af80912075 0x24608e87c90c66 0xd1c1a8886d105a 0x1ef62a984631e6a) (w 0x1a745fa81bd1f7d 0x6fc31e80fa91cb 0x183430785b10abe 0x5440d2865d0f36)))) (q (q (q (w 0x107c1fc83a10f5a 0x220c29087650c66 0x14443a9869d11ca 0x27c4368553110a) (w 0x118c79a87bd111a 0x27c567888a813f 0x1d4c2a987bd111a 0x2b8433e409f8a22)) (q (w 0x29e431a845316f2 0x1d943af83f90922 0x1e3a0dfc5ab111a 0x7b41f8852d0696) (w 0x1d4c04f81bf0b56 0x27e2318f350a22 0x21b411a81bd0285 0x20540e58161045e))) (q (q (w 0x70442487e50fbe 0x20b42a087530d3a 0x354322807d06ae 0x118c79a85110f16) (w 0xf020a1c09f10b6 0x2a543d7804f0846 0x19a43bf888d0346 0x1b740a18176837b)) (q (w 0x340de82670a5a 0x19143c5874300fa 0x1d4c34e85870b56 0x150442d84631e6a) (w 0x5da0a1c511013e 0xd5c0dec82d06ba 0x27c42d84631e6a 0x8bc12d8848837f))))) (q (q (q (q (w 0x96e34e82590fc2 0xef420c84230e8d 0x1d7c54a87af0742 0x1d0c44681a30eca) (w 0x6fa1aec6690efe 0x3412d835d06be 0x1e2c416807d01aa 0x3cd43a983570c8a)) (q (w 0x27c2a0885b08c6 0x27e0a188850a22 0x50e0f1820f0b35 0x1c1c68180490451) (w 0x66c297803b1d16 0x12628887530a5a 0x12145b181b500f1 0x14bc01d87071a06))) (q (q (w 0x14443a9852d0336 0xc0403b817680f3 0x1e416f85f51266 0x14bc0a180491116) (w 0x221c28887530a5a 0x12601d886d013e 0x195c39c86f3110d 0xec436809f00ef)) (q (w 0xe601d803880f3 0x9cc340847b05b1 0x1484452861f0abe 0x1adc31a8d5f110a) (w 0x14443a981791c2e 0x5d4441865d0f86 0x50c0a58eec8287 0x50e0ba85110ea6)))) (q (q (q (w 0x6d616d89b916c5 0x20fc4428d5f06a5 0x50c44581b502f2 0x221c28887530072) (w 0x12404f865d0f36 0x175201cc0791106 0x7bc47185a9046a 0x1a742b0883f110a)) (q (w 0x22340d183168287 0x50c4458735036b 0x6640bb828b0012 0x14443a98179031a) (w 0x1e6c32b87b7110e 0xec436809f0cba 0xe403c88830092 0x1f42cc85408093))) (q (q (w 0x3e4676856b0cda 0x12416d82d701aa 0x191442d40498a22 0x1f4046850918e6) (w 0x3cd434e82311bc6 0x221c35d87fb08c6 0x12416f87cb046a 0x1e601d886d013e)) (q (w 0xc0c44589330be9 0xb440bb82cd1ac6 0x12416f8079031a 0x221c01d886d0072) (w 0x11e45704039813e 0xc6c20b4049836e 0x216c06d88150092 0x212416f8d1b0592)))))) (q (q (q (q (q (w 0xd3c44d404982f2 0x35460f87f280f3 0x1e442d878b04fe 0x267c25881070c6a) (w 0x1244248f3512b6 0x1ce42b287210072 0x14443a9809f0cae 0x4546a6410788c6)) (q (w 0x1f9406d885b0cda 0x118c79a8107102a 0x21b20a1c0391092 0x20b417381bf868a) (w 0x1b1c06d85070592 0x78e2b287210cd2 0x20544ad8fc3133d 0x5e44248f3503c6))) (q (q (w 0x159439080390092 0x14443a986570e72 0x21b20a1c14308c6 0x13435a8161065a) (w 0x3441680e1102a 0xd5c3c587e50fbe 0x216c2a08d1b1272 0x159439086690d8e)) (q (w 0x1ce4421886c8453 0x13c67f425b8cae 0x13ac166c54f098a 0x56c4c48161105a) (w 0x1b1c3c388870432 0x20540a186690efe 0x1d4c32b822903c6 0x3cd404f81790a22)))) (q (q (q (w 0x212407080e508c6 0x210c2b742d18072 0x32a4416835102c2 0x19b2196c115023a) (w 0x2054445832d05a2 0x1ce411481e30286 0xe442481790cae 0x1d4c2318f35013e)) (q (w 0x47416641438a22 0x78e4168d1509d6 0x267c08381bb2039 0x78c0b08a2d12b6) (w 0x39407080db102a 0x50c13982cb058a 0x14443a981790092 0x221c10c84631e6a))) (q (q (w 0x1b1c32b87870e72 0x159439086690efe 0x12601c8849013e 0x3e62083c2c31ebd) (w 0x22144528883190a 0x1e430f851f0a72 0x267c258855f0c6a 0xb7c1608a2d12b6)) (q (w 0x58443681071ebe 0x39407081e3028a 0x118c79a85110ea6 0x195c3c388870432) (w 0x1f0c334877f0d8e 0xe4424809f0cba 0x8d40b081e480f3 0x1f408e8231105a))))) (q (q (q (q (w 0x1a7403c856b0cda 0x1e602484631e6a 0x8d404fcdd3037d 0x141c03e882d0462) (w 0x1a7403c881512a2 0x19a436384631e6a 0x1e602480391092 0x24e43ef807d141d)) (q (w 0x12403c885b0a82 0x19a436380391092 0x3cd428887530d3a 0x524018403988c6) (w 0x221a024c7e51092 0x1e611a82411576 0x144442d85410091 0x205442084631e6a))) (q (q (w 0xc2024c039005a 0x41e01c884106de 0x122c72a839112f9 0x11641868c07105a) (w 0x36f43b1871d08aa 0x2fe430182b502d6 0x1e43fd888707f2 0x3cd411a823f0482)) (q (w 0x39520a1c03108c6 0x5e40e5814b061a 0x34541128223022a 0x1ce4373870902b6) (w 0x118c79a8143020e 0x12401c802d1082 0xc0c1868fa0820f 0x5641ea842c8287)))) (q (q (q (w 0x47428c851b098a 0x1ce43bd86e709d6 0x39520a2c74112d2 0x654110897d0396) (w 0x50c0a58179033e 0x5aa0ddc7091082 0x8d412088870286 0x1ce40a2882d0376)) (q (w 0xb440a84631e6a 0x21404380310092 0x41e01c8841020e 0x8d444382151b79) (w 0xc0c1b8892d02ee 0x210401882df061a 0x405a083c1070072 0x52c183819f032a))) (q (q (w 0x2c62083c049020e 0x41e083803b0072 0x18cc33687430859 0x13ac08e8087010a) (w 0x19a4363882d1a2a 0x4642d0880c8287 0x68a08cc66d0e86 0x18b4446414586a2)) (q (w 0x6b4260844f0c2a 0xe241fd83d5110e 0x18cc24884a3099a 0x1e9c3ab88c1028a) (w 0x4640918cb50d7e 0x1e1c3308087010a 0x19a43bf86570fb2 0x3d7208cc65d0f36)))))))) (q (q (q (q (q (q (q (w 0xfe4306860f042a 0x1afc44383491182 0x35c11a8241024e 0x15ac3da815b01b2) (w 0x1e1c36381430232 0x220c32b86690aca 0x14443a9869d020e 0xb440a84631e6a)) (q (w 0xe442080310092 0x364375888a81b3 0xb440a88410062 0x87c04f40318072) (w 0x27e2b287210592 0x27c173816310d9 0x36c0a1856b1a76 0x205402480311092))) (q (q (w 0x3cd401c8841005a 0x35d416d403188c6 0x12635a84748073 0x225204fc3c518ad) (w 0x14ac32040d997d2 0x8c47308232820f 0xc4522837e8233 0x50e258816c8247)) (q (w 0x33fa0a2c22b1081 0x3bc085416b830e 0xc4187892a81df 0x67e2e6864c832b) (w 0x1a7a0a3c643028d 0x2f643d741bb8062 0x14720dfc0310cda 0x3b9c3a884710736)))) (q (q (q (w 0x1e1c24d422189e6 0x4435942238dce 0x2fcc4454229801e 0x3bdc16386331aaa) (w 0x1a7479a8629111a 0x163426f84e109c6 0x72c32b87d90776 0x39c2b5422b9102)) (q (w 0x8a4381874d084a 0x16440ff8ba703b2 0x210408a885b0456 0x104c3d5866912d2) (w 0x18d431180b5088e 0x148433287c10c3e 0xe1c24a847083b3 0x3cd435c874b01ce))) (q (q (w 0xeec1df84e10eba 0x76441887e707b2 0x19a43ba8881022a 0x2d430f84470826) (w 0x19943e085210c46 0x14402987e683b3 0x22ec62a887e80a7 0x1ae40058229134e)) (q (w 0xeec1df875d0ec2 0x20c43f3812d07b2 0x9cc059833f0396 0x19a4363805303b2) (w 0x220442081150a42 0x9fc165412d90b6 0x7fe018887e83b3 0x3762115c1af1925))))) (q (q (q (q (w 0x22640c0423f8062 0x35640bb41819c8e 0xb061898840856b 0x265a161c0310a25) (w 0xb360b687db0ae6 0x19f2168c69d0f99 0x130a181c2b30572 0x4840b5430784e6)) (q (w 0x182c237416b824a 0xc4e46f86c30ee6 0xcb63e483ad1b11 0x4402583db112d) (w 0x15ac31987750736 0x1a9433487eb0cda 0x18cc46886a486a7 0x19b42b5804b0022))) (q (q (w 0xd76334877508de 0x8fc0ff80dd06a5 0xdc66e7837e847f 0xb421d0c42f1001) (w 0x1a742ba852917fe 0x5e416442d18062 0xdc402e43ad8ff2 0x13440e388010976)) (q (w 0xb4429480350786 0x1d1423a405d8d3a 0x1dd4646839b0716 0x71e33486330d4a) (w 0x2aea168c06f11e5 0x20521b8c3f9046a 0x414435a423f847e 0x340c07683a28717)))) (q (q (q (w 0x1f416f89bd1dd6 0xc434e815d0ff2 0x7fa1d1c19b047e 0xb7c1e543bd9f1e) (w 0x340c0e0822d0783 0x10fc1d180d5175a 0x159411f802d0062 0xd4a0e0c6690d8e)) (q (w 0xef40e0822d9f5e 0x30340c443a383fe 0x1f41818b9a8313 0x32141dec69d0ad6) (w 0xc443f8faf047e 0xe8c0e0802d0922 0x332c0ad43a3847e 0x1dfc3638743098e))) (q (q (w 0xd4c43f43c58cd2 0x21fc7d783a30062 0x3a1a0e0c0310382 0x231c346407b80f6) (w 0x1cf442143a38c9e 0x2a6c77643138626 0x6360bb818d047e 0x5044d9808f1245)) (q (w 0xdc0c681ed0b7a 0x636368823f0d3a 0x135443781f30fd9 0x14b442d81ed1b26) (w 0x3a420c6c52d031a 0xdc0048ddd01da 0x8fc1b2808f047e 0x125c1a943cb8da2)))))) (q (q (q (q (q (w 0x3e340aa83d59116 0x105e33486c71006 0x7fc0c683290796 0x14b4018851317fa) (w 0x63611f802d0382 0x3ecc1e5c4a510fd 0x636018818d0833 0x8fc01b80a502ed)) (q (w 0x3a40ec40a58da2 0x125c074831283b3 0x7fc436888b1092 0xc42898bfd014a) (w 0x8fc01681c10a5a 0x135454983f4814b 0x10546c985bd0282 0xb442d86d1047e))) (q (q (w 0xc4289852d047e 0x1f413980ea8627 0x364c26a886f1952 0x14b411f802d10b6) (w 0x7040c683130a26 0x3a4415a40eb8062 0x3b4271863508a6 0x2401b82c70266)) (q (w 0x8fc01688831116 0x144c3688365110e 0xc411f802d0a5a 0x21241a688868267) (w 0x1f3c099886d1116 0xca443f86570f0e 0xc40e080a501d6 0x53c32c8176814b)))) (q (q (q (w 0x1b6c6c384b30cfa 0x36a45d9823f1da6 0x144c11f802d014a 0x3ae0e0852d0062) (w 0x1d543708d5f02ed 0x14b411f830f006e 0x1fec40588868267 0x7620c6c0eb10da)) (q (w 0x212457b8c6302d6 0x63404b885b1106 0x19a4363887f0432 0x3ac09985650e42) (w 0xc428986d1014a 0x8fc01681c10a5a 0x313c0c08176812f 0xfb469c834b0966))) (q (q (w 0x3ac04b81ed082a 0xc434e8513014a 0x704296823f005a 0x8fc1858754812f) (w 0x38c07386b4814b 0xabc4d1804506a6 0xdc24b82c706b2 0x5dc445852102a2)) (q (w 0x21fc4418885094a 0x1e1c11f802d014a 0x1e6c33287ab0cae 0x70404b80310cba) (w 0x1a040378c1681d7 0xe2099c23f061e 0x12441a980d505a2 0xe632e879b0266))))) (q (q (q (q (w 0x12442328b8115e1 0xabc3a34133847e 0xd4c31980e307ae 0x2429080450266) (w 0xe41c18387110a 0x3ac0bb84c91106 0xb4052836510fe 0x19943e087ab047e)) (q (w 0xe60e080970062 0x18aa052c1c11105 0x22342d880eb88a6 0x195c3ec8d5b19ca) (w 0x8fc01680390382 0x157c61686a482a3 0x14843598e070266 0x3bb40bc80a5110a))) (q (q (w 0x5d41298151061e 0x8fc016869d0072 0x1e6c33287c110fe 0x29604b80310cba) (w 0x1f443a18b4d0ea1 0x1dfc8284133838e 0x22099c6690266 0x125c445801909e2)) (q (w 0x3b407883530a26 0x8fc016814101aa 0x53467240198062 0xb0c11f834f042a) (w 0x8fc01681ff0032 0x102052c1c1014a 0x19f434083f70576 0x40847698177034e)))) (q (q (q (w 0xb424884971116 0x3fc43f81c1047e 0xc400180a5000e 0x138c824405f80be) (w 0x19c02f863300ea 0x1dd4052887f00c6 0x17e16180310cd2 0xc5406780410d01)) (q (w 0x125c445902102ee 0x1c07f887f0922 0x59c0188003014a 0x8fc016805f0b12) (w 0x9640d340418586 0x137c030822f0466 0x18cc03a84e30826 0x16240b381350082))) (q (q (w 0xb434e800300be 0x1dd4052887f047e 0xb0c01881c10cd2 0x69c04789f28083) (w 0x941d4405f8d3a 0x6c11940258d3a 0x33c0128113002e 0x59c02f8177062a)) (q (w 0x222c8108b8d04ba 0xb434e8491092e 0x29443f81c1047e 0x1040fc82c30062) (w 0x105c43f4017812e 0xc47d7887e8037 0x29443f801706a6 0x3ebc2b540178062))))))) (q (q (q (q (q (q (w 0x5e4118807d004b 0x157c43f888311b6 0x94c0e4820d0c12 0x8fc016801702e2) (w 0xc40e080970d3a 0xc0c0bb4017814a 0x124424b888b2042 0x8b4018887f047e)) (q (w 0x10601880a510fe 0xb4020825303bd 0x70400b80a5047e 0x106773888c802f) (w 0x3bb42af817911b5 0x220c7c7830f0d02 0x25c0e0823f0922 0x1d3c75e405f82ea))) (q (q (w 0xffc1aa8915055e 0x22144438521107e 0xf6c441865d0f36 0x187a031c6330d4a) (w 0x1c9431a82730c92 0x18c445830f1c32 0x17c1a9888301aa 0x5c0ff86650f82)) (q (w 0x8fc01681c1012e 0x1ba01cc03903f6 0xef40a5868108d2 0xb42488f8f061e) (w 0x17e32e879b047e 0x222c679830f1a51 0x1a9403180d51f66 0x7ec441805f06a6)))) (q (q (q (w 0x7fc01c801902e2 0x5c11f802d0d3a 0xe2a00cc1c1012e 0x11c23a80e301ce) (w 0x20dc46b88b7083a 0x21fc24a849710ba 0x12c2fd80568073 0x7640c38623054e)) (q (w 0x148413f8c6315ee 0x221c442884910b6 0x1a74441822d092a 0x1f0433486c70cae) (w 0x5c2b287210cca 0x6443f80970382 0x4b457b40178062 0x12f444188851092))) (q (q (w 0x8fc01682190586 0x25c0e086690d8e 0xca4018801910fe 0x1f42c24017802e) (w 0x1a740748c63077a 0x6633486c7047e 0x1eea02bc6530922 0x19944bb86570e72)) (q (w 0x215c63c886a80bf 0x3cfc02f4063914e 0x19e0b2823e80bf 0x8fa037c161104d) (w 0x29600b80978ace 0x403a067c161047d 0xec43f866d018e 0x5840628031002e))))) (q (q (q (q (w 0x292063c23f002e 0x8fc00b80c702c2 0x336c3d98416814b 0x5c052803b10fe) (w 0x6403740c78062 0x5947d984171cc6 0x2234063822d0922 0x8fc01680a5068e)) (q (w 0xc400b803b10fe 0xc0414682d6802f 0x1be00b823f0336 0x8fc18a85af1e15) (w 0xfcc7b740a5802e 0x31e11f8e9115b2 0x4b634e87210759 0x506427864710a9))) (q (q (w 0xc412c803f0725 0x5367d986a4807f 0x21240a8c98b0a95 0xc443f802d00de) (w 0x2fc04e416b847e 0x2ec08180090976 0x134445a89d91abe 0x36a42a286d1064e)) (q (w 0x14a401a81770a8e 0xb400b80310d3a 0xd6161823f0802 0x2422082971329) (w 0x378c4a7859b0a0a 0x1a740cd817704a2 0xd44c4809d802e 0xb0c11f8401005a)))) (q (q (q (w 0xc3c383403582d6 0xc40a8887e8177 0x94401a80bb1092 0x1004016816b02ee) (w 0x2dfa01ac2c3047e 0x64412b813f0886 0x5c018869d02e2 0xd405dc23f005a)) (q (w 0xd6161823f0802 0x1bc081c0310035 0x532037c23f005a 0x15c4052849102be) (w 0x5c11f803500de 0x5c2948e2680df 0x2960bb823f005a 0x4541438a9910d1))) (q (q (w 0x351c13985eb09be 0x14041fc8ce7011e 0x28143068a291bc6 0x151c43f801704a6) (w 0x1a7476b82c30062 0xb40cd80b900fa 0x1b5c40440b9847e 0x223414388bd116e)) (q (w 0x27405c8fb306be 0x21fc11f802d087e 0x1bc05281770062 0xfe45eb409d806a) (w 0x2962718be90a36 0x137a04ec09d0205 0x242f5897100c2 0x81c1ef8be9052e)))))) (q (q (q (q (q (w 0xc3c07e8f750a8e 0x8fc01680170062 0x189c05240b98586 0x23c03084df09c6) (w 0x2df40ce86350bfe 0x7cc2d88db11622 0x1b43048411087a 0x1a74207856d04a6)) (q (w 0x223411f802d0062 0x1861af80170586 0x4b40d782e11219 0x8fc016903b01d2) (w 0x3ecc37a84f30aca 0x124c24a886d111a 0x1847d9814d1186 0x1740fd803110fe))) (q (q (w 0x2e41af823f005a 0x1bc0bb8035002e 0x8fc0af809d0586 0x3ecc2524035806a) (w 0xc443f80c700bb 0x6c05d823f005a 0x230a030c0350062 0xe042488fb30ca6)) (q (w 0x2acc642803f021a 0x115c2ad831d0aea 0xd40c880bb00c2 0x21fc11f802d002e) (w 0x9744e240358062 0xdba01fc69d0b8e 0x28c05083b90fa6 0x173411a806906fe)))) (q (q (q (w 0x24bc0f7841309a6 0xe5c1e486f90116 0x2406a836b0b9e 0x1c3414685bf124e) (w 0xc434e83010992 0xb0c11f802d002e 0x1ce4373900280c3 0xa5c36a82df1b72)) (q (w 0xb4c03e808d0012 0x15fc0308177116a 0x5c200886d007e 0x21fc161823f005a) (w 0xfe79480350062 0xb412b892f0011 0x3e3c1d14061847e 0x140c034c86d1f66))) (q (q (w 0x3b4779806102ce 0x3a4456c80c701aa 0xb0c11f802d007e 0x24ba01fc03110fe) (w 0x8fc0168037034a 0xa5c2a186d480db 0x22d4169808d0012 0x1004436806d02ee)) (q (w 0x5c161823f005a 0xc41ea887e80db 0x8fc38680d500df 0x2ff402e408d802e) (w 0x8fc016808d02ee 0x57c01a803110fe 0x1a202ec23f00da 0x3bcc03086f91a16))))) (q (q (q (q (w 0x31c06a80ed0012 0x1740b88e9115b2 0x8fc016869d007e 0x2624018887f0586) (w 0x12cc2e6870a807f 0x5c11f86fd096a 0x15c48108ddc80bb 0x15ac248888700fa)) (q (w 0xb400b83531cd6 0xc443f87fb047e 0x8fc187805d111a 0x17601f886d0586) (w 0x7bc33d85ad0b01 0xdc2d784b50966 0xb400b81730d12 0xde11f830f0586))) (q (q (w 0xb4c00482970da9 0x18611f8927002e 0x1840bb82570dbd 0x8fc187802d006e) (w 0x16942ee86d080c3 0x5dc14b80df0012 0xb0c00b8e910e4a 0x8fc016830f124e)) (q (w 0x1a406a805c80d3 0xfc01a803700c2 0x8fc0108352806f 0x21fc01b8faf007e) (w 0x2d0a01bc0170062 0x5dc6ad888d048a 0x3ecc436888b0ff6 0x21fc11f802d094a)))) (q (q (q (w 0x3a4438680350062 0xb400b83d501aa 0xfe018887f047e 0x9c202ec0351105) (w 0xbd40a340619b3a 0x24542fa83ff0c8e 0xb1c1fc8061110e 0x21b444584a5092e)) (q (w 0x25a402e817703f6 0x1e24018887f0cd2 0x3a4401f82c30a56 0x1bc06a870d005a) (w 0x5c11f8035006e 0x2bac2ac403f8206 0x17634e808b1dca 0x39cc37e80410de9))) (q (q (w 0x124c24a8081195a 0x15ac33683d10922 0x19a4363801706a6 0x162c154862a8083) (w 0x2f1c12482fb1e82 0x22345a18aaf08be 0x5e439487a70412 0xb6c35e817704e6)) (q (w 0x38c0738e910e4a 0x1743fd804101aa 0x216c4428009008a 0x1f643cd886d1106) (w 0x159432b865d11b2 0x1984018887f0202 0x14ac3c4872b057a 0xb0c00b8035006e))))))))) (q (q (q (q (q (q (q (q (w 0xb401f830f124e 0x194c4244035847e 0x8403a835308d6 0x1dd443f8017047e) (w 0xfc01880350cd2 0x3b46b281f08043 0xa542788d470012 0x8fc01680170062)) (q (w 0x3fbc43f40358586 0xde01080350062 0x21fc11f80190059 0xd7402b40198062) (w 0x21fc074823f005a 0x212400c84910062 0x860108037006a 0xae465d84d30b9d))) (q (q (w 0x7b41618017051e 0xb0a01ac23f005a 0x8201bc021012e 0xd1c1db403f80ce) (w 0xc443f80cf006e 0x6441340378042 0x22343f88e630922 0xcc0b38fb3068e)) (q (w 0x33c01b831b02ca 0xec161823f005a 0x33c01040198042 0x84161823f0ace) (w 0x342c75881128067 0x1be42f58bbd08ba 0x32a404780ff0da2 0x228c741818f0372)))) (q (q (q (w 0x35540b0825503e6 0xd40f68177076a 0xec16180170d3a 0x841a18031068e) (w 0xcc01f823f005a 0x1b1c2488476806b 0x14ac35486690fe2 0xd0c01b8161006a)) (q (w 0x5c00c8033068e 0xec43f823f005a 0x149a00bc0310042 0xd5c426401996ae) (w 0x2d22010c845104e 0x5c6b0402d802e 0xce00b8d008063 0x62c43f40359082))) (q (q (w 0x5c4af403781d2 0x10600b8b06807f 0x150444582ab1091 0x210202bc86d10b6) (w 0x3dcc443405d9ee6 0x199a033c84100c3 0x1d3a034c24d0806 0x2102036c16f09ca)) (q (w 0x1154670406f8062 0x19450e837f0816 0x28b43e5408d802e 0x25e1b28814811f) (w 0x3b6a04ec0170d3d 0x32cc65c8767175e 0x1bfc178877509de 0xa1c7af87c91686))))) (q (q (q (q (w 0x2b3c44640a1892e 0x296241878c8147 0x203a05cca2d1999 0x285408a83bb186a) (w 0x5c20981d519c2 0x31e00b89b48177 0x1ce408d88e11b71 0x45446640cf8cae)) (q (w 0x5c319866d09c6 0x1a9c206862c81bf 0x3b632b87d90dea 0x88463387fd0d81) (w 0x125424980ed09e6 0x45417282e10d9e 0x3d7c3c387d90eea 0x3a432b86690cda))) (q (q (w 0x198c00440ed802e 0xb4063806681fb 0x40e063884081ff 0x2122089c71b10fd) (w 0x147c2a4412d9122 0x19b408a86ce827f 0x54624b8147802e 0x32ca07fc0ff10d9)) (q (w 0x56c1b781679e12 0x5c62ef826682d7 0x5ce44f83571069 0x204c42082910151) (w 0x278c06a885b02e6 0x19a436380c50042 0xf2010c01701fe 0x5c05441738b06)))) (q (q (q (w 0x2a4148859e8153 0x5d600b848d0912 0x143f78a410d35 0x3540ba80170152) (w 0x5d633486c71662 0x1b1c1a988d5106d 0xe6c02441818cd2 0x1dd43228c8d010a)) (q (w 0x220435286330cd2 0xb520c5c8410093 0x2f740bb8b730566 0xc0fc818b0332) (w 0x1b1c01c835f0152 0x39c06a86690efe 0x5c443f818101c6 0x3fc0ba80ff0a5a))) (q (q (w 0x5c4010885b1092 0x2d62010c0ff0a5a 0x5c07f852d1ac2 0x22144c588128073) (w 0xe442d8d310153 0x28344184175802e 0x221444181d50a42 0x2aa4209865d0f86)) (q (w 0x140c0198841002e 0x19401c885b02ea 0xd82010c0ff0042 0x2fe42678e030862) (w 0x171c7aa808d140a 0x21a201cc1f70bbe 0x23a046c0211122 0x145c15e8039046a)))))) (q (q (q (q (q (w 0x2d6437c802100d6 0x177c2e385a702e2 0xe600b80ff0a5a 0x140c509863505fd) (w 0x5c40e5808d0072 0x8407f852d07e2 0xaf402b4039802e 0x27bc29088ae80af)) (q (w 0x104c3118f5f1086 0x1f0c32b87391552 0x20b2046c0170cba 0x9fc067808d0a06) (w 0xe402b806510b6 0x2102010c0ff0042 0x3c7c4204039884e 0x19600b817280af))) (q (q (w 0x125c1a980dd012d 0x5c01e806510fe 0x23e4218848811b 0x221c7b98841011a) (w 0x195c39c80211116 0x210c427402181fe 0x18aa046c6570e72 0x13cc2ce40978b3a)) (q (w 0x12ac316862b05ea 0x22342298aaf1686 0x1ce42f685871116 0x5ce01086570fb2) (w 0x1dec4ce82b10129 0x5d639c873b120e 0x127425083630c49 0x195c48a87cf0fb2)))) (q (q (q (w 0x21ac43085610c6e 0xf2a0c0c86910ca 0x210431580650be6 0x195c5a18f3f0fb2) (w 0x22344458637110e 0x196010817301fe 0xc2448a84a106c5 0x3d7c04687d909de)) (q (w 0x19431b86570dfe 0x8407f888d1116 0x914202406582e6 0x40ec35086f50b72) (w 0x1c5438b87591db6 0x2344218282811b 0x12ac1ce861f016e 0x23643e7879b0f86))) (q (q (w 0x1b1432b865d0bda 0x70c0c085650c6e 0x21a4431886b10c2 0x2de010888c811b) (w 0x5ce0e885bb0b25 0x13cc17882f5012d 0x2d0c37f8f5f0fb2 0x33945bf40978cae)) (q (w 0x60600b85e307fa 0x6044208f491025 0x18ac2d88203012e 0x1f6411a82f105ea) (w 0x2c32b8b431ebe 0x60600b85ed007a 0x714427839d1219 0xba417882f50ffa))))) (q (q (q (q (w 0x1f643cd84f309de 0x1bfc7af80970f9e 0x60431b86570cba 0x17b405b888b0c6e) (w 0x3fc0108065011a 0x16cc0498ee6811b 0x22dc45e8a35086e 0x195c3ec87b7115e)) (q (w 0x2de1f588b2812f 0x22ac48685210739 0x13bc10180b70836 0x12ac37f862b09e6) (w 0x2abc0d780970c6e 0x1f643cd888d1686 0x195c32e87390f9e 0x19401080ff011a))) (q (q (w 0x9e43f1402190da 0x196336870f015e 0x28ba01cc2350071 0x136c46681550826) (w 0x146417884e302d6 0x210400580ab199a 0x1ce408a8033007a 0x1dd436386570f0e)) (q (w 0x1ce404780170cd2 0x2e01080ff0cae 0x222a046c0550011 0x2e2a0885b0016) (w 0x5c21986d91059 0x5c1fe82da812f 0x2dc0a08308816f 0xb7c178816b1082)))) (q (q (q (w 0xe6c3c0844d0cb6 0x39c26d841308da 0xf6c06a815501d2 0xa1c16386cf09c6) (w 0x12f404b887f092e 0x195c3c387390236 0x222c33487750d8e 0x842a0811510b6)) (q (w 0x25e00b800b01fe 0x191c034877d18f9 0x25c41e88bf1162 0x46c44586570016) (w 0x2e01080ff10b6 0x1a600b80f90079 0x25e50985ff16b1 0xbdc05b80f11029))) (q (q (w 0x3a408940f185be 0xa3408c411381aa 0x179c0cc8d7f05b6 0xc4a3414181f2) (w 0xdfc1f28b250536 0x284c5e586071492 0x34042ef85c7012e 0x221204bc017020a)) (q (w 0xd6403f416b9026 0x22040ad80470766 0x1e6c07380e31106 0x197433687870d8e) (w 0x147c43f86570cd2 0x17b40b58171012e 0x1fe00b8d011082 0x4b204bc80310fd))))))) (q (q (q (q (q (q (w 0x1fe07f802100fe 0x1ba0b8c4ed110d 0xb7c666418180c2 0x6040b58841016e) (w 0x222c03f866d01aa 0x222c096800b10b6 0x4024666407f911a 0x10cc67a848f0052)) (q (w 0x32e481d40b7802e 0x3b1c66682f1025b 0x56c05b887f01c6 0x19b436380d51116) (w 0x5c68088410cd2 0x3f600b80fc816f 0x221a095c0170255 0x4ac05588830c8e))) (q (q (w 0x8407f80b71116 0x21a2055c07f0016 0xf0c295408f811e 0x10cc06184210246) (w 0x21fc411850301a2 0x33c07480db1076 0x23c05c80d510aa 0x2c33686570e72)) (q (w 0x3fc010807f0156 0x14ac06c88e6811f 0x10cc0618821148a 0x36c41e887f104a) (w 0x21ac42b80cf01d2 0x2ac33680d5011e 0x1fc005802101fe 0x8440a0400b802e)))) (q (q (q (w 0x23e363826c80ff 0x2ae2a0814910b5 0x2de00586850dca 0x13a43af8491037d) (w 0x12ac763812c8173 0x41a068c6570e72 0x20ec00484fd0792 0x364375881481b3)) (q (w 0x18c446680f501f2 0x454219812f0e36 0x3c442040d9802e 0x5c7af803d0142) (w 0x364445887f097a 0x8407f86850236 0x286005885b016e 0x6bc17880af0509))) (q (q (w 0x3d7c336870f0ed2 0x28415e888b1686 0x86005802110b6 0x2122050c54b10fd) (w 0x195c39c888b06ee 0x143a005c00b0042 0x1546df85ad0d5e 0x5c21980070e0a)) (q (w 0x2e005886c800f 0x862da83db0bed 0x2de2f0838f0a15 0x3662d783150cf5) (w 0x1edc2fe824d0ff5 0x462078c55f0cae 0x3d62f48ac30336 0x1fea078c0f1110d))))) (q (q (q (q (w 0x3c434082df0d76 0x2c0168fb3110e 0x3c424886a481e3 0x1222078c02d1f66) (w 0x22e052808b16c6 0x14bc77683b101ea 0x5c5618d610336 0x1f9447c882c814b)) (q (w 0x3d6440885b019e 0x150444281d50c25 0x104420824110b6 0x3c407a8849014a) (w 0x3fe01688870016 0x216c0238515038d 0x41e43f85311102 0x304419240ff81fe))) (q (q (w 0x22145b681d50bb6 0x5dc1458b070fde 0x20b41af807304de 0x150403c8bfb196e) (w 0x15d41fc888110b6 0x210425886770922 0xb400b800b018e 0x12c412780ff01e2)) (q (w 0x216a03cc0ff0016 0x212468188410092 0x35407480e701c6 0x19dc03c887f06a6) (w 0x12600580ff0922 0x10b435a84750a31 0x1b9c4b488d501ae 0x1ce43a08085010e)))) (q (q (q (w 0x216c2a08815100e 0x1e61ff8241125a 0x22040528841110e 0x3c4016800b032a) (w 0xdfc1e9868105be 0x12433c86550cde 0x2122024c0170016 0x3c402480a581ea)) (q (w 0x14340e6806c8093 0x1e417982ef0c26 0x90442d8541102a 0x220444383fb07fe) (w 0xb406388410922 0x12600580490962 0x41a036c4910459 0x22c2ae40498092))) (q (q (w 0x66c2978eed0232 0x22e00b85e91ac2 0xbcc1779025078d 0x9040fd84a3093e) (w 0x20540bb82b70d62 0x2b0c6138881110e 0x10b45a040d7832a 0x21c37389691662)) (q (w 0x201c39c8741010a 0x150440a8241125a 0x19541bf83d3110e 0x157c340867905be) (w 0x5c0ca866f01ae 0x22e561808b1082 0x2d043c988d902e1 0x31c42080d78922)))))) (q (q (q (q (q (w 0x4cc1e2408b8116 0x1a9423388810a82 0x1b1c59880e301ce 0x14c4045887f0cd2) (w 0xb40788049014a 0x5d437940498016 0x221c42d888d0346 0x9fc04a408b9102)) (q (w 0x22042b286c910b6 0x12404580959092 0x29bc03c4049805a 0x16c442084b101a6) (w 0x41424089b502da 0x1e600b83fb0c02 0x138c27581a10379 0x1e443f808b808e))) (q (q (w 0x321c440885b110e 0x35c0b640798c02 0x321c04540a5820a 0x29443f88810c02) (w 0x31c420807910b6 0x12c43ca881480f3 0x4a4050810502da 0x22e424888110b6)) (q (w 0x22a050c1050285 0x6d4443407980f2 0x2c016804900f2 0x3d7c0ab80648093) (w 0x221432e85210f36 0x15dc14940659106 0x177c7a9860f0b92 0x4940908d1080f3)))) (q (q (q (w 0x29607b810a8117 0x1e44557855f18a5 0x2fec0b640d38f72 0x1a2c0b640d7833e) (w 0x22d4575817681c7 0x256055809481e3 0x28407ac0b91119 0x41406b80f481ef)) (q (w 0x3ebc3c540d78252 0x220442d80d710fe 0x35e055800b012a 0x4a429583a701e9) (w 0x38c03140f590b6 0x11c33484e30d8e 0x216c07a887f04ca 0x35c04a88810a56))) (q (q (w 0x11e05580490016 0x1da024c9b500cd 0x19cc1664063805a 0xdec256869680cf) (w 0x4d404f407786f2 0x53c1bf4095802e 0x14b45d9882917f6 0x10ac2548af2813f)) (q (w 0x12b40a740ab802e 0x38e186875481af 0x2d6444288dd13d9 0x21042b2871110b6) (w 0x27b413c808a81eb 0x3d404f88850e3e 0x40ec0ad8237022a 0x1b1c42d852d0ad6))))) (q (q (q (q (w 0x21042b287110cd2 0x22e00588830066 0x2fbc29080bb1701 0x12b45fd8885132e) (w 0x210442d844f16b2 0x1da413c8166813f 0x22345a1821d178e 0x22c043809f0177)) (q (w 0x220c29680331082 0x1eac32e87c310b6 0xb6a045c00b1cfe 0x2d3c06a87a917ee) (w 0x1e6c33486c70ad6 0x23e44c540f58cba 0x1b1c2b5815b01ba 0x3fe40887fb0cd2))) (q (q (w 0x1244032815506a5 0x14b4005844f16b2 0x3fc04380bb10b6 0x22c43f80331082) (w 0xb62032c85b008e 0x104c31182730a86 0x1f0c2b580d519ea 0x262a045c0170cba)) (q (w 0x38c42d81491e52 0x48467f40bb8016 0x2ec4468e6b0292 0x2214290808b0452) (w 0x160c00480450da2 0x216c441852d0432 0x11c02e84d7110e 0xa7a022c065110e)))) (q (q (q (w 0x5c39a86d907d2 0x158c1ff83a48117 0x3b9c01787510706 0x39ac18b824b09e6) (w 0x1c94045888d1686 0x32b440a86cd061e 0x37408a898b1e12 0x15ac0ad80d501ce)) (q (w 0x1b1c32e885b1106 0xa92017c8870cd2 0xd4c3e284130926 0x262c0aa8f090db2) (w 0x19743e1885b022a 0x76a045c0170d0a 0x55467f82210452 0x52412381250242))) (q (q (w 0x22345a18e6b062e 0x11c10c802f0176 0x216c44186570f0e 0x159436486690eea) (w 0x21fc03288870016 0x221c02e8063008a 0x14aa017c06300ca 0x3c2022c7d50062)) (q (w 0x233c6f540658bce 0x3e4046852b08fe 0x1c6c523850f17d2 0x1141ca80a509b6) (w 0xcc205dc0170866 0x9cc31a81151072 0x5c25d85c509b6 0x3e4203846081c7)))))))) (q (q (q (q (q (w 0x10cc38d8719148e 0x19d416d40e7802e 0x19cc6fe40f19482 0x3fe00b84330c02) (w 0x11fc00480070a55 0x29438d80e701f2 0x1e4442400781fe 0xccc1b781d5046a)) (q (w 0x1ba437389770e72 0x3d9c053407990b6 0x48c701801d00e6 0x35403e8cf5091e) (w 0x2fe403c815902b6 0x1c08a84090ff6 0x19441ca80331082 0x37d2003c0170866))) (q (q (w 0x5c21986010ce6 0x1ba402a810e803b 0x3e4271815d0012 0x262c38d88cd01aa) (w 0x1db202ac017022a 0x8d4420847f13ca 0xdbc276800904e6 0x25dc39c80f90662)) (q (w 0x56c37486e7011e 0x15642d888700aa 0x223408a80bb063d 0x3eec37d4073803a) (w 0x33d40468fb301aa 0x294219807f00ca 0x18b2032c01700fa 0x18d413984e31402)))) (q (q (q (w 0x40d437784bb01c6 0x7444684330a56 0x122407885ce80f3 0xcc406a827319ea) (w 0x1ce4363890702b2 0x19442084ed0e66 0x7402a807300f2 0x2943288007110e)) (q (w 0x5c42d800b0866 0x12d41868784800f 0x1f541af868702ee 0x113c29580a90e56) (w 0xcc420885b03ea 0x2d3c7a540558016 0x7540e9821d0436 0x2d0c11d82370af6))) (q (q (w 0xcc4208055111a 0x216c15e86610bda 0x1e6c33486c70aca 0xbc003887f0cba) (w 0x2c0318883008e 0x25456c800880ab 0x176416783791bee 0x2b7c416850302da)) (q (w 0x1a7c21c86e304e6 0x1cd430080450062 0x216c005805d002e 0x38541174045910e) (w 0x4c42f380090396 0x210416f8daf0af6 0x8d412384e31f76 0xc5c79f8aaf110a))))) (q (q (q (w 0x114446845f1686 0x1ce43648055110e 0x216c00386570aca 0x11c3308063005e) (w 0x1e00b800b057a 0x1f0c019809f1105 0x113a017c52d0cba 0x1eac017887f00da)) (q (w 0x11c003802d1cfe 0x18d44cf402f8016 0x2abc30f881505be 0x2234290827f07c6) (w 0x2ecc44288831092 0x35c055885b06fe 0x19743e186570e72 0x3a6c01c40458a5a))) (q (w 0x2d0c5e3807d02f2 0x223413f8c6303b2 0x11443f885b1092 0x197436386c3005e) (w 0x11c005802d0cd2 0x5c024802f800e 0x73 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(3,105565600014401),(5,16644571322),(11,223),(12,4206335084793312657414),(13,16644751542),(14,9335174024062784168050),(15,8191336271652905345139),(16,13577312603838975025229),(17,111230473644551594700505136),(18,12214525966),(19,122058341539954),(21,2957639),(22,1974503),(23,1085473075795746881),(24,1925295),(25,1974447),(26,1974318),(27,1058472913675935767),(28,1040437079522041921),(29,1581239),(30,1035949972367917177),(31,1974507),(32,1925351),(33,70730646814484620961644594),(35,119859653853249),(41,58830448975883),(43,792727002435403815),(44,12483526678),(45,12886392984),(47,37783175123059151278137399),(48,16106659887),(51,9335174024612539981938),(52,1035946124077359225),(53,139104395567159),(55,1925166),(56,1135026965348057115),(58,1540331134025130066),(59,9187519000632232583282),(61,52178486666293327997505573863945519126),(65,508963386433069073),(69,42041277674951130828348181414359982086),(72,50583642316829),(73,1657386792527913033),(75,14362787866),(76,138554573144173),(77,842273745229897842),(78,238),(80,9335174017465445458034),(81,138546586214492),(91,9187564043225643221106),(92,118205889339418),(94,126451555590243),(96,999901933895573618),(97,8338914727845095194738),(98,119859250954267),(99,1892527),(100,75264524642109965081100456),(101,1071953479478657070),(102,157242377297946),(103,35738087776285),(104,4612230989719581900815),(105,792356888744470838527100846145),(108,1121523862712033394),(111,986406523545255958),(117,14020660539473187987564),(118,542255520566591564445049692215),(119,1035946122064060530),(122,30575955881149996484386300105205071882),(123,75263676019784843665301530),(125,886396504000112936418603008072),(126,8634067138824708964486),(129,1892398),(132,16107700271),(134,1139547610493157490),(136,12952207376),(137,986372988440338455),(139,224852074258438),(143,1237018),(149,1117024664419754118),(158,95664692748314),(159,134152364900451),(162,792727004046802990),(163,120402429534230),(165,1121499123901980838),(166,16107307096),(168,120404644126742),(171,1612345298024603689),(182,1139547609688113266),(183,222104838832168),(184,175937967104047),(185,13356005718149585920045),(189,11437526291494759424041),(190,1139547611097399479),(191,13208413748962376736809),(196,30829305680793252013359110),(201,1085496717980836020),(203,8338914727844826472562),(209,16913219677),(214,891425031574052344718489616454),(221,1949911),(223,972895723186774042),(225,8634112156672665083962),(226,8634112154473641828406),(236,11437499287489785290790),(240,91277847448039477437923375),(241,7140264921436525467933434777321478),(242,1572912),(244,138554571759663),(256,15053083657681976754216),(258,1072090531616993042837090254854),(261,14905446625006609326090),(265,6287829244992428595538186706436102),(267,1121499123834781831),(272,123323421648819865623650326),(273,157788307914781),(276,517972787932028935),(277,1360118426701742121),(278,12214534231),(301,12885893175),(303,9298212957725321977899),(304,6107619353),(305,138554573144282),(309,75264524664630714949877934),(317,2515303550009019421672902249234470),(324,1711436585461702685),(330,102816619585650),(332,102816350888050),(334,950359589014364275),(352,8892172917275247042606),(358,9335174024612539990130),(359,9335174018562608398450),(373,767614100285683728870908674075),(374,136349642858551),(380,1139543211574140983),(386,824256599686324359),(387,6644457523),(392,131954348597329),(395,68727060791361),(400,15089945594790259646513),(401,623996741539576004203577925746),(406,4464630029828544454721),(407,1810512),(410,12953264156),(425,5906292758),(427,6107389981),(438,4612194984013112729647),(439,21475369008),(440,1121528813869211697),(441,1837530776347484185),(454,9187564043225575850098),(462,113652235457531251960594505),(464,1121520566727778418),(469,1135024764311765072),(471,75264155635162102235725938),(480,12416589889),(486,309521281802300122541683277873),(487,2454461274771610029127131088437254),(491,1630361895557636173),(497,4612203968122623287321),(503,1585335796432035869),(524,136355549724816),(527,424),(532,846853145309220564801958363154),(537,120410953375858),(541,16175194158),(543,1499200),(548,47834259308566),(549,963856092365529116),(552,7708211985079540732558256110395490),(553,138555109056627),(557,72544035498902454085812246),(559,4612226513062419324993),(569,981868283596857368),(574,75264155662188648540119154),(575,1017933926738837618),(579,1581110),(595,284758549830683712087677796358),(597,1441220608355999797),(601,136903761952921),(603,4612203994514123972650),(604,75264524642103368145567896),(607,777444178356398158001060528134),(612,100617461899411),(613,747788327763868571996120236046),(620,71939646596776408078753966),(627,307043890308155370335036063782),(630,175929444278319),(632,986391134678147211),(634,132506923524311),(635,193522435751965),(637,626472924366164547869290889416),(643,1288079524898250777),(651,76473229078275515064361132),(652,23623073880),(658,626472924366146531271154008233),(660,129208120270962),(662,15436898419),(663,15705333875),(672,14631256091),(673,1515585),(679,193521630543889),(680,114856808354507320143347802),(683,4126125166683064173642484422395012804478689324),(690,432),(693,180238),(737,33853944816841031007174696),(741,6287836686234260446678971253407754),(744,264938815628590130272194052114),(747,842271545871089778),(748,9335151511563212128460),(754,34457595885251622315941935),(764,1657386792527921200),(768,139104933027954),(770,999917328266371207),(779,14020088509201847705651),(780,8634076146022420242579),(781,1693419988130267224),(782,1139547611365736648),(784,1135043459901522009),(788,208915598770268),(789,208915598835820),(791,8855491060922825105507),(793,753752),(796,1035934027704221720),(805,30790016974870),(811,413),(814,420),(817,8634076146574324023435),(818,416),(820,428),(821,124259646742642),(822,213014),(824,986407080079966322),(831,1121523865061097589),(833,67103500542410331765948531),(835,76473745654661923538010226),(839,1017933926738862194),(840,4612194984015327404079),(843,69823546729544850863652978),(848,563016481593196636),(849,9335174021861613166706),(850,720976),(852,1121520564580032626),(853,6899902034917157068915),(854,16443482227),(857,517972787932479526),(858,213856219643910),(860,218254266155014),(862,222652312666118),(863,224851335921670),(865,3449143),(866,63779392733266),(867,3514655),(868,3547451),(869,1139547610090455154),(871,8191340741713736687638),(877,1139547611097555148),(883,3383583),(886,986407080079450226),(887,1099002568590942322),(888,3547423),(890,753744),(891,4612194984015260155921),(896,3186987),(904,3547439),(905,3186995),(909,986406526230118514),(911,58827831918639),(912,3547447),(914,1121496924475826326),(915,7505115550093174195750185911320626),(917,1121520564311597170),(918,623997044287575753677247668339),(919,117659959230487),(920,26391433527334),(922,9335174029561080242357),(923,463901001410535438),(927,623992510151619887963641053340),(932,3219787),(935,222656742391880),(936,224306345467980),(941,3318099),(943,8389353560),(952,9187464955233519591538),(954,3514711),(955,1585405623943790679),(956,63225878470682),(959,3514715),(964,1017933924591100018),(968,68727262290027),(971,463901001343385614),(973,3449191),(974,3481959),(981,3416427),(982,3481963),(984,14630215702),(986,29058670640),(991,579423041849184339849221587059),(993,3449203),(995,8191327264458147045523),(997,4362534960),(1002,1139547610090717298),(1003,8634076146022420430995),(1005,1139547610493419634),(1006,1135041810433212531),(1007,517946396431958042),(1011,58830449360938),(1012,157234122432534),(1014,6899902032168378056819),(1015,981904029939548275),(1016,16912711768),(1017,63779392602162),(1019,6457139642003507781767),(1026,9335174016363585175666),(1029,7583834129),(1032,4362461201),(1033,58827831894042),(1035,981890282352779328),(1036,8670956105778502656114),(1037,100616656707630),(1040,986407080079573106),(1047,8634062633022300176498),(1048,517973337956999210),(1055,108203325485551235583762470),(1057,175929981149239),(1061,4169342507561641214001),(1071,1810520),(1075,981884784526180375),(1084,7261682063566002567025611843829807),(1092,4243233054552609906714),(1095,1777756),(1097,886458769066929894236673728519),(1106,517972787999858726),(1110,16644571191),(1122,11437499269896189689875),(1124,1360149213027319825),(1125,8633913996093996580890),(1126,8191345281056015335538),(1129,9664061462),(1130,157236270161942),(1132,3547457),(1136,32439418675226),(1139,119311441690777),(1143,1035947773545725979),(1152,3173164278885084381190),(1168,29058351118),(1170,11142297321521979711530),(1176,12885827631),(1183,11437526296992653131814),(1197,1121523864993988761),(1199,16175161566),(1201,864759304283488283),(1204,3514721),(1213,707150362641645626),(1218,3481903),(1219,3210026233591258021926),(1220,16644571318),(1221,12483526683),(1227,139103053766856),(1228,1117010367546597430),(1230,3416445),(1231,1121530462063755417),(1242,15503966383),(1248,13208413754460270542886),(1251,1035930179346415643),(1263,8486484158686758821927),(1264,19646963250823611354791942),(1265,1288149352678916118),(1266,16040878255),(1267,1918659564040838266886),(1268,32340684347767820887670790),(1272,13651153631026661179442),(1274,76170517976490847184847002),(1278,13208332681418425950255),(1290,9335052420824927125704),(1292,8191345281055680061587),(1302,136352328237113),(1304,138546586230899),(1308,1085496717980688557),(1312,999917328870465671),(1315,999919527894032538),(1318,8191340776356541169818),(1323,1117012566838542363),(1324,8634112159971199967296),(1326,1117024661869609007),(1327,9187577558973267247304),(1331,17833685210871661313736710),(1341,1121530462131003561),(1348,136905573990569),(1360,68725584314442),(1361,8195009592078595304595239553302568),(1367,175930249584696),(1368,13356577748428912345130),(1370,8892402629997260972201),(1383,68727597850716),(1387,93700237342093039540494358),(1400,1121530462130856089),(1401,8486502191785355919560),(1403,157236001693722),(1404,13208413754460270772294),(1415,1080966175620202523),(1418,66524816007216),(1427,8670969634721743126733),(1433,8191340772507713495179),(1441,8389140528),(1443,16644243548),(1472,1666466560019808338),(1473,37783101318056363772248104),(1474,1666430276203339874),(1480,12766281925974237085811),(1491,17531121683048928624328710),(1507,562985691509047338),(1517,1666466566462398514),(1523,102815948431406),(1525,32038452888361113923944458),(1533,136903762043084),(1557,9335174030110903435433),(1563,157233853972505),(1564,1067475172176052429),(1573,819738705199775883),(1576,8080516178031825715357),(1585,157236001693710),(1591,28110587807869520008265734),(1617,8191327264457341853834),(1618,842273192118280246),(1622,224854087524358),(1625,1747432393037717551),(1628,1819489987075645487),(1629,102816485294234),(1635,981904030141407378),(1647,157236269916174),(1648,9335052420824927109274),(1658,8486502191235264069766),(1663,1697181528371671154694),(1672,31131758528153741401669642),(1677,11437499272096421175334),(1686,1414162722278776874),(1689,13651113095330943262770),(1693,9664061455),(1695,842267148361449518),(1699,824256600088977543),(1707,995415378779332754),(1715,106113408557071),(1726,8634076146023963771018),(1727,968374537145409671),(1730,138553096110173),(1739,67103352950441142543122578),(1744,788223404620783751),(1750,139104932790453),(1753,132503030800430),(1760,307042983687456023622700843014),(1766,13355929156955920621615),(1771,136353804386393),(1772,14362542169),(1776,8597218688323234226386),(1785,819740898048262171),(1795,13208386729564038815782),(1815,1121528813870055513),(1822,842273747646120104),(1831,8670969634171383144587),(1832,160950038792278780000107315206),(1841,8389263389),(1859,11437499272096421175318),(1862,1080983769819512859),(1869,126456051392551),(1870,11142342363015744405542),(1874,9150620988537844391975),(1881,1396163716999208998),(1886,1819518574713471015),(1889,1121523315305357481),(1891,222654258888719),(1900,157233317101585),(1907,224308761436232),(1915,16980074664),(1924,213858971246598),(1939,213858702778378),(1948,13872496542763753201720),(1950,981890832175677456),(1951,68727060570159),(1952,891425031574052344718489354278),(1956,2176950012070290743302),(1959,950361788171845811),(1963,1918673077040220094479),(1967,532536),(1977,7583834159),(1981,1010267275345448851108805279782),(1991,16643727447),(1995,824242854582960266),(1999,235851083079706),(2004,194069641224206),(2009,16107307089),(2013,16912711773),(2021,106114953125934),(2055,981902378725490711),(2076,1121530463137374361),(2077,532528),(2090,108203104088588605979025455),(2095,1121523864994062489),(2097,157244525559822),(2105,8855491099955487432747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570664 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2bcc52f84131701 0x150c2924045802e 0x145c5fd8dad02ee 0x5c067882d06be) (w 0x176461c86988093 0x187c31186350826 0x140c02488850a42 0x33c13f8883105a)) (q (w 0x1f0c017884910b6 0x14b400380470cba 0x12600b800b0072 0x1d4403d85c10bf1) (w 0x3a6c290853513ce 0x1afc0458883110e 0x4840d5800f05c2 0x2bdc0ec8f5f0096))) (q (q (w 0x216c42480e918c6 0x1b24024887f045a 0x15943db86c70d86 0xe432b86690cba) (w 0x1c023800b0cc2 0x1c4244039805e 0x12c442580d28093 0x2abc277881505c2)) (q (w 0xf8c02f83171686 0x1ce442d888d110e 0xe401780490cae 0x3c67f40498016) (w 0x7640f481211016 0x2bdc025885b110e 0x1b1c361884918c6 0x12443f86690cba)))) (q (q (q (w 0xbe01c802f000e 0x221201cc80b19fd 0xb4446888708be 0x198406180670a52) (w 0x2c0178007008e 0xc5c19082208093 0x22344438f5f1686 0x12443c38775059a)) (q (w 0x3a40a386570cd2 0x12443f802d1092 0x2c0178007008e 0x1260d58188808f) (w 0x15646a8f3d13c5 0x220440a83570669 0x121c42d87b101b6 0x17e00b8b2680bb))) (q (q (w 0x22240e68ec71545 0x19a436387df02b6 0x1974361817b0f86 0x5844c5406384fe) (w 0x2054063884100c6 0x222c29880e101b6 0x584176406390b6 0x18c336864b1316)) (q (w 0x4f2031c85b04fe 0x45442d8885136a 0xdc074887f0e36 0x5c02e806301aa) (w 0x124427e8696806f 0x10cc06f88cd148e 0x4544c5815110fe 0xdc44580170cda))))) (q (q (q (q (w 0x122201bc05d00c6 0xc6c258899f17b6 0x48402482ca80c7 0x2052024c27f1d0e) (w 0x3a406d887f00c6 0x5c42d827f01aa 0x3c6b3804880c7 0x19b4165804b1316)) (q (w 0x216c13f80630ad6 0x14c432e86c30f86 0x12c44104065806e 0x3a406d887f102a) (w 0x359c02c406781aa 0x26d442080670ad6 0x5c02e803700ca 0x205201bc03b1092))) (q (q (w 0x3a6c175405982c2 0x754243827f1112 0x1594388865d0d86 0x17601d8037110a) (w 0x1fd40b18df31195 0x22140ea88531192 0xec2b287111082 0x19e1b688b080cb)) (q (w 0x8f411c8a670595 0x49403381e10306 0x1b624c82fc80cf 0x5441158d2d0e52) (w 0x19c22d8ec70d9e 0x22140ea803b06d2 0x1b24388865d0d86 0x48408a80e90aca)))) (q (q (q (w 0x1b1c631808715ee 0x19e00b88410cd2 0x1ce11e823914cd 0x7840c182cb161e) (w 0x21c033835b1066 0x2bdc63187e9024a 0x21fc442806501d2 0x1b1c420805d0186)) (q (w 0x1c4432e86c30cd2 0xdc01d852b0aca 0x22fc05c88a080bb 0xbac043807280cf) (w 0x3a340f081830f2e 0x1b0c0ea88ef024a 0x204c2b287110cba 0x2104442803700ca))) (q (q (w 0x18e44e3405d80ba 0x111c2124065806e 0x148403cc6230c3e 0x36c656876f00ca) (w 0x19743e180e901ca 0x1ee13f81210252 0x3af42db81d11061 0x1af402485210c3e)) (q (w 0x15ac74382cb001e 0x1f0c361821900f6 0x9fc09081250cba 0x1dac4498000801f) (w 0x172c31a8447084a 0x14840b986230c3e 0x3c45588bf0e4e 0x1f0c3cd86c304fe)))))) (q (q (q (q (q (w 0xdc33287ab0cba 0x609081250252 0xeec26e84e30c51 0x1eac32b87d90b2a) (w 0x3e00b85b30cca 0xcac0e885cb0f21 0x49432e86c3001e 0x221444681150242)) (q (w 0x1b3c24c8065110e 0x4061887f01d2 0x174442852b0076 0x5c08a8037090e) (w 0x1f6477385508003 0x20402a400f8cae 0x3c65680e50ad6 0x3a3403885b30126))) (q (q (w 0x2214094800111de 0x19a436386570f6e 0x30a000c037090e 0x3e43f803b0ef2) (w 0x12644e80b91161 0x1b4c773854f0111 0x165202ac6b90d7e 0x24c02a804f009a)) (q (w 0x195c3db87870b66 0x1b1c0ad86650f56 0x58441e40658cd2 0x194453882506ae) (w 0x3940708219110a 0x124033866d01b6 0x457b887f001e 0x19a4363805d0a56)))) (q (q (q (w 0x271a000c037090e 0x3ea024c03706b6 0x7441ee85ef0b96 0x138c2cb85910dea) (w 0x138426d83990776 0x187c209844719c2 0x1b0c13f85210c46 0x1eac32e87c30f36)) (q (w 0x82032c0170cca 0x10a427c83d70a66 0x33fc3b787830a9e 0x195c3db8787195a) (w 0x19943d586690eea 0x4a409081250236 0x14fc18384488043 0x1b0c0c383870596))) (q (q (w 0x82033c65d0f36 0x318c36780670926 0x194061887f01d2 0x1a1433486c70076) (w 0x5c08a8121024a 0x841ad8b0e8043 0xdc10c852b0092 0x841ad80c48043)) (q (w 0x220402c81e28043 0x1b1c32b87870432 0x3c44386690efe 0x19b407080e501b6) (w 0x1b1c000802115ee 0xdc29584870cd2 0xc4000c05d110a 0x15ac00889c0801f))))) (q (q (q (q (w 0x19743cd80e5030e 0x19743e180628043 0x279c171888a8063 0x1cdc68d81cd035e) (w 0x1e429181830f2e 0x32b401887990ede 0x161c092812102aa 0x3a407284bd0f86)) (q (w 0x1b0c13f800115ae 0xdc00788410cba 0x3b6408840318076 0xec56b80db0062) (w 0x1b0c33486c71082 0x9fc01b800f0cba 0x1ffc0b288668063 0x3a344ef80830596))) (q (q (w 0x210401d812911de 0x9fc01b865d0d86 0xc600780310ef2 0x12619580731249) (w 0x21c56b8883110e 0x45409281130ad6 0x1594388865d0d86 0x17c473881480b3)) (q (w 0x10cc248863309c6 0x35406d887f1042 0x1b1c02c866d15ee 0x157c82f40598cd2) (w 0x149c171853b14ae 0x8f43cc82c51e92 0x1cdc656832b039a 0x39480788670f2e)))) (q (q (q (w 0x19743cd86c302aa 0xec01b89df11de 0x21c024405d8252 0x277c02e856b0596) (w 0x4a409288ef1d1a 0x1c4432e86c30076 0x2052024c0370aca 0x222a02ec88101ee)) (q (w 0x3a6c02e853b0ac2 0x19743cd8883110e 0x36c042887f0032 0x56c57b80e101ca) (w 0xc402c80490cda 0x210400085870076 0xdc00786690d8e 0x3e0198001890e))) (q (q (w 0x227200cc27f0e3d 0x4540aa81130f2e 0x544391806c8063 0x3c240d7887f028e) (w 0x78406182750592 0x220c2a08ad71d36 0x1974361803b06d2 0x15ac04385650e22)) (q (w 0x75400c81290062 0xdc2958813006e 0x221400784871082 0x216c00b800112be) (w 0x39407089008003 0x21c253400f81d2 0x1974361856b0596 0x60c04382128063))))))) (q (q (q (q (q (q (w 0x1af410540338096 0x1e5c39b805103fa 0xde07080e502aa 0x1c840ac803302b9) (w 0x9ec4fe40338de2 0x12e12186f68093 0x12444cc83f9016d 0x1f1a02cc6330dea)) (q (w 0x34ca031c017086a 0x196441888b1462 0x1f52024c0491b99 0x21fa033c6cb1e9e) (w 0x1534338406d8186 0x1ce00b848c80e3 0x137203cc017091d 0x5c270407b802e))) (q (q (w 0x20600b848880ff 0x291a041c0171481 0x5c3414089802e 0x23600b8a188117) (w 0x2932047c0171665 0x5c50a4095802e 0x29600b8ca2813f 0x33d2053c0171b2d)) (q (w 0x5c6f040a9802e 0x2de00b8d7c8157 0xf205cc0171c9d 0x5c00f403d802e) (w 0x2ee00b8662803f 0x1efa061c0170c09 0x5c30c40c5802e 0x33e00b87d6818f)))) (q (q (q (w 0x9a069c01713e9 0x5c1914027802e 0x37e00b845081af 0x302071c0170e7d) (w 0x5c46640c1802e 0x39e0cc8840802f 0x2102078c1eb1081 0x1aac42040f793ca)) (q (w 0x3ee6d0884081f3 0x210207fcd471081 0x86406441059afe 0x33e10c80ce8193) (w 0x9aa083c4f11081 0x86426c410b8432 0x4663fb8840821f 0x46e2b9861d0cf9))) (q (q (w 0x21b2005c0010015 0x221c7b981218002 0x2192094c06f0247 0x4b600088591ee6) (w 0x14f43f9855f0cfd 0x1cc04083810826 0x159439082cb01aa 0x3942097c65d0f36)) (q (w 0x4ba098c085010e 0x4a2099c87f0962 0x46c3404129807e 0xdec27d411b8966) (w 0x18e2588062826b 0x44368001005d 0x4f631788aa805f 0x19e36582ad00cd))))) (q (q (q (q (w 0x2720a0c02f057a 0x3de005814101ee 0x2164005866108bd 0x218c432886b0002) (w 0x4b407b802f0252 0x11e0008046825b 0x223407bc12301ed 0x61c1c2853c8247)) (q (w 0x12fc5c185f11152 0xf3422f84ef17d6 0x15943648317048e 0xb845a1865d0f36) (w 0x195c39c8aaf05ca 0x3a34076806c8283 0x238409281411166 0xbc15e8123155e))) (q (q (w 0x4840058661025a 0x4a432b87390a56 0x2232017c121008e 0xbc09080f71e7e) (w 0x9f415f85d0808f 0x2f1c7af827500db 0x11c45f88b320e6 0xbc09080f7025a)) (q (w 0x11e01a802f8252 0x1c7c6e68273027d 0x2492076c6990b62 0x3d7a07bc1cf046e) (w 0xbc2f681c30aae 0x1f0c3cd86610d0a 0x159438880f70cba 0x442c88610016)))) (q (q (q (w 0x14ac033812910c6 0x48e0058129057a 0x6dc08d8bfb0971 0x32408785d31856) (w 0x15b42f085550216 0x1a941b887ca8193 0x43424882df0217 0x15b4064852f0fb6)) (q (w 0x442c80470246 0x2c0178129057a 0x7540c18048821f 0x1e6c43a887314b2) (w 0x12632e86650f56 0x1a1408780471ebe 0x207208dc0010252 0x60c00c81d90266))) (q (q (w 0x6613f85650e42 0x9fc00c871f1151 0x12408d82df05ce 0x43c34281290002) (w 0x14ac03380470016 0x660058129057a 0x1eac43a885f01d9 0x124416f810b0cca)) (q (w 0x14bc30087db021a 0x11c00c856d0192 0x4a415e8001021e 0x4c2005c00b005e) (w 0x24943cb80f70476 0x1c4445c825f1162 0x216c094800b0aca 0x1c7a005c121008e)))))) (q (q (q (q (q (w 0x11c44281d500da 0x1ce40058aaf05c2 0x48442d81290cae 0x6616f8e2e8017) (w 0x2e005802d005d 0x5b2017c37d0269 0x2122023ccc71aae 0x1c090400b8016)) (q (w 0x1f52000c0010016 0xca40004007808e 0x11e1a380008017 0x2622024c3510001) (w 0x14845584067808e 0x1b6441841f0f5a 0x3b60e580c9910a 0x2e9a085c3450001))) (q (q (w 0x56c2b580ad00a6 0x8d40fe814500fa 0x2be40118179002a 0x1edc2908561107e) (w 0x1e742b286f10cae 0x1b4441800b083e 0x3b4442888b110e 0x220a00ac06f00ce)) (q (w 0x72c011c88d096e 0x1bc4428047110e 0x3e414e80b680cf 0x1b60008cbb067e) (w 0x3442480e100a9 0xffc731883280ab 0x1342d980550126 0x195c3db87870046)))) (q (q (q (w 0x56c336888d110e 0x42c023806d022a 0x1594378888500ce 0xd04000405580de) (w 0x24e1a5800080cf 0x2076c1e70001 0x4ec00040f98bae 0x43e09c8000821b)) (q (w 0x208dc1370001 0xce40004121867a 0x49619f80008247 0xa0a094c00b03b9) (w 0xa54000412d8016 0x4ce5f380008263 0x2078c0f10001 0xa6400041358686))) (q (q (w 0x4e619b8000826f 0x209dc34f0001 0x2c4bd413f8676 0x50e65280008283) (w 0x2046c08d0001 0x23c00041498d46 0x53e3548000811f 0x20aec00b174d)) (q (w 0x2e400041679c7a 0x5ae1a480008173 0x2063c0c70001 0x33c000416d98a2) (w 0x9e0138000819f 0x2083c1070001 0x1fb4000414b8296 0x5d651c800082e7))))) (q (q (q (q (w 0x204dc09b0001 0xb04000417b9032 0x61e65d80008303 0x20c4cd3f0001) (w 0x2c102418b842e 0x63e00585e4831b 0x2060c0c10001 0x2c01b40019dee)) (q (w 0x2e0058032806f 0x29ea019c06f1109 0x13fc4cb869517f6 0x1f2a03dc13f00f6) (w 0x21242f9816f05c2 0x124c37a874f10da 0x22c11684e3092a 0x5dc0d4807b10fe))) (q (q (w 0x16d42db83bb0126 0x72c29088310fce 0xcc09980551106 0x221c00a806f005e) (w 0xbc0118886805f 0x21b2011c1cb0066 0x14843f3804f0072 0x1594378815b001a)) (q (w 0x1b408a866d01c2 0x792017c8491106 0x714311403383fa 0xe607080af0162) (w 0xbc026803302b9 0x1bc40ad800d110a 0x45433680390aca 0x3632e87c300da)))) (q (q (q (w 0x207c25880c30089 0x2457b80db10fe 0x19b40068853027a 0x19743e185650de2) (w 0x1b4087810d022a 0x1bc00a80550046 0x215c1f78826801b 0x484417401590aa)) (q (w 0x544445402388fe 0xbe43f884901d2 0x3429580f10046 0x4e4365403380de) (w 0x37c29b8882808b 0x2234008818d110a 0x2dc2098449110e 0x3a457b8c63022a))) (q (q (w 0x159437886570fb2 0x21fc424841f0f5a 0x14ac02280f10046 0x46006806f0066) (w 0x10cc0cb80d70011 0x3ce40238a2c8047 0x195c3e788831116 0x221c377801d0c6a)) (q (w 0x4ec402401d8a56 0x1dd420980750922 0xbc334814f0faa 0x1bc295801d10fe) (w 0x1f402b401d801a 0x197c33580ba805f 0x1a3c37784330046 0x2240a980e28067)))))))) (q (q (q (q (q (q (q (w 0x1fc2022c433002e 0x3e437680558922 0xe84022811b021a 0x1bc295847f0066) (w 0xb2a02bc01d001a 0x1bc40748c63005e 0x3f2c424802f8e42 0xdbc436406d84e6)) (q (w 0x117c4234075846a 0xbc429885710a2 0x494139806d00ea 0x45404b402f8cc2) (w 0x195c39c887f005e 0x15c00d814f0aca 0x1bc2958011003a 0x2f4311400d801a))) (q (q (w 0x2dc082841304e6 0x4ac00280f1018a 0xb72008c65d0f86 0x4408a8121023e) (w 0x9c09580e7110a 0x532008c00d00de 0x41418280fb1bae 0xa24310401b8256)) (q (w 0x441687f1110a 0x494082811b0036 0x4ac32b87d9110e 0xb7c7af8a588037) (w 0x1a420982db0c46 0xec44580c5016e 0x9cc091865d0f86 0xc00280e70036)))) (q (q (q (w 0x3400880270256 0x206c0a5401180de 0x13240b4401b861a 0x62c0c4817702d6) (w 0x4400d803b0266 0x3ecc1d5401d801a 0x41407f80010232 0x6c004818b01ce)) (q (w 0x5b40928107021e 0x34008801d0036 0xb7c396814a8003 0xec09d886d1ebe) (w 0x44000801b02ce 0x26c0a24001801a 0xd9c004820f01ce 0x5243c4872b020e))) (q (q (w 0x740b680010262 0x1bc29580110036 0x601a800d0076 0xa405287ef0105) (w 0x36002801f0196 0x19b402780e119fd 0x258c2a78cdf098a 0x21cc40b882b0042)) (q (w 0x1594378884710e2 0x19a43bf86570f0e 0x209c0a180908023 0x1240088843109a) (w 0x11c2b288d90d0a 0x464458001110e 0x36145a383110de9 0x96c00880010216))))) (q (q (q (q (w 0x20b2008c88b1092 0x220408e801d8092 0x6fc275801c803f 0x212200ec8150962) (w 0x564440801d01b6 0x762b286f1003e 0x7443f801f0199 0x400885650de2)) (q (w 0x7609186ca8023 0x3c9c00787a30359 0x440378262803f 0x1e2008c0350002) (w 0x8603480730fde 0x21b443f8f8f0659 0x148457c83810042 0x221c20f879d0076))) (q (q (w 0x222c441812b000a 0xcb2010c8851102 0x2204436887f092e 0x346d981668053) (w 0x604001843b020a 0x222c01d803d0052 0x1bc00880010042 0x5da001c011004e)) (q (w 0x98c39a801b0276 0x44001806f0002 0x124431a8af08003 0x10743af88150d8a) (w 0x21fc446852104c2 0x2001c883110a 0x9443f4001806a 0x60818000801b)))) (q (q (q (w 0x21fc3348f9f00b1 0x124408e81be8023 0x261469d84ca8037 0x3eec5a34021883e) (w 0x58c010402582ca 0x9401040298396 0x402380290396 0x112c24c8472804b)) (q (w 0x59439783530cda 0xd4a014c87f02c6 0x6ec43f872f1bb2 0x15452f402f82ca) (w 0x1fc06987dd06f2 0x1a043ee80aa806b 0xa46c2888f1512 0x58c01785a3006a))) (q (q (w 0x3b40bb83190042 0x9402381cb0002 0x860e580470192 0x23444584e30145) (w 0x2a4334877f1722 0x494002829d017e 0x84023810b02e6 0x2a242be8094804b)) (q (w 0xa604686ad0cf6 0xa4334877f1721 0xa7405f83190152 0x5cc0928177000a) (w 0x9402381350216 0x297400040058042 0x9674d8e9c8043 0xa62b5803702b5)))))) (q (q (q (q (q (w 0x47b9800510d9 0x26140124005910e 0xb841624025883e 0xfc002402f84ee) (w 0x9dc31d8042806b 0xc401c80e513d2 0x60c2b486b309ce 0x21ec423887510f2)) (q (w 0x1f0c20f879d10e6 0x210c752403d8cba 0x10e00086570e72 0x32e449f82811d8d) (w 0x139c3594049916e 0x1e5c492804900ab 0x1b0c017841f130a 0x8ec4f440498cba))) (q (q (w 0x1cdc014803901ca 0x1f0c33486c70ad6 0x15e32e86c3005e 0x12402b821d2075) (w 0x27a476382268093 0xb241408cb901ca 0xba449f8b150352 0x12445788a902ee)) (q (w 0x1a140358043005e 0x1974361841f130a 0xd401e88490002 0x400280470d0a) (w 0xf60c986da805f 0x75c7a08f270f45 0x5dc27381a90062 0x29640c1806b13fa)))) (q (q (q (w 0x17b4439884710ea 0xc620f879d0d0a 0x10e0c180551109 0x1f2c29080f70aad) (w 0x10c02b821d110a 0x261433085ed0306 0x19743e1841f0f3a 0x3702021c6851106)) (q (w 0x20c43f3818507b2 0x12620f8985044e 0xf401880431091 0x4023802f0cc2) (w 0xa2017c0050a5a 0xb12014c6690d8e 0x5ba018c27705c6 0x73c29086bd02fe))) (q (q (w 0xa401c80e503ae 0x107c3ce856b0f2e 0x1b0c0c180310f86 0x80c7ab403d8cba) (w 0x5fc4f488310e62 0x221403285210502 0x1e74018803d010e 0x19743e186c3083e)) (q (w 0x3dea018c0010306 0x3940d881d70d7e 0x15ac39b87970072 0x60c29d865d0f86) (w 0x222a01cc41f0f3a 0x279a018c8830062 0x1f9c11485bb009e 0x31ba01ec7971062))))) (q (q (q (q (w 0x10e567862b07c2 0x10c0c280130d65 0x1b1c2b5815b00a6 0x1e741ce87d90cd2) (w 0x10e32b87cf083e 0xbc01a80311091 0x3d042d88616806b 0x5dc1158579156a)) (q (w 0x3b1c09287a70396 0x3acc16580b304e6 0x6ec43f80e915ee 0x1b1c0c186610bda) (w 0x261432b87d90cd2 0x1974361841f0f3a 0x21fc5fd812e809f 0xb1416582df01d2))) (q (q (w 0x432e86c30306 0xe240d98eb280af 0x27f429d8f41073e 0x32cc81d40598306) (w 0x177c02786b510da 0xa44468085010e 0x15c13b82810b0e 0x5d401788830002)) (q (w 0x14b400280350326 0xa42908038809f 0x55c4f4803c8053 0xb2416580b30546) (w 0x1acc1cf801f0cda 0x2214446852120aa 0x60c0148087010a 0x107c3ce86610bda)))) (q (q (q (w 0x220c000865d0d86 0x1401a802f009e 0x6c435f8200800b 0x22941128013073e) (w 0x14424401f8d66 0x21b2017c067000b 0x61c0e58887004a 0x960178001000a)) (q (w 0x1cc2007c39f001d 0xfc012402f8306 0xe607088c4806b 0x1484033836f10e9) (w 0x1afc3ab87a900b2 0x60c2f68039010e 0xbc39b804d0cc2 0x1e7432b8739000a))) (q (q (w 0x220c32e86c3083e 0x9401a80310002 0x2144f0886c805f 0xa8401c8029010e) (w 0x60c32e86c30bda 0xc4330802f00ce 0x220c01a8025000a 0x212400280930002)) (q (w 0x19b406d8110800b 0x45433486c71db2 0x964248001000a 0x1ce4012817110d9) (w 0x96000803f0cae 0x221482a800f0d65 0x56c04288830306 0x159437881150cda))))))) (q (q (q (q (q (q (w 0x14000865d0f36 0x2002c849004a 0xb4023800f8212 0x1040024025800a) (w 0x19c09a81768053 0x3dcc258886d1d86 0x36c43f8887102a 0x19a4363856b18c6)) (q (w 0x398a017c0050002 0x1fc461b811706e6 0x5940b18815105a 0x221c4468f7310da) (w 0x940178d3b010e 0xbe00086690d8e 0x1f64446809901d5 0xa4012802f0cae))) (q (q (w 0x164248005005a 0x14000803b1261 0x10fc0024025910e 0xbe02186c48053) (w 0x1842018c02d0049 0x15e4134867b0d26 0x4ec0498177061a 0x204435287fb07f2)) (q (w 0x1421f817d0922 0xe2201ac001004a 0x381c7a0839f0056 0x1484043821f0d66) (w 0xb7431f8b848057 0x14c00f81791a22 0x15ac0ad80d5015a 0x148411b823b0056)))) (q (q (q (w 0x159438886690d8e 0x7e32e87c30f36 0x14c40a830f01e9 0x19842b5815b01ba) (w 0x1e92015c6690d8e 0x3d042dc83bf0e92 0x87410f88310fce 0x118c001802b010a)) (q (w 0x1e6c81d823b003e 0x2214446865d0a42 0x19842f6843f1106 0x40188035007e) (w 0x89a001c025000a 0xfc012401f8252 0x2d405989f08057 0x1f0c336856b01a2))) (q (q (w 0x2c43f940358cba 0xf3c30f4039815e 0x49435982730026 0x8ec02481cb0436) (w 0x4540568053046e 0x15942b5815b0f6a 0x19743e186690d8e 0x87c02a40138a42)) (q (w 0x2214009903b043a 0x17b401588831116 0xc0188001004a 0x170c35040138052) (w 0x27c42128375088a 0x32cc3ad8713025a 0x1ed411b823b1972 0x7a015c8d90956))))) (q (q (q (q (w 0x8dc6598d110e02 0x186a00fc7110f6a 0x27c430f84670a6a 0x1c4c0158227025a) (w 0x7c659812700a2 0x19a4363815b0f6a 0x1f0c32b87cf0e22 0x159446c84ab0cba)) (q (w 0xba00fc0350072 0x7e31b801f0a42 0x7c01a803901a1 0x1a14441888b08a6) (w 0xc01880290026 0x17b400282bd0002 0x160138003804a 0x312a005c00b0ac9))) (q (q (w 0x4e38d882f018e 0x16a00fc00b1105 0x13a43144025800a 0x16cc43886570fb2) (w 0x92014c87d10ea 0xc00f402b808e 0xbe020801f8002 0xec424881501b6)) (q (w 0x36c00f4031804a 0x20b42488222806b 0x45408d80a702b2 0x400980cf0866) (w 0xc4012803b0006 0x18a2009c02b111a 0x20b428386e9133a 0x68c02587fb02c6)))) (q (q (q (w 0xe644680011102 0x4c43f8dd9028d 0x221406d80250072 0x26444380310056) (w 0x2742f080310056 0x9401d8849102a 0x4c01a88148027 0x4e012803b1092)) (q (w 0x2e001800b0001 0x1dc2198089075d 0x2e400440258006 0x4c3b8843300c6) (w 0x3a6c4c3402b8006 0x21fc074802e8063 0x3e5a015c8490056 0x4c4392817b0182))) (q (q (w 0xae01580030026 0x10cc05c86ed0011 0x25a428c402f8006 0x1e41c089fd0f3e) (w 0x8c004851f01e6 0xf0c02f809f09c6 0xbc24888e7095e 0x10cc07780b91106)) (q (w 0x401580130006 0x28b401840358082 0x21fc000886d0482 0xac0208035110e) (w 0x3a400f40319092 0xc427a803590fe 0xc01388490082 0x7c01b805c804f)))))) (q (q (q (q (q (w 0xc08080011106 0x2122018c8490026 0x9c2c38031006a 0xfc00280210082) (w 0x40e427f82ce8043 0x24c16686010966 0x22013c0130006 0x1dc40318025021a)) (q (w 0x5a012c0030026 0x5e08d800308fa 0x1f5440284b50d0d 0xc0a7801305f2) (w 0x3eec348888c8063 0x9c0008887110a 0x63c00c8146804f 0x21fc07480030002))) (q (q (w 0x40ea00cc027004a 0x15ac043818d043e 0x44c00080030aca 0x5c43f80030236) (w 0x44c00f40178032 0x662958003003a 0x3f404783e70a1d 0x10cc031847f01f2)) (q (w 0xc1d080130ee2 0x1ce427688aa803b 0x3a4005c6570016 0x4295801d10fe) (w 0x2a00cc0170032 0x400c811b0226 0x112005c0170006 0x4c3b8801d0282)))) (q (q (q (w 0xc29583a1097a 0x14ac0058031006a 0x2e010886d002e 0x212200bc15f0025) (w 0x184000400b8016 0x1ac81c81768033 0xc2b680d90c02 0xf044ad40258026)) (q (w 0x15b40018013071a 0x220408e8010804f 0x9c6c28003105a 0x2c007802510da) (w 0x4400b88d28023 0x21b4013887f01d2 0x1a007c001001e 0xc36581370142))) (q (q (w 0xa443b40078026 0x3c29580070032 0x331a003c0210016 0x1f5440281370962) (w 0x53c009806b0d96 0x163c11340118006 0x3a6c29f8aa102aa 0x220c440888500ba)) (q (w 0x2041c08413111a 0x40400f80d500e6 0x1e6c00984b10006 0x420f89850cba) (w 0x84003852b0022 0x3c01a800b001e 0x1442488ad1092 0x1e2003c047000b))))) (q (q (q (q (w 0x4a005c0f30722 0x72007c00502ca 0x58404e84b100e2 0x1c00280130006) (w 0x34ec020803b001a 0x46002800f0002 0x2c004832f0175 0x10406780130866)) (q (w 0xb40078fb30002 0x3c00884190006 0x13dc416400b805a 0x34ec63186e70f0e) (w 0x24843d089fc8023 0x22403c81150702 0x24473851f01e6 0x2e4441802f0046))) (q (q (w 0xc424843301de 0x3c69d80070026 0xec005802b0002 0x42c0084009800a) (w 0x14000800f1f66 0x21fc003888d1092 0x26002803b0012 0x1dda008c10b0009)) (q (w 0x3c69d80071f52 0xac27a887f0002 0xec42480090022 0x740064009800a) (w 0x1c01d801302c2 0x14ac000800f1a76 0x3600280090016 0x443638c630029)))) (q (q (w 0x34ec32b86690f0e 0xcc43f8001001e 0xc005852b001a 0x1401d80070012) (w 0x1fc400d88808007 0xc0b0882d1b0a 0x418c0028013000e 0x1401d86690d8e)) (q (w 0x800f1a76 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h80 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2570664 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3912,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1088 18),(R u48 Z2029 48),Z2891⟩,⟨⟨(R u15 Z305 15),(R (R Z4104 u39 39) u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1251,Z2209,(R (R Z3122 u123 123) u128 128)⟩,⟨Z565,Z1423,Z2364,Z3517⟩,⟨Z934,Z1746,(R Z2696 u114 114),Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3937,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1151 u31 31) u55 55),Z2080,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z391,Z4129,Z391,Z391⟩,Z1288,(R u48 Z2240 48),(R u63 Z3265 63)⟩,⟨(R u15 Z630 15),Z1442,Z2499,Z3579⟩,⟨(R Z964 u81 81),(R u34 Z1810 34),Z2739,Z3792⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4022 u39 39) u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1191,(R Z2115 u97 97),Z2977⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,(R (R Z2297 u47 47) u61 61),Z3328⟩,⟨(R Z667 u79 79),(R u94 Z1527 94),Z2621,Z3618⟩,⟨(R u82 Z1009 82),(R (R Z1875 u33 33) u39 39),Z2769,Z3835⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4059,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1223,Z2166,Z3071⟩,⟨(R u15 Z524 15),Z1395,(R Z2328 u125 125),Z3452⟩,⟨(R u80 Z815 80),(R u94 Z1547 94),Z2652,Z3670⟩,⟨Z1052,(R u34 Z1922 34),(R u127 Z2837 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3916,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u94 (R u82 Z1107 82) 94),Z2056,(R Z2907 u128 128)⟩,⟨⟨(R Z323 u39 39),(R (R Z4111 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1262,(R Z2219 u123 123),(R Z3198 u61 61)⟩,⟨Z600,Z1427,(R Z2377 u112 112),Z3536⟩,⟨(R Z940 u17 17),(R (R Z1768 u33 33) u39 39),Z2706,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,(R Z2089 u33 33),Z2948⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,(R u18 Z1303 18),Z2252,(R u63 Z3269 63)⟩,⟨(R u15 Z634 15),Z1447,Z2525,Z3586⟩,⟨Z970,(R u98 Z1827 98),(R Z2748 u125 125),Z3800⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4038 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1199,(R u34 Z2128 34),(R Z2991 u50 50)⟩,⟨Z455,(R (R Z1366 u31 31) u59 59),Z2303,Z3339⟩,⟨(R (R Z695 u16 16) u30 30),(R u94 Z1532 94),Z2627,Z3633⟩,⟨Z1021,Z1898,Z2782,Z3848⟩⟩,⟨⟨⟨Z244,Z4063,Z244,Z244⟩,Z1227,Z2179,(R Z3092 u59 59)⟩,⟨(R u15 Z531 15),Z1401,(R u48 Z2332 48),Z3462⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1606,Z2656,Z3701⟩,⟨Z1059,(R u98 Z1937 98),(R u127 Z2850 127),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3924,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),(R (R Z2062 u103 103) u112 112),(R Z2911 u128 128)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4118,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1271,Z2223,Z3220⟩,⟨(R u80 Z610 80),Z1432,(R u127 Z2420 127),Z3543⟩,⟨Z950,Z1792,(R (R Z2721 u55 55) u61 61),Z3763⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,(R Z1180 u95 95),Z2097,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4157,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),Z2259,(R u63 Z3273 63)⟩,⟨Z651,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2594,Z3594⟩,⟨(R u18 Z983 18),(R u98 Z1837 98),Z2753,Z3813⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4045,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1211,(R u98 Z2145 98),Z2997⟩,⟨Z498,Z1375,Z2313,Z3382⟩,⟨(R u94 (R u80 Z711 80) 94),(R u94 Z1536 94),Z2639,Z3641⟩,⟨Z1032,(R (R Z1904 u97 97) u103 103),Z2789,Z3860⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,Z1234,(R (R Z2195 u47 47) u59 59),Z3111⟩,⟨Z546,Z1407,(R u48 Z2342 48),Z3467⟩,⟨(R u82 Z906 82),(R (R Z1631 u16 16) u31 31),Z2680,Z3716⟩,⟨Z1069,(R u98 Z1944 98),Z2872,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3930,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2070,Z2922⟩,⟨⟨Z363,Z4122,Z363,Z363⟩,Z1280,(R u48 Z2230 48),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z620 15),Z1438,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3561⟩,⟨Z960,Z1799,Z2729,Z3774⟩⟩,⟨⟨⟨Z184,Z3958,Z184,Z184⟩,Z1186,Z2109,Z2968⟩,⟨⟨(R u65 Z440 65),Z4161,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 (R u82 Z1332 82) 94),(R Z2271 u112 112),Z3321⟩,⟨Z663,(R u94 Z1479 94),(R (R Z2615 u55 55) u59 59),Z3614⟩,⟨(R u82 Z999 82),Z1850,Z2761,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4050,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1215,(R u98 Z2157 98),Z3007⟩,⟨(R u15 Z517 15),(R (R Z1390 u95 95) u123 123),(R Z2323 u125 125),Z3422⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u94 Z1541 94),(R Z2644 u123 123),Z3654⟩,⟨(R Z1044 u17 17),(R u34 Z1911 34),(R Z2802 u114 114),Z3873⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4076,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1242,Z2201,(R (R Z3118 u123 123) u128 128)⟩,⟨Z558,Z1415,Z2354,Z3493⟩,⟨Z917,(R u98 Z1735 98),Z2691,Z3726⟩,⟨(R Z1074 u81 81),Z2011,(R Z2881 u55 55),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3913,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),(R u48 Z2031 48),Z2901⟩,⟨⟨(R u15 Z308 15),(R (R Z4108 u39 39) u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1256 u17 17),Z2211,(R Z3123 u128 128)⟩,⟨(R u80 Z596 80),Z1424,Z2365,Z3521⟩,⟨Z935,Z1754,(R Z2697 u114 114),Z3749⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3938,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1153 u31 31) u55 55),Z2083,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z395,Z4130,Z395,Z395⟩,(R u18 Z1290 18),(R u48 Z2241 48),(R u63 Z3266 63)⟩,⟨(R u15 Z631 15),Z1443,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3581⟩,⟨(R Z965 u81 81),(R u34 Z1811 34),Z2742,Z3793⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4030,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1192,(R u34 Z2119 34),Z2978⟩,⟨⟨(R u65 Z449 65),Z4166,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1349,(R (R Z2299 u47 47) u61 61),Z3333⟩,⟨(R Z668 u79 79),(R u94 Z1528 94),Z2623,Z3619⟩,⟨(R u82 Z1010 82),Z1886,(R Z2776 u50 50),Z3837⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4060,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,Z2170,Z3085⟩,⟨(R u15 Z525 15),Z1398,Z2329,Z3456⟩,⟨(R u80 Z817 80),(R u94 Z1548 94),Z2653,Z3690⟩,⟨Z1053,(R u34 Z1924 34),(R u127 Z2841 127),Z3881⟩⟩⟩,⟨⟨⟨⟨Z88,Z3917,Z88,Z88⟩,(R u82 Z1108 82),(R (R Z2058 u103 103) u112 112),Z2908⟩,⟨⟨Z329,(R (R Z4112 u39 39) u103 103),Z329,Z329⟩,Z1264,(R Z2220 u123 123),(R (R Z3199 u30 30) u61 61)⟩,⟨(R u80 Z603 80),Z1428,(R Z2378 u112 112),Z3538⟩,⟨(R Z941 u17 17),(R (R Z1769 u33 33) u39 39),Z2707,Z3760⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,(R Z1176 u95 95),Z2091,Z2958⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1316 82),Z2253,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z637,Z1464,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3589⟩,⟨(R u18 Z972 18),(R u98 Z1828 98),(R Z2750 u125 125),Z3803⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4039,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1200,(R u34 Z2132 34),Z2992⟩,⟨(R Z483 u2 2),(R (R Z1367 u31 31) u59 59),Z2307,Z3341⟩,⟨(R u94 (R u80 Z700 80) 94),(R u94 Z1533 94),Z2630,Z3635⟩,⟨Z1023,(R (R Z1899 u97 97) u103 103),Z2783,Z3849⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4064,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1228,Z2185,(R Z3093 u59 59)⟩,⟨Z536,Z1403,(R u48 Z2333 48),Z3463⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R (R Z1628 u30 30) u31 31),(R Z2673 u50 50),Z3703⟩,⟨Z1063,(R u98 Z1938 98),(R Z2855 u103 103),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3925,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2064,Z2912⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4119,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1273,(R u48 Z2224 48),(R u94 Z3221 94)⟩,⟨Z615,Z1433,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3553⟩,⟨Z951,(R (R Z1794 u97 97) u103 103),(R (R Z2722 u55 55) u61 61),Z3764⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,(R Z1181 u95 95),Z2102,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4158,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u94 (R u82 Z1325 82) 94),Z2265,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z652,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2597,Z3595⟩,⟨(R u18 Z985 18),(R u98 Z1839 98),Z2755,Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4046,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,(R u98 Z2148 98),Z2998⟩,⟨(R Z510 u66 66),Z1381,Z2315,Z3385⟩,⟨(R u94 (R u80 Z713 80) 94),(R u94 Z1538 94),(R Z2641 u123 123),Z3642⟩,⟨Z1037,Z1905,Z2793,Z3861⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,Z1235,(R (R Z2196 u47 47) u59 59),Z3112⟩,⟨Z547,Z1411,(R u48 Z2343 48),Z3488⟩,⟨(R u82 Z907 82),(R u94 (R u80 Z1646 80) 94),Z2681,Z3719⟩,⟨(R Z1070 u81 81),(R u98 Z1948 98),Z2875,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3934,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,Z2074,Z2932⟩,⟨⟨(R Z378 u16 16),Z4123,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1282 u81 81),Z2233,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z621 15),Z1439,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3572⟩,⟨Z961,(R u34 Z1800 34),Z2732,Z3787⟩⟩,⟨⟨⟨Z186,Z3959,Z186,Z186⟩,Z1187,(R Z2111 u97 97),Z2969⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1334 82),(R Z2275 u112 112),Z3323⟩,⟨Z664,(R u94 Z1481 94),(R (R Z2616 u55 55) u59 59),Z3615⟩,⟨(R u82 Z1000 82),Z1852,Z2762,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4053 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1217,(R u98 Z2160 98),(R Z3015 u114 114)⟩,⟨(R u15 Z518 15),(R (R Z1392 u95 95) u123 123),(R Z2325 u125 125),Z3445⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u94 Z1542 94),(R Z2645 u123 123),Z3663⟩,⟨(R Z1046 u17 17),(R u34 Z1916 34),(R Z2804 u114 114),Z3874⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4077,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1245,Z2203,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z559 u79 79),Z1418,Z2361,Z3495⟩,⟨Z922,(R u98 Z1736 98),Z2692,Z3733⟩,⟨Z1076,(R u48 Z2025 48),(R Z2883 u55 55),(R (R Z3906 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1095 18),(R Z2034 u39 39),Z2904⟩,⟨⟨(R u15 Z314 15),(R (R Z4109 u39 39) u103 103),(R u15 Z314 15),(R u15 Z314 15)⟩,(R Z1259 u17 17),Z2214,Z3177⟩,⟨(R u80 Z597 80),Z1425,Z2374,Z3524⟩,⟨Z936,Z1756,(R Z2699 u114 114),Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3939,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2086 u33 33),Z2946⟩,⟨⟨(R u80 Z396 80),Z4131,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u18 Z1297 18),(R u48 Z2242 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u15 Z632 15),Z1445,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3582⟩,⟨(R Z966 u81 81),Z1824,Z2745,Z3794⟩⟩,⟨⟨⟨Z194,Z4034,Z194,Z194⟩,Z1196,(R u34 Z2122 34),(R Z2989 u50 50)⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3335⟩,⟨Z671,(R u94 Z1529 94),Z2624,Z3620⟩,⟨(R u82 Z1011 82),Z1887,(R Z2779 u50 50),Z3842⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4061,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1225,Z2172,Z3087⟩,⟨(R u15 Z529 15),Z1399,(R u48 Z2330 48),Z3458⟩,⟨(R u80 Z820 80),(R u94 Z1551 94),Z2654,Z3692⟩,⟨Z1057,(R u98 Z1932 98),(R u127 Z2843 127),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3918,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),(R (R Z2059 u103 103) u112 112),(R Z2909 u128 128)⟩,⟨⟨Z332,(R (R Z4113 u39 39) u103 103),Z332,Z332⟩,Z1265,(R Z2221 u123 123),(R (R Z3200 u30 30) u61 61)⟩,⟨(R u80 Z604 80),Z1429,(R Z2379 u112 112),Z3540⟩,⟨Z948,Z1780,Z2710,Z3761⟩⟩,⟨⟨⟨Z141,(R (R Z3949 u39 39) u103 103),Z141,Z141⟩,(R Z1177 u95 95),Z2093,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4155,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u94 (R u82 Z1319 82) 94),Z2257,(R u63 Z3271 63)⟩,⟨Z643,(R (R Z1468 u30 30) u31 31),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3591⟩,⟨(R u18 Z974 18),(R u98 Z1829 98),(R Z2751 u125 125),Z3806⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1202,(R u34 Z2134 34),Z2994⟩,⟨Z492,Z1369,Z2309,Z3351⟩,⟨(R u80 Z701 80),(R u94 Z1534 94),Z2632,Z3637⟩,⟨Z1025,(R (R Z1900 u97 97) u103 103),Z2787,Z3854⟩⟩,⟨⟨⟨Z275,(R (R Z4067 u39 39) u103 103),Z275,Z275⟩,Z1229,(R (R Z2191 u47 47) u59 59),(R Z3094 u59 59)⟩,⟨Z541,Z1404,Z2339,Z3464⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2678,Z3704⟩,⟨Z1064,(R u98 Z1942 98),Z2859,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3928 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2065,Z2920⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4120,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1274,(R u48 Z2228 48),(R u94 Z3222 94)⟩,⟨Z618,Z1436,(R u48 Z2446 48),Z3559⟩,⟨Z952,(R (R Z1795 u97 97) u103 103),(R (R Z2724 u55 55) u61 61),Z3765⟩⟩,⟨⟨⟨Z175,Z3956,Z175,Z175⟩,Z1182,Z2103,Z2965⟩,⟨⟨(R u1 Z424 1),Z4159,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),Z2269,Z3317⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),Z2598,Z3596⟩,⟨(R u82 Z997 82),(R u98 Z1840 98),Z2756,Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1213,(R u98 Z2151 98),Z3003⟩,⟨Z512,(R Z1388 u95 95),Z2317,Z3399⟩,⟨(R u15 Z735 15),(R u94 Z1539 94),(R Z2642 u123 123),Z3644⟩,⟨Z1038,(R u34 Z1906 34),Z2794,Z3866⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,Z1236,Z2197,Z3113⟩,⟨Z548,Z1412,(R u48 Z2344 48),Z3489⟩,⟨(R u82 Z910 82),(R u34 Z1723 34),Z2682,Z3722⟩,⟨(R Z1071 u81 81),(R u98 Z1950 98),Z2878,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,Z2076,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u80 Z384 80),Z4127,(R u80 Z384 80),(R u80 Z384 80)⟩,(R Z1285 u81 81),(R u48 Z2235 48),(R u127 Z3260 127)⟩,⟨(R u15 Z622 15),Z1440,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3575⟩,⟨Z962,(R u34 Z1801 34),Z2733,Z3789⟩⟩,⟨⟨⟨Z187,Z3960,Z187,Z187⟩,Z1189,(R Z2112 u97 97),Z2971⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2276,Z3325⟩,⟨(R Z665 u79 79),Z1490,(R (R Z2619 u55 55) u59 59),Z3616⟩,⟨(R u82 Z1007 82),Z1872,Z2767,Z3831⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1218,(R u98 Z2161 98),(R Z3016 u114 114)⟩,⟨(R u15 Z519 15),(R (R Z1393 u95 95) u123 123),(R Z2326 u125 125),Z3446⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u94 Z1545 94),(R Z2646 u123 123),Z3665⟩,⟨(R Z1048 u17 17),(R u34 Z1917 34),(R Z2805 u114 114),Z3875⟩⟩,⟨⟨⟨Z300,Z4078,Z300,Z300⟩,Z1247,Z2205,(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z560 u79 79),Z1420,Z2362,Z3496⟩,⟨Z924,(R u98 Z1739 98),Z2693,Z3735⟩,⟨(R u18 Z1077 18),(R u48 Z2026 48),(R Z2884 u55 55),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2053,(R Z2906 u128 128)⟩,⟨⟨(R u15 Z317 15),(R (R Z4110 u39 39) u103 103),(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1260 u17 17),(R Z2217 u123 123),Z3194⟩,⟨(R u80 Z598 80),Z1426,Z2375,Z3525⟩,⟨Z937,Z1766,Z2700,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2088 u33 33),Z2947⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,(R u18 Z1302 18),Z2247,(R u63 Z3268 63)⟩,⟨(R u15 Z633 15),Z1446,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3585⟩,⟨(R Z967 u81 81),(R u98 Z1826 98),(R Z2747 u125 125),Z3799⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4035,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1197,(R u34 Z2125 34),(R Z2990 u50 50)⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3337⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1530 94),Z2626,Z3632⟩,⟨(R u82 Z1012 82),Z1888,Z2781,Z3847⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4062,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1226,Z2174,Z3091⟩,⟨(R u15 Z530 15),Z1400,(R u48 Z2331 48),Z3460⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u94 Z1552 94),Z2655,Z3697⟩,⟨Z1058,(R u98 Z1936 98),(R u127 Z2847 127),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 (R u82 Z1113 82) 94),(R (R Z2061 u103 103) u112 112),(R Z2910 u128 128)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4114,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1268,(R Z2222 u123 123),(R (R Z3201 u30 30) u61 61)⟩,⟨(R u80 Z608 80),Z1430,(R Z2381 u112 112),Z3542⟩,⟨Z949,Z1781,Z2719,Z3762⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3950,(R Z162 u2 2),(R Z162 u2 2)⟩,(R Z1179 u95 95),Z2096,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4156,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),Z2258,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z650,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3593⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),(R Z2752 u125 125),Z3810⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4044,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1210,(R u34 Z2137 34),Z2995⟩,⟨Z497,Z1370,Z2311,Z3375⟩,⟨(R u94 (R u80 Z709 80) 94),(R u94 Z1535 94),Z2633,Z3639⟩,⟨Z1027,(R (R Z1901 u97 97) u103 103),Z2788,Z3858⟩⟩,⟨⟨⟨Z276,Z4068,Z276,Z276⟩,Z1230,(R (R Z2193 u47 47) u59 59),(R Z3096 u59 59)⟩,⟨Z542,Z1406,(R u48 Z2341 48),Z3465⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2679,Z3706⟩,⟨Z1065,(R u98 Z1943 98),Z2871,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3929,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),Z2067,Z2921⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,Z1277,(R u48 Z2229 48),(R u94 Z3223 94)⟩,⟨(R u15 Z619 15),Z1437,(R u48 (R Z2456 u47 47) 48),Z3560⟩,⟨Z953,(R (R Z1798 u97 97) u103 103),(R (R Z2726 u55 55) u61 61),Z3773⟩⟩,⟨⟨⟨Z177,Z3957,Z177,Z177⟩,Z1184,Z2106,Z2966⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u94 (R u82 Z1331 82) 94),(R Z2270 u112 112),Z3318⟩,⟨Z654,(R u94 Z1478 94),Z2610,Z3613⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),Z2757,Z3826⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4049,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1214,(R u98 Z2154 98),Z3004⟩,⟨(R u15 Z513 15),(R (R Z1389 u95 95) u123 123),Z2320,Z3412⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u94 Z1540 94),Z2643,Z3651⟩,⟨Z1039,(R u34 Z1910 34),Z2795,Z3868⟩⟩,⟨⟨⟨Z293,Z4075,Z293,Z293⟩,Z1239,Z2200,Z3117⟩,⟨Z554,Z1413,(R u48 Z2345 48),Z3491⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2690,Z3724⟩,⟨(R Z1072 u81 81),Z1955,(R Z2880 u55 55),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3936,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,Z2077,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u80 Z388 80),Z4128,(R u80 Z388 80),(R u80 Z388 80)⟩,(R Z1286 u81 81),(R u48 Z2236 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z628,Z1441,Z2488,Z3578⟩,⟨Z963,(R u34 Z1802 34),Z2738,Z3791⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4019,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1190,(R Z2114 u97 97),Z2972⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2283,Z3327⟩,⟨(R Z666 u79 79),(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3617⟩,⟨(R u82 Z1008 82),(R (R Z1874 u33 33) u39 39),Z2768,Z3832⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4055,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1222,(R u98 Z2163 98),(R Z3017 u114 114)⟩,⟨Z522,Z1394,(R Z2327 u125 125),Z3451⟩,⟨(R u80 Z814 80),(R u94 Z1546 94),Z2647,Z3666⟩,⟨Z1051,(R u34 Z1918 34),(R u127 Z2834 127),Z3879⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z4103 u39 39) u103 103),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1248,Z2207,(R Z3121 u123 123)⟩,⟨(R Z564 u79 79),Z1421,Z2363,Z3505⟩,⟨Z926,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2695 u114 114),Z3739⟩,⟨(R u18 Z1083 18),(R u48 Z2028 48),Z2888,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
