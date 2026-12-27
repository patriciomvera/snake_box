import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2539380 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117660227125306) (lf 155655) (lf 155655)) (lf 1053944579064422538) (lf 14832738445) (lf 1666395641519816754)) (node (lf 918828891648401546) (lf 132504104607889) (lf 1540279456911376406) (lf 1949918)) (node (lf 5838659591) (lf 35737953558581) (lf 1859683) (lf 3522871)) (node (lf 30239724216359) (lf 696397) (lf 130307900334283) (lf 3424627))) (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (lf 26941189349391) (lf 132505178579089) (lf 66528306159669)) (node (lf 96216999387275) (lf 11289920815357093109778) (lf 66526426882133) (lf 3449251)) (node (lf 3959644179) (lf 136901614297257) (lf 131407277777123) (lf 3227973)) (node (lf 127005875364007) (lf 126458200129735) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 109960827576454) (lf 1982578) (lf 109960827576454) (lf 109960827576454)) (lf 1071953480082833550) (lf 12470512453668838203410) (lf 1135043461982863540)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 122610379350227) (lf 3473695)) (node (lf 981886983751221386) (lf 102816283967642) (lf 66528037642343) (lf 3359067)) (node (lf 15637749927) (lf 14564270217) (lf 1135037413930401964) (lf 126453501706256))) (node (node (lf 13624270987) (lf 91882494649641645356941328) (lf 7852466261) (lf 136904768684216)) (node (lf 14161207443) (lf 30239992635415) (lf 68725718491165) (lf 3359023)) (node (lf 19193348110) (lf 68723839311901) (lf 132506789159081) (lf 3359083)) (node (lf 10994520702001000833034) (lf 128657491845258) (lf 132507192107217) (lf 136349911810076)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 5033746447) (lf 134706483716275)) (node (lf 1140973575) (lf 8855301943827497320592) (lf 122610110881991) (lf 8658034801)) (node (lf 100065692762246) (lf 66524279136297) (lf 194621209395299) (lf 3506491)) (node (lf 56628540203047) (lf 1745101) (lf 131407411962027) (lf 3277173))) (node (node (node (lf 11208351879) (lf 131955757547606) (lf 11208351879) (lf 11208351879)) (lf 1360113478899384334) (lf 131955422757008) (lf 13724918087124272185396)) (node (lf 95667176464522) (lf 102816485367955) (lf 8120901719) (lf 3383707)) (node (lf 6107389979) (lf 1116994424628740264) (lf 128108608413863) (lf 3408207)) (node (lf 1035927981531660455) (lf 5436416071) (lf 13429788193594314162220) (lf 3408255))) (node (node (node (lf 5033271307) (lf 131956831289446) (lf 5033271307) (lf 5033271307)) (lf 62125695688749) (lf 133605361377491) (lf 2039929)) (node (lf 1812111379) (lf 7852204085) (lf 121510733373595) (lf 3195173)) (node (lf 121506572230797) (lf 102816283967642) (lf 66528037642313) (lf 3539291)) (node (lf 12416524425) (lf 6107537483) (lf 16175194287) (lf 136349106503696))) (node (node (lf 15944059559947) (lf 106114751783081) (lf 16443416787) (lf 14020102025498824900700)) (node (lf 10182981059645553156114) (lf 1396146674501730326) (lf 139103053766861) (lf 3506479)) (node (lf 10805805200) (lf 1581121) (lf 1080992019110232232) (lf 3506539)) (node (lf 96218878664843) (lf 7315497035) (lf 132507057856721) (lf 131953073193006)))) (node (node (node (node (lf 2617319431) (lf 138550948364346) (lf 2617319431) (lf 2617319431)) (lf 11611234445) (lf 183623408467982) (lf 134156727894194)) (node (lf 3154255887) (lf 63225610018867) (lf 122609976631447) (lf 3187075)) (node (lf 5973155863) (lf 4362543145) (lf 16242262243) (lf 3375425)) (node (lf 10847144912192706764806) (lf 6912811079) (lf 1071986469458493610) (lf 3375481))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 131403519221931) (lf 63227757764691) (lf 136905641320661)) (node (lf 44533509398543) (lf 133602945163411) (lf 136903762043081) (lf 3490065)) (node (lf 120407060603019) (lf 33539064487963) (lf 131407143297191) (lf 3539279)) (node (lf 3288670247) (lf 14027399367) (lf 139104127639757) (lf 3539327))) (node (node (node (lf 2885902347) (lf 133056611369066) (lf 2885902347) (lf 2885902347)) (lf 62126769446959) (lf 1089990970954121427) (lf 13872528070709319761976)) (node (lf 3422773267) (lf 12148170901) (lf 999920078253867162) (lf 3326245)) (node (lf 990879889489084564) (lf 68723839311931) (lf 136905372803303) (lf 3162467)) (node (lf 1400875) (lf 7181262859) (lf 1080995317913796782) (lf 105563585773596))) (node (node (lf 95117487743115) (lf 132504104607919) (lf 16443482325) (lf 139104664527069)) (node (lf 188435) (lf 101717107859607) (lf 139103053652125) (lf 3162419)) (node (lf 368681) (lf 1441222253865304112) (lf 58830516477995) (lf 3342701)) (node (lf 129204227498123) (lf 7315628109) (lf 1085498367919587504) (lf 119858981978166)))) (node (node (node (node (lf 2617434119) (lf 128655746220096) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 5436416017) (lf 133605831098546)) (node (lf 3154239495) (lf 63225610002451) (lf 972895731106496662) (lf 3285391)) (node (lf 1269787) (lf 106115288719541) (lf 1612345848116297798) (lf 3506497)) (node (lf 100616656707719) (lf 127008023060679) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 9740205152083120300038) (lf 138553095848026) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 131403384971407) (lf 63227757748243) (lf 139104933028053)) (node (lf 114909770817679) (lf 1089971177462849682) (lf 1558296054712647754) (lf 3391773)) (node (lf 837755303000948874) (lf 1414163272303001626) (lf 1044962122311188646) (lf 3424599)) (node (lf 3288670217) (lf 14564335817) (lf 139104396091565) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 35737416572945) (lf 5973385299) (lf 136904835801273)) (node (lf 12013707411) (lf 1098979476296319124) (lf 1810525) (lf 3326247)) (node (lf 1812127759) (lf 68723570860061) (lf 136904835915945) (lf 3457383)) (node (lf 32438747488267) (lf 129206375243915) (lf 13577380161132188991536) (lf 126454307012636))) (node (node (lf 112710479126669) (lf 132503030833297) (lf 48934106587159) (lf 16980476124)) (node (lf 5838921751) (lf 101167352135830) (lf 1135028616763637916) (lf 3408183)) (node (lf 1482921) (lf 12953518256) (lf 1630361895557480490) (lf 3457393)) (node (lf 129205167022219) (lf 13758980237) (lf 1990771) (lf 131953610063926))))) (node (node (node (node (node (lf 141838208024582) (lf 119859250413626) (lf 141838208024582) (lf 141838208024582)) (lf 1417261) (lf 15906480269) (lf 1666395641519685682)) (node (lf 918828892453707914) (lf 7084346957107568115856) (lf 1540278906820018198) (lf 8658067577)) (node (lf 5838921751) (lf 35737953558569) (lf 63229100089443) (lf 3359035)) (node (lf 56628003282983) (lf 178126521466952) (lf 130307900334251) (lf 3473779))) (node (node (node (lf 11208302727) (lf 1753174) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 132505178546321) (lf 68727329415221)) (node (lf 96216999387271) (lf 102816619602099) (lf 5973401685) (lf 3482023)) (node (lf 6107127827) (lf 136902151184565) (lf 128108608643271) (lf 3293509)) (node (lf 127005338427527) (lf 117661167575174) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 109962438189190) (lf 2031736) (lf 109962438189190) (lf 109962438189190)) (lf 1071952929991475342) (lf 120410953392339) (lf 1117027414004367540)) (node (lf 7674638256168252850316) (lf 7852171315) (lf 122610379350219) (lf 3490079)) (node (lf 1286173) (lf 12550815914) (lf 62129454243913) (lf 3391835)) (node (lf 12416589993) (lf 15638012041) (lf 1135039063399170220) (lf 128652524994576))) (node (node (lf 11476885643) (lf 106114751783085) (lf 7852499029) (lf 2072701)) (node (lf 12013756563) (lf 11437233557518980268054) (lf 12839352759550854397980) (lf 3408175)) (node (lf 19193315342) (lf 68723570810909) (lf 136904835670185) (lf 3391851)) (node (lf 10994736874783114616842) (lf 1679437) (lf 132507192107185) (lf 138548935098396)))) (node (node (node (node (lf 9799024774) (lf 131953878499386) (lf 9799024774) (lf 9799024774)) (lf 4094042157) (lf 183623811153990) (lf 134706483585203)) (node (lf 1140973575) (lf 8855301943827497287824) (lf 122610110881943) (lf 8658034753)) (node (lf 117657878806662) (lf 8120639543) (lf 133606435250403) (lf 3522875)) (node (lf 56628003266567) (lf 14228750536) (lf 131407411765419) (lf 3309941))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (lf 1360112928808026126) (lf 131955422724240) (lf 13724936101522781667380)) (node (lf 95667176464518) (lf 133603213615283) (lf 8120901717) (lf 3211529)) (node (lf 85232590957988797898440714) (lf 1116998273120764072) (lf 131407143526599) (lf 3440975)) (node (lf 1035923583082487942) (lf 5973286983) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 35737416622121) (lf 120410953375891) (lf 13872528070710125199448)) (node (lf 1812127763) (lf 4094074901) (lf 122610245066955) (lf 3227941)) (node (lf 121506840682637) (lf 35738222026805) (lf 66528037642281) (lf 3244381)) (node (lf 15637881001) (lf 7181279307) (lf 16040943847) (lf 138548129792016))) (node (node (lf 24740957921293) (lf 97318524493969) (lf 14832836821) (lf 14020102025498824900668)) (node (lf 116558702747794) (lf 1396146124410372118) (lf 121510733389981) (lf 3522863)) (node (lf 12886220956) (lf 35738222010417) (lf 1117020816129196200) (lf 3539307)) (node (lf 129204361732267) (lf 5167996941) (lf 132507057856689) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 119859653066816) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 1712209) (lf 134156727763122)) (node (lf 3154239499) (lf 63225878454323) (lf 122609976533143) (lf 3195139)) (node (lf 1261056275651919880) (lf 66524816023593) (lf 1892455) (lf 3408193)) (node (lf 100617059377319) (lf 6912925767) (lf 1062978719843958954) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 131956025983066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 131403519221927) (lf 63228026200147) (lf 136905641320629)) (node (lf 10035389090457605750796) (lf 133603213598867) (lf 119311374647496) (lf 3277077)) (node (lf 120409073885339) (lf 33539064422427) (lf 1071984270166999238) (lf 3277139)) (node (lf 3825541159) (lf 14564270279) (lf 139104127639725) (lf 85771570872336))) (node (node (node (lf 5033385995) (lf 136355146301546) (lf 5033385995) (lf 5033385995)) (lf 62125695688721) (lf 981902380739747986) (lf 136905641238745)) (node (lf 5570256915) (lf 16443154611) (lf 999920078253801626) (lf 3162407)) (node (lf 990879889489084556) (lf 33539064504349) (lf 132506789404873) (lf 3309923)) (node (lf 32438747504683) (lf 58829979607051) (lf 1974385) (lf 117658213859356))) (node (node (lf 95118293049483) (lf 132503030849681) (lf 14832803989) (lf 139104597410012)) (node (lf 188423) (lf 100617327796375) (lf 1135028616763703500) (lf 3277107)) (node (lf 434221) (lf 1441222253865271344) (lf 1630362445917470794) (lf 3285391)) (node (lf 102816082649227) (lf 14027432139) (lf 1085498367919390896) (lf 1490998)))) (node (node (node (node (lf 4764917767) (lf 131954281152576) (lf 4764917767) (lf 4764917767)) (lf 1062946280693907596) (lf 7583965201) (lf 2007157)) (node (lf 122887) (lf 63225878437907) (lf 999917878962077846) (lf 3293443)) (node (lf 3959660571) (lf 136901614297269) (lf 1612345848116297766) (lf 3522881)) (node (lf 127005875314855) (lf 118210990497927) (lf 62129722712141) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 1884262) (lf 110512261111943) (lf 110512261111943)) (lf 792729753094504590) (lf 63228026183699) (lf 139104933028021)) (node (lf 97317584773261) (lf 1089973376486105234) (lf 1558296054712647706) (lf 3359007)) (node (lf 981870491076804746) (lf 1414163272302936090) (lf 1071984270166769830) (lf 3473751)) (node (lf 7046832169) (lf 15638077641) (lf 132507057627309) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 138554572243056) (lf 13624254603) (lf 13624254603)) (lf 62126769446953) (lf 6241820755) (lf 136905574121688)) (node (lf 14161191059) (lf 1499191) (lf 68725718605909) (lf 3162411)) (node (lf 157231907782670) (lf 35738221977629) (lf 128108608430249) (lf 3539303)) (node (lf 58827831894059) (lf 129207314768011) (lf 13577312604388730732592) (lf 128653330300956))) (node (node (lf 112711552868493) (lf 106114751733905) (lf 47834326425623) (lf 139104597410012)) (node (lf 3691175955) (lf 101167352037526) (lf 1135028616360984732) (lf 3424567)) (node (lf 1482925) (lf 12953518240) (lf 131407546245347) (lf 3482023)) (node (lf 837765199746654346) (lf 14832771277) (lf 64329148424243) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 1523770) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 8707854109071898132620) (lf 1666395090623021106)) (node (lf 1171471) (lf 8855301943827497320616) (lf 122610110882003) (lf 8658067569)) (node (lf 118209782145171) (lf 4362543159) (lf 194620672491619) (lf 3391803)) (node (lf 56628540153895) (lf 1679561) (lf 130307900137643) (lf 3506547))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 131955422757064) (lf 68727597867093)) (node (lf 783705509597364358) (lf 100617462112403) (lf 66526426882121) (lf 3514795)) (node (lf 3959644171) (lf 136902151184553) (lf 128108608643239) (lf 3342661)) (node (lf 127005875298439) (lf 126457260597382) (lf 13429734148749316948012) (lf 3359103))) (node (node (node (lf 109962438246537) (lf 2064508) (lf 109962438246537) (lf 109962438246537)) (lf 1450033) (lf 133605092925651) (lf 1135041812513849524)) (node (lf 7674638256168252850312) (lf 4094107701) (lf 122610379350171) (lf 3522847)) (node (lf 10478164998020038606868) (lf 12550815898) (lf 62129454243881) (lf 3473755)) (node (lf 11879653513) (lf 8560262142083443769480) (lf 16175194347) (lf 131951059927056))) (node (node (lf 13624369291) (lf 97318524526737) (lf 14564368595) (lf 70926889492541)) (node (lf 14161240211) (lf 1396146674501828646) (lf 139103053766869) (lf 3440943)) (node (lf 157231907782670) (lf 68723570745373) (lf 1117024664621465800) (lf 3441003)) (node (lf 10994736881380184383498) (lf 5436448843) (lf 132507192074417) (lf 105564793733166)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 183623811153934) (lf 133605898215603)) (node (lf 3154255887) (lf 1466419) (lf 119311441649815) (lf 8657969217)) (node (lf 117659959222418) (lf 4362543157) (lf 15705358563) (lf 3277117)) (node (lf 56628540137479) (lf 1630279) (lf 1071986469458690250) (lf 3342709))) (node (node (node (lf 11208417415) (lf 1785946) (lf 11208417415) (lf 11208417415)) (lf 97318524510375) (lf 1728595) (lf 13724936103172250435636)) (node (lf 95667109314694) (lf 102816619585683) (lf 8120901705) (lf 3244301)) (node (lf 102814874558611) (lf 1531963) (lf 131407143526567) (lf 3457359)) (node (lf 1035927981128999046) (lf 7047028807) (lf 132507057873101) (lf 3473791))) (node (node (node (lf 2885804043) (lf 138553901154406) (lf 2885804043) (lf 2885804043)) (lf 62125695688745) (lf 133605092909203) (lf 13872528070710125199416)) (node (lf 3422740499) (lf 7852236853) (lf 122610245066907) (lf 3260709)) (node (lf 720662262378037388) (lf 35738222026797) (lf 13282160193960348811304) (lf 3318163)) (node (lf 15637749897) (lf 7181393995) (lf 16040943791) (lf 100066027552796))) (node (node (lf 9887797121271134789642) (lf 132503030849705) (lf 16443449557) (lf 14020102025498824769596)) (node (lf 116560313360530) (lf 101717107957927) (lf 139103053766813) (lf 3211569)) (node (lf 12886220944) (lf 11806492703664571351088) (lf 1117024664621220008) (lf 3178861)) (node (lf 102815948431499) (lf 6241787981) (lf 132507057660081) (lf 105565330604086)))) (node (node (node (node (lf 2617368583) (lf 1572928) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 7583965261) (lf 1099011914909499570)) (node (lf 122891) (lf 32439284424723) (lf 999917878962176198) (lf 3227907)) (node (lf 1261056277933637652) (lf 8120705081) (lf 57731273482279) (lf 3440961)) (node (lf 96218610196615) (lf 5839052807) (lf 1071985919098699946) (lf 3449251))) (node (node (node (lf 1140924423) (lf 133055537627226) (lf 1140924423) (lf 1140924423)) (lf 96218744414351) (lf 63228026216531) (lf 139104664576213)) (node (lf 10035389090457605750792) (lf 837769598330101906) (lf 136354006204616) (lf 3490073)) (node (lf 120409073868947) (lf 32439015923739) (lf 1071984270166999206) (lf 3293523)) (node (lf 7046766631) (lf 15638012103) (lf 130307900154029) (lf 95667175669776))) (node (node (node (lf 5033517067) (lf 138554169589866) (lf 5033517067) (lf 5033517067)) (lf 35737416605713) (lf 1089988771796639890) (lf 136905641238713)) (node (lf 5570453523) (lf 12416622741) (lf 990912328639266970) (lf 3211559)) (node (lf 990878240020267148) (lf 68723570860085) (lf 132506789404841) (lf 3342691)) (node (lf 58827026571307) (lf 12175328519691929477130) (lf 70926084186161) (lf 119857237147676))) (node (node (lf 112711552835723) (lf 106114751766673) (lf 16443416725) (lf 16980541676)) (node (lf 450583) (lf 828762948696850582) (lf 995415378645057692) (lf 3309875)) (node (lf 160532187676712) (lf 106115288670369) (lf 1630362445917470762) (lf 3375473)) (node (lf 129205167055019) (lf 14832738507) (lf 1085498367650955440) (lf 126456051843126)))) (node (node (node (node (lf 4765048839) (lf 133053792796736) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 62127843418129) (lf 68727597867123)) (node (lf 3154239495) (lf 11289668611578937106450) (lf 999917328870719638) (lf 3326211)) (node (lf 6107144219) (lf 106115288719529) (lf 1612345848116068390) (lf 3547567)) (node (lf 127004935774343) (lf 127007083520135) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 110512261177481) (lf 1917034) (lf 110512261177481) (lf 110512261177481)) (lf 1071953480082866342) (lf 12470404365078758055954) (lf 136905641074869)) (node (lf 6493974569610265067656) (lf 1482805) (lf 1558296054712582170) (lf 3408159)) (node (lf 981886983818403986) (lf 1414162721943142426) (lf 1071983720075411622) (lf 3490135)) (node (lf 11879653543) (lf 14027399305) (lf 139104127393965) (lf 119856431841296))) (node (node (node (lf 10403045515) (lf 138555109113976) (lf 10403045515) (lf 10403045515)) (lf 62126769446929) (lf 7852433491) (lf 136905574121656)) (node (lf 10403111059) (lf 31339772796967) (lf 68725718605901) (lf 3244331)) (node (lf 157231907782670) (lf 68723839311925) (lf 136905372803273) (lf 3309929)) (node (lf 58827026554891) (lf 119860459298954) (lf 13577380161132188794928) (lf 131951865233436))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 1540279456911474758) (lf 3129472)) (node (lf 5838659603) (lf 100617260679318) (lf 14967070935) (lf 3473719)) (node (lf 12081004712) (lf 12953452704) (lf 131407546245323) (lf 3539313)) (node (lf 1053937981860438154) (lf 15906513101) (lf 63228563054643) (lf 138550679928886))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 5436399631) (lf 134706483716307)) (node (lf 1140973579) (lf 8855234388183685070992) (lf 119311441748119) (lf 8658067521)) (node (lf 118209782145159) (lf 66524816023607) (lf 194621209362531) (lf 3473723)) (node (lf 30239724199943) (lf 1745097) (lf 131407411962059) (lf 3539315))) (node (node (node (lf 10134610055) (lf 128657222615126) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417102) (lf 114912656949392) (lf 68727597867061)) (node (lf 79174434898054) (lf 133602945179827) (lf 5973401673) (lf 3547567)) (node (lf 6107127819) (lf 864792845495992488) (lf 131407277777063) (lf 3244363)) (node (lf 819750800968704134) (lf 1646665) (lf 13429788191944845393964) (lf 3383707))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 133605361361107) (lf 1135043461982617780)) (node (lf 7674638256168252833928) (lf 3825639445) (lf 121510733439131) (lf 3178789)) (node (lf 121506840682651) (lf 12550750362) (lf 66527500755017) (lf 3490139)) (node (lf 15637815465) (lf 1663051) (lf 16175194343) (lf 133050571571216))) (node (node (lf 13624500363) (lf 132503030849709) (lf 14832804051) (lf 68726792364093)) (node (lf 14161436819) (lf 1396146674501828630) (lf 121510733455517) (lf 3457327)) (node (lf 106113677893777) (lf 95509714816837451367415836) (lf 1117024664621465768) (lf 3457387)) (node (lf 102816082665643) (lf 6241755211) (lf 132507191877809) (lf 1425454)))) (node (node (node (node (lf 1006706695) (lf 136351925076026) (lf 1006706695) (lf 1006706695)) (lf 11879686315) (lf 183623811121166) (lf 134156727894226)) (node (lf 139279) (lf 32439284441139) (lf 122609976631495) (lf 3162371)) (node (lf 117659959222406) (lf 66524816023605) (lf 16242229475) (lf 3350935)) (node (lf 10847144907794660253702) (lf 5839069255) (lf 1071986469458690218) (lf 3252619))) (node (node (node (lf 13355901063) (lf 126458467762266) (lf 13355901063) (lf 13355901063)) (lf 97318524510351) (lf 50033618231379) (lf 139104933028083)) (node (lf 1187857) (lf 133603213631667) (lf 136903762043093) (lf 3457297)) (node (lf 102814874558603) (lf 33539064487979) (lf 127008828350631) (lf 3490127)) (node (lf 1384489) (lf 7047159881) (lf 132507057873069) (lf 3506559))) (node (node (node (lf 5033287691) (lf 131957099724906) (lf 5033287691) (lf 5033287691)) (lf 35737416622097) (lf 133605361344659) (lf 13872528070710125068344)) (node (lf 5570224147) (lf 12416622771) (lf 999920078253867210) (lf 3309861)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 13282196226605859799080) (lf 3514795)) (node (lf 8560118009301034123400) (lf 6107521035) (lf 16040911023) (lf 102265050841116))) (node (node (lf 86321394720907) (lf 106114751783057) (lf 14564368533) (lf 14020102025498287898684)) (node (lf 1237015) (lf 101717107957911) (lf 139103053717661) (lf 3244337)) (node (lf 105563922071696) (lf 1441222253865304120) (lf 1925227) (lf 3244397)) (node (lf 129205167038635) (lf 7315529805) (lf 1085498367919587536) (lf 117659958689846)))) (node (node (node (node (lf 4764852231) (lf 126456722931776) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 7583965257) (lf 1099011914909499570)) (node (lf 3154239499) (lf 63225878470707) (lf 999917878962176150) (lf 3260675)) (node (lf 1261056277933637640) (lf 8120639529) (lf 56631493189671) (lf 3473729)) (node (lf 127005338443943) (lf 6912794631) (lf 1941613) (lf 3539321))) (node (node (node (lf 4899086345) (lf 136354072559706) (lf 4899086345) (lf 4899086345)) (lf 131403384971431) (lf 50033618214931) (lf 139104664576181)) (node (lf 88520417992845) (lf 1089973376620331187) (lf 1794139) (lf 3244315)) (node (lf 120409073868939) (lf 1414163272303001642) (lf 8781695141208057757862) (lf 3342675)) (node (lf 3825606697) (lf 13490512009) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 10403029131) (lf 133057014022256) (lf 10403029131) (lf 10403029131)) (lf 62126769446957) (lf 1089990970819895442) (lf 136905641107641)) (node (lf 10403094675) (lf 16443187381) (lf 999919527894007962) (lf 3309863)) (node (lf 990879889489035404) (lf 68723570860077) (lf 136904835915977) (lf 3424615)) (node (lf 58827831877675) (lf 129207314784459) (lf 13577380161132188991568) (lf 1277980))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 1761367) (lf 16980541660)) (node (lf 712727) (lf 101167352135846) (lf 1135028616763703452) (lf 3359031)) (node (lf 1417385) (lf 106115221553312) (lf 1630362445917274154) (lf 3441009)) (node (lf 129204361715851) (lf 15906480331) (lf 1085497268139327664) (lf 128655075131446)))) (node (node (node (node (lf 9597689991) (lf 136352327729216) (lf 9597689991) (lf 9597689991)) (lf 26941189349415) (lf 62127843385361) (lf 66528306159701)) (node (lf 385039) (lf 11289920813158069854226) (lf 1777753) (lf 3350935)) (node (lf 50031738724379) (lf 136902151184567) (lf 1612345298024710182) (lf 3178821)) (node (lf 100617059360903) (lf 127008023044231) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 92368641532038) (lf 1966192) (lf 92368641532038) (lf 92368641532038)) (lf 1071953480082866318) (lf 12470512451469814947858) (lf 139104664330421)) (node (lf 7674566190327676371080) (lf 3825639475) (lf 1558295504352788506) (lf 3440927)) (node (lf 981886983818403978) (lf 102816351084699) (lf 1908841) (lf 3539287)) (node (lf 12416524455) (lf 15638143177) (lf 1080994218401956012) (lf 1179664))) (node (node (lf 11476787339) (lf 91882494582086001678942224) (lf 6241853525) (lf 136905573990584)) (node (lf 12013723795) (lf 31339772796951) (lf 68725718605853) (lf 3309867)) (node (lf 19193348118) (lf 68723839311917) (lf 136905372803241) (lf 3342697)) (node (lf 58827831861259) (lf 128656552321162) (lf 13577380161131920359472) (lf 133051376877596))) (node (node (lf 918820095555379338) (lf 132503030800529) (lf 1540279456911474710) (lf 1958111)) (node (lf 3691175943) (lf 1515577) (lf 14967062742) (lf 3506487)) (node (lf 1368103) (lf 106115221553312) (lf 131407546245291) (lf 3391859)) (node (lf 1053944578930204810) (lf 15906611405) (lf 1666395641519816786) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9a42fc4490929 0x1f92430c7bf04a6 0x1eea3f2c25304ba 0x1ed63f287b504a2) (w 0x89a3f2c3b90715 0x1e9c35d4863811a 0x1b92433c71110cb 0x21ae3ab88698f2a)) (q (w 0x21b641d85411085 0xdc2437c7a70e21 0x4a40af487190ce 0x21d602f80a490e7) (w 0x1c6238dc6a70e35 0x21de36183730d4a 0x1e4a43cc1190689 0x1e543bb487b8f2a))) (q (q (w 0x4a440247778f26 0x21f628585328f27 0x192a43fc7a70dc1 0x4a440348818a82) (w 0x1e9433e4883905e 0x1e9c3c848858d52 0x22263d387a4910f 0x1d62381c7a70e05)) (q (w 0x222e28f87598d46 0xbf4446c1bf05f1 0x22264448790911f 0x224e44088918cfa) (w 0x1b8244ac7910c99 0x221c37b46e190de 0x225e17f82f8910f 0x1f9244cc1c10ad9)))) (q (q (q (w 0x1e9c3ba489b87e6 0x227633e85df0f4a 0x584362c6a70d89 0x19f43d88129113f) (w 0x1ac63a786b09143 0x892451c1f50485 0x7441a348a58312 0x1dd2453c2270232)) (q (w 0x4641a348a990fe 0x22b615783429157 0x19f2457c25106e5 0x1b0c35288b18f5e) (w 0x1b9c3bd86c09167 0x22de07782f8916b 0x89a45cc12902c1 0xacc00548bb83b6))) (q (q (w 0x1bc63cc86f0917b 0x22fe0ba829f0d8e 0xdb2460c30705c9 0xb5c32348c386a2) (w 0x189c1aa866a918b 0x152c2ec48c78d06 0xee424d48c9849a 0xec41d248cb8762)) (q (w 0x233e13385f0919b 0x234611f80610b21 0x582469c8b502c1 0x1b9c35186c110f2) (w 0x235e07a816291ab 0x19d246cc2cf0569 0x1c0c38848db8426 0x237e2d585ee91bb))))) (q (q (q (q (w 0xe0c3a5878f0e41 0x18bc30944e389c6 0x1d2e2d5858c8e43 0x1e72470c55d0cb5) (w 0x1dec39646a98d52 0x239613e837e91c7 0x1ba4397c74f0e5d 0x1a8635086fa91cf)) (q (w 0x1c4a354c6a90d75 0x1d0235dc79f0f42 0x1a9438447418f4e 0x23ae3d0870491d3) (w 0x23a43a348ed8d7a 0x23be343884491d3 0x1c92478c7410f39 0x1b441c188f38d3e))) (q (q (w 0x1eae3d5867c91eb 0x4f247bc6a30dcd 0x1bda09ec13f0012 0x221c174413f8f4e) (w 0x23e609f87108def 0x1bfa47dc28d0671 0x1b0c17488fd8d4a 0x1ce63ca873891ff)) (q (w 0x240e24089018d7e 0x1df2482c6a10d7d 0x1cfa483c5df0d4e 0x1dec3d649098d4e) (w 0x8a4485c67d0dce 0x243e35386ea921b 0xdf2488c7390e55 0x68417e491384c6)))) (q (q (q (w 0x245e274838a922b 0x1b0a48cc7a10f3d 0xc1c421491b8d4a 0x247e3f9891d902a) (w 0x5f2490c26902f9 0x240c0ae492384c6 0x8a435286e8924b 0x1a6437946a58d86)) (q (w 0xe0a34cc6cd0542 0x1a7c36849278e3e 0x174121469f82ea 0x24a6317865e8da3) (w 0xd0a491c2691245 0xd0a495c379041e 0x24be1a2892d80c6 0x1f9c498c1f30015))) (q (q (w 0x24d60fa823c9267 0xde249bc1f50b21 0x18bc308493984e2 0x24f6285858e9277) (w 0x207a49fc7a10e85 0x196a4a0c6870d06 0x238c36049438c5e 0x210a4a3c40f128b)) (q (w 0x1a2442149498d06 0x25362db85f29297 0x253e40a868b1085 0x25460cb85550a75) (w 0x242638089090901 0x254e3f3892306f9 0xdf237dc8690df5 0x251c0b1486984ee)))))) (q (q (q (q (q (w 0x1a8c3608162928f 0x240c0b146e78dce 0x1cae3ca872a92ab 0x255e0d085cf0a75) (w 0x1f8a4acc1a10485 0x1e924adc351069e 0x1e9633e837110de 0x150428e495d86c2)) (q (w 0x21de43b816292bf 0x19fc0f986d1068d 0x2586281883c8da3 0x258e3eb811d1059) (w 0x17d2373c6e70451 0xeec2b548cd919a 0x1f624b2c5f30be2 0x1eba4b3c8070236))) (q (q (w 0x1b0e36189698e9e 0x20fa4b5c8b302c5 0xa8c1a1496d9296 0xee41df85f492df) (w 0x25ce351877892e3 0x1f5c42284df1059 0x25de1fe85c292eb 0xcea3d3c7a70ec1)) (q (w 0xca24bcc35903b6 0xdca4bdc17702f6 0x1e543c0497d849e 0x2606099816892ff) (w 0x17d42f883fd0b81 0x1d824c2c1cb1307 0xfd41ef476190de 0xa0a437c4d109ae)))) (q (q (q (w 0x6fc0d449878386 0x19b435d836e9313 0x1fc40c4882e9317 0x263e1468342931b) (w 0xd124c8c7910ca1 0x1c441b74993859e 0x265e46e8338932b 0x1e64347499986de)) (q (w 0x5d400186c71337 0x7560ea81dd133b 0x8aa4cfc7a10efd 0xc1c40c49a183b6) (w 0x1b841b849a390a6 0xa3417a46e1844e 0x1a443478002934b 0x1a4630e86028d1f))) (q (q (w 0x221e17488870ca1 0x1b8a4d3c20f03fd 0xc141b749a98f42 0x237646e833a9357) (w 0x19b2353c6a70e15 0x62428f470b8c3a 0x26be381879c935b 0x26c603180650b29)) (q (w 0x26ce02f80610b29 0x163a4c8c5411321 0x1a8c38b49b58b56 0x26de30d86728d47) (w 0x2012351c6a30ef1 0x186c33b49b9852e 0x245e27289169377 0x112c26b49bd899e))))) (q (q (q (q (w 0x11b432149bf826a 0x23e647c82e69383 0x26da3bfc9a90efd 0xd1a4dbc5ff0b2e) (w 0x2343df49c3898e 0x271e3bd8766938b 0xce24e4c1bd047d 0x76c2bb49cb852e)) (q (w 0x273e3d08762939b 0x11a422a49d18df2 0x275618e837893a7 0x1d924ebc5ed0b7d) (w 0x17fc2b987810f2a 0x276635383368f03 0x89a4edc5530bdd 0x26a43b148a99152))) (q (q (w 0x26a60c482e48ec7 0x1f124eec4710cf1 0x87412887e9049e 0x277e2cc866e8fd3) (w 0x125c4f0c3b30749 0x112426b49e3893a 0x279e2cc85dc93cb 0x19323cac7950ead)) (q (w 0xc424e46f78dee 0x11ac1c549e9805a 0x27b61fa84d093d7 0x17bc2f981c70ad5) (w 0x11b41e0838a93df 0x1bee37d822493e3 0xbf24f9c3b30715 0x5dc19549f5851a)))) (q (q (q (w 0x164c2e5850e93ef 0x198416b864493f3 0x5dc14449fb8cb6 0x26dc2b942898516) (w 0x26de29f86608517 0x15a24fec2cf064d 0x27fe32d865f0396 0x15da500c1c70cc1)) (q (w 0x241c3754a03938e 0xbe40df81aa8dd7 0x1c7a502c2fd120f 0x266e1c180031336) (w 0x281e2e785cd0a19 0x282614782951339 0xdf41bd81c30651 0x283628086109417))) (q (q (w 0xd22507c53f0cb9 0x23d40ba4a11855e 0x284e236867291eb 0xbaa50ac62f0ce5) (w 0xf41c546fb8df6 0x285e1d983a2807b 0x13de27b838909f1 0x125a27cc2af05f9)) (q (w 0x11c43074a198892 0x265e4cb83709437 0x28762b184b10cb5 0x287e32d81cb0cbd) (w 0x288624e83b3092d 0x30234cc69902e9 0x24f2511c3fb0802 0x9bc11f493d8b96))))))) (q (q (q (q (q (q (w 0x414083800a944b 0x27b64f684d6944f 0x1862514c0f702bd 0x1e8435e4a2b855e) (w 0x19f4444864e945b 0x1ea2517c61d1113 0x19f425c8a31927e 0xf241e7899a9467)) (q (w 0xeec1d8853a8793 0x28de285860e946b 0x28a451cc8ed0675 0x1941ef4a3b8236) (w 0x58a51ec4d1099e 0xdba51fc2e7120a 0x190a520c68706c2 0x1702521c2d30c16))) (q (q (w 0xcd43024a4587fe 0x9f42f84a478af2 0x292e2cc85729493 0x9601283b70085) (w 0x15442fa4a4d8392 0x1d0e5168742949f 0x28b609484bd10e6 0x10be21b842f1335)) (q (w 0x1dec21bc7ad0cf9 0x294629f85f48f5b 0x294e1e6811d0979 0x17d42f782171489) (w 0x1d9c3bd874494ab 0xf342bc84b90ecf 0x17c42dd838a94af 0xb4c1a14a5992e2)))) (q (q (q (w 0x297608d815e94b7 0x31c061801f0085 0x27264e48242803f 0x1b0e33e86c302c1) (w 0x1d3c3c24a5f813e 0x1632530c7470bfe 0xabc3084a638b62 0xb9c47e873c94cb)) (q (w 0x241648282e691fb 0x240623f890102c5 0x3d4533c8b302bd 0x240e481815e94d3) (w 0x14d2508c1f91421 0x6aa535c19b0aaa 0x1ea433e4a6d837a 0x1e7c537c7a10f53))) (q (q (w 0x299a538c66b0f3f 0x2144b54a738252 0x19f44b4873c94eb 0x29de1c989698902) (w 0x126253cc21303f5 0x1e7c3344a7b874a 0x1c96392838294fb 0x196a35dc6bb0cdd)) (q (w 0x1d3c39e4a7f8bd2 0x2a0608189688e7b 0x1ec2541c1f91179 0x2a1633e833d0d4e) (w 0x1ec4380c71d0e01 0x125a38ec67d05ce 0x1de2543c495005e 0x2a262eb87798f5a))))) (q (q (q (q (w 0x1252545c27d06f1 0x1982546ca87074a 0xb40d54a8f8642 0x2a4e17b82f91523) (w 0xbdc17c81791521 0x2a562e286809523 0x19f254bc10302bd 0x19423d7c7af0d0a)) (q (w 0x1e6438f4a999122 0x146238fc3830ea2 0x70c17d4a9b8a82 0x2a7e18e82f6953b) (w 0xbf2550c0e105f1 0x1982551c53d005e 0x2a962ac8535037e 0x1842553c19b0a69))) (q (q (w 0x1a02554c633054e 0xc41d14aab8b96 0x14f2556c5330a6a 0x1c1244cc5331132) (w 0x29be19d870594de 0xbea557c5510cb5 0x195c17c4ab1863e 0x2ad6094833c9567)) (q (w 0x15a255bc38d0931 0xa9c3094ab98382 0x4a425e4abb8c66 0x1c8e3918382957b) (w 0x191a55fc5010c1d 0x2b06307861905a6 0xe0e1c188f30db1 0x153a36cc4b51519)))) (q (q (q (w 0x6d628c851f036a 0x1cb43bd86c102c1 0x2b0e2578a8c91e7 0x133a3a3c74f0e8d) (w 0x4dc26b4ac588d6 0x2b2608182e6958f 0xf72565c5c513dd 0x2b362c7858d00ce)) (q (w 0x1d5a382c7050671 0x1eb4396472b8e56 0xe3407784988e5b 0x19f451884ba8eaf) (w 0xde2518c11f0f5b 0xe4c2054acf8396 0x2b4e2a885ee95a3 0x58256ac08f12d5))) (q (q (w 0xc141b94ad7811e 0xbe401682f695b3 0x2b7603283dc95b7 0x279256fc31f0cbd) (w 0x1a2444049e589fa 0x232634488c89103 0xa4aec68712b9 0x1a74001469b8d36)) (q (w 0x1a4e34980028d3b 0xa34ac6950005 0x1b1c0ba40038d2e 0x1b1e36481748d2f) (w 0x5d2364c6cb02e9 0x1b3c0ba46cb8d9a 0x19f63d8867c82eb 0x1aba35cc7a10d71)))))) (q (q (q (q (q (w 0x1d3c35a46af8ef6 0x1b363cc87508d6b 0x1b6a367c7990da5 0x1e6c34946d38f32) (w 0x1b1e3cd86c68d27 0x1b2234ac78f0d29 0x1dcc00146c98f1e 0x1b2e3b986ca8007)) (q (w 0x1a6a36dc74d0e69 0x1d34391469b8e9a 0x1a76387869c8e47 0x275a387c4691485) (w 0x1a1c461473587fa 0xb4616880ec8e9b 0x12fc24181590821 0x10dc49f873911c6))) (q (q (w 0x2b423a7c7a90f56 0x1d4621b88e3079a 0x19323b9c2ef11b1 0xac1d2477b86d6) (w 0x114c07386108f1f 0x4a451447998c1e 0x1e8607a871c8f37 0xf3425f47b18616)) (q (w 0xd3c1b748c38252 0x290e49f87a893af 0x17ca519c3cd1465 0x18c0fe4ad187fe) (w 0x1c0708a0495c3 0x2b8e0728344940b 0x1772572c8850e21 0x1d0c0b04ae78ef2)))) (q (q (q (w 0x2bae34d86f495d3 0x58a576c0f708fd 0x2bc607b8aef811e 0x2a5a579c9110821) (w 0x16dc4f74af5823a 0x286e2338a1a95ef 0x2be630884690c31 0x294a57dc8f30821)) (q (w 0x1a0257ec8b10e8e 0x85c2e04aff8b8e 0x12fa580c5ef0bea 0x3f434e4b038e86) (w 0x12f2582c1630202 0x137c08f866f11e2 0x18c45574b0786b2 0x2c2e26f8a529613))) (q (q (w 0xdca55fc42d157d 0x3842294b0d95ca 0x2c462808618961f 0x184a39bc69d0e6d) (w 0x2c561468b13885a 0x22fa58bc6c502c5 0x66c1954b198626 0x103258dc4f905f2)) (q (w 0x2c7604788f391e6 0x23ca58fc30b1111 0x2c42590c08f0836 0x2832588c28d085a) (w 0x154452a4a0d851a 0x225e14688969647 0x2b9a592c2ff06f1 0x6f417b4ae78b32))))) (q (q (q (q (w 0x2ca621d83c8964f 0x5f2354c6a90cd1 0xdba595c323064a 0x3bc5334b2d95ca) (w 0x2cc610985c2965f 0x24fc25f4b338b2a 0x2cde014800a966b 0x1d7259cc28d116d)) (q (w 0x1a743af475d8e46 0x2cf64cf85fe9677 0x1b0a59fc5ab1599 0x271c39d4b41811e) (w 0xe4c281847d0ae6 0x24925a1c435079a 0x23d2492c393011e 0x25aa47ac5a30b42))) (q (q (w 0x18e433b4b4581ee 0x2d2631c8672968f 0x2d2e21683c7099d 0x197a5a6c5af0be1) (w 0x2d3e33682ff0c36 0x177a5a8c3510f49 0x12ea351c3730d46 0x28125a9c11d09be)) (q (w 0xa341a24a0581ce 0x12e25abc11916ab 0x35c0764a6194c2 0x12725acc15702a6) (w 0xfd42c64b5b8056 0x13bc278838a96bb 0x2d8634f877096bf 0x115a509c46b1425)))) (q (q (q (w 0x2d8e24d849501c2 0x14ca3b7c76f0b49 0x2d961cc85c70aa6 0x12ea5b3c2d30689) (w 0xa041be4b69885a 0x2db6288853296d7 0x17ba5b7c3990a65 0x17c25b8c3b50762)) (q (w 0x21f25b9c5f30776 0xa042fa487d8b96 0x2dde285858c96eb 0xb243154b798b96) (w 0x11143074b7b8ca2 0x2dec3254b7d8c6a 0x2dfe31b861096f7 0xfb61f683e70815))) (q (q (w 0xa725c0c3f707bd 0x59c1be4b8385be 0x16b41eb858c970b 0x2e2627e8680970f) (w 0x12d246fc5c511bd 0x12742368b8b8766 0x126a5c6c1050c26 0xf9c2b94b8f871a)) (q (w 0xe6424a4b9187e2 0x2e5609889e49727 0x14f25cbc3c70819 0x186c3084b99873a) (w 0x2e660d28b989737 0x2e7629e83b50a69 0x2e7e33b860b0689 0x2a4632388c51521)))))))) (q (q (q (q (q (q (q (w 0x2b325d0c1330689 0x2e8e2858b7707ea 0x12525d2c39b0715 0xefc46f4ba796e2) (w 0xa341734ba98772 0x16ac5d48ba69757 0x181c33a4ba78b8a 0x2ebe0978346975b)) (q (w 0x2eb45664bb183f2 0x134c0728454975b 0x184c08c88fa9767 0xe4c23e4bb589a2) (w 0x2b8e0738ae2976f 0x2ee61a2820f15c1 0x16542c681ef0b85 0x2ef60f783469777))) (q (q (w 0x168620a85a10bad 0x2efe1c383b116c5 0x2d4e35e893f16a5 0x134a5e0c5b70cf1) (w 0x240728bc387be 0xbda5e2ca3d08aa 0x14045cd4bc7855e 0x13ac273838a9737)) (q (w 0x16541ff8b3089d7 0x186c32e4b318b1a 0x1b2436e81e29793 0x2f2e18f83788dbb) (w 0xa2a5e6c031034d 0x1344269842d078e 0x14d45e685328517 0xbec16782ba979b)))) (q (q (q (w 0x171c5914bcf85fa 0x10e407e84829647 0x2f4e2ae838a97a3 0x2f5625884af0715) (w 0x2ab25b7c55716dd 0x27ea556c5330766 0x2f5e2a88aaf08e2 0x1f9623583fb0fc9)) (q (w 0x2f661c3855d13f5 0x133a5edc6450cbd 0x16cc33c4bb39766 0x2f7e2d8838a97bb) (w 0xdc25f0c35106dd 0xc6c32e4be386a2 0xf5c5314be58c76 0x2f9e31d867694c7))) (q (q (w 0xd0c1a380e30571 0xe1c1dd89fa97d3 0x1a5c36981e093f7 0x1eac4bf85fe97d7) (w 0x2fbe15682fc97db 0xc6c32f4bf1820a 0x2fd6216849897e7 0x299a5fbc2a30689)) (q (w 0x15645474bf98232 0x17c40e1866097f7 0x2ff62d585c50abe 0x2ca25ffc63b02f9) (w 0xbc50b4b298866 0x300e24485329803 0x1eaa602c435176d 0x2acc3084c0792fe))))) (q (q (q (q (w 0x2fce3198bf29567 0xabc604c1ef0685 0x303622786189817 0x17da607c9171429) (w 0x17443404c1184f2 0x30562cb86749827 0x133a60bc0f502bd 0x285260cc3ff07ee)) (q (w 0x1c7c2834c1b89d2 0x30761c284b28e3f 0x307e1c283890965 0x112427e8c1917a9) (w 0x308e1fd838a9843 0xd12612c0ed02a9 0xaac3094c27855e 0x308460d4c298c66))) (q (q (w 0x18bc33a4c1b97aa 0x30ae2dc86749843 0x30b61c585b71429 0x2a4a617c447122e) (w 0x172c5b74c31855e 0x140844c338a16 0x30de0e38568986b 0x58261cc5ad0715)) (q (w 0x18f432f4c3b8232 0x97c36386ec8c7b 0x1bb62d9867484bf 0x30f62d782790be5) (w 0xe2a5a3cb470715 0x19ea5a4c9171692 0x10b424e4c3f8e1e 0x310e1c384f49883)))) (q (q (q (w 0x311612b825b0d3d 0x22fa623c10302c5 0x9142ec4c49857e 0x312e32e83790a7e) (w 0xdea626c16706f5 0x1e2c3144c4f863e 0xfd44f54c518e46 0x1134082849698a7)) (q (w 0x315e318860e98ab 0x284c1c54c59888a 0x21ca62dc5ab1752 0x15545244c5d8206) (w 0x3186159834898bf 0xa72631c74302c9 0x1c8c3c54c658de6 0x31a6146861098cf))) (q (q (w 0x2262635c1df0af1 0x180a44cc533077e 0xc8432e4c6d8c36 0xe242df4c6f8ab2) (w 0x31ce21a847e98e3 0x240263ac8bd0689 0x2642480c0f7086a 0x23a419d4991910a)) (q (w 0x31e607c82e898ef 0xde263dc63b0cbd 0x3d45164c7d9656 0x19cc3f2865a98ff) (w 0x320e08e8b209903 0x196a642c0f5147d 0x18dc33a4c878ce2 0x322e39787689913)))))) (q (q (q (q (q (w 0x294a585cae91615 0x19ca574c11d15d2 0x119451e4c8d8ca6 0x3dc1c98946991f) (w 0x324e19286609923 0x19d25cbc8e3172d 0x23c6484c95842e 0x325e12283789923)) (q (w 0x197464cc46d0c89 0x32760e885749937 0x193264fc11f0975 0x3840054ca1923e) (w 0x7cc1a340e1805a 0x32960e882269947 0x1fea653c4a90ff5 0x142c2ca4ca9862a))) (q (q (w 0x32b613782409957 0x2f8a657c3590cdd 0xd741b746bb8d76 0xb243364cb1861e) (w 0x1a5a659c35d06de 0x2f8a65ac2470496 0x1a6a46ec35111ba 0xdba65bc123024e)) (q (w 0x253265cc34b061a 0x92c0ba494d8842 0x4cc1a34cbb848e 0x11b4232860e997b) (w 0x33060518240997f 0xd1a661c273047d 0x142c65f4cc583ea 0x3326133823e998f)))) (q (q (q (w 0x90a665c0d5117d 0x133a4d3c241134e 0x2552666c4d301ca 0x9cc120495581ee) (w 0x33460cb8534999f 0x3012587c465161d 0xd0a579c39315e6 0xfdc1ee4cd38556)) (q (w 0x2dea66ac5950b1e 0x9d41be4b7b98ce 0x335e159834498cf 0x31c0e683c3003d) (w 0x336610b8678818f 0x2cca66dc1c10359 0xe2a599cb770a16 0x18cc3084b77877e))) (q (q (w 0x2afc5254cdd8556 0x337e0cb823c957f 0x33861a380e30685 0x1342671c11d02c1) (w 0x5fc1144ce5922e 0x33a63ca851a99cf 0x339a675c0dd09ad 0xb4c15c4ce7921e)) (q (w 0x33be23584d099db 0x17042f68213047d 0x5dc13389648bdb 0x1bae375822899e3) (w 0x22a64f381db1151 0x109a679ca4b1089 0x33bc1c54cf587e6 0x125c1d98cef93da))))) (q (q (q (q (w 0x37c0054cf7893a 0x134c2338c2299f3 0x9c40b74c2389ae 0x183c16982b482df) (w 0x112c4f14cfb8c32 0x33f622486188897 0x112430782d30c31 0x3406103899c99ff)) (q (w 0x112467f82b50c31 0x340e2e4868099ff 0x17c2682c1a105f5 0x7040d34d078426) (w 0x20f2684c5330a7a 0xc143f94d0b83b6 0x343e436883e9a1b 0x170a688cd0b1009))) (q (q (w 0x29e42c64d1387fe 0x60c4ce4a798b2a 0xffc27a4d158316 0x17fa68bc6770cea) (w 0x94c3dc4d198a06 0x347614b86029a37 0x89268fc99f0c05 0xa5c1724d21921e)) (q (w 0x349616986749a47 0xde256cc25115b1 0xed424d4d2784ee 0x161c5624d29877e) (w 0x34ae0488228958b 0x127424b802b13c1 0x34b61ff859293c3 0x19d25c7c49f171d)))) (q (q (q (w 0xd1c1a2857f0e1e 0xa4015853c9a5f 0x21ec30e864c9a63 0x125c1cc8cee9a67) (w 0xbc29e4cef893a 0x115423384d29a6b 0x144429e4ac7958e 0x34e60c4883a9a6f)) (q (w 0x294269dc5510a69 0xd5419b4a518826 0x16f433c4355851e 0x30e64b88c389a7b) (w 0x20c24fac17f13e9 0x16643354d3f8a06 0x350e28186009a83 0x17ba6a2c62f14c9))) (q (q (w 0x2ddc32e4d478aba 0x16c433a4d4991b2 0x15f426586809a97 0x270e4e186769a9b) (w 0x15fc34084c10ced 0x197446c86751386 0xe2c5ea83bf0f32 0x184430780e71a96)) (q (w 0x5f24e1ccbf0c5e 0x287c1678d4b8dda 0x18bc30889c30cbe 0x163c1fb85949387) (w 0x1a1407a896a9a9f 0x103a6a8c7f3108a 0x27c6a84d538726 0x355620d85de9aa3))))))) (q (q (q (q (q (q (w 0x8aa6abcd510fcd 0x6243438d599216 0x1fe440d884910b6 0xde43f3809f1aae) (w 0x19644e181d103ea 0x15a40bc82b5038e 0x184430780e7077e 0x356e04f896a9aaf)) (q (w 0x354441f4d5d81ea 0x24360c4890c9aa3 0x1fca6a8cd510fcd 0x270c6a84d399a72) (w 0xefc1c58d4f0b9a 0xe4c4aa4d51997e 0x2b663468ad89abf 0xca6a8cd571aa1))) (q (q (w 0x238c2088085021a 0x127c1c9847d0e76 0x17344c4883b1046 0x132c1ed86810016) (w 0x2626073842d078e 0x1fcc6abc9a90fcd 0x358623e873f0e02 0x20ec411849f0726)) (q (w 0xf044c48bbb0b9a 0x112460e84b30766 0x32fc216828d1386 0x354432e88d905fe) (w 0x2626308860f01ce 0x20fc42286850f55 0x1fcc41d8d570d42 0x1e6424286810b9a)))) (q (q (q (w 0x354432e82ff1312 0x1844307828d1386 0x46c3ee4989997e 0x46c3eb4bbb9016) (w 0x132c60e8b329aa3 0x2aac2e584850f32 0x262465f860f1386 0x2cce07a88769313)) (q (w 0x25c460ec1c30cb9 0x7bc0be838b0ac6 0x132c6a4859519ba 0x17142428799170e) (w 0x39c65f8989152a 0x163a4c4c6110c1e 0xd1a6a4c5c50b5e 0x111c2ca8add95ba))) (q (q (w 0x5f40f78d4f0716 0x197c46c8a1f059e 0x183c4c4861101ce 0x35960818a3e9ac7) (w 0x35363078d4d0f31 0x2b726b3c68d10b5 0x358c1c38d4d0892 0x7bc6a785950b1e)) (q (w 0x197c167817d11b2 0x183c0738989143e 0x28fc3f94add8c22 0x3bc17f87e7013e) (w 0x27fc69485cd051a 0x23640f78d490b96 0x287c32f82cf02fa 0x196c308860f01ce))))) (q (q (q (q (w 0x353656e867f1312 0x358e3f98d651045 0x35343f3809f05fe 0x262432f8add0b9a) (w 0x19f24c4c611051a 0x2b761a889d993b2 0x7860f0869b0dbd 0x2cda6a6c67f1479)) (q (w 0x2cde11f823d00ba 0x79c6b4c34719c2 0x131c23384569ad7 0x19d423886429adb) (w 0x5f26b8c6791adf 0x99c59b4d7383ce 0x2be44624d758b92 0x172411e4d778c22))) (q (q (w 0x35ee5ce83a29af3 0x14d26bec50b0a79 0x6fc11e4d7f8a16 0x35bc5ee4d818386) (w 0xe3429e4d6f8b66 0x27764ee86429b07 0x7f41ff85c90b7d 0x361646d86770cea)) (q (w 0x361e12181eb134d 0x16e4678c5c919e1 0x362e2d9858e9b13 0xd0a6c6c1e7068d) (w 0x27743204d8f859e 0x27762d789648c83 0x2c1a6c8ca070c21 0x34a42b54b07879a)))) (q (q (q (w 0x36562e786809b27 0x278a6cbc5c712e1 0x16ac2f84d998b9e 0x1a7c3aa85069b37) (w 0x367e1e6840c9b3b 0x10426d0c44d13c5 0x67c17e4da3871a 0x369e2e68cd49b4b)) (q (w 0xd126d4c5cb0a75 0x7b41a34dab8572 0x36ae4c98daa9b5b 0x36be2e285c70a19) (w 0xd1a6d8c5030fe9 0x1844f24db3841e 0x36de1ff85be9b6b 0x36e633b867503ea))) (q (q (w 0x369a6ddc2d71b1e 0x17344514da783ea 0x2c4e30d8b129147 0x184a6dec32506fd) (w 0x19da6dfccd701ca 0xb5c6dbc6751b6e 0x36ee6dd837a9b83 0x370e24b8a870211)) (q (w 0x8ea6e2c1951981 0x17a42124dc78146 0x9026e4c3fd0776 0x19fc6e5c027005a) (w 0xbec17b8cf91b9b 0x374648b84f49b9f 0x374e2388b5f07f6 0x197c6eac3bf1571)))))) (q (q (q (q (q (w 0x2ae43304dd78cba 0x375c322846d070e 0x10a41c2842a9573 0x10ae1c484268853) (w 0xb4c52d80630689 0x84c10b823c9bb3 0x17c0ff4ddb8cfe 0x5dc6c08ddd8482)) (q (w 0x17626efc1c3037e 0x18242874de18a82 0xafc0668b829bc7 0x37962d586789707) (w 0x13d24edc5c713b5 0x374c33c4de787f6 0x171c2f84dd38cea 0x19409c4de98aa2))) (q (q (w 0x17dc2e3856a8273 0x18ec33a4deb8be6 0x37be19283789bdb 0x19d26f8c48b05f5) (w 0x273c2ba4df38b56 0x37de0ed8df58f52 0x19ca6fcc3250cb9 0xf3425e4dfb8c76)) (q (w 0x37fe211838a9bfb 0xe92395c72b0a31 0x380622b8b63000e 0x2a2634285991511) (w 0x21f2701c1db0ae9 0x33ba702c3bf0766 0x72c17d4cef89fa 0x382647382289c0f)))) (q (q (q (w 0x155c5ce82ed0cc1 0x383648787489c17 0x20a707c0650281 0x314060816700b2) (w 0x21121dbc385076e 0x23bc40a4e119292 0x384e18f82f691df 0x222e281888b086d)) (q (w 0x198270ac4a9101d 0x12a44214e17863e 0x386e18e837e9c33 0x182c70ec0e70575) (w 0x17343404e1f85a6 0x388e21686189c43 0x2152712ce191045 0xb4c17b4e27879a))) (q (q (w 0x25662e789589c53 0x38ae340823306f1 0x38b624a83b51519 0xde2717c92306f1) (w 0x17c11e4e3184c6 0xbdc06f82ba9c67 0x7dc4684e3585f6 0x38ce719824091a3)) (q (w 0x19e402b84030101 0x30e271bc15102ae 0x19844c1865d08da 0x71c0e082409873) (w 0x38ee2af89829c73 0x38f624a83b50cc1 0x3892154c2a90689 0x5f271fc49f0cc2))))) (q (q (q (q (w 0x390e2868e41832e 0xd141a381f319f1 0x391e13b817c9c8b 0x3dc3f74e4984fa) (w 0x1cd610b87348fdf 0x35b2243c487161d 0x13f442f4b0f81ca 0x2e1e2e28b8690bf)) (q (w 0x2b4a49bc5cd126d 0x12a44114ad38b8e 0x317e2e38c5e9adb 0x25425f1c68717c5) (w 0x1a144f349518b8e 0x1c2e341870a93cf 0x337a4efc68513bd 0x17146cd4cdf8b9e))) (q (q (w 0x36960838da49b37 0x32c25dfc3b9177d 0x19fc6cc4cb18d06 0x35be0bd8d6e9b33) (w 0x38f2468c5cd11a1 0x5ec6dd4e3d8962 0x35362e68d4c9b77 0x38ea703c1c11c0d)) (q (w 0x1a244494e3b82ee 0x28be3418a2e9127 0x32ca4c5c6871315 0x140554cb38d0e) (w 0x1c08740a98152 0x1a142d040ab821a 0x43e1598dbe821b 0x2e8a2d0c68711b9)))) (q (q (q (w 0x1a1c5a848dd8b96 0x2b763438adc96a3 0x16fa454c6851151 0xb5c1bc4ba38426) (w 0x392e4bd83789b7f 0x393657c86470c21 0x2f3a5adc02716b5 0xd844c54e4f833e)) (q (w 0x196632c85f09317 0xde2728c5030a35 0x84c0ff4e538632 0x5f272ac23d1c66) (w 0xe142e04e579ca6 0x14761c9851c8b83 0x21472cc17f0481 0x39761f983dc9cb7))) (q (q (w 0x278a72fce550be1 0x1c0d54e61885a 0xe9424d42bb8576 0x6840c989649cc7) (w 0x9c17d4e658b92 0x39a659485fe9ccf 0x375a2b5c5c10ad5 0x7a400545c18342)) (q (w 0x39b62e082fa9cd7 0x39be29a8b9d0ad9 0x39c6426854110b9 0x163c2c6806703f5) (w 0x22e04580b49ce7 0xbe273ac41b0f7d 0x170a73bc65d05a6 0x214a73cc58f1a9e))))))))) (q (q (q (q (q (q (q (q (w 0x14f273dc8470a82 0x31cc4114d7b9af6 0x15e2639c841105a 0x11a424b4e7d879a) (w 0x3a0606e813a9cff 0x5a21e1c3c30085 0xbb41a14e83828e 0x3a1e13b8bca9d0b)) (q (w 0xd12744c0dd0689 0x5ec4b78e8b95c2 0x3a3e13e89d49d1b 0x379e2f986351bcd) (w 0x15e2748c2af1aed 0x16e433c47678ece 0x39340cd850c9d27 0x16e43208c2a9d2b))) (q (q (w 0x3a5e10983428c83 0x2f1a47ac41f11e9 0x8ea74ccc31037a 0x3a6e02e8e859d0a) (w 0x191274ec2a302f9 0x187442b4e9f88d2 0x8b41bc4ea190b6 0x2faa752c96f1d47)) (q (w 0x1b2c3864207840e 0x2fae13483788e1b 0x19409d4ea7864a 0x2a6a754cce1068e) (w 0x15043264eab8a06 0x7d42e68d689d5b 0x3ac613781689d5f 0x2a1a759c4490c1d)))) (q (q (q (w 0x4cc2694eb58892 0x330e2e48cc29d6f 0x164275cc2a30681 0x9ec74e49f993f2) (w 0x4b41a04ebb84ea 0x3afe06e83489d7b 0xabc5e3802d05f1 0x66474e82f89d83)) (q (w 0x5ec6e04ec3805a 0x1c3c58786769b83 0x12741d989ea9d8b 0x22b46b74ec7892e) (w 0x17ac33a4ec983de 0x3b3626384529d97 0x36dc6b88c710c85 0x281c1cf853a98e3))) (q (q (w 0x13247544ecf8a1a 0x18e4235865e9da3 0x399e0148e669da7 0x3b561dd83b90cc1) (w 0x191615782a30c89 0x3ae276bc19f0485 0x124c0854eb9825e 0xab41a14ed9805e)) (q (w 0x3b762e685949db7 0x3b7e45185cd1365 0x3b8663882171ae1 0x3b8e73c82170b1d) (w 0xbe22b5c56b1305 0x68417b4ee5820a 0xbec0cd8e9c9dcf 0x66c6bd4ee985f2))))) (q (q (q (q (w 0x3bb6245810a9dd7 0x1c2e341879f0e15 0x1e7e25d8b130cd9 0x22c444287470f3a) (w 0x326e64d8e169627 0x32643304eef8abe 0x3e44434ef18cba 0xb9a443c30b0952)) (q (w 0x2e40534ef3852e 0x16bc2dc85ed06fa 0x17d400485f107fa 0xc9c0d3810904ee) (w 0x6fc178802d02fa 0x1984557853b05ae 0x15442e3848b0926 0x363c6c0817c8bdb))) (q (q (w 0x3bde190817c9deb 0x1cbc2084ef98636 0x19c4f24efb9162 0xc9c32f4efd80c6) (w 0x3c0604788a09dff 0x5f2781c1e719c1 0xa9417b4f05863a 0x3c1e08d87d4854b)) (q (w 0x1972784c1611172 0x3c2e1bc86750bd6 0x892786c5511799 0x3c2a3bfc6010efe) (w 0xde413b8a8b17fe 0x2ffe48788ba9517 0x3c2e300897f0d7d 0x20b2787c62f0cb9)))) (q (q (q (w 0x4a47834f11879a 0xc8c2dc817c9e0f 0xb92789ca8b064a 0x27460c48e0313a2) (w 0x274278ac3cd1459 0x2f324e8c2970a06 0x11743ae4f178b8e 0xeb40dd854f07d2)) (q (w 0x147c2bc86050c02 0x76c4e882250a36 0x271c3ac88f70a06 0xb9437c899f0dfa) (w 0x26d23aec189052e 0x2cac54549d18b8a 0x3c6e2a88f169e33 0x2a2c2f886551855))) (q (q (w 0x3c767898f1904ee 0x3c7678e85c90fcd 0x27c5df828d1ac5 0x59c0a38427068a) (w 0x308418f82ff09ea 0x19fc43486391e3a 0x19542fb83fb0be2 0x3c6413b8a8b0cea)) (q (w 0x108c48b4d639e26 0x19542fb886902d2 0x9dc7898a8b0cea 0x358e6b184ed1e32) (w 0x1a844038d1505d1 0x1afc14b82990522 0x20d278fc163147e 0x3c7c428880d1e2a)))))) (q (q (q (q (q (w 0x80402387f301ea 0x27c276814b0436 0x874610820302d2 0x108c6e8404789b2) (w 0xfec1be804702ce 0x17c46cd85f70b8e 0xbfc33a86550c72 0x3c6413b8a8b063e)) (q (w 0x11e6b18f1d1e26 0x8063f581db0fed 0x11e78980470cf1 0x55c0a880570101) (w 0xa40ff823e8103 0x4743e7480d800a 0x203640681ac90a3 0x1fba400c0f71001))) (q (q (w 0x22d445c47ef81ea 0x6243734a8b844e 0x374607a808d1ac7 0x1032789c7b9100e) (w 0x15da78cc22711ce 0x2a2a78ec597078e 0x348433e4f1f811a 0x1fec0c4884a9a43)) (q (w 0x2ffe5ff867c9e43 0x14d2791c1db1e3d 0x112467b4f258b8e 0xefc42f4cf789fa) (w 0xee442f4f27876a 0x148c7164f298762 0xe2c6298a1b10be 0x13444f689e51e4e)))) (q (q (q (w 0x10da795c44909fa 0x27c2084f2d8d0a 0x3cc608d8c169e5f 0x230428d861b1419) (w 0x21ec35087950c9a 0x3cce1558b7e941b 0xdc26c5c1ef1b15 0x1440f14f3584a2)) (q (w 0x170a0f1c3370672 0x18ec4a74f378806 0x18dc4204f3991de 0x3ce44584f3b908a) (w 0x3764744800a9e7b 0xb5c17b82f9005a 0x18cc4204f3f85a6 0x3d0e04f86e69e83))) (q (q (w 0x3cf41bc8f45848a 0x3bc17b817f0fce 0x3cf616b82d305f2 0x3bc7a3c09f02c5) (w 0xb5c1698f4985f2 0x3cf63f38f3d1236 0x1fcc79c891f0e39 0x7444da883c9e97)) (q (w 0x180411388bb0a02 0x1b044b6899f11ee 0x9140b1896b0d7a 0x210414b8f4b06f2) (w 0x186c33f86370c76 0x3cf43f987e705ae 0x20ec2808f0c936b 0x3d0c14b81890c02))))) (q (q (q (q (w 0x18cc41f82451082 0x23bc708868506f2 0xb5c30d81790cfe 0x1af44cf8f3d0fe6) (w 0x27c4da88451e8e 0x27c0b049b58fce 0x3d3e6ae87e69e9b 0x32927a8cf3d0fe6)) (q (w 0x20143608a5b11ee 0x1f9c04f89b502c6 0x3d4416b8379048a 0x26d679e87f301ea) (w 0x1532652c2971e81 0x247c327864d075e 0x154461c454d9086 0x1d7c2a6863b1bd2))) (q (q (w 0x62434f883f1076 0x9140d8824704a2 0x5ec33f82270456 0x1f9c16b861b057a) (w 0x21ec33e890f102a 0x1fcc4da8f390f56 0x329448f454d9e7a 0x193e3f982e905d6)) (q (w 0x14147a586011e81 0x1a7c34d8755052a 0x7640ed81d302ea 0x1eac4bf861b057a) (w 0x193c0c481870302 0x1fcc79c867d0e02 0x210414b8adc83b3 0x329631d8633108a)))) (q (q (q (w 0x247c779874d1e75 0x7642a68223194a 0x19f438d87010c9e 0x205479e87f30fce) (w 0xdca0ecc9b51e72 0x1c6c38082e90446 0x1f9c48f867d0a9a 0x3ce440a8f3d0fe6)) (q (w 0x201452d81d1136a 0x24c34d464f83b2 0xdb41af81750e9b 0xa640c081870446) (w 0x1c0438d871d05d2 0x168c2ec436d8cfa 0x1d5441f853f0d3e 0x14042828f0d0a6a))) (q (q (w 0x62416e883b0c02 0x5e433f822502fe 0x243c3f987e7057a 0x25fc21b89730cfa) (w 0xfc42d245058f56 0x1a7c336866b0ee2 0x1414123825106d6 0x15343ce836d0606)) (q (w 0x18cc4228841110a 0x7f42b7864f0c76 0x20146ec8a5b03a2 0x186c15e817b03b2) (w 0x205479e87f30fce 0x1f5a0ecc9b51e72 0x3d40ec436d9482 0x34720eccf3d0fe6))))))) (q (q (q (q (q (q (w 0x13b433b4505886a 0x1fa43da881a8a9b 0x16960e182848b47 0xa12327c5991c05) (w 0xa1606180bf038a 0x8f23aac3071619 0x22b23b8c34305da 0xabc30947b583da)) (q (w 0xc1447c8ad88fd3 0x290606f8496936b 0x2b9a4fbc17b13ed 0x12f256cc6850836) (w 0x5fc7374c7798ee 0x34760ca8240994b 0x3c36094808d02c1 0x15da448c8910c99))) (q (q (w 0x31143c64f3b83a2 0x994135817c9e7b 0xb2479e86289e97 0x31a630d8c688c53) (w 0x38d27a8c3db0b29 0x540c84f538bf2 0x63a7aac225044e 0x38e4737418f8032)) (q (w 0x7cc1a14f578a6a 0x4b6096800a9eb3 0x15d27adc1f7047d 0x4943474f5d938e) (w 0x3d862a8865c9ebf 0x25aa3b7c6c90edd 0x84c4c14f6381de 0x3d747964f659bd2)))) (q (q (q (w 0x99c0be4f678b32 0x2c227b5c26d1ed3 0x4a43824f6d893e 0x3dc612e8d549edf) (w 0x3dce30c8af908a5 0xdf27bac1bd0359 0x7445124f7784e2 0x246449f879e944b)) (q (w 0x3de66ee8cde8f3f 0x197a7bdc8ed02c9 0x1a3a7bec6330646 0x9bc5c24f7f81fe) (w 0x3e0e16789389f03 0x2d7a7c2c5551b35 0x3e1e2dc867916e6 0x5325b4cb690c25))) (q (q (w 0x2dcc48b4f89842a 0x3e360148cda9f17 0x3e3e3888865182d 0x18b27c8c3310e39) (w 0x84c33c462d88ba 0x3e5631786769f27 0x2c327cbc2970e09 0x366c6ef4f99848a)) (q (w 0x3ab27cdc1cb0b92 0x246c7984f9d8d12 0x3e8607f81629f3f 0x153a7d1c5011c05) (w 0x3e9628d851f075a 0x17cc4b883ff0715 0x31e06385f69f4f 0x3ea6115815905d5))))) (q (q (q (q (w 0x2e6e7018b9b0cd5 0x17627afc1211ebd 0x3d7c34b4fab8b32 0xd5c0c381811f5b) (w 0x2a1419b83551f52 0x19f43538701121e 0xd5e07d8f7e86ab 0xdea284c5090a35)) (q (w 0x76c4ec4f7f8646 0x1804316860493b3 0x3ebe28589c28c5b 0x3ec62e38a3513b5) (w 0x1d327d9c9170ced 0x39c15a474d8132 0x141c3a687529f6b 0x3ee631a86769f6f))) (q (q (w 0x16ac7ddc5c50be5 0x301e60386009f7b 0x5927d3c46b1f4d 0x18840ba4fbf9166) (w 0x56e04f815a9f83 0x3f0e6d485110a71 0x2af27e2c8b5044d 0x85c2c84fc7879a)) (q (w 0x16ec5e94fc9841e 0x37fa5e9c5f30bea 0x3f2e5e98dff8842 0x5f27e6c1db066d) (w 0x31227e7c27f04f2 0x3f4619d833701a2 0xbdc7198dcb19f1 0x3d9a7e9c1a11a0a)))) (q (q (q (w 0xb4c55c4fd58a06 0x2ce419c4fd79bae 0x1c44432870310e6 0x3e6a59cc12906e2) (w 0xb5c33a4f9b84da 0x373e7198dce9fb3 0x17cc7edcb731ba5 0x3f7e5c38b489fbb)) (q (w 0x24a478783bf186d 0x3e541df8b5e986f 0x197a7f0c9291e1e 0x2f9431d8569077e) (w 0x2a9e0e58aa69fc7 0x142c7f2c2a716fd 0x1944230862a9fcf 0x2d842d444618c9a))) (q (q (w 0x154c21185f48c57 0x3fa612887a496c3 0x15e27f5c63b1b6d 0x3e927f6c7a9139e) (w 0x14627f7c69f0ebe 0x27c45c4ff18722 0x332e15f8cca9fe7 0x37827fac8b31fe5)) (q (w 0x1dee34585410ef6 0x38d24e6c3cd1399 0x3bc17d4ff78326 0x2eca7fcc16302fe) (w 0x3f227fdc6390afa 0x30e42f8406180c2 0x1ab634a86ac9873 0xc7c2a882711525)))))) (q (q (q (q (q (w 0xa8657582a09ffb 0x373a575ccb702e9 0x7cc5d74fff833e 0x1a5435b812a975f) (w 0x58c45a822a8257 0x32ea800c1d10d6f 0x84c1a350038d36 0x88c12087e6a00b)) (q (w 0x88e122808502fe 0xdca803c0d10541 0x2a5a804c30304b2 0xd9a482c103120a) (w 0x16d42c843678e1a 0x26b61c989ac8e1b 0x1a5a805c55f1871 0x36343f3500d8602))) (q (q (w 0x25404d812aa01f 0x182c30689888257 0x31b6636865ea023 0x1f9a809c1ef0e19) (w 0x9f480550159ab6 0x405e6d98378a017 0x14ea6eccdd902f9 0x51c1a250198ab2)) (q (w 0x40762388644a037 0x12ca80fc685107d 0x197c32e846b077e 0x408e2b1838aa043) (w 0x79c812c265047d 0x40a604f8226a04f 0x3522654c3051951 0x3dc7a3502b83de)))) (q (q (q (w 0x9ac0c98240a05b 0x64c54e8240a05f 0x40ce50f817ca063 0xd0a81acf3f0ce9) (w 0x13141a24e8b9d16 0x9fc2f850378cf2 0x1b8281cc67f0abe 0x2f4a81dc24f0122)) (q (w 0x30ac10786391fb6 0x40f633f9005068e 0x1eda81fc4c51d25 0xdbc12787c9060e) (w 0x16140fe504186e2 0x1c3c80284d500ce 0x4cc33b83450cf2 0x17d2821ccbd09da))) (q (q (w 0x16145c050458ac2 0xf6c2c8458580ce 0xabc8028d709703 0x411e0bb834502fa) (w 0x41263ee836110b5 0x412e3ee811d1065 0x19e2826c68f0ed9 0x12627c5c67f1f16)) (q (w 0x339c17d504f9b46 0x41463628ce299cf 0x354a829c2ff0cc1 0x339a704c1891c12) (w 0x339e4b5867d01de 0xa0a82ac28d0e09 0x66c71a4283838e 0x41660ed8a6ea0af))))) (q (q (q (q (w 0xbea646c5b71919 0x89a82dc17f05fe 0x416c1b9505d8666 0x1544330505b8452) (w 0x4186091899aa0bf 0x197a831ce9702f9 0xaac7454b6796ce 0x419e74e8a92a0cb)) (q (w 0x4ea834c12f0259 0x4122835c005000e 0xd12824c36f115e 0x8440a6506d9d3a) (w 0xb4c0be506f868e 0x140038140a0e3 0x41d609487eaa0e7 0x19fc2f982830bdd))) (q (q (w 0x41de2788d3c8507 0x198449481c11c69 0x253633f894ca0f3 0x41ee34582510ea9) (w 0x41f64978adb0015 0x3fa261ec67f1879 0x142c7754fe98d1a 0x191432f4eeb8cfe)) (q (w 0x16cc1ee8590a0ff 0x13f433f907703de 0x420e2c18342a103 0x19fc0e581bf0a69) (w 0x421e788883ca10b 0x348266ac67f19a9 0x2ca425d508982fe 0x18cc32f508b897a)))) (q (q (q (w 0x14760c4851ca11b 0x375a847c2ab0689 0x39c46c50919bc6 0x1842849c60f0c22) (w 0x19d27dac60f1f6a 0xbaa84ac3430c12 0x18cc32e5097851a 0x425e84b8342a133)) (q (w 0x19e284dca831a9d 0x76c55a44c38986 0x76c3b38abc956b 0x49c1e984be8ecf) (w 0x4276158800a87a7 0x5f284fc8f10cd1 0x428e0e390a1841e 0x5f2852c1891ca1))) (q (q (w 0x42a663890a784fa 0x320a855c11b02c1 0x3ab44074c83879a 0x36da856c8071016) (w 0x418c81b50af82f6 0x39d404888a8a0c7 0x5ec14350b18f7e 0x346c40550b382f2)) (q (w 0x23dc64b88ba9a37 0x14fc2ed50b58d82 0x5ec31b8db68bb7 0xd14497813aa16f) (w 0x19fc6018aa4a173 0x42ee0468ce69807 0x66c2ac8f0f1c69 0x42fe08d8a66a17b)))))))) (q (q (q (q (q (q (q (w 0x5a2860c5ab18bd 0x430e1bd83790502 0x3e2a862d0b52059 0x3fcc4194f8b8b72) (w 0x43260a38678a18f 0x339a7fccff90451 0xde41228ce7813e 0x433618d8c7aa197)) (q (w 0x2de26f3cde70cf1 0x2a4a5bcccab0426 0x32ae55482a70a16 0xbe40bf80ef1e85) (w 0x57a867c2d305ee 0x5f2868c7490d8a 0xe408950d384ea 0x44e18e88e48073))) (q (q (w 0x23960b087431bf9 0x11cc07650d58232 0xdda0a9c14d02a6 0x2daa1bbc16704ea) (w 0x32fc3cc4b6b82ce 0x32fc2b184b28f33 0x240286bcf0f1252 0x5ec32050d9811a)) (q (w 0x17142d58e728c83 0x437675d8a92a1b7 0xbec24e803113c5 0x2314236885ea1bf) (w 0x11246bb86130a56 0xe242388a3c9aef 0x9ec0b448c5918a 0x3e261ba8f88a1c3)))) (q (q (q (w 0x20e2871c3191e09 0x13ca872c8110252 0x59c63350e787f6 0x5e474a8a9e98cf) (w 0x3a44296850c9d2b 0xabc17c84f9063e 0x43ae0778d5aa1d3 0x43b618f8e771935)) (q (w 0x43be42d8a2f10ad 0x2f3c17e80e719dd 0x33be5e782fd01c6 0x43c640881db10a9) (w 0x419a82bc17920ad 0x3a32879c31f1d0e 0xefc5ed4e8d8546 0xa8c64d8569070e))) (q (q (w 0x3bba5edc31f1526 0xbea777c31d02f2 0x232c6e950f5a1d6 0x5f42dc82770bee) (w 0x11c6c98daf1fca 0x41aa465c6810b8e 0x12d26c9c147098e 0x12741d9852b16fa)) (q (w 0x46444f50f7892e 0x325664a8db6a1f3 0x18bc49484870c1d 0x125c5c5849ca1f7) (w 0x2a4c0de83789717 0x39fc32150fd85ee 0x1b147a649c19382 0xc74760800a9cff))))) (q (q (q (q (w 0x3f94515817d140a 0x18c2e88c0b0b12 0x281645682af068a 0x19e41be8d930015) (w 0x270476386769b27 0x3d3613d90dc9383 0xbe417d81bd1d39 0x15544c150dd86f2)) (q (w 0x44060bb827d21ff 0x440e605850d1d21 0x83c10980e51b25 0x1ed44568a2b068a) (w 0x123450b4d93855e 0x76c844448d805e 0x422610b8286942f 0x1e744e7828d1735))) (q (q (w 0x2e6e44287a913b2 0x1f3c882c11d1005 0x44262a88e16a20f 0x25e635e88eb12f1) (w 0x38d2885d0b31795 0xaec71a510d9572 0x3a846a142bb9526 0x3502887c857109e)) (q (w 0x21cc3ea4d418c3a 0x166453e511194ba 0x3a342968e4ca227 0x2aac1578bc70d02) (w 0x66c0e385348a5b 0x445e4698226a22b 0x419a88cc1f90015 0x27c88b50679a4e)))) (q (q (q (w 0x44764ef8832a237 0x1f6a88fc61d1125 0x32fa4e6c7d5139a 0x112475a8b8b158a) (w 0x30c1de8042958b 0x7341e140c3817a 0xef610c8f36839b 0x29aa1e1c21d0b45)) (q (w 0x4bc6d645a38b8e 0x2de62e58b7894d7 0x2d8265fc27b21a5 0x1a347b84b618b8e) (w 0x3ad633f90309b5b 0x300a79bc67f1ffd 0x11c3204c038ab2 0x39de18d8e769ee3))) (q (q (w 0x22ba744c0df1d11 0x281c77a48af8d1a 0x3f4e2e78fd29deb 0x37827fec55f1ff9) (w 0x19fc6e74de18d12 0x3ffe0bd90469b9f 0x3bba818ca6b2101 0xec41db4eef808e)) (q (w 0x411e1909078876f 0x326a83cc3212179 0x3b441a34c9b863e 0x402e023900a9da3) (w 0x411a4fdc3b913f5 0x5e483c504782f2 0x3a9618c8ea4a0f3 0x2b9a3aac68b0ea9)))))) (q (q (q (q (q (w 0x9e47e54ae78d0a 0x42064b7817c9f97 0x2122215c3870855 0x2f0a85ec859221e) (w 0x21bc22a84670712 0x434e109817c9787 0x448633a82d31525 0x394a891c61b1b6d)) (q (w 0x83c0fe5125a166 0x386e13d8e1aa24f 0x3b1a894c31906f5 0x3c1486e512b961e) (w 0x112456289e2a25b 0x5dc4658640958b 0x44be54a8e8d225a 0x3c1417c8e1d21bd))) (q (q (w 0xbe42f18d249c3b 0x3dc470e83191ca6 0x20f2692d12f0d02 0xc5c47a512f8b32) (w 0x17642ef86270c4a 0x2e6a328c64b0ca2 0x2bca47ac3590b32 0x22ea579c82d1e22)) (q (w 0x1b148164b9b8122 0x2012898c8230cfa 0xbe40b082af0236 0x25ac45880ef1236) (w 0x84c85489d4a267 0x27566b8834721a6 0x42a641e8aab1075 0x378289ac0f714b9)))) (q (q (q (w 0x44de2cc87798ef2 0x3af289cc4a91111 0x28bc7384ebd855a 0x25d4385513b9532) (w 0x44f64218841108a 0x1f8c89fc08d19c5 0x20e23f1c7cb1072 0x326a3cdc8110f36)) (q (w 0x420264dc179038e 0x35c477085b321a6 0x42c6858883ca283 0x15dc7aa83e50705) (w 0xe0e2cc81db13ce 0x152c2a085490c4a 0x1dd454c88891ce2 0x23dc3d489cf110a))) (q (q (w 0x231c6ce4549886e 0x18962cc864f1192 0x22a2463c41b1aa5 0x14b474c48a98836) (w 0x35b44368a988a5b 0x39c604f840e9b3b 0xdf27aac21d0ba1 0x450e89488ad2142)) (q (w 0x45163ec811f105d 0x44c41bc82690fcd 0x1ddc4405147863a 0x2bcc41d47779bc2) (w 0x2bce4118841107a 0x45260c985cd1269 0x1dda8a5c2ad0015 0x20f441d85990c3a))))) (q (q (q (q (w 0x9144228841107e 0x43ba3bbc8431c4a 0x389417f88412276 0x1dde3bb83791086) (w 0x43be4228a2f1081 0x5a289dce2505fe 0x4dc099800b0146 0x79c7818e85068e)) (q (w 0x44ee89d8842a29b 0x6848a7c5cf1cdd 0x451c288877722a3 0x42023bbd1310fce) (w 0x447c41d508183ea 0x447e4228841107e 0x44c43f38e210eed 0x31960018c648eef))) (q (q (w 0x1f9a85fc0f7217d 0x3f4c3f351479c42 0x15ae2b58964a2a7 0x44c48aacd030fcd) (w 0x5f23bbc77722af 0x98c1349159a252 0x457689887e6a2b7 0x2f1a8afcd950fcd)) (q (w 0x281c7488e4d1d4a 0x458634082af0fce 0xbfc4218d9d107d 0x208c85f87d6a2c7) (w 0x107e20f8722a17f 0x2a2285fd0bf1009 0x20f43288b450162 0x42fc0b388230f7e)))) (q (q (q (w 0x1e443ba8541108a 0x20ec4218e25110a 0x45843f38e21107e 0x1f9c6ca87772262) (w 0x456c1be4651a262 0x194689887e70ca2 0x3a442e48e951525 0x2a542868681055e)) (q (w 0x19468ab86508eef 0x44de42291371079 0x91441f883b1086 0x21146a0883ca2af) (w 0x22426a0c841107e 0x456e422861d10da 0x224c44281111129 0x211430e886d1ab6))) (q (q (w 0x210441f883b1086 0x20fc8ad8842a2c3 0x45843f3515b9082 0x14347468e4ca2c3) (w 0x14b41bc5165855e 0x45848b28c0b21c6 0x8b45fc83408a5b 0xa8c17c82f701de)) (q (w 0x64c0be43419246 0xd061a08378a2c3 0x14b28b2c0ef17f1 0xbfc8ad43418682) (w 0x39321a0c34122cf 0xabc5e3823712de 0x14341a08e910d02 0xaea1a0c52d1c42))))))) (q (q (q (q (q (q (w 0xde2296ce35037a 0x37828abd16722ae 0x211441e8599192e 0x20fc41d88850eea) (w 0x12ac0b88382a2d3 0x211c2a48625095a 0x273c89b884d100e 0x1ea448787750f3a)) (q (w 0x248c3f3867d110a 0x455c2fc834105b6 0x45a4122831905fe 0xe0e20e841e82e3) (w 0x5d21a0c3411009 0x2c445c43838706 0x2c60b3882d0f7e 0x2c44ba8caf0fad))) (q (q (w 0x3acc1be8a890b32 0x1e742ec864d0c36 0x22144b986c50f22 0x16641a08f2d0cfa) (w 0xbfc8ab850d0ca2 0x20f42a0817122d2 0x1f9a058c83b108a 0x2c441f41719736)) (q (w 0x4446ad40b19086 0x38843f3911f22b6 0x27c89941118162 0x44471087e70fae) (w 0x10768b383418162 0x8fa20fc3c71b45 0x60c284454983d6 0x1c94391869f0ea6)))) (q (q (q (w 0x1e44086864d0c4e 0x12b425589730eb2 0x26441018f2d110a 0x43641d817d10da) (w 0x1d0419c8b15193d 0x111454641838e06 0xbfc2b7810c8a13 0xd042fc831d0632)) (q (w 0x2c420e8e210fce 0x3fda1a0c845107e 0x42ec3df441d82f2 0xdec0b3883f10c2) (w 0x43441f46258fce 0x189417f8319063a 0x1f9c2fc83410ade 0x211405881111c42))) (q (q (w 0x432c3f340b19086 0x35041b1869e821b 0x1dd43ce87251192 0x221425684ab09c2) (w 0x187451782032226 0x1f5c420817d0b32 0x46456b4111907a 0xc6417f81108683)) (q (w 0x4343f38845063a 0x44641f80b11556 0x173c18e91151fa5 0x2aac288811122a2) (w 0x94c45441118162 0x138618e905686c7 0x4140be87b50015 0x43a474a8e8d020e))))) (q (q (q (q (w 0x2aac34082af0b9e 0x201447a883c8c4b 0x1d4e3f38aab0fae 0xce23dac449099d) (w 0x1d4a454c3590236 0x194405881110c4a 0x1272088c845107e 0x2314177860f0a56)) (q (w 0x442312c4491aee 0x2e22088c0b11b2a 0x2b62312caab0c4a 0x20f441f87bf10c2) (w 0x23160b388450ea7 0x20f441f8ad90f7d 0x23d45a087ca91eb 0x83c75e81530232))) (q (q (w 0xc7418c8287042a 0x23141bd837d048a 0x319c0be41539556 0xdec18c831d02a6) (w 0x4440588aab118a 0x218455590b082a7 0x59c4028845107e 0x54c3f381110162)) (q (w 0x1f2c1298bfe850f 0x20fc3a988551022 0x2aac0a987e7013e 0x13848ac47538162) (w 0x319c0a980b1050e 0x20123a9c1110ea6 0x2a2c41c48c5a162 0x20fa47ac81121e2)))) (q (q (q (w 0xdfc1228845118a 0xe2a1bfc7e71556 0x2aac4624a899726 0xdf256cc7e70162) (w 0x2b6656c8b15848a 0x2b643e5825311e9 0x19441bf8625013e 0x23d63f380b11556)) (q (w 0x20cc1be82451e45 0x23d4405884f0f8a 0x2aac3f3837f0c4a 0x45621bfc6510162) (w 0x1d4c1bf8e1b18ce 0x4460888153050e 0x54e18e82691fa5 0x289a143cf011059))) (q (q (w 0x3654088437f9c66 0x2341b140b18162 0x2c605888428223 0x28bc24f90eb092d) (w 0x10b41468f4905fe 0x246c4cf85ff0c02 0x22c43d4861d0a06 0x1f9c41d8841107a)) (q (w 0x2c43288a95108a 0x189654a883c86c7 0x2c457f83631085 0x47c67e882c86c7) (w 0x76c4ec8a6f051a 0x21143eb883d06b2 0x1d4e3f3850d100a 0x200c3e7913f0f71)))))) (q (q (q (q (q (w 0x194454a875291eb 0x1d4e1b180b10eee 0x4644ecccf71059 0x246c07781611e1a) (w 0x1efc04688b112d6 0x1f9c3a98167100a 0x2c432883630eee 0x44c434915886c7)) (q (w 0x6421b1c0b106c6 0x1b1c45f86d50002 0x82c16081b10003 0x22ec55a833b0456) (w 0x1b0447588f703b6 0xd8a328c1290d7a 0x2c468180b115fe 0xd8e18e841c8163))) (q (q (w 0xd0c1778ec51381 0x5dc1bc85bd21a6 0x27546388d711dc2 0x2ec400546c79d1a) (w 0x41c0828f4d02d2 0x1b1c6b7837521ba 0x3c1236ac0b122ba 0x35bc36a83791ca6)) (q (w 0x1b56058915d0d8e 0x44a41bd831d2281 0x1b5605886d506fa 0x1a023a9cd9303f9) (w 0x1b5605886d5140a 0x19040be831920cd 0x18c3a947779d1e 0xabc456850d068a)))) (q (q (q (w 0x2c436a8777152a 0x3b84118896e8dab 0x3a948b282f48ea7 0x3a74770834506ea) (w 0x2c436a826904c6 0x38948a68af285eb 0x5f48698e85010a 0xde4729831d1ae2)) (q (w 0xbd636a80b105ea 0x35bc84082692291 0xbbc76289e08eef 0x275486983431d0a) (w 0xde4729831d1ae2 0x1d4e3bb86810ea6 0xbd41be91291dc1 0x2c436a87770ea6))) (q (q (w 0x9c46c48e5685eb 0x2a7c0be47539d1e 0x14345bf823703ce 0x388434082af115a) (w 0x2c436a875305ea 0x1b560ed8a8485eb 0x20f445d82751389 0x1d4e122880502fa)) (q (w 0x1f9c122837519cd 0x394c8758e1c8eef 0x44c46098d6f0eee 0x1dde05882f50fce) (w 0x1ddc8948f0506f5 0x1dde0588c131ade 0x2ad24e0cb271525 0x3bc56249d5851a))))) (q (q (q (q (w 0x1b147f98163105a 0x1bb430d864d0f2e 0x210c0be886d013e 0xc6418e8805107e) (w 0x44c4609810d05fe 0x1ddc34082f50fce 0x30546f0410d8162 0x1e5e6ee823c8eef)) (q (w 0x27861198e291b6d 0x177c30f859d0705 0x21b44498de1062e 0x210c41e8d9d0f7e) (w 0x10dc4b988411076 0xde4122883f1c4a 0x38c420e817d057a 0xde218bc2f5021a))) (q (q (w 0x43418b838384de 0xc5e0868e2122c6 0x210c6ce82ff1c5d 0x388441f850d1fca) (w 0xc5e08680b1062e 0x5f44c882ff1c61 0x27843404a9f9076 0x2a7c18c817b1ca6)) (q (w 0x43417a83631086 0x434710883f0162 0x2b1618e8bea93c3 0x14347f28843153e) (w 0x2c40868e2113c2 0x44a44a949e1907e 0x2a7e0778ad492a7 0x20b408c84ed0515)))) (q (q (q (w 0x29744398a670fae 0x14641c6849b01de 0x246c4e7899f0f2a 0x140c45887a90f56) (w 0x20ec41e886d1082 0x38844f0849f100a 0xbd4058810d062e 0x18144fa851e8517)) (q (w 0x125c24d842d071a 0x3c4420a840a93eb 0x1a3c224838d124e 0x3cc04a84970936) (w 0x29740b080ef01e2 0x3bc4ec440b8236 0x2d0456a81190252 0x102c3eb81670f7e))) (q (q (w 0x246c39784ab095a 0x3884402883d1162 0xbd41458843093e 0x254c4f0810d062e) (w 0x436086821d107e 0x43ac6928e8f1195 0x1f9c08680b12262 0xbd67a387e68517)) (q (w 0x4360868d030515 0x2c455586c722b9 0x181c24e428b821a 0x45746c9852b144e) (w 0xd1403181fd1b0a 0x1a0414582af115a 0xa2e058810d1556 0x3bc416817f19dd)))))))))) (q (q (q (q (q (q (q (w 0x27c6ad88b90456 0x22c433e891b121e 0xc5e3f3880503b6 0x102e04f86511fe5) (w 0xcec19e83530001 0x9240b387d70236 0x23dc113824d10c2 0x1adc35e86c111d6)) (q (w 0x112487b80ef02c6 0x1a0404f840b105a 0x20140ed83170bf2 0x1f9c898883f2152) (w 0x43428982db0516 0xc748a140018162 0x44a41be837b1dc2 0xdf448787528517))) (q (q (w 0xc5e89484e10cfa 0x20b4077844921ed 0x17e4289840b02c6 0x22ec374891b013e) (w 0xc5c340809f162a 0x1f9c89890a9100a 0x144c16d80010516 0x3654058810d1556)) (q (w 0x60868aff021a 0x3912058c2ad1dc9 0xd0a086c10b01ba 0x3a7418bc2f7045a) (w 0x14ae0c98e3286a7 0x3bf411f8b371b69 0x1b1e0508f5a8ca3 0x113462a82b11719)))) (q (q (q (w 0xabc48384f88ea7 0x2766238861292a7 0x278617e80e7179d 0x241e156890717dd) (w 0x2b661a381ed20d9 0x1182579d14b0689 0x7dc7a84b159e7a 0x11143094b278b9a)) (q (w 0x2e4e27684d0971b 0x30325cdc16b0185 0x17343634bcf8562 0x2b96572897c8d8f) (w 0x115c1c384651cc5 0x2ffe0508cc297d7 0xe2a5f5cbeb13c5 0x9b42954af795ee))) (q (q (w 0x303648d8ff28a57 0x436a609cff50fcd 0x64c11e4caf8c82 0x33c2661c5c904da) (w 0x328c5794ce78b5e 0x2a860738aa095e7 0x1d2a677c2d30ced 0xf41e24cf18b8a)) (q (w 0x81445f403d8ac2 0x2060b68080917f 0x349607180e50c31 0x13ca6a0c5031cf9) (w 0xa347114d779436 0x36760828cf69b27 0x1c241b788970671 0x70c6b947198e32))))) (q (q (q (q (w 0x126a44bc2410486 0x4cc0aa4db58062 0x386e0f983489bbb 0x18625c6c6351719) (w 0x388e1588e1d889a 0x2b1a722c9f705f5 0x2eca563c009026e 0x17ca1fbc38907ee)) (q (w 0x4142254a45948a 0x2ece12885d88897 0x1762731c1d113f1 0xffc2c64c97992e) (w 0x111c51e4e9587ea 0x71401f4ea58712 0x20a01fc5f5078a 0x27f43084ebd842a))) (q (q (w 0x2ab24fec65f143e 0x6f471d4aad8aa2 0x3b1678d85511e4a 0x3b9623384710c29) (w 0xdea786c0db01d9 0x24743f64f259656 0x1a24341885a9e7b 0x21546fe88389e93)) (q (w 0x3d465218dfc9e9b 0x3d3425d911d1061 0x17ca7adc919127e 0x358c3f64ff79caa) (w 0x2c1a6b1c09f102e 0x206441085990d0a 0x2c1e40d87d11026 0x1f9a7adcf5b0e25)))) (q (q (q (w 0x1a1442c5057813e 0x32b43f350678d06 0x12ea656c085013e 0x21cc3a1906d8252) (w 0x290e521906ca103 0x2912854c42b21cd 0x31fa522c8690502 0x31fe3f9883d1e22)) (q (w 0x2432858c0f515a9 0x23c44ef50bb813e 0x20f47888351157a 0x432e40a883f105a) (w 0x15dc0428a250fcd 0x271c3df88b91fe6 0x1d243a28b210d8a 0x3c442cc8abd0252))) (q (q (w 0x289641f882d107a 0x31de08f835918ed 0xccc4ef50e9879a 0x1d1c3ce85771bfa) (w 0x3cb44588885138e 0x29ca88ac5990d0a 0xf3488a511d81ea 0x447e0488f18a22b)) (q (w 0x2c4a7e3cfc71065 0x76c8744b13a0aa 0x3e3e7c789aaa1d3 0x13ca47dc8fb0f3d) (w 0x12e2899c385070e 0x76c7e685791622 0x1e9c3a08703079a 0x1e9e13e8dbc8e83)))))) (q (q (q (q (q (w 0x3562588c1291625 0x28c84e4d598312 0x142c1ff8d76a13b 0x1c0c47d4d7791ba) (w 0x2c4247dc7110e26 0x20541a888ef09b2 0x2b461fd8ad09623 0x439a588cb111059)) (q (w 0x20f2873cb231612 0x44de0948f519ea2 0x10b4521513f89b2 0x17240b38a44a283) (w 0x3fcc56b87e70f7e 0x20f46fe87490d8a 0x2a32522c12909b2 0x5c43df514da282))) (q (q (w 0x5c6122828104e2 0x286c27983fb1489 0x44fc4a490e70a1a 0x2b2a8a8cb1109ee) (w 0x5928abc3fb07fe 0xe34204849901de 0x2b5c5b587bea2b3 0x2dae094867d0d8a)) (q (w 0x456e1fa8fc915a1 0x11c42af84f302fa 0x171456f8bf31c2e 0x2c445b584f6a2c7) (w 0xdd4846817c96d7 0x1714568827d04ee 0xbfc1468c84a11b 0x13cc238865f0c26)))) (q (q (q (w 0x3d4840842d211a 0x13640b387bf011e 0x458e8b187f309ee 0x21a48b2cf7f02f9) (w 0x25248b187a78f4e 0x2526588915116d6 0x2c4600380df14f5 0xfec1408167018d)) (q (w 0x20b2063c40107fe 0x157c54749499292 0x197c58888d896d7 0x119c238861315be) (w 0x25264a48844a2a3 0x458e40d91151031 0x31a619c8c690cd9 0x2c4e1ac811f1625))) (q (q (w 0x3f1a8b3c42d20d9 0x1ea449f883d222a 0x20b44a484d920ce 0x445622682b49f8f) (w 0xc26184818505d1 0x44cc26c91671519 0x3f1c6bb87a9127e 0x2a6a8b3c94920ce)) (q (w 0x2cc4280883b22b2 0x12ec25e842d078e 0x459c33f883f0252 0x24fc33e86c509b2) (w 0x35dc3d587950f52 0x210c4a490671f8e 0x44bc41f4b31905a 0xd44897c66f1f8f))))) (q (q (q (q (w 0x13643d4891922c6 0x20528accd771292 0x186c336916786a2 0x1ea448c913313fe) (w 0x2cc44a484d922b2 0x277c3a0879ca2b3 0x45ae06f8772a2d3 0x427e2cc909f1bf9)) (q (w 0x23c64ef88f11bf9 0x45b634286871035 0x183a8acc94922b2 0x18428b7c65b0a46) (w 0x1d2428086a713aa 0x4a41e68dfd0ece 0x13646bb91368ecf 0x1844191911493ab))) (q (q (w 0x44de56f865f0c1e 0x28061928a011b79 0xdf2512c67f1449 0x2d043df51719f92) (w 0x59c8bac12922e7 0x28048b8817ca2ef 0x453433f8a2522ee 0x45441c5863307ea)) (q (w 0x275427b913313fe 0x45644a4832d09b2 0x25264a4901f1662 0x20b24ead16f0929) (w 0x3d2442e49499292 0x25264a488449403 0x252423591330969 0x1ea448c912e9663)))) (q (q (q (w 0x20fc8b4883c9e93 0x2c8c416915f22ce 0xfec26c8d771662 0x44be4a4846b09e6) (w 0xa3425c88e91f99 0x186c3078611085a 0xf343a0879d0cda 0x23bc40a883d06a2)) (q (w 0x19b62868d030fce 0x458c26c83511e91 0x136489788ef0cda 0x17147d3466d905a) (w 0x20fc12891468e83 0x23ec5f182450e82 0x20b440a83510252 0x11ac27983fb09b2))) (q (q (w 0x19b64a4866d11de 0x44fc3428a45107d 0x13cc1fd84f7105a 0x23a6336894908d6) (w 0xdea522d11d0fe5 0x3d26522831f22ee 0x9143f381d11e3d 0x1d0468187bf0b22)) (q (w 0x1a1441f80c70b8a 0x12d41fa882d1e92 0x13cc1fd83ff11d2 0x252423584f72266) (w 0x194c30740c78cda 0x19b659185ef0a1a 0x432a474c3cd1495 0x13cc1ff866d144a))))))) (q (q (q (q (w 0x19fc24287e508d6 0x25240638b3109b2 0xa3456e88148cdb 0x1f942f786530c26) (w 0x289633f859103a2 0x1f9c17c8de31cd9 0x1fcc5f0825105fe 0x4a47c788fb0b42)) (q (w 0x20b440a883f06a2 0x122c26c88ef144a 0x7442c68d771662 0x1214629866d0b22) (w 0x13cc1ff867f2266 0x16864a4846b018e 0x246c47dcff31059 0x1f9c04f82270dd2))) (q (q (w 0x1d063a0824504e2 0xc7c17d909105f1 0x20fc3428a44944b 0x16843a08a25105a) (w 0x35dc2c6859103a2 0x314c1ff8b310cda 0x122c89984f30fca 0x252423580c70cfe)) (q (w 0x327c3ed40c7908a 0x16863d4893f1466 0x1364336ca331079 0x2af23a0c94f105a) (w 0x18624a4c83d1e22 0x289624b8cfb01be 0x13643d4893f1291 0x2cc6416894f1497)))) (q (q (w 0x2d8264fc8ff02bd 0xc1c58c4f1f84e6 0x16ac2e28b729633 0x20fc4368b149e93) (w 0xdcc1a582451e92 0x2c56421866306de 0x142c1ff8b7d09e9 0xb1c58c509191ba)) (q (w 0x334102814506de 0x29bc3d286b90e36 0x1ea433e8a670e0a 0x17e426c87d7069e) (w 0x28b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117014766332076160),(1,220453289410566),(15,62871522110316105037914252),(18,13356040329),(28,5679728347962234942314914181677062),(30,4888595568657767060404891605606545),(31,4888650044064419881129710902706310),(35,139104932995265),(48,8781708622316568699019),(64,66498447215172375098327184),(69,10035389090457605701639),(84,11678122127),(85,14362787991),(88,968376736571383955),(97,53198934889708114599313542),(99,9298253509369731407931),(112,116009685147786),(134,963873136339771526),(135,134156727574675),(136,4612194984013112664081),(137,1085473625350676640),(149,3320675157441081655311),(150,842259452384067718),(156,914332989407846546),(158,119859250954395),(159,3383607),(162,601705658000189200137376456730),(169,1040437629077020841),(173,157233317101590),(183,8892127876880121692304),(184,11142918894145516691515),(186,222104838832168),(193,8377239354492949303023205873852442),(199,10847144907794660253719),(218,891425031574052344718489616454),(230,15637487750),(234,32340684347767820887670790),(236,134705141162158),(240,17531121683048928624328710),(241,777516413555760094553181634604),(256,8633913996085943459883),(259,18438258805648117498970122),(273,130845172359183),(303,33851841631294956146851856),(321,596758433787095266784433242256),(322,4868293345967603203088656224075916),(323,119855357845521),(324,1080969475564880016),(325,626472622134709629916601049248),(336,34456525915544701164929030),(338,828762948898177171),(340,102816485163155),(349,599232499111769452597506064552),(360,116560246251666),(378,19194560534),(388,11437526317883373985814),(395,6899911046516069245103),(416,19194404881),(425,56524071293059089365827752),(426,38690238179429178918953002),(427,213858702778378),(433,8929093428670369226921),(435,37478951172067865624117276),(438,1441237651054665784),(443,869295894763380881),(447,71939019191277631579668631),(449,106115221545105),(475,497712046973484638866670493838),(478,138554573168781),(481,1080969473349263407),(484,3357685765020355543046),(489,1558304301049856011),(502,183624683593798),(507,73148756843296081651089613),(517,34458333921665899053891631),(526,8929061902373466005673),(527,183632066568206),(532,16107839632),(533,14295900304),(535,27506272503542194532073478),(539,3473536),(549,69521425968616432762773638),(560,7627107077052457967525339045756980),(579,119861331779735),(582,14564253847),(609,1139540463063883979),(624,8929264569304701395113),(625,3431499767861029175324),(629,121510733349021),(635,138553297944732),(636,1094477526070509718),(642,111829918476942290041921591),(644,73450730043780507719344328),(654,13208337187767973240879),(661,8892402600856377434251),(662,599232499111769452597506089134),(676,8781708621766947348622),(678,139104597270685),(693,5111781311226268831380319266767016),(706,15906463915),(720,70727916408118140046295099),(721,1085494518957400233),(722,8855301948225745174700),(736,75264635363083714307678375),(749,13577853039093062697008),(758,9187564043226113040535),(786,16175054954),(788,297140974715081595626671513649),(789,37480832969660159670714408),(790,921139219441970303187357696050),(798,1121515068766748853),(800,1139547061408899245),(802,9298262511619103187123),(807,109412398870107956040917039),(808,601710798259604159010306146443),(812,75264524673640662379733168),(822,1053912687723634770),(830,3539072),(839,213856219643910),(840,13651153631026661179442),(841,216055242899462),(842,218254266155014),(843,213308745809960),(844,34456525915544702910005266),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,3449143),(849,38689795660247138023440432),(850,1292559484488826894),(851,3547451),(852,10589007627788848300124),(854,147885521977350),(855,3481873),(856,3514641),(858,3514649),(859,211692274780913678),(861,316950432973831394361021521968),(865,8590147598),(866,3547423),(867,1058442681200550027),(868,218256548134952),(869,220455571390504),(870,3187043),(871,3186983),(872,1004405532986228875),(873,3186987),(874,4722848400468722704410),(876,74961887318298244230561992),(877,3318099),(878,32038452888361113923944458),(880,38688024574640084908064782),(883,216198623187353614),(885,316946806048744545341571121166),(886,139104597401773),(888,3186995),(891,316949224343213723158590046230),(893,16624574910307145563291670),(896,3547447),(897,3383611),(898,576493741612089370),(901,563016481593065532),(902,8781708637711677890730),(903,136355885244595),(908,1059731987519132603201716969498),(909,3547457),(910,576491542320398358),(911,4206317070399232901192),(912,1139547611231568050),(913,222656742391880),(914,224306009833544),(917,1508763056686776390),(918,2744448),(919,3514703),(922,130307833077937),(923,186368428949510),(924,3449175),(926,3514711),(928,9150639024383408472146),(929,2842911),(931,3514715),(933,9335137999664885547210),(934,222654258888719),(935,4722776358269995270214),(936,4722848424660730306640),(937,9150679557329609220243),(938,66524816007216),(939,972895731105456151),(940,3481959),(942,2434173912501107104681488659439663),(944,2974017),(945,2973999),(947,73753440596047946270072879),(951,33853944816841031007174696),(952,71937986182620551457398954),(953,837771247530205330),(955,111230510555992018222112816),(956,4722911480554212614192),(957,7627097171416228316220263823319101),(959,287236849347309189185243791398),(960,35063092006408789468790858),(967,126457260597391),(969,12482994203),(970,3449191),(971,71939720181063231424790694),(972,9003105606939157668054),(973,10552672637127211581527),(975,8458366497383761163934009743867930),(976,70372502724658),(978,70373106745392),(979,136905372475552),(980,3408000),(981,3440768),(982,576511335945879578),(983,28723617905),(984,70376864800818),(986,8966117539901095993546),(1009,86447494243329625943932975),(1010,14832836817),(1012,1099011913835569335),(1015,14362787863),(1024,117660226895895),(1030,39549279527957141547062042993867686055),(1064,837755298705260571),(1071,1094495120471548102),(1072,95667176218673),(1073,1360113478899417105),(1074,3383583),(1075,2629919),(1076,132504104575136),(1077,2941231),(1078,136354877808745),(1079,8634076146023963771018),(1080,1292603466162077744),(1081,157236270161942),(1082,783720353071489158),(1083,4722659247634971279374),(1084,12550815771),(1085,3449209),(1086,1094503917638443206),(1087,3383599),(1088,13872496542763753201752),(1089,1035947773545725979),(1090,3383424),(1091,4722911475605000609830),(1092,576527280542253112),(1093,4722884455657577693222),(1094,824256599686439062),(1095,100617260703894),(1096,576527280542384184),(1097,544999334170386520),(1098,15200693644017212915768),(1099,71937986182618902122774670),(1100,74962256325246109492125894),(1101,119311240405195),(1102,576522881690370096),(1103,29058351118),(1104,70374851567630),(1105,1058448728514674830),(1106,11142297321521979711530),(1107,11142675620042320863246),(1108,1414199006430904349),(1109,12550750235),(1110,133603213631658),(1111,1441214007528063023),(1112,3506304),(1113,2351232),(1114,2482463),(1115,101167352135703),(1116,157236270161934),(1117,11142315338119512449038),(1118,1094477525801844870),(1119,282266651374322594358569009170),(1120,11437526296992653131814),(1121,1558304301049856059),(1122,70729023284838300075294767),(1123,12322934004626560786446),(1124,13577348635934796931113),(1125,5132051341428937266602425405735062),(1126,72846562326922064265871494),(1127,8892402629997260824749),(1128,1062978716488294539),(1129,20334198798),(1130,166588562423822),(1131,19193585678),(1132,837771247731761298),(1133,139104596893867),(1134,8966180598543021744346),(1135,1139543212648366288),(1136,1121530463808848073),(1137,3481935),(1138,481935743770640398),(1139,2744623),(1140,13356005721448725102683),(1141,3416379),(1142,2580767),(1143,16913006721),(1144,37783101309053563839152154),(1145,43985431379982),(1146,86446239720617425618026543),(1147,3481903),(1148,1445686270402904086),(1149,157244792987695),(1150,1544765462205054998),(1151,1292563883072208918),(1152,517963990832963598),(1153,396364600662245398),(1154,391843957598208026),(1155,69520134534379144305860742),(1156,1400667868462891030),(1157,2482304),(1158,4722830383871055749134),(1159,3547439),(1160,2810191),(1161,106114617548960),(1162,1040432131183337622),(1163,139103053766856),(1164,3416445),(1165,3514655),(1166,136352327213111),(1167,136352328237113),(1168,869293696008708268),(1169,106114953126063),(1170,3800425643781877055505),(1171,213310893555784),(1172,1139547611231617208),(1173,869297544769192109),(1174,102816283844747),(1175,12550815883),(1176,842269349062525062),(1177,842267148361449518),(1178,8781708627814328426662),(1179,1062978718233223343),(1180,132504104665263),(1181,1139547611231699122),(1182,1094504467595583658),(1183,3416411),(1184,136352327803005),(1185,1139547611231748312),(1186,2744607),(1187,43985162911758),(1188,12766200861172756602939),(1189,16644055153),(1190,9335137991416534663313),(1191,16644571265),(1192,1085494517078286505),(1193,73450729886136376067539078),(1194,48384350666766),(1195,1044962120432017583),(1196,1040432130981970062),(1197,1134992872366907451),(1198,68723839205405),(1199,13208413754460270542886),(1200,128650578813027),(1201,14631010331),(1202,74962293218737005958398120),(1203,1035930179346415643),(1204,576509136654090262),(1205,8590114830),(1206,16644964481),(1207,102816619602090),(1208,1085498366644265136),(1209,3481969),(1210,138553096110173),(1211,1135039063399211180),(1212,86745039725285669549088794),(1213,136351858475181),(1214,11806492703664302841873),(1215,3449203),(1216,986391133537132688),(1217,76171219038350535755694252),(1218,623994626362167563072124059817),(1219,7084382987553988771984),(1220,9187577560622870315190),(1221,4612208486566060294173),(1222,8486484158686758821927),(1223,12550750259),(1224,4722911480553876947000),(1225,102816753819802),(1226,1855553419583389752),(1227,38688024574646132423393306),(1228,38688024574646132826062874),(1229,3099395317538511470598),(1230,1918659564040838266886),(1231,3416435),(1232,11142315338119445266446),(1233,9150639008432972570679),(1234,828762947891413043),(1235,71939720181062681064751242),(1236,11437445227251558137903),(1237,1441222253865304119),(1238,13208332681419566800943),(1239,3121467),(1240,1071985919098314891),(1241,1071985919098216587),(1242,4169256924874063339542),(1243,136903694680169),(1244,102262299353139),(1245,16980344949),(1246,9335052420824927125704),(1247,8191340775256492564627),(1248,8486331036855090684078),(1249,9335174031210683580598),(1250,9664061455),(1251,3481963),(1252,1071952929991499918),(1253,11585073225236054728730),(1254,896339318646545811890508259356),(1255,3416427),(1256,1139543212648317098),(1257,1103514963975757970),(1258,616567893005273942676473569490),(1259,11806492703664504242205),(1260,1094496219781808306),(1261,1085497268072218825),(1262,614091106047889049211570069672),(1263,14020088508102268911676),(1264,8929174493463661822102),(1265,8486502191235264069766),(1266,1094495120404332698),(1267,13577366650333239574576),(1268,999917328870465671),(1269,121510599164104),(1270,999919527894032538),(1271,74962293218737005958660296),(1272,134704738697353),(1273,119311240364231),(1274,61484056457401133789705074582578061410),(1275,136352328261805),(1276,1090000867967975594),(1277,1135044011537080521),(1278,75264635376617605148704950),(1279,9187577558973267247304),(1280,1135043461646393468),(1281,1914089222441615402),(1282,5132051341127333068551268915929262),(1283,16040878255),(1284,17833685210871661313736710),(1285,1116998822675251360),(1286,69955552220664109067963232467118645286),(1287,136905573728361),(1288,8966176068551893532811),(1289,139104060383445),(1290,1139547611231781084),(1291,6161789040199125565487),(1292,8966117539351138853014),(1293,133605831188693),(1294,1121530462063894697),(1295,136905573990569),(1296,999917328870744214),(1297,8154384215269987958920),(1298,601707171592830304607492587702),(1299,118209782145162),(1300,19193847834),(1301,1094498968359362743),(1302,414381198463688726),(1303,563016481593032760),(1304,4722780864068645773341),(1305,576519582350270546),(1306,1071983718934585510),(1307,1099011915513651410),(1308,1292566082363932698),(1309,391846156889833501),(1310,8634076146574324023500),(1311,252231819058135054),(1312,8191327264458147258515),(1313,576511335945879611),(1314,100064148807739),(1315,7505387856700126030729720984199195),(1316,8892402629997260972201),(1317,8634071641869077143611),(1318,13356179593),(1319,9187564047074940551344),(1320,1085498363892015185),(1321,1558304301117038621),(1322,76171219038350535756062928),(1323,3948044635120968810538),(1324,72846562326914918312706221),(1325,134702725243050),(1326,157234122432534),(1327,8590319642),(1328,35063091961364546388115530),(1329,9335124487216131956941),(1330,1099011914909311159),(1331,8590147606),(1332,8590385178),(1333,102815948316811),(1334,1035925232752582790),(1335,576493741612023834),(1336,576529479565672508),(1337,70374851567638),(1338,9597616150),(1339,576517383058546710),(1340,71939757254709658328088714),(1341,69521204589670402100478086),(1342,576529479565672540),(1343,9187577559523492823249),(1344,576509136654090295),(1345,8966176068551625236614),(1346,576493191252230170),(1347,999917878962176135),(1348,69823657410009293121011916),(1349,3357573160184586780686),(1350,8486502191785355919560),(1351,1121523865061089449),(1352,623996742240588306150480822446),(1353,8486331036855090659496),(1354,16175161566),(1355,157236001693722),(1356,576527279736946744),(1357,13208413754460270772294),(1358,824256049930616982),(1359,10134487057),(1360,116010826260627),(1361,71939609680746622754275463),(1362,9187550532427432263849),(1363,8781690634856899731625),(1364,1121529913046130869),(1365,15772475614),(1366,75264524673637914204905686),(1367,1121530463808970968),(1368,1121502422369616022),(1369,75264598406563314047271062),(1370,11585037213481465954351),(1371,972895731106103367),(1372,623997044361407791257462669479),(1373,1121529911972389045),(1374,1558296054712582203),(1375,896342341883292443312474710090),(1376,9298276039463033012434),(1377,75264118773201901591347400),(1378,106115154436265),(1379,73148203427459771806474379),(1380,1396163716999209010),(1381,74962293209729256948105416),(1382,8781713157805590659276),(1383,128106058088617),(1384,1085498366912733360),(1385,1121528814205984976),(1386,8590114833),(1387,19193348113),(1388,842273746907775115),(1389,101167352135815),(1390,562985691509047338),(1391,1121530462130938039),(1392,1053937981860438171),(1393,14161502355),(1394,576496490189807633),(1395,563012083009585200),(1396,481935743770664974),(1397,3357541632787702046726),(1398,188022394642514),(1399,19193315345),(1400,19193847825),(1401,842273747377537158),(1402,1288079527045947421),(1403,626472622171621152805172674760),(1404,133605831123122),(1405,40686628061198),(1406,576519582350270493),(1407,16175128798),(1408,76171219038350535755956428),(1409,1292583126337929242),(1410,1842129483595890698),(1411,623994323983066653078063677499),(1412,9187573055923462799573),(1413,4612167953617241980942),(1414,70373106712624),(1415,133055739748507),(1416,69521204589670402100715667),(1417,73446966471072129072193565),(1418,4192975700795281938022957364527653266322317368),(1419,29058318350),(1421,5030639290387257434695406313685142),(1422,43985431379985),(1423,576527280542253111),(1424,62127373238289),(1425,76171514199766513923891408),(1426,12953452601),(1427,1058470171944280203),(1428,4243161010154053894150),(1429,136902151184556),(1430,70373106745400),(1431,10134487066),(1432,9150639024383408472123),(1433,4722659247635441254414),(1434,1878051077896093722),(1435,8781442908838840983698),(1436,455617247536043656621511368752),(1437,198463056855046),(1438,1878064824006230098),(1439,76473450493254742402875596),(1440,8590147601),(1441,34760602292582301121052759),(1442,8590647310),(1443,1139547609688015048),(1444,9335174027361318961352),(1445,999920078252826699),(1446,8892402629447505019053),(1447,940909693458729988909940834361),(1448,68723839295536),(1449,1292601818639646749),(1450,12550619187),(1451,12549775387),(1452,8117522254519990460556),(1453,999917328870269063),(1454,8781713157805590683853),(1455,139103053611165),(1456,1085494517279621265),(1457,73148203422957272563351750),(1458,1085494518957662409),(1459,9187451429043555442842),(1460,104581086502245966033936410),(1461,1121528812863414441),(1462,8929296117045168758982),(1463,9187550532427432255689),(1464,1085498367919333575),(1465,1085498367919333552),(1466,8892402627796627103889),(1467,128107668996300),(1468,1094503917571096749),(1469,62476312257366017395436919340032163912),(1470,1139544311555875029),(1471,1139544311555596466),(1472,8781713157805120503947),(1473,1378133375638200343),(1474,106114684526737),(1475,1085496717980950733),(1476,15973703895),(1477,9150584977888942637206),(1478,1139544310817661106),(1479,999917324843294791),(1480,1630361895557636173),(1481,9335052420824926757018),(1482,8966104026352293486731),(1483,233659844657166),(1484,8781690634857973473415),(1485,475422174020457719277353533574),(1486,1071983720075436198),(1487,9335146996966924705946),(1488,120409074057373),(1489,1080994218401956011),(1490,968390481809039495),(1491,76473450479736795956920521),(1492,1139543212648243401),(1493,1396214294534086678),(1494,626471110903657165626373988556),(1495,102816082534539),(1496,129205166907531),(1497,111225898279994892218802223),(1498,6369280803736230665563365718851643),(1499,1540287703315832914),(1500,8633918497494803005611),(1501,1080966175620202523),(1502,129205167038618),(1503,8929224050653896777929),(1504,139104395952333),(1505,599233709365912283561411625098),(1506,599233709365916789913845137612),(1507,1094477526137757862),(1508,136904768422005),(1509,136902151168176),(1510,71939646596776408078729384),(1511,1094498968963309715),(1512,1540294300318351379),(1513,75264524673627467636146349),(1514,136903762043084),(1515,76171514204273961841959128),(1516,9298280542513911234761),(1517,41875732786451682312077987517155360936),(1518,139103993299117),(1519,1139541013624946888),(1520,11806492736650255753272),(1521,1441220604597854256),(1522,1139547610493149365),(1523,139104932823221),(1524,1089973926376145066),(1525,599232500440088165882096926854),(1526,576524531696156754),(1527,842273746773524627),(1528,968376736504135827),(1529,1121529912375042229),(1530,972895730300797011),(1531,102816619602074),(1532,10402922518),(1533,1121523315305275561),(1534,9335174030111171870889),(1535,1085463728873414795),(1536,119311374540951),(1537,9187519004481060266153),(1538,12618090917005437370455),(1539,576524531696156722),(1540,129205167079597),(1541,1094503914618151085),(1542,235851351547951),(1543,9335174031210750632136),(1544,8892393620597372199057),(1545,95666102296635),(1546,16980541549),(1547,19193585690),(1548,1067475172176052429),(1549,9335174031209609765079),(1550,1121530463204548777),(1551,14564376781),(1552,139104933011692),(1553,8191340771957957787802),(1554,66498742309026112384155788),(1555,133603213631642),(1556,1121529911972421813),(1557,139104597450925),(1558,76473745663681218024734920),(1559,76473745663681217957617864),(1560,73450729886136926427529384),(1561,9187573052624927908041),(1562,100065692762251),(1563,76473745663680668939780273),(1564,623997044324505297010300420268),(1565,19194404878),(1566,8892389112049942503569),(1567,9335169523761758757043),(1568,999917328065019987),(1569,995415378108162204),(1570,1842034374364004401),(1571,157236001693710),(1572,34456489031063754745643026),(1573,911199133549191296853885198444),(1574,106115221397649),(1575,136902151168160),(1576,36272091640008665385730100),(1577,121510599155912),(1578,8966117537701804040339),(1579,1121529913046376658),(1580,1121529913046393045),(1581,1139543212648243404),(1582,1288079527045980215),(1583,1085497268072095913),(1584,1094477525197996179),(1585,190767012429838),(1586,17531416866987303042629638),(1587,106114483200145),(1588,63144699078106218711876478354193866778),(1589,13355924648406880313355),(1590,111834825765780588316999730),(1591,1121530463137489065),(1592,76473708765688922161709228),(1593,12618662937388286410774),(1594,1094477524124123270),(1595,37782326473734976247775261),(1596,1396163716999208998),(1597,1139547609419415733),(1598,136902151110828),(1599,8634058111276569813051),(1600,9335174031760506552529),(1601,508965587872096273),(1602,30790016974862),(1603,9335174027911947329752),(1604,139104530301109),(1605,2974031),(1606,76473745654669620723523789),(1607,70730351792736862870347980),(1608,56630687957009),(1609,1121523865061171369),(1610,1139544862251368625),(1611,111228296676491043724427368),(1612,1135041812513890484),(1613,76171514204247570341306537),(1614,1630397080600928354),(1615,252231818252861462),(1616,931005870027791523546487750760),(1617,102816082509963),(1618,74962256325246109491724327),(1619,1116992769119412278),(1620,136351656190009),(1621,616567590478459443214514765992),(1622,1071962825327517711),(1623,626472622208528154501192302766),(1624,1441220608355999797),(1625,14020966716625669070901),(1626,1747432393037717551),(1627,222657211752454),(1628,1441222253865295925),(1629,1819489987075645487),(1630,120409073991837),(1631,106114953126033),(1632,8781442908838572466311),(1633,1085468127255675049),(1634,129205167055002),(1635,1094503917571219669),(1636,8892402596458196713614),(1637,34457448275268036261675048),(1638,999920078253801619),(1639,8892402596457726746766),(1640,8781695141208057569449),(1641,133603213615274),(1642,8670987650769452613770),(1643,133603213394067),(1644,139102986313901),(1645,1049465169229701254),(1646,1121529913046163637),(1647,1040428282691272873),(1648,12550750355),(1649,157236269916174),(1650,9335052420824927109274),(1651,9150670557278186627245),(1652,1896072624640639014),(1653,8191340772507713200275),(1654,1103514961828012178),(1655,139102986346675),(1656,1139543212648317130),(1657,13356577678601401155658),(1658,114912589840528),(1659,1094495120403939478),(1660,98416425255046),(1661,8966135548799832473746),(1662,1094498968963571890),(1663,73450582456316567458594962),(1664,18438037404183536125165574),(1665,16175055023),(1666,1040432681274695830),(1667,8892402627794479456427),(1668,71939609680754869359984774),(1669,128646820257835),(1670,12214345785),(1671,136355549855849),(1672,128655343083563),(1673,1135039063399309484),(1674,31131758528153741401669642),(1675,1139544860774793372),(1676,13651113095330943262802),(1677,8855274904080005603375),(1678,8781442908838773768327),(1679,1878064824006098994),(1680,576487143736950822),(1681,11437499272096421175334),(1682,133605830647955),(1683,132504104665261),(1684,1049460773398061206),(1685,1360113478899384337),(1686,8670987649669068832938),(1687,76473708752175372957081754),(1688,1071983720074961031),(1689,127244165443939071876202552),(1690,8781690634855624401031),(1691,8929296117045101379750),(1692,126456051392551),(1693,9187564047074940698790),(1694,139102986543277),(1695,8634058074443668545626),(1696,13355960682153648021546),(1697,13651113095330943262770),(1698,9335174031210079281335),(1699,9187564047075276095689),(1700,1085496717980573866),(1701,1139544861915381928),(1702,8818534579561804955823),(1703,1071985919098724522),(1704,10469466139),(1705,1504258906229702670),(1706,13577380161131920097297),(1707,11437765008663691845682),(1708,4722830383870988599310),(1709,8590319638),(1710,8590385199),(1711,56630755123214),(1712,3691829382131362203385991015104562),(1713,69520318997255801788555286),(1714,391843957598208014),(1715,1135039056150757441),(1716,1071959527463968938),(1717,1071959527463968941),(1718,14362288217),(1719,1139547061408850093),(1720,1139547061408858292),(1721,842272098110234792),(1722,8892118868581959295122),(1723,9298253517067185266906),(1724,1085464278964977830),(1725,8781690634858845749382),(1726,8966189605742276296870),(1727,8966189605742343676070),(1728,1071958427885191337),(1729,1071983720075149383),(1730,9335151511013455913098),(1731,71937949244090909535092874),(1732,9335169526511208620205),(1733,9335124487216131694765),(1734,102816082665626),(1735,102816753819818),(1736,1099011915781652655),(1737,133605830058035),(1738,15503966383),(1739,1085494518353567920),(1740,8818512056613516525702),(1741,1139543212648366256),(1742,8966104026351018393747),(1743,1504261105521393678),(1744,73450730043779953600913542),(1745,183631797108750),(1746,968374537145409671),(1747,8670987648018593210506),(1748,1058473471284658342),(1749,8929066406522781909138),(1750,1657386792259166225),(1751,16175194339),(1752,8486321992267675230262),(1753,102816216883354),(1754,8191327264455261339783),(1755,1139544862251368620),(1756,76473561182699992212930731),(1757,76473413397078220452782240),(1758,1121502421899878560),(1759,134703127896240),(1760,1139542662825058485),(1761,8191327264458147283090),(1762,8781442908838773792903),(1763,6494042137350181625991),(1764,15906709713),(1765,1071953480082710663),(1766,1004399485672153223),(1767,8228076619823022727334),(1768,463901001410535441),(1769,139104060317896),(1770,1080992019110371495),(1771,9187577558973266985127),(1772,1103484724587069579),(1773,1067475718978773158),(1774,8117553783565471350924),(1775,8781704123665549222057),(1776,13577348635934797389872),(1777,134705611301043),(1778,139104396075228),(1779,5132056293794258397812073830940828),(1780,1121528814205984944),(1781,74962293209714411527602344),(1782,139104932954293),(1783,136902151110825),(1784,8228225256203448934566),(1785,139104597450987),(1786,576520133112774698),(1787,4722852930459850465327),(1788,1121530463204679849),(1789,1139547610761887925),(1790,1558304301117038618),(1791,132505379938449),(1792,4908912643605202259445476209877192),(1793,13355929156955920621615),(1794,1094503917571219657),(1795,128105386942614),(1796,31133049948863736691679246),(1797,616566079173800141666003640499),(1798,2842927),(1799,981896331680506002),(1800,16913465473),(1801,1121502422369714342),(1802,1116994968142667834),(1803,1121523865061171383),(1804,16643727447),(1805,842270998598467723),(1806,1094498968694833299),(1807,134704335896755),(1808,15772401839),(1809,1094498968694874259),(1810,16644751449),(1811,1135035757280059467),(1812,1103483076057931942),(1813,999905232497795239),(1814,8597218688323234226386),(1815,106115221586095),(1816,106115221545133),(1817,1071953480082833547),(1818,8929061902373466046630),(1819,76472675432724834878128272),(1820,1071984816164249742),(1821,76171514199768713148104873),(1822,9187478466036227449016),(1823,127557711626329),(1824,1040430481714544807),(1825,8634098642579275219111),(1826,9150449852305317871766),(1827,1085473625149415592),(1828,132504104632497),(1829,1116998822675218605),(1830,9298276039463032750258),(1831,73146875099735434166681735),(1832,13208386729564038815782),(1833,106115154485424),(1834,71939831077705953421156518),(1835,869295345209016488),(1836,1071953480082636839),(1837,1071953480081793039),(1838,119860794843274),(1839,596759038655941526813286981798),(1840,8486502191231237406803),(1841,1090000867967975467),(1842,74962293209700666021634215),(1843,101167351849095),(1844,916110692163142767420910403590),(1845,788225054022451334),(1846,75264635363083714307678358),(1847,74962256325246109491724454),(1848,183623811121199),(1849,71939794188743396533059756),(1850,9664602193),(1851,1121523862846480534),(1852,76171182144862937689718954),(1853,9150639029324163661929),(1854,1630361895557619754),(1855,29058523162),(1856,981870491076845706),(1857,121506840666256),(1858,56524108186546687029100686),(1859,1121528811319910573),(1860,12550594707),(1861,1053945129088696492),(1862,1053945129424298158),(1863,132504104657065),(1864,76171477315281164759933111),(1865,139104395952301),(1866,1071985919098855629),(1867,130304678707373),(1868,73450729886136926427553966),(1869,463045494264190460142392926347),(1870,842273747646120104),(1871,1135041812513841332),(1872,9298249016208954138736),(1873,869295894897713319),(1874,8966171584196203208917),(1875,136902151102633),(1876,981896331747737756),(1877,108203325485551235583762502),(1878,113643749955257346237980728),(1879,129205167063215),(1880,869292046606934172),(1881,1099011914909573335),(1882,8228072111824878878862),(1883,8191345281055143190685),(1884,6899906541816393212043),(1885,7121285486199533084817),(1886,918831641232777354),(1887,842270998262898835),(1888,1094477526137757831),(1889,6899911046515666509959),(1890,5111783787106347402141422176354478),(1891,8191349782456284315798),(1892,9335169523209788121261),(1893,1139544862318469297),(1894,8154424767462272884882),(1895,70730720759141332610760839),(1896,995407130629849244),(1897,1139547609755197624),(1898,136903225057464),(1899,8781474434036232470663),(1900,122608902398098),(1901,102816619511955),(1902,1058470170803429546),(1903,8670987630975357599883),(1904,76473708765688922161709233),(1905,76171182144862937689759914),(1906,1094498969097773234),(1907,1040432681274720431),(1908,8523238036351483216022),(1909,601709892007997355495731306630),(1910,1004422024049868934),(1911,9187568552321285021865),(1912,9298280542513306992820),(1913,11437499272096421175318),(1914,8375664084311025746090),(1915,1121498024323219628),(1916,136901614297260),(1917,70373710807054),(1918,1094495120404078731),(1919,75264635255001721230229672),(1920,70374851567633),(1921,102816082665619),(1922,869296445190471852),(1923,119857236893723),(1924,1288149350664855566),(1925,1292596872448065586),(1926,116562393989269),(1927,1139547611231748280),(1928,14630608971),(1929,69520097465186833368743983),(1930,481935743770910742),(1931,72846340961487379959759016),(1932,2951812344557387202574),(1933,75264524642109965081100456),(1934,1630433370859986986),(1935,1085494517279613073),(1936,9150620988537844391975),(1937,3948013091778749390865),(1938,136902151078048),(1939,1094502817254269129),(1940,1094495120404390089),(1941,1094502817254269082),(1942,28455182449),(1943,183623408468015),(1944,157234122645533),(1945,1139544311555645621),(1946,11806492730053185994799),(1947,8228076619823022727303),(1948,134703060787329),(1949,1630397080600928330),(1950,1116998272918487097),(1951,134702725259445),(1952,136905640812658),(1953,26391433494550),(1954,97309933486102),(1955,19193520150),(1956,1139543212648112304),(1957,98967926202513),(1958,104581381609640741120475162),(1959,11677990967),(1960,1053912687723634714),(1961,6863017558368784269427),(1962,1080995317913796655),(1963,614090803816416128956676489358),(1964,102816284008587),(1965,6511277477096169272685165179011098),(1966,1914089222441812010),(1967,213858971246598),(1968,1121530463808970936),(1969,10134487054),(1970,5111783787106347402141972267663531),(1971,563012083009732650),(1972,1085466478122492072),(1973,132503232192687),(1974,9187573055923462774873),(1975,576510784109502514),(1976,1139543762806513837),(1977,8966135553199758000274),(1978,1035927981732978822),(1979,132504104591520),(1980,4827792911429812183138106617438374),(1981,173174826385422),(1982,1121529912375124149),(1983,136902151151776),(1984,106114617417873),(1985,1085473625216540847),(1986,9335137998015349260457),(1987,9335137999660925690013),(1988,58337496888945382551404692),(1989,9335137991417474187437),(1990,1049465169229701263),(1991,576496490458308634),(1992,38687876996188294187540502),(1993,139102986281131),(1994,139104933011676),(1995,4722884429816101527578),(1996,97315369525304),(1997,9335137971074227364009),(1998,13872496542763753201720),(1999,235849204031517),(2000,157233853874183),(2001,13356465085861937504303),(2002,891425031574052344718489354278),(2003,8892402621749917253808),(2004,767614100285683728870908674075),(2005,111225898334040836727963696),(2006,2176950012070290743302),(2007,9335174031210683621558),(2008,1085497268072161446),(2009,139104597270728),(2010,9003105606937009897652),(2011,4206317070396749398031),(2012,139104530170069),(2013,1085497268340654256),(2014,1139543212648169648),(2015,70370489188366),(2016,14905514211441377640488),(2017,1089998668676251814),(2018,1292559484488859662),(2019,131957099831405),(2020,1071985917487882413),(2021,9187564047073665196177),(2022,11585037196439035723823),(2023,132503232192657),(2024,6368958884011645846577117779017768),(2025,1040432681274704047),(2026,4612203994514123972650),(2027,623997044361407791257462661287),(2028,139104060121269),(2029,9335137999664952516784),(2030,1139543212849725616),(2031,626472924403067052012930293960),(2032,1139547611231355037),(2033,626472924366146514227314466984),(2034,1139544311555612853),(2035,9335147005214604058805),(2036,62126769537071),(2037,9335174029561348661420),(2038,576519582752784426),(2039,7261399777570449922909246547361830),(2040,1612345848116297801),(2041,157236270161967),(2042,70374851567663),(2043,596759038655833440422230089894),(2044,91284451747277604525563918),(2045,344407132515148118647215148768832901570774),(2046,75264524651099022461124785),(2047,9335169496821240537242),(2048,770141377353924622),(2049,19646963250823611354791942),(2050,130304678666394),(2051,34456525915544701768908806),(2052,11806492703664235683857),(2053,75264524673617020665036969),(2054,14314966166514163875880),(2055,102815948292142),(2056,9187573052623585460403),(2057,8781708637711678005421),(2058,11677990934),(2059,869297544769151130),(2060,9187550532425552830630),(2061,995398333932773533),(2062,9298262516566905512115),(2063,16107184253),(2064,1121530462466654392),(2065,1121524414548639913),(2066,8781438404139701903502),(2067,8781492448434943303822),(2068,166029477404714),(2069,1085496717980688557),(2070,19193847855),(2071,8781474434036165386382),(2072,76473229064760865743806621),(2073,1121530462130831532),(2074,1139540460647669941),(2075,9335115473419337425074),(2076,9187564045974891733137),(2077,4722659249833927589905),(2078,76473745654664120950431898),(2079,9335137991417474162843),(2080,792356585258722914493996171311),(2081,9335169514413695025309),(2082,8892402614602017669289),(2083,9335174016363987919017),(2084,792357796324418884869007278127),(2085,1080983767806246939),(2086,200662080110598),(2087,100953275899650757286772750),(2088,238050374557710),(2089,136904768684089),(2090,806214706070511642),(2091,1425423),(2092,4722848401019082498074),(2093,6491118844266153752437046743785486),(2094,91276150149420264703877134),(2095,1121528813870317752),(2096,27506161791550352840015878),(2097,76472786324873304572575912),(2098,8966171564952132108460),(2099,136355549028477),(2100,102814874558598),(2101,119857237680263),(2102,1558296054712647739),(2103,6899861494274374975636),(2104,134702188298408),(2105,119859250946183),(2106,837769592356388891),(2107,139101979648157),(2108,9335174024610325127337),(2109,544997681681326127),(2110,842274297670418578),(2111,623997043402050974995499638963),(2112,414381199000559638),(2113,1067482319538315442),(2114,1040455773703315625),(2115,15705260107),(2116,8855504605810728960144),(2117,104576326562183575138156550),(2118,5050921703014810227286796473475233),(2119,133603213615258),(2120,626471110792954175489398464668),(2121,9003105606937009922230),(2122,9335147005764091469994),(2123,11437823592292419944470),(2124,1121529913448792245),(2125,601710798849949524908637053062),(2126,73448995856160250357997706),(2127,316950433269073898224441057306),(2128,98967926169768),(2129,128105185681579),(2130,108203104088588605979025455),(2131,1085473625149415596),(2132,1135028616763678864),(2133,157234122432526),(2134,7626800101776549144912080545464376),(2135,1139544862251368629),(2136,8590385169),(2137,1080963428250927248),(2138,86747548829283254440157198),(2139,1139544312495554741),(2140,981887535050621074),(2141,576517380843634735),(2142,7505115550093248009750285254524978),(2143,117660227698816),(2144,9335137998015349399721),(2145,132504104665244),(2146,58337459680157975638827022),(2147,10552618593926716547119),(2148,1139540458902626459),(2150,1139547609419407541),(2151,9039733359066577502255),(2152,23286988822),(2153,130304208887976),(2154,698116772289273870),(2155,76473745663672971284644009),(2156,4243161012903638065169),(2157,76473450479738993033724076),(2158,7121285486749557293206),(2159,69521425950599285541626006),(2160,869292046204280988),(2161,106115288719532),(2162,1135026965348057115),(2163,5111783787710920992413178685767896),(2164,37782879880570133010571293),(2165,10134487087),(2166,76171514204269011489185942),(2167,1135040155125219384),(2168,9298212957725321977899),(2169,616566985831122729758635704488),(2170,828762947891232815),(2171,5132063721434420291584534213443734),(2172,29059407886),(2173,76473745663672971553079447),(2174,8486371569801828384942),(2175,623994626362167588360891498665),(2176,76171219038350535688724649),(2177,623996742166801316111881527469),(2178,981886977240703003),(2179,981886983817609243),(2180,9187564043225643098295),(2181,75264487577461392254812304),(2182,5111783787408652625982233968566452),(2183,7505115548279785466268318564147250),(2184,1288149350664855574),(2185,4722929496602325114972),(2186,73450176591902205642440883),(2187,216198623455821838),(2188,1058448728246075526),(2189,26391433527322),(2190,70374851567671),(2191,2951812344557387202577),(2192,626468994988090719075556507816),(2193,1139542662824951925),(2194,8855306450726129352848),(2195,1053939631262097546),(2196,106115154485408),(2197,73148203436467520950984854),(2198,7121285486199600152726),(2200,14362345519),(2201,138553297944777),(2202,157236001726493),(2203,616567893005251421379734544570),(2204,576527280542244920),(2205,1135043461781307577),(2206,9298276038912739868732),(2208,950329896294113339),(2209,8965986917367544086688),(2210,8486484144393913065499),(2212,8670811988390934077609),(2213,842273747645841542),(2215,74962256293718159898509478),(2217,1040432681274703918),(2218,16175054894),(2219,74962293205222907937661128),(2221,8892402629446767059117),(2222,14362722432),(2223,15503966254),(2224,824257699600760999),(2226,1121502421631434912),(2229,102266997989527),(2230,131954281291901),(2231,75264635376620353927921863),(2233,9664725018),(2234,79173427879995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539380,get4 s2539380 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539380 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23743389141146d 0x2c52163c0c709b2 0x221438d8791062a 0x5145af82c70cfa) (w 0x253c42188150252 0x20b459880c70bf2 0xb1e1c28c42828b 0x1d1c0778bf520d9)) (q (w 0x5f235cc8b114e6 0x28c43eb48dd8c6e 0x27542338d169463 0x275606381450c5e) (w 0x2c562868b7d1a2d 0x31c0a2862f13aa 0x1844226877293ab 0x155c694850d1c5a))) (q (q (w 0x24a419689d516be 0x31c0a2862f0cb6 0x119c3178d168ee7 0x1a3473a86a293ab) (w 0x20b2351c815107e 0x34a40778b19a102 0x38b421689d516be 0x196c26c87731556)) (q (w 0x1dce06381450c5e 0xd3c0c1868d1329 0x20543eb883f0252 0x45ac3904183905a) (w 0x45bc24c49958922 0x13642a8818293ab 0x24a417f862f0cb6 0x20b20c1c62f162a)))) (q (q (q (w 0x1f9c3b3c83d0ece 0x236c64a823d162b 0x424c17682cf02fa 0x15742ab850d0c22) (w 0xcb426c818316be 0x18bc32d8929143e 0x1dcc33f80c7028a 0x27fc2d58c208307)) (q (w 0x1dce31782c72122 0x205441f868d0d71 0x2d7c2ae83b5105a 0x18bc32d81830ee6) (w 0x60e06384d9028a 0x1dce26c8d031629 0x364258ac4d90ecd 0x36543408a8d222a))) (q (q (w 0x25b40008b150fce 0x60c3b990af065a 0x44543074b15818e 0x3654340850d1b22) (w 0x2a26544850c9663 0x2fd61c383850c1e 0x292a58ac2c71629 0x310e3b98a4b92da)) (q (w 0x14046218df71061 0x2cc415a87e70c22 0x1dcc857896d0002 0x165c5af8bf5089a) (w 0x60c0638b150cea 0x2b3c2fb4773865a 0x391c5684b159bd6 0x2c52598c5c718be))))) (q (q (q (q (w 0x19c46e98bf59c92 0x60c06387730c6e 0x25b46ad4c43858e 0x3bc6ca87e71bef) (w 0x1682857c497151a 0x42bc216882d12da 0x28922d0cc4309b2 0xb1c2d04a259512)) (q (w 0x2a2668587e68b43 0x1b8c49f906d1059 0x27c0c48a890456 0x2d943f3883b0fe6) (w 0x25b45214c439a06 0x181c6218a43905a 0xcb426c8a25085a 0x16845af84f10c6a))) (q (q (w 0x17da512c773018e 0xec40be8c4384ee 0x342e5b284951c5a 0x20b4836812918c5) (w 0x3bc04f8d0b085a 0x340c74787e71196 0x4340896d1b5e 0x18dc2d08b5f144a)) (q (w 0x60c26c87730ce2 0xb468445a1818e 0x142c1cc8b9d0936 0x25b451847738b96) (w 0x4244546842d105a 0x168426c8a95058e 0x2e9c1c548cb818e 0x28962d585c5175a)))) (q (q (q (w 0x22c448d812902b5 0x1f9c24b80ef105a 0x13c42778a2512da 0x16840638e211196) (w 0x2e9e3a3906c82b7 0x28940ad842d1485 0x136446584f109de 0x397a0adc0c70b42)) (q (w 0x37c24c85230a5e 0x286c5c68f83056a 0x19fc1388ad109ea 0x18dc59884f48b43) (w 0x1d9c465c6350ce2 0x13642d08a438fce 0x2c4430c45a1865a 0xcb42d0850d19f6))) (q (q (w 0x9c452145a1858e 0x13d41fd8ad115ee 0x60c26c85a108ce 0x56c16380c70cfe) (w 0x16ac6e98aca8b43 0x1684588d0911487 0x29122d0c2c7018e 0x16844168a4592da)) (q (w 0x20b426c8c7e8b43 0x9f413b88dc9663 0x16ac7a488dd8cea 0x31c5af8a45175b) (w 0x27c07a8164948b 0x20b20b2c7f30252 0x60c2d08b31148a 0x376c6e98ff68b43)))))) (q (q (q (q (q (w 0x14340a981a102fa 0x394c56884f51436 0x54e163867f04e2 0x19c44658dd313dd) (w 0x54c3f38767058e 0x31c33f832d09b2 0x54e16380c71622 0x32b2465ca4b1059)) (q (w 0xe943df8ce30062 0x19f435c8b410d8a 0x1364094896d0fae 0x232c84882c70cfe) (w 0x31c0c185a102a6 0x5f20a9c82d02b6 0x3a3c1388e531f0e 0x2dcc1228a8a8d73))) (q (q (w 0x1d9c04f867116be 0x1ae43f384d91512 0x60c0a9867f0b42 0x2d7a0adc0c702b6) (w 0x56c41645a1975a 0x54c0c180c70b42 0x3e044b6917482b7 0x25b40c181531826)) (q (w 0x12620a9c82d02b6 0xe2c2338495132a 0x14341ff85570a46 0xc8c0be86ed1842) (w 0x24a432d8a1f226e 0xcb40c181530c5e 0xb1c25a4153818e 0x455a0adc15308d6)))) (q (q (q (w 0xdca0c1c2c72122 0x1d0c0b245239952 0x59668187e71292 0x5f235cc5b91885) (w 0x5942868e8f1fca 0x5c20b2c4d915fe 0x19fc4b889491c1a 0x1f941df86b902ca)) (q (w 0x56c278883d0716 0x5140a9846b09b2 0x60a0adca4b018e 0x3fc20b2cc5b09e2) (w 0x1e543078b7b0a02 0x1eac30d845d0f22 0xf8c2168893110a 0x13d4518883b10da))) (q (q (w 0x198c2fc84d92122 0x25b4421846b093e 0x54c0ad8165107e 0x165c64b4171818e) (w 0x186c17f87750cea 0x21b44498991110a 0x5c45af8e051076 0x210c0b2896d107e)) (q (w 0x5140a9849f02b6 0x345a0a2c82d018e 0x514063862f08d6 0x12c40638b5f02a6) (w 0x2082063c153028a 0x5164a0885d0d16 0x54e53282af1521 0x28cc4e7861b157d))))) (q (q (q (q (w 0x56e1e687a92226 0x59627c8db512a5 0x28020b8c0f50dcd 0x47460b445da0ce) (w 0x224e86884ba8ecf 0x20443e78b5311e9 0x412c58548cb9006 0x27c57448f5909e)) (q (w 0x23d604788f49283 0x27c40b8d590fd9 0x26561558d729293 0x27be0a3901b068e) (w 0x42a452a8555100a 0x29046e14a018b8e 0x171c0bb90fe9463 0x29165d78c749483))) (q (q (w 0x27661c5846713b1 0x413a525c0c71009 0x2b5421688e301de 0xf340478a33086e) (w 0x37f2545c83d0f7e 0x24fc07f862715d6 0x127c444825504b2 0x2a2c3aa87a915aa)) (q (w 0x20f43df87f3123e 0xd1212cc8151086 0x9624cac347132a 0x3bd212cc8ef09b2) (w 0x3a4400589f703e6 0x369417e8bc7020a 0x2112545c2af0342 0x2c8c5258a8b04b2)))) (q (q (q (w 0x68c6604259a152 0x29168348a449517 0x171c12c82731516 0x96641684f71496) (w 0x2afe59187e521cd 0x3fc0938cb32005 0x239448c871101a6 0x1ea44428a331ab6)) (q (w 0x210c3f9809f0eaa 0x2ada575c83d102a 0x2bac3f34ab7885a 0x211426c825911de) (w 0x69408384f884b3 0x309c031812c95d7 0x2c2e575812d915a 0x2afc52584f704b2))) (q (q (w 0x10b43a04259905a 0x9642868a1b1582 0x13cc7b58ad08e83 0x286c2e48a4b19ba) (w 0x2c463a082590a1a 0x1a84686828d1aad 0x19b421687ab0c32 0x143440a883b0fe6)) (q (w 0x42ec3f94b2391de 0x13645914b319076 0x2aca591cb1104b2 0x41c0964ab3890e) (w 0x195452a867f02ca 0x29945598b6b1862 0xfec59182af1456 0x1d045888a4b09e6))))))) (q (q (q (q (q (q (w 0x9642868a1b09ee 0x28044894259905a 0x3e0c880817d18ce 0x11c450d86130a1a) (w 0x172456884f308ce 0x5f23a0c0c704e2 0x25ea500ce8b0556 0x21a41bc8147184e)) (q (w 0x171c8808a0104ee 0x23dc45384ba94ab 0x27c3d48437127e 0xffc58a82450fce) (w 0x44cc70884f307f6 0x143450d8ac1085a 0x1d0426c8a4b14aa 0x1efa453c4f704b2))) (q (q (w 0xd1a52ac7f32162 0x51c0c480f52002 0x27c3d3883b0fe6 0x1d0455f88050fce) (w 0x96427b88a7018e 0x1e9c74790f28f4f 0x1d044538abf100a 0x96612c84f7018e)) (q (w 0x20b23a0c9ef06f9 0x295c41e425984b2 0x20fa3d3c34303a2 0x211441e88a782b6) (w 0x124427c4a57828a 0x96426c8a56957f 0x15646b9824294af 0x68c24c853b004e)))) (q (q (q (w 0x30a452285cf073e 0x183428087a69623 0x1e9e26c8b11085a 0x91440a8d0d0d45) (w 0x5f40f3821b04ca 0x68c767853f0ab2 0x65c80c4b11948a 0x22b45884b158b9e)) (q (w 0x30a458a817d03ce 0x121424483ff0802 0x20146ca87a717aa 0xe7c0d1853c8f4f) (w 0x1e9c5228b118b9e 0x295c12c80c7100a 0x1d8445747a789ee 0x205441f8d0d11d2))) (q (q (w 0x14043b0c845107a 0x1f9a591c12d0fce 0x20145918aeb0ec2 0x96427b87a70a02) (w 0x39fc3a44761818e 0x1d2626c81190976 0x446a591cfc71089 0x39d488f4b538786)) (q (w 0x20f441f87bf079a 0x2eb630589fc96f7 0x41a466b83451b86 0x2eb41a24c43900a) (w 0x310c543842d0e92 0x201458588050fce 0x2c2e535817c950f 0xd125d6d06918e9))))) (q (q (q (q (w 0x1264216860b0e92 0x2bac29e89fd005a 0x2eb43f38805073e 0x2a1c33f8c031616) (w 0x2cca3a4c80519ba 0x20fc6868251013e 0x3d1a543c8150fe6 0x310e3fc8bad81ea)) (q (w 0x2a1e4778a870fcd 0x2ace1578ab31455 0x1d844028749150e 0x13dc0638a570f4e) (w 0x202a3a4c82d04b2 0x1174404881102b6 0x41a44c98a0a8ec3 0x9a456747a786f6))) (q (q (w 0xe7c0d1853b0ada 0x15b62e78805148a 0x1e9c52bc16714a9 0x9643b0845d025a) (w 0x13dc3a484d9018e 0x70c4bd8a008f4f 0x405a500c37d06f6 0x51c1a381fd12f6)) (q (w 0x1e9c0028aeb1402 0x1364899856d0ec2 0x1d2412c84f7018e 0x244c792456d905a) (w 0x3a9c4ca81470ec3 0x20fc4308b7a8f4f 0x51c0b3834703a2 0x83c86a83469403)))) (q (q (q (w 0x28041be837b1656 0x1f9c26c883d013e 0x20b440287a71403 0x13dc06387490ada) (w 0x1174336456d84b2 0x2b04216825909b2 0x20b42b6850d1436 0x202426c815a8e93)) (q (w 0x56e408880b0d0a 0x20823d3ca310c31 0x2114453916d1ace 0x229e26c8259107a) (w 0x1d02567c14706f9 0x229c5008ea71246 0x13dc063815b19ba 0x1d242b6850d04b2))) (q (q (w 0x9146b4415b905a 0x24da2b6c75504b3 0x17d23a0c3ff07ea 0x2c66d80a12152) (w 0x9b46bc823f032a 0x6562e68ce702fa 0x216440d856d0ff1 0x2a6c3ab82e68e93)) (q (w 0x1a8441d87f3123e 0x210c0a287ab0f2a 0x248c6b441458e92 0xaac1598195028a) (w 0x1fa43098501051a 0x119c2388a1b08d6 0x17346bb874109e6 0x516525815b03ea)))))) (q (q (q (q (q (w 0x2a320cac3071419 0x1fca3a4c46708d6 0x26a23abcca90f42 0x1d5c40b87ed1e7a) (w 0xa343abc7ab0d42 0x13cc23384710c26 0x44cc0a287e722ae 0x1e860ad8d771c22)) (q (w 0xd1c85485831595 0xaac505814702ce 0x119c2388a1b0c26 0x13dc3d0915709e6) (w 0x56c6bb91331496 0x3541e782a08f43 0x41a425d84bd001a 0x17e41ae83450232))) (q (q (w 0x2054654836f051a 0x1d5c49f8711108a 0x1f9c70887a9110a 0x292c27b80c709b2) (w 0xa860ad8d77028a 0x59c62188611661 0x46416b8b68879f 0x406c1a28a0b06f6)) (q (w 0xf3c50544bb89b2 0x24fc48d84bb0556 0xa843f387a91162 0x51452584f70f42) (w 0xa86708815b1aee 0x7e451384b502c9 0x162445643cf8b22 0xffc1fa83cf0977)))) (q (q (q (w 0x44cc3a484f302a6 0x1fa20a9c15b1aee 0x2d4a1e7c46708e2 0xa461382850232) (w 0x12440e8895309f2 0x1f9c8ab90130b22 0x13dc0a9867f2036 0x10041ff83fb2266)) (q (w 0x2a443f484f307ea 0xabc0ad8d77079e 0x302c871907c82a7 0x2a443f4844d02a6) (w 0x35dc15082af079e 0x5160ad8a4b028a 0x54e546860713fd 0x292c3a08a95150d))) (q (q (w 0x44cc6bb874909e6 0x2e1443042a182b6 0x100641f8b31048a 0x10043d0d01f1089) (w 0xa847108a950fce 0xa860ad8d7709ee 0x27bc0be8d7520dd 0x30a43098a1f0566)) (q (w 0x2f54233847308e2 0x229e0fa874109e6 0x3bfa49bcd5d0fe5 0x119c2388c29143e) (w 0x19f448790289353 0x16440e88ad1048a 0x21e24f7c3ff07ea 0x27bc27948798556))))) (q (q (q (q (w 0x5f24f7c8ef1352 0xffc61482832072 0x2f543f284852026 0x1f9c4f7867f18a6) (w 0x201489984f7114e 0x56c0a282a10cfe 0x11c44ff4283818e 0x229e89984f317aa)) (q (w 0x1d043f388ef126d 0x31c4028283114e 0x31e0ad8d77028a 0x404c846827d22c9) (w 0x21a2141c3f515a2 0x40ca49bcbbd028e 0x13cc23384711852 0x30a485342838506))) (q (q (w 0xa0c3f284851f4e 0x1f9a141c67f126e 0x1e8445387410802 0xa840638a4b0506) (w 0x56c6bb814509ee 0xa0e2e2915a818f 0x2b441418ef91d31 0x164a150c7410b8a)) (q (w 0x54c62a81072232 0x12ec559415382ca 0xffc899868102a6 0x13cc150874107ea) (w 0x5146bb80c7079e 0x2c488c415382b6 0x16448098ef91d82 0xffc1fa81530cfe)))) (q (q (q (w 0x51452583cf09e6 0x31e41680c702b6 0x3d1a0a2ce050ee5 0x6240a9c0f511fe) (w 0x2eaa150c82f02b7 0x3b1c30c870101de 0x1364519842d0cfa 0x15b40e88e7c8803)) (q (w 0x10dc30789c70a02 0x20f225dca33085a 0x253c279c7d715fa 0x20b22b6c4d9105a) (w 0x424406344f389e6 0x1c540c481948ee7 0xc1c457883b10da 0x229e41f88430e2b))) (q (q (w 0x1f9c0c187f3129e 0x31c3a48e2109ea 0x60e163856d0ee6 0x24de06382c71485) (w 0x126212cc25906e5 0x5fc07788a30f1e 0x1c4409f88c105ce 0x210c0fa830704b2)) (q (w 0x119c5c6846b051a 0xb1c063874109ea 0x229c3f3413f8cfe 0x24dc3f9894f027e) (w 0x15b43b98a4b0306 0x41ec41f413f902a 0x1f9c57f81839086 0x20f22b6c7f31b2a)))))))) (q (q (q (q (q (q (q (w 0x211a200c82d0802 0x2474200478f82b6 0x4fc278850d129e 0x15b63f9856d018e) (w 0xc1c38a815b1091 0x51438ac8430fe6 0x15b45128e210fce 0x2d7c4a784ef09e2)) (q (w 0x51640a80c7027e 0x5f40f38ddb2129 0x3b3c2a9855b216e 0x15b652281a31622) (w 0x2c341228b6114a9 0x1b143b548a79952 0x1fcc4538182926f 0x60e4a7856d0fce))) (q (q (w 0x1264216866d1059 0x5f413689711b9a 0x3ccc33f84d91b12 0x2252336c39b0a1a) (w 0x21b425d88850c36 0x20f4421891f107e 0x253c336894f105a 0x19fc5af8183148a)) (q (w 0x292c09f80c7028a 0x1d5a25dc7f309b2 0x19b64a78a331b26 0xa86286878f0542) (w 0xa843f8866d0fed 0x143425d87e71952 0x5145af84d90306 0x60e063813f1496)))) (q (q (q (w 0x1c44150c86502c1 0x6f412180850a46 0x91408c82ab02fa 0x7d46b483470686) (w 0x156c0be44bb929e 0xe64285887d1e66 0x1c4443f90288ab7 0x9140e885230cdb)) (q (w 0x19fc2d58f490b22 0x12ec3f3855b0e2a 0x60c5d8903107ba 0x2d7c33f894f09e2) (w 0x31c09f8a4b028a 0x41ac005413f902a 0x182c1a1834503e6 0x1d2468b86d9089a))) (q (q (w 0x5160638a4b1b2a 0x60e6db8c951c95 0x13d41fd83ff17e9 0x14343a485d11e66) (w 0x13ca25dc0c70d02 0x12ec57f84f392da 0x292c09f84d9028a 0x15ec84a4145858e)) (q (w 0x182c85c44bb8b12 0x345c36c855b889a 0x1dcc25d8b7d058e 0x31c5258681028a) (w 0xefc4f48538828b 0x182c87b8a310212 0x51c66b83450c12 0x1a040c186371416))))) (q (q (q (q (w 0x60e5af8aff0732 0xbfc2c4cc850fe5 0x19d42f186d986f2 0xa3428687a70c16) (w 0x340c3f3809f0d02 0x5f413e86d88bc7 0x178c3f283bf0d72 0x2d7c68187e7013e)) (q (w 0x282c0a38345051a 0x5140c1850d1e66 0x178e063813f1496 0xde417f84010fe5) (w 0x178c2e8896d0462 0x1a045058147068e 0x60c2868f3309e2 0x292c063813f028a))) (q (q (w 0x21ec687864a8307 0x1adc7a38f210d7e 0x3b1c24f861b01de 0x27c0e88a310c1e) (w 0x51c1a383451a5e 0x1f9c4b68f331416 0x172c7108a950976 0x1a040a284f10306)) (q (w 0x5160638a4b027e 0x1fcc0c1c09f1909 0x2dd405c82410fce 0xaac0be8555037e) (w 0x2b4427a8b8d051a 0x25ec17f816906ea 0x9c48324231a186 0x25ec118837d1416)))) (q (q (q (w 0x1364279867f2186 0x5140638a4b027e 0xfec57b84f28463 0x8c42868b7d09ea) (w 0xb1c33f80c709b2 0x2142c44231828a 0x5f480d8d1d051a 0x362417f837d1e66)) (q (w 0x15b449c82710a1a 0x2d7c0a2867f148a 0x31c525813f0462 0x282c43490648803) (w 0xaac72486d88977 0x12ec80d809f051a 0x4fc11884010fce 0x295c50544019496))) (q (q (w 0x8c420090b712da 0x29ea118c0c7027e 0x12d4835844d1d12 0x10065c683452172) (w 0x1741ff84250181 0x3aa409d80570b22 0x19d225dc2c7068e 0x13d2279c6090b06)) (q (w 0x12ea2b6cb7d1d2a 0x352c65f83790392 0x282c30484f302d2 0xb1c20082ab0566) (w 0x1dcc521867f0ada 0x31c525813f058e 0x2482200c231028a 0x7d41a18d690556)))))) (q (q (q (q (q (w 0x3ccc2c18fd88977 0x406c1bd8a0b0adb 0x70401945898686 0x183c2428491078a) (w 0x2a42798acd0ce2 0x51c0b383470852 0x5f4505839b0076 0x13c42c482ab117a)) (q (w 0x12ec5d885a116be 0x19fc11884012062 0x31c525813f028a 0x4fe0e18c368077) (w 0x20f441f8c830f7d 0x26a20a2c82d0fae 0x18bc5258d1708d6 0x1f42118c0c70076))) (q (q (w 0x41ac0844401a0a2 0x345c4ff846713aa 0x434c1a38ce1058e 0x2f544948a1f0646) (w 0x8c4023867507fe 0x31c01d862f1496 0x155c28689fc8463 0x12ee3178bd50cb6)) (q (w 0x16cc2c18d8f02f9 0x3f8450e84bb1386 0x12ee5af862f09e2 0x434c64a8acf068d) (w 0x157425d83231a96 0x2f547f08a1d0cb6 0x8c42788c2116be 0x31c525803b0c5e)))) (q (q (q (w 0x7f44fb8ec08077 0x309c03188ac8463 0x2bac279c00b0977 0x16861578b1a8b13) (w 0x31d42d081050275 0xffc57590350976 0x4ea2d0c3cf09ea 0x14347118c270976)) (q (w 0xec52580c70b42 0x12ec6d282308b43 0xabc2d0812d115a 0x13ca118c03b1496) (w 0x1d4c25a8165020e 0xb1c84884f50e82 0x292c11880c7079e 0x2f45a941658076))) (q (q (w 0x13e42d280230052 0x41c76081d10fce 0x22b408c81470292 0x5947108c27025a) (w 0x8c45258c0b152a 0x6644a940bd8076 0x7e40be8a2709f2 0xfd43a08591206a)) (q (w 0xf3c84884f507fe 0x19fc063803b1816 0x6642b6832a8293 0x22b40838ec109f2) (w 0x292c05e8149025a 0x2f601d80c70462 0x143429784b50931 0x156c0828e2317de))))) (q (q (q (q (w 0xabc68b82c72172 0x44c8a14165879e 0x2f40b2901b0516 0xec52582af018e) (w 0x2a545558a048227 0xabc1a181f50d02 0x44a4083912c82cb 0x5940a4901b025a)) (q (w 0x292c15781131816 0x2f601d80c7017a 0x18bc3f4844d0b11 0x52624382f88227) (w 0x14346058ef91252 0x351415787e90226 0xec05e8a4b0c5e 0x1d24700403b818e))) (q (q (w 0x2a05ec03b151a 0x31e17e8da5020a 0xbf417f828d1331 0xbe2089c1a11a0a) (w 0x5960be8e9d1b1e 0x5940c98d8105f5 0x3ae458541658cfe 0x2c01382428463)) (q (w 0x3b5a145c2ad05e6 0x225c3f343cf804e 0x13ce11f87e6890f 0x18f22adc55f1925) (w 0x1cf4240456d8646 0x168647e847e8b13 0x18522d2c2a702f9 0x3c4c3f541498292)))) (q (q (q (w 0x185626f8c768bc7 0x30b231ec27717a5 0x104236cc62f11c2 0x401a38ac3930e56) (w 0x18c450f472b8136 0x20946b287f48e83 0x202457487ce8ea7 0xa40d647579006)) (q (w 0xcdc3328e028ee7 0x22ec37188eb139e 0x8fa332c50303b6 0x21423c7cd791f1a) (w 0x370a3d3c15f10e6 0x42a3e8c4971d12 0xbe47098ec31d12 0xc7c7438eef1d3a))) (q (q (w 0x20960e891168fd3 0x21461bc832317d1 0x35ca44ac17f1f49 0xde46f788510646) (w 0x1f1447a8832914f 0x1af2470c6850fba 0x3aa476e48f5967a 0x5fc37348fd83ea)) (q (w 0x26a616b83269243 0x275617f824522a5 0x27a6122825322a5 0xdc479a89d506dd) (w 0x27be0778aee93ab 0x27f618d8e290cbd 0x5fc36289ef05f5 0x27c6aa86eb0efa))))))) (q (q (q (q (q (q (w 0x2a9c8a4851093df 0xbf44fb8e9d0386 0x28060d085cf1a0a 0x2816060807702d5) (w 0x15a2212c3f30849 0x13f42254a0d9a52 0x28962e48cc88897 0x58a518c1c30839)) (q (w 0x29160468a439f8a 0x292e18d8e291ec1 0x17c461c85b717a9 0x5dc2af832116d6) (w 0x116c069899a94ab 0x640d98d0094af 0x8a411380cb00a2 0x1b14487816302c2))) (q (q (w 0x171c52741b3858a 0x31650280c4858b 0xb12502c639155d 0xdc2527cad3042e) (w 0x6ce38d83730366 0x3c408a80c902bd 0x1c6c487905a8193 0x2a3608c815c950f)) (q (w 0x103411383c71cc5 0x2ace1fe89f8954f 0x27262e681f51391 0x1640aa846f05a1) (w 0x4bc0048347068a 0x11be129886285a3 0x64c17b828b05f5 0x3f22431c5cd03ea)))) (q (q (q (w 0x130e33f85b30986 0x27e2481c0ef1205 0xab475f4acf9da2 0x1b441768f5895a3) (w 0xab419f8bc295d3 0x8f4030824295ef 0x17340f982f31d3a 0x2bf62e0823a80c3)) (q (w 0xbec17c819f2295 0x354c4888c049637 0x43ec60d89289223 0x2cf621a87ac9663) (w 0x2a8e33f81a51545 0x20b25a9c67511dd 0x20f426c89171282 0x353c33c87e70fae))) (q (q (w 0x143c107826720ee 0x18e4317817d0716 0x351c2af8b530c76 0x19fc2f98ad30bde) (w 0x1a3441f88ef129e 0x3b542594941902a 0x157c2f881c30cc2 0x15746e94b698cfe)) (q (w 0x1a3441f88ef129e 0x290a5bac8151282 0x40f407b880503b6 0x19e43f3883d098a) (w 0x17c412282670986 0x19fc3df808f16ea 0x1a3441f88ef129e 0x2dd640a84ff1046))))) (q (q (q (q (w 0x2d2621184211691 0x2dee4778f390ce9 0x1fcc686815b1075 0x122c24482fb0a76) (w 0x18e43f3866116d2 0x32040de826d0386 0x20fc33f855f0be2 0x145c734415b8d1a)) (q (w 0x39c4206883b0022 0x1abc4718a35016a 0x1af4360817f133e 0x104c33f8f470dce) (w 0x532008c3a7011e 0x1264587845701b6 0xb1c0b6801101de 0x374c3f387e516e2))) (q (q (w 0x91410a82670cf2 0x18bc420861b0cfe 0x2dd427e882d0f7e 0x37fc5bd815b02fa) (w 0x25044a788ef0c72 0x3f6c40a868d107e 0x2504346883f0cfe 0x23bc33a881511de)) (q (w 0x21404f84868023 0x1f9433b40db8cfe 0x2054346883f14fe 0x5364a7801111de) (w 0x20144e78c9d17d1 0x32140b182970d7a 0x1fcc420808f01ea 0x2dac17f883b0a06)))) (q (q (q (w 0x25c476a83b10a66 0xe2c42085110f7e 0x18e4317817d1bfe 0x1cd42f4814d0c76) (w 0x16e42cb894f0cfe 0x20fc2d5883d0b6e 0x23bc00888150d1a 0x157c60e85f4829b)) (q (w 0x1d0c60b415b8cfe 0x20b43eb896314a6 0x1fcc48b8b5f09b2 0x196c18d855d0cee) (w 0x46c48244878cbe 0x20144208517852e 0x13043eb83450c26 0x19dc3f984ed098a))) (q (q (w 0x23bc17f82cf0636 0x19da357cf39129e 0x208c27f86af2042 0x20f479c848717aa) (w 0x1a3441f85b70b56 0x20544a788ef0022 0x1abe6af8822890f 0x12c441d8091093e)) (q (w 0x14d43f386610f7e 0x70c13f838b0a22 0x18e431781bd04da 0x5f42af815b0bea) (w 0x5342d5867f090e 0x1a3441f85b90b6e 0x253c4778011102a 0x53636291348023)))))) (q (q (q (q (q (w 0xa341c6890905cd 0x10d425f415b8a76 0x1cd62818852890f 0x1a022d4d04d0b51) (w 0xfd41ee47438022 0x250611487e69213 0x294e1338d071449 0x29fe3df8f231079)) (q (w 0x2da632d8f3902f9 0x2dd641f868d1029 0x20f4420875d0fe5 0x363c5f4475d9076) (w 0x15d4281884096f7 0x201441e81db1076 0x301633c88ee97eb 0x2bfa605c7ef02c5))) (q (q (w 0x3be43ae4c1d8022 0x77c0eb85a89887 0x5421c8b3a83bf 0x89423e81b5012e) (w 0x243c39c87951176 0x76c5fa876b0eca 0x2dd42e9894f0c92 0x20f44208503065a)) (q (w 0x1e6200ac83b0726 0x20b45a188410c5e 0x208c4a7849f11de 0x19e0338ac6812f) (w 0x19c45e241b583fa 0xc8446c47998c5e 0x183c16780e702fa 0x310c4a788ef1276)))) (q (q (q (w 0x253c324865d05fe 0x36bc2e285c70ba6 0x20145ba85c90fce 0x19e0338d8491b3) (w 0x19c6c78ef717d1 0x2dd42e287990b72 0x19e00888ef129e 0x2994146842d1ac1)) (q (w 0xbfc033893b0c1e 0x16e43cc865d11b2 0x253c24f88ef0022 0xe4c2e48daf0b8a) (w 0x2dd42e3883b1046 0x46448182fa80cf 0x6f40da834717d2 0xe4c2e485c502ee))) (q (q (w 0x2dd42e3883b1046 0x3c2c0b041b58022 0x27c46cc28d0232 0x5f41078343068e) (w 0x195c4208503036a 0x37b45a9861b0c5e 0x20ec4a7849f11de 0x1f9c2e2883d0b8e)) (q (w 0x6d60338b750b92 0x6d44028c210029 0x25c03385f7048a 0xe9c1df84b11046) (w 0x127c4778385070e 0x171c41d8daf129e 0x17243f385c5107a 0x266a00acb750e86))))) (q (q (q (q (w 0x147c0ee809d0722 0x243c3ca82250452 0x1e043b587650866 0x19e28183cd0ae6) (w 0x27641689170cf1 0x171441e829900ce 0x91447785b707c6 0x1f9c2e3883b0312)) (q (w 0x15ca033cb750b92 0x271c114851f0812 0x1e1c3c1890f0eb2 0x1fcc0c480670c02) (w 0x140c2e487e71382 0x171441e85c71076 0x272033c24516ea 0x1e0c4e38573079a))) (q (q (w 0x17dc033828d0c02 0xe2c42085b70a06 0x18e431786530cae 0x20ec4a788ef0c36) (w 0x1d0c2e2883d0b8e 0x323a033c01516ea 0x2f541c5809708d6 0x540338b530b6e)) (q (w 0x36bc4a788ef0022 0x171441e85c71076 0x19d200acb750e86 0x2dd44a785f70ca6) (w 0x19e47780150b2e 0x2760c482970efd 0x76c04e852d0fe5 0x140c12287e7100a)))) (q (q (q (w 0x89a0dac83b1082 0x18043c3890f138a 0x9145ba828d1f9e 0x208c25889bc83bb) (w 0x26b41e3882d085a 0x1e542bc8e7d0bfe 0x1b8c37289cf133e 0x27043f98189044a)) (q (w 0x17243f3801103ba 0x195c31d861b048a 0x2d4c31788410a06 0x23bc00a859700ce) (w 0x20f42e3883b129e 0x7765ba87430b8a 0x6d40ee81d117d1 0x20f430d862f0cae))) (q (q (w 0x2dd42e385c90b8a 0x165c0338b530c76 0x23bc4a78743002a 0x1b144e28ff8836b) (w 0x3f3c3008787121e 0x140c0da89c1051a 0x18ec31786571082 0x19c1228b530c36)) (q (w 0x20f43f380150b2e 0x171c2e285c91076 0x2dd44a788ef0e86 0x2dd42f38742802b) (w 0x24444164067802a 0x28545a4883b1082 0x2dd44a788ef1bd2 0x2ab441d41b58826))))))))) (q (q (q (q (q (q (q (q (w 0x15cc280809703bb 0xf342068729139e 0x316c41e8413105a 0x17842cb88ef0842) (w 0x37fc2578823036a 0x127c3f28067129e 0x316c51e801516ea 0x446ff842108ca)) (q (w 0x543f28b7511de 0x17fc44f878680cf 0x10b408c861b0a06 0x133c6118673107a) (w 0xff467a8011170e 0x10ac6168841084e 0x25e4a788ef16ea 0x19c21383fd0cf1))) (q (q (w 0x541dc87e511de 0x17845a181dc80cf 0x12bc411849f0b2e 0x316c51e882d107a) (w 0x210400887e50842 0x37fc232846d0c1e 0x23bc4a78b75002a 0x23bc00a8dff1426)) (q (w 0x307428641b596ea 0x6d62108c5b036a 0x2dd44778067138a 0x6d44774067802a) (w 0x5f20dacb75002a 0x23bc133826d1bf6 0x17c20eecb75129e 0x109c1fe81dd191a)))) (q (q (q (w 0x19c3f385c9036a 0x2dd400a87e50772 0x8aa00ac8ef129e 0xa5c2d0406791ce) (w 0x776290850c836b 0x2abc14cce2d0cb5 0x16dc2d58a3c874f 0x186c28187808773)) (q (w 0x11545b2865b1076 0x210441e8597070e 0x253c00a89430a22 0x16dc1ef8009078e) (w 0x19e2235c8ef0b56 0x114228fc8ef09d2 0x3012228c6391c02 0x17142c68b3f07ea))) (q (q (w 0x464479452191de 0x14b62678ce5078e 0x442d0c09f22a9 0x321c2fb472996ea) (w 0x9e413f8b688e87 0x13941c5855d0e86 0x545ba894f09d2 0x261c330477f91de)) (q (w 0x13941c5855d0e86 0x545ba894f09d2 0x20123c0c77f11de 0x2dd42e98be90eba) (w 0x1f4a3aec94f0c92 0x1e5448d89f5205a 0x1ba4077811b133e 0x291488b86e30dca))))) (q (q (q (q (w 0x5400881db1176 0xd1a3e9c5030e52 0x1f4c402834311b2 0x186c33082ff0eba) (w 0x1e040bd820f1856 0x1f9c57f883b0a06 0x210427687290022 0x9144a188df107a)) (q (w 0x13941c5855d0e86 0x545ba894f09d2 0x1d76477877f0f7e 0x1d742e48c871a8d) (w 0x13a4272838b0aba 0x23bc4a7801516ea 0x10b447a8aee8ebb 0x208c24d849501de))) (q (q (w 0x20f441d85031922 0x21040088f491bd2 0x186c1d888ef1286 0x104c21187bf0cb6) (w 0x544a78b750aba 0x1dfc2f386808eff 0x15743ae865b0ce2 0x4427484e50716)) (q (w 0x23bc4a78b75002a 0x1b6454a8bc48ebb 0x23bc0088385070e 0x2dd400a894f0eba) (w 0x16e428f838a8db3 0x2f9432d817d0c72 0x544a78b6b11de 0x2d2404b451f96ea)))) (q (q (q (w 0x15442f4883b0a1e 0x1b642968c2f0a3e 0x44394894f16ea 0x25e20988ef0eba) (w 0x133c557862f13a5 0x354c1e3883b199a 0x311c36088e3081a 0x4420980970fe6)) (q (w 0x1ca44a78b75002a 0x25e23b875d11de 0x2b4c46f85b70f31 0x14b65578a050aa2) (w 0x238c2418b4b0821 0x40c35f86c10e72 0x46457d45e9988e 0x1dfe2678ce5078e))) (q (q (w 0x134a3c0c5ab1fbd 0x14641e3875b21f2 0x1e0441e85030e2a 0x1dfc61788410a1e) (w 0x1fcc36c851f0a7e 0x14b441d83930bd2 0x2dd400a8477012e 0x1d740088729129e)) (q (w 0x107c269409791de 0x58407781190936 0x1e0c36288e302c6 0x33c441e441f8f0e) (w 0x140457f883b0a06 0x2dd447780110bfe 0x14b633b88ee8a3f 0x1e042168d191079)))))) (q (q (q (q (q (w 0x1574716883b0a1e 0x107c5ba866120be 0x186c00880150e52 0x208c296862f1082) (w 0x253c477875d012e 0x10b4235851e8bd3 0x19e42db83b90716 0x18bc42085e90caa)) (q (w 0x107c296861b0c72 0x2dd400a80971046 0x1d740088729129e 0x1ca4605409791de) (w 0x253c5ba801516d6 0x104c46f9086883f 0x1b044718d530822 0x1ca44778393083e))) (q (q (w 0x253c5ba855f012e 0x2a945fe8510883f 0x11ae2af89430b8e 0x11ac411841f1075) (w 0x23bc00a8b75129e 0x58c4a28410883f 0x1fcc41e80f5079a 0x18e45b1838d105a)) (q (w 0x4420f8bfd143e 0x250c5b580970e52 0x253c00a8b750abe 0x3a4c0be441f91de) (w 0x23bc79c867688d7 0x107c5ba88ef08d6 0x10d45b1882288d7 0x253c00a865a8a3f)))) (q (q (q (w 0x23946f9883c8a5b 0x14b42ae8b5f12c6 0x1ca44a78b7511de 0x11ac26c8097105a) (w 0xa0c472883c8a5b 0x2dd45af838b12c6 0x136404b882d0e52 0x18ec0be846b0c72)) (q (w 0x107c477894f0a5a 0xf1c28f8a608bd3 0x14845b88fc90a02 0x5400885c51b36) (w 0x186c26c8097105a 0x5f423586710c72 0x18bc420841f0c76 0x17a42ae88ef0a5a))) (q (q (w 0x1d0a28fcb75129e 0x10d44118bbf1b66 0x2bfc41d850314c2 0x5f430d80150022) (w 0x1574420841f0c76 0x14b43178b750bd2 0x4641e6894f11de 0x20f44728129100a)) (q (w 0x1ca423584d90a3e 0x25ac008c097105a 0x20144eb87d6802b 0x200a04bc011102a) (w 0x374a20fd1110f4e 0xfcc566446b8b56 0x99c6b5451f8b1a 0xa0c33c45218b92))))) (q (q (q (q (w 0x64c6e742838b72 0x2140b0452d8642 0x159e0e385668bd3 0x177236cc4a915d9) (w 0x137c58945dd84ba 0x1ca648d815e8e2b 0x9023a1c1eb2049 0x120a3aec67f1246)) (q (w 0x44458477f8e7a 0x57423d84108f03 0x19fc705447b8e5e 0x1e9e52f87e68f33) (w 0x41823e9cd1f0f51 0x137426d84bf07a6 0x28cc1ca838f127e 0xe561e6874f0f52))) (q (q (w 0x38c4562835306f1 0xe5621a839486a7 0x3cc49f84ad2115 0x47453387a9145e) (w 0x300433043d389be 0x22d40ae48d985f6 0x22d6501843682bb 0x239e2aa85c70be9)) (q (w 0x23be0f382631ad1 0x23a247ac3232131 0x26a43304903926e 0x1a1453849118cb6) (w 0x19b445745998b32 0x1dcc11e466d84a2 0x27c5214773847e 0xae249bc1d1115f)))) (q (q (q (w 0x4644c940e781ce 0x30845bd494f94ce 0x1a624c3c20f042e 0xb94174835d019a) (w 0x95c38d870106de 0x26a6586867d04b6 0x3faa34cc2c10d31 0x165c3bd49f582f6)) (q (w 0x3f646b8477b8c36 0x284e2818df49407 0x3d8212cc30504b1 0xb747d24a6194b6) (w 0x3d8464c905e94e3 0x264c2d58ae0954b 0x349a556cfd91b1e 0x2b860238ac792f6))) (q (q (w 0x17d245ac3cd1169 0x34947664aed9bfe 0x17da57dc3450c32 0x3942294b139bfe) (w 0x2672229c467098e 0xcec026801303ae 0x22c448d8a6702c2 0x1c92026c7a911d6)) (q (w 0x428259dc417082a 0xdf41bd8b438386 0x82c165899c9693 0x32408a81b9001e) (w 0x3e0b1811706e6 0x42064c61d14f9 0x142c66a411586f6 0x133c09c84d0822f))))))) (q (q (q (q (q (q (w 0x6e685983788273 0x35a2165c05d0475 0x10d464a88291b32 0x1804302861b085a) (w 0x213c3d5850312fe 0x38c476e88330022 0x215c287813700ca 0x2c14682ed1d3a)) (q (w 0x64c6708343115a 0x67c57981a11092 0xc5489c8828899f 0x4440d88590162) (w 0x27d4005861b05ae 0x5f40f98db71ca6 0x133c0fa81e7045a 0x2bca267c19f0326))) (q (q (w 0x31044144a7d833e 0x222c59e87ad071a 0x1eb47eb845c8f5b 0x23f43ee884f09be) (w 0x2c09b812f1066 0x21240bf80e305da 0x67c53e811910b6 0x22b40d0850f10ae)) (q (w 0xc7c22e40e3899e 0x257440d47ad8022 0x1f74742824504c6 0x9144ae4b4b83ce) (w 0x19fc1a98d691036 0x2d2c0f387dd01c6 0x41a4781800b00ba 0x133c42d819f14fa)))) (q (q (q (w 0x262a071c1e70686 0x206c08788591d42 0xbfc18c82d70636 0x137c58d87dd10b6) (w 0x24b400581351066 0x64c0718e9d02fa 0x41a43ee84cf10b6 0x3b6a071c19f14fa)) (q (w 0x38c17d44cf9d46 0x20a43a3848689bf 0x20cc5f588b1079a 0x2bcc4278119026e) (w 0x13e442b85cf0b9a 0x38c3688009000a 0x248c586881a8fbb 0xbfc3ee823d048a))) (q (q (w 0x7cc26f82fd0546 0x3a6c1a347dd81c6 0xa8c3ee80111246 0x137c0f980e305fa) (w 0x373c4778f048fbb 0x25b4000492d8cfe 0x38c1518923125a 0x42f24aec0e31562)) (q (w 0x262e77087ab12fe 0xbfc0088f990479 0x257440d84df01c6 0xb341f4862a94fb) (w 0x15d42bc86630c02 0x954887850306de 0x21244bf871b138e 0x1eac33e8437161a))))) (q (q (q (q (w 0x144474e8d31035e 0x7440fa81e7109e 0x225c05187c514fa 0x2c151828d10ae) (w 0x206c00887dd055a 0x216426f82ff12ba 0x31c212ac0e309f2 0x1eac4bf90bd0546)) (q (w 0x17342e7895d0022 0xa3407184f904aa 0x4642f4823a8c57 0x18ac0f383471316) (w 0x173c2e688b11236 0xa3407184f904aa 0x9564ae80110546 0x28c1a383410f89))) (q (q (w 0x246c58682450476 0x257440d80111162 0xc840be81e705fe 0x2c15184df04aa) (w 0x95607187dd055a 0xbf21a0cdc118e1 0xdba071c0e304aa 0x246c388800f801e)) (q (w 0x2214533804b0d6a 0x206c008896b1162 0x8ec0f980c684ab 0x25ac25480851052) (w 0xbc417f80ef04aa 0x440e180e305de 0x137e0be8859063a 0x952315c1f31b1d)))) (q (q (q (w 0x18ac06388290952 0x3bc42c84df0632 0x38c17782f105fe 0x79c1a142f19df2) (w 0x38c17782f109bf 0x18ae0088a6685e3 0xbcc121805d0515 0x8ec491862a8517)) (q (w 0x1f161a3811900ba 0x8ec49180111315 0x17343e28cf9004e 0xa8c179828b0b9e) (w 0xd0c4568347051a 0x28aa145c0e301de 0x2f1c0d080e10a1a 0x4323eec1f303ea))) (q (q (w 0x8d40138cf9018e 0x9524aec0e303e6 0x20a4254881b062a 0x33e4491810704ab) (w 0x3bc12082f70546 0x38c17881f310b2 0x952254c28b12ba 0x67c00584cf0162)) (q (w 0x7cc42c80ef0952 0x95614580e305e2 0x117441483951065 0x31c40838bc310b6) (w 0xab41518cf9067e 0x95433f823705ee 0x7cc42787dd10ae 0x38c14581f503ce)))))) (q (q (q (q (q (w 0x26dc28c423785e2 0x1eac53b8795093e 0x186212ac3930a06 0x215c1578bc701c2) (w 0x173c503884904aa 0x8dc17880e301de 0x1f74568800a81c3 0xa2e17880e31d82)) (q (w 0x21240d08d351af5 0xbc407180ef04aa 0x215c2888477046e 0x20a442780e10516) (w 0x2a070c0e3144e 0x17340fa8ad1079e 0x44070428b81c6 0x133c17b40e18516))) (q (q (w 0xbc40718cf90016 0xbdc7538e9c8517 0x38c718828b005a 0x386070823705e2) (w 0x1f1211bc0110f51 0x38407180ef03e6 0xa2e17882f70546 0x38c1798f5901c1)) (q (w 0xc1c3ff40e18516 0x2af43e740e3901e 0x6cc33e428b8faa 0x4433e840105e3) (w 0xbc600882f11026 0xe5641981291015 0x25b2200cfc71bc1 0x11760088e111ee2)))) (q (q (q (w 0x2a12254c32906f1 0x13b40b444cf852e 0x15fe2bf8d848f8b 0x24b23eac8ed1151) (w 0x23bc72b81790326 0xc641a947dd8cfe 0x98c0f3877086a7 0x1f723b8c67f1c62)) (q (w 0xd4c3b8817d04d2 0x38cc79b800a8fbb 0x64c36848498cfe 0x18045e487c890af) (w 0x8dc586899f062a 0x255c3e187c10a06 0x215c005802f10c6 0x1f1c4248245038e))) (q (q (w 0x2f1c17d828d055a 0x64c3dd801105ee 0x1a6c1068fc09093 0x15d4300836f07a2) (w 0x267c3888fed01e2 0x2214281896b139e 0xa343e387c1046e 0x372c17e84f91402)) (q (w 0x1f243dd8011001a 0x2fba106c7c3010a 0x8340058bf1021a 0x225c0e881f303ea) (w 0xbfc6c083210386 0x5e433f87dd1092 0x3dea086c193035e 0x15a2106c8a90236))))) (q (q (q (q (w 0xd2c0ba47bb877e 0x254504869b0672 0x299c0b080fb01fe 0x4433e86a70d8a) (w 0x3eb40b047dd86d2 0x3fc1808303069a 0x25ac58687a50d8a 0x21261b480110cfa)) (q (w 0xd5c19c834b0d2d 0x3d7c806485782b2 0x282442b8a670e3a 0xda4008867d0d4e) (w 0xd3418180950136 0x1c441b883731092 0x21261b48011110a 0x1f740b9820b0099))) (q (q (w 0x1b140af80fb1092 0x5ce1b480110cfa 0x6dc172832f06dd 0x6c61b480110362) (w 0x2409a8ae310dd 0x449c5e582b88fbb 0x3c6242bc347068a 0xc14599486383a2)) (q (w 0x19dc52d8be891db 0x257607a89b4925b 0x3e9a4c5c08d0dcd 0x1741a349b58fca) (w 0x3aec052c0a5136f 0x5f41bc8e31041e 0x280617780270546 0x37bc75d88750149)))) (q (q (q (w 0x280475380271402 0xe1c1df907e814b 0xa8c1578ef10ad2 0x330c7b48d7890eb) (w 0x140c6034a018546 0x29f677790f294b7 0x40bc086801115a9 0x3cdc3ae83cf2142)) (q (w 0x399c17980ef0546 0x436177867f2296 0x3af4276813302a1 0x13b46ee43cf817e) (w 0x9ec1e7816b0176 0xf3e357883a8177 0x2ea453381fd1155 0x25aa144c0110512))) (q (q (w 0x32f463946af938a 0x290c35f81d10e72 0x5a43f3809f02c6 0x91424f8289189e) (w 0xa2405d84fe8513 0xe147338177039e 0x5aa05dc3bf1daa 0xd1c33c80bf028e)) (q (w 0x3148508217042a 0x2fc75d8378817f 0x43240b440bf8546 0x405c1bc837b2112) (w 0x131427f4289808e 0x2ac608c862a9157 0x2fc14480112029 0x3bc405d80bf82fa)))))))) (q (q (q (q (q (w 0xbcc07782af077e 0x43401081071cce 0xe1c07682ef1daa 0x2ee15182ad2296) (w 0x19843228563017d 0x399c07780bb0cbe 0xbbc76a810d0042 0x2ee151914b070e)) (q (w 0x147a05fc3c32051 0x43aa4bbc67f12ee 0x2b8e3f38ad18022 0x260258dc0111ab5) (w 0xde442b8c4f1d76 0x215e15182ad055e 0x2c6a4c0c7a11ab5 0x43417780ef10ae))) (q (q (w 0x1f9c8a5810709fe 0x71c0be4857821a 0x362c1bc8e3f1667 0x1fa439c87a10902) (w 0x356c7a380110d7e 0xbbc07782a30726 0x208c15781070a1e 0x19fc42b81071076)) (q (w 0x215e8a5810d0fce 0x4ea4b0c9611075 0x2f745de891716be 0x2d4e80e90209697) (w 0x15443f38b4b1301 0x3f0c2ac851102fa 0x43405d88570a7a 0xa8c15682af0cfe)))) (q (q (q (w 0x452c01782f301de 0x1154232865e8177 0x1e84533410d9d3e 0x434268811901de) (w 0x2d4c15782ad0546 0x2ec177914b020e 0x11943f4862a88cb 0x2d4c08684d10232)) (q (w 0x3bc15182ad055e 0x2ec177914b020e 0x1fa45588bc2821b 0x15f43394465952a) (w 0x15f626884d313a6 0x11541a3858b09ad 0x27e222ac57d1da6 0x15f681086710992))) (q (q (w 0x15f433c8ffb0ced 0x19e222ac455067e 0x155c48b8b4707ee 0x11547aa85110a72) (w 0xabc340810d08ca 0xbbc17980ef055a 0x452c05d802f020e 0x43612889e6805f)) (q (w 0x228c4918af70475 0xbcc3f382a3055e 0x452c08382ef1cce 0x2f0a1fbc02f0176) (w 0x3bc15682af17f2 0x228c00880bb020e 0xbcc01783f70fce 0xbe177914b1cce))))) (q (q (q (q (w 0x210441182551079 0x228c34085cf1076 0x3bc0088ad10fce 0x41c1778e6705e6) (w 0x2ee15780bb2296 0x1af424f899f18d9 0x10d404681631202 0x2104411882d0f7e)) (q (w 0xa343f383791d76 0x41c157802f01de 0xbbc8a580bb1c5e 0x2c843e5402f8546) (w 0xfcc55940bb90b6 0x464023862a84ab 0x1f021fbc17715b2 0x2343e187c714b6))) (q (q (w 0x11c008827f002a 0x16dc21085f688ab 0x73c1e089f10082 0x9b422a87e68083) (w 0x2dac32e861b0082 0xa341fb817d0abe 0xbcc07782a3055e 0x106177802f000a)) (q (w 0x34ea1fbc1f31401 0xabc28880410b8e 0x316c82f404185e6 0x16ac4fc850f07b2) (w 0xabc02081f913a2 0x42a020c2ef005e 0x29f4571442197aa 0xbc17983f7154a)))) (q (q (q (w 0xa8c17782af0082 0x20d46a188308083 0x11966a187da88ab 0x115622a811d0fbe) (w 0x11543ec811d105d 0x4411b8a67133e 0x20fc5918bb288ab 0x2bca2bec011102a)) (q (w 0x162e0178005026e 0x1974315c61b08a9 0x18ac64a4673838e 0x8ec5d7867310ea) (w 0xa8c1468e2f12b2 0x7cc17782f301de 0x104157858b005e 0x21405280148b17))) (w 0xac0ef0b16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117014766332076160),(1,220453289410566),(7,6491079259500535909039779680010250),(8,1572993),(10,75264266189510909841760407),(15,62871522110316105037914252),(18,13356040329),(23,9187320822455002652810),(28,5679728347962234942314914181677062),(29,133605495619799),(30,4888595568657767060404891605606545),(31,4888650044064419881129710902706310),(32,9187564019034172579991),(35,139104932995265),(38,316944991036607071517747134482),(48,581888342498510284646044065931),(51,1508731716511252494),(64,66498447215172375098327184),(69,10035389090457605701639),(75,1441257446358351928),(78,2353044271366085089298874074783786),(84,11678122127),(85,14362787991),(88,968376736571383955),(93,9298239956233342238746),(94,69521425977625283500105928),(95,11142914389993918423082),(97,53198934889708114599313542),(98,62871226962413673457500296),(99,7932924208295196278922),(100,4722929499351238410332),(109,8228090131721684828175),(112,1080966727188471920),(113,9150449853946866901047),(115,1089987120515678387),(134,111225787599529898595065903),(135,134156727574675),(136,4612194984013112664081),(137,4685689757393953524971057843757082),(138,12349341825),(139,73450914551757489952866442),(149,3320675157441081655311),(150,1094477526070435974),(156,67103500542408130997485714),(158,119859250954395),(159,76473745663680668939722921),(162,1080992568060379280),(164,604188189753717388217981264050),(166,238050106368029),(169,30790016950310),(173,39549238965611698111415454535896195094),(174,166577756618766),(178,67404514350054094482522262),(183,8892127876880121692304),(184,247724370938871822),(185,3947895998188907462682),(186,222104838832168),(193,30790016974895),(199,10847144907794660253719),(202,8539496120686536751460355525763110),(216,792375319292005981896594251817),(217,15975456864322124636174),(218,284752808613771781502900035606),(220,8855306451275885166736),(230,15637487750),(234,32340684347767820887670790),(236,134705141162158),(238,131407344902371),(239,2515296122368783587787465577086982),(240,17531121683048928624328710),(241,777516413555760094553181634604),(256,8633913996085943459883),(259,18438258805648117498970122),(262,4611951758295139794958),(273,130845172359183),(280,6899906535768945041547),(283,3408064),(298,1090000316467355818),(300,792353563128780953340575490103),(303,33851841631294956146851856),(321,1139543212648145069),(322,4868293345967603203088656224075916),(323,119855357845521),(324,5132066182201007444082979950100624),(325,104580127014836859749089308),(332,75264635318068610969821394),(336,27716173838),(338,828762948898177171),(340,102816485163155),(349,599232499111769452597506064552),(354,1121528813870252208),(355,121510666248348),(357,6494042137350181707915),(360,990911227583766667),(376,8043645193030948216846),(378,19194560534),(388,11437526317883373985814),(395,6899911046516069245103),(416,76473708765688922161750188),(425,869297544702107823),(426,38690238179429178918953002),(427,213858702778378),(433,8929093428670369226921),(435,37478951172067865624117276),(438,1441237651054665784),(443,869295894763380881),(447,71939019191277631579668631),(449,106115221545105),(458,1080983769819512859),(467,75264635367608206870896850),(475,497712046973484638866670493838),(476,76473450488743995547279570),(478,138554573168781),(481,1080969473349263407),(484,3357685765020355543046),(487,126458199212046),(489,38690238458685343916294173),(502,183624683593798),(507,72844680538322124993249419),(512,911196413096856003053766893616),(517,34458333921665899053891631),(526,8929061902373466005673),(527,1288149352678916118),(528,9187455941986816770182),(530,131955422748872),(532,16107839632),(533,14295900304),(535,27506272503542194532073478),(539,3473536),(549,8486488680434569994374),(552,42041886293353041494943673797511373000),(553,121510397894811),(554,4908922549543368073598100658602006),(558,136355683606657),(560,7627107077052457967525339045756980),(562,916146356987535491015058538524),(565,1139543212648177864),(567,1360149213027319825),(573,129667846083137943130816526),(579,12765664862997775466522),(582,14564253847),(596,9150454355355659272360),(605,133603213631627),(609,9335110969819709972653),(615,4722884429266077171738),(623,102816284008621),(624,8929264569304701395113),(625,3431499767861029175324),(629,121510733349021),(633,1071953479747092526),(635,138553297944732),(636,1094477526070509718),(642,111829918476942290041921591),(644,73450730043780507719344328),(651,4243142982560129671197),(654,13208337187767973240879),(655,8781713157805590659281),(656,132503701938349),(657,11807033199945849511984),(661,8892402600856377434251),(662,9187482952041386860713),(676,8781708621766947348622),(678,139104597270685),(685,1121528812863496361),(691,1117024664621465777),(693,5111781311226268831380319266767016),(694,1121515068766822581),(702,111230473644551600002105391),(703,9335151511013657239690),(706,15906463915),(708,1932092624492609558),(716,563013732679901244),(720,16175054863),(721,1085494518957400233),(722,1094475326778867880),(724,307042983687456023622700843014),(736,75264635363083714307678375),(749,13577853039093062697008),(750,111225898279994890608189457),(753,69520097636370898410143791),(756,19194306586),(758,9187564043226113040535),(778,4612095886679368613917),(786,16175054954),(788,297140974715081595626671513649),(790,921139219441970303187357696050),(798,75264524673627467636285613),(800,1139547061408899245),(802,9298262511619103187123),(807,109412398870107956040917039),(808,601710798259604159010306146443),(812,75264524673640662379733168),(818,21436337017990776510984055863848067086),(822,508942495779250218),(830,3539072),(839,213856219643910),(840,13651153631026661179442),(841,216055242899462),(842,218254266155014),(843,213308745809960),(844,34456636623030742931537938),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,3449143),(849,8855301925680856891440),(850,1292559484488826894),(851,3547451),(852,10589007627788848300124),(854,147885521977350),(855,79173427519510),(856,3514641),(858,3514649),(859,211692274780913678),(860,9335137996364538454189),(861,316950432973831394361021521968),(865,8590147598),(866,3547423),(867,1058442681200550027),(868,218256548134952),(869,220455571390504),(870,3187043),(871,3186983),(872,1004405532986228875),(873,3186987),(874,4722848400468722704410),(876,188024609235026),(877,3318099),(878,32038452888361113923944458),(880,38688024574640084908064782),(883,216198623187353614),(885,316946806048744545341571121166),(886,139104597401773),(888,3186995),(891,316949224343213723158590046230),(893,16624574910307145563291670),(896,3547447),(897,3383611),(898,576493741612089370),(901,563016481593065532),(902,8781708637711677890730),(903,136355885244595),(906,8965694149300729634845),(908,1059731987519132603201716969498),(909,3547457),(910,576491542320398358),(911,4206317070399232901192),(912,1139547611231568050),(913,222656742391880),(914,224306009833544),(916,28789915670),(917,34456525915544701768949770),(918,2744448),(919,3514703),(922,9150638968851158327395),(923,186368428949510),(924,3449175),(926,3514711),(928,1121529912375287977),(929,8781708621217057087630),(931,3514715),(932,8486502194534135013576),(933,9335137999664885547210),(934,222654258888719),(935,4722776358269995270214),(936,4722848424660730306640),(937,69521130654015936266649614),(938,66524816007216),(939,70730204065627242857185294),(940,3481959),(942,8228117150570334437518),(944,136902151102624),(945,2973999),(947,157236270129181),(951,33853944816841031007174696),(952,8228117154419162079405),(953,71939572589096243238879400),(955,111230510555992018222112816),(956,4722911480554212614192),(957,7627097208897392872371151748735037),(959,1932092074401251350),(960,3506368),(967,596759038619039029267589882026),(969,12482994203),(970,3449191),(971,71939720181063231424790694),(972,616563963369134864528970277043),(973,10552672637127211581527),(975,8458366497383761163934009743867930),(976,16913399937),(978,70373106745392),(979,11677990938),(980,3408000),(981,3440768),(982,1135039059909337217),(983,28723617905),(984,70376864800818),(986,8966117539901095993546),(989,1080992019110371496),(994,1139532216457765008),(1000,8191327264458147324086),(1001,576524531696025650),(1002,1292601816491900957),(1006,1053964373293752467),(1009,86447494243329625943932975),(1010,14832836817),(1015,14362787863),(1024,117660226895895),(1030,39549279527957141547062042993867686055),(1042,770141927713751054),(1060,35738087776304),(1064,75264561364439886183399594),(1071,1094495120471548102),(1072,95667176218673),(1073,6309146801864008130574),(1074,3383583),(1075,2629919),(1076,132504104575136),(1077,2941231),(1078,136354877808745),(1079,8634076146023963771018),(1080,1292603466162077744),(1081,157236270161942),(1082,5111783786803820587637561634480296),(1083,4722659247634971279374),(1084,133603213615131),(1085,3449209),(1086,1094503917638443206),(1087,3383599),(1088,13872496542763753201752),(1089,1035947773545725979),(1090,3383424),(1091,4722911475605000609830),(1092,576527280542253112),(1093,4722884455657577693222),(1094,824256599686439062),(1095,100617260703894),(1096,576527280542384184),(1097,414381199000289302),(1098,891425033308082321392344514600),(1099,71937986182618902122774670),(1100,74962256325246109492125894),(1101,119311240405195),(1102,576522881690370096),(1103,29058351118),(1104,70374851567630),(1106,11142297321521979711530),(1107,75264561364439886183399599),(1108,1414199006430904349),(1109,122610379309211),(1110,133603213631658),(1111,26391433527318),(1112,3506304),(1113,2351232),(1114,576520133112717354),(1115,101167352135703),(1116,157236270161934),(1117,11142315338119512449038),(1118,1094477525801844870),(1119,282266651374322594358569009170),(1120,11437526296992653131814),(1121,1558304301049856059),(1122,70729023284838300075294767),(1123,12322934004626560786446),(1124,13577348635934796931113),(1125,623987673119892091971343695919),(1126,72846562326922064265871494),(1127,8892402629997260824749),(1128,1062978716488294539),(1129,20334198798),(1130,166588562423822),(1131,19193585678),(1132,75264192524140601371189414),(1133,139104596893867),(1134,9335147008513474568369),(1135,1139543212648366288),(1136,72544183234974736890994813),(1137,3481935),(1138,481935743770640398),(1139,1085494517749383337),(1140,13356005721448725102683),(1141,3416379),(1142,576496490122706958),(1143,1071962826737049773),(1144,37783101309053563839152154),(1145,43985431379982),(1146,1121529913448865973),(1147,3481903),(1148,1445686270402904086),(1149,157244792987695),(1150,8670987648018593210524),(1151,1292563883072208918),(1152,517963990832963598),(1153,10588994110392292360283),(1154,391843957598208026),(1155,69520134534379144305860742),(1156,121510666264714),(1157,2482304),(1158,4722830383871055749134),(1159,3547439),(1160,9187523502581048852648),(1161,106114617548960),(1162,1040432131183337622),(1163,139103053766856),(1164,3416445),(1165,3514655),(1166,136352327213111),(1167,136352328237113),(1168,752127529204236302),(1169,106114953126063),(1170,3800425643781877055505),(1171,213310893555784),(1172,1139547611231617208),(1173,869297544769192109),(1174,9335142493365686681770),(1175,12550815883),(1176,842269349062525062),(1177,842267148361449518),(1178,8781708627814328426662),(1179,94011465785366),(1180,132504104665263),(1181,1139547611231699122),(1182,1094504467595583658),(1183,3416411),(1184,1360182748199043086),(1185,1139547611231748312),(1186,2744607),(1187,43985162911758),(1188,69520318997290987234385962),(1189,16644055153),(1190,9335137991416534663313),(1191,842274847291605014),(1192,1085494517078286505),(1193,73450729886136376067539078),(1194,48384350666766),(1195,1044962120432017583),(1197,1134992872366907451),(1198,508942495712165935),(1199,13208413754460270542886),(1200,128658296430691),(1201,14631010331),(1202,74962293218737005958398120),(1203,1035930179346415643),(1204,576509136654090262),(1205,8590114830),(1206,16644964481),(1207,102816619602090),(1208,1085498366644265136),(1209,3481969),(1210,138553096110173),(1211,623994324019996187069093912748),(1212,86745039725285669549088794),(1213,136351858475181),(1214,11806492703664302841873),(1215,3449203),(1216,138554571612182),(1217,76171219038350535755694252),(1218,623994626362167563072124059817),(1219,76473745411448850015985837),(1220,9187577560622870315190),(1221,216198623187353617),(1222,8486484158686758821927),(1223,12550750259),(1224,4722911480553876947000),(1225,102816753819802),(1226,1094477525533655194),(1227,38688024574646132423393306),(1228,38688024574646132826062874),(1229,3099395317538511470598),(1230,1918659564040838266886),(1231,3416435),(1232,11142315338119445266446),(1233,9150639008432972570679),(1234,828762947891413043),(1235,71939720181062681064751242),(1236,2596457948735790275277428158292006),(1237,1441222253865304119),(1238,13208332681419566800943),(1239,3121467),(1240,1071985919098314891),(1241,1071985919098216587),(1242,1085498366912831664),(1243,102815746875531),(1244,102262299353139),(1245,16980344949),(1246,9335052420824927125704),(1247,8191340775256492564627),(1248,8486331036855090684078),(1249,9335174031210683580598),(1250,9664061455),(1251,3481963),(1252,1058448728514699406),(1253,11585073225236054728730),(1254,896339318646545811890508259356),(1255,3416427),(1256,1139543212648317098),(1258,96722588789161495926153276),(1259,11806492703664504242205),(1260,1094496219177746610),(1261,1085497268072218825),(1262,614091106047889049211570069672),(1263,14020088508102268911676),(1264,8929174493463661822102),(1265,8486502191235264069766),(1266,1094495120404332698),(1267,13577366650333239574576),(1268,8523224524998146662417),(1269,121510599164104),(1270,999919527894032538),(1271,3732416491816081467434044198608913),(1273,119311240364231),(1274,1139547611030438069),(1275,136352328261805),(1276,1090000867967975594),(1277,1135044011537080521),(1278,1121515066753458342),(1279,9187577558973267247304),(1281,1139547061408858297),(1282,9335174030110903435477),(1283,16040878255),(1284,17833685210871661313736710),(1285,1116998822675251360),(1286,72544146395566073649102998),(1287,136905573728361),(1288,8966176068551893532811),(1289,4722884456207602212906),(1290,1139547611231781084),(1291,6161789040199125565487),(1292,8966117539351138853014),(1293,133605831188693),(1294,1121530462063894697),(1295,136905573990569),(1296,999917328870744214),(1297,8154384215269987958920),(1298,1085463729074946190),(1299,118209782145162),(1300,19193847834),(1301,1094498968359362743),(1302,414381198463688726),(1303,563016481593032760),(1304,8929061901823307538601),(1305,576519582350270546),(1306,1071983718934585510),(1307,1099011915513651410),(1308,1292566082363932698),(1309,391846156889833501),(1310,8634076146574324023500),(1311,252231819058135054),(1312,9298244509318174343337),(1313,216198623455789070),(1314,216198623455789073),(1315,7505387856700126030729720984199195),(1316,8892402629997260972201),(1317,9187564043223428407462),(1318,13356179593),(1319,1121528813870252205),(1320,1085498363892015185),(1321,8892402627794412347534),(1322,75264524673629115225866409),(1323,28110587807869520008265734),(1324,72846562326914918312706221),(1325,4722888963655520280626),(1326,157234122432534),(1327,8590319642),(1328,75264524642088524738633898),(1329,9335124487216131956941),(1330,1099011914909311159),(1331,8590147606),(1332,8590385178),(1333,102815948316811),(1334,1035925232752582790),(1335,576493741612023834),(1336,59822521210098784730594229708680224808),(1337,70374851567638),(1338,9597616150),(1339,576517383058546710),(1340,71939757254709658328088714),(1341,69521204589670402100478086),(1343,8633724794874150387759),(1344,576509136654090295),(1345,8966176068551625236614),(1346,576493191252230170),(1347,1072111387911986405949902807054),(1348,128654537875499),(1349,8781690607368437637255),(1350,157240564826126),(1351,1121523865061089449),(1352,623996742240588306150480822446),(1353,8486331036855090659496),(1354,16175161566),(1355,157236001693722),(1356,576527279736946744),(1357,13208413754460270772294),(1358,824256049930616982),(1359,10134487057),(1360,116010826260627),(1361,8523413698177427456135),(1362,76171514204273961841655988),(1363,6775072596552106299562173097435150),(1364,1121529913046130869),(1365,15772475614),(1366,76473450263543670596026540),(1367,1121530463808970968),(1370,11585037213481465954351),(1371,972895727079022663),(1372,623997044361407791257462669479),(1373,1121529911972389045),(1374,1558296054712582203),(1375,73450471757835527735664806),(1376,9298276039463033012434),(1377,75264118773201901591347400),(1378,106115154436265),(1379,1117025211692531885),(1380,1396163716999209010),(1381,74962293209729256948105416),(1382,8781713157805590659276),(1383,73148720008355276995772572),(1385,1121528814205984976),(1386,8590114833),(1387,19193348113),(1388,842273746907775115),(1389,101167352135815),(1390,562985691509047338),(1391,1121530462130938039),(1392,1139543209829384365),(1393,12886327447),(1394,576496490189807633),(1395,563012083009585200),(1396,8228090131721886228619),(1397,8966158069546815512711),(1398,8892402627796895400081),(1399,19193315345),(1400,19193847825),(1401,842273747377537158),(1402,1288079527045947421),(1404,133605831123122),(1405,73450582465323218702393522),(1406,5050924178590775604089392517693582),(1407,16175128798),(1408,76171219038350535755956428),(1409,1292583126337929242),(1410,1842129483595890698),(1411,623994323983066653078063677499),(1412,9187573055923462799573),(1413,842272097640358027),(1414,70373106712624),(1415,133055739748507),(1416,1040455773166362759),(1417,8892393620597640659089),(1418,1121523314097250473),(1419,29058318350),(1420,981835301805056022),(1421,12885286934),(1422,43985431379985),(1423,576527280542253111),(1425,138554573144173),(1426,12953452601),(1427,1058470171944280203),(1428,4243161010154053894150),(1429,136902151184556),(1430,70373106745400),(1431,10134487066),(1432,76473745663672971351752855),(1433,128105185681580),(1434,1878051077896093722),(1435,8781442908838840983698),(1436,455617247536043656621511368752),(1437,224307956056145),(1438,4722884447410435317786),(1439,76473450493254742402875596),(1440,8590147601),(1441,101716906614955),(1442,8590647310),(1444,106114953076896),(1446,8892402629447505019053),(1447,940909693458729988909940834361),(1448,68723839295536),(1450,12550619187),(1451,12549775387),(1452,8117522254519990460556),(1453,999917328870269063),(1454,8781713157805590683853),(1455,139103053611165),(1456,1085494517279621265),(1458,1085494518957662409),(1459,9187451429043555442842),(1461,1121528812863414441),(1462,8929296117045168758982),(1463,9187550532427432255689),(1464,1085498367919333575),(1465,1085498367919333552),(1467,128107668996300),(1468,1094503917571096749),(1469,1089973926577488042),(1470,1139544311555875029),(1471,1139544311555596466),(1472,8781713157805120503947),(1473,1378133375638200343),(1474,106114684526737),(1475,1085496717980950733),(1476,15973703895),(1477,9150584977888942637206),(1478,1139544310817661106),(1479,999917324843294791),(1480,1630361895557636173),(1481,9335052420824926757018),(1482,8966104026352293486731),(1483,233659844657166),(1484,8781690634857973473415),(1485,475422174020457719277353533574),(1486,1071983720075436198),(1487,9335146996966924705946),(1488,120409074057373),(1489,1080994218401956011),(1490,968390481809039495),(1491,1932094823784398907),(1492,1139543212648243401),(1493,1396214294534086678),(1494,19193585711),(1496,129205166907531),(1498,6369280803736230665563365718851643),(1499,1540287703315832914),(1500,8633918497494803005611),(1501,1080966175620202523),(1502,129205167038618),(1504,139104395952333),(1507,1094477526137757862),(1509,136902151168176),(1510,71939646596776408078729384),(1511,1094498968963309715),(1512,1540294300318351379),(1513,75264524673627467636146349),(1514,136903762043084),(1515,76171514204273961841959128),(1516,9298280542513911234761),(1517,41875732786451682312077987517155360936),(1518,139103993299117),(1519,1139541013624946888),(1520,11806492736650255753272),(1521,1441220604597854256),(1522,1139547610493149365),(1523,139104932823221),(1524,1089973926376145066),(1525,599232500440088165882096926854),(1526,576524531696156754),(1529,1121529912375042229),(1531,102816619602074),(1533,1121523315305275561),(1535,1085463728873414795),(1537,9187519004481060266153),(1540,129205167079597),(1542,235851351547951),(1543,9335174031210750632136),(1544,8892393620597372199057),(1545,95666102296635),(1546,16980541549),(1547,19193585690),(1548,1067475172176052429),(1549,9335174031209609765079),(1551,14564376781),(1552,139104933011692),(1554,66498742309026112384155788),(1555,133603213631642),(1556,1121529911972421813),(1557,139104597450925),(1560,73450729886136926427529384),(1561,9187573052624927908041),(1562,100065692762251),(1563,76473745663680668939780273),(1564,623997044324505297010300420268),(1565,19194404878),(1566,8892389112049942503569),(1567,9335169523761758757043),(1570,1842034374364004401),(1571,157236001693710),(1572,34456489031063754745643026),(1573,911199133549191296853885198444),(1574,106115221397649),(1575,136902151168160),(1576,36272091640008665385730100),(1577,121510599155912),(1579,1121529913046376658),(1580,1121529913046393045),(1582,1288079527045980215),(1583,1085497268072095913),(1584,1094477525197996179),(1586,17531416866987303042629638),(1587,106114483200145),(1588,63144699078106218711876478354193866778),(1589,13355924648406880313355),(1591,1121530463137489065),(1592,76473708765688922161709228),(1593,12618662937388286410774),(1596,1396163716999208998),(1597,1139547609419415733),(1598,136902151110828),(1599,8634058111276569813051),(1602,30790016974862),(1604,139104530301109),(1605,2974031),(1610,1139544862251368625),(1612,1135041812513890484),(1613,76171514204247570341306537),(1615,252231818252861462),(1616,931005870027791523546487750760),(1617,102816082509963),(1618,74962256325246109491724327),(1619,1116992769119412278),(1621,616567590478459443214514765992),(1623,626472622208528154501192302766),(1624,1441220608355999797),(1626,1747432393037717551),(1627,222657211752454),(1628,1441222253865295925),(1629,1819489987075645487),(1630,120409073991837),(1631,106114953126033),(1634,129205167055002),(1635,1094503917571219669),(1637,34457448275268036261675048),(1639,8892402596457726746766),(1640,8781695141208057569449),(1641,133603213615274),(1642,8670987650769452613770),(1644,139102986313901),(1646,1121529913046163637),(1647,1040428282691272873),(1648,12550750355),(1652,1896072624640639014),(1653,8191340772507713200275),(1654,1103514961828012178),(1655,139102986346675),(1657,13356577678601401155658),(1659,1094495120403939478),(1660,98416425255046),(1661,8966135548799832473746),(1662,1094498968963571890),(1663,73450582456316567458594962),(1665,16175055023),(1666,1040432681274695830),(1668,71939609680754869359984774),(1670,12214345785),(1672,128655343083563),(1673,1135039063399309484),(1674,31131758528153741401669642),(1675,1139544860774793372),(1677,8855274904080005603375),(1678,8781442908838773768327),(1680,576487143736950822),(1681,11437499272096421175334),(1682,133605830647955),(1683,132504104665261),(1685,1360113478899384337),(1686,8670987649669068832938),(1689,127244165443939071876202552),(1691,8929296117045101379750),(1692,126456051392551),(1694,139102986543277),(1695,8634058074443668545626),(1696,13355960682153648021546),(1700,1085496717980573866),(1702,8818534579561804955823),(1703,1071985919098724522),(1704,10469466139),(1705,1504258906229702670),(1706,13577380161131920097297),(1708,4722830383870988599310),(1709,8590319638),(1713,69520318997255801788555286),(1716,1071959527463968938),(1717,1071959527463968941),(1718,14362288217),(1719,1139547061408850093),(1720,1139547061408858292),(1722,8892118868581959295122),(1724,1085464278964977830),(1725,8781690634858845749382),(1726,8966189605742276296870),(1727,8966189605742343676070),(1728,1071958427885191337),(1729,1071983720075149383),(1731,71937949244090909535092874),(1732,9335169526511208620205),(1734,102816082665626),(1735,102816753819818),(1736,1099011915781652655),(1738,15503966383),(1739,1085494518353567920),(1741,1139543212648366256),(1742,8966104026351018393747),(1743,1504261105521393678),(1744,73450730043779953600913542),(1745,183631797108750),(1746,968374537145409671),(1747,8670987648018593210506),(1748,1058473471284658342),(1749,8929066406522781909138),(1750,1657386792259166225),(1751,16175194339),(1752,8486321992267675230262),(1755,1139544862251368620),(1756,76473561182699992212930731),(1757,76473413397078220452782240),(1758,1121502421899878560),(1759,134703127896240),(1762,8781442908838773792903),(1763,6494042137350181625991),(1764,15906709713),(1765,1071953480082710663),(1767,8228076619823022727334),(1768,463901001410535441),(1769,139104060317896),(1770,1080992019110371495),(1771,9187577558973266985127),(1772,1103484724587069579),(1773,1067475718978773158),(1775,8781704123665549222057),(1776,13577348635934797389872),(1777,134705611301043),(1778,139104396075228),(1779,5132056293794258397812073830940828),(1780,1121528814205984944),(1781,74962293209714411527602344),(1782,139104932954293),(1783,136902151110825),(1784,8228225256203448934566),(1785,139104597450987),(1786,576520133112774698),(1787,136355548356630),(1788,1121530463204679849),(1790,1558304301117038618),(1791,132505379938449),(1793,13355929156955920621615),(1794,1094503917571219657),(1795,128105386942614),(1796,31133049948863736691679246),(1799,981896331680506002),(1800,16913465473),(1801,1121502422369714342),(1802,1116994968142667834),(1803,1121523865061171383),(1804,16643727447),(1805,842270998598467723),(1806,1094498968694833299),(1807,134704335896755),(1808,15772401839),(1809,1094498968694874259),(1810,16644751449),(1811,1135035757280059467),(1813,999905232497795239),(1814,8597218688323234226386),(1815,106115221586095),(1816,106115221545133),(1817,1071953480082833547),(1818,8929061902373466046630),(1819,76472675432724834878128272),(1820,1071984816164249742),(1821,76171514199768713148104873),(1822,9187478466036227449016),(1823,127557711626329),(1824,1040430481714544807),(1825,8634098642579275219111),(1826,9150449852305317871766),(1827,1085473625149415592),(1829,1116998822675218605),(1830,9298276039463032750258),(1831,73146875099735434166681735),(1832,13208386729564038815782),(1833,106115154485424),(1834,71939831077705953421156518),(1835,869295345209016488),(1836,1071953480082636839),(1837,1071953480081793039),(1838,119860794843274),(1840,8486502191231237406803),(1842,74962293209700666021634215),(1845,788225054022451334),(1846,75264635363083714307678358),(1847,74962256325246109491724454),(1849,71939794188743396533059756),(1850,9664602193),(1851,1121523862846480534),(1852,76171182144862937689718954),(1853,9150639029324163661929),(1854,1630361895557619754),(1856,981870491076845706),(1857,121506840666256),(1859,1121528811319910573),(1860,12550594707),(1861,1053945129088696492),(1862,1053945129424298158),(1863,132504104657065),(1864,76171477315281164759933111),(1865,139104395952301),(1867,130304678707373),(1868,73450729886136926427553966),(1870,842273747646120104),(1874,8966171584196203208917),(1875,136902151102633),(1876,981896331747737756),(1877,108203325485551235583762502),(1878,113643749955257346237980728),(1879,129205167063215),(1880,869292046606934172),(1881,1099011914909573335),(1882,8228072111824878878862),(1883,8191345281055143190685),(1884,6899906541816393212043),(1885,7121285486199533084817),(1889,6899911046515666509959),(1890,5111783787106347402141422176354478),(1891,8191349782456284315798),(1892,9335169523209788121261),(1893,1139544862318469297),(1895,70730720759141332610760839),(1897,1139547609755197624),(1900,122608902398098),(1903,8670987630975357599883),(1905,76171182144862937689759914),(1906,1094498969097773234),(1907,1040432681274720431),(1908,8523238036351483216022),(1909,601709892007997355495731306630),(1910,1004422024049868934),(1912,9298280542513306992820),(1913,11437499272096421175318),(1915,1121498024323219628),(1917,70373710807054),(1918,1094495120404078731),(1920,70374851567633),(1923,119857236893723),(1924,1288149350664855566),(1926,116562393989269),(1927,1139547611231748280),(1928,14630608971),(1930,481935743770910742),(1931,72846340961487379959759016),(1933,75264524642109965081100456),(1934,1630433370859986986),(1935,1085494517279613073),(1939,1094502817254269129),(1940,1094495120404390089),(1941,1094502817254269082),(1942,28455182449),(1943,183623408468015),(1944,157234122645533),(1945,1139544311555645621),(1946,11806492730053185994799),(1949,1630397080600928330),(1951,134702725259445),(1952,136905640812658),(1953,26391433494550),(1954,97309933486102),(1955,19193520150),(1956,1139543212648112304),(1957,98967926202513),(1958,104581381609640741120475162),(1959,11677990967),(1960,1053912687723634714),(1961,6863017558368784269427),(1963,614090803816416128956676489358),(1964,102816284008587),(1965,6511277477096169272685165179011098),(1966,1914089222441812010),(1967,213858971246598),(1968,1121530463808970936),(1969,10134487054),(1970,5111783787106347402141972267663531),(1971,563012083009732650),(1974,9187573055923462774873),(1975,576510784109502514),(1976,1139543762806513837),(1977,8966135553199758000274),(1978,1035927981732978822),(1979,132504104591520),(1980,4827792911429812183138106617438374),(1982,1121529912375124149),(1983,136902151151776),(1984,106114617417873),(1985,1085473625216540847),(1986,9335137998015349260457),(1987,9335137999660925690013),(1988,58337496888945382551404692),(1989,9335137991417474187437),(1991,576496490458308634),(1992,38687876996188294187540502),(1993,139102986281131),(1994,139104933011676),(1995,4722884429816101527578),(1996,97315369525304),(1997,9335137971074227364009),(1998,13872496542763753201720),(1999,235849204031517),(2000,157233853874183),(2001,13356465085861937504303),(2004,767614100285683728870908674075),(2005,111225898334040836727963696),(2006,2176950012070290743302),(2007,9335174031210683621558),(2008,1085497268072161446),(2009,139104597270728),(2010,9003105606937009897652),(2011,4206317070396749398031),(2012,139104530170069),(2013,1085497268340654256),(2014,1139543212648169648),(2015,70370489188366),(2017,1089998668676251814),(2019,131957099831405),(2020,1071985917487882413),(2021,9187564047073665196177),(2022,11585037196439035723823),(2024,6368958884011645846577117779017768),(2025,1040432681274704047),(2026,4612203994514123972650),(2027,623997044361407791257462661287),(2028,139104060121269),(2030,1139543212849725616),(2033,626472924366146514227314466984),(2034,1139544311555612853),(2035,9335147005214604058805),(2036,62126769537071),(2038,576519582752784426),(2039,7261399777570449922909246547361830),(2041,157236270161967),(2042,70374851567663),(2046,75264524651099022461124785),(2047,9335169496821240537242),(2050,130304678666394),(2051,34456525915544701768908806),(2052,11806492703664235683857),(2053,75264524673617020665036969),(2055,102815948292142),(2056,9187573052623585460403),(2057,8781708637711678005421),(2058,11677990934),(2059,869297544769151130),(2061,995398333932773533),(2064,1121530462466654392),(2065,1121524414548639913),(2067,8781492448434943303822),(2069,1085496717980688557),(2070,19193847855),(2071,8781474434036165386382),(2075,9335115473419337425074),(2077,4722659249833927589905),(2078,76473745654664120950431898),(2079,9335137991417474162843),(2080,792356585258722914493996171311),(2081,9335169514413695025309),(2082,8892402614602017669289),(2083,9335174016363987919017),(2084,792357796324418884869007278127),(2085,1080983767806246939),(2089,136904768684089),(2090,806214706070511642),(2091,1425423),(2092,4722848401019082498074),(2094,91276150149420264703877134),(2095,1121528813870317752),(2097,76472786324873304572575912),(2100,102814874558598),(2101,119857237680263),(2104,134702188298408),(2105,119859250946183),(2106,837769592356388891),(2108,9335174024610325127337),(2112,414381199000559638),(2113,1067482319538315442),(2114,1040455773703315625),(2115,15705260107),(2116,8855504605810728960144),(2117,104576326562183575138156550),(2119,133603213615258),(2121,9003105606937009922230),(2123,11437823592292419944470),(2125,601710798849949524908637053062),(2126,73448995856160250357997706),(2127,316950433269073898224441057306),(2128,98967926169768),(2129,128105185681579),(2130,108203104088588605979025455),(2133,157234122432526),(2134,7626800101776549144912080545464376),(2137,1080963428250927248),(2138,86747548829283254440157198),(2139,1139544312495554741),(2140,981887535050621074),(2143,117660227698816),(2144,9335137998015349399721),(2146,58337459680157975638827022),(2147,10552618593926716547119),(2150,1139547609419407541),(2151,9039733359066577502255),(2153,130304208887976),(2155,76473745663672971284644009),(2156,4243161012903638065169),(2157,76473450479738993033724076),(2158,7121285486749557293206),(2159,69521425950599285541626006),(2160,869292046204280988),(2161,106115288719532),(2162,1135026965348057115),(2164,37782879880570133010571293),(2165,10134487087),(2166,76171514204269011489185942),(2167,1135040155125219384),(2168,9298212957725321977899),(2170,828762947891232815),(2174,8486371569801828384942),(2176,76171219038350535688724649),(2177,623996742166801316111881527469),(2178,981886977240703003),(2179,981886983817609243),(2180,9187564043225643098295),(2181,75264487577461392254812304),(2182,5111783787408652625982233968566452),(2187,216198623455821838),(2190,70374851567671),(2192,626468994988090719075556507816),(2193,1139542662824951925),(2194,8855306450726129352848),(2195,1053939631262097546),(2196,106115154485408),(2197,73148203436467520950984854),(2200,14362345519),(2202,157236001726493),(2205,1135043461781307577),(2206,9298276038912739868732),(2210,8486484144393913065499),(2212,8670811988390934077609),(2213,842273747645841542),(2215,74962256293718159898509478),(2218,16175054894),(2219,74962293205222907937661128),(2222,14362722432),(2223,15503966254),(2224,824257699600760999),(2229,102266997989527),(2231,75264635376620353927921863),(2233,9664725018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539380 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b7c2498b150a1d 0xbcc1578e2100c2 0x140858015005e 0x115a00ac2ad005e) (w 0x543f3406188d2 0x158c5af8c24802b 0x13c416840a58cc2 0x36dc31c80a50842)) (q (w 0x2b641a3817700b2 0x2960028bb1025e 0x3f0c2e881f913f1 0xfd41ff8d170ca6) (w 0x1742168c38909d2 0x19e432985b11f86 0x3bb434082d10cee 0xb460028421091a))) (q (q (w 0x1a0408584fd08a9 0x2fec0e385d106f2 0xabc14685bd02fa 0x1407782a3055a) (w 0x10400a821d005e 0xbbc330865f0c36 0x4dc5e584548217 0xe2c1a382170aae)) (q (w 0xa340858ba30b7e 0x197c31c861b01de 0xa8c05282d10cc2 0xbc0208015043a) (w 0xbbc15782ad05e6 0x16c4811817c8217 0x198433c810b17ba 0x294168865f0c72)))) (q (q (q (w 0x10400a821d0546 0xabc15682f3005e 0x7e4567410b85de 0x213c472883288ab) (w 0x20f4472882c88af 0x46409b8563813e 0x19c422a84d9068e 0x42c17982d10cbe)) (q (w 0x10400a821d014a 0xbc15682a305de 0xde458d410b855e 0x42c19f8ad9038e) (w 0xabc05282d10cc2 0xbcc07782a3055a 0x5410e82ef005e 0x7b410d402f8082))) (q (q (w 0x540778980814b 0x14f200ac02f0082 0x19fc6bd802f8926 0x3d1c4a28f2e8083) (w 0xb4673a883e8217 0x25d2212c3bb0849 0x3eaa097c137025e 0x20ac414882704a2)) (q (w 0x18ae4d883468b17 0x30a338c67f03f2 0x6aa339c00500e2 0x3bc23e3c2fb154a) (w 0x26da3e5c3210abe 0x2c3440a405f80be 0xbc23efc0110fb7 0x91404f8347026e))))) (q (q (q (q (w 0x1b0a3f4c1ed05e3 0x1d405248278232 0x5ac33984270b76 0x5f402f89fb0fd2) (w 0x1f1c18f87e71616 0xabc00a80050f96 0x23943de40758546 0x1f7c097824f0f86)) (q (w 0x27c09b8119102a 0x73480282190182 0x1433f85f50be6 0x143c6a4831f05fe) (w 0x1d417881ed149e 0x17c0be8b0b03da 0x543e3831f0fce 0xabc15187cb000a))) (q (q (w 0x1efc4b18ad680bf 0x12cc27e867d0d8a 0x4421586450cbe 0x3bc4802855d0be6) (w 0xbb46938d7504ce 0x2ffc1fb81651616 0xabc3e5805f03e6 0x19fc00a82a3055a)) (q (w 0x2ba40d08ab880bf 0x1d615182af0da2 0x541518ef705f5 0x4be7748fd6814b) (w 0x5415780a505da 0x2a1c3be857c814b 0x27c128801105e3 0x412c04f845687ef)))) (q (q (q (w 0xfde27e897507ee 0x441fb902d0b15 0x1dd440a86c50fce 0x4429f88850cfa) (w 0xa8c1578ef1002a 0x1f8c470867c87ef 0x8a444f86e91236 0x46409b87e7013e)) (q (w 0xde41a382451d76 0x3bc4292867107ee 0xabc0bf82ed0356 0x7b40bb80050546) (w 0x17c03a80a514d6 0x1c44824881487ef 0x29ac3d682ff110a 0xfdc17d831f0fce))) (q (q (w 0x5402f8075014a 0x1f2c09782fa80bf 0xa8c157817d0642 0x2cf44114075802a) (w 0x2a052c841105a 0x2f6c02f82fb034a 0xabc18f80151d0e 0x4be3b88177055a)) (q (w 0x32f404f89011059 0x3aec0b488411046 0xde41bd87e72142 0x1dc471281770546) (w 0x210a1fbc12f055e 0xfda22bce2521de 0x4be157812f2276 0x19342ba862103a9)))))) (q (q (q (q (q (w 0x271c07980f11192 0x10dc53387750f22 0x20f44b0886d110a 0x1f9c4218841107e) (w 0x165c28881191cde 0x280c6b78fff08ba 0x19fc17f82ed063e 0xabc7b8877102ee)) (q (w 0x3aec1448d7087ef 0xabc1fb8379042e 0xa263b881770546 0x1e8475d811922e5) (w 0xfde6938379202e 0xf243488ab71df5 0x25fc24f84ad0956 0x343d5888901e2))) (q (q (w 0x20b4005861d1ab6 0x27c4218841108a 0xf4c3eb8b0b1c22 0x210c4208845105a) (w 0xa3409784fd0fce 0x5dc15182ad055e 0x384417782ff0ee2 0x4be14483f7063e)) (q (w 0x544b686af0fcd 0xde486e8ebb01de 0x5f4562831d1d1e 0x5f2097c12f0546) (w 0x3dc41142899d1e 0xfde27e913087a7 0x2a1a9c35322c1 0x3a340fc858b9d12)))) (q (q (q (w 0x19161a9817d12de 0x2b6c322819b21f9 0x384c495835305f2 0x162a322c31f025e) (w 0x4bc56d82f9125e 0x19ce04f86b68b17 0xc7418c877102f9 0x20ec50988408ee3)) (q (w 0x41a44ba477da206 0x144422b8aa309fa 0x211417f85f90192 0xd140f7883d0efa) (w 0x4bc871834303a2 0x37d222bc6450b16 0x115c4208e4d0a02 0xc6441e81d11646))) (q (q (w 0x4bc871834303de 0x1ada22bc6450b16 0x14bc042849907a6 0x13e44838a2302fe) (w 0x12d402180e51a4a 0x42e4740816920d6 0x18d480d82c709ea 0x418c33a8d710cf2)) (q (w 0x83c10981d1125e 0xc7418c83451692 0x4bc3b890e30686 0x13e2297c6450b16) (w 0x1df67268525165e 0x1df4420861d1121 0x115c2f889650a7e 0xbfc33f852f108a))))) (q (q (q (q (w 0xd0c10782130232 0xc641a2864521c6 0x4be2c5831d025e 0x1914097852f1c21) (w 0x1dc43f386451086 0x2e2401d412f8b16 0xc746e744578cfe 0xbe218ec2690326)) (q (w 0x84c732452f953e 0x2f2a2c5c75d047e 0x12b4493464584c6 0x166c54c868f0956) (w 0x20b441e8095116a 0x8fc27e81d103d6 0x21441180f10026 0x19fc855913514ba))) (q (q (w 0x13f414344ab900a 0x319c3df8a991ada 0x21b445984ab0fae 0xa1e1318843100a) (w 0x12ae27e8b451045 0x1d7404288a1105a 0x38c417f82870342 0x20140bd896d107e)) (q (w 0x162a143c645025e 0x12b6131817b0cfe 0x2d142c5cf8b1c21 0x21413184fd1046) (w 0x166e3228287095a 0x3e1c2dc8de71855 0x1dc633f8e1108ba 0x1df641e83cd11e5)))) (q (q (q (w 0x21409788a11009 0x166c3b8882d095a 0xa1e1318645050e 0x16340e883c70c29) (w 0x1e82256c67f0b1e 0xbe40778ad51912 0x252c297459b854e 0x14be33a863b05a6)) (q (w 0x3f5c73c84011085 0x2a7c17d82f9045a 0x21143d08f2d12e6 0x19fc41d850f0a5e) (w 0x1006122859b107e 0x3bc33a87a115a9 0x10047738d0505a6 0x24e4729826f0f7e))) (q (q (w 0xa1c18e817d0632 0x9c42958e568803 0x5f2297c2870cfe 0x1e844b69047219a) (w 0x41c005852f22e6 0xa1c27f81050916 0x4bc402882d0252 0x166e18c89388a5f)) (q (w 0xe344f485db12ad 0x39d4463840f1076 0x208c047859b107e 0x25cc471852f09fa) (w 0x165c3df8aef0d82 0xc740be83190802 0xc641c180ef050e 0xe0e143831d02fa))))))) (q (q (q (q (q (q (w 0x210c4a582450ef1 0x20ec41f8e6d1ca6 0xbe46828f8305a6 0xc740be83190706) (w 0xa1e14384010b2e 0xbec3d08a9f0f7d 0x2f2c0de827b04fa 0x38d218ec31f02fa)) (q (w 0x41e41c1c1bd027e 0x5f418e804706f2 0x1f5a18ec31f025e 0x11bc51d87bf18ce) (w 0x3fcc41684fd1046 0x1c1c38488f71236 0x3f22200c1db1f9a 0x2bbc5e586c1172e))) (q (q (w 0x20fc33f87bf1cea 0x208c07b87e7013e 0xde2237c28709fa 0xc7c237852f84ea) (w 0xce460687088b37 0x20f42cd882d0252 0x1f9c41f88050802 0x312a200c12f050e)) (q (w 0x21143d086090cce 0x5fc33c8e131c6a 0x23dc55e822909b2 0x1b041e3893f12e6) (w 0x3fcc7e4858f0d7a 0x85c122867f14fe 0x20fc18f808d041e 0x4bc14387e7100a)))) (q (q (q (w 0xc745e582750f7e 0x208c862883c8b37 0x166c41684fd08de 0x2f2c13a87bf011a) (w 0x201418e831f0fce 0x262a237c287025e 0x1f9c29787bf10c2 0xbdc0bf8287107e)) (q (w 0x100414682f901de 0x349c18f831d08de 0x23ea18ec31d063e 0x201404f84ab1166) (w 0x415417c44018fce 0x25b4200446f81de 0x10060978287063a 0x12ae270850b0b45))) (q (q (w 0x12ac297cd2702f9 0x201420090b5107a 0x4bc3f3902d013e 0x12ae27e8823050e) (w 0x438c13b858b0cf9 0xf3c81686c50956 0x13f44118e250802 0xa1c3f3831d013e)) (q (w 0x162e3b888b08957 0x162a2cdc2890801 0x3fcc48d859b04ee 0x1f9c18e84ab105a) (w 0xa1c09788050802 0x27c85a8ff28803 0x1f9c402882d107a 0x100418c8287025e))))) (q (q (q (q (w 0x211487487d68957 0x25d4402882d107a 0x37cc12290ce8b17 0x100418c87e71ca6) (w 0x5e4655459b850e 0x39cc2f58e528b47 0x168c7b0865d0a1e 0x168e18c817b0cfe)) (q (w 0xa1c0978c131009 0x7642d18e11105a 0x166c09782870802 0x3bc7a244ab8956) (w 0xbdc17c8e5302fe 0xc6414387e705a6 0x44a420045a38802 0x12ac27e915c8bb7))) (q (q (w 0x127c1e745eb850e 0x168c7088f6115be 0x100425584fd0632 0x2a2440245eb8bd6) (w 0x33bc45b8a428c2b 0xa040b484ed0c2a 0x17ac729859b048a 0x4bc18c87e7013e)) (q (w 0x176c14384010956 0x3b4c27e84f48957 0x19dc62685b12042 0x18ec4fa91250cea) (w 0xc64143896d0f42 0x3a022cdc4ab0802 0x1f9a2edc9151eb2 0x264c0be45eb84ca)))) (q (q (q (w 0x18cc7b04645837e 0x5245f947078636 0x52618d82a70c66 0x417c23689710965) (w 0x31f23b8c5c71ec2 0x3a723bcc23f03ce 0xbec17c8e310326 0x5f40c987968f5b)) (q (w 0x20fc43086e68f8f 0x1f8e3178c948f97 0x2f2a3eac7d514b9 0x25e40b047e984ea) (w 0x23d46ea8e129053 0x20e2415c2a71efa 0xce425e828b06b2 0x3c2435e88eb127e))) (q (q (w 0x384400048339e0e 0x11be2378a66906b 0xc6489481670371 0x3a3455589c090af) (w 0x394c1518319025e 0x3a6464d88749123 0x227e18f8bcb21fa 0x1eb400a835305ed)) (q (w 0xbea1a9c31f1c62 0xc7c70987ad802a 0x3f5c29390ec9147 0x131c01d4527863e) (w 0x16e433c8c2715f6 0x22de1578af91456 0x206440b8a5b1039 0x5ec5f4481d8022)))))) (q (q (q (q (q (w 0x23862e485f49193 0x24061c386391f65 0xbda483c31510a5 0x2c4c3e147ad8f5a) (w 0x24ae128824f109e 0x44aa470c55f11c1 0xc843d6494589d2 0x2354115494b8332)) (q (w 0x111c30948d5813e 0x166c00849578c6a 0x14ae2e4852a8b37 0x183a3dac4fd0f69) (w 0x172c6bf49598c5e 0x25e62e3910092df 0x112a4c0c4e91781 0x1a1c5f0444b800e))) (q (q (w 0x26de3468f348d0f 0x33424e9c5cf1515 0xc9480549e98b9e 0x1d261c3874893e3) (w 0x1e3a4fdc38522ad 0x5ec556478f8b92 0xf61c3803c9403 0x2bea346c68d13a9)) (q (w 0x13144a249d59dca 0x11565d88454928b 0x20b2495c2451255 0x194c2284a1398fe) (w 0x656345819488a3 0x1a2e1b4801106e1 0x288e0b188650e22 0xbec29c848d151d)))) (q (q (q (w 0x28ee2ac819b0642 0x296e0fa85cd047d 0x26424f8c17713e1 0x171459f46898d12) (w 0x32634180c89323 0x1942341c31b1fc5 0x108c01e46518012 0x29f62e38ec4807b)) (q (w 0x252253fc685213d 0x18bc22849498022 0x93c438816088a3 0xe142b24871811a) (w 0x19dc22986128acb 0x4dc70d4a89868a 0x2a6605480329517 0x8aa24ac6070929))) (q (q (w 0xa2254fc5770ec6 0x3f9433c8aa38b72 0x12ac41a86811b5e 0x2ab649c89c0954b) (w 0x5f418c8e5319de 0x20d45528f711d1e 0x394a552c4ab15fe 0x2a8c3878319155a)) (q (w 0x2bfc33c86770772 0x19da1dcc59b12da 0x4200828703b2 0x42fa1dcc3b91547) (w 0x4bc200828710ae 0x384441a84fd0956 0x1af478443b98772 0x44f404f82a70f3e))))) (q (q (q (q (w 0x2014416811f06b2 0x215c4ba87d7108a 0x4bc20082870fce 0xd6670888350956) (w 0xd645518aa512d9 0x12ac68143598772 0x1b2437782608773 0x3b2428688b684c3)) (q (w 0x3b6417d46c98c82 0x21b40bf853b054a 0x23dc2ec82290a7e 0x27c85586c112e6) (w 0x394c33a82450b2e 0x215c3eb83190cfe 0x201420081d9107e 0x409782870fce))) (q (q (w 0xfdc27b42a592da 0xa1c3f38857054a 0xd644b680010802 0x380c2cb9120854b) (w 0x21043718503139e 0x185441e8fe5044e 0x20ec1968a950a1a 0x91418c817915fe)) (q (w 0x394c14087bf0122 0x12ac1dc87e7106a 0x13244c843f7854a 0x16ac4fd850f0b1a) (w 0x3a341a28c310b8a 0xc641fb88050546 0x2bfc41a835902f2 0xa8e15284ab0772)))) (q (q (q (w 0x2bfc41a86c90511 0xa2615182a50956 0xe4c23e814d0e7d 0x33f421688231c4a) (w 0x27c1e7414d8c32 0xbbc5c583199c4a 0x13b43eb814d0e1e 0x30ac40287e71076)) (q (w 0x2bfc286845d1436 0xee41448a9506b2 0xa8c000817d1a4e 0x53615284ab106a) (w 0x11740a6803b0631 0xa8c3f3835902fa 0x12ac57f80010772 0x61528e8f054a))) (q (q (w 0x53625f85fd1cf9 0x21404f85490fcd 0xbdc07789208513 0x3c1c88242a385f2) (w 0xaec0bf87ac854b 0x1f9c1228c370452 0x418f8e3106f2 0xe0a17bc17702f6)) (q (w 0xc660bc8001063e 0x1f9a1acc68302f9 0x3c3c27043838326 0xee6000831f0ab2) (w 0x234c11443cf8632 0x1176057816887ef 0x9ec137889102f9 0x11743df83790fd2)))))))) (q (q (q (q (q (q (q (w 0x222ec001063e 0xc641ac447d9796 0x3ac43f343198002 0xc64555883d1176) (w 0x20f218cc245100a 0xbdc3f38aab1176 0x11f412283191c62 0x201485586c111ee)) (q (w 0x418f859b0f42 0xc7c08a814308ba 0x38c482b41158002 0xbea17bc001063e) (w 0x64c50383199662 0x1f9c3df902f06c6 0xc7c411809f011e 0x415a1acc0850002))) (q (q (w 0x2aac7d9814504de 0x1a0c729863b0b36 0x5f463d8be5077e 0x418f82f706b2) (w 0xd8a0a2c685108a 0x5f41acc50d21ae 0x38841378e531fa6 0x27c04787e70f7e)) (q (w 0xd6222ec001063e 0xd66000831f0772 0x211417b859b08b9 0x516342814508ee) (w 0x3a740be83171121 0x1eb41bc82f7037a 0x418f8115028a 0xc641ac41158286)))) (q (q (q (w 0xee428683630326 0xc7c7188e2102fa 0x2cc486b41458002 0x303c01d902085ef) (w 0x174417b857b142a 0x24a47878681077e 0xc7c17d8e350c5e 0x20fa17bc3b90002)) (q (w 0x98c4a04115822a 0x17048924317848a 0xc66000831f0c76 0xfac02486ad00d9) (w 0x1ac439780b3081a 0x1f2c37480f301e2 0x80c71883170fce 0x23c12281bd02fa))) (q (q (w 0xc643df8e7506f2 0xc7c3d087d7189a 0x20fc0bf81150002 0xde48448c208093) (w 0x5dc71887e91c6a 0x4451831f02f6 0x1b417b817c80db 0x1f5a036c0011146)) (q (w 0x166c08a806d10ae 0x34da08ac0490f42 0x1a0c153848d0b9e 0xbec709817918f6) (w 0x51417bc001063e 0x166c3d081151c42 0x12600080491146 0x355408ac2451795))))) (q (q (q (q (w 0x456b86c112e6 0x5f471882ba828b 0xc7c61b83cf0d06 0x218469542bb8002) (w 0xbdc0be43178f7e 0x38c40d082871c42 0xaec1e78001063e 0x305462542f788fa)) (q (w 0x3ecc47d86c112e6 0xc7c31d8be50aae 0x20fc23e82bb0002 0x12417b87e7100a) (w 0x1b450b883c8633 0x201418c831d1556 0x415d82f70fce 0x1b623e82450092))) (q (q (w 0x46445680490149 0x5f410b867909b2 0x22448508347026e 0x6f409786810466) (w 0x11f4000831f0f5a 0x2c3c298849d00da 0xd1c0be82170cf2 0x42841a18015115a)) (q (w 0x4bc34082331122 0x11f418f87ad037a 0x694005806d0002 0x8cc44890a119c2) (w 0x1eb40de812f0d02 0x1b423e8001063e 0x11542648908802b 0x19e400a85d113f2)))) (q (q (q (w 0x5f41a388ad042e 0x1a0411988912142 0x1b43d6812f037a 0x56000831f08fa) (w 0x23dc3eb8377062d 0x30c44028f2d0e2a 0x20fc0bd81771572 0x12400a87e7108a)) (q (w 0x1b6000831f02fe 0xc7c54985a51fad 0x2f2a052c0150002 0x403680a5037a) (w 0x14342c38cea80db 0x2a845e7868105f2 0x66455c800b0562 0x375c00a85a302f2))) (q (q (w 0x1f5a052c001063e 0x23ac18b81671152 0xdec79687a911ee 0xa3443a8233900a) (w 0x1b441680a51526 0x20fc000831f02fe 0x12400a87e7108a 0x1f9c000831f21ea)) (q (w 0x59c627406d8092 0x2aac41e81110f7e 0x8343eb8857063a 0xa3440280ef013e) (w 0xc7c70988a305f6 0x1f9c422883f0002 0x8ca052c06d002a 0x211441f828d055a)))))) (q (q (q (q (q (w 0x5fc00a80490fce 0xbe2106c001063e 0x694005820d21d6 0xc7c3f3806d014a) (w 0x1972036c0490002 0xd8c16989fd0f76 0x365400a831f221a 0x228c709806d050e)) (q (w 0x248c5e540a58002 0xa1c6ca80a51056 0x38aa052c00100da 0xc7c052806d050e) (w 0x1cb4463406d8002 0x2f546f18d2c814b 0xf6c3da82a31dfa 0x14fc416865d1c2e))) (q (q (w 0x1f9c43089ef1e02 0x124000831f1c42 0x23c41f8e7500da 0x283473b420d8f7e) (w 0x44340bc896b01de 0x540248001063e 0x4a4795882c8467 0x208c29f81450232)) (q (w 0x12441f808f014a 0x3c440948b1c828b 0x248c16542a3905a 0x33f44f189ed05e6) (w 0x2f5415184491dfa 0x4443f381451c2e 0x20ac106850d107a 0x23c05288230466)))) (q (q (q (w 0x1efc402883b1cea 0x124000883f108a 0x2960368005002a 0x29420082872215) (w 0x3bc4a940a58002 0x442c04f8ab90f96 0x1b400280150fce 0xc7c05287ad02fe)) (q (w 0x3ae40b441118002 0x7cc718819302fa 0x1eb4627806d0222 0x296000831f014a) (w 0x4460008015113d 0x4440a2c26f08f9 0x5140524111814a 0x59c3ea87d6828b))) (q (q (w 0xbec627828d01de 0x2014000831f1c26 0x8345368bca841b 0x2940888145108a) (w 0x1b400280150002 0x4451820c814b 0x231418e8aaa8223 0x228c05282452166)) (q (w 0x2114088883f0002 0x45e580150fce 0x5141438d94828b 0x21f464c4145814a) (w 0x197470b838d2216 0x1bac397853f081e 0x231418b80910dd2 0xc7c43087bf1cea))))) (q (q (q (q (w 0x211441f817f0002 0x2940a281a10fce 0x42aa024c049002a 0x31343eb809f0d4a) (w 0x1f9c4028049063e 0x5140bf80a50342 0x12600081150002 0x3bc340852705f1)) (q (w 0x4bc0bf831f1e86 0x91400a81a10fce 0x2940a2847d0976 0x56024806d0002) (w 0x1eb40bf81151e85 0x3a1c03a82f901de 0x418f8015008e 0x1b61a980008093))) (q (q (w 0x12603680490fcd 0x1b600a84ab1529 0x4424383848d16d9 0xbe44e08ffd0b8e) (w 0x9f40be8001063e 0x146a03ac01504ee 0x3d8429f883b12c2 0x16941698e771082)) (q (w 0x1e54036807505e6 0x1efc04882290dca 0x9140bf821d063e 0x9dc13e817d0502) (w 0x1b6000847d002a 0x5413b827d0b49 0x1b40008e131796 0x22ec332890a80eb)))) (q (q (q (w 0xde452582451076 0xc7c03a8e351082 0x1244028e13051a 0x211408887bf0122) (w 0x1b40008015008e 0x455400a84ab0c4a 0x1efa000c0150956 0x5b40a840158546)) (q (w 0x1b68b586128093 0x162a03ac63122dd 0x246c3c040a59a7a 0x25d43ab8f090223) (w 0x241a08ac00109fa 0x122c0ed82ff1252 0x166c38c833b06de 0x2732097c001102a))) (q (q (w 0x4bc1a786790b2e 0x246c47589cf0e22 0x3c1c78486bd10ca 0x205422b84fd100a) (w 0x4563f381150002 0x1432097c34f0fad 0x91417f86191fa6 0xdc41b7828d0922)) (q (w 0x166c09783390e32 0x246c4758711102a 0x3c1c78486bd10ca 0x45427e8001100a) (w 0x37a418a8836825f 0x9143cf850d0b2e 0xdbc1468c690cde 0x1c4419c8f4d06e2))))))) (q (q (q (q (q (q (w 0x2194475893f1232 0x256c7838f090d7a 0x5161b480110eae 0x25d440a80011425) (w 0x25d40a2820d8eae 0x8ce4d989c8828b 0x369a143ccef02f9 0x2e341c542338466)) (q (w 0x395471985b7117a 0x17c45208399073e 0x15541368951032e 0x19c46d342ad8cfe) (w 0xaee2e18acc8563 0x26cc165cee3047d 0x17cc85185ee85ef 0xc5e6a785ad0a3e))) (q (q (w 0x8aa18cd0eb0931 0xc7633e890f1a72 0x1ff218fc0f50fe1 0x27c18e435381ea) (w 0x33521acc1d1063b 0x12621b1c67f0c56 0x1ec442143718212 0x3dd46b443778fe6)) (q (w 0xee60f9867f0da2 0xdda1e7ce1106ed 0x2df462c8e11051a 0xd447b743eb95f2) (w 0x21144168805102a 0x415784019c22 0x2be41468c5907d6 0x5521f5cb7d09fa)))) (q (q (q (w 0x43947a6445580ee 0x4f402b815688bb 0x27c08a413d8282 0x203a246c7e708fb) (w 0x13f4106449d862a 0x19fc84d420d86d2 0xe6444c84988957 0x19fc33b838b0c16)) (q (w 0x194c24c44e188ae 0x71c66f44f78c1e 0x96440a452793d2 0x20f212cc8ef0022) (w 0x10441c58f110956 0x342404f838d0732 0x238c38882590fce 0x258c0af86c110ca))) (q (q (w 0x19fc0be8b0b03da 0xacc00583eb09fa 0x96615787f301ea 0x246c17a81f30a4d) (w 0x210c18582e70dfe 0x2c07a82591806 0xacc157828d0fe6 0x9141bc881484b3)) (q (w 0xb8c11482ff060a 0x1afc36086a111ee 0x1fcc04f80f5175a 0xbd661d815485c7) (w 0xe7c29e817f05c5 0x96458887e70cfe 0x19e212cc28d055e 0x7bc08b42e39d2e))))) (q (q (q (q (w 0xd0a1ccc67f1362 0x12fc3a289c71e76 0x21147e3883d079a 0x191c2a88399105a) (w 0x5f41a2811905c6 0x123c299853d0382 0x96430c8611085a 0xfac22b84fd0cfe)) (q (w 0x85c214840484b3 0x7a402b8b3704ca 0x41cc70781411a12 0xfe461287d68733) (w 0xe7e5bc85b5095a 0x175c47484170e3d 0x136c3a28973138e 0x20f47888a7f097e))) (q (q (w 0x20fc094839f1f8e 0xe644168805108a 0xe2c3d082f907c6 0x2dbc49d85510caa) (w 0xfac22b84fd0bf2 0x124421682590a26 0x14fc308861b089a 0x14f429981c102fa)) (q (w 0xe6633f8619091e 0x24fc2a9896d0f51 0x3c4469e84bf0716 0x20b4402883d0252) (w 0x7040be867f0a66 0x123c33f853d0a66 0x39345ee84fd085a 0x14f40e0817d0732)))) (q (q (q (w 0x19fc30c848f0a66 0xe6612c83eb08ae 0xe7e465809f1065 0x37240aa80c112ea) (w 0x16c49e85b3042e 0x26c44d981f1078e 0x3040b643e396f2 0x12ae0aa815700ba)) (q (w 0x85c10c8dc9091a 0xfda256c00108ae 0x18c10d8245013e 0x115c25681550232) (w 0x5fc24680730fce 0xfac07681cd07c6 0x66c0be81a50016 0xad429e81a10fce))) (q (q (w 0x10b42478533089a 0x115c12c8399051a 0x13820e6c67f09fa 0x16e42de8e6f05e6) (w 0x18bc33c81770cfe 0x124c17d43e388ae 0x19fc29a853d0caa 0x1224294866087ef)) (q (w 0x138627b8532895b 0xfdc17982ed095a 0xbea1fbc60f0cfe 0x5f4842819b005e) (w 0x19fc1fb864707c6 0x734307839907d6 0xf8e4b68376805f 0xfde7838a391e11)))))) (q (q (q (q (q (w 0x2d9427bcbc10715 0xfac22b862f07c6 0x734017860f051a 0x19fc27043e38732) (w 0x2144ba820c89c3 0x8d405b821a841b 0x284c4024235814e 0x1f3c08e8a7e8a4f)) (q (w 0x200c40888091016 0x5544ba8a13023b 0x19fc11a823f0422 0x83211ac4fd08ae) (w 0x434c10c823f02aa 0xc9c131837d046a 0x69c22b84fd0cfe 0x2c1c4ad8998841b))) (q (q (w 0x1e844ba811d1e0e 0x14c60f58116846b 0x14c410685bb119d 0x19fc0d38529095a) (w 0x25d4293420d89fa 0x1ec20280b9029e 0x19fc6ed89a7014e 0x1ee27e83e108ae)) (q (w 0x29622b84fd0149 0x29403ec07d02a9 0x1ee22b807b0fce 0x27c88b8833220d) (w 0x10c06289750786 0x1f9c056837902aa 0x10941fc81d1041e 0x2de408b8531078e)))) (q (q (q (w 0x14d42a8865500f6 0x5f41c584e1041a 0xf8c5608c0316de 0x2469280d901be) (w 0x186c0178cfb000e 0xe6414681cd0c1e 0x115c27e867f04b2 0xef4566402f87d6)) (q (w 0x4474402407980f2 0x1e8403dc82d0fe6 0x31627e807a814b 0x7ac3b941178f42) (w 0xac408b414f82fa 0x19fc0a741cd89fa 0x100c1fc858c829f 0xbc1ac420d8cfe))) (q (q (w 0x1ea12cc7e70f42 0x73412c8cd50ce2 0x1f9a0e6c7a109fa 0x252c0be435986b2) (w 0x2c54881ef0733 0x19c41578a6519aa 0x246433490e4877b 0x2fc1e186e3222e)) (q (w 0x25d40b58285013e 0x165c4d889b302aa 0xaec73981fb041a 0x1e8422b867f12ee) (w 0xef407680010fce 0xfac01781cd1c46 0xa2a106c1d109fa 0x1b8c88b893f054a))))) (q (q (q (q (w 0x7c04f80bf0786 0xf1c4ba816b070a 0x5040aa851f159a 0x7c4108821314f2) (w 0x7441068177041e 0x43f384570cfe 0x73471183bd01da 0x2fe27e83eb005e)) (q (w 0x258c0b086a90175 0x25d40b580c3013e 0xf1c02d859702aa 0x5dc00289b11366) (w 0x33542ca858f1dc6 0x1f9c07680bf1cf2 0xfac22b84fd0cfe 0x7340008e230f42))) (q (q (w 0x246433488448177 0x58205fc7a10d7a 0x22ca061cf09220e 0x7ac165420d8f42) (w 0x3bc0428eb502fa 0x19fc106841f0186 0x13f405d82b1039a 0xa164d88140841b)) (q (w 0x5440b6807902a9 0x115c076820d00f3 0x19fc711828507d6 0x405d84fd0562) (w 0xbdc66a40bb839a 0x287c20041cd8cfe 0x40e681eb02fa 0x184414682b11f6a)))) (q (q (q (w 0x186c30784fd090a 0xabc18e41cd8176 0x7443f387a103f6 0x3ed40008400841b) (w 0x5f450f820d0ce2 0xa34017867f1cf2 0x183c27e84850c22 0x83605d861b039a)) (q (w 0x1c44432809f0185 0x205417f80792092 0x6ac7da82fb0002 0x19fc00286711362) (w 0x124407687a1005e 0x183c22683eb09fa 0x2ec30d81cd0fce 0x1e6106817708ae))) (q (q (w 0x25d40b5801f073d 0x2b340aa83c7070a 0x41cc53c80010a3e 0x964109820f0422) (w 0x1e466a800b03de 0x7343f3820d02ee 0xa34216844d01da 0x2ec30d86110c1e)) (q (w 0xfac22b84fd0cfe 0x2c4a58646803f 0xc7203cce2314ca 0x1f9c01789f10022) (w 0x33540fd807903a2 0x2b342d7817d07d6 0x13f400f867f062e 0x113415986188177))))))))) (q (q (q (q (q (q (q (q (w 0x2ec708831c839b 0x33540fd81d100f2 0x16bc0be802f07d6 0x13f433f8317159a) (w 0xfda03cc01f0fce 0x2ee04f88cb12b6 0x27c401e80811292 0x191c2168485091e)) (q (w 0xbc22b8fb519f6 0x1f9c56685af02fa 0x19fc00f83170716 0x7441f5800901da) (w 0x7ee27e807903f2 0x1214247803d0175 0x2a3a05dc4fd085a 0x2ec560820d97aa))) (q (q (w 0x7ec000881502aa 0x115c0e881f900b2 0x2407689b10fce 0xfac03c838b0ac2) (w 0xc5c56685af02fa 0x16600f84fd0cfe 0x1214247803d073d 0x3934560828d085a)) (q (w 0x28440aa8975041a 0x3b44d887e708ae 0xfac1c585610012 0xc5c56685af02fa) (w 0x16c1e3801f09fa 0x1e433f80590b2a 0x39341a382b480b7 0x232c78388f28177)))) (q (q (q (w 0x40440b6834902a2 0xfc20980bb13e2 0x1214247803d013e 0x26c43f38457085a) (w 0xe2c2b0800901da 0x2b342d7817d07d6 0xf1c00f84fd062e 0x16c33f80590b2a)) (q (w 0x233201fc079000a 0x2f5433084990386 0x16c084803f1582 0x14004838b0ac2) (w 0x5f401783eb00f2 0x19fc18b8acd0b5e 0x1ea01fc4fd003e 0x191c4f880598022))) (q (q (w 0xfc11983eb1f6a 0xc5c56685af02fa 0x16e33f84fd003e 0x31c03cc28d0801) (w 0x8cc000852b14aa 0xfc136805b0326 0xc5c56685af02fa 0x7e33f801f09fa)) (q (w 0xc845b581bd1be1 0x16e33f8e3b007f 0x260a05dc1bd1539 0x2b0424880bb1c0e) (w 0x16e0bb867f00b6 0x3d1c36089730af9 0x1f9c56086610a7e 0x1f1c077848b0922))))) (q (q (q (q (w 0x433f8bc705f6 0xfac00f805b02ee 0x3a4403c8e4c83f7 0x5b203cc0010642) (w 0x5440aa800b00de 0x1ba448d81610232 0x45441f82510452 0x1f9c40a8457013e)) (q (w 0x12444a9420d8002 0x64c076820d1456 0x388c017817f0332 0x16e1f5801f00b6) (w 0x7ea0cccabf1455 0x2b041778661038e 0xfac24584910c32 0x1e417d41fb80b6))) (q (q (w 0x16e27e805b03f6 0xe9403983b10955 0x3fa441f40798016 0xe6c03e838a83f7) (w 0xbc22b807920e6 0xfac076800109fa 0x126402d80251c46 0x5f430d8657046a)) (q (w 0xfac27e860f1582 0x66402d8001003e 0xbec17f82fd051a 0x28c024812e804b) (w 0x9040058141010a 0x115c27e867f1c66 0x94417840498002 0x2054000809f107e)))) (q (q (q (w 0x14fc07680490fce 0x166c00f83eb0cb6 0x387c24280011c46 0xcac17e8199004a) (w 0x9617d805b0002 0x21410881550289 0x38cc120823d0282 0x45409e81508093)) (q (w 0x1f9c7e5816d013e 0x5f419580ed0092 0x115c27e867f004a 0x4711801f07d6) (w 0x9617d819900b6 0x5b404f81570229 0x99c10a82790fce 0x126076800108ae))) (q (q (w 0x1c4408a886505e9 0x1f9c40a8373013e 0x1e6000859b08ae 0x2140b68157025d) (w 0x3b403c824304ca 0x91400084570cfe 0x50203cc20f042a 0x1e40be407d80ba)) (q (w 0xfac17d82ff004a 0x66402d8e23003e 0x43c433385d8804b 0x288c521856312e6) (w 0x20fc7a382510d82 0x3f2c3f38815013e 0x18c03e816d0486 0x5540ab81190282)))))) (q (q (q (q (q (w 0x1e6000859b0cfe 0x1cc0b6814102a1 0x94441f407380ee 0x115c039807880ef) (w 0x66400084fd003e 0x5f471180ed01de 0xbbc330853f00b6 0x1244560848b0c32)) (q (w 0x90a012c02507d6 0x21403cc9a703d2 0x5f4012848d025e 0x16c00f867f0332) (w 0xbcc2488618804b 0xdcc4ad8f5a827b 0x4741228b071e0e 0x2c0f48a25047e))) (q (q (w 0xbfc2468001033e 0xbe40be842d0c36 0x166c33f86190c22 0x9409e805b1c46) (w 0x4bc04284fd12ea 0x197c2004199803e 0x427e84851c3e 0x265a106c2ed051a)) (q (w 0x9145838f0712b6 0x39ac512823f023a 0x186c82b8001033e 0xa34106860f02fa) (w 0x19fc09780850332 0x16c711859b003e 0x47627e8975004a 0x8fc0aa81e90281)))) (q (q (q (w 0x666050800a8283 0x66403982650281 0x1cc0cf815702da 0x41cc0aa41418002) (w 0x5f403981410356 0xbc22b84fd0cfe 0x474012805b0002 0x1ce71183eb01da)) (q (w 0x67c0e888d50fcd 0x5fc585800b115a 0x3d640d5411d855e 0x309c08e813b20d6) (w 0x16c0128073055e 0x9601784fd1c46 0x14fc32f82ff0d45 0x2f5424c83c50c16))) (q (q (w 0x12141e2405b8852 0xe2c02d8ac10ace 0x85c1a18429080a 0x409c2908245042a) (w 0x115c4778d6b03ce 0x19fc529405b8cfe 0x29627e80a500e7 0x29432a8e3100b1)) (q (w 0xf8402d8fb50c8e 0x8c0148031000a 0x5dc0d481ad005a 0x9401784fd003e) (w 0x54402402387d6 0x19fc03c4015907a 0x27c02dc7e70053 0xc7c4b54079810a))))) (q (q (q (q (w 0x1f6692807c814b 0x30a05fcb23017d 0x2fe4ba80bf00f2 0x13f405f80790289) (w 0x3ed430d8023003e 0x104c00a4079804a 0x13f433f81170c7a 0x191c03c8c67003e)) (q (w 0x1e61f580251f6a 0x2fe0038009014d 0x36607680d91c39 0x1e400880250189) (w 0x5b422a816a80f3 0x3f2c3d0831c822f 0xca43f3815502d2 0x405c0e881e70422))) (q (q (w 0x115c33f8117068e 0x1e40bb8025005e 0xd1a08bc3eb01b2 0xd641a3411d9692) (w 0x4740088177132a 0x1e4012802f022e 0x47653487f2822f 0x27c3f381e70485)) (q (w 0x389c41c4141810a 0x5ae06d88f2828b 0x421c0b584130c79 0x443d08e111a4e) (w 0x9d4168416b8cfe 0x29a43fc419986f2 0x19fc0a086c2841b 0xfac08b811902d6)))) (q (q (q (w 0x1e401184fd003e 0x20f459188b48047 0x24ca03cc7a1105a 0x9ac120823d0146) (w 0x401a08bc21d02fa 0x27c4708416b857e 0x8d633f80110f42 0x356c3df81170fcd)) (q (w 0x1fcc07a823515aa 0x8c012867f02fa 0x34344d44117839a 0x1fcc0bf85f9102a) (w 0x6fc4c1883f06f2 0x211411a81c1037a 0x45c196867f02fa 0x45e0118025003e))) (q (q (w 0xd443f38ea71029 0x20fc45a859903b6 0x211441e88051646 0x13f43d0882d02fa) (w 0x4a40b98814847b 0x1fcc40281af13e2 0x19fc416817d107a 0x3ed430d8647047a)) (q (w 0x7c0128023022e 0x2fa00fc3eb09fa 0x9b411f878f15da 0x8da011c00903fe) (w 0x10b425f893f1272 0x8e6ef802319f6 0x27c07a815d0455 0x8c3f38d3903b6))))))) (q (q (q (q (q (q (w 0x1fcc4028129079a 0x19fc0be882d107a 0x3a4c01784fd07d6 0x2592011c01f08ae) (w 0x5dc2dc8049142a 0xbc1f584570cfe 0x52012ce23003e 0x19fc2f984131bfe)) (q (w 0xe2c6ff90448093 0x20408a41178cfe 0x45c0008457013e 0x36402485b702fa) (w 0xfac33f87c70fce 0x8c01284fd003e 0x36471b81148093 0x9fc3f3816d013e))) (q (q (w 0x7c1f5845704da 0x1240be80250002 0x19da011c023004a 0x2052012c01f08ae) (w 0x204a024c00103f6 0x1e9448d87ff10e6 0x91405d80ef1162 0x19fc02487e70f8e)) (q (w 0x1260bb80010b36 0x45633e809f150d 0xdac12890c72159 0x1eac48d887b022a) (w 0x1f1c3f388150f02 0x42cd867f0176 0x458d411582ee 0x38dc459841e822f)))) (q (q (q (w 0x1f9c3e3826b02da 0x12408a80ef022e 0x115c33f80250c36 0x8c27e801f005e) (w 0x3640bb80010b36 0x1214823404987d6 0x12600f804912b2 0x364839815508f9)) (q (w 0x19fc11f87e70356 0x864869802f07d6 0x115c0be8679042e 0x45627e801f0092) (w 0xfac06c8155025d 0x115c0be86790432 0x1f4042801f0092 0x454722407d89fa))) (q (q (w 0x3e540be800100fa 0x1f600f804908ae 0x4f472a81170fcd 0x19e410b807d01de) (w 0x115c33f804902fa 0x25b403d4049803e 0x3ed4317807d89fa 0x8e0248023003e)) (q (w 0x20fc421886d1941 0x38c3f5404992da 0x21ec1858eac81c7 0x1fcc41f88430f56) (w 0x186c017896d1076 0xc5c4c841159f6a 0x2140778eb4822f 0x3fd44508a730fce))))) (q (q (q (q (w 0x5f4097c82d100a 0x45c4b68acd0b66 0x19e209ec67f09fa 0x115c08a813d0b62) (w 0x13f400f8023022e 0x7c22b8f950cfe 0x45622b8f948047 0x257440f413d803e)) (q (w 0x1fb20aec7fb10b2 0x13f485c41738306 0x4720d5c023039a 0xf404041fb8022) (w 0xf60bb85b70716 0x2061a2811903f5 0x9a40de81c51531 0x7ee4b6811c838b))) (q (q (w 0x104c0ffc77d1059 0x2140fd85f51b36 0x6fc0e581c90066 0x282c0b381c506f2) (w 0x24bc08c800b0102 0x7c33f81ab068a 0x4f401181cd09fa 0x94305848f0922)) (q (w 0x20444684f88103 0x8c24880250c16 0x37fc1d88426804b 0x2062f885f50b6e) (w 0xe142df81f906c5 0x32120d5c005074a 0x36e17f87f301b6 0x28ac30c828d0046)))) (q (q (q (w 0x71601281bf0046 0x3a0401e85650b7d 0xf60bb81fd068e 0x20540fcc66d107d) (w 0xf408b836303a2 0x73c48f87e70cf2 0x115c33f83790482 0xbc09e84fd003e)) (q (w 0xfac06c8493038a 0x84013802d000a 0x7340128a2b0212 0x247c3ed40218046) (w 0x4f406cc011007b 0x9f46fb4117848a 0x28ac077813d022e 0x943f380210046))) (q (q (w 0x45c3ae80d8822f 0xb40138021048a 0x9451581cd0212 0x1f6a010c13d0046) (w 0x22f40158d1d048a 0x19e433f81770356 0x202013c91f0022 0x16dc136838b0ac2)) (q (w 0xac71780268057 0x7c22b867f0cf2 0x8c515861909fa 0x12640e2802f027a) (w 0x9e1f580250042 0x2a0a015c01106ed 0xfac1b185b1174a 0x7c33c802309fa)))))) (q (q (q (q (q (w 0x209c1a3402d88ae 0x25b40d5809f224e 0xb4015837904fa 0x13f401387e70cf2) (w 0xa340bb801f08ae 0x4f40118a2b0c32 0x8424c81c5005e 0x41ac1dc4021804a)) (q (w 0x9b44b840258276 0x8cc25a83850b7e 0x8c1f584fd0cfe 0x19e40108177027a) (w 0x572013c457003e 0x1f9c48f896d1112 0xde40df80da805b 0x127c33f8971005a))) (q (q (w 0x28ac307861b051a 0x12d424286190046 0x8409e83eb004e 0x1c442918814805b) (w 0x2a4113827b10fe 0x7445418033010a 0x5dc4b685bf06c6 0xbe0de82450fce)) (q (w 0xb4017827d0055 0x9c25a83850782 0x1864515828d0cf2 0x84242848b0912) (w 0x13f400f83eb08ae 0x5f2010c13d0046 0x33640be402785c6 0xca41bc802a805b)))) (q (q (q (w 0xb4013828d055e 0x7c011813d0042 0x5b40ab401f88ae 0x39d458e402181da) (w 0x82011c83f0f7e 0x29ac013c3dd0712 0x9413282151f92 0x13f433f8d6b11de)) (q (w 0x143422b82b302fa 0xf2015c2af003e 0x27c479402d9c22 0xe14565802d0332) (w 0xf1c0328e5d07ba 0x19fc12282171f92 0xbe1a3811909fa 0xb40b982510419))) (q (q (w 0xde44ee891f1c22 0xac3f38329005e 0xa340be867f0a1a 0x7c3048677055e) (w 0xae1a3811908ae 0x38441a381190f4d 0x20f41e68022805b 0xf6132802f905a)) (q (w 0x142c0168d6b0a42 0x5f427e867f0056 0x115c00f86090cee 0x5f2015c3470232) (w 0x194013402d807a 0xb42858fc9004a 0x23bc2908265042a 0x5f427e867f1ad6))))) (q (q (q (q (w 0x115c00f82af0566 0x82012c3470232 0x15a41fc8ea9187a 0x12bc258870d07e6) (w 0xc9c32f865d17aa 0x3972010c4fd0cfe 0x86c2f9859100ae 0xca013c2770b5e)) (q (w 0x2a4022848b0912 0x2c1c28c6713fe 0x13f403283dd1d52 0xed418c402d868e) (w 0x404c5ea865b13fe 0x8401387a1005a 0x13f433f850b0352 0xabc159860d02fa))) (q (q (w 0x1f9c01583470cee 0x115c00f8609004a 0x20fc4818bac8043 0x20b442287f3107a) (w 0x2962016c4fd004f 0x1544257832704ee 0x14340168aaf1ec2 0xac01287e70042)) (q (w 0xabc0be85010cfe 0x115c00f86090cee 0x9c6f483ce8043 0x84c850850d0fce) (w 0x13f401081ef03ce 0xabc146817d0a02 0x115c00f86090cee 0x960be8c090043)))) (q (q (q (w 0x115c1718e1114d1 0x9e3f983450232 0x104c4748a4f107d 0x27c35e81ff139e) (w 0x20f441687e7175a 0x464280802709be 0x13f400f850d068a 0x1fcc22b82e3108a)) (q (w 0x9e012802102fa 0x176c3f389750ac5 0x4640138aeb20d2 0x8417184fd068a) (w 0x94286845702fa 0x142c0a74021803e 0xca42098a4e804b 0x3e047188023002a))) (q (q (w 0x20b440281290002 0x284a00ac83d1e22 0x1434402801512ea 0x7c0be8263004a) (w 0x5601084fd0002 0x76c35e89cf1cf9 0x20b4402883d11f6 0x1faa012c5010047)) (q (w 0x22c4450891b11ae 0x1afa015c001004f 0x201469c88fb19d2 0x9dc2f8853f1076) (w 0x20b401587a10b5e 0x13f4000867f013e 0x543f380250a16 0x7c0be850109fa)))))))) (q (q (q (q (w 0x85c25440158042 0x400a86791f2a 0xba00ac17d08ae 0x99441688050252) (w 0x39d4206402584ce 0x178c450882c8057 0x1fcc4768814805b 0xf6645840c805f)) (q (w 0xd447c740458ae6 0x4401080c480af 0x3f4c80a40a9802a 0x442d982170a1a) (w 0x182417c80ef0cf2 0x115c7ca89f70cee 0x1f9c13287be818b 0x1c4443288fb15ae))) (q (q (w 0x914094884517c6 0x17ac3de4109902a 0x58456b809f0512 0x1bd414f81e2822f) (w 0x1a3c34d8cb50dbe 0x914144816301e6 0x4942b782030cfe 0x2d441a88cb90242)) (q (w 0x20e44018813022e 0x246c44287110cfe 0x4433e86a71162 0x22840848288822f) (w 0x45c40280110cfe 0x13f406282db0bf2 0x941bf41098a1a 0xd443f381130342)))) (q (q (q (w 0x201440a80230252 0x424285882d108a 0x140427e867f018a 0x8400a80a90022) (w 0xbf200ac01f02fa 0x64c8178a27213a 0x3712010c0150cfe 0x162012c26b0cfe)) (q (w 0x22cc061405989fa 0x3182054c0111d5e 0x292061c1f520d2 0x200a052c0111142) (w 0x13f400880a5004e 0x8427e80a90186 0x9ac36380250016 0x296c02c4025802a))) (q (q (w 0x1b1c0108025010a 0x1d02010c01504d6 0x28745ef4025895e 0x115c3178a15004a) (w 0x4646624027802a 0x23c4508b41100a 0x4427e882d0f7e 0x34e40a940218042)) (q (w 0x2a63f380a58fe6 0x292061c91f0a16 0x30c00f40a5923e 0x22b409740c38042) (w 0x4433f85f10b06 0x72c5e3812e818b 0x13f406180c50382 0x30e00f8011002a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(7,6491079259500535909039779680010250),(8,1572993),(10,1094497319427408040),(15,1094498969232007348),(16,73450914515724293142642863),(17,1053962172055175215),(18,1121529912308179113),(19,76473745663677919691202740),(20,70730388533078430749868174),(21,1504281447962853390),(22,4665494006918778498819529021710350),(23,864791192603590670),(28,5679728347962234942314914181677062),(29,133605495619799),(30,199566729756686),(31,75264524606075120815317161),(32,8523413698176286384262),(34,3984978658962830868494),(35,139104932995265),(36,113648177709826069652488308),(38,316944991036607071517747134482),(43,4722929468561154301978),(44,1004420927290032310),(45,70730388533077330768281646),(47,76171514118675878886400139),(48,1103514964244193426),(51,1508731716511252494),(54,9003105598140916899991),(57,8892375601248845799566),(58,75264598429080764441837767),(59,131945757810735),(60,1135039063197958186),(61,119859251167360),(62,9150666047080482947254),(64,76473450493253092195754160),(69,10035389090457605701639),(75,1441257446358351928),(78,2353044271366085089298874074783786),(82,1117019164311470127),(84,126456052432952),(85,14362787991),(88,968376736571383955),(93,100617193595030),(94,69521425977625283500105928),(95,9866182799),(97,5030639293411158565869497848594608),(99,7932924208295196278922),(100,563016481593196636),(108,136352328237104),(109,67404514359065142564798514),(112,1080966727188471920),(113,9150449853955188408377),(115,1089987120515678387),(133,40686628233238),(134,111225787599529898595065903),(135,134156727574675),(136,2351296),(138,1139547611231674583),(142,12214861850),(149,3320675157441081655311),(150,1094477526070435974),(151,8228229743860090478720),(156,67103500542408130997485714),(159,76473745663680668939722921),(160,1071959527262568463),(162,1135035763588563019),(164,9187573047676252905653),(166,7343088965789655503639749220188186),(169,30790016950310),(173,39549238965611698111415454535896195094),(178,67404514350054094482522262),(181,34456525938062699905761286),(183,8892127876880121692304),(184,247724370938871822),(186,222104838832168),(193,30790016974895),(199,10847144907794660253719),(202,1042418959786412277015595376678),(216,792375319292005981896594251817),(217,15975456864322124636174),(218,284752808613771781502900035606),(220,8855306451275885166736),(230,1094498968694907027),(234,32340684347767820887670790),(236,134705141162158),(238,131407344902371),(239,2515296122368783587787465577086982),(240,17531121683048928624328710),(252,1080899648455303210),(255,1053962164941045774),(256,8633913996085943459883),(259,18438258805648117498970122),(273,130845172359183),(280,6899906535768945041547),(282,138553431761025),(283,3408064),(298,1090000316467355818),(303,33851841631294956146851856),(304,33852284366665173325643792),(321,1139543212648145069),(323,1139531664017686696),(332,75264635318068610969821394),(336,27716173838),(337,981843548008046609),(340,102816485163155),(342,601711705507443275628719497385),(344,8670987650769452753071),(354,1121528813870252208),(355,121510666248348),(360,16107307089),(369,1139531664554606765),(388,11437526317883373985814),(399,119858981978135),(416,76473708765688922161750188),(425,138550679928855),(426,38690238179429178918953002),(427,213858702778378),(435,37478951172067865624117276),(438,1441237651054665784),(440,65289927305006456155291782),(443,136351656706098),(449,100616656707630),(458,1080983769819512859),(460,9187320822455069933703),(467,75264635367608206870896850),(475,497712046973484638866670493838),(484,3357685765020355543046),(489,1753111),(502,183624683593798),(517,34458333921665899053891631),(526,8929061902373466005673),(528,9187455941986816770182),(533,14295900304),(535,27506272503542194532073478),(539,3473536),(549,1035948325248360595),(552,5132066197918740406719914658390216),(553,121510397894811),(554,8117346601489736564881),(555,133605629862103),(558,104581381609640745281486940),(560,7627107077052457967525339045756980),(562,916146356987535491015058538524),(565,1139543212648177864),(567,6789226048229694988314),(573,129667846083137943130816526),(579,12765664862997775466522),(586,74055672591455035493900486),(590,1116994966531817529),(605,133603213631627),(609,9335110969819709972653),(615,4722884429266077171738),(625,3431499767861029175324),(629,121510733349021),(633,1071953479747092526),(635,1139543211641569480),(636,1094477526070509718),(642,111829918476942290041921591),(644,73450730043780507719344328),(651,4243142982560129671197),(654,13208337187767973240879),(655,8781713157805590659281),(656,132503701938349),(657,11807033199945849511984),(662,9187482952041386860713),(663,1085473625417875624),(678,139104597270685),(685,1121528812863496361),(689,1053962165746524186),(693,5111781311226268831380319266767016),(694,1121515068766822581),(703,9335151511013657239690),(706,15906463915),(708,1932092624492609558),(716,563013732679901244),(720,16175054863),(724,307042983687456023622700843014),(750,111225898279994890608189457),(756,19194306586),(758,9187564043226113040535),(778,128655344123947),(788,297140974715081595626671513649),(790,921139219441970303187357696050),(800,1139547061408899245),(802,842274846687944858),(807,109412398870107956040917039),(808,73451025178174335816687755),(812,75264524673640662379733168),(825,25841342136342),(830,3539072),(833,76473745650164369345388712),(835,1441220604597854264),(836,544997684231733304),(837,175926223011888),(838,11806956639300933394492),(839,213856219643910),(840,13651153631026661179442),(841,216055242899462),(842,218254266155014),(843,213308745809960),(844,34456636623030742931537938),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,3449143),(851,3547451),(855,79173427519510),(856,3514641),(858,3514649),(859,211692274780913678),(860,9335137996364538454189),(861,316950432973831394361021521968),(865,8590147598),(866,3547423),(869,220455571390504),(870,3187043),(871,3186983),(873,3186987),(874,4722848400468722704410),(876,188024609235026),(877,3318099),(878,32038452888361113923944458),(880,38688024574640084908064782),(883,216198623187353614),(886,139104597401773),(888,3186995),(891,316949224343213723158590046230),(893,16624574910307145563291670),(896,3547447),(897,3383611),(898,576493741612089370),(899,9187573055923462529205),(901,563016481593065532),(908,1059731987519132603201716969498),(909,3547457),(910,576491542320398358),(912,1139547611231568050),(913,222656742391880),(914,224306009833544),(916,28789915670),(917,34456525915544701768949770),(918,2744448),(919,3514703),(922,9150638968851158327395),(923,186368428949510),(924,3449175),(926,3514711),(929,8781708621217057087630),(931,3514715),(932,1035949974918717653),(933,9335137999664885547210),(934,222654258888719),(935,4722776358269995270214),(936,4722848424660730306640),(937,69521130654015936266649614),(938,66524816007216),(940,3481959),(944,136902151102624),(945,2973999),(947,157236270129181),(951,33853944816841031007174696),(952,9187564043225508806832),(953,71939572589096243238879400),(955,111230510555992018222112816),(956,75264413790487296104325262),(957,7627097208897392872371151748735037),(959,1932092074401251350),(960,3506368),(967,72846377850447738093035690),(969,12482994203),(970,3449191),(971,71939720181063231424790694),(972,616563963369134864528970277043),(973,10552672637127211581527),(976,16913399937),(978,70373106745392),(980,3408000),(981,3440768),(982,1121499123901980838),(983,28723617905),(994,1139532216457765008),(995,589330187723301519778324537516),(1000,8191327264458147324086),(1001,576524531696025650),(1006,1053964373293752467),(1007,12885360688),(1009,9335174031211019190449),(1010,14832836817),(1015,14362787863),(1024,117660226895895),(1030,39549279527957141547062042993867686055),(1038,73148646198845036336513074),(1042,770141927713751054),(1044,37782879731927154038095886),(1060,35738087776304),(1064,75264561364439886183399594),(1071,1094495120471548102),(1073,6309146801864008130574),(1074,3383583),(1075,2629919),(1076,132504104575136),(1077,2941231),(1078,136354877808745),(1079,8634076146023963771018),(1080,4722659249833927458833),(1081,157236270161942),(1083,4722659247634971279374),(1084,133603213615131),(1085,3449209),(1088,13872496542763753201752),(1089,1035947773545725979),(1090,3383424),(1091,4722911475605000609830),(1092,576527280542253112),(1093,4722884455657577693222),(1095,100617260703894),(1097,414381199000289302),(1098,891425033308082321392344514600),(1099,71937986182618902122774670),(1101,119311240405195),(1102,576522881690370096),(1104,70374851567630),(1106,11142297321521979711530),(1107,75264561364439886183399599),(1108,1414199006430904349),(1109,122610379309211),(1111,26391433527318),(1112,3506304),(1113,2351232),(1114,576520133112717354),(1116,157236270161934),(1117,11142315338119512449038),(1118,1094477525801844870),(1119,282266651374322594358569009170),(1120,11437526296992653131814),(1121,1558304301049856059),(1124,1089973926376087722),(1126,72846562326922064265871494),(1128,1062978716488294539),(1132,75264192524140601371189414),(1133,139104596893867),(1134,9335147008513474568369),(1135,1139543212648366288),(1136,9187564030578574876841),(1137,3481935),(1138,481935743770640398),(1139,1085494517749383337),(1141,3416379),(1142,576496490122706958),(1143,1071962826737049773),(1144,37783101309053563839152154),(1146,1121529913448865973),(1147,3481903),(1148,1445686270402904086),(1149,157244792987695),(1150,8670987648018593210524),(1151,1292563883072208918),(1152,139104932815061),(1154,391843957598208026),(1156,121510666264714),(1158,4722830383871055749134),(1159,3547439),(1160,9187523502581048852648),(1161,106114617548960),(1162,1040432131183337622),(1163,139103053766856),(1164,3416445),(1165,3514655),(1166,136352327213111),(1167,136352328237113),(1169,106114953126063),(1170,3800425643781877055505),(1171,213310893555784),(1173,584378429263391017159820189743),(1174,9335142493365686681770),(1175,12550815883),(1176,842269349062525062),(1177,842267148361449518),(1178,8781708627814328426662),(1179,94011465785366),(1180,132504104665263),(1181,1139547611231699122),(1182,1094504467595583658),(1183,3416411),(1185,1139547611231748312),(1186,76473487310172899324944534),(1187,43985162911758),(1190,9335137991416534663313),(1191,842274847291605014),(1194,48384350666766),(1195,1139544311086096562),(1196,1139547611231699154),(1199,13208413754460270542886),(1200,128658296430691),(1201,14631010331),(1202,74962293218737005958398120),(1203,1035930179346415643),(1204,576509136654090262),(1205,8590114830),(1206,16644964481),(1207,1094503917638443174),(1209,3481969),(1212,9298244509318174482601),(1213,136351858475181),(1214,11806492703664302841873),(1215,3449203),(1216,139104395944141),(1217,76171219038350535755694252),(1218,623994626362167563072124059817),(1219,76473745411448850015985837),(1220,9187577560622870315190),(1221,216198623187353617),(1222,8486484158686758821927),(1223,12550750259),(1224,9335137998015014060236),(1225,102816753819802),(1229,3099395317538511470598),(1230,1918659564040838266886),(1231,3416435),(1232,11142315338119445266446),(1233,9150639008432972570679),(1234,828762947891413043),(1237,1441222253865304119),(1238,13208332681419566800943),(1239,3121467),(1242,1085498366912831664),(1243,1441214007528095791),(1244,102262299353139),(1245,16980344949),(1246,9335052420824927125704),(1247,8191340775256492564627),(1249,9335174031210683580598),(1250,9664061455),(1251,3481963),(1253,11585073225236054728730),(1255,3416427),(1256,1139543212648317098),(1257,1040428282691068039),(1258,8966135554849025515698),(1259,11806492703664504242205),(1260,1094496219177746610),(1261,1085497268072218825),(1263,14020088508102268911676),(1264,8929174493463661822102),(1265,8486502191235264069766),(1266,1094495120404332698),(1267,13577366650333239574576),(1269,121510599164104),(1270,999919527894032538),(1273,119311240364231),(1274,1139547611030438069),(1276,1090000867967975594),(1278,1121515066753458342),(1280,9335137971623983227054),(1281,1139547061408858297),(1282,9335174030110903435477),(1283,16040878255),(1284,17833685210871661313736710),(1285,1116998822675251360),(1287,136905573728361),(1290,1139547611231781084),(1292,8966117539351138853014),(1295,136905573990569),(1296,999917328870744214),(1298,1085463729074946190),(1299,118209782145162),(1300,19193847834),(1301,1094498968359362743),(1302,414381198463688726),(1303,563016481593032760),(1304,8929061901823307538601),(1305,576519582350270546),(1306,1071983718934585510),(1307,1099011915513651410),(1309,1121523315976364201),(1310,8634076146574324023500),(1311,252231819058135054),(1312,9298244509318174343337),(1313,216198623455789070),(1314,216198623455789073),(1315,7505387856700126030729720984199195),(1316,8892402629997260972201),(1318,13356179593),(1319,1121528813870252205),(1320,1085498363892015185),(1322,75264524673629115225866409),(1323,28110587807869520008265734),(1325,1058448728581857422),(1326,157234122432534),(1327,8590319642),(1328,75264524642088524738633898),(1329,9335124487216131956941),(1331,8590147606),(1335,576493741612023834),(1336,59822521210098784730594229708680224808),(1337,70374851567638),(1338,9597616150),(1339,576517383058546710),(1341,69521204589670402100478086),(1342,623997044324487282064853745838),(1344,576509136654090295),(1346,576493191252230170),(1347,1072111387911986405949902807054),(1348,9335151513211137122482),(1349,986391134678147211),(1350,157240564826126),(1354,16175161566),(1355,157236001693722),(1357,13208413754460270772294),(1359,32644945066118975328665614),(1360,116010826260627),(1363,6775072596552106299562173097435150),(1364,1121529913046130869),(1365,15772475614),(1367,1121530463808970968),(1370,11585037213481465954351),(1373,1121529911972389045),(1374,1558296054712582203),(1376,9298276039463033012434),(1377,75264118773201901591347400),(1379,1117025211692531885),(1380,1396163716999209010),(1385,1121528814205984976),(1386,8590114833),(1387,19193348113),(1390,562985691509047338),(1392,1139543209829384365),(1393,12886327447),(1394,576496490189807633),(1395,563012083009585200),(1399,19193315345),(1400,19193847825),(1401,842273747377537158),(1402,1288079527045947421),(1404,133605831123122),(1406,5050924178590775604089392517693582),(1407,16175128798),(1408,76171219038350535755956428),(1409,1292583126337929242),(1410,1842129483595890698),(1412,9187573055923462799573),(1414,70373106712624),(1415,133055739748507),(1418,1121523314097250473),(1419,29058318350),(1420,981835301805056022),(1423,576527280542253111),(1425,138554573144173),(1426,12953452601),(1427,1058470171944280203),(1428,4243161010154053894150),(1429,136902151184556),(1430,70373106745400),(1433,128105185681580),(1434,1878051077896093722),(1436,455617247536043656621511368752),(1437,224307956056145),(1438,4722884447410435317786),(1440,8590147601),(1441,101716906614955),(1444,106114953076896),(1446,8892402629447505019053),(1447,940909693458729988909940834361),(1448,68723839295536),(1450,12550619187),(1451,12549775387),(1452,8117522254519990460556),(1453,999917328870269063),(1454,8781713157805590683853),(1455,139103053611165),(1456,1085494517279621265),(1458,1085494518957662409),(1459,9187451429043555442842),(1461,1121528812863414441),(1464,1085498367919333575),(1465,1085498367919333552),(1467,128107668996300),(1468,1094503917571096749),(1469,1089973926577488042),(1470,1139544311555875029),(1471,1139544311555596466),(1472,8781713157805120503947),(1473,1378133375638200343),(1474,106114684526737),(1475,1085496717980950733),(1476,15973703895),(1477,9150584977888942637206),(1479,999917324843294791),(1480,1630361895557636173),(1481,9335052420824926757018),(1482,8966104026352293486731),(1484,8781690634857973473415),(1485,475422174020457719277353533574),(1486,1071983720075436198),(1487,9335146996966924705946),(1488,120409074057373),(1491,1932094823784398907),(1492,1139543212648243401),(1493,1396214294534086678),(1494,19193585711),(1498,6369280803736230665563365718851643),(1499,1540287703315832914),(1500,8633918497494803005611),(1501,1080966175620202523),(1502,129205167038618),(1507,1094477526137757862),(1510,71939646596776408078729384),(1511,1094498968963309715),(1512,1540294300318351379),(1513,75264524673627467636146349),(1514,136903762043084),(1515,76171514204273961841959128),(1516,9298280542513911234761),(1521,1441220604597854256),(1523,139104932823221),(1524,1089973926376145066),(1525,599232500440088165882096926854),(1526,576524531696156754),(1529,1121529912375042229),(1531,102816619602074),(1544,8892393620597372199057),(1547,19193585690),(1548,1067475172176052429),(1549,9335174031209609765079),(1551,14564376781),(1552,139104933011692),(1555,133603213631642),(1556,1121529911972421813),(1561,9187573052624927908041),(1562,100065692762251),(1563,76473745663680668939780273),(1564,623997044324505297010300420268),(1567,9335169523761758757043),(1570,1842034374364004401),(1571,157236001693710),(1572,34456489031063754745643026),(1573,911199133549191296853885198444),(1574,106115221397649),(1576,36272091640008665385730100),(1577,121510599155912),(1579,1121529913046376658),(1582,1288079527045980215),(1583,1085497268072095913),(1586,17531416866987303042629638),(1587,106114483200145),(1589,13355924648406880313355),(1591,1121530463137489065),(1592,76473708765688922161709228),(1593,12618662937388286410774),(1596,1396163716999208998),(1597,1139547609419415733),(1598,136902151110828),(1602,30790016974862),(1604,139104530301109),(1605,2974031),(1610,1139544862251368625),(1615,252231818252861462),(1617,102816082509963),(1618,74962256325246109491724327),(1619,1116992769119412278),(1623,626472622208528154501192302766),(1624,1441220608355999797),(1626,1747432393037717551),(1627,222657211752454),(1628,1441222253865295925),(1629,1819489987075645487),(1630,120409073991837),(1631,106114953126033),(1634,129205167055002),(1635,1094503917571219669),(1637,34457448275268036261675048),(1639,8892402596457726746766),(1641,133603213615274),(1646,1121529913046163637),(1647,1040428282691272873),(1654,1103514961828012178),(1657,13356577678601401155658),(1659,1094495120403939478),(1660,98416425255046),(1662,1094498968963571890),(1663,73450582456316567458594962),(1665,16175055023),(1666,1040432681274695830),(1672,128655343083563),(1673,1135039063399309484),(1674,31131758528153741401669642),(1677,8855274904080005603375),(1680,576487143736950822),(1681,11437499272096421175334),(1682,133605830647955),(1683,132504104665261),(1689,127244165443939071876202552),(1692,126456051392551),(1695,8634058074443668545626),(1696,13355960682153648021546),(1702,8818534579561804955823),(1704,10469466139),(1705,1504258906229702670),(1708,4722830383870988599310),(1709,8590319638),(1713,69520318997255801788555286),(1716,1071959527463968938),(1717,1071959527463968941),(1720,1139547061408858292),(1724,1085464278964977830),(1726,8966189605742276296870),(1728,1071958427885191337),(1729,1071983720075149383),(1731,71937949244090909535092874),(1732,9335169526511208620205),(1734,102816082665626),(1735,102816753819818),(1736,1099011915781652655),(1738,15503966383),(1739,1085494518353567920),(1742,8966104026351018393747),(1743,1504261105521393678),(1744,73450730043779953600913542),(1745,183631797108750),(1746,968374537145409671),(1748,1058473471284658342),(1749,8929066406522781909138),(1750,1657386792259166225),(1751,16175194339),(1752,8486321992267675230262),(1755,1139544862251368620),(1756,76473561182699992212930731),(1757,76473413397078220452782240),(1758,1121502421899878560),(1759,134703127896240),(1763,6494042137350181625991),(1765,1071953480082710663),(1767,8228076619823022727334),(1768,463901001410535441),(1769,139104060317896),(1772,1103484724587069579),(1775,8781704123665549222057),(1776,13577348635934797389872),(1778,139104396075228),(1780,1121528814205984944),(1781,74962293209714411527602344),(1782,139104932954293),(1783,136902151110825),(1785,139104597450987),(1788,1121530463204679849),(1790,1558304301117038618),(1791,132505379938449),(1794,1094503917571219657),(1796,31133049948863736691679246),(1800,16913465473),(1802,1116994968142667834),(1804,16643727447),(1808,15772401839),(1810,16644751449),(1814,8597218688323234226386),(1816,106115221545133),(1817,1071953480082833547),(1820,1071984816164249742),(1821,76171514199768713148104873),(1822,9187478466036227449016),(1823,127557711626329),(1824,1040430481714544807),(1825,8634098642579275219111),(1827,1085473625149415592),(1829,1116998822675218605),(1831,73146875099735434166681735),(1832,13208386729564038815782),(1834,71939831077705953421156518),(1836,1071953480082636839),(1837,1071953480081793039),(1838,119860794843274),(1840,8486502191231237406803),(1849,71939794188743396533059756),(1851,1121523862846480534),(1853,9150639029324163661929),(1854,1630361895557619754),(1856,981870491076845706),(1857,121506840666256),(1860,12550594707),(1861,1053945129088696492),(1865,139104395952301),(1868,73450729886136926427553966),(1870,842273747646120104),(1874,8966171584196203208917),(1875,136902151102633),(1877,108203325485551235583762502),(1879,129205167063215),(1881,1099011914909573335),(1883,8191345281055143190685),(1889,6899911046515666509959),(1891,8191349782456284315798),(1893,1139544862318469297),(1895,70730720759141332610760839),(1909,601709892007997355495731306630),(1913,11437499272096421175318),(1917,70373710807054),(1926,116562393989269),(1927,1139547611231748280),(1928,14630608971),(1930,481935743770910742),(1931,72846340961487379959759016),(1933,75264524642109965081100456),(1934,1630433370859986986),(1935,1085494517279613073),(1939,1094502817254269129),(1940,1094495120404390089),(1943,183623408468015),(1944,157234122645533),(1945,1139544311555645621),(1951,134702725259445),(1952,136905640812658),(1955,19193520150),(1956,1139543212648112304),(1957,98967926202513),(1959,11677990967),(1960,1053912687723634714),(1961,6863017558368784269427),(1963,614090803816416128956676489358),(1966,1914089222441812010),(1967,213858971246598),(1968,1121530463808970936),(1969,10134487054),(1970,5111783787106347402141972267663531),(1971,563012083009732650),(1974,9187573055923462774873),(1976,1139543762806513837),(1977,8966135553199758000274),(1979,132504104591520),(1980,4827792911429812183138106617438374),(1982,1121529912375124149),(1983,136902151151776),(1984,106114617417873),(1985,1085473625216540847),(1986,9335137998015349260457),(1988,58337496888945382551404692),(1992,38687876996188294187540502),(1993,139102986281131),(1994,139104933011676),(1995,4722884429816101527578),(1996,97315369525304),(1997,9335137971074227364009),(1998,13872496542763753201720),(1999,235849204031517),(2000,157233853874183),(2001,13356465085861937504303),(2004,767614100285683728870908674075),(2006,2176950012070290743302),(2007,9335174031210683621558),(2008,1085497268072161446),(2009,139104597270728),(2011,4206317070396749398031),(2012,139104530170069),(2013,1085497268340654256),(2014,1139543212648169648),(2015,70370489188366),(2017,1089998668676251814),(2020,1071985917487882413),(2021,9187564047073665196177),(2022,11585037196439035723823),(2024,6368958884011645846577117779017768),(2025,1040432681274704047),(2026,4612203994514123972650),(2028,139104060121269),(2030,1139543212849725616),(2035,9335147005214604058805),(2038,576519582752784426),(2039,7261399777570449922909246547361830),(2051,34456525915544701768908806),(2052,11806492703664235683857),(2055,102815948292142),(2064,1121530462466654392),(2067,8781492448434943303822),(2069,1085496717980688557),(2070,19193847855),(2071,8781474434036165386382),(2075,9335115473419337425074),(2077,4722659249833927589905),(2078,76473745654664120950431898),(2079,9335137991417474162843),(2080,792356585258722914493996171311),(2081,9335169514413695025309),(2089,136904768684089),(2091,1425423),(2092,4722848401019082498074),(2094,91276150149420264703877134),(2095,1121528813870317752),(2100,102814874558598),(2101,119857237680263),(2104,134702188298408),(2106,837769592356388891),(2112,414381199000559638),(2113,1067482319538315442),(2114,1040455773703315625),(2116,8855504605810728960144),(2117,104576326562183575138156550),(2119,133603213615258),(2121,9003105606937009922230),(2123,11437823592292419944470),(2128,98967926169768),(2130,108203104088588605979025455),(2133,157234122432526),(2139,1139544312495554741),(2140,981887535050621074),(2144,9335137998015349399721),(2150,1139547609419407541),(2153,130304208887976),(2156,4243161012903638065169),(2157,76473450479738993033724076),(2159,69521425950599285541626006),(2160,869292046204280988),(2162,1135026965348057115),(2187,216198623455821838),(2190,70374851567671),(2193,1139542662824951925),(2195,1053939631262097546),(2202,157236001726493),(2210,8486484144393913065499),(2212,8670811988390934077609),(2213,842273747645841542),(2215,74962256293718159898509478),(2218,16175054894),(2223,15503966254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539380 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c0088e99025d 0x13f406180a50386 0x1f9c00f850b002a 0x20942c840a58042) (w 0x17bc1a2889b0232 0x18245ea85ad005a 0x9fc32e8661013e 0x13f433f82450386)) (q (w 0x942af801f0a16 0x3d8c24c402d802a 0xe2c50f83b10c0e 0x17c42d6809f17aa) (w 0x4433f802d0bea 0x157c01087e7003e 0x960528015004a 0x294012803f14a9))) (q (q (w 0x2052012c0150cfe 0x23b43f9402d80ee 0x4440a802d007f 0x843f3809f005b) (w 0x845714025804a 0x860128015111e 0x9401082af025d 0x86008801509fa)) (q (w 0x1f1c011c0230fcd 0x13f433f80bb09f2 0x14340cd81770a02 0x9600a801f0042) (w 0x72c7198bc70045 0x124c513853b038e 0x13f433f819b004a 0x8428680150a02)))) (q (q (q (w 0x102c3f54023803e 0x1982012c7f10fee 0x1de2ac8b150912 0x1efa02cc02300b1) (w 0x1dd440a883f1b5a 0x362052c011110a 0x292061c023048a 0x9040538ecf0a7e)) (q (w 0x65c33f80c31c66 0x7c00a80210a1a 0x20f47888fec814b 0x9ac66f81d1014f) (w 0x1434008850109fa 0x29400f80150042 0x39f46458410814b 0x214416883d1e22))) (q (q (w 0xe346c0889703a2 0x65c0528b1500ee 0x5428084fd0cfe 0x16400f80210a1a) (w 0x16401687e680b3 0x1643f3809f0046 0xb41569056805b 0x54010801f0a1a)) (q (w 0x19dc3048e8a80b3 0x2904122802e80ef 0x91401f402f8022 0xdc201fc0230022) (w 0x674745860d0566 0x2041c5853b1b2e 0x17d42f8842b0b6e 0xbc2aa867f007e))))) (q (q (q (q (w 0x143401682ad0046 0x7c00a81770042 0x25347dc838a807f 0x205401f827f16c2) (w 0x8c22b8059005e 0x8400f850d005a 0x447a7402f802a 0xab43f3802f004a)) (q (w 0x144c0118015005a 0x13f4010801f0a1a 0x3c4402240218bf2 0x1f9c2cb809f107a) (w 0x317c15688e70826 0x9f428084fd0a1a 0x8e010801f002a 0x2a2016cf4908d5))) (q (q (w 0x72c52485831af2 0x9f41bc82ff037e 0x7c00a80230a16 0x8e01080010cfe) (w 0x19fc2868e431ef1 0x8c03e402f82ee 0x9e0108001004e 0x19dc33c86092105)) (q (w 0x9e00f8457004e 0x337c0e8896d014d 0x19dc03b862f04d2 0x5dc280845709fa) (w 0x14340118021002a 0xba01fc01f004e 0x25b47a7402f84d2 0x15643178df8808b)))) (q (q (q (w 0xbc3f38025008a 0x9c2868513007e 0x5400f84fd0bf2 0x7e01180210002) (w 0x2e12011caef0f7d 0x1d9c3eb802304f6 0x1fcc07a88b11236 0x400f8235105a)) (q (w 0x5627e80150042 0xb5404f8a8d02a1 0x59c7c0837b0fce 0x1d54111896a803f) (w 0x8c3eb801f102a 0xc2c07a876705d2 0x1eac35088b11236 0x861b68814803f))) (q (q (w 0x1a1c0b088791009 0x19fc00f87f2804b 0x3844421801508ae 0x31a00fc4fd105a) (w 0x12ec09687e7033e 0x1a1c0128805013e 0x22c4388891b0042 0x440a82a7110a)) (q (w 0x440a8315002a 0x210c7088845003e 0x7c31b8676803f 0x1caa00fc01508ae) (w 0x299c38e896b024e 0xbfc3f980f5223a 0x3df432f8bf30022 0xaf42fc8613090a)))))) (q (q (q (q (q (w 0x20b400f80150c66 0x15c40a402189fa 0x34e43f340258022 0x1e841758f830aa2) (w 0x21cc35f86a100f6 0x197409480f5004a 0xa9c16788050fe6 0x2114010828d0556)) (q (w 0x20b400f8633022a 0x1aea00ac01509fa 0x434c2ca401f86a2 0xe342c440218b1a) (w 0x2e52013c6ff004b 0x9b4470402f87b6 0x18cc5548988807f 0x15e5af84f6808b))) (q (q (w 0x382202cc239068d 0x3aaa03bc253013e 0x3a2485c407d8726 0x29e26c8892814b) (w 0x13ca054c91b08f5 0x30e33f8085013e 0x40c48d8ad70f6d 0x3bca062ca671162)) (q (w 0x31e35f86a1164a 0x141206cc09b085d 0x1fc2084c99f1376 0x38e43f34113a0ea) (w 0x19fc4b58f47010a 0x2cd208ac8b11236 0xf3411b87810152 0x106c2ee40a9813e)))) (q (q (q (w 0x2cf45ab87d2822f 0xb5c33b412d886a 0x1c00a8da0825f 0x4f62fc8bd88277) (w 0x53e1f283ef0ae5 0x5466f483fd0589 0x391a0abc4ef1f71 0x424c32f415d92f2)) (q (w 0x2024281880682e7 0x6766d887f68333 0x183c23384c709e9 0x24143f941a98cee) (w 0x6f60ed88a48357 0x26b20e0c75f0a9d 0x35643d585710f2a 0x7161c9872d0822))) (q (q (w 0x2d6a0e7c5cb1af9 0x2a520f1c4fd0892 0x2d744c841fb802a 0x266a0fec5c50b56) (w 0x10cc73e8051072e 0x10440a783a90876 0x367c51985031bfa 0x10dc4e388e3079a)) (q (w 0x37ba0a7c8b10e8e 0x4fe669817d027e 0x8366638e050715 0x6ca10bc46b11bd) (w 0x33ca10cc24f011a 0x8ce41f883d12c2 0x20b442090d91045 0x86433e42358f7e))))) (q (q (q (q (w 0x8f639e847e8433 0x94e343886710e5 0x86a12cc0071c9d 0x309a135c373048a) (w 0xabc5158f7301ca 0x9b6029900681cb 0x76c45d88a51f6d 0x1d346ac850684ff)) (q (w 0x93434b81750d9a 0x76c327827f0492 0x6d621a81b484ff 0x2d92142c0150d01) (w 0x2c041c583b1092a 0xe2c61985c7002a 0x2f545848aaf1286 0x197a144c55102a2))) (q (q (w 0x1114318849700da 0x12bc284406d802a 0x21ca145c015070e 0xd404542a581ea) (w 0x17242908982806b 0x9040d190688117 0x22cc08c8161010a 0x72c4bd856b1c22)) (q (w 0xca47c183450b92 0x22c49c81cb0002 0x2caa156c1690cc6 0x15443b9893903ce) (w 0x172400082ad1c76 0x2102156c6630116 0x305c08786bf1a66 0x1fcc42189631266)))) (q (q (q (w 0xace3318e11043a 0x3d46bc817f193d 0x274c3f989630566 0x2cac0be856b05ae) (w 0x17247c0853f0002 0x72c1be82ff055a 0xab633184b70116 0x79c4bd85510f1d)) (q (w 0x198c0458001055a 0x221c421408b9272 0x2247af42ad8fe6 0x3eb2044c16302be) (w 0x3d4522415f9972 0x2d2215ac1d10567 0x13b475b42bb9efe 0x299c06784be857f))) (q (q (w 0xb2e45887470246 0x3d4533833105cd 0x5ba16ac67d0e02 0x22a0b7c241199e) (w 0x374c2f9408b84e2 0xbc62e48fdc85df 0x8ea17ac2cf1229 0x15447b242f783a2)) (q (w 0xb60168fbc85fb 0x445338f911659 0x440a431786d2 0x9601288b08633) (w 0x10b426983c7148d 0x166218ecb9309da 0x247c34343278c3a 0xd661b587768657))))))) (q (q (q (q (q (q (w 0xd8e008891f1659 0xdae1a88b4f0d0d 0x21021b6c5971f45 0x1b41c541cf839e) (w 0x76c1aa406d97aa 0xa3c14a827e86e3 0xdc448789c7052e 0x210213fc67d086e)) (q (w 0x42146ca429599fa 0x7fa1bfc5110652 0x104c05c81690266 0xb5c19481cb0bea) (w 0xdf400082851512 0x2141bc88ef1656 0x3abc6b4833f0232 0x2144b68fbe83ff))) (q (q (w 0x23bc59581ff0232 0xa1400087ef06f2 0xe1e00087f283ff 0xde417f828d190a) (w 0x7fe04281ff068a 0xcfc0be86371511 0x9021c4c645037e 0x35a4142838903fe)) (q (w 0x1eda0ffc37911de 0x28c6428ca7124a 0xa3445e87ef0ea6 0x1641a1811900ba) (w 0x173c41180850472 0x16fc1c283a080b3 0x275400586790066 0x255202ec33f1a4a)))) (q (q (q (w 0x28e4118c85194e 0x120211cc08f0f6d 0x2b2437f873d1c4a 0x1fbc41180a30472) (w 0xe341d083b70002 0xd1414688bd0066 0x417f80ab00ba 0x7240df8db70c5e)) (q (w 0x7cc1bc8f3302fa 0x18bc0df80590476 0xde417f8db702fa 0x281c79985c91d5e) (w 0x2562019c0010b9e 0xd1c4bd8f9508a6 0x4503803303ce 0x36e2019c1ff06f2))) (q (q (w 0x98c0be8cd30c6e 0xce019827104d2 0x19dc6db8e831989 0x9a40be8dbb04de) (w 0x25b4062405984e2 0x18ec13780011046 0x9c416983450232 0x166134817d00b2)) (q (w 0x1764c988ab025d 0x5a405f81331b55 0x17d412080b909fe 0x1740be81cb037e) (w 0x7d41a085c91a06 0xde41be88a716f6 0x166019800100b2 0xcc02c81e71191))))) (q (q (q (q (w 0x36c3ee40338002 0x27c4a340598002 0xe8c1d880c105a2 0x17447e1838d149a) (w 0x2b402c84ff0d02 0x1f9c3f7800706f2 0x7b47b880330002 0x236c32a81ef0422)) (q (w 0xa340bd82131ae2 0x36ac00381a7068a 0x4464820f06f2 0x13fa02cc1770066) (w 0xe74005405da06e 0x5fc09a89171f86 0x74404f86b70ac6 0x1fbc3f3811909b2))) (q (q (w 0x7b402e86810ba2 0x19e40f780331ee2 0x84c6b888db0caa 0xcfc107837902f6) (w 0x16600088c900b2 0x236c107862f1c95 0x261c505405d8002 0x5ec000837b06fa)) (q (w 0x3e548448e4a8147 0x3a0c0bb80010cf2 0xcc1bc8d2704ea 0x16402e83470146) (w 0x28c17f81aa8147 0xd1c1a18119051a 0x4411805900ba 0x270c2c1813e80b3)))) (q (q (q (w 0x18bc6108db71f5e 0x28e02380590002 0x127c0b484ed0469 0x70c01987e70cc2) (w 0x5f46f7827b038e 0x45f48b4900b2 0x2b631d80ab8146 0x2b405582cf2041)) (q (w 0x11cc06b80ea8157 0x31619182d8817f 0x3140be90e11bdd 0xd0c15d8147017e) (w 0x16405680ab068a 0x1efc03b883e8157 0xb443f3883b0fe6 0x1f9c3f788ae80ef))) (q (q (w 0x2fa46f781d1048a 0x28c0558be702fa 0x28e02c80330002 0x45f48b7b0371) (w 0x74435090968157 0x6240b186b70d7e 0xaac54440ad813e 0x43f740bf8c6e)) (q (w 0x1cfc3628bac818b 0x1f9c41d83930902 0xcc41180a31c4a 0x31600087f3018a) (w 0x3a2c63882d31b6d 0x3e140ad8e8a81af 0x9c29c40db8b8e 0xd04146860905ce)))))) (q (q (q (q (q (w 0x9e17f8e8b1b6e 0x280c2c180250a6d 0x9c2e5896f16f6 0x6fc0e580db12da) (w 0x413d837905fe 0x25b44a7817c804b 0xd1c262892c804f 0x91455584ff126e)) (q (w 0x2fc06b802706f2 0x1fbc01287e702fa 0x28c06283871c4a 0x4411803300b2) (w 0xa045008378804f 0x1fbc012817d004e 0x16401988231c4a 0xe1c06280010146))) (q (q (w 0x1f9c8218234804b 0x3894012803302d2 0x36a013c0bf0146 0x15541bc82ff037e) (w 0x208c013817d04fa 0x3141c380590066 0x43f780a31c4a 0x16607c8c72804f)) (q (w 0x1f9c3f7896d0d5d 0xcc00080a3004e 0x34843f34025804a 0x25b4652837d048a) (w 0x28040e881c3018a 0xdf401991270b06 0x363c4c980630afe 0x450582d71fb2)))) (q (q (q (w 0x96012837b0146 0x1f9c30a8a450f7d 0x363c0e1817c804f 0x44434837b06fa) (w 0xdf43f18be880c7 0x18c3d0896d13ea 0x74400880011a22 0x6a40ee894280c7)) (q (w 0x3e541ff814717aa 0x2fa4142862f1842 0x25b4012834713ea 0x28e00880010f42) (w 0x2fe688806303a2 0x34440e8898f1909 0x3a0c14340c5811a 0xd0c1a3837904fa))) (q (q (w 0x2bc03181d11c22 0x2fc68882ff1a4e 0x20ea031c0c50022 0x1b9c0be818914c2) (w 0x18c1bc824504fa 0x74406282ff1a4e 0x2340088d11017e 0xde414087be80c7)) (q (w 0x18e03180bf0022 0x18c17f898f05cd 0x18e0e88d110d42 0x18e03186bf1e8d) (w 0x18a046c3870021 0x4292031c08d01ea 0x2fe50788a510d6 0x208a062c0f90119))))) (q (q (q (q (w 0x23d42f280c5050a 0x1a8417580bf1082 0x23445281890dca 0xc8c1698f611076) (w 0x9141468e1102fa 0x2fe008827704fa 0x4400080f50fe5 0x14447658bcc81af)) (q (w 0x87401340db850a 0x2fc1408245004a 0x35c0088063107a 0xb4c00080da81d7) (w 0x4413e827702fa 0x62441d80eb0b8e 0x2fc3f980d70df6 0x18c10e8001107a))) (q (q (w 0x2fe0088245051a 0x2489340db8f42 0x32544fa8be919da 0x3ae3f180110002) (w 0x1f8c07589f5056d 0x874008800112da 0xbba05fc0db017e 0xcf206dc3850b6e)) (q (w 0x60c04640eb8236 0xa34008837905fe 0x23d428840bf817e 0x4be000855114fa) (w 0xe341c58f6d0901 0x4fe0bf853b146a 0x54e1bc82ff02a5 0x1c0439c813f18f1)))) (q (q (q (w 0x1dc43b5876505fe 0xa242ba88230fde 0x140428881510b2e 0x4bc0ae85f10bea) (w 0x42e3855114fa 0x624339412f8022 0x20f4708812f1076 0x23407a821d00c6)) (q (w 0x4fe30c8840825f 0x5f41c5863f0ced 0x2b1a0a8c5b90b6e 0x19e20adc0470002) (w 0xa14012415d82a2 0x17e46b841838022 0x62413e81528353 0x43f98c5f1076))) (q (q (w 0x38945db41538022 0x208c30c81ab885a 0xf3439c882d19fa 0x27c1158a9f0dca) (w 0x165c41e80bf00c6 0x11c3f9818902a6 0x14340088001025e 0xf42bb41b98a26)) (q (w 0x208c06286b6807b 0x31651a8f2902fe 0xf3441689570716 0x2fc031809f007a) (w 0x54c2db8597107a 0x20ec47384130b8e 0x4413e812f0372 0x3d454684d48373)))))))) (q (q (q (q (q (q (q (w 0x1cc433b86c508d2 0xe34040840f09ca 0x4413e80010fe6 0x8ac3b185748103) (w 0x20b20e4c1890a06 0xf41e383cd0102 0x155447385330826 0x27c0e4883b0b8e)) (q (w 0x165c0dc88410a22 0x20f4031827d02a6 0x44000812f0fe6 0x374c48b81508103) (w 0x144478b883a82a7 0x1fcc10e85f90392 0x4441e80630002 0x19c6a941b98102))) (q (q (w 0x208c062883b0312 0x1fcc0dc88411e52 0xf3441681530002 0x20f40318413007a) (w 0x19e09780810022 0x17841bc8fd90651 0x54c1dd80670bce 0x104c01e83cd105a)) (q (w 0x204000883d00c6 0xf60978011008e 0x5f431b81ab0c2d 0x208c28e853f0d72) (w 0x1ce43ca882d19fa 0x2a7c42086e5079a 0x20ec0c481c90456 0x20f405f80630a1a)))) (q (q (q (w 0x11c04080010fe6 0x19e01e812f0022 0x273c2ba85011e2d 0x17d412282270dc6) (w 0x20f4031821d0aa6 0xf400880810002 0x1042062c0670b8e 0x1da40bf872f1b06)) (q (w 0x171c1e68577153e 0x20b448b815c82a7 0x18c2fc851102a6 0x314040812f107a) (w 0x9dc06d415380ce 0x2be45bf838b02fa 0x27640a8415d8022 0x89c1228deb01b6))) (q (q (w 0x14042ba876b121e 0x3140a9884102ba 0x18c01e80670b8e 0x11c040883d017e) (w 0x1a0201ec12f0022 0x5f42e3867503b2 0x2012033c01104ee 0x19d430d8e8b013a)) (q (w 0x874033883b0a06 0x43f9883d017e 0x32244208063048a 0xf42cb827702fa) (w 0x4bc0088081013e 0x19d46df817c80cf 0x2762fc80111ee2 0x21046448ac702f9))))) (q (q (q (q (w 0xf42cb8067013a 0x11c0008081013e 0x25b201ec011025e 0x441bc803d064a) (w 0x80c147826080cf 0x2822040c17d1016 0x924402857707a2 0x1af44e780810baa)) (q (w 0x290c0c0818702c6 0x2bc07a8c850d6e 0x20f4031836902d2 0x44000803d0fe6) (w 0x27d403382ff06fa 0x441bc803d12da 0x24ec1b68c2080cf 0x346c3b582971082))) (q (q (w 0x3d46428027162e 0x2fc10e806702ce 0x1fcc41e837d05fe 0xde401e896d0002) (w 0x2c3c3e840278022 0x236c02e86790cae 0xd0c1a28e8b0426 0xde44b68027004a)) (q (w 0x2fc10e80110002 0xd0a013c67f007a 0x2e4c3eb405d9772 0x2ad408d882d00cf) (w 0xcf43018119085a 0x1f8c4208805052e 0x441e896d0fe6 0xf464a861b0cfe)))) (q (q (q (w 0x89c371899f11d6 0x9c02e8063048a 0x1e84008821d017e 0x42013c09f007a) (w 0xdf4008405d997e 0x271407a8a428103 0x914031863b00ba 0x29ea04ec03d192a)) (q (w 0x2f3405282c720d6 0x195c32a8147161e 0x236c288903705c6 0x60c1a286810426) (w 0xc9400080250686 0x31c15240a58022 0x13f441680af81ea 0x2bc00840c58022))) (q (q (w 0x21040628680815f 0x3aa06dc027050a 0xa5c77986f911d6 0x130458c40eb81f2) (w 0x3e54340842d09b2 0x59c4e2412f8e42 0xa5c0758a3f0fae 0x208c07c812f1082)) (q (w 0x5f4052880501b6 0xde417f83250646 0x874008809d06fa 0x23401380bf00c6) (w 0x9c01e896c804f 0x2942013c03d0f42 0x8a46a9851d048a 0x1cec48788e30eb2)))))) (q (q (q (q (q (w 0x8f201ec1890e7e 0xf1c4314063885a 0x120204ec58d0b1e 0xe2a01ec393007a) (w 0x11c7be856d17b2 0xefc2d889ea814b 0x18ec32e86750cee 0x36a205fc0110646)) (q (w 0x1c8442040db8766 0xf604f803c81d7 0x20ec82f89f31f85 0x4be046817f0312) (w 0x17c40a8c65506f1 0x2940be82770b5e 0x9c2e28bd50ab6 0x29429741538022))) (q (q (w 0x29600886550abe 0x171400882771699 0x606595801082bb 0x9c052815d0cc2) (w 0x18cc097898a814b 0x9f407c87bf02fa 0x57461c82450502 0x29432b846d0ca6)) (q (w 0x9c2e281531046 0x2960088047011a 0x23401382b504a9 0x27c0b8412f8bde) (w 0x20ec0c4808d02a7 0x1efc097808d0aa2 0x18cc1bc82450502 0x442e2818102fa)))) (q (q (q (w 0x4be01380a50b5a 0x4413b815102b9 0x4bc2af8a4882a3 0x171405285ad02a2) (w 0xf2052c011004e 0x20ec04680270b8a 0x127c05281811ec2 0x8740568e72807b)) (q (w 0x143c04680270b8a 0x6047b0883b0bf2 0x2b601385ad014a 0x2f5405681fb1081) (w 0x35c013803d1046 0xf605281810cbe 0x208a056c0111a4e 0x1d6c00a870118f2))) (q (q (w 0x1404287851b152a 0x1bf43ac851c81af 0x44c488411a46 0x35c8158805014a) (w 0x57429f883b0312 0x2342d782771bd2 0xbfc008803d004e 0x12dc28f40a5815a)) (q (w 0x13f454a412f804e 0x544097882c82a3 0xbfc06b80a51046 0x14fc41d8189015a) (w 0x16bc0ae8de91f76 0x1714046803d04ee 0x346a01ec0270022 0x27c5de8171015e))))) (q (q (q (q (w 0x2f41638c67028e 0x2041bc86790cae 0x20ec0c4882d0dda 0x1fcc01387a11556) (w 0x2060088001007a 0x204052c18106f1 0xec50a40818022 0x2b40408840815b)) (q (w 0x292040c03d0f42 0x9c00880810b66 0x1982040c03d0f42 0x2f5405ecc7b1666) (w 0x9c2d985b10302 0x1e8206bc03d0f42 0x267205ec181017a 0x422c30180d10522))) (q (q (w 0xdc034806b1652 0x24405a80b30056 0x1cbc41f87bf006a 0x1ba449f899f0d62) (w 0x1f5c0e882250dc6 0x136462984f10b26 0xb4432e861b0cf2 0x5f402e81af038e)) (q (w 0x2f45ea80bf0962 0x62401387a10302 0x44000803d0fe6 0x3e2201ac0d7048a) (w 0xe2c0308e3d01da 0xfd4004806509ea 0x19e431c89f91212 0xd40bd86ed041e)))) (q (q (q (w 0x35c05688410a1e 0x44555883b0102 0xf441680270f42 0xf1c55e88048013) (w 0x1af44fc80ab127e 0x27c521816303a2 0x19e431d84d900ba 0x9c3d0821d0cea)) (q (w 0x401e87f301ea 0x20b406b82450022 0x214201ac009002a 0x314402803783de) (w 0x210401a83790302 0x1fcc0138009002a 0xda004c0110002 0xd6376862f0002))) (q (q (w 0x20146918f9f0dfd 0x210427687d7006a 0x1bb42d9862f0cf2 0x1e841bc82ff0302) (w 0x9c555883b0312 0xf43f9800909fa 0x54a01ac0110002 0x20ec0c48035048a)) (q (w 0x1fcc00484fd1556 0x2601380110002 0xf410e827500ed 0x4400080091046) (w 0xde417f8516806b 0x208c3f98035006f 0x2401288050002 0x1f5c376862f1082))))))) (q (q (q (q (q (q (w 0x9c2d9867909da 0xd601e87a10022 0xd455584c3006d 0x208c3f984ed0fae) (w 0x2401288050002 0x18bc42085b30cf2 0x1e8400880270dda 0x2e9c3c24035807a)) (q (w 0xd441684350a0a 0x18bc33c884109b2 0x1fcc37685b30c36 0x20140008823004e) (w 0x443d08009004a 0x29c0844035807a 0x1af40948103086a 0x3ebc61b403798ba))) (q (q (w 0x210401b882280bb 0x9c01a818100ba 0x1e840048025100a 0x44000803d0fe6) (w 0x604008882d06f2 0x1741bc4037806a 0x443d08001004e 0x17601e80350302)) (q (w 0x29744e28c4d0fad 0x1e840128805188e 0x1fcc08180350302 0x40048823007a) (w 0xbac37f891b0022 0x210414b88230206 0x24012880500ba 0x401e87f30f42)))) (q (q (q (w 0x20ec0c4805d8022 0x18600880010fe6 0x2f4259855701b5 0x2400883791202) (w 0x1740bf80350302 0xf43d0802700c2 0x2ea425a4009806e 0x16ac33c8df308e2)) (q (w 0x24708802712da 0x415987f2806b 0xb414087bf048a 0xe2c1fa859103a2) (w 0x4433c8df308e2 0x38444b685ab0b8a 0x2a9a01bc0270012 0x1e1c3c1890f11c6))) (q (q (w 0x27c4ed8413048a 0x9dc0be8c89006e 0x9c86085ab005a 0x244b68e110022) (w 0x13f40a38e80807b 0xd146ec837b0932 0x10b440280251556 0x1fcc30085ff052e)) (q (w 0x41c430d86790002 0x32244208df305ae 0x4304016827702fa 0xdc5b880350022) (w 0x9c2e28e110b56 0xd601e800912da 0x27c01a85010139 0x91401b89db0826))))) (q (q (q (q (w 0x38442d585c5005a 0xd6004896d004e 0x46426484bd1059 0x39cc3718345127e) (w 0x9dc13e88a520e2 0xb46f984d9048a 0x43f9821d0cf2 0xd441d85ab0022)) (q (w 0x1d2c1e389d103a2 0x24708896d0b8a 0x23740164037804e 0x16ac01a80370a1e) (w 0x9c004896d1c22 0x9c417840098022 0x4400487e712da 0x20140da8840804f))) (q (q (w 0x94712861301f2 0x4400087f31046 0x30404288e4806b 0x4400487e704e2) (w 0x2e472c4037907a 0x4640418c9f006e 0x20140218345125e 0x210405780f513a6)) (q (w 0x20b401a828502d2 0xe2c48b8b5f08ce 0x172401680010fe6 0x16dc138837d05fe) (w 0x5f449c82d71f06 0x243f380110b72 0xd601384d912da 0xd1407a8a2d1009)))) (q (q (q (w 0x20b416383cd028e 0x20f41be80010fe6 0x447c18271005a 0x13644b680090fce) (w 0xdf401a8f1f0f8a 0x9c2dc817d04e2 0x25b400487e70022 0x5f449c82d70cee)) (q (w 0x1f9c00880270b72 0x395201ac96d0012 0x243f38001101a 0xc424c40378022) (w 0x9c400081ad1b96 0x243f385c90022 0xc42f4816e8063 0x140c2ba876b0d8a))) (q (q (w 0x4645878147136a 0x60c1a286771082 0x1dcc0e880370066 0x3e0c16b80351076) (w 0xdf449c800102fa 0x44138802d107a 0x165c00487e70b92 0x9e4b680270b72)) (q (w 0x3a2407388cd0931 0x3a0c6d58345000e 0xcc49c8001136a 0x17242fa80b90306) (w 0x243f3827106fa 0x10ac32140078022 0xdfc05c80070cee 0x6fc0c185f5112e)))))) (q (q (q (q (q (w 0x9c0bc8f9b0396 0x172449c837d005a 0x1f9c000896d04e2 0x5f2003c0110012) (w 0x1f9c1318ea713ea 0x4400380470012 0x2bc4538804804f 0x1fcc00487e70bf2)) (q (w 0x1c82018c0110002 0x1afc21686a11756 0x28c40282a52102 0x18bc7ca88db09b2) (w 0x1fcc07a80311082 0x11c753800102fa 0x1c1bc832305fe 0x243f3802706fa))) (q (q (w 0x364472a40278022 0xb9c3178c21051a 0x327c350884102fe 0x3cc408d86bf018e) (w 0x3d417f8263100a 0x3a9c4fa817d1c62 0x11c3f980090fce 0xc60088001000e)) (q (w 0x243f381e70145 0x180c2168d4c806b 0x1be4042899f047e 0x84c14b8ef3190a) (w 0x19e4420861b0b7a 0x1f5c2768f950cee 0x3d401a88050062 0x244c1318e3105fe)))) (q (q (q (w 0x1fcc41689f502fa 0x1f9c7538001004e 0x4400380470012 0xc60c08006804f) (w 0x31ea01acbd518f5 0xc40138007017e 0x440038ea702fa 0x1fa003c0090fce)) (q (w 0x19e40a580b707ea 0x8fc10d88d10b22 0x244c13181eb0b66 0x1f9c01385cd000e) (w 0x1c22003c0110012 0x58a013c33b0e52 0x1c708403191fe 0x1a8459282e8806f))) (q (q (w 0x5fc07a81630d7e 0x172411f80851af2 0x4400487e704e2 0xf600387a1011a) (w 0x2822021c0070f41 0x5ca02ec185031a 0x17c432a81e70002 0x37a428689390b92)) (q (w 0x10c00882710426 0x243f381eb006e 0x5fc6c34061807a 0x32143ac80851ca2) (w 0x7a477982970dfa 0x7ac41e81e7100a 0x17242f8853f05fe 0x9c41098de91076))))) (q (q (q (q (w 0x1f9c01e893901ea 0xdc04680110012 0x1a4030884080d3 0x29401b40618086) (w 0x243f3804304e2 0x24e2021c0610022 0x1f9c00882130cb2 0x10c01e80370012)) (q (w 0x10e13887a0807b 0x1f9c2e4803d0149 0x1e8401b80110012 0x1f9c0038043000e) (w 0x22cc003c0110012 0x460038a748013 0x1c0401bc0070cf9 0x105406c403d85d6))) (q (q (w 0x1c5a04043882e 0x1a600386c280c3 0x25aa035c13b1081 0xc9c40d4077800e) (w 0x297a03fc8211032 0x36f40be4081800e 0x2272041c9231226 0x1c6ad408d800e)) (q (w 0x22c2051c7e7013b 0x8545ac40a5800e 0x2ae0038ad4814f 0xce2056ce7b109d) (w 0x2102057c12906a2 0x142c02240b3927a 0x942d88034808b 0x2d619189f51bda)))) (q (q (q (w 0x210205bc4491081 0x183c42040b9854e 0x2fe3098840817b 0x1442060c50b1081) (w 0x1c1b940c58bf2 0x35e2fc82b8818f 0x210206cc62f1081 0x1c32540db8c6a)) (q (w 0x3b6003864c81cf 0x2102084c4471081 0x1c2eb412f889e 0x51e00385d88277) (w 0x21020a5c0070cd5 0x1c1b74151855e 0x57600385de82a7 0x21020b7c00710ed))) (q (q (w 0x17e4287417193ca 0x606515884082e7 0x1c720c1cac11081 0x2aec4204187800e) (w 0x6b60038a808357 0x1d3a0d7cb7d1081 0x1c44241b5800e 0x71e00388888373)) (q (w 0x1ea20e4c0070f55 0x1c21b41cb800e 0x7760038a3283b3 0x299a0f4c0071509) (w 0x17e45eb41eb800e 0x7be42f884083db 0x21020fdcc1b1081 0x2fcc4204211976a))))))))) (q (q (q (q (q (q (q (q (w 0x8965cf88408437 0x1b82113c0071971 0x33fc4204235800e 0x8ee66e88408473) (w 0x2fb211fc0071115 0x43c4204255800e 0x98649d8840821f 0x2102131cd911081)) (q (w 0x17e432042759d66 0x9f6610884084f7 0x2102140cf0f1081 0x1c38242859852) (w 0xa2600389aa850f 0x2102152cf291081 0x1c77d42a799ee 0xabe79388408557))) (q (q (w 0x1e92159c0071671 0x3f9c42042b5800e 0xae65548840856f 0xd5215dc00708c1) (w 0x1c69042d3800e 0xb8e003897c85b3 0x29ba177c0071219 0x1c80442f1800e)) (q (w 0xc96003903a8647 0x2102194c5f917d1 0x2de4420433d9dd6 0xd0e0038f96867f) (w 0x3dc21aaca371081 0x17e420e43698bf2 0xdbe0038ae486db 0x1c621b9cbcf1081)))) (q (q (q (w 0x17e4657437f800e 0xe260038a72870b 0x2faa1cdc5f913c1 0x1944420439d8bf2) (w 0xe866ce8840873f 0x21021d1cd251081 0x1c6ac403b8076 0xea60038522874b)) (q (w 0x21021d8cea51081 0x65442043b38976 0x6ce00381b2832b 0x2dea1dac5f91461) (w 0x1c58643b78bf2 0xeee0038a868773 0x21021dec9591081 0x3df442043bf9286))) (q (q (w 0xf0e00389d68783 0x1321e2c007099d 0x1c88e404d800e 0xf760039040879f) (w 0x29da007c007001d 0x1c37b43e1800e 0xfae0038fec87c7 0x312a1f7c0071169)) (q (w 0x1c3a843f3800e 0xfde003896887eb 0x11ba1fcc7071081 0x17e440e43fd800e) (w 0x1006613884087ff 0x21c2201c0070fa5 0x5244204405800e 0x102e2fc89448293))))) (q (q (q (q (w 0x232203ac0751081 0x315c420440d8bf2 0x106e7ca8840881f 0x7a20ec0071659) (w 0x1c08b401f800e 0x4560038114822f 0x2c7a20fc0070da9 0x1c1bb4425800e)) (q (w 0x109e00388a086ef 0x210200ac0151081 0x1c03d402f805e 0x476003811c80f7) (w 0x4b20e6c1cd1081 0x1c7cc412d800e 0x55e0ab88408853 0x210210cc0070431))) (q (q (w 0x1c82c442fa11e 0x8361068840886f 0x3d42156c0070559 0x1c0a7443b800e) (w 0x71600381c4829f 0x210212cc5f904b1 0x1c0af44459432 0x9ae003826a82bf)) (q (w 0x2102145c28b1081 0x1c16a40e581ca 0x78e0f1884085ab 0xdaa165c0070595) (w 0x1b4420436b800e 0xdc6003837080db 0xd02003c00704fd 0x7fc420427f8bf2)))) (q (q (q (w 0x1662fc805883ff 0x21021a0d0b71081 0xf340a64045808a 0x111e0bb8984829b) (w 0x36ea224c1b90f39 0x2dc437444d9eee 0x114e30e80ec889f 0x3d7222bc5cf1ead)) (q (w 0x52a230c1d90a06 0x14340a44467935e 0x6e4388414987f2 0x3f34166840288d3) (w 0x11ae01b86a70526 0x1a0a237c5411ca1 0xa5c1ff447382f2 0xa5c20f43ff8fda))) (q (q (w 0x11f608c81ea88f7 0x2f205fc28d017d 0x24640a54485885a 0x109c3f844898e26) (w 0x123e2dc827c891b 0x124615782a50bdd 0x205448f846904d5 0x2dcc13b90a1042a)) (q (w 0x5dc0bd82db1b5e 0x205210ac9170b72 0x86440f426b8eaa 0x99c3f3826b0f92) (w 0x866122827904ee 0x17da13bc2db158d 0x24429f87bf0846 0x20ec0e481c5032a)))))) (q (q (q (q (q (w 0xb6c40a883d1a72 0x210c13b87e70123 0x2dcc7a485c90b8e 0x245c2dc88230432) (w 0xc1447c83a8832b 0xa343f382451ac6 0x3bc35c85f70b92 0xa94248829516ca)) (q (w 0x5405b8ec7055e 0xb6c48b8215032a 0x16e433c84e90b72 0x10a20cac5b904fa) (w 0x15742dc85f720a6 0x99c6e887e6838b 0xbfc1714215848a 0x3f742e486610fce))) (q (q (w 0x7146ff87bf042a 0x157427288151076 0xdc38d85b9122e 0x10a210cc19506d2) (w 0x1f942fb8815060a 0x16e448b855d0432 0x304210cc19506d2 0x1f9448842778846)) (q (w 0x5dc16d821915a6 0xda42dc89170aba 0xb743004219832a 0x16e410c8678854b) (w 0x6a20cac19504f6 0x171c04841a982f6 0x19d406d838b1fba 0x2463f3802d0b72)))) (q (q (q (w 0x9da10cc03b0cf1 0x2d7c74942af8aba 0x3c6a16ec5b9055e 0xda60bb8de904ce) (w 0x2d7c02381c51029 0x23c3df41c59d26 0x20b441e82dd1b3e 0x5cc0fe81d911c6)) (q (w 0x397216ec5b904fa 0x3ec47e481a7000a 0xda45af8267018a 0x104c16e85c71bd2) (w 0x6540bb82db038a 0x69e74985b904fa 0x208c0e4873900b1 0x13c40d3849f17aa))) (q (q (w 0x6542dc827d1d26 0x208a0d3c27b00b3 0xc1c21482190122 0x19e42788195102a) (w 0x1646c485b9034e 0x14fc28e88228123 0xd9a0e2c2770076 0x93c1918301037a)) (q (w 0x7141ee87c905c6 0x72438d890f0f2a 0x214c4258057006e 0x36243f38091103e) (w 0x65410182db0cc6 0x19e40ab80590286 0x9aa048c5b9034e 0x15c2e38b73048a))))) (q (q (q (q (w 0x55c02c80911086 0x76202bc5b9034e 0x9ac42140918eb2 0x16402b802d048a) (w 0xb6c570405782b6 0x1d7c538862c80b3 0xc0c365869f0f12 0x8840a741578602)) (q (w 0x13642e487e71cfa 0x10a41dc86791fba 0x174c404880302ae 0x1e542dc82030cc6) (w 0x7644e381c912fe 0x92c7f7414f832a 0x1dca0d3c18902b7 0x5dc2e481c583ce))) (q (q (w 0x8640d387e68433 0xb6c2e983b90852 0x55c0e487950406 0x19d430d86010522) (w 0x80c33185d3029e 0x7244bf87950b72 0x69e1418990829f 0x3f747e582150f85)) (q (w 0x114471642158b72 0x24ac2ae82218ca6 0x4b40e8882305b2 0x62410a867f081a) (w 0x136430d86390fce 0x20c433c86750a42 0xb6c0a785030332 0x5cc0d386490b72)))) (q (q (q (w 0x744194414f832a 0x206428188191cfa 0x69c0a788130ffe 0x271c0b9817b05b6) (w 0x53e0ca805903b2 0x4b42fb82211045 0x1f0433f82af1bfe 0x20bc214836f1fba)) (q (w 0x18e430d867909b2 0x1f9c18285b90cea 0x53c40388170a42 0x4b60ca805904f6) (w 0x1f6440b834f0685 0x34fc0ab414fa28a 0xc1c08f81d113a2 0xd3c1e189cb066e))) (q (q (w 0x5cc10186630ba6 0xdc353871b052e 0x53c0e4897f0f2a 0x65402b8059025a) (w 0x19d430d83fe82af 0x47c1e281d113a2 0x16e416d81571026 0x4b40b9819500b2)) (q (w 0x186c0d38464823f 0x53c08f85b90cea 0x4b414b81c912fe 0x65402c805702e6) (w 0x25e48f8096823f 0x31410b82c70cf1 0x6a42dc83690aa2 0x6542dc82db023e))))))) (q (q (q (q (q (q (w 0x16448e411f80ae 0x1f7c08f85b904fa 0x13d41fd8deb048a 0x19d413e8471058e) (w 0x15c02c811f0cf2 0x15e0bb85b9032a 0x166173818f05c9 0xa9a08fc48d0fd5)) (q (w 0x8e414a83a301be 0x2fe30d80be81bf 0x4b6218846304a9 0x38fa0a7c1d108c1) (w 0x36b41dc853f05fe 0x55e0dc877504ba 0x20520c7c0ef0775 0x1dc20abc7bf02ae))) (q (q (w 0xc1c0a9419584f2 0x69e3bf80a48333 0xff20d4c44913bd 0xbfc20e421585fe) (w 0x8860838258842f 0x8e643981291605 0x47202ec05d05d1 0x244c0be426b8236)) (q (w 0xd0422689b884ef 0x20ea13cc0010fe6 0x31430e8f9d229e 0x46008824284f7) (w 0x8bc6f084571075 0xdf4421883f048a 0x440e885750a02 0x2114591827b04c6)))) (q (q (q (w 0x273c174817f04f2 0xddc43d86a10eea 0x3d40e481b90396 0x20fc3f982d7059e) (w 0x1d844218001107a 0xdf2008c27705fe 0x3ddc1bd80110386 0x1a84092805c8023)) (q (w 0x20140e4818703d6 0x80c3f9883b0432 0x2140bf803080bb 0x17417e8a251af2) (w 0x1fcc17f8b2b01ea 0x11c13885c90002 0x153441640319272 0x327c08d81290fae))) (q (q (w 0xb5c07a879702fe 0x17244028ddf02fa 0x15c49c82ff04e2 0x20b2023c0010fe6) (w 0x13f42cb81d107de 0x7fc6ca8fdd076e 0x172441e80470066 0x15e49c800104e2)) (q (w 0x4d40b489d31261 0x5f416789931742 0x22c4168d6b1ad2 0x15c22388450022) (w 0x1762e4893904e2 0x4a430e80df1059 0x3d44118c9f07c6 0x14fc0bf8525055a))))) (q (q (q (q (w 0x43f989830f2e 0x211417f80311086 0x172449c827100ae 0xc44bd805d100a) (w 0x15aa02bc9390002 0x11c4b287730426 0x9c42e480011bbe 0x11e02b89390062)) (q (w 0x53a02ec4470ad5 0x7fc7ee8d690b2e 0x20ec023821900ba 0x9c4018893900ae) (w 0xc6000883d0b92 0x11e595827f03fd 0x341bb826d0239 0x35a40e889310aee))) (q (q (w 0x186c313861d021e 0x72c43d89cf1f3a 0x11c4228b230392 0xc441f8b2b1086) (w 0x441d832d107a 0x36008837505fe 0xdd400681770389 0xde4006c0110002)) (q (w 0x166430d83f280af 0x8cc7ea8055040e 0x51c42185450476 0xcb44228b231bc2) (w 0x1dd415e883b0a1a 0x20fc0e589cf0372 0xa947ce4055907a 0x210c30d896108de)))) (q (q (q (w 0x15405a8db70682 0x72443d879512fe 0x15c122826902fa 0x1fcc10e800d1c62) (w 0x20ec41e8031107e 0x3e04168400d8002 0xd9410587d715ce 0x1b5c02c829102ea)) (q (w 0x144c10e83e70e46 0x43f981c90d42 0x7441db4055907e 0x117c2a580550aee) (w 0xc9c51780ed075e 0x72443d861d0192 0x20fc00081cb139e 0x1da02ac37905fe))) (q (q (w 0x1de4042805781ea 0x43f980551086 0x2c8c422800d107a 0x390412040558062) (w 0x311c08c8085085e 0x23bc00a8823152e 0x246c00680550d02 0x15600087f3014a)) (q (w 0x91413782d115cd 0x211441e883f00aa 0x23c01540558062 0x11c1bc402b8f7e) (w 0x3c44397802b04de 0x365447784fd014a 0x20fc00680550066 0x8a006c83d0062)))))) (q (q (q (q (q (w 0x246c08d87d702ce 0x208c08180a503d6 0x3440280010fe6 0x2e24416402b8022) (w 0x1fcc07a88050712 0x36015800d0002 0x40b3826b0fad 0x1efc07a80aa8057)) (q (w 0x43f988050056 0x402b87f28057 0x1812019c7bf011e 0x2584437842d16aa) (w 0x44015867f1946 0x342e781c912fe 0xa9c61a844e808f 0x4644b18047039a))) (q (q (w 0xac503867f023a 0xcc0b38001001a 0x11c22040338022 0x1f5c4b1873315ea) (w 0x26c08c81670006 0x34c48d87bf012a 0x2ac03b81eb08b2 0x21141f081a70f5e)) (q (w 0x208c01281030726 0x173c41d802b0066 0x44018883f001a 0x1102006c0010fe6) (w 0x69c22c80d30e6e 0x12c04d839307c2 0x18a2008c07703d6 0x6a420e82b508c6)))) (q (q (q (w 0x3b0c3d640258b32 0x2b22015c17b0636 0xc141448a290662 0xbfc07b816e8063) (w 0xae01583988067 0x11e04a812702c1 0x19ea02ac03b0835 0x7aa02bc46d09de)) (q (w 0x5427f405981ea 0x22e1328dc680bb 0x2ae221874909a1 0xbac63c804b02d5) (w 0x1b143808a97188e 0x43e33f8934816b 0xc840cd88d90a75 0x9a0a3c5590cfe))) (q (q (w 0xaa40be414f8252 0x5a61a38d8d1262 0x151c28c83ab01cd 0x5be0fe8de482d7) (w 0x266a0cdc26717a5 0x12e425f804b07da 0x129425083c90556 0x85420e41a9886a)) (q (w 0x13f457888228387 0x2489a41c58012 0x208c0e287b90f66 0x30c85541c589fa) (w 0xbc448d824503a2 0xd3c08d80a5056a 0x409c817817c83fb 0x19fc042809f0fce))))) (q (q (q (q (w 0x4d409b800a83ff 0x84e08c80588407 0x3f4206ec0dd00d5 0x1a9c3458153036e) (w 0x23c21342158e36 0x1c4408c82a08433 0x71c05f8186845f 0x71e27e8444817f)) (q (w 0x26fa11dc5cd0e85 0x5ec053426389fa 0x5ee2e382fc814f 0x113a00ac0150679) (w 0x13f4055426789fa 0x9a682e868a8157 0x9ae40a84050f7d 0x37a136c0b709a1))) (q (q (w 0x2e3c4af41cd839a 0x8240f042778d12 0x7861e68e7d0ae6 0x8f2048c0911ca1) (w 0x10940c380a50bf6 0x3122104c30b01f2 0x1a5a11ec1b7040a 0xad41dc835f0626)) (q (w 0x9e60dc87111962 0x54c19c82ff1349 0x2edc30d848484f7 0xf44635427d9102) (w 0xa0e1c982aa84ff 0xd20fbc1f71701 0x341201acbe709e2 0x684020829185ea)))) (q (q (q (w 0x3d4c24589fc8083 0x39dc05d817c8543 0xb142a88a4f0bda 0x5f423a84548177) (w 0x2dac5578a0503da 0x17b46ff8e77095e 0x13f402e80bb0aa2 0xc3416081528177)) (q (w 0x1eb415041ed853a 0x13f402e81a11a0a 0x212411182ea8543 0xa9601b8701052e) (w 0x20ec83883591085 0xbfc14882f9006a 0x1dd407787d7108a 0x7f40e18b510772))) (q (q (w 0x205409481b90712 0x20b41e787f30002 0x99441f817d09fa 0x1fcc12283b504e6) (w 0x1744168805079e 0x96c41f403589fa 0xbfc0b786970772 0xa6c17c883d0d1e)) (q (w 0x7a40b9828d029a 0x9040e888450342 0x3bc1a6834b06a2 0x21404a809b0186) (w 0xe240e18747138e 0x19fc05281d9084e 0x1fcc00088150252 0x13f402e882d079e)))))))) (q (q (q (q (q (q (w 0xd410c87be83d3 0x13f4416880503d2 0xd404087e6806b 0x13f441688050252) (w 0x18040b78960806b 0x10741ae82cd108a 0x1bd465d81ed061a 0x1c444bf80f3196e)) (q (w 0x5cc0dc81c900ee 0x93c41f87bf0176 0xd4196805d04a2 0x464000881505b6) (w 0x13f4416812312c6 0x14b46b5817c8177 0x2fdc33f80bb0fce 0x2ee01a80690232))) (q (q (w 0x20ea0f4cd8d02f9 0x20f40e890851a82 0x45240b28dcf018a 0x2fdc0f481770326) (w 0x8ac28a819082cb 0x18840e880ed0c02 0x1bd465d834703da 0xc540798cb70dae)) (q (w 0x3bc0b287e70496 0x243c3c8897f138e 0x7240ec80770e36 0x2ec42180370372) (w 0x17403481190246 0xd419684fd105a 0x2ee000881505b6 0x2054076c1b3006d)))) (q (q (q (w 0xc541dc41658002 0x7a429681779086 0x4645fb81650fce 0x2ec0008815006a) (w 0x25841f5406980d2 0x90441e81a1079a 0x30c3f381d103ea 0x19fc0348085013e)) (q (w 0xd427e882d00ba 0x247c0bd807880d3 0x53426c82e50cf2 0x20f41f785970876) (w 0x2ee3f9882d03a2 0x5f405d81190551 0x25844e981970016 0x3441e83cd07d6))) (q (q (w 0x7440f381f302fe 0x30c1208a5b0f7e 0x20b433f8085011e 0xdc38080a50e8e) (w 0x5a205dc1d9138e 0x368a0a6c1970346 0x31441e853d079a 0x43e33f814d021e)) (q (w 0xac441e896103c1 0x3ec08c810f02e6 0x2ec03b816101fe 0x271c397832d0fce) (w 0x29448d804703b2 0x246c5d6882d0fe6 0x17403487f3014a 0x272034c03509fa))))) (q (q (q (q (w 0x5943f940bb81ea 0x9143f3809f0176 0x350441e410f80d2 0x8c44e3820711fa) (w 0x8b400581d9056a 0x5cc41d8193033e 0xc3405882a10f5a 0xcb402e82ff0622)) (q (w 0x8740348245006a 0x11c0008815021e 0xee427e882d0012 0x440a8069048a) (w 0x2054034824502ee 0xc141dc40358002 0x3d4011826f102a 0xd43f980a51236))) (q (q (w 0xd60348245021e 0x3f2201ecd390079 0x14340c1406987b2 0x9045a182428163) (w 0xd4510838a821f 0x3b612880ec829b 0x59634a872707a9 0xfaa0b4c8ef18f9)) (q (w 0x197a0bbc05100a6 0x20120bdc31b1e7e 0x60e40a87f3062e 0x21471f81bf021d) (w 0x27403b81150fce 0x13fa08ac0350cfe 0x17c8a54193806a 0x65e4c98b6680bf)))) (q (q (q (w 0x197a0d1c1e70fcd 0xa147a084cd1326 0x79e81f903c837f 0x17e02f82030689) (w 0x5f47a58f930185 0x20ea061d0cd09da 0xbfc1f68fd30726 0x2d44343836b048a)) (q (w 0x1a7439280c3108a 0x48404d87e70046 0x1c443ce87d7024a 0x1dc04e891b0e5e) (w 0x2940dc81fd03d6 0x129c712849f100a 0x3dc00088150946 0x55a061c0351046))) (q (q (w 0x79c41f807703fe 0x5ec0be80f70002 0x38940c988230186 0x5020abc49f006a) (w 0x17c3f38077033e 0x5ec0be8157013a 0x19fc0c980f70186 0xd44118e25093e)) (q (w 0x205417f8c4c80bf 0xa940c380230fae 0x1dc14b891b0236 0x19fc40280a500b2) (w 0x50601a882301f2 0x4646c6819702f9 0x50404e80590fce 0x127c02f87f301f2)))))) (q (q (q (w 0x17e01a88231c4a 0x17c0bc80f70229 0x17402fc0351046 0xefc2ab891681f3) (w 0x68401441578836 0x30e06180f88053 0x20541e081670105 0x1c043eb87bf0062)) (q (w 0x23c3f3891b0e22 0x2940dc80370236 0x3dc02c8077013a 0xc640280351046) (w 0x1fcc10d81150185 0x17c712849f0062 0xc601a882301ee 0x7ac04e8119201d))) (q (q (w 0x208c07b817d0107 0x3e402f8031037e 0x45424f80351c4a 0x3e407b8031037e) (w 0x208c02f8e25093e 0xd44114031806a 0x1ad418a800e80bf 0x6e438880a51236)) (w 0x1dc421804b0632 0x29448d80f71452 0x61c03100be 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(3,4612194984013112729647),(4,287),(6,15705055407),(7,792368073669318855703874682890),(8,513466988409577494),(10,71032915302524851386892402),(15,4612172457769041354800),(16,8781708649256550039720),(17,19194314774),(18,37783359595007339110342716),(19,270248416054034454),(20,579425762079726340509839761550),(21,1121499123834781831),(22,139104396075184),(23,8670956121169920614514),(24,1826905),(25,833213764181819406),(26,1827031),(27,432),(28,5679728347962234942314914181677062),(29,121510666362994),(30,8486321959278500765718),(31,1121528812326477993),(32,69823805015469485922312326),(33,34155512103393492073570314),(34,1121525515335147634),(35,19193880587),(36,113648177709826069652488308),(38,32340979549721143571333138),(42,1139547609553887346),(43,1139540462661181597),(44,450586),(45,70730388533077330768281646),(46,14967062642),(47,1826902),(48,213009),(49,1932160244524965910),(51,9335052420824926732316),(52,8781708637710000169099),(53,1035946121862733938),(54,9187446934790850691186),(57,8892375601248845799566),(58,75264155639667351533183090),(59,180238),(60,1135039063197958186),(61,14631256246),(62,108203325485551235583762519),(63,623994323982949520452337795132),(64,385050),(65,12550774806),(68,1752057489169498129),(69,6457139642003507781767),(70,62129386946608),(72,517972787999858726),(75,11807033205447300923548),(78,385046),(81,1425430),(82,428),(83,8117522252871595458717),(84,7084031659498214383642),(85,1035948325248606362),(86,9150666053128802877545),(87,11585118278275161350194),(88,76171477274750968814780530),(89,1062978720179241074),(90,1072090531616993042837090254854),(91,120410953375858),(92,100617462112370),(93,450607),(94,134155586912370),(95,63473070155292609173970966),(96,129208120270962),(97,16644825271),(98,15705333875),(99,175926222979120),(100,563016481593196636),(107,819754100241612915),(108,139104933027954),(109,139104664330354),(110,1035946122198278258),(111,8338914727845095194738),(112,1080966727188471920),(113,9150449853955188408377),(114,8338910223695779127410),(115,1693419988130267224),(117,1139547609016713330),(118,62126769430542),(132,120410819158130),(133,40686628233238),(134,111225787599529898595065903),(135,8781483443984602022030),(136,2351296),(137,981886985562406939),(139,1657386792527601681),(142,1490970),(143,981886985562406926),(149,3320675157441081655311),(150,517967839459205205),(151,120410684416114),(156,67103500542408130997485714),(157,1657386792527921232),(158,9298280541962477576307),(159,124258908258418),(160,122608029687863),(162,1135035763588563019),(163,9187519002831188582569),(164,75264524655616365983866994),(165,1711436585663037500),(166,968390482211733654),(167,409860555399315478),(168,102816619585650),(169,175926223011896),(171,9335174024612539990130),(173,487304290122605574295806762269036482232358),(174,1657386792259289136),(175,96716463911636486173450246),(178,32039854976035745423245318),(180,9187550511534093762735),(181,113652235457531251960594505),(183,1139543212648317146),(184,986406529451376754),(185,15436898419),(186,222104838832168),(187,58830448975883),(192,1017928977057505394),(193,864793395250790422),(195,30790016974870),(199,130872971774374953070288910),(202,75264524642103368145543313),(204,1441218405574606903),(205,75264524673627467636138157),(206,8634112154473641828406),(209,102815948431406),(211,47834259308566),(212,57495885442121480643095490468843241478),(213,1121511768218574962),(214,48384350666807),(215,1139534964968824946),(216,792375319292005981896594251817),(217,1950094376000937998),(218,409875400350056518),(220,413),(222,91277847448039477437923375),(224,15053083657681976754216),(225,824194469963718682),(226,1004423125910388880),(227,986407080079573106),(228,420),(229,416),(230,8338914727844826472562),(231,1058472919313989746),(234,32340684347767820887670790),(236,424),(238,58830046847058),(239,2515296122368783587787465577086982),(240,7342497225312351914061631659786246),(241,986406525491798130),(245,213014),(246,96725355269309309462667282),(247,986407080079966322),(251,8781713157805120544907),(252,1080899648455303210),(253,9335174018015335997554),(254,122599909056541),(255,8228090130622173028367),(256,8633913996085943459883),(259,18438258805648117498970122),(260,544998782736719927),(262,1058472920589369458),(264,6369280797389296321101713841291323),(265,1269815),(266,1072090530805345312993221902378),(267,12415672380),(269,1121515066753458290),(272,7932937721842857205875),(273,130845172359183),(274,9335043409226081976434),(275,175926223003701),(279,21543215118),(281,109417084915129658790273098),(282,2398346971951317467150),(283,3408064),(284,409872651033993238),(285,1058442131310518414),(286,34456489031063755081211922),(287,517972787932479526),(297,4612095881731566403606),(298,63779392733266),(300,6863013050369096867955),(303,33851841631294956146851856),(304,1139547610090455154),(305,986406529451647123),(307,8634062633022300176498),(308,792372901440366748789819793422),(309,864770297319251994),(310,8191345281056015335538),(314,1099002568590942322),(315,7261652348470038093121286408962086),(316,1747465383017193520),(317,6491148554827686996453195635974170),(318,7627032830268672713277070407041111),(319,1630361895557357579),(320,1139547610493157490),(321,56630687907854),(322,1121511768487010418),(323,32989308665882),(324,175926223011895),(325,1121522765482598514),(330,1017933926738837618),(332,75264635318068610969821394),(337,981843548008046609),(339,986406526230118514),(341,4966629390),(345,55617339620467223978008624),(347,9335110974215340597362),(348,1121520564311597170),(349,931043344219167655751412285492),(351,9335052420824390131869),(354,1121528813870252208),(357,6107512851),(361,4611951761045328355370),(362,33539064528951),(364,26391433527334),(375,463901001410535438),(376,32989308600346),(379,792729752825872427),(388,11437526317883373985814),(396,1499200),(398,4126130632636805403974371225820104741190328347),(399,119858981978135),(402,292766964282376209),(403,4612231017211802509372),(405,96723216019022086316499003),(415,1058472919582482546),(425,138550679928855),(426,1099007517198532722),(427,213858702778378),(433,1116998272918495292),(438,6863017558368448749683),(440,4612167936026800963631),(441,1017933924591100018),(447,129361814882671981649944602),(449,100616656707630),(450,626472622171607639805522198643),(451,1581110),(452,6107389974),(458,1080983769819512859),(461,7785363769252576936051),(462,569519521498012310903213572211),(463,71939166909345409331716210),(464,8080642278820318175346),(466,463901001343385614),(467,75264635367608206870896850),(472,8634076146574324047986),(473,102816619257970),(476,4362534960),(478,1139547610090717298),(482,517946396431958042),(489,1753111),(496,56630755123222),(501,58830449360938),(503,59380809293866),(506,481941791085092944),(507,48384350666774),(508,9187564043223428407410),(512,102816619380850),(513,63779392602162),(517,76472712537912401219207283),(518,842273197487636595),(519,1121520566325100658),(525,139104932823154),(526,4362567736),(527,481917599077490714),(528,9187455941986816770182),(531,6107389966),(533,14295900304),(539,481918149437284378),(541,128649035210778),(549,1035948325248360595),(553,13872514559911175979064),(558,104581381609640745281486940),(560,517973337956999210),(563,1418702609883955260),(565,4243233067197262110767),(567,108203325485551235583762470),(569,9335174029561080242357),(573,4243233054552609906714),(574,1269782),(579,12765664862997775466522),(580,1445724207648178236),(583,1139547611097047154),(590,1116994966531817529),(625,3431499767861029175324),(629,121510733349021),(706,15906463915),(720,16175054863),(724,307042983687456023622700843014),(790,921139219441970303187357696050),(835,1441220604597854264),(836,544997684231733304),(838,11806956639300933394492),(839,213856219643910),(840,13651153631026661179442),(841,216055242899462),(843,213308745809960),(844,34456636623030742931537938),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,3449143),(851,3547451),(858,3514649),(866,3547423),(871,3186983),(873,3186987),(876,188024609235026),(877,3318099),(878,32038452888361113923944458),(888,3186995),(897,3383611),(901,563016481593065532),(909,3547457),(914,224306009833544),(919,3514703),(922,9150638968851158327395),(923,186368428949510),(926,3514711),(931,3514715),(934,222654258888719),(938,66524816007216),(940,3481959),(951,33853944816841031007174696),(952,9187564043225508806832),(957,7627097208897392872371151748735037),(969,12482994203),(970,3449191),(972,616563963369134864528970277043),(973,10552672637127211581527),(982,1121499123901980838),(1010,14832836817),(1015,14362787863),(1024,117660226895895),(1044,37782879731927154038095886),(1074,3383583),(1078,136354877808745),(1079,8634076146023963771018),(1081,157236270161942),(1089,1035947773545725979),(1098,891425033308082321392344514600),(1106,11142297321521979711530),(1108,1414199006430904349),(1116,157236270161934),(1119,282266651374322594358569009170),(1120,11437526296992653131814),(1121,1558304301049856059),(1141,3416379),(1144,37783101309053563839152154),(1147,3481903),(1149,157244792987695),(1152,139104932815061),(1159,3547439),(1163,139103053766856),(1164,3416445),(1165,3514655),(1167,136352328237113),(1171,213310893555784),(1177,842267148361449518),(1199,13208413754460270542886),(1200,128658296430691),(1203,1035930179346415643),(1209,3481969),(1215,3449203),(1216,139104395944141),(1222,8486484158686758821927),(1230,1918659564040838266886),(1232,11142315338119445266446),(1233,9150639008432972570679),(1243,1441214007528095791),(1246,9335052420824927125704),(1251,3481963),(1255,3416427),(1256,1139543212648317098),(1257,1040428282691068039),(1263,14020088508102268911676),(1265,8486502191235264069766),(1267,13577366650333239574576),(1270,999919527894032538),(1284,17833685210871661313736710),(1296,999917328870744214),(1300,19193847834),(1309,1121523315976364201),(1310,8634076146574324023500),(1313,216198623455789070),(1319,1121528813870252205),(1323,28110587807869520008265734),(1326,157234122432534),(1329,9335124487216131956941),(1349,986391134678147211),(1354,16175161566),(1355,157236001693722),(1357,13208413754460270772294),(1360,116010826260627),(1365,15772475614),(1370,11585037213481465954351),(1377,75264118773201901591347400),(1387,19193348113),(1390,562985691509047338),(1399,19193315345),(1401,842273747377537158),(1406,5050924178590775604089392517693582),(1407,16175128798),(1410,1842129483595890698),(1418,1121523314097250473),(1425,138554573144173),(1427,1058470171944280203),(1437,224307956056145),(1448,68723839295536),(1456,1085494517279621265),(1467,128107668996300),(1473,1378133375638200343),(1475,1085496717980950733),(1477,9150584977888942637206),(1480,1630361895557636173),(1481,9335052420824926757018),(1484,8781690634857973473415),(1485,475422174020457719277353533574),(1486,1071983720075436198),(1488,120409074057373),(1499,1540287703315832914),(1501,1080966175620202523),(1512,1540294300318351379),(1521,1441220604597854256),(1548,1067475172176052429),(1551,14564376781),(1562,100065692762251),(1567,9335169523761758757043),(1570,1842034374364004401),(1571,157236001693710),(1576,36272091640008665385730100),(1586,17531416866987303042629638),(1591,1121530463137489065),(1624,1441220608355999797),(1626,1747432393037717551),(1629,1819489987075645487),(1630,120409073991837),(1634,129205167055002),(1637,34457448275268036261675048),(1660,98416425255046),(1665,16175055023),(1673,1135039063399309484),(1674,31131758528153741401669642),(1681,11437499272096421175334),(1692,126456051392551),(1696,13355960682153648021546),(1704,10469466139),(1705,1504258906229702670),(1738,15503966383),(1746,968374537145409671),(1776,13577348635934797389872),(1782,139104932954293),(1790,1558304301117038618),(1791,132505379938449),(1802,1116994968142667834),(1804,16643727447),(1808,15772401839),(1817,1071953480082833547),(1837,1071953480081793039),(1840,8486502191231237406803),(1854,1630361895557619754),(1870,842273747646120104),(1926,116562393989269),(1928,14630608971),(1930,481935743770910742),(1934,1630433370859986986),(1943,183623408468015),(1952,136905640812658),(1955,19193520150),(1957,98967926202513),(1967,213858971246598),(1971,563012083009732650),(2000,157233853874183),(2004,767614100285683728870908674075),(2009,139104597270728),(2013,1085497268340654256),(2022,11585037196439035723823),(2026,4612203994514123972650),(2051,34456525915544701768908806),(2064,1121530462466654392),(2070,19193847855),(2091,1425423),(2095,1121528813870317752),(2133,157234122432526),(2157,76473450479738993033724076),(2159,69521425950599285541626006),(2162,1135026965348057115),(2187,216198623455821838),(2193,1139542662824951925),(2213,842273747645841542),(2218,16175054894),(2223,15503966254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539380 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x208c42182090fe5 0x3e601a80310186 0x5f42d981f10165 0x1600282b7002a) (w 0x36c0058b990715 0x141aa837314c6 0x1f5a002c67f0182 0x18c05f401589da)) (q (w 0x1fcc421830b014a 0x208c07c80310fde 0xe2031c0350186 0x1acc355831101d2) (w 0x2bbc1c781fd044e 0x20140018693001e 0x11fc21c8431102a 0x1cf438880170096))) (q (q (w 0x7ac03b86b51236 0x3dc05281b907ee 0x10201cc03100be 0x331441d802b018a) (w 0x1f9c1f0808303fe 0x246c08c809f0046 0xe405281eb00ee 0x17c07b80630062)) (q (w 0x1fcc182800e8073 0x246c388804b102a 0x6e40f580770d6a 0x17c07b8039014a) (w 0x4245bb400f8062 0x6ac18d8c1f0cba 0xd40be821b1e82 0x1e641c5403980c6)))) (q (q (q (w 0x132c106813f081e 0x106060833f07ae 0x5b421587e5014d 0x293c3b8905f038a) (w 0x12e0318035032a 0x40b404280730fcd 0x1a1c388886502c6 0x18c2a8804b05fe)) (q (w 0xa43f3404b81ee 0x21940b1902d010a 0x12c41f868d0e22 0x18c402804106a2) (w 0x211402f80f7001e 0x1061f0883a8053 0xc401a8039028e 0x17c07b805d00c6))) (q (q (w 0xbb402d4039801e 0x3ac04f80052042 0xa421680d90836 0x1cf4042831908fe) (w 0xd405280770082 0x3dc02e80630062 0x1601c800f00be 0x140a8847d0689)) (q (w 0x1602f80f7001e 0x20543f983050305 0xa140be402981ee 0x29439e847f085a) (w 0x2d201cc0630062 0x5c29d87f302fe 0x1cf42ac8481071a 0x29401b80770082))))) (q (q (q (q (w 0xe403180310cfe 0xa419680f7001e 0x20a007c05f000a 0x14014800f01ee) (w 0x9bc0b4400580be 0x1fcc3f381410046 0x19fc01b86c5013a 0x401a87ef00c6)) (q (w 0x1140be400f800a 0x1efc0068b150476 0xe34042808f0fce 0x1fcc0d68077013a) (w 0x1fbc41180630062 0x3c0028001006a 0x208c0188040801f 0x3c00080350fde))) (q (q (w 0x1e4c4164005800a 0x8e1a88024801f 0x2bfa014c2c90295 0x147104031800a) (w 0xe60028d02806b 0x1455540418fce 0x12e0028a94808b 0x33414f874d0de9)) (q (w 0xd43f3405b8582 0x17e04f80ec80bb 0x20a2031c0051b29 0x46c01c87e7013e) (w 0x18c3f340738fae 0xc441f805f0107 0x2ce1538822814f 0x205205ac1db0429)))) (q (q (q (w 0x3d7c65a40bf814e 0x20b2061c16104d2 0x3c4424340c58876 0x26c0ef40db905a) (w 0x109c73e82cb0ae6 0x3c78880c51722 0x198c41e8961105a 0x273c0b9816f0ba6)) (q (w 0x3a640280bf046e 0x2fc0b98e210709 0x354404040eb800a 0x3b6002880522aa) (w 0x11ac4d0818b0185 0x1f9c41e883b013e 0x13b451e842d0072 0x246c0dc871101da))) (q (q (w 0x201401b890f014a 0x2fc074898101d6 0xc743eb40e9800a 0x3ae00281190236) (w 0x2a840bf82ff04ed 0x8844f1839d0736 0xe4c0d440ed800a 0x3e607e8435176e)) (q (w 0x188410281b10db9 0x1fcc02483c50eaa 0x3bc07c882301da 0xe2402387e70136) (w 0x20ec47d883f084e 0x3a4416800f1086 0x246c0dc87910e22 0x2943a3873d0e5e)))))) (q (q (q (q (q (w 0x2fc0e487950d42 0x2a076c8050ade 0xa0a07cc44b0442 0x10b41e381a702b2) (w 0x1f5c2768b9309a6 0x141c981190236 0x1db420a85a6822b 0x1a3c0468de1069a)) (q (w 0x40404a822304f6 0x4540f5816101de 0xe4c5e8895f02fe 0x173459380f91046) (w 0x15042b7866302e6 0x6e43ba87111076 0x29439e891b100a 0xdc35381c90f2a))) (q (q (w 0x165c59d813a811b 0x188430f867b188a 0x1243aa84ed0c36 0x1f9c04687f3012e) (w 0x210c41d854100be 0x1c44074883f01da 0x2fc0dc87910eea 0x1a3c2198926811b)) (q (w 0x230c1c88b910596 0x1d1c0628f1104fe 0x7441e882d014a 0x20ec41f8a9b08de) (w 0x3c41e88051086 0x273c0e4879512c2 0x2fc074808d046e 0x15e412282f6803b)))) (q (q (q (w 0x101c20487e702ba 0x2140dc877500be 0x21b40b0817f012f 0x20fc0758a9b08de) (w 0x20f440288431076 0x25fc4e7801d12c2 0x72411b891b0f2a 0x2fc074808d014a)) (q (w 0x23618a841c803b 0x2014421884506a2 0x167c2ba401d803a 0x13c34d40c583ae) (w 0x7ac0b083eb0026 0x18b414d8331065e 0xd3434f81750f1a 0x25fc052891b0696))) (q (q (w 0x21c0b0404f8392 0x3cc078815f0d36 0x5d434b825f0112 0x22624e841c810f) (w 0x21a074c48902a5 0x132043c1b7061a 0x7ac14380cd0526 0x7600e8814809b)) (q (w 0x22433c877b0ced 0x3b60c288c08113 0x208a033c00500cd 0x19c21680b70db2) (w 0x1cf408d8119003a 0x20144218845014a 0x40c0594067801e 0x2048aa40b381de))))) (q (q (q (q (w 0xec04440f1800a 0x1e443ba8811100e 0x203c078880b0372 0x19c00e81eb1002) (w 0x2e40874089817e 0x17340cf8da505f6 0x27c02e40b9820e 0x2e2a004c00902c2)) (q (w 0x20f441688c3085a 0x1407780a50e8e 0x740f5850d035e 0x19c0448009017e) (w 0x230c23c827c821f 0x20f441f883b105a 0x1cf43a380090a1a 0x6e405281eb0f22))) (q (q (w 0x7405f810f1046 0x19c044884301e2 0x43e3cd882281e3 0x116c09dc737087d) (w 0x11740a288c30596 0x1f9c04a803510aa 0x20e421380130102 0x11dc0f580a50e8e)) (q (w 0x3c400e80670112 0x3c4052891b021e 0x142d081608113 0x127c17f868881e3) (w 0x1405b81c721be 0x21405c9056821f 0x278c052891b02c2 0x140f580ef016e)))) (q (q (q (w 0xf7c60c86788283 0x26f403289170282 0x3bc15380b71442 0x7ac1e9800503d6) (w 0x213408783d280cb 0x246c078885b01de 0x19442e80a503d6 0x224033801d017e)) (q (w 0x3c624f868880cb 0xf5c2c080570299 0x143448b89bd0272 0xa9c0e38a2101ba) (w 0x1fbc00280b701be 0x7ac077801d0112 0xd4c03380bf00ca 0x15e033806503d6))) (q (q (w 0x8f2032c1e30171 0xcec3438be3019a 0x21944758711015e 0x19e09483510d7a) (w 0x4ea004c00f0011 0x37f416584bf09b6 0x4c3a38095079a 0x7ac052891b02c2)) (q (w 0x15c4018809001e 0x4e23b801d0012 0xd44094808d106d 0x4c044c3510386) (w 0x38541f0401380ae 0x200c1e6828302b2 0x208c40388091452 0x4c04480a51236))))))) (q (q (q (q (q (q (w 0x4e0048057017e 0x226184869905cd 0xd5c80380ed0d2d 0x49c091808901fe) (w 0x32c40cc835f00b2 0x201c40187eb01c6 0x1c440e486a1101e 0x4c02b80bf0372)) (q (w 0x6e4388832b003a 0x9e2009c01300ae 0x24c3a6868f1976 0x2260dc87111962) (w 0x10441f2805302c9 0xf6c05840539aa6 0x2343f0800b09ce 0xa9c0b8826d020e))) (q (q (w 0x1408c80b70742 0x2c6008883a811b 0xa7c56e820502e9 0x404001869b0de6) (w 0xc3c5a881b70162 0x12dc16d8351083a 0x210c4118121024a 0xd44331811b011a)) (q (w 0x2014009801d017e 0x33445f408d80ae 0xa1c17881b7061e 0x210c5a8841d03d6) (w 0x2014046835105b6 0x4aa046c057003a 0x50c0c3807701a2 0x3bc3f5866309f6)))) (q (q (q (w 0xa9c13689ed0156 0x12dc02b80bf016e 0x234071801d0026 0x1a62009c0050232) (w 0x1a841af80d10612 0x40c0e4841d030e 0x7402b80131046 0x1fac05f8807101e)) (q (w 0x3d40f5808d01c6 0xd8a009c08d0fd6 0x15c046801306a2 0x96c0634013902a) (w 0x26c7d0401d8606 0x964730882280af 0x17240cd817c811b 0x1b201fc149007e))) (q (q (w 0x3eec2fa85ad0aba 0x48468a406d8b8a 0x37fc01f40ab824a 0x1ae082806a807f) (w 0x1f9c06d808d1185 0x7ac040874701de 0x3c4168805014a 0xa8a046c005107a)) (q (w 0x1a7c12f87250832 0x137426d81d70566 0x9c17f830d0622 0xd4441682531e2a) (w 0x2b5c01f87be8163 0xb6c10e80b100ce 0x20f4007882d100a 0x19c0a7403f8ba6))))) (q (q (q (q (w 0xfc3f388fb03b6 0xa2c02a884506a2 0x20f4416880505b6 0x208c0549154807f) (w 0x3c4168013007e 0x332a01fc005107a 0x23ac15980af04b6 0x8e435e82ff03ae)) (q (w 0xb6c4398253004e 0x33c09d402786a2 0x11c3a3809b1186 0x3bc033837f1172) (w 0xd4447884db004e 0x11dc16d841b108a 0x9e788882d0076 0xfd40da80950085))) (q (q (w 0x9c41183930506 0x3c44046803f107e 0x20b40078009107a 0x29c00988051076) (w 0x31bc0be400980f6 0x9e1fc80d9091e 0x1d201dc1fb02ad 0x73c5ce838b0212)) (q (w 0xf6c106800b034a 0xdcc15c802107ae 0x862e580c11476 0x274486d820f0059) (w 0x142218ac2805b 0x10e258813c807f 0x156098806f02a9 0x152033c32106d9)))) (q (q (q (w 0xa4c05540559e1a 0x225417d406f9342 0x1dc58280ef0ebe 0x7243ca80a51236) (w 0xcc410b82f880eb 0x278c2168605051a 0x246c03b816101de 0x140e4897f014a)) (q (w 0x464233833880f7 0x2f4268828d0c36 0xe9a046c005027e 0x1405b80d903f6) (w 0x42c1c681ee812b 0xf1c07781070842 0x2dc26b82a713da 0x7ec14c40a7800a))) (q (q (w 0x2a600280b701b2 0x49409080f31339 0x290c1868311069a 0x76c0fc8235222e) (w 0x27c1288045107a 0x1441f8d950fce 0x3aa022c031100a 0xb4040883d12c2)) (q (w 0x5cc4028d030fce 0x2ae00281c912fe 0x174c402821d010d 0x27c0378fcc810f) (w 0x13406280870fce 0xe2c5c3883d12c2 0x2d44343803f036e 0x2ac422804306a2)))))) (q (q (q (q (q (w 0x20140dc871102e6 0x1a9c48780a51236 0x15201fc83b006e 0x2e6c4f18901002a) (w 0x70c03880ef069e 0x3ac0be8f4b03d6 0x19c0e4897f08e6 0x23c3df8085107a)) (q (w 0x3e4593896100f6 0x17c3f3822102e6 0x8dc4e7803f107e 0x4c02288050012) (w 0x186c57e4015800a 0x52c12282ff03a2 0xd445a886871faa 0x21400a88451646))) (q (q (w 0x2c9c41e896100f6 0x17c3f380f90442 0x5cc004803f107e 0x20140dc879d0e22) (w 0x11441d8237139e 0x88c03a40158026 0x20f44b08125047e 0x19242e48a950386)) (q (w 0xfe00285d31076 0x30c02982931f99 0x27c04e80810202 0xbfc0db803f0fce) (w 0x21141a88b510d0e 0x6e438884b70156 0x243c397891b100a 0x1cf45e880370d4e)))) (q (q (q (w 0x20ec4118393014a 0x14642a2804e807f 0x45441e89610386 0x1e543248663006a) (w 0x17c3f383930392 0x150c27140439076 0x277c28c83cb025a 0xd441e89610466)) (q (w 0x21141a881c30236 0x20fc02f87e70086 0x544118393007e 0x72411b8795139e) (w 0x11441d81b90f3a 0x20140098009096e 0x37fc27583b0802b 0x9143df82c516c2))) (q (q (w 0x27c0ed8235064a 0x21143f3835100e6 0x8441e80270072 0x8c4224027800a) (w 0x20f440286490076 0x155c7d940238042 0x27c12880330502 0xce06c80630fce)) (q (w 0x314427182c31151 0xee2318417082a 0x6844e98e330015 0x4343f3403f8b9e) (w 0xec4f38245007e 0x186c3df8211025e 0x277c0a5811709b2 0x1c5c381891912e6))))) (q (q (q (q (w 0xd4434687110e26 0x208c01988451646 0x20f4013883f0046 0x201425b86490042) (w 0x4540404021800a 0x8e40280951046 0x76c122806d1079 0x23ac388833b17c6)) (q (w 0x9ac35e88651bfe 0xa2c053811902c2 0x21141a8809f00d6 0x20ec01c87e70046) (w 0x4c00480150042 0x2d40294027900a 0x1cbc07e8101048e 0xdc0088b510102))) (q (q (w 0x9c4118393014a 0x27c011884506a2 0xb6c25b80390fce 0x54010883b100a) (w 0x344a011c0130012 0x7dc09c84fb00d2 0x1734005802f073e 0x9e00280b700ca)) (q (w 0x33e417980a105ed 0x437c3df8215020e 0xbfc122825d04ae 0x52c074801f0f46) (w 0xa54046861b09b2 0x9c2868b2304ea 0x1ac05b883f05b6 0x2a442283510516)))) (q (q (q (w 0x26da00fc005100a 0x1f9c04f80a7045e 0x2a44228351003e 0x20fc010880500d6) (w 0x208c07b8010803f 0x8441d8023003e 0x2425b8013002a 0x246c7a3915e8013)) (q (w 0x343f34013814a 0x1407a8012802b 0x1ff2009c0010fe6 0x1fdc3fc82011ece) (w 0xdc4426401f833a 0xa5c23d8fa90312 0x72435081db003e 0x19e200fc037121e))) (q (q (w 0x165c3e6802189da 0x1fd404f84612156 0x3ea2011c1db0002 0x8c14b847b1a72) (w 0x1a84052891b03b6 0x7c01b890f0392 0x7e0008013107a 0x11ec55a898d1f51)) (q (w 0x1a9c00f8387052e 0x72401b86a1121e 0x20f40ed80130002 0x8e003884c803f) (w 0x9341248a0905d5 0x49401181bd0312 0x724350883d107e 0x2a5c0818037121e)))))))) (q (q (q (q (q (q (q (w 0x29448d8c470132 0x3c7426940238fce 0x8600284ed0042 0x9e12682491411) (w 0x6f40c482eb1776 0x26401180210fb2 0x311c52e8119024a 0x76c1c38103152e)) (q (w 0x7c06f8823107a 0x1a84052891b0fce 0x273c01b890f0392 0x4c000850d0396) (w 0x107c02d84368047 0x44c3f8811f0712 0x1f9c00f883d0002 0x1c872402f8046))) (q (q (w 0x9c16c4007872a 0xb84049883f03b6 0x7ac20f816101fe 0x1e052891b000e) (w 0xe947d48099004d 0x4941ca81bd0312 0x72435081db1106 0x2822019c037121e)) (q (w 0x82c42182bb0376 0x1d3413082d90f16 0xa3c17082df0126 0x58407d80ff051a) (w 0xcc0f5841f086e 0x1e4448d80070cc6 0x143401781b9014a 0x7c41e81db0026)))) (q (q (q (w 0xd400680230fce 0x1dc00b895e800f 0x7243ca80ff031a 0xcd401388a4802f) (w 0x464059809c803f 0x4a4000831e8047 0xbac04c801e804f 0xe544c6802700ee)) (q (w 0x409481251106 0xdc48781c90d42 0x3d401e401f8026 0x4c00087e7052e) (w 0x8c00f4027800e 0x1f9c0008027023a 0x1e00087f3000e 0x259c1b880211099))) (q (q (w 0x4a47d4898d0312 0x423d82970232 0x243c0e486a103b6 0x4c0e589cf006e) (w 0x1dc72d82ea803f 0x1f9a010c1c90d42 0x1fcc41e800d003e 0x3d4010401f8002)) (q (w 0x171400087f304e2 0x1a5c2cb80288043 0x74c69181b70b1e 0x1a8417781d10666) (w 0x27c1ab82d30f3a 0x34e442281b90392 0x843f3802d007a 0x4c0b9883b024a))))) (q (q (q (q (w 0x171400087f3052e 0x1fcc02c8007003e 0x3405140138002 0x464009800f0166) (w 0x1c02580010fe6 0x1c000811c800f 0x1424d4007900a 0x3e002886e801b)) (q (w 0xafa009c0051725 0x7d43f34005800a 0x860cf87e6803f 0x1f9a011c1f30fcd) (w 0x2bcc3f340279b4a 0xb607087e68053 0x1f9a017ca8b0fcd 0x1c40a40338116))) (q (q (w 0x460818010806b 0x1c4418282d50511 0xd7410340398372 0x201401c80348077) (w 0xee41ae815a8073 0x1e540dc871102a6 0xe43f9403d8392 0x1c00480348073)) (q (w 0x2619680078072 0x6e43c891230091 0x4c2c28c3e806b 0x4cc0028ba109da) (w 0x5401a4005800e 0x4e00381a300ba 0x4c003840d0069 0x114a009c05d002a)))) (q (q (q (w 0x214c42a80ad1346 0xd60dc87910fee 0xe641d8b2308c1 0xfe0e88015006a) (w 0x1ff2021c05d0029 0x116193807f0332 0x1f5c40a83611089 0x1c4402283470266)) (q (w 0x1c01a803f0372 0x4c021883f1086 0xd1c003401380ba 0xe601c883c806b) (w 0x1a00fc01f000d 0x4d4003403f826e 0x1161a280068087 0x792026c349000d))) (q (q (w 0x2414e404f8012 0x1560a8800680a7 0x1a02cc1a3000d 0x60400340238046) (w 0x17e112800680b7 0x1a031c0091705 0x3a740034065997a 0xa6014800680cf)) (q (w 0x1a034c3b3000d 0xbc003402d805a 0x1b63d68006805f 0x3192037c401000d) (w 0x39400340718012 0x1d6499800680e7 0x1a03dd14b000d 0x98c003402b8056)))))) (q (q (q (q (q (w 0x1fe00481e0800f 0xea042c00903d9 0x17441e40098012 0x19e4077840a8077) (w 0x35c022811903d6 0x3a003cded000e 0xe4c08c8483085a 0x1c4118a970206)) (q (w 0x11841f58597078e 0x1b143f9883b12c2 0x174052873d006e 0xec01181d10026) (w 0x1e0e8805d0072 0xd4007c1190239 0x30d41534007800e 0x1fcc0e6821304ce))) (q (q (w 0x4e003805d0a1a 0x12dc3f980111075 0x1e00380131046 0x3bc006831501e1) (w 0x208c1c6809700ee 0x11bc03e8a9b02fe 0x20f4436881512c2 0x1d644e388431076)) (q (w 0x36016800103b2 0x20ec4118e19176d 0xa5421680a50e7a 0x1434006805500b6) (w 0x1b2006c05d000e 0xa2008c3210706 0x16401580750086 0xca009c007001a)))) (q (q (q (w 0x1efc01580218042 0x46402180610016 0x1efa011c04d005e 0xfc030807b0042) (w 0x8c03380350232 0x1c00680130022 0x107440a40078082 0x212a006c015123e)) (q (w 0xb344ce40118e6a 0x5c02382cb003a 0x20ec42187f3001a 0x1b1438d8015102a) (w 0x16743c88049006e 0x20b478883ef0372 0x7c00a883f107a 0x3c01a800703a2))) (q (q (w 0x46426c805e801b 0xef421684bf03ba 0x24012400f905a 0x2584007884500f2) (w 0x11c02b82cb00fe 0x1d1c4e3801d1e22 0x76440a871b0d8a 0x20f400a8037014a)) (q (w 0x34324805d0a1a 0x1c416883f0fe6 0xe5c15540098082 0xb2c023807f0136) (w 0x20b441e89611e22 0x76436289c71076 0x36003805d006e 0x9c03580690015))))) (q (q (q (q (w 0x1434006805500e6 0x1e004800700ba 0x1a004c1d10069 0x2ec3f940078106) (w 0x214300400b800e 0x75400186210de6 0x62c1f485a88007 0x23dc115846107d6)) (q (w 0xfc452b400d83b2 0x1c4160870b0296 0x6c11f400f81aa 0x5840bb800f0316) (w 0x1e74052891b00ee 0x5ac0e4897f0c02 0x6e43c881d90eb2 0x6ec34e81c0801f))) (q (q (w 0x244114801b075a 0x7541154013847e 0x160028064802b 0x27c01b818f0139) (w 0x440a8251002f 0x7641f800b000e 0x7e187835b02a5 0x72007c00f04a9)) (q (w 0x87c00940218062 0x32c2818177001a 0x3452011c037121e 0x140c1ae803d02ee) (w 0x91c065883d0046 0x5fc0094025883a 0x140c17f817700da 0x32c324883d004a)))) (q (q (q (w 0x243c00b8081013a 0x174c41d809f006e 0x64400a40178096 0x561258cb50d9e) (w 0x1c01080170631 0x180200bc01d0016 0x14c797822b0ae2 0x54378801b0032)) (q (w 0x13c1154015996a 0x29439780148033 0xdc48781c912fe 0x3443484015813e) (w 0x1dc04c808901a6 0x6e0e4897f03d6 0x9606680cf0805 0x72013c3190015))) (q (q (w 0x91c01140298096 0x274429884b0366 0x8e01b809f0102 0x34540ea8397047d) (w 0x7c123824b001a 0x25843eb81b302ee 0x1c6c002883d1076 0x2040658037013e)) (q (w 0x3502002c023013a 0x20f441d882d0012 0x4640e589cf000a 0x1600385d30102) (w 0x87c11f83970005 0x91c1258177001a 0x213442a81b30a06 0x2040658023000a))))))) (q (q (q (q (w 0x174c16d809f013a 0x7244bf80370e36 0x740058029000e 0xe01380170042) (w 0xe0422d876f0191 0x1bc40298691087a 0x92c65d8cb50db6 0x1c6c65881b3048e)) (q (w 0x34543698018800b 0x243c0d98247196a 0x11e428a80e68013 0x8ac02986910c02) (w 0x49c02886f1000a 0x5840d98009196a 0x1e4448780a51236 0x32c40e4897f0372))) (q (q (w 0x6c01280370e36 0x1804031841c800b 0x1a6c311835d0dea 0x91c009818b1a2a) (w 0x212c00881b302ee 0x27c0e4897f10a6 0x2040658037121e 0x540d94009813a)) (q (w 0x32c01b809f108e 0x3a006c09d0102 0x3430e80050a06 0x27c004861d1962) (w 0xc02580370e36 0x1c00b8021004e 0x742e9800b05b6 0x58408c806e8007)))) (q (w 0x444003809f0006 0x400540038016 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h48 h55 h59 h61 h76 h79 h94 h95 h97 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2539380 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1075 u81 81),(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61)⟩,⟨(R Z296 u66 66),Z1228,(R (R Z2195 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u15 Z530 15),Z1395,Z2488,Z3579⟩,⟨Z922,(R u34 Z1723 34),Z2732,Z3837⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4078,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1132,Z2053,Z2969⟩,⟨Z329,(R Z1260 u17 17),Z2226,Z3333⟩,⟨(R u15 Z630 15),Z1429,Z2621,Z3635⟩,⟨Z961,(R (R Z1793 u97 97) u103 103),Z2767,Z3875⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z4138 u48 48) u112 112),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R Z1180 u95 95),(R Z2089 u33 33),(R Z3013 u114 114)⟩,⟨Z402,(R u18 Z1293 18),Z2303,Z3464⟩,⟨(R Z670 u79 79),(R (R Z1494 u94 94) u95 95),Z2652,Z3733⟩,⟨(R u82 Z1000 82),(R u98 Z1840 98),(R Z2804 u114 114),Z3912⟩⟩,⟨⟨(R u65 Z233 65),Z1208,(R u34 Z2131 34),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z447 65),Z1355,Z2349,Z3536⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1516,Z2692,Z3801⟩,⟨(R Z1044 u17 17),(R (R Z1904 u97 97) u103 103),Z2888,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),(R u39 Z1971 39),Z2947⟩,⟨(R u15 Z305 15),Z1232,Z2201,(R u63 Z3269 63)⟩,⟨(R (R Z559 u76 76) u79 79),Z1403,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3595⟩,⟨Z935,(R u98 Z1739 98),Z2739,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2061 u103 103) u112 112),(R Z2989 u50 50)⟩,⟨(R (R Z350 u79 79) u103 103),Z1267,(R u12 Z2233 12),Z3341⟩,⟨(R u15 Z634 15),(R Z1444 u76 76),Z2630,Z3682⟩,⟨(R Z965 u81 81),(R u34 Z1800 34),(R Z2779 u50 50),Z3882⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4154,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1186,Z2102,Z3071⟩,⟨(R u1 Z411 1),(R u18 Z1303 18),Z2311,Z3489⟩,⟨Z706,(R (R Z1499 u95 95) u125 125),Z2664,Z3741⟩,⟨(R u82 Z1010 82),(R u39 Z1854 39),(R u127 Z2841 127),Z3916⟩⟩,⟨⟨Z249,Z1213,(R u98 Z2151 98),(R Z3198 u61 61)⟩,⟨(R Z484 u2 2),(R (R Z1366 u31 31) u59 59),Z2363,Z3542⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1606,(R Z2696 u114 114),Z3808⟩,⟨Z1052,(R u34 Z1911 34),Z2897,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4064,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1108 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u39 Z310 39),Z1239,Z2209,Z3318⟩,⟨(R u12 Z575 12),(R u12 Z1411 12),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3614⟩,⟨(R Z941 u17 17),(R u39 Z1752 39),(R Z2750 u125 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1159,Z2067,Z2994⟩,⟨Z363,Z1277,Z2257,Z3397⟩,⟨Z653,Z1453,Z2639,Z3688⟩,⟨(R u18 Z971 18),(R u98 Z1826 98),Z2787,Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4159,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1191,(R Z2111 u97 97),(R Z3096 u59 59)⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R Z2325 u125 125),Z3496⟩,⟨(R Z720 u94 94),Z1504,Z2678,Z3765⟩,⟨Z1023,(R u39 Z1868 39),(R Z2855 u103 103),Z3946⟩⟩,⟨⟨Z276,Z1217,(R u98 Z2160 98),Z3220⟩,⟨(R u15 (R u12 Z513 12) 15),Z1375,Z2375,Z3553⟩,⟨(R u18 Z890 18),(R (R Z1630 u16 16) u31 31),Z2719,Z3817⟩,⟨Z1059,(R u34 Z1922 34),(R Z2907 u128 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),(R u39 Z2018 39),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u15 Z317 15),Z1251,(R Z2220 u123 123),Z3324⟩,⟨Z618,Z1421,(R (R Z2615 u55 55) u59 59),Z3618⟩,⟨Z951,Z1780,Z2755,Z3866⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4132,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1171,Z2080,Z3003⟩,⟨Z388,(R Z1285 u81 81),(R (R Z2297 u47 47) u61 61),Z3452⟩,⟨(R Z665 u79 79),(R (R Z1470 u31 31) u61 61),(R Z2644 u123 123),Z3719⟩,⟨(R u18 Z982 18),(R u98 Z1836 98),Z2794,Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1199,(R u34 Z2119 34),Z3117⟩,⟨(R u65 Z440 65),(R Z1337 u94 94),Z2329,Z3506⟩,⟨(R u15 Z735 15),Z1510,Z2682,Z3789⟩,⟨Z1037,Z1888,(R Z2881 u55 55),Z3955⟩⟩,⟨⟨Z288,Z1224,Z2174,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u12 Z522 12),(R (R Z1390 u95 95) u123 123),(R Z2379 u112 112),Z3574⟩,⟨(R u82 Z907 82),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨Z1069,(R u98 Z1938 98),Z2912,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4055,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1076,(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61)⟩,⟨(R Z298 u66 66),Z1229,(R (R Z2196 u47 47) u59 59),(R u63 Z3265 63)⟩,⟨(R u15 Z531 15),Z1399,Z2499,Z3589⟩,⟨Z924,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2733,Z3839⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4115 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1135,Z2056,Z2972⟩,⟨Z332,Z1262,(R u12 Z2227 12),Z3335⟩,⟨(R u15 Z631 15),Z1433,Z2623,Z3639⟩,⟨Z962,(R (R Z1794 u97 97) u103 103),Z2768,Z3879⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z4139 u48 48) u112 112),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1181 u95 95),Z2091,(R Z3015 u114 114)⟩,⟨Z403,(R u18 Z1297 18),Z2304,Z3465⟩,⟨Z671,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2653,Z3735⟩,⟨(R u82 Z1007 82),(R u98 Z1841 98),(R Z2805 u114 114),Z3913⟩⟩,⟨⟨(R u65 Z237 65),Z1210,(R u34 Z2134 34),Z3177⟩,⟨(R u65 Z449 65),(R Z1362 u31 31),(R Z2351 u48 48),Z3538⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1519,Z2693,Z3803⟩,⟨(R Z1046 u17 17),Z1905,Z2889,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4061,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1087 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2948⟩,⟨(R u39 Z307 39),Z1233,Z2203,(R u63 Z3271 63)⟩,⟨(R (R Z560 u76 76) u79 79),(R u12 Z1404 12),Z2525,Z3596⟩,⟨Z936,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2742,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4123,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2062 u103 103) u112 112),(R Z2990 u50 50)⟩,⟨(R (R Z351 u79 79) u103 103),Z1268,(R u12 Z2239 12),Z3352⟩,⟨Z643,(R Z1446 u76 76),Z2632,Z3683⟩,⟨(R Z966 u81 81),(R u34 Z1801 34),Z2781,Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1187,Z2103,(R Z3092 u59 59)⟩,⟨(R u1 Z417 1),(R u18 Z1305 18),Z2313,Z3491⟩,⟨Z712,Z1501,Z2665,Z3745⟩,⟨(R u82 Z1011 82),(R u39 Z1855 39),(R u127 Z2843 127),Z3917⟩⟩,⟨⟨Z261,Z1214,(R u98 Z2154 98),(R Z3199 u61 61)⟩,⟨(R (R Z507 u66 66) u76 76),(R (R Z1367 u31 31) u59 59),Z2364,Z3543⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1617,(R Z2697 u114 114),Z3809⟩,⟨Z1053,(R u34 Z1912 34),Z2898,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z2011,(R (R Z2961 u123 123) u125 125)⟩,⟨(R u15 Z314 15),Z1242,Z2214,Z3319⟩,⟨(R (R u12 Z587 12) u16 16),Z1412,Z2594,Z3615⟩,⟨Z948,(R u39 Z1763 39),(R Z2751 u125 125),Z3860⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,Z1162,Z2070,Z2995⟩,⟨(R Z377 u16 16),Z1280,(R (R Z2271 u76 76) u112 112),Z3417⟩,⟨Z654,Z1455,(R Z2641 u123 123),Z3703⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),Z2788,Z3896⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4160,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1192,(R Z2112 u97 97),Z3111⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R Z2326 u125 125),Z3498⟩,⟨(R Z721 u94 94),Z1506,Z2679,Z3773⟩,⟨Z1025,Z1872,Z2859,Z3950⟩⟩,⟨⟨Z281,Z1218,(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1381,(R Z2376 u112 112),Z3559⟩,⟨(R u18 Z894 18),(R (R Z1631 u16 16) u31 31),(R (R Z2721 u55 55) u61 61),Z3823⟩,⟨Z1063,(R u98 Z1932 98),(R Z2909 u128 128),(R (R Z4041 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4075,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1126 u94 94),(R u39 Z2021 39),Z2965⟩,⟨(R u39 (R u15 Z318 15) 39),Z1254,(R Z2221 u123 123),Z3325⟩,⟨(R u15 Z621 15),Z1424,(R (R Z2616 u55 55) u59 59),Z3619⟩,⟨Z952,Z1781,Z2756,Z3868⟩⟩,⟨⟨⟨Z177,(R (R Z4135 u48 48) u112 112),Z177,Z177⟩,(R Z1176 u95 95),Z2083,Z3004⟩,⟨Z393,(R Z1286 u81 81),(R (R Z2299 u47 47) u61 61),Z3460⟩,⟨(R Z666 u79 79),(R (R Z1471 u31 31) u61 61),(R Z2645 u123 123),Z3721⟩,⟨(R u18 Z983 18),(R u98 Z1837 98),Z2795,Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4164,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1200,(R u34 Z2122 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z441 65),Z1341,Z2335,Z3517⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1512,Z2683,Z3792⟩,⟨Z1038,Z1898,(R Z2882 u55 55),Z3956⟩⟩,⟨⟨Z289,Z1225,Z2185,(R (R Z3228 u94 94) u125 125)⟩,⟨(R u15 Z524 15),(R (R Z1392 u95 95) u123 123),(R Z2381 u112 112),Z3575⟩,⟨(R u82 Z910 82),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2727,Z3830⟩,⟨(R Z1070 u81 81),(R u98 Z1942 98),Z2922,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4056 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),Z1955,(R (R Z2938 u59 59) u61 61)⟩,⟨Z300,Z1230,Z2197,(R u63 Z3266 63)⟩,⟨Z554,(R u12 Z1400 12),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3591⟩,⟨Z926,(R u98 Z1735 98),Z2736,Z3840⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2058 u103 103) u112 112),Z2977⟩,⟨(R Z347 u79 79),Z1264,Z2231,Z3337⟩,⟨(R u15 Z632 15),Z1438,Z2624,Z3641⟩,⟨Z963,(R (R Z1795 u97 97) u103 103),(R Z2776 u50 50),Z3880⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R (R Z4140 u48 48) u112 112),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1182,Z2093,(R Z3016 u114 114)⟩,⟨Z404,(R u18 Z1299 18),Z2306,Z3467⟩,⟨(R Z694 u16 16),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2654,Z3738⟩,⟨(R u82 Z1008 82),Z1850,(R u127 Z2834 127),Z3914⟩⟩,⟨⟨(R u65 Z238 65),Z1211,(R u98 Z2145 98),Z3192⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),Z2361,Z3539⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1520,(R Z2694 u114 114),Z3805⟩,⟨(R Z1048 u17 17),(R u34 Z1906 34),Z2892,Z4019⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,(R u18 Z1094 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2958⟩,⟨(R u15 Z308 15),Z1235,Z2205,(R u63 Z3273 63)⟩,⟨(R (R Z561 u76 76) u79 79),(R u12 Z1406 12),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3602⟩,⟨Z937,Z1746,(R Z2747 u125 125),Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4124 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1156,Z2064,(R Z2991 u50 50)⟩,⟨(R (R Z352 u79 79) u103 103),Z1273,(R u12 Z2243 12),Z3375⟩,⟨Z650,Z1447,Z2633,Z3684⟩,⟨(R Z967 u81 81),(R u34 Z1802 34),Z2782,Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4157,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1189,Z2106,(R Z3093 u59 59)⟩,⟨(R u1 Z420 1),(R u18 Z1306 18),Z2315,Z3493⟩,⟨(R Z718 u94 94),Z1502,(R Z2670 u50 50),Z3756⟩,⟨(R u82 Z1012 82),(R u39 Z1866 39),(R u127 Z2847 127),Z3944⟩⟩,⟨⟨(R Z272 u2 2),Z1215,(R u98 Z2157 98),(R Z3200 u61 61)⟩,⟨(R (R Z509 u66 66) u76 76),Z1369,Z2365,Z3546⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R Z1628 u31 31),(R Z2699 u114 114),Z3810⟩,⟨Z1057,(R u34 Z1916 34),Z2901,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4070 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),(R u39 Z2014 39),(R Z2962 u123 123)⟩,⟨(R u39 (R u15 Z315 15) 39),Z1247,(R Z2217 u123 123),Z3321⟩,⟨(R (R u12 Z588 12) u16 16),(R u12 Z1413 12),Z2598,Z3616⟩,⟨Z949,(R u39 Z1764 39),(R Z2752 u125 125),Z3861⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4130,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1167,Z2076,Z2997⟩,⟨(R Z378 u16 16),(R Z1282 u81 81),(R (R Z2275 u76 76) u112 112),Z3437⟩,⟨Z663,Z1464,(R Z2642 u123 123),Z3704⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),Z2789,Z3900⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4161,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1196,(R Z2114 u97 97),Z3112⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),(R Z2327 u125 125),Z3500⟩,⟨(R Z722 u94 94),Z1507,Z2680,Z3774⟩,⟨Z1027,(R Z1877 u33 33),Z2874,Z3951⟩⟩,⟨⟨Z283,Z1222,(R u98 Z2163 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u15 (R u12 Z518 12) 15),(R Z1388 u95 95),(R Z2377 u112 112),Z3560⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1649,(R (R Z2722 u55 55) u61 61),Z3826⟩,⟨Z1064,(R u98 Z1936 98),(R Z2910 u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2027,Z2966⟩,⟨(R u39 Z319 39),(R Z1256 u17 17),(R Z2222 u123 123),Z3327⟩,⟨(R u15 Z622 15),Z1425,(R (R Z2619 u55 55) u59 59),Z3620⟩,⟨Z953,Z1782,Z2757,Z3873⟩⟩,⟨⟨⟨Z186,(R (R Z4136 u48 48) u112 112),Z186,Z186⟩,(R Z1177 u95 95),(R Z2086 u33 33),Z3007⟩,⟨Z400,Z1288,(R (R Z2300 u47 47) u61 61),Z3462⟩,⟨(R Z667 u79 79),(R (R Z1473 u31 31) u61 61),(R Z2646 u123 123),Z3722⟩,⟨(R u82 Z997 82),(R u98 Z1838 98),Z2799,Z3908⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4167,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1202,(R u34 Z2125 34),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1343,Z2337,Z3521⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1513,Z2690,Z3799⟩,⟨Z1039,(R (R Z1900 u97 97) u103 103),(R Z2883 u55 55),Z3957⟩⟩,⟨⟨Z293,Z1226,(R (R Z2191 u47 47) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z525 15),(R (R Z1393 u95 95) u123 123),(R u127 Z2420 127),Z3577⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2729,Z3832⟩,⟨(R Z1072 u81 81),(R u98 Z1943 98),Z2932,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),(R u39 Z1965 39),Z2946⟩,⟨(R u15 Z302 15),Z1231,Z2200,(R u63 Z3268 63)⟩,⟨Z558,Z1401,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3594⟩,⟨Z934,(R u98 Z1736 98),Z2738,Z3841⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2059 u103 103) u112 112),Z2978⟩,⟨(R (R Z348 u79 79) u103 103),Z1265,(R u12 Z2232 12),Z3339⟩,⟨(R u15 Z633 15),(R Z1441 u76 76),Z2627,Z3665⟩,⟨(R Z964 u81 81),Z1799,(R Z2778 u50 50),Z3881⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,Z1184,Z2096,(R Z3017 u114 114)⟩,⟨Z405,(R u18 Z1302 18),Z2309,Z3488⟩,⟨Z701,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2655,Z3739⟩,⟨(R u82 Z1009 82),Z1852,(R u127 Z2837 127),Z3915⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R u98 Z2148 98),Z3197⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),Z2362,Z3540⟩,⟨Z817,Z1525,(R Z2695 u114 114),Z3806⟩,⟨Z1051,(R u34 Z1910 34),Z2895,(R (R Z4025 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4063,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1103 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u39 (R u15 Z309 15) 39),Z1236,Z2207,Z3317⟩,⟨(R (R Z563 u76 76) u79 79),Z1407,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3613⟩,⟨(R Z940 u17 17),(R u39 Z1751 39),(R Z2748 u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1158,Z2065,Z2992⟩,⟨Z353,Z1274,Z2252,Z3395⟩,⟨Z652,Z1452,Z2636,Z3686⟩,⟨Z970,(R u34 Z1813 34),Z2783,Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4158,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1190,Z2109,(R Z3094 u59 59)⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),(R Z2323 u125 125),Z3495⟩,⟨Z719,Z1503,(R Z2673 u50 50),Z3763⟩,⟨Z1021,(R u39 Z1867 39),(R u127 Z2850 127),Z3945⟩⟩,⟨⟨Z275,Z1216,(R u98 Z2158 98),(R Z3201 u61 61)⟩,⟨Z512,Z1370,Z2374,Z3547⟩,⟨(R (R Z829 u76 76) u112 112),(R (R Z1629 u16 16) u31 31),Z2700,Z3813⟩,⟨Z1058,(R u34 Z1917 34),(R Z2906 u128 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4073,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),(R u39 Z2017 39),(R Z2963 u125 125)⟩,⟨(R u39 Z316 39),Z1248,(R Z2219 u123 123),Z3323⟩,⟨(R (R u12 Z590 12) u16 16),(R u12 Z1414 12),Z2610,Z3617⟩,⟨Z950,(R u39 Z1765 39),Z2753,Z3864⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4131,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1168,Z2077,Z2998⟩,⟨Z381,(R Z1283 u81 81),Z2276,Z3445⟩,⟨Z664,(R (R Z1469 u31 31) u61 61),Z2643,Z3706⟩,⟨(R u18 Z981 18),(R u98 Z1829 98),Z2793,Z3901⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4162,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1197,(R Z2115 u97 97),Z3113⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),(R Z2328 u125 125),Z3505⟩,⟨(R Z723 u94 94),Z1509,Z2681,Z3787⟩,⟨Z1032,Z1886,(R Z2880 u55 55),(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨Z287,Z1223,Z2170,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R Z1389 u95 95) u123 123),(R Z2378 u112 112),Z3572⟩,⟨(R u82 Z906 82),(R (R Z1653 u94 94) u95 95),(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨Z1065,(R u98 Z1937 98),(R Z2911 u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1130,Z2030,Z2968⟩,⟨(R u39 (R u15 Z320 15) 39),(R Z1259 u17 17),Z2223,Z3328⟩,⟨Z628,Z1427,(R (R Z2620 u55 55) u59 59),Z3632⟩,⟨Z960,Z1792,Z2762,Z3874⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z4137 u48 48) u112 112),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R Z1179 u95 95),(R Z2088 u33 33),Z3010⟩,⟨Z401,(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3463⟩,⟨(R Z668 u79 79),Z1490,Z2647,Z3724⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),(R Z2802 u114 114),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1205,(R u34 Z2128 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z446 65),Z1344,Z2339,Z3524⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1515,Z2691,Z3800⟩,⟨Z1043,(R (R Z1901 u97 97) u103 103),(R Z2884 u55 55),Z3958⟩⟩,⟨⟨(R Z295 u66 66),Z1227,(R (R Z2193 u47 47) u59 59),(R u127 Z3260 127)⟩,⟨(R u15 Z529 15),Z1394,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3578⟩,⟨Z917,(R (R Z1657 u95 95) u128 128),Z2730,Z3835⟩,⟨(R Z1074 u81 81),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
