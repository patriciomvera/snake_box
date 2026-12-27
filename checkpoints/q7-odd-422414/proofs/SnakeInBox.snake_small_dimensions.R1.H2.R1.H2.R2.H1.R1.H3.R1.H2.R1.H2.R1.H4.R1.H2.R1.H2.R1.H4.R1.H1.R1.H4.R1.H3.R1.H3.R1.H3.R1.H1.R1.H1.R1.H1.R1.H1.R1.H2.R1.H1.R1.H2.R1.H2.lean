import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131955220676686) (lf 90119) (lf 90119)) (lf 10994736874783114616842) (lf 114912858300615) (lf 13872528070710125199416)) (node (lf 43433863553039) (lf 132503030849709) (lf 122610110882003) (lf 3195173)) (node (lf 1677910023) (lf 35737953558569) (lf 122060556402896) (lf 3359079)) (node (lf 35736342732825) (lf 1630279) (lf 1126029664987136170) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 132505178595533) (lf 1711438235534524524)) (node (lf 927837190414786694) (lf 8855234388183685070992) (lf 48934106505241) (lf 3506479)) (node (lf 118209782161559) (lf 32439015923739) (lf 128108608643239) (lf 3375473)) (node (lf 1482925) (lf 5436416071) (lf 132507057873069) (lf 105563585773596))) (node (node (lf 1138699) (lf 1360113478899417126) (lf 1728595) (lf 8658067521)) (node (lf 7674638256168252850312) (lf 100617462112403) (lf 16711885001) (lf 3506491)) (node (lf 972865490711134344) (lf 12953542829) (lf 13282160193960348811304) (lf 3375481)) (node (lf 100616656707719) (lf 1663051) (lf 13577380161132188991536) (lf 138550143057966))) (node (node (lf 7453250302387237781643) (lf 62125695688749) (lf 14832804051) (lf 3383707)) (node (lf 14161207443) (lf 31339772796951) (lf 6376054863) (lf 3440975)) (node (lf 14832345237) (lf 1135012671294636188) (lf 1117020816129196200) (lf 3441023)) (node (lf 7046897705) (lf 14832738507) (lf 203417436438578) (lf 128655343566906)))) (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 999913480378728646) (lf 136905574121688)) (node (lf 5301723143) (lf 106114751783057) (lf 119311441649815) (lf 3326245)) (node (lf 3691175955) (lf 66524279136281) (lf 120960776274080) (lf 3506535)) (node (lf 10805813401) (lf 56630151012359) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 138554169589866) (lf 13356032135) (lf 13356032135)) (lf 1417387) (lf 114912858284177) (lf 139105067180253)) (node (lf 82209907429036952849072140) (lf 1466419) (lf 14564384981) (lf 3162419)) (node (lf 963853893275631750) (lf 172627285327898) (lf 127558852821158) (lf 3482023)) (node (lf 56628003282983) (lf 7047159881) (lf 139104396091597) (lf 126454307012636))) (node (node (lf 2885902347) (lf 97318524510375) (lf 1522263958689046546) (lf 3162371)) (node (lf 3422740499) (lf 1482805) (lf 9150562459341049888920) (lf 3440961)) (node (lf 1946378251) (lf 16980074677) (lf 132506789404873) (lf 3473785)) (node (lf 127005875364007) (lf 129206509478091) (lf 132507057856689) (lf 117659958689846))) (node (node (lf 86321394720907) (lf 62125695688721) (lf 16443449557) (lf 3522833)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 1827023) (lf 3162451)) (node (lf 1812127759) (lf 1441222253865271344) (lf 58830516477995) (lf 83572547584016)) (node (lf 11879653513) (lf 14027432077) (lf 8121131093) (lf 113262583201856)))) (node (node (node (node (lf 4764852231) (lf 138552827412566) (lf 4764852231) (lf 4764852231)) (lf 129205167055019) (lf 999912930287337614) (lf 16712007896)) (node (lf 96216999387271) (lf 132504104607917) (lf 999917878962176150) (lf 3162411)) (node (lf 5838659591) (lf 35737953443865) (lf 1884387) (lf 3342697)) (node (lf 106113677861009) (lf 127007486189767) (lf 68726792478765) (lf 1245208))) (node (node (lf 92919001325703) (lf 1417357) (lf 16174948557) (lf 16980484317)) (node (lf 114910844559503) (lf 3959857203) (lf 16711885015) (lf 3424567)) (node (lf 48929945346057) (lf 16845856947) (lf 1908841) (lf 3424627)) (node (lf 56628003266567) (lf 13490512009) (lf 1135037413930401964) (lf 138548935098396))) (node (node (lf 11476770955) (lf 792729753094504590) (lf 14228807826) (lf 3293443)) (node (lf 5570453523) (lf 1482931) (lf 1567303803253391388) (lf 3178821)) (node (lf 102814874558611) (lf 12953493661) (lf 128108608430249) (lf 3375485)) (node (lf 1035923583082487942) (lf 113263389532298) (lf 132506990739632) (lf 131953610063926))) (node (node (lf 774704907479523466) (lf 35737416572945) (lf 9003002018649834406036) (lf 3391773)) (node (lf 99516071190675) (lf 100617260679318) (lf 14967087265) (lf 3490135)) (node (lf 1288081172219478030) (lf 12953460897) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 1400875) (lf 8707854109071898132620) (lf 139104933028053) (lf 128655746220096)))) (node (node (node (node (lf 10134560903) (lf 2031736) (lf 10134560903) (lf 10134560903)) (lf 1053944579064430763) (lf 62127843434513) (lf 16846250171)) (node (lf 113811198697607) (lf 132503030800529) (lf 1777753) (lf 3359023)) (node (lf 100615582834835) (lf 94298575369917379513745432) (lf 1612345848116297798) (lf 3178861)) (node (lf 864779649611399312) (lf 127008023044231) (lf 13429734148749316948012) (lf 136349643374616))) (node (node (lf 110512261243017) (lf 26941189349415) (lf 14027399313) (lf 2056415)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 136903762043033) (lf 3211577)) (node (lf 720660063086346376) (lf 138001260109995) (lf 66527500755017) (lf 3277173)) (node (lf 10847144912192706764806) (lf 15638143177) (lf 70926084186161) (lf 126455514972206))) (node (node (lf 13624270987) (lf 96218677297294) (lf 6241820755) (lf 3449251)) (node (lf 12013707411) (lf 2007221) (lf 14832738461) (lf 3211591)) (node (lf 51129505521691) (lf 16980123805) (lf 136904835670185) (lf 3539325)) (node (lf 3825541159) (lf 7315497035) (lf 7852417075) (lf 113262180548666))) (node (node (lf 1140973575) (lf 91882494582086001678942224) (lf 47834326425623) (lf 3473695)) (node (lf 810733705035423890) (lf 100617260679318) (lf 14832836817) (lf 3514795)) (node (lf 4362346525) (lf 1679561) (lf 138004481728715) (lf 1179664)) (node (lf 32438747488267) (lf 12322848423588720623686) (lf 138554908508340) (lf 117661569302606))))) (node (node (node (node (node (lf 141838208024582) (lf 136353267253326) (lf 141838208024582) (lf 141838208024582)) (lf 10994736881380184383498) (lf 114912858300559) (lf 13872528070710125068344)) (node (lf 3154239499) (lf 106114751783081) (lf 119311441748167) (lf 3227941)) (node (lf 3691192343) (lf 35737953558553) (lf 122060556402848) (lf 3408231)) (node (lf 35736342732817) (lf 47834058006599) (lf 1062978719843958954) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 114912858316945) (lf 1711438235534524508)) (node (lf 927837190347636870) (lf 8855301943827497320592) (lf 66526426882073) (lf 3522863)) (node (lf 118209782145171) (lf 1414162721943142426) (lf 128108608413863) (lf 3408241)) (node (lf 12081004712) (lf 5973286983) (lf 139104127639757) (lf 113260167282716))) (node (node (lf 1812062219) (lf 1360113478899417102) (lf 5839167571) (lf 8658034801)) (node (lf 7674638256168252833928) (lf 102816619585683) (lf 14564270233) (lf 3522875)) (node (lf 972865490711117960) (lf 12953542813) (lf 13282196222757367775272) (lf 3408249)) (node (lf 127005875314855) (lf 58829174317131) (lf 13577380161132188794928) (lf 102266795671606))) (node (node (lf 15944059559947) (lf 35737416622121) (lf 16443416787) (lf 3375377)) (node (lf 12013756563) (lf 31339772698647) (lf 778327) (lf 3457359)) (node (lf 8117288054694580748428) (lf 1581121) (lf 1117024664621220008) (lf 3473791)) (node (lf 11879653543) (lf 15906480331) (lf 203416228479026) (lf 131953878499386)))) (node (node (node (node (lf 9799024774) (lf 128657222615126) (lf 9799024774) (lf 9799024774)) (lf 102815948431499) (lf 936862535504150670) (lf 16712106216)) (node (lf 5301985295) (lf 132504104607919) (lf 118211661586583) (lf 3162407)) (node (lf 5838659603) (lf 35737953542169) (lf 1859683) (lf 3539303)) (node (lf 106113677893777) (lf 56630687883271) (lf 68727060930667) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 136355548954736) (lf 22541666230281) (lf 22541666230281)) (lf 15906218155) (lf 16174948559) (lf 16980599021)) (node (lf 82209907429036952849072136) (lf 32439284441139) (lf 136903762043093) (lf 3277107)) (node (lf 963870385950048390) (lf 1414162721943142426) (lf 1044962122311188646) (lf 3539313)) (node (lf 56628540153895) (lf 14027399367) (lf 139104396091565) (lf 128653330300956))) (node (node (lf 5033385995) (lf 97318524510351) (lf 118211795902611) (lf 3187075)) (node (lf 5570224147) (lf 3825639475) (lf 1810525) (lf 3473729)) (node (lf 3959660571) (lf 12550774941) (lf 132506789404841) (lf 3539321)) (node (lf 127005338427527) (lf 113813212455051) (lf 132507057660081) (lf 1490998))) (node (node (lf 112709673787531) (lf 35737416605713) (lf 16443482325) (lf 3424531)) (node (lf 15944596496403) (lf 1396146674501730326) (lf 14967038159) (lf 3293523)) (node (lf 1288081172622163990) (lf 1441222253865271328) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 15637815465) (lf 15906611405) (lf 8121131061) (lf 117660629778496)))) (node (node (node (node (lf 2617434119) (lf 1884262) (lf 2617434119) (lf 2617434119)) (lf 129204361715851) (lf 1712209) (lf 136905574121688)) (node (lf 113809185431687) (lf 132503030833297) (lf 972895731106496662) (lf 3244331)) (node (lf 5838921751) (lf 66524816023593) (lf 1917155) (lf 3359083)) (node (lf 10805780625) (lf 127008023060679) (lf 68727060930637) (lf 126454038577176))) (node (node (lf 92919001391241) (lf 1941677) (lf 14027432081) (lf 1139548161054703836)) (node (lf 114908697043081) (lf 3557187603) (lf 14564384921) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 12550758555) (lf 66528037642343) (lf 3473779)) (node (lf 56628540137479) (lf 14564335817) (lf 1135039063399170220) (lf 100067235512366))) (node (node (lf 13624254603) (lf 96768768688294) (lf 14363025554) (lf 3326211)) (node (lf 82814444134824463330082835) (lf 12148170901) (lf 16980353237) (lf 3227973)) (node (lf 102814874558603) (lf 16980123829) (lf 136905372803273) (lf 3391869)) (node (lf 1035927981128999046) (lf 128656552321162) (lf 132506990543024) (lf 136351656640566))) (node (node (lf 918828892453707914) (lf 62126769446953) (lf 1761367) (lf 3359007)) (node (lf 99516339658901) (lf 12282380454) (lf 14967054545) (lf 3539287)) (node (lf 1318945) (lf 12953452704) (lf 138004616011979) (lf 105562780467216)) (node (lf 32438747504683) (lf 1695823) (lf 139104933028021) (lf 131954281152576)))) (node (node (node (node (lf 11208302727) (lf 2064508) (lf 11208302727) (lf 11208302727)) (lf 1053937981860438154) (lf 62127843418129) (lf 138555311341754)) (node (lf 783705509597364358) (lf 132504104607889) (lf 66526426882133) (lf 3408175)) (node (lf 118207768879251) (lf 94300641436780481776877608) (lf 1612345848116297766) (lf 3244397)) (node (lf 160532187676712) (lf 963883583378350214) (lf 13429788193594314162220) (lf 138548666662936))) (node (node (lf 900803498022609030) (lf 26941189349391) (lf 132505178546321) (lf 2048222)) (node (lf 7674566190327676371080) (lf 3959840787) (lf 16711885013) (lf 3391803)) (node (lf 7969714099905612644488) (lf 138001260109979) (lf 66527500754985) (lf 3309941)) (node (lf 100617059377319) (lf 14564270217) (lf 70926084153393) (lf 128654538260526))) (node (node (lf 11476885643) (lf 1450033) (lf 7852433491) (lf 3482023)) (node (lf 14161191059) (lf 16443154581) (lf 16980353181) (lf 3342663)) (node (lf 10477894764999764770828) (lf 16980025501) (lf 1117024664621465800) (lf 3359103)) (node (lf 7046766631) (lf 6241787981) (lf 6644457523) (lf 117660227125306))) (node (node (lf 43431850270727) (lf 91882494649641645356941328) (lf 12617996333166656897046) (lf 3490079)) (node (lf 954862087519248530) (lf 35737953558581) (lf 14832836769) (lf 3162467)) (node (lf 2214797329) (lf 1745097) (lf 138004481728683) (lf 126453501706256)) (node (lf 58827831894059) (lf 12322848423588720623630) (lf 2039929) (lf 1687630))))) (node (node (node (node (node (lf 1138823) (lf 138552290541646) (lf 1138823) (lf 1138823)) (lf 102816082665643) (lf 114912858267791) (lf 13872528070709319761976)) (node (lf 5301723147) (lf 97318524493969) (lf 119311441748119) (lf 3260709)) (node (lf 5838675991) (lf 66524816023607) (lf 122060556337312) (lf 3424615)) (node (lf 88521223381137) (lf 56630687948871) (lf 1126029664986939562) (lf 85772107743256))) (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 14027448521) (lf 1711438235534458972)) (node (lf 1187857) (lf 8855301943827497287824) (lf 66526426865689) (lf 3211569)) (node (lf 118209782145159) (lf 172627285393450) (lf 127008828350631) (lf 3441009)) (node (lf 1368103) (lf 7047028807) (lf 139104127639725) (lf 117658213859356))) (node (node (lf 2885804043) (lf 1360113478899384334) (lf 5704933395) (lf 8658034753)) (node (lf 1204243) (lf 100067639189650) (lf 16711884953) (lf 3350935)) (node (lf 1269787) (lf 16980123835) (lf 13282196226605859799080) (lf 3424633)) (node (lf 127004935774343) (lf 58829174300683) (lf 13577380161131920359472) (lf 105565330604086))) (node (node (lf 24740957921293) (lf 35737416622097) (lf 14295916693) (lf 3457297)) (node (lf 14161240211) (lf 30239992635415) (lf 778319) (lf 3490127)) (node (lf 2214813719) (lf 35737953509409) (lf 1925227) (lf 3506559)) (node (lf 11342766217) (lf 14832771277) (lf 2007157) (lf 136351925076026)))) (node (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 999913480378728590) (lf 16712106200)) (node (lf 96216999387275) (lf 132503030849681) (lf 122609976533143) (lf 3211559)) (node (lf 47832446984211) (lf 66524816023605) (lf 7181492323) (lf 3178857)) (node (lf 10805813393) (lf 12027664488512367419398) (lf 62129722712141) (lf 113259898847256))) (node (node (node (lf 40133852274697) (lf 138554572243056) (lf 40133852274697) (lf 40133852274697)) (lf 1450157) (lf 14027448465) (lf 16980549869)) (node (lf 114908697059465) (lf 3691421747) (lf 119311441764505) (lf 3309875)) (node (lf 1253401) (lf 12550824107) (lf 127558852591782) (lf 3359091)) (node (lf 30239724199943) (lf 14564270279) (lf 132507057627309) (lf 131951865233436))) (node (node (lf 9597722763) (lf 97318524477583) (lf 14363033811) (lf 3195139)) (node (lf 3422773267) (lf 7852171315) (lf 68725718556701) (lf 3522881)) (node (lf 3959644179) (lf 16980074669) (lf 136904835915977) (lf 3187075)) (node (lf 127005875298439) (lf 129206375243915) (lf 132506789224625) (lf 126456051843126))) (node (node (lf 95118293082253) (lf 62126769446957) (lf 14832803989) (lf 3211543)) (node (lf 29139004497941) (lf 1396146124410372118) (lf 14967087321) (lf 3342675)) (node (lf 1288081172622163982) (lf 1441222253865205792) (lf 1630362445917470762) (lf 95667175669776)) (node (lf 15637749897) (lf 14832738445) (lf 8389566517) (lf 1572928)))) (node (node (node (node (lf 4764917767) (lf 1917034) (lf 4764917767) (lf 4764917767)) (lf 129205167022219) (lf 62127843434573) (lf 16980599019)) (node (lf 113811198713999) (lf 106114751733905) (lf 999917878962077846) (lf 3309867)) (node (lf 47832446984199) (lf 66524816023577) (lf 1892455) (lf 3391851)) (node (lf 12953329817) (lf 127008023109831) (lf 68727060930605) (lf 128653061865496))) (node (node (lf 110511187435657) (lf 15906218125) (lf 132505178579089) (lf 1056863)) (node (lf 114910844559497) (lf 32439284424723) (lf 136903762043081) (lf 3506487)) (node (lf 119307817394327) (lf 16845856939) (lf 62129454243913) (lf 3539315)) (node (lf 10846928735012546469894) (lf 15638077641) (lf 1974385) (lf 105564793733166))) (node (node (lf 10403045515) (lf 96768768688270) (lf 1744981) (lf 3350935)) (node (lf 10134659219) (lf 16443154611) (lf 14832803997) (lf 3293509)) (node (lf 85772310036618) (lf 12953428125) (lf 136905372803241) (lf 3416479)) (node (lf 1384489) (lf 5436448843) (lf 132506722107568) (lf 138550679928886))) (node (node (lf 1171471) (lf 62125695639569) (lf 48934106587207) (lf 3408159)) (node (lf 117108525703317) (lf 12282380438) (lf 14967054497) (lf 3244381)) (node (lf 2214830105) (lf 696397) (lf 138004616011947) (lf 113259361976336)) (node (lf 58827026571307) (lf 44535523139599) (lf 136905641074869) (lf 136352327729216)))) (node (node (node (node (lf 13355786375) (lf 128658296356966) (lf 13355786375) (lf 13355786375)) (lf 1053944578930204810) (lf 62127843385361) (lf 2072701)) (node (lf 927820697673220230) (lf 7084346957107568115856) (lf 48934106603545) (lf 3440943)) (node (lf 100615582834823) (lf 94300641405253634983526424) (lf 1612345848116068390) (lf 3342701)) (node (lf 1417385) (lf 1035941177416278150) (lf 139104396091627) (lf 100066027552796))) (node (node (lf 900812294115631238) (lf 26941189316623) (lf 16174948497) (lf 8658067577)) (node (lf 7674638247921714299016) (lf 11289668611578937106450) (lf 14564368537) (lf 3440955)) (node (lf 972865490711134356) (lf 1126002723126591642) (lf 66528037642313) (lf 3342709)) (node (lf 96218610196615) (lf 15638012041) (lf 70926083956785) (lf 131953073193006))) (node (node (lf 13624369291) (lf 35737416622125) (lf 6241853525) (lf 3514795)) (node (lf 10403111059) (lf 1499191) (lf 1135028616360984732) (lf 3342667)) (node (lf 10478164982626875818004) (lf 16979959965) (lf 1117024664621465768) (lf 3383707)) (node (lf 3825606697) (lf 7315628109) (lf 203417436569682) (lf 1523770))) (node (node (lf 3154255887) (lf 106114751783085) (lf 12617996333166656798742) (lf 3522847)) (node (lf 1237015) (lf 31339772813337) (lf 14832771233) (lf 3309923)) (node (lf 4362346521) (lf 1745101) (lf 138004481532075) (lf 128652524994576)) (node (lf 58827026554891) (lf 12322848423588720590862) (lf 66528306077753) (lf 126457662455886))))) (node (node (node (node (node (lf 1204359) (lf 1753174) (lf 1204359) (lf 1204359)) (lf 96218878664843) (lf 113813078204559) (lf 136905641238745)) (node (lf 3154239495) (lf 132503030849705) (lf 122610110881943) (lf 3309861)) (node (lf 47832447000599) (lf 66524279136297) (lf 122060287901856) (lf 3457383)) (node (lf 106113677893785) (lf 47834057990151) (lf 1126029114627145898) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 132505178595529) (lf 16980599029)) (node (lf 82208726765350394861289480) (lf 8855301943827363070096) (lf 66526426767385) (lf 3244337)) (node (lf 819738705199775878) (lf 172627285393434) (lf 127558852821190) (lf 3457393)) (node (lf 30239724216359) (lf 7047094345) (lf 130307900154029) (lf 1277980))) (node (node (lf 5033287691) (lf 1360112928808026126) (lf 5839151123) (lf 8657969217)) (node (lf 1812127763) (lf 102266662445202) (lf 136903761928345) (lf 3375425)) (node (lf 1946378259) (lf 12550840477) (lf 136905372803303) (lf 3449251)) (node (lf 100617059360903) (lf 1486246156249423882) (lf 132507057856721) (lf 113261912113206))) (node (node (lf 42333143965709) (lf 62126769446959) (lf 14832836821) (lf 3490065)) (node (lf 14161436819) (lf 1396146674501828646) (lf 1827031) (lf 3539279)) (node (lf 2214813711) (lf 1441187618644951072) (lf 59930565173291) (lf 3539327)) (node (lf 15637749927) (lf 15906513101) (lf 8389599349) (lf 138550948364346)))) (node (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 102816082649227) (lf 999913480378695822) (lf 136905574121688)) (node (lf 113809185431691) (lf 106114751766673) (lf 999917878962176198) (lf 3309863)) (node (lf 3691175943) (lf 66524279119897) (lf 194620672491619) (lf 3309929)) (node (lf 12953329821) (lf 118211393167559) (lf 62129722712109) (lf 117657945423896))) (node (node (node (lf 84122371432583) (lf 138555109113976) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 132505178595473) (lf 16980549853)) (node (lf 97317584773263) (lf 32439150206995) (lf 14564384969) (lf 3359031)) (node (lf 31337759301641) (lf 12550824091) (lf 127008761233574) (lf 3391859)) (node (lf 56628540203047) (lf 15638012103) (lf 1080994218401956012) (lf 136349911810076))) (node (node (lf 10403029131) (lf 96218744414351) (lf 117661972979858) (lf 3260675)) (node (lf 5570256915) (lf 7852204085) (lf 68725718491165) (lf 3547567)) (node (lf 3959644171) (lf 16980074653) (lf 136904835915945) (lf 3219847)) (node (lf 819750800968704134) (lf 129206509461643) (lf 132506990739664) (lf 128655075131446))) (node (node (lf 112710479126669) (lf 62125695672337) (lf 16443416725) (lf 3424537)) (node (lf 86321931657363) (lf 100617327796375) (lf 14967087313) (lf 3424599)) (node (lf 1288081172622131214) (lf 11806492703664302850080) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 1044931881915957384) (lf 15906480269) (lf 13724936103172250435636) (lf 126456722931776)))) (node (node (node (node (lf 4765048839) (lf 1966192) (lf 4765048839) (lf 4765048839)) (lf 837765199746654346) (lf 62127843434569) (lf 16980598971)) (node (lf 113811198697611) (lf 132504104607913) (lf 999917328870719638) (lf 3326251)) (node (lf 84023517546404981246148614) (lf 66524279021593) (lf 57731273482279) (lf 3457387)) (node (lf 12953329809) (lf 118211393151111) (lf 68726792233005) (lf 131951596797976))) (node (node (lf 110512261177481) (lf 1433647) (lf 16174948553) (lf 25636634718)) (node (lf 114910844690577) (lf 3959873587) (lf 119311441666201) (lf 3522871)) (node (lf 119307280507017) (lf 16845856923) (lf 62129454243881) (lf 3178869)) (node (lf 10847144907794660253702) (lf 14027399305) (lf 62129722695729) (lf 1425454))) (node (node (lf 11476787339) (lf 96768768655502) (lf 5973385299) (lf 3416479)) (node (lf 10403094675) (lf 1482901) (lf 16980353229) (lf 3342661)) (node (lf 1286173) (lf 16980123821) (lf 132506789159081) (lf 3441021)) (node (lf 3288670247) (lf 6241755211) (lf 1085497268139327664) (lf 105565599039546))) (node (node (lf 1140973579) (lf 62126769446929) (lf 48934106587159) (lf 3440927)) (node (lf 117110136316053) (lf 12282282134) (lf 14966988961) (lf 3318163)) (node (lf 2214830097) (lf 178126521466952) (lf 130307900137643) (lf 117657408552976)) (node (lf 58827831877675) (lf 43435743043599) (lf 136355885252788) (lf 138551351017536)))) (node (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 14027448525) (lf 14020102025498824900700)) (node (lf 927837190414786698) (lf 8855301943827497320616) (lf 66526426882121) (lf 3457327)) (node (lf 118207768879239) (lf 1531963) (lf 1612345298024710182) (lf 3285391)) (node (lf 1482921) (lf 1035945575462789254) (lf 132507057873101) (lf 102265050841116))) (node (node (lf 900812294652502150) (lf 25841409253391) (lf 8855378520966094717072) (lf 8658067569)) (node (lf 7674638256168252850316) (lf 102816619602099) (lf 136903762026649) (lf 3473723)) (node (lf 972861642219094152) (lf 12953542837) (lf 66528037642281) (lf 3252619)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 13577380161132188991568) (lf 136351119769646))) (node (node (lf 13624500363) (lf 26941189365777) (lf 14564368595) (lf 3547567)) (node (lf 12013723795) (lf 31339772796967) (lf 1826911) (lf 3359055)) (node (lf 10537361557) (lf 1135009372759752860) (lf 1080992019110232232) (lf 3408255)) (node (lf 7046832169) (lf 14027432139) (lf 203417436569650) (lf 126456320278586))) (node (node (lf 5301739535) (lf 97318524526737) (lf 12617996332616565440534) (lf 3178789)) (node (lf 1677910035) (lf 66524279136309) (lf 14564335777) (lf 3342691)) (node (lf 4362346513) (lf 14228750536) (lf 1126029664987136202) (lf 131951059927056)) (node (lf 58827831861259) (lf 12322848423038629232654) (lf 13872528070710125199448) (lf 128656685744206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ed613482770f69 0x1ed43b682670ee5 0x1ed61d9837e8edb 0x20c620883ab0819) (w 0x1c02419c381091d 0x1d7433948358eba 0x1a7241bc6c70ce7 0x1b1a34ec7050e8e)) (q (w 0x15c04d48398eba 0x254211840c9077 0x1b3632f86cc907b 0x1b2441fc7470e89) (w 0x1d143a387249083 0x12de25b837e8e8b 0x18da421c5330bfd 0x1d02330c6610eb6))) (q (q (w 0x1d743ad48458eba 0x146441a8740908f 0x1c1a424c5331086 0x213628f884b8cb6) (w 0x1d02427c07d0ef5 0x214631b8847908e 0x1aba34cc8390d31 0x79c2b14845908a)) (q (w 0x215600f840e90a7 0x103c42bc3df0f69 0x216e3ae872090b3 0x10a41bf485d8eb6) (w 0x197c33e44238846 0x199e37c86668853 0x90242fc21104b1 0x71c17b4861835e)))) (q (q (q (w 0x18da432c11d10c7 0x197c3b348678eca 0x19e233ec67d0c6e 0x103a434c69f0e52) (w 0x3f417a486b8702 0x21be08f849490db 0x1f4242cc8590821 0x90a438c81f0386)) (q (w 0xe54409487383f6 0x10b42074875900e 0x1aa63a686a890ef 0x158243cc30505cd) (w 0x102243dc3af0a46 0xecc24a487d8796 0x216c380487f8756 0x216e31c887c8e03))) (q (q (w 0x168412a80590b09 0x5b243ec2090502 0x16742e7488190d2 0x221622f88569107) (w 0xddc37a873f0da5 0x72429444d189a2 0x221e25c86108deb 0x141a444c4c50c21)) (q (w 0x1ca4371488b8856 0x223614b83728dc7 0x1b92447c4370a0d 0x224635086e58df2) (w 0x1aea32cc6590d61 0x224e33a86b18eaa 0x22560a881530015 0x225e1b9822d06bd))))) (q (q (q (q (w 0x1a241bb86550dad 0x134c212837e9133 0x226e281850709ae 0x18da44ec3950811) (w 0x107c28247618ec2 0x130c25e837f09ae 0xdfa44fc4e91136 0x12da450c4d709a6)) (q (w 0x196c34f44b7895a 0x229620f837e9147 0x180a357c75d0d5d 0x197435a48a79082) (w 0x1bba454c67b05d6 0x11f433b86ef8e8e 0x22b632c86769157 0x22be2e2865f0e55))) (q (q (w 0x18dc34f87290ec5 0x1a8a459c2451163 0xadc17648b58cbe 0x22e63aa8752916f) (w 0x183232ec65d0cf5 0x1d3c34048bb8972 0x68a45ec19b0d72 0x9f40d148bf8506)) (q (w 0x1f02461c7c11183 0xdda461c8c30506 0x195434448c58da2 0x1cbc2f046558336) (w 0x185c31d46578cae 0x231e273863a8d13 0x2a460c2831181 0x84412948c9841e)))) (q (q (q (w 0x233615b83269197 0x1b7a467c4e90c75 0x10dc45046df8eba 0xdfc218850091a3) (w 0x18442f885531142 0xe5420748d38c1a 0x190c32387f491ab 0x2366371867891af)) (q (w 0xd5c0d148db87fa 0xb640f581a291bb 0x237e116860d0c22 0x23863cd863f0f2d) (w 0x6541b984c511bd 0x11b40b080fa91bf 0x19e40b7416185ae 0x26a34fc69f0cb6))) (q (q (w 0x238e207840900b2 0x141420483e106fd 0x239e16882f291cb 0x2392474c8ab02dd) (w 0x3540b048eb883e 0x72447388c082c3 0x23be271880691db 0x17c478c1c904b1)) (q (w 0x25c207840d073e 0xdb441c875a91e7 0x83c12c475b8c6e 0x23d6299851c9073) (w 0x3ea18ec8bd0639 0x83c12a42d385a6 0x1a7c12248bd812e 0x8242d3858291ef)))))) (q (q (q (q (q (w 0x112c24845a78792 0x1752256c4ad11f3 0xed42b048fb83ce 0xb1a47ec5d30ba2) (w 0xa0c12b48ff85aa 0x52c3d449018376 0x1d92482c7df1207 0x19ee33d87658df2)) (q (w 0xbd2483c67d02dd 0x1752484c1190586 0x1c9a485c3b30772 0x1614289490d8cb6) (w 0x8cc2c2490f80ba 0xf9c2d949118452 0x1c4e3ae87129227 0x7ec19449158e82))) (q (q (w 0x1cc63a38730922f 0xf4a35ec5df0d7a 0x2466207841107be 0x14602880570171) (w 0x16c2396c75d0e59 0x1d762ea85d107ce 0x1cd248dc5e70c45 0x6bc409491d8cbe)) (q (w 0x1cb4390491f8f96 0x248e3a086049243 0x1922492c6c706d5 0xc33f89278e9a) (w 0x7d40fe89298336 0x24b63aa872e9257 0x91a497c72d0e81 0xeec01e493183f6)))) (q (q (q (w 0x209c18287f09267 0x90c34c836c926b 0x192c32480028d33 0x192e1d5839e8c93) (w 0x103a49bc8b90e45 0x179c2f04939804e 0x1044325840c9277 0x24f6113821c8c97)) (q (w 0x1aec49fc7550d35 0x250615b82e88d77 0x250e18183050f31 0x25160ce819f06bd) (w 0x251e3f281fb0f7d 0x1b0a4a4c42706fd 0x6bc28f465f8cbe 0x252e32d86b28d87))) (q (q (w 0x253602d805d0b0d 0x253e02b80590b0d 0x18124a8c30506dd 0x16742c049538a66) (w 0x1c9c32d86ca92ab 0x1b2e2ce86328cb7 0x1c5a393c93f0e5d 0x1cbe35f87178e52)) (q (w 0x95249fc2d90c65 0x9524abc229045a 0x252c383495983c6 0x17da383c51f05ce) (w 0xca24a5c63305b2 0x18ca397c56f0e5e 0x1d5438a495b8b12 0x257632f83248e2b))))) (q (q (q (q (w 0x1462374c74d0dd1 0x179c402495f8a62 0x258e215850092c3 0x7ba4b2c25b04ad) (w 0x1dfa1d8c3b1075e 0x99c4b3c7bd04ca 0x1db44b34969846e 0x254e31a895292cf)) (q (w 0x1fd24b5c58b0c49 0x12a41bf496d8612 0x25be24b8491071e 0x125c24883ad0739) (w 0x12bc1c7849492e3 0x25d62c585c292e7 0x1042382c7470e09 0x119c1bf4977872a))) (q (q (w 0xf9443f849112f3 0x1adc48e85e290ff 0x25ee0d082a6923b 0x1582442c8850929) (w 0x25f62e785d303d6 0xdfa4bfc46906fd 0xdfa4c0c4690776 0x125a4c1c4a9095e)) (q (w 0x13041bf4985872e 0x24be4978602930f 0xdfa4c4c2a905f1 0x128c301498b88c2) (w 0x25942e2498d8bce 0xa940ce82a292cb 0x1fbc28687f08547 0x263e2308450854b)))) (q (q (q (w 0x18d42e287010a39 0x264e0f586109323 0x90a4cac4251149 0x8cc48949979146) (w 0x266e21584089333 0x1a8a4cec6190afd 0x96c1b946a3915e 0x6841508372915f)) (q (w 0x249c368499f833e 0x24a2368c3770006 0x1372155c2ab056a 0x140a493c3450686) (w 0xdfa4d0c49108c2 0x117c22849a3886e 0x141c1f28502934b 0xde41be84c9134f))) (q (q (w 0x226644c819a9353 0x140a4d5c22d06e5 0x18ca4d6c5050766 0xec41cf49af88d2) (w 0x26c601b837e8763 0x21ba4d9c3ad0735 0x1f43b744b7896e 0x5aa3d9c7b310df)) (q (w 0x14424dac4e3020a 0xb0417a45258a4a 0x65c2198504936f 0x18dc42386029373) (w 0x14b24ddc5e7108f 0xca24dec3b50756 0x52c4da89bf9126 0x270e25884909383))))))) (q (q (q (q (q (q (w 0x271617488ad02dd 0xdaa4e3c64106d5 0x10fa453c645114e 0xdec2808503031a) (w 0xfac2d849c986fa 0x273614b85d09397 0x266a4e7c58b0ad5 0x151c2ea499b89d2)) (q (w 0x130c25e837e93a3 0x275629885d493a7 0xdbc30289d784b6 0x12ec4c349d9862a) (w 0x268e21889a2930f 0x17542e7822f1395 0x27760a5816a93b7 0x277e3b481770f09))) (q (q (w 0x27862758395092d 0x238a4acc95904b1 0x10324f1c40f0042 0x5b24f2c05d00aa) (w 0x15fa33dc6370cf6 0xba24f3c3c90b46 0x22ac0b549e9915a 0x70c2a585289157)) (q (w 0x27b614a837293d7 0x1bc24f7c1e303a1 0x1d9623e86370eca 0x4f24f8c75f0c6d) (w 0x1d543af49f381fa 0x187c3a9c6370ea6 0x1b5e36b83768ebf 0x227a4fac7510c41)))) (q (q (q (w 0x1c0428c49f7832a 0x1be437847018b7e 0x1be608987648de3 0xcac3b2c65f0ecd) (w 0x1b3c35b49f98c6e 0x18dc17487670d6f 0x27f620985be93f7 0x27fe24780270921)) (q (w 0x280620680230811 0x123a501c6b705d9 0x123a502c9ff073a 0x28041cf4a078932) (w 0x12c43064a098812 0x283625885009417 0x742428c8511085 0x283e17982f5004a))) (q (q (w 0x5aa508c7050a31 0xf9c2804a138226 0x217431b4a1587d6 0x285e299851890bb) (w 0x184250cc0e105e9 0x1b4c1bb4a1b8a9e 0x14a4014839a8da7 0x214c2974a1d8a4e)) (q (w 0x151c30448538a4e 0x28860f3855e943f 0x15121bbc6d506ed 0x1b5628c851f03b6) (w 0x18da511c4b11409 0x44c17447658eca 0x15fc02f83d0944b 0x1d941934a278b02))))) (q (q (q (q (w 0x141423385068ecb 0x258e27489629453 0x173a515c395091d 0x1fc0b64a2d8a8e) (w 0xbd401282f2945f 0x1fc46d816c9463 0xb4e06c82d291b7 0x259a44ec4eb1139)) (q (w 0x139c506496786c6 0x210e3218842941b 0x2612256c11b0959 0x139c4b9498589d6) (w 0x2126321884892e7 0x272244dc4e91135 0x139446d49c989aa 0x239627488e491b7))) (q (q (w 0x1d6a475c37911d5 0x19440014a338c82 0x194e32980028ca3 0xa326c64d0005) (w 0x19ac06940038c9e 0x193e33f819a81a7 0x66a335c6810335 0x1a140cd467f8d06)) (q (w 0x66e343819a8d03 0x18da341c7670c6d 0x1d5433846378ec6 0x19be3a3866e8ce3) (w 0x1992069c74701a5 0x1b3c33446658e52 0x1a163a686fa8cd3 0x1a42343c74d0d15)))) (q (q (q (w 0x1d3c326468b8e9a 0x19ae3a7866a8c9b 0x1b4a33fc73f0cfd 0x1c7c00146918e7e) (w 0x1a0638f86808007 0x1942367c6f70dd5 0x1bdc1bb46518dee 0x1a5e362869686ef)) (q (w 0x21ea329c6c50ca5 0x19041b446c583ce 0x1bae2718a128da7 0x243a37bc00511e5) (w 0x139c4b746fb80b6 0x1ca60ba89c08e3f 0xdda37cc4e30df1 0x175239fc49f0936))) (q (q (w 0x16c4117819d0ac2 0x18823a6c97d0e8f 0x7423a7c9f11172 0xfac2e947558036) (w 0x1d9e33086c68ec7 0x25f243dc85d0b85 0x23640b648f38b52 0xf4a4b7c3ff121f)) (q (w 0x103c20489c180b2 0x175411785b09427 0x8cc2d74a358b9e 0x28e61c08852946f) (w 0x113a3b3c76706dd 0x634282444f81c2 0x28f626c84331477 0xfea49bc9370c41)))))) (q (q (q (q (q (w 0x243e03f8419121e 0x2a43dc58b10f5 0xbca51fc123024a 0x19f44da4a4183c6) (w 0x219c32e816a9487 0x1ec1c483fc948b 0x291e184860080f7 0x164002839f081d)) (q (w 0x2824525c3d31493 0x293e11585b2949b 0x2a528c0fd0929 0xaa44364a538042) (w 0x295e329871094ab 0x289a52cc92d0bb9 0x24544e74a5b8b3a 0x24562f3850d1086))) (q (q (w 0x21ae23e807510d5 0x26d252ec67d145d 0x164c44c4a5f82f6 0x96c2e24a618b2a) (w 0xa822fec5fd06e6 0x1812531c373045a 0x17fc39087410bfa 0xc5445345fd8e82)) (q (w 0x299e286870094cb 0x241a534c85d0b7d 0x28dc3194a6b820a 0x29b62f88632946f) (w 0x1242537c5471439 0x17943064a718882 0x196c2e24a738c46 0xe1428c465b86de)))) (q (q (q (w 0x28660738a1894eb 0x15fa53bc381092d 0x194c36d4a7987c2 0x29f632a871c94f7) (w 0x252c4d7c467135d 0x17140ee860094ff 0x162c30f4a818a7e 0x123c07084509507)) (q (w 0x1c6c2cc4a85892a 0x2a1e28585de8b33 0x173a544c6190c75 0x1742545c3af0756) (w 0x1252546c5d3076a 0xf5c1fc4a8f8242 0xb8415e43d787b6 0xf6e1a881a285c3))) (q (q (w 0xf1a548c29b06e5 0x2a4e1fe83f9008e 0x2a0a54ac6550e21 0xcc0f74a838bce) (w 0x2a66169813e952f 0x2a6e29783af0a51 0x2a7619e834d0435 0xb121ccc3990929)) (q (w 0x220a54fc33d05a2 0xdba441c3b30772 0x268c2824aa18d8e 0x267410685b29547) (w 0x5840a14aa58b0e 0x12a428141618282 0x2a12553c4e71546 0x2a12554c37b0756))))) (q (q (q (q (w 0x28d2555c37b0726 0x29c22a4c3790a92 0x11042f04a7181fa 0x3ea557c2a9155b) (w 0x3560a0814301aa 0x293a07dc1f10649 0x293e2bf858707d6 0x1a4e33f86930401)) (q (w 0x14a42938029039d 0x2ace0e682f69563 0x2ad61c984b50929 0x2ade223810b08fd) (w 0xdfa55cc55306fd 0x287255dc4b50956 0xdfa55ec527075a 0x17e2263c4c7097e))) (q (q (w 0x151c3084abf85aa 0x119c1f287b49583 0x2b0e2a986108f6b 0x1832562c59f0b9d) (w 0x4c40b74ac78bf2 0x17cc30541318156 0x1a3e328868e9593 0x2b2e3b087310bb9)) (q (w 0x2b361c2850d12bd 0x1824567c5310a39 0x2b4e16c85f895a3 0x184256ac6150c75) (w 0xf845064ad78aaa 0x67c2fc4ad987be 0x9c4d94adb8abe 0x2b164d18ac495bb)))) (q (q (q (w 0xdfa56fc10302d5 0xe542934ae18b3e 0x10241d68a0895c7 0x2b9e1e4837e95cb) (w 0x2ba61c0850d0a31 0x9e613c866b0d49 0x1a961cb88550929 0xdfa42ac5f10c19)) (q (w 0x151c0e84aeb88c6 0x17c41bf4aed8aaa 0x168414985d295df 0x29b6536837e95e3) (w 0x252a307c5e50c1d 0x2bce30a837f0b46 0x2bd61bd838f1509 0x68a57bc0570819))) (q (q (w 0x2bee1ab8af986a6 0x6ae29d81ab0a35 0x5ba57ec2df0c01 0xe0428c4aff8226) (w 0x2c0e01081ce9603 0x1022582c3e112f1 0xf8c2e74b07875e 0x10842a3889d1613)) (q (w 0x2c361e484089617 0x28224a4c4211291 0xdfa587c3790792 0x26be2ce8883135e) (w 0xe5444e89c1081d 0x1d1e1f187469383 0xa44588c2330ba5 0x2c265848a349627)))))))) (q (q (q (q (q (q (q (w 0x262a3a3c74712f9 0x7fc2b84b1587c2 0x2c664d289e0962f 0x13ac24a80e11455) (w 0xee44294b1b872a 0x16a44a54b1d8a4e 0x78c0e74b1f86fa 0x2c8e1f3837e9643)) (q (w 0x229a592c5330b89 0x228457948a78bce 0x2c9e1d68a1295e7 0x284a594c2a905e5) (w 0x2cae1bc83ad1106 0xdfa596c5f30c19 0x2b240d14b2f88d6 0x141426088a09663))) (q (q (w 0x40c4e24b338a0e 0x2cd632f8328938b 0x2cde1bf83eb0b9d 0x261a59cc5470a4d) (w 0x194439d4b3b883e 0x18cc30385ce8e77 0x11ac56946078b52 0x11a42fc4b3d8c1a)) (q (w 0x4f25a0c60b167f 0x3840054b4385ae 0x12525a3c025168b 0xc543e94b49872e) (w 0x2d36108833c9697 0x21625a7c1f104a9 0x26141cb849508be 0x14f429f8a6096a3)))) (q (q (q (w 0x2d4e2f387d28a7f 0x2d560a6814f0ca5 0x193a5abc30d06d5 0xdfa5acc25d04c6) (w 0x14045adc4d909aa 0x2d7e185836a96bb 0x2d8612e82630335 0xcf241ec3c91079)) (q (w 0x9345904b6385a2 0x24412b4b218042 0x2d9e146825496cb 0x9522e5c5cb04a9) (w 0x25c2084b698502 0x25640e9825896d7 0x2dbe18a860296db 0x24f612b893d04b1))) (q (q (w 0x261a474c10511d1 0x95a5b8c4bb158a 0x6fc2944b73851a 0x174c2ba863a96eb) (w 0x113e22f844e96ef 0x161c2c083e307a1 0x2dee216850496f3 0xf6a5beca3d13a5)) (q (w 0x79c0e94b7f86aa 0x2e0e047800a9703 0x68a5c2c1bf04a5 0x2e261a08b87867e) (w 0x14ba5c5c22d0ba5 0x14c45084b8d8a26 0x2e3e26f863a9423 0x18325c8c1a50489))))) (q (q (q (q (w 0x16fa56dc61115b6 0x22d45c849219242 0x123c5a384949727 0x67414088fc972b) (w 0x1a8e3518244972f 0x2e6611682d106c1 0x103a5cdc0df0015 0x83c54f4885910a)) (q (w 0x2e7e0e482f6973b 0x149c29781e7039d 0x2e862178778839f 0xca25d1c2b705cd) (w 0x117c24a4ba58d76 0xc925d3c397130a 0xe5429746bb8d76 0x73e1ca81ce9753))) (q (q (w 0x7440cf82c705e9 0x6a44944bab85ee 0x137c56a41a98362 0x2ebe28685dc975b) (w 0x17025d8c2690ee1 0x14c42f28937926e 0x160a5d9c6110c1a 0x22d41204bb58a22)) (q (w 0x25dc44289e0976f 0x120c42c4885872a 0xebc24a4bb988be 0x8e41924bbb8772) (w 0x18bc5694bbd85ce 0x2efe11985b295a7 0x2f065d5802105ed 0x14ba35dc6bb048d)))) (q (q (q (w 0xdb25e1c0210046 0x128c5b74bc584ca 0xc940d28b2896df 0x2ca645a865f0482) (w 0x109c51a83af081d 0x2f1e2a38528946b 0x141c5e4c4d51329 0x2f364ca85069797)) (q (w 0x14125e7c57907a5 0x2cec5994bd1960a 0x2b864858ae097a7 0x20524c4c1a51311) (w 0xebc1cf4bd58a1a 0x2f662c5862097af 0x18325edc2d1058d 0xeb41cf4bdd88d6))) (q (q (w 0x18c032892897bf 0x2f8e30a88ce97c3 0x173a5f2c50d0bbd 0xf8c2c34be78aa6) (w 0x106446d4be98b02 0x1dd25f5c7d90ee2 0xff25f6c08b00fa 0x10642e24bef870a)) (q (w 0x2fce045890697e3 0x2fd63ec814b0f45 0x2fde3f1814b0f59 0x16fa5fcc5a10b01) (w 0x99c3f44bfb8c7e 0x2fa45df858097fb 0x25764ae8682977f 0x1f925ffc08b0fd1)))))) (q (q (q (q (q (w 0x30063c487d711be 0x872601c6510d29 0x294a602c2530452 0x294e12a825300aa) (w 0xe6a603c2290679 0xe143f54c099536 0x16ac5cb47eb8fde 0x8242d28580972f)) (q (w 0xdec2284c0b8c2a 0x23f2606c495073a 0x26946064c0f8b42 0x30465dd8560981b) (w 0xb1a609c9a30ba9 0x144c2944c1581ce 0x30660e382f8982f 0xdfa60dc61916f1))) (q (q (w 0x148c3044c1d8896 0x30862f38782983f 0x308e28189a709b9 0x1ca612c50d0f99) (w 0xfa605c80c107d2 0x309e13e8283170d 0x141a60dc2111835 0xdec21f4c298932)) (q (w 0x1372615c5071846 0x26b4616c37906f6 0x132c24c8502985f 0x2f0c0e582569863) (w 0x30d604882509867 0x305a0dec285037a 0x10e41bf4c178c32 0x9412b4c378866)))) (q (q (q (w 0x30ee5cd8c39803e 0x2fe261ec2f705e6 0xee45104c3f8412 0x1842620c60b0c1a) (w 0x17e4234837b1442 0x18fc3104c439882 0x95c02b821c988b 0x312629985c0988f)) (q (w 0xb8616580c905c1 0x15261bd89a30a91 0x1742365c2d90d95 0x268c2804c4b8a8e) (w 0x10ee21d837e989b 0x288a627c4631329 0x1c1ce4a2389ce 0x29a2628c451150a))) (q (q (w 0x15b2534c63f0b16 0x153c2944c5383f6 0x2246448824498ab 0x13a421680950819) (w 0xe7c1f08a1298af 0x18da62cc6391412 0x1e22426c50d109a 0x158a62dc7e50946)) (q (w 0xa0c1b94c5d876a 0x305616a8c1498bf 0xed42af85cd04a9 0xdec1be843e98c3) (w 0x319616a82f298c7 0x18342488c1505e9 0x123c1d78a0498cf 0x15e02b825298d3))))) (q (q (q (q (w 0xb1a635c46308a1 0x31b617b82f301be 0x95a637c3b70079 0x274c447405780ae) (w 0x10f45f64c7186f2 0x11a45704c738856 0x2b86308875d0c16 0x31d6636833105e5)) (q (w 0x31de0f581e704ad 0x31865eb8c61081d 0x20c251ac3791469 0x1d72418c37907a6) (w 0x5d456f4c798aaa 0x123c1d7861095bf 0x31f61c2881298f7 0xa440d14c7f88fa))) (q (q (w 0xdfa641c2971903 0xa540d14c858bea 0x12a44ca4c87851e 0x260c2834c898a0a) (w 0x323600c803c9917 0x1e1a647c08b0f8d 0x11cc4774c91820a 0x113e242844e9927)) (q (w 0x263a569c46b15a5 0x13ac4bb4c9581ca 0x325e0c889ec92ef 0xdb2515c4eb1455) (w 0x18fc4ba4c998c82 0x2f9e2138be692eb 0x246a5d3c4eb174d 0x18fc4b5491b8c7a)))) (q (q (q (w 0x326e1048b6892d7 0x3062365c6150d95 0x13945174c19824a 0x2aa61d98aa8945f) (w 0x2bd2352c4eb0d49 0x18544884af589d6 0x2ade2718ab6993b 0x2d5a595c3b31655)) (q (w 0x138c57f4b578c7a 0x31ee25a8c7a95ff 0x2702475c37d11d5 0x18544d749c189d6) (w 0x2a9630c8aa4935f 0x303a442c4eb1109 0x67463c4c0f833a 0x2146321885098f3))) (q (q (w 0x243a4ddc63d1375 0x190c540490f89ca 0x138e27188e89503 0x1d3a2fec6430bf9) (w 0x18fc5d9474f8c7a 0x276632289d891d3 0x27e04f80050141 0x23aa050c4b515e9)) (q (w 0x190c54148eb89d2 0x2ece3208bc49507 0x2ee25cec0091739 0x13ac5a844818902) (w 0x2ee6320895c96a3 0x146a5e2c95918c1 0x148c5c04c618a1a 0x8ac10e4c9f8052))))))) (q (q (q (q (q (q (w 0x1832650c25300ae 0x30b46264ca3930e 0x329609482f4985b 0x14722d8c3790b61) (w 0x69412b4ca7870a 0x32ae1ef83d09953 0x742656c5310eb9 0x144a657c2c7000e)) (q (w 0xe144114cb18412 0xb4417a4cb3900a 0x7240dd88fc996b 0x7c5ed82f0996f) (w 0x16c42b04cb9800e 0x32ee0e48c408b63 0x2f6a65ec05f0c95 0x32fe17b82f301be))) (q (q (w 0x158a660c19f18d9 0x20ba54dc5291536 0x1402661c8230a66 0xdec1be8461087e) (w 0x331e265891a998b 0x85a664c1c318d9 0x332e2c0857f00be 0x150a0dac68d0369)) (q (w 0x78c6364543952a 0x333630d863a952b 0x2a8a667c1e318e9 0xb643054cd18996) (w 0x24e604c893899a7 0xbd266acb9b05e5 0x16ca66bc60b05aa 0x209a66cc58117d2)))) (q (q (q (w 0x14ba66dc81d0a66 0x179c4084c099812 0x337e003815499bb 0x272670c0dd02a9) (w 0x338e12b8057003e 0xfa672c20904a5 0xfbc039403f877a 0x2d065a0861099cf)) (q (w 0x2a22674c12105e9 0xafc0d14ceb89ce 0x33be23185f899db 0x2a12678c5e71059) (w 0x143450b4cf3998a 0x33de2358ada99eb 0x2c1a53ac50d14e9 0x1802583c55f076a))) (q (q (w 0x1a5c36b4cf98a66 0x33ee014840e8d2f 0x33f60a481470ca5 0x33b267fc49d0dad) (w 0xbda680c33d0696 0x33b417a4d03804e 0x341e01281c11a0b 0x25e2684c6190b01)) (q (w 0x25e62488497075a 0x342e010801f05ed 0xece1da83b30c21 0x12c4686c4c50251) (w 0x344615f85f89a1f 0x15a689c1c704b1 0x8bc2c04d15845a 0x19ac0da4cd999b2))))) (q (q (q (q (w 0x16c62d8875c9a2f 0xbca68cc12305e9 0x70c6764d1b8392 0x246a68ec2f505ee) (w 0x2d0268fc63d0ea6 0xa0c5c24d218aaa 0x34962a78b409a47 0x140c693c1e902c1)) (q (w 0x348a694c19506e6 0x127c2ff4d2b8422 0x34b631e8a610a7e 0xbda697c19506e5) (w 0xb041794d318376 0x34d60a587a69a67 0x44c6484d3782da 0x255630a89549923))) (q (q (w 0x1c9e2ef87270481 0xc9c0fd814b0f55 0x273269cc6b1064a 0x2bec2aa860b0c5a) (w 0x1cbe0fd872e939b 0x2ac269dc50d1025 0x40c1744d3d8a8e 0x262e4c589fe9a7f)) (q (w 0x27fe08981030f1d 0x35063e181fb0f9d 0x14010821d04a9 0x351627283fc9a87) (w 0x351e3c481050fb5 0x27fc3c381050f91 0x27fe31585d08f93 0x40c03e81af11ed)))) (q (q (q (w 0x35263c487710fbe 0x352e0fd807d0ef9 0x1ac41ac8d350651 0x7ec03e88730d36) (w 0x1edc40a87dd0ef2 0xa6c12d86150c2e 0x1a0a4ffc9ff0516 0x6bc4104bb7976e)) (q (w 0x10bc2ea4d4d8fa6 0x25be272896e9a9f 0xffa6a8c63f0c6d 0xbaa6a9c3850116) (w 0x52c56f4d558226 0x355e133836c95bf 0x3566181817d06d5 0x66a15ac2b505d9))) (q (q (w 0x2a6adc1d9059e 0x151c5704d5d823e 0x20c3284d5f9896 0x25a43b687f29ac3) (w 0x191c322882a92d3 0x359626c89d29ac7 0x2fc05d81e9053d 0x359e0be8792853f)) (q (w 0x21ea3b3c3050ecd 0x2fa43dc63f0832 0x5b26b4c235045e 0x179c3104d6b80fa) (w 0x9fc14281a29adb 0x73408e82f69adf 0x35ce2c58d6c9ae3 0x68a6bac1bb0345)))))) (q (q (q (q (q (w 0x9526bbc34d0692 0x35ee4a78d798426 0x15b2699cd3318d9 0x2f0c6044d7d8e2e) (w 0x36060e382569aff 0x182a6c1c14f0c91 0x13143064d858a8e 0x31560df8c549b0f)) (q (w 0x241a2ccc67f0b31 0x10f42e94d8981fa 0x2cd659a86829b17 0xa1c6c6c2810345) (w 0x13a421685069b1f 0x2df62748b7d1b23 0x30da6c9c4cb0a11 0x274c283850309aa))) (q (q (w 0x9dc5f84d95947a 0x2d3e03a8b4e9b2f 0x23020c3c18706e5 0x5c20c3c18706a2) (w 0x141a6ccc3291126 0x43c3244d9b986e 0x367e20f89d29b3b 0x36861de83b70ba9)) (q (w 0x5040a180ef0255 0x4e400d893281df 0x2e0200dc2d7027a 0x2654280412b8042) (w 0x17be22d85ee9267 0x304a556c5e51559 0x30dc2844b818aa6 0x140a609c4c50be2)))) (q (q (q (w 0x30da6d1caa30976 0x36962818505097a 0x33e26d3c2b70ec9 0x1ac44664da98c86) (w 0x14c43054dab8cea 0x36be1338a329b5b 0x146c28f83a50a89 0x242c1f5837e9b63)) (q (w 0xa6c6a74db38ba6 0x91c0b482ec9b6b 0x42408789289b6f 0x360e0a68d829b73) (w 0x193a6ddc58b0b81 0x4246ce4dbd9b06 0x222e274888a9b3b 0x141a6dfc1fb12b9))) (q (q (w 0x13644ca8dc1930e 0x13644c34dc389aa 0x178a6e2c5050a0e 0x143c2f7c5df0bde) (w 0x193c32a86850e7a 0x35860438d608d0b 0x174a6e3c1f30481 0x10f451d4dc98b3a)) (q (w 0x372e0cb8b7a9477 0x14026d9c4671b65 0x10ac2ea4dcd8932 0x374645085029b9f) (w 0x2ae26e9c5550345 0x2ae62e985d50b5a 0x10ee55c84350875 0x68a6eac1fb0649))))) (q (q (q (q (w 0x30ea6ebc2990526 0x7245cf82f300ae 0x310416a8c429877 0x295652a83269bb3) (w 0x31b261ec0571879 0xee43064ddb9aea 0x377656485f30abe 0x166a6efc1a50a39)) (q (w 0x99c3ad4a7d94fa 0xf6438e859a9bc3 0x1c7662985710caa 0x36c26f1c1bb18d9) (w 0x379e32a8de58e22 0x2d82016c02d0155 0x14c45744de99ac2 0x37ae0d08c6c95d3))) (q (q (w 0xbda6f6c9870a05 0x10e44504def81fa 0x36960c98da49be3 0x37ce26a89a31b89) (w 0x21ce0fd8ba510e5 0xb440cf801b05e1 0x2b8657085d08037 0x2e962a3828b141d)) (q (w 0x37d61b9829515f5 0x1e726fbc5e70f61 0x21e43e54df9860a 0x37f603f8afe9bf7) (w 0x68a6ffcaff0f95 0xdb2700c3470696 0x54c6804e038d9a 0x381e1c0852c9c0b)))) (q (q (q (w 0x241a492c6af1249 0x21a41234e0980ea 0x19445b0486982de 0x383612b87b69c17) (w 0x96c03a81a5047a 0x384603e87789c1f 0x1eda709c5550ba9 0x27a43754a5394a6)) (q (w 0x44c3e549e98226 0x385e04b89589c2b 0x1eda70cc2fb0c9d 0x8b46254e1b92ae) (w 0x1241234e1d8466 0x388603f89069c3f 0x241a711c09904b1 0x1f43b54e2580fa))) (q (q (w 0x38a670889069c4f 0x68a715c8b91235 0x38be0f38e2d85b2 0x2062718c54f0a59) (w 0x11ac6884e33860a 0x38de569860c9c6b 0x10bc2aa82990ba9 0x38ee13f82549c73)) (q (w 0x2d2c3c34e3d840a 0x25b43c54b4b9286 0x22c0b7496d9286 0x95a720c1051c7f) (w 0x68a721c2850376 0x33f436b4e45869a 0x2676573899c9c8f 0x1dfa573c6eb0f95))))))))) (q (q (q (q (q (q (q (q (w 0x6bc4594e4980fa 0x6bc1c2884c9167 0x99404086989c97 0x1e04182876e8d33) (w 0x393e23782d29c9b 0x1c62728c42902d9 0x2e4c17b4e538c92 0x39560a58a449727)) (q (w 0x22460d7889117dd 0x395e5f98bf51489 0x1a0c72cc0fd1725 0x9943bc4e5b920e) (w 0x397e03e8e5a9cbb 0xbda730c5111995 0x38544034e63834a 0x399e6768a0e9ccb))) (q (q (w 0x68a66fc00519bd 0x32143064e6985aa 0x39ae0378162990b 0xbda736c1e718d9) (w 0x251c4134e6f83ca 0x221e2aa8886928f 0x91a08bc66d022d 0x3cc09e466d9162)) (q (w 0x22c611381a281e7 0x2b026f0c6471bc1 0x18e45bc4e71957a 0x39ce0d78ca696f3) (w 0x39d63ff858b1001 0x1eba73bc2d90c19 0xc144014df99bf2 0x7943aa4e798f8e)))) (q (q (q (w 0x2ef615b8bbc8eab 0x502738c5471ce1 0x295c2a24e6f9cde 0x110e22186d08a8b) (w 0x174252bc5a91459 0x7ac4584e7b8466 0x39fe0d78c609cfb 0x1ffa740cd370fb9)) (q (w 0xd040d14e838116 0x3a1e0a5816c9d0b 0xd44744cc8706e5 0x1f8c67c87e49d17) (w 0xa5c57d4cf98fbe 0x78c2944e8d86e6 0x1f1a747c37303d6 0x7ec4124e918226))) (q (q (w 0x22c1214e938fc6 0x48454c8ce89d2b 0x67c0d082a09533 0x3a5e0c88a908543) (w 0x2fd274cc08b0fb1 0x7ec35d4e9b8116 0x2ec65d887e28d77 0x64474ec9ed1711)) (q (w 0x200413487749d3f 0x19f633e8d369d43 0x1daa751c22d0345 0x2fdc13487710296) (w 0x14c40d2852c9d4b 0x3aa654a83729d4f 0x2d02755c4210ba5 0x1dda756c19f03d6))))) (q (q (q (q (w 0x4143c84eaf9c4a 0x10a433481309d63 0x19a603e87708263 0x5ba759cbed120d) (w 0x1da275ac10500fa 0x5b475bc9b500fa 0x35ae6b587769d73 0x62e14a818b06e5)) (q (w 0x376275dcdd905ed 0x33743114ebd9a3a 0x4a275fc811101e 0x283c17982f5039a) (w 0x241c377886a9d83 0x1674665486b8ec2 0x67c66485109d87 0x125c01489709d8b))) (q (q (w 0x3a6c0b54ec785ee 0x8c405e4e9b82de 0x3b2613488168463 0xa4473d4ecb8ef2) (w 0x3b3613487789cf7 0x1842708ce1102dd 0x151c5858ecf9576 0x3b4e6698b409da3)) (q (w 0x25da76ac4890c21 0xf3c0054ed7811e 0x3b6e2a38b409db3 0x2f6a76eccd71681) (w 0x210c3d44edf800e 0x2aac4294df79bee 0x2eaa58ec395163a 0x2f0617b8bc119f6)))) (q (q (q (w 0x399a664c19f1991 0x22c3fd4cfb8682 0x1832771c16f1dc3 0xee45634ee588c6) (w 0xafc5a0855f06f6 0x18ea773ca0f158f 0x67c0e18ee998ea 0x3bb60cf8d209dd7)) (q (w 0x2a12777c1e718e9 0x3bc61ca8a2b08c6 0x248a779c3950929 0x3bd629989238cc2) (w 0x2bea77bc39510b1 0x189c3054ef99992 0xa5c2a5875c9df7 0xf8c5094efd833a))) (q (q (w 0x3bfe1ca889d0ba6 0x66a780c9e31751 0x3bb467d426184c2 0x1f413488729e07) (w 0x52c03e867a9e0b 0x19ee3f387b10f06 0x22724dbc119136d 0xb4a783cb1b1db2)) (q (w 0x33a4248813d08ca 0x21745f842d38242 0x310c6364f0984d2 0x3c3601481d09e17) (w 0x31b2787cea914c5 0xb44657ca0f195e 0x3c4e4a28f11941e 0x1df43bf858b1891)))))) (q (q (q (q (q (w 0x33c45f24f158f06 0x35cc40e4cf1904a 0x3aa26b9c81f1046 0x27743d34ea9833e) (w 0xd0475681a29e2f 0x3c6e1b98f19867e 0x3c760e181eb0a51 0xfa440c8810485)) (q (w 0x8d4673403f83da 0x25a611b896899cf 0x2fba648c2dd1921 0x191c6cb4bef89c2) (w 0x372e2748dca9b2f 0x354a65cc0211971 0x67c6924d5389c2 0x2e962aa8ba49a4b))) (q (q (w 0x3b0a624c6431891 0x27347764ec38c2a 0x3bde2758ef69ddb 0x331254ec6171539) (w 0x6145be4cc588be 0x2e061bd8b8096fb 0x39026cac1851b29 0x13ac7784e4189c2)) (q (w 0x3c7e30c8bbe9de3 0x2fca6e1c4e91b85 0x13847254bf389ca 0x29762728a5c89c3) (w 0x2c72098c17b0261 0x19143b34b1d89d6 0xa4e149843a8ecf 0x20043fe89611085)))) (q (q (q (w 0x20ac678881e8877 0x298c19f8cce99e3 0x312440b4ccf86e6 0x3c8611581a29c97) (w 0x3046608819f1cd9 0x3044736c9ff0c75 0x14fc3104c11868a 0x20fc45c84cd0bfe)) (q (w 0x1d844f88d1f061e 0x5ba266c5e71376 0xaf407e86ad1ac2 0x111c15482cb05ea) (w 0x10a416e8acb0bbe 0x3c8e3b087310d06 0x179c03e8a6b0f35 0x3ad43bf4f259842))) (q (q (w 0x1f45354eb58f2e 0x3c9e3b5878514d7 0x3ca63be8a6b0f29 0x3ad47948bd91035) (w 0x1a0c3a884291e4a 0x29ac3c94f2b8cc2 0x2a243ee4f2d8ef6 0x3ae4793814b1e5f)) (q (w 0x3cae79586830852 0xc3c18b8be1014d 0x198c097810101fe 0x9a43308eaf1376) (w 0x1e943bb880d00fa 0x198e795878f1022 0x1e043cc8a6b101d 0x1e42331c66314d7))))) (q (q (q (q (w 0x391c6b54f2b8946 0x4c421481010836 0x1f413486831d5e 0x1ddc40684a5094e) (w 0x198c795878f0f4a 0x5a4122413194d6 0xe043ae847d04b6 0x14a42938e7b034a)) (q (w 0x144c794850d1e5a 0x1d8437786371146 0x3cbc34184291d72 0x3c9c75c814b1e46) (w 0x10a442385ff0a62 0x19843418f250e82 0x24a2331cf2b0262 0x29c6b5825f0292))) (q (q (w 0x4bc333865d17c2 0xc3c18b810101fe 0x1f44dd890710ce 0x133c75f40a78eee) (w 0x129c6b58cfd0dae 0x40432e8751094a 0x241c4338661014e 0x20443d2877700fa)) (q (w 0x29ac053c6630f1e 0x5cc0c78197032a 0x38943b8412f868a 0xc5e0a58d4704bf) (w 0x19744038eb91e4e 0x65409784cf90ce 0x4be0b9818f032e 0x3c9c32e83171d71)))) (q (q (q (w 0x4144ee431790ce 0xbdc07e8e288cc7 0x3c0c7698ee703ce 0x4bc0cb8173046e) (w 0x65c0c78173062e 0x36ea333c12f11be 0x3b4c75a85311d9a 0x94435839a8daf)) (q (w 0x14a424c84ff01fa 0x151c5608d1d1672 0x206c36b85490682 0x219c486865d1e52) (w 0x5cc54485130c6e 0x199c09788df032e 0x65c0c78173062e 0xd14403812f11be))) (q (q (w 0x237c0c78173099e 0x1df2097c197025e 0xc5e0fd8e9304d2 0x133e2c5885d1891) (w 0x2e22333ccc914c5 0x133c40a46d7911a 0x28a426444cf902e 0x30c44dd485d8a0e)) (q (w 0x316c3ed486b9a3e 0x248c4dd8cc29863 0x1e640bd8a6a98b7 0x5ec3c84a6b8f02) (w 0x5ec3b54cfd8ef2 0x4c667e81309ad7 0xcfc09889ed0345 0x36ee09783410686))))))) (q (q (q (q (q (q (w 0xff46b983810a55 0x16142898e75099e 0x367c5f6824303e2 0x1b8c45185e70c42) (w 0x104c33087510c6e 0x14142c484bd10ae 0x347c2f384cb0c42 0x206440d86610ea2)) (q (w 0x298c69481eb03c6 0x8dc1b9825b199e 0x36ec74f812f1b76 0xd4411b8f0e87fb) (w 0x4c609783fd0262 0x115440b853d14c1 0x18840f085030992 0x347c2f385ff0996))) (q (q (w 0x206c1648f2b10d6 0x1d443a0835f185e 0xdca267cb7f0cc2 0x2064267853d851e) (w 0x4bc09889ed100e 0xa8454a413187fa 0x4bc1b9823714c6 0x132c6d242a187fa)) (q (w 0xa8440c881b1a3e 0x5d43d841318262 0xff60ba87ac8543 0x141a267c17513b9) (w 0x5d46b5485793a6 0x2dfc053886b93be 0x4c414d812f111a 0xdcc098829b14d6)))) (q (q (q (w 0x12f455140a7825e 0x334468f4a6b8a06 0xf40a184bd1036 0xd7c16b801b023a) (w 0x8b45c38c711d2e 0x4c4053888d06e6 0x4c44468b7f025e 0x5dc4834aa3825e)) (q (w 0x6c03e87af01fa 0x2a8c0d1878106a2 0x29c74b8373045a 0x29e098812f111a) (w 0x2ea098cb7f06bd 0x26e41f688eb0146 0x3b040048ca3186e 0x12ec46f860b007e))) (q (q (w 0x182c0e685230c1a 0xb4416c88e7141e 0x8b411b8a630262 0x4bc1b98ead1e32) (w 0x2e94305403f814e 0x32ba1f6c2d105b2 0xfc1f68b410a8e 0x29c1b98f191d5a)) (q (w 0x68a01fc12f046e 0xd5c1b980a7952a 0x4bc01f8353068a 0x141c593885c807f) (w 0x217620c8bee825f 0x3ba2097c9a9025d 0xfc0cf87b70376 0x31243a288429353))))) (q (q (q (q (w 0x232e0dd88ca8e8b 0x2a6a551c2c30015 0x128c3cb4b278392 0x128c3c94b87901a) (w 0x179c40d48099012 0x33460a589b4999f 0x20343cb8bf71369 0x1ebc0828e549ad7)) (q (w 0x389666788509b77 0x1e6a714c8171026 0x128c75f4e479236 0x104c28084cb1c8e) (w 0x198439087510b8a 0x2e1c723c4990a66 0x1e625c3ce291012 0x1eda6ddc80f1b76))) (q (q (w 0x239c63a4e29964e 0xc6274bc1c90c76 0x9bc33586b90cc6 0x77466e8c21059e) (w 0x1d0462d88511bee 0x9be433865d0cc2 0x9bc41184cd0f25 0x9be33087411bee)) (q (w 0xc3c25284a714c1 0x1e3c310860104ea 0x3cac66e88110eee 0x1d4413788090a66) (w 0x9be3ee86610e82 0x20343cb8bf71485 0x1f746dd8b8704de 0x1eda137c3631712)))) (q (q (q (w 0x65c13782759876 0x26a41b8818f032a 0xc3e0b9803f05ba 0xf218cc5b111f9) (w 0x10ac3a344a59b42 0x30e41d8809d1336 0x15c2ab832d05e2 0x6ec480875d04a6)) (q (w 0xd045c48e971196 0x17521d8c28b032e 0x2744cd842b17ae 0x95c02b85771972) (w 0x242c61644a784a6 0x1754266c56106f6 0x1d446b645778856 0x1fc27145b18cc2))) (q (q (w 0x1e0c3cd88051966 0x1ca43f246639022 0x232e40787af0f32 0x20443cd84a30cc5) (w 0x16240f888cb0b62 0x2740048ca48b63 0x71c2bb85b104aa 0xd7c18c82d1094e)) (q (w 0x3a5c4a288fd0466 0x65c3db828b0762 0x5cc187818f032a 0x309c1b9430f807e) (w 0xfc18787b70763 0x140c663882c894f 0x1ea22bbc4991c8e 0x277c1fe8e2502ea)))))) (q (q (q (q (q (w 0xb74141828904de 0x9be01f87b711da 0x9bc40487530aed 0xfc3db88ed04b6) (w 0xa0c5bf8819061e 0x2c12137c03f0f6e 0x14142838ae50986 0x17f45f884130876)) (q (w 0x198461087210e82 0x291221dc53310a2 0x1dfc5fb857782ee 0x50a21dc43b0f5a) (w 0x15da2d8c50718de 0x10ec3d4877b120a 0x3f408e85b10932 0x96c1af82d70036))) (q (q (w 0x2dfc13e82890506 0x129c3db88ed0506 0x10ee187826f007e 0x1ebc07e81771ca9) (w 0x68c3c083510036 0x9bc096843b1802 0xd8c141828904fa 0xfc25387b7061e)) (q (w 0xdca00dc30f06e6 0x9be3db812d8516 0x6e01f830f0036 0x3012187c41d06ed) (w 0x107647681c900ae 0x1dea21dce5f0f01 0x397c78a44a79cbe 0x1c8421d84a70aef)))) (q (q (q (w 0x129e0b981970cc2 0x15da2fec25b0f6e 0x1c8412d81a313da 0x30a442845778cc2) (w 0x14cc2e285e70826 0xff61fe87968cc7 0xff433182a10f35 0xcfc12d8d730aee)) (q (w 0x19843a887210682 0x27b40ba843a8543 0xa843cc8b890f5e 0x24da150c25b0bfa) (w 0x1eec299858b0bce 0x1ef43df87c10f72 0x1354554837e87fb 0x10ee4d385070a06))) (q (q (w 0x96c1fe83430541 0x30845ec877c8543 0xbd21fec2690f06 0xaa403e84d59b12) (w 0x65c1fe8cf10efe 0x19843a884a702e6 0x1e021fec9f1125a 0xff4415819704d2)) (q (w 0xa841b983fd894e 0x1142150ca890f6e 0x9a43bd44a7998a 0x38241284577903e) (w 0xbcc17b832d01fa 0xdcc0b9833f1aea 0xa861508341184e 0x1eda2fec38114a1))))) (q (q (q (q (w 0x2e221fec37307fa 0x48417b83fd03c6 0x35d21fec01b0542 0xbdc15f83fd0682) (w 0x6c1508ce90242 0x78c65742a19512 0xa8466643fd98da 0x39c53b851c8cc7)) (q (w 0x31b416381a505de 0x63c21d475385a2 0x1eee0fd8b288f73 0x1e4c4828a55099d) (w 0x1ef63d487df032a 0x397a187c41b061d 0x106e3b887b71762 0x1efe5da824b0819))) (q (q (w 0x283a3e0c2a10fb9 0x3c5a404c753128a 0x14cc3a982f501fa 0x10a46a8884b02e6) (w 0x10a432f87bd0d06 0x1f04150801b0d06 0x1ef621f85068ea7 0x2c1e689831855)) (q (w 0x35b42c485831db2 0xa2412486610ea2 0xb4468c8a0f1832 0x32fc11681e306be) (w 0x1444331801b06e6 0x1d4c40b42498542 0x378a124c81b0492 0x29846224663833e)))) (q (q (q (w 0xd4445f83fc8ea7 0x9240c7837306aa 0x18ea124c8190542 0x3acc07e82f50662) (w 0x144c58e8173032e 0x1edc00d82491512 0x2c9c78e8c3a8543 0x92454485130542)) (q (w 0x39447528e5a8543 0x2c740cb8bed0d06 0x12523e0c1730a26 0x102403a84ff1b12) (w 0xe5458e857912ee 0x19f420d48cb82e6 0x65c46587b717da 0x92400d87c10c76))) (q (q (w 0x1f0615087b702e6 0x23c403a8d89173d 0x18ec59385130af6 0xa8466481730f82) (w 0x52c19342a18492 0x12244d387bc8af7 0x7ac68e852b0726 0xdcc1168a630386)) (q (w 0x144c58e81a3052a 0x6c1248a89067e 0xe4e1508373045a 0x1e2474c81751cb5) (w 0x3a0c122452b8f3e 0x14ac34188b50f76 0x14ae3db8513163a 0x1ef676c8ed7147d)))))))) (q (q (q (q (q (q (q (w 0x1a0c45a8ee10489 0x33a468c852b0f7a 0x6940e682d1196a 0x199c3db8cbf06be) (w 0xdcc12d822d0726 0xe4e15082490036 0x10cc61b89831341 0xe4c47683728a57)) (q (w 0xd0c150c2490542 0x33241a881308727 0xe4c150824906aa 0x92625982d28263) (w 0x3f417a8aaf1d8d 0x27c44968bed120e 0xa5c77785d48543 0x18ec73382d3833e))) (q (q (w 0xe4e09883410856 0xe4c150c5e70541 0x206c00d87b702e6 0x199e07e8bf28727) (w 0x4c436b81970725 0x10ac1608bc08727 0x251450782a1195e 0x219c32e8e1101fa)) (q (w 0x65c0c787b702e6 0x19ec1c9801b0262 0x1edc0b9818f032e 0xe4c78942a18726) (w 0xe4c1a88cae8cf7 0x4c4150888d0cf6 0x23545f642a19032 0x2e421c9c07518e6)))) (q (q (q (w 0x3f468e467b84b6 0xe4c0b98341120e 0x6c09882a1032e 0x148c73d46d78f6e) (w 0xb44220835f092e 0xbd417b82a90bc2 0x241c07e89f1125a 0x1f9c74387b08f7b)) (q (w 0x219c32e8e808f83 0x232e0cb839302e6 0x23561ca842b1e01 0x4c415088cb0035) (w 0x1b5e0c786d70f6e 0x1ef2465ceeb1711 0x219c32e87c10bce 0x232c124839310d6))) (q (q (w 0x6c15086d71522 0xa847758b7f0262 0xbca00dc7b71032 0x18ec5c483310376) (w 0x1d426a42498036 0x15d40d1825505a2 0x251447e8ccd181e 0x4c400d863b0516)) (q (w 0xf6a150c1730492 0x23f41508ccd0b42 0x6c14582490cc6 0x6c11b826f0262) (w 0x6c1458c3b0262 0x392c40c401b8262 0xd1400d41319026 0x6c1a983fc8493))))) (q (q (q (q (w 0x3a9459a42a18492 0x397a1c9c7bb03f6 0xe4c412877d04d2 0xd6434181970836) (w 0x9243db801b02e6 0x6c56a82a106e6 0xe4e5208a0e8543 0x2be21fecc4704a5)) (q (w 0x6c1ab841b8cc6 0xe32150c2490542 0x317c0d144d594f6 0x238c57488148daf) (w 0x2b5431d842b13fe 0x5cc3db8e9b032e 0x27743d447bb831e 0x1c1412f87bb0f7b))) (q (q (w 0x1d8407e81250cba 0x1edc01f8c1110ce 0x6c0cb818f02e6 0x6c74682490542) (w 0x2e5c20d403f8542 0x6c12482a1007e 0x9261a28ef8807f 0x2c9a00dc01b007e)) (q (w 0xb0c68c403f8cc6 0x30ec15f88c084bf 0x35e2150c1c905e6 0x8bc489441b811a) (w 0x25c12a8bb5081a 0x2a3ddc213079e 0x26242f047c19212 0x1e422f0c8f50bce)))) (q (q (q (w 0x245d548cb862a 0x23c1e7840c91db 0x240673188f491fb 0x1fc2484c05f15ed) (w 0x25c2485c7ef109a 0x172c2c14937981a 0x84c1e78097081a 0x23ce479837e8b97)) (q (w 0x25c6761822912a9 0x10241bc83e312f9 0x108447949899426 0x6ec129499b86fa) (w 0x1fac3f449a1850e 0x17402a864a8fd7 0x277e20183d09353 0x110a47ec42f11f9))) (q (q (w 0x13943fd4443888e 0x71c04c893c89cb 0x29060be878c947f 0x2612521c96117c9) (w 0x13945d3800708a2 0x3c124c2c8ef024a 0x1edc3ee87791a6a 0x26542044a51902a)) (q (w 0x295626f84a90912 0x14cc530c3150cb5 0x294440b4a778c6a 0x137c450850094f7) (w 0x2a761618a9c955f 0x1c7e4b98c1d0e3d 0x17fc1c08441140d 0x1cb441f8a17175e)))))) (q (q (q (q (q (w 0x137c3a88757106a 0x25ce299850d0c6a 0x245640b89151025 0x2a0a503c0e705e9) (w 0x20224b9c5e712e6 0x137c30f8751106a 0x2bd2541c5330c6a 0x26545574ae9895e)) (q (w 0x162c5334af790aa 0x113c503845094cf 0x48c005444f8952 0x137c42d8497140f) (w 0x125e27288ef130a 0x1edc42dc1fb0fb9 0x15c40f8837104aa 0x2e1e27283c1080e))) (q (q (w 0xb0404d866311b9 0x23b25c8c2f50016 0x2e1c2068b91012e 0x254c18a87ed1b96) (w 0x1c0c41a87150e82 0x125c1c08489142e 0x137c4c189950a0a 0x12a424c84e5130a)) (q (w 0x143422784b30f22 0x204c30b8615102a 0x2c3440a444f91de 0x137c2208483175e) (w 0x2402241c4e511de 0x120c24b83810912 0x17fc3a088350e5a 0x2654227881b0bce)))) (q (q (q (w 0x18d424c84a91306 0x204c29984e511de 0xdc412a8a50889f 0x185430b8817031e) (w 0x9544b34483971e 0x1fb418a865b04b6 0x18d402c805f0906 0x5cc21684130a66)) (q (w 0x139428088130a06 0x1e444c281230016 0x205c22784950242 0x120e4778b8f09be) (w 0x63c3f6876d14c1 0x1e442418b6b14f6 0x125409181210016 0x104c29988ef0c6a))) (q (q (w 0x26142728501085a 0x205c227850302e6 0x2e3c30a861709be 0x2f6c17a44839026) (w 0x125e477844b0916 0xd4c32dc35b0331 0x9540dd82070346 0x2c76687b700ae)) (q (w 0x125c24881230242 0x20d439085c504b6 0x120c1c08405142e 0x185c30a88150a1a) (w 0x204c29988ef0c6a 0x14044ca842d0826 0x113c281898509ca 0x120e26f8b8f102e))))) (q (q (q (q (w 0x16cc0d0819d195d 0x1eec208883b176a 0x10b44c2861b079e 0x205c2278501083e) (w 0x120c2728b8f09be 0x162c4908bae892f 0x122c5d547038c6a 0x205430c87bb092e)) (q (w 0x1104225800b0e06 0x104c409853311de 0x205c2278501132a 0x26142728b8f09be) (w 0x125e241881b0bce 0x1fb441a818f1011 0x3b2c2e28a770e42 0x18d430d87bb0f6e))) (q (q (w 0x10b420988130a66 0x140c0b984e50a02 0x2614091800b0906 0x125c24881210f22) (w 0x2e3c26f8817089e 0x299c40a470391de 0x123c1c087031512 0x104c241881b092e)) (q (w 0x18d426f844f0a02 0x205c29988ef171e 0x20d4480444f9026 0x23ac52a87410702) (w 0x13ec4c18b050bfe 0x179c29986350932 0x118450c84508907 0x2ed42c48a82892f)))) (q (q (q (w 0x2c48483cf0f76 0x2d7424b84910246 0x186424185e709be 0x206c2658973102a) (w 0x2ba44c2844f1142 0x23bc40984e5102e 0x38ac3914703971e 0x1eec3db8ecb0b8a)) (q (w 0x118424881230016 0x1c0c209842d132a 0x206c4b988150906 0x14cc22784cb1142) (w 0x205c409863509be 0x261447784e515d2 0x2b6c2fa8f0a889f 0x13945748a0b15ee))) (q (q (w 0x23bc22788190962 0x1c042988b408907 0x2a2440a850d0b16 0x123c20983810906) (w 0x11ac23185f5141a 0x282c57b881b15b6 0x2ba422788190962 0x23bc40984e5102e)) (q (w 0x10fa227c63509be 0x12bc47944838766 0x1c0621584b10952 0x10ac3808af5155d) (w 0x1d32381c8ef089e 0x26241c7897d07d6 0x186c1698cec8e47 0x16b43818b8f05ea))))))) (q (q (q (q (q (q (w 0x25f41f18a550b3e 0x260c258842b095e 0x2f92404c8ef089e 0x18d415485e7125e) (w 0x1e443f683151036 0x205452a880905ea 0x20644be859f07c6 0x12c425984af1306)) (q (w 0x23bc227842b0932 0x1372404c7031026 0x276c2a98b5d17ba 0x20ee21584df12c6) (w 0x6643068abf1749 0x174c057803d1532 0xdf456c8a15081a 0x15542a98b5d1076))) (q (q (w 0x10ac26f872313b6 0x222c381898511de 0x1c0e227880912c6 0x74441dc8e70345) (w 0x6642c182d30b42 0x23f448483cf0b96 0x124409181210016 0x14445748b5d092e)) (q (w 0x202444589630e06 0x261426f88ef171e 0xb4e272844f0856 0x2352227cb1b0015) (w 0x2ea40e48eff015e 0x2c342898853154e 0x12c42578983160a 0xe542078059089e)))) (q (q (q (w 0xb4c4c284df113a 0x139224bc4e511de 0x2c722c1c4970856 0x3a9c2e245cb8c1a) (w 0x1ccc45a890d048a 0x104c16986350e6a 0x183440c4703892e 0x3b2c38185dd0bce)) (q (w 0x25dc5b580750f6e 0x172c28585130af2 0x28ac778844f0882 0xe5440b881b1306) (w 0xb4c2c1898509be 0x125c272841f085a 0x15e626f863b11de 0x3bc42e58ad50a25))) (q (q (w 0x160c16984df1306 0x15e424b84e5083e 0x6543f642d391de 0xf8c59085d2892f) (w 0x22745d48ef71382 0x160e16987ca8af3 0x15e44be85890c41 0xc2430187431172)) (q (w 0x12cc25484af0f22 0xb4c31a89630932 0x179c2c184e511de 0x10222e5c5131032) (w 0x245442483c10702 0x205c2f384e509be 0x2c746e688130a1a 0x139447784df0b96))))) (q (q (q (q (w 0x172e28988151032 0x20fc28d8afd17c9 0x1c8439288350e5a 0x204c299850d0b7e) (w 0x10ac40b8b1d0b16 0x205428985cb0826 0x160c27288ef0c6a 0x260a2e5c8190bce)) (q (w 0x167c4c147038792 0x12bc381889d12fa 0x1a94227472592c6 0x1cce44e83cf0e06) (w 0x15d43a2825b04a5 0x63c03883f10b12 0x233c0b98a650fda 0xe0447a81a50a0a))) (q (q (w 0x210c3a088350812 0x103404b85a7107a 0x23d40d787b709be 0x1d041c088351306) (w 0x1c0c42187910812 0x23bc26f84990966 0x144428084e50b06 0x1c9440b87331026)) (q (w 0x179c27288ef09be 0x169e40d85cb1032 0x1fb2381c98311dd 0x25c0ca876d12a2) (w 0x18d400f844f024e 0x125458d858305a6 0x23bc26f84e5072a 0x14c4523444f82e6)))) (q (q (q (w 0x2e5425b852d0f22 0xe542c186350016 0x1c0c47784e51636 0x113c28144b789be) (w 0x1d0425b83cf12ee 0x177439a872d0d9a 0x2c74515850b0882 0x139440c88ef09be)) (q (w 0x1e42227c703102e 0x160c1848305092e 0xbac2028ca8892f 0x1c7c22580fd091e) (w 0x12de26f8995083e 0x12dc0058c39174d 0x10ac26f87bb132a 0x171412d8ecb0f6e))) (q (q (w 0x1d2c3a486b7121a 0x137c28184970c02 0x1c0c2c188ef0c6a 0x107c22788130a66) (w 0x179c2e58413085a 0x10ac40b88191036 0x1832227c4e50b4e 0x23bc25884e51de2)) (q (w 0x6bc7658990896f 0x14c45838c770f6e 0x205c2c184e509be 0x23bc25886111026) (w 0x123c1c084050802 0x265425b860d08c6 0x28344b18413085a 0x23bc26f844f0962)))))) (q (q (q (q (q (w 0x15e458e444f89ca 0xb2433544b78a26 0x9f414186d90346 0xdbc1d087ed071a) (w 0x7c4129825b0b8a 0xf042b585710b1e 0x6cc1c087b70812 0x285c0d581a5035e)) (q (w 0x20d4389890d0a36 0x1d2c3a087490d9a 0x1c0440b89530a66 0x125c25b88130a1a) (w 0x141424c84a902e6 0xb4c31a84df0a02 0x13941f988ef1926 0x206440a844f0b06))) (q (q (w 0x1eda169c8ef141a 0x6940d7872112ca 0x101450b8707106a 0x104c2c186350702) (w 0x139421588170a66 0x110448e82e8880b 0x101424a848f01fa 0x137c30b87dd056e)) (q (w 0x260c44d84970b06 0x101627288ef083e 0x1d0441a8833142d 0x28dc2f284630c02) (w 0x265431a84df080a 0x107c4c1889b092e 0x14cc40a850d089e 0x144c4778b1d1026)))) (q (q (q (w 0xb4c21588171032 0x107c4c18af709ca 0x139447782d3084a 0xb4e2278bad089e) (w 0x2702202c6a51e0d 0x10ac391889d07c2 0x139447782d309be 0x2c744b98812889f)) (q (w 0x2054289844f102e 0x228440d88190996 0xb4c47784e515d2 0xfac44e897c889f) (w 0x250479744b787c2 0x187c3ac856b8d6e 0x125c4be80fd0b12 0x1184514840512f2))) (q (q (w 0x10ac25b837f1306 0x23bc265863509be 0x228440d85e70b06 0x1016272881905a6) (w 0x1d2c18486b71a7d 0x126425988430f22 0x24ea25bc58311de 0x1adc39682e914e2)) (q (w 0x125c300874b0e82 0x1f7415b84b70a0e 0x137c1be83eb133a 0x179c2c188ef0c6a) (w 0x139416988a11036 0x12de40b88130a66 0x125c300856b0e95 0x160c31a84df1452))))) (q (q (q (q (w 0xdfc230897901fa 0x204c2888533096e 0x206c2f384df0e66 0x205c40c82d31142) (w 0x1394574844f080a 0x34a42d8449791de 0xc2418287910fda 0x250225bc58309be)) (q (w 0x1f7425b8601108a 0x204c2888aa50a66 0x123c51580fd0802 0x262c230846d10fe) (w 0x13f427c842d132a 0x101440b8497083e 0x228440d85e7089e 0xb4c31a84df15d2))) (q (q (w 0x20642c184e511de 0xe3e1c788a08803 0x23bc20084b11c6d 0x33dc30642d385a6) (w 0x10160d5819a8803 0x31e2227c5471579 0x151c294849783c6 0x83c5b644b79a7a)) (q (w 0x13961d5848e89bf 0x1f1227ec2d30cc1 0x18f4416456b92da 0x18fc41545798c86) (w 0x5e43b545838c7a 0x1fc3bc45a782fe 0x1fec16989070b63 0x187e03f87828b97)))) (q (q (q (w 0x1e2a31ac1790f4d 0x1e12330c7a102ea 0x224c69b46a582fa 0xb4c69a808b122e) (w 0x1de40fd86988db3 0xb4c0d7866c8d33 0x1c0e1f287628cdb 0xdca383c18f1b89)) (q (w 0x15e441747139326 0x1a960bc86a48af3 0x1b5e1a883550dad 0x1c7e21c81930a0d) (w 0x1c8e40c86450fd9 0x1cb646b8d630fe5 0x1cce194825b169d 0xda239ac30d0c9d))) (q (q (w 0x224c195474384ce 0x200c32188008657 0x209c32188248e8b 0x206432188168e93) (w 0x1db65a5836e8ec7 0x1fda330c6a50cc1 0x15e2352c7b102f2 0x19043f645798b06)) (q (w 0x6bc3b748099036 0x19b43e2482f8ef6 0xe62419cbff0fde 0x72c5b24399823e) (w 0x1a4036821a906b 0x20f60df8e308437 0x212623084671409 0x1f4243fcbed0485)))))))))) (q (q (q (q (q (q (w 0x314246ac81f035e 0x200a424ca051092 0x306450348d792c2 0xb4c0b548ed85f2) (w 0x5be169816e82d7 0x5c20b6c2d302d9 0xb4c23e417185a6 0x11fe169847e88fb)) (q (w 0xfea23dc2d308f5 0xb4c1fc43fb85a6 0xffe16983fe87f3 0x241a34fc2d30d3d) (w 0xb4c47b48ef85a6 0x23de1698a3291eb 0x277247ec2d31375 0xb4c4fd490185a6))) (q (q (w 0x211e1698846920f 0x1a0a3a7c2d30e9d 0xb4c3b0468385a6 0x245616989f08ec3) (w 0x18da433c2d310cd 0xb4c549463785a6 0x247616989f8922f 0x1ea490c2d31489)) (q (w 0xb4c1eb407b85a6 0x24be1698bb887af 0x21324a8c2d314d1 0xb4c565484d85a6) (w 0x2146169885092a7 0x34da3afc2d30ebd 0xb4c6a4496185a6 0x25b61698d1e92cb)))) (q (q (q (w 0x2b7a3b2c2d30ec9 0xb4c3b3497385a6 0x21ee169887a8ecf 0x36ba4bbc2d31b7d) (w 0xb4c3ad497985a6 0x2576169895c8eb7 0x2eda4c2c2d31b31 0xb4c459498b85a6)) (q (w 0x224616988909167 0x38824c8c2d31669 0xb4c728499385a6 0x26ee16989c4933b) (w 0x369a4e0c2d31bc1 0xb4c44049c585a6 0x27761698ef49103 0x21a24f8c2d31e11))) (q (q (w 0xb4c33e486985a6 0x27e61698c7e8cfb 0x38424fdc2d31e2d 0xb4c2674a0785a6) (w 0x248e1698922899f 0x3b8a50cc2d31cad 0xb4c00d4a3385a6 0x242e169890a8037)) (q (w 0x38fa455c2d31155 0xb4c3de4a4585a6 0x1ef66988d0485a7 0x15a523ce2d0c19) (w 0x291c0dd861103d6 0x294600f8d12948f 0x174c50483e31495 0x181c4c34a558856))))) (q (q (q (q (w 0x299612a87b694c3 0x1f0a533c6f108f9 0xa4681496592ca 0x29c60bd877294d3) (w 0x74a53bccfb1e21 0xb546574a7b8042 0x2a0e560860d141e 0x2a4e209807517dd)) (q (w 0xf9c54cc9870c21 0x2abe2a38c4b0baa 0x9541148b891a85 0x31e455781d30042) (w 0x2e2410e4abd939a 0x2af402b82530452 0x183255ec9cd18f2 0x289a55fcb7709fe))) (q (q (w 0x18322e3c4310b8e 0xb6455f8acb89ea 0x27341b9818f06be 0x74a55fcabd0422) (w 0x94c12a80211dda 0x95255fcaaf157e 0x1744095c2530256 0x2af455f85a10412)) (q (w 0x2fbc4034aaf955e 0x39cc3e54abd9026 0x140255fc813100e 0x3bb47424ad99c6e) (w 0xf042d08bb495bf 0x1ca44b7881503e2 0x1e443ee86d90296 0x1fec5f68c7d0f4e)))) (q (q (q (w 0x2b7c4038eed0346 0x241638ca48db3 0x2abc4ab8d0b013a 0x1edc14581a30682) (w 0x6540c781730db2 0x186a36cceed032e 0x18ec1bf85d30b3e 0x183456584bb09fe)) (q (w 0x27341458b8105b2 0x11ac4b186d892df 0x2a0c306896f0bf2 0x63c4e689451582) (w 0x146c14589d48db3 0x186a4b7c813141e 0x25bc2a3863b16e2 0x13fc27a847b0bb6))) (q (q (w 0xbcc0d286d90932 0x233415487cb128a 0x1ac437787050af6 0x334408286750cee) (w 0x11cc4e687a70f22 0x5cc0c781951a6a 0x1c0c26e46d98fba 0xa2c5ee84e7189a)) (q (w 0x288a381c9cd12c6 0x2a0c16c870319de 0x2b0c7768ac10c1a 0x25ca381c4b1139a) (w 0x1c0c3e5896f9b56 0x201c3c887dd0296 0x6540c786d90f4e 0x1c0e2588ac08db3)))))) (q (q (q (q (w 0x1b644eaceed1711 0x2a0e5f788128db3 0x205a34fc69f0485 0xd14557c81b0c7e) (w 0x1fc42e4adf8db2 0x5ba57bc77915eb 0x296433a4afd80fe 0x17f62fe8d4494b3)) (q (w 0x151c30c8497182d 0x295e2188a56892f 0x9d2583c25b04e9 0x2c1a586c25b04d2) (w 0x2bf2583c36d1aae 0x31943064b1b81fa 0x94c6588c089643 0xbda41ac27f106a))) (q (q (w 0x1cac0d284291636 0x1a8e0458bf10d46 0x3462395cdb30a0d 0x48c47c42c18582) (w 0x13ac0928b4891f3 0x18342a98aea9637 0x22c6a24aeb8c22 0x124416a8cee966b)) (q (w 0x9f46724b4985ea 0x2e1e46c8d4496cb 0x5b25c7cbbb0abd 0x1f434f4b918296) (w 0x2e9e6328d84974b 0x2eae00280090251 0x1b4622c80cf0da1 0x2e2a5d6c1d90481)))) (q (q (q (w 0x5146804b8b8b56 0x70c2a58a96975f 0x28b411789d0952f 0x2ee62d08c4a976f) (w 0x150a5ddc4eb1de5 0x10a4341454383c2 0x16125ecc1711783 0x1b343414bdd87ce)) (q (w 0x30160fd891c9803 0x64c606c9d30a11 0x277e1ef89de981f 0x2172608c1c710bd) (w 0x37419e48d991b2 0x5ec3c54c178586 0xb0c60b82f49833 0xb646214c178c72))) (q (w 0x71c5514c1d9882 0x1fda610c2f705ea 0x18645a64c298bce 0x30ae0e4852e969b) (w 0x171a5dbc42b176d 0x312c2e885d30a22 0x2e3c4e90c72 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(13,1117014766332076160),(22,673463562581079987266189926414),(31,74962256293718160636829871),(40,6494024117452704669832),(43,96768768655499),(61,12322888955985366491143),(79,113261375783055),(80,136903627759817),(83,837770148085899436),(105,127242468005662085500534803),(106,65289816489413132611166344),(119,534854781217969166509856063622),(121,7969808679346547925142),(125,172634801659954),(139,118477903405421912725274630),(149,8597218666330316988586),(150,132504104591520),(151,614088989837314325567086264472),(152,13577920662914649129008),(176,995414275643351176),(181,157232310468630),(182,157232310468622),(183,157232310435854),(184,157231907782670),(195,106114617417881),(197,106114214764689),(205,222104838832168),(212,31131758528153741401669642),(213,13208413748962376736809),(218,14462490573459618586630),(222,788223404620783751),(231,69823804979453883109982342),(269,8633859946850014077069),(280,7674638263315078430856),(292,139103724642487),(303,118210050842771),(304,14905478146905801613352),(311,132504104468526),(314,127005875372078),(316,33851841631294956146851856),(329,1121528812594897041),(335,4868293345967603203088656224075916),(336,1040437629345521839),(337,1080969475564880016),(338,1053968769527603264),(341,17833685210871661313736710),(346,11437247068317056942099),(352,118209782390931),(361,86446682307337513307734038),(368,1378133375638200343),(391,1824019977129828369),(395,594281947880267333963476230187),(396,623996742093032377854448730280),(398,36269877760486248263516184),(405,1292565532004139034),(443,222656742391880),(455,1139532216189706439),(457,1035928531555983534),(460,8523395679932774555783),(472,106115422871712),(473,16711819465),(491,1504253408134668358),(493,106114416181405),(500,435806883542358030672054009992),(502,9187564022332707479729),(508,1504246261309063238),(509,1504246261309063182),(510,8633913992795529773222),(511,1504245711217672206),(512,76171514195260714602135752),(514,1000363755068018761908720402476),(525,1058442681200550027),(526,8634116664125348569263),(529,116562259992721),(532,3547423),(541,999917878961766557),(545,3210107309380807507974),(551,75264524642109967430238414),(573,1540279456911474710),(574,1540279456911376406),(575,1540278906820018198),(576,977399330801049742),(577,9187559527530716823696),(587,76171588022775454071480489),(594,8892123369431062618246),(595,8855437070510163378320),(598,999917329071677587),(603,623997044324487282064853745838),(611,136903761952921),(614,5111781311226084345920785615224988),(615,1288061930967343126),(616,418880949934686236),(618,25994783138088232987738118),(623,69520134529876093897367686),(624,38689574294818503111663663),(625,3247018808625516978190),(626,8191327264458147504329),(638,3383424),(658,15235342503),(661,8191322757556629323921),(670,106114483224721),(671,37783396483989687744757812),(673,36271648864101102483046444),(674,297139463225581012236298698758),(676,1135039612953878729),(693,9150449851754151936057),(699,8855473062466562695215),(700,138555110064257),(701,172627285393437),(705,136355549028477),(716,33853944816841031007174696),(723,85771571175457),(728,9664323599),(739,9187564045975697481904),(741,927820696665718806),(752,61484056360821860128728594972676866118),(759,112443752373287389384572978),(766,827011049595584393299989028878),(771,626473226929692370600772370637),(775,136904768684149),(783,1134986279256711183),(794,10469515297),(795,3473536),(804,213856219643910),(805,69521425946094037854437510),(806,216055242899462),(807,213308745809960),(808,222652312666118),(809,224851335921670),(810,224853617901608),(811,229255959691314),(812,3449143),(813,9334917291942096339088),(814,3514655),(815,3547451),(816,105563586494497),(817,102266863739049),(818,3481873),(819,680113917779107872),(820,837748699420811279),(821,216057524879400),(822,4722830383870988599310),(823,3449113),(824,3416349),(825,3383583),(829,1360184405452513294),(830,702631914573660174),(831,218256548134952),(832,220455571390504),(833,3539072),(834,7504798598752546588746912274677800),(835,3186983),(836,16980361403),(837,3186987),(839,162179173138438),(840,218258695880776),(841,32038452888361113923944458),(843,164382626119752),(844,356565420888376239187032399904),(846,2941231),(847,1771099123350495215630),(849,30408686831815101908129636793345900561),(850,1135012669683630113),(852,3186995),(855,3383607),(856,3416379),(859,3547447),(861,3947868971642804027406),(862,173180866805810),(865,13208332681418425950255),(866,136355079839911),(869,1139543212648267957),(870,3547457),(871,3318099),(872,28110587807869520008265734),(873,1441220604597829680),(874,891425031574052344718489616454),(875,106114617442461),(876,136905372475553),(879,3383631),(881,3481935),(882,3514703),(884,3187027),(885,1288077325875019802),(887,3449175),(888,3514711),(890,1044962122311065775),(891,549710062648836114465542234251),(892,576509136654090295),(893,1126029664449683595),(896,9335137995265630986447),(897,136905372786903),(898,3449191),(899,1121518366966161565),(905,1121515067424448672),(906,3416427),(907,3481963),(910,492749472607348385689250130003689879191592),(911,999917878022185105),(913,16644571265),(914,74962293205217409976893647),(915,35062464555869065940647974),(916,391845605993062425),(917,8892330564155275083936),(918,136355549544577),(919,3984978645767281827866),(920,3449203),(921,11585343440663269818383),(922,14315218372491477352488),(925,205060126621702),(927,1824024375511933004),(929,11806492730053185962031),(930,1117024662808698958),(931,623996742093032377856596467912),(932,1117024664687747178),(934,623996742093032377856596476104),(935,68727597858924),(937,940872213068905544127873450024),(938,126455515504777),(941,70373106647072),(942,9298244509318241452204),(943,576529479565672540),(944,3440768),(945,16644964481),(946,70372704010266),(947,544971292731113504),(950,792356585258758943291015036960),(985,819750799357165583),(986,14832836817),(988,999917878962036893),(989,623994324020014200917109104779),(990,842273747377684630),(991,4787230567801684267853193982386351),(992,842273745901011078),(996,117659959230487),(1013,8486466157489234174016),(1028,16913006721),(1047,8486322008206566809616),(1048,8634076139426289926282),(1049,569514684835354529665783291946),(1050,69823362217046124644319377),(1051,2629919),(1052,842269348726947979),(1053,100616858042534),(1054,1121523314097250473),(1055,3449209),(1056,3088705),(1057,13872496542763753201752),(1058,3088695),(1059,576527280542253112),(1060,69521425977624183921295560),(1061,3481959),(1062,576519583088295974),(1063,1035907085977903119),(1064,544999334170386520),(1065,9150666051479267770566),(1066,139104932790485),(1067,999913480177057945),(1068,8191331766408306016398),(1069,102261762416683),(1070,100949475365900790123339790),(1071,1058448728514674830),(1072,11142297321521979711530),(1073,100617059221639),(1074,100617059246215),(1075,3506304),(1076,1734183115005916004366),(1077,85772108693537),(1078,12282380311),(1079,819734300642893839),(1080,8855198355534348337206),(1081,3947868970543292301326),(1082,113812808974422),(1083,999912930018467982),(1084,11437526296992653131814),(1085,4612194984014454849553),(1086,9224457533569333829771),(1087,11142761241211866308650),(1088,1771099123350495248398),(1089,1139543212648243401),(1090,1040449725315334286),(1091,1121528812796190873),(1092,16712007833),(1093,132505648357536),(1094,132504104542368),(1095,1085489570484134048),(1096,255041945181199821217651351566),(1097,2580767),(1098,102814874558598),(1099,9298028310144358809756),(1100,3099395317540793450536),(1101,139102718124192),(1102,1040449725382910154),(1103,139102113759385),(1104,16980353224),(1105,3481903),(1106,116562259992776),(1107,4612231002365173891104),(1108,1292563883072208918),(1109,3247018808625516986390),(1110,2547999),(1111,12953321521),(1112,98967926169768),(1113,4722830383871055749134),(1114,3547439),(1115,1396148323769171990),(1116,3416445),(1117,136905573982361),(1118,932347939015483531),(1119,869293696008708268),(1120,106114953126063),(1121,9298028306845622304814),(1122,213310893555784),(1123,2048215),(1124,842269349062525062),(1125,83571004416057),(1126,172627285434394),(1127,2048207),(1128,139104395960529),(1129,1139547611097448664),(1130,8855473083357954695207),(1131,1135043459364593742),(1132,86744596985428897320542222),(1133,2951834874649145196561),(1134,139101174399144),(1135,16711688345),(1136,1135039057694302232),(1137,67103057766500568564629638),(1138,7822356349788219818144),(1139,12282405030),(1140,9187451394953929654320),(1141,113813212414112),(1142,7932924208295196278922),(1143,70370891841550),(1144,1040432130981970062),(1145,76473708761179823500034248),(1146,1771099121151471960078),(1147,68723839205408),(1148,8191327264458348617875),(1149,1085481871218122919),(1150,68727597629496),(1151,134702658117778),(1152,1288061931168702486),(1153,1035913683047768091),(1154,1035930179346415643),(1155,576491542320398358),(1156,999913480378474635),(1157,70730646814491215011512358),(1158,3481969),(1159,4169319985712998858769),(1160,137454725709997),(1161,1135039063399211180),(1162,3408000),(1163,100957481266335730660638790),(1164,8634076139426088599690),(1165,208915598876764),(1166,576493191252230170),(1167,126456051392551),(1168,70370891874326),(1169,576527279736946744),(1170,1400689857218936864),(1171,995412079573213371),(1172,1918659564040838266886),(1173,32340684347767820887670790),(1174,3416435),(1175,562985691509047338),(1176,11142315338119445266446),(1177,999920078052557007),(1178,9150639008432972570679),(1179,69521425950597084236365958),(1180,8191291231260732743815),(1181,1666400589724663858),(1182,8633913992245169733770),(1183,1139548160517701813),(1184,1396148323836420118),(1185,1116976274834137143),(1186,138550948733084),(1187,9150639005139001606187),(1188,132505379938511),(1189,9335178537559157080276),(1190,1126029114626760843),(1191,1126029114626662539),(1192,563012083009781840),(1193,70376529608786),(1194,1139543212648317098),(1195,11745468558),(1196,96218677321870),(1197,1139548161054572653),(1198,70372704010282),(1199,1612416766616289350),(1200,1288115259294613518),(1201,132505916866767),(1202,4665414777546231610184400822984736),(1203,1080959577744744497),(1204,1080969473349263407),(1205,1711436585461702748),(1206,8389599324),(1207,265742616530993177),(1208,9335137998015013798062),(1209,1288061932712206361),(1210,13577366650333239574576),(1211,576519580135342127),(1212,563012080190742560),(1213,8855301946026721869968),(1214,9150670557827942711496),(1215,134704738697416),(1216,134704738697353),(1217,14564384972),(1218,265735469504053262),(1219,16711885004),(1220,614091105900292574227858055366),(1221,576487143736950822),(1222,113643749973274491781316633),(1223,14832787602),(1224,70372703944730),(1225,576504185160384529),(1226,14228791503),(1227,1914056233065988110),(1228,138554573168849),(1229,76473708761179823164465352),(1230,238046415110158),(1231,8855306449626147848336),(1232,1085468127255675049),(1233,16174973137),(1234,14564352146),(1235,122060287877280),(1236,69521425946094034700296326),(1237,12953428128),(1238,122060556279968),(1239,1139543212648243404),(1240,954875282531164297),(1241,977398780709625990),(1242,1288077324331466777),(1243,100617461899411),(1244,999920077314203793),(1245,2066283061724913541134),(1246,127007620407462),(1247,157783878352922),(1248,62126769430560),(1249,1121518367436062870),(1250,70372704051226),(1251,1441220604597829664),(1252,8855437073259412701341),(1253,1135037413930541228),(1254,139104932995265),(1255,13356005721448725102666),(1256,1121528813870252208),(1257,14564294809),(1258,136905372475579),(1259,132505110650929),(1260,7626978365443625745080110658355225),(1261,9298244509318241820880),(1262,4722911480553876947000),(1263,114912589373578),(1264,1040449725517127830),(1265,67103057766500568564818064),(1266,999913480378343563),(1267,9335178530411660304589),(1268,3209985700644520198170),(1269,1085494518957400233),(1270,106114214789265),(1271,1035925232752582790),(1272,4722875446807444709393),(1273,972865490711117847),(1274,1855553423610380396),(1275,139102114029721),(1276,12618608822715979259926),(1277,1288115259294613526),(1278,13577744960948678787176),(1279,1139548710609158337),(1280,999913480378728583),(1281,1950088878576943126),(1282,69521425955105635693084872),(1283,1288108661419540502),(1284,69521425946094587946287304),(1285,16712106199),(1286,136903963369680),(1287,1035928531555958952),(1288,1896143543140630598),(1289,8634076139976448901318),(1290,130307027828941),(1291,13208413754460270772294),(1292,62266542601580736218923030),(1293,136904701575337),(1294,8560329705974331457736),(1295,1121530463808970968),(1296,1080992019110232231),(1297,9187514494833246453960),(1298,1396163716999209010),(1299,9224435015574619799756),(1300,122060086575264),(1301,1040450275608510671),(1302,1121528814205984976),(1303,1288072926284955665),(1304,12282380423),(1305,1288142746280001558),(1306,76171219020329538498928782),(1307,76473782561672416254984396),(1308,9150666051479267770439),(1309,1085489570752209041),(1310,122059549286545),(1311,70729798237272470224715911),(1312,927825091357057057),(1313,916151798998420677817390448690),(1314,1288072927291637782),(1315,9187451426843928133771),(1316,569519521350406864456052703371),(1317,4746653366775841286068112920764616),(1318,579425459811504063240736440520),(1319,76171551088751611135893706),(1320,824254950485975175),(1321,792727003308638254),(1322,596757829582502938993405526192),(1323,1139547611097522381),(1324,157787704016978),(1325,76473782548158868056817868),(1326,576504185160417297),(1327,1288077323928805393),(1328,76473782584190963208102096),(1329,8855306445777454497936),(1330,96768432914478),(1331,1932092624492609558),(1332,13356163207),(1333,1085489570752233625),(1334,76473782584188214428926152),(1335,75264524642109967228846280),(1336,864770297587572761),(1337,14020647011082321240156),(1338,13208350699117685170255),(1339,1035934029449642152),(1340,9224435015574619922637),(1341,1035927981128999055),(1342,37480832969660159670714408),(1343,9335178537559157080281),(1344,113652604392412726822567977),(1345,12323460916986400858126),(1346,999917878962192582),(1347,203424885801010),(1348,15772401851),(1349,132506990485703),(1350,132506990485680),(1351,8191327264457341984921),(1352,132504104468625),(1353,12323366372182095224911),(1354,837770148085899433),(1355,72846303851798961763590289),(1356,16712007884),(1357,9150666051479267508390),(1358,626468388938756412872705859722),(1359,9224214310052061986962),(1360,15200693613226860347424),(1361,842273747645841542),(1362,76171182131347189529133243),(1363,132505916858528),(1364,122060220801225),(1365,1040453574210543817),(1366,203426094538802),(1367,16913399937),(1368,8560329705972183711912),(1369,127005875159175),(1370,9187519002281500024982),(1371,188022327394323),(1372,9187564032779745624237),(1373,136903762043084),(1374,12323460986805389221902),(1375,108207347321653600325328943),(1376,136905372786904),(1377,136905372664009),(1378,1085496718383546573),(1379,623997044287575755326783643816),(1380,139104932921525),(1381,136905574047905),(1382,13208918154320001294415),(1383,1612416766616059942),(1384,108208048433055081739894822),(1385,2007261),(1386,16980467934),(1387,136905372663977),(1388,136904097595600),(1389,76171514195260714266558664),(1390,977398780709626007),(1391,1121502422638010497),(1392,9298280541963551113388),(1393,1044962122311327951),(1394,69521425959608685430431946),(1395,1288129554824822810),(1396,14430101705),(1397,1121528812863643852),(1398,9187564044322335940742),(1399,1139547611365736648),(1400,1085496716772614289),(1401,1139547060938899656),(1402,12322934004626561294353),(1403,12323073621713641726031),(1404,139101174333608),(1405,16980123816),(1406,1288072926284922897),(1407,1288077325875019790),(1408,1612398074985767010),(1409,819750800968704143),(1410,121510599155912),(1411,96722588789161495926153248),(1412,9298244509318241714379),(1413,9187564043225576104141),(1414,1040432126820229137),(1415,71032878404550149388493005),(1416,132505111232685),(1417,132505111371949),(1418,121510196502728),(1419,13355924648406880313355),(1420,8523373161384344993938),(1421,972895730905047175),(1422,9150666051479267893455),(1423,9335178537559492624589),(1424,1121515066753458342),(1425,130306356682952),(1426,111225898316026437949849648),(1427,74962256293718160435437736),(1428,15975704559003095130154),(1429,9335137990867584409801),(1430,139104932790453),(1431,134705007132872),(1432,1139547610493059240),(1433,1139547609822265504),(1434,1504246261309030447),(1435,8892375600151817486536),(1436,1121528813870399686),(1437,136903761993935),(1438,138555177017560),(1439,138554908549300),(1440,138555177107636),(1441,972877036053012630),(1442,116008611299462),(1443,116009685147786),(1444,76171366540235634648735894),(1445,1116992773347090489),(1446,1058448728716075162),(1447,96768767647759),(1448,968387729405624455),(1449,1116992771535577142),(1450,224854087524358),(1451,11806479223652350337056),(1452,1747432393037717551),(1453,14832697501),(1454,999917878492332189),(1455,11806492703664101392409),(1456,1819489987075645487),(1457,1126002723327918234),(1458,1058452027049615526),(1459,1085463728873414798),(1460,1085463729074946190),(1461,8191286724913870004363),(1462,8486322025257252274310),(1463,113643749955257344492838937),(1464,1121528814138884313),(1465,1085463728604979342),(1466,1044962122311000233),(1467,8892389111500186714283),(1468,8670987650768647307402),(1469,999920077448151185),(1470,113809990819985),(1471,12953387165),(1472,136905372541104),(1473,932325396946477190),(1474,1040428282691272873),(1475,1292577078822617102),(1476,12953542824),(1477,139104395853997),(1478,128658364219558),(1479,72544146395566073649102998),(1480,1288061931168702478),(1481,15975704609030874193934),(1482,8191327264457341853834),(1483,9335169526511208620205),(1484,1135012671227568284),(1485,98416425255046),(1486,9224214310052397531275),(1487,127005875363990),(1488,132505178595344),(1489,1396148323836420134),(1490,1771099123350495215633),(1491,9187564043223428407462),(1492,1040455773166624934),(1493,117657945956491),(1494,11142090152090762821673),(1495,75564763632450092364177435),(1496,8855274904080005603375),(1497,11806479192864816627729),(1498,1062978720112394410),(1499,1121528813870244013),(1500,9187564045425672847533),(1501,1040450275608486038),(1502,94912114086817258168262703),(1503,9298285045013624406186),(1504,2351232),(1505,127008760782983),(1506,4726370957172189611122971573862534),(1507,1121528813870399654),(1508,121510062317725),(1509,8191349783005838442653),(1510,999917878760824992),(1511,1130528314731618442),(1512,8191331764209014341792),(1513,9335174019664603373728),(1514,15704318051),(1515,1049465171377447046),(1516,70370489188366),(1517,12483715218),(1518,9224430497679931949226),(1519,1035947225669755014),(1520,15717511525130361974661126),(1521,16980467919),(1522,1666395640982986802),(1523,1121528814205788361),(1524,1126029114627170474),(1525,510087516549359991988106297370),(1526,113259361722383),(1527,12322888959833724805134),(1528,111225898279992691517685777),(1529,576504186167099414),(1530,927843788289327131),(1531,1080966175620202523),(1532,9224457533572756381866),(1533,13577366650333306880080),(1534,7600923311624432263215),(1535,927847080649941007),(1536,2629760),(1537,164378196393990),(1538,4722848400468722704410),(1539,1126002723126616218),(1540,8523413693231168536710),(1541,1139539913509036205),(1542,990906280922316953),(1543,990906280922259601),(1544,8670811988390866698375),(1545,76473745672676868380369041),(1546,134704335896755),(1547,1004405533523132563),(1548,864774695634083857),(1549,8670987641421523443850),(1550,1135044011403034791),(1551,9187577554024525258919),(1552,842273747377504394),(1553,9298158931028374454428),(1554,1035927977034801206),(1555,106115422888111),(1556,1135012667334762560),(1557,1040455772025577647),(1559,1135029165378240668),(1560,9150548933144977547322),(1561,1040455770549117063),(1562,6494042137350181625991),(1563,14228791441),(1564,96768768532615),(1565,127005875372207),(1566,100617126535334),(1567,9224457533572756398253),(1568,1121530463741853863),(1569,9298280541413661114535),(1572,13577348635934797389872),(1573,1121528814205984944),(1575,134704336085199),(1576,569519521424225368697598492872),(1577,13355929156955920621615),(1578,1121523315976298665),(1579,113813010899089),(1580,5091464235976343886985853390094470),(1582,1117024664621293736),(1583,106114617516192),(1584,1612347497450889254),(1585,1080981022584717456),(1587,75263823598275122662138006),(1588,70428415494743934782554318),(1589,16443400338),(1590,102266863780006),(1592,1085489569477165209),(1593,132505177284623),(1594,138000991682726),(1595,128104850071694),(1596,9298280541963685331113),(1597,1121518367436062921),(1600,1085473625149415592),(1601,132504104632497),(1602,1121515068162900149),(1603,106114953126033),(1604,8191345279956504141984),(1605,999917328736551072),(1606,900812294585450633),(1607,927841582420713487),(1608,83568722632727),(1610,14832787611),(1611,106114214731921),(1612,1441220604597764128),(1613,1085496714558021774),(1614,139103993151661),(1615,128106460790951),(1616,8744810635517526139046),(1617,16712106188),(1619,13208337187767973437478),(1621,114912791191690),(1622,9298244509314483322985),(1623,8486340044054479618216),(1625,9298194954321929101383),(1626,12282405014),(1627,74962293209700666021634215),(1629,9187577558970112794791),(1630,569519521350402341061121892486),(1631,12483748006),(1632,102266863689894),(1633,9298276032309361516649),(1636,127006076756137),(1637,75566571647587284057178284),(1638,138554170392762),(1639,16912425077),(1641,16712007861),(1642,824250001408475270),(1643,1121523862846480534),(1644,76171551088751611135533226),(1645,9150639029324163661929),(1646,1135024761962668118),(1647,10470252679),(1648,85772310077578),(1649,7600851288121161212048),(1650,1058442681200779430),(1651,130302598029450),(1652,118209782366361),(1653,15772344507),(1654,842273747646120104),(1655,138554908500148),(1657,594278322209932973645489553552),(1658,13208413754460539248710),(1660,7626800101776549144912080545464376),(1661,8486371571451095793832),(1662,10201727009),(1663,15052944032347686764569),(1664,75564763632450092364177562),(1667,842273747176317063),(1668,1062978719843836074),(1669,12282093703),(1670,9187455947484374909062),(1671,1121515614361501830),(1672,9298262511619103187123),(1674,96218878623883),(1675,16322417233370934451429382),(1677,127005875388591),(1678,1040434330542112918),(1680,1135044011469734057),(1681,1040437628540108969),(1682,138555177099433),(1683,8154433755417255608473),(1684,999917877485445273),(1685,8671010152272834715817),(1686,62476251402708055010567876863376916520),(1687,12953452697),(1688,100617059377302),(1689,102266863665299),(1690,10469466139),(1692,15385638485552437542959),(1693,15435915363),(1694,75264524642109965081100456),(1696,8633913996085943459883),(1697,70729023428980979902242951),(1698,1504246261309030414),(1699,963872585039691799),(1701,8633724777281158995983),(1702,9150620988537844391975),(1703,1085495067438088337),(1705,12322888959833657655343),(1706,1396163716999208998),(1707,11806492730053185888288),(1708,1441222253865263129),(1709,1819518574713471015),(1710,968358042658816138),(1711,9298280541963484004524),(1712,222654258888719),(1714,121510598779033),(1715,1035911484024561697),(1716,8744693534779314937998),(1717,708174245916458613843268861984),(1718,1711438235534565484),(1719,98967926202513),(1720,127005875183751),(1722,824257699600760999),(1723,16980074664),(1725,9224430507023834407051),(1726,1914089222441812010),(1727,8523413693231168536719),(1728,824255500577259655),(1729,213858971246598),(1730,136905574195431),(1731,16712106137),(1733,132506990280849),(1734,1085466478122492072),(1735,132503232192687),(1736,118761148645521),(1737,118761215754333),(1738,122056328028305),(1739,13577312602188029632529),(1741,999917878760439953),(1742,213858702778378),(1743,119311039062169),(1745,1121528813266370720),(1746,122060555886737),(1748,13872496542763753201720),(1749,157783878459418),(1750,16712106089),(1752,891425031574052344718489354278),(1753,1085489020795486384),(1754,1085495067438227601),(1755,767614100285683728870908674075),(1756,2029376059480614297610),(1758,2176950012070290743302),(1760,1121518366966251680),(1761,1121517817142968477),(1762,1121518366965891229),(1763,11142099159290017587238),(1764,1139543212648169648),(1765,120960172171409),(1767,132506722099376),(1768,1139532766012571808),(1769,1121528814004240556),(1770,1414189110826254383),(1771,132503232192657),(1772,9298280541413661106343),(1773,837770148085883052),(1774,9335174029561080225960),(1775,1612380482799722566),(1778,1010267275345448851108805279782),(1779,7261399777570449922909246547361830),(1780,2398310943704054120463),(1781,102266863722662),(1782,1121518367771558048),(1783,12282282007),(1784,139103053684881),(1785,9187564038278176047261),(1786,139101174235281),(1788,9150404801458388541468),(1789,11437801047356919398438),(1790,10551929466763845304337),(1791,1288129554824822798),(1792,12550733981),(1793,1950129011758071840),(1794,75564763632450092364177547),(1795,127558852329543),(1797,19646963250823611354791942),(1798,96768164479022),(1799,3288653839),(1801,1121528812326486185),(1802,12214525975),(1803,932341341543014539),(1804,14314966166514163875880),(1805,11610996782),(1806,136905372786861),(1807,11142045110595588571147),(1809,932341341542989959),(1811,702640709861343247),(1812,74962256293718160435380270),(1814,16443080872),(1815,134705812177063),(1817,136343804387383),(1818,9298262516566905512115),(1820,1121528812259319953),(1821,788225053955334286),(1822,842269349196734606),(1824,10551929466763308433433),(1825,824254950418817166),(1826,139100771745960),(1828,1080943082922696719),(1830,9150404794861318774800),(1831,134702188167317),(1833,200662080110598),(1836,15975704552955713871886),(1838,79169199677487),(1840,75566571647589483080433836),(1841,12282150951),(1842,14362787863),(1844,134702188298408),(1845,66498483964537087903039633),(1846,1139543212446957761),(1847,7969817691493806317718),(1848,9187564043226314358990),(1850,8855491110951476633678),(1851,16711876789),(1852,9150512902143969075257),(1854,128105185681579),(1855,13208350699117684908079),(1858,106115422912680),(1860,106114952986769),(1861,106113610784913),(1863,1040455771689918624),(1864,927841584635559959),(1865,8855491099955487432747),(1866,1360130521396797482),(1868,927843781712404495),(1870,106115422748817),(1872,8855364976073895190575),(1873,12081045672),(1874,72542412068313880431288347),(1876,869296994946195616),(1877,1085497266461581488),(1878,138555176657065),(1880,10201260055),(1883,708147646965437005387540938767),(1885,76171514195260712051695766),(1886,5111783786802234149630074586194070),(1890,124807053500585),(1892,131944684052497),(1895,136904768676044),(1896,1121528813870309583),(1897,16913473768),(1898,1121523864994111639),(1901,1135044011470151860),(1902,1135044010865778838),(1903,12483715207),(1904,13824811023),(1906,136903694917843),(1908,122058073079974),(1910,136905372475561),(1911,1130531611857027241),(1915,8523373161384681005198),(1917,139105067278568),(1918,9298244509318174482601),(1919,596757829619396427690647609520),(1925,76171514195260712253055156),(1926,1035937327380496551),(1933,1135044008248565920),(1934,1040455771018895529),(1935,9298240006267967332522),(1936,130304208887976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68a616c5550c15 0x52c4f44c45965a 0x13cc53049e9856e 0x298631c8ad709da) (w 0x205a623c3811669 0x1842626c7ed0c8e 0x316e2aa85cf09e6 0x1eda632c50d104d)) (q (w 0x191440c4c6f850e 0x68c4c38b2c8c8b 0x8cc2d4862d185a 0x68a616c7ed0c8a) (w 0x311249fc639127e 0x29b249fc93f09da 0x2e2c2778431086e 0x191431c8c5b127e))) (q (q (w 0x191c40b8c2d0fda 0x2dc450f44378fda 0x393c09e46458a8e 0x190421b881a927f) (w 0x394c2cd44378fda 0x29b61f083d0943f 0x18ea616c2450f6d 0x326c0d14c45886e)) (q (w 0x1fc5c38afc98b7 0x258c57488a0970f 0xe3c21b8a8498fb 0x10dc40489950a02) (w 0x1cb442a880898ff 0x31f64048c7f18fa 0x31f263fc0590015 0x2e2c14e4c938962)))) (q (q (q (w 0x326c1268b8c9937 0x16a42e985cf0a96 0xdfc1ca8ef70e4a 0x12a425788f31142) (w 0x31f4649872d0856 0x17c430447259012 0x872479c5cd1292 0x202421b89090d12)) (q (w 0x23cc4044c7d844e 0x31dc577861291e7 0xa9c212841f0496 0x89c63e88f30546) (w 0xdfa113c7231012 0x2024212841f10aa 0x1404b8cbc8547 0x1c8a10cc219043a))) (q (q (w 0xf4c50442a38546 0x175448485a90aa6 0xa8c62689d10ba6 0x10dc3928723044e) (w 0x2f8c40442279012 0x28b45874227844e 0xa8e5f3894906fe 0x17542d485531499)) (q (w 0x107e6e485d313a2 0x1402479c5c90c21 0x29244aa83d307c2 0x2f9c5168a090a22) (w 0x10dc215841f11e6 0x89c39187251012 0x13043964227989a 0x89c40484371656))))) (q (q (q (q (w 0x28b612c87b691e7 0x12ec5048a5706fd 0x1c9411388f30856 0x313439184371012) (w 0x173c2aa8c9a9493 0x10dc21085a9083e 0x1cb2526c7251012 0xf244d7837f0976)) (q (w 0x292447982271012 0x2bbc4cd8a4a95df 0x202421b872d0856 0x1cb652488f30e4a) (w 0xa04143865b0345 0x1c94262841f149a 0x261c21b88091666 0x191c40b872d044e))) (q (q (w 0x89c25d88a50fda 0x313232dc72d11e6 0x89c392c98714ae 0x89e40487230cb6) (w 0x10dc28087251011 0x1c9621682268cb7 0x174c54580af081d 0x89c3148d911142)) (q (w 0x10dc3928c451012 0x10dc3928501189a 0x229669a87dc8e5b 0x9c17b87c91156) (w 0x103c1c08bdf1e1a 0x295414c828d015e 0x185430b8701100e 0x20243968b2b0932)))) (q (q (q (w 0x5cc6268c451b4a 0x1c9421b8505031a 0x196c3914227844e 0x2cac4508725044e) (w 0x202421b8c4d0e5a 0x6bc15b8726844f 0x1c964c387228cb7 0x2d2c2b547278862)) (q (w 0x1cb626b8b1e8ad7 0x202426b87270c0d 0x1f2a303c7230e4a 0xc0c07e88ab85ea) (w 0x1b34378836708fa 0x143428c870b0e12 0xe1440a87ed0f22 0x68c11387fb05a2))) (q (q (w 0x14c40f58b8b1026 0x174c2e7817304b6 0x1c9422785a91666 0x181c30a88070a26) (w 0x10dc39184b1098a 0x1c9c24c82271012 0xd9e0be8e40844f 0x140a113c2271899)) (q (w 0x2e1a227c4db031a 0x223c6e84607820a 0x1136628844c8e13 0x181a385c08b0f6d) (w 0x234c3914725870a 0x10dc4048227189a 0x10de6c38198844f 0x1842391c4fd1541)))))) (q (q (q (q (q (w 0x1f40b647279ba6 0x1c9e5c587269013 0x1c9a479c07511dd 0x89c4774727965a) (w 0x292642a89489337 0x1c9a525cc0106d5 0x27ec3ee47279492 0x289a524cbc113f7)) (q (w 0x1d82526c57f07be 0x1fea550c5df0e62 0x13f43904aef8e4e 0x6ec61e4b8b8b8a) (w 0x28741d58526988b 0x31365ad85088a4f 0x1fa2628c19706e5 0x2fb41224c7d9cf2))) (q (q (w 0x13a43fd4c93834a 0x35fc63b85289937 0x18fc4024ca59536 0x32c61048e3a9953) (w 0x11fa65cc17d1369 0x89c433447f8de2 0x33160bc87a2997b 0x1c8a603c639180d)) (q (w 0x195c48a4cc784ce 0x334604581708caf 0x2972678c1951355 0x144460d4cf782ee) (w 0x3416113875a9a07 0x1842689c6e30c6d 0x174a56ec2f715ba 0x9943ad4d19885e)))) (q (q (q (w 0x24401780c09a3f 0xd45ad8c0e8123 0x34de05f80c107de 0x29aa69fc4d91cd5) (w 0x4e2535cc7116b6 0x18da018c031023a 0x13f44fa41398e2e 0xbaa4fac58b0c7e)) (q (w 0x29ec1294c719c1e 0x130c38f4a7b84aa 0x36946a4c8a10e3f 0x331e3238cc69aa3) (w 0x29aa4cec0751339 0xb7c6d84a6b8312 0x211e18488469ac7 0x10226b9c3c107f5))) (q (q (w 0xc5c5d84d7987c2 0x1fb26c4c245048e 0x24a26ccc22706d6 0xca4022800d03ee) (w 0x219c32e892102da 0x2762194c9150d62 0x258a4ecc6c70e82 0x2f040b64da19306)) (q (w 0x36be13b875a9b4f 0x219a6ddcdb30a09 0x36fe1c28a6794ce 0x1cd26e6c5e70ebd) (w 0xdb41b5826b04e2 0x103c1d68b048e6b 0xe2c32443ad881a 0x374e38981a29ba3))))) (q (q (q (q (w 0x26ac1134de185b2 0x283425888489bc7 0x15343084df789ce 0xdaa708c4c11c13) (w 0x5e43d64e2182f2 0x96404682a69c4b 0x89c48a4e2b80ae 0x38de31a87ec9c63)) (q (w 0x15c271dc3ad1b21 0x5e43f841398272 0x399423e4e3f8f56 0x1f9418287d69c8f) (w 0x13a42618bd09c97 0x38dc6cc4e51885a 0x39467288d909b33 0x394e12288b50d05))) (q (q (w 0x1bc47234e55834a 0x25b43fa4e5790ce 0x38dc113875b0fee 0x2df412d889f0996) (w 0x13a46d28d91098a 0xe0472b880696fb 0x6c274842d0812 0x126425984c50af2)) (q (w 0x39445be829b1b22 0x16625bec89f09d2 0x18c44e54e5187ba 0x280c34149cb8466) (w 0x395e08982ec9407 0x177a72dc2810f6d 0xadc48e4e5f8bce 0x399e1338240923b)))) (q (q (q (w 0x39ae3b483090f01 0x25cc449c8930af5 0xa1c5c24973856e 0x2bbe4d78aee9ce7) (w 0x157a492c9251281 0x3c2c305819f0772 0xa8e2cf82a29cf3 0x386273dc169064d)) (q (w 0x39ec49089071b06 0x89c341865f0556 0x89472842ab86c6 0x34161b18d049c33) (w 0x26b20f2c1e50171 0x1f444049ad8312 0x136c0c485049ca3 0x9540f1885e9cf7))) (q (q (w 0x2e146814e818422 0x8441428095011a 0x1644ef4e839d02 0x12f42618af293bf) (w 0x3a1e04583fe8987 0x36ca746c07d11e9 0x361c0944db38f6a 0x7ac6224e978962)) (q (w 0x23ba74dc2bf1682 0x36341294e9f81fa 0x68a6c6c2bf1342 0x3a6c17782bf1a2a) (w 0x2a862868aa09d37 0x33ea243c4871a19 0xcb45284cfb9dda 0x15647224a519546))))))) (q (q (q (q (q (q (w 0x156630686111a22 0x1562686c17317e5 0xafc1bc837b130e 0x39161a786608ab3) (w 0xd1411387b717e6 0x3a9e08e80fd1936 0x293243fc96910fd 0x1ca489c6391226)) (q (w 0x2b2c0c68d1106fa 0x21fc48980c1017a 0x2de434181f1116a 0x7ac2a785550a22) (w 0xafc5a084e9033a 0x343243fc7b7044e 0x1edc64d822701fa 0x2ebc3304d0d94a2))) (q (q (w 0x2f041138bf302e2 0x16125d7c22717da 0x30405c8cab046a 0x83464d8baf1a1a) (w 0x342c00c887f0346 0xafc5288ea70f6e 0x2a8c08e863909d2 0x21fc0d1822d01fa)) (q (w 0x294475380191a16 0x2a9200cc2bf1546 0x68c1e8854f0a22 0x2b2c688834106fa) (w 0x13a400c89d51e36 0x2a8c5288ea71682 0x15dc43d4019857e 0x2074411881f0ef6)))) (q (q (q (w 0x1e6c3928810846b 0x205c20c89f10c7e 0x65c3db82350ef2 0x275478d8c9b02e6) (w 0x15de1138bf2846b 0x13a40b9887b8ff6 0x14242098a8290ff 0x201c5ad89f90932)) (q (w 0x1fec2bb808b0cc2 0x1edc37786e510fe 0x8d4113876110ce 0x14c400c85130a5e) (w 0xafc2748ea71682 0x49408e82ef01fa 0x15645288aa3004e 0x8d64e087ec8033))) (q (q (w 0x99c4ba4559902e 0x25d613387ec90ff 0x2d6c51e818d1bd9 0xbbc15f8ee893e3) (w 0x226a00cc01914a3 0x2cec42a4a8397a6 0x1d6c3f64aa5932a 0x2f4e5f6816e975f)) (q (w 0x205a5eec3df17b9 0x29845994cab84ce 0x1dea686c1731346 0x266c03e877d1542) (w 0x273411382991a1a 0x16a421a85d69337 0xeec09b89810076 0x266c3db403b83de))))) (q (q (q (q (w 0x11a42f2803b050e 0x68c2aa8ad70c16 0x3f415f82a9069a 0xee00c800505de) (w 0xea09bc20f1b19 0xee1778513178e 0x14441e689af1581 0x8544aa859d0b0a)) (q (w 0xee00c86170076 0x18ea0f7c61917f1 0x640028215890e 0x10f425243bb8586) (w 0x5cc33085090286 0x10d44b1887a886b 0x33ec3db855501fa 0x34442378e051732))) (q (q (w 0x141dd860d1c6a 0x2d042aa81a30416 0xafc01d8edb19f6 0xee1778019026e) (w 0x204c105cbe51029 0x18342f28e31125a 0xafc63a803a8777 0x36fc409403b85de)) (q (w 0x11a627f840e886b 0x121e37889f90ff5 0x4a427386891d35 0x1edc1618019000a) (w 0x21ee74d8018894b 0x21ec00c834d148d 0x129625284c50f6e 0x17c430881ed01a9)))) (q (q (q (w 0x5cc3308d87098a 0x3024246852e90f7 0x260659f8e96891b 0x17044cdc36d0fe5) (w 0x19e4339890d0d8e 0x20044748804948f 0x1fa2474ca47148a 0x80a523c8011aae)) (q (w 0x162c2c984170d2e 0x1e0a111c2230b8a 0x142411181290326 0x2fc42e28413141a) (w 0x291c045869f1336 0x19e4339890d0d8e 0x3f418f88e91466 0x1fda020c041000a))) (q (q (w 0x15da111c82d04ce 0x2ff4400469781fa 0x2d0429880410d2e 0x2832020c0051302) (w 0x1832241c1290906 0x8560028ad3042a 0x1a5e4d28c6b0c19 0x12321e6c3cd0b09)) (q (w 0x38c4563892d150e 0x139c094814303da 0xbbc15481730a06 0x2d0401d8331042a) (w 0x1834688846f0bca 0xafc00c80051302 0x89c020448d8586 0x15de2bb8c9a8083)))))) (q (q (q (q (q (w 0x344424684550081 0xafc00289810c1a 0x6401d84a5042a 0x120a020c3310586) (w 0x10446f8f1b032e 0x26043068d1106fa 0xcc410a8005057e 0x6616180190076)) (q (w 0x183201dc4bb10a9 0x15dc31d40419d2e 0xd141a78d7710f6 0xafc25283310032) (w 0x13a4541401981fa 0x120e1a28f1a842b 0x641f98c9b14a1 0xbdc76d81d08033))) (q (q (w 0x34840028019057e 0x261c1dd448d857e 0x21f411985d30862 0x1ef40e483410502) (w 0x64154848d026e 0x72462141378c72 0x6415f87bd1a2a 0x123600c82f68777)) (q (w 0x15de00c84a59d7a 0x1edc0458cab1725 0x1a0c3638a470fda 0x21563db822709fa) (w 0x19846c384c5127d 0xd0400c885502e6 0xeec2bb834b09d2 0x34842524137826e)))) (q (q (q (w 0xeee00c82bf0346 0x3422252c5eb1255 0xcfc6ba45778422 0x1f9c5c887b090ab) (w 0x21f6082816e90f7 0xaa43b248e98f22 0x23d249fc0fd05ea 0x162c3f8498197da)) (q (w 0x17142df822304ce 0x10646a24223844e 0xe9e1d385429337 0x65c2a1c28906e5) (w 0x16c47889a8934b 0x343c59d893880b7 0x26a62448bde9273 0xbd41a081bb19d9))) (q (q (w 0x6ec1fe4a4785ee 0xb647854a518346 0x32fc65d86271507 0x2a1e467801b1876) (w 0x6c0e48a831975 0x17cc4604a83997e 0x6c5418cbf1976 0x103a2f9c7fb150e)) (q (w 0x11a21efc41107be 0x6c306860b0a46 0x19742e28d6a88d3 0x230627e88670e42) (w 0x2922541c1e31d45 0x68c1aa837302e6 0x292654180fd0386 0x31040f386271681))))) (q (q (q (q (w 0xbbc00d8a49141e 0x11a453142ef8c76 0x372a234c19f05b2 0x11a40cb842d1c76) (w 0x94177819f03a2 0x11a632e8a0685df 0x292662086271e15 0x2eac44e8c4f1455)) (q (w 0x16446f8d0f0082 0x26e012809b0012 0x26c62082d91491 0x2c45e884088137) (w 0xee4291819706e6 0x74416c8cd30c1a 0x18ec04d8025033e 0x3a22058c01b05de))) (q (q (w 0x26c0588a49832e 0x26e00d863b05de 0x32fa058c8931201 0x352c6c4409b8136) (w 0x34e434d42ef8482 0x12c4633469b85de 0x351c74648938036 0x1f443e4a838ee2)) (q (w 0x21f63b587850f4a 0x20343bb82690d35 0x197475b8246950f 0xc8c35f86c11146) (w 0x2a1c34d83171d4a 0xaa40d287b710d6 0xbdc44988df05ea 0x6c66683590136)))) (q (q (q (w 0xc8e0cb8df4862f 0x1a6e1b981e314c5 0xc5c543cbb11505 0x3334191869b02e6) (w 0x237c17b81a50f6e 0xc5e04d88930036 0x148c47184131181 0x3a943b248c18a62)) (q (w 0x5cc0c78a871182 0xaa40d287b70d36 0x3b740e6889311be 0xc5c5f182f51bb2) (w 0x230600d809b05ee 0x65c2168a2911c9 0x153429188c1158f 0xc5c5f18dd91dba))) (q (q (w 0x6c04d82f505ee 0x27b41688ea28137 0x1a6c65f431786e6 0x17cc04d87fa8a9b) (w 0x18fc19188048137 0x148c56345f39002 0x3a241c984c119a6 0x26940cb83731b22)) (q (w 0xe4e04d85f305e6 0xc5a2f9c3230af1 0x26c2f98393032e 0x3104313863a862f) (w 0x26021c9c2f70386 0x1a822f9c1731d42 0x1cbc3be446988d2 0xbbc75282690b72)))))))) (q (q (q (q (q (q (q (w 0x261c1f883c108d2 0x13fc5d58a8700e2 0x5cc07e819d0962 0x18bc3168ad5026a) (w 0x1a6c620861106b2 0x6ec0e181e70f6e 0xe4c04d8317034a 0x2032038c19f18da)) (q (w 0x1e5c68781230e52 0x4d63d687e3026a 0xbd415486bd1ba9 0xd642f2850d026a) (w 0x1a6c62086111d26 0x70c0f388710f6e 0x209466081bb0382 0xb7403887e315aa))) (q (q (w 0x63c1af4071862e 0x6740cf81bb0d36 0x1c618b80711982 0x394209acca91001) (w 0x198c3db894704d2 0x63c3d7814b15aa 0x1f943c08ea902e6 0x2202177c5790c86)) (q (w 0xdcc12d835917ee 0xfc64df8b908727 0xe4c0c787ad17ee 0x1edc0fd817b00fa) (w 0x1e5c56a86630e92 0xbbc3f1877f13ee 0x26c03887450af2 0x1d8c04d4071862e)))) (q (q (q (w 0xe4e0388afa85df 0x68a234c35318d9 0xb6462045b99bba 0x2c8416a8e788c4f) (w 0x189e785862705e6 0x230c06f89391641 0x7245cf8c3b05e6 0x32fa06fc2370c4e)) (q (w 0x19e44518245034a 0x5cc0c7807d10f6 0x37c3db8a6304d2 0x18fc1c981350f06) (w 0xc5c03882ef102e 0x18f440c40718136 0x2c2206fc81b0137 0x283a177c40d0ae6))) (q (q (w 0xc5e16882d91b0a 0xc5c0d18e1d14ed 0xfac29185ce862f 0xd4461784dd11ca) (w 0xeb401089ef0346 0x10ac4458a290a0a 0x2e4443e43938522 0xfae12286a10cba)) (q (w 0x2a0c1f5807505dd 0x1b147868ae30b9e 0x6540c789e30a4a 0x96c14d839302e6) (w 0x10ac0d2863b0f6e 0x15cc50942ef862e 0x174c362840907c6 0xc5c21582ef1b9e))))) (q (q (q (q (w 0xbbe038863b197e 0xbbc4a2818f1119 0x52c72842ef80e2 0x67c77789fe862f) (w 0x141459588a08727 0x18ea1f1c42b1136 0x10ac1b885d30c56 0x1fec03882ef07c6)) (q (w 0xdcc1f68c8085df 0x24fc49043eb911a 0x25142ce8a5087db 0x1332204c28b033e) (w 0x174c6e7859f1946 0x68c16c8ccd0856 0x174c119840915f6 0xdcc61d842b031e))) (q (q (w 0x1c4177828b0ff6 0x215417940719936 0xbbe1a08a470032 0xbbc00d83450af1) (w 0x6a204cc9b00e2 0x149664d84cd8ec6 0xbcc313c5231441 0x2d242478c7b0032)) (q (w 0x12c434b86110c1a 0x3a1200cc68904be 0x1a8616c8b4103ce 0x17cc3c681050ff1) (w 0x182c29184ff13c6 0x6943508c410c1a 0x120c0cb88df0f6e 0x149400c84090d12)))) (q (q (q (w 0xbca00cc0711936 0x149400c8409891a 0x2754038401980e2 0x26c00d40198032) (w 0x1c41a2881b0032 0x2a843f740199936 0x1022038c2270fe2 0x2aec393409b8382)) (q (w 0x14961338e92891b 0x169c3d081770ee5 0x1a861be8ac48be7 0x7ba35ec6d9044d) (w 0x191c6ab41ef841a 0xa6614c8a96841b 0x263236cc18d1a7d 0x185c24b472f8c7a))) (q (q (w 0x1d160048a9c892f 0xf8a3a4c19316f9 0x185452d43e389d2 0x1c960bd87248f1b) (w 0x322a3fccadf044d 0x1904492480d89ce 0x130e26284c28c83 0x14aa02dc05500b5)) (q (w 0x191c583452b89ce 0x21562398e468c8f 0x3bfa438c63d1ad9 0x89c1b6487d89d6) (w 0x1b1c460c3631137 0x14a2461c16f0ce6 0x952472c54f0386 0x9c4d449258422)))))) (q (q (q (q (q (w 0x24fe5c482269273 0x242a4c0c64313b9 0x18f46e6490b844e 0x16e002805a931b) (w 0x20ca4d4c1931825 0x61469b4833844e 0x27762748a5493ab 0xe540028ef71729)) (q (w 0x278e0e78ba91786 0x9ea4f7c18f0a05 0x175a13dc67f0d4e 0x4144c945578aae) (w 0x19fe40387910ef2 0x65c0ca81730032 0x1e02353c01b09ce 0x1a9a4ffc7830c7a))) (q (q (w 0x23ec65f46a781be 0xd4c0d18297068a 0x18ec35384f706ae 0x28a607e816e91f7) (w 0xd4c1ab83930345 0xe4e3b186a711f6 0x3f43db826911e9 0x6540b9867e8d4f)) (q (w 0xe4c00d84e7032e 0x2da43db401b8032 0x150c2d880188727 0x150e00c870b0036) (w 0x395233fc01b1355 0xd7c1b988e704b6 0x6c33f826f0a86 0x37c00d888d1712)))) (q (q (q (w 0x6c33f888d15f2 0x19fc00d888d07b6 0x23ee0bb87a68cff 0x19740b78a478ef2) (w 0x15e417b80fd10ce 0x317c34d83450686 0xcfc1a081a313da 0x1a6e33f85430036)) (q (w 0x1a6c33f801b0a99 0x204a52ac2370a9b 0x201c3bc881710ba 0x29de31b86e314b7) (w 0x7244738b650345 0x1edc62f8a77083a 0x150c00d801914aa 0x19fc2c184e70d36))) (q (q (w 0x107252ac9a5083b 0x239a20ec01b1d16 0x150c00d83730cf6 0x107431b88a3112e) (w 0x18742c18a550f6e 0x206c34d867f0036 0x6c4f6854c883b 0x107657d841c8a87)) (q (w 0x1eb22a1c2370a86 0x10722a6c7af0c86 0x6c2a187b718be 0x1f8c32187e48037) (w 0x19fc00d84cc883b 0x1e0c20c87248037 0x6446f81970f36 0xd5c266c63f0036))))) (q (q (q (q (w 0xd1463645439bc6 0x2cb430881a303ce 0x10643b484e30932 0x6c46f81730032) (w 0x16e400d44e3832e 0x67c54a45838a2a 0x1edc2dd82448b73 0x31b40d281bb0a3a)) (q (w 0x1c141a28583033e 0x2fbc37386e1116a 0x138e00c838509c6 0xdcc053c353014d) (w 0x138c33dc4830b07 0x310447344e38036 0x1334241889705b2 0x6c28a854309c6))) (q (q (w 0x127409944cd82ae 0x3ac35c83770636 0x19c5f0866b0336 0x18fc40d406580ca) (w 0x150e0dd87b68637 0x31b40d281a3048a 0x5bc1a286791146 0x9a42a1467f82e6)) (q (w 0x1e4c082867f18da 0x237c1a28cc90ef6 0xd4c0cb81a30036 0x6c18d867b0cff) (w 0x19ee1ab831b899a 0xb2c3298cff0265 0x4140a58327055e 0x69461640ed81da)))) (q (q (q (w 0x3b43f384090542 0xac033806300ca 0x199445180ab0152 0xe1c1c186b10cde) (w 0x181c33a86770cf2 0x41420c8b0d02de 0x237c0cb879b0f06 0x378c0b9867b1046)) (q (w 0xd8c16e84cd0636 0x18fc00d85fb0032 0xbbc35384948057 0x10240d284e70962) (w 0xd1440840638036 0x2a61d7862680cb 0x194258861100c6 0x6c20481730c7e))) (q (q (w 0x65c1a2878280c7 0x2a12031c63f00c6 0x18445968c6d0152 0x6c01d84e70962) (w 0xac031880700cb 0xe04679848e8153 0x12c40a5841911b6 0x20443c187e709ce)) (q (w 0x5cc03181970152 0x18fc00d801907e6 0x12c473b40638056 0x6c2418811112e) (w 0x120c1b98de3014e 0x55c00d802b00c6 0x2fb42a1402b8c7e 0x641f9819708d2))))))) (q (q (q (q (q (q (w 0x29e0cb861e80c7 0x1edc6ee82d11a35 0x65c0318bed0346 0x18e00d801907e6) (w 0x2a600c80a706ae 0x239c16c8cbb0e15 0x2a46f18583112e 0x2a631f801b0032)) (q (w 0x2a42418345014d 0x6c00c863f0056 0x1eb2015c81702ae 0xd44053c7b10c7e) (w 0x378c0f185830346 0xac00d848306e6 0x138c25887a48153 0x70c0f387a90c22))) (q (q (w 0x1dac03f801b0346 0x63c3d883530032 0x2a40cb863f0056 0xac0c787b106ae) (w 0x1eb2055c63f0152 0xac05480ab031e 0x6c2048dea8153 0x1e941c2867e8157)) (q (w 0x10640b98065170e 0x1eb43b5858300c6 0x641ac80ab0646 0xbdc07e84090056) (w 0x31b2031c01b0152 0xac03180a706a2 0xae00d80a90812 0x32ec3db808b0031)))) (q (q (q (w 0x8b40d182d911ce 0x1edc729801b06e6 0x239c0d282d91976 0xdcc12d822d0346) (w 0xdcc756802b0036 0x264c3bb40638036 0x241467b40658032 0x1946df87a90ef6)) (q (w 0x63c0cb81730056 0x6c25884990032 0x3aec17a406580c6 0x19600d806501fa) (w 0x212c07e8ca705a5 0x18dc17a81a50cba 0x3c2c16a8b2110ce 0x14c430680190056))) (q (q (w 0x63c0b9801b0c22 0x224a032c06500c6 0x201c054c4e71d3e 0x2ae00c807f02e6) (w 0x1dac076c14b07d9 0x65c0c780650156 0x196015806302e6 0x18c0b9802b0151)) (q (w 0x1f6c46c8afc8153 0x1f7c03f80a91a8e 0x237c00c80650ee2 0x18c0cb81730036) (w 0x1f8c5fb83ec80cb 0x5cc01580650153 0x2a2032c063031e 0x18c0c781730056))))) (q (q (q (q (w 0x2ae74f8b9e8153 0x1edc35185311da5 0x2c3420c81730056 0x18c032801b0152) (w 0xac03f80ab0032 0x64032806302e6 0x1dac076877080cb 0x65c0b9802b00ca)) (q (w 0x2e22031c063031e 0x6c03184090386 0x19419f8c4280cb 0x18e00d80630812) (w 0x12c45f6867d150d 0x79c0dd86110f6e 0x65c23481a3034a 0xd4c1a2835702e6))) (q (q (w 0xd6446f802b06e6 0x641f9801b00c6 0x16e46ee88dc8057 0x18c01583450036) (w 0x310a015c0630492 0x344c42e4063833e 0x2a6177801a80cb 0x2f6a055ce1d1abd)) (q (w 0x10c457540a98152 0x343c0948df71446 0x27400480a905ea 0xa2c4d28b811876) (w 0x237c015801907e6 0x2a42054c01b1a16 0xfac00d40ed832e 0x199c00c41338056)))) (q (q (q (w 0x1edc00d86bd02e6 0x92601581330516 0x2fb41248e5505ed 0xfcc12d828b0f6e) (w 0x6c35e80ed0032 0x2da200cc02b0266 0x926114802b0152 0xac4e683410775)) (q (w 0x251465742a18036 0x63c150835f0492 0x4cc00d89cd05a2 0xa841af8e1d0056) (w 0x63c01589cd05a2 0x3b4a150c01b0266 0xabe00d802b139a 0x13fc0048b770439))) (q (q (w 0x9543068acb0082 0x2e240d180a905b2 0xac157855515da 0xbcc01280190266) (w 0x10600d82a105ea 0x1040ce8249141d 0x273400c82a10156 0x1fb200cc01b0056)) (q (w 0x89c40a87fb0d32 0xae46588188037 0x10660d894f1d01 0x952054c5b3144d) (w 0x8764a7813399b2 0x29342e98e7d0b9d 0x1f2a124cbe90b3e 0x1f92150c7910206)))))) (q (q (q (q (q (w 0xf2157c789062a 0xb4609f813d0322 0xb4e5ba81eb1709 0x18ca16ace3d0f6d) (w 0x148c30842ef8466 0x34d44df89608637 0xe0e18488188647 0x1f721c3c20914f5)) (q (w 0x8745bc43bb92c2 0x40c434421d8c72 0x10c60f182f687d7 0x11a600380090139) (w 0x20aa241ce4b0f85 0x13363e887f3060a 0x271a124c2490f19 0x22c40044e3860a))) (q (q (w 0x3a608d80e889ff 0x46e2bf8f210b0d 0x14242bf83e1144d 0x160e21589088aab) (w 0x2dc47088b2f0a01 0x13a421586a10c8a 0x219400545b38a8e 0xe406a45b9936e)) (q (w 0x119c3da8b368073 0x181e1438e1288cf 0x38aa30fc5311bbd 0x88434946278426) (w 0xc9c19280490c8b 0x19be1438c448ccf 0x27d233dc3451c89 0xf74268467f8bce)))) (q (q (q (w 0x371421c89f089a3 0x369438f8b048d33 0x1a6e2748c571b22 0x10b461b843d1391) (w 0x1a8651e880d1306 0x276a351cce90331 0x3642353c5cf0c52 0x169c33086b9898a)) (q (w 0x132c4b646e782e6 0x1c960f885868e17 0x67c4e980391141 0xe626b84d309b6) (w 0x20604082691121 0x1fcc3f78b250fe9 0x27a43e547a5844e 0x1fa420c87a48fb7))) (q (q (w 0x33d2400c7f30ee6 0x162c5fd485d870a 0x10f421985ae90d3 0x26a4284863305de) (w 0x284437044338326 0x296c30883850a1a 0x16be4038a1b1026 0xd5c0bb822714b9)) (q (w 0xd743ee87a71a6a 0x2cb42d781a3069a 0x10cc3bc807f09ce 0x13a43fd86390aca) (w 0x68c1168ab88867 0x18342f88a611346 0x5dc452890e8b5f 0x32741a687a70782))))) (q (q (q (q (w 0x10cc40a463386ba 0x205c27487fb0c66 0x18344d487790b5e 0x365c3f64433965a) (w 0x14c40f587211a5e 0x286c52d86110dbe 0x1de403f84330346 0x18342d789a9102e)) (q (w 0x2cb427487fb09ce 0x39947378d768867 0x136c1dd816f01fa 0x2f0427384ed09e2) (w 0x13a43fd822700fe 0x1fb22d7c4db1c6e 0x502319ce371136 0x35236fc16f01fa))) (q (q (w 0x30c02680730342 0x1b1c319825b0182 0x135c26986df0ce6 0x38dc27684f109de) (w 0x16bc3bc803509b6 0x300431940c39142 0x30c03a80c104b6 0x22842d78779006a)) (q (w 0x89c27884ef09b6 0x35602c8a6c8187 0x30c1a980390345 0xe60618cf109e2) (w 0x249c18487db0fb9 0x1e4438981751032 0x201c3d387cb0346 0x139c1ab83530032)))) (q (q (q (w 0x13c426b84d309b6 0x2292061c03909da 0x1e440828921069a 0x89c27388070346) (w 0x136c01c80c30cc2 0x26c414280c08b5f 0x23bc03a807f0ef2 0x1e440828bf30f6e)) (q (w 0x139c27487fb100e 0x13c427784d709a6 0xe40618661044e 0x1e2a278c5af09b6) (w 0x1a0c08286cd06d6 0x18ce1a484f08b5f 0x13c627884ed1659 0x19844fd88371b31))) (q (q (w 0x18cc26d80390186 0x30c33082270b5e 0x139c40384db0072 0x18ce75888068b5f) (w 0xe42d7802b0fd9 0xdb201cc4f10186 0x1b340bc867d0e66 0x1e9c3f686830cbe)) (q (w 0x38dc1dd40c3844e 0x229406187b70116 0x1f7411388670cba 0x131456040c39936) (w 0x20641c28a1686db 0x22c53244f19026 0x10f460745af80ea 0x1f1c517876e8ce7))))))))) (q (q (q (q (q (q (q (q (w 0x248443381130cba 0x1b8625189d88dbf 0x3292399c1fb1321 0x36ac3e547db837e) (w 0x1e9c26780191123 0x643e488a50f22 0x1f740618d2f09ce 0x1f244488170899f)) (q (w 0x326c04584e70032 0x25947038bea9123 0x13a443588910fc6 0x1422448c8a50032) (w 0xe042618b350826 0xe4747852d0a26 0x6a43e64893832a 0x224c46682b10576))) (q (q (w 0x228c3718327048a 0x19e40f981f90d62 0x1f740b889850cea 0x96c0f181eb1122) (w 0x326c14187b70116 0x22942678295052e 0x1f3a0fcc0c30032 0x3f408981410986)) (q (w 0x6543ee887303f2 0x1edc64d808b1122 0xa5c0f181e903d6 0x133c12d8283052a) (w 0x30c00c84e7100e 0x2bec0614141914a 0x6465e40c38282 0x68a0a0c65d0f96)))) (q (q (q (w 0x1d4721835d06b6 0x2bf40b787b70ef2 0x643f6817d06ce 0x201c27487fb0f96) (w 0x1fb20f4c0c309ce 0x5040f441f986ae 0x139c4038eb10f22 0x89c15b89068283)) (q (w 0x1e4418187ec83d3 0x201c64881e9052b 0x30c1ac814109ce 0xd6406141418fba) (w 0x89c032881283d3 0x6c3db406580fe 0x18e47628d310492 0x89c2e580fd1cca))) (q (q (w 0x1fb40bf87788037 0x13a43ee801b099f 0x50433984e703d2 0x68c31c8039163e) (w 0x50a00dc0c306ba 0x714077489181ea 0x224457989bd0386 0xe4261850909ce)) (q (w 0x3be06181410312 0xedc0198c6315e5 0x38422941c589d2 0x3d409d84711127) (w 0x1e04299877a8277 0x30dc40b85bf00ca 0x29342c4862d0276 0x104c0e280ef0a22))))) (q (q (q (q (w 0xe427484c30a12 0x30c0a081890c72 0x18dc486801b1936 0x139c40381e9044e) (w 0x3f408988aa80cb 0x38c06c816281df 0x28e453340e3858e 0x126407180ef086a)) (q (w 0xde41f383ef0a12 0xe42fb894b146e 0x30c0a081890c72 0x7a400d8c9b044e) (w 0x19428984e7100e 0x10fc019814280cb 0xdf425e80f50a12 0xe4274806506f6))) (q (q (w 0x6c06181410312 0x6e061835d0346 0x10ca032c35b0185 0xe4032801b098a) (w 0x31dc3db401b8282 0x30e01c843280cb 0x192071c34f0035 0x19744778a4500ea)) (q (w 0x10243e4806590ce 0x6c27381e71936 0x30c3088661044e 0x38c00d83490346) (w 0x201c3e484348187 0x38e2a781e70812 0x18cc077c435100d 0xd141138499098a)))) (q (q (q (w 0x144a07ac4e70036 0x3d450e89870b46 0x131407184c109d2 0x6c1a282270932) (w 0x8c04e40f589ce 0x964741883d079a 0x1e4204ec211037e 0x201c433865d1c82)) (q (w 0x261c289809d0f6e 0x131407184c1143a 0x270440b409d8932 0x6ec2ac87b681c7) (w 0x27407787c90812 0x139c27480f50cf6 0x6c1a282270c72 0x298464d84c50932))) (q (q (w 0xd240d183450186 0x266c3bc409d8036 0x14b43728381102e 0x2e1411381eb10ce) (w 0x144403a8d2b037e 0x84474180411d02 0x2eac68e40c38c72 0x3bc68580a281df)) (q (w 0x161c2d18511181e 0xffc20983c10b0a 0x1b9431c80391a8a 0x30c04f8075197a) (w 0x13a400d84e71936 0x14c44fe8c0e81eb 0x168c0e1852d01de 0x253c2c285110b12)))))) (q (q (q (q (q (w 0xe0468580a300b2 0x18e401c809f01ea 0x13a400d8c9b0186 0x139c11384fd0e42) (w 0x16fc727895a80b3 0x64c20981431122 0xdf431c8039181e 0x133c5e9409f897a)) (q (w 0x2bcc07e8bab013e 0x15440f68d1d05e6 0x89c00d84e90a62 0x139c04e8cbd0cba) (w 0x8343f6409f8386 0xeac284817301df 0xe4274839b1366 0x139c11384fd0d8e))) (q (q (w 0x27c60b800a81eb 0x27e00d81c30a5a 0x17041da80bd12d1 0x14c40f581ed0ab6) (w 0x13d41df413b844e 0x200201bc0370176 0x1c844b485f30eb6 0xda05dc22709fa)) (q (w 0x13d423840378872 0x3e6607829f01f2 0x170c1fc82670fd5 0xdc57980f90826) (w 0xd3c316813b0176 0x241e0805308a6 0x2fa45bc85870b12 0x3d404f85110b02)))) (q (q (q (w 0x1edc65e86e50c72 0x1c842748c9b0186 0x139c04e822709fa 0xe400d81a300b2) (w 0x14c4623852c813f 0x1ca05dc2270b7e 0x2f605e80c1031a 0x7401384310ef2)) (q (w 0x25a200ec413000a 0x7ac0f685c1017a 0x106400e852d0a62 0x16142c480bb0826) (w 0x89c64d863907a2 0x14440e08cbd0dca 0x76274800516f2 0x741bc837d15e5))) (q (q (w 0x30c3db8059013e 0x13a400d8c9b0346 0x27411384fd0e42 0x1c66f8a9e803b) (w 0x14b44b48c9280b3 0x27e2748551006e 0x2f65f685f302d9 0x170c05d825b03c9)) (q (w 0x2f407c841309ee 0x168c316809f15e6 0x253437d85110b12 0x5140aa804f00aa) (w 0x1b9432e8453153e 0x22d427e8721197a 0x16407a82270d06 0x1edc31c801d069e))))) (q (q (q (q (w 0x326c01c81a30186 0x274274801b09ce 0x13cc27a829e809f 0x1cc2c2862d08e2) (w 0x13a431c837d07a2 0x1ce00d834f0072 0x2bcc6738551006d 0x2f401bc0731296)) (q (w 0xe40a280d701ca 0x1edc65e865d0c72 0xd3c04e8c9b0186 0x245bc85110036) (w 0xe401b407389d2 0x27464d80c30c72 0x2de4288801b069e 0x17cc077403789d2))) (q (q (w 0xcf407380d9006e 0x13c00480a300e6 0x741a7805901ea 0x68c06187b70c72) (w 0x1b1c274801b1936 0x380a00ec22709fa 0x89c4b4877f02fe 0x7440b40378fe6)) (q (w 0x3a5200ec01b068a 0x22d440b87ed04ce 0x30c11386830f6e 0x13a400d8c9b0346) (w 0x6c1a2801d03e2 0x205200ec01b0692 0x13e40384f11a76 0x1f6c4094059902e)))) (q (q (q (w 0x38dc4e0885d0f6e 0x201c3f68819102a 0xd3c0d188170a26 0x89c3b087050692) (w 0x326c273801b09d2 0x6c1a2809d003a 0x20645b78790803b 0x1ce11388070fda)) (q (w 0x19bc3398e5d0f6d 0xc1418a87cb0f22 0x206471b836b0eb6 0x89c27e86c70fda) (w 0xd241a2834f0346 0xe400e8b1f0036 0x1e2a00ec09d0c72 0x291201cc7e91c82))) (q (q (w 0xd3400e409d9cca 0xd9c3c8401b8036 0x27e35e80a6803b 0xc543ce80190f41) (w 0x29043f440a38612 0x1e646a887808177 0x1e1205ec1810306 0x371c32740a38146)) (q (w 0x30e17d830116b2 0x146a06bc10d0569 0xa8a06cc1e103b2 0x52c4e240e786fa) (w 0x1dac3b8876f0c7e 0x1f7a077c7830efe 0x1f3a07ac7e10a1a 0x7ec43040f9984a))))))) (q (q (q (q (q (q (w 0x50634a82028277 0x18542ce8a790f19 0x10b4215896882ab 0x60e2998e7e8303) (w 0x6ee3f9817f0efd 0x7063b98a6b1831 0x5fc0e2ca6b0ed1 0x95a0e0c1c102fa)) (q (w 0x643f641e5996e 0xa7e2988b0083d3 0x380a151c0991821 0xee444542b584ca) (w 0xf4a163c55d0ac2 0x1450085d30b5a 0xeae15a877886f3 0x2464013832d05e1))) (q (q (w 0x2640e38e230546 0x133c1d54027800a 0x1a0c0f487b7044e 0x9e00c8227004e) (w 0x9a0e0c1c10be5 0xc54525402789d2 0x1e440f48019044e 0x5f43cc42a39032)) (q (w 0xeae0be879085e3 0x302151c1e90546 0xed621681930e92 0x89c0f4825b0eb5) (w 0xbc1da43bf8032 0x24e01380930546 0xa4e149834d1bb1 0xa8e6ec85f11881)))) (q (q (q (w 0x7bc6eb84e906f1 0x144414982a3085e 0x10245078d07057e 0x9e049809b004e) (w 0x24c01381cd0811 0x9c0e38408804f 0xf8450040278126 0x1bc423d409387ca)) (q (w 0x7be23584368137 0x361c47f811d05e9 0x9c76f4007800e 0x1451f42939462) (w 0x1404b84de8547 0x814140825286f3 0x6471b43b5838e 0x1ac4848060879b))) (q (q (w 0x18604789e50796 0x25ea035c01b1aa1 0x7b42b143d1833e 0x1b1c1b441ed877a) (w 0xc4c3a9436989fa 0x367c28143bd861a 0x945a843e58a0a 0xf9e5d481cf1606)) (q (w 0x141a1f7c3df06fd 0x139450244318962 0xfbe1ca83ee8867 0x249414585110265) (w 0x1822099c2110c32 0x10d62818c2308d6 0x5bc0b580791b05 0x10de0c686a080f3))))) (q (q (q (q (w 0x2efa21fcb5f1b79 0x2e92229c6190422 0x26e44c344718206 0x9a45d244df8a06) (w 0x13c62628d2889cb 0x141227acdbb1115 0x1d246d945518e56 0x13a40c98da51b22)) (q (w 0x9400f885e8ab3 0x157618482ea8ab7 0x1616274819507c9 0xeb627483ad0a0d) (w 0x168e0ce81e707f9 0x175412b8c9f081d 0x7ac0f1852c8b5b 0xd8c1138a4a83c7))) (q (q (w 0x17de26d89ac8be3 0x4aa304c19510ad 0x5ec57e462d8b92 0xacc22285e28c67) (w 0x1c6438d86490d22 0x77c2db859b14fa 0xe940238011044a 0x22d463082471316)) (q (w 0x24b431b884b0d06 0x143409c83d9122a 0x11160ac891a8567 0x1da22cdc2530f6d) (w 0x10ac526466f84ca 0x1a4626d85028ce7 0x1a5613b817f11ed 0x17f603f85fd15f9)))) (q (q (q (w 0x1f1a350c2b712ed 0x200a38cc76f00fe 0x206238dc78100fe 0x1d4e403872b8946) (w 0x139640b84e50ef1 0x1e423c6c0190f95 0xc5a3edc47d0e56 0x1dbc3e787c303f6)) (q (w 0x19a2400c7b70f3a 0x389c49088ef0296 0x216c40a466991de 0x89a41ec227068a) (w 0x215e1138b89111a 0x201c2738b3d0a05 0x18fc3bf48918af2 0xab4495477f8f06))) (q (q (w 0x69c0d688978572 0x1f4244dc2eb05d2 0x89c00c87d50c7e 0x20f442b8aae9157) (w 0x89a41ec81510b6 0x196444d4857868a 0x1e4242dc16f0cee 0x215c55748cb8206)) (q (w 0x1f4432187d290af 0xdda321c2270032 0x19c22c830f005a 0x51c069815b02ba) (w 0xbf40cd892b01d6 0x69c33b81f51376 0x19d433888f5035a 0x40c0b786790cca)))))) (q (q (q (q (q (w 0xb7c44d402d80fa 0x23d433b8659005a 0x2ec4081807d02de 0x65c3c4879f0ee2) (w 0x35047498195031e 0x7ec113801910ae 0xb641e8173102a 0x251c03e830910b5)) (q (w 0x65c35e87890ee2 0x7ec11b8227032a 0xb441e8173102a 0x19c1a280de80cf) (w 0xb441e86bd044e 0x1e6c31e879880cf 0x1e42069c227032a 0xcfc11340eb832a))) (q (q (w 0x18f41a287d4828f 0x89c00c86bd0fa6 0x56e11380190f86 0x19c075c10301d5) (w 0x7ec41e802d02b6 0x39fa016c227102a 0x36b4033c8610d3a 0x1f5431e87d282b7)) (q (w 0xb7e0bb831682bb 0xbf6452832b0775 0x1242187c78d044d 0x5dc1914317982a) (w 0xdde03e877e8657 0x576113801902b9 0x27fc0d7807d07d5 0x5cc35e80d302ba)))) (q (q (q (w 0x5761b9822681a7 0x2082069c02d01a6 0x24fc77e88230c7a 0x22340d143eb844e) (w 0xd0419f83eb0d7a 0x12dc40943eb844e 0x34c11380190a26 0x13d2069c0df046e)) (q (w 0xfc227ac4e90856 0xfc603e814b02ee 0x34e0698c51044d 0x1032218c4e70861) (w 0xb7c3d4463d8856 0xa5c0d187df06a2 0xb4069825b0522 0x89c00c8513096e))) (q (q (w 0x334c0d14665846e 0x1992033c0670a62 0x2054033877b07d6 0x6428984b7061e) (w 0x96c1488297046e 0xb411380d30536 0x18a431d406781be 0x135c4508a131516)) (q (w 0x23443fd80670036 0xdc46e740d380ce 0x1fec033822707c6 0x152c28983e68537) (w 0x258c11380190e02 0x1bcc2148a0686e3 0x273450983810fb6 0x13241be822700ce))))) (q (q (q (q (w 0xee41b888070f92 0x10ac6e5896302e6 0xa6c3fd83e313ee 0x8dc00c801b01a6) (w 0x34e1138067139a 0x262214dcdab02d5 0xdc62b083af084e 0x19a1f5cafb044d)) (q (w 0x155a213c22715f6 0x134c4e588a11346 0x89c0338427052e 0x14140b98322884f) (w 0x1de419587a68647 0x1f740458323087a 0xd1400d80d3005a 0x19c213822706b2))) (q (q (w 0x2ec415b82fc80cf 0x19c01688a51102 0x9a41a2880081a7 0x89c00c87d10ede) (w 0x209217ec067046e 0x205a191c8290c7e 0x65c74e432b80ce 0x9a446a4427844e)) (q (w 0x641238243105e 0x1326033802d044e 0x143432d85e502b5 0x640b98965109e) (w 0x37c426f415b844e 0x134e00d81971666 0x1dbc0ab817705f9 0x1e7426982270032)))) (q (q (q (w 0x55e11383590032 0x90c2978c471d41 0x69445186e30992 0xadc19286bb0d7e) (w 0xbf6033802d0a26 0xbf412185bd102d 0x1afc451806717da 0xbf601682b7064a)) (q (w 0xec50389e30f91 0x137e00d82370032 0x56c2dd8e7f0ef5 0x137c2648e4900fa) (w 0xbf410a89f702e6 0x1b04451884b0cba 0xb415b83250d7e 0x144c0ab834500ce))) (q (q (w 0x5dc069415b844e 0xd143cf877100fa 0x34e113815706b2 0x56c3d583f10ef9) (w 0x89c1ac802d01a6 0x34c269822681a7 0x10b41d68dca81a7 0x19c069876282af)) (q (w 0x232c7648ba481a7 0x5cc0ca81970efe 0x34c455802d044e 0x5760ae815b80ce) (w 0x1d404581570269 0x52c16f877f10e6 0x34c191802d044e 0x57412d815b00ce)))))))) (q (q (q (q (q (q (w 0x44c2628890826b 0x11c434f879b042b 0x109c3bf837702ee 0x15e401681350fce) (w 0x56c03380d31156 0x1e5a16fc15d04b6 0x5dc238869f042a 0x1f8c213877f06ee)) (q (w 0xb416f863f026a 0x19c06988ab0af2 0x4d60ae825b02b6 0x298a10ac17b08e1) (w 0xf6a16fc4c50e26 0xa3e113818b051e 0x1dfc10a82df0f35 0x29c195863f051e))) (q (q (w 0x89c0ae825b026a 0x22ac2bc802d046e 0xb60ad806701a6 0x19e3f1863f0fcd) (w 0x11f429884990869 0x212c3788df3157e 0xbb435986b51b46 0x185431c81af070a)) (q (w 0x644038107005a 0xadc40987fb044e 0x1f7411380190f96 0x2b02069c02d0c32) (w 0xb409ac54716e2 0x222c587898682b7 0x18e401680d30856 0x212428140d382b6)))) (q (q (q (w 0x34c258888b111e 0x1854557863902b6 0x21ac27240d3805a 0x2f741ac81f10f92) (w 0x34c00c84b1130e 0x2ccc11384d3005a 0x267c6e98aaf0036 0x89c11b8aaf09a6)) (q (w 0x2cf20adc2271356 0x89c4e6863b09da 0x8562d085c682bb 0x1724730428f8522) (w 0xdcc19f8cd30a8e 0xb411b828f0346 0x368a147c227111a 0x34c0ad828f02ba))) (q (q (w 0x2b5401640d38f22 0x19c45288cc82b7 0x5bc33a86b11512 0xb40ad83770206) (w 0x89c0c7819702e6 0x56e3c880d30d7a 0x57627d862f0c19 0xc3a147c2b1064d)) (q (w 0x6c557415b82b6 0x34e06986bd02b6 0x56e069801b01bd 0x2b52069c0d301bd) (w 0x34e01680d302b6 0xb40adc01b15a9 0xa5c697402d81be 0x13146f08d8685bf))))) (q (q (q (q (w 0x34c0ca802d1bc6 0x1254403402d844e 0xbf603a816c81a7 0x1f743c888a512dd) (w 0x89c00c87cb0f4e 0xb445f87b6861f 0xc8e113835306ae 0x89c1a28359061d)) (q (w 0x89c1f5801b09e2 0x385c6a1800a861f 0xb43db821904a6 0x56c113834506ae) (w 0x1edc2d18e6c8433 0x6c0ad8345005a 0xcae113832307d6 0x1534465814b0535))) (q (q (w 0x34bc1ac81730656 0xdcc1918227061e 0x5b214dc323044e 0x3e438c844114b2) (w 0x24cc2f283b31446 0xec3068ad91436 0x56c40384b102ba 0x52c0b984d30036)) (q (w 0xa0c195864306e6 0xd5c0d1802d0f6e 0x6414d879d06a6 0x147a01dc22706b2) (w 0xa3c0d2864f1ba2 0x86412980c501f2 0x1b8c3e68af50f8e 0x19e45c286b10e0a)))) (q (q (q (w 0x7fc0fb86750cee 0x1ca452f847303e2 0x1dbc0a5803b0f0e 0xcac3e8864309a6) (w 0x754141801b1a5e 0xa6c3e781a30f3a 0xd5c01687b70032 0x56c113835306b2)) (q (w 0x232c454816e8077 0x1f64650807f034a 0x373c2e881730612 0x168c1b987710f12) (w 0x10743f280ed1a5e 0x1f0c0d18283061e 0xd4c1a2815b0076 0xb43db801906ae))) (q (q (w 0x37e06f803b844e 0x4ac53d819d15c1 0xa2c06f803b0032 0x2ac113802d0f6e) (w 0xb43db828b01be 0xd7a0aec03b044e 0x57455742198ff2 0x39dc458415d8076)) (q (w 0xb43db83730506 0xa6e0ae80df044e 0x22ac0a3897300cd 0x27c47082190076) (w 0x37c14d8195031e 0xec113815d0452 0x1edc0968226813f 0x8a40ae412d805a)))))) (q (q (q (q (q (w 0x183456b8e2c828f 0x27e0a3809f01be 0x19e053872900cd 0x7c41b9818f0ff2) (w 0x2384113880702ba 0xec06f809f098a 0xd4419f8066814f 0x89c403815d03e2)) (q (w 0x37c04f84c511c2 0x1af4096403b8076 0x12c4053406781be 0x19e04f80df00ce) (w 0x9f4141803b0345 0xa2c06f809f0962 0x89c01687b700ce 0xee20c8080805b))) (q (q (w 0x23ca033c02d1781 0x255c0d14081805a 0x186404fcb631d02 0x19fc3f940a78422) (w 0x1d6a06fc7f70fe2 0x4b601687f31c4a 0x369a0a3ccc50fd1 0x1fec0aec02d0116)) (q (w 0x826104821c8433 0x14c4293808b1579 0x205c39086e50446 0x104c27384fd10ce) (w 0x13a464d85130036 0x17d40d14227805a 0x81c02880331b0e 0xdcc11387b704aa)))) (q (q (q (w 0x8a661b843d09ee 0x89a14dc5f51b0d 0x35bc3db843d190e 0x2343db430f8536) (w 0xdcc11482270647 0x13dc21e8c37061e 0x1fec2d88abc844f 0x219c372841309ce)) (q (w 0x29bc114c02d09d2 0x318c1bd84e70a26 0x5fc3f7430f89d2 0x8540d1432b8ef6) (w 0x318c56b829b061e 0x184210ac4f309d2 0x318c10a84f30b9a 0x6c56d421589d2))) (q (q (w 0x85427989a30766 0x4f46468142861f 0xc3c50d85f905b6 0x13cc00d8d870766) (w 0x157a10ac21509ee 0x11bc30881430066 0x13cc00d8adb0c1a 0x85421c843d09ee)) (q (w 0x51403681628067 0x2fcc04581711c6e 0x1b60168cbd0cba 0x1edc40b89751715) (w 0x1eda16dc02d0a62 0x13bc0d18cb100da 0x3f40198a1b1936 0x2d41b980ad027a))))) (q (q (q (q (w 0x6c2fc846f0286 0x13dc10a84f31b0e 0x229471b892080db 0x2c06e8c0702c6) (w 0x1b41138b9b0346 0x2d401780b306e6 0x11bc09e814301fa 0x13dc277801b0bf2)) (q (w 0x361c0198a1b042a 0x30da017c02d09e6 0x8546c3802f0bea 0xce0168742805f) (w 0x2fca036c02d1431 0xb443340ad805a 0x8560168b8a81bb 0x8a2113c02d11dd))) (q (q (w 0x8a62798ac1087a 0x326c0458cab0489 0xc3e0168683116a 0x16fc11185891499) (w 0x13f4390830f0fe6 0x28840e485210f6e 0x13a431c8409034a 0x14c41d984130036)) (q (w 0xb411484f30c22 0x79c70086608447 0x1f242d7825311de 0xc3e016825b09ce) (w 0x95c03a8d7f1579 0x38ba1a9c4e709d2 0xd4c64d830f040a 0x85412d82670f6e)))) (q (q (q (w 0x14c4306802f0826 0x88c64d84f30c22 0xb443386e50fda 0x2442111c229102e) (w 0xb6442f81a313be 0x197400e430f8c72 0x148418787b710ce 0x88c28985110a9e)) (q (w 0xbc27388070fda 0x326c279860d0c22 0x10fc3f0401d805a 0x254412b8521149a) (w 0x206c2af80750112 0x5f465c806511de 0xecc2748639020a 0x197436384e7100e))) (q (w 0x8942c4825b10ce 0x9cc27e87210b7e 0x14c41148c9b042a 0x6c20984f30c22) (w 0x1fb416d8791005a 0x205c20984f30c22 0x760178229003a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(3,1121498574078812295),(12,1581239),(13,2072799),(14,136904164647104),(19,113812004331655),(21,136349642924089),(22,129),(24,6752269527285920596103),(25,1441214007528063023),(27,15975961337305821478959),(28,708163969235181989925675720736),(29,34155954825249060334985233),(31,74962256293718160636829871),(32,75566534713555744942579881),(39,108208011494538642077917263),(40,6494024117452704669832),(43,96768768655499),(44,108208011521562439939965007),(45,67103279127421206809239691),(48,8191291231262745960587),(49,9298280541413661024423),(50,8596943917059722706966),(51,287),(53,16979796113),(54,7600896313664087523350),(56,8634112159971266789426),(57,13873068553797801017460),(60,14352854951277199802385),(61,12322888955985366491143),(64,9596829718),(72,62870636662092568835793031),(73,999920627204333703),(77,1932092624492707862),(78,10552501480542980923424),(79,75566534537898315903877262),(80,136903627759817),(81,702645112874147868),(83,1058448728514576526),(84,623997346519053198424234623148),(85,1135044011470151856),(86,43433863675926),(88,265739867953274902),(93,927847086555775009),(94,76473708675550947574030365),(97,960732746783178471124440047654),(105,999917877820833878),(106,121509860958351),(107,11437373171306787553299),(108,1612345298024603689),(110,428),(111,9298240005715929276480),(113,131945757794336),(115,75264524660122166715080909),(116,64987511238522682488291475),(117,106113677058071),(118,16174817425),(119,76171181910646615310467088),(121,7969808679346547925142),(122,1053968769124950074),(124,1053968768856514614),(125,172634801659954),(139,118477903405421912725274630),(141,9224430507025579278504),(149,8597218666330316988586),(150,1080969474155085872),(151,614088989837314325567086264472),(152,13577920662914649129008),(153,76170997641370311213834382),(154,136905372819687),(155,76171514118675878886400139),(156,576519582752784426),(157,91277847448039477437923375),(160,14905446625006609326090),(163,927847086824210465),(170,9335137998015014084814),(171,932351236476379278),(173,2072811),(174,43433863675930),(176,995414275643351176),(181,157232310468630),(182,157232310468622),(183,157232310435854),(184,157231907782670),(192,941366134459211823),(193,108203325476540737525309487),(195,106114617417881),(197,106114214764689),(205,222104838832168),(212,31131758528153741401669642),(213,13208413748962376736809),(218,14462490573459618586630),(221,1080969473349779489),(222,788223404620783751),(224,1085489568873054241),(226,8892330528966606782480),(231,69823804979453883109982342),(241,127006882013353),(242,74962293209700666021634190),(244,1499200),(246,136355549880457),(247,75263786691263530299261072),(252,16979959872),(260,623994324019996187068288327853),(261,1666460512773005362),(262,1441214007527989280),(268,113252852039706),(269,8633859946850014077069),(270,623994324019996187068288327850),(275,2147663886),(280,7674638263315078430856),(282,105560699953184),(292,76473782548158868056817844),(303,118210050842771),(304,14905478146905801613352),(311,132504104468526),(314,127005875372078),(316,33851841631294956146851856),(317,33852284366665173325643792),(327,172627285418010),(329,13893034119),(330,105563317280823),(332,8892371075658583056529),(333,136903493329049),(335,1612416773058781282),(336,12215058455),(337,8634008573885799587975),(338,1053968769527603264),(341,1318502717786347765770225310580742),(343,9150422813657874776121),(345,2596455471344333240213639438614566),(346,15975456864322057404433),(352,118209782390931),(355,9150634525730845032608),(360,534850550383464911527149207686),(361,1040455770481967273),(362,842268247806033966),(367,132504104542361),(368,1378133375638200343),(375,1139548161054572717),(376,1116976278525190177),(382,157239759601690),(395,74054897778660493487399062),(396,623996742093032377854448730280),(397,1121523315305406631),(398,36269877760486248263516184),(401,79724190720046),(404,316944990999682051575329800210),(405,1035933477075992609),(435,10551929466764516515865),(436,70373106712624),(438,136905372786841),(440,614091105900306089425726202024),(444,8486434621845811880075),(449,136343267500057),(451,71032878224385271357874344),(455,1139532216189706439),(457,1085462629361762350),(460,8523395679932774555783),(467,36271648864106050285371436),(469,10201079841),(470,995409880751014030),(472,106115422871712),(473,16711819465),(474,8892172917275381571719),(477,1288131758478589966),(478,7707625170971742303089255634182201),(479,12282372128),(486,12282200097),(488,1080969475833340048),(491,1504253408134668358),(495,999912930488664206),(497,139104395845792),(498,999920077448151193),(499,69823804979453883109982376),(500,435806883542358030672054009992),(502,824229104512663578),(503,69823657405504043890573454),(508,1504246261309063238),(509,1504246261309063182),(510,8633913992795529773222),(511,1504245711217672206),(512,76171514195260714602135752),(514,1000363755068018761908720402476),(516,136901748514982),(525,1058442681200550027),(527,626472924403003990072066957488),(529,116562259992721),(532,3547423),(536,136903627767968),(537,69521425955105635693109454),(539,122060220375185),(541,999917878961766557),(543,53171716140775940716398939242125008902),(545,3210107309380807507974),(546,14020088512495348850715),(550,69521425955103986492752072),(551,1139532766012219537),(553,9298240006267967332527),(563,1085495068377948360),(564,113259563843727),(573,1540279456911474710),(575,1932092074401251350),(576,977399330801049742),(577,9150449853955188408377),(579,15828342356412694454294),(582,9335174030109829619916),(587,9261387053816064991401),(594,299616854535100679027463176198),(595,8855437070510163378320),(598,999917329071677587),(603,623997044324487282064853745838),(609,139103993274521),(611,136903761952921),(614,9150666030035837517881),(615,12886081569),(616,490943492311810076),(618,25994783138088232987738118),(624,38689574294818503111663663),(625,11806479223652350353440),(634,132505044123808),(638,3383424),(639,1080977167783157775),(658,72544183090809514660061227),(659,8560329705974331482318),(661,968388829588406417),(670,106114483224721),(671,37783396483989687744757812),(673,100616656707630),(674,297139463225581012236298698758),(676,1135039612953878729),(680,1085489569947058336),(682,619041354937035047491360899232),(684,132505043935377),(685,1058448728514551943),(686,11437526291493953937430),(693,1116998272919207993),(699,1062978719843836079),(701,172627285393437),(705,1085489569879908491),(706,120960172171417),(716,33853944816841031007174696),(717,96768433111086),(721,8634125667475641458857),(723,85771571175457),(726,596754201993319784273983955086),(727,96768432398351),(729,1121528814138876111),(732,824258249356419210),(741,927820696665718806),(752,61484056360821860128728594972676866118),(759,112443752373287389384572978),(760,4362534944),(761,105563586428961),(763,1139532765005586585),(766,6775032976425482109485291602706449),(771,1121528812326477993),(772,999913480177328281),(775,136904768684149),(783,1612416770911297606),(787,594282250333222840224126910603),(790,72846525437937515333279914),(793,1288072925815160849),(794,10469515297),(795,3473536),(798,1085489569880162446),(800,37781330205429911982964758),(802,32038452901873012317683722),(803,11806956639300933394464),(804,213856219643910),(805,69521425946094037854437510),(806,216055242899462),(807,213308745809960),(808,222652312666118),(809,224851335921670),(810,224853617901608),(811,70376529477682),(812,3449143),(814,3514655),(815,3547451),(816,105563586494497),(817,102266863739049),(819,777458383382388615679209488424),(820,56220806644819972243849238),(821,216057524879400),(822,4722830383870988599310),(823,5608458752491461664792),(825,9224457534123116609745),(829,139100771516449),(830,702631914573660174),(831,68727597834347),(832,220455571390504),(833,3539072),(834,7504798598752546588746912274677800),(835,3186983),(836,16980361403),(837,3186987),(839,162179173138438),(840,1139532766012244125),(841,32038452888361113923944458),(842,68727060570129),(843,16711835794),(844,1121518363744641169),(845,932341340871794833),(848,576519580135383087),(849,64986847178267221757755536),(850,1135012669683630113),(851,9261351021170822717648),(852,3186995),(855,3383607),(856,3416379),(859,3547447),(860,1121510117407400081),(865,13208332681418425950255),(866,136355079839911),(869,1139543212648267957),(870,3547457),(871,3318099),(872,28110587807869520008265734),(873,1441220604597829680),(874,891425031574052344718489616454),(875,106114617442461),(876,923324245609709713),(879,62266394973584953698418714),(880,1020135437826175645975857856537),(881,3481935),(882,3514703),(883,9187410899393808179233),(884,3187027),(885,1288077325875019802),(887,3449175),(888,3514711),(890,1044962122311065775),(891,549710062648836114465542234251),(892,576509136654090295),(893,1126029664449683595),(897,136905372786903),(898,3449191),(899,1121518366966161565),(900,1139543211775819936),(901,14832083065),(905,1121515067424448672),(906,3416427),(907,3481963),(908,927841588460568591),(909,1117005966950203407),(910,492749472607348385689250130003689879191592),(911,122059280818321),(913,576496490189815840),(914,1126029114627145771),(915,1139547611097399503),(917,136345415245849),(918,1139548161323180237),(919,13872514559909296537625),(920,3449203),(921,576519580135317530),(922,117277610995353481178775569),(925,205060126621702),(927,1824024375511933004),(930,76473192009125538680750227),(931,623996742093032377856596467912),(932,113811332997265),(934,623996742093032377856596476104),(935,68727597858924),(937,136353803870233),(938,126455515504777),(941,70373106647072),(942,9298244509318241452204),(943,576529479565672540),(944,3440768),(946,70372704010266),(947,544971292731113504),(950,792356585258758943291015036960),(966,1581110),(978,911198831170329078187952701488),(985,819750799357165583),(986,14832836817),(988,999917878962036893),(989,623994324020014200917109104779),(990,842273747377684630),(991,4787230567801684267853193982386351),(992,842273745901011078),(996,117659959230487),(1005,12618689922693643943958),(1013,8486466157489234174016),(1028,1288055334098911249),(1030,118211460300960),(1047,8486322008206566809616),(1048,8634076139426289926282),(1049,69520835551190734189486122),(1050,69823362217046124644319377),(1051,2629919),(1052,842269348726947979),(1053,100616858042534),(1055,3449209),(1056,3088705),(1057,13872496542763753201752),(1058,3088695),(1059,4722911482202137485337),(1061,3481959),(1062,576519583088295974),(1064,544999334170386520),(1065,9150666051479267770566),(1066,1540331134025130054),(1068,8191331766408306016398),(1070,108203325476540737525571663),(1071,1058448728514674830),(1072,11142297321521979711530),(1073,100617059221639),(1074,100617059246215),(1075,3506304),(1076,13577366650333239771216),(1077,85772108693537),(1078,12282380311),(1079,819734300642893839),(1080,208915598876780),(1082,113812808974422),(1083,999912930018467982),(1084,11437526296992653131814),(1085,86447494099214436525146126),(1086,72846414748457629229113520),(1087,111225787599529898595065903),(1089,1139543212648243401),(1090,1040449725315334286),(1091,1121528812796190873),(1092,16712007833),(1093,132505648357536),(1097,14363025559),(1098,102814874558598),(1099,32340795046248860879224838),(1100,3099395317540793450536),(1102,1040449725382910154),(1103,139102113759385),(1104,16980353224),(1105,3481903),(1106,12483526683),(1107,4612231002365173891104),(1110,2547999),(1111,12953321521),(1112,98967926169768),(1113,4722830383871055749134),(1114,3547439),(1115,1396148323769171990),(1116,3416445),(1117,136905573982361),(1118,932347939015483531),(1120,175926222913568),(1121,292760366205812750),(1122,213310893555784),(1123,2048215),(1124,842269349062525062),(1125,10200997911),(1127,2048207),(1128,139104395960529),(1129,1139547611097448664),(1130,8855473083357954695207),(1131,1135043459364593742),(1137,67103057766500568564629638),(1138,1121523315976364201),(1140,1288113062150406158),(1141,113813212414112),(1142,7932924208295196278922),(1143,70370891841550),(1144,1040432130981970062),(1147,68723839205408),(1148,8191327264458348617875),(1149,10469253137),(1150,68727597629496),(1151,134702658117778),(1152,1288061931168702486),(1153,1035913683047768091),(1154,1035930179346415643),(1155,576491542320398358),(1156,999913480378474635),(1157,8634112159968179781670),(1158,3481969),(1161,623994324019996187068489908396),(1162,3408000),(1163,100957481266335730660638790),(1164,8634076139426088599690),(1165,208915598876764),(1166,576493191587774490),(1167,126456051392551),(1168,70370891874326),(1169,576527279736946744),(1170,1058448728581857422),(1172,1918659564040838266886),(1173,32340684347767820887670790),(1174,3416435),(1175,562985691509047338),(1176,11142315338119445266446),(1177,999920078052557007),(1178,9150639008432972570679),(1179,69521425950597084236365958),(1180,126458401448087),(1181,1666400589724663858),(1182,8633913992245169733770),(1184,1396148323836420118),(1185,1116976274834137143),(1187,9150639005139001606187),(1188,132505379938511),(1190,1126029114626760843),(1193,70376529608786),(1194,1139543212648317098),(1196,96218677321870),(1198,70372704010282),(1199,1612416766616289350),(1200,1288115259294613518),(1201,132505916866767),(1203,1080959577744744497),(1204,1080969473349263407),(1205,1711436585461702748),(1206,8389599324),(1208,9335137998015013798062),(1211,576519580135342127),(1212,563012080190742560),(1214,9150670557827942711496),(1215,134704738697416),(1216,544997684231733304),(1217,14564384972),(1219,16711885004),(1220,614091105900292574227858055366),(1221,576487143736950822),(1222,68727597793372),(1223,14832787602),(1224,70372703944730),(1226,14228791503),(1227,1914056233065988110),(1228,138554573168849),(1230,238053864243226),(1232,1085468127255675049),(1233,16174973137),(1234,12953444497),(1235,122060287877280),(1237,12953428128),(1239,1139543212648243404),(1242,1288077324331466777),(1243,100617461899411),(1248,62126769430560),(1249,1121518367436062870),(1250,70372704051226),(1251,1441220604597829664),(1253,15906717917),(1254,139104932995265),(1255,13356005721448725102666),(1256,1121528813870252208),(1257,14564294809),(1258,71636529450421298123645070),(1259,132505110650929),(1261,9298244509318241820880),(1262,72846414743953479778762928),(1263,14027415695),(1264,1040449725517127830),(1265,571996610649976672760817434798),(1267,9335178530411660304589),(1269,1085494518957400233),(1271,999920078052401309),(1272,1121518366428995729),(1273,972865490711117847),(1275,139102114029721),(1276,12618608822715979259926),(1277,1288131758478589974),(1281,576490992228941846),(1282,69521425955105635693084872),(1283,1288108661419540502),(1284,69521425946094587946287304),(1285,16712106199),(1286,136903963369680),(1289,8634076139976448901318),(1290,130307027828941),(1291,13208413754460270772294),(1293,136904701575337),(1294,8560329705974331457736),(1295,307042983687456023622700843014),(1297,9187514494833246453960),(1298,1396163716999209010),(1300,157240296472590),(1301,1040450275608510671),(1302,93469629595694),(1303,1288072926284955665),(1305,1288142746280001558),(1306,76171219020329538498928782),(1309,1085489570752209041),(1310,122059549286545),(1313,916151798998420677817390448690),(1314,1288072927291637782),(1315,10470162465),(1316,12953485457),(1318,9224435015574619824334),(1319,76171551088751611135893706),(1320,70729023460508926341406892),(1321,792727003308638254),(1323,1139547611097522381),(1325,100954161410922488376451086),(1326,576504185160417297),(1330,96768432914478),(1331,576509136654090262),(1332,13356163207),(1333,132506050601113),(1336,864770297587572761),(1337,14020647011082321240156),(1338,13208350699117685170255),(1341,8486322025807343861928),(1342,37480832969660159670714408),(1343,9335178537559157080281),(1344,113652604392412726822567977),(1346,999917878962192582),(1348,15772401851),(1350,132506990485680),(1351,8191327264457341984921),(1352,132504104468625),(1353,12323366372182095224911),(1356,16712007884),(1357,9150666051479267508390),(1359,9224214310052061986962),(1361,842273747645841542),(1362,139104932733135),(1363,132505916858528),(1364,122060220801225),(1365,1040453574210543817),(1366,203426094538802),(1368,8560329705972183711912),(1369,127005875159175),(1370,9187519002281500024982),(1371,188022327394323),(1372,9187564032779745624237),(1373,136903762043084),(1377,136905372664009),(1380,139104932921525),(1382,13208918154320001294415),(1383,1612416766616059942),(1384,108208048433055081739894822),(1386,16980467934),(1389,76171514195260714266558664),(1390,75264192524144450668519590),(1393,1044962122311327951),(1394,69521425959608685430431946),(1395,1288129554824822810),(1396,14430101705),(1398,9187564044322335940742),(1399,9335174030111171772494),(1400,1085496716772614289),(1403,12323073621713641726031),(1404,139101174333608),(1405,16980123816),(1406,1288072926284922897),(1407,1288077325875019790),(1410,121510599155912),(1412,9298244509318241714379),(1413,9187564043225576104141),(1416,132505111232685),(1417,132505111371949),(1418,121510196502728),(1419,13355924648406880313355),(1420,8523373161384344993938),(1421,972895730905047175),(1422,9150666051479267893455),(1424,1121515066753458342),(1425,130306356682952),(1427,74962256293718160435437736),(1428,15975704559003095130154),(1432,1139547610493059240),(1433,1139547609822265504),(1434,1504246261309030447),(1436,1121528813870399686),(1437,136903761993935),(1438,138555177017560),(1440,138555177107636),(1441,972877036053012630),(1442,116008611299462),(1443,116009685147786),(1445,1116992773347090489),(1446,1058448728716075162),(1447,96768767647759),(1449,1116992771535577142),(1450,224854087524358),(1451,11806479223652350337056),(1452,1747432393037717551),(1453,14832697501),(1454,999917878492332189),(1455,11806492703664101392409),(1456,1819489987075645487),(1457,1126002723327918234),(1459,1085463728873414798),(1461,8191286724913870004363),(1462,8486322025257252274310),(1465,1085463728604979342),(1467,8892389111500186714283),(1469,999920077448151185),(1471,12953387165),(1473,932325396946477190),(1474,1040428282691272873),(1476,12953542824),(1478,128658364219558),(1479,72544146395566073649102998),(1480,1288061931168702478),(1481,15975704609030874193934),(1482,8191327264457341853834),(1483,9335169526511208620205),(1485,98416425255046),(1486,9224214310052397531275),(1487,127005875363990),(1488,132505178595344),(1489,1396148323836420134),(1491,9187564043223428407462),(1492,1040455773166624934),(1493,117657945956491),(1494,11142090152090762821673),(1495,105561706594336),(1497,11806479192864816627729),(1498,1062978720112394410),(1499,1121528813870244013),(1500,9187564045425672847533),(1501,1040450275608486038),(1502,94912114086817258168262703),(1505,127008760782983),(1506,4726370957172189611122971573862534),(1507,1121528813870399654),(1508,121510062317725),(1509,8191349783005838442653),(1510,999917878760824992),(1511,1130528314731618442),(1514,15704318051),(1515,1049465171377447046),(1516,70370489188366),(1519,1035947225669755014),(1521,16980467919),(1523,1121528814205788361),(1524,1126029114627170474),(1526,113259361722383),(1527,12322888959833724805134),(1530,927843788289327131),(1531,1080966175620202523),(1535,927847080649941007),(1537,164378196393990),(1538,4722848400468722704410),(1539,1004405533187612826),(1540,8523413693231168536710),(1541,1139539913509036205),(1542,990906280922316953),(1543,990906280922259601),(1549,8670987641421523443850),(1550,1135044011403034791),(1551,9187577554024525258919),(1552,842273747377504394),(1553,9298158931028374454428),(1555,106115422888111),(1556,1135012667334762560),(1557,1040455772025577647),(1560,9150548933144977547322),(1561,1040455770549117063),(1562,6494042137350181625991),(1563,14228791441),(1564,96768768532615),(1565,127005875372207),(1566,100617126535334),(1567,9224457533572756398253),(1569,9298280541413661114535),(1571,1504311682318065711),(1572,13577348635934797389872),(1573,1121528814205984944),(1574,972891882144399517),(1577,13355929156955920621615),(1578,1121523315976298665),(1580,5091464235976343886985853390094470),(1581,8892389088408227872910),(1582,1117024664621293736),(1583,106114617516192),(1584,1612347497450889254),(1585,1080981022584717456),(1586,1117021358502240355),(1588,70428415494743934782554318),(1589,16443400338),(1590,102266863780006),(1591,132503030800430),(1592,11437233557518913028111),(1593,132505177284623),(1596,9298280541963685331113),(1598,9150512907648506642489),(1599,111610229284998),(1601,132504104632497),(1602,1121515068162900149),(1604,8191345279956504141984),(1607,927841582420713487),(1610,14832787611),(1611,106114214731921),(1612,1441220604597764128),(1613,1826894),(1616,8744810635517526139046),(1618,614090803558139187331616596134),(1619,13208337187767973437478),(1621,131945757810735),(1622,9298244509314483322985),(1625,9298194954321929101383),(1626,12282405014),(1630,3506368),(1631,12483748006),(1633,9298276032309361516649),(1635,508942495779250208),(1637,75566571647587284057178284),(1639,16912425077),(1640,1288072927291588630),(1641,16712007861),(1642,824250001408475270),(1643,1121523862846480534),(1645,9150639029324163661929),(1646,1135024761962668118),(1647,10470252679),(1648,85772310077578),(1649,7600851288121161212048),(1650,1058442681200779430),(1652,118209782366361),(1653,15772344507),(1654,842273747646120104),(1655,138554908500148),(1656,12953428121),(1660,7626800101776549144912080545464376),(1662,10201727009),(1664,75564763632450092364177562),(1665,8671005655820032925834),(1666,4362469408),(1667,842273747176317063),(1669,12282093703),(1675,16322417233370934451429382),(1676,1085497266461343889),(1677,127005875388591),(1678,1040434330542112918),(1679,576496489585704977),(1681,1040437628540108969),(1682,138555177099433),(1683,8154433755417255608473),(1684,999917877485445273),(1686,62476251402708055010567876863376916520),(1687,12953452697),(1689,102266863665299),(1690,10469466139),(1694,75264524642109965081100456),(1698,1504246261309030414),(1700,1139532766347731089),(1702,9150620988537844391975),(1703,1085495067438088337),(1705,12322888959833657655343),(1706,1396163716999208998),(1708,1441222253865263129),(1709,1819518574713471015),(1710,968358042658816138),(1712,222654258888719),(1713,59822521210098784730594229708680224808),(1714,121510598779033),(1715,1035911484024561697),(1716,8744693534779314937998),(1719,98967926202513),(1720,127005875183751),(1721,1504313881341321230),(1724,8191349778607792300230),(1725,9224430507023834407051),(1726,1914089222441812010),(1728,824255500577259655),(1729,213858971246598),(1731,16712106137),(1733,132506990280849),(1734,72844680538322124993282214),(1735,132503232192687),(1736,118761148645521),(1737,118761215754333),(1738,122056328028305),(1740,175934746624056),(1741,999917878760439953),(1742,213858702778378),(1744,1085488470905446604),(1745,1121528813266370720),(1746,122060555886737),(1748,13872496542763753201720),(1751,576522879072731153),(1752,891425031574052344718489354278),(1754,1085495067438227601),(1755,767614100285683728870908674075),(1756,2029376059480614297610),(1759,4722830402015615115286),(1760,1121518366966251680),(1761,1121517817142968477),(1762,1121518366965891229),(1764,1139543212648169648),(1765,120960172171409),(1767,132506722099376),(1770,1414189110826254383),(1771,132503232192657),(1772,9298280541413661106343),(1773,837770148085883052),(1774,9335174029561080225960),(1778,1010267275345448851108805279782),(1779,7261399777570449922909246547361830),(1780,2398310943704054120463),(1783,12282282007),(1785,9187564038278176047261),(1787,9187514494833112236232),(1788,9150404801458388541468),(1789,11437801047356919398438),(1790,10551929466763845304337),(1791,1288129554824822798),(1792,12550733981),(1793,1950129011758071840),(1796,136904701575369),(1797,19646963250823611354791942),(1798,96768164479022),(1799,3288653839),(1802,12214525975),(1804,33853944816850376856051752),(1805,11610996782),(1806,136905372786861),(1807,11142045110595588571147),(1808,1441222253865271325),(1809,932341341542989959),(1810,1080949679992610849),(1812,74962256293718160435380270),(1814,16443080872),(1816,3408064),(1817,136343804387383),(1819,12886179873),(1820,1121528812259319953),(1823,1053947876390813729),(1824,10551929466763308433433),(1830,9150404794861318774800),(1835,1396163716932059174),(1836,15975704552955713871886),(1837,132503030833198),(1838,79169199677487),(1839,1666400589724794930),(1841,12282150951),(1842,14362787863),(1843,11142342363015744405542),(1844,134702188298408),(1845,9150269686871960772624),(1848,9187564043226314358990),(1849,1085494515534741673),(1850,8855491110951476633678),(1851,16711876789),(1853,1139532765475348633),(1855,13208350699117684908079),(1856,1058448728514699406),(1857,1058448728514699409),(1859,1504245711217672239),(1860,106114952986769),(1864,927841584635559959),(1868,927843781712404495),(1877,1085497266461581488),(1895,136904768676044),(1896,1121528813870309583),(1898,1121523864994111639),(1904,13824811023),(1906,136903694917843),(1917,139105067278568),(1918,9298244509318174482601),(1925,76171514195260712253055156),(1934,1040455771018895529),(1935,9298240006267967332522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc389822d1c59 0x13cc30684f7003a 0x5fc0be8768803b 0x1de434a8816805f) (w 0x6c3f682159036 0x311c3db42239346 0x5c2114c28303c6 0x1b7c03f886b13e6)) (q (w 0xd4416b88a501de 0xdcc11682290346 0x13dc279841309d2 0x19744d18c9b100e) (w 0x88c00c88670dca 0xb4288801b09ce 0x5c6293804e81df 0xdcc12d85c50a62))) (q (q (w 0x1c140778a4d102e 0x18e427e87610e42 0x74273841309d2 0x88c4d189991936) (w 0x3be016801b09ee 0x1cd2111c02d14b9 0x172c36381111b06 0x201c111881909fa)) (q (w 0x133c00c87ed005a 0x139c00e87790032 0x1f7427487fb09d2 0x219c32e8dfe8447) (w 0xb7c0d142db805a 0x33f43d3835106aa 0xb6c0bf81770fda 0x1fec273880700fe)))) (q (q (q (w 0x88c27480ef18c6 0xd0c3d340ef8ef2 0xb44778177099e 0x139c077807f1cca) (w 0x1942077cc9b0ef2 0x28bc1fd819b0096 0x9c4085811116ae 0x1b1c32e86e504d6)) (q (w 0x13f4433875b11de 0x1de4267802d00fe 0x104c00d88191036 0x7464d80ef0032) (w 0x643f684e7100e 0x336c412422381de 0x46c2d78d7284e3 0x6840ce822b045e))) (q (q (w 0x13a431c8a4d1226 0x10f464d84130036 0x31740b8411b8446 0x7427384e9033a) (w 0x46c40b87610e0a 0x10f464d88670dca 0x13a0b8c02d0446 0x1d84382801d09ce)) (q (w 0x219c372811b102e 0xb4111843d1936 0xfa4652821a8457 0x8c0f580b900a2) (w 0x158c0f686c50736 0x13a4115852710a6 0x10f400e84f709ce 0x1b9408d82230872))))) (q (q (q (q (w 0x3512011c02d10ce 0x158c1c081eb0b5e 0x139c274852710a6 0x326c21c801d0826) (w 0x8c1158223087a 0xb443386e502e2 0xf5c1ec875e8047 0x22432986dd122e)) (q (w 0x1b941fc8d45008e 0x1882028c02d10ce 0x11d447e82cb1a5a 0x177c540844700a2) (w 0x1d4439885e712a6 0x13f43b087210e82 0x201c40c881b102e 0x8c61b84550a16))) (q (q (w 0x74111843d1936 0x159400d84e70826 0x760118513005a 0x77415b82fb0ccd) (w 0x1461408ce48047 0x247415b823f1405 0xb41b740b9805a 0x5c601686028237)) (q (w 0x17fa0f6c02d0c09 0xb4300421b805a 0x8ae01685c28447 0x1892117c02d0b7d) (w 0xb42e0423f805a 0xc3e016862085b7 0xdaa1a9c02d0c45 0xb42e24355805a)))) (q (q (q (w 0xdae016890686bf 0x13f21b7c02d0df1 0xb43414377805a 0xf5e01687608737) (w 0x18da1edc02d1229 0xb449043e9805a 0xfc60168b5e87d7 0x254a1fcc02d1099)) (q (w 0xb43b243fb805a 0x109e0168d58883b 0x257221ac02d12ed 0xb44c54439805a) (w 0x11be01688b288ab 0x1382238c02d1321 0xb467c4473805a 0x132601689c488fb))) (q (q (w 0x248a269c02d0cf9 0xb433644df805a 0x1396016876c89c3 0x380a276c02d0b95) (w 0xb439144ef805a 0x13ce0168e2089e3 0xca227bc02d1239 0xb46df4329805a)) (q (w 0x4e6016813889f7 0x299a27ec02d17b1 0xb41f64521805a 0x149e016865687db) (w 0x36ba2a5c02d0dbd 0xb4032454d805a 0x155e0168c0480cb 0x2eba2b0c02d108d)))))) (q (q (q (q (q (w 0xb468f4563805a 0x168601687328af3 0xda215ac02d0569 0xb421f4369805a) (w 0xace01682b2887f 0x1a822d8c02d14e5 0xb433445bb805a 0x16f67268772805b)) (q (w 0x3be28180ef0a11 0x205c40a81fb1ccd 0x12e418b45bf8fba 0x18e445d8ce90242) (w 0x170632c83d6862f 0x88a2e1ccad0445 0xc0c2f845c58bce 0x17062e082ec8b8f))) (q (q (w 0xdaa2e5cb4b09e1 0x14346be45f9856e 0x113450245ff87d2 0x22d41cd46018c72) (w 0x15d62ba861a8c07 0x172665085c90a51 0x15d2302c2b71cad 0x20622bac3350c56)) (q (w 0xfe43ef4621931a 0x185c1fe46238fc2 0x375440a46258c2a 0xadc30a839b0cbe) (w 0x18a630b87dd0f96 0xd5c312828315f5 0x6943f686290f6e 0xadc1b582ed060a)))) (q (q (q (w 0x20641cd86b70f96 0x201a314c6170fba 0x7b424c8475091e 0x17a422088990626) (w 0xb24154820b0bc6 0x185c31c8c6d05e6 0x205428680190fda 0xe840d283810c2a)) (q (w 0x163450b8c6106be 0x4c428685330b1e 0x96c3318b271026 0x243440b88150a26) (w 0xf6c49683e91096 0x185c40c83d7107e 0x15c66a41318c2a 0x204c2998c61034a))) (q (q (w 0x20540988c391876 0x20641f4884b102e 0x4c607e86290c2a 0x643f682671651) (w 0x7ec40b80fd0c52 0xe6c40a81310f6e 0x4c630a86170fba 0x1eda1d0c53318c1)) (q (w 0x640e487ed0b7e 0x36dc2ab4475834a 0x6fc57c448f83f6 0x1fb424787b706ae) (w 0x11d43e582b710f2 0x20540d283a11026 0xe6c35b88b5102e 0x185440c83e91096))))) (q (q (q (q (w 0x1eda2c6c6170fba 0x6740f5848f0c4a 0xe844098a9b0a52 0x22d440b88150a26) (w 0xfa4425839b0d6e 0x1f2c15b86151032 0x1f74098858d05ee 0xe04069448f8c2e)) (q (w 0x285c2f1849908ee 0x34e31c850d1302 0x7ac2d18dd50f6d 0x34c4098a9b0a52) (w 0x18a415b848f05c6 0x4c42c682f70f96 0xf6c32f884b125a 0x144c40c839b07d2))) (q (q (w 0x1f7430a8817102a 0x53c32640d38c2e 0x7c434680c509ee 0x94c61981b70016) (w 0x144c12d81d700ae 0x1edc0d285150c2a 0xa8202bc6170fba 0xb7431c8d351cf6)) (q (w 0xfa4486835f0826 0x132440b86170fba 0x14a4298843500ae 0x2e8c17481a50026) (w 0x1adc15b88150a26 0x185c3ee86150736 0x17bc065873a80af 0xe9c16d41318bc6)))) (q (q (q (w 0x1ba422441d78456 0x116c39b81150457 0x177c2f185ef0262 0x68a098c1d70ace) (w 0x75e16482fb03f2 0xadc0ff81f70261 0xf6c49683e9121a 0x187419284c9018e)) (q (w 0x197c15b85fb102a 0x145430b87dd0736 0x18542898c5503ae 0xc940ff8d9c8263) (w 0x2bec3f6826d0c9e 0x31540eb813103ba 0xadc30a88150a26 0x185c3ee839b0cbe))) (q (q (w 0x24c40b485568263 0x205417181310f6e 0xe6c45a82b70c2a 0x94a098c6170fba) (w 0x1f7412d81f981f6 0x159c19241ff8c2e 0x163c32a873d0bde 0x1edc0eb81ff05b6)) (q (w 0x14a4298854f086a 0x4c417681a503b2 0x2054289861d00ae 0xadc06985fb102e) (w 0x24341cd865f0d6e 0x18541ed892d07d2 0x168a02bc6170fba 0x39fc2af87b703d6))))))) (q (q (q (q (q (q (w 0x182c30685310772 0xfa442580d3102a 0x15c409820b0bca 0x18541ed892d056e) (w 0x3bea02bc6170fba 0x3772098c0d30a62 0x69463681d7833e 0xfa4425813118c2)) (q (w 0x185c30a88150a2a 0x4c602b87cb01a6 0x185c30a860308e9 0x4c440980570f96) (w 0x1224290880683d7 0xe0407e8b210932 0x7ac29782f718da 0x15c3e581311026))) (q (q (w 0x1854289861701a6 0x4c637880dc80af 0x1f843ef8e7f0f85 0x1f1415b807083d7) (w 0x1fc473f87c483ff 0xadc2ab420b8fde 0xb6e64a849284a7 0x179c48d84d1061d)) (q (w 0xe9e641837286bf 0xee6607801d1b49 0x303223ac01f0015 0xd45ad806f0166) (w 0x1be2738436806b 0x2ce0c78c8913dd 0x2d6c26c84251019 0x3ba059c18f0166)))) (q (q (q (w 0x63c3838b3b1796 0x2f43d7448989d2 0x5cc38440bd8fea 0x174429884de891f) (w 0x12641ae80bd045a 0x6c1ab85ab091e 0x124e18287ec891f 0x123c1ab835d017a)) (q (w 0x234459940bd8036 0x2f400d81731b46 0x312c1408d3c817b 0x1f4237448f833a) (w 0x13de71985f089a3 0xd5c05e85298fda 0x155e30a88148a5f 0x29ec0f882b70871))) (q (q (w 0x144c297848f033a 0x10e62d582dd0c2a 0xf5c48187051cfd 0x14c421c87b704a6) (w 0x14bc247835d0ba2 0xb742d586150a26 0x6bc22a44398aae 0x94c0fd89030acf)) (q (w 0x10e412d82810f6e 0x144c297848f06ba 0x155c16e85ab0c2a 0x1c446b185ee8873) (w 0xc0434086550e72 0x10e43ee448f85f6 0x81453d44398c2e 0xd343ee452f833a))))) (q (q (q (q (w 0x16362f887d68aaf 0x123a2c7c9030991 0xc140f8895517aa 0x18742da8355064a) (w 0xadc28880bd043e 0x1c141cd865f0d9a 0x155c2c783d70e62 0x2f61ab87ed06ba)) (q (w 0xbbc2f284930445 0x2a3429888191142 0x16ac70e822d0ba2 0xf5c41f80bd0872) (w 0x11b409e40bd86ae 0x87e2d48eaa827b 0x1e4205cc0b909f9 0xd5e3d382ef82ea))) (q (q (w 0xedc0b0435d89b6 0x182427c835d02e6 0x6c26b85f31142 0x35241ae416186ba) (w 0x177a0b0c1610036 0x7cc1aec50f1ab6 0x194437e8325086a 0x53c0a681af035a)) (q (w 0xadc05c836b05da 0x1cc41cd865f0d6e 0x59426443b787ae 0x1a40054165876e) (w 0x1a61468091017e 0x144a048c30911f9 0xede0058c090426 0x37221cc30506a9)))) (q (q (q (w 0x37c3fa446d88fe 0x25ac45c83da88ff 0x143e2c585fe89af 0x86a2abc413045d) (w 0x494431458f8932 0x9a613484d0824b 0x3845c184eb0821 0x2f32268c4851636)) (q (w 0x3f411384eb02e6 0x89a2d1c075090a 0x16ae03a85a981fa 0x16fe0b981630be5) (w 0x6402a804d0b56 0x168c230846509a2 0x121458d80e10016 0x168e03e822689a3))) (q (q (w 0x16ae3c5877302f6 0x134627584d10821 0x1de22d5c0190b55 0x168e2d5802f0b46) (w 0x16ae0178a710f21 0x168e07e81210b45 0x96c00c85ab0ac5 0x2c6c005805f04aa)) (q (w 0x168c3db80e1090a 0x38463f84d10242 0x134626884851636 0x134404784eb10ed) (w 0x3842428b1b0016 0x1342df408f9126 0x1740b1404d80aa 0x224a029c18900a6)))))) (q (q (q (q (q (w 0x13c202ac08f0916 0x60403e87a50b7a 0x1c84215842d0826 0x204208405d86ee) (w 0x14a43e54081879e 0x58e45283ea811f 0x384005801f0821 0x122c542837d07a6)) (q (w 0xf3e44984eb090a 0x140223ac0e108e9 0x15f431d44d1931e 0x13ac20884eb04b2) (w 0x2f3c275863a8a53 0xbc27245a39752 0x10b420981810f4a 0x5cc01641818856))) (q (q (w 0x60428189ef1512 0x282c1bb86c70e42 0x47c29487b70b46 0x265458a8463168a) (w 0x10441ef8425085a 0x2d1c1e78475081e 0x1214275805501fa 0x2652016c8930916)) (q (w 0x6542c2850708c2 0x73c02e8226823f 0x5cc04087b70a26 0x10b44ca846101de) (w 0x3f4268800509d6 0x14093811f0916 0x12140708055005a 0x38434b889309d6)))) (q (q (q (w 0x17cc029841080bb 0x22ec047404d809a 0x11942318585009a 0x10942168995162a) (w 0x17404b8b6b081e 0x122c0168005024e 0x38402a889309d6 0x13633182a6805b)) (q (w 0x1edc029cbed09f9 0x176083855c80ab 0x44c27988371201 0x341c204408182f2) (w 0x3be17184f081c3 0xb6515802d1775 0x47e4e380231931 0x16744d78b0b14fd))) (q (q (w 0x5fc2784127805a 0xf3e42583e88303 0x2272208c4b10059 0x2e4a232c02d0f6a) (w 0x12a442c447584ce 0x12162748395005a 0x18e42d78b631add 0x12a630c85128917)) (q (w 0x30d2268c3ab0fd9 0x9dc0c0427f84fe 0x139611682a68303 0x13ce42f8e8103a5) (w 0xba04fc211013d 0xe1a017c661086e 0x2b74296419d833a 0x29f20e1c54f0386))))) (q (q (q (q (w 0xe1e112826704c6 0x1b1c10684cd0be1 0x14a61b1843786ee 0x14e428c83a30435) (w 0x5560aa86ca8747 0x14b630881e70811 0x27a0aac1550491 0x2bfc3758075028a)) (q (w 0xba4456816a813f 0x2cd43728cbc82d7 0x3a0474184688493 0x157611d8b908a9f) (w 0x37409684710cba 0x1fcc71287ad0fc6 0x356c0d98650825b 0x168e0898a2505da))) (q (q (w 0x228c4988de908a9 0x143441245af87d2 0x1760d7805c8b7f 0x1d240608035017d) (w 0x35941f24035885a 0x141c5e48502817f 0x2fe0c480bf07cb 0x27a2e8c4e916f5)) (q (w 0xe04475409f8c32 0x180e27389c28bd3 0x39ea227c01b089d 0x13a42c146258036) (w 0x18a600d87088b07 0x2ca2fbc01b0bed 0x13a449940b389ce 0x18be6f98da28c57)))) (q (q (q (w 0x55231bc01b11a5 0x13ac4f141558c2a 0x18fe58c802c89d7 0x335a026c0190099) (w 0x52c23846439daa 0x195e12d8d048cab 0x5cc2f9869b0cc1 0x199608982268cb7)) (q (w 0x1ecc3be82530ee1 0x37432e816d1012 0xae417642538f6e 0x19b619488288cd3) (w 0x4665cf8119076d 0x22da338c0751451 0x2e9a33acd051c1e 0xf3c63046778392))) (q (q (w 0x3742ec809a879f 0xc24083856106d6 0x5c42ec82e88137 0x6941fc4107860a) (w 0x1edc12d8d8082e3 0x205c2688cc709e2 0x64c06042e98032 0x22c122825b12ce)) (q (w 0x1edc17b81a50eaa 0x326c00e8865023a 0x30401582e88183 0x1fb41f488a31a16) (w 0x35c4268402b8032 0x205c1bb86c70c8e 0xae0f4802b0032 0x19741b38d710f21)))))))) (q (q (q (q (q (q (q (w 0x1fec2738807197a 0x30600c87ed09d2 0x1fc55980fd1185 0x95c267877904b6) (w 0x1fec06087b716e6 0x13a400c81cd0fda 0x23da174c02b1a16 0x95c5b9825b099e)) (q (w 0x158600c87ed038e 0x69412289d70a39 0xd9c3c8811d05ee 0x212c2b087b70116) (w 0x3741f4865d1146 0x1fb43fd8813070a 0x742b0c0191036 0x139c403801b09d2))) (q (q (w 0x1c174802b1a16 0x25e42b08816800f 0xd9c3c4402b9036 0x5f401542e98fb2) (w 0x13a400e87b70f22 0x342c27388070036 0x1e4318ab3000e 0x1fb40038025197d)) (q (w 0x19c1b340078032 0x2e32012c8050f36 0x7345cf8a690ab6 0xae00380c10f6e) (w 0xe6c21484d11465 0x13a407e811d0032 0x1c68380c185ee 0x9141188bec839b)))) (q (q (q (w 0x13a41cd88b5003a 0x8c600e82308ab7 0x156c1188b1112d1 0x6943aa8021045a) (w 0x8dc00e80190182 0x296a010c1cd0056 0x326c12c827f00ea 0x1edc0e383b5040a)) (q (w 0x1c06e86e50042 0x326a060c02b09ce 0x139c1f4884b00b2 0x1c06080e10056) (w 0x95c143883a81c3 0x3040708d0b038e 0x1edc68180210f6e 0x13a4003802b0042))) (q (q (w 0x4143b44005800a 0x1b1c4e3881a800f 0x7c431402186ee 0x7c1df8256803f) (w 0xeac0f4401f838e 0x7e431811d003e 0x2c5a015cbf70259 0x12419340c1878a)) (q (w 0x36543cb40e1864a 0x1fcc71281bb02fa 0x6ee0228692825b 0x17fa0e6c4cb1319) (w 0x18e46bd42318566 0xc24081816a84af 0x302c104416b856e 0x62e0c58b7e8413))))) (q (q (q (q (w 0x10e213fc3f10579 0x1adc33a42878d8e 0x193408b43278736 0x2c0468068822f) (w 0x40c0564069830a 0x640b287ca811b 0x1f9404887e682cb 0x12c43898b7e8123)) (q (w 0x227416343ab9cd6 0x12c42338b05052e 0x222c5538551095e 0x2602163c4e70856) (w 0x1bc1ab43b58612 0xd0c2fc877086af 0x1f2c0bd81030756 0x21ac3c881730032))) (q (q (w 0x35840cd417b86ae 0xeae5548b5a86af 0xefe27384b30875 0xfc60b9817b148e) (w 0x5dc3c0896d0f05 0xa2420d8d5c8877 0x139c25985070a56 0x2e474c84fc8837)) (q (w 0x18ec20d861a8173 0x2e2445280b90f6e 0x3f42568d911a52 0x12cc2838c370a56) (w 0x140c0b0841b89ce 0x5ec25983f109ce 0x365400c87cb02e6 0x5ee0bd84e707e2)))) (q (q (q (w 0x1b621f8c5e70435 0x126401642d785ae 0x260c1d5850288cf 0x34d426443ab89ce) (w 0x12be0bc879e895b 0x1eda295c4e7151d 0x5ec3f6425184a2 0x158604a87b68ab7)) (q (w 0x35a2178c2f10fe9 0x155452780a901aa 0xa343db40a98a12 0xb6e1ce82da81ab) (w 0x38da1cec06b0be5 0x141c4d383ab02f6 0x5cc273802f0966 0x16f2017c55b02f6))) (q (q (w 0xeac406417b82fe 0x9e01382a28757 0xfe22adc8af08dd 0x4e22ecc00f0022) (w 0x2eb22fcc0490096 0x4dc551464d83ba 0x19d66218408826f 0x201a102c2050f6d)) (q (w 0x1d470d467989ce 0x1d4a33ec227015a 0x1fea341c79109ce 0xc3a346c77900fe) (w 0x1924462864f0b2e 0x10c04480210622 0x26d411387fb0fda 0x206c1bb87510032)))))) (q (q (q (q (q (w 0x4a406280dd0cba 0x179473482f501fa 0x67c0d082c90c1a 0x13a400d849909ce) (w 0x127425080050d06 0x6346c940218cf2 0x1fec03f87790b62 0x74082822713f6)) (q (w 0x1d4406e865d09d2 0x6c24c881b06ee 0x68a062c6790d06 0x4dc60341298cfa) (w 0x6c4da81450346 0x14b406e865d000a 0x1a0c24c8021018a 0x1842010c7910cf2))) (q (q (w 0x13a43fd812900ca 0x1f2434184991cee 0x2cf2010c4e70042 0x740b985090036) (w 0x8601086830932 0x19640c809b0f95 0x1ca053c0a70f6d 0x6440d87410bce)) (q (w 0x206a032c06506ee 0x192062c74b0e5e 0x8433c88190036 0x41c23d406589ce) (w 0x41e41f86590dde 0x34ca032c0650f21 0x23c40e483b70812 0x1fec1b389f90f6e)))) (q (q (q (w 0x1432e86f100ea 0x1fb406e822709d2 0x19e4082806509ce 0x1b1c1aa40218042) (w 0x1fb43e58377052a 0x1de2010c4d10042 0x23431987b7134a 0xe6c3fd87cb0852)) (q (w 0x6427387c909d2 0x9f40ce40658042 0x5d40c587a6820b 0x86032802119fa) (w 0x1eda032c0190209 0x843c841058c0e 0x1d441c87c08043 0x462094c02102de))) (q (q (w 0x5bc03a88f11ae2 0x4660e4802109ce 0x32fa09bc0fd173d 0x1a3c0db418b8812) (w 0x8e0118940833b 0x41e3f681071031 0x20643f686c90871 0x6de4038113020e)) (q (w 0x1adc32f80231931 0x21145d1427d8d9a 0x1dea0f6c53103da 0x3412188c7cd1bfa) (w 0xd9e08980238046 0x841dbc5b91bb5 0x184430f8b208813 0xc9e193822688f7))))) (q (q (q (q (w 0x12761fc81a516e5 0x1752140c2810a5d 0x12861468b731526 0x3f406e865d0231) (w 0x1de208cc4e9173e 0x2e4a268c81b0d2a 0x1fb452280fd1cba 0x37432e839b17da)) (q (w 0x14b627481190f6e 0x14b43f485790ee9 0x14b608c87b709d2 0x1edc52280fd1969) (w 0xa6400e8af10346 0x13a429687fb0042 0x14b606e865d0232 0x3f440b84750fd9))) (q (q (w 0x1edc23aca450116 0x37432e839b0232 0x14b629681199936 0x2c47b825b04ad) (w 0x198c0d189b71036 0x30fc002801b0042 0x25345a6452f8c72 0x18e460d804119da)) (q (w 0x14bc3f6404189d2 0x144431c8c3f0082 0x1b741e3452f8a5a 0x12e025865307aa) (w 0x19e46a9811117de 0x574522808b018e 0x1b9432e85651026 0x14bc3db852d01ba)))) (q (q (q (w 0xeda1e3c4e90ff6 0x87422982090426 0x826274801b0042 0x37432e84750735) (w 0xf1c64d82090f6e 0x347210ec52d0a22 0x2d5c70542338466 0x251c40d87ed0222)) (q (w 0x1242e98233100e 0x91412380fd04b6 0x5740458a45018e 0xddc36387b709ce) (w 0xe6c45a80dd0cba 0x39c40d281c91936 0x6c00e84e71812 0x874289800509d2))) (q (q (w 0x1d424e87788467 0xe141138afd102a 0x205473183f8876f 0xf1e10e8813070a) (w 0x204c33c83b701fa 0x8cc06e865d043a 0x3f41e3867887ab 0x326c1ea87b7148a)) (q (w 0x8ce11980dd0cba 0x22c1228cab0fd9 0x7243db839b116a 0x4621eacc09034a) (w 0x11ec78541198466 0x3f427d804f0932 0xe141eb8705078e 0x4644098807102e))))))) (q (q (q (q (q (q (w 0x87464d801b09ce 0x5c409443c78466 0xe1406e865d102a 0x68433a804e8253) (w 0x326c00d84e7102e 0x1ef407e812882e3 0xf5c382800502e2 0x8cc64d8813100e)) (q (w 0xf1c10e84e70232 0x46411a87b68233 0x362a08cc233102e 0x9f43b8828d13aa) (w 0x1f2c3f6881b00ea 0x8411389fb15fa 0x19741cd801b003a 0x385411b811901ba))) (q (q (w 0x4a62738119100e 0x1974094809f0f95 0x139c08c880701ba 0x2743db41298aca) (w 0x46406e865d0252 0x1b1c08f417189ce 0x47e1ed86b106ee 0x2bfc3b3830518e1)) (q (w 0x201c3ea87f70226 0x1adc06e865d09ce 0x124c3e5421d8736 0x1d0410e85e70446) (w 0x6c08c881906ee 0x15247388a1d0a62 0x13a400d81710a26 0x5c627487fb09ce)))) (q (q (q (w 0xeda04ec4e70139 0x1edc09488131c2a 0x201c06e865d013a 0x1fec0b884e70232) (w 0x47c3ee412989d2 0x206c3e5809f0fda 0x2743db801b0aca 0x201c06e865d1936)) (q (w 0x1f7204fc11909ce 0x1f2c08987ed064e 0x5c62738119100e 0x11b443483a90885) (w 0xfdc1fa83c310aa 0x162c24581f10ade 0x5140b888150ef2 0x1bac57e80850112))) (q (q (w 0x1c843e5811315fe 0xf6c38a86f106ee 0x37432e809d0f6e 0x4a464d809f102e) (w 0x206c2738119100e 0xb5c1dc40858036 0x16242658ccb0df6 0x8431c830f12da)) (q (w 0x1a41a380898bce 0xdb44db88190016 0x133c57882990346 0x141bb87511c6e) (w 0x7400d80851036 0x95c20440698042 0x745788041051a 0xee4265823e8083))))) (q (q (q (q (w 0xf042bf85890b3e 0x133c02087b71aa6 0x18e403485111026 0x37437283770ea2) (w 0x21427388071036 0x13a43fd80210036 0xa143138b9a8083 0x20d461e8b9f1a36)) (q (w 0x1427484e70392 0x2246c3881880d3 0x31b45cd88ff0342 0x8417982f71a66) (w 0x397c40c4089800a 0x340419e81c30552 0x30242858089112a 0x91412181a503e2))) (q (q (w 0x1a43db808b04ce 0x1fb471b84cf102e 0x24b41bb87510c72 0x141cd88b507b6) (w 0x13a404284e71036 0x1a60208c9b0036 0x99c1e087250485 0x1fb440988171aa6)) (q (w 0x144410487b70116 0x18e40208c9b00d2 0xe6c45a80dd0dca 0x163a020c4e7100e) (w 0x206429885090bce 0x15247388a1d16b6 0x13a400d801d09ce 0xb2449540698a26)))) (q (q (q (w 0x375c04581b10486 0x12842ea87b704b6 0x14640d2853103b6 0xe142868ab707f2) (w 0x1d0400e80691026 0x37437886e506ee 0xf5c382839b116a 0x1a627487fb102a)) (q (w 0x1fec289800507a9 0x206c71b84cf00d2 0x201c020801b09d2 0x16042817309ce) (w 0xe14286895f1111 0x205c0028813009e 0x133c40a87fb00d2 0x84020881b1c6e))) (q (q (w 0x1c140b984e90036 0x139c042880707ae 0x126c24f835e800b 0x841b68819020e) (w 0x44c1bb875107ae 0x201c002881b0f96 0x1fb40bc801b09ce 0x2b0c3104041810a)) (q (w 0x15542658b5b0b12 0x14444fc84990a12 0x1bc40b986390082 0x206c3e5811301ba) (w 0x6c2738807000a 0x1fec0428e37003a 0x3824626404189d2 0x13e00e8021098a)))))) (q (q (q (q (q (w 0x1424156853f0399 0x126c24c8a250446 0x206408383050bce 0x1adc1bb874107ae) (w 0x2263f681130736 0x142428884d90151 0x205c04484c5009e 0x206c71b84cf0082)) (q (w 0x6c00e80210c72 0x139c403817309d2 0x10604280050f96 0x13c4098acd0c21) (w 0x1a440b8089098a 0x38dc26788150ff6 0x143e580411036 0x13a400d801d0042))) (q (q (w 0x201c1eb870502e6 0x82002c4e7010a 0xa242a54041830e 0x139c00c880706e6) (w 0x14010819509d2 0x13e0028041114a 0x291a034c1950761 0x840ca83730512)) (q (w 0x1a40024085800a 0x13243ee40698042 0x10403488a50f96 0x2b2020c0050032) (w 0x644038c9b1c2a 0x1043db84e7000a 0xb7c58981a280d3 0x14a044c01d0042)))) (q (q (q (w 0x2241a888a501da 0x44c02084e90f6e 0x1400c88070f96 0x33c4002405389ce) (w 0x110c23640898042 0x105420b8049035a 0x8a412182450702 0x68c697825b03c6)) (q (w 0x205c64d808b0112 0xe6c45a80dd0dca 0x44c05c88a506a2 0x13a43db80530f96) (w 0x6440380210082 0x10ea029c4e7000a 0x325c1a187a702b2 0x13f41a081a31a4a))) (q (q (w 0x14c19f8c9b0116 0x6c03487cb0226 0x201c01080410f6e 0x6e27380050032) (w 0x28ca020ce6507d5 0x37432e809d1d22 0x64403804f0f6e 0x13e27484e7000a)) (q (w 0x13c00283510109 0x13c67881a2809f 0x14010819518be 0x6bc30287dc809f) (w 0x1edc1cd86b71026 0x6440387cb009e 0x13e00d84e7000a 0x14240d18d271a5d))))) (q (q (q (q (w 0x44c4fc84990682 0x326c06e86f10f96 0x740ca804f067e 0x6440380210036) (w 0x202002c4e7000a 0x1f2c3d38819060a 0xd5413b85bc8037 0x1494122401d9182)) (q (w 0x154c5ad4021848e 0x14e2dd8814809f 0x1f2a034c13707d5 0x2063f688190872) (w 0x1f4c38d806b1195 0x1e4418a85f0810b 0x1403488a514d6 0x366453582a08113))) (q (q (w 0x1f2c15b830506d6 0xe6c36687ed0fba 0x6342a8409d800a 0x134c3bc825b087a) (w 0x1edc045857909de 0x141cd87dd0112 0x27e53587908113 0x143f68e3702fa)) (q (w 0x1fb4044809c8153 0x1192044c8190152 0xb40938883160a 0x1734484409d8c2a) (w 0x72447881e5127a 0x35e450940b9800a 0x96c43e40ed800a 0x22d43bc8241085e)))) (q (q (q (w 0x1edc1cd857903f6 0x20545d48c2b034a 0x41e1ca809d0a26 0x25c08ccd330015) (w 0x144c37a85c90172 0x140e48ad5004e 0x1b842ac8790804f 0xddc2bc8779085e)) (q (w 0x41c40380270f6e 0x1fec40c87ed0fba 0x210410d40278112 0x173c12d85311932) (w 0x86a05cc5e70ba6 0x1b3441f8c9913ae 0x162418787590eae 0x258a05cc5e70172))) (q (q (w 0x10ac05c84990e16 0x1fec013881b1032 0x6a013c7ed0112 0x6dc40384a3013e) (w 0x1f7404487fb013a 0x9c3e588190fda 0x6940f6401b800a 0xb45d48ae30932)) (q (w 0x28943578286813b 0x6c289809d100e 0x206418280890ff6 0x9c3e582b70fda) (w 0x119c732401b8fba 0x6c40d8641114e 0xc143ee80890ff6 0x1fb440c80270f96))))))))) (q (q (q (q (q (q (q (q (w 0x2ec53581468037 0x2a400d4027800a 0x1a603487b68037 0xe6c3668647102d) (w 0x27603587788113 0x25040c0881b0542 0x2243e5830509c6 0x205c1cd86cd0d6e)) (q (w 0x6e00d87dd1032 0x18ea044c3d118d9 0x1b34323409f800a 0x6342e840b98736) (w 0x36543c840bb89b6 0x6c0be8e37099e 0x80200dc7ed000a 0xfc3db41079806))) (q (q (w 0x49e0dc8e1e807f 0x1daa094c3810491 0x7dc192413780d6 0x5c60e48118828f) (w 0x1eda0c0c32105d9 0x6de03a8c7303ca 0x2fb20e1c9c10fc5 0x19740b7806d00de)) (q (w 0x324194406d81ba 0x52c2bd89010596 0x17c46828df903ba 0xe6c32f80dd0cba) (w 0x2fc2e885aa839b 0x279a0f1c00502e6 0x24f43db41e58c2a 0xc3c1898e1883db)))) (q (q (q (w 0x271c47b8b5706a6 0x33a440342018bce 0x7dc2c8856c8413 0xac40d485ae843b) (w 0x168421a814f029a 0x8a641387b7128e 0x15b2119c4591131 0x1e4a0fbc1f7044a)) (q (w 0x8fe00287a914d6 0x341412d86731b91 0x6c28886150b3a 0x194403b816c8483) (w 0x1e408080ff087e 0x1de0cd864f04f2 0x195411d80450c89 0x1e6c53587b110f6))) (q (q (w 0x341418683150626 0x1f9c06e865d0be2 0x232c4a04079800a 0x1594120807881ff) (w 0x3a641dd40799032 0xf3c11c85fe8483 0x373c68c85310b12 0x7ec38e424384b6)) (q (w 0x95e3d587a90a1a 0xca213ec0051475 0x2d3c5c842898576 0x37432e87a70caa) (w 0x157432a429984b6 0xa643db825d04ae 0x341406e865d0b6a 0x95e2f88313061a))))) (q (q (q (q (w 0x6c5cb835b14a1 0x71214cc7cb04b6 0x9f414c87b704ca 0x10e418a825709b6) (w 0x1c543ee85f11a0a 0x6c1bb8e310d8e 0x71600280791032 0x52c2bd82bb0cd9)) (q (w 0xc4c3cd8a6b0f62 0x197c2f8830d062a 0x1e40e287e70736 0x1a4203cc0051032) (w 0x2e420e2c4c30312 0x37432e86550376 0x14142c485568377 0x136c227818d14fe))) (q (q (w 0x9b43b481bb0146 0x1e4c299827704ce 0xc341bb87210f2e 0x28e0028313062a) (w 0x4de3d68277026d 0x11400682bb020d 0x2e442bd823b0442 0x37432e86551202)) (q (w 0x4da083c39b0cbe 0x34140518107038a 0x20642b286150be2 0x143ee801b00f2) (w 0x285c00b81b48147 0xe840fb82670cd6 0x1e543cb87930a1a 0x15ec1448106836b)))) (q (q (q (w 0xe6c32f81370296 0x34142f88313061a 0x2c8c0698a7e826f 0x17dc3128503097a) (w 0x6d409b84db0312 0x10e418683150626 0x1f7405185f11a0a 0xddc36380791032)) (q (w 0x38c438a83d70e0a 0x1e9a051c0050036 0x41c3cd87831b2a 0x17c4682831504ee) (w 0x20b43f388190aca 0x34e00280790146 0xc34189826d1a2d 0x17c468284391382))) (q (q (w 0x14341d08a17002e 0x208c41680d31052 0xf5c36387050146 0x1e440c801b06ee) (w 0x1d44100881880f3 0x16d403c83770d8e 0x1453540a38aca 0x774185807681a7)) (q (w 0x52c147831c80ef 0x29ac0e687af05ba 0x8a411b80770f32 0x1b1c32f871503ee) (w 0x38c42f881dd0cba 0x3741bb850d0736 0x20843f2882711ee 0x28c2da80790036)))))) (q (q (q (q (q (w 0x16443404077800a 0xc4c15e86ab061e 0x177c06885f1060a 0x1b1c3a8873116ae) (w 0x3d41bb83d707f6 0x163a068c5e70fc2 0x142eb85010a62 0x2fbc03d8116820f)) (q (w 0x8fc3d1876b029e 0x89c5c8816d018e 0x197400d81cd036e 0x10ac20980dd0dca) (w 0x12cc403407b887a 0x41c535807a826f 0xf7411287910b32 0xc54265830f0b12))) (q (q (w 0x96c0ee8305061a 0x17c44b687410ea2 0x179c2da837711ee 0x6c051807701a2) (w 0x178203bc00500f2 0x14ac24883810882 0x66c39f88070242 0xabc18985930b2a)) (q (w 0x88c3a78b570906 0x1b1c3a087050e62 0xddc1eb85330932 0x179c3ef87e310a2) (w 0x1cfc104407b800a 0x66c333821b0552 0x89440f89790b6e 0xaa469682088147)))) (q (q (q (w 0x25e4421866708ba 0x1d043e580a30b32 0xc140ee839b0cbe 0x25b41ee85f1061a) (w 0xddc3a8830f044a 0x28e47b88190bce 0x14341fd83a30465 0x1e44051858b103e)) (q (w 0xc5418783dd044a 0x1d4438281dd061a 0x23dc2f8896d0e82 0x1ec2f3837707ae) (w 0x1e400d80771032 0x252420740778fda 0x1ac2b54079800a 0x28e15187b680f7))) (q (q (w 0x34600287470c79 0x41e002842b146a 0x2d5c6b08b611a09 0xffa0c4c3770d8e) (w 0x444025cbef0096 0x6d61468d188337 0xcac3d48d951acd 0x1400d807702f2)) (q (w 0x127c24d83bc836f 0x206c2f388511b52 0x133c3c8881700d6 0x5f440381b70152) (w 0xbc1bb87510e82 0x4b203bc0771032 0x1ac3f3412d800a 0x1fb20dbc7710f12))))) (q (q (q (q (w 0x38740d1407780ee 0xc04139811a8377 0x12e372804a8237 0x174a0e2c5310c1d) (w 0x96c05541cd8aea 0x7de25a8ac28157 0x12cc3c8838301fd 0x27ea07fc3d70cb2)) (q (w 0x80628189ef01d6 0x8260028aab1142 0x197410480ff0fb9 0x118426e422981ba) (w 0x124428189a70756 0x8ce00280fd01d6 0x1411987b913f5 0x3fc048879084af))) (q (q (w 0x197412b84990966 0x13b2048c22901ba 0x28cc3db80ff934a 0x244114c8070226) (w 0x643e580dd0cba 0x80600282008123 0x672132c06f09d9 0x82412b419d83b2)) (q (w 0x37432e82290962 0xa82048c78d0122 0x67417641d98972 0x67615b8941029a) (w 0xeec00c81870541 0x221403a80dd0cba 0x244089880701fa 0x17741ac8cce8413)))) (q (q (q (w 0x206410484eb0a16 0xf5c32e87310776 0x117c220801901ba 0x221403a802d13c2) (w 0x24407e8113100e 0x26c0ce87888413 0xf943ed84990022 0x374378818f017e)) (q (w 0x229402183d70cb2 0x21da008c0051032 0x2fc50387db0702 0x229424288070022) (w 0xfac32e86f100ea 0x24428a80dd044e 0xb2008c0050412 0x10e089880703b2))) (q (q (w 0x14244818f0d31 0x6402189fb0137 0x4406e865d0122 0xb425583ee8023) (w 0x443c64043800a 0x29ac0c7812e8023 0x312048c0050856 0x1e4418489410d6e)) (q (w 0xadc05887a7017e 0x2292058c0050226 0x27dc3c8816b06b2 0x2c2062c8190162) (w 0x12cc46540b187c6 0x594008416b8466 0x8263db81d98fba 0x22944d280bf19f9))))))) (q (q (q (q (q (q (w 0x443e582090992 0x8263ee80050032 0x23ea0abc09502ad 0x1467e8779017e) (w 0x8ce00280be8453 0x95e00c809b1149 0x104c6a28b7f0f45 0xa0c29084990a0e)) (q (w 0x18140ce8373002e 0x19640b3814b029e 0x3741eb84c90dca 0xbc403811302e6) (w 0x1400c87cb0f6e 0x76410480110a2a 0x5dc36b879e802f 0x26943b8420982e6))) (q (q (w 0x1edc00b820904db 0xd72008c01103b2 0x2d540f986510dfe 0x37540708325029a) (w 0xf5c39882b70992 0xdac0d6839b0cbe 0x196430282b70226 0x1f2c017880707ae)) (q (w 0x6940fc40178032 0x197c1eb865905da 0x6bc302414d8736 0x201c3e58017035b) (w 0x112200bc019005e 0x7662f185df08b6 0x5a415081910ab5 0x247c13482ed0ef2)))) (q (q (q (w 0x1edc00c8813102e 0xadc00883d70cb2 0x5960b287b68323 0x6060d7818109c1) (w 0x7e612a81f108e1 0x1421780950b59 0x44c145814c812b 0x643e5802f100e)) (q (w 0x643e582b702ca 0x43c08484d4829b 0x143c11841658226 0xbb4043889684ab) (w 0x9ce1eb8659044e 0xab412a838b1255 0xbb431185370572 0x1f0c3ef81af03d6))) (q (q (w 0xf5c38286590fc2 0x884328814084ab 0x5a4270846f0092 0x5740a0c109021e) (w 0x4f461142838f6e 0x2fc2c284b3027b 0x232c075880713ee 0x1f0c144c0fd0226)) (q (w 0x1e22146c0050032 0x2fc3f28c31076a 0xa344fd809b0166 0x37432e87c30fbe) (w 0xa3e00280110032 0x317c0328b430345 0x12cc07580fd0022 0x1f0c4658113100e))))) (q (q (q (q (w 0x1f7c2b282830032 0x19600c87c30022 0x2b457e826d0f6d 0x197414787d900ca) (w 0xa22032c7e301ba 0x643e5826d800a 0xa2605988a48507 0xfaa147c28307d6)) (q (w 0xa3c40380c504ae 0x643e5828300ca 0x1e4439583b4818b 0xa0e40b88131032) (w 0x3ac62f8afb02d5 0x1edc0c88218851f 0x1940898807051e 0xa3e00c87cb018a))) (q (q (w 0xbb40d280fb04b1 0x197c1eb8659056e 0x3ee11380750736 0xfac3e580ff0321) (w 0x194062828f0032 0x373c5bb812a80cb 0x1421580190516 0x63c1d6827c818b)) (q (w 0x19744528075140e 0x1edc06e83eb044e 0x194215828d018a 0x6415040ff8022) (w 0x14032842b0c12 0x63c058880684b3 0x1f2c12b82891032 0xfaa058c019114a)))) (q (q (q (w 0x19407f80b104b2 0xa442c182168163 0xf2406285d3176a 0x10ac00880b10b3e) (w 0x9940b140b180ca 0x44288815502d6 0x1eda032c0650162 0x44c07d82271dc2)) (q (w 0x1f740588065100e 0x8a2032c0190f96 0x1f740b9819102ae 0x132403280190f96) (w 0x2c600c87cb0fba 0x26940b38a5b0ff5 0x1f7400b87b70992 0x3741cd86e50d6e))) (q (q (w 0x1f2c01780110162 0x1f7200bc01900ca 0x5e0328017029a 0x1dc2032c2090ee1) (w 0xee3ef87d90076 0x2cc058c283100d 0x643e5809b017e 0x4da04dc0050022)) (q (w 0xfaa05fc8cb0226 0x229400c87cb04da 0x274c17740c58136 0xe0420583e10f4e) (w 0x36446e5849906de 0x13f403a8173085a 0x201c3e58113114a 0x3141148019005e)))))) (q (q (q (q (q (w 0x1a64058409b8136 0x1f2c0c7806f1b2a 0x2c600280110032 0x232c08983bf100d) (w 0x13b40c780190f96 0x1eda062c09b0162 0x443f180650076 0x204a01dc02f100e)) (q (w 0x1edc02a8bed0302 0x33f202ac39b0d6e 0x2c401d8055030e 0x31401788070226) (w 0x26c00880190f96 0x1ac20d88068077 0x22941f588cb0226 0x15600c87cb0076))) (q (q (w 0x317c6318afb09b9 0x94c1008507134e 0x3741f5865d017e 0x229404d80170032) (w 0x1f2c00280550076 0x3ac1f540558032 0x6402a80b18f96 0x3a6202ac03b114a)) (q (w 0x13f44d287b700a6 0xbc45288070226 0x26c00b80190f96 0x13f434680550076) (w 0xbc40387cb0226 0x26c01d88a500aa 0x63c548403b8032 0x18bc059809080ab)))) (q (q (q (w 0x192048c005031e 0x2fb43db828b03f2 0x24467e84ec80cb 0x1f2c53588cb00aa) (w 0x1401d8019002e 0xeb42038ae480ab 0xb1c445850501da 0x4f2048c0050856)) (q (w 0x232c32e82010c52 0xfac06e80fd017e 0x1401d8055114a 0x19204dc0190f96) (w 0x44c27e80751522 0x26c01788070f96 0x6400b80110122 0x4602a88a50076))) (q (q (w 0x229400881730161 0x1b0a008c01900aa 0x141cc40178566 0x1ff452188028077) (w 0x5e00b8c5280ab 0x1252021c0a10085 0x142834065800a 0x26e00285008123)) (q (w 0x140a058c005081d 0x1428240b3800a 0x316002840c817f 0x238a075c0050921) (w 0x1437b40ed800a 0x3fe0028a0881f7 0x28f209bc005134d 0x14542413d800a))))) (q (q (q (q (w 0x58e0028688829b 0x28520b3c0051551 0x145094181800a 0x63e0028b5c830f) (w 0x2e520c8c0051511 0x1463441f9800a 0x8260028a348403 0x2f1210bc0051061)) (q (w 0x143254229800a 0x95e0028d2884a7 0x371212cc0051b49 0x146ca4265800a) (w 0x4be002812e84db 0x262213ec0050f7d 0x143dd4283800a 0xa3600289368513))) (q (q (w 0x1c7a147c0051211 0x1420f4291800a 0xa8e0028b8e8533 0x1132157c0051231) (w 0x1447c42b1800a 0xaee00289f08567 0x16a163c0051b35 0x141ef405b800a)) (q (w 0xbbe002869885af 0x24a073c00501cd 0x142194093800a 0x18600280608613) (w 0xdc2185c0051b45 0x142a84313800a 0xc860028dc0863b 0x18ba193c0050c79)))) (q (q (q (w 0x142fe4329800a 0xd4e00284a686a3 0xf921acc0051569 0x140e0435b800a) (w 0xd7600288768383 0xc82002c0050d21 0x1eda1afc42b01ce 0x8443db42138426)) (q (w 0x71e0e387b68423 0x1eda04cc0990f6d 0xa2c3db41cb8396 0xa7611b829c8517) (w 0x1eda107c20f0f6d 0x93c3db41c98392 0x93612687b6849f 0x1eda04bc0970f6d))) (q (q (w 0x6fc3db424b8496 0xa1614287b6837f 0x3b2103c2070f6d 0x22f43db40ed846e) (w 0x74611b81d086d7 0x1eda07dc0fb0f6d 0x8dc558436d92b2 0xe0e5b687b686e3)) (q (w 0x73a1cacb9d0f6d 0x2e143db41cf846e 0x6f60de87b68733 0x1eda1d0cc1b0f6d) (w 0x8dc57643ab984e 0xed65b387b68763 0x1eda1dbc8f10f6d 0x1bd43db42298452)))))))) (q (q (q (q (q (q (w 0xeee71187b68773 0x1eda13ec27d0f6d 0xa243db43bd9342 0xefe11b89708513) (w 0x1eda1e1c237096d 0x316c3db43c791da 0x4ae09587b687a3 0x1eda1eacc210f6d)) (q (w 0x8dc3a243df969a 0xf9662f87b687c3 0x1eda1f7c5770f6d 0x39cc3db43f594f6) (w 0x16e02d87b687ff 0x1eda203c9250f6d 0x36343db44099a36 0x103e6c787b6881b))) (q (q (w 0xf9a169c2d30f6d 0xde43db4237846e 0xf9e22987b686f3 0x1eda099c1330f6d) (w 0x1443db44158c5a 0x105e46487b680a3 0x1eda140c2810f6d 0x13cc3db43fd87fa)) (q (w 0x107e2a787b68837 0x1eda026c04d0f6d 0x19dc3db44338cb6 0x10fe69187b68877) (w 0x1eda00fc01f0f6d 0x2e7c3db4095812a 0x113633187b68887 0x1eda227cce30f6d)))) (q (q (q (w 0x4943db417182e2 0x55e0ab87b6824b 0x201a0dac1b50f6d 0x186c04f4453805e) (w 0x140b080b288b7 0x4403b400582e6 0xeb61d680be82c3 0x11763f385e708f9)) (q (w 0x1fb2216c42d0759 0x2ab4100445f8022 0x12e4232c6110c1a 0x35c08a864888cf) (w 0xd4620c835088e3 0x261c2d5813d0cc1 0x1f5a002c005098a 0x119209ec0110386))) (q (q (w 0x3432441c38962 0x6bc23780d705da 0xc940f986850c9e 0xcc18082fb01c2) (w 0x3615b845304ce 0x110428e81c50a4d 0x3f403280eb0702 0x1c141cd86b705da)) (q (w 0x25e440d41c587ae 0x7ce0ad845f102e 0x1dca192c4b90389 0xd46258806f06a2) (w 0x10020c6c18d05dd 0x47c40d44018766 0x282c2318ada8833 0x159420c44658c06))))) (q (q (q (q (w 0x1f7422f815b0833 0x5fc177877088eb 0x78a23dc173095e 0x134223ec1731b86) (w 0x4b423d84ad05de 0x117c0b0815b0022 0x7cc23a848582e6 0x454070864883e7)) (q (w 0x30c17680d781ae 0x4423d87d688eb 0x6b60d687ee88f7 0x2bba0f9c48503e5) (w 0x10640f2c3f303ca 0x10660b081f30a22 0xbec0708db905d9 0x271c0d7825d04c6))) (q (q (w 0x106440d881311ee 0xddc36387dd056e 0x117c1cd865f0d6e 0x5840f9851103ca) (w 0xf2413e85d28833 0x25213ec59f0842 0x13c308409581aa 0xbc1af404f8332)) (q (w 0x5840f9841902e6 0x1b1c213879a8333 0x11c4176435f86ee 0x119c1af44198186) (w 0xd7e15b83d70e62 0xe6c32f86b706cd 0x55408f835f100e 0x6640b085650fba)))) (q (q (q (w 0x47e22f81f30a22 0x440e181ad100d 0xf5c398839b0d6e 0x6b615b81610332) (w 0x70e1eb87310385 0x271c07082390831 0x201c40d88f7125e 0x1f7415b81ad0386)) (q (w 0x1b1c45a86b70cbe 0x47c1df83770736 0x6640f981610a22 0x38423d816081c3) (w 0x3840b98329095a 0x6c070c1f302c2 0x4400d411f8022 0x197c5de86d28333))) (q (q (w 0x26a0d6c6cd0d6e 0x3f407541c39142 0xd7e23e84328653 0x38408f813503e5) (w 0x15e02b809e81c3 0xaac286821d0bdd 0x53c0ce82fb0e6e 0x2bfc3758a251b06)) (q (w 0xe6c35b84290226 0x1cc415b83db0e2a 0x12e414a411f87ae 0x177c2f285f10c1a) (w 0xf5c39882b70a1a 0x38440a80111026 0x47c40a413588be 0x201c57f8605001e)))))) (q (q (q (q (q (w 0x117c40b811b026a 0x1adc21483770d8e 0x5842fd80e10736 0x53c264411b8fba) (w 0x114c1cd86b70b46 0xf6c38a821d056e 0x14342f184470bbe 0x114c15b83d70e62)) (q (w 0x4d62df881e823f 0x7ce008800500ed 0x120c22e42958236 0xb7423d80110fca) (w 0xa5408d83770e82 0x441af80768557 0x76c0d9892886cf 0x17b41fc8519088e))) (q (q (w 0x1fac10e80c10bc6 0x1fa43f882a503fe 0x1c1416e87ef0fee 0x1cc415b83db0e2a) (w 0xbbc3be40c187ae 0x6ce0b98e3f02fe 0x206c0d9811f1025 0x58400884530182)) (q (w 0xbc155829506ce 0x4f4060c0e10236 0x4ec2db8c528237 0x1fcc3f882a50416) (w 0x209208fc2dd0fde 0x30408d811f1382 0xf5c38283db0e2a 0x44070839b116a)))) (q (q (q (w 0x4f648f8e668277 0x30408d85bb0275 0x4408f87d68237 0xf5c382839b116a) (w 0x30407083db0e2a 0x178c16683fa823f 0x43473384791256 0x6bc3618537022a)) (q (w 0x7ac3f087e304aa 0x22d416e87df01ea 0xf5c39887050736 0x43608f80c101c2) (w 0x209400683050065 0x197c35b83770d8e 0x3841eb87310736 0x43430e811f0182))) (q (q (w 0x4342dd811b08a6 0x36060811b08a6 0x104c03a840b0fb1 0x841c083c107ee) (w 0x6bc36189cf10fe 0x3d43f087e30fce 0x22d41bb87210fbe 0x1c541eb87050736)) (q (w 0x47c06080e107b6 0x11d42294021801a 0x207409d81ad035e 0x8415b85bb1052) (w 0x197c060811f001a 0x3841cd88b50d6e 0x6e008801b001b 0x3e0a7800f0339))))) (q (q (q (q (w 0x18140898aff0dd6 0x1fa2060c8070043 0x1e84403841106a2 0x1fcc03b857b0042) (w 0x10a400685150022 0x1b941cd865f0d6e 0x1de3ee82b701ba 0xbb4113800f07d5)) (q (w 0x3f41cd86b7056e 0x179429384410c06 0xc0c15b87911b0e 0x1dc0cc80c10be2) (w 0x10a400685150fba 0x1e0a006c39b0d6e 0x5cc352817f05de 0x12ec61b85aa801f))) (q (q (w 0x132c05980bf098a 0x6cc096800f12d6 0x15c008845f0036 0xddc3a8800d02e6) (w 0x384029400d81c2 0xdfa006c00d0fba 0x96c1fe401b8722 0x442c64053834a)) (q (w 0x7d412e886080ef 0x14340a3848e817f 0xadc382839b0cbe 0x13c2060c3d70e62) (w 0x2f40708ba300a6 0x14e006839b0d6e 0xa940fd81af002d 0x1c5438287f10fde)))) (q (w 0x201a00bc3d707b6 0x1e54061832501ae 0x22d40d785bb05da 0xadc1cd865f0d6e) (w 0xc38606 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(2,139104932593697),(3,684626314036174864),(6,16107651127),(7,9298280515018267566113),(8,1581242),(11,579425458704294015676929466415),(12,1581239),(13,1040448076048335047),(14,792356585627828941553341571104),(15,12282028078),(16,767609266316565853067062657056),(17,6369444170409914011149747404144662),(18,76169927378895325261996079),(19,1085480772779491361),(21,8855301948774091194415),(22,127008090284239),(23,1761313),(24,6752269527285920596103),(25,1441214007528063023),(26,7637672708778065272974),(27,15975961337305821478959),(28,708163969235181989925675720736),(29,1040450275608043655),(31,74962256293718160636829742),(32,117659958247450),(33,1121523315238363278),(37,71282001464426045905797377294579384326),(38,72542412189929220567334958),(39,616566985499184921970595790992),(40,1085496714423746606),(41,626453877327356972105854205984),(42,916151800548438126794470178866),(43,2072816),(44,108208011521562439939965007),(45,7896138809286270738478),(46,93696215596118192817561625),(48,936862535705043083),(49,9298280541413661024423),(50,118761685827734),(51,287),(52,1040432122323795994),(53,16979796113),(54,7933027795476081278998),(55,14429692049),(56,8634112159971266789426),(57,13873068553797801017460),(59,102258474156064),(60,1085484072321990798),(61,9335169499569952268345),(64,1441288233086795808),(66,76473708603527442087469071),(68,72542633564372202834673808),(70,355814610286411801),(71,136352328237088),(72,14497218720),(73,121509928083591),(74,1085481321864765486),(75,113809051181102),(76,113809051148334),(77,14765719760),(78,16979795984),(79,250),(80,136903627759817),(81,8634008573885799260206),(83,1058448727105191982),(84,16174809121),(85,1135044011470151729),(86,43433863675926),(88,114363102445710),(89,14765719712),(92,1040432126820360224),(93,139102113734801),(94,139104395567159),(95,91277847448042775972798509),(96,2515315930316106640183325392052279),(97,616564865524888878305849565231),(98,114363102478478),(104,5111781311226121239401238533570702),(105,16174522521),(106,132503030603822),(108,1612345298024603689),(110,428),(111,9298240005715929276480),(112,15772106807),(113,131945757794336),(115,9187564045424532250829),(116,64987511238522682488291475),(117,118761685926038),(118,7674777888647355088943),(119,2398324453952643661847),(121,7969808679346547925142),(122,1053968769124950074),(124,1053968768856514614),(125,64685206127272410330783790),(127,8486466158589753508040),(130,1121528812326428718),(131,76171477306278366437564558),(139,25993897478173524536410118),(140,837770147146055814),(146,118209782013998),(147,50184320121860138040179832348880232454),(148,896321884332351535),(149,8597218666330316947502),(150,131954281152545),(151,74962034856218188261359768),(152,343),(153,76170997641370311213563950),(154,1080992568865325155),(155,14497194144),(156,58830449360938),(158,91282385702895668034920490),(160,32040334510305875408936983),(163,1414189110826254381),(166,118761685942470),(170,1139543212648317134),(171,932351236476379182),(173,2072811),(174,43433863675930),(176,2031802),(177,2072763),(178,2878016373708214689802),(179,14430118089),(181,1135025316549812247),(182,157232310468622),(183,157232310435854),(184,8523233532199079821358),(189,74960485185565614680776737),(192,15906570445),(193,108203325476540737525309487),(195,1053956675907190982),(196,37783396267782815871025167),(197,16711606438),(198,16711393425),(199,118761216082077),(200,1925307),(205,55497419014480169915064668454085869582),(212,31131758528153741401669642),(213,13208413748962376736809),(217,9187532496580391739425),(218,1085497266461089838),(219,837737704304345104),(221,1121528813870022824),(222,765704855117422638),(223,127004935774254),(224,132504037228577),(225,139102718132424),(226,75263602232781057076641830),(227,100616522227758),(228,127005875298350),(229,127004801294382),(230,1130536011581227179),(231,69823804979453883109654575),(232,1035920284480225327),(235,1139547611030405301),(236,13652112885100960956434),(241,990905730361172001),(242,9335174030111171952847),(244,1499200),(246,8633913987295756763182),(247,75263786691263530299261072),(249,16980066337),(251,136905372655817),(252,972895730300936330),(256,8597218685024632193230),(258,102815948431406),(259,95119232557102),(260,9298244509316563935374),(261,886435798775146797731880108079),(262,1441214007527989280),(263,102815813951534),(264,129205167022126),(265,129204093018158),(266,138554572406849),(267,1053956125748215946),(268,113252852039706),(269,1693419988130267224),(271,1139543210769096880),(273,1693419988130267192),(275,2147663886),(276,576949579437753851419110195246),(277,1751947539684941842),(279,1657386792527921232),(280,37480648475195075696345126),(281,13892821145),(282,105560699953184),(283,69823804979453883109933103),(287,1085493960878817304),(288,86445796998759650817335328),(289,72845418236908700283838511),(292,864735114222420015),(293,97318255845422),(294,97317987409966),(295,94019452526638),(296,792727004046802990),(297,8486466158039661658246),(299,118760209195161),(300,14765203601),(303,118210050842771),(304,14905478146905801613352),(306,136903157612701),(308,508963386433069073),(310,10537345169),(311,132504104468526),(312,9150666053128802877545),(313,264935792871278699685022531606),(314,127005875372078),(316,33851841631294956146851856),(317,33852284366665173325643792),(318,8892389115898166353966),(319,6491128712119761822664052644716562),(320,8892366574258851520558),(321,74962293200719307437891782),(322,97318121644078),(323,1855549571292651552),(324,76171182131349388753199150),(325,132504104607790),(326,8486470661086043586694),(327,114363102224523),(328,13490135185),(329,13893034119),(332,76473745654659174557671600),(333,136903493329049),(334,7084346956007787855919),(335,1612416773058781282),(336,12215058455),(337,8855486620552029077654),(338,1053968769527603264),(343,1053956125546889354),(344,8486475167988299972808),(345,972895731307700371),(346,1950094375933706257),(349,136902620717201),(352,118209782390931),(355,118761484189841),(360,534850550383464911527149207686),(361,1040455770146414638),(362,842268247806033966),(363,113813212414094),(365,4665501443627175622582528554221702),(367,132504104542361),(368,1378133375638200343),(372,708163969013821061041228300335),(375,136899936362641),(376,1116998270905679905),(382,157239759601690),(388,8486475169637500330190),(389,136905372696736),(391,208915598835820),(392,708171222421128775677394935840),(393,74962293200720958181728424),(395,9261387039519393898649),(396,623996742093032377854448730280),(397,1121523315305406631),(398,132505111232672),(400,136903157973152),(401,79724190720046),(403,132505044336782),(404,118761685925911),(405,1035933477075992609),(425,1080979922871271568),(426,175926222979104),(427,1918673077040220094479),(428,1121523315238314134),(429,118761148645533),(430,113812742217870),(431,1121510119554007073),(435,113811936100385),(436,4362534960),(437,932347939015188526),(438,93469830922286),(439,48384350666807),(440,8560329705972183662639),(443,413),(444,8486434621845811585070),(449,8486322022506594091054),(451,37480722140570882396266543),(455,1139532216189706439),(457,1085462629361762350),(458,9224214310050988122158),(460,1040428282355720238),(461,432),(462,1139516269311238177),(464,8670987641421523140654),(465,113652235457531251960594505),(467,132504104632480),(469,106115422887982),(470,114363102134414),(472,9187564044321865908271),(473,16711819465),(474,1085460978416599086),(475,1040432130646196270),(476,1044962122311065646),(477,932338592495231022),(478,1085468126920122414),(481,623997044324487282064853745711),(483,7932924208294592069678),(486,12282200097),(487,58830852251686),(488,8892389088407757897774),(490,842273745699684398),(491,420),(495,1058448728715903022),(496,76473192009125537338515503),(497,139104395845792),(498,106114214789166),(499,9298240006267967332398),(500,424),(501,2147696662),(502,100609273626650),(503,1062978719843835950),(504,1693422187489067096),(506,8486322025807008301102),(508,58830784872486),(509,7785431122),(511,1085494515199189038),(512,76171514195260714602135761),(514,1000363755068018761908720402476),(515,1058448728581586990),(516,127005875388462),(518,72844680538322124657705006),(519,132503232192558),(520,136904701567183),(522,72846525437937515333238830),(523,842267148361449518),(525,71032878246906565814698030),(526,3959832602),(527,8670897558982407381038),(529,116562259992721),(532,3547423),(534,113810192081038),(536,136903627767968),(538,58827831918639),(539,74962256118053577792282656),(540,1441218405574565920),(541,9187564043223428407342),(543,1040437628204556334),(545,127005875159086),(546,14020088512495348850715),(550,102266863689774),(551,7600851283172352196654),(553,704545),(554,26391433527334),(557,16913350842),(559,1523776),(562,623997044287575771271849902230),(564,113259563843727),(566,47834259308566),(567,463901001410535438),(569,3948067150369521066031),(574,1121510119554916385),(575,9298276037814302277696),(576,977399330801049742),(579,15828342356412694454294),(582,9335174030109829619916),(583,503677388511116231227065908077701942927404),(587,9261387053816064991401),(594,299616854535100679027463176198),(596,16846184635),(611,136903761952921),(614,9150666030035837517881),(615,12886081569),(619,68727060914268),(623,66527433523256),(624,463901001343385614),(626,1080969475564830864),(630,113259361599510),(631,238048629882912),(632,35737886392352),(634,132505044123808),(635,136343804370976),(638,1745010702),(639,1080977167783157775),(647,563012083009773610),(656,48384350666774),(659,7785300018),(660,9150666024530427109408),(670,106114483224721),(673,100616656707630),(674,297139463225581012236298698758),(678,62126769307665),(684,132505043935377),(688,113809185431598),(689,12885295136),(691,463901001410535466),(693,1116998272919207993),(698,16846266539),(700,35737282281489),(716,33853944816841031007174696),(717,96768433111086),(723,85771571175457),(724,10133700622),(725,105563317993505),(728,1711504762094985308),(729,1121528814138876111),(734,9150449851753615007760),(736,30239925518358),(737,7626810005599242411798720026673208),(738,1693422187489067064),(739,35737819152409),(741,9150404799259365212192),(748,58830784421895),(756,113813212102727),(759,112443752373287389384572978),(760,4362534944),(761,105563586428961),(764,58830448975883),(767,59380809392170),(768,75868581655987618347335880),(769,136903627784342),(789,120960776306895),(794,10469515297),(795,139104932995288),(799,1040449725315334290),(801,9187523502031762809013),(806,1360118426701742121),(808,222652312666118),(809,224851335921670),(810,3959767069),(811,11878801440),(812,3449143),(814,3514655),(815,3547451),(816,105563586494497),(818,47832447057934),(820,1396146123604934675),(823,5608458752491461664792),(824,157240297381920),(829,139100771516449),(831,68727597834347),(832,220455571390504),(835,3186983),(837,3186987),(849,64986847178267221757755536),(851,9261351021170822717648),(852,3186995),(859,3547447),(860,1121510117407400081),(865,13208332681418425950255),(870,3547457),(871,3318099),(872,28110587807869520008265734),(874,891425031574052344718489616454),(880,1020135437826175645975857856537),(881,3481935),(882,3514703),(883,9187410899393808179233),(885,1288077325875019802),(897,136905372786903),(898,3449191),(907,3481963),(908,927841588460568591),(909,1117005966950203407),(915,1139547611097399503),(918,1139548161323180237),(920,3449203),(934,623996742093032377856596476104),(935,68727597858924),(942,9298244509318241452204),(947,544971292731113504),(996,117659959230487),(1028,1288055334098911249),(1047,8486322008206566809616),(1049,69520835551190734189486122),(1061,3481959),(1066,1540331134025130054),(1070,108203325476540737525571663),(1072,11142297321521979711530),(1077,85772108693537),(1078,12282380311),(1079,819734300642893839),(1080,208915598876780),(1082,113812808974422),(1084,11437526296992653131814),(1087,111225787599529898595065903),(1091,1121528812796190873),(1092,16712007833),(1099,32340795046248860879224838),(1103,139102113759385),(1105,3481903),(1106,12483526683),(1112,98967926169768),(1114,3547439),(1116,3416445),(1117,136905573982361),(1120,175926222913568),(1123,2048215),(1125,10200997911),(1127,2048207),(1130,8855473083357954695207),(1131,1135043459364593742),(1138,1121523315976364201),(1140,1288113062150406158),(1147,68723839205408),(1150,68727597629496),(1154,1035930179346415643),(1157,8634112159968179781670),(1172,1918659564040838266886),(1173,32340684347767820887670790),(1178,9150639008432972570679),(1180,126458401448087),(1181,1666400589724663858),(1185,1116976274834137143),(1188,132505379938511),(1190,1126029114626760843),(1200,1288115259294613518),(1201,132505916866767),(1204,1080969473349263407),(1205,1711436585461702748),(1206,8389599324),(1214,9150670557827942711496),(1215,134704738697416),(1219,16711885004),(1222,68727597793372),(1226,14228791503),(1227,1914056233065988110),(1230,238053864243226),(1233,16174973137),(1237,12953428128),(1248,62126769430560),(1251,1441220604597829664),(1253,15906717917),(1254,139104932995265),(1256,1121528813870252208),(1261,9298244509318241820880),(1262,72846414743953479778762928),(1263,14027415695),(1264,1040449725517127830),(1269,1085494518957400233),(1277,1288131758478589974),(1285,16712106199),(1286,136903963369680),(1293,136904701575337),(1295,307042983687456023622700843014),(1297,9187514494833246453960),(1300,157240296472590),(1302,93469629595694),(1303,1288072926284955665),(1316,12953485457),(1321,792727003308638254),(1323,1139547611097522381),(1330,96768432914478),(1338,13208350699117685170255),(1352,132504104468625),(1356,16712007884),(1357,9150666051479267508390),(1359,9224214310052061986962),(1361,842273747645841542),(1362,139104932733135),(1372,9187564032779745624237),(1373,136903762043084),(1377,136905372664009),(1380,139104932921525),(1383,1612416766616059942),(1384,108208048433055081739894822),(1389,76171514195260714266558664),(1393,1044962122311327951),(1395,1288129554824822810),(1396,14430101705),(1399,9335174030111171772494),(1403,12323073621713641726031),(1406,1288072926284922897),(1407,1288077325875019790),(1412,9298244509318241714379),(1418,121510196502728),(1422,9150666051479267893455),(1432,1139547610493059240),(1436,1121528813870399686),(1440,138555177107636),(1449,1116992771535577142),(1451,11806479223652350337056),(1452,1747432393037717551),(1456,1819489987075645487),(1457,1126002723327918234),(1476,12953542824),(1480,1288061931168702478),(1481,15975704609030874193934),(1488,132505178595344),(1492,1040455773166624934),(1493,117657945956491),(1497,11806479192864816627729),(1499,1121528813870244013),(1500,9187564045425672847533),(1505,127008760782983),(1507,1121528813870399654),(1515,1049465171377447046),(1519,1035947225669755014),(1521,16980467919),(1523,1121528814205788361),(1524,1126029114627170474),(1526,113259361722383),(1530,927843788289327131),(1531,1080966175620202523),(1535,927847080649941007),(1537,164378196393990),(1550,1135044011403034791),(1551,9187577554024525258919),(1556,1135012667334762560),(1572,13577348635934797389872),(1580,5091464235976343886985853390094470),(1585,1080981022584717456),(1586,1117021358502240355),(1589,16443400338),(1591,132503030800430),(1596,9298280541963685331113),(1598,9150512907648506642489),(1602,1121515068162900149),(1607,927841582420713487),(1610,14832787611),(1611,106114214731921),(1619,13208337187767973437478),(1625,9298194954321929101383),(1630,3506368),(1633,9298276032309361516649),(1640,1288072927291588630),(1641,16712007861),(1646,1135024761962668118),(1647,10470252679),(1648,85772310077578),(1652,118209782366361),(1653,15772344507),(1654,842273747646120104),(1655,138554908500148),(1662,10201727009),(1666,4362469408),(1667,842273747176317063),(1687,12953452697),(1690,10469466139),(1702,9150620988537844391975),(1703,1085495067438088337),(1705,12322888959833657655343),(1706,1396163716999208998),(1712,222654258888719),(1715,1035911484024561697),(1731,16712106137),(1733,132506990280849),(1742,213858702778378),(1744,1085488470905446604),(1752,891425031574052344718489354278),(1754,1085495067438227601),(1756,2029376059480614297610),(1767,132506722099376),(1772,9298280541413661106343),(1778,1010267275345448851108805279782),(1779,7261399777570449922909246547361830),(1783,12282282007),(1787,9187514494833112236232),(1789,11437801047356919398438),(1792,12550733981),(1797,19646963250823611354791942),(1798,96768164479022),(1799,3288653839),(1805,11610996782),(1812,74962256293718160435380270),(1816,3408064),(1819,12886179873),(1820,1121528812259319953),(1824,10551929466763308433433),(1836,15975704552955713871886),(1837,132503030833198),(1842,14362787863),(1843,11142342363015744405542),(1848,9187564043226314358990),(1850,8855491110951476633678),(1855,13208350699117684908079),(1859,1504245711217672239),(1860,106114952986769),(1895,136904768676044),(1896,1121528813870309583),(1904,13824811023),(1906,136903694917843),(1918,9298244509318174482601),(1934,1040455771018895529),(1935,9298240006267967332522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123c0db826b1a09 0x3d43ef80770606 0x16d407080110fae 0x1c142fd861d001a) (w 0x1de0b083d70e62 0x14e03b805308bd 0x4402985f1002d 0x5e03b861d01c2)) (q (w 0x36439c81470d01 0x1fbc15282cf0bde 0xe6c32f87f100e2 0x14e1eb87310e0a) (w 0x8a06bc4b10c6d 0x10a408980210182 0x201c1cd865f0d6e 0x14c00685b501ae))) (q (q (w 0x17ec03b82b7002e 0x44070861d02c2 0x30c21a881c8043 0xadc00b80530042) (w 0x1874070801100ee 0x2a6200bc1610bf6 0x3400b854714ae 0x1c2006c1f302c2)) (q (w 0x379a00bc7f51852 0x396c55c40218602 0x4140e683f48047 0xe045678b0880a7) (w 0x1de4a48079018a 0x1e621e80d50639 0x36070800d08b5 0x158410a40c18f96)))) (q (q (q (w 0x15e02b845a8187 0x5c2061c0c30fd9 0x5c206bc3b70426 0xa4c06b80e1812e) (w 0x12fc0a140d78182 0x108c07b80b5016e 0xa3c5d588b1009a 0xedc0f68e0d040e)) (q (w 0x144c5d4844d0886 0xacc56d404d8392 0x184205ac4b10142 0xf242be89870452) (w 0x7c00580b504a6 0x58404f815b0512 0x44061401f8182 0x70a00fc15b003e))) (q (q (w 0x2d625880a1154a 0xe7a00fc01f00ad 0x7a02bc2af042e 0x144c01f40b781ae) (w 0xfe05b801f0182 0x2dc05180e10099 0x7e00f803f0182 0xfe0fb8abb1909)) (q (w 0x2f9c305897f0c21 0x94c2be85730452 0x9f414983d1007e 0x7bc1bf404d813e) (w 0xc845618963031e 0x1342b0842b130e 0x440b0827d089a 0x2cc2026c0c1003e))))) (q (q (q (q (w 0x15c02f83930452 0x17e00f80a304a6 0x68c1e582c10015 0x12ac2108023018a) (w 0x28c00f805f091a 0x201c03388e88047 0x8c03a848d098e 0x584226801f0e4e)) (q (w 0x46202fc0c1009a 0x25c02f821f049a 0x113402680a30046 0x58400f87270182) (w 0x17e5c887848047 0x13404f80230c35 0x144c72d8bb88047 0x10ec2268bc70346))) (q (q (w 0x8c0e4801f02c2 0x10ac1d6401f8182 0x7e1b3801e8047 0x227c2d580bb0cc1) (w 0x38c00f404d82e6 0x11f4373406788be 0x4403380a388be 0x18400d406782c2)) (q (w 0x206a00dc4230162 0x584288806703ca 0xfcc0738aee80c3 0x144c47281ba816f) (w 0x3b442a38ac9016e 0x30e58480c4816f 0x3b206bc0af0539 0x261c5ef82d7015e)))) (q (q (q (w 0x1c9c1f180b50532 0x132c2d840af8856 0x3862588a0d016b 0x39c4c380b512c5) (w 0x10ac71888b901c2 0x440b0806700c2 0x2054121877880c3 0x117c40988f71766)) (q (w 0x2bc1bb86c71036 0x584060829300ce 0xc2a030c01f00c2 0x144c78e832701ae) (w 0x274405b8b0913b6 0x1842a38bb70b66 0x58400f80c10022 0x4405180670856))) (q (q (w 0xf2c062401f82c2 0x19e1c080b080c3 0x235c4028e750e9d 0x28e1f4884b10ba) (w 0x1842057cafd0ef9 0x304258844d0546 0x80430840b582c2 0x12c44fd806f06a6)) (q (w 0x2d407e8123003e 0x584060839b0852 0x2de2a68774816b 0x3040c68d3507d9) (w 0x2bdc05b40d782c2 0x1fb41f486e3003e 0x201c00887dd01ae 0x2d640b8813016a)))))) (q (q (q (q (q (w 0x2d400889691a09 0x6344e0802a816f 0x58422f8011016e 0x22422740b5816a) (w 0x72400f80110886 0x7a2044c0b50182 0x2de05a80c10172 0x1a45fb818d0111)) (q (w 0x2dc0b080c1016a 0xac0c6803680d3 0x58405b839b0022 0x22c02f402b80d2) (w 0x71c17b40379c82 0x11ac163405f823a 0x19842628d8704b2 0x5840b9801105de))) (q (q (w 0x4dc1bf40698056 0x9942628c630766 0x7c00885f30b56 0x1a4015816102e6) (w 0x1e840a583ec8057 0x3400887d70f8a 0x9e2034c02b01a6 0x8840ee82cb145e)) (q (w 0x17c4682841d0852 0x1e740a5839b0caa 0x7c00687c30f8e 0xbda044c02b0b6a) (w 0x2d60d28e0f0b52 0x7c3ec8ca70fbd 0x2fd46538904816f 0x212c05a80b707da)))) (q (q (q (w 0x201c00f83e91a0a 0x27c44483170a62 0x1a401580d30112 0x7c120406982c2) (w 0x862044c02b01a6 0xac069801f17ea 0x2d40458960816b 0x34c1cd84290112)) (q (w 0x1fea034c02b00d2 0x2b0c6fb4089803e 0x2d6258802b003e 0x49427680fd0519) (w 0x63405a89a30566 0x2de258802b003e 0x2dc3ee88a507d9 0x13b205bc1610182))) (q (q (w 0x15d46c54007800e 0x1fc00383b501aa 0x7c04488e900ea 0x201c1cd8429013e) (w 0x1e05b80690056 0x22412484130169 0x3f403283810022 0x12c4003801f00da)) (q (w 0x4401c406d82c2 0x6343374039803e 0x197401b8e411a0a 0xe41748089197a) (w 0xde0088cbd0cba 0x7c003806902c2 0xda003c06d100e 0x68a00fc161003e))))) (q (q (q (q (w 0x724226851300a2 0x343e583b90876 0xaa006c02b0a8e 0xde0b080070e06) (w 0x3401b801f100d 0xac00385471112 0x44054400782c2 0xe1a003c0070056)) (q (w 0x121c06e400d861a 0x20a465983f88023 0xc7c003401f9046 0x1fcc62487f48057) (w 0xe61a28006806f 0x1b1c3e884391055 0x24d42e2405186ee 0x1f3c413882904e2))) (q (q (w 0x1f52034c3770e82 0x1b633f80df0872 0x1a03fc2bf000d 0xd240034089867e) (w 0x2de1a38006816b 0x1a05cc619000d 0xcec00340c18422 0x37e19b800681af)) (q (w 0x1a070c32f000d 0xd0c00340e782a6 0x3d60a8800681db 0x1a07bc617000d) (w 0xcf4003410d869e 0x4660158202822b 0x1a08dc02b0579 0x814003411d866a)))) (q (q (q (w 0x48e1078006823f 0x1a092c341000d 0xb0c00341378672 0x50e19680068277) (w 0x1a0a3c331000d 0xd2c003414b869a 0x5461998006829f 0x1a0a9c36b000d)) (q (w 0x644003416182c6 0x5c678f800682c7 0x1a0c8c395000d 0xac17041998742) (w 0x6b61d58006833b 0x1a0dbcced000d 0x341c00341c399d6 0x76e5c48006839b))) (q (q (w 0x1a0f5c2d5000d 0xf5400341ed84be 0x7ce1ef800683df 0x1a0fdc497000d) (w 0x380400341ff87c2 0x80e1f780068403 0x1a102c407000d 0x2a7c0034207881a)) (q (w 0x84633d8006841f 0x1a109c379000d 0x4cc003421587ce 0x85e5b180068267) (w 0x1a10cc417000d 0x2a8c003421d8502 0x9062548006843f 0x1a121c41b000d))))))) (q (q (q (q (q (q (w 0x107c00340a7814e 0x926015827e800f 0x178a015c02b0281 0x42406480cb01f2) (w 0x94e4ce839a8283 0x62a12ac5430315 0x2d4c2ee425f9bb2 0x2082135c0f90faa)) (q (w 0xa4157427198ca 0x1b421c87d08053 0x47608e809e80db 0x66213cc0ed0f4d) (w 0x1fea13ec0b9129a 0x6440cc405980b2 0x1c3436a419184fa 0x8520cccd9d02ca))) (q (q (w 0x175213ec0390a22 0x4ce145813313be 0x64605c85110321 0x1d7213fc4390fd9) (w 0x76a140c21d0256 0xaba144c28b18f2 0x334a147c38100ea 0x68c02b81230452)) (q (w 0xa4c12a856103d6 0x6d42ba8a6483d7 0x1820dac0d50ac2 0xe4c0d1803f0842) (w 0x62a030c09704aa 0xa7c0584229849e 0x11fa14ac50d0186 0x4ac6e7406d80da)))) (q (q (q (w 0x85c5f18215081e 0x144405c80c10322 0x36841c781868257 0x61e07b842b0e5a) (w 0xd5214cc0f7119d 0x1fb400ec01d00f6 0x1ee1bb86c70072 0x14603d80510fd9)) (q (w 0x37432e82a102dd 0x18ac58a80c480f7 0xa762258481132a 0x204c40d850f1029) (w 0xa860f8829f902e 0x1d7418c81e71c19 0xaae09582a08547 0x654151807500f5))) (q (q (w 0xaac040826f0516 0x47c0b083770d8e 0x34bc03d40818256 0xa601483ba80f7) (w 0x1ea0cac0890345 0x299203dc075035a 0x20403dc07b035a 0xddc363801c835b)) (q (w 0x1460d68050803b 0x6b4028806d00d1 0x206409583770d8e 0xe4145828080a3) (w 0x1f2c3b387ec80db 0x1b40b0828104b6 0x4ac040881900a2 0x1b6732822680a3))))) (q (q (q (q (w 0x20604c83970161 0xb6a04cc0e518d5 0x1bc12c829119be 0x544028406f8966) (w 0x1f4400e87c481cb 0x11fc12b8194803b 0x1f42095c71b0872 0x1f4c3e787d50cfe)) (q (w 0x337c05d82a6835b 0x2ee121836d040a 0xa610980290705 0x1440a2816304a6) (w 0x9fc00e420581ca 0x2141bb86c70072 0x37432e83eb02da 0x761028051028a))) (q (q (w 0x4ac21c812508fd 0x232c259806f0e36 0xfac0b6880701fa 0x1440a28ae70f96) (w 0x37432e83770d8e 0x7600e82050322 0x232c0e980d319bd 0x28b4532871918de)) (q (w 0xfac0b68075076a 0x7406e865d028a 0x7602880e5040a 0xa82026c0390099) (w 0x11143c1405184de 0x8cc67e406f82ee 0x44c27e806f0f4e 0x5cc0ab804d08a6)))) (q (q (q (w 0xa403a83770ea2 0x1f2c0b980511032 0x14600e8163009a 0x10ac18e824b0045) (w 0x58c02681730542 0x8cc2d5406f803a 0x1bc01485610be6 0x1460b1801d00a2)) (q (w 0xd6c11984f9025d 0x1be017817303c6 0xbc0b9826f00b1 0x1441f4884b003a) (w 0x1e40e0408582c6 0xe74108407982e6 0x396042801d021a 0x1a409680a31025))) (q (q (w 0x1440b180e508a6 0x7404280791032 0xe420a8132803b 0x30413e85870406) (w 0xa7a028c5110172 0x740f880390512 0x39603a806c810b 0x1ea092c1250345)) (q (w 0xa22028c051010a 0x18c404d407b939a 0x26e05380858806 0x169404d80850175) (w 0x80c0c88215130e 0x2e4060858717d2 0xa82042c511003a 0x26e02880850532)))))) (q (q (q (q (q (w 0x12c405080fd08c9 0xa403a806d044e 0x21400e82990136 0xac4184409b80a2) (w 0x9dc04e40a782ce 0x171c68288170f22 0x2ee02887cb0fda 0xc2405384631415)) (q (w 0xebc0a640a78962 0x29c6fb837b0c22 0x96c46040a78962 0x1d414f81f114ca) (w 0x1fb41cd86cd00da 0x7404d80bb014e 0x3a2042c051010a 0x86409b80f1053a))) (q (q (w 0x4fa04dc24b0346 0x3ac230845101b6 0x26c01480750b52 0x3384301402982c6) (w 0xf40298029192a 0x204463804f031e 0x12c40508a0d0862 0x254109821d00a2)) (q (w 0x21400e842b020a 0x3fc04983d28053 0x10ac561896318b2 0x1b4147836e807b) (w 0x1f2c24c8213100e 0x7410988cf007a 0xa60b18029010a 0x231c5118ee50c01)))) (q (q (q (w 0x184a027c4b11586 0x31bc2e681a30bea 0x1e441818d548103 0x68c706829b034a) (w 0x268c3f6808118f2 0x12641cd86b7043a 0x2ba040c1910022 0x1fec298831114ea)) (q (w 0x204029861101aa 0xfa442580dd0cba 0x126403a80510f96 0x1b402081690022) (w 0x58402788070322 0x27c014801d010a 0x11ac2af86128053 0x10ac4ca842507ca))) (q (q (w 0x5cc059809106be 0x1002020c01d0052 0x135c007404f8072 0x1409687ed0366) (w 0x2cc2658091009e 0x1ec03c404f82e6 0xa40208191009e 0x17a42904041803a)) (q (w 0x13144c387c90022 0x5cc00e80410932 0x46014802f08a6 0x3dc00ec1630541) (w 0x33a43c84029919e 0x6423f85f1062a 0xbd43388a648083 0x11fc028cd0504b6))))) (q (q (q (q (w 0x3dc06e865d0032 0x5c32b815280a7 0xa402982a9043e 0xa4c00c88cf01ee) (w 0x184200bc1630022 0x95425880a10abe 0x5bc07e81ee8053 0x1974149805700ea)) (q (w 0x5c0b1802901ba 0x13940a940538022 0x7ac12a801900a6 0x4400b81630052) (w 0xd7c03783cc802f 0x440b18019002e 0x61c1278106802f 0xa4c091821f078e))) (q (q (w 0x92c2ea40298022 0x48c014805717ae 0x10ac14180110526 0x93449c82f88053) (w 0x3dc353810712c6 0x175472d81b7022a 0xa0c01483bd0626 0x15a014c42b0022)) (q (w 0x86411481a30582 0x954149811f0246 0x87c35140538022 0x2840308431031e) (w 0x10ac14980190962 0x44029809f036a 0x9340c5405382c6 0x15c01e84c113ba)))) (q (q (q (w 0xf6008809f0526 0xf404b820901f5 0x10ac014816100a6 0x5e0b18011002e) (w 0xa6108806b0b4d 0x2d40d1854305e5 0x47c0088143007b 0x96c2b1401d803a)) (q (w 0x3f40b7807504a2 0xe6c214801905ee 0x14c086802880a7 0x4540db85430fda) (w 0x7400c80f70296 0x484146401d8022 0x17c418a879100be 0x206401780410276))) (q (q (w 0x7402c80190fda 0x58c00b83e91096 0x75c14f40178022 0x58c0f8811f0346) (w 0x45200ec01104aa 0xa607b814b036e 0x1e12020cc1d05e5 0x130426287690576)) (q (w 0x13c0be817902fe 0x97c020404f82c6 0x5c12a801d0052 0x197402840178022) (w 0x6403c80dd0fda 0x51c00b811d0022 0x760a88017813e 0x52c00b80e10079)))))))) (q (q (q (q (q (q (q (w 0xbf453240298022 0x197423f8d0504b6 0x21b41f5403d81ba 0x4400b8041828a) (w 0x6f401885aa80a3 0x2dc0a781a30016 0x5cc008801902be 0x1e9c00b80e701ea)) (q (w 0x643f6805102f2 0xf2018c011003a 0xa4c10f805b005e 0x7400b81450032) (w 0x4401881630052 0x71c6f783ea8053 0xf41468058807b 0x212c0a283eb01fa))) (q (q (w 0xa400b813b07d2 0xf600881630062 0xa401e802f00b1 0xa60b183e91096) (w 0x1fc09d840f14a5 0x4400e80290062 0x13c3f6401d802e 0x74008801900a2)) (q (w 0x6dc0a5825e8053 0x4400e82550052 0x27c06b8040803b 0x6400b801d00f2) (w 0xf1432840118022 0x13dc1008634802f 0xb4c0d681db08fe 0x47408a824101ee)))) (q (q (q (w 0x50c00ec01103e6 0x10fc10b81248053 0xa400e81470022 0x201c08985c08063) (w 0x6943e58513163a 0xaa400882d31536 0x58c2898029003a 0x1fb46fd8818807b)) (q (w 0x2a6c0d2839b0d6e 0x7415485130022 0x11a2018c1630062 0xe641628a2d050a) (w 0xf4018819f037e 0x76014801d0022 0x440b08efd03b5 0x170a014c0c1003a))) (q (q (w 0x47c1bb86570e82 0x206c0b085e70182 0x740b087ed060a 0xa63e588190052) (w 0xc60b9826f0151 0x23a014c01d0052 0x7400883ff03b6 0x7600e80310052)) (q (w 0x7600e80df013d 0xa67148f1d04e9 0xa4018c241013d 0x1022014c011003a) (w 0x47c28989eb036e 0x4400e80290182 0xf41038408807b 0x4400e80290392))))) (q (q (q (q (w 0x12640988854803b 0x25c00540298c22 0x90416981a31c36 0xf6008811d041e) (w 0x307a020c2d30401 0xdf42fa835d130e 0x28b404482a70036 0x6840058153012e)) (q (w 0x83c12082d3007a 0x6e08e8011003a 0x7201ec5130081 0xa2020c0110822) (w 0x28b415783810a46 0x13e0728a648053 0x10440380e50051 0x474008801d02c6))) (q (q (w 0x68a00dc01b0012 0x2e40a7820f000e 0x6c08e8011007a 0xd4c1948226800f) (w 0x2c70d832300ea 0x12c40b081db06c2 0xc6c0fc400b803a 0x240d1822d0b36)) (q (w 0x4428982d30016 0x6c08e801d0962 0x13a003c163000e 0xb4c00381a3045a) (w 0x47400881630a26 0x12c457f8806800f 0x341412d8a6500ea 0x22416c87ed0c1a)))) (q (q (q (w 0x1c06e865d0f96 0x22ea003c11d003a 0x40c30187910132 0x201c0a283eb01fa) (w 0x1f2c06e865d0dd6 0x1e00e8007028a 0x72c51680311785 0x8040ed8e368013)) (q (w 0x1c0b1851305a6 0x1e008811d0012 0x4404f81fb0375 0x74003854719a6) (w 0x7240c540078022 0x1e008801d000e 0x1e02004c1970859 0x39fa005c82104d2))) (q (q (w 0x1f5441188291986 0x6e28881708023 0x204c3e582690ef1 0x760038a49102e) (w 0x3552014c5290fe5 0x1fb2018c8d5099a 0xf61f488a3027a 0xa2020c5291065)) (q (w 0xf4003404f807a 0x114c3e5803d8062 0x1c1eb8659009e 0x5b2028c1f1003a) (w 0x104c058402b8056 0x1d428e822f0702 0x1f142708533035e 0x1c8421b87ef0fea)))))) (q (q (q (q (q (w 0xa41f4884b06ee 0x3dc02085810b12 0xae01582268083 0x8ec2c08589006d) (w 0x15943f787c50056 0xddc3908cbd0cba 0x14440208437006f 0x14400e800701ee)) (q (w 0x1f140c187f08083 0x10dc029c7ef0fea 0x10401483e91096 0x1e2a020c01d000e) (w 0x9a402e877300d6 0xf5c32c87ef0fea 0x1ac0bd4057800e 0x15c00380330ad6))) (q (q (w 0x1f2c22983770d8e 0x1f2c1eb86590062 0x74003804108a6 0x2e401b804e8067) (w 0xfa4425851100a6 0x740038437000e 0x1c00e802900a2 0x14440b88052806f)) (q (w 0x196401883e91096 0xc141b4404187ae 0x2a029c821009f 0x312403a82f1006a) (w 0x204c0b9800708de 0x1c84003858b04ce 0x28c401400b86ee 0x44005805308e6)))) (q (q (q (w 0x5e400d87a700d2 0x1f2c018804104ce 0x212c32c803708a6 0x14401983e907ae) (w 0x1fb2005c01d000e 0x21844094011803a 0x2704008401b84ce 0x6a008c817000e)) (q (w 0x76200dc3e91146 0x24ac32982ad0dda 0x9cc0a0810f0226 0x6bc287853703fa) (w 0x1fdc3f8820b054a 0xc61f4884b0fde 0xce15682fb05cd 0x209405f80210be1))) (q (q (w 0x35841304021826a 0x228c27084550c9a 0x45201ac1af07d2 0xab401a803783e2) (w 0x355417682a90572 0xf5c32c87ef035e 0x1ea201ac1130172 0x1c0d7882f031a)) (q (w 0x399c15480368083 0x5e40bf804105da 0x1f2c2298113006a 0xf5c32c83e91146) (w 0xd609680b9000e 0x14dc176838b112d 0x82c0d7850f07f2 0xde3f787f70fe2))))) (q (q (q (q (w 0xae4043892b0365 0x399c17682450602 0x5fc0208d550066 0x44c01b826702f2) (w 0x228c3e58453000e 0xf5c32c83e91096 0x4b400280350083 0x2e005801d0022)) (q (w 0x24ac15685eb00e1 0x8c41398141021e 0x82c0d7853b07f2 0x1fbc3fa87c50fe2) (w 0xf5c39883e91096 0x1b1c21c8d4c8023 0x358200ec00706ee 0x209c5b088790572))) (q (q (w 0x14e11883f880a3 0x228c270886100a2 0xf5c32c803307d2 0x43c131892a80a3) (w 0x89c237802b0282 0xcc39880dd0cba 0x341202bc3d70cb2 0x14602880570476)) (q (w 0x43c4958d61048d 0x75417582b916c2 0x68c18288790ece 0xcc0288821103a) (w 0x228c30e80bd003a 0x1c1eb865907d2 0x34140068354803b 0x18742ff813907b2)))) (q (q (q (w 0x13ba006c3770d8e 0x9242ef40598472 0xc08b85eb0d56 0x541c280039256) (w 0x353c11387c70282 0xddc363825b0476 0xad43b783d70e62 0x14c428f87cf03fa)) (q (w 0xe6c02c851b0a76 0x1f341f4884b01f2 0x17621780b080b7 0x1f3c006805b09dd) (w 0x743e680f90fa6 0x56c00880070736 0x1c00580390c3a 0x460f28154801b))) (q (q (w 0x7f46d88d9d0e19 0x68c11881d504e6 0xa940d780bd0d86 0x16d43f787c50fe2) (w 0x761f4884b0c3a 0x1df40d18e390ffd 0x22c03e805300b7 0x123a02fc1af09c2)) (q (w 0x16c278850d017e 0x15c045807d0476 0x17ec2da81af00be 0x1cc41f4884b1146) (w 0x221c403405787ae 0x2b404681130f26 0xad43bd8e390ffa 0x187405e80570346))))))) (q (q (q (q (q (q (w 0xf6450f40578736 0x91c2ff81390362 0x1f2a02dc3e91146 0x4400e805780ae) (w 0x1c01c800d0bf6 0xaa006c00b0a22 0xbaa008c0dd0cba 0xcc3b38b591b3a)) (q (w 0xf5c32c8bff18fa 0xb9a00ec0830116 0x9ca015c2ad05fe 0x8c40fe81f51b72) (w 0x20a428683f90356 0x6bc01583e91096 0x1012019c3d70cb2 0x7f40fa850d0ca2))) (q (q (w 0x13840088141021e 0x1cc41f4884b044e 0xf5c32c81af0056 0xdf45d0874c80bf) (w 0xfa442580770412 0x1154112835680c3 0xae40d5892b0bfe 0x1843ff80550a1a)) (q (w 0x1d4043808b00fa 0xfa4425802b00be 0x6bc1eb87310cb2 0x194c6f24055800e) (w 0x50408781df03fa 0x1cc4113846f09c2 0x212c0d7851b07ae 0x36d43c0406187d2)))) (q (q (q (w 0x184045807d1006 0x9c4413851b0a62 0x212c2da81af00aa 0x1c3202ac00707d2) (w 0x115c1d485410456 0xb9447e82230a4e 0xddc3a081a705c6 0x77c111406b8bce)) (q (w 0x914123892b060e 0x43c036c06b0056 0x19741138aff0282 0x228c1bb874101ba) (w 0xf5c398865907d2 0x342037c5e7103a 0x1ff43bd8209085e 0x1bc03a808b00fa))) (q (q (w 0x1c02a88211046 0xe8c0b240558b6a 0x5040c482a51216 0xfa442583770e82) (w 0x179c0d783d70e62 0x1be02f80830116 0x242c033c42f00cd 0xbaa038c3050b7a)) (q (w 0x1f400e807100de 0x1964019805f00ea 0x200a00ec1af07ae 0xe0403a808b00ba) (w 0x15e436180610f02 0x743fa8271104e 0x761f4884b0b6a 0x7441082870fdd))))) (q (q (q (q (w 0x76003837700aa 0x17642c880471251 0xce27085ff0272 0x25b418783dd0da1) (w 0x6c400a83f8808f 0x89c0b685f9008e 0xe8c3a880dd0cba 0xddc3a083e91096)) (q (w 0x1d40838c8e808f 0x1f4c5a987cf008e 0x1f3413587d501f2 0x58c1eb8731003a) (w 0x156006800b000e 0x44c4038abb0389 0xf5c32c81af05da 0x7846aa405d800e))) (q (q (w 0x146c6d883a5071a 0x2b4202fc1af0d86 0x3ac0328cef0702 0x3f408988071576) (w 0x201a037c007035e 0x147423685311d9e 0x18203cc3e91096 0x1e2008c0110a1a)) (q (w 0x14342ed877d00ce 0x194c38786db00be 0x1bc02e82b91ac2 0x17ec2da807706fa) (w 0xf5c32c83e91096 0x22c0438075035e 0x176003807d0106 0xb2c06c892b0065)))) (q (q (q (w 0xfac17582ed019a 0x39fc1fc83a50332 0x1743ff88050a1a 0x44043808b0106) (w 0x212c2fd85b5035e 0x1c1eb865907d2 0x340b188130067 0x1512006c00b00aa)) (q (w 0x91400a83a503be 0xa5202ac3f9079e 0x323c4378061885e 0x343e5406780ea) (w 0x774110827a801b 0x1be23784e106ca 0x1fbc0bc817d047d 0x704052806e80f3))) (q (q (w 0x16d4237825b06e6 0x3646d8406f82e6 0x24d463e850d00e2 0x2f40d140718b6a) (w 0x9c038805d1c72 0x358438783a70382 0x1bc03a808b00fa 0xbac17682b9055a)) (q (w 0x1f2c0898173035e 0x19641f4884b08a6 0x1e2013c00707ae 0x2c0b18027074e) (w 0x224005c00d02e6 0x9e05c8216801b 0x7c440b801b0fd9 0x34003800b004e)))))) (q (q (q (q (q (w 0xe940b2400d8f96 0x1cc44e080308037 0xa6014803187ae 0x17ec01880210fe5) (w 0xb240d780b50052 0x861f4884b1146 0x8440f89c10fdd 0x1c00687cb0112)) (q (w 0x265c1f4400d8016 0x12460181188043 0xc608486688053 0x1760448d050fdd) (w 0x12e43d4818501e5 0x367440387930292 0x2bfc0b680fd0206 0x1be06e865d044e))) (q (q (w 0x1bc11e80311ac1 0x15e45b08b590ef6 0x7402e80890fde 0x1964006800b0592) (w 0x2d40b1800707ae 0x23043f8405d8016 0x1c4402f850d0112 0x21c04586530db6)) (q (w 0x17ec0d785b50062 0x2c2b3846f008a 0xfa442583770d8e 0x1c02e83d70cb2) (w 0x1160068163003a 0x2ffc3f880610ee5 0x20c03e8e0b00ea 0xb240188011010e)))) (q (q (q (w 0x19641f4884b0b6a 0x11404481af07ae 0x34005801d0bf6 0x2d4003805d02c6) (w 0x5040d440118016 0x91411381fd03ea 0x1cc41f488a30042 0x212c033401d87ae)) (q (w 0x6a2010c7cf07d2 0x22402a87c504ba 0x1162da82c90bf6 0x1f4c1358b53008d) (w 0x740a085f9008a 0x1f54010822702da 0x228c06e865d0592 0x1f341eb873107d2))) (q (q (w 0xfe2010c7cf01f2 0xf041c0857100b2 0x1f1421780c50162 0x22403a8c8f10de) (w 0x1c5c1cd82c9003a 0x1f3c07c87cd07d2 0x6a400a851e803b 0x5b40a085f90ca2)) (q (w 0x212c06e865d044e 0x1161eb873107d2 0x8f411d82310a3d 0x1f1412e8b61008a) (w 0x8430e801d0112 0x443e680f90f9e 0x340b183e91096 0x3600582c9000e))))) (q (q (q (q (w 0x2c00680890151 0xd432c803c8023 0x9c0f8808907ae 0x343e584530016) (w 0x1e9a00ec0070022 0x1fbc0bc8d6704da 0x2c00680890656 0xc0449580688043)) (q (w 0xc40438041006e 0x212c16481131aaa 0x2241eb865907d2 0x159c0d7800b08a6) (w 0x343e5802108de 0x4b40038011003a 0x2c00680110112 0xd9401b87f2804f))) (q (q (w 0x1f2c22981131aaa 0xf5c32c83e91096 0x22401081af004e 0x7400687cb0016) (w 0x2c05a80070022 0x3629e81a28017 0x4640f820d0fdd 0xfe43c0853902c9)) (q (w 0x1d3440a842f1cfe 0xca00ec209035e 0x1dc1be801d007e 0x1c0d783e91096) (w 0xfe429a8164803b 0x6c28d40219cfe 0xfa442581350d86 0x8440a4027835e)))) (q (q (q (w 0x212c00e8027035e 0xfac404815d07d2 0x201c0b6808300ea 0x51406e865d0dd6) (w 0x1c00581631026 0x39fc00d83f8803b 0x6bc00e87ff0037 0x5741f4884b1026)) (q (w 0x19740b6808307d6 0x2c0a2816301ba 0x21d4058401d800e 0x1dec01c8011085e) (w 0x15a008c0070ffa 0x18743f88051016a 0xfa4425801b035e 0x6bc010401b835e))) (q (q (w 0x844e087f08043 0x4401c801b004e 0x5740b680750106 0x51437583eb1012) (w 0xe6c21483770d8e 0x7400383d70e0a 0x2e3e581630016 0xbaa008c0431639)) (q (w 0x2f0c0e7401b847a 0x912008c0070022 0x1994403401d81de 0x172c35b801a8043) (w 0x20aa00dc9430736 0xddc6828267050e 0x91c1108028804f 0x3c46354029848a))))))))) (q (q (q (q (q (q (q (w 0x3ac30682d119de 0x12e43fb8a1b0076 0xd64416879b1382 0x2d6417d89c68063) (w 0xe0474383c51b3a 0x20943cb84b900ca 0x40c07e801d04ce 0x740b587ec803b)) (q (w 0x201c01886cd0dca 0x40c06e865d15fe 0xe6c45a822701fa 0x1c005816102c6) (w 0x224744401d8ff6 0x13fc4e08bff032e 0x76003801d17da 0x9c23f816b044d))) (q (q (w 0x37432e8aff100e 0x58400e8ee1000e 0x1b200ec00702c6 0x1adc3fa87f10bce) (w 0xe6c45a83770e82 0x91a013c10f0212 0xc1c49540319256 0x1ac11182470056)) (q (w 0x14c440a88190bce 0x13dc0138efd06e2 0x1d0435b85151036 0x1c1e185b506ee) (w 0x43c084839b116a 0x37432e8aff044e 0x2c00e8ee10a26 0x760b1800702c2)))) (q (q (q (w 0x11042f182e50051 0x201c00889e10a16 0x424089810f02da 0x197445a873101fa) (w 0x3741cd83d7044e 0x82013c565000e 0x4601385130022 0x8640b8235000d)) (q (w 0x1d403e80090ef1 0x7401080110013 0x8da008c0070016 0x865d48ae303ce) (w 0x1fb400d81930ef1 0x89c03a807d0046 0x44c0b080110786 0x58c2898021100e))) (q (q (w 0x46003800b003a 0x201c00880090cc9 0x1c0b185130042 0x263e5800b003a) (w 0x22c1cd8e590159 0x460f480088017 0xbda00dc00701c6 0x28a45c9401d839a)) (q (w 0x11c1fd40218852 0x39c43218b408047 0x144c0b085471672 0x9e00d800902c6) (w 0x17e402d823900a9 0xe6c45a80c70a1a 0xae1c2819a8053 0x17e402a81a50315))))) (q (q (q (q (w 0x6e401840338a1a 0xc61318b590d0e 0x37dc03284130251 0x202a01ac1f70962) (w 0x31c06e86e50056 0x1c04580ad02ba 0x31c40980350066 0x2b40ae88b501fa)) (q (w 0x22c2fd80190736 0x1fec00385b502c6 0x9e00d8009004e 0x2d643288687024d) (w 0x206a019c26316c2 0x15a42ef403582c2 0x4c08d8e87048e 0x2d6401886a9002a))) (q (q (w 0xee08c8246806f 0xcc34580010026 0x612e80c716b2 0xda009c0271031) (w 0xf5c39880dd0dca 0xde045839b116a 0xd45ab85e70002 0x1b3445a80c70026)) (q (w 0xe6c056815d0016 0x1c045851505ba 0x24ea005c0110012 0x89c0c480cf019a) (w 0x4e1eb873107d6 0xd606480cb0a4d 0x20146c5858910e1 0xddc3ba87510cae)))) (q (q (q (w 0x2c3f488030af2 0x2400c800702c2 0x12a005c0270036 0x57406e81110216) (w 0x70c4088385015a 0x144404581551046 0x201201ec565000e 0x144400d803d02aa)) (q (w 0x974014403d8016 0x2b4413882109de 0xa61cd808b02ba 0x760a5801d0519) (w 0xddc3a0809d00e5 0x44400b8814807f 0x17ac5b088071aa6 0x1b942bc84ef007e))) (q (q (w 0x574063839b01ba 0x204c00e8007015a 0x2b407e801903fe 0x16d4014815d028a) (w 0xe240014017800e 0x16c11c83f9003e 0x143412e82630bf2 0x5c411882909de)) (q (w 0x2b40ae80c70052 0x1b342da82dd0116 0x1c1eb87310736 0x5425285de8007) (w 0x8e408a83f90552 0x974131805b03e2 0x13bc0a280c70bf2 0x19741cd822702da)))))) (q (q (q (q (q (w 0x14341eb873101ba 0x8ec11e8052802b 0x1ffc07b80151a0a 0xc3fe8803100a) (w 0x6c2da8009007a 0x44013800b000e 0x13bc5ab80008007 0x645a86cd1042)) (q (w 0x263200ac0c70055 0x11241ba84590b32 0x1b3c354811b1276 0x9741318b6116b2) (w 0x5e3668b5709de 0x37437282dd002a 0xe6c04583d70e62 0x56056815d018e))) (q (q (w 0x2d640d4868b0075 0x7645a84ef04ba 0x57400080151031 0x16d416e808b015a) (w 0x62b280070736 0x177c23b85170435 0x5c123811b1276 0x745ac80490d52)) (q (w 0x37432e816d09de 0x1cc41bb8741116a 0xe6c3668b5707ae 0x62400ac013006a) (w 0x200c46b8013006a 0xb742b280010ffa 0x630e80070b6a 0x1ab42ef819d0be1)))) (q (q (q (w 0x6c40d486510bda 0x13bc2fc825d00aa 0x1cc4413882104e2 0xe6c45a808b07ae) (w 0x5e056815d018e 0xe6c40e803709dd 0x76056815d018e 0x179c00a850d0045)) (q (w 0x179c5ab801d002b 0xe6c366808b002e 0x4c01a8188802f 0x200c46b8015003b) (w 0x187400080170ffa 0x9c00580110006 0x16d400482dd000e 0x38c00340018036))) (q (q (w 0x2e05580208007 0x1d403e8ba10185 0x1c00185470016 0x24000839b02c6) (w 0x742001c01102c2 0xa4c003818b00c6 0x31e40e8818a8017 0xe6c003802104b6)) (q (w 0x30c1d8818a8023 0x4403a807d1742 0x1c0b080030016 0x58c00480010526) (w 0x204466e801c8007 0xcc682400b901e 0x42c088818902da 0x22d406e865d0026))))) (q (q (q (q (w 0x461cd86cd16ae 0x563fa83f10fed 0x7b43cd81210c7d 0x86c26f85e7062a) (w 0xb424c83770e82 0x126429880151032 0x58400c802d15c6 0xddc3a081630a26)) (q (w 0x1b842ac879a802b 0x5e21588110f06 0x156401881010f1d 0x2c3bb80351a0a) (w 0x179c00880131016 0x20642bc801716ae 0x1b3445a801503d2 0xb74003839b06ee))) (q (q (w 0x240b181610a2a 0x2e000801b0006 0x60449c814705e9 0x27c3a6828312fa) (w 0x6c0b0842b15d2 0x2400080030016 0x272c4b1401182c6 0xa0c5eb8bdf0b9e)) (q (w 0x58c00882930856 0x4004801b0016 0x63426740018006 0x99c02740039c6e) (w 0x2600388171032 0x1e9c0ac896b1029 0x1fec40b8cd11036 0xddc3a880dd0cba)))) (q (q (q (w 0x1fb401c80ed0017 0x422987cb0226 0x992008c163000e 0x2c007887f0826) (w 0x5cc09681b3000a 0x114c1bb87210226 0x240008363000e 0x163e581630022)) (q (w 0x652004c0010152 0x5cc4d5886b05be 0x2c0698cfc8017 0x40b980091522) (w 0x260f48005800a 0x400280190005 0x2e31a80008007 0x133a007c02f00e5))) (q (q (w 0x3e2f3800f04da 0x3c012826d0f05 0x114c1bb87411032 0xc005810d02fe) (w 0x1400380090032 0x38dc00040038002 0x198435c85f2800b 0x2052003c17308fa)) (q (w 0x205c40d88190cfe 0xc003804d02c6 0x325c00640078002 0x5dc3c887790112) (w 0x1c13c817302ea 0x8cc3c840078002 0xc00287ed02fa 0xa5c0ca40058002))))))) (w 0x1c00289ab09ea 0x81730006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h45 h55 h57 h59 h61 h79 h92 h94 h95 h97 h109 h112 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4110,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1046 u17 17),Z1985,(R Z3093 u59 59)⟩,⟨Z310,Z1212,Z2197,Z3489⟩,⟨(R u15 Z517 15),Z1399,(R (R u112 Z2482 112) u128 128),Z3784⟩,⟨Z789,Z1746,(R Z2748 u119 119),Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z2040,(R (R Z3199 u30 30) u61 61)⟩,⟨(R Z351 u79 79),Z1231,Z2232,Z3542⟩,⟨Z548,Z1464,Z2624,Z3826⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2783,Z3946⟩⟩,⟨⟨Z194,(R (R Z1151 u31 31) u55 55),Z2064,(R u63 Z3268 63)⟩,⟨Z404,Z1264,(R u112 Z2266 112),Z3595⟩,⟨(R Z616 u92 92),(R u94 Z1528 94),(R Z2670 u50 50),Z3858⟩,⟨Z951,Z1852,(R Z2881 u55 55),Z4033⟩⟩,⟨⟨Z244,Z1186,(R u98 Z2148 98),Z3341⟩,⟨(R u65 Z447 65),Z1344,(R u63 Z2399 63),Z3683⟩,⟨(R u94 Z716 94),(R u94 Z1552 94),(R Z2697 u114 114),Z3883⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,(R Z2005 u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z318 15),Z1216,Z2205,Z3496⟩,⟨(R u15 Z524 15),Z1404,(R (R u112 Z2487 112) u128 128),Z3791⟩,⟨(R u112 Z816 112),Z1765,Z2753,Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2044,Z3211⟩,⟨Z377,Z1235,(R u112 Z2250 112),Z3553⟩,⟨(R Z560 u79 79),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨Z924,(R u34 Z1813 34),Z2793,Z3955⟩⟩,⟨⟨(R u1 Z211 1),Z1156,(R (R Z2086 u33 33) u45 45),Z3317⟩,⟨(R u1 Z420 1),Z1288,Z2273,Z3616⟩,⟨(R u15 Z620 15),(R u94 Z1533 94),Z2679,Z3862⟩,⟨Z961,Z1881,Z2898,Z4039⟩⟩,⟨⟨Z275,Z1192,(R u98 Z2157 98),Z3399⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),(R u127 (R u112 Z2416 112) 127),Z3697⟩,⟨(R u15 Z735 15),(R (R Z1628 u30 30) u31 31),Z2719,Z3895⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R u57 Z2968 57),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4123,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1064,(R Z2010 u119 119),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z332,Z1223,(R Z2219 u123 123),Z3517⟩,⟨(R u15 Z530 15),Z1411,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3800⟩,⟨Z820,Z1778,Z2762,(R (R Z3930 u45 45) u109 109)⟩⟩,⟨⟨Z175,(R u94 (R u82 Z1119 82) 94),(R u112 Z2051 112),(R u94 Z3223 94)⟩,⟨Z389,(R u57 Z1242 57),(R u112 Z2255 112),Z3575⟩,⟨Z574,(R u94 Z1480 94),Z2647,Z3837⟩,⟨Z936,(R u98 Z1829 98),(R Z2804 u114 114),Z3960⟩⟩,⟨⟨(R u65 Z226 65),(R Z1176 u95 95),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3325⟩,⟨(R u1 Z426 1),(R u94 (R u82 Z1319 82) 94),(R (R Z2351 u45 45) u48 48),Z3632⟩,⟨Z650,(R u94 Z1538 94),Z2683,Z3873⟩,⟨(R Z966 u81 81),(R (R Z1900 u97 97) u109 109),(R (R Z2907 u119 119) u128 128),Z4046⟩⟩,⟨⟨(R Z294 u66 66),Z1199,Z2166,Z3452⟩,⟨Z488,(R (R Z1388 u92 92) u95 95),(R u112 Z2465 112),Z3722⟩,⟨(R (R u15 Z750 15) u31 31),(R u94 Z1646 94),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z1023,Z1955,Z3003,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4131 u45 45) u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1071 u81 81),Z2021,(R u127 Z3165 127)⟩,⟨Z345,Z1227,Z2223,Z3536⟩,⟨Z541,Z1415,(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨(R Z824 u79 79),Z1792,(R Z2776 u50 50),Z3938⟩⟩,⟨⟨Z187,Z1130,(R u112 Z2055 112),(R u127 Z3255 127)⟩,⟨Z400,(R u57 Z1251 57),Z2259,Z3582⟩,⟨(R Z612 u92 92),Z1491,Z2655,Z3847⟩,⟨(R Z941 u17 17),(R u98 Z1839 98),Z2874,Z4028⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3333⟩,⟨(R u65 Z440 65),(R u94 (R u82 Z1332 82) 94),(R u112 Z2370 112),Z3644⟩,⟨Z675,(R u94 Z1542 94),Z2693,Z3879⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),(R u57 Z2922 57),Z4053⟩⟩,⟨⟨(R u15 Z305 15),Z1205,Z2185,Z3464⟩,⟨(R Z506 u66 66),(R (R Z1393 u95 95) u123 123),(R u112 Z2472 112),Z3763⟩,⟨(R u15 Z780 15),(R u98 Z1735 98),Z2743,(R (R Z3908 u45 45) u109 109)⟩,⟨Z1037,(R Z1979 u55 55),(R (R Z3016 u114 114) u121 121),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4112,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1048 u17 17),Z1988,(R Z3094 u59 59)⟩,⟨(R u15 Z314 15),Z1213,Z2198,Z3491⟩,⟨(R u15 Z518 15),Z1400,(R (R u112 Z2484 112) u128 128),Z3786⟩,⟨Z791,Z1751,(R Z2749 u119 119),Z3917⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2041,(R (R Z3200 u30 30) u61 61)⟩,⟨(R Z352 u79 79),Z1232,Z2233,Z3543⟩,⟨Z554,(R (R Z1468 u30 30) u31 31),Z2630,Z3827⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1801 34),Z2787,Z3949⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1153 u31 31) u55 55),(R u57 Z2067 57),(R u63 Z3269 63)⟩,⟨Z405,Z1273,(R u112 Z2267 112),Z3596⟩,⟨(R Z617 u92 92),(R u94 Z1529 94),(R Z2671 u50 50),Z3859⟩,⟨Z952,Z1855,(R Z2883 u55 55),Z4034⟩⟩,⟨⟨Z249,Z1187,(R u98 Z2151 98),Z3392⟩,⟨(R u65 Z449 65),Z1349,(R u63 (R u15 Z2401 15) 63),Z3684⟩,⟨Z719,Z1606,(R Z2699 u114 114),Z3884⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4119,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1057,(R Z2007 u119 119),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z320 15),Z1217,Z2211,Z3498⟩,⟨(R u15 Z525 15),Z1406,Z2488,Z3792⟩,⟨Z817,Z1766,Z2755,Z3925⟩⟩,⟨⟨⟨Z158,Z4163,Z158,Z158⟩,(R u82 Z1109 82),(R u112 Z2045 112),(R u94 Z3212 94)⟩,⟨Z378,Z1236,Z2252,Z3559⟩,⟨(R Z564 u79 79),(R (R Z1473 u31 31) u61 61),(R Z2644 u123 123),Z3832⟩,⟨Z926,(R u98 Z1826 98),Z2794,Z3956⟩⟩,⟨⟨(R u1 Z212 1),Z1158,Z2094,Z3318⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),Z2329,Z3617⟩,⟨(R u15 Z621 15),(R u94 Z1534 94),Z2680,Z3864⟩,⟨Z962,Z1882,Z2901,(R (R Z4040 u45 45) u109 109)⟩⟩,⟨⟨Z277,Z1196,(R u98 Z2160 98),Z3405⟩,⟨Z460,(R (R Z1366 u31 31) u59 59),(R u127 Z2425 127),Z3704⟩,⟨(R (R u15 Z747 15) u31 31),(R (R Z1629 u30 30) u31 31),(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R u57 Z2969 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4127 u45 45) u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1065,Z2011,(R (R Z3123 u92 92) u128 128)⟩,⟨Z333,Z1224,(R Z2220 u123 123),Z3521⟩,⟨(R u15 Z531 15),Z1412,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3801⟩,⟨(R u112 Z821 112),Z1780,Z2767,Z3934⟩⟩,⟨⟨Z184,(R u94 (R u82 Z1120 82) 94),(R u112 Z2052 112),(R Z3224 u128 128)⟩,⟨Z392,(R u57 Z1245 57),(R u112 Z2256 112),Z3577⟩,⟨Z588,(R u94 Z1481 94),Z2652,Z3839⟩,⟨Z937,(R u98 Z1836 98),(R Z2805 u114 114),Z4017⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1177 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3327⟩,⟨Z429,(R u82 Z1322 82),(R u112 Z2367 112),Z3635⟩,⟨Z652,(R u94 Z1539 94),Z2690,Z3874⟩,⟨(R Z967 u81 81),(R (R Z1903 u97 97) u109 109),(R (R Z2909 u119 119) u128 128),Z4048⟩⟩,⟨⟨(R Z298 u66 66),Z1200,Z2170,Z3460⟩,⟨Z497,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u112 Z2466 112),Z3724⟩,⟨Z777,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2734,Z3903⟩,⟨Z1025,Z1958,Z3004,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4132 u45 45) u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1072 u81 81),Z2027,(R (R Z3175 u109 109) u121 121)⟩,⟨(R Z347 u79 79),Z1228,Z2226,Z3538⟩,⟨Z542,Z1416,(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),(R Z2779 u50 50),Z3939⟩⟩,⟨⟨(R Z189 u66 66),Z1132,Z2056,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z401,(R u57 Z1254 57),(R u112 Z2261 112),Z3591⟩,⟨Z613,Z1492,Z2656,Z3848⟩,⟨Z948,(R u98 Z1840 98),Z2877,Z4029⟩⟩,⟨⟨(R u65 Z237 65),Z1182,(R u34 Z2125 34),Z3335⟩,⟨(R u65 Z441 65),(R u82 Z1334 82),(R u112 Z2371 112),Z3651⟩,⟨(R Z692 u30 30),(R u94 Z1545 94),(R Z2694 u114 114),Z3880⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),(R u57 Z2932 57),Z4054⟩⟩,⟨⟨Z307,Z1208,(R Z2193 u59 59),Z3465⟩,⟨(R Z510 u66 66),Z1395,(R u112 Z2474 112),Z3765⟩,⟨(R u15 Z782 15),(R u98 Z1736 98),Z2744,Z3912⟩,⟨Z1038,(R Z1982 u55 55),Z3071,(R (R Z4104 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4113,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1051,Z1991,(R Z3096 u59 59)⟩,⟨(R u15 Z315 15),Z1214,Z2200,Z3493⟩,⟨(R u15 Z519 15),Z1401,(R (R u112 Z2485 112) u128 128),Z3787⟩,⟨Z814,Z1763,(R Z2750 u119 119),Z3918⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),(R u112 Z2042 112),(R (R Z3201 u30 30) u61 61)⟩,⟨Z353,Z1233,Z2239,Z3546⟩,⟨Z558,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2636,Z3828⟩,⟨Z917,(R u34 Z1802 34),Z2788,Z3950⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1154 u31 31) u55 55),(R u57 Z2074 57),(R u63 Z3271 63)⟩,⟨Z406,(R (R Z1285 u81 81) u121 121),(R u112 Z2268 112),Z3613⟩,⟨Z618,(R u94 Z1530 94),(R Z2673 u50 50),Z3860⟩,⟨Z953,Z1868,(R Z2884 u55 55),Z4035⟩⟩,⟨⟨Z261,Z1190,(R u98 Z2152 98),Z3395⟩,⟨(R u65 Z450 65),Z1355,(R u63 (R u15 Z2402 15) 63),Z3686⟩,⟨(R u15 Z725 15),Z1623,Z2700,Z3885⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),Z2965,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,(R Z2008 u119 119),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z329,Z1218,Z2214,Z3500⟩,⟨Z528,Z1407,(R u57 Z2499 57),Z3793⟩,⟨(R u112 Z818 112),(R Z1768 u33 33),Z2756,Z3928⟩⟩,⟨⟨⟨Z159,Z4164,Z159,Z159⟩,(R u94 (R u82 Z1113 82) 94),(R u112 Z2046 112),(R u94 Z3221 94)⟩,⟨Z386,(R u57 Z1239 57),Z2253,Z3560⟩,⟨Z565,(R u94 Z1478 94),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨Z934,(R u98 Z1827 98),Z2795,Z3957⟩⟩,⟨⟨(R u65 Z221 65),Z1161,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3319⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),Z2348,Z3619⟩,⟨(R u15 Z630 15),(R u94 Z1535 94),Z2681,Z3866⟩,⟨Z963,Z1888,Z2904,Z4044⟩⟩,⟨⟨Z287,Z1197,(R u98 Z2161 98),Z3424⟩,⟨Z471,(R (R Z1367 u31 31) u59 59),(R u112 Z2462 112),Z3706⟩,⟨(R (R u15 Z748 15) u31 31),(R (R Z1630 u30 30) u31 31),(R (R Z2722 u55 55) u61 61),Z3900⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R u57 Z2972 57),(R (R Z4069 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4128 u45 45) u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1069,Z2014,(R u127 Z3152 127)⟩,⟨Z336,Z1225,(R Z2221 u123 123),Z3524⟩,⟨Z532,Z1413,Z2594,Z3803⟩,⟨(R u112 Z822 112),Z1789,Z2768,Z3935⟩⟩,⟨⟨Z185,(R u82 Z1121 82),Z2053,(R u63 Z3235 63)⟩,⟨Z398,Z1247,Z2257,Z3578⟩,⟨Z598,(R u94 Z1482 94),Z2653,Z3841⟩,⟨(R Z938 u17 17),(R u98 Z1837 98),Z2859,Z4019⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1179 u95 95) u119 119),Z2117,Z3328⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R u112 Z2368 112),Z3639⟩,⟨(R (R Z666 u79 79) u109 109),(R u94 Z1540 94),Z2691,Z3875⟩,⟨Z970,(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),Z4049⟩⟩,⟨⟨Z300,Z1201,Z2172,Z3462⟩,⟨Z498,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u112 Z2468 112),Z3745⟩,⟨(R u15 Z778 15),(R u34 Z1723 34),Z2735,Z3906⟩,⟨Z1027,Z1962,Z3007,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1074 u81 81),Z2030,Z3177⟩,⟨(R Z348 u79 79),Z1229,Z2227,Z3539⟩,⟨Z546,Z1418,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),Z2781,Z3944⟩⟩,⟨⟨(R Z190 u66 66),Z1135,(R u112 Z2057 112),(R u63 Z3265 63)⟩,⟨Z402,(R Z1256 u17 17),(R u112 Z2262 112),Z3593⟩,⟨(R Z614 u92 92),(R Z1499 u95 95),Z2664,Z3849⟩,⟨Z949,(R u98 Z1841 98),Z2879,Z4030⟩⟩,⟨⟨(R u65 Z238 65),Z1184,(R u34 Z2128 34),Z3337⟩,⟨(R u65 Z443 65),Z1341,(R Z2380 u109 109),Z3670⟩,⟨(R Z694 u30 30),(R u94 Z1546 94),(R Z2695 u114 114),Z3881⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z308 15),Z1210,(R Z2195 u59 59),Z3467⟩,⟨Z512,Z1397,(R u112 Z2476 112),Z3773⟩,⟨(R u15 Z783 15),(R u98 Z1739 98),Z2746,Z3913⟩,⟨Z1039,(R Z1983 u55 55),Z3086,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4114 u45 45) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1052,Z1997,Z3111⟩,⟨(R u15 Z317 15),Z1215,Z2203,Z3495⟩,⟨Z522,Z1403,(R (R u112 Z2486 112) u128 128),Z3789⟩,⟨Z815,Z1764,(R Z2752 u119 119),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2043,(R u94 Z3210 94)⟩,⟨Z374,Z1234,Z2243,Z3547⟩,⟨(R Z559 u79 79),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨Z922,(R u34 Z1811 34),Z2789,(R (R Z3951 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1155 u31 31) u55 55),(R u57 Z2080 57),(R u63 Z3273 63)⟩,⟨(R u1 Z417 1),(R (R Z1286 u81 81) u121 121),Z2269,Z3614⟩,⟨(R u15 Z619 15),(R u94 Z1532 94),Z2678,Z3861⟩,⟨Z960,(R (R Z1877 u33 33) u45 45),Z2897,Z4038⟩⟩,⟨⟨Z262,Z1191,(R u98 Z2154 98),Z3397⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),(R u127 (R u112 Z2414 112) 127),Z3688⟩,⟨(R u15 Z726 15),(R (R Z1627 u30 30) u31 31),Z2707,Z3886⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R u57 Z2966 57),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1063,(R Z2009 u119 119),(R (R Z3121 u92 92) u123 123)⟩,⟨Z330,Z1222,(R Z2217 u123 123),Z3505⟩,⟨(R u15 Z529 15),Z1410,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3799⟩,⟨(R u112 Z819 112),Z1777,Z2757,Z3929⟩⟩,⟨⟨⟨Z172,Z4167,Z172,Z172⟩,(R u82 Z1115 82),Z2047,(R u94 Z3222 94)⟩,⟨Z387,Z1241,(R u112 Z2254 112),Z3572⟩,⟨Z573,(R u94 Z1479 94),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨Z935,(R u98 Z1828 98),(R Z2802 u114 114),Z3959⟩⟩,⟨⟨(R u65 Z225 65),Z1167,(R (R Z2112 u97 97) u109 109),Z3323⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),Z2349,Z3620⟩,⟨(R u15 Z632 15),(R u94 Z1536 94),Z2682,Z3868⟩,⟨(R Z964 u81 81),Z1894,(R (R Z2906 u119 119) u128 128),Z4045⟩⟩,⟨⟨Z288,Z1198,(R u98 Z2163 98),Z3434⟩,⟨Z486,Z1381,(R u112 Z2463 112),Z3719⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1631 u31 31),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨(R Z1021 u92 92),(R u98 Z1950 98),(R Z2991 u50 50),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4129 u45 45) u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1070 u81 81),Z2017,(R u127 Z3154 127)⟩,⟨Z342,Z1226,(R Z2222 u123 123),Z3525⟩,⟨Z536,Z1414,Z2598,Z3806⟩,⟨(R u112 Z823 112),Z1790,Z2773,Z3936⟩⟩,⟨⟨Z186,Z1129,(R u112 Z2054 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z399,(R u57 Z1248 57),Z2258,Z3579⟩,⟨Z600,(R u94 Z1483 94),Z2654,Z3842⟩,⟨(R Z940 u17 17),(R u98 Z1838 98),Z2872,(R (R Z4024 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),Z3331⟩,⟨(R u65 Z437 65),(R u94 (R u82 Z1331 82) 94),(R u112 Z2369 112),Z3641⟩,⟨Z671,(R u94 Z1541 94),Z2692,Z3876⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),(R Z2911 u128 128),Z4050⟩⟩,⟨⟨(R u15 Z302 15),Z1202,Z2174,Z3463⟩,⟨Z501,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u112 Z2470 112),Z3756⟩,⟨(R u15 Z779 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2736,Z3907⟩,⟨Z1032,Z1971,(R (R Z3015 u114 114) u121 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u112 Z2039 112),(R Z3198 u61 61)⟩,⟨(R Z350 u79 79),Z1230,Z2231,Z3540⟩,⟨Z547,Z1447,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u82 Z907 82),(R Z1796 u97 97),Z2782,Z3945⟩⟩,⟨⟨(R Z191 u66 66),Z1141,Z2060,(R u63 Z3266 63)⟩,⟨Z403,Z1262,Z2265,Z3594⟩,⟨(R Z615 u92 92),(R u94 Z1527 94),Z2665,Z3854⟩,⟨Z950,Z1850,(R Z2880 u55 55),Z4032⟩⟩,⟨⟨(R u65 Z239 65),Z1185,(R u98 Z2145 98),Z3339⟩,⟨(R u65 Z446 65),Z1343,Z2382,Z3680⟩,⟨(R u94 Z703 94),(R u94 Z1551 94),(R Z2696 u114 114),Z3882⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4059⟩⟩,⟨⟨(R u15 Z309 15),Z1211,(R Z2196 u59 59),Z3488⟩,⟨(R u15 Z513 15),Z1398,(R u112 Z2479 112),Z3774⟩,⟨(R u15 Z785 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2747 u119 119),Z3914⟩,⟨Z1043,(R Z1984 u55 55),(R Z3092 u59 59),Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
