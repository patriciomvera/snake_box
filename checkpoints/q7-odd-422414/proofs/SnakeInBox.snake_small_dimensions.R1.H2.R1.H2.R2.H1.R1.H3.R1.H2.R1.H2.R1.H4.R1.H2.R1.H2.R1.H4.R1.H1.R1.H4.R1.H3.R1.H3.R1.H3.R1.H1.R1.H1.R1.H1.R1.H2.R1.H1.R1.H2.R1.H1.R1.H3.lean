import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2521633 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1531963) (lf 57731273252903) (lf 3277173)) (node (lf 12483526794) (lf 14027399367) (lf 13577380161132188991568) (lf 123155772080156)) (node (lf 12416524455) (lf 5839167571) (lf 16980549821) (lf 128655343566906)) (node (lf 7583703057) (lf 9150593986187843240136) (lf 3522875) (lf 7583703057))) (node (node (lf 1138699) (lf 8389107741) (lf 66528037642313) (lf 3359103)) (node (lf 319523) (lf 1679437) (lf 203417436569650) (lf 737315)) (node (lf 90068884532266470469812234) (lf 7852499029) (lf 1056881) (lf 15369683030)) (node (lf 3557187603) (lf 68725718605901) (lf 3211591) (lf 3557187603))) (node (node (lf 918828892453707914) (lf 11806492700915523780640) (lf 59930565173291) (lf 123154966773776)) (node (lf 1482925) (lf 14832738445) (lf 1135041811574325428) (lf 100067235512366)) (node (lf 7315365933) (lf 1540282755446358086) (lf 3293455) (lf 126458870415456)) (node (lf 16443187381) (lf 6510338139) (lf 3375457) (lf 16443187381))) (node (node (lf 1253511) (lf 12027664485213765386246) (lf 110016382146554406048989228) (lf 123155503644696)) (node (lf 127005875314855) (lf 14027432081) (lf 136904768684216) (lf 12214550582)) (node (lf 1360113478899384334) (lf 123709622509781) (lf 3359023) (lf 136354877866086)) (node (lf 3825639449) (lf 1859683) (lf 3457387) (lf 3825639449)))) (node (node (node (lf 10872766598) (lf 172627352576042) (lf 1612345298024710182) (lf 3375481)) (node (lf 14832345229) (lf 14564335817) (lf 132507057856721) (lf 128653330300956)) (node (lf 15637815465) (lf 50033618214931) (lf 139104664527069) (lf 14362001475)) (node (lf 132503030849705) (lf 51133398278219) (lf 3408193) (lf 132503030849705))) (node (node (lf 5033517067) (lf 139100905971869) (lf 136905372803303) (lf 3473791)) (node (lf 1368227) (lf 6241787981) (lf 8389599349) (lf 1876003)) (node (lf 102816082649227) (lf 16443416787) (lf 3195139) (lf 136353804124246)) (node (lf 3959840787) (lf 68725987057741) (lf 3359063) (lf 3959840787))) (node (node (lf 96766755176584) (lf 811075) (lf 15906726091) (lf 131951059927056)) (node (lf 1368103) (lf 13960298694) (lf 66528305946681) (lf 11677679662)) (node (lf 15906218155) (lf 118761685926086) (lf 3375389) (lf 138553498501216)) (node (lf 1396146674501828646) (lf 53332555800657) (lf 3514795) (lf 1396146674501828646))) (node (node (lf 14429905049) (lf 127008023060679) (lf 132507057873101) (lf 128653061865496)) (node (lf 127005875298439) (lf 16175079633) (lf 1925307) (lf 126456051843126)) (node (lf 11812593830) (lf 136904298930391) (lf 3522863) (lf 138554169589866)) (node (lf 8120639513) (lf 128658163130530) (lf 3342701) (lf 8120639513)))) (node (node (node (lf 13355786375) (lf 4094124077) (lf 127558852821158) (lf 3539321)) (node (lf 53328528777241) (lf 14564270217) (lf 132506990739664) (lf 11677319203)) (node (lf 32438747504683) (lf 1736915) (lf 8658067577) (lf 15435874371)) (node (lf 797232803100295312) (lf 1558296054712647754) (lf 3522881) (lf 797232803100295312))) (node (node (lf 13624500363) (lf 4094107681) (lf 136904835915945) (lf 85771570872336)) (node (lf 368681) (lf 7315496973) (lf 8389566517) (lf 15436374118)) (node (lf 8633913991695749628042) (lf 16443482325) (lf 3416479) (lf 1876058)) (node (lf 4094074931) (lf 139103322218709) (lf 3490135) (lf 4094074931))) (node (node (lf 5570453523) (lf 1876169) (lf 1062978719843958954) (lf 10200834072)) (node (lf 30239724199943) (lf 1654982) (lf 13872528070710125068344) (lf 126455514972206)) (node (lf 15906349229) (lf 53332287348809) (lf 3195173) (lf 16107044965)) (node (lf 12416639143) (lf 106390194929471084095537184) (lf 3342691) (lf 12416639143))) (node (node (lf 14429905031) (lf 127008023044231) (lf 132507057627309) (lf 10469269532)) (node (lf 1384489) (lf 123709085556881) (lf 68727329366077) (lf 138550679928886)) (node (lf 3288719401) (lf 136903762043033) (lf 3473719) (lf 3288719401)) (node (lf 136901614297257) (lf 893029) (lf 3457393) (lf 136901614297257)))) (node (node (node (lf 13745036271623) (lf 4094074909) (lf 1908841) (lf 3391869)) (node (lf 2214797329) (lf 15772262603) (lf 1085497268139327664) (lf 12482723875)) (node (lf 58827831894059) (lf 6241820755) (lf 8658034801) (lf 16912449603)) (node (lf 1466419) (lf 53332555817037) (lf 3227973) (lf 1466419))) (node (node (lf 112710479126669) (lf 1441222253529727024) (lf 9150634525732254580904) (lf 102264245534736)) (node (lf 1482915) (lf 14832771277) (lf 139104933028021) (lf 16643981347)) (node (lf 7315234859) (lf 48934106587207) (lf 3547567) (lf 16643981402)) (node (lf 12685058227) (lf 139103322218653) (lf 3440987) (lf 12685058227))) (node (node (lf 10182981059645284720658) (lf 125358554317000) (lf 62129722712109) (lf 102264782405656)) (node (lf 88858040197222780681601030) (lf 62128917192777) (lf 136904835801273) (lf 138550143057966)) (node (lf 26941189349415) (lf 66526426882073) (lf 3326245) (lf 16912449637)) (node (lf 3825655849) (lf 123709823844560) (lf 3309929) (lf 3825655849))) (node (node (lf 10330573028833030774792) (lf 7047028807) (lf 1974385) (lf 102265050841116)) (node (lf 3825606697) (lf 132505178546321) (lf 14020102025498824769596) (lf 123157785346106)) (node (lf 62125695688721) (lf 136904298930377) (lf 3359035) (lf 62125695688721)) (node (lf 833265998702641304) (lf 1941733) (lf 3391859) (lf 833265998702641304))))) (node (node (node (node (lf 1138823) (lf 33539064487979) (lf 1612345848116297798) (lf 3309941)) (node (lf 1286173) (lf 14564270279) (lf 13577380161132188991536) (lf 10469810204)) (node (lf 15637749927) (lf 6107603027) (lf 16980484317) (lf 131953878499386)) (node (lf 97318524526737) (lf 8265118743802991411352) (lf 3277117) (lf 97318524526737))) (node (node (lf 2885787659) (lf 95509714816837451367415836) (lf 66528037642281) (lf 3383707)) (node (lf 352291) (lf 5436448843) (lf 203417436438578) (lf 1335386)) (node (lf 102816082665643) (lf 7852433429) (lf 1056865) (lf 126458199326806)) (node (lf 32439284424723) (lf 68725718605853) (lf 3244363) (lf 32439284424723))) (node (node (lf 25839664226311) (lf 581699) (lf 1630362445917470794) (lf 15369109520)) (node (lf 1876141) (lf 8707854109071898132620) (lf 2039929) (lf 102266258800686)) (node (lf 7315234829) (lf 14564384979) (lf 3227925) (lf 128657893703776)) (node (lf 9002857885867424759956) (lf 6510338135) (lf 3408225) (lf 9002857885867424759956))) (node (node (lf 1499289) (lf 14430052551) (lf 110016824868412175078228012) (lf 10201374744)) (node (lf 100617059360903) (lf 15101206729) (lf 1121530463204868280) (lf 123157516910646)) (node (lf 1360112928808026126) (lf 136903762043093) (lf 3440943) (lf 138553901154406)) (node (lf 8120639541) (lf 7181492323) (lf 3178861) (lf 8120639541)))) (node (node (node (lf 2617368583) (lf 172627285393450) (lf 128108608413863) (lf 3408249)) (node (lf 990895282651824268) (lf 15638077641) (lf 132507057856689) (lf 131951865233436)) (node (lf 15637881001) (lf 6107586579) (lf 1139544861982818492) (lf 737347)) (node (lf 132503030849681) (lf 12765570287955625001034) (lf 3440961) (lf 132503030849681))) (node (node (lf 1155211) (lf 139100905906333) (lf 132506789404873) (lf 3506559)) (node (lf 1400995) (lf 7315529805) (lf 8121131093) (lf 1335397)) (node (lf 129205167055019) (lf 14832836821) (lf 3293443) (lf 138552827412566)) (node (lf 102266662445218) (lf 53332555702301) (lf 3408215) (lf 102266662445218))) (node (node (lf 114358941221000) (lf 11953940565911115726914) (lf 15772442827) (lf 136349106503696)) (node (lf 30239724216359) (lf 13960298694) (lf 66527500640313) (lf 123156980039726)) (node (lf 12685025453) (lf 1777753) (lf 3391773) (lf 15435874405)) (node (lf 170428060852274) (lf 53332555800609) (lf 3539297) (lf 170428060852274))) (node (node (lf 1499271) (lf 15503909063) (lf 132507057873069) (lf 131951596797976)) (node (lf 6715398561535624495238) (lf 15101206673) (lf 16913350842) (lf 128655075131446)) (node (lf 11745444006) (lf 123709622509721) (lf 3359031) (lf 136355548954736)) (node (lf 94300641405253634983526424) (lf 1876069) (lf 3285391) (lf 94300641405253634983526424)))) (node (node (node (lf 1368199) (lf 4094124061) (lf 1044962122311188646) (lf 3187075)) (node (lf 2214830097) (lf 1663051) (lf 132506990739632) (lf 11678277678)) (node (lf 58827026571307) (lf 1753299) (lf 8658067569) (lf 15704342595)) (node (lf 1080961229026328720) (lf 1558297154224275530) (lf 3547567) (lf 1080961229026328720))) (node (node (lf 9887797121270329483274) (lf 4094042145) (lf 136905372803273) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 68727597867093) (lf 15704809578)) (node (lf 1417261) (lf 16443416725) (lf 3449251) (lf 15435874394)) (node (lf 7852171315) (lf 123709890928797) (lf 3539287) (lf 7852171315))) (node (node (lf 15944596496403) (lf 1745101) (lf 1941613) (lf 10939990040)) (node (lf 56628540203047) (lf 1712209) (lf 13872528070709319761976) (lf 128654538260526)) (node (lf 15906218125) (lf 66526963769431) (lf 3227941) (lf 16108003440)) (node (lf 101167352135846) (lf 106390194929471084095471648) (lf 3359079) (lf 101167352135846))) (node (node (lf 117659959230598) (lf 1035945575462789254) (lf 8855504637150434525356) (lf 10940022812)) (node (lf 3288670247) (lf 132505178579089) (lf 68726792364093) (lf 12482797626)) (node (lf 62125695688745) (lf 136904298930389) (lf 3522871) (lf 62125695688745)) (node (lf 136901614297241) (lf 958565) (lf 3482023) (lf 136901614297241)))) (node (node (node (lf 22541666230281) (lf 8389107765) (lf 66528037642343) (lf 3416479)) (node (lf 6509830169) (lf 13758980235) (lf 7852548147) (lf 12483584058)) (node (lf 58827026554891) (lf 7852433491) (lf 8658034785) (lf 14362034262)) (node (lf 32439284441139) (lf 68725987057755) (lf 3293509) (lf 32439284441139))) (node (node (lf 112711552966797) (lf 1441222253529727008) (lf 9150666052578913616040) (lf 9664225296)) (node (lf 1417385) (lf 15906513101) (lf 136905641074869) (lf 16644333688)) (node (lf 4094042157) (lf 12617996333166656897094) (lf 3383707) (lf 16912449626)) (node (lf 16443154611) (lf 139103053717661) (lf 3490139) (lf 16443154611))) (node (node (lf 99516339658901) (lf 1630279) (lf 68727060930637) (lf 10201096216)) (node (lf 88859811120682653817520134) (lf 62128917192721) (lf 136905574121688) (lf 102266795671606)) (node (lf 26941189349391) (lf 66526963769429) (lf 3162407) (lf 16913309820)) (node (lf 3825655833) (lf 15101296856) (lf 3342697) (lf 3825655833))) (node (node (lf 1286283) (lf 5973352521) (lf 62129722695761) (lf 10469531676)) (node (lf 7046832169) (lf 132506252353681) (lf 14020102025498287898684) (lf 12483076154)) (node (lf 3288702993) (lf 123709622395033) (lf 3391803) (lf 3288702993)) (node (lf 1116994424628740248) (lf 2007269) (lf 3424627) (lf 1116994424628740248))))) (node (node (node (node (lf 1335431) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3342709)) (node (lf 10478164998020239958036) (lf 15638012103) (lf 13577380161132188794928) (lf 15369207836)) (node (lf 12416589993) (lf 5704933395) (lf 16980484285) (lf 136351925076026)) (node (lf 132503030849709) (lf 9150562459341049888920) (lf 3350935) (lf 132503030849709))) (node (node (lf 2885804043) (lf 139100906021037) (lf 108807751456828358694338600) (lf 3408255)) (node (lf 417827) (lf 6241755211) (lf 203416228479026) (lf 15033172003)) (node (lf 96218878664843) (lf 14564368595) (lf 3162371) (lf 128657222615126)) (node (lf 3959873587) (lf 68725987057749) (lf 3342667) (lf 3959873587))) (node (node (lf 1215980696489771014) (lf 614467) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 1876149) (lf 14027415751) (lf 66528306077785) (lf 11677491246)) (node (lf 11879686315) (lf 14564384967) (lf 3424537) (lf 131956428636256)) (node (lf 1499191) (lf 6376087639) (lf 3440993) (lf 1499191))) (node (node (lf 1761433) (lf 15503794375) (lf 110016824881924623227781164) (lf 15369175064)) (node (lf 127005875364007) (lf 16174948553) (lf 2072811) (lf 12214640694)) (node (lf 96768768688294) (lf 119311441764505) (lf 3457327) (lf 131957099724906)) (node (lf 3825541145) (lf 106993846205060452603936802) (lf 3244397) (lf 3825541145)))) (node (node (node (lf 4764852231) (lf 1548349) (lf 127008828350631) (lf 3424633)) (node (lf 18143888220177) (lf 14027399305) (lf 132507057660081) (lf 136349911810076)) (node (lf 15637749897) (lf 102157552558725185994768402) (lf 1056863) (lf 15033172035)) (node (lf 132503030833297) (lf 1558297154291458130) (lf 3473729) (lf 132503030833297))) (node (node (lf 1400971) (lf 851282596235411612) (lf 132506789404841) (lf 3539327)) (node (lf 1466531) (lf 5436448781) (lf 8121131061) (lf 1876131)) (node (lf 129204361715851) (lf 16443449557) (lf 3326211) (lf 15033172058)) (node (lf 1482805) (lf 68725987057693) (lf 3424599) (lf 1482805))) (node (node (lf 114361021636748) (lf 1679561) (lf 129207851638955) (lf 138548129792016)) (node (lf 25841275035655) (lf 1704138) (lf 13872528070710125199448) (lf 11677769774)) (node (lf 11879686285) (lf 53332287348821) (lf 3490077) (lf 15436914790)) (node (lf 170428060852262) (lf 53332287299617) (lf 3162467) (lf 170428060852262))) (node (node (lf 1761415) (lf 14430036103) (lf 139104396091597) (lf 136349643374616)) (node (lf 8486285992611741450374) (lf 16174948497) (lf 2072701) (lf 131953610063926)) (node (lf 1450033) (lf 136903762043081) (lf 3408183) (lf 138554572243056)) (node (lf 101717107974297) (lf 827491) (lf 3375473) (lf 101717107974297)))) (node (node (node (lf 1630343) (lf 8389107771) (lf 127558852591782) (lf 3219847)) (node (lf 53328528777233) (lf 58829979607051) (lf 132506990543024) (lf 12214255651)) (node (lf 58827831877675) (lf 1744981) (lf 8658067553) (lf 16107044931)) (node (lf 1080961229026295952) (lf 1810525) (lf 3178821) (lf 1080961229026295952))) (node (node (lf 95117487743115) (lf 3825606689) (lf 136905372803241) (lf 95667175669776)) (node (lf 1384611) (lf 14832738507) (lf 112434676557187076642734132) (lf 16107044899)) (node (lf 3288703019) (lf 9003002018649834406036) (lf 3482023) (lf 15704342618)) (node (lf 4094107701) (lf 139103322218701) (lf 3359067) (lf 4094107701))) (node (node (lf 29139004497941) (lf 1876173) (lf 68727060930667) (lf 95667712540696)) (node (lf 56628003266567) (lf 62128917192781) (lf 136905641238745) (lf 131953073193006)) (node (lf 8707709976289488486540) (lf 53332287348761) (lf 3260709) (lf 16643981413)) (node (lf 1515577) (lf 106390194929471083827036192) (lf 3424615) (lf 1515577))) (node (node (lf 1253401) (lf 5436416071) (lf 9298226494919463764140) (lf 95667980976156)) (node (lf 3825541159) (lf 132506252353737) (lf 14020102025498824900700) (lf 117660227125306)) (node (lf 3288719377) (lf 123709622493337) (lf 3277113) (lf 3288719377)) (node (lf 136901614280857) (lf 1876195) (lf 3539313) (lf 136901614280857)))) (node (node (node (lf 40133852274697) (lf 4094009373) (lf 62129454243913) (lf 3441021)) (node (lf 6509830161) (lf 15772246155) (lf 7852417075) (lf 14362001443)) (node (lf 58827831861259) (lf 6241853525) (lf 1056889) (lf 123159664394326)) (node (lf 3691421747) (lf 53332555816989) (lf 3342661) (lf 3691421747))) (node (node (lf 918820095555379338) (lf 1441222253529661472) (lf 1925227) (lf 117657408552976)) (node (lf 1482921) (lf 14027432077) (lf 139104664330421) (lf 16912449571)) (node (lf 3288702989) (lf 1540282755513507922) (lf 3326221) (lf 15033213024)) (node (lf 12685090997) (lf 139103053652125) (lf 3244381) (lf 12685090997))) (node (node (lf 117108525703317) (lf 56630687899719) (lf 68727060930605) (lf 117657945423896)) (node (lf 100617059377319) (lf 15101206733) (lf 136905574121656) (lf 12214362166)) (node (lf 1360113478899417126) (lf 66526963769417) (lf 3211559) (lf 128658296356966)) (node (lf 8120639543) (lf 15101296848) (lf 3391851) (lf 8120639543))) (node (node (lf 1532061) (lf 7047094345) (lf 62129722695729) (lf 117658213859356)) (node (lf 7046897705) (lf 1728595) (lf 16980549869) (lf 15369453626)) (node (lf 7583703085) (lf 136904298930329) (lf 3440955) (lf 7583703085)) (node (lf 1116994424628641944) (lf 1892455) (lf 3506547) (lf 1116994424628641944))))) (node (node (node (node (lf 1335435) (lf 172627352576050) (lf 1612345848116068390) (lf 3252619)) (node (lf 10478164998020239958028) (lf 13490512009) (lf 13577380161131920359472) (lf 126454307012636)) (node (lf 11879653513) (lf 6107619411) (lf 16980353213) (lf 138550948364346)) (node (lf 97318524493969) (lf 52233044189267) (lf 3375425) (lf 97318524493969))) (node (node (lf 5033287691) (lf 139100906021021) (lf 108807751488355205353373736) (lf 3441023)) (node (lf 811043) (lf 7315497035) (lf 2007157) (lf 15033720928)) (node (lf 129204361732267) (lf 14832804051) (lf 3187075) (lf 131955757547606)) (node (lf 3691405331) (lf 53332555767837) (lf 3162451) (lf 3691405331))) (node (node (lf 114910844559501) (lf 680003) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 1026919682631073954) (lf 13960298694) (lf 66528306077753) (lf 117659421818926)) (node (lf 12684992683) (lf 14430134471) (lf 3490073) (lf 136354475212896)) (node (lf 31339772796967) (lf 1843297) (lf 3490145) (lf 31339772796967))) (node (node (lf 14429659271) (lf 13490512007) (lf 139104396091627) (lf 126454038577176)) (node (lf 127005338427527) (lf 14027399313) (lf 2072763) (lf 15369420854)) (node (lf 11812593834) (lf 123709622509769) (lf 3506479) (lf 136355146301546)) (node (lf 8120639529) (lf 126459139874978) (lf 3309933) (lf 8120639529)))) (node (node (node (lf 4765048839) (lf 4094124085) (lf 127558852821190) (lf 3449251)) (node (lf 2214830105) (lf 15638143177) (lf 132506789224625) (lf 138548935098396)) (node (lf 1400875) (lf 14363033811) (lf 25636634718) (lf 1876035)) (node (lf 132503030800529) (lf 1558297154291458122) (lf 3506497) (lf 132503030800529))) (node (node (lf 1663115) (lf 4094107697) (lf 136904835915977) (lf 83572547584016)) (node (lf 1859747) (lf 7315628109) (lf 8389566549) (lf 15435874339)) (node (lf 8633913990596238000266) (lf 14564368533) (lf 3350935) (lf 827482)) (node (lf 3825639475) (lf 105181121517887267174711324) (lf 3473751) (lf 3825639475))) (node (node (lf 114361021636744) (lf 1745097) (lf 15772246187) (lf 85772107743256)) (node (lf 56628003282983) (lf 1704134) (lf 13872528070710125199416) (lf 15369355310)) (node (lf 15906250925) (lf 66526426882133) (lf 3178789) (lf 15705350250)) (node (lf 170427993702438) (lf 106390194929471084095537232) (lf 3309923) (lf 170427993702438))) (node (node (lf 1761463) (lf 15503777927) (lf 139104396091565) (lf 138548666662936)) (node (lf 8486322021408760414342) (lf 132506252353741) (lf 68727329366109) (lf 136351656640566)) (node (lf 3288719405) (lf 119311441666201) (lf 3424567) (lf 138555109113976)) (node (lf 136901614297269) (lf 860261) (lf 3408241) (lf 136901614297269)))) (node (node (node (lf 13356032135) (lf 68723570860061) (lf 127008761233574) (lf 3375485)) (node (lf 6509830173) (lf 12175328511995280900106) (lf 132506722107568) (lf 12215148598)) (node (lf 32438747488267) (lf 5973385299) (lf 1056893) (lf 16643981379)) (node (lf 1080961228892078224) (lf 53332555817045) (lf 3195205) (lf 1080961228892078224))) (node (node (lf 95118293082253) (lf 1441184869865881632) (lf 8855486620552901755048) (lf 100065222246416)) (node (lf 1417379) (lf 15906480331) (lf 139104933028053) (lf 16107462768)) (node (lf 4094009387) (lf 1761367) (lf 3514795) (lf 16107044954)) (node (lf 3825639445) (lf 123709890863261) (lf 3391835) (lf 3825639445))) (node (node (lf 46731190542357) (lf 1876181) (lf 62129722712141) (lf 100065759117336)) (node (lf 56628540137479) (lf 62127843418129) (lf 136905641238713) (lf 136351119769646)) (node (lf 1433647) (lf 66526426882121) (lf 3309861) (lf 16644874360)) (node (lf 3825655861) (lf 123709890961617) (lf 3457383) (lf 3825655861))) (node (node (lf 10330573028833030774804) (lf 5973286983) (lf 9298240007367613317292) (lf 100066027552796)) (node (lf 7046766631) (lf 123709085524113) (lf 14020102025498824900668) (lf 12482986042)) (node (lf 7583703087) (lf 136903762026649) (lf 3326265) (lf 7583703087)) (node (lf 136901614182553) (lf 1908965) (lf 3359091) (lf 136901614182553)))) (node (node (node (lf 900812294652502150) (lf 8389107757) (lf 62129454243881) (lf 3539325)) (node (lf 1335331) (lf 128656552321162) (lf 203417436569682) (lf 14362632278)) (node (lf 90067113590792198824411146) (lf 5973385237) (lf 8657969249) (lf 14362124374)) (node (lf 3959857203) (lf 68725718605909) (lf 3162439) (lf 3959857203))) (node (node (lf 918828891648401546) (lf 1441222253261226016) (lf 59930565173323) (lf 9664413712)) (node (lf 1876137) (lf 15906611405) (lf 1117027413064843444) (lf 16912769148)) (node (lf 7315267629) (lf 1540282755513507910) (lf 3211535) (lf 15369764960)) (node (lf 12416622741) (lf 1135028616360984732) (lf 3318163) (lf 12416622741))) (node (node (lf 116560313385109) (lf 56630687883271) (lf 62129722466349) (lf 10201284632)) (node (lf 127005338443943) (lf 16174948557) (lf 136905573990584) (lf 117659958689846)) (node (lf 1360113478899417102) (lf 66526963769369) (lf 3162411) (lf 131956831289446)) (node (lf 66524279136281) (lf 15101264080) (lf 3441003) (lf 66524279136281))) (node (node (lf 1532043) (lf 7047159881) (lf 62129722499121) (lf 10469720092)) (node (lf 11879653543) (lf 50033618231379) (lf 16980549853) (lf 126456320278586)) (node (lf 7583703081) (lf 136903761928345) (lf 3506491) (lf 7583703081)) (node (lf 1116994424494424216) (lf 57731273482279) (lf 3539315) (lf 1116994424494424216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d23b8c3f108c5 0x100a3b9c18102ee 0x10123bac2430492 0x9623bbc0a1014e) (w 0xa0416647798512 0x188c2e9477b85a2 0x158e30785628ba7 0x1df63a0841b0e8d)) (q (w 0x161a3bfc35f0ccd 0xd7c33547818c46 0xb323c1c76b0e8a 0x14e42c8478585c2) (w 0x1d843bf87408b23 0x1e1e307860c8eff 0x8fc26787898b16 0x1e360c0823e8f17))) (q (q (w 0x15821b7c36f04b1 0x183c2e2478f8c46 0x13441ea860d8c1a 0x1e4e20d84cc8f23) (w 0x14ee29d86210a1d 0x18823cac6230b81 0x143c2e087978c46 0x15e23cdc3d50f33)) (q (w 0x14d42eb45798c46 0x18223cfc4090f3b 0x1e8628787978f2e 0x15823d1c609099d) (w 0x40c21d45618f02 0x1e9e15987788f4b 0x188c2f647a9859e 0x143c24387ab8c42)))) (q (q (q (w 0xb8417382588f5b 0xb9e14d825885c3 0x118c2a986070bc9 0x1ebe069815c88c7) (w 0x1a2a3d8c177047d 0x143a3d9c737073a 0x14e431647b58c56 0xf0c38d47b78a1e)) (q (w 0xf1439647b98782 0xb423dcc7b90e3a 0x4640af47a98f52 0xf5426584868f77) (w 0x161c2e085ed047e 0x1efe17582ce8f7b 0x10e23e0c1dd0391 0x8e23e1c2850816))) (q (q (w 0x5742b087c5842a 0x108c24147c782ee 0xb7c12c417382e6 0x15e42c347c98502) (w 0x150e30385428f97 0x13823e6c0e50821 0xdec1ef47cf86e2 0x1f4e17483de8fa3)) (q (w 0x171a3eac69f0011 0x1f5e2c785c78b92 0xbd41ef47d987a6 0x14ce299856e8fb7) (w 0x1f7630c861b0b11 0x188c2da47df847a 0x15fa3f0c5c10b6b 0x186c2bd45378a6e))))) (q (q (q (q (w 0x14de29b85ba8af7 0x1d222bfc5230df1 0x148c39647e38a2e 0x1a8e35180088fcb) (w 0x8f23f3c5b50c2d 0x1afc00447d98fb2 0x1a9e35380088fd3 0x1ec34dc69b0011)) (q (w 0x92c297859c8fd7 0xb8c12c47ed8ab2 0xf6c1ef83b50762 0x1fc613582c68fdf) (w 0xf72313c6270a1d 0x9641da87f385ba 0x1fd63f7837b06ea 0x9623dbc7b70ae5))) (q (q (w 0xdba3fbc3b50762 0x1c843fa436586ca 0x14d42b2436f878a 0x1fee2c681610ff3) (w 0x1b823fec2dd04b1 0x1cc23ffc6df078a 0x22400c721078a 0x15aa356c2590d5a)) (q (w 0x1e24268456b8c46 0x200e2b585868f13 0x183c2d64805839a 0x16a631185a88b5b) (w 0x1a5c00448078c12 0x202e2f986289013 0x5842b2c50f0aca 0x15a629c8568901b)))) (q (q (q (w 0x203e36f81dd0e51 0x1bba408c1a5039d 0x204e37186df06a6 0x1d1a40ac61b0c31) (w 0x2240bc6e303ba 0x31a34bc69700fe 0x92a34fc7210d3e 0x1afc06348198b2a)) (q (w 0x14bc2ac46bf8eb6 0x6dc2ce852f8166 0x17e425145598496 0x1fc351481b8a62) (w 0x118e23180b2903b 0x81c40fc57b0ad9 0x81a411c1cf1043 0x186c2db4825834a))) (q (q (w 0xf622d5c5ab0b6f 0x10cc3fb825905de 0x209e26f84e1096e 0x20a639384290e45) (w 0x20ae291851d0e8d 0xf722b1c5630add 0x15be16e82cd056a 0x962416c42b0fed)) (q (w 0xb741ee82c7056a 0x20c6072816a905f 0xb3c16682730062 0x20d618387329067) (w 0x20de10a82130d1d 0x143c11e87810c41 0x1a1a41cc2210f03 0x1b6241dc6ff0426)))))) (q (q (q (q (q (w 0x101a41ec6750442 0x1a4c004483f8836 0x210e1f187429083 0x3b23e4c7c9092d) (w 0xa2c21c40ed8152 0x18aa422c4950926 0xfec26e462b8b92 0xa3c24b484787ee)) (q (w 0x14d42f848498512 0x1b1c1a986d69097 0x1d241d1872c909b 0xaec23b484f8d02) (w 0x9bc167447787f2 0x214e08c820890a3 0x7ee0fe80bd03f5 0x17ea0fec175047d))) (q (q (w 0xacc14f48558c1e 0x17de31185f690af 0x1864311c4a909f1 0x4140c845318a62) (w 0x13e43ee823a90b3 0x217630484d290b7 0x2242fc5790c11 0xfe423a486180da)) (q (w 0x13d440a860a90c7 0x161c11d460b899e 0x219e3e5820690cb 0x21ae0d288698476) (w 0x153c436c6130a49 0x46c437c0b30002 0x186c2fc48718226 0x21ce0ee87668bf3)))) (q (q (q (w 0x149629385250001 0x17ba293c28104e5 0x5416745ef902a 0x21de0d2820490eb) (w 0x149e16885270599 0x5a443cc145025d 0x6940e5487b82d6 0x2a4055816a90fb)) (q (w 0x774336487b90f6 0x1f2c104487f83b6 0x220e17282589103 0x102229cc5390b01) (w 0xfd41f3458181a6 0x14d42b843e7815e 0x221e0ee823e910b 0x1632444c41b09a5))) (q (q (w 0x43c0b545358a6a 0x21a2446c0c91117 0x17c2434c50d0426 0x17c611f85358a6a) (w 0x1292434c1a510d1 0xcb425f488f834a 0x207e40f82049123 0x59a2f0c5f30bc1)) (q (w 0xb40b545f381fe 0x175a44ac87b1127 0x186c2ee4885910a 0xb3a44bc56d0bbb) (w 0x1234239489985ca 0x17ec30785de9137 0x227629c82048bf7 0x227e3a083c10e65))))) (q (q (q (q (w 0x169a450c4530921 0xba41ec45a78c26 0x22960b681689147 0x19223c6c50d0f19) (w 0x5dc453c6d502ea 0x1dcc45348a982ae 0x222628688888ee7 0x1212453c45509f5)) (q (w 0x183c2ea48ab88aa 0x22b613582d08bab 0xf6a457c32b04b1 0x42421c48b1864e) (w 0xf6a459c491092a 0xbc14f48b5865a 0xd841b38258916f 0x22ee2b1815c9173))) (q (q (w 0xf7a45ec37904b1 0x70426048bf9172 0x64a260c4db09c2 0xc420c9c1950176) (w 0x42c21b4195864e 0x5aa460c4db09be 0xb8c3fe48c3825a 0x231617582c88ffb)) (q (w 0x231e35183c50fa9 0x1652329c6530011 0x1656125800110da 0x15c029801d0032) (w 0x76046807700f2 0x15e0cd81a310dd 0x96205ac0b50011 0xfec26041a385ea)))) (q (q (q (w 0xae41ed42f589b6 0x1fb4059486d87be 0x217e42f88888fdb 0x22261ee828907b5) (w 0x1bda187c325061d 0x1cca464c6f5078a 0x1b22465c723078a 0x197a466c6c7078a)) (q (w 0x13ea467c65d078a 0x234628684550746 0x234e39383c50e6d 0x137a46ac2db07a9) (w 0x8fa46bc4db0216 0xf72401c1cb1006 0x1e5c26848d985e2 0x236e25487978a1e))) (q (q (w 0x189246ec79907a1 0x143c1c588df8b6e 0x23861e085150736 0x238e28b82210475) (w 0x1e2628e87890475 0xcd223ac2bf08e9 0x110a472c347068a 0xa1c00f48e788aa)) (q (w 0x10a424b40118022 0xc2417f8594850f 0xdec1ba825885ff 0xdee20c84968613) (w 0x7a411f84d302da 0x22f61b988bc8b2b 0x11d20d1c2ef0345 0x23a624b8491029e))))))) (q (q (q (q (q (q (w 0x2124249847104b1 0x23b61cd838e91d7 0xb322f9c5f302d5 0x1f841e848ef805e) (w 0x16142d247e1871a 0x23c600082970a5a 0x246048807b0ce9 0x23ce070842d0821)) (q (w 0x16c247ac0ff01d9 0x143a315c50f0c56 0xeb446e48f78c4a 0x23ee1cd88dc91f3) (w 0x143c30c861b0c49 0x92a312c4f50c33 0x54c045459d8b3a 0x23f630b84f682a7))) (q (q (w 0x100c287880b0bad 0x13ea2ebc6d50836 0x122426d480b8fba 0x18843ca83ce91ff) (w 0x16c62e485b08c43 0x82c3cac5390c59 0x164c2b949018a1e 0x143c0e5862d0ae7)) (q (w 0x240e00a83488b27 0x81a482c09b11b9 0xba41664907842e 0x242e1b488c09213) (w 0x3b23d0c7a10f25 0xf62486c1d30026 0x1eac287490f91fe 0x244620d84028f57)))) (q (q (q (w 0x10c4208810109c1 0x245607084109227 0x166412549178862 0x12042f784f48b33) (w 0x246e13784169233 0x1e9620787a5082d 0x218248ec42909b5 0xa64166491f8d26)) (q (w 0x248e08184369243 0x92a492c4a709f1 0x3dc213459b8b36 0x143a493c4030812) (w 0x1ec43046218c42 0x1a4e34980970cea 0x143a2ddc5c90b75 0x1e8436a47958f2a))) (q (q (w 0x175e2eb86d090c3 0x81a430c8610da1 0x237c1c647958f2a 0xcac1ef48df8a1e) (w 0x1064266492987ba 0x24b613583489257 0x1e22497c4290921 0x76c11f493183d2)) (q (w 0x6ae05681aa9267 0x12fa075c0a901d5 0x2bc1f444bf87f6 0x4be055812e87d3) (w 0x1f0a077c0a901dd 0x2ac09847c387ee 0x11ce1fc84728263 0x10ea21bc3f7086d))))) (q (q (q (q (w 0xfdc21c443b87ee 0x22461fd88908873 0x1e4a43cc0ab10f1 0x91414b47938a32) (w 0x4860518120852f 0x109a212c3ef0849 0xfcc25a442787de 0x36605080d8896b)) (q (w 0x1182232c3f108c9 0x91c186446187e2 0x47e051811e861b 0x98206dc0a101b5) (w 0x29c1f242618486 0x226e1fc889a87cb 0x5ca476c3c111d9 0x147c46a41738a32))) (q (q (w 0x24d61d983da91ab 0x1f1a478c24511e1 0x28c43847c78a42 0x23ee1e088fa90e3) (w 0x1f8217fc24705fd 0x93441747e18782 0x209e4238826905f 0x1ef241cc5171071)) (q (w 0x14ac00047bd8a3a 0x14b629680008a57 0x2ca000c5290001 0x154405945298a9e) (w 0x15462a980b28a9f 0x2ca2a9c5550165 0x165c12540b38aae 0x1556316850e8497)))) (q (q (q (w 0x152a287c6290a1d 0x183c2a2454b8c36 0x151e2e485468a8b 0x17322a6c5c90a99) (w 0x184c2cf45578c26 0x156e309855a8b2f 0x22afc6130abd 0x18542a740018c2a)) (q (w 0x92e30a824a8a9f 0x16622a8c6070aa1 0x17ac2a945998c0e 0x15062df85408aa7) (w 0x166a295c5bf0a55 0x161429e459b8b7e 0x15de2c285768a7b 0x22296c5850a59))) (q (q (w 0x2e400440a98152 0x2be05780088173 0x2204fc09f0011 0x2b400440ab8156) (w 0x2de05b8008815b 0x222c2c6ab0011 0x1adc004459f8d62 0x172633980088b7f)) (q (w 0x222e6c6bb0011 0x18cc00445eb8d66 0x1600280c68013 0xf92003c007018d) (w 0xfa2063c3ed0492 0x40c3e143e587ea 0x181e15d889a87d3 0x20ca307c5170f89)))))) (q (q (q (q (q (w 0x145447d46138006 0x186e12a882e8c2b 0xd3e1ab834f0b35 0x53c05d8439092d) (w 0x8bc267462990c6 0x2054304848309ee 0x143c47b853b1096 0x18ce109823a8c5b)) (q (w 0x1fb2339c2bf0929 0x14ec2c346ab84f6 0x1ace3d584848d63 0x1ade26888070679) (w 0x218a35dc46d1165 0x1eae2488497029e 0x8fa3e1c21f0a5d 0x202c11e47c58d62))) (q (q (w 0x202e1db88d8900f 0x8f2417c0fb0a5d 0x1442048338b0e 0x32420a489b800e) (w 0x4543f648fb8832 0x24e621488e8926f 0x125c229816d100d 0x1aca403c4290922)) (q (w 0xba41ee46b388aa 0x24f630c84f89277 0x1f9c1c6483d907a 0xecc1ca883c8fcf) (w 0xec436c86d70952 0xe3241ec6cf04b2 0x24b4466493f860e 0x1b0c10b893c9283)))) (q (q (q (w 0x246422a86d309d2 0x1b5425486d10836 0x85c3f384f89287 0x185c2da893e8fcf) (w 0x13a4369845509ea 0x12a418387e70d86 0x1b1a49fc6d50dae 0xb4c4a1893f125a)) (q (w 0x1b0a49fc6d7072a 0x85c22a86d309d2 0xf7a4a1c4f909ea 0x77c267493f927e) (w 0x1bc20d86550d82 0x23344a086d100ca 0x250c30e8787127e 0xc9c19583950daa))) (q (q (w 0x12a436483b30cea 0x9641d886d90dae 0x2ec21c461d8d9e 0x10e645987ab08ea) (w 0xe2c24f843f09e9 0x11241664475902a 0x250417488b30872 0xec4195861d107a)) (q (w 0x10e63678259064e 0x902224c30711bd 0x1122120c61f0b22 0x9cc167461d872a) (w 0xa7c41ec0030c3f 0x1b1a4a1c2cd127f 0x230230ec6c90c3a 0x13e24a2c6cf125a))))) (q (q (q (q (w 0x1f4c4a24947893a 0xcc421c83270c3a 0x187636782590656 0x18744a087d31181) (w 0xcac19383310872 0xf6c21cc6cf04b2 0x1ade0ef86b68c3b 0x2332460c59b0bb1)) (q (w 0x1f9a4a0c3db06c2 0x116c3f647e78746 0x2643e2494588ba 0x18d436a818103d2) (w 0x195436b82eb05d2 0x1b3c12c861d06ea 0x96231ac43907ba 0x18d421c86cf1282))) (q (q (w 0x10e41b9861c8873 0x137a21cc6cf04b2 0x187627c81d5094e 0x121a31ac2150f01) (w 0x250611f85358a6a 0x1f7e11087df11a1 0x119229ac5350479 0x234622384430272)) (q (w 0x96244dc6cf1135 0x17a24a4c3bb077a 0xd2c310494b8a5e 0x253622a84f48c43) (w 0xd224a7c2fd0691 0x179423049518622 0x254e215840e88c3 0x103a4aac06901d5)))) (q (q (q (w 0x9a4207495787ca 0xa14140849092b3 0x125414584928503 0x25760f380b292b7) (w 0xebe2cc85bd075d 0x128424f80510619 0xabc1528442861b 0x16f629785da854b)) (q (w 0x257e11d87d707a1 0x10424a6c4a91299 0x8fa4b0c417050a 0x19c42049638b0e) (w 0x259e0d183dc92cb 0x25a60bf81e70c1d 0x25ae4b3836107b5 0x9a6127826912a1))) (q (q (w 0x25b6126842b0f55 0x7544b7c4a709b9 0x164440a823b09f2 0xb4c1e985cb0b86) (w 0xf4a403c429100e 0x5c07547998f32 0x137a4b8c411081e 0x23744b9c1d50696)) (q (w 0x75411f49758476 0x2106481884092ef 0x962481c43304b1 0x103a4bcc36d06c6) (w 0x10bc4ac497b885e 0x25de2c8897692b3 0xdfe1bf837704b1 0x10a448e83310981)))))))) (q (q (q (q (q (q (q (w 0xcac15c877892fb 0x25fe23484908ef3 0x8f24c0c2150475 0x7bc26e4983842a) (w 0xc642ce49858972 0x93c14584c0930f 0x14a42af811e8983 0x189c42a849e823f)) (q (w 0x262e0f884e09313 0x10d4249810509c1 0x94c21c498d88ce 0x8ac44d498f849e) (w 0xc2c29642298452 0x16743618393023a 0x1b341cc839709ce 0x47622386910d8a))) (q (q (w 0x142a296c4e50db1 0x68c4bf42298452 0x2646489897092ff 0x201a4c9c18d0931) (w 0xb4c4504807842a 0x170430b83cf09ea 0x16c419e48a18736 0x265e2348258932b)) (q (w 0x247a4ccc26b081d 0xdc432a88dd0122 0x1ed2048c34b0d96 0x1b1c1b8c307132a) (w 0x246364834b0122 0xf3c2e085a90679 0x210617e8840923f 0x1b444cac3e30805)))) (q (q (q (w 0xb1c3f8899b84b6 0x24b44cd8348933b 0xa4c470899b85fa 0x2104470499f933a) (w 0x21061668293053a 0x10644cf89a18da6 0xb3a4cfc6270baa 0x267c36c426d84da)) (q (w 0x1b5422a89a0933f 0x185c27a84530922 0x267c26d84a70a76 0x266c1c5499f8db2) (w 0x14ba4cdc99d0526 0x7c42ce889b0266 0x69436a86c1083a 0x13f43618491033e))) (q (q (w 0x1a4436286cd09ce 0xc0c15084b90832 0x127c250825901ee 0xf8c12d82630812) (w 0x129c25b86d112a2 0x106426d84e11332 0x139436983e51336 0x1ed42dd899f0d9e)) (q (w 0x3de31388550baa 0x195206bc0d70d81 0x1a4c1e946c380ca 0xb4c29d85c11137) (w 0x246365809101ee 0x127c25281b30969 0x6ce0c6849481ef 0x24604884490d8d))))) (q (q (q (q (w 0x2642224c3550679 0x1b224cdc4e103e6 0x9ac16740918122 0x14b6254852c933b) (w 0x267e363884d06e1 0x268604886cb133a 0x18824d1c3070679 0x112c168462185a6)) (q (w 0x1b3c13582690f4a 0x2134183891e934b 0xb4c31089a50d8e 0x1b2404886cb1342) (w 0xd2c29688608c43 0x139442086d88a5b 0x2104169889a9083 0x14b44cf87b50b8e))) (q (q (w 0x24436b86cb0c42 0x24ac450452d8d92 0x1886313853b0f0e 0x1884361c35f0d85) (w 0x188627286d90952 0x2106127826312a1 0x267c36486210dad 0x24436586c90a5a)) (q (w 0xd7c4b286548a5b 0xc03780ea8c43 0x105c08182d1053e 0x24413587a505be) (w 0xf944cc899d0516 0x255244dc6cf0a5a 0xd7c31086550006 0xdc61b886c88c43)))) (q (q (q (w 0x226c450c84d0d8e 0xf4244dc0910d96 0x1684130460d8c1a 0x12ac202824b001e) (w 0x218420d82d905aa 0x1b1436686d50bae 0x247e31385d50da2 0x110c495c2930599)) (q (w 0x98c459895588a6 0xf3c48f86cf059e 0x177429d85c107c6 0xcdc36b86d111ee) (w 0xf3a48fc6d70d86 0x170448f82d30d86 0x111248fc6d70a76 0x2cc22c8483026a))) (q (q (w 0x134c202859b01ea 0xb6416a84ab095a 0x1b3436a88610836 0x17b41f186910d8a) (w 0x189c2ea853b0c12 0x4d636888f70bba 0x1a46369891f1141 0x1a42125c24b0b41)) (q (w 0x244365852d1136 0x5f40bf852e8123 0x168615a88ae8a5b 0xb32348c8fb09a5) (w 0xadc248489b853a 0xb7c21487f11143 0xb1e14c82c68fe3 0x125a441c2df1105)))))) (q (q (q (q (q (w 0x1a440e648af820a 0x9ac03786c103be 0x93412983808d23 0x1b0601782d08703) (w 0x1eaa314c2b70c51 0x18a445948a19142 0x23ee21489988c53 0x266420b842d0c41)) (q (w 0x9bc168462184d6 0x23ec31086d6923f 0x1b641cd86c88c43 0x1a4247dc6cb0122) (w 0x17143c385cb0ae6 0xd9432a45c58dae 0xb4414c86cf0b8a 0xa7c496897904d6))) (q (q (w 0xbc1c982fd0566 0x17042da82d10526 0x9ac4ce82d307aa 0x1b1c36586c90d9e) (w 0x1a4627288fa8b8b 0x11ec202800f0805 0x3dc1c48443023a 0x1b4427683e3026a)) (q (w 0x17e42ee87b50b76 0x180c31385d511ee 0x1b3436a82d90b36 0x1b2c1cc83970d8a) (w 0x1a4436941358122 0x14ec2e083d5026a 0x124209ac6cb11f6 0x96c201841912aa)))) (q (q (q (w 0x17541ea82d3059e 0x23dc31385c10bba 0x139436983e30a76 0x1b242e286d1026a) (w 0x137a09ac8fb0d96 0x40c00980eb03a2 0x18844a883290f4a 0x24b41348417081e)) (q (w 0x7461a586cf04d6 0xe2408e806f01ad 0x9fc26d84a7093e 0x100c20486d70832) (w 0x23ec04886cb0bae 0x1ed42dd83e30696 0x175447b85f90bba 0x3da06bc6d10c4e))) (q (q (w 0x3c202841b129e 0x166c2cb860304c2 0x35c12d82771032 0x13b436286cd0daa) (w 0x2441cb839911f6 0xf8c1a586c70d96 0x189c2ea88f70bf2 0x23fc11440d78da2)) (q (w 0x1b5a08ec4b711ae 0xb9412c811d0d86 0xe5436782cf05be 0xd2c364839d0cea) (w 0x127c1c488d0823b 0x17642f38927098a 0x96c201827f0b36 0x175406b8479023a))))) (q (q (q (q (w 0x23dc31385dd0bf2 0xf940e886d107c6 0x1b1c09a84e50da6 0x23ec27686c50d9a) (w 0x24436483970732 0xa3c3d240d78d96 0x1824266411d881e 0x74612d82ce826b)) (q (w 0x1382114c37101ad 0xe4a0fbc43103ee 0x17e424080f7087e 0x1ed447b85ed0b76) (w 0xe5c27686d50a76 0x106436986cb0122 0x13941f2899b0852 0x23dc2fc80f684ef))) (q (q (w 0x1b4434886d307c6 0x166c32a860304ee 0xd4c426835106aa 0xc1c114834b0792) (w 0xe641cb80d7066e 0x1b2c36286cd0d92 0x35e47d84ed0122 0x1e6a07bc26512f5)) (q (w 0xaec12c422985a6 0x1a4c4d186c684ef 0xdc6183833a84ff 0x35c04883cb04fd) (w 0x1b243da85b10d96 0x35e25488608123 0xf7213fc4a90f11 0x1b3c048898f0ffa)))) (q (q (q (w 0xf2614182ce8713 0xe241db843907be 0x1b3c048898f0ffa 0x10fe31583708713) (w 0x9ac36b88b301ad 0x2444c787fd06d2 0x1b1a06bc34b0d9e 0xafc12d80d7087e)) (q (w 0xd2c1df824d0c36 0x263c3fe83df07ba 0x1b6436486cf0122 0x1fdc1ee40d78712) (w 0x35a21fc3790713 0x1b3c4c787fd0712 0x263c3fe83c90122 0x74a06bc6cf0122))) (q (q (w 0x35c1ef44c58332 0x244367898f0ffa 0x35e19882588123 0x1b622cbc5230d95) (w 0xf7a2e2c0910a2e 0x165c367843f887e 0x180e3fb83da8baf 0x186e04885210da9)) (q (w 0x244310c51d0dad 0x175e2e280910bae 0xbbc04888bd0c41 0x68c1d883db0d9e) (w 0x1b3c2e2861b0bae 0x822048c0910b2e 0xafc24845978a72 0x221420145c584b2))))))) (q (q (q (q (q (q (w 0x22f43fb87f28baf 0xb7445e461b86f2 0x18ae26a84908c43 0x14c61e885310b85) (w 0x10ea2e1c1ab03a5 0x2a232ac28f0212 0x157c09046758026 0xc7c2ac41218a52)) (q (w 0x21407c813d055a 0xc1c3f0413d810e 0xc7e0f486ee855b 0x2aa2acc0650cad) (w 0xd7c2ac455f805a 0x15661e386ef1026 0x2512348c6b10c1d 0x2022349c4210846))) (q (q (w 0xd7c46e46b180f6 0xd7c0f4895e8d87 0x78c10d823a8d8b 0x85444089828d9b) (w 0xedc1d982588da3 0x83c0f0823a8da7 0x5bc0b880b283c3 0x14ec10988328dab)) (q (w 0x1b9c00388088db3 0x20ce0f3852e8fe7 0x1fca3f0c39d0fc1 0x62c0b347f3800a) (w 0x21862478168909b 0x5aa442c42912ad 0x22f22f9c5f301de 0xe12468c37312fe)))) (q (q (q (w 0x16ac19d48fb9112 0x1b9c3f945ab8726 0x249e17583dc8fe7 0x12c02681070021) (w 0x253e08180ee820f 0x22ca4aac14b0929 0x3240b54957857e 0x25961f2841692bf)) (q (w 0x21124bdc1a50941 0x200a4c7c0bb030a 0x201411f480383b6 0x267e03686a69337) (w 0x268637c807f0f72 0x4ba4d2c06d0f71 0x21ec2f980ef0176 0xb3a4d3c5f3005a))) (q (q (w 0x8ea42bc2d110ae 0x143410981db100a 0xb4413585f2900b 0x1a9c4d4c02f005a) (w 0x26963dc89a500de 0x5aa401c50d1005 0x17ca4d5c0ab0152 0xb3c166826b0062)) (q (w 0x26be0ed899a935b 0x1b403789a90d45 0x26941e183c10e36 0x26a603686a2934b) (w 0x26c63dc826b0d82 0x103c20b810301d5 0x1cdc176863e81d7 0x7224d9c17702ea))))) (q (q (q (q (w 0x19432f49b5834a 0x201433f49b78136 0x207432f807b0dee 0x26de4db80651352) (w 0x26da4dcc09b0cbd 0x1cb43dc80d300da 0x26c444f89a50d92 0x26c603787b88d93)) (q (w 0x1b824dbc11902b9 0x267a364c9b10d92 0xf043dc826b0d82 0x23c40249b18d92) (w 0x1b8c03d80d30d02 0x19403786a70cc2 0x1b2c3dc89a100da 0x227c4d286c90782))) (q (q (w 0x24c11e46c99362 0x2643c646cb8426 0x1d1417686408f73 0x200a402c17702ea) (w 0x9ac20b489f82ea 0x3ae13580ea9343 0x21be06a80cf10dd 0x11424d2c579040d)) (q (w 0x92c13043e787ce 0x15a40ae424b8486 0xfdc4cc874c84c3 0x5dc49949b187ea) (w 0x15862b0815c9267 0xfdc1fc84910ea5 0x161c2b581c89377 0x7240ac8204937b)))) (q (q (q (w 0x270625484ce937f 0x1f524e1c1751305 0xc03949c580d6 0x81406484c480e7) (w 0x15a429c84c582ba 0x74c03580ac938f 0x272e06987409393 0xb3a133c2671131)) (q (w 0xb943d58899850a 0x273621484108f57 0xdea4e7c0c902b9 0x14344d7437b85a6) (w 0xecc3fe49d18132 0x1a8a4e9c3db07be 0xedc1ee49d580c2 0x275e1ba83090ffa))) (q (q (w 0xf144e889d50cbd 0xbac43a86a293b3 0xf1436489d90c7e 0xb3c086801093b3) (w 0x234c4ea8497009e 0x5d40bb89b30c7e 0x461e289d902da 0xa7a086c26f118d)) (q (w 0x43420b82d10896 0x34c46586c905ba 0xf72086c0110192 0x2144463444b8b42) (w 0x43400880d31196 0x272400986a28023 0x461e280110dc2 0x1fba086c3e30889)))))) (q (q (q (q (q (w 0x26ce364861b8c36 0x1fda463c06b118d 0x69446449d984ca 0x9bc4b249db89d2) (w 0x227c46589db0d46 0x274404c80c901a6 0xf140ba89d5119e 0xb22137c8c70ffe)) (q (w 0x22f415a82c1020e 0x27541ef83dd03f6 0x1b24137863f05d6 0x231c00883c51002) (w 0x7ee1f289708023 0x1254137c849132d 0xf6c31083dc8593 0xad414f489f8d92))) (q (q (w 0x149422f852892cb 0x6402a8053090a 0x7403c807705ae 0x106426d40198a1a) (w 0xb4c3fe84870662 0xd6439c889f07be 0x2004364850d0696 0x163c3c6401d878a)) (q (w 0x1cbc00e80190a8e 0x44010870b0d42 0x660bc808d078a 0x14e310833109bd) (w 0x642fa85910f19 0x14c3fe4019811a 0xb3414d88bc80a7 0x1b2444f805307be)))) (q (q (q (w 0x7a439c40539002 0xf1400c81d500a6 0xa0c17340198022 0xf7c1ee82cd0656) (w 0x15636482e9059e 0x1514425801d00f1 0x1b2c0f2858b0b1a 0xc40e88c90a1a)) (q (w 0x6400d8179011a 0xf14008805511a6 0x41c46240199002 0xac00c863f05d6) (w 0xf143648075005e 0xa0c13940198022 0x75402987388037 0x14cc30b81cb0c46))) (q (q (w 0x694103857d0af2 0x20743ff88c9042e 0x14341ed839500c6 0xc243fa873b0006) (w 0xb3440086c905ba 0xf1400c865f005e 0x1ec33f40198022 0x461e280110032)) (q (w 0x85c41189db09d5 0x5ac33f88c90192 0xb403d807f0ffe 0x1fd44ea80630e76) (w 0x20041e28011119a 0x20c413940198d92 0xc360802d00e6 0x232c42f8208803b))))) (q (q (q (q (w 0x22c20981df041a 0xd2c19786550e72 0xfc1d983db113e 0x49c22688c90102) (w 0xb4442b810f0256 0x4c00a816b02d2 0x7446386a30ffe 0x444668019119e)) (q (w 0xf143fe82dd05d6 0xba446982e31002 0x5435140118d92 0xf1400882cf11de) (w 0x661f184a08023 0x1b8a00ec4330921 0x14843b6403f9396 0x15644e855480a7))) (q (q (w 0x1434d4077842a 0x1a8a03cc6fd000e 0x1b8216bc007000a 0x90445342e7873a) (w 0x90611080930746 0x124c24b82bb10c5 0x113630684d08827 0x1a3a22fc46f131d)) (q (w 0x1a9a2a2c39b073a 0x197a2a3c6f900fe 0x125a306c73906be 0xf9420846558346) (w 0x1be41ce86788d83 0xf7415e808a8f1b 0xeb439d42bd876e 0x193242fc5450cfe)))) (q (q (q (w 0x21b41df48638952 0xf8c374489d87b6 0x93412783be918b 0x213e42f884e9193) (w 0xf6a42fc8c91111 0x8e2464c3950696 0xdf41ed48cb937a 0xbc417b8258919b)) (q (w 0x263e009816885e3 0x137426f828f1245 0x6d415486aa9247 0x13d4240813b01f2) (w 0x1206289848309ee 0x1aae082810102d1 0x5dc4cbc41b0905 0x93c0d1896c937b))) (q (q (w 0x25b62148492849f 0x9624e5c1a307b1 0x46422249d185f2 0x276e218841093ab) (w 0xb3235bc3590d6d 0x148c3f149dd85d6 0x2524115850a8fc7 0x148c0ed87c493bf)) (q (w 0x1e7c28749e18136 0xd6432c479f87c6 0xd642e649e38e0a 0x2a44e449e58ca6) (w 0xd4c1ac866093cf 0x19b41aa874693d3 0xd7c32e49eb93d2 0xa2c06b49ed8e3a))))))))) (q (q (q (q (q (q (q (q (w 0x27be1ef886d07b6 0xa2c21b848f02cd 0x2f406e85c28517 0x27ac4f6872893e3) (w 0x6ee0dd81d293d7 0x27ce12683090fb5 0x104c26e832d04dd 0x40c0b4426f89c2)) (q (w 0x9343d549f58212 0x93414f877a8f57 0x27e621a841293ef 0x95c1fb838309b5) (w 0x1f624fdc25107f6 0x20223ecc213012e 0x94c1c149fd80c2 0xcdc00849ff849a))) (q (q (w 0x181e0a786068023 0x27b24e2c06f1389 0x18c4fe49e993d2 0xdbe1b786c893db) (w 0x22aa4c1c5171305 0xb9400e48ab8a26 0x27f62888622803b 0x268a453c513114d)) (q (w 0x30c22f49a3878a 0x280614483c888bf 0x26f2366c5110d99 0xc4d649bd8a32) (w 0x27be1fb89ee935b 0x277a491c8471245 0x2ec4fc49df8186 0x1e8628c87a093f3)))) (q (q (q (w 0x23aa46dc51111b5 0x144c48c48eb8186 0x1f7e28987de9233 0x251242dc51710b5) (w 0x146c362494587e2 0x16ae1e285aa8d8b 0x21ba349c3ef0d25 0x1484120486f8142)) (q (w 0x241629189048483 0x1652316c5110c59 0xf0c22445958a3a 0xdc61e283708787) (w 0x25321b6c36d1081 0x145c36844498a32 0x210628b89c28da3 0x1b12499c5211265))) (q (q (w 0x145c31a46c58136 0x1de28b80768c6b 0x201a120c1810481 0x52423948078a46) (w 0x2536110885a8293 0x1fb2039c0730101 0xf8c20249c38282 0x281600180809407)) (q (w 0x281e00b840b129d 0xf7a504c00f01b1 0x113c0b34a0b917a 0xfdc1fc8492941b) (w 0x215c4fb8272941f 0x2846018852693ef 0x10ea509c02d02cd 0x1dba21dc41112c2))))) (q (q (q (q (w 0x170a50ac7630836 0x157406c40e181c2 0x285e2de842481b3 0x2a212ec25d05fd) (w 0x26aa17fc9c901c6 0x1c2e64a1980d6 0x149a50dc757000a 0x1c7250ec003053a)) (q (w 0x1caa50fc72d1346 0x123c1664a218952 0xc1c24f4a238822 0x289e1db88b8944b) (w 0x28a63ab84a90eb5 0x1c2e684a90fd1 0x552515ca29000a 0x1c057403d807a))) (q (q (w 0x1db2516c3f5000a 0xe8c39c4a2f8952 0x4dc08f4a318d1a 0x160a014c0a30052) (w 0xf8c488411f8aa6 0x28ce20d84ce8b07 0x17be45385ef1155 0x167251ac84b1155)) (q (w 0xd644d14a378a5a 0x68c23884949473 0x36251dc8bd06e6 0x42421d40d98a9e) (w 0x144430c89fc947b 0x1a4c1ab84cc8c33 0x288a1abc511128a 0x20c40b4887b0062)))) (q (q (q (w 0xb32511c3e501ca 0x233c1b38a3f8b42 0x233a520c3d70cca 0x1ff43bc8327125a) (w 0x233c4ce86c90cca 0x1b2452083de933b 0x266e286899a9483 0x290e3fb83670fdd)) (q (w 0x24c11081810a69 0x193c336841b0a1a 0x18bc467866f1216 0x1fdc33583310766) (w 0xb8c17487fd05d6 0x26743338a4105a6 0x27f229ac6c90cca 0x194a4cec23d0fba))) (q (q (w 0x1ac3294a4180da 0x1fee3fd8238948b 0x1282523c0050155 0x6941f189d50bf6) (w 0x292621489708bf7 0x1242525c4b70345 0x293626d850b07ae 0x34c4ea88970391)) (q (w 0x230244bc1a507c6 0x3ec21382a70636 0x111c25284a104f2 0x225c0ae84050812) (w 0x1e743fc83e30232 0x15b42fc85710bc2 0x15b606981a50392 0xf244bc0ef02d1)))))) (q (q (q (q (q (w 0x464375403d8262 0x146c3cc41318db6 0x196428d86c29183 0x1a8a361c6c90df2) (w 0x293e2e486a7073a 0x294600380050d4d 0x142e480950011 0x146c3cd4095800e)) (q (w 0x1ede3db89b494a7 0x2956001812f02cd 0x294252bc0070011 0x142cf4a518e7e) (w 0x26d252cc74d000e 0x464069815d0ac6 0x1b8c37c87430e82 0x98613085548ac7))) (q (q (w 0x296e37780d30ec1 0x143a52ec2ed092d 0x17c44de4a5f8a26 0x5dc11e45f182ee) (w 0x1f8c25c882a94c3 0x137c4f784e094c7 0xfdc26d49ef86fa 0x183c3b44a6587f6)) (q (w 0x1a4628b869094cf 0x29a6290851d0ed5 0x13da3e2c1dd0f89 0x8ec05984c9027e) (w 0xea41e5859b0d9a 0x23dc2c888150c46 0xf2e1ae835b0aaa 0x13da311c3a50b35)))) (q (q (q (w 0x86c3e14a6b8952 0x18403d87d48437 0x120c16a89c28f87 0x61c34f4a6d890e) (w 0xe942ce41878306 0xea43114a6f8752 0x246e073891a8c47 0x28f63e680e51479)) (q (w 0x5740af800b01b5 0xd6c25584cc81b7 0x83c419415f94da 0x5dc11e87b10422) (w 0x14a42ad80da9067 0x36c190879294db 0x15a41ad855b11ba 0x8442aa859d0a52))) (q (q (w 0x78c11e81191066 0x101206dc7b103ce 0x20ce20d89111412 0x2826101847d0889) (w 0xf4a538c5e10889 0x10a426e4a738736 0x29de177849494eb 0x137c45e8379086e)) (q (w 0x37c4ed4a7989ba 0x11862a8846093b7 0x1a7a2cbc5970aa9 0xb3a53dc189030a) (w 0x1c6a53ec8b30502 0xbac1ef4a7f8736 0xf6c1d982f09503 0x228a542c3df1507))))) (q (q (q (q (w 0x9fc42d834b072a 0x21f2543c4ed1442 0xb43ea4a898ad6 0x2a36030865c9517) (w 0x21aa544ca890b0d 0x21f2547c2150a2e 0x263c54548219042 0x1f0c33e4a8b82ce)) (q (w 0x2640498a918cba 0x76c54687d49527 0x14cc0b5887d005a 0x81c411857d0192) (w 0x1bd436f8215034a 0x144c16d8a728afb 0x29ce1d1871a9047 0xe32546c2dd0611))) (q (q (w 0xc6c25a4a95873a 0x12d62ad85288637 0x1bd22adc46f0d3d 0x195254bc6df034a) (w 0xdbc3ca4a998866 0xdcc1ed4a9b8e36 0x1ca43938a9d92ce 0x148c28e85210e3a)) (q (w 0x219c11c4a9f8e42 0x69454d865d03b6 0x152433ca9f02da 0x1c6c1b78167021e) (w 0x19740ed88209543 0x1bd443381a51542 0x2a7c2be872b0dbe 0x5b4544823e9043)))) (q (q (q (w 0x219e32e81db153e 0x164a47dc8fb07b5 0x2a7e0d281db0d92 0x1b7c3e188671515) (w 0xcbc04548678dea 0xf6c1ee82f1008e 0x1f0c32e809b0e3a 0x2a2c549863d0e42)) (q (w 0x11e410820d10ce 0x20862c385791049 0x84c36f8867847a 0x5b437a80470cfa) (w 0x1c7446687289543 0x233655085230a3a 0xf6c1ee837505e1 0x18f4551c71d1543))) (q (q (w 0x1c844668a93012e 0x8da466c0470cfa 0x23c36f81db1042 0x19f410988cd0cba) (w 0x23360b686f5008e 0x1e52552c1a50f29 0x2a6c32e81db10d2 0x15f439586df034a)) (q (w 0x1bd4023867d0426 0x59c0a3822c90d3 0x25b421a8a79037a 0x140628285010926) (w 0x292e2858a4b0929 0x13f423688bd121d 0x1ca439385011496 0x148c28e85210e3a))))))) (q (q (q (q (q (q (w 0x11c2be872b0e42 0x2a8c32e4501919a 0x2a4c04780970c7a 0x19f4390850110d2) (w 0x1f440394047808e 0x1cac39087f705ee 0x1972039c0470afa 0x1bd41dc87c3153e)) (q (w 0x11c2be872b0dbe 0xa4c1c7871a8a03 0x1b243ec82d3059a 0x161c2da8047072a) (w 0x84c38e8097047a 0x5b437a85010cfa 0x18f441086ca8f87 0x1b7c0b687c300e6))) (q (q (w 0x1bd4280867d0426 0x1c7404b886a8d97 0x140433e82130dbe 0x21aa3e1c80f0dea) (w 0x1f0c039863d0126 0x19f410986df101e 0x2a923e1c6f50a02 0x1b7c33e86c90426)) (q (w 0x219a3ecc6f50a02 0x1c8454c87270302 0x18f433e80930426 0x1f643fb83b100e6) (w 0x1c8428086cb0f86 0x15f439586df0dea 0xde43ed4073808e 0x1ca439385018fee)))) (q (q (q (w 0x148c28e85210e3a 0x15f4395872100e6 0x142426d4047808e 0x142c272860680e7) (w 0x1aac2ad450987ba 0x15f628c8a328ab7 0x23aa303c39d0f31 0x9bc27086ab865a)) (q (w 0x1c9c414896d14ea 0x18d2137c7230e42 0x26c54846cb82ee 0xf2c46d47c3812e) (w 0x85434e871f0e12 0x1cac34885170e3a 0x1cac34881710d92 0x1b1c394880f0d92))) (q (q (w 0x9ca1e5c6f5008e 0x197421982cf00c2 0x18f40ed8a5d05da 0x18d4420823b02da) (w 0x145c2aa8591042a 0x9cc0bb872684e7 0x25d2139c7c30c6a 0x109a348c5550b22)) (q (w 0x1f66202840904f2 0x9ba414c41914b9 0x8ec0b6817703aa 0x15542c882150c6a) (w 0x24ba137c72b0a2e 0x9ba433c46905e6 0x1cac13983fd0f86 0x1bd4364871d0796))))) (q (q (q (q (w 0x9be02386c70dbe 0xbec49482c907bd 0x5dc0ba87270c7a 0x183a139c72102da) (w 0x1b1c36f82731512 0x1bd4023872b04de 0x158430742c9901e 0xafe15f82588797)) (q (w 0xf7c2b0c4951092 0x18f417d892912ce 0xf2c0b6817510d3 0x1c8406987c70e4e) (w 0xf2e39281190e56 0x183c2c3857910ed 0x259a3e3c119042a 0xbec24a8929057e))) (q (q (w 0x5d4393863d049e 0x1c8c3e3816d02ee 0x203c16487250796 0x9bc36386df0e42) (w 0x93e37a80470e56 0x136c1f084a712f5 0x1c8421488d11322 0x208430742bf8dbe)) (q (w 0x1972164c2150dbe 0xf2e0ea81db13de 0x1cac36f82730592 0x22f4160804c8593) (w 0x18f417d83df07ba 0x5b40bb81750e4e 0xf2c3e342c18e42 0x93c16487250582)))) (q (q (q (w 0x11c36386df04de 0x722127c6f50e56 0x464392426f903e 0xf2e53f86188593) (w 0x1523e3c39b09f1 0x1ff450540558232 0x207e44f83b3076e 0xf741ef83b71179)) (q (w 0x21ae2ab80c6876f 0x1b242aa85731021 0x21de069871d0a46 0x11c36386f50dbe) (w 0x1b7c3db86f4919b 0x1ede38e85230d92 0x814487c1590471 0x23dc2aa857b0b22))) (q (q (w 0x1b7c37a87b7034a 0x148c36480470d8e 0x9623dbc80f0e3a 0x12dc441497588da) (w 0x128418d84a492f7 0x155c30280c70637 0x75c4c8c5290a5e 0x243c0e44a4b83b2)) (q (w 0x15cc10281111496 0x15542bd85f90b22 0x1c7c0d2805511ee 0x1b1c36f86f50d3a) (w 0x1b2412784ed008e 0x1edc261871d0a46 0x6942c947b7919a 0x1c7429186c90dbe)))))) (q (q (q (q (q (w 0x1f02466c80f0dea 0x26dc52548bb9176 0x69410881c9045e 0x31c08c8900921f) (w 0x14bc2ab86050636 0x15cc48780cb0a52 0x23dc2aa85f90ad2 0x1a7438f8877034a)) (q (w 0x1c7429186c909da 0x2334261820f0422 0x1b1c36f86f50f6e 0x12822abc24f008e) (w 0x173c05980c7095a 0x120c13e84248f6f 0x109609d8141090a 0xbec43bc4670929))) (q (q (w 0x5dc0ba87270c7a 0x9bc16488cd82da 0x34c28e81a51196 0xb2617d83dc84df) (w 0x5dc0ba87270c7a 0x1c9408c815d1197 0x1f042b887f909ca 0x84c33e83b9034a)) (q (w 0x72a137c0d304de 0x233411c85870ad6 0xf722b8c51d0e4a 0x18f417d8497105a) (w 0x5b40bb81750e4e 0x8142bc85870472 0x1c8454b85710232 0x203c13787230a3a)))) (q (q (q (w 0x1b1c12785570e52 0x15c637a86df008e 0x22ea416c4e50e49 0x24ec39348bb9196) (w 0x22441ed48cb8772 0xee4285843b017a 0xcbc0a98472919b 0xf6c15d8309070a)) (q (w 0x11e446683dd1112 0x1c8c39083e51196 0x22ec064843d04de 0x1b7c39483b90232) (w 0x84c33e8a97105a 0x1bd44078571041a 0x155c12780470d8e 0x9be195856082a7))) (q (q (w 0x15ec10581191059 0x10fc17d863c865f 0x8e22b0c7210132 0x12e402f45719512) (w 0xdcc15e82bb0a16 0xedc1ed88bd06fa 0x834109867d0772 0x27cc301405f8e42)) (q (w 0xafc39242bd86fa 0x81406981190e46 0x15ac2bc85f7136a 0x19742b082370b0e) (w 0x15c42908727057a 0x69436382c10e42 0x197215ec05f0dbe 0x1c8415e81db0fea))))) (q (q (q (q (w 0x93c02386df0dea 0x1b42023c1530aae 0x1b241e54153821e 0x1bd4395871d042a) (w 0x7c434f424f8e52 0x11c448142bd83de 0x274215fc495092e 0x1a4215fc2bf05e6)) (q (w 0x1f321e5c523124a 0x3940b444718832 0x185c53f83ca8aaf 0x1c7429186c90a76) (w 0x93c37a872b042a 0x1652127c71d0f86 0x1ca432e89eb0452 0x148c29d86090b0e))) (q (q (w 0x18c114c6c90e3a 0x1c6a1e5c727008e 0x163c2e383d3073a 0x277c33e82130476) (w 0x12544ad84d705a6 0xaf453d855b0926 0x148c37a81d503de 0x834285455b808e)) (q (w 0xd2c46e8781072a 0x261425c848b09be 0x1c9c291816d14f6 0x1aac34f4561808e) (w 0x10644c284e109ba 0xf8c31385d5080a 0x5a439180c901ba 0x139439285610aae)))) (q (q (q (w 0x11c39383cb0ab6 0x93c38e85230d92 0x83c25a88328797 0x8ec1f1817f02fa) (w 0x189c2c385d5047e 0x1a7438f87230a76 0x1ca42918047038a 0xb640af44b58dea)) (q (w 0x20ca0afc7810f7a 0x5f42a7855d07c6 0x11c0e2869d0e3e 0x189c2ea81e303ce) (w 0x57c38e85230d92 0x79c0f185ed0c12 0x1c8c25a841b0a76 0x1b2434e871f0e12))) (q (q (w 0x57e394871d0a46 0x11e42ab83e51479 0x1394392815f008e 0x57e36383cb049e) (w 0x1014201800f0a55 0x1114223847d052a 0x181418d81a90406 0x7840bf852d0166)) (q (w 0x17e42ea823f0476 0x23dc31385870bba 0x1c8c38d83e30a76 0x148c34e871f0e12) (w 0x1c9437a84c309da 0x4cc0f9865d03aa 0x121a0bec047057a 0xb6c1f2884b08e2)))))))) (q (q (q (q (q (q (q (w 0x61c11f863d0b1a 0x5a4023852302da 0x7540f7817d01ca 0xa3c26f417d808e) (w 0x61e4c284b9086e 0x1e6c46e82d5130d 0x13840cf834b0a5e 0x107c09984a11312)) (q (w 0x1a7c2538419083a 0x32406e8923080a 0x1a7438f87090b86 0x23dc2fc804708f2) (w 0x1bd439186270baa 0x11c405e818688e3 0x1b24023872307c6 0x20c2238c4790e3a))) (q (q (w 0x105c00a80ad005a 0x11c407281d307ca 0x57c272872502fa 0x1b2402386c70796) (w 0x57e127871d0a46 0x93a0bec10b1229 0x252c23243cb89ca 0x84410781e708e3)) (q (w 0x14ec2c38781047e 0x1254176863c896b 0xa9c25a816d02ea 0xf8c4ea844708a6) (w 0x13b434e871f08f2 0x177439181190e52 0x148c37a86c911ee 0xb6406d44b58e3a)))) (q (q (q (w 0x5dc06dc7bd05aa 0x161c30484b50e4e 0x1a7438f87090a76 0x148c3648047038a) (w 0x1c9437a87290e3a 0x14ae1538464896b 0x153e2ee89d5088e 0x83c11f81e714d9)) (q (w 0x1e042c385690422 0x1a7438f853b0aaa 0x148c3648047038a 0x1bd408c87290e3a) (w 0x10b452e455b87fa 0x10ac17c8496885b 0x66425e81c28abb 0x22c01c832f04b2))) (q (q (w 0x11c37a81ed00b6 0x82201cc7211292 0x1bd202dc6f5041a 0xccc25f41c390a6) (w 0xdc4ef81ed8116 0x252401c869f08de 0x16c0e182130cfa 0x23dc114853911e6)) (q (w 0x18f42ae83e50aaa 0x1c842ad816d02ea 0x1c7429186c9008e 0x12d437a87250232) (w 0x161c30480da806f 0x1c9c0bb85230a76 0x1ca41e58725006e 0x1bd434e871f0e12))))) (q (q (q (q (w 0x1c743648047038a 0x11c201bc15f049e 0x111c0ae82a7019e 0x143c2ee87f913aa) (w 0x84410783e311ee 0x13b434e871f0f02 0xe637a811908f2 0x14bc15385e908c9)) (q (w 0x67c02dc9d5088e 0xf8c47b80550bba 0x11e4276869d0e3e 0x5bc0b886f50232) (w 0x153c47b40db8072 0x83c29785e907c6 0xe40b8816f01b6 0x1c8c27287250232))) (q (q (w 0x148c37a869d0e3e 0x1b0201cc47909da 0x161c3c7815d0192 0x1a7a0e1c119047a) (w 0x25b431e846f085a 0x1bd40e1816d02ea 0x1c940238429130a 0xa044bd89de8387)) (q (w 0x103c34f846f125e 0x84c33e83e5122e 0x10a44c284e50386 0x1b2437a87210072) (w 0xe6023871d0a46 0x1e02114c20d0f01 0x148c114432f8a46 0x181418d422982ee)))) (q (q (q (w 0x21bc29781a90667 0x1eec0ae80f5004e 0x17e43fc823f088e 0x23dc28785870bba) (w 0x1c7c38483e30a76 0x84410781190d3a 0x130c27687230f02 0x10b6392872702ee)) (q (w 0x161c3c785790989 0x4640bb8523047a 0x11c15e86f50e4a 0xaec15b82cc896b) (w 0x10bc4a4850b08e6 0x245c34f89850972 0x12d4109867d07ca 0x1c9c114842d0e42))) (q (q (w 0x1c7429180470072 0xcba114c6f50d92 0xa6c3ea432f82ee 0x252401d82d30586) (w 0xd2c141825907aa 0x75426e84e1096e 0x1e3c2e38587047e 0x324074815d0ace)) (q (w 0x1b243908411081e 0x5dc023871d0a46 0xb3a01dc0390e4e 0x1e3c2f6848705a6) (w 0x170c064840b02ba 0x106421789df09ae 0x11c38e85230076 0x30401c872702ee)))))) (q (q (q (q (q (w 0xa6e29185648077 0x120c2fa89770b85 0x57406484110832 0xf9401d84530536) (w 0x30419782130cfa 0x1c9408c842d0452 0xe439381770796 0x11c37a815f006e)) (q (w 0x93c38e85230d92 0xe620d87ac806f 0xf8c47b85dd088d 0x1c743e180368077) (w 0x14bc2ed87d8806f 0x197418487d282bf 0xba44908a8703d2 0x1bd410a80370e42))) (q (q (w 0x260c0b685568453 0x1bd40a98830849f 0x24ec01b4153808e 0x162440a89fd072a) (w 0xa6e39486f5042a 0xb0e0f480630cb9 0x145c14d832f8476 0x11c39486f5042a)) (q (w 0x27f446487928537 0x16242c588150f0e 0xa6c393832f0797 0x85428b80371442) (w 0x11c39486f50e56 0x230c3ea429b8e46 0xcbe02380e500d6 0x13dc22a8a230e4d)))) (q (q (q (w 0x205419787251442 0x1b1c14d824f0b12 0x1cac10a8517008e 0x29aa127c7290dea) (w 0x18f417d849508a6 0x5b40bb81750e4e 0xdc29d86350c2e 0x1ca437a82150a2e)) (q (w 0x1ca214dc24f0e56 0xf2c4c142298452 0x1c8c114872702ee 0x1bd43958215006e) (w 0x8a63948a21049e 0x9cc4ce83951275 0x1bd410a80370a2e 0x114416287a484e7))) (q (q (w 0xf84087888907ba 0x1c6c1c3849f0412 0x1ca44ce83950e42 0x114c2c385f70af2) (w 0x260c2c4881509ee 0x1c9c0bb8517042a 0x1cac01b822904e6 0x288414d824f0dea)) (q (w 0x1caa114c4eb0e52 0x5b4545424f8c6a 0x1bd4395863504e7 0xa6c50e88c68537) (w 0x22940a9429b808e 0x11c395829b01ca 0xdc160824e82a7 0x54c36382290dea))))) (q (q (q (q (w 0xcc02187fa849f 0x14f402c81e5019a 0x168c2d285430aa2 0x12741c888f1052e) (w 0xc8c15880230286 0x13e427d819f0352 0x241c04280870da2 0x205440f867d0746)) (q (w 0x16242bc85b50a96 0x1c6c16089830b0e 0xdc34e87210e3e 0x1bd439582150a2e) (w 0x54c363843d0452 0x29f2011c4eb049e 0x1394011403385d2 0x1b640f48a908087))) (q (q (w 0x59a02cc51d047e 0x3361048087821e 0x14ec2c3827300b1 0x16637a87290a3a) (w 0x8fa0a1c51d0a75 0x54e023851d0586 0x5dc0ba88690e4d 0x50c2c3815302da)) (q (w 0x1b1c39480370e42 0x17c104405980b2 0x1a7c23784928287 0x101420c898514f6) (w 0x39406e872307c6 0x222c10440dd8192 0x15e402380dd00be 0x139439286f50ba6)))) (q (q (q (w 0x50a06ec0370046 0x1c9c06e86c70232 0x1394392853b0a42 0x16401180370dea) (w 0x14e406640dd8af2 0x17c11e816d0aaa 0x161c01186f5006e 0xbfa066c05901ba)) (q (w 0x22f41bc82ef0c26 0x1c9c02381d5104e 0x228a0a1c721006e 0x11c39082bd1476) (w 0x22f42368a7682a7 0x8dc0b68153104e 0x1bd402f87210286 0x3742c38727006e))) (q (q (w 0x29320a1c02300b2 0x54e27f85070866 0x148439385010285 0x8c01b8721019a) (w 0x70c39140cd80b2 0x8f40bb872701b6 0x8c01b805f0e4a 0x10c37a80cd0d8e)) (q (w 0x10e02c80dd0b0e 0x754413837312cd 0xdc39082c1046e 0x8c29087270d8e) (w 0x22f415e882681b7 0x50e390846d08de 0x1c8406d81530fed 0x8c29087270286))))))) (q (q (q (q (q (q (w 0x10c02f8047006e 0x8c01b86f5019a 0x10e02c80dd0b0e 0x1c842728a230065) (w 0x1012019c037008e 0x15e42e98209111a 0x142a02cc23b0b0e 0x19f41dc88fb116a)) (q (w 0x16202fc20d0426 0x20c4391841b07c6 0x161c2bc8209021e 0x19740f4805f0476) (w 0x1bd4272872500c6 0x11c394850d006e 0x8c02180330e4e 0x1434440823c8067))) (q (q (w 0x33641680598232 0x1b1c174849502da 0x1c6c1b7805f0066 0x1bd401b80230086) (w 0x1c9c0bb80cc81b7 0x1c6c1b7805f01b6 0x10c01180370dea 0x2a2a019c0330d8e)) (q (w 0x141427e85030a12 0x17e01b80230066 0x84c3e4816d00b1 0x1fdc1d8867d050a) (w 0x1c94167893b0772 0x166390846705d2 0x106408c89cf0821 0x1394241872507ca)))) (q (q (q (w 0x161c2c6878f1096 0x5dc2f887b10e46 0x17c36380590e4e 0x1c6c1b7865d03d2) (w 0x143401180370dea 0xcc22987290086 0x8c39089b28067 0x2a0a011c0330086)) (q (w 0xce40583b7117a 0x10e1d981a3076d 0x163202cc1f313dd 0xbdc3e8405f946a) (w 0xf743908a8c819b 0xbac31e40db87b6 0xf7406d865d0132 0x22408387a881b7))) (q (q (w 0x19f41758a810766 0x197404c808f0c7a 0x11c39080db00c6 0x1ce2011c023006e) (w 0x221a01bc76f0736 0xd4c30a408982ea 0x166c15584fa81b7 0xd0206ec1d70daa)) (q (w 0x88a083c243048e 0x52c4b6411f823e 0x10c420a414382a2 0x14ec2c381fc82a3) (w 0x70e1cd893c82a7 0xbb421a818f092d 0x21fc18f8656831f 0x88e0bb878083cb))))) (q (q (q (q (w 0x137a114c007148d 0x2032127c4b903ea 0x3fc4b8427381a6 0xa5e12d8370850b) (w 0xa6e32581dd0c6d 0xac611e823b02ea 0xaf6326839b0c7d 0xb0634582210ed9)) (q (w 0xb0e1d583a70b39 0x133218fc5230e39 0x1382191c3f307de 0xa8c1c7432f8852) (w 0xe6447b87990b6e 0x8ec3d882c08547 0xe1e0028a5686df 0x58a1c7c20d02a9))) (q (q (w 0x5dc3e243918aca 0x148411143a78a3a 0x25c04e86308447 0xf2e18388e08757) (w 0x102e3f981dd1435 0x1b6202ec05d0115 0x11a4497408b812e 0x1c00285be885b)) (q (w 0x69418384a488cf 0x148c04543e187c2 0x1a8438587ec8117 0x6944df44738e5e) (w 0xcf412e833e896b 0x12f622a891884bb 0x24ba14bc34b052d 0x220c21644c588da)))) (q (q (q (w 0x10a4270837706fe 0x514114442d83e6 0x14260698a028a0f 0x1bfc3818a330e09) (w 0x1c1408c87668a7b 0x1c0c08c87648a87 0x119e3a984668a97 0x1c1216bc73105ad)) (q (w 0x190c1c3454f86be 0x19bc1af876e870f 0x153e2a786588aa3 0x156e33783550e55) (w 0x1e1c312847b0999 0x236c3b6455d8c4e 0x47413487a48ac3 0x4761fe826b1362))) (q (q (w 0x2542070c0bd01c1 0x9a6135892d0652 0x159600380050151 0x106c2b3c53b10b9) (w 0x15e613587a88ae3 0xf3a2c6c78d0ded 0xe6c3da85c70aba 0x19b4335865f0952)) (q (w 0x23bc05b455d8cde 0x6ae0d5890c8b1f 0x1c9a2d1c4550c49 0x1bd22d2c66b06aa) (w 0x27222dac65906aa 0x7a074c9e701d2 0x7e024804d051a 0x167c2e685710b7d)))))) (q (q (q (q (q (w 0x1360328a408093 0x2a52146c0631489 0x9544bf45f18782 0x1a4629087b08beb) (w 0x208a355c519132d 0x283c42246c18782 0x130612884c08da3 0x118236cc3ef142d)) (q (w 0xfc4238446187e2 0x1e3628d879088e3 0x15a058c0b10849 0x30c15f4057814a) (w 0x70e28a81c2857f 0x972212c0bb112d 0x9444f9425d878a 0x1e4628a87c6878b))) (q (q (w 0x222260c2890981 0x14743e240898a3a 0x1ace28986b28f27 0xafa137ca0f04dd) (w 0xf040e142bf831a 0x37628b80dc8387 0x1f521e0c6ab0e6d 0xf1c40e8a4f055a)) (q (w 0x7b428547ad80fe 0x16dc2fc847483db 0x16de03d86a688eb 0x1ec61ef89290709) (w 0x19e23e1c9e30de9 0x1223e2c6f70746 0x236c50a47c793ca 0xdd44b347c98ace)))) (q (q (q (w 0x1ec23f6c3db06eb 0x1c221e4c3df0792 0xd6433447b1820e 0x1f242b047f38e4a) (w 0x1f26072843a8ac3 0x1bd637a83530df1 0x28ac267841b14b1 0x2514240446788ce)) (q (w 0x1ccc1e087388ff3 0x1fee37a87048783 0x1e0c304841b1381 0x158429d877f0aa2) (w 0x15740f485609017 0x20360f486528abb 0x19623d6c07d0f59 0x20343e348238136))) (q (q (w 0x19a422a84808f8f 0x1e0c3ba87770cc6 0xd7c1ad877f0aa2 0x185c2ea84cb0992) (w 0x189c405855d0bda 0x120627483c70a76 0xf9c166814f08ed 0x1326096829d02ce)) (q (w 0x183410a84a90385 0x12042ae854f0aa2 0x1ec34541c380c6 0x154616988ee8903) (w 0x16fa2aec0690045 0x139c0e1460d80f6 0x1e0e03487d48387 0x202e03f807d0b91))))) (q (q (q (q (w 0x270a406c07f0b7d 0x1ddc0f381e307e2 0x1a444de82d50eea 0x161c2f687bd0baa) (w 0x5dc29d86270446 0x12ac3d0482d8836 0xe416c882d06b6 0x2574348482d82ee)) (q (w 0x83c1cb82d90b36 0x294c15185870422 0x1ccc29d822311ba 0x1bfc3a587110d5e) (w 0xe5e0e18091105a 0xe5c1a9855d0efd 0x70c04883c7105a 0x15763c18652872f))) (q (q (w 0x1e0e03d80630c9d 0xe5c416c09b012e 0x26c03186529067 0xe5e1cb8833108b) (w 0x20ce46e807b0f65 0x166c11d81b70da9 0xd74109808b010a 0x20cc34587b306b6)) (q (w 0x1d4438a86b500f6 0xa8c29d85490b0e 0xe5c38180910e6e 0x2161cb85bf0386) (w 0x21404b860d0d15 0x22c3434085872e 0x59c064816d107e 0xb3c018825b02d6)))) (q (w 0x17541e3858d059a 0x294c16988dd0c4e 0x1e040a086aa836f 0xc842ce852d0a5e) (w 0x15c43d081e703c6 0x17b420d87750eee 0x182419186270baa 0x1c38a76))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(3,1026919682631073931),(4,79174099320848),(8,778327),(12,1666395640982986802),(13,1035947225669755014),(14,136905372827849),(15,6494010602255776055430),(17,14362820694),(20,247610677466957843638193053736),(25,1121521666641600657),(27,1135043453593067613),(28,38690090848697360352673840),(29,4722848424660931526698),(30,321265438430319699119964784956359499186314),(31,8486511180284925698087),(33,9187564041576979865757),(35,117660227911766),(36,5030631862442797780429116401188920),(38,14429536280),(41,138554572284028),(42,38689574254271261716135983),(43,2028404386284037923462673126735878),(44,136904298651801),(45,33067857343278268256500813882572209388418291269666),(46,8117526762517462982796),(47,11843372707404541722672),(57,9335174027911947329752),(59,563001634427650090),(60,837768498281513018),(66,41210936217145001308512552325196030046),(67,11812593707),(68,11806461172968749006865),(69,436900844861259805),(72,11677712430),(74,564555065922452715531917860897),(79,9262120995),(84,11208310918),(85,11476746374),(86,12013617286),(87,15234842758),(88,911232676960712175905661231149),(89,14905419600110310195234),(90,11342528646),(91,11610964102),(92,12147835014),(99,194620672491619),(102,123708548259985),(107,1103507267864068296),(108,2028374673607142817089751238328326),(109,4612231007314721300512),(110,284361177655804617240852458975203653532041354454360098),(112,1040433780853498025),(116,127005942538378),(117,8523413693779313803398),(118,1035923583082487942),(119,1035927981128999046),(123,136904701657289),(131,188022797295683),(134,1630362445917511722),(142,1117024664487215319),(143,2515266397298923014271456770277404),(144,2150183023526277184971203076702218),(151,1053944578930204810),(152,8633913996085943459883),(154,15200693644017212915800),(158,25942769225122153660684405521167855167062856171549),(161,1121528813870096557),(164,1080994218401956011),(168,1121523314097201318),(169,4722789852024097996817),(175,487304290122605574901487157182466651111458),(185,13577348635934796931113),(190,1040455771153162409),(195,626472924366146514227314466984),(199,136905372278929),(201,131953275027600),(202,1810643),(209,1085492869623087313),(213,69520097645399546329940136),(217,1085497266528428177),(219,2564838896992037647372649744603816507344617504),(221,1103483076057931942),(225,21270102383926278005339998416695525408),(232,1704007),(240,11806492700365566509081),(242,136351656902713),(246,626472621987072624182892404876),(251,1121523315305160857),(253,8634121188615428358312),(254,11806492698715896414225),(269,15089999657227509891106),(273,508958438966288416),(276,1026919682631098536),(288,37783101309053011734274065),(293,30226318708690562383929350),(295,1139547609419391129),(302,56826586155609843855182518111602556934),(304,4722789847626051567654),(307,16174882951),(308,134705678319831),(310,14430109831),(311,1085489020795486384),(313,38689426680315922522431502),(315,1067478470241165512),(319,4612231002364838346784),(320,132506990485703),(322,70126220951324129169359015),(323,1121528813870252208),(325,8597218681173656813736),(326,12282052632),(331,1540350382927732823),(333,1116992772810154000),(337,4722803383716654194720),(338,1630361895557636173),(342,38689205310399632647053344),(344,792356585258722914493660520480),(350,1134986277444886544),(351,1121528812594897041),(352,1135039057962598461),(353,123314123386407213708361757),(355,129206576586950),(356,132506252443793),(363,98967590600794),(368,125358554357905),(371,819708464736944157),(376,1026944424327389329),(378,1135044010866049236),(383,101167352111242),(388,1026944424662892697),(390,111838108835818465202454612),(391,14564376787),(397,112443752373287389384572978),(399,123159664664662),(401,1693423836756484184),(407,1121528813870317752),(409,123324084749819051956928562),(423,122408203798455938494070850),(427,4192710258614144095408718211193115768867061794),(434,1026940026482163865),(438,16711868617),(439,792357796324418884868403224608),(440,1540281106246066246),(442,8892357587952868204697),(445,132502963167313),(447,1121521666105114777),(448,1117015867454570701),(451,810742502202146832),(452,1139536065151500488),(455,8707655931444491026493),(456,4722789847075960176654),(467,4464621024276342235168),(469,85771571437601),(471,2515266406971510306941989988876316),(475,1121521666642018461),(480,111230326070596805665177648),(481,1540284404713799705),(482,132506252288153),(484,1117016417009008792),(485,563003285842878538),(496,13651612981694099316791),(498,1917155),(499,1062978720112394410),(500,136355079839911),(517,9150404814659709632569),(521,9298244509318241452204),(530,8486322025807343886470),(531,13282196226605859799080),(534,75264524660127115456733337),(539,1080992019110232232),(540,8301953677456122576942),(541,9150666051479267508390),(543,1139547610225058000),(548,14020088512500718198876),(549,8412728726838685819080),(550,2596448045819348736855267885908000),(559,9335169526511208620205),(560,277331515939561726010775109666),(561,2515288693821595256373964144181282),(562,13429788193594314162220),(563,511826555561590536343259357589864579014712),(568,307042983687456028022492430370),(569,27203930336646697224339496),(570,8458081755156015613655483637522514),(571,1135039063399211180),(576,131950724382748),(602,777520038636113978410867761199),(606,37783212016547851070570576),(607,136355885252788),(608,138555176919241),(610,9335174030110903369933),(612,9298240006268235669643),(640,9335174030110702182621),(643,1026919682966642856),(644,13208350699117684908079),(647,28455207006),(658,14351864145614343323654),(659,126458200146054),(660,14315123789751604543522),(661,13429788193594314154028),(662,15089945614031377539106),(663,15089887040847405711394),(664,2596457950850820294415753547317280),(665,3449143),(666,121506236194840),(667,2842939),(668,3547451),(669,27717009502),(670,7626800101776549144912080545464376),(672,3318031),(673,9150639005135377129515),(674,1134992874514653275),(675,123154295685178),(677,8855491099955487432747),(678,3514653),(679,9150422813660022513722),(680,1138769),(681,14794739135668052885538),(682,28992077918),(683,127005875372207),(684,1116992769656299574),(685,9298122867041077305433),(686,824234607104409624),(687,1400966),(688,5111781310923741751129993231663160),(689,4746653367379271061052676632870959),(690,1026919682631073959),(691,4722911475605470642232),(692,3547439),(693,3383607),(694,19940691831599649017217128282678812719),(695,1843405),(696,38690090848697360352739384),(697,3547447),(699,3350841),(700,1040456872812536020),(701,3416379),(702,13872496542763753201720),(703,123157785616442),(704,13208332681418425950255),(705,13208413754460539248710),(706,9262121061),(710,1008908581582118970),(711,13960061062),(712,3547457),(713,576512433108475954),(714,931027632500442595834974175257),(715,576512433376944170),(716,14647165200672710262850),(717,14942313105852063088706),(718,15052993570294320398402),(719,126453099315302),(720,1026942225639629000),(721,38690238436166247341867100),(722,8855401009271242760281),(723,3187027),(724,3383639),(725,3357703786016606339142),(726,3449175),(728,3514711),(730,7896044216647773003834),(731,123155839500384),(733,3514715),(734,13318999609771288756258),(735,131950657454192),(737,837770698043064486),(738,72846340947973834312122568),(739,3514721),(740,85771169087516),(742,136348703965304),(745,3383655),(746,3449191),(747,1400676665629884486),(750,3416427),(752,3481963),(757,128652122570858),(759,37783101309053563100954672),(760,1558298803491717149),(761,1035927981598785670),(762,8892389116998885998797),(763,3383667),(764,3416435),(765,35062833747485956266975279),(769,1139536065151566024),(771,38689205319406831364472861),(773,316950433453554850310979813432),(775,1441220604195176496),(777,7896143322233626288267),(778,563003285842886688),(780,563016480183779388),(781,139104932888801),(782,940909693458729988909940834361),(783,1035945575999668358),(784,1121521666642092241),(785,122408351372412926619615298),(786,4722929496601989464156),(787,28186771550),(788,5111781311226121239412233716981960),(789,9187582063123053093072),(790,37783396497502685851615326),(793,11806492700365767835677),(794,563001634427633696),(809,83572145831960),(810,8892375604000980631728),(825,1085489020191482032),(826,1368202),(840,1441214006924009504),(841,2535600816102142132265419658395682),(843,102816552108086),(845,102263843504186),(847,963869287847886934),(849,9262121050),(851,123154564431968),(853,13577348635934797389872),(854,954875284611481734),(856,100066095317046),(857,4612194984015461744688),(859,316949224343168704206558650393),(861,626472622171585122908373622984),(863,1135006073687965820),(864,106390084321065885076029457),(865,67706708771828323725033504),(866,4464548966684787441689),(868,1835103),(869,4612194976866287083552),(870,1441220608355901472),(872,9150670557827942449320),(873,1026944424931295389),(876,297137347494716228791800496162),(890,8265105217604838694970),(952,13429788191944845393964),(953,131953073455153),(956,125359158403281),(957,1654985),(958,9150621011627119288416),(959,9150621011629736509529),(960,576512433376854048),(961,100614642303000),(962,13758972049),(963,3449209),(964,4464634531777025081376),(965,38690090862208706440200224),(966,299616551934922587820161171488),(967,3383599),(968,14020088509750865256508),(969,544987235649716256),(970,576512433376944178),(971,4722911482202540408888),(972,4722803383716721328160),(973,4722803383716452892704),(974,3481959),(975,4722848424660931493926),(976,4464634545523806421080),(977,15200693644017212915768),(978,74962256293719262832951494),(979,1026940026280878283),(980,125358889926854),(981,138554640253129),(982,64684431035218953541189664),(983,11142297321521979711530),(984,188030850416707),(985,1080949679992873053),(986,28723642462),(987,67133518578305132504567109716080394274),(988,11806425166162566520849),(989,11142315338119512449038),(990,1020099166546597750554042433568),(991,15101116561),(992,1396182408629731366),(993,9150548933144977547322),(994,837755300987248698),(995,41210936217135630805244965642004316247),(996,74962256293718160435437736),(997,2629947),(998,1044962122311065775),(999,1121523864993988761),(1000,123709018415257),(1001,16175079640),(1002,117657006293078),(1003,2892097),(1004,891425031574052344718489354278),(1005,132506252411081),(1006,3121473),(1007,309519165923780305768411299869),(1008,38689205305894383349137437),(1009,16913268865),(1010,15033442394),(1011,316950433268988321034756644893),(1012,138547727220860),(1013,102265118572602),(1014,1085492869623152793),(1015,139103523578072),(1016,1121528813870309581),(1017,8634040080387332194393),(1018,139103523578009),(1019,1139536065151606984),(1020,2329668603827925542803029412029136331589442111276283396130),(1021,9150593984536695742522),(1022,125359426797777),(1023,117659958763574),(1024,15369683039),(1025,3505129099475332366361),(1026,1008921221938946095),(1027,5050916748228279694519476251222048),(1028,100064820248630),(1029,12550455324),(1030,131953945788528),(1031,1117010367546572857),(1032,170428262178854),(1033,9150593984536427307062),(1034,3416445),(1035,1117015865104793657),(1036,14315123807345938333762),(1037,229255959691314),(1038,12550455386),(1039,1121521666641600607),(1040,176475643273271),(1041,837753100084658209),(1042,172627352576055),(1043,9335174030110500782264),(1044,132502963495017),(1045,16644833409),(1046,100614642868257),(1047,123616539322239865447612450),(1048,127005875364010),(1050,126450683011155),(1051,138548934582331),(1052,563001633689305117),(1053,1035930179346415677),(1054,1035945575999668363),(1056,11806479189566281744401),(1057,1053965465020031072),(1058,824234607104499745),(1059,16711983288),(1060,132505715417264),(1061,3481969),(1062,132502896590993),(1063,138553498763357),(1064,15503851655),(1066,3449203),(1067,15705096330),(1068,833263249520951440),(1069,4612208486565724749856),(1071,138553566240924),(1072,1085495617328111782),(1073,1134986279055695888),(1074,1855553419247812640),(1075,9187564045425673085073),(1077,213862125977699),(1078,15101264077),(1079,2089335797133173826439968242941962),(1080,2170465435547780508135207559380998),(1081,1117021357562339383),(1082,1704071),(1083,1139543212648169648),(1084,1053944579265749130),(1085,1053944579131490442),(1086,170428262187063),(1087,136349642858551),(1089,132506453704913),(1090,1121528814071767238),(1091,11806492734450561318944),(1095,1666385743700254775),(1096,136355885293748),(1097,11745411211),(1098,128655344132262),(1100,15638069449),(1101,15772287115),(1102,1135030815652741276),(1103,136904500281439),(1104,9298244509318241714379),(1105,132506252443864),(1107,14020088508102268911676),(1108,131951059410991),(1109,13577366650333239574576),(1110,15503909066),(1111,1085495067505270953),(1112,123709555384531),(1113,74962293209726508034818248),(1115,15705145547),(1116,1026944424662982860),(1118,1121521666642092236),(1119,1026944424528707788),(1120,4464548966684787605536),(1121,129204361674891),(1122,1035927977034801206),(1123,117660026224735),(1124,15100256345),(1127,117657945497624),(1128,75264524660127665212891353),(1129,131955757547615),(1130,106389641527148872540094481),(1131,136905573990569),(1132,123709823754385),(1133,563016480183746616),(1134,4722803383716721393696),(1135,576512435524690002),(1136,563003285842837578),(1137,1441220603993653277),(1138,9003002018100078502036),(1139,13356005721448725102666),(1140,76171219020335037466517712),(1141,8892375597952793968813),(1142,1558314197057232970),(1143,1704075),(1146,1035925232752582790),(1147,27918336094),(1148,38690238350587407785787421),(1150,15200693646216236204092),(1151,9187577559523492823249),(1152,576512433309761578),(1154,436900847076179993),(1155,1414199006430904349),(1156,16175079626),(1157,616567892894588977933727752392),(1158,8486331036855090659496),(1160,13208413754460270772294),(1161,1121523315976634537),(1163,1121523315976364201),(1165,127008761045127),(1166,1121530463808970968),(1167,15503802503),(1168,15772287181),(1169,9187577558973266985127),(1171,15101296785),(1172,15101239504),(1173,1704011),(1174,127008090284242),(1175,1121528814205984976),(1176,4464634531777024884761),(1177,11806425144171730042905),(1178,123709555384477),(1179,145657470096019569166547312004427082432546),(1180,623997044324487282064988283088),(1183,70730646913614396272500936),(1184,38689795660247137419395104),(1185,8634112172072069857480),(1187,114852675792873177769017395),(1188,1139536064882999453),(1190,4612208486565456117789),(1191,1049465169229701254),(1192,118761685942470),(1193,1085494518957547718),(1194,1085497266528559277),(1195,614091105752709613889171071176),(1196,1121523315976626377),(1197,132506990485680),(1199,11745443879),(1200,127008761258150),(1201,1855553418979311648),(1202,128657693171850),(1203,1085492869623152852),(1204,11806479223655571611689),(1205,1085492869623152855),(1206,1121528814205984944),(1207,136904768422005),(1208,8560329705972183711912),(1209,136905572950073),(1210,9335137999114659856584),(1212,1121521666105204940),(1213,9335174032310597877969),(1214,76171514199764864455123160),(1216,11806492736649853075488),(1217,1441220604195110944),(1218,1139547610493149365),(1220,576524530555273298),(1221,1121523865061089449),(1222,9335174030111171870889),(1223,11812593799),(1224,503638508511075218679651362702857299361826),(1225,8892393620597372199057),(1226,1612347497450889286),(1228,127558852821207),(1229,3505133605823738855456),(1231,123159731847264),(1232,127008761372838),(1233,188022595977303),(1234,227053178150962),(1235,8634112156677162000518),(1236,14429536346),(1237,11745181830),(1238,968388281309192331),(1239,4722614207239980056601),(1240,15369691238),(1242,1396148323836420134),(1244,83569394008097),(1245,15369633904),(1250,12282052694),(1251,1072111691360620170398830813226),(1252,101167352037514),(1253,8892357587952868196564),(1254,1121528813870399654),(1257,125359426830493),(1259,1026944424662507673),(1260,9335092958170382573767),(1261,1121523315976298665),(1262,15101149329),(1263,9335151509361906786461),(1264,436900844592824345),(1267,101167351808134),(1268,1008923974476701785),(1269,1117015867252736089),(1270,10268786742),(1271,136904298659993),(1272,837770698043023529),(1274,15637799081),(1275,1053968771004317830),(1276,9298280541963685331113),(1277,1121522216330772632),(1279,1008925627905581208),(1280,1777865),(1281,1612347497450889254),(1282,12483526791),(1283,128106460790951),(1284,7342512083313423121744144143638577),(1285,1121521666642018508),(1286,129206240805039),(1287,16175112368),(1288,1035945573516140678),(1289,11812593803),(1290,9298276032309361516649),(1292,12282355850),(1294,129208053055627),(1295,1540354232225103960),(1296,1135024761962668118),(1298,1666395640378908759),(1299,8412728729038313152669),(1300,138555109974133),(1301,9298276004824792498293),(1302,124806650757288),(1303,1135039055613829232),(1304,1116978477884440669),(1305,113643749955257346237980728),(1307,2292159898610742275262896285294626),(1308,1540297599121809433),(1311,1026942225639669960),(1313,1139536065151606999),(1316,75264524642109965081100456),(1319,1008892087700078685),(1320,1008905284121591904),(1321,4464548966684519170080),(1322,8633913992795529773191),(1324,1035926881885814886),(1325,9150620988537844391975),(1327,233104854622302),(1328,11806492730052850343968),(1329,134705208270977),(1330,16711983320),(1331,96723363782084074471358512),(1332,16644964481),(1334,411078048925814595148352666896638757109794),(1335,123315045737123898500644930),(1336,1914089222441812010),(1337,963839045975851037),(1338,1121530463808970936),(1344,15101264017),(1346,1026944424595398801),(1351,562982392772878368),(1358,1121528813669064924),(1360,1026944424863801489),(1362,576512433376944183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521633,get4 s2521633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c1cbc06f0045 0x1fc03d81b70a93 0xb5416c81c2836f 0x2120e1ca5311ba) (w 0x1a43294085836e 0x2e403a81fe80d3 0x1a603489e7016a 0x70c1a9835f0ab9)) (q (w 0x1f1a042c0850b3e 0x2714042882d00c6 0x19aa042c085105a 0x84c36281b780c6) (w 0x1ec381868b0f66 0x21604285bf00fe 0xb6418b81af146d 0x8ec46e82a30f2a))) (q (q (w 0xe7404586070be2 0x16ec29d85870426 0x1ec34641c38f6a 0x1c5c35c87390386) (w 0x1dac03f87050eaa 0xa8e04285cd010a 0x173216cc07f0b99 0x1576346831780f6)) (q (w 0x21604282a3012e 0x29605280a70949 0x962053c0310599 0x94c16f82a38d76) (w 0x1fc03487ac8c1b 0x1a603487d48d77 0x1aee35d835300fe 0x1aec04085510f35)))) (q (q (q (w 0xb4c0e8833a8aa3 0x1ed43cd83070b62 0x154403d86a300d2 0x149a034c6bb0a92) (w 0x26c3174549805e 0x20b44224551813a 0xbb444d406980d2 0x1b1600188c68d77)) (q (w 0x1b12071c0e310f5 0x7a44a046c580e2 0x7fa36ac50d0836 0x2e405a89e700c6) (w 0x18a41fb88a083ff 0xfdc1fc84908c53 0x1dde1bc8a3e8eeb 0x8a070c17d01c1))) (q (q (w 0x1f54037801100fe 0x5f6362806f0022 0x1bb432b86d50dd1 0x1d5c12c46c582fa) (w 0x12f23d6c36906ce 0x28a43a6874f0836 0x12f63a9875b0eae 0x182a131c2630fed)) (q (w 0x24c317460b8a1a 0x23c04c86308c5f 0x115420d860a8e9b 0x88416086890d0e) (w 0xf72160c4a910b6 0x182e36483df147e 0x1b241ef8345059d 0x1cdc1d182c08f67))))) (q (q (q (q (w 0x1924049868b0eda 0x18bc32746498d16 0x19344a686308c5f 0xc14f463190c6) (w 0x1ecc400860a8f8f 0x2a405a843a8c17 0x1f443d983c8905b 0x266a1e4c60b0d92)) (q (w 0x5f437786d714b6 0x17be0c085ee8c17 0x1b52318c6310c95 0x53402046d58302) (w 0x229a020c04b009e 0x129c42d404f8442 0x1b5e27084db03aa 0x31405f81f9108d))) (q (q (w 0x1c9c027872a8f67 0x27e2027c67d0e4a 0x2924214841101fe 0x20ce27480468fa3) (w 0xda41ee88010eed 0xf261e486c907be 0x1b561e482d30da9 0xb4c0c0805f0f71)) (q (w 0xdac1ed405f8792 0x19243b547778d92 0xf2436482eb05d2 0x17c16087668c93) (w 0x18c40c08941142a 0x14340f2874d0c92 0xbac17482d302fa 0x1b4c03a83c90d92)))) (q (q (q (w 0xb4c1f2811d097a 0x1b241ca82e305d2 0x19429a42c18792 0x5a436742c18582) (w 0x17b4243816d02f2 0xf8c12d89110ba6 0x266420d80ef12a2 0x26c43a787530c86)) (q (w 0xfd405f83f70eae 0x1b416087ef0762 0xb4c0be850d07ae 0xf2436482eb05d2) (w 0x199404c86d482f3 0x1eb44d887530c86 0xb741ed83611172 0x1ddc1e482eb05d2))) (q (q (w 0x24d20bcc1790d92 0x904467867d0612 0x1c6c40086c900be 0x139c395405f8022) (w 0xb740ee805f0483 0x1c940be80470ffe 0xbac31e82e911a6 0x4436488010ffa)) (q (w 0x440bc87290792 0xcc4496890a80bf 0x5e61b48a65064e 0xb8c53287fd07b6) (w 0x17c1b483c905d2 0x4a42f942c18d92 0xc2640f86c88253 0x1c6c0c080930fbd)))))) (q (q (q (q (q (w 0x18f417488d30e4a 0x19f41e486c905d6 0x4402f88010612 0xb0402382410582) (w 0x17ba02fc17d0022 0x1d4c12c42418442 0x1bfc38880568583 0x34c06880cb0e96)) (q (w 0x14343a68803135e 0xc24362860a8613 0x22a409981e50e9a 0x13241f3843908ee) (w 0xb14040802d0042 0x1b4c193892d0692 0x17c169850d0ffa 0xb8c17582e905ba))) (q (q (w 0xf5c0be8011008e 0x20629a83c90d92 0x95c44e807b0d59 0xb741eb806d0102) (w 0x11c1e486c905c6 0x1ee2040c17d0022 0x47423386110b22 0x1b9c332864303be)) (q (w 0x3141fa80bf0186 0xd8445c87ad0582 0xb74286808107b6 0x1b2417182eb05d2) (w 0x5f400880470792 0x1ff40bc889e8103 0x11c040836914ca 0xb8c174817d0022)))) (q (q (q (w 0x17c27483c90d92 0x17c0be883300ca 0x4602f84e50022 0x19e202fc74d0c5d) (w 0x14ea040c659011e 0x14443b641798022 0x144c3b5417d8a32 0x27431f42c58a22)) (q (w 0xcc604d86688613 0x19021e4c7db0da5 0xf5e2a886610132 0xe4600880d30721) (w 0x255a1f3c2b90ce5 0x10d44c542b98572 0xbde17b83de8873 0x8e2198c3310e85))) (q (q (w 0xd9c3fb446782ee 0x145c28e876e88ef 0x23c03f8652897b 0x132403f85c88993) (w 0x1f7453044c980da 0x191406986368a1b 0x14ee07381688a6b 0x105a06fc0df02a1)) (q (w 0x229a0a8c27101ce 0x145c02942718a1a 0x1d7c06986ec80a7 0x154600888de8a1b) (w 0xcea226c0110899 0x441ea433b8022 0xf4600883d087ab 0xe2a1c6c0110719))))) (q (q (q (q (w 0x441e9438b8022 0xf3e00883ce87a7 0xd0219fc011067d 0x4419e43418022) (w 0xe4e0088392867b 0x20e22e9c0110f79 0x4446e45ef8022 0x184600888d48c17)) (q (w 0x164a317c01111b5 0x443f345938022 0x192600887968c63 0x1552316c0110c59) (w 0x4431345558022 0x19ce00888f68c4f 0x143a362c0110f69 0x4435b450f8022))) (q (q (w 0x1b2600889008d6f 0x242367c011100d 0x4431a40918022 0x1b56008879a8c6b) (w 0x1e7a03bc01100ed 0x444c4474b8022 0x1dde008878c8e9b 0x27823c6c0111209)) (q (w 0x443cc47978022 0x1e6e00887a08f33 0x1862312c0110c49 0x443ca46198022) (w 0x1e4e00887928f2b 0x23023cfc01114a5 0x4452f47a18022 0x15600880548f5b)))) (q (q (q (w 0x1b2a359c0110d65 0x443c046cb8022 0x181e00886068f03 0x98201dc0110075) (w 0x4413942618022 0x165e008859684e7 0x22a083c011020d 0x441d3408b8022)) (q (w 0x88e0088222874f 0x15823dac0111549 0x442b845618022 0x168e00885a28ae3) (w 0x159a024c0110091 0x4447c45678022 0x1ec600887b08f73 0x14c223ac01108e9))) (q (q (w 0x4403445318022 0x54e008815280d3 0xe2042c0110109 0x440e140398022) (w 0xb3415b893e8023 0x5aa0e1c2e9092a 0x2423dec2ff140e 0x16c419f47dd82ce)) (q (w 0x1f9e28b875a8fbf 0x187c166800312c9 0x200629b838c8fff 0x7040fc48038412) (w 0x207e3eb83d4900f 0x137a262c2ef0989 0xf7a0ddc1ef0376 0xabc242483984de))))))) (q (q (q (q (q (q (w 0xb542e085ed07a6 0x211608289f0907f 0x2552429c0f502b9 0x12dc48e485d88de) (w 0x24bc0a7828690c7 0x207e40f81fc829f 0x1dc2434c46b12d9 0x1b62440c1191306)) (q (w 0x214c53646d981fa 0x222e40a86729113 0x2982446c1190d91 0xcb426e48978442) (w 0x104407b810104b2 0x4ec29744318862 0x2286174814e913f 0xe4a452c3070aa1))) (q (q (w 0x234448e4393860e 0xad416648b58852 0xbbc1b989671177 0x14c3f384bd117a) (w 0x1f8c02987d30fc6 0x1c00289aa80a7 0x1f8e2918a50897b 0x10d4531826d0b1e)) (q (w 0x299427084df1106 0x290a3f3c053104e 0x20ac17488a30eea 0x290c451482780a6) (w 0x298c3f148c194ca 0x10cc463c46f09b6 0x1a02465c053003a 0x8de29182370426)))) (q (q (q (w 0x3bc466c9ad10f5 0x1f8c27381ef09ca 0x9643f8826d10b2 0x14c46081051196) (w 0x209c3f38a651106 0x1bc291856290b3 0x614273809109ca 0x1fc40ea816d10b2)) (q (w 0x230408288cb04b2 0x209c3f38a6500a6 0x125421989748fcf 0x299444187e7092e) (w 0x1d123f3c053104e 0x254242cc5230a42 0x21643fe83d904c6 0x14c3f38a6914ca))) (q (q (w 0x95c3f7885884c7 0x139402947e780a6 0x148c4028562919f 0x7e403384250122) (w 0x52c03787e303aa 0x6f43f1885d044a 0x12dc26f88d71182 0x1f9c4138863119e)) (q (w 0x1b8a033c05304c6 0x1c343a087430ada 0x109629182258e7a 0x7bc07781690122) (w 0x139c3f1826d0afe 0x142c237848b0912 0x23042618479064e 0x137c0ea88d709b6))))) (q (q (q (q (w 0x209c43188cf096e 0x21f2193c0530fce 0x1d0c37183e30bae 0x15fa2b1c5230e82) (w 0x1064029856309ce 0x1bc26f81d509b6 0x19c193834904b6 0x230425b8863119e)) (q (w 0x14c13187e7104e 0x98e42e819080cf 0x31405f80c30fc5 0x15b603689a68ac7) (w 0x142a2ebc5230e85 0x15b40c8885d1176 0x124426a843500de 0x220c23687f1092a))) (q (q (w 0x21641b1805312f2 0x80403383690ac6 0x1f9e27380528adb 0x1f9c2bf84e50ad9) (w 0x15b6033805306d2 0xd9c3ba85790545 0x20ac53482e906c2 0x19e02980670ada)) (q (w 0xa8e53487d31055 0x136a160c5210581 0xd9e2478883096e 0x14c05384e7025d) (w 0x158c1b3456d828a 0xb021b3c05305d2 0x27d408284e3096e 0x64c0cb82e305ba)))) (q (q (q (w 0x5142b6836710b2 0x8a20c9c2a300a6 0x137c0de88d7028e 0x12dc1d881490a16) (w 0xb8c16e82c104ae 0x200a0a4c05310b2 0x148c34083070426 0x43c3f3857f0453)) (q (w 0xc5084367872a 0x25241b3412f825e 0x1f94033831f05ca 0x14c0c98a0f05d2) (w 0x1d021b3c2a30292 0x51c28544e38a46 0x139c097456d88de 0x12dc43183670ada))) (q (q (w 0x14c0a48a0f1106 0x5260c982a300ce 0x11b41b3c29f0599 0xd9a2bcc495014e) (w 0x21641ec83b5014e 0x14c0c981490af2 0x64e4ec82ce8293 0x9621b3c3df10b1)) (q (w 0x15e600e88831242 0x158a0a4c8cf0291 0x136a401c77505d2 0x4641144827891e) (w 0x8243e582368453 0x59c0488119100a 0x148c32086810126 0x7540de87e313be)))))) (q (q (q (q (q (w 0x1f9c21a857f09be 0x12dc41381490926 0xb9402982df04b2 0xba42eb82a31006) (w 0x96425b88ff041a 0xa8c40182e505be 0x2524114420980a6 0x1f9c285857f072a)) (q (w 0xb7c12c84b711fe 0x175c40182e500a6 0x8240b3809105d2 0x19c18f8149104e) (w 0xb7c12c84b70fca 0xa8c174880305ca 0x52602984e500a6 0x250a104c435115d))) (q (q (w 0xa1c24b846d0866 0x1f8a114c877092a 0x8de029885d037a 0x135c28584e50ffd) (w 0x8a421984290916 0x135c463849089af 0x8240298067046e 0x1ca3e5c2a30292)) (q (w 0x228c3fb801d0866 0x14c15188030f96 0x46408684e280e7 0x1b8a086c57f0bae) (w 0x122c27047cb8a46 0x75c23885fa8fff 0x148c35286e303b2 0x61404881ab084a)))) (q (q (q (w 0x129c25c87e30266 0x138c27384df0afe 0xa8415a83d90bae 0x10d441e84e5053e) (w 0x744978491059a 0x52411480730ffe 0x19c02984ed08f2 0xd9c00ec2a30986)) (q (w 0x526149839280e7 0xb0412b87ef00a5 0x216403982e305ba 0xde442c401d803a) (w 0x82411b407394d2 0x280400e42099056 0x8dc1c48052846f 0xa8e41582e91006))) (q (q (w 0x7bc2bf89b50f95 0xad60ea805309ce 0x1f8c23781430a15 0x3242d98573056a) (w 0xf94218841106e2 0x10a453a888504b6 0x1f94033831f0696 0x14c16f84e50ef2)) (q (w 0x744018883065a 0xd9e0ed86e2856b 0x59c04881ab084a 0x124c26c85230cc2) (w 0x142c3f3814b0afe 0x30405d846f0ada 0xcb4261847900a6 0xd9c1124389803a))))) (q (q (q (q (w 0x19840b38091121a 0x6e42bf812f0a46 0x123c3f1850b0fce 0x14c26e84350912) (w 0x124a0dcc4c308f2 0x6f43f181050a0a 0x7bc3f1410580a6 0x59c048842503e2)) (q (w 0x1234273857f025e 0x75426c81050a16 0x130c23c83890372 0xb7c1bf84e50ef2) (w 0xb3415a8883065a 0x19c00e88031212 0xb02097c2a300a6 0xa8e42c822585ba))) (q (q (w 0xd9e1608255087d 0x29a442c83730546 0x8dc00e8053025e 0xa8e1b98366825f) (w 0x142a1b3c5ad1345 0x124426a843504c6 0x14c16f846d0452 0x16aa131c01d00ce)) (q (w 0xc1c1a582cf04b6 0x233c306893e8863 0x20ac534875705d2 0x4bc11b806700a6) (w 0x1ef4167443f8a3a 0x124427384d910f2 0x19c41e822904c6 0x14c46782370b42)))) (q (q (q (w 0x10fc00e88bd056e 0x10c439b4263825e 0xa4c03382630e4e 0x26ec00e8521025e) (w 0xba411242638a42 0x741b98263044b 0x412131c43f046e 0x114c28581b909b2)) (q (w 0xf8c1b385df0886 0x1e9c19683770712 0x10fc149834b00a6 0x1f94033831f10b2) (w 0x7409785a109c6 0x158c4678743046e 0x1f9421882630a46 0x740338263063e))) (q (q (w 0x22da033c12f0526 0xad4272892f08da 0x4bc029882b10b2 0xba4494406780ce) (w 0x19c00e837314d2 0x6e61ee8066820b 0x41403382370449 0xed43ba82c0844b)) (q (w 0x8940dc80530b42 0x8dc0978067020a 0xbac42c401d803a 0xa8a033c01d05da) (w 0x29a4033805300e6 0x226426d407390b2 0xf6453284ff0fee 0x14c534885900e6)))))))) (q (q (q (q (q (q (q (w 0x754212407380ce 0x130c49784df03de 0x2a04415857f0fc6 0x4240c6818b0122) (w 0x140c27f84950922 0x14c27284e7003a 0x416039847900ce 0x298c26f82090a15)) (q (w 0x14c24a818d0fc6 0x4141ec882b031e 0x426039801d00ce 0x135c0df83270669) (w 0x1f8c12c84db09be 0x11bc236850509fa 0x20ac0c788cb0212 0x14c00e810507b2))) (q (q (w 0x416039880300ce 0x26144b885e10219 0x62c24585af0122 0x96c18f822906e2) (w 0x11b43f182cf12f2 0x19c273845308de 0xd2c40184e507ca 0x63c02987e5020a)) (q (w 0x426039801d1056 0x25e400d87c70599 0x96c3d4401b859e 0x4362ef85d50806) (w 0x94c086892b088d 0x2441f181190036 0x24bc0c5841909c6 0x175c08484950922)))) (q (q (q (w 0x139c00e882b0afe 0x200c033805309ca 0x74164810500e6 0x4145008a3f00e6) (w 0x7603380731006 0xf6a029c3b507b9 0xbdc30140678772 0x4163ed860280e7)) (q (w 0x426489898d07c9 0x11bc4ef84b7057d 0x4be47f850a821b 0x1423680f70d59) (w 0x53c4978a2d000e 0x4241fd84b91106 0x258a07bc91d10c6 0x13f426d418f82f2))) (q (q (w 0x1fbc52841b98922 0x17540e884028413 0xf8c20c801d0c4e 0x1c27280050bd6) (w 0x822003c775086a 0x1c52c4209813a 0x1e2c781b9086a 0x1d0437487970ccd)) (q (w 0x34c4ca86ea844b 0x21d40034237880e 0x98e183838c800f 0x140c11488e5059d) (w 0x11b412c848b037e 0x12e426f87750866 0x8da0dfc1b9000e 0x189c112825b0baa))))) (q (q (q (q (w 0x5b44668091059e 0x3bc0df849509ca 0x7426b88c104da 0x7bc12784350832) (w 0x1c25c84df037a 0x1e07b84e70372 0x7437c86330d01 0x4ba0dfc7990373)) (q (w 0xb944418949096e 0x8de0bc8864844b 0xfec4bd426d803a 0x252404a87988547) (w 0x1e6204ac01d14a2 0xc2a442b5803a 0x241048152856f 0xada002c01d000a))) (q (q (w 0x2dc002420980ca 0x6f40fc80610412 0x8240fc400583aa 0xf5a01ec0c1007a) (w 0xe5401e809503ea 0x4bc1128395037e 0x235c24781d5000a 0x161c47f84db09be)) (q (w 0x740ab81790546 0xb9417482ed05a6 0x139c53284e505be 0xf60018856800b) (w 0x123c0b4894f140e 0x1404882a309b6 0x1bc293400589ca 0x1bc2a44095853e)))) (q (q (q (w 0x139416f806b012a 0x1607b8007000a 0x17b204ac09902a5 0xd0207bc48702f2) (w 0x5dc0c741bd8b62 0x7e640d8672837f 0x1252104c01d0f01 0x20e416442bf85da)) (q (w 0x1fc3ea42c185f6 0x23c32e806105cb 0x1f401142f78046 0xbdc193c67d063f) (w 0xf1436987ec85ef 0xd9e1cd83d0866b 0x13821b9c5870d21 0x143a1bbc4db100e))) (q (q (w 0x5e447e43898bc2 0x9ca212c4550a26 0x139c0234273803a 0xbdc2f783268863) (w 0x10d616d83d2864f 0x33655080cd0fed 0x5e20dfc521037d 0x39c0b5443f803a)) (q (w 0x19f4539804e81cf 0x10f43958479063e 0x5e402384e70c2e 0x20cc392404f803a) (w 0x10ac32a404f809e 0xb9218fc7f70762 0x10a4208840f002e 0x13c39380470e52)))))) (q (q (q (q (q (w 0x10ae0b6879285cb 0x122e36f848985ee 0x1b7c17b842b02cd 0x215c1f481688857) (w 0x203c0bc87a287d3 0x104c20c848d8986 0x10ac091848b09af 0xb942888a211066)) (q (w 0x1cac0278727008e 0x48c26b42e58862 0x13c39380470256 0x12240b3872b0a22) (w 0x1f62215c4310dbe 0x12842ed81c7838e 0x1e7442a81d90436 0x143c313818f0f02))) (q (q (w 0x1a7438f872507c6 0x5b4274872305ee 0x122e06481688913 0x143c20c879d080a) (w 0x48c392841307c6 0x7424481670256 0x13c39380470dbe 0xb9439184310e56)) (q (w 0xba438e41238856 0x13bc24a82d30f32 0x143c2f0844508a6 0x43c095872507c6) (w 0x1c9c17b804702ce 0x1cac00e8723009e 0x110c01484448827 0x1e042f081d909e2)))) (q (q (q (w 0x1c941f1850f031e 0x74209816d09d2 0xb9439181230962 0xbdc38f84310e56) (w 0x55c02382010dbe 0xa427483e48053 0x10643c54029808e 0x48e24a849102da)) (q (w 0xc9a172c1df0c91 0x1ca2193c49702da 0x19f411382250112 0xbdc1cd839d0e56) (w 0x1c74176863d0e42 0x161c38d834b05d2 0x11c0bc87990daa 0xa436386df05ee))) (q (q (w 0x1c9c174871d05a6 0x28842464225809e 0x13c1938726844f 0x1972193c72b044a) (w 0x1ca40ed800706fe 0xc9c2368793031e 0x124439086df05ee 0x13c393849702da)) (q (w 0x139c1134007844a 0x10a43948419008e 0x11e0278727000e 0x101a027c1790c11) (w 0x1064287879d03a2 0x1c8c36f80d3000e 0xa43638225008e 0x222c27d4007803a))))) (q (q (q (q (w 0xd341a8859c8053 0x161c3048594808f 0x89e00e860a844b 0xc9e28a83ad0f31) (w 0x822203c2130b2d 0x9bc1ee44138426 0x10c625486308857 0x16c4244c01d0d89)) (q (w 0x12c600e8626891b 0xa2173c2e7044d 0x12a43124029842a 0xb3c14185a089af) (w 0xde41ef4283859a 0x136e0b6818e89b3 0x1c121c4c389088d 0xabc23044e383ba))) (q (q (w 0x118600e8388855f 0x61404844ef8232 0x13f600e867289e3 0x7402a44ff8bf2) (w 0x2ec23786d080ab 0x15260d286c88a0b 0xa2a0aec17702b9 0x7bc17f88ef005a)) (q (w 0x253c4304563817a 0x2ac053c003014e 0xb44227829e8adb 0xb7c2478169140e) (w 0x29e053856d10ea 0xa2c14fca07059d 0x10a42b180a702d6 0x11a42bc40a7817a)))) (q (q (q (w 0x9be3bc826e8517 0x22aa16fc8430e81 0x6439a446982ee 0x158e2d287448033) (w 0x622b6c7df0911 0x7a251c4a3060e 0x27ea00fc003006a 0x1c722bcc84703e6)) (q (w 0x1b622bfc72d114a 0x4cc03c458f84fa 0x21240d183828b4b 0x29d41978287065a) (w 0xd5419f432d941e 0x287409688308b57 0x13822d7c06f1432 0xacc16745d7917a))) (q (q (w 0x28043fb42b385a2 0xba43ba87ef07ba 0x17be0bb854a8bbf 0x13622fac2530be9) (w 0x1e0c14644d985c6 0x180e28b89808bf7 0x10d2305c52114c1 0x14541b344358a3e)) (q (w 0x1a628d806886cf 0x20fa290c521112d 0x1444218451f8a3e 0x9be507826e8863) (w 0x23a200fc0bb003d 0x1dd4459460d8eea 0x113628d844c8c63 0x9c215cc24d0571))))))) (q (q (q (q (q (q (w 0x144c2d142718a26 0x145628a87b88a27 0xe228dc5110a61 0x4e444040398a32) (w 0x5f60be85608273 0x42091c51d0245 0x8bc06e4011812e 0x8f600e823c81bb)) (q (w 0x15c2034c4c300d1 0x95415c451d8a32 0x135e28884d68573 0x61a014c5170051) (w 0x130c0be418783de 0x46291801082fb 0x8fc348816d0fb9 0x11360ef844c8a23))) (q (q (w 0x145e4d080030ce9 0x9dc166453181d6 0x128c41a42778ef6 0x197a251c1f90bf2) (w 0xf4c1aa855b0736 0x1be21eac33707aa 0x7a438245619046 0x49c0b345718cb2)) (q (w 0x138e27186da8b47 0x18f637681dd0ed5 0x1c1a32ac1dd0c05 0x19d641b86790442) (w 0xbac4ee844b1501 0x35c1ec444b90be 0x17d445a88d109b2 0x171206bc42905d2)))) (q (q (q (w 0x190226cc32b0ef2 0xeae1d586810126 0x183209ec27b0279 0x25f2281c4910a06) (w 0x20922e2c42909b2 0xc1c35b45378a6e 0x1bac44387668beb 0x63e00e818e8cfb)) (q (w 0x1fda34ec2130d11 0x165a35bc3b90d0a 0x76c32f46c78232 0x192c06687468d93) (w 0x23c04980970cda 0x27432546d18eae 0x7a4327464b8e8e 0x3f407a84048dbf))) (q (q (w 0x25b415d8286880b 0xa2e129828a8577 0x1c6e32780970cc1 0x1c6c04d808f0d01) (w 0x1c041f186fe8e3b 0x1c9646286ea8e47 0xf2393c3530da9 0xf60b585f3002e)) (q (w 0x1552394c1190f5d 0x1b4c1ee472b803a 0x2134030855e8da7 0x25b407f8a488abf) (w 0xa7416840ff939a 0x1cbc512871e8eeb 0x19ca38fc3f307da 0x75417f44a38946))))) (q (q (q (q (w 0x1d14365874885ff 0x16c419e477b8df2 0x8ec0b6838e8f03 0xc071438f847e) (w 0x1e0e4f4893081c7 0xd5a094c0030251 0x11fc014435792d2 0x17ea23fc6350f32)) (q (w 0x42c21d478b8136 0xc7427a410b8822 0x86c2ce84b30c92 0x5e430b85870472) (w 0x5e42f684830842 0x79c26587f8863b 0x1ac2e444b383c6 0xf3c23d84d68997))) (q (q (w 0x13da1e7c1790b82 0x19c4341847b0436 0x6d444f447b81fa 0x1eda27ac4f7090a) (w 0x115422e8693035e 0x29bc311847b09ea 0x1e6c26680fd0842 0x12a433d86710d06)) (q (w 0x185c30485ed074a 0x1464313885502f2 0x6bc1ae84b2835f 0x1a0c0bc85ed0c2e) (w 0x12a428c867b0ce2 0x18bc34641af874a 0x31c10d842488f7 0x108c3138855061a)))) (q (q (q (w 0x5e430484cf1466 0x188c40c85cf0b4e 0x11ec1a9835d14de 0x15141d283a9035e) (w 0x146433d86710d06 0x1a0434684a909da 0x1a4c0d887b6835f 0x14642678a330846)) (q (w 0x166c259845d0952 0x17b430b885508b6 0x5e4313861909ae 0x146433d86710d06) (w 0x18240d8c4a90a26 0x14641ad835d02f2 0xc360d786810d1a 0xc340bc83cf0269))) (q (q (w 0x12a428c8681035e 0xc0c33f41358d1a 0x14bc2e880c70e9a 0x135c0da845d0d26) (w 0x19ec33886830c32 0x3f425485130a32 0x1e6c28c84d1099a 0x1a3428c804f0952)) (q (w 0x133c1178486809f 0x6be28c842104f6 0x6bc0d883151139 0x5e430c85ed0c12) (w 0x13b428c804f0696 0x13e09a868d0952 0x19fc1cf83a10b39 0x18b421084230436)))))) (q (q (q (q (q (w 0x19ec338868309e6 0x19fc1cf8692835f 0xd2c31784cd03c6 0x19c40d784f707b6) (w 0x185c30483950cf6 0x4d4027851902f2 0x1052027c68d0952 0x28b44e6413584d6)) (q (w 0xacc12c41af8aca 0x1fa436585be8363 0x9ac4d881b08437 0x16e42d683408363) (w 0x59a13dc307071a 0x126c03b4147828e 0x1eb42f08455088a 0x24da159c215084a))) (q (q (w 0x76415482b304fa 0x212c30786b30906 0xc842aa85910f5a 0x11540148215084a) (w 0xacc04380908053 0x1ae4014816d02ee 0x11e416287550e2e 0x72a014c7050ece)) (q (w 0x15cc01481d70336 0x1c1423c82c50aaa 0x7a41af881e8053 0x10ac3e940878136) (w 0x8dc2a6813c8337 0xeb43628515064e 0xb1615584628567 0xf7a181c1df0399)))) (q (q (q (w 0x25c30342838506 0xb440188856861b 0xa7e14f81688643 0xb741634327892e) (w 0x9be13783c8858f 0x8de00e84c7046d 0x16640d083050949 0x11c42f185e50a4a)) (q (w 0x4fc07d847d08ca 0x98413c8027001a 0x15542b48a0302c6 0x19cc2fc850f0f3a) (w 0x6861f18389054e 0x1ed216ec07f0099 0x195c03d864f0426 0x1bc16e8659003a))) (q (q (w 0x187430142dd809a 0x1ec0554305842a 0x165c119826086b7 0x1b403d865286bf) (w 0x540a482d08713 0x1ec1c4865d0ca6 0x1c6c29186c50b76 0x8d425a41498cc2)) (q (w 0x52432f42358466 0x197c1ac87388713 0xe3619f8341060e 0xe96082847712d5) (w 0xf1408287f706e9 0xea627386fc86eb 0x2642142c2850821 0x95c1df43c590aa))))) (q (q (q (q (w 0xf26225892704aa 0x1e542a88617128d 0x119a0bcc01d02f2 0x7407b43cf803a) (w 0xc1c254874c81ef 0x116c3124415803a 0x164a1d0c01d0742 0x13940fd4421803a)) (q (w 0x8fe00e823e83f7 0xf4211cc01d0471 0x7426843d1803a 0x109600e84d28847) (w 0x1212215c01d099d 0x7427d444b803a 0x119600e848288c7 0xf4a233c01d09ed))) (q (q (w 0x7427c43d3803a 0x8ee00e823a88ef 0x192223dc01d090d 0x742874483803a) (w 0x78600e81e0890b 0x1b52156c01d0559 0x744d74487803a 0x126e00e874a892f)) (q (w 0x2c2259c01d0e99 0x7401d40b1803a 0x98600e82608077 0x7f2191c01d0645) (w 0x742cb41fd803a 0x133600e853c896b 0x122267c01d0f69 0x743f04049803a)))) (q (q (q (w 0x134e00e856689a3 0x54a23ac01d08e9 0x740424153803a 0xe4600e8390810b) (w 0x229226bc01d0aa1 0x7404a44f3803a 0x13d600e8548812b 0xac227bc01d0c65)) (q (w 0x741ea42b1803a 0x13e600e851087ab 0x7e227dc01d0afd 0x741b741f9803a) (w 0x101e00e840686df 0xb92287c01d1119 0x742fa42e5803a 0x144e00e867c8a23))) (q (q (w 0x1b1a26dc01d09b5 0x740434519803a 0x11fe00e847e810f 0xc72251c01d0945) (w 0x741c7431d803a 0xace00e82b2871f 0x1c9a186c01d0619 0x740d04523803a)) (q (w 0xc1600e83048343 0x57200ec01d06bd 0x1bdc39b87350232 0x14f621f858686bf) (w 0x12c22a2c21304d9 0xe6c15a45498a66 0x1fc03689aa8aa3 0x159e0ed826c8aab))))))))) (q (q (q (q (q (q (q (q (w 0x241a2bfc06f1011 0x4b42f945939002 0x15244da40038006 0x26ac01881668b2f) (w 0x15240e64599915a 0x63c0b68a128b4f 0x1942cb80808b73 0x3242aa85b900f6)) (q (w 0x7940c745b99126 0x73c06488928bc7 0x194c32c81a50a92 0x1554032815103b6) (w 0x17960d284208a93 0x5442a485b90d36 0xf8c53841518aaa 0x15a43954549890a))) (q (q (w 0x1c0424d86fe8b73 0x6940ee84208beb 0x1bdc39c86e10c0f 0xd24011461d89ce) (w 0x79c212834b0672 0x129425582fd08e6 0x74c0d681990032 0x1cd41f184e70b86)) (q (w 0x1cb20d6c25b09ca 0x63c1a583cd07be 0xb4c0d681d5084a 0x280c23d82750192) (w 0x106c22c84571222 0x1f2439983c107c6 0x1cd41f2816d108a 0x12143ce884b0e6e)))) (q (q (q (w 0x12c43c384fd0bf2 0x6b627284e70e72 0x1ccc20d848b1405 0x1cdc39a81ad0aae) (w 0x139439c84850f3a 0x66428741ad8c3a 0x18741af80c903a6 0x15a439a81ad0122)) (q (w 0x139427386f70e56 0x9d425584728333 0x33c2be84571222 0x84410783e30072) (w 0x42c1e787330782 0x5dc064819903aa 0xf940d6809106be 0x15a42c887370e6a))) (q (q (w 0x12143ce884b0e56 0x1bdc39c84b10f0e 0x280a085c4e509ce 0xd7c04841998836) (w 0x1bda0d6c0c901ca 0x119213ac4e70bca 0x81219cc44b0b1e 0x5b40b2810f045e)) (q (w 0x13d21a4c4e70dee 0x14bc302831b0882 0x75c1a4846508b2 0x104420c850f0122) (w 0x9d40e780c901ea 0x1cbc35083e509da 0x42c26187370e6a 0x1cac29c8573034a))))) (q (q (q (q (w 0x13f42fc84851096 0x3d627386f709ca 0x142421b89f50121 0x137426f8419051e) (w 0x12143ce810b0e6a 0x3d43998019094e 0x139427e85f9034a 0x72a07ac4e70dee)) (q (w 0x1cac2b980f503aa 0x3d627386f7034a 0x8fc0f0852d0665 0x19fc019863e84eb) (w 0x26e404780990e5a 0x7cc32f82750067 0x6425384dd03aa 0x1cbc350873109da))) (q (q (w 0xf8c26184e70dee 0xca00cc4e50e6a 0x9b2019c65f0e62 0x12142f0823f1412) (w 0xcce031803284eb 0xa8401183010b35 0xeba180c5d706d2 0x121c15483190586)) (q (w 0x7ac180872d0f1a 0x154c059852f0aea 0x2444f882d70266 0x129c06484b306be) (w 0x138426e85c30696 0x67c199827503aa 0x107c20e89850032 0x1c2c39884ed0832)))) (q (q (q (w 0x130c39b872f0d42 0xf8c07a86e10216 0x15a421f85870e6a 0x139427e85f90e56) (w 0x61a00cc4e70dee 0x3cc06c40bd817a 0x4cc0f0823f037e 0x7cc16b865f0066)) (q (w 0x2f42e181d503e2 0x280c20180c9001e 0x12142c3879d0032 0x1a841fe843f07c6) (w 0x139439b87350e5e 0x1b8408584e70dee 0x5a4048401981ea 0x6fc0b4c16d01b3))) (q (q (w 0xcc0ea8737031e 0x42c07a86e103e6 0x1e3c1b98090830f 0xcc0c381ad01ca) (w 0x139427381d503e6 0x3d4370810b0e6e 0x6b2019c0190e66 0x1b8427384e50b72)) (q (w 0x61e00c873301ea 0xd2c1a2856d0045 0x105c2e1825b0376 0x643998033030e) (w 0x139c08580f50dc2 0x142a00cc4e507ca 0x1e0424440338ef2 0x142436d40f5860e)))))) (q (q (q (q (q (w 0x522085c7010dfe 0x61e52881498136 0x89a0ddc06d0b6d 0xc6a0f0c6f90b1a) (w 0x69428742758c02 0xb5e03d89ec8587 0x1bbc37881e50c5d 0xc661da83808603)) (q (w 0x1b8a199c2210c31 0x18bc28a81e506d6 0xd1637786770696 0x18da173c34b05cd) (w 0x1a5a046c08d11b2 0x25c173434980da 0x23413642e78cee 0xed41b582dd03ca))) (q (q (w 0x84c17386e306d2 0x1bc41a486db0cee 0x79404b826c811b 0x22e44bc83650dc6) (w 0x1b6c33b82130dce 0x25c28a42e78692 0xb9c04686770696 0xb7404783448693)) (q (w 0xd24371836906d6 0x23633b82e7011a 0x1b84003834b01e9 0x1b9c4eb408d811a) (w 0x3d400342e7811a 0x1b841a58361068b 0xd2637383dd0ffa 0x1de41dc83b70601)))) (q (q (q (w 0xd2c37382e70692 0x20bc0c742e7811a 0x8dc263859d0422 0x142a11bc4ab095a) (w 0x18435843018c56 0x8e629e82388693 0xe5403284f3000d 0x25c37186e11542)) (q (w 0x195c04986370dce 0xd241afc677011e 0x2a1404c86368693 0xd2432b835f0dce) (w 0x26c371435f85ce 0xd261a4865706be 0xd7e17386e713a5 0xd862c4881508cd))) (q (q (w 0xdae1db862113a5 0xdce37c858d0569 0x120a17cc2f91325 0x10840d287050dea) (w 0x13ec27983088703 0x6340a5850b072a 0xebe003846f12b6 0xe0606181050701)) (q (w 0x277c1d582f30365 0x30c06084bf04b2 0x1b4434641b388de 0xf060d281f885e7) (w 0xafe1d5818d057d 0x30c082846f13be 0x129c1d78381094e 0x71406181050702))))) (q (q (q (q (w 0xa24281850a820b 0x11bc4ef822b051e 0x140a144c0c11122 0xcac18c8259051e) (w 0x134a18cc0c30ef2 0x142c0a584930832 0x224414482f30632 0x11bc06081050696)) (q (w 0x1c72082c4e709ca 0xe94115814b80ca 0x1adc28543198186 0x41406183a48657) (w 0x252414089508703 0x139414481ed0776 0x3040c6814d0756 0x2da0f6c46f0186))) (q (q (w 0x9a200fc065003e 0x9a6060850b1122 0xeec1d58517003d 0x14141f281b304d2) (w 0x11bc0f684e512b6 0x41418c8381003f 0x30c1d2801e820b 0x6ce0ee82f2803f)) (q (w 0x63401a802d02a9 0xd4c07a403588de 0x2dc01a864b0612 0x7c003887f00c2) (w 0xdd40e28105102e 0x7e08280c310fe 0x7c082822b0365 0x19e404b86f8803f)))) (q (q (q (w 0x4162808a9c806b 0xbe20aac46f057d 0x436237810d0866 0x63603d8061016d) (w 0xf5a0d9c065000d 0x7c0aa810d031a 0x7e061801f020a 0x12dc0d183011395)) (q (w 0x11bc06183b90a16 0x1ca43a041058456 0x121c2b486f90e86 0x61404881fb0e56) (w 0xc0447582d302da 0x2ec0e2834b09aa 0x139c28584b7003e 0x614524410d88de))) (q (q (w 0x1205dc0bb12da 0x8ac272810d821a 0x16b450f4155820a 0xd2c4bc84b1044e) (w 0x5541ca83bd000a 0x41600f80c3020a 0x55608284e50511 0x25220c6c28112a5)) (q (w 0x13941f2818d0186 0x19443f418d88de 0x1fec3bb41a38842 0x48c19a82d30df2) (w 0x14441e084e30cb2 0x7c06181c5060e 0x142c08284a709ce 0xcdc237822b031a))))))) (q (q (q (q (q (q (w 0x1cb41a9877683db 0x77409182d300ce 0x129c0aa801f03da 0x11bc115818d0a16) (w 0x48c49680068247 0x12fc1948155038a 0x63428581050182 0x7e2060c46f0456)) (q (w 0x6940d18007060e 0x129c06087390e0a 0x139c0e2818d0a16 0x306082822b08de) (w 0x1e4c38287290ec1 0x1cac2c885690a26 0x117c282809102da 0x71427384e50182))) (q (q (w 0x2082060c105003e 0x1a2438084f70426 0x5940648596820b 0x82c048810f030a) (w 0x139c27281050586 0x48e0d2801f0182 0x794091857b09f9 0x16343614123838a)) (q (w 0x7c09187050bbe 0xdca091c4e70182 0xdd426d849505a6 0x11bc06181c509c6) (w 0x48c27380c1003e 0x55616180908247 0x4940b34165830a 0x124c161809107d2)))) (q (q (q (w 0x1394237812302ca 0x48c43981048247 0x139427380c1003e 0x1c0410984ce820b) (w 0x139427380c10d12 0xbbc1f3810c8247 0x11bc24a84e5020a 0x1426a8032821b)) (q (w 0x125408280c3028e 0x48c0aa846f0926 0xc6a019c12302ca 0x14bc30085db038e) (w 0x48e0eb81d90aa6 0x12dc1d888bd025d 0x43418682590df2 0x256c24a820d05a6))) (q (q (w 0x215409184db04da 0x1bfc39184b10baa 0x19e437d86990dee 0x41426180bb0066) (w 0x11e427384e507ca 0x4cc06181c509da 0x7e060801f08de 0x1472019c17102bd)) (q (w 0x26c50f40c186a6 0xd54279872c820b 0xee41ca82f70712 0x4342468104821b) (w 0x1792082c3b90712 0x1bc1a4410d83b6 0xe242738561021a 0x1a12082c3b9020a))))) (q (q (q (q (w 0x12a086c665011e 0xa4417880410056 0x17c38e810d00e6 0xec41da810d0fee) (w 0x121a015c1050e3a 0x1b8c1a5834905a6 0x7441b8404185ce 0x25e400380410dc2)) (q (w 0xd2c25885ad0dce 0x7941b283448083 0x1b841a580410dce 0x120c13e82368097) (w 0x1a54372804b09a6 0x1bbc1cc84870dba 0x185437884e70db6 0xb9c37182270082))) (q (q (w 0x10637083490696 0x15fa025c0f50dc1 0x1ce046806d00f6 0x23403982d70705) (w 0x104129824d05ce 0x1ce4fa84bc8083 0x8c4087895f0391 0x12c4299882509ea)) (q (w 0x2360d284fd0af6 0xf92082c1f500f1 0x8444c8410d8256 0x4ae29b85f0821f) (w 0x6ba097c1db02a5 0x614197891d0382 0x75411f41338312 0x55618383c2828f)))) (q (q (q (w 0x8ea0afc10906ed 0x6f4244416583ba 0x61603f89aa82cf 0x614073810d1235) (w 0x98a086c09101cf 0x1d42fd41858746 0x229c40a84fc80eb 0x63607a87308313)) (q (w 0x15220d1c5550121 0xd2c0c641bd88aa 0xf8c20a875705ea 0x1afc1fb825714b2) (w 0x314061869f0e62 0xe541ed41c7817e 0xd2c5328a2b08ea 0xfd4207825b06e2))) (q (q (w 0x30c05f86bf07ee 0x16b40e38307018a 0x1a7c39884b109fa 0x71e05f80c50186) (w 0x71c0e8c4e90e9d 0x1a7a0e3c4e700de 0x2fc06280c3031a 0x1d6a0c6ca650696)) (q (w 0x83410a82130656 0x7b61fc83fb04a2 0x20c03380750709 0x142a033c25704a2) (w 0x19c11684f3072a 0x1cc41fc83fb09d6 0x31405f80c30d3e 0x19e21e81c7031a)))))) (q (q (q (q (q (w 0xe7c0cf835708cd 0x7e43c388150b0e 0x12c427e843f0c32 0x1d6183870f0d52) (w 0x64411c807b05fd 0x124450782fb02da 0x10c434280750ea6 0x1d3c27286bf1456)) (q (w 0x7b41fc83f700ce 0x1bf40c68757060e 0x314061869f038e 0xe1a033c731017e) (w 0x5b40ba849905f6 0xfdc06180bf018a 0x1bc033407587f2 0x5dc03a875280cf))) (q (q (w 0x754423840a80eb 0x63606180bf018a 0x71e3d9837d14c9 0x19c37381ed099d) (w 0x18bc464847483db 0x13a435f8a2b0e9e 0x6340f686fd09ce 0x19c0e3875709fa)) (q (w 0x314061869f060e 0x1bf20c6c731017e 0x1f426441ed83da 0x1d43c981fb80ca) (w 0x1b9c0f685550122 0x63403381c70eae 0x154404e864280cf 0x124450782d30316)))) (q (q (q (w 0x19c39f83f907ee 0x31406180bf0d7e 0xbb40c840758e62 0xfe41fb8491141e) (w 0x1d603a80c3017e 0x2420c6c7d7047d 0x13943a781c78a32 0x27410441ed80ea)) (q (w 0x283c0b6818b0c86 0x7b6033873f03da 0xac03d80610d59 0xe5428182d3056a) (w 0x84c28584e50d0a 0xfec12881ed041a 0xfe41fb825704aa 0xea403a80670e7e))) (q (q (w 0x1c4042402b80ea 0x1cfc1fb83f50f9a 0x61a038c02b00ce 0x30c06280bf00ca) (w 0x96c2c1407580ce 0x29944a889b10eae 0x95c03a82270696 0x12c42ea80670e7e)) (q (w 0x1a7a0c3c02b0ea6 0x2fc1ca818709e6 0x2120c3c0c3018a 0xfd43e6857901c6) (w 0xac033873f07ee 0x133c37341ed89ca 0x61c285820d03da 0xfe437e84e50e9e))))) (q (q (q (q (w 0xac00c833707f6 0x211c038840a83db 0x1c8403a823b03aa 0x61c285820d03da) (w 0xfe41fd843f0b0e 0x6406180c5017e 0x1c601584e50e9e 0xa54292830b09ad)) (q (w 0xf8c06784610a52 0x10441ca800b14b2 0x15a4064850b0f76 0x984106820f0422) (w 0x5dc08c81c70e56 0x643a780710122 0xfac1fd83f509ca 0x1c3c35483f907ee))) (q (q (w 0x1d4c06180c5017e 0x5e2038c6fd0056 0x854033873f0736 0x30c37e80710d7e) (w 0x1c639880c5017e 0x13ca03ac39b0e61 0x139c03841878736 0x71c03a86be838f)) (q (w 0x31406180670e7e 0x6240e84067817e 0x1a140e386bf0442 0x1d4c06180c5017e) (w 0x1f403380710056 0x19e066802b80e2 0xc4a038c1bf0e05 0x1dcc11e4075868e)))) (q (q (q (w 0x30e190816a817f 0x22c2062c19507b1 0x33601587fd064a 0x3120c4c30f07bd) (w 0x3340c480cd0686 0x3364228196818b 0x22da0c4c1d503a5 0x1fa20cac31104a6)) (q (w 0x267c4d488e109ca 0xc4c0368195053a 0x31614980c505fa 0x1d6062807505a1) (w 0x1fd2062c02b04b1 0xac3fe41958056 0x71e01588b8832f 0x22f20e8c02b0f49))) (q (q (w 0xac49c41d38056 0x89e015897883db 0x220a115c02b06fd 0xac2d0422d8056) (w 0x93601583b6846f 0x289a128c02b0859 0xac00d42558056 0x95e01583348037)) (q (w 0xc7a12cc02b117d 0xac28342698056 0xa2601582e084fb 0x186a148c02b0ac9) (w 0xac13b42b58056 0xafe01584d884ef 0xa2a06bc02b01ad 0xac141428b8056)))))))) (q (q (q (q (q (q (q (w 0xb5e01585c48507 0x1b4a0d7c02b035d 0xac54e42e18056 0x9be015826e85cf) (w 0x10a177c02b1415 0xac0c940438056 0xbc6015836a8327 0x4ca039c02b00e5)) (q (w 0x13bc048402b8056 0x4ce3798249048a 0x89c03ac0751259 0x1c3217ac7f105e7) (w 0x24743e9871706a6 0x14c4384833b0696 0x122425985b1094e 0x92412183e501ce))) (q (q (w 0x39e21e81c5048e 0x12942fe85b1020d 0x1bcc1238249034a 0x32424b410781ce) (w 0xba41eb81350cb6 0x5b40c5848f00ca 0x9ac0368599059e 0x39c09981070e12)) (q (w 0x41e10a882481cf 0x13fc1238249111d 0x4cc27486f28267 0x39e0738713026b) (w 0x1212099c1330de5 0x1f3c3d842f98f3a 0x12c42ea84030832 0x7740ed87170cb6)))) (q (q (q (w 0x39c38882490486 0xa0431842fd83aa 0xbf404e823e8503 0x5b439585910b5a) (w 0x1c34176863b0926 0x100c20c849105d2 0x114c12184b10baa 0x92424285e10886)) (q (w 0x39c38881350e26 0x139c38c40e7848a 0x91424285e111ce 0x39e07387150492) (w 0x39e07384e90e25 0x4ca090c1370241 0xda403a40e781ce 0x91c12181668267))) (q (q (w 0x59e16381c6826b 0xc120c9c19307b1 0x1bc36e41c78696 0x4d438440e781ce) (w 0x129c4b940e781ce 0x4d60fc842101ea 0x10d20fcc4bb0189 0x11c20c6c09d031a)) (q (w 0x4fe09f817702e2 0x1bb43b586550e05 0x18f413642438eda 0x91621f85870c16) (w 0x146a0f8c1f113e1 0x1d9210bc3ad042e 0x34c181424787c6 0xf6c1d981968493))))) (q (q (q (q (w 0x14c12c419787be 0x966073887080a7 0x166a163c0e7069d 0x39c2ce42fd81ce) (w 0x6073800085ff 0x15a180c0e710dd 0x39c06e405781ce 0x46073801081bb)) (q (w 0x4f2023c0e7008d 0x39c18e413d81ce 0xace07382b28607 0x522073c0e70341) (w 0x10c1734149878e 0x6860d4850e8087 0x82411d81810535 0x216a14dc72b0b22))) (q (q (w 0xbe45014305875a 0x122424e878085f3 0xb960ef82e50842 0x774211849d0395) (w 0x1fc03d86748613 0x87c0f385288617 0x161c3668209031e 0x208411e430f887e)) (q (w 0x4e00989aa8623 0xc4e03d80611355 0x152218cc39b0559 0xacc10440e781ce) (w 0xffc25042b38442 0xaec113891c863b 0xaec113832e863f 0xaec0e0831e8577)))) (q (q (q (w 0x153c22686588383 0x77c28e42bb8e0a 0x44408b805683bf 0x1cac29c8207096a) (w 0x1a3c027868a80af 0x45e0698596809f 0x8c40ec875500ad 0x21ec048405783ba)) (q (w 0x1940a489a8863f 0x52c0dd814b00f6 0x52e04c86388293 0x1b400480990099) (w 0x19402f41bb80f6 0x213404841bb8376 0x1a3430c868e8643 0xe5412a8675011e))) (q (q (w 0xf7c1b4805307ba 0x524175806505ba 0xa43b740538376 0x133c11885e48053) (w 0x12a410a84668293 0x95629782fe8377 0x14a0c5c18b0121 0x76c2d3405383f6)) (q (w 0x2442cf804d01a6 0x2bc40489ab01d6 0x136037807b00da 0x1a24030807b0bd5) (w 0x25e1e38331012e 0x3ae243837b09a5 0x126a0fdc5730395 0x214a17fc00b001a)))))) (q (q (q (q (q (w 0x75413640f981f2 0x37e06f8090864b 0x9fa194c2150acd 0x844444427f842a) (w 0xcc620087408657 0x14cc2d683090679 0xc6438343098f0e 0x209219ac6f90dee)) (q (w 0x3843e44337845e 0xcf6087823c8677 0x1bdc3fd86150e0d 0x13f42bd81068687) (w 0xd161838430820f 0x58e0b185ef02c1 0x1c1a191c3230ea9 0xd1e38284e30c5e))) (q (q (w 0xd9a1a7c0a91341 0x174a1abc6f90ff6 0x8a16dc18105b6 0xd961a5835300ea) (w 0x59a1b3c3b9124d 0x11920b3c07504d6 0x19da135c3ef07e2 0x1dba1b4c35f0a8a)) (q (w 0xcec048436b820e 0x20c4018887a8677 0x45608a82048063 0xdce050815d0d69) (w 0xa631e81dd0051 0x2420c6c1810319 0x7740e540c38186 0x12c429986e9034a)))) (q (q (q (w 0xd74152824a8397 0x121c29187a1062a 0x1182125c2d30512 0xc6c10184450a56) (w 0x84429785e90c0a 0xa262588855041e 0xa2407d80f305f1 0x3ce1f1826d031e)) (q (w 0xa9634382570ccd 0x1a0c1f1811900b5 0x16e34486870ce2 0x1aac23d81410589) (w 0x106c0f181e7045e 0xb1c253879a8283 0xee422984570a16 0x1b7c35580230166))) (q (q (w 0xb7433186510cce 0x8ea0f1c6690cd6 0x24211dc45306c2 0x18a448440e381c6) (w 0x1c1a162c2e90f56 0x19e31c865900ce 0x8fa062c4b70189 0x1544383417f82fe)) (q (w 0x7640bf423f8dee 0x129c11d896c82ff 0x2474015821503aa 0xae02086f1065e) (w 0xd3a03bc0770ec5 0xd8c0d8423b815e 0x164a0d8c3fd00ea 0x1db416ec3070746))))) (q (q (q (q (w 0x196217cc7370d16 0x25c3a142e585ca 0xc56149803a812f 0x39a18dc2ed064d) (w 0x97c12c41bd837a 0x107c0d3819d037a 0x34c08581cf0bea 0x1b6c37f86990df6)) (q (w 0x12c42ea85330e02 0x97e147860c837b 0x1c0c32c81df0e09 0x429f41df8dfe) (w 0x4c44a4001808a 0xb4c49588ec8027 0x8fe37b823f0e0e 0xa3e37b83570e0d))) (q (q (w 0xb601e802d0025 0x18e438386c10e05 0xc4d5403d8dee 0x14e40cf820a864f) (w 0x684180419f8e56 0x111c22c8295033e 0x177437287250a92 0x17320d0c6e909fa)) (q (w 0x1dfa105c00300c2 0x6c214ac34b00ea 0x10d431c430186da 0x1cea1a7c7030b1a) (w 0x27aa0aac66f02aa 0xc742154295852a 0xc760d284a9136a 0x77a1abca05064d)))) (q (q (q (w 0xa2c17741df8f86 0xb9438242ef85d2 0xd7601182e58f86 0x268a057c0af1059) (w 0xe8406385cf058e 0x1c1437b84a9082a 0x12242d887030e0e 0x4b60968090858f)) (q (w 0x642093c1270121 0x5ac048419182ae 0x396072809082d7 0x2420c1c1830121) (w 0x55c0764125824a 0xd86309809081db 0x2421b1c8950121 0x17cc048436d9186))) (q (q (w 0xdde4d5809086eb 0x2421bdc98f0121 0x1f34048437f9062 0xe0e52a80908703) (w 0x6aa1c2c1571491 0x283404841ab82ae 0xe660ab88f4870f 0x2421cfc1570fa1)) (q (w 0x14ec04843a193b6 0x29e0538090874b 0x2421d4c1570a61 0x55c07f43ad8b5e) (w 0xebe2af809081ff 0xa12094c1290121 0xa7c048428582ae 0x2360468090853f))))))) (q (q (q (q (q (w 0x2fa039c0730121 0x246c04840bf82ae 0x5460a8809082af 0x242001c0030121) (w 0x33404843b18b46 0xc4e1898090819b 0x24218dc31b0121 0x82c04841f183e2)) (q (w 0xc601880908417 0x242009c0130121 0xb40484327864e 0xae0158090805b) (w 0xbda048c3570121 0xc1c09a42f780a6 0xd5e03087ea826b 0x31621780c509bd))) (q (q (w 0xd2c1aa8075000d 0xed61be886c8767 0x3620bcc3a302f1 0x5b43e080c901a6) (w 0x1cac3c981cb0ae6 0x1c0a0e5c1a5038a 0x30637c86ff0182 0x26d40c780c902d1)) (q (w 0x153a0b4c72b0ae6 0x30428e800700ca 0x1c1438186ff0df2 0xc9a032c1c509c6) (w 0x1841bb40c180c2 0x1921dbc09b0712 0xcc426941cb8396 0x27a40e6833f0136)))) (q (q (q (w 0x71419380610712 0x15cc0ee82f700a6 0xcc624485b10e56 0x77417b835302f9) (w 0x5f401f89b482fb 0x71439585730662 0x72c272806503ba 0x1961b58704807f)) (q (w 0x73201fc4e5007e 0x15cc0bec0d90192 0x1e4c39581cb82da 0x1e44399433183ba) (w 0x20543c384a9063a 0x16242c5856b0bee 0xdae32a82150b0e 0x77438381170ec5))) (q (q (w 0x19d4026828e822f 0xdac21f826d0b82 0x7742728331022e 0x13602687fa822f) (w 0x15ac2fb87870639 0x1d2432a85870b16 0x77408b86f90e82 0xc1db411789ca)) (q (w 0xc7606985a6851f 0x18ba198c1dd0ec6 0x34c0e6436b83ba 0xc760ee831c8777) (w 0xd4c272836b0661 0x71408b828f05ee 0xcc603086a6851f 0xd6c1768017059d))))) (q (q (q (q (w 0x1c74190818b01b2 0x714001833107ae 0x45c1478741063a 0x13940324017807e) (w 0xdec3f54017802e 0x9b40b6867502d2 0xfe27281dd0f26 0x9bc1644065874e)) (q (w 0x1932137c639022f 0x9bc3018117822e 0x1e4c136816d0cea 0x19412181dd02a6) (w 0x71421f8587007e 0xf7201fc4e5002e 0xa0e17480658506 0xf7449482b9077d))) (q (q (w 0x5240ef428f85d2 0x14c0e2832700c2 0xfe00b8283007e 0x21f438384a90999) (w 0x1cac2b9843f0c12 0x196175806483bf 0x77e27281dd03bd 0x26d432c8257051d)) (q (w 0x7740ef84e5002e 0x1cac2b9824901a6 0xbec322428f807e 0x8e40b681750336) (w 0xa3c37f8763042a 0x77c01f84e503ba 0xdec2e64017802e 0x82c43f403f82da)))) (q (q (q (w 0x714001803f0c1e 0x204201fc43f0b0e 0x13943b7803f14b6 0x1c140e2872b0ae6) (w 0x5b41604017802e 0xfe10a86350562 0x15cc0c7816d02f9 0xc4c04841758e56)) (q (w 0x77e06981ce82fb 0x9cc3d780250241 0x1282012c6990dfe 0x2642090c3f307da) (w 0x8444da820f0196 0xeec37f86af034a 0x75c01240cb879e 0x1c40bb822302fe))) (q (w 0x10fc2c386fb0e06 0x2642012c72b0ad2 0x814051811103be 0x32c11881d903ae) (w 0x65c1a50242 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1254459670602641915910),(1,1058472368484212782),(2,139104932995288),(3,14362787926),(4,79174099320848),(8,34155844189827211689476125),(9,128655343829038),(11,1117021915640709175),(12,16980508762),(13,9187532517478562922700),(14,265738219356995617),(15,139104395567159),(17,14362820694),(18,594280738954276581999108284448),(20,623996742056138865518175526967),(21,5111783787106088913442640075538464),(22,1053968769125629998),(24,70730683757550851753033774),(25,3991996744684384869592982791661288652735299618),(26,1008908581581832225),(27,1135043453593067613),(28,544997684231667760),(29,58830784905258),(30,871585958838818339249612865568),(31,6490985164274102570617903069388832),(32,14564114486),(33,136905372737693),(35,15052993577442018517068),(36,74962256289166179007397944),(37,100061464420406),(38,9150593969141586796602),(39,1135043461646614556),(41,1761313),(42,481918149437308975),(43,74955577788643125043142662),(44,136904298651801),(45,4036753423447950028777249575226029833590210588),(46,8117526762517462982796),(47,85772108693537),(50,1843345),(51,8301872570873602572304),(52,100614307520609),(56,8855274856800871374880),(57,128105185640494),(58,15503917271),(59,9298194897142962077738),(60,837768498281513018),(64,837755302798901281),(66,9150666050926625734753),(67,4464548958985185861649),(68,11806461172968749006865),(69,53330273763357),(70,32439284383777),(72,8671005644824580948014),(74,30789479899153),(75,128657893703713),(79,9262120995),(82,24830951459),(83,1121528814004248622),(84,11208310918),(85,11476746374),(86,12013617286),(87,1117024664486494342),(88,111234457600773039487164461),(89,14905419600110310195234),(90,11342528646),(91,11610964102),(92,12147835014),(93,75264524664630714949877933),(94,9335174029561080242357),(95,11806997150253546070048),(96,1058472368484327470),(97,128656149364782),(98,76473745618639723924390072),(99,194620672491619),(101,276896103710351851406237639370241577710650008780791841),(102,72542412189929220567334958),(107,1121528814138876129),(108,11812519982),(109,4612231007314721300512),(110,4237311745521495003116912528462460427499331618),(111,1121523314097201198),(112,1040455771220271273),(113,1053944579668107310),(114,127005875298350),(115,2515283741154743727621145616498722),(116,127005942538378),(117,72844274430684240670031904),(118,1035920284480225327),(119,1035927981128999046),(121,492749472769620044640562970988798953144352),(122,6107627607),(123,62129386946608),(124,1360118426701742121),(127,75264524664630714949877807),(130,75262495293066586417733690),(131,8389091383),(132,9335174030110903435433),(133,886435798775119776134115835951),(134,15503679534),(135,4125806661722728191423704295343737118507991074),(138,11585037196439035723821),(139,76171218979771849729081360),(142,1117024664487215319),(143,2515266397298923014271456770277404),(144,24831107122),(145,4126125166683064166212123992908129399002726434),(146,95119232557102),(147,129204227498030),(148,1035930730847363118),(149,29319808802404331378106397),(150,129204093018158),(151,247723820176318481),(152,8633913996085943459883),(153,136904701649111),(154,1121446340833239090),(156,7383589410300383433029353218596896),(158,386577386038335467288713041540026365902877),(159,37480722140563735369343010),(160,61147003124512628533347503399548428322),(161,1121528813870096557),(163,175934275977248),(164,3959873569),(165,837748699420696601),(167,1121528813870252205),(168,1040455773165379630),(169,30789479956497),(170,12618707937094636675159),(171,127008760717358),(174,1360149213027319846),(175,626472924403049035414726164632),(177,91282754872004453815599118),(178,1441218405239021600),(179,129208120254679),(180,265743168031801376),(181,11409866798),(185,13577348635934796931113),(186,30790016942112),(188,562999985227391005),(190,8671005644824580923438),(191,1441214006856851488),(193,97318390079534),(194,1558314196654546973),(195,68725987041367),(196,100617260679225),(197,132503030603822),(198,508960090381287441),(199,3758489632),(200,797231703320035375),(201,1139537714419007696),(202,16980385945),(203,15101264029),(204,13208413754460539248678),(205,132506252345520),(207,3959857194),(208,318542514434555572788670377964458587013159),(209,14429937710),(213,69520097645399546329890863),(214,747788327911663224066409816154),(215,9187564043223227007144),(216,136904701567176),(217,12215066710),(219,131953677172760),(220,96722330548270654896406560),(221,1711436585998581819),(222,579425458483194322510716289071),(223,62126165450784),(224,9187564043225575891120),(225,72846414743959527562477744),(227,940931153109499728501596971040),(229,1950089428668391470),(232,9150666051479267770566),(233,136904298930380),(239,1396172513025081391),(240,8264979100320383057952),(241,151399125598834218351136939663717814866947310293250644574329864216),(242,136351656902713),(246,76171514199766513923891408),(248,1121498574078943278),(251,1121523315305160857),(252,1121531011081502901),(253,238048025960498),(254,1441182670238515217),(255,136351723896966),(260,4026925088),(267,37783396411920545747304477),(269,76171181694447438407262240),(273,62126433886240),(274,124528251687765581851000857),(275,136903762043084),(276,9335174030109762519216),(277,136903761952921),(278,16174973137),(282,94912114086816708009779233),(283,121510599155912),(285,127008022544518),(286,175925887369248),(287,12766281908374198501408),(288,37783101309053563100700689),(289,792357796619945124310748626976),(290,9150666024530091565088),(291,1080992560946405475),(292,11437526317883374034969),(293,492763596324157782383600781931694113685510),(294,136904298856605),(295,1139547609419391129),(296,9187564045425672904857),(298,247613398103517349159771635746),(299,132506251927705),(300,264949393471234821048244518918),(302,56826586155609843855182518111602556934),(303,76171219020328989414260937),(304,26391433527334),(305,190221686366295),(307,16174882951),(308,9335137995815923720368),(309,202317723639856),(310,4026990624),(311,72846082504380875324997648),(312,37783101309053561758670880),(313,463901001410535438),(314,120906233110589793607516210),(315,15906537674),(317,50583642497094),(318,98967926169768),(319,4612231002364771237920),(320,9150670557827942711495),(321,1974497),(322,8560329705972183736367),(323,1121528813870252208),(324,492749472769620044640452281518257154097186),(325,136905372819661),(326,12282052632),(328,98967590600871),(330,1117015863091576921),(331,1540350382927732823),(333,9150404794864540024864),(335,1049453074601869358),(337,1139547611366039761),(338,8892366595144202551320),(342,3579082731499056455712),(343,277331515939638287204440408098),(345,4612136431718720864285),(346,16980582625),(347,15436791947),(349,5030498141343689653481935330533408),(350,1134986277444886544),(351,1085495068377948360),(353,58827831959599),(354,9298276038364058403041),(355,5111781310922118338561870031151162),(356,132506252443793),(363,9298280541963484373192),(364,136351992299640),(365,15200662114420499152913),(366,4612095893826194259997),(367,1053968771675086944),(368,123709018407069),(370,74961296860323655933444151),(371,136905372737756),(375,136905372819681),(376,16711950493),(377,136904701567180),(378,136905372786903),(379,704545),(380,76171181775500138951172146),(382,1824012830304206920),(383,58830784421895),(384,16711999703),(385,20771641885508445931559939152342745122),(386,37783211944464415287672861),(388,1896081969482752055),(389,16912572477),(390,53332421509149),(391,117270416733627991049125920),(392,270248416926629920),(393,10537345070),(394,111607611711530),(395,136349979033720),(396,4612122917624928198688),(397,1085467577566765102),(399,1053944578527281198),(400,132502560841774),(401,206724829847640),(402,12415631392),(404,562982392705581081),(405,3367551376800415157656411500290138221190660130),(406,75264524642103368145567896),(407,1121528813870317752),(408,123155571097696),(409,68727597662237),(410,76170591614784574927093792),(411,1414162722413010993),(412,61146921975065661993044060364001869858),(413,74962256293718160636829742),(414,276896101591522422342230811179653151580425608327610400),(415,188022394642502),(416,188022327492678),(417,623996741465752983161218220064),(418,4612231004015917752349),(419,9298276008123997814842),(420,12214255649),(423,7140002459410953761616750986084384),(427,102265118728250),(429,11476902022),(430,9150548933144977293367),(431,123707273224246),(432,7896143322233625993262),(433,128655344058414),(434,1040433776624935001),(435,139103321694353),(436,8301854520740831215648),(438,129203757473838),(439,96723363809133159824875552),(440,1540281106246066246),(441,1360219032015683619),(442,1035927981262946350),(443,9262121006),(447,127005875322926),(448,1044962122311065646),(449,8633913992795328143406),(450,75264524642109965081051183),(451,129206240804910),(452,123155503128600),(453,1558296054712647754),(454,1540367422203813958),(455,96722773211589328304013344),(456,463901001343385614),(457,190221619224650),(459,12483747926),(460,1035925232282550319),(463,623997044324487282064853745711),(464,1121523315976249390),(466,127005405274158),(467,544997681010171936),(468,1040455773166420015),(469,123155772473377),(470,15772082222),(471,132501419991086),(472,129204428841006),(473,1040431575991001113),(474,136904298832025),(475,1008882189343244321),(477,1396172513092231215),(481,1540284404713799705),(482,573056111362946665226179782618938014498850),(484,138553565872273),(485,563003285842878538),(488,1585320401323098144),(489,1585320401323032608),(490,106394769969700992501547040),(491,123155504037921),(496,13651612981694099316791),(498,1917155),(514,1612345298024603689),(515,3959767069),(521,32438814507037),(522,563016480452206679),(531,13282196226605859799080),(540,1121528812863414441),(541,9150666051479267508390),(543,413),(548,14020088512500718198876),(560,58830449360938),(561,1711436585126035516),(562,1657386792527921200),(564,13577366650333239574575),(571,1711436585662906428),(573,1657386792259289136),(575,4612194978517769216032),(576,131950724382748),(579,53332220182560),(580,428),(589,58830784872486),(593,1053968764427231282),(600,420),(601,7785431122),(608,138555176919241),(610,9335174030110903509197),(613,100615784054812),(615,4027015223),(616,3579078226249758539805),(617,66527433523256),(625,1116994974383554617),(632,132503030833198),(633,6174761047),(634,3959873578),(635,1441184320109936669),(636,1441245346830680096),(638,416),(641,1085496168627806416),(644,13208350699117684908079),(646,8855473083357954695207),(647,58827831918639),(649,96723216208173269390852128),(652,58827899101231),(653,37783396411922746716946464),(655,15200626076826045120544),(656,11806479219253095694365),(659,126458200146054),(663,15089887040847405711394),(666,8486322008206566809616),(668,3547451),(670,321),(672,3318031),(673,9150639005135377129515),(675,123154295685178),(676,59380809392170),(677,8855491099955487432747),(678,3514653),(680,563003285842821152),(681,14794739135668052885538),(684,1116992769656299574),(685,9298122867041077305433),(686,136348435415068),(688,1008908581313396769),(689,8855446079355061403737),(691,32989040082969),(692,3547439),(695,1843405),(696,1116994972370288697),(697,3547447),(699,3350841),(704,13208332681418425950255),(706,9262121061),(710,1008908581582118970),(712,3547457),(714,931027632500442595834974175257),(719,126453099315302),(722,837768498012176429),(724,3383639),(725,1540284404713701401),(728,3514711),(730,7896044216647773003834),(733,3514715),(734,13318999609771288756258),(735,131950657454192),(737,837770698043064486),(739,3514721),(740,85771169087516),(742,136348703965304),(746,3449191),(750,3416427),(751,16980517089),(753,1116992773346951200),(754,3959881783),(757,128652122570858),(762,8634112156669644849190),(765,12281151512),(769,1441220604195176480),(771,8120655927),(773,1441214007192444960),(776,12987016787981636993041),(778,563003285842886688),(780,68727597662268),(783,1035945575999668358),(809,83572145831960),(810,11806479223651947700256),(826,138550948626493),(840,1441214006924009504),(843,102816552108086),(845,102263843504186),(846,1053928081825701947),(849,9262121050),(851,123154564431968),(856,100066095317046),(861,132506922918027),(868,83568923975735),(869,563012079788089376),(870,1441220608355901472),(871,616566985867709923647262515232),(875,75264192533107112520679456),(876,297137347494716231541116469282),(910,123155772538913),(911,24832032869),(913,1053968769124950074),(914,1053968768856514614),(916,91277847448039477437923375),(917,432),(952,13429788191944845393964),(954,15772205195),(957,76171182081785596146475040),(958,9150621011627119288416),(961,554661820739554943553971159065),(962,13758972049),(964,4464634531777025081376),(965,100611823771676),(969,66524144861216),(971,53330005327897),(975,544988887132012576),(983,11142297321521979711530),(989,11142315338119512449038),(991,15101116561),(994,837755300987248698),(1001,16175079640),(1002,117657006293078),(1006,11812552750),(1012,138547727220860),(1013,102265118572602),(1017,8634040080387332194393),(1021,9150593984536695742522),(1026,1008921221938946095),(1028,100064820248630),(1029,12550455324),(1030,131953945788528),(1033,9150593984536427307062),(1038,12550455386),(1042,172627352576055),(1044,132502963495017),(1053,1035930179346415677),(1054,1035945575999668363),(1056,11806479189566281744401),(1063,138553498763357),(1064,15503851655),(1066,3449203),(1067,15705096330),(1075,9187564045425673085073),(1076,9187564045425672847533),(1077,213862125977699),(1082,1704071),(1087,136349642858551),(1101,15772287115),(1104,1121528813870391469),(1108,131951059410991),(1110,15503909066),(1137,1441220603993653277),(1139,13356005721448725102666),(1156,16175079626),(1160,13208413754460270772294),(1163,1121523315976364201),(1166,1121530463808970968),(1167,15503802503),(1169,9187577558973266985127),(1177,11806425144171730042905),(1196,1121523315976626377),(1200,127008761258150),(1207,136904768422005),(1217,1441220604195110944),(1218,1139547610493149365),(1221,1121523865061089449),(1232,127008761372838),(1234,227053178150962),(1242,1396148323836420134),(1251,1072111691360620170398830813226),(1252,101167352037514),(1254,1121528813870399654),(1262,15101149329),(1267,101167351808134),(1271,136904298659993),(1275,1053968771004317830),(1279,1008925627905581208),(1280,1777865),(1281,1612347497450889254),(1294,129208053055627),(1303,1135039055613829232),(1304,1116978477884440669),(1308,1540297599121809433),(1319,1008892087700078685),(1324,1035926881885814886),(1331,96723363782084074471358512),(1334,411078048925814595148352666896638757109794),(1338,1121530463808970936),(1344,15101264017),(1351,562982392772878368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4463958573039d 0x5d40ed817d0cb1 0xc4c33a417d838a 0x76c3378209040b) (w 0x82e0b48107066e 0x8e6395853909ca 0x34c088417d82fa 0x1b2c147c7630223)) (q (w 0x14340e742b1834a 0x69427281c50562 0x1cac2b9843d004a 0xd5c01a402582fa) (w 0x1843f440358ac2 0x26e04d8389020e 0xd404d81070e91 0x9427281c50006))) (q (q (w 0x2874030869a8007 0x26e01280530ac2 0x10fc2c380cb0ed9 0x215439585390ae6) (w 0x26c0bec1070962 0x130c21e80250006 0x1962001c4e5002e 0x7540ed809b93de)) (q (w 0x74c0cb42b182ea 0xc0e2856f0122 0x107412a4091802e 0x11ec22e845b095e) (w 0xe54169846308ee 0x19641be83db07be 0x76c11881d903ae 0x1c1c38183bb02ee)))) (q (q (q (w 0x17b434c86fb0dfe 0x1cac2b9843f0c2e 0xc048802502fa 0x139400b84c3087a) (w 0x24c54086388007 0x96040867906fa 0x139424485bb047d 0x14e410540918df2)) (q (w 0x694147417d8e56 0xe6c0e38614832f 0x71e21f86170b0e 0x5f40cbc107032d) (w 0xec2048c4e50122 0x16d419a417d89e2 0x82e37c81c5000e 0x19bc2d981db03f5))) (q (q (w 0x4ac347415582aa 0xc1c0aa83130cea 0x1c1c0d287490e76 0x30606083d68257) (w 0x306060818b0635 0x1be438383cb0ded 0x18e417682cc83f7 0x1be40fd809d0526)) (q (w 0x304272819705ee 0x2460e280030122 0x242060c37d0fa5 0xe00b800305de) (w 0x5d200bc0610b3d 0xcf2048c1c509c6 0x7640eb83370d72 0x48408385e503ba))))) (q (q (q (q (w 0x12c42c3853910aa 0x65e0d2843f0e56 0xc1fe843d0122 0x10f427282c683f7) (w 0x1bec17b823f87fa 0x7ea12ac00303f6 0x1bda0fdc2550292 0x1be41ab82bb0736)) (q (w 0x19d4182867884ab 0x139438384a904aa 0x71437c870509c6 0xa3e030831684ab) (w 0xff421e819704a9 0xe941ad41978006 0xcc41eb818b0642 0x1c720c5c07b076e))) (q (q (w 0x65c0c583ab075e 0x7ec14181fb0006 0x1c141d387028317 0x8441e241fb8316) (w 0x88c25881d903ae 0x1d543b581bf0d96 0x139412142558d72 0x7141d3843f0b0e)) (q (w 0x7ec0d282550316 0x62c00183fd087a 0xbdc11f800283f7 0x7742f286fb03f6) (w 0x8fc0a48704847f 0x9bc33a41fb83f6 0x1e4c0a9826d02da 0x71438284e309ca)))) (q (q (q (w 0x8fe0cb81fb0316 0x2240b681170ce9 0x1e4c27281650caa 0xfc272876e8113) (w 0x8fc21f85870112 0x7ec0c581c5032e 0x22606e83d2807f 0x14c3fd84e5068d)) (q (w 0x34606881ce81bb 0x181c3b78215040d 0x13940d2872b0a72 0x37601f81c501ba) (w 0x1bdc33c81850e0d 0x122412b84e50b76 0xbdc02981fb06ba 0x179206ec0dd007e))) (q (q (w 0x1cac2b980d100ae 0x3740d2803f0316 0x185c044823c807f 0x138202bc5870b82) (w 0x7da044c22b018a 0x1192062c0df052e 0x25bc25940d182ee 0x1bdc0df830703aa)) (q (w 0x10bc0fc40dd8e06 0x45e046823881bf 0x7d427080df09bd 0x196411580c500f2) (w 0xbcc00383070786 0xfc0e286f90dee 0x103422840c58006 0x4b414e877506da)))))) (q (q (q (q (q (w 0x45c2d880c481bf 0x5543a440c58912 0x1964102823c822f 0x6042e581db0b22) (w 0x18e41cd803d031a 0x1c0c37c87070dee 0x9dc06f8376807b 0x31414c891f04a6)) (q (w 0x214434d40c58006 0x1bdc2a882d31136 0x37e27280030e0e 0x43a0aac1070e75) (w 0x6fc111817f03ae 0x48435e876d021f 0x21540aa81c7034a 0x10f421f84b10b0e))) (q (q (w 0x15a0aac4c307fa 0xd345478351134a 0xe6c10a81a5055a 0x1dec0aa80de80af) (w 0x37e272803f0006 0x55638381870ded 0x5240b2c2f70df2 0x31406fc4e501be)) (q (w 0xcbc0fb8104830b 0xa2c272820b0456 0xc01f818505ea 0x61e1cd86ce820b) (w 0xcbc0fb81f5035d 0x194402b418b8456 0xca432f86610cc6 0x1c0d2818b022e)))) (q (q (q (w 0x71417a828b020a 0xc01f818509ca 0x219c31c4057818a 0x1be42b0809d0316) (w 0xc0c280570292 0x60c3ee4057807e 0x15c09384e5007a 0xfc1808002807b)) (q (w 0x8540b68310813b 0x274003812b0fba 0x13940e28127007a 0xe3a01ec0df00ae) (w 0xcbc2e581d50b22 0x82c1cd822b07a6 0x139437c87070dee 0xb4c17a828b08d6))) (q (q (w 0x21a40a2814d029e 0x15c001803f007a 0xcbc2c88146813b 0x45c1f0822b0bfe) (w 0xc42062c1a50e76 0x1c04e80c5042a 0xbd414580bb02da 0x71401e846b10d2)) (q (w 0x15c2728003007e 0xf40468034807b 0xf5c02e83aa811b 0x8b4176814d05ae) (w 0x53c43481430982 0xc01f808d01be 0xf601e805709ca 0x5d42b381d50135))))) (q (q (q (q (w 0xbc433a803f007a 0x15e01f803d09ca 0x6041c389dd0c99 0x1763b6831102da) (w 0x27bc32f82dd0c9d 0x1741948a8f03aa 0x15c0d282f10cea 0xf4099800709ca)) (q (w 0x15e0e28003007e 0x1c0c11182f10ce9 0x15c01e84e500bb 0x88c17c408d807e) (w 0x2340d282f10cea 0x4cc00384e500ae 0x714001803f007a 0x96178802480af))) (q (q (w 0xfc01e80570292 0xf401f800301ae 0xc0e2802c8007 0xfe123875e807b) (w 0x14c012819505c9 0x69c13a405785ee 0xbfc046c2590aa6 0x75c0b1815d026e)) (q (w 0x34c20d841f0c16 0x42c380870300e2 0x1a6437d86ff0e46 0x15a421f8587038a) (w 0x12c442a85d50e56 0x1d7204dc03d0006 0xf404d81a50222 0x8bc4da409d8006)))) (q (q (q (w 0x69402a80d30e52 0x26c161809c8177 0x1c0a04dc4ed007a 0xf400181c5037a) (w 0x32c0ee83ba813b 0x10fc2c387650eba 0x215439585390ae6 0x13b401e80030962)) (q (w 0xb0c04d82f7013a 0xf404d82f7013a 0xa4c16982ca8137 0x239c234809d84b6) (w 0x1c0438187070b02 0x10fc2f686ff0e46 0x13f42ee84b10baa 0x31604d803d0006))) (q (q (w 0x69408c80bb00ed 0x1dc0ef875c80ef 0xf404d80c5034a 0xc39585690ae6) (w 0xc1f28150807b 0xa4c3c24077807a 0xc4c2c6834f0716 0x196418380890df2)) (q (w 0x5d40ea81db0032 0xf40e28077000e 0x12242dd843f0b82 0x1de04882b10122) (w 0x21fc109828f0d19 0x2462f281dd099e 0x1a04dc9590361 0xf940e2809b026a))))))) (q (q (q (q (q (q (w 0x2440018019034a 0xd203bc03d00ee 0x15e0a4803580ae 0xc275407780ee) (w 0x28c1b9407780ee 0x7dc2d2852e8137 0x3d41a58047049e 0x1a641d480070dee)) (q (w 0x75404482a10df6 0x161c381869109c6 0xed437c40a3887e 0x138c0ea80890146) (w 0x10fc2c387030d22 0x115410f83388147 0x75c32c80a30e0e 0x1a4411183a71266))) (q (q (w 0x1c04381817702fe 0xff41f281c50d32 0x10fc2f68587007a 0x144a051c00300ee) (w 0x714161876502ee 0x1d9205dc43f0b0e 0x48421f8587021e 0x26c2588855034a)) (q (w 0x130c161872b0ad2 0xf427683fd0176 0xf6051800300ee 0xf416181070ed1) (w 0xf600180770146 0xf2051c7fb0611 0xb0c04b40bb806a 0x52405d40c58006)))) (q (q (q (w 0x59401e40bb807a 0xdf41ef40cb8176 0xc0a06fc24d0102 0x138c22481730552) (w 0xb4c06580df0e0a 0x1c1c0bb846908aa 0x71437d87010e06 0xf421f86170bda)) (q (w 0x1cac2b4809b0176 0xf2065c0770006 0x3160658077018a 0xa40ed89ef0cd1) (w 0x161c0e28a6703aa 0x32c05d8003087e 0x1dc06582c3018a 0x14e401e80cb046a))) (q (q (w 0xa603b872b0ae6 0xf63b286cb0ed1 0x4c017c02f13b9 0xd40e5879280ef) (w 0x71427187050e56 0xee416440358122 0x1be402680ea8123 0x26d40ac84f4809b)) (q (w 0x1cac2b9804d0177 0xa401a879302da 0xeec41d404d83ba 0x1cac2b981dd04da) (w 0x3141b280ea818b 0x161c0ee804d0372 0x1e4c0b68029087e 0xb0c382404d806a))))) (q (q (q (q (w 0xd4065c767018b 0x28a026c003009a 0x13425882f700a6 0x25c06281dd0bca) (w 0x13601a8003009a 0x13b437f824900cd 0x14d204bc04d006a 0x16c4da83b90592)) (q (w 0x15cc2768479038a 0x83c27e85dd0e56 0x9b40a9809709ee 0x15cc21f858703ba) (w 0x1e4c0b8816f0e56 0xd40148003009a 0x18e413482c880b7 0x1cac2b980ba812f))) (q (q (w 0x54c0b6805b012e 0xa402680350f26 0xd400180cb03ba 0xb240a5865880b7) (w 0x19a04bc3b904ae 0x25c33c808f0126 0x16c2f2809389da 0x25e0ee8029009a)) (q (w 0x24c04b82c30ecd 0xc01a804d00b6 0x67408f40358052 0x3bc0e480f1009b) (w 0x4ec06c83830192 0x714136818f02da 0x1a6400f84ed0006 0x1cac2b980290df6)))) (q (q (q (w 0xd5c32c81db00b7 0x16ac00340938106 0x16c403c825b0382 0x12241d0840f02da) (w 0xd5c32c83e50f2e 0xc0e280930852 0xa437c8035003e 0x25e2de84268127)) (q (w 0x17d450180f104f2 0x3641c180c901de 0x63c10e821902da 0x130c00f847904da) (w 0x1bfc38086fb0d32 0xd400184b10baa 0x18e2051c1c50052 0x8741d7820902f6))) (q (q (w 0x28c0ed81230cb2 0x12c42ea88550e46 0x13b423c80030dfe 0x1bec34c80350986) (w 0x2ee04986790052 0xd2c03c84b91239 0x2ec1f281e10742 0xa400f80030126)) (q (w 0x5c40264079806a 0x9b40c781c90276 0x1eba026c72b0ae6 0xca049c11302de) (w 0x9b40c7804d0432 0xa423c87230246 0x1bec34c84c309da 0x12c442a85d501a6)))))) (q (q (q (q (q (w 0xd439585690126 0xce00187010dfe 0x40404482270659 0xe14142846d0212) (w 0x136214841101fe 0x1e4019808987ca 0xd40148003038a 0x24e08a812280f3)) (q (w 0x19a404583130d11 0x14e40018743066e 0x24a05dc1db0e56 0x1cac29c83e30512) (w 0x48427e85dd0baa 0x7642588855034a 0x5e03d80168127 0x199c00b883b1049))) (q (q (w 0x130c27684790126 0xa401a872b0a72 0x73a00bc16903b6 0x2ec00bc0170142) (w 0x1cac2b981a502d2 0x75453a409380f2 0x6bc06484b9136a 0x7c1f283a10822)) (q (w 0x15cc00180930852 0xd401480790e56 0x2860d281108127 0x694050850f0eb9) (w 0x22404980790006 0xa400181c50126 0x28c02d4079806a 0x87433c40338066)))) (q (q (q (w 0x19640bd82570412 0xcc0ed812300ce 0x1a6437d87230dfe 0x13b401484790006) (w 0x21542ea80790986 0x5a4019c0350962 0x1914048883a80b7 0x16c0fe80d304da)) (q (w 0x161c03c8029136a 0xcc3958573087e 0x82412b869c80b7 0x1cac29c83370cd2) (w 0x1e4014801703b6 0x69402d872b0ae6 0x15200bc0030066 0x2843ae82a50426))) (q (q (w 0x69402d81db002e 0x1e401480030066 0x74c0c5815e802f 0x1e400b8429098a) (w 0xd4014801f038a 0xe00184eb00ae 0x19a200bc7c50c31 0x11fa00fc6470132)) (q (w 0x1b8c37886e10736 0xa600186db0dda 0xb3a019c4e5075a 0x18dc007825b0496) (w 0xb6c0cc841b0806 0x1bbc37486eb0e4a 0xc37286ed0dc6 0x177425885d5087e))))) (q (q (q (q (w 0x30a007c03309fa 0x66420180c904b6 0x1d1c16f87430efa 0x38c04287450e82) (w 0xcc25885d5001e 0x1bc406d86e0801f 0x10403a84e5000e 0xd600186e30dde)) (q (w 0x12a02ac00f075a 0xcec08e80071026 0x3c001805507ca 0x156019802c801f) (w 0x1bc02bc2b713ed 0xce02a806b0066 0x4b413e81ef13cd 0x3940f8837f01b2))) (q (q (w 0xecc189865680ab 0x1a5400880f50cee 0x1bb437186e10dca 0xc0401180030db6) (w 0xd8a008c033001e 0x4403580e500aa 0xd22007c00f0066 0x46001800f075a)) (q (w 0x4e02982b70025 0xd8a008c00f0022 0xd2400880e5075a 0x1bc2007c003001e) (w 0x84c27286e102f2 0xc36d835f0cee 0xce1d68011801e 0x96c221847d0805)))) (q (q (q (w 0x18dc4ee87bf0526 0x104c2ea85dd0302 0x1ba41f184b109fa 0x1bb4375835f0cee) (w 0xcc00780030db6 0x38c02b806f00ab 0xcc009803300aa 0x1bb403b829a80ab)) (q (w 0x1b6c1af86770426 0x4600780030022 0x138431b82eb053d 0x8240ea816d0302) (w 0x84c376804106d2 0x1b6c007835f0cee 0xeb4008c0110006 0x4944ee80cc80b7))) (q (q (w 0x5ac18f80d90062 0x3c00880e500b6 0xcc1b1400f80aa 0x154007834901ca) (w 0x156428d400f8006 0xc36d82150dde 0x29c03940118736 0x3c1cd80110dae)) (q (w 0xc36d82150082 0x21d422783748023 0x4437182e91212 0x139437886e102fa) (w 0xaa008c00f0006 0xc36d800f09ca 0x1f4c01a40318022 0x3c00880310082)))))))) (q (q (q (q (q (q (q (w 0xb601680118006 0xae02080050055 0xc1c26886b10ced 0x8c37188130dc2) (w 0xac0ab804100ea 0xb4001800f0db6 0x13aa015c01107ca 0x10401582e90326)) (q (w 0xb40018011001e 0x110c22982808023 0xba448482cf0526 0xb61d680108057) (w 0xb403780e300ad 0xd0c37c40318022 0x36424783608067 0x268401ac961063e))) (q (q (w 0x3c01683e50702 0x46008803101ca 0x441a483ad0025 0xd41c040138006) (w 0x4c07283ad07ca 0x441a48053001e 0x17b40a0400f8006 0x1a5421f8245037e)) (q (w 0x1bb436586ef0dca 0x1ba400186db0692 0x4621e800f0006 0x13e436581410445) (w 0x2ac34d859f0b7e 0x26c21f85ed0b0e 0x1734007872b0ad2 0x21540378a1d0e3e)))) (q (q (q (w 0x1ac21e80110962 0x28e42e640138022 0xbdc035828d0d46 0x287400884890b62) (w 0xea008c01300a6 0x1b8c16d8045004e 0x2cc0ca87bb0a82 0x84437881e50ad2)) (q (w 0x1cac06a80cf041e 0x5dc0df8261087e 0x1ba437582450d96 0xd2437681310dde) (w 0xc36d86950dca 0xea009c011001e 0xe44888119013a 0x1d0416f874302ee))) (q (q (w 0x4437c87450e8e 0x9e00784b10baa 0x19ba016c57100e1 0x8440f381e903c6) (w 0x1b2c209820d041e 0x17b40bb8223037e 0x28e43354031887e 0x18c01680310e6e)) (q (w 0x8c24485b10022 0x4c0378085004e 0x104c2ae4027801e 0x9c382876b02ee) (w 0x1ac0094027801e 0xbc2f54027804e 0x7e3a18063003e 0x1a02016c7eb0101))))) (q (q (q (q (w 0x122018c6a700f6 0xd618b807b06b2 0xd402f802f0995 0x8c410985fb0062) (w 0xbdc031802d0a32 0x9c0078085003e 0x4c03580110026 0xc3409e83d08023)) (q (w 0x84c04584f7073a 0x161c24485c70a9a 0xcfc0d94013887e 0xb3c112825b0cae) (w 0x1bbc2ac879f05a6 0x9e24485b1087e 0x4401382830dc5 0x139437840278006))) (q (q (w 0xba444d869a805b 0x4438280690df2 0x4c346402f804e 0x1d5435c8739062e) (w 0xaba018c0690027 0x6ec30c81e702de 0x85430189830d9a 0x10f423c84e50e92)) (q (w 0x161c00786a50e8e 0x44018843f0c2e 0x441418027005e 0x1c04391802a805f) (w 0x1c1403486f90022 0x9c01784fd0bba 0x1bc18a85268057 0xd63a187410232)))) (q (q (q (w 0x96c037838d0045 0xba416282cf032a 0x12242d88011006a 0x9c017802b0062) (w 0x1ac013402b801e 0x1a42e640278056 0xbe03586a68057 0x2874035802b0506)) (q (w 0x9c1a480530022 0x97c11b40318006 0x1f4c2ef83dd059a 0xadc015802f05d2) (w 0x14c1a4803100d6 0x460018011004e 0x34407b82ab0271 0x17a406384a1098e))) (q (q (w 0x29b429782030ba2 0x161c2f6856910aa 0x12c4107821103ce 0x88c0df843f0e56) (w 0x83c195402782ee 0x1cac11181bf0ad2 0x9c36d402b82ee 0xff400186e50d2a)) (q (w 0x1bb4377800f087a 0x15c2018c0110006 0xe638181bf00c6 0x9c2df403b801e) (w 0xb4c191809b1136 0x1cac24386090ad2 0xc1b2843d087e 0x11600883fd001e)))))) (q (q (q (q (q (w 0x1d1439e86a5004d 0x3c001806b008a 0xec21e801107fa 0x22c2ae40458062) (w 0x1143b5874702ee 0xc4035800f0076 0x1b8430a802c8063 0xc377801106ca)) (q (w 0x19ba016c0030dc6 0xbb415e808700c6 0x7fa01dc00f05a6 0xab401d80459136) (w 0x8c03584e50e76 0xb4008836500de 0x1ec07440318062 0x9fc06d81d50cfe))) (q (q (w 0xcc0118031042e 0x441b284e500de 0x1e0c3304031805a 0x1d2410a84a900c6) (w 0x139403780330062 0x18c14a4031805a 0x1ce43a38037055a 0xff403780230062)) (q (w 0xb6008802d09ca 0x10403a804b0045 0xc377801106ca 0x6b2018c0030dc6) (w 0x1cac011856901ea 0xf94070811d0876 0x441b28031005a 0xde03d81fe8067)))) (q (q (q (w 0x8c07a80630cbd 0x1644019806f0b2a 0x182424382d30e56 0x441b28031087e) (w 0xcc00987048067 0x20a2009c03100d6 0x63c269864102da 0xa5433081e902a6)) (q (w 0x464015874500c6 0x1d1c39e86a50e86 0x3c00180130df2 0xc4008802d07fa) (w 0x1d1408c802a8027 0xc39e86a50e86 0xba40b6819a805b 0x84c11186ed0826))) (q (q (w 0xc36d835f0cee 0xc3a018c013001e 0x1bdc0bb841510d6 0x1a6437d87030e0e) (w 0x1af43ac80268067 0xd643c440278d96 0x28bc0db821503d2 0x8c01980270eda)) (q (w 0xff4007800302ce 0x4400984e5087a 0xd1432740278062 0x112019c66f0cbe) (w 0x4c035802705d2 0xac0db40278062 0xee3f983590232 0x1160e882e3059d))))) (q (q (q (q (w 0x96c1b880630075 0xc1c0528039008a 0x15a442a81ad0e3e 0x1cac25880230b62) (w 0xc08e843b0912 0x38400983fd001e 0xc4008802707ca 0xe62ef84ea8063)) (q (w 0x9e0098031004e 0xba4035889b0b99 0x13943b786cb0ed6 0x1bbc3828013001e) (w 0x1a32018c003004e 0xba413282e1080e 0xac3b582e9059e 0x1d5435c80310a86))) (q (q (w 0x3c00180270e0a 0x4e009801107fa 0x9e035807b015d 0xdc018c0630e39) (w 0x5c383403780d6 0x18c01940178cea 0x13c17b8017011e 0x4c1a484e5004e)) (q (w 0x13ca019c0110006 0xcc39c876f1462 0xd2427282f7004e 0xa0c00880130006) (w 0x4c0018349006e 0x5c0ca80808067 0xd240088027006e 0x1a2a00bc0030026)))) (q (q (q (w 0x7c08c840702ba 0x38421d80c9002e 0xdc1e3806b07ca 0x1cac2b48011004e) (w 0x4c1a48033001e 0x18c33640178006 0x9c00b868d011e 0x4400180130692)) (q (w 0xd2401b80330072 0x1bc2008c0030026 0x84c11140138d96 0xe7a00bc35f0cee) (w 0x9e02083e5000a 0x142a019c6cb0fd1 0x11bc0a781430546 0x1fac33a40378522))) (q (q (w 0x1b6c03584e50077 0x14400040458006 0x3424f84a10c22 0x1024253834b0236) (w 0x248c4c5815d02c6 0x170c0d580c90206 0x15a424485c7017a 0x12c442a85d50e56)) (q (w 0x1c8c01d800f0022 0x75410480450e02 0x1be4038806b02ee 0x1a6436d87030dfe) (w 0xa2006c00f0006 0x1ec019402989ca 0x1ac3b6860b0cea 0xce007843f0b0e))))))) (q (q (q (q (q (q (w 0x1b2c2df806f1439 0x1ac007800d0066 0x1b82014c02909ca 0x1bac0bb82610342) (w 0x3c00186ed0262 0x80c25183968067 0x324491815d094e 0x6fc11181d50b86)) (q (w 0x1cac2b48033017a 0x271a01dc011001e 0x67c0ea8289027e 0x11840798405054e) (w 0x152c3b2803f0a92 0x26c01d87510ebe 0x13f42b485d50bba 0x3c261872b0962))) (q (q (w 0x4400680290066 0x35412e403f89da 0xac16a873b0ab6 0x15a42d886cb02ba) (w 0x12242e383d50e56 0x1db42b18614808b 0x8438f80450e6e 0x1bc01180630436)) (q (w 0x215404d803d0232 0x1cac258877b0ad2 0xcc035800f0006 0x3601f800d0052) (w 0xc36d80130dd9 0xa600784e50027 0x226c16985510ded 0x6fa01ec7070d36)))) (q (q (q (w 0xfe07485bf03aa 0x84435e83510db1 0x1b2c24380f7036a 0x1160bb81bf0446) (w 0xe6c15680630ac5 0x8c02287370eda 0xa7444d88ad05a6 0xff4261803d007e)) (q (w 0x1394007877b00d6 0xa600680110052 0x1b9437681310055 0xff400186db0d2a) (w 0xae0078029001a 0x2c407c84410ee1 0x179c0f580d1093e 0x15dc20c84a70bb2))) (q (q (w 0x11c27084df05fa 0xd2c1a8834d06aa 0x1bc011830701ea 0x147c13581d5036a) (w 0xc0bb81bf0446 0x17b41fe84c3001e 0x21543958569087e 0x120201ec0110962)) (q (w 0x152c2df803f880e 0x13b4035803d0e06 0xa4006802b0032 0xb437c4019801e) (w 0x341fe800f0032 0x86c34d400d8052 0x6418582228033 0xac006800f00d6))))) (q (q (q (q (w 0x1c0c2a5803e805b 0x1ac0068019005a 0x3600780290056 0xc00880410009) (w 0x440e386e08033 0x6437880030db6 0x3400186e30006 0x8c27281548033)) (q (w 0x1fa2014c01900de 0x71c351402b80d6 0x1bc50e802b00d6 0xa4008801909ca) (w 0x1bdc2da83188053 0x3d2015c0230e0e 0x1a8a016c73b0ab6 0x1b3c0c3884f00f6))) (q (q (w 0xa4128802b005a 0x1bc01184e500d6 0xa6008800d0032 0x21042c385a90681) (w 0x1aec168864104b6 0x1cb418386a7053a 0x8c01486f90e92 0x3400784e500de)) (q (w 0x2722014c01900d6 0x20f41cc89ff03e6 0x121c16982290036 0xa4035800f00de) (w 0x640028a010696 0xda00dc00d0022 0x273448b8985057e 0x28041f2801b0852)))) (q (q (q (w 0x4400c800d000a 0xa427540058052 0x1ac01a4005800a 0x3c00286f90032) (w 0x201414340198052 0x324130401b82da 0x6400d83e5139a 0x1437c87430232)) (q (w 0x44007800d0052 0x3615a8010800b 0x34007805d0021 0x287410d4019800a) (w 0x34009806b00de 0x3600c800f000a 0x3400180330db5 0x1bc06e80228027))) (q (q (w 0x7542e181ab0206 0x3400780710e46 0x1a2a00cc0110026 0xec2a582f1080e) (w 0x64002800d001e 0x360088013017a 0xbc433a83c9017d 0x14007843f0b0e)) (q (w 0x1f4a006c00d0022 0x3400280030082 0x3b419289c88027 0x19d414581d30872) (w 0xba400784e51136 0x44009806b0086 0x3401c8005001a 0x5c376400d800a)))))) (q (q (q (q (q (w 0x1400780030db6 0x4415a80048027 0x9ec12d82d0802f 0x1a2c2df83a3053a) (w 0x19d4111876d0e6e 0x4c272806b001e 0x1400681330046 0x4400282f10022)) (q (w 0x4c00b84ea8027 0x64428182c88027 0xc1f28027122e 0x35c4508429001e) (w 0x3400282e9050e 0xba002c0130022 0xc4041807b0f16 0xf2402c805e801b))) (q (q (w 0x4e00684e505e2 0x1fa42e483670011 0x2c04c80010042 0x84c0d487bb0bf6) (w 0x143c00e8233042a 0x7c04d81190a32 0xf1c035872b0ad2 0xd2400680250026)) (q (w 0x3c00880050006 0xde40f6861e8003 0xba42ef87d305ce 0x1ac006800105de) (w 0x4400280530692 0xe10080018006 0x2002c4e90001 0x1f4000400b80fe)))) (q (q (q (w 0x3e2738000801b 0x2008c81d0001 0xc2a340138d2e 0x5e16c80008007) (w 0x200cc80b0001 0x4a4000401b901a 0x7e0d18000803b 0x27da000c10d0001)) (q (w 0x1400e8857002a 0x293c1314015803e 0x76005800d0022 0x7e00f806b13ed) (w 0x19dc37882210479 0x238a010c53d06be 0x8e39d867f0d92 0x54002800b003d))) (q (q (w 0x75c0e440018002 0x44c04b4015833a 0x7e139839101f6 0x232012c0e70935) (w 0x56c3c9818f01fa 0x1754284885505fe 0x5401281130962 0x96395857301a6)) (q (w 0x5dc00f81dd0399 0x15a400a802502c2 0x142413c872b0ae6 0x34c24d84b10baa) (w 0x7e1108270802b 0x19bc33585210c9d 0x1f52012c36f03b6 0x16ec00e402789e6))))) (q (q (q (q (w 0x3438e848900c2 0xe9c00d401d85ee 0xe7a014c0170026 0x19fa015c001009a) (w 0x1cb4350873b0566 0x52016c84f09e6 0x142f5401587c6 0x8ec52c82b3002a)) (q (w 0x2d405c80b7013e 0x4c00c80030b0a 0x1bc036800b0002 0x1c7c007802c8007) (w 0x3400384b110aa 0x293c013400f8006 0xc007806b0022 0xe00e800b001a))) (q (q (w 0x1cac01085910049 0xe8c00f400f9152 0x560ff80288027 0x2c00c808f0ca5) (w 0x240c48094803b 0xa00fc0a90ca6 0x7400a4025856a 0x1ac2f140158016)) (q (w 0x54032805f1152 0x3400080250bbe 0x4bc00440158006 0x7600586531012) (w 0x341e4805f001d 0x1fa4009801a801f 0x1ac00880190bd6 0x2c0008005001e)))) (q (q (q (w 0xc00a83c900be 0xe4c011400f801a 0x5b42dd85910042 0xa4c00384890e56) (w 0x99c484806d0386 0x17c000801d0056 0x3c00680150792 0x1e00283e50006)) (q (w 0x1c03580ad003d 0x541e4800b0002 0xb12000c003001a 0xcca003c2e910a2) (w 0x1fa400b80138746 0x1400380110032 0x540058003001e 0x9042f540018002))) (q (w 0x6c002800905a6 0xdf406083c907be 0x6543f483a3001a 0x18400880190016) (w 0x1fa2002c0030002 0x6400581950026 0x18400280170022 0x30002))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h61 h71 h79 h80 h95 h96 h97 h103 h109 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u103 (R u79 Z2428 79) 103) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2521633 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1447,Z2604,Z3847⟩,⟨(R (R u77 (R Z669 u73 73) 77) u109 109),(R u98 Z1826 98),(R Z2880 u55 55),Z3952⟩,⟨(R u82 Z998 82),(R u57 Z2067 57),(R u125 Z3210 125),Z4060⟩,⟨(R u32 Z1202 32),Z2270,Z3596,(R u32 Z1202 32)⟩⟩,⟨⟨Z194,(R u32 Z1516 32),Z2664,Z3880⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3997 u109 109)⟩,⟨Z1048,(R u34 Z2134 34),(R u63 (R u32 Z3273 32) 63),Z4117⟩,⟨(R u57 Z1245 57),Z2337,Z3644,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1632 32),Z2707,Z3909⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),(R Z3016 u121 121),Z4017⟩,⟨(R u18 Z1094 18),(R (R Z2196 u11 11) u59 59),Z3388,Z4135⟩,⟨(R u82 Z1329 82),(R u63 Z2385 63),Z3758,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R Z1768 u39 39),Z2776,Z3931⟩,⟨Z952,(R u103 Z2041 103),(R (R Z3122 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2250,Z3536,Z4156⟩,⟨(R u32 Z1406 32),Z2488,Z3806,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R Z1471 u13 13) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u77 Z706 77),(R u98 Z1836 98),Z2897,Z3956⟩,⟨(R u82 Z1009 82),Z2077,Z3220,Z4081⟩,⟨Z1215,Z2281,Z3615,Z1215⟩⟩,⟨⟨(R u1 Z213 1),Z1545,Z2678,Z3884⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),(R u57 Z2966 57),Z4002⟩,⟨Z1063,(R u98 Z2151 98),Z3319,Z4122⟩,⟨(R u57 Z1254 57),Z2343,Z3716,(R u57 Z1254 57)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R u34 (R u1 Z1669 1) 34),(R u125 Z2734 125),Z3914⟩,⟨Z917,(R (R u103 (R Z2006 u71 71) 103) u111 111),Z3087,(R Z4024 u109 109)⟩,⟨(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),Z3451,Z4140⟩,⟨(R (R Z1363 u31 31) u59 59),Z2446,Z3763,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u75 Z548 75),Z1780,Z2782,Z3935⟩,⟨Z963,(R u103 Z2045 103),(R u127 (R u125 Z3165 125) 127),Z4044⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2255,Z3543,Z4161⟩,⟨(R u32 Z1413 32),(R (R Z2539 u97 97) u121 121),Z3817,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1502 32),(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨Z790,(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128),Z3981⟩,⟨Z1025,(R (R (R (R Z2115 u73 73) u97 97) u109 109) u121 121),(R u63 Z3265 63),Z4091⟩,⟨(R Z1229 u96 96),(R (R Z2301 u13 13) u61 61),Z3619,(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1618 32),Z2682,Z3896⟩,⟨(R u18 Z890 18),(R u34 Z1924 34),(R u57 Z2972 57),Z4006⟩,⟨Z1075,(R u98 Z2160 98),Z3331,(R Z4126 u109 109)⟩,⟨(R u18 Z1293 18),Z2367,Z3722,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1737 98),(R Z2749 u119 119),Z3920⟩,⟨Z934,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R Z3094 u59 59),Z4028⟩,⟨(R u82 Z1120 82),Z2228,Z3489,Z4145⟩,⟨(R u75 Z1375 75),Z2458,Z3774,(R u75 Z1375 75)⟩⟩,⟨⟨(R u75 Z558 75),Z1792,Z2795,Z3941⟩,⟨Z970,Z2052,Z3195,Z4049⟩,⟨(R u32 Z1187 32),Z2259,Z3577,(R u32 Z1187 32)⟩,⟨Z1429,(R u34 (R u18 Z2560 18) 34),Z3829,Z1429⟩⟩⟩,⟨⟨⟨Z146,(R u32 Z1512 32),Z2647,Z3874⟩,⟨(R u32 Z794 32),(R u103 Z1881 103),(R Z2911 u128 128),Z3985⟩,⟨Z1038,(R u34 Z2122 34),(R u63 Z3269 63),Z4101⟩,⟨Z1235,Z2331,Z3635,Z1235⟩⟩,⟨⟨Z288,(R u32 (R Z1628 u31 31) 32),Z2697,Z3902⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),Z3004,Z4013⟩,⟨(R u18 Z1083 18),Z2172,Z3339,(R Z4131 u109 109)⟩,⟨(R u82 Z1319 82),Z2371,Z3737,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z483 u2 2),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2757,Z3924⟩,⟨Z938,Z2028,Z3117,Z4033⟩,⟨Z1130,Z2233,Z3496,Z4151⟩,⟨(R u32 Z1399 32),(R (R Z2482 u111 111) u128 128),Z3799,(R u32 Z1399 32)⟩⟩,⟨⟨(R Z590 u11 11),(R u34 Z1802 34),Z2859,Z3945⟩,⟨(R u18 Z981 18),Z2056,(R Z3200 u61 61),Z4056⟩,⟨Z1192,Z2266,Z3589,Z1192⟩,⟨(R Z1441 u96 96),(R u98 (R u82 Z2586 82) 98),Z3835,(R Z1441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1452,(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨Z671,(R u98 Z1827 98),(R Z2881 u55 55),Z3953⟩,⟨(R u82 Z1000 82),(R u57 Z2070 57),(R u125 Z3211 125),Z4061⟩,⟨Z1211,Z2271,Z3602,Z1211⟩⟩,⟨⟨(R u1 Z200 1),Z1525,Z2665,Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3998 u109 109)⟩,⟨Z1051,(R u34 Z2137 34),(R u63 (R u32 Z3274 32) 63),Z4118⟩,⟨Z1247,Z2339,Z3665,Z1247⟩⟩,⟨⟨Z306,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3911⟩,⟨(R u82 Z912 82),Z1955,Z3071,Z4018⟩,⟨(R u18 Z1095 18),(R u75 Z2200 75),Z3415,Z4136⟩,⟨Z1337,(R u63 Z2388 63),Z3759,Z1337⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u103 Z1777 103),Z2778,Z3932⟩,⟨Z960,(R u103 Z2042 103),(R Z3123 u128 128),Z4041⟩,⟨(R (R Z1155 u31 31) u55 55),Z2252,Z3539,Z4157⟩,⟨(R u32 Z1407 32),(R u57 Z2499 57),Z3810,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1473 u13 13) u31 31) u61 61),Z2630,Z3859⟩,⟨(R Z723 u80 80),(R u98 Z1837 98),Z2898,Z3957⟩,⟨(R u82 Z1011 82),(R u57 Z2083 57),(R Z3229 u128 128),(R Z4083 u109 109)⟩,⟨Z1218,(R Z2297 u61 61),Z3616,Z1218⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z1546,Z2679,Z3885⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),(R u57 Z2968 57),Z4003⟩,⟨Z1064,(R u98 Z2154 98),Z3325,Z4123⟩,⟨(R (R Z1286 u73 73) u121 121),Z2344,Z3718,(R (R Z1286 u73 73) u121 121)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R u34 (R Z1729 u2 2) 34),(R u125 Z2743 125),Z3916⟩,⟨Z922,(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3091,Z4025⟩,⟨(R u82 Z1113 82),Z2223,Z3452,Z4141⟩,⟨(R (R (R Z1364 u11 11) u31 31) u59 59),Z2448,Z3764,(R (R (R Z1364 u11 11) u31 31) u59 59)⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),(R u103 Z1789 103),Z2783,Z3936⟩,⟨Z964,(R u103 Z2046 103),(R u125 (R (R Z3175 u109 109) u121 121) 125),Z4045⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2256,Z3572,Z4163⟩,⟨Z1418,Z2541,Z3823,Z1418⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R u32 Z1503 32),(R Z2643 u119 119),Z3866⟩,⟨(R u32 Z791 32),Z1852,(R (R Z2907 u119 119) u128 128),Z3982⟩,⟨Z1027,(R (R (R (R Z2116 u73 73) u97 97) u109 109) u121 121),(R u63 Z3266 63),Z4093⟩,⟨(R Z1232 u96 96),(R (R Z2302 u13 13) u61 61),Z3620,(R Z1232 u96 96)⟩⟩,⟨⟨(R Z270 u2 2),(R u32 Z1620 32),Z2690,Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2977,Z4008⟩,⟨Z1076,(R u98 Z2163 98),Z3333,(R Z4127 u109 109)⟩,⟨(R u18 Z1297 18),Z2368,Z3724,(R u18 Z1297 18)⟩⟩,⟨⟨Z460,(R u98 Z1739 98),Z2753,Z3921⟩,⟨Z935,Z2011,(R Z3096 u59 59),Z4029⟩,⟨(R u82 Z1121 82),Z2229,Z3491,Z4146⟩,⟨(R (R Z1389 u95 95) u123 123),Z2459,Z3784,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),(R Z1796 u97 97),Z2802,Z3942⟩,⟨(R u18 Z971 18),Z2053,Z3197,Z4051⟩,⟨Z1189,Z2261,Z3579,Z1189⟩,⟨Z1430,(R u34 (R u18 Z2561 18) 34),Z3830,Z1430⟩⟩⟩,⟨⟨⟨Z158,(R u32 Z1513 32),Z2652,Z3875⟩,⟨(R u32 Z796 32),(R u103 Z1882 103),(R u57 Z2921 57),Z3986⟩,⟨Z1039,(R u34 Z2125 34),(R u63 Z3270 63),(R Z4114 u109 109)⟩,⟨Z1236,Z2332,Z3639,Z1236⟩⟩,⟨⟨Z293,(R u32 (R Z1629 u31 31) 32),Z2699,Z3904⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z3007,Z4014⟩,⟨(R u18 Z1087 18),(R Z2191 u59 59),Z3341,(R Z4132 u109 109)⟩,⟨(R u82 Z1323 82),Z2374,Z3739,(R u82 Z1323 82)⟩⟩,⟨⟨Z497,Z1746,Z2767,Z3926⟩,⟨Z941,Z2031,(R (R Z3118 u123 123) u128 128),Z4034⟩,⟨Z1132,Z2235,Z3498,Z4152⟩,⟨(R u32 Z1400 32),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3800,(R u32 Z1400 32)⟩⟩,⟨⟨(R u79 (R u77 Z646 77) 79),(R u34 Z1810 34),Z2871,Z3947⟩,⟨(R u18 Z983 18),Z2057,(R Z3201 u61 61),Z4057⟩,⟨(R u32 Z1196 32),Z2267,Z3591,(R u32 Z1196 32)⟩,⟨(R Z1443 u96 96),(R u98 (R u82 Z2587 82) 98),Z3837,(R Z1443 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R Z694 u13 13),(R u98 Z1828 98),(R Z2883 u55 55),Z3954⟩,⟨(R u82 Z1007 82),(R u57 Z2074 57),(R u125 Z3212 125),Z4063⟩,⟨Z1212,Z2273,Z3613,Z1212⟩⟩,⟨⟨(R u1 Z206 1),Z1535,Z2671,Z3882⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3999⟩,⟨Z1052,(R u98 Z2145 98),Z3317,Z4119⟩,⟨(R u57 Z1248 57),Z2341,Z3670,(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R u82 Z914 82),(R u103 Z1985 103),Z3085,Z4020⟩,⟨(R u82 Z1103 82),(R u75 Z2205 75),Z3434,Z4137⟩,⟨Z1341,(R u63 Z2394 63),Z3760,Z1341⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R u103 Z1778 103),Z2779,Z3933⟩,⟨Z961,(R u103 Z2043 103),(R u127 (R u125 Z3152 125) 127),Z4042⟩,⟨(R (R Z1177 u95 95) u119 119),Z2253,Z3540,Z4158⟩,⟨(R u32 Z1411 32),Z2511,Z3813,(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1500,Z2636,Z3860⟩,⟨Z788,(R u98 Z1838 98),Z2901,Z3959⟩,⟨(R u82 Z1012 82),Z2086,(R u63 Z3235 63),Z4085⟩,⟨Z1224,(R (R Z2299 u13 13) u61 61),Z3617,Z1224⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R Z1547 u96 96),Z2680,Z3886⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),(R u57 Z2969 57),Z4004⟩,⟨Z1065,(R u98 Z2157 98),Z3327,(R Z4124 u109 109)⟩,⟨Z1288,Z2345,Z3719,Z1288⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u98 Z1735 98),Z2745,Z3917⟩,⟨Z923,(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R Z3092 u59 59),Z4026⟩,⟨(R u82 Z1114 82),Z2224,Z3456,Z4142⟩,⟨(R (R (R Z1366 u11 11) u31 31) u59 59),Z2453,Z3765,(R (R (R Z1366 u11 11) u31 31) u59 59)⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R u103 Z1790 103),Z2793,Z3938⟩,⟨Z966,(R u103 Z2047 103),Z3177,Z4046⟩,⟨Z1182,Z2257,Z3574,Z4164⟩,⟨Z1423,(R u34 (R u18 Z2551 18) 34),Z3826,Z1423⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u32 Z1504 32),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z792,Z1872,(R (R Z2909 u119 119) u128 128),Z3983⟩,⟨Z1032,Z2117,(R u63 Z3267 63),Z4095⟩,⟨(R Z1233 u96 96),Z2329,Z3632,(R Z1233 u96 96)⟩⟩,⟨⟨Z276,(R u32 Z1623 32),Z2691,Z3900⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z2991,Z4009⟩,⟨(R u18 Z1077 18),Z2166,Z3335,(R Z4128 u109 109)⟩,⟨(R u18 Z1299 18),Z2369,Z3733,(R u18 Z1299 18)⟩⟩,⟨⟨Z471,(R u98 Z1740 98),Z2755,Z3922⟩,⟨Z936,Z2025,Z3111,Z4030⟩,⟨Z1126,Z2230,Z3493,Z4149⟩,⟨Z1394,Z2460,Z3787,Z1394⟩⟩,⟨⟨Z565,(R u34 Z1800 34),Z2804,Z3943⟩,⟨(R u18 Z972 18),Z2054,(R Z3198 u61 61),Z4054⟩,⟨(R u32 Z1190 32),Z2262,Z3585,(R u32 Z1190 32)⟩,⟨Z1436,(R u98 (R u82 Z2577 82) 98),Z3832,Z1436⟩⟩⟩,⟨⟨⟨Z159,(R u32 Z1514 32),Z2653,Z3876⟩,⟨(R u32 Z797 32),(R u103 Z1894 103),(R u57 Z2922 57),Z3995⟩,⟨Z1043,(R u34 Z2128 34),(R u63 (R u32 Z3271 32) 63),Z4115⟩,⟨(R u57 Z1239 57),Z2333,Z3641,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z295 u66 66),(R u32 (R Z1630 u31 31) 32),Z2700,Z3907⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3010,Z4015⟩,⟨(R u18 Z1088 18),(R (R Z2193 u11 11) u59 59),Z3380,Z4133⟩,⟨(R u82 Z1325 82),Z2375,Z3745,(R u82 Z1325 82)⟩⟩,⟨⟨Z498,Z1754,Z2768,Z3929⟩,⟨Z948,(R u103 Z2039 103),(R (R Z3119 u123 123) u128 128),Z4036⟩,⟨(R (R Z1151 u31 31) u55 55),Z2240,Z3500,Z4153⟩,⟨(R u32 Z1401 32),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3803,(R u32 Z1401 32)⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R u34 Z1811 34),Z2872,Z3950⟩,⟨(R u18 Z985 18),Z2064,(R u125 Z3208 125),Z4058⟩,⟨(R u32 Z1197 32),Z2268,Z3593,(R u32 Z1197 32)⟩,⟨(R Z1445 u96 96),Z2594,Z3840,(R Z1445 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z1470 u13 13) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R Z695 u13 13),(R u98 Z1829 98),(R Z2884 u55 55),Z3955⟩,⟨(R u82 Z1008 82),(R u57 Z2076 57),(R u125 Z3213 125),Z4064⟩,⟨Z1214,Z2277,Z3614,Z1214⟩⟩,⟨⟨(R u1 Z207 1),Z1536,Z2673,Z3883⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),Z2965,Z4000⟩,⟨Z1053,(R u98 Z2148 98),Z3318,Z4120⟩,⟨(R u57 Z1251 57),Z2342,Z3697,(R u57 Z1251 57)⟩⟩,⟨⟨Z395,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3086,Z4023⟩,⟨(R u82 Z1107 82),(R u75 Z2211 75),Z3437,Z4139⟩,⟨Z1343,Z2435,Z3762,Z1343⟩⟩,⟨⟨(R u75 Z547 75),(R u103 Z1779 103),Z2781,Z3934⟩,⟨Z962,(R u103 Z2044 103),(R u127 (R u125 Z3154 125) 127),Z4043⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2254,Z3542,Z4160⟩,⟨(R u32 Z1412 32),(R (R Z2538 u97 97) u121 121),Z3816,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1501 32),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨(R u32 Z789 32),(R u98 Z1839 98),Z2904,Z3960⟩,⟨Z1023,(R (R (R Z2114 u73 73) u97 97) u121 121),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4088⟩,⟨Z1227,(R (R Z2300 u13 13) u61 61),Z3618,Z1227⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u32 Z1617 32),Z2681,Z3895⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R u57 Z2971 57),Z4005⟩,⟨Z1074,(R u98 Z2158 98),Z3328,(R Z4125 u109 109)⟩,⟨(R u18 Z1290 18),Z2354,Z3721,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u98 Z1736 98),(R u125 Z2746 125),Z3918⟩,⟨Z924,(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R Z3093 u59 59),Z4027⟩,⟨(R u82 Z1115 82),Z2226,Z3488,Z4144⟩,⟨(R (R (R Z1367 u11 11) u31 31) u59 59),Z2456,Z3773,(R (R (R Z1367 u11 11) u31 31) u59 59)⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R u103 Z1791 103),Z2794,Z3939⟩,⟨Z967,Z2051,Z3194,Z4048⟩,⟨(R u32 Z1184 32),Z2258,Z3575,Z4167⟩,⟨Z1424,(R u34 (R u18 Z2557 18) 34),Z3827,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1510,(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨(R u32 Z793 32),(R Z1875 u39 39),(R (R Z2910 u119 119) u128 128),Z3984⟩,⟨Z1037,(R u34 Z2119 34),(R u63 (R u32 Z3268 32) 63),Z4099⟩,⟨(R Z1234 u96 96),Z2330,Z3633,(R Z1234 u96 96)⟩⟩,⟨⟨Z287,(R u32 (R Z1627 u31 31) 32),Z2696,Z3901⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z3003,Z4010⟩,⟨(R u18 Z1081 18),Z2170,Z3337,(R Z4129 u109 109)⟩,⟨(R u18 Z1302 18),Z2370,Z3735,(R u18 Z1302 18)⟩⟩,⟨⟨Z472,(R u98 Z1742 98),Z2756,Z3923⟩,⟨Z937,Z2027,Z3112,Z4032⟩,⟨Z1129,Z2231,Z3495,Z4150⟩,⟨(R u32 Z1395 32),Z2472,Z3789,(R u32 Z1395 32)⟩⟩,⟨⟨(R Z588 u11 11),(R u34 Z1801 34),Z2805,Z3944⟩,⟨(R u18 Z974 18),Z2055,(R Z3199 u61 61),(R Z4055 u109 109)⟩,⟨(R u32 Z1191 32),Z2265,Z3587,(R u32 Z1191 32)⟩,⟨Z1440,(R u98 (R u82 Z2583 82) 98),Z3833,Z1440⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u32 Z1515 32),Z2654,Z3879⟩,⟨Z830,(R (R Z1903 u97 97) u109 109),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3996⟩,⟨Z1044,(R u34 Z2132 34),(R u63 Z3272 63),Z4116⟩,⟨(R u57 Z1242 57),Z2335,Z3642,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 (R Z1631 u31 31) 32),Z2706,(R Z3908 u109 109)⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),(R Z3015 u121 121),Z4016⟩,⟨(R u18 Z1089 18),(R (R Z2195 u11 11) u59 59),Z3384,Z4134⟩,⟨(R u82 Z1328 82),(R Z2380 u109 109),Z3756,(R u82 Z1328 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1766,Z2769,(R Z3930 u109 109)⟩,⟨Z950,(R u103 Z2040 103),(R (R Z3120 u123 123) u128 128),Z4039⟩,⟨(R (R Z1153 u31 31) u55 55),Z2242,Z3517,Z4154⟩,⟨Z1404,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3805,Z1404⟩⟩,⟨⟨(R u79 (R u77 Z658 77) 79),(R u34 Z1813 34),Z2875,(R Z3951 u109 109)⟩,⟨(R u82 Z997 82),Z2065,(R u125 Z3209 125),Z4059⟩,⟨(R u32 Z1200 32),Z2269,Z3595,(R u32 Z1200 32)⟩,⟨(R Z1446 u96 96),Z2598,Z3841,(R Z1446 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
