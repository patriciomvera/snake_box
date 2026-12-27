import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136353267253326) (lf 141838208024582) (lf 141838208024582)) (lf 1071953480082833550) (lf 133605361377491) (lf 1693419988130267192)) (node (lf 927837190414786698) (lf 16443154611) (lf 990912328639266970) (lf 3309861)) (node (lf 6107389979) (lf 1745101) (lf 1013431976714698912) (lf 3408225)) (node (lf 127005875364007) (lf 15906611405) (lf 16040714415) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 126458870415456) (lf 13356032135) (lf 13356032135)) (lf 132503030849709) (lf 7852499029) (lf 1711436585126035516)) (node (lf 1204243) (lf 66524816023607) (lf 139103322218715) (lf 3522871)) (node (lf 51131384569883) (lf 118211393151111) (lf 128108608643239) (lf 3285391)) (node (lf 11342766217) (lf 8781650092566125297806) (lf 132506789224625) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 136355548954736) (lf 2885902347) (lf 2885902347)) (lf 8855234388183685070992) (lf 14430126278) (lf 3285391)) (node (lf 954862087250813074) (lf 102816283967642) (lf 9298167940976811344028) (lf 3547567)) (node (lf 106113677893785) (lf 13490512009) (lf 13282196222757367775272) (lf 3219847)) (node (lf 95669055742090) (lf 132505178595533) (lf 134156727894226) (lf 126456051843126))) (node (node (lf 95118293049483) (lf 133603213615283) (lf 103972048106303450790821912) (lf 3211543)) (node (lf 87971199090824) (lf 95509714830349899919687724) (lf 15101321431) (lf 3244369)) (node (lf 1482925) (lf 1679437) (lf 1941613) (lf 105562780467216)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 139104664576213) (lf 117660629778496)))) (node (node (node (node (lf 9799024774) (lf 126458199326806) (lf 9799024774) (lf 9799024774)) (lf 35737416622121) (lf 1089990970954121427) (lf 16712106216)) (node (lf 1225023082331250696) (lf 3825655859) (lf 53332555817037) (lf 3162411)) (node (lf 102814874558603) (lf 56630151028807) (lf 123709823778976) (lf 3539297)) (node (lf 1035927981531660455) (lf 1695823) (lf 62129722499121) (lf 1245208))) (node (node (node (lf 84122371432583) (lf 136354475212896) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783057) (lf 14295916693) (lf 16980541660)) (node (lf 3422773267) (lf 66524816023605) (lf 139103053766861) (lf 3391803)) (node (lf 121506840682651) (lf 1035941177416278150) (lf 1071984270166999238) (lf 3506545)) (node (lf 15637749897) (lf 53331750412365) (lf 1085498367650955440) (lf 136349911810076))) (node (node (lf 11476770955) (lf 1466419) (lf 66526426882133) (lf 3449251)) (node (lf 450585) (lf 102816283967642) (lf 1826911) (lf 3293509)) (node (lf 123708011454621) (lf 1044949476249747592) (lf 136904835915977) (lf 3359103)) (node (lf 3288703019) (lf 114912858284177) (lf 2007157) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 12765570287955625000986) (lf 3391773)) (node (lf 10738671752) (lf 1441187618913452080) (lf 14967038159) (lf 3424599)) (node (lf 30239724199943) (lf 7315529805) (lf 1639378441399271468) (lf 123154966773776)) (node (lf 1360113478899417126) (lf 1728595) (lf 136905641074869) (lf 1572928)))) (node (node (node (node (lf 319495) (lf 136353804124246) (lf 319495) (lf 319495)) (lf 35737416605713) (lf 1089990970954113170) (lf 16712106216)) (node (lf 97317584773257) (lf 12282380454) (lf 68725987057749) (lf 3506479)) (node (lf 120409073868939) (lf 12027664488512367419398) (lf 1884387) (lf 3424615)) (node (lf 3288670247) (lf 1504253957890457670) (lf 1657386792527724592) (lf 138548666662936))) (node (node (node (lf 110511187370119) (lf 133056342933606) (lf 110511187370119) (lf 110511187370119)) (lf 132504104607917) (lf 1098999269653364884) (lf 1958111)) (node (lf 14161191059) (lf 1531963) (lf 123709890928797) (lf 3277117)) (node (lf 720662262378037388) (lf 5973286983) (lf 1908841) (lf 3309941)) (node (lf 32438747488267) (lf 62127843434513) (lf 1666395641519816786) (lf 1425454))) (node (node (lf 13624270987) (lf 63225878470707) (lf 66526426882121) (lf 3383707)) (node (lf 5838921747) (lf 68723839311931) (lf 794719) (lf 3293515)) (node (lf 123708011454609) (lf 1486237360156401674) (lf 136905372803241) (lf 3473791)) (node (lf 7315267629) (lf 132506252353741) (lf 68727597867093) (lf 119859250413626))) (node (node (lf 96216999387275) (lf 1482805) (lf 122610379350171) (lf 3440927)) (node (lf 1946378251) (lf 1581232) (lf 1585320401457348696) (lf 3359067)) (node (lf 10847144907794660253702) (lf 7315496973) (lf 139104127393965) (lf 133050571571216)) (node (lf 166029410254886) (lf 63227757748243) (lf 1135041812513849524) (lf 138551351017536)))) (node (node (node (node (lf 11208302727) (lf 1785946) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 7852433491) (lf 68727329235005)) (node (lf 7674638247921714299016) (lf 35737953558581) (lf 68725987057693) (lf 3162419)) (node (lf 981886983818403978) (lf 113812943986823) (lf 1612345848116297798) (lf 3309929)) (node (lf 7046832169) (lf 131405532684431) (lf 132507192074417) (lf 113260167282716))) (node (node (node (lf 900812294115631238) (lf 1982578) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030800529) (lf 12617996333166656897094) (lf 3195139)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 139103053717661) (lf 3440961)) (node (lf 990878240020267148) (lf 7047159881) (lf 66527500754985) (lf 3424633)) (node (lf 96218878664843) (lf 53331750363153) (lf 134706483716307) (lf 113261912113206))) (node (node (lf 7453250302387237781643) (lf 102816619602099) (lf 66526963769417) (lf 3244301)) (node (lf 5838921735) (lf 35738221912093) (lf 6376054863) (lf 3490127)) (node (lf 1008911880453030032) (lf 119860593524939) (lf 1117024664621465768) (lf 85771570872336)) (node (lf 11879686315) (lf 123709085524113) (lf 13724936103172250435636) (lf 131953878499386))) (node (node (lf 113811198713999) (lf 3825639445) (lf 999920078253867210) (lf 3178789)) (node (lf 3959644179) (lf 696397) (lf 123710025212113) (lf 3244381)) (node (lf 127005338443943) (lf 13758980237) (lf 16175194319) (lf 100065759117336)) (node (lf 97318524477583) (lf 120410953392339) (lf 66528306077753) (lf 126457662455886))))) (node (node (node (node (node (lf 1138823) (lf 138552290541646) (lf 1138823) (lf 1138823)) (lf 1071952929991475342) (lf 120410953375891) (lf 1693419988130136120)) (node (lf 927837190414786694) (lf 16443154581) (lf 999919527894007962) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 14228750536) (lf 123709958095008) (lf 3440993)) (node (lf 127005338427527) (lf 14832738445) (lf 1080995317645164718) (lf 119856968712216))) (node (node (node (lf 891803995215036551) (lf 1835104) (lf 891803995215036551) (lf 891803995215036551)) (lf 106114751783081) (lf 7852433429) (lf 139104664527069)) (node (lf 221203) (lf 66524279136297) (lf 123709890977949) (lf 3178809)) (node (lf 10478164998020038606868) (lf 127007486173319) (lf 128108608413863) (lf 3375473)) (node (lf 15637749927) (lf 8781650092566125265038) (lf 1085498367919587536) (lf 1277980))) (node (node (node (lf 5033385995) (lf 138554572243056) (lf 5033385995) (lf 5033385995)) (lf 8855301943827497320592) (lf 14899929286) (lf 3293443)) (node (lf 954862087519248530) (lf 12550815914) (lf 9298167940976811278492) (lf 3178821)) (node (lf 123705863938201) (lf 15638077641) (lf 136905372803303) (lf 3375485)) (node (lf 102266125508746) (lf 114912858316945) (lf 134156727894194) (lf 1490998))) (node (node (lf 112710479093899) (lf 102816619585683) (lf 1794139) (lf 3244315)) (node (lf 87971199090824) (lf 95509714816837451367415836) (lf 15101321423) (lf 3342673)) (node (lf 12081004712) (lf 5436448843) (lf 68727060930637) (lf 113259361976336)) (node (lf 15906218125) (lf 8855378520966094717072) (lf 139104664576181) (lf 119859653066816)))) (node (node (node (node (lf 1105927) (lf 1753174) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 981902380739747986) (lf 2040052)) (node (lf 88520417992841) (lf 3825655847) (lf 68725987057755) (lf 3309867)) (node (lf 120407060603019) (lf 56630687899719) (lf 1859683) (lf 3162467)) (node (lf 1035923583082487942) (lf 12322848423588720623686) (lf 62129454063665) (lf 131951596797976))) (node (node (node (lf 92918464454791) (lf 138553498501216) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 16443482325) (lf 16980476124)) (node (lf 5570453523) (lf 66524816023593) (lf 121510733389981) (lf 3506491)) (node (lf 121506572230805) (lf 1035945575462789254) (lf 1071984270166999206) (lf 3539313)) (node (lf 1044931881915957384) (lf 53331750412361) (lf 1085497268139327664) (lf 138548935098396))) (node (node (lf 13624254603) (lf 32439284441139) (lf 53332287348809) (lf 3482023)) (node (lf 712729) (lf 35738222026805) (lf 6510338139) (lf 3342661)) (node (lf 106113677861009) (lf 1663051) (lf 136904835915945) (lf 3383707)) (node (lf 4094009387) (lf 132506252353743) (lf 68727597867123) (lf 105565599039546))) (node (node (lf 112711552966797) (lf 837769598330101906) (lf 12765570287955624935450) (lf 3490077)) (node (lf 87971199090824) (lf 175926223011896) (lf 1008928926708973774) (lf 3490135)) (node (lf 56628540203047) (lf 5436448781) (lf 139104396091597) (lf 126453501706256)) (node (lf 1360113478899417126) (lf 50033618231379) (lf 139104664330421) (lf 131954281152576)))) (node (node (node (node (lf 581639) (lf 138552827412566) (lf 581639) (lf 581639)) (lf 62126769446957) (lf 1744981) (lf 2072701)) (node (lf 114909770817673) (lf 1499314) (lf 53332555767837) (lf 3522863)) (node (lf 837755303000948874) (lf 12027736550504451858438) (lf 1982691) (lf 3457383)) (node (lf 3825541159) (lf 114912858300615) (lf 1657386792259289136) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 136354877866086) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833297) (lf 1761367) (lf 1949918)) (node (lf 12013756563) (lf 33539064422427) (lf 139103322218701) (lf 3350935)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 66528037642343) (lf 3342709)) (node (lf 1342097980676988938) (lf 62128917192781) (lf 1666395641519816754) (lf 131953073193006))) (node (node (lf 11476885643) (lf 11289668611578937106450) (lf 66526426882073) (lf 3178761)) (node (lf 450567) (lf 68723570860061) (lf 6376087639) (lf 3342667)) (node (lf 1008894837687255184) (lf 120410416455883) (lf 132506789159081) (lf 3506559)) (node (lf 4094009357) (lf 123709085556881) (lf 68727597867061) (lf 123157785346106))) (node (node (lf 113809185431691) (lf 3825639475) (lf 121510733439179) (lf 3473695)) (node (lf 3959660571) (lf 1581216) (lf 1585320401457348688) (lf 3391835)) (node (lf 10847144912192706764806) (lf 14027432139) (lf 131957301805228) (lf 136349106503696)) (node (lf 97318524510375) (lf 12470404365078758055954) (lf 1135043461982617780) (lf 117661569302606)))) (node (node (node (node (lf 13355786375) (lf 131956025983066) (lf 13355786375) (lf 13355786375)) (lf 91882494582086001678942224) (lf 6241853525) (lf 1711436585663037532)) (node (lf 7674638256168252850316) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3277107)) (node (lf 981886983751221386) (lf 127008023060679) (lf 1612345848116297766) (lf 3342697)) (node (lf 3825541129) (lf 8781650092566125297862) (lf 132507057856721) (lf 117658213859356))) (node (node (node (lf 900812294652502150) (lf 2031736) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607889) (lf 122609976631495) (lf 3219847)) (node (lf 99516071190675) (lf 1414163272302936090) (lf 139103053652125) (lf 3473729)) (node (lf 990879889489035404) (lf 5973286921) (lf 66528037642313) (lf 3449251)) (node (lf 102815948431499) (lf 62128917192721) (lf 134706483716275) (lf 117659958689846))) (node (node (lf 9887797121271134789642) (lf 100617462112403) (lf 53332287234073) (lf 3457297)) (node (lf 10256777044238889271302) (lf 68723839311917) (lf 778327) (lf 3539279)) (node (lf 160532187676712) (lf 113263389532298) (lf 1080992019110232232) (lf 95667175669776)) (node (lf 11611234445) (lf 132505178546321) (lf 139104933028083) (lf 136351925076026))) (node (node (lf 113811198697611) (lf 7852204085) (lf 8191345281055680184474) (lf 3195173)) (node (lf 6107127827) (lf 178126521466952) (lf 123710025212065) (lf 3342685)) (node (lf 100616656707719) (lf 14832771277) (lf 16175194287) (lf 102264782405656)) (node (lf 131403519221927) (lf 133605092925651) (lf 66528305946681) (lf 1687630))))) (node (node (node (node (node (lf 1204359) (lf 119861129461846) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 133605092909203) (lf 1693419987324829752)) (node (lf 1187857) (lf 1499191) (lf 1810525) (lf 3162407)) (node (lf 102814874558611) (lf 1630279) (lf 1013431976714698912) (lf 3490145)) (node (lf 127005875298439) (lf 15906480269) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 14832804051) (lf 139104597410012)) (node (lf 417811) (lf 66524279136281) (lf 139103053766869) (lf 3211577)) (node (lf 10478164998020038606860) (lf 127008023044231) (lf 131407143526599) (lf 3457393)) (node (lf 11879653513) (lf 8781650092016033906830) (lf 1085498367919587504) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 138555109113976) (lf 5033517067) (lf 5033517067)) (lf 8855301943827497287824) (lf 122060220809414) (lf 3326211)) (node (lf 204819) (lf 12550815898) (lf 9298154428528259072156) (lf 3195205)) (node (lf 106113677893777) (lf 14027399305) (lf 132506789404873) (lf 3391869)) (node (lf 102266259726474) (lf 123709085573321) (lf 134156727763122) (lf 131953610063926))) (node (node (lf 112711552835723) (lf 133603213631667) (lf 51133398212635) (lf 3326235)) (node (lf 10738671764) (lf 1581121) (lf 14967070935) (lf 3162451)) (node (lf 1368103) (lf 6241755211) (lf 68727060930605) (lf 117657408552976)) (node (lf 1062946280693907596) (lf 8855446076609906966672) (lf 139104933028053) (lf 123158187999296)))) (node (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (lf 62126769446959) (lf 1089988771796639890) (lf 16712106216)) (node (lf 114908697059465) (lf 1396146674501828646) (lf 53332555816989) (lf 3359023)) (node (lf 120409073885339) (lf 56629748359175) (lf 23757373539) (lf 3309923)) (node (lf 1035927981128999046) (lf 1504253957957607498) (lf 1657386792527921232) (lf 133051108442136))) (node (node (node (lf 110510650499207) (lf 1884262) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 14832803989) (lf 139104597410012)) (node (lf 10403094675) (lf 66524816023577) (lf 139103053766813) (lf 3522875)) (node (lf 121506840682645) (lf 1646665) (lf 1071984270166769830) (lf 3391859)) (node (lf 1400875) (lf 62128917192783) (lf 1990771) (lf 105564793733166))) (node (node (lf 10403045515) (lf 63225610018867) (lf 66526963769431) (lf 3514795)) (node (lf 450579) (lf 35738222026797) (lf 6510338135) (lf 3211591)) (node (lf 123705863905425) (lf 50033081294923) (lf 128108608430249) (lf 3408255)) (node (lf 4094042157) (lf 123709085573265) (lf 66528306159701) (lf 113262180548666))) (node (node (lf 918828891648401546) (lf 1089971177462849682) (lf 12765570287405265141786) (lf 3359007)) (node (lf 1269787) (lf 175926223011888) (lf 1843297) (lf 3211609)) (node (lf 56628003266567) (lf 7315628109) (lf 139104396091565) (lf 1179664)) (node (lf 166029477404714) (lf 63227757764691) (lf 1135043461982863540) (lf 133053792796736)))) (node (node (node (node (lf 4765048839) (lf 123159932829786) (lf 4765048839) (lf 4765048839)) (lf 35737416572945) (lf 5973385299) (lf 68727329366109)) (node (lf 6493974569610265067656) (lf 1499302) (lf 68725987057741) (lf 3178801)) (node (lf 981870491076804746) (lf 118211393167559) (lf 1892455) (lf 3178857)) (node (lf 2751782921) (lf 131405666967751) (lf 132507192107217) (lf 102265050841116))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 106114751733905) (lf 5973401683) (lf 3162371)) (node (lf 14161240211) (lf 32439015923739) (lf 123709890863261) (lf 3375425)) (node (lf 990879889489084564) (lf 5973352521) (lf 62129454243881) (lf 3252619)) (node (lf 1342104577746755594) (lf 53331750395921) (lf 1666395641519685682) (lf 102266795671606))) (node (node (lf 13624369291) (lf 11289920813158069854226) (lf 66526963769429) (lf 3227913)) (node (lf 712711) (lf 35738221977629) (lf 6376087631) (lf 3359055)) (node (lf 1008911880453062808) (lf 113813212455051) (lf 136904835670185) (lf 3539327)) (node (lf 7315365933) (lf 132505178579089) (lf 13724918087124272185396) (lf 126456320278586))) (node (node (lf 96216999387271) (lf 4094074931) (lf 121510733439131) (lf 3490079)) (node (lf 6107144219) (lf 12953452704) (lf 1585320401457315920) (lf 3440987)) (node (lf 100617059377319) (lf 14832738507) (lf 138554371571884) (lf 138548129792016)) (node (lf 97318524510351) (lf 12470512451469814947858) (lf 2039929) (lf 119860592590926)))) (node (node (node (node (lf 11208351879) (lf 136354072559706) (lf 11208351879) (lf 11208351879)) (lf 106114751783085) (lf 7852466261) (lf 1711436585663037500)) (node (lf 7674638256168252850312) (lf 35737953558569) (lf 123709890978005) (lf 3359031)) (node (lf 1286173) (lf 118210990497927) (lf 1612345848116068390) (lf 3244397)) (node (lf 7046897705) (lf 8191291231262545068174) (lf 132507057856689) (lf 119857237147676))) (node (node (node (lf 1138699) (lf 2064508) (lf 1138699) (lf 1138699)) (lf 7084346957107568115856) (lf 122060220809414) (lf 3227907)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 9298167940976811344076) (lf 3506497)) (node (lf 19193905178) (lf 14027399367) (lf 66528037642281) (lf 3506553)) (node (lf 102816082649227) (lf 101553901283135817486237712) (lf 134706483585203) (lf 119858981978166))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 66526963769369) (lf 3490065)) (node (lf 1253401) (lf 68723839311901) (lf 778319) (lf 3178833)) (node (lf 1417385) (lf 119860459298954) (lf 1117020816129196200) (lf 100065222246416)) (node (lf 15906218155) (lf 132506252353681) (lf 136905641320661) (lf 138550948364346))) (node (node (lf 113811198697607) (lf 7852236853) (lf 999920078253867162) (lf 3227941)) (node (lf 3959644171) (lf 1679561) (lf 123710025113761) (lf 3318163)) (node (lf 127005875314855) (lf 15906513101) (lf 16040911055) (lf 105563317338136)) (node (lf 1071953480082866342) (lf 133605361361107) (lf 66527500640313) (lf 131955220676686))))) (node (node (node (node (node (lf 1204363) (lf 123159664394326) (lf 1204363) (lf 1204363)) (lf 35737416622125) (lf 133605361344659) (lf 16712106216)) (node (lf 1225023082331250700) (lf 31339772796967) (lf 53332555817045) (lf 3211559)) (node (lf 120407060603027) (lf 47834058006599) (lf 123709957996704) (lf 3514795)) (node (lf 819750800968704134) (lf 8707854109071898132620) (lf 62129722695729) (lf 126454038577176))) (node (node (node (lf 9740205152083657170950) (lf 133055940280416) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 132503030849705) (lf 16443416787) (lf 16980541676)) (node (lf 679955) (lf 35737953542169) (lf 121510733455517) (lf 3359035)) (node (lf 88521223397525) (lf 963883583378350214) (lf 127008828350631) (lf 3482023)) (node (lf 15637815465) (lf 1712209) (lf 1085498367919390896) (lf 133051376877596))) (node (node (lf 10403029131) (lf 8855301943827363070096) (lf 53332287348821) (lf 3350935)) (node (lf 204807) (lf 12550750362) (lf 9298167940976408625308) (lf 3227973)) (node (lf 123705863938193) (lf 15638012041) (lf 132506789404841) (lf 3416479)) (node (lf 1417261) (lf 132505178595529) (lf 133605831098546) (lf 136351656640566))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 12765570287955625001034) (lf 3375389)) (node (lf 10268868744) (lf 35738222010417) (lf 14967070927) (lf 3293523)) (node (lf 56628003282983) (lf 6241787981) (lf 1639371844329504812) (lf 119856431841296)) (node (lf 1433647) (lf 8855446076609906933904) (lf 139104933028021) (lf 126456722931776)))) (node (node (node (node (lf 4764803079) (lf 133055269191766) (lf 4764803079) (lf 4764803079)) (lf 62125695688721) (lf 1089990970819895442) (lf 2040040)) (node (lf 114909770817679) (lf 12282380454) (lf 68725718605853) (lf 3457327)) (node (lf 120409073868947) (lf 56630687948871) (lf 23757471843) (lf 3342691)) (node (lf 1384489) (lf 1504253957957607494) (lf 1657386792527921200) (lf 136349643374616))) (node (node (node (lf 92919001325703) (lf 131956831289446) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766673) (lf 16443416725) (lf 3129438)) (node (lf 12013707411) (lf 94300641405253634983526424) (lf 139103322218709) (lf 3244349)) (node (lf 121506840682637) (lf 5436416071) (lf 1071983720075411622) (lf 3424627)) (node (lf 32438747504683) (lf 53331750412305) (lf 64329148555315) (lf 119858445107246))) (node (node (lf 11476787339) (lf 32439284424723) (lf 53332287348761) (lf 3547567)) (node (lf 712723) (lf 35738222026781) (lf 6510338127) (lf 3342663)) (node (lf 123708011454617) (lf 50033081278475) (lf 136905372803273) (lf 3441023)) (node (lf 3288702989) (lf 132505178595473) (lf 66528306159669) (lf 117660227125306))) (node (node (lf 918828892453707914) (lf 1089973376486105234) (lf 122610379350227) (lf 3408159)) (node (lf 1946378259) (lf 175926222979120) (lf 12986944728738600517712) (lf 3277145)) (node (lf 56628540137479) (lf 6241755149) (lf 132507057627309) (lf 131951059927056)) (node (lf 166029477404710) (lf 63228026216531) (lf 1117027414004367540) (lf 136352327729216)))) (node (node (node (node (lf 9597689991) (lf 126458467762266) (lf 9597689991) (lf 9597689991)) (lf 62126769446953) (lf 6241820755) (lf 68727329366077)) (node (lf 7674566190327676371080) (lf 12282380454) (lf 53332555702301) (lf 3211569)) (node (lf 981886983818403986) (lf 127007486189767) (lf 57731273482279) (lf 3211625)) (node (lf 3825606697) (lf 122609439662223) (lf 132507192107185) (lf 105563585773596))) (node (node (node (lf 110512261243017) (lf 1966192) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 5973401671) (lf 3187075)) (node (lf 14161436819) (lf 1414163272303001642) (lf 139103322218653) (lf 3408193)) (node (lf 990879889489084556) (lf 7047094345) (lf 66527500755017) (lf 3375481)) (node (lf 102816082665643) (lf 62128917192777) (lf 1666395090623021106) (lf 105565330604086))) (node (node (lf 13624500363) (lf 11289920815357093109778) (lf 53332287332377) (lf 3260681)) (node (lf 712759) (lf 68723839311925) (lf 778331) (lf 3457359)) (node (lf 1008911880453062800) (lf 120410416439435) (lf 1117024664621465800) (lf 83572547584016)) (node (lf 7315234829) (lf 132506252353737) (lf 13724936101522781667380) (lf 1523770))) (node (node (lf 113809185431687) (lf 4094107701) (lf 121510733373595) (lf 3522847)) (node (lf 50031738724379) (lf 12953452704) (lf 1585320401323098192) (lf 3490139)) (node (lf 96218610196615) (lf 15906480331) (lf 16175194343) (lf 85772107743256)) (node (lf 131403519221931) (lf 12470512453668838203410) (lf 66528306077785) (lf 123159127523406)))) (node (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (lf 97318524526737) (lf 5973385237) (lf 1711436585662906428)) (node (lf 7674638256168252833928) (lf 35737953558553) (lf 123709890977997) (lf 3424567)) (node (lf 33537051025421) (lf 127008023109831) (lf 128108608643271) (lf 3309933)) (node (lf 11879653543) (lf 8781587041621250719886) (lf 132507057660081) (lf 123155772080156))) (node (node (node (lf 1812045835) (lf 133057014022256) (lf 1812045835) (lf 1812045835)) (lf 8855301943827497320616) (lf 14899929298) (lf 3260675)) (node (lf 117108525703317) (lf 102816351084699) (lf 8265136760400524181660) (lf 3522881)) (node (lf 88521223381137) (lf 15638012103) (lf 13282160193960348811304) (lf 3187075)) (node (lf 102266259734699) (lf 123709085573325) (lf 133605898215603) (lf 123157516910646))) (node (node (lf 95117487743115) (lf 102816485367955) (lf 66526426767385) (lf 3522833)) (node (lf 5972893705) (lf 68723570810909) (lf 15101321435) (lf 3211601)) (node (lf 1482921) (lf 119860593516682) (lf 1117024664621220008) (lf 102264245534736)) (node (lf 11879686285) (lf 8855446076609906966728) (lf 136905641320629) (lf 113262583201856))) (node (node (lf 927820697673220230) (lf 12148170901) (lf 999920078253801626) (lf 3260709)) (node (lf 6107127819) (lf 1745097) (lf 123709958095056) (lf 3375457)) (node (lf 100617059360903) (lf 14027432077) (lf 16040911023) (lf 113259898847256)) (node (lf 1071953480082866318) (lf 120410819158163) (lf 1693419988130267224) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb610782190f59 0x1eb43ad820d0ec1 0xe9419e83a08eb7 0x211e3a5866c8f5b) (w 0x14cc41448498d6a 0x11743c3484b9042 0x213e3a586b4909b 0x1e2a428c84905d9)) (q (w 0x214e420882508ba 0x215603c83c30741 0x208235fc64f0d7d 0xb12426c833109a) (w 0x1cec39c485781da 0x1f4a42dc6b910b3 0x1d2c346485d8202 0x1ce439d870290bf))) (q (q (w 0x218630184f50e73 0x17fa431c4d109e9 0x4043ea48658a66 0x211c37f4867902e) (w 0x19443a4862e90d3 0x21b63a5874890d7 0x21c6317886f8dfe 0x1d2c353487389ea)) (q (w 0x1c4e32587128d4f 0x18bc436c86d0e6d 0x21de427868c90eb 0x1c8a43cc3430abd) (w 0xc0a43dc7490e96 0x19da43ec3c30792 0x1cd438e487f8c9e 0x15a617d85690d8e)))) (q (q (q (w 0xb1a32ec7070cb9 0x22060f680ed035a 0x19b43468883827a 0x5fc14a46518ca2) (w 0x1a3613282c28cdb 0x18ba442c20d05dd 0x193c3aa48878ea6 0x19ca33bc6770c5e)) (q (w 0x1e92444c68f0e4e 0xeec27a488b859e 0x223e080813c911b 0x13d4448c5fd0b25) (w 0x1ad437f872305de 0x225613480089127 0x19e434cc73f0d31 0xa3244bc15b04aa))) (q (q (w 0x6401d48998542 0x227619e84429137 0x227e010831b0315 0x192c33988570279) (w 0x77431348578d1e 0x228e35386b49143 0x2296320867f02b5 0x229e0a081430fc9)) (q (w 0x1f8c3f284a10fe1 0x22ae26f85029153 0x6ca456c7350d8d 0x220d9c6370d12) (w 0xb1c13188af837a 0x1c1c38248b1858a 0x1b5a45ac6bd1167 0x22de3a886d78e4e))))) (q (q (q (q (w 0x1b6245cc3d70a0d 0x192434f46d98e0e 0x1a7e43484f28c93 0x22ee3a287470d6d) (w 0x22f6083810b0011 0x22fe08281090011 0x1bfc460c74b0de1 0x1aa63a386a89187)) (q (w 0x231645f88bd0fa1 0x19e2463c8c10e85 0x1b2a0d9c15b0366 0x232634182fb0c8e) (w 0xe6a465c3c50605 0x127c46548cd863e 0x1d3e3a7862e9197 0x12ce25984af0605))) (q (q (w 0x233e254835308fd 0x1a3a468c4010879 0x1c08b48d38c96 0xefc18141178232) (w 0x23562be832a8233 0xae234ec74b0d39 0x1cec37448d78492 0x1a3c39387508dd3)) (q (w 0x23660f7868f8c5e 0xbd2349c64f0d25 0xa8440848db843a 0xa5a46ec7e10f76) (w 0x12a418148df8302 0x1eec22687c691c3 0x1d1c3a248e38f7e 0x19d6326867491cb)))) (q (q (q (w 0x1efc3f282a11051 0x1a943a0867a91cf 0x1c1427946a582b6 0x8740b1464d8c9a) (w 0x95c320869a91d3 0x1b0c17d46418cfe 0x56c32386828cff 0xbec13c86cb0c8f)) (q (w 0x1a0e026820284f3 0x23a2475c5db0c15 0x23b617888e98446 0x18ee31d867b02b5) (w 0x19ee16280530585 0xbb2477c85f0dfd 0x100c21f48f1916a 0x23d61ba835a91e7))) (q (q (w 0x22352c6a5055d 0x160431948f78376 0x23ee11582f091f3 0x2247ec5db0b85) (w 0x138c31948ff84c6 0x240e26684f29203 0x1bfc36ac74b0da9 0x1bca482c38f0e97)) (q (w 0xf4427f46f38e8e 0x17942a784b30606 0x210a483c60b0c1e 0x181a484c8350a86) (w 0x1b5c339490b8bb6 0x58a487c38f121b 0x151c296491182ea 0x53c179491382f2)))))) (q (q (q (q (q (w 0x245e0c08202922b 0xe8c1d0832b00ae 0x1eaa48cc07b0b02 0x1d2248dc2d1059e) (w 0x1d2631782ed109e 0xb7441e491d85ba 0x14cc28e491f8f46 0x6f434182c69243)) (q (w 0x4ac06146838c62 0x208a216c0ad085a 0x9fc061492389a2 0x249e0de81fe924b) (w 0xd0c2ae492980f6 0x1e82495c5a70b4a 0x1d4a496c7d501e6 0x98c14947538e0e))) (q (q (w 0x24c63258724925f 0x1e7c415848f1029 0x24d619183a29267 0x9b249bc20b05dd) (w 0xb0c49cc2c70166 0x1cbe39d872e9277 0x24f6024804f0129 0x16a42d2837d0ae9)) (q (w 0x25062ae85a8927f 0x24ac2ba82fd06fa 0x11f447a84829287 0x22ee45d82ea91eb) (w 0x13da4a2c3f90605 0x1cdc30244f78e72 0x252635a82ea928f 0x19e44a5c73f0c69)))) (q (q (q (w 0x180a4a6c15b0002 0x1d1c396494f88ba 0x254615087e88e5b 0x21dc17649539076) (w 0x924147487783da 0x18d4000495582ca 0xcf419546358c6e 0x255e0ec82f08c6f)) (q (w 0xe824acc5cb0b69 0x70a31bc3a50c6e 0x80c100895b83b2 0x257e21284c692bb) (w 0x258614f82a10f1d 0xc0a4b1c23705e1 0x193c3564965878e 0x1ab6152894e8c9f))) (q (q (w 0x186a27bc45d09ee 0xa84177494f8932 0x25a639c860492cf 0x192e392864b0d75) (w 0x2382392c5c90c51 0x25ae23c88e1894a 0x1c924b6c2810c51 0x43c23e496f890a)) (q (w 0x25ce0cf81fe92e3 0xae24bac3770c55 0x109c206497784a2 0x25ee1e383a292f3) (w 0x15ca4bec28104d9 0x1584315459f8b3e 0x260632782b692ff 0x18aa4c1c5450b45))))) (q (q (q (q (w 0x1cfc37249858856 0x232a4c3c6c30dcb 0xf2c27f48cb893a 0x262e10285909313) (w 0x26363d9820b0edd 0x26324c7c1e7041a 0x924149498d8eb6 0x264e15287ee9323)) (q (w 0x120a4cac3150885 0x1cec38849978802 0x1cee13782928e23 0x26662be831f0749) (w 0xc0a466c57d1199 0x841ce499b893e 0x584123499d803a 0x26861b9835a933f))) (q (q (w 0x168c2d381a70ab9 0x269619084449347 0x266a4d3c4250605 0x574121499b893a) (w 0xe4c21e4243848a 0x26a6298860e848b 0x4624d5c1a70c1d 0xefc4d34119878a)) (q (w 0xe5421e49ad878a 0x252c36143958a0e 0x1442361c2fb0002 0x93c4a6494b8afe) (w 0xf5c181424f8496 0x142e28585c287af 0x56a4d7c265052d 0x23c427848c99192)))) (q (q (q (w 0x130418084c291e3 0x130e38387288983 0x17024d8c401087d 0x128431449b38856) (w 0x26de2aa8606936b 0x262320c64102b5 0x23224dcc37b0706 0xaac211837103ae)) (q (w 0x49430f86210552 0x199c3a182eb0246 0x9942e341d78d6a 0x96e12d829286e3) (w 0x108e317886d0c05 0x21c427846678b96 0x26ee379874c90db 0x132c245862f08ce))) (q (q (w 0xd341a786c288cf 0xb7407a81d6937b 0x11e402a835a83af 0xb7417549bf88fa) (w 0xa042de85ee9383 0x27161c085749387 0x18c44e3c5430b51 0x272e0a082f29393)) (q (w 0x1b8617d88ad0dc1 0x181410285310b51 0xf5a456c2ad05de 0x7844e243d787a2) (w 0xb0a4e2c5a90b46 0x21a427a49cd8502 0x1112434c3af027a 0x80a4e7c4e9063e))))))) (q (q (q (q (q (q (w 0xe824b9c58112e6 0x13c24e8c055009a 0x1c12461c4691186 0xeb42c644c38986) (w 0x5f42a3852a8e0b 0x27561d584f493a7 0xbda4ebc45d09e1 0x67c0c549d9846a)) (q (w 0x18bc3a986ea93b7 0x27763a6862e8ea7 0xa524efc49910d9 0x122c43649e182f6) (w 0x1d143a3874c93c7 0x1d3630d87458c5e 0xea4365c6cb05f5 0x1bae38386ea93cb))) (q (q (w 0x27024f3c64f0ea9 0x1a824f4c7090d7e 0x7c1cd46a18d82 0x27b61e589eb8742) (w 0x27be1cd89eb0655 0x18c4274832b073d 0xe041be84fe93e3 0x21ee43d862e93e7)) (q (w 0x183a4fac23b05ed 0x1b1c17d49f78a96 0x14ac01083268d8f 0xc8c29749f98a52) (w 0x27ee2a186068647 0x18924fec01d0745 0xa404b46258bb6 0x28060d1855a93ff)))) (q (q (q (w 0x11aa501c5c90c3d 0x1b2417d4a058202 0x281e26b862e8d93 0x17042e382810be5) (w 0x282e0e885689413 0xbea506c7390bfd 0x1c1c37b4987930e 0x283e08884828def)) (q (w 0x1bc24f3c9e70c5d 0x2fc21846f1909e 0x213e4f484f08863 0x13ca4f3c9e70571) (w 0x21be2458a0710de 0x11a24f4c6d9071d 0x26224ddc62f1376 0x14c42ff498989c6))) (q (q (w 0x28462a185a2940f 0xe3a45bc8b70c5d 0x243c09e4a13860a 0x226e0d0889a921f) (w 0x233a492c0af1249 0x13944cb48cf89ce 0x233627488cc932f 0x13fa4c6c2e51319)) (q (w 0x16044944a1589c2 0x269627489a49253 0x215250bc4e11329 0x138c4f648558b02) (w 0x2866268888e93db 0x278a434c4dd10d1 0x132c46149e38996 0x243e26e890e9187))))) (q (q (q (q (w 0x2437c4d110dd 0x191400046438c86 0x18e631c80008c8b 0x231ec63d0001) (w 0x19e40ad40018c7e 0x19e633e815a8c7f 0xbea0adc68102b5 0x1d5431742fb8d8a)) (q (w 0x18be3a8862e8cfb 0x196a334c7470cd1 0x1c1c335465b8e4e 0x197e360865e8cd7) (w 0x1a12340c73f0e15 0x1cfc34446858e7e 0x18e63a086388d13 0x195217dc74105f5))) (q (q (w 0x1cd431e46558e6a 0x19e639a86788c7b 0x195a360c7350d8d 0x1c8400046578e42) (w 0x1b1637e86d08003 0x190a363c6fd0dcd 0x1bf436446438dfa 0x199635986648d93)) (q (w 0x270a322c6b30c89 0xdf42cf46b3884e 0x1b462bc89ec8b3f 0x1b22373c0031231) (w 0xe4237ec4510892 0x2502383c62f0dae 0x268c2ba81e102ba 0x1c8617386008e17)))) (q (q (q (w 0x239439b858f0c3a 0x18bc4ee886b1262 0x1cd600c818a8e4f 0x169a39fc2cf05d5) (w 0x14e446447418702 0x14c0e045378a6e 0x1d4605a82c48e8f 0x56a3aac86b0d69)) (q (w 0xd4c4f74919842e 0x270e2b589a29283 0x171a4d9c4251365 0x18ca4f6c5c3084e) (w 0x1441ae49ef8aee 0x28761d1839b1437 0x168c2d481e10ae9 0x28860678644943f))) (q (q (w 0xb6c3234a2381aa 0x289e2ee89fa944b 0x1642514c6f313b9 0x2dc2054a2b9262) (w 0x28be0a38504945b 0x1812518c75505dd 0x14c4519c2ef10b6 0x28d62d385a3040a)) (q (w 0x273251bc3e90b89 0x9242854a39835a 0x28ee2a189c48a17 0x187a51ec2650589) (w 0x1afc1754a3f91ca 0x290e3a1861e9483 0xbaa51fca3f0cdd 0x15844c54a458eaa)))))) (q (q (q (q (q (w 0x291e21386289317 0x58a524c01d0011 0xc1c4de4a4b846e 0x159c364871e949b) (w 0x14fa527c1d50e3f 0xe2528c63b0e2e 0x26fa529c0e702fa 0x158c4644a5589be)) (q (w 0x33c5264a578aca 0x17943144a4d8026 0x296e076847e94b3 0x10fa52ec54313f1) (w 0x192c2c94a5f87d2 0x123c234464b85de 0x2dc1494a6181ea 0x3b412482c494c7))) (q (q (w 0xfd64c383f494cb 0xc0a533c19d0a7d 0x58a534c4b90976 0x159a535c2390466) (w 0x151429445678e3a 0xb1238ec31b0aee 0xc6c2944a6d8502 0x169c1a185a494df)) (q (w 0x181413d85d694e3 0x17841fd85c094e7 0x29ce53985fe94eb 0xa5253bc5e30b85) (w 0xd941c54a7982fa 0xaac0ad4a7b86ce 0xbf42a28a1e94fb 0x29c1fb4a7f8aee)))) (q (q (q (w 0xddc1ad43f78872 0x17fc53386029503 0x8d611a816294cf 0x1b0636086f90935) (w 0x16cc2d880ab07e5 0x16c61bc80968157 0x282a37cc71d0605 0x1634505c59306da)) (q (w 0xc142214a838a66 0x2a1e323871a950b 0x39a544c03d0c69 0xcfc2954a8b924a) (w 0x15c0e04a8d8a5e 0x2a4608682c4951f 0xbba549c3250885 0x4241634a958d6a))) (q (q (w 0x11fc05a840c952f 0x2a6e16887489533 0x187a54ec30f0871 0x123c0eb4a9f8bf6) (w 0x2a8605b875083af 0xba2551c1d90e8d 0x174452b82ab042e 0x1746310861f0ba6)) (q (w 0x110a2e9c5630b19 0xd2c23f4aa58636 0x2aa61ad847e954f 0x26fc2068007016a) (w 0x2ab639284229557 0x2abe25584a70605 0x61a326c64d110d 0x2ac629585290042))))) (q (q (q (q (w 0xc0a51dc5771475 0x15242944ab38a9e 0x29be2a48a6e956b 0x183a55bc5430c1d) (w 0x2a6423c4ab98a9e 0x37e06f80889533 0xbb255dc2d105d5 0x179c3144abd85a2)) (q (w 0x2b0632286d2957f 0x2722561c30f071d 0x148c2204ac5874e 0x183c3058295084e) (w 0x2b2612c82c4958f 0x8f2565c03301d1 0x57c2f84acd83b2 0x13842214acf8ab6))) (q (q (w 0x2b4e1d385a895a3 0x1d4e3a983ef1539 0x182a54ec3a70b4d 0x22ec30f4ad58bbe) (w 0x2b5e11985aa9177 0x2b661c0837708f1 0x296a56dc37b0605 0x2b041a84a5b890a)) (q (w 0x2b762b686269583 0x2b7e181856b0c49 0x28b62e08a2d0b85 0x2a62570c2650525) (w 0x18ec34b4ae386a6 0xc8422146978436 0x2b9e2f2860a95cb 0x22574c4270605)))) (q (q (q (w 0x62a575c07700e6 0xc0a576c5510a86 0x29641814aef8bca 0x4f40788a2295e3) (w 0x18462e4861095e7 0xe8257acaaf08fd 0x172c30f4af7809e 0x1ce639c84f095f3)) (q (w 0x12fa366c2fb0d99 0x52c1794afb85fe 0x84c10b864695fb 0x2c06076813c95ff) (w 0x1752581c14505e5 0x1074582c6c90e62 0x101421f4b0784fa 0xfec2ee85c09613))) (q (q (w 0x1884583861a9617 0x25961e08964960f 0xc0c1e3854f143d 0x286c1d14b0d8af2) (w 0xe250dc31f119a 0x1b243984b0f8032 0x2c4e12485c29623 0x110a191c1850645)) (q (w 0x13d218fc31f09d2 0x17242da4a0d941a 0x2c5e2b5862a962b 0x2ad258cc56d02c5) (w 0x61a55ac57d062e 0xc042b94b1b833e 0x18142c582ee963b 0x22cc42c86b509ea)))))))) (q (q (q (q (q (q (q (w 0x2c7e443874f10d6 0x2234261c4c30b25 0xfbc21c488d8776 0x2c8e44a82c49643) (w 0x2c9620083150879 0x18a2593c5e70c15 0x8c45254b298bc6 0x2cb632782ba9657)) (q (w 0x2622597c0b70819 0x7843134b318942 0x2cd610282f09667 0x180259bc1d90381) (w 0x107c13c4b3991ce 0x48c0cb81cf06d6 0x12644274123824a 0xb7424c88f0824b))) (q (q (w 0x9e615687c6839f 0x278a1b5c70909e5 0x14f452b441f88ba 0x9840b1453b8a76) (w 0x213e22a88c88a7b 0x23c607c80fd0c89 0x2cee15482d705d5 0xb5c175827b0c3d)) (q (w 0x81c104863e967b 0x3ec07f8642967f 0x12d425883029683 0xb2c15382ea9687) (w 0x81c104815a968b 0x2d2608682c6968f 0x7e600e81f91635 0x7fa58dc0750401)))) (q (q (q (w 0x5e42954b4b8442 0x29ce5888a72969b 0x28ca588c2690589 0x4ea519c20d0a66) (w 0x18aa5a7c137015a 0x68c0c64b5183c2 0x9842ef85c296a7 0x2d5e0bc81fc96ab)) (q (w 0x2d6616380b30585 0x2d6e07a84d70279 0xe8a5aec3170605 0x2d861908b5f80ee) (w 0x7ba5b1c8e108f9 0x2b3c3054b6582ca 0x1a4c5b24acf8c1e 0x574110892a96cf))) (q (q (w 0x2dae34981ec96d3 0x2b6a2bac1dd0ae9 0x2b6e241847f084a 0x171c2e0828104d5) (w 0x2dbe0ee816296db 0xb1a5b8c1cb1299 0x60414a4b73837a 0x2dde48d87d696eb)) (q (w 0x14a429781a3030d 0x24d62be893496f3 0xe941d0833d15b5 0x62c0af873a96f7) (w 0x2194414473b852a 0x5b40b3894c96fb 0x5b6366831082cf 0x7aa188c72d0b69))))) (q (q (q (q (w 0x94414646cd8d26 0x2e0611882f096ff 0x6fa4cac9950605 0xcfc2214b8383b2) (w 0x7740f18058970b 0x7400f852e970f 0x233e46783029713 0x283c206842508fd)) (q (w 0x2e36212840c9717 0x20825c7c5790c65 0xc644bd4b9182d6 0xcfc1d143198af2) (w 0xf1e2bc83c7143e 0xbfc2528a4716c5 0x141c258811892f7 0x15c43154a1f8a06))) (q (q (w 0x2e561ba835c9727 0x144a5cbc5230315 0xcfc1954b998b5a 0x2e761d885929737) (w 0x1e625c8cb910f7d 0x1e925cfc7cd01e6 0x13125d0c7d901e6 0x131627f85070252)) (q (w 0xe425d1c3ad0719 0x1ff44178ba5861e 0xb444c0867c974f 0x1584242862a9303) (w 0x7f40268a489753 0x6dc0b14a4983fe 0x2eb645782c69757 0x2ebe1638b591491)))) (q (q (q (w 0x10ac2f74bb1836e 0xa5a5d9c62b0c4e 0x15ec0fe4bb582fe 0x1ce639c8602976f) (w 0x1f825dcca8d064d 0x9b25ddc7e7061e 0x26142f74bbd8bb6 0xe042bd8572930b)) (q (w 0x228431486270382 0x15b42bd8b68977f 0x26164c285ec96d3 0x2f061d783bb0ff9) (w 0x2f0e245848d0f55 0x1e0a5e2c1b70f61 0x1e525e3c81d08ba 0x58a5e4c7d3091a))) (q (q (w 0x207a5e5c76d043e 0x2f0e5e1879d0932 0x1dc25e6c5cb1071 0x189a5e7c7750b96) (w 0x7640b14bd18b2e 0x2f562ed862697a7 0x25404e837f00dd 0x2f660ec82c697af)) (q (w 0x18a431383810ae5 0x2f76474820097b7 0x24ca51bc5c9146d 0x2d42e249339786) (w 0x13842054bdf9622 0x5dc58d4be189be 0x6f4004816317c7 0x1c40044be5836e)))))) (q (q (q (q (q (w 0x2f940ff807517cf 0xf4c1ec830297cb 0xd0c2cd83de87a7 0x8840b143df86fa) (w 0x12fa5f4c2270b37 0x29a41bd84b311c2 0x28043074beb8856 0x2fb630585f105fe)) (q (w 0x3619d800d004d 0xf961f282fd07cd 0xb121f3c30107c1 0x2fbe14089cd00a6) (w 0x18c40ee81e103f9 0x2fce1d684f297e3 0x2fd6100804f0385 0x8345fbc5330b1d))) (q (q (w 0x2fee01a80e297f3 0x2ff617f83d714fd 0xe3c19d800f004d 0x3e1d7808909ea) (w 0x16aa013c5771305 0x2fac31549838a9e 0x15dc2d24beb8c4e 0x1540894bff8a86)) (q (w 0x16ac2bb855c8227 0xf5c27f4c018b4e 0x30161ed83029807 0x11f2603c4e1087d) (w 0x141944c09821a 0x18fa605c40f0886 0x15408d4c0d8d32 0x30462be8632981f)))) (q (q (q (w 0xe761ce8631073d 0x28721cfc5790b51 0x15f42ad4c1386ea 0x114c3c24c158af2) (w 0x113c4144c17889a 0x1e0260bcc170f1e 0x9ba60cc80708ba 0x306e14085bd016e)) (q (w 0x307617f830107c5 0x306660b8c191021 0x1e2248bc57f122d 0x307e4058823089e) (w 0x58c610c21d05e1 0x309602781fc9847 0x802613c02f01d1 0xe140364c25984a))) (q (q (w 0x4d409d862b008e 0x69c0d182009853 0xf1e17e83c69857 0x1db2616c551127d) (w 0x15fc3194c2f875e 0x21d643a88649863 0x25fe242897f0b21 0x30ce3e283ad0f71)) (q (w 0xc0a61ac04b00dd 0x8bc11a4c378bd2 0x30e629987c0846b 0x3aa455c4a31155) (w 0x17ac1814c3b817a 0x167e0f0859e987b 0x2842468c4e511a1 0x13a44cc4a118aee))))) (q (q (q (q (w 0x27660a589d89333 0x2812006c1950019 0x15dc489419589ae 0x28162748b609227) (w 0x2d5a572c4e915c9 0x13a41ca4b578afe 0x298626b8a60872b 0x223a5b0c4dd0279)) (q (w 0x13a45924c3f89ae 0x31062688886964b 0x1d4a50dc4e91435 0x574616475389aa) (w 0x250617e8940985b 0x1c1a5bdc4e716f5 0x13745614c4389ba 0x3e267800e9587))) (q (q (w 0x20604080030105 0x2e8a041c4d31641 0x133c5f94b21899e 0x2f7e1348bde9747) (w 0x250250dc57d1435 0xb3c3a4494189ce 0x31160ee857297e7 0x311e02a847706b9)) (q (w 0x31264f685f30b85 0x58a625c1d51191 0xebc3ba4c2b9856 0x7740e14c4d9006) (w 0x1472627c1fd184a 0x140c54c51861e 0x15ec3d84c5384de 0x315e194844298ab)))) (q (q (q (w 0x29225facbf503f9 0x2a342af4a4980a6 0xc3c3fd4c598a56 0x1506543854098b7) (w 0x2a1e3b483b10fed 0x182462ec2810525 0x317e299883a8c13 0x2ee42974c61905a)) (q (w 0x203c2e588129773 0x1c2e1d3870a901f 0x169a631c5c910c1 0x231c30f4c65989e) (w 0xd1c01d48c794c2 0x31a626f847e98cf 0xb12635c38500dd 0x15b431547478e8e))) (q (q (w 0x15b44c28adc98db 0x31be0ee82c2930b 0x2402638c5cb1075 0x60462c49018b02) (w 0x31d612c816298e7 0x31de3d4848f1039 0xbc2358c8a50d61 0x15408a48a58446)) (q (w 0x2b3a63ccb59058e 0x16f421f4c7b8856 0x31fe299860098fb 0x1912640c4e70905) (w 0x1912641c0f101de 0x43423f4c85818e 0x32263368008990f 0x280c3054c8b925e))))))) (q (q (q (q (q (q (w 0x15ec11681fe9407 0xb0612c82c0991b 0xa4a5f2c22517c9 0x32460bd8c8f98ea) (w 0x17ba649caff0d95 0x2c765ed8bb3163a 0x14444a583250a59 0x11de23b8c78992b)) (q (w 0x183a64bc01d0529 0x9642f84c998686 0x4241604c9b84ca 0x327600381c08583) (w 0xa4c14a817d18e9 0x32860cf8294993f 0x1d1457c4ca398ea 0x11a451b861e994b))) (q (q (w 0x21ac37b8743146f 0xe9c1c74ca7910e 0x32ae2a8860e9953 0x290a656c4e50c65) (w 0x13a43194a4390d6 0xcec22388c8995f 0x13cc1b781d30336 0x22417682ef10c6)) (q (w 0x196c35a86ff010e 0xa520cdc673108e 0x6dc5ac41d382ea 0x139427487f48677) (w 0x15ac5f585a69963 0x1e72659c5e50606 0x4f461f8cb581e6 0x32e62a18ab0996f)))) (q (q (q (w 0xc0a65dc0f30f45 0x40465a4cbd87aa 0x240c68c24996b 0x35c0648780997f) (w 0x1e3422e886c9983 0x1e8a661c923104e 0x11c0364cc5891a 0x1f3a663c13b026a)) (q (w 0x1eea664c77b0196 0x330666087790196 0x22260f68889187d 0x30fa477c8ef03d9) (w 0x1b3433e4ccb8cea 0x1f1c0b588328d9b 0x333e1e7839e999b 0x2342668c4e51361))) (q (q (w 0x17242854cd3867a 0x1c4430088990a36 0x29da285c8590c92 0x8341764a7784c2) (w 0x335e648829499ab 0x4d409880690979 0xd14046803899b3 0xe3c187882c811b)) (q (w 0x263c3ad87ea99b7 0x1f0c0b5882c8eb7 0x69411f498f83de 0x28c266ec09b012e) (w 0x8a417a4a318542 0xb7424788c699bf 0x78c0f0809a918f 0x338e242813699c3))))) (q (q (q (q (w 0xbaa672c4910d91 0xb5c5124ce7855a 0x174e1d985d2944b 0x309410080751129) (w 0x33ae112816299d3 0x33b624a84910d95 0x2752589c5c91625 0x125467249d588b2)) (q (w 0x33be0c2829499cb 0xb12678c1110011 0x440b84cf384be 0xa8c14d864682e3) (w 0x33d622a86c88537 0x17e62c785f90c39 0x185e30086170b1d 0x15a267bcc750521))) (q (q (w 0x1c4493456986da 0x33e603d81fe924f 0x33ee22a845914ad 0x257267ec29b0d95) (w 0x5fc1004cff80fa 0x1d0c54f886c9a03 0x2526435894910d6 0xe8254fc13f0139)) (q (w 0x1c7a681c07306ae 0x3f431a471f83a2 0x159e33c85669a0b 0x2912596cb2d0cf9) (w 0xf342834a4589a2 0x12c41e94d0789c6 0x342e2838d098a06 0x18ca586c49d1619)))) (q (q (q (w 0xa244f34d0d89ce 0x2e7610c8b9c9a1f 0x34462e389ed0815 0x632689c3af0c99) (w 0x1bcc51b4d15833e 0x15ec3194a3791ca 0x346637f8ba29a2f 0xefc4a04d1b908e)) (q (w 0x34760b281fc9283 0x137c180849f15c5 0x347e47886ca95c7 0x18d2690c3d30a0d) (w 0x3cc4f34d2381a6 0x2532268c4d105a6 0x29c4534494d81f2 0x13ca692c56d0c56))) (q (q (w 0x24c445985911752 0x324a5d4c6bb0d7a 0x11543654c938766 0x256e001895a9a4f) (w 0x13fa5a9c01d16a5 0x10642ec4d298232 0x1766342863e8833 0x1422695c4df08f9)) (q (w 0x7240d94d2d87a6 0x34c62ed86289a5f 0x2d82699c6230c0d 0x5946274d358cee) (w 0x3e407e8d229a6f 0x29143a48d0f167e 0x343c14c8a449a1f 0x341607c8d049a1f)))))) (q (q (q (q (q (w 0x3346914d398c7e 0x34ee287851a9a47 0x14342d984190b6d 0x18fc32386810e66) (w 0x14342e785b28833 0x7aa2dbc70d02b6 0x2dc13541eb835e 0x34f62f086288e1b)) (q (w 0x18fa517c3dd145d 0x40451b4d3f9a46 0x235e08088d70916 0x1bb617d86ed08c1) (w 0x169c2d4856f1565 0x30161ea8c049567 0x2d9414a4d419566 0xbb435a885f16cb))) (q (q (w 0xc241d5838a9a87 0x1b4e36986cb06a2 0x3516305828117d9 0xa4a6a3c9910571) (w 0x29f41774d4984ba 0x169c5388bea94fb 0x35360b2851c9a97 0x1804302841d0bad)) (q (w 0x15141ed85a8883b 0x354609f81369a9f 0x2fda6a9c20d1535 0xa52390c5330e42) (w 0x5342814d5582ca 0x1e9c2e587aa9aaf 0x1fc410581ec9ab3 0x357615082ea9ab7)))) (q (q (q (w 0x1e4a6afc7f10f92 0x113441d4d618542 0x359606b87b69ac7 0x20726b3c0d70f91) (w 0x20e26b4c8450916 0x35c3e14d6b9892 0x35be00c80e69adb 0x259a6b8c0d70f71)) (q (w 0x5940f44d738416 0x3b41638295035a 0x7a6349887f027a 0x35de1058d758cfa) (w 0x2a5a6bcc20b03d1 0x35c3ae4a97837a 0x35f663a82c49af7 0x35fe16381db0271))) (q (q (w 0x1f0a6c0c10f0011 0x3c43214d838542 0x361609e80d5019e 0x18f631e86630205) (w 0x198e14982651071 0x198a6c3c643168d 0x13c438088e515f2 0x11343d1849905ba)) (q (w 0x36260ee82c695f3 0xc1c4ea83ab1209 0x20ec57c883c860f 0x2be603e8200920b) (w 0x1ec26bfcd7f02c5 0x23945014d8b976a 0x19d46204d8d8cde 0x1d163a28a029b1f))))) (q (q (q (q (w 0x19f26c8c2010f61 0xee46764d9396d6 0xbba6cac4f109ea 0x366614e8d97842a) (w 0x25ca171c6b105c5 0x27846bf46b180f6 0xb1c02481389aff 0x326c05f8d7f0012)) (q (w 0x35fe49782590c16 0x1d126cdc6771601 0xcc0734d9d85ba 0x368645787b09b3f) (w 0x1fe26cecd9d0f45 0x2c526d1c7fd0a86 0x11a437a860b0e5e 0x12643a246f587de))) (q (q (w 0x24bc33688ae962b 0x369616e87a2915f 0x7c26d3c02901cd 0x1ec433e86931aaa) (w 0x366c16381ad115e 0x36ae1198d409b53 0x35b237ac0f50de9 0x2fbc0b14da99b52)) (q (w 0x36b603e820297df 0x1a2e321868b0369 0x1db26d7c67716b5 0x15440b14bc19782) (w 0x1e9437a883e9b63 0x2f665ec82f09b67 0xe3a6dac1a30529 0x221c43986d9086e)))) (q (q (q (w 0xeec22688409b6f 0x14b26dcc4f309e2 0xa8441d454b8a96 0x36f61da86c29b77) (w 0x1fd26dfc1290589 0x13c427a848b075e 0x290e2458a429b83 0xf3c2a882390b51)) (q (w 0x6dc10f81fe9b87 0x258413c87789b8b 0x25844c9877c84f3 0x264e106874892c3) (w 0x4a455f8d3104d9 0x176c41c4dc7820a 0x9b40ee8c9c9b93 0x206264ecd310c56))) (q (q (w 0x17945454dcb89ce 0x28b2545c0330c16 0x2a2c0b14dcd8bb6 0x35c3df4a8b964e) (w 0x1bdc21a84689b9f 0x374e0c982e29ba3 0x1da243dc87b0b25 0x15b42d34dd59aee)) (q (w 0x37661e782331baf 0x376e33e820d03d1 0x1e5c3f6848d0de9 0x1e942468db28deb) (w 0x99412487b11bb6 0x92431886f51bb2 0x367c63a46f584ca 0x17944928dcb0dea))))))))) (q (q (q (q (q (q (q (q (w 0x36bc3cf46f58c16 0x2c5c18147ed902a 0x17942a78db394d2 0x21ba6ecc60b0c1e) (w 0x5ac46c4ddb8776 0x3776274880a91b3 0x19826efcd230cfd 0x377206dc0db0c72)) (q (w 0xb640ad46619b52 0x221417682ab0552 0x2d045a34ddd841a 0x377436f83bc9bc3) (w 0x17fc19b86c905f6 0x124c24b86290b92 0x21cc35f8859090a 0xbee33e874f10da))) (q (q (w 0x1ec236fcdaf0f45 0x374444342fb85f6 0x11646de4dd190da 0x13c427980ff08aa) (w 0x33442388b3027a 0x35cc35a86bd01a6 0x37766d4880a9b7b 0x24e264ecc9d0589)) (q (w 0x1fea49cc16103ba 0x1d1c1614de3875a 0x13ca6f2cc6f0e8f 0xa843ae48ef91de) (w 0x2a3c2404de78ee6 0xb1431586b31b12 0x2d24256810d0c52 0x28ae5158672951f)))) (q (q (q (w 0x8341d68ba91109 0x37ae2a985a89bd3 0x37b631486b30901 0x2a02569c53115a5) (w 0x25e42408a8180ae 0x4343148d310c56 0x58a240cb49095a 0x26a42c94def9956)) (q (w 0xeb417686bb1262 0x36245d946bb841a 0x37c6162816304ca 0x21bc3f14df382ba) (w 0x32c46d787989beb 0x2b421780c29bef 0xeb42618ba29bf3 0x1e6416e8a428987))) (q (q (w 0x37ee65888030fbe 0x82c6ed88d91b45 0x210c245881a9b47 0x22cc39184f30b26) (w 0x1d6c0f6869110be 0x1d9a6fec7b11782 0x1f8a6ffc7750916 0x37fc1058d5b0916)) (q (w 0x1a4c37f81ed09e6 0x11026adc6db0daa 0x17c42de8d5b1426 0x169c1d383e10602) (w 0x18c43fd8dfd0a9e 0x14c427587b1035a 0x284e307860b1046 0x284c6adc4e51015))))) (q (q (q (q (w 0xb1c16281d903ba 0x366c0b08da90cc2 0x380610684c29427 0x2d6c42182dd1b19) (w 0x3636700881b0f4a 0x39a701c42f1249 0x346c5ad4e058126 0x36343f187970fd6)) (q (w 0x8cc70285a69a37 0x1ec43188dfb1a36 0x380c2e4860f0a62 0x2d6a6c6c13f0c16) (w 0x20543cf82dd147e 0x17246c6882b0fca 0x4fc27589330c16 0x203453585a6947f))) (q (q (w 0x14c47018e011c0a 0x4fc318860f0c16 0x1fcc409879b0932 0x28fc27288070fc2) (w 0x284c09f82c51b12 0x1ec46d486611b36 0x1d6c4774a1382c2 0x24da477c7b11782)) (q (w 0xb744214a3f8eaa 0x36bc3cb4d8d8f4a 0x81454e4d9b8fc6 0x221417784f31b1a) (w 0x18c435a86ff05d6 0x1e9407a881a953b 0x2e8c45a88849b1b 0x1f7c6d18762916b)))) (q (q (q (w 0x368e65888030f72 0x2f04421886f1035 0x169c2b0861a9c0b 0x1bfc3a184f3074e) (w 0x36c47024e078c62 0x29b43d885311c02 0x368c6c7813d01da 0x195c3774db18f62)) (q (w 0x1bfc230818f001e 0xcc40b1865b0dae 0x243c33988470836 0xebc076813d10d2) (w 0x82c06e89cd058e 0x11860768a6c801f 0x154433a8163027a 0x6b40f68dfd0d22))) (q (q (w 0x36c46ff820b001e 0x368c298860b0bea 0x344a007c7b10c1e 0x1fc43f187610916) (w 0x1ec43078da3001e 0x284c6d4866109d6 0x24dc14581ee801f 0x195e10586bf0d26)) (q (w 0x1244377c3310dd9 0xe3c27984f506ca 0x195c36d8709071a 0x1eec4098765075e) (w 0x3c27287e10fe6 0x19842fa8da901ba 0x37ea007c8230f62 0x1102487c60b0b92)))))) (q (q (q (q (q (w 0x1405a8da38652 0x29b40b14db1822a 0x153c2a18bef1b62 0x182c2988d1b0aa2) (w 0x13ac499890f0c1e 0x3c09f88231ab6 0x1ec46d486611426 0x1d8c2458dbc801f)) (q (w 0x200c3dc87df1002 0x21fc580490f9962 0x13cc0d68709058e 0x2d1a477cbc111de) (w 0x115416b8a138d92 0xa844f18a451462 0xeac1d487730ece 0x21bc3b34a6d875e))) (q (q (w 0x29b427987090cae 0x36f43ba4a6d8f86 0x29b4422881f0f92 0x2fbe1d7886e94db) (w 0x346e3f887e30ec2 0x122c40e8a310f79 0x28c43e44d5b8416 0x37fc1058d5b108a)) (q (w 0x243e4878d1b14da 0x1da4536c6570cf9 0x13ac48787e50f7e 0x1eec5368764921f) (w 0x243e48784e50fc2 0x3c406983a90d85 0x22cc09e84f301de 0x1af422a8459108e)))) (q (q (q (w 0x126409280ef8d6a 0x204446e879b1382 0x1f843f987bb1026 0x1ad4423813c8f77) (w 0x1e6415080f51382 0x200c3dc87df1002 0x3bc4e048dd9962 0x20743ce82a1024a)) (q (w 0x27066d787a881df 0x115422c83a91425 0x25244f1886f05ae 0x3be07789c11462) (w 0x1f1c68dc2dd1291 0x213a077c0ef0f26 0x8246adc2d50752 0x275427984f1040e))) (q (q (w 0x1ad437f82ef1abe 0x1eac1508b5b108e 0x3bc422881f0f92 0x139449988dd1b36) (w 0x243c09f88230f76 0x1ec46d48661001e 0xebc32b836a801f 0x374a3ddc76d01df)) (q (w 0x7b40f782770396 0x1afc349893705da 0xebc10584f30e12 0x1eec3d848dd8eba) (w 0x72e0e582e2921f 0x184c158890f11b9 0x1bba487c7e90f62 0xe3c27a83650836))))) (q (q (q (q (w 0x195c36d8709071a 0x32741634d5f875e 0x32746e38de4993b 0x1fec48784850c56) (w 0x19845938157023a 0x1d546b9490f801e 0x1ee43ef88010ec6 0xac43dd88dc993b)) (q (w 0x1d823ddc11d0c26 0x1ec43dd88dd9a26 0x20ea3ddc7b1193a 0x344e3b6820b1462) (w 0x7b415582a90395 0x1afc349893705da 0x344e68987c28397 0x4f423288b70719))) (q (q (w 0x1d841d7867d10fe 0x32743dd8d130fc6 0x243c3d88157151e 0x1eee411800f0cc2) (w 0x7ba328c6510d69 0x13cc384828b0d26 0x158451548b7875a 0x1214090862b027a)) (q (w 0x37a45d482ed116e 0x31ba45bc20d075a 0x4fc6fb490f9272 0x58c0568d9e9273) (w 0x2a2c33d82c5022a 0x18aa056cb2709ca 0x14c47008485121e 0x12fa487c60f11d6)))) (q (q (q (w 0x17941eac5a707aa 0x31b456e856d0466 0x243c3f44a2b8c62 0x13940568a2b106e) (w 0x4fc4058939015b 0x1944177490f9046 0x320c1d48d268ca3 0x4f44ea84f309e2)) (q (w 0x1ad435e88471166 0x125c24986ca9457 0xa8445b87a89517 0x211c44948b79bd2) (w 0x1ef43c987c716b6 0x22de1d6820d116e 0x27542798d5b09e1 0x1bfc103820905d6))) (q (q (w 0xa8442386510d6a 0x206c420813d091a 0x2a3e3d287c51b1a 0x15b4636842b07a9) (w 0xf56119863115ba 0x7041638b590229 0x18fc16a82ea993b 0x318a515c6351456)) (q (w 0x2a2c31483ab08b2 0xf45158645090a 0x82406680d3193a 0x20ec1508651040e) (w 0x13941ea87b10f46 0x139445b8a8f0f86 0xb5432348b78f62 0x22de45b87e89457))))))) (q (q (q (q (q (q (w 0x2912547c4550cfd 0x22dc4114c638542 0x4fc487880b0ff6 0x19843d8800f0f76) (w 0x35bc0c5400f9b52 0xa540d18ac7017e 0x164c3fe47bb8c1e 0x1eec64d8dd91782)) (q (w 0x182c29881e90e56 0xa4c307820b02ae 0x1fcc3fb87df0ec6 0x1ec40078da90cc2) (w 0x1c2424284f28e57 0x4346bc82931afe 0x55c40383af09d6 0x326a3f0c7e10eca))) (q (q (w 0xa4c0ab860b0f76 0x3c6d486610fc2 0x13aa395c72b0f62 0x120649781570902) (w 0x227c2918dd90ab5 0x68c3dd840f0882 0x183c0ab8265052a 0x1cac24084e50526)) (q (w 0x1206007892f0cc2 0x1cae291840f0881 0x39c014818b158e 0x182c14a81a31c06) (w 0x1394149860f04ca 0x24bc240813f1bba 0x2d9c14a4481801e 0x1bfc4ea8a8a8f77)))) (q (q (q (w 0x4f415588470c8e 0xb5416c81210ca2 0x443228a8a8fc3 0x7bc4ea80a301e2) (w 0x211c42f88b3027a 0x1f8417686b50d7a 0x211c37f89d48fc3 0x4845a3813d0d92)) (q (w 0x486249849705aa 0xdaa403cd770ec5 0x20741d78d790916 0x7c21b5c8450ee6) (w 0x215c44fc1ad02ca 0x243e132868d135e 0x243c5e7886b1c0d 0x8144c6820b0eea))) (q (q (w 0x37fa487c7b11aea 0x1ec4272890f1aee 0x1ec4272880706d6 0x1ec21b5c7b11baa) (w 0x121c3764807900e 0x13cc27a833106ca 0x1b6c384838f071a 0x1dcc40e83af1af2)) (q (w 0x30bc279490f9052 0x18020f4c1e90e12 0x191c29882a90b9e 0xe9c1d486cb0b52) (w 0x193439b845508b2 0x8243b8886b10da 0x7a410282070416 0x201c570863111de))))) (q (q (q (q (w 0x294c19441e98f62 0x110417f80bf0042 0xa5412c86b30bde 0x7a424286290526) (w 0x82c0e541e995c2 0x243c0f488228397 0x3c06e836b100e 0x37740ab84e50902)) (q (w 0x7a66d487b10cc2 0x27a21b5c4e51be9 0x1acc2208887060a 0x13cc24286290526) (w 0xebc1b587f110e2 0x7a43f287df0ec2 0x3c6ee84810cc2 0x1e6468d880283d3))) (q (q (w 0x139449987f71002 0x201e4e0881c86d7 0x21c63ce8d1b103d 0x1b2c54e82ab1449) (w 0x115422c83a90ac2 0x278c437886b0e9a 0x23be4a482dd1ab2 0x21c44778daf0f55)) (q (w 0x1e7c16e8ca490e3 0x2b8443888271056 0xdac2728933100e 0x6b400881f086d7) (w 0x28c07f82c70c8a 0xea409e86cb01da 0x1a4c43f845508b2 0x206433e886d0c9a)))) (q (q (q (w 0xca42148440900f 0x16a41ed80e70606 0x278414a8c9f0346 0x2c5c1498c750066) (w 0x814106881b18da 0x1214318879d0fc2 0x1c1a3f0c4e5100e 0x119436586450026)) (q (w 0x4f44ea80a301fe 0x19f4443887f1166 0x201c3f08489090e 0x139441d87ed09ca) (w 0x19841b589390f62 0x3c6ee84810f62 0x3e3f481e9027e 0x20f20f4c2d11079))) (q (q (w 0x4046e8436b8916 0x198616787a28903 0x19323f0c0d70f69 0x2c543cc47ed989a) (w 0x202a403c91b1006 0x2c9c0b148279ada 0x23be3dd867c90e3 0x3742487c00f0fad)) (q (w 0x27063ca893981ea 0x1b641c78af313c9 0x7bc34884370cea 0x1f624f2c4470896) (w 0x2794102820d1a82 0xa540b281a302c6 0x183c3058b270bca 0x2a2a4f2c7b10c62)))))) (q (q (q (q (q (w 0x2bcc43184f10756 0x1a924f4c6751166 0x7bc16a82d90326 0x1a4435e82ed05de) (w 0x1d9c6ff848094a7 0x82c0f48d42953b 0x7a627387b1153a 0x183c305854f1965)) (q (w 0x23ac41c4ac78c62 0x2c56105876c95e7 0x2d9e41387b111de 0x1e7440f899109a1) (w 0x279a64dc9330902 0x3cc1498c9d8492 0x32ce273879d059e 0x32ce6598cc50901))) (q (q (w 0x209c4058b67027e 0x31346db4cc5921e 0x344e6a182d11006 0x3541d58d1f0279) (w 0x36dc33a8491092a 0x346e16888870e8a 0x344c10587630eea 0x3cc68d87aa9a27)) (q (w 0x201c4438675027a 0x1ec4689813f100f 0x814563898c9a27 0x331468987b111de) (w 0x2b1e4058827121e 0x19d4689ccbb0279 0x2b1c09f8d1f910e 0x8f2487c823121e)))) (q (q (q (w 0x2f2449c4ac7834e 0x121c46449398f2a 0xed449b84f10556 0x66c35a86ff0772) (w 0x1dd42268c3f108e 0xb2c1668845103e 0x11346ca4bc985a2 0x20743b3881f11e2)) (q (w 0x211c4598a19027a 0xbb406a86b50d7a 0x2a7654e820b1792 0x2f2644386751431) (w 0x221a693c32f07ed 0x33144114ccb9996 0x218c3dd8708998b 0x1e5409f875f075e))) (q (q (w 0x21fc6c241cf839e 0xaa43848b471a83 0x1e5424c812509e2 0x73c105875f027e) (w 0x72c3844125889a 0x55c1d7811d10c6 0x1b5465441cb8ebe 0x14fc37f85a9061e)) (q (w 0x181427887170a62 0xb5417381210c76 0x27a439e83070c62 0x81c1068205089a) (w 0x350438441218412 0x2d1c3238a8b09e2 0x1f6409082eb0552 0x2d9410682070412))))) (q (q (q (q (w 0x1e544f486bd0d22 0xc1c09281cb027e 0x202c3ed87cd089a 0x4966828b3e8243) (w 0x21fc15481cb827a 0x73e33e8a4501aa 0x363c09e82b31b25 0x284a38bc7490c77)) (q (w 0x1fec18387a30926 0x13c443182a906ce 0x211c35a86ff05d6 0x198441d8d13089a) (w 0x4845b3813f0e2e 0x209c007880b0f62 0x4864118cc5121e 0x1fa2330c19f0b49))) (q (q (w 0x357c07741218242 0x1ee453687628e7b 0x2a6c40f490f89d2 0x363c61f4ca98416) (w 0x1cf2689cca9198b 0x1db406e87c30bea 0x2e5a39ec433121e 0x306c0d184410042)) (q (w 0xa4c307860b052a 0x286239ec7b10e7a 0x32c43b18d731092 0x212627487b91002) (w 0xd94487c4550d81 0x1c241c689d510c6 0x1ef407786570db6 0x1962077c3af103a)))) (q (q (q (w 0xdbc02d800d0caa 0x22404381ef09e6 0x6bc32d88d30dfe 0x21a433988470362) (w 0x3bc0808c3f1112 0x82c1d78d130c26 0x16c662876680b7 0x2d9202dc4e51092)) (q (w 0x82c077c67311a6 0x13a465887631432 0x218c1b7890e835f 0xdbe04389d509e6) (w 0x19cc423865b0dfe 0x22cc1b74655875e 0x7b21b7c3af0cba 0x1a44159c2ed0566))) (q (q (w 0x195409e836f0d7a 0x82c40e8ca90c26 0xdbc0778c3e86df 0x16c0d7876d0416) (w 0x139406e87d70e7a 0x55c08e800f0f62 0x32da02dc8230242 0x33d20d7c4e51b1e)) (q (w 0x27540ca84f1069a 0x122424386c886df 0x1f5a1b7c9d506de 0x4fc090800f035e) (w 0x3e3f4882300b6 0xb1a02dc0d71015 0x3b4090c295113e 0x1db453687c2835f)))))))) (q (q (q (q (q (q (q (w 0x195e10588ee8cab 0x19563b687b10caa 0x293a32cc67516b5 0x197630d861f06d2) (w 0x1b6e0b1855515dd 0x17fc19b8a210d95 0x122424386290b92 0x21b44398859090a)) (q (w 0x35409e80ff0e9e 0x11aa39ec67d10fe 0x277432686f306c6 0x2d0409e446b8912) (w 0xb5c43f8b471093 0x122c4a4867d1462 0x222601480e890d3 0x58c44fc1bb058d))) (q (q (w 0x2224004490f8212 0x293e4978a218212 0x293c33e86930241 0x367441e41218f62) (w 0x195441381211786 0xa4a527c4e7001e 0x484527880b0dea 0x4864138655001e)) (q (w 0xb1a37ac1051441 0x11344f148f791ee 0xe9c67189029443 0x2402e8073012e) (w 0x222447b81630066 0x21ac37f8ac9125e 0x240e5a38a7c9113 0x116422a83690d92)))) (q (q (q (w 0x1d3435f82d705b6 0x19f4521886d0c9a 0x2044409880f0916 0x139c51e8889100a) (w 0xf3c04b480f8dea 0x2402e8073163a 0xcc4f0826504c6 0x203c6f88df3058a)) (q (w 0x1bd63d886f51592 0x203e00180050229 0x1bd4444c9051015 0x3c32a88270242) (w 0x20146d7879a920b 0x293e0c582949487 0x1e7440e844d05f5 0x1bd452186df010a))) (q (q (w 0x3c090890509ce 0x252090c8270caa 0x58c163806703b2 0x2b2401489e1192e) (w 0x19560888d8085f7 0x4c2090c1210ff5 0x2237ac2c703b6 0x10431e49058172)) (q (w 0x35454480089487 0x1a8c33a813d0146 0x7b413b82af0d22 0xabe142865110ee) (w 0xb1a351ca2519d9 0xcc4778205127a 0xbec004889f02c6 0x209c5b38ac9125e))))) (q (q (q (q (w 0x13ac3d8800f021a 0xbb217dc1210712 0x82c49b819b04ee 0x1ad41c48775189a) (w 0x64074419b908e 0x32ac4c64877852a 0x1ec406e818f055e 0x23da157c92f0bea)) (q (w 0x6b415748f7925e 0xa4c47b8c75058e 0x4841c484eb19e2 0x3c4138877125e) (w 0x23de4978cf0855f 0x58c01989ab1279 0x24bc00482c70376 0x21dc47b829304b2))) (q (q (w 0x3c157838909d6 0x23da157c8270242 0x222247bc00f10ee 0x222617d8827055e) (w 0x2384492803701c1 0x70402b8ded094a 0x9646f982c71be2 0xabc47b88890526)) (q (w 0x4841c484eb001e 0x486405882705f6 0xabe00180050235 0x193217dc6e10779) (w 0x30dc30546e1890a 0x22444cc3b006a 0x2fc25e837500b2 0xa40ec8131026e)))) (q (q (q (w 0x2bac03380970136 0x23dc05c813091ef 0x4ca47bc06709ce 0x2fc18146e18dc2) (w 0xf241e186e1126f 0x1b8603388f7074e 0x337247bc1010f69 0x1a44444a6d95d6)) (q (w 0x29a2098c0bd0262 0x19c05c8b4f17f6 0x222425d862894fb 0x15540b14a898bce) (w 0x183c36d860a9593 0x2d9655c83028db7 0x2d9e0b1803301d5 0x376c3e84bfb8172))) (q (q (w 0x7a43ee87d90ebe 0xe407541e989ce 0x30de5b282ff017e 0x168c576caed0529) (w 0x57461b83c10ade 0x32a627382af0c62 0x8f261bccab186d 0xa4a11ec9c91942)) (q (w 0x8f44f849c98166 0x32a461b82fd0782 0x13460782af03d2 0x8f627389c90236) (w 0xe7419f89370275 0x30de05f80e4926f 0x12f2654c3c90606 0x182c65489370856)))))) (q (q (q (q (q (w 0x206249bc4e70c1e 0x33841c384851ba2 0x24de27389370786 0x32a666e83c31951) (w 0x2f44f88a3b0275 0x370c04b8163006a 0x8f449b8ca9079e 0x46c6078047009a)) (q (w 0x18c407682af1392 0x209c090880b001e 0x30dc5b2423d89ce 0x27c610288ee926f) (w 0x24dc18083c11566 0x303e0f487b10c62 0x18c42d38ac70b45 0xe041c28136958f))) (q (q (w 0x303c49b83c1158e 0x10ac09a41e983d2 0x182c5648303017e 0x33621c2c8890c1e) (w 0x4c40b148898172 0x1a44448a6d1b86 0x1b841c283010786 0x18c4273823d03d2)) (q (w 0x209c090880b001e 0x129c05f81328263 0x4c609887fa83d3 0x1794181834701d1) (w 0x2e4a11ec60f0c16 0x8f611e86e18976 0x183a36dcb270db5 0x2f461448899b6a)))) (q (q (q (w 0x9bc0d1890a94db 0x2b1e0b18293052a 0x58c14a81a101c1 0x29b4564cac70172) (w 0x12ee11e86db0976 0x8f45448bfb158d 0x48400781310976 0x3bc09e4131904e)) (q (w 0x1d6c47744bb81da 0x1d7a49bc7b1126e 0x4f4105819b1a36 0x4da0cdc0ed0976) (w 0x24dc0cd84ab00d6 0x325c04a419b8f62 0x12ec00482050052 0x41e033810b020e))) (q (q (w 0x4dc2428e01106d 0x1ec4307853116ca 0x12ac09b44bb80ce 0x41c0f484bb158f) (w 0x41e0cd80670f62 0xa540b180191875 0x241409a419b93c2 0x24dc255813700c6)) (q (w 0x18e083819b117a 0x18c1c28069158d 0x18e083819b117a 0x29b2083c1a10529) (w 0x12b411e8ac91512 0x4c41c484eb00c6 0x484405800f104e 0x2f0c4e087d080c7))))) (q (q (q (q (w 0x201c3e641319936 0x8f6576860e8337 0x1f621c2c2810c15 0x1e5416e86bb047a) (w 0x66c40387b10fba 0x1f42098c13109ce 0x66e2738cb31272 0x5742b68bff149d)) (q (w 0x12a62548b16847b 0x263411ec23d0db6 0x12ae3d888ef040a 0x814106823d0fb1) (w 0x1e544f289e914a6 0xa142fa80dd0f9a 0x13ac68f87b10956 0x209c43b81310336))) (q (q (w 0x484405800f00c6 0x1f4451087da80c7 0x122c24041318fba 0x207a0cdc81d108a) (w 0x339211eca9b1792 0x56c2e586e51a4e 0x1bac39b85ff0c7e 0x21cc29884910552)) (q (w 0x25245228c4110d6 0x207c40d82d1199e 0x81c1048cc5089a 0x66c11e8205041a) (w 0x4c62738131153a 0x1f443ed844d0e79 0x4c63d8813109ce 0x202c0988cc51b95)))) (q (q (q (w 0x1ec2098c12100c6 0x1084360419b8e2e 0x36dc43684230752 0xb441738307089a) (w 0x1fec0e78463059e 0x13ac3eb883b0336 0x48440580630262 0x13a43fd40638f62)) (q (w 0x220a098c0630243 0x310433e86750d26 0xcbc189419b8f62 0x7c41c8838d02d6) (w 0x18f436781ad0086 0x10cc16e8a25058e 0x7c20e7c0ed0562 0x1d1414584991486))) (q (q (w 0x34c09e81cf148a 0x19d436c8693019a 0x8f61588c410cfa 0x10c40b8ac50719) (w 0x4740f8863d02d6 0xac416380ad035a 0x4f407684e50f7a 0x1a4c06680d3103e)) (q (w 0x19f411e86750db2 0x1ef440d87671882 0x2b63d8806309ca 0x6b40f880111b0d) (w 0x3b407f80fb058e 0x19d434982d7027a 0x122c620867d0e8a 0x228453e8bbc847b))))))) (q (q (q (q (q (q (w 0x363459389f702c6 0xc1e3ad8843105e 0x36242a888711211 0xc4e31885a70b52) (w 0x119632684650719 0x3b41028313060d 0xc1c0b580da860f 0xb140d681f10022)) (q (w 0x139421980dd058e 0x3ec23283a701da 0x1b64349813d01fe 0x834620867d0cea) (w 0x814056823d0f62 0x66c104820b041a 0x1ec400780630262 0x4c62728818815b))) (q (q (w 0x994217872b0315 0x3a407281a30032 0xa4c497860f0c16 0x139400780ad052a) (w 0x19d442440ad80c6 0x20ea0cdcc4101a6 0x34941ea40ad815a 0xa84328423d8c62)) (q (w 0x18f401e81c0860f 0x207c11e88b7023a 0x4f407681cf058e 0x34c33a86d90d26) (w 0x2914620867d019a 0x13943de87b10562 0x83440d820b0ece 0xa8418382050412)))) (q (q (q (w 0x1ec409084e50f7a 0x73e03180ad0bea 0x8f63d88d830ca1 0x180413e886905c5) (w 0x14fc6918714860f 0x6b40f8816b060e 0x275407680ff058e 0x1a4c39b8b5b027a)) (q (w 0x21ac06986751166 0xc1e1588c410cfa 0xc1a189cad30c01 0x834103820905ce) (w 0x18c09081cf047a 0x11920e7c0ad0f62 0x1b6439b813d0626 0x18c4620886b0cee))) (q (q (w 0x73e0e787c2847b 0x2b40e78c630f85 0x1a4c0d7813c815b 0x1ec4620867d0cea) (w 0x34c0e540ad815a 0xb2c620863b0cea 0x13943e887b1035f 0x13943e887b11a1e)) (q (w 0x11020e5c4e50f7a 0x306c0d18019172e 0xa4c305829501d2 0x139440e81cb0c1e) (w 0x19d461f87d68397 0x2b40e58c41039f 0x2cfa007c00f00c6 0x3fc14c81cb9a46))))) (q (q (q (q (w 0x19d461f813d0f6a 0xc1e6208749148a 0x1ef415081af1489 0x2d1a0d7c4e50fa2) (w 0x1ee41658a310336 0xc4e0d784e90f9a 0x2d1c3ec827d0479 0x28c40cd8205041a)) (q (w 0x240a0cdc7b50542 0x1bcc35a86ff06de 0xb34165866f108e 0x6bc189819b187e) (w 0x66e3d881af060e 0x19bc379836f168d 0x3bc61f88470dfe 0x1f5c1658121187e))) (q (q (w 0x2b4007819b0262 0x351a077c7b100c6 0x40461f866f0d52 0x4c407787d7035f) (w 0x18c056800f0336 0x834518400f9046 0x8e42a98cce80c7 0x3be02e8096815b)) (q (w 0x20da0cdc25113cd 0x5ac628423d841a 0xc4e2458834860f 0x20da1b7c2610589) (w 0x35843d443d5875a 0x1ee4150880088cb 0x12ee01480088957 0x206231dc1a10e69)))) (q (q (q (w 0x170a328c83d0916 0x189a33bc5c10e1a 0x3a235dc2c30b76 0x3c3f44107820e) (w 0x1b3e1f686c2801f 0x16a36dc1a717a5 0x1f0c36f881909ca 0x1f5a372c00f1396)) (q (w 0x31fc41d4715911e 0x1f6a38bc82d106e 0x1cae3ea87d918fe 0x1cd6246869f16b5) (w 0x1db239ec16117b5 0x1f723a2c837041e 0x2cac1784807987e 0x21a66b1880a9093))) (q (q (w 0x21c60af81610481 0xbda17ac14105e9 0x1c5440c48778296 0x2f6a38ac8870cea) (w 0x1ec2441c1610bc6 0x1b94447c2f113e2 0x19ec08a400f801e 0x27c4178467b858a)) (q (w 0x22de5c08c8e8dcb 0xbcc178823b02a5 0x23be37287e8917b 0x2002481c30f105d) (w 0x206a482c77f08ba 0x11743ed4909987e 0x1dcc22e8756926f 0x13c42798905075e)))))) (q (q (q (q (q (w 0x37e32f80de9273 0x197e3c8845d1089 0x2f1a49bc9370ef5 0x27062768c1909ca) (w 0x1d5a4f2c0cb0efd 0x122c62649e98196 0x201227ac4f509e2 0x197a4f8c7830196)) (q (w 0x204a521c9390916 0x13d2527c791089e 0x32c3c444f59486 0x24141d688529487) (w 0x214e27684f109e6 0x29ca4fac14513e9 0xedc1b388590842 0x21b43a7853310ea))) (q (q (w 0x5844c24a5390e6 0xb144bd8b2e930b 0x29b608684ad1812 0x202a539c3ad10e5) (w 0x30543074a7d8196 0x207c5e38dc09513 0x13d649c84f51bfe 0x207a49cc807103d)) (q (w 0x12f254ec7dd0202 0x42c23d4ac586f6 0x2b1e11d82f088f7 0x1f6c42284d10f51) (w 0x7c4020813c9593 0x221c33e86750d26 0x2cbe02186c295db 0x2f6a4a3c86b128d)))) (q (q (q (w 0x26c44054b339666 0x2e5e299894696cb 0x2ef61788ca30525 0x8dc5e1c547127d) (w 0x7841204bc982ba 0x1e5407a87d097f7 0x303e226880a9813 0x62a60acbed0529)) (q (w 0x14cc43d4c378042 0xa4c629829490f7 0x314660d860a9877 0x314e3ac83bb0f49) (w 0x113e3bb844f0f35 0x325e07481070071 0x25404d83450075 0x311e1ba8c46812b))) (q (q (w 0x31aa633c1a918cd 0x5c0464c6b83c6 0xa0e1418df8811b 0x1d6a007c4c9001d) (w 0x15dc4e9475b83ce 0x227e084889e93a7 0x36b264dc5771a9d 0x13645d24ca38b02)) (q (w 0x275626789d489b3 0x342a5d2c4af0c51 0x134c66d4ca9827e 0x13362668db889a7) (w 0xb1a39ac4cb0e69 0x57465f447788ee 0x135626a87069963 0x235a383c4dd1a69))))) (q (q (q (q (w 0x17845d244cb8996 0x2e962bb8cb891af 0xe32267c4cf0da5 0x292c17846d3875e) (w 0xf9e17f83e69497 0x103421283011551 0xeec3b64aa991ea 0x7c2214cb38b26)) (q (w 0x1e8c24688189973 0x17344644cbf90da 0x18a458b8c3c998b 0x30f61828348962f) (w 0x202a667c5310b55 0x2d6c3d54cd99486 0x19d465b4cdb903e 0xec45614cdd910e))) (q (q (w 0xbc411187b099c3 0x2034065878a99c7 0x1f3c22687d299e3 0x33d6065878e8f9f) (w 0x2dd43d84d0f9022 0x58c0ba8bf49a27 0x1ec411582f69a37 0x7ee0fd86329a3f)) (q (w 0x349e40480cb0f0d 0x204e415844d1025 0x5b2659c5331965 0x244200ac51b002a) (w 0x5b6149829504b2 0xbc444781fb0529 0x223e564882883f7 0x2b2637984691031)))) (q (q (q (w 0xc0a45bc963116d 0x26cc504496397fa 0x350603283869a6b 0x23223b2c9e90ec9) (w 0x113441249e9876a 0xa52406c841101a 0x1f6a488cc211222 0x173c66247cf8f9e)) (q (w 0x350e2e78536998b 0xa5418281651241 0x353e3a787110886 0x20b2222c5250889) (w 0xab45194cb39966 0x6860d0818a9ab3 0x35426adc42b0b89 0x14446884d5180ba))) (q (q (w 0x2bd60858af49abf 0xb126b0c1fb0fd1 0x6ec6be426384c6 0xc544674d63858e) (w 0x35be47f82c4919f 0x35d60838d9f02ad 0x312e15582a91895 0x35de05c813f01c1)) (q (w 0x11346bcc43f1015 0x276c0d080989afb 0x2f2e1128bca8343 0x191c3a481d517ed) (w 0xaa421086cb15fe 0x1c8c5cb88750556 0x353c4054bf790d6 0xedc5fb4d4f889a)))))))))) (q (q (q (q (q (q (w 0x353c439886d0766 0x2fde0fd87e9105a 0x226a7c3fb0b89 0x12b423e492f925e) (w 0x20ec5fb88369aff 0x14d629a86a497ef 0x1a9620a80a707e9 0x315a6c0c42f0271)) (q (w 0x17ba62bc40f05fe 0xc2c3614d819b02 0x360e04180d5019e 0x122424386eb1072) (w 0x361644388b309e2 0x354067832f0d85 0x1bac6c288310106 0x13c4244848710e6))) (q (q (w 0x303c40588871166 0x26a361ca3d007a 0x1b0c40c4831827e 0x2bde02b8af68d87) (w 0x1740af8d810c51 0x1214328876d1ac6 0x1ec443687e90cae 0x172c32e4c0f83f6)) (q (w 0x1614328883d0c9a 0x116422a886b0e86 0x1db441887889ac7 0x9645d985950b2e) (w 0xb1c1628049009e 0x195c22e8d630c66 0x10a421281388b2b 0x1dc402e843f081e)))) (q (q (q (w 0x1fa432b8595000e 0x2fdc0fd87b1181e 0x32322cac6df0d86 0x1ac42cd483180e2) (w 0x103c17f83291252 0x1c5fb843f0886 0x16540de82c10d86 0xcc04c42c18dbe)) (q (w 0x206451e82c08b2b 0x315c21f42c19ade 0x1b0e1558d968d63 0x73e16081cf110d) (w 0x58a160c9c30605 0x2d1c17746df844e 0xd8c32e86c90bf6 0x122c59d84670c9a))) (q (q (w 0x115443587430d6a 0xddc4d145fb88b2 0x24a650e839b05fa 0xf0618083c10581) (w 0xb1a0e7c1cf1031 0x2a8400489c380ae 0x21b4242847d08fe 0x8e42ca4a1d839e)) (q (w 0x58c3b88cc30b2b 0x2f3c2ca865e8ee3 0x1dc42da895902c6 0x121432683a70cae) (w 0x964241847f07d2 0x15c024804f0492 0x13b416382c50376 0x28743a7872f17ee))))) (q (q (q (q (w 0x1ec449781cf1ac2 0x35d43c440499162 0xb144c2892518ea 0x120c23f8425095a) (w 0x270c22e84ed03f6 0x1240e78a1d125e 0x298c39d404997ee 0x73c436848508fa)) (q (w 0x23cc39d45958092 0x1242ca844d1016 0xd040734049839e 0x2fdc68b80488b2b) (w 0x195e5dd87de8093 0x1dc6436844d16c9 0x5940d08b1503dd 0x19f434987b1052a))) (q (q (w 0x14402583570cae 0x1bac405843908fe 0xfa40fd8401110e 0x21cc1d3800908fa) (w 0x101c200880b089a 0x1460e7804908fa 0x12402884850ee1 0x1265fb8d17039e)) (q (w 0x1fa2028c9650735 0x1e5a0d0c83d1b4a 0x225a0e7c7f10932 0x360c3d044078392) (w 0x121c24687a70f36 0xd9c44386eb1032 0x1ac2246c86d10e6 0x123432bc6330af2)))) (q (q (q (w 0x2fdc004803d0212 0x41465f448d8092 0x202a246c049091a 0x12342268bf70cae) (w 0x195c05a8d788caf 0x1954246844d0092 0x564663448d8092 0x15402686368cab)) (q (w 0x272468b873a8c6f 0x12365fb848d0092 0x2432bc0530d19 0x12340248371016a) (w 0x205a346c7150a22 0x2d42e343138626 0x121423c40b38166 0x1bfc21c84f107d2))) (q (q (w 0x4f433888470dd2 0x2402ac0ed00aa 0x15e441687fb061e 0x1134346804917ee) (w 0x1fec18780548e2b 0x1c54004882d0c6e 0x1a34024880b089a 0x144434680b31362)) (q (w 0x32f2024c049091a 0x24f40f4809b006a 0x8b4418805d00e2 0x7a6024883a80ab) (w 0x340a1f8c3f10d9d 0x351a246c579079e 0x136c405468d8d56 0x1b3e010829489b7)))))) (q (q (w 0x2572213c4270c15 0x1c560bf807d0b02 0x1e5226ec4dd0ff5 0x135c40c477185ba) (w 0x1e9e2bc892889af 0x182a418c5e11a9d 0x10142e348978bba 0x2e2a494c2671163)) (w 0x11e2497c0070222 0x2b643154245848a 0x127450b8302927b 0x49f893e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1188999232510689289),(7,123160269013145),(10,59485062437019035034756677438475403335),(19,1085497268072218825),(36,614087780911355058661760966750),(40,72846562281876172924600518),(42,4888602985113667842125120987603083),(45,1753143),(49,4464621024277013389359),(64,113261375783055),(65,12618090910408166268998),(70,114910240563337),(74,435805674616520401644369838214),(85,916177787583101432530488442964),(86,1085481323140030609),(89,133605830647955),(109,3173083188253268459526),(111,15975281232182994214929),(119,62870046285209169762017416),(131,100616656650393),(137,914332989407846546),(139,119859250954395),(140,123709286916303),(144,14967038030),(145,47189460052425859839010432891090083866),(146,19647221518752543628550150),(152,14967038042),(173,222104838832168),(179,31131758528153741401669642),(182,102816619552940),(184,1324114368627277863),(202,1558296054712582203),(205,4243174508307478405146),(208,138551351279677),(215,100611421339707),(217,1918668573440794230794),(229,2398324456152338128906),(231,9298023790046486437952),(233,12282355881),(235,124523971651310819905904669),(244,74961887318280646809100382),(245,11142099159290017587238),(252,100067437764751),(253,122058744193118),(282,106114953126033),(286,131945757810735),(289,1080969475564880016),(290,67103500542410881387602127),(295,17833685210871661313736710),(301,12282405011),(305,102816619380883),(316,1116992773347090489),(321,134700644655253),(333,1842038771873669164),(343,119859250946183),(345,96725207695357269139382299),(352,626472622171621152805172674760),(369,37478951172067865624117276),(378,106114684526745),(381,33853022367048455967801360),(387,108202698242195238399959087),(392,1878064824006098994),(393,9298194960917522554973),(396,8892330556458223648903),(399,15503909071),(401,8781690634858376126599),(413,102816082665619),(437,138544975421531),(439,133603213615258),(440,1094498968359362743),(450,16711590067),(458,8818557095360918577312),(462,936862535504150670),(463,1085495067505451184),(480,626472622171621152804837105864),(483,9298244502719494168718),(489,123709286916241),(490,131947905556559),(491,132506252378321),(495,1067481219825541326),(498,1080987069898670224),(499,1008923428546789520),(504,34759827421229969580310534),(506,34457559077345613054541842),(507,6937420966373282454330931436748870),(515,282266651374322594358569009170),(524,7504798598752878630140239046606888),(526,931043344219167655751412285492),(527,563016480385097753),(529,544999332895195192),(531,16711852243),(534,121508115734677),(536,9003002017000365203609),(546,8818584123556557938898),(551,7895909108658951888924),(560,134702725242907),(562,9150404801458388541468),(563,563003285842837578),(565,436900847008981018),(571,995407130629849244),(573,67103500542408132071235723),(576,3579091739248268337211),(582,8892330563055696093323),(591,1013431426891833551),(596,139104395944141),(597,9150512902143969075257),(601,139103322218696),(605,689131017068429449),(608,1135030266232520860),(609,4169432588352093806640),(610,623989790068521251448236376219),(613,1032536902406527520764768780347),(614,106394622792065170369339409),(615,8276050093369543095791263295307786),(616,563003283695091741),(617,12323460919185893883983),(618,50033081270342),(619,1785951),(620,1504258906229694538),(621,1753183),(622,1687647),(634,7140032177226632345236223594078302),(635,36574286124867379909812249),(645,8539496118570289373311757392994342),(666,2434168958625181997713866424156184),(667,36573880323514957748928556),(669,37783396483989687744757812),(670,1094477525802123432),(672,36271648864101102147436584),(677,9187550532425552830630),(691,4132561606655254822952),(692,4575283473772280610860),(698,138554371571883),(714,110514274508948),(717,1085466478122492072),(719,15906513073),(728,62871706699349633019265160),(731,1000367381845531651190460612648),(744,7708107968796173888456230609363004),(745,13577366650333038387277),(748,162181455118376),(764,7708226811039945284971416212938800),(765,20771641883029241085691881626433757231),(772,136904768413877),(776,16712007797),(779,7627097172625338603273428251639856),(786,1139547611231781084),(791,3473502),(794,213856219643910),(795,589328980125787104886683426950),(796,216055242899462),(797,126455515504777),(798,27202970889757340920266758),(799,213308745809960),(800,34456525915544702910005266),(801,222652312666118),(802,224851335921670),(803,224853617901608),(804,3449143),(805,4169432579004432842800),(806,53332622934096),(807,3547451),(808,138553095626845),(810,4543804506497560867060990052827280),(811,1094477526070419595),(812,28790448157),(813,3481873),(814,940872213068901044927098134600),(815,9298275989428407902297),(816,8892402629997260775591),(817,12550856818),(818,3350811),(819,4612231017210527285304),(820,3416349),(821,3514653),(822,12282355847),(826,3514655),(827,9003105606937009897652),(828,218256548134952),(829,981887535050621074),(830,3539038),(831,213310893555784),(832,3187043),(833,1004405532986228875),(834,3186983),(836,3186987),(837,2140020494574620327942),(838,1927641249855528986),(839,2482270),(841,3547439),(843,33851841631294956146851856),(844,3186995),(846,3383607),(847,1292586425678266448),(848,3547447),(849,37782510950181813489213480),(850,4206258516457184395336),(851,3383611),(852,3416379),(854,13872496542762679066649),(856,599232500440088165885855023238),(857,136355885244595),(861,9335147005764091469994),(863,3547457),(864,37480131907821365445066780),(865,1441218405574451217),(866,3318091),(867,3318099),(868,222656742391880),(869,224306009833544),(870,423364756406353958),(871,13356163207),(872,1085491219147604103),(873,12322861942084184129553),(874,3383631),(875,3481935),(876,3514703),(877,128105185681579),(879,1085466478122492076),(880,139101979648157),(882,106115153772591),(883,549710062648836114465542234251),(884,3449175),(885,3514711),(886,36271058496239748084465688),(887,36271058496239748084457496),(888,2842945),(889,3416411),(890,6899861494274374975636),(891,3514715),(892,8892371099301170544844),(894,1824024375511933004),(898,13577312604388730871887),(899,647194),(901,623996742093050392254837489745),(902,950361788171845811),(904,3449191),(905,3481959),(906,7637789816663504404615),(907,13873068568094002020408),(910,1085494518957662409),(911,4132561611054912176177),(912,7627097171416228316220263823319101),(914,16980344949),(915,309521584107542002496432750657),(917,931005871798895159290219675704),(918,3416435),(919,3449203),(922,53332421509149),(924,36574286124868480227016760),(925,73148498426729119146459270),(926,139104597442741),(927,1441187618846343197),(928,8892402621749313249456),(930,131951059410991),(931,102816284000428),(932,51681409073200),(933,2892111),(934,563013732344250460),(935,3440734),(936,116011027546259),(937,4243215057748501389391),(938,2629726),(941,1080969473349263407),(946,117657945899024),(952,6862891425685662310458),(979,614091105752682590642139422918),(982,8781650092016033931406),(989,238056548728879),(999,9150593984536695742522),(1008,102266795909178),(1014,76169927342866528914358364),(1027,1288168044376326235),(1030,9150666047630171045977),(1031,119857237680263),(1033,9298167937122211668057),(1043,1753270),(1048,1139544310817661106),(1059,3383583),(1060,16174817460),(1061,9150621011627119288416),(1062,9150621011629736509529),(1063,299610809242050439560963653672),(1064,157784281153584),(1065,871584749913088801011032375388),(1066,8191286726563405881489),(1067,166588562423902),(1068,3449209),(1069,3088705),(1070,1008908577555570715),(1071,3383599),(1072,36574286124868479958515768),(1073,193520556769360),(1074,13872496542763753201752),(1075,1035947773545725979),(1076,136353803935833),(1077,3383390),(1078,53332622934104),(1079,68725987041360),(1080,1080963428250927248),(1081,53332622901328),(1082,4464634545523806421080),(1083,106114684493969),(1084,1117024664621293736),(1085,4464621029226762076208),(1086,116562259992721),(1087,3547423),(1088,1360189895024697371),(1089,139104530333877),(1090,1441214007528063023),(1091,3506270),(1092,16711606441),(1093,8855139778499468304443),(1094,34155991763781452579602449),(1095,76171477229690779526430770),(1096,111225640025567413313937456),(1097,1020099166546597750554042572848),(1098,1094477525801844870),(1099,16712098005),(1100,11437526296992653131814),(1101,109962371203209),(1102,122060220801225),(1103,102815948316811),(1104,139104596893867),(1105,2629947),(1106,12953444521),(1107,725165861937872960),(1108,8154325639884241059904),(1109,123709756276893),(1110,7626978365444732941555844298317849),(1111,102816619552939),(1112,1094498968694833299),(1113,3514721),(1114,34155733486838174628380719),(1115,132504104689847),(1116,1085491220154228896),(1117,4612208486566060326968),(1118,1085490668451889304),(1119,102814874558598),(1120,3383643),(1121,3579082731499056414746),(1122,707150362641645626),(1123,4612208486017445404701),(1124,3099395317540793450536),(1125,1013431426891784399),(1126,1040449725382910154),(1127,76472638732920062094139546),(1128,133605361377478),(1129,3481903),(1130,8818507551366299836550),(1131,139104530211029),(1132,463922442357047343),(1133,106114617548960),(1134,58033752440696275812868160),(1135,127005875388591),(1136,139103053766856),(1137,9150593984536427307062),(1138,3416445),(1139,9150593972441799458873),(1140,106114953126063),(1141,16980582643),(1142,12953485487),(1143,100611622699055),(1144,224854087524358),(1145,122060489285779),(1146,8191340772507981660298),(1147,837769592356388891),(1148,14899863727),(1149,16174817455),(1150,1139547611231699122),(1151,842273747645841542),(1152,15101190319),(1153,8855473044873370263623),(1154,9150512885652569923662),(1155,1139547611097473246),(1156,1288161449453944891),(1157,139104933011688),(1158,2744607),(1159,842272097640358027),(1160,106115154477231),(1161,1085494517078286505),(1162,15101075609),(1163,1040432130981970062),(1164,14905478154052828536876),(1165,1134992872366907451),(1166,563001634830286877),(1167,138548934615101),(1168,13208413754460270542886),(1169,1835103),(1170,116560246309013),(1171,8781492448984833335435),(1172,1094498968694874259),(1173,74962293218737005958398120),(1174,1035930179346415643),(1175,73148203427459771806474379),(1176,3481969),(1177,1135030266030686301),(1178,8523395675534191083655),(1179,9150422813660022513722),(1180,1288168046524317820),(1181,1089973926376145066),(1182,9335052421375286984909),(1183,9298244511517264707756),(1184,71939572782774669333356749),(1185,623996742093050392252958212264),(1186,986406530055766216),(1187,544992735825428536),(1188,37783396411923846497050684),(1189,16040878255),(1190,17833574498879821769162758),(1191,14020088509751603503133),(1192,105561236906039),(1193,136352327213111),(1194,12281339943),(1195,12953428139),(1196,13651153631026661179442),(1197,102266461053063),(1198,8781487944834846146698),(1199,9298167940976341516444),(1200,1116998270905163831),(1201,9298244507668504543436),(1202,132505379938511),(1203,1441218405574565936),(1204,1589837195895308344),(1205,9335052420824927125704),(1206,139102986346675),(1207,16979501149),(1208,8191345281055680061587),(1209,932341341543014542),(1210,139102986543307),(1211,11585073225236054728730),(1212,1103514963975757970),(1213,1139532766214004890),(1214,1103514961828012178),(1215,13577943111084603473968),(1216,4612109392530448465962),(1217,9187564045973885362352),(1218,1139547061408899245),(1219,186372858675272),(1220,132506252443855),(1221,1657454966879428688),(1222,1080959577744744497),(1223,1360213543517290543),(1224,1499187),(1225,508958439301939247),(1226,999917329005011148),(1227,1094495120404332698),(1228,1040449725315760270),(1229,123709890977992),(1230,8191291231262544814215),(1231,8855301946026721869968),(1232,114912791191690),(1233,74962293218737005958660296),(1234,118211594543239),(1235,121510196510920),(1236,2039913),(1237,16711557289),(1238,1013431426354913487),(1239,133603213631654),(1241,133605831188693),(1242,139104597319899),(1243,136905573867689),(1244,8154384215269987958920),(1245,423388948615282714),(1246,27506161805062804009533446),(1247,8191345281055680217292),(1248,9150589446846235230297),(1250,9298244511517265076432),(1251,9187564047074940551344),(1253,12953297049),(1254,134702725243050),(1255,127008023134415),(1256,8781650092566124912779),(1257,1085494518957400233),(1258,1585333595798102089),(1259,12987052816779059101721),(1260,106114214731921),(1261,1035925232752582790),(1262,3407966),(1263,563003286044213277),(1264,12282306695),(1265,68725987041368),(1266,113259898921038),(1267,423371354281492506),(1268,240185758052272508247472406545),(1269,8781650092566125297799),(1270,133605831123122),(1271,16175128798),(1272,119861129969754),(1273,130307229204685),(1274,132504104444049),(1275,16711999657),(1276,71939646596776410226475208),(1277,136905574195431),(1278,71939277558301698171396231),(1279,62870046267194771252543623),(1280,1080992019110232231),(1281,1711504755987808316),(1282,8781618567368733237383),(1283,1693481561117065304),(1284,9298276039463033012434),(1285,7464233777429733753067600498786376),(1286,36574286156395327020269648),(1287,8191340772507713495179),(1288,1121528814205984976),(1289,25390246441301327309316143),(1290,123709823836368),(1292,157236673077307),(1293,8523377664984039940300),(1295,1013431975841890461),(1296,563016480385097815),(1297,27448238090),(1298,1842040971433844776),(1299,1121529914053157077),(1300,2842718),(1301,15089729419808250069021),(1302,9003105606939157643476),(1303,8892344075504718160017),(1304,544987236320862256),(1305,36574175471422335386845231),(1306,596759038729620380977033912376),(1307,8458366497383650343857979038072858),(1308,134702725242923),(1309,9298280541963484373200),(1310,133603213631642),(1311,423374102859210769),(1312,238048629981240),(1313,1245271),(1314,53330676514872),(1315,139102986608851),(1316,8781442908837834277003),(1317,132504104632492),(1318,3357699280767510208583),(1319,9298122867041077305433),(1320,33853797224871843798024232),(1321,307045703955184262902547464280),(1322,8302025745497937526988),(1323,37783101318056363772248104),(1324,139104932823253),(1325,999919527356243995),(1326,616566986126441793166385987784),(1327,14899929171),(1328,1558314196654506013),(1329,14161469587),(1330,12549775387),(1331,931039717331005828323848421448),(1332,139103053611165),(1333,132503232192657),(1334,76473487314676498885468317),(1335,9187550532427432255689),(1336,1085498367919333552),(1337,508960090515767375),(1338,1139544311555875029),(1339,1139544311555645621),(1340,15503646889),(1341,12322848430735546228806),(1342,1753113),(1343,1135039612752363721),(1344,130305953980587),(1345,7464233779847732961745848897241160),(1346,14899929159),(1347,8265069165717538734161),(1348,1121527712747946152),(1349,1837521980522823709),(1350,1071983720075436198),(1351,14315218390085811142728),(1352,120409074057373),(1353,127008492937351),(1354,226503757856816),(1355,102816082534539),(1356,73148203431966121018425546),(1357,563001634830377008),(1358,1135026965348057115),(1359,62870636581023926715531400),(1361,97318457401499),(1362,127008492937417),(1363,999920078253408331),(1364,599230082477750452835446833290),(1365,599230082514666463382942105804),(1366,9335043359741817061432),(1367,121510733349021),(1368,71939646596776408078729384),(1369,75264524673627467636146349),(1370,1121523315976560841),(1371,16712081639),(1372,16712081609),(1373,1441220604597854264),(1374,1441220604597854256),(1375,139104932823221),(1376,3320756248072293531654),(1377,1504258906229702735),(1378,9298167940976811344081),(1379,16174817425),(1380,15385566393875754008602),(1381,92919471218833),(1382,7084346957107501006992),(1383,76171514204273412018962632),(1384,15101255878),(1385,1085498363892015185),(1386,16712097973),(1387,8892393620597372199057),(1389,8191340771957957787802),(1390,139104597450925),(1391,76473745663681218024734920),(1392,16308986039),(1393,8929237562002467578061),(1394,14430101639),(1395,16980582613),(1396,134704336044232),(1397,113809252556943),(1398,51680200933387),(1399,1139547611365736648),(1400,1139547609688015048),(1401,16980582514),(1402,8191340768109532520587),(1403,8781650092566125043851),(1404,8781582520977380917383),(1405,8265136760399987286172),(1406,12953264273),(1407,1842034374364004401),(1408,19194404958),(1409,12953297041),(1410,36272091640008665385730100),(1411,7707625170669437038695704552898632),(1412,133605562704019),(1413,1121529913046393045),(1414,623997044324446744170179715276),(1415,900812295659192457),(1416,133603213394067),(1417,133605830336563),(1419,1139543211641471157),(1420,1139543212782157992),(1421,8781442908838572466311),(1422,9335169527061635563692),(1423,36574175444404037701083192),(1424,1504264404458922058),(1425,1094477524124123270),(1426,1094495120404373705),(1427,16980582581),(1428,139104530170037),(1429,132504104632497),(1430,423371354281426970),(1431,25390246454815972804149254),(1432,1139543211977171151),(1433,139104597442737),(1434,1581105),(1435,97318457401482),(1436,7626800096939443895885715120914528),(1437,1441220608355999797),(1438,14020966716625669070901),(1439,1747432393037717551),(1440,222657211752454),(1441,123709890822301),(1442,1441187618846318617),(1443,1819489987075645487),(1444,120409073991837),(1445,8892402596458196713614),(1446,8781695141208057569449),(1447,990879889489027212),(1448,139102986313901),(1449,1049465169229701263),(1450,1121529913046163637),(1451,1040428282691272873),(1452,12550750355),(1453,19193880605),(1454,1040448076048335047),(1455,71939277558301698171216007),(1456,19193782298),(1457,9335052420824927109274),(1459,6641602573642545397905),(1460,9335169526511208620205),(1461,238047489024042),(1462,8966135548799832473746),(1463,130304208887976),(1464,18438037404183536125165574),(1465,102816082509963),(1466,15503646895),(1467,1135009371148263485),(1468,71939609680754869359984774),(1469,8781636581217151434894),(1470,931005871208085898440947269720),(1471,11437499272096421175334),(1472,16174817453),(1473,102266461077675),(1474,128108004565193),(1475,8744666513181148037259),(1476,1071983720074961031),(1478,1089992620221554834),(1479,16175055055),(1480,8486511180284925698087),(1481,139102986543277),(1482,121510666264714),(1483,4464621029226762141752),(1484,1859699),(1485,1049465171377447046),(1486,13577312602188029632529),(1487,927843788289327131),(1488,1080966175620202523),(1489,1585329197751697487),(1490,75264524642109965081100456),(1491,827016490278240978391689519178),(1492,97025631585535378818990128),(1493,842272098110234792),(1494,842269347921674374),(1495,1071959527463968938),(1496,1071959527463968941),(1497,1139547061408858292),(1498,100617260753031),(1499,1085464278964977830),(1500,71939609680763667063554182),(1502,106115422937260),(1503,1139544862183743626),(1504,1080977169931051089),(1505,76171219038348882730123433),(1506,102815948431406),(1507,9150566928848098377817),(1508,9298244511517197738153),(1509,810745251450986512),(1510,133049296560245),(1512,1139544862318518449),(1513,98967926169768),(1514,139104933011692),(1515,435806883542358030672054009992),(1516,106115422855322),(1517,139104597442732),(1518,8781519472781620985998),(1519,134156727574675),(1520,1013432525933666450),(1521,8781442908838773792903),(1522,71937986160098154804035729),(1523,788210208870621318),(1524,132503232192687),(1525,139104060317896),(1526,76171514204273412018700455),(1527,563003285842812945),(1528,1067475718978773158),(1529,423374103060545565),(1530,8781487945385206186150),(1531,74962256289212361784172638),(1532,111225640025577860217970735),(1533,8855504605810728960144),(1534,1135039612752502985),(1535,1121528814205984944),(1536,74962293209714411527602344),(1537,1085491220154384596),(1538,132505379938449),(1539,15101255890),(1540,981886983817609243),(1541,4908912643605202254940227247915208),(1542,168778524885032),(1544,15503966415),(1545,589326562237272402432670392518),(1546,76171514204273412018725044),(1547,1117015863091470423),(1548,1117015867252736089),(1549,134704335896755),(1550,1080981022584717456),(1551,123159664853081),(1552,12953444525),(1553,106114953109672),(1554,1071953480082833547),(1555,92919471218823),(1556,76472675432724834878128272),(1557,8781699616766715854990),(1558,9298280541963953766569),(1559,79171347423311),(1560,15503966383),(1561,8855364996965891448886),(1562,918845935957803149),(1563,1035937327380496551),(1564,8486321995566612815926),(1565,73148498426729119549341864),(1566,1044949476249239623),(1567,19193880635),(1568,3506273),(1569,5302206534),(1570,131957301805227),(1571,14832722075),(1572,9298276039463032750258),(1573,299614435835041842712264810553),(1574,9298086833846011830353),(1575,8781717634463827353766),(1576,136903359152307),(1577,8855139796093801996316),(1578,16175194158),(1580,74962256325246109491724454),(1581,113256610586695),(1582,16443170997),(1583,136347026006119),(1584,136354877808745),(1585,544988885588344887),(1586,72846562218811482409656486),(1587,128103306305670),(1588,1013430877135913114),(1589,130302598029450),(1590,139104395952301),(1591,130304678707373),(1592,136347831410803),(1593,614090803816416128957213434024),(1594,842273747646120104),(1595,9150566931049000927325),(1596,981896331747737756),(1597,623997044472097268399620202696),(1598,1103515514268475571),(1599,13872496542763753201720),(1600,986403781008244890),(1601,224852074258438),(1602,224851805749258),(1603,8191345281055143190685),(1604,100617059188874),(1605,102816619552906),(1607,102816619528360),(1608,842273747176317063),(1609,279803768429039432424491483185),(1610,8560311685525890449543),(1611,7379521876186828505222),(1612,16711819465),(1613,1085494517279621265),(1614,806196014372839450),(1615,127006143865004),(1616,12282372265),(1617,932341341542989959),(1618,4612231017210527318076),(1619,601692660903777071975251804186),(1620,1013431972486389905),(1621,16712081577),(1622,15973703895),(1623,15973671119),(1624,589328978649876424613101191302),(1625,111229661555404664845639728),(1626,119857236893723),(1627,1288149350665142331),(1628,122060220260487),(1629,10469466139),(1632,14362787992),(1634,36574323099411523991601192),(1636,117660227665978),(1637,6308978747),(1638,9150620988537844391975),(1639,1085497266528452713),(1640,16309248215),(1641,1094495120404390089),(1642,1441214007528095791),(1643,102816619528327),(1644,1753240),(1645,1288168046524072060),(1646,119857237180475),(1647,106114617442449),(1648,12322934004626561294353),(1649,12953395246),(1650,1824026575072108616),(1651,1441218405574606873),(1652,601710797078850408706309669009),(1653,810745251451207825),(1654,1837537373954220104),(1655,15503646855),(1656,131955757875312),(1657,102816485163155),(1658,136349643374679),(1659,842273747176325286),(1660,8781582520977380950155),(1661,309521583996843517607345029160),(1662,36573105438660073663946796),(1663,71938724056882700748931207),(1664,8781474434586323828871),(1666,213858971246598),(1667,123708950970513),(1668,8302034747196278284433),(1669,1013431972687749265),(1670,15973703887),(1671,136353804386424),(1672,8966135553199758000274),(1673,15503646766),(1674,1035927981732978822),(1675,16175055023),(1676,1855545175393927247),(1677,71937949280123555516113068),(1678,1071953480082866215),(1679,132504104468526),(1680,1013431976177434769),(1681,26105798666),(1682,9335137999660925690013),(1683,126458199736422),(1684,1013431976714731727),(1685,1013430877135978650),(1686,1013430876665806993),(1687,1918682085339187970058),(1688,139104933011676),(1689,1139547610829095133),(1690,9298276039463033086162),(1691,8781717634463827353639),(1692,2176950012070290743302),(1693,13209463093723271061542),(1694,139104530170069),(1695,247726569760817162),(1696,71334740861516989502693515),(1697,299616854830509825973505589292),(1698,76171514204273412018692263),(1700,16308953269),(1701,1139543212849725616),(1702,1612380482799722566),(1704,8117274542246364061835),(1705,4612194976866689835055),(1706,1499175),(1707,1013431976714248337),(1708,36574175471422335386771481),(1709,1094496219781808306),(1710,1441218405574606903),(1711,8966153567598267482258),(1714,105565330792512),(1715,138550679928919),(1716,9298276025712023183453),(1717,9298276030114096889970),(1718,1491031),(1720,113261912186958),(1721,11806461178466844139537),(1723,707149264002883720),(1725,100065222516752),(1726,999914574118133849),(1727,9335052420824926757018),(1731,19646963250823611354791942),(1732,130304678666394),(1733,100617260425262),(1736,1071953479478657070),(1740,1441187618577784849),(1743,92919001415825),(1744,842267148361449518),(1745,8486470663288825380998),(1747,84122572824711),(1749,9187564047073665196177),(1753,1139543211104600221),(1754,15637864617),(1757,136343804387383),(1759,995398333932773533),(1762,8781492448434943303822),(1764,139104933027954),(1766,76473745663672971553325268),(1767,123157516910679),(1771,9335137999663073198253),(1775,378344154973265930),(1776,27505460707176517778759686),(1777,113257281757265),(1779,9150404794861318774800),(1781,8892402614602017669289),(1783,136905372369068),(1791,9298140877039728304144),(1793,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c24d8c33f0651 0xfe408c49718806 0x27261fd89ce9387 0x1f0c50bc0c90f11) (w 0x1f1c064878e943b 0x132427f89229543 0x2b64264824495b3 0x248c56c89c309ba)) (q (w 0x24ba122c4db09ba 0x91426b44c986ae 0x136c26e8923093e 0x136e1528788848b) (w 0x137646683751435 0x182a122c24509ad 0x5ac44c44d798f6 0x248e1268898919b))) (q (q (w 0x270e18083fd137d 0x23363e288cd105d 0x25c04e81df00dd 0x1ece46687b280df) (w 0x1ee43ae8b9d0f89 0x286e4cd89c2919b 0x1f0a4b0c9610f6d 0xdd41ac44db89b6)) (q (w 0x2b660ef824686b3 0x1e8a564c2451591 0x4042344b1585a6 0x28a65148b65848a) (w 0x1fbc3be841f0fc9 0xf9e1f38ac49717 0x9143e188d91059 0x1bc637882ee9777)))) (q (q (q (w 0x2f3e1228c9d194d 0x12f254dc2451535 0x1f92607c2fd05fe 0x237612287df11ba) (w 0x7c24a4c2451291 0x315e122816b0d1e 0x9141d7869f16c1 0x1d061bd87408d3f)) (q (w 0x289e51d8a271589 0x187a562c0051b45 0x2f3a589c2b91626 0x183a5e7c2d301ee) (w 0x2e8c41145498a92 0x9144354c7b906e 0x132e35484ca991b 0x3243c94c9d8cde))) (q (q (w 0x32f606487c2994f 0x141a65fc24510d9 0x5342834cc387b2 0xc7422143d987b2) (w 0x20ec4eb8788863b 0x91444388b31046 0x20545e3886c93af 0x297c5b24cc7848a)) (q (w 0x91424289dd0de6 0xcd43524d039032 0x2d9427984f108d6 0x221c37988b31046) (w 0x1214122810113ba 0x8b4100446b8b5a 0x1384219846a8d4b 0x8b464d446b9a06))))) (q (q (q (q (w 0x11ae23588189a07 0x18fa57dc2fd15f5 0x230468c4d478552 0x28a61228a289a33) (w 0x214a661c1511985 0x222c3f54853848a 0x353e13c82ee9117 0x1d226b0c24509e1)) (q (w 0x329c3bb4749848a 0x358e2708632994f 0x13846b7c425087d 0x192e1d8864a9aeb) (w 0x1f5a6bcc2ad0f05 0x29843d14d8188d6 0x9144ee86f31b07 0x28241f4883d1b0b))) (q (q (w 0x149469a4d759aea 0x10f62708425087a 0x36141f484451411 0x1384319843d107a) (w 0x14446ba443d8982 0x10f640c84c1087a 0x1e0a222ca610f31 0x1ee2292c7bd0192)) (q (w 0x277269ac77f0192 0x19ec3eb4d75848a 0x301c202860b0b7a 0x10f6260843d08d6) (w 0x13063b5816b0eb9 0x12c625884b512c5 0xb1c4b1c2611755 0x2eae3eb81291b7e)))) (q (q (q (w 0x15dc1f389c50a8e 0x15dc0ae8bc2980f 0x301c1168bab1787 0x2a4c44a4bab8962) (w 0x361654b8b22980f 0x2eae21e846b1755 0x2b343a085750b4d 0xb2402c8c068aeb)) (q (w 0x3c4e285470aea 0xf9c0ac80810fae 0x4a42bb835908d6 0x20621e84b1025e) (w 0x4f45a380c71681 0x1c2435f887f05de 0x24dc15682d709e2 0x1f4c3bd87db1292))) (q (q (w 0x353a097c2450f96 0xb2612282050eaa 0x1d0418184251ab5 0x148401142c98592) (w 0x16941928093011e 0x227c6c488950b4e 0x2f0c18181631366 0xb241308a6b0e82)) (q (w 0x12c409485771716 0x4fc0978a3d027e 0x4a423584850102 0x10f42588a27181e) (w 0x1d9a040cbab0f62 0x331c150813f147e 0x1f8c40e8a3d0f7a 0x2eac3d880810fa2)))))) (q (q (q (q (q (w 0x4a42358485144e 0x206122843d0962 0x20f2047c2450d1d 0x11644f440818102) (w 0xb5c16d821508aa 0x252451889e30c9a 0x91440087b90ec6 0x24c5f7876c8127)) (q (w 0x25a2049c8dd1046 0x91440084f5120a 0x11a410286f0825f 0x110400b83e90402) (w 0x24192818301c6 0x3b408481050256 0xb12082c245090a 0x414084c2c712c6))) (q (q (w 0x15dc2988547025e 0xf9c2bb84ab138a 0x34fa082c43d0962 0x2cf46cc82ef0422) (w 0x1c2438086bf11ca 0xebc34f84f301fe 0x20ec3b687c30542 0x1fa44118105048a)) (q (w 0x12c40408d81090a 0x6044d74081887a 0x414040883c820b 0x12c41f38a3b1b02) (w 0x60c58d4081887a 0x4ae45f8d84820b 0x15dc040822d020a 0x20640c843d1b02)))) (q (q (q (w 0x24e12280930fd9 0x20ec2fd845507e9 0xea433a813d01f6 0x21b43268887066a) (w 0x3ee12285ad0866 0x4be02e80670381 0x208c2c280fb0ff5 0x10f404084b10f62)) (q (w 0x289c41e87e9090a 0x20640c843d0962 0x268a164c4e11a2d 0x303c25e837b0702) (w 0x14444d9857b0592 0x28fc3b643598102 0x9143d887e904f2 0x2d0c45c8143028e))) (q (q (w 0x1f5c21e84e115c2 0x1fa21f3c46b06b2 0x1fec411883d01f6 0x12141ac83e70f62) (w 0x2fa43a043598b0a 0x345c5aa84e1097a 0x14444d9857b1b02 0xb121f3c3590102)) (q (w 0x131430383f598fa 0x12d45a183d70a9e 0x10c0e544b589c2 0x11a43e18bbb0397) (w 0x10fc59e83e908ce 0x1bcc47286b5107a 0x1fa412289dd10d6 0x2eea233c7b11046))))) (q (q (q (q (w 0x18c42d384c5840a 0xe041bd848508ce 0xd646c084b5097a 0x20428889b3087a) (w 0x360457083e70f62 0x8b403a809a86b3 0x1d9c54b813f0012 0xdec1c1864d075e)) (q (w 0xb2425e8815198e 0x30321f3c245090a 0x187c12b853903aa 0x172413886010e9a) (w 0x92405285c31892 0x239439b86491132 0x21ac3a782a102d6 0x1ebc57087bd13ba))) (q (q (w 0x282440e840507ce 0x207c4d985ad090a 0x91440b87e30fa2 0x1d042a8859a84af) (w 0xe041bd857b0b46 0x334069863c87cf 0x221c33a8aed027a 0x119e122811d02d6)) (q (w 0x1ebc2338ae10f79 0x2d5425a84bd07ce 0x1fd43e8881704ae 0x20428889b306b2) (w 0x1d1a040c43d08d6 0x15dc5e48b810a7a 0xd660a482f284af 0x1bcc469888108d1)))) (q (q (q (w 0x8143d889dd0c5e 0x26cc50483e905e2 0x12146c082570a22 0x95e122808111f6) (w 0x19321f3c4b1144d 0x34d41228823185e 0x12c6064878488cf 0x121423345398f7e)) (q (w 0x1f5c25a89f51396 0x11ac1f385111366 0x22dc040843d04ae 0x2064040846b0fae) (w 0x13845528b428103 0x24e049882284af 0x1fec41183d50c99 0x22d407d884287cf))) (q (q (w 0x1fec41187e904f2 0xf9a07dc7b1001e 0x10f42428257048a 0xc9422042578102) (w 0x15fc0bc854a87cf 0xc940c1852e88cf 0x16f430544b58afe 0x152e45f8b228a7b)) (q (w 0x15d63e280c90f15 0x24622fdccbf0a71 0x185c5a082db05ae 0xa8419684690ba2) (w 0x1ad439187370a66 0x20dc5a186f311ca 0x20f441d882d0f86 0x2b843f489dd10d6))))))) (q (q (q (q (q (q (w 0x1f5c242812b0016 0x14444d98a0907d2 0x11ac21e808104ae 0x8f45dd42d7848a) (w 0xb5c57087b10fd2 0x11ac04082570fae 0x27fa16bc43d06b2 0x275c049813f00ea)) (q (w 0x1f5c242812b15c2 0xe0c1bd846b087a 0x14444d982d7097a 0x3ec319409384ae) (w 0x1214049858315c2 0x11ac04082570fae 0xbd44eb409385ae 0x3b4162826111d2))) (q (q (w 0x9144ee86f308d2 0x20b462b87c281f7 0x11a407682c7035a 0x2b843d889dd0de6) (w 0x1f5c16b809301f6 0xfa421e846b090a 0x95c28889b31412 0x26ea049c819048a)) (q (w 0x182c2de82c501da 0x1214122843f07d2 0x24c23587d709c2 0x20dc1d6886e8127) (w 0x24c3fd883d1046 0x1dea040c8190102 0xa8428540938192 0x20bc0b587c481f7)))) (q (q (q (w 0xb5e122864c84af 0x1db217ac4e113dd 0x7ba1acc6b91ae6 0x188c2d5820510ae) (w 0x226429882490b86 0xd640b5864901f6 0x1ec450b83d9105a 0x91427085110592)) (q (w 0x12bc1eb87e91076 0x2046c082f50966 0x138455242f58f86 0x192a1acc0810966) (w 0x1e241ec876d0432 0x20b441b85330192 0x20ec3f484e10542 0xd6425987fb05ea))) (q (q (w 0x191217ac7c30102 0x211c5ad4359819a 0x1d0410282ef0d6a 0xe9c39a443d8542) (w 0x2b740b185470b52 0x3d434f876d14d6 0x10ac41882611046 0x12142bb843d097e)) (q (w 0x2043f4883b0f46 0x10f63fd82f51b02 0x9c41d78a6b0ecd 0x2164459841d09e6) (w 0x1b2435c86bd0e62 0x14c422c845505de 0x1d042d18a35040a 0x12141b0837b0702))))) (q (q (q (q (w 0x309444a446b848a 0x3c1928a6b097b 0x2f1c21f84410ece 0x13cc2788165075e) (w 0x1af434e88b31132 0x207440a85770d6a 0x13c612282610492 0x116442c853f0839)) (q (w 0x175c27988610e06 0x16a438d8733074e 0x58c0c785470c8e 0x81416c82d515ba) (w 0x98427882ef05d6 0x104c212842b1062 0x2054150846b097e 0x10f43ce881d0fc6))) (q (q (w 0x12142c285770ff6 0x360404086130b5a 0xb66122851505ea 0x1e8c41b83ad0e69) (w 0x2c4221ec823083b 0x4140de80091602 0x81410c8767175e 0x15fc35f887f05de)) (q (w 0x22d45d187af0e12 0x1f8c40d88150542 0x1fec21e8245103a 0xbd46c0848505b2) (w 0x333c07d42d98f86 0x1ad442f81ee88d7 0xa840b584f185de 0x81423586708a17)))) (q (q (q (w 0x20b40b5850b16b6 0x1fa440c883b0f46 0xb042bd87b10f86 0x12fc1c0837b15f6) (w 0x20416c851114ea 0x1164427446b85ea 0x2164175860505aa 0x1c0c10982170d7e)) (q (w 0xa845d184c30e12 0x205c40d88150a66 0x10f43ce881d0fc6 0x144453a84bf06c2) (w 0xb6423587fb0102 0xb663e1848505ea 0x212c35c816b01f5 0xa8445a88851042))) (q (q (w 0xbd615084f081f7 0x20ec15088b5106d 0x12143fd89ef1046 0x1ec404082d9096e) (w 0x152a21ec7c31862 0xd418e809f00ba 0x1db444e8789027e 0xbd4102820b0192)) (q (w 0x345c3d8882d02d6 0xb6441d808114d2 0x20da235cd81087a 0x1ec441d848501f6) (w 0x11ac3fd831d0256 0xb646c08a69096e 0x1fa43e1843d0102 0x6dc5f886ba81f7)))))) (q (q (q (q (q (w 0x15142a6888302c6 0x4ac0c184b5192a 0x82c64d876c887b 0xbd441d446b840a) (w 0x1514296816508d6 0x15d217ac31b0c62 0x9e417a8823116a 0x1ec400787fb0f86)) (q (w 0x193441142f5887a 0x154c11385a9074e 0x18c42428b6902c6 0x10f6122851114ee) (w 0x20dc235c3ad05ad 0xbd43fd843d1046 0x20425b80fb14d2 0xbd62428d8105b2))) (q (q (w 0xbd421ec00f1439 0x20416c80fb096e 0x203c00440fb8fd2 0x16f416182c5037a) (w 0x29dc47642d9880a 0x360407d86331296 0x2ccc17842f58102 0x1e2427b87c289e3)) (q (w 0x29dc42444f79076 0x20431985110b06 0x1fec20e88188a17 0xbd428589ef1046) (w 0x2046c080fb0966 0x22e40a78a1c85eb 0x13c416c843e883b 0x2bec552841d0b06)))) (q (q (q (w 0x3ec6c0863305ea 0x9144dd42d98102 0xbcc09483f485eb 0xbc21fac9ef09e2) (w 0x10fc2de86270b2e 0xbcc09482c50c66 0x20407d8d8105b2 0x160c0fb82f0883b)) (q (w 0xbcc09482c7083a 0x3ec16c83f50c66 0xe3a094cd810102 0x138445e42d9848a) (w 0x15d41d684f6871f 0x13c43fd88230b92 0x20407d8485071e 0x23b21c7c12909c2))) (q (q (w 0x3c1fac8fb1106 0x138404080fb071e 0x984424438f8252 0x3ec1c782f31b7e) (w 0x2f0427b441d9b02 0xbcc2e481451046 0x1384242841d09e2 0x20407d838f0252)) (q (w 0x23ac07d838f1396 0x195c51e40818102 0x2045708d8081f7 0x10fc6b78c0a8103) (w 0x91439c41298102 0x10761228438871f 0x11a209ec2450279 0x9142794439848a))))) (q (q (q (q (w 0x13be12284ee88d3 0x224a236c24508d9 0x9141c644f1848a 0xe2e122838a871b) (w 0x24721c8c2450721 0x91433344f3848a 0x108e122842289ef 0x19f2285c2450e4d)) (q (w 0x9143a7454b848a 0x168e12288868a9b 0xfda2e8c2450c5d 0x91453d43f7848a) (w 0x185e1228ba68baf 0x2602311c24510e5 0x914506462f848a 0x193612288608c97))) (q (q (w 0x1d3232bc24510e9 0x91465b4667848a 0x19f61228ca48ce3 0x279a347c2451119) (w 0x914518469d848a 0x1aee1228d528d73 0x2ea235ec245146d 0x91436646f1848a)) (q (w 0x120612284808d9b 0x2cb2381c24511b1 0x9145f94727848a 0x1cd61228cca8e63) (w 0x23ba031c24500c5 0x9144c94739848a 0x66e122819a8e9b 0x1b923a7c24514a5)))) (q (q (q (w 0x9145cb46e5848a 0x1ebe1228cdc8eab 0x13d2369c2450da5 0x9144a344f5848a) (w 0x212612289de8fdb 0x1220fdc24503f5 0x91451f4049848a 0x215e1228bf6909f)) (q (w 0x2c7a430c24514e5 0x91443d486b848a 0x21ce1228aac90db 0x168a0f4c24503d1) (w 0x266c09442458cb2 0x196606b87c08253 0x740c648759012 0x2edc5a981fe90f7))) (q (q (w 0x1fd41f784449103 0x202a222c7f31006 0x2b0c40244d389a6 0x1e0a443c4d3102e) (w 0x7542a0488d8196 0x7922a0c5930b22 0x2a1416c4893836e 0x4ce02e8132916b)) (q (w 0x116e22b845b0d95 0x344a2b4c4870ad1 0x19c0aa48b799aa 0xdb42c848bd8132) (w 0xecc37f872308d2 0x182c2a78ae88767 0x15bc6a048d98c1e 0xea4244846891bb)))))))) (q (q (q (q (q (q (q (w 0x24161dd808891df 0x10fa449c0671125 0x156a48ccac509d2 0x1bc4177491d970a) (w 0x251e079813c8de3 0x23ca4a5c0c50c89 0x15ec5a548f389ca 0x440c98b7092c7)) (q (w 0x7bc0f680a30082 0x9dc43f8693027a 0x25a620189ce8327 0x2724c0c577138d) (w 0x17944fd48bd917a 0x26ee3a584689327 0x271e50881e11301 0x1afc177819305d9))) (q (q (w 0x168c45984ee8327 0x21fc2a544ef889a 0x3be03980ee939f 0x29224ebc8e51ae9) (w 0x76c0e049dd800e 0x218c3a582d893bf 0x534284474b875a 0xe5e1cb820093cf)) (q (w 0x37124f4c20f03d9 0x604297407180e2 0x27fe623839c93eb 0x20a506c3ef05e9) (w 0xfbc2364a118dd6 0x28c611387b0944f 0x31aa51ac4e11015 0x12e1d080990096)))) (q (q (q (w 0x274457b807b00b1 0x15c4974a3786ae 0x1ae43b940578382 0x9e44b041c18ec2) (w 0x25862508aaa925f 0x1794204cc0b0811 0x28f610886469477 0x24361c6890d16c1)) (q (w 0x6fa51fcd330b55 0x3b409e405780ae 0x294e1d3838c9493 0x1fec4b289c702c5) (w 0x27ec4c989f70bce 0x271e6468a949327 0x154630785511631 0x15e42d389db0529))) (q (q (w 0x276c26287b093b7 0x15442d38def0442 0x3c66044c58af2 0x12cc181837513d6) (w 0x2b94313862b0bca 0x884307854f0af2 0x15e46f784c50b4e 0x29a440743758aa2)) (q (w 0xb1c315863308e2 0x141ba829304de 0x37bc0ec8bd5098a 0x153c2bc85510b4e) (w 0xdd64c98b270c1e 0xdd61ba8ae712c9 0x11c62bd82211761 0x11a2262c3750ff5))))) (q (q (q (q (w 0x138c3fd4551890a 0x27e419e85289327 0x27ee49885d093b7 0x1f7a2acc1a70ab1) (w 0x8642c844ab8956 0x271c498889094e7 0x28a43e648918ba2 0x123c5e74a298fea)) (q (w 0x80c4ad8200891f 0x29de3188bdc92b7 0xbc253dc4df1031 0x27a54ac62b03c2) (w 0x283441c409f805a 0x19d409e4a979016 0x35d2562c5a3155b 0x2b361f783118622))) (q (q (w 0x2b760a780cb0eed 0x169a574c91509d5 0x152a576c3cf0af2 0x2d0c2814a419482) (w 0xbc07048b99172 0x151c2bb85a881c3 0x6dc10e8bae95ef 0x2c662be8d0c9603)) (q (w 0x7f258dc14f001d 0x2d7243dc1ff10f6 0x21f41d083a306a6 0x12962528a58963f) (w 0x11a252cc0b704d9 0xf642594b2d8776 0x9d43204b339aae 0x2d061d688628c83)))) (q (q (q (w 0x25fe1dd897f1659 0x179e0b085e717b5 0x1c862e485610e41 0x29425a5c9cd0c4d) (w 0x50c45c4a518332 0x2d4e36c85a29173 0x16a25aec03f0c79 0x30142d54b71980a)) (q (w 0x11d405a840a970b 0x2a4081440b884a 0x40e46687b68153 0x7ba466c9d70c41) (w 0x3cc56247458e8a 0x111c22586ca93af 0x1ad439b88ac888f 0x22b60e68a508897))) (q (q (w 0x23325c5c49905ad 0x172c33348cd85a2 0x84410a8d46972f 0x11f25d3c2ed05d6) (w 0x2852089c4790226 0x1f2a094c4e10252 0x7ba5d4c7db0542 0x2eee0b28bab811e)) (q (w 0x1f625e3c1930a95 0x159a5e7c81b0202 0x10842ea4bdd86da 0x1d0c16888cd0c3a) (w 0x34e409e45d5991a 0x34c14c829d059a 0x152c4e3874910fe 0x16c61b985b097d3)))))) (q (q (q (q (q (w 0x2d025f7c03101cd 0x4541634b41926e 0x39c04580e497e7 0x110c568800e97ef) (w 0x296e1a58a5a980f 0x257e23f895f0905 0x302e10c885116c1 0x2062606c75b03d9)) (q (w 0x8343f44c0f87de 0xde61bc8c34985f 0x4624efc9df0131 0x303c2da4c3595ce) (w 0x20dc2618822981f 0x31ae0dd81e48987 0x24c430d858f1085 0x163e337867311ca))) (q (q (w 0x31f6421820d0fe1 0x2a1e5e08a871049 0x271a372c6e50f61 0x17c04a4ca5840a) (w 0xb743ac405f8006 0x32de0768ac4812b 0x32ac14a8c9f1a89 0x332e12c826502c6)) (q (w 0x2ef65de8c210dc9 0x20266ecca102c5 0x34ce3188cad195e 0x26cc2e0846f1459) (w 0x23ec62e873c88df 0x1cf661088a502c6 0x21dc40e84e51a1d 0x3cc34f87730452)))) (q (q (q (w 0x207427388010932 0xbcc0a08cf490ef 0x139440888770f52 0x32c4084877903a) (w 0x1a7c40084e91023 0x5043b9878f0202 0x21dc24582f3028a 0x1cf44228bbd0fb6)) (q (w 0x1f6c4eb87a88e7b 0x210a39ec73d177a 0x187c2348803075a 0x1f744a387aa90ef) (w 0x24c46598836945b 0x1cf410282290ba2 0x23ec140860b05e2 0x2444411829316ea))) (q (q (w 0x30bc2c946e58dca 0x120624584808e7b 0x272488c3b105b1 0x245c31b4bbd828e) (w 0x2faa31bc58100a6 0x167e3d683a10b3e 0x311c31583771889 0x23a414082c50b3e)) (q (w 0x16045808bdb0402 0x316461c868e86ef 0x1d7428987c711c6 0x8a411188830bce) (w 0x1efc1008a77040a 0xe941b983a28b3f 0x1a3e4fd859286e7 0x5943d8808f0e89))))) (q (q (q (q (w 0x23ac61d408f852a 0x30dc4fe48838afa 0x264434e49fd8316 0x30e62918a0097d7) (w 0x300a623c1611275 0x11344324c5d8942 0x3114623857290cb 0x32ce2268d60988b)) (q (w 0x2d7267ac44d10c5 0x21c05180d5023e 0x2e143b6411f96c2 0x2d76106820b106e) (w 0x2e1617f83f916c5 0x343e1d68a831745 0xf4c1e683f914a9 0x350603b83189a7f))) (q (q (w 0xc1e29883071015 0x7ba028c57900a1 0x139c2464d4f847a 0x354e2ed85c0891b) (w 0x11ba4b8c4e512e1 0x15dc5e4446f9a66 0x4162bf81049793 0x13225a6c57f1699)) (q (w 0x160451b44c989ce 0x356e0a68d06946f 0x220202fc15d00bd 0x2dc48c48818af6) (w 0x18de02686369233 0x31921e0c5790781 0x138462e4c658af6 0x15609f805498bb)))) (q (q (q (w 0x2d726b9c3af05ad 0x167c3e24b5d840a 0x1262fa80488b3f 0x2e1251bc4e7146d) (w 0xc31b4b8589ca 0x15608580548c6f 0x28ea4b0c4df12c1 0x214409e4a3b8bb6)) (q (w 0x31f43d848518416 0x34362c08d0c98fb 0xb14314840b0b89 0x3606226838e8817) (w 0x30a6c6c83b1046 0x1c943264d8f824e 0x137c6014d93875a 0x365e2c08cae9b2b))) (q (q (w 0x7ea62ec3f918b9 0x137c0fd46e58dca 0x17bc3144d9b8dca 0x52456e879a9b3b) (w 0x27c44e78b5b09c2 0x7ec270814f1b36 0xfec21f41fb8dca 0x7ee0fd82f28dcb)) (q (w 0x1a423cdca9d0e0d 0x27c60f789cf955a 0x113a556c33f1871 0x113e3118a4f1716) (w 0xa52527cb53110d 0x13402f4add9776 0x2eee64686fe80bf 0x33e2607c72d181d))))))) (q (q (q (q (q (q (w 0x24cc63d4c398b02 0x19c442386ff1726 0x1f5a63dc7fb0fae 0x33e627287af8f5e) (w 0x15845ff8d791039 0x188410286bd0a22 0xbb417582491626 0x239435a82b9107a)) (q (w 0x19c433788470d52 0x1af63eb891b196a 0xb4c1258b050c3d 0xea422e845709a2) (w 0x1fd43c1879d0f7a 0x2c54265424b866a 0x20f42348d610496 0x211c41188e50dfe))) (q (q (w 0x1fa433881fb0cde 0x1f5c125c9330b5a 0x115e49986bd05a7 0xc0a268c96d02c5) (w 0x30942b588951062 0x2f0c18d8325189e 0x89c48981790b4a 0x1ada35ec6310a8e)) (q (w 0x132e1688abd0996 0x1ade1688c9d1431 0x21143c886ad0f91 0x1ab43de48319056) (w 0x14e42458783103a 0x286600d80e69227 0x34545d74b058882 0x240de86310d06)))) (q (q (q (w 0x138448c800f160a 0x1cdc4898830960b 0x1c2c4294831991a 0x20c429c870b88d2) (w 0x2db464686ff160a 0x2c2c18084e90c62 0x170421785c909c2 0x246453a84e507f6)) (q (w 0x1a72489c2ff13da 0x1f4c3f282d10202 0x108a48cc82b102a 0x27043f18b05855a) (w 0x2c143f84b138f06 0x2c4c24587910cbe 0x323437f870b1ad2 0x844ad470b8c62))) (q (q (w 0x3c2208329003e 0x7ec13289190e16 0x138427486311226 0x924585830105fe) (w 0xfec2e085c913da 0x3162385ca7509ca 0x2453c8c250b36 0x2c2c31889290302)) (q (w 0x1c2c270800f096a 0x25745fb807e8b37 0x1f744eb87aa9227 0x252448d877092b7) (w 0x24cc44787e912b6 0x39c0728039027e 0x2db4003891302f2 0x18c400784b50b36))))) (q (q (q (q (w 0x27b412482ff09d2 0x170421784e11616 0x1c2c53a84e507f6 0x1dc65dd88528b37) (w 0x46c08b80470275 0x1dec15687da822f 0x24dc61f89c0911f 0x2c2c2a58cbf10fe)) (q (w 0x29d427286510b36 0x138427482d28b37 0x1dc2169c2e509ca 0x2e0462c49139792) (w 0x23b44898163030e 0x2c2c27486311062 0x13942e085c909c2 0x2db40028a750e16))) (q (q (w 0x24de1fd859b03f6 0x39c072814b0071 0x2c160a58cde92b7 0x2dbc2d28bc105ad) (w 0x1fc53b81ff0a46 0x18c400788e9160a 0x50446d4a7782ba 0x236c4998a7691b7)) (q (w 0x70c5ab48db801e 0x3c47488db02c6 0x140038441126e 0x13a42cd81fb16da) (w 0xfec53a84e109ca 0x50409a459b8e16 0x2cc258848f0f3e 0x1f4c0fd8b6d0f7e)))) (q (q (q (w 0x1f94168869c8283 0x20543e981010282 0x924699859b1056 0x170421784e113da) (w 0x50653a84e507f6 0x21ba247c4e11045 0x58c6e289631782 0x1a0c5d7817903f2)) (q (w 0x22540de82650c62 0x12d440c84e9107a 0x27b40a0870b09ca 0x1df20fcc48f14ea) (w 0x12c63c8878f1292 0x1fba2cdc45d071d 0x12c42cd88451176 0x2e042af44b1925e))) (q (q (w 0x18c448981631562 0x243c0d0455f801e 0x61c0cf8bc28343 0x20c40d084b0830f) (w 0x61c295854704ca 0x157c1f388950ee2 0x123c0fc800f1062 0x1724385814104ca)) (q (w 0x29d44f68b0b0b82 0x13a431882ff07f6 0x20f20a0c4e109ca 0x214c37f88c11b06) (w 0x243c4998cc708e2 0x14bc5bc817902c6 0x282444a83e90876 0x138427284e90c62)))))) (q (q (q (q (q (w 0x12f20c3c2650282 0x67e0bc8b4d034e 0x58c2a386610a55 0x6863188c6d0ad6) (w 0x1f0c152845d1b25 0x1e2441d88370ff6 0x16f418d844083f3 0xf9e69986290606)) (q (w 0x1f0c1fdc2a50845 0x12c63c4883b08ba 0x99469984e903f1 0x1c740d08302897b) (w 0x61c0a08d33097a 0x68629e8440830f 0x1d6c2b0858f0279 0x17e076805f18d6))) (q (q (w 0x17c10284c30ff5 0x1ec449981bb058e 0x8d40a9405f82aa 0x1a0c02f82f105e6) (w 0x172429885430a46 0x10ec2e08d530c1e 0xc0c48780650342 0x27dc5378163112a)) (q (w 0x13942748631030e 0x39202fc14109c2 0x1c4580892502ae 0x3c0a08631121e) (w 0x17c44a816309c2 0x18c402f800f033e 0x17e270882309c2 0x32f2032c0670271)))) (q (q (q (w 0x3c038c78904ca 0x17e270805f096a 0x194441b8d190871 0x1fec16280ed1032) (w 0x10ec29488fd0a86 0x13942e383e90c62 0x31bc315415389d2 0x17cc0a98822830f)) (q (w 0x14bc0d18163030e 0x171c2e1843b0a52 0x34cc270863100be 0x194417a405f8282) (w 0x1f5a0a9c8fd1032 0x8d640c819f8202 0x17c2e383e902a6 0x54e270882309ca))) (q (q (w 0x20dc5b285690e09 0x121c67e44399032 0x200451486010912 0x1bcc21c87f50f72) (w 0x1c8c2a688591aea 0xcb42a287d7191a 0x2e4c18144398a62 0x208c30981c70872)) (q (w 0x14bc29481a302c6 0x13841f4843b0c62 0x312414984e909ca 0x171c2e185c902a6) (w 0x54e02f81411a66 0x4ec026809902b1 0x78c1ef8cf90272 0x3c69984e903c2))))) (q (q (q (q (w 0x27c21efc1fb09c2 0x3b402981e5040a 0x1ec469983df0272 0x319c0b28cf900c2) (w 0x61400481410182 0x604007817d02c6 0x14a4202826b0a5e 0x138402f81530876)) (q (w 0x15c41f3417d8c62 0xf7e699826b8c56 0x11041f3c5230c1d 0x29e40b14439852a) (w 0x50421c85f307be 0xf7e0be85c102a6 0x39c21cc4b10a71 0x176c2e481630352))) (q (q (w 0x2a341818b930a56 0x50469984e10c62 0x17c1ef8b6d015e 0x10ee0be85c102a6) (w 0x10e60bc800f0871 0x10ec21c826b02c5 0x50469984e10bb6 0x5f41ef85c10b92)) (q (w 0x246c3f4426b82a6 0x13a463d44398fae 0x10ee69984e109ca 0x34cc21d806b0271) (w 0x11041f3852b0a86 0x27dc53781630606 0x2cc057826b1412 0x54c0be83df16da)))) (q (q (q (w 0x17e0a0863100be 0x54e4108c570f7d 0x30a0bec4e91a69 0x302a135ce031162) (w 0x1f4c3b482d10202 0x1fdc4158825114e 0x1faa1efc13f102a 0x210c40d87d90d6e)) (q (w 0x10ee1d6857487cf 0x12c63388c090279 0x12f620282690b8d 0x18c46508db5127d) (w 0x8344e344c382ba 0x2402e81588a57 0x4f407681350272 0x14f60f786910cea))) (q (q (w 0x14f21f3c3e71049 0x139467c83e7041a 0x1ec439c800f1a66 0x30457081fb09c2) (w 0x5940bd8175001e 0x504261892909c2 0x4ec67c4175852a 0x13840ef823302b2)) (q (w 0x3c06081fb1a66 0x46a1f3c4e10442 0x46c09a44c3809a 0x186033806102b2) (w 0x14f64ae81b90405 0x20643eb86b70fd1 0x24642a3c83d0a87 0x7ec27285c30492))))))))) (q (q (q (q (q (q (q (q (w 0x26c4220455f89c2 0x17cc149860f0b7a 0x13a4007817f0abe 0xa5402f814109c2) (w 0x4e40dc811a8abf 0x18410f811b83fe 0x5fc09d815917ce 0x4e22b4c1fb00c2)) (q (w 0x1842b4818b055e 0x34cc272863102c6 0x5d40fd84e100be 0x157c0608cf9052a) (w 0x18657089290282 0xc0c0d085590691 0x5d616183e5070e 0x371423881df03c2))) (q (q (w 0x13842748bb1036e 0xb5a0d0c6311a66 0x32d456443499266 0x24cc23487d70e02) (w 0x30429c811b1782 0x76c04c84e11a66 0x28041a1863110f6 0x145b683e90c1e)) (q (w 0xd7c0d086770be6 0x8427284e90006 0x6400e81410312 0x57402f8061031a) (w 0x156632882d687cb 0x3a413583df1782 0x2641f2855f97de 0x1384318887b03b6)))) (q (q (q (w 0x17cc3078a010686 0xc1af81a10cee 0x7401084e509d2 0x5740c4818d0032) (w 0xf960a0805f00c2 0x19dc27284e90abd 0x157e270814100c2 0x4e42b4cbc10691)) (q (w 0x87c2af80c10a72 0x138450083e503be 0x1430782af1a66 0xd7c0d086770be6) (w 0x6401084e90006 0x63400e814109ca 0x57402f80610312 0x14e408d834887cb))) (q (q (w 0x142708d330182 0x2acc1d3896303b6 0x19dc2f983e50442 0x13a4001835f0342) (w 0x63400c801d0042 0x17c272815d0312 0x46e318814100c2 0x106c18986ef0a39)) (q (w 0xb5c2a686230e22 0x374189c8230a62 0x2acc1b083a70236 0x183c1f2822111b2) (w 0x19dc5b685f30bea 0x74010835f0342 0x63400180050032 0x18c421981650312))))) (q (q (q (q (w 0x17c0a084e109d2 0x46e0ae806109ca 0x14f20c4c5f50625 0x150c1ef418d8c62) (w 0x87407380e904d6 0x18433b8631184a 0x5742ad83470282 0x1384007883d00be)) (q (w 0x68627484e50236 0x6340d0855f00fd 0x46c27084e9001e 0x17c0ae855b068e) (w 0x32c420284408343 0x6840c6821f00ea 0x156c19f8789001e 0x57402f84e10c62))) (q (q (w 0x2aea0d0c0610236 0x1ef43e887e30516 0x152c35f883d0916 0xb5c5c083610312) (w 0x6842a783031046 0x139402f84e10866 0x50403086770be6 0x3742ac85388313)) (q (w 0x18427084e50312 0x68605984c28313 0x239437f88771045 0x246c258866f108e) (w 0x87649987d70fd2 0x31942d283a70311 0x115c0078bf10442 0x13942748631043a)))) (q (q (q (w 0x19dc2e4811b09c2 0x3084007421d80c2 0x138410e82d304d7 0x14e421d82d6843b) (w 0x9ac5c084e102fa 0x14920bec4e100c2 0x5f429c883d0916 0x1384030826b09ca)) (q (w 0x14003807e82fb 0x56409a80c104d7 0x4e405785c685a7 0x19c03a8be7080a) (w 0xc4e27281a11a66 0xf7c3078bc10311 0x17cc0ef8221026e 0xc4c16980610cee))) (q (q (w 0x46c0c684e50342 0x34cc0a0821d02fa 0xf7a1a4c4e909c2 0x6241d38c651782) (w 0x7f40ed81370c1e 0x68418982d30692 0x13942748631031a 0x17cc08d8d3309c2)) (q (w 0x8740a080610cee 0x2bc45841fd82fa 0x2cc08b40c18182 0x34cc2728159026a) (w 0x3c060817d043a 0x5f60a084e103fa 0x14e42ba8de30311 0x7f400784e90c1e)))))) (q (q (q (q (q (w 0x19dc2f98dab09c2 0x5f403086310282 0x564032815482fb 0x5f469984e117b2) (w 0xc0a032c1410182 0x169c1c38bc1013e 0x54c1af82d7074e 0x7640ed81bb0012)) (q (w 0x42416387b1035a 0x19437a893302ba 0x138427486311b12 0x184272805f1a66) (w 0x504060817d097a 0x7c0ba4065996e 0x87c110807f002e 0xd7c43d820303be))) (q (q (w 0x3c5f88683036e 0x57408d817d00ca 0x34cc27084e90c62 0x184272805f0282) (w 0x1960938d84802f 0x1fec3288d730ed9 0x138427284e91046 0x3c3188be4813f)) (q (w 0x5c04f816309c2 0x3243c8409f897a 0x18404f8a1c8237 0x19445d187fa813f) (w 0x5662d188b302a7 0x13942748175906e 0x1ec20bec4e11046 0x8141138693131e)))) (q (q (q (w 0x58c3188c2d0a96 0x27c33b85f302fa 0x17c0a08061002e 0x22045b8826a802f) (w 0x377a030c22703fe 0x121c244834f13aa 0x27e0808b6508da 0x2db400381c300c1)) (q (w 0x1e24007809f07d2 0x1bcc45988590d5a 0x20ec6ba85a30a9a 0x18c43fd87c30fae) (w 0x139427484e11032 0x50427081631046 0x17c00b86770bb6 0x18600b8d3318da))) (q (q (w 0x15b41f386251255 0x504699863102ba 0x27e494801700be 0x18c42d28db51255) (w 0xc0c6028dea82fb 0x195467c41898c62 0x138400781fb1a66 0x5f42b581630312)) (q (w 0x18c468d800f0182 0x138400b805f0282 0x27c66e8061013e 0x26dc0b1417d80c2) (w 0x27c0be85db15be 0x5c0a08d3300c2 0x18600b8d330e4a 0x27e00b8d330c51))))) (q (q (q (q (w 0x1d344208ce70f15 0x5f639c854b0d7e 0x5f43d88ca11a35 0x3a0bec15d0c62) (w 0x1caa0c4c4e103a6 0x2b74173820d1212 0x168c2a6867510b2 0x328468d87b10e72)) (q (w 0x17240be815d0c62 0x184272805f013e 0x33e20bec8890312 0x30415781398272) (w 0x18c40ff800f0316 0x2dbc02f814109c2 0x58c31581e103c6 0x139400b817d1a66))) (q (q (w 0x50406081388317 0x34cc0b1862b03c6 0x13940d0801702fa 0x1f8c10c88908183) (w 0x20743b383ad0e96 0x1cd440a87f51036 0xa4c2de8441060a 0x13a42728137027e)) (q (w 0x1ebc2708d3303f6 0x18a40d087d70182 0x34c40b1862b03c6 0x34cc00b806102fa) (w 0x62c14a40c189ca 0x24bc38b40c18182 0x17c2a688590b92 0x5c06086770bb6)))) (q (q (q (w 0x212c59c413980c2 0x1c120bec8251052 0x62e5d183ad1416 0x62c0d0c33105b1) (w 0xeb464687230db2 0x22cc5d188610836 0x23bc376418b8b46 0x70e2fe8339103a)) (q (w 0x70a0fecba90f69 0x2e8c430818b0836 0x21020e1c5a31166 0x8763e287eb0542) (w 0x5f438b84ab0386 0x13a4219813901ba 0x153442c85c90c26 0x30433b85db00be))) (q (q (w 0x139403084e1002e 0x153442c87168273 0x18ac4c582f082fb 0x9ae2fe86228387) (w 0xeb464687230e0a 0x62e2c3818a855f 0xabc0c5826b0b25 0x32343918613075a)) (q (w 0x176c0be88371046 0x70a0bec4e10b92 0x34cc0be8829075a 0x4e441b8c8d0e46) (w 0x30433b85db00be 0x186270801700c2 0x1dfc4e589d70f31 0x1ee43e688010d5a))))))) (q (q (q (q (q (q (w 0x216409c80610fee 0x19dc2e485db0a9a 0x5c27084e90182 0x306475801680c3) (w 0x168c33a8a490589 0x27c2de80610273 0x301419e83e0813f 0x5f62d285a90ad6)) (q (w 0x15ca0c5c63119d1 0x70e001832905fa 0x5f20fcc1f91045 0x15ac11383030aa6) (w 0x1841b88a1c82fb 0x2f04378426b813e 0x20ec3e188370542 0x81411287e91046))) (q (q (w 0x2254010801f0402 0x34cc315817d0386 0x18c402f837102ba 0x1384135800f11da) (w 0x30404f85c70882 0x504274801700c2 0x27e4308840803f 0x3c038818702c5)) (q (w 0x18ac0f0887a80e3 0x58c0c381b704ca 0x5c030801f00e2 0x34cc270863100be) (w 0x7e65b82c6802f 0x270202fc11b0f91 0x17c030c62310de 0x2ffc2d38539074e)))) (q (q (q (w 0xdac5d1405f8c62 0x1c645985750a4a 0x14c41d68bd90e79 0x7c40b2852d106e) (w 0x18c403886910e52 0x208c27487fb09ca 0x3c3d8832500be 0x2f4c0dd80090a22)) (q (w 0x6b40db81dd057e 0x9a40b184e1003e 0x5c2dd862904ca 0x1a7a02fc1391a66) (w 0x92a038c76d033e 0x1fec32880711606 0x206441182e50fae 0x1cd404987b480e3))) (q (q (w 0x308c00780708127 0x17c27084e509d2 0x1c60b18d33152a 0x2fc42dc85270881) (w 0x1384007862b0c52 0x34cc00b81630a22 0x5062a388228183 0x1f5a0becc631039)) (q (w 0xa8455d41878e6a 0x1c40608140833f 0x287427284e100be 0x32404987828183) (w 0x16ec14940938f86 0x20620a0cd330c52 0x1f5c27287e90d6e 0x13840a08823107a))))) (q (q (q (q (w 0x70e5ba800e8283 0x504060424b89c2 0x17e00b805f00e2 0x1c6112863117c5) (w 0x3063f187350f95 0x197a0a0c2190e91 0x1442030c62300c2 0x9a602f801714f2)) (q (w 0x1f5c135c7351031 0x1102169c4e5055f 0x240d584050a3e 0x5e461281050066) (w 0x18c400b851100be 0xc4e0ab80e88067 0x39c09385bf0589 0xbc1898c270882))) (q (q (w 0x804019807f064a 0x13842748631184a 0x17c288817905a6 0x1940ab4033802e) (w 0x89464a80e901ce 0x138401981a7034a 0x144402f817905a6 0x1843f24033802e)) (q (w 0x8140fc892f138e 0x2a1c01982691a66 0x208a032c4e909c2 0x11042dc862900c2) (w 0x3094100807f064a 0x13a43188a8700ca 0x14440bc8d3309c2 0xce019801700be)))) (q (q (q (w 0xb4c112818b0271 0x5c02f851102f2 0x144402f89f70066 0x1384134843d002e) (w 0x19624588028067 0x1fe31485bb0e8d 0x2adc5dd84f50a71 0x13942748bc30472)) (q (w 0x16ec314412789c2 0x138400781270272 0xcc35e8d3304d2 0x24c02f80170a22) (w 0xcc35e84e1001e 0x5c288826900be 0x7ec049403389ca 0x2f0c35e800f00fe))) (q (q (w 0x34cc27084e50a22 0x5c02f823702ba 0x229400741278066 0x55e02f803309c2) (w 0x57469988a500fd 0x24c00b803300be 0x55c01981fb09ca 0x17c4fb851080ff)) (q (w 0x24cc3b84017802e 0x514543806080bf 0x208c00b805f05e6 0xcc0ab812709d2) (w 0x5e03f84e509c2 0xce2ef85e31089 0x24cc6b98b050ee9 0x3243c8800f1396)))))) (q (q (q (q (q (w 0x13a431487c91006 0x123c69984e109ca 0x24cc6b9877480bf 0x24ca030c9cb0296) (w 0x19341c78c4d028a 0x1843c8865f054a 0xcc3e4880305e6 0x17c2e485df0bc6)) (q (w 0x5c27084e509d2 0x2eec27a4033891e 0x12c2030c61300bf 0x1a4c43f81ed1472) (w 0x1ec449988530e12 0xbcc11481450476 0x184c03082f1040a 0x23ec2b440618bbe))) (q (q (w 0x18400789cb0296 0x123c27084e509d2 0x5c17980330c26 0x122c563885280c3) (w 0x3243c18c8d0dfe 0x1ef420f877880ff 0x184c02f8aa100fe 0x123c01980610c16)) (q (w 0x19ea019c4e909ca 0x272c3d7826117be 0x18401984e5002e 0x98424785470067) (w 0x139469980171652 0x1ae426587da80bf 0x1fe0be87bc80c3 0x4e2049c1170269)))) (q (q (q (w 0x1943fa40c980be 0x324245893880cb 0x5c59485a30cea 0x45e272848f1a66) (w 0x1f441688ad500fd 0x34cc59487e3103e 0x139400b848f0066 0x2d943eb407f8192)) (q (w 0x2942093c5c507d2 0x115430081d10a6e 0x23bc5d1861b00c2 0x1ed43ee81fd0fb6) (w 0x177c39a87cd0f96 0x1cdc37f82710b92 0x32fc16b8335191a 0x239403f8117024e))) (q (q (w 0x2ca402f8d750de6 0x5c24780331a66 0x5a019c0c909d2 0x107200bc0331a92) (w 0x82c3b34033861e 0x1862c087b080bf 0x120a03fcde30b25 0x2bd2064c47f171a)) (q (w 0x96c644411786ae 0x4e648187fc824f 0x5163f583ad0fbd 0x2fbc0188d8f01d1) (w 0x5f62988d4c82af 0x33b20c5c98d0e91 0x7b66b088630756 0x188459e81d10c7d))))) (q (q (q (q (w 0x7e617682eb032e 0xae415b80411a5d 0x48e19a81228453 0x8e62268cd11015) (w 0x5741a18aef10f1 0x1f0c4b3883a8477 0x317c2c942698fd2 0x3dc16387d684e3)) (q (w 0x7643d18a0d01da 0x20645a88485096e 0x2f5441c8b510942 0x2b4440542a583c2) (w 0x2d44259833f054a 0xb4e5ea8838854b 0x47a152c2a50c1d 0x168c3a4865b0cea))) (q (q (w 0x9461e411f8ba2 0x2e7404489110a62 0xec4498865b0dae 0x13ec07440258432) (w 0x1b0c1548a3c8113 0x210439f87310d96 0x1cc43d143138f4a 0xd3418985a9040a)) (q (w 0x9435a83eb032a 0x19cc42382f50de6 0x1db41968b610cde 0x40427c84850c62) (w 0xd41a384b714f6 0xd1c30789930112 0x1f5c270880b0112 0x2c8a012c7e90966)))) (q (q (q (w 0x3943078bb3085a 0xd1c27d8b5916de 0x12cc01b80310012 0x39201bc089004a) (w 0x13ec00480370176 0xc604484b30062 0x1c33d892501c9 0x12dc26f84af09f6)) (q (w 0x2ba2012c031004a 0x9427084df09c6 0xc665a8c08804b 0x9401bca431469) (w 0x1e6416787de804b 0x2ee26f87ae8113 0x279a0cacc2f106d 0x2d843dc431387a6))) (q (q (w 0xc962d180d70cea 0x3302196c4530895 0x2d9c036433183f6 0x24c09d800703c6) (w 0x1b62f78301017e 0x50c01283131851 0x3a2049c0bb006e 0x1b841818509068a)) (q (w 0x178405d80370286 0x14220f1c0250c52 0xc060a1857306fa 0x18ac18083d70a11) (w 0xdc0a186290bc2 0x1b40f180bb004a 0xdc0a1862b0c52 0x1b626f80250176)))))))) (q (q (q (q (q (q (w 0x24a0f1c8f70f79 0x58405e86290bd6 0x24e05d8037004a 0x18ac1be83d70ae5) (w 0x2ec01b81430a12 0x1b401286290bca 0x276c26940bd8126 0x144c2d186d90476)) (q (w 0xdf405e8c6d1326 0x18c431586291a62 0x137c40c84e109c6 0x24c0368509074e) (w 0x2ec01b8143004a 0x1fac3ad8192806f 0x24e17f8d9c80db 0x2f62708293104d))) (q (q (w 0x20644058acd1071 0x1fd456687fe8477 0x92411d43018fe6 0x9431485c9017a) (w 0x1df2012c4e109be 0x335410e40bd8196 0x138402d423b85d6 0xec453943138f86)) (q (w 0x9457083128673 0x77400f4025806e 0x8342c8401f8c56 0x1ec410687ba806f) (w 0x152c3f488371202 0xa94635433d83f6 0x6dc1638115008e 0x2ecc31985830676)))) (q (q (q (w 0x128425b8161004a 0x206208ac33d003e 0x3b4242843f152e 0x12bc5ac840f058e) (w 0x7c250811503ba 0x17241804115804a 0xb1c16288a10492 0x2a943f98a0d01da)) (q (w 0x943fa87ff0966 0xc42180c4a1090a 0xcee1f78a0d14ca 0x202c00f85c9090a) (w 0xd36506880a8693 0xd2445082c701da 0xd2641c801f090a 0x4540b085491765))) (q (q (w 0x22321a7c01f0966 0x158419c87671666 0x20142e88931069e 0x184c1a488a91036) (w 0xc0401284a109da 0x7ec00f833d022a 0xc0455284b28603 0x45600f8025022a)) (q (w 0x12bc25983d71305 0x4544c2856d054a 0x90a00fcae1003e 0x146208ac1df012e) (w 0x27c4144015802a 0x48c6b0409f9002 0x1bfc17682eb08d2 0x19bc42386690d6a))))) (q (q (q (q (w 0x5c58441df859e 0x2cfc0f5863e854b 0x194a0f5c299053a 0x4f43c9803f1a46) (w 0x241404381ef001a 0x234c06f867503f6 0x168c2a587970cb6 0x1aec10785d10c46)) (q (w 0x2143d28c530f56 0x275c3cf400d93ae 0x5c372400d801a 0x21e25c8d3c807f) (w 0x266a06fc44d0c45 0x22e43ab430187b2 0xd3e1e285008693 0xc8a1afc1fb0fd1))) (q (q (w 0x82c0c943238afa 0x1ec42a5876d06d7 0x188a1b8c35f0cda 0x20821c3c825101a) (w 0x323439b862316fa 0xe3c6d38c18871f 0x18a42e4842f070e 0x144c19183cd074e)) (q (w 0x2384578887d15c2 0xe3e1e483cf0786 0x321c2148da7089d 0x10bc30643c388f2) (w 0x156c60f802901ce 0x83413843df93c2 0xa4011817f0f62 0x1c8c1ef83871832)))) (q (q (q (w 0x168c4598863191a 0x1dc1e18393105a 0xf3c1e6887d0792 0x2b842898323074e) (w 0x9c61e6882309ce 0x208c138848505ad 0x9c61d383cd071e 0xa521c7c4a30a01)) (q (w 0xa4016c02d1136 0xf0e59b89de8727 0x33621e4c99d0529 0x1dc1c9806f029a) (w 0x37141128cf687bf 0x8962c0817f0402 0x2b8c1ef8147071d 0xdc413884e715c2))) (q (q (w 0x33ac59b438f86be 0x19c14782c704b2 0x8400d809d012e 0x2cdc097809a812f) (w 0x25c1d18581058e 0xb41e1409780ee 0xb603b8581058e 0x802097c3c3058d)) (q (w 0x21412c812f1796 0x8400d828f00ee 0x25c09f802d0746 0x9c4273810d00ee) (w 0x2e3a00dc35f06e2 0xb743d0402d89ce 0x2f344324097906a 0x208c405883b107a)))))) (q (q (q (q (q (w 0x1d3404b8c8d0e6e 0x29ac0254097906e 0x10bc073404b9346 0x11dc04986290606) (w 0x1bc12c833d02aa 0xa5400c82930786 0xd4c570800303f6 0xe8c2bc85810792)) (q (w 0x552049c07709ce 0xcf40378e0301ce 0xa5414980190c16 0x2b840fd8a6d0126) (w 0x1b3c1d1857906a6 0xd7c13884e70792 0x24e001837100ee 0x8c1498d45012d))) (q (q (w 0x24c1c7801b0726 0xe8c2c085790f62 0x9c449a8ae10d9e 0xc1b8807706be) (w 0x1604680401b89ce 0x169c2b7835c8047 0x24e2bc800313d6 0x23a04bcc0f1ae9)) (q (w 0x33d4410408f8cda 0x23a086c8091066 0x82c56e408f971e 0x80600787650f62) (w 0x9c61918ae10a25 0x23c271820106bd 0x5fc4578ca2811f 0x28cc412408f811e)))) (q (q (q (w 0x9946af42019052 0x1e12132c01b000a 0xe1c41088291ab2 0xf3c1e68c190c46) (w 0x1ec4047835f074e 0x1e14156820086e3 0x10846a142019052 0x271c301883f039a)) (q (w 0xab43028d5919ce 0x323439b854b0d7e 0x20443118cbf06ce 0xedc625438f86be) (w 0x121c3a68bf910d6 0xe3c3c1878f0f16 0x8043118cbf06ce 0x6c646872306be))) (q (q (w 0xab443542019832 0x20cc41788210f0e 0xcf41af8c190402 0x1dda100c2650f62) (w 0x141c513814701ea 0x23c27186d10696 0xcf63c0801b0f06 0xc2c1b3848705f5)) (q (w 0x1e140418623197e 0x1bac37b833d1832 0x1e043c3878d0b46 0x23c04283890f06) (w 0x80453e85850036 0x2a7a041c26506e2 0xa3c12c804b14d6 0xe8c01083190052))))) (q (q (q (q (w 0x23c2bc8077079e 0x1ba025c083001e 0x53436888b90b62 0xc1e7804b09c6) (w 0x23c041802900ee 0x454565823e8097 0x7ec03b8029013a 0x12c650823e80df)) (q (w 0x76463c408583f6 0x3c00d83c9010a 0x12c037813f1ab6 0xf22042c083011e) (w 0x2766ad800f06f2 0x26404e81db058d 0x1bc09f880f010a 0x1dc014804b0036))) (q (q (w 0x14d2037c083011e 0x2214436868f04ee 0x4341c3820d0e9a 0x1afc2d188b3050a) (w 0x75401b40858a96 0xe9c1c380850e9a 0x32343918d5b00de 0xd7c04180dd0096)) (q (w 0x89413887b1011e 0x182a01bc08f00ee 0x3a4073813f1c06 0xdc149808f0052) (w 0xd744ff89748053 0x179443e839d025e 0xc2bc8d450c16 0x6c367808f00ee)))) (q (w 0xa4c14a801915c2 0x1b8463c404b806e 0xe746a283c306ba 0x1dc001887d1b56) (w 0x6f8032 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,76171182081769100989030417),(7,123160269013145),(10,7261360160768925175141195976376392),(11,16309280983),(13,8080637788417045225607),(15,1139534413333717165),(17,7637776302016331628679),(18,16980386015),(19,1085497268072218825),(20,7896138811487173156999),(22,16175030479),(24,119859250954267),(25,12618036865563303231567),(27,9150548944692199219335),(31,16309215445),(36,8486502173637977514081),(37,591804859909178424066500313223),(40,8892330559207405863110),(42,72845861093901949281116299),(43,73148203427459769927303339),(45,1753143),(47,8043428983966091583535),(48,16040714286),(49,544997681681326127),(50,9298140911124588765262),(54,15975961337305821478959),(55,1526546666343698888876555374244018465505778090612299538567),(56,1004398935513636999),(63,13577731441902855397424),(64,1094496220117393614),(67,139104530112669),(68,7600923335263932358715),(70,114910240563337),(71,7896138811487173083271),(73,596754202362259183091697688711),(74,5756032738067560767504),(75,981848498159411250),(79,9150666047629634240600),(84,85232590958001442349342730),(85,916177787583101432530488442964),(86,1085481323140030609),(89,133605830647955),(93,123710024925340),(94,105563317526592),(96,119859653853248),(100,73148203427459771806204050),(109,3173083188253268459526),(111,66526963753040),(112,761196308224704647),(119,62871780292669494613074056),(125,133603213631627),(129,911196412064140109638250856502),(130,1040428282691068039),(131,100616656650393),(132,1094477525533655194),(134,106394622747099001271402576),(137,67103500542408130997485714),(139,8191340770858311590027),(140,123709286916303),(141,138548666662967),(143,222855504159779939568503357457),(144,14967038030),(145,5760432135305891039584357900853274),(146,19647221518752543628550150),(147,100617462079626),(148,8486515702034012422344),(149,1094477525533565062),(152,14967038042),(153,66496823744058005491163275),(156,8855473096552094556231),(158,2342938),(160,62126769537041),(162,8855365002463449587776),(169,12987642854858214482017),(171,64080484841426132845871239),(172,1135026966690144353),(173,222104838832168),(179,31131758528153741401669642),(182,102816619552940),(184,1324114368627277863),(186,1135039062124118113),(190,1612416770911297606),(195,1523803),(196,1004420926685913241),(197,1080959577744744508),(198,8228085622624029556878),(201,238048629882927),(202,131954280636463),(205,517946946456313882),(207,11806479223652350386231),(208,1504251209178538057),(215,100611421339707),(217,1918668573440794230794),(224,9150449830856921317392),(225,1040454674191671449),(229,22669757442230449363869723),(231,9298023790046486437952),(233,12282355881),(235,124523971651310819905904669),(239,86744006640066846743830554),(241,981886985562406939),(244,9150621010532305518689),(245,960732746783178471124440047654),(246,15054128499941815550031),(252,117279825469335655615569980),(253,1581239),(254,9150449853955188408377),(270,9150666030035837517881),(276,777444480735463047443700367400),(282,14631256091),(284,1094495114095239257),(285,792356587398761429513231892527),(286,131945757810735),(289,1080969475564880016),(290,745501),(293,1040454123898986649),(295,17833685210871661313736710),(299,8855473083357954695207),(301,12282405011),(305,102816619380883),(308,1441288233086795824),(309,1785915),(316,1116992773347090489),(321,134700644655253),(333,1842038771873669164),(338,16309215379),(343,1786042),(345,96725207695357269139382299),(352,626472622171621152805172674760),(356,132506252402863),(361,139104932954226),(363,6510313552),(364,183623811194950),(369,37478951172067865624117276),(378,50583642456090),(384,8302034753797307441297),(387,108207458002074610195423279),(392,63779392602162),(393,15101321398),(396,8892330556458223648903),(398,122060220735623),(399,15503909071),(401,1040455772629557383),(402,113261912186906),(406,1020135438933372122259186524185),(408,14362878104),(412,13577312604387052888081),(413,6899604764352240640087),(420,72846082666500015677177872),(422,963833548350644250),(423,8302034753246746714272),(428,224853818949638),(431,1499200),(437,238048629874705),(439,133603213615258),(441,8781650092016235233422),(442,1139547611097325646),(443,42041703694710787356644026537626353806),(450,16711590067),(453,1504246261309063238),(454,183623811194954),(456,183623744045126),(458,8818557095360918577312),(459,71939314447281846440288422),(462,936862535504150670),(463,1085495067505451184),(473,1855545175393804336),(480,76473708761179823164465352),(481,62870562857093628412641416),(483,9298244502719494168718),(484,8191291231262544945287),(489,123709286916241),(490,131947905556559),(491,132506252378321),(492,1013431975439179921),(504,34759827421229969580310534),(506,139104529948847),(507,846853145309220565352855535686),(509,544999332492271641),(515,282266651374322594358569009170),(516,599232500440088164236923617480),(517,9335151513211137122482),(524,7504798598752878630140239046606888),(526,1540279456911474758),(529,66528238829624),(531,16711852243),(536,9003002017000365203609),(540,1135012671697158205),(546,856730677555863171585989828686),(547,1837521980254511180),(557,1837521980254421017),(560,134702725242907),(562,9150404801458388541468),(563,1121523314097250473),(564,193520556802128),(565,62128917282895),(567,1099011914909606109),(568,132503701938349),(573,67103500542408132071235723),(576,563003285842878523),(582,1085487920612253835),(591,1013431426891833551),(594,139104932815061),(596,139104395944141),(597,9150512907648506642489),(600,157244794028188),(601,139103322218696),(602,1040455773166362759),(605,689131017068429449),(608,8486322008206566809616),(609,981886983751221391),(610,139104932995150),(612,8929210537655454359691),(614,106394622792065170369339409),(615,8276050093369543095791263295307786),(616,1139531664017686696),(618,50033081270342),(619,76171514204273412019036360),(620,1504258906229694538),(621,100065759666233),(622,8523391177432659263695),(631,544988887400505424),(632,124523824041332732282282032),(633,68723839205405),(635,563016481593032760),(645,37783396497502685851615297),(658,119858982486106),(661,62126769504303),(667,36573880323514957748928556),(669,37783396483989687744757812),(672,61146921975063847792725458119500890152),(677,432),(678,420),(680,193528878342224),(691,4132561606655254822952),(714,110514274508948),(719,2821370978235444614867600568068325523951042614),(721,428),(731,1000367381845531651190460612648),(744,424),(745,13577366650333038387277),(746,921065172587917929112461074484),(747,1504253408134668358),(748,162181455118376),(755,139104932987061),(764,7708226811039945284971416212938800),(765,1008906382290419800),(772,136904768413877),(776,16712007797),(779,100954161410918088182521930),(785,6510280784),(791,562985691509047338),(794,213856219643910),(795,67103279127421206809239691),(796,216055242899462),(797,126455515504777),(798,27202970889757340920266758),(799,213308745809960),(800,34456636623030742931537938),(801,222652312666118),(802,224851335921670),(803,224853617901608),(804,3449143),(805,4464634540575601393744),(807,3547451),(808,138553095626845),(811,544999334170386520),(812,126456051843159),(814,940872213068901044927098134600),(817,12550856818),(818,3350811),(819,68727262249052),(821,3514653),(822,12282355847),(824,157244793782331),(826,3514655),(828,218256548134952),(829,981887535050621074),(830,563016481593065532),(831,213310893555784),(832,3187043),(834,3186983),(836,3186987),(837,2140020494574620327942),(838,1927641249855528986),(839,62129386946608),(841,3547439),(843,33851841631294956146851856),(844,3186995),(846,32989308665882),(848,3547447),(849,37782510950181813489213480),(850,8892402596457726746766),(851,3383611),(852,3416379),(856,599232500440088165885855023238),(857,136355885244595),(860,66524816007216),(861,563012080190840879),(863,3547457),(864,37480131907821365445066780),(865,1441218405574451217),(866,3318091),(867,3318099),(868,222656742391880),(869,224306009833544),(870,26391433527334),(871,13356163207),(873,1504255607157899281),(874,3383631),(875,3481935),(876,3514703),(877,128105185681579),(879,1085466478122492076),(882,133605562704085),(883,549710062648836114465542234251),(884,3449175),(885,3514711),(886,36271058496239748084465688),(889,3416411),(891,3514715),(892,8892371099301170544844),(894,1824024375511933004),(897,56628540211247),(899,647194),(902,950361788171845811),(904,3449191),(905,3481959),(906,7637789816663504404615),(910,1085494518957662409),(911,4132561611054912176177),(912,7627097208897392872371151748735037),(914,16980344949),(915,32989308600346),(918,3416435),(919,3449203),(920,35738087718941),(922,745531),(925,73148498426729119146459270),(926,13577668391508072071215),(927,1441187618846343197),(928,1085498366912733360),(930,1360219038525284390),(931,102816284000428),(932,4362567728),(934,62126769537071),(935,37481165033591828967596120),(936,116011027546259),(937,4243215057748501389391),(938,544997684231733304),(941,1080969473349263407),(973,1135026965348057167),(979,614091105752682590642139422918),(982,8781650092016033931406),(983,14631256220),(985,6288141257870824840332470433357874),(989,238056548728879),(999,9150593984536695742522),(1008,102266795909178),(1014,66527433523256),(1027,1288168044376326235),(1030,9150666047630171045977),(1033,9298167937122211668057),(1043,1753270),(1059,3383583),(1060,68725987016733),(1062,9150621011629736509529),(1063,35737886384145),(1064,292766964282245137),(1066,8191286726563405881489),(1067,9150666050929243381857),(1068,3449209),(1069,3088705),(1070,1008908577555570715),(1071,3383599),(1072,62128917250127),(1074,113643491678320666228826199),(1075,1035947773545725979),(1076,136353803935833),(1077,4464621025927824416824),(1079,68725987041360),(1080,1080963428250927248),(1081,1139531660124684344),(1082,126458199982182),(1084,1117024664621293736),(1086,116562259992721),(1087,3547423),(1088,72846377850447738093035690),(1089,5132066196104392248426311368163496),(1091,12323460989013405073487),(1093,8855301932278463569979),(1095,9150422813657874776121),(1096,4464621021529241034800),(1097,71333523232276441975726225),(1099,16712098005),(1100,11437526296992653131814),(1102,122060220801225),(1103,102815948316811),(1105,2629947),(1109,123709756276893),(1110,33853797224871844402069553),(1113,3514721),(1114,1504324335761489999),(1115,11806956639300933394492),(1116,1085491220153868441),(1118,4543774792309250267780996622565512),(1119,102814874558598),(1121,3579082731499056414746),(1122,707150362641645626),(1123,4612208486017445404701),(1124,3099395317540793450536),(1125,1013431426891784399),(1126,563009333223759931),(1127,76472638732920062094139546),(1128,133605361377478),(1129,3481903),(1130,8818507551366299836550),(1131,139104530211029),(1134,72845898136035275971076235),(1135,127005875388591),(1136,139103053766856),(1137,9150593984536427307062),(1138,3416445),(1139,9150593972441799458873),(1143,1585320401255915597),(1144,224854087524358),(1145,14698602643),(1146,8191340772507981660298),(1148,14899863727),(1150,1139547611231699122),(1151,842273747645841542),(1152,15101190319),(1155,1139547611097473246),(1157,139104933011688),(1158,43985767317530),(1159,842272097640358027),(1160,1504264403250888721),(1162,15101075609),(1163,1040432130981970062),(1166,8855486620552499224744),(1167,138548934615101),(1168,13208413754460270542886),(1169,93696215650149293718151206),(1170,116560246309013),(1171,8781492448984833335435),(1173,74962293218737005958398120),(1174,1035930179346415643),(1176,3481969),(1181,1089973926376145066),(1182,9335052421375286984909),(1184,71939572782774669333356749),(1185,623996742093050392252958212264),(1186,986406530055766216),(1187,19193618461),(1188,4612231007314788229180),(1189,224851805683718),(1190,17833574498879821769162758),(1191,14020088509751603503133),(1192,105561236906039),(1193,136352327213111),(1194,12281339943),(1195,12953428139),(1196,13651153631026661179442),(1197,7379566916581148754054),(1199,623989487837070846992120512666),(1200,626470808192510343313691885772),(1202,132505379938511),(1204,1040451924875927699),(1205,9335052420824927125704),(1206,139102986346675),(1207,16979501149),(1208,990912328974688403),(1209,932341341543014542),(1211,11585073225236054728730),(1212,1103514963975757970),(1213,1139532766214004890),(1214,1103514961828012178),(1215,111234163051846610238963729),(1216,1121528813870252208),(1218,1139547061408899245),(1219,186372858675272),(1220,132506252443855),(1222,1080959577744744497),(1223,1360213543517290543),(1224,1499187),(1225,15101321294),(1226,999917329005011148),(1227,1094495120404332698),(1228,1040449725315760270),(1229,123709890977992),(1231,8855301946026721869968),(1232,114912791191690),(1233,74962293218737005958660296),(1234,118211594543239),(1235,121510196510920),(1236,2039913),(1237,16711557289),(1238,1013431426354913487),(1239,133603213631654),(1241,133605831188693),(1242,139104597319899),(1244,8154384215269987958920),(1245,184174707966032),(1246,27506161805062804009533446),(1247,8191345281055680217292),(1249,8966117539901095977166),(1250,9298244511517265076432),(1251,4362534960),(1252,1094501717474189519),(1253,12953297049),(1254,134702725243050),(1255,2482202),(1256,8781650092566124912779),(1257,1085494518957400233),(1258,1585333595798102089),(1259,483357),(1260,106114214731921),(1261,71939646596776410226499790),(1262,1071953480082743435),(1265,68725987041368),(1266,113259898921038),(1268,1360149213027319825),(1271,16175128798),(1273,130307229204685),(1274,8781690634857772146863),(1276,71939646596776410226475208),(1277,369),(1278,589328980125760083290194509991),(1280,1080992019110232231),(1281,1711504755987808316),(1282,8781618567368733237383),(1283,1693481561117065304),(1284,9298276039463033012434),(1286,517964540790104090),(1287,8191340772507713495179),(1288,15827824379233628250182),(1289,25390246441301327309316143),(1290,123709823836368),(1291,1245239),(1292,109411675832455),(1293,73450545576341419756994760),(1294,1491096),(1295,1013431975841890461),(1296,563016480385097815),(1297,27448238090),(1298,1842040971433844776),(1301,15089729419808250069021),(1302,1288168044376588412),(1303,8892344075504718160017),(1304,132503030800430),(1306,15101321302),(1307,8080610766818475344011),(1309,5132066197918629690224475889057992),(1311,76473745654669071034745008),(1312,4362567736),(1314,53330676514872),(1315,139102986608851),(1317,132504104632492),(1318,3357699280767510208583),(1319,1035947775424593999),(1320,33853797224871843798065196),(1321,183632468238410),(1322,8302025745497937526988),(1323,37783101318056363772248104),(1324,1089987120515678387),(1325,999919520041230363),(1326,616566986126441793166385987784),(1327,14899929171),(1328,1558314196654506013),(1329,14161469587),(1331,931039717331005828323848421448),(1332,139103053611165),(1333,132503232192657),(1336,1085498367919333552),(1338,1139544311555875029),(1340,15503646889),(1342,1753113),(1343,1135039612752363721),(1344,130305953980587),(1345,7464233779847732961745848897241160),(1346,14899929159),(1347,1080987069696835665),(1348,1121527712747946152),(1349,1837521980522823709),(1351,14315218390085811142728),(1352,120409074057373),(1353,127008492937351),(1356,73148203431966121018425546),(1357,68723839295536),(1358,1135026965348057115),(1361,97318457401499),(1363,999920078253408331),(1364,599230082477750452835446833290),(1365,599230082514666463382942105804),(1366,131957033328807),(1367,121510733349021),(1370,1121523315976560841),(1371,16712081639),(1372,16712081609),(1373,1441220604597854264),(1374,1441220604597854256),(1375,139104932823221),(1376,3320756248072293531654),(1377,1504258906229702735),(1378,26),(1383,76171514204273412018962632),(1384,15101255878),(1385,1085498363892015185),(1386,16712097973),(1387,8892393620597372199057),(1388,8855301943827094438029),(1389,8191340771957957787802),(1390,12281315375),(1391,76473745663681218024734920),(1392,16308986039),(1394,14430101639),(1395,16980582613),(1397,113809252556943),(1398,1085497266461343889),(1401,16980582514),(1403,1085494517749383337),(1404,8781582520977380917383),(1405,1008927827197239452),(1406,12953264273),(1407,1842034374364004401),(1411,7707625170669437038695704552898632),(1413,1121529913046393045),(1414,623997044324446744170179715276),(1415,900812295659192457),(1416,133603213394067),(1419,1139543211641471157),(1420,15503941839),(1421,1004408831453962393),(1422,9335169527061635563692),(1423,589329282357264529294382735502),(1424,1504264404458922058),(1426,1094495120404373705),(1427,16980582581),(1428,139104530170037),(1429,132504104632497),(1430,1585329197751697425),(1431,25390246454815972804149254),(1432,1139543211977171151),(1433,1139534415682281617),(1434,1581105),(1435,97318457401482),(1437,1441220608355999797),(1438,14020966716625669070901),(1439,1747432393037717551),(1440,871584747920597225230045929530),(1441,123709890822301),(1442,1441187618846318617),(1443,1819489987075645487),(1444,120409073991837),(1445,1139540460647653546),(1447,990879889489027212),(1449,335),(1450,1121529913046163637),(1453,19193880605),(1454,8707908154457053339695),(1455,71939277558301698171216007),(1456,19193782298),(1457,9335052420824927109274),(1458,1558296054712647739),(1460,9335169526511208620205),(1461,238047489024042),(1462,8966135548799832473746),(1463,130304208887976),(1465,102816082509963),(1466,15503646895),(1467,1135009371148263485),(1469,8781636581217151434894),(1471,11437499272096421175334),(1472,16174817453),(1473,102266461077675),(1474,1139531116678127770),(1475,8744666513181148037259),(1476,1071983720074961031),(1477,68725986951197),(1479,16175055055),(1480,8486511180284925698087),(1482,121510666264714),(1483,563016481593196636),(1484,1859699),(1485,1049465171377447046),(1486,13577312602188029632529),(1487,927843788289327131),(1488,1080966175620202523),(1489,1585329197751697487),(1490,75264524642109965081100456),(1491,14316114619604186660881),(1493,3221610534),(1494,842269347921674374),(1498,100617260753031),(1499,1085464278964977830),(1500,71939609680763667063554182),(1502,68009751991577410062631048),(1503,1139544862183743626),(1506,102815948431406),(1507,4362469423),(1511,1080983769819512859),(1512,1139544862318518449),(1513,98967926169768),(1514,139104933011692),(1515,435806883542358030672054009992),(1517,139104597442732),(1518,4132561616001103659048),(1520,1013432525933666450),(1524,35738087776304),(1525,100609340956698),(1526,76171514204273412018700455),(1527,110511187460231),(1529,8043622682736641327242),(1530,8781487945385206186150),(1533,8855504605810728960144),(1534,1135039612752502985),(1535,1121528814205984944),(1536,74962293209714411527602344),(1537,1085491220154384596),(1538,132505379938449),(1539,118210788966553),(1542,11142914389993918423082),(1544,15503966415),(1545,589326562237272402432670392518),(1546,76171514204273412018725044),(1547,1117015863091470423),(1549,134704335896755),(1550,1080981022584717456),(1554,1071953480082833547),(1557,8781699616766715854990),(1560,15503966383),(1561,8855364996965891448886),(1562,1139547610023600335),(1563,1035937327380496551),(1564,932341891634380939),(1565,73148498426729119549341864),(1567,19193880635),(1568,3506273),(1569,5302206534),(1570,8929305125891811532982),(1571,1089973926376087722),(1576,136903359152307),(1578,16175194158),(1579,56628540203050),(1581,113256610586695),(1582,9335137992516986134739),(1584,136354877808745),(1588,1013430877135913114),(1590,139104395952301),(1592,136347831410803),(1593,614090803816416128957213434024),(1594,842273747646120104),(1595,9150566931049000927325),(1598,9298239982624977158193),(1599,13872496542763753201720),(1600,986403781008244890),(1601,224852074258438),(1602,224851805749258),(1603,8191345281055143190685),(1605,102816619552906),(1606,413),(1607,102816619528360),(1608,842273747176317063),(1609,279803768429039432424491483185),(1611,7379521876186828505222),(1612,16711819465),(1613,1085494517279621265),(1615,127006143865004),(1618,11878801464),(1619,100066028355612),(1620,1013431972486389905),(1621,16712081577),(1622,15973703895),(1623,15973671119),(1625,1585333595798208599),(1626,119857236893723),(1627,155),(1628,122060220260487),(1629,10469466139),(1631,6510313560),(1632,14362787992),(1633,1013431975439507601),(1634,36574323099411523991601192),(1636,117660227665978),(1637,9298280512273448853676),(1638,9150620988537844391975),(1639,1085497266528452713),(1640,16309248215),(1641,1094495120404390089),(1642,1441214007528095791),(1643,102816619528327),(1644,1753240),(1645,1288168046524072060),(1648,12322934004626561294353),(1649,12953395246),(1650,1824026575072108616),(1654,1837537373954220104),(1655,15503646855),(1656,131955757875312),(1657,102816485163155),(1661,309521583996843517607345029160),(1663,71938724056882700748931207),(1665,1085494517279613073),(1666,213858971246598),(1667,123708950970513),(1668,8302034747196278284433),(1669,1013431972687749265),(1670,14698537135),(1671,61151627521332319459810089664795762760),(1672,8966135553199758000274),(1673,15503646766),(1675,16175055023),(1677,71937949280123555516113068),(1678,1071953480082866215),(1679,132504104468526),(1680,1013431976177434769),(1681,26105798666),(1682,9335137999660925690013),(1683,126458199736422),(1684,1013431976714731727),(1685,1013430877135978650),(1686,1013430876665806993),(1688,139104933011676),(1691,8781717634463827353639),(1692,2176950012070290743302),(1693,13209463093723271061542),(1695,68010194907121853201481873),(1696,8892330556458223673479),(1698,76171514204273412018692263),(1699,14315218372491477352488),(1700,16308953269),(1701,1139543212849725616),(1703,1360219033223684134),(1704,8117274542246364061835),(1705,1139547611231699154),(1706,1499175),(1707,1013431976714248337),(1709,123708950913169),(1710,1441218405574606903),(1712,193520556802136),(1713,15973753047),(1714,105565330792512),(1715,138550679928919),(1717,9298276030114096889970),(1718,1491031),(1719,122060623503573),(1720,113261912186958),(1721,53332488609809),(1722,416),(1723,707149264002883720),(1725,100065222516752),(1726,999914574118133849),(1727,9335052420824926757018),(1728,4464634536726975143992),(1729,1558331241366511698),(1731,19646963250823611354791942),(1732,130304678666394),(1733,100617260425262),(1734,9150593930654317731896),(1736,1071953479478657070),(1738,1085491220020158676),(1739,14430101679),(1740,1441187618577784849),(1743,92919001415825),(1744,842267148361449518),(1749,9187564047073665196177),(1753,1139543211104600221),(1757,136343804387383),(1762,8781492448434943303822),(1764,139104933027954),(1766,76473745663672971553325268),(1767,123157516910679),(1771,9335137999663073198253),(1776,27505460707176517778759686),(1779,9150404794861318774800),(1783,136905372369068),(1791,9298140877039728304144),(1793,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f2041cae71a89 0xf3c535809309c6 0x6403b806f0106 0x1b3c64882590096) (w 0x7ec57082950526 0xa401b808f0036 0x33fc00dc66d19de 0xa6001817f0b02)) (q (w 0x152a01bca9b1079 0x4b4074404b86d6 0xc0c263834717de 0x182c217830280df) (w 0xdcc07380839932 0x74014800f13fa 0x64010817b030a 0xdf40f24019852a))) (q (q (w 0x21f4181824306fe 0x7142bc81fb1932 0xbf454440858006 0x23e14a817b0032) (w 0x183c0ab806f08f9 0xf24047830306ba 0x58c5f685dd010a 0x182c60d82811106)) (q (w 0x5ec00c85790526 0x140078295030a 0x66014801b0006 0x1f4c41286bb1055) (w 0x20dc10680368053 0x6466c40378fae 0xc5ca84fe8033 0x138c1e4811909c6)))) (q (q (q (w 0x1be30585dd0232 0x30ea042c0030e29 0xa540bd8293070a 0x1be037808519de) (w 0x8e10280231319 0x3052047c4e309fd 0x30d430585dd0bd2 0x24e1df83c50606)) (q (w 0x12842518b7705d9 0x152c35f8093011e 0x6c677806f06be 0x187c63e408f95ca) (w 0x1d0c30585c91202 0x121404781fb191a 0x128c1af84a116ee 0x13fc572801b00de))) (q (q (w 0x1f44c6409389c6 0x23c04983cd0046 0x2504586402386be 0x8c2bc898906ea) (w 0xe24572801b00de 0x3144149402399de 0x2b9400d406f934a 0x1f4037801880fb)) (q (w 0x25943d340198046 0x1be61b8c068047 0x5fc0db8221176d 0x23e609839a80fb) (w 0x1ec2049c0251665 0x1624466409d80ea 0x47a08aca9b05ae 0x57c4cf41198432))))) (q (q (q (q (w 0x8344488622823f 0x3ee07d8b76825b 0x2a1a097c7510cf5 0x1fa20abc3a7142a) (w 0xaf20bdc76d0432 0x137404041c5835a 0x7544e4896483ab 0x15fc4fa41d58102)) (q (w 0x80612e8d1083cb 0x89657f87330ba9 0x161c2c48cfb0c95 0x946848504847f) (w 0x2d1469c4265896e 0xa3e2568c8684e3 0x188c24383ab0d95 0x22cc477845b197e))) (q (q (w 0x104c36542bd8b46 0x12144dd838c85f7 0xcf6241847d0696 0xd2c37f855108f1) (w 0x3b409e890d108e 0x19ac091433d867a 0xdc6540862a8247 0x140a1b9c57b0d49)) (q (w 0x159a1bcc4e3029e 0x68c5fa437d83a2 0x1344149438582ba 0xe3e21b82d8870f) (w 0x252c22d4393875a 0x115413e88c8877f 0x1fb430081cd066a 0x1ad42a6885905d6)))) (q (q (q (w 0x115465f43c5991a 0xed40ad8ce50d92 0x2cec36182110772 0x122108cc8d0d6a) (w 0x141a0bfc17f0302 0x167444043b9829e 0xab422988728793 0xf86105875687bf)) (q (w 0xf9627086e51805 0x2a6a1f3ccd31335 0xb4450143eb8432 0xf9e1f38080880b) (w 0x107e24384890cfd 0x10b639186ff12fd 0x202a21dc22b17b5 0xb1407681fb064a))) (q (q (w 0x88c0b1843b0502 0x9406b859e8503 0x7d40f9828106ee 0x58c21d89cd03ee) (w 0x7ec405822b0446 0x6dc62341f385e2 0x7ce0fd83f503e6 0x7d60fd8957188d)) (q (w 0xbc2111c1fb1439 0xa060ae862b17f6 0x20a21bbc9150445 0x208a1fac773099a) (w 0x1bfc1fa843b9966 0x3b4242813d108e 0x784163862b17aa 0x52c1788b8103b2)))))) (q (q (q (q (q (w 0xddc0fa880b05e6 0x208c26d8d8087eb 0x2f5424285c91076 0x8bc0f082810c4e) (w 0x7ec40582f11702 0x7d41fa837703e6 0x178c130840a83eb 0x9860fd87c2845f)) (q (w 0x7cc1798b1b0c65 0x380c07342818662 0x9040d289cb17b6 0x52c17881f30586) (w 0x2a8c19881f505e6 0x2d2a0d2c2f103e6 0x165c0b18747057e 0xbc414081a5046e))) (q (q (w 0x10b20d2c1f303ea 0x1f143df89e910be 0x1ec40fd8d7b01ae 0x90616381ad040a) (w 0x15c0018afb12b5 0x1344117827f166e 0xb1412082371656 0x52c58d81a5058e)) (q (w 0x272c17882f3029e 0x202c0f981f50662 0x6965e8863280af 0x2020f9c915142d) (w 0x34aa0fac8d10f4e 0x171c41c422f8942 0x9061dc8cc0846f 0x10fa140ca1b1071)))) (q (q (q (w 0x15e3188057025e 0x4be41b89e90ed9 0xb82127c24f056d 0x1ec215fc6790d5e) (w 0xa9441c42e19202 0x1fac4458748854b 0x295c2fc43318fb2 0xba617482a90556)) (q (w 0xdde3188dc5191d 0x137c3d182451031 0xfd62f4860a8773 0xe9c27088870889) (w 0x168c36c8d750de6 0x102e01284e309be 0x18c40ff81db0275 0x23604680ea83b7))) (q (q (w 0x1f7a075c1db02c5 0x1ec444387630096 0x102c05f808d01d6 0x144c52e85a30db2) (w 0xe9c27086311072 0x32ac1fa82ff09f2 0x13f417b84e3183a 0x183a046c89709be)) (q (w 0x138c60e808d0b42 0x2db4290818c811b 0x80a075c4df0986 0x4ac2dd81831712) (w 0x4dc5f080eb0586 0x2f4c2f883b9169e 0x18c4121811f048e 0x156c27e84f9004a))))) (q (q (q (q (w 0xd0c1f1837f034e 0xf5c305891509c6 0x792075c60f011a 0xc9c46f85f10b76) (w 0x182c6778243023e 0xd0c2ad80eb03f6 0x138c1eb860f034e 0x3ae04684e1004a)) (q (w 0xd0c27e8cef192d 0x47c083855a823f 0xf5c307834309fa 0x35c081411f811a) (w 0x13f407582f713f6 0x202c30783d70a62 0x138c04684e1023e 0x3ae5a982d8811b))) (q (q (w 0x942f8842f01c9 0xf4a081c60b09fa 0x23430581030bd2 0x182c2ee83d28207) (w 0x4d2046c103011a 0x20c27e84f9196e 0x353a041c3b907a2 0x1faa081c54b0d26)) (q (w 0x323439181030e7a 0x59450081810f62 0x14c464c83a7052a 0x3302041c0830c1e) (w 0xbcc041808d09c2 0x19c1f1408389fa 0xfac3e8406780d6 0x207c3b3881b00d7)))) (q (q (q (w 0x137c01281870fc6 0x23627e82f307ae 0x2e9a081c79b1005 0x323435a80d51a0a) (w 0xb443838101103a 0x47e0fd87e91016 0x41c0718b0f052d 0x92417f84fd017e)) (q (w 0x32c3ab82d10d3a 0x202c3b087670202 0x2340fd8103023e 0x137c27080250106) (w 0x9143ac410789c6 0x40c08f8767020e 0x137c01284e10106 0x1cd43fa410389c6))) (q (q (w 0x40e27184df0206 0x1b6416c8a4d0719 0x1f343e881078b46 0x202c1d384e30206) (w 0x23420984df09c2 0xc9406b81e2811b 0x137c270880b09c6 0xd14071408d811a)) (q (w 0x1b32033c13b00ce 0x1ec44c681ad02ca 0x38e5da82c3052e 0x2407182490621) (w 0x13e427180670172 0x23444f831309fa 0x4d405a841080cf 0x19a071c0bf0862))))))) (q (q (q (q (q (q (w 0x13e407183d718e2 0x138426f883909fa 0x9404181610bda 0x38e46387a280cf) (w 0x1ea463b80f505e9 0x137c03380e30b96 0x19e41c83ef0106 0x138426f8c9f149d)) (q (w 0x264c189808d074e 0x19e012883d00ce 0x20e1898ae10119 0x20c26f80671031) (w 0x7ec3f484e11016 0x202c06587890626 0x318441b406789c2 0x23618280ea8107))) (q (q (w 0x264c1e98413020d 0x206451a83a700ce 0xa64114406789be 0x11ea071c19704a2) (w 0x40e1ab84e7155e 0x11741fd896f197d 0x47e2008838820f 0x20e2095c5ad04dd)) (q (w 0x170441c413584ba 0x60e2e288388277 0x9b20d3c5ad0be1 0x16b420741db8b5a) (w 0x7961fe883883c7 0x20e2101c5ad0819 0x177441c42438b7a 0x9761338838848f)))) (q (q (q (w 0x25e2133c9971071 0x282441c426d8b5a 0xa5e4d7883884df 0x20e217bc8d71071) (w 0x26cc41c432594ea 0xd0e5858838864f 0x2aaa1a2c8d11071 0x16b454c437f8b5a)) (q (w 0xf8e56a883887a3 0x1cea1facb251071 0x16b456743fb8b5a 0x10065aa883887fb) (w 0x20e2205cb111071 0x334441c440d91fa 0x10462d68984881f 0x20e2216c5ad1639))) (q (q (w 0x34c441c442f9216 0x11162d68d44887b 0x1ac2225c8971071 0x16b4264444f8b5a) (w 0x2ce059883888a7 0x20e2040c0811071 0x42441c44579386 0x11762d684d68213)) (q (w 0x2582236c5ad1551 0x16b449d44778b5a 0x10262d6840888f7 0x20e2243cdcd1071) (w 0x2b7c41c448f9aa6 0x12e62d6897c895f 0x20e225ec5ad1889 0x352441c446f88de))))) (q (q (q (q (w 0x13262d68c468987 0x20e2064c5ad0191 0x5c41c44cb9652 0x8e611c8838802f) (w 0x20e20eac1d51071 0x21c41c40fb81f6 0xdbe1b78838810f 0x20e2100c2011071)) (q (w 0x16b452c403f807e 0xf961f28838899b 0x20e21f3c3e71071 0xc046ab41f583ea) (w 0xc4e18985028603 0x1f92268c88b0fb1 0xb5c41140298052 0x135e2058bac89a7))) (q (q (w 0x290226dc5cb0c01 0x1d243f4429f853e 0x2054226881c89bb 0x13e61db8c9289eb) (w 0x1f643e988610f99 0x13f607f813c89f7 0x32fc197841f0c6a 0x19d406780d50c46)) (q (w 0x2fc69645018b46 0x342a01ac0351686 0x1b5445a4505828e 0x146630a82d68a27) (w 0x111c1768d991455 0x11343d487ef0ee6 0x147e6468cbf0d6a 0x3602290c2d71051)))) (q (q (q (w 0x172441d882312a2 0x12142b682310c4e 0x333c28e42318942 0x15342778711074e) (w 0x1ec40b58485061e 0x23842b68a710af6 0x20ec41187fb105a 0x8c453885790aee)) (q (w 0x2384250856d1016 0x36ec1754231881e 0x13be2a586bf0fd2 0xb4c2b682310c55) (w 0x1c0c3d842318ada 0x2382293c2050442 0xf6c56b452d9572 0x15b4296862a87b7))) (q (q (w 0x2e92118c2310822 0x14d60ae8bff0442 0x14e66368ab914d1 0x104229acb990a69) (w 0xc540fa453d8a72 0x1df4405800f0102 0xb5c0838cb3074e 0x1bfc04387e51b66)) (q (w 0x18ac24284b7191a 0x2da4118856d0a7a 0x11a441141078a72 0x329429885ab074e) (w 0x1bfc08382a10c02 0x12142a68c8d10b2 0x189c2e4862b096e 0x20418341078ada)))))) (q (q (q (q (q (w 0x8cc57683db1002 0x14e4083883a83eb 0x9c1d38520820f 0x12dc24280871b66) (w 0x1f92183c56d0c56 0xe9c10286b905ae 0x36cc2bb802714e2 0x21c29c8107060e)) (q (w 0x14f431584b7090a 0x1f92043cb810ada 0x30e2083c9c70a3e 0x149c6a541b98372) (w 0x28ec21f43078ada 0x202c3668b5d0a9e 0x18c4264833b035a 0x5ac2628389060e))) (q (q (w 0x12142e485e50f62 0x2064315862708e2 0x8c42b682850fae 0x10444168b810fd2) (w 0x25dc07b8818860f 0xc1c2a5864f059e 0x1e8c5c087e90462 0x15b429a40f7810e)) (q (w 0x180442d82ea860f 0x3dc18384108677 0xa8419d40f7850a 0x2bcc5c084ee860f) (w 0x213c3b9433b81ee 0x1c443f7883303ea 0x32943f441f58a9a 0x7d430085310b56)))) (q (q (q (w 0x1724118854d10b2 0x12cc0138b690f62 0x18ac313842b07ae 0x2e0407b856d05a6) (w 0x7bc07a89ce83eb 0xb9c232881d199a 0xafa07ac2850542 0x1f8c3f787350546)) (q (w 0x1ec40fa827701ea 0x12cc1eb802716d2 0x21c11881c70c26 0x10ac07b82d31702) (w 0x15b419d862b0c4e 0xb4c5c08952804f 0x202a07ac0f70ada 0x75624281d51b1a))) (q (q (w 0xf0404081071015 0x81411980f503aa 0x12fc1b0837b1802 0x1724215802715f6) (w 0x18ac31382d3090a 0x8c40438b8101ee 0x9e0ae81c70ada 0x1062043c1710519)) (q (w 0x2ae452e40f5859a 0x41e1a5838a81ef 0x1220b8c3a70b19 0x13e416b41c7810a) (w 0x7d6107870283ab 0x83e039887d0739 0x802118c8571045 0x29e463942018a22))))) (q (q (q (q (w 0x4ce09f81328467 0x211215fc98d05d9 0x7d43b642d39026 0xde44d6850685db) (w 0xf1c0c5433b829e 0x2e441dd82568317 0x87c44943798982 0x35c13087e8843f)) (q (w 0x1214596870906d6 0x120c08f847f1016 0xa2e14589c684c3 0xe2e25b80250a05) (w 0x321212ec25d0011 0xf4c50a40c5818a 0xf4e00b84ea878f 0x271a1edcb610ff1))) (q (q (w 0x128c28444118432 0x81c1048646897f 0xfe46b7847c8983 0x13264b681da898b) (w 0x13be2bc83cf1409 0x183c28485551685 0xe5c23345098772 0x102a0bcc63102f2)) (q (w 0x309457c80090166 0x18c430781a3070a 0x26ac1e981790a22 0xfac3e940b3801e) (w 0x1f943b4882b104a 0xee40a1850882f3 0x3362059c0b300ce 0x9a200bc0b3002e)))) (q (q (q (w 0x8ea059c54b0d7e 0x14aa0d1cc8d0d6a 0x2f1a11dc7fd0956 0x1046914385841a) (w 0x2cfc0f88397958a 0x87414686b904ea 0xe143e282571082 0x1744469854d0c92)) (q (w 0x4f21f5c2e50346 0x2cfc69181f10082 0x234c33a87b304ea 0x168c0d186b90c92) (w 0x79c12b854d0ba2 0x95e17288410f8a 0x372421e851108dd 0xb96579865084eb))) (q (q (w 0x114422489bd09a9 0x58c1108dd68817 0x11266558631164e 0x114616780f317d5) (w 0xeac27e8d23083d 0x168c3118cbf0cea 0x1e944eb87d8883f 0xc0626f830088cf)) (q (w 0x287a237c47316f5 0x12c3d844738286 0xd3e271834e89ab 0x241a284c4e31a51) (w 0x137c140451f804a 0x131627284c48503 0x14863f484390e99 0x119c1498c1b0c52)))))))) (q (q (q (q (q (q (q (w 0x7ec08584750cc6 0x139c08f86370f62 0x15e44b283a088eb 0xd5c273804d08ea) (w 0x82c398447583ca 0x1ec43eb87a30eda 0xc5c08b85278fd2 0x144246866303f6)) (q (w 0x1ec273848303ca 0x14d61ab857916f6 0x14e63e589d70f2d 0x4f229ec04b0eb1) (w 0x19d435f86930566 0x27122a1c5a30a96 0x14d45cd8527095a 0x25940288b7b00f6))) (q (q (w 0x7ec001848d0af2 0x120c0f282670cc6 0x146273835708fe 0x16451b8b830131) (w 0x21f4107805d0682 0x215a04cc35700e6 0xa4c60d81790c16 0x7ec0288b7b0afa)) (q (w 0x79404c847f095a 0x139c33183570906 0x150c1dd875e8a6b 0x7ec2a582d700da) (w 0x26343d888230cc6 0x198c04c853500f6 0x7941af8051090a 0x139c1ab847f0906)))) (q (q (q (w 0x26603d852680db 0x189a293c66303f6 0xa4c60d8bdb170e 0xd5c27384830cc6) (w 0x1cc293453580a2 0xbf403684c70a6a 0xd5c23f848303ca 0x984411406d89ce)) (q (w 0xd5c03988370eda 0xe72130c7b109ce 0x1b9c1308b7b11aa 0x99c001806d15b6) (w 0x1b6273835700a2 0x1ec46ad874d19e1 0x99c5bd85810316 0x128c07d899b00a2))) (q (q (w 0x11fc03684a106be 0x262028c4e706ae 0x1b4251805100e6 0x198c0fd835708fe) (w 0x1a743eb405189ce 0x3b40fd84a10872 0x198c003810b0226 0x15f428882370492)) (q (w 0x13427383570f5a 0x8c2036c05108ea 0x144403684c7091e 0xbfc3d685790afa) (w 0x44c026835705fa 0x14423a80070216 0x210a036c4e70cc6 0x1d0c30f87f119aa))))) (q (q (q (q (w 0x1f5c15c86a70d6a 0x4ec11b85c90492 0x28dc28885790f62 0x11c076837b13a2) (w 0x10e40038113090a 0x11d41ab806d12d6 0x42c273866303f6 0x1444193404780a2)) (q (w 0x44c03680470606 0x14423a80070216 0x1f92023c4e70cc6 0x22cc35a8469116e) (w 0x1f5c15c86ab0d4e 0x266c24280ed106e 0xe9c0fd896b0872 0xc0c21581830492))) (q (q (w 0x11c2be83a106f6 0x44c0368357009a 0x139c33180070216 0x1fa204cc05108ea) (w 0x264246876d10a2 0x10e402389170f62 0x13423a806d12d6 0x14407680530216)) (q (w 0x7ec1ab84e70cc6 0x277410284dc808f 0x119a028c1fb0b02 0x1443d8802d0e9a) (w 0x1461af81fb0872 0xcc40fd874d0a71 0x1cc03d87b10eb6 0x1b60fd8439005a)))) (q (q (q (w 0x1c9a04cc1fb0a41 0x6b43d187d701e6 0x25cc56c8c3881f7 0x7ec1ab80fb00b2) (w 0x1ec404c883681f7 0x7ec21c802d01f6 0xb5a04cc05100da 0xf34014874d039e)) (q (w 0x15f41d08837074e 0x7ec21c835709ce 0x1b401687b10132 0x1c27380c88053) (w 0xc1fd40fb86ae 0xa409dc047000e 0x60e1fc843e8053 0xc0c02384e701f6))) (q (q (w 0xa42c088550f5a 0x139c028806d0132 0x215c0bc402986ae 0xfe4284887d07fa) (w 0x2abc14a818101f6 0x16043d683a10206 0x7ec1ab84e700f6 0xa4085802d008e)) (q (w 0xe6c43c852880a3 0x1b62be8317156a 0x20ea04cc0730e89 0x1ec43ad87e91122) (w 0x4cc60b40fb874e 0x107430380fb0a0a 0xe941d083050a46 0xa5421481650132)))))) (q (q (q (q (q (w 0x2abc1f4820304da 0x1bac349806d0206 0x29e441b85a30a96 0x1c273880b1732) (w 0x42c02381fb06ae 0x14409d857d0f62 0x4ec18f802d0052 0x13543b4402980a2)) (q (w 0x6ec66588570fca 0x8c2028c1fb058e 0x144107831508ba 0xfe4016831f0526) (w 0xd5c23f8a0f093e 0xa422984e70222 0x16045bd402d808e 0xa4088802d00f6))) (q (q (w 0x233c221402986ae 0x139c2298111170a 0x4ea016c029008e 0x1c27380c9063e) (w 0x146016804706ae 0x1c001899907f5 0x134016804706ae 0x291c1e8406d80a2)) (q (w 0x11c036802908f2 0xfea036c35709ce 0x1b447087ad0afa 0xc2738051009a) (w 0xa40238357000e 0xa627388f9005a 0x1d2417582191bcd 0x209a016c54b0d7e)))) (q (q (q (w 0xd5c273847f093e 0xa46b640478052 0x1efc596875c809b 0xbb441040518f8a) (w 0x22cc02887b1165a 0x13543f5406d8b46 0x11fc242876d00da 0x139c026880b1332)) (q (w 0x3434023802906ae 0x1f5c0cf883a809b 0x1b641e87c30fd2 0x15e45bd40fb8d7e) (w 0x1f5a026c357009a 0x233c08b876d001a 0x134c1d3839d062a 0x3242128d0d0f62))) (q (q (w 0x11fc2428483000e 0xd5c5bd857909ce 0x6b409787b0801b 0x152c349800d058e) (w 0xd5c5bd85791a1a 0x22cc06b8050801b 0x3408f880b0b46 0x2dec23f84850af2)) (q (w 0xd5c27384830052 0x232c24f8240801b 0xd5c273847f001a 0x3202006c04d0052) (w 0x139c23f404d86ae 0x68c3f4405186ae 0x26e401d814b0872 0x6fc0ae81d90136))))) (q (q (q (q (w 0x257c22e838300b2 0x2abc470857d15b6 0xc273805108de 0x12343d8802906ae) (w 0xee0268d0d001a 0xd5c273899b08fd 0x95c48f874c809b 0x1f0c62b884c80a3)) (q (w 0x1443f48afd0bf6 0x117424282c7035a 0x11fc08b899911c2 0x139c026803b08a6) (w 0x12343d8802906ae 0x32201dcd0d001a 0xec17f820f062a 0x341ab800709ce))) (q (q (w 0x341c077895e800f 0xcac1a082fd10fa 0x2dec2be82670006 0x139c24181e5041e) (w 0xee1ab800d000e 0x3302026c13f1981 0xec02684c707b2 0xcac17e847f0052)) (q (w 0x2dec2be82670006 0x139c24181e5041e 0xee1ab800d000e 0x35c37588e30839) (w 0xc1440583e90b46 0x11fc25082670906 0x83c5cd803b085e 0x2dec241857d03ca)))) (q (q (q (w 0x139c006800704ce 0x1e01483570006 0x134a006c3990885 0x1214006839b074e) (w 0x1c023835708fe 0xde404c403b89ce 0x11c003807309a6 0x34343d8854b0d26)) (q (w 0x8143a040478052 0x11c2a58693131e 0x3401d83150606 0x139c23f8485063e) (w 0x1c68687b10052 0x139c24183f906ae 0x32dc014882706ae 0x362078826800f))) (q (q (w 0x271c1d5827d1159 0x37c21187ed148a 0xee08f847c8053 0x1502023cdab0ee9) (w 0x1d24391819d0596 0x136646868f138e 0x1f9c3f58ce10ec1 0x16616881ae80a3)) (q (w 0x18ec1dc814301d1 0x1ce67782950cda 0x9ac04cc0cb0ef5 0x1384405807309be) (w 0x1b3c5cc852e80e7 0x61414b8631030a 0x8140f740ef80e6 0x2fca081c54b0d26))))))) (q (q (q (q (q (q (w 0x137c0028003177a 0xf0a085c07300ce 0xa54001863b003a 0x2cdc0ee85a7181a) (w 0x19c31881fb035a 0x335c2a5869303ce 0x45e001807301de 0x14c428e8c5b1015)) (q (w 0x2eac085875b0b52 0x59431d801d0206 0x1c4c4168117052a 0x18c40fd81e70ba2) (w 0x3bc27084e300ce 0x1ec40018c8a803b 0xdca00ec073003a 0x10415c407380ea))) (q (q (w 0x2e425d4075856e 0x2e609f80e501d2 0x310a077c2890d39 0x145c2d94103861e) (w 0x93414c828d010e 0x25dc4518d5c8217 0x29140918748822f 0x48e6208cbf05ae)) (q (w 0x21ca097ca69162d 0x31415e4133890a 0x3162d1867509fa 0xea41c6836505ad) (w 0x4c209dc5a30db2 0x344a062c121018a 0x7143eb4131968e 0x4fc1bb81ff0062)))) (q (q (q (w 0x39c01c808b0122 0x78c17f842901ca 0xe6336863114c6 0x9fc004890f0255) (w 0xbfc2ca80af124a 0x92401c84410652 0x13a41e982930cda 0x624270800f09ca)) (q (w 0x1f8c08087ca8073 0x152c32780388117 0x3143c440398496 0x6441e240398072) (w 0x16a41248531051a 0xa8435c8205058a 0x2461d3854b0d42 0xe3406980cd165d))) (q (q (w 0x168c36c841b0276 0x68409082d70c46 0x168c36c86230242 0x1f0c2d18675027a) (w 0x122c5cb40af8072 0x57601c87c28257 0x1f64692812b1079 0x11ec39a84b10fb6)) (q (w 0x18c40b081dd03c2 0x5862b085a30cea 0x20dc36f8af702c5 0x42a0bcc3a7001e) (w 0xf1466286950d0a 0x1ae40e686970436 0x27643f5821d1aba 0x21045438163031e))))) (q (q (q (q (w 0x323435a800f03ce 0x1534397854b0d42 0x1ea404887968217 0x1c40048d770f2a) (w 0x89c2d481a913b2 0x3b43b683a70c62 0x13c1228735027a 0x89c2d48c2b1102)) (q (w 0xebc1d483a70c62 0x42c0b185a30cea 0xea41d5800f02f2 0x13e1d68161075e) (w 0x11040f180b101cd 0x138427284e907a6 0x157419f834705fe 0x4ac3ed407182be))) (q (q (w 0x19d40978735100e 0x16a40388d030ac2 0x2bc02783a70c62 0x3c116815d0b46) (w 0x48406280390f12 0x138427484e507a6 0x33ca048c4e50f5e 0x168c33a813d01da)) (q (w 0x41404889270012 0x18c411685a900e2 0x57402783a7001e 0xe40628789015e) (w 0x139427083d30242 0x2bc1d7876d09d2 0xf54057404f8242 0x1e92027c04f0242)))) (q (q (q (w 0x2a3c20f407196b6 0x168c33a84fd1a46 0xeac1d688410123 0x8ac0e040b18752) (w 0x2c42d38205045a 0x1e240078631009e 0x2bc1d783a7018a 0x13e270815d0242)) (q (w 0x4f430584610ebd 0x1d846ff8775080a 0x8b4115844902c6 0xebc1d3800f0442) (w 0x19d46468743015e 0x1e240278cab0b46 0x13942708121018a 0x20f432886668163))) (q (q (w 0x2dbc593860b0b92 0x16a44c085610792 0x18c465580b10b4e 0x13c05783a7001e) (w 0x138406280390f12 0x2dcc05c403989ca 0x1c456280ed179e 0x1e240078039150e)) (q (w 0x48405783ad018a 0x139427485a30cea 0x208c272881909c2 0xe54657403989c2) (w 0x141c28183e70676 0xb7c33e404f8072 0x2be01c8cb880e3 0x10fa058c51104dd)))))) (q (q (q (q (q (w 0x2d40f140b98072 0x31601c8442816b 0x3143078aad0529 0x6c407e82ba81cf) (w 0x159414d8600820b 0x2a0c2c6851919da 0x20b441d808308b2 0x1e8a085c41b106e)) (q (w 0x105453081219396 0xcd41b486f70dda 0x278c43785a30cce 0x103c40c82e501ba) (w 0x17d42198af3107a 0xbd2095c60b0b92 0x1fa0aec03914be 0x52c43888370b02))) (q (q (w 0xbcc0d382050b32 0xda4376841305e2 0x21245c5894f066a 0x14c42e480dd107a) (w 0x1fe64687430e46 0x2c9c17886db08f5 0x272c3d1863300fe 0x17d401c843303f6)) (q (w 0x1fe095860f0c16 0x94406eca5f0621 0x1724095807f0fae 0xe40fd87c30c16) (w 0x1f5c4a3812080ff 0x1802090c54b10fe 0x197452b853b0546 0x253c24c845908aa)))) (q (q (q (w 0x1cdc2e588491716 0x110a095cc8d0e86 0x2efc00482831432 0xb1402b8053021e) (w 0x4ac41e86330586 0x7ec3e18249049a 0x48403f883b0072 0x37202bc9cb0f46)) (q (w 0xb140298bbf0b92 0x14e01c86330586 0x37601c86b3087d 0xe0425e81a505e1) (w 0x14c06e86270c52 0x4aa029c03903f6 0x14c41e849900e2 0x4844e587a300ae))) (q (q (w 0x1fc41d81fb0f86 0x15e57e876c80a7 0x1c665f840f0ca1 0x132c52540dd80a6) (w 0x3740138cbf090a 0x37602981fb0f86 0x7c409d83970cfd 0x1fec0b5854b0d26)) (q (w 0x1f0c68b8b8f0f62 0x1164416803903f6 0x1fc41d80dd08aa 0x1f0c0fa805681bb) (w 0x374416883703f6 0xeb40858ba280af 0x19fc340850f002a 0x1c42e9845908aa))))) (q (q (q (q (w 0x20ec21987c3107a 0x1c8c37f8083106e 0x15343888c8d0e6e 0x343c3fd4015905a) (w 0x1d3c6cb845908aa 0x1bfc39180150c26 0x20dc41d81fb191a 0x14c02b87b1105a)) (q (w 0x24200ac07f01ba 0x15e64686ff11de 0x242029c053081d 0xeb422c82d70912) (w 0x1c641b87fb10c2 0x27bc02988191822 0xe403f883b002a 0x1f0c02d81fb0f86))) (q (q (w 0x14e111801583f6 0x1fe3118ad30fd9 0x17242e586291079 0x145c2864091890a) (w 0x122417180ab16fe 0x1b1c364870f1516 0x16d2055c15b0c8e 0x1a8c055824d14be)) (q (w 0x1cdc04886010332 0x1a846ba872d191a 0x1fa422a84590a96 0x1134405803900a6) (w 0x248c29b4091839a 0xea43d8882d02d6 0x16a43fd857b0aee 0x14c42c58837073e)))) (q (q (q (w 0x81402987e90c02 0x269c21f40ab874e 0x20b4314856b0e3a 0x22642d7851b0c4e) (w 0x1c442a586a11732 0xe402987e90a9a 0x17dc2e4844d1016 0x20b206ec5cb107a)) (q (w 0x1a5c3fd816b063e 0x6441e283b50752 0x173c0ea883701ba 0x24416b80ab0bee) (w 0x9a44058a41039a 0x14c22684550fd2 0x323439b86b5050a 0x2462fa854b0d42))) (q (q (w 0x1a32055c0391015 0x4045b282d10dee 0x1f603e87b081bb 0x1f8a085c0cb0155) (w 0xa7a090c08b141a 0x4cc65f412b85a2 0x52e256879e8267 0x58662085011421)) (q (w 0xa7a085c10b0f11 0x5f430441798d46 0xeac4c383f6830b 0x1ba436b85d70922) (w 0x15342e88cbf0c46 0x14e02988228313 0xfc409e80430205 0x1b5c2eb83ab0066))))))))) (q (q (q (q (q (q (q (q (w 0x188c06a887f0dd2 0x152c2a685d1197e 0x70c085418b861e 0x66642e8814831f) (w 0x63e01c818f104d 0x87a071c2e701c5 0xe4434419d9b12 0x6961d68ac28347)) (q (w 0x1daa0d3c03909d5 0xebc09387a100aa 0x1f54086816308a2 0x3c01c87e70ff2) (w 0x11340c540558216 0x1fec01c880b1076 0x42c00781d300aa 0x63c0d38c8d0dfe))) (q (q (w 0x1c440c2829480ab 0x58c4168c5b0a9a 0x3c0e9880b00aa 0x1560c780390216) (w 0x1472086c18f1059 0x18c41878ac315a6 0x1fec0c2c221024f 0x15414a8165021a)) (q (w 0x1b64405810b001e 0xe42a687110b46 0x35432240559046 0x20f42428386834f) (w 0xfbc2268a211186 0x194406e41a98202 0xdd406ec819107a 0x20641f781a91076)))) (q (q (q (w 0xe440587e90fae 0xe24085800f03a6 0x2da20d4c05509ce 0x1fa41f780dd06ea) (w 0x3c0d487d71032 0xe4405818f0216 0x208c02a84e70712 0x42c0b6800e80ab)) (q (w 0x154085800f08e2 0x37601c882680ab 0x62c3dc405580aa 0x218441741a981ae) (w 0x62c3fd41af8ff2 0xe4c40041b1835e 0x11342d186d9101a 0x59462d851c8377))) (q (q (w 0x6ec30782950a62 0x1fe41c981ae8377 0x5f20d7c5a30db2 0x5f614a860f086e) (w 0x153438880390375 0x2ac41b81af0362 0x21a202ac18f00aa 0x20b42a6871102fa)) (q (w 0x5f60c780391016 0x5f427381611031 0x208c01c80551016 0x1d9a02ac039104e) (w 0x462035c81f00d6 0x64c3f441198762 0x5862a587b10eb6 0x361a0becd89193d))))) (q (q (q (q (w 0x2a7404580d51676 0x169c0be880b1076 0x7bc0f882050082 0x18c456280ed0146) (w 0x323435a87b10072 0x5940c0854b0d26 0xe43188bb901ee 0x137c271802500ce)) (q (w 0x19e5cc8055003a 0x1fa440c80590fad 0x16626f8025107a 0x34740c2408b80aa) (w 0x22c0b681b70442 0x1b6441686310156 0x19c2a687110b46 0x2ac6aa812681ef))) (q (q (w 0x3dc3d887bb040a 0x153436c87111326 0x19c41685a30a96 0x6540f7406780aa) (w 0x6043d8854b0d26 0xe43188bb902ca 0x19c5cc801d09c6 0x22fc0ce40ab80aa)) (q (w 0xfbc530876d0f46 0xe4405801d1032 0x338437b816d09be 0x20f42d186d9106e) (w 0x19c4c9882d1016 0x15401280390156 0xe143f4401d8116 0x19c41b801d0f62)))) (q (q (q (w 0x2a6c0718aba803b 0x35d43548c8d0d6a 0xe400e8826804b 0x1564e5810a803b) (w 0x19e08580151045 0x245400e408b803a 0xa4200ec08b0216 0x22e00e8181026a)) (q (w 0x7401c825b0401 0x6e412e8d6a8157 0x2da41108511010a 0x38e00e81d302c6) (w 0x3de22684810e9d 0x6e4093c25d0525 0x1ec09341358442 0x740b18085031a))) (q (q (w 0x42c00781810116 0x278c3a7407b94f2 0x1f543ed87cf106e 0xe400e87d30fa2) (w 0x3c07187350117 0x13e417441278216 0x9ec2108619076e 0x37c659874f0eaa)) (q (w 0x207427a881b10ca 0x1cdc0938815102e 0x239435a86ff0e46 0xe44058d75191a) (w 0xf4c03d80ab01c6 0x49e085800f003a 0x1f9c3f780f70fd5 0x22c09387e50fc6)))))) (q (q (q (q (q (w 0x42c00780ab01c6 0xf4c03d80391016 0x4d4007408b803a 0x5c0b180190216) (w 0x45200bc01d07c6 0x206c13a881f0ca2 0x1f5c00b8187102a 0x741e9807b0116)) (q (w 0x1d3c3e340178182 0x5c06e40198f82 0x5600a810a802f 0x198a00bc067002d) (w 0x19e01c8827003a 0x3ec2a54017802e 0x10dc16c880080f7 0x168c31180df0db2))) (q (q (w 0x2e8c65988008117 0x2da40c4883c8157 0x1dcc0b1830f089a 0x3c00e83af0ed6) (w 0x22c54384630216 0x2a6a071c01709ce 0x58c5b4883d0422 0x1f7c3e688010ec6)) (q (w 0x3c0458a8701c6 0x5c273880b0216 0x74c261818f0072 0x22e085800f003a) (w 0x346c4958d370309 0xe44058631045a 0x62422886c081c7 0xea40a287d9082e)))) (q (q (q (w 0x32fc430803313aa 0x38c0d1809f0c46 0x1b644058463061e 0x1c442d188b30dd6) (w 0xe400b84e70a9a 0x74c00e84c3021a 0x22c085800f031e 0x208c00b84e70ff6)) (q (w 0x26a428e400f81ba 0x434187829502ca 0x153438880391016 0x5c27387fb001e) (w 0x21a007c06701ba 0x1b641c740178bb2 0x208c00a800e803b 0x5606e8059001f))) (q (q (w 0x5402a80bb001d 0x564f7800f80ce 0x1734165830702e5 0x1b2c59f86870a7e) (w 0x191431a86390e36 0xe42008c2090022 0x1b1432183510026 0x440f882b50b6e)) (q (w 0x275402b87c28023 0xe62d188b31076 0x58a02ac00f1a2d 0x117c5284057825e) (w 0x271c27b860105b6 0x1cdc3bd888f1482 0x1663ed85cb191a 0x1d7a033c093142d))))) (q (q (q (q (w 0x3c04740878126 0x23e0a382648117 0x27e10c83bb09e1 0x1f4a05dc31f0f9d) (w 0x2ec3ed81fd10d6 0x1efc471886a8177 0x35cc52d86d281bb 0x1f343e9875f158a)) (q (w 0x38e00785a30db2 0x1b6407e80f90021 0x8242a586930b46 0x275409d8ac5040e) (w 0xea424a84688023 0x3ee22d81ec81ef 0x42e07b82a70c8e 0x1e5421c84990cf9))) (q (q (w 0x44401410d8fba 0x159a008cc8d0dfe 0x2cec33e861d092a 0x81c00882d10b96) (w 0x1a4c35f82b30412 0x4664687430a96 0x2cec33e8bdd0c39 0x81c41582d10b96)) (q (w 0x1afc15980110412 0x32343a1854b0d26 0x49e47987ce8023 0x3c2d186d91169) (w 0x35d43968010826b 0xeb40964011958a 0xb2c10b8016825b 0x34146a34017859a)))) (q (q (q (w 0x35410482070052 0x21842268ac50a86 0x22e44f24029889a 0x1d8c10587310f32) (w 0x9e20a2c00f07ba 0xb3c0168a411aae 0xb600787930f8a 0x276c2d482050a85)) (q (w 0x23843d8871d0a8a 0x3c2bb8b991a2e 0x20ec33e8a2c82cb 0x5b621c85a30cea) (w 0x121415787d702ca 0x1f4c23587d882cb 0x2e8c3cf41738f9a 0x5f656280f31742))) (q (q (w 0x1e645cf80890245 0x323437f817d0fee 0x48e242816502e6 0x323437f843b1075) (w 0x5965cc871d1016 0x21020bec31b0189 0x202c4118cb30156 0x59464686ff02fa)) (q (w 0x12141578123155e 0x320c17d83028157 0xe4410280131936 0x11fc1a5813b0326) (w 0x3b407187b113aa 0x12a468b86d91166 0x152c0868c41158a 0x1f343ed87d30f2a))))))) (q (q (q (q (q (q (w 0x38e00780ab055e 0x26fc52386f906fd 0x3c5cc82af0952 0x20ec28a8010821b) (w 0x434008cb750f62 0x2ac157846301c6 0x1c741bf40e38b0a 0x12a4636805705fe)) (q (w 0x2202bc00f1732 0x49c3af8a931aa2 0x3b43e98cbf1ae6 0x2562091c00f158a) (w 0x241f4803d0152 0x299c0938d7d1526 0x33b467286650e32 0x47423185150246))) (q (q (w 0x1cdc56285cb0fa6 0x1f6c2a6872f191a 0x281c4fc403d801e 0x275402c803d0f9e) (w 0x1afc45987371676 0x152c62085cb191a 0x1f343ed87d30fba 0x15c2bb85850a2a)) (q (w 0xa5201ecb9913a6 0x118c008405982fe 0x274c07180570b0a 0x4615780ab1732) (w 0x288c054c44703d9 0xf2091c0f701fa 0xabc05580e30022 0x15144ed8a7e8023)))) (q (q (q (w 0x38c02b80110e3a 0x2ac5cc82af13a6 0x25144df40118aee 0x2e6438e800f0952) (w 0x38e1d78134807b 0x2ac157803d00d9 0xf60088c8d0d6a 0x12a44df8a4706fd)) (q (w 0x1ad401e806d001e 0x2ac1578011191a 0xf62bf82328023 0x1f343e9812d0fb1) (w 0x4b611e8542824f 0xf43d8883b024e 0x2bfa0b2c0111732 0xd6a0beca8b05aa))) (q (q (w 0xd8409b847f00ba 0x1e54360813f118a 0x85c35184b502fa 0x1f3c20d87b10ebe) (w 0x2d0404f86b91aba 0x13ec0b9812713aa 0x1f343e987d90f6a 0x1bfc35a8b9908c6)) (q (w 0x2b1202ec00f191a 0x34c0c8863f1a0a 0x35745bf82cd0596 0x1ad43e2821d0d72) (w 0x49e2a68649191a 0x202c09ac3ad0269 0x4de0938861089a 0x29141778251002d))))) (q (q (q (q (w 0x4dc25587b90476 0x15343248c8d0d6a 0x357209bc515024e 0x18c35c8251002e) (w 0x49c09b87bf11ce 0x1ad4324883b00ba 0x440b28c8d0a9a 0x4605582af0a2a)) (q (w 0x2754365845503d9 0x443f4401781ee 0x1c4b480088023 0x35431a405d8646) (w 0x150c1738b3f020a 0x152c32780090142 0x21cc1548b990646 0x12140038d170f62))) (q (q (w 0xcdc38f4007801e 0x2a6c24885ff0c3a 0x1cdc41e82d10b96 0x1c1b38c8d0e86) (w 0x161422680df1966 0x20ec3eb8c8d0dfe 0x2e64008805d1016 0x209a003c823055e)) (q (w 0x1e0088007063e 0x1b0418283ed0839 0xecc1d383b70746 0x1bfc06f8cb3089a) (w 0x3c2d186eb191a 0x8342a187d680bb 0xf4050c8370f62 0x1f62055cb99000e)))) (q (q (q (w 0x1cc402e40bb8176 0x2c7c20984f9157a 0x37c64686b508c6 0x1ec202ec00f0afa) (w 0x1d7402e8079070a 0x1f1406e809f0552 0x20ec6e78c8d01ae 0xc7c40580ab0176)) (q (w 0x1fa400882af000e 0xb3c077873e800f 0x4664686b501e6 0x18ca02ec40f1015) (w 0x3c618409f801e 0x3c1ea833c8157 0x1fea05dc11f0ff6 0x1ec405d880b0052))) (q (q (w 0x1c15785150156 0x208c00a87d71076 0x1c58c82ae800f 0xa60698358800f) (w 0x190a003c0070fd1 0x2d1454d8131018e 0x22e402b878f108a 0x3f407c87a90946)) (q (w 0x1ad43ed8ac501e6 0x3c5cc89d3191a 0xabc250810c80af 0x128c0b640bb800e) (w 0x3761578007090a 0x13fc21f83f907ad 0x5143d840ef801e 0x1f5c21b8b7505b2)))))) (q (q (q (q (q (w 0x168c36c84ff074e 0x3cc3d54105801e 0x1f743c88ac51172 0x1fb42ff82ad0b96) (w 0x14c46468737020a 0x3bc40589f9001e 0x15c05d8bfd01ba 0xabc0038b990aee)) (q (w 0x3761c2884080af 0xaca077c3850fb1 0xaca082c13d024a 0x1ec4077813d047a) (w 0x19d43498057007a 0x32342d1854b0d6a 0x295201ec7e91732 0x3c250811f127a))) (q (q (w 0x2634049878a80af 0xf7c2a187b1041a 0xabc25080dd01de 0x543d8880b000e) (w 0xf400380570156 0x266c6014057855e 0x3760078bfd0502 0x15c06e80ab0141)) (q (w 0x1fa4157803d000e 0x3c2508502807b 0x286070816280af 0xf60078c110079) (w 0x19d40fe894708c9 0x37601e85a31482 0x1f5c3e18cbb022d 0xf405d84391076)))) (q (q (q (w 0x1f0c45c8a168177 0x3c01e80070176 0x13fc4f98d3e8177 0x1f8419c880b0ebe) (w 0xf464687230f9a 0x374315856109a2 0xabc00384a10176 0x19c3ac40e1801e)) (q (w 0x224167802d0672 0x1344315856101c2 0x2ec646872301ba 0x1c15784a1007a) (w 0x1f0c0a18a16805b 0x1c1578057005a 0x323435a806d007a 0x35c02e4007807a))) (q (q (w 0x1c01e800c805b 0x2c7a003c7e9055e 0xf6007857d00f2 0x1e0078c11000d) (w 0x2b1202bc00f03d1 0x19e3eb805d9976 0x11fc1ad800303d1 0x208c0078ac501da)) (q (w 0xabc2548067095a 0x2062033c7c3000e 0x2d8201cc2850072 0x19d43fd80390332) (w 0x443d140398b46 0xfa439285b480f3 0x3c2a6872f137e 0x22425680788113))))) (q (q (q (q (w 0xe425487d704a2 0x37c405403980ce 0xe841d283a70642 0x15e418c83c106ba) (w 0x150a033c00f0006 0x19c03b8c3f00be 0x2143d885a30cea 0xe4003883b0092)) (q (w 0x208c3e1800f0fae 0x814048807e80bf 0x15e441d82a10d72 0x17e411805f0072) (w 0x4bc09f80bf0141 0x10743c483e90226 0xc14226832d0ada 0xb0440588e11346))) (q (q (w 0x13bc03b8d410746 0x1ec4025876d079e 0x1f0c0248005010a 0x168c3758c8d0af2) (w 0x2440994067801e 0x20ec00380670542 0x1de00781c680cf 0x208c01c806700bd)) (q (w 0x275422a8a828073 0x17e1d688611746 0x3c003803910ad 0x24443540678f86) (w 0x20ec41b80670542 0x187201cc8230072 0xe441e406786fa 0xaa4155806680f3)))) (q (q (q (w 0x25245208743092a 0x16141688c8d1536 0x1f5c03c883b0b96 0x187411f883680cf) (w 0x65c41d85cb1676 0x20f41688a9b1576 0x19c64686b50e86 0xe641180390fae)) (q (w 0x3c3d088b90f0d 0x31c138813c80cf 0x12844bd8c0280f3 0x22e45b084b101da) (w 0xc541a6407f801e 0x12cc045879d0062 0xf2c4c48b31090a 0x1fe45c807f0f32))) (q (q (w 0x168c33a857b0f12 0x24c3ac4085801e 0x2142a187b08113 0xb3c01c82ad05ce) (w 0x300c17f8b168117 0x1f0c68d800f096e 0x271c1028a170f46 0x15ec03f8b690af6)) (q (w 0x1fe00785a30cea 0x1db4048c00f145d 0x1ec410587a3096e 0xb3c04589c700fe) (w 0x1f5c003883b0072 0x474156808480ff 0x82c1a440858072 0x12dc04880850f62)))))))) (q (q (q (q (q (q (w 0x29043a482ad00ba 0x20ec01c87d700fe 0x21a03fc83d001e 0x29043a4888f0432) (w 0x13442088088810b 0x22e2b08170810f 0x2263d282190111 0x28625b81430a05)) (q (w 0xb3c15687890f46 0x85403c40bb801e 0x1e63c5808f0ede 0x18b2047c08f0ed5) (w 0x31fc2e484ff0116 0x1e4208808f0a66 0x1c8c35a87a3096e 0x168c33a8c8d0e6e))) (q (q (w 0x2ec4e382cd059e 0x2840434079801e 0x3c16780bb00f2 0x1d244eb808880f3) (w 0x290415687890142 0x20ec01c87d700f2 0x20f4007800700fe 0x1e600788b88073)) (q (w 0xaa430e836d06f9 0x290433e8743032e 0x172c2c28c8d1536 0xe441d87d705a2) (w 0x24844aa895880ff 0x31421f830507d2 0x15940ad86fd1016 0x2cec0fe82ab0ac6)))) (q (q (q (w 0x1c4439786010a16 0x153429986b50e6e 0x1f543ec8657191a 0x8a2043c00f0b96) (w 0x1f0c2b386bb1322 0xa840cb854b0c9e 0x19f41b68a410552 0x32343a1861d03a2)) (q (w 0x2a6c41d85cb05a2 0x1c03f883b010e 0x348201cc7e90072 0x2d7a03fc00f028e) (w 0x10743e683050af2 0xfa41a5880b09b2 0x1d7c23e847f0076 0x188c0258485074e))) (q (q (w 0x345c11c87b11ac2 0x323437f87d50092 0x3c2d186eb0db2 0x4cc20787ce810f) (w 0xe4276808703fa 0x3652043c0070fb6 0x1f4c11784a103ca 0x1f32043c039010e)) (q (w 0x2e1424288cf1746 0x1d3c3e7803b068a 0x3c3ee87db09da 0x18ac39089b48113) (w 0x2243e984a1010a 0x1c8c39b80870fb2 0x1f743ea8c8d0dfe 0x21601c80070fb6))))) (q (q (q (q (w 0x412043c0ad0581 0x2c11c81330552 0x1ad402a80490f62 0x1a4c2d18675191a) (w 0x21d2044c00f0a96 0x3b449684ad0076 0x2e9c1de408b801e 0xcc20e82cd0616)) (q (w 0x34141f486dd0c7e 0x35415482ab08fa 0x32cc099848506ce 0x103c405844d01be) (w 0x1ad407680890116 0x168c3758c8d0dfe 0x1e7a044c00f0b0a 0x22e007822f1afe))) (q (q (w 0x52a033c0671041 0x24c29e408f8942 0x1da2050c79f0eee 0x12c2bc8965010e) (w 0x1d5a043c7f702c6 0x21c04888b90096 0x136405084cb18da 0x3c03385a30db2)) (q (w 0x21e02a87b080cf 0x23c23f834b00ce 0x47c0f2880b0196 0xe400380890116) (w 0x19e00780f301da 0x47c01d84a70161 0x13541de4089801e 0x1074401830b00ee)))) (q (q (q (w 0x1f241f486e30066 0xd9c06b847d1446 0xb4c06f8cb3090a 0x3b427680891016) (w 0x168c3758c8d0dfe 0x1de00788350b0a 0x128c3c8803b14f9 0x1eac03b882b1172)) (q (w 0x20ec07e80f300ce 0xe411a80ed010a 0x1e62033c00f000e 0x12143d28ba307ea) (w 0x47c01d8d7f16c6 0x1de0078c8d0dfe 0x87202cc00f00b1 0x4143d880590032))) (q (q (w 0x1b0421084230552 0x11f41f4841d065e 0x12141b380d701aa 0x202c22680df1966) (w 0x1ad4079846300ee 0x1bac33a8c8d0dfe 0x20ec2a586930b46 0xe411a80ed010a)) (q (w 0x660078067000e 0x135467089010efd 0x50c3ab878b0f0e 0x32ec41188ab00fe) (w 0x32c0f286d9000e 0x22c01c811f1016 0x642d180ed01e6 0x19c11a80ed010a)))))) (q (q (w 0x1d3c20782d28033 0x1de421883509da 0x200c1a9834f0605 0x32c3c881430206) (w 0xec0f2834b1016 0x20ac2518d2b08fe 0x6441a87ab00ee 0x214079883b00ce)) (w 0x3b401c8007046a 0xb0200ccac5001e 0xc944b28023062a 0x8e00785790a22)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(3,136354945564858),(6,14698332274),(7,223),(8,35738087776285),(10,1974503),(11,15054128499943426236495),(12,1116998273187414081),(13,963884132261617799),(14,1932093174248505423),(15,1139534413333717165),(17,626472622171585117411285262450),(18,4612203968122623287342),(19,139104395567159),(20,27447975946),(22,14697775159),(24,119859250954267),(25,12618036865563303231567),(26,68007981018575742270840969),(27,1135039059975479343),(28,136352328269939),(30,8523382166934332498065),(31,14430150770),(35,623997044324505286014445518864),(36,8486502173637977514081),(37,4362461201),(38,297139765346391497843694592048),(39,8302003213202793635954),(40,827016490278177945588622549056),(41,1835201),(42,1974447),(43,1117019163707097185),(44,100617058984033),(45,1753143),(46,1278011),(47,911230258961503497657330180175),(48,16040714286),(49,544997681681326127),(50,9298140911124588765262),(53,76170370253886478483144769),(54,11807051250632538669238),(55,8486470643495065673881),(56,8855364963430786883639),(57,1085463728604979335),(58,1414163272303001611),(60,132506251927705),(61,1135043458425634998),(62,8892172917275247042606),(64,995415378846400626),(65,136355549855849),(67,1974318),(70,13355319375),(72,1085491220019650705),(73,139103321661585),(74,5756032738067560767504),(75,981848498159411250),(76,102264782643258),(78,79724190687278),(79,238),(84,123323420671523352918745164),(85,1892527),(87,14429577351),(88,9298276032315267891314),(89,136352328237104),(90,981901281160552563),(92,1761490),(94,105563317526592),(96,119859653853248),(98,1761478),(100,67103463626397585247453299),(109,3173083188253268459526),(111,66526963753040),(113,118204010192913),(115,136905305546935),(117,5369356358),(122,503638508511097501599067267999990800597032),(123,1585335794821357645),(125,123323420671523352381849625),(129,56630687948874),(130,792372909593854657014855491590),(131,1504313881341321286),(132,842269348861263986),(133,7139717694814575338281875643105305),(138,4612194978517769265211),(140,34155475209903144557821969),(141,138548666662967),(143,120410953375858),(144,65893541556454353273544768),(145,106390084249002792674877467),(148,8486515702034012422344),(149,562985691509088281),(150,131945757892655),(154,118205084082255),(156,8855473096552094556231),(157,6510207053),(158,2342938),(160,62126769537041),(169,12987642854858214482017),(171,8855428065509931876433),(172,1135026966690144353),(173,222104838832168),(174,118203674746906),(176,131954281660560),(179,31131758528153741401669642),(186,1135039062124118113),(188,309514329703889416103234175001),(189,105562780868657),(191,8191178623677325320289),(193,122060489285845),(197,4243215061047036272719),(201,238048629882927),(204,1008926175781453851),(205,517946946456313882),(207,11806479223652350386231),(208,1504251209178538057),(210,12322934004627232448591),(211,224855966498826),(212,62266394842966821280874583),(217,1918668573440794230794),(229,22669757442230449363869723),(233,12282355881),(235,124523971651310819905904669),(237,819754100241612915),(239,86744006640066846743830554),(242,120410819158130),(245,960732746783178471124440047654),(249,15101075511),(252,117279825469335655615569980),(253,1581239),(274,2535598340524442603861469882122289),(279,1139534415481421978),(286,131945757810735),(289,134704335839346),(290,745501),(291,136905641074802),(295,6368825186185023938097789209231366),(305,102816619380883),(308,1441288233086795824),(312,792301272364126094732904570886),(325,35737819283495),(327,9335052420824390131869),(338,14429610098),(343,1786042),(350,1837521980388663321),(351,11806997166751857778748),(356,132506252402863),(364,183623811194950),(368,15101190190),(379,139103322153074),(384,123709756219537),(392,63779392602162),(393,123709823565984),(398,122060220735623),(399,15503909071),(417,1121520566459342962),(431,1499200),(437,238048629874705),(439,102816485163122),(440,1139531665829879979),(450,7583834159),(453,139103321718941),(456,183623744045126),(479,3579069212449608646662),(483,1013430876867559569),(493,1288155951090417690),(496,5608458752491461664792),(498,1085491220020125810),(499,8302030246898474532978),(501,9150666050926558060591),(509,69520097640890996618215539),(512,1121520564580032626),(514,14020646961052125765691),(515,282266651374322594358569009170),(516,569519521497998833643463180403),(517,299608995853370561062601113606),(518,1139547610090455154),(519,14698602610),(524,7504798598752878630140239046606888),(531,16711852243),(534,9335169525958097338483),(535,139104932921458),(536,9003002017000365203609),(540,1135012671697158205),(542,139104932823154),(546,76171514195260711783161971),(547,1837521980254511180),(549,16711852146),(551,569519521498012341689539149939),(555,8191345281055881543794),(563,131953878859888),(564,193520556802128),(566,549711574027467032745647095923),(569,1013431975841865881),(571,626465670036393533157133615219),(579,76473745587107379573063794),(583,1139547610090717298),(594,139104932815061),(596,139104395944141),(599,76473745654662473360932978),(600,157244794028188),(604,1103481976277581939),(607,1013430326641557661),(608,1842007985212497967),(610,120410953392282),(612,9335043393282626437235),(614,950359589014364275),(615,8276050093369543095791263295307786),(619,842269347921576050),(621,13872514559911175979064),(633,68723839205405),(638,19193880587),(644,123709823811791),(649,1860108706323759183),(655,139104932995297),(658,119858982486106),(661,62126769504303),(662,1139547611097440475),(668,105565599793216),(670,702640711069458460),(673,35738087718959),(677,432),(678,420),(691,4132561606655254822952),(721,428),(744,424),(755,139104932987061),(776,16712007797),(779,100954161410918088182521930),(785,6510280784),(791,562985691509047338),(794,213856219643910),(798,27202970889757340920266758),(800,34456636623030742931537938),(801,222652312666118),(802,224851335921670),(804,3449143),(807,3547451),(808,138553095626845),(812,126456051843159),(817,12550856818),(824,157244793782331),(826,3514655),(836,3186987),(837,2140020494574620327942),(841,3547439),(844,3186995),(846,32989308665882),(848,3547447),(860,66524816007216),(861,563012080190840879),(863,3547457),(867,3318099),(869,224306009833544),(875,3481935),(876,3514703),(885,3514711),(886,36271058496239748084465688),(889,3416411),(897,56628540211247),(899,647194),(902,950361788171845811),(904,3449191),(915,32989308600346),(919,3449203),(931,102816284000428),(932,4362567728),(934,62126769537071),(937,4243215057748501389391),(989,238056548728879),(1008,102266795909178),(1043,1753270),(1063,35737886384145),(1072,62128917250127),(1075,1035947773545725979),(1079,68725987041360),(1087,3547423),(1100,11437526296992653131814),(1102,122060220801225),(1113,3514721),(1116,1085491220153868441),(1129,3481903),(1134,72845898136035275971076235),(1136,139103053766856),(1137,9150593984536427307062),(1138,3416445),(1144,224854087524358),(1145,14698602643),(1146,8191340772507981660298),(1148,14899863727),(1151,842273747645841542),(1160,1504264403250888721),(1162,15101075609),(1166,8855486620552499224744),(1168,13208413754460270542886),(1174,1035930179346415643),(1176,3481969),(1185,623996742093050392252958212264),(1187,19193618461),(1190,17833574498879821769162758),(1193,136352327213111),(1196,13651153631026661179442),(1202,132505379938511),(1208,990912328974688403),(1226,999917329005011148),(1229,123709890977992),(1232,114912791191690),(1247,8191345281055680217292),(1258,1585333595798102089),(1265,68725987041368),(1273,130307229204685),(1289,25390246441301327309316143),(1291,1245239),(1294,1491096),(1297,27448238090),(1298,1842040971433844776),(1304,132503030800430),(1311,76473745654669071034745008),(1312,4362567736),(1321,183632468238410),(1323,37783101318056363772248104),(1328,1558314196654506013),(1346,14899929159),(1352,120409074057373),(1357,68723839295536),(1363,999920078253408331),(1371,16712081639),(1372,16712081609),(1373,1441220604597854264),(1374,1441220604597854256),(1375,139104932823221),(1376,3320756248072293531654),(1377,1504258906229702735),(1378,26),(1384,15101255878),(1390,12281315375),(1394,14430101639),(1395,16980582613),(1397,113809252556943),(1401,16980582514),(1407,1842034374364004401),(1411,7707625170669437038695704552898632),(1424,1504264404458922058),(1427,16980582581),(1434,1581105),(1437,1441220608355999797),(1438,14020966716625669070901),(1439,1747432393037717551),(1443,1819489987075645487),(1444,120409073991837),(1453,19193880605),(1456,19193782298),(1461,238047489024042),(1465,102816082509963),(1471,11437499272096421175334),(1477,68725986951197),(1483,563016481593196636),(1486,13577312602188029632529),(1488,1080966175620202523),(1489,1585329197751697487),(1506,102815948431406),(1507,4362469423),(1511,1080983769819512859),(1515,435806883542358030672054009992),(1517,139104597442732),(1524,35738087776304),(1525,100609340956698),(1538,132505379938449),(1561,8855364996965891448886),(1578,16175194158),(1579,56628540203050),(1582,9335137992516986134739),(1588,1013430877135913114),(1594,842273747646120104),(1601,224852074258438),(1603,8191345281055143190685),(1605,102816619552906),(1606,413),(1619,100066028355612),(1620,1013431972486389905),(1621,16712081577),(1622,15973703895),(1626,119857236893723),(1627,155),(1631,6510313560),(1632,14362787992),(1633,1013431975439507601),(1636,117660227665978),(1643,102816619528327),(1645,1288168046524072060),(1648,12322934004626561294353),(1649,12953395246),(1669,1013431972687749265),(1675,16175055023),(1679,132504104468526),(1680,1013431976177434769),(1681,26105798666),(1683,126458199736422),(1685,1013430877135978650),(1693,13209463093723271061542),(1707,1013431976714248337),(1709,123708950913169),(1710,1441218405574606903),(1713,15973753047),(1714,105565330792512),(1715,138550679928919),(1718,1491031),(1720,113261912186958),(1722,416),(1729,1558331241366511698),(1731,19646963250823611354791942),(1733,100617260425262),(1736,1071953479478657070),(1743,92919001415825),(1744,842267148361449518),(1776,27505460707176517778759686),(1783,136905372369068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3a45e7803500d5 0xc445c814301ca 0x361c3d84031801e 0x66402480590016) (w 0xaa415687830062 0x3e440e8a9b1482 0xb44309810101fa 0x1f5c1688beb001e)) (q (w 0x572003c019000e 0x1c03d40318916 0x7e2003c0190c26 0x18d431e848505ba) (w 0x10c05180d508fe 0x1ad423181030696 0x3c0768c8d0e86 0xd8c0218ac0806b))) (q (q (w 0x56a01dcac30722 0x1a6c12a862f0392 0x65c06a80010c86 0xb4452082a91536) (w 0x202c07c80fd050a 0x1c01c840f1076 0x101a000c0190fae 0x1c9c0cb80cf04e6)) (q (w 0x202c54d8a410d3a 0x1f5c1688001081e 0x1c00c8039050a 0xe420780068003) (w 0x1e00087b500b6 0x1ad441d819f0f85 0x640008007191a 0x1e0ef813c8003)))) (q (q (q (w 0x102a000c0010fd1 0x1d4c18780cf01aa 0x1bec09d849a8033 0xa7410b82ee8073) (w 0x168c00e886080b3 0x2bcc3ee401d875a 0x2e8400387a480cf 0x210a035c485095a)) (q (w 0xe1441b40778246 0x1ee00a80ab0f62 0x1fe470854f147d 0x1e3d0892d000d) (w 0x36a042c52d0001 0xe44009808984e2 0x824103847f0696 0x1b6407680fd01f2))) (q (q (w 0x168c56285430d6a 0xa142198085191a 0x3c68b87b10fae 0x2162238cbe8027) (w 0x40c416408b890a 0x288c045847f0696 0x2b1409d80ed01fa 0x3c3eb80131016)) (q (w 0x23e00781828027 0x81c1fd800b0111 0x1ad407e80f90412 0x1ec46468ac50a86) (w 0xa1421988f300aa 0x226157807b0fae 0xea050c0a91069 0x35447880a1061e))))) (q (q (q (q (w 0x118c09d813d019e 0x1b6433a8c8d0dfe 0x111c0c540a98b46 0x2ee5538102815b) (w 0x21604280a1090a 0x4c04480a91015 0x4e03d82af0fae 0x1e24284ad000d)) (q (w 0x226000801301cd 0x2b2050c01d105d 0x4ec09e80d511e2 0x202c05085a30cea) (w 0x1ec00987d70112 0x1ac23f40138ff6 0x185c07680770696 0x323437f801d027a))) (q (q (w 0x3c2d186d90cea 0x2b1401a8066803b 0xd63ea840f1016 0x115c257854f085d) (w 0x2ea003c00f000e 0x7409d80070116 0x3544788085001e 0x2b1409d86ff01da)) (q (w 0xd4207880b191a 0x4c03d8001001e 0x1e41187fb055e 0x11fc1a58a850721) (w 0x13143b68c0500fe 0x2f1c562820501da 0x3c2d186d901c6 0x209c02a87b10ff6)))) (q (q (q (w 0x4e00082af000e 0x7e200ec0251079 0x20f426782d10922 0x1f0c0148d23105a) (w 0x1ad42318ac501fa 0x168c36c8c8d0e86 0x23c18183610fae 0x4f2012c7fb1572)) (q (w 0x111c06a802991e2 0x1f043e481a901ee 0x19d464686ff01ae 0x202c3f08d710b46) (w 0x400a8013004a 0xa2009c007055e 0x962d1867501a6 0x2e8c012841b0071))) (q (q (w 0x4464686ff10c2 0x1fec3098463106e 0xabc00987c30fae 0x1c3e14025800e) (w 0xa640e4894c8053 0x18bc0cd8075053a 0x210c5f482d11576 0x152c3278c8d0d6a)) (q (w 0x7201ac25101a6 0x1f5c00ec035070a 0x4e00980250052 0x9620d81790dd9) (w 0x5442818cc31335 0x3c2394035801e 0x205c01888348073 0x19e20b8cbe80ab)))))) (q (q (q (q (q (w 0x1c0c02081c90d15 0x1ae06680d318ae 0x10e09e80431641 0x14a03bc00f1329) (w 0x1ee0fd87c303e6 0x1fe206870d091d 0x140a042c00f09fd 0x3c44e4089801e)) (q (w 0x23e00789be8117 0x23d2050c00f13e5 0x3c6ab40a9801e 0x2fe00785068177) (w 0x12206ec00f1951 0x3c2274049801e 0x396007831c81c3 0x11b2073c00f190d))) (q (q (w 0x3c48e40e9801e 0x3ce007840881df 0x348207cc00f11f1 0x3c0644101801e) (w 0x40e0078d0a8193 0x144a086c00f02fd 0x3c1474113801e 0x45e0bb87b0801f)) (q (w 0x1ec2091c1bd0f61 0x2dcc3d8412583ee 0x2ae05587b0824f 0x1ec2084c1090f61) (w 0x322c3d8412f8592 0x4ce0f387468263 0x1ba07cc0f90f61 0x4343d8406f83ce)))) (q (q (q (w 0x4de0f382be821b 0x5820a2c4d70f61 0x1cc3d8414b83ce 0x5460e987b080e7) (w 0x1da01ec03d0f61 0x5ac0f7403f807e 0x57638187d482b7 0x944166815b0831)) (q (w 0x164295827702ba 0x323435a820d0e9a 0x1534397854b0d26 0xc44298861082b7) (w 0x2e418283e90a3a 0x5762a68711018a 0x5862fa86bb02b5 0x222081c1470205))) (q (q (w 0x22606b880b0102 0x50c0608439026d 0xb450b8089029a 0x22664686b500f6) (w 0x1d3402c829901e9 0x68436540c18a56 0x4de03d87e881eb 0x208a000c07b0001)) (q (w 0x3e403d81370026 0x1fec02f882c8027 0x1bfc41188371076 0x184c02fcc8d0e46) (w 0x5ec06e8a16828f 0x20dc0088be90f46 0x1ec00987d70fd2 0x1fa40ad88368027))))) (q (q (q (q (w 0x20dc031807b0026 0x184c03d80130fd2 0x20dc0b0806c80c7 0x323435a828500f6) (w 0x1f5c03181370026 0x20dc106826880c7 0x323435a828500db 0x1ad4060883681bb)) (q (w 0x15343978251191a 0x184c28a80dd0bea 0x4c031807b026e 0x7409b40138fae) (w 0x1fa009c7d70026 0x7600982850bce 0x400e80ab0a21 0x4c5798000803b))) (q (q (w 0x129c0f2843080c7 0x20f201ec03d048e 0xc3428e407f80c6 0x295c2c3882d02de) (w 0x89424881b3049e 0x152c32781150426 0xb4454d854d0e22 0x1ad455d829d0532)) (q (w 0xa1c69d40c1991a 0x1d42c3870f105a 0x193c060822515fe 0x2a6c2a687110a96) (w 0x1ad455d829905a2 0x4c03f8837191a 0x4dc00085f50fae 0xf407a87fa8183)))) (q (q (q (w 0x1e8c3c4876d0c46 0x124424a85890ca2 0x5041128aff0932 0x1b6454d85f5022a) (w 0xa6441b82d10b46 0x18c009812b1482 0x1fc16880c10002 0xf641181370fae)) (q (w 0xf409b8063006d 0x10146b3880a806f 0x2fc189848507ce 0x443d180390286) (w 0xdc3eb8013050a 0x32343a18001026e 0x4ac3c4403d803a 0x7401e807f8236))) (q (q (w 0x1fa00ec7d7026e 0x22400887a30072 0x4c03d80630fd2 0x4601b801d0fae) (w 0x23a009c44b0201 0x7625084a918ba 0x4201bc4b70121 0xb2c082403d810e)) (q (w 0x1ad45bf8a4102d2 0x1a8443f8693191a 0x1f5c01e87e90a96 0xb9c03a406380f6) (w 0x36406887030c6a 0x5ac0f5815d1016 0x9442a5864f0d26 0x1ec3f48063105a))))))) (q (q (q (q (q (q (w 0xf601e80010fae 0xb601e802d055d 0x4601680150021 0x5ec54d402d8f86) (w 0x251c3bb403d907a 0x15e02b882280c7 0x3e203acb6b0a95 0x1fe09b87d7025a)) (q (w 0x1fe03f8579013d 0x1fc03d80070fd1 0x1fc3fd4007805a 0x1be03782948113) (w 0xb40a880ef0c1d 0xc0405e408f8002 0x1fc03d87df00a2 0x1d7c1808cc880a3))) (q (q (w 0x202c03f87cd0232 0x40c02e409188c6 0x2fe670876c80bb 0x24402e80c18ff6) (w 0x174436b880b00a2 0x146003807f011e 0x13202ec3011a4d 0xec45ce89110666)) (q (w 0x1fe402e876b0432 0x1ec02887e70faa 0x1b5c49885f5000e 0x1fc000808f0ba2) (w 0xa4c2228294809b 0x3384664875f0126 0x174436b880b0f9a 0x2ec3be405180fe)))) (q (q (q (w 0x1ec09080cb090a 0xb3c049877680bb 0x32d40658beb0872 0x246003807b0206) (w 0x202c003802d00ba 0x30202ec04d011e 0x1742e886d700fe 0x202c003802d00a2)) (q (w 0xf6a028c001011e 0x21fc026805110ce 0x14641b807f0a96 0xe9c5d08143097d) (w 0x32c16c8b610f16 0x17442a586d710fe 0x1ff4207880b0272 0x14403f8007009a))) (q (q (w 0x112c04083c6809b 0x2af408986b480bb 0x1f5c3fd876d0432 0x10f40ab883d026e) (w 0x1c03f808100ba 0x24202ec04d00a2 0x121a016c02d009a 0xb43eb408f85ee)) (q (w 0x402e880b026e 0xb401e87d6805b 0x1ec02e8137011e 0x1c0008511009a) (w 0x52c016c83700a2 0xf6003810300f6 0x1ec3e589470f2d 0x19d401e8467070a))))) (q (q (q (q (w 0xb6055802d0b46 0xb401ec385026d 0x32c031402d906e 0x1240868072809b) (w 0x176043802c80a3 0x1fc008807b0051 0x18e04083e48053 0xca037ccab00dd)) (q (w 0xeac22386cb00ce 0x1bc4058ac31446 0x4ec36b86eb01fa 0xb42e885a3158a) (w 0x1f7c3db87e50fce 0x4403d80290f96 0x1ec29c401180fe 0x1d7c18084b08053))) (q (q (w 0x14f2019c02d00f2 0xcc4a386710602 0x152c3a4887f0416 0x1e4014851f0872) (w 0xb4000805d0022 0x2ae4094401180f6 0x3ac1d3802d00fe 0x1c06283050112)) (q (w 0x1ec05e40298002 0x150c08183e08067 0x168c33a804d0196 0x17400380330132) (w 0x1e00880291016 0x40038ab70059 0x1db41d780de8003 0x1e405883b0ff6)))) (q (q (q (w 0x2f6a008c2b10001 0x3e402f40298972 0x254c26d402d8c26 0x1f0c41d883d0106) (w 0x14c019cc8d0e6e 0x338c0b1404d805a 0x17e163800080bb 0x2033c2590001)) (q (w 0x444000407384be 0x1fe087800080f7 0x6d2041c2c50001 0x4412940898022) (w 0x2465e28000811f 0x204cc1230001 0x49c00040bb8802 0x3065a48000817b))) (q (q (w 0x18f2065cc750001 0x198c00040d18022 0x376084800081b3 0x206fc0e70001) (w 0x98c00040e78262 0x3be099800081d7 0x207ec9710001 0x7c00041019522)) (q (w 0x4161b78000803f 0x200dc01b0001 0x3684000407d80fa 0x4360a280008213) (w 0x2087c8ff0001 0x3c000411199ae 0x3e008806a8003 0x552008c0110c81)))))) (q (q (q (q (q (w 0xac0618bd71b3e 0x27c0b18101024a 0x2740488abf0992 0x3f400480b907f2) (w 0xc24083402b8132 0x3dc3d1802501be 0x1db4015883d1716 0xeb4405848501c6)) (q (w 0x1640d288611746 0x208c41b87fb105a 0x1bfc35a87e90f86 0x17d42e886d7191a) (w 0x9607c8053009a 0x600084ad06e1 0x1f0c0308cad00b5 0x33432280f48057))) (q (q (w 0x34c021841b092e 0x1fec4308ba3075a 0x208c41b87a30056 0x21fc64686ff0f86) (w 0x3042e886d70a96 0x6a006c00d004a 0x1fc041401b95ca 0x2640888109021e)) (q (w 0x39a012c00d0122 0x34012805f00f6 0x6c02b400d810e 0x96039842c8037) (w 0x2bc6c880210189 0x1ef443787c88043 0x1c440c40439866 0x3401680431076)))) (q (q (q (w 0x20a016c82301f2 0x209c59380b9099a 0x2d2021c02d15e6 0x202c026c0b915ce) (w 0x340218af31ada 0x3e40ba402d805a 0x21c411800d005a 0x54a00dc01b005b)) (q (w 0x20dc64686ff028e 0x8451880ca8087 0x1c03e8c551b16 0x10c41d804900a2) (w 0x208c00d802d001a 0x244026805e800f 0x6e593815102c6 0x20b43fd81a51015))) (q (q (w 0x6c41b85a30db2 0x3e4006883702b2 0x2b2003c02d000e 0x20b440580cf034e) (w 0x21c003400d89fa 0x1e01680d91046 0x1a000c0010181 0x100c054401b85c2)) (q (w 0x2f402f80218212 0x11dc050862a805b 0x2fc32c40438942 0xcc2d186d9006a) (w 0x10c04388370ff6 0x2f408480a907fe 0x1c00d802d1016 0xdc4634402d80be))))) (q (q (q (q (w 0x49417840358942 0xd409780331ac6 0xb4002805f01d2 0xb600380bd0036) (w 0xd624e81e51a55 0xd408f822f0161 0x26840424035800e 0x814134404398d2)) (q (w 0xb401a8826809b 0x21c0128082805b 0x20a012c0910212 0x9400280870052) (w 0x91429240258122 0x20c05b80b88053 0x287201ac8270212 0xce0198051922a))) (q (q (w 0x53c0a48029194d 0x76c04140299a3e 0x2cc102894302be 0x140198c550052) (w 0xb40488025006a 0x172002c05f000e 0x960488005020a 0x39401785570355)) (q (w 0x3743e18117142e 0x1344138005021a 0x21c0128c8d0d6a 0x1c1c3fd400580be) (w 0x3e4002802581da 0xa60288006800b 0xb625284a10a11 0x1e8c41e817b09e5)))) (q (q (q (w 0xe401687e9106e 0x1401480070602 0xa60308cad1982 0x1f0c02d80e50041) (w 0x17c05e80431336 0x860438029000e 0x86010802b0049 0x109c04580f30171)) (q (w 0xcfc06240258172 0x209c01281290c1e 0x8400380050036 0x182c1218082800f) (w 0x1400388270172 0x17c04c80e7196e 0x206400c880a800b 0x2ac65b8004800f))) (q (q (w 0x19d4007813c800b 0x1f0c002882d0b46 0x6e14581ee8033 0x2cd403a4021847a) (w 0x843f4805f035a 0x168c33a813d01da 0x54002854b0d26 0x12c3ae40198032)) (q (w 0x2f1c59d84c08043 0x1f0a012c54b0d7e 0x2cec6f040198032 0xae51280fa8053) (w 0x3fc32282bd01b5 0xf4002402d8146 0xce00a802f906e 0xefc2678493197d)))))))) (q (q (q (q (q (q (w 0x43d180f11906 0x4ec063802d1032 0x1b644118789105a 0xa14219806f0b46) (w 0x3401d4001958a 0x20b409d830f01aa 0x1b6433a88231016 0x2b14006c0a30b46)) (q (w 0x6401780330002 0x37ba000c7fb000a 0x400f829300ce 0x2902000c02f0032) (w 0x22cc07b810b0056 0x20f441187890b46 0xae56e8209040e 0x2b14015806f0019))) (q (q (w 0x232006c35f0ff6 0x2ae409480c5074e 0xec12287a28057 0x1db418780d50206) (w 0x28c2d186d91016 0x82c416802b158a 0x1fec002835f15ba 0x140198001001a)) (q (w 0x7c2000c02f0032 0x29c188400d8112 0x1734509402b814a 0xc4456e80358b9e) (w 0x20c054824907d2 0x12409d89d50006 0x2b1407685a31166 0x2062001c83b1046)))) (q (q (q (w 0x64c01a8097005a 0x275400580830492 0x22cc14280490276 0x2b14076854b0b46) (w 0xe41d80031046 0x3241a58a530109 0x1e82005c01d0942 0x12c122876b006e)) (q (w 0x444070401d902e 0x2c00e8007003e 0x168c36c80eb0006 0x1441d8ac501da) (w 0xbc00c87fb107a 0xe09b80010066 0xbe420b8567172d 0x1a64047895907e6))) (q (q (w 0x8245a38b3f0d8e 0x1afc59d8193040e 0x59c344800c800f 0x1a4c0c98207167e) (w 0x10d428b85fe8017 0x7c404789590b66 0x3fc0208699000e 0x4f40c9800b167e)) (q (w 0x1cdc34985a30cea 0x2cec2a6872f191a 0x172c015854b0d7e 0x4dc001883b105a) (w 0xa1400280010066 0x601785850032 0x4dc2a5823d0f75 0x4002809f0af2))))) (q (q (q (q (w 0xe1400240018032 0x2543ba4003906e 0x362003c84f1482 0x3650e800b8002) (w 0x18a407782430171 0x660008005004e 0xc200ec00100c5 0xdac3ae400f801e)) (q (w 0x3594007880a803f 0x1f943f387e30fe2 0x2262007c0050f6e 0x5a008c16b0022) (w 0x1f242d180251166 0x5e3df87c70f72 0x1404083e507d5 0x415240258002))) (q (q (w 0xae000840e804f 0x202a016c7c300b6 0x4d43fd402f9aca 0x208c02d831f106e) (w 0x45794031956e 0xd600187e88067 0xfa441e8d831031 0x315a01bc0330172)) (q (w 0xe4440b80d1008a 0xee032848b158a 0x2b145e381cb0721 0x2cf43fd85d10dae) (w 0x314182883d0076 0x323435a80cd01a6 0xee00285d10dae 0x140b1804b008d)))) (q (q (q (w 0x241aa88dc807b 0x64a004c48502c6 0x2c1c2b085a7040a 0x242348cbf066a) (w 0x25945728361007a 0x17d401d857900ee 0x32ac01380330176 0x1bfc2a580010686)) (q (w 0x208c0028511191a 0x1bcc4728037023a 0xd4019800f1aea 0x1f0c02d802d0062) (w 0x3e00a80348013 0xfac00080810031 0x8c0364015800a 0x323435a8001002a))) (q (q (w 0x3c3f4805b000a 0x563e1802d0012 0x205c02a80291069 0x1200ccc8d0d6a) (w 0x4632480010022 0x34c00880191041 0x35741038209019a 0x35c405883b0d72)) (q (w 0x153464686b50fd2 0x3c002802d002a 0x1a401f40118012 0x4fc0c982050136) (w 0x9c0eb8aeb0f26 0x1d744718459074e 0x5c02589e310de 0x1efc3e387c90f7a)))))) (q (q (q (q (w 0x32342a580110f6e 0x4002802d002a 0x260058009001a 0x4600681430715) (w 0x202c01780d7003d 0x1f8a00ac54b000a 0x6a00bc79716b6 0x1744469876d0416)) (q (w 0x142d18675002e 0xac00b801f0033 0x168c2a58675002a 0x440068093000a) (w 0x53400940118012 0x4e004800d0002 0xac40580d70041 0x563f48013000a))) (q (q (w 0x64a00bc01d0005 0x182c2e4861f05ce 0x14240038cdb090a 0x152c00680050072) (w 0x168c4728675002e 0x4c00880091aea 0x41a180150fd2 0x1e413800f0a22)) (q (w 0x29843f580790f2d 0x2e418283e91242 0x1f8c0b5880b15a2 0x1f9c3f887ef1aca) (w 0x1600680050f6e 0xc03c8d5b0031 0xb4002800d004a 0x35d4379854d0e22)))) (q (w 0x24008800f000e 0xe00588270f86 0x13c413400580a6 0x1400681fb029e) (w 0x10006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h11 h16 h31 h53 h55 h59 h61 h64 h79 h92 h94 h95 h108 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4112,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1180 u95 95),Z2102,(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z350 u79 79),(R u82 Z1323 82),(R Z2327 u125 125),Z3495⟩,⟨(R u15 Z634 15),(R u98 Z1739 98),(R Z2483 u108 108),Z3759⟩,⟨Z961,(R u98 Z1948 98),(R u127 Z2852 127),Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1212,(R u34 Z2134 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z406,Z1401,Z2358,Z3579⟩,⟨Z681,Z1790,Z2624,Z3823⟩,⟨(R u82 Z999 82),Z2008,Z2904,Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4163,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1231,(R (R (R Z2220 u75 75) u108 108) u123 123),Z3324⟩,⟨(R Z509 u66 66),(R (R Z1494 u94 94) u95 95),Z2378,Z3620⟩,⟨Z815,(R u98 Z1829 98),(R Z2671 u50 50),Z3868⟩,⟨(R (R Z1072 u81 81) u117 117),Z2040,(R (R Z2959 u123 123) u125 125),Z4044⟩⟩,⟨⟨Z281,Z1268,Z2247,Z3424⟩,⟨(R (R Z612 u75 75) u92 92),Z1522,(R u127 Z2414 127),Z3691⟩,⟨(R u82 Z910 82),Z1905,Z2753,Z3903⟩,⟨(R u82 Z1115 82),Z2059,Z2997,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4118,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1187,(R Z2111 u97 97),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R (R Z378 u7 7) u16 16),(R u11 Z1344 11),Z2331,Z3517⟩,⟨Z652,Z1752,(R (R Z2487 u108 108) u128 128),Z3764⟩,⟨(R Z965 u81 81),Z1958,Z2875,(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨Z172,Z4139,Z172,Z172⟩,Z1216,(R u98 Z2152 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z423 1),Z1407,Z2363,Z3591⟩,⟨Z701,(R Z1795 u97 97),(R Z2641 u123 123),Z3831⟩,⟨(R u82 Z1012 82),Z2013,(R Z2910 u128 128),Z3959⟩⟩,⟨⟨(R u65 Z226 65),Z1235,Z2226,Z3333⟩,⟨(R u15 (R u11 Z518 11) 15),(R (R Z1498 u94 94) u125 125),Z2382,Z3639⟩,⟨Z819,(R Z1850 u108 108),Z2681,Z3880⟩,⟨(R u18 Z1077 18),Z2044,Z2965,Z4049⟩⟩,⟨⟨Z288,Z1280,(R Z2299 u61 61),Z3452⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R (R Z1628 u31 31) u64 64),(R u127 Z2425 127),Z3719⟩,⟨Z934,(R u34 Z1917 34),(R (R Z2778 u50 50) u53 53),Z3909⟩,⟨(R (R Z1150 u7 7) u31 31),Z2064,Z3007,(R (R Z4074 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4122,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1196,(R Z2116 u97 97),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,⟨Z396,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2341,Z3542⟩,⟨Z664,(R Z1768 u33 33),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3787⟩,⟨(R u18 Z971 18),(R (R Z1984 u7 7) u55 55),(R (R Z2883 u55 55) u64 64),Z3939⟩⟩,⟨⟨⟨Z176,Z4155,Z176,Z176⟩,Z1223,(R Z2166 u108 108),(R u127 Z3260 127)⟩,⟨(R u65 Z441 65),Z1447,Z2368,Z3602⟩,⟨(R Z718 u94 94),(R u34 Z1801 34),Z2647,Z3848⟩,⟨Z1037,Z2021,(R (R Z2933 u59 59) u61 61),(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1248,Z2231,Z3341⟩,⟨(R u11 Z528 11),Z1504,(R u63 (R u15 Z2392 15) 63),Z3668⟩,⟨Z823,(R (R Z1877 u33 33) u53 53),Z2691,Z3884⟩,⟨(R u18 Z1089 18),Z2051,Z2977,Z4055⟩⟩,⟨⟨Z329,Z1288,Z2306,Z3463⟩,⟨(R u15 Z620 15),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z2458 u16 16) u64 64),Z3733⟩,⟨(R Z940 u17 17),(R u34 Z1924 34),Z2799,Z3915⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2080,(R Z3016 u114 114),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4128 u53 53) u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,(R u34 Z2125 34),Z3196⟩,⟨Z402,Z1395,Z2345,Z3553⟩,⟨(R Z668 u79 79),Z1779,(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨(R u18 Z983 18),Z2003,Z2892,Z3949⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4159 u53 53) u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1227,(R Z2191 u59 59),Z3319⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),Z2374,Z3616⟩,⟨(R Z722 u94 94),(R u34 Z1813 34),Z2656,Z3860⟩,⟨Z1052,Z2029,Z2946,Z4038⟩⟩,⟨⟨Z244,Z1262,Z2240,Z3375⟩,⟨(R u11 Z532 11),Z1514,(R u63 Z2399 63),Z3686⟩,⟨(R Z828 u79 79),(R (R Z1899 u97 97) u117 117),(R Z2695 u114 114),Z3896⟩,⟨(R u82 Z1103 82),Z2055,(R Z2991 u50 50),Z4061⟩⟩,⟨⟨Z336,(R u18 Z1302 18),(R Z2323 u125 125),Z3488⟩,⟨(R u15 Z630 15),(R u34 Z1723 34),Z2463,Z3745⟩,⟨Z950,(R u98 Z1938 98),(R u127 Z2840 127),Z3923⟩,⟨Z1161,Z2091,Z3086,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4113,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1181 u95 95),Z2103,(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z351 u79 79),(R u82 Z1334 82),(R Z2328 u125 125),Z3496⟩,⟨Z643,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2484 u108 108) u128 128),Z3760⟩,⟨Z962,(R u98 Z1949 98),(R Z2855 u117 117),Z3930⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z4136 u53 53) u117 117),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1213,(R u34 Z2137 34),Z3220⟩,⟨(R u11 (R u1 Z417 1) 11),Z1403,Z2359,Z3581⟩,⟨(R Z694 u16 16),Z1791,Z2630,Z3826⟩,⟨(R u82 Z1000 82),Z2009,(R Z2906 u128 128),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4164,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1232,(R (R (R Z2221 u75 75) u108 108) u123 123),Z3325⟩,⟨(R Z510 u66 66),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2379,Z3632⟩,⟨Z816,(R u98 Z1837 98),Z2678,Z3873⟩,⟨(R (R Z1074 u81 81) u117 117),Z2041,(R (R Z2960 u123 123) u125 125),(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨Z282,Z1273,Z2276,Z3445⟩,⟨(R (R Z613 u75 75) u108 108),Z1525,(R u127 Z2416 127),Z3696⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1906 34),Z2767,Z3906⟩,⟨(R u82 Z1121 82),Z2060,Z2998,Z4069⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4119 u53 53) u117 117),Z88,Z88⟩,Z1190,(R Z2112 u97 97),(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128)⟩,⟨Z384,(R u11 Z1349 11),Z2332,Z3524⟩,⟨Z653,Z1754,Z2488,Z3765⟩,⟨(R Z966 u81 81),(R Z1979 u55 55),Z2878,Z3936⟩⟩,⟨⟨⟨Z173,Z4140,Z173,Z173⟩,Z1217,(R u98 Z2160 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z426 1),Z1412,Z2364,Z3595⟩,⟨Z704,(R Z1796 u97 97),(R Z2642 u123 123),Z3832⟩,⟨(R Z1021 u92 92),Z2016,(R Z2911 u128 128),Z3960⟩⟩,⟨⟨(R u65 Z227 65),Z1236,Z2228,Z3335⟩,⟨(R u15 (R u11 Z519 11) 15),Z1501,(R u63 Z2385 63),Z3641⟩,⟨Z820,Z1852,Z2682,Z3881⟩,⟨(R u18 Z1081 18),Z2045,Z2966,Z4050⟩⟩,⟨⟨Z293,(R Z1282 u81 81),(R Z2300 u61 61),Z3456⟩,⟨(R (R Z617 u92 92) u108 108),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2430 u79 79),Z3722⟩,⟨Z935,(R u34 Z1918 34),Z2793,Z3912⟩,⟨(R (R Z1151 u31 31) u55 55),Z2065,Z3010,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4123,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1197,Z2117,Z3177⟩,⟨Z397,(R (R (R (R Z1390 u75 75) u92 92) u95 95) u123 123),Z2342,Z3543⟩,⟨(R Z665 u79 79),(R Z1770 u33 33),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3789⟩,⟨(R u18 Z972 18),Z1985,(R (R Z2884 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨Z184,Z4156,Z184,Z184⟩,Z1224,Z2170,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z449 65),Z1455,Z2369,Z3613⟩,⟨Z719,(R u34 Z1802 34),Z2652,Z3849⟩,⟨(R (R Z1046 u17 17) u53 53),Z2025,(R (R Z2934 u59 59) u61 61),Z4030⟩⟩,⟨⟨(R u65 Z237 65),(R Z1256 u17 17),Z2233,Z3351⟩,⟨(R u15 (R u11 Z529 11) 15),Z1510,(R u63 Z2394 63),Z3670⟩,⟨(R Z825 u79 79),Z1880,Z2692,Z3885⟩,⟨(R u18 Z1093 18),Z2052,Z2978,Z4056⟩⟩,⟨⟨Z330,(R u18 Z1290 18),Z2307,Z3464⟩,⟨(R u15 Z621 15),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z2459 u16 16) u64 64),Z3735⟩,⟨(R Z941 u17 17),(R u98 Z1932 98),(R (R Z2802 u114 114) u117 117),Z3916⟩,⟨Z1156,(R Z2086 u33 33),(R Z3017 u114 114),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1205,(R u34 Z2128 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z403,Z1398,Z2354,Z3559⟩,⟨(R Z670 u79 79),Z1780,(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨(R u18 Z984 18),Z2005,Z2897,Z3950⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4160 u53 53) u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1228,Z2207,Z3320⟩,⟨Z488,(R (R Z1471 u31 31) u61 61),Z2375,Z3617⟩,⟨(R Z723 u94 94),(R u34 Z1814 34),Z2664,Z3861⟩,⟨Z1057,Z2031,Z2947,Z4039⟩⟩,⟨⟨(R Z272 u2 2),Z1264,Z2241,Z3395⟩,⟨(R u11 Z536 11),Z1515,(R u63 (R u15 Z2401 15) 63),Z3688⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1901 u97 97) u117 117),(R Z2696 u114 114),Z3900⟩,⟨(R u82 Z1108 82),Z2056,Z2992,Z4063⟩⟩,⟨⟨Z342,(R u18 Z1303 18),Z2324,Z3489⟩,⟨(R u15 Z631 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2465,Z3749⟩,⟨Z951,(R u98 Z1942 98),(R u127 Z2841 127),Z3924⟩,⟨Z1162,Z2093,Z3087,(R (R Z4109 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2106,(R (R Z3096 u59 59) u64 64)⟩,⟨Z353,Z1341,Z2329,Z3498⟩,⟨Z650,Z1746,(R Z2485 u128 128),Z3762⟩,⟨Z963,(R u98 Z1950 98),Z2859,Z3931⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,Z1214,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u11 (R u1 Z420 1) 11),Z1404,Z2361,Z3582⟩,⟨(R Z695 u16 16),Z1792,Z2632,Z3829⟩,⟨(R u82 Z1008 82),Z2010,(R Z2907 u128 128),Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4167,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1233,(R (R Z2222 u75 75) u123 123),Z3327⟩,⟨(R u15 (R u11 Z513 11) 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2380,Z3633⟩,⟨Z817,(R u98 Z1838 98),Z2679,Z3874⟩,⟨(R (R Z1075 u81 81) u117 117),Z2042,(R (R Z2961 u123 123) u125 125),Z4046⟩⟩,⟨⟨Z283,Z1274,Z2285,Z3449⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z1606,(R u127 Z2420 127),Z3697⟩,⟨Z917,(R u34 Z1910 34),Z2768,Z3907⟩,⟨(R Z1126 u94 94),Z2061,Z3003,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4120,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1191,(R Z2114 u97 97),(R (R (R Z3121 u92 92) u108 108) u123 123)⟩,⟨Z386,(R (R Z1363 u31 31) u59 59),Z2333,Z3536⟩,⟨Z654,Z1756,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3773⟩,⟨(R Z967 u81 81),(R (R Z1982 u7 7) u55 55),(R (R Z2880 u55 55) u64 64),Z3937⟩⟩,⟨⟨⟨Z174,(R (R Z4153 u53 53) u117 117),Z174,Z174⟩,Z1218,(R u98 Z2161 98),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u65 Z437 65),Z1413,Z2365,Z3596⟩,⟨Z710,Z1799,(R Z2645 u123 123),Z3835⟩,⟨Z1023,Z2019,Z2912,Z4019⟩⟩,⟨⟨(R u65 Z231 65),Z1239,Z2229,Z3337⟩,⟨(R u15 (R u11 Z524 11) 15),Z1502,(R u63 Z2388 63),Z3644⟩,⟨Z821,Z1854,Z2683,Z3882⟩,⟨(R u18 Z1087 18),Z2046,Z2968,Z4053⟩⟩,⟨⟨(R Z296 u66 66),(R Z1285 u81 81),(R Z2302 u61 61),Z3460⟩,⟨Z618,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2435,Z3726⟩,⟨Z936,(R u34 Z1922 34),Z2794,(R (R Z3913 u53 53) u117 117)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2067,(R Z3013 u114 114),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,(R u34 Z2119 34),Z3194⟩,⟨Z400,(R (R (R (R Z1392 u75 75) u92 92) u95 95) u123 123),Z2343,Z3545⟩,⟨(R Z666 u79 79),Z1777,Z2594,Z3793⟩,⟨(R u18 Z973 18),Z1990,Z2888,Z3945⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,Z1225,(R u11 Z2174 11),Z3317⟩,⟨(R u65 Z450 65),Z1464,Z2370,Z3614⟩,⟨(R Z720 u94 94),(R u34 Z1810 34),Z2654,Z3854⟩,⟨(R (R Z1048 u17 17) u53 53),Z2026,(R (R Z2935 u59 59) u61 61),Z4034⟩⟩,⟨⟨(R u65 Z238 65),(R Z1259 u17 17),Z2235,Z3353⟩,⟨(R u15 (R u11 Z530 11) 15),Z1512,(R u63 Z2396 63),Z3680⟩,⟨(R Z826 u79 79),Z1882,Z2693,Z3886⟩,⟨(R u18 Z1094 18),Z2053,(R Z2989 u50 50),Z4059⟩⟩,⟨⟨Z332,(R u18 Z1293 18),Z2309,Z3465⟩,⟨(R u15 Z622 15),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2460 u16 16) u64 64),Z3737⟩,⟨Z948,(R u98 Z1936 98),(R (R Z2804 u114 114) u117 117),Z3917⟩,⟨Z1158,(R Z2088 u33 33),Z3071,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1210,(R u34 Z2131 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z404,Z1399,Z2356,Z3572⟩,⟨Z671,Z1781,(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨(R u18 Z985 18),Z2006,Z2898,Z3951⟩⟩,⟨⟨⟨Z194,(R (R Z4161 u53 53) u117 117),Z194,Z194⟩,Z1229,(R (R Z2217 u108 108) u123 123),Z3321⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),Z2376,Z3618⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),(R u98 Z1826 98),Z2665,Z3863⟩,⟨Z1063,Z2034,Z2948,Z4040⟩⟩,⟨⟨Z275,Z1265,Z2242,Z3397⟩,⟨Z565,Z1516,(R u63 (R u15 Z2402 15) 63),Z3689⟩,⟨(R u82 Z906 82),(R (R Z1903 u97 97) u117 117),(R Z2697 u114 114),Z3901⟩,⟨(R u82 Z1109 82),Z2057,Z2994,Z4064⟩⟩,⟨⟨Z345,(R u18 Z1306 18),(R Z2325 u125 125),Z3491⟩,⟨(R u15 Z632 15),(R u98 Z1735 98),Z2470,Z3756⟩,⟨Z952,(R u98 Z1943 98),(R u127 Z2849 127),Z3925⟩,⟨(R Z1177 u95 95),Z2096,Z3091,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4115,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1184,Z2109,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R (R Z377 u7 7) u16 16),Z1343,Z2330,Z3500⟩,⟨Z651,Z1751,(R (R Z2486 u108 108) u128 128),Z3763⟩,⟨(R Z964 u81 81),Z1955,Z2872,Z3934⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4138,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1215,(R u98 Z2151 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u11 (R u1 Z421 1) 11),Z1406,Z2362,Z3589⟩,⟨Z698,(R Z1794 u97 97),Z2636,Z3830⟩,⟨(R u82 Z1009 82),Z2011,(R Z2909 u128 128),Z3958⟩⟩,⟨⟨(R u65 Z225 65),Z1234,Z2224,Z3328⟩,⟨(R u15 (R u11 Z517 11) 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2381,Z3635⟩,⟨Z818,(R u98 Z1841 98),Z2680,Z3875⟩,⟨Z1076,Z2043,(R (R Z2964 u123 123) u125 125),Z4048⟩⟩,⟨⟨Z287,Z1277,(R Z2297 u61 61),Z3451⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z1617,(R u127 Z2422 127),Z3704⟩,⟨Z924,(R u34 Z1916 34),(R (R Z2776 u50 50) u53 53),Z3908⟩,⟨Z1129,Z2062,Z3004,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1192,(R Z2115 u97 97),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128)⟩,⟨Z388,(R (R (R Z1388 u75 75) u92 92) u95 95),Z2339,Z3540⟩,⟨Z663,Z1763,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3774⟩,⟨Z970,(R (R Z1983 u7 7) u55 55),(R (R Z2881 u55 55) u64 64),Z3938⟩⟩,⟨⟨⟨Z175,Z4154,Z175,Z175⟩,Z1222,(R u98 Z2163 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z440 65),Z1418,Z2367,Z3601⟩,⟨Z712,(R u34 Z1800 34),(R Z2646 u123 123),Z3837⟩,⟨Z1025,Z2020,Z2921,Z4024⟩⟩,⟨⟨(R u65 Z232 65),Z1247,Z2230,Z3339⟩,⟨(R u15 (R u11 Z525 11) 15),Z1503,(R u63 Z2390 63),Z3651⟩,⟨Z822,Z1867,Z2690,Z3883⟩,⟨(R u18 Z1088 18),Z2047,Z2969,Z4054⟩⟩,⟨⟨(R Z298 u66 66),(R Z1286 u81 81),Z2303,Z3462⟩,⟨(R u15 Z619 15),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2456 u64 64),Z3729⟩,⟨Z937,(R u34 Z1923 34),Z2795,Z3914⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2076,(R Z3015 u114 114),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4127,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1200,(R u34 Z2122 34),Z3195⟩,⟨Z401,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2344,Z3546⟩,⟨(R Z667 u79 79),Z1778,Z2598,Z3794⟩,⟨(R u18 Z981 18),Z2002,Z2889,Z3946⟩⟩,⟨⟨⟨Z187,(R (R Z4158 u53 53) u117 117),Z187,Z187⟩,Z1226,(R u11 Z2179 11),Z3318⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),Z2371,Z3615⟩,⟨(R Z721 u94 94),(R u34 Z1811 34),Z2655,Z3858⟩,⟨Z1051,Z2028,(R (R Z2938 u59 59) u61 61),Z4035⟩⟩,⟨⟨(R u65 Z239 65),(R Z1260 u17 17),Z2236,Z3355⟩,⟨(R u15 (R u11 Z531 11) 15),Z1513,(R u63 (R u15 Z2398 15) 63),Z3684⟩,⟨(R Z827 u79 79),Z1893,(R Z2694 u114 114),Z3895⟩,⟨(R u18 Z1095 18),Z2054,(R Z2990 u50 50),(R (R Z4060 u53 53) u117 117)⟩⟩,⟨⟨Z333,(R u18 Z1299 18),Z2311,Z3467⟩,⟨Z628,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2461 u16 16) u64 64),Z3739⟩,⟨Z949,(R u98 Z1937 98),(R u127 Z2837 127),Z3918⟩,⟨Z1159,(R Z2089 u33 33),Z3085,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1211,(R u34 Z2132 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z405,Z1400,Z2357,Z3575⟩,⟨Z679,Z1789,Z2623,Z3816⟩,⟨(R u82 Z997 82),Z2007,Z2901,Z3952⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4162,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1230,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3323⟩,⟨Z498,Z1490,Z2377,Z3619⟩,⟨Z814,(R u98 Z1828 98),(R Z2670 u50 50),Z3866⟩,⟨(R (R Z1071 u81 81) u117 117),Z2039,Z2958,Z4041⟩⟩,⟨⟨Z276,Z1267,Z2243,Z3399⟩,⟨(R u11 Z574 11),Z1519,(R u127 Z2411 127),Z3690⟩,⟨(R u82 Z907 82),(R (R Z1904 u97 97) u117 117),(R Z2699 u114 114),Z3902⟩,⟨(R u82 Z1114 82),Z2058,Z2995,Z4067⟩⟩,⟨⟨(R Z348 u79 79),(R u82 Z1322 82),(R Z2326 u125 125),Z3493⟩,⟨(R u15 Z633 15),(R u98 Z1736 98),(R (R Z2482 u108 108) u128 128),Z3758⟩,⟨Z960,(R u98 Z1944 98),(R u127 Z2850 127),Z3928⟩,⟨(R Z1179 u95 95),Z2097,(R (R Z3092 u59 59) u64 64),Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
