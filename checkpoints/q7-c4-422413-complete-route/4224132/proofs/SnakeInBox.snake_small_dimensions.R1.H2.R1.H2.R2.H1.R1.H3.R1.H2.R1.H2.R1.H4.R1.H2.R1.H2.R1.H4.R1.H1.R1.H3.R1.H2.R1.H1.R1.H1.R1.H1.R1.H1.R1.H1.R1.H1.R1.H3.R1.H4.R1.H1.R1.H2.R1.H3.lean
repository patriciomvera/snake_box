import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2106565 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 6510223437) (lf 3309875) (lf 141841429446674)) (node (lf 1286173) (lf 122060556288154) (lf 3375481) (lf 1286173)) (node (lf 16174686353) (lf 16040878283) (lf 12886327360) (lf 16174686353)) (node (lf 105565801365660) (lf 136905641238745) (lf 133056342933606) (lf 105565801365660))) (node (node (lf 42334217805837) (lf 14430134419) (lf 3547567) (lf 42334217805837)) (node (lf 811043) (lf 1135028616360984732) (lf 12214992950) (lf 811043)) (node (lf 7852236853) (lf 1974511) (lf 126456051843126) (lf 7852236853)) (node (lf 1679561) (lf 8389501021) (lf 1679561) (lf 1679561))) (node (node (lf 12013756563) (lf 9003002018649834406036) (lf 3424599) (lf 12013756563)) (node (lf 1515687) (lf 1892455) (lf 105563317338136) (lf 1515687)) (node (lf 66524279119897) (lf 7852679267) (lf 117660629778496) (lf 66524279119897)) (node (lf 14027399367) (lf 3187075) (lf 14027399367) (lf 14027399367))) (node (node (lf 963853893275631750) (lf 136903762043033) (lf 3424615) (lf 963853893275631750)) (node (lf 4094042157) (lf 13282160193960349040712) (lf 126454307012636) (lf 4094042157)) (node (lf 103916399648923) (lf 66528306159669) (lf 14362124374) (lf 103916399648923)) (node (lf 6241787981) (lf 3391773) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 9799024774) (lf 62128917192777) (lf 3473719) (lf 9799024774)) (node (lf 8117414157133615939732) (lf 68725987057749) (lf 3506553) (lf 8117414157133615939732)) (node (lf 92487031319405306755432466) (lf 130857723052202) (lf 1425509) (lf 92487031319405306755432466)) (node (lf 175926223011888) (lf 136905574121656) (lf 136355548954736) (lf 175926223011888))) (node (node (lf 936836693155217544) (lf 1744981) (lf 3342661) (lf 936836693155217544)) (node (lf 161635054706722) (lf 23623114844) (lf 14362476630) (lf 161635054706722)) (node (lf 1396146674501730326) (lf 1958063) (lf 138550679928886) (lf 1396146674501730326)) (node (lf 1630279) (lf 14020088509751603462204) (lf 1630279) (lf 1630279))) (node (node (lf 116558702747794) (lf 188022327394326) (lf 3318163) (lf 116558702747794)) (node (lf 1515657) (lf 1612345298024710182) (lf 131951596797976) (lf 1515657)) (node (lf 16711622839) (lf 7718199347) (lf 131954281152576) (lf 16711622839)) (node (lf 14564335817) (lf 3326211) (lf 14564335817) (lf 14564335817))) (node (node (lf 7969822186296669536392) (lf 14967087315) (lf 3244397) (lf 7969822186296669536392)) (node (lf 130853696299174) (lf 136904835915977) (lf 1425443) (lf 130853696299174)) (node (lf 103366643826842) (lf 139104933028083) (lf 136353804124246) (lf 103366643826842)) (node (lf 14832738507) (lf 3473695) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 13356032135) (lf 1728595) (lf 3391803) (lf 13356032135)) (node (lf 88521223381137) (lf 68725987057693) (lf 3309947) (lf 88521223381137)) (node (lf 133603213598867) (lf 68727060930637) (lf 16644423800) (lf 133603213598867)) (node (lf 106115489988768) (lf 1024115) (lf 138555109113976) (lf 106115489988768))) (node (node (lf 1812111379) (lf 6241820693) (lf 3391821) (lf 1812111379)) (node (lf 12282290311) (lf 1859683) (lf 16107307120) (lf 12282290311)) (node (lf 101167352037526) (lf 1657386792527921200) (lf 12483035194) (lf 101167352037526)) (node (lf 127008023060679) (lf 139104127525053) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 5838675991) (lf 999917878962176198) (lf 3473761) (lf 5838675991)) (node (lf 1400875) (lf 127008828350631) (lf 10469269532) (lf 1400875)) (node (lf 136902151184537) (lf 134706483585203) (lf 14362001475) (lf 136902151184537)) (node (lf 15638012041) (lf 3514795) (lf 15638012041) (lf 15638012041))) (node (node (lf 3959660571) (lf 14832787611) (lf 3457393) (lf 3959660571)) (node (lf 12953460911) (lf 16175145161) (lf 14362001443) (lf 12953460911)) (node (lf 35738222026805) (lf 136355885498580) (lf 16241279072) (lf 35738222026805)) (node (lf 15906513101) (lf 3195173) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 13624254603) (lf 12470512450370236071954) (lf 3440961) (lf 13624254603)) (node (lf 105563922071704) (lf 14832738461) (lf 10201727000) (lf 105563922071704)) (node (lf 133053390676114) (lf 16980517101) (lf 12214362166) (lf 133053390676114)) (node (lf 680003) (lf 2072701) (lf 680003) (lf 680003))) (node (node (lf 12013707411) (lf 16443416787) (lf 3490127) (lf 12013707411)) (node (lf 127005875364007) (lf 827491) (lf 10200834072) (lf 127005875364007)) (node (lf 66524816023607) (lf 1085498367919587504) (lf 133053390143546) (lf 66524816023607)) (node (lf 117661167575174) (lf 139104060407996) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 5838921751) (lf 136903762043093) (lf 3162467) (lf 5838921751)) (node (lf 11745452171) (lf 1071983720075411622) (lf 105563585773596) (lf 11745452171)) (node (lf 4094124059) (lf 134156727763122) (lf 16241279043) (lf 4094124059)) (node (lf 1663115) (lf 3522841) (lf 1663115) (lf 1663115))) (node (node (lf 10537361547) (lf 14966939803) (lf 3359091) (lf 10537361547)) (node (lf 132504104607919) (lf 16040960171) (lf 16643981347) (lf 132504104607919)) (node (lf 106115557187741) (lf 206716307144808) (lf 16241279077) (lf 106115557187741)) (node (lf 663623) (lf 3162407) (lf 663623) (lf 663623))))) (node (node (node (node (lf 1138823) (lf 6510223433) (lf 3326259) (lf 1138823)) (node (lf 33537051025429) (lf 120960373571738) (lf 3424633) (lf 33537051025429)) (node (lf 132504104607889) (lf 15235375275) (lf 1425475) (lf 132504104607889)) (node (lf 138551351550108) (lf 136905641107641) (lf 136354877866086) (lf 138551351550108))) (node (node (lf 112159850864778) (lf 133605092909203) (lf 3178821) (lf 112159850864778)) (node (lf 1315106070263595042) (lf 1827031) (lf 12483428410) (lf 1315106070263595042)) (node (lf 1499191) (lf 16175194343) (lf 131953610063926) (lf 1499191)) (node (lf 1745097) (lf 8389500989) (lf 1745097) (lf 1745097))) (node (node (lf 14161240211) (lf 1761367) (lf 3473751) (lf 14161240211)) (node (lf 1908903) (lf 1612345848116297798) (lf 117657945423896) (lf 1908903)) (node (lf 66524816023577) (lf 7852679251) (lf 12885688384) (lf 66524816023577)) (node (lf 14564270279) (lf 3227907) (lf 14564270279) (lf 14564270279))) (node (node (lf 963870385950048390) (lf 136903762026649) (lf 3457383) (lf 963870385950048390)) (node (lf 7315267629) (lf 136905372803303) (lf 131951865233436) (lf 7315267629)) (node (lf 103916399583387) (lf 68727597867093) (lf 126458199326806) (lf 103916399583387)) (node (lf 7315529805) (lf 3359007) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 13355786375) (lf 132505178579089) (lf 3506487) (lf 13355786375)) (node (lf 8117414155484147122316) (lf 53332555767837) (lf 3539321) (lf 8117414155484147122316)) (node (lf 102816619585683) (lf 129757540335786) (lf 15436464230) (lf 102816619585683)) (node (lf 175926222979120) (lf 136905573990584) (lf 138554572243056) (lf 175926222979120))) (node (node (lf 936845489248239752) (lf 6241820755) (lf 3162443) (lf 936845489248239752)) (node (lf 12282355879) (lf 193520556802128) (lf 1179744) (lf 12282355879)) (node (lf 1396146124410372118) (lf 16040911023) (lf 105565599039546) (lf 1396146124410372118)) (node (lf 5839069255) (lf 139104664527069) (lf 5839069255) (lf 5839069255))) (node (node (lf 1237015) (lf 1540278906820018198) (lf 3375457) (lf 1237015)) (node (lf 1908921) (lf 128108608643271) (lf 133051108442136) (lf 1908921)) (node (lf 136901614297241) (lf 13651113095330339110962) (lf 133053792796736) (lf 136901614297241)) (node (lf 15638077641) (lf 3350935) (lf 15638077641) (lf 15638077641))) (node (node (lf 7969822190145161560200) (lf 14967087307) (lf 3342701) (lf 7969822190145161560200)) (node (lf 130853629149350) (lf 16712016103) (lf 12214255651) (lf 130853629149350)) (node (lf 103366643761306) (lf 136905641320661) (lf 138552827412566) (lf 103366643761306)) (node (lf 15906480331) (lf 3490079) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 110510650499207) (lf 63227757764691) (lf 3350935) (lf 110510650499207)) (node (lf 106113677893785) (lf 16980353237) (lf 3375485) (lf 106113677893785)) (node (lf 102266796662930) (lf 68727060930605) (lf 16912859260) (lf 102266796662930)) (node (lf 106115221553312) (lf 1024059) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 3422724115) (lf 7852433429) (lf 3359055) (lf 3422724115)) (node (lf 15503646887) (lf 13060808269526108487714) (lf 16241524850) (lf 15503646887)) (node (lf 100617260679318) (lf 1657386792527724592) (lf 12483076154) (lf 100617260679318)) (node (lf 118210990497927) (lf 139104597410012) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 47832447000599) (lf 999917878962176150) (lf 3490145) (lf 47832447000599)) (node (lf 163830185680930) (lf 1071984270166999238) (lf 11678220316) (lf 163830185680930)) (node (lf 16711622809) (lf 133605898215603) (lf 786499) (lf 16711622809)) (node (lf 1663051) (lf 3547567) (lf 1663051) (lf 1663051))) (node (node (lf 3959644179) (lf 14832722075) (lf 3482023) (lf 3959644179)) (node (lf 11879702673) (lf 16712016073) (lf 15435874339) (lf 11879702673)) (node (lf 35738222026797) (lf 138554908754132) (lf 16643981408) (lf 35738222026797)) (node (lf 15906611405) (lf 3227941) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 11476885643) (lf 14430150867) (lf 3473729) (lf 11476885643)) (node (lf 319523) (lf 16980353181) (lf 10470162460) (lf 319523)) (node (lf 7852171315) (lf 16175177933) (lf 117659958689846) (lf 7852171315)) (node (lf 811075) (lf 8389566573) (lf 811075) (lf 811075))) (node (node (lf 10403111059) (lf 14832836821) (lf 3277139) (lf 10403111059)) (node (lf 127005338427527) (lf 860261) (lf 11678187544) (lf 127005338427527)) (node (lf 66524279136281) (lf 1085498367919390896) (lf 136351925076026) (lf 66524279136281)) (node (lf 126457260597382) (lf 1958111) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 100615582834835) (lf 119311441764505) (lf 3309923) (lf 100615582834835)) (node (lf 12550758539) (lf 1908841) (lf 117658213859356) (lf 12550758539)) (node (lf 3959840795) (lf 133605831098546) (lf 16643981379) (lf 3959840795)) (node (lf 1679437) (lf 3244315) (lf 1679437) (lf 1679437))) (node (node (lf 12550643867) (lf 14161633435) (lf 3309941) (lf 12550643867)) (node (lf 132503030849681) (lf 15906660555) (lf 16912449571) (lf 132503030849681)) (node (lf 139101174472891) (lf 1693419988130267192) (lf 16643981413) (lf 139101174472891)) (node (lf 614471) (lf 3211559) (lf 614471) (lf 614471))))) (node (node (node (node (lf 1204359) (lf 7584096337) (lf 3359031) (lf 1204359)) (node (lf 51131384569883) (lf 122059885199514) (lf 3449251) (lf 51131384569883)) (node (lf 1466419) (lf 130857723248842) (lf 14362722390) (lf 1466419)) (node (lf 35738222010417) (lf 136904835801273) (lf 138553901154406) (lf 35738222010417))) (node (node (lf 112160656171146) (lf 16309182611) (lf 3260741) (lf 112160656171146)) (node (lf 1368103) (lf 193520556802128) (lf 12886081600) (lf 1368103)) (node (lf 1396146674501828646) (lf 16175194287) (lf 133053121708086) (lf 1396146674501828646)) (node (lf 1745101) (lf 8389369917) (lf 1745101) (lf 1745101))) (node (node (lf 14161436819) (lf 188022327492678) (lf 3490135) (lf 14161436819)) (node (lf 1515697) (lf 1612345848116297766) (lf 10201333784) (lf 1515697)) (node (lf 12953526455) (lf 7852679219) (lf 12885729344) (lf 12953526455)) (node (lf 15638012103) (lf 3260675) (lf 15638012103) (lf 15638012103))) (node (node (lf 1261038683667218452) (lf 136903761928345) (lf 3506535) (lf 1261038683667218452)) (node (lf 1071953480082866342) (lf 132506789404873) (lf 133051376877596) (lf 1071953480082866342)) (node (lf 102816351084699) (lf 68727597867061) (lf 131955757547606) (lf 102816351084699)) (node (lf 100344827939109294114947084) (lf 3408159) (lf 100344827939109294114947084) (lf 100344827939109294114947084)))) (node (node (node (lf 11208417415) (lf 132505178546321) (lf 3522871) (lf 11208417415)) (node (lf 221207) (lf 68725987057741) (lf 3187075) (lf 221207)) (node (lf 133603213631667) (lf 130857051963562) (lf 16107552880) (lf 133603213631667)) (node (lf 106115490054320) (lf 1121530463204868280) (lf 136355683172466) (lf 106115490054320))) (node (node (lf 936845490254913672) (lf 7852433491) (lf 3293515) (lf 936845490254913672)) (node (lf 11745419399) (lf 23623114832) (lf 1179749) (lf 11745419399)) (node (lf 101167352135846) (lf 1974385) (lf 12482797626) (lf 101167352135846)) (node (lf 6912811079) (lf 139104664527037) (lf 6912811079) (lf 6912811079))) (node (node (lf 1677910035) (lf 119311441748167) (lf 3408225) (lf 1677910035)) (node (lf 1908873) (lf 128108608643239) (lf 136349643374616) (lf 1908873)) (node (lf 12953526425) (lf 134706483716307) (lf 136352327729216) (lf 12953526425)) (node (lf 15638143177) (lf 3449251) (lf 15638143177) (lf 15638143177))) (node (node (lf 1269787) (lf 14967087259) (lf 3285391) (lf 1269787)) (node (lf 1450033) (lf 136905372803273) (lf 12482723875) (lf 1450033)) (node (lf 102816283967642) (lf 139104664576213) (lf 15435874400) (lf 102816283967642)) (node (lf 13758980237) (lf 3522847) (lf 13758980237) (lf 13758980237)))) (node (node (node (lf 10268778631) (lf 47834460741651) (lf 3375425) (lf 10268778631)) (node (lf 106113677893777) (lf 14832803997) (lf 3416479) (lf 106113677893777)) (node (lf 133053390700723) (lf 62129722466349) (lf 102266795671606) (lf 133053390700723)) (node (lf 581699) (lf 942139) (lf 581699) (lf 581699))) (node (node (lf 5570224147) (lf 14564368595) (lf 3440975) (lf 5570224147)) (node (lf 15503515783) (lf 16309346531) (lf 16644178040) (lf 15503515783)) (node (lf 1515577) (lf 1657386792259289136) (lf 126456320278586) (lf 1515577)) (node (lf 127007083520135) (lf 139104597409980) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 3691175955) (lf 999917878962077846) (lf 3514795) (lf 3691175955)) (node (lf 102816082649227) (lf 1071984270166999206) (lf 100066027552796) (lf 102816082649227)) (node (lf 1531963) (lf 134156727894226) (lf 15435874371) (lf 1531963)) (node (lf 181424519471170) (lf 3424537) (lf 181424519471170) (lf 181424519471170))) (node (node (lf 1270046982634954770) (lf 14967005387) (lf 3506545) (lf 1270046982634954770)) (node (lf 16174686383) (lf 16040960227) (lf 16107044899) (lf 16174686383)) (node (lf 35738222026781) (lf 138555110105300) (lf 16912449632) (lf 35738222026781)) (node (lf 14832738445) (lf 3309861) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 13624369291) (lf 16309199059) (lf 3506497) (lf 13624369291)) (node (lf 352291) (lf 139103053717661) (lf 1179683) (lf 352291)) (node (lf 7852204085) (lf 16980484301) (lf 12214599734) (lf 7852204085)) (node (lf 696397) (lf 8389566557) (lf 696397) (lf 696397))) (node (node (lf 12013723795) (lf 16443449557) (lf 3342675) (lf 12013723795)) (node (lf 127005875298439) (lf 893029) (lf 100065759117336) (lf 127005875298439)) (node (lf 35737953542169) (lf 1085498367650955440) (lf 138550948364346) (lf 35737953542169)) (node (lf 1646665) (lf 1949918) (lf 1646665) (lf 1646665))) (node (node (lf 100615582834823) (lf 136903762043081) (lf 3342691) (lf 100615582834823)) (node (lf 102266259726474) (lf 66528037642343) (lf 10469769244) (lf 102266259726474)) (node (lf 11584825526706189451290) (lf 2007157) (lf 16912449603) (lf 11584825526706189451290)) (node (lf 6241755211) (lf 3277083) (lf 6241755211) (lf 6241755211))) (node (node (lf 12550627475) (lf 122060556353738) (lf 3342709) (lf 12550627475)) (node (lf 12953460881) (lf 15906660523) (lf 12215238710) (lf 12953460881)) (node (lf 139100906021021) (lf 206716307144760) (lf 16912449637) (lf 139100906021021)) (node (lf 183623811153990) (lf 3309863) (lf 183623811153990) (lf 183623811153990))))) (node (node (node (node (lf 1204363) (lf 62128917192781) (lf 3424567) (lf 1204363)) (node (lf 10478164998020038606860) (lf 1810525) (lf 3473785) (lf 10478164998020038606860)) (node (lf 63225878470707) (lf 130857723248810) (lf 1425504) (lf 63225878470707)) (node (lf 175926223011896) (lf 136905574121688) (lf 133057014022256) (lf 175926223011896))) (node (node (lf 792721505079361672) (lf 1089988771796639890) (lf 3293509) (lf 792721505079361672)) (node (lf 161631833481250) (lf 193520556802128) (lf 1179715) (lf 161631833481250)) (node (lf 1396146674501828630) (lf 1958119) (lf 136351656640566) (lf 1396146674501828630)) (node (lf 14228750536) (lf 68727329366109) (lf 14228750536) (lf 14228750536))) (node (node (lf 86321931657363) (lf 188022327492630) (lf 3539287) (lf 86321931657363)) (node (lf 1908913) (lf 1612345848116068390) (lf 126454038577176) (lf 1908913)) (node (lf 12416639129) (lf 64329148424243) (lf 126456722931776) (lf 12416639129)) (node (lf 13490512009) (lf 3293443) (lf 13490512009) (lf 13490512009))) (node (node (lf 1261038683667218440) (lf 977398781112287384) (lf 3309929) (lf 1261038683667218440)) (node (lf 130853696299178) (lf 16175145191) (lf 138548935098396) (lf 130853696299178)) (node (lf 103366643826858) (lf 112434676543674628493180980) (lf 133055269191766) (lf 103366643826858)) (node (lf 14027432139) (lf 3440927) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 13355901063) (lf 114912656949392) (lf 3359035) (lf 13355901063)) (node (lf 19193348118) (lf 53332555702301) (lf 3219847) (lf 19193348118)) (node (lf 133602945163411) (lf 1941613) (lf 16241770610) (lf 133602945163411)) (node (lf 106115490054304) (lf 136904768684216) (lf 138554706460786) (lf 106115490054304))) (node (node (lf 1204243) (lf 7852499029) (lf 3342667) (lf 1204243)) (node (lf 15503581351) (lf 193520556802128) (lf 15436218470) (lf 15503581351)) (node (lf 101167352135830) (lf 1657386792527921232) (lf 117660227125306) (lf 101167352135830)) (node (lf 6912925767) (lf 139104664395965) (lf 6912925767) (lf 6912925767))) (node (node (lf 3691192343) (lf 122609976631495) (lf 3440993) (lf 3691192343)) (node (lf 1044936280432230536) (lf 131407143526567) (lf 138548666662936) (lf 1044936280432230536)) (node (lf 16711688377) (lf 134706483716275) (lf 138551351017536) (lf 16711688377)) (node (lf 14564270217) (lf 3482023) (lf 14564270217) (lf 14564270217))) (node (node (lf 1946378259) (lf 14832787659) (lf 3375473) (lf 1946378259)) (node (lf 62126769446957) (lf 16712081641) (lf 12885426211) (lf 62126769446957)) (node (lf 1548349) (lf 139104933028053) (lf 16107044960) (lf 1548349)) (node (lf 14832771277) (lf 3178789) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 10268844169) (lf 63227757748243) (lf 3408193) (lf 10268844169)) (node (lf 106113677861009) (lf 16980353229) (lf 3383707) (lf 106113677861009)) (node (lf 133053122240658) (lf 13429788191944442740780) (lf 105565330604086) (lf 133053122240658)) (node (lf 614467) (lf 207816020082746) (lf 614467) (lf 614467))) (node (node (lf 5570256915) (lf 14832804051) (lf 3457359) (lf 5570256915)) (node (lf 100617059360903) (lf 16242229475) (lf 16912613500) (lf 100617059360903)) (node (lf 35737953558553) (lf 1085498367919587536) (lf 131953878499386) (lf 35737953558553)) (node (lf 127008023044231) (lf 139104597278908) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 5838659603) (lf 999917328870719638) (lf 3539297) (lf 5838659603)) (node (lf 12550791339) (lf 1071984270166769830) (lf 102265050841116) (lf 12550791339)) (node (lf 4094124083) (lf 134156727894194) (lf 16107044931) (lf 4094124083)) (node (lf 1679563) (lf 3490073) (lf 1679563) (lf 1679563))) (node (node (lf 10537361555) (lf 14967005339) (lf 3539313) (lf 10537361555)) (node (lf 106114751783057) (lf 16040960203) (lf 16241279011) (lf 106114751783057)) (node (lf 68723839311931) (lf 66528306077753) (lf 15435874405) (lf 68723839311931)) (node (lf 15906480269) (lf 3326245) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 13624500363) (lf 16309215443) (lf 3522881) (lf 13624500363)) (node (lf 417827) (lf 139103053652125) (lf 1425552) (lf 417827)) (node (lf 4094074901) (lf 138554573168844) (lf 12214640694) (lf 4094074901)) (node (lf 11953940565911115726914) (lf 8389566525) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 14161207443) (lf 16443482325) (lf 3359063) (lf 14161207443)) (node (lf 1450151) (lf 958565) (lf 102264782405656) (lf 1450151)) (node (lf 66524816023605) (lf 1990771) (lf 12885450816) (lf 66524816023605)) (node (lf 5436416009) (lf 3162371) (lf 5436416009) (lf 5436416009))) (node (node (lf 118209782145171) (lf 119311441666201) (lf 3359079) (lf 118209782145171)) (node (lf 3020251149) (lf 62129454243913) (lf 10469810204) (lf 3020251149)) (node (lf 103916399648939) (lf 68727597867123) (lf 14362083414) (lf 103916399648939)) (node (lf 7315497035) (lf 3326235) (lf 7315497035) (lf 7315497035))) (node (node (lf 12550627467) (lf 122060556353690) (lf 3252619) (lf 12550627467)) (node (lf 16174817457) (lf 15906463915) (lf 12483674170) (lf 16174817457)) (node (lf 139101174472861) (lf 206716307046456) (lf 131956831289446) (lf 139101174472861)) (node (lf 1712209) (lf 3309867) (lf 1712209) (lf 1712209))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f215ec2bd062d 0x7240d34593840a 0x165e24b845e8b2b 0x10541f1c49707c5) (w 0x15b416e85728b33 0x107e1e9841e8b37 0x120a2cec06d02d1 0x168620c859f890a)) (q (w 0xfb41be83d30915 0x169615a82d28b47 0x113a2d3c25f034d 0x120e24185a9890a) (w 0x16b61be85ab855a 0x112a2d7c2dd06f1 0x125c24045b187c6 0x16d624b844a8b67))) (q (q (w 0x16bc16185970901 0x125c20745b785ba 0x16e61e78462881f 0x4cc2ddc0c1025d) (w 0x16fe2d984048b7b 0x11ba0f3c1e70b29 0x120c1be45c1892e 0xf4e1e983ec8b87)) (q (w 0xc5c1f9847f08d1 0xfb606b80ea862f 0xfce02e80b70261 0x5aa234c34d0609) (w 0x16c09745c580da 0x172622582ac8b8f 0x4922e5c1110011 0x170422f41258272)))) (q (q (q (w 0x16760b7859c8b83 0xb522e6c319066d 0xc6418245cf8172 0x174e22a84528ba3) (w 0x11cc21b45d5883a 0x10e622a8438886f 0xaaa1e6c3cd080d 0x125420844078b62)) (q (w 0x96e12d85a68823 0x6222d3c21f04a1 0x125c20245d78baa 0x176e2d0837c8bb3) (w 0x102a2eec5d90829 0x121422045df87a2 0x9242f1c3e70bc3 0x179e24b843e8bcb))) (q (q (w 0xf341f345e98902 0x146c09c85688bd7 0xa5c0d345ed8a82 0x17c62f3844a8bdf) (w 0x15ca1e8c3d107d5 0xfae28e85430272 0xfda2f9c423033d 0xe2a1e5c0a30796)) (q (w 0x35c07243f786d2 0x17de06b83088beb 0xc1a18bc3170145 0x125c21945f9856a) (w 0xe1a2fec44b0bf7 0x121421a45ff86d2 0x2e419582d68c03 0x181605c80ea8c07))))) (q (q (q (q (w 0x181e1dd80d501d5 0x138206ac0d501cd 0x4ba270c53500e2 0x11c2304c05b0216) (w 0x125c23c43cf879e 0xabe24182ae88e3 0xfbc23cc48d077d 0xdea305c0a30002)) (q (w 0xefc000460d85b6 0x16fc1bf43bf8782 0x4e426643c18252 0x4e4280460f826e) (w 0xdf2309c4fd0c23 0xabe15786158276 0x185e00d801d0619 0xeca30cc2dd06fd))) (q (q (w 0x5bc1db461b86ba 0xc641d9461d86ba 0x17be14985ee8c3f 0x1774093462184fa) (w 0x9c40b545dd830e 0x188e05f80e684e3 0xaa312c3710765 0xb6c161462781e6)) (q (w 0x10ae246842a8c53 0xa12315c13b0a99 0x1214230462d843e 0x3400882568c5f) (w 0x18ce11d81a68c63 0xcea2d9c5b30865 0x69a31ac337018e 0xe2a0e7c23d039e)))) (q (q (q (w 0xa1231bc3870196 0x11e4211463983b2 0xdd2211c19f0002 0x3140c74479875e) (w 0x434099463b8322 0x18f6086816c8267 0xaa231fc23d0765 0x115423a45d78bae)) (q (w 0x190e10f82528c83 0x191614b81d70501 0x17e2323c23f06a9 0x178c12345f9864e) (w 0xbec1aa45e3811e 0x16c415446498766 0x1b4143808f0c97 0x87c151862d04fa))) (q (q (w 0xa140f4827e8c9b 0x1946028808e8c9f 0xd52329c10d06b5 0x176c0c34655856a) (w 0xb6c1ae83788bb7 0xce232bc2d306aa 0x17c4156465981fe 0x63a32ec2490cb7)) (q (w 0xb6c19e465f8126 0x50c0c5837f01da 0x198e2d882ac8cc3 0xdfa332c071011d) (w 0x17922d5c2dd0b56 0x3aa333c65100a2 0xc7418246238c46 0x190632084528cd3)))))) (q (q (q (q (q (w 0xb7e16f8209065d 0xeec335c1d90619 0x36c089466d856a 0x1c15a866d06b6) (w 0xab42fe81fc8cdf 0x177e2ef84448bfb 0x17ac0934671824e 0xaa2339c08f0bd7)) (q (w 0x9242d4c4410b52 0x6bc33bc0590ceb 0xa0c2828507050e 0x13f4337850b0546) (w 0x19ee331808e8cf3 0x23a33ec205065d 0x19fe02c85e58bca 0x14140d7850500da))) (q (q (w 0x142c33c84fd0546 0x36c31e466f8cde 0x19e617382d48c7b 0xd541b6831f0166) (w 0x1a061dd81a5056a 0x144a341c2030559 0xa0c14986858726 0x18f4344c4ff0d0f)) (q (w 0x29c164468b8cde 0x914222845508ca 0x104c1fe843d0432 0x41e383c90892) (w 0x1794274850300ae 0xcfc28281af00da 0xc3415881230452 0x1a0428583bb0036)))) (q (q (q (w 0x76433782a30d16 0xd6c17e816c8cdf 0x13fa340c6890b96 0x144c03e86898726) (w 0x1a04020835906da 0x1a22340c66f0012 0xdb4289835b0b96 0x19bc34082fb06aa)) (q (w 0x2c40a381308cdf 0x1a2e015849e8d03 0x19061548641065d 0x2c4099468d840a) (w 0x10a6214819e8d1f 0x4b403d81450305 0x340b3816d06da 0x43434782fd06b2))) (q (q (w 0xdb434241458ca6 0x1a0602e86808307 0x1a1c03686670976 0x6bc27e814509fe) (w 0x1b404741458a0a 0x1a1e14382a88d0b 0xa0a32fc17f0cbd 0x112c1f386870d0a)) (q (w 0x10fc2208497090a 0x6bc0a280590492 0x19bc15185070a0a 0x60c27f41458a16) (w 0x134a0c1c3550ca6 0xea4309829102f2 0x125c240849306fa 0x5ac124816f087e))))) (q (q (q (q (w 0x60c27e811300b2 0x9e42828507035e 0xdb428885130546 0xd541ad835d06d6) (w 0x142c0a282fb05fe 0x5163378005061e 0xdb418f80b50cf1 0x5140d282b506aa)) (q (w 0x101205ac3bb0cde 0x49c15481458b6a 0x14c32e4179809e 0xd5417a83bc8307) (w 0xcbc2e082c285eb 0x11121d4c2dd040a 0x36c2e5440588aa 0x44c00380dc8883))) (q (q (w 0x17060dd82508927 0x1032337c0970325 0x3c129440d8842 0x8fc17a400f84a2) (w 0xef217ac0b504fa 0x2d417a867985ee 0x9242398442816b 0x5960b280dc85eb)) (q (w 0x1702343c40d0255 0x81415545c1801e 0xb2417a84628d1f 0x4b409780a50096) (w 0x6c0b242f58292 0x134a0b2c35b061a 0x16433d469180f6 0x434344469380da)))) (q (q (q (w 0x1414283869309fa 0xbd434984fc8d2b 0xac41d485110d2a 0x141c0d7820502ca) (w 0xa0c1dd82a30a0a 0x7cc0f5830f04fa 0x142c18e85130a1a 0x59605a81a70636)) (q (w 0x4405984410925 0xdd417582d305aa 0xc9c1aa835b061a 0x7ac18e8165056a) (w 0x91205ac0b5034e 0x5960d782050cb6 0x143428580b50422 0x141410e81a70636))) (q (q (w 0x110628380b5043e 0xb0a249c059011d 0x314098469385ba 0xb54060838e8d2b) (w 0x2cc16a469785d6 0x1a6e19383bc8d33 0x440dc469d8882 0x1a7e169801185aa)) (q (w 0xb4c350c0c305b1 0x81416d832e8d47 0x10fc24b846f0d3e 0x1a741278505048a) (w 0x143405a8211061e 0xad419386a30352 0x69a127c5070882 0x2d4127831b043a))))))) (q (q (q (q (q (q (w 0x93e1b483b2816b 0x6ec12b804b0c99 0x13c09984fc887f 0x18c427f864d0096) (w 0x98425d843f0726 0x9f42f785130b82 0xa8c28381a703ae 0x1642038684887f)) (q (w 0x75c13e8287040a 0x141428681a70c9e 0x101e21f850709fa 0x144c220c5ef049d) (w 0x52c02e812e8c9b 0x43400486670976 0xe4c27f807f00fa 0x69c327806d0a0a))) (q (q (w 0x142c21f8505035e 0x101e05a864d080e 0x1a7612485f10549 0xa1c14886910505) (w 0x1641c984ff0d3a 0x142c0d7850d040a 0x1a2408682f48d23 0xac40d7869109fa)) (q (w 0x69c0eb8507060a 0x142c05a843f0a0a 0x2d432684070776 0x101e213819e85eb) (w 0xfd41618449035a 0xd941aa80a30562 0x11942d7835d06c6 0xc4c22984550912)))) (q (q (q (w 0x81416e8641054a 0xa1c0eb827c835b 0x13a42818507035a 0x69c0ed850b0a12) (w 0xc4e17a85110a1a 0x186a1b1c37506a9 0x120415285af050e 0x75c31043658896)) (q (w 0xc4e0d383130a26 0xde21b2c3650a25 0xd7415283f58906 0x109e1dc83b5050e) (w 0x112c1b283a70549 0xea42db845f092e 0xac40d782050586 0x14140eb8507060a))) (q (q (w 0xb7418983bb0546 0x2d428682f50a22 0xef217ac1a70a16 0xbbc19b43138642) (w 0x18d4105849e86cb 0x2d40d382f50642 0x10fe0c4850085eb 0xc0431b823b04f9)) (q (w 0x186e03f828488a7 0xef2310c293049d 0xbd41b5835508a6 0x1936028865c88a7) (w 0x81413186898976 0x142c0d7850d0c6e 0xcdc23286288d23 0x197422281ff08aa))))) (q (q (q (q (w 0x98c25d80510492 0x18a602c8126888b 0xe4c27f810d09fa 0x118c2398409020a) (w 0xe2c16d81350586 0x6bc3488445070e 0xa8c28985050a0e 0xac422983bb0c42)) (q (w 0x2d41b5835506b2 0x1432204c2f50a16 0xc8431a44458626 0x164c2d985ae88a7) (w 0x11ce0ff85fc88c7 0x118c28683210c6a 0x74c2e08505035e 0x102428880b504fa))) (q (q (w 0x8fc11e835d0a16 0x19022d9c50705ea 0xc0413e46218622 0xbd411d8355077a) (w 0x1a3c28346918b66 0x125c225827d050e 0xb740d782c308be 0xc042e0850d0a0a)) (q (w 0x1024288850b0642 0x1a442d983550562 0x1a4614983b28b67 0x14322d9c5b30779) (w 0x1882352c50b0d26 0x6b616e81ad040a 0x6b41d483a70b6d 0x180423041ad835e)))) (q (q (q (w 0xea628686a50b26 0x14340d686910a25 0xac428484e90a06 0x144a230c50b06aa) (w 0x16d422f45b78766 0xb6c161845f855a 0x16d6080850b0672 0x118431a81ff041e)) (q (w 0x142c0d281af0a0e 0xac428283bb0a22 0xbd420485b306aa 0x74c1824461816a) (w 0x6bc0d684630562 0x18060e985fc835b 0x1a9e1dd8621860a 0x83c35382b10b69))) (q (q (w 0x6b4286863503fe 0x14242748503035e 0x144c28383bb0a16 0x1414230835d06da) (w 0xbd40d285110b66 0x16cc1518409016a 0xbd60d78592835b 0xde2204c15f01b9)) (q (w 0x1186288869f05b6 0x3c2d9c03d0011 0x120423082a304a6 0x74c2c98433092e) (w 0x7c35181a90a1a 0x10ce0ff82ac803f 0xef415182e70d3d 0x141c11e836b003e)))))) (q (q (q (q (q (w 0x17e41ad835506ba 0xc9c05a82b5060a 0x75c0d3401f835a 0xad4182801f08c3) (w 0x7e0d68327016a 0x176a0d6c5e90489 0x3409644978286 0xe402445b5825e)) (q (w 0x18b6151862c8bf3 0x34a23cc23f08f1 0xaec170409d813a 0xb8615f836681a7) (w 0x4220eac19703a9 0x26c053409f813e 0x4260cc8218814f 0xaca04dc09b0151))) (q (q (w 0xf1c00040a18142 0x8661e480008153 0x2159c3c30001 0xfbc0514001878a) (w 0x28e1f880a286cf 0x7920cfc425033d 0x12441cb41e58862 0xf0e24a83e0872f)) (q (w 0xf520f2c49503c9 0x11541eb43c5890a 0xf2621083d8878f 0xfe21eac48d08b1) (w 0x123c05143d7891a 0xace23f82b28147 0x67a000c46d0001 0x1124216419f88da)))) (q (q (q (w 0x2a622480a887b3 0xf7a1f0c449080d 0x104c20143df8826 0x866209821887df) (w 0x28615c819b0141 0x61a0d6c1ad0b5d 0x107c0c442b982ea 0xdf42f4824687e3)) (q (w 0x100e206812687f3 0xd6a11bc2370c8d 0xef2203c3570472 0x16841bf44138646) (w 0x3b416d818b0843 0xb5a212c33b066e 0x2f4004442d814a 0x112602885e28863))) (q (q (w 0x61a22ac1a903f9 0x14c1fc4459883e 0x11b6187830487f3 0x94223fc1070ce5) (w 0x4ec1fc445588aa 0x61c30e837c87f3 0x111c2f3841f0902 0x3c01d8008890b)) (q (w 0x74004448d84a6 0x3c13e827f0076 0x124610d848f84a6 0xeca24ac36f0c6d) (w 0xd7c2db45a186de 0xb6c19b45b786ba 0x18762e982ac8bd3 0xa7614e829f034d))))) (q (q (q (q (w 0x18fa14fc5d30d1d 0xb94169463f8476 0x7140e083368c8f 0xcec0e583388ce7) (w 0x169619385a48d47 0x40c19e46a785b6 0x1aae15a83628d53 0xc9c356c2b50609)) (q (w 0xdfc08e82e08d5f 0x169428546b186f2 0x1ad605981308d67 0x7f235bc0510975) (w 0x83a35cc1e103ba 0xc8419b83390202 0xb6c31281a3034a 0x14441d9835d06f2))) (q (q (w 0x92401a8108834b 0x86421e420f848a 0x91412480350212 0x2d417285a4806b) (w 0xb9c33985a48d77 0x1ab41b681d7034e 0x1af619183190766 0x10ec00f81bd033d)) (q (w 0x1424122820f0422 0x7a0cfc50f0a06 0x220dec1a7043a 0x40424f443b836a) (w 0xab40ff833b0d7f 0xc640d284890ba6 0xde2360c2870a26 0xbec14140d381a6)))) (q (q (q (w 0x10ce21983368d87 0xe9e19783a706f1 0x1b1618d81d70609 0x187c312823d0921) (w 0x64a363c2a30632 0x7540fe46c98206 0x1b3610282ac8d97 0x123a2e6c3210b99)) (q (w 0x6f2247c2a3043e 0xb9435686cf83ae 0x912368c5a50d76 0x16a60d482110b52) (w 0xa82369c35d0c3d 0xc4a36ac62d00f2 0x175415446d78546 0x68c00f45d5830e))) (q (q (w 0x73412846ab8d56 0x1b6600f81b10b4a 0x7640d081a30da9 0x108a36ac21f003e) (w 0x19ec2fe80570356 0x1ec269828b051e 0x9f413f81d300da 0x13a42818509050e)) (q (w 0x1b7630484308db7 0xb5a31cc07f0c71 0xde409a82db0dba 0x10b409246df86fa) (w 0xdf41bf834505b6 0xa02216c4fd0c26 0x10b2370c07f03b2 0x16ba216c501064e)))))))) (q (q (q (q (q (q (q (w 0x179c2cf82450686 0x1a92371c44b089e 0x6b422183410b72 0xa9436d8211048a) (w 0xc4c28682050dc6 0x144434d850b035e 0x143c1ca84ff0a0a 0x7fc17385cc835b)) (q (w 0xe441dd86c085cf 0x2fc16b46c18a1e 0x17bc17286a30ce6 0xa94227859f034a) (w 0x144c18c82e70d82 0x6b41dd850f0722 0x2cc00b80ce834b 0xb6c076849f028e))) (q (q (w 0x16dc187832f0666 0x1fc0ec8282819f 0x13fc06786de85cf 0xbfc0b545b7872a) (w 0x5ec34283b90506 0x16dc27e842d00b2 0x13fc17383910a26 0x86421742ff872a)) (q (w 0x85c360c6cb0b6f 0xbfc0d482450d72 0x17ec2f383cf0b3e 0x114422783d3081a) (w 0xa1c15684570896 0x1b6e10284e90a06 0xdf409a86dd0261 0x12c02c834309fa)))) (q (q (q (w 0xbfc0d4869d048a 0xf4c1ca84ff05ce 0x112c2f38457081a 0x113c2cf8451079e) (w 0xbf416942ff854a 0xec4197816b05b6 0x51c09746dd861e 0xed412384090096)) (q (w 0x144c36f835d0686 0xe5427f80db0722 0x5ec1b883b48813 0x1b741848409085a) (w 0x13fc1c885130a22 0x1a21b8c50f072a 0xdf409a812f0bf2 0x12c02c834309fa))) (q (q (w 0x70c0e3869d048a 0x9ac13683710352 0xbfc14985ef0536 0x10342f383cf0b3e) (w 0x115c2258451089e 0x141428886db054a 0xeec28783910a26 0x6942868205035a)) (q (w 0x8418a81e4838f 0x50403a8367051e 0x41be85f307ba 0xd0c10b8213077e) (w 0x179c2cf824703f6 0x6ac225844d089e 0x14432e867b055a 0xd2a000c205072a))))) (q (q (q (q (w 0xc340b682b1020a 0x13f406786df01b6 0x91c12280590352 0x179c23883cf0b3e) (w 0xab42258451089e 0x844134827504ee 0x81400084bb038e 0x140c28481a50a1a)) (q (w 0x13fc282851109d2 0x6b41dd850f072a 0x143418c86348003 0x861dd81ff040a) (w 0xab2067c3190c41 0x84067850d0dc6 0x428582b7035e 0x141428881ad0776))) (q (q (w 0x628783910a26 0x91a010c3fd0135 0x36c21d409b8686 0xad4356830d016a) (w 0x10ec0de40cf864e 0x13fc06781d703b2 0x144c3558393044a 0x33e19386d10d7a)) (q (w 0x1ab405a81a1063d 0x6d416c4141864e 0x43c00481a5817a 0x195a0d6c327056a) (w 0x17ec2cf85930352 0x74c156844b089e 0x81419380410506 0xa0a0e3c2b506b6)))) (q (q (q (w 0x6b433681d90036 0x7c1ad81c70226 0x6a435341ad856a 0x179c1e78245065e) (w 0xc3c156844b08a2 0x71e10882750d5a 0x814193869b035a 0x122c0528686835b)) (q (w 0x6d402c865705b2 0xb9c08285cb09fa 0xad400f835b0ca6 0x6b434d81c7064e) (w 0x33c2868205064e 0x33e00085050a22 0x16a435686bb0281 0xc9c28286ab04de))) (q (q (w 0x71416a41ad850e 0x9ac1de41b585b2 0xc9c1aa83ab0d5a 0x1a3428641c7856a) (w 0x1694368830f05b6 0x71c13785a90d5a 0xc9c0678287035a 0x1212067c0010a0a)) (q (w 0xa920d6c5010c26 0x4b410281350b86 0xd64167850d06ba 0xef408686530826) (w 0xd641d7816883cb 0x19241ae846283f7 0x74c1de83210a1a 0xbc42e642778a16)))))) (q (q (q (q (q (w 0xb3e0ff82050a1a 0xd4217819d03a9 0x112c02b85e70432 0xb3c2fe82ad0cba) (w 0xe4c289801f05cf 0xcfc274850309fe 0xdd2178c50b035e 0xd6400f82770346)) (q (w 0x13f213bc511021a 0x9f403682770cfe 0xbc428581af04fe 0x9de2828001019e) (w 0x7c0d182e706e9 0x13a4281810d06b2 0xbc428581af067e 0xb9e2828001019e))) (q (q (w 0xac417d85e90585 0xbfe00f81a306c6 0x5ec18ac3190771 0x14340ff82ff035a) (w 0xa0c0e982f503fa 0xf4c21b85b90d0a 0x16412484470886 0x9dc1dd82e709fa)) (q (w 0x6bc000851105e2 0x6b628280cf0a16 0xd4122822d0b5d 0x112c22785e70b3e) (w 0x9de0d78205054a 0xa8423c807b02d1 0x4340d081a306b2 0x144c1c984ff003e)))) (q (q (q (w 0xbc613b844485cf 0xcfc067850b050e 0x140c27485110a0a 0x175a17fc1ad0002) (w 0x3fc280434b82ea 0xc6435180ed0696 0x19dc27e434b8642 0xdc6143850505ce)) (q (w 0x179c27e80590491 0xaa40fd844b021a 0xa6c269834b09fe 0xbfc13683710bde) (w 0x6b414382770a1a 0xcfc28884e90a06 0x33c28581af0002 0xdd41ab41ad8a0a))) (q (q (w 0x434140816d0606 0xbfe14882a883f7 0x61a1b8c07b09a6 0x1404309837d073e) (w 0x179c2408447083e 0xac04a8024877f 0x4c1df8103005a 0x6f428681ff093e)) (q (w 0x74c0eb82f503fa 0x1b84004828103f6 0x4112821d0a22 0x13fc1b88443086e) (w 0x178422785130726 0x6bc0d68211048a 0x4e28280cf0a16 0x1a9416182db0865))))) (q (q (q (q (w 0x5b41ab82b105fa 0x142c288810d06ea 0xb6c35441fb8776 0xdf41bc849f0c26) (w 0xaa4156839d03fe 0x179c24085e1089e 0x9da1dfc3bb0a22 0x143410282dd074e)) (q (w 0xdc400981fb077e 0x140c289839309fe 0x87419f851109d2 0x110c1e785b90002) (w 0x179c24085e1089e 0x6bc0d68211048a 0x4e28280cf0a16 0x74c0de82cf03f9))) (q (q (w 0x7ee0d782810c8a 0xc8418c84690c3d 0x116c1ec86ca859f 0x81413b80a10d72) (w 0x9ec167850d0d4a 0xcfc274850303f6 0x91422185b9086e 0x7ee28581af0422)) (q (w 0xb74158846d065d 0xb3c28686a5040a 0x7ec1dd82750a16 0x16e400085110026) (w 0x8441228443079e 0x33c28581af035a 0x9a417840138a0a 0x142c0d68013050e)))) (q (q (q (w 0x140c000833f019e 0x6282851109d2 0x19ec0d4804b04ad 0x9f403681d30bfa) (w 0x11d2009c2a304fe 0xc3c067c32f0c3a 0x142c16e82050c4a 0x86c34d85110a1a)) (q (w 0x1b1c28682050026 0x143c1c885130546 0x6dc12a41ad8002 0x1434102867a83f7) (w 0x73412b85cd0096 0x144c00f81c30392 0xdc212ac06d0726 0x23c28983e30896))) (q (q (w 0x95c286804b0b9a 0x70c0e481cd040a 0x1b4247801f0026 0x13fc151821f04fe) (w 0x87c247827f04aa 0x4e00082a3035a 0x144a0d6c67304a1 0x1ac212ac3930696)) (q (w 0x11ac23e82bd033a 0xdfc071811d0796 0xf3c2cf83350b5e 0xa943208451089e) (w 0x1434102811d85ba 0xa6c28584d304aa 0x144c10f81c70bde 0x14241ca83930a1e))))))) (q (q (q (q (q (q (w 0x17320e3c28709d2 0x212ac1c9039a 0x184405342778dae 0xd9c21383d702f6) (w 0xdfc16280e3061e 0xd041b08335065e 0x1a6c28585af05ba 0xe4428984e90a12)) (q (w 0xf3c2cf850d040a 0x112c228844f0b2e 0xa8c2868205054a 0x13fc143850f04ee) (w 0x14440008013038e 0x6cc2e5816c81c7 0x7240e6833684ef 0xc0c17d827704a2))) (q (q (w 0xd8c150807b0c5a 0xc8436a81a10346 0x9ee10f82a3003e 0xc8418c82550359) (w 0x13f409d8126835b 0x17ba15ec105021a 0x87c151827b035a 0x12ec09d85aa84f7)) (q (w 0xea40d4825104be 0xac403d862d03a6 0x68c28583630542 0x13f400f86d90342) (w 0x87c151851105ce 0x13f2167c50d040a 0x16bc157850b03ca 0x167c15e835906ba)))) (q (q (q (w 0x12ec22b844f081a 0x95c12f804b054a 0x796102828704a2 0x81427485090239) (w 0x18b208ec50d0a16 0x6c408e425f83b2 0xb3c1cc85ef03ca 0xcfc10f827b0a1a)) (q (w 0xa1c0e384ff01c6 0x428882a30026 0xa0402182268003 0x38e0d782448027) (w 0x173208ec10d0259 0x428341c785ca 0xa6414a81a68003 0x9ee0f9831e83cb))) (q (q (w 0x3b421f4295860a 0x69c17686a30cb2 0xc141b7816f03ae 0xc64190861f0772) (w 0xabe21585f28533 0xbb42e642bd8d96 0xb3e0ff82050a1a 0x92a081c1030675)) (q (w 0x108a10bc21700ae 0x7f410982030402 0x84e0d78217048a 0x96612e8259034d) (w 0xc34173c01b01b9 0x6c4110825085e3 0x75c0ec81a70012 0xd2e14482a48683))))) (q (q (q (q (w 0xd8616981c30d3d 0x9941b8c263034d 0x1b4028867a874f 0x8d413182830976) (w 0x5460a8819284c7 0xea611d81ef0b29 0xefe0e9826f08a9 0xb8c19c80c5071d)) (q (w 0x9f21eec3270632 0x3416b40138026 0x69c0fd81b705d2 0x7ee19381d70682) (w 0x14021a0c153071d 0xab432c845707e2 0xcdc0b780ed03fe 0xc6417183b90672))) (q (q (w 0x5dc0c343f1864e 0x101421c821282ef 0xff60eb86688427 0x1b84140807d0011) (w 0x141415181fb036e 0x13f416b81a90306 0x54c0a480c10976 0x143410282eb071e)) (q (w 0x6de193849507ba 0x52425d817909f9 0x9b40b4810502a6 0x414381350d36) (w 0x7ee151869a82f3 0xe3c1c383af02f1 0x40db85ef05d2 0x10740e9821282f3)))) (q (q (q (w 0xc641908299060a 0x427485030a12 0x10dc22882ac836f 0x13f2109c20505ea) (w 0x54c0a484bb0306 0x69c1dd83fc8307 0xe3c0e982f30026 0x8140c184950426)) (q (w 0x6dc2868505035e 0x5e4285850f056e 0x13fc00085070a0a 0x58c18540138a26) (w 0x75c322831d0772 0x9b615183bc8427 0x59c0b58041022d 0x127a08bc2f9075a))) (q (q (w 0x94013c099004e 0x9b408b83b902fa 0x54c0a480c50192 0x69c179838f029e) (w 0x124431b86e10426 0xadc00080130546 0x144c1ca84ff02f2 0x4e283850f0722)) (q (w 0xb6c176832f0a19 0x45c0c1838e822f 0x86421786cb03be 0x140c0d781fd042e) (w 0x17ec0bc850b09d2 0x11441e7844b0bce 0x42f782cf0556 0x9434541df850e)))))) (q (q (q (q (q (w 0xcd418580ed01b6 0x72c08b850d061e 0x416d82ed03a2 0x3140648026822f) (w 0x36c0a7802502a6 0xe1c1c783ab0616 0x141415183bf022e 0x11442fd83cf03be)) (q (w 0xa6c16782ab0896 0x4c14385ef052e 0x13fc2838179056e 0x143c1c88513072a) (w 0xeb42e240138002 0x30402883890cf6 0x70c13282d70976 0xbec17e8263034e))) (q (q (w 0x9e1758327063a 0x79c0e780250055 0x13f2012c1d703b2 0x91c01f8059025e) (w 0x57c1418211044e 0x127c012830902c6 0x107c2f3818901da 0x140415684570896)) (q (w 0xe0c0b7817b02fa 0x9c1d983b90c7e 0xbac2868361040a 0x1414000832707e2) (w 0xff41dd8212804b 0x12ec1328371004f 0x6dc28682050c9a 0x9428582b7035e)))) (q (q (q (w 0x96000850f0a0a 0xef401fc327056d 0x941518259004e 0x2cc27e40258002) (w 0xc9c16b80a50256 0x91c0d783490a16 0x144326840d0bce 0x12ec28284570896)) (q (w 0x9940e6825d054a 0xa1c2f782cf0386 0x144c27f8013004a 0x42838391072a) (w 0x14c27e40138a1e 0x960a481530976 0x70c1b0824d003d 0x3262d282b5064e))) (q (q (w 0xa8c00f81c504a1 0x1b3c0a04117843e 0x8941ad416385d2 0x6de05a844082f3) (w 0x5a20e7c04f011d 0x97400f41d1821a 0x77e0098001043e 0xf6428682050d95)) (q (w 0x284182845b0642 0x10dc2dc82c30562 0x142c0d782450886 0x8440ed81d70d5e) (w 0xcfc00f80b5037a 0x4c28382db039a 0x1a2205ac1df0a0a 0xaba0dec01f04ca))))) (q (q (q (q (w 0x7741d086cb05be 0x113c17a82a50696 0x110c2f08437079e 0x8140de8211048a) (w 0x6bc28385030a12 0x405a80c90a16 0x6f60ef85050026 0x84400f82650d6d)) (q (w 0xcf20edc2450492 0x113c15681ff0d7e 0x143419081db0bc2 0x32428581af037a) (w 0x141400985070002 0xd205ac0b503be 0x2d428941bd8696 0x142c0d78182816b))) (q (q (w 0x73416783890192 0x141c0ef8505036e 0x4c05a800106d2 0x6a40d786b2816b) (w 0x91410a85b68193 0x17ec2f3819f0d96 0xa94320844b0622 0x6bc10284e90a06)) (q (w 0xcfc19681630a16 0x45c28282db0a26 0x179c2e981bc8307 0x6bc197846f08ea) (w 0x8140c1850b0742 0x1414177850d02c6 0x13a428182db022e 0x9da08bc513067e)))) (q (q (q (w 0x172c316835b0606 0x3c00f8251091a 0x123c10f82a30daa 0x8542db81d4803f) (w 0x164c01a8245033a 0xa9422585fb0bce 0x13a419f80c9040a 0x13fc00f85050a06)) (q (w 0x141c08b85130726 0x58e0008013016a 0xcf2012c0250d39 0x920c1c321018a) (w 0x14341c7818303fe 0x7c28280c902c6 0x45c289839309fe 0x40098507016a))) (q (q (w 0xb7c0a0850a803f 0xf3c2c982bd03a6 0xcb42818509086e 0x110c0cf4025840a) (w 0xa241d0833f004a 0x123c28280c9051a 0x45c289801f050e 0x4c0008507016a)) (q (w 0x7fc32d819e804b 0x94286838f0306 0xa3424785050192 0x45c00f82870512) (w 0x4009833f0a26 0x18da00fc0b50a0e 0x4c05a802586d2 0xd9a000c001003e))))))))) (q (q (q (q (q (q (q (q (w 0x69a009c0a107aa 0x16840d3401f8472 0x120c15440b58bde 0x45e07783ca8193) (w 0x63a0a0c347024d 0x7a43194163812a 0x63e16d82d68307 0xd520cfc07f0c79)) (q (w 0x1f414241b786d6 0x18fc0d341bd844a 0xab20edc31904aa 0xbac1a041df87ea) (w 0x69c0f983368427 0x89e15a8356842f 0x149a11cc1ed0045 0x35c0b6424d8286))) (q (q (w 0x98e1c9851484ab 0x175213bc0d901cd 0xc0c07542858286 0x5c409e8186851b) (w 0xa6603d816a827b 0xaae11e823506a9 0xaaa157c0d702d5 0x10c13e42bd856a)) (q (w 0x5340c942cf8502 0x16ba17ac0fd05bf 0x1904227839b0b3e 0x1ab2152c2dd054a) (w 0x7340d34311863e 0xad419382bd06c2 0x242e58178865b 0xd1e22582a88683)))) (q (q (q (w 0x11ec04f839305c1 0xf021a5c11b0802 0xb4c16c82db014a 0xd8609b85dc85a7) (w 0x6ea1b8c11306b5 0x6ee12b82530386 0x87c1ad42218442 0xe6e10f83708707)) (q (w 0xc321d0c0b90261 0xa6c26d43ab81ba 0x6c60d881a6877f 0xb521b9c3af06e5) (w 0x57c18543af85c6 0x9be1d983b504de 0xa02138c3b104e1 0xef21d8c30d0776))) (q (q (w 0xec217bc2f704ea 0x9c613883b702c2 0x57c1de8269076d 0x9bc17b827105f2) (w 0xd5c1aa80450226 0x7ac186426f86d2 0x81406741eb860e 0x9c602c8246819f)) (q (w 0xbde29b807109c5 0xbe629883930ae9 0xc1a1d8c21f06a9 0xffa183c1eb063e) (w 0x101c1ba43cb8152 0x3241be437586ae 0xf560da81b88193 0xf662a381af0a81))))) (q (q (q (q (w 0x3921eec2b505a9 0xce21f8c0c50182 0x88c0dd43f58632 0x88e19382d68377) (w 0xfb21ffc3690769 0x53c0c943ed8652 0x101e05680e88803 0x16cc1dd800d01d1)) (q (w 0xee2204c131025a 0x30c1c444138bde 0x76403c8280884f 0x5f60be82988857) (w 0x69a14cc3210675 0x1ec13f442d841a 0x7340e185a48867 0x10fe17582d48877))) (q (q (w 0x372220c1d90011 0x179c122444581d2 0xad419386a0889b 0x11408c44558b4a) (w 0x7142e0435186a2 0xca41de445b84a2 0x4b401e811888c7 0x7dc01141198262)) (q (w 0x31c06180e88047 0x8fe11f837288d3 0x169a00cc0190471 0xc8436242398546) (w 0x11ae19485f686e7 0xd2a236c36d0d21 0xc841fa434b868a 0x9de194827687eb)))) (q (q (q (w 0xc42013c297004d 0xcac3024311864e 0x169415a801088df 0x11c605280e88023) (w 0x180a23ac1af0b09 0xb742c8447b8352 0xb742c644838b0a 0xf5416c448d8b02)) (q (w 0x5a601d816887ab 0x124606b832901cd 0x862007c21f001d 0x3ec073406f80de) (w 0xfc185449f864a 0x4340b3403f8612 0x4bc01d816c82cf 0x474006812e8977))) (q (q (w 0x70c319400d821a 0x12ea08ec25304ae 0xca418642538216 0x134e05c812c8977) (w 0xa0a059c0b307a9 0x6bc01a43038606 0x4ec02983c0806b 0xf5608381268783)) (q (w 0x4c2274c2a30371 0xe2227fc1470156 0x3fc1fa450786d2 0x14260bd83b481ff) (w 0x142e02c804f0985 0x143625f80510a5d 0x142c25e80510a35 0x193c08e827e8a17)))))) (q (q (q (q (q (w 0x8e2288c2a3043e 0x116a0e2c1c5039a 0x60c11b82390596 0x193c31681c5034e) (w 0x71610f82a304fe 0x73a165c5a3039d 0x75c184451380e2 0x165609b81868a8f)) (q (w 0x11f22d0c3950ae1 0xca417343ef87de 0x9e182830b004e 0x40a173c10d06b1) (w 0x11fa081c3210632 0x61a185c51b0a16 0x5cc009447d8286 0x10840c34013872a))) (q (q (w 0x4fc0b882dd08ff 0x169e06385ce8b47 0x23a2d4c46905a9 0x187420e45b78096) (w 0xb7405382c48b87 0xb1616e8420814f 0xd9c2cb83d7014d 0x61c1bf81710902)) (q (w 0xb1616e80ef058a 0xd9c1eb845f014d 0x3be07782c5027e 0x10fa162c3930a5d) (w 0xd9e19482b5015e 0x4aa1ebc31b0a8d 0xc941de4421814a 0x3c404982de887f)))) (q (q (q (w 0x130c285836088bf 0xd7430643618a36 0xce42b485ed0a8f 0xc9418c824f0766) (w 0x15aa2e2c2c50ad6 0x1a8a2e7c2c5062a 0xc942e7829d0632 0x12a214ec2c50ad6)) (q (w 0x11a419c45cf81e6 0xb142b58319064a 0xcac05783dc8bab 0xdec16d82dd0ac6) (w 0x17b40c384190b3e 0xecc127835d0ad2 0xece2a082c50ad6 0xb74113c2270ac5))) (q (q (w 0x106c1e78205065e 0x15042b485ed030e 0x18dc18e83a6865f 0x106c197855e8837) (w 0x5bc1d9830f075a 0x17542b282c50ad6 0xb142b5829b0b9e 0x2bc15a81b48bab)) (q (w 0xf3c33e41b58ac6 0x6d416e837b090e 0x157c187831d034e 0xda42b4836d036b) (w 0xedc2b283b906ba 0x17b419482c50ad6 0xb142b583b706d2 0x173c2ea829d0536))))) (q (q (q (q (w 0x60414ec2c50ad6 0xb1430f856a86f7 0xc6435185ee890f 0x6d22eac325062a) (w 0xdb42b485ed0652 0xedc1dc835d06d2 0xef41348358836b 0xa7c20e45d7836a)) (q (w 0x175c1b485ed030e 0x5d40da82870abe 0x1594194854109b6 0xa742e7837b0baa) (w 0xa76162856b0a5e 0x3a423480c10a0d 0xc3c1d68329065e 0xa6c2e285650766))) (q (q (w 0x5bc0c384190b3e 0x15042af82c50ad6 0xc540da8564853f 0x55c20141b58536) (w 0xda42b486150916 0xc56261851b06ba 0xb142b5829f0369 0x146c2a084c3026e)) (q (w 0xf8c0ad808e836b 0xa742e781b4853f 0xf8c20a8594836b 0x136c0ba8071039e) (w 0x14bc14e84c3036a 0x159a0dac5410a36 0xcbe297829d872a 0xca4238437b836a)))) (q (q (q (w 0x61c20a85d9024a 0x150428d85690bda 0x106c1274125820a 0x15ac197812506d2) (w 0x496162837b0b9e 0x22404580910045 0xdc400380410072 0xedc1dc834f06a2)) (q (w 0x5bc0ba84db022a 0x15ac297837b024a 0x159a011c541058a 0x14bc0828107036a) (w 0xc541db41078a36 0x130c09b850b0ad6 0x15041b0816f0a36 0x14bc16281070046))) (q (q (w 0xf2a011c52f053a 0x37c332809d00aa 0x103c1e1815d010e 0x1c420a841707c6) (w 0xe2c14b83a680ab 0x4d42f6829d06d2 0x136c02a8541030e 0x146c27885510536)) (q (w 0x5d41df4055850e 0x177202ac54100aa 0x4dc14d84db02ea 0x8c02a84c30a16) (w 0x15ac28d852f020e 0xeda011c541058a 0x32c1fa405586d2 0x64404a84a8810f))))))) (q (q (q (q (q (q (w 0x8c162856b02fe 0x37e10285aa813b 0x115c1e98513077d 0xa1c28d84c30552) (w 0x25c25441078abe 0x89a092c14d0326 0x49c2b282dd020a 0x167c1e6848706fe)) (q (w 0xb2c1f3856706ba 0x142c09d85130616 0x136c03881250986 0x8c078851b013a) (w 0x12a204ec5690a5e 0x5340c6417581ee 0x5d40928106831b 0xb142b58023013a))) (q (q (w 0x109c072409d8a5e 0x9bc127836905fa 0x118c1dd83950ace 0x15ac04e80f1029e) (w 0x41e011852f058a 0xfdc28381cd0bdd 0x41c0a783950ace 0xb142b58023013a)) (q (w 0xe4c2b540238a5e 0x8c282409d8a5e 0x41e02281128047 0x10b2092c3190531) (w 0x2e407441758416 0x2ac13b84088323 0x21e07a8086836b 0x8c18980f50369)))) (q (q (q (w 0x21e04e8565010e 0xa720dac1490045 0x16c004420b856a 0x4c1fd80a6844f) (w 0x62409f81730146 0x165c23b841f0316 0x158410285c9066a 0x8c091852f09e2)) (q (w 0x168c08b401385ba 0x81407780a108ba 0x15842b18013072a 0x8c091852f09e2) (w 0x82c2d340138ad2 0x157c29780130322 0x21c2a080230a0a 0x31c28340138a0a))) (q (q (w 0x3a2043c52f053a 0x8c04380a18156 0x2742828013036a 0x21e06586988027) (w 0xcf204ec0a5058d 0xe3a051c2e5041a 0x29e0a582e904ca 0x4e00983290a09)) (q (w 0x61a077c0ab0231 0x12c27f41198272 0x6d605283ec827f 0x1d2105c1f90559) (w 0x10f214cc2b307b6 0xdc084807507be 0x6540cc824a806f 0x66606b800080eb))))) (q (q (q (q (w 0x29414ec0e90001 0x6640b642b381da 0x664311800082db 0x5ae0cc816a858b) (w 0xe3a072c0e50001 0x19720ccc1a705e6 0x12da0d5c1ab0406 0x12c2148c49b0522)) (q (w 0x6bc12442cb840a 0xb5e17582d685cb 0x17720a2c145024d 0x99a185c13700a6) (w 0xe2c1c4823b039a 0xd3e080833c862b 0x936307824d0979 0xd46307862b0981))) (q (q (w 0xd8626783910995 0x3a21bdc0f30141 0x12821d9c0ab0d2a 0xc221dbc4b50272) (w 0xa2c214430983b2 0x16ec09943bf851e 0xf0e1c984b68267 0xaee15f82bb06f1)) (q (w 0x176a15fc2e3071d 0x3221cec3a5073a 0xe4c29b439f873e 0x1042e343a58b16) (w 0xf0e1e184a28797 0x2ca1edc3910a71 0xb52059c3bb056a 0x32e1dd80cb0182)))) (q (q (q (w 0xd202ec05d044d 0x4e41bf40358bce 0xc640e5841285ab 0xd5a0e5c3f5024a) (w 0xa0a083c355020e 0xe4c29543df8422 0x10261ca852a87f7 0x163a207c0970d91)) (q (w 0x14f2209c3950726 0xbd21edc41307b6 0x16d411342f5812e 0xeec1624227825e) (w 0x18e0318068858b 0x15fa034c2050cc5 0xe542654413835e 0x2542004417897e))) (q (q (w 0xe4c29d440181fa 0x58e0bf81628837 0xfdc15582f304cd 0x36c18644278a0e) (w 0x12fc1c984ce81b7 0x3e151800e861b 0xeca051c3230145 0xc9c00843b38776)) (q (w 0x5a601e81688023 0x642214c32907e1 0xc7401341918656 0x10b60d78534804f) (w 0x128a22ec3950a61 0x11de2598471872a 0x1992243c395097d 0x1d42a844a980a2)))))) (q (q (q (q (q (w 0x2ac19485f480eb 0x13c6085800889b7 0x162a289c4630001 0x87c13e451b8722) (w 0x15862d085308a5f 0x16042b1c3950a69 0x16561ca85368ad3 0x64a2d0c3950a75)) (q (w 0x1e412f45a381e2 0x42c03e825480f3 0x4ce086813284bf 0x19aa2d3c3950a95) (w 0x16d619485ab81b2 0x10b20bcc10f02f1 0xd6a2ddc4750726 0x882021c0410086))) (q (q (w 0x5bc2ed405f80be 0x8e2110c3b906ba 0x70412841b18362 0x9461a885168383) (w 0x168a1a8c13b05a5 0x7bc19b45a3829a 0x171e07d80e88b8b 0x100a051c0fb0145)) (q (w 0x115c2258403853e 0x175605d80e88b93 0xb5e19580af05ad 0x14722ebc0ed01cd) (w 0x62a2f4c5230d1e 0xc841b245d78bae 0x74400d816686cb 0x3b40c8800082cf)))) (q (q (q (w 0xbb400f41d18312 0x17a00fc38f0716 0x314077405f8546 0x8c401884228bdb) (w 0x194018808e8463 0x75c12c4031809a 0xef4194850e809b 0x86c01381a68be7)) (q (w 0x17bc151827d0502 0xb841f7809e804f 0x6bc2378580813f 0x86e22585e70492) (w 0x8142c380f509b5 0x14410d82e1855a 0xfbe06b85710996 0xb861cc82e107b5))) (q (q (w 0xfbc170813f0435 0xf6c15180d70ace 0xeec1f842e18732 0x11bc15b43ef81ae) (w 0xfcc30480090b56 0x11be06b83bb07de 0xaa4147828b07c1 0x132c028821b0356)) (q (w 0xe5c2b384e508de 0x15642bc82a302fa 0x35c0aa82e10b1e 0xeec050417d8ae2) (w 0x5f60be85ed0437 0xbbc19c80f50001 0x934128428f8776 0xb86028824684a3))))) (q (q (q (q (w 0x194219cc3bb0b51 0x107c1e981870b3a 0x11be06b849e872f 0x3ae057832b01d5) (w 0x173c06b83bb01cd 0xfda011c023093f 0xca42eb43f7874e 0x8c23144db81ae)) (q (w 0x75c23540238a0a 0x2fc1f6446b863a 0x2fe06b832901ce 0x39e19280af01d1) (w 0x141609280c70b99 0x167629386190a41 0x16ae20a84810cc1 0x9141168343041d))) (q (q (w 0x854360420f887a 0x179c01a8245033a 0x6bc156844b0bf6 0x38408f860a842b) (w 0x3860c5803100ca 0x61a055c0ab07d9 0x1c427240e181c2 0xd141a483f8823f)) (q (w 0xfe62d8808e8693 0x12aa191c323075d 0x5a400442cb8596 0xebe134835482d3) (w 0x16122d8c0f10435 0x22e7c5350726 0xad402145b18b62 0x17b602982488baf)))) (q (q (q (w 0x112626084490a81 0xcf22fac3250679 0xbbc2fa45f781f6 0x89410f80608beb) (w 0x13b4296829880c3 0xc403281590106 0x107c1e983c9030e 0x1442f18247088e)) (q (w 0x134e26980008107 0xf72296c2a30a5d 0x1402f43dd864e 0x14be19585d480bf) (w 0x5a21ebc32107ad 0x3d4073416782ce 0x5a6130800e81cf 0x46c1198033013d))) (q (q (w 0x4ec30a8065024e 0x111c20683c900a6 0xd2a04fc5e70902 0x3a2019c03307c2) (w 0x16c4289411b81da 0x165c2dd82c28467 0x152409c85888697 0xeec20345b18a46)) (q (w 0x2fc00045d581e6 0x17e609d80de8bc7 0x92a301c1390bb9 0x14922efc12b0bbe) (w 0x1b32302c515072a 0x16432e46098896 0x2306c561040a 0x2a401042d785ae)))))))) (q (q (q (q (q (q (q (w 0x56c039840d0256 0x814366867b08ae 0x18340d7856100b2 0x8629c84f70ab2) (w 0x97415b81d7004d 0x9e151869b04b2 0xf6c1898319051d 0xa3e0be80008153)) (q (w 0xa3c34d82150ad1 0x842928561040a 0x9c054832f0b0e 0x861ed855909ee) (w 0x75c18e80dd007d 0x6bc16b8534804f 0x105c102864d0352 0xf6c0ed83a70a6e))) (q (q (w 0xa8c1978021072a 0x11da010c5130ac2 0xadc16b81b90baa 0x840d083fd0002) (w 0xf6c28983bb0546 0x6c23180268043 0xf6c18e803f0c8a 0xc222402783ae)) (q (w 0x30406282230372 0xff415b82eb071e 0xfc01383bb0546 0xf6c0d081d7063a) (w 0x31407440278042 0x69c179838f0182 0x841ed863706de 0x144c00083bb004e)))) (q (q (q (w 0x9e2d3852a8043 0x68401081db0bfd 0x98c29440a985da 0xbb4106834e8373) (w 0xea410b420d8642 0x171210bc3210476 0x7941b582a103e6 0xc840108217070e)) (q (w 0x8cc01141f385de 0xa6c0c040138026 0x1441244181829e 0x15f41c98532842f) (w 0x98e10285488447 0x16ec009825d0471 0xa3e01081a90b4a 0xacc0c483a30665))) (q (q (w 0x74c14a82b10592 0x17ec2cb83cf0b26 0x115c2258451083e 0x14dc29582050d1e) (w 0x4a0c4c2870a7a 0xace0d485bb0472 0x173c15984010311 0x9ac1dd820d0622)) (q (w 0x6840d182a10946 0x626010851305f2 0x10ec28685bb0ce9 0x4c143818904ca) (w 0x144c17c80210546 0x6e427f80008313 0x4c02580590a1a 0x19d400942d78546))))) (q (q (q (q (w 0xb5c17c82a3050e 0xb8c14a42d78a26 0xb5c2dd8011056a 0x4c1dd826b0312) (w 0x62601085130546 0x6241b482b5075d 0x4c21680210a26 0xfda16bc5130546)) (q (w 0x81432684bf02a6 0x17bc29880a90a6e 0xa8c00982d7052e 0x2a601081890a26) (w 0xffc17e83f10001 0x941d383150302 0xda41d782a30776 0x960108513052e))) (q (q (w 0x12dc102820d0b15 0xe4c18682670c9a 0x19542dd82f90152 0x84151801304d2) (w 0x60611d8513004a 0x62616d834b068d 0xa1c0c081530712 0xac417c82a30026)) (q (w 0x8432a85cf075e 0x606012851304d2 0x173c0c08189070d 0xa1c1d786550562) (w 0x9a401082a30026 0x606012851305f2 0x16ec0f282e90b49 0x199412484e70352)))) (q (q (q (w 0x115c22583d30bce 0xa1c18680510552 0xe4c01082a30026 0x9428982f90152) (w 0x79615a86968313 0x9a601282ed03e5 0xac41a5844b054d 0x9a41d28295040a)) (q (w 0x173c0a9838f05b6 0x4c1dd828703ca 0x144c17c826b0546 0x9a60c48021004a) (w 0xe942e782050429 0x9941c081f30022 0xbe40c0818904d2 0xe4c012855d09f6))) (q (q (w 0x144c15180130152 0x6e2012c021067e 0x4c025805909fe 0xc3432e80010546) (w 0xa8c00982050c9a 0xa8c00985bb05f2 0x6062ea83c28153 0x1b41e5867f0371)) (q (w 0x54c01282250506 0x62601083670b76 0x3641eb80a90749 0xd9c0c081890012) (w 0x98400980210002 0x38a054c3a703ae 0x8442e782f90cb6 0xd9c01281d704fa)))))) (q (q (q (q (q (w 0x3d42fa41818042 0x7fc1028189874a 0x417c80130302 0x2a61d382610152) (w 0xe920c0c06d0ccd 0x19340ff820506ca 0xc340c0828305f6 0x16ec10e81b705f2)) (q (w 0x2a41218267057a 0xe920c0c021004a 0x81432641f3840a 0x73414782f9061a) (w 0x40c481810152 0x14b2054c1810392 0x840548013009a 0xc041de404d804a))) (q (q (w 0xbe410681f28153 0x6060e981fd0786 0xe920c4c60105f1 0x72610283c3041a) (w 0xa3a0c4c2f90312 0x123c00985bb05d2 0x7ce0108025009a 0x6dc0d381898312)) (q (w 0x2a60eb80210152 0x10d42f080510495 0x13424780130302 0x69c0f98211004a) (w 0x75c01080a9043a 0xb6c04e420d861a 0xe3c09885cf013b 0x29e026814b014e)))) (q (q (q (w 0x12c05380590371 0x10d42f0862f0496 0x69c0f9820d0302 0x4c0548211043a) (w 0x84012804d091e 0x101410b40a783ae 0xb0c0a58465061a 0x173c15982db0226)) (q (w 0xd641c583870072 0xdac12082b1056a 0x9d40c481a7036e 0x123c00981d7014e) (w 0xe60108025009a 0x193410282ef0749 0x94026848f0026 0x29e18682f90042))) (q (q (w 0x123c00981c90c99 0x2a60108025009a 0xe1c18d836b034d 0x8141d28321066e) (w 0x1934026802103fe 0x4c17c80a70152 0x84012804d091e 0x2ec00440a7861a)) (q (w 0xad430b82f105b2 0xa0416782b3064e 0x13405381a90072 0x16ea054c021004a) (w 0x29c05483bb03ca 0x94026848f0026 0x7c18f40a78042 0xca406e401f82a6))))) (q (q (q (q (w 0x5431383c28153 0xeac00f81f103ee 0x29c02680a9060a 0x56012803904fa) (w 0x9f41a6804d0715 0x54c01080250072 0x18da00ac0a7002a 0x9f40268021069a)) (q (w 0x200fc0250072 0x5400f80a98976 0xe416780090072 0x4b40314015804a) (w 0xd4c1c680c3019a 0x1240548153069a 0x54001842b0036 0xa0413e82cf043a))) (q (q (w 0x84012804d091e 0xe3a00ac0a70072 0xeec026815308d2 0x5600a80a70002) (w 0x109c00dc2fd01c9 0xeec1c280c70186 0x93c18e83a70546 0x541b480250c6e)) (q (w 0x6c137401f8042 0x141c06280c10292 0x941dd824f003e 0x111a00dc021002a) (w 0x844123844908b2 0xa0413e850b00da 0x53c0a4826f05f6 0x6c02a816f026a)))) (q (q (q (w 0x18dc12c8013074e 0x841b4824f063a 0x9f200fc015004a 0x73417d81a7046a) (w 0x96400f8507084e 0x6c1b48637074e 0x8400a824f063a 0x3d410d4015804a)) (q (w 0x7e209867e8037 0x2010c0af0671 0x145c252802586f6 0x12602583b28073) (w 0x13600282a30375 0x179c2ec8141048d 0x18e0da852a80ab 0x23c01883d50531))) (q (q (w 0x122c1e983c9081a 0x153c1af82ff06fa 0x14fc15681ff0b9a 0x18a053c04f09de) (w 0x13c206812907aa 0xb6c053826280c7 0x115c24582ad06fe 0x94428b854d00c6)) (q (w 0x6fc11840638982 0x18e0318000814f 0x69a054c5cb04a9 0x17b2061c2bd0876) (w 0x2ec2d440c58352 0x2f404381308177 0x44c23c8358810f 0x3360e085c0817b))))))) (q (q (q (q (q (w 0xc1a06ec0f10921 0x17aa072c0d70652 0x3c602781cf0276 0xca089c0590acd) (w 0x1941178209040e 0x4ec30a82a9055a 0x5fc04a863a8067 0xc64110861e812b)) (q (w 0x4b6143839d0b1e 0xdfa0a4c2af0a71 0x78c18b414b830a 0x5c40a58331066a) (w 0x52e2bc84f702e6 0x11a20a7c3250b8d 0x3d41fa850f064a 0x54e1c9858f0a1e))) (q (q (w 0x5c6292817d0be5 0x60628780f30965 0x15c20c2c1550029 0x16040c2858d0bf2) (w 0x159a0c4c1530b0e 0x143c194849304da 0x5bc0c6854a836b 0x167c1e7815d0296)) (q (w 0xf941f383e90822 0x6040c484cb036a 0x161c0c2858d091a 0x143c0b8839302a6) (w 0x5760b8850e8297 0x5c62e986cd0ae1 0x1634246813908fd 0xdfc0b884888313)))) (q (q (q (w 0x161c0c2858d091a 0x25c259417182a6 0x4d409d81930996 0x161c0c4854b02e2) (w 0x6142c6818102a6 0x52e0ae814b02ae 0x5f415181130a49 0x2e40a541138a1e)) (q (w 0x143c249852501d2 0x15c41dd80690302 0x1a629c81530b0e 0x1a40a5c2a30acd) (w 0x1a628780d101ae 0x19fa068c0eb0a1d 0x14940688581035e 0x52c034850f02fa))) (q (q (w 0x56c301858c80d3 0x149429c801502b2 0x152c287817d0922 0x44c034809105be) (w 0x124428740d18966 0x139403480710a72 0x522068c18101a2 0x5bc036850f02b2)) (q (w 0x47e08f85388293 0xc2c25980950a95 0x14e4038815b09ca 0xa8c2928567055e) (w 0x1a4036850f02fa 0x1a40a480d10996 0x540828254812b 0x149402781370bba))))) (q (q (w 0x1a4036850f0436 0x5260c080d10996 0x161c2928033024d 0x17642cf83c50ba6) (w 0x1074096817d0226 0xa140a184150832 0x15640a4858d08fa 0x132c2b8850f0af2)) (w 0xce04a816f01a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(6,1094477526137757831),(7,133605160050823),(8,1094502268303753416),(9,14362820694),(10,2039994),(12,13624279181),(13,132506117922991),(15,8855473044873370066970),(16,127008761438383),(17,14362787926),(18,15973408913),(19,133053793386560),(24,1288183428814151699),(25,1139543761597907009),(26,124825797196777864078835746),(27,4206235996808101986331),(28,130854769131574),(31,133056746307754),(33,133605830647955),(36,122607828852759),(38,1094501167717859475),(42,124825907931285499985453078),(46,100615582834826),(47,126458267099283),(48,1094490718129545350),(49,74960485185570016083058752),(52,133055873171482),(55,1842008533760188443),(58,188030850195478),(60,133605092466827),(65,6862580653671873708057),(67,8781690634856765243527),(74,1139543761598513266),(77,1540295401709166614),(78,1612416770911297606),(79,849264348114804446113095409689),(80,130854166069423),(81,1085494517279613073),(83,2028471241696026172677569921589257),(84,8965959889170763694214),(85,12550856879),(89,8966158073946673963142),(90,1139547610761756872),(93,1071983720075223175),(94,614091709883496945490031198354),(95,1532079),(97,133606166700236),(98,1540340479806595097),(100,544999333096554552),(101,127008761438393),(102,8486502191785355919569),(103,62129655578721),(105,113652309244507547402813512),(106,1071959527463968907),(109,1071980969685639307),(110,12953542831),(111,544997684231807032),(112,53174921293819926874459833492006182934),(113,188023401275474),(114,1135039062660833455),(115,16175128751),(117,15503581354),(119,1089973376754573487),(120,544965794837250073),(127,139104396050625),(129,1139543210836107409),(131,1099011914909302966),(132,1522279351851835410),(139,123616834470152191827386402),(140,1441218405574606903),(141,130853629116465),(142,8191349782456284315798),(143,1089973374874959899),(146,139104395854000),(153,133603213631638),(158,1441187618846318617),(159,100617059246103),(160,93696068076206599713513494),(162,1589801458478759958),(167,132502896558225),(168,1121502421899804825),(177,1139516820946133137),(178,508963389251969106),(179,8965964399369407094918),(180,1121529912307687559),(181,12617998490),(182,12550815898),(186,132505379938449),(187,1441220604597854264),(188,133605830877331),(193,121510599155912),(199,1071983718196101225),(200,127005875372207),(204,1121515068699803832),(207,133603213631627),(210,8781690634857973473415),(213,53332153016342),(214,9335137990867450216649),(216,8966158070098450612428),(220,138550948839478),(222,1094496768799236243),(226,133606300901530),(227,1139543212379734217),(229,139104395690160),(232,1441278886633021500),(234,22146547787),(237,139104395927756),(239,544999333566357584),(243,119311240405195),(245,130857051988138),(253,1892567),(261,23623114823),(263,1837656672307961926),(265,136904701575321),(266,34458186325193113626755106),(268,224854557343762),(273,16912957541),(275,828762948696744074),(281,1581239),(283,133605831188693),(284,133605160050886),(287,134706416558269),(294,1116992773347090489),(296,1116998272919207993),(297,842274297670353043),(300,136903762043084),(301,119311441690777),(303,102816619552915),(305,1080969470195408960),(312,188022327492663),(315,11812593803),(317,138554573168861),(322,4464548965583463874585),(326,1071981519508463782),(328,1134992877668802653),(332,2435231445201625243666),(334,15973351590),(335,227053110976534),(338,37783396483986388673069136),(341,133605831155925),(348,1441187618846343197),(349,25233924197),(351,1121528813870317752),(354,1827003),(357,16107307089),(361,589329282504743856253971128342),(362,1693419987324641335),(368,188022327492633),(370,188023401275414),(371,1099011913835569335),(378,12953264273),(379,1080966175620202523),(380,16912957536),(383,193522435891229),(385,1022438075786420378),(388,130857722790027),(390,138550948593688),(401,1121528813870399654),(406,1094501717608415436),(412,1040455773703233702),(416,1094498966815457414),(420,4464630027627306311705),(424,589329282504743856253903773718),(432,138554706690072),(433,9298276039463033012434),(440,8966135548799832473746),(441,16175087821),(442,1135043461848514738),(449,133605831139506),(459,130873119857255742324539417),(461,8966135551548611543186),(462,563016480116449336),(463,4612231007314788196408),(464,1040432681274695830),(466,138554572750960),(467,136903761952921),(468,14832836817),(472,134156727894231),(475,1116992772810219577),(479,123314123386407213708361757),(480,4464580488031405129753),(481,16912957584),(483,3514649),(484,3547417),(486,3449143),(487,3481969),(488,3514655),(489,3547423),(492,1035945574924869696),(493,16913416378),(494,133606233923750),(495,120959836307539),(496,14942313105852063088706),(497,3383583),(501,1116998272918749241),(502,12550791334),(503,122608097370287),(505,828762948495417479),(506,139104396050608),(508,23689642006),(509,105565599539264),(510,139104194674893),(513,15976740386917927280662),(514,3514711),(515,130853696299143),(516,105565599457344),(518,3547447),(519,1085473625417654417),(521,1080990361923018823),(525,136351925117048),(527,3547457),(528,1396207697397170198),(529,30226244885683271100547090),(530,72846562344924362912047160),(532,12416573610),(536,1040432130444902538),(537,999920077649698973),(539,3481935),(540,3514703),(543,16175055023),(544,13624295558),(550,227054990278726),(553,16175169744),(554,16309346502),(557,8597218688323234226386),(558,12483190880),(559,106114617417881),(560,14228742344),(561,1818799),(564,15973818543),(565,139101979762863),(566,139104530301141),(567,132503701938321),(568,12483428467),(569,114905475268678),(570,1135033558256771143),(572,136355885326525),(573,1044962119425318983),(577,9298276032309361516649),(578,12655605966224876904504),(579,102264782872600),(584,12550799535),(585,157236001693722),(586,139104932790485),(587,544999330948808729),(591,1004420377198583894),(596,1288077326143430681),(617,127005942538418),(621,1441254696840339512),(624,1035930179346415643),(628,122608969900166),(632,842273747645841542),(639,100617059246230),(642,16980517072),(644,1139544861982597307),(645,117659959230487),(648,133605092442262),(649,222),(653,138554572169328),(662,133605428486346),(663,127005405601927),(675,1693488165703065656),(689,126456320385126),(713,1504264404458881094),(714,131953878524016),(715,3383655),(716,2629919),(717,1117019159009239136),(718,113648177664763679797084214),(719,3449209),(720,136351925076083),(721,106114617442457),(722,133606233923782),(725,124528251822921401642786841),(726,544999333096456248),(727,1693419988130340967),(728,9150666030035837517881),(729,98416425255046),(730,15168037003),(731,19194372122),(732,3481959),(733,1135033562417520711),(734,12282380438),(735,3088695),(737,21542740048),(739,1085498363825406097),(740,1589803107813351446),(741,1094477525801844870),(742,139104396050640),(743,138553901662310),(744,1139543212849643722),(745,3514721),(746,122607291736199),(747,133606166192275),(748,3383607),(749,544999330948808760),(751,26297162157928486757777430),(752,3449175),(753,187),(754,47833453641750),(755,3383639),(756,1585399022444314678),(758,1540278906014588953),(759,16980353224),(760,2892119),(761,16242163826),(763,8892402627796626956433),(765,3383631),(766,53331683262534),(770,133053390700598),(771,1004405532986228875),(772,27649777761),(773,3689646080907572166674),(778,1693419988129865753),(781,999914579554689163),(782,28790497360),(783,139104597450972),(788,1396163716999209010),(790,133605092835482),(792,999917328870465671),(796,122059885076619),(801,1094496769738989718),(803,8892402627248079315142),(805,19261038684),(806,436896997980028953),(807,122059885224090),(808,157236001456153),(809,1094498968359362743),(810,134156727935186),(813,23019135056),(814,436896997980028950),(815,1139516820946133145),(818,157234122432534),(819,47833453641753),(823,869295894964674705),(824,1544765462205054998),(825,1085498367919333575),(828,15906619595),(829,53331682869270),(831,47833453879322),(832,12282175623),(833,23623114825),(839,193521630584924),(841,13208413754460270772294),(852,8892402627796627103889),(858,127005942538390),(865,1067477921022230682),(870,23623245921),(873,139104395952245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2106565,get4 s2106565 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2106565 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x152c0bd817f023d 0xf6c03480950066 0xfb2019c5f30bc6 0x31c0c840698172) (w 0x1a401380b907ba 0x23a013c2330a02 0xdcc19640958532 0xe0c01940c7856a)) (q (w 0x37606e800081a3 0xca089c35b0065 0x6ac1df404d809a 0x14aa037c08d00de) (w 0x1c4252826308de 0xf6402485e50cba 0xa8c2a1854109b2 0xf62024c0270002))) (q (q (w 0x1c42f281a90b4a 0xeec23480bf0a56 0x16400082a30a82 0x150426c80490a2e) (w 0xeec14e40498546 0x47e07b8150811b 0xca096c21f0065 0xd54019414986ae)) (q (w 0x5461ac80328297 0xca0a9c2b50065 0xdb401941578b96 0x5c6112803282bb) (w 0x452086c10d0065 0x4440194115867e 0x43e08780328223 0xada0bec62d0065)))) (q (q (q (w 0x194c019417f867e 0x6161b180328303 0xca0c4c2370065 0x8e4019418d88da) (w 0x64e0de80328323 0xca0d5c4550065 0xe6c01941b58556 0x6ee1a08032836f)) (q (w 0xca0dec33f047d 0x4401941bf86ea 0x3e00780328023 0xca0e0c3b10065) (w 0xb9c019400d801a 0x7361b880328393 0xca0e2c1c50065 0xcfc01f41cf8a22))) (q (q (w 0x41e0838032807f 0xca059c0b30065 0xcfc1ed41e38caa 0x3be19f80ee83cb) (w 0xca099c1330065 0x10c019417982f2 0x7c629680328087 0xca0d8c1b10065)) (q (w 0x59c01941f387ba 0x5a60b4803282cf 0xca0fbc33f06c1 0xcfc302406180c2) (w 0x1e603c8032840f 0xca104c5d70065 0x2f401940c38186 0x2a60548032817b))))) (q (q (q (q (w 0xca0cfc19f0065 0x31c019420d8c86 0xce0248032818f 0x17f2024c3b70949) (w 0x9440704217840a 0x9440bb421b8a2e 0x1b41ef41778a2e 0x87e3398646843b)) (q (w 0x16bc158835d0381 0x6c40d485210d26 0xf405e41918322 0xc3c0a88509076a) (w 0xb742d780cf06ba 0x96c290859d04a2 0x6b429181910186 0xa4c14b812d023a))) (q (q (w 0x167c22585970bde 0x149c14382a9089e 0xd411680e2817b 0xf40e740358bce) (w 0xf60db80d10086 0x148c25081010055 0x19e41dc4043840a 0x9fc068816103e2)) (q (w 0x33e09682a3007a 0x33c29483f905fd 0x10cc13f84d500da 0x4b415182570096) (w 0x22067c03d0a3a 0x193c12c800f0c72 0x344088812d0546 0x3f404c40d1807a)))) (q (q (q (w 0x2c25080290056 0xf8c047804b04ae 0x7d40b482a90896 0x1fc15081bb03de) (w 0x614068806d00f6 0xa1c01e812d0546 0xf4c2db40298312 0xaa414b8457023a)) (q (w 0x4b4151851d0052 0xa8c05e4029850e 0x62406881850a3a 0x1b4014402b825a) (w 0x10c2fe40298056 0x79c0d3851d03da 0x3c0d9800b036a 0x74c03f81a90376))) (q (q (w 0xa40f8827f019e 0x2e09682a3007a 0xa631883ed09f9 0x148a015c2a3025a) (w 0x17f40ff820508a6 0x95c0d482fb0a3a 0x74c005812d0546 0x76c0dc403d83e2)) (q (w 0x7c40eb86cd0a46 0xf8c225851d001e 0xf4025802b011e 0xa8c096827f00da) (w 0x70c11e84608057 0x10412b820d02a2 0x7401580090076 0x4b415181f104fe)))))) (q (q (q (q (q (w 0x1fc0148008803b 0x60c0be81b90326 0x7409682a30bde 0x20405e82a08053) (w 0x68412e851d0476 0xae151801d0052 0x14a406182a50a41 0xa1c01584d50536)) (q (w 0x740d0851d040a 0x148c014825d0a4e 0x47414b81b88053 0xa8c036808f0096) (w 0xaa422b83d3025a 0xae00e82870a3a 0xa6c35481770a51 0x96c33284d50942))) (q (q (w 0x73c327804b04b2 0xa8c28a802b038a 0xf4c20f83a9025a 0xa1c28e82a908ae) (w 0xae0148321003a 0x12f425086a90435 0x73c12c825b0096 0x147c13981e9038a)) (q (w 0x107c1d4851909d6 0xaa422b83c907a6 0xc8400e82870a3a 0x171c27e403d8052) (w 0x186c00486310942 0xc84015803d0326 0xa609682a30052 0xe4c29485cd0bd1)))) (q (q (q (w 0x135433283e30896 0x2431c80790a2a 0x3c00e82870076 0x33422d820d0096) (w 0xa8c014800b02a6 0xa6c0dc400b825a 0x2a428a866509aa 0x74143864b09fa)) (q (w 0x2c0be81d90096 0xa400782a3041a 0xca427e400b8a3a 0x1a3c226844a801f) (w 0x7540ce81dd0212 0x164c10c842f087a 0x2c011851909d6 0x742fd8608803b))) (q (q (w 0xc8c06082be803b 0xae02b84228053 0xa240d381c70a51 0x7840ff802b0452) (w 0x147c1548683055a 0x2c011851909d6 0x69a015c15306e6 0xdcc18c818d043e)) (q (w 0x68c008403d82a6 0xf41bc818505b6 0x91410881e306ba 0x112c22785e70b3e) (w 0x31c01485270056 0x46005802302a6 0x49425080fb09f9 0x14840dc821503fe))))) (q (q (q (q (w 0x13ac00e85230022 0x8c02b800f0a32 0x1482007c51d0016 0x3c0d481af0356) (w 0x91a005c00b0046 0x4140a4400f8cb6 0x2940d482d10bbe 0x24c2d180008023)) (q (w 0xa60a981be803b 0x16415c85990cc9 0x19405380668057 0xa8c231404383c2) (w 0x154402c807480af 0x19e073850280cb 0x464076816f0395 0x129a03cc1390316))) (q (q (w 0xb0c0ff82db0bee 0x110c21b85b903fa 0x65c0ca805900ea 0x19c2aa85510336) (w 0xa8c21f40678642 0x154a033c50300ce 0x1ee21b80758b26 0x119403ac43900e9)) (q (w 0x65400a855b0d26 0x155c2aa819b032e 0x118c281407f80ce 0x65c0ca80748103) (w 0x140a03ac0670aae 0xb24052807f07da 0x6540cd807508ca 0x1ec22140758aaa)))) (q (q (q (w 0x155c0cb819500ca 0x19603a81fb00ce 0x154c0cb8195042d 0x6c28c40678aae) (w 0x19c040850300ca 0x19e12f800880cb 0x1d620f811b0315 0x19e05b85b500cd)) (q (w 0x12042d78219041d 0xb1c2328597080a 0x168400982dd035e 0x2400a802f00be) (w 0x29405b806709da 0xb040bf85b5072a 0xd0c0ef402f80ca 0x17e10282dd02ca))) (q (q (w 0x4c00a85a108ba 0xbe01783ed00ae 0x14da02bc1750675 0x1a4251407b8156) (w 0x19c1f6407f872a 0x1fc0bf847100cf 0xe54017807a80ff 0x3ec238402f8ac6)) (q (w 0x5fc033802f0142 0x3cc07440818652 0x20403f80b90652 0xd140a2407f8002) (w 0x4ec02780c90552 0xc740eb803e8103 0x12c098850a807f 0x7cc2a381488127))))))) (q (q (q (q (q (q (w 0x4a408280a502a6 0x2661e6859f024e 0x194257849d0429 0x28616582a30026) (w 0x405081530041 0x51c07740218956 0x11c401040a18002 0x11c401e83c28043)) (q (w 0x4fc25040a78776 0x12bc0d7867f0bca 0x126c2518071014e 0x8400082a30026) (w 0xb9436980d28043 0x80c1028013096a 0xf8423380150cf6 0xaa414382910516))) (q (q (w 0x8042cf85e10896 0xf9c1f182cb0406 0x1c402884a90cf6 0x126425184ad0936) (w 0xa8c00980210956 0x5cc305402180ca 0x9c0e88073027a 0x134426a80510cf6)) (q (w 0xa8c00984df09ae 0x1941568457083e 0x25e04b811e80e7 0x16f2053c4130ccd) (w 0x1652020c0410076 0xec02640a980fa 0x13400f8564809b 0x2a4020852300da)))) (q (q (q (w 0x7e03e85950412 0x1c0ab804182da 0x11e4181404d800a 0x1f617a802080db) (w 0x16c409d84c90cbe 0x2a62918589026a 0x2a431485bf06f9 0x1594082810f0a46)) (q (w 0x144c15180150b12 0x2a602683a506ba 0x4264845f0b61 0x199430a837d09c6) (w 0x111c2f383d30902 0x1624091805905ca 0x50c11384c88157 0x8cc2a48007026a))) (q (q (w 0xa1c36183b8816f 0x2dc2ed80c902de 0x2ac29182330a92 0x2a408981530afe) (w 0x15940b8801f06ba 0x16241d285370ade 0x144c151804d002a 0x18a41bb82c28153)) (q (w 0x111c221840d0b72 0x148c02c80ab05ca 0x43c158857f0826 0x5440a581e3020a) (w 0x14dc00a85890152 0x144c1518565009a 0x37408a404d82e2 0x2a6091804d0b62))))) (q (q (q (q (w 0x1204138834306f9 0x18a420585d9080a 0x41402685890152 0x17b2054c2a30aca) (w 0x174c20284c90416 0x424885948157 0x1054026818b01da 0xa8c2b286290bb2)) (q (w 0x404b84b0816f 0x102c05b85490156 0xa8c2b2856f0c52 0x2ae06e8594812f) (w 0x134000846b0a35 0x4dc26483a70b2a 0x4d41c580ab0a92 0x41402680a9012e))) (q (q (w 0x148c27885948157 0x14003804d0156 0x7c0b540ab8a26 0xe3c1d384c8816f) (w 0x2d42a482f3026e 0x146c01f817b075a 0x9fc0548097026a 0x13c40af81bd0a46)) (q (w 0x10408280450156 0x7c0038005016e 0x1e0268595009a 0x38200fc0650531) (w 0x19410a403f80ca 0x11603280948083 0xd2026c06500dd 0x194021403580ca)))) (q (q (q (w 0xf4c1e4803e8087 0x2ca032c457083e 0xcac05d406f8546 0x81400d83a4812b) (w 0x4c2ba813f0cba 0x133c0aa80010546 0x25e119854f0286 0x16ac2f381f90491)) (q (w 0x2a60ff80510b22 0xeec102858b002a 0x4c26782330a9e 0x50c00a85908157) (w 0x107c1e983c9007e 0x14405582ad08ae 0x4c27d857d099e 0xfe119854f02aa))) (q (q (w 0xf3c0d4818f0669 0x234228864d01da 0x2361dd86cd040a 0x1d2055c5e30029) (w 0xab423a84570172 0x2ce119854f0c9a 0x2cc10280a900f5 0xeec267803f0286)) (q (w 0x8cc2a785910ad6 0x120c23d820e807f 0xdfc090811705b6 0x15f42d681870316) (w 0x8cc2a7859109f6 0x181c0ac853c80f7 0x134c02585b30cf6 0xfcc05c81d10742)))))) (q (q (q (q (q (w 0x113c2cf807b026a 0x115c20f844b0bce 0xfc2b582050d9a 0x2ac119854f0002) (w 0xd203dc2a30aea 0x1ec2c285af00be 0x1b34225844f0b3e 0x2ac2c8856b09f6)) (q (w 0xfa03dc5750546 0x2ac000857509fe 0x4fc17240a98546 0x2ac000803f0bce) (w 0xa8c2b585850aea 0x16c06a80088167 0x25c05483f30a7a 0xcf416d837f026a))) (q (q (w 0xab40ff84b701f6 0x16441dd844b0902 0x15d40558001007e 0x15ac23a807b0b16) (w 0x12da01fc0b30546 0x162c01f80b90b8e 0xfe1dd800100f6 0xb5416680750915)) (q (w 0xcf427482db05a6 0x12dc07d80a30a5e 0x15ac02c83bb03fe 0xfc29481390546) (w 0x26203dc0ab0b22 0x16b4225844f00aa 0x4e403d8055855a 0x16405585910aea)))) (q (q (q (w 0xa8c2b5803f0a52 0x14a402c805480f7 0x53420740558ad6 0x2940a74097896e) (w 0x12dc19e82db0782 0x133c09d805503fe 0x1ec2a780f9012e 0x16442ba856b0776)) (q (w 0xfc29482a30156 0x12dc07b866e80f7 0x4e409d854f099e 0x162c1028055026a) (w 0x16442ba800100f6 0xfc29482a30156 0x53c04e833c80ab 0x16e42c5800101f6))) (q (q (w 0x110c25b81ff040a 0x161423a82e50cba 0xfc294805900aa 0xeec151856b0aea) (w 0x15609d8042807f 0x4ba03dc0d70851 0x25e086800d02ce 0x27609c814106f9)) (q (w 0xf1c1e880310089 0x11602786290816 0xc2200fc031003d 0x3ec000403181b2) (w 0x28e0ff861c809f 0x2a623583ef0331 0xa8c009849f0001 0x2ce28285888157))))) (q (q (q (q (w 0x2d61ca85e30a75 0x167c2f0809b06f9 0x106426d80008137 0x3c204dc1430136) (w 0x20409d8045009a 0x81c27685330692 0x150a022c39508ba 0x11406e809b00c6)) (q (w 0x1fc011850b016a 0x19415640458546 0x10e02182a8809b 0x1e421280a30839) (w 0x1ba031c3bb0632 0x8440e440038006 0x122c170837d06ba 0x50c0868397088e))) (q (q (w 0x2404a800080cb 0x1be0a9800302f2 0x961dd80250969 0x19440ac8085006d) (w 0x324245822b07a6 0x78c1ae837d092e 0xde0a180830422 0xa6c30f4027804e)) (q (w 0x5d42d6802106ba 0xc640c6842503fe 0x13cc026407f8776 0x50c06f82050aee) (w 0xa6c242408180a2 0x104c05382f70492 0x204042c0510286 0x50c03f80270103)))) (q (q (q (w 0xe402280250156 0x9e11981230776 0x50c1ce839f0509 0x9c01f83fb0073) (w 0x962f180250466 0x57400481a5034d 0xc0f1817907fa 0x1372013c3bb02a6)) (q (w 0x179424280710536 0x256151855f0492 0x2540d780270ad9 0x14c417c80830422) (w 0x157c022805100ca 0x150c2b981430546 0x19c2012c233004a 0x6a424985ed02b6))) (q (q (w 0x54c04c835107ce 0x9e09d80530776 0x14624584030901 0xaa2029c15305a5) (w 0x179c1e4844b00aa 0x17b433f864d088e 0x14e1dd805280ab 0xdc03f82050109)) (q (w 0x11412681b9009a 0x13ac151850b0046 0x19601285270a3e 0x1c403981630941) (w 0xf429182050cf6 0x148a038c5150776 0x12840ff82050206 0x1c2039c1af0c9a)))))))) (q (q (q (q (q (q (w 0x1cc29081530196 0x6e402280650a2e 0x9415180230a16 0x814059803e80cb) (w 0x14ec026839303fe 0x202026c57b09f2 0xe401f8063006e 0x8c022824d009a)) (q (w 0x19401282a30a16 0x103414f812a806f 0x23422b844b014a 0xeec01e85890d9a) (w 0x162201cc393007e 0x12d40ff82050206 0xe42c181af0c9a 0x153429d8393007e))) (q (q (w 0x14c04f80c48073 0x152013c13b004e 0x136277854507b2 0x18e04f82e50a69) (w 0x15620984f500a9 0x3fc02a85c90d99 0x14415d837f05b6 0xa8c013804d00c6)) (q (w 0x7a013c3990276 0x19fc17f84470792 0x6a41f3844f0bda 0xe4c09d80530132) (w 0xf242258042803f 0x19fc32684470bce 0x13b400f85bb0bda 0x9c01f82230726)))) (q (q (q (w 0x8c01b80390276 0x9402282a30a16 0x4200fc5e300ca 0x14c0f181f30422) (w 0x25407f85428023 0x15b42cd81af0ade 0xdfc1ae82db0022 0x14c417c80510c2a)) (q (w 0x14742f185730276 0x8c022850b003e 0x2008c2a3004a 0x274123401f80f6) (w 0x962cf83cd0bc2 0x9e00885e3090d 0x814264804f0249 0x197401bc49903fe))) (q (q (w 0x1bc2634039835e 0x131415184c30072 0x1b412940438022 0x240c081c90076) (w 0x3404b812f00c2 0xb92006c19f021a 0xe7426382a90be2 0x43400681350052)) (q (w 0x1334021803f061a 0x4426282a30986 0x1b34264400d804e 0x131c04c803d089e) (w 0x178c18640298072 0x12f412880290077 0x13341dd8027001a 0x130426282a30986))))) (q (q (q (q (w 0x110406d400d8022 0x2c4085817f09e2 0xeec049812f0d6a 0x7c151850b0096) (w 0x7e008800d090e 0x102013c0030861 0x43c01384c7006e 0x12e409a8093025e)) (q (w 0x12c00884c50986 0x7c151800d0a16 0x5e40438008804f 0xe1dd81530006) (w 0x1314266813300fd 0x142c02580110982 0x9c00f82a3001a 0x112c01a85ac8053))) (q (q (w 0xa426486cd040a 0x7c0138003098e 0x131426184cd0972 0x34285804b0022) (w 0x440fb40038546 0x7c099830c803f 0x34025850b0006 0xce2001c0110546)) (q (w 0x4206829f0842 0x132436684570896 0x131c2438153007a 0x130c1dd850b0072) (w 0x12fc2628233097a 0x44151800301ba 0x178c00a80110076 0x1d405281288007)))) (q (q (q (w 0x460348000801b 0x7e15180230026 0x4600180110141 0x113c03c86cd0a6d) (w 0x168420480250832 0xfc2f18395040e 0x35c07540278722 0x9e0138059040e)) (q (w 0x136c02c80250831 0x150c1f5851d0a62 0x400880270ae6 0x84a008c01f072a) (w 0xe4401f846b074e 0xc0008011002a 0x19ec10e800e8023 0xc02e84fe801f))) (q (q (w 0x128a00fc2a30046 0x961ca8001017e 0x11ca013c0bf0a61 0x7942e8812503a6) (w 0x7c1dd8535035e 0x14c4000817f0b6a 0x4407d846f072a 0xba00fc0250002)) (q (w 0x960bf800100ce 0x14d429d805f0a6d 0x940118001017e 0x9c1518011003e) (w 0x101a011c3950002 0xeec003800901e6 0x9600a8022800f 0x7ac1d384950151)))))) (q (q (q (q (w 0x7c01280d701ca 0xc00083bb0046 0xa008c01102fe 0x117c008801f80fa) (w 0x178c00180010022 0xfac01584dc8023 0x103400640238a3a 0x3ec02b400d8776)) (q (w 0xce2012c18d0776 0x4057801102a6 0x3cc13b8008804f 0xb2c00740298002) (w 0x8414d84ab001f 0x12c02d84410052 0x427f86810036 0xae15180130006))) (q (q (w 0xc417c827b001d 0x16c00484410052 0x13fc340801b0096 0xc00083bb0056) (w 0xfd200dc2a30026 0x41dd80f508d2 0x2e02c800a8053 0x170c2528049030d)) (q (w 0x64023808b02de 0x2c00782790882 0xa8c00980110006 0x6616580210036) (w 0x2b413a828d0399 0x2c00c800f000a 0xa8c00980010776 0x44010829b0036)))) (q (q (q (w 0x92002c4ab0052 0x3e00080110632 0x2c04782e509c1 0xf4c15180130022) (w 0x1b3422585e708ae 0x3cc13b800f000e 0x9c00d8001000a 0x1c0118530800f)) (q (w 0xa8c00980110066 0x79c03540078036 0x634074802d0182 0x407980110776) (w 0x3e0018091002e 0x441d682fb020d 0x2240b88283001e 0x2403b80470122))) (q (q (w 0x175400880f304ee 0xa6c0018001000a 0x173a002c0070036 0x4e4006844705ca) (w 0xa8c00980010836 0x2c0dc83fb007e 0x9c15180130022 0x54002803f0036)) (w 0x1e00f80058bc6 0x1c002801d0005 0x8463058a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h44 h55 h59 h61 h64 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2106565 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u39 Z2013 39),Z3560,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z671,(R (R u109 Z2326 109) u125 125),Z3858,Z671⟩,⟨(R u84 Z1227 84),(R u117 Z2738 117),(R Z4019 u23 23),(R u84 Z1227 84)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3111,Z4155,(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨Z267,(R u109 Z2103 109),Z3620,Z267⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2381 u112 112),(R Z3901 u8 8),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1306 18),(R u127 (R u117 Z2834 117) 127),Z4044,(R u18 Z1306 18)⟩,⟨(R u98 Z1735 98),(R u61 Z3185 61),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2166,Z3719,(R u65 Z449 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2594,Z3925,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1410,(R u61 Z2917 61),Z4068,Z1410⟩,⟨(R u98 Z1826 98),Z3318,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z560 u79 79),Z2259,Z3787,(R Z560 u79 79)⟩,⟨(R u18 Z1087 18),(R Z2670 u20 20),Z3955,(R u18 Z1087 18)⟩,⟨Z1479,Z2969,Z4116,Z1479⟩,⟨(R u34 Z1916 34),Z3452,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2028,Z3577,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z720,Z2341,Z3863,Z720⟩,⟨Z1260,(R (R u117 Z2750 117) u125 125),(R Z4026 u23 23),Z1260⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z3119 u123 123) u128 128),Z4163,(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z401 u71 71),Z2117,Z3641,(R Z401 u71 71)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R Z3907 u8 8),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u127 (R u117 Z2847 117) 127),Z4049,(R (R Z1366 u31 31) u59 59)⟩,⟨Z1746,(R Z3203 u64 64),Z1746,Z1746⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3756,(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2620 u55 55) u59 59),Z3936,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u84 Z1429 84),(R u61 Z2931 61),Z4075,(R u84 Z1429 84)⟩,⟨(R u98 Z1836 98),Z3327,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z615,(R u109 Z2303 109),Z3813,Z615⟩,⟨(R (R Z1180 u71 71) u95 95),Z2681,(R Z3981 u23 23),(R (R Z1180 u71 71) u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2992,Z4122,(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1936 98),Z3464,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2064,Z3591,(R u65 Z130 65)⟩,⟨Z814,Z2345,Z3871,Z814⟩,⟨Z1280,Z2767,(R Z4032 u23 23),Z1280⟩,⟨(R (R Z1656 u95 95) u128 128),(R u63 (R u61 Z3125 61) 63),Z4167,(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z2135 34),Z3672,(R u1 Z411 1)⟩,⟨(R u84 Z951 84),Z2488,(R Z3914 u8 8),(R u84 Z951 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2881 u55 55) u64 64),(R Z4056 u112 112),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1780,Z3223,Z1780,Z1780⟩⟩,⟨⟨(R u15 Z519 15),(R Z2217 u123 123),Z3761,(R u15 Z519 15)⟩,⟨Z1023,Z2636,Z3941,Z1023⟩,⟨Z1439,Z2948,Z4081,Z1439⟩,⟨(R u98 Z1841 98),Z3337,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u15 Z621 15),(R u109 Z2309 109),Z3829,(R u15 Z621 15)⟩,⟨(R u84 Z1213 84),(R u84 Z2692 84),Z3995,(R u84 Z1213 84)⟩,⟨Z1501,(R (R Z3015 u90 90) u114 114),(R Z4138 u112 112),Z1501⟩,⟨(R u98 Z1943 98),Z3489,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z2089 u45 45),Z3616,(R u65 Z227 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R u109 Z2364 109),(R Z3895 u8 8),(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u117 Z2781 117),Z4036,(R (R Z1286 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3177,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2151 98),Z3686,(R u65 Z440 65)⟩,⟨Z961,(R u34 (R u18 Z2551 18) 34),Z3920,Z961⟩,⟨Z1401,(R Z2907 u128 128),Z4062,Z1401⟩,⟨(R (R Z1794 u97 97) u103 103),(R (R Z3227 u125 125) u128 128),(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨(R u15 Z531 15),Z2252,Z3765,(R u15 Z531 15)⟩,⟨(R u117 Z1065 117),(R Z2646 u123 123),Z3946,(R u117 Z1065 117)⟩,⟨(R u61 Z1457 61),(R (R Z2961 u123 123) u125 125),Z4097,(R u61 Z1457 61)⟩,⟨(R u117 (R u109 Z1898 109) 117),Z3439,(R u117 (R u109 Z1898 109) 117),(R u117 (R u109 Z1898 109) 117)⟩⟩,⟨⟨(R u109 Z653 109),(R u109 Z2317 109),Z3833,(R u109 Z653 109)⟩,⟨Z1217,(R u117 Z2730 117),Z4013,Z1217⟩,⟨Z1529,(R (R (R Z3092 u44 44) u59 59) u64 64),Z4147,Z1529⟩,⟨(R u39 (R u7 Z1965 7) 39),Z3498,(R u39 (R u7 Z1965 7) 39),(R u39 (R u7 Z1965 7) 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u39 Z2016 39),Z3561,(R u65 Z24 65)⟩,⟨Z677,(R (R u109 Z2327 109) u125 125),Z3860,Z677⟩,⟨Z1228,(R u117 Z2745 117),(R Z4020 u23 23),Z1228⟩,⟨(R (R Z1552 u86 86) u90 90),Z3113,Z4156,(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2106,Z3632,(R (R Z296 u66 66) u86 86)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u127 (R u109 Z2420 109) 127),(R Z3902 u8 8),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1341,(R u127 Z2837 127),Z4046,Z1341⟩,⟨(R u98 Z1736 98),(R u61 Z3186 61),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2170,Z3721,(R u65 Z450 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2615 u55 55) u59 59),Z3929,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1413,(R u61 Z2918 61),(R Z4070 u112 112),Z1413⟩,⟨(R u98 Z1827 98),Z3321,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R Z564 u79 79),Z2265,Z3789,(R Z564 u79 79)⟩,⟨(R u18 Z1089 18),Z2678,Z3957,(R u18 Z1089 18)⟩,⟨Z1481,Z2977,Z4118,Z1481⟩,⟨(R u34 Z1917 34),Z3460,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2053,Z3578,(R u65 Z118 65)⟩,⟨Z722,Z2342,Z3864,Z722⟩,⟨Z1273,(R (R u117 Z2751 117) u125 125),(R Z4028 u23 23),Z1273⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z3120 u123 123) u128 128),Z4164,(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z402 u71 71),(R u34 Z2122 34),Z3661,(R Z402 u71 71)⟩,⟨(R u84 Z948 84),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z3909 u8 8) u112 112),(R u84 Z948 84)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u127 Z2850 127),Z4050,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u39 Z1751 39),Z3220,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨Z512,(R (R Z2196 u47 47) u59 59),Z3758,Z512⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2623,Z3937,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1430,(R Z2936 u59 59),Z4076,Z1430⟩,⟨(R u98 Z1837 98),Z3328,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z617,(R u109 Z2304 109),Z3817,Z617⟩,⟨(R (R Z1181 u71 71) u95 95),(R u84 Z2682 84),Z3983,(R (R Z1181 u71 71) u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2994,Z4123,(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z1937 98),Z3465,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨Z174,Z2067,Z3613,Z174⟩,⟨Z815,(R u109 Z2361 109),Z3873,Z815⟩,⟨(R (R Z1282 u81 81) u90 90),Z2768,(R Z4033 u23 23),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z1657 u95 95) u128 128),(R u63 (R u61 Z3128 61) 63),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R u34 Z2137 34),Z3680,(R u1 Z414 1)⟩,⟨(R u84 Z952 84),(R Z2513 u53 53),(R Z3915 u8 8),(R u84 Z952 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2883 u55 55) u64 64),Z4057,(R (R Z1393 u95 95) u123 123)⟩,⟨Z1781,(R (R Z3224 u125 125) u128 128),Z1781,Z1781⟩⟩,⟨⟨Z522,(R Z2219 u123 123),Z3762,Z522⟩,⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R Z2641 u123 123),(R Z3943 u23 23),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨(R u84 Z1440 84),Z2958,(R Z4085 u112 112),(R u84 Z1440 84)⟩,⟨Z1852,Z3339,Z1852,Z1852⟩⟩,⟨⟨(R u15 Z630 15),(R u109 Z2311 109),Z3830,(R u15 Z630 15)⟩,⟨(R u84 Z1214 84),(R u84 Z2693 84),Z4005,(R u84 Z1214 84)⟩,⟨Z1502,(R (R Z3016 u90 90) u114 114),(R Z4139 u112 112),Z1502⟩,⟨(R u98 Z1948 98),Z3491,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u109 Z2091 109),Z3617,(R u65 Z237 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2365 109),(R Z3896 u8 8),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1297 18),(R u117 Z2782 117),Z4039,(R u18 Z1297 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u61 Z3182 61),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2154 98),Z3703,(R u65 Z443 65)⟩,⟨Z962,(R u34 (R u18 Z2557 18) 34),(R Z3922 u23 23),Z962⟩,⟨Z1404,(R Z2909 u128 128),Z4063,Z1404⟩,⟨(R (R Z1795 u97 97) u103 103),(R u127 Z3260 127),(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨Z541,Z2253,Z3773,Z541⟩,⟨(R u117 Z1069 117),Z2647,Z3950,(R u117 Z1069 117)⟩,⟨(R u61 Z1466 61),(R (R Z2964 u123 123) u125 125),Z4099,(R u61 Z1466 61)⟩,⟨Z1905,Z3445,Z1905,Z1905⟩⟩,⟨⟨(R u109 Z654 109),(R u109 Z2320 109),Z3848,(R u109 Z654 109)⟩,⟨Z1218,(R u117 Z2732 117),Z4015,Z1218⟩,⟨Z1530,(R (R Z3093 u59 59) u64 64),Z4149,Z1530⟩,⟨(R u39 (R u7 Z1971 7) 39),Z3500,(R u39 (R u7 Z1971 7) 39),(R u39 (R u7 Z1971 7) 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u39 Z2019 39),Z3572,(R u65 Z25 65)⟩,⟨Z681,(R (R u109 Z2328 109) u125 125),Z3861,Z681⟩,⟨Z1235,(R (R u117 Z2747 117) u125 125),(R Z4023 u23 23),Z1235⟩,⟨Z1617,Z3117,Z4157,Z1617⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u109 Z2109 109),Z3637,(R (R Z298 u66 66) u86 86)⟩,⟨Z917,(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z3903 u8 8),Z917⟩,⟨(R (R Z1363 u31 31) u59 59),(R u127 Z2841 127),Z4047,(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1739 98),(R u61 Z3187 61),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3722,(R u65 Z452 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2616 u55 55) u59 59),(R Z3931 u112 112),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u84 Z1425 84),(R u61 Z2919 61),Z4071,(R u84 Z1425 84)⟩,⟨(R u98 Z1828 98),Z3323,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z2269,Z3791,(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1177 u95 95),Z2679,Z3958,(R Z1177 u95 95)⟩,⟨Z1490,Z2978,Z4120,Z1490⟩,⟨Z1929,Z3462,Z1929,Z1929⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2056,Z3579,(R u65 Z128 65)⟩,⟨(R u15 (R u7 Z735 7) 15),Z2343,Z3866,(R u15 (R u7 Z735 7) 15)⟩,⟨Z1274,(R (R u117 Z2752 117) u125 125),(R Z4030 u23 23),Z1274⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z3121 u123 123),Z4165,(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R Z404 u71 71),(R u34 Z2125 34),Z3668,(R Z404 u71 71)⟩,⟨(R u84 Z949 84),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R Z3910 u8 8),(R u84 Z949 84)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2859,Z4051,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u39 Z1752 39),Z3221,(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩,⟨⟨(R u15 Z513 15),Z2198,Z3759,(R u15 Z513 15)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2624,Z3938,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u84 Z1437 84),Z2946,Z4077,(R u84 Z1437 84)⟩,⟨(R u98 Z1839 98),Z3333,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z618,(R u109 Z2306 109),Z3823,Z618⟩,⟨Z1182,Z2690,Z3985,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),Z2997,(R Z4135 u112 112),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z1938 98),Z3467,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z2068,Z3614,(R u84 Z175 84)⟩,⟨Z817,(R u109 Z2362 109),Z3875,Z817⟩,⟨(R (R Z1283 u81 81) u90 90),Z2769,Z4034,(R (R Z1283 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 (R u61 Z3137 61) 63),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2145 98),Z3683,(R u1 Z421 1)⟩,⟨(R u84 Z953 84),(R u117 Z2525 117),(R Z3916 u8 8),(R u84 Z953 84)⟩,⟨Z1394,(R (R Z2884 u55 55) u64 64),Z4059,Z1394⟩,⟨Z1782,(R (R Z3225 u125 125) u128 128),Z1782,Z1782⟩⟩,⟨⟨(R u15 Z524 15),(R Z2221 u123 123),Z3763,(R u15 Z524 15)⟩,⟨Z1063,(R Z2642 u123 123),Z3944,Z1063⟩,⟨Z1447,(R (R Z2959 u123 123) u125 125),Z4091,Z1447⟩,⟨(R (R (R Z1877 u5 5) u45 45) u53 53),Z3434,(R (R (R Z1877 u5 5) u45 45) u53 53),(R (R (R Z1877 u5 5) u45 45) u53 53)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R u109 Z2313 109),Z3831,(R (R Z643 u5 5) u45 45)⟩,⟨(R u84 Z1215 84),(R u117 Z2727 117),Z4009,(R u84 Z1215 84)⟩,⟨Z1503,(R (R Z3017 u90 90) u114 114),(R Z4140 u112 112),Z1503⟩,⟨(R u98 Z1949 98),Z3495,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R u109 Z2096 109),Z3618,(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2374,(R Z3898 u8 8),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1303 18),(R u117 Z2787 117),(R Z4041 u112 112),(R u18 Z1303 18)⟩,⟨(R u34 Z1723 34),(R u61 Z3183 61),(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2157 98),Z3706,(R u65 Z446 65)⟩,⟨Z963,(R u34 (R u18 Z2560 18) 34),Z3923,Z963⟩,⟨Z1406,(R Z2910 u128 128),Z4064,Z1406⟩,⟨Z1799,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1799,Z1799⟩⟩,⟨⟨Z546,Z2257,Z3774,Z546⟩,⟨(R (R Z1070 u81 81) u86 86),Z2652,(R Z3952 u112 112),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1468 u31 31),Z2965,Z4101,(R Z1468 u31 31)⟩,⟨(R u34 Z1910 34),Z3446,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u109 Z663 109),(R (R u109 Z2323 109) u125 125),Z3849,(R u109 Z663 109)⟩,⟨(R u84 Z1225 84),(R u117 Z2733 117),(R Z4017 u23 23),(R u84 Z1225 84)⟩,⟨Z1536,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4151,Z1536⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3505,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2025,Z3575,(R u65 Z28 65)⟩,⟨(R Z695 u16 16),Z2329,Z3862,(R Z695 u16 16)⟩,⟨Z1248,(R (R u117 Z2748 117) u125 125),(R (R Z4025 u23 23) u112 112),Z1248⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z3118 u123 123) u128 128),Z4162,(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z400 u71 71),(R Z2114 u97 97),Z3639,(R Z400 u71 71)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z2457 u16 16) u44 44) u47 47),(R Z3904 u8 8),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 (R u117 Z2843 117) 127),Z4048,(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3194,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z486,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3724,Z486⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2619 u55 55) u59 59),Z3934,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u84 Z1428 84),Z2922,Z4073,(R u84 Z1428 84)⟩,⟨(R u98 Z1829 98),Z3325,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z2271 u112 112),Z3799,(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1179 u71 71) u95 95),(R u84 Z2680 84),Z3960,(R (R Z1179 u71 71) u95 95)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2990,Z4121,(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1932 98),Z3463,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2059 u103 103) u112 112),Z3589,(R u65 Z129 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2344,Z3868,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1277,Z2753,(R Z4031 u23 23),Z1277⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),Z4166,(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z406,(R u34 Z2134 34),Z3670,Z406⟩,⟨(R u84 Z950 84),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z3912 u8 8),(R u84 Z950 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2880 u55 55) u64 64),Z4054,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u39 Z1763 39),Z3222,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u15 Z518 15),Z2207,Z3760,(R u15 Z518 15)⟩,⟨(R u84 Z1021 84),Z2633,Z3939,(R u84 Z1021 84)⟩,⟨(R u84 Z1438 84),Z2947,Z4078,(R u84 Z1438 84)⟩,⟨(R u98 Z1840 98),Z3335,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u15 Z619 15),(R u109 Z2307 109),Z3826,(R u15 Z619 15)⟩,⟨Z1197,(R u84 Z2691 84),Z3987,Z1197⟩,⟨Z1500,Z3003,(R Z4137 u112 112),Z1500⟩,⟨(R u98 Z1942 98),Z3488,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2080,Z3615,(R u84 Z184 84)⟩,⟨Z820,(R u109 Z2363 109),Z3881,Z820⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2778 u53 53),Z4035,(R (R Z1285 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z2148 98),Z3684,(R u1 Z424 1)⟩,⟨Z960,(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z3917 u8 8),Z960⟩,⟨Z1400,(R Z2906 u128 128),Z4061,Z1400⟩,⟨Z1792,(R (R Z3226 u125 125) u128 128),Z1792,Z1792⟩⟩,⟨⟨(R u15 Z525 15),(R Z2222 u123 123),Z3764,(R u15 Z525 15)⟩,⟨(R u117 Z1064 117),(R Z2645 u123 123),Z3945,(R u117 Z1064 117)⟩,⟨(R u61 Z1454 61),(R (R Z2960 u123 123) u125 125),Z4095,(R u61 Z1454 61)⟩,⟨(R u117 (R u109 Z1886 109) 117),Z3437,(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩,⟨⟨(R u109 Z651 109),(R u109 Z2315 109),Z3832,(R u109 Z651 109)⟩,⟨Z1216,(R u117 Z2729 117),Z4011,Z1216⟩,⟨Z1504,Z3086,Z4141,Z1504⟩,⟨(R u98 Z1950 98),Z3496,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u109 Z2102 109),Z3619,(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2375,(R (R Z3900 u8 8) u23 23),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1305 18),(R (R Z2805 u86 86) u114 114),Z4042,(R u18 Z1305 18)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u61 Z3184 61),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2160 98),Z3716,(R u65 Z447 65)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u34 (R u18 Z2561 18) 34),Z3924,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1407,Z2912,Z4065,Z1407⟩,⟨(R u34 Z1812 34),Z3317,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨Z554,Z2258,Z3784,Z554⟩,⟨(R u18 Z1082 18),Z2653,Z3953,(R u18 Z1082 18)⟩,⟨Z1478,Z2966,(R Z4115 u112 112),Z1478⟩,⟨(R u34 Z1911 34),Z3449,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u109 Z664 109),(R (R u109 Z2325 109) u125 125),Z3854,(R u109 Z664 109)⟩,⟨(R u84 Z1226 84),(R u117 Z2736 117),(R Z4018 u23 23),(R u84 Z1226 84)⟩,⟨Z1542,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4154,Z1542⟩,⟨Z2011,Z3524,Z2011,Z2011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
