import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577926 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1071953480082866318) (lf 8120901705) (lf 13087408144)) (node (lf 783705509597364358) (lf 100617327796375) (lf 531481937547378726) (lf 1335363)) (node (lf 50031738724379) (lf 1679555) (lf 4501537042520553046098) (lf 133053792796736)) (node (lf 1368103) (lf 1695823) (lf 1056881) (lf 1368103))) (node (node (lf 13355786375) (lf 97318524526737) (lf 4501428942933745877018) (lf 13087473688)) (node (lf 3025491222364862709779) (lf 94300641405253634983526424) (lf 66528037642343) (lf 100067235512366)) (node (lf 14832345229) (lf 13893165191) (lf 136905641320661) (lf 16644595832)) (node (lf 1384489) (lf 5436465169) (lf 3227941) (lf 1384489))) (node (node (lf 10403029131) (lf 102816619602099) (lf 6376087631) (lf 113260167282716)) (node (lf 117108525703317) (lf 12550840477) (lf 130307900334251) (lf 12214362166)) (node (lf 2214797329) (lf 15638077641) (lf 66528440164409) (lf 15435874405)) (node (lf 90068884532266470469812234) (lf 1089987672217763986) (lf 3162439) (lf 90068884532266470469812234))) (node (node (lf 1171471) (lf 3825639445) (lf 8929260084949279064226) (lf 13825064990)) (node (lf 48932092846101) (lf 576496490189815840) (lf 16040943847) (lf 12483076154)) (node (lf 1859747) (lf 1053955576127045770) (lf 8255266907) (lf 16241279088)) (node (lf 7315267629) (lf 14564352151) (lf 3309933) (lf 7315267629)))) (node (node (node (lf 1597575) (lf 35737416622125) (lf 16711885013) (lf 126453501706256)) (node (lf 2951695242168969052172) (lf 100617260679318) (lf 128108608643271) (lf 737315)) (node (lf 102814874558611) (lf 1876169) (lf 134706483716307) (lf 737347)) (node (lf 127005338443943) (lf 423381800648753166) (lf 3187075) (lf 127005338443943))) (node (node (lf 11208417415) (lf 106114751766673) (lf 6241869909) (lf 126454038577176)) (node (lf 12013723795) (lf 67074169126954) (lf 136904835915945) (lf 13087653934)) (node (lf 35736342749213) (lf 1646665) (lf 16712114389) (lf 126457662455886)) (node (lf 7046897705) (lf 7583965201) (lf 3244331) (lf 7046897705))) (node (node (lf 13624270987) (lf 133602810945683) (lf 6241853521) (lf 128653330300956)) (node (lf 30238650343447) (lf 1532061) (lf 1071986469458690218) (lf 12214640694)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 4722911483303528562744) (lf 1876080)) (node (lf 129205167038635) (lf 7852433429) (lf 3211609) (lf 129205167038635))) (node (node (lf 25840603750411) (lf 16443154611) (lf 893029) (lf 15435874334)) (node (lf 84122774184073) (lf 614467) (lf 16040911023) (lf 12483166266)) (node (lf 827445) (lf 7315628109) (lf 2007277) (lf 827445)) (node (lf 15906218155) (lf 14967005383) (lf 3309941) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 35737416622097) (lf 16711884953) (lf 136349106503696)) (node (lf 6493974569610265067656) (lf 35737953558553) (lf 131407143526567) (lf 15436374118)) (node (lf 102265051635850) (lf 1026937276964864194) (lf 134156727894226) (lf 15436636262)) (node (lf 100617059360903) (lf 8781587041621250719886) (lf 3227913) (lf 100617059360903))) (node (node (lf 9740205152083657170950) (lf 864788446778294416) (lf 6241755165) (lf 136349643374616)) (node (lf 14161436819) (lf 12550824107) (lf 1117020815994978472) (lf 15369355310)) (node (lf 2214846489) (lf 7047159881) (lf 8121147495) (lf 136353267253326)) (node (lf 11879653513) (lf 114912791167120) (lf 3211577) (lf 11879653513))) (node (node (lf 7453250302387237781643) (lf 133603213598867) (lf 576512435524599840) (lf 286750)) (node (lf 10268893331) (lf 1581229) (lf 1941613) (lf 12214730806)) (node (lf 105563922071704) (lf 50033081278475) (lf 136905574121688) (lf 16644874360)) (node (lf 129204361715851) (lf 14832836821) (lf 3228003) (lf 129204361715851))) (node (node (lf 43433863667727) (lf 65424767508531) (lf 1941733) (lf 16643981342)) (node (lf 972865490711134356) (lf 1663171) (lf 576522881959002192) (lf 13087801408)) (node (lf 1482915) (lf 15906480331) (lf 1056887) (lf 1482915)) (node (lf 1433647) (lf 122060287918278) (lf 83572547584016) (lf 1433647)))) (node (node (node (lf 4764852231) (lf 62126769446953) (lf 51133398278219) (lf 95667712540696)) (node (lf 7674638256168252833928) (lf 35737953542169) (lf 1044962122311188646) (lf 16241279011)) (node (lf 414348759850500108) (lf 13893181639) (lf 2007157) (lf 1597552)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3277077) (lf 6715398561535624495238))) (node (node (lf 110511187435657) (lf 63225878470707) (lf 1826911) (lf 100066027552796)) (node (lf 46731190542357) (lf 12953542837) (lf 549498535348551722) (lf 133052584837166)) (node (lf 35736342732825) (lf 14564270279) (lf 7986798647) (lf 15704342618)) (node (lf 1400875) (lf 12470512450370236071954) (lf 3227973) (lf 1400875))) (node (node (lf 112709673787531) (lf 1482805) (lf 106993846205060452603936802) (lf 12482723870)) (node (lf 12282159251) (lf 864793395117523100) (lf 15906726093) (lf 12482797626)) (node (lf 811043) (lf 129206375243915) (lf 16712007896) (lf 136354877866086)) (node (lf 8633859947400709554314) (lf 16443416725) (lf 3228009) (lf 8633859947400709554314))) (node (node (lf 113809185431687) (lf 531455546046693414) (lf 65427989127207) (lf 12215148598)) (node (lf 1269787) (lf 827469) (lf 1990771) (lf 15369502784)) (node (lf 1482925) (lf 14027432077) (lf 1949918) (lf 1482925)) (node (lf 25841342136334) (lf 122059885166742) (lf 95667175669776) (lf 25841342136334))))) (node (node (node (node (lf 1138823) (lf 1071953480082833550) (lf 5973286937) (lf 113259361976336)) (node (lf 927820697673220230) (lf 100617260679318) (lf 531481937547149350) (lf 1597603)) (node (lf 50029859659795) (lf 1745091) (lf 4501537042520553046066) (lf 136352327729216)) (node (lf 56628540203047) (lf 423382350740144198) (lf 8657969217) (lf 56628540203047))) (node (node (lf 10134610055) (lf 106114751783081) (lf 4501428942933745811482) (lf 113259898847256)) (node (lf 10134659219) (lf 1531963) (lf 108807751456828358694338600) (lf 102266258800686)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 136905641320629) (lf 13825163342)) (node (lf 2751782921) (lf 62127843434513) (lf 3260709) (lf 2751782921))) (node (node (lf 13624254603) (lf 100617462112403) (lf 6376087583) (lf 10469720092)) (node (lf 954862087519248530) (lf 1532085) (lf 131407411962027) (lf 13087719478)) (node (lf 4362346521) (lf 15638143177) (lf 66528306077753) (lf 15436914790)) (node (lf 102816082665643) (lf 6241853525) (lf 3211591) (lf 102816082665643))) (node (node (lf 25840603766799) (lf 7852204085) (lf 8929278099347788546210) (lf 737310)) (node (lf 48932092846089) (lf 12953452704) (lf 16040943823) (lf 15369453626)) (node (lf 368681) (lf 1679437) (lf 8255266875) (lf 16643981424)) (node (lf 11879686315) (lf 14967054535) (lf 3285391) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 62125695688749) (lf 14564368537) (lf 128652524994576)) (node (lf 2951695242168969052168) (lf 12282282134) (lf 128108608643239) (lf 1335386)) (node (lf 102814874558603) (lf 1745101) (lf 134706483716275) (lf 1597530)) (node (lf 100616656707719) (lf 131405666967751) (lf 3285391) (lf 100616656707719))) (node (node (lf 13355901063) (lf 106114751733905) (lf 6241869901) (lf 128653061865496)) (node (lf 14161207443) (lf 67074169126938) (lf 128108608430249) (lf 113261375242286)) (node (lf 2214846493) (lf 5973286983) (lf 16712114357) (lf 128656685744206)) (node (lf 11879653543) (lf 114912858316945) (lf 3244337) (lf 11879653543))) (node (node (lf 11476885643) (lf 102816619585683) (lf 576512435524665424) (lf 10469900316)) (node (lf 30238650327059) (lf 12953493661) (lf 1071986469458493610) (lf 15369420854)) (node (lf 106113677893777) (lf 1663051) (lf 4722911483303528431672) (lf 16241279077)) (node (lf 129204227498123) (lf 14564368595) (lf 3277145) (lf 129204227498123))) (node (node (lf 43432789794827) (lf 1482901) (lf 958565) (lf 15704342558)) (node (lf 119307817394327) (lf 680003) (lf 16040714415) (lf 133053390143546)) (node (lf 10773348927599370633250) (lf 6241755149) (lf 2007261) (lf 10773348927599370633250)) (node (lf 1450157) (lf 14967005335) (lf 3252619) (lf 1450157)))) (node (node (node (lf 1597587) (lf 62126769446959) (lf 136903762026649) (lf 85772107743256)) (node (lf 7674566190327676371080) (lf 66524816023607) (lf 131407143297191) (lf 15704809578)) (node (lf 102264984453258) (lf 1630279) (lf 134156727894194) (lf 15704342595)) (node (lf 127005875364007) (lf 8781650092566125297806) (lf 3244301) (lf 127005875364007))) (node (node (lf 84122371432583) (lf 1466419) (lf 14832803997) (lf 10469228572)) (node (lf 7748434236364146507923) (lf 12550824091) (lf 1925227) (lf 126455514972206)) (node (lf 35736342749201) (lf 5973286921) (lf 8121147447) (lf 827482)) (node (lf 15637815465) (lf 114912656949392) (lf 3350935) (lf 15637815465))) (node (node (lf 9887797121270329483274) (lf 6863008549520194945170) (lf 576512435256164384) (lf 1335326)) (node (lf 100615582834823) (lf 1581213) (lf 62129722712141) (lf 133053121708086)) (node (lf 105563922071696) (lf 99740291233316286277107722) (lf 16712106216) (lf 128658296356966)) (node (lf 129205167022219) (lf 16443449557) (lf 3309923) (lf 129205167022219))) (node (node (lf 96216999387275) (lf 65424767508519) (lf 2007269) (lf 11677319203)) (node (lf 972861642219094152) (lf 1728707) (lf 576522881959002160) (lf 113262583201856)) (node (lf 1417385) (lf 13758980237) (lf 1007735) (lf 1417385)) (node (lf 26391433527334) (lf 122060287918230) (lf 85771570872336) (lf 26391433527334)))) (node (node (node (lf 4765048839) (lf 62126769446929) (lf 67626206978123) (lf 100065759117336)) (node (lf 3422724115) (lf 66524816023605) (lf 1071984270166769830) (lf 16241680498)) (node (lf 10805813403) (lf 15503794375) (lf 13724904574675183108148) (lf 16241279043)) (node (lf 8486285992611741450374) (lf 5436465229) (lf 3293461) (lf 8486285992611741450374))) (node (node (lf 900812294652502150) (lf 63225878437907) (lf 778331) (lf 102265050841116)) (node (lf 10182981059645553156114) (lf 12953542829) (lf 549498535348355114) (lf 136351119769646)) (node (lf 2214830105) (lf 15638012103) (lf 2039929) (lf 917594)) (node (lf 32438747504683) (lf 16309199059) (lf 3260741) (lf 32438747504683))) (node (node (lf 95118293082253) (lf 3825639475) (lf 106994141370980030466244642) (lf 12885426206)) (node (lf 12282159239) (lf 1581121) (lf 15906726061) (lf 13087752250)) (node (lf 1368227) (lf 129206509461643) (lf 8255332459) (lf 15704391786)) (node (lf 8633913990596238000266) (lf 9003002018649834406036) (lf 3309929) (lf 8633913990596238000266))) (node (node (lf 113811198713999) (lf 531455546046693398) (lf 65427854876743) (lf 12482723875)) (node (lf 32437673631771) (lf 827477) (lf 67627817787443) (lf 126456722931776)) (node (lf 1876141) (lf 15906611405) (lf 8658034801) (lf 1876141)) (node (lf 96218744414351) (lf 1777753) (lf 100065222246416) (lf 96218744414351))))) (node (node (node (node (lf 1204359) (lf 1071952929991475342) (lf 8120901657) (lf 9664413712)) (node (lf 927837190347636870) (lf 12282380454) (lf 531481387455791142) (lf 13825064995)) (node (lf 50029859659787) (lf 1679561) (lf 4501528034770401509426) (lf 13825065027)) (node (lf 100617059377319) (lf 423382350740144142) (lf 1056833) (lf 100617059377319))) (node (node (lf 11208351879) (lf 97318524493969) (lf 4501428942383386017818) (lf 10201284632)) (node (lf 12013707411) (lf 67623924949035) (lf 108807751488355205353373736) (lf 105564793733166)) (node (lf 1318945) (lf 15503777927) (lf 16443662549) (lf 13825253454)) (node (lf 7046766631) (lf 7583965261) (lf 3309861) (lf 7046766631))) (node (node (lf 10403045515) (lf 133602945179827) (lf 6375989279) (lf 15369207836)) (node (lf 1237015) (lf 12550774941) (lf 129207851638955) (lf 113261912113206)) (node (lf 4362346513) (lf 14564270217) (lf 66527500640313) (lf 15705350250)) (node (lf 96218878664843) (lf 5973385237) (lf 3244363) (lf 96218878664843))) (node (node (lf 43432789811215) (lf 1482931) (lf 827491) (lf 827422)) (node (lf 3246879176145877778452) (lf 1597507) (lf 16040943791) (lf 126456320278586)) (node (lf 827433) (lf 6241755211) (lf 8255135803) (lf 136355683172466)) (node (lf 1417387) (lf 14967054487) (lf 3195253) (lf 1417387)))) (node (node (node (lf 1335435) (lf 35737416622121) (lf 16711885001) (lf 9664593936)) (node (lf 88520417992841) (lf 100617260679318) (lf 131407277777063) (lf 1876131)) (node (lf 85772310036618) (lf 1876173) (lf 134706483585203) (lf 1876163)) (node (lf 127005875314855) (lf 8781650092566125297862) (lf 3326211) (lf 127005875314855))) (node (node (lf 13356032135) (lf 864788446912544936) (lf 6241869853) (lf 10201464856)) (node (lf 12013756563) (lf 67074169061402) (lf 136904835670185) (lf 11677679662)) (node (lf 18144022437905) (lf 7047028807) (lf 9150688575524852891828) (lf 13825343566)) (node (lf 11342766217) (lf 114912858284177) (lf 3162419) (lf 11342766217))) (node (node (lf 13624369291) (lf 133603213631667) (lf 423388948413939744) (lf 133051376877596)) (node (lf 30238650327047) (lf 1581237) (lf 1062978719843958954) (lf 126456051843126)) (node (lf 106113677861009) (lf 50033081294923) (lf 4722911483302723125304) (lf 16242221170)) (node (lf 102816082649227) (lf 14832804051) (lf 3318163) (lf 102816082649227))) (node (node (lf 25840603750407) (lf 2007221) (lf 1876195) (lf 917534)) (node (lf 720660063086346376) (lf 811075) (lf 1076488969238724782) (lf 136351925076026)) (node (lf 1384611) (lf 14027432139) (lf 16376496348) (lf 1384611)) (node (lf 15906250925) (lf 14161600663) (lf 3187075) (lf 15906250925)))) (node (node (node (lf 873787397950750854) (lf 62125695688721) (lf 136903761928345) (lf 10200793112)) (node (lf 7674638247921714299016) (lf 31339772715033) (lf 1071984270166999238) (lf 917539)) (node (lf 1286173) (lf 56630151028807) (lf 134156727763122) (lf 15705071722)) (node (lf 127005338427527) (lf 8781650092566125265038) (lf 3293453) (lf 127005338427527))) (node (node (lf 92919001325703) (lf 63225475784723) (lf 14832738461) (lf 10940022812)) (node (lf 15944596496403) (lf 12550758555) (lf 59930564976683) (lf 128654538260526)) (node (lf 2214846481) (lf 7047028745) (lf 7986896999) (lf 1876058)) (node (lf 15637749897) (lf 1728595) (lf 3178821) (lf 15637749897))) (node (node (lf 9887797121271134789642) (lf 8929061901273753084066) (lf 1859683) (lf 11677319198)) (node (lf 10268893319) (lf 1482909) (lf 62129722712109) (lf 136351656640566)) (node (lf 352291) (lf 129206509478091) (lf 16712106200) (lf 15435956326)) (node (lf 6862972516324592599178) (lf 14564368533) (lf 3342691) (lf 6862972516324592599178))) (node (node (lf 113809185431691) (lf 65424633258023) (lf 1892455) (lf 11678277678)) (node (lf 972865490711134344) (lf 1859779) (lf 576522881958805552) (lf 12885639232)) (node (lf 1482921) (lf 14832771277) (lf 70376932425822) (lf 1482921)) (node (lf 26391433527310) (lf 118761350283414) (lf 9663922192) (lf 26391433527310)))) (node (node (node (lf 10134560903) (lf 91882494649641645356941328) (lf 67626206978075) (lf 102264782405656)) (node (lf 3422740499) (lf 35737953443865) (lf 1071983720075411622) (lf 16643981347)) (node (lf 10537361549) (lf 13490512007) (lf 13724918087123332661300) (lf 16241942642)) (node (lf 8486322021408760414342) (lf 5436465225) (lf 3178789) (lf 8486322021408760414342))) (node (node (lf 1138699) (lf 92487031301390908245950482) (lf 778319) (lf 105563585773596)) (node (lf 86321931657363) (lf 12953542813) (lf 549497984988561450) (lf 102266795671606)) (node (lf 2214830097) (lf 13490512009) (lf 66528440295513) (lf 16241279066)) (node (lf 32438747488267) (lf 14295916691) (lf 3293509) (lf 32438747488267))) (node (node (lf 112710479126669) (lf 3557187605) (lf 133606435250403) (lf 548894)) (node (lf 819738705199775878) (lf 70373106712608) (lf 15906480301) (lf 113262180548666)) (node (lf 1400995) (lf 927853687049044106) (lf 8255332443) (lf 133056611369066)) (node (lf 1417261) (lf 14967054547) (lf 3342697) (lf 1417261))) (node (node (lf 113811198697611) (lf 531455546046595094) (lf 65427854647335) (lf 12483584058)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 64329148424243) (lf 128655746220096)) (node (lf 1876149) (lf 14832738445) (lf 1056889) (lf 1876149)) (node (lf 792729753094504590) (lf 8120901717) (lf 102264245534736) (lf 792729753094504590))))) (node (node (node (node (lf 1335431) (lf 1450033) (lf 12691900403601361141784) (lf 15369109520)) (node (lf 1187857) (lf 12282380438) (lf 131407277777123) (lf 13825761358)) (node (lf 50031738740763) (lf 1745097) (lf 4501537041969656250418) (lf 13826023502)) (node (lf 96218610196615) (lf 423382350740111374) (lf 3162371) (lf 96218610196615))) (node (node (lf 13355835527) (lf 106114751783057) (lf 1810525) (lf 15369175064)) (node (lf 10403111059) (lf 32438948806682) (lf 136904835915977) (lf 11677491246)) (node (lf 18144022470681) (lf 8486430125394151096454) (lf 16443662517) (lf 15369617486)) (node (lf 3825606697) (lf 7583965257) (lf 3326245) (lf 3825606697))) (node (node (lf 11476787339) (lf 133603213615283) (lf 1827023) (lf 126454307012636)) (node (lf 17044108140563) (lf 1532077) (lf 1071986469458690250) (lf 12214550582)) (node (lf 88521223381137) (lf 15638012041) (lf 4722911483303528562776) (lf 917605)) (node (lf 129204361732267) (lf 7852499029) (lf 3162451) (lf 129204361732267))) (node (node (lf 43433863553039) (lf 12148170901) (lf 860261) (lf 1875998)) (node (lf 3246879176145877778440) (lf 581699) (lf 16040911055) (lf 128655343566906)) (node (lf 827437) (lf 6241787981) (lf 16443613405) (lf 827437)) (node (lf 11611234445) (lf 14564253847) (lf 3277173) (lf 11611234445)))) (node (node (node (lf 1597579) (lf 62125695688745) (lf 14564270233) (lf 133050571571216)) (node (lf 97317584773257) (lf 31339772813337) (lf 128108608413863) (lf 15435874339)) (node (lf 102265051635858) (lf 1876181) (lf 133605898215603) (lf 15435874371)) (node (lf 127004935774343) (lf 8191291231262545068174) (lf 3350935) (lf 127004935774343))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 6241820701) (lf 133051108442136)) (node (lf 14161240211) (lf 549471593488007194) (lf 1049465172316979368) (lf 11677769774)) (node (lf 35736342749209) (lf 7047094345) (lf 8121147507) (lf 133054732320846)) (node (lf 15637749927) (lf 114912791199888) (lf 3277107) (lf 15637749927))) (node (node (lf 13624500363) (lf 133602945163411) (lf 576512435524665376) (lf 136349911810076)) (node (lf 100615582834835) (lf 12953428125) (lf 1071985919098699946) (lf 128655075131446)) (node (lf 88521156264080) (lf 58829979639883) (lf 136905641238745) (lf 16643981413)) (node (lf 129205167055019) (lf 16443416787) (lf 3162467) (lf 129205167055019))) (node (node (lf 43432789794823) (lf 1499191) (lf 1908965) (lf 16241279006)) (node (lf 7969714099905612644488) (lf 1630403) (lf 62129722695761) (lf 12885450816)) (node (lf 1417379) (lf 14832738507) (lf 1056891) (lf 1417379)) (node (lf 1941677) (lf 14966907031) (lf 3219847) (lf 1941677)))) (node (node (node (lf 2617319431) (lf 62126769446957) (lf 1117012018828214424) (lf 10939990040)) (node (lf 7674638256168252850316) (lf 66524279136281) (lf 1071984270166999206) (lf 1335408)) (node (lf 414348759850500116) (lf 12027736542807803314182) (lf 133605831098546) (lf 917571)) (node (lf 127005875298439) (lf 8781650092016033906830) (lf 3178773) (lf 127005875298439))) (node (node (lf 92919001391241) (lf 32439284424723) (lf 121510263619740) (lf 95667980976156)) (node (lf 29138736029715) (lf 102816283967642) (lf 549498535348551754) (lf 11677859886)) (node (lf 4362346527) (lf 14027399367) (lf 7986896951) (lf 15435874394)) (node (lf 1044931881915957384) (lf 63228026183699) (lf 3195205) (lf 1044931881915957384))) (node (node (lf 86321394720907) (lf 8929061900174174208146) (lf 63229100089443) (lf 12214255646)) (node (lf 12282175639) (lf 1417373) (lf 13429720636300764741676) (lf 105565599039546)) (node (lf 417827) (lf 113813212455051) (lf 136905574121688) (lf 133056342933606)) (node (lf 8633913991695816810658) (lf 16443482325) (lf 3211625) (lf 8633913991695816810658))) (node (node (lf 96216999387271) (lf 252231819058266134) (lf 65427989127239) (lf 12214255651)) (node (lf 972865490711117960) (lf 827465) (lf 576522881690370096) (lf 12885729344)) (node (lf 1876137) (lf 15906513101) (lf 1958111) (lf 1876137)) (node (lf 26391433494542) (lf 122060287819926) (lf 10939924496) (lf 26391433494542)))) (node (node (node (lf 11208302727) (lf 106114751783085) (lf 4501428942933745877066) (lf 105563317338136)) (node (lf 5570453523) (lf 66524816023577) (lf 1908841) (lf 16644333688)) (node (lf 10805813397) (lf 15503843527) (lf 16712114419) (lf 16643981379)) (node (lf 8486322024707295297670) (lf 7583965263) (lf 3195173) (lf 8486322024707295297670))) (node (node (lf 5033517067) (lf 92487031319405306755432466) (lf 778271) (lf 13087506460)) (node (lf 99516339658901) (lf 1581243) (lf 131407546245347) (lf 105565330604086)) (node (lf 4362346525) (lf 14564335817) (lf 66528440295481) (lf 16643981402)) (node (lf 58827831894059) (lf 16309182611) (lf 3342661) (lf 58827831894059))) (node (node (lf 774704907479523466) (lf 7852171315) (lf 8634112179769926238370) (lf 1597470)) (node (lf 1253401) (lf 70373106647072) (lf 1067481769849749676) (lf 12482986042)) (node (lf 1466531) (lf 1053954476615417994) (lf 8255332411) (lf 136355146301546)) (node (lf 3020251149) (lf 14564352199) (lf 3244397) (lf 3020251149))) (node (node (lf 113811198697607) (lf 531454995955236886) (lf 531481937547378758) (lf 12886237248)) (node (lf 50029725442067) (lf 1646787) (lf 65428660052019) (lf 12885819456)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 8658034753) (lf 1026919682631073954)) (node (lf 1071953480082866342) (lf 5973385241) (lf 105562780467216) (lf 1071953480082866342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a923b3c46909ad 0x17fa3b4c2150436 0x17e63b485f90426 0xe7c3b4c43d0705) (w 0xb9c176847e8ed7 0x1dbe19f83108edb 0x7d23b8c53108fd 0x844170477380c6)) (q (w 0x1dde0c184848eeb 0x18b23bcc4050c51 0x2023bdc763080a 0xeac1c9477d808e) (w 0x1de63bc87588eff 0x105a3c0c21b05c1 0x117424a4783867e 0x1e1e20783108f0b))) (q (q (w 0x1e2625085310a8d 0x4dc3c5c43f08a5 0x1e3e2b285748f1b 0x1e463aa83a90c11) (w 0x1e4e33683a90be9 0x9e23cac5310ae9 0x60424047978526 0xbc417a84c68f33)) (q (w 0x1e760d784b08f37 0x1dba3cfc0230729 0x1e8e1ca87a186da 0x1e961d583ad0621) (w 0x135c2dc85eb0bbd 0x73c10244d785fa 0x34c0c8828a8bbf 0x1ea610982e08f4f)))) (q (q (q (w 0x1eae39d842d0c95 0x1eb61d4814108a5 0x1b7a3d7c0d507ed 0xe5a3d8c5610ac6) (w 0x14cc36647a38f46 0x14e43ac47b38a62 0x1b423dac7b30daa 0x198a3dbc755031a)) (q (w 0x7d23dcc43b087e 0x151427b47bb837e 0x1ef617084530a8b 0x1efe0af82510029) (w 0x14c439e845d0e6d 0x17b42d647c18a5e 0x5ac11e859d0b5b 0xcdc19f83f6847b))) (q (q (w 0xb418d819a8b3b 0x120e25084828f87 0x132a3e2c4a10a99 0xfda3e3c2010092) (w 0x1562249c5790926 0x147c28a47c98822 0x1f3621f84508f97 0x1a2e385868b0029)) (q (w 0x1f3e36f81090216 0x19fe378867f0029 0x19f636d867d0029 0x169c17e858f0b7d) (w 0x1f4e18f838c8fa3 0x7fa3c3c40b0f0d 0x13ac2bc47d58326 0x444005810e8faf))))) (q (q (q (q (w 0x4463468014821f 0x1a3623884730ad9 0x1f6639885330d89 0x19e636186790029) (w 0xa323edc1c50401 0x10442aa47dd8326 0x16c42f7859e8fbf 0x87c0bf459f82d6)) (q (w 0x8fc2c585ae8b63 0x16d417e458b8b46 0x16be29986708b47 0x163c2d347e18cae) (w 0x147c2aa458f82d6 0x1f8e249828c8b4f 0x144a2d8c2230b61 0xa323f2c46d08e6))) (q (q (w 0xfe23f3c15b02be 0x132a3f4c2ef05e6 0x14bc38047eb839e 0x14cc38147ed8e06) (w 0x147c28947ef8d7e 0x1fce22e84c88fe3 0x15423fac3190729 0x15f433847f78a3e)) (q (w 0x16142be87028ff3 0x1ff62be86d48ff7 0x1ffe0ad815f0509 0xe541c680490101) (w 0x200613282848103 0x1ec437385650e71 0x64c40085b08f63 0x13a424d45b18ffe)))) (q (q (q (w 0x64c10247ff8326 0xbbc17a849c9007 0xa862cf82a0900b 0x167e33a86a90029) (w 0x1f9e3f487e70029 0x1a1e38386870029 0x1d62403c2670185 0x11cc28848098afa)) (q (w 0xef41f9480b88da 0x56c0cd43bd8816 0x19a407d86468337 0x15f43b1480d8dca) (w 0x11cc2a9480f8b02 0x92c143481188de 0x7bc2654813819e 0xc2c1d9481583ca))) (q (q (w 0xc8c1ca4817860e 0x206e11c82aa9033 0x207636381830e6d 0x7e240fc4050a95) (w 0x7940ec48218372 0xf540614823856e 0x2096119828287ab 0x161e2c485870001)) (q (w 0xe522c4c297103d 0xe6427a481f8056 0x20a6148827c904f 0x18c2415c20705c1) (w 0x1aea416c2910526 0x1a92417c6ed037e 0x1182418c6a10526 0x133a230c16108da)))))) (q (q (q (q (q (w 0x133a419c04b009a 0xb8241ac0470092 0x85427b48378526 0x20ee28c856c9073) (w 0x196a41ec21309ed 0x1840fa483f8526 0x210e11c85069083 0x7da422c21503e9)) (q (w 0x32413d48478306 0x7940f5820084f7 0x212e0d582009093 0x171a426c345036d) (w 0x208a2dac5b50bda 0x6da2e3c2b702ba 0x1832411c33d0676 0x84c427c6b70422))) (q (q (w 0x17e4427485183e2 0x214e14b8702909f 0x215627584e7033d 0xe5a42bc31907ed) (w 0x1f4a42cc4e7063e 0x12842a447d389ce 0xa401683f890b7 0x94016838e90bb)) (q (w 0x218619083f890bf 0x1562431c233055d 0x81c27b4865893e 0x188430b801490cf) (w 0x13a4272845e8c2f 0x5b60b680148c43 0xa32434c4550a25 0x8540fb486b849a)))) (q (q (q (w 0x21be12682b690db 0xb8a3e8c7d102d5 0x147c2b6487183d6 0x117e236845e90e7) (w 0xe5a43ac3a908a5 0x9341434877809a 0x1ebe3c387ae90f3 0x154243dc56f05b9)) (q (w 0x5aa43ec4ad081a 0x162e12f84fb0b16 0xdf61ba837d0129 0x16223f9c4e10fe5) (w 0x93428b45898a66 0x2206297857490ff 0x220e1a083370935 0xab2442c45d0a21))) (q (q (w 0x160c2ba488781f6 0x222e1cf83849113 0x2236010833d0075 0x108a447c1070845) (w 0x22462b0834f01fa 0x114a449c34f0979 0x10142a648958742 0xc7c1fc48978942)) (q (w 0x212c1024899888e 0x1141c9484b89d6 0x1364263489b809a 0x934289489d86aa) (w 0x22861cf84f0913f 0x1ada451c3a10709 0x160435b48a58af6 0x1a941698636914f))))) (q (q (q (q (w 0x1552454c1370256 0x2282455c5210812 0x134435b88ad8942 0x22c6216844e915f) (w 0x1ada459c1310ca9 0x21ba45ac7710942 0x22bc35548b783a6 0x22ac35d86b3088e)) (q (w 0x11742928510915f 0x22ee1ce84529173 0xb8a457c8b9115d 0x229c45748b98456) (w 0x10b41648636915f 0x16fe2df82fc917b 0x15e245fc7890d6d 0x12843b848c189c6))) (q (q (w 0x22d645a86b29187 0x149428884bf0af1 0x231e0e987be918b 0x1aca457c8af1189) (w 0xac1f948bf917e 0x50c22748c587e2 0xc8401183969193 0xc9c1f848cb90c2)) (q (w 0xe7c27a48cd918a 0xa1c014819a919f 0x136418848d1850a 0x1aa435888af11a7) (w 0x23560838420915f 0x228246bc3cf0aa9 0xeec18848a18b02 0x22bc35486b109b2)))) (q (q (q (w 0x23660958450915f 0xa1a46dc39f0895 0x13842bc48dd8156 0x2386254855891bf) (w 0x238e254818d092d 0x148e29182450a25 0x12722dcc5b905f9 0x1e7424e48e58646)) (q (w 0x109c225479d892a 0x10ec457851f0ada 0xe7c35488cd07f6 0x15e427186b70d56) (w 0x14e42ba48e78d5a 0x23ae46088cc91d3 0xa1a476c107055d 0x93c14348ef8466))) (q (q (w 0xfec095844e91e3 0x10d42aa84270c6e 0x10e432a851f10e6 0x1aa418888af11ce) (w 0x6bc25748e78d62 0x239a47ac28b11e7 0x105a473c6b70b02 0x23de1f883f901ae)) (q (w 0x1df22dec5bd05f9 0xc4c1c683970756 0x132c26384550ee2 0x22bc27183551196) (w 0x1aec35886a90622 0x1e24213883a8ee3 0xfec3c4c57b0896 0x1dc435588cd073e))))))) (q (q (q (q (q (q (w 0x128435488af0876 0x1acc35b88e70d76 0x14c42bd85468ee3 0x1dc4356483b8942) (w 0x232e06b82868ee3 0x78426b48f9849a 0x13dc20083fd03c3 0x1abc353878909e2)) (q (w 0xe7c3c4c4a10af6 0x12cc35983630d6e 0x10e435d84470d56 0x1aa418888e70ee2) (w 0x113a3b8c8af0d62 0x23ee32a88e78262 0xe1247ec1370ca9 0x106c1c248ff80ca))) (q (q (w 0x240e22889018aea 0xbf2482c065070d 0x159444745b58b6a 0x21cc1e88554911f) (w 0x14863b88521115e 0x1dc41e986a911d5 0x1dc41e8856c91d7 0x2332475c8af11d6)) (q (w 0x23ae47586a909c6 0x15e21edc0c107b5 0x13c1ae48eb91d6 0x22d2483c4c9098e) (w 0x236431b48b58626 0xe7c2b68433084e 0x195435d88a50d6e 0x10e422386ab0a4a)))) (q (q (q (w 0x22bc3b8852111d6 0xac40f281d48a43 0x145c27084c7009e 0x22bc29087f308ba) (w 0xc7c1f845218cea 0x1dc645f86ba8ceb 0x1182452c29105c1 0x294403446185ea)) (q (w 0x117e0b0845e900f 0x66212bc15f04ad 0x56c0cf419982b6 0x14b6239852c833f) (w 0xf02231c16108c5 0x5740ea43c185e6 0x75e0ae81d683ab 0x7620edc15d03b5))) (q (q (w 0xbc41ae41d982ba 0x6760ad819c86bb 0x952193c2ef064d 0x57c129425582be) (w 0xd7e178835e84a7 0xd8226fc47109bd 0xbc43d0436185e2 0x12be23784ae8f43)) (q (w 0x1f4a258c46f0961 0xb6c42747d3888e 0x21560ad8854909f 0x1f0a310c1610c41) (w 0x11ac28d47c382b6 0x1e362c2878c8a37 0xd4a18bc2e7062d 0x5540e0435385d2))))) (q (q (q (q (w 0x128e23384a28383 0x1472252c4670949 0x55c11f451d88d6 0xee617583b8847f) (w 0x116a22cc15908b1 0x3441de445b82b2 0x21862238860877b 0x1eb22c4c57d0b11)) (q (w 0x160443a47ad8b02 0x8f60ab823c90eb 0x113a2c5c46b0b15 0x10f422948bf8b0a) (w 0x2256222889491d7 0x1082456c5811159 0x111448249098876 0x225e2be8896920b))) (q (q (w 0x23dec57f0f79 0x16840b540018b1a 0x5ae2d2816a8b1b 0xbf22d0c5b705f9) (w 0x17b42e742fd8b76 0x16de2f685c08b4b 0x16822ddc5ef0bc9 0x17ac2e845a18bde)) (q (w 0x16462f585908b83 0x16322e7c5eb0bb1 0x17ac2dc458d8bd6 0xbf62f182fc8b73) (w 0x166a2cac5cd0b29 0x17342de459b8b9a 0x62d980008b7b 0x520adc15b0029)))) (q (q (q (w 0x58400a417182e2 0x5760ae801482c3 0x520afc15f0029 0x1a0400a416f82de) (w 0x173632980148b67 0x522e8c6910029 0x1a5c00a45d98d36 0x179631a80148bc7)) (q (w 0x522f5c69f0029 0x17dc00a45ed8d26 0x1e003817e802b 0x5fa006c00d02fd) (w 0x1a0c0bf40118022 0x1166176845882ff 0x116222dc2ed08b5 0x119422d445988ca))) (q (q (w 0x446386811088b7 0x118a2f7c2f508bd 0x11b4310446388da 0x58617a81608bef) (w 0x5fa172c2e50b65 0x197c2e6417f8e1a 0x173638885d08b67 0x178a2e8c71d0bb1)) (q (w 0x18fc2f245d98e32 0x179639085ea8bc7 0x522f5c7150bd9 0x14cc3cb40158c02) (w 0x180621e888a8bdb 0x223a0abc1570b15 0x4d444a44438886 0x188629888968b17)))))) (q (q (q (q (q (w 0x94a31ac7950d75 0x1c0af463f832e 0x15842ba4653801a 0x107e1a7841e8d03) (w 0x1a0e28983cf0a2d 0xe541c6804906bd 0x1a4e14f82dc8d23 0x1aac34bc4e70af1)) (q (w 0x1a7e0f784de8d37 0x1ad2386c3a311fd 0x1c2cf47978d02 0x21a2445c00d0022) (w 0xd2c1c248698466 0x2256192859e911f 0x108244bc32507f1 0x134427848ff8202))) (q (q (w 0x24362ae85749217 0x1574440490f8d72 0x56a489c6bb1223 0x16f42ed4915804a) (w 0x24662af8574922f 0xb8a48dc34f0705 0x8ba2a1c54310ce 0x1532117c2e303d6)) (q (w 0x1aea2a1c5470a86 0x14a42aa48679102 0x1a7e34f856c923b 0xed41f9491f8a52) (w 0x237605888dc9243 0x222a491c02707f1 0x4fc45f488b8d62 0xee62da83b8924b)))) (q (q (q (w 0x13840e988950f39 0x22bc35887f308ba 0xc5a2dac521077e 0x10d418840198032) (w 0xeec1ed48958866 0x63414543db8a4a 0xe0c2e18018924f 0x100422485a1070a)) (q (w 0xc4c1da83f08033 0xfc405583c09253 0xc6c24a492b87ee 0x19544548450925b) (w 0x24c635b839f125f 0x131a3c2c4e10f09 0x24d6270893388ba 0x641a5834f0d6a))) (q (q (w 0x10ac35386af0d66 0x112448540198852 0x14f435c86b70032 0x244c35d85750a62) (w 0x98c28d40199262 0xeec28842638a9a 0x98c2a349138a4a 0x24de06b83f684c7)) (q (w 0x24e612285270a25 0xb4c35288fd08a5 0x18dc00c86b7073e 0xe0a00cc931085a) (w 0x321c1c36706ca 0xdcc04948fd8596 0x225e06d88969263 0x13c427b836903c1))))) (q (q (q (q (w 0xc4c1fb41e18942 0xda41b284b69277 0x17762c785dc927b 0xb7249fc31b07e1) (w 0xd0c1f84941826e 0x250e290831b0f0a 0x3ca00cc0190d59 0x4c43c54945900e)) (q (w 0xcec24b4947873e 0xe7c2294949893a 0x241a4a6c6b71297 0x253e22e893306de) (w 0x7824a8c32507ed 0xb724a9c44b0852 0x18dc35288310256 0x1954418c2c9057e))) (q (q (w 0xfcc30c895581ae 0xe7c4a983fb080a 0x250c19486b30d6e 0x1ab435386af0a42) (w 0x112a4a1c6b90d6a 0xe7c2b286a3117a 0x255445a83f692af 0x16f430c85d308b6)) (q (w 0xfec20083fd080a 0x16d4188836312ae 0x1a9c35786b10d52 0x1aec4a186b70776) (w 0x157435c85610d6a 0x6435685650d46 0x149c12385128ba7 0x12ac26d888b116b)))) (q (q (q (w 0x138418d8785120e 0x12ae18286a908ba 0x1594351895507ed 0x101430c83fb0d5a) (w 0x133402682b692ab 0x15b40e985090a1a 0xc74456859f09a2 0x12ac359895312aa)) (q (w 0x1adc1cf85d30652 0x1a9c3578943077e 0x159435186bb0702 0x158435a855d0d72) (w 0x20c22e9c0190d5a 0xfac2b6850d050e 0x195435d8521115e 0x1a8c06b88309287))) (q (q (w 0x255620286190aca 0x20c44abc50b050d 0x22b4268856d120e 0x12ac359895312aa) (w 0xe7c4a183050652 0x174c2bb86550d6e 0xe0435386af0d52 0x1ad42b286a30d76)) (q (w 0x1ab42ae86b90ac2 0xd8c3c444ab8032 0x22bc1dd86b30622 0x1ac435485210b6a) (w 0x1adc35c86b50d76 0x16d616484368a43 0xe7c2908305060e 0x15842b286a30d6e)))))))) (q (q (q (q (q (q (q (w 0x12ac00c86ad0aba 0x127c18984948033 0xc1c19b892a8957 0xc1c18d892a8a43) (w 0x1a8e12682848ba7 0x3d407b80a30185 0x1e261a783848147 0x1142418c5350ae9)) (q (w 0xc741fb48af873e 0x12540168198920f 0xfec2294943892e 0x1e861e587a092a7) (w 0x255620684090621 0x24b24acc3fb0f19 0x104c188492d894e 0xdd43b74413882a))) (q (q (w 0x129c2ac476f87a2 0xfdc247828a92b7 0x257e06b855912bb 0x2524b0c52b0aa5) (w 0x1384230496380c2 0x259e125828c92cb 0xa2c1e7848f07e9 0x25a606b85590aaa)) (q (w 0x155429588e11115 0x24bc216863705ae 0x6435686b7073e 0x25ae01b80f4925f) (w 0x1ab44b6c55d1061 0x24be49786b30d72 0x25be16a82d71115 0x25324b8c48b0515)))) (q (q (q (w 0x22a632a88a907f6 0x50c45f492f925e 0x25ce02d8090929b 0x169a2dac5b510e5) (w 0x6600c892f1152 0x22a600c88c10d55 0x1252497c1b3095d 0x222a4bac4e7063e)) (q (w 0x126c1aa818d102a 0x25d418f896108c6 0x14dc35986a109ce 0x1ac44aa86b90a6a) (w 0x23ec30c488b8d52 0x24aa47dc3fb0822 0x1acc33a831f11ae 0xfda46bc6b90a6a))) (q (q (w 0x243a3cfc3210f3e 0x23ec00c86ab11ae 0x141c12f851c91f7 0x6434d45018a02) (w 0x1a6e48f83108a0f 0x3ca47dc8fb0d59 0xc64495491f8042 0x11c1c94977860e)) (q (w 0x138c1ad84cf12f3 0x1ad42ad886692f7 0x219e47d88a90d72 0x163a47dc307086d) (w 0xb844bec2170432 0x2606012819892ff 0x113c45987df0c31 0x22ce43386bb0a3e))))) (q (q (q (q (w 0x1aac2bc84e30f2d 0x1ab435985310032 0x1082283c8b30a0e 0xcec1c644219242) (w 0xfec2d38866871b 0x24da3cbc6bb0a0e 0x14cc35986a1063e 0xd543bf48678a62)) (q (w 0x186443385748eff 0x6435583fb080a 0x22a435a86ad0ac2 0x94a283c5070f2e) (w 0x94415b461984ca 0x6422386aa8f2f 0xc8c24d45078a0e 0x12a44b74323832e))) (q (q (w 0x1aec35988d71116 0x111c35c852f0a6a 0x222e1e583c090cf 0x111c1fb80ab0ce9) (w 0x111c34b48a9863e 0x2bc05388989167 0x18dc433890e91af 0x1aac28386ad085a)) (q (w 0x10040f048678032 0xd0c3ce41e18892 0x17a4131490f892a 0x12a42a942638b7a) (w 0x146428f87709243 0x260e22385788ee3 0x163a4c2c0190d56 0x68435285490536)))) (q (q (q (w 0x15b44b782d30a32 0x78427884d109aa 0x109c33986b70942 0x16fc224842d0c6e) (w 0x1abc35384010d66 0x786283842b0852 0x15541f088f50aa5 0x94c26f83050c6a)) (q (w 0x144c16a82d7077e 0x1ac42b688bd0a22 0x10b431b8867084e 0x1acc354845f0a0e) (w 0x78222fc6b50ac2 0x147c3b886bb0a62 0x139c22f86b310ce 0x64355898509c6))) (q (q (w 0xe643c540198d5a 0xc641df83f083c3 0x137e295855488bf 0x13da00cc8a70031) (w 0x11743ce4507893e 0xa4055815a8c6b 0x19ce19083f68c6f 0x1b52355c5610d9d)) (q (w 0x84c3de46ad853e 0x1ac621684508d5f 0x114a359c1cf056d 0x117426746b5880a) (w 0xfdc1e587a28d6f 0xb7a3b8c8610642 0x84c16f48678436 0x22f62168924914f)))))) (q (q (q (q (q (w 0x5aa47ac29905b9 0x19e20b5c209041a 0x25be3658011001a 0x25ba4c2c29f05c1) (w 0xf2c288496f800e 0x261e18883d387a6 0xf4a4c4c0770405 0x54c076498b88ba)) (q (w 0x263e03e8396931b 0x2646425819d0409 0xd7a4c9c189092d 0xdc41ae499586da) (w 0x25ba4cbc4cf0992 0x16042ba496f8d96 0x266e2c285749333 0x24c04b81b11119))) (q (q (w 0xb3c165896e911b 0x1e403a8678933b 0x26860c481fe933f 0x146a4d1c34f0845) (w 0x18ca28dc25f0bd2 0x1e41c7413d827a 0x1e41ca45e98642 0x6040fb49a58642)) (q (w 0x12f622a84bc934f 0x26a61f8863707ed 0x57a4d5c88b07ed 0x9a412949ad8152) (w 0xe524d7c5170a22 0x115c2424995932a 0xe543d083f69363 0xfcc19c83268f43)))) (q (q (q (w 0x64c14549b387f2 0x5740ad8204936b 0x12740d78198936f 0x84c39d49b9892a) (w 0x26f60a186249377 0xc8443083cb07ed 0x20662738818937f 0x12724e0c31b1371)) (q (w 0xc7c24e49c3864a 0x271e18d8310938b 0xa1a4e4c31f1371 0xa2c0cd817504ae) (w 0x273610a81f29397 0x1d424e7c2150bf9 0x84c45249d19022 0x275624f848093a7))) (q (q (w 0x11b423789750e85 0x21643d0889893af 0xc7c24d47a1863e 0x24ee1fd893a93b3) (w 0x276e01280270939 0x7ca4eec31b07ed 0x84416f41f38302 0x12e622b84b893bf)) (q (w 0x45a4f0c48f0335 0x140a05ac0ff016a 0x147c44f40ff88ae 0x133415882528a07) (w 0x13642b6836f04ca 0x2796179895493c7 0x144c28880b113c6 0x155429d89d10a3e))))) (q (q (q (q (w 0xdc426749e38a3e 0x1c42fa49e78992 0x18c301406780ce 0x13da033c0670cc2) (w 0x16044a549e98746 0x196c09a85fe93d7 0x27be098866293db 0x1b7433080fb0c81)) (q (w 0x19b407d864a93e3 0x1c432d49f38dd2 0x89c38049f58de6 0x1c2e849f78c1e) (w 0x1a4fcc74d001a 0x194a4fdc223043e 0x424fec223043e 0x1c33e49ff8cce))) (q (q (w 0x1a2a500c6e3001a 0x7fa501c00d000e 0x34003815d02b6 0x199c0064a0582fe) (w 0x199c0034a078b66 0x18024ffc9ff140e 0x10b43634a07869e 0x7fc02289149413)) (q (w 0x4450049158402 0x28160088a049403 0x1c00680110cfd 0xd3c37a4a0b8df2) (w 0x283e1d08450941b 0x125a508c45d0939 0x7bc2b64a1388ba 0x285e26d84c8942b)))) (q (q (q (w 0x1cb250cc4e5038e 0x1bfa50dc3a10752 0x17dc2894a1d8c42 0x193c2028612943f) (w 0x1cfc20286249443 0x289627485789447 0x18ea513c6210dd1 0x13a44d94a29885a)) (q (w 0x28b61df89b29457 0x265a517c1910519 0x22c43204a3189ca 0x28d6270849a9467) (w 0x3b251bc4c30af1 0x28c21eac0f507aa 0x13942ef4a31839e 0x28e60e784ce8bbf))) (q (q (w 0x372426c3431099 0x2622462c3f3118a 0xa41014a3b830e 0x26b42bb8a3d8046) (w 0x23ca51fc28b050a 0x29062a985550686 0xc619980170061 0xcce1d783050761)) (q (w 0xebe101804703b5 0x3ba1d8c50b08c1 0x16141704a438072 0x23fe2b288fe948b) (w 0x15d2523c5851149 0x141934a498fc2 0x1e12525c3c11256 0x2922526c3430672))))))) (q (q (q (q (q (q (w 0x159422085b3049e 0x1364499866306b2 0x231c32c86710af6 0x117427089e70a2e) (w 0x12a424b49338cbe 0x71c2588942949f 0xd72528c4e102e6 0x19b418f86611266)) (q (w 0x24ce00280b1009e 0x13c49983250b65 0xc941df85b29267 0x117402789330a2e) (w 0xc6c48983109267 0x199c32f893313ce 0x244a499c45d09c2 0x9141434a5388ba))) (q (q (w 0x197c52988d294ab 0xc6c49989350cce 0x136c0f287f29267 0x144c12288e313fe) (w 0x1174270851f13c6 0x27fa499c93311c7 0x7440e589b91272 0x138424e81af0006)) (q (w 0x72e499878508ba 0x91c2d9819503a9 0x149c28885130162 0x24cc22e849d02f2) (w 0x16ca529c4e10396 0x93c4dc463f8c7e 0x18fe24e863f000a 0x18fc52bc3bf0a2d)))) (q (q (q (w 0x27fc0e481cb038e 0x138424e81af14a6 0x2966499878508ba 0x276c04a89cd0be9) (w 0x29641a083470b66 0x144c28f866d0962 0x71c0e486550c7e 0x294c4ff81e303ce)) (q (w 0x6bc0c081b90396 0x1e1422e84e1093a 0xa5c13c41cb9266 0x26e401480f30c2a) (w 0x195c24e818103e2 0xe8c04a85f48c7f 0x198427984f1040e 0x16cc41a835b0086))) (q (q (w 0x1f8431f8655032a 0x144c119824504ce 0x15ec1a083470a4e 0x19b4258890f13fe) (w 0x199c47184db0ce2 0x1e1424e81af093e 0x132426884cf1266 0x18fe270845d0396)) (q (w 0x924471c4db13fd 0x24cc3c2849d035e 0x117427081cb0992 0x149c471463f8c7e) (w 0x72c264863f0a26 0x24cc3c2849d035e 0xe420e5c4e108ba 0x19c21c7c38f0aee))))) (q (q (q (q (w 0x139c25743918ab2 0x238e11182e28c7f 0x1434499c0b104ad 0x13942bc49cd84d2) (w 0x23fe21688fe94a7 0x200a52cc2690509 0xcec466480389d2 0x17bc28b4a5b87e2)) (q (w 0x297e02381fe94bb 0xa2c14280a904ad 0xb3c16589fe94c3 0xd406a80f494c7) (w 0x1f1e0e887c694cb 0x19ba52fca5f0405 0x14bc533c6690396 0x6bc1014a698a62))) (q (q (w 0x6245024a6b8366 0x17d2536c46d0bde 0x22c2537c137028a 0xe7c3624a718256) (w 0x160427b4a738da2 0x8a4115896e94eb 0x3de05f80f694ef 0x17da231c2f508c5)) (q (w 0xbcc31b45f785ea 0x23ce23788f28c6f 0x21623f5c4e50fd5 0x29bc4f64859888e) (w 0x29be0a688b893db 0x19d2018c1a30061 0x111c4d241a3888e 0x17a622385e88ceb)))) (q (q (q (w 0x146a329c0110ca5 0x111c4df44fb89f6 0x268627489a08a37 0x28ba4d2c4e71389) (w 0x110444849bf81b6 0xf6e20583da9123 0x1e7a290c33f0a41 0x111c4bb479f888e)) (q (w 0x10fe21f899a92ef 0x22ba4e2c5771455 0x13943e348af8b02 0x1ebe00487ae8f8f) (w 0x26421dcc2eb0771 0x111c3d0499189d6 0x272627389c88f43 0x1c32515c8111481))) (q (q (w 0x10244b4470d888a 0x1a4e2be869292d3 0x114a3b8c0090ee1 0x15ec2a14a2f8afa) (w 0x1324027835c8a87 0x5fc3294a41898e 0xf6e21983da8ca7 0x25da22fc44708bd)) (q (w 0x13ac4e24977881a 0x22be21e88ae938b 0x27aa45ec43b1179 0x139c3d049eb887a) (w 0x274e2c189d28f43 0x1a0221ec43d1331 0x13844a746818882 0x1a4e0a18692929f)))))) (q (q (q (q (q (w 0x1dc231ac4e10c69 0x14d44d84771888e 0x26c62c187a89333 0x248a500c6e31401) (w 0x11c452049238046 0x11b453dc30d14f3 0x95c002819a94fb 0x2a0619383f694ff)) (q (w 0x28aa541c0230515 0x64c5154a858a3e 0x2a260578516950f 0x23aa545ca870515) (w 0x12c48a48eb873e 0x125c4a484b0951b 0x2a4622387d6951f 0x1324263804f03a9))) (q (q (w 0x17762ee84a29527 0x16ca54ac4910a25 0x207a54bc07f00fa 0x26da54cc4eb00fe) (w 0x27ec0068a9b8022 0x27ee10f822302fe 0x1c00680110bc9 0x29c0864a9d8ea2)) (q (w 0x2a861a3803a953f 0x582551c0050219 0x11b4003800d0022 0x2a9e1208652954b) (w 0x34554c01102b5 0xe8c3974aab82fe 0xd041c64aad8c1e 0x35c07a438d895e)))) (q (q (q (w 0x2ac611589fe955f 0x1142559c18d08c1 0x22bc3364ab5827e 0x132c4b284cc956f) (w 0x8a41158aa6899b 0x1a8c01482868453 0x2a9c1434965849a 0x16fa0c5c0290316)) (q (w 0xd0c2aa4ab992fa 0x127c4f44abb895e 0x2a0e0128a82957b 0x2afe1a0833f0ab1) (w 0xada560c1eb14bd 0x13942674ac3814e 0x177c2728834958b 0x2b2606b8614958f))) (q (q (w 0x17d2565c21513d1 0x3641434acd842a 0x2b460c98284959f 0xa1c145818d154d) (w 0x2b560e5866a95a7 0x185a56bc26d113d 0x1c313800d0022 0x1c2f54ad98c4e)) (q (w 0x2b6e3a28011001a 0x27a256ec1850515 0x1594482857508ee 0x1c0ae44778746) (w 0x111c39149e98022 0x34003868695bf 0x190a570c7270022 0x18c0fb4ae381f6))))) (q (q (q (q (w 0x6fc07d864895cb 0x154a573c2a90556 0x6fc25d4ae98a3e 0x158c15644bb8ac6) (w 0x206e2af881a95d7 0x2b8a576c42d0885 0xd3c2214ae3820e 0x157c2ad86e695df)) (q (w 0x2bce29c875695e3 0x2bd635e81bf0d9d 0x1a2a57bc57d0ae9 0x4400385e3085a) (w 0x41c3194af9801a 0x1e243624afb8202 0x3400a4afd8d9e 0x4400385cc95ff))) (q (q (w 0x27e2580c743001a 0x1ee42ba4b038022 0x2c1e0df8772960b 0x226a584c4450711) (w 0x1464434489b89d6 0x15262a485ed0902 0x7fa434c1c9142d 0x4bc16e4a1783d6)) (q (w 0x6942514b0b8522 0x3540ae41a588f2 0x1c40fb4b0d81a2 0x11cc2378550961f) (w 0x21442fc86fe9623 0x214612685148bf3 0x130e2fb84c303b1 0x1322589c5650845)))) (q (q (q (w 0x1efa485c1b91216 0x2c5652f820300ee 0x298245dc4011175 0xff42de4b1789f2) (w 0x2c6e4a483109633 0x135a40cc0791031 0x74410044d786d2 0x293e0c48a4e963b)) (q (w 0x268258fc2710555 0x6042f64b21875e 0x2c960a582e29647 0xb72593c58305c1) (w 0x12a45744b1f963e 0x2cae2fb85789653 0x1292596c34f0975 0xcb62408485065a))) (q (q (w 0x7e2252c2390551 0x11744f14b2f80e2 0x60c4ea8ae89663 0x2cce058825293ab) (w 0x138422e85251635 0x211603188449637 0x101a59ac5851281 0x132a59bc5a10b92)) (q (w 0xb7a59cc1e303da 0x28f44d64b3b8b0a 0x64c4da828514be 0x28fe52f8a3e947b) (w 0x24ba415c82b03fd 0x24be2d38ae90686 0x2aee4b0852b1575 0x117449c4b3d82ea))))))))) (q (q (q (q (q (q (q (q (w 0x2c6e26c8b1a967f 0x132a5a0c2131675 0x14ac530488f911e 0x2d160c28a609687) (w 0xb7259cc0491671 0x7c0794b478526 0x2d2e10888369693 0x212a572c21115c9)) (q (w 0x22bc368484b80fa 0x2d3e2098554969b 0x18325a8c07f0409 0x286e50d8603073e) (w 0x126a5a9c1af0939 0x8841004b558952 0x27ac36841c38386 0x1ab430d4b578d8a))) (q (q (w 0x214c30f46ad905a 0x614101482d905a 0x344f44853844a 0x229c39d49e982fe) (w 0x44006810c96b3 0x15742b0875c96b7 0x2d7e163800c96bb 0x16145b0c5810dfd)) (q (w 0x1dd413981f696c7 0x2d9e149876296cb 0x1ea25b4c8b10c99 0x202c3a64b6b8526) (w 0x2c0e3a68b0296db 0x19b2467c213119d 0x13642094b6f914e 0x2dc648686f48827)))) (q (q (q (w 0x2dce39185610e55 0xbd4236836f169d 0x147c2bb89e30996 0x2d2c3014b7590e6) (w 0x17ea5a5c6c50e62 0x1d825bbc6110526 0x56c1424b798ab6 0x2df6003800d16f7)) (q (w 0xc3418784370d19 0x2e06340866a96ff 0x2e0e038834f1611 0x1bfa5c2c3d9100d) (w 0x27a415b4b87915e 0x10642804b898ca6 0x1d2c39985370aba 0x172417e85bb08ca))) (q (q (w 0xf0c19584070b96 0xe1c22982e906ca 0x54a232c3a1070a 0x233c36845018592) (w 0x10b444845bb89a2 0x19b439d875b0b93 0x14dc4864b8b8c96 0x1b4439d8761171b)) (q (w 0x27a45ad82b6971f 0x1bd45c687009723 0x169c5c788a70d7e 0x2e365b181250822) (w 0x10be218842f0b7d 0x1cc414987a90e59 0x1fec09286c50de6 0x2e3e2168b868863))))) (q (q (q (q (w 0x1d8a5c9c63d0dea 0x1f425cac6d1168e 0x8241ce8b978736 0x11442278261078a) (w 0x68408b82dd05be 0x1cfc54e842d01fa 0x1c7c3a7869d0c9e 0xf141048b969733)) (q (w 0x22ec228844f04c2 0x68408b82dd05be 0x18e44b7842d01fa 0x1b2433b86c10d8e) (w 0x19c20d0cb99168e 0x2e4c0d08657168e 0x643fd82c70586 0x14040a38b8d0862))) (q (q (w 0x68622381250032 0x25a40608b490335 0x35c14581af0822 0x123c25740c18f92) (w 0xf04130c3f50f86 0x93414581af0182 0x104406b87c902a6 0x3060d088131196)) (q (w 0xf1624783c107e9 0x3cc019819b12d2 0x155414581af170a 0x104406b87c9049a) (w 0x204c06081471196 0x23e439740c18342 0x1cc456f89110863 0x2e3645787629693)))) (q (q (q (w 0x2e5e39f864f085a 0x1d825ccc9110c99 0x2e6e5ac8911115e 0x2e6c5ac842d1731) (w 0x645cb88f991f2 0x1fec22381251692 0x14040a381a10182 0x3045c986f28183)) (q (w 0x4942238501028e 0x686109866c8183 0x19ba280c78f0de9 0x4041554b498b4e) (w 0x2e5e0c68a609727 0x1e325ccc7b10ae9 0x151a5cdc5fd0742 0x2982235c46b08ce))) (q (q (w 0x169c2324ab39566 0x161406f8465941e 0x269c1454b9d8a76 0x1af45d0c0d7173f) (w 0x1b741088411173a 0x13dc3744b9d888e 0x2e6c22889010a7a 0x8441d08b9d0dda)) (q (w 0x49436e86df0bfa 0x14f62c2844700ce 0x15941088b650ae9 0x19c3628adf0c06) (w 0x11925b2c585088e 0x223a232c53b0b0a 0x7d436781b90b76 0x8441d08465160e)))))) (q (q (q (q (q (w 0x11962c280df0aee 0x2cc42fc87bb0c15 0x14e429b86090c1e 0x17ec3028565087e) (w 0x111c0338b6508ca 0x6bc13044658822 0x1f242aa828b139a 0x104423280d71196)) (q (w 0x111c5a542618032 0x16442c944658b0a 0x11441b580550062 0x6ec045808903ee) (w 0xe840fa858b037a 0x10fa018c5850422 0x18442b280558a66 0x119401885fb0c0a))) (q (q (w 0x2e7a018c44700ce 0x98401880d7109e 0x19c09280df0a7a 0x4540608019088e) (w 0x35c145403182a6 0x98645786e88377 0xdae36e86df1452 0x1932232c58516b1)) (q (w 0x14f631c85370b4e 0x13fc13886c90479 0x27c104820d04ba 0xb7c16e82ab022e) (w 0x161429e842d11fe 0x123c193409f8aca 0xfd401c8033047b 0x15545c289cd01e6)))) (q (q (q (w 0x35c465828b0f92 0x41c2b2843f013e 0x64223841108ca 0x6f41cd8052813f) (w 0x10bc15384510232 0x5ac2c782330b2a 0x824106829b1196 0x2d1c16f82dd0d8e)) (q (w 0x1c2432188bb01f6 0x1cfc56f87330d12 0x14cc32740538b0a 0x229c5ca41198c72) (w 0xd3458c425d8b0a 0x9c645d8443089e 0x9c421584290b79 0x8cc46542719176))) (q (q (w 0x159412e829b8556 0xdac04f8053020e 0x111c0608019024a 0xc60188147010e) (w 0x16142ba85371691 0x143e1823c80a7 0x6bc4e6825707ea 0x1f242aa88cb0b4e)) (q (w 0x14c32b80d70516 0x111c2b2841109be 0x2e7a029c6590cc6 0x20dc32b80d70422) (w 0x19c10880530ce2 0x111c2c281250bea 0x14e06080310032 0x198c319842d156d))))) (q (q (q (q (w 0x51c223809f8cc2 0xc6092803100a6 0x11743c28b531415 0x1fbc3f686fb167e) (w 0xb5c203853b0a62 0xcac21482fd0b96 0x15dc2ba858b08a2 0x241418986ef0dee)) (q (w 0xd3c37e8b610742 0x54c1d08385069a 0x196c09280df0bfe 0x14e37a84470de6) (w 0x14c0a38b8f0c79 0x1bcc4fa86f50aca 0x6422380310dae 0xa82018c1250182))) (q (q (w 0x63435140538d92 0x8f609b8b3a8183 0x156212ec1371361 0xa861fd84490a0e) (w 0x972153c1371489 0x193212ec73b0526 0x1cf2195c73d085a 0xd365ae87390ab6)) (q (w 0x321b5c0031545 0x194c5c844078586 0x6dc2548754885f 0x2bfa224c1810306) (w 0x2e22247c0070022 0x1af2283c2c3058e 0x136c34d453d820e 0x164e02e81228b23)))) (q (q (q (w 0x29822cac211160d 0x16ee2ac85a7035e 0x2dea2e5c65316f9 0x159439d468982be) (w 0x1f0e10986e88d37 0x1d8a427c82f0ebd 0x84c396488f8426 0x23fe1398b0e9177)) (q (w 0x4dc2c2890585c2 0x119609b84649547 0x24061cf8901115d 0x157457fc5a70ec1) (w 0x1b4429b8afe9633 0x8f4109843f0822 0x119400c4b498032 0x8f41098b491632))) (q (q (w 0x66a11ec0190822 0x7c12683d9078a 0x155407a80f1035e 0xa2c14388130f92) (w 0xc4208823d01ae 0x223c551843e847b 0x1b5400c84470e62 0x1c448043c5847a)) (q (w 0x4dc2c287630ae6 0xf1400c84470e62 0x2e7a1e2c23d0e7e 0x111c39883d980e2) (w 0x641e2888f01ae 0xa4c153423d847a 0x14bc21842a79176 0x1cba1e2c4470aea))))))) (q (q (q (q (q (q (w 0x16141e244318a5e 0x157443c872e878b 0xf1406b844715be 0xa9e22382a70d8a) (w 0x97600c825d0d8d 0x2d1a1e2c39f0da1 0x1b4409b84658b0a 0x8f409b8585114e)) (q (w 0xb2447c49018032 0xa9c48081370b0a 0x2a8a11ec23d0032 0x2b7c00c843f1376) (w 0x157c2d3873c854f 0x104436f86c7054e 0x7c4f083f4854f 0xa2c07a89cd035e))) (q (q (w 0x23e63e488cb0aaa 0x1cfc20882a701ae 0x1ba40838b1e854f 0x14a480c1370b0a) (w 0x83415582dd04b6 0x1af416f81070412 0x229c48040538cee 0x14c09b80190b0a)) (q (w 0x4dc2c280df087e 0x64018823d054e 0x240620885a680a7 0x15942ae86ed0dd6) (w 0x35c20888f893c3 0x2a8e12288ca91f3 0x1cc4038888f173d 0x278402980d711f2)))) (q (q (q (w 0x111c00c8031054e 0x1543634053847a 0x1b14149894080ab 0x96c0b542a78b0a) (w 0x41c15582dd04e2 0x19dc36086bd05be 0xa9c21f85330d92 0x111c09b858500aa)) (q (w 0x16143d486e880ab 0x9742b286bd0526 0x15609b801900aa 0x2b7c06b89bb07b1) (w 0x1b740388ba084b7 0x2c2212ec7c3088e 0x1ba2138c2e705d2 0x6409b8585114e))) (q (q (w 0xa9c083829a854f 0x14c02a801904b6 0x15945ac425b847a 0x14c02a825b04ba) (w 0x642c28137047a 0x1562bf8b6a80a7 0x8f60ba824111a1 0x243a12dc0570125)) (q (w 0x270a12ec57707c6 0xa6e2bb845d031e 0x17b2153c0710f75 0x15dc4cb43d98306) (w 0x1f0e26c8b4e8f53 0x223e29c853714cd 0x25063ad85610e75 0x1732355c6ab0d8d))))) (q (q (q (q (w 0x1cc24cbc00f0026 0x22ba4ddc6c50526 0x442f149c3885a 0x2dba2f1c00d000e) (w 0x18cc09f89e18b0a 0x299e02986550592 0x2c6616b82d51401 0x299e0298a670cb1)) (q (w 0x2d2633885310cd1 0x19ba5a5c78f0cc5 0x16145a54b4f9232 0x17622c2ca6700a6) (w 0x2d2e00680070022 0x1f425a9c13f0c81 0x2d6634a87470e2e 0x1f0a5b2c5650cc5))) (q (q (w 0x2a4a3e1c8110ad2 0x2dae2bb84c903ca 0x2cce2888b330a25 0x1f0c470846116d5) (w 0x2cca3e1c4110b4e 0xd3c28f84df097a 0x1044335866f037e 0x195c3f0888f0a6e)) (q (w 0x111c33085730546 0x7cc14544bd8cc6 0x19ac0d081bf01ae 0x23e425e867114d2) (w 0x299c1518585097a 0x14e02980310caa 0x15740d0cb310e01 0x12f62b086f483e7)))) (q (q (q (w 0x161637d86fd11d2 0x1bfa32ac57710d1 0x23a437d488f8c02 0x128437f48e98d7e) (w 0x7e2533c7030902 0x1bfc1cf84a11216 0x60c2bb89e30e06 0x1c0437986bf0df6)) (q (w 0x299a485c6f50aba 0x1c0448584551202 0x111c4fa86f50aba 0x1afc37d81830a72) (w 0x1afc352858511d2 0x16160298b6100a6 0x1bf41a7888f0de5 0x1a94474c9f50de6))) (q (q (w 0x242e02986f500a6 0x242a533c7ef0ae9 0x14dc0d0490b888e 0x16140f986bf0aea) (w 0x14c37a80531216 0x7ce2ae86f48343 0x145c463c8c713cd 0x26e418d83e90622)) (q (w 0x195445a8a0b0536 0x15dc2b286d71226 0x1bd422e86f10df2 0x68453381f30e02) (w 0x2d84485858500a6 0xd3c44741a180a6 0x16161cf86fe8537 0x204c0da86550b95)))))) (q (q (q (q (q (w 0x23e43e480f5047a 0x1be4018841101ae 0x14c48581a10de2 0x244437a423d88c2) (w 0x14c380823d0e06 0x223e2858552847b 0x29a62b288790dad 0x29a45b7c7950df5)) (q (w 0x240438180d70dea 0x8f602981a1047a 0x23b2534c12b0c79 0x2d8411e48ed837e) (w 0xb5c061423d80a6 0x137c0788ad31026 0x25a420880d711f2 0x8f402986f90062))) (q (q (w 0x1fec5b840318342 0x14c01887ed0e02 0x204e26d8b6a8063 0x117459f8a0b0caa) (w 0x68401880d7124e 0xc6029890b047a 0x1742029c1e313d1 0x1c00680110a6e)) (q (w 0x14dc32b41a192de 0x1b3232ac66f047b 0x1b4a47cc5370a6a 0x18ea485c8f915e6) (w 0x242c2ba49698256 0x28042b18ada95a7 0x1bac2b1875c95e7 0xd345694b6195e2)))) (q (q (q (w 0x1cb42b7889295a7 0x1cec2c081bf08ae 0x2e2a5bec5810dd2 0x1d543ad8b7d057a) (w 0xc42c0872d0ec2 0x15d2569cad30032 0xb440d04b7d96c2 0x1b2c20888e109be)) (q (w 0x2df429785370daa 0xc2569c03115a6 0x2b4e5698b89857e 0x19bc39e81070559) (w 0x645b086eb037e 0x1cf25c7cad30eba 0xaf4326866f0b92 0x2b4c397875d171e))) (q (q (w 0x27cc1574ad38062 0x1ba40df823905a6 0x1d6c2b780190da2 0x1d840188ad30b02) (w 0xc415f8ad30b02 0x2ccc0ba84ae95a7 0x169c28f8ae9082a 0x10543da8b98882b)) (q (w 0x15d25c7cad30bde 0x216c3764b918f6a 0x1fe25cac6e50dd2 0x1d7c398882f165e) (w 0x20242be87fd0306 0x642f78415171e 0xb34599441595a6 0xb441668aa48ffb))))) (q (q (q (q (w 0x250c01c84b09013 0xb8c05181b1045e 0x11cc28f852504ba 0x15dc16982cd1666) (w 0x97620a8ad30062 0x12c639f85330d8d 0x20be2ba81190d62 0x286c41789530b4d)) (q (w 0x254e0928149029a 0x2ba45c7c4a91011 0x8ac50d882e9737 0x202408c812b05c6) (w 0x2e6c2ba87e105a6 0x2b4c018895304ba 0xb34579425d882a 0x158c3af482f85a2))) (q (q (w 0x158c32c49538dda 0x4d42f94b9d8cd6 0x1ec412e4b9f8256 0xb441668a9c84bb) (w 0x203c28f87fc9743 0x1ff45cd880e8ffb 0x2b4c018841504ba 0x1d7c2b0873e84bb)) (q (w 0x1d4c2b08736882b 0x2b36566866c8ffb 0x97601882bf04b9 0x2b4e1f583dd01e1) (w 0x2e6e37481bf0eb5 0x2b4e1358ad30a29 0x27fc2e580fb0c89 0xaa41198287019e)))) (q (q (q (w 0x28040df817f055a 0xb34169882f15b6 0x6ac0dd482f85a2 0x1ce2417c2e3105e) (w 0x19242be83a10d62 0x1ce6395875f0c16 0x172e0bf80110b95 0x251606b89451195)) (q (w 0x8542c582a1115d 0x19ac30587390b02 0x95a39cc72b0eb6 0x3cc4a280a51226) (w 0x6b42f7845307f6 0x2dfc14585cb031a 0x53450d80d71196 0x974169882f024a))) (q (q (w 0xc416682d10032 0x2e6c4f98aea9747 0x1ce45d185810dd2 0xb4c4178125029a) (w 0x97600c803104ba 0x4f65cf813d0be9 0x1ce636e80710cb1 0x972417c9cf0dd1)) (q (w 0x14d43a9425d9712 0x2e8e2388b6a939f 0x2ccc07d881b0ba1 0x1c2f18011001a) (w 0x27fc5b584710ad2 0x22e453b88091402 0xb3416982e303d6 0x4644814a778062)))))))) (q (q (q (q (q (q (q (w 0x19c09e87c90c86 0x19ba481c2e30366 0x1f843c74ba58abe 0x77c26b4ba78cc6) (w 0x13d404481f508a2 0x1cfc2c5840107fa 0x1cec39986050113 0x1f245d386b104e2)) (q (w 0x286c10384b31206 0x6cc03382d3027a 0x1ac436f41df85c6 0x286c0ef82718c76) (w 0x1d820efc2d3027a 0x1b444f98ae91036 0xff62c0880f0dd2 0x77c32086b115bd))) (q (q (w 0x286c09e81b307fa 0xb8c12e8a77045e 0x77e01882d30032 0x1ac2117c12b115d) (w 0x2ccc4fc43fd873e 0x2dac23885690022 0x100616682d11012 0x17cc08c82150541)) (q (w 0x1c2c3e184b08543 0x2be43d582a10d62 0xb4400c845108a6 0x9745bf8031059a) (w 0x53450d8149024a 0x1962150c03103be 0x854044480996ca 0x1c2c30284010f86)))) (q (q (q (w 0x1cec39987090e46 0x6425985650abe 0x15d440482711436 0x524092825d0542) (w 0x53450d801900ce 0x104a044c03103be 0x1f2c2d38b7505e6 0xaac3b081b90466)) (q (w 0x1b444f9881b055a 0x160440786e90e92 0x52412e80890ade 0x1c32044c03103be) (w 0x14cc57b41df8696 0x17640ef801484e3 0x1c008800d099e 0x2a94549847113d2))) (q (q (w 0x77e2bb8ae113fe 0x9c636282710e61 0xa8635e85330dd9 0x2a942bb8a7b085d) (w 0x1ea453d89e88803 0x222209caa50aee 0x2e8c32940899712 0x7ac4658265154a)) (q (w 0x77a217c08904ba 0x534465826505a2 0x974044842f05c6 0xaec20041df8062) (w 0x9740ef82bd0572 0x1e5433841df8062 0x1ac4302425d8cd2 0x1ac439d44018be6))))) (q (q (q (q (w 0x286c200886d0c96 0x524033c80f00ce 0x6bc17187c9024a 0x35c14581810356) (w 0x22400c81df14de 0x172a018c4470062 0xa2a044c2d1059a 0x50c37f41df81d6)) (q (w 0x159437544018c5a 0x4c430f442f8aba 0x1e3c30e44cf826e 0x157c39e45f38c4a) (w 0x1852217c42f0dbe 0x1872399c1370286 0x1d8a3e1c6250aca 0x18a2436c6d10a66))) (q (q (w 0x1af2481c61b0a72 0x280a4fcc6c70aca 0x2ba45304a038022 0x193a53bc18d0952) (w 0x184a53dc73f1162 0x18ca57cc1310256 0x2d9657c86150276 0x2b7a5a5c7491695)) (q (w 0x1cc256fc6411162 0x2e2a5bac623080a 0xe7c3d54b8993d6 0x2b7e56f844f08a6) (w 0x288c21688af0ef5 0xc456f8a2116ea 0xe7c3bd4adf83e2 0x1b744f882aa9717)))) (q (q (q (w 0xec42178b6b1712 0x6bc5158ae90ad2 0xf94143828b0466 0x2242dd8a7707f6) (w 0x2dfc56f82bf059a 0x15844d1408983e2 0xc45b280888763 0x1cd4501408983e2)) (q (w 0x27c620286ec9347 0x19c2044c2d30111 0x161422946b58d6a 0x101426f87029407) (w 0x187c3798a0307f6 0x111c044865b099e 0x1bca56fc1f10062 0xc432d84cf1406))) (q (q (w 0x1c044b686f49407 0x1c0c47085a70df6 0x282c50183fb080a 0x22430f82d715be) (w 0x25b60f88031088e 0x18f42c286b10de9 0x196c37984cf12da 0x7c401884470112)) (q (w 0x1adc0f489348113 0x16164f8861c83d3 0x1cea4b6c22b1649 0x2e2c5ba49f1915e) (w 0x1852501c44f08a2 0x17c20a0c1350282 0x2b7e0a085f50262 0x2c96316813b0c95)))))) (q (q (q (q (q (w 0x1bf25c4c80114c1 0x7a61a5834f03d2 0x1fc25c5c9d10ca5 0xd0c31f4ba38ca6) (w 0x15d231fcae90b4e 0x158c3744ba7885e 0xf1c1314ba98eb6 0xd9e41d83a706ce)) (q (w 0x2aca5d5c02310d5 0x158c3a94ab382ea 0xb44d94bad8dca 0x15625d7c28b07f2) (w 0x27342a94bb1891a 0x1e4429887629767 0x1bb25dac45310ea 0xfda5dbc6e50a62))) (q (q (w 0xe2c1d683ab130e 0xc2c20b438b8fd2 0x36406d8160930f 0x14bc29887569773) (w 0x23f616788fc9777 0x2ed43c885310c21 0x1d925dac57508a6 0x14bc3084bbd8a6a)) (q (w 0x1cbc1d0860e977f 0x243c2e9879c9783 0x174e23a831f13ae 0x2e5a5e1c94b0e61) (w 0x2ef43ac4b9782ea 0x11bc24a4bbd9776 0x2f1e2978762978b 0x10c43984bc98ec2)))) (q (q (q (w 0x2f2e29a87548863 0x14d43974bcd8ec2 0xf3c4954bcf8e52 0x2f4e18f83f697a3) (w 0x10da5eac9cf0eb9 0x2f5e186868d05a6 0x340bf80071551 0x2aa61f0851082ff)) (q (w 0x169c24684870516 0x1c8a5ecc51f15d2 0x114c3d5839f1466 0x1a5c519c2d3089e) (w 0x4c45edc2db0112 0x147c55485a697bb 0x191c45887369553 0xf1c3b682629163))) (q (q (w 0xe9c41d84a108d6 0x113c22987ab074a 0xb4c53d88b10a62 0x28cc46085ef1552) (w 0x98e16d808909f2 0x1c8a1e3cbdd0262 0xe7c235c6dd0aca 0x15d422784530f56)) (q (w 0x1db653d88b10a62 0x1d8c39f83fd0c9d 0xb4c3b643fd8e62 0x4c45d789cd1456) (w 0xa2c5ee82db0112 0x217a3b6c3c7050e 0x105c3c1830506be 0x217e00183211352))))) (q (q (q (q (w 0x10c1888319071d 0xe2c03a809500b2 0xb4c0a740438fd2 0x6b40d582e30086) (w 0x217c3f3819b02ee 0x17bc3f48913150a 0xa2c127876d1182 0x15e406f81f1050e)) (q (w 0xf1c5ee82db0112 0x1bb451386e48087 0x169c16983fc8717 0x41c57543c787f6) (w 0x1614427875f1446 0x23041fd81f10b4e 0x101416d8089078e 0x10e09880df0086))) (q (q (w 0x15642aa848d1685 0x123617887a2878f 0x1db618f84e710b2 0x1e8e57089eb1695) (w 0xf1e1fd83c70af1 0x1f9e2028b971742 0x2dd403887891445 0x1f9c5ee485f873e)) (q (w 0x1f9e02182db0112 0x66c468800504ad 0x15542958a61035e 0x24643b24a278ab2) (w 0x10145138585177a 0x37c0f88a3307f6 0x24663f380430262 0x22c44188b690e79)))) (q (q (q (w 0x2244608b6105a6 0x1b7a458c13105b6 0x2ef45be4a7b9452 0x22c41fd8a271182) (w 0x24640f882db0112 0x10e15f80430fce 0x19823f3c96d14c5 0x1f9c2fa48b1956e)) (q (w 0x17d20a0cb650282 0x2f642bc47e790ea 0x5044a586609233 0x1a5c02180df0cda) (w 0x24641e382db0112 0x2aa21e3c2db0112 0x298e460896d8bde 0xfec145894b0cc2))) (q (q (w 0x19b40a085a7150a 0x19bc2af88308283 0x2241e386690282 0x10c32c80df05b6) (w 0x19841cf86b50283 0x2242bc866d09ce 0x2d921e3c04305b6 0x37c1e386b585a6)) (q (w 0x20c6440866e878f 0x14c45178367089d 0x199432e83678942 0x19a433684f9080a) (w 0x10c0a08671078e 0x19645a780df0d6a 0x19c41e386690a62 0x2d92021c0430282))))))) (q (q (q (q (q (q (w 0xafc0214141857a 0x181c165848e8087 0xe5a1e3c135173e 0x3f436f448d891a) (w 0xb405889ca891f 0x232c1fb83f30516 0xc840cd460781ae 0xeec0d689449103)) (q (w 0x251606b83f30516 0x272e4688a7f14c1 0x2a8c145818d0ca5 0x257a53fc0d71196) (w 0x98c1454b438822 0x147c48c83fb1456 0x2be416d80890b4e 0x98e16980430c2a))) (q (q (w 0x139c315885f0c45 0x14c431488df17b6 0x18b430a82d315f2 0x18c416d80890af2) (w 0x17ca131c04304c6 0x2b62131c2630086 0x18a45cb82d1059a 0x10c131862f0a6a)) (q (w 0x98c317855f0aea 0xb8a021c0430c3a 0x169c4978a8503be 0x22446f88c107fa) (w 0x218c46541df85b6 0x15cc0f881df109e 0x2404376864f01f6 0x77e480864f0256)))) (q (q (q (w 0xff2131c9530ae9 0x193c09583fd9182 0xb4c0ef890104c6 0x77e16d80890086) (w 0x1ca41cf86b10e6d 0x237c46086470eaa 0x98e29882db0112 0x124c1fd82d10f45)) (q (w 0x35c551828b031a 0x6fc43144938d2e 0x1b9440687531196 0x10c16982630926) (w 0x14c42b982db0112 0x191453f426383be 0x49409588710c8e 0x10c169853104c6))) (q (q (w 0x124c021426383be 0x66a249c2db0112 0xb8c076822b0066 0xeec4038067029a) (w 0x232c1458baf0302 0x2304033c1f101ae 0x10c16982db0112 0x77e24981df0a76)) (q (w 0xa2c4a2888107ed 0x77c5cc449381ae 0x8ac2f141df84c6 0xb8c4388645059a) (w 0x8ae092812b173e 0x1cf20efc2d303be 0x2d0c5d04263885a 0x77c16d8089172e))))) (q (q (q (q (w 0x104451345f38086 0xfec51947a3977a 0x7c446086078c0e 0x10c0ef82db0112) (w 0x17cc3d18b7d0be6 0x17ce0ef804303e2 0x232c0df80fb10c5 0x14bc375875d0c9a)) (q (w 0x22446f8b7d16c2 0x77c02182d305b6 0x181c02148078be6 0x23040f881df100e) (w 0x2eec5be82db0112 0x8ac0ef85f3100e 0x2d0c02141df85a6 0x29fa115c2db0112))) (q (q (w 0x19c4418866705a2 0x22446f8b9d0456 0x8ae0ef804305b6 0x7c41fd849300cd) (w 0x2404338866d06ce 0xb4c16d808909f2 0x19a4332865d0086 0x1962033c1df0456)) (q (w 0x8ac03387a3169e 0x19e0ef81f10086 0xb8c16882cd1561 0x4f4033422b829a) (w 0xb4c02181df0456 0x1d84486873a8087 0x6340d9849680cf 0x8ae32285e283bf)))) (q (q (q (w 0x1d0a021c2bf0085 0xe2c30e44938a62 0x178e298875e8717 0xc22f9c1b51541) (w 0x7c42fc40318872 0x17e627086b68873 0x246a303c2c91631 0x138c3bf46b78882)) (q (w 0x1e8e2758b508eff 0x28f2403c5611125 0x15dc51f480d89d2 0x1db6223876c9063) (w 0x29b22eec4670bb9 0x11a426b485f8bee 0x218e2398b1a89af 0x277a440c43b14e1))) (q (q (w 0x158447649018266 0x1116222857491db 0x174a358c43b0d61 0x10ec48845d3888e) (w 0xec622083b08877 0x16ea467c583119d 0x5d453b45bb82ea 0x24462bf8836921b)) (q (w 0x11da358c12b0d61 0x9c4d544418882 0x115c2e644779246 0x24660f181d888af) (w 0x246e1438933175d 0x24ce2fe85650c09 0x182a4a9c2f30a21 0x26ae0df8b9b042a)))))) (q (q (q (q (q (w 0x2a3a513c0ab0a2d 0x2032519c19309d2 0x28f60c984e9100a 0x182251fc4e50991) (w 0x23da536c755042a 0x7f2538c2ef0606 0x5d45a24a7780e6 0x174e27385d294ff)) (q (w 0x203249fc93f0621 0x6fc5754aa18446 0x2ef45d34ab1820e 0x159439b4aeb857e) (w 0x10c00c4af98dca 0xebe1d781fe9633 0x1ec258dcba50cb1 0x150a5a2c57514a6))) (q (q (w 0x15e42758ae1073e 0x2d3e216873e8a87 0x2c6452982bf1731 0x13ac4a5872896a3) (w 0x252e58c81250af2 0x13ac4a585311785 0x2d4458c81250af2 0x286c0a587aa9297)) (q (w 0x13ac4a5844f08a6 0x252e58c81250af2 0x2d2c29884a10a85 0xb444718b01153a) (w 0x150e58c894b059a 0xa2c18981810905 0x194a241c0d707ee 0x232c4a2894b85a2)))) (q (q (q (w 0xfec3a187790292 0x18443868670928b 0xd3c4e1864f0296 0x14c43af87310e7e) (w 0x24e42758945168a 0x17bc15f8aeb0af2 0x4942a18b1914a6 0x2d2c49c87608e1b)) (q (w 0xc4c0c081851332 0x35c1fb82d10516 0x17bc3aa875b0ef6 0x120c56c493987f6) (w 0x2c0454e84050a62 0x1c3416682d111c6 0x294c2a183fb1272 0x289458c44839632))) (q (q (w 0x92c56744838906 0x1c3622a87988a87 0x1e6617f82f314e1 0x2b3a49cc4d10f8d) (w 0x1cc58e4945849e 0x29c614f89b09333 0x133e26787330cb5 0x19b2310c29f0c41)) (q (w 0x294c3ad4aeb826e 0x2c761cf86b69633 0x1a8a203c2c7080d 0xb1c5ad8b45830a) (w 0x9340e682b70586 0x187414f838a96a3 0xd9c2988b708717 0x187c20286f70dde))))) (q (q (q (q (w 0x10ec37a43678df6 0xd9e267836696b7 0x35c43c8b5b0e01 0x621b3c48306ce) (w 0x2da61b38b5b914e 0x2dc6397855d0e45 0x4dc09f82c90c65 0x192a1b3c36716d2)) (q (w 0x19b439d88810592 0x1d6a5b4c3670ef6 0x21e40334b7d8ab6 0x1d542988b6901ae) (w 0x14c4280406786ce 0x140637d83678dae 0x2da636e878f0e45 0x1d41ad84e30725))) (q (q (w 0xe641d489330727 0x120c1b34b9f8f62 0xd9e03384830df6 0x2e8633e85650d15) (w 0x2e9605e814701d9 0x1bd21b3cb5b06cd 0xfec1f94b5b8aca 0x29a6534865a974f)) (q (w 0x14041b3813704b9 0x4dc404848300ce 0x19c241850106ce 0x1ba434d879484bb) (w 0x19e12e875500ce 0x101a12ec6210f85 0x2b1c264818508e2 0xd341b3c1cd09ca)))) (q (q (q (w 0x9342308bbd0aea 0x25fa280c1cd056e 0x1e2c1d385bf11ea 0xdc006497f853e) (w 0x51c16b8093175f 0x2ed41cc807300ae 0x2ebc0484bb58f16 0x182402b814705ae)) (q (w 0x2ebe3a182070436 0x25fc3148aa31769 0x10ac21684290c8e 0x1a3c5dd8737089e) (w 0x14c43a187410e1e 0x2ebc039860892ff 0x10b432382e10436 0x2a8c5d383b511aa))) (q (q (w 0x25fc2a0877901ae 0x2edc2988b490e6e 0x120c5b785751776 0x294c37e497f8a02) (w 0x11aa5d3c6d70ac6 0x24e25cfc39f173e 0x13c627b84f1040e 0x13c249cca531739)) (q (w 0x1ec457c8b9f0942 0x19c280897f09e3 0xe7c44d87288a03 0x2ef457b489b8732) (w 0x42c3ca874316a2 0x2e7e275839692ff 0x14fe170853f09ed 0x51c193859d012d)))))))))) (q (q (q (q (q (w 0x86c48a860909d6 0x1504170810f040e 0x1de406b83f70aea 0x1e5444d8a2f07f6) (w 0x19c241897f16de 0x114020800b001e 0x14522cec5010096 0x1184562489b8776)) (q (w 0x1340858b51069a 0x227c5ae49158096 0x11b42398735158a 0x12e025804d122a) (w 0x1404033859d09e2 0x15d44a28bba89e3 0x140627887950b9a 0x16760e7824b056d))) (q (q (w 0x27a23ccc7990d11 0x2ac2398967030a 0xd3448ac87f113e 0xadc16185ef058e) (w 0x1b5a4b3c24b0b3a 0x33c12e497f96b6 0x10bc127897f050e 0x24543ab40cf92ce)) (q (w 0x17bc3a982c70ab6 0x92c2ce82b70586 0x9745298bac84bb 0x120c2808799019e) (w 0xa0a067c4f100ce 0xb1c2388011030a 0x13940e784c90586 0x21fa12ec461069a)))) (q (q (q (w 0x29c056825d1656 0x1c3428b425d815e 0x15cc250842f051a 0x29c057825d15f2) (w 0x33c2808799015a 0x18ca067c06709e2 0xa0e534813f026e 0xa0a278c1370b65)) (q (w 0x4dc33045018592 0x4dc334470d8de6 0x259e3ca87998df6 0x259a278c4f10cfd) (w 0x24e24b3c0cf0906 0x24e62808ba7026e 0x29a6404813712fd 0x120c067893912cd))) (q (q (w 0x1a6c37440cf80ce 0x33c3ca87548d37 0x1d841b38b7c8f2b 0x73415b824d08c2) (w 0x1ba42b18b1886cf 0x2de21b3c3671273 0xadc2f7875b122a 0x92c2ce82c3058e)) (q (w 0x1e541b389390bb2 0x17621b3c0cf00ce 0x1e5434d804b04ba 0x12e067806706ce) (w 0x120c38188a70d75 0x2ef2033c04b0ec6 0x33e2f28575128a 0x19a12ec5430bc9))))) (q (q (w 0x23d455c43678fae 0xcdc193459d8806 0x35c0a383f7012e 0x184402b859d0c62) (w 0x1a7416f82070436 0x114c1fd874f0e3e 0x10ac1cf84830e06 0x22bc216864f0852)) (w 0x1cfc3b183670e62 0x3678096 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,11677712430),(24,14966702233),(33,869295341987151919),(37,614087780911355058662230925406),(41,1026919682966642856),(42,4464621008333423632416),(51,5030607101225820820708279840391200),(64,589326561757607511420547760262),(68,8228072085981321756719),(79,113260166905886),(81,65289816489413132611166344),(90,3394610754722780618771),(96,1094501715594895529),(103,5030607089437133692351727495217246),(123,7969808679346547925128),(127,36876591452328371157786674),(135,12483526811),(136,125903880405126),(140,1116992773615968284),(158,10470162465),(160,106115422683169),(171,37178785752499914044407826),(173,873790146729820294),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(181,122105197422654854925770786),(182,873791246241448070),(183,873793445264703622),(184,873797843311214726),(191,1026919682631073959),(197,8412557571358731853959),(204,819750800968704134),(205,1035923583082487942),(206,1035927981128999046),(207,1035927981531652230),(208,73148424621736776397291639),(209,127008090243279),(210,13282196230454150496295),(221,12282282137),(224,10994736881380184383498),(225,8781492448434943303822),(229,133606435250206),(234,837765199746654346),(235,1053944579064430763),(236,1053937981860438154),(237,1053944578930204810),(239,8781690634856765464745),(240,941322696770453535),(244,4929214862968606165671941969109056),(249,105561371598912),(276,68915893003520062491336849),(277,810742502202245148),(279,508957340729597981),(286,100063545024542),(287,11289920815357093109778),(297,837769598330101906),(298,1089973376620331187),(299,1089973376486105234),(301,62870046285209169762017416),(302,9150427334304831946872),(304,837720113527865376),(305,133048558133277),(312,9150512902146922102862),(317,4353683833214512390169),(321,12886179873),(333,7084031659497677651982),(336,1116994974384054330),(339,3947959048583220944927),(370,80273610948675),(382,14794739153262386675778),(395,1468229558448218118),(401,8781695141206782566535),(403,1035941177416278150),(405,133051376877661),(406,891353100413998297987756130342),(409,14027440272),(422,16242262139),(425,12175328519691929477130),(430,113263389532298),(431,128656552321162),(432,128656686538890),(435,41210733373241922982673129034027352096),(437,10470252679),(446,8154384215269987958920),(449,423389497565749318),(453,74961887156134016920854586),(454,71939683485758758525157544),(455,936862535504150670),(456,127557845319710),(457,8670969628123867521163),(471,71939720181063231424790694),(472,481935743771074586),(476,34458075586179676921987090),(478,122060086124691),(480,133055135768722),(482,100060994592822),(483,7121217923956435329055),(489,133605831155925),(490,54407565543407564495143048),(492,4464575972337149952047),(493,133604958249113),(510,614089292068507976459688329248),(512,105563317731361),(515,125356876300427),(521,71032620078056829302931594),(522,136355146326136),(527,36876185524866912287866959),(528,549710664971540744981271240730),(535,16241868923),(536,1117025762320244814),(540,105562780344367),(541,70376865292379),(542,67078129066063),(543,67078128672799),(544,2596428234849489828522301130530833),(545,414381198463688735),(546,576527830432210975),(548,616547338535794468622944296999),(555,69518621698681124309262435),(556,194620672491619),(557,194621209395299),(559,1094493470600011923),(560,16242229475),(561,16242262243),(562,66524816007200),(565,113262180917326),(571,8929224013265870381191),(577,9150584965792367902814),(582,589328375662890811123247399054),(583,837701418608730139),(585,126459206115447),(593,13282196222757367775272),(594,549502380417671210),(597,1071983720074649671),(599,128108541313192),(600,136351656632410),(604,4501523527323087593514),(605,486447588594638895),(606,105561371533376),(609,1076485117055426698),(614,1090000867967975594),(615,12886147105),(619,32947139713123221101887532),(623,16711876789),(632,864771402066083873),(637,1819521877275213875),(640,12886433825),(641,1121529913046163639),(643,125356876300442),(653,117111881121927),(654,1675405039931916340),(656,133055806841033),(657,1121529913046130869),(662,1117027414004367540),(670,6863008500583537827867),(671,316949224453934733192304394272),(673,12550856851),(674,38690090848689662831566896),(676,40377896820013243709394736621514317862),(706,1116994972370542650),(707,14351864145614343323654),(708,66528238559257),(709,576509136116899857),(710,14647165183078376472610),(711,15089887040847405711394),(712,616565776831637745371551645869),(713,66498483964537087903039633),(714,3947895998188370518033),(717,3318037),(719,783706608773414958),(720,14499591248083033849922),(721,14315123807345938333762),(722,3187043),(723,16712098008),(726,3186995),(727,136347428249630),(728,8523422688884007772335),(729,80273610948638),(730,9187573053173408563387),(731,3187015),(732,14647165200672710262850),(733,1121515066954801321),(734,14942313105852063088706),(735,15052993570294320398402),(736,3252579),(739,8633918497494601515146),(740,481935193209561117),(741,1026921332435419304),(742,1035908187906162790),(743,3252585),(744,1089951383434608754),(745,1117025763998843087),(748,80273610948720),(750,297137347494716228791800496162),(751,1058448728514674830),(753,1117021358435156071),(754,1116972981198831736),(756,936862535503716487),(757,1053922586415644778),(758,544971292731129894),(759,15705358563),(761,128103306305670),(763,16040878255),(764,1094503917571096746),(768,62127709175822),(771,11275575354),(779,684627416971264024),(780,102266796662930),(784,544997684231544857),(794,74962366992199753001402566),(795,116009685147786),(799,1121529913918742696),(809,1026919683100868776),(810,133053121749022),(825,999917878424813703),(826,1071971074416189575),(828,819735405792378934),(830,837749804301860922),(831,864771402066083904),(832,576525630670856271),(833,133605831123122),(835,927821796849270862),(836,873798942822842502),(837,80273610948698),(838,1876188),(840,71939720343210412343918790),(841,8120705049),(843,15503966415),(845,12483256432),(847,134156123865292),(849,133603213631654),(853,128655075270710),(854,1116992773347090489),(855,36574175430885540693925920),(856,576510785451450397),(857,1058448728716075162),(858,12953255969),(859,481935193277063238),(902,113262583201825),(921,10201079841),(924,927843781712404495),(947,1639370194860736556),(948,43985767317574),(949,62127709175878),(950,8523422702080093708430),(951,1026942225639678146),(952,8781677113610308010119),(953,216198623455862801),(954,4722659247634904252433),(955,4353895526037841174575),(956,1117019161626460249),(957,136349643309145),(958,783720353071489158),(959,8670969627573977489550),(960,4722875425365424341009),(961,1117012018828288152),(962,1094503917638443206),(963,1026940025743884441),(964,3948026620171965292558),(965,576509136184016927),(966,48383880863775),(967,576525629798441019),(968,126453501706321),(969,9664339998),(971,1094477525197996179),(972,126456722931745),(973,130857723322563),(974,74962182506742967994745030),(975,1071975472530317447),(976,1040456872140914830),(977,932341341542989959),(978,8412670175645416308881),(979,100617059246215),(980,8670987650768647307402),(981,10469900381),(982,508958440845156369),(983,8412715208892306628743),(984,15704998011),(985,126456051998839),(986,136354878374007),(987,761200153763561526),(988,95),(989,481917598943272974),(990,36574175430885540693934112),(991,8965991420966902775942),(992,1058470715122966618),(993,102264782938136),(994,38690090871220856651710520),(995,1062978716488294539),(996,16712007833),(997,136905506832562),(998,576511335207272479),(999,707150362641645626),(1000,2028448957264014187371642338213922),(1001,127007553347786),(1002,8781690611216795689130),(1003,14899863727),(1004,1117005969500332110),(1005,8781442908839042203787),(1006,1040432131183337622),(1007,16712106137),(1008,136351656632350),(1009,8523395679930627276950),(1010,16309330098),(1011,5313171251669196079134),(1012,14899765398),(1013,1062978718233223343),(1014,1117025761380720704),(1015,1116998272918937664),(1016,136905506963634),(1017,1094504467595583658),(1018,8781650092566125289614),(1019,136905507012824),(1020,16644055070),(1021,16644571265),(1022,128658296496230),(1023,1044962120432017583),(1024,12282405030),(1025,1040432130981970062),(1026,130857387450534),(1027,481939042305957930),(1028,12483256350),(1029,16309330130),(1030,1040438178832842927),(1031,2031745),(1032,2040037),(1033,8670987650767305162925),(1034,130857655943341),(1035,14295900304),(1036,8523395675534191108231),(1037,63225878470682),(1038,1035927975893524519),(1039,71939277558301695017074823),(1040,94011398602766),(1041,905332938320978086),(1042,100616455241779),(1043,941322698448797744),(1044,4353724365610353369110),(1045,589312355477089803850874290208),(1046,1116998270905163831),(1047,837748699420827695),(1048,8228121655819296432294),(1049,1071985919098314891),(1050,1071985919098216587),(1051,4722911454162376327200),(1052,4722875446807511818257),(1053,544999334170386520),(1054,4722875446807511965743),(1055,864757652734271518),(1056,78618302996522),(1057,36876591447815424003498039),(1058,508932599234945041),(1059,463901001410535438),(1060,130853629173902),(1061,932341341543014539),(1062,977391631870533798),(1063,9150639005139001606187),(1064,1099011913835569335),(1065,8781474434036165386382),(1066,1076474122610204806),(1067,999917878425231510),(1068,127007486197902),(1069,38690090871222506590363704),(1070,122059884912775),(1071,70730536080009972552138919),(1072,115462613680263),(1073,74055672636498179599646886),(1074,16711876713),(1075,576522879072731153),(1076,1071985919098577069),(1077,1094477526070509718),(1078,136351656632432),(1079,1094477526070542490),(1080,12953428128),(1081,136905507045596),(1082,508958440845213713),(1083,71939277553793147855814795),(1084,133603213631638),(1085,67624327643168),(1086,136905573867689),(1087,1094498968359362743),(1088,576510785988321309),(1089,1071983718934585510),(1090,1099011915513651410),(1091,549471592951046173),(1092,549504033309311041),(1093,133055471313042),(1094,62871485144761566481203340),(1095,1121529913449144499),(1096,3948017612972643049501),(1097,4501487493027436552234),(1098,1026942224498704541),(1099,1040453573807628423),(1100,127007687565462),(1101,134156727787698),(1102,1071985919098740941),(1103,1099011914909311159),(1104,62129655578703),(1105,423381800648318990),(1106,4722659247085215547417),(1107,576522879072854048),(1108,127008090218643),(1109,16712098005),(1110,544997684567400527),(1111,62128581632032),(1112,113255871938590),(1113,1892559),(1114,133605830910133),(1115,8966176068551893532811),(1116,106114214789265),(1117,927784408554283055),(1118,50033685176349),(1119,423388948413816864),(1120,15772401871),(1121,544997684231815238),(1122,8191327261707488919698),(1123,4929214864178786508055403566620806),(1124,4722789871818059030553),(1125,12282380441),(1126,69521425955102886645530818),(1127,508966136822898735),(1128,1035928531555958952),(1129,8744815162209313816770),(1130,36875705900513246224801823),(1131,127007485812883),(1132,4722789871817521881117),(1133,4722875441310759321679),(1134,14161469587),(1135,15772475614),(1136,136904701575337),(1137,106114617516192),(1138,8781690634858375987335),(1139,4722789871818058752025),(1140,8634004073578532175919),(1141,576522880616620064),(1142,3948013091778883608607),(1143,12282150963),(1144,133602944925843),(1145,128108541313191),(1146,576496489988358169),(1147,74961592125354319019557047),(1148,126456051982451),(1149,121509726724252),(1150,1026926829188128907),(1151,35968457975834282608156703),(1152,576496489585696785),(1153,1035927980054863896),(1154,2596443082875446996613553537155103),(1155,999917878022160519),(1156,549489738181656602),(1157,133056343490679),(1158,1121523313292009641),(1159,74962182506742967994884294),(1160,544971292731113504),(1161,16309305557),(1163,13318999627365622546498),(1164,1053939631262097546),(1165,599232500440034106745864749206),(1166,16711876821),(1167,7969889740291080093831),(1168,136905574113449),(1169,122059884716167),(1170,423388948413816861),(1171,127005875314838),(1172,122060286877767),(1173,1089993170111594694),(1174,1121527164602958025),(1175,136905506996401),(1176,62871706699349633019265160),(1177,102264246067216),(1178,1094504467595583690),(1179,999917877821104281),(1181,122055857741895),(1182,549497984988717133),(1183,571997215112890983675233665218),(1184,15704481904),(1185,71939646596776408078729384),(1187,4722875438011351556121),(1188,1071983720075436198),(1189,1026926829993615528),(1190,423388948413816857),(1191,73450951463264434129584322),(1192,1040453574210011271),(1193,134156727894211),(1194,1121521666105114818),(1195,1103515514603757718),(1196,119302380855327),(1197,136904701575369),(1198,8597223191922861334678),(1199,9187519002281566986393),(1200,16712007861),(1201,7674638247921580048399),(1202,133603213631623),(1204,837755296490463263),(1205,7969754636150751019153),(1206,1121529913583386775),(1207,819754099772031030),(1208,1049465722005545110),(1209,53199119357155448965939336),(1210,127558852821199),(1211,136905439699145),(1212,71939277558301698439864459),(1213,8670987650219026014347),(1214,123616834470152191827386402),(1215,105565599522880),(1216,819750800968704143),(1217,1949903),(1218,4722911454161906434073),(1219,1117012018358452376),(1220,8781442908838572466311),(1221,1094503917571219669),(1222,58034195414786414059061384),(1223,71939277553795349765021835),(1224,69520872399639044158505094),(1225,8781695141208057569449),(1226,589330189051575192122328989834),(1227,126456924520550),(1228,8781708621766947119243),(1229,67078128910401),(1230,869294794916208694),(1231,7637771781922016583734),(1232,1040428282691272873),(1233,98967590600794),(1234,127008761307302),(1235,91812442529806),(1236,8191327255111224582282),(1237,70729023284802011896602667),(1238,873796744135131270),(1239,8966135548799832473746),(1240,508942495779250208),(1241,8486502188486216564870),(1242,127005875363990),(1243,71938244391981243870298246),(1244,71939609680754869359984774),(1245,9150512902143969075257),(1246,83568924041249),(1247,100617260753031),(1248,71939609680756518627426438),(1249,508956790973792285),(1250,1076475771407745158),(1251,8523422699330777702594),(1252,8523413689381267292294),(1253,73148498426729119549341864),(1254,134704335896755),(1255,1053968764628787306),(1256,1876088),(1257,4169256924873861890073),(1258,75264597920111876423213103),(1259,15369625702),(1260,1071984270166843558),(1261,1071983720074961031),(1262,1040453574210429078),(1263,576496489585704977),(1264,35737282281502),(1265,1121529913650462902),(1266,1121521666105172172),(1267,1071985919098724522),(1268,1026919682631098536),(1269,62128313196576),(1270,12886081569),(1271,6040068121),(1272,50583575322656),(1273,102265051283483),(1274,927847080649941007),(1275,8929021365024385925136),(1276,102266796204086),(1277,71939498851661743459262606),(1278,564559297937638673671957897362),(1279,98967590600734),(1280,837768498281513018),(1281,74961001559282895580528672),(1282,71939498793112749145948328),(1283,508965587872505870),(1284,100061799694365),(1285,864790096045736000),(1286,864749957629435968),(1287,4722789871817454780433),(1288,8966189605742276296870),(1289,8966189605742343676070),(1290,16376365229),(1291,1071952930192834726),(1292,129207784300717),(1293,13825605713),(1294,7084094716488523907097),(1295,9003105614084372316335),(1296,1116978479696125980),(1297,136349643128921),(1298,15503966383),(1299,1094498966211584147),(1300,837755298839748666),(1301,136905574105255),(1302,73450730043775005798588550),(1303,544987237864570912),(1304,8670987641421523443850),(1305,9150625516330956480680),(1306,1058473471284658342),(1307,129207851794603),(1308,8781708649256550097071),(1309,8781442908838773792903),(1310,127005875372207),(1311,1062978719843737770),(1312,8781713157805590560972),(1313,65289410570967669760229521),(1314,35737886392352),(1315,292764215570333721),(1316,9150404786069051260958),(1317,599232500440079157037668876488),(1318,1094503917571219657),(1319,9187550532427431927977),(1320,614089292400864661346956189867),(1321,15772401839),(1322,133602945179798),(1323,133605830836371),(1324,134702456807590),(1325,70428415494743934446977218),(1326,1094503367748239538),(1327,1071953480082833547),(1328,1089973376687440038),(1329,9187573049875544793239),(1330,972870438983245959),(1331,74960485185556822413262912),(1332,105565599522849),(1333,1071984816164249742),(1334,1035907085977919535),(1335,106114214731921),(1336,4464621008332886638617),(1337,113261912137782),(1338,62129386946608),(1339,6494042137350181625995),(1340,8781708650907428307148),(1341,102265051127866),(1342,130857656164558),(1343,1089973376687399081),(1344,69521425955100687219212422),(1345,12282093703),(1346,136905506996391),(1347,1121530459916198055),(1348,1094498966211616915),(1349,1121530459916198038),(1350,71938244396500787288752267),(1351,9150657044280012767398),(1352,1695919),(1353,71939794188743396533059756),(1354,9003105614086855344295),(1355,932341339932188702),(1356,8191291231260732743815),(1357,39549157744366023161490262293113553030),(1358,1116991675178483832),(1359,85772310077578),(1360,8523269566496677159081),(1361,133602945179801),(1362,124806650757288),(1363,8412557571359201657000),(1364,136905506963607),(1365,8412526040113757872262),(1366,8929151952371149840465),(1367,972878135564640392),(1368,481935191867514911),(1369,1089995916877160617),(1370,4722789871817522159645),(1371,50582836740126),(1372,18777373889419200718953653516160606242),(1373,136904634179752),(1374,8596759261228663439377),(1375,16711819465),(1376,1071952930192801931),(1377,842270998262898835),(1378,1058470170803429546),(1379,8670987630975357599883),(1380,100615447625752),(1381,4722875446807444709393),(1382,79168125919262),(1383,12282380435),(1384,127005875388591),(1385,73753441118514437151785113),(1386,133606165790750),(1387,1094498966815826101),(1388,810742502202212376),(1389,1053941280395296874),(1390,100617059377302),(1391,10201727009),(1392,927840490828922958),(1393,85765866643483),(1394,292759816852725777),(1395,70727916381078397588463647),(1396,16712098024),(1397,7516725281),(1398,409868251980619805),(1399,3948017612972643278879),(1400,128655343706227),(1401,8633913994994351669371),(1402,8633913996085943459883),(1403,67078330433630),(1404,126456320450662),(1405,85768014356507),(1406,579418204780306353283685335054),(1407,136903694106736),(1408,1035926881885814886),(1409,1089970077414260850),(1410,8590934134),(1411,3947868970543292342289),(1412,355825057190371342),(1413,576496490122567705),(1414,873792346222944394),(1415,355810761995763743),(1416,16711983320),(1417,3468402267055859392538),(1418,4929214851785857893864218459160721),(1419,837770148085809267),(1421,133053390217246),(1422,508965587872505926),(1423,316949526685173452521940975642),(1424,4827792911429812183138106617438374),(1425,752167662586880050),(1426,85772108431393),(1427,508942495779258400),(1428,136905507004585),(1430,3984978655114472939567),(1431,355810211904405535),(1432,1121529913650503862),(1433,9003105606937009897652),(1434,4362534943),(1435,297135835857880420980431011864),(1436,8781708622316568699019),(1437,4362469408),(1438,16711991477),(1439,1094503917570941109),(1440,62126769430560),(1441,1121523315707928729),(1442,1094477526070583465),(1443,576527277119430688),(1444,136354877857822),(1445,98967590600816),(1446,819705715018350624),(1447,136347495669789),(1448,73450656099160081296490635),(1449,927827290380312609),(1450,9187550532425552830630),(1451,927841584702472224),(1452,33853022344527157685223464),(1455,1026923531458642059),(1456,133056611958907),(1457,1572993),(1458,10470228001),(1459,1116954284601581623),(1460,7600896298275689971790),(1461,8707921672963121168558),(1462,15369650290),(1464,133054732394574),(1465,128656685883470),(1466,1117005967486820430),(1467,9150404794861318774800),(1469,7158160957197448724614),(1471,1876124),(1472,8633652752125667172382),(1473,3948013102775342063647),(1474,134702188167317),(1475,864741711292137504),(1476,133053390708902),(1477,810746350761476216),(1478,1116958684460212256),(1479,1121524415823896769),(1480,9150620988538381877342),(1481,549489186278096925),(1482,614087779582941778578738987064),(1483,1089998115900416169),(1484,1053944575976980574),(1485,1053944574902657067),(1486,128655343706142),(1487,8191286724913870004366),(1488,837749804301860987),(1489,75264598415575460902961320),(1490,5792966772361025167496),(1492,128655343706224),(1493,8965959893569615552647),(1496,1121527714358689959),(1497,1121523864725569715),(1499,1117019163908300858),(1500,124806851911818),(1502,136355684073591),(1503,1116971880411979792),(1504,1089984369185931345),(1506,1071983720276967622),(1507,136347428741232),(1508,136355683164272),(1509,126451824091248),(1510,133056342974576),(1511,1089997567486255182),(1512,9039994589287791878342),(1513,1040453574210478230),(1514,1089999768120123498),(1515,15369666753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577926,get4 s2577926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c03988670c21 0x19c24187030ec6 0xe7c3e640678096 0x12c03380ce86cf) (w 0x33e272899880cf 0x157437688b70ec9 0x167639f84150aca 0x1aee37685650e7d)) (q (w 0x19c2ce85e50a86 0x42c1fe459d8096 0x1674033825d082a 0x12c03386bb0096) (w 0x97609b867080cf 0x120c025870300ce 0xc1c1e58a808097 0x13c4bc40678782))) (q (q (w 0x19e03389b287fb 0x3ca2cec1070841 0x2a2219ec339067a 0x50c2f840ad815a) (w 0xec43304143828a 0x4dc50547958cd6 0x199c09b86f8922b 0x23be47782aa9273)) (q (w 0x23960cb84e711c9 0x21824a2c0db0515 0x259e002851b0782 0xa2223bc00508ed) (w 0x226a4bcc9a50a1e 0x1f6c006489b8a4a 0x93c52b47db93f6 0xbcc17783f093f7)))) (q (q (q (w 0x2a2619d83269503 0x1e72487cbc5121d 0x269258cc2ff05de 0xc7c45489a902c2) (w 0x2d6e10984f29657 0x1f425aec4630ba5 0xdec26344d589aa 0xf643aa47d186de)) (q (w 0x5b45474b6f8da2 0x7344c84b7982b6 0x1d2438c83109323 0xbcc00989ae96fb) (w 0x14cc3674ba785ea 0x20b641686be975b 0x9e013802307ed 0x1b7437388910c75))) (q (q (w 0x1ab416e48918dbe 0x198c5c08660975f 0x23563dc88d49703 0x1ca25dac5330d01) (w 0x1cda5ddc7310a62 0xed446a4bc38a62 0x2f6609b86fc978b 0x11425edc1370de9)) (q (w 0x2f6c33144518f72 0x2f665ec866a97b7 0x2f7633181290c85 0x18f430f81270cb5) (w 0x2f7e0978612824f 0x113a4dec9bd0de9 0x2eb43af4be18f72 0x2f8e3dc8483175b))))) (q (q (q (q (w 0x29e25f2c137115d 0x14e45824a7988da 0x283e3dc8a0e97cf 0x5725f4c41f0cd5) (w 0x1b1a5f5c077049e 0x202c49f4bed8a72 0x1bea5e2cbc5127f 0x2eb25f7c7030a62)) (q (w 0x2fce3f08bf195de 0x211a5c0c8d51701 0x14e43674bf5842a 0x23543304bf78ea6) (w 0x1d5429c86d097f3 0x2ff629c85fa97f7 0x1d52094c12917bd 0x23243114bdf8a62))) (q (q (w 0x1f642ba48c98de6 0x1c8c1cf873a97ff 0xb3c4718aa49803 0x1cda601c1490596) (w 0xa8c5cc4bed97da 0x1c8a602c7b91733 0x2bbc3f04bf997f2 0x178e2f18752980f)) (q (w 0x462604c31d0f5d 0x299a605c7ef027e 0x288c2274a678f72 0x25343114c0d8f72) (w 0x21b44e18118981f 0x3046457886c9387 0x16724dec9bd1819 0x1a4c3ec862301ae)))) (q (q (q (w 0x1bcc39886610aea 0x280a2cec7b90ff6 0x35c21046938f72 0x1ec44e187b90d26) (w 0x1fec6028afb0546 0xa0c15187b10b3a 0x16764f887228843 0x108621382830842)) (q (w 0x1a4e4d780a90a2d 0x1fec5cc4c1387e6 0x2d2457785e29733 0xa8c3d88b8095df) (w 0x2fe62138bf89703 0x2fe43dc88d517d1 0xa8c3d8893f076a 0x24fe21384350866))) (q (q (w 0x301449f8aef1775 0x108621087fb084e 0x1c8c39d8bdb115d 0x10862138421127f) (w 0x18f637e85c90c79 0x28cc55281e5142d 0x2a8c06b8add0326 0x2e6250bc5770062)) (q (w 0x285c5ba4b998f72 0x109c5dd87d917c2 0x202c1f4849497d3 0x2fe62bb846d08de) (w 0x2adc5f88a171405 0x1ee43fd8be9084e 0x2f7e5ef8762956f 0x2e645f48ab715dd)))))) (q (q (q (q (q (w 0x2ade21087fb084e 0x88411282d51549 0x13c402b80730122 0xfd406880d5135e) (w 0xc6c50b8b81076a 0xc414181250546 0x27b43fd84cf0072 0x2f406880ee9733)) (q (w 0x3bc55789ae81df 0x2e642f78b81076a 0x24e426788950072 0x4943fd82a3084e) (w 0x108455b828313da 0x2e0650b8bf2955f 0x2e045a4813717dd 0x2adc3868aaf099e))) (q (q (w 0x109c49f8421084e 0x24fe3dc878e8843 0x2f140e54aaf8ff6 0x11741bd89130aca) (w 0x242255bc427129e 0x244c21b4b818aca 0x2e664a7845d06f6 0x2e0247dc30511f5)) (q (w 0x23341da859d15f6 0x10842138b9911f6 0x109c55b859c9703 0x19841cf866c956f) (w 0x109c49f859c978b 0x124c3a84bf18ff6 0x12c06d89068927 0x2fc43da8493112a)))) (q (q (q (w 0x1fec2108b81156e 0x22bc3aa49078f72 0x2eec55bcb8d0a62 0x2e062138b9917e2) (w 0x280a46ac56511a9 0xfac329826701e6 0x221428981af068e 0x136c2b389490f0a)) (q (w 0x109c4a7845d0636 0x29e421983110ff6 0x241c5c084350aee 0x2fa2133c7b90842) (w 0x1fec2138aaf156e 0x109c2ce8267120e 0xd1e5ee86f484cf 0x22522cec28304cd))) (q (q (w 0x1cc27847859272 0x640908091004e 0x128427b82070426 0x4dc338866d178a) (w 0x133c077879913da 0x15d2090c7b9024a 0x15d63dc856517de 0x27b426780390242)) (q (w 0x16743c288df0ff6 0x99c5ed842104ce 0x1dc0c0802e8243 0x5742408b0d063a) (w 0x2904265845503a2 0x3dc599402f8072 0x253c22e8a170ace 0xbc4cc835c81ef))))) (q (q (q (q (w 0x228427b84d1040e 0x2d243368bc50942 0x1e642ba81370ce2 0xc401c80ef01ee) (w 0x29e41888bdb099e 0x27b414184350866 0x4842bb87fb0e1a 0xa8c2108267024a)) (q (w 0x3de5fd893e805f 0x2bda017c5a7005d 0x4863dc873f0962 0x30145f18c070fb1) (w 0x109c15187b10242 0xbc40787b90906 0x10860df880684cf 0x10ce398857b0e59))) (q (q (w 0x198a2bac7b917fd 0x8be321873b045e 0x24fa2cec80f0905 0x23643314785901e) (w 0x1c8c321873b073e 0x2e6440787b50f0a 0x99e3dc8267084e 0x1e163da880f0f1d)) (q (w 0x167401782d304cd 0x1f82133c7b9005e 0x2eb408c87d90b92 0x1ec40908c050b3b) (w 0x1e12090c80f0546 0x1e163dc81211732 0x109c3c2822f0e45 0x1e1601782d3045f)))) (q (q (q (w 0xa1a3c7cb651405 0x35c5518add1296 0x2dfc213878f11b3 0x623c7c7b9101e) (w 0x203c16d878f0112 0x99c01787850f72 0xbe2d3802f05a6 0x113a133cb530de5)) (q (w 0x1a043a247858506 0x1e1c4de478f8e4e 0x4fc32549078e6a 0x113c133843d0dfe) (w 0x109c3c2494b8f72 0x1ee401787fb07f6 0x2f7c46d8bba8f0b 0x10f460786f29333))) (q (q (w 0x113c3c389bd8802 0x1e3e3dc83fb0f1e 0x1ee43ec88db10d9 0x1ee43fd88c891b7) (w 0x285e3ff8aee9193 0x1fec2138733089d 0x27d430047338f72 0x1ccc37e86ff069e)) (q (w 0x236c4648a170032 0x109c20b83430672 0x1ee43fd83d107f6 0x1e1c49c844e8673) (w 0xfec213878f0672 0x1e1421a87fb005e 0x113a19cc7b90aca 0x1ee43fd83fb137a))))))) (q (q (q (q (q (q (w 0x1c9c21e87488e67 0x2662399c7330f0e 0xfec2138417149a 0x1e3e3dc87fb07a2) (w 0x1e1c238894f0925 0x159419c87330f1e 0x1e1421a802f084e 0x1fec3c28435120e)) (q (w 0x192a19cc02f084e 0x1e540958641087a 0x1ee42b2844f15f6 0x1ee440784830b3a) (w 0xc446c81208927 0x10dc20b830d0926 0xf441fd842711f6 0xce41698339005e))) (q (q (w 0x203c2418b908243 0x236411744938f72 0x105c18684930062 0xf445cc88fb086e) (w 0x4842b28339005e 0x198a090c33905a6 0xfec213844f0256 0x484321873f0afa)) (q (w 0x3032117c7b9005e 0x189439f857d13de 0x109c11784350f0e 0x486090802f0e6a) (w 0x112c133839f0801 0x8be3dc8b63089e 0x18e2133c9210bdd 0xee446a43398a72)))) (q (q (q (w 0xe7408b80b50172 0x1cb43a3864b0c5a 0x113c2268581178a 0x1ee427c8b6515f6) (w 0x27c205ac41107f6 0x1c8c31286430276 0x109c21b8363016a 0xbc090841107a2)) (q (w 0xb4c4a686f8816b 0x103405a88950c4e 0xbc1fd81210822 0x1c52017c7b9084e) (w 0x23dc2bb84c70762 0x197c08385670a3e 0x1c2c3838ba70a22 0xbcc177830305e2))) (q (q (w 0xa8c01782f505fe 0x4e4319402f884e 0x2d609381290c2a 0x7e205cc3e1050d) (w 0x292208bc6d10892 0x6544c441218f72 0x4a63df85c6824f 0x4e60cb80db10d5)) (q (w 0x4ee36b81370cb1 0x5821b1c7b51609 0x27ac43643b18212 0x6341f5886a8773) (w 0xe7c3ad444990a2 0x13a40c48b548897 0xc940ca849c889b 0x13a4527419589d2))))) (q (q (q (q (w 0xec608583b0889f 0xe241c3834f0895 0x14342aa444b8f72 0x1676109875a8927) (w 0x109c36b8be50cb1 0x5722e3c6e90dba 0xdbc3f54627839a 0xa4c2a4473386f6)) (q (w 0xf341e888cc8a93 0x74c5dc887887a3 0xf5c42847478996 0x60c36843d7879a) (w 0xbc2e347858eaa 0x196409582608b8f 0xbc36e84270c76 0x15f409a8a0e84c3))) (q (q (w 0x171c16982608f1f 0x1bd434086fc84c3 0x23265ba88808f2b 0x9c246dca5f0f7d) (w 0x1d6a138c7b916e6 0x1fec2138681115e 0x1a0409f864891ef 0x2ad247bc7fb11ee)) (q (w 0x23dc321873b073e 0x1e543dc87fb084e 0x302c60847958ff6 0x9c621382710f2a) (w 0x1926324813f0df9 0x1e564dd89b10e59 0xc9c010802706f9 0x55c2a5402187ee)))) (q (q (q (w 0x27401083fb1296 0x8245b7827d018a 0x20dc1038439041a 0x1d8c3aa82930306) (w 0x22bc3fd87b5084e 0x1e5447d802f084e 0x10dc00c8795169a 0x2e6421383d114a6)) (q (w 0x863dc88fb04e2 0x8cc59181cf1055 0xc439984371136 0x26ec36286611192) (w 0x15dc39187310c82 0x55e1cf86b0813b 0x1cfc32787630ce2 0x195a1bec7fb168e))) (q (q (w 0x1b1c31c86d102ae 0x984010809d06fa 0x8614187fb04e2 0xa0c3798427170d) (w 0x4dc32b40218042 0x9841648020813b 0x18ac2b086248043 0x1ee44078a0282af)) (q (w 0x98415f802084e3 0x244c3e884368043 0x152e111865286fb 0x15541fd8411045d) (w 0x86010851f084e 0x1f2a117caa51745 0xafc010473387ba 0x8613082c904c2)))))) (q (q (q (q (q (w 0x107a130cbb71729 0x227a20fc7b90ac2 0x2a5435147958ad6 0x171c2bc824d0ad6) (w 0x17bc3ca47d18042 0x842e387d10f2b 0xfbc5dc879c8fa3 0x15dc0c98b5110d6)) (q (w 0x2d7c2b584489057 0x21e406c810c8893 0x20ac16184490252 0x1e5447d8b7f0272) (w 0xb2401085c70fa2 0x229c39641298b8e 0x36c02544498de6 0x2e643dc87fb10f2))) (q (q (w 0xb2401085c70252 0xdbc3a3456b8b8e 0xf5c1be843706f6 0x15ac16485770042) (w 0x239a094c1290b8e 0x6446c861d0b0a 0x1ba21bec57d0112 0x1ee437684830af6)) (q (w 0xb6c1be86ec87af 0x4a41eb86590dc6 0x1ee4213802f0042 0xf5e20b83f486fb) (w 0x4a61be82bf0251 0x93442880b90b4d 0x1f1c2f740b98a3e 0x2a841118aa91772)))) (q (q (q (w 0xb4400c8a011516 0xdec2c08043059a 0x171c2aa86e912aa 0x4a428f80b90dc6) (w 0x863dc802f0042 0x1fac4cb83d90d51 0x15fc5da8715126a 0x21fc33c82f10de2)) (q (w 0x8cc004800f0026 0x1c8417a82f30a2e 0xc0c15e84368173 0x15f45da41298602) (w 0x147c09480b88607 0x1c1c36d85110ace 0x8417a82f30e16 0xf445254021805e))) (q (q (w 0x1d92017c021119a 0x1b5205cc5330a6e 0x4a605c86d30a5e 0xa344df80d902b9) (w 0xdf63dc845286f7 0x108a1e8c7b90f59 0x1ee421243d98f72 0x10963dc87bc8847)) (q (w 0xe1a1c2c7b90709 0x1ee41c443878f72 0x10de3dc88be8713 0xe0a229c7b910e9) (w 0x1ee400c43838f72 0x159e3dc8a2e8033 0x2bf22b5c7b91249 0x1ee458945c78f72))))) (q (q (q (q (w 0x1d1e3dc899a8d53 0x2222044c7b90111 0x1ee402147958f72 0x1e263dc87888087) (w 0x120a3d6c7b91145 0x1ee43f344838f72 0x12e3dc804a8f7b 0x1aba3e8c7b916d1)) (q (w 0x8c10246af8f72 0x1ee6125828102be 0x108a3f3c5771581 0x16043b047fb81f2) (w 0x20de17a89529057 0x9945c582bb04a5 0x21d6012819c90a3 0x1f32444ca25095d))) (q (q (w 0xfdc06e88190732 0x111c32a85711152 0x2066137890b063e 0x20641fd88810e79) (w 0x206613786550ae2 0x193440c83670e5d 0x15c40a5814d0caa 0x1d721b3c12504de)) (q (w 0x127c0c084b5146a 0x11da40cc1f509ea 0x22cc48544778046 0x9c59548a384de) (w 0xb8c3804027888e 0x682454c2070426 0x155443888bf84da 0x1044137890b11c2)))) (q (q (q (w 0x4dc48248718172 0x228c39785710caa 0x1d8427486b91152 0x21c4380826f1216) (w 0xc4c1c348718e9a 0x23363e480b89193 0x236610988ff1361 0x1c040a68acb0c1d)) (q (w 0x1954466849f11b2 0x1d8435c8871024a 0x9bc485857109d2 0x20e2438c8a30e5e) (w 0x228c2b8860f155a 0x22a42b884f69073 0x1cbc41c814d073e 0x1d842ac849f1146))) (q (q (w 0x22fa454c0b90822 0x242c47082e3043e 0x2e4208855504de 0x1934358873c917f) (w 0x5340a48aad0caa 0x1d844548019117e 0x228c13785710e9a 0x15cc2b88b1e9153)) (q (w 0x3ee375864d01f6 0x242a375c0570245 0x2e4208826f12b6 0x3ee16380fa917f) (w 0x1d3426f86550342 0x242c47088a90e02 0x225405c841104de 0x22fe38e874d117e)))))))) (q (q (q (q (q (q (q (w 0x9b40d082d701f5 0x3ee137874d0ada 0x238445f88a90e02 0x2e4208826f1216) (w 0x233426e8590919b 0x137c0d088bf0e3a 0x1044137890b11c2 0x3ea2c8c74d0172)) (q (w 0x1644496846309b6 0x22fc454870110e2 0x242c47084df0342 0x1d3405c841104de) (w 0x4dc32a40fb8cde 0x9bc454870101f6 0xffc20185be81f7 0x18bc2b88b0a8b23))) (q (q (w 0x21c6137865501f6 0x22a600c89f705c5 0xd9a45fc70100e2 0x1c043b0814b0656) (w 0x12d43b3432b90e2 0x83c10584a31142 0x6c4548b0f03f2 0x176c2f085c3062e)) (q (w 0xffc20185bd0b42 0xe14457837d06ca 0xe7c45f8131070e 0x15c438d874b0656) (w 0x228c39785330a72 0x1c043b080fb0c5e 0x183c137865510e2 0xb3c16581a08417)))) (q (q (q (w 0x113445782630c9a 0xc4c48580b90e9a 0x3ec317812d070e 0x1d8410583a300ca) (w 0x9bc32a88710e02 0x2c3a05cc8a30e5e 0x1ae410a88391032 0xe1c1c283130172)) (q (w 0x82c04380650746 0x1cbc48585710ec2 0x21e13786551146 0x6205cca250031) (w 0xb7c4538207101a 0x4b652c855481f7 0x26d2105c3cf0781 0x1d41ca420f81ae))) (q (q (w 0xcae1218ace84c7 0xe94228836909e9 0x111c06d867286cf 0x10c453870086d3) (w 0x4dc04386d30ae2 0x1b4c2b880430e02 0x114225ac66f010e 0x1d822e1c39b0856)) (q (w 0x6ec31744b5896a 0x2ef43b28193080a 0xb7a0ddc0870da6 0xb4458145e1826e) (w 0x1d342d8880c8cab 0x15c402180190e3a 0x16c604386d30e02 0x12bc2a9826d0ca9))))) (q (q (q (q (w 0x16c638085b1081a 0xb4415f8a7f1605 0x1b4c2b880430032 0x1c042aa826d010e) (w 0xac453b814e8cab 0x3ac15e80db135a 0xb8c53f828b050a 0x19542d881850446)) (q (w 0x1c0402180190e3a 0x16c604386d30ae2 0x20344fb81bb0b15 0x1c740218019177a) (w 0x120c33784470e5e 0x21c36985710e02 0x3642e841bb8b62 0x22c071837c8b63))) (q (q (w 0x183c5e0821b0f02 0x15c4030807300fa 0x11ec49e408b8376 0xb7a071c5730706) (w 0x1144071859112fa 0x1562071c39f0ae2 0x38c3978447071a 0x1a6438d874b07f6)) (q (w 0x13c3b087570376 0x7841fe40e384b2 0x2c0c0718571088e 0x8040e8875d038a) (w 0x1d840458a5f030a 0x133c06d80d90ba2 0x35c31781bb05b6 0x21c369880d0cde)))) (q (q (q (w 0xe7c3c641e18e3a 0x38c0f0872f04b3 0x7440e2875d1606 0x22c52f81850402) (w 0x133c06d80d90ba2 0x35c31781bb05b6 0x21c369880d0cde 0x1d82045c7610e3a)) (q (w 0x22c275872f04b2 0x2f42071c1bb0cde 0x15642aa8a5b07da 0x15dc27580e307f6) (w 0x21c369880d0116 0x9a4515408b8e3a 0xb1c55340e384ae 0x38c04386d30e9a))) (q (q (w 0x1c7440682870016 0x1b4c045828b030a 0x27144c140e3810e 0x644071815b11ba) (w 0x1b4c045828b0e3a 0x281c3ae41c5810e 0x1cbc48d87a90e7a 0x118403081fb038a)) (q (w 0x150c14382430ec2 0xa2c0c880e302b6 0x21c369880d0116 0x271458188490e3a) (w 0x38c0ad88dd0486 0xa1c1458191030a 0x21c369871d0116 0x38e06d85b08117)))))) (q (q (q (q (q (w 0x22c10385710bc1 0x2045c1bb0cde 0x26d45de40c7818e 0x71604386d30116) (w 0x18bc26782071309 0x71407180d714be 0x2ef43b284e90326 0x21c36985710116)) (q (w 0x1ae2043c1bb05b6 0x2f4a043c087096a 0x6a42ee408b888e 0xcec479828a81c7) (w 0xc420883f70ab2 0x7160438b048377 0x2a320f0c07504b5 0x294c00c41fb8016))) (q (q (w 0x96626c84cc84af 0x193212dc0711611 0xd5412c433b8592 0xe0e216843684b3) (w 0x196a1c6c0610711 0x1f40af43fd80ca 0x92c561447b8f46 0x16c64ca8b9e896b)) (q (w 0xe122eec3a3070d 0x2ce410245e1941a 0x7341408aa703fe 0x36c33f460f89ca) (w 0x1936274849c8c5f 0x108a32ac34b0845 0x1c54d4673869e 0x24443084699801a)))) (q (q (q (w 0x1ab6356882c8d73 0x108a38dc0650709 0x156c5824423820e 0x1cbe5b18b048e3b) (w 0x1d2e263836d1481 0x20c23abc12f1149 0x1514170475d830a 0x9b413285148a8b)) (q (w 0x1d9e2138be08ecb 0x22423c0c0bd0245 0x270c258478d94f6 0x20361d484508f47) (w 0x6cc03088c90935 0x62427489a1040a 0x20b654281fe9033 0x20e6100887503fd))) (q (q (w 0x20ba438c2130ead 0x20be0fb81f91356 0xdf20f9c1f30e01 0x89c171470196c6) (w 0x1ea622e87a890eb 0x1cb450d834f0e35 0x2d2a448c60d0eb6 0x614451c2c3058e)) (q (w 0x42408585d8914b 0x22fe452828a9153 0x200a464c13305bd 0x8c2466c4e913b6) (w 0x239e52f820500e6 0x1c6442482c30d31 0xaec5a546998e92 0x13944a0872f0572))))) (q (q (q (q (w 0x2f7c2ec80450d32 0xa140c981850322 0xae645f84b5056e 0x1d6c2ad8bc90e5d) (w 0x93415f876109ca 0x232433646998572 0x27f43068b630dfe 0x7fc3dc8073040e)) (q (w 0x9041408699040a 0x12d43a487190572 0x61428342b9917e 0xad41588749050a) (w 0x36c2ec42b58572 0x141e45f82b981b2 0x2b1c3ad855b01fd 0x141c3aa8bcd08c2))) (q (q (w 0x146414282330ec2 0xf9c22640ff8d46 0x3ac0a7469991c2 0x1cc39782bd05c6) (w 0x1d6c0d9855b03fa 0x3fc56385550aa6 0x22fc34c8bcd08c2 0x1a8c3b08507039a)) (q (w 0x141c3a48407056a 0xa4c36b40eb914a 0xb8432d40ff8dda 0x41c374414f96c6) (w 0x203c58242b58e76 0x141e030884685c3 0xeca34cc5371609 0x12dc389433f867e)))) (q (q (q (w 0x21a1d9c2e905da 0x18c5fa44b78a6a 0xd6c0e88ac48f73 0x22962b782de908f) (w 0x2292414c0c91051 0xdb449848a58426 0x23260a38a42917f 0x302247bc21309e9)) (q (w 0x161447548fb860a 0x2c0c2ae89a291ff 0x114420d8384920b 0x23041a649078ade) (w 0x8040d585de9217 0x7ca488c1cf09ca 0x111c4854925857e 0x1d863b0839f16e2))) (q (q (w 0x15bc228842d0675 0x19bc09b873d085e 0x138c4c1433b8ec2 0x10bc19d89248cdf) (w 0x157416d8bda8677 0x1cf621789250676 0x1cc4d084611461 0x24440e7822500f6)) (q (w 0x15bc433873a8ec3 0x181439e82bf03e6 0xb0c16389050ec2 0xcec2ae842f069a) (w 0x10be15f842e8ec3 0x3c2482c29104f5 0x229a046c0f3011a 0x1d8400c856f0e7a))))))) (q (q (q (q (q (q (w 0x157439d842f03e6 0x15bc3ba41f38676 0x10be1fd89ea8677 0x15762c1813310cd) (w 0x12dc37d88670c11 0x12dc582473d960a 0x139451c47618b9a 0x1c765b1871c90cf)) (q (w 0x212485c4750ec1 0x265c40284e709d2 0x93415f8b631216 0x242e125815f0502) (w 0x17ac46088670109 0x242c17881610ab6 0x92c0af824d0ba2 0x2d8c0f98760810b))) (q (q (w 0xafc0428577100a 0x92c0af8281049a 0x156e2c08718810b 0x111c34381f3088a) (w 0x9342e684b70b66 0xa040af8577100a 0x115c2f547618496 0x10a22bca5309d2)) (q (w 0x167c397890b8ab6 0x1a2a2cfc24b02be 0x152a449c1b91126 0x224c0fe871d0576) (w 0x17ac343857908ae 0x9042cf85df173e 0x44412685d10502 0x92c0af82f105de)))) (q (q (q (w 0x1a1a088c761010a 0x185c1fd85d9128e 0x265c06b8a8110b2 0x7cc0888571096e) (w 0xbc412685b30ec2 0x216042824b02be 0x44633481310c51 0x2b7c267822905c5)) (q (w 0x7cc5824229824a 0x115e0f9872e8577 0x152e4fe82b103f9 0x79e04a81e703b1) (w 0x23aa042c0db0109 0x2f3c582459f96c6 0x6cc2ac83fb0b3e 0x7cc07581eb0ca6))) (q (q (w 0x152c5b18803049a 0x92c120800f1022 0xa0404281cd03fa 0x7cc5e7872e83fb) (w 0x101c227873c8483 0x7f415f807316c6 0x3ac408808508c6 0x1182075c24d03e6)) (q (w 0x183c56383ef089a 0x214140824d14a6 0x8a407541fd9022 0x35c00c81fd1022) (w 0x19a42e4864681d7 0x2c1425b8bd50e6e 0x7f65b181f30482 0x1272114c5810085))))) (q (q (q (q (w 0x1552120c57707de 0x1332227c88b0416 0x13b418884cd86b2 0x14a42b488e1095a) (w 0x3c1268579080e 0x3ac0f88811010a 0x3ae2ac85550562 0x238423084c903f9)) (q (w 0x15dc15f84070ad2 0xac4408855501d6 0x1cea075c24d010a 0x1c8a0fec64b1102) (w 0x7f42cf86411102 0xe0c33141fd96c6 0xa0c0fe865b0c66 0x3ae07583fb057e))) (q (q (w 0x111425b88a70df5 0xb2407541fd96c6 0x49404889ec81d7 0x21641ad84628707) (w 0x12dc3974461934a 0x1441bc838e8a97 0x3c4aa835707ce 0x19a448086088b3f)) (q (w 0x152c2e8cb630df6 0x7cc1ab805100b2 0x156448e84ad0622 0x6400786970b3e) (w 0x111c40884071096 0x3ac15f82b10566 0x115a159c24d010a 0x111c34b85d1096e)))) (q (q (q (w 0xacc03a807d0032 0xafc0758085049a 0x2d8c04440858516 0xace0e78a3e81d7) (w 0x115e2bb89830041 0x7fc418879b03b5 0x15dc111818514be 0x12dc5bf85ca896f)) (q (w 0xafc16882d3059a 0x29fc41b8830896f 0xb342e58223030a 0x12dc23882d10ad2) (w 0x20442e544b7857e 0x6ac4978a608a97 0xf9414545d1921a 0x14ec4e885cb0b76))) (q (q (w 0x2b9c374471d857e 0xa1c04f82330452 0x2dac5b0844707ca 0x28ac54285691566) (w 0xb8c09282d30e3a 0x172c2dd890d0ba2 0x274415f84b70032 0x10a114c2d10a76)) (q (w 0x12dc00c8229101e 0x13a40e145d1859a 0x1c403280190bf6 0xcbc07141c380c2) (w 0x6424f8b5a81c7 0x1c765ba837c865f 0x1cf627584b70af1 0x61413482d11715)))))) (q (q (q (q (q (w 0x14ec14582871516 0x14ac57047618906 0xb442418185150e 0x154c1a188888a57) (w 0x88c4fe812d04d2 0xa1405487071022 0x294c4b642698906 0x14ac1348a3d1712)) (q (w 0xeba134c7610906 0x9a21d7ca05030a 0xbc41cb42698e7a 0xdb41ca452b85de) (w 0xb345c5436d872e 0x1d8629d88b905a2 0x9a4021c0430031 0x20c62c0872c84d3))) (q (q (w 0x1a222cfc0750b3d 0x2044087859f1216 0x640eb855901b2 0xb445558185035e) (w 0x20c446082d3059a 0x204414282870052 0x27cc155410f84d2 0x52c119856f0dd2)) (q (w 0x9a4407810f0ec2 0x9a2087c2690b02 0x12a4531414b8b02 0x5d41458a6115d2) (w 0x1ba4443866c83af 0x645cd82d30c96 0x1cb446081d7030a 0x52e134856f0296)))) (q (q (q (w 0x75e00c884f1089 0x52e134814b101d 0x167e16682d11695 0x167c2bd81d70c21) (w 0x10cc3fc873d1182 0x43e0a5810f04d2 0x15e4273863f1395 0xb4457041d7859a)) (q (w 0x43c0a582cd03ae 0xb441668ae0821f 0x17440a5810f0fae 0x214142410f857e) (w 0xefc06c83f8810b 0xac435414b863e 0x945d5402b805a 0x75e0f284b4804b))) (q (q (w 0x21fa134c8a70031 0x10ce0ae816105e6 0x2ac0eb84c310fd 0x130e43c800b096a) (w 0x20dc50f8a950335 0x66e0ba826d1002 0x11222cfca710e61 0x17dc2f780191182)) (q (w 0x140c025444996c6 0x2d8c08580b50892 0x21e406b8579021e 0x13ac0978268816b) (w 0x17642d986870c2e 0x2d8c06b80b50cfe 0x21e42bc84c3021e 0x196c3b985fe816b))))) (q (q (q (q (w 0x1e9421c8adf05be 0x35c5b183ed071e 0x21fc289868308e6 0x7342f7801909da) (w 0x11c027800f116e 0x2d443781b90866 0x15e443c84c3021e 0x30457040b5849a)) (q (w 0x9340cd80b509ce 0x2d64b28579058e 0x2d1a060c4ad11a1 0x2c3c05a419b8ade) (w 0x21fc1f5866b0b3a 0xa1c0c0818d0bde 0xb1c37e8adb0d46 0xb0c1a68019057e))) (q (q (w 0x6141638ada84d3 0x9a4161834d0d46 0x12d40eb81d884d3 0x21fc2f781610326) (w 0x101a0ebc34d0c6e 0x7660c681d708da 0x144c56b847313d1 0x794351818d03b2)) (q (w 0x7661a68965050e 0x198c59783eb0169 0x640ec85ef10fe 0x9a42b081b9039a) (w 0x1a8c14381d70302 0x5420ecc34d12ca 0x2404302809101ae 0x1bd400c81ab035a)))) (q (q (q (w 0xafc1638b51001a 0x10433187350586 0x76443787cf008a 0x2594351828703ae) (w 0x1584151834d0ade 0x98c040404184d2 0x2461098b9a8103 0x1922020c0410f61)) (q (w 0x2f620ebc3470ac2 0xafc0eccbdb0ac2 0x17445b142698f62 0x101e28f8510868f) (w 0x263a224c4e11425 0x13a409344ad89d6 0x7ee00781fa824f 0x264a25ac5811019))) (q (q (w 0x2a044d444c389d2 0x17462be804a8b3b 0xd9a30bc2a31355 0x159421143678b02) (w 0x4ce099833a8c7f 0x16c219dc4471655 0x129c06045b189d6 0x20600180808183)) (q (w 0x3ea017ca81005d 0x25e444c40fb8b06 0x19265b18a668b07 0x1522341cb631295) (w 0x15fc58245498afe 0x174629d85d08aff 0x6ea184c30911f5 0x14e42a441bb81ae))))))))) (q (q (q (q (q (q (q (q (w 0x1cf625e86fc8a93 0x1c523b0c4a90bdd 0x2a923b9c70b0ac2 0x12a43e7c2c70586) (w 0x195a406cae91003 0x9a443d4811907e 0x10414986aa84d3 0x1e9433a426984d2)) (q (w 0x20fe15f873c9063 0x17ba134c2690f62 0x1ec420a87f1101a 0x1672134c34d04d2) (w 0x276c18f80030eda 0xa2a406c9c9134a 0x12dc021488787de 0x15b2241c80f0906))) (q (q (w 0x11cc238874d0042 0x1d364d38284896f 0x106020824d0f61 0x15dc2098a7d0019) (w 0x22263d88b048827 0x1bb2247cae3091d 0x622bdc6e90af6 0x61400c4893934e)) (q (w 0x22de4868482914f 0xa2a2a5c54b0905 0x19433648b99552 0x61445c48fb821e) (w 0x152c45cc5ef14fe 0x294c11382cd147a 0xb4433680710032 0xd1c15f88fb0c1a)))) (q (q (q (w 0x22e247dc483021e 0xb44529854b116e 0x8443948b98906 0x13b455484bf1217) (w 0xe041458a610af2 0x12fe45b8483021e 0x255415c88210999 0x1c64241853b13a2)) (q (w 0x15642bc84ed1236 0x28ac54281af0ad2 0x43c1c084bf0302 0xd1c45c801911f6) (w 0x1604241854b116e 0xd3c1ec44bf85a2 0x1d6c39d87ab0202 0x12fc0ba8abb11be))) (q (q (w 0x15bc241810f068e 0xafc2c086e9022a 0x1604169864a821f 0x81c51e410f821e) (w 0x22e4087804287b3 0x120c16682bf0452 0x5ba087c7010087 0x18aa0b7c0db01b2)) (q (w 0x6fc2d3875f053e 0x23bc15682dd07ca 0x10c0758041068e 0xd3c21686a88453) (w 0x19ac319865915f6 0x8a2241c6610cc6 0x64241878d15c6 0x8a60218283088e))))) (q (q (q (q (w 0x120e37a863d0de5 0x111c5b2842d1161 0x244225fc6630c66 0x64c32644cd906a) (w 0x13362668a308a97 0x18f622e8a190825 0x193631280c90d8d 0x1aa606a891f07e9)) (q (w 0x64c120c2411369 0x187414f86ec916f 0x12c44e187d89173 0x12c458248fb960a) (w 0x5060a084ce9237 0x130c0d9880511b5 0x15dc46348058312 0x5042238270918f))) (q (q (w 0x236e20289ea84e3 0x55c20a894116e6 0xc4426689c0923f 0x15dc43488c70826) (w 0x9345fc8913088e 0xc6c48783f4918f 0x15dc34f83110a1a 0x2c12487cbf908ae)) (q (w 0x10145ab89258a66 0x1cfc5c1875e925b 0x24be49686710e62 0x18ac3118b1d0c59) (w 0xb2432749318c4a 0x24c4496873f085a 0x243c182879d0626 0x111c2bb880f123e)))) (q (q (q (w 0x94412680dd17f2 0x9c40a08913118e 0xbcc17783d68283 0x374489814105fe) (w 0xfd20a0c251049a 0x124a138c5110a9e 0x1254138c27107ba 0x94412680dd0aee)) (q (w 0xbbc1f4840685df 0xb1c32941418282 0xc44028bf905df 0x26820a0c5770282) (w 0x87217fc4c30366 0x7a42d586010f5a 0x214437a86f70b1a 0x14cc148828f052a))) (q (q (w 0x7e40aa827f04ee 0x7741198071161e 0x9c43ec41558192 0x554119844704fe) (w 0x1254128824d0192 0x5562bb849d0302 0x18e402dc05b0129 0xe641d085c90bf6)) (q (w 0x6e43d485c70d9e 0x1b140fb81f9040e 0x55436281c30d8e 0x12740c0824d088e) (w 0x16c2f840958aee 0xe143d686130732 0x1ea4315834f0b92 0x7dc0fc82070372)))))) (q (q (q (q (q (w 0x254312862300e2 0xa400f89db0006 0x6045fc818f0ca6 0x642bb8325093a) (w 0x111c0a081950062 0x7c16284be803f 0xc424e818f0ca6 0x15dc0a08195064a)) (q (w 0xb1c0bf401f97f2 0xfa424a849d035e 0x2fe42bb801f0a2e 0x16e448873a803f) (w 0x46204ac1070ce5 0x1f6420f842d05ae 0x9a417084b1175a 0xa1c0bf83b5088e))) (q (q (w 0xfa424a849d035e 0x204a0a0c3eb0aee 0x5fc3f881410c7a 0xfa424a849d035e) (w 0x2fe422385770a2e 0x2ac43744141803e 0x194a0aac73b0eb6 0x94c24e818d142a)) (q (w 0x15dc1df83e9139a 0x50400f8bf908ae 0xa0458c890e832b 0x15dc26e84db151e) (w 0x8a20e1c17317f2 0x1fcc3ea81e98062 0x70c16b81e503d6 0x12720e1c5770a3e)))) (q (q (q (w 0x70c329818d110e 0x7c5fc89130aee 0x70e0ca85110282 0x24bc09282e3099d) (w 0x76c17f80191262 0x27aa10ec80f0f62 0x8a636e86e90b0a 0x27e413d82970e7d)) (q (w 0xaa42b987c30aca 0x20c04c81250452 0x1fcc53583730372 0x6cc549874b126a) (w 0x87443181cb036a 0x194c0d981b501e6 0x125c28f8ba70466 0x2a3a0e5c49d0626))) (q (q (w 0xc4428f81cb02e6 0x12741f18ba71292 0x2fe448984470aee 0x2a4052800b000a) (w 0x50400f81c3135e 0x8720e5c1950a22 0xc40ea83130f52 0x6bc0d58189092a)) (q (w 0x2eba0eac57702e6 0x20c04f8483011a 0xf8c16888490506 0x243c18282d70f3a) (w 0x75432981991432 0x15dc28f81cb101e 0x14445fc8913088e 0x2940058005174e))))) (q (q (q (q (w 0x6540e189af0152 0x1ba200fc141003e 0x20e2054c73b01ee 0x3de2bb8413038e) (w 0x5065c28a570185 0x2a20cacbfd0c11 0x6144a24199873e 0x72e41981128387)) (q (w 0x7561df82510a2d 0x145a089c0450225 0x20a10ec28107d6 0x1b1a138c0050016) (w 0x2fec58242778b8e 0x2d2410982a68503 0x2f7c5db8bbb0bc6 0xd1c3d880eb160a))) (q (q (w 0xb7c5f7428f8086 0x8941038adf160a 0x15dc1478019075e 0x5cc02183470f62) (w 0xc406b8adc851f 0x12dc00f828e852b 0xa3e14a844709f2 0x101c153c3dd0b75)) (q (w 0x7bc329428f851e 0x23ba162c7f110e6 0x7fc10e878d15c6 0x79414181e9013e) (w 0x111c2bb82d703d6 0x1ba210ec0430f62 0x86c2a242e1940e 0xa3c10e85ca868f)))) (q (q (q (w 0x87622384f9096e 0x1cfa147c3eb0d25 0x203c1b14373927e 0x1ec400f83628743) (w 0x874599851f101e 0x97612e8702843b 0x1af21b1c8110ce1 0x2d9c37f40ff81fe)) (q (w 0x1ed43e843d78da2 0x1c6c30243e9901e 0x131c1a5893f0cc6 0x104c5378a1b0ad2) (w 0x107e2bb80311432 0x24fc249ca230f15 0x107c5b284bf0332 0x2ccc1f4880f0f6a))) (q (q (w 0x107e223801f043a 0xfec2c2814d01e1 0x1e3c09585670bfa 0x1ba4514863b073e) (w 0x50420f86590dbe 0x2ccc1f4828f1226 0x107c3768447003e 0x203c130414d85a6)) (q (w 0x6642b28492851f 0x2d9425f880f0742 0xdcc3764199851e 0x159442d873e851f) (w 0x1ed41308b0515f2 0x24fc39d4261901e 0x203c3da82610dd2 0xfa64bf8b0484c3))))))) (q (q (q (q (q (q (w 0x27e4582441f8f6a 0xdcc3da841f0526 0x203c3da826101fe 0x7c0a68b330a32) (w 0x1c8c456873a829b 0x22e42c287c484c3 0x98449f86e90dae 0x27aa130c043101e)) (q (w 0x98439487550ef2 0xdf2130c043099e 0x2eec298839f0ef2 0x203c267826117be) (w 0x170c55c42618086 0xffc1cf84f511ea 0x18c4188832911d6 0x1d3c39f87030ec6))) (q (q (w 0x1c8434e87310e3e 0x104c14a84cf04c2 0x203c52084d109b6 0x9860218577088e) (w 0xd6420981c302d9 0x13642638b6b03ca 0x27ec130830113ce 0x87400f8913029a)) (q (w 0x15dc22384f9096e 0x278c15382c4829b 0x115c10e814d080e 0x53622384f9096e) (w 0x147c20383dd0aa9 0x1afc13d861e8387 0x1ab425f82dd043b 0x111c2bb84cd0062)))) (q (q (q (w 0x227c3da85130466 0xa0c5b1801f0386 0x9860a682bf0592 0x1bca10ecb350439) (w 0x2cd437e86f50d02 0x2d8c22386ad097e 0x3c401b8152854f 0x30c13082a701e6)) (q (w 0x227c15f87b50592 0x5340ea801f1226 0x1cba130c3eb0386 0x53401884cd04d2) (w 0x9842868577088e 0x187a153c14d057e 0xb7435f87030b12 0xafc14186ad16c6))) (q (q (w 0xc060e18519029a 0x1bec3818a1d0c3d 0x26c443d828086e7 0xa063568b6306e6) (w 0x1ed415382c90601 0x9840e1814d003e 0xfac130850d050e 0xa9e2bb8b1484c3)) (q (w 0x8940d881530145 0x15dc52f82c9057e 0xc0c2f543018062 0x179434586870cf2) (w 0x21fc0e181d5088e 0x1cc0a94303829a 0xb2415f82010146 0x73418081ab035a))))) (q (q (q (q (w 0xc406a84cd0606 0x98448984470aee 0x87425f40a3829a 0xafc35682330592) (w 0x70c10ec7b50a2e 0x98443f80a3003e 0x21fc10e40a3829a 0x7c0e1814d04c2)) (q (w 0xc060ab8b04843b 0x50419e86a9064d 0x28c1fa821d0592 0x7c48982610a22) (w 0x2632051c14d088e 0x7fc10081ad00e6 0x6c4112898c843b 0x8740c3830284c3))) (q (q (w 0xafc1f2826103fe 0x132448982c90282 0x14442b485770562 0x53405183dd0a2e) (w 0x1ab459a83728283 0x504018421d897e 0x7c16482bf043a 0xf740a6887f0386)) (q (w 0x27ac3b1401f8146 0x15f449240a38e62 0x172c4b782690283 0xbbc1638413153a) (w 0x12dc0a681c3003e 0x1f3c00fc44709f2 0x70e3d18b04829b 0x1b9207bc45d01ed)))) (q (q (q (w 0x191a10ec6bd0a72 0xb4455242618672 0x7bc43942ef803e 0x70c3ec843e83df) (w 0xb5c141809f0906 0xbbc22387b116c6 0x7c55281ef029a 0x7ac07b409f88ae)) (q (w 0x2a942238031013e 0x664235409f803e 0x136c2b685190742 0x7bc22385ef05ae) (w 0x1f6449f40f788ae 0x201a0ccc7230dba 0x12c45d68533109e 0x1b3a0e1c7b1088a))) (q (q (w 0xc0e36386bd1562 0x19c219cc0190386 0x202432d87e10afe 0x15fc4f586fe8827) (w 0xa3e5b1828f080a 0xee220fcb0b0da9 0xa3c3f7841f080a 0x1d1a147c7b116c6)) (q (w 0x186c21fc6310a66 0x11743d8828f0c3e 0x133c0cc86ad01ee 0x7bc209844716c6) (w 0xbbc04f801f154a 0x28f204fc457029a 0x1abc07540f783d6 0x64558875b073e)))))) (q (q (q (q (q (w 0xa3e26785ef01ee 0xb5c1a58aed0c8d 0x7a2235c45d102a 0x11ac2f780f705ae) (w 0x620f4c5770a62 0x17bc3af80f71562 0xd2c576864e88d7 0x7a4235881505ae)) (q (w 0x8a422b81ef0aee 0x111c22b81ef099e 0x644d8815483d3 0xa7c5e187c101ee) (w 0x133c0f486f50e7e 0x620f4c45703de 0x3dc5e2866d0d5e 0x7a432d86711692))) (q (q (w 0x111c22b81ef099e 0x19642108ad481ef 0x22220f4c6610cc6 0x2342114cb6309b6) (w 0x2c143d8845d0f8e 0x2ee45b1822903d6 0x115c50a850b050e 0x14c422e86288453)) (q (w 0x189430e8631051e 0x8a407b86150c46 0x3de22b844703de 0x196c336821b0be9) (w 0x35c4ab8a1483df 0x534177809f01ee 0x27e00f8457154a 0x2ee41468beb03fd)))) (q (q (q (w 0xbd42bb818510a6 0x3de04f8225003e 0x53611285771475 0x105a114c823064d) (w 0x111c11483f5109a 0xdf45348b048453 0x4741bf839916c6 0x3bc05983fb0f0e)) (q (w 0x8a401b8147017a 0x2ce3da8225029a 0x27e44bf8b0b0f85 0x3442098b05023b) (w 0x1ed428585250166 0x1314439856d05b2 0x15dc0ff81cf0982 0x2d8c0b9846d08ae))) (q (q (w 0x5b41df80f708ba 0x33c00f82f5029a 0x1f0a059c09f044a 0x25fc4fc87b51052) (w 0xa360688ba48453 0xb62114c2290741 0x1522114c229051a 0x19a4338866d0942)) (q (w 0x5cc11486570cb6 0x60417a814d02da 0x2cc0d78ae9035a 0x33c07b801f08ba) (w 0x1902059c09f044a 0x30043d5842d073e 0xfd41fd837d17c2 0x1fac1ae8305064e))))) (q (q (q (q (w 0x14541418a9f0ad2 0x73c3df82c90f2e 0x11745b184470166 0xbd40a6816d077e) (w 0x27c11280cf003e 0x33e3c380ee8167 0x3be32d8363164d 0x21cc455887d11a5)) (q (w 0x86c07780f78a3e 0x115c32d85f50cda 0x7c04f846d05ea 0x115c07b40ef93da) (w 0x27c00f846d05ea 0x86c5bb82dc81ef 0xf5c59a422985be 0x1112114cb630452))) (q (q (w 0x1943c783850836 0x1bd437987030bfe 0x11743da8b630452 0xa3e5b183e88453) (w 0x7c22380f70451 0x3be05980ef13da 0x11042c580f70ef1 0x8a600f845d16c6)) (q (w 0x111c11480f70e39 0x223a114c21b16c6 0xbd43ae82850366 0x188439f42df830a) (w 0x17c2177c7370c4a 0xd7630886090c42 0x8a433883470f79 0x11745b182ef06ba)))) (q (q (q (w 0xa3a114c9ed003e 0x1dec2b342ef97de 0x286c4f682290ec6 0xe2c3764229888e) (w 0x2d1416f82ef0452 0x111c50d80ef052a 0x2cc00f845d013e 0x1cb42cf86228167)) (q (w 0x117407b828081df 0xc42678019003e 0x21ec2bf42298166 0x18b43b18bdf053e) (w 0x15b426888ce8503 0xa04109874d0a16 0x115c22380ef00e2 0x7c22e80eb099e))) (q (q (w 0x2cc00c82290062 0x188433840ef81ee 0x3bc334866d0c2a 0xc400f845d01ee) (w 0x2cc00c822901d6 0x2cc49385ee8167 0x19b2077c09f003e 0x640758b4102aa)) (q (w 0x126c0d98a5f0d46 0x133c07783ef1772 0x27c2bb8295031a 0x3be00f80b30bde) (w 0x1fda0aac3030cad 0xce4254849b07c6 0x17bc5b1809f0aee 0x115405981f101de)))))))) (q (q (q (q (q (q (w 0x17bc22a81e9003e 0x7a622380b3003e 0x1cb4114c9d30c45 0x185446c87468503) (w 0x1c408b429593a6 0xa543368b9b0672 0xa040f481ab035a 0x7c43d88b63013e)) (q (w 0x3bc267815508aa 0x45e22380b3003e 0x111c08b88e90de9 0xfec47041178166) (w 0xe7c49f878b0fde 0x196c37a86ff0dae 0x15620f4c4cf16c6 0x12a4140c44d07c6))) (q (q (w 0x2d8c299841e852b 0xb7e3d88b63160a 0xb7e16f87b1087d 0x1b5430d88db0da1) (w 0x104c26781e905be 0x45c00c82950332 0x17bc5b1809f088e 0x45e077801f0166)) (q (w 0x17ea0f4cb630331 0x80c10382250d72 0x2eb216fc06100ca 0x246c49f886d140e) (w 0xb84373430396c6 0x7a416f83030dbe 0x1ec45b181210f62 0x7a63f7828e8243)))) (q (q (q (w 0xa340ae41218242 0x49c01b8a5f1342 0x27b4141828f844a 0xc40c482950242) (w 0xbd42238577022e 0x7c05985ef013e 0xa3c267411781de 0x6242bb89ed0506)) (q (w 0xa3e4f587aa8243 0x15d414783b90d05 0xa3424483f507f6 0x5740db8269077e) (w 0x111c0938037054e 0x48408b80ef16c6 0xbd452f89a1161a 0x2cc2f7809f0312))) (q (q (w 0xf52093c577003e 0x286c38041b782a6 0x299408f80f2851b 0xd40db828d07f6) (w 0x2c34093808304e2 0x15dc52f89a10406 0x17bc0908189088e 0x7c17a809f0166)) (q (w 0x3cc08f8152806b 0x126c1f783e301ea 0xd40d981b1044a 0x17bc04f81890aee) (w 0x288a01ac01f0166 0x2d8c25f8a210d62 0x111c50d828d0592 0x2cc2f78121022e))))) (q (q (q (q (w 0xd400f82f5013e 0x4642e484b0823f 0x9a458287d9175a 0x89415382c9097e) (w 0x62408b8b63088e 0xbd404f80b30bde 0x47c0778035003e 0x2cc2f7809f052a)) (q (w 0xa6c37e4035803e 0x236418041178dea 0x47e13b82130eae 0x48632b8a470c29) (w 0x111c1cf8213023e 0x47e267811716c6 0x19b43168b0b0da1 0x2cc5b18117023e))) (q (q (w 0x3bc01a80310032 0x1cb443886228167 0x2cc33086c50de6 0xc40778b63088e) (w 0x1b12059c0350032 0x1c409041178452 0x27d42678213022e 0x1c43964117888e)) (q (w 0x2cc08b811f8cda 0x111c01a80310032 0x217c590403581de 0x2ce0b985770bde) (w 0x604582848515f1 0xfd418883131046 0xdfc28485250f0e 0x1314586805f0ada)))) (q (q (q (w 0xbd422b81d10982 0x300c0b9846d08aa 0x203c2238a6f0666 0x2cc22e80f70f6a) (w 0x27c0188223057e 0x17e01a8043003e 0x14541a483eb0679 0x15a418880c30f0e)) (q (w 0x94c3e3889b09b2 0x6b40c382710106 0x17c0ff8201035e 0x300c19982bf0166) (w 0x15dc0188a6f0446 0x7c23682f5088e 0x17e01a8043013e 0x2c144f589071445))) (q (q (w 0x15945114083873e 0x66458289eb11fe 0x111c17181250152 0x3dc3da880f00be) (w 0xafc111804308ba 0x30e04f8035003e 0x2a40cc80710105 0x17c2238b65097e)) (q (w 0xd402187b5101e 0x7c22e80f705a6 0xafc06180350032 0xafc01a4083806a) (w 0x2ce11180b28153 0x2ca440781c30331 0x6416984bf02aa 0x20c2f780a90166)))))) (q (q (q (q (q (w 0x27c00f8455088e 0x7e02f80350086 0xa1a01ac24515a1 0x1ccc26f405f87d6) (w 0x7a041c01f04ca 0x994569409f859a 0x2ce29380a9803e 0xfac07940c3803e)) (q (w 0x1d9400f40ef87ba 0x3cc13580ee81e7 0x23e061808f003e 0x27c04781530151) (w 0x2ca047c01f0a4e 0x2a604f801f02a6 0x5c40e8826911f5 0x3bc04680330402))) (q (q (w 0x9ac1ee83eb077e 0x15dc13280830a2a 0xa0c5b1801f088e 0x2a40478031013e) (w 0x23600f8527106e 0x2c145b182dd0fdd 0x2d8c08e86ad16c6 0x27c141801f0586)) (q (w 0xb54041808d097e 0x91402f4083803e 0x145202fc083003e 0x20c122805f0a4e) (w 0x26943fe405f803e 0x66a041c1810306 0xafc164873d03ae 0x7cc134824d0d56)))) (q (q (q (w 0x21cc046c4150f62 0x1554046408f83e6 0x68a046c08f0ad2 0x812047c5ef0a1e) (w 0xc842d8409f88f6 0x27c0e687bf00fe 0x91c00f82510ee6 0x2a60f987b104d2)) (q (w 0x169c20a8293107d 0x1aac119857304f2 0x7cc13487b1049a 0x6427580a88167) (w 0x23c05981810106 0x934355808d0042 0x20e3d881f304d2 0x1564a080550829))) (q (q (w 0x2365b9842f0105 0xa4420a841102ad 0x1cf40ec89b10526 0x7cc134824d0d56) (w 0x1ec2041c0830f62 0x13ac00c408f857e 0x23c0ec8083011a 0x91c00f85791282)) (q (w 0x7e0f987b104d2 0x20e35e855f0da5 0x23639a85650dc5 0x6457c845513a9) (w 0x294c59889e313f2 0x1ec42b9808f8086 0x2cfc59840a983e6 0x2ce0ba8961095e))))) (q (q (q (q (w 0x23444a80a905b1 0x1ec4059851f106e 0xfec2b540a983e6 0x30e168897f0aaa) (w 0x109c2b286430152 0x147c41b808d112a 0x147c06140a983e6 0x23c16c40c383e6)) (q (w 0x2cc054863b0186 0x22543d884270ae6 0x7cc28f8837011a 0x2ba41a185a6811f) (w 0x1bca047c1f3011e 0x1ba2054c6ff073e 0x115c04740b3873e 0x17c0f9408f83e6))) (q (q (w 0x1a344aa85548187 0x1ec426c851f106e 0x23e04781f310e6 0x74447340ef8d76) (w 0x1c0088ba081e7 0x8944ff4011801a 0xcc4b940f78442 0x52c52e411780ee)) (q (w 0x47602f824f077e 0x2572090c5550ce1 0x2bec31d412781ae 0x52e57186df01fa) (w 0x1cba0a9c73d0c91 0x14f436341558086 0x5ce0c6808482af 0x5d633887f91249)))) (q (q (q (w 0x1f4c1ca80490675 0x17c51641878f3e 0xcc427b4199800a 0x93c05387dc8337) (w 0x2b622e80ac835b 0x17c1dd840b07e5 0x29342ce8948836f 0x138422e805f0636)) (q (w 0x7362708a108387 0x13940ebc05f0af1 0x262c526831083b3 0x91e27383228453) (w 0x27b20f3c91903cd 0x18c336426b8086 0x1040f942778c1a 0x259a0aac1550083))) (q (w 0x65c0018bb90b06 0x8c40f428d91ca 0xe0422380b4851f 0xa1c4798bb28523) (w 0x36c430840d0516 0x36c4b3428786d2 0xa1e14682868527 0xa1e14389650525))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,8412553066109837049979),(10,657604719695413264),(12,1425454),(15,1917051),(16,16309264590),(18,1094477526070321287),(19,8523368653385798639754),(21,1094484123408851079),(23,8486502194534202065096),(24,14966702233),(26,1094501715326443695),(32,15704973435),(33,1581239),(37,9150621010532305518720),(41,1026919682966642856),(42,74962034446311996887785504),(45,1053955572166950943),(47,1990879),(51,73148498588871348504903814),(64,71939277558301698171453579),(65,1089973376619864118),(66,136901748514982),(67,16241320050),(68,1004403330808021039),(69,127008090218646),(70,15369453691),(71,16711630971),(72,8633913931764177690667),(74,36876185511350615042121759),(78,100059920646177),(79,589322027769149009063056818322),(81,1117005965339328544),(84,113262583226432),(86,1094503917570711699),(89,102260017848378),(90,1094496767792570446),(92,15503966254),(96,9187527997933735002286),(97,1826939),(99,1012654900665982928595003195398),(103,564562320288991114303527608456),(113,297137347494756763937762803746),(117,1004408282301333551),(119,12483256440),(121,589330490176081319124530413707),(123,810745251450986526),(125,8523269560994420498464),(127,9150449853955188408377),(135,100611220176928),(136,126454038577185),(137,102264984453263),(139,435807790716356108556700885127),(140,1116992773615968284),(142,1094503366204514451),(143,113257214238735),(144,134154915086366),(147,8597223191922861334681),(148,136355683680375),(150,1121515066753458342),(153,4538191806897808728081),(156,1094501715594895495),(157,105565598990369),(158,10470162465),(160,8188272695),(161,83572547919905),(165,102265050619931),(166,1004398935513636999),(167,864721918002200606),(169,1117021363334725696),(170,15704973430),(171,837769589873172507),(173,873790146729820294),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(181,122105197422654854925770786),(182,873791246241448070),(183,873798944634888330),(184,873797843311214726),(185,1121523313359118505),(186,136347629576222),(191,1026919682631073959),(195,589329282357251016296477802690),(197,8412557571358731853959),(202,1035927979517992976),(204,1094501167113879699),(205,4722875438561174822960),(206,1035927981128999046),(207,1035927981531652230),(208,73148424621736776397291639),(209,127008090243279),(210,13282196230454150496295),(214,8966158051953823932563),(219,133604958216342),(221,1121522763334795417),(224,10994736881380184383498),(225,1094503917571088522),(226,133049497895026),(229,8781708649255476093074),(230,1094503917571063974),(234,133605830910099),(235,1990894),(236,16309379247),(237,1053944578930204810),(239,8781690634856765464745),(240,62871780292669494613074056),(243,579418808948415062281202778248),(244,1116998273187889216),(247,105562780344350),(249,1982587),(253,1071953480082743435),(254,4908912634534716373528065681391647),(261,134706416476306),(263,127005875363993),(270,1035930181091385402),(276,73450914551760238665105602),(277,810742502202245148),(279,9187573048773214306472),(286,100063545024542),(287,11289920815357093109778),(288,8523413698177427431590),(291,1044962121035997319),(297,837769598330101906),(298,1089973376620331187),(299,15772401710),(300,1090000316333138090),(301,355825057190502431),(302,136352327729185),(304,1035927980323299356),(305,71939277558301698171216011),(307,1121530463339176105),(308,15704932475),(309,12282101793),(312,113259563843727),(315,79172353777679),(317,4353683833214512390169),(320,9187523510829466378409),(321,12886179873),(323,136903090692231),(327,8781650092566124880007),(328,133604555841719),(336,1116994974384054330),(345,1062978719843836079),(346,102262097829915),(348,100615448510576),(349,16241393782),(354,75264598415575463587381416),(370,80273610948675),(375,1117019164311502912),(382,14794739153262386675778),(383,1040455770481967273),(388,122059280818311),(395,1468229558448218118),(403,1035941177416278150),(405,12282405011),(406,891353100413998297987756130342),(407,8596966435060141883457),(413,8523368653385798598790),(415,119311039037584),(422,16242262139),(425,12175328519691929477130),(431,128656552321162),(432,128656686538890),(433,1116998272918429726),(435,62127574745120),(436,118761148833927),(437,10470252679),(438,8781650092016235233422),(441,9150620994037550153784),(445,58639654561377445085495434),(446,70374650413088),(449,7084342435913606955041),(450,43985767317518),(451,43985767284750),(452,43435675926542),(454,78620383592518),(455,936862535504150670),(456,127557845319710),(457,8670969628123867521163),(464,136354878374010),(471,4827792910523117849955081175556268),(472,1022419930287661190),(473,128651048616003),(478,122060086124691),(480,133055135768722),(482,100060994592822),(483,7121217923956435329055),(488,62128312754193),(489,133605831155925),(491,1116998272918880313),(492,127005875363889),(493,133604958249113),(510,864734563459538959),(512,105563317731361),(515,136905506963666),(529,4501415426636164587551),(530,4464621016580431937568),(535,119304595562528),(536,1117025762320244814),(537,73449143448125039587704966),(539,50583440990240),(540,105562780344367),(541,70376865292379),(542,67078129066063),(545,414381198463688735),(548,1094503917638443174),(549,1053892345885933582),(551,136905439731858),(552,70374918848544),(553,62128312811537),(556,194620672491619),(557,194621209395299),(559,1094493470600011923),(560,8929264576999940276363),(561,16242262243),(562,66524816007200),(571,133055806300295),(582,589328375662890811123247399054),(583,837755294678491163),(593,13282196222757367775272),(594,549502380417671210),(597,1071983720074649671),(598,8191286724913870004363),(600,136351656632410),(602,62128581246993),(604,4501523527323087593514),(605,486447588594638895),(606,105561371533376),(615,12886147105),(618,153825742750172195953045889649568328777762),(619,32947139713123221101887532),(623,16711876789),(632,864771402066083873),(637,1819521877275213875),(640,12886433825),(641,1121529913046163639),(643,644071375254192175),(653,117111881121927),(654,1675405039931916340),(656,133055806841033),(657,1121529913046130869),(661,1071978770997993614),(662,1117027414004367540),(671,316949224453934733192304394272),(673,12550856851),(677,1040455772025577647),(685,1597569),(686,62126769299473),(691,66526359715872),(693,50583440990237),(701,136351925149754),(706,1116994972370542650),(707,14351864145614343323654),(708,66528238559257),(711,15089887040847405711394),(712,15052993573043099418649),(713,66498483964537087903039633),(714,3947895998188370518033),(717,3318037),(718,999917877820973194),(720,14499591248083033849922),(721,14315123807345938333762),(722,3187043),(723,16712098008),(726,3186995),(727,136347428249630),(728,70730351734178520023285898),(729,80273610948638),(730,9187573053173408563387),(731,3187015),(732,14647165200672710262850),(734,14942313105852063088706),(735,15052993570294320398402),(736,3252579),(737,576510785384718368),(740,481935193209561117),(742,1035908187906162790),(743,3252585),(744,1035949972367917177),(745,1117025763998843087),(748,80273610948720),(750,508950193299922958),(751,1058448728514674830),(752,7084031653450363699214),(754,1116972981198831736),(756,936862535503716487),(758,544971292731129894),(759,15705358563),(761,128103306305670),(763,16040878255),(764,1094503917571096746),(768,62127709175822),(771,11275575354),(775,4766930814040091064588401508540555),(779,8633724777281293246507),(780,102266796662930),(787,7158178969948368552070),(791,7084373966059203543104),(794,74962366992199753001402566),(795,116009685147786),(799,409872651033993247),(806,819738701105192983),(809,1026919683100868776),(810,914297800673083418),(823,1925327),(826,1071971074416189575),(828,819735405792378934),(830,837749804301860922),(831,864771402066083904),(836,873798942822842502),(840,71939720343210412343918790),(843,15503966415),(844,70376932401207),(845,12483256432),(847,134156123865292),(849,133603213631654),(854,1116998272919207993),(855,4464621016580431929376),(856,576510785451450397),(857,1058448728716075162),(858,12953255969),(859,481935193277063238),(885,66496823744058005491163275),(902,113262583201825),(919,12885901430),(924,927843781712404495),(931,8188248129),(944,1121524965713928361),(947,121504625524768),(948,43985767317574),(949,62127709175878),(950,8523422702080093708430),(951,1026942225639678146),(952,8781677113610308010119),(953,15705071739),(954,4722659247634904252433),(955,4353895526037841174575),(958,783720353071489158),(959,8670969627573977489550),(960,66496823744058005826723980),(961,1117012018828288152),(962,1035927977369919527),(963,1026940025743884441),(964,481935193277063182),(965,576509136184016927),(968,126453501706321),(969,9664339998),(970,67078129066049),(972,126456722931745),(973,130857723322563),(976,1040456872140914830),(978,8412670175645416308881),(979,100617059246215),(981,10469900381),(983,8412715208892306628743),(984,15704998011),(985,126456051998839),(986,136354878374007),(987,761200153763561526),(988,4169428061659701960721),(989,481917598943272974),(993,102264782938136),(996,16712007833),(997,136905506832562),(998,576511335207272479),(1001,127007553347786),(1002,8781690611216795689130),(1003,14899863727),(1004,1117005969500332110),(1005,589328374592813001318297878667),(1007,16712106137),(1009,8523395679930627276950),(1010,16309330098),(1011,1004398935782244491),(1012,14899765398),(1014,1117025761380720704),(1016,136905506963634),(1017,1094504467595583658),(1018,8781650092566125289614),(1019,136905507012824),(1021,698125018559299658),(1023,1044962120432017583),(1024,1121524415823896763),(1025,1040432130981970062),(1028,12483256350),(1029,16309330130),(1030,4827785482884358052857308278866094),(1031,2031745),(1035,14295900304),(1036,8523183985458433097807),(1037,63225878470682),(1038,1035927975893524519),(1040,94011398602766),(1042,100616455241779),(1043,941322698448797744),(1045,16241401970),(1046,75264598460613655931510954),(1047,8633913975194752696334),(1048,71939498937244980926881927),(1050,1071985919098216587),(1051,16376553667),(1053,544999334170386520),(1054,4722875446807511965743),(1056,78618302996522),(1057,36876591447815424003498039),(1058,508932599234945041),(1059,1058470171138973835),(1060,130853629173902),(1061,932341341543014539),(1066,1076474122610204806),(1067,999917878425231510),(1068,127007486197902),(1070,122059884912775),(1072,115462613680263),(1074,16711876713),(1075,1058470170803527855),(1076,1071985919098577069),(1077,1094477526070509718),(1078,136351656632432),(1079,1094477526070542490),(1081,136905507045596),(1082,106114617442449),(1083,71939277553793147855814795),(1084,133603213631638),(1087,1094498968359362743),(1088,576510785988321309),(1089,1071983718934585510),(1090,1099011915513651410),(1093,133055471313042),(1094,62871485144761566481203340),(1097,95668719190030),(1098,1026942224498704541),(1099,1040453573807628423),(1100,127007687565462),(1101,16309199026),(1102,1071985919098740941),(1103,1099011914909311159),(1104,62129655578703),(1105,12550733936),(1106,554004880936001568),(1107,100616656707630),(1108,842259452384034928),(1111,62128581632032),(1112,113255871938590),(1113,1892559),(1114,133605830910133),(1115,1040455773703299247),(1117,927784408554283055),(1118,50033685176349),(1119,7564079388915934544008),(1120,15772401871),(1121,544997684231815238),(1122,8191327261707488919698),(1124,65289410557456870878118033),(1125,12282380441),(1126,8523413676186657964167),(1127,508966136822898735),(1130,414381199000559647),(1131,127007485812883),(1132,294663884419202946561789394975),(1134,14161469587),(1135,15772475614),(1136,136904701575337),(1137,106114617516192),(1138,1040455772629557383),(1142,3948013091778883608607),(1144,133602944925843),(1145,128108541313191),(1146,576496489988358169),(1147,4722875449006535221295),(1148,126456051982451),(1150,1026926829188128907),(1152,576496489585696785),(1153,1035927980054863896),(1154,4353724365611158724633),(1155,4538308913684407386126),(1156,549489738181656602),(1157,136905507045582),(1158,1121523313292009641),(1160,1058448728514699406),(1161,16309305557),(1162,7084360466806669058079),(1163,13318999627365622546498),(1166,16711876821),(1168,136905574113449),(1169,122059884716167),(1171,127005875314838),(1172,122060286877767),(1173,1089993170111594694),(1177,102264246067216),(1178,1094504467595583690),(1179,999917877821104281),(1180,15369502753),(1181,122055857741895),(1183,70376663769147),(1184,15704481904),(1185,71939646596776408078729384),(1186,12282282119),(1192,1040453574210011271),(1194,1121521666105114818),(1196,119302380855327),(1199,9187519002281566986393),(1200,16712007861),(1201,7674638247921580048399),(1202,133603213631623),(1203,133054799724679),(1204,837755296490463263),(1205,7969754636150751019153),(1207,819754099772031030),(1208,1049465722005545110),(1210,127558852821199),(1211,136905439699145),(1213,8670987650219026014347),(1214,123616834470152191827386402),(1215,105565599522880),(1216,819750800968704143),(1219,1117012018358452376),(1224,569514986882342018429739950214),(1230,869294794916208694),(1231,7637771781922016583734),(1233,98967590600794),(1234,127008761307302),(1235,91812442529806),(1238,873796744135131270),(1240,508942495779250208),(1241,8486502188486216564870),(1242,127005875363990),(1243,71938244391981243870298246),(1244,71939609680754869359984774),(1247,100617260753031),(1251,8523422699330777702594),(1252,8523413689381267292294),(1254,134704335896755),(1255,1053968764628787306),(1256,1876088),(1259,15369625702),(1260,1071984270166843558),(1262,1040453574210429078),(1263,576496489585704977),(1264,35737282281502),(1265,1121529913650462902),(1266,1121521666105172172),(1267,1071985919098724522),(1268,1026919682631098536),(1269,62128313196576),(1270,12886081569),(1274,927847080649941007),(1276,102266796204086),(1277,133605830877331),(1279,98967590600734),(1284,100061799694365),(1285,864790096045736000),(1286,864749957629435968),(1293,13825605713),(1297,136349643128921),(1298,15503966383),(1299,1094498966211584147),(1304,8670987641421523443850),(1305,9150625516330956480680),(1306,1058473471284658342),(1307,129207851794603),(1310,127005875372207),(1314,35737886392352),(1317,599232500440079157037668876488),(1320,614089292400864661346956189867),(1321,15772401839),(1322,133602945179798),(1327,1071953480082833547),(1328,1089973376687440038),(1332,105565599522849),(1334,1035907085977919535),(1335,106114214731921),(1336,4464621008332886638617),(1337,113261912137782),(1338,62129386946608),(1343,1089973376687399081),(1344,14899937475),(1345,12282093703),(1346,136905506996391),(1348,1049465170840576134),(1351,9150657044280012767398),(1352,1695919),(1353,71939794188743396533059756),(1355,932341339932188702),(1356,8191291231260732743815),(1362,124806650757288),(1368,481935191867514911),(1374,8596759261228663439377),(1375,16711819465),(1380,100615447625752),(1382,79168125919262),(1383,12282380435),(1384,127005875388591),(1388,810742502202212376),(1390,100617059377302),(1391,10201727009),(1392,927840490828922958),(1394,292759816852725777),(1396,16712098024),(1397,7516725281),(1400,128655343706227),(1401,8633913994994351669371),(1402,8633913996085943459883),(1404,126456320450662),(1407,136903694106736),(1408,1035926881885814886),(1410,8590934134),(1411,3947868970543292342289),(1412,355825057190371342),(1413,576496490122567705),(1414,873792346222944394),(1416,16711983320),(1419,837770148085809267),(1421,133053390217246),(1426,85772108431393),(1430,3984978655114472939567),(1432,1121529913650503862),(1435,297135835857880420980431011864),(1437,4362469408),(1438,16711991477),(1439,1094503917570941109),(1440,62126769430560),(1441,1121523315707928729),(1444,136354877857822),(1445,98967590600816),(1447,136347495669789),(1448,73450656099160081296490635),(1451,927841584702472224),(1452,33853022344527157685223464),(1454,1117025764200210639),(1457,1572993),(1462,15369650290),(1468,614090199095229369017886130310),(1469,7158160957197448724614),(1470,116561924391024),(1476,133053390708902),(1479,1121524415823896769),(1481,549489186278096925),(1483,1089998115900416169),(1485,1053944574902657067),(1486,128655343706142),(1487,8191286724913870004366),(1488,837749804301860987),(1491,133603750527158),(1492,128655343706224),(1494,1117021362663121002),(1496,1121527714358689959),(1499,1117019163908300858),(1500,124806851911818),(1501,1117019165250478158),(1502,136355684073591),(1503,1116971880411979792),(1506,13825089566),(1507,136347428741232),(1509,126451824091248),(1511,1089997567486255182),(1515,15369666753),(1516,128655746220065),(1517,12885639201),(1519,136354877857904),(1520,70374918914080),(1522,508957340729876511),(1523,70376932302903),(1526,126456051982426),(1531,1053968768856678506),(1533,126456051982448),(1536,13825163345),(1545,73450582469827917707165878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc3d288bf0bd1 0x1e419084470012 0x49402189390066 0x34e13580d30a36) (w 0x9ae0bb817b15e5 0x2182146c21314e9 0x1e0c1e5829381b6 0x91c57c4295850e)) (q (w 0x43a123c49f0942 0xe641fd829501a6 0x3bc123869a81a7 0x34e0698368821f) (w 0x2d8c529883d0031 0x43c021897f0d36 0xb4145410f8082 0xea44998079072a))) (q (q (w 0x1a6c271828f021e 0x7cc02f804101a6 0x146c05a83c0805b 0xb422380db10c2) (w 0x232016c0050702 0x11b423981f3113e 0x34e14881f280f3 0xb45d088f103e5)) (q (w 0x29c43e1410f81a6 0x25fc0778031099e 0x91e00c804301a6 0x84c123882712f5) (w 0x131c00c84d10d36 0x10c4bf8b63108e 0x1041ad84e301a6 0xb42e84247821e)))) (q (q (q (w 0x91c22e828f81de 0x91e069804103e6 0xc43e18a710d35 0x32148c0ef0032) (w 0x80426581ed14aa 0xa4403e8add03a2 0x138c1ad824714d2 0x7cc020897f011a)) (q (w 0x43e0698043021e 0x77c2248a3d065d 0x117459f8011031a 0x234021897f16c6) (w 0x136c26884e303e6 0x174406980410d36 0x30c06980ef005a 0x30c069828e831b))) (q (q (w 0x2e844d68a2683bf 0x77c22e893506b6 0x104271818d0f36 0x43c069802d03e6) (w 0xc03e8990805b 0x34e5c785528083 0x85427b81a503ed 0x86c37e410f8ae2)) (q (w 0x66c087418d8c16 0x1dc20d2c571042a 0x26944e489810052 0x91e1b6831083bf) (w 0x1ed420885390221 0xefc30c411184de 0xa3e28f84070a26 0x17bc26c876710e5))))) (q (q (q (q (w 0x21c1518571051e 0x1d0c4aa83fb0a6e 0x9bc3da85390e22 0x14dc043851f0aaa) (w 0x1552148c26f0f6a 0x21c28f82910222 0x21e13787b50a6e 0x2032088c05f0d2d)) (q (w 0x91a148c9d709ce 0xeec123c31f13ae 0x251214ac05f0346 0x20ac0e241918322) (w 0x6a426a41c583e6 0xf0c27b88f70662 0xea41b384b508a6 0x1642108c7750422))) (q (q (w 0x2d8c58540c7818e 0xe8c40c429b85b6 0x1a24039860f0bfe 0x27c37989b51506) (w 0x13a437c86f10496 0x73c37f81930bbe 0x1fca04fcad10086 0x6cc0298a0b03da)) (q (w 0x1be42248245147a 0x7b656881930086 0xa2c54180f31359 0x2b4427481930de2) (w 0x5e4530424b8086 0x29fc0c988030496 0xa2a125c09f03da 0x74402982430c5e)))) (q (q (q (w 0x10c37c8a7f0496 0x7b4568809f0326 0x27e02186a5147a 0x1bf43798a0d0711) (w 0x1a942a58313013e 0x64c03089a50086 0x10c352809f08c6 0x64c1f3812c83db)) (q (w 0x1a9404f84630a96 0x14c1458a8f0086 0x1be45cb81ed0406 0x27c23184e90326) (w 0x2b4415880430d4a 0x17fa029c0430d4a 0x1f403986f30bba 0xc4c37f80d90cfe))) (q (q (w 0x27c23188cd0a96 0x1a94029880300c2 0x10c35289b50086 0x19fc1278ad080a7) (w 0x1a94029807f00fa 0x7941d741ed8086 0x7fc52f867f004a 0x1a9427481930df2)) (q (w 0x7960218053013e 0x17fc37f8b631579 0x92e18985dc8487 0x1a9410382430ffe) (w 0x17fc0f686f30dfe 0x940ed42438086 0x297c0f2867f02f2 0x27c274824303fe)))))) (q (q (q (q (q (w 0x1a940c9805304e2 0x1bca012c04303da 0x6cc3ff824b063e 0x78c2ff86ff0462) (w 0x64c01282031006 0x9602186a509d2 0x1bca04fc04f10b1 0x1ffc32d831f00ca)) (q (w 0x18410180430366 0x1bca032c4e90326 0x9141bd809f07fa 0x80c0f180651416) (w 0x17fc01280611006 0x1a9427481930de2 0x282a012c0530086 0x1a941108225006a))) (q (q (w 0x28f401280530086 0x2762012c0430d4a 0x36433f403589ce 0x2d72029c04301b6) (w 0x4440e2406589f2 0x139c18f8186813f 0x5e60e681c48223 0x736214842b0b45)) (q (w 0x219a0edc9e30389 0x1b420f1c2f505e2 0x160439d41e58b02 0xafc2c08b9a83db) (w 0x1d84203424396c6 0xaa42bd424595d2 0x8cc121856f048a 0x1864058826504aa)))) (q (q (q (w 0x194c5b18043057e 0x186412a80b11016 0x2d8c02182bf05a2 0x2484552424584ca) (w 0x2c428f84070bde 0xafc168861904aa 0x9945b18043101e 0x92e25281c48163)) (q (w 0x1ba212ac5170389 0x160432542718b02 0xaa62c08b4a854f 0x792080c10103d9) (w 0x8ba158cb630086 0x99e3f8851f04ce 0x9c415481770496 0xb4412282430ade))) (q (q (w 0xac45b182bf059a 0x1f2c0e24243901e 0x8e45c982a6848b 0x15bc15f827105a6) (w 0x7b602181e503da 0x230448581c516c6 0x15a42aa42398486 0x8e423884d912aa)) (q (w 0x71211cc55b0486 0x2d8c11c805f03da 0x2cc441641ed901e 0x206c15681c50372) (w 0x79413882a70202 0xb4c021856f101e 0x642728b63057e 0x88c15441e583da))))) (q (q (q (q (w 0xb440f6801903ca 0x7120f2cb63059a 0xaa40bb82671036 0xb3440780b105a2) (w 0xa9c0808b6303ca 0x9c41588b6305a6 0x2c14058cb63057e 0x2c40168b048203)) (q (w 0x7b642e820483cb 0x1bea0ccc1990389 0x3da102c0eb004a 0x3de1108225122a) (w 0x1a62111c5770fa9 0x1fcc0e242398162 0x92612481c48487 0x14b2125c45d0389))) (q (q (w 0x13e4231426789f2 0xa9e28781c484e3 0xf02154c5090389 0x2c41be42ad89f2) (w 0xb0e0588be08563 0x153216cc51f0389 0x2c42a342db8162 0xb861dd81c485bf)) (q (w 0x712180c3bf0389 0x2c427a43038a1a 0xc8e05884f28643 0x712197c0b108a1) (w 0x9440e2424d849a 0x93e12781c484a3 0x1f3216ec0b105b9 0x13e43f643338162)))) (q (q (q (w 0xcf643f81c48673 0x7121a1c8730389 0x2c43c5434790d6 0xd7627c892a8693) (w 0x7121b6c9130389 0x2c421d437b87b6 0xe2e49a81c486fb 0x14821d1c5b50389)) (q (w 0x18d40e243af89f2 0xeee1e981c48773 0x25da1dfc45f0389 0x2c447a43c189f2) (w 0xf4e28181c48797 0x7121eac7f10389 0x227c0e243db92ca 0xf8e35181c487bb))) (q (q (w 0x7121f4cae90389 0x169c0e243eb916a 0xff629181c487df 0x24fa206cb310389) (w 0x17e40e244138162 0x105e0588880882b 0x68220fc0b11201 0x2c404441a189f2)) (q (w 0x108605886b08113 0x174a21dc4f91779 0x13e45e7443f89f2 0x10c627c84308883) (w 0x2e22222c8850389 0x2a140e2444d89f2 0x115e43c81c488a3 0x712025c0b10095))))))) (q (q (q (q (q (q (w 0x226c0e2445d93f6 0x118e058853e88bf 0x259a235c4f908ed 0x13e4033447789f2) (w 0x11ee27c8b1a80cf 0x2e5a241cb510389 0x13e4094448989f2 0x8601081c48253)) (q (w 0x71209cc1390389 0x2e9c0e244939826 0x127605885c2892f 0x71212cc4f904b1) (w 0x13e452544a590de 0x101e20381c4895f 0x71225bc8370389 0x11240e244bf8fee))) (q (q (w 0x2d605a81c48893 0x113a0f9c4f903e5 0x10cc0e2444f89f2 0x130e27c888a8867) (w 0x7f21a6c4f90699 0x13e423041fd89f2 0x131605889de88c3 0x82a263c7e50389)) (q (w 0xac0e2420b89f2 0x8be11781c48057 0x20a162c2c50389 0x17c0e2408389f2) (w 0x47608e81c480bf 0x66a0eac1d50389 0x75c0e2419b8162 0xa3e14781c483af)))) (q (q (q (w 0x7120e1c1c30389 0x8a40e240ad815a 0x13260588be68453 0x7120ecc1d90389) (w 0x6dc0e24295852a 0x8460588210836f 0x23da0d6c1ad0389 0x13e415d44cb8162)) (q (w 0x242c0e240b18162 0xaee21d805e838b 0x196c36b88ed0df9 0x2d0c0dd44cd8dea) (w 0x135647c81008377 0x3226dc4c90b99 0x402112c2250442 0x38c19144dd8252))) (q (q (w 0x14d408040e38642 0x13ce21382c28647 0x4ac32b44f587f6 0x20e04184dc89ef) (w 0xb0a27cc305130d 0x18e41fd8a0909ee 0x1afa284c2c90a07 0x13dc31c809d05a6)) (q (w 0xb8e09282e2813b 0x1b1a27bc8f90161 0x4443da450b8826 0x2400784f08a1b) (w 0x33e00980ce8a1f 0x27fa00ac1350029 0x2024080413591c6 0x3c4e389b88a23))))) (q (q (q (q (w 0x14dc05845138006 0xfc228bc09d0a2b 0xd16049888d068a 0x4ac31d855f0471) (w 0x146e15f8043013a 0xafc28d847b0201 0xa0c021809d0a6e 0x1b0c4aa812888f7)) (q (w 0x146e0f981010d96 0x27416984c50d7d 0x111c5ab44c58d42 0x23e228fc09d07f6) (w 0x9c408085350522 0x7cc28d830b06aa 0x1b3c57a84b88523 0xdfc36684d109b2))) (q (q (w 0xf1436282910fa6 0x13142fd805d0732 0x140c21a851f03e6 0xfec158851b0d42) (w 0xa4628182c9013a 0x1b142fd807b0ed9 0xac4368839f0752 0x2741fd841311f2)) (q (w 0xa4428d830b0d96 0x1ee36385090d7a 0x250a075c0eb0049 0x11bc0bb846d09c2) (w 0x60c2f687508523 0x8cc00c8b010746 0x131c15986cb0522 0x11b40f9808d00f2)))) (q (q (q (w 0x282c238830f061a 0x1e60bd817d02ee 0xfec213856b0c89 0x11bc25f83430c0e) (w 0x5ec0bb8a0b08e2 0x1d142b1817d069a 0x4fc232408d80f2 0x1d142b186070c8a)) (q (w 0xf7450587510d96 0xd340be808d04d6 0x5ec236807908e6 0x236397807982ee) (w 0x109c39a88d50ccd 0x1b8c23884730ada 0x11da09fcb6d076a 0x14bc4e8417781b6))) (q (q (w 0x1e609f80790202 0x4fe365853313a1 0x1c9c49c842f1621 0x14d43a8874312ea) (w 0x11cc23683dd0a5e 0x4fc3a4807908de 0xc3c5eb4079811a 0x1d4278407980f2)) (q (w 0xc8c1f7408d93da 0x19c4334802d07c2 0x1a5c01184470ba2 0x14bc090413f888e) (w 0x196c01687468243 0xb841e781210086 0x13ac131412187c2 0x7bc10987a50032)))))) (q (q (q (q (q (w 0x5ee03c865b0cda 0x4440bec3ef0095 0x1e41b484470f4a 0x12fc357867083df) (w 0x44440183410032 0xab40f7879302fa 0xd5c02780490622 0x10c26784470cb6)) (q (w 0x16cc090866d01ae 0xbcc05583e106d2 0xa6410841ef80f2 0xe5c271866b029e) (w 0x197433285f5027e 0x133c564865b0ca2 0x4840bd866d01ae 0x12b400c82f30086))) (q (q (w 0xda42d9844703de 0x4fe1f680ab07c2 0x53e03a87a5071d 0x16cc09081ef027e) (w 0xbcc1f0836907da 0x1a7a090c0790156 0x138c1e7813f879a 0xe3c1cb87a50756)) (q (w 0x5ee03c844705e6 0x14d4298822f0bc9 0xcec0b885cd0202 0x5ec03a816d02de) (w 0xda401680ab05e6 0x7fa0b8c07907c2 0x5740b6816f0462 0xbcc275807d0c6e)))) (q (q (q (w 0xf841b480430156 0x111c1b4817c82db 0x17fc58386fc82f7 0x2bfc5ef417d8dae) (w 0x127c53a41ef8202 0x6045cd803503ff 0x10541cc81f703ea 0x18405a817b0222)) (q (w 0x10e41f083690efa 0x10c1c0816d0032 0xd7422382f302e2 0x205c0b6c3e1088e) (w 0x155421d417b82e2 0xbcc080817b0222 0xf3c17083e1005a 0x2732088c44702da))) (q (q (w 0x15644798285010a 0xa7c3088555157e 0x291442c841f0be2 0x35c1f081210286) (w 0x2d20a1c0430872 0x4040b6c6d70a6a 0x1bec37e8845037e 0x640a186ff0bfe)) (q (w 0x21641cb8b9f09c6 0xe040b88111071e 0x111c090802d0086 0x50e19180b48223) (w 0x5c602186fb02fa 0x5ee30284230bf9 0x107c0a1c6090286 0x138c00c843902e2))))) (q (q (q (q (w 0xed41c084eb09ce 0x5c61a5802d0086 0xd2c01683810285 0x2d4042843a8287) (w 0xed420f814282fb 0x18fc0b64143888e 0x50c37d86f50202 0xb402183b50702)) (q (w 0xd720a1c34b088e 0x18fc36b80b5102e 0xd2c1da83810dea 0x111c0b883950086) (w 0x5b608883e10242 0x11d423088830529 0x113c5df81008423 0x604572817b016a))) (q (q (w 0x50c19d816d0422 0xb41da82f30702 0x4440b883950696 0x2ac09083e106d2) (w 0x21241184143888e 0x26dc02782011096 0xf841b4817105e6 0x10c0a180190156)) (q (w 0x50e09084470222 0xbcc0a180490d11 0x4441f083690156 0x1cdc21186e48287) (w 0x844080853502fa 0xb41da82f30702 0x5b617083e1088e 0x5c647985570095)))) (q (q (q (w 0x5b40b88555087d 0xf3c1f08369088e 0x1e941d682e104e2 0x111c09082f3072a) (w 0xd6c0a180750696 0x4fa090c0790222 0x4fe223835d0416 0x15542ac83030181)) (q (w 0x4fc17083110096 0x1e41b4844705e6 0xd6c09084eb09ce 0x4441f080ab06ae) (w 0xbcc1f083690d12 0x1e40a740c18156 0x4860a386ea8223 0x19a2060c3ed0181))) (q (q (w 0x30432b813f8992 0x91a0a1c66f003e 0x11d431b80271106 0x139c1f683e1030e) (w 0x16ba013c44705e6 0x91c1a081010ab2 0xb842738475088e 0x7fc24d414f85e6)) (q (w 0x2a5c00c8acd1126 0x1e94336814f00c2 0x195c00f80ab05c2 0x61c1cc866f0182) (w 0x50c27383ed07c2 0x53e03c844705e6 0x10fc26f87db0e5d 0x1e413884e7003e)))))))) (q (q (q (q (q (q (q (w 0xa40d789c9152e 0x8f44d284950b3a 0x50c273814f04e2 0xf8422380c10156) (w 0x1af20a1c66f07da 0x8e40a7c6c70846 0x5c64e4819e82db 0x5c402087df087d)) (q (w 0xe5c1a5816d0052 0x2154348881700ea 0xed42ce802901ba 0x82c0a1801f0182) (w 0xc2c33782710156 0x111c1f083ed06ba 0x10600f81008053 0x9c401489a511f2))) (q (q (w 0x1ed2014c0c10cde 0x5c6080816d87de 0x25d40bdc2a7056d 0xe5c14a804f0682) (w 0xbcc273818708ea 0x5ec4e4404f888e 0x13c001807d008e 0x13c0228876809f)) (q (w 0xf84223817109ce 0xfb4014866f003e 0xfbc258404f8182 0x5c606083e10052) (w 0x85415782750bf5 0x23b20bdca750c2e 0x5ec368875b04ea 0x20bc0c08035093e)))) (q (q (q (w 0x5b4083885900c2 0x108c1a584ad0032 0xfbc150416d888e 0x5b41a5811082f7) (w 0xed40b8817b0846 0x13c17982e1003e 0xfb433781430052 0x1432027c0c107c2)) (q (w 0xbcc027839907de 0x3041f08029088e 0x13e337801f0202 0x2b7a043c0870439) (w 0x19e200ac01501aa 0xffc48b416d89b6 0xd9c1e8819b021e 0x1d043878a6d0f22))) (q (q (w 0x1b042158916821f 0x100c1ff81a50d92 0xf441d487b9096a 0x6540318bfb021e) (w 0x40448187b317da 0x8c06a85b10032 0x304055801502da 0x19bc00f83ed088e)) (q (w 0xb8402780270286 0x46c1b540158052 0x15540a78303056e 0x4041da87b50a72) (w 0xc0c2aa83a0821f 0x108c37287fb056e 0xd7c45f810f0e6e 0x17a454c81e70696))))) (q (q (q (q (w 0x3041da801d0046 0x19bc00f83e1088e 0x1e9402780270286 0xa417082f3002a) (w 0x304055816d00f2 0x13c013866f003e 0x1b9200ac02905c2 0x102c246401d8992)) (q (w 0x9e03c844707ce 0xc42014c07911f9 0x1e43c3404f80f2 0x30603c848c8157) (w 0x1a006c0790019 0x1e44aa400780f2 0x46e03c876e821f 0x22520a1c0790771))) (q (q (w 0x1e43b8414f80f2 0x5c603c87a082db 0x62a0bdc07913c9 0x1e44f4417d80f2) (w 0x62e03c81a0830f 0x20c20cac0790f49 0x1e40bf419b80f2 0x68603c880c82ff)) (q (w 0x420d2c0790589 0x1e4114401180f2 0x77e03c81de83cf 0x8920ffc0790905) (w 0x1e4067420b80f2 0x1e603c8512819f 0x4d2108c05f1449 0x4d60a482cf0596)))) (q (q (q (w 0x1bba0a4c35702f5 0x1c220bdc2bf1676 0x5ec36c42158ac2 0x108c384417b8f76) (w 0x89617582e90cba 0x22e0d180150115 0x19720d1c53700bd 0x8a617482e704b6)) (q (w 0x1a9a117c10f0115 0x157c421423184b6 0x108a131c2eb05da 0x96a135c2eb05d2) (w 0x96e38282e905ce 0x9ae32e856504d5 0x14e417682e70eed 0x230c38f42758e1e))) (q (q (w 0xa460d18578850b 0x8a438284e704e9 0x9d635384470af2 0x1c5c17482e70ed5) (w 0x9d613a82958e0a 0x9d2157c5650e11 0x23c14242b39522 0x13bc0ec83b2850b)) (q (w 0xba4173847f0ed2 0xacc382827505da 0xa1438b870f04c6 0x1c3c17682e70db2) (w 0x177c1d941d98e2e 0x1da40c0806109de 0xb9c23f84850712 0x1c3c13a82ed05d2)))))) (q (q (q (q (q (w 0x76415987050e2e 0x85610a871284c7 0x9d4174838d0bbd 0x6040ec82b30e0a) (w 0x1c3c17382ed090a 0x237a0ecc263042a 0x98e1a681d90186 0x21a417f817f151d)) (q (w 0x13a40e7840d07d6 0xabc36c417f8496 0x85413a826f02fe 0x76608081d904c6) (w 0x14e438784e90521 0x1c120ecc27503b2 0xfec1f742158ed6 0xb240ff823084c7))) (q (q (w 0x36c06c82e50cba 0x76436082e905ce 0x1c1422380b484eb 0x9d613a81d90d82) (w 0x75e1a3849103ad 0x764360827508ad 0x9d413586d884eb 0xc8c387426b8e12)) (q (w 0xd3213ac0c304d6 0x1c14118826b14a6 0x197417482e7005a 0x40413a81d90d82) (w 0x8c6135870f0a6a 0x1f4a112c2250db1 0x130a13ac08b0236 0x9ac04588990a86)))) (q (q (q (w 0x1c140ec86c10462 0xcfa142c2250452 0x9641cb808100ea 0x22c18f844706b6) (w 0x74c11884e104d6 0x1b0406d80d905ca 0x1c1411281f103b2 0x1c5a112c2850452)) (q (w 0x20424f8399051a 0xc7c223897505ca 0x7c402186ef01b2 0x76436088e509ce) (w 0x9ac11282710462 0x4dc109817a8103 0x1b0402186ef0cba 0x5c4030871703b2))) (q (q (w 0x89404082310e26 0x1c5a040c65d04b6 0xb9c18f8137842a 0x12cc138854b05d2) (w 0x1a9c0ec86c104d6 0x25c20bdc2310102 0xe2438242159772 0x744401806100fa)) (q (w 0x76436082e905ce 0x269410a803480fb 0xb9c03e81370326 0x1a9c0ec86c105d2) (w 0x5ec38982310102 0xd40168294806b 0x81201ac1d90d82 0x68c02f86bf0a6a))))) (q (q (q (q (w 0x7cc1ed843280fb 0x9541798b7a8103 0x93408581090762 0x30c2bc410987b6) (w 0x7240be815c8217 0x24440ce413783a6 0xae4145417b8bbe 0x4de2a181d3026e)) (q (w 0x1364260836d009d 0x2062a1808082fb 0x6760dc811f03f1 0xfcc0d1c30102b9) (w 0xc140558b0d0612 0x7cc51b81d48393 0x30446241d98186 0x1e140ce84e3002a))) (q (q (w 0x73c00c80db0046 0x7cc0e481c3060e 0x7640ae831d0186 0x5b2011c71903a6) (w 0x6740fc84e300c2 0x7640ae80230372 0x73c00c87850e32 0x2040e981f30386)) (q (w 0x4dc368402383a6 0x1bfc38c828308ca 0xafc0e287630592 0x1c6401181f302fa) (w 0x20606188c08047 0x4c28740238046 0x4de0a284b48183 0x1fa402781e713b9)))) (q (q (q (w 0x25440d1414580be 0x5f602f87e907e6 0x5e40cb81db0285 0x92c00183250386) (w 0x2a4c0c481868287 0x30020bcc4e114a2 0x62616182b1085a 0x28a0cbc30514a1)) (q (w 0x27ac3ec40a385be 0x3b409280a310da 0x127c0cb8187036a 0x29428c81790892) (w 0x117412a84450492 0x13e41fd830103aa 0xd640e2817d02ba 0x279c26c838b06aa))) (q (q (w 0x1fa41b68145060a 0x50c270824b00be 0x29602f88de8147 0x191a076c08f0201) (w 0x41c07e86e50592 0x1d8a07ec6690e6e 0x4bc16e8451053e 0x19b40f980430dfe)) (q (w 0x1a6a0a2c0d70c5a 0x237c0a2415d87c6 0x51606181f302ba 0xd34134824d1751) (w 0x5740a2845682bb 0x67a0a2c1f30d36 0x7cc0ea824b14a6 0x514061871902b6))))))) (q (q (q (q (q (q (w 0x10540bd819e82bb 0xadc022804d03e6 0x5760a2815d03a6 0xadc086c2c90219) (w 0x57400280030046 0x5e60ca839282bb 0x173c22d84650659 0x8240e085a90b82)) (q (w 0x15cc0fb81f9041a 0x47c0bc827682f7 0x643aa878502f6 0x13414185df082a) (w 0x1bfc15b88a9008a 0x1764011803d057e 0x30c38c830105c2 0xa8c25981450da2))) (q (q (w 0x18340bc811e809b 0x643c2813302f6 0x22a402282830bbe 0xafc15b83d70dfe) (w 0x74c336845f048a 0x1b440618719007a 0x13415184b3028a 0x208415b40458eaa)) (q (w 0x1acc00c8785023e 0x17640408199014e 0x13412a824b008a 0x1160ae814503e6) (w 0x432026c023056d 0x13402280050006 0x1160408940800b 0x92c26c836d00f1)))) (q (q (q (w 0x136270817f0486 0x1bfc164828302f5 0x1e62b082a3057e 0x57c01e86d1023e) (w 0x1e143aa82510e32 0x42c2728019028a 0x1cec38c815f009a 0x141288023028a)) (q (w 0xf60f98941008a 0x28c4153892303d9 0xf5a001c00309ca 0xc4c1fb82790822) (w 0x9fc584862d018a 0x1e437f8351120a 0x19b43c2811f057e 0x1b442b9873b0eaa))) (q (q (w 0x64119872d028a 0x114002803d0006 0x30c4a081f30046 0x25040f9803d0286) (w 0xafc14d86fe8007 0x8e4368100800b 0x18b409c80050da1 0xb0a002c66d01aa)) (q (w 0xafc16484010f56 0xc01183fb0822 0x17c00289510272 0x18b414d866c800b) (w 0xf620886ff0da2 0x19b42e482bd0c95 0x1cec270875b007a 0x4045fd85790e5a))))) (q (q (q (q (w 0x8c001838100be 0x2c9416140238006 0x2f2c080403d8f56 0x1365fd8100808b) (w 0x40203cc24f159d 0xc34d4081978e 0xf5424583e88007 0xc08040a788a2)) (q (w 0x601a8000821b 0xbf208fc0350b71 0xd42de4133806a 0x51601a85be8273) (w 0x161a0aec0350b41 0xd426b417b806a 0x5fe01a859082fb 0x7320cbc035166d))) (q (q (w 0xd4063419d806a 0x1eac2b586fe806b 0xfec16482bf0c96 0x12920cfc3ef018f) (w 0x29c3b141098212 0x1bfc126829f07c6 0x2fec08640a78086 0x4040cf886c821b)) (q (w 0x1320cfc0030086 0x1bfa002c0050056 0x2d4026402b95d6 0xc02f83810116) (w 0x21b412687e2809b 0xc9c1f7810100be 0x17c1fb804d0006 0x13418d81ee809b)))) (q (q (q (w 0x1402f83f70006 0x31c001805f07ee 0xe0405a810c800b 0x1cb2026c09f00be) (w 0x1cba011c04d0046 0xfbc0cf886d0006 0x29c16e40038046 0x35c316866d025e)) (q (w 0x67c37f80050006 0x1613780868007 0x123a011c0431339 0x10c075404d822a) (w 0x27e02f8492810f 0x3ca053c4470341 0x139c12340c789ca 0x3ce1d485fc81d7))) (q (q (w 0x272086c43b0201 0x13ac0b641158472 0x11e40fb407f80fe 0x14c4080412f94ea) (w 0x128c09c85da82db 0x68615d8100833f 0x41421584fd1211 0x5ec09984fb047e)) (q (w 0x165c2cc859b0b5a 0x5c04d83c90176 0x4c407380e5066a 0x162416d827d04be) (w 0x5e20280c904f6 0x1bfc336813105b9 0x78c3b9409b8086 0x111c45840bb9742)))))) (q (q (q (q (q (w 0x3964da80188193 0xb544ff81ab0899 0x10b431981eb0592 0x326064805f0cc6) (w 0x324073c23d0201 0xe42064c0c300be 0x29d421283fb093e 0x19b45e2813193d6)) (q (w 0x39a0d1c4470cc2 0x68c073c65b0086 0x17a0d1c0c300be 0x28f433440e781ce) (w 0x640808535047a 0x39c02f866d0426 0x32606180c90346 0x2c5a073c1b30501))) (q (q (w 0x31c5dc41a38326 0x6ae20b8016818f 0x1b140c982710481 0x111c02f84410a6e) (w 0x71c0f582228367 0x26d407380c6836b 0x6cc45b81b5147a 0x10c436280430326)) (q (w 0x111c02f84410a6e 0xa2c3f3816e818f 0x30c063810081cf 0x22445d8b3a818f) (w 0x5be22081008113 0x111c06380890031 0x31e11c86c48113 0x30c223805f0112)))) (q (q (q (w 0x2c5c1f2812c8113 0x6ce0618100825b 0x2432081c10302f5 0xb545a5417382e6) (w 0x2f2c01e82d702e6 0x37c02f852f0ec6 0xf604489eb0366 0x85c251817d1141)) (q (w 0x5742eb8b3b0432 0xffc3c4849d065e 0xc8206fc39f0806 0x29d20dcc6b702fa) (w 0xc5c0dc81630946 0x6740ae85b70bae 0xe7c20183ff0856 0xcbc0aec0df00de))) (q (q (w 0x2dc0504163873e 0x163c1db8235016f 0x6740bf803502f6 0x1a3c07e832f0856) (w 0x86410b82030326 0x1bc00c8163040e 0x37c030807100d6 0x14bc29a8577073e)) (q (w 0x8cc05040fd8806 0x81c52280e115a2 0xedc3aa81930406 0x1ac00c803502f6) (w 0x674215806100e2 0x40a050c3870806 0x16dc18b80a1020a 0x1412050c403033a))))) (q (q (q (q (w 0xa64568851d0466 0x3860fb8a450032 0x28f400c83cb02d5 0x11643aa80e1040e) (w 0xe143c4801b0832 0x15dc050806f070e 0x3f429785350186 0x2240d9804300fa)) (q (w 0x169409c805f0192 0x10ac09985e7033a 0x1a5401e83ff0806 0x10c03e803d01fa) (w 0x17c06480890366 0x28f400c401b865e 0xa6459d820702d6 0x1f407e8bcb05ba))) (q (q (w 0x17c06481b30086 0xe6c20183ff0272 0x1a5401e80890036 0x10c03e803d01fa) (w 0x17c0d980890192 0xb5c21086388037 0x156425484df12de 0x22406486d1073e)) (q (w 0x6c03d812911f2 0x6e02f81b30a6e 0x233c1ff840302f9 0xf61cf89eb065e) (w 0x12cc01e81b50031 0x64c073403d83ba 0xe1c2558a7480fb 0x1f400c80710426)))) (q (q (q (w 0x3242bb803d04e2 0x14d439b80870e16 0x6cc29b801b0d8e 0xf6044839f00be) (w 0x127c4da828d0031 0x268c26f896107ca 0x21c044839f007a 0x1cdc29b86c702e6)) (q (w 0x14bc00d873f0a6a 0x6c39d805f0366 0x26d4042812c8037 0x2d6201ec05f0326) (w 0x11a423380891142 0x5a40b2816705f2 0x6e00d82fb05ee 0x2b6201ec03d0061))) (q (q (w 0x108430982d505ae 0x22400d8625073e 0xf40b9862d0192 0xc8c314403d8036) (w 0xfd446e844e80fb 0x1e9c3e484111512 0xf403e803101ae 0x6c061844700be)) (q (w 0xf406181a0807b 0x1f606b8031136a 0x1f4312837d0c61 0x6e00d805f007a) (w 0x18e426f82d712dd 0x23e447086c7085a 0x17c094853700f6 0xf600d81b3065e))))))))) (q (q (q (q (q (q (q (q (w 0xf41cf801b0da1 0x30c02f82390112 0x88410f89ec8037 0x53408b8006807b) (w 0xa0c4f684f101ee 0x4d203ec031024a 0x89c01e813d078e 0x21e01980f4807b)) (q (w 0x53a044c43d0055 0x3c1c180a18072 0x27b4039828300ae 0x3da064c0310036) (w 0xa0c4f680c905aa 0xa2064c0310036 0x14bc044402991c6 0x322044c41104ba))) (q (q (w 0x49402f847b0052 0x61a064c0310036 0x8040918037017e 0x1cc09281fb0706) (w 0x38614189ed00ae 0x4ec07c881b0139 0x99416081211196 0x212407080f7017e)) (q (w 0x15dc14189ed00e6 0x324018801b00be 0xa443a813c8193 0xc400d81250192) (w 0x3264b486588053 0x494471803d05c5 0xb5414140318062 0x3c201ec01b0062)))) (q (q (q (w 0x1f406880bd0112 0x1c340148125007a 0x17c06180310506 0x133a014c01b088e) (w 0xa400d80318d6a 0x27fa014ca810037 0xb44537822b0256 0x137a01ec2d30d6a)) (q (w 0xb3401e405f8822 0x5c4013808a807b 0x1f60a0809c804f 0x4f2044c01b11bd) (w 0x40201ec03d05a6 0x1408040c3976e 0x39e052801e81c3 0xc406a808713d9))) (q (q (w 0x24a018c03d024a 0xa0c02e81251506 0x39c080408793da 0x27429985070f32) (w 0x97400d846b010e 0x6404c82070822 0x494019809300ee 0xa0c00480ab00ba)) (q (w 0x133c018803d13da 0xddc2b64033807a 0xc405580330236 0xce01e84cf0012) (w 0x127c04e853305bd 0x3540c784990512 0xc4208825d07f6 0xc0c154803d099e))))) (q (q (q (q (w 0x20ec3cc832507f2 0x9b413382d7000e 0x35414180330a32 0xac208825d07f6) (w 0xf426780310816 0x6c401d40078036 0xab2015c093012e 0xc2c1ba83790f02)) (q (w 0xb5c16a800c8063 0xc405782ac801b 0x97420883ee8063 0xf426785330a6e) (w 0x1adc0448bd88067 0x2f6c38683990626 0xf419b8007064e 0x1de00d83f88077))) (q (q (w 0x1c043c01b0095 0x25e01e84cf0822 0x27404b89270019 0xc418084f10282) (w 0xa0c003812500ee 0x2ac205841104ba 0x1f2018c03d099e 0x97401d803101ae)) (q (w 0xc601e84cf0822 0x40203bc01b126d 0x133c03b809d0066 0xec01e80c10062) (w 0x27406b81b68063 0x1e6408085390a6a 0xeac0ca80ab0116 0xf426789ed0182)))) (q (q (q (w 0x541f840318062 0xce18083f2802b 0xf43cc816d04b9 0x49405081e08077) (w 0x3044f68283099e 0x13c4068803280ef 0x1c00d802100ee 0xce01e84cf0822)) (q (w 0x30414183c1029d 0x145a03bc033007a 0x33c033c06701ae 0x1dc01783050072) (w 0xa0c003801b0066 0x494267841113da 0x6c033402f807a 0x23242574033800e))) (q (q (w 0x34405e83bd1366 0xa0c003801b0066 0xf4267841113da 0x13c05785928067) (w 0x34405e83bd07e6 0xdc00640398036 0xe427881e100cf 0xa0c00380330782)) (q (w 0x133c20880c113da 0xec01e8125005e 0x133c20883ef0062 0x3c2017c03b007a) (w 0xce05e80d1024a 0x104412e852f0201 0xdbc13a80210066 0xef4009803d009e)))))) (q (q (q (q (q (w 0x2322019c01b005e 0x6b403e403b881e 0xdfc26884bb0032 0x2b45ec8361069e) (w 0xdf43868bdb0016 0x235c09d8bdb04ba 0x17401c81230822 0x49401d804f0066)) (q (w 0x3440098031007a 0x2f400d802f077a 0xf4141803d13da 0xf41be825c8017) (w 0x156409381148067 0x2f6c00d80210066 0xce017808b007a 0x45401cc01b12bd))) (q (q (w 0xdf45ed403b805e 0xf401d825d007a 0x19e03380928077 0xc409281230226) (w 0x1c00584f100ae 0xcc01e89ed0506 0x10543dd8bd88067 0x18402480470032)) (q (w 0x26404982070416 0x4ec018812501d2 0x2c2788057005e 0x2fc01d89ed000e) (w 0xbe01e82830066 0x494017896b0019 0x27b4003800b09e2 0xa0a006c03d0506)))) (q (q (q (w 0x2f62017c0c1029e 0xdfc26884d9165a 0xa0c02b813b005e 0x1cc386801913da) (w 0x2f6c018808d0092 0x304205840f009e 0x27b4003800b09e2 0x15c033803d001a)) (q (w 0x2c14189ed09e2 0xc4003803d024a 0xf4534803d099e 0x1c01e8500800f) (w 0x2e26c8342800f 0x3600d83450055 0x65402783af0041 0x182a015c3750036))) (q (q (w 0x8445fb402f88a6 0x10c36780410a6e 0x1f4c1b883428063 0xb0c15884270732) (w 0xfec20480a704e2 0x1c38a808b045e 0x402018c0310086 0x10c0188bf70216)) (q (w 0x139c5fb81008063 0xc600f80430062 0x1cac003826313d5 0x1b3c29b875b0062) (w 0xc600f81010086 0x10c0188bad0201 0xd341914031803e 0xee24f828c8067))))) (q (q (q (q (w 0x175201ec4891465 0x7da000c45b0002 0x294a023c1f90122 0x56c4d240678036) (w 0xf4033827080e7 0x4045a08bc6807b 0x13740f9803d0032 0x1574308403d83e6)) (q (w 0x38c214817c80ef 0x84c15883a70586 0x21641ad8bb880fb 0x1c8407d408d82e2) (w 0x236046843e8123 0x9a01ec0070079 0xce4058409380c2 0x2ac4072403d807a))) (q (q (w 0x26a04bc0a30eb6 0x1d8c436862d053e 0x26406b80968133 0xf439d86e910da) (w 0x289204bc69b0202 0x26e00c80998036 0x1abc21283d90031 0x3ea048c091073e)) (q (w 0x142048c0910e0e 0xd2c02b81d1106a 0xc0421185e50396 0x92c0a1809f076a) (w 0x24a435b405189d2 0x464028875f012a 0xccc1a4842d07f6 0x6400d82a10ae6)))) (q (q (q (w 0xe7c36a807711b2 0x150416e40518fb2 0x1f641cf80510692 0x288c4f540518122) (w 0x30043578019041e 0x144391873f0962 0x40404487b080a3 0x22cc01e809700a2)) (q (w 0x2ac405286fc80a3 0x7a436b86f5004a 0xf60038051007a 0x15e2028c0670031) (w 0x11a445040578036 0xf4086407788ce 0xf4061409183e6 0x1cfc0b68736812b))) (q (q (w 0x25601e8095020e 0x25e0168be50db9 0x5e420783bf1741 0x53c01584e30cea) (w 0x6c1bd87b10042 0x2f42c980ce8057 0x138c0cd81790cfa 0x4401b88af0dba)) (q (w 0x51c01582d505ae 0x4dc30e893306f6 0x25c35e80ff002e 0x1ec42b980f90122) (w 0x19ec37086db009a 0x52c36f841d056a 0x4600d809501de 0x1cec00bc8a504ad))))))) (q (q (q (q (q (q (w 0x2543d880110aca 0x36c2e840118036 0x7435e402b8036 0xde5a08018803b) (w 0x6c0ca87f5009d 0x84c038812e809b 0x1cc43b180918202 0x2540c88018812b)) (q (w 0x1d8c3ac804b073e 0xda04ac01b0e62 0x1d8c02580db00fe 0xf41d080950036) (w 0x6c0c885d08097 0x84c1cf8462812b 0x25400c409797be 0xf40808bbb012e))) (q (q (w 0x25601e83a10096 0xe643c886550bd1 0x1fc1da80190d5e 0x2f7c2e8802b0526) (w 0x14c439b801b0a62 0x44025803d0202 0x4601e83a1012a 0x6c3d880170d35)) (q (w 0x215c02740118022 0x4417740178156 0x13a008c007007a 0x1adc301402b8a52) (w 0x29d410d818d0c0a 0x6c24f835d0626 0xf600885550a52 0x16a025c5370e8d)))) (q (q (q (w 0x286c0448559007a 0x8e403d403d8022 0x286c4ac803c80b7 0x1fe26f81a2807b) (w 0x13fc5ac84291211 0xb7459d82ab034e 0xe6c1ce81dd0796 0x1cb43748b4b0c5a)) (q (w 0x3004008808f056a 0x163c0bf807c812b 0x84c522829d0532 0x1a14570862303ba) (w 0x14ec1cf83a50e4a 0x6460084a908ea 0x40203ec0110966 0x12a4047807d012a))) (q (q (w 0x13fc476407d8022 0x1ba43ad834f0c7e 0x1fc01b40978e5a 0x44047823914e6) (w 0x27404b8100813b 0xe403f801900fa 0x300411c8a7309be 0x15b201cc011011e)) (q (w 0x40404b84d909e6 0x1f6600839f16fa 0x6fc2f9896303e9 0x237c261872b112e) (w 0x1741168ae10656 0x43c45e864105ae 0x1f438386dd1176 0x129c1cc808f1802))))) (q (q (q (q (w 0x10242a783fb0952 0x4404c80190822 0x16c01c803d0036 0xe601c8011011e) (w 0xaaa01ec0110ab2 0x1edc51a83e7104a 0xad43748095012e 0x25841378475011e)) (q (w 0x2d040808c010022 0x26400c8011011e 0x4401e84110072 0x44047803d00b6) (w 0xf648e835c8073 0x6c03883870626 0x174146872c80bb 0x137c0d1801910ca))) (q (q (w 0x12c368405d92b2 0x1af2025c011011e 0x8e40ab407d8472 0xedc11d80b680ff) (w 0x51401a817b12fa 0xcbc0ae842b033a 0x37c1ff806b00de 0xb5c31c40358806)) (q (w 0x17c0c58333085a 0x14dc33b80350c36 0x40425484750a76 0x1b1a02fc0770562) (w 0x1f403f805f0472 0x12c2ac805d011e 0x31c008803900ba 0x4401c805d011e)))) (q (q (q (w 0xe402e808f00b6 0x2cc36e40398022 0x2ac4005875a8097 0x28941f78019021e) (w 0x6c16c84b70042 0x6c512803680b7 0x16e600804b00b6 0xe402d895907dd)) (q (w 0xcc37240398022 0x17606c819880b7 0x40402fcb411795 0x1be047805100d7) (w 0x65c19483270079 0x10ac4f583fb006a 0xe7c1a784430852 0x2f2c4e787410d1e))) (q (q (w 0x6c083853b0a6a 0x44047805b0202 0x44047819102de 0xd40358018806b) (w 0x4401c808f00de 0xd41918736806b 0xd60088039011e 0x1ce4109812f0201)) (q (w 0x43c1f7403d8dd2 0x2d0438c800b8016 0x4401080670032 0xf84145405b806a) (w 0xfbc0d28407030a 0x64037c02100d7 0x1b94025803d00ef 0xf62f783fd011e)))))) (q (q (q (q (q (w 0x842f783fd00d5 0x11f4558875280fb 0x40403880470896 0xf4047807d0032) (w 0x1cb40358036807b 0x17bc1fe8021007a 0xd4008803900b6 0xe1c18a811e806f)) (q (w 0xf630083530b8a 0x1c8c39d809100a1 0x11e04787371802 0x1c8c39d809100ed) (w 0xff404787371802 0xdc00880470bde 0x2a01ac039006a 0xff403740218042))) (q (q (w 0x23c26a40378032 0x11e01a80390022 0x4402384970041 0x17bc147405b806a) (w 0xe4008805b008e 0x104406e4035806a 0x2400987e91502 0x2ac405c40398036)) (q (w 0xb64069828e808f 0xb4c08c405b8086 0xe7c0218333169e 0x10c29987d910da) (w 0x237c00f406b80b6 0x1ae00d806b0202 0xc2023c01b008d 0x1af43638047014a)))) (q (q (q (w 0x1454023c06b0086 0x1be021808280d7 0x18e203ec04314e5 0x1f4199842d0046) (w 0x1b1c03d806f11c2 0x8e021804700d6 0x11e0fc82a504fd 0x3aa035c16100e5)) (q (w 0x14ac23a808b0812 0x8a037c01b09ce 0x1aa011c01b0d2e 0x8a035c0d101aa) (w 0x158c0184023800e 0x8c02184d48063 0xf54180825280e7 0x10c285407b880e))) (q (q (w 0x1ed4166807a80fb 0x10c366807d0a6a 0x8c07080230bde 0x6c52980318062) (w 0x1f601180e080f7 0x132000c1590001 0x13d41f7404d8efe 0x1cc08087b50016)) (q (w 0xc4021807d0d86 0x24ec158400b8046 0x1c8c6008071070e 0x6f400040738036) (w 0x24ca03ec48103f2 0x1f40308063009a 0x12840db807309c6 0x1a6c077864d103a))))) (q (q (q (q (w 0x32c06687e915f2 0x157c2b984b3018a 0x1ec00c800b0aca 0x6c02180230062) (w 0x1a411b8000809b 0x11c13f848100da 0x1a6c077881d0942 0x12cc021804d15f2)) (q (w 0x8c03d80190062 0x2c2b2855f0ae6 0x1c021800b13f2 0x8c021801d0003) (w 0x2c033801e8017 0x5400d8016803b 0x6c02783190156 0x161414b81aa802b))) (q (q (w 0x1bb433d86e10c3a 0x22741b68014802f 0x56240845509c6 0x1b6c0f986df002e) (w 0x1b9400c8183011e 0xfc20d803c802f 0x7e430083c306ca 0x12c39c88af13d6)) (q (w 0x1b8425980170dba 0x1bb437484a1043a 0x640c1800b011e 0x1b9402186bd003a) (w 0x2c00f80230002 0x2c16980c88017 0xd3411c40018002 0x1402d85ae8017)))) (q (q (q (w 0x45ce80010202 0x6c3eb8018802f 0x1420685ae803b 0x1442011c0010086) (w 0x5c28a80230002 0x6c3f440178a2a 0xc600d85d08047 0x6ea01ec01b0169)) (q (w 0x5845bc401b8036 0x11e0f884ec807f 0x26e2025c5f70031 0x26fc00c404d83e2) (w 0x19e0f881de80b7 0x62034c1ff0031 0x7c400d406d8c4e 0x6605d80188037))) (q (q (w 0x195a015c02b0aa9 0x60008043002e 0x20240008011027d 0x1407680010022) (w 0xf04087802a800b 0x160448004802f 0x436b80350cb1 0x8e2015c0010276)) (q (w 0xa3a039c00515e2 0x5d203dc07304de 0x1ec203ec0010022 0xfa203ec07d000a) (w 0x17bc0398057090e 0x16002807d00f6 0x1ba039c9e10cb5 0x1cba037c22f060a)))))))) (q (q (q (q (q (q (w 0x400287b513f2 0x196c5a4879480f7 0xb400080110cda 0xa3a03dc8b300f6) (w 0x1ec04785ef09aa 0x1bea03ec66f1166 0x1ec04780010646 0x20e076807a80ff)) (q (w 0x20a019c0330df5 0x17e03f801d00be 0x247203fc3230cd1 0x8cc26640838776) (w 0x17c2f7801d07aa 0x23e000807b0cde 0x524158811101e5 0x20c1f783fb07be))) (q (q (w 0x1ba436d85ef080e 0x1ec143811d0cfa 0xe64420838e8123 0xbc0df801d0562) (w 0xf7c0a48111003a 0x93c0af83ef07f6 0x101c1ea8083096e 0x17bc03d828705b2)) (q (w 0x1f4337805f0122 0xbe00e808f0426 0xfbc1ef81490221 0x1764041c4070106) (w 0x1d6c2ca80790c1a 0x23c048802f0e32 0x1ec03e8287003a 0xbe02f866f0bde)))) (q (q (q (w 0x20c1fd87930561 0xf54127815f07de 0x17bc02f802f0cbe 0x19bc03d807d050e) (w 0x195a017c0071166 0x1400086bf006a 0x157c1914005805e 0x17c04486fa80bf)) (q (w 0xae017802b0002 0xe7c02fc2130261 0x1e601a866d0cc2 0x401780510056) (w 0x1bc401780208057 0x432d80110002 0x402880790056 0x94019402b805e))) (q (q (w 0x178437940338002 0x1e64fa8001005e 0x437e80a90066 0xce017802b000a) (w 0x19a203dcaf10201 0xd403d85350136 0xac000802f0066 0x1984336839f00be)) (q (w 0xbc0008033006a 0x17bc01780368067 0x40088035004a 0xcc002802f0056) (w 0x40404d8b488023 0x46008802b173a 0x26c0258b3d00ed 0x14017801100ae))))) (q (q (q (q (w 0x2a403c40058066 0xac00080350dfa 0x140398005005e 0x7cc3ca40018002) (w 0x60038000800b 0xb24000401183a6 0xae1268000804b 0x2017c2bf0001)) (q (w 0xcf40004033858e 0xde1e98000806b 0x2025c3e30001 0xf4000405f8a86) (w 0x1ce0428000807b 0x203bc8010001 0x1a4000407983aa 0x1ee1ed800080d3))) (q (q (w 0x2036c06d0001 0x424000407d83ae 0x21645180008107 0x1ca000c0030001) (w 0x1440aa4003914e 0xc601885e4811f 0x2461d08051003d 0xfec0c489eb0c81)) (q (w 0x135400083ef004a 0x244028801f003a 0x10ec047801d800e 0x1b40418068811f) (w 0xe0402d805d0062 0x74047803d0056 0x14d40198b008063 0xc40018b3d0162)))) (q (q (q (w 0x17bc1ea4003803a 0xc4001802b00a2 0x2d04001c09b003a 0x1afa018c6d1003b) (w 0x2240058031005e 0x6bc033400b89ee 0xc627389a512ea 0x1ca028c4310f29)) (q (w 0x7f4220405b934e 0x11400180430202 0x116005808903e6 0x2c02180050cb5) (w 0x22433485350cda 0x178437e4005808a 0x1bcc4fa80a90086 0x2ec403940458086))) (q (q (w 0x15c02389eb07f6 0xcc570405d8006 0x94320403389be 0xcc1fd82c3085a) (w 0x15c02381730e46 0x14005805d0006 0x6a4198819e8067 0x132c53a83c309a6)) (q (w 0xe7c4d882b1065e 0x404297875f0e9e 0x14423a8213069a 0x114019810d069a) (w 0x141a680030016 0x11c0b980848067 0x14005800300ae 0xd3401980810066)))))) (q (q (q (q (q (w 0x1c402d4005800a 0x940a840338426 0x794002400d801a 0x1d42ff40458016) (w 0xfec02f84530cfe 0x1bec045806f0dfe 0x11e29a82870086 0x16a028c8b30009)) (q (w 0x3202bc7550426 0xc2c02c83ab055a 0xa1c02180170036 0x14001800b00be) (w 0x15c03080630c12 0xc02f85cd008e 0x1400582870a6a 0x2efa006c04500a2))) (q (q (w 0x5dc2f2845300ea 0x234045805f07f6 0x14022852f178e 0x14032800b001a) (w 0x14016810d001a 0x1fa006c00d0016 0x14016800d00a2 0x84002c0070016)) (q (w 0x92c18d804c8017 0x36002800309c2 0x405289b106e5 0x133c00586ad000a) (w 0x1ec04340178006 0x864d880028037 0x5c04480050035 0x84336400b8016)))) (q (q (q (w 0x6e05485e0802f 0x1bcc4fa800b0dfa 0x2d04000400b8006 0x2c2678003000a) (w 0xc038801a8017 0x6e37e8005007a 0x1f403b83e10aa1 0xdc12282d90bde)) (q (w 0x12a010c0050056 0xc10981f70302 0x14000402d800a 0xc038802c806f) (w 0x2a016c005007a 0x22cc00540458cde 0x1afc26486fa808f 0x140058381007a))) (q (q (w 0x10b401282608097 0x12c3ca8bed086e 0xf400f83ef07f6 0x11c000800b0702) (w 0x12a00fc005008a 0x26c402286fd097a 0x4023801f0d5a 0x2c1c0803d0006)) (q (w 0x601784cf000a 0x4208800507dd 0x7e1cf89068017 0x960fb82731489) (w 0xfc027801113cd 0x50c03c836d001a 0x2c27080050496 0x27d400f86f2801b))))) (q (q (q (q (w 0x4042508001002a 0xc00286fb0306 0x1ed435f87030dea 0xdc00e800b001a) (w 0xac4658000801b 0x36003800d000a 0x46006800b02a5 0x1f6401284e70125)) (q (w 0x1d1c43688d90426 0x2c000801100aa 0x2262008c00d0006 0x1244cf806b0602) (w 0x400287d3004e 0x29cc1d485fb09ce 0x1b5436886af0732 0xc00580110d7e))) (q (q (w 0x1ed400680408003 0x196a000c00b0002 0x2c0008363002e 0xf41c0801a8003) (w 0xb401b400b800a 0x2e00680010016 0x1aba006c00d0041 0xe04338866d178a)) (q (w 0x340018005007a 0x1c000800b0cb6 0xfec2b34001805e 0x1617a80008007) (w 0x2004c0090001 0x3c000400b85e6 0x3e0098000801b 0x1c82008c2f10001)))) (w 0x1c01c80290006 0xe000839f04de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,194),(1,7583948855),(2,227),(4,135),(5,211),(6,139),(7,147),(8,203),(12,7194887790167617134638),(17,1597590),(24,1040455772629549103),(25,75262384288291836785975327),(26,124258908299378),(29,1049400840953536559),(33,1581239),(41,100615448510528),(77,1892398),(128,999542),(647,107215269806113),(748,80273610948720),(823,1925327),(855,4464621016580431929376),(953,15705071739),(1001,127007553347786),(1210,127558852821199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x1bc435780330e41 0xc36180430a1e 0x197c2ec8707073e 0x24006800f0002) (w 0x1b0a003c09b0007 0x2c29a8539006a 0x402005c001000a 0x1c4400580030032)) (q (w 0x3c0008009000e 0x1dcc3378003801a 0xec02940078002 0x1f4c01889750732) (w 0x40400580230e22 0xc00685d9000e 0x3c0008011000a 0x2c08040038012))) (q (w 0x1c000809b0e22 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h48 h55 h79 h92 h94 h95 h107 h109 h112 h120 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577926 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1179 u95 95),(R u48 Z2240 48),Z3905⟩,⟨(R Z347 u79 79),Z1381,(R (R Z2616 u55 55) u179 179),Z3991⟩,⟨Z628,(R u98 Z1731 98),(R Z2933 u185 185),Z4076⟩,⟨Z917,Z1958,(R u63 (R u48 Z3272 48) 63),Z917⟩⟩,⟨⟨(R u65 Z118 65),Z1211,(R Z2299 u173 173),Z3927⟩,⟨(R Z429 u137 137),Z1418,Z2652,Z4017⟩,⟨(R u94 Z717 94),(R u107 Z1790 107),Z2994,Z4100⟩,⟨Z970,(R u48 Z2020 48),Z3491,Z970⟩⟩,⟨⟨(R u65 Z225 65),Z1262,(R u63 Z2396 63),Z3949⟩,⟨Z498,(R u94 Z1532 94),Z2733,Z4036⟩,⟨(R u48 Z795 48),(R u98 Z1837 98),Z3081,Z4141⟩,⟨Z1048,(R Z2115 u109 109),Z3642,Z1048⟩⟩,⟨⟨Z300,(R u18 Z1302 18),Z2538,(R Z3969 u79 79)⟩,⟨Z581,(R (R Z1631 u31 31) u160 160),(R u127 Z2843 127),Z4057⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1904 u109 109),(R u63 Z3138 63),(R Z4162 u120 120)⟩,⟨(R u18 Z1089 18),(R u107 Z2200 107),Z3816,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1184,(R u107 Z2252 107),Z3912⟩,⟨(R Z377 u136 136),(R (R Z1391 u92 92) u123 123),Z2623,(R Z3997 u109 109)⟩,⟨Z650,(R u98 Z1737 98),Z2946,(R Z4083 u109 109)⟩,⟨Z950,(R (R Z1984 u55 55) u167 167),Z3318,Z950⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R u48 Z2330 48),Z3934⟩,⟨(R u65 Z446 65),(R (R (R Z1469 u30 30) u31 31) u157 157),Z2682,Z4021⟩,⟨Z780,Z1799,(R u126 Z3003 126),Z4108⟩,⟨(R u18 Z985 18),(R u48 Z2031 48),Z3521,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1271,(R u48 Z2446 48),Z3956⟩,⟨Z518,(R u126 (R u94 Z1536 94) 126),(R Z2748 u125 125),Z4042⟩,⟨Z815,Z1850,(R Z3093 u188 188),(R Z4146 u120 120)⟩,⟨Z1058,(R u34 Z2137 34),Z3726,Z1058⟩⟩,⟨⟨Z314,(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),(R Z3975 u79 79)⟩,⟨Z593,(R u34 (R u1 Z1666 1) 34),(R u127 Z2850 127),(R Z4061 u120 120)⟩,⟨(R u18 Z898 18),(R u34 Z1922 34),(R u126 (R u94 Z3221 94) 126),(R u18 Z898 18)⟩,⟨(R u82 Z1109 82),(R u107 Z2207 107),Z3848,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1190,(R u107 Z2259 107),Z3916⟩,⟨Z400,Z1400,Z2633,Z4006⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 (R Z1745 u66 66) 98),(R (R Z2959 u123 123) u125 125),Z4092⟩,⟨Z960,Z2007,Z3353,Z960⟩⟩,⟨⟨(R Z165 u2 2),(R Z1234 u120 120),(R u48 Z2344 48),Z3938⟩,⟨(R u65 Z452 65),(R u94 Z1478 94),(R Z2699 u120 120),Z4027⟩,⟨(R u48 Z784 48),(R u34 Z1813 34),(R u63 Z3023 63),Z4112⟩,⟨(R u82 Z1008 82),(R (R Z2062 u112 112) u120 120),Z3582,(R u82 Z1008 82)⟩⟩,⟨⟨Z244,Z1280,(R (R u48 Z2459 48) u176 176),(R Z3961 u79 79)⟩,⟨(R u107 Z542 107),(R u126 (R u94 Z1541 94) 126),Z2753,(R Z4046 u120 120)⟩,⟨(R (R Z826 u79 79) u112 112),Z1867,(R (R Z3118 u123 123) u128 128),Z4150⟩,⟨Z1065,(R u98 Z2154 98),Z3769,Z1065⟩⟩,⟨⟨Z320,Z1345,(R u98 (R u82 Z2586 82) 98),(R Z3979 u79 79)⟩,⟨(R Z614 u92 92),(R u98 (R u65 Z1692 65) 98),(R (R Z2880 u55 55) u184 184),Z4066⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R u63 Z3233 63),(R u82 Z903 82)⟩,⟨Z1129,(R (R u107 Z2217 107) u123 123),Z3895,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1200,Z2281,Z3922⟩,⟨Z405,Z1406,(R Z2644 u123 123),Z4011⟩,⟨(R (R Z695 u30 30) u142 142),(R u107 Z1777 107),Z2965,(R Z4096 u120 120)⟩,⟨Z964,Z2011,Z3417,Z964⟩⟩,⟨⟨Z185,Z1248,Z2382,Z3944⟩,⟨Z472,(R u94 Z1527 94),(R (R Z2722 u55 55) u181 181),Z4031⟩,⟨Z789,(R u98 Z1827 98),(R u63 Z3036 63),(R Z4128 u109 109)⟩,⟨Z1023,(R Z2088 u43 43),Z3635,Z1023⟩⟩,⟨⟨Z277,Z1288,Z2511,(R Z3965 u79 79)⟩,⟨(R u107 Z554 107),(R u94 Z1547 94),(R u126 Z2787 126),Z4051⟩,⟨(R u18 (R u1 Z840 1) 18),Z1888,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4156⟩,⟨Z1072,(R u98 Z2163 98),Z3795,Z1072⟩⟩,⟨⟨Z333,(R (R Z1363 u31 31) u155 155),Z2603,Z3984⟩,⟨Z618,(R u34 Z1724 34),Z2912,Z4072⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z910 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R u107 Z2222 107) u123 123),Z3900,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1180 u95 95),(R u48 Z2241 48),Z3906⟩,⟨(R Z348 u79 79),(R (R Z1388 u92 92) u95 95),(R (R Z2619 u55 55) u179 179),Z3992⟩,⟨Z631,(R u98 Z1732 98),(R Z2934 u185 185),Z4077⟩,⟨Z935,(R (R Z1979 u55 55) u167 167),(R u63 Z3273 63),Z935⟩⟩,⟨⟨(R u65 Z125 65),Z1213,(R Z2300 u173 173),Z3928⟩,⟨(R u65 Z434 65),Z1447,Z2671,Z4018⟩,⟨Z719,Z1791,Z2995,(R Z4104 u109 109)⟩,⟨(R u18 Z973 18),Z2021,Z3493,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1264,(R u63 Z2398 63),(R Z3951 u109 109)⟩,⟨(R Z510 u66 66),(R u126 (R u94 Z1533 94) 126),Z2739,Z4037⟩,⟨(R u48 Z796 48),(R u98 Z1839 98),Z3086,Z4142⟩,⟨Z1051,(R u34 Z2128 34),Z3644,Z1051⟩⟩,⟨⟨Z308,(R u18 Z1303 18),Z2539,(R (R Z3971 u79 79) u109 109)⟩,⟨Z585,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u127 Z2846 127),Z4058⟩,⟨(R u18 Z890 18),Z1905,(R u63 Z3139 63),(R Z4163 u120 120)⟩,⟨(R u82 Z1103 82),(R u107 Z2201 107),Z3823,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1186,(R u107 Z2253 107),Z3913⟩,⟨(R Z378 u136 136),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2624,(R Z3998 u109 109)⟩,⟨Z652,(R u98 Z1739 98),Z2947,(R Z4084 u109 109)⟩,⟨Z951,Z1990,Z3324,Z951⟩⟩,⟨⟨(R u65 Z129 65),Z1225,(R u48 Z2331 48),Z3935⟩,⟨(R u65 Z447 65),(R (R (R Z1470 u30 30) u31 31) u157 157),Z2683,Z4022⟩,⟨(R u48 Z781 48),(R u34 Z1801 34),(R u126 Z3004 126),Z4109⟩,⟨(R u82 Z997 82),Z2041,Z3547,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1273,(R (R u48 Z2456 48) u176 176),(R Z3957 u120 120)⟩,⟨Z524,(R u94 Z1538 94),(R Z2750 u125 125),Z4043⟩,⟨Z817,Z1852,(R Z3094 u188 188),Z4147⟩,⟨Z1059,(R u98 Z2145 98),Z3729,Z1059⟩⟩,⟨⟨Z315,(R u94 (R u82 Z1331 82) 94),(R u34 (R u18 Z2561 18) 34),(R Z3976 u79 79)⟩,⟨Z598,(R u34 (R u1 Z1668 1) 34),(R u127 Z2852 127),Z4062⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1923 34),(R u126 (R u94 Z3222 94) 126),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u107 Z2209 107),Z3854,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1191,Z2265,Z3918⟩,⟨Z401,Z1401,Z2639,Z4008⟩,⟨(R (R Z670 u79 79) u109 109),Z1746,(R (R Z2960 u123 123) u125 125),Z4093⟩,⟨Z961,Z2008,Z3375,Z961⟩⟩,⟨⟨Z172,Z1235,(R u126 Z2374 126),(R Z3940 u79 79)⟩,⟨Z455,(R u94 Z1479 94),Z2700,Z4028⟩,⟨Z785,(R u34 Z1814 34),(R u63 Z3025 63),(R Z4125 u109 109)⟩,⟨(R u82 Z1009 82),(R (R Z2063 u112 112) u120 120),Z3613,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1282,(R (R u48 Z2460 48) u176 176),(R Z3962 u79 79)⟩,⟨Z546,(R u126 (R u94 Z1542 94) 126),Z2756,Z4047⟩,⟨(R (R Z827 u79 79) u112 112),Z1877,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4153⟩,⟨Z1069,(R u98 Z2157 98),Z3773,Z1069⟩⟩,⟨⟨Z329,Z1350,(R u98 (R u82 Z2587 82) 98),Z3981⟩,⟨(R Z615 u92 92),(R u98 (R u65 Z1694 65) 98),(R (R Z2881 u55 55) u184 184),Z4067⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R u63 Z3237 63),(R u82 Z906 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R u107 Z2219 107) u123 123),Z3896,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1202,Z2284,Z3923⟩,⟨(R u1 Z414 1),Z1407,(R Z2645 u123 123),Z4012⟩,⟨(R u94 Z700 94),(R u107 Z1780 107),(R Z2990 u62 62),Z4097⟩,⟨Z966,(R u48 Z2013 48),Z3418,Z966⟩⟩,⟨⟨(R Z191 u66 66),Z1254,(R u63 (R u48 Z2385 48) 63),Z3945⟩,⟨(R Z484 u2 2),(R u94 Z1528 94),(R (R Z2724 u55 55) u181 181),Z4032⟩,⟨(R u48 Z790 48),(R u98 Z1828 98),Z3071,(R (R Z4129 u109 109) u120 120)⟩,⟨Z1025,(R u107 Z2093 107),Z3637,Z1025⟩⟩,⟨⟨Z287,(R u18 Z1290 18),Z2513,(R Z3966 u79 79)⟩,⟨(R u107 Z558 107),Z1606,(R u126 Z2788 126),Z4052⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,(R u63 Z3135 63),(R Z4158 u120 120)⟩,⟨Z1074,Z2166,Z3799,Z1074⟩⟩,⟨⟨Z336,(R (R Z1364 u31 31) u155 155),Z2608,Z3985⟩,⟨Z621,(R u34 Z1726 34),Z2919,Z4073⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),(R u63 Z3269 63),(R u82 Z912 82)⟩,⟨Z1167,Z2223,Z3901,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1181 u95 95),(R u48 Z2242 48),(R Z3908 u109 109)⟩,⟨(R Z352 u79 79),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2620 u55 55) u179 179),Z3993⟩,⟨Z633,(R u98 Z1735 98),(R Z2937 u185 185),Z4079⟩,⟨Z948,(R (R Z1982 u55 55) u167 167),(R u63 (R u48 Z3274 48) 63),Z948⟩⟩,⟨⟨(R u65 Z126 65),Z1214,(R Z2302 u173 173),(R Z3930 u109 109)⟩,⟨(R u65 Z440 65),Z1465,Z2673,Z4019⟩,⟨Z777,(R u107 Z1792 107),(R u126 Z2997 126),Z4106⟩,⟨(R u18 Z974 18),(R u48 Z2025 48),Z3495,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1265,(R u63 Z2402 63),Z3954⟩,⟨Z512,(R u94 Z1534 94),Z2745,Z4038⟩,⟨(R u48 Z797 48),(R u98 Z1840 98),Z3091,Z4144⟩,⟨Z1052,(R u34 Z2132 34),Z3665,Z1052⟩⟩,⟨⟨Z309,(R u94 (R u82 Z1319 82) 94),(R u34 (R u18 Z2551 18) 34),(R Z3973 u79 79)⟩,⟨(R Z588 u140 140),Z1659,(R u127 Z2847 127),Z4059⟩,⟨(R u18 Z893 18),(R u34 Z1910 34),(R u63 Z3140 63),Z4165⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u107 Z2203 107),Z3843,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1187,(R u107 Z2257 107),(R Z3914 u120 120)⟩,⟨Z384,(R (R Z1393 u95 95) u123 123),Z2627,Z4004⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1740 98),Z2948,Z4090⟩,⟨Z952,Z2005,Z3327,Z952⟩⟩,⟨⟨(R u65 Z130 65),(R Z1230 u120 120),(R u48 Z2333 48),(R Z3936 u120 120)⟩,⟨(R u65 Z449 65),(R (R (R Z1471 u30 30) u31 31) u157 157),Z2693,(R Z4024 u109 109)⟩,⟨Z782,(R u34 Z1802 34),Z3015,(R Z4110 u120 120)⟩,⟨(R u82 Z999 82),Z2044,Z3553,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1274,(R (R u48 Z2457 48) u176 176),Z3958⟩,⟨Z529,(R u126 (R u94 Z1539 94) 126),(R Z2751 u125 125),Z4044⟩,⟨Z820,Z1854,(R Z3096 u188 188),Z4148⟩,⟨Z1063,(R u98 Z2148 98),Z3756,Z1063⟩⟩,⟨⟨Z317,(R u94 (R u82 Z1332 82) 94),(R u98 (R u82 Z2577 82) 98),(R (R Z3977 u79 79) u120 120)⟩,⟨(R Z612 u92 92),(R u34 (R u1 Z1669 1) 34),(R Z2855 u120 120),Z4063⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 Z901 82)⟩,⟨(R u82 Z1115 82),(R u107 Z2211 107),Z3866,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1192,Z2269,(R Z3919 u79 79)⟩,⟨Z402,Z1402,(R Z2641 u123 123),(R Z4009 u120 120)⟩,⟨Z671,Z1752,(R (R Z2961 u123 123) u125 125),Z4094⟩,⟨Z962,Z2009,Z3378,Z962⟩⟩,⟨⟨Z175,Z1245,(R u126 Z2375 126),Z3942⟩,⟨Z460,(R u94 Z1481 94),Z2710,Z4029⟩,⟨(R u48 Z786 48),(R u34 Z1815 34),(R u63 Z3029 63),(R Z4126 u109 109)⟩,⟨(R u82 Z1012 82),Z2064,Z3632,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z272 u2 2),Z1283,Z2488,(R Z3963 u79 79)⟩,⟨(R u107 Z547 107),(R u126 (R u94 Z1545 94) 126),Z2757,Z4048⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4154 u120 120)⟩,⟨Z1070,(R u98 Z2158 98),Z3774,Z1070⟩⟩,⟨⟨Z330,Z1356,Z2594,Z3982⟩,⟨(R Z616 u92 92),(R u98 (R u65 Z1695 65) 98),(R (R Z2883 u55 55) u184 184),(R Z4069 u109 109)⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),(R u82 Z907 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R u107 Z2220 107) u123 123),(R Z3897 u79 79),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1208,Z2286,Z3924⟩,⟨(R u1 Z420 1),Z1411,(R Z2646 u123 123),Z4013⟩,⟨(R u94 Z705 94),(R u107 Z1781 107),(R Z2991 u62 62),Z4098⟩,⟨Z967,(R u48 Z2016 48),Z3488,Z967⟩⟩,⟨⟨Z194,Z1259,(R u63 (R u48 Z2390 48) 63),Z3946⟩,⟨Z486,(R u94 Z1529 94),(R (R Z2726 u55 55) u181 181),Z4034⟩,⟨(R u48 Z792 48),(R u98 Z1829 98),Z3079,(R Z4130 u109 109)⟩,⟨Z1037,(R u107 Z2094 107),Z3639,Z1037⟩⟩,⟨⟨Z288,(R u18 Z1296 18),Z2525,(R Z3967 u79 79)⟩,⟨(R Z559 u79 79),(R (R (R Z1629 u30 30) u31 31) u160 160),(R u126 Z2799 126),Z4053⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u109 109),(R u63 Z3136 63),Z4159⟩,⟨Z1076,(R u107 Z2197 107),Z3800,Z1076⟩⟩,⟨⟨Z342,(R (R Z1366 u31 31) u155 155),Z2614,Z3986⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),Z2922,Z4074⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),(R u63 (R u48 Z3270 48) 63),(R u82 Z914 82)⟩,⟨(R Z1176 u95 95),(R u48 Z2235 48),Z3902,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1182,(R Z2247 u43 43),Z3911⟩,⟨Z353,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2621,Z3994⟩,⟨Z634,(R u98 Z1736 98),(R Z2938 u185 185),Z4080⟩,⟨Z949,(R (R Z1983 u55 55) u167 167),Z3317,Z949⟩⟩,⟨⟨(R u65 Z127 65),Z1216,Z2329,Z3933⟩,⟨(R u65 Z443 65),(R (R (R Z1468 u30 30) u31 31) u157 157),Z2681,Z4020⟩,⟨Z778,Z1795,(R u126 Z2998 126),Z4107⟩,⟨(R u18 Z981 18),(R u48 Z2028 48),Z3496,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1268,(R u127 (R u107 Z2425 107) 127),Z3955⟩,⟨Z513,(R u126 (R u94 Z1535 94) 126),(R Z2747 u125 125),(R Z4040 u109 109)⟩,⟨Z814,(R u98 Z1841 98),(R Z3092 u188 188),(R Z4145 u120 120)⟩,⟨Z1053,(R u34 Z2134 34),Z3697,Z1053⟩⟩,⟨⟨Z310,(R u82 Z1322 82),(R u34 (R u18 Z2557 18) 34),(R Z3974 u79 79)⟩,⟨(R Z590 u140 140),(R u34 (R u1 Z1663 1) 34),(R u127 Z2849 127),Z4060⟩,⟨(R u18 Z896 18),(R u34 Z1916 34),(R u126 Z3220 126),(R u18 Z896 18)⟩,⟨(R u82 Z1108 82),(R u107 Z2205 107),Z3847,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1189,(R u107 Z2258 107),Z3915⟩,⟨Z396,Z1397,Z2630,Z4005⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1742 98),Z2958,Z4091⟩,⟨Z953,Z2006,Z3328,Z953⟩⟩,⟨⟨Z139,(R Z1231 u120 120),(R u48 Z2342 48),Z3937⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u157 157),(R Z2696 u120 120),Z4026⟩,⟨Z783,(R u34 Z1811 34),(R u63 Z3019 63),Z4111⟩,⟨(R u82 Z1000 82),(R (R Z2061 u112 112) u120 120),Z3559,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1277,(R (R u48 Z2458 48) u176 176),Z3959⟩,⟨Z541,(R u94 Z1540 94),(R Z2752 u125 125),Z4045⟩,⟨(R (R Z825 u79 79) u112 112),Z1866,Z3111,Z4149⟩,⟨Z1064,(R u98 Z2151 98),Z3765,Z1064⟩⟩,⟨⟨Z318,Z1341,(R u98 (R u82 Z2583 82) 98),(R Z3978 u79 79)⟩,⟨Z613,(R u98 (R u65 Z1689 65) 98),Z2871,Z4065⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R u63 Z3232 63),(R u82 Z902 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u107 Z2214 107),Z3868,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1197,(R Z2275 u112 112),Z3921⟩,⟨Z403,Z1404,(R Z2642 u123 123),(R Z4010 u120 120)⟩,⟨(R (R Z694 u30 30) u142 142),(R Z1770 u43 43),(R (R Z2964 u123 123) u125 125),(R Z4095 u120 120)⟩,⟨Z963,Z2010,Z3412,Z963⟩⟩,⟨⟨Z184,Z1247,(R (R Z2377 u109 109) u112 112),Z3943⟩,⟨Z462,(R (R Z1499 u95 95) u125 125),(R (R Z2721 u55 55) u181 181),(R Z4030 u120 120)⟩,⟨(R u48 Z787 48),(R u98 Z1826 98),(R u63 Z3031 63),(R Z4127 u109 109)⟩,⟨(R Z1021 u92 92),Z2083,Z3633,(R Z1021 u92 92)⟩⟩,⟨⟨Z275,Z1286,Z2499,(R Z3964 u79 79)⟩,⟨(R u107 Z548 107),(R u126 (R u94 Z1546 94) 126),(R Z2778 u62 62),Z4050⟩,⟨(R u18 (R u1 Z838 1) 18),Z1882,(R (R Z3121 u92 92) u123 123),Z4155⟩,⟨Z1071,(R u98 Z2160 98),Z3794,Z1071⟩⟩,⟨⟨Z332,(R (R Z1362 u31 31) u155 155),Z2602,Z3983⟩,⟨(R Z617 u92 92),(R u34 Z1721 34),(R (R Z2884 u55 55) u184 184),Z4071⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R u127 Z3260 127),(R u82 Z909 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R u107 Z2221 107) u123 123),Z3899,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1210,(R Z2297 u173 173),Z3925⟩,⟨(R u1 Z426 1),Z1413,Z2647,Z4014⟩,⟨(R u94 Z709 94),(R u107 Z1789 107),(R u126 Z2992 126),Z4099⟩,⟨Z969,(R u48 Z2019 48),Z3489,Z969⟩⟩,⟨⟨(R u1 Z213 1),Z1260,(R u63 (R u48 Z2392 48) 63),Z3948⟩,⟨Z497,(R u126 (R u94 Z1530 94) 126),Z2727,Z4035⟩,⟨(R u48 Z793 48),(R u98 Z1836 98),Z3080,(R Z4131 u109 109)⟩,⟨Z1038,(R u107 Z2106 107),Z3641,Z1038⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1297 18),Z2537,(R Z3968 u79 79)⟩,⟨Z565,(R (R (R Z1630 u30 30) u31 31) u160 160),(R Z2802 u120 120),(R Z4055 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1903 u109 109),(R u63 Z3137 63),Z4160⟩,⟨(R u18 Z1082 18),(R u107 Z2198 107),Z3813,(R u18 Z1082 18)⟩⟩,⟨⟨Z345,(R (R Z1367 u31 31) u155 155),(R (R Z2615 u55 55) u179 179),Z3988⟩,⟨Z625,(R u98 Z1730 98),Z2928,(R Z4075 u120 120)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,(R u63 Z3271 63),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1177 u95 95),(R u48 Z2236 48),Z3903,(R Z1177 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
