import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2564117 : Store4 := (node (node (node (node (node (lf 155655) (lf 1515577) (lf 6510338079) (lf 3539307)) (node (lf 17044108140551) (lf 15638012103) (lf 136904835670185) (lf 117657945423896)) (node (lf 123155906756752) (lf 123709085573321) (lf 1121530463204868280) (lf 136351119769646)) (node (lf 15906250925) (lf 66526426882121) (lf 3326265) (lf 15436914790))) (node (node (lf 1663117) (lf 1116994424494424216) (lf 15101272273) (lf 3342709)) (node (lf 117659959230615) (lf 13893214411) (lf 129207784521898) (lf 14362574934)) (node (lf 56628540153895) (lf 133605092925651) (lf 3326211) (lf 14631256154)) (node (lf 1450033) (lf 136903762043081) (lf 3211591) (lf 1450033))) (node (node (lf 43433863553039) (lf 696393) (lf 958565) (lf 3383707)) (node (lf 120407194837147) (lf 15906480331) (lf 63228563054643) (lf 119857371365406)) (node (lf 3825541159) (lf 14295916693) (lf 3490073) (lf 16643981379)) (node (lf 1378131176212152338) (lf 12765570287955624935450) (lf 3408215) (lf 1378131176212152338))) (node (node (lf 44533509398543) (lf 127007486189767) (lf 127558852821190) (lf 119856431841296)) (node (lf 10551960965571011592206) (lf 114363102445710) (lf 7852679253) (lf 15435874339)) (node (lf 1400875) (lf 12617996333166656798742) (lf 3162411) (lf 133055269191766)) (node (lf 31339772796951) (lf 6510321741) (lf 3539297) (lf 31339772796951)))) (node (node (node (lf 2617319431) (lf 66524279136281) (lf 6376054863) (lf 3441009)) (node (lf 30238650327059) (lf 15638143177) (lf 59930564976683) (lf 15369175064)) (node (lf 417827) (lf 123709085524113) (lf 893021) (lf 117659958689846)) (node (lf 26941189349415) (lf 66526426865689) (lf 3440961) (lf 16643981413))) (node (node (lf 1400987) (lf 12550815898) (lf 63229100089443) (lf 3449251)) (node (lf 48932092846103) (lf 129207314800843) (lf 893005) (lf 1876124)) (node (lf 88858040197222780681601030) (lf 133055269994707) (lf 3482023) (lf 15436562534)) (node (lf 401455) (lf 123709622493337) (lf 3195211) (lf 401455))) (node (node (lf 9961593105863934074886) (lf 1745101) (lf 2007269) (lf 3506559)) (node (lf 12550660251) (lf 14832738445) (lf 1666395090623021106) (lf 126454441230366)) (node (lf 7046832169) (lf 16443416725) (lf 3440927) (lf 13825253454)) (node (lf 133603213615283) (lf 990912328639266970) (lf 3211609) (lf 133603213615283))) (node (node (lf 7674638247921714299016) (lf 126457663258823) (lf 127008761233574) (lf 126453501706256)) (node (lf 87421510402190) (lf 5436465229) (lf 136905641320629) (lf 100067235512366)) (node (lf 11745468587) (lf 119311441649815) (lf 3457327) (lf 15369715802)) (node (lf 1396146674501828630) (lf 121510733455517) (lf 3359079) (lf 1396146674501828630)))) (node (node (node (lf 2617434119) (lf 66524279021593) (lf 53332555800657) (lf 3539313)) (node (lf 47830836371463) (lf 58829174317131) (lf 1630362445917274154) (lf 136349643374616)) (node (lf 1482921) (lf 50033618231379) (lf 2031840) (lf 15369420854)) (node (lf 1360113478899417102) (lf 103971162662587912732344344) (lf 3547567) (lf 136354877866086))) (node (node (lf 17985798157) (lf 466993) (lf 133606435250403) (lf 3187075)) (node (lf 12416393367) (lf 1679437) (lf 7315726417) (lf 16644276344)) (node (lf 127005338443943) (lf 5973385299) (lf 3211529) (lf 13825065027)) (node (lf 97318524526737) (lf 9150593986187843141784) (lf 3457359) (lf 97318524526737))) (node (node (lf 96217938927759) (lf 1630279) (lf 57731273252903) (lf 86871082516496)) (node (lf 14832345243) (lf 12322848423588720623630) (lf 133605898215603) (lf 11677319203)) (node (lf 12416524455) (lf 48934106587159) (lf 3178789) (lf 133054732320846)) (node (lf 12416622771) (lf 120410617757850) (lf 3490139) (lf 12416622771))) (node (node (lf 5570224147) (lf 5973286983) (lf 7047274537) (lf 10470227992)) (node (lf 10671562897) (lf 53331750412305) (lf 2039929) (lf 117659421818926)) (node (lf 15772000427) (lf 118761685827734) (lf 3277107) (lf 136354072559706)) (node (lf 101717107957911) (lf 1008927827197329612) (lf 3506535) (lf 101717107957911)))) (node (node (node (lf 109961364504713) (lf 136901614297241) (lf 1585320401457348688) (lf 3506547)) (node (lf 118209782161559) (lf 12175328513094859710530) (lf 129207851638955) (lf 12215091254)) (node (lf 1876149) (lf 63227757748243) (lf 3227907) (lf 136351656640566)) (node (lf 96768768688294) (lf 119311441764505) (lf 3260741) (lf 96768768688294))) (node (node (lf 17043571204103) (lf 680003) (lf 1876069) (lf 3416479)) (node (lf 155033153003538) (lf 7315529805) (lf 202317388120112) (lf 12483543070)) (node (lf 126455515512999) (lf 7852499029) (lf 3211535) (lf 1876035)) (node (lf 97318457376912) (lf 51133398212635) (lf 3162451) (lf 97318457376912))) (node (node (lf 13892837519) (lf 56630151012359) (lf 1612345298024710182) (lf 12483428368)) (node (lf 1288046537603203086) (lf 113813078204559) (lf 1099011914909499570) (lf 14362001443)) (node (lf 15637815465) (lf 52232641470535) (lf 3326245) (lf 14362124374)) (node (lf 16443154581) (lf 6510321755) (lf 3440993) (lf 16443154581))) (node (node (lf 99516339658901) (lf 7047159881) (lf 8121032745) (lf 100065759117336)) (node (lf 15100780697) (lf 6510223377) (lf 1693419988130136120) (lf 15369355310)) (node (lf 15772115115) (lf 66526426882133) (lf 3424567) (lf 128657893703776)) (node (lf 101167352135846) (lf 1008927826794610844) (lf 3359083) (lf 101167352135846))))) (node (node (node (node (lf 548871) (lf 3825655849) (lf 6376087639) (lf 3285391)) (node (lf 30238650343447) (lf 13490512009) (lf 1049465172316979368) (lf 119856968712216)) (node (lf 123155772539024) (lf 114912858284177) (lf 7852630109) (lf 12483739702)) (node (lf 15906218125) (lf 66526426882073) (lf 3350935) (lf 15705350250))) (node (node (lf 1269903) (lf 102816351084699) (lf 1843417) (lf 3252619)) (node (lf 117659959279767) (lf 129207314784459) (lf 1941613) (lf 14631010394)) (node (lf 56628540203047) (lf 133605361361107) (lf 3350935) (lf 15033909344)) (node (lf 3288719401) (lf 119311441666201) (lf 3293511) (lf 3288719401))) (node (node (lf 25840603750407) (lf 11953940565911115726914) (lf 1876195) (lf 3408255)) (node (lf 12550643867) (lf 14832771277) (lf 1666395641519816786) (lf 123155906297886)) (node (lf 2751782921) (lf 14832836821) (lf 3244315) (lf 117661569302606)) (node (lf 1378164161560985618) (lf 12765570287405265141786) (lf 3424599) (lf 1378164161560985618))) (node (node (lf 10035389090457605750796) (lf 127008023060679) (lf 127558852821158) (lf 123154966773776)) (node (lf 10671579287) (lf 113813011087502) (lf 8121131093) (lf 15704342563)) (node (lf 163830319898658) (lf 12617996332616565440534) (lf 3309867) (lf 136353804124246)) (node (lf 31339772698647) (lf 123709890978005) (lf 3162467) (lf 31339772698647)))) (node (node (node (lf 1543626759) (lf 3825541145) (lf 6376054815) (lf 3457393)) (node (lf 47830836371475) (lf 15638012041) (lf 58830516477995) (lf 126454038577176)) (node (lf 811043) (lf 1008921229322191048) (lf 208914994790492) (lf 119858981978166)) (node (lf 26941189316623) (lf 66526963769417) (lf 3473729) (lf 16644874360))) (node (node (lf 1663131) (lf 12550750362) (lf 106993846205060452603936802) (lf 3473785)) (node (lf 10330573028832560988180) (lf 14698537163) (lf 130307900154029) (lf 15436316774)) (node (lf 88859811084653856798556166) (lf 133055538430163) (lf 3514795) (lf 15704997994)) (node (lf 3288719377) (lf 136904298930377) (lf 3244363) (lf 3288719377))) (node (node (lf 10671497359) (lf 1876173) (lf 1892455) (lf 3539327)) (node (lf 14698143899) (lf 1695823) (lf 134706483716307) (lf 128653464518686)) (node (lf 7046897705) (lf 1761367) (lf 3473695) (lf 15369617486)) (node (lf 133603213631667) (lf 120960977617050) (lf 3359067) (lf 133603213631667))) (node (node (lf 1812111379) (lf 126458200129735) (lf 1908841) (lf 128652524994576)) (node (lf 10671595673) (lf 53331750412361) (lf 134706483601589) (lf 12483674158)) (node (lf 129204361732267) (lf 118211661586583) (lf 3506479) (lf 126458467762266)) (node (lf 1396146674501730326) (lf 121510733389981) (lf 3408231) (lf 1396146674501730326)))) (node (node (node (lf 4764917767) (lf 11511308765289750265880) (lf 12986944728738600517712) (lf 3359091)) (node (lf 47832447049751) (lf 58829979623499) (lf 1630361895557480490) (lf 10604478494)) (node (lf 1876137) (lf 63227757764691) (lf 3162371) (lf 126456051843126)) (node (lf 1360113478899384334) (lf 103972048106303450790821912) (lf 3178821) (lf 133056611369066))) (node (node (lf 10537279629) (lf 21475295280) (lf 128658297356515) (lf 3219847)) (node (lf 14563877015) (lf 5436448843) (lf 7315529777) (lf 10603487262)) (node (lf 127005875314855) (lf 6241820755) (lf 3227913) (lf 14362001475)) (node (lf 97318524493969) (lf 1794139) (lf 3490127) (lf 97318524493969))) (node (node (lf 113810124972175) (lf 47834058006599) (lf 1612345848116297798) (lf 9663963152)) (node (lf 990878240020267148) (lf 12322848423588720590862) (lf 134156727894226) (lf 12214255651)) (node (lf 11342766217) (lf 52232775721031) (lf 3195173) (lf 136353267253326)) (node (lf 12148170901) (lf 1810525) (lf 3318163) (lf 12148170901))) (node (node (lf 3422773267) (lf 7047028807) (lf 66527500755017) (lf 86871619387416)) (node (lf 15100797081) (lf 5436465169) (lf 66527500640313) (lf 119858445107246)) (node (lf 12550791339) (lf 118211594469526) (lf 3309875) (lf 15033213024)) (node (lf 101717107859607) (lf 8265136760400524181660) (lf 3211625) (lf 101717107859607)))) (node (node (node (lf 109962438312073) (lf 136901614280857) (lf 1585320401457315920) (lf 3539315)) (node (lf 118209782210711) (lf 12175328519691929477186) (lf 129758144512202) (lf 1523868)) (node (lf 125356406571176) (lf 102157552558725185994768402) (lf 3260675) (lf 1523779)) (node (lf 96768768688270) (lf 123709622509769) (lf 3293509) (lf 96768768688270))) (node (node (lf 43431850270727) (lf 811075) (lf 827491) (lf 3441021)) (node (lf 155037179535378) (lf 7315628109) (lf 202317387923504) (lf 10603749406)) (node (lf 126456052383911) (lf 14564368595) (lf 3244303) (lf 15435874371)) (node (lf 97318323159184) (lf 52232909905995) (lf 3277139) (lf 97318323159184))) (node (node (lf 13892968591) (lf 98530627489893313900199942) (lf 128108608643271) (lf 9664225296)) (node (lf 1288081172555055126) (lf 114363102478534) (lf 133605831098546) (lf 14630469667)) (node (lf 15637881001) (lf 52232641470487) (lf 3162407) (lf 15369683030)) (node (lf 1098979476296319124) (lf 6241869909) (lf 3473761) (lf 1098979476296319124))) (node (node (lf 116560313385109) (lf 5973286921) (lf 108807751456828358694338600) (lf 12483493912)) (node (lf 15100780689) (lf 101553310987325458780586000) (lf 1693419987324829752) (lf 126455514972206)) (node (lf 1053944579064430763) (lf 53332287348809) (lf 3473719) (lf 133055940280416)) (node (lf 101167352135830) (lf 6510338139) (lf 3391851) (lf 101167352135830))))) (node (node (node (node (lf 1161964990027153414) (lf 3825655833) (lf 6376087631) (lf 3375473)) (node (lf 47830836387863) (lf 14564335817) (lf 1117020815994978472) (lf 123155503644696)) (node (lf 319523) (lf 123709085573265) (lf 958573) (lf 12214362166)) (node (lf 1062946280693907596) (lf 66526963769429) (lf 3375425) (lf 16241279077))) (node (node (lf 1400975) (lf 102816283967642) (lf 1843409) (lf 3375481)) (node (lf 1253401) (lf 14698520779) (lf 893035) (lf 15033663584)) (node (lf 56628003266567) (lf 133605361377491) (lf 3416479) (lf 1523813)) (node (lf 3288719401) (lf 136903762043033) (lf 3342663) (lf 3288719401))) (node (node (lf 43432789794823) (lf 1679561) (lf 1908965) (lf 3441023)) (node (lf 14698127515) (lf 15906513101) (lf 1666395641519816754) (lf 10604027934)) (node (lf 3825606697) (lf 16443449557) (lf 3326235) (lf 119860592590926)) (node (lf 102816619602099) (lf 121510733439179) (lf 3490135) (lf 102816619602099))) (node (node (lf 10035389090457605750792) (lf 127008023109831) (lf 1044962122311188646) (lf 9664503824)) (node (lf 10671579279) (lf 1712209) (lf 13724918087124272316500) (lf 16241279011)) (node (lf 163834346430498) (lf 119311441748167) (lf 3326251) (lf 123159932829786)) (node (lf 30239992635415) (lf 123709890977997) (lf 3309923) (lf 30239992635415)))) (node (node (node (lf 2617368583) (lf 8120639529) (lf 6375989279) (lf 3482023)) (node (lf 47832446984211) (lf 1663051) (lf 1630362445917470794) (lf 128653061865496)) (node (lf 160535408869410) (lf 1008921229187940496) (lf 3129438) (lf 123157516910646)) (node (lf 25841409253391) (lf 53332287234073) (lf 3506497) (lf 128658296356966))) (node (node (lf 1663147) (lf 102816283967642) (lf 106994141352965631956762658) (lf 3506553)) (node (lf 10330573028832560988168) (lf 15772278987) (lf 130307833233612) (lf 15704752234)) (node (lf 88859811120682653817520134) (lf 133055538446547) (lf 3547567) (lf 16241868914)) (node (lf 401449) (lf 136904298930329) (lf 3342667) (lf 401449))) (node (node (lf 11745239183) (lf 1876181) (lf 57731273482311) (lf 83572547584016)) (node (lf 120409073901723) (lf 43435743043599) (lf 134706483716275) (lf 133051511095326)) (node (lf 7046766601) (lf 52232775721043) (lf 3490079) (lf 126457662455886)) (node (lf 102266796671155) (lf 120960977551514) (lf 3391835) (lf 102266796671155))) (node (node (lf 1812127763) (lf 1646665) (lf 8121032807) (lf 133050571571216)) (node (lf 10671595665) (lf 5436465225) (lf 1103514964915290292) (lf 11677491246)) (node (lf 12550774955) (lf 118761685926086) (lf 3522863) (lf 128657491050586)) (node (lf 1396146124410372118) (lf 123709890928797) (lf 3424615) (lf 1396146124410372118)))) (node (node (node (lf 4765048839) (lf 101717107974297) (lf 12986944728738600517712) (lf 3391859)) (node (lf 100615985504407) (lf 58829979639883) (lf 130307900334283) (lf 1277987)) (node (lf 1482925) (lf 63228026216531) (lf 3187075) (lf 128655075131446)) (node (lf 1360112928808026126) (lf 123709622509781) (lf 3195205) (lf 136355146301546))) (node (node (lf 13758505101) (lf 581699) (lf 133056343867619) (lf 3375485)) (node (lf 1269787) (lf 6241755211) (lf 7047094321) (lf 95668115193886)) (node (lf 127005875364007) (lf 6241853525) (lf 3244301) (lf 14630469699)) (node (lf 97318457409704) (lf 52233044189259) (lf 3539279) (lf 97318457409704))) (node (node (lf 113811198713999) (lf 56630151028807) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 1302559) (lf 12322848423038629232654) (lf 134156727894194) (lf 1523747)) (node (lf 15637749927) (lf 52232775720983) (lf 3260709) (lf 119861129461846)) (node (lf 16443154611) (lf 53332555817045) (lf 3375457) (lf 16443154611))) (node (node (lf 5570256915) (lf 5973352521) (lf 66527500754985) (lf 10200834072)) (node (lf 15100797073) (lf 6510223437) (lf 1693419988130267224) (lf 123156980039726)) (node (lf 129205167055019) (lf 1777753) (lf 3359031) (lf 15369764960)) (node (lf 100617327796375) (lf 1008927827197329564) (lf 3309929) (lf 100617327796375)))) (node (node (node (lf 1171597) (lf 136901614182553) (lf 15101305041) (lf 3277173)) (node (lf 100066162573463) (lf 120410416455883) (lf 129758144512170) (lf 1278019)) (node (lf 1368103) (lf 102158438020455122562727954) (lf 3285391) (lf 13825949774)) (node (lf 96768768655502) (lf 136904298930391) (lf 3342661) (lf 96768768655502))) (node (node (lf 25840603766799) (lf 598083) (lf 860261) (lf 3473789)) (node (lf 10671595675) (lf 14027432139) (lf 202317119488048) (lf 113260301500446)) (node (lf 126456052433063) (lf 14832804051) (lf 3490065) (lf 15704342595)) (node (lf 1466419) (lf 12765570287955625001034) (lf 3342675) (lf 1466419))) (node (node (lf 113811198828687) (lf 98531217785703672605851654) (lf 128108608413863) (lf 113259361976336)) (node (lf 1288081172555055118) (lf 936862535504150670) (lf 2007157) (lf 15033172003)) (node (lf 15637749897) (lf 12617996333166656897094) (lf 3309863) (lf 126458199326806)) (node (lf 1499191) (lf 6241869901) (lf 3490145) (lf 1499191))) (node (node (lf 1237015) (lf 14027399367) (lf 136904835915977) (lf 10201096216)) (node (lf 15100747921) (lf 123709085573325) (lf 16712114409) (lf 128654538260526)) (node (lf 11879686315) (lf 66526963769431) (lf 3522871) (lf 136354475212896)) (node (lf 101167352037526) (lf 6510338135) (lf 3457387) (lf 101167352037526))))) (node (node (node (node (lf 1006706695) (lf 8120639543) (lf 6376087583) (lf 3408241)) (node (lf 47832447000599) (lf 15638077641) (lf 1925227) (lf 10201374744)) (node (lf 352291) (lf 123709085556881) (lf 958557) (lf 113261912113206)) (node (lf 1433647) (lf 53332287332377) (lf 3408193) (lf 16242221170))) (node (node (lf 1663119) (lf 12550815914) (lf 1859683) (lf 3424633)) (node (lf 48929945346057) (lf 15772262603) (lf 7315742797) (lf 1278053)) (node (lf 56628540137479) (lf 119861130461395) (lf 3449251) (lf 1876154)) (node (lf 3288719377) (lf 136904298930389) (lf 3162443) (lf 3288719377))) (node (node (lf 43433863667727) (lf 1745097) (lf 1941733) (lf 3473791)) (node (lf 120409073885339) (lf 15906611405) (lf 1666395641519685682) (lf 15369224222)) (node (lf 3288670217) (lf 16443482325) (lf 3359007) (lf 123159127523406)) (node (lf 133602945179827) (lf 120960977617098) (lf 3178841) (lf 133602945179827))) (node (node (lf 14027202705) (lf 117661570236615) (lf 127558852591782) (lf 15369109520)) (node (lf 10671546511) (lf 53331750412365) (lf 136905641320661) (lf 16643981347)) (node (lf 102816082665643) (lf 119311441748119) (lf 3359023) (lf 14630559834)) (node (lf 1396146674501828646) (lf 123709890977949) (lf 3342691) (lf 1396146674501828646)))) (node (node (node (lf 4764852231) (lf 8120639513) (lf 1843297) (lf 3506545)) (node (lf 30238650327047) (lf 50033081294923) (lf 1630362445917470762) (lf 133051108442136)) (node (lf 1417385) (lf 1728595) (lf 2040033) (lf 12214640694)) (node (lf 1360113478899417126) (lf 66526963769369) (lf 3522881) (lf 133056342933606))) (node (node (lf 909820593553129612) (lf 102816283967642) (lf 106994141370980030466244642) (lf 3539321)) (node (lf 10268893333) (lf 15772377291) (lf 130307430383788) (lf 16241623154)) (node (lf 100617059377319) (lf 1744981) (lf 3383707) (lf 16644522104)) (node (lf 401425) (lf 9150593986187843240088) (lf 3359055) (lf 401425))) (node (node (lf 13892722831) (lf 125358554317000) (lf 57731273482279) (lf 10470162448)) (node (lf 14698373275) (lf 12322848423588720623686) (lf 134706483585203) (lf 136350046027806)) (node (lf 11879653543) (lf 48934106587207) (lf 3522847) (lf 128656685744206)) (node (lf 133053390684339) (lf 990912328639266970) (lf 3473755) (lf 133053390684339))) (node (node (lf 3422740499) (lf 5436416071) (lf 7047274569) (lf 136349106503696)) (node (lf 15100797085) (lf 6510223439) (lf 1117027413064843444) (lf 113261375242286)) (node (lf 129205167038635) (lf 118761685926038) (lf 3162419) (lf 133055537627226)) (node (lf 101717107957927) (lf 123709890863261) (lf 3457383) (lf 101717107957927)))) (node (node (node (lf 9740205152083657170950) (lf 136901614297257) (lf 1585320401457348696) (lf 3424627)) (node (lf 118208171548823) (lf 12175256455500821782594) (lf 130307900137643) (lf 11678220334)) (node (lf 1876141) (lf 50033618214931) (lf 3195139) (lf 133053121708086)) (node (lf 97318524477583) (lf 136903762043093) (lf 3227973) (lf 136355683172466))) (node (node (lf 1171471) (lf 614467) (lf 133056612303075) (lf 3391869)) (node (lf 50029859659795) (lf 6241787981) (lf 202317388120144) (lf 100066161770526)) (node (lf 100067236446375) (lf 7852466261) (lf 3326221) (lf 15033172035)) (node (lf 97318457409680) (lf 51133398278171) (lf 3244369) (lf 97318457409680))) (node (node (lf 11745353871) (lf 56630687948871) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 17044242358287) (lf 114912858300615) (lf 134156727763122) (lf 13825064995)) (node (lf 12416589993) (lf 48934106488855) (lf 3309861) (lf 123159664394326)) (node (lf 16443187381) (lf 53332555817037) (lf 3408225) (lf 16443187381))) (node (node (lf 5570453523) (lf 7047094345) (lf 8121032777) (lf 95667712540696)) (node (lf 10537345169) (lf 6510223433) (lf 1693419988130267192) (lf 11677769774)) (node (lf 15772016811) (lf 53332287348821) (lf 3408183) (lf 126458870415456)) (node (lf 828762948696850582) (lf 1008927827197264028) (lf 3342697) (lf 828762948696850582)))) (node (node (node (lf 1400973) (lf 833265998702641304) (lf 1843421) (lf 3309941)) (node (lf 117658348617879) (lf 129206509478091) (lf 129758144315562) (lf 13825704014)) (node (lf 56628003282983) (lf 120410953392339) (lf 3293443) (lf 14362820694)) (node (lf 96218677297294) (lf 123709622509721) (lf 3162439) (lf 96218677297294))) (node (node (lf 43432789811215) (lf 630851) (lf 893029) (lf 3359103)) (node (lf 102815008792731) (lf 14832738507) (lf 1990771) (lf 117658348077086)) (node (lf 1384489) (lf 16443416787) (lf 3522833) (lf 16241279043)) (node (lf 63225610002451) (lf 12765570287955625000986) (lf 3359063) (lf 63225610002451))) (node (node (lf 1187857) (lf 118211393167559) (lf 127008828350631) (lf 117657408552976)) (node (lf 1288081172555022350) (lf 114363102478478) (lf 8121131123) (lf 1876003)) (node (lf 8560118009301034123400) (lf 12617996333166656897046) (lf 3326247) (lf 128657222615126)) (node (lf 31339772796967) (lf 6510321749) (lf 3514795) (lf 31339772796967))) (node (node (lf 17044108140563) (lf 14564270279) (lf 136904835915945) (lf 113259898847256)) (node (lf 123155906789520) (lf 114912858316945) (lf 16712016089) (lf 133052584837166)) (node (lf 15906218155) (lf 53332287348761) (lf 3211577) (lf 15435874405)) (node (lf 100617260679318) (lf 6510338127) (lf 3506539) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd23ccc32506d9 0x19523cdc6630356 0xb3a3cec1af0352 0x114a3cfc2ef07fe) (w 0xdba3d0c2350476 0x11523d1c1fb099e 0x93a3d2c1050216 0x9f416f47a7850a)) (q (w 0x1e7425e47a985c6 0x1eb601e81908f57 0x151a3d7c6410bd1 0x19042c245478c82) (w 0x1ece17f82de8f63 0x14b42c747b580aa 0x16323dcc2330f6f 0x1eee2a682330a56))) (q (q (w 0x16243dec6290c4d 0x189c31486088f7f 0x1f060d782328c4f 0x93a3e1c43108c1) (w 0x19042b343a38746 0x1f16200841a8acf 0x17523e3c46d09e9 0x192428647c98a8e)) (q (w 0x1f362a6852b0f97 0x18fc28647cf81be 0x1f4e31287d18a5e 0x17523eac6410c49) (w 0x190431f47d78c82 0x1f6e28685d50fb3 0x1ebc31247dd8836 0x11b43e384530fbf)))) (q (q (q (w 0x1f8e17c86508fc3 0x4342cd85d30aad 0x1f4c27c47e58486 0x1fa629485ee8fcf) (w 0x5440fd47eb88b2 0x1fbe3e987c68fdb 0x15d23f8c7d90c49 0xaa41e347d58faa)) (q (w 0x1fd63e984f68fe7 0xf1a3fbc1550909 0xaf43d347f9864a 0x18123fec2e10ff7) (w 0x12f431f87ff8c82 0x93a400c46d0a1a 0x153a401c2ff0606 0x177c29e48058a5a))) (q (q (w 0x63a403c60f0a7b 0x58411548098246 0x20360e581fa9017 0x89a407c5670c09) (w 0x6a411948118396 0x15a4306854a9027 0x205e1fe850c902b 0x7fa40cc25105c1)) (q (w 0x106a40dc459023a 0x1740ce481d85f2 0xfec1fe8754903f 0x1d5c20187649043) (w 0x1ff417148219042 0x208e01183cc8ffb 0x1eaa412c2ab05c6 0x100436047ab88da))))) (q (q (q (q (w 0x101c361482787f6 0x12f2413c8270eca 0x8cc20d84f389e6 0x20a62c285d50c0a) (w 0x20ae3aa82650ed5 0x3a22b7c6310add 0x81c0f3482d8136 0xdbc1a284d2905f)) (q (w 0x75c27748318642 0x69423c84b883af 0x9f41428370834b 0x20d63ff85e89067) (w 0x189c25c4837896e 0x20c06f483989f6 0x20f60e881cc9077 0x152c29485690325))) (q (q (w 0x4d4231483f81be 0x210e02b86e89083 0x1634422c5df0bb9 0x212630685b0908f) (w 0x15ac2d9c5df0b65 0x149e29385789097 0x1b022bcc7c90831 0x19042e5484d8806)) (q (w 0x1c82428c5d5109f 0x1672429c0c3018a 0x156412188558a46 0x216613282da90af) (w 0xe8a42dc6450a19 0x10243aa43a38732 0x14a42b4485d880a 0x218602c874690bf)))) (q (q (q (w 0x218e1ff84090ead 0x93a432c20103d5 0x102c3a1486785fa 0x102435f48698d7a) (w 0x15d2434c869081a 0x21b62c2886b8c82 0x18a42e1486f83d6 0x16fa439c54910e3)) (q (w 0x14b430848758c82 0x163e2c78877897a 0x191a43cc7d10b09 0x14342b4887b8c1a) (w 0x15b243ec1930ad3 0x22060c9887f8a5a 0x1d8a441c1690335 0x7fa442c709040e))) (q (q (w 0xdf438c4887826a 0x1752444c70d0e12 0x18e431b488b90ea 0x14ae295854c911b) (w 0x153638682070ef9 0x4342bf86330aa5 0x224610c81fa911f 0x15c2449c05d0335)) (q (w 0x14762aa81c30a3a 0x90a44ac75b0235 0x148c2ac48978b26 0x16c0cf4523821a) (w 0x226615583cc8ab3 0x226e20583fd0d85 0x2276221844909a9 0xf4444fc36b05c5)))))) (q (q (q (q (q (w 0x8a401482269143 0x22963ed84189147 0x1752453c025045d 0x1c7a454c1930ace) (w 0x1bd2455c72307fa 0x15c07448ad82e6 0x22c60ba849e915f 0x1272459c1bd0451)) (q (w 0xff420c48b58862 0x22e632085ae916f 0x18e42e648bb8baa 0x22fe12f82e0917b) (w 0x1bc22a5c8490a95 0xb6a460c6b50816 0x1d6a461c2e1004e 0x1ad2462c6c70816))) (q (q (w 0x1afa463c6ef081a 0x101c3aa484d909a 0xf1a426c84d0816 0x4d40cf48c98556) (w 0x1daa466c02d1197 0x1dc2467c78f062a 0x115a468c6cf080e 0x10343a948d388da)) (q (w 0x102c3b148d58d9e 0x1eec06f48d78d9e 0x223e44782128f77 0x226c3ab84010d7d) (w 0x1ddc20086c89137 0x236e21486ca91b3 0x10a43bc48dd8d9a 0x2374200877b11bf)))) (q (q (q (w 0x1b1c200877491c3 0x110c22484d291c7 0x239e0b9819a91cb 0x177c32448e980b6) (w 0x23b6294860a91d7 0x23be378837d0e01 0x23c622382c5095d 0x23ce12382490619)) (q (w 0x189447ac6410bf1 0x23e60d3823291ef 0x185a47dc80f0971 0x190430946178c52) (w 0x17e63d885f891fb 0x1daa296c52d0c35 0x18123d8c70b0246 0xb9417048ff91fa))) (q (q (w 0x240e0e882289203 0x1d92482c2290e3d 0x144a483c747080a 0x142a889098c62) (w 0x137c367490b821a 0x243e31c8614921b 0x7a2488c8fd0c49 0x18942bb84f906aa)) (q (w 0x184c30a852f0a4a 0x7a43ea84f886ab 0xd54263835b069a 0xd6e08e845886ab) (w 0x149630a86390bd5 0x120fbc1bd03ed 0x9aa289c5150a26 0x137c263451584fa))))) (q (q (q (q (w 0xb8c28a82de8a5f 0x81410386908a2b 0x17ae10386e88aef 0x184e3bd83ff0ea1) (w 0x185638683ff0e0d 0x241c1fd83ff0e89 0x241e09184588fab 0x128221ac4430869)) (q (w 0xb8a489c0290056 0x9c25049158552 0xff43a14917804a 0x81c11949198e8e) (w 0x247623684fa9237 0x162a2d7c7ff0b5d 0x100435e45298a52 0x103436147ff87fe))) (q (q (w 0xaa43ffc7ff0e8e 0x5840cf491f904e 0x14a6294860a9243 0xdc0c849238466) (w 0x1c3420086b6924b 0x24a606583d0924f 0x7a248cc8631231 0x100435a492b90da)) (q (w 0x1004365492d8dea 0x18342fe492f8ef2 0x24c60a7819a8bfb 0x6422fdc6390bf5) (w 0x16430a480f901e 0x1c741ff87229267 0x24de066822e926b 0x1c8a49cc12303cd)))) (q (q (q (w 0x1daa49dc72107f6 0x1d3249ec77707f6 0x16e249fc77707fe 0x169a2dcc5930c62) (w 0x21c34245a78c62 0x250e3ce84b89283 0xf324a2c8750c09 0xe541274947883e)) (q (w 0x25261b9836f04be 0xe6c4a5c25f06e1 0x253e19283d0929b 0x17b24a8c4a50975) (w 0x23ec0c949538c52 0x1fb63f6813891f7 0xb8a4aac42505bd 0xf941e6495784ca))) (q (q (w 0x256e01182de92b3 0xf1a4aec3e5049d 0xd0c127495f87ca 0x258e02e82de92c3) (w 0x10a42be852d0991 0x9fc1b7452d83da 0x259e15f83ca92cb 0x93a4b4c1150375)) (q (w 0x93a4b5c3950736 0xcf412743ab8756 0x25be029879c92db 0x13e24b8c3e312b9) (w 0x6da4b9c4df0706 0xdb20dbc1b9021e 0x17f424841b985ae 0x219e180886685af))))))) (q (q (q (q (q (q (w 0x642407c80f0975 0x174171497590be 0x15b643b856c92ef 0x1da243bc7ed03fd) (w 0x164a4bcc74b080a 0x242612180051212 0x25ee3a984050ee1 0x25f633f84050d05)) (q (w 0x1d0a4bfc1cb03fd 0x217642e87450806 0x19724c0c1cb045d 0x1bc24c1c65f0812) (w 0x1bca4c2c6ef0812 0x19da4c3c6f10806 0x1a2a4c4c6e9040a 0x7b44c482050246))) (q (q (w 0x110c219498983d2 0x1d3c1ff87788867 0x1bbc1ff86f49317 0xfd412483f6931b) (w 0xfde2ef860e87eb 0x134a4c7c32506dd 0xaa416d4991868e 0x95c37788671327)) (q (w 0x94437c84310df6 0x25964b28372932b 0x1ba44cbc03d0cad 0x147628e810c9333) (w 0xb2616182c900d1 0x266e0d0819b0f39 0x36a4b3c96707a1 0x136a4cec40b010a)))) (q (q (q (w 0x117c21a499f8396 0x1f9e26f87e69343 0x190a4d1c7db082d 0x14341de89a5917a) (w 0x26a61fd83d9134f 0x119a4d5c28f1211 0xf1a4d6c28704fa 0x8a24d7c3cb0056)) (q (w 0x129424649b1819a 0x6e141801a9367 0x2422445c88b0835 0x4a2188c3170622) (w 0xc5e22c845308e2 0x89a1d3c3a70755 0x9941b943ab83aa 0x26de1ec83c0936b))) (q (q (w 0x256a498c931033d 0x160c2d6495b8056 0x26e600282990a42 0x26ee33b820f09f5) (w 0x13ea4dec05305c1 0xfdc2ee47d38fa6 0x11c40d684b887ef 0x166c2e98557021a)) (q (w 0x18d428583370486 0x72c26a49bf8c0a 0x270e15582de9383 0x2716207892d00a6) (w 0x271e23782f7096d 0x8ca4e4c0ed0d2d 0x16140d684b90296 0x271437949cb8c0a))))) (q (q (q (q (w 0x26fc20b89c587f6 0x166c23d824307be 0x155c31985d30be6 0x1bbc32a810d0aa6) (w 0xbbc17a82f905ee 0x1bb425c84bb05ca 0x144427886f70da2 0x272c30285d5081e)) (q (w 0x43419b8856939b 0x1b4437689cb082e 0xbdc17a85d50dee 0x19544e286350a16) (w 0xb9417786ef05f2 0x103c4e4892c90af 0x271442b8418938b 0x215e2ea89cd0f3a))) (q (q (w 0x36a4e2c4e70909 0xbbc25b47cd8f9a 0x26060bc89809393 0x106a4e5c2eb0835) (w 0x19042ea89cd85de 0x1a5a4e7c50d0c7e 0x23ac2e249d181a6 0x105a475c3610a1a)) (q (w 0x142c31b86390bae 0x190c28645d787b2 0x27561ec89a293a7 0x275e20b83f7096d) (w 0x143431b86390c85 0x167412146378a16 0x27660e588a28b3b 0x21ec2f749db8dd6)))) (q (q (q (w 0x11b443dc4530a1a 0x277e04c867693bb 0x27524f0c1cb0dd5 0x120c28049e387f6) (w 0x27960e6883d0222 0x120c28080b1043d 0x27940e484af021e 0x139c1cb84d706de)) (q (w 0x17ac27b49e58492 0x114c2f486410c4a 0x11b40bf84a1084e 0xd141b68251095e) (w 0x1bec12486f909ba 0x114c3ef84fa93cf 0x15d23efc6fb08da 0x16407445758fae))) (q (q (w 0xdcc12887de8faf 0x16417149e98412 0x19dc4f48369013a 0x109c37483750732) (w 0x14324f4c9e709a6 0x27b630689eb8c8e 0xfec4eec9dd0df5 0x10624f7c36d04a2)) (q (w 0x27a44f749f185ca 0x1c044f384d3084e 0x1bcc4ed86f913ca 0x15ec2f581e893d3) (w 0x11b422985ef0c1a 0x15ee03e86fb0dd2 0x15ea41bc83708a5 0x25ac4a4836d04a2)))))) (q (q (q (q (q (w 0x109c0de89e90dea 0x1c044f384d309ae 0x92437c89db13ca 0x143c027830c8af7) (w 0x9ac16d82e30492 0x279604980de93b7 0x12dc305c9ed0c15 0x276c380846d13cf)) (q (w 0x261c13582db05ca 0x15ee37d84a30af6 0x1bd44edc405139d 0x1be41b6837512d6) (w 0x1f6442b49e98492 0x215e1ec88a48fb3 0x27ce20289ef85de 0x27cc4fac50f0de9))) (q (q (w 0x27e62ef85c493ef 0x2772475c09311d5 0x27f626989fb884e 0x5fc250842710f5) (w 0x92437c84af08da 0x1c0412b86ef080a 0x9a44f486f113ee 0x1bec379857b0dde)) (q (w 0x27a607980a08af7 0xf444fbc0c50d2d 0xab4134457b8af6 0x1fbc37d49ff86da) (w 0x8401589d09403 0x125426983470692 0x189c25b44958af6 0x16442be457b8f8e)))) (q (q (q (w 0x14340f4864b0c4f 0x280e10c850093a3 0xb94502c7db0825 0x1f663ec850c940f) (w 0x1fd2504c3d90946 0x89c37547f58bd6 0x118c0fa8136844f 0x12ba505c431138a)) (q (w 0x9241b78a0b021e 0x134c26d83450df2 0x99a505c4950862 0x28362508461055a) (w 0x10c4087817f138a 0x1be41248a0b095e 0x125624a843109a6 0x10624e2c26906d9))) (q (q (w 0x271c4df4a0b85de 0x268c31f86410c0a 0x1bdc36886ed0a1a 0xdd41b64a0f8df6) (w 0x284e13582da9423 0x128c1ec83fb141d 0x1be424a824f0562 0x285617784ba941f)) (q (w 0x1434203896f0d69 0x183430286470972 0x114c2f485ef0c82 0x109c287870108da) (w 0x94437d80250942 0x13ba2f4c2db05be 0x17be37c81d50a1e 0xdd412b836f0de1))))) (q (q (q (q (w 0x18942f684fb08a6 0x191403e86410c52 0x17ac28689d10c7e 0x1c044f0846d0dd2) (w 0x17bc26984270a1e 0x1bbc20286fb037a 0xb1450786f50bd2 0x125437c824f0582)) (q (w 0x13743fa45ef8946 0x4e40fc47f588da 0x75c27781110fea 0x17bc26b850f0e02) (w 0x128c2f486ef080a 0x93c37d82c50582 0x283c37a86f9092a 0x17be1e386f28bd3))) (q (q (w 0x93c16382c10bd2 0x7322f4c6f9092a 0x11fc231813302f2 0x12840ea811b09de) (w 0x17a421884d309b6 0x125412782c10956 0xbe420c44958df2 0x13c32086550baa)) (q (w 0x12ae16f850d0c7e 0xd722f4c8510831 0xbbc12b84b7128a 0x1bd41fd8a088feb) (w 0xff4445835c90a3 0xa4250488b85de 0xb0416383cd0996 0x1bcc37c8323049e)))) (q (q (q (w 0x36a4a2c49510a2 0x153c35a896f8126 0x192c34b85910182 0x2d41fe86e90a1a) (w 0x1bc416082c7079a 0xc8c12786f5064a 0x1be424a88510de6 0x19dc1ba89451406)) (q (w 0x10bc41b846b06fe 0x90c2cd85d30bca 0xc3c445837b06ee 0x1b4425f84870dda) (w 0x1bbc17782570dee 0xb0416282b11426 0x1be4191824f0dea 0x214437983250de2))) (q (q (w 0x153e25186fb092a 0x11b43fa8a130ddd 0xb142a7870111de 0x1bc412783fd0582) (w 0x214437983250646 0xc3c25186f90dea 0x143c2a7c6fb092a 0x1ba410487d28feb)) (q (w 0x12e4203860a90a3 0x13c02c879d0d6a 0x3f433b488b85be 0x13ec3ce820f128b) (w 0x280e30286250972 0x1e74504c0fb0d2d 0x18fc32086050972 0x222c37784050a1a)))))))) (q (q (q (q (q (q (q (w 0x1bec23683250de6 0x178c31885929117 0xbb4271842f0486 0x17c425b87c708a6) (w 0x19042ef86050c4a 0x11b41ae85bf0b8a 0x10bc41b45bf84ae 0x19542e982f30bca)) (q (w 0x90c33b80fd0b36 0x16fc1c083790706 0x284c377898504ae 0xb04162888b0de2) (w 0x1bdc36886ed0562 0xc3c2518487097e 0x1c04236854f092a 0x284a2dfc6fb0fea))) (q (q (w 0x12541278321055a 0x280a2e2c6f90b7e 0x1a5a41bc35d10ea 0x21d61c1867701f2) (w 0x17143778257106e 0xc844c386f108da 0x16fc37c824f0646 0x1bec2a787f50e02)) (q (w 0x153e2518495061e 0x128c23682e513cd 0xc8c19089870a9e 0x125437c85bf049e) (w 0x153e37d87f50e02 0x114a2dfc5d30c3d 0x7bc41e45c588da 0x4cc23141ef8a02)))) (q (q (q (w 0x135241bc47f0feb 0x175a445c4e9038e 0xa41e645d787f6 0x12842eb86f3141f) (w 0xcfc12782c1058e 0x125425186f909ba 0x7ba2ebc54f0862 0x1184231836502f2)) (q (w 0x1bbc17789d708d6 0xb0416288590942 0x128c37c824f064e 0x153c21885d709aa) (w 0x16fc2d141ef892a 0xbdc009825d09ca 0x142c1ae835f05de 0x175431a85c10826))) (q (q (w 0x172c2e686410c72 0x5fc250828d077a 0xcbc19084af0de2 0xfec1ec81ef0492) (w 0x1be437b86ed0766 0x125418784a3097e 0x13c42a784310896 0x16fe50784a083df)) (q (w 0xc8c12782c1058e 0x7bc37984310b83 0x27d437c84950a9e 0x165e2cb824283df) (w 0x1bbc2ebc2ef1149 0xc9c16082c510b2 0xfec1d9854f049e 0x275e24a86f907b2))))) (q (q (q (q (w 0x166412182f50831 0x142c272861d0c06 0x172c32085d50c6a 0xdec250828d077a) (w 0xc8425786f102fe 0xf644eb8249065e 0x12fc37b86ed07f6 0x153c218830f0946)) (q (w 0x1be424a81ef09e2 0x170437941ef93ea 0x125437c81ef0b83 0x28320f7c54f0862) (w 0x172e087817f090a 0x11a24ebc26708c1 0x1baa3fbc4610fee 0xb042508a0d82f2))) (q (q (w 0x125437c8321049e 0xc9c24a4a0f8862 0x285e2a78a0f0766 0x285c12485cb095d) (w 0x153c37c8431141e 0x125437c85c103de 0x1ad20f7c54f0862 0x195401b80530f9e)) (q (w 0x106417282f905be 0x143431f86410baa 0x1f414f83fb07b2 0x14e4f1837506de) (w 0x27141ba89db0ddd 0x14e37c824f00a6 0x1924207898d0a19 0xdd420985dd0bbe)))) (q (q (q (w 0x1bbc4c689c505de 0xf1c1e982c312b6 0x14c37989670546 0x27d437c824f081e) (w 0x19042ea88b680a7 0x143417284958c7e 0x1bc41fe829f1426 0x26ac04683628a9f)) (q (w 0x10bc22c81270622 0x90c2cd85d30bca 0x104c3cf837b06ee 0x17542e185ed0b62) (w 0x191c32086290c1a 0x95c1fe863f0c8a 0x1bbc046c50d05de 0x1bdc36886ed0a9e))) (q (q (w 0x1be412782b1090e 0x1bc41fe86e90df6 0x125428645c187b2 0xb0c50986ef05de) (w 0x1bcc15183c707a6 0x1be412783fd0b82 0xa7c50944958de2 0x27d22e0c24f10ce)) (q (w 0x125602984bf092a 0x1bcc2e5c2a312bd 0xc5c00684588c93 0x174c2f2855d085e) (w 0xdec1bb82430b36 0x17b42d8841305a6 0x1904314860d0baa 0x1bb431f86450c8e)))))) (q (q (q (q (q (w 0x95c1fe86f70da2 0x554241431785de 0x1bbc18b850c8abb 0xac424384bf0a9e) (w 0x1bc41fe81dd0df6 0x205c378454f87b2 0xb0c50986ef062e 0x1bcc15183c707a6)) (q (w 0xac424384bf0a9e 0x14c37886f9049e 0x27d424a81dd0df6 0x1bb404686e880a7) (w 0x1ff2046c6f70da2 0x114c128836d004a 0x143432286290bda 0x126c213849f0df2))) (q (q (w 0x7bc37c824f053e 0x1bd4380846d07f6 0x1bcc0148966862f 0x7bc14f849f062e) (w 0x90a18bc6f9049e 0x174c12a84958b36 0x434213855708a6 0x1374271814509a6)) (q (w 0x183c3e384fb097a 0x17742ef862d0be2 0x516177846d0826 0xf6437982a3078d) (w 0x27141ba814507a6 0x1bd418b86ef131a 0x1bec37b86d10dda 0x1c0437c824f0562)))) (q (q (q (w 0x101c286431780a6 0x166e01282de8a9f 0x177614f82fd093e 0x8242a787f109f5) (w 0x18b621384d28413 0x134c26d81d509dd 0x1c0410787de8fe3 0x1f7e37c87f1084e)) (q (w 0x4a412188550abd 0x13ec22a84e30422 0x18a431285ed0f8e 0x153c31f86450c82) (w 0x1b4437686b50412 0x109c380846d0dee 0x2142094c6f90fe2 0x9641b981290136))) (q (q (w 0x10143ef825104aa 0x192437d870108da 0x27141ba839f0cee 0x7bc18b85dd0dde) (w 0x14c37c824f0562 0xa7c5038a128253 0x23bc1ec81450dde 0xac437b86d10dda)) (q (w 0x1bc420186fb0e02 0x1bbc12b887a8413 0x100c10486f50b82 0x1bec380846d049e) (w 0x1be402987f1084e 0x512104c1290de2 0x1bd4377898511de 0xf4c16183e51426))))) (q (q (q (q (w 0x82437982a3078e 0x1bdc36886ed0252 0x1be412782b10df6 0x90a029c0530e02) (w 0x127a094c31d0b72 0xe5c0a2c9ff141a 0x8462ef85d08413 0x261c50982e510ad)) (q (w 0x23212cc6f50766 0x1bbc12b879f051e 0x12fc37581cb04b2 0x16c437a83d9090e) (w 0x1bc428686470c1a 0x2361d989870df6 0xbd422984b1137d 0x268c20c837b069e))) (q (q (w 0x17b431f86410baa 0xef428686450c52 0x18e42e6808d051a 0x1bd41ec850d0c86) (w 0x261c37b86d10dda 0x143c37d86f10766 0x134c21381ef0412 0x23602984e709ae)) (q (w 0xf42104c0cf07a1 0xe5c4ff849f0052 0xa3e11186ea84b3 0x16c218bc49f07a2) (w 0x95c3cf84b193da 0xc5c14682a90dde 0x1bc41fe84e709ae 0x1bcc28786f504b2)))) (q (q (q (w 0x14c37d81ef011a 0x96604981e8811b 0x27122a7c9ff0935 0x157e4c68985072a) (w 0x17ac0f4835709f5 0x18942be89e10dd2 0x18fc32586410b22 0x1bec4ee846d0a1a)) (q (w 0x234380857d837a 0x134c21384d70de2 0x17464d186f48b73 0x12742eec02d0935) (w 0x12a41ee850a8c93 0x18c431a85930486 0xe0431f85e30c82 0x15f4500850d085e))) (q (q (w 0x12fc37b86d10dda 0x4740fc457d890e 0x13dc22a82010bd6 0x190431486250bda) (w 0x109c286863f0c8a 0xcbc236857d09b6 0x137437d808d0e02 0x164e37885b900a6)) (q (w 0x136a2a7c4cd0a9d 0x9444fe854f13f6 0x14c0f7839506da 0x5122a7c08d0e02) (w 0xdd44ea414583de 0x164c2a786f5028a 0x17ac10789de828b 0x11cc17381288a9f))))))) (q (q (q (q (q (q (w 0xd7422982cf00e2 0x170c2f685b106c2 0x191432386290c1a 0xc5a094c50d04ae) (w 0x12c416743178552 0xbcc50486548963 0x1bec12b84b10b27 0x1bdc37681288963)) (q (w 0x1c04029832f097e 0x51437d828d011a 0x136c147849c8253 0x1bd44778129084e) (w 0x1fcc14686ef0962 0x16e41a383c70796 0x1bcc046805303de 0x2712046c6f1028a))) (q (q (w 0xabc1e341298fe6 0x1bcc04689c50686 0x7bc18b8053028a 0xa3e26b81450de6) (w 0xa3c1a283470251 0x14c0a286f3011a 0x1fcc1f186f4811b 0x4a6378898707fa)) (q (w 0x27fc24f802512a9 0x4a62af8129072a 0xfec37982a91251 0x157c09486f5125a) (w 0x14e02981ef011a 0x23628689a5077d 0x1e7a094c9dd0e01 0x9941b6414584ae)))) (q (q (q (w 0x22d421885dc851f 0x14e0f78053062f 0x16c41dfc25105a5 0x191c03e860d06e2) (w 0x8ca258c50d0f9e 0x3ec4a1455f840a 0xef42be86970a06 0x190431c86050b9a)) (q (w 0x11b4286863f0c86 0x126c146850f0e02 0x1bec18781ef09a2 0x1be4127832f0de6) (w 0x143c094457d80a6 0x16c637d82570253 0x16e617283050f55 0x284c2e1c02705c1))) (q (q (w 0x190412886050b72 0x1434380863f13ba 0x1bc42d886ef0a1e 0x135421389870df6) (w 0x1be4127833f0afa 0x15f64c386f100a6 0x75a276c44909d9 0x112427741d78892)) (q (w 0x120e222848289df 0x12ba242c4450909 0x111c25644af888e 0xa6e11b829a895b) (w 0xa5a14cc2370531 0x41c0b24297846e 0x11ee21e847a82cb 0x70a272c44109c9))))) (q (q (q (q (w 0x4240e041c38212 0xc7611c831c8383 0x58a18dc2390635 0x4140964163820e) (w 0x4ae082812a825b 0x96a12ec23504b9 0x42c216425b846a 0x10ae085842a885b)) (q (w 0x20ea217c10b085d 0x24cc49345b18802 0x17361fd89b68b73 0x242a2eec2371371) (w 0x8e418845ed820e 0x147e28f80048623 0x12290c5210009 0x146400245178a2e))) (q (q (w 0x1628d80048a33 0x43228dc5510219 0x155408645518aa6 0x4362ab810c8aa7) (w 0x90a2aac5950485 0x192c28642438b32 0x15062ef85408a1b 0x178a29fc5910a7d)) (q (w 0x18c42cf45578c62 0x156e318855a8b23 0x16a22b0c6310ac1 0x18cc28b45958c66) (w 0x154631985508a2f 0x14ca2aac6330aa9 0x188c28c45338c46 0x165e31185968a33)))) (q (q (q (w 0x154a002c6030009 0x180c12145538c06 0x16662e985a28487 0x125228fc5d30a3d) (w 0x160c29b44958ba6 0x15162c185448a6f 0x16022b2c5830ac9 0x160c29045818b06)) (q (w 0x10b611d842c8a43 0x10ba215c23b0855 0x10ec216442f8476 0x10ae21d842a885b) (w 0x10da217c43b085d 0x102c4b744378886 0x167e20588ea8b07 0x93c19083230af9))) (q (q (w 0x12522bec6f900a6 0xd742d1c38106f2 0x216c21788710bca 0x1bdc287870113ba) (w 0xc3c24384bf0dda 0x95c029857d0562 0x261c37885c10dde 0x15f412486fb0df2)) (q (w 0x174e02c82de8b53 0x1bbc35a82fd053e 0x1eaa2efc405080e 0x126a2f1c2e5060e) (w 0x26fa301c4d1054e 0x13ec27b85050a0e 0x94412a83710a9e 0x180c26a842713ba)))))) (q (q (q (q (q (w 0xac436886ed0dee 0x216c3de87d108da 0x26ea12ac6fb0bbe 0xb6a306c375073e) (w 0xa7c4ee862384a2 0x95426a86ef084e 0x216c3de860d0c06 0x27ac47685e308da)) (q (w 0x17aa12ac5df0df6 0x75c27b854f0f46 0x1ef4306825509ba 0x143c380846d10b6) (w 0x177c0f782490df6 0x1bcc2d4857d00a6 0x126c213812884ab 0x126c4ca89850546))) (q (q (w 0xc9415186f10b82 0x14c0f786f904aa 0xc5a094c57d0492 0x20f2094c12903de) (w 0x8c427b425583e2 0x1f4447686250972 0x189c4c4457d93d6 0x25c27b86e90c5e)) (q (w 0x1ad403e854f0136 0x15f44c384071062 0x6f426e846d094a 0x143c26d84d30e02) (w 0x1be412786fb0866 0x16a609486fd0de6 0x12e41c189450f39 0x27ac3e888ed1406)))) (q (q (q (w 0x143c38084a508da 0x16a419086f1130e 0x93c09486fd0df6 0xf8c4d745a98df2) (w 0x1be412785a90646 0x170614a89a68b53 0x1f922efc20f0465 0x12ea239c47308ea)) (q (w 0x147c2b946038c16 0x153c08e81fc8ae7 0x13ec22b82010bd6 0xc9c2ce827504de) (w 0x12dc25c81ad0a46 0x181431287e909c6 0x1bdc3e889eb0afa 0x17ae23686d10dda))) (q (q (w 0xbf402c82a105bd 0x101420386ef0d6a 0x1c043f884a50bd6 0x10cc37c86f30a1e) (w 0x92409486fd0df6 0x182a2f5c5a90562 0x178e17e85e3130a 0x12e42d181ad0219)) (q (w 0x1bdc3e886051406 0x284a305c6d10dda 0x2614305460d853a 0x11b437885e30c1a) (w 0x1fc438084a5064a 0x92415885eb0a1e 0x1bec21986f90b52 0x26422d4c1290dfa))))) (q (q (q (q (w 0xcfc26d45e3867a 0x17f44f545eb89aa 0x1bca306c6fd1366 0x26142028321135e) (w 0xc844c346298dde 0xfb434b46318646 0x1374235857c87db 0x183421384d313ae)) (q (w 0x18ce37e84a50e02 0x17fc2d98593059d 0x118a2c9c6fd1366 0x15f4374846b03ea) (w 0x13740de807d13a2 0x164c21385eb09a6 0xdb41b782510a9e 0x26bc37982950c66))) (q (q (w 0xfb4252850f0e02 0x16a437c824f0dde 0x18322a7c1290dfa 0x99c3fb4593884e) (w 0xc8437982950b26 0x1bbc28786f90646 0x164e09486fd0b52 0x1bcc1ca82950c65)) (q (w 0xfb42c989af0a9e 0x16a409486fd0dde 0x153e28786f9049e 0xb94182879d0975) (w 0x24404585208b27 0x16435a463381be 0xdc23b859d0c66 0xa3414982df0c16)))) (q (q (q (w 0xcbc36886ed0dee 0x1f2c295850f0e02 0x12943e886050b26 0x15f423c85228b27) (w 0x10b426985e709ba 0x12fc36886f7084e 0xa342c985ee8c17 0xa3c378860b0c1a)) (q (w 0x12941f687010896 0xc422c9c50f0dfa 0xd741b086b50122 0x94402c84770526) (w 0xb6c16f84fb0de6 0xa343128871078e 0x109c30687d110b6 0x1bc433b84d3041e))) (q (q (w 0xe5421083a9068a 0x1bdc1f6859306ea 0x1bf428787010da2 0x123c0b082268527) (w 0x17f4252842709a2 0xd72113c6fd13d6 0x89c3fb825110ea 0xc84378885b10e2)) (q (w 0x16a42a78293061e 0x143c38086f9049e 0xfb431441298252 0xf8c1478986844f) (w 0x23244c342938686 0xea41ca828e8753 0x4a431882270526 0x4a637c824f0b52))))))))) (q (q (q (q (q (q (q (q (w 0x8ca113c30f0c59 0x1e74107829390f2 0x1a5c07c80fb0cee 0xfb628783a98e02) (w 0x108611987bf09f5 0x119a2a7c5210b79 0x12943014593823a 0x180e14b848c8bdf)) (q (w 0xbf4132805905c1 0x101420386ef0d6a 0x2612305c6f3130e 0xaf417e83c7064a) (w 0xa742e9462987ca 0xf1a2e9c8c1130a 0x18a42e98325054a 0x4a41f6860b07ca))) (q (q (w 0x212416a41298b52 0x174e0bf84ae8b53 0x18a624d860b8942 0xf322fac4950be9) (w 0x23dc4d9462d8552 0x18c626f84290f8e 0x26ba319c0cd0799 0x3bc34b4639863e)) (q (w 0x18fe37984070d6a 0x190602c84251385 0x18fc31c88c1130a 0x107c37c824f0752) (w 0x18fe25487e48753 0x972321c4a5096d 0xea2322c5210b4a 0xaa431443a98a1e)))) (q (q (q (w 0x192e187836e8c8f 0x19da2c7c58f0465 0x3ec07c879d0bbe 0x1bae08e84628bbf) (w 0x142a3d1c2ef1409 0x1e7441447ab894a 0xe3c34b867701ee 0x1f2c3e888450836)) (q (w 0xdb23dfc70105de 0x109c26247df8656 0x20c621887f0902f 0xdc241dc4310935) (w 0xad4167483d8132 0x2c2904851856e 0x944230485585a6 0xd84038831c90af))) (q (q (w 0x21542de487586ba 0xd741b08071063a 0x94e175825310f7 0x16ec029826d0485) (w 0x1bdc1ae8875061e 0x14a121c6ff0dda 0x14e37c824f0646 0xc6a2ddc1bd102d)) (q (w 0xc6e26284c300ee 0xb3a40bc0c50799 0xc944d7429b8536 0x205e157881690eb) (w 0x123245bc25106e1 0x17da460c2bb056a 0xa8c02948eb8a46 0x23de423841680a7))))) (q (q (q (q (w 0x131418d80770a9d 0x137c3d540778986 0x1eae15783cc8637 0x9142574927819e) (w 0x20ec25081ef02fe 0xa0423141ef8862 0x15e406d492988d2 0x24ce2c282328af3)) (q (w 0x5e44a1c0c30455 0x25563e186fa928b 0x1bd438085df0d2d 0x177e28687b70f7e) (w 0x1efe17484a9096d 0x257e12382630fbd 0x7e2325c07d0c95 0xfa4127496f8396))) (q (q (w 0xb1c2e9498787d6 0x1eaa2e9c49b0942 0x264635a86970182 0x26444cac3d30bad) (w 0x169c44b49918dea 0x95c15a89a58536 0xcd4177814506f6 0x26464c886f2828b)) (q (w 0xf842fac5f508f5 0x106c0a4827907be 0x211425b84bb0832 0x269e4f587cb11da) (w 0x269a4d5c5af0975 0x1bdc22582ef094a 0x1bf42ef84f10dda 0x130c281848c936f)))) (q (q (q (w 0xf2c1e6830f051a 0x211450586970182 0x274c3e586170bf6 0x26dc37d842910b6) (w 0x1bfc37e86b50de6 0x118a246c9910dea 0x7440e74991826e 0x12324dcc1ff03fa)) (q (w 0xefa246c6f5132a 0xefe0748371006e 0xd8a3fdc33b0ff5 0x93a4ddc3190116) (w 0x130a4e1c3a1072e 0x169c215829b069e 0xdec28188970aae 0x12a43e2841906ee))) (q (q (w 0x269c30b8849108a 0xbbc42d89eb0f96 0x1f1623e8460869f 0xa8c3cf824f04a2) (w 0x1da4eac49b051a 0xf7c28189d5084e 0x211425180450832 0x269c25886171092)) (q (w 0x13c442d89eb0f96 0x1be431c82ef0896 0x1bfc36886ed0dee 0x1bd42ef86f3091a) (w 0x27dc1e640778de2 0x1bc403b89c30546 0x1bb437b86f9069e 0x123437a86ff09e2)))))) (q (q (q (q (q (w 0x177c22586f3090e 0xf7c1bb841280ef 0x16742388522869f 0x1bb437b89c7096e) (w 0xabc24d448d8da2 0xf7c1f0848d0946 0x21144f588ed0832 0x1bcc37a82ef0f96)) (q (w 0x1de03b86fb086a 0x12c61a182c30f4d 0x1de03b89950de9 0x37a281c329078d) (w 0x17d231cc065014e 0x12ec13c85f58292 0x1bdc29146f9896e 0x138428547a78da2))) (q (q (w 0x11c43d3859d07be 0x129414889c7096e 0x1bb437b860d05de 0x1f4431a86050852) (w 0x1bfc4db86fb0dfa 0x16b203bc0770dea 0xb4c14d80450a42 0x58a148c2571376)) (q (w 0x130a306c51b0ac2 0x1eea3d3c85b0c2e 0x143c03b4995807e 0x1de37a89ef0bbe) (w 0xea612382490751 0x1de03b850f0bbd 0x17424d3c4270939 0x17a41de49b786ea)))) (q (q (q (w 0x11f402981ee8bd3 0x1394120847a80a7 0x2756161824e8483 0x190a4ebc1cb0451) (w 0xf7c43d49db85de 0x1f2c3d185b313f2 0x135a43dc2ef04ae 0x17d24eec4e90392)) (q (w 0xd3c25d83e104a6 0x12944ed887b0f46 0x1f4430285d505de 0x94e3e589f90b66) (w 0x1bd21a7c0cd0455 0x282c37a45f593de 0x25524efc7d10baa 0x21ea4aac25104ae))) (q (q (w 0x1bf402986fb028a 0x1b4437686f713b6 0x1f4430286f5097e 0x21d437887cb0b66) (w 0x1bcc2ef89df07a6 0x14e23580770bea 0x90c2d5837b0b2d 0x1bdc24389550536)) (q (w 0x1be20a2c4bf0dda 0x1bf42528253091a 0x1bb437b82ef028a 0x181425f84f10da2) (w 0x1f2c4fc85b30fa2 0x1bc437a83e107be 0x177c4ef83d310ea 0x14c03b85f50de6))))) (q (q (q (q (w 0x1de19384d280a7 0x14a0a2c5570a35 0x188a029c5df0a1e 0x26a41ae8243851a) (w 0x9242814253862a 0x94a246c6470ba6 0x17544fc841305ca 0x1182129c7d10f96)) (q (w 0xcec3f9441384ca 0x16ae02782e28a07 0x17a22efc2e51149 0x23cc02782e3051a) (w 0xa3c132830f0fbe 0x17a617283b30dea 0x17d644b85a70531 0x268a311c04f05bd))) (q (q (w 0x170c42c46f9866e 0x17a443dc2650b87 0x192437e45e98de6 0xbd44df84a3094a) (w 0x1f442ea841905ee 0x17a437d843513c6 0x1bbc36886ed0dee 0x1bcc4db86f500a6)) (q (w 0x106417a85f48bd3 0x26a41bd83770baa 0x1bb437b82530fa2 0x94e18a80530dde) (w 0x255626e82010a01 0x1f62129c48704a5 0x94c3ecc6fd094a 0x1bd437985e90de2)))) (q (q (q (w 0x177c43d42538dfe 0x14c25586ee8bd3 0x1236154848c8957 0x14c37782a90955) (w 0x1bd412987d90bbe 0x12ae1fb84ba84a7 0x9722efc9870799 0x4e1af835d0026)) (q (w 0x1f66123825f0fbd 0x166e156859b0941 0x2162281c3430a05 0x6b429149b78556) (w 0x11d4090845493bf 0x11d60ef84f68243 0xb7a4f0c3670a01 0x188412049ed851a))) (q (q (w 0x12ec0a485230bee 0x187c2724149896e 0x11ac2334241892a 0x187e4f8887a8bef) (w 0x142c0a482f50481 0x7be15681ee8293 0x1f4430286350291 0x1bdc0f786fd094a)) (q (w 0x112c25f86d10dda 0x187c378837706f6 0x52602986ef0fb6 0x26020f7c3370481) (w 0xab416f461f819e 0x19544f8c04f13df 0x195620c82e505f2 0x142a4fac4e709a5))))))) (q (q (q (q (q (q (w 0x195437741ef83de 0x19563ed86f500a6 0x12dc30e84710aa5 0x7bc19b82f509ca) (w 0x181431a89c70a16 0x195437e84a50fa2 0x1bb437b81490df6 0x94c25f86f50da2)) (q (w 0x17a447741498ba2 0x94e02986ef09e2 0x181425b82f5137d 0x195437e84a50fa2) (w 0xe2c36886ed0dee 0x174412986fb08da 0x1eca0a4c1490dea 0xa7c16d4253853e))) (q (q (w 0x17463dc85e08aa7 0x25b22f4c25f1185 0x15c40e0461d857e 0x14c44c86ee8383) (w 0xf643798697018a 0x14e0a483d30dea 0x52623082890fed 0x1f122b8c9f90c31)) (q (w 0xb14127461984c2 0x13ec25a82328cab 0x21143de85850836 0x1b463e5885b0fa2) (w 0xd7a3d9c3f70979 0xc541ae47b9862a 0x14e1f680528f8b 0x106a1f6c56f0385)))) (q (q (q (w 0x109c22a47db8f66 0x56424248ef823a 0x138c31f496d8512 0x27de21887f6937f) (w 0x27ee2778115095d 0x27f628d856102c9 0x1c0a4ffc0bd0d31 0x22840744a018456)) (q (w 0x1c2c38480cb0556 0x16e430a83fb07fa 0x5dc24f4a03881e 0x281e0b9822a940b) (w 0x1c52504c2ef0e0d 0x283625184a5093e 0xdc2507c1610321 0x283c5004a17873e))) (q (q (w 0xf343854a0f90fe 0x1c6250cc3d307b2 0xbcc25d4a1b841e 0x1640138707141a) (w 0x28345078610941b 0x39407a8657004a 0x1062506c0370352 0x283e50785e11432)) (q (w 0x8c01385b9006e 0x16438382f1034e 0x12c32b8a0d0e1a 0x28360ba822e8b73) (w 0x210a50cc3d90831 0x10c425045b98b72 0x11dc23c863e9087 0x1ba40d38950943b))))) (q (q (q (q (w 0x8ac0bc81730e2a 0x288605080e8943f 0x2802511c0ef0d31 0x16e416f89ff005a) (w 0xf6444c870a8b73 0x288c38689ff07a6 0x3b450f86569403 0x176c47686990e06)) (q (w 0x1c344ff8a010832 0x16e62dc82e51446 0x28065118a030e19 0x14a44a845b98b72) (w 0x69c0208a0e8a53 0xb40b982f10dd2 0x1c0c076822b0cae 0x28042dc87070d32))) (q (q (w 0x16e64ff8a230e1a 0x147a4ffc05b05bd 0x68c0864a01816e 0x1ed614f87b49407) (w 0x134a507c7110235 0x8aa1a2c3450676 0x10c41a24a1f82ea 0x288e02d82e2868b)) (q (w 0x4ee498813b033d 0xec24aec34312b9 0x10821d7c3af048e 0x10860d483b188da) (w 0x182e41d84310c15 0x7260e484e909a9 0x17b2113c2271365 0x64406c84c900e6)))) (q (q (q (w 0x181443f880511fa 0x24bc47089510c22 0x47c092807d0942 0xdc43bd8435061e) (w 0x12c44a783d10dea 0x2094012802300b6 0x112c3b987750e6e 0xdc413889b0d86)) (q (w 0x3663ff82db05ca 0x8c1e6898701fd 0x97c41388e3009e 0xb6644d87ff05b2) (w 0x8142a683a50d09 0x289e08e819e944b 0x226c132802305c5 0x33c35c4a298ffe))) (q (q (w 0xc3416183cd1457 0x17c413889b1066 0xb6c16c82de80bf 0x17e3ff805f05b3) (w 0xf1c419c9870d25 0x226c413824f063e 0x209c3ff82ab11c6 0xbfe3ff82ff0606)) (q (w 0xbfe17f86230ffd 0xbfa311c3d1104d 0xbfe41387ff0556 0xb8c25880230791) (w 0xdb4516c2ab05b6 0x209c3ff889b11c6 0x28c6161830c945f 0x97c17f862312b6)))))) (q (q (q (q (q (w 0x232444d87ff145e 0x209c15588270ffe 0x23fc25b46238ffe 0x243423684c311ff) (w 0x14942614a2f8d9e 0x28ce26e85008a4b 0x23f43e089550985 0x254430886050f6e)) (q (w 0x93c4e18287035e 0x20943ff495585f2 0x238c4aa82c3104e 0xc3c17f86510d86) (w 0x209c19286cd063e 0xaac16d48259136 0xbe451787ff104a 0x129436182ff0ca2))) (q (q (w 0xc9436688e1125e 0x188c187889b104e 0x93c150805e904b 0xc7c412825f06d6) (w 0x1ffc44d88e30c46 0x17e17f8651104e 0x93c311c2c50b35 0x126c44d88e304be)) (q (w 0x264a412c91f0ffe 0x12840bf882511e2 0xc9418f84350936 0x247c41387ff1136) (w 0x264c258836c904b 0x97c41948e18fe6 0x1ffc3f9889b11c2 0x17c41288e3104e)))) (q (q (q (w 0x128c25d405f8896 0x20ce2b3849f0c0a 0x104c0d58193086e 0x1ffc1558826923f) (w 0xb1c4c383f892ab 0x238424f83cd063e 0x238c4d68469086e 0x209c514894f10b2)) (q (w 0x9944aa82e3004a 0x1ffc02f86c91136 0x20ce419819291c3 0xb0c1278287123d) (w 0xdc42c82e5079a 0x238c4a7826505c6 0x209c51482ff0ca2 0xb8c02d892d004a))) (q (q (w 0x1b2444d826512aa 0x238408e87ff00be 0xc7c516828e85ff 0x17c364826505fe) (w 0x209c3ff889b11c6 0xaac104872280bf 0x17c20087ff104e 0x1f1c48884c285ff)) (q (w 0x11540c4848e91c3 0x23b43f485fd0972 0x247e43f81909223 0x1c8a2b6c56d0325) (w 0x100441383cd019e 0x208c16f495580be 0x1ffc15589549047 0xb643ff4955904e))))) (q (q (q (q (w 0x209c17f8955078a 0x184406c888085b3 0x1e6c12f82e512a2 0xc0c331892d007a) (w 0x93c3ff83c50f52 0x238c18f89550586 0x236444d882705b2 0x100417f8825125e)) (q (w 0x47441940d980be 0xb9423089ad086e 0x1ea401280d9050e 0x1e6c12f83c5064a) (w 0xc0c331892d007a 0xc7c4aa82c3049e 0x238c413889b05fe 0x17c20087ff05b2))) (q (q (w 0xb0c127825f1446 0xc7c4aa83c505b2 0x226c3ff882705fe 0x36602b805f91c6) (w 0xb6602f80cb0fa9 0x1c8c02f80c901d1 0x38c456822a85ff 0x1c8c06c818705fe)) (q (w 0x21bc11940d980be 0xf3419e89d485ff 0x209613e87ff87a2 0x136c26981d50399) (w 0x20ce06580e8904f 0xdc2437c029033d 0x9a23fdc2e10ff6 0x22061b9836f04fe)))) (q (q (q (w 0xc9426981d509b5 0x226c0e684da9137 0x334503489b864a 0x3641ff805f0e3a) (w 0x15c41648ad8faa 0x238e09a81fc91b3 0xf42496c75b0ffd 0x174074892f86d6)) (q (w 0x9f449682ab12ee 0xff4155897712c6 0x32c02f88ad01b2 0x2f4351492d80be) (w 0x17c456805d01d2 0x255606c83fb125a 0xb7c132802d0275 0x5cc39049d585c2))) (q (q (w 0x22b402e809b0276 0x24b43aa895500be 0x28a606c83fd07f6 0x474516c20505fd) (w 0x9944bb802d033e 0x1f402e81a11452 0x26c38580970d06 0x24b41fe875512aa)) (q (w 0x17c45680d907f6 0x2554474872092ab 0x22b406c83fb125a 0x11a40aa813681b3) (w 0x289438648ad88c2 0x25561328468925b 0x2096171882505bd 0x22b24bbc263049d)))))))) (q (q (q (q (q (q (q (w 0xc3c2644a2584ca 0x5440e781fa9453 0x28be4dc81390222 0x32c06483fb0e41) (w 0x6a40c74a3580be 0x17c0648722946f 0x47c4854a35946a 0x83c2104125824a)) (q (w 0x28e621484c28843 0x16e251dc1a91459 0x28f602f8a35105a 0x228251fc90f098d) (w 0x63a450ca350556 0x1f451d4a4190fe 0x1a0a51dca3d0246 0x1bca51ec68507f6))) (q (q (w 0x28f451d86f507f6 0x17c04b80d91142 0x1bd651a805f01d2 0x110c22284130f01) (w 0x28ee15589569143 0xb8c1b582090e51 0x1bd40748a3b0556 0x157a51dca3500be)) (q (w 0x28f63db855f8352 0x28d4016822b1275 0x1bd451d893d12ae 0x255c3fd89b48deb) (w 0xd943fe47fb84ca 0xa041b843658676 0x3c4342493b8512 0xb64074493d8cc6)))) (q (q (q (w 0x22b216cc6f500be 0x8ac49a4a3584c6 0x38c3ea83d1005a 0x28ee37a805f05b2) (w 0x24fa296c1230a59 0x262c21b852d115a 0x26340de822b02f2 0x1854071807d01b2)) (q (w 0xdac187805f0136 0x28ec192861305b2 0x38c11486f50faa 0xba06cc2d900be) (w 0x24d216cc17f0306 0x8aa06cc6f501b2 0x36402f893501ca 0x22da072c0d9004a))) (q (q (w 0x98c1b8452d86ea 0x36402c80e48c27 0x39645580d980be 0x3a405080eb0d41) (w 0x364410805f019a 0xcf44eb83288c2b 0x18541558209079a 0x246402f80e5019a)) (q (w 0x1641fe80d91042 0x39606c891900be 0x20921fec2e50975 0xcf41e646158556) (w 0x254237ac2090652 0xb944f647d585f2 0x24960b08924916f 0x17a49ac33d0651))))) (q (q (q (q (w 0x39406c886310c2 0x2464066861490c3 0x22ac43080e50eea 0x17e06c882100be) (w 0x1dba06cc1230eed 0x143c02f40e589be 0x9ae140826a9043 0x1a8a0c2c1850235)) (q (w 0x213402f840301de 0x83c1c183b090c3 0x218e21484c48763 0x22ae24e82c10941) (w 0x246602080470ca1 0x246435e803d0cb9 0x24fe46380529233 0x262e3a389e30e89))) (q (q (w 0x19724c6c25705a5 0xbcc25e49d785de 0x290e2b481949477 0x21f2522c0470f9d) (w 0x364386487d8246 0x291e049835e81b3 0x14a4acc2a312b1 0x20c3dd49399272)) (q (w 0x292e4d486c29493 0x1402526c2ef05a1 0x1e7a527c285050e 0x127414684a31356) (w 0x66a4d5c2ef0942 0x3241154a518046 0x2956528822a94a7 0x295e363811b02ce)))) (q (q (q (w 0x75a52cc6c70235 0x99a0ebc4d50bd6 0x10c42344a5b9252 0x297e218846294bb) (w 0x173a530c33d064d 0x16a61de82510b52 0x1d422e7c3d90d45 0x137c3364a6389be)) (q (w 0x299e214871294cb 0x1b2a534c5cf0d49 0x2741b74a6b894a 0x43c08a8a5694db) (w 0x2400b4a578302 0x11b425c400984f6 0x146a538c1a914df 0x17c4d14a738b22))) (q (q (w 0x17ec2474a75881e 0xa541e04a7793a6 0x29ee06383ca94f3 0x279a292c52508a5) (w 0xf6436049e7894a 0xa2413f87c294fb 0x2a0609981cc94ff 0xab441d84310c45)) (q (w 0x118a541c2ad0c16 0x4744174a8588fe 0x12144c8482f8c4e 0x2a260ad81fc950f) (w 0x64a545c2af064d 0x6a44d54a8d9096 0x2a2c3f84a8f8d86 0x10c4363824704c6)))))) (q (q (q (q (q (w 0x295c0e589909517 0x127452c84850d72 0x1b1c455824f0bd6 0x43c2574a918862) (w 0xc8426984eb1522 0x22ac545824f04ce 0x10c4363802d093a 0x92430544eb9506)) (q (w 0x75e0eb81fa9517 0x4442428991038e 0x4cc54484629523 0x13bc52c84d5039a) (w 0x2a2c3f8836b1522 0x1b1c0bb817904ce 0x128441d817f1506 0x1a2544c43109d6))) (q (q (w 0x6540c789190342 0x5dc00f86b50ad2 0x13ac2508161122e 0x2a0c434828304fa) (w 0x2a24494811d04c6 0x7f40e6427d8862 0x1ad42878a8e89d7 0x245c35e82510336)) (q (w 0x9f40b8849d0302 0x1ae213eca830862 0x192425788ab02f2 0x182a13ec43104fa) (w 0x13542748485048a 0x5c44568a59038e 0x11a40aa802d02ee 0x2a0e13e87c30862)))) (q (q (q (w 0x732544c1871159 0x295e08a813514ae 0x194448c81ab11f5 0x11ac48b82ad00d2) (w 0x9f4234811d0f86 0x2a0c24e84a30942 0x135452b86b50862 0x91c143828b09de)) (q (w 0x1f0c2348155090a 0x60c0c0811504fa 0x2a0c24e88ab095e 0x143c52541838862) (w 0x1b0418784a1051a 0x93c27384d30646 0x22ac13e87c308fa 0x60c36384311506))) (q (q (w 0x9f615482de8307 0xa2e182805505bd 0x27aa273c2050525 0x19ea3f5c4290fd6) (w 0x121247dc72f0706 0xe0c3424a4b850e 0xdfc3be4a5786fa 0x1a0252bca570d22)) (q (w 0x295c3b18757071e 0x19fc1bf874294af 0x1de41bf868c9507 0x1a3c1bf877a9517) (w 0x2a460128198951f 0x2752549c1cf03f1 0x2a440ce49d580b6 0x60e0c186cc9523))))) (q (q (q (q (w 0xc543dc85710991 0x5640aa819c8ae3 0x2a5e064882c952b 0x257254cc0470e0d) (w 0xd2c430495d8736 0x1576222855c90c3 0x291a004c1430011 0x100c3dc41438816)) (q (w 0x26ee20589ba8f73 0x1f2a4f2c40b13c9 0x23943f84a478802 0x90622082408fe3) (w 0x26222fac2370be9 0x10fc31f498983ba 0x287621e8a1c8c7f 0x4924dfc43f137d))) (q (q (w 0x10f42394125820a 0x27361ff89cc88e7 0x1f12148c40d0521 0xe843ec47c58806) (w 0x1f661ff8a4c8743 0x1e8a505c3ff1415 0x10142e047a387fe 0x146429d80488b83)) (q (w 0x17ac27784d48a77 0x2a6e1e983ca949b 0x115254ec2670f85 0x95c22b4a9f8852) (w 0x110c22386489543 0x2a9613483709547 0x1212553c02914a1 0xb82554c4631252)))) (q (q (q (w 0x23ac23d4aab80aa 0x198c179874691d7 0x127445584ae955b 0x1e3c2368796955f) (w 0x2ace3c5811a9563 0x145252dca5b08d1 0x13441e84ab5855a 0x1ee43ab4ab7886e)) (q (w 0x2aee3bd8ab98eca 0x124a55ec4df0ec1 0x137426c4abf852a 0x2b0618a84c289b3) (w 0x2b0e3c584df0f0d 0x201c0324ac58236 0x2b1e221811a900f 0x13b2564c1c50235))) (q (q (w 0x137c38c4acb867e 0x2b3e015822a959b 0x2952568c46d09ed 0xc942694ad382ea) (w 0x206040852095ab 0x82256bc0c70799 0x277c2ce4ad9855e 0x59e0b3819895b7)) (q (w 0xdbc1b9827f12c1 0x258606386928333 0x13b60e581c509d9 0x2b7655781810939) (w 0x7e256fc1ab0ca1 0xc3c54d4ae1826a 0x9401682de9537 0xa4016894e95c7))))))) (q (q (q (q (q (q (w 0x2b9e20f805e95cb 0x1c1a574c74b0235 0x1a02575c74d0246 0x1af2576c0930106) (w 0x1c7a577c405080e 0x2bc633d86b9010a 0x2bb433c80850e11 0x2bd63ba811a95e7)) (q (w 0xb4257bc7810235 0x1242425c1911096 0x29042864af9851a 0x1c6409187909483) (w 0x259c0cc83ca95f7 0xa243cc4199864a 0x219c4ad42898502 0x2bfe04981ea95fb))) (q (q (w 0x248e0d4892314e1 0x20fa580c0470e8d 0x11c06f4b03808e 0x2c1e4fc8aba960b) (w 0x76012801d0309 0x2ba20c2c2070525 0x157a10dc21b043a 0x21a2149c2051256)) (q (w 0x17ba495c05f01e6 0x17c3e84ae985e6 0x122c250875e9613 0x122e146842702c2) (w 0x1d52585c3df0929 0x2b7452a4b0d8552 0x2c4638f8b0f82ea 0x2c4e38f89450d41)))) (q (q (q (w 0x2c5610780f90d01 0x2af2589cb130ebd 0x21a258bc4dd1382 0x25419f822915fa) (w 0x20344cf89c10396 0x221410786810e3e 0x1edc3e882330402 0x1d6c25c86110c0a)) (q (w 0x1a82340c5110ec6 0x474548480d81f6 0x2c660b0849095fb 0x1a040d7880d0cbd) (w 0x1444252876308da 0x10a43b084270d03 0x58457c480d9626 0x2be602a819b05be))) (q (q (w 0x192258dc165031d 0x181421384b90946 0x2034287805f0fa2 0x1d0c2e68b0c8c93) (w 0x128411589ab016a 0x113c0c781610916 0x1bc42878757089a 0x1924213880d161e)) (q (w 0x14343e5887f0422 0x1c7c406850f00be 0x2c44378448b8ebe 0x109c3af848b0352) (w 0x6c40d988948917 0x7bc4f1464995f2 0x1d524d5c4a507b2 0xdc16f89ab0556))))) (q (q (q (q (w 0x72432486f10326 0x113c3a1865f0e3e 0xb9417a82ef05f2 0x17f44a884b9138e) (w 0x27ac302863510fe 0x1d6439987d10a1a 0x1d5c02f84f1084e 0x1d8440684a50a1e)) (q (w 0x1672227c48b0852 0x902324c3e107be 0x18dc4d182f5066e 0x271c4ef8649114a) (w 0x90625287d10c0a 0x26ae3a182e515f1 0x122c2148241089d 0x13c436c87590e66))) (q (q (w 0x2034287875700be 0x113e0b08aae8483 0xeaa245c2af0941 0x27040e58a4d02f2) (w 0x20361c589ca8757 0x2a424e5c3e11615 0x12fc5494aaf826a 0x2c362878b089617)) (q (w 0xccc42988b3098d 0x137c15b859d07b6 0x148c2f3842d0636 0x254425c847708f2) (w 0x11dc2ce48b3894a 0x13e427b82b5066a 0x58418d84df0922 0x1bc42f38a55085a)))) (q (q (q (w 0x68411881a913be 0x1c7c35084a51166 0x1ef44768b0d0ec6 0x162c47a88fd111a) (w 0x1ccc2c285870b12 0x2c4c12086d90eb2 0xbdc0a588ea9167 0x1d6411989510972)) (q (w 0x106258ec4a50db2 0x1d524d5ca0b1356 0x26ac1e983d915ae 0x29540b08491051a) (w 0x6a40d786f10cbe 0x27ac2fe8b1d0342 0x1d5c2ea8605094a 0x13c42878b0d00be))) (q (q (w 0x295644282329357 0x1d8c2888b150465 0x2c4c45986a11356 0x4b258ac71f0482) (w 0x4b60c78191001a 0x14440d780fb0cbd 0x22cc38f86a11356 0x90658a82411626)) (q (w 0x123a459c0110255 0x296c47a805b1242 0x4d423584b90c0a 0x11c430649219082) (w 0x18142fe84b9091e 0x1d7425287d113d6 0x2c443af84a51242 0x1b643ac850f00be)))))) (q (q (q (w 0x2a42490c1870482 0x210409a8aa902b2 0xf4c1e387549357 0xc6c18783bb051a) (w 0x23f44468a391366 0x1814303857d11ea 0x1a0425c8761157a 0x904588875f094a)) (q (w 0x1d8c4d5875d08da 0x80c30643bb9242 0x16142fe8233091e 0x1b643ac87d113d6) (w 0x2c443af84a50482 0x1c240c3850f00be 0x2fc063884c8d03 0x1f4424781610456))) (q (q (w 0x1834247492191ea 0x228a58ec4a5162b 0x180431381e7037a 0x1d74231811d163a) (w 0x12e4235846d08f2 0x1c7c35089210c0a 0x1d64588875f094a 0x1c240c382410db2)) (w 0x1a0444286810ec6 0x3bb8776 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(4,1188999232510689289),(9,6937391252185562137352696987500616),(13,109412682498185),(14,8707890122473807872143),(41,11677712430),(47,1835103),(59,9003105606939157643476),(64,123615100178952994213257234),(70,423388948615282714),(108,8486511180284925698087),(114,1089990964712218714),(134,222108060024866),(144,13208413748962376736809),(146,3800479675433942835218),(148,1094498417932353582),(149,10847144907794660253702),(150,747804643539490373091471999016),(157,1035927981598785678),(161,12617969311018801094687),(162,195170025144354),(164,9150625517433354133702),(177,19998818347),(178,19999309867),(179,842269899086995622),(193,1058472916629209118),(194,66526762164272),(204,8966144560948835467414),(210,1657391190573965353),(219,11879694480),(220,7969961829225159319755),(224,219905949851666),(225,168232929878034),(228,1121529913046163637),(235,9150679559526484951190),(247,63140763971218915807341201539184787522),(251,828762947891413043),(260,120410617757883),(264,3514715),(269,9187406391946964574286),(275,13356541721272637874250),(288,14362107990),(289,114363101438023),(297,1058459725644046478),(298,102266997989527),(300,11437373169657520209951),(301,12027664488512367419398),(302,12027736546106405347334),(309,128108541427911),(318,1058466322915647630),(324,1094502817254269129),(325,1013423729169260689),(327,1040450275608510671),(328,31243321878943707634555287773012210295862385197087),(329,247725470450393110),(331,1486237360290627659),(332,1486246156383649867),(333,6775141880085588885621298107613254),(356,8154384215269987958920),(363,1914089222441615402),(364,1067464173972308110),(383,252231818924048406),(392,247615514129579597174357114886),(395,133606502392039),(397,1711434386572664924),(398,12470512453668838203410),(418,1094503917571219669),(423,120409073991839),(426,299616552599009877521965965362),(429,1612380482732572742),(434,8412692696942356586638),(464,9187568539678377894089),(465,1026940026482163865),(467,1121521666642092236),(468,123709353738286),(469,9150679564477173031095),(471,1117015867454570648),(472,544992185599524889),(477,1017931175274659888),(479,6774859662702258768415708425093199),(502,213862662430738),(506,123160135155868),(507,3023201),(510,202324166148144),(521,1044962122311327951),(528,544992185666625561),(533,194620672491619),(534,194621209362531),(535,194621209395299),(537,15705358563),(538,16242229475),(539,16242262243),(551,129207784276011),(569,36573880323514957749043234),(570,113643491678315715204898855),(573,13282196222757367775272),(577,128108541313192),(578,136355079848104),(581,129207784661162),(582,8929282601847367581903),(586,14942313105852063088706),(597,194071050715184),(598,15906717900),(599,15906472108),(600,125359158403281),(620,1094498968359288949),(626,1675405039932162132),(627,51680737886233),(629,6863017556719449718934),(630,1103498469489172659),(631,136355885252788),(633,13577348622738778431536),(641,1058466323519676623),(646,3539038),(649,1751936541212688390),(650,1035945575932575886),(651,1769950939722170374),(652,1787965338231652358),(653,213311967002658),(654,4206308036808745959442),(655,1823994135250616326),(656,1842008533760098310),(657,224856839094306),(658,35063091988392191936053318),(659,3449143),(660,176478797561904),(661,3514655),(662,118207567044679),(663,1666398390298755122),(665,3252489),(667,3350797),(669,193138595101796551330933891078),(670,3514641),(671,3547409),(672,3514649),(674,3350811),(675,3383583),(677,2744607),(678,1117015865104793657),(679,1526756559844163590),(680,216060746072098),(681,1058460275534569670),(682,14499591248083033849922),(683,3187043),(684,113811198918822),(685,3186983),(686,128108541313191),(687,175925551816729),(688,3186987),(690,3350827),(691,3383599),(692,2482270),(694,3837283081693209870350),(695,3186995),(696,284755831186615783449415794710),(697,1382641371768307718),(698,2892087),(699,136349642858551),(700,29319919527915763146113046),(701,36574286174413574424428624),(702,544999333834850398),(704,3350841),(705,1288077325875011610),(711,57179973812272),(712,3187015),(713,127558852591655),(714,3219787),(715,14647165200672710262850),(716,3318087),(717,129207784571087),(718,15052993570294320398402),(719,396364600662482975),(721,122408203798455938494070850),(723,3187019),(724,492728548786953075409384194062),(725,113813011087505),(727,3023183),(728,10551974489564368805902),(729,3514703),(732,12215115830),(733,1666456668710273139),(735,1058470172011749578),(736,481935743771099215),(737,1040449725382910150),(738,1612355193965133894),(741,1058469622188753101),(742,1558298803491651610),(743,119857237205085),(744,23689887792),(745,129207784677578),(747,53332622934095),(750,32039412254177977467813894),(751,8412701696994047139994),(753,133605831188693),(756,118211460325577),(757,133605831123122),(758,3689646075959501275142),(759,58830180974640),(762,32040223946947669793529928),(763,127006881923177),(764,2974017),(765,3416427),(766,3481963),(769,896368328807712184897381187660),(773,1094503917571113162),(774,450385254390497314),(777,1040450275608436886),(778,1026941125456511118),(779,3449203),(780,1121523315976560841),(782,1026942225236975816),(783,1094503916765667511),(785,1067482319471370445),(787,3547447),(788,129207784538314),(790,1058466873409659034),(792,4464630038625644118090),(793,990912328102273183),(795,63778922938460),(796,47525417897482564647499574857294815246),(799,4021768550024229486626),(800,123709756661919),(801,202317321011280),(802,252563344724350999822212415494),(803,1058470171944542412),(804,15052993577442286829634),(805,118761684885527),(810,1067478470241165512),(872,544988887534731320),(885,127558852821031),(890,8929210537655118815386),(892,526974489025282133),(972,1094495120471548102),(973,1008901983707070513),(974,11678122033),(975,1504255607157899334),(976,196819561537603),(977,53332488683599),(978,196819561537571),(979,522480785271013458),(980,113813011112078),(981,129207382007962),(982,11142049619144025038865),(983,3383655),(984,8486484158686758821927),(985,194070782279728),(986,1058459725644292241),(987,3547457),(988,12618090910408166268950),(989,3468240113826888073230),(990,3449209),(991,202317119479885),(992,21475295249),(993,1094503917638443206),(994,12618090910408166268998),(995,1693419988130259032),(996,2892063),(997,3506270),(998,51679127093270),(999,51679127060494),(1000,3383390),(1001,544992735825428536),(1002,1657383493254381585),(1003,113810125045910),(1004,1504255607157899278),(1005,3837359668178394415152),(1006,53332622901328),(1007,8929206035155875692742),(1008,4464634540025912688710),(1009,711647912471961630),(1010,30226244885683271100596258),(1011,544998783139381304),(1012,3481959),(1013,4243233078744483151910),(1014,8486326530506415726742),(1015,544999333499224152),(1016,1117026313418997970),(1017,1058466873409683663),(1018,1044962122311065769),(1019,9150625517433353994438),(1020,1094495670428688586),(1021,8523422700980246069390),(1022,8412692695292820635790),(1023,8412701700842472407194),(1024,544992186069549104),(1025,1026937277300465809),(1026,3547423),(1027,13614057440757258764296),(1028,11142297321521979711530),(1029,12550619179),(1030,12987052816779058995273),(1031,3984857034282886316046),(1032,133603213631658),(1033,21475295279),(1034,2482463),(1035,129207382007965),(1036,114363101986887),(1037,108205613165563492789141574),(1038,1585320401457315857),(1039,932341891634348191),(1040,2039903),(1041,990912328505090250),(1042,8412701699742960402574),(1043,1094498968359354550),(1044,15200662105624205197360),(1045,8043712770668483002454),(1046,968374535870169230),(1047,1950150455992967218),(1048,74962366992199753001500882),(1049,120407194779790),(1050,3023207),(1051,1121523315976364201),(1052,4464598511777978187824),(1053,1094504467595583690),(1054,972895730301067417),(1055,28411527860064937010446350),(1056,1044962122311065775),(1057,1094503917571096746),(1058,3514721),(1059,2892097),(1060,3481935),(1061,232756908816962640674497576974),(1062,119861130018911),(1063,3383643),(1064,12322848430735546228806),(1065,10537361498),(1066,67963555842068352477073370509482319890),(1067,127558852821063),(1068,1040449725382910154),(1069,3440734),(1070,119861130412127),(1071,3481903),(1072,14630510679),(1073,13651113095330943262770),(1074,1396217593001721878),(1075,1026944424327389391),(1076,117661569892447),(1077,3383607),(1078,2629943),(1079,96218408771726),(1080,3449175),(1081,2810143),(1082,133605428519127),(1083,1035928531555958934),(1084,2629726),(1085,127008023118031),(1086,3800452647788931833870),(1087,3547439),(1088,1035946125889749142),(1089,96768768712846),(1090,1117010367546572857),(1091,1040432131183337622),(1092,9150593984536427307062),(1093,1121529913046130869),(1094,3416445),(1095,36271464193988485410209816),(1096,1121496924475826326),(1097,932341891634380959),(1098,963869287847886934),(1099,14315123807345938333762),(1100,120960977592474),(1101,8966135553749580988598),(1102,16309330098),(1103,7933050325029493072014),(1104,125908511481958),(1105,1532082),(1106,53332622934096),(1107,102816283836559),(1108,1589797059895279630),(1109,129207784546474),(1110,1040455772025569454),(1111,96217939001494),(1112,1062978718233223343),(1113,10847144907794660253719),(1114,1094504467595583658),(1115,113808983597131),(1116,3383631),(1117,2892111),(1118,3416411),(1119,968388282987126926),(1120,1630361895557636173),(1121,13960339654),(1122,125908443971679),(1123,927837191353917486),(1124,120960977617103),(1125,1040432130981970062),(1126,1040443126635159694),(1127,8929260079443331440723),(1128,1117012564959494239),(1129,1612355193964904486),(1130,1117005967889727583),(1131,1117010365936238687),(1132,968374536943952026),(1133,8633787858466026315806),(1134,8929278060856559296542),(1135,8634085096041432768608),(1136,36574286205938221724663890),(1137,1040432681274695830),(1138,16309330130),(1139,102816149790862),(1140,113812004274351),(1141,36271648864116496652369954),(1142,3481969),(1143,1612413472376422503),(1144,15906513068),(1145,123159598211216),(1146,3383659),(1147,1445708813008863320),(1148,175925618925585),(1149,1116994972370542679),(1150,3383667),(1151,203966655561808),(1152,113812742193233),(1153,102816753819802),(1154,117659690811478),(1155,13208332681418425950255),(1156,247613398103517356855681761286),(1157,3689646074309831180294),(1158,1116979576859156510),(1159,3416435),(1160,128452353312716612721983535),(1161,15772434587),(1162,1058466322848465038),(1163,15772434575),(1164,927828394320977935),(1165,175929981067312),(1166,1693419987257720888),(1167,1950085030084952078),(1168,124829486923933459206201442),(1169,544994935452401711),(1170,1360181105307025455),(1171,129207382007995),(1172,127008761258150),(1173,117661569851487),(1174,8265118744350733107257),(1175,8080642289268698595479),(1176,96218677321870),(1177,27649310768),(1178,133055739773139),(1179,986391134678106271),(1180,93698170950993854387904562),(1181,128107534688406),(1182,1008893734148046864),(1183,113261375897646),(1184,8264825944947636494359),(1185,12550750365),(1186,15772115101),(1187,123709756620954),(1188,68917073721256414755258518),(1189,972895730905194646),(1190,1013428127551529110),(1191,1094495120404332698),(1192,202317320814640),(1193,3449191),(1194,1040455773166624934),(1195,1040449725315760270),(1196,1058469622188712090),(1197,13960339611),(1198,8412728729038447386839),(1199,8929264583050610270409),(1200,986391133335805982),(1201,936862535503962271),(1202,118211594494102),(1203,120410617782426),(1204,99517681959056),(1205,1026944424662982860),(1206,136355079987377),(1207,1094477526137757862),(1208,1026944424931451080),(1209,13872496542212252172313),(1210,1914056233065988110),(1211,8523422700980582056135),(1212,125908712800351),(1213,1117012568180719711),(1214,981897978665754648),(1215,1094477526070509718),(1216,1094503914618151066),(1217,963883579619401744),(1218,963883581632667694),(1219,1026942225773822109),(1220,93700237306117569171046422),(1221,1008926177123565646),(1222,100949106390486919353589774),(1223,1094495120471548054),(1224,8560329705972183711912),(1225,1058466322915647686),(1226,28412671598735401207119889),(1227,6715263390866586460175),(1228,6715398548333900587023),(1229,93468153200689),(1230,1288077324264357913),(1231,1094498968359362743),(1232,133056142303399),(1233,53332622934104),(1234,3724368744495445259213762556098501381221564482),(1235,129758144053347),(1236,53332421525578),(1237,1117019716348993711),(1238,127007620407462),(1239,14765744338),(1240,120409074057375),(1241,199018786078794),(1242,1040449725517127830),(1243,1040451924875935951),(1244,1089973376687325334),(1245,12618090908207934595091),(1246,936862535235395729),(1247,36574323072387726801436706),(1248,1099011914909311159),(1249,1121521666105204940),(1250,8486475169637500305608),(1251,1657384043413250121),(1252,1657384043480358991),(1253,14942313113000029519938),(1254,193520556769359),(1255,53332622901327),(1256,423369154989801494),(1257,3407966),(1258,968388282986971311),(1259,927820694585745424),(1260,16308986039),(1261,1657383493724545103),(1262,1121529911972421813),(1263,224856839168034),(1264,75264635327071961598066839),(1265,6510305368),(1266,1288077325875011598),(1267,58830852178000),(1268,1013427576117649559),(1269,3473502),(1270,114363101986891),(1271,129206576603278),(1272,129206576603281),(1273,6510305359),(1274,1121529913046376658),(1275,74962366992199753001402566),(1276,3514711),(1277,1117027413668823244),(1278,477436538968670242),(1279,114363102478511),(1280,122407096840658888262115334),(1281,1819509228327788578),(1282,129758144315567),(1283,12550791322),(1284,927841585306673206),(1285,193520556802127),(1286,1058448728716075162),(1287,819754099772031030),(1288,118211594469465),(1289,8486466158589753508040),(1290,1657384043010449456),(1291,1013428126947156118),(1292,1585320401457340496),(1293,1116992766971658265),(1294,4464603015927093018658),(1295,129205167055002),(1296,7896026206101379940494),(1297,113813011087535),(1298,8523413693780991590574),(1299,96218677100583),(1300,1666447868322136114),(1301,120407127711774),(1302,247724370334785558),(1303,8929260061856581927062),(1304,1008927826593251472),(1305,1121523865061097589),(1306,8523413693780588937390),(1307,166029410254886),(1308,13651113095330943262802),(1309,1657381842778980369),(1310,238047958786073),(1311,1878064824006098994),(1312,423364756406353958),(1313,423364206314962958),(1314,423381798836494358),(1315,28723388447),(1316,28411823044004410940399630),(1317,136355079921832),(1318,1117026313418735794),(1319,1121530461661241528),(1320,96768768688283),(1321,12550750367),(1322,11807033217541659607088),(1323,1117015867252736089),(1324,810742502202261534),(1325,1040455773099507878),(1326,1094503917571063974),(1327,1094503917638443174),(1328,121510666354899),(1329,1089984367642452046),(1330,1089950282781990928),(1331,8486321992267675230262),(1332,123159933321309),(1333,128653464543262),(1334,7969961829223346978968),(1335,1657391190574424112),(1336,1657391190574424111),(1337,179776862355490),(1338,6510313560),(1339,486447590205538346),(1340,104576031423286146071388186),(1341,990912328639144093),(1342,981871586695684126),(1343,1094503917571219657),(1344,8523233530552564129959),(1345,7896134288640320413774),(1346,1121523315976249510),(1347,74961924229792541808378024),(1348,1040455772025569327),(1349,8634085116382599127127),(1350,1508732266602610702),(1351,8929233021562488823895),(1352,11812593830),(1353,8929061902373466046630),(1354,128104850071694),(1355,968376736504078478),(1356,7600878243190485016591),(1357,120406858768467),(1358,73450914556265487358607560),(1359,13208386729564038815782),(1360,13208337187767973437478),(1361,1925349),(1362,8486475169637231820950),(1363,11812593819),(1364,1117019716348870822),(1365,936862535235526801),(1366,1008919575893114961),(1367,127005875372207),(1368,1117025763930816617),(1369,1116991675178483832),(1370,1058472370632253582),(1371,8634098664021563957402),(1372,846818694760842776950768074774),(1373,846824135148410040490903928854),(1374,1089988765688963158),(1375,13355924648408021327914),(1376,13651113095330339184727),(1377,136355684065397),(1378,9150675030637351862389),(1379,124806650757288),(1380,8412557571359201657000),(1381,134706416476340),(1382,1116992770998689846),(1383,13624631466),(1384,1693419988130259000),(1385,129205167063215),(1386,1099011914909573335),(1387,990912328102273181),(1388,129207314825403),(1389,30226244885683271100669986),(1390,129207784317098),(1391,711647909250457630),(1392,1040432681274720431),(1393,13960339627),(1394,133605361377451),(1395,1810527),(1396,481936842477142033),(1397,8486430115490425069607),(1398,963853886832238615),(1399,113260301639771),(1400,963872585443115031),(1401,963870386016215063),(1402,1008905284121591904),(1403,1035926881885814886),(1404,896331460222980056011221336171),(1405,9150620988537844391975),(1406,11812593703),(1407,11437373169657520111647),(1408,8265069139324829949967),(1409,28412671562706054902177814),(1410,10551960991960700018710),(1411,1062225701984066208323351543830),(1412,3383520),(1413,6863017558368784269427),(1414,3383545),(1415,129207784399023),(1417,14362165334),(1418,896301233387798559630421196834),(1419,68312204856963839812345942),(1420,1630397080600928330),(1421,11143175551486863466534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564117,get4 s2564117 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564117 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125410983871345 0x1544086857f1396 0x8cc13b82f50296 0x23b42c284b90976) (w 0x1d6439989eb0fa2 0x1d5c02f84f10db2 0x31c31645518a1e 0x1f44426886907ce)) (q (w 0x12e22bfc6a101de 0x1a82316c4f70a0a 0x1294120871f1242 0x29ec0e583288d03) (w 0xf6c3aa8853120a 0xf4c15b8495065e 0x1c7c3508b170a16 0x12e40d28477021a))) (q (q (w 0x1a04302863512a2 0x1d6439985510ec6 0x12941dd86f10db2 0x18da0d2c1dd1626) (w 0x4344e584950df2 0x254410182f505ee 0x1d5c2c286050466 0x1ccc2878b0d00be)) (q (w 0x1be625286d90eb2 0x1a8449085851025 0x90437c88850e3e 0x2c4c25283bb0de2) (w 0x4b20d2c1a50e12 0x1562096c51b0ab6 0x31c35043bb82ee 0x1c7c2bf8b088ab3)))) (q (q (q (w 0x1564482457f8ebe 0x15fe340857e8ab3 0x27b2340c03705c1 0x1be42a84755806e) (w 0x213453b4551894a 0x72c408855902c2 0x3bc52a871f0482 0x161428884a50d42)) (q (w 0x69424384370afe 0x21a20d2cb130aa2 0x5dc0cd455180a2 0x27ac2fe8b148ab3) (w 0x1542a8457f894a 0x1b643ac857f11ce 0x1c7c58981ad0482 0x1bc40d081af0cbe))) (q (q (w 0x220a0d2c1a50352 0x17f42474241809a 0x15fe02d819a8aa3 0x4bc36cc057033d) (w 0x1be60988a848de3 0x28ea408c4a514ed 0xbe450c4883835e 0x239e0478512910b)) (q (w 0xb7a482c2f515b5 0x239a490c7a91462 0x141425d48e78112 0x1f4430b8605098a) (w 0x10c28f49cb90b6 0x286657986be93db 0x209240ac8150321 0x28c625089170052))))) (q (q (q (q (w 0xe4e2aa85c90725 0x17260be8181093d 0x1fd252ac4290991 0x21e440947f582b6) (w 0x29de14682dc90f3 0x1242542c12f1525 0x1f40fe47558eaa 0x137c3574adb823a)) (q (w 0x2c3610386989613 0x70a588c3150a5d 0x280408645738ae6 0x2c560b989429627) (w 0x2c5e28c85430175 0xc7405d85450b79 0x8e41b140bb80ea 0x6740294545846a))) (q (q (w 0x68401b811d0316 0x42403985728b7b 0x2c7612882dc8ae7 0x241a58fc01f01a5) (w 0x11458b4b2184ae 0x275e17c89d69647 0x2802592c47f08cd 0x3441144b278086)) (q (w 0x2ca61a384ec81a3 0x2cae3e8858511f1 0x19e254cca990d6d 0x19ca50dc5771436) (w 0x2cb61a58af3010e 0x1f344fc83b706bd 0x195a1dbc7cb1346 0x28524d1c66f040e)))) (q (q (q (w 0xabc24f4a158352 0x28541fb8a0a965f 0x282c1fb89c89663 0xbbc3d98a0a9667) (w 0x2cde1ec8660966b 0x2ce650588471025 0x2a360918a8d1319 0x14d2549c1331525)) (q (w 0x8040fe45338a66 0x14d60c98233023a 0xf0259dc27104b9 0x274c45288bd0566) (w 0x148c32443c187ae 0x2cf60d48184917b 0x127a59fca1d0979 0x128c5384b41895e))) (q (q (w 0x2d0e0a8846294e3 0x1d428c85430171 0x14660918aa08173 0x1d3a2a1c25708b1) (w 0x2c343584aa1894a 0x1c1c1038752961b 0x283c1038ab2968b 0x1b6c39a87e4941f)) (q (w 0xf643b64b478ece 0x2d2e01b82dc9693 0x46a1e7c3d3079d 0x48c54f4b4d82fa) (w 0x2d4609b8aa8969f 0x2d4e38e80470d71 0x203a0afc11d02bd 0xeda407c1610946)))))) (q (q (q (q (q (w 0x1d4a1dbc37f010a 0x1cba5aac67f071e 0x14fc31c4b57871e 0x199c08d4639900a) (w 0x2d5e5ab867a96b3 0xeaa5adc37f0d15 0x23c424f43ab8862 0x2d7e0a4837096bb)) (q (w 0x2d8606f803d0cb1 0x2d7a5b1c0c50791 0x16aa5afc2651142 0x26dc4af45ab855a) (w 0x104c0a487f71496 0x52622582651142 0x2a4a4afc44b16bd 0x9941b849b78222))) (q (q (w 0x2a4e0bc84a09497 0x1ff23e9c46d0fa5 0x2cfc25d4b5f84ca 0x2d9604c8a2e967f) (w 0x18da5b3c4a514dd 0x5642314b69894a 0x2a2c3af4b6b8266 0x19ec1bf871e9517)) (q (w 0x9060d8824096db 0x2632596c1dd1659 0x1034581498d8812 0x2dbe0e282289607) (w 0x22121ffc3ff1019 0x10f447543fb87f6 0x1836083860c901b 0x2912200c4010af1)))) (q (q (q (w 0x101453c4579881a 0x100e2018570910b 0x1de20bfc17f0235 0xbcc38e4571894a) (w 0x151439948eb8cb2 0x238621488e08a8b 0x1c8a522c1351551 0x70238fc71f06fa)) (q (w 0x5043064005800a 0x1ef422a848f09ee 0x181430487af11ea 0x129421484df0972) (w 0x1bec37f86fd08da 0x96a0e0c6f70e02 0x44454245a58b4a 0x25540aa81488def))) (q (q (w 0x178c3f841498826 0x2bd237dc325135e 0x1bf644a8ab306fa 0x27ba38fc71f0e5d) (w 0x66a53cc2ad16ba 0x1342ac4a85805a 0xaac06583cc8ab3 0x2bd63db88129567)) (q (w 0x26042198b6f1499 0x1fb44bf4b5d8396 0x3245ae47ed8396 0xb7c0c088f092ff) (w 0xab402d819b093e 0xd1c26b418182ee 0x2dbe06285de868f 0x1af25b8c40f0a21))))) (q (q (q (q (w 0x30c3494b7385de 0x83c47c4b758192 0x122e0bb848a91f3 0x34a5bbc5c90375) (w 0xaa428a41d383a6 0xd261a480d296f3 0xcac123833b1549 0x42408584c8954b)) (q (w 0x245c56e819a8213 0x295618a8a5495bb 0x2b72552caa51101 0xb437a4add82ee) (w 0x8aa5bec34f16f7 0x8c28a4b7b96f6 0x134443b4b7f8056 0xf2614e83c89703))) (q (q (w 0x20b25c1c5e307e1 0x2e165be834f004a 0xaac02d894f0a29 0x2e261918866970f) (w 0x2e2e365840b0ebd 0x2e3615487ff1325 0x2bbc360840d0e89 0x2e3e154882495df)) (q (w 0xd361a683530a49 0xd4e363840d0e95 0x2e46364840d0e99 0x19fa5c9c42300bd) (w 0x6925cac673081a 0x101c3644b9790c2 0x101c3b44b998ed6 0x10143a64b9b8d8e)))) (q (q (q (w 0x10143304b9d8ed6 0x298c20280e4973f 0x69420586b881cb 0x29324b7c96f1743) (w 0x4e40fa81110a1e 0x17c04f80b112de 0x25be5bf8b868163 0x251a058c4330162)) (q (w 0x190402f49478556 0x2e82058c0b10c83 0x25be058896f0fda 0x25bc5c3c0cb0fad) (w 0xe0c41c40b18162 0x19fc2368aa1041e 0x69420487530e9a 0x17c4c281a90a1e))) (q (q (w 0xec428787528707 0x694204874d0cfe 0x25407a8983035e 0x20e6058886900be) (w 0xe0e058892b0705 0x20e41c180cb115d 0x2e82058c0b110d2 0x2de45bf898100b2)) (q (w 0x2b9c1e643838162 0xe0c43482af0196 0x143c37d40b18162 0x4545a0438380be) (w 0x2b9426b882109de 0x172c15783c707c6 0xc9402f83830866 0x29c424f46fb8162))))))) (q (q (q (q (q (q (w 0x24fa410c25f1722 0x1ebc3028821033e 0x7c428088d50b8a 0x109c37d84cd03ea) (w 0x253c0118ae504a2 0x93c12f8b910512 0x1e6415783c707c6 0x172c4b5836f0136)) (q (w 0x239402f83830866 0x1ad2058c0b1064a 0xb6a144c6f3080e 0xe541b4838390ce) (w 0x219c46145cb80be 0x1ad602f832106d6 0x1bee35c84070e41 0x208634184070ce5))) (q (q (w 0x1bea41cc1a11521 0x2e6c57786b5133e 0x1ad60588b970136 0x17c190836b0705) (w 0x1814312862c8707 0x11b410785c50f5e 0x143c14488d10352 0x2bbc5cc805f0302)) (q (w 0x11b4107858e91cb 0xdb412888e49257 0x10cc15685cb0706 0x2e6c57786b5084e) (w 0x2e5c04d80991042 0x1ec06943838162 0x27fc3f686fa8b97 0x2534190824f0542)))) (q (q (q (w 0x2e5c1c18b9b00be 0xe5427746b58162 0x134c1b781c7073a 0xe0c02f86b509b6) (w 0x2522277c0b1172e 0x1ad617e88670642 0xdbc1cf88e51041 0xb7c128805b1702)) (q (w 0x109c21982ad05b6 0xe0c5cd86b509de 0x13be02f80b1172e 0x2e5c02c895b1059) (w 0x17a277c4ef0162 0x13be27787ed884a 0x25f44cd88eb1255 0x20b407980f50052))) (q (q (w 0x17c287897b15de 0x13dc4df8a6e91cb 0x1ef447687a50f42 0x16142c4858b0f5e) (w 0x83c00e8233027e 0x6dc3ce80f312fa 0x11b4472804b00ae 0x25fc256897b038e)) (q (w 0x914136850f03ae 0x17c5c9837104d2 0xe0c5cb8b9d12f2 0x7605884ef15de) (w 0x12b648b89131059 0x13bc5778b97003a 0xac5bb401d8162 0x22bc0bb86f10336))))) (q (q (q (q (w 0x134443b805701ea 0x220402f801d0866 0x13bc5778383172e 0x18c4366401d8162) (w 0x102c36440b18d92 0x129449143838eba 0xd6447e8a3889df 0xd343e387e10c4a)) (q (w 0x11b436688dd121a 0x143c0d288d70816 0x2e2c1c1801d00be 0x213400e8435091a) (w 0x33c37a434d90d2 0xf341f1832886b3 0x28421c1c05f07a2 0x28e427a8251061e))) (q (q (w 0x1ebc47e87bd0b8a 0x11b421486350c76 0x6e60dc83c6891b 0x18c405884070edd) (w 0x101c36540b19732 0x101c33046318eda 0x219c08b81ba8c77 0x24c44ff828b14a2)) (q (w 0x8c014889f145e 0x23241e6831f019e 0xaac1a6801d00be 0x1bd6246831a8de3) (w 0x10744ad892f05b5 0x1bc4155834d00be 0x1e2c246850a883b 0x143c25287871586)))) (q (q (q (w 0x253412787810f06 0xf4c1f283e3083a 0xd3400e805f0de2 0x12362068750883b) (w 0x1bc6365840d0e9d 0x2bf2246c48d0d99 0x8cc22a893f0342 0x18ac3db87af1222)) (q (w 0x83c27b862f0c4a 0x143c46a846d09be 0xd3402f8099172a 0x742468429094a) (w 0x1e8620e8b910de2 0xe7446a84df11c1 0x14923d2c05f06ea 0x143c46a846d09be))) (q (q (w 0xc3c3d2837104a2 0xd3402f87a11102 0x1bc400e848d0852 0x1bd220ec41d1722) (w 0x10d42df452589be 0x174c20e801d055e 0x7421a841d055e 0x20841158b64883b)) (q (w 0x256c5718923041e 0x10945cc828915de 0x20d453745bf80be 0x94408e81a111a6) (w 0x2b8c170819f0336 0x2bbc2df842500b6 0x234402f801d069a 0x107431884a51732)))))) (q (q (q (q (q (w 0x1dbc20386cc869b 0x17c287834c8b7f 0xbf416c84ae869b 0x166c48b89130936) (w 0x1074577834d055a 0xb6600e843500be 0x15ea121c2430fc1 0x11b43c18ac3094a)) (q (w 0x129447f8a38869b 0x6ac31d8ade883b 0xec61d8867e8af7 0x32c07480270799) (w 0xb6237ac09b0c77 0x1d4a3d0cae71566 0x694204874d0762 0x260c0748095035e))) (q (q (w 0x17c16c80cb01ea 0x9c1c143b18f42 0xb6400e80cb0762 0x23645c28a2e8707) (w 0x741c1809b0196 0xe0e02f850f05b2 0x10944b143b1972e 0x20b454b802b145e)) (q (w 0x17c1d8809b00b2 0x24721d8c2d9003a 0x1ebc23684570a5a 0x1e862c487bd0b0a) (w 0xec442e809b1549 0x7600e82d90706 0x3bc0d284090d3d 0xe0e43482d980be)))) (q (q (q (w 0xec615280cf0799 0x2134204c2ab1045 0x6a40c947a590d2 0x69420586928fc3) (w 0x213402f87a507ce 0x2e5c5738ab30f4b 0x1eae06587aa9043 0xb6641082d90f49)) (q (w 0x1e9616c887b0039 0x208635c840d0d3d 0x208e38e840d0d71 0x2e54308820f15e9) (w 0xdc423580990972 0x1e9416c801d08c2 0x314410485d8352 0x93c1d882a5079a))) (q (q (w 0x26ac463885d04c6 0x26bc192831f086e 0xd4c16c801d0846 0x17c37884a511aa) (w 0x31434d42a58f4a 0xabc49383cd1043 0x6a425c42a5854a 0x231c23588ed10bb)) (q (w 0xc6c4d584610c7a 0x743788437094a 0x287231ec48d11aa 0x142c1c486950d3a) (w 0x189431a84f909ee 0x174c21384c311fa 0x2e5426f820f0c7a 0x264246830f078a))))) (q (q (q (q (w 0x98c1b8879906da 0xf8c1f3896b049e 0x235415283d307ca 0xb6400e805f06a6) (w 0x1bd416c42a58f4a 0x143c02f841f054a 0x2e7c32e42a580be 0x1a7c20287208713)) (q (w 0x64c020869e878b 0x118c08e832b0752 0xdbc07784371356 0x6bc00e809b0846) (w 0x13dc23585850ace 0xe243e085890f7a 0x3cc4be820f01ea 0x143c4bd80e515de))) (q (q (w 0x17c3d282a505b2 0x3960bc8a52803b 0x3944dc89a10959 0x17c2118371003a) (w 0x1e941528aef0136 0x324453401d85b2 0xf121c4ca970396 0x17c00e838901de)) (q (w 0x1e941528aef05b2 0x1a7c20286a2803b 0x763f6801c854b 0x1c1a16cc7f5136d) (w 0xe2600e86b7081a 0x98c0678a071159 0x26bc18f83b1049e 0x21a41a9801d1046)))) (q (q (q (w 0x28e418789ae86a7 0x11b427b862511fa 0x1bc421b83531722 0x2354103848d09be) (w 0xd4e1c4805f0a1e 0xd4e1a989271045 0x1e021c4c29d12d5 0x48c17f434d869a)) (q (w 0x10241a943a9840e 0x1adc20587088763 0x102c36643c5803a 0x10364b08228880b) (w 0x1e2c32381490699 0xdd41ce896b0886 0x11b420e434d80be 0x1e2c56187830f02))) (q (q (w 0xc3c18f88670f0e 0xc7c2218866883b 0x123617e87f30c8e 0x143c0a4841d0371) (w 0xb941a6848d086e 0x17c1a983b105fa 0x2af426f84048373 0xd4e1558358869b)) (q (w 0xd540de840d1741 0x69420582070d9a 0x6e41e288d7069a 0x197c20586508373) (w 0xd560d7858e869b 0x6e602f850f0371 0x7435b84070e15 0x2bbc12180b08763)))))))) (q (q (q (q (q (q (q (w 0x16fc5cc842909be 0x9c41da8b468163 0x114c09089b31182 0x13dc31287af11ea) (w 0x2c42928335040e 0x5245cc846d0852 0x137c1d88aef109a 0x6e431885bf11a2)) (q (w 0x11d443140b1886e 0x1ebc47e87bd08aa 0x10a425b86050c12 0x5242528b9908da) (w 0x18c421b80b105ca 0x137c1d88aef109a 0x2c60dc85bf11a2 0x1bea090c2ad10b1))) (q (q (w 0x204c0d0828915a6 0x13dc31787b70466 0x4845cc846d040e 0x137c1d88aef109a) (w 0x6e405885bf11a2 0x21344b5805e8487 0x1e7448d43b59736 0x255c57783b100b6)) (q (w 0x130c30d87b7055a 0x5241478427061e 0x2bbc46885bf109a 0xec2202c1b9076a) (w 0x5d437d440b840e 0x128c2bd8289093a 0x18ac47684b7097a 0x11b421a840b09ee)))) (q (q (q (w 0xc1417e84051732 0x16fc26f80b105ca 0x2bbc02f824311a2 0x101c32840b18372) (w 0x143c05841b98cc2 0x90e43a80b180be 0x1f02202c40910d1 0x6bc4a886110f6e)) (q (w 0x10141728305069a 0xf145c588d7040e 0xd3602f824310d2 0xd321e2cb2d1431) (w 0x10121a6c05f0a1e 0x21a446287f31712 0x2c402f834d0486 0x13bc4ea82888487))) (q (q (w 0x2344205887b1732 0x2bbc00e805f0a1e 0xd361218631109a 0x7a427b81bd09b1) (w 0x182431387bd0816 0x234423684b70c22 0x2e64219850f094a 0x25ac190807d051e)) (q (w 0xb9417e88670d6a 0x2bbc02f8631069a 0x90c42683b11736 0x128c491434d8162) (w 0x2b8c4ea849f0512 0x143c468840b003a 0xd340908b9900be 0xab4121884d15de))))) (q (q (q (q (w 0x4861218aef069a 0x17c287840b11a1 0xc140dc42898486 0x90c577805f0242) (w 0x2344236828906aa 0xc841478b990a1e 0xb9417e8867076a 0x21345778b9b0242)) (q (w 0x107c02f80b10486 0x18742e940b180be 0x286a090c5e30fe2 0x2c400e805f01e6) (w 0x1f0417985288373 0x1a7c32786ad035e 0xa2607183ca8487 0x17c07780f50485))) (q (q (w 0x93a0dcc1b90162 0xf941f183e70d52 0x2c4144836e8487 0x2564066869a8513) (w 0x2c407786a9049e 0x6e402f8289063e 0x6e602f82431726 0x2c402f80ef0549)) (q (w 0x6e61c181b90487 0xa961d4807d0f41 0x7402f89d50251 0x6a415288128253) (w 0x7405885b90246 0x3cc2bb80ef0d56 0x21ec00e80b10b72 0x3bc09486b100be)))) (q (q (q (w 0x4a60dc805f0162 0x18bc3db87c10c9d 0x1aac2368b0909ee 0x15dc43d81290d62) (w 0x6e407780f301ea 0x17c00e80b10b72 0x17c4b88ab28253 0x6e409481a510c2)) (q (w 0xaac4b142a58162 0x6e4058801d1322 0x110c09481a510c2 0xa9615284450226) (w 0x218415282ab1425 0x4a60dc8129034a 0x218409485e90349 0x2bec17f41b98486))) (q (q (w 0x90e00e87190e02 0x70411783a90e51 0x67c4c48243037a 0x161408e886b1252) (w 0xb44cd823305fe 0x1f407180e7079a 0x16e40798a1b01ea 0x17c20f801d0162)) (q (w 0xc94058863b086e 0x17c1cd841f0512 0x6e4058841f0f56 0x761c1805f0252) (w 0x2c400e86410371 0x2c64bb8798803b 0x7602f850f0039 0x17e32c88830e39)))))) (q (q (q (q (q (w 0x38e38388830cad 0x4ea00ec7ed0039 0x6bc32c412982e6 0x1c4404186888373) (w 0x20c10289948383 0x3ec33d8659035e 0x1062121c01d01f2 0x1044254289803a)) (q (w 0xbfe0768658854b 0xfc20dcc0ed0371 0x290a1a6c245048e 0x2e0a1aac01d0246) (w 0xc5e18b8431058e 0x22921c1c8451415 0xa544d9439b803a 0xec600e87d08753))) (q (q (w 0x110c08984451321 0x10162188a34876b 0x105a203ca1b0465 0x107c1fa4409803a) (w 0x17ec26e822687eb 0xa544e98b690b82 0x2a842854227803a 0x19a409186568817)) (q (w 0xd1e19e8346881b 0x2e220ec01d0ad1 0xb441de88850076 0x10642ea88b9109e) (w 0x194400e829505e2 0xee36586bb0d66 0xdbc1b8830f0b51 0x17043bc40b9803a)))) (q (q (q (w 0x24b40de89388833 0x216c4e284db0a4e 0x1ddc3868419061e 0x144220cc01d0866) (w 0xe0c2ff4475883e 0x179c2b281628707 0xe0c4d98491085a 0x1cac3918295094a)) (q (w 0x2c540c3844b0e3a 0x58e1e984bf0a1e 0x12363a78aa1091d 0x11d2098c1311649) (w 0xea20b1c3f502c6 0x1c7439587230706 0x180451e867e8707 0x584280848d043a))) (q (q (w 0x30c451822b099a 0x250a256cac7084e 0x277438384ad02da 0x2764029836d08b6) (w 0x2ce433144ad803a 0x16142b381910082 0x29b407681a90466 0x13342808201043a)) (q (w 0x14c4ee8ac71146 0x250c0b6801d02c2 0xdb422d84ad13b2 0x143c0b184270706) (w 0x12b623a83d307ea 0x1c1c33f88f70abd 0x204a25bc01d0e8e 0x1de449683a90bf2))))) (q (q (q (q (w 0x1c542af868c8753 0x17543db88f5157e 0x5841d484170bc2 0xdd421380c30456) (w 0x29ac59843a9803a 0x14c1d484b6882f 0xdd428783d313b2 0xe0c256801d074a)) (q (w 0x11d42878163084e 0x7ba1d4c3d307ea 0x157c1c68587111a 0x2a84383867f096e) (w 0x12b63a387490e62 0xe0c1d484d101a1 0xfd423a850f084e 0x1294598438387a6))) (q (q (w 0x1c74395872300a6 0x137420543a9803a 0x23d423f85010c6a 0x5b4246811b0436) (w 0x148a10dc22b02c2 0x5b42f3811b027e 0x30c115821b085a 0x1b5c3a4844b097e)) (q (w 0x72427884bf095a 0x143c1e989d90dde 0xa5455682a4827f 0x86e00e87790cc6) (w 0x8cc0c7820102bd 0xa242f087b710fe 0x46c23f821b13ae 0x6a400c816102da)))) (q (q (q (w 0x3ac076822b036e 0x6600e8053017e 0x2740b080f70435 0x14c0d480c30456) (w 0xa5402380b9003a 0x7402987790d86 0x133c5a185008173 0xea0afc47f14da)) (q (w 0xb2403e81a91606 0x4740a7815306de 0x8742808463099e 0x5b408d847f02be) (w 0x30c114822b004a 0xee0e4824b07a6 0x2e20afc1a91669 0x4fc0e480190076))) (q (q (w 0xac41e9850f0752 0x276400e80530496 0xee1e9850f0752 0x1a140d480471491) (w 0x74386892d0d86 0xdd402984b714ea 0x6400e83a513b2 0x7244ec8053096e)) (q (w 0xf4c00e83a506ea 0xea401d824b0a1e 0x58c1c185e307e2 0xf4c23a850f069a) (w 0x2cf4385401987ea 0x1bcc00e877113b2 0x1bca01dc721162a 0x143c3b28b151662))))))) (q (q (q (q (q (q (w 0x1c843b684a50076 0xfd41e980190e8a 0x1cac1e982268033 0x143c23a403b8e3a) (w 0x271c0f78a748173 0x274c3e8888d0c0a 0x1d243988aa10e9a 0xea09fc01d0e8e)) (q (w 0x175a0b1c3f5162a 0x58c20c81b7803a 0x13c425f83d3027e 0xfc4158834d08ea) (w 0x6421985e30172 0x4fc0e580d0827f 0x7ba01dc3f50076 0x1e8c4f3888d08de))) (q (q (w 0x12943b3873513a6 0x1d94158801d05de 0x12fc1e980b907e2 0x1db43a284f10bc6) (w 0x10cc23a803b0ed6 0x13451340198032 0x18144a9805f08aa 0x1ca423687d110b6)) (q (w 0x5dc56e84270862 0xee00e80190e5e 0x23e202fc5d70e45 0x1f4433d86590b0a) (w 0x7439780f901f6 0x7401d805307ea 0x6a417788008173 0x2e418b87230e52)))) (q (q (q (w 0xec029872f0032 0x271201dc01d0e3a 0x22c205cc33d0686 0xfc2068c2c7057e) (w 0xd3418b80d10172 0x34601d8019083e 0x10c41da84050241 0x3dc23680e28243)) (q (w 0x161459e84070e26 0x740d487d10c0a 0x2bec02387e0827f 0x217c09f87530d9e) (w 0x14c077801d13d6 0xfd400c80d10242 0x30c5ae40d1803a 0x641fa80d10756))) (q (q (w 0x278c386403b8076 0x48600e887881a3 0xee287803b0a21 0xec1e9805f0e39) (w 0x5e424f405f803a 0xfc415f82c700be 0xd3400c83170172 0x7442d40198076)) (q (w 0x17e00e81848077 0x1df205cc01d1679 0x175209fc01d167a 0x7404641638762) (w 0x6165318752811b 0x37a06dc01d01b5 0x741ae40df803a 0x87600e841a8437))))) (q (q (q (q (w 0x38206ec01d01b9 0x7440e40e1803a 0x92e00e83bc844f 0xd82152c01d0829) (w 0x741b142b1803a 0xb2600e835e858f 0x20a218bc01d0785 0x74168433d803a)) (q (w 0xb4e00e82d285a3 0xb52167c01d059d 0x743e742d5803a 0xd3600e883e8687) (w 0x1f9a1aec01d0f75 0x744e8435f803a 0xd8e00e857c86c3 0x274a1c1c01d0a19))) (q (q (w 0x743e543a9803a 0xed600e89ea8757 0x215214dc01d0535 0x743e643bd803a) (w 0xfd600e88508787 0x26921dfc01d077d 0x740294405803a 0x4e00e801280a7)) (q (w 0x279a205c01d0fb9 0x743f54415803a 0x106e00e87a68833 0x1fba20fc01d09cd) (w 0x7431b4475803a 0x12b600e8ae8891b 0x17ba25bc01d1021 0x744e544c3803a)))) (q (q (q (w 0x136600e8a40899f 0x2a32273c01d10f9 0x742de44ef803a 0xf0600e83c089f3) (w 0xeda285c01d0c71 0x743e943b7803a 0x149600e8b688a1b 0x1512294c01d16c1)) (q (w 0x743ed4545803a 0x15ee00e8b2a8ad3 0x1b422bec01d139d 0x744004587803a) (w 0x7600e8b048b13 0x1a3a2c7c2110755 0x66c02945a981fa 0x16fe4f286cc8b7b))) (q (q (w 0x1ada2e0c9f90561 0x14a1e2caf3078a 0x21cc16345d3833a 0x178e01f80de8baf) (w 0x21622f4c03d01bd 0x1f2414445ef853a 0xe1c1c6859c8bf3 0x180602782e08bff)) (q (w 0x181414482bb0975 0xb4a304c2f50baa 0xf5c144461b808e 0x754565461d85ce) (w 0x120a0eac1fb06de 0x211420444839276 0x55c37b462b8b1a 0x18c640a80de8c5f)))))) (q (q (q (q (q (w 0xcce19980751211 0x242a0c7c141031d 0x64c03680110282 0x201443f80df01ba) (w 0x18e645d82888c6f 0x12e431dc14b1019 0x4b60c7812c8c7b 0x63e3db86370465)) (q (w 0x1fc055806b01b5 0x1edc43f853480d7 0x7560ea85008157 0xdf41d588450549) (w 0x14d64028382854b 0x121231bc7b70705 0x149c57f46418222 0x9fc4c945498a92))) (q (q (w 0x6ac3d6427f850a 0x1b461ec824a8c8f 0x11a22d7c5af05a5 0x19c1864469826a) (w 0x1bc618a808c8ddf 0x19ba379c315062d 0x14a37dc69101fa 0x201406e47018326)) (q (w 0x16c01747098b6a 0x1e86155895b15c6 0x24ca384c70905a1 0xdc1a147a38762) (w 0x1e9e04983428f4b 0x1a923d5c2010f45 0x185c01d47ad8736 0x1f061e982888f77)))) (q (q (q (w 0x19fa3e4c8ed0769 0x27e41d547cb81fa 0x1f3e0d784ba8f9b 0xed43d188ed09e5) (w 0x1f463e682c689e7 0x3723e9c6270705 0x11c3edc3ab0a56 0x1f9e51f83a88fbb)) (q (w 0xed23f5c8490769 0xf6420442d785ae 0x1fbe05a80da8fdb 0x123a3f8c5fd0769) (w 0x13e40f5448f8c1a 0x11543f483b48fe7 0x2006102857a8feb 0x1472406c2f90511))) (q (q (w 0x79c0f5881180de 0x1e8c1c181ad0c4e 0x1f560d787d4902b 0x136216bc29505ad) (w 0xf641cd481d8246 0xa5e15982969047 0xace1bb837b0b39 0xba617682e90b39)) (q (w 0x95c2e0c5c10755 0x51c003890a9053 0x37c056823300d6 0x1ae188821a800f) (w 0x2a440cf804d0375 0x7d4011819e815b 0x124e3f88492828f 0x64a3f8c2070e5d))))) (q (q (q (q (w 0x1c5a41fc11d083a 0x5e411545bf8b7e 0x64406f8ade9097 0xc32426c87f100a) (w 0x5dc2504285850a 0xaa4518430d855a 0x814041835c90a3 0x2156043829286bb)) (q (w 0xd3242dc04705a9 0x175c4f24861807a 0x8c50345d78126 0x21a617784c290c7) (w 0x1d0a435ca3b0ca1 0x1d443a7874d14aa 0x237c3bb47438e8a 0x1d5c201876490e7))) (q (q (w 0x15e43a344038ef6 0x2a6c16447578d86 0x21e601d887114ea 0x2c4a43ec1a912a1) (w 0x6a43d183c30416 0x1b7436186850eca 0x12e2440c7730e6e 0x21ac35e488594d6)) (q (w 0x1f263e484bc90d7 0xd26594834909d9 0x100e3bd88730805 0x13b612882b10349) (w 0xb94205850f1575 0xec43884ed05c2 0x72c03e809b00b2 0x227e2b8885c89db)))) (q (q (q (w 0x13142638429119d 0x185c0d28a8f098f 0x1052452ca8b0076 0x11ac13582e105ca) (w 0x2a2c45284dd0a02 0x6f4287837500b2 0x72c04d809503e2 0x5b452944ed89da)) (q (w 0x118c41b84450236 0x10dc0fa81c509da 0x15f43a144ed8396 0x100e201803b0c2e) (w 0x229654589db113d 0x11ac28084dd098d 0xdd40d28a8f114a 0x185c30287431516))) (q (q (w 0x100c029803b0762 0x26c03e843714b6 0x7c40fa84ed012a 0x1b62201c1bd0396) (w 0x143c0fa840302e6 0x26c0648b7d01ca 0xcfc19544038396 0x2dec1b38208898f)) (q (w 0x57c36144ed819e 0x57e3618a7d0d7a 0x216a36cca7d0d85 0xf0a00ec01d0a96) (w 0x30c349854b80fa 0x7c1a44743816a 0x8aa452c69f0456 0x1a4a453c4030e86))))))))) (q (q (q (q (q (q (q (q (w 0x229c00f83490af2 0x100c03e8743114a 0x5cc431819e8e87 0x11c364486383ea) (w 0x29a453a86a4914b 0x143c11580cf0186 0x1d0c02948a786ea 0x275c556474390c6)) (q (w 0x33c1e1815e9163 0x1f4235822b016a 0x100c43180530a1e 0x57c453850082bf) (w 0x105a0afc74303e2 0x105e35e86c30db2 0x13b420b85791315 0x14c03e850106ea))) (q (q (w 0x3dc2e7839a882f 0x9243ef809f0eae 0x1a417287ff0616 0xb400f802500fa) (w 0x1844435430b84d2 0x6a448c884d0c62 0x11fc0ae81590616 0x111427f811b0902)) (q (w 0x5e4016841708d6 0x57c0b0822302da 0x143c43180530e86 0x7c403e81c50396) (w 0x10c44041598806 0x12f20afc3430736 0x20aa185c4570316 0x254c44f830b07b2)))) (q (q (q (w 0xec401d83430c0a 0xe6a185c15f04a2 0xc2c36184178db2 0x11fc135834b0132) (w 0x209408d82e305ca 0x5b40bc802d15c6 0x1f40e280250446 0x218c029850f02b2)) (q (w 0x5b6222846b0806 0xec41cd8605113d 0xb944ad822a84d7 0x29a2135c46b04d6) (w 0x8ac185c0cf0186 0x9ae029850f04d6 0x116c17180230455 0x9ac1568a93086a))) (q (q (w 0x218c0ac81cb02da 0x2d41e1869282db 0x5e403e822b128a 0x2b2c4f0426b8806) (w 0x1eb21acc20906b2 0x30c4ad830b05ca 0x1a4c534815e8617 0xda404c85010692)) (q (w 0xb8c28a835905ca 0x9400f802d15c6 0x118c0f881c50456 0x9ac185816d086e) (w 0x564287886300a6 0x72c03e81f50806 0x255c156843682b3 0x33c44c415f92aa))))) (q (q (q (q (w 0x7160ba849c82db 0xc24182874b049d 0x7c60d484bc8397 0x296a135c2770c75) (w 0x5dc4654309826a 0x2a9c033895a8617 0x46c0978a908693 0xb8c15e82e0825f)) (q (w 0x1e6c1a686c2857b 0x100e22e855c86b3 0x14a0acc15903f9 0xdf4204445b8242) (w 0x12061be821c88bb 0x5fa0acc15903f1 0xc9404f417f888e 0x72e18381ca893b))) (q (q (w 0xcca0a3c223028d 0x13c45b842238472 0xcce0788658860f 0x684276c89300a5) (w 0x1ada27fc2331026 0x195416f4515840e 0xfc52c46318f52 0xa04201465596b2)) (q (w 0x100e26186ca8503 0xf4c1e688530d35 0x21cc3fa47438766 0x1ffa3abc7770ef6) (w 0x135a3cdc023004e 0xf64341425584aa 0x135e10e828906fe 0x1ea634180830e15)))) (q (q (q (w 0x1eb633d820f0e5d 0x1d1c3bc857105ad 0x15cc0f642d78eca 0x1ffe04c81008feb) (w 0x1b3a415c1af09e5 0x1fc438145158a2a 0x218e0d78650909b 0x1082435cb010d85)) (q (w 0x1d3433f875316aa 0x107e20f867e8843 0x86a2d8c0370b61 0x13c07f488184ae) (w 0x277c10582329133 0xe4c24a859d021a 0xf3449a83d0913f 0xec4a98458914f))) (q (q (w 0x126c0bf84a09177 0x23161558b6e82ff 0x1fe2463c0870d15 0x8dc20248c9855e) (w 0x2b215ac2cf056a 0x20d42e240ad82ee 0x83c367440594de 0x6ac27748358ce6)) (q (w 0x246c3ca48cf8082 0x81434147958e2a 0x235607d865891a3 0x235e35884750d55) (w 0x12ea46cc2f30f9d 0x15f43be48dd8352 0x253c00c48df8ea6 0x52c0a084548033)))))) (q (q (q (q (q (w 0x9ec40384bc91c3 0xe641b7427b84f2 0x10a439448078642 0x299c38a48e58e56) (w 0x23d61be840a91d7 0x9fe281827f049d 0x175a281c56302c9 0x203c25045d7806e)) (q (w 0xab451144a18936 0xd1453f824e901f 0xa961ec82a4868b 0x6f43ddc7bb0991) (w 0x69c01e818e91ef 0x1e14560875891f3 0x10ee220843b0ece 0x19ba220c37d0435))) (q (q (w 0x1e4a3acc6611622 0x1e3e3c7879716ce 0x1b243608a550d95 0xeac2058b0691fb) (w 0x7fc0ad8ac891ff 0x1e8a484c44503fa 0x1fbc11549118f3a 0xeac3d1852b106a)) (q (w 0x23e41c147ef8352 0x15a60d485689237 0x4a248ec2ad1409 0x2b8c017412980b6) (w 0x13c4ad82a1006a 0x248e20a86ac806b 0x1ab225bc429096d 0x8ac34d49278986)))) (q (q (q (w 0xb944ad8ae31253 0xac01689289257 0x14c474869a9253 0x24ac26181a10352) (w 0xf4c1e685ce91d3 0x16f2499c39b125f 0x29e425185c911ba 0x24cc0148023093e)) (q (w 0x23a435683b10c0a 0x24ac28786a51252 0x23a40db869e91d3 0x16f20dbc50f0d4a) (w 0x130c495c1a10352 0x6dc2e782af0d5a 0x1a7c177802d004e 0x6de28786a511d2))) (q (q (w 0xf34499c0cf0d35 0x143c35283d30b9e 0x1a7c177839b036e 0x6de28786a511d2) (w 0x382474c1af0f45 0x2dd4023819315b6 0x4444b440e1816a 0x24e60b98a52926b)) (q (w 0x24ee34c80b90d61 0x11e40a2493f836e 0x16243e484c30856 0x27640de86af099e) (w 0x1a54353869b1146 0x10ae0d481b70d62 0x133e0d484f30815 0x202a215c42b127d))))) (q (q (q (q (w 0x1f1c100812d01c2 0x201443f81dd06be 0x3861d886250706 0x148c23c820d0c59) (w 0x1894070833105d2 0x2c243f383b10c0a 0x1a5435389d90d5e 0x6a40db86b10d3a)) (q (w 0x10ac34d88a3037a 0x6dc02f86b081c3 0x3860d480e10d32 0x8c0cf882f0705) (w 0x5cc451822b037a 0x6dc34c86b10d36 0x238a215c0e10d2e 0xd4435044f38132))) (q (q (w 0x1f9c1e188d7154a 0x6f43578b091196 0x2d40678023028e 0x281c45189d90d26) (w 0x10ac34d81731272 0x6dc35880e10d2e 0x24cc41240e18596 0x193c48d8692828f)) (q (w 0x16c027805900a6 0x1a7c34e86950d4e 0x1aa40a3817381c2 0x1aaa0a3c0e10d3e) (w 0x128c22f8427080a 0x24741dd830d1256 0x1a7c0db86b102ee 0x16221a8c25101c2)))) (q (q (q (w 0xeee0db86b10352 0x219c0d4832f167d 0xa941d886a50c0a 0xeec35589570d42) (w 0x1ac434e86950d52 0xeee16f82e5036e 0x193c1a881af124d 0x1a8415286a5060a)) (q (w 0xb7c17281b70d62 0x5cc17183bb0d2e 0x38434f81470d46 0x6042368922854b) (w 0x1a5c15282650d56 0xb7c17182e50776 0x1ac40a386a302e6 0x24a4070869f036e))) (q (q (w 0x51e12885d681c3 0x56e231815b1551 0x27320b9c37d0b0d 0x209a0dbc813108e) (w 0x209a152c3250456 0x93a1a8c8ad06d6 0x1645af42bd857a 0x74c0e643bb8886)) (q (w 0x99445082bc83a7 0x10161478321057b 0x1dda12ac2550a01 0x2afc371442b96b6) (w 0xa2222fc1070216 0x81c40a45d78f66 0x21042318717023a 0x6a42358ab10dfe))))))) (q (q (q (q (q (q (w 0x1e1437284c3082a 0x18b63cb8487086e 0x2be427182e90ea1 0x277c37f866d06c6) (w 0x6840d481af096a 0x12943c2873f0dca 0x30c35742e985ca 0x20320bac1750456)) (q (w 0x14c225ac1ab1152 0x9442c944e38a2e 0xd0c2fe87548a63 0x48437f4593876a) (w 0x227a34bc68f041e 0xe3434ec5850c12 0x29d41d88387151e 0x1e1439f86e50352))) (q (q (w 0x1a5c347840f0dfe 0x28540b687508d2f 0xed447683d30a12 0x5b634b872d0dfe) (w 0x1f9234bc2050241 0x82c1ea83d705ee 0x1b940908a750816 0x1dbc37f87850e7e)) (q (w 0x6a41d8869c8d43 0x1bfc3c2873f0dca 0x2a3c1c7838d070e 0x5b4347840f0d42) (w 0x68c10587a282db 0xe3e2878796870f 0x5b43bd8121041e 0x1aba0b6c68f0dfe)))) (q (q (q (w 0xc5a34ec16d01ee 0x84405b83c300e2 0x18e416846a18756 0xf441e5828d07a6) (w 0x17543e083c68c73 0x3743848547051a 0x246a1e3c639016a 0x19b43c2873f0dca)) (q (w 0x17322a3c6ff0d3a 0x3ac35745cd851a 0x5b62a386cd02da 0x2d42a54547940e) (w 0x151e2a380c90d9a 0xe40ce811d0fe9 0x5b439f8343006e 0xb4a2a5c03b0a4e))) (q (q (w 0x74444342d386ae 0x18e604a88e283a3 0x192234ec02d05c5 0x102c351c27913be) (w 0x254420a873f0736 0x1e143c983b10c0a 0x205c35746b18dca 0x1dbc358839b07a6)) (q (w 0xc1c3cb46b19046 0x12940ba87928dc7 0x1e1439f860903de 0xec4396863502da) (w 0x13c4358841104ea 0x2c643c944118dc6 0x31c1468a1f0456 0x1dbc1e9850915ae))))) (q (q (q (q (w 0x1cb420889e314ea 0xed42fe816d0d5e 0x1d44555866c8823 0xb940b682ef05f2) (w 0x1e4c587872c8dc7 0xa344d081610922 0x15416f819d0336 0x12cc37187510cda)) (q (w 0x10440d082ef05f2 0xb941da85fd02da 0x13cc347419b8d62 0x5b4103820f0e2e) (w 0xbf42a944118402 0x1044176863c85fb 0x1e8c26184a50c0a 0x112c37287930762))) (q (q (w 0x6840b6875102ea 0x119a176c7610e5a 0x292c0cb839d12da 0x151c17682650ff6) (w 0x66c3bd87870e5a 0x8ca0cbc76102da 0x1e5c316841105d2 0x1d840cd877b0a1e)) (q (w 0xec42c283b50bfa 0x65c0b68ad30f26 0x5d439641978e5a 0x1fcc02f417582da) (w 0x1c5c2df8093040e 0x189c40280d5032e 0x59c48442ed8706 0x16a20b3c1351082)))) (q (q (q (w 0x19b408e8815040a 0x160c01b854b033a 0x59c38b85bf0126 0x1cb42a38383100a) (w 0x1dec3c286e501aa 0x10dc0cb816d0336 0x3cc347416782ea 0x66c3bd82050823)) (q (w 0x7ac043841088cf 0x1dec08e83830c4e 0x1b3423381970336 0x17452d441182ce) (w 0xd2c0b68411033a 0x1b340ba8437032e 0x207c184441182ce 0x1b342088717026a))) (q (q (w 0x65c1a5816d02ce 0x1aba0b3c175086e 0x5d60cd877b01de 0x238c35780f9013d) (w 0xd2c0b6819b0ef6 0x1e8c1008175032e 0xe3a0b3c1670342 0x66c3bd816705da)) (q (w 0x18b20b3c1750d9a 0xba40cd877b0a1e 0x1cb458787930f1e 0x1dec0b6850f0f2e) (w 0xec430284350336 0x59e0b383b50bfa 0xbcc1d585b3077d 0x32407380590cfe)))))) (q (q (q (q (q (w 0x255c40e868a82db 0x5e434684ad0cfe 0x19e41158161005a 0x3d4326816d152e) (w 0x24e433b81a90192 0x19c20b6c67b0846 0x26ac345417581f6 0x23e41b1805308da)) (q (w 0x59c21b838309be 0x19e4343867d0cea 0x129434881af00be 0x19e44a289d90d1a) (w 0x19c434881af00be 0x19ec28781750c9a 0x59a0b6c16d0ce6 0x1cc264417594ba))) (q (q (w 0xf541eb8896832f 0x93c12f89bc8337 0x270c05842e99006 0x1c32176c3eb07d2) (w 0xf41ac438f9282 0x1c3406c86630126 0x5b6041816c877f 0x109c26084db02cd)) (q (w 0x5b457643d5861e 0xf5e526816682db 0x233a1f4c4d502cd 0x2d43ed43eb85e6) (w 0xb5614a82d48823 0x106a211c0f902d9 0x124618a846789be 0xf761ee84a90919)))) (q (q (q (w 0x2d8a256c5c50e51 0x2baa259c2ab130e 0x59a260c40d0082 0xc940b344d5916a) (w 0x73e25f81ce864b 0x59a0e3c1c702cd 0x134c0b344db89d2 0x10c6218816689a7)) (q (w 0x59a21bc4bf086d 0x13440b344cd899a 0x132e265816689a3 0x59a195c4bf0655) (w 0xc8c0b343218642 0xca625f83288647 0x59a196c4bf0659 0x12fc21a44e9929e))) (q (q (w 0x13ce4188166886b 0x59a2a3c4bf0fbd 0x17ac0b3454b8f86 0x16a641d81668aa7) (w 0x59a2dfc79902cd 0x27dc0b3407780ee 0xe8625f83a08bd7 0x28ba316c89b02cd)) (q (w 0x12fc4dc463d897e 0x182e30581668cdb 0x29920e4c1c902cd 0x2a740b34677897e) (w 0x1a4656a81668d1f 0x2b12357c4bf1585 0x27040b346b1897e 0x1b8e41381668d9b))))) (q (q (q (q (w 0x59a372cae502cd 0x6640b346ff931e 0x1c2644581668333 0x59a38bc84302cd) (w 0x12fc0a441d783ae 0x1bde25f86f68293 0xb6235ac6b502cd 0x12fc1a942d9897e)) (q (w 0x1cb63fc816686a7 0x612058c0b102cd 0x12fc3174185897e 0x75625f81d48c5f) (w 0x59a39fca5f02cd 0x12fc3ab475193b2 0x127624e81668eab 0x59a0afc4bf02bd))) (q (q (w 0x12fc2634757913a 0x1d864fa8166898f 0x59a3b7c4bf114d 0x640b3477b9192) (w 0x1e1643a81668033 0x10ea1a2c34502cd 0xd440b3443b897e 0x95612a816686a3)) (q (w 0x59a202c40502cd 0x201c0b3461f8c3e 0x12fe25f88fe8f0f 0x59a152c2a502cd) (w 0xbb40b34347868e 0xbb63ce870082cf 0x12f415d82790fc9 0x1d0437388ed11ba)))) (q (q (q (w 0x46a15dc1a90f12 0x4ea0d9c1b30362 0x22ba02bc05702ee 0xb444940bd817a) (w 0x7aa380c05d12ae 0x286c3d147898fa6 0x1e4e0148b1e8f1f 0x15461da84290aa1)) (q (w 0x12ea3cbc74d0e9e 0x2a7a3ccc6c30fc6 0x9ac25c479d88da 0xdc480426b8976) (w 0x1ca45a787028f67 0xbdc48247c18e56 0x1c8c2be871c8f87 0x1f7e2be87068fb7))) (q (q (w 0x1c1c32b82650c01 0x1f96172857d05f2 0x1fce38c8a1b06bd 0xd7c50d80f90d31) (w 0x1c1a3fcc37509e2 0x26742f180b50792 0x1c2c18780fb0cae 0x14ac4fc87b90592)) (q (w 0x2bcc1f786790756 0xe741d383ad034a 0xdd438887f90e32 0x1ee21d3c6b70d32) (w 0x3bc1d343ad8f9a 0xdd43f943a78d32 0xfbe18784d28793 0x123a269c91b0dd1)))))))) (q (q (q (q (q (q (q (w 0x2c3c38a88eb094a 0x8cc10586e90e06 0x19e432b891b035e 0x16142fe80f901f6) (w 0x1b4c38783b1076a 0x10d407786b70e0a 0xd7c179882a8417 0x143c50d86570e32)) (q (w 0x123e38380f901f6 0x3e433c8a1b12e5 0x143c38c83b10c4a 0x123c212887b034a) (w 0x3ec32b420b8416 0x178e5878990891f 0x1c0a374c431161d 0x1b4c38784d3162a))) (q (q (w 0x123c07786b70e0a 0x9dc0a588bc891f 0x134e0ef84c484ef 0x15fa3dcc03d09cd) (w 0x22cc0f3457f82d2 0x17dc3e447f383d2 0x1fe6067862c8bef 0xa963fc86e50549)) (q (w 0x1c1c4ae857d0e19 0x1fe6388878506ea 0x256c27448078556 0x1e1438884b1100e) (w 0x2b6438147f98ff2 0x261c34c4807864a 0x16fc152843304c6 0x201c3c287110ff2)))) (q (q (q (w 0x1e1607e8656854b 0x1a6412287111189 0x93c19d84b28ff3 0x180a403c6990e22) (w 0x169c252871511d6 0x1c3c1368619112e 0x10dc38a87070e0a 0xadc383827f100e)) (q (w 0x1c441d485fb0816 0x278c3858a7507be 0xbbc1ba83a70e1a 0xe9c38683750816) (w 0xc4c19c841a8b4f 0x2b3423984f48627 0x1b4c38988eb0626 0x102c53a82b70e0a))) (q (q (w 0x1ef41d3870d06ea 0x4a189c7190076 0x3dc1d74013862a 0x1a6420582f90cae) (w 0x1f941ba83a70e1a 0x1c341ba840b0b4e 0x278c3854339874e 0x11ce1d3870d06ea)) (q (w 0x169c38883a30791 0xce413f83128793 0x3dc32b82f10e0e 0x1c441e481a5075e) (w 0xdd420584730d32 0x9fe2d383a70e1a 0x1c2c13f87f90fbd 0xe9c386837513c6))))) (q (q (q (q (w 0xbc654a811a84ff 0x198a189ca830e8d 0xce6342870d1002 0x1f9a1d3c07d0155) (w 0x23440f543af862a 0x3bc07043c98e16 0x1246214849088e7 0x1b3422381c50f06)) (q (w 0x13ea27ac4430892 0x7f42648201089a 0x1f1443b8139037a 0xc543c583ad00fa) (w 0x225422184490d9a 0xec30b88710f7a 0x464089811715ee 0x64402382fa889b))) (q (q (w 0x15942db81650c8e 0x162415c859d0b2e 0x103c39c843914de 0x11341bc83810922) (w 0x217c27a80530352 0x110c36683b511da 0x11cc52c87690892 0x225457b850f0f16)) (q (w 0x1c9c0898119022e 0x4e411081fc8573 0x44c08c836f073e 0x2640bc87ee8443) (w 0x14c195822100fa 0x11cc223824d038a 0x1c9c36682b90a1e 0x1a22110c4430892)))) (q (q (q (w 0xdd41cf84fb041e 0x10a42e282510a8e 0x93423682210f06 0x1ef415c850f0f16) (w 0x1c9c366803b12a6 0x45c57b84430892 0x199a110c1190226 0x1ce436f84391236)) (q (w 0x64c298861a8573 0xb9415c81cb008e 0x210402981a9049a 0x64a0e5c443088a) (w 0x111422180470dd6 0x1a407e801a8573 0x8408b8113036a 0xdc01e82df16b2))) (q (q (w 0x118c230811d0326 0x21240e582b90e96 0x14c0d483b510be 0x11cc52c82211082) (w 0x46408984450886 0x1404507401b822e 0x149c1ba8aff0402 0x1114224803b0b3e)) (q (w 0x1c4408b81190226 0x4640898413112a 0x118c08e801b022e 0x7020dac443088a) (w 0xec29381eb01fa 0x35408c81170caa 0x143c50787110226 0x46408981b50e96)))))) (q (q (q (q (q (w 0x6c231811d022e 0x110c42b8443088a 0x285c0e041b5888a 0x143c50781eb00fa) (w 0x1c4408b81190226 0x4642878a0e8383 0x1d2a0e5c1170226 0x1e0445081b505aa)) (q (w 0x2a8c3c141b58ed2 0x254c42488d3036a 0x704128803b076a 0x72c3e98aff0eb6) (w 0x6c388850f0f16 0x114435784f6836b 0xb1c128846515ee 0x44c2218119062a))) (q (q (w 0x4743c58445022e 0x110c03b88710f7a 0x24c3b4824d0892 0x44c08c8117112a) (w 0x1c4428781cb0076 0xe4203bc1b50036 0x190c47382750b8e 0xd840e280830f06)) (q (w 0xcdc3ab81bd039a 0x11b456880530d5e 0x118c57b850d0246 0x45c08984430232) (w 0x1ce436f8447088a 0x1ef41a5811d081e 0x1e2c1da88ed0076 0x143c0da80770e22)))) (q (q (q (w 0x14a03bc01b0396 0x1c4439389390172 0x1b1c00d850f0f16 0x6f43f3401b80ee) (w 0x31c53d8229061e 0x1c9c35886a907ce 0x143c08b81190226 0x110c00d84490d22)) (q (w 0x14c58a86a880ef 0x143c3c5805f0352 0x93419441b58e4e 0x1aa41f38a7a8383) (w 0x112422186cd0382 0x6d438880770036 0x81c0b9401b8e4e 0x277c4e3864880ef))) (q (q (w 0x1ce436f8439094a 0x276a0b9c01b0eea 0x21a42be8a0b0d46 0x1dd439c86df0872) (w 0x6d61d886050036 0x1e8c25c814b0a45 0x1b7c21c81730c92 0xec430289c70e72)) (q (w 0x52e00d8775094a 0xa2419b82f5113d 0x271c0a5852514ea 0x12940da874b1142) (w 0xd2c39c86df0872 0x24e452c8a47108a 0x1dd408b81190226 0xec430285850036))))) (q (q (q (q (w 0x111c22181c50f06 0x6c28884f10e4e 0x1404183878a8297 0x11142248a7506ea) (w 0x484100801b0eea 0x12e20b9c14b00a6 0x10e428488dd04ee 0x6c3ba87390dbe)) (q (w 0xec430281210352 0x52e0b9814b00a6 0x5ce1a7802d0c65 0x21e20dac2f90f9d) (w 0x52c44a837f010a 0x1aa40b98a59018e 0x6c3ba83d90ed2 0x45c089872707a6))) (q (q (w 0x3dc34441738232 0x14240da8b5902e6 0x1dd435483b10c0a 0x44c08c81170036) (w 0x14043e187aa82e7 0xe6c1ba86fd06ee 0x111421c844914ea 0x6c3ba87390dbe)) (q (w 0x46408b814b112a 0x1ee200dc1730226 0x103c3ff41138356 0x64c08f888e822f) (w 0x2941da857b10be 0x1b241838117013e 0x1acc36281dd006e 0x194402d8053034e)))) (q (q (q (w 0x9740a08a72822f 0xb1c0c9837b002a 0x15ec438885f0592 0xc3c0d3803b076a) (w 0x112c32886b30d8a 0x14c01b807d0d7e 0xf4c08e84b4802b 0x151c5c683cd135a)) (q (w 0x103c011803711e6 0x9c42c865104ca 0xb2c00a836700a6 0x46600d805b022e) (w 0x104c08e846b0ad9 0x46421b411f92aa 0x9c42c82e5023e 0x19440d38117002a))) (q (q (w 0xdc165805b00a6 0x543a886b8802b 0x45e07c8692802b 0x4663a883530659) (w 0x143c41a411f8d72 0x230c18288630f46 0x50608f809906d6 0x52e17182ad0805)) (q (w 0x13c0a582e50c01 0x543f1814a82e7 0x504361836b02e6 0x2a145114015823e) (w 0x218c0d4804f00a6 0x47c1b580150342 0x47e4018600802b 0x506027880305b9))))))) (q (q (q (q (q (w 0x540a5c07d0685 0xf41a14173806e 0x5ce0b982e2836b 0x1a8424980430bd9) (w 0x1d442148343070e 0xab433086590cd6 0x196c32686690556 0x7060da828d0cca)) (q (w 0x112c0af89ad0809 0x72e0d38860838b 0x7d40e5822f0cb1 0xb401581c5023a) (w 0x2640b982e10382 0x70603e801506ce 0x34c080834110cd 0xc3c125869b07a6))) (q (q (w 0x894390858f0036 0x67c0fa82e10042 0x14c155802d0056 0x5cc14680990382) (w 0x116a013c173004e 0x13c0f98201033e 0x7060b9802d004e 0x2dc4280846b03e1)) (q (w 0x181430b84c910e6 0x14c0de83b10076 0xc3c0cf81c503f2 0xcfc19082e506ce) (w 0x1ddc23687548397 0x15742808b710efa 0xf6439141f3823a 0x181442787210496)))) (q (q (q (w 0x14c235822f03e2 0x7d40f988cb0826 0xb941b3830f0396 0xc0c1908437067e) (w 0xa3417083051006 0xaac013804f0382 0x5cc015802d055a 0x1a041a140278036)) (q (w 0x72e07c869a8383 0x8401580d30d35 0x464193834114c2 0x14d429441f1804e) (w 0x1a6c07b8a2300a6 0x27c03e811903e2 0x50200ac015004e 0xaac0b940278036))) (q (q (w 0xc3c3e84015802a 0xdac03e81a504a2 0x19aa00ac0150283 0x5ce32b8669169e) (w 0x7c63318b370511 0x47a051c0150145 0x6c051832106d6 0x12ec1a18ade83e7)) (q (w 0x127c25183b10c0a 0x9416d805305ca 0x7e601b82ad00b6 0x7e2110c9fb07d1) (w 0x28c1b581f300fa 0x7cc15682e283e7 0x1c820f9c0a306d6 0x230a0fcc39b07b2))))) (q (q (w 0x7cc2a3822591e6 0x7ce051836706d6 0x7ca117ca1b0241 0x7ce051836b0b56) (w 0x23b406f8adf0f31 0xa242f085db100a 0xf4c251811d06b2 0x14c1e6849f135a)) (q (w 0x8c012879b086a 0xdc1548851101e 0x6c4c982e5122a 0xc9418f89931006) (w 0x28c1b5807d03e6 0x1f38036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2435213440149367177222),(3,435608955238972847604703857335122933260310),(4,1188999232510689289),(9,6937391256114866212516770131591240),(10,950373333110866071),(12,8154429267762761384050),(13,229),(14,2914918868504595914774),(19,954876934013632657),(26,114363102503057),(29,420),(41,1425454),(43,1058472368484507807),(47,8120623152),(53,56826525286097205461726660409856114694),(59,66526963753015),(64,123615100178952994213257234),(70,50583642456090),(81,963886332626845847),(85,15975704609030874193934),(86,1058442131243597990),(88,571997215002210520882378014834),(92,8120623151),(93,513459841181311003),(94,96217939026070),(104,1008906378196746294),(108,8486511180284925698087),(109,157232243359766),(110,157232243359758),(111,157232243326990),(112,156),(113,13577731479838690967606),(114,15772115103),(132,203417369329699),(134,222108060024866),(137,463901001343295505),(139,123705662578718),(140,963886332627083447),(143,1026937277166174353),(144,458799),(146,3800479675433942835218),(148,1035941726299537583),(149,10847144907794660253702),(150,6125540270296067348019052877791266),(151,8412539555311223431340),(152,1121523314097250473),(157,1035927981598785678),(159,1117015859333095471),(160,14161600663),(161,12617969311018801094687),(162,195170025144354),(163,7342448203917374709791),(164,9150625516333104226419),(165,10133692430),(172,1121499123901980838),(173,1117019716349010086),(175,8523364149784292212851),(177,353),(178,19999309867),(179,616563963442912835274760495218),(182,1013393482733314071),(185,7261682063565633461007351812579344),(186,1058472919313989746),(191,1058470170803470504),(192,15772278959),(193,1058472916629209118),(194,1117005965138223182),(199,1072086299601816100144589037582),(203,13651108582383788711955),(204,8412701704137785655410),(205,117269494288334069109948482),(210,1753174),(217,1026919682966675601),(218,25840603807761),(219,436897547668619311),(220,102265252978737),(224,936862535234347030),(225,168232929878034),(226,69823436044573510108233870),(227,100617462112370),(228,1121520564580032626),(229,15101018265),(231,102266662445171),(232,8523229028602338467990),(233,66497783087353573571510412),(234,616564265231618840321659682931),(235,9150602974692983881842),(247,63140763971218915807341201539184787522),(248,12987516754064487088144),(249,8670978636972389810327),(251,828762947891413043),(252,119859250470992),(260,120410617757883),(261,1013409982253522998),(264,3514715),(269,1540279456911474758),(270,193520556769360),(272,74962145590728024869191794),(273,247616118444883924500303011846),(274,1008923428412506256),(275,193520556769297),(279,136351656902703),(288,11745468561),(289,8301872589016953970719),(293,1558296054712647754),(297,1058459725644046478),(298,616567892599378012461369319538),(300,11437373169657520209951),(301,12027664488512367419398),(302,12027736546106405347334),(309,111225603109568413039984674),(317,3283880773225885605902),(318,1058466322915647630),(319,119309226369078),(320,15637995687),(322,1008925627570028688),(324,193520556802128),(325,1013423729169260689),(327,1040450275608510671),(328,31243321878943707634555287773012210295862385197087),(329,247725470450393110),(331,1486237360491970635),(332,1486246156383649867),(333,827043686533867342118183862342),(338,986406528108871734),(344,1540279456911376406),(345,123314123386405015691821122),(346,55497419007054343473973257905663180870),(349,8620638136082651562497068673392680),(350,69823399137573463825432678),(355,1540278906820018198),(356,1540279456911474710),(359,1504246261309063238),(360,1504246261309063182),(361,100948589850123809736286222),(363,8634085152673193787434),(364,8523413677836462268531),(372,68916704772862492212977809),(374,1360182754641494030),(376,8597209658031483486350),(382,1058469621383405766),(383,102265252978704),(387,991329),(388,8523413693231168676015),(389,1058472918307430542),(390,129207784562863),(392,247615514129579597174357114886),(393,8265105228602035347534),(395,1558295504352788506),(397,1711434386572664924),(398,12470512453668838203410),(400,118211795902578),(401,120410819158130),(402,120410953375858),(409,102265252945936),(412,8264961083726608728111),(414,1855549573440340016),(417,2080555022),(418,8671010171516301705330),(419,121510330515570),(420,113811198795921),(422,1771099121151404851214),(423,120409073991839),(424,571996610391591634844800704626),(425,986405980031377523),(426,463901001343385614),(429,1612380482732572742),(430,247724369865023502),(431,66528171720760),(432,30790016974870),(433,66528238993512),(434,8412692696942356586638),(449,432),(451,3154452505),(452,68917073739274662092333259),(455,8264961083723387428887),(457,2434136767347830231678982132613144),(461,6510313552),(464,9187460451637516640371),(465,1026940026482163865),(467,15975704552955713871886),(468,416),(469,428),(470,517963990832963606),(471,522480784801194034),(472,413),(474,424),(475,436899197472727065),(477,69823841881953629843873951),(478,8296332496021207130562548075782162),(479,38219848589230317723010772020685561887),(480,53332421484570),(481,2080587798),(482,963870386419859479),(483,66196436693305054948745230),(484,93699794620288599509483542),(487,986403780672307293),(490,97863179329587),(491,1117016964482875506),(494,7785373773),(500,134155586650226),(501,3800421135786149535761),(502,213862662430738),(503,134155586125907),(506,1504253408134668358),(507,3023201),(509,193520556793873),(510,202324166148144),(511,1585333595798102089),(512,3579082725447916797974),(514,571993588077137183757495582822),(515,1441288232415461424),(516,193520556802136),(517,6510280784),(518,8486322008206566809616),(520,10402127886),(521,1044962122311327951),(522,7181500496),(523,8265123216608574701598),(524,517972787932479526),(525,63779392733266),(526,303),(527,927825091356975152),(528,74961887246206007857758255),(529,1013396231512383511),(533,8486511163792654278743),(534,194621209362531),(535,194621209395299),(536,129208120270962),(537,15705358563),(538,15436898419),(539,15705333875),(541,1666451723256750181),(544,12618117935304398225478),(551,129207784276011),(558,1585333595798208599),(559,1630431714076123171),(563,66528171802706),(564,1040455772025577647),(569,1843359),(570,66528238952536),(573,13282196222757367775272),(576,1585333595798167632),(577,1049465171444301974),(578,136355079848104),(581,129207784661167),(582,7785513052),(583,123707273224246),(585,58830449360938),(586,14942313105852063088706),(590,8080624250677779161202),(592,71032730740451889146880014),(597,194071050715184),(598,13208904686953036529734),(599,15906472108),(600,125359158403281),(601,8412701701392563765405),(602,3579082707306444627982),(603,63229100089386),(607,67707889642668919230169110),(608,69520835506133846053937167),(609,7181303856),(611,134704805863539),(613,134705409843314),(614,134705409581170),(615,66526963695663),(616,124808731189362),(617,111829918476946136319320103),(618,1062978720179241074),(619,12987489696179685089360),(620,26391433527334),(621,136905640812658),(625,1193490187418746886),(626,1675405039932162132),(627,463901001410535438),(628,986406529451376754),(629,6863017556719449718934),(630,932341891298746414),(631,255041945181199821217651351566),(633,74962071826278524797993074),(636,3288653839),(639,1441265691621843000),(641,27112849451),(645,1072082975572320985181528924174),(646,66527366414392),(649,1751936541212688390),(650,1116992773749678110),(651,1769950939722170374),(652,108202698242195238399959087),(653,213311967002658),(654,4206308036808745959442),(655,1823994135250616326),(656,1842008533760098310),(657,224856839094306),(658,7785504860),(659,3449143),(660,10552375358860546007062),(661,3514655),(662,118207567044679),(663,1666398390298755122),(665,2203913),(667,3350797),(669,193138595101796551330933891078),(670,3514641),(671,3547409),(672,3514649),(673,13208332681419566997542),(674,188030850195478),(675,8043753311868605218931),(676,10588822942266880737311),(677,1058473471284658290),(678,1117015865104793657),(679,1526756559844163590),(680,517973337956999210),(681,124259109585010),(682,14499591248083033849922),(683,3187043),(684,129204428857489),(685,3186983),(687,175925551816729),(688,3186987),(690,3350827),(691,3383599),(692,468427693466714159),(695,3186995),(696,128657893728352),(697,513446644826726406),(698,2892087),(699,136349642858551),(700,43433863667734),(702,6510280783),(703,113811266068653),(704,3350841),(705,1288077325875011610),(707,66526963761208),(708,66527366348848),(712,3187015),(713,62871780058454819286016022),(714,3219787),(716,3318087),(717,129207784571087),(718,15052993570294320398402),(719,396364600662482975),(721,122408203798455938494070850),(722,15052930516600733884422),(724,1062978720179503218),(727,1661872248266997774),(728,10552181678238582693913),(729,3514703),(732,12215115830),(733,1666456668710273139),(734,96768432914478),(735,986407080079966322),(736,48384350666774),(737,1040449725382910150),(738,1612355193965133894),(740,129206173704365),(741,66498742309026112384204940),(742,1558357078010716186),(743,119857237205085),(744,23689887792),(745,96768164479022),(747,468427693735149616),(750,32039412254177977467813894),(751,8412701696994047139994),(753,71032952232065436533309608),(756,1288055334031769617),(757,74962071826278523992588402),(758,3689646075959501275142),(759,8523382168583667310797),(762,32040223946947669793529928),(763,1040440376714461232),(764,157786428899408),(765,3416427),(766,3481963),(767,123314123386405014953541657),(772,226505905512496),(773,1058472919716937842),(774,54978668748840),(777,1040450275608436886),(778,1026941125456511118),(779,3449203),(780,1121523315976560841),(781,12322785372643577421855),(782,1585320401255915597),(783,1058466321506164850),(785,1067482319471370445),(787,3547447),(788,129207784538314),(789,176478126571608),(790,8338914727845095194738),(791,6863013051470286495859),(792,8744783628215493673102),(795,321),(796,8523224525002308313241),(797,4427691511731091611682),(798,8486340044054076768371),(799,4021768550024229486626),(800,136355079848117),(801,202317321011280),(802,252563344724350999822212415494),(804,15052993577442286829634),(805,118761684885527),(822,837770147146154099),(827,648584874647511056),(839,71032952232058840738758770),(840,1099002568590942322),(843,3691372569),(846,113812742430862),(848,50032745373715),(858,68917073721255864999002226),(872,1558298803491717194),(876,1008926173902381086),(881,1017928976990388338),(882,120410953048178),(884,1058472918575865970),(887,1008921229187940529),(888,517964540790104090),(889,12765664862997775466522),(890,990912328974655647),(891,6863017558368448749683),(892,1121523315976298665),(893,1117016410699268112),(895,986407080079573106),(896,8523364149784963571871),(900,1121520564311597170),(907,1058472919582457970),(911,1117015867253014617),(918,990912328974811250),(927,1058473471284396146),(929,120410080755805),(936,12550856818),(940,916150590515426508145647042576),(944,1121520566325100658),(951,986405979695562867),(957,1058466873409724530),(962,1013409981984587792),(963,968391028141899890),(964,30790016876566),(967,136351656902704),(969,120957755957396),(970,11807033228536776048688),(971,70730646877534465519370282),(974,13208413755560050876454),(975,1504255607157899334),(976,986402681496395916),(977,458800),(978,9596821526),(979,47832447049742),(980,8043600154838469697559),(981,1515568),(982,136351925338169),(983,3383655),(984,8486484158686758821927),(985,113812741693455),(986,1058459725644292241),(987,3547457),(989,63228495937586),(991,202317119479885),(992,886435798775119776134854410287),(993,30226724537062932370300962),(994,12618090910408166268998),(995,1693419988130259032),(996,6979977264),(997,1013423175587446808),(998,343),(1000,47834259308566),(1002,202317320953873),(1003,113810125045910),(1004,1504255607157899278),(1005,123159128260696),(1006,43433863667738),(1008,166029410222094),(1009,711647912471961630),(1011,63779392602162),(1012,3481959),(1013,335),(1014,193520556793944),(1016,136351924559927),(1017,767611684168065468537604784168),(1018,767557281178012723970635382790),(1019,9150625517433353994438),(1021,8523422700980246069390),(1022,8412692695292820635790),(1025,1026937277300465809),(1026,3547423),(1028,11142297321521979711530),(1030,193520556802065),(1032,4206308036808745959447),(1033,21475295279),(1034,4206308039558531694626),(1035,129207382007965),(1036,114363101986887),(1037,108205613165563492789141574),(1040,14698365083),(1041,6510305360),(1042,8412701699742960402574),(1044,463919145969901590),(1045,66526426824721),(1046,968374535870169230),(1049,120407194779790),(1050,1116979579207491614),(1051,1121523315976364201),(1052,11745411121),(1054,972895730301067417),(1055,91812442529806),(1056,1044962122311065775),(1058,3514721),(1060,3481935),(1061,15772115098),(1062,136351925583929),(1064,1058471271926030543),(1065,10537361498),(1066,391843407506825241),(1068,1040449725382910154),(1069,12322780866295170981919),(1070,202317388120111),(1071,3481903),(1074,1396217593001721878),(1075,1026944424327389391),(1076,58830382293040),(1077,8265069173412978876431),(1078,2629943),(1079,96218408771726),(1080,3449175),(1081,8634112177563386011744),(1084,8080367511959618904086),(1085,127008023118031),(1086,202317320814639),(1087,3547439),(1088,12618036865563303231567),(1089,202317119479825),(1090,13577857567431432994846),(1091,1040432131183337622),(1092,9150593984536427307062),(1094,3416445),(1096,1121496924475826326),(1099,14315123807345938333762),(1100,1008920126588944527),(1105,1532082),(1106,8486213898727913283599),(1109,129207784546474),(1110,1040455772025569454),(1112,123159127916625),(1115,113808983597131),(1116,3383631),(1117,56631426072614),(1118,30226724577590381214236706),(1119,968388282987126926),(1120,1630361895557636173),(1121,13960339654),(1122,1026941125456887965),(1123,8486186877130685997079),(1125,1040432130981970062),(1126,1040443126635159694),(1128,981868287690743863),(1129,1612355193964904486),(1130,123707541659664),(1132,202317387915281),(1133,8633787858466026315806),(1134,202317387923503),(1135,1117015866715603032),(1136,1612345298024603689),(1137,1040432681274695830),(1138,1053968769125081187),(1139,14351864157160289329175),(1140,458769),(1141,8634112154473641828406),(1142,3481969),(1143,1612413472376422503),(1144,15906513068),(1145,123159598211216),(1146,66526963753040),(1147,98414009008210),(1149,1116994972370542679),(1150,7505070978810781734718419558088734),(1153,102816753819802),(1155,13208332681418425950255),(1157,3689646074309831180294),(1158,1116979576859156510),(1159,3416435),(1160,11678122040),(1161,15772434587),(1162,1058466322848465038),(1163,15772434575),(1164,927828394320977935),(1165,3689646078158121984017),(1167,1950085030084952078),(1168,8265136754352538648718),(1170,1360181105307025455),(1174,8265118744350733107257),(1175,909812896971366493),(1176,96218677321870),(1178,12148154512),(1179,986391134678106271),(1181,136351656935471),(1182,1008893734148046864),(1186,15772115101),(1187,123709756661914),(1189,972895730905194646),(1192,202317320814640),(1193,3449191),(1195,1040449725315760270),(1198,8412728729038447386839),(1199,9150625516333104226454),(1202,118211594494102),(1203,120410617782426),(1205,1026944424662982860),(1210,1914056233065988110),(1222,12322888959833724805134),(1224,8560329705972183711912),(1225,1058466322915647686),(1227,6715263390866586460175),(1228,6715398548333900587023),(1233,1116992772810154000),(1235,129758144053347),(1236,53332421525578),(1237,1117019716348993711),(1239,14765744338),(1240,120409074057375),(1241,199018786078794),(1242,1040449725517127830),(1245,12618090908207934595091),(1249,1121521666105204940),(1251,1657384043413250121),(1252,1657384043480358991),(1254,193520556769359),(1263,224856839168034),(1265,6510305368),(1266,1288077325875011598),(1268,1013427576117649559),(1270,122406174417886809864421391),(1271,129206576603278),(1272,129206576603281),(1273,6510305359),(1276,3514711),(1278,477436538968670242),(1280,122407096840658888262115334),(1281,1819509228327788578),(1283,12550791322),(1284,927841585306673206),(1285,193520556802127),(1286,1058448728716075162),(1293,136351656902713),(1296,7896026206101379940494),(1297,113813011087535),(1298,8523413693780991590574),(1300,1666447868322136114),(1301,120407127711774),(1302,247724370334785558),(1305,1121523865061097589),(1307,166029410254886),(1314,9150625516330956480680),(1317,1040450275608486038),(1319,1121530461661241528),(1323,1117015867252736089),(1325,1040455773099507878),(1332,123159933321309),(1333,128653464543262),(1335,1657391190574424112),(1337,179776862355490),(1338,6510313560),(1339,936862535235256395),(1342,981871586695684126),(1344,8523233530552564129959),(1345,7896134288640320413774),(1347,74961924229792541808378024),(1348,1040455772025569327),(1352,11812593830),(1353,129207784521915),(1356,7600878300365559554063),(1360,128656685768782),(1364,1117019716348870822),(1367,127005875372207),(1370,1058472370632253582),(1371,8634098664021563957402),(1372,846818694760842776950768074774),(1383,13624631466),(1388,129207314825403),(1390,15772434607),(1391,711647909250457630),(1392,1040432681274720431),(1393,13960339627),(1397,8486430115490425069607),(1400,963872585443115031),(1405,9150620988537844391975),(1413,6863017558368784269427),(1414,136351656935481),(1419,3320711189536635502598),(1421,11143175551486863466534),(1422,936862535503691847),(1424,108202661326189092844003375),(1425,222853085791429195569276534799),(1427,1002758937318736161087940681743),(1431,129758144454826),(1433,486445940870971471),(1436,436899746691874863),(1437,12027736552154121953286),(1442,1117005969499996217),(1444,1053962166686457949),(1445,936862535504150543),(1446,1026919682966642856),(1447,108203104088588605979025455),(1448,9150625516330889363624),(1449,927843788423290895),(1451,1116994972370608217),(1461,1040455771018895529),(1462,963872585040011353),(1464,2031713),(1465,927828391167139870),(1468,8671005662968670707854),(1475,120410416078998),(1479,8670996655768945770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564117 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c3f18adf0985 0x28cc337424d8d96 0x10a43ce846b0836 0x254c089866b02e6) (w 0x21940b9c1230076 0x9de1c186270246 0xd0a0dac1b50cd1 0x9340da82771332)) (q (w 0x9c5118053144a 0xd9c00a830f00fa 0xc9421b831f06d6 0x6d615581f30146) (w 0x9363658a7d0a49 0x14c13bc69d033d 0x6f40f6811d0246 0x6d412686c28573))) (q (q (w 0xae41f4424d83e6 0x93426e86b700fa 0xe0c313843306d6 0x28c0f980150d92) (w 0x14c56f84e6849b 0xae601b805b009e 0x11ac10085010d9d 0x48c5a781eb0f3a)) (q (w 0x131c35c812900a6 0xd9c03e82b9049a 0x254c1c186270d96 0x5435b86c90076) (w 0x9360f980a3036a 0x7b403983ed0335 0x84431383170496 0xa3413683ab0706)))) (q (q (q (w 0x7144ab82bd023a 0x1b0c35d86c5061e 0x9b6190844b0d82 0x2b7c2fb883f00a5) (w 0x9b401b805b00a6 0x6d403e83211006 0x170c17280150d6e 0x28c126836b06ce)) (q (w 0x1054365426d8036 0x10dc230846b05ca 0xdac12685c304da 0x4f2126c1f30146) (w 0x3dc34d8a07144a 0x23cc02782e30056 0x10dc00a809d1186 0xd9c1b5854703e6))) (q (q (w 0x9da09ec1b50146 0x3dc34d41f380b6 0xeac295852904db 0x1f404e81f300a6) (w 0x28c09e836b049a 0xb4115413d802a 0xb8c1e180b503e7 0x1f409e8343006e)) (q (w 0x4f612680a306d6 0x10c32d840d0fe9 0x4a40298999007a 0x255c01080d284ef) (w 0xd0c313803704ee 0x3dc06183830786 0x274051824d00fa 0x9da15cc13d002a))))) (q (q (q (q (w 0xe0c1e183430c4e 0x3fc00d811e84ef 0xdac09e83210572 0x5404e80af0146) (w 0x30c0f982dc813b 0x2bc16183f0815f 0x9da057c7a50642 0xa84161802710f6)) (q (w 0x1f404e80af07e6 0x4f4190824d036a 0x5600a80a306d6 0x1c8a04ec07d0381) (w 0x5404e82e503f2 0x28c1b5824d036a 0x27628a8120802b 0x28c1b584251185))) (q (q (w 0xdac4f44015802a 0x109400a805905c2 0x2be077869a8147 0x54051809b0232) (w 0x5404d81a48147 0x6c30a8326823f 0x26c08c869a827b 0x4f208cc01501da)) (q (w 0x46447983270196 0x16400a809b0146 0x9443e84119802a 0x47c187807d05c2) (w 0x46600a811900b2 0x814016863709fd 0x28c00a870d0d0a 0x26a41e4411f8232)))) (q (q (q (w 0x1a2a09ec30f00fa 0x4f609e81230abe 0xc3c09e89a90e15 0xec42c2803b0a4e) (w 0x4ee09d8052827b 0x5402c8119027a 0xa1c3778700827b 0xa220dac413144a)) (q (w 0x15dc1e981eb0aea 0x87c03d8a4f01a6 0x24c449a81030b72 0xc8417280590e02) (w 0x1614527840680f7 0x4dc0d483b102a2 0x1014174807b00a6 0x6d421b84cb0642))) (q (q (w 0x112c43d81c5023a 0x464051807d027a 0x6c00a805906ce 0x25441fb83fa80f7) (w 0x84016807a81a7 0xaac156802b0542 0x464050811f051a 0x1f4412882248043)) (q (w 0x28c03e80f1061e 0x8404b8327034a 0xb8a010c2ab002a 0x54010814101ce) (w 0x8617c80d2802b 0x6c1b483990ff9 0x1ee469872e8057 0x13641c184c1123d)))))) (q (q (q (q (q (w 0x34e00d824e8147 0x219a073c01b0745 0x6c4b541198036 0x4de00d87f6823f) (w 0x13ca09ec01b0ff9 0x6c08d41418036 0x54600d89c28237 0x17aa0dac01b0961)) (q (w 0x6c3fd41c18036 0x7ce00d8824838b 0x66210fc01b06c9 0x6c2ef41998036) (w 0x93600d86b4844b 0x2c2127c01b0711 0x6c5a640b18036 0xa1e00d880284ef))) (q (q (w 0x4ba150c01b10a1 0x6c318412f8036 0xb5600d88c48573 0xd12174c01b171d) (w 0x6c0b342fb8036 0xc0e00d84b282cf 0x25720d9c01b0365 0x6c178431f8036)) (q (w 0x1d42a7831c8037 0x95c41487d10662 0xbc61a183c3008a 0xc629e803100c5) (w 0x129c2ce85370756 0x9ec19a84bb087e 0x138c00440638356 0x194082801100da)))) (q (q (q (w 0x142c0c980df01ba 0x184443f88050a7e 0x6ac113828900c6 0x14cc00b401182c6) (w 0x12f40a680a70062 0x181403280df044e 0x159c29e852b108a 0xc200bc1ab0ad6)) (q (w 0x89c05380090a66 0x194295884501be 0x5c0c983ab0a7a 0x4411f8003047a) (w 0x1e8a001c0370356 0x1044115400983c6 0x10740c881610e36 0x5e3f5885a8023))) (q (q (w 0xc639980930a89 0x18e11c823b08cd 0x19614780151495 0x8d400b40a782a2) (w 0x5363988017846e 0x1b420a8c9a90e69 0x86a0b1c239046e 0x8d43e8421b8f9a)) (q (w 0x48c45d42278472 0x8f639d823b046a 0x8fe11d8235120d 0x26ca13dc0b90e81) (w 0x8dc147c3b50bfa 0x157c33e431d8476 0x8fc39d8065074a 0x21c44a987310062))))) (q (q (q (q (w 0xec42c2803b002e 0xba2018c6ed0d76 0x1cc40668937124a 0x1cdc0b1879f0e6a) (w 0x84426481bd0a1e 0xeac30b887f1092 0x8d401d8383076a 0xc411c823b046e)) (q (w 0xc7439e81a904f6 0x2e437640318dda 0x13540b7811a82c7 0x11ac23f84b90946) (w 0x13620e4c4310392 0x264408e810f089e 0x58c3a081c90e7e 0x6a40ee83b10c0a))) (q (q (w 0x8f439e84310dda 0xc6376831d0062 0x8dc11a87eb0f3d 0xc6018871a82c7) (w 0x11020e4c39d00c9 0x1c6a11ec239046a 0x4a601881dd0252 0x1e7c3a0850f0e6d)) (q (w 0xed44a988490b8a 0x8ec11b82350076 0x4a639d81290e62 0x2d418b80cf0e69) (w 0x8fe11c8237141a 0x8fc13dc28f0e79 0xeac108823b046e 0x8e411d88f70062)))) (q (q (q (w 0xbf408f423f8e36 0x8fc374871a851f 0x8dc13d80310252 0x8d410d40318476) (w 0x1d4438241298472 0x1eea10dc71b0062 0x8fe10d82390476 0x254448827b837a)) (q (w 0xdf41bf87410cfa 0x4a601887050252 0xbf611d82351175 0x1cec44381210dd9) (w 0x7fc100811d05fa 0x1ccc04d827b03f6 0x1cdc01887050252 0x6f44a9881a8253))) (q (q (w 0x1c6a17ec23f0076 0x4743d1820102b2 0x1c1401d895308b2 0x1cec11a823b0062) (w 0x62c0ce86ec862f 0xc1c3a083170342 0x254c01b8459023a 0x8ec11a803b0686)) (q (w 0x1cec39b81290d76 0x8d439d82fd00fa 0x8d601887050476 0x5e09480170d75) (w 0x6d603281b510b1 0xaa410d83cd06a6 0x8d400b8731019e 0x8e411b81510e36))))))) (q (q (q (q (q (q (w 0xb942b440178e6e 0x104c1ba88c308d6 0x89c399806504ca 0x10dc11a873700fa) (w 0x4200bc21b002e 0xdc09486bb0352 0x1d02008c235038a 0x6f433e823d1122)) (q (w 0xeac11f808513f2 0x5c0088733044e 0x1c1409486bb0e6e 0x4a435d814d0062) (w 0x5e0b187368023 0x44376827b110d 0x2160188705046a 0x37c399803702bd))) (q (q (w 0x1cc4042807d044e 0x4d41c18805002e 0x1aec10d80110dda 0x8d401887050252) (w 0x1941ca813c8023 0x18c3a0401784ca 0x46008821b0a1e 0xc62188add1159)) (q (w 0x143c0e082470281 0x91c28781c080c7 0x11f40fa8220810b 0x21419380d306e2) (w 0x135445582fb00c6 0xc42a581750862 0x216122860a80c7 0xb40bf8709090a)))) (q (q (q (w 0x152c0aa843100c6 0x502018c03102ea 0x34c13183270a1e 0x18e01884311156) (w 0x43c24282ad0d1d 0x13541908129895e 0x18c12388ab0e2e 0x1b8a09ec50f0862)) (q (w 0x2aa424281f50bc6 0x12bc094810f06de 0x22ac17d871709aa 0x10c40318553048e) (w 0x16a2031c13d0a1e 0x182a087c063005a 0x18c08784970492 0x4440e389908253))) (q (q (w 0x2a040bf413d8862 0x4f6218873f027a 0x12140ad811109d5 0x536218813d0502) (w 0xf5c0eb8111150d 0xdac56e8179029a 0x10c4287814104ce 0x18c08784970062)) (q (w 0x125c04240318252 0x34a031c063021e 0x18c01884310c46 0x202018c129021e) (w 0x2baa031c01100fe 0xaa4274407f914a 0x21611182c88103 0x201431387f50b05))))) (q (q (q (q (w 0x11fc39f410f8022 0x5062e8880c8253 0x944132859f0349 0x34c17d8612829b) (w 0x734320813c82a3 0xf5c0888b5082ab 0x22ac160817702aa 0x1b8c1908151048a)) (q (w 0xc841b741558862 0x5520a8c2fb02a2 0x54421882c11526 0x6a448c84a082ab) (w 0x5740adc0691162 0xf5c08d813d16d6 0x14c21889170062 0x7643c9869a827b))) (q (q (w 0x20b409e81c707d2 0x245c00f801902aa 0x5e42d482c50b36 0xa4016817702e2) (w 0x4f621881511156 0x10c441b87090235 0x54c074815a82ab 0xc408d8129029e)) (q (w 0x4a621889171226 0x136c1f481d30d35 0x14c16281550252 0x5e40e280190936) (w 0x7c153817702e2 0x5444558913122e 0x22ac372813d0862 0x48200cc43102a2)))) (q (q (q (w 0x1c3c0c74129968a 0x11c0c981050012 0xed442f83830af2 0x3f406c413d8022) (w 0x162423682ef01c6 0x64c57d805f0e26 0x6a41da885f11da 0x38e0908a1b0252)) (q (w 0x162417780fd0e19 0x286c0d487190e26 0x54607e8a1a829f 0xbbc50583350575) (w 0x80c0a8854d11be 0x1044d1814f0172 0x21141da812101c6 0x43a071c1290756))) (q (q (w 0xe0c3d180430316 0x36a087c0930686 0x53e00880df164e 0xdec05b800f0c89) (w 0xeb41a183c30fa2 0x19620a8c011062a 0x3c4458415381ea 0x42c2a186e082ab)) (q (w 0x10ac3ae410b820a 0x57647a875282b7 0x66a0afc37f0439 0x102c53a82eb11ce) (w 0xa1c4f841638022 0x13c08f828482e3 0x47e17182db06da 0x5220bac3310495)))))) (q (q (q (q (q (w 0x186a0e0c065074a 0x2b3c38b41d38fd6 0x51c4c941d782f2 0x442f6414785d2) (w 0x86e00885a283b3 0x1482110c0110a3d 0x4424a42278022 0x8de0088896846b)) (q (w 0x155211cc0110b39 0x44289423b8022 0x8fe0088516847b 0x7ba131c0110779) (w 0x4414841ef8022 0x9ee008863e84cf 0x492142c0111401 0x4448541258022))) (q (q (w 0xa9e00886488523 0x239a154c01113d9 0x4458b42bb8022 0xb1600885728583) (w 0x63a164c0111645 0x442ff418f8022 0x1e008800685b7 0xaca171c0110725)) (q (w 0x4429d42b38022 0xbee00887c285d7 0x1217ec0111235 0x4445e40058022) (w 0x66e008819a862f 0xf42008c01105e1 0xaac0658b87002a 0xc763a8882085e3)))) (q (q (q (w 0x193c353869505f9 0x5ea190c0530d72 0xbc3d0806902fa 0x5c401380330506) (w 0x9e155804f050e 0x1962017c2ab03e5 0x1c8c3a8839b05f2 0xf4c3a880270ea2)) (q (w 0xaac1e683d10646 0x9c44c802e804f 0xb5434d402785e2 0xc82013c751004e) (w 0xf9c017804f00b6 0x1d4415583cd004e 0x6ea013c31d05e2 0xaac3b740338c5e))) (q (q (w 0xf4400a863c80d3 0x7ca0bdc0270556 0x1a6c06282ab00b6 0x91412f811e82fb) (w 0x5ea08fc2ab0606 0x1a4013417b818a 0x402034c69b018a 0x205c08c84370382)) (q (w 0x47c02780590676 0x255c03281b510b2 0x1a6c0be817b00d2 0x8aa013c0270556) (w 0x33c15581f3004a 0xa1c07f4027804e 0x16c06580c505be 0xd2447940698556))))) (q (q (q (q (w 0xaac02d82df00d2 0xaac02d82df084a 0x1a6155805b03e6 0x3fe386880d0cad) (w 0x1ddc100892d02e5 0x14c40689110d86 0x4061d5884501fe 0x46602983bf0d85)) (q (w 0x21fc080840d05d9 0x13c01b80530706 0xa844a3802f00b2 0xaac2748069086a) (w 0xf341e981b5004e 0xaac1e8830f0556 0x1c5417c80028203 0x48c25a40038cae))) (q (q (w 0x47e35b86510d92 0x13c00180370f4d 0x9c08081a5005e 0x1c32001c06900a6) (w 0xbc01b80030f4e 0x9c08081a5128e 0x1b0c3f1839a8007 0xbc02c804f0006)) (q (w 0xaac1e683d3128e 0x14c08f86c28007 0x279417285f8823f 0x6ac2554147828e) (w 0x51c32b80ff05f2 0x47c25181a500a6 0xc012849f0e2e 0xf4418783cd07a6)))) (q (q (q (w 0x1644a381010ede 0x1a40178037009e 0x1c5c08c82ab004e 0x4040d2876f0006) (w 0x13c0128059128e 0x1a401382ab005e 0x73408a88f08007 0x10d415c872d068e)) (q (w 0xa8424f827d156a 0x8c01480270556 0x1a62017c003019e 0x69407fc3c30126) (w 0x10cc06280b50c5a 0x9c00180cf005e 0x45604987028203 0xc08cc0c50d31))) (q (q (w 0x169420c411f804e 0x1f04091822708de 0x22439587290daa 0x3740058115023e) (w 0xec1e1852b12a6 0x2d416581010756 0x33c017806900a6 0x33c35c80270006)) (q (w 0x28aa017c0030196 0x3fa034c0030196 0x69403480c5016a 0x8c155802f12ae) (w 0xf2a001c0270006 0x8f411b4023864a 0x69c0208190804f 0x1a60c78382805f)))))))) (q (q (q (q (q (q (q (w 0x19ea062c3f50565 0x83428d40cb81f2 0x1eac0fe40cf8f46 0x109c1ad819e81ff) (w 0xfba080c17715ba 0x4563e3888109ba 0x1e603c821503b5 0x2cca08fc2ef078d)) (q (w 0x5dc5974147894a 0x5ee04c883482e7 0x18ea0bec3750815 0x175411989cd04f2) (w 0x74447141ab8b0a 0xd0c0228004836b 0x6ae0d584bc8377 0x66a0e6c18f0bc1))) (q (q (w 0xb440078271047a 0x74605b83b9059e 0xaec0b18385046d 0x76e11f85a082c7) (w 0xae0e2802b00c9 0x6740cf815704ed 0x6761ba806482af 0x14a0f9c01506d9)) (q (w 0xa04336421580aa 0x26441e821903aa 0x1a60d48068847f 0x87e1b8821f06e5) (w 0x2361e1864b0119 0xacc158826f0439 0xf0a10ec3e1054e 0x3c20c4277816e)))) (q (q (q (w 0xd5c131427d801a 0x95c0ad42638116 0x7b40de83d48503 0x212141c1231642) (w 0x27e4137800f056e 0x17041e1834314ea 0x1d9c25f87650756 0x1d82042c3ad0db6)) (q (w 0x16440cd42ab8646 0x27e43e2826f0026 0x4e1d58a750816 0x1a62137c30900a5) (w 0x177437940f781ee 0xac61d582110782 0x99a15bc2d91489 0x282c177825707ea))) (q (q (w 0xbac0cd880c84cf 0x244113419b847a 0x5441e082b30116 0x31450540138026) (w 0x10f411b40c584c6 0x10a40228453047a 0x99c1fa89bb131a 0x42c505825705de)) (q (w 0x98e17b840a846f 0x652133c48f0d31 0x1c8a15cc107020a 0x424381809302a2) (w 0x69418a83a9121e 0x55e0ab88e28213 0x2792167c2190c71 0x86c2f242d58a92))))) (q (q (q (q (w 0x1efc213842f022a 0x4d40da8156822b 0x37403e803702af 0x6d61d5852b0786) (w 0x1cbc38183ff02c5 0xeac422861d0e4a 0x3f432c41638e46 0x6760ce81a485b3)) (q (w 0xbb6397884d06bd 0xb12178c0f911f5 0xd0c1e183610072 0x16c34e88ca8607) (w 0x1edc41c82328613 0x994184431d826a 0x1f740da80528613 0x1c744f987228643))) (q (q (w 0xaee15d851a8647 0xada191c3230e41 0x6ec02984c5084e 0xc8405b81dd0af2) (w 0xadc2dd88868377 0x1f406b806900a6 0x243c19084df0376 0x1b5438e872f0752)) (q (w 0x3ec34d41bb8e4a 0xc9e42688e90cb2 0x6ee39083230376 0xca60d782f90679) (w 0x19ec3d68b57000d 0x54401b81a50056 0x1c94165844b0686 0xeac29585410daa)))) (q (q (q (w 0x55a003c3830f6e 0x35c034805300aa 0x1b54392800700fa 0x1cbc1d883290cb2) (w 0x71400981a4800f 0xf0c06e807d006e 0x112c1d5852b000e 0x1e36a87250596)) (q (w 0x4e1ba80650e3d 0x2c2a003c0070e45 0x80409a8aaf126a 0x196417e88e900a6) (w 0x232a195c6d50e4a 0xadc02a84370932 0x3f43d642b78516 0xcac15b80530242))) (q (q (w 0x1e0dd8721000e 0x1cbc42685870e45 0x4240328375056f 0x1c0dd82cb0896) (w 0xcc600982b6865b 0x1dc103819d0b0d 0xcb43b887650e16 0xa3a03bc0070376)) (q (w 0x1da0cec06504ca 0x6aa003c007064e 0x55c029407785de 0x155c4ef80ce8377) (w 0xa544d9842d0bce 0x112c22f87250e56 0x1cbc2fd871d0062 0x1c8400383230752)))))) (q (q (q (q (q (w 0x1c8c00989e2851f 0xb942c94013851e 0x1834252895100fa 0x804106823111c6) (w 0x1cac3928187063a 0x8c61c183b10c0a 0x63c01e82d90f59 0x8c402981210352)) (q (w 0x1c9436a872f0706 0x1c14780130062 0x10f421f84b88027 0x4e00987208463) (w 0x1a840d2851d04b1 0xa2c02a828d002e 0x14c31381ad0cb2 0xcc41c1805f11d2))) (q (q (w 0x1cbc381884d0172 0xa3c00387250daa 0xa22003c7210026 0x133a009c2e707c2) (w 0x16d43ec401785de 0x6a4250818f051a 0x1b5439280d516a6 0x2d4190405585de)) (q (w 0xa2e023806884b3 0xf32147c3e70d35 0x144438e828f04b2 0x96600382af000e) (w 0x1c7438182430d35 0xb22121c2590a22 0xc1214259837e 0xdac3364243800e)))) (q (q (q (w 0x1c7400b8722852b 0xb264358068802f 0xb9e21e843f1391 0xf0c1e980b50045) (w 0xdd44da807d14ea 0x232a18ec065064a 0xdc5a980530dca 0x1c7406a8325078e)) (q (w 0xc9e023811e8643 0x1dcc36e80d50591 0x6660cc81a48593 0x1f74087807d016a) (w 0x1c74381884d0af2 0xcee0828a36865b 0x1c9436a8b5300d1 0xc7c058433d81aa))) (q (q (w 0x221a058c3e307ca 0x233426880370296 0x26ac05a83cd0796 0x3ec195414b836a) (w 0x14420dac5110d36 0x32a18fc007051e 0x14c409872f041e 0x1a6c1d8814b0b0a)) (q (w 0x1c0da8511063e 0x1b5412c871c8197 0x108c1b083430786 0x1a6c105872f040e) (w 0x32c28880070766 0x4ac00081c28297 0x146c2ad856f0fe6 0xcb402f8815035a))))) (q (q (q (q (w 0x1b543978703109a 0x52c003844b0e4a 0x6065803b0a4e 0x1cb2095c0230349) (w 0x32c381414b849e 0x144417882ec836b 0x10dc0008149034a 0x32e12180cb01c2)) (q (w 0x2c603280b10295 0xd84006807305d5 0x43c1a183c30606 0xb2c39286d5102a) (w 0x2c40d287f10126 0x144400380cb036a 0x22c15840018002 0x14e42ca8298800f))) (q (q (w 0x3617580490d42 0x234c08e84f901fd 0xec4a9821f04a2 0x6bc0a04049806e) (w 0x32e539825a8163 0x7da07fcb710e45 0xc3c469852f023a 0x26441e836f04a2)) (q (w 0x12a4086821b034a 0x80442687ad041a 0x254c30b84f706c6 0xec23683750c4a) (w 0x1b5439484750762 0x439784df0e4a 0xbbc0e88a0a8283 0x1f404981988297)))) (q (q (q (w 0x6d650484808333 0x70e14388bf01a5 0x74650583d30ef5 0x2b7402688ef033d) (w 0x14c441865902ee 0x18144a9833d08da 0xb2c39483b10076 0x14c2ac8658809b)) (q (w 0x1e8c09088e90342 0x12602480990f5a 0x1a404cc18100a5 0x1c9436a87290092) (w 0x4397804d0e3a 0x43409382848093 0x1ca439081ad102a 0x17c10387250daa))) (q (q (w 0x72c0b6404d8e06 0x1b54390870302c6 0x504397804d0786 0x1c8a0b1c0010092) (w 0xb7c172824d1046 0x19ec3c380d3053e 0x97c39087030106 0x58c38e807d043e)) (q (w 0x1341e180dd006e 0x402483ab0a56 0x452024c72f0282 0x1ca412b84ad08da) (w 0xec431286050e4a 0xec4a983ab13f2 0x1240a08487034a 0x2ad2026c72f0002))))))) (q (q (q (q (q (q (w 0x6b40674115806e 0x244142823d021a 0x14ac0d2811501be 0x2dc36a87250756) (w 0x1cbc026871d0e42 0x14a026c0010092 0x254c3ee82570202 0x14ac06e80370076)) (q (w 0x45438e41018756 0x14ac06e87290202 0x12402681a50756 0x6bc46a40498002) (w 0xc1c39184a514de 0x1cac394872f0d36 0x12400083b10c0a 0x278c1ba808c8093))) (q (q (w 0xa3c391404d87b2 0x2363978023060e 0x4403680910581 0xc38e406d8766) (w 0x2d404681a500da 0x1ca436a81410092 0xc134406d8002 0x236192896506e6)) (q (w 0x1ca40808b790e39 0x1f404681a5006e 0xf0c1d5852b01ba 0x8f450180ce8123) (w 0x18416c40cf8552 0x12942368a6f082a 0x24439583070e46 0x37403e808d15e2)))) (q (q (q (w 0x1814295806d0786 0x1240a083b10756 0x4394872f01aa 0x39c4a580d28003) (w 0x21fc15c818e8093 0x1b6177871c80c3 0x23625e81a1155d 0x232048c1ad0465)) (q (w 0x1b40fc408d88d6 0x9e4321829a8203 0x4562ca823b04e2 0x8da048c2030121) (w 0x4ba0a0c1a506f6 0x2b20b1c1b30482 0x4c41578a910b92 0x1d0a056c135052a))) (q (q (w 0x17841688289051a 0x14c0d4818f0b6a 0x1c94000811f015a 0xc2c02940ad8daa) (w 0x354056803716a6 0x2b6191806d0e3a 0x11a404682510b5d 0x63c308408d9082)) (q (w 0x14c098c1a910fa 0x5b636a8725011a 0xa5401483cf028d 0x11a446588cd08d6) (w 0x2d4c02981351082 0x1cac21b816d006e 0x1b438e80d5015a 0x9b45b640ad8646))))) (q (q (q (q (w 0x1b4056832b0816 0x10c402a826e815b 0x86424e40558e3a 0x47c2688ae1110e) (w 0x1e2046c0d5011a 0x1a6c52d8ab709b6 0x196404f802902c6 0xfc0ab88cb119a)) (q (w 0x35409a808d006e 0x1b419080550e3a 0x2d4c09840298002 0x154395802900a6) (w 0x1b5403680ad0642 0xa619180d50e4a 0x1141118197044d 0xb6c03180df0786))) (q (q (w 0xe3439588e51182 0x10d411f867b0916 0xdd41cd86d50e4a 0xeac295806d0816) (w 0x17ec0a0803b0c2e 0x17542d989f912a6 0xec1d48053066a 0xe6c20583b10756)) (q (w 0x4394806d067a 0x85c37b403f8766 0xa401f8322808b 0xf4c4d7403f8e3a) (w 0xfc02ac3251416 0x18e1d885d50646 0x95c00880c50af9 0x1754392872900da)))) (q (q (q (w 0x42c1d585b30762 0x694008c03b12a6 0xfc01483b300c6 0xa6391871d0646) (w 0xfe1d886050355 0x205a031c0290e05 0x1754505869b07a6 0x1e638e84370762)) (q (w 0x1cac20a827908f5 0xf7c08a85f30916 0x4c0488a0b00a6 0x1c943ed806d067a) (w 0x161422583b309e2 0x16cc1d886050baa 0x419180790756 0x1caa009c71d00c6))) (q (q (w 0xc5c2378415102e 0x244505869b07a6 0x1c9436a872900da 0x1c0c1d885d50b0a) (w 0xa419180130e3a 0xd0c3d9840a8027 0xe9433d4063829a 0x24c04181a500ca)) (q (w 0x1941cb82bc80f3 0x1e41a1408d8896 0x31617a81ee815b 0x98a026c04d0e89) (w 0x4409540d58716 0x282c0a583d30e42 0x1b54392871d0afa 0xeac2d983b10baa)))))) (q (q (q (q (q (w 0x76c12d4011816a 0x456049808f0112 0x7b402181bf03b1 0x47e01d85270686) (w 0xdbc12883a500f5 0x5c4080407b86e6 0x44c32c807b064a 0xec4a987290246)) (q (w 0x19ec04981a50f0e 0x1ee03e87030106 0x48c02182c503d9 0x44e11085028107) (w 0x22404780d706aa 0x39c0f980488257 0x37a024c0d304be 0x201431380db0106))) (q (q (w 0x36e02789148107 0x1962073c3fb0819 0x1cb2098c72107f6 0x5062f7829d0586) (w 0x282c12b82e70569 0x51e1bd837705de 0x105a0a5cb570fb5 0x51c2be414d96e6)) (q (w 0x58e1d0808c82af 0x14a0b5c16b00a5 0x4d4029416d833e 0x1460288052826b) (w 0x14a02dc05b00a5 0x6c4029405d80ba 0x5a60b4805282e3 0x14a0bbc7b500a5)))) (q (q (q (w 0x61c5124181940e 0x65e4658052831f 0x14a0cfcadd00a5 0x61c09c41ab8df2) (w 0x6b618680528273 0x14a097c12f00a5 0x61c1a841b195c2 0x6e00d8052830f)) (q (w 0x14a0d9c1b300a5 0x15c02941cb8afe 0x2f605e805280af 0x14a0edc86f00a5) (w 0xb3c02940338066 0x5ce0b9805283e7 0x14a022c04500a5 0xc2402941f7919a))) (q (q (w 0x82e00086b880a7 0x85e194833316ad 0x1ca439183b10a1a 0x86e0ee884d0e5e) (w 0x82a10fc3330cf5 0x6bc0a9421b8436 0x82c057821a82a7 0x1f44007819a8437)) (q (w 0x1c841bd80b7062a 0x2d401b82e9010a 0x1c8c2c189e50126 0x175436a87250d72) (w 0xb2c1c188050762 0x27f4404400f834a 0x19ea042c6d50e52 0x21205bc20501e6))))) (q (q (q (q (w 0x161439281a90122 0x2161c1887f0762 0x7e40e1832f05f5 0x19640018177042a) (w 0x1c9436a87a311d2 0xbe417a800c8337 0x2d417481f90e42 0x49c1a183c3006e)) (q (w 0x1ca436a848703c6 0x11ac519400d8596 0x94418784570fce 0x7b403e837106de) (w 0xec4a983830c4e 0x278c19782e2824f 0xbdc17a81770386 0xba40fc81310e42))) (q (q (w 0xd0c1e18037016a 0xe94006812703c2 0x66c10082050cf6 0x1ae4009800f0696) (w 0x2114391872509e2 0x36394821b0756 0x1e8c007c1b90d35 0x19ec075869a824f)) (q (w 0x3409382050337 0x342438084801b 0x5d2006c21b0a1e 0xb7c0f7827b051a) (w 0xf6417282f705ea 0x1c8410a882313c6 0x3427880030262 0x211410887250daa)))) (q (q (q (w 0x161404886350756 0x6920bac21b0762 0x44080858303a2 0x14ac42281750e3a) (w 0x3439186b90756 0x4060a686c28023 0x1ca435c807b0105 0xe0c391800d03ba)) (q (w 0x15c10d850f0022 0x36243808503ba 0xcca008c1dd0662 0x1cbc15b814b1056) (w 0x90c35c872300da 0x46006801103ba 0x15e00682430d71 0x1cbc02fc15300bd))) (q (q (w 0x892008c01100ae 0x61c00c40578182 0x10c40cf40198862 0x2b401b816280f7) (w 0x216008800d0646 0x4e39180130d71 0x1c7403681a9007d 0x1c8a060c6d5015b)) (q (w 0xc056c6d5015a 0x44278844b02e6 0x1a6a0a5c4af001a 0x914001801300ae) (w 0xa1202bc14b0546 0x1e420080df0072 0x1a6c075810d0d72 0x81410188050cf6))))))))) (q (q (q (q (q (q (q (q (w 0x4c417c80b10bc2 0x1c8c390865907b2 0x4400686d50e4a 0x1ae404281088073) (w 0x3422581dd0e42 0xbe417f40798596 0x1e439088230d36 0x15c19180798e46)) (q (w 0x29c08486b880af 0xe40b8817709da 0x3422581dd0e42 0x15c0b582cb0022) (w 0x141426940398006 0x185c2b0826b1636 0xec28d860510fe 0x6a410183b10706))) (q (q (w 0x121c36a87250242 0x44278800d0896 0xe403c82a1084e 0x4c007803e8073) (w 0x1b54391871d00da 0x4401c844b09e2 0x3e008850f001a 0xe605b81530f45)) (q (w 0x9aa02bc4310359 0xbdc302837704f6 0x208c1d889e30406 0x1b5439081a90242) (w 0x3400884f10896 0x15c00c81a50e46 0x3c0ee800d0006 0x34007807a8033)))) (q (q (q (w 0x13c42258019015a 0x44287800d0022 0x3e0018012801b 0x7e44d98215116d) (w 0x239439587230262 0xea42fd83b10baa 0x3c191800f001a 0x584028813a801f)) (q (w 0x1c8c3ea84b70cb2 0x18140ee87290e56 0x3e007800d0762 0x1ae4008c50f0001) (w 0x3e00780390033 0xb9401b82dd0e39 0x1f84128828d059a 0x48c48389b310fa))) (q (q (w 0x181439488e50e56 0x254c1c1887f0762 0x341d485fb0076 0x16c433d400f801e) (w 0x1ae400981c1011a 0xe0c402800f086e 0x1c82028c723001a 0x69404981510006)) (q (w 0x4c165861900a2 0x1b5422584370e46 0x3c35c8001001a 0x87a007c6b90022) (w 0x1c8c09387d5040a 0x1cac00783b10c0a 0x3e0078039001a 0x9aa008c1070675))))) (q (q (q (q (w 0x6a43ca4013894a 0xadc10b86b88073 0xec439180010e5e 0x1cbc02f86b880a3) (w 0xcdc27240018002 0x105202bc52514ea 0xc5c17b840b04f2 0x13c4291862100ae)) (q (w 0x1c9436a872300a2 0x1614048800100a3 0x774006872b0762 0x161404880510a1e) (w 0x3c006872b0762 0x224148400183ba 0xec4302826a801b 0x3e05c81a90242))) (q (q (w 0x18d418b81ef14e9 0xec417b82f50406 0x2e40d484c30242 0xeec0c74051894a) (w 0x15e05380650492 0x104179848905a1 0x192017c02f11b2 0x9840694041874a)) (q (w 0x7ac0d1881080bf 0xe0c31387a303ce 0x1ee00085b880f3 0x248449a88f30b95) (w 0x7c57180670206 0x2160008702803f 0x16f416f81a107f9 0x5841468659042a)))) (q (q (q (w 0x129425b89b30faa 0x1cac394872311ca 0xea42fd83b10c0a 0x271c06240ad8132) (w 0x12941ec882313c6 0x1cac39487230e42 0xec431a86050e4a 0x6cc01086588163)) (q (w 0x72c09740218342 0x1c8c0108720816f 0xc38480b70e56 0x3fc05680990866) (w 0x4243854021810a 0x9fc35b80650006 0x8422582cb0002 0x2b8c03380328133))) (q (q (w 0x4d40cb85d302d2 0x8404c805b0067 0x174019807b00cf 0x232019c02100ce) (w 0x952033c0a7048a 0x6c0d584cd0166 0x8640d881c70236 0x65c00a8169013e)) (q (w 0x8404280530376 0x5602d80ff0066 0x5b42e981f7003d 0x5402e81f303b6) (w 0x3fc0108085026a 0x19643d688e8802b 0x2bc00c80148037 0x3d400d4015802a)))))) (q (q (q (q (q (w 0x665b8872301e6 0x6e09b830105c1 0x27c200cc0190415 0x196400fc82305ca) (w 0x1ae4391872105fa 0x10d415086d50e4a 0x2045bc4021802a 0xdc00f872110a6)) (q (w 0xbf403486590d36 0x5435c87250daa 0x1842f08130803f 0x6a43928037009e) (w 0x7c3914033802a 0x35c003401f8042 0x1c8403481510086 0x1b5439286b90e46))) (q (q (w 0x58a003c0150596 0x1c8c00381a50066 0x112c24380190d72 0x5fa003c003003e) (w 0x10c441b8709055a 0x64042801f000e 0x8d2003c0190a1e 0x271c17a810d09c2)) (q (w 0x21f447083d9091a 0x23940908721094a 0x44392872b0e52 0x1c8c302887f12a6) (w 0x1c1d883830076 0x2c200fc003002a 0x86001801909e2 0x2234019c1ef0811)))) (q (q (q (w 0x181c17b82f5108a 0x13e25c85d70c1e 0x175431a86090065 0x7c00380208067) (w 0x6a40098120803f 0x181422584f10e56 0xe0c43f80110762 0x1c00f8019002a)) (q (w 0xb8401a805e800f 0x143c0034015850e 0x143c00c40078032 0x860768130803f) (w 0x1a6c07680030261 0xeac4228723000e 0x2140148007803e 0x208c385401f8d72))) (q (q (w 0xd603d801e8053 0x6bc07686f503e1 0x75410087a30d36 0xe6c2ea837507a6) (w 0x120c04d83b10816 0x7c04d8b71008a 0x4d43364045806a 0xd400f809b008a)) (q (w 0x22c4076869e808b 0x7c003804505de 0x2a0c075869e808b 0x1aac075842a80a7) (w 0x102c0298823028e 0x16cc1d886050baa 0x1c036405b8756 0x16c0f98b6c80bb))))) (q (q (q (q (w 0x7c003805d0816 0x2dc42438045034a 0x14c205405f806a 0x11400f805d000e) (w 0x21a44ef82a680a7 0x282c173837b00b6 0x14c177810b0afa 0xec2ea860512a6)) (q (w 0x1140d2826f0762 0x7c003805f086e 0x1cba022c723006a 0x5e0228007002e) (w 0x302029c1110271 0x7ec0e780530896 0x114090820103fa 0x7c01a809b000e))) (q (q (w 0x108200bc01709e2 0x1c022815d02aa 0x14e00b81a5003e 0x5c029871f0af9) (w 0x16e003871c80a7 0x6a426786e7007d 0x112c02d805f85de 0x84a029c04500a6)) (q (w 0xfc15984710b02 0xbbc2be87c902be 0x181411881210c12 0x16c036c1a90762) (w 0xe0c422887f0022 0x69402984f10756 0x5e0228001002e 0x26c01b81a90155)))) (q (q (q (w 0x5e00b8722808b 0x282c02a802114d1 0x175400f80170e3a 0x5f2003c0070762) (w 0xd404d86ff00ba 0x29a200bc01f002e 0x5c02e839b017a 0x5e00f80350136)) (q (w 0x1742ea815f0335 0x7c00b81a50762 0x21fc008806c802f 0x41d58383108a) (w 0x6945b884f100b6 0x143c3918017000e 0xb9446e40018032 0x15c42a840078946))) (q (q (w 0x60400040178eee 0x5e00b87788033 0x200fc16f0001 0x31c000402182f2) (w 0x14e0668000806b 0x202ac0c90001 0x2fc000405b8186 0x1b6115800080bb)) (q (w 0x203dc22d0001 0x240c00040818452 0x2364518000810b 0x204cc9450001) (w 0xd3c000409b8412 0x2ae56c8000813f 0x2056ca930001 0x39400040af9096))))))) (q (q (q (q (q (q (w 0x2ce3a880008163 0x205bc1590001 0x187c00040bd9362 0x60eb8000817f) (w 0x1bc03888eb0991 0x12dc38940c18112 0xa650480288187 0x1c5417a84a503dd)) (q (w 0x2a843cb40c58e1e 0x3262388316818f 0x1f4443c82811505 0x30c38a40cd834a) (w 0x34e0b0806c8187 0xf0a06fc7590cbd 0xeac29580dd0016 0x6402d80e08017))) (q (q (w 0x39610382d48033 0x39e3d880e701b1 0x28dc0c8880900fd 0xa14086407f8352) (w 0xc1e1876b01e7 0x1364404807f0012 0x1a402185850122 0xec430281a90462)) (q (w 0x1fe1da885f0022 0x3fe04889fd146d 0x4c3c641038246 0x42e5a586bc8213) (w 0x4460c6818900c1 0x64036816100fd 0x1b1408186c8824f 0x161409381038d66)))) (q (q (q (w 0x641da885f0762 0x1a840924127890e 0x18a40b0828d146e 0xba4129870b00da) (w 0x1a401b8a99132e 0x1b4c38787130d6e 0xed442f8435024e 0x45408f41258032)) (q (w 0x10f408384710516 0xed43f48b4f04e6 0x8c44fe81230832 0x204c0088203146e) (w 0xec430285850352 0x41e09183b510be 0x6a440982070211 0x18142c281070dc2))) (q (q (w 0x1c426441158762 0x9f40ec81bf03da 0x11c40d48a3709ce 0x1b2c46d8123169e) (w 0x217c08a86c50d92 0x185c29383b50fd2 0x29dc24941158076 0x16240c6825105ca)) (q (w 0xed43f4879d0b8a 0x2c7420c411f806e 0x26cc08882e5051a 0xdc54c80c310fa) (w 0x1adc475871500d2 0x454369870f0e26 0xe0c30285fd024a 0x44600c83b1076a))))) (q (q (q (q (w 0x2c6a08ac9750769 0xba454c41258ac6 0x19ba093c019006e 0xf43298665019e) (w 0x4c614182c6825f 0x1dfc03f809113f9 0xec42c284870dc2 0xaa40d4812480ff)) (q (w 0xed442f84870022 0x14ac06e83c30112 0x6409180b50756 0x40c00c811100fe) (w 0x217c1d88585090e 0x18a203fc019076a 0x94c386870b0b9a 0x2a644cb82670006))) (q (q (w 0x1c3c35b8069006e 0xeac108807f0da6 0x44405a84350032 0x40e048829080ff) (w 0x55a092c6e10efe 0x4d62d988450c0a 0x2c1d885850249 0xf0c0608107016a)) (q (w 0xec30b8111016a 0x42a083c01900fe 0x139c14682cd05ca 0x9440d489b310fa) (w 0x1b2c46d81230832 0xec430281070d92 0x6403f83b50bfa 0x204c4708290820f)))) (q (q (q (w 0xec4a983b10b0a 0x1c4c38786d311d6 0x1adc1e1800b0182 0x2d401d8617020e) (w 0x2e00c811100fe 0x6940e287490205 0xf0c2c1807d0112 0x16140238043006e)) (q (w 0x21fc00888050762 0x62c0f5407f8706 0x40e0c780188183 0x641c1887f0fc1) (w 0x41c0f18812820f 0x641a183b10b0a 0x260048192820f 0x6438786d300d1))) (q (q (w 0x4463d381a48217 0xc644dd8b3b0285 0x8c408685990552 0x27e443f86050022) (w 0xeac1c183b10406 0x49602181a90242 0xe0c3c786270181 0x15e400c40c18aee)) (q (w 0x42e54c810a8273 0x4f209dc6b70032 0x269c262413d8352 0x4540c981df02c2) (w 0x6a409084a30a0a 0x185c1c1887f001e 0x6408386b30076 0x65208ac00b0896)))))) (q (q (q (q (q (w 0x1d43f341138226 0x43407f82a903be 0x1edc43f82030a0a 0xe0c03f800f0242) (w 0x11c36b87490896 0x2c00c8487022a 0x3ec03b886a8287 0x112c27886930352)) (q (w 0x6435e86b31232 0x641d8809d0c0a 0x1de08a81430016 0x11c36b8aa1001d) (w 0x64005844b020e 0x29ac007409d80ee 0x6400581078896 0x1de04e80770d66))) (q (q (w 0xc3c26481e50225 0x69408189b5084e 0x224049808f0022 0xd0c43f861700fa) (w 0x121c00c83830076 0x10dc0818110811f 0xac060408f811e 0x2c03b801900ce)) (q (w 0xb2c092402b806e 0x35c01581a50032 0x23c225801900fe 0x1f8a015c00b00ee) (w 0x278c20586c101b6 0x99403286c306ea 0xc03b408f833a 0x3fc0ef83ae813b)))) (q (q (q (w 0x1edc00781210a0a 0x274360838310fe 0x112c00c808f0d7e 0x2c36286b300ee) (w 0x41a03bc4870056 0xac03b800b0d66 0x1de09d802b8032 0x1adc0348119024d)) (q (w 0x23e00c870f0da6 0xbd41bb85f50495 0xf644f1831504ea 0x1c3c047870b1046) (w 0x6941d582110596 0x9fc005807700ca 0x1c32047c4870056 0x23e015808f04ce))) (q (q (w 0x4c23c831708b9 0x21f4409885d05ee 0x1edc1d588450352 0x12941d886050706) (w 0x1b4c225870d013b 0x9fc03281a50e1e 0x6404782670e2a 0x2e015800b00ee)) (q (w 0x15f40e9807d0a59 0x1a7a015c2ef0af2 0xe9c2bc40778132 0x1dc023c0470706) (w 0x1de00580190352 0x214099801f0235 0x7e0fd81ff00f6 0x1a4a023c1a9008d))))) (q (q (q (q (w 0x178203bc0770132 0x1814009408580c2 0x1d3c047c3b10242 0x11c36b81a90183) (w 0x1dc00c800b0896 0x138411c40db89e2 0x238418b85230a4a 0x10a4304895305ee)) (q (w 0xec401d81210986 0x1d2436b87470e9e 0x36c0d480470e9a 0x36e03b80190016) (w 0x354292820d062d 0x1d4c0c2874f0242 0x11c3a486d70e8e 0x1dc00c800b01b6))) (q (q (w 0x1f2a06dc50f01ab 0xbf4090865d041e 0x11c3a486d70ea6 0x36c06a80190016) (w 0x1acc278808e808f 0x21a407d86c281ab 0x194400c81a90d26 0x16cc43f8605005e)) (q (w 0x1b2c1d583830762 0x6403b80470d7a 0x1d4039852e808f 0xf0c1a18043019e) (w 0x1f9a039c03b0c2e 0x382037c06f00e2 0x10fc42e40718132 0x440344075887a)))) (q (q (q (w 0x9da03bc38310fe 0x1594159408b8116 0x14240b2857114ea 0x9ac09680fb0952) (w 0x4c356866b0ebe 0x21fc27881210352 0xec430280750706 0x16c03640998032)) (q (w 0x47451b816101c2 0x640908201016e 0x2c02dc38310fe 0x109c0de8a2881b7) (w 0x7e4af801f136a 0x7c001843b00ed 0x185c03e80dd016a 0xeac01d83430a56))) (q (q (w 0x11c00580db0032 0x27bc003849e803f 0x181400c82ad0042 0x11c00f80370762) (w 0xc21d8068800f 0x21fc008803b0c2e 0x33a00fc0190706 0x1d8c26f807300de)) (q (w 0x2743b240218086 0x141c37840738eda 0x4dc12887d101ae 0x37c1d78015048e) (w 0xdc0a4803b0c2e 0x22c0024015862a 0x10c0ee8073002a 0xc21d803d0042)))))))) (q (q (q (q (q (q (w 0x112c00f803b0c2e 0x5241c1887f0022 0x38200ac019086e 0x77400280df01f6) (w 0x6c12889bb0086 0xeac4fc8037002a 0xc21d803d0042 0x4400f803b0c2e)) (q (w 0x10dc0a4838310fe 0x2c02380070032 0xab4056400581b6 0x6a408f4007886a) (w 0x1de43be887300d2 0xec430280750eee 0x19dc0378276802b 0x3ec097866f0cc2))) (q (q (w 0xbf4034804301c2 0x541d8860500ea 0xc00c801116e2 0x141c1887f000e) (w 0x352002c04701b6 0xf6c11c40078352 0xc6c29183dd08ee 0x1b3c106890d110a)) (q (w 0x18d400186c1000e 0x6a41d881210c0a 0x1436586c50d66 0x1c4023844b0032) (w 0x11bc13e80ca800f 0x6a422a84590326 0x2dc0bd81fc802b 0x1acc1a58015023a)))) (q (q (q (w 0x5647082010d8a 0xc47e81bd0119 0xb2c09080150d7e 0x254c1c1887f11b6) (w 0x1c364803b0c2e 0x6400280710d96 0x2882002c00b008e 0x382003c0f10096)) (q (w 0x2a82005c00501da 0x181408284bb007e 0x6a41d884d90672 0x3a404b80159162) (w 0x13c40368161004a 0x2c00c80050896 0xfc34f401b815e 0x543b780eb05ae))) (q (q (w 0x140368161005a 0x22c40d4844b09e2 0xe0c43f80110016 0x2e00c80af0036) (w 0x31c00b892f1415 0x1b40768161005a 0x2bc1d58845000a 0x34c05140158016)) (q (w 0x6400a81a90016 0x1a7c50586a48017 0x17453483ab108a 0x140058053002b) (w 0x5e022882c8017 0x19a005c05b0015 0x2034330401b80b2 0x9443e883150eca))))) (q (q (q (q (w 0x3ac544884514d2 0x1f405084370756 0x1f5c0578003000e 0x2c00c801b034a) (w 0x8143384007800a 0x39c26c401b9026 0x30c00d80ed0352 0x2bc0018161012e)) (q (w 0x1400c806d0fae 0xe0c3db83ab108a 0x382003c0070016 0x1f5c050801f81d6) (w 0x1540058005000e 0x58403d4007800a 0x1f5c08e81f5146e 0x640908201016e))) (q (q (w 0x2c002838310fe 0x1e0028055000e 0x4a4090805f0a99 0x1c005c0e30896) (w 0x25c11740218032 0x1c00280190fae 0x2c343d140258042 0x1f5c05081a901d6)) (q (w 0x1c0028019004a 0x17449d40218042 0x1c00280190042 0x83c017893c8043) (w 0x2dc43a3877d0ef2 0x16cc43f86050162 0xeac1c183b10242 0x9600380050032)))) (q (q (q (w 0x102c1728ae300d9 0x1f404a8a571572 0xe0c4fc80170fae 0xc00380190756) (w 0x1e0028021004a 0x21fc0c88161013d 0x1402a8006802f 0xdfc1418678800f)) (q (w 0x33443c831302b6 0x254c1c18627034a 0x95c09840218076 0x142398006804b) (w 0x1e8c01789a2800b 0x16cc0d480390252 0xe0c43f87b70756 0x2ca003c3b10c0a))) (q (q (w 0x8143834039800a 0x4e409440458cfe 0x11e00281830032 0x62025c1210031) (w 0x1ada022c045027a 0x12c0228673040a 0x1560418382808b 0x6410280250d15)) (q (w 0x964a988710a4e 0x1ada02cc2050f11 0x12a02dc6730d2e 0xe4022405f840a) (w 0x60028000808b 0x1c32036c3250155 0x2c4022406f8052 0x1ce05e804480e3)))))) (q (q (q (q (w 0x8602980210031 0x8434282930e19 0x11400c8073037a 0xb4c4e6407380fa) (w 0x16d40d282ef0042 0x640d480170bc2 0x1a1442a870c802f 0x6404081bd002e)) (q (w 0x14c4198037034a 0x204a00bc04500e6 0xe0c2ec87b7004a 0xbbc00c802909ae) (w 0x1c3406c80588043 0x8600c80210d0a 0xbbc01484ef118d 0x1f40748037071e))) (q (q (w 0x11400c81a90042 0xbc0f84015802a 0x22e4476884501da 0x16345a485cf0ace) (w 0x204c59c85850b16 0xb404f402185de 0x2342012c05309d2 0x8617780211046)) (q (w 0x107a016c6970d09 0x16e4012802d0042 0x1c400c80450352 0x254438a4021800a) (w 0x6dc2ed820511da 0xbbc0d4837f02be 0x9433a803e804b 0x1de2012c1a905de)))) (q (q (q (w 0xb60d486dd011e 0xb401286d70181 0x5c00a40258352 0x13c402280250896) (w 0x840d2801900e2 0x1d1c028874e802b 0x16e400a87490dae 0x1c400c8045000a)) (q (w 0x5e50d804a802b 0x81403c4015802a 0x1dcc342870d01b2 0x8600280190dba) (w 0x14c0f481bd0101 0x1a2c1f5864c804b 0x52017c0870cfe 0x21b4012403f8a1e))) (q (w 0x286c0d4802f080e 0x69407a8019008a 0xfc000800500da 0x38a012c045002a) (w 0x14017c0190062 0x16e4012803f002a 0x25808a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1925351),(1,1794255),(2,115),(3,9150639016134654951471),(4,11142081144891507925006),(5,1117015866716110895),(6,30225174812376516291387398),(7,486444838540402722),(8,20267261987),(9,111225603105064813412614178),(10,123159128227992),(11,16644489368),(12,46),(13,1441237652866523183),(14,2914918868504595914774),(15,1302681),(16,1035951071812583520),(17,990912328974418034),(18,129206442180760),(19,30226244885683268952932358),(20,981897980679036982),(21,968327251500589087),(22,8634085098790144704559),(23,74962071799251429072748658),(24,1058472921126355058),(25,8356649896772287512082391287529520),(26,14698127515),(28,183),(29,420),(31,136903023575192),(32,1121523315238363289),(34,13825720472),(35,74962071826266428156395542),(36,968390482010407065),(37,56),(38,65894390196743839915696154),(39,297140067799315432171870322736),(40,34458333912661998065541154),(42,4206321549807121063958),(43,75264155635160451491553327),(45,819742003800956958),(46,10671595675),(47,450585),(48,15975330754186642186254),(49,69823103471688896651452438),(50,127008090284239),(51,1121523315238363278),(52,450385803542257678),(53,56826525286097205461726660409856114694),(54,129207314866290),(55,1008926177124335670),(58,24696889391),(60,34458075460063492246388770),(63,8522643485873922064399),(65,130870426294833415283007510),(66,13023851702393113927694),(71,4427700518928735658018),(72,21475287081),(76,75264266311063561170075664),(77,14698561738),(78,32342529260895662061772834),(83,1121523315238363340),(89,1499250),(92,8120623151),(93,513459841181311003),(95,129207314604146),(98,517268081330398861185609289824506959429686),(100,31738103244576495296380962),(104,1008906378196746294),(105,1261611),(114,4464503909244412878862),(115,871579309156658784512397140007),(121,30226502977949823379136518),(123,100065826971702),(127,792372902953184414267016003618),(128,1008926177124139038),(132,911194599560530100073072558114),(133,7600878300365559554079),(134,222108060024866),(135,4206249492763375951903),(139,123705662578718),(144,458799),(148,1117005969499996207),(149,262474420197709230964178378775),(154,1062277076977450250388841881679),(159,1117015859333095471),(160,8523382168583600185458),(162,195170025144354),(167,122414291183444772698447894),(179,75264155662188648540119154),(193,1058472916629209118),(204,8080367521303252688919),(210,1753174),(218,106393073004367394854592566),(228,1121523315909517519),(230,106691393146004389497135118),(270,1010265470147019751397685649430),(282,1824012830304206920),(302,12027736546106405347334),(307,15100985398),(315,50029859618835),(328,450381955251453958),(329,247725470450393110),(331,1486237360491970635),(338,986406528108871734),(339,1837523630058872904),(341,1121520566727778418),(345,15052993577442018517068),(349,3689596534713930211351),(356,1008919572671488031),(382,450385803542257681),(392,247615514129579597174357114886),(398,69823546725036846612226079),(402,120410953375858),(403,8080619713538147344415),(417,2080555022),(422,1771099121151404851214),(430,247724369865023502),(449,432),(451,3154452505),(461,6510313552),(468,416),(469,428),(472,413),(474,424),(475,436899197472727065),(481,2080587798),(482,963870386419859479),(500,134155586650226),(534,194621209362531),(535,194621209395299),(536,129208120270962),(537,15705358563),(582,7785513052),(609,7181303856),(615,66526963695663),(620,26391433527334),(628,986406529451376754),(650,1116992773749678110),(652,108202698242195238399959087),(657,224856839094306),(661,3514655),(687,175925551816729),(696,128657893728352),(700,43433863667734),(732,12215115830),(735,986407080079966322),(756,1288055334031769617),(762,32040223946947669793529928),(765,3416427),(772,226505905512496),(789,176478126571608),(840,1099002568590942322),(843,3691372569),(876,1008926173902381086),(893,1117016410699268112),(927,1058473471284396146),(962,1013409981984587792),(980,8043600154838469697559),(983,3383655),(984,8486484158686758821927),(1000,47834259308566),(1014,193520556793944),(1026,3547423),(1036,114363101986887),(1041,6510305360),(1070,202317388120111),(1071,3481903),(1080,3449175),(1084,8080367511959618904086),(1085,127008023118031),(1086,202317320814639),(1087,3547439),(1092,9150593984536427307062),(1164,927828394320977935),(1203,120410617782426),(1236,53332421525578),(1239,14765744338),(1241,199018786078794),(1265,6510305368),(1272,129206576603281),(1284,927841585306673206),(1302,247724370334785558),(1337,179776862355490),(1356,7600878300365559554063),(1360,128656685768782),(1424,108202661326189092844003375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564117 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x9400a80f5000d 0x2cc01f80450032 0x2cc00b4007800a 0x1d40304015800a) (w 0x961d883830c0a 0x1a0c01fc1cd0fd9 0xd7434286870cea 0x29c0a081c90032)) (q (w 0xdd40338037000a 0xfc386404580ca 0x114369870f0e16 0x5040e480b30032) (w 0x19c01b8005014e 0x157a01fc06506ea 0x1adc36c86c30c56 0xdd40d4803f0ce6))) (q (q (w 0x72405380650282 0x1400380b30032 0x14102810e807f 0xc00340458032) (w 0x1a34252800e80a7 0x16600c80450cea 0xddc2548043004d 0xd0c411827704ea)) (q (w 0x19d434189e3001e 0x6402286850d0e 0x1c2c1db870c804f 0x60c01880270cf2) (w 0x14c1e281a50896 0x9e00280b3007e 0x16c2f480590131 0xe0c43f88050022)))) (q (q (q (w 0xfc0d283c5004e 0x112c00280b30032 0x1a5c02a868a804f 0xa42018c0050032) (w 0xd0c1c382770086 0x1b4c38786790e16 0xa42018c0190062 0x34201fc0890406)) (q (w 0xfc33c82670152 0x21fc02180750022 0x48401287a90c0a 0x2cc01883b10706) (w 0x16c00c81a9000a 0x9c00280b30032 0x1cfa00ac01500a6 0x6f408e83e909fa))) (q (q (w 0x640d48293145a 0x9e04380050862 0x12a410185230565 0x1a0c007812113c6) (w 0x9c34386750d0a 0x69422580190006 0xc60d4808e804f 0x9c02f86750d1a)) (q (w 0x15c28784f10896 0x2cc00a85b90032 0x2cc00b8005000e 0x39c07f4027800a) (w 0x6c03a801101da 0x16142ea860510fe 0x16e424383b10706 0x9c00c80050166))))) (q (q (q (q (w 0x143c00380150006 0x6a406984d8800f 0x17407680ef01ce 0x161400280b30036) (w 0x5402983b10baa 0x31200ac0270032 0x84068846f054e 0x21f4133885d0a46)) (q (w 0x1c2c38a8387094a 0x4400a86790e26 0x181431a887f00ea 0x13c405983b10706) (w 0x9c02980050032 0x140598017000e 0x15e4041874c800f 0x5600c80050706))) (q (q (w 0x5e00280550031 0x4d200dc00500d9 0x3fa010c5f10f5e 0x52013c85f0b0a) (w 0x42c01fc1a50126 0x116000801b0032 0x146421784710289 0x1b2435e80211642)) (q (w 0x1acc36286b70d86 0x6c0d28001008a 0x641d98487000a 0x8600280bf0006) (w 0x1d3400a812b0099 0xa400c802b0dae 0x5608080190592 0x9a014c03f00dd)))) (q (q (q (w 0x1b241d883b50246 0x9e35986c50d6e 0x1d400882350219 0x182442f837b06ee) (w 0xed403182030c0a 0x24c0d481210762 0x1160a7810c807f 0x4407f81e30f62)) (q (w 0x181442f820300ea 0xed4090852b0b0a 0x6424383ab0762 0xbe44f88656809b) (w 0x1c34385882305ca 0x842438015009a 0x8401440158002 0x1daa014c0150002))) (q (q (w 0x80c3bf86e1008a 0xeac08780170a56 0x11600c80050126 0x10c2fa83111351) (w 0xbdc17a802506ee 0x1c2c41181a913c6 0x114369870f0e1a 0x540d280290596)) (q (w 0x640008021090e 0x121c00c8001004e 0x5604980468003 0x143c000c0390001) (w 0xc13380150043 0x56000801b034a 0x3941a681a70df5 0x3f448c86ab0246)))))) (q (q (q (q (q (w 0x1c052809301f2 0x69400182670032 0x8400080150036 0x840008005005e) (w 0x6e18289f0802b 0x92013c0b90cdd 0x6a400d8027007a 0x401080150032)) (q (w 0x145200ac00104ce 0x1b2409180790a1e 0x1acc36286b70306 0x40028019002a) (w 0x8a000c0050166 0x5601a800502ce 0xc9434f83270031 0x6e00380050082))) (q (q (w 0x24c2bc803f0d3d 0x6e00c801b034a 0x3e36e8571001d 0x6e22580190036) (w 0x1d40088a7304b9 0x181442f80430fa2 0xdec1bb82030176 0xf0c1d883b50686)) (q (w 0x142bc8879021e 0x6401a844b0766 0x112c2788019005a 0x69400280350332) (w 0xfe200ac01b002a 0xc944d7809b057e 0x1aaa00dc0050556 0x6c0d28093002e)))) (q (q (q (w 0x123200dc0150866 0xa34024801d1542 0x259c12884dd07a6 0x16fc348802309d2) (w 0x6400383a5064a 0x7600284330556 0x1b843bb809d0f19 0x740d280170efe)) (q (w 0x6400d80350332 0x560008015000a 0x1c5436984f10061 0x7622580190037) (w 0xbdc42e80c90065 0x12941d884c30c0a 0x1c3c36984f10352 0x6400087150e1a))) (q (q (w 0x5400e80050e26 0x1b5c00940158002 0x48401586050e9e 0x1c02081a90762) (w 0x4e00c844b09e2 0xe6c3b682971365 0x16b410e814f085a 0x44291810d0bce)) (q (w 0x21c442f852b00ea 0x80c2fd85d50c0a 0xec1da83ab0af2 0x24c08783a90762) (w 0x112c0028013034a 0x6400780010032 0x3e22580150002 0x44084800d002d))))) (q (q (q (q (w 0x181442f804300ea 0xec41da80250406 0x13c400c81a90242 0x6a006c001001e) (w 0x3e22580190002 0x13c23783b10065 0x140d483d9094a 0x64385870f09e2)) (q (w 0x1c3400787150e26 0x360008015001a 0x6436286b300a1 0x1b2c36186b7000a) (w 0x2a000c001001a 0x2e0028019063a 0x24c2bc803f0251 0x4fc00c800b034a))) (q (q (w 0x3cc03f400b8032 0x1a404887710086 0x181403a85850172 0xed442f80110762) (w 0x2e000800b0032 0x1c3c54c80850369 0xa940d280030352 0x1c643868019000a)) (q (w 0x1aa001c00b0002 0x21c401b80431032 0x694444803b00d2 0x282417b82f510f6) (w 0xc38584cf05ca 0x1b4c387870d0e32 0xe00c80010016 0x2443c882bb002d)))) (q (q (w 0x161403a80110172 0xed442f83b10c0a 0xe00080030032 0x1c3c17e80f70cad) (w 0x1c00c80030da6 0xc28a804a8007 0x17a2000c0390002 0x193c01e81a70012)) (q (w 0xeac29583b510be 0x1c07c80fd0032 0xbf43c240038002 0x1c00186d30e1e) (w 0x1c08b80010032 0x1a000c0390002 0x1003e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h80 h95 h96 h123 h125 h126 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564117 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1394,(R u63 Z2392 63),Z3809⟩,⟨Z517,(R u98 Z1828 98),Z2693,Z3929⟩,⟨(R (R u80 Z828 80) u96 96),Z2042,(R Z3121 u123 123),Z4032⟩,⟨(R u82 Z1115 82),Z2231,Z3587,Z4142⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R Z1446 u96 96),(R u128 Z2478 128),Z3849⟩,⟨(R (R Z562 u67 67) u73 73),(R u69 Z1882 69),(R (R Z2752 u119 119) u125 125),(R Z3950 u14 14)⟩,⟨Z926,Z2093,Z3327,(R Z4055 u29 29)⟩,⟨Z1182,Z2257,Z3644,Z1182⟩⟩,⟨⟨Z310,(R u34 Z1720 34),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z648,(R u98 Z1937 98),Z2932,Z3971⟩,⟨(R u18 Z972 18),(R u98 Z2152 98),Z3437,Z4099⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z2300 u61 61),Z3718,(R (R Z1256 u26 26) u29 29)⟩⟩,⟨⟨Z363,Z1778,(R (R Z2641 u119 119) u123 123),Z3908⟩,⟨(R Z750 u31 31),(R (R Z2009 u111 111) u119 119),(R u62 Z2971 62),Z4005⟩,⟨Z1023,(R Z2195 u59 59),Z3517,Z4121⟩,⟨Z1344,(R u62 Z2343 62),Z3764,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1404,(R u63 Z2399 63),Z3828⟩,⟨Z524,(R u98 Z1839 98),Z2710,Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),Z2055,(R u62 (R u30 Z3197 30) 62),Z4039⟩,⟨Z1130,Z2239,Z3616,Z4149⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2499,Z3861⟩,⟨Z575,Z1892,(R u62 (R u56 Z2767 56) 62),(R Z3954 u14 14)⟩,⟨Z938,(R (R Z2114 u73 73) u97 97),Z3335,(R Z4059 u29 29)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2262,Z3663,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R Z323 u5 5),(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3885⟩,⟨(R u69 Z658 69),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z3975⟩,⟨(R u18 Z983 18),(R u98 Z2163 98),Z3463,Z4106⟩,⟨Z1268,(R Z2324 u111 111),Z3726,Z1268⟩⟩,⟨⟨Z402,(R (R Z1795 u67 67) u97 97),(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨(R (R Z776 u95 95) u111 111),(R u56 Z2014 56),Z2995,Z4017⟩,⟨(R u69 Z1052 69),Z2205,Z3540,Z4126⟩,⟨(R (R Z1364 u31 31) u59 59),Z2362,Z3784,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1414,Z2446,Z3832⟩,⟨Z530,Z1855,(R (R Z2724 u55 55) u61 61),Z3938⟩,⟨(R u82 Z907 82),Z2065,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4043⟩,⟨(R (R Z1153 u31 31) u55 55),Z2245,Z3620,Z4156⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u14 14) u22 22),(R u32 (R u30 Z1617 30) 32),Z2525,Z3866⟩,⟨(R u80 Z597 80),Z1905,(R u56 Z2871 56),(R Z3959 u14 14)⟩,⟨Z950,(R u34 Z2119 34),Z3352,Z4079⟩,⟨Z1211,Z2274,Z3684,Z1211⟩⟩,⟨⟨Z334,Z1746,Z2604,Z3897⟩,⟨(R u80 Z701 80),(R Z1982 u55 55),Z2958,Z3981⟩,⟨(R u82 Z998 82),Z2174,Z3488,Z4111⟩,⟨(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3739,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1801 34),(R u56 Z2654 56),(R Z3918 u14 14)⟩,⟨(R u80 Z808 80),Z2020,Z3071,Z4023⟩,⟨(R u69 Z1059 69),(R (R Z2221 u111 111) u123 123),Z3559,Z4131⟩,⟨Z1370,(R Z2376 u126 126),Z3791,Z1370⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1430,(R (R Z2459 u16 16) u64 64),Z3840⟩,⟨Z548,(R Z1875 u5 5),Z2745,(R Z3944 u14 14)⟩,⟨(R u82 Z914 82),Z2080,Z3321,Z4048⟩,⟨(R (R Z1177 u95 95) u119 119),Z2253,Z3637,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z305,(R u34 (R u1 Z1668 1) 34),Z2541,Z3875⟩,⟨(R (R (R Z639 u5 5) u14 14) u29 29),(R u34 Z1917 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3965 u29 29)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2134 34),Z3384,Z4088⟩,⟨(R (R Z1233 u96 96) u120 120),Z2285,Z3697,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z341 69),Z1765,(R (R Z2620 u55 55) u59 59),(R Z3902 u29 29)⟩,⟨(R (R Z745 u16 16) u31 31),Z1997,(R Z2962 u123 123),Z3995⟩,⟨(R u82 Z1009 82),Z2181,Z3496,Z4116⟩,⟨(R u82 Z1334 82),(R u62 Z2332 62),Z3760,(R u82 Z1334 82)⟩⟩,⟨⟨Z497,(R u34 Z1813 34),(R u56 Z2665 56),Z3923⟩,⟨(R u80 Z816 80),(R u56 Z2031 56),(R (R Z3094 u59 59) u64 64),Z4027⟩,⟨(R u69 Z1069 69),Z2226,Z3575,Z4136⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2381 u126 126),Z3801,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1399 32),(R u63 Z2394 63),Z3823⟩,⟨Z518,(R u98 Z1829 98),(R Z2696 u120 120),Z3930⟩,⟨(R (R u80 Z829 80) u96 96),Z2044,(R u62 Z3194 62),(R Z4034 u29 29)⟩,⟨(R u82 Z1121 82),Z2233,Z3613,Z4144⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1490,(R u128 (R u80 Z2480 80) 128),Z3854⟩,⟨(R (R Z564 u67 67) u73 73),Z1886,Z2753,(R Z3951 u14 14)⟩,⟨Z935,Z2096,Z3328,(R Z4056 u29 29)⟩,⟨(R u32 Z1187 32),Z2258,Z3649,(R u32 Z1187 32)⟩⟩,⟨⟨Z317,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3882⟩,⟨(R u69 Z652 69),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3972⟩,⟨(R u18 Z973 18),(R u98 Z2154 98),Z3445,Z4103⟩,⟨(R (R Z1260 u26 26) u29 29),(R Z2302 u61 61),Z3719,(R (R Z1260 u26 26) u29 29)⟩⟩,⟨⟨(R Z377 u16 16),Z1780,(R (R Z2642 u119 119) u123 123),Z3909⟩,⟨(R u80 Z751 80),(R (R Z2010 u111 111) u119 119),(R u62 Z2977 62),Z4007⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R Z2196 u59 59),Z3524,Z4122⟩,⟨Z1349,Z2356,Z3765,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1411 32),(R u63 Z2401 63),Z3829⟩,⟨Z525,(R u98 Z1841 98),Z2719,Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2058 u120 120),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4040⟩,⟨Z1135,Z2240,Z3617,Z4150⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2511,Z3862⟩,⟨(R Z588 u16 16),(R u69 Z1893 69),Z2789,(R Z3955 u14 14)⟩,⟨Z940,(R (R Z2115 u73 73) u97 97),Z3337,(R Z4060 u29 29)⟩,⟨(R u56 Z1192 56),Z2266,Z3665,(R u56 Z1192 56)⟩⟩,⟨⟨(R u69 Z328 69),(R u98 Z1740 98),Z2594,Z3886⟩,⟨(R u69 Z659 69),Z1958,Z2946,Z3976⟩,⟨(R u18 Z985 18),Z2170,Z3464,Z4107⟩,⟨Z1274,(R (R Z2325 u111 111) u125 125),Z3733,Z1274⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1796 u67 67) u97 97),Z2647,Z3913⟩,⟨(R u80 Z804 80),Z2016,Z3001,(R Z4018 u29 29)⟩,⟨Z1053,Z2211,Z3542,Z4127⟩,⟨(R (R Z1366 u31 31) u59 59),Z2364,Z3786,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1418 u26 26),(R Z2456 u64 64),Z3833⟩,⟨Z531,Z1860,(R (R Z2726 u55 55) u61 61),(R Z3940 u14 14)⟩,⟨(R u82 Z909 82),Z2067,Z3317,Z4044⟩,⟨(R (R Z1154 u31 31) u55 55),Z2247,Z3632,Z4159⟩⟩,⟨⟨(R u69 Z275 69),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2537 u81 81) u97 97),Z3868⟩,⟨(R u80 Z598 80),(R u34 Z1906 34),(R u56 Z2875 56),Z3961⟩,⟨Z952,(R u34 Z2122 34),Z3353,Z4081⟩,⟨Z1214,Z2276,Z3686,Z1214⟩⟩,⟨⟨Z335,Z1751,(R (R Z2615 u55 55) u59 59),Z3898⟩,⟨(R Z722 u94 94),(R Z1983 u55 55),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨(R u82 Z999 82),Z2175,Z3489,Z4112⟩,⟨(R u82 Z1322 82),Z2329,Z3756,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1802 34),Z2655,Z3919⟩,⟨(R u80 Z810 80),(R u56 Z2021 56),Z3091,Z4024⟩,⟨(R u69 Z1063 69),(R (R Z2222 u111 111) u123 123),Z3560,Z4133⟩,⟨Z1375,Z2377,Z3794,Z1375⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1436,(R (R Z2460 u16 16) u64 64),Z3841⟩,⟨Z557,(R Z1877 u5 5),(R (R Z2747 u119 119) u125 125),(R (R Z3945 u14 14) u29 29)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2086,Z3323,(R Z4051 u29 29)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2254,Z3639,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z307,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3876⟩,⟨(R (R (R Z643 u5 5) u14 14) u29 29),(R u34 Z1922 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3967⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2145 98),Z3385,Z4091⟩,⟨(R (R Z1234 u96 96) u120 120),Z2287,Z3703,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z342 69),Z1768,Z2623,Z3904⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z2005 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨(R u82 Z1011 82),Z2183,Z3498,Z4117⟩,⟨(R Z1337 u94 94),(R u62 Z2335 62),Z3761,(R Z1337 u94 94)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u34 Z1814 34),Z2671,(R Z3924 u29 29)⟩,⟨(R u80 Z818 80),Z2033,(R (R Z3096 u59 59) u64 64),Z4028⟩,⟨(R Z1071 u81 81),Z2228,Z3577,Z4138⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2385 63),Z3803,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u32 Z1400 32),(R u63 Z2396 63),Z3826⟩,⟨Z519,(R u98 Z1836 98),(R Z2699 u120 120),Z3931⟩,⟨(R u18 (R u1 Z833 1) 18),Z2046,(R u62 (R u30 Z3195 30) 62),Z4036⟩,⟨(R Z1126 u94 94),Z2235,Z3614,Z4147⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1494 u94 94) u95 95),(R u128 (R u80 Z2481 80) 128),Z3858⟩,⟨Z565,(R u69 Z1887 69),(R u62 (R u56 Z2755 56) 62),(R Z3952 u14 14)⟩,⟨Z936,Z2102,Z3331,(R Z4057 u29 29)⟩,⟨(R u56 Z1189 56),Z2259,Z3651,(R u56 Z1189 56)⟩⟩,⟨⟨Z318,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3883⟩,⟨(R u69 Z653 69),(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z3973⟩,⟨(R u18 Z981 18),(R u98 Z2157 98),Z3449,Z4104⟩,⟨Z1262,Z2307,Z3722,Z1262⟩⟩,⟨⟨(R Z378 u16 16),Z1789,(R Z2644 u123 123),Z3910⟩,⟨(R u80 Z752 80),Z2011,(R Z2989 u26 26),Z4011⟩,⟨(R (R (R Z1048 u5 5) u22 22) u29 29),Z2198,Z3525,Z4124⟩,⟨Z1355,Z2357,Z3773,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1412 32),(R u63 Z2402 63),Z3830⟩,⟨Z528,Z1852,(R (R Z2721 u55 55) u61 61),Z3935⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),(R Z2063 u120 120),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4041⟩,⟨Z1141,Z2241,Z3618,Z4153⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1498 u94 94) u125 125),Z2512,Z3863⟩,⟨(R Z590 u16 16),(R u69 Z1894 69),(R (R Z2800 u120 120) u126 126),(R Z3956 u14 14)⟩,⟨Z941,(R (R Z2116 u73 73) u97 97),Z3339,(R Z4062 u29 29)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2268,Z3670,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u69 Z329 69),(R u98 Z1742 98),Z2597,Z3895⟩,⟨Z660,Z1971,Z2947,Z3978⟩,⟨(R u18 Z986 18),Z2171,Z3465,Z4108⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3735,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z417 1),Z1799,(R u56 Z2652 56),Z3915⟩,⟨(R u80 Z805 80),(R u56 Z2017 56),(R Z3016 u126 126),Z4020⟩,⟨(R u69 Z1057 69),(R (R Z2217 u111 111) u123 123),Z3543,Z4128⟩,⟨(R (R Z1367 u31 31) u59 59),Z2368,Z3787,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1423,(R Z2457 u16 16),Z3835⟩,⟨Z544,Z1866,Z2732,(R Z3941 u14 14)⟩,⟨(R u82 Z910 82),Z2076,Z3318,Z4045⟩,⟨(R (R Z1155 u31 31) u55 55),Z2250,Z3633,Z4160⟩⟩,⟨⟨(R u69 Z277 69),(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u81 81) u97 97),Z3873⟩,⟨Z618,(R u34 Z1910 34),(R u56 Z2878 56),Z3963⟩,⟨Z961,(R u34 Z2128 34),Z3375,Z4083⟩,⟨(R (R Z1230 u96 96) u120 120),Z2278,Z3688,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z336,Z1752,(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨Z724,(R Z1984 u55 55),(R (R Z2960 u123 123) u125 125),(R Z3985 u29 29)⟩,⟨(R u82 Z1000 82),Z2177,Z3493,Z4114⟩,⟨(R u82 Z1323 82),Z2330,Z3758,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1810 34),Z2656,Z3920⟩,⟨(R u80 Z812 80),(R u56 Z2025 56),(R (R Z3092 u59 59) u64 64),Z4025⟩,⟨Z1064,Z2223,Z3572,Z4134⟩,⟨Z1381,(R Z2378 u126 126),Z3799,Z1381⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1440,(R u128 Z2475 128),Z3847⟩,⟨(R (R Z559 u67 67) u73 73),Z1880,(R (R Z2748 u119 119) u125 125),(R Z3947 u14 14)⟩,⟨Z917,Z2089,Z3324,(R Z4053 u29 29)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2255,Z3641,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R u34 Z1714 34),(R u34 (R u18 Z2557 18) 34),Z3877⟩,⟨(R u69 Z646 69),(R u98 Z1932 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3969⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z2148 98),Z3397,Z4093⟩,⟨Z1235,(R Z2297 u61 61),Z3706,Z1235⟩⟩,⟨⟨Z346,Z1769,Z2630,Z3906⟩,⟨(R (R Z748 u16 16) u31 31),(R Z2006 u111 111),Z2965,Z3999⟩,⟨(R u82 Z1012 82),(R Z2191 u59 59),Z3505,Z4118⟩,⟨Z1341,(R u62 Z2337 62),Z3762,Z1341⟩⟩,⟨⟨Z512,(R u98 Z1826 98),Z2681,Z3926⟩,⟨(R u80 Z821 80),Z2039,(R u128 Z3108 128),Z4029⟩,⟨(R u82 Z1103 82),Z2229,Z3579,Z4139⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2388 63),Z3806,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u32 Z1401 32),(R u63 Z2398 63),Z3827⟩,⟨Z522,(R u98 Z1837 98),Z2700,Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),Z2052,(R u62 (R u30 Z3196 30) 62),Z4038⟩,⟨Z1129,Z2236,Z3615,Z4148⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2488,Z3860⟩,⟨Z574,(R u69 Z1888 69),(R u56 Z2756 56),(R Z3953 u14 14)⟩,⟨Z937,(R (R Z2112 u73 73) u97 97),Z3333,(R Z4058 u29 29)⟩,⟨(R u32 Z1190 32),Z2261,Z3661,(R u32 Z1190 32)⟩⟩,⟨⟨Z320,(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3884⟩,⟨Z654,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3974⟩,⟨(R u18 Z982 18),(R u98 Z2160 98),Z3460,Z4105⟩,⟨Z1265,(R (R Z2323 u111 111) u125 125),Z3725,Z1265⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z1794 u67 67) u97 97),(R (R Z2645 u119 119) u123 123),Z3911⟩,⟨(R u80 Z755 80),Z2013,Z2994,Z4013⟩,⟨Z1051,Z2200,Z3536,Z4125⟩,⟨(R (R Z1363 u31 31) u59 59),Z2359,Z3774,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1413 32),Z2435,Z3831⟩,⟨Z529,Z1854,(R (R Z2722 u55 55) u61 61),Z3937⟩,⟨(R u82 Z906 82),Z2064,(R u128 (R u127 Z3296 127) 128),Z4042⟩,⟨(R (R Z1151 u31 31) u55 55),Z2242,Z3619,Z4155⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1499 u95 95) u125 125),Z2513,Z3864⟩,⟨(R u80 Z592 80),(R u69 Z1898 69),(R (R Z2805 u120 120) u126 126),(R Z3958 u14 14)⟩,⟨Z948,Z2117,Z3341,(R Z4063 u29 29)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2272,Z3680,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u69 Z330 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2598,(R Z3896 u14 14)⟩,⟨(R u69 Z664 69),(R Z1979 u55 55),Z2948,Z3979⟩,⟨(R u82 Z997 82),Z2172,Z3467,Z4109⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2327 u125 125),Z3738,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1800 34),(R u56 Z2653 56),Z3916⟩,⟨(R u80 Z807 80),(R u56 Z2019 56),(R Z3017 u126 126),Z4022⟩,⟨Z1058,(R (R Z2219 u111 111) u123 123),Z3553,Z4130⟩,⟨Z1369,Z2370,Z3789,Z1369⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1429,(R (R Z2458 u16 16) u64 64),Z3837⟩,⟨Z545,(R Z1874 u5 5),Z2736,(R Z3943 u14 14)⟩,⟨(R u82 Z912 82),Z2077,Z3319,Z4047⟩,⟨Z1161,Z2252,Z3635,Z4165⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),(R (R Z2539 u81 81) u97 97),Z3874⟩,⟨Z631,(R u34 Z1916 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3964⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z2131 34),Z3380,Z4085⟩,⟨(R (R Z1232 u96 96) u120 120),Z2283,Z3691,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z340 69),Z1763,(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨Z735,Z1985,(R (R Z2961 u123 123) u125 125),Z3993⟩,⟨(R u82 Z1007 82),Z2179,Z3495,Z4115⟩,⟨(R u82 Z1329 82),Z2331,Z3759,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1811 34),(R u56 Z2664 56),Z3922⟩,⟨(R u80 Z814 80),(R u56 Z2028 56),(R (R Z3093 u59 59) u64 64),Z4026⟩,⟨(R u69 Z1065 69),Z2224,Z3574,Z4135⟩,⟨(R Z1388 u95 95),(R Z2379 u126 126),Z3800,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1441 u96 96),(R u128 (R u80 Z2477 80) 128),Z3848⟩,⟨(R (R Z560 u67 67) u73 73),Z1881,(R (R Z2750 u119 119) u125 125),(R Z3949 u14 14)⟩,⟨Z924,Z2091,Z3325,(R Z4054 u29 29)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2256,Z3642,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z309,(R u34 Z1715 34),(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨Z647,(R u98 Z1936 98),Z2912,Z3970⟩,⟨Z970,(R u98 Z2151 98),Z3399,Z4097⟩,⟨Z1251,(R Z2299 u61 61),Z3716,Z1251⟩⟩,⟨⟨Z353,Z1777,Z2636,Z3907⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z2008 u111 111) u119 119),(R u62 Z2966 62),Z4002⟩,⟨Z1021,(R Z2193 u59 59),Z3506,Z4119⟩,⟨Z1343,(R u62 Z2341 62),Z3763,Z1343⟩⟩,⟨⟨Z513,(R u98 Z1827 98),Z2682,Z3928⟩,⟨(R (R u80 Z827 80) u96 96),Z2041,(R u128 Z3114 128),Z4031⟩,⟨(R u82 Z1109 82),Z2230,Z3582,Z4141⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2390 63),Z3808,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
