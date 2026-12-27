import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2561499 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 63225878437907) (lf 136903762026649) (lf 3391851)) (node (lf 116560313417877) (lf 1414162721943142426) (lf 1612345848116297766) (lf 548894)) (node (lf 2214797329) (lf 13490512009) (lf 7852679221) (lf 2031717)) (node (lf 12550791339) (lf 50033618231379) (lf 3457327) (lf 12550791339))) (node (node (lf 1269903) (lf 4094074901) (lf 6241869909) (lf 3506557)) (node (lf 14362787991) (lf 499765) (lf 136904835670185) (lf 1966115)) (node (lf 1876141) (lf 15772262603) (lf 208914994790492) (lf 1876141)) (node (lf 15906218155) (lf 133055538430163) (lf 3522875) (lf 15906218155))) (node (node (lf 43432789811215) (lf 30239992635415) (lf 778331) (lf 113259361976336)) (node (lf 10404224882845128286226) (lf 11953940565911115726914) (lf 7315742797) (lf 113262180548666)) (node (lf 126456052383911) (lf 14832771277) (lf 3449251) (lf 126456052383911)) (node (lf 97318524477583) (lf 16443482325) (lf 3244363) (lf 97318524477583))) (node (node (lf 7674638247921714299016) (lf 3825639449) (lf 106993846205060452603936802) (lf 16107372568)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 1085497268139327664) (lf 133054732320846)) (node (lf 15637749897) (lf 114363102445710) (lf 3440927) (lf 15637749897)) (node (lf 97318524493969) (lf 118761685926038) (lf 3539291) (lf 97318524493969)))) (node (node (node (lf 2617434119) (lf 133602945179827) (lf 51133398278171) (lf 3285391)) (node (lf 30238650343447) (lf 846779546229620890) (lf 128108608413863) (lf 827422)) (node (lf 10805805208) (lf 15638143177) (lf 134706483601589) (lf 16644882534)) (node (lf 1053944579064430763) (lf 50033618214931) (lf 3162419) (lf 1053944579064430763))) (node (node (lf 1663131) (lf 12148170901) (lf 6241869909) (lf 3408255)) (node (lf 119307280507029) (lf 103916399665309) (lf 1925227) (lf 16644423726)) (node (lf 30239724216359) (lf 15772377291) (lf 3129438) (lf 30239724216359)) (node (lf 15906349229) (lf 6241820755) (lf 3473729) (lf 15906349229))) (node (node (lf 43433863667727) (lf 1396146124410372118) (lf 6376087639) (lf 126453501706256)) (node (lf 120409073885339) (lf 1876173) (lf 132507057873069) (lf 16107651130)) (node (lf 3825606697) (lf 15906480269) (lf 3383707) (lf 3825606697)) (node (lf 96768768688270) (lf 48934106587207) (lf 3539279) (lf 96768768688270))) (node (node (lf 1543675923) (lf 136901614297269) (lf 133056343867619) (lf 100066027552796)) (node (lf 10551960966121102983182) (lf 117661570236615) (lf 1666395641519816754) (lf 16107880534)) (node (lf 58827026571307) (lf 5436465225) (lf 3178789) (lf 58827026571307)) (node (lf 132503030800529) (lf 1777753) (lf 3490145) (lf 132503030800529)))) (node (node (node (lf 110511187435657) (lf 133053122248883) (lf 12765570287405265141786) (lf 3309941)) (node (lf 47830836371475) (lf 102816283967642) (lf 127558852591782) (lf 1966110)) (node (lf 352291) (lf 58829979639883) (lf 16712114361) (lf 2031856)) (node (lf 7315234859) (lf 102158438002440724053245970) (lf 3424567) (lf 7315234859))) (node (node (lf 11611021453) (lf 12685058197) (lf 761933) (lf 3539327)) (node (lf 7969822190145161560200) (lf 4094107697) (lf 1630362445917470762) (lf 117659958689846)) (node (lf 56628003266567) (lf 6241755211) (lf 3187075) (lf 56628003266567)) (node (lf 26941189349415) (lf 5973385237) (lf 3178821) (lf 26941189349415))) (node (node (lf 113811198713999) (lf 101167352135846) (lf 6376054815) (lf 10200793112)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 1080994218402152620) (lf 1966147)) (node (lf 11879653543) (lf 44535523106831) (lf 3522841) (lf 11879653543)) (node (lf 3288719405) (lf 12617996333166656897046) (lf 3408215) (lf 3288719405))) (node (node (lf 5570224147) (lf 136901614280857) (lf 893029) (lf 10469810204)) (node (lf 2214846493) (lf 5436416071) (lf 134706483585203) (lf 128657491050586)) (node (lf 10994736874783114616866) (lf 132505178595529) (lf 3309861) (lf 10994736874783114616866)) (node (lf 1080961228892078224) (lf 5973385241) (lf 3309923) (lf 1080961228892078224)))) (node (node (node (lf 1171597) (lf 4094074931) (lf 120960977617050) (lf 3219847)) (node (lf 84023517546404981246148614) (lf 4094124061) (lf 132506789404873) (lf 12482723875)) (node (lf 1417385) (lf 129206509478091) (lf 136904835801273) (lf 1417385)) (node (lf 7315365933) (lf 133605361361107) (lf 3211577) (lf 7315365933))) (node (node (lf 1171471) (lf 1499191) (lf 121510666338508) (lf 9663963152)) (node (lf 50031738724379) (lf 581699) (lf 1062978719843958954) (lf 126456051843126)) (node (lf 127005875314855) (lf 7315496973) (lf 3285391) (lf 127005875314855)) (node (lf 1360113478899417126) (lf 16443416787) (lf 3162439) (lf 1360113478899417126))) (node (node (lf 114910844559497) (lf 1515577) (lf 1585318752055590944) (lf 117657945423896)) (node (lf 121508719730829) (lf 47834057990151) (lf 16175177905) (lf 13825253454)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 3391773) (lf 12416589993)) (node (lf 3288670225) (lf 119311441748119) (lf 3359067) (lf 3288670225))) (node (node (lf 99516339658901) (lf 33539064422427) (lf 1941733) (lf 286750)) (node (lf 2214846481) (lf 7047159881) (lf 134156727763122) (lf 15436914790)) (node (lf 129204361732267) (lf 1080978823360118928) (lf 3162411) (lf 129204361732267)) (node (lf 63225878454323) (lf 119311441764505) (lf 3178857) (lf 63225878454323))))) (node (node (node (node (lf 1006706695) (lf 92487031301390908245950482) (lf 136903761928345) (lf 3457387)) (node (lf 1237015) (lf 103916399648939) (lf 1612345848116068390) (lf 13825064990)) (node (lf 270361) (lf 14564335817) (lf 13724904574675183108148) (lf 2031845)) (node (lf 129205167055019) (lf 63227757764691) (lf 3522863) (lf 129205167055019))) (node (node (lf 1400975) (lf 7852236853) (lf 6241869901) (lf 3539325)) (node (lf 1253401) (lf 4094009373) (lf 8855486620552901755048) (lf 2031651)) (node (lf 1876149) (lf 129207314800843) (lf 208914994790460) (lf 1876149)) (node (lf 12685025453) (lf 133055538446547) (lf 3350935) (lf 12685025453))) (node (node (lf 43433863553039) (lf 1396146674501828646) (lf 778327) (lf 117657408552976)) (node (lf 10404369013426366930962) (lf 1679561) (lf 7315742765) (lf 119859250413626)) (node (lf 126456052433063) (lf 15906513101) (lf 3482023) (lf 126456052433063)) (node (lf 96218744414351) (lf 14832803989) (lf 3359055) (lf 96218744414351))) (node (node (lf 7674638256168252850316) (lf 3825541145) (lf 106994141370980030466244642) (lf 16644243480)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 1990771) (lf 16644685902)) (node (lf 8560118009301034123400) (lf 113813011087502) (lf 3473695) (lf 8560118009301034123400)) (node (lf 132503030849705) (lf 972895731106496662) (lf 3318163) (lf 132503030849705)))) (node (node (node (lf 4764917767) (lf 133603213615283) (lf 12765570287955625001034) (lf 3482023)) (node (lf 47830836387863) (lf 103366643826858) (lf 127008828350631) (lf 1875998)) (node (lf 10805805200) (lf 15638012041) (lf 1103514964915290292) (lf 16108044394)) (node (lf 1417261) (lf 63227757748243) (lf 3277107) (lf 1417261))) (node (node (lf 1663147) (lf 16443154611) (lf 6241869901) (lf 3441023)) (node (lf 88520954929289) (lf 103916399599773) (lf 59930565173323) (lf 102266795671606)) (node (lf 56628003282983) (lf 1053962173398221003) (lf 2040049) (lf 56628003282983)) (node (lf 15906218125) (lf 7852433491) (lf 3506497) (lf 15906218125))) (node (node (lf 9961593105863934074886) (lf 101717107957911) (lf 6376087631) (lf 128652524994576)) (node (lf 14698373275) (lf 1876181) (lf 130307900154029) (lf 16644522042)) (node (lf 3288670217) (lf 8707854109071898132620) (lf 3244303) (lf 3288670217)) (node (lf 96768768655502) (lf 48934106587159) (lf 3293523) (lf 96768768655502))) (node (node (lf 1812111379) (lf 101717107875993) (lf 133056612303075) (lf 102265050841116)) (node (lf 10551960966121102950414) (lf 126457663258823) (lf 1666395641519685682) (lf 16644751446)) (node (lf 58827831877675) (lf 5436465169) (lf 3195173) (lf 58827831877675)) (node (lf 1080961229026328744) (lf 5973401685) (lf 3514795) (lf 1080961229026328744)))) (node (node (node (lf 109961364504713) (lf 133053390684339) (lf 121510733373595) (lf 3252619)) (node (lf 30238650327047) (lf 1548349) (lf 127008761233574) (lf 16241279006)) (node (lf 417827) (lf 12175328513094859710530) (lf 136905641238745) (lf 16644980850)) (node (lf 4094042157) (lf 102158438020455122562727954) (lf 3473719) (lf 4094042157))) (node (node (lf 13758603405) (lf 16443220149) (lf 761885) (lf 83572547584016)) (node (lf 1269787) (lf 175925887434784) (lf 1630361895557480490) (lf 119858981978166)) (node (lf 88859811120682653817520134) (lf 6241787981) (lf 3195139) (lf 88859811120682653817520134)) (node (lf 26941189349391) (lf 7852433429) (lf 3195205) (lf 26941189349391))) (node (node (lf 13892968591) (lf 101167352135830) (lf 6375989279) (lf 10200834072)) (node (lf 121508719730843) (lf 56630151028807) (lf 1067481769849749676) (lf 2031683)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 3244315) (lf 12416524455)) (node (lf 3288719401) (lf 12617996333166656798742) (lf 3424599) (lf 3288719401))) (node (node (lf 3422773267) (lf 136901614182553) (lf 958565) (lf 128653330300956)) (node (lf 2214846493) (lf 5973286983) (lf 133605898215603) (lf 16107913306)) (node (lf 10994736881380184383522) (lf 114912858284177) (lf 3326245) (lf 10994736881380184383522)) (node (lf 1466419) (lf 5973286937) (lf 3342691) (lf 1466419)))) (node (node (node (lf 1269901) (lf 4094107701) (lf 120960977551514) (lf 3375485)) (node (lf 118209782161559) (lf 499771) (lf 132506789404841) (lf 13825064995)) (node (lf 1482921) (lf 13893214411) (lf 1121530463204868280) (lf 1482921)) (node (lf 11879686315) (lf 133605361377491) (lf 3359035) (lf 11879686315))) (node (node (lf 17043571204103) (lf 31339772796967) (lf 121510666338460) (lf 100065222246416)) (node (lf 32437673615379) (lf 614467) (lf 129758144315562) (lf 128655075131446)) (node (lf 127005875364007) (lf 14027432139) (lf 3293443) (lf 127005875364007)) (node (lf 1360113478899417102) (lf 14295916693) (lf 3211591) (lf 1360113478899417102))) (node (node (lf 114910844690577) (lf 3825655861) (lf 1585318751787155488) (lf 119856968712216)) (node (lf 6936696433977169445004) (lf 56630151012359) (lf 132507057660081) (lf 126457662455886)) (node (lf 11879653513) (lf 114363102478534) (lf 3490077) (lf 11879653513)) (node (lf 11215841098488869093392) (lf 119311441649815) (lf 3391835) (lf 11215841098488869093392))) (node (node (lf 117108525703317) (lf 1414163272303001642) (lf 2007269) (lf 11677319198)) (node (lf 270367) (lf 14027399367) (lf 133605831098546) (lf 1966181)) (node (lf 12550774955) (lf 1080978823360086160) (lf 3244331) (lf 12550774955)) (node (lf 32439284424723) (lf 136903762043081) (lf 3211625) (lf 32439284424723))))) (node (node (node (node (lf 1543626759) (lf 92487031319405306755432466) (lf 1117012018828214424) (lf 3244397)) (node (lf 17044108140563) (lf 103916399648923) (lf 1612345298024710182) (lf 14362001438)) (node (lf 270353) (lf 15638077641) (lf 136905641320661) (lf 16108011622)) (node (lf 15772016811) (lf 63228026200147) (lf 3178801) (lf 15772016811))) (node (node (lf 1663119) (lf 12416622771) (lf 761947) (lf 3359103)) (node (lf 84628054252200188107210772) (lf 499757) (lf 9150634525732254580904) (lf 100067235512366)) (node (lf 125356406571176) (lf 14698537163) (lf 208914994659388) (lf 125356406571176)) (node (lf 15906250925) (lf 1744981) (lf 3375425) (lf 15906250925))) (node (node (lf 25840603750407) (lf 1396146674501828630) (lf 778319) (lf 119856431841296)) (node (lf 12550643867) (lf 1745097) (lf 13429720636300764741676) (lf 12483076154)) (node (lf 1384489) (lf 15906611405) (lf 3514795) (lf 1384489)) (node (lf 792729753094504590) (lf 16443416725) (lf 3457359) (lf 792729753094504590))) (node (node (lf 7674638256168252850312) (lf 11511025036863824265240) (lf 133606435250403) (lf 10469228572)) (node (lf 17044242358287) (lf 127008023060679) (lf 64329148424243) (lf 119861129461846)) (node (lf 1400875) (lf 1712209) (lf 3490079) (lf 1400875)) (node (lf 132503030849681) (lf 118761685827734) (lf 3375457) (lf 132503030849681)))) (node (node (node (lf 4765048839) (lf 133603213631667) (lf 12765570287955625000986) (lf 3391859)) (node (lf 47832447000599) (lf 103366643826842) (lf 127558852821190) (lf 15435874334)) (node (lf 10805772432) (lf 1663051) (lf 1117027413064843444) (lf 16644915306)) (node (lf 3288703019) (lf 63228026183699) (lf 3309875) (lf 3288703019))) (node (node (lf 909820593553129612) (lf 12685090997) (lf 6241869853) (lf 3473791)) (node (lf 119307817394327) (lf 103916332548268) (lf 59930564976683) (lf 12214362166)) (node (lf 30239724199943) (lf 1679437) (lf 2031856) (lf 30239724199943)) (node (lf 8707709976289488486540) (lf 6241853525) (lf 3522881) (lf 8707709976289488486540))) (node (node (lf 11745239183) (lf 101717107859607) (lf 6376087583) (lf 16107307024)) (node (lf 1286173) (lf 125358554317000) (lf 132507057627309) (lf 14630469699)) (node (lf 7046832169) (lf 1695823) (lf 3211543) (lf 7046832169)) (node (lf 96218677297294) (lf 48934106488855) (lf 3342675) (lf 96218677297294))) (node (node (lf 1812127763) (lf 136901614297257) (lf 827491) (lf 113260167282716)) (node (lf 10551960965571011592206) (lf 126458200129735) (lf 1666395090623021106) (lf 14630559834)) (node (lf 58827831894059) (lf 132505178595533) (lf 3227941) (lf 58827831894059)) (node (lf 1080961229026328720) (lf 5973401673) (lf 3539297) (lf 1080961229026328720)))) (node (node (node (lf 109962438246537) (lf 1482805) (lf 120960977617098) (lf 3449251)) (node (lf 47830836371463) (lf 4094124085) (lf 1908841) (lf 2031646)) (node (lf 811043) (lf 12175328519691929477186) (lf 16712016089) (lf 811043)) (node (lf 3288702989) (lf 120410953392339) (lf 3506487) (lf 3288702989))) (node (node (lf 95118293082253) (lf 16443154581) (lf 121510733455517) (lf 85771570872336)) (node (lf 32437673631771) (lf 175925887369248) (lf 129758144512202) (lf 12214640694)) (node (lf 100617059377319) (lf 7315529805) (lf 3227907) (lf 100617059377319)) (node (lf 26941189316623) (lf 14564368595) (lf 3293509) (lf 26941189316623))) (node (node (lf 113261375783055) (lf 101167352037526) (lf 1585318752055656528) (lf 100065759117336)) (node (lf 121508719763613) (lf 56630687899719) (lf 1080994217999302828) (lf 117661569302606)) (node (lf 11342766217) (lf 12322848423588720623630) (lf 3293467) (lf 11342766217)) (node (lf 3288719377) (lf 12617996332616565440534) (lf 3490135) (lf 3288719377))) (node (node (lf 5570256915) (lf 1531963) (lf 1876195) (lf 16107405340)) (node (lf 2214846489) (lf 7047028807) (lf 134156727894226) (lf 16644784218)) (node (lf 102816082665643) (lf 132505178595473) (lf 3162407) (lf 102816082665643)) (node (lf 32439284441139) (lf 12691760790363645214744) (lf 3424615) (lf 32439284441139)))) (node (node (node (lf 1400973) (lf 3825639445) (lf 120410617757850) (lf 3391869)) (node (lf 12215058583) (lf 4094124077) (lf 136904835915977) (lf 14630469667)) (node (lf 1876137) (lf 129207314784459) (lf 7852630109) (lf 1876137)) (node (lf 12684992683) (lf 119861130461395) (lf 3391803) (lf 12684992683))) (node (node (lf 43431850270727) (lf 31339772796951) (lf 121510666272924) (lf 102264245534736)) (node (lf 50029859659795) (lf 680003) (lf 129207784521898) (lf 16107618358)) (node (lf 100067236446375) (lf 14832738507) (lf 3326211) (lf 100067236446375)) (node (lf 1360113478899384334) (lf 14832836821) (lf 3342663) (lf 1360113478899384334))) (node (node (lf 6493974569610265067656) (lf 3825655849) (lf 1859683) (lf 10201374744)) (node (lf 8117288054694580748428) (lf 98530627489893313900199942) (lf 132506789224625) (lf 128656685744206)) (node (lf 15637815465) (lf 936862535504150670) (lf 3359007) (lf 15637815465)) (node (lf 97318524526737) (lf 118211661586583) (lf 3473755) (lf 97318524526737))) (node (node (lf 117110136316053) (lf 1414163272303001626) (lf 1892455) (lf 12214255646)) (node (lf 2214830097) (lf 14564270279) (lf 2007157) (lf 1966309)) (node (lf 129205167038635) (lf 1080978823225868432) (lf 3309867) (lf 129205167038635)) (node (lf 63225878470707) (lf 119311441666201) (lf 3342697) (lf 63225878470707))))) (node (node (node (node (lf 4764852231) (lf 102816619602099) (lf 1794139) (lf 3309933)) (node (lf 17044108140551) (lf 102816351084699) (lf 128108608643271) (lf 14630469662)) (node (lf 88521223381137) (lf 14027399305) (lf 136905641320629) (lf 133056342933606)) (node (lf 15772115115) (lf 63228026216531) (lf 3211569) (lf 15772115115))) (node (node (lf 1400987) (lf 12685058227) (lf 6241869853) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 499741) (lf 9150666052578913616040) (lf 16107552814)) (node (lf 1368103) (lf 15772278987) (lf 208914457788476) (lf 1368103)) (node (lf 12684992653) (lf 5973385299) (lf 3408193) (lf 12684992653))) (node (node (lf 43432789794823) (lf 1396146674501730326) (lf 778271) (lf 9664503824)) (node (lf 14698127515) (lf 1745101) (lf 132507057873101) (lf 128655343566906)) (node (lf 3825541159) (lf 14832738445) (lf 3547567) (lf 3825541159)) (node (lf 96768768688294) (lf 1761367) (lf 3490127) (lf 96768768688294))) (node (node (lf 7674638256168252833928) (lf 101717107974297) (lf 128658297356515) (lf 10469269532)) (node (lf 10551960966121102983190) (lf 127008023109831) (lf 1666395641519816786) (lf 14362124374)) (node (lf 32438747504683) (lf 5436465229) (lf 3522847) (lf 32438747504683)) (node (lf 132503030833297) (lf 118211594469526) (lf 3408225) (lf 132503030833297)))) (node (node (node (lf 92919001391241) (lf 102266796671155) (lf 12765570287955624935450) (lf 3424627)) (node (lf 30238650327059) (lf 103366643761306) (lf 127558852821158) (lf 15704342558)) (node (lf 319523) (lf 50033081294923) (lf 16712114393) (lf 16242311282)) (node (lf 4094009387) (lf 102157552558725185994768402) (lf 3408183) (lf 4094009387))) (node (node (lf 10537279629) (lf 16443187381) (lf 761941) (lf 3506559)) (node (lf 7969822190145161576584) (lf 103915929829532) (lf 1630362445917470794) (lf 113261912113206)) (node (lf 56628540203047) (lf 5436448843) (lf 3162371) (lf 56628540203047)) (node (lf 1433647) (lf 7852466261) (lf 3547567) (lf 1433647))) (node (node (lf 13892722831) (lf 100617327796375) (lf 6376054863) (lf 16644177936)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 1080994218402152652) (lf 15704342595)) (node (lf 7046897705) (lf 44535523139599) (lf 3277079) (lf 7046897705)) (node (lf 1450033) (lf 12617996333166656897094) (lf 3359063) (lf 1450033))) (node (node (lf 3422740499) (lf 136901614297241) (lf 860261) (lf 119857237147676)) (node (lf 1318945) (lf 1646665) (lf 134706483716275) (lf 126458467762266)) (node (lf 10994520702001000833058) (lf 114912858316945) (lf 3260709) (lf 10994520702001000833058)) (node (lf 1080961229026295952) (lf 5973401625) (lf 3162467) (lf 1080961229026295952)))) (node (node (node (lf 109962438312073) (lf 3825639475) (lf 990912328639266970) (lf 3187075)) (node (lf 47832447049751) (lf 4094124077) (lf 1621353596925313064) (lf 12214255651)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 16712016057) (lf 10773348927599370633250)) (node (lf 7315267629) (lf 133605092925651) (lf 3522871) (lf 7315267629))) (node (node (lf 112710479126669) (lf 9002857885867424759956) (lf 121510733389981) (lf 9663922192)) (node (lf 50029859676187) (lf 175925618933792) (lf 129758144512170) (lf 15369420854)) (node (lf 127005338443943) (lf 5436448781) (lf 3260675) (lf 127005338443943)) (node (lf 25841409253391) (lf 14832804051) (lf 3342661) (lf 25841409253391))) (node (node (lf 1187857) (lf 100617260679318) (lf 1585318752055656480) (lf 113259898847256)) (node (lf 121508719730837) (lf 56630687948871) (lf 16175177937) (lf 119860592590926)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 3326235) (lf 15637749927)) (node (lf 3288702993) (lf 119311441748167) (lf 3211609) (lf 3288702993))) (node (node (lf 5570453523) (lf 33539064487963) (lf 1908965) (lf 16644276252)) (node (lf 2214846481) (lf 5973352521) (lf 134156727894194) (lf 15435874405)) (node (lf 11745468587) (lf 1080978823360118984) (lf 3211559) (lf 11745468587)) (node (lf 63225610018867) (lf 136903762043093) (lf 3457383) (lf 63225610018867)))) (node (node (node (lf 1663117) (lf 7852204085) (lf 1810525) (lf 3416479)) (node (lf 14362542231) (lf 4094124061) (lf 136904835915945) (lf 15435874339)) (node (lf 1482925) (lf 14698520779) (lf 7852630077) (lf 1482925)) (node (lf 11611234445) (lf 133055269994707) (lf 3506491) (lf 11611234445))) (node (node (lf 25840603766799) (lf 31339772698647) (lf 121510263619740) (lf 9664225296)) (node (lf 50031738740763) (lf 811075) (lf 1941613) (lf 16644489270)) (node (lf 126455515512999) (lf 15906480331) (lf 3350935) (lf 126455515512999)) (node (lf 1360112928808026126) (lf 16443449557) (lf 3162443) (lf 1360112928808026126))) (node (node (lf 7674566190327676371080) (lf 3825655833) (lf 63229100089443) (lf 126454038577176)) (node (lf 8117414157133615939732) (lf 98531217785703672605851654) (lf 16174948529) (lf 16107814990)) (node (lf 15637881001) (lf 114363102478478) (lf 3408159) (lf 15637881001)) (node (lf 132503030849709) (lf 118761685926086) (lf 3490139) (lf 132503030849709))) (node (node (lf 116560313385109) (lf 1414163272302936090) (lf 1612345848116297798) (lf 12482723870)) (node (lf 270365) (lf 15638012103) (lf 7852679253) (lf 16241279077)) (node (lf 15772000427) (lf 1728595) (lf 3359023) (lf 15772000427)) (node (lf 63225610002451) (lf 136903762043033) (lf 3359083) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3238ac39b07bd 0xbec1af47178606 0x189c2ae471986c6 0x169238ec5a50e37) (w 0x1c7415a471f8c4e 0x1c8e05f80e68e43 0x1a54365844101f6 0xdbc1af47258dea)) (q (w 0x16b62a385ac8e4f 0x159415b85450b55 0x1cae232848c8e53 0x15fa1fec3fd0599) (w 0x1c6c2f2472d8c4e 0x1cc631785288e5f 0x1cd62b287338a8a 0x1894294473781d6))) (q (q (w 0x189c31247398a92 0x1cf6294873b8bca 0x189c2cd473f88b6 0x16d42f185708b37) (w 0x1d0e1608741822e 0x12142fbc5430bed 0x1d1e0a982528e8b 0x10522bfc71f0afd)) (q (w 0x96412947498646 0x1d360ab84a68e97 0x1c5a3a7c39b0829 0x1d4e1b087518676) (w 0xdbe1b783730599 0xbb23aac31b0599 0x159a3abc3630e32 0x60c0e645678a8e)))) (q (q (q (w 0x1d6e09781b88eb3 0x19d23aec20d0515 0x18c23afc6f3084e 0x158a3b0c5290a8e) (w 0x19d23b1c5810c16 0x20c12947658532 0x18ae31585288ecf 0x3ec3b4c0bf01d1)) (q (w 0x1d4e3a983628ed7 0x19fc3b6c16d0375 0xb9c324476f8cf6 0xb9c37746438c86) (w 0x185c2c447718dca 0x80e08b82030ad2 0xf92117c22f0a19 0x3a22c4c2fb0606))) (q (q (w 0x89410747738ec6 0x1dde2cd85a48eeb 0x123a3a8c3b50ea1 0x1c7407547798276) (w 0x187c2f3477b856a 0x152430d477d8c3a 0x1dfe2f585e88a93 0x182c2e247818b56)) (q (w 0x171e2f585c68f07 0x15722a0c5410b21 0x1cbc22c45498a92 0x187430f85a68abb) (w 0x1cbe22486868b23 0x17943c2c6270bb1 0x1e262a2859e8f0f 0x157c3c5c61f0b39))))) (q (q (q (q (w 0x1e263c485de8f1b 0xd6a3c7c7850c35 0x1d842cb479185ce 0xff61fc83fc8ec3) (w 0x6f42a1c5430b01 0x114436a45a98b52 0x113c34247938d06 0x9f23c9c79308a6)) (q (w 0x15142ca479583e6 0x1e5e2b282470b2b 0x15842e9c6150ba5 0x173e31385ce8f33) (w 0x16562b285950491 0x14a42c0860b0c59 0x160a3cdc1bd0b03 0x5dc0e445838a8e))) (q (q (w 0x1e7e09d82568f3b 0x18722e7c5cf0bc9 0x15142b247a18c3e 0x166430c856a8a8b) (w 0x14e42c54565822e 0xb0229cc56f040a 0x14fc2b9456f8b62 0x8743a0453f822e)) (q (w 0x840e6421d8582 0x162e192841a8ae7 0xa2a2ccc47b09ed 0x1e8e1468741804e) (w 0x12da3c0c7810569 0x16a415a47a588ca 0x170e31385c28b53 0x1ea61ab87a78bca)))) (q (q (q (w 0x17443d5c61f0bb5 0x1eb63c185628ba3 0x8c41e180d70101 0xd84012835a8463) (w 0x1cbe39786848f5f 0x1cbc228844d0dc9 0x1ec609d81cc8e5f 0xd7c17687b38056)) (q (w 0x1bba3dac05306c2 0x1892383c707070e 0x189629482b50e3e 0x1ca407547b7854e) (w 0x1c042b282648e53 0x11d423d84f484cb 0x14c0c081c88acb 0x6f43b180ea8f73))) (q (q (w 0xdb426684e08f77 0x18be2f5862e899b 0x1ef601484bb08d5 0x1efe0ce81a90975) (w 0x1f0623c834309a9 0x1f0e16282c706f9 0x9fa2ffc6270bfd 0xada313c29f02da)) (q (w 0x185430747c583aa 0x74011805c8c1f 0x1f261b283608f8f 0xa32269c47909a5) (w 0x9f23e5c225045a 0x14ba3e6c2b30eee 0x42b487cf8c2e 0x1f4e0b487d1822e)))))) (q (q (q (q (q (w 0x6fa306c61f0c19 0x15fc15a47d582da 0x14bc000457f8376 0xedc21f452f8a62) (w 0x1f5e12f86628a63 0x1aa23bbc77704fd 0xb323ecc6cb02da 0x151c2d047db86e2)) (q (w 0x168609784848a8f 0x12f2234c47508d1 0xd8a3eec0270052 0x9425e47df8646) (w 0x182c30147e18046 0x6740d181c88c07 0x1f960a881c88fc7 0x18023f3c1fd04f9))) (q (q (w 0x151c13d46018c3e 0x16fe30b85be8fd3 0x19323f5c3230839 0x1fbe35387ed83aa) (w 0xf9c1f082fd05d5 0x1fce1cd841c8fe3 0x4fa2fac6150be9 0xb9c1b146158e8e)) (q (w 0x1fd6010835e8e8f 0xd6a3fbc3bd0599 0xcf420c47f985c2 0x1ff608f81f08ff7) (w 0x95a3a8c75107c9 0x4640f647ff83e6 0x150c0dd41ed83de 0x20060a9813e83df)))) (q (q (q (w 0x16c230ac61504ad 0x16c616080010f9e 0x7d60fa81fb0fa1 0xa423e7c20d04ad) (w 0x11d42334803841a 0x201617e82e888cf 0x10ee21d82c70879 0xf8221ec02906c5)) (q (w 0xf0427a48078736 0x202e1cc84191013 0x18ea406c32306b5 0x2046352880f807e) (w 0x18229cc539022d 0x1072409c341068e 0x83427d47fb8ff6 0x205e2458468902b))) (q (q (w 0x115a40cc61f0abd 0x1eac314481b8e7a 0x207e294840b103b 0x1242410c441084a) (w 0x13d2411c30505f6 0x1e3413f482588ca 0x106401484148f1b 0x20a615382b2904f)) (q (w 0x116a415c301002d 0x176a416c3d30b9e 0x103c39185db9032 0xe042d84819817e) (w 0x18b429443818712 0x103a305c60b0713 0x177a316c311016e 0x2d407347338e66))))) (q (q (q (q (w 0x20c617383e6905f 0x732419c425081d 0xa43fa47e58fca 0x18a631485288feb) (w 0x20d6206878708ad 0x91241bc20d09ed 0x182c2e242458ec2 0x182e39a80e68b8b)) (q (w 0x200a3b0c0410e6d 0x126c2474839830e 0x109440d483b8272 0x20fe30f8628907b) (w 0x18bc2ea461d8c3a 0x21061e9862f8a52 0x206a39ac7350e45 0x16dc16048438866))) (q (q (w 0x16462c885268b6f 0xd7c2f2836508b1 0x1a9e29586a6908b 0x21022eac5eb0ba9) (w 0x151c3184841812e 0x165a423c5290502 0x40c40d45978b5e 0x17ac31085269093)) (q (w 0x165c12445e98bd2 0x212e17583de8c43 0x39a426c13f04a1 0x4e4247484f812e) (w 0x82427b4851893e 0xba424648538a0e 0x12343a6849290ab 0x167641f859c8e9b)))) (q (q (q (w 0x8cc146483f84fe 0x2166011835e90af 0xa0242dc327097a 0xb3c1f14281817e) (w 0x21760ab84a287c7 0x217e283820909f1 0x11561e985cf08a9 0x10522dac5b50581)) (q (w 0x113429445cf863a 0x13ec115850c90c3 0x216425d486389ea 0xd543d3845890cb) (w 0x1cf422c48678082 0x1ea63d4845a8e7b 0x10722efc5eb0bbd 0x1c7c2ec48698196))) (q (q (w 0x16762ce827c8bb3 0x116238fc02b0969 0x1cee21288610e76 0x1032430c41f0e79) (w 0x1c7a40ec529103a 0xf7a38fc7a508ca 0x104074486b85ce 0x142e23d850a90db)) (q (w 0x1432117c47b045d 0x11dc251450d88f6 0x129e23b84a68947 0x133a26ac47909a9) (w 0x11e426844cf88f2 0x129623b84a489a3 0xc520b8c11102e1 0xaec18943158576))))))) (q (q (q (q (q (q (w 0x5ce08881728627 0x140a237c46f092d 0x44c102449788e6 0x131623884c4840b) (w 0xe3a1c9c2bd0725 0xaf41c8438f857a 0x5be088816e8723 0xb7a099c10f0265)) (q (w 0xae416e42df8572 0x118608a846085bb 0x1c8a231c11508c5 0x11044194503889a) (w 0x1dae223876a8e47 0x992101c1130405 0x4443e942658d46 0x20b6221882c8fa7))) (q (q (w 0xe02419c4411079 0x110c22a4381857a 0x115622088348887 0x239dc4470e75) (w 0x14f4000453b8a76 0x14ce29980008a7b 0x229ac5350001 0x15a408b40018a6e)) (q (w 0x15a62b581168a6f 0x45a2b5c56d022d 0x16cc16041178ae2 0x14a631885288583) (w 0x156a2acc61f0ab1 0x16bc2a8455b8bd6 0x15b630b85ee8aa3 0x15d22b8c6170b71)))) (q (q (q (w 0x185c2bc45758c2e 0x14ce30c85328af3 0xb022b4c6190ad1 0x184c29a42c18c32) (w 0x15ae309856a8a6b 0x1552000c6090001 0x178c2e545558bc6 0x14ee2f1853a8b5f)) (q (w 0x155a2d9c5e30b69 0x168c29e45578b46 0x118615f84608a7b 0x1182231c2bf08c5) (w 0x11b4231446188da 0x11ae23a846a88c7 0x20622d1c451109d 0x9c3de45b5889a))) (q (q (w 0x172e22888408b73 0x10441ea80e506b1 0xe243d585d30f06 0x1dd22f1c6290c56) (w 0xa6415945eb8496 0x182617b87428bdf 0x1632309c7390b49 0xedc404458d8a76)) (q (w 0x13dc1dc84fa8c2f 0x254048853c8c33 0xa9429f461f81d6 0x149c3c7840e8c63) (w 0x1dd614f842d0172 0xada316c42d0c59 0x17141aa478f8c26 0x1ef629e85cc8b8b))))) (q (q (q (q (w 0x1d2a404c37f09f1 0xdfc20c474b83e6 0x149240cc3d10166 0x184c159461d8c3a) (w 0x20f63c18358906b 0x210601282ed06c1 0x1892272c4e50a49 0x68426a484f8526)) (q (w 0x21c625a886f897a 0x1d9a439c08307c9 0x16cc303476783e6 0x10620ccc199098a) (w 0x7cc27446078052 0x14f42de82de90eb 0x21e6059841a90ef 0xdfc1f0487b861a))) (q (q (w 0x21fe14d862490fb 0xaca40fc311103d 0xe841ef48818206 0x131630284c49107) (w 0x181617284990919 0x1812442c2e50919 0xa9408b488788ca 0x222e23288629113)) (q (w 0xd4a446c4650969 0x12d2447c3330662 0x106a448c4c7063a 0xf92449c329018e) (w 0x1df422b4895859e 0x31c3f9477d8a4a 0x32c194841a912f 0x226e00781629133)))) (q (q (q (w 0x227624982ff091d 0x84244fc2330a19 0x846148828f044e 0xada2aec55d01cd) (w 0x31414748a18b4a 0xf3a452c1871147 0xb9444148a785ae 0x20c43e48a9858a)) (q (w 0x22ae106825090fb 0xb32040c0810161 0x5c2456c437086a 0x11620b8c56b0af6) (w 0x17a6219829f0bd2 0x84a457c13d091d 0x22c612b8255044a 0x22ce17283fb07c9))) (q (q (w 0x22d61c5809107a9 0x22de1fd83f70599 0xb32442c49d1109 0x1c5a45cc4030802) (w 0xaca38bc3bd0682 0x122412a48bb8536 0xa6c15a48bd87ca 0x18ac30784e6917f)) (q (w 0x230e119850a9183 0x229a462c30d0821 0xb32317c62f070e 0x107c43c48a78682) (w 0x231e106828c90f3 0x2326283820b09f1 0x13d2353c6a70d51 0x83442648cb873a)))))) (q (q (q (q (q (w 0x128e0ae84a2919b 0x1d22467c2e70919 0x15a42c348d1876a 0x13c1b1458783b6) (w 0x15bc2df831291a7 0x16fe01283608627 0x235e17388d58f22 0x13a246cc8ad0835)) (q (w 0xb7a46dc50103ee 0x23761e883cf0016 0x1e42468c3bd11a1 0xdfc1f348df864a) (w 0x238e04b80ea91c3 0x146a472c2170405 0xc341af48e787b2 0x16cc308849691d3))) (q (q (w 0x184619e87f6892f 0x88e11183af092d 0x13d2475c32706bd 0x23b61cb85058a0a) (w 0x88e29382230a41 0x1f6a393c3190e4d 0xdc43fc47db86da 0x235c1cb87da86e3)) (q (w 0xb843d747f990d6 0x23c6113820e91df 0xe82479c1650965 0xc243a648f5876a) (w 0xa6413f48f7891a 0x23ee0a8813c91f3 0xf4247ec3430599 0xe1c1e748ff870e)))) (q (q (q (w 0x102c2e883d49203 0x1e263c4827e8ba3 0x91a481c2e10e29 0x13640e449058b2e) (w 0x60414749078976 0xcdc1d8821c9213 0x3440678149032a 0x87607d867c832b)) (q (w 0xf9c1f482cf0f51 0xa421d8c44507c2 0x119425e44458306 0x242e14f85268f53) (w 0x14f22c8c591117d 0x87c292490d8176 0x14da487c2a10566 0x22fa488c1d103a6))) (q (q (w 0x14ea3bbc29b0eee 0x9841594913817a 0x74c08b4915852a 0x89c148491783a2) (w 0x70447d4919851e 0xefc1da84f48383 0x246e0c1828e91f7 0x23ea26dc4db0391)) (q (w 0x77c0e448fb88ca 0x247e0298362923b 0x24863f281410399 0x102a40bc4e3102d) (w 0x5023c3c4570f0e 0x1194437492382ae 0x141c27b486f911a 0x4dc0e349258416))))) (q (q (q (q (w 0x2dc22680e8924f 0x24ae14982b49253 0x24b616683bd0831 0x105a497c1270379) (w 0xd6c1b187170042 0x14ac34a4931864a 0x24be2c1892e9267 0x216a49ac9330d21)) (q (w 0xd043fa49378686 0x24ae0e7892a9273 0x24d249dc5830375 0x89c157493d888e) (w 0x229a4a0c1a3127f 0x229e20e841b076e 0x8ac107494385f6 0xd824a2c4fb09ea))) (q (q (w 0x130c29147518ea2 0x25261cd84fa928f 0xe6c27a822b09f5 0x63e0c787d09297) (w 0xe6c4a5820f09f5 0x253e0c08210929b 0xf843fd82fd1259 0x4ec12a492d87ce)) (q (w 0x124c0ab813c92a3 0x3f415a4953891a 0xd1426a40fd8532 0x255e173849292ab) (w 0x250e1b1894306bd 0x254a4acc2e50599 0x84c129495b85ce 0x22c409f811b02a6)))) (q (q (q (w 0x4c409587d0827f 0x4c625f84ba8257 0xdf24aec5790a6d 0x1834275495f8682) (w 0x258e2c181b892c3 0x11d423b88cf0df1 0x1d1c3a888308df3 0xf5c3a9475185ce)) (q (w 0x11b43e843d7876a 0xb9c24842bf857e 0x259e0d484d492cb 0x15fa4b4c2e507c9) (w 0x1624477496b8526 0x23be0ea88be8b13 0x21a41cf83b70835 0x23a61b288e892db))) (q (q (w 0x1ffa4b7c3b7073d 0xbfc17647ff824e 0x12dc19f84bc92e3 0x10c024863692e7) (w 0x1a0c01f864092eb 0x20cc36b464192ea 0x25de16b835692eb 0x1cda4bcc581037d)) (q (w 0x25c1e8497b8092 0x1a4405a867492fb 0x132425b497f8d92 0x12dc4b3828e9303) (w 0x1fa4294496792e6 0x15f24c1c29b0fd3 0x7220b7c16f0a76 0x261e14789858042)))))))) (q (q (q (q (q (q (q (w 0x8ba4c4c68b0249 0x123a117c4f70c32 0x54c0e3498b88ca 0xedc1ce498d82b2) (w 0x5d43f1828e931f 0x264e1b586de9323 0x17724cac4270cd5 0x177620582cf107a)) (q (w 0x20f621284330cdd 0x1fca4cbc45f0d71 0x60c25e4999804a 0x202627e88089337) (w 0x7224cec09d07c1 0xdea4cfc181009a 0x1ce21bcc3790586 0xc442e2437b927a))) (q (q (w 0xe40e445c58896 0x268e188840e9343 0x129a4d2c2eb1105 0x57e28c815f0612) (w 0xc2618482fd0e55 0x24da28cc139041d 0x24de193888d08ca 0x38a4d3c49f091d)) (q (w 0x9ec4d4c6650526 0x18a4423878b0172 0x61c013801d0cfe 0x1cbc19384bd02ca) (w 0x185c1cc83bb0d0e 0x2e6232861903e6 0x262424d8519091d 0x12f443781a1030e)))) (q (q (q (w 0xc9c4d5c465111a 0x186405c84f50a12 0xb9c1718937059a 0xe7205cc4650d16) (w 0xb1417288630652 0x26a2171c4650d16 0x186c2908523085a 0x13d427e83c50e72)) (q (w 0x7c01482e9072e 0x185c19486870896 0x25cc25f82e3059a 0x1194345802b096e) (w 0x26aa171c0b90d06 0x18641cb84f50a12 0x1a4249bc465058e 0xba449b82cd098e))) (q (q (w 0xb8c44680b90d16 0x19040e78060926f 0x19ec2c081bf0372 0x5943f08185003a) (w 0xc0417d82e3097a 0x49c17280b90f26 0x2e62328937113a 0x2e605c852b0d21)) (q (w 0xb8e26384990599 0xb8c25382c310dd 0x82427b86190a0e 0x5fc44689531312) (w 0x55c345802b030a 0x2e439584650926 0x7c01480e28b03 0x1a1c39787750cca))))) (q (q (q (q (w 0x13d433f83970732 0x142410582270452 0xb8c4c486170c32 0x55c34586911302) (w 0xc3405c872b0926 0x160425b84bf097a 0xc8c1af40b988ca 0x40c12f878e85c7)) (q (w 0x117c3a283888b03 0x17461c385d08cf7 0x198a397c305094d 0xdfc27d474587de) (w 0x1d163a286ea8eeb 0x1e3e32b83ef0da9 0x9423c9c023038d 0x1e4c0e5486f8426))) (q (q (w 0x24de05c86928f27 0x26a60ae81570395 0x26ae20f84191079 0x18da4d6c3010029) (w 0x1aba4d7c0fb020a 0xf0446149b18092 0x217623b885c9187 0x23fa4bec45112f9)) (q (w 0x5e448e48ff8892 0x16e623a85b882f3 0x18b2436c45310d9 0x11343b4462d8896) (w 0x22d622888b48ed3 0x1cc2471c45111c5 0x45415f491d888e 0x15962b28862857f)))) (q (q (q (w 0xc4a24bc473092d 0x112c31742bb8576 0x5be088816e8627 0x187a095c10f0255) (w 0x114c2f1445188a2 0x187e22489008bc7 0x1742317c44b103d 0x152c02544498892)) (q (w 0x143427b404b8a6a 0x107c20c450d8c32 0x174622f84808a97 0xf9240fc4891245) (w 0x9c4c2486385d6 0x123c44e84a69203 0x26ce27984689247 0x26d625b897309a9))) (q (q (w 0x1d5a4dbc7030249 0x13cc20e49b9864e 0xc4425949bb88d6 0x134e19f84d2937b) (w 0x94a185c30b002d 0x83411749bf8136 0x270e1c384e69383 0x4924e2c4750249)) (q (w 0xee428549c7840e 0x272e014828e9393 0x14f227ac39b09e9 0xca443449cd810e) (w 0x271c155828e939f 0x274e0f281c893a3 0x1fda4e8c9d10521 0x1fde1f083e705fa)))))) (q (q (q (q (q (w 0x142e10682070a15 0xa2c14880210fc5 0x26d40d284b693ab 0x276609d825093af) (w 0x14922a5c37f0a95 0x186c404c40d1012 0x276e39887390bbe 0x1a3a275c54b09d5)) (q (w 0x271205cc6930172 0x20da349c26904da 0xac3f9485790ae 0x2d433749dd804e) (w 0x2786074876913bf 0x19624efc0bf13bd 0x1aea32cc0970112 0x19aa4f1c6ab02da))) (q (q (w 0x22c35849e5816e 0x197a32cc6590caa 0x14a232fc12f0112 0x4bc38446b192c6) (w 0xe6c49649638d7e 0xbec1818714925b 0x27a60ea82b493cf 0x27ae16b804906b1)) (q (w 0xa424f6c097048d 0x32c0c384bd1366 0x144441b49b390d2 0x13644eb49c19382) (w 0xd2426a44d9896e 0x9c4134809c8693 0x27be02487ba93af 0x37c06d80370871)))) (q (q (q (w 0x17c0ad81ea93e3 0x83427c415b80c6 0x1e263c4840e83d7 0x3a24f9c41f01c1) (w 0x16ca4fac0bf007e 0xa8431849f7885e 0x13640d489868c63 0x261e0c184b7136a)) (q (w 0x27e6218842f0b6d 0x6e24fdc3290979 0x10c44fb49fd82e6 0x184e49e861293ef) (w 0x21ba4ffc13b0f25 0x6044ea4a0189c6 0x280e01c836093ab 0x722502c04f11d5))) (q (q (w 0x1343ce4a07830a 0x282630184b08f3b 0x26ca505c0530391 0x3242c549b38652) (w 0x1ba429586ea8b17 0x13c192835e941b 0x269e09b89a6941f 0x20d2262c56b0989)) (q (w 0x12ea2b5c44701f6 0x12ea508c4c70632 0xe72509c4c7063a 0x1cf250ac4fb0c32) (w 0x1eac4044a1786d6 0x49c0e248098f42 0x2866049852e838b 0x1a400282f70b61))))) (q (q (q (q (w 0x116429283370766 0x33c07480e708ae 0x15143bf861b01a2 0x9f42cf859b0ab6) (w 0x111c14f80b50866 0x33e0fe859c80d3 0xcde38c895f06bd 0x120424282f508dd)) (q (w 0x166e05d852e8767 0x23c50c459f8a6e 0x1fa60b687e892bf 0x6e250cc0450a75) (w 0x1964342416782ce 0x1a163b181ba8373 0x286e21280bf1011 0x12f43f080271285))) (q (q (w 0x2fc3ca8a1a943b 0xb042eb83f48f2b 0x66c0d284ba8583 0x9ec03988e487eb) (w 0xd403145d784fe 0x286e22f84ec91cb 0x3a439b80090b35 0x1cc42a28049037e)) (q (w 0xeca50fc3890a86 0x288e29f8a218bfa 0x2896113822d04a1 0x245a513c0490ed1) (w 0x4d44374a299432 0x8162c6820490df 0x228a2c6c4250de9 0x3144e84a2b8302)))) (q (q (q (w 0x11641b586e2945b 0x14d42a980c2945f 0x16cc19a85269463 0x17322d9c25b122e) (w 0x1d41c980c30aae 0x28ce2a2891c8aaf 0x81251ac1cb0d4d 0x14a2039c11300e6)) (q (w 0x14c3f242059276 0x28de00e80e29277 0x12ea51cc03f0ef5 0x96c29b44cb8996) (w 0x132e0be84ca9477 0x18d251cc1d51471 0x28bc3274a3d807e 0x28fe2198676945f))) (q (q (w 0x264c3264a41945e 0x291624f84909487 0x142a523c0451225 0x16943e24a498782) (w 0x109430e4a4b8e72 0x5d40ee81c88c3b 0x26c64d8867c949b 0x28c2527c7d70d7d)) (q (w 0x2343284a518d3a 0x2602046c3c70cb2 0x1240754a5382fa 0x177c1e5840c94ab) (w 0x1e6e097879a8797 0xe9c19780450b61 0x10342078929071a 0x206c3d582f70ace))))))) (q (q (q (q (q (q (w 0x109c314873d0a52 0x7a40924427816e 0x9643e2492983ce 0x19dc21387128f8b) (w 0x109e36987010d46 0x206c39883cb0c15 0x175420483d08797 0x1026398881b0c16)) (q (w 0x10e0ea80430afd 0x19d252bc4250c89 0x2dc3794a59854e 0xdac39d4a5b8cea) (w 0x1b3431786ce8e77 0x24bc12a46cf857a 0x297605f83ca925f 0x1cdc2948083125d))) (q (q (w 0x297e0f9859c925f 0x20fc2a281b30ed1 0x2fc14d873110fe 0x3a413c820494c3) (w 0x16943e242059466 0x9523e2c739125e 0x6ea497c12704b2 0x24bc15b4a3384f2)) (q (w 0x25c359492f837a 0x2f42d846e58dca 0x149419a819894c7 0x79c47241998a42) (w 0x1eac197840e91cb 0x299621186290e7a 0x6b2533c36500cd 0x2fc3554a698526)))) (q (q (q (w 0x1f1601f87c494d7 0x29b637a842514b9 0x8123ecc7d90e19 0x153404c420581f6) (w 0x44408781be8a9b 0x99c10489be94df 0x3a413c8a1e94e3 0x247410285451222)) (q (w 0x81614a804901f6 0x17a13cc1d50f89 0x13240d647c5805e 0x123a01ac03502fa) (w 0x154c060491d82a6 0x18d2060c0750a6a 0x1212082c0ff020a 0xb5c242455388ba))) (q (q (w 0xaac1548988943f 0xfb41b4873e94e7 0x1bec368874294eb 0x443e247438d42) (w 0x29de21286f08f8b 0x29e615681a701b9 0xa021c1c3830b61 0x66c092428182da)) (q (w 0x29f609785d094f7 0x189a53fc13d1245 0x1b2c33b8695016a 0x1b240b6870a9503) (w 0x2ae05581629507 0x2a1607d81030ca1 0x10261f7808b0811 0x18f2543c6fd0249))))) (q (q (q (q (w 0x10cc33a4a89807e 0x28be2128a2e9517 0x40607c81010ca1 0x40431b80f50c65) (w 0x3841e1807e8203 0x20e42334a8d81b6 0x182c2e98818951f 0x206c20f808b0c56)) (q (w 0x1bd207ac3ef01ea 0x2fc31e4819945e 0x3ac073803f0c8a 0x2a06540870c945f) (w 0x19da548c0c7082d 0x1b4c351870100d2 0xc9c4694a938d96 0x1cbc46f88a891a7))) (q (q (w 0x1be446788f70e9a 0x1232397c47d05ce 0x1f0425d474d88ee 0x237e17383e49153) (w 0x101254ac1870979 0xbf61f083e705fa 0x20124cac9950d85 0x2dc3614a9787b6)) (q (w 0x140c33740b78cd6 0x5742474a99905e 0x17945204a9b8272 0x1dcc0dd4a418e72) (w 0x18c18380168ee7 0x584185430780ba 0x6ae0d583488617 0x2321a4c1dd0f39)))) (q (q (q (w 0x113c4bb408d8472 0x113e22789ea8f3b 0x215a4bbc45313dd 0x79c01a4857840e) (w 0x79e23884c4806b 0x28e2262c6cd14a1 0x111c2ae49eb81ee 0x1a60798068888f)) (q (w 0x25ea0fac11303e9 0x11043ca445388a6 0xd615580348abb 0x27d2225c44b1345) (w 0x110430e444d889a 0x18761b583548883 0x4923cac02512d9 0x6a44da41a18342))) (q (q (w 0x21ce167887292f7 0x1cba437c11b10dd 0x55e467895702ae 0x1212397c76f0d1d) (w 0xdfc16784ed0ffe 0x23aa3b7c3e107ca 0x1e4a3ffc3271152 0x26144cc48a9826a)) (q (w 0x281a475c9dd0392 0xbc0844999809a 0x1432032c06500c2 0x20e44d1c46710ae) (w 0x6943e049b5841a 0x14c0e484bb06be 0x13e20d2c185064e 0x3ec34849ef8782)))))) (q (q (q (q (q (w 0x281e149828893eb 0x25aa51cc0c711b1 0x25ae148828d02ca 0xbf2528c4e3027d) (w 0xe4404c83a50146 0x14f400085cd0a9e 0x140c3b4800500e2 0x11542f6837f0ace)) (q (w 0x27ea000c0bf08ae 0x3ec3324099830a 0x3ec34140ff81fe 0xe460e7879285fb) (w 0x17a1d2c0fb0d19 0x8a407144558022 0x17b42b387248453 0x1a8c00084570106))) (q (q (w 0x1a5437a86cb0da6 0x1e1418d88448003 0xe5c170840d059a 0x153e1f083e506fe) (w 0x20c2da88e9088d 0x1c0c00083e90a9e 0x1bd43658695017e 0x1674041874a8003)) (q (w 0x1baa2a7c60b0ad6 0x3ec34a43cb8796 0x17361e280e28b6b 0xe8416283b510c5) (w 0x44c08a84ec8e4b 0x211601588588e97 0x12cc0d8884f051d 0xd7c167830d0cf6)))) (q (q (q (w 0x117c314860106c2 0x216602689d2909f 0x722431c1df0249 0x286a26cc7e109b2) (w 0x60c4d148e9870e 0x4fa4d1c20d0522 0x1c943f8413f8106 0xd7c26d84b88e4b)) (q (w 0x12e60c2832700a6 0x136e341862f0d1d 0x13624fdc1e31151 0x4d40e344d9830a) (w 0xac4b64a1b83c6 0xe543ed4a9d851e 0x187254fc75706be 0x19fc360863d0082))) (q (q (w 0x274c0e481cf10fe 0xc34012802b064a 0x2a863ed835a93a7 0x1d5a551c3650fe9) (w 0x241a552c0290042 0x241e0148021004e 0x2a9e347844b0d05 0x2812554c0c501fd)) (q (w 0x117c4de4aab86ea 0x2abe30b8438955b 0xd82345c0fb0d15 0x23bc3544ab186ea) (w 0xe2c1c148ef8d96 0xe41678ab08707 0x114c39b83d50dc6 0x21021c5c7310baa))))) (q (q (q (q (w 0x1d5c1b0805f0602 0x15ba02fc375009e 0xc4c53a830f07d6 0x14bc02f86e3089e) (w 0x41c1c58091012a 0x1bac1c384090cc6 0x1c4c38086d30d46 0x109c01787310b8e)) (q (w 0x20c52a405f8e12 0x1c32189c6e30e4a 0x13c5558845109e 0x193c02f831306ea) (w 0x1bd4389852d04f2 0x1cc42a2869501f6 0x2984365405f8e12 0x1a5407d86f500be))) (q (q (w 0x113c371405f8d52 0x1bac4b6830d064a 0xe2e1ba8a0e8627 0x13b422f89b30e19) (w 0x1fc430a837f03e6 0xe2c3718a550106 0x1c4c13c864f0626 0x183c39885c70a8a)) (q (w 0x9e638486a90c56 0xe2c371813f14a9 0x169413c88ef0c9e 0x14b439887390a8a) (w 0x17c354869501f6 0x10440f9877480bf 0x119c386830d0502 0x1b8c1ba8aab06be)))) (q (q (q (w 0x113451380390c9e 0x26d436580bf0ed6 0x14a42a285df0a8e 0x1a5407d852d0e62) (w 0x4fe37a805f0d52 0x9e63c5829b0ab9 0x7540748a330c49 0xe2c4a1864f0072)) (q (w 0x1cc42a28703064a 0x12f2140c5290b06 0x6c416b83290aa6 0x175c37581650fb2) (w 0x20c0a481d1125a 0x81452a856b0c4a 0x17d42a382810dc6 0x1cc431585290a8a))) (q (q (w 0x1c0c38086d30d46 0x1b2c27186a901f6 0x8e402f813f136a 0x17e34a87090a5a) (w 0x77c31289c7140d 0x27ec38187b9039e 0x1cec371413f8302 0x60442c864f027e)) (q (w 0x2312102c6f501f6 0xa063758757070e 0x49c1f382cf0cf5 0xa043b788b107ae) (w 0x20c2ef85f50c1e 0x117c39a87310c56 0x1c0c25c80530e1a 0x2fc38984690e12))))))))) (q (q (q (q (q (q (q (q (w 0x2ab438642818d96 0x79442c899902ca 0x1514300886d0c9e 0xa0437187310c52) (w 0x1bd410286cb017e 0x17c34a80fb0e12 0x2902102c7130a5a 0x60409f89d110b2)) (q (w 0x105a09fc9fb0e06 0xd7c54f836510c2 0x17e2140c32500a6 0x19ec1d982db0b36) (w 0x73c0a48793024e 0xa6c43f856b0a9e 0x4fc36582810dc6 0x1c3422f862b0bea))) (q (q (w 0x11a438982050132 0x1c2438186d30d46 0x14b402f869501f6 0x3ec0298000827f) (w 0x193a000c4e30d2a 0x159c0b2886d10b2 0x112c18885e10f12 0x179c40c4205817e)) (q (w 0x1c340c2827910b2 0xf2c00086e3040a 0x1bd405f842514da 0xa6c34a80fb0472) (w 0x992000c52d0d96 0x3d4293890f032e 0x23ac20d86eb083e 0x186c0e7814913a6)))) (q (q (q (w 0x21fc2b585c70b4a 0x1a5407d87310e72 0x268c00086cb0536 0x14b411c805f027e) (w 0x17e19189428003 0xa4207ac2a70cd5 0x32c4b6413f8302 0xc7c065841a840b)) (q (w 0xa063a688f684f3 0x6e2189c3250409 0x256438a408d811a 0xf2e0c089208373) (w 0x1bca195c33d0655 0xf5e49e87ab081a 0x1912204c4db0d0d 0x3ec3434427942e))) (q (q (w 0x113e07d868e889b 0x1cca25cc93d10fd 0x24f440d44db927a 0x24f452f89da8a9f) (w 0x10e22f0c29b0ad7 0x1782335c2c3058a 0x2fc2b545e1817e 0x24f409789788ad7)) (q (w 0x11941a28aae8d53 0x243c24b471f8e3e 0x1e841d7836706d2 0x1104419873d0b5a) (w 0xebe49e85290c52 0x1a52213c41f084d 0x14ac20f829b0ad6 0x1a442b5c52b0dea))))) (q (q (q (q (w 0x15ac379841f0bc2 0x48c23a850c8ad7 0x15763c5855c8bc3 0x24f439e47258abe) (w 0x24f442486608e67 0xffc1f4841f0e73 0x1d360f281ca8e7b 0x1dbe49e879701cd)) (q (w 0x20d2312c93d0c49 0x3c43484775927a 0x61c25d47898cea 0x20660e789fe8f2f) (w 0x20d6324812f0c75 0x27ba420c36b10cd 0xf40604849876e 0x1e141aa840b0896))) (q (q (w 0xdac22c85e50b86 0x210201ec93d0622 0x14ac36540c1927a 0x210607d867e8f0b) (w 0x18da3c2c56b0f09 0x1a3c3408679007a 0xf439d864e807b 0x10ec066841f0dc6)) (q (w 0xeba340c52b0ad6 0x138c3678a2b0526 0x4dc3c943af883e 0xaac15489b70d9f) (w 0x1cee0f2852b1456 0x1a0621d87850d02 0xaac367868b0249 0x26bc0f28a2b0552)))) (q (q (q (w 0x1a0621d87850d02 0x1cec49e84270dad 0x15ac34086c3089a 0x15ac36544278876) (w 0xd641bf83e28d03 0x1c3449e83110c5e 0x114c1f487830106 0x24f4024881b0712)) (q (w 0xf941bf85dc87c7 0x1a522eec93d07c2 0x109c35386e307c6 0xfa42ee4427883e) (w 0x1d7401388c68bbb 0x109e29584268d9f 0x109c39dc52b0de9 0x1b1a213c52b0b6a))) (q (q (w 0x1e1620f86c10c5e 0x10ec3c283af0dc5 0x185c2b2837f0ad6 0x10221d7c42708ce) (w 0x107c1d7878581f6 0x119c30b856506fe 0xf8c37143af884e 0x119c2b2837f0812)) (q (w 0xdfc1d787850d4e 0x119c30b841f0aca 0xebe39d852b084e 0x14b21f1c62f0e15) (w 0x7844cf4409875e 0x109e34880c10c9a 0x109c39dc3110e15 0x9cc00780b0884f)))))) (q (q (q (q (q (w 0x109c4d78a850f0b 0x35c15580d5138a 0x109e20f88c91456 0x13cc51580d3027d) (w 0x4fc21386de827f 0x290c1d844278d92 0x2a1401681e10072 0x34c0928927013a)) (q (w 0x1b7c51582ab0506 0x22dc287834709f2 0x232423a842707fe 0x22aa1d8c6c9027e) (w 0xec40f5813b0a22 0x291209fc6c9027e 0x269c09243b1826e 0x10e41648a2b0556))) (q (q (w 0x1b2409f8617124a 0x10241d7832b0ad6 0x9cc4ce413f8876 0x27143d184ef0a36) (w 0x1b3c451817b1192 0x10ec36483df090e 0x109e204856b075e 0x17942ff89bd0e15)) (q (w 0x2a340b280ef08ae 0xfa422e80c5051e 0x1cec1ac45ff927a 0x17fc36f481b927a) (w 0xd1c1ff88c9083e 0x1b242138475116e 0x15ac1d7843b0812 0x13cc062828c884f)))) (q (q (q (w 0xebc21d86c9084e 0x19042bf44278ad6 0x594011815b0fda 0x13cc21c82910682) (w 0x15ac364899d076e 0x25aa23aca850d4e 0x3c3f689af0c82 0x9cc28d80b109de)) (q (w 0x1b2424f86a708ea 0x4e4128400f8ad6 0x3c23ac20d0d26 0x1df2007c56b0d92) (w 0x17fe49e84f909fa 0xf9c01c82cf1035 0x17fc141809d005a 0x115c2f285c30526))) (q (q (w 0x1cec3c345ff927a 0x24f454285ff06fe 0x3c1f483ff0dbe 0x36406982930656) (w 0x271423a80d501ae 0x1b2421382ab0552 0x107c2b583af0876 0x146a007c13f0812)) (q (w 0x127c4ce84f1123a 0x26bc4bb803c81b3 0xf8440980830fda 0x13c4093815102aa) (w 0x364139851b091e 0x8c0bd8125093e 0x107c062828d051e 0x1b7c49282c9019a))))) (q (q (q (q (w 0x1b2436786a70d92 0x10c0ad864c807b 0x152021c1650046 0xa4401680d90f0a) (w 0x56c4d7804281b3 0x249409280d90046 0x10e15582930d4e 0x249402188510249)) (q (w 0x34c06b80d50556 0xd0416486df007a 0x1ce201ec6c9068e 0xf2021c3ff07d2) (w 0x3c30b84390e7a 0x10ec2b58409027e 0xebc37983af0656 0xf607c80c0801f))) (q (q (w 0x10c425837f07c5 0x3c20486df0cd6 0x1bca007c41f075e 0x212a007c00f075e) (w 0x1e5a021c3b7077a 0x10c21c8345067a 0x3c38f866b0d02 0x4bc32f868c8183)) (q (w 0xb24165843881a7 0x35e29586c881ab 0x1af2060c0c10ad6 0x30206cc705025e) (w 0xd1419e84bb030e 0x1c7c33580430872 0x24f4315400f801e 0x4fe49e881c8183)))) (q (q (q (w 0x10e00780431349 0x1f32139ca930d29 0x254412b825903e6 0x24f4073428d8276) (w 0x3ae49e80ea81cf 0x116a164c93d079d 0x24f422b42cb927a 0x3a649e80e88657)) (q (w 0x103a076c93d01d9 0x24f42064347927a 0xef649e840a875f 0xf4a1e7c93d08b1) (w 0x24f41ea43d3927a 0xf4649e83d087ab 0xd521f1c93d0821 0x24f41ab4355927a))) (q (q (w 0xd4e49e835286af 0x1dea1acc93d06b1 0x24f439b4409927a 0x103649e87ba8817) (w 0x1eda207c93d0e51 0x24f44174411927a 0x91649e8244884f 0x18a221dc93d0a51)) (q (w 0x24f43984457927a 0xe2649e838888b3 0x182a22dc93d108d 0x24f44474475927a) (w 0x14a649e85e889e3 0x1cfa2b5c93d11b9 0x24f44c145e9927a 0x182e49e867a8bff))))))) (q (q (q (q (q (q (w 0x1602314c93d1181 0x24f44f04581927a 0x167649e859c8c57 0x202232fc93d0fd1) (w 0x24f4358466b927a 0x1a0649e8a5c8cf7 0x2992358c93d0f35 0x24f441f471f927a)) (q (w 0x1cc649e89ea8e53 0x298239bc93d0ec1 0x24f40674739927a 0x1cee49e8772819f) (w 0x2a6230ec93d0c39 0x24f4517473d927a 0x1d8649e88428e7f 0x1df23b9c93d1495))) (q (q (w 0x24f439a477b927a 0x1df649e8a548e6b 0x18b2000c93d0001 0x17541e9478589b6) (w 0x1964046867c8f0f 0x19663cc83d4811b 0x1e5e073850313c9 0x3aa3ccc1270765)) (q (w 0x272c25e479b8082 0xc5c3c847b78306 0xd5e43983568f77 0x16da3e6c02f01b9) (w 0x3a21f9c3f107e6 0x3f605a80fd0e3a 0xf3a3f4c04f06c1 0x2722404c3670846)))) (q (q (q (w 0x8ae12983e10456 0x14f2409c0b501d1 0x3244e8481d810a 0x20fe0ac886e905f) (w 0x16c2342c68501d5 0x63a1d4c3a900ea 0x6ec0368009028e 0x160c07580e9037a)) (q (w 0x14f20c7c21b0ace 0x3a40de806d0012 0x12438d872d0efa 0x126c135889a8377) (w 0x1e9c1e7421b8272 0xadc0c782b48e5b 0x1ac073418f8b5a 0x24ba035c085014a))) (q (q (w 0x146a3d3c5ad0b06 0x217412a422b8456 0x9bc1f2822b05fe 0x159c21d484387fe) (w 0x213e3d08456908f 0x189242ec11b094d 0x5b422d4861839e 0x21ce149862490cf)) (q (w 0x124a335c66b0bcd 0xe1c09f44938276 0x223e22f870c90ff 0x3a244dc5db07c5) (w 0x492451c5c90ace 0x14c016417982f2 0x230619287f5108a 0xd52462c02b0409))))) (q (q (q (q (w 0x23140c448a39146 0x22861bd88a0918b 0xeba46ec03f01d1 0xe420548ef870e) (w 0x2476059847491ef 0x1cf639e87970d85 0xa4c3ba4797908e 0x249620f83ce9243)) (q (w 0xbee42a82fb0919 0xf54497c5d508b1 0x256604b8474927b 0xf8a4b0c96108ad) (w 0x1eac215842914c6 0x115c31782d905a2 0x18a2168c3110bc6 0x12ca16cc47308da))) (q (q (w 0xb42214c111022a 0xe1c2f182d90572 0xc4422b86010852 0xb46212832a8573) (w 0xe2216cc71d01cd 0x17dc1c444298c06 0x178e03785388857 0xd8210cc2190a71)) (q (w 0x184c41441c18382 0x25ae42380e88c27 0x4924b6c4250e65 0xf8a4bbc2ab0552) (w 0x1abc35d83870622 0x213c29349798d66 0x130c26086089307 0x149c399854f09fe)))) (q (q (q (w 0x18261bd861b0a4a 0x9fc002816b0fa1 0x11642a2847501d2 0x16da13fc4570f16) (w 0x1cca2dbc3eb07da 0xa64312499d8866 0x1e1e3c384589347 0x8843e849a585ae)) (q (w 0x2940a580030326 0x3ac05382b700d6 0x1ae14d89828007 0x94a052c0f10bdd) (w 0x1bf44e38a87045a 0x96430940a7826a 0xa1434880f104a6 0x52e05382ab0cea))) (q (q (w 0xdfc28089ab0c11 0x94c0f984ed09d2 0x1204159814d04b2 0x10442fa860f0b5a) (w 0x1c2c22f80c10876 0x49c37d86a10da2 0x1c3c33a82930e0a 0x200c23484b70f12)) (q (w 0x6a40ce82ab0296 0x2424053c13b014e 0xb3c47086e88297 0x10b4305887f027e) (w 0x1bcc3db86750e16 0x1c1409380cb018a 0x11a4387814b0166 0x5d4053875d0276)))))) (q (q (q (q (q (w 0x5d44e3874082eb 0x52c05381350dfa 0x22820a5c255014f 0x1340e7864d01ee) (w 0x1a4412c81cd038e 0x29e05381810296 0x22820a5c0f70c49 0xc1594175839e)) (q (w 0x64e16c82b28007 0x19d434880f108e9 0x20c14880b3018a 0x3dc2044221814e) (w 0x1340e7864d0d22 0x93c0e681c70072 0x29c04182930442 0xa3c12785728443))) (q (q (w 0x60405382210516 0x88621484b2814f 0x1b22145c0f10ced 0x1a9a214c6f3017e) (w 0x188421d4445888a 0x116e0fe845a8967 0x102a181c30306f9 0x211c3b44573812e)) (q (w 0xa5c2cf80e88bdf 0x159c049825b04ba 0x10ec20588a10c4a 0x9f414a85368c13) (w 0x28ea14ac0e512be 0xa5423a82450b36 0x7d621d854703ea 0xa5619381850979)))) (q (q (q (w 0xa5c12e804703e9 0x169415a82b70c12 0xc8c50e41f586f6 0x7240a887588c13) (w 0x1241ac46138306 0x103601f840c8c43 0x94a3a0c30d10f1 0x238a43cc267040e)) (q (w 0x1072470c0970cb2 0x2422298c41b0a62 0x843c981cf10e6 0x21ce127804d135e) (w 0x81c50d8863038d 0x1b6c47486d49307 0x1b5636b86e10dba 0xf421f7c3ef0c65))) (q (q (w 0x3042e9854f0a96 0x1b860c089828dbb 0x22e645b88b9013d 0x173652485cd0a15) (w 0x28344d2870707a1 0x3042ea860f0daa 0xee41d046d588b2 0x2a741ec88688743)) (q (w 0x296415a43b98196 0x23a619084ba8e0f 0x260e34884530dbd 0x1eb63be87ad0c41) (w 0x26ae29580831305 0x1f324dac4530d21 0x3bc07f89af018a 0x60443981cc938f))))) (q (q (q (q (w 0x26ac3534873849e 0x142c28d49d390e6 0x1ee125807b0152 0x1fc1e283f70a35) (w 0x92c103807b013e 0x171c3ce83a480f7 0xb1c4418a0d08b2 0xbac033836506ee)) (q (w 0x128424f816102ba 0x1ec23b851513a2 0x14ac106841b138e 0x6401080250072) (w 0x3fc077887300aa 0x27a02ac9d305fa 0x58446c80b10086 0x14544e884a1093e))) (q (q (w 0x10e147823108ee 0x19e01087950da9 0x259c033809b1509 0xfa454b849108d2) (w 0x15446180430a36 0xa3c4e980ef01fe 0x8340f980250042 0x14ac127824b0106)) (q (w 0x15621286d68087 0x20c04d8a851305 0x32c3ee86d480cf 0x1a2c4c1423188d2) (w 0x1b5420c88690c22 0x100c1cf823112ce 0x11a4033809f0802 0x20c1f48a970922)))) (q (q (q (w 0xf144e340678d4e 0x1a9c524850b1356 0x57402e423190e6 0x3144e8802f02c2) (w 0x11dc07780ff135e 0xe963f68624873f 0x20c1cf89830d4d 0x10e02188730a56)) (q (w 0xf1605984750d21 0x7cc02180670a35 0x14ac127824b041a 0x2622021c23110e6) (w 0x190400981630d0a 0x1a9c4d781ed0fda 0x1a4422989748027 0x3bc4f880fe80cf))) (q (q (w 0xfdc03f801300ce 0xee436a809b07f6 0x20c28d848f07d2 0x26ba009c46b0d4e) (w 0x1cca033c0ef00ba 0x27c083807f907a 0x229c1bb82c71106 0x8c3e3806106ca)) (q (w 0x58e175802b003a 0x1fb432086850d21 0x5840ae806702c6 0x145409284a1093e) (w 0x74015801308ee 0xa0c143817b030e 0x8c402181650046 0x8340f988730d4e)))))))) (q (q (q (q (q (q (q (w 0x93c1258083040e 0x117c38740138a56 0x10943b8404388fe 0x3042fa8a770086) (w 0x25c41e38733059e 0x4941b18365093e 0x61c01588451286 0x834011828702f6)) (q (w 0x1254009852b040e 0x128c032404388ee 0x283404d89570616 0xc3419286f30892) (w 0x1fa41af82cf05fe 0x1a44398864d009e 0xa3c14980830e1e 0x11ac39983650fea))) (q (q (w 0x32c062883c80cb 0x1bcc2c5867482c7 0x19420f84250866 0x6a414740658d4e) (w 0x127c1b181250042 0x12ec54a8469090e 0x11dc0218065064e 0x14ac1278207041a)) (q (w 0xa3a021c8730026 0x1960c38083078a 0xd140f680ab01b9 0x49426a804f00f6) (w 0xa143df802d055e 0x1244173809f00ca 0x2a5423c81ab08d2 0x8340c383270976)))) (q (q (q (w 0x14ac127824b040e 0x19602188730026 0xdf2055c04f0749 0xd7c0168033005e) (w 0x1a9c05580338e32 0x69c055802c83db 0x1a9c00981ed127e 0xa14149852b10e6)) (q (w 0x8144e488e68157 0x109437941ed90d2 0x13f442782058a4a 0xc6c37e88b90a36) (w 0x92c14980ab064a 0x2ae29580130086 0x58c118c3650e65 0x173403f42858fea))) (q (q (w 0x7b41b283db0a36 0xac42283630eae 0x81c1478023003a 0x10c235848f0496) (w 0x93c0098065050a 0xa0c0554043841a 0x1c5c28d40438086 0xc944e388c301aa)) (q (w 0xe7c019815b00f6 0x92c10682830556 0x31407788730a56 0x26bc0178013009e) (w 0x10e2019c04301fe 0xd0404d83c3118a 0x2a3406d817b108a 0xcc14788a501c2))))) (q (q (q (q (w 0x3fc4d780c5005e 0x834439804301de 0x11aa009c013040e 0xce4ab8747064e) (w 0x10e0c387dd12cd 0x1a02018c031060d 0x7743534065884a 0x54c3e5812480f7)) (q (w 0x2ae29586bc80ff 0x1ec455240d58d7e 0x22a409240db804e 0xd8c19d836082b7) (w 0x11d43b3859c82f7 0x92e009825483db 0x185212ac52b0dc5 0x26c135812513aa))) (q (q (w 0x1fe43318a71137e 0x2141c20d0bc2 0x19ac1e74285954a 0x32c55483650dea) (w 0xa1e05987f502c6 0x22ac512826b0249 0x1f6c1b186190916 0x21140ce80230056)) (q (w 0x1b3c14982871006 0xfa41418745050a 0xbfe295820d0bc2 0x49413581011059) (w 0x1f3c4558a250106 0x1864167848b141a 0xdd43ed83630e8e 0x674011802b06ca)))) (q (q (q (w 0x14ac10685e1108a 0x20c22143078d9e 0x2834167848b0f9e 0x1f6c3a383630c32) (w 0x58c014802106ca 0x178418382910fea 0xbfe17f852b041a 0x185423381831421)) (q (w 0x29c404d83fd0a1a 0xbfc33182850506 0xa0e295820d0bc2 0xa1642287f50521) (w 0x1f6c1df83b503d5 0x8342f082850ff2 0x1a9c2d689e883d7 0xb2c32787b90bda))) (q (q (w 0xa4c1b2837509be 0x83408186cf050a 0x14ac0f587450a56 0x1862081c2830146) (w 0xa4c3ed8287151e 0x178408186cf050a 0x40e12a852b041a 0x1a4c41b41eb8dbe)) (q (w 0x1d1c04f42558a22 0xa0e45589c108ce 0x2714253848f05d9 0x954141826b0136) (w 0x8c01583630e32 0x2894455819d030e 0xb6434842558d9e 0x2cc06280ff0566)))))) (q (q (q (q (q (w 0x22ac12c82550522 0x20c10686cf0526 0xd943af83ce84ab 0x240435342838bca) (w 0x1c6c0738690850f 0x31405980ff0506 0x20c10682850196 0x119c1ee88148507)) (q (w 0x492142c3630eae 0x122c27b885708f6 0xac1b182850272 0x200c41c819d0046) (w 0x1b3c10682550506 0x1fc4e2859884ab 0x54c1068803033a 0x2754400407f845a))) (q (q (w 0xd8c4e0848b138a 0x8b403f80290042 0x95412b825302a6 0x40c0f5820d0d9e) (w 0x95c03f88c68207 0x94203fc20d04a6 0x11e40d041538496 0x6860f4821a833b)) (q (w 0x5c2018c1190061 0x3c407e41718222 0x36e01080da81e3 0xe0a07ec2bd0751) (w 0xac42d941e9857a 0x86e04d884283d7 0xfc0ea872101d1 0x1c6447e835e845b)))) (q (q (q (w 0x95614e89468497 0x27ca141c08301d5 0xa161f183bd0166 0xc209ac1350d4d) (w 0x9445340318042 0x17ac27c429d8042 0xb663f08612857b 0xbfe1d785db01d1)) (q (w 0xc1e14d87250ed5 0x37a07ac29b01e9 0x293435340df94f2 0x1b5c05f86c08617) (w 0x1e34315433b8d06 0x2dc074437793be 0xdac399437d8c56 0x85c03940f981f2))) (q (q (w 0xe7e12482470707 0xe9607780e101fd 0xea632087ed0e75 0xee635785810cad) (w 0xefe34880490dbd 0xb220f1c1e310c5 0x14c0e642c985ae 0xde01b80e08787)) (q (w 0xf1620d896f0839 0xaea201c29b0b21 0x15c42fc42bb865e 0x4ec0c283c28873) (w 0x59401c86a88887 0x266c25e824b0d4e 0xc6618c82c7096a 0x67625a819d0979))))) (q (q (q (q (w 0x20aa224c3251471 0x18e0318061020e 0x1d3a23bc329112d 0x1fbc31244798652) (w 0xb2c1b489f888f7 0x65c29b447f8656 0xacc0a48527121e 0x6340b84487856a)) (q (w 0xbdc0ca417184f6 0x1f6c2df8370832b 0x7844c4427b85c2 0x123e08d899f03ba) (w 0x3fc2478a731455 0x128649788fe891f 0x128e04d826f1179 0xd52253c0b310fd))) (q (q (w 0x8414744bd8622 0x2de4ef80b689ab 0x1aca0b6c16d0e51 0x3dc0c744df94d6) (w 0x1bec36887ed0c9a 0x67c3ae450b8d42 0x654195419f834e 0x179415a82b3079e)) (q (w 0x157c38d85590b4a 0x1fcc00741a78532 0x24440b38536801f 0x12ba0b3c25b04ba) (w 0x12022c5c32f066a 0x22020a3c14f028e 0x1aea0a7c6630fae 0x17f42374591932e)))) (q (q (q (w 0x16662be817288df 0x16ce21d85671025 0xe341c282db0b61 0x117c1ac858b05e2) (w 0x1e0c18884bd0c5e 0x1a9a16dc3890c06 0xc9c48f43858786 0x123428a8280871b)) (q (w 0x23ec18482cc8503 0xf0e1b2896c8613 0x12361c380bf07c5 0x12f60ea803f031d) (w 0x1b9a28ac51702a5 0x11b437686ff1386 0xfc348458b88e6 0x12f421d45b18c9a))) (q (q (w 0x22ec38e8502897b 0xacc0e78a688b7f 0xc9c43245cd856e 0xf2e02983ca8bb7) (w 0x19d22f0c0971279 0x46c3fe45f98a56 0x184626484ba8bfb 0x12da2fcc5f90ced)) (q (w 0x1ab413f462b92f6 0x444037823d0d6a 0x167423a81d9042e 0xa6c25c87750e52) (w 0x255c26e81c083b3 0xb320e0c2e7119e 0xe5c425427f82f6 0xd4a335c2c507ee))))))) (q (q (q (q (q (q (w 0x8a21a9c5e50b86 0x9fa114c20f11e2 0xe5c13fc2e70df2 0xaf428d468190d6) (w 0x39c01d859a857b 0x24542cf468581d6 0x1c3c29587128b3f 0x74c13188a08d17)) (q (w 0x11d403883e28d27 0x1b5622c85df017a 0xd521c9c7bd0725 0x1064186841f0e5a) (w 0x249420a46e7883a 0x228c38d830d0bca 0x105637380b301d2 0x26743ba855b0329))) (q (q (w 0x65621984590ec2 0x1e603c8271046d 0xd8a112c2250f3d 0x20741f942378056) (w 0x72c40f836084e3 0x22fc2ec87228ab7 0x1dd413b82448bb3 0x8240f1427788ea)) (q (w 0x1a9a373c9d913fe 0xb1413d46f9838e 0x1bfe0f989d884f7 0xd5e02083570f35) (w 0x15ba387c29f0b39 0x6e2210c4210846 0x108e21b8435116e 0x1a2a389c9490d15)))) (q (q (q (w 0x104371455d8aba 0x2d4544471d8c9e 0x102c51e84750816 0x13ee27d868a8e43) (w 0x1c8e1738029123d 0xe1c03b82a30a71 0xf5415a825d04b6 0x15042e985a50492)) (q (w 0x168c3b785610e36 0x1afc09382cf012e 0x1bd433b81cd06c6 0xa406d86eb0516) (w 0x1a5406580c500a6 0x2cc35187010e46 0x1de4c281cf04ea 0x11a4305899b0e19))) (q (q (w 0x40c09382cf0d16 0xa41e581cd123e 0x1dc384834d00a6 0x26dc0d18a0a80ef) (w 0x1dc49d8919051e 0x1c0c370871080ef 0x52c327428b8276 0x7340e3804d039e)) (q (w 0x52e34a828f0526 0x18943ba81d71475 0x1a8c38086d312be 0x1e6a0e3c0f7028a) (w 0x3dc0e381d78b2a 0xa4c14881f30dc6 0x49c35f8695051e 0x5040a8899f0c9e))))) (q (q (q (q (w 0x50603b814b1006 0x52e38685c50de9 0x1c4416d81e31341 0x1a8c38086d30a3a) (w 0x30430784e90e06 0x117c18884af03e6 0x261a0e3c3890c06 0x1c343f082d902f2)) (q (w 0x1dc3718703038e 0x1a2c48c84690dea 0x1f420bcc1410e12 0x18940058071029a) (w 0x1cdc30585d10316 0x49c092869501ee 0x216437089fb0c9e 0x13b427485010e22))) (q (q (w 0x117c06085f50c1e 0xa4c0bc80990e1a 0x7cc48c828f129e 0x1c0c35187010da6) (w 0x1a2c03b87090dc6 0x506148814108d2 0x24643098991136d 0x943df41798306)) (q (w 0x60c48c828f136e 0xa2c4a7417982f2 0x249c09b815d1316 0x60c0a0829102f2) (w 0x1a520bcc02102bb 0x21b20c5c64f01ee 0x1e0c2a2861d10f6 0xe2422c80f9083e)))) (q (q (q (w 0x1a54371818b0072 0x52a0c5c04d0c9e 0x5e4371803906d6 0x134327414b8316) (w 0x18920a5c0530296 0x5e636487650f12 0x167409f861b09c9 0x1244b5418b86f6)) (q (w 0x1b5c39c86c0838f 0x13435341e3838e 0x2fc14d827c8517 0x222c28488248547) (w 0x7f412d817085b3 0x22b454842db8292 0x6dc25944e5864a 0x1a2a0dbc45b03fa))) (q (q (w 0xe6c345445b8f4a 0x84e27182128737 0x1a2a104c2090d15 0x141c345420b8416) (w 0x13de27b868a8967 0x1a2a27cc4f90d15 0x138c235446588ca 0x13be277868a88d7)) (q (w 0x1a2a279c4f30d15 0xe643454397872e 0xe8e27183a28733 0x16e2106c20d0d15) (w 0x1fcc345450789c6 0x11a627184688a13 0x1a2a28ec80b0d15 0x217c34545398aca)))))) (q (q (q (q (q (w 0x159627188828ac3 0x1a2a2cac8870d15 0x185c34545b98e56 0x185e30c868a8b8b) (w 0x1a2a30cc8ed0d15 0x1c5434546e1911a 0x1c56465868a8e07 0x1a2a391c8cd0d15)) (q (w 0x253434547259206 0x1cb64a5868a8e57 0x253a39bc4e31161 0x8bc345473b89c6) (w 0x1436286868a845f 0x1a2a27ac4f50d15 0x22ac3454745906e 0x1d7e464868a8ebb))) (q (q (w 0x1a2a3b3c9450d15 0x201c345476b93ba 0x1dc64f3868a8edf 0x1a2a3cac92d0d15) (w 0x214c345479b9382 0x1e9650a868a8f3f 0x55a3d4c7a90d15 0x2094345415789c6)) (q (w 0x1ef6271886e8f73 0xc4a3dfc8eb0d15 0x1d3c345431389c6 0x1b3e367868a8e9f) (w 0x1a2a0dcc1b90d15 0x138c41f47c79006 0x8ae271822a8f9f 0x1a2a10dc4e30435)))) (q (q (q (w 0x40c34547d19316 0x1fe03f868a8207 0x23d2108c4e30421 0x138c01947f389c6) (w 0xe8627183a08067 0xf12282c5050d15 0x11e434543c589c6 0x3e007868a88f3)) (q (w 0x1a2a23bc4770d15 0xc1c345419f833e 0xc26184868a860f 0x1a2a271c4e30b15) (w 0x1a0434542bd857a 0x19ae335868a8b17 0x1a2a340c6e70d15 0x108c34546e79092))) (q (q (w 0xb6616c868a8847 0x492345c7650d91 0x22820eec1e103ba 0x9c51b41e1949e) (w 0xe2422f8a088ecb 0x1f2601c87c88ff3 0xab23fec1fd10cd 0x7cc27c48018346)) (q (w 0xe52780029007 0x201e10e8a4f1175 0x103a405c29b0ee9 0x11944c3440f84b2) (w 0x156c26984e0902b 0x134e028837506be 0x288a270c1771415 0x3cc337455b83a6))))) (q (q (q (q (w 0x1adc45b86be81e7 0x18240ec39b0ff6 0xdac35e863b1252 0xd4c1e7463b8d6e) (w 0x9400f821d0c76 0x1c9416783010d5e 0xc343b8881d0e06 0x14243fd82cd083e)) (q (w 0x1cb41cd851d0832 0x6e44e786b708ce 0x1cac1cd87fb116e 0x32c39543538d6e) (w 0x17141a985388c77 0x10621a9c63b0736 0xe6c39583530196 0xe6c303874e86a7))) (q (q (w 0x9f427e88028c0f 0x874355829f0ef6 0x20c3fb84370cd2 0xe6c059867d01ce) (w 0xcac2f685470ace 0x107c1f4821d0d6e 0xff440344378c0e 0x1aac21b87fb116e)) (q (w 0xcac2f685ad0736 0x107c1f4821d0d6e 0xc32a44378c0e 0x1e5445b83fd0106) (w 0x1a5c35a8413067a 0x15442b385ad0d5a 0x87435b832b0bda 0x19f4303841f07d2)))) (q (q (q (w 0xe1cd843710d2 0x1fd41b284470cf9 0x21ac23387eb0166 0x107c1a9839b043a) (w 0xc3b780830c0e 0x157c3d0890a886f 0x19a425d8427097e 0x11dc3b586ab0cfa)) (q (w 0x107c10e8413139e 0xc3b780830c0e 0xfc40cc44138736 0x179430d83cf0656) (w 0x104c19485088333 0x159c213867c8657 0x107c10e85250c46 0x19a414f876f0106))) (q (q (w 0xd4c23382e5115a 0x181c35b80030e06 0x7cc034867c87e3 0x1aac1f884fd09f2) (w 0xe6c35686970d6a 0x119c17288ad0cd2 0x1adc001870306a6 0x1a92034c32b0c0e)) (q (w 0xc3401287ad039a 0x1a433e88690ed6 0x87419584670916 0x1c0c16783530736) (w 0x1abc001876f0106 0xe1c2b54003886e 0xcae4d4812480d3 0x1e9a1a9c52b1485)))))))))) (q (q (q (q (q (w 0x9640f643f18106 0x104e3ba80b303db 0x48c090852b136d 0x8aa08ec6fd023a) (w 0x48604d826f07fe 0xe8a091c04f135d 0x10de1a681030626 0x1fa22a8c7db0d21)) (q (w 0x1d54550456b86de 0x15aa13dc11d04f6 0xdbc1ae456b823a 0x2a1447b4607809e) (w 0x18ee49a809b0106 0xd8a352c03f0815 0x2fc44d463b8c76 0x191431e873f0d5b))) (q (q (w 0x6cc13082b68d6f 0x88402285a50fa6 0x102c1bd86930daa 0x1adc325810308be) (w 0x192419283270c8a 0xd34323863f0c66 0x8861bf86a5061a 0x11f401988230b15)) (q (w 0x10360ea840c8067 0x93c20682910d6d 0xac0148033024e 0xc341bf8221064a) (w 0x26c31d83610202 0x886041893507b2 0x18f4206c6ad0a05 0x191431282930512)))) (q (q (q (w 0x2dc08682848c67 0xa1626d837f07c6 0x39c131803b0b3d 0x16b42b382b701d6) (w 0x196c36182970876 0xa14366869d0dda 0xee08082930512 0x7c01d81010c49)) (q (w 0x73c0e6824f0c66 0xc9401580290392 0x26c08082210d4e 0xdfc49a863b061a) (w 0xee31d80250106 0x6b202ec17500b9 0x133c02e805b1242 0x275c1368125002e))) (q (q (w 0x408e8a8504b2 0xd841ba83730066 0x13c126809b07b2 0x7c193831b0076) (w 0x18ec015863b0052 0x14b40098428802f 0x4e041825108ea 0xa44379840d0d91)) (q (w 0xdfc0418013049e 0x24d41b08375150a 0x13c00b830d0136 0xa401583250076) (w 0x280c20540138c76 0xce07a8624802f 0x26bc1ae8373114d 0xc9407f80c70246))))) (q (q (q (q (w 0x10f406e403b823a 0x3bc09189af005e 0xa406e405d81fe 0xeec02e4101803e) (w 0xee01d898f073a 0x73412784670f49 0xc9c00983a30f62 0x19ba02ec0250056)) (q (w 0xf8c37886c30c4e 0x2dc2af878b0f56 0x1cc435b41758e7a 0x40407181070526) (w 0xa402e86a702ea 0x20c1868327003e 0x24d404f803b06fe 0x10dc1ce83bb131e))) (q (q (w 0x211c39f405d8026 0x3720bac91f0d4e 0x5d4083802f123a 0x6b647b836282eb) (w 0x10dc02e81750f2d 0x20c4c7839d0776 0x24d4009809f0076 0x5d608e860680bb)) (q (w 0x24d401d80830359 0x4e02e83250026 0xb3c01dc37f1279 0x4c1ee8083141a) (w 0x17608387cc8027 0x1a4442385b101d5 0xf3a0e4c9af0d4e 0x4c050422194ae)))) (q (q (q (w 0x1b0c342856e84a3 0x10c4366869d0dda 0xeb452b8545084a 0xa1639984590bd2) (w 0xd6a0d6c3270359 0x6b434383270786 0x9441ee8083135e 0x6b612883dd11a6)) (q (w 0x208c09e81190f81 0x8c14e84690976 0x1f7c1918609071a 0xc8c550811d101a) (w 0x4c0d6839b072a 0x4f608e825107ba 0x2a840ba891f0391 0x9441ca83dd0106))) (q (q (w 0x1a520d6c325023a 0x91c24a82590a36 0x14c353812f14fa 0xe84410830d06c6) (w 0x165c343868f06fe 0x72606085f50876 0x1a440e4839704f5 0xf741ec80830d1a)) (q (w 0x19f40d6813d04a2 0xe5c2a841c98026 0x9440e483dd11aa 0x7045054289823a) (w 0x256c02982370d22 0x4c0e4828908d6 0x72609e825107ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136354878382234),(1,986406528108871734),(7,8154429267762761384050),(9,116012369764503),(11,7674777888639838052374),(24,6494033124652630605969),(25,102265050759200),(26,8892389092256384262289),(27,66498484090639526938230929),(29,116004315774998),(30,414374601393692689),(33,131957167767739),(37,193138595101796551330933891078),(42,119860592615502),(46,8117274542246364086417),(47,8670996655768945770638),(49,515043206896254627164032450700),(50,409875398806208543),(51,792711609139134497),(52,6937391256114866212516770131591240),(53,7248511035),(57,34456821090472030252523526),(59,1117006519592149162),(60,75264635128894884081279129),(61,97318390079534),(63,842273745968218226),(64,534854176828936409132123234440),(70,117659959230487),(76,129207784661167),(82,1441184320109928477),(83,131953946189999),(85,16711598134),(91,981886983817388059),(92,127001244287006),(96,420),(103,517946946456313882),(105,8486186851289478258711),(106,1490998),(107,16711630906),(108,1080990366620311591),(109,963884131993116827),(111,66497783078335928956305556),(115,1288047087694594070),(116,1288047087694594062),(117,1288047087694561294),(118,1288046537603203086),(120,2176931990524217401358),(121,981870486713802783),(122,12483526717),(124,50582836731921),(126,247616118444883924500303011846),(127,1277985),(128,990903529190432916),(129,102816619053134),(130,10470162465),(139,14905419600110310195234),(142,229),(144,9187523502030688821363),(145,13892706337),(149,255045873673483133110347685906),(152,129206173646957),(153,10847144912192706764806),(154,100616656707630),(158,129206777929879),(159,50583642456090),(160,9150620991290315456666),(163,1612345298024603689),(165,136351992635535),(167,1441288230401441847),(169,1121499123901980838),(171,74962256293718162583183475),(173,8412539555311223431340),(174,1117021912754938010),(175,131957033476281),(177,12550627421),(179,7870322672225898957079418149060642),(182,481918149437284378),(183,19949416053143706691321862),(184,52174349017582079009859655311515041832),(185,1342130966965354539),(186,954876934013632657),(188,131953878859824),(189,113813212414094),(197,4243165518150721036314),(199,8782530966338077492384473463119886),(201,2213861508018545573910),(202,247607957346929680281940238362),(204,8356639990833826405863211732828185),(206,1058470170803470504),(207,842273747243212914),(208,8892371075658583056529),(210,131957167612079),(211,5821299172063615574813113483239450),(213,16108069005),(214,120410684907671),(219,34758794277445106273533967),(220,571997215002210520882378014834),(221,8377647825138995449960361045000223),(224,72846304045475188767637681),(226,792729753094307879),(227,355810211233259546),(228,116012369502238),(235,195611150781955346336275677201),(236,55010072661427373574668305),(238,1026919682966675601),(240,1116992773346951200),(241,65894058065251029718655002),(243,32947139636544433371283490),(244,284756435391235138336973930502),(245,4237277715955412646778460564567175162835099682),(246,55310570122401846132989978),(247,1914056233065988110),(250,2028436574840827119644608366379039),(257,282280554095039643588122443794),(258,1711499814426804284),(260,100617462112370),(261,102816485367922),(262,102816619585650),(264,842273197286178931),(265,102266662445171),(268,2312442301262406305528384630046738),(269,75264487744112170787610739),(270,12214255649),(272,12987489691780497276944),(273,7707597932361278720592461202784322),(274,8523229028602338467990),(276,66497783087353573571510412),(277,616564265231618840321659682931),(278,2213820975621899239441),(279,1117016964818419826),(280,14026506272),(283,113812742430862),(290,30790016974870),(293,8744783628215493673102),(296,117661905838231),(298,1711431637256331309),(306,74955503988154381854113816),(312,2028461336664185536118772591681542),(313,1116994972638658592),(315,2176968032515577339926),(316,120960977576123),(317,1085485721925050566),(319,69823399137573463825432678),(320,1080990919330308294),(321,1288112508703596558),(322,539798077492060500895748841494),(323,11812429870),(325,9731956782),(326,571983612963129055019895357466),(330,129207784562863),(337,1414180314733232159),(348,4243233072146943696927),(349,32040223946949319195189320),(350,616567892599378012461369319538),(351,3652689537967054798854),(352,247614909629780805311978291224),(356,12618036865563303231567),(357,193519952724000),(360,193520154116128),(364,74962071826278524663537778),(365,52174531574135881641439197620817240110),(366,12027664488512367419398),(367,12027736546106405347334),(369,1058466322915647630),(381,8560329705974331482318),(382,13825064993),(383,27808651527870649867649038),(385,1080983221607956624),(387,513460389258977294),(388,8671010171516301705330),(389,842268247806033966),(393,986405980031377523),(394,1486246157188956235),(396,581900735574707442217621708855),(405,8597209658031483486350),(411,8855432564711244300430),(413,981897980947316763),(419,1558296054712582170),(420,11745468561),(425,136903023263825),(426,1504246261309063182),(427,6775032974612055878588697816588305),(428,1504245711217672206),(439,1026937277300465809),(440,1085485721589465289),(443,539789007449265794708884676622),(444,131955422773392),(445,413),(446,86446239720617418101612558),(448,247615514129579597174357114886),(449,34456821090474779031592966),(450,113810863341614),(452,424),(453,132505849684113),(455,12470404365078758055954),(456,11745411121),(457,282277532887434871271873200134),(459,118211795902578),(460,120410819158130),(461,120410953375858),(463,6287829247410390991799128628051974),(466,990895282450432033),(468,594273483849566670856806195226),(471,1558296054712647706),(472,1121523314097250473),(473,13283268078368901627942),(476,927841588997636144),(478,1558296054712647754),(479,131955220144143),(482,986405979695562867),(485,1035941726299537583),(487,193520221159456),(488,1540279456911474710),(489,1540279456911376406),(490,1540278906820018198),(491,15385665541237277081626),(503,684626314170916880),(504,130872971697813208642543630),(505,15052993573043099418649),(506,129206173704365),(510,1026940026482163865),(513,486439341250707488),(516,2213825479221526577166),(517,17594266599438),(518,27506087995559712257204246),(519,6825511497648914481166),(520,3221487645),(521,6752206421909246836767),(522,66196436616743308373516302),(528,14315123812294747291714),(529,616563963442912835274760495218),(531,10551803340134145040406),(532,1080983769818849307),(533,359),(540,2957639),(541,432),(542,113812742299790),(544,7785373756),(545,1058472919918108847),(546,1058448728715903022),(547,3394561215127013769238),(548,1026941125456887965),(549,12765628834750780792858),(550,14630469665),(551,15704342561),(552,1012721393541574235948188950542),(553,355810211233259542),(554,62871558931738411075223692),(555,416),(556,428),(557,1062978720179241074),(560,194620672491619),(561,194621209395299),(562,129208120270962),(563,15705358563),(564,15436898419),(565,15705333875),(567,224307419086888),(570,17594266632214),(571,1058466323385000050),(572,1058466873409724530),(573,1080959577744703520),(575,123323420558928413895180320),(579,960756330244685100811729256480),(582,104576326557677776622018591),(583,842269347316768798),(585,1040455772025577647),(587,35365286459720864111280180),(592,517963990832963606),(593,75264229494199290384801945),(594,1117020816129196200),(595,698121170335785047),(601,136905640812658),(604,3959816224),(606,30225580672271335360290833),(610,65889777844154731103141894),(613,1058458625931436205),(614,8892375592454766067885),(616,131957302050988),(617,596757828733772546724802691217),(618,103366643761295),(620,15772434607),(623,8043618185727237677083),(624,113811266068653),(625,1666451723256750181),(626,8412701701392563765405),(629,111833718681875605451677746),(631,134705409581170),(632,1504253408134668358),(633,124808731189362),(634,1099002568590942322),(635,134155586650226),(636,134154512908402),(637,124258908258418),(641,10551947470165694996502),(642,1121520566325100658),(643,129757607059571),(644,986406529451376754),(645,15975961310911032188942),(646,1117016964482875506),(650,1121524412870746278),(652,8523233530552564129959),(654,1017933926604423282),(660,486432744180809757),(663,1751936541212688390),(664,986400482137440410),(665,1769950939722170374),(666,1787965338231652358),(667,14315123789751604543522),(668,1117016966630621298),(669,1823994135250616326),(670,1842008533760098310),(671,15089887040847405711394),(672,3449143),(673,3481903),(674,3514655),(675,3547451),(676,3121439),(677,120406858768467),(678,118477903405421912725274630),(679,6174736416),(681,1612413468081176614),(682,3318043),(683,34457706651298201522634779),(684,3416349),(685,59485042147181789892837731798043901986),(686,15385098017863092363295),(688,1121511768218574962),(690,8043753311868605218931),(691,3547423),(692,14499591230488700059682),(693,116562125701265),(694,3187043),(695,14315123807345938333762),(696,3187015),(697,391843406298734606),(698,3186983),(700,3186987),(703,2213825487468602064910),(704,3691380761),(705,3547439),(707,247603725700719154157431570448),(708,118211393167510),(709,571993588077137183757495582822),(710,16644784221),(712,8634112154473641828406),(714,8892389116448459006066),(715,3547447),(716,1819512527466627115),(717,117570471193471488694116358),(718,32989308665882),(719,3568255355678995814374085643310471410817900550),(720,13208332681418425950255),(721,10551929453568162258970),(724,2213825487468333629454),(726,3547457),(727,3318099),(729,265729972281516046),(730,2031649),(731,15052993573043837698114),(732,1058473471284658290),(735,3357573164581626568726),(737,3383631),(738,124259646742642),(739,3514703),(741,396364600662482975),(742,96722773211589328304013344),(743,1058466873409683661),(744,13208386729564038815782),(745,3449175),(746,3514711),(747,52174511276858908223245567086349860904),(748,3357640720226378317850),(749,129758144364751),(750,532359555005559852862892752910),(751,3514715),(752,391858252256043039),(753,2312442300355490579888528234397719),(756,5906235424),(757,102266997989527),(759,409860003831472142),(762,3449191),(763,3481959),(764,1277980),(766,131953543487632),(767,3959832618),(768,3416427),(769,3481963),(770,1085494518957662409),(772,1058471271926030543),(773,517972787932479526),(774,3416435),(775,3449203),(776,1085496716369961130),(777,1058448728514699406),(778,1035928531555958934),(779,124259109585010),(780,1121520566459342962),(782,1504245711217238030),(783,12618090910408166268998),(784,12322780866295170981919),(786,4026925088),(788,63779392733266),(789,1080993118353334442),(790,12765628834200219279389),(791,481935743771099215),(792,1842027227269890082),(800,113259361722383),(801,7637848342013284106256),(812,1292580927314640918),(815,481918149437308975),(821,9187514494833447780466),(829,26391433527334),(832,72846304054465343981478002),(834,7890565457472423925014783756255249),(837,131953878859837),(841,25841274978329),(851,1425454),(852,463901001343385614),(856,463901001410535438),(871,103366643867762),(874,409868250168680467),(878,8080367507011749019670),(880,1062978720179503218),(882,8043744286519219970071),(883,121510330515570),(892,96768433111086),(895,1040432681274695731),(897,986407080079966322),(899,1441283832623267872),(903,32438948700186),(905,1017933926738837618),(906,9003029041347177382002),(907,125359158403281),(908,113813011112078),(909,3383583),(910,1117005966949474319),(911,50032946708506),(912,56220806644775441016283158),(913,69520134538887693346340978),(915,1058459725644046478),(916,32989308600346),(917,8338914727845095194738),(919,91282533294896190184472590),(921,6174670880),(922,409860003831472150),(923,837770147146154099),(924,409860004838113311),(925,842273197621723251),(926,86446239720617418101612566),(927,708167595791243854139286085654),(928,120402764980251),(929,72538648572195291275821096),(930,1099002566443196530),(931,1040449725315760270),(932,1058466873409683663),(933,203417369329699),(934,1085463728604979342),(935,990912328974811250),(936,8523422700980246069390),(937,8412692695292820635790),(939,1035945575932575886),(940,1058448728514674830),(941,11142297321521979711530),(942,842274297670320242),(943,1121511768487010418),(944,5905842205),(945,2482463),(946,990895283591422100),(947,1017928976990388338),(948,10551947470165694996494),(949,120410953048178),(950,11142315338119512449038),(951,986407080079573106),(953,30789479956497),(954,4026990624),(955,265738769112760346),(956,1044962122311065775),(958,10551893420373096783894),(959,3514721),(960,194067829227552),(961,3481935),(962,481935193209561117),(963,48384350666774),(964,16107405345),(965,3416379),(966,1292566082363932698),(967,963883580156223566),(968,1040449725382910154),(969,11812593830),(970,8412701704137785655410),(971,8043618171432110120982),(972,13283268113553609736232),(973,1017916332539568242),(974,12322888959833724805134),(975,1121520564311597170),(976,3416445),(977,12617998514),(979,130872972157180921396854798),(980,1058472919582457970),(981,3416411),(982,23879015370789649801011222),(983,13960339654),(984,1040432130981970062),(985,1040443126635159694),(986,7896143326083057901743),(987,1058470169864003759),(988,1099007517198532722),(989,8523382168583667310797),(990,6863017558368448749683),(991,986406527706718322),(992,131957301846188),(993,131955691233424),(994,62871558931740610635374734),(995,842273747041992818),(996,113812741693455),(997,102816753819802),(999,6863013051470286495859),(1000,1058473471284396146),(1001,2170465435547780508135207559380998),(1002,11142315338119445266446),(1003,136349642858551),(1004,1117021362932006955),(1005,1085492868750647503),(1006,15772434587),(1008,15772434575),(1009,103915594293390),(1010,96218677321870),(1011,11585073225236054728730),(1014,131951059410991),(1015,131953073455153),(1016,1035946125889749142),(1017,119861331779699),(1018,13960339611),(1019,8412710711340798935190),(1020,517973337956999210),(1021,120410617782426),(1022,4243233054552609906714),(1023,8855495615104014434446),(1024,103916332548273),(1026,119311374598343),(1028,1585317101915709472),(1029,3959881760),(1031,6715263390866586460175),(1032,6715398548333900587023),(1033,10551803340134145040398),(1034,8855495628299160641650),(1035,124807925784691),(1036,127005875363889),(1037,100954161428869262558674958),(1040,6107578442),(1043,14765744338),(1044,175925618802717),(1047,68916852234211894783967389),(1048,1040449725517127830),(1049,6107627552),(1050,8486322008206566809616),(1053,1085494518957400233),(1054,14631010397),(1056,12482723873),(1058,13960339627),(1059,287),(1062,8486331036855090659496),(1064,1121523315976364201),(1066,8560329705974331457736),(1068,132502896590993),(1069,129207784571087),(1070,1117024664621220021),(1072,11878760480),(1076,120410617757883),(1077,1040450275608510671),(1080,1080993118353457354),(1082,1666430276203339874),(1083,252563344724350999822212415494),(1084,842273747780182166),(1086,118761684885527),(1087,517964540790104090),(1090,1121523315976626377),(1092,14905419605058649391138),(1095,1117021358166696035),(1096,1085496717980950733),(1097,129207382007965),(1098,118761685434439),(1100,129207382007995),(1102,127008761258150),(1103,136355885252797),(1104,3758489632),(1107,8412701700842472407194),(1110,1026942225773822109),(1111,8560329705972183711912),(1113,1121523315238314134),(1114,12618090908207934595091),(1115,1121521666105204940),(1116,1121521666105114775),(1117,175925820325920),(1119,175925820260384),(1120,986402681496395916),(1127,1044962122311327951),(1128,1058466323519676623),(1130,1040449725382910150),(1131,127008023118031),(1132,8412701696994047139994),(1133,1666395090622799925),(1134,10551749296938616569873),(1135,1040450275608486038),(1136,26297162157928485549760526),(1137,10551929453568162258958),(1138,72845455256526777952116878),(1140,129758144340138),(1143,12765664863547799822362),(1145,1630397080533745738),(1148,1414162721406165018),(1152,11812593819),(1154,1950089428668301334),(1155,132506923163803),(1156,103366643802266),(1158,123615100291544634567647238),(1159,1711543786435682336),(1160,14315123789751940145186),(1161,122407096840658888262115334),(1163,14905419600110645796898),(1164,102816485294234),(1165,1058449279075868826),(1167,113813011087535),(1169,9150666051479267508390),(1173,175934545469472),(1175,343),(1176,8412701705241055846598),(1177,1974302),(1178,30),(1179,129208119345182),(1180,121509928083611),(1182,47834259308566),(1183,103915862720668),(1184,103915862761628),(1185,8412701699742960402574),(1192,1040432681274695830),(1193,1040455772025569454),(1194,131957301944492),(1195,1040455773166624934),(1196,391843406298734618),(1197,8523413693780991590574),(1198,11031603344631304355874),(1199,14351864157160289329175),(1200,63779392602162),(1201,1117019163639275559),(1202,1044962121573064870),(1203,8855495625550381531290),(1204,1040450275608436886),(1206,6107562016),(1209,129207784546474),(1211,1026924631440031901),(1212,7018293144695921571928420030791706),(1214,12617969311018801094687),(1215,131953878859803),(1216,1085496717980573866),(1218,96768768688283),(1219,1080993118353318063),(1222,101716571013289),(1224,842269349196808334),(1225,131955220422673),(1226,981886983817895994),(1228,129204428857489),(1230,5368971293),(1233,32438814507037),(1234,463919145969901590),(1235,1121523315976298665),(1238,109412682432649),(1239,1179681),(1240,927841582420713487),(1241,129208053096635),(1242,1080907344432594966),(1243,136351522848936),(1244,1058472370632253582),(1245,8634098664021563957402),(1246,13355924648408021327914),(1250,124806650757288),(1251,120958829625377),(1253,111613048217770),(1254,123615100178952994213257234),(1256,68915671624569631903293594),(1260,1040432681274720431),(1265,8633913996085943459883),(1270,11437373169657520111647),(1274,1966113),(1275,1824012830908153922),(1276,1837523629790265410),(1278,747805852612901954708832616486),(1279,127005875372207),(1280,6863017558368784269427),(1282,129206576603281),(1283,842270998262923325),(1285,113811266068650),(1286,1753174),(1289,1085496717511073962),(1292,122406174417886809864421391),(1295,13208332681419566997542),(1296,15054155509445018583078),(1297,7261357683982152086525294183497762),(1300,2028404384168196360188290884845583),(1301,103366643802269),(1302,8412557571358597644445),(1304,222849156487367541195838472198),(1305,91276150149420264703877134),(1306,96768164479022),(1311,16644276317),(1313,131955220938833),(1315,1002758937318736161087940681743),(1319,136351656902713),(1320,8486340044054076768371),(1321,1085496717980688557),(1324,16107405373),(1325,1080983767805583387),(1331,6493974569610130817105),(1335,166029410197518),(1341,1026919682966642856),(1343,74962256293718160368320680),(1344,11585672299652530274351),(1345,1080992565912002603),(1346,1245217),(1347,131953476337832),(1349,16107405405),(1354,129207784521915),(1357,1040455771018895529),(1360,8892357580805170086086),(1361,13892804689),(1362,126458200187035),(1363,104580717400684026562592794),(1365,132506923425937),(1366,109412029908202684592807978),(1368,1085481322938507406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561499,get4 s2561499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70402982371415 0x1bd20e0c46b12b6 0xc344d786cb081a 0x50c1e5891f0a56) (w 0x7063d783750382 0x50e39d895b0285 0x1740a180ff0f2d 0x1f0c02783630052)) (q (w 0x20c04e87af0382 0x11ac0e4801306fe 0x15941db83bb027a 0x6b412883d907ba) (w 0x14c11b81cc827b 0x1cfc02e873c8287 0x40400c836280bb 0x6dc4ca40dd81ba))) (q (q (w 0x2dc07980ed075e 0x174077821d01ba 0x376010843c80bb 0x11642a285df00ba) (w 0x20c04e81430d4e 0xedc1dd81c906fe 0x6b41ec83dd0aca 0x1760098251027a)) (q (w 0x11d4059802b0421 0x271c205803906c6 0x15941dd83b700ba 0xf741ec80130106) (w 0x1760e48251035a 0x11431f8835073d 0xf2c3538811007e 0x11d4205859704ea)))) (q (q (q (w 0x13cc14840ed8876 0x162c0158305119e 0x3ce46a847d06c6 0x1fbc20484f3140d) (w 0xe4029802312b6 0x3741cb827b01e6 0xf64041856b01da 0xf7402e83970392)) (q (w 0x11ea06ec01304a2 0x5a076c28f0526 0xbbc14240178106 0x102c01c817b059a) (w 0xe5c1b2836f023a 0x20c06e8017023a 0xf7402e81c9035a 0x1154166401784a2))) (q (q (w 0x13c0ba831b003e 0x3bc4d7811d06de 0xf74009809d002e 0x4e128805d072e) (w 0x1d4a00bc1d51345 0x17608e83db07f2 0xff206ec11d0599 0x47409240f3823a)) (q (w 0x49608e88b68203 0x22b209ec11d0e2d 0x4744984143823a 0x6b608e875082f7) (w 0x250a0dbc11d114d 0x4743ed41c1823a 0x87608e89d08393 0x1e52128c11d0fed))))) (q (q (q (q (w 0x47446c4285823a 0xa5e08e8aa08513 0x20ba0dcc11d0371 0x4744bb429d823a) (w 0xc1608e8a7a859b 0x182218dc11d06dd 0x474516435d823a 0x56e08e815a86df)) (q (w 0x92a1b9c11d1171 0x474224424b823a 0x17e08e805e871b 0xc2218cc11d0631) (w 0x4742114309823a 0xb6608e82d8873b 0x13921cfc11d0d01 0x4740ee43a1823a))) (q (q (w 0x47608e832a83bb 0x24f41d380750725 0x11d402382d7134a 0x18c415940758816) (w 0xe4e24789ae8657 0x237a1d1c23f1141 0x1b4a1d6c86b0026 0x4941d643af8a56)) (q (w 0x22ec16d88be8777 0x234414b42db8536 0x3741e084788787 0x11942ca889109ea) (w 0xeb417383c287b3 0x171441343c38646 0x1b421edc39b0a72 0x4f43c843af875e)))) (q (q (q (w 0x824457413d875a 0x6721f1c4650236 0x11943e883e30a32 0xebc04289cc87c7) (w 0x10361ca80dc87fb 0x184c4c889190201 0x103412841838306 0x10de3c680e68847)) (q (w 0x27b221ec0fd07a1 0x165c2d182490706 0x1f421c1c3af0ace 0x97c4054449893e) (w 0xb9c2e58a0c88ab 0xc244b44479859e 0x21741f1447b81ba 0x46c53f448f841e))) (q (q (w 0xcfc0c2848f0a1a 0xe5c23d82c312e6 0xf82247c4650ece 0xc26184847b072e) (w 0x131c19f8a95091d 0xea219fc30908ca 0xe9403083a98852 0xab41f18a9b02c2)) (q (w 0x11943f0850d0202 0xdf20b0c9370d4e 0x1b7c02481bf0ec6 0x227c11a83a50eca) (w 0x82449184f7024e 0xcfc49b81610236 0x7400786a7098e 0x61c370834310b6)))))) (q (q (q (q (q (w 0x9c015818502fe 0xc244b98165058e 0x1e7c080402b88ca 0x24da0b0c46510a2) (w 0x55403080670752 0x1f84080844902a2 0xbfc361406788ca 0x3d405b83bf06ee)) (q (w 0x8a449b883d01fe 0xdfc03384b309ee 0x131c1a181610ece 0x6b400784b50d4e) (w 0xc840c2817f030e 0x5943ee87e1003a 0xac232830912e6 0x119418489730ed6))) (q (q (w 0xe8c35a818e8057 0x114c02481bd021e 0xebc1c485430876 0x5461d7895e80cf) (w 0x28340aac0830359 0x1140da838282c3 0x25c205843b1142 0x3ac52380e682ff)) (q (w 0x1c43b4229875e 0x11d449e83ed017a 0xebc1c384a10816 0x45450f869e846b) (w 0x7b43ba42ad821e 0xe4059818283db 0x28120c1c8e30b46 0x13c18142c78636)))) (q (q (q (w 0xbfe1b1835b07be 0x55a181c3111041 0x259a0abc3ad07fe 0x61c3d484650052) (w 0x3a42a485268613 0xc86348878914b2 0x344487833903cd 0x156452c86a10642)) (q (w 0x20a40a4855f0f42 0x1c6c2d287070cea 0xc840cb869101d2 0x3a438d85a50e0e) (w 0x6cc40940d18d22 0x11640bc87290a8a 0x1a2c33a86c90d22 0x65e05981798f12))) (q (q (w 0x175a0f3c1fd0e1d 0x151c15a82b30292 0x28ac35343218b5a 0x1e1c1a885e88673) (w 0x1f54514867a867f 0xd0e1d783890a86 0x1c2a1a8c97f01a1 0xebc3e9437788be)) (q (w 0xea61d7853486fb 0x14f21f1c3af0a75 0xebc2284449875e 0x11ee1d7856e88a3) (w 0x14ca247c3af0a5d 0xebc1114495875e 0x125e1d784968447 0x243225ac3af1225))))) (q (q (q (q (w 0xebc0b744c7875e 0x4ae1d7812a82df 0x27e2267c3af13ed 0xebc50c44db875e) (w 0x13d61d7859a89cb 0x28c20f5c3af03d5 0xebc03944f7875e 0x63e1d7818e80e7)) (q (w 0x6ea1f9c3af07e5 0xebc0fa41bb875e 0xb061d782c083eb 0x12a286c3af0b6d) (w 0xebc23f404b875e 0x69e1d781a688ff 0x167a25ec3af0979 0xebc0ca4519875e))) (q (q (w 0x149e1d78684832b 0x9c2210c3af0841 0xebc0cc4271875e 0x1d61d780748333) (w 0x1a9c06c89050875 0x3143e343af8d7a 0x14ce06582848a5f 0x1a9c48c81dd0f7d)) (q (w 0x19341ef82cf0f5a 0x27d404e803d01e6 0x107c3e386df0d22 0x20c3b5830d064a) (w 0x14cc20e84190ff6 0x72a01ec39b0196 0x88a299c6a7039e 0xbe421288210956)))) (q (q (q (w 0x117418c870b1066 0x17d406c84850906 0x115c06086a70f42 0x37435e83cb065a) (w 0xeb417081030e0a 0xf437986fb069a 0x1c2a17cc2cf13ea 0x1bcc175802b0606)) (q (w 0xe5c17c86df007a 0xbae1f083e506fe 0x1c2c11181870261 0x18bc3d0830d061e) (w 0xdfc37d84571042 0xbac1778833084a 0xbe436f89f50de6 0xf941f0837f072e))) (q (q (w 0x20cc3794131807a 0x4c41f489f5007a 0xd3408183ca8263 0x13ec16785528447) (w 0x9241ff81f307be 0x1c442a085f50cc2 0xebc06c80c104be 0x20c38282230d4e)) (q (w 0x40c35e81310026 0xffc3884223869a 0x1c42175c223075a 0x13e409389650a26) (w 0x9142a081f3048e 0x198412f83ad0182 0x4c4009808305d6 0x88c1a681030d7a))))))) (q (q (q (q (q (q (w 0x109414984868447 0x2f40238909091e 0x1bec073840b0166 0x1b7c04186f30d42) (w 0x11642a282230d22 0x10ec2d684570f42 0xf64fa8131007a 0x4c404189f51369)) (q (w 0x88c36f803d0d4e 0xeb43f98830807b 0x2cc06381788263 0xd340818325083a) (w 0x36c0cb86a68447 0xe6c1a68103018e 0x65c0e4835e832f 0x65e1cc83250042))) (q (q (w 0x18d433886670979 0x1b1434c84bc85d7 0xbac2d982f98c7a 0x19fc00b866485d7) (w 0x1a9c07f82eb0c6e 0xbae0ea84b8802f 0xc0e35386370cfe 0x193a187ca330569)) (q (w 0x3a218cc1d50a56 0x15142d68583061e 0xbe4187c4590876 0xd3408183030632) (w 0xe402981230d4e 0xbe6192838b0382 0x2a14091831b0f89 0x3bc07f838d135e)))) (q (q (q (w 0x1840cd81888607 0xbc180802d1182 0x13c18d82c702ea 0xc940e0402d864a) (w 0x10ec28586908313 0x62401c80530d4e 0xbe41a68103005a 0xb6192841d0732)) (q (w 0x40c01c8053002d 0xb40c4804f069a 0x1fbc541857e802f 0x7043538039009e) (w 0x1ed407a83450bb6 0x5c0db838d01ba 0xbe4284834d0206 0x106c20e83990606))) (q (q (w 0xc9438c4017864a 0x209a016c0170042 0x66e00b81971272 0x1ffc19b83f50061) (w 0x94404d810909ae 0x119c4dc82e30976 0x9c0cd80dd0b8a 0x209c01683250042)) (q (w 0xc600b8197018e 0x9c3d882230d4d 0x5c0cb80210062 0xc429582728063) (w 0x3741e084f903e6 0x3fc016835f0682 0x31c0108197104e 0xc941a68103002e))))) (q (q (q (q (w 0xb607b867e802f 0x1b1435384bd0cfd 0xd7a016c02d0d32 0x14c3bc879309ba) (w 0xb431e40318276 0x5c23580310716 0x26bc175402d864a 0xc9401886a70716)) (q (w 0x3de016801708d6 0x24506803b0741 0x255c44e8635001a 0x245c09380b507c6) (w 0xe43b687d50c6e 0x160c1c586470c72 0xfb4267400d8876 0xad439985e9122e))) (q (q (w 0xd7c3218365135e 0x7e4100800d06c6 0xdec32f816d0b4a 0x18e4323864b0536) (w 0x1a9c23e838b01ee 0xc9400b846b0062 0xed40bd400d805a 0xb617383ad04f6)) (q (w 0x5c01683130019 0xf1c55283c4801b 0x1cba018c017064a 0xee353863703aa) (w 0x26bc075808314a1 0x10ec2a285830076 0x5c01c805308b2 0x28fa01dc00d0716)))) (q (q (q (w 0xe8408287330a56 0xd7c1b281c9072a 0xc450683710716 0xc601d8325001a) (w 0x250408c84a50999 0x108c1478291127e 0x70400981430046 0x21a4295841b06e2)) (q (w 0x3401883130196 0x18d2006c017064a 0x1992018c63d0a52 0xc4116867f0a52) (w 0x4141b286a7097e 0x1fd406d850701ea 0xc4c1e280b3018e 0x341ae8469005a))) (q (q (w 0x3600b83250716 0x5e2016c8611201 0xb435380b3001a 0x1932016c0ff01ea) (w 0x1a44364867501e2 0x13c02986a70fda 0x7c2018c00d0072 0xc941e2403b8f9e)) (q (w 0x10740098a5081e3 0x70207bc017064a 0xb6192802d0062 0xc94018c0530381) (w 0xbfa084c02d018e 0xc941d082c305c2 0x3de06380f682f3 0xb406380f1002d)))))) (q (q (q (q (q (w 0x384113821281e3 0x55c0af810d04a6 0x224c009846b119e 0x4f40bc804f0032) (w 0x3dc0788747075a 0xc9401680c70212 0x3b200bc00d002e 0x70402780230246)) (q (w 0x5c0658325001a 0xc9400b80cb0062 0x32c07f8032801b 0x5e48081cf018e) (w 0xb604b86590b45 0xc9402980170381 0xc60918188802f 0x106c20f823106b5))) (q (q (w 0x1c1a019c031064a 0x1a9c21d85ad0fda 0x5c0188189009e 0x151c2958a80809f) (w 0xe3402782110876 0x11a41ae803305c2 0x1a9c006841b027a 0x14240c48023002e)) (q (w 0xe42b94023864a 0x238435f40338d7a 0xcc14b82cf0a56 0x283401881890072) (w 0x106c1db837f0046 0x24d40068325083a 0xe2c08287328047 0x107c107811f0f82)))) (q (q (q (w 0x92c1b2874f0dce 0x12ec17189b908d2 0x9c006832506ba 0x8c0658021018e) (w 0xce4ce86648063 0x192c41a860b0c91 0x11642a2803311ba 0x1d5c16783650e56)) (q (w 0xe2c1b1810506be 0x31c059800d064a 0x119c01180cb0042 0xce00b86a70062) (w 0x204432587fd0c79 0x11642a280e911ba 0x2044074404f8d4e 0x11643908545012e))) (q (q (w 0x34027872b141a 0x8c06580c70166 0x5c353803108ce 0x1aac0e789a2809f) (w 0xc0404b80610cd2 0xc6c0ba847505da 0x1cac50687670732 0x8406380b3064a)) (q (w 0xc4233804f0036 0x6e00680230196 0x1aaa027c0970d79 0x2cc4f1866911f2) (w 0x32c21d8547018e 0x1a9c018800d0046 0x1ff43644061802e 0x1b1c0f3867281c3))))) (q (q (q (q (w 0x2cc00d806101c2 0xcc00b86a7018e 0x6e01180cb0062 0x922018c0c701fd) (w 0x1e2400d406183fe 0x8c06380330d22 0xc601880228037 0x1a3c25d84bf0a51)) (q (w 0x2cc00b86a70ffa 0xc41af8365004e 0x84192800d0cfa 0x32c33f80c70cca) (w 0xa640b640338046 0x199433f80330172 0x31c05980170d4e 0xce011801b0196))) (q (q (w 0x19a4355829f0e51 0x5c4ac86a713c6 0xc406580c70166 0x6c3a38a0d0066) (w 0x340118021064a 0x1d2420f8446802f 0x2cc04b802d06fe 0xd7c1b28363059e)) (q (w 0x1d1c50680330062 0x8c0108325002e 0x14a4355401b8036 0x12ec25f801b0cd2) (w 0xd7c1b28031002e 0x9c06380210196 0x36192800d0046 0x5ba00bc39b0831)))) (q (q (q (w 0xc444de84af0322 0x8e21585d08037 0x10ea013c0c70511 0xccc07e402d831e) (w 0xcfc205403185e2 0x4ec028874c8067 0x167411e847481c3 0x3c6247853681db)) (q (w 0x3de15381950c49 0x1cca07ec22512a1 0x171c1b383550662 0x2f4247410588b2) (w 0x43604283e28213 0x153208fc81b0de5 0x140c0238123892a 0x12542dd413d8ed2))) (q (q (w 0x6b402e83ac82bf 0x5be17280dc80bb 0x14e20bac31f0511 0x564182417988ce) (w 0xf7a0acc1cb039a 0x144353417b872e 0x113c14d816c8313 0x65642c86a68323)) (q (w 0x65e2da852b13e9 0x66e13784a30455 0x4fe23a887d027d 0x6de1d485c10629) (w 0x14341e982f10595 0x131a0e0c43109b6 0x2f423a41cb808e 0x77e0ef86a683cf)))))))) (q (q (q (q (q (q (q (w 0x7b20f8c9910d4d 0xec435341ff8536 0x1a7403a86ee8403 0x60e0c186a6841f) (w 0x10f2108c8150d4d 0x175417880070666 0x1e1c23a840b0a9e 0x1a7437685e908b2)) (q (w 0x1a6c01842138942 0xcc2a785e90db2 0xf4423a840b000e 0x1412018c4590baa) (w 0xc41e942238732 0x12a018c4590baa 0x15c42104007800e 0x175430f82f100d2))) (q (q (w 0x1a622c854f0bd2 0x13c41b481e90591 0x17a404a85d30f06 0x269406083890a9e) (w 0x254224422585ae 0x8d438f850d0122 0x169416d406980d2 0x89e22b878b06f6)) (q (w 0x18343a584df00d1 0x8d2115c38708ae 0x138c3a5822b012e 0x28341c384570c1a) (w 0x8b62d189788457 0x238a118c15912a1 0x11642a286bf0e3a 0x299a125c695141a)))) (q (q (q (w 0x107c0a183cf0022 0x25c06a4011820e 0x1c2403a86e284a3 0x74419042738d46) (w 0x17ca14bc43b0513 0x8c214fc4630892 0xd1a07ec13b01fa 0x1c72118c733069e)) (q (w 0x3f2163c0390e9a 0x11d407480830072 0x1b2a165c4590a8a 0x206425c42db817e) (w 0x3a4212823085c3 0xb6c118c4590a8a 0xd5a16dc4570f56 0xb6c37a42e387d2))) (q (q (w 0x17ac11742db8b6a 0x227417484650056 0x119409d839f0926 0x20c1c88408845f) (w 0xbae09d828d058e 0xbb635f829b0fcd 0x1bfa178c0830519 0x1e2c2df82a304b2)) (q (w 0x27fa151c5030abe 0xbc415142f983ca 0x552151c0bf0536 0x1d2c03441558072) (w 0x6b450684e3070e 0x17bc30680830072 0x2fc23e84570e6a 0xb2c0f186a685e3))))) (q (q (q (q (w 0x1b2a0f1c2db0676 0x78e0f182db05e2 0x1b2c39a81550bdd 0x11f40f186e30456) (w 0xa8c353415585b6 0xb6c37141e38e72 0x14c11b87b08457 0x78e0f186ca846f)) (q (w 0x293c41880830b7d 0xdb40e480f3072e 0x55436583ad11ae 0x28320aac1e30456) (w 0x5560aa86cb00ca 0x1bd20e4c2e7046d 0x5b4227415582aa 0x384353829b1556))) (q (q (w 0x26bc2268841017e 0x3860aa82db05fa 0x134a0c8c1910d4d 0x64402881e511ca) (w 0x3fc1ba80ef1556 0xbf442080bf01c2 0x55422689af05b6 0x3860c287b080a3)) (q (w 0x3be0e382cb0d4d 0x2fc22c85df0461 0x146028871082ab 0x187207ec0fd0d4d) (w 0x3bc02080f90e82 0x11642e386c10c7a 0x3e609d87368083 0x20c205803901c1)))) (q (q (q (w 0x754327419181f2 0x6443538641061e 0xf3a020c0510082 0x11fa0c8c3670862) (w 0x98429f81e387e6 0x245c2d4422b8322 0x8c613182610266 0x1dfc0c8827108fd)) (q (w 0x15dc11888bb0b56 0x21c1fe849507c6 0x8ac13242318536 0x243a138c1f9046f) (w 0x99428081f909d6 0x74c0e888bb0462 0x1a9c2298049061e 0x3bc05980bb05f2))) (q (q (w 0x11f438086a30dc6 0x186c21d85ad0472 0x1b2c22b860d06f6 0x149a020c0510082) (w 0xf8c2be42a382a2 0x159c2e382e28597 0xb6e21d84590bd2 0x89a125c36b0496)) (q (w 0xb8e35f87010952 0x8fc2c1815102cd 0xb8c229843b0eea 0x1a8c37186bf0536) (w 0x14b402086cb0e02 0x14c401780628083 0x75419487e10c9e 0xbec09385a9039e)))))) (q (q (q (q (q (w 0x37424c889d0b72 0x119441d88910a3a 0x2cc077402f87b2 0x1a9c14d8049005e) (w 0x10402886cb045e 0x131c0c8850c805f 0xdec23a80470bca 0x1a8c019c40b0066)) (q (w 0xbc031c2510e02 0x10402883d9141a 0x34371852d0d96 0x1a9a017c0fb00a2) (w 0x151c0e789ff1502 0xbc07a843b0c4a 0x19dc05a82ec8083 0x104365843b0a8e))) (q (q (w 0x1c3402487d48083 0x10ec2c186cb0dc6 0x22743bc81270d4e 0x1b8a0b3c46b0932) (w 0x59c50686cb00c6 0x1c44017846b0c0a 0x16d402880410286 0x10640ba840c8083)) (q (w 0x240914167818e 0x5d61ee87368247 0x159c075808301f1 0x105c18683590b92) (w 0x2cc16782c702ea 0x8be17584930276 0x16942f2822b1175 0x1f54118812284a3)))) (q (q (q (w 0x8bc353804908a6 0x1c34077829b0176 0x11f438086a30dc6 0x10ec2c1823908d6) (w 0xbc0288041078e 0x48e286847e8083 0x644072822f88a2 0x1a8c37180ef0066)) (q (w 0x15141bd85e50e02 0x10450682c788b2 0x15c12540418d96 0x52412d816b0b0e) (w 0xa6c45d865f0bfe 0x1b2c35f81fd03ea 0x1c3437187010d46 0x104017837b0b4a))) (q (q (w 0x15e1b582da8083 0x109a020c0410e21 0x10cc14681a70106 0x102125c29b016a) (w 0x34028404181f6 0xdac20a40418082 0xa36371864f0e3a 0x1f6402482970afd)) (q (w 0xa6c14682f90d4e 0x1b2c3808a0d0736 0x1b2a14bc6e30472 0x1042da8297058e) (w 0x342968051005e 0x3b4052429780a2 0xdec2d280b50532 0x5c00f8010814b))))) (q (q (q (q (w 0x3b40a780b30a12 0xe6c146829b1176 0x73c1bd85e50b4a 0x1b8c38086a303ea) (w 0x2832008c0a50cee 0x104028801100c6 0xa5c35f86cb0b6a 0x2cc00b40118dc6)) (q (w 0x20c2a78475083e 0xeb41cd83e91062 0xcd424b401f80a2 0xa6c399806b0a4a) (w 0x14fa031c37b0c36 0x10c40e0849704aa 0x1b741f683eb00c6 0x1754059825d04b6))) (q (q (w 0x11d413b85e50c36 0x18e04b837b08b2 0x1a8c380801f141a 0x1afc017870d0d96) (w 0x16d414b801100a2 0x107c0d340118082 0x19d44bf88271026 0x7e02486a10df6)) (q (w 0x2832020c09301d5 0x72c23a4051850a 0xa6c144414f8816 0x1b2437d8a830972) (w 0x1a9a0e0c6a70876 0x55437141c5838a 0x2620e5c6cb0dea 0x152c4b0427788d2)))) (q (q (q (w 0x99428081f9121e 0x71c0e880b30456 0x12e40a482770d4e 0x1c0435186e31176) (w 0xdec30d85e50b4a 0x54448842778472 0x12e4113825b08a6 0x1c0435186bf1176)) (q (w 0x9dc371837b0b4a 0x4425481cb0d96 0x163405f818a8397 0xa6c006818b8dea) (w 0x13a20e5c1cb0d96 0x1a8c380825504e2 0x5ac26184b0844f 0x8ac280826482d7))) (q (q (w 0x89e3518701044e 0x2ec0fc812b0685 0x1a9c3ec816d0cbe 0x7e638686a30e02) (w 0x89c12ac00d0dc5 0x524060860f0472 0x89e25c829b0eea 0x96c29b82a30b0d)) (q (w 0x7e40d782270d7e 0x186c300814902d6 0x62c3ba85450efe 0xdec22f84570972) (w 0x1a8c384870d08b2 0x72c365829b0e02 0x21c086418b8022 0x20c04b8050821b))))))) (q (q (q (q (q (q (w 0x1a9c0f2899880a3 0x1bd418380490e3a 0x62c3658711069a 0x1afc07687748397) (w 0x179c55183ce83cb 0x1bd42c6855d0002 0x72c37186cb0536 0x1bd405f81e50316)) (q (w 0x72e00886cb0536 0x1bd20fcc2a50c49 0xa6c0f680bf817e 0xfa409f42278d96) (w 0x1aca09fc4251066 0x1bc002804b027a 0x3a40b680ed0226 0x2fc0ec84750b3a))) (q (q (w 0xa6c45d8a4f0146 0x11642a283c70d96 0x72c1bd85a50e1a 0x1943594005844e) (w 0x283436580bf0b46 0x89c22c8545000a 0xd6419781b6800b 0xca40bc404b8f3a)) (q (w 0x142400b8677086a 0x12a032c0b30736 0x9cc16b80e5012a 0x1a8c22c85c70dc6) (w 0xcd4286404b8e12 0x1144035854f0e66 0x17c20d8039083e 0x101c254804b0646)))) (q (q (q (w 0x11642a280bb0166 0x1432025c6a30e02 0x64416480e508a2 0xdec2f286e304e6) (w 0x1c0422c85d50a8a 0xdfc00687090d46 0x12c233851d0a72 0x19450680b3080e)) (q (w 0x11c4291404b816a 0x44025406588e6 0x12e36580050316 0x85c0a4818d046d) (w 0x16942f2827d117e 0x10dc2af871b0f16 0x1c0414d80e70326 0x20c3f840a38d46))) (q (q (w 0xe6c11c834d0146 0x19410140a384aa 0x186c0488217031a 0x11d42ce87290292) (w 0x283425c837b0eea 0x1b2c14d804b0146 0x140c580110472 0xa6c02581e4800b)) (q (w 0x3a2002c0050d96 0xe402f4011834e 0x3ec002404b8166 0x63a051c52b000b) (w 0x280205ac58314de 0x73c2fe8039081e 0x3e4041879301c2 0x11ac3bc40bf8276))))) (q (q (q (q (w 0xa6c06740bf817e 0x3e621486c90d7a 0x1bcc36481550dbd 0x1060238040827b) (w 0x2da09ec0a30279 0x56a05bc0b301be 0x1b2206fc1dd0692 0x4433a41558146)) (q (w 0xd420b6c97f0023 0x3420bcc41f0286 0x59c0c5c97f1516 0x5e624e84a902f2) (w 0xe402480e10d4d 0x3820bcc00502f2 0x13f40cc404d809a 0x9343be851b0e36))) (q (q (w 0xb9445984910106 0x12a420f814307f6 0x13602680be81c3 0x224c01382ef01c1) (w 0x48402486610316 0x1bec194804d0d4e 0x28c0bc80050952 0xe43d94027827a)) (q (w 0x31c0a18409082e 0x1e4c0418675039e 0x1bec39b829b0496 0x5d409d849d0d42) (w 0x14235813b0926 0x107c0a1816c809b 0x4205fc6fb0d42 0x1bec350897f1516)))) (q (q (q (w 0x21604282308023 0x127405f81670021 0x1343538049000a 0x4f40aa80a3004e) (w 0x1df438d82508023 0x15fc04281d303a2 0x1bec54186610536 0x12423e82390d42)) (q (w 0x11ac3bc86a70242 0x55400280270022 0x131c09140118146 0x1bec0198191012a) (w 0xdec2f280278d42 0x5540088a0d01de 0x4605186df0146 0xb0c16283fb0371))) (q (q (w 0x1e7c194819c8067 0x702026c46510a2 0x14026852b05c2 0x4f40aa80110472) (w 0x13628682248023 0x182a042c26d0f79 0x153c38583e9112a 0x53410f8742817f)) (q (w 0x10bc0b584e705a6 0x182c01184b91176 0xdec2d2870b08be 0x49c05f80c10c1e) (w 0x1fc439b809906fe 0x11a4082840b0106 0x76c27a8584817f 0x22ec0b581ed0292)))))) (q (q (q (q (q (w 0x1c2c22f829b0972 0x15c1bd85a50d42 0x6bc05f80470132 0x1c1422b860108d2) (w 0x4f400880a30d92 0x1984043851880af 0xc3c0e981d10df6 0x1240e3845314de)) (q (w 0x160c02b86a70436 0x141bd843b0b4a 0x15e00880a30d92 0x25426386fb0099) (w 0x1514082840b01d2 0x194026408788b2 0x11c224829b0322 0x179416b88b5010e))) (q (q (w 0x11642ea837b0c36 0x3042fa82ad0e0a 0x28c3648057141a 0x28c36f40478022) (w 0x37a023c047009b 0x1054521839b0ac2 0x11c09e839b0a56 0x93c0e64057800a)) (q (w 0x11dc23387130ed6 0x106414287fb087e 0x104c01c839b0cd6 0x4436480570536) (w 0x1409e80470a56 0x179401380e880af 0x21e22c854506f6 0x1c1403a80e503fd)))) (q (q (q (w 0x21c06085f5055a 0x101c02b8a0d0d92 0x4f4023852b0022 0xb3c3814011800a) (w 0xc3404183730f5a 0xe6c20e82850ff6 0x14ac063801e80af 0x7e06b839b00ae)) (q (w 0x7c506852b010d 0x44353804901ae 0x13409e8047000a 0x7e37d81f48023) (w 0x44023c0a30d79 0x63405d80f0809b 0x17fc067825d04b6 0x1bec00f829b1176))) (q (q (w 0x1041bd85a50d42 0x5540fe84590a8a 0x28c36f80a3009a 0x19d41ce8166803f) (w 0x14ac36480a50066 0x7c008813d0006 0x9c3644003800a 0xdec2f2809708ea)) (q (w 0x283405186bd0dbe 0x5ba001c0110006 0x9e1f083e5072a 0x11e420587c90bd1) (w 0xeb41fb827e8067 0x3cc013404d88fa 0x13a41d5838e804f 0x4fc377405789da))))) (q (q (q (q (w 0xe402f86de80eb 0x2cc028840b08a6 0x173c0798656810f 0xfa42a7841f0e92) (w 0x224506876f0736 0x71c23a85a30106 0x21e22c8545010e 0xb7204cc115053d)) (q (w 0x25c049808f02be 0x91c10b80728147 0x1ce09780450492 0x1ac40c683e30b31) (w 0x23c04980e50d52 0x39c03980ea814b 0x1d3a039c5670b2e 0x2ee3dd83170682))) (q (q (w 0x1a9a05fc72b1419 0x60435340c7830a 0x37e09d86a681af 0x1a9a070c1c30d4d) (w 0x4dc353405380a6 0x3c60bb86a681df 0x1a9a08ac7e30d4d 0x6bc39141238fca)) (q (w 0x4ee0d78614826f 0x254a09ec73b0d4d 0x6bc4ad4155835e 0x5b64c286a682d7) (w 0x1a9a0b7c98d0d4d 0x1ec435341758eb2 0x5e63bc86a682ef 0x1a9a0c0c1af1099)))) (q (q (q (w 0x6943534185923e 0x63e48486a68317 0x1a9a0c9c9070d4d 0x269c353419989b2) (w 0x6963db86a6833b 0x1a9a0d3c91b0d4d 0xa5435340a7814e 0x36e06d86a6835f)) (q (w 0x1a9a0adc15b0d4d 0x110c35341b793b2 0x7061e586a68373 0x1a9a0e1c9870d4d) (w 0x504353415d82ba 0x52e0a586a68283 0x1a9a03bc0770d4d 0x774353411d823a))) (q (q (w 0x73627086a68397 0x1a9a0ecc3930d4d 0x564353403b8076 0x21604286a682b3) (w 0x1a9a0edc7b30d4d 0x23bc50641c98392 0x16002869483bb 0x796239846d09d1)) (q (w 0xd740f6c0f90d21 0x1a420fac4690472 0x7d60fa801f803e 0x6ac035841f0749) (w 0x2cc25b862b097e 0xa6c2ff80cf02ca 0x7d4234884103fa 0x3b4025840a80d7))))))))) (q (q (q (q (q (q (q (q (w 0x96c0b8823d0d22 0x12e445d80650292 0x186c2d284a90536 0x12e21d854706f6) (w 0x22ec14d842901d9 0x12c348837b0b4a 0x264510404b8d92 0x1c1436f8041029e)) (q (w 0x44c06085f50ace 0x5c40fd823d0476 0x52421d854704b6 0x1942d288bb0972) (w 0x1a4414d837b0c36 0x1b24035804b0952 0x26639c86f28097 0x12c3648691010e))) (q (q (w 0x2082025c9f500d6 0x14ac002406b8576 0x1a52025c04b010f 0xf3a017c04b005e) (w 0x179430d82b503d6 0xc34840cf8b4a 0x3402589f50227 0x7b20a4c02f0a56)) (q (w 0xb3c49e414f8472 0x14ac0a4814e82e3 0x11940d74149805e 0x2e400686c90132) (w 0xc02581490952 0x12c0a484a90172 0xe017852b032e 0x3e200fc00d003d)))) (q (q (q (w 0x65c348801f0472 0xbe1bb8704803f 0x2fa025c3ff0759 0x1a84385842900c6) (w 0xa6c45d806501da 0x119c364801f0472 0xc1bd861b0b4a 0x18c21440b98d22)) (q (w 0x1943ba801f01da 0x1b2414d837b0c36 0x1a44001870b0d42 0x2e4330804b141a) (w 0x44c36484550a5a 0x1d6a001c9f50172 0x156a00fc16903a2 0x169415988a10542))) (q (q (w 0x12e06085f506f6 0x178a031c25d1445 0x90c12382a103a6 0xdec2d282b31142) (w 0xa032c43b0b2e 0x2e635e8003810e 0x343798429027d 0x3b600686f2817f)) (q (w 0x177c3ab830d091a 0x2fc50686c908b2 0x56a05fc69100a6 0x12b420140f9839a) (w 0x10a421285d90eee 0x1b24348870b0de6 0x343cf80f9039e 0x14b405f818b08ce))))) (q (q (q (q (w 0x6e405c40bf8172 0x100405840f9817e 0x9bc03e805900b6 0x27c182803b0636) (w 0x5dc51a80f1108a 0x11ac4ab808501fa 0x2e407c805301be 0x13201dc52d017e)) (q (w 0x10da026c3bb0586 0x2b405b80e301ea 0xcdc27782bd0152 0x200408e819d0d22) (w 0x6dc10481010396 0x36c00e809f04de 0x20c009816501e2 0x3f40bb8a3503b6))) (q (q (w 0x37c00681c90d92 0x14b401d80bf0172 0x14295819700a6 0x1404c8690800b) (w 0x1a4407d86c9001a 0x1a40728234800b 0x1604380048027 0x1600280110d21)) (q (w 0x1400180470cf9 0x6440f1400393ea 0xe0438002800b 0xa008c7610cd9) (w 0x704001401d84ea 0x11e4d980028077 0xa02cc13d0005 0x81c001405b81ae)))) (q (q (q (w 0x216105800280fb 0xa043c2a90005 0x61c001409982fa 0x2a60658002813f) (w 0xa056c0c90005 0xa3c00140b1818a 0x2e61488002816f 0x30a05fc01d02e5)) (q (w 0x83400140c3803a 0x3261558002818b 0xa065c7a30005 0x4dc00140d79132) (w 0x38e434800281b7 0xa07ac1750005 0x1f2c00140f983e2 0x44e10e800281fb))) (q (q (w 0xa08ec7450005 0x1d7400141379396 0x52600e89fc827b 0xa0a7c75f0005) (w 0x132c001415b8f36 0x5d600e84c482e7 0x155a0bbc01d09ed 0xc2c001417d803a)) (q (w 0xd601a8002830f 0xa0c5c18f0005 0xce4001418f84f2 0x6be36780028357) (w 0xa0dbca950005 0x69400141b98f8e 0x69e0d38002834b 0xa0e0c4450005)))))) (q (q (q (q (q (w 0xb3400141c9853a 0x29e05380028397 0xa0e6c36f0005 0x54c00141038206) (w 0x1fe03f800282a7 0xa0b1c1630005 0x21e400141db94a6 0x7b626a800283d7)) (q (w 0xa0cfc19f0005 0x145400141c38386 0x5760ae800283e3 0xa0a0c1410005) (w 0x52c00141f59232 0x1de03b80028297 0xa0ecc1d90005 0x14bc00141fb8422))) (q (q (w 0x7fe00e838283fb 0xa0bfc01d02fd 0xc2400141838306 0x10e02180028407) (w 0x6a001c03d0005 0x74052401b803a 0x29600e8218807b 0x192039c01d00e5)) (q (w 0x48c080401d803a 0x1c42c884ec80cb 0x192037c08f00de 0x19d2038c1f501f2) (w 0x2b435086fb01ee 0x3e64fa80590166 0xa091c0390389 0x168c34840f981f2)))) (q (q (q (w 0x238c0918248838b 0x1af42cb8567012e 0x2e40f9892b0d22 0x3dc3344123816e) (w 0x2b40e286970d6a 0x169450681230166 0x3e421d856706f6 0x3de05389f500b6)) (q (w 0x159c01c80e90d21 0x4d40a940f98876 0x223c384412384da 0x14ac02d8140826b) (w 0x1b7a07bc0a901ee 0x71638286f3155a 0x1af2027c04f0815 0x10ec2b38a0d0b46))) (q (q (w 0x7160e2870a840f 0x1b7c38580410035 0x70c09f80bd005e 0x180c21d856708d2) (w 0xd3c003401b8712 0x238c05e83bd07aa 0x28341168387012e 0x264c0e281110036)) (q (w 0x180c379896d084a 0x1af42b385d50bbe 0x70c21d84590712 0xc003c4690d22) (w 0x60a00dc0f70076 0x6c05eca0d108e 0x83c36b401b8d7a 0x10941c0862e8307))))) (q (q (q (q (w 0x1b7c38580411012 0xfb40c186a10df6 0xc50680970062 0x10ec1bd85670bca) (w 0x1c348801b0d7a 0x762003c0f70076 0x4fa003c00701f6 0x1bd40ae801b8166)) (q (w 0x3dc34a86bf017a 0x26ba018c0070a56 0x1c0638031032a 0xda4084847a8063) (w 0x2024225862f074e 0x1c34419896d0082 0x1c04351858d0dc6 0x179421d85670dea))) (q (q (w 0x1afc22c85df06f6 0xc401d80f70d2a 0x1e0cb80070a56 0x14b2018c4690331) (w 0x31c01881b90326 0x16c03b4031800e 0xf943f983e68077 0x19dc05881408083)) (q (w 0x1c34556862d02ca 0x1a5438486f50dc6 0xe2430184590bbe 0xee01d803101ee) (w 0x47430b889f035d 0xc4233803b018a 0x18c43124031800e 0x1de0c481868077)))) (q (q (q (w 0x384080826902a5 0x29a05ec12301e2 0x1e00380310a56 0x1782018c0b101fd) (w 0x283437a86bf070e 0x189401c8532814f 0x16c0a58070818f 0x1acc3c2866881c3)) (q (w 0x3de33e86bb0d5e 0x4dc1c2881706c5 0x1ffa07dc1a503da 0x4260b681a30042) (w 0x104209bc28701c1 0x2c42fc8137039e 0x386070803101c2 0x27609881570139))) (q (q (w 0x45414583530e65 0x456070883d055e 0x16402d810901f5 0x21fc103868681f7) (w 0x11ac04e8a0d107a 0x1c05880a901f6 0x2a9a04ec0590166 0x3ee3438665085a)) (q (w 0xe407a88170081 0x11d42a2808301d2 0x1b92020c0b308b2 0x11d402087ab03ba) (w 0x70c059869108ae 0x4fc3794041907a 0x3ec2d18a0d0166 0x3dc22c85450bbe))))))) (q (q (q (q (q (q (w 0x2a405880410166 0x192020c059013a 0x10203bc0770312 0x13a018c0590062) (w 0x28343488293018e 0x3bc018818b0006 0x10600380f10202 0x2014092800f0695)) (q (w 0x127c0b784ef0a36 0x72c268819d0402 0x6401280b70192 0x2e4029828b06f2) (w 0x2212027c00700e2 0x5ec1ef80dd09e6 0x37202cc125000e 0x16424582e50c32))) (q (q (w 0x3e003800f0696 0x2343c781d707dd 0x24bc057869112fa 0x215400a82810a2e) (w 0xdfc16186bd05d2 0x7cc4dd80e30a62 0x3c0508115141a 0x4640d486f9024e)) (q (w 0x13c08582af1282 0xa2c012801906f2 0x2e40fd80e100a6 0x1c0208071016e) (w 0x84032400f8062 0x6606481aa802b 0x111a010c0210099 0x143c2888081011a)))) (q (q (q (w 0x1f0c24589ad0e2a 0x58c348818506ca 0xe1405480290fea 0x46400c810b0042) (w 0xc40708077002a 0x16c00780b3000e 0xf3c15387808033 0x73c03d8a4302c6)) (q (w 0x2c42fc801502da 0x27d400c805b001e 0x3c02d81f4801f 0xf5c2d382b4802b) (w 0x32c0b181cf0526 0xdfc04280a9050e 0x3c00a814f0166 0x1e200ac03101c2))) (q (q (w 0x5407f8a85010e 0xc400780850966 0x3e070852b01c2 0x7040d381131281) (w 0x11ac0f88178802b 0x6e409186f9002a 0x54c1348159017a 0x3c00380e101be)) (q (w 0x9bc54280f8802b 0x9a40ac80150166 0x3c06f80e102a6 0x77c0804015800e) (w 0x56405e86f9002a 0x37c091815304d2 0x1e00380e1001e 0x150412180d30489))))) (q (q (q (q (w 0xf4074400f8182 0x25740a440158816 0x1bbc25a81168033 0x7dc12d82428043) (w 0x18941528148804b 0xea4272857b122e 0x1bcc438830d0daa 0xefc022800d0e4e)) (q (w 0x193425480150072 0x1bec34886a1097a 0x12a014c3890a86 0xbc385801f00c6) (w 0x150401280290063 0x3042a285430bee 0x1c1406c84590712 0x11a435086fb0d7a))) (q (q (w 0x52020c9f5000e 0x150c22c854514de 0x245c0fc40158712 0x1b5424284e5057e) (w 0xd7c1b0830d059e 0x51402f83750dea 0x26dc371864f004a 0x12401f87010d46)) (q (w 0x4bc00a8039008a 0x11a40ed84a9000e 0x15041c485f70082 0x9634a87090182) (w 0x1afa025c0bf037d 0x11245104025804a 0x1ac40378093029a 0x1204060860f0816)))) (q (q (q (w 0x13e1c485f7025e 0xe40248ab10dc5 0x1684027864f059e 0x1c043518135097a) (w 0x1c24027c3890bee 0x1afc029c695000e 0x882012c041004a 0x1661b0836506ea)) (q (w 0x11ba02dc03900be 0x2c17a814d0892 0x8e3058023037a 0x65c020852b0049) (w 0x1060b281f4804b 0x11642a2812f0051 0x9410a84690e0a 0x28a014c6bd000e))) (q (q (w 0x1bec018406385ea 0x150c10a812f0d42 0x1af438283890bee 0xa601280070052) (w 0xe22018c12f0cf5 0x17c010406583de 0xe415286db01ce 0x151409681290746)) (q (w 0x19ec032862500ce 0x9410a800708b2 0x8634686f70d3e 0x23c12084b500ad) (w 0x6d420588e301d2 0x11642a285af025a 0x18202bc0c10c1e 0x15c0df84e502a2)))))) (q (q (q (q (q (w 0xe2406085430a82 0x245c488856d08c2 0x9410a80070042 0x1a3437b869f0952) (w 0x2fa010c0250082 0x14ac01440418596 0xa94380801880af 0x444450862504ba)) (q (w 0xe242a1812f0062 0x18200cc0070952 0x16c3714031811e 0xc415f8485059e) (w 0x15c00c81d303a2 0x540228049007e 0x12a40148025042a 0x17dc22c877f025e))) (q (q (w 0x8406085410712 0x15c34a4015800e 0x15c35f4015802a 0x14ac0294015802a) (w 0x4aa00cc0150052 0x6f4205816900de 0x183c1c4854300ca 0x23cc0fa40218182)) (q (w 0x203c1ba835f061a 0xe2430180391362 0x4aa018c6bb0cfa 0x1a5c10a802303a2) (w 0x102c010806f0d6a 0xe242a182150062 0x1ae435a80c10c1e 0x6435d85910cfa)))) (q (q (q (w 0x940038029002a 0x11a43ee4015832e 0x18c2404019802a 0x17dc350802f0b42) (w 0x1d2010c12f0712 0x13a012c0b30152 0x168c50680250a56 0x6405984590a8a)) (q (w 0x940108015000e 0x71c23a85a3141a 0x11642a280150166 0x35449a80070032) (w 0x28340d686de802b 0xe423a85a30106 0x6621d85670092 0x159c23a85a302c1))) (q (q (w 0x12437140218876 0xa60da8246804b 0x6f2018c16b000d 0x27c25d404f8746) (w 0x15cc50640538652 0xa62cb802880af 0x1863eb843b03c2 0x23a2031c453000d)) (q (w 0x5cc06b8955013e 0x2243308027063a 0x236a032c40b0106 0x12d42f8891708c2) (w 0x3a437d86f300df 0x183c04986a1009e 0x30420585830ace 0x15cc50680650876))))) (q (q (q (q (w 0x5400384a908fa 0x63402040658d22 0x13b2020c1bd037e 0x5941bf81bf0482) (w 0x224450987fb08ba 0x304307843b0b06 0x1c4013866280e3 0x1bd2038c083000e)) (q (w 0x2cc038870100de 0x183c074804f14de 0x22404985450b06 0x102c22c843b0182) (w 0x15c254847d000e 0x1be03280150a56 0x1bc34a852b00c9 0x19429583be80cb))) (q (q (w 0x1c0128071800e 0x1c434a406580ca 0x96c414406580ca 0x5440bb80719222) (w 0xf9416786210622 0x1bec385866107fe 0x23c0418a6f009e 0x16b42e380930112)) (q (w 0x15144718a0d01d2 0x10ec2c1840b08b2 0xefc36f800700ca 0xda03ac711000e) (w 0xa4c33b81070286 0x10ec2d687751052 0x1de1be81be806f 0x9a03cc25b047e)))) (q (q (q (w 0x245c25a86f5006e 0x193c03c87750542 0x29bc38687010cc6 0x24c044808f0106) (w 0x11642a280e90166 0x102c02781d303aa 0x13e003843b0b06 0x163418885dd0a9d)) (q (w 0x14ac02740798dea 0x15144718a0d0c0a 0x14ac012846b08b2 0x194003801500ea) (w 0x944998691004b 0x13b41208040804b 0xc4418845d06fe 0x25c04986a1141a))) (q (q (w 0x160c3078083011e 0x1c21d80c10816 0xc402b40418952 0x182020c04108d6) (w 0x94003804d00ba 0x1bca027c039002a 0x17c0278a0d046a 0x6405980e50d42)) (q (w 0xe41a6847d000e 0x15e00a80250082 0x1bcc0aa838702e1 0x6450680e5001a) (w 0x10402b846b0062 0x6600a8025000e 0xc608b80930969 0x79c16f874b02bd)))))))) (q (q (q (q (q (q (w 0x29c37a82f30792 0x2834060860f0426 0x123c03884108083 0xf541c3869d02ea) (w 0xb3c2718a0d116a 0x39402d805f009e 0x1dfc2d6860f0166 0x10ec06080210baa)) (q (w 0x54012801908b2 0x1bc01f80450072 0xd340204021800e 0x340228a0d012e) (w 0x64295847d0816 0x11ac0b58a0d012e 0x1c00a80250042 0x544998691002b))) (q (q (w 0x6a44aa401581aa 0x2a404f8053016e 0x4e40a9401981ae 0x296c068402184da) (w 0x27c0e6883d077e 0x8400c84a9000e 0x114a00cc0150a5a 0x96024843b07e2)) (q (w 0x3f409c80990201 0xfe12982570172 0x78a00cc0190d21 0x11a402140418c62) (w 0x198200cc0190087 0x11fc1f983e90336 0x59c545404f8df6 0x14fc2808525083e)))) (q (q (q (w 0x3ac04188b3009e 0x1bec15985a50e36 0x1c0e981d10d42 0x14e2f681910c46) (w 0xfcc027809b0cc1 0x13e0c886fb08fe 0x14fc02985010409 0x17b4311804f0c62)) (q (w 0x74c0e886a10df6 0x101c0614053800e 0x47c00584b480af 0x17942e180570de6) (w 0x1b448b804f0aaa 0x3ac07482a10c62 0x16b42b388290566 0x1b7c35086fb00a6))) (q (q (w 0xf92005c00703a6 0xffc090809b0912 0x159c08680ea80a7 0x98411589170bda) (w 0x9640a980530cc2 0x1c0e881d30016 0x2e36f86a10df6 0x98c0a980530cc1)) (q (w 0xad415b863104b2 0x17b402781bb0b4a 0x1bec003800b016a 0x8ba005c6df0d42) (w 0x116408285e50a8a 0x1a8437d86e906f6 0x78a027c6df077e 0x102c330877f07fa))))) (q (q (q (q (w 0x2c10d8459020a 0x1c4436f86a10df6 0x1c00a83bf009e 0xa0c3d3400b8032) (w 0x2c34840198ace 0x1dd2027c52b0017 0x1dfc0c8822b0082 0x8ac195404188b2)) (q (w 0x1600281d103a6 0x1da029c5a50bca 0x74c48885750266 0xbd421c82dc80af) (w 0x6d430585d10766 0x21d202dc45f008a 0x49c09582570a02 0x3a4041806d0046))) (q (q (w 0x7440e9805b0816 0x160c22c854508be 0x30430785f50876 0x54c2fd87988047) (w 0xa8412c81470ad2 0x17d431288a1054a 0xda4160405b8182 0x13a4399854f09fe)) (q (w 0x76c01a845d147e 0x14c33181a1136e 0x7541bd864f020a 0x29bc060860f03ca) (w 0x7cc03e843b0b06 0x9404180b3007e 0x1241e38453038e 0x153c1e68620807f)))) (q (q (q (w 0xd43088a3f061a 0x6840f589b70132 0x11642e3864f0cc6 0x2834229808b0106) (w 0xd601281d5007e 0xfe53783e3122d 0x149201ac035000d 0xac4132841f0a02)) (q (w 0x198c0138037031e 0x1c04327807900a6 0xdec30d82390e1a 0x74421d858314de) (w 0x181400381d303aa 0x71c059808308d6 0xd4012804908a6 0x10cc0bb4027800e))) (q (q (w 0x25415c8057121e 0x1b438687010dd6 0x94013804914de 0x71c2d685830c36) (w 0xd421d837b08a6 0x2c23e804f0472 0x12a005c007002a 0x244401f85790012)) (q (w 0x1b8a004c1d100da 0x2005c00b009e 0x1b8c00381c70166 0x2e00a804f0016) (w 0x1fe412c851f0ee9 0xecc09381b102a6 0x17d428085690bf6 0x16c0e981d10182)))))) (q (q (q (q (w 0x2c0278694804b 0x2640e486f28017 0x243c54384411516 0x2410a85010542) (w 0x102c07480190df6 0x16b422c85450952 0x160c350837b0c36 0x4c37940098876)) (q (w 0xe4026800d141a 0x11f401080090027 0x1bec00386a1069a 0x2c29580430a56) (w 0x2543744009802a 0x243c1f48057075a 0x160c2d684251066 0x1bec23e861b0876))) (q (q (w 0x1514074806d06f6 0x1c2c076840b08b2 0x10ec35082390032 0x1a8437d8013000e) (w 0x24295847d069a 0x21d2009c0150016 0x1c14017813b004a 0x183c20580830e16)) (q (w 0x6637d86a10182 0x1fe416a84c103d1 0x6cc01186290c16 0xbc02d8025036a) (w 0x64022870b0e0a 0xd3400386a10df6 0x5400580130a56 0xc9c0db40098012)))) (q (q (q (w 0x66004852c8027 0xfa4010c2d10de9 0x1dfc1d683c30047 0xbdc035402588b2) (w 0x84399838707d6 0x11643bf86f50b1a 0x94506800d09c6 0x12a41a680c10c1e)) (q (w 0xeb400680228043 0xb2011c4590efe 0x24404a80e500ae 0x163411a8069121e) (w 0x186c21d85830b5a 0x1bac37a86a306f6 0x138c23e80070e1a 0x8c00680c10c1e))) (q (q (w 0x54010834d0472 0x6600580190012 0x3437a801b0001 0x5400580090032) (w 0x1bd425380008037 0x6c00686eb0b1a 0x2400580150032 0x449986910003)) (q (w 0x2cc03f4001832e 0x1c3be80e90106 0x1c02480010206 0x211c004c0010206) (w 0x17 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,115),(1,16107888754),(2,7140200492336590929236965915361305),(3,46),(4,157242443956255),(5,12281184287),(6,1794255),(7,8486186851839771033647),(8,927827291051507744),(9,15772434639),(11,990912328974418034),(14,2312442299751138332531257260654624),(15,11142315362309238022189),(20,130868286256344784326279183),(21,1058472920454709362),(24,16617195782774502693846629036859809815),(25,69823103431138356519755798),(29,15089887038648113971232),(30,262474420197709230964178378775),(32,30226060274109751595630617),(35,15772467419),(40,8080367521303252688919),(41,1020092818431449978114901540889),(42,119860592615502),(44,871582633481252265058170568720),(49,43432857034774),(51,6714970653592272502815),(57,1072090532207275337998464704534),(60,614084153875493164108373819406),(70,117659959230487),(76,15772000427),(79,1925291),(82,282280554353289553171869614098),(85,16711598134),(86,14698127515),(93,8523382168583600185458),(98,12282388594),(103,560801957901843578461484892612726463152160),(109,8486331036854419079215),(113,14698561738),(121,119311441690777),(128,12081004712),(129,12281856078),(139,14905419600110310195234),(142,134155586691186),(158,101167352037490),(159,968323949811458074),(170,1040455772025569327),(173,124257230577778),(190,4206263018957299744795),(191,34457595844717575797997599),(192,8486331036855090610223),(203,33),(207,100616924930162),(215,12617965682),(219,15772434634),(227,355810211233259546),(237,132506923581613),(243,409845160357314579),(252,3221594144),(254,100616723734642),(255,8782565635006296249892509514383366),(257,131957167808626),(273,1121520566727778418),(276,1002817873374779577945752330262),(317,1085485721925050566),(364,9150643533480057020530),(367,12027736546106405347334),(445,413),(452,424),(459,118211795902578),(461,120410953375858),(462,75264155662188648540119154),(470,127008090284239),(476,927841588997636144),(493,1117016967100424306),(517,17594266599438),(541,432),(553,355810211233259542),(555,416),(556,428),(557,1062978720179241074),(562,129208120270962),(563,15705358563),(570,17594266632214),(626,14942074387581001416719),(637,124258908258418),(673,3481903),(674,3514655),(704,3691380761),(705,3547439),(708,118211393167510),(710,16644784221),(726,3547457),(742,96722773211589328304013344),(784,12322780866295170981919),(786,4026925088),(789,1080993118353334442),(841,25841274978329),(878,8080367507011749019670),(899,1441283832623267872),(909,3383583),(951,986407080079573106),(953,30789479956497),(954,4026990624),(959,3514721),(961,3481935),(976,3416445),(988,1099007517198532722),(1000,1058473471284396146),(1043,14765744338),(1048,1040449725517127830),(1092,14905419605058649391138),(1104,3758489632),(1159,1711543786435682336),(1178,30),(1182,47834259308566),(1201,1117019163639275559),(1216,1085496717980573866),(1250,124806650757288),(1286,1753174),(1319,136351656902713),(1335,166029410197518),(1346,1245217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x5632b825f0d5d 0x195200cc0010005 0x10ea002c6b5000a 0x74400e401b80e6) (w 0x260408040219142 0x27c09c82330c56 0x4740ad813d035e 0x7f2011c00108ca)) (q (w 0x49c15781bf02ca 0x4f40d7811b0232 0x96003800101b6 0x18c357801502fd) (w 0xee40338006802b 0x140448662804f 0x1dfc2d6858314de 0x12422c843b08a6))) (q (q (w 0x400380030a56 0x740da840a800b 0x1a6c32b86af0112 0x14ac52780050db2) (w 0x401381d10006 0x52002ca85000e 0x283404680070002 0x1602002ca85000a)) (q (w 0x1a2433c837b00a6 0x1432886830cfa 0x102002c007150a 0x1944349805303f2) (w 0x151400486790d12 0x40c003845906f6 0x1654280050002 0x5fa00ac0010405)))) (q (q (q (w 0x1984003800104be 0x6450686910d7a 0x4002834d0206 0xf409f401d8a56) (w 0xb60068004804f 0x1012017c03900b1 0x20c4188589072e 0x1794001802f0816)) (q (w 0xeb4173837b0ee6 0x1afa001c001000e 0xb40018a0d02fe 0x40c00e8a4f000e) (w 0x1a540008005069a 0xa42054003803a 0x1afc003843b1142 0xa6000834d0206))) (q (q (w 0x3c32e86530149 0x40038089011e 0x7440e980290d7e 0x293c00388a10eea) (w 0xd34081801d0006 0x7434a8001000a 0x258c0104003950a 0x400387010d46)) (q (w 0x400d8006800b 0x119419481b6801f 0x1c1200dc0470002 0x8604b801d801e) (w 0xfac2728889019d 0x79c12e825b07da 0xdec0bf80330816 0x109404b8001000e))))) (q (q (q (q (w 0x283401086bc8053 0x5634880150032 0x1a8c37a8027001d 0xaba013c0070e12) (w 0x27c08d811903fa 0x1c13781af0302 0x8c00080c50006 0x14ac00ac0150a5a)) (q (w 0x188402a8520805b 0x164c2c787830f42 0x126c3e881270492 0x13f408081f3097e) (w 0xb6427d845b061a 0xf7404f81b70f72 0xac0418155059e 0x423281db000e))) (q (q (w 0xbe22986e28057 0x1c0158a0d012e 0x1afc01680150036 0x42328013005a) (w 0x1afc25480268027 0x6e01680130036 0x9e04b800f0e11 0x6c015ca0d0d7e)) (q (w 0xb434a802d0026 0x26426485cc8027 0x99c0ad89c5033e 0x1694012825904d6) (w 0x1242b1871b0a86 0x40c00180070012 0x4c00a80010046 0x65c00a852b0d2a)))) (q (q (q (w 0x41ce80168013 0x6d43834013815a 0x102c2d2804503fe 0x283404b837b0876) (w 0x14ac00380010032 0x6d401d85bc802b 0x1bec35081ff05be 0x9740be8045127a)) (q (w 0x10ec20583ed07d6 0x114c36e817f08ea 0x33423e84070002 0x2b40288007015a) (w 0x540098a0d0002 0xcf421f40138a56 0x88c1cd882701c6 0x8450640158002))) (q (q (w 0x560098467002a 0x5405680510039 0x2429580130002 0x8a437940138156) (w 0x6d431282a5022e 0x11437d86a103fe 0x102c12e825b0a8a 0x25c0bf84590876)) (q (w 0x1c0008019141a 0x1a44055852b0026 0x5638880138a56 0x2b41f481c70021) (w 0x20c028876f0166 0x1c0098001005e 0xeb405d80f28023 0x4600180010022)))))) (q (q (q (w 0x25c006802f000d 0x1afc0098011141a 0x12403c400d8026 0xbc041870d0dc6) (w 0x240068013000e 0xb9c1fc827a8023 0x540018011075a 0x43c38080288007)) (q (w 0x421d81ff0dea 0x25c2058045012e 0x283404b802f000e 0x3400980070006) (w 0xaa001c0130d7e 0x24233800107b6 0xc2000c0130006 0x7c09f890f04ba))) (q (q (w 0x1bd42c68005001e 0x1c0438486a30e1a 0xe242a1837b0b4a 0x1e840138a0d000e) (w 0xc004800108ae 0x1a5400986bf0026 0x65c49a800b0026 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h60 h61 h62 h67 h69 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561499 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1254,Z2265,Z3803⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),(R Z3967 u79 79)⟩,⟨(R u48 Z795 48),(R u98 Z1829 98),(R u62 Z2972 62),(R Z4149 u60 60)⟩,⟨(R u69 Z1063 69),Z2065,Z3540,(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R u18 Z1305 18),(R u48 Z2330 48),Z3878⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u62 (R u32 Z1513 32) 62),Z2693,(R Z4009 u56 56)⟩,⟨(R u82 Z912 82),(R u69 Z1888 69),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u82 Z912 82)⟩,⟨(R u82 Z1109 82),(R (R Z2115 u73 73) u97 97),Z3596,(R u82 Z1109 82)⟩⟩,⟨⟨Z309,Z1355,(R u63 (R u48 Z2385 48) 63),Z3906⟩,⟨(R Z639 u5 5),(R u34 (R Z1729 u2 2) 34),(R u62 Z2761 62),Z4053⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1942 98),Z3333,(R (R Z967 u67 67) u81 81)⟩,⟨Z1161,(R u98 Z2160 98),Z3665,Z1161⟩⟩,⟨⟨Z402,(R u32 Z1406 32),Z2511,(R Z3936 u56 56)⟩,⟨Z721,Z1777,(R Z2908 u119 119),Z4111⟩,⟨(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),Z3463,(R u82 Z1012 82)⟩,⟨Z1214,(R (R Z2219 u111 111) u123 123),Z3741,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1265,Z2283,Z3823⟩,⟨Z518,(R Z1494 u95 95),Z2630,(R Z3973 u79 79)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1839 98),Z3001,(R Z4156 u60 60)⟩,⟨(R Z1071 u81 81),Z2077,Z3553,(R Z1071 u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u82 Z1322 82),(R u62 Z2335 62),Z3882⟩,⟨Z595,Z1532,Z2700,(R Z4032 u60 60)⟩,⟨Z922,(R u69 Z1898 69),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z922⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),Z3617,(R u82 Z1120 82)⟩⟩,⟨⟨Z320,(R (R Z1367 u31 31) u59 59),(R u63 Z2394 63),Z3912⟩,⟨Z654,(R u98 Z1740 98),Z2783,(R Z4061 u56 56)⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z3341,(R u18 Z981 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2172,Z3688,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z408 1),Z1424,(R (R Z2538 u81 81) u97 97),Z3944⟩,⟨(R Z748 u31 31),(R (R Z1794 u67 67) u97 97),(R (R Z2934 u59 59) u61 61),(R Z4120 u56 56)⟩,⟨Z1027,(R u48 Z2016 48),Z3488,Z1027⟩,⟨Z1227,Z2223,Z3762,Z1227⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1285 u73 73) u81 81),(R Z2302 u61 61),Z3848⟩,⟨Z525,(R (R Z1499 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),(R (R Z3977 u56 56) u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R u128 Z3110 128),(R (R Z4163 u56 56) u60 60)⟩,⟨(R u18 Z1083 18),Z2088,Z3575,(R u18 Z1083 18)⟩⟩,⟨⟨(R u69 Z276 69),(R u82 Z1331 82),(R u62 (R u48 Z2343 48) 62),Z3886⟩,⟨Z617,(R u32 Z1617 32),(R (R Z2722 u55 55) u61 61),Z4039⟩,⟨Z936,(R u34 Z1910 34),Z3318,Z936⟩,⟨Z1130,(R u34 Z2132 34),Z3632,Z1130⟩⟩,⟨⟨Z336,(R (R Z1389 u95 95) u123 123),(R u63 Z2401 63),(R Z3919 u79 79)⟩,⟨Z695,Z1751,(R Z2801 u126 126),(R Z4095 u56 56)⟩,⟨(R u82 Z997 82),Z1965,Z3439,(R u82 Z997 82)⟩,⟨(R u32 Z1184 32),(R Z2193 u59 59),Z3718,(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z421 1),Z1436,(R u34 (R u18 Z2560 18) 34),Z3953⟩,⟨(R u32 Z780 32),(R u34 Z1800 34),Z2948,Z4128⟩,⟨(R Z1046 u5 5),Z2043,Z3495,(R Z1046 u5 5)⟩,⟨(R Z1234 u96 96),(R u48 Z2236 48),Z3773,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u18 Z1293 18),(R (R Z2325 u111 111) u125 125),Z3868⟩,⟨Z536,(R u32 Z1503 32),Z2679,Z3985⟩,⟨(R u82 Z906 82),Z1881,Z3117,(R u82 Z906 82)⟩,⟨(R u18 Z1094 18),Z2096,Z3582,(R u18 Z1094 18)⟩⟩,⟨⟨Z300,Z1341,(R (R Z2376 u112 112) u126 126),Z3898⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),Z4044⟩,⟨Z952,(R u34 Z1924 34),Z3324,Z952⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3642,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z398,Z1394,(R (R u48 Z2459 48) u64 64),Z3929⟩,⟨Z717,Z1764,(R u128 Z2900 128),Z4106⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),Z3452,(R u82 Z1007 82)⟩,⟨(R u32 Z1199 32),Z2200,Z3733,(R u32 Z1199 32)⟩⟩,⟨⟨Z497,Z1455,(R u98 (R u82 Z2586 82) 98),(R Z3961 u79 79)⟩,⟨(R u48 Z786 48),(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4142⟩,⟨Z1053,(R Z2061 u112 112),Z3517,Z1053⟩,⟨Z1242,Z2253,Z3793,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1259,Z2269,Z3806⟩,⟨Z512,Z1478,(R (R Z2619 u55 55) u59 59),(R Z3969 u79 79)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1836 98),(R Z2989 u60 60),(R Z4150 u60 60)⟩,⟨Z1064,Z2067,Z3543,Z1064⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u18 Z1306 18),(R u48 Z2331 48),Z3879⟩,⟨Z565,(R u32 Z1514 32),Z2696,(R Z4013 u60 60)⟩,⟨(R u82 Z914 82),Z1892,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u82 Z914 82)⟩,⟨(R u82 Z1113 82),(R (R Z2116 u73 73) u97 97),Z3613,(R u82 Z1113 82)⟩⟩,⟨⟨Z310,(R (R Z1363 u31 31) u59 59),(R u63 (R u48 Z2388 48) 63),Z3907⟩,⟨(R Z643 u5 5),(R u98 Z1735 98),(R u62 Z2762 62),Z4055⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1943 98),Z3335,(R (R Z969 u67 67) u81 81)⟩,⟨Z1167,(R u98 Z2161 98),Z3680,Z1167⟩⟩,⟨⟨Z403,(R u32 Z1411 32),Z2513,(R Z3938 u60 60)⟩,⟨Z722,Z1778,Z2912,(R Z4112 u60 60)⟩,⟨Z1021,(R (R Z2010 u111 111) u119 119),Z3464,Z1021⟩,⟨Z1215,(R Z2220 u123 123),Z3756,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1268,(R Z2297 u61 61),Z3830⟩,⟨Z519,(R (R Z1495 u95 95) u125 125),Z2636,(R Z3974 u79 79)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1841 98),(R Z3016 u126 126),(R Z4158 u56 56)⟩,⟨Z1076,Z2080,Z3559,Z1076⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u82 Z1323 82),(R u62 Z2337 62),Z3883⟩,⟨Z596,Z1534,Z2706,Z4034⟩,⟨Z924,(R Z1899 u97 97),(R u128 (R u127 Z3295 127) 128),Z924⟩,⟨(R u82 Z1121 82),(R u34 Z2125 34),Z3618,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z323 u5 5),Z1370,(R u63 Z2396 63),Z3913⟩,⟨(R u69 Z664 69),(R u98 Z1742 98),Z2789,(R Z4063 u60 60)⟩,⟨(R u18 Z982 18),Z1955,Z3385,(R u18 Z982 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2174,Z3704,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),Z1428,(R (R Z2539 u81 81) u97 97),Z3945⟩,⟨(R Z749 u31 31),(R (R Z1795 u67 67) u97 97),(R (R Z2935 u59 59) u61 61),(R Z4122 u60 60)⟩,⟨Z1032,(R u48 Z2020 48),Z3489,Z1032⟩,⟨(R Z1230 u96 96),(R u48 Z2224 48),Z3763,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1286 u73 73) u81 81),Z2311,Z3854⟩,⟨Z529,Z1500,(R (R Z2646 u119 119) u123 123),(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1875 u5 5),Z3111,(R Z4165 u60 60)⟩,⟨(R u18 Z1087 18),Z2089,Z3577,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z282 69),(R u82 Z1332 82),(R u62 (R u48 Z2345 48) 62),Z3895⟩,⟨Z618,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),Z4040⟩,⟨Z941,(R u34 Z1916 34),Z3319,Z941⟩,⟨Z1132,(R u34 Z2137 34),Z3633,Z1132⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1390 u95 95) u123 123),(R u63 Z2402 63),Z3920⟩,⟨Z707,Z1752,(R Z2804 u126 126),(R Z4099 u60 60)⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),Z3445,(R u82 Z998 82)⟩,⟨(R u32 Z1187 32),(R Z2195 u59 59),Z3719,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z423 1),Z1440,(R u34 (R u18 Z2561 18) 34),Z3956⟩,⟨(R u48 Z781 48),(R u34 Z1801 34),Z2958,(R Z4129 u56 56)⟩,⟨(R Z1048 u5 5),Z2044,Z3496,(R Z1048 u5 5)⟩,⟨Z1235,(R u48 Z2241 48),Z3774,Z1235⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3873⟩,⟨Z548,(R u62 (R u32 Z1504 32) 62),Z2680,Z3993⟩,⟨(R u82 Z907 82),(R u69 Z1882 69),(R Z3121 u123 123),(R u82 Z907 82)⟩,⟨(R u82 Z1103 82),Z2102,Z3589,(R u82 Z1103 82)⟩⟩,⟨⟨Z305,Z1343,(R (R Z2378 u112 112) u126 126),Z3901⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z4045⟩,⟨Z961,(R u98 Z1932 98),Z3325,Z961⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3644,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z399,(R u32 Z1395 32),(R (R u48 Z2460 48) u64 64),Z3930⟩,⟨Z718,Z1765,Z2901,Z4108⟩,⟨(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),Z3456,(R u82 Z1008 82)⟩,⟨(R Z1205 u56 56),Z2205,Z3735,(R Z1205 u56 56)⟩⟩,⟨⟨Z498,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),(R Z3963 u79 79)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),(R Z4145 u56 56)⟩,⟨(R u69 Z1057 69),(R Z2062 u112 112),Z3521,(R u69 Z1057 69)⟩,⟨Z1247,Z2257,Z3794,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1260,(R Z2275 u112 112),Z3813⟩,⟨Z513,Z1479,(R (R Z2620 u55 55) u59 59),(R Z3970 u79 79)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1837 98),Z2994,(R Z4154 u56 56)⟩,⟨(R u69 Z1065 69),Z2070,Z3545,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u82 Z1316 82),(R u62 (R u48 Z2332 48) 62),Z3880⟩,⟨Z588,(R u62 (R u32 Z1515 32) 62),Z2697,Z4017⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1893 69),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u82 Z1115 82),Z2117,Z3614,(R u82 Z1115 82)⟩⟩,⟨⟨Z317,(R (R Z1364 u31 31) u59 59),(R u63 (R u48 Z2390 48) 63),Z3908⟩,⟨(R u69 Z652 69),(R u98 Z1736 98),(R Z2776 u56 56),Z4057⟩,⟨Z970,(R u98 Z1948 98),Z3337,Z970⟩,⟨(R Z1176 u95 95),(R u98 Z2163 98),Z3684,(R Z1176 u95 95)⟩⟩,⟨⟨Z404,(R Z1418 u60 60),Z2525,(R Z3940 u79 79)⟩,⟨Z735,Z1780,Z2922,Z4114⟩,⟨Z1023,Z2011,Z3465,Z1023⟩,⟨Z1218,(R (R Z2221 u111 111) u123 123),Z3758,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1274,(R Z2299 u61 61),Z3835⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),(R Z3975 u79 79)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1852,(R Z3017 u126 126),(R Z4160 u60 60)⟩,⟨(R u18 Z1077 18),Z2083,Z3560,(R u18 Z1077 18)⟩⟩,⟨⟨(R u69 Z244 69),(R u82 Z1325 82),(R u62 Z2339 62),Z3884⟩,⟨Z598,(R (R Z1548 u96 96) u126 126),Z2710,Z4036⟩,⟨Z934,Z1905,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z934⟩,⟨Z1126,(R u34 Z2128 34),Z3619,Z1126⟩⟩,⟨⟨(R u69 Z329 69),Z1375,(R u63 Z2398 63),(R Z3914 u56 56)⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2795,Z4083⟩,⟨(R u18 Z983 18),Z1958,Z3424,(R u18 Z983 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2179,Z3706,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z1429,(R u34 (R u18 Z2551 18) 34),Z3949⟩,⟨(R Z750 u31 31),(R (R Z1796 u67 67) u97 97),(R (R Z2938 u59 59) u61 61),Z4125⟩,⟨Z1038,Z2040,Z3491,Z1038⟩,⟨(R Z1232 u96 96),(R u48 Z2228 48),Z3764,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1288,(R (R Z2323 u111 111) u125 125),Z3861⟩,⟨Z530,(R u32 Z1501 32),Z2647,(R (R Z3979 u60 60) u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1877 u5 5),(R u128 Z3114 128),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1088 18),Z2091,Z3578,(R u18 Z1088 18)⟩⟩,⟨⟨Z287,(R u82 Z1334 82),Z2362,Z3896⟩,⟨Z621,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2747 u119 119) u125 125),Z4042⟩,⟨Z948,(R u34 Z1917 34),Z3321,Z948⟩,⟨Z1135,(R u98 Z2145 98),Z3639,Z1135⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R (R Z1392 u95 95) u123 123),(R (R u48 Z2456 48) u64 64),Z3923⟩,⟨Z713,Z1754,(R Z2805 u126 126),Z4103⟩,⟨(R u82 Z999 82),(R Z1982 u55 55),Z3447,(R u82 Z999 82)⟩,⟨(R u32 Z1190 32),(R Z2196 u59 59),Z3722,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z424 1),Z1447,(R u98 (R u82 Z2577 82) 98),(R Z3957 u56 56)⟩,⟨(R u48 Z784 48),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),(R Z4131 u60 60)⟩,⟨Z1051,Z2047,Z3498,Z1051⟩,⟨Z1236,(R Z2247 u60 60),Z3787,Z1236⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u18 Z1302 18),(R (R Z2328 u111 111) u125 125),Z3874⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u62 Z1509 62),Z2681,Z3997⟩,⟨(R u82 Z909 82),Z1886,(R u62 Z3194 62),(R u82 Z909 82)⟩,⟨(R u82 Z1107 82),(R (R Z2112 u73 73) u97 97),Z3591,(R u82 Z1107 82)⟩⟩,⟨⟨Z307,Z1344,(R (R Z2379 u112 112) u126 126),Z3902⟩,⟨Z631,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),(R Z4046 u56 56)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1936 98),Z3327,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3651,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z400,(R u32 Z1399 32),Z2488,Z3932⟩,⟨Z719,Z1768,Z2904,Z4109⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z3460,(R u82 Z1009 82)⟩,⟨Z1211,Z2211,Z3738,Z1211⟩⟩,⟨⟨Z501,(R (R Z1470 u31 31) u61 61),Z2594,(R Z3964 u79 79)⟩,⟨(R u32 Z791 32),(R u98 Z1827 98),Z2965,(R Z4146 u56 56)⟩,⟨Z1058,(R Z2063 u112 112),Z3524,Z1058⟩,⟨Z1248,Z2258,Z3800,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1262,Z2276,Z3816⟩,⟨Z517,Z1490,Z2623,(R Z3971 u79 79)⟩,⟨Z814,(R u98 Z1838 98),Z2995,Z4155⟩,⟨(R u69 Z1069 69),Z2076,Z3546,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1319 82),(R u48 Z2333 48),Z3881⟩,⟨Z590,(R u62 (R u32 Z1516 32) 62),Z2699,(R Z4030 u56 56)⟩,⟨Z917,(R u69 Z1894 69),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z917⟩,⟨(R u82 Z1119 82),(R u34 Z2119 34),Z3615,(R u82 Z1119 82)⟩⟩,⟨⟨Z318,(R (R Z1366 u31 31) u59 59),(R u63 (R u48 Z2392 48) 63),Z3910⟩,⟨(R u69 Z653 69),(R u98 Z1739 98),Z2782,Z4060⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),Z3339,(R u18 Z972 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2170,Z3686,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z405,Z1423,(R (R Z2537 u81 81) u97 97),Z3941⟩,⟨(R Z747 u31 31),Z1789,(R (R Z2933 u59 59) u61 61),Z4116⟩,⟨Z1025,(R u48 Z2013 48),Z3467,Z1025⟩,⟨Z1224,(R (R Z2222 u111 111) u123 123),Z3759,Z1224⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1282 u73 73) u81 81),(R Z2300 u61 61),Z3837⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),(R Z3976 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R u128 Z3109 128),(R Z4162 u56 56)⟩,⟨(R u18 Z1081 18),Z2086,Z3574,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1329 82),(R u62 (R u48 Z2341 48) 62),Z3885⟩,⟨Z616,(R (R Z1552 u96 96) u126 126),(R (R Z2721 u55 55) u61 61),Z4038⟩,⟨Z935,(R u34 Z1906 34),Z3317,Z935⟩,⟨Z1129,(R u34 Z2131 34),Z3620,Z1129⟩⟩,⟨⟨(R u69 Z330 69),Z1381,(R u63 Z2399 63),(R Z3916 u60 60)⟩,⟨Z694,Z1746,(R Z2800 u126 126),Z4093⟩,⟨(R u18 Z985 18),Z1962,Z3427,(R u18 Z985 18)⟩,⟨Z1182,(R Z2191 u59 59),Z3716,Z1182⟩⟩,⟨⟨(R u1 Z420 1),Z1430,(R u34 (R u18 Z2557 18) 34),Z3951⟩,⟨Z777,Z1799,Z2947,Z4127⟩,⟨(R Z1044 u5 5),Z2041,Z3493,(R Z1044 u5 5)⟩,⟨(R Z1233 u96 96),(R u48 Z2230 48),Z3765,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u18 Z1290 18),(R Z2324 u111 111),Z3866⟩,⟨Z531,(R u32 Z1502 32),(R (R Z2673 u56 56) u60 60),Z3983⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,(R u128 Z3115 128),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1089 18),Z2093,Z3579,(R u18 Z1089 18)⟩⟩,⟨⟨Z288,Z1337,Z2364,(R Z3897 u79 79)⟩,⟨Z622,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z4043⟩,⟨Z950,(R u34 Z1918 34),Z3323,Z950⟩,⟨Z1141,(R u98 Z2148 98),Z3641,Z1141⟩⟩,⟨⟨Z353,(R (R Z1393 u95 95) u123 123),(R (R u48 Z2458 48) u64 64),Z3928⟩,⟨Z716,Z1763,(R u128 Z2899 128),Z4104⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),Z3449,(R u82 Z1000 82)⟩,⟨(R u32 Z1196 32),Z2198,Z3726,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z426 1),Z1453,(R u98 (R u82 Z2583 82) 98),(R Z3959 u60 60)⟩,⟨(R u32 Z785 32),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4141⟩,⟨(R u69 Z1052 69),(R Z2058 u112 112),Z3500,(R u69 Z1052 69)⟩,⟨Z1239,Z2252,Z3789,Z1239⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u18 Z1303 18),Z2329,Z3875⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u62 Z1510 62),Z2682,Z4005⟩,⟨(R u82 Z910 82),(R u69 Z1887 69),(R u62 Z3195 62),(R u82 Z910 82)⟩,⟨(R u82 Z1108 82),(R (R Z2114 u73 73) u97 97),Z3595,(R u82 Z1108 82)⟩⟩,⟨⟨Z308,Z1349,(R (R Z2381 u112 112) u126 126),Z3904⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),Z2753,(R Z4048 u60 60)⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1937 98),Z3328,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3661,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z401,(R u32 Z1400 32),Z2499,Z3934⟩,⟨Z720,Z1769,(R u128 Z2905 128),(R Z4110 u56 56)⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),Z3462,(R u82 Z1011 82)⟩,⟨Z1212,(R (R Z2217 u111 111) u123 123),Z3739,Z1212⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),(R Z3965 u79 79)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1828 98),(R u62 Z2971 62),Z4147⟩,⟨(R u69 Z1059 69),Z2064,Z3536,(R u69 Z1059 69)⟩,⟨Z1251,Z2259,Z3801,Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
