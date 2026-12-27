import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119858981978166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 132505178579089) (lf 14020102025498824900668)) (node (node (lf 9731956875) (lf 133056611369066) (lf 9731956875) (lf 9731956875)) (lf 12416622771) (lf 16711885001) (lf 3359031)) (node (lf 14563877013) (lf 68723570860085) (lf 66527500755017) (lf 3178861)) (node (lf 100617059377319) (lf 14564335817) (lf 62129722695761) (lf 10201374744))) (node (node (node (lf 13355786375) (lf 133053390143546) (lf 13355786375) (lf 13355786375)) (lf 3288719405) (lf 133605361377491) (lf 3187075)) (node (lf 44533509529617) (lf 12416639155) (lf 1794261) (lf 3522881)) (node (lf 12550627475) (lf 1135011022429847708) (lf 1925227) (lf 3277173)) (node (lf 3825541129) (lf 120410416455883) (lf 1666395641519685682) (lf 10469810204))) (node (node (node (lf 900812294652502150) (lf 128656685744206) (lf 900812294652502150) (lf 900812294652502150)) (lf 1080961229026295952) (lf 16443449557) (lf 3211535)) (node (lf 1269907) (lf 101717107875993) (lf 6376054863) (lf 3539279)) (node (lf 1261710) (lf 811075) (lf 68727060930667) (lf 3408255)) (node (lf 58827831877675) (lf 1679563) (lf 68727329169461) (lf 14362632278))) (node (node (node (lf 7453250302387237781643) (lf 131956025983066) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133602810945683) (lf 66526426882121) (lf 3227943)) (node (lf 1499289) (lf 1414163272302936090) (lf 1892455) (lf 3228003)) (node (lf 1384611) (lf 127008023060679) (lf 132507057627309) (lf 126453501706256)) (node (lf 8633859947400709554314) (lf 12322848423038629232654) (lf 66528306077753) (lf 102266258800686)))) (node (node (node (node (lf 1204363) (lf 131953610063926) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 16174948497) (lf 16980549821)) (node (node (lf 96216999387271) (lf 136355548954736) (lf 96216999387271) (lf 96216999387271)) (lf 16443187381) (lf 9150562459341049888920) (lf 3359035)) (node (lf 1269787) (lf 8389107765) (lf 108807456308923179341512744) (lf 3342701)) (node (lf 100617059360903) (lf 14564270217) (lf 13577380161132188991536) (lf 133051108442136))) (node (node (node (lf 1630343) (lf 14362001475) (lf 1630343) (lf 1630343)) (lf 7583703087) (lf 1089990970954121427) (lf 3293443)) (node (lf 114910844559497) (lf 1515577) (lf 16980336845) (lf 3293509)) (node (lf 14698373275) (lf 4094042145) (lf 1630362445917470794) (lf 3408249)) (node (lf 11342766217) (lf 129207314768011) (lf 134706483585203) (lf 133051376877596))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 32439150206995) (lf 52232775721043) (lf 3424537)) (node (lf 14161240211) (lf 136901614182553) (lf 63229100089443) (lf 3473751)) (node (lf 2214797329) (lf 1745097) (lf 68726792478765) (lf 3539327)) (node (lf 58827831861259) (lf 1941709) (lf 139104933028083) (lf 15436374118))) (node (node (node (lf 9887797121271134789642) (lf 15435874405) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 133603213598867) (lf 14564384981) (lf 3244331)) (node (lf 1499283) (lf 102816351084699) (lf 1612345848116068390) (lf 3408231)) (node (lf 1482921) (lf 1035941177416278150) (lf 1974507) (lf 136349106503696)) (node (lf 4094009387) (lf 1712209) (lf 13872528070709319761976) (lf 119858445107246)))) (node (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 63227757764691) (lf 25636634718)) (node (node (lf 13892706443) (lf 138555109113976) (lf 13892706443) (lf 13892706443)) (lf 9002857885867424759956) (lf 1558297154224275530) (lf 3522875)) (node (lf 50031738707987) (lf 103916399665309) (lf 136904835915977) (lf 3441009)) (node (lf 8486322021408760414342) (lf 50033081294923) (lf 132506789224625) (lf 10940022812))) (node (node (node (lf 9740205152083657170950) (lf 16107044931) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7583703057) (lf 1744981) (lf 3482023)) (node (lf 936845489248256136) (lf 8120639543) (lf 2072781) (lf 3293515)) (node (lf 1286173) (lf 1441222253529727024) (lf 15906726059) (lf 3219847)) (node (lf 15637815465) (lf 1053962173263995018) (lf 134156727763122) (lf 11678277678))) (node (node (node (lf 9597722763) (lf 128657222615126) (lf 9597722763) (lf 9597722763)) (lf 63225878470707) (lf 1540282755513507910) (lf 3293473)) (node (lf 46731190542357) (lf 1116994424628641944) (lf 133606435250403) (lf 3391835)) (node (lf 417827) (lf 47834058006599) (lf 62129722466349) (lf 10939924496)) (node (lf 102816082665643) (lf 52232238784583) (lf 139104664576181) (lf 16107462768))) (node (node (node (lf 95118293082253) (lf 16643981413) (lf 95118293082253) (lf 95118293082253)) (lf 8929061901273685835922) (lf 16711885015) (lf 3440943)) (node (lf 1761415) (lf 103366643761306) (lf 15638257863) (lf 3539303)) (node (lf 30239724216359) (lf 5436416071) (lf 1925351) (lf 10939990040)) (node (lf 7315267629) (lf 62127843434513) (lf 136905574121688) (lf 131953073193006)))) (node (node (node (node (lf 9666409167489381498887) (lf 12483076154) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 11745452199) (lf 50033618214931) (lf 8658034801)) (node (lf 7600842263877932630150) (lf 170428060852274) (lf 14698569931) (lf 3408193)) (node (lf 12550643867) (lf 139100906021021) (lf 136905372803241) (lf 3359091)) (node (lf 2751782921) (lf 50033081278475) (lf 64329148424243) (lf 10469531676))) (node (node (node (lf 110512261243017) (lf 117661569302606) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 14564368595) (lf 3522823)) (node (lf 3422773267) (lf 3825541145) (lf 16980222109) (lf 3408207)) (node (lf 12684861589) (lf 11806492700915523780640) (lf 15772246187) (lf 3473789)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 66528306159669) (lf 12483584058))) (node (node (node (lf 13624270987) (lf 138552827412566) (lf 13624270987) (lf 13624270987)) (lf 92487031319405306755432466) (lf 118761685926086) (lf 3260709)) (node (lf 954862087250813074) (lf 33539064487963) (lf 827491) (lf 3539291)) (node (lf 1466531) (lf 56630151012359) (lf 139104127639757) (lf 113259361976336)) (node (lf 129204227498123) (lf 12322848423588720623686) (lf 1117027414004367540) (lf 16644333688))) (node (node (node (lf 43433863553039) (lf 133056342933606) (lf 43433863553039) (lf 43433863553039)) (lf 4094107701) (lf 136903762043033) (lf 3162419)) (node (lf 1253401) (lf 4094124085) (lf 1908841) (lf 3359083)) (node (lf 56628003266567) (lf 14027399367) (lf 1892527) (lf 10201096216)) (node (lf 11879686315) (lf 16174948559) (lf 1121530463204868280) (lf 102266795671606))))) (node (node (node (node (node (lf 1138823) (lf 12214640694) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 16174948553) (lf 1711438235534524476)) (node (node (lf 96216999387275) (lf 136355146301546) (lf 96216999387275) (lf 96216999387275)) (lf 12685058227) (lf 14564270233) (lf 3424567)) (node (lf 12416393353) (lf 68723570860077) (lf 66527500754985) (lf 3195245)) (node (lf 96218610196615) (lf 15638077641) (lf 62129722695729) (lf 126454038577176))) (node (node (node (lf 1171591) (lf 136351925076026) (lf 1171591) (lf 1171591)) (lf 3288719401) (lf 120410953375891) (lf 3195139)) (node (lf 82209907429036952849072140) (lf 12416639143) (lf 1794253) (lf 3547567)) (node (lf 14698111123) (lf 1135011022027194524) (lf 59930565173291) (lf 3342709)) (node (lf 7046897705) (lf 113813212455051) (lf 1666395090623021106) (lf 126454307012636))) (node (node (node (lf 1138699) (lf 131955220676686) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 2007253) (lf 3457297)) (node (lf 1466515) (lf 136901614297257) (lf 1777873) (lf 3359063)) (node (lf 18143888220177) (lf 630857) (lf 62129722712141) (lf 3441023)) (node (lf 32438747488267) (lf 13758980237) (lf 112434528969722038816768052) (lf 14630469667))) (node (node (node (lf 15944059559947) (lf 133055537627226) (lf 15944059559947) (lf 15944059559947)) (lf 102816619585683) (lf 48934106505241) (lf 3309863)) (node (lf 1761433) (lf 1414162721943142426) (lf 57731273252903) (lf 3309923)) (node (lf 1417379) (lf 127007083520135) (lf 1080994218401956012) (lf 128652524994576)) (node (lf 8633913991695749628042) (lf 14027448519) (lf 13872528070710125199448) (lf 11677491246)))) (node (node (node (node (lf 1335435) (lf 133053121708086) (lf 1335435) (lf 1335435)) (lf 26941189349415) (lf 8855378520966094717072) (lf 16980484285)) (node (node (lf 11745239183) (lf 138554572243056) (lf 11745239183) (lf 11745239183)) (lf 12685058197) (lf 1794139) (lf 3391803)) (node (lf 50029725442067) (lf 8389107757) (lf 108807751456828358694338600) (lf 3285391)) (node (lf 127005875298439) (lf 15638012041) (lf 13577380161132188794928) (lf 136349643374616))) (node (node (node (lf 13745036271623) (lf 14630469699) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688721) (lf 981902380739747986) (lf 3326211)) (node (lf 792713258540826760) (lf 3825655861) (lf 16980336797) (lf 3342661)) (node (lf 120409073868947) (lf 3825606689) (lf 1630362445917470762) (lf 3424633)) (node (lf 15637749927) (lf 1053962173398221003) (lf 133605898215603) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 52232775721031) (lf 3490073)) (node (lf 14161436819) (lf 833265998702641304) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 1297054836503805968) (lf 1745101) (lf 59930564993069) (lf 83572547584016)) (node (lf 90067113590792198824411146) (lf 1679501) (lf 136905641320661) (lf 15704342563))) (node (node (node (lf 86321394720907) (lf 15704342629) (lf 86321394720907) (lf 86321394720907)) (lf 6863008549520194945170) (lf 136903762043093) (lf 3309867)) (node (lf 1761427) (lf 846779546229620890) (lf 1612345298024710182) (lf 3424615)) (node (lf 1482925) (lf 1035945575462789254) (lf 1974503) (lf 138548129792016)) (node (lf 3020251149) (lf 62127843434573) (lf 136905641238745) (lf 11677769774)))) (node (node (node (node (lf 2617368583) (lf 113262180548666) (lf 2617368583) (lf 2617368583)) (lf 1360113478899417102) (lf 63228026200147) (lf 8658067577)) (node (lf 11745222791) (lf 1499191) (lf 1558297154224275482) (lf 3277117)) (node (lf 50031738707979) (lf 139100906021045) (lf 136904835915945) (lf 3457393)) (node (lf 1384489) (lf 58829174317131) (lf 1085497268139327664) (lf 95667980976156))) (node (node (node (lf 84122371432583) (lf 16241279043) (lf 84122371432583) (lf 84122371432583)) (lf 97318524526737) (lf 5973385299) (lf 3514795)) (node (lf 936845489248239752) (lf 66524279136281) (lf 1679517) (lf 3342667)) (node (lf 33537319477275) (lf 1441222253529727008) (lf 130307900334251) (lf 3375485)) (node (lf 12416524425) (lf 1679437) (lf 133605831098546) (lf 12214255651))) (node (node (node (lf 10403029131) (lf 131955757547606) (lf 10403029131) (lf 10403029131)) (lf 63225610002451) (lf 1540282755446358086) (lf 3178789)) (node (lf 46732801155093) (lf 1116994424494424216) (lf 128658297348258) (lf 3440987)) (node (lf 811043) (lf 56630151028807) (lf 110016382146554406048989228) (lf 95667175669776)) (node (lf 96218878664843) (lf 52232238784527) (lf 139104933028053) (lf 16241279011))) (node (node (node (lf 1171471) (lf 16912449637) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 14564384921) (lf 3457327)) (node (lf 1761463) (lf 846779546229620890) (lf 15504007367) (lf 3211625)) (node (lf 56628003282983) (lf 7047028807) (lf 1925327) (lf 95667712540696)) (node (lf 4094009357) (lf 62127843418129) (lf 136905574121656) (lf 133052584837166)))) (node (node (node (node (lf 9597689991) (lf 126456320278586) (lf 9597689991) (lf 9597689991)) (lf 11745452175) (lf 63228026183699) (lf 1056889)) (node (lf 1187857) (lf 170428060852262) (lf 14698569883) (lf 3440961)) (node (lf 14698127515) (lf 139100905906333) (lf 136904835670185) (lf 3391859)) (node (lf 7046766631) (lf 58829979607051) (lf 63228563054643) (lf 113260167282716))) (node (node (node (lf 756688309946753158) (lf 119860592590926) (lf 756688309946753158) (lf 756688309946753158)) (lf 797232803100295312) (lf 1745107) (lf 3211529)) (node (lf 5570256915) (lf 8120639529) (lf 1135026967093543068) (lf 3440975)) (node (lf 12684861581) (lf 581699) (lf 129207851638955) (lf 3539325)) (node (lf 1400875) (lf 7315496973) (lf 68727329415253) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 14630559834) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 1777753) (lf 3309861)) (node (lf 954862087519248530) (lf 33539064422427) (lf 860261) (lf 3318163)) (node (lf 1859747) (lf 56630687883271) (lf 139104127639725) (lf 117657408552976)) (node (lf 102816082649227) (lf 12322785372643846045710) (lf 1135041812513849524) (lf 16912449571))) (node (node (node (lf 43433863536651) (lf 136354877866086) (lf 43433863536651) (lf 43433863536651)) (lf 7852204085) (lf 16711885013) (lf 3277107)) (node (lf 48932092846089) (lf 4094124077) (lf 66528037642343) (lf 3391851)) (node (lf 56628540137479) (lf 14564270279) (lf 1695919) (lf 113259898847256)) (node (lf 12684992683) (lf 14027448465) (lf 2072701) (lf 12214362166))))) (node (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 14027399313) (lf 1711438235534458940)) (node (node (lf 113809185431691) (lf 138554169589866) (lf 113809185431691) (lf 113809185431691)) (lf 16443154611) (lf 16711884953) (lf 3473719)) (node (lf 14563877001) (lf 68723570860061) (lf 66528037642313) (lf 3244397)) (node (lf 100616656707719) (lf 14027399305) (lf 62129722499121) (lf 128653061865496))) (node (node (node (lf 11208351879) (lf 138550948364346) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 133605092909203) (lf 3227907)) (node (lf 82209907429036952849072136) (lf 12282388647) (lf 2072795) (lf 3178821)) (node (lf 12550627467) (lf 4094107697) (lf 59930564976683) (lf 3252619)) (node (lf 11879653543) (lf 129207314800843) (lf 134706483716307) (lf 128653330300956))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 32439284441139) (lf 1745045) (lf 3490065)) (node (lf 1728659) (lf 136901614297241) (lf 1769680) (lf 3408215)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 62129722712109) (lf 3473791)) (node (lf 58827831894059) (lf 1712333) (lf 112434676543674628493180980) (lf 14631067738))) (node (node (node (lf 24740957921293) (lf 136354072559706) (lf 24740957921293) (lf 24740957921293)) (lf 133603213631667) (lf 66526426882073) (lf 3162411)) (node (lf 12282175623) (lf 103916399648939) (lf 1612345848116297798) (lf 3342691)) (node (lf 1482915) (lf 127008023109831) (lf 1135037413930401964) (lf 131951059927056)) (node (lf 1417261) (lf 13893197967) (lf 13872528070710125199416) (lf 113261375242286)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (lf 26941189349391) (lf 1728595) (lf 139104597409980)) (node (node (lf 13892722831) (lf 136355683172466) (lf 13892722831) (lf 13892722831)) (lf 16443220149) (lf 52232909840411) (lf 3440955)) (node (lf 50029725442059) (lf 8389107741) (lf 108807751488355205353373736) (lf 3375473)) (node (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 13577380161131920359472) (lf 138548666662936))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 7583703085) (lf 1089988771796639890) (lf 3350935)) (node (lf 936828446616682632) (lf 3825655849) (lf 2072789) (lf 3211591)) (node (lf 120409073868939) (lf 8657444897) (lf 1630362445917274154) (lf 3449251)) (node (lf 12416589993) (lf 981897982156300426) (lf 134156727894226) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 14362124374) (lf 5033385995) (lf 5033385995)) (lf 63225475784723) (lf 12617996333166656897094) (lf 3391773)) (node (lf 15944596496403) (lf 1116994424628740264) (lf 106994141352965631956762658) (lf 3539287)) (node (lf 319523) (lf 14228750536) (lf 68727060930637) (lf 85771570872336)) (node (lf 90068884478223274941366282) (lf 1695823) (lf 136905641320629) (lf 15704809578))) (node (node (node (lf 112709673787531) (lf 16107044965) (lf 112709673787531) (lf 112709673787531)) (lf 8929043885775664726162) (lf 119311441764505) (lf 3359023)) (node (lf 14429905043) (lf 103366643826858) (lf 15638257891) (lf 3457383)) (node (lf 98967590600866) (lf 1035945575865442438) (lf 1974479) (lf 85772107743256)) (node (lf 7315234859) (lf 44535523155985) (lf 136905641238713) (lf 126455514972206)))) (node (node (node (node (lf 4764852231) (lf 117660227125306) (lf 4764852231) (lf 4764852231)) (lf 1360113478899384334) (lf 63227623530515) (lf 8658067569)) (node (lf 13892706439) (lf 31339772796967) (lf 1558297154224209946) (lf 3350935)) (node (lf 10537361555) (lf 103916399599773) (lf 128108608430249) (lf 3482023)) (node (lf 3288670247) (lf 58829979623499) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 16643981379) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 7852433491) (lf 3547567)) (node (lf 1204243) (lf 3825639449) (lf 2072733) (lf 3391821)) (node (lf 10478020867438799962132) (lf 1441222253529661472) (lf 15772442827) (lf 3391869)) (node (lf 15637881001) (lf 5436448843) (lf 2007157) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 133055269191766) (lf 10403045515) (lf 10403045515)) (lf 63225878437907) (lf 14564384979) (lf 3195173)) (node (lf 117108525703317) (lf 1531963) (lf 133056343859362) (lf 3473755)) (node (lf 1368227) (lf 56630687948871) (lf 110016824868412175078228012) (lf 100065222246416)) (node (lf 102815948431499) (lf 43435743043599) (lf 139104933028021) (lf 16241680498))) (node (node (node (lf 25839664226311) (lf 128658296356966) (lf 25839664226311) (lf 25839664226311)) (lf 4094074931) (lf 136903762043081) (lf 3506479)) (node (lf 14429905031) (lf 102816283967642) (lf 15504007335) (lf 3228009)) (node (lf 30239724199943) (lf 5973352521) (lf 1925295) (lf 100065759117336)) (node (lf 7315365933) (lf 14027448525) (lf 136905573990584) (lf 136351119769646)))) (node (node (node (node (lf 1122439) (lf 128655343566906) (lf 1122439) (lf 1122439)) (lf 792729753094504590) (lf 133605092925651) (lf 1056881)) (node (lf 44532435656719) (lf 170427993702438) (lf 14698504347) (lf 3473729)) (node (lf 102814874558611) (lf 851282596235411612) (lf 1080992019110232232) (lf 3424627)) (node (lf 3825606697) (lf 99739700883462732043010058) (lf 1666395641519816786) (lf 117658213859356))) (node (node (node (lf 900803498022609030) (lf 13825253454) (lf 900803498022609030) (lf 900803498022609030)) (lf 1080961229026328744) (lf 16443416787) (lf 3227913)) (node (lf 5570453523) (lf 8120639513) (lf 6376087639) (lf 3457359)) (node (lf 846763051944411276) (lf 614467) (lf 1062978719843958954) (lf 3359103)) (node (lf 32438747504683) (lf 12249124497688531386380) (lf 68727597867093) (lf 13825761358))) (node (node (node (lf 13624369291) (lf 126458467762266) (lf 13624369291) (lf 13624369291)) (lf 133602945179827) (lf 66526426882133) (lf 3326245)) (node (lf 1253523) (lf 1414163272303001642) (lf 893029) (lf 3514795)) (node (lf 434217) (lf 98531217821732469624815622) (lf 139104396091597) (lf 119856431841296)) (node (lf 129205167055019) (lf 12322848423588720623630) (lf 1135043461982617780) (lf 16912769148))) (node (node (node (lf 43433863536647) (lf 138553901154406) (lf 43433863536647) (lf 43433863536647)) (lf 7852236853) (lf 14564368537) (lf 3309875)) (node (lf 10330573028833030774804) (lf 4094124061) (lf 62129454243913) (lf 3457387)) (node (lf 88858040197222780681601030) (lf 15638012103) (lf 1080992568866095278) (lf 117657945423896)) (node (lf 15906218155) (lf 16174948557) (lf 68727329366077) (lf 113261912113206))))) (node (node (node (node (node (lf 1335431) (lf 128655075131446) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 132505178546321) (lf 16980549869)) (node (node (lf 9731956871) (lf 133057014022256) (lf 9731956871) (lf 9731956871)) (lf 12685090997) (lf 136903761928345) (lf 3522871)) (node (lf 972878684850651272) (lf 4094074909) (lf 66528037642281) (lf 3309933)) (node (lf 127005875314855) (lf 15638143177) (lf 13577380161132188991568) (lf 131951596797976))) (node (node (node (lf 1368199) (lf 13825065027) (lf 1368199) (lf 1368199)) (lf 3288719377) (lf 133605361344659) (lf 3285391)) (node (lf 114908697059465) (lf 101167352135846) (lf 1794205) (lf 3227973)) (node (lf 14698111115) (lf 4094107681) (lf 58830516477995) (lf 3375481)) (node (lf 12416524455) (lf 120410416439435) (lf 134706483716275) (lf 131951865233436))) (node (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (lf 63225610018867) (lf 1761367) (lf 3522833)) (node (lf 12013756563) (lf 136901614280857) (lf 1859683) (lf 3424599)) (node (lf 2214830097) (lf 1679561) (lf 68726792478797) (lf 3506559)) (node (lf 58827026554891) (lf 15906513101) (lf 112434676557187076642734132) (lf 15435874339))) (node (node (node (lf 42333143965709) (lf 138553095848026) (lf 42333143965709) (lf 42333143965709)) (lf 133602945163411) (lf 66526426865689) (lf 3195179)) (node (lf 14429905049) (lf 103916399583387) (lf 1612345848116297766) (lf 3359079)) (node (lf 1417385) (lf 963883583378350214) (lf 1135039063399170220) (lf 133050571571216)) (node (lf 3288703019) (lf 936862535504150670) (lf 13872528070710125068344) (lf 117659421818926)))) (node (node (node (node (lf 89070240874630) (lf 138550679928886) (lf 89070240874630) (lf 89070240874630)) (lf 25841409253391) (lf 50033618231379) (lf 1056863)) (node (node (lf 11745222795) (lf 138554706460786) (lf 11745222795) (lf 11745222795)) (lf 16443154581) (lf 50033349713947) (lf 3506491)) (node (lf 50031738724379) (lf 95509714816837451367415836) (lf 136905372803303) (lf 3408241)) (node (lf 8486285992611741450374) (lf 1663051) (lf 16175177905) (lf 10469269532))) (node (node (node (lf 40133852274697) (lf 15704342595) (lf 40133852274697) (lf 40133852274697)) (lf 7583703081) (lf 1089990970819895442) (lf 3449251)) (node (lf 936845489248256140) (lf 3825655833) (lf 1745053) (lf 3244363)) (node (lf 8043618171440365453450) (lf 1441184869865881632) (lf 1630361895557480490) (lf 3187075)) (node (lf 11879653513) (lf 1053955576194228362) (lf 134156727894194) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 126458199326806) (lf 5033517067) (lf 5033517067)) (lf 32439284424723) (lf 1540282755513507922) (lf 3522845)) (node (lf 29139004497941) (lf 1116994424628740248) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 352291) (lf 1630279) (lf 68727060930605) (lf 9663963152)) (node (lf 90068884532266470469812234) (lf 44535523139599) (lf 139104664576213) (lf 16107044899))) (node (node (node (lf 95118293049483) (lf 16241279077) (lf 95118293049483) (lf 95118293049483)) (lf 8929061900174174208146) (lf 14564384969) (lf 3408175)) (node (lf 1499271) (lf 103366643826842) (lf 128108608643271) (lf 3506535)) (node (lf 1368103) (lf 1646665) (lf 1974447) (lf 10200834072)) (node (lf 4094042157) (lf 62127843434569) (lf 136905641107641) (lf 128654538260526)))) (node (node (node (node (lf 4765048839) (lf 119859250413626) (lf 4765048839) (lf 4765048839)) (lf 1360112928808026126) (lf 63228026216531) (lf 1056893)) (node (lf 13892968591) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3375425)) (node (lf 10537361547) (lf 139100906021037) (lf 136905372803273) (lf 3539313)) (node (lf 3825541159) (lf 58829979639883) (lf 64329148555347) (lf 102265050841116))) (node (node (node (lf 110512261177481) (lf 16912449603) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833297) (lf 7852466261) (lf 3383707)) (node (lf 3422724115) (lf 8120639541) (lf 16980287645) (lf 3359055)) (node (lf 10478020867438799962124) (lf 1441222253261226016) (lf 15772442795) (lf 3416479)) (node (lf 15637749897) (lf 7315497035) (lf 68727597867123) (lf 12482723875))) (node (node (node (lf 11476787339) (lf 136353804124246) (lf 11476787339) (lf 11476787339)) (lf 92487031301390908245950482) (lf 14564384967) (lf 3227941)) (node (lf 954848893111279762) (lf 33539064487979) (lf 133056612294818) (lf 3490139)) (node (lf 1400995) (lf 47834057990151) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 129205167038635) (lf 52232104534031) (lf 1135043461982863572) (lf 16643981347))) (node (node (node (lf 43431850270727) (lf 131956831289446) (lf 43431850270727) (lf 43431850270727)) (lf 3557187605) (lf 119311441666201) (lf 3522863)) (node (lf 963870386017157254) (lf 1548349) (lf 1044962122311188646) (lf 3342697)) (node (lf 56628540203047) (lf 7047094345) (lf 1892559) (lf 102264782405656)) (node (lf 7315234829) (lf 14027448521) (lf 136904768684216) (lf 138550143057966)))) (node (node (node (node (lf 11208302727) (lf 131953878499386) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 133605361361107) (lf 3162371)) (node (lf 44533509398537) (lf 101717107957927) (lf 120410617757850) (lf 3506497)) (node (lf 102814874558603) (lf 1135011022429913244) (lf 1117020816129196200) (lf 3506547)) (node (lf 7046832169) (lf 99740291233316286277107722) (lf 1666395641519816754) (lf 119857237147676))) (node (node (node (lf 900812294115631238) (lf 126457662455886) (lf 900812294115631238) (lf 900812294115631238)) (lf 1080961229026328720) (lf 1777877) (lf 3293453)) (node (lf 1220755) (lf 136901614297269) (lf 6376087631) (lf 3490127)) (node (lf 1269903) (lf 680003) (lf 1941613) (lf 3383707)) (node (lf 58827026571307) (lf 14027432139) (lf 68727597867061) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 128657491050586) (lf 13624500363) (lf 13624500363)) (lf 133603213615283) (lf 48934106603545) (lf 3162407)) (node (lf 1253511) (lf 1414163272303001626) (lf 958565) (lf 3162467)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 139104396091565) (lf 9664503824)) (node (lf 129205167022219) (lf 12322848423588720590862) (lf 2039929) (lf 100067235512366))) (node (node (node (lf 9961593089371192508422) (lf 131957099724906) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 93091568025198314593337364) (lf 136903762026649) (lf 3424565)) (node (lf 10330573028833030774792) (lf 8389107771) (lf 62129454243881) (lf 3539307)) (node (lf 88859811120682653817520134) (lf 13490512009) (lf 1974385) (lf 119856968712216)) (node (lf 12685025453) (lf 14027432081) (lf 1711438235534524524) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1552449c42108b1 0x8a43a9489589ba 0xd0427248978462 0x54c27348998676) (w 0xe041a6489b829a 0x227e44b858c913b 0x1a5c373c73f0dcd 0x228e39686709143)) (q (w 0xbba452c73f0d2d 0x18d435048a78182 0x22a608482ee8d43 0x1a6c455c72d0e55) (w 0x1cac3968710915b 0x22c61188336915f 0x19b223bc4770699 0x13ec2f148b38e7e))) (q (q (w 0x22de3a38610916b 0x1cf430848b98c66 0x22f639388bb8c6e 0x196a45fc73f0d11) (w 0xd140af86a90db6 0x230e45e85e69183 0x13ac462c6310dd9 0x232645e88b4918f)) (q (w 0x1df2336c8a50cd9 0x1cfc38648cb81c2 0x1634467c73d119b 0x1c12468c4fb0c22) (w 0x57c2aa86570e4a 0x191636e86448aab 0xbc2469c1770421 0x1c3246ac1090376)))) (q (q (q (w 0x99417648d79166 0x236e114833691b3 0x237630886350e91 0x1e9a46fc2fd0f55) (w 0x13ec44f48e185fa 0x238e0e28212913f 0x23960ac8269001d 0x95c329872f0cf1)) (q (w 0xac414b467982be 0x23a617f833091cf 0x23a2475c2890bb9 0x23b611482110cda) (w 0x89611285070b11 0x1622477c01f0081 0x150427d85e9115e 0xbdc45448af8c26))) (q (q (w 0x23c6140826a9153 0x23ce0fd81fd0c19 0x17da47ac8bf0d2d 0x17242d848f7890a) (w 0x23ee24184c491f3 0x1ffa47ec3f90989 0x50247fc0e101c6 0x1f040074901812e)) (q (w 0x1cca482c08f1207 0x1c5435e49078c6e 0x242e24285f89213 0x1afa486c4030989) (w 0x243e33a86bf8dba 0x1a62488c62f0d05 0xcd4489c7350e6e 0x245e39f86ce922b))))) (q (q (q (q (w 0x1a2a319c6330d1d 0x18cc36b49198e6e 0x1f163e2800e8c67 0x216248dc9170e65) (w 0x3a48ec867097a 0x1ee4007491f8fba 0x248608a81170f73 0x12b4491c3f70699)) (q (w 0x248a492c4c50962 0x1d0c30849278946 0x24ae258834c9253 0x24b6492848308fa) (w 0xd3246ec8dd0d0d 0x11da497c4b1095a 0x1304425446d88da 0x18c43394477897e))) (q (q (w 0x24ce34e82151263 0xd3249ac2a90535 0x12f4400493787ea 0x49c00749398ffe) (w 0x13043e0884b0246 0x1cfc340493b897e 0x24fe45685e6927b 0xa6c4a0c93d0d2d)) (q (w 0x251612182de9287 0x1b0a4a3c72d0d8d 0x1ed400746c38e7e 0x252638a87448f6b) (w 0x854339c6110ce6 0x19de31a86769297 0x1aea4a6c6cd042a 0xac442b494f928e)))) (q (q (q (w 0x1cdc39a49518ffe 0x2556048814092a7 0x24b44074957824a 0x49400749598ffa) (w 0x964313867a92b7 0x1f040b642598cb2 0x19ee35283448c4f 0x19723eec7dd02d9)) (q (w 0x502316c15f0c5a 0x17242fa465d811e 0x256a4afc48512bb 0x16c17647c18f82) (w 0x4843e2495b85de 0x16ba4b0c129024a 0x24cc19a49638b92 0x259e39f86b692cb))) (q (q (w 0x1b424b4c403125d 0x25ae36286d18e6e 0x17dc4b6c517125d 0x25c630d885692df) (w 0x25ce40789691011 0x213a4bac5c90be1 0x1a0a4bbc8530a1e 0x4e406d48a39146)) (q (w 0x21724bcc28b088a 0x25f643c897b882e 0x25fe17f82fd0f59 0x184419a88a50e79) (w 0x1e8a4c0c30d114b 0x20824c1c81b05fa 0x1fda4c2c7a905fa 0x22124c3c793061a)))))) (q (q (q (q (q (w 0x13a24c4c7a5061a 0x1ec4007498b89f6 0x1ef63de800e8f63 0x1d1a0c7c155031d) (w 0x18c438947478dba 0x1be639f86f8931b 0x1a2631b868905c1 0x263e18281c505c1)) (q (w 0xb3e1688169059d 0xcda168c227066d 0x264630782271266 0x1c6238ec72d0e39) (w 0x5ac16649938e7e 0xf041d7499582ce 0x6b411d43af893e 0x180c48983328477))) (q (q (w 0x20040bb885c932f 0x26460bb89909333 0x1cca4cdc9130c05 0x1c624cec5290df2) (w 0x1c9c2f44719920e 0x1ca64a98728920f 0x187a4cfc5e50bfe 0x432989a18e5e)) (q (w 0x6fc0e389a382be 0x269e39b871a934b 0x1ba24d4c1c5042d 0x220a374c71b0e6e) (w 0x19b419a471b8562 0x89c17f89ab8426 0x187c00049ad8c1e 0x254c387461f8c42)))) (q (q (q (w 0x1a2c39b866e8c43 0xabc158878a935f 0x23d647a82e09363 0x26ce41181c50fe9) (w 0x85a4dac2b10fbd 0x18d434849b782ee 0x1a462db86028c6b 0x13524dcc17709d5)) (q (w 0x22fc39944d582b6 0x26f631886849377 0x241a4dfc2b1066d 0x13ec2f4490789f6) (w 0x1ade46686b69383 0x18c434e48cd8b1a 0x9442d147138e26 0x27164a082989387))) (q (q (w 0x126c17849c78666 0x1bf638a86fc9393 0xb7a4dec9bd0dd9 0x71429649cb84a2) (w 0x1bee39b86fa939b 0x84a4e7c63505b9 0x16d42f348d791ae 0x274e27c84e493a3)) (q (w 0x249a4eac5b71091 0x275e26289278942 0x22c24ecc3890165 0x89c3b248b18c1e) (w 0x82411489db8fe2 0x276e44b89da93bb 0x18124efc60f1381 0x13e42f849e18a82))))) (q (q (q (q (w 0x1b0e361870c93c7 0x162a4f2c421093d 0x1cb437549e78a82 0x27ae251834c93d3) (w 0x16224f6c43f0699 0x27be10884e70a46 0x27c622083890699 0x27ce234846f0699)) (q (w 0x228e14d88a30421 0x16224fac4810699 0xb4a4fbc6050c42 0x15c426a49f982ce) (w 0xa242ed49fb8a7a 0x27aa4fec5f10bee 0x11942f349ff8942 0x8fa501c5b71403))) (q (q (w 0xa6a11fc24102ce 0x17c2120c4e9137a 0x13e42fb49bd8b6a 0x27ba503c2a9140b) (w 0x18c438686710dda 0x1a0c34286370c5e 0xacc27d829b0d02 0xb2a317c1770c1e)) (q (w 0x6d428e46318502 0x1812340c5f10bea 0x14b2341c60f133a 0xfdc49b46858dfa) (w 0xfec04683e6933b 0x1f1425e890293df 0x1dc63b8800e9413 0x18de31b87330c09)))) (q (q (q (w 0xd1400089a10d49 0x334017802b0d4b 0x50c07e80ff01a2 0x15e42ba84d2805f) (w 0x91412789a281a3 0x182414685dc9343 0x211c25f88649417 0x5860b0800e941b)) (q (w 0x283e3e284bf0f79 0x502508c4030699 0x12fc3fe4a138102 0x12fc3bf4a159002) (w 0x131c2d74a178ef6 0x286e1e284c49433 0x28761a3834b0912 0x11dc41d84bd1071))) (q (q (w 0x287e1e083b088ef 0x28863de84c11205 0x99417a4a238046 0x21042608850944b) (w 0x1d6c2608758944f 0x1f9426087e69453 0x214c26088429457 0x205425e8816945b)) (q (w 0x212c087879c945f 0x28a41138a2a9463 0x1f92519c9db0ada 0x276c2b68759044e) (w 0x213c25e885c946b 0x1f9c25e87e8946f 0x1df425e877e9473 0x1f7c15787729477))))))) (q (q (q (q (q (q (w 0xabc0bb8782947b 0x28fe14c829d147a 0x2182520c60f13c1 0xc8a521c853097a) (w 0x3da304c609051a 0x291624f89e5018a 0x16b21b3c37b06cd 0x292620f8a478886)) (q (w 0x6d62f881b50be9 0x250614c8941066d 0x127a12cc25902bd 0x9942d94a4b8782) (w 0x293e2db88c2949b 0x1244528c6d10e81 0xe643524a538c22 0x13442d64a558722))) (q (q (w 0x185c186833294af 0x186c49f833294b3 0x296e1e48564927f 0x184252ec12905dd) (w 0x18dc3674a5f8c3a 0x14ec17a46378922 0x1b3e2a085288a77 0x86010837f0081)) (q (w 0xdfe20c840f0d49 0x1066241847d0699 0x284223ec47b13e9 0xa3417643fd87fa) (w 0x6c02049f5850a 0x1842508c0b3015e 0x1b7438f4a618e82 0x1b5a531c6d70b3a)))) (q (q (q (w 0x8bc2c448b99172 0x196c0af84ff14cb 0xc2c1a286a90db6 0x17fc302843704fa) (w 0x16ba533c70d0e66 0x4640a04a6984ca 0x29962838a6494d7 0xa62536c11b0281)) (q (w 0x1d1430848dd91ba 0x1af635e87150e8b 0x1b2a537c1df1449 0x29823a3c6110e8e) (w 0x29ce39a8a718e6e 0x1cdc3a04a758bfe 0x1aac1a247358e6a 0x18444a486ec8d57))) (q (q (w 0x1fc427d86ed89ca 0x252607387728e83 0x1f8253bc9130c09 0x1b743654a7985fe) (w 0x184439a86048d97 0xb8c31a87488e6b 0x1a8452c4a7b8c22 0x1a1e351868694fb)) (q (w 0x116253fc3050f25 0xc1416f4a818052 0x2a041b484589507 0x2a1e2388680950b) (w 0xa9c544c027031d 0xa9c0b48a889517 0x2a3621e86809513 0x1cac396874314bd))))) (q (q (q (q (w 0x1cae3ef82b30bd2 0x1392467c8cf0c21 0x1a9c1a24a5f89f6 0x1a2e538868a8d4f) (w 0xa341774a7185c2 0x2a4628785f0951f 0x2a4e23885731509 0x185454ac92f0fed)) (q (w 0x16d44c38602952f 0x2a6622d86810966 0x1fda54dc4a30fd1 0x6ac28e4a9d8962) (w 0x1cb43638450953f 0x180a363c3550e86 0x2a643634aa18b6a 0x1cf439f87330bf6))) (q (q (w 0x1fc454b87ed0c22 0x15cc3f28a2b069a 0xd3454e8a930fce 0x2a4e26384e48d8f) (w 0x16b21a2c6a90689 0x22d427285b5098e 0x1cfc39687270dd6 0x13ec30c873d0e86)) (q (w 0x16cc14285dc8d53 0x3cc39546eb8b5a 0x1fd427d8619097e 0x1dcc54d87ed0fe2) (w 0x1f94542845b08e6 0x1cae363834d0ae6 0x15cc3f283550dd9 0x1fd427d8619097a)))) (q (q (q (w 0x1bac26387ed0fe2 0x1cac3f386c70bf6 0xcca363c34d1536 0x2a52376c2bd028a) (w 0x1aa430846c78d8e 0x13ac0cd850c8d53 0x11c4542419b89ca 0x1b1e2b486c68e57)) (q (w 0x1b5a39ec47f0be9 0x15a434046d78dba 0x1b1c2e5834b08fa 0x1d0e096849e8e7f) (w 0x1fb254ac8c90fe1 0x2a543f64a978e82 0x2a662638a96952b 0x1b1a551c4430d8d))) (q (q (w 0xd543544aa588d2 0x15cc2b487e50fe2 0x2a943f3845b0fda 0x1d02354c73f0fea) (w 0x1fd43f687e706aa 0x1f942b485ad098e 0x1cfc2b98a850ae6 0xb7a354c6a91546)) (q (w 0x11a4542468b8d16 0x15cc551ca2b0e83 0x2522354c6c70d52 0x1fda4a4c9b5057a) (w 0x1fd43548613095a 0x124a354c6c70e7e 0xfa42c646c78212 0x184452884928e7f)))))) (q (q (q (q (q (w 0x1312528c10f136b 0xd5454b4aa5887e 0x2a9e1fd889e952f 0x1aa2554c35507b1) (w 0xd9422c46a98ae2 0x2aae21d86a886cb 0x2aac556c0c50855 0x115450d4aab8d52)) (q (w 0x2aac20e834d155f 0x2a543fa4aab8d52 0x2ace15783369563 0x1aa4555841f13d5) (w 0x1aa61f48aa6883f 0x134a477c1a911dd 0x56413744d382b6 0x6360aa818c84df))) (q (q (w 0x9b226bc15b09ad 0x55c0f0426d82b2 0x6460aa819083c3 0x9aa138c15904e1) (w 0x55c0f1426b82b2 0x23c60ac88f083c7 0x282a068c15b01a1 0x53c0e64a0b8886)) (q (w 0x22d630c88b4839b 0x1712284c4db0a11 0xcec1ae45c589be 0xe7e19e839e86bb) (w 0x73a1cec33d0739 0x136c28541cf829e 0x143626d850c8a17 0x170a2e3c4df0b8d)))) (q (q (q (w 0x54412b45c389be 0x5f60a6817c84af 0x154a2abc4dd0aad 0x53c0e5455389ba) (w 0x5fe0a6817e8397 0x132a266c1530999 0x54c26744cb82a6 0x89630c8224899f)) (q (w 0x23b233cc1510cf1 0x53c4d248ed8c3a 0x295619e8a54934b 0x26021bfc33f06fd) (w 0x185c53349818c2e 0x18a6314800094cf 0x2315c62b0001 0x189400046238c46))) (q (q (w 0x6631c80188003 0x57a312c65302bd 0x195c0af46398caa 0x195632c815e8ca7) (w 0x9fa0afc65b02bd 0x1ad41de427f8cfe 0x18463a48610877b 0xef2326c7370c99)) (q (w 0x1cb432443bd8e6e 0x9fe396827e8c93 0x192a321c7150c85 0x1a8c323464b8dba) (w 0x193e351864e8c8f 0x1b7a00cc6a30031 0x1cbc32f46578e5e 0x196e39786648cb3))))) (q (q (q (q (w 0x199a32fc7310e05 0x1cc431146658e62 0x18e639886388c47 0x18f2333c7250dc1) (w 0x1c94330463d8e4a 0x19fe39286f48cc3 0x194a000c7250001 0x1c9435346538e4a)) (q (w 0x195638586548d47 0x194231fc6db0c7d 0x1b6c35846518db6 0x18a636d86288d4f) (w 0x18aa1a2c6db0689 0x554007462b8d2a 0x5960b2800e82ab 0x3a0adc15b001d))) (q (q (w 0x564007415782ae 0x58e0b1800e82b3 0x3a34ac7c9001d 0x1f4400746b18faa) (w 0x1b6e3c8800e8d6b 0x3a36ec7d9001d 0x1d4400746df8f9a 0x1e003816c801f)) (q (w 0x5b2005c00b02d9 0xd04266400d801a 0x132e1a084ca82db 0x5b2266c341099d) (w 0x1364265416d89b2 0x133626c84cc8997 0x227a267c61711d1 0x11741a246e18c32)))) (q (q (q (w 0x185c3fb46f588c2 0x1c2e30d87f48e07 0x1f9438ac3971551 0x107c2698a468e4b) (w 0x1ae2396c34d0876 0xfe4392472f8da2 0x43c541472587d2 0x1cde15088f08e63)) (q (w 0x1d2620f84d30b59 0x162430083250bc9 0x22ec4c689530e4e 0x63a3a8c74514c2) (w 0x1c0ac4791803e 0x12cc3c947c98016 0x32c557842a8f9b 0xbf419947d18696))) (q (q (w 0x134c3e885ae8fab 0x1d263a4872d083e 0x16ba3e8ca1b0e59 0x1baa3ecc42b0196) (w 0x1cb4269834b0962 0x1ca445a489f883e 0x140428188c08e53 0x23a601180f68a03)) (q (w 0x22ec51c80e3147d 0x1cc43f082650fbe 0x1cec39986870c6a 0x90c2e487f70fd2) (w 0x1d2444f84d30b66 0xc343014a3f883e 0x16d42598793147e 0x1d2444f85c90fee)))))))) (q (q (q (q (q (q (q (w 0x29fc301489f8e5a 0x16c0f04a3f8966 0x177417782ed02d6 0xc8a53fc92f1416) (w 0x7ec0f04a8383f6 0x2aa617a8aa785de 0x1a5a555c0090192 0x22a42494aaf9176)) (q (w 0x298439986d10c06 0x233c2c54ab59176 0x2ae616d852c956f 0x16a41a5841f14fd) (w 0x29fe3968749113e 0x1ccc45d84551471 0x1f8449787f7147e 0x227c2da872d14fe))) (q (q (w 0x113a51fc7d10e92 0x28e453fc8b70d96 0x116c51f84710fce 0x1f4644f840d0fa2) (w 0x1f4438585c90e05 0x128c39647038e92 0x253c1f047038e06 0x1d2621d8a468e5b)) (q (w 0x1f462d7843d0b65 0x1cc44fc1090281 0x1b5c1ee8495129f 0xe5c3a288b71212) (w 0x291e118858a947f 0x1b3c55dc56b0fe1 0x2af61cb87450dfa 0x2af455fc5770fc9)))) (q (q (q (w 0x1fbc3f484c70fee 0x28e41b287e4957b 0x1fa455e8ac1897e 0x1284256843b0e92) (w 0x1bf43a24abd887e 0x2b0e3f787f10d9e 0xd34381841f1579 0x2b1608c82ee957b)) (q (w 0xcd2563c30b0c59 0x1252564c897130e 0xc1408786051236 0x2b362e58a909597) (w 0x2b3e1ab83510d49 0x2b4617f87130669 0x2af2569c8cf0b0d 0x131c2944ad59436))) (q (q (w 0x103439986eb0df2 0x12cc4c386370c0a 0xcda56bc5fb0696 0x150456b4ad9955e) (w 0x2b6e4ad81e095af 0x78235ec6bd07b9 0x6ec5124add80ae 0x12542968a3d0212)) (q (w 0x1a8448b86f914b2 0x514302873b0e66 0x2b5c2428773061a 0x1fbc2a08acb0fc2) (w 0x107c3f88ad5157a 0x1f3420f87ef072e 0x107e3818abf157a 0x17a23e6c19d0cf1))))) (q (q (q (q (w 0x1c0a51ec337115a 0x16c220fc41f0ad6 0x2b5e1218ad5881a 0x107e55e841f1539) (w 0x1cd250cc2431431 0x1cd63f787f10a82 0xa9a54ec541156d 0x121450d4ab7834a)) (q (w 0x9945538a2495bf 0x2af420f8a9a954f 0x1fa425f8abe883f 0x1c0c55e841f0946) (w 0x2a6e23d8acc883f 0x1c0c55d861d083d 0x1aa455188ba883f 0x180c3998739131a))) (q (q (w 0x16dc21d84af130e 0x12b43fb841f0fe6 0x1aa63f687f1069a 0xf7a381c9530c05) (w 0x295239cc07706b2 0xd3c1ec4aa38836 0x15a439287ee9577 0x12fc3f68a850fce)) (q (w 0x1ccc4b383f90fca 0x10fc35489870c06 0x12843f484af0876 0x107c3f987f50b6e) (w 0x1aa61a684ad0fee 0x124a392caa50699 0x1aa43924abd9236 0x1c9653986028d53)))) (q (q (q (w 0x12bc3fb8abf930e 0x107c3f987f50b6e 0x2b861a684ad0fee 0x2b84560cac10fd1) (w 0x128421d843f0d52 0x10fc34046a9869a 0x1aa41a68ae18886 0x15041cb863695c7)) (q (w 0x15dc3f787e50c6f 0x2b9620b89870ae2 0x13c63f384f108b1 0x17c42788ae50fed) (w 0x10ec256843f15c6 0x12843f484af0886 0x1aa420f87f3069a 0x2b0454344f18fe2))) (q (q (w 0x128421f84f11472 0x1aa41a684430876 0x124436b86ee89e3 0x2b061cb835509ca) (w 0x15b43f787e50992 0x1caa571c4170ad2 0x2b8c3f38ae58ada 0x107c3f985f109f2)) (q (w 0x1fb425087e90876 0x110c21f84f11522 0xcca571c6a9069a 0x2b9451c4ae7955e) (w 0x1aa42788a9115c6 0x1284221843b087e 0x2af430144f1869a 0xce2354c305021e)))))) (q (q (q (q (q (w 0x124a19cc73b0d42 0x1cc630187310b32 0x2ad44d382430b41 0x2aec22c473b94c2) (w 0x2aee0a48336956b 0x295255ec2bd149d 0x2b961ab8ae386a2 0x154e2a983450e0d)) (q (w 0x1422383c56b1509 0x1ec2284c6390de6 0x230231cca810182 0x24fa379c54f0a9a) (w 0x17d2574c2bd05fe 0x2bae30182a90b6a 0x1cc2576c2ff1149 0x1c4c2c64731821e))) (q (q (w 0x2902578c33715df 0xcd248ac30d122a 0x286c2784a4195de 0x42412182ee95df) (w 0x1b4e38e86d295e7 0x1f82531ca630921 0x1e4c2db86a90e76 0x2af43b946a98966)) (q (w 0x105c3f38abd88e6 0x1fcc278845b0d52 0x294a354c7f5083e 0x12c42784a53872e) (w 0x2bbc3f486a90fee 0xd3c20684588d53 0xd3257ac3d90922 0x1c2225bc4b70972)))) (q (q (q (w 0x6742f244b98c5a 0x17fa57bc5070b1a 0x3142174af98a82 0xd5c2284afb88b2) (w 0x17462e885ae95fb 0xe7a57fc6e30995 0x2c061ef83d90092 0x1bda33fc67f0e09)) (q (w 0xd8422c4b038c5a 0x29e61778a78960b 0x782583c5b715f1 0x2a22584c2f5062e) (w 0x9b2544c5dd11d6 0x2c361788b0b8506 0x90c14c4b0f85ea 0x2c4e34b83369623))) (q (q (w 0x2c560ef811f05e1 0x129c3c983050e49 0x1fdc3f987f50b6e 0x124c16c8602962f) (w 0x1c7436889530b42 0x1fa420b892914c2 0x1fcc2db87e7162e 0x294a16cc7f50fee)) (q (w 0xb643f04b17882e 0x8bc15d84ce85b3 0x90c29182dc9633 0xd5428185af09ca) (w 0x18b42b587ed09a6 0x16d42df85bd0d56 0x181430185490a8e 0x298431a89e912a6))))) (q (q (q (q (w 0x15a43f786111252 0x1fd43d787e30fd6 0xc1420f836f0fce 0x1fdc16c84a70f26) (w 0x2a5c3f645038fc2 0x16f458c86f28a47 0x254c30286030b7e 0x1fc43088a610d42)) (q (w 0x129c3c983050a06 0x1fd43d787e30fd6 0x107c1b787e10fee 0x134c375450385b2) (w 0x1fa4529840d0ad6 0xb6420f83490a06 0x1baa54bc5690fde 0xe4437a4b1b881a))) (q (q (w 0x1bac206844d0922 0xd5426384cd0dc6 0x14842b887ed0a46 0x1f9c3fa87e30fd6) (w 0xb6420f83490b2a 0x24a44a385030fd2 0xb6654b8a610da2 0xe5c2a08ab90929)) (q (w 0x1fdc16c87ef0e6a 0x1b4428187e90fc2 0x2a5c3f88a610df6 0x140e2638b1a85b3) (w 0x2afa291c53f0b25 0x1fd43f985b7094e 0x105c39d4a978fee 0x16dc3f38a970fd2)))) (q (q (q (w 0x1fdc16c87f50fe6 0x1cee1aa844c85b3 0xd54375840d0899 0x116c2b587ed09a6) (w 0x251c26283490fce 0x107c20185691252 0x32c5554ab985b2 0x1e4c4c386ec9557)) (q (w 0x2afe1aa84508ddb 0x131424186ed0ee5 0x107c30886a10fea 0x2b22376c4a705b2) (w 0x10143a98793028e 0x1fc430886a10dda 0x129c16c841f1572 0x2b0c32b816c8ddb))) (q (q (w 0x1fbc18583970c4a 0x1fb437985710c0a 0x13ec28385bf0b7a 0x1dcc15e85e91186) (w 0x1f8c3f5845b0906 0x22ac3fb87f50f5e 0x1fc453089531252 0x2b2620f836f0b2a)) (q (w 0x162c2b885410fdd 0x101437088970fda 0x1fd456484c507d2 0x1fc43a2898d0fee) (w 0x15c43f64ac9883e 0xb6455c8ac89637 0xcc216cc6ed0fd2 0x16f437982bb045e))))))) (q (q (q (q (q (q (w 0x1bb630286030b7e 0xe5c52985030d9d 0x161a281ca610df6 0x2af255cc3eb0a9a) (w 0xde457d4abd88b6 0x11bc4864ac98692 0xd8457d46a98d52 0x2b242624b1d8692)) (q (w 0x261c25984f1163f 0x298455e89530c06 0x1fd43f985b7152e 0x2a6254bc2d90fee) (w 0x224c375834f06c2 0x24341a487f50842 0x299a54cc41f08de 0x25242f485e50bfa))) (q (q (w 0x15c43f684fb1572 0x254c4c687ef0dda 0x22ec28186a11156 0x18444948a610e8a) (w 0xdbc3d787e30fd6 0x1fc454c87e90692 0x107c23787f5121a 0xb663fb82d9152e)) (q (w 0x2952281c40d0b41 0x113c229845d06ae 0x1b4424984910216 0x105c4948a61128e) (w 0xdbc3fa87af0fd6 0x1f9c2378b1e88bb 0x12943c987e908ba 0x1fcc16c892f096a)))) (q (q (q (w 0x252655f87ec88bb 0x1f9c49489470ad6 0x129448686a908b6 0x1aa616c845d083e) (w 0x1fbc2b886e10fd9 0x13141f48405147e 0x107c25287e90fea 0x1d144c682d908ba)) (q (w 0x2522370c6a90fe2 0x252649489470ae2 0x12541f5810d06fd 0xe5c5298a3f15fa) (w 0x11bc3f389490fde 0x251c36886e108b6 0x1ebc3f5892914c2 0x1fa425a879306de))) (q (q (w 0xb6422e841f094a 0xa9a16cc6a90fe2 0x2fc06d445d84ca 0x16d42f940bf820e) (w 0x194c33481cc81b7 0x11d4235834c8d53 0x121c23f834c88d7 0x121e22189fc88ff)) (q (w 0x1b8621f83c51139 0x22761a4851713f9 0x25261c784991569 0xcd251fc2ff0665) (w 0xa8c0c64a5585fe 0xa8e27b8027034e 0x299e2ea82bf0be5 0xbb417880c704d9))))) (q (q (q (q (w 0xd241c189fc952f 0x128c27884c51533 0x72a55ac2d90fd2 0x2ad255ec6250cb6) (w 0x167255ac7e9094a 0x292a57ec9290e3a 0x128c23e4b21881a 0xb6455a87e91647)) (q (w 0x2c9616185f6956b 0xd2c2784b278a26 0xfa426244f18692 0x1fb41aa84529653) (w 0x105c45b86cb0ae2 0x1632595cab50fe6 0x5a42ed4ad195a2 0x2c7c5774b2d8a3a))) (q (q (w 0x2cac3f38ab50916 0x294c2cb85fe95df 0x1fcc45d8ac30e66 0x1fc42a08ab5072e) (w 0x27f42878aef0fde 0x165e3fb84f105b2 0xd3c1aa8afb0fcd 0x139427c89fc963f)) (q (w 0x132449489e9163e 0x1fcc24585970fda 0xb6455a8aef0fde 0x2c5c3f9459789e2) (w 0x2c5e57787ef156a 0x2c5c3f38b1d125d 0x2c5e2cb8ab50916 0x7b40cd867f0aad)))) (q (q (q (w 0x14bc1bb83b90b02 0x1bec1ec84e50a52 0x24a453086bf13d2 0x1fb42648b1f116e) (w 0x13c42cb85fb162e 0x1fac57787ef072e 0x2ad424582d90bbe 0x104c551419b8fe6)) (q (w 0x19fe01483668b2f 0x1d1c39dc4170e75 0x1f9c20b8a7e8e8f 0x2ad40cd845b08e2) (w 0x16ca0cdc2d90fe6 0x8dc2c94a7f884e 0xbba2b0c5611547 0x97c2d84ab584ca))) (q (q (w 0x12a42354aef8b9a 0x2c6e1aa8b1a962f 0x16b258fc55f0c19 0xe0c26247d98fb2) (w 0x66c20f84811657 0x9945454b2f85b2 0x124c0848a789663 0x120422c840d0b52)) (q (w 0x1b5c3f482d9083e 0x1ccc30182f7116e 0x29e60cd85b51176 0x17c453c83790989) (w 0x66c20f8481165e 0x114a53cc7f705b2 0x10143a9873906fe 0xdbc3d787eb098a)))))) (q (q (q (q (q (w 0x2c6c1ec8399083e 0x15c43f68a790fce 0x17fc2a685410fde 0x22dc39986bf0d96) (w 0x16d43fb87e91176 0x107c2408b2f0be2 0x1f821bfc2d90336 0x18e40968793060a)) (q (w 0x10844a4849f094e 0x5f413a88dc825b 0x13ac27f80130ca6 0x19843f684cd09ca) (w 0x2c0435785710cce 0x4b43f38b1b07be 0x15342a785410fde 0x1afc4f485ff0c06))) (q (q (w 0x22ec45b89290e66 0x1ebc3f5837f0916 0x17c42da87f70b2a 0x120459785f70552) (w 0x4b616c819b083e 0x107c1bfc4810989 0xfa416c819b0c73 0x24343f8412d825a)) (q (w 0x66c20f8481025a 0x195c312412d85b2 0x2cac2f84661899a 0x12043c9c5c90ccf) (w 0x4b416c819b083e 0x66e1828730825b 0x230216cc08d0281 0x174c3404731832a)))) (q (q (q (w 0x143c0c747e18692 0x156c30649498a32 0x2c6e1c185f094f3 0x8bc3164b2b8c0e) (w 0x9cc33c4b2f845a 0x27b61e089ec9667 0x1d2259ac5b50fb1 0x1740a04b3789a6)) (q (w 0x2cee13482f49673 0x139245ec8bd0bd1 0x1b2c38f4b3d86ee 0x2cfe2da85a08e3f) (w 0x2d0628982c90bed 0x2ac62da85c91561 0x113a5a1c34b0ac5 0x16dc49f4b45882e))) (q (q (w 0x1a5c39986ec968f 0x22ec4834b499176 0x18ce31982e0920f 0x116c2388b450fcd) (w 0x16ec1b887309697 0x139c2c4827d03d2 0x1cd42ff858709ca 0x14ac5a589fd09f2)) (q (w 0x1bec4a9898d072a 0x1d1456186cb13d2 0x132445b892914c2 0x1ebc3f187eb0fe6) (w 0x15042bb87ed09e2 0x15b43f885730fde 0x18e43fb812d0fca 0x4b43f284f1133a))))) (q (q (q (q (w 0x2c1c3f846398fd2 0x1fd453089530ada 0x1f942b987ef0c72 0x2a52398c7f7025a) (w 0x13c422d846f166a 0x15cc2bb84d30ada 0x18e43fa812d0fca 0x131439887f3083e)) (q (w 0x4b43f284f1133a 0x129c4c387348c73 0x1fdc2b9856d0c72 0x24ba31cc12d0fca) (w 0x1cd631c87318902 0xa9a3d7c92f0c71 0x168c3ef87eb8486 0x1f9c3b984170566))) (q (q (w 0xaa43d7846f0906 0x13ec27385e902de 0x27a438e88ab0992 0x15dc49487ef0fda) (w 0x1fc439a87f50ae6 0x1fa43f9812d0fca 0x4b43f2856d08b6 0x1f94278899d098a)) (q (w 0x181c2f84735825a 0x134c55887d88c0f 0x116c23785730aee 0x18e4278812d0fca) (w 0x26742628735083e 0x15b409687e509e2 0x18e4252812d0fca 0x13c62ea85f4825b)))) (q (q (q (w 0x4b231cc4430699 0x1cc426247358c2e 0x1fc630e87f08f5f 0x1c2c39a87af0fed) (w 0x25a43f8470b825a 0x4b438587350fee 0x1c2e1fa847c825b 0x176a39ac2010c19)) (q (w 0x2a562f987f18882 0x1bca033c0670779 0x124a1dec5bf0b7a 0x3140aa4ab1821e) (w 0x196c0e74ac3804e 0x4543da4b358c4a 0x2d3617e88a49697 0xbd25a7c2bd1019))) (q (q (w 0x2abc2674b5183ba 0x2d56186880e96a7 0x1bca5abc3050c09 0x2d2a5acc5050a0e) (w 0x77c17a4b4b822e 0x2d7638989e696b7 0x2d7e15b83090665 0x2d8611082230c49)) (q (w 0x23d617f88f514a9 0x2d8e25984af0699 0x2d9617c82b50665 0xbd25b3c129093d) (w 0x1e525b4c2f10506 0x2d5625984b116aa 0x110622084390b59 0x10aa5b5c1dd05e1))))))))) (q (q (q (q (q (q (q (q (w 0x2f433c4b6d8872 0x27ae21f89ea96df 0x1cea556c4391559 0x1132396c3550e5a) (w 0x1ed24b5c49712d6 0xbba5b8c1250242 0x6bc0104b7384d2 0x28f2010c0ad015e)) (q (w 0x284251ec22909f6 0x2dd605981b70716 0x2dde12f85cd0b5d 0x2de617880c705d9) (w 0x27825bdc10f131d 0x263e182898f1376 0x1a02243c4870be1 0x16724ddc9fd165a))) (q (q (w 0x90c4ad46e98dd2 0x27f629f858a92b7 0x562596cac308b1 0x84a5bec0c30046) (w 0x71446b4b7f8cee 0xabc4e348d793ce 0xa0c19149c78c1e 0x271e17e89c69703)) (q (w 0xcda4a0c2af1281 0x30c0ac4b839286 0x16b4142826a970b 0x15243004b878b66) (w 0x2e2e4a183329713 0x2e3630782fd055e 0xa625c7c21f0439 0x10842d94b91855e)))) (q (q (q (w 0x16b414285b29727 0x9ac2d94b958842 0x2c3a5cbc421172a 0x183c4a04b9983b6) (w 0x8c45ae8a549283 0x183c4d88b8a96bb 0x2e6e1578b829717 0x2e7607880eb0f89)) (q (w 0x2e324d7c9af05c1 0x51c19a4b8d828a 0x5244584b9f85fa 0x159e1e485669743) (w 0x2e8e3be80eb0ee1 0xd325d2c1270281 0x8a41084ba786c2 0x5e40b989a29753))) (q (q (w 0x2eb611587569757 0x16825c1c60f1705 0x19dc1084baf934e 0x2ece12882969763) (w 0x842559c2291565 0x13644d14bb58cda 0x24f414b4bb78682 0x1e410a4bb98d2e)) (q (w 0x78e02b81e29777 0x29524d6c1c51359 0x3a44814bbd844e 0x2c241774bbf81de) (w 0x2f0621d842c9613 0x2407b4bc38e86 0x5bc3f54bc58006 0x19dc31a821105ba))))) (q (q (q (q (w 0xa9c0778b848fd7 0x91418082dc978f 0x2f263078b9a8603 0x12bc4ce4bcb8292) (w 0x12145e7c4c5179b 0x37406f87c497a3 0x2f56259841897a7 0x12f45e58bd30efd)) (q (w 0x2f662b9885e97af 0x11dc5358a2f038a 0x2f2445181450f3e 0x2345e98a3b055e) (w 0x12f423b8bd70eba 0x8a42b68a429147 0x26b2451c4771146 0x15dc51b49ad828e))) (q (q (w 0x11dc4518bc982ee 0x3a401387c49147 0x12f44518801178e 0x249438587ae9147) (w 0x3bc0748a0897af 0x218c2db88669413 0x2f762b9847697b7 0x2f4c51d8bc91795)) (q (w 0x24e425e8477044e 0x841f34bc99412 0x11f41e083cb1797 0xfec5e984c5059e) (w 0x11dc5e4875d011a 0x228e50488a3097a 0x18924e3c251138d 0x3342c5861f0aa2)))) (q (q (q (w 0x3f41f9802b019e 0x3f6307802f01fe 0x12041d1836b07cd 0x11dc048800308fa) (w 0x172425687d88747 0x1546264885e87e7 0x278a5e4c5410c01 0xfa44ce858d0886)) (q (w 0x116c2328865098a 0x278e23b84bd0c1e 0x3f4325869f1161 0x20ac3e1885b13c6) (w 0x50c25e88a30086 0x110c2fa40fd8456 0x1a84458469f8e16 0x3f60a180fd0e2e))) (q (q (w 0x131234fc69f1339 0x11dc2bb869f0746 0xe8c15e88648747 0x228c25e80fd0552) (w 0x26344f180fe81fb 0xae434d869d0c92 0x2584517860f173e 0x8ac0a180030282)) (q (w 0x15b452180fd005a 0x11dc25e88a30122 0x1d741fd8bca805b 0x50402e8053005a) (w 0x228c04884bd01f2 0xdec1b5402d88ee 0x28bc4c78bd881fb 0x183c0a0810912c2)))))) (q (q (q (q (q (w 0x290c49688670006 0x1dfc23b80910ada 0xb645184bd005a 0x1e7c1b5c1170281) (w 0x11dc4518091005a 0x22b44ef402d897a 0x183c15e8465066e 0xb42bd8a388747)) (q (w 0x1944d1402d88ee 0x13242cf406380c6 0x14f4172826a80cb 0x156430683c10506) (w 0x1264172853c8ab3 0x182c4e4469f8c1a 0x17cc478869f0a62 0xd3423583870fb2))) (q (q (w 0x16bc2d680cb0ab2 0x1832235c4410b92 0xa043e4855b062e 0x11ac2fa81b511e2) (w 0x17242d785ad0196 0x14c61aa83de88d7 0x85a2acc3f10b19 0x11c43ec460b8ce6)) (q (w 0x222a220c4411646 0x38c16546738c3a 0x16bc0da85f50502 0x4a4178469f8882) (w 0x126429e82030e17 0x1a041a4869f0fb2 0x1f240eb85690ae2 0x17d40da88f10502)))) (q (q (q (w 0x16bc2d680cb0882 0x1a7e4e786108883 0x18a433548a385fe 0x1c358466b8396) (w 0x4a417a48ad8016 0x8742bc8190931f 0x1cbe39783dc8323 0x27824e4c12505e1)) (q (w 0xce618681470672 0x18344e7c4430bb1 0x16bc3e888ea93c7 0x23c049816491d7) (w 0x2f2e45589d0945f 0x10aa5e9c317152d 0x15bc2b14bd98876 0x23cc30681e10792))) (q (q (w 0x15c426b4bdf8886 0x69c10e4be189ee 0x3442d741ad835a 0x18b4372816c97c7) (w 0x2f9e1cb83d897cb 0x6425f4c39707b9 0x23c00741ad835a 0x21125f5c0930116)) (q (w 0x16dc3b349d593aa 0x15c1784bed8ed6 0x134a5f7c1250282 0x2fce2b48bf18ad6) (w 0xbba5faca1b0975 0x18325bec14116fa 0x13244024bf78b92 0x2fee1aa880497f3))))) (q (q (q (q (w 0x158a5becbef16f9 0x116c26245638792 0x2b562da8ad497fb 0x2ffe00480c5075d) (w 0x30061a383490975 0x8722b1c5630c19 0x8d40c180898112 0x2ee65dc83309807)) (q (w 0x30161ff84050699 0x17cc2fa8387153d 0x301e30a85fe953f 0x8a4604c4fb0b11) (w 0x303628b85929817 0x1af625f83970d79 0x147e2c9856b0a3d 0x303e2ea83130c19))) (q (q (w 0x1252366c6770d99 0x101c1a64c11872e 0x1c962da87249827 0xda2374c6e909c9) (w 0xda62178afb000a 0x2b4e30a854115a5 0x19f40bf815d04ad 0x4c05c86290cc6)) (q (w 0x84410982dd05c2 0xcc434b88b3117e 0x114170415d838a 0x95e45988bf0426) (w 0x714198815d0d2e 0x95e0e2825682bb 0x852331c1c50a55 0x14441a6467d921e)))) (q (q (q (w 0xc7c0b58320982b 0x13244638744863f 0x208c23287768643 0x20342328774918f) (w 0x1dc423286dc982f 0x286c1c186389833 0xd2c2054639898a 0x49c0aa4c1b8692)) (q (w 0xe5c4424c1d8246 0x308614282a6983f 0x2a1238cc7190c01 0x9ba611c45906fa) (w 0xfa612c2a70186 0x10644864c27870a 0x1c7c2d14c29868e 0x17da615c417168a))) (q (q (w 0x2e12616c45906fa 0x30be17782f103b6 0x27aa618c9f30989 0x28543ff8c3388de) (w 0x1ed261ac3cd0982 0xb261bc0dd01be 0x1154556402d888e 0x2efe0798bbe955b)) (q (w 0x295261bc0e1186d 0x10042b04a558c2e 0x279e30a89e68ac3 0x1a423e4c00d0f91) (w 0x18544f046918c26 0x2d1625e8b4493c3 0x2b2238ac4bf0e29 0x12fc39d4ac98702))))))) (q (q (q (q (q (q (w 0x2d7e3098b5e8e77 0x302a5dbc153176d 0x11d46164c0b8c32 0x1d1e25f874688eb) (w 0x19aa5aec61d16b9 0x5144e3466b829e 0x2ffe0918bfe938f 0x293a464c6191191)) (q (w 0x185448a4a4f8c26 0x2bde30c8af6922b 0x2b424cbc617132d 0x13743794ad18c2a) (w 0x25ae25e896a8de7 0xef25acc4db16b1 0x5345d543bd89ba 0x140626d85009757))) (q (q (w 0x2b0219cc61d0671 0x184c3a84ac18982 0x2ae630a8ab88ea3 0x23d2583c619160d) (w 0x185c5de48f58c2e 0x2e660048b98977b 0x294a559c61d1565 0x13043964a53897e)) (q (w 0x2bb630b8aec8e5b 0xce2451c6171145 0x187451e43398462 0x235e30a88d6947b) (w 0x15ec4028abf0ff9 0x12741d84abf8af2 0x17742d7405d80ba 0xc344cb4c2d8fa2)))) (q (q (q (w 0x139a61dc8251873 0x5c0be4c3d8992 0x30fe1aa84e8802f 0x63a620c3bf0759) (w 0x21f2137c26f000a 0x16ca621c84906aa 0x13ec4484c458192 0x1dc0524c4790fa)) (q (w 0x3126581850a80ef 0x2b227ac4f50b5d 0x312e0408a1300a6 0x552626c155178d) (w 0x17ca0c4cbc70312 0xc143484c4f851a 0x21e427d888c98a3 0x31561cb852e98a7))) (q (q (w 0x23aa1c5c38b0081 0x105c2ce48eb84ca 0x273e4e78b1e8b3b 0x117262bc4b313e5) (w 0x56a598cb31034a 0x3166003800b001a 0x211262dc25b0f91 0x221a62ec76707e2)) (q (w 0x2af262fc88b0b6e 0x19543494c6183d2 0x318e27c85f88d27 0x26ea60bcc170ffd) (w 0x13ec2f24c658886 0x334067806298cf 0x16b2031c137026a 0x108454040cd8842))))) (q (q (q (q (w 0x1d0e1d48742819f 0x31a64a98aa10be9 0x31ae62d831505e1 0x18864f0862113cd) (w 0xbd2636c98d13cd 0x96c1754c6b98d6 0xe3c4fd4c6f8622 0x31ce013845c98e3)) (q (w 0x2d1263acb2f0d55 0x126c2154c7788ca 0x278c5a185d898f3 0xe042fb4b438ac6) (w 0x96c2ed4c7b8706 0x47c63745db84ca 0x31f606082f498df 0xbae13180c105d5))) (q (q (w 0x1a4263fc4171581 0x180a640c61314e6 0x1ccc56ac49315aa 0x320e45b88bb0dae) (w 0x167a642c2510531 0x185c17f82510e32 0x321e18982ee8e33 0x27da547ca8f14d1)) (q (w 0x13ec2a0830d0452 0x15cc3c3878513ef 0x1db43c187730ada 0x27cc25985770af6) (w 0x32263098a171476 0x15ec3c389f70ee5 0x1e143c186130ada 0x1df4260877b0ae6)))) (q (q (q (w 0x15dc262847d0f16 0x1e3425184a70eda 0x128c61849f7894a 0x11c426249f793ee) (w 0x32364fb8a3b1917 0x32343c58c890989 0x11bc4924c8993ee 0x32243c6892f1476)) (q (w 0x8c452049f793ee 0x29063078147061a 0x2a1c3b6878b09f6 0x12bc3a58a3b0f1a) (w 0x249c49787870886 0xfdc1fc899d07f6 0x15dc3c189f707d2 0xc344d8899693ef))) (q (q (w 0x1dd43c585b7028e 0x129c3b680f3090e 0x1d2c1c184a50f1a 0xde44498789180a) (w 0x128c4f984a1069a 0x1dec260877d142e 0x1df44f984c513ee 0x1dec50b84c10946)) (q (w 0x3c45d149f793ee 0x3bc3b84ba3888e 0x184c5a44c8981d2 0x24ce49983309693) (w 0x1c005800d0ee1 0x84c3368330991b 0x3400381568cdb 0x2c00387bc991f)))))) (q (q (q (q (q (w 0x5dc3fe4c91801a 0x13e406d4c93907e 0x325e2e485f2992b 0x211264cc4c910b9) (w 0x5dc1204c9b80f2 0x1fe40e288068483 0x201c5f487fc993b 0x327e005800e97d3)) (q (w 0xf72456c00d1159 0x1842487c213121e 0x5dc43d4bb19762 0xe1c4494ca1901a) (w 0xe04449437d86fa 0xe9c6114ca386f2 0x16c427780c302b2 0x110c3a480cf1126))) (q (q (w 0x27941be834d13da 0x1d121bec4211496 0x2ed41984ca58c2a 0x139c2da8a18994f) (w 0x24444f485e511ce 0x97c2e84a199156 0x32ae01181409953 0xa72656c2290669)) (q (w 0x9ec0af4caf849e 0x32ce31c85f69963 0xfa65ac4850bea 0x21d201fc385014e) (w 0xf7c1ee8355072e 0x201c0bb8874814f 0x221265bc21511c6 0x19cc1984cb9899e)))) (q (q (q (w 0x185c53b4cbb899e 0x185c5a94a77899e 0x187430d8888997b 0x33062a08662997f) (w 0x330e2398bd50f39 0x324256cc2b115b1 0x16c2662c2c70592 0x27145594cc784ca)) (q (w 0x14dc0f04cc9855e 0x5ac4fc453781a2 0x18541f88a9c93f3 0x18ce31984949997) (w 0x19862db85bf0cc1 0x1982563c309158d 0x263445a85890a9e 0x13ec34d869d1156))) (q (q (w 0x333608b89028cc3 0x33340a04ccf81be 0x334608c8b7c999b 0x30b456181df13e9) (w 0x29a41328a4d08ba 0x16546124ac391d6 0x16dc2df8be499a7 0x84c009817e97cb)) (q (w 0x22c5354cd58422 0x3366576881499af 0x180266dc11905e1 0x33522f0c5890bc2) (w 0x50266ac6250cb2 0x5c2734cdd8116 0x14aa00bc4fb14be 0x45c5094cdf8dfa))))) (q (q (q (q (w 0x338e21385b099c3 0x17d2672c50f0be5 0x337c6524ce7890a 0xfec2624ce98a82) (w 0x33b62578c0499d7 0x12cc20c8cef898a 0x33ce49e8c8499e3 0x1df267ac2310ab1)) (q (w 0x1d6c481814901ba 0x33de0458093011e 0x254c42985b51791 0xccc34c856f17c6) (w 0x214440a82ff0c2e 0x37c3be4bc98aea 0x49c3ce8903028a 0x16cc3e8842b14da))) (q (q (w 0x2f2467b81410182 0x32ca5e4c57509a6 0xabc3be8be3090a 0x1ffc5e482a912a2) (w 0x16cc3e8842a9793 0x2f262bc8bc899f3 0xccc679ccf30d2d 0x1ffc42a82ff0c2e)) (q (w 0x1c642da8ce699f7 0x214c42885410992 0xabc3be856f0aea 0x215467d82a912a2) (w 0x1c6642788150ffe 0x24443be82af1909 0xb7c49d868d01be 0x20e40a081090d16)))) (q (q (q (w 0x185c38c857b19ee 0x1ffc42a825105fe 0x1c665e48579102a 0x12525e4c4771175) (w 0x1e7267dc6050a4a 0x5240a3877d199e 0x333e67b81410182 0x2b564a986d115a9)) (q (w 0x33f6039816f0439 0x131267fca310d15 0x23c5c24d01980a 0xcd2681c0df0282) (w 0x16c34b8191043e 0x240c45f8169145e 0x42406382df04d6 0x1c641218d0301be))) (q (q (w 0x340e40a82ff0c2e 0x504061809301ed 0x1a5c45f82df0212 0x340c3be82af0666) (w 0x185c38c82430ffe 0x1a2a681c81505fe 0x2e14093857b08ee 0x90c0a0810901be)) (q (w 0x34145c8877c9a0b 0x42416f868d1222 0x1ffc6818cf70282 0xbfc30b87190486) (w 0x10d42e3468d902a 0x1c6632c86248b8f 0x2e462648579109d 0x2542281c5b50a05)))))))) (q (q (q (q (q (q (q (w 0x24124afc2a912be 0x3332482c14101ba 0x240a666c0dd01be 0x3334482808f022a) (w 0x8c45a6490581be 0x33de2b78852999b 0x9443454d038c3a 0x23ec5e2812e9a0b)) (q (w 0x129420281410182 0x22c3468859125e 0x1a3425a88589a0f 0x214c23b8ccc9a13) (w 0x1d6c0a3856f0af6 0x34243ce84a51a0e 0x1a363468859102a 0x341e34b88bf1395))) (q (q (w 0x319a346cd030d19 0x8a45764d038c32 0x213c2b888509a13 0x13ac1b9850c9a17) (w 0x1a1c6574d0d89ce 0x1f44d14d0f8c22 0xab415581c3037a 0x19dc65e8211042a)) (q (w 0x185c0bb8d0f0c22 0x344611484ce9347 0x19dc65e82950421 0x32f645186170c22) (w 0x344e0bb8943099d 0x8a468ac56910a5 0x34662b8884e9a2f 0x21644a88d171a26)))) (q (q (q (w 0x20543ff868d0fce 0x2ed65da84ce9a37 0x17a430285470a01 0x1c9c39982450b7a) (w 0x185c45d88a31186 0x81452d450185fe 0xe1c1c485930166 0x15b423b854793d6)) (q (w 0x1024262845b0a02 0x87c11382210eb6 0x5dc4768853176a 0x71442c87bf1052) (w 0x5b4331450190a2 0x18a431286e30a92 0xc04128824f0c3e 0x22fc37c825705ba))) (q (q (w 0x2ed434b817502e2 0x15260e282ff099e 0x23b6114856b10a5 0x2144280884f0a92) (w 0x20a442b89511a36 0x1f9c3ff87bf109a 0x140640a868d10b2 0x33ac31480750eb5)) (q (w 0x6f441c821502be 0x32f44d186770386 0x213441486111a1e 0x1d60bb86170f7e) (w 0x19be1088c690cdd 0x23f41fe84a108ed 0x318c52049a3898a 0x26743ad879d0886))))) (q (q (q (q (w 0xfa42428ceb17a2 0x128463d834c97a3 0x268c4298bd108ee 0x121450d84c500ea) (w 0xab415582af0efa 0x345c42c8d130552 0x268e6598ce680eb 0xaa41578cb50ef9)) (q (w 0x1ffc03a8d1897a3 0x1df4242866e80eb 0x185c5da82a9055e 0x2dd42c9466f85fe) (w 0x11f424283c90796 0x214c3ad8409098a 0x2dd610f8229044e 0x19bc0bb8bd10a91))) (q (q (w 0x1d442881c516ea 0x1efc42688290a02 0x216434687e70ffe 0x5c44d04075902a) (w 0x14060de81c302ea 0x13122a4c1c50d3d 0x12cc4ce866f88fa 0x2eea5dac4af0d3f)) (q (w 0x12cc23e4bbb82ee 0x1312631c4c517a3 0x171c2d14c698812 0x1c8c26585c78b3e) (w 0x32ce312862d0cae 0x167a65ec4d108d5 0x1b8c0af84cb0b72 0x343e0de82108b73)))) (q (q (q (w 0x142a689c0cb04d5 0x250c198450b86ee 0x5dc30d88511a2e 0x2c41c4892e9287) (w 0x34760398d1b898a 0x19c468fc9110535 0x1d6c2048d1d136e 0x87c114822710a6)) (q (w 0x186c4a181c5194e 0x12d43ce494382ee 0x250c68ec2fd136f 0x7144768ca69287) (w 0x213c30d857110a2 0x1d442b89511286 0x20543ff868d0fce 0x12341eb839c9a43))) (q (q (w 0x5b4331852f0a96 0x18a431586e30d66 0x95c45d82e11342 0x19b434b88bf0df2) (w 0x95e12782510662 0x14042b8885111da 0x20a4690817502e2 0x213c30d87bf109a)) (q (w 0x1d442b89511286 0x20543ff868d0fce 0xf5e4a18d0a873b 0x22fc34b88ed0661) (w 0xe741eb81c505ba 0x25444a1884f0c36 0x1a343f3807510ae 0x205468e88150ffe)))))) (q (q (q (q (q (w 0x257c3be439d80ea 0x24ba1ebc7ff055e 0x12362f887af0706 0x21422a5c5c9090a) (w 0x213c12b8663997a 0x329c0bb817502e2 0x1ffc3df884d1052 0x95c280829a84af)) (q (w 0x1ffc3df884d1052 0x95e1988697127a 0x5dc0e28663109d 0x95c5dc82dd0a03) (w 0xcc434b88bf0ffe 0x1ebc204875a84af 0x2fcc4b146638292 0xa5a336c8530486))) (q (q (w 0x22fc33682dd0a02 0x198c1978697127a 0x1df412b861d10a6 0x205468e83d70a96) (w 0xe745ba80750ffe 0xcc212bc68d0fce 0x30a449743d799e6 0x5dc0e28d0a8a03)) (q (w 0x24f445f8bb305ba 0x1df4331832f0d2e 0xf5c30e88530a02 0x1ffc12887e716ea) (w 0x11dc67f43d79a3a 0x214c25a84a50c3a 0xabc3be892d0a02 0x21541288d1d07ae)))) (q (q (q (w 0x1a343ff881504ae 0x214a03ac39d00ea 0x100460942579a12 0xf5e0e282dc873b) (w 0x152e11c82370c4d 0xb8416e80b91665 0x19b668487e68cc7 0x17d2346c4c90b45)) (q (w 0x299c2ea851d070e 0x97612e85d08d67 0x17122e8c6630665 0x17162f285e9086e) (w 0x155a25cc4b90aad 0x12dc3ce46e3876e 0x8a445248ed85fa 0x257e2ea85629287))) (q (q (w 0x132453086fb0a5d 0x18b437b8d0c94cf 0xa0c14382a69667 0x29543898c0a9773) (w 0x2162609c2290a82 0x9cc5b74ca799b2 0x9ce17082df0382 0x1d419982bd1195)) (q (w 0x2fc41f948cb8c36 0x27361cb89cc97e3 0x30925f8c56917e1 0x227c34441818302) (w 0x26ac19a80730d2e 0x3022344c1c50c1e 0x95c3f34cbd8e26 0x232a12bc57b0ada))))) (q (q (q (q (w 0x185c12b8bc90d2e 0x95e42b881505fe 0x214c42882290d11 0x15b4465c5730fce) (w 0xbfc12b84770af6 0x32042e84257902a 0x88c11086970c6a 0x2bb445d8611038a)) (q (w 0x15bc2b487e710a2 0x185c03a8293109a 0x336642b881505fe 0x1f9c2ba89e110a1) (w 0x214c45d8d090e66 0x205417f861719b2 0x23d44a789aa99b3 0x131247ac2ff0c2e))) (q (q (w 0x87c51984090a8e 0x1f9c42881c511ea 0x151e42c856f0ad2 0x1f9c4278c1310a1) (w 0x304e2bd85770ae6 0x32f630b8cbd14a9 0x22c0a080ef1275 0x150465e82310eb6)) (q (w 0x15e42ba884f10a2 0x2054609883900ea 0x5cc5fe86609277 0xf4c1e8821514be) (w 0x213c27d8ad107d2 0x214445986e70ae2 0x23d452a81c50d2e 0x20e449d87e70452)))) (q (q (q (w 0x33642a388531826 0x1efc426885704ae 0x95e42c8617102a 0x21440e28b7511e9) (w 0xf462b785690fce 0x1d6c1e9cced18c5 0x2b2c3ce8aed0462 0x20e442883970a82)) (q (w 0x214c30b857b0aea 0xf44429866d07a2 0x95c40a88591096 0x21641e882568cc3) (w 0x2c8c262466d902a 0x24ec2508c049277 0x11f2568c75b1597 0x8c45684c1387fe))) (q (q (w 0x19b44298ca7197b 0x232a330c2570cc2 0xbfc23b83d10af6 0x279c1f4893a87a3) (w 0x9fa336c57510a2 0xad42e080d30492 0x194c35180010062 0xf6c1cf86af0c7a)) (q (w 0x13fc0bc84e30776 0x294051858b09fa 0x1e41f88cf5042a 0x22cc34d82ff0c2e) (w 0x190c4c6869712ce 0x6f45688a550d3a 0x20e442788f50386 0x20a442885730ae2))))))) (q (q (q (q (q (q (w 0x1f9c24587bf109a 0x295434e898d0cda 0x71447a400187a2 0x263433687e70002) (w 0x32f41e88a550d3a 0x19841e8854710a6 0x640a885904ae 0x186c069cb4d136d)) (q (w 0x92640a800110ae 0x34e429861d01a5 0x227c17042578ade 0x18d447180731a3a) (w 0x132429786ff0cee 0x2fc41cb81c510aa 0x15a441c884f10a2 0x212c000856d0ad6))) (q (q (w 0x95c3f380d3102a 0x34e00088150492 0x28c42648273092d 0x189432c8cf1002e) (w 0xccc15e82b70efa 0x1d414987bf109a 0x8c43ad822d045e 0x1b5c308863501a6)) (q (w 0x212c49489e9116e 0x1a5c68e861b102a 0x20e45e48851072e 0x15ec2ba8853109e) (w 0x4104856f0af2 0x215c30d88151096 0x13141c388ec802f 0x14fc26485930ba2)))) (q (q (q (w 0x18d437d89cd0a5e 0x1a5c1cb861114c2 0x22ec2048839109e 0x1d6c2b6856b038a) (w 0x88c110885310a2 0x1f9c1148d17044e 0x213442b861b002e 0x212c00080750526)) (q (w 0x5e069821f102a 0x160c1ee8cfd09cd 0x27a40dd85290b0a 0x24a453386bf0df6) (w 0xe5c5c888b714c2 0x20e4428861d10aa 0x15d442983f3109e 0x15bc06885790af6))) (q (q (w 0x1f9a124c21f1096 0x34c00b824916ea 0x5e00084a50002 0x15b4069c4a508ed) (w 0x214468e86888493 0x11dc2bd85730fce 0x5c0008815094a 0x1f9c2bd80d284af)) (q (w 0x95c12488530452 0x1df2000c001002e 0x26bc47140178292 0x301447d4249838a) (w 0x5140a3877d0eb6 0x1284251879d069a 0x31b434e4257894e 0x9fe20288fa84e7))))) (q (q (q (q (w 0x214a1cfc0e100e9 0x21543758bf31692 0xdbc63188571902 0xd342158c0505fe) (w 0x12cc07484af10b2 0x5143ad879d096a 0x95c1cf877d0292 0x20543df884d1052)) (q (w 0x28221cfc00100ea 0x1d6c3ce82d9022e 0x1df423b8149028a 0x41cf80e104ae) (w 0x16dc3d6400180ea 0x1e410942578f52 0xeee1588794873f 0xbd21e8c227137d))) (q (q (w 0x114a1edc2ef1506 0xc3a1f9c33b067e 0xc343cd430f8d26 0x151e1aa89b88917) (w 0x17da2c2c5b50e05 0x110c2ed45c1952a 0x22ec34b82d08ba3 0x1d54157874a8c7b)) (q (w 0x26c45a787748cc3 0x1a260058c8e8cdb 0x17562ea82c70be9 0x252a349c5c90fb1) (w 0x1c4c2c446af82ee 0x8dc11c87c88dff 0x227e56d82ec8e07 0x232e3b482b10ea9)))) (q (q (q (w 0x23b619a8333044e 0x23d63d3830d1115 0x20ba4a5c2290c41 0x26be19f882b14a6) (w 0x125424880bb0c3d 0xf3e03e807b079e 0x14c24dbc2a90bed 0x1a2a33ec1770cfa)) (q (w 0x43c3cd49cd8486 0x143c2fb4a099076 0x299e0ad8cf89463 0x2a0e19988db11e9) (w 0x2a560058c5b190d 0x2b46003800d193d 0x2b6e3d5830d1121 0x220a5a4c5d30be9))) (q (q (w 0xbf43a649b39366 0x156c18d8bf6969b 0x2d3e0dd8bb08637 0x2dd630d822915b1) (w 0x250a5c8c06b0159 0x176c2fa49438c3a 0x2f2626384ea8bb7 0x2fc616385cd0be9)) (q (w 0x13aa61fc177187d 0x274c2fb4c6d86aa 0x21042a0884293a7 0x323e1888626990f) (w 0x211a1ddc3bb0f55 0x1b6a64fc7fd0562 0x329e0058007001a 0x2c003800d0d69)))))) (q (q (q (q (q (w 0x94420b85a2997b 0x1f0c41588c099b3 0x6a43c848c190b6 0x16bc06588f08353) (w 0x44c31447918b5a 0x5dc61e48f18222 0x207c633882299e7 0x7144414cfd9036)) (q (w 0x1f2467c4cff9046 0xa3614685ae9a17 0x345e40988e31081 0x347640f81c510fd) (w 0x1d625d6cbad103d 0x342a690c8430456 0x1f12685c00d18b2 0x36006800b000e))) (q (q (w 0x13c2691c35510ed 0x1e43ae4d25857e 0x8ac10a4d279076 0x34a6430875d1a4e) (w 0x1812695cc871091 0x362696c849190e 0x258a06cc13d088a 0x1344561413d8f92)) (q (w 0x20940e288849587 0x1cd639a85629a5f 0x233e11588cf0ab1 0x9be545826f1849) (w 0x2182698c54114e9 0x45c4aa4d3393c2 0x34de0408ba49a6b 0x2f1e626818b178d)))) (q (q (q (w 0x10259cc0811671 0x34e605580af070a 0x1a5436e89070d69 0x1da403c88469a77) (w 0x326e64d87669a7b 0xe2a02ec3c100b9 0x6c01f41b7836e 0xfe0718ba28037)) (q (w 0x14c21c5c0e11911 0x12fc5f345318982 0x322630e8cf497cf 0x2a3a453c0c3114d) (w 0x187446d4a8f84b6 0x302630c8c0891b7 0x273a624c4db1891 0x53c55e49cf82d6))) (q (q (w 0x31860a78c60957b 0x2f922a9c4dd0aa5 0x137425c4be582a6 0x29e25e80a68973) (w 0xf3a4d0c1511341 0x50c03143cf897e 0x1bb630e86ec80c7 0x2a62608c4bf1821)) (q (w 0x137c5f243818702 0x29de17f8a769533 0x30aa1e8c61b07a1 0x186c56c44bd897a) (w 0x2a7630a8a9c95b3 0x55a5f2c0591785 0xeba615c0ef01d2 0x56417a4cf59782))))) (q (q (q (q (w 0x3a40118be51856 0x1e9269fc1290282 0x245f24d41821e 0x347411587629a87) (w 0x3a45e34d45838a 0x12f626484bc9a8f 0x35262628aa50911 0xeb26a5ca1d0816)) (q (w 0x20521d6c9fb0ae6 0x43c3d64815918e 0x35361aa885c918f 0x14c26a7c451168a) (w 0x15046044d5187d2 0x35561f885309aa7 0x1da443d8d3d108e 0xfce1f988289aaf))) (q (q (w 0x276626289d91421 0x28463d1810f10b9 0x1e1a6acc26302b1 0x11943c14d5b88ca) (w 0x309c0834d5d909e 0x20c10e4c27898a 0x1fae0e287ea8107 0x245c16f8ad71561)) (q (w 0x27cc5424ad7917e 0x6026afc4210946 0x1bcc603418182d2 0x2c16582834c980f) (w 0x28f255bcab71515 0x1ad43b88d61857a 0x8644fa4d638d2a 0x2f8c4758c2d08ba)))) (q (q (q (w 0x30b210cc26501a2 0x99453784d3151e 0x2a3e63a8c0888bb 0x23ae0ad88eb1899) (w 0x2f8e17883171529 0x2a565f181d51529 0x33425a7cb4f05e1 0xbdc4d54be38632)) (q (w 0x26ae17a82ef0376 0xbc4177826302ad 0x35961328cf898eb 0x49409081190db5) (w 0x49409086b49acf 0x45c070876c9ad3 0x5640ab82f49ad7 0x29fe1338a7e9adb))) (q (q (w 0x35be09081250db9 0x21126b8cce10db9 0x105c3464d7386aa 0x11446b988788d1b) (w 0x245e14d73968a 0x17e3858c7500be 0x23aa5e1c1591611 0x31c622445d88ba)) (q (w 0x23ae2648c54818f 0x11f2622c0f300bd 0x112c37443a18742 0xc345a344498892) (w 0x1fdc4c38b4698eb 0x12fc41f49878fe6 0xd1c4974d7590ba 0x218425f88429aef)))))))))) (q (q (q (q (q (w 0x35ee25f875c9af3 0x2f6e4ea84bf17b5 0xdec1d3809107cd 0x17bc169848902c2) (w 0x25fc1eb4d7d8512 0x30ee61d87969aff 0x3a40778d7d13ad 0x16bc3e8899d01c2)) (q (w 0x30744aa47d189a6 0x3bc3e882a7189a 0x49c4aa47d181d2 0x3bc3e8815912ab) (w 0x13043de47d181d2 0x19724ebc0ef177e 0x15f44eb8c1d824e 0x1f463e884d314fe))) (q (q (w 0x112c5494d7d8ae6 0xaa4150802f0b5e 0x15342f885f509f2 0x192430186050b6a) (w 0x1a6c23e86e712a6 0x295442386970d32 0x21243cd83a312fe 0x209c3dd883f1026)) (q (w 0x8c40a484c1107a 0x129425389f70002 0x284c2518a6f1452 0x3844eb8043024e) (w 0x35f4516860f01d2 0x25fc4cb444b8fa2 0x3cc22546e79876 0x3a46b280008897)))) (q (q (q (w 0xb423b857309a6 0x11a455686ea8fa3 0xaf457849d788e2 0x3cc3e84a6f89f6) (w 0x183c537444b8896 0x29be2e58a868fa3 0x2a4e13384250b65 0xccc4588b4d0ead)) (q (w 0x2d361318b089163 0x22ba5e0cbc1093d 0xec1c648af8452 0x1b9e15e86e69877) (w 0x1dea1f1c3e308b1 0x130442343a38746 0x3841694d6590ae 0xb4e0b28161189a))) (q (q (w 0x13ec26484490e51 0x1ac42db85410bfe 0x240c36e86df0d2a 0x1126307891f0d6a) (w 0x1ca609383a71781 0x15cc07780e90892 0x1126079844b094a 0x130441f83a3108d)) (q (w 0x3a45d28a208747 0x2f026bec44901de 0x49c6be8d8180b2 0x112c07780e91442) (w 0x1ee2224c0f30892 0x1be45e08cc10252 0x27843418733071e 0x15042bd87b1061a))))) (q (q (w 0x1b6c26485730dbe 0x1ad436f86950d62 0x1ec62538573123e 0x129422580ef0e52) (w 0x1a0a394c0f301d2 0x1e6c2648c87061a 0x1a0e41f88451092 0xfc43ce8a4110b1)) (q (w 0xea451386830982 0x28b45e084a7071e 0xe042054683824e 0x121c27c86829483) (w 0x284c51484a308fa 0x3bc0748a21024e 0x1ca422484a50896 0x44981e6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(5,98967590600843),(6,981883686357368922),(7,657604719695413264),(11,963853888912629777),(12,15975195640698048151559),(13,114910240563337),(16,7674741834561635860620),(22,14630510679),(23,381132868086438622484051445136945460682762),(31,14429536280),(46,15705137307),(47,599229175598801197092744413318),(49,386577385510921004679042050606237191643142),(50,13651113095330943262770),(51,126034501551875319079870481),(58,117660227911766),(59,673463562802440916150167601159),(65,6494042137350181625995),(68,6494042137350181625991),(83,827014676888993628745944915982),(95,65289816507438526236926088),(99,133605830647955),(102,1099011914909573335),(103,1094495120471548039),(104,1859759),(105,139102583898207),(108,56826155056903920744022156),(109,136904768422005),(126,1035947225669755014),(150,11677712430),(158,76473745663672969002844328),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,1427402879245769241826668788674593764768342050),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(182,194621209362531),(190,10846928735012546469894),(191,10847144912192706764806),(192,8929061902373466005673),(196,828762948495360138),(198,819750800968704134),(199,1035923583082487942),(200,55012618834602977764950150),(205,63145348290971402350547985950191345693),(212,126455515504777),(214,55919534564749182701256838),(218,136905573990569),(219,128103306305670),(229,10994520702001000833034),(230,10994736874783114616842),(231,10994736881380184383498),(240,1053937981860438154),(241,1053944579064422543),(268,9298276039460415529135),(274,13577348635934796931113),(285,833263249520951440),(287,131953275027600),(288,3837386676579871416367),(292,32340979549718945017839630),(299,9298248970029465772060),(300,2312442300355490579888528234397714),(302,1139544311555612853),(309,837769598330101906),(310,1089971177462849682),(311,599232499111769452597506064552),(312,1089973376620322962),(313,11843372707404541722672),(319,13490135185),(326,1094498966950027442),(337,8560329705973257543854),(359,136351858475160),(360,11806492698715896414225),(361,1116993322700849286),(364,13892796561),(373,846779546565165203),(384,11585118260682304167978),(391,2515266397298923014271456770277404),(397,9335174031210683146397),(399,138551150198940),(400,38689869460746878073749542),(412,4612194984012911190033),(418,14942313105852063088706),(430,12027736550504451858438),(434,1040450275608510671),(435,977398780709625990),(436,4908912642396202648349303235002568),(437,10537255051),(446,1094502817254269082),(447,16711811273),(448,1135044011537080521),(453,12282052632),(462,132505379938449),(463,11142189231282564972561),(464,1121516718302814411),(465,5030607096388973569376172651184160),(470,73148720008353628869181578),(471,8634062630277010899082),(477,1116992773615460380),(478,2535600817311215543840439949131810),(487,7890714017833736402659123216531471),(488,11806461172968749006865),(489,16711393425),(491,11585037196439035723823),(493,9298001285247925452954),(497,972895731106586831),(505,188030850416707),(510,16174973137),(524,14564294809),(527,133604085973038),(544,9187577560622870315190),(548,1080990369104453727),(558,5111781311830436381587432015020166),(565,9335174031210683580598),(566,119311441690777),(570,1121514518809747640),(571,119861130412127),(574,16711885004),(575,136903761952921),(579,1135044011537268952),(581,927827293534535741),(582,139104933019864),(603,16980181149),(604,307042983687456028022492430370),(606,34760565381073157921366066),(613,194620672491619),(614,194621209395299),(615,1441220604195176496),(617,15705358563),(618,16242229475),(619,16242262243),(632,1139547609419415733),(634,1099011915244781735),(640,16980517017),(641,1666466566462398514),(644,2271889873848535090615370251567138),(645,13282196222757367849000),(646,13282196226605859799080),(655,74962293209714411527602344),(657,1085495067505197165),(664,12322888959833724805134),(667,124806113878154),(669,8670992143371883397274),(675,108202661326189092844003375),(676,38689574254271261716135983),(677,8892294512816187121750),(680,8634058074443668545626),(681,277331515939597768003812868140),(682,2515288693821595256373964144181282),(683,13429788193594314162220),(684,111225898279992691517685777),(688,1085495067303846033),(689,9335151511563211866284),(691,138554573168812),(706,1878135743378858044),(715,2332724719933924086383570313297926),(718,13651113095330339184727),(732,549957784193497929607120731413282958934050),(736,9298280542513306992820),(737,13724918087124272185396),(738,7627107077052457967525339045756980),(739,921139219441970303187357696050),(744,1135041808822624435),(746,1139547609419391129),(749,623997043402050974995499638963),(752,63145794043468081231188187460934246448),(771,1139547610829095128),(772,134702859387036),(773,4722789847075960176654),(776,28992077918),(783,14351864145614343323654),(784,4612194984014522056752),(785,14499438098204019736582),(786,14315123789751604543522),(787,963869287847886934),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,2454451368833296749082463590277145),(792,833265998635532440),(793,28413114401664562478006298),(794,3547451),(795,2596457948433337590067419230625852),(796,16443580632),(798,4722789852024097996817),(799,3318029),(801,3481873),(802,3514641),(803,3547409),(804,3449113),(805,3514649),(806,3416349),(807,3547421),(808,3318049),(809,14647165183078376472610),(810,14794739135668052885538),(811,3187043),(812,3186983),(813,3186987),(814,11745312907),(815,3219821),(816,819738704729284624),(817,52174511276858908223245567086349860904),(818,3219755),(819,136905573990601),(821,163425616307353245215308726278),(822,136351656902713),(823,16711811276),(825,138554572284028),(827,3547439),(828,282280554095039643588122443794),(829,14315123807345938333762),(830,2089320948200596116642836349575182),(831,119311374598343),(832,9187577558973267247304),(834,1914089222441615402),(835,3547447),(836,98967590625448),(837,4722789854223926706202),(838,111829881547431942942285874),(840,1711436585998639164),(841,76473745663672971553325268),(842,1035908187906162790),(847,136903426433181),(848,3547457),(849,14647165200672710262850),(850,2028448957264014187361744988487686),(851,3318091),(852,2150183021712667094620374800023562),(853,15052993570294320398402),(855,38689426680315922522431502),(856,1089951383434608754),(857,626472924366146514227314466984),(858,1080944184179867760),(859,3023183),(862,4722848418062922276878),(863,3514703),(865,3023191),(867,1558330689530323026),(869,3514711),(870,2810159),(871,13356005721448725102666),(872,3416411),(873,3039579),(875,3514715),(877,702641815480746012),(878,1116972981198831736),(879,1053922586415644778),(880,1777873),(881,13429788193594314154028),(883,623978000606390906284822233113),(884,35063091988392191936053318),(885,9298276039463033012434),(886,63144820480378256494269469948987801634),(889,2535581007851665260734022372622370),(890,122408203798455938494070850),(892,3383659),(893,3416427),(894,3481963),(895,11843386218203491139632),(897,1085466478256726161),(899,8892303539259110441160),(901,120409141239978),(905,3023169),(906,100949254004974105169363023),(908,10884029392041627942946),(909,1117021357562339383),(910,3449203),(911,3039575),(914,1103452285839327292),(917,9187514494833246453960),(918,284757342233196325944452268046),(919,12802463769505168965646),(920,16980582617),(922,9335151511563211866289),(923,102266997989522),(924,100949106390483070995275783),(925,103367400792108542938767439),(926,1121530461929537689),(927,13577744960948678754352),(928,8486470664938361307336),(929,1058466323049701515),(930,28455207006),(931,38689869442725882091987023),(932,16309305557),(936,37783396497502685851615326),(952,684627416971264024),(968,9003105606937009922230),(969,1139547611231617225),(983,16980582608),(984,343044839871526288367293883818481223254111),(986,819735405792378934),(988,837749804301860922),(990,927821796849270862),(992,7896048721899956518998),(994,981864992377716826),(996,98968060395688),(998,2312442300053332916468614301057042),(1000,299615645461923304932227940377),(1002,11806492700365767835677),(1004,9003105606939157643476),(1006,1135006073687965820),(1008,9335174029561080512725),(1013,1072111691360831840131811246127),(1016,1135041812513890484),(1034,9150548933144977547322),(1097,1094495120471548102),(1098,13429788191944845393964),(1099,95667176218673),(1100,196819561537603),(1101,196819561537571),(1102,9298280542513911234761),(1103,8633923006042299809964),(1104,2941249),(1105,563001634427650090),(1106,576512433376854048),(1107,12617998483),(1108,102816283074587),(1109,3449209),(1110,1089970077414260850),(1111,309521583996834513706558095407),(1112,6490831634016568900912030136336416),(1113,3383599),(1114,13872496542763753201752),(1115,28723642462),(1116,23287824478),(1117,27717009502),(1118,4722911475605470642232),(1119,3383611),(1120,539769061058762446553242501160),(1121,4722911482202540408888),(1122,3481959),(1123,9297861642867312123931),(1124,4464634545523806421080),(1125,1116992772810154000),(1126,12359895052267089952816),(1127,38689795660254835544285201),(1128,38690090848697360352673840),(1129,11142297321521979711530),(1130,103366642720795),(1131,309519165923712734181814820878),(1132,1094478076094898346),(1133,1441214006924009504),(1134,576512433108475954),(1135,1116978477548412987),(1136,1080949679992578107),(1137,11142315338119512449038),(1138,1094477525801844870),(1139,1396182408629731366),(1140,963870386017157263),(1141,109412029908202684592807978),(1142,792356585258722914493660520480),(1143,109962371203209),(1144,122407096840672632358789126),(1145,139104596893867),(1146,1135039057962598461),(1147,136904768422041),(1148,1139547611231568050),(1149,13960290457),(1150,16175005903),(1151,10268360758),(1152,13892968602),(1153,963850593868234838),(1154,963866538062061654),(1155,38690090848697360352739384),(1156,3481935),(1157,1121530463204606105),(1158,16175005897),(1159,232756908816962640674497576974),(1160,3449143),(1161,3121473),(1162,37783101309055210220683293),(1163,3383643),(1164,3416379),(1165,3121499),(1166,1135026967227105375),(1167,1134987379708313724),(1168,837755852756664378),(1169,116562259992780),(1170,16980312271),(1171,14698553551),(1172,28186771550),(1173,16980279496),(1174,16980238489),(1175,2072776),(1176,3481903),(1177,38687840089184949303033870),(1178,170436717895718),(1179,116562259992776),(1180,981902378725531702),(1181,16711901392),(1182,3383607),(1183,4464634531777025081376),(1184,3505129099475332366361),(1185,508958438966288416),(1186,1414228693312036890),(1187,3449175),(1188,9187564044322335940742),(1189,4612194984014522056751),(1190,1544761063621574670),(1191,221199),(1192,1117010367546572857),(1193,3416445),(1194,14698537099),(1195,13893066891),(1196,819739253143093302),(1197,103366643507251),(1198,1139547611231617208),(1199,76473745650166568704188588),(1200,102814740168794),(1201,1139547611231699122),(1202,38687840053155601924227086),(1203,3383631),(1204,16980517073),(1205,27506309415048039130251290),(1206,139104932995305),(1207,1139547611097399480),(1208,136353804197974),(1209,941352386000977974),(1210,1139547611231748312),(1211,9187528005075795230806),(1212,12684796050),(1213,8486484121853924925523),(1214,8929260079443331440723),(1215,138548934582331),(1216,563001633689305117),(1217,1035930179346415677),(1218,1089973374874959933),(1219,5111766435693264153259062161948704),(1220,1135035759427665981),(1221,13208413754460270542886),(1222,3481969),(1223,120409074057386),(1224,255044362147287244147764895758),(1225,3383667),(1226,136351858475181),(1227,563013729122713632),(1228,8486484158686758821927),(1229,1445725857519665212),(1230,14228791503),(1231,38690238458685894813351992),(1232,2028404386284037923462673126735878),(1233,136903694680217),(1234,2170465435547780508135207559380998),(1235,3416435),(1236,11142315338119445266446),(1237,463043377573878735656825651214),(1238,309517352092166872278503661582),(1239,1053962168162705475),(1240,136349642858551),(1241,9150639005139001606187),(1242,576512435457507354),(1243,136904768684089),(1244,13208332681418425950255),(1245,623997044361407791259610415304),(1246,136904768684149),(1247,11806492734450561318944),(1248,113643749955255696299327544),(1249,13651108582383788974135),(1250,176475374805042),(1251,4243179011357081313305),(1252,103366643761291),(1253,11585073225236054728730),(1254,6604510890821396422682),(1255,9335169527061702738093),(1256,13873054995715153657912),(1257,108208048306936699987705926),(1258,9298248997517256466510),(1259,9298253512118510493911),(1260,7674638260566769148044),(1261,131953073455153),(1262,131951059410991),(1263,113643491664804369251631160),(1264,1711436585461702716),(1265,9335169527061367193780),(1266,1094495120404332698),(1267,13577366650333239574576),(1268,3449191),(1269,14698619080),(1270,14564286664),(1271,113813011087505),(1272,134704738697353),(1273,14564384972),(1274,134702725243050),(1275,10201325592),(1276,136351858401432),(1277,1090000867967975594),(1278,13577871061738244931632),(1279,1794248),(1280,113643749955257344492765209),(1281,930969599781064652067789275161),(1282,136903694680169),(1283,136903694032953),(1284,8043708243427744768027),(1285,16645005501),(1286,1117012568180719711),(1287,8043708237934213775455),(1288,8486484144393913065499),(1289,10335953035),(1290,981897980679020598),(1291,981897978665754648),(1292,8539496120686536751460354921783334),(1293,1769677),(1294,136353804820632),(1295,128657491845258),(1296,7896134285344537362527),(1297,7896134285344872939615),(1298,1094477526070542490),(1299,1053959974374162527),(1300,963883579619401744),(1301,963883581632667694),(1302,1080981572138434655),(1303,99517547561103),(1304,1121528813870317752),(1305,963865987433357361),(1306,95667175931953),(1307,1035947775424774239),(1308,981902378188660782),(1309,981902376712265752),(1310,36574175471422334782791712),(1311,11806492736649853075488),(1312,623997044361407779714067169424),(1313,1080983771698561119),(1314,73450324125320197769986182),(1315,13577380161132188794897),(1316,133605831172309),(1317,120410617782426),(1318,1094498968359362743),(1319,4612231017210527285304),(1320,4722789871267900514333),(1321,576519582283087951),(1322,1441220604195110944),(1323,1099011915513651410),(1324,1441220603993653277),(1325,138554371817644),(1326,120409141239986),(1327,13208413754460270772294),(1328,27918336094),(1329,35063091961365645899743306),(1330,13577380165530571079721),(1331,73450287285873046319087750),(1332,1099011914909311159),(1333,12550643854),(1334,14698127502),(1335,75264598469620857803808968),(1336,4722789854223926640666),(1337,25569525854),(1338,576529479565672542),(1339,563009331009093680),(1340,1139544861915447469),(1341,4722789853673566847002),(1342,1950127361886519325),(1343,1094498968963309715),(1344,118761685926023),(1345,792357796324418884868403224608),(1346,8486475169637500305608),(1347,9187577558973267239112),(1348,623996742240588306150480822446),(1349,8486331036855090659496),(1350,75264487744112722557165768),(1351,4103501831972760588003893858323376422833782818),(1352,1121530463808970968),(1353,1094498968694874259),(1354,9334894775043940892811),(1355,8929070911221921120426),(1356,37783396502000237560561704),(1357,1121529914053157077),(1358,4612194984015461744688),(1359,9187577558973266985127),(1360,1711502557166149692),(1361,8892393620597372199057),(1362,1745104),(1363,73450877460088965743984778),(1364,8633918497494601515146),(1365,1053958323832209555),(1366,14631510227),(1367,21542994014),(1368,12765570287405265018909),(1369,11806425144171730042905),(1370,1094478076094898330),(1371,8486331036855090684078),(1372,13577366650333038239821),(1373,11806492698715963465745),(1374,247605539200129040543652315146),(1375,103369872980075242456801334),(1376,264950604278852041168223092815),(1377,76171477315286115515064503),(1378,103366643826845),(1379,15089999657227509891106),(1380,1089990971021205705),(1381,16711901329),(1382,9187573055923462799573),(1383,16617114724944771795730637837180223498),(1384,810742502202146832),(1385,4612194984016132948048),(1386,8458366497383761163935109255495706),(1387,8377239354493023089999500712058906),(1388,544987235649716256),(1389,1135043456009175101),(1390,1053937981860438159),(1391,16711786649),(1392,1121528264047370440),(1393,16617195862012337906097615151594356742),(1394,2028466291749552967052931537059858),(1395,576512433376919584),(1396,37783396497488938667343897),(1397,114857140314786375599095865),(1398,563001634427633696),(1399,1121529911972421813),(1400,38689795660247137419395104),(1401,103366642786331),(1402,7018540732099647383239450222518346),(1403,113652604392412726822567977),(1404,14020102025498824941675),(1405,8929206035155875692742),(1406,4722888963654916227154),(1407,222108463186019),(1408,6775141880085588885621298107613254),(1409,13318999609771288756258),(1410,8523368657785053659340),(1411,14020088512500852465771),(1412,76473192009122789901680778),(1413,1089975025887764626),(1414,73146911988722182323912850),(1415,8929066404872709161106),(1416,170436315250743),(1417,1855553418979311648),(1418,1058449279075721355),(1419,1139547609621012695),(1420,11806479223655571611689),(1421,1121530462131069129),(1422,8929264583050610270409),(1423,1139544862318100653),(1424,120410281820243),(1425,16711901401),(1426,1121523865061089449),(1427,1121523315305275561),(1428,1769553),(1429,9335174027910873489609),(1430,972895730300936330),(1431,15089945614031377539106),(1432,73450729886136926427553966),(1433,487304290122605574901487157182466651111458),(1434,2150183023526277184971203076702218),(1435,133606368133333),(1436,13624287371),(1437,1094477525197996179),(1438,13208332681419164295238),(1439,1666466560019677234),(1440,1121523315305160857),(1441,626472622208523650349258932396),(1442,1540294300586934359),(1443,37783396492985339107278880),(1444,1139547609419653304),(1445,819741454247182390),(1446,626468388938756412872705859722),(1447,465521977735543654411101659174),(1448,1058448728716075162),(1449,4722929484504072912944),(1450,112712156160054),(1451,14020102025498287628317),(1452,2535600816102142132265419658395682),(1453,1058448728715903115),(1454,37783101309046964621672465),(1455,1441220608355901472),(1456,14315123789751940145186),(1457,1638557),(1458,11806492700365566509081),(1459,120410617757883),(1460,102816485294234),(1461,1058449279075868826),(1462,981904030141407378),(1463,282280555164959807612756787240),(1464,842273196279382070),(1465,1094478076094660755),(1466,4464621024276342235168),(1467,1121529913046163637),(1468,103366643761299),(1469,94905289007702009469853725),(1470,12617998490),(1471,1950085030084952078),(1472,1135011021960085660),(1473,3505133605823738855456),(1474,12013617286),(1475,8966135548799832473746),(1476,114852675792886373519163437),(1477,74959009054180370175803424),(1478,3505147116621949804569),(1479,788223404419432497),(1480,7674552679528794251400),(1481,1094498968963571890),(1482,1094498968963571893),(1483,73450582456316567458594962),(1484,8929066404873044705419),(1485,4722614207239980056601),(1486,119861196963930),(1487,11806492700365230940177),(1488,11806425166162566520849),(1489,118207701663768),(1490,14698004619),(1491,1040449725651321031),(1492,1360149213027319846),(1493,2089335797133173826439968242941962),(1494,8855274904080005603375),(1495,1878064824006098994),(1496,4722789847626051567654),(1497,11437499272096421175334),(1498,16711803037),(1499,29922832695026112912244742),(1500,103916131229862),(1501,91277699765998297211592721),(1502,11806479189566281744401),(1503,12282052694),(1504,8929210537655118545042),(1505,626468388938715869480406302854),(1506,117659959230603),(1507,1040432681274458250),(1508,1612413468081176614),(1509,15533261962349013303352),(1510,14027448477),(1511,14497210525),(1512,16711884957),(1513,76473487157030168680571050),(1514,14563909785),(1515,16980582607),(1516,119861130453138),(1517,76171255841751290015031391),(1518,129207247749215),(1519,9335106460720444039306),(1520,1089998668676251814),(1521,16980074653),(1522,73148092724462484246880395),(1523,12322906976431257542726),(1524,6774904225824438227951665614864398),(1525,96217066496016),(1526,9298248963432396005392),(1527,12617998475),(1528,1121529912375025817),(1529,1974499),(1530,1135026967362044060),(1531,1139547611231781052),(1532,8486321992267675230262),(1533,8486321976872633163830),(1534,1704025),(1535,128657558978707),(1536,138553096478876),(1537,788223404620783751),(1538,14228791441),(1539,63140865388220204789723465664258441250),(1540,13577348635934797389872),(1541,13577348635934797389871),(1542,9187564045973885362352),(1543,1139547610761617589),(1544,1558304301049831450),(1545,136903761993873),(1546,1121524415823773900),(1547,9150548930945954291766),(1548,74959009283906837427200087),(1549,1080981022584717456),(1550,14698274955),(1551,9298212923638247186507),(1552,1103483076057931942),(1553,8597218685024632193230),(1554,8929061902373466046630),(1555,65288783417697960520188038),(1556,16174882969),(1557,12282323082),(1558,9298276039463032750258),(1559,846779546028163206),(1560,14430109900),(1561,14698619095),(1562,977381181073514550),(1563,10268786742),(1564,563013728854081565),(1565,4706053881015717925517962442309766),(1566,13208386729564038815782),(1567,108202698242195238399959087),(1568,981899631557959818),(1569,9298194954321929101383),(1570,73148092607368896418365574),(1571,9298276032309361516649),(1572,297137347494716228791800496162),(1573,114358941212808),(1574,828762946549137542),(1575,1121523863249158325),(1576,14020088512500852023325),(1577,9150675058121249792105),(1578,13355924648408021327914),(1579,14564384925),(1580,124806650757288),(1581,842273747646120104),(1582,8929151952371149840465),(1583,9298249016208954138736),(1584,247606446115881703097323814922),(1585,16711811229),(1586,623997044472097268399620161736),(1587,113643749955257346237980728),(1588,16175005841),(1589,6899906535768945041562),(1590,13208332681419566997542),(1591,6899906541816393212043),(1592,1090000867967713355),(1593,1094477526137757831),(1594,37783396492985338838646813),(1595,12618117945200271351833),(1596,963886882651070610),(1597,136903225057464),(1598,102816283967635),(1599,284758551638698846532605239375),(1600,563016481593081916),(1601,601692661014597149105469227034),(1602,1396179110363332663),(1603,8855491110951476633678),(1604,1657386792259280913),(1605,16711868624),(1606,810742502202212376),(1607,64684505060910222651138134),(1608,927840490828922958),(1609,8486430115490425069607),(1610,136901546647657),(1611,1139547611231748280),(1612,8486484121854260568154),(1613,8929151952371149299727),(1614,8633913996085943459883),(1615,1117005969499996217),(1616,9150620988537844391975),(1617,1094495120404390089),(1618,233104854622302),(1619,810742502202245148),(1620,1139544311555645621),(1621,1261703),(1622,11806492730052850343968),(1623,1396148323769171987),(1624,122105824769582096451960866),(1625,4125806661722910743014263376384913609589063714),(1626,16711614617),(1627,747786514375139103323181146126),(1628,96723363782084074471358512),(1629,96723363809080383468142640),(1630,1080962878159519856),(1631,16644964481),(1633,119307279974428),(1634,9187406391946964574286),(1635,1099011913835569335),(1636,4169211886128809115673),(1637,37783101309054662545375249),(1638,38689795615199594662830097),(1639,963866533296349201),(1640,12617998493),(1641,6863017558368784269427),(1642,411078048925814595148352666896638757109794),(1643,102816082534545),(1644,111829881506892948957519927),(1645,103366643761309),(1646,11745312913),(1647,1914089222441812010),(1648,10537279627),(1649,1099011914439475347),(1650,1121530463808970936),(1651,136905573728409),(1652,4612194984015730294826),(1653,14497210513),(1654,14027038865),(1655,14496800913),(1656,10537345169),(1657,108203104088588605979025455),(1658,599233709255209296722970951818),(1659,117659489140822),(1660,8966135553199758000274),(1661,63145347830456800377844448818769518618),(1662,7626800101776549144912080545464376),(1663,9150639005135377129515),(1664,14497251473),(1665,13872496542763753201720),(1666,38689869402176441069002778),(1667,11843327642267988451354),(1668,4612194976866287083552),(1669,8966099522201434030248),(1670,891425031574052344718489354278),(1671,11142099159290017587238),(1672,11806479219253901197359),(1673,950361788171845811),(1674,129206978478166),(1675,747786513489713412628992614414),(1676,129206978396246),(1677,1139525066746372238),(1678,8855491099955487432747),(1679,231450956193830),(1680,8855364976073895190575),(1681,8855473044873370263623),(1682,1139547609419407541),(1683,8043708236831480209423),(1684,747788327321254800621033611302),(1685,9298240005716868702286),(1686,940910601039015841513018605628),(1687,9298212957725321977899),(1688,4722929496602325114974),(1689,114856808282398597606752316),(1690,13892821131),(1691,14698029195),(1692,53198934853679317580349574),(1693,41210936217133817416515543696430268472),(1694,9150512881256066572303),(1695,1089991520709730487),(1696,8633778846318163615771),(1697,8929210537654111821963),(1698,594281947880267333963476230187),(1699,127005942538378),(1700,1117010369292337304),(1701,74962256217145972794523792),(1702,8486484108109022879815),(1703,846820508149126330986011484239),(1704,12323366350190788861966),(1705,111225787635561995961163824),(1706,100949475365900790123339790),(1707,6774938895399978805198602399047727),(1708,842273747645841542),(1709,8855121769051915493463),(1710,8486466127797655748697),(1711,8966153568148090634440),(1712,36574175471422334178689049),(1713,39881505204134218898388170430679998496),(1714,1117010369157464159),(1715,102814740168732),(1716,1080966725309087856),(1717,824243953288314904),(1718,842257802512646278),(1719,1116995522328051832),(1720,9150292205975515480184),(1721,846824135369716860208856891479),(1722,1035947774887903327),(1723,2072781),(1724,1080983771161690207),(1725,981863889979957264),(1727,94909974701381909530165295),(1728,73148092724444342305022091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24400081250281 0xb45df8449005a 0x10f44dd444b8892 0x112e079844a8d07) (w 0x11da394c60f1161 0x112422588b181e6 0x34c225c56d0893 0x1e6c4d6881281a7)) (q (w 0x289400084c11092 0x1cc02c80571782 0x49c50981411452 0x3bc25380e91442) (w 0x28ac2b48a2708ee 0x34c22584490ade 0x1126186893e81a7 0x34a225c4a107f9))) (q (q (w 0x12fc40b40d381e6 0x12fc42449ad9026 0x15dc06949bb90ce 0xaf46438a769983) (w 0x130442388131092 0x13d45dc4d7d8002 0xbbc0ea83230c12 0x15e41328aa7144a)) (q (w 0x34fc27ac1290ae2 0x15c451582291afa 0x129451680d30af2 0x23ec4fb8477094e) (w 0x11dc25184a1069a 0x12841a6837f1982 0x15ac66084770946 0x12fc3f4437f81a6)))) (q (q (q (w 0x35ec3ac4aa78fca 0xdfe079837e9773 0x33063cd84bf0f3d 0x50269fc56b01a5) (w 0x3a451081271b02 0x15dc07980ef08ee 0x5245ae4d7b81a6 0x3843bd88491026)) (q (w 0x460284c11452 0x13d40798a2d144e 0x129425084a70ae2 0x35ec69f837f07d2) (w 0x22c4069857701a6 0x13da069c0d30aee 0x8c4578437f82de 0x1a0421e83e289eb))) (q (q (w 0xc34650896487c7 0x183c44887ab0fea 0xc344f0443d81a6 0x267e307899e9163) (w 0x21f25aecc650d01 0x319643c87a318ea 0x11264dd8bdb0891 0x35d4121817711cd)) (q (w 0x15ac5f985af083e 0x1a5c2da893d0ade 0x26ec1868a59127e 0x31d666080d3142a) (w 0x222c47a8145168d 0x2df269fc8870f0e 0xc344128d7b8252 0x1d2a6bec2f712fe))))) (q (q (q (q (w 0x5142244d81828e 0x1db457487968893 0x1db2574c7ad04ae 0x35d26c1c74d0292) (w 0x1a6c45589df0ae2 0xacc22d814514b2 0x34c50a8473142e 0x1ff26c2c9bb141a)) (q (w 0x217a61ac0d3186a 0x321c2a08d87897e 0x26bc4134d899af2 0x27843e54d8b8c1e) (w 0x31d46bc4d8d96b2 0x16f42248d8b1b1a 0x254c302893f0b7e 0x22ac2f4830d0d32))) (q (q (w 0x33040a28a590d36 0x24bc4dd89f30966 0x2834159860f08b6 0x30d423989f71866) (w 0x24fe2b48d788893 0x330449784491b0a 0x112661989f30966 0x9ca61acd871081)) (q (w 0x1e941188ba107e2 0x1eb43cd874d0eda 0x11242624c758f4e 0x11244ff84768893) (w 0x361611883a28893 0x1dea6c3c4c11091 0x5243a64d8d88ca 0x134c4eb4d8f828a)))) (q (q (q (w 0x112426285771b23 0xce44404d93925e 0x95c2db8bed18be 0x150427d899e84af) (w 0xc3447a87a50f46 0x8212bc257132e 0x95a010c9ef011a 0x12ec1e580211b1e)) (q (w 0x51451e499f93ee 0x1eb4445887d0fee 0x27dc069866d133e 0x15b44f68b630af6) (w 0x2a9422d84730aee 0x267e6c98449098a 0x1da40a1822b1229 0x15ec3d580210fea))) (q (q (w 0x27dc5b183cb1112 0x11cc4f9856d13da 0x267c4488883098a 0x222a3fac92f0892) (w 0x1e9c3b2814704ae 0x27be6c0876c933f 0x36063b281490f0d 0x1d326c9c5730891)) (q (w 0x2fb65f6876b1872 0x34fa3facd930fe9 0x2ba463289871ac2 0x13144f587f4930f) (w 0x21444a888ae8feb 0x15dc2b98a43146e 0x11242bd8a390ada 0x215c06984c508b6)))))) (q (q (q (q (q (w 0x2472224c7f5005a 0x27fc3fa8449125e 0x1fd62bb84d28893 0x12fe42284bf10c5) (w 0x11dc457c46f0989 0x22bc22449eb8892 0x28e4114862e915f 0x28ec5218a3710a2)) (q (w 0x23ec457893910ae 0x15b42bb85730af6 0x1124069802d13d6 0x27ae11886208c5f) (w 0x1f4251bcbed0ed1 0x361c42c4a398462 0x1e74260879a9477 0x2154260884495d3))) (q (q (w 0x1ff4649829697db 0x26444274c6581a6 0x319426080790ffe 0x2fcc51585af0486) (w 0x2744069856f0ad6 0x1a5c34d893d1156 0x183c2b78a2b05a2 0x15c41d1884e9323)) (q (w 0x34dc51181408747 0x2ffc3758a290936 0x12942b48bf31322 0xe8c51349919aca) (w 0x28b42c189e113be 0x22ac30285e91322 0x1a6434d8bed12a6 0x5146be8a59168e)))) (q (q (q (w 0x27dc6b28ae91476 0x116c23784a5094e 0x183c47d866d098a 0x18bc224834901a6) (w 0xe8a4c8c5770747 0x25452249d18ada 0x1bac24d84990282 0x15cc47d84d3094a)) (q (w 0xe8c224834901a6 0xf9a4c8c9910c5e 0xe8c3178141093a 0xdee22484c506f6) (w 0x127c55589870879 0x1ec451a8d8f0246 0x254046809107ca 0x27dc336837b00e6))) (q (q (w 0x15ec262845b094e 0x18bc06985770ae6 0x274445783a3079a 0x1294317437b9322) (w 0xe8c47d837a8747 0x2e9c449437b8892 0xf962da89968747 0x1ff221ec0791355)) (q (w 0x112606987ff0982 0x12763bd84c10ef9 0x17d40da86310b5d 0x204c644881e8c5f) (w 0x322440446318eae 0x204a3d8c7fd0eaa 0x34c03a84c1138e 0x22c441244498892))))) (q (q (q (q (w 0x22be3cb881d103e 0x214442988b110b1 0x245452149878f3a 0x50c23b856d1466) (w 0x15ec1e580210eb6 0x27b423e891d0f3a 0x11dc4288bd7176a 0x27dc2408471005a)) (q (w 0x861bd84c5090a 0x86010893b06f5 0xdec262847117b9 0x131424089ff0042) (w 0x252c553402186f6 0x2a142b585791af2 0x26ec660843b061a 0xfa44978b63069a))) (q (q (w 0x841e284c308ee 0x2e423386a486f7 0x330417b8063005e 0x2a9c25a860d02ea) (w 0x26ec29f85430b4a 0x279c2c584f70af2 0x5346ba84db0a0e 0x1934324898d02de)) (q (w 0x2e0c3e8894115e2 0x52434c869b0d3a 0x283c50b80431742 0x2ee422c80e30462) (w 0xde40788d7901d6 0x100c56484050706 0x183c158837b06de 0x285461a847707d2)))) (q (q (q (w 0x362c01084c301a6 0xfa451c402f941a 0x254c45840638042 0x35e46c485870e1e) (w 0x1cac2f88a9109f2 0x26ec660843b0886 0x183c4978b63069a 0xf142618c3507d2)) (q (w 0xdee23b802f0042 0x36242ff89131741 0x16d42e48a171376 0x2ee42f880e30552) (w 0x10141c18c7b1af2 0xbc1bd84031592 0x11dc010860f0986 0x8c41398ba0805f))) (q (q (w 0x283a139c02107d2 0xdee23b80eb01e2 0x11c4566841d0e55 0x843a4899c883b) (w 0x21d22c3c57709a6 0x161c017464980c6 0xfe44cf88888b0f 0x1936010802f07f6)) (q (w 0x311c13982571105 0x193451b823115e2 0x34c307866d1b1e 0xbc1fd83f907d2) (w 0x15dc5b180f90042 0xbc01083f70b0e 0x161e21d899c84af 0x249412b80e313ed))))))) (q (q (q (q (q (q (w 0x95e01780210986 0x311c13986491105 0xfa4307823115e2 0x34c07c866d0042) (w 0x12bc3ce46498292 0x216219cc02d0672 0x24e41588339095a 0xfe4521885101a6)) (q (w 0xbc4ce83fb0eb6 0x95c42b8021005a 0x15dc0174257805a 0x26741fc83f707c6) (w 0x84017825708e2 0xce65e6802084af 0x214411881471229 0xfec3ad83f91486))) (q (q (w 0xbc19c879d0042 0x216219cc257005a 0xfdc12b8339125e 0xb6010802d005e) (w 0x84017cca313fd 0x112c0104257805a 0x1d940a38c388673 0x12842538c050f4e)) (q (w 0xac41f1cc5f0042 0x34c19c88091112 0x222a1fcc02d04ae 0xce601683f90672) (w 0x1d9c44082730f11 0x9cc2db888287f3 0x31d41fc8a371872 0x38c4fb866d1b1e)))) (q (q (q (w 0x34c25084a7180a 0xce42bf802d0042 0xdfc324427384ae 0x35f407189f71716) (w 0xe0c1bc876b028e 0x129c4ff8c050f5a 0x203c01680210942 0x95c26b833901a6)) (q (w 0x95e01684a504e6 0x95c01689270041 0x27fc651838084af 0x95c139c021094a) (w 0xc344f54257805a 0x30145168a290673 0x2ba45138a3b07fa 0x1294010825707d2))) (q (q (w 0x248c01684a70942 0x841e2802d0942 0x95e3898330805b 0x2f6c1bfca571509) (w 0x363c21d84430dce 0x100c20483fd16c6 0x26ec01084c3005a 0x110c1bf43f988ee)) (q (w 0xb460084bb0876 0x11dc01083c50986 0x5240318d7486ff 0x2d8c2028bb90ae2) (w 0x18e016802106fe 0x5246608ced1771 0x18c5ed8997028a 0x8417f83f91af2))))) (q (q (q (q (w 0x285415989ad1376 0x36121fcca0d01a6 0x28a46c780750ae2 0xff46028ca3145a) (w 0xb401080d313fe 0x100e25384a113ee 0xff444483e31115 0x1f7a1f1c0210942)) (q (w 0x6e40b78b9b0422 0x19740ec8689047e 0x35c0dd81570522 0x108c07889fb04e2) (w 0x183c22c849b0932 0xff401684c301a6 0x27fc1c283790706 0x842508c051b1e))) (q (q (w 0x2fb206bc9f7094e 0x35a0eccae90892 0x8c4459898d13fa 0x1ca451b86970d3a) (w 0x183c60283e31b1e 0x19b44fb802107d2 0x129c18f80d3059e 0x100c0ec84a10bae)) (q (w 0x35e4fb83f9094e 0x2ee42f8814907c9 0x10141c182af05fe 0x84261837f16c6) (w 0x7660698a151376 0x2b245b189c71981 0x28544d681d9097e 0x76601080d308ee)))) (q (q (q (w 0x17c415485b51871 0x50c010838318f6 0x2ba44ff8c051452 0x129c1398a3b047f) (w 0x27dc06b81d90942 0x24fa06bc0210986 0x284a031c02d00c6 0x18c50641d9824a)) (q (w 0x10845424063942e 0x338a138c0211946 0x9c45e280f711ca 0x5042b88a0b0046) (w 0x8406984c31af6 0x35c031802d0252 0x15c421d8a8480c7 0x11dc0168ac9069a))) (q (q (w 0x18c01083c50986 0xbd40ef815684e7 0xa4601680d31616 0xbd460281dd0131) (w 0x8c14880090186 0x842508d7b0282 0x9cc0eec02d0252 0x24ca031c0d700c6)) (q (w 0x29ac5be807305ee 0x5dc307837f0232 0x35e455382af0452 0x34c50b8a151aea) (w 0x35c2ba85690ae2 0x129c11f4273805a 0x127451d80210942 0x9cc251847d04e2)))))) (q (q (q (q (q (w 0x8fe01680630ae2 0x15a434086830e55 0x8423b84710702 0x8fc0ee802d0ae2) (w 0xb2031c0d700c6 0x18e03180d78ae6 0x18c0eec0e308ed 0x9c60718062847f)) (q (w 0x2592139c5690059 0x1cc6498ae9028e 0x28a42b88a2b094e 0x34dc32e8141112e) (w 0xb4069860f024e 0xb3e11f8271145a 0x1ef218fc0df00c5 0xbfc139831f059e))) (q (q (w 0x1d426088131476 0x18c06e80d304e2 0x2e042f8899484e7 0xe0c1c281070b52) (w 0x129c4ff897905ea 0xa44510874303be 0x374251841901be 0x9c413981291af6)) (q (w 0xb401080d3047e 0x86016857300c6 0x33040a48ce11771 0x183c1bd8b8d1736) (w 0x5dc2b48d790452 0x34c50a8575154e 0x18e01685711aea 0x5240928a131771)))) (q (q (q (w 0xdec0318b9b135a 0x35e4553822902ee 0x15c42b485751aea 0x34c50a802d0c1e) (w 0x8425281dd142e 0x363c4f7402181ae 0x1ddc0a28796805b 0x34e01088ba80c7)) (q (w 0x35e30c86131115 0x22144248c1110cd 0x8fe463886683bb 0xcca138c3c10755) (w 0x1b5c34b81dd0c2e 0x9ce170868f117e 0x2222148cd3310bd 0x294a167c6130c2a))) (q (q (w 0x254c67d431f881a 0x28fc34b8699122e 0x2d8c15e8a0904e6 0xbfc30b88470ef6) (w 0x20ec238847308de 0x9ce01088411092 0x2bb21bdc94f1821 0x424608437f8042)) (q (w 0xf065578a3e8757 0x2d8c3bd81450f35 0x1e921f1c47308de 0x22e21f2c785028a) (w 0x5143cf43f98042 0xc1431944038efe 0x108e1cb8021021e 0x14b460882db13c1))))) (q (q (q (q (w 0x22ec37e86d70e66 0x150430a8ca5116e 0xbfc14844498042 0x12760788b8488ef) (w 0x12fe542840d14a1 0x320a260c90d16c5 0x43c296c021139a 0x2fcc3a48bf48baf)) (q (w 0x107620e8bf48c1f 0x2b5a307c4c10c1d 0x28fc4cb86970b6a 0x19260108617060a) (w 0x18ca326c94515a9 0x5dc3054633872e 0x22fc326460b8042 0x772326c6970d32))) (q (q (w 0x146459241dd9172 0x1a3e17f8d2c8d07 0x1122373c2ff0a59 0x38c3364449872e) (w 0x18443508a3f01e6 0x1c4e010860f059e 0x1ca63d384490f49 0x1124395c2310ec5)) (q (w 0x1a843368d81099e 0x38c01082cf0c22 0x1ad422486de8fa3 0x3cc3e88cab19c2) (w 0x1ca408480eb0e26 0x254c34786e7021e 0x8430782cf14c2 0x18de01086368dcf)))) (q (q (q (w 0x1c4e5b1836f0dd9 0xb3c3738a7308ed 0x175a373c0210c1e 0x1c4c3cd45d7860a) (w 0x29842eb86a112a6 0x1eec413883d0c22 0x210c423802105fe 0xee457a4713859e)) (q (w 0x133c0f88553076e 0x16f407988090562 0x2d8c302860306de 0x148441887a705fe) (w 0x1a842eb86e70e26 0x29844a986d10c22 0x183c16788b70d7e 0x5ec5db45538042))) (q (q (w 0x3cc27284e90f2a 0x4442a785bf06a6 0x180c37684fb0226 0x2c643d1852d0c0a) (w 0x1e843c7879905fe 0x175c37387130ae2 0x29844a986110d42 0x183c167892913d2)) (q (w 0x1bca088c0210aa6 0x20b43e38b6306de 0x1b942668a5e8227 0x2264376862d06a6) (w 0x2c6408984fb1136 0x16f42b8854f09ba 0x165430286030b7e 0x254c30886a10a42)))))))) (q (q (q (q (q (q (q (w 0x8449489e914c2 0xb3c373871305fe 0x44608885530c1e 0x32c2089c4050989) (w 0x1ce465d81a311e2 0x1da411883f11912 0x15c42a7887b0226 0xbfc29686050c06)) (q (w 0x21c444487ab16c6 0x1c3408887d7106a 0x175c35089530d7e 0x184453088b71176) (w 0x183c3738713059e 0x8432641118042 0x1a9c1a98b008a5b 0x16fc2b8815f10ba))) (q (q (w 0x180c1a183ef0a9e 0x1afc58c86ed0c0a 0x298445b86a112a6 0x216c41585210c22) (w 0x8417f883b0f86 0x4444328861059e 0x17c2088c60f0dce 0xd0e25784b3182a)) (q (w 0x1ca417f86030b6a 0x29842eb89530d1e 0x15c401081110c1e 0x2a1c58d8c6286a7) (w 0x193617f8aa08aa7 0x154a347cc010d02 0x8453089530c9a 0x8453089530d1e)))) (q (q (q (w 0xd4e307811106a6 0x21fc3d38d1d0845 0x15e4151442385aa 0x14441b085a50bee) (w 0xd0e1a18b63160a 0x30c39b45a58966 0x304223ac4750b66 0xd4a326c9e11236)) (q (w 0x13bc2d643538c2e 0x10ec22184590be2 0x13bc2d28bf489df 0x1c9434045a58222) (w 0x183c43086151802 0x4441a985a505fe 0x266c65d45a58042 0x17c415482310b6a))) (q (q (w 0x30141c18c7b0eba 0x16942578b63098a 0x183c43086150222 0x772088c35305fe) (w 0x222c30e8571047e 0x776010860f0222 0xd4e52985711109 0x12bc2598b05081a)) (q (w 0x1874433884903ba 0x77630781111116 0x219c60084bf0f59 0x774307888b0c3a) (w 0x247a25fc0210222 0x1dac0758ce101e2 0x311c45d870d1912 0x84445861d1092))))) (q (q (q (q (w 0x1e343508aba8b4b 0x38c15486110462 0x13146028c7b0ed6 0x1694257888b0c3a) (w 0x4440ee84bf16c6 0x2242088c0210c1e 0xf8c13940d781ae 0x14b42a08d4083bb)) (q (w 0x8a43368cbb14ee 0x15ac079842305fe 0x185c2398579025a 0x4442b881dd08e2) (w 0x15ac23b41dd8042 0x51452c869912a6 0x21943bf879f057a 0x11cc238857103ba))) (q (q (w 0x7760888c570222 0x1922139c5691b21 0x1e9c15e8145021e 0x2d4a1f1c8890f0e) (w 0x3cc096866d0452 0x185c6c880210aea 0x9cc238847307c6 0xaf40a283c084e7)) (q (w 0x9cc432877f0f3e 0x444238861708e6 0x44462b802103ba 0x147c01a80b283bb) (w 0xf0603c800e84e7 0x2b5a1f1c3970d9d 0xccc34b869b1796 0x25fc30d82bd028a)))) (q (q (q (w 0x8411f87ad10ce 0x11cc62b88910f1a 0x774088845b08e2 0x134c18f86ea8223) (w 0x2ac43d241dd910a 0x2984368802114a6 0xff4262431f8042 0x11de0888423895a)) (q (w 0x1e6c4218ccd0eb1 0x13ec64444bf8042 0x2174430875d0a5b 0x22ec18f870d10ca) (w 0x51425f45a58042 0x1d7225fc79b0ef6 0xc7c350879f173e 0xc7e4ee80210c22))) (q (q (w 0xc7c09685790b49 0xde422c840d097e 0x38c01084c5180a 0x12d449784ad08ee) (w 0x186c423431f8222 0x43c17e863288ef 0x186c3d588831366 0x219225fc02105aa)) (q (w 0x15bc25f45a58c36 0x11dc2d28cbf096a 0x2b218fc111063e 0x30c2d944bf8102) (w 0x2384199460f970e 0x1844350866d11b6 0x15a407180f30042 0x8418f8575025a)))))) (q (q (q (q (q (w 0x19262b48cbe8c67 0x442319c31f0c66 0x360a319c633096a 0x38c45b86d71562) (w 0x11642068349180a 0x24bc01084c506f2 0x44425a86330222 0x1a9e0a3875c8d1f)) (q (w 0x12d4262879f180a 0x18cc324868f095a 0xcc218fc111063e 0xe0c3d746338452) (w 0x12362e4848c8c93 0x134a18fc111063e 0x24ba307c60f160a 0xc7c088868f88de))) (q (q (w 0xc7e33683368223 0x2242373c0211149 0x2a22379c6170c36 0x1c1a389ca6904ca) (w 0x1c1e6008bf50876 0x1c1e383856b1b21 0x1be437584c707c5 0x22bc31b8733081a)) (q (w 0x20943cb881f061a 0x1be63798813103a 0x2b9a392c02115cd 0x1bcc394c0210cda) (w 0x2d545ba8ada8fa3 0x3cc3e8802111ea 0x15e420f84bb0fa3 0x1d2a41ac7071802)))) (q (q (q (w 0x5140a3877103b2 0x4945098d8e9133 0x226e44c876d0db6 0x20d4452c0eb01e2) (w 0x1be608887070df2 0x2fd210cc2190e25 0x1be637c84d313ae 0x34b2245c48b1091)) (q (w 0x1be2383c02114e6 0x13cc54246f981c6 0x10ec3a4846908b2 0x29f2234cc010df2) (w 0x1fe437cc6110562 0x20d63cb80f30042 0x209441a80e300c5 0x10ec3a048358222))) (q (q (w 0x44441a88228e83 0xfc457848358de6 0x2fd423987d0915f 0x300425d8575083e) (w 0x11a42b887410ad2 0x11cc45247d19802 0x1d0441a87d117ea 0x11a660084690ae2)) (q (w 0x1d0410c86f91001 0x1bcc600856b09a6 0x2194088881710ce 0x86601084690f3e) (w 0x15ac239874117e9 0x300410c81450efe 0x1dfa10cc4690f3e 0xa42239c14501c6))))) (q (q (q (q (w 0x1bcc10c829194e6 0x11a4433879f061a 0x11cc4a142198042 0x15a44308575083e) (w 0x219c3cf830d0432 0x8660108c0108d2 0x1dfa06bc2cf01ad 0x185c43342cf855e)) (q (w 0x3004238841c883f 0xfc419c441d8432 0x11ce2c2869888d3 0x29643c382af1011) (w 0x32b22c2c30d195a 0x13bc53746999226 0x300420e8bf508e2 0x1d5210cc21908e2))) (q (q (w 0x2aa220ec76102ee 0x4740ab44ef91ca 0x1be646c8ab500b6 0x1f464098a531039) (w 0x20d610c8c570981 0xf8c2ff8a651531 0x245c4c686fd0e66 0x18dc248830b0daa)) (q (w 0x18de0108541072e 0x12bc2598c571609 0x208c31b840d1173 0x204c40e8825103e) (w 0x1b1a31bc6f309c2 0xbdc53082ef0da2 0x1bb2363c0210e0e 0x254c34b84931152)))) (q (q (q (w 0x21fc53088bb0da2 0x20bc3e5886b1106 0xdbc363835314a6 0x103437985ab16c6) (w 0x2d3a1a9c8b90042 0x19b449945ab8042 0xb94030810700e6 0x16ac17b813b0272)) (q (w 0x47c0c68169185a 0xa8c0b78b2d004e 0xe0c1c289dd09ee 0x4b437984c5180a) (w 0xd841a984af0af2 0x1860108c5716c6 0x3d45348a0b0df1 0x56a030c35300c2))) (q (q (w 0x2b740a0411d823a 0x44403086368273 0x18641a82710432 0x12bc25984710685) (w 0x16cc54088e48277 0x47608f811c84e3 0x18208fc69913c1 0x2372030c2190276)) (q (w 0x1be440082b112b6 0xe32151c02110ca 0xfc428a875d006e 0xc54310800d07d2) (w 0x1f1415182f70622 0x15e43f4822901e2 0x2d8c45c8361084a 0x218442f886718ae))))))) (q (q (q (q (q (q (w 0x20ec09d8817083e 0x20d410c811100c2 0xde06b87d0801b 0x1f2c44183bd10fd) (w 0xdbc0c986050c06 0x2d8c3e4895314a6 0x298438381dd135e 0xbdc1888315185a)) (q (w 0x1d24375840d01ae 0xdc668802109a6 0x134c3a486eb081a 0x8640888835001a) (w 0x8417b8290806f 0x205c43380d719a2 0x20d410c8111006e 0x16bc39b85f4806f))) (q (q (w 0x245c39985ff0b6a 0x11d420684250922 0x1854010847116c6 0x209440f83970a82) (w 0x1862698813103a 0x24c10d88e505e9 0x15f408c8a6b0cba 0x3401b811100c2)) (q (w 0x19ca006c219106a 0x76c0ab40618c2e 0x34c42da866683bb 0x185442f847116c6) (w 0x34433883510c2 0x360108219006e 0x30245978ab90d55 0x9f42de85fd09f6)))) (q (q (q (w 0x15c43768cfd1036 0x254c34b870d0e4e 0x1fe41588a611176 0x184c40888190f6e) (w 0x8440f88251046 0xa462ba800c806f 0x2d8c1b78569006d 0x204c006821901e6)) (q (w 0xac450c40378222 0xbdc4ee83308547 0x38c66881130cda 0x22ec34b8b6318ae) (w 0xdc096802101ae 0x8410c8291106a 0x3d408e845c81af 0x35c561871301da))) (q (q (w 0xdc0068219095e 0x110c66340378522 0x101463140d78876 0x8a435780790eae) (w 0x15d40968569103e 0x843fc88130c2e 0x3408888251036 0x3b610c8b630276)) (q (w 0x11640ef85a905e9 0x44c01183790132 0x464535855318c6 0x15a42388b630276) (w 0x3401b80ed0522 0x2022006c0f30432 0x294a01bc87702ee 0x205c24688230c36))))) (q (q (q (q (w 0x12b4307840d103a 0x18c2076c68f0962 0x13ec15187110226 0x206c0bb8569103e) (w 0x186c2ba812d0ae2 0x1e4c01087f91046 0x204c076868f125e 0xcc2076c111001a)) (q (w 0x2dd411484930266 0x15e4582812d081a 0xe5435240f58042 0x124c248810d0216) (w 0x16d421b85ad081a 0x13ec15185e502f6 0x3d4269883f120e 0x298435088ab0da2))) (q (q (w 0x243442186111252 0x1ff4497868f06de 0x1e6c4208477193e 0x209c3dd883b108e) (w 0x3425684b1107a 0x8449440f58042 0x3434784228217 0x1d8c121843c821b)) (q (w 0x49450982291992 0x1e1436f887f1132 0x349c4d5411d8f4a 0x8a46648a130486) (w 0x2e743bf89611132 0x474529879f10c2 0x15e409680e301e2 0xc7a08eccbf0042)))) (q (q (q (w 0x4ce07180f11136 0x2c1420684250239 0x3d425684b10d1e 0x47600680ed021a) (w 0x124436c86a10265 0x8a4582840d084a 0x201c40483970d1e 0x15e4096811d1002)) (q (w 0x3425684b101da 0x840868cbf01ea 0x16cc3438b10823b 0x84529840d0c22) (w 0x282c0928c2e8267 0x4ee2d68a8104e2 0x13ec594814509e9 0x21d443f87850ec6))) (q (q (w 0x8c4457417b8f4a 0x21843ae84fb028e 0x5ec529879f10ba 0x2194099888282f7) (w 0x4ec206811302f6 0x32fc07189b10afa 0x34347892f09a6 0x4ee0108ad88267)) (q (w 0x3d4086813301d9 0x44c3d840f5823a 0x202427d8745131a 0x1a3c07a880d100a) (w 0x43465f800d125e 0x131207ac021023a 0x324c15187110e7e 0x20fc34784fb0452)))))) (q (q (q (q (q (w 0x32fc42387fd1086 0x21dc5dd8764821b 0x73c33286ac823b 0x7b40ba839906ba) (w 0x8541ee83df0426 0x1d841f880790b16 0x13ec15141338042 0x5ec69e821482f7)) (q (w 0x263408e813302ee 0x1a6c34e88b312ce 0x26c44ed83370d2e 0x32fc22380e30226) (w 0x84237836f025a 0x236c0bd869a8267 0x217443082b102ee 0x444497813310ca))) (q (q (w 0x4b40868cbf0a42 0x3d42b885690aea 0x1d52088c021001a 0x38c089866d115e) (w 0x24bc34784fb0452 0x44440688051012 0x15d4096810d197e 0x3407a85710ad2)) (q (w 0x38c45240f58042 0x3425a80ed01ea 0x3d601089b481db 0x4f2086c4710919) (w 0x434076411198b2 0x1cbc24840ed801a 0x3b2086c021072e 0x16c46c40ed81e6)))) (q (q (q (w 0x1d041b44133956a 0x211a09ec0ed150a 0x315c58e417b93aa 0x84226421996c6) (w 0xa46010849484e3 0x1242151c0210925 0x8422843438042 0xd76010845286a7)) (q (w 0x125a1cac021089d 0x841ee43bd8042 0xf7e01083de87bb 0xf821ecc02107b1) (w 0x844c043e18042 0x10de0108a4e884b 0x230a21ec02111b9 0x843a844478042))) (q (q (w 0x113e0108610889b 0x22da228c02114c1 0x843a244538042 0x11d60108a6288bb) (w 0x66a246c02114f5 0x8439c419b8042 0x4b6010812c8923 0x2b4a249c0211145)) (q (w 0x8419044958042 0x125e0108afc8643 0x232227ac021157d 0x845f445158042) (w 0x16a6010890e8aa7 0x32022d5c02114e9 0x8434545fd8042 0x18460108cca8c1f))))) (q (q (q (q (w 0x33a2318c0211949 0x8467d46378042 0x152601085488ccb 0x3422333c0211539) (w 0x845d846738042 0x1a6601086ae8d17 0x29c233ec0210cf9 0x845ba469b8042)) (q (w 0x1abe01089428d5b 0x241a363c0211a09 0x8469846d98042 0x1c1e01088ce8df3) (w 0x34ea388c0211a9d 0x8445e47138042 0xfce01083f28e5f 0x35ca31ec0210c79))) (q (q (w 0x8446847378042 0x4f64ff813c8043 0x223c39cc9690f5d 0xabc120473f8c2e) (w 0x1d1636583528e83 0x203a3a8c61710b1 0x185c43e47938c2e 0x5dc4a683528fa3)) (q (w 0x8fc5908270906b 0x19c412489470212 0x34bc412821312fe 0x185c424423f910a) (w 0x19c62b7812c8493 0x1e4a44cc6171109 0x1f4441a823f1662 0x8fe30b821f025a)))) (q (q (q (w 0x1dac55687030b65 0x116c30b823f00f2 0x1f441248355025a 0x17342f585ef0b26) (w 0x15a45f9856f0fb2 0x2d8c2b587510ada 0xf2439f847b0902 0x3211fc4c508fa)) (q (w 0x3639f823f0ada 0xff454d8569166d 0xd72006c73f001a 0xdb461d423f86aa) (w 0x24321b6c0f301de 0x343c9c9ff0902 0x12945f987d8801b 0x17c241ac5c9095a))) (q (q (w 0x172441a847112da 0x226e39f800d106b 0x29e1cb80a710a1 0x16342c581f51891) (w 0x22a61548ce69147 0x862457c4a51591 0xa241654219894e 0x22e62bc812c916f)) (q (w 0x16a61cb81c50b51 0x22ee15f8c210be9 0x144c593836709ed 0x208452a888e86cf) (w 0x22fe5028588917b 0x230e447830d0f51 0x3122463c1970421 0x231c66a48c98346))))))))) (q (q (q (q (q (q (q (q (w 0xaac17c8330918f 0x6f40e1862902be 0x854109817102ea 0x1ac2314c6a10cee) (w 0x1ac2467c0870102 0x234606e80df19c2 0x237606f80dd0d61 0x1ccc2de8b590c09)) (q (w 0x34c3978447048a 0x2d6a483c619087a 0xf1c4fd490f824a 0x51c0898766878f) (w 0x12d449787a90906 0x1a8439986ec922b 0x185c17f844f01a6 0x2204121890e922f))) (q (q (w 0x202c1588667087a 0x245c41080e111ba 0x185c3e9883310de 0x8c448a836f111e) (w 0x1ea45b18c29110e 0x2904446491b828e 0x23ec1f483f71236 0x2d8c61489150966)) (q (w 0x246e3b381470f52 0x245c1588461120d 0xaa45978330920f 0x22342e18ce70e46) (w 0x103c30185b5120e 0x34c07a86a10e66 0x202c3078245089e 0x218c42a80e11042)))) (q (q (q (w 0x34dc0718109024a 0x1f4c419886f1426 0x23443d4830d0c2e 0x237448a888f1236) (w 0x2160428b908b87 0x223415880e11015 0x102426284851067 0x234648d85c3110e)) (q (w 0x147a483c0d30d2d 0x241c198491d806a 0x2344139821f1247 0x106418683c90796) (w 0x33c426287a9090a 0x170c4438c290812 0x245444786171236 0x170e4a9845084e7))) (q (q (w 0x3342468c2f71245 0xcc4410891585ee 0x6ec34d491b899e 0x4243588027043a) (w 0x335c66e80c11042 0x1ea40a487670116 0x87c1398789028a 0x1592196c329065a)) (q (w 0x2cc2c9856900e2 0x12d45b18389070e 0x221c038c4090982 0x87c19687f30452) (w 0x1ea40a487670966 0xcb61398789028a 0x1ea2038c4b300e1 0x9cc3c48145096a))))) (q (q (q (q (w 0x223415e891a8983 0x1a5c2578c0518c6 0x1304447861701a6 0x5243b381450f52) (w 0xcb619682730f12 0xe24196806b097d 0x1ea46778b630986 0x1e240a48767028a)) (q (w 0x714246406b84e6 0xcb61868cac84e7 0x31f2246c6af0fe5 0x1adc1ee44bf84c6) (w 0x5b462a44c193ce 0xf9c2b9805c8acb 0x246e20b80f480bb 0x2b02494c4170779))) (q (q (w 0x15b403049338992 0x25ac4a7872c9273 0x221420f8397082e 0x15a4591887d1886) (w 0x116c030800d0ad6 0x92437984710ea2 0xd72396c6171272 0x85409646cd8d9a)) (q (w 0x1aec4a3835c9277 0x1cb42ca8486927f 0x121e3798061001a 0x13e44ff8c7f083d) (w 0x1f4444c84c9090e 0x9242b58569113a 0x342ca87511272 0x92639686f300c2)))) (q (q (q (w 0x107e2b6856b0279 0x9240068595113a 0x3603086f30e5a 0x32fc00685770fc1) (w 0x92630d888c80c3 0x2182243c61d110d 0x1bce30e8853082e 0x32f2396c693090d)) (q (w 0x1841a647518c3a 0x15b426283f707ea 0xfd6128881e80c3 0x32fa163c2c70bf1) (w 0x1842b687d18902 0x226630d88828fc3 0x32fc23d89370f5d 0x1f84030800d0ada))) (q (q (w 0x1f8630e881e80c3 0x218249bc61d0f4d 0x18743c349398c3a 0x250e30e88529283) (w 0x24e43498417090d 0x22624a2c943001a 0x1cfc124494b88fa 0x186c23e887a8493)) (q (w 0x253609d87688e7f 0x105c36286d10685 0x12942d283970e76 0x344f9873f12e2) (w 0x2264030847708b6 0x3425885690ad6 0x1ebc00642498492 0x21ea124c2490986)))))) (q (q (q (q (q (w 0xdec1f044c38c36 0x1b2436289090da2 0x18423b8355072e 0x15ac261835506a6) (w 0x15a42d2894b12e2 0x11dc25284b10d1e 0x3412485951136 0x21da124c45b00c2)) (q (w 0x11ec495437b8c3a 0x3412487d1197e 0x18430e88428493 0x130e2ba812c88ef) (w 0x130a089c113125d 0x2f9c1ef887f00f2 0x43403c88b88b4b 0x25d426b894510fe))) (q (q (w 0xd541bd85110ae2 0x18744978cbf0492 0x342528939095a 0x1bcc1ae410d9286) (w 0x9244ba84870c37 0x32fc4a1800d094a 0x34252861a8e77 0x1394263872d1286)) (q (w 0x1cec27c851106f6 0x169435d894713d2 0x12b44978cbf021a 0x44c3b284a51272) (w 0x43630e800d0492 0x20240dd88d90fc1 0x47410982f705fa 0x1e43508677065e)))) (q (q (q (w 0x139409689db0de2 0x131c269837b0aea 0xaa434984f90a22 0x24bc65f895d12ea) (w 0x1d940a384ad094a 0x24dc30e82490226 0x29e22d2c00d096a 0x276c197875105ee)) (q (w 0x15d435082a9057e 0x16d443f86f10bea 0x24e43748ac109ca 0x44c3b28147094a) (w 0x13e425a89370492 0x344978cbf0a36 0x1b2c1ae432f8c3a 0xf8235dc6ef0c37))) (q (q (w 0x14f629e838f127e 0x23cc0eb85ed1849 0x22ec3a8855b0a7a 0x1e435d84e902de) (w 0x132443f8575025a 0x9240898765065e 0x13e426a837b090e 0x344978cbf0a36)) (q (w 0x1d04404432f8c3a 0x21fc2ba832f025a 0x24e430e84f91266 0xdec243800d094a) (w 0x32fc161836c865f 0xfa447d82490226 0x184006892f021a 0x2024366811c89ab))))) (q (q (q (q (w 0x15d409689db09aa 0x1bcc19785f70226 0x25042d284a5090e 0x24bc08683e911f6) (w 0x92465f89430c3a 0x132423a411d801a 0x16d408e887f072e 0x9241bd832f0be2)) (q (w 0x25044a18939197e 0x24bc08683e911f6 0x169424386f30c3a 0x4b208ec00d094a) (w 0x24242bc83e100f2 0x21fc1cb83430daa 0x121c379811d0ae2 0x1d9425289390b4a))) (q (q (w 0x187400682490226 0x6cc00f803a823b 0x25d42fb838d17c2 0xd3c1aa837b0a22) (w 0x4341f488fb023a 0x24bc65f82490226 0x1eba00fc943001a 0x129400f80ed1592)) (q (w 0x1840068cbf125e 0xee61185f0803f 0x108c00640619522 0x10a200fc01f0492) (w 0xa8a086c5d306d2 0x90c08485a10da6 0x6ce3038592823b 0x92400f842308ed)))) (q (q (q (w 0x34c589400d801a 0x9260928a94803f 0x32dc40d86990ff1 0xda620b82a2865f) (w 0x34a1bdc41706b9 0x52431e438d801a 0x11d617b87248853 0x1dec3cd8145163e)) (q (w 0x145c15482c5096e 0x349464885f10bea 0x17b454544778d06 0xe742cf81b30486) (w 0x42c3ac871d046e 0x15a442084c90852 0x1724422856f0fca 0x20fc23b85b50ba6))) (q (q (w 0x8de3418d251922 0x15ac11b82a912dd 0x42a11bc56d001a 0x2a2c121859f0e3a) (w 0x15a442084c90ade 0x20fc11b877b058a 0x172442285b50d06 0x15b4006856b08ee)) (q (w 0x13e449a85f6846f 0x15bc3f28c9309ce 0x42c4f48911107e 0x8dc3fe856b001a) (w 0xc5c13544298ada 0x175466280cb163e 0x172431785ad0b5e 0x8de2b6823712ba))))))) (q (q (q (q (q (q (w 0x8dc42284c90851 0x15b441f852109a6 0x15a442042378ad6 0x1c3211bc56d046e) (w 0x1dea135c58d01a6 0x342284429857a 0x11da243c6d108ef 0x185442444b7934e)) (q (w 0x14f6006845289ab 0x9442d2c00d0879 0x17b6343844e8bab 0x125a303c5c30c01) (w 0x1b2c29e462f801a 0x1b36114801e8d77 0x1142053c0a707b9 0x1b5620b86d3975e))) (q (q (w 0x1302374c00d0dcd 0x242422e44c1872e 0xa42396c3dd0de7 0xe5c1ee86b90da2) (w 0xfc4084857510a2 0x84c0968b6b10a6 0x684312865b039e 0x29417b827903e6)) (q (w 0x191c19a83370146 0x1efc42686a10cee 0xfc42bf82d5001a 0xe5c42883990002) (w 0x1a419688948343 0x57c329863f0e0a 0x1a60fb833704f2 0x73e10a84e31a31)))) (q (q (q (w 0x19140d180690145 0x22cc34b8335066e 0x15d43f381cf0cea 0x1c5c1ef85590b16) (w 0x1efc42681a10d82 0xe641c883f1001a 0x3462034c39710a2 0x333c3f388ff0d32)) (q (w 0x214403481490efa 0x17da034c00d072e 0xfc439640a38cfe 0x13e424a88508343) (w 0x215c34085f10ae2 0x110c06b88550bfa 0x130a06bc30d10a6 0x25420e7c8530452))) (q (q (w 0xcc427c82a90bf2 0x113c4c686a10b1a 0x214c30a81cf08ba 0x261a0e7c859061a) (w 0x1e7406b81cf0b86 0x18541a6844316c6 0xd24497885910a6 0x35e1f4843f0696)) (q (w 0x1e720e7c3a5093d 0x1c43ce41f399ae 0x3744814071828a 0x240a0fbc0df19c2) (w 0x406e80df03b2 0x1c603881d98efa 0x1c42a5831119a1 0x5140ec40718002))))) (q (q (q (q (w 0x1c6038879d03b3 0x240c453866d11a1 0x21c5df847d0452 0x284c2598cef0fce) (w 0x214c66b8cf114d6 0x1e74000800d00e2 0x1a1422e407183b2 0x408c80708623)) (q (w 0x5a038c1d90f3a 0x5e038875b01be 0x6820eccc2916c5 0x129c425806980d2) (w 0x20e411381d910a6 0x240c03980910fce 0x1e7406e8a6b199e 0x40a481470efa))) (q (q (w 0x1c43ad8017001a 0x18541158068802f 0xfdc425883900f2 0x12d45b184a710b2) (w 0x1d6c48287e7098a 0x330c0ec885319e2 0x301405840698262 0x68618a8c8e80e3)) (q (w 0x2fda1a5c287189d 0x14fc2a08859062e 0xe6437f83368733 0x17d431384f90552) (w 0xe9600b81b50be2 0xe922fcc1f70ef9 0x12c42b1847d02d6 0x189a1d2c8530b92)))) (q (q (q (w 0x15041cc8859181e 0x12143be43998a7e 0xaa415785f70c7f 0x17c445b85f68c8f) (w 0x19d637e845c8ca7 0x6ec42c86150a56 0x5ac2bf82ed0ac6 0xe64263825f0b9a)) (q (w 0x5a45bb84d110a2 0x13b41a545cd80ea 0xd2e03a8b770b9a 0x181a276c0170d5d) (w 0x1f9a2e6c5410c2a 0x13b617b857909da 0x5c1148647003d 0x1ffc00688b90a26))) (q (q (w 0x162437b850a8a27 0xc244c682ad0c5a 0x199c357845d003e 0xe9442c450b8452) (w 0x15c442883990a16 0x1d43f3800d0452 0x1ffc00b87bf109a 0x13b42ef84e10afe)) (q (w 0xd2c289862703ca 0x1ab43f3434b8af2 0x215c3ff80170af2 0x231422e434b8696) (w 0x37c3e081408733 0x5c00f43a581ba 0xe945cd877c89db 0x1cc0068229002e)))))) (q (q (q (q (q (w 0x1f9c3ff817700ea 0x341148698874b 0xe961d287e70ffe 0x10da285c00d0d31) (w 0x144e42a885712a2 0x318c24285850f39 0x5c262845b0a26 0x144e22786a10fce)) (q (w 0x8ac333857310a1 0x16161f483fb0eb6 0x14fc42881bb18e1 0x162c333821307ba) (w 0x113c33b822b00f2 0x181e22e8909131a 0x181c3ad80d71809 0x144c1f485851072))) (q (q (w 0x213c1a5857f00ea 0x35e00687e7074a 0x215c4978c7b0f5d 0x5c06b88590d5a) (w 0x17e206bc7e70ffe 0x24ba1a5c79d055e 0x187436643a584fe 0xaa43f380170a27)) (q (w 0x16162ba80d781ae 0x16d43008325117d 0x161442885410bea 0x1c344a882a9001a) (w 0x121442c838d0e66 0x1ffc157877d12a2 0x20e427c8c888bf3 0x1d6c303c57b0bee)))) (q (q (q (w 0x1c3415480d7074a 0x1df41c685f9090a 0x17e64a887ff055e 0x342fc8d1f0215) (w 0xe944c345f98ffe 0x1df43ad867f83ee 0xccc19a82af0462 0x15fc3ff801705ee)) (q (w 0x3439986970a42 0x1ae60b5895e8d0b 0x1df41578a5903e5 0x35c03a87ff002e) (w 0x15fc0fb898683e7 0x1ccc34b852103e6 0x318c3ce41f390b2 0x279c4a8830d07d2))) (q (q (w 0x1d6c1188337066a 0x3400b885903e6 0x181a0f9c70d0d2e 0x2544157877d090a) (w 0x5c11883370552 0x1c3434b80d70ffe 0x19fc3be41f7801a 0x181e2bf87ff055e)) (q (w 0x745e28bdf00e1 0x50410e80c101ee 0x17e40b780d70116 0x181c00f83a5043e) (w 0x1a140f981f70eb6 0x1ccc290800d002e 0x1ba200ec00d01a6 0x1614428407185ee))))) (q (q (q (q (w 0x27d4306401d803a 0x7467b40d78626 0x7de0cf850883e7 0x28c2284c2951a19) (w 0xd2a2c2cce50fe2 0x5c19a8337061a 0x1024429434b8ffe 0x1a43be45f9803a)) (q (w 0x7c21282af0f3a 0x181e10f87ff002e 0x2154428839919e5 0x5ac1018a968733) (w 0x14fc29581bb14b6 0x213c42884c900ea 0x117437e88550ad6 0x19fe00e88530ad2))) (q (q (w 0x1a6403c834b0eb5 0x216433f8593043e 0xe6427c856d1072 0x1ffc3f3856b109e) (w 0x214c2b480d30d2e 0x152a1a5c1f3003a 0x1e40dd875b01ae 0x87c2c786990422)) (q (w 0x213c0bb856d1072 0x129442540d78ad6 0x164c29f8529072e 0x20e403a834b01ae) (w 0x215442884c90ada 0x15ac427839909f2 0x113c33b87ff0fce 0x214c2b4845d0dfa)))) (q (q (q (w 0x85206bc1f3003a 0x17e43ad8079044e 0x5dc227867701ae 0x15ac2b6884f1072) (w 0x1f9c00e88530ffe 0xc4206bc00d03e6 0x25443924311872e 0x254428c8c968697)) (q (w 0x35c00e88530552 0x152e2f682968733 0x1d43ff889f0486 0x189c1cc8475001a) (w 0x2fcc4278ca902ee 0x7cc3f3856b0ad2 0x7442987ff002e 0xe66006807501ae))) (q (q (w 0xbbc2d980c718f1 0x163e1ce859288eb 0x179410f875b09f2 0x1a5c393833705a2) (w 0x11d41218297127a 0x15ac5f9884f02ee 0x173c3f3885712a2 0x2c7c2b78bf70b6a)) (q (w 0x5c1cc83170abe 0x35c00e88530ffe 0x10aa1ccc00d00ea 0x32621d849b0192) (w 0x3400b85190695 0x29621a5c01d10a6 0x21640068017120e 0x6860d0879d0877)))))))) (q (q (q (q (q (q (w 0x2544157863f0be9 0xd2c0d082a908eb 0xbdc03a83990ffe 0xd2e23a87fe8343) (w 0x11d606987330c05 0xe6442c85ed801a 0x6860d085b505ee 0x4643ce83990875)) (q (w 0x10ee0d0807505de 0x1ffc21d82430879 0x345221dc951001a 0xaa41a5443d803a) (w 0x1ffc2d78243052e 0xc9423a434b81ae 0xc34034879c88eb 0xabc3be8475066a))) (q (q (w 0x216400687ff002e 0x2b143ce40698732 0x1a414b8a590486 0x1a5c343834b0b6a) (w 0x10f426980d3089e 0x343ff801702ee 0x68403a839910b2 0x10ec4bb88530a1e)) (q (w 0x744298671003a 0x2164006860680d3 0x191c42b41a18732 0x113c34388e7052e) (w 0x1ffc0bb8069001a 0x34227434b8486 0x16bc2da85aa8877 0x10242c98bf30a7e)))) (q (q (q (w 0x6841a58859001a 0x214c06b839900d2 0x191c31e41a1803a 0x1d6c00b8bf3185a) (w 0x3406b834b0342 0x1a400e88530732 0xa3444f40698ffe 0x97c0b5856917e6)) (q (w 0x7442980690343 0x1a6104807501ae 0x214c034856b109d 0x7cc3f3401d803a) (w 0xe5c1de401d803a 0x20043fe8807082e 0x1d62e1860480d3 0x85410b8d451759))) (q (q (w 0x18644e0880481af 0x1bcc38a41f3901a 0xfbc1f586aa851b 0x43c17e869a8697) (w 0x10f633681f28733 0x11d600682310dcd 0x51c287c2fd0dd1 0xd543a284528b87)) (q (w 0x181e118837e8bf3 0x1d2313c00d0215 0x16dc2d5407585fe 0x18fe238813c8b57) (w 0x274a323c21f003d 0x42c2fc89e908b6 0x14ba33fc3550992 0xac441146758cea))))) (q (q (q (q (w 0x1b06006801e8d0b 0x8f60b181610479 0x1bfe48781df1619 0x714396c00d0ce9) (w 0x1cfe00685488e77 0x5fc0cb819901fd 0xd04294882e81ff 0x10341de417f867a)) (q (w 0x1d06006868a8333 0x240958aab075d 0xc6618c8cda8257 0x940d3829f0319) (w 0x6360ef89c8804b 0x1daa0d3c4fb0481 0x90610f82270166 0x14741a483870bb5))) (q (q (w 0x15e412d82650b82 0x113a2edc2a10ade 0x1a3441c475196fe 0x20ec4228841107e) (w 0x1f4600685f88f83 0xdea3f0c22913cd 0x1444497437b86aa 0xf1a3ffcbe10fe3)) (q (w 0x3bc6ac43bf877e 0x15742008592878f 0xe2408289f1007a 0x19442f403d8372) (w 0x1943d241b990c6 0xc5403780d880cb 0xf1c09280e104c6 0x9942e085190f92)))) (q (q (q (w 0x1fa2037c25b0542 0x1f9c3f787ed097a 0x17e43ad44018fe6 0x25f41ca48998ec2) (w 0x89c212489b8bf2 0x226c42c879d002e 0x251c38e87c11132 0x128c2b684010216)) (q (w 0x116c006834d1426 0x494121806f08f6 0x15a4079856f0a2e 0x96c2c285c1078e) (w 0x17d2037c2650542 0x1be150806f0ba2 0xc6617883190c11 0x1f022c2c0791131))) (q (q (w 0x19dc10985850ada 0x1004085844f0e3a 0xb940ef856b00be 0x87c11c83190376) (w 0x342f9845b007a 0x9240b385190d06 0x15bc079812500de 0xa9415082650486)) (q (w 0xf1a01ec3c70006 0x1d1429e405f92ae 0xb963618c8880df 0x217441f8761168a) (w 0x13243b1431990f2 0x26344628c8909ca 0x100638883550d92 0x100441d84bd1081)))))) (q (q (q (q (w 0x1d9c17287368803 0xc64200884510c6 0x168420b81b885cb 0x1006388883a8373) (w 0x28c5f0865d0af9 0x264c59f40a3824a 0x322422d870d0bea 0x20fc3b0897d0632)) (q (w 0x176a18cc87710f2 0x76c10e81b10492 0x18e20d8c3c7054a 0x3cc02f80a30bd6) (w 0xa8415283c7007a 0x116c17244bd84ca 0x28c27c84bd0bea 0x49450982a501e6))) (q (q (w 0xa8401e805f078e 0x210a172c24304ca 0x34172887f0cfe 0x3cc05184f90632) (w 0xf1c0928a13054a 0x994150803d00be 0x1adc38a42e58486 0x221c3b38c5d1912)) (q (w 0xb94440884510c6 0x13e40928a130632 0xf4079805f0146 0x99415082a5078e) (w 0x123444342e58486 0x15643a5431980d6 0x1abc0698d8f0e1a 0xfc4310448d801a)))) (q (q (w 0x12343a987ef0fee 0x276c373448d912e 0x15660068d81097b 0x1dec3ac81490d5d) (w 0xbdc2ac848d0fca 0x1f240ea8c6b05e2 0xb941b385790492 0x49450984d70006)) (w 0x38402f80a309f2 0xa941e3803d01e6 0xb96132825b0542 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(5,98967590600843),(6,129),(7,657604719695413264),(11,14362001441),(12,15975195640698048151559),(13,114910240563337),(14,14362787926),(15,70372502667296),(16,4722911480553876881456),(18,833264349032538255),(22,85772108693537),(23,133605361377489),(27,8855473083357954695207),(29,75264635318065312367788238),(30,1121528810917257395),(31,14429536280),(46,936862535235362958),(47,113812004331699),(48,75264635367604908268863694),(49,837755302798901281),(50,916146356987535491015058538524),(51,126034501551875319079870481),(52,7018293144695921571928420030791706),(53,16241279009),(55,5906292806),(56,12683968544),(58,70377133670459),(59,673463562802440916150167601159),(65,6494042137350181625995),(66,7674777866107433869448),(68,6494042137350181625991),(81,338961451468484934255056580837987463774347),(83,827014676889547573699134742542),(95,65289816507438526236926088),(99,133605830647955),(100,14363025563),(102,1099011914909573335),(103,1094495120471548039),(104,1859759),(105,3383424),(107,747788327911460538984306098190),(108,56826155056903920744022156),(109,136904768422005),(118,133605294268622),(122,70374851756058),(126,1035947225669755014),(127,5963721700726446187940274726182918),(133,3440768),(134,42041886293353041494925658299154677960),(136,9335174031206992150696),(137,16980312209),(142,6604632500109654581330),(143,38690238422652146770370592),(149,8634062628076712738963),(150,1425454),(153,1094478076094898315),(156,1053937981860438170),(157,66524144861216),(158,1035946675981107400),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,1427402879245769241826668788674593764768342050),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(182,194621209362531),(189,9298276038911934242894),(190,10846928735012546469894),(191,199027308986435),(192,8929061902373466005673),(196,828762948495360138),(198,129205234262155),(199,1035923583082487942),(200,55012618834602977764950150),(204,1558361475654434842),(205,7708172398800220013494626989596701),(208,1094507213153018030),(211,36574175471412439178207279),(212,126455515504777),(214,55919534564749182701256838),(216,75264229296022762422657166),(217,76473745654669070699200688),(218,136905573990569),(219,128103306305670),(220,7505090787060335931266263843266610),(229,10994520702001000833034),(230,10994736874783114616842),(231,1058466323049865370),(236,16174522521),(238,842269349062525062),(240,1053937981860438154),(241,1053944579064422543),(249,931005871429744064899861381174),(251,2271889873848535090615370587144226),(268,133056410869917),(274,13577348635934796931113),(283,1139547611097399374),(285,833263249520951440),(286,8855234388181939994758),(287,1540287703248683087),(288,76170001111835024124420143),(292,1139513522344231051),(299,1661898635270881328),(300,2312442300355490579888528234397714),(302,1139544311555612853),(309,576522881690370096),(310,1089971177462849682),(311,599232499111769452597506064552),(312,1540279456911474758),(313,4722848400468722704410),(319,13490135185),(326,38689574294820702671994959),(328,190221619118106),(337,190221619183642),(355,9187577554574280925337),(359,981868287690743863),(360,11806492698715896414225),(361,1116993322700849286),(364,13892796561),(370,75264266329124697581969495),(373,846779546565165203),(384,11585118260682304167978),(391,2515266397298923014271456770277404),(392,4722852930459380867114),(396,1090003062896869436),(397,9335174031210683146397),(399,96723215973969597569564704),(400,4722884455657577693222),(406,96718788498665282604367901),(407,6125867125761287662362824324538382),(412,4612194984014521802769),(417,190221619183690),(418,14942313105852063088706),(421,123314603015258981840576578),(425,188022394642502),(430,188022327492678),(434,1040450275608510671),(436,1558308699096408090),(437,10537255051),(438,38552277366824368913276034599458373776),(445,12618090917005437362255),(446,1094502817254269082),(447,68723436552224),(448,1135044011537080521),(453,12282052632),(454,413),(458,188022394642514),(460,576510784042254365),(462,132505379938449),(463,11142189231282564972561),(464,1121516718302814411),(465,73450766923757856256327884),(466,16979796113),(469,1558330690402738255),(470,73148720008353628869181578),(471,8634062630277010899082),(477,1116992773615460380),(478,1558295504352788506),(479,1090000316467355818),(480,44131105699797614385815567),(483,102816619585674),(487,7890714017833736402659123216531471),(488,11806461172968749006865),(489,16711393425),(491,11585037196439035723823),(492,1504246261309063238),(493,9298001285247925452954),(494,1504246261309063182),(495,1504246261309030414),(496,1504245711217672206),(497,109412398870107956041179215),(498,1053928084913078305),(505,22952984643),(506,8855274888140710928435),(508,2842752),(510,16174973137),(512,846820508149536170097108516951),(513,981870490875019297),(524,14564294809),(526,8486322008206566809616),(527,132505648423112),(529,16980517080),(530,68722698223645),(532,927825094242844729),(539,563016481593032760),(541,432),(542,931005871429744086342016106550),(544,9187577560622870315190),(547,576527280542253112),(548,4612194984015260409915),(549,16175030481),(550,4612231017761558331496),(551,3539072),(552,3408000),(553,3506304),(558,3473536),(564,4612194984014454693905),(565,9335174031210683580598),(566,119311441690777),(569,1445790179151290428),(570,62126433763345),(571,416),(574,16711885004),(575,136903761952921),(579,347),(581,1135020366264647741),(584,12322888955985366491143),(585,68723436568618),(586,563012083009781840),(587,576524531696156754),(590,14429872266),(603,371),(604,307042983687456028022492430370),(606,8855220860889174868000),(607,102816619511955),(608,309519165923762285324668370958),(609,1925166),(613,194620672491619),(614,194621209395299),(615,1441220604195176496),(617,15705358563),(618,1135020364452995150),(619,16242262243),(630,963840694773284912),(631,73450877460084016599351430),(632,1139547609419415733),(634,12618392697762688458806),(640,16980517017),(641,1666466566462398514),(644,59822521210098784730594229708680224808),(645,463901001410535438),(646,13282196226605859799080),(647,32438814507037),(649,62126165450784),(650,544999334170386520),(655,74962293209714411527602344),(657,1085495067505197165),(662,13577348635934461648913),(664,12322888959833724805134),(667,124806113878154),(669,8670992143371883397274),(670,428),(675,108202661326189092844003375),(676,4722848401019082522671),(677,576491542320398374),(680,8634058074443668545626),(681,827014676003959742973000204302),(682,2515288693821595256373964144181282),(683,13429788193594314162220),(684,8855220865288295546940),(688,1085495067303846033),(689,9335151511563211866284),(690,896375582583990803756034416682),(691,138554573168812),(707,14161682639),(711,8892393620597640659089),(715,2332724719933924086383570313297926),(718,13651113095330339184727),(722,3758546994),(724,264946674421302480245042307086),(725,576529479901274220),(732,549957784193497929607120731413282958934050),(736,9298280542513306992820),(737,32438814482449),(738,7627107077052457967525339045756980),(739,921139219441970303187357696050),(742,563013732679901244),(746,63225878478903),(747,8965694149300729634845),(752,63145794043468081231188187460934246448),(758,8389558332),(764,576517383058546767),(766,68727597850684),(771,563012079787966481),(773,4722830383870988599310),(775,576493741612089370),(776,4612194984014454849553),(781,235851083300934),(783,14351864145614343323654),(785,14499438098204019736582),(786,14315123789751604543522),(787,420),(788,589390329183402363656569190938310137233422),(789,15089733908562725388294),(790,15089887040847405711394),(791,63779392733266),(792,28455182449),(793,11806492730052850417711),(794,3547451),(795,563012083009732650),(798,576491541783379985),(799,1121522765482541256),(801,3481873),(802,3514641),(803,97315369451552),(804,139104932929737),(805,3514649),(806,37783101309053013278031898),(807,3547421),(808,3318049),(809,9187523502580377649304),(810,14794739135668052885538),(811,3187043),(812,3186983),(813,3186987),(814,11745312907),(815,3219821),(816,819738704729284624),(817,52174511276858908223245567086349860904),(818,7708172342585058639871938595741722),(819,563012083009585200),(821,163425616307353245215308726278),(822,136351656902713),(823,16711811276),(824,1974318),(825,563012079788089376),(826,576519582752784426),(827,3547439),(828,282280554095039643588122443794),(829,14315123807345938333762),(830,255041945181199821217651351566),(832,9187577558973267247304),(833,1121528812863414441),(834,1116994966062047287),(835,3547447),(836,98967590625448),(837,576487143736950822),(838,111829881547431942942285874),(839,16980320471),(840,1711436585998639164),(841,76473745663672971553325268),(842,1035908187906162790),(844,4722830383871055749134),(845,576493741612023834),(847,136903426433181),(848,3547457),(849,14647165200672710262850),(850,2028448957264014187361744988487686),(851,981863889644036125),(852,2150183021712667094620374800023562),(853,15052993570294320398402),(854,544997681010171936),(855,62126433886240),(856,1089951383434608754),(857,626472924366146514227314466984),(858,1080944184179867760),(860,9335174029561348718773),(861,343),(862,4722848418062922276878),(863,3514703),(864,3758489632),(867,4722884429816101527578),(869,3514711),(870,576522878468874272),(871,13356005721448725102666),(872,3416411),(873,576524531696025650),(874,4722888963654446407730),(875,3514715),(876,4722911480553876947000),(877,702641815480746012),(878,1116972981198831736),(879,1053922586415644778),(880,1777873),(881,13429788193594314154028),(883,70372771102752),(884,4026925088),(885,9298276039463033012434),(886,63144820480378256494269469948987801634),(889,2744448),(890,122408203798455938494070850),(892,576529479565713515),(893,3416427),(894,3481963),(895,73148682898672904771354763),(897,1085466478256726161),(899,4722875446807444709393),(901,120409141239978),(904,103371644061172647422779471),(905,5030631862443092946351995080081464),(908,10884029392041627942946),(909,1117021357562339383),(910,3449203),(911,3039575),(914,70372771168288),(916,9150404799263593168928),(917,1053921485226065969),(918,58830449360938),(919,576527279736946744),(920,16980582617),(922,9335151511563211866289),(923,103372086837123639960862807),(924,16980582641),(925,481939041164943407),(926,1121530461929537689),(927,481918149437308975),(928,26391433527334),(929,1058466323049701515),(931,38689869442725882091987023),(932,16309305557),(936,576487143736950798),(952,684627416971264024),(968,9003105606937009922230),(969,16712081627),(983,16980582608),(984,111230030769542853118722102),(986,819735405792378934),(988,837749804301860922),(990,927821796849270862),(992,7505090787060779112545627602010162),(994,981864992377716826),(998,2312442300053332916468614301057042),(1000,56630755123279),(1002,11806492700365767835677),(1004,9003105606939157643476),(1006,1135006073687965820),(1008,13577366650333239574575),(1013,1072111691360831840131811246127),(1016,139104932929767),(1018,15705333967),(1023,9335174030660659101862),(1034,9150548933144977547322),(1049,1117025758763434041),(1050,139104933011697),(1097,1094495120471548102),(1098,13429788191944845393964),(1099,95667176218673),(1102,9298280542513911234761),(1103,8633923006042299809964),(1104,2941249),(1105,4103511361042210280158765329497078970909524002),(1106,968376734692081697),(1107,12617998483),(1108,136905573474361),(1109,3449209),(1110,1089970077414260850),(1111,1139543761061814473),(1112,1711436585461702685),(1113,3383599),(1114,13872496542763753201752),(1116,1892398),(1118,96723363818156855646355488),(1119,911199132516133065542171721776),(1120,539769061058762446553242501160),(1121,1135040157474242621),(1122,3481959),(1123,411078048925822023393198867443441444667426),(1124,297137347494716231541116469282),(1125,1116992772810154000),(1126,12359895052267089952816),(1127,1089951383904444530),(1129,11142297321521979711530),(1130,103366642720795),(1131,309519165923712734181814820878),(1132,1094478076094898346),(1133,1441214006924009504),(1134,133051175747698),(1135,1116978477548412987),(1136,1080949679992578107),(1137,11142315338119512449038),(1138,1094477525801844870),(1139,1396182408629731366),(1140,963870386017157263),(1141,109412029908202684592807978),(1142,792356585258722914493660520480),(1143,109962371203209),(1144,122407096840672632358789126),(1145,139104596893867),(1146,1135039057962598461),(1147,136904768422041),(1148,1139547611231568050),(1149,13960290457),(1150,16175005903),(1151,10268360758),(1152,13892968602),(1153,963850593868234838),(1156,3481935),(1157,1121530463204606105),(1158,16175005897),(1159,129205167079563),(1160,3449143),(1161,3121473),(1162,12550643773),(1163,309521583996802971465259900962),(1164,3416379),(1165,576523980329639962),(1166,5030634340138847922045896944132233),(1167,1134987379708313724),(1168,837755852756664378),(1169,70372771168304),(1170,16980312271),(1171,14698553551),(1172,12765664862997775466522),(1173,16980279496),(1174,16980238489),(1175,2072776),(1176,3481903),(1181,1360182748199043086),(1187,3449175),(1188,9187564044322335940742),(1190,9150233609146070204432),(1191,221199),(1193,3416445),(1194,14698537099),(1195,13893066891),(1196,819739253143093302),(1198,1139547611231617208),(1200,102814740168794),(1201,1139547611231699122),(1203,3383631),(1207,1139547611097399480),(1209,941352386000977974),(1210,1139547611231748312),(1213,8486484121853924925523),(1214,8929260079443331440723),(1215,138548934582331),(1217,1035930179346415677),(1218,1089973374874959933),(1220,1135035759427665981),(1221,13208413754460270542886),(1222,3481969),(1223,120409074057386),(1226,136351858475181),(1228,8486484158686758821927),(1230,14228791503),(1232,2028404386284037923462673126735878),(1233,136903694680217),(1234,2170465435547780508135207559380998),(1235,3416435),(1236,11142315338119445266446),(1239,1053962168162705475),(1240,136349642858551),(1241,9150639005139001606187),(1243,136904768684089),(1244,13208332681418425950255),(1246,136904768684149),(1247,11806492734450561318944),(1249,13651108582383788974135),(1250,176475374805042),(1253,11585073225236054728730),(1255,9335169527061702738093),(1260,7674638260566769148044),(1261,131953073455153),(1262,131951059410991),(1264,1711436585461702716),(1265,9335169527061367193780),(1266,1094495120404332698),(1267,13577366650333239574576),(1268,3449191),(1270,14564286664),(1273,14564384972),(1274,134702725243050),(1276,136351858401432),(1277,1090000867967975594),(1279,1794248),(1280,113643749955257344492765209),(1281,930969599781064652067789275161),(1283,136903694032953),(1284,8043708243427744768027),(1288,8486484144393913065499),(1289,10335953035),(1293,1769677),(1294,136353804820632),(1295,128657491845258),(1298,1094477526070542490),(1303,99517547561103),(1310,36574175471422334782791712),(1311,11806492736649853075488),(1312,623997044361407779714067169424),(1315,13577380161132188794897),(1316,133605831172309),(1317,120410617782426),(1318,1094498968359362743),(1321,576519582283087951),(1322,1441220604195110944),(1324,1441220603993653277),(1326,120409141239986),(1327,13208413754460270772294),(1331,73450287285873046319087750),(1332,1099011914909311159),(1333,12550643854),(1334,14698127502),(1343,1094498968963309715),(1345,792357796324418884868403224608),(1349,8486331036855090659496),(1350,75264487744112722557165768),(1351,4103501831972760588003893858323376422833782818),(1353,1094498968694874259),(1354,9334894775043940892811),(1355,8929070911221921120426),(1356,37783396502000237560561704),(1359,9187577558973266985127),(1361,8892393620597372199057),(1362,1745104),(1364,8633918497494601515146),(1366,14631510227),(1369,11806425144171730042905),(1371,8486331036855090684078),(1372,13577366650333038239821),(1374,247605539200129040543652315146),(1379,15089999657227509891106),(1380,1089990971021205705),(1381,16711901329),(1383,16617114724944771795730637837180223498),(1384,810742502202146832),(1390,1053937981860438159),(1391,16711786649),(1392,1121528264047370440),(1393,16617195862012337906097615151594356742),(1394,2028466291749552967052931537059858),(1397,114857140314786375599095865),(1399,1121529911972421813),(1400,38689795660247137419395104),(1401,103366642786331),(1403,113652604392412726822567977),(1404,14020102025498824941675),(1405,8929206035155875692742),(1407,222108463186019),(1409,13318999609771288756258),(1410,8523368657785053659340),(1411,14020088512500852465771),(1412,76473192009122789901680778),(1413,1089975025887764626),(1415,8929066404872709161106),(1418,1058449279075721355),(1419,1139547609621012695),(1420,11806479223655571611689),(1422,8929264583050610270409),(1425,16711901401),(1429,9335174027910873489609),(1431,15089945614031377539106),(1433,487304290122605574901487157182466651111458),(1434,2150183023526277184971203076702218),(1436,13624287371),(1437,1094477525197996179),(1438,13208332681419164295238),(1440,1121523315305160857),(1441,626472622208523650349258932396),(1442,1540294300586934359),(1444,1139547609419653304),(1445,819741454247182390),(1446,626468388938756412872705859722),(1448,1058448728716075162),(1450,112712156160054),(1451,14020102025498287628317),(1452,2535600816102142132265419658395682),(1454,76171514204273412018995400),(1455,1441220608355901472),(1456,14315123789751940145186),(1457,1638557),(1458,11806492700365566509081),(1459,120410617757883),(1460,102816485294234),(1462,981904030141407378),(1463,282280555164959807612756787240),(1464,842273196279382070),(1465,1094478076094660755),(1467,1121529913046163637),(1468,103366643761299),(1469,94905289007702009469853725),(1470,12617998490),(1471,1950085030084952078),(1474,12013617286),(1475,8966135548799832473746),(1476,114852675792886373519163437),(1479,788223404419432497),(1481,1094498968963571890),(1482,1094498968963571893),(1483,73450582456316567458594962),(1484,8929066404873044705419),(1489,118207701663768),(1490,14698004619),(1492,1360149213027319846),(1493,2089335797133173826439968242941962),(1494,8855274904080005603375),(1497,11437499272096421175334),(1498,16711803037),(1502,11806479189566281744401),(1503,12282052694),(1504,8929210537655118545042),(1505,626468388938715869480406302854),(1506,117659959230603),(1507,1040432681274458250),(1508,1612413468081176614),(1511,14497210525),(1512,16711884957),(1513,76473487157030168680571050),(1514,14563909785),(1515,16980582607),(1516,119861130453138),(1521,16980074653),(1522,73148092724462484246880395),(1523,12322906976431257542726),(1525,96217066496016),(1527,12617998475),(1528,1121529912375025817),(1529,1974499),(1530,1135026967362044060),(1531,1139547611231781052),(1532,8486321992267675230262),(1533,8486321976872633163830),(1534,1704025),(1535,128657558978707),(1536,138553096478876),(1537,788223404620783751),(1538,14228791441),(1539,63140865388220204789723465664258441250),(1540,13577348635934797389872),(1541,13577348635934797389871),(1542,9187564045973885362352),(1543,1139547610761617589),(1544,1558304301049831450),(1545,136903761993873),(1547,9150548930945954291766),(1548,74959009283906837427200087),(1549,1080981022584717456),(1550,14698274955),(1551,9298212923638247186507),(1553,8597218685024632193230),(1555,65288783417697960520188038),(1556,16174882969),(1557,12282323082),(1558,9298276039463032750258),(1559,846779546028163206),(1560,14430109900),(1561,14698619095),(1563,10268786742),(1564,563013728854081565),(1566,13208386729564038815782),(1567,108202698242195238399959087),(1568,981899631557959818),(1569,9298194954321929101383),(1570,73148092607368896418365574),(1571,9298276032309361516649),(1573,114358941212808),(1574,828762946549137542),(1576,14020088512500852023325),(1577,9150675058121249792105),(1578,13355924648408021327914),(1579,14564384925),(1580,124806650757288),(1581,842273747646120104),(1582,8929151952371149840465),(1584,247606446115881703097323814922),(1585,16711811229),(1587,113643749955257346237980728),(1588,16175005841),(1590,13208332681419566997542),(1591,6899906541816393212043),(1593,1094477526137757831),(1595,12618117945200271351833),(1597,136903225057464),(1602,1396179110363332663),(1603,8855491110951476633678),(1604,1657386792259280913),(1605,16711868624),(1606,810742502202212376),(1609,8486430115490425069607),(1610,136901546647657),(1612,8486484121854260568154),(1613,8929151952371149299727),(1614,8633913996085943459883),(1615,1117005969499996217),(1616,9150620988537844391975),(1619,810742502202245148),(1622,11806492730052850343968),(1623,1396148323769171987),(1625,4125806661722910743014263376384913609589063714),(1626,16711614617),(1628,96723363782084074471358512),(1640,12617998493),(1641,6863017558368784269427),(1643,102816082534545),(1644,111829881506892948957519927),(1646,11745312913),(1647,1914089222441812010),(1648,10537279627),(1653,14497210513),(1654,14027038865),(1655,14496800913),(1656,10537345169),(1657,108203104088588605979025455),(1658,599233709255209296722970951818),(1660,8966135553199758000274),(1662,7626800101776549144912080545464376),(1663,9150639005135377129515),(1664,14497251473),(1665,13872496542763753201720),(1667,11843327642267988451354),(1669,8966099522201434030248),(1671,11142099159290017587238),(1672,11806479219253901197359),(1673,950361788171845811),(1675,747786513489713412628992614414),(1677,1139525066746372238),(1678,8855491099955487432747),(1680,8855364976073895190575),(1681,8855473044873370263623),(1683,8043708236831480209423),(1684,747788327321254800621033611302),(1685,9298240005716868702286),(1686,940910601039015841513018605628),(1687,9298212957725321977899),(1690,13892821131),(1691,14698029195),(1692,53198934853679317580349574),(1694,9150512881256066572303),(1697,8929210537654111821963),(1699,127005942538378),(1700,1117010369292337304),(1701,74962256217145972794523792),(1702,8486484108109022879815),(1704,12323366350190788861966),(1705,111225787635561995961163824),(1706,100949475365900790123339790),(1707,6774938895399978805198602399047727),(1708,842273747645841542),(1709,8855121769051915493463),(1710,8486466127797655748697),(1711,8966153568148090634440),(1712,36574175471422334178689049),(1713,39881505204134218898388170430679998496),(1715,102814740168732),(1716,1080966725309087856),(1717,824243953288314904),(1718,842257802512646278),(1719,1116995522328051832),(1720,9150292205975515480184),(1723,2072781),(1725,14698381499),(1727,94909974701381909530165295),(1728,1080947483117223969),(1734,7600743172038122463310),(1735,85771570913305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc03c81b10fcd 0xfc4386896707ba 0x212c3ad83971912 0xb9442888531072) (w 0x17c50980a309f2 0xf415282a104ca 0x17e1e3812501e6 0x269c2c68c950b41)) (q (w 0xd7436486c5131a 0xfc42b887ed06aa 0x105c00688970ea6 0x1fa42b98a130fca) (w 0x28e09287f30fce 0x13e41f487af0b81 0x27ec29f85890b16 0x34c386814100b2))) (q (q (w 0x340ef81250452 0x284c2ac40a38146 0x63417b81250146 0x994121805f0aea) (w 0x3cc01e82a104b6 0x50201ec3c701c2 0x3cc092803d17ca 0xf61e3826304ca)) (q (w 0x2d2202fc1d5040d 0xc343a640a388f6 0x81e455810a8363 0x1ff2131c3f107bd) (w 0xddc46442e58d3e 0xdde16288f686cf 0x3f21e3c1250cb9 0x135442140fd88ae)))) (q (q (q (w 0x1236006892288af 0x135625f81fb114d 0xbdc2acc00d0e49 0x135429b8a4c8b0b) (w 0x12fe00484bf018a 0x55c51280570281 0x4a453344d5944a 0x3bc07984d5024a)) (q (w 0x7a26ac4bf04ca 0x1b344434537828a 0x17460b58bd28b43 0x1d8a2edc03d054d) (w 0x8a4113887f0b1e 0x61416185da8b1f 0x18261148d1c830b 0x682310c5c90b59))) (q (q (w 0x35ac1c541a18ade 0x19fe30b8a3e8c73 0xcb234fc61d1959 0x184c501432d8c3a) (w 0x1b0e0048b4c8d6f 0x1aa208fc615023d 0x136c0fb46a9829e 0x115e22b8d2c83ef)) (q (w 0x2bc230ac6150df1 0x1864010461d8c3a 0x1b160928c448043 0x163a364c0090dfd) (w 0x17ac086458f843e 0xdb6070836c821b 0x15dc01480fd19d5 0x1be61fd808d07ce))))) (q (q (q (q (w 0x3f237fc00d0669 0x186436c40fd8052 0x16ae30985aa8db3 0x1aca03ac61700e9) (w 0x17240864617857e 0x24c0c1821c821b 0x1ace2bd812c8307 0xc4c62c471591b6)) (q (w 0x136c2734745862e 0xc0e1818b888ea7 0x29c1ef8d4d1095 0x14602880d8814f) (w 0x1d744308d5510b9 0x5bc2ed40d99096 0x1f9603c87648f93 0x25f23f6c6f31aa9))) (q (q (w 0x6e636989a70372 0x208a3f7c2af0e49 0x111a3fbc777057a 0x307c43348998566) (w 0x1a1634287f89137 0x22de40482b11111 0x1e0c3ba81770a95 0x22ee158867e8a97)) (q (w 0x25fc3cb830d1049 0x23461aa82709193 0x300437c89ed19d5 0x2416691884291ef) (w 0x2032483c47d0bed 0x24ce40488051812 0xb7402581e70d51 0x111408346a985be)))) (q (q (q (w 0x24d613f89fe888b 0x24de2598ced1861 0x4f249cc6bb1689 0x14c249ec47111fa) (w 0x7ca466c4fb119a 0x8ac33e41f3982e 0x164428e467d80f2 0x26fc441451d8706)) (q (w 0x345294591900e 0x1fc428e84c4927f 0xbc440e451d82ce 0x246a4a0c109021e) (w 0x3422e4943801a 0x143a4a5c8c5128b 0x12d43d4806b043e 0x25460ff820117ee))) (q (q (w 0x1e224adc293152d 0x256c40583770a6e 0x5ac2fb82a9001a 0x7e410f89511042) (w 0x7fc1008bf70f52 0x248a4a8c51d096a 0x147410f85f70552 0x1b4a491c00d05fa)) (q (w 0x1e7c3ca841704a2 0x16d425284b51246 0x248e006851d0be2 0x1db40898d8f003d) (w 0xddc00684b5043e 0x147449185f70552 0x257e087891a92b7 0x257c29bc5370efd)))))) (q (q (q (q (q (w 0xddc2fb82a912b6 0x147410f800d1246 0x14da491c4a512a2 0x341bb84a5043e) (w 0x14de28e85f70552 0xe3c1cb89fb1281 0x207a151c2a30686 0x8dc40980630e2a)) (q (w 0x1b4408482a305e2 0x113c22880f50d42 0x14dc20b800d17ee 0x7fc10084b503f2) (w 0x14742fb82a906ee 0xbb420b811c846f 0x8dc3cb879f05e2 0x16d425284b503f2))) (q (q (w 0x4760ff851d0be2 0x174211bc5d10f2d 0x7fc1008bf703f2 0x1d5c0a3801e8547) (w 0x8dc151821f0226 0x7e425a820117ee 0x26dc006811d03fe 0x4764a889230a3a)) (q (w 0x17dc154800d09d9 0x47628e821f023a 0x44c47d836d0ca5 0x24bc1bc836106be) (w 0x2fdc28e811d15f6 0x12b40ff820102ce 0xe5c1ee411d894a 0xd542648a5e83f3)))) (q (q (q (w 0xa8e2e481b4846f 0x21021afc2fd0f35 0x89c2e14361838a 0x13b60e2869a86db) (w 0x1d9a088c2a30221 0x211228ec8871912 0x14de41c883b0daa 0x34199869f116d)) (q (w 0x1eac28a87a28ca7 0x95c2c546d18f4e 0x1b561f88a4684af 0x218443f868d10ed) (w 0x1a5238ac853110e 0x1f1448186b10d1a 0x59c12480ef0dbe 0x15dc252810b0e3a))) (q (q (w 0x2de41768243001a 0x248e07981fd062e 0x248c4f1847d1249 0x15cc258831702d6) (w 0x75c0c683ac9247 0x129418b84b10ab6 0x11f408e805e875b 0x17e18b84b100a6)) (q (w 0x15f40e8803d05d9 0xeb418b816b13c6 0x4fc10e49419246 0xbc4176857d054a) (w 0x212c11b885c92a3 0x2542425c86510be 0xc5c4a0820103fa 0x2c724a0c923075a))))) (q (q (q (q (w 0x16d429b495193e6 0xbc417788f30486 0x254441c891b0212 0x12c441d8845125e) (w 0x1b4a29bc4a5062e 0x256e20b891b15e6 0x257e2da800d062e 0x5c42986cd0fcd)) (q (w 0x14442fb82a912be 0x12c40b585d908fa 0x344a08579095a 0xfe460847e7925e) (w 0x42448d800d10a2 0xc5c3f388f305e2 0x248c1d689410a6e 0x235460843f9801a))) (q (q (w 0x7c36b8931118e 0x8a429e830708ba 0x1ea43f988810632 0x1ac43787d3110e) (w 0xc5c14981e507f2 0x14dc2bc84e1096a 0x3449183ad1282 0xd8c3ff89e287f3)) (q (w 0x1b0c5e181fd0316 0x59c0b582f1152a 0x25042bc83ad062e 0x11f4089418b925e) (w 0x7f410989e31a4e 0xc5c258816b0376 0xa7c1b187fe875b 0x144402f85f702b2)))) (q (q (q (w 0x12c40b589e308fa 0x62c4978941062e 0xfa41d289d880bf 0x81436a858b0eba) (w 0x2de402f853f0402 0x263449883ad05da 0x21843f4822908ba 0x129418b816707f2)) (q (w 0x248c4a085370af2 0x2544497405f801a 0x1294258894100be 0x24bc1fe8c0c80bf) (w 0x157c23e811d095a 0xc5c258805f139e 0x31cc07289f880bf 0x12fc0fe815717ee))) (q (q (w 0xc5c02f88d90266 0x1e2c1d2876880bf 0x1f32072c145028e 0xcd40f580b704ee) (w 0x1a8409b81350666 0x279407640b78c9e 0x4de15e876c826b 0x18920c5c5951139)) (q (w 0xaac1568b611a1e 0x70c03d860a83d7 0xed41dc852883fb 0x1a5c14a84ce8403) (w 0x71406985490d16 0x1e442fa427785fe 0x2074264881a853f 0xd8e5fc8806866b))))))) (q (q (q (q (q (q (w 0x1bca1d6c1c511a5 0x27a42a343b5801a 0xf84305810b0a4e 0x1a921fcc3550de6) (w 0x104c62a804b06b2 0xf8410083710836 0x7e452984c91822 0x117437e8909072e)) (q (w 0x25720fcc4530dae 0x2b84602420188fa 0x51c3c1876104fe 0x17c21b8c57f028a) (w 0xdc41c1832d08e6 0x21f4186800d0cde 0x11f425387a3094a 0x21da1b8c9ff0946))) (q (q (w 0x27fc23e8371121a 0x8c53643718946 0x12fe15e86d888e7 0x149e43e830d0f45) (w 0x216c437859d1099 0x114229bc4df09b2 0x354c44041b98372 0x152643c888d111e)) (q (w 0x16763b0868d0ec5 0xe52327c9db003d 0x8c42e146a58d96 0x29340628cf88d87) (w 0x3040e7426584ca 0xf2c20c4791818a 0xbc446447cd898a 0x16f42ff47e785ee)))) (q (q (q (w 0x1a5c1988ac70d56 0x162428280d30e66 0x18022ffc0d30e1a 0x301a3f4c3310b06) (w 0x1b6a3ffc2b70576 0x16e2426c0e901de 0x319c2838b5904ea 0x153c2db86190bca)) (q (w 0x1c742a683450ffe 0x42c2fe85ab0e66 0x1e643c787a101a6 0x141e2db86150c32) (w 0x1e74251846d1609 0x103420984110f3e 0x10c437284cb092e 0x9e42a78b590c5a))) (q (q (w 0x1e3c3d085fd0b56 0x16dc30a86190f32 0x179c2f181a3026e 0x81c2db85150c32) (w 0x16dc30c857f0da2 0xc942c642078f56 0x186428283750bca 0x195c29684ca86eb)) (q (w 0x1d3457b879b0c4a 0x2fd449a83e9133a 0x9d43c787a1098a 0x10cc3b686d3092e) (w 0xdd4283843108ce 0x16ac38687270a9e 0x81c22d80d30bfa 0x16dc2fd86190c2a))))) (q (q (q (q (w 0x1adc3b642078f56 0x45436e4375826e 0x19cc35a4411822e 0xac03b4413923e) (w 0x1d62a080748057 0x1da203bc8231106 0x119e4d9810919ba 0x1b9c0a480dd0f15)) (q (w 0x504049808f0dba 0x8c42b7888888db 0x26cc006846708da 0xb6e41182db0212) (w 0x1ac2225c44b1861 0x326c3a84467824a 0xfa4118866688db 0x125e1e98c630ece))) (q (q (w 0x502265c56f110d 0x30a44ff446788ce 0x16ae19286628a0f 0x7a441087c90421) (w 0x88437387f305f6 0x3422e89310fe6 0x88c15c801e8b73 0x18f6006863c8d6f)) (q (w 0x52431e46d18fe6 0x215429880fe8ea3 0x854079865901f6 0x24c4312802b014a) (w 0x16e4322864b0d7e 0x202c446845308ba 0xabc15c82bd056a 0x211464d86d10552)))) (q (q (q (w 0x3443787d30ae6 0x1d9c0a487f3044e 0x15a4443402b8f12 0x15cc0158c5d01f7) (w 0x1fcc2b485a08057 0x3ea07fc06b001a 0x50409289850d5e 0x3bc1e988cf0d62)) (q (w 0xaf4405888d01d2 0x1fcc01580ff055e 0x2612015c78900d6 0x198c2d5846d07a6) (w 0x18d44378821038a 0x16e400686b7089e 0xaf444682af1016 0xaa43f9802b1102))) (q (q (w 0x119a07dc78900d6 0x1cc0dd82eb01de 0x1b9c10a821105ee 0x34227867700d6) (w 0x3ec2ed816f0fe6 0x2234157880b0552 0x2c207fc789057a 0x15ac0d480e9119e)) (q (w 0x89c44387670812 0x176c07f821f0452 0xaf4405888d01f6 0x1e243f982a9055e) (w 0x17e4075885481f7 0x21e40848141119e 0x13142b5845b1822 0x1b343b388870812)))))) (q (q (q (q (q (w 0x1ac1e680fb05a2 0x114c36b844f0d42 0x3401587f31102 0x1b342b688868057) (w 0x3fe3f9800d00d6 0x8465eb83d311ed 0x1ac41868d350f51 0x3bc5eb80e9111e)) (q (w 0x1d9c11386e70573 0xaf4405888d0422 0xac42280ff055e 0x343c4806b10c6) (w 0x1e4c18c402b8fe6 0xaf4405888d0572 0xac3c480ff055e 0x35ec253898481ff))) (q (q (w 0x3fc07d872505ee 0xae006806b0056 0x223c1868cf10f51 0xb443928767074a) (w 0x34c34b802b0fe6 0xaa07dc06b001a 0x237207dc0fb1066 0xbdc015898517de)) (q (w 0x12d466888bc81ff 0x1a5c37382f701fe 0x3fe035800d01a6 0x89c4438c690ecd) (w 0x12143f980ff0452 0x15d4015c02b01f6 0x3fe1dc855481f7 0x1472108c1170cb9)))) (q (q (q (w 0x1b9c386821f0106 0xbdc0068c5301a6 0x221c422803d054a 0x15ec5cc82f505e2) (w 0xac0ed856f0af2 0x202a041c06b024a 0x237407487890fde 0xac61782f700d6)) (q (w 0x20c35880c1001a 0x21e411f88448107 0x9642bc857b017a 0x1c940ca827503de) (w 0xabc00f829b0532 0x1b2c015886f0fa6 0x34227868708a6 0x3c43c4880b10aa))) (q (q (w 0xc16a88dd01de 0xa6a041c06b0106 0x15e401542598566 0xae6232835284eb) (w 0x1742175c00d0d35 0x26120e8c1d100be 0xaa041c4b50106 0x146c45643198ade)) (q (w 0x2f9a1dcc5f709e2 0x2d8c4614467876a 0x12143c4446d925e 0x7c09d82af111a) (w 0x22c2278c00d00d6 0x223c00680d30e66 0x22044978b630f52 0x208228dc319110e))))) (q (q (q (q (w 0x296433f87a919ae 0xabc3928083111e 0x1ac015827f0f12 0x155606986970a36) (w 0x125e18684970f51 0x12d44c281d10771 0xaa44468497111e 0x1b9c00f813b09e2)) (q (w 0xac2aa87670462 0x132c28d888100d6 0x3ee07d800d0056 0x1e2224bc57b0055) (w 0x11f420c888d097e 0x106622d827510f2 0x43c1cc80b705bd 0x1ac4378821130a))) (q (q (w 0x3ec006844f0c6a 0x20c39240b78f52 0x1e22041c00d00d6 0x13ec15e851d074a) (w 0x125c422827510f2 0xee444644978afe 0x221c04182a9092e 0x218c05b805f0632)) (q (w 0x1c3449784b5094a 0x3ec405800d01a6 0x20c25884188107 0x2202041c02b0996) (w 0x1ccc23689e10aea 0x221c20c80d3068e 0x223c006802b0632 0x150445f40b78106)))) (q (q (q (w 0xaa42ba88810a92 0x223c035802b003e 0x34c38680b70106 0x3413a8319110e) (w 0x1ae05b84c4803f 0x301425788b10f51 0x15d43b3888100d6 0x34c399801f0462)) (q (w 0x20c4478319110e 0x1cba00fc02b001a 0x1194037402b801a 0x146028814080d7) (w 0x168a037c9dd11c5 0x187c351824d082a 0x155c25c87010e0a 0x540f8819f0b06))) (q (q (w 0x85c34583730092 0x23142278677187a 0xedc22889a708ba 0x1dea041c4c90cea) (w 0x8a409640b78ae6 0x1dea07dc5890af6 0x150407d424d8ada 0x1c34126878709f6)) (q (w 0x1a3c3c6861301a6 0x1e2c3c187850ef6 0x2dc3bd857708e2 0x2dc1e680ec816f) (w 0x2dc1e6846f1abe 0x1e342db851481f7 0x3ec3c5801f125e 0x11c43c1846f08b6)))))))) (q (q (q (q (q (q (q (w 0x3ec2b4878681f7 0x2a6430a40fb8ae2 0x8941f18311037e 0x1bf4069870d0a82) (w 0x30cc3bf861908ba 0x1dcc3c3868f0f1a 0x11c43c585790ad6 0x138407d8785016e)) (q (w 0x9ec2de8a8e849b 0x1cbc28a83ef0e1a 0x1dbc2a0849501a6 0xecc22d87810ef2) (w 0x3ec05b878513e6 0x11c43c584fb0c32 0x1e3213ac24d0f06 0x1e1c2378275125e))) (q (q (w 0x1ccc17f860284eb 0x9ee30985b701a6 0x1e2c00f892f0f1a 0x198c0e286708633) (w 0x184c18182b105fe 0x1e0422385e30346 0x11bc13a83190b2a 0x1c9c227863508b6)) (q (w 0x1ddc30980d30e66 0x11c43c580fb0f0a 0x16d406680ec8607 0x134c1e6878d0606) (w 0x2dc12687770632 0x24bc238846f01f6 0x19b422340b788de 0x1e2c3c6861301e6)))) (q (q (q (w 0xc0e238868f08b6 0x90c3b9866d0a95 0x7c53485af0ade 0x184c18185b50b6e) (w 0x9d405b868f0f1a 0x1e2c07d824d09a6 0x89c3a540b788e2 0x15b4486813c81f7)) (q (w 0x2f9a126c56b016e 0xf1c01f42758de6 0x1dd434c87828607 0xece2b887848633) (w 0x84c1ee86d50a4a 0x34c33b86bf0e1a 0xfc418c844f08a6 0x1cc04880f30ef6))) (q (q (w 0x1dcc114800d0282 0x1d2c12687870606 0xc0e5d181251426 0xe8a18cc7f112e9) (w 0xe8e2bb80ed0942 0x1e321dbc57b01d9 0x170c3a581130bae 0xedc3b98229001a)) (q (w 0x1db417e86c7003e 0x42409381170efe 0x1ddc00687750282 0x2dc12687870606) (w 0x8643b640b781e6 0x1e0c3a589e50b86 0xeca10cc00d0d32 0x1e0c10c877f0b52))))) (q (q (q (q (w 0xfc407987750d32 0x1d2c3bd877313b6 0x204048808f00aa 0x1e1c05b807300b2) (w 0xc0c3bb800d049a 0x8c43a54055807e 0x8660068728816f 0xc0e17f8aeb0cfd)) (q (w 0xf1452088af0815 0xede2438c108767 0x12d43b683b9821e 0x15a425287850efe) (w 0x1a2a1e2c7870ef6 0x7a1e3c69b0652 0x82c16e43e388d6 0x7a105c2511766))) (q (q (w 0x119443244159726 0xd4c1ae84170efe 0x12bc1fe8c628833 0x11462d9801e889f) (w 0x114e20684c70b36 0x19f222ec8f9003d 0x1af4432446b87e2 0x502236c00d1106)) (q (w 0xbd432e88e50126 0x121c0778b0a890f 0x125e5c282f1000a 0x219420c871f0d19) (w 0x29ac0ff8323094a 0xa940708355043a 0x2e64079808f10ae 0x15ec4238b6905e2)))) (q (q (q (w 0x220c121801f10f6 0x121e24384970aea 0xd643518b3d04e9 0x19d40e5866b0cd2) (w 0x3408589e9072e 0x72e24382f48217 0x263a13ac0931add 0x2222065c3af0196)) (q (w 0x32c23683f10ad6 0x9d4039821b0396 0x1b742ba8097108e 0x22c3b4808f0126) (w 0x32e59d801e812f 0xfbc2c6832b0e5d 0x34069870d0a0a 0x72e006863281a7))) (q (q (w 0xf72135c00d04d5 0xaac354427595ca 0x58a1acc19d04a2 0xf043de446d81be) (w 0x107403c8c928783 0x125e3f28842890f 0x7a210c421003d 0x98400f425f84be)) (q (w 0x12e62d6801e84c3 0x7a25fc5b1003d 0x16542ec44cb89a2 0x13c6472801e89a3) (w 0x7a26bc59509ad 0x3419b451b8b4e 0xcc60068330866f 0x10ba136c59504d9)))))) (q (q (q (q (q (w 0x172400f442f8b2a 0x15262e7801e8a3b 0x17a22a5c00d0bcd 0x342f24555801a) (w 0x10b62ca842c8aaf 0x162a213c427003d 0x34302458b801a 0x162600685888b37)) (q (w 0x180a2d0c00d0c01 0x172c00f45a7801a 0x9a6134801e8b53 0xcca133c267003d) (w 0x342c64333801a 0x16ae524801e8b1b 0x111a2d6c6eb003d 0x1d2400f4447801a))) (q (q (w 0x66e006819a8b5f 0xe022d8c893003d 0x165456443818b2a 0x16e63ec801e8b67) (w 0x2d922dec00d0e8d 0x2e5c00f45c9801a 0x173e5ca801e8b97 0x7a220c441003d)) (q (w 0x16545cc45d996ee 0xc8600683208bc7 0x7a2f2cb73003d 0x340ae45e792c6) (w 0x17a6616801e82bb 0x7a067c0cf003d 0x16544e740cd819a 0x18065fb801e8bf3)))) (q (q (q (w 0x2d0a301c59513c5 0x3450046058b2a 0x1856577801e8c27 0x183a30ccb87003d) (w 0xdf400f460f801a 0x18ce2ca89fa86fb 0x7a322c00d0cc9 0x97400f464b92ba)) (q (w 0x196667c801e84bb 0x26ba2e2c00d0b89 0x341684665801a 0x19a62ca8a9685a3) (w 0x1b1a335c00d19f9 0x345ab4675801a 0x9be2ca826e8cfb 0x1c4a345c00d0e0d))) (q (q (w 0x16540c04699801a 0x1a6e2ca8d428303 0x7a351c5950e6d 0x29fc00f46a99526) (w 0x1ade2ca86c48d63 0x7a063c0c7003d 0x3430540ed81da 0xc7e006831e8c17)) (q (w 0x7a099c133003d 0x3407a431b8636 0x7c00685d681eb 0x1af62ca8b5c8baf) (w 0x5ea277c4ef003d 0x34451417b8b2a 0x1b1e2ca8cf48d8b 0x18a2366cd0b003d))))) (q (q (q (q (w 0x341974629801a 0x1a4e349801e865f 0x7a310c621003d 0x20d400f46d192ea) (w 0x1b9e00687d48dbb 0xc42375c00d11d9 0x68400f4311801a 0x1b262ca86c88343)) (q (w 0x7a146c00d0519 0x16542e044d589aa 0x1bce2ca87c08b83 0x2c3a1dfc595077d) (w 0x3436947018b2a 0x1c1600687ec8da7 0x1742383c00d1505 0x16545e045d18b2a))) (q (q (w 0x1c562ca87148e27 0x7a088c111003d 0x3425e4135826a 0xe660068398897b) (w 0x1b5238fc00d1199 0x3413946d5801a 0x1c960068af884e7 0x7a394c00d1131)) (q (w 0x3412b42a38546 0x1cbe006895a84af 0x7f22c8c00d0b21 0x3432341fd801a) (w 0x806100801e8c8f 0x193a276c00d09d9 0x340fc464f801a 0xfe600683f883f3)))) (q (q (q (w 0x6e62ca800d0371 0x1fa229bc5950a6d 0x342ff4737801a 0xa7e14f801e8bff) (w 0x7a13bc00d04ed 0x16540e8426584ca 0x20e006808283a3 0x7a1d1c3a3003d)) (q (w 0x342f0402f805e 0xc6618c801e8bc3 0xeca181c00d0605 0x341e343b38b2a) (w 0x7e5f8801e801b 0x207a1e3c8971275 0xbf42ac459591c2 0xabc0a285588e8f))) (q (q (w 0x359c079803f16e2 0xbb4078812505ee 0x3c409081dd02b2 0x3c46b681dd824a) (w 0x1d9e15785588e93 0x1ed23a4c0eb0e91 0x19743a4477381e6 0x191417041dd83ba)) (q (w 0x2a170c10f060a 0x1b02005c2350466 0x132466f42358cda 0x20fc4208645928a) (w 0xc4464c852a8e93 0x10ea188c9450dfa 0xc8440d47898cee 0x9f4369479d903a))))))) (q (q (q (q (q (q (w 0x10ec31a824b07ae 0x162c1b3858884fb 0x185e0b4861686cf 0x207440d8cf30ff1) (w 0x1f0639085c68f53 0x20243e4c2af0ba9 0x94413947d38f0e 0x12fc2da84468fab)) (q (w 0x203c33684368fb3 0x15dc07e4437901a 0x17f202ec13f00ba 0x1a3c40787e5861a) (w 0x1a3e3ca8471101a 0x51c3ba83a50ea9 0x116c49c47e9828a 0x1a3c400801d0fdb))) (q (q (w 0x2c8c40047ef894a 0x116c29e86cb168a 0x1a42347c68f003a 0xe343998795061a) (w 0x1fbc407868f101a 0x10da3f7cbd50d1f 0x1fbc37084b518c6 0x1e5221bc68f08b6)) (q (w 0x2d2a347c7e9096a 0x15c434047e981be 0x1fc62b888048fdf 0xc34154821f0919) (w 0x1fce3ca868f101e 0x20405580531425 0x1d540a28775186e 0x40c3f98795028e)))) (q (q (q (w 0x40e3ca81450eea 0x1fbc40280211019 0x1f7c40382290ae2 0x16c08481910c9a) (w 0x6c61b88090282 0x2a941f484090152 0x9fc186843f0886 0x23dc3fe880f1002)) (q (w 0xcc01a868f126a 0x5143ba81470eaa 0x4145fa401b8f2a 0x51c3aa89350036) (w 0x1a3c3ca81450eea 0xce0408c368037 0x51c3aa81450eea 0x111460240358f2a))) (q (q (w 0x1f3405640a98dc2 0x40c00d80350152 0x5140a387750eaa 0x1fa40a0401b8f2a) (w 0xb32019c0330036 0xbdc58a4035850e 0x1a5c26783310ff2 0x1e42608807071a)) (q (w 0x30dc15482110fbe 0x8c41f487fd020e 0x23ec1fb83851002 0x2d8c25388090906) (w 0x6c347880f03b2 0x201a054c0330eaa 0x200426087050fe2 0x131440484a707d2))))) (q (q (q (q (w 0x1a3c407822703b2 0x1f7c019875500f2 0x2a408088ff0422 0xce3fe8c370036) (w 0x3544ce88fb16c5 0xce019801b0152 0x12fa054c485003d 0x24543fc40d58486)) (q (w 0x1a3c40784cf0662 0x148c40441018036 0x87c19486ed0b36 0x1ecc401866d0202) (w 0xcc347880f0ff6 0xe3434b8733101a 0x1b841b783870902 0x1d52080c01b16c6))) (q (q (w 0xe045b141038292 0x1c941c189bc820b 0x279c3878b6312a6 0x33bc081410787d2) (w 0x40401987750036 0xce20684b88037 0x4061c687270879 0x1ff2081c7d11009)) (q (w 0x305c2b881030ae6 0x15ac4044191803a 0x1be43fe81030892 0x7460b8bc50762) (w 0x12d44078191100e 0xf4c25984a71002 0x13ba143ccf1126e 0x4245e28a6b010e)))) (q (q (q (w 0x305c0818c110af2 0x201c29e86d7003a 0xf4c25388010322 0xa1c3fc8cf1126e) (w 0x1be2081ccef086e 0x40c3fe80850762 0x352425383890322 0xf4c2598cef19da)) (q (w 0x1f7a042ccf1126e 0x1d5400d857b0c7a 0x18f2081c0850cda 0x15d43ef801b0cda) (w 0x1f7a0c8c0850eaa 0x72143c0790aea 0x202462b856b17f6 0x1afc2a983e107e2))) (q (q (w 0x64440383970a7a 0x1ff404287551002 0x13d20c8c4a70206 0x3c429e801d0d96) (w 0x1e43ef81411696 0x1d5422d819100e6 0x40e08187fd010a 0x1cc53589170ff1)) (q (w 0x20343fd87b31006 0x202425a880f06de 0x13145b184af07fa 0x305c2b881008323) (w 0x4042d980ec8203 0xfa429e86bf0aa6 0xff440484a71002 0x13145b183f7095e)))))) (q (q (q (q (q (w 0x1c143f841018322 0x1ed20c8c7fd0aa6 0x1f7c06f821101ba 0x38c00e819100f2) (w 0x1ff429e81010d7e 0xff41fb88011012 0x2d8c25384af07d2 0x4060428755098a)) (q (w 0x4060808bd50205 0x15e43ef410397a2 0x15c440381070456 0x12d440780850eaa) (w 0x40c631844f1012 0xa1c40341038202 0x2012083c28d0e0a 0x3b400e81070206))) (q (q (w 0x12bc1728809176a 0xfa42538801089e 0x2143aa810118c6 0x21425a8104810b) (w 0xb72042c10118c6 0x1e4285410185b6 0x4162038aa28207 0x17e2072c0e50f55)) (q (w 0xd341c3859303fe 0x157c370843f0962 0xc5c30141078846 0xe1c262419182d6) (w 0x111a115c51f0b26 0x3941fe84c508b6 0x18342da8549096a 0x8aa083c1070abe)))) (q (q (q (w 0x157c0b384ad07fa 0x26c2083c10703fe 0x412083c1070a02 0x1ce408341678a2e) (w 0x208c1d6887a820f 0x13e461f801c83ff 0x15b4082884701da 0x252c27341058526)) (q (w 0x1e6c3a388128457 0x1b9c17e8d06850f 0x217c3d2881d021e 0xb6e17e8674859b) (w 0x1c8437b85090b8d 0xaac15686550c5a 0x315410681f885cb 0x15b42b78813025a))) (q (q (w 0x207440b82e50d82 0x15fc40c88110f6e 0x27a408381e50bf6 0x251437e86270e3a) (w 0x88c59941f9894a 0x5dc3a98177070f 0x15fc360856f025a 0xfde31389e903ca)) (q (w 0xfdc17282950ea5 0x16d42cf8151048e 0x15fc0fc83170c1a 0x41c2af81e50bf6) (w 0x7e6313871d13d2 0x308a1fbc56d1081 0x145c086c5eb021a 0x6ec00e87410b1e))))) (q (q (q (q (w 0xfdc1e685d10e5e 0x16d42e9812d02ee 0x217c18b860d0ade 0xa4c0fc84c9066a) (w 0x12942b485df0abe 0x644342858483f3 0x720c8c55f0bf2 0xe743978593021a)) (q (w 0x18f43b0856d02ce 0x174c2da885d0c8e 0x43618b855f0c1a 0x24fc4bd80e30039) (w 0x15b441f416790ba 0x434157878302ce 0x206c43a856f025a 0xa4c0c8856903f2))) (q (q (w 0x1e8a086c4a5020e 0xb920b3ca1105b6 0x53c42d85690aa2 0x272c16e82b1021e) (w 0x17ec2bf82fd0dce 0x1a84128810703ca 0x1c744f4843b0c6a 0x12d408681670c4e)) (q (w 0x13243d24191894a 0x16d42b4806483f3 0xb92032c55f0c1a 0x15642b482b103f2) (w 0x1e3c3d0806505ee 0x27a438e81670322 0x15fc08682510c4e 0x12d408381e50bf6)))) (q (q (q (w 0x2192032c56b094a 0x26c2086c7ab021e 0xff42ac816791f6 0x19436e84ad125e) (w 0x18f43b44191820e 0x189c4f4887b020a 0x13e43238592820b 0x189c45581050aae)) (q (w 0x4b42da8107094a 0xff4497856b0ade 0xbdc300860d0886 0x59c032855f0322) (w 0x194300892f07fa 0x64417b860d0886 0x15cc07640658abe 0x41e194820a820b))) (q (q (w 0x59e00b87ed0989 0x59a0c8c1091285 0x44c4f9802d180a 0x1294258802d0806) (w 0x1c020b3c4b5095a 0x4942f1890f0272 0x7e606f81608273 0xb6e5688147194d)) (q (w 0x7e4070826d0271 0x4e616d816701ba 0x1c34128858b103d 0x4b44ee838d0b4a) (w 0x158c30685750a7e 0x134418e83e903f3 0xaa416082c90d1e 0x30a401c80bf0272))))))))) (q (q (q (q (q (q (q (q (w 0xb6c495848311f6 0x7e201cc4ad02ce 0xd60b482a9006a 0x309c14582b103f1) (w 0x309a01ac169006a 0x4e60b48289051e 0xfa4614803501c9 0x37c09c80e10d1e)) (q (w 0x12b4495848311f6 0x4e416381670072 0x120c47d838301be 0x59c01c84ad1256) (w 0xd41898bee806b 0xe406f80dd02ca 0x754236403582ce 0xe602f80dd0ba2))) (q (q (w 0x72a09cc0dd02c5 0x2eac40f81710d8a 0x94c14d83f30a6e 0x1c740a8824704a2) (w 0x1a84343870d0d96 0xe3429e86270b4a 0x6b20fcc9dd0876 0x7e4096808f03a6)) (q (w 0x1a3c4ca85df023a 0x37c09c804301c2 0xe1405f82a90072 0x23ec61483e901c6) (w 0x794495836f0906 0x12b40b3803502d6 0x51c3d54035894a 0x30c20a40398ed2)))) (q (q (q (w 0xaa461c40bf8b96 0x1e5440785ad120e 0x16ac5258085094a 0x16d4210801b06fa) (w 0x4a405f411d819a 0x16d406a411d823a 0x4e609387b481ab 0xd9426981cf0f22)) (q (w 0x30cc067811d0842 0x4d40608138835b 0x6b427984d30a6a 0x47461980cf0b62) (w 0x47609285e2819f 0x18f209ac2fb1965 0xe5c3de4139857a 0xcca0d6c9290dbe))) (q (q (w 0x186c29e41cf8562 0x48c09387b883a7 0x27844a9847683cb 0xa262a0864483f3) (w 0x1bfa145c513103d 0x1b5c1de428f93b6 0xb1e28e86808583 0x2db2164ca1f07cd)) (q (w 0x3dc47d84c513fe 0x11542624317818a 0x1264164431d8b0e 0xc04a802907ce) (w 0x15cc2c3831d062e 0xe9c1d082d28053 0x363c08f87dc812b 0x1b7c35a84a50fce))))) (q (q (q (q (w 0xe2c0b1816102ca 0x1be409f809103c6 0x15b4096809507ce 0x15cc253857b01fa) (w 0x10e421684d50aee 0x3bc06284c516da 0xa62c3802901e6 0x2ab421583491519)) (q (w 0xaa41534095818a 0x4fe21780ec81fb 0x1d0421d848716fd 0xb261a38b6283c7) (w 0x80218bc5b5097d 0x103422e42018952 0x16943658243072a 0x9d41ef431d8a7a))) (q (q (w 0xafc01385da84eb 0xcf439d812c868f 0x29521a4c8110682 0xd6617f867f06b2) (w 0x12dc19f83411385 0xcfc19d81d286cb 0x252c275437d9052 0x15bc3f1838582ee)) (q (w 0x15ac41683410676 0xd0419d83848717 0xe7607183f2870b 0xe861a0833b1371) (w 0x2aca1d3c1e91669 0x29ac3bc8799028a 0x1b2c10a8073073a 0x1bc437786a10cee)))) (q (q (q (w 0x15c441681770742 0xe2c41887e30452 0x20dc2528664873b 0x209c4a286fd0d9e) (w 0xcf41c2882d0aee 0x20bc1c588310682 0xef21c2c7e3073a 0x242436b83e1129e)) (q (w 0xcec41589450a7a 0x20da19fc33f067a 0xe844628631094a 0xcfc05f84cb105a) (w 0xe2c41887e30526 0xd941c28349105e 0x2fe1be83851022 0x20bc05f8573104d))) (q (q (w 0x15ec05fc3850692 0x16042ba817e867f 0x242437e84e507b2 0xcec313894513d2) (w 0x20b405f8341067a 0xcfc413838b1062 0xf8205fc0bf0af2 0x3cc1be417f876a)) (q (w 0x1a05fc0bf0ff6 0x8cc0444185830a 0x8ce0a286e68113 0x207a19dc14905a1) (w 0x222c40488891176 0xe3434b8652867b 0x210c64f8512867f 0x9fc5aa834c8683)))))) (q (q (q (q (q (w 0xd2c3d8827f8862 0x2014316802109f6 0x32840f4813b1006 0x854109814d032e) (w 0x9e44a28931131a 0x19b41a08229067e 0xd120cbc0bf0a26 0x57c1f583ef04fe)) (q (w 0x20140fa82bb0042 0x1ecc4018933101a 0x9e41148945131a 0xeea010c0bf0cda) (w 0x19cc196882314d6 0x1ab433683a51122 0x1cc03c88cb0042 0xe3434b8513032e))) (q (q (w 0x187a010c341067e 0x65e05f807d00f6 0x202401b88b70535 0x8631389110042) (w 0x1a4a13fc57509a5 0x6121a2c4ad094a 0x12b43494185868e 0x54c63687c68693)) (q (w 0x2fc567434b829a 0xdf62ca855886cb 0x1bfc199819d0cc5 0xb2a1c2c6a10c6a) (w 0x6d4130838311f6 0x6d625f85f50be2 0x6d4130c5b50bd9 0x27fc3d3888b060a)))) (q (q (q (w 0x292c25384a508fa 0x6d640f84270246 0x1e9c0a280dd0f0d 0xbfc2ac8305894e) (w 0x207c45b84a51116 0xbfc130438b8526 0x222c2138267097e 0x20240da838a84c3)) (q (w 0x1294130881e836b 0x14ec22841b5836a 0x127c0da800509e2 0x9860048123084e) (w 0x114413087f5075d 0x2400281b509e2 0x2e120dac4270246 0x238a130c0050012))) (q (q (w 0xbba133c87f0f12 0x1e1a091c12304c2 0x30ac06e88090ece 0x48c17b8009131e) (w 0x41a091c261060a 0x3a43e941078656 0x6d4091881f01ba 0x6d62b88d1c8247)) (q (w 0x98629e86bf04e9 0x8ca182c2af0675 0x1e1c3d3833b855e 0xe2e1c6869701ba) (w 0xb643b283050d65 0x1a5c06080dd0f0e 0xe760748809071a 0xacc63b83170c25))))) (q (q (q (q (w 0x31406183d31112 0x1b2c1c687270f0e 0x214c09188610a7a 0x159218bc0dd01d6) (w 0xd9433d81c90cae 0x15c4130887f07da 0x1f441a88905081e 0x1f3c5a28353072a)) (q (w 0x14f4365884310da 0x2fc43089450dfa 0x9841f48c628393 0x724232845f1112) (w 0xc5c3b2814100e6 0x1f3c05a80eb10a6 0x218406e878710da 0x4541ce88430246))) (q (q (w 0x7260748808822b 0x3a4404838b022a 0x9860bb8258822b 0xbbc17b87670391) (w 0x207c09080dd0f0e 0x240028b85022a 0x1e9c06e8787028a 0x2ed413a88428393)) (q (w 0x117c44484c507d2 0x2d449c8c7708b6 0x1e1c430886d0f9e 0x214c535807301ba) (w 0x14f436586bf01d6 0x48c08a881f0392 0x13bc2b880368393 0xa6c6c08cdd025a)))) (q (q (q (w 0x179417b82af0ece 0x202421d86870392 0x45440f812101d2 0x2400280dd0f0e) (w 0x7262588c30822b 0x1bd213ac0bf1349 0x2fc3154317817e 0xd9605f86aa86a7)) (q (w 0x188a1c5c0bf0c3d 0x2fc5d5439d817e 0x57605f815c8743 0xf3a1dac0bf1341) (w 0x2fc47843bb817e 0xf6605f8916879f 0x17fa1efc0bf0c51 0x2fc04143e1817e))) (q (q (w 0x2fe05f810a8107 0x42e21d86870535 0xfb6404812d006e 0xe8c40482af03ba) (w 0x38c52587871866 0x108407980f11ad2 0xfbe1c686968747 0x1e9a1d1c3a301d9)) (q (w 0x77409643f3828e 0x11441a78bc883bb 0xa7423c824308b2 0x22dc48889e90f0e) (w 0xfb401b8627055e 0xa443b857b025a 0xfde2bb84d51012 0x35622380d50b49))))))) (q (q (q (q (q (q (w 0x2f621d1c3f70745 0x1adc099413f827e 0x14600480508267 0x1aba1fbc25504e5) (w 0x4dc3d544079192 0xccc11888ca881f 0x105621d86a10dd2 0x220a213c1f9101d)) (q (w 0x2214403881d1176 0xe7e113839e885b 0x1b12217c94b1879 0x1ba438681a305f2) (w 0x9ae1c6826b0d82 0x169429e85990d49 0xa62218c2b30e52 0x10f6158854b0b32))) (q (q (w 0x10fe09281171191 0x14f430c86d70331 0x666412880f0cea 0x5bc15283210cb1) (w 0xa945c786e8854b 0x1e3442c81451886 0x226c0cc80e101e6 0x15e4424888510fa)) (q (w 0x242bd857501a2 0x219c21f805b0212 0x45c3d68125024e 0x19fc3b54199811e) (w 0x1e3415e8890854b 0x23442da80328887 0x12c16f4033916a 0x1c74172444585ba)))) (q (q (q (w 0x1b0426482fb118a 0xdfc37489450c4e 0x1f3c436887f0276 0x321419382dc8893) (w 0x189c21d89110c6a 0x20c322445584a2 0x5fe1aa817e8107 0xd921fac3f51011)) (q (w 0xacc36c4459965e 0x1dac0a187ac8567 0x1eac0a1876888db 0x1eb410387a68287) (w 0x56c0ac85e8840f 0x12064cc8d2888f3 0xecc23685fd0285 0x112c493802f180a))) (q (q (w 0x15450d84c50942 0x38c25384a51866 0xbe25284a71192 0x19d20a1c3890159) (w 0x6bc02043b39192 0x2d8a020c0ad015e 0x27cc5e780ed0b66 0x112e071802c835f)) (q (w 0x5243ab446d835e 0x34d42fe80ec8907 0x1da43b5800f05fe 0x120c07580f10292) (w 0x121c0718054890f 0x12cc0e4866f0896 0x12cc23644878896 0x112e017844b090e))))) (q (q (q (q (w 0x5143d585fd0f59 0x11c40e48c571192 0x38c02a84c501da 0x27cc1e1804088db) (w 0x1be426280f108de 0x11b6071846d011a 0x5840a28cef194d 0x3ac078816502c6)) (q (w 0x11b41ff89f300aa 0xbe225802f01c6 0x27cc20285790279 0x8a4246413d87fe) (w 0x6c0a282af0f4e 0x338446480550812 0xffc4f9811301e6 0x112c017813d025a))) (q (q (w 0x1b4020413d81c6 0x38c262846f13e6 0x4f2036c08101e2 0x112c017806d07f6) (w 0x1b603b8890805f 0x175203bc1150d69 0x4b209ec675064e 0x18b41b2421d843a)) (q (w 0xffe1ff89f286cb 0x3232225c7370aad 0x5840b1814901c6 0x3c4075800f02ca) (w 0x38c49b88a488db 0x30c2236c46d005e 0xb416484a7035e 0x11b40928a1301c6)))) (q (q (q (w 0x12744c7402f805e 0xb260b28478835f 0xfc0bb82af0215 0xb061cb82c0807f) (w 0x7ac0de829505b9 0xc9c1ef81970c4a 0x19dc19582ad0556 0x4c00a832087bf)) (q (w 0x12c026872c88db 0x13611c86cc8097 0x114a11cc2ff0ecd 0x5dc2a3829d0486) (w 0x11be5a2886488a7 0xe5223cc2fb118d 0x22ac4888947087a 0xc76157831c887b))) (q (q (w 0x11ba200c9390801 0x1ad221ec947087a 0xfd438a41238246 0xd621fac477134e) (w 0x11dc48c838d0d2e 0x85a237c67306b3 0x52a243c14f029a 0x1d4404414b8ca2)) (q (w 0xe1224cc7f9100e 0xd4c37243858442 0x182410a4353899a 0xaf4119449d842e) (w 0x127e0ec878c8467 0x128626d84dd0b11 0x1f3a254c9130b4d 0x17820a6c14d1752)))))) (q (q (q (q (q (w 0x8941f583e1064e 0x20942a082290fc2 0x204c411881d103e 0xe34399870d1032) (w 0xdfc17f8384844b 0x207c436888b1a3a 0xac403643858876 0xc443a443e1916e)) (q (w 0x94415882988623 0x189c488880507d7 0x14ac371872c895f 0x1c2439185c705ae) (w 0x1c7417c82fb0c5a 0x7c429544b18c4e 0x65421741f18382 0x156436084b1033e))) (q (q (w 0x7643c141958992 0x7d407f44b18f46 0xaec1928c090b1a 0x1e0c07fc4fb056e) (w 0xaf43c387810ede 0x12e625a87a2896f 0x16543c787a101fd 0x12d409b44c1896a)) (q (w 0xc5c0738000826f 0xaec2a6854f02be 0x11345af86850fee 0x13ec34b87270aae) (w 0x206c40f8515071a 0x39e2db88190f6e 0xaee35780ff0a25 0x1c342908575025a)))) (q (q (q (w 0x1c8c2e24317871a 0xe943b044cb8c5a 0xaf41be44d18f06 0x116c36c44e78f0e) (w 0x137c26e85a089d7 0x21ec1bd886489e7 0x14261cb817e89eb 0xbc00b846101a5)) (q (w 0xadc2df844a81a7 0x1ddc1d288248897 0x174c1a644618eae 0xab411783368a2b) (w 0x6061618180866f 0x18213fc27f0c41 0x186210851d162e 0x108428e8b170075))) (q (q (w 0x6540f882e48a3f 0x281c27241f18992 0x21ac1ac88848a47 0x14ae249887c86b3) (w 0x1f6a0f8c1f10891 0x53c0a987cb0c6e 0x14d60e287a48893 0x211a29dc5a90e79)) (q (w 0x2e1422845499b1a 0x16d4369454b8052 0x154e21887768aa3 0x202464e8637101d) (w 0xd4a2abc363100e 0xa24041415382a6 0xd4c1ad827486a7 0x1e7427f8253048e))))) (q (q (q (q (w 0x20640bb87a9053a 0x20743fc881b0f6e 0xd4e31389e91222 0x206c40b837b1025) (w 0x208a2b2c6bb0abf 0x15be0bb877704b2 0x206c409846b0ead 0x1ddc15988228aeb)) (q (w 0x1902159c81b103e 0x2bfa03fc07f073a 0xb8a1ceccd9079e 0x18d4125827d091e) (w 0xf3c1fb424b8876 0xe6c125815f0742 0xd8c322852f0a8a 0x11dc37d87b31006))) (q (q (w 0x5ce402817902e6 0x2409383a90e25 0xd5422981d282f3 0x189c4f4843b0d0e) (w 0x222c17087a68497 0x179c689862084fb 0xdd61ba87aa85c7 0x1dac3a682e10eb9)) (q (w 0x964271802a8737 0xe942ba42598572 0x119421842b9903e 0xfde1f8828c8753) (w 0x30fa159c8150565 0x206c411881309f6 0x70c0f14431903e 0x8ac1ad8d2102a6)))) (q (q (q (w 0x27a427d898b187e 0x1a1c0bb8caf0c4e 0x27c00c422b8876 0x151c298850b02a6) (w 0x241424b876503fa 0x1a1c0bb8caf1086 0x211c23587688033 0x1afc21d80190456)) (q (w 0x6631389e90a7a 0x208c448819b10c9 0x1d5c1f88494813f 0x119a0a9c8251026) (w 0x2124621886707e2 0x2eb4081422b8ed6 0x222a1adc8130eae 0x154c411422b8456))) (q (q (w 0x1256000848f902a 0x262049c0930259 0x8240f040998412 0x76e0ed812c83c3) (w 0x4b2047c08f0259 0x86c096408b8116 0x14be104857c8437 0x8ea0c7c209031d)) (q (w 0x344096423b8412 0x14c61048b0881a3 0x4b22a9cc030259 0x624096457997d6) (w 0x15ee10489488313 0x2a2a2beca2f0259 0x82413745818412 0x161e1048adc84df)))))))) (q (q (q (q (q (q (q (w 0x4b22c5c209156d 0x8245e1458f8cba 0x6a610481a88b43 0x13ba2d5c2091551) (w 0x2d4409644ef8412 0x1716480812c8b63 0x4aa2e5c209113d 0x82411e412b8412)) (q (w 0x961048024847b 0x12f20c1c1830259 0x82432744bd8412 0x846108812c8ba3) (w 0x4b22e9ccdd0259 0x25c09641d183a2 0xf1e10483c6812f 0x4b2147c209051d))) (q (q (w 0x474096400b8016 0x226044812c823b 0xfb20ccc1990259 0x60409642098412) (w 0x9fe13f812c8303 0x5a096cc1d0259 0x27410a4017805e 0x145c1a6409d8142)) (q (w 0xfb62eb87a28143 0x145628885150be9 0x178601788e90281 0x8bc11682f90995) (w 0xe3409d85590e4e 0x32bc1ef422f8562 0x132e26689b887bf 0x206c2f1c1770215)))) (q (q (q (w 0x5dc14d45e58562 0x17b615885e28bd3 0xdf22fcc3f10c39 0x15a425a82b10d5a) (w 0x1ab426145ff8986 0x180c2b4833c8c07 0x17fc149838d0d2e 0x13ec11885f88bff)) (q (w 0x206c40f88130eae 0x180e06f86b48bf3 0x13460a3814509a1 0x94424a892d0861) (w 0x1e1a24ac62713d2 0x24b449284eb89d6 0x44c1d284ea8c13 0xa4c30484310032))) (q (q (w 0x1a1c130862713d2 0x5dc14b84950876 0x17fc00b802f0a42 0x130c158843b0d0e) (w 0x6426884b88033 0x44a00cc5690bfe 0x1f44409443188b6 0x125600b802f102a)) (q (w 0x1a1c3bd854904b1 0x96629e86cb0876 0x12e641285b70cd5 0x21f2268c5ed0985) (w 0x134440d88771a22 0x641c686970562 0x1eaa00cc5690986 0x1a5c37384d1896a))))) (q (q (q (q (w 0x24b418f44eb871a 0x12d407245b78042 0x130c11485b70bff 0xe3434b88890526) (w 0x94426645b78032 0xe2c00a829d1372 0x70c0f58caf0cae 0x8a45d481cb042a)) (q (w 0x224417f84c31942 0x19dc34389e90b6e 0xe3421d86270d2e 0x1f5c41185210526) (w 0x64444887b10e2 0x140c61140198ad2 0x3b2266c5f70bea 0x5dc14e45038a3e))) (q (q (w 0x234c02383a68a3f 0x11e3db881b0a16 0xbec28f87c71965 0x144c13c804704a2) (w 0x1a5c11486af066e 0x10ec3438677071a 0x167a1d3c6270e3a 0x32ca26cc4df09b2)) (q (w 0xbec5d982f902e2 0x17a440d87c704a2 0xf7c5d944df8396 0x11a1efc0371086) (w 0x8a435783370556 0x1a5c40c881f0516 0x11e21d8677071a 0xe9a2dbc4710999)))) (q (q (q (w 0x189c38e84d90bbe 0x182601b829c874f 0xa4c0238251074e 0x10ec34385fb0a42) (w 0x28a1d3c0190986 0x17a41ad8c050552 0x1a1c40d8bd70f5e 0xd6e00c84c30876)) (q (w 0x53c0de851f1965 0xc9c15682ab05ba 0x137e12884d909be 0x2f5c26f87cf07bd) (w 0xe9c1ad825109b2 0x17ec2ef85210526 0x18d4343838d0d2e 0x130c313871d0876))) (q (q (w 0x1924368435b8032 0xd6c6bb847d058e 0x1a1c14e42c78032 0x21f41adc1770876) (w 0x222a1d3c2510ce6 0x1a1c1c6869709be 0x189c38e843b0c6a 0x322c1c086bc87bf)) (q (w 0xe9c304438188e2 0x94421d86870526 0x130c1638521008e 0x16ec27e8364874f) (w 0x169c2c6854f0a9a 0x121426283e90b36 0xc9c15682ab0eee 0x207c2f48229055e)))))) (q (q (q (q (q (w 0x1edc40c881b104a 0x1a1c1c687330e1a 0xdc44cc43658876 0x5dc0ba815f079e) (w 0x169414e82ad0556 0x124c33a814f037a 0x94426c83df05fe 0x1a1c38e83a706ca)) (q (w 0xa4c261843b0c4e 0xb1c00c85df0a42 0x1d9c49a8786837b 0x129c46486af097a) (w 0x12f21b2c4c3058e 0xe9e5da88c911ee 0x212412580ed0039 0xf7e261829310fa))) (q (q (w 0x1e1c2eb8cf10f4d 0x2ef411c88610eca 0xd941d383df0ce6 0x130c023838d0d2e) (w 0x6f400c82c70a42 0x21f41258848808f 0x195c00a84ca86cb 0x53c0e181eb00fe)) (q (w 0x42c19588d30a16 0x1a1c33b8177195e 0x92c31389e90876 0x1d5a00ac0170a42) (w 0x1e5c242814719d6 0x16a468041c380c6 0x131c0318441090a 0x204c2ba854707a6)))) (q (q (q (w 0x27a400b881b103e 0x11c2b984c30c4e 0xe9e0de80190526 0x92c00a81470f35) (w 0x129c1b88015802e 0x31ec5b1424b8986 0x277426782a906e3 0xe3434b83d318c6)) (q (w 0x15cc26183a706ca 0x641638047002e 0x541f6885c87bf 0xbfc279824b07be) (w 0x15cc26183a706ca 0x6f4163838d0e66 0x5600c8047002e 0x11fc29d80a10bed))) (q (q (w 0x11e24288fc8033 0x204a00ac5690029 0x1d9a050c81b0a8e 0x18f415241bd9192) (w 0xa9611886c08497 0x174a00ac5710029 0xe9401a42c78212 0x2f14060812e806b)) (q (w 0xd96017802d0ba6 0x84406f80dd123d 0x1eb40a3876a874f 0xfb6353879e87bf) (w 0x133a01ac4b50069 0x1a8434386350416 0x5d414e420b85fe 0x11fc28a85f68883))))) (q (q (q (q (w 0x131e114858888ff 0x105c15480db0c5d 0x36e40f88170a26 0x1abc19b82ab0269) (w 0x2ed40e141358a26 0x12be257887a8387 0x27a43e781f110ed 0x94426c84770df6)) (q (w 0xeca0f8c6270e3a 0x4f21d9c1090236 0x3182265c1410212 0x8b455e44fd8612) (w 0x13f42ac86e90556 0x209414486cf009e 0x207440f8337094a 0x1a5c40c881b066a))) (q (q (w 0x5423b86fb071a 0x1e1419d87a4809f 0xcee15787828513 0x13f643e86070ec1) (w 0x5414983e10ba9 0x374181891e8a2b 0x1a5c24280df025a 0x1f243c645478e66)) (q (w 0x8e405b837e8a9b 0xe3428a85470a9a 0x13c25283b30ba6 0x8e42a38786816f) (w 0x129405b888b067a 0xe3434b8293009e 0x2de0258c10809f 0x167c21a841b017e)))) (q (q (q (w 0x1c7429e86d70b46 0x14a42a185450c4e 0x2fe23b86fb072e 0x2fc12380b71579) (w 0x23ac1cb85290a8a 0x14f436b86b31026 0x206c40c84770df6 0x13c40b881d066a)) (q (w 0xe3434b881f066e 0x11c401d40b7802a 0x1c6c25a82cc8077 0xaa416640bf802a) (w 0x5423884cd096a 0xb341bd801c859b 0x210443a885f017e 0x94429e86cb0526))) (q (q (w 0x2fe00a86270e3a 0x72608983ff0391 0x1c842e382b10ba9 0x1a5c19b84d90caa) (w 0x189c38e84c9071a 0xb3617d82f904a2 0x53c3e188eb0f75 0x73c080867487ff)) (q (w 0x10ec31a838d0d2e 0xffc1668251002a 0x11dc37d8293095e 0xb3c27c890a8203) (w 0xd542ea84e50552 0xec00e86f30d1a 0x168c2cf840d0b6a 0x1c744f482930992))))))) (q (q (q (q (w 0x24fa01dc2510c4e 0xaa42db801d12f6 0xec2ea883f10ba 0x1c7414980bf0202) (w 0x1acc2fd82510c4e 0x2fe00a804f016e 0x2fc43f83eb03e1 0x5421d86870bf6)) (q (w 0xb1c4a140bf816e 0xec00e885d09fa 0xd6414985150702 0x5405f804f0d66) (w 0xe0419e403b816e 0x13c05f803b07ea 0x541c686970526 0x70c496848e8077))) (q (q (w 0x1672027c017005e 0x22c05380d907e2 0x2de37984cb00e6 0xfd4359856504a2) (w 0x14f435f8293094a 0xbc00a86270e3a 0x12e205fc03b002e 0x18a06cc8230d0a)) (q (w 0x1b543ab893507a6 0x3640e185651026 0x207440f88250a82 0xe34393870d0526) (w 0x2fc01d8017002a 0x21d4382876281b3 0x1c143b541019082 0x40403a887d1092)))) (q (w 0x174c039809300ee 0x1acc09683b30996 0xec00b80bf01b2 0x2dc1fa40bf802a) (w 0x36412886b3017e 0xa4c01d802f002e 0x189c38e853d0d7e 0x3b802a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(5,810745249437671470),(6,2176927492972508094490),(7,657604719695413264),(10,15772106807),(11,704545),(12,9187564028380088311922),(13,12214255649),(14,14362787926),(15,1121515066619011186),(16,74962256289203565623631904),(18,833264348562579503),(20,1728719),(21,66527433523256),(22,85772108693537),(23,1761313),(25,62480652945560966867165760774480781391),(26,139098489511969),(27,8855473083357954695207),(28,1116978479159509025),(29,8855473085557179342894),(30,136901748514995),(31,968349793099636783),(32,62871522002217068389302406),(35,136905372590233),(37,58830448975883),(38,596752993288739498590337114226),(39,76472195880404567556808737),(40,6936786505969716887691),(42,14429650968),(46,119310971953307),(47,139100771770541),(48,76473745654661923806494834),(49,837755302798901281),(50,139104395567159),(51,126034501551875319079870481),(52,7018293144695921571928420030791706),(53,66526292525081),(54,9298276034512545579121),(55,91282754466637057448337422),(56,12683968544),(58,68727060914235),(59,131950657454192),(63,23575307942155871548686342),(65,20605366676720917908702815054700265506),(66,12215099446),(68,6383339152709354840110),(69,9731956782),(71,9597706286),(73,9597673518),(74,9187559539076394303699),(75,1116995521522630702),(76,7600707155339020124207),(78,11142198237931459846161),(79,63145348291008883589319002928257589277),(80,7261672152791911627048988138987567),(81,139104932765880),(83,827014676889565655717609332750),(84,136901345615986),(99,124255217016946),(100,14363025563),(101,842266599142613106),(102,1099002568590942322),(103,986406528108871734),(104,1859630),(105,544997682620997665),(106,7748177509190992330807),(107,747788327911460538984306098190),(109,338961118999187083209317991987273816989728),(114,1139547055636545569),(115,5030631862444568627323948990152736),(118,119861197521010),(122,6107578394),(125,684626311486234648),(126,100617260679225),(127,61147003124512628533347503399548428322),(129,3800385093794521276433),(130,129207247757426),(131,777520040665255825968759955489),(133,3758546982),(134,9150566931048664883227),(136,9335174016363585175666),(137,16980312209),(138,16107331696),(142,842273195205484590),(143,4612194984013179772960),(145,1080984316354281584),(149,8634062628076712517679),(150,14697979950),(153,8080520683831348519046),(154,2268332864237751696079547824632642534484048732568848449568),(155,1139494276729085980),(156,544961395582771217),(157,66524144861216),(158,517946396431884314),(159,981901281160970386),(161,8006823787223089004684),(165,1823975992906154000),(166,1360219032015683619),(169,623984046342379187847538999354),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,18943669410320545996094440448819847202),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(179,139098422403105),(182,194621209362531),(185,2609500278247919831964112394942857018977108007),(188,1058466323317743731),(189,9298276019114752237646),(190,10846928735012546469894),(191,463918595677175822),(192,9187316318854703898670),(193,792727004248072238),(194,1121499123834781831),(196,828762946549137454),(197,9298280541962477576307),(198,129205234262155),(199,1035920284480225327),(200,85219869417559),(202,4036603680928788265304912242890043921801691168),(203,14351922699557398528015),(204,1134992327577665582),(205,940939013525403965817992208413),(208,132503701987442),(211,36574175471412439178207279),(212,126455045496879),(214,57493857411620293063866376159171895322),(215,986406528444874890),(216,702640715096104976),(217,76473745654669070699200688),(218,8855477589156605321259),(219,128103306305670),(220,70730646931578211273465906),(222,9297996768445903142937),(225,1121510119151452193),(228,16980304017),(229,1441214007192518703),(230,10994736874783114616842),(231,1441218405239021600),(232,1139513521672708142),(233,5839142982),(236,16174522521),(237,102815813951534),(238,14429937710),(240,1053936882281431087),(241,69520835506133846121111594),(242,986390583378493498),(245,7870322672225898957079418149060642),(249,7626800098753644282063944331755574),(251,277330306866150144393750085666),(252,68727060914236),(254,3800385095994014294027),(255,6125901788082387373775800200724527),(256,1139547609620742258),(259,9298276037809067155484),(260,8855473083357954768943),(261,130870832177248432049020975),(264,10537230382),(268,1116992773347049504),(269,11476787246),(270,792727004046802990),(274,41875712499088504229061308863467503649),(277,5111761500860356265444670211711063),(279,20605488388512722830974282736544792608),(281,1441218405171699737),(282,1116992773346951200),(283,886401642377635721902182555727),(284,562982392705581081),(285,833263249386504239),(286,8855234372788240302127),(287,1540287703248683087),(288,76170001111835024124420143),(292,1139513522344231051),(293,96723363376734269283360800),(294,132505580797976),(299,4169450593402606780464),(300,5030547658945445563152518718357559),(302,1139534962821079154),(303,102816485367922),(304,11437526317883374034969),(305,12322933991431280402446),(306,8338910223695779127410),(307,72544182757539843632652302),(308,102816350888050),(309,2434168957717639150332246824861728),(310,819754100241612915),(311,569508639911113083534466506799),(312,1540279456911474758),(313,481917599077490714),(314,264949393471234821048244518918),(315,4612167936026800947247),(317,68727597850683),(318,63145348291008883293891833889204953147),(319,9335174024062179360814),(323,7600896313666168094752),(324,96722699348041941914181687),(325,8855274856800871374880),(326,3948067152569081397327),(327,11806997150253546070048),(328,190221619118106),(335,75264635300050911911919730),(337,1139547609419292786),(338,62126165327889),(345,614090803521191640591881420855),(348,42041703714517525495347619473358512175),(349,61147003124512628533347503398608715808),(352,15827788350436206567450),(356,9298275986130812846194),(359,981868287690743863),(360,1441182670238515217),(361,1116993322700849286),(364,13892796561),(365,6641602578040793202721),(368,940939013525403961419945697309),(369,76473745587089785239273586),(370,33801217365467661710479232388333880489371964375074),(373,32989308600346),(384,11585118260682304167978),(385,114859759901112008570265632),(386,1441182120482643985),(391,2515266397298923014271456770277404),(392,579425459663894030720105799722),(395,581869299629157811934168629280),(396,1139547610426310770),(397,9335174026808475754610),(398,76473745082632744527650841),(399,11807033199947459985440),(400,517972787932479526),(406,11806479219253095694365),(407,747786514375157185341655736334),(408,175925887434800),(409,175925887434784),(410,8634112156672665083962),(411,1441214006856851488),(412,4612194984014521802769),(413,1035911484024496183),(414,792357796619945124310748626976),(415,9150666024530091565088),(416,74962256181103973447884832),(417,190221619183690),(418,1139547610090750066),(419,1121499123834855559),(420,9335174021863693795442),(421,1612415116274950179),(425,4746653355894327899029282692218927),(429,56628540227631),(430,188022327492678),(431,927827290380279867),(432,8634004010904221769771),(433,8634112154473641828406),(434,65893320177533614264008737),(435,61146921975065661993044060364001869858),(436,1558308699096408090),(437,10537255051),(438,32438747373585),(440,136903224918173),(442,931005868699490840600908587036),(443,136904768413849),(445,12618090917005437362255),(446,8855274910680699306016),(447,68723436552224),(450,5111761502068101079089819372871712),(451,3991996744684384869592982791661288652735299618),(453,1751918947952836614),(454,413),(458,188022394642514),(460,50031738830877),(461,63145348291008882482235112238170464272),(462,503637012845616319352831089184252593659910),(463,1360130521329647633),(464,255045873156951779398740230154),(465,1080982120619196528),(466,16979796113),(467,1134993428028817454),(468,544998782669348889),(469,1558330690402738255),(470,91277847448039477437923375),(471,8634062630277010899082),(474,247605841542286926641138581510),(475,58829979639834),(476,481935193209790493),(477,963221926005094775713949827087),(478,1558295504352788506),(479,1058460825155879027),(480,62265066808017147323080719),(482,9334980326390671826968),(483,11142482000992471924750),(487,14942272559708702466054),(488,11806461172968749006865),(489,16711393425),(491,11585037196439035723823),(492,37783396483984737727635490),(493,9298001285247925452954),(494,1504246261309063182),(495,1134992877669023777),(496,623996742056138865518175526967),(497,9335174026812032729202),(498,1053928084913078305),(502,981870490338148385),(503,321),(505,1080949679992348689),(507,34156102471265843266838545),(508,32342566095827116572925966),(510,16174973137),(512,103371644061222677013790807),(513,981870490875019297),(515,9297996768449795579936),(519,1116978479695863836),(520,1116979029653635192),(521,623994320736079376242646048800),(522,9150404794864540024864),(524,103372308143979643743690822),(526,8486322008206566809616),(527,132505648423112),(528,120410953375858),(529,16980517080),(530,68722698223645),(531,9297978730411383554102),(532,927825094242844729),(534,792357796619918102712984354848),(535,517972787999858726),(536,16979730521),(539,119309226369078),(541,432),(542,127248593081348227167084599),(543,138548868112445),(544,1396146124410445831),(545,1135043455740772409),(546,1414163272303001611),(547,66528238829624),(548,138554169499683),(549,940948080690412007721328410677),(550,4612231017761558331496),(551,16712081565),(552,124258908258418),(553,886458763679773548575596142639),(554,517946396431958049),(555,114857251103395488465535036),(556,279804675123381625397363220514),(558,1139547609016713330),(560,837737704304345104),(563,481935193277063238),(564,4612194984014454693905),(565,34155954825249060334985233),(566,517972787932028935),(567,309519770608100586511955058720),(569,14698127495),(570,62126433763345),(571,416),(572,3367551376800415157656411500290138221190660130),(574,16711885004),(575,9335174024611533095065),(576,6125881981042939786662924838977583),(577,837748699420696601),(579,166029410197518),(581,1135020366264647741),(582,4026990640),(584,12322888955985366491143),(585,68723436568618),(586,74961001712418477654360097),(587,8855364976076176875535),(588,8855491099960185692214),(590,91282754872004453815599118),(591,1135039607785619480),(592,202317723639856),(596,176480005816380),(600,1085493960878817304),(603,7464521014881514695097006663639097),(606,1080943079433035808),(607,134154512908402),(608,500937685811226972234748065804978527608860),(609,1925166),(611,1657386792527921199),(615,1441220604195176496),(616,139104864895004),(617,15705358563),(618,12550856818),(619,15705333875),(620,203417369485362),(623,2268332881595202366719898741721019609327020767660814491681),(627,72542412068318283310170144),(629,9335169459979278549024),(630,481918149437284378),(631,70729060223369592003510319),(632,842271545871089778),(633,208915598712892),(634,846825948758500339643409162319),(638,76170812786576019994140704),(640,16980517017),(641,9335174024062515658866),(643,16175030425),(644,3948067152569081389070),(645,463901001410535438),(646,13282196226605859799080),(647,32438814507037),(649,62126165450784),(653,134705409581170),(654,139104933027954),(655,1396172513025081391),(657,108208048306892169431007289),(659,1135033560404377661),(661,9298194897142962077738),(662,13577348635934461648913),(663,1080992568866095151),(664,76473192009122788559372335),(666,8633778820476687441948),(667,1666451723256750181),(669,1121513417552896114),(670,428),(676,9150512885652033036366),(677,1017927324501327986),(680,134697892593714),(681,765704855117422638),(682,1693419987324829752),(683,5111761502069724716865965984759855),(684,4026990624),(687,846820508149536209131449016378),(688,1085495067303846033),(689,9335151511563211866284),(690,69521278336101100448047162),(691,138554573168812),(695,767597784620625276638343913519),(700,80273945772048),(701,9187564044321865908271),(702,99515601379374),(704,8486331036855090610223),(706,12684034080),(707,1053936882281472047),(708,1657386792527921200),(709,8486331036855090683951),(711,10335903790),(712,96723216208173269390852128),(714,1080966175620202557),(715,2332724719933924086383570313297926),(720,626468388938625793089275478063),(722,3758546994),(723,208915598835772),(724,136905641074802),(725,8633918497493259206703),(726,9298276030116244635762),(727,15168348274),(728,1058448728715903022),(729,981902930294153331),(732,9003029041347177382002),(734,4243215057748501389391),(736,9298280537012527595635),(737,32438814482449),(738,13892796462),(740,1441184319908610073),(741,8633923006042299793455),(742,563013732679901244),(743,1017933926738862194),(744,1080943079164600352),(745,10335952942),(746,63225878478903),(747,563012631691485213),(748,1121520564580032626),(749,1121499123901980838),(752,819739804778512417),(753,56628607377455),(754,8486340009961430900783),(755,1139547610090455154),(756,1396172513092231215),(758,66527366144047),(764,4868347819561014724207487043960864),(766,68727597850684),(767,139104864895009),(768,1139547610761625714),(769,1080948033007468656),(770,626472622134709627167352127603),(771,563012079787966481),(773,463901001343385614),(775,32989308665882),(776,4612194984014454849553),(777,13872496542762007986201),(778,1121511768487010418),(779,9335174029561080242357),(780,8338874179505261527154),(784,1139547610090717298),(786,14315123789751604543522),(787,420),(790,15089887040847405711394),(793,1062978718233084019),(794,3547451),(796,100615716044824),(798,30789479956497),(799,1121522765482541256),(801,3481873),(805,1139547609419415666),(810,14794739135668052885538),(811,3187043),(812,8338910223695174844530),(813,3186987),(815,3219821),(816,819738704729284624),(817,52174511276858908223245567086349860904),(819,563012083009585200),(820,6936818044912748806259),(822,136351656902713),(823,16711811276),(824,1974318),(825,563012079788089376),(827,3547439),(828,282280554095039643588122443794),(830,1711436585125765149),(831,1441220604195176480),(833,1121528812863414441),(834,1116994974383554617),(835,3547447),(836,98967590625448),(837,508963937799495697),(840,1711436585998639164),(841,76473745587107379573063794),(842,1035908187906162790),(844,614090803520885369427733446712),(845,8080637777418975797363),(847,1441214007192444960),(848,3547457),(849,103371644007129452095668311),(852,1017931725567844466),(854,544997681010171936),(855,62126433886240),(856,1017933924591100018),(857,1695790),(858,1080944184179867760),(860,9335174029561348718773),(862,76171514195260714266460275),(863,3514703),(864,3758489632),(865,62126366629905),(867,579422134970316159343226077299),(868,8670811987839701573747),(869,3514711),(870,8043744285425212391538),(871,13356005721448725102666),(874,1657386792527716369),(875,3514715),(876,544997684231733304),(877,702641815480746012),(878,139104932995186),(879,1053922586415644778),(883,1441184320109936669),(884,4026925088),(885,96723215973965194959642656),(892,13893189777),(893,3416427),(894,3481963),(895,175925887369248),(896,6899902032168378056819),(897,1085466478256726161),(898,4169428079254035374094),(899,96723363809133159824875552),(901,120409141239978),(904,103371644061172647422779471),(908,10884029392041627942946),(909,1117021357562339383),(910,3449203),(911,299615645461887276137289482254),(914,1711436585663078507),(917,1053921485226065969),(918,58830449360938),(920,16980582617),(922,9335151511563211866289),(924,16980582641),(927,481918149437308975),(928,26391433527334),(929,1058466323049701515),(930,1139535512979595432),(932,70730646877534465519370282),(936,30789479899153),(947,32989040082969),(952,684627416971264024),(953,968354193495605302),(969,16712081627),(974,70730646787462470421659686),(980,7261682063565781206096727329161263),(983,16980582608),(984,111230030769542853118722102),(986,819735405792378934),(988,837749804301860922),(990,927821796849270862),(992,990463861641951598581708652594),(994,981864992377716826),(1000,56630755123279),(1002,4243233054552609906714),(1004,7748434218219788238904),(1006,1135006073687965820),(1008,13577366650333239574575),(1010,68727597850653),(1013,1072111691360831840131811246127),(1019,1116994972370288697),(1034,9150548933144977547322),(1061,59487983428382150590640564383324520527),(1062,100615784054812),(1098,13429788191944845393964),(1104,2941249),(1107,12617998483),(1108,136905573474361),(1109,3449209),(1113,3383599),(1115,1117024661197946937),(1116,1892398),(1117,11806479223651947700256),(1120,539769061058762446553242501160),(1122,3481959),(1123,411078048925822023393198867443441444667426),(1124,138550948626493),(1125,1116992772810154000),(1129,11142297321521979711530),(1131,309519165923712734181814820878),(1133,1441214006924009504),(1135,1116978477548412987),(1137,11142315338119512449038),(1139,1396182408629731366),(1141,109412029908202684592807978),(1143,109962371203209),(1146,1135039057962598461),(1147,1135026966757605521),(1149,13960290457),(1153,963850593868234838),(1156,3481935),(1159,129205167079563),(1160,3449143),(1164,3416379),(1166,5030634340138847922045896944132233),(1167,1134987379708313724),(1168,837755852756664378),(1170,16980312271),(1174,16980238489),(1175,2072776),(1176,3481903),(1178,14698094737),(1179,14429692049),(1180,63228026224727),(1182,1121528813803200712),(1183,58829979664463),(1185,63228026216474),(1186,424),(1187,3449175),(1190,9150233609146070204432),(1193,3416445),(1194,14698537099),(1195,13893066891),(1196,819739253143093302),(1200,102814740168794),(1203,3383631),(1207,1139547611097399480),(1209,941352386000977974),(1213,8486484121853924925523),(1217,1035930179346415677),(1220,1135035759427665981),(1222,3481969),(1223,120409074057386),(1228,8486484158686758821927),(1233,136903694680217),(1236,11142315338119445266446),(1244,13208332681418425950255),(1250,176475374805042),(1262,131951059410991),(1264,1711436585461702716),(1267,13577366650333239574576),(1268,3449191),(1274,134702725243050),(1283,136903694032953),(1284,8043708243427744768027),(1288,8486484144393913065499),(1289,10335953035),(1293,1769677),(1294,136353804820632),(1310,36574175471422334782791712),(1324,1441220603993653277),(1326,120409141239986),(1333,12550643854),(1359,9187577558973266985127),(1362,1745104),(1369,11806425144171730042905),(1372,13577366650333038239821),(1381,16711901329),(1391,16711786649),(1392,1121528264047370440),(1393,16617195862012337906097615151594356742),(1409,13318999609771288756258),(1411,14020088512500852465771),(1420,11806479223655571611689),(1429,9335174027910873489609),(1433,487304290122605574901487157182466651111458),(1436,13624287371),(1440,1121523315305160857),(1456,14315123789751940145186),(1459,120410617757883),(1462,981904030141407378),(1463,282280555164959807612756787240),(1464,842273196279382070),(1469,94905289007702009469853725),(1470,12617998490),(1474,12013617286),(1490,14698004619),(1492,1360149213027319846),(1497,11437499272096421175334),(1498,16711803037),(1502,11806479189566281744401),(1503,12282052694),(1506,117659959230603),(1507,1040432681274458250),(1515,16980582607),(1516,119861130453138),(1521,16980074653),(1527,12617998475),(1529,1974499),(1534,1704025),(1535,128657558978707),(1536,138553096478876),(1538,14228791441),(1540,13577348635934797389872),(1541,13577348635934797389871),(1543,1139547610761617589),(1544,1558304301049831450),(1545,136903761993873),(1547,9150548930945954291766),(1548,74959009283906837427200087),(1549,1080981022584717456),(1557,12282323082),(1567,108202698242195238399959087),(1568,981899631557959818),(1569,9298194954321929101383),(1571,9298276032309361516649),(1573,114358941212808),(1574,828762946549137542),(1576,14020088512500852023325),(1581,842273747646120104),(1585,16711811229),(1588,16175005841),(1591,6899906541816393212043),(1595,12618117945200271351833),(1597,136903225057464),(1603,8855491110951476633678),(1604,1657386792259280913),(1606,810742502202212376),(1609,8486430115490425069607),(1614,8633913996085943459883),(1615,1117005969499996217),(1616,9150620988537844391975),(1623,1396148323769171987),(1626,16711614617),(1628,96723363782084074471358512),(1640,12617998493),(1641,6863017558368784269427),(1648,10537279627),(1653,14497210513),(1655,14496800913),(1656,10537345169),(1657,108203104088588605979025455),(1663,9150639005135377129515),(1664,14497251473),(1665,13872496542763753201720),(1675,747786513489713412628992614414),(1677,1139525066746372238),(1678,8855491099955487432747),(1683,8043708236831480209423),(1685,9298240005716868702286),(1687,9298212957725321977899),(1691,14698029195),(1692,53198934853679317580349574),(1694,9150512881256066572303),(1699,127005942538378),(1700,1117010369292337304),(1701,74962256217145972794523792),(1704,12323366350190788861966),(1707,6774938895399978805198602399047727),(1708,842273747645841542),(1709,8855121769051915493463),(1710,8486466127797655748697),(1712,36574175471422334178689049),(1713,39881505204134218898388170430679998496),(1715,102814740168732),(1716,1080966725309087856),(1719,1116995522328051832),(1720,9150292205975515480184),(1727,94909974701381909530165295),(1728,1080947483117223969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d432a82530f81 0x2ea40f4846d016f 0x13fc34f82ab093a 0x207c145817709f6) (w 0x206c19a87a9103a 0x1a5c14987b71032 0x27a421d8677071a 0xec00a86270e3a)) (q (w 0x9441ad8874817f 0x36600a803b017e 0x5dc1d683251765 0x2662080c2510e7e) (w 0x57c0ba83cf0956 0x21dc4c183371752 0x53417c82fb0202 0x3640e287d50e7e))) (q (q (w 0xa4c05f825109b2 0x1a1c33b838d0d2e 0xec313871d0876 0xd4c40f40bf8bf6) (w 0x36601d80150526 0x21d426f82b10bd1 0x1a1c1c6869710fe 0x189c38e843b0c6a)) (q (w 0x3642fd803b002a 0x11520f8c0bf002e 0x3640f88253838a 0x2fe01d80bf002e) (w 0xfa403983e71025 0x12741a7838f07aa 0x5dc4dc86cf0fc2 0xcd440e881f104a)))) (q (q (q (w 0x19dc1c6870d1036 0x1bec31389e90876 0x2fc01d801508ee 0x714080852a81b3) (w 0x147c43a410184a2 0x3640f8c2510202 0x19dc343803b017e 0x22e401dc0150876)) (q (w 0x3660a7814c817f 0x1a141548adf08fd 0xe3434b881f11b6 0x15041858366829b) (w 0xaac3bb814d104a 0x236c35786ad1566 0x1edc40e881f0452 0x1a5c01d84e10526))) (q (q (w 0x5405f838d0e1a 0x21fc1148590829b 0x1a5c09a887e829f 0x1c7412884d9071a) (w 0x10ec33b80d90c4e 0x2ec2a8860c826b 0x5d4022853f0716 0x2ea4471862506ce)) (q (w 0x1a5c114833711b6 0x1c7426c838d0e1a 0x10ec33b80d90c4e 0xbe417b87d5038a) (w 0x1ab4128873f05f6 0x2ee25a87a6808b 0x53c022c2fd008a 0xe3434b8293067e))))) (q (q (q (q (w 0x4d4022873e84eb 0x13842fd82750bbe 0x94400a80bf0076 0x11bc4424045829a) (w 0x1c7412884d910fe 0x129c43341358c4e 0x2ea40af8175079e 0xbe417d888b066e)) (q (w 0x1f5439f8d7f0926 0x11406c8135038a 0x1a5c0a6825109b2 0x10ec31a8677071a) (w 0x5405f86270e3a 0x4d620b893e808b 0x129402788171026 0x540228017103a))) (q (q (w 0x217c1ce813c809f 0x94c00b86270e3a 0x1a1c1288441094a 0x36402780150876) (w 0x10ec33b803b09c2 0x131201dc045017e 0x13e6318063090a 0xfa40278b071045)) (q (w 0x207440f88250fc2 0x1141c687330e1a 0x4f605f80150076 0xf841578cb50f09) (w 0x1a5c1498cb90552 0x4f401d8015071a 0x2fc09e804504a6 0x18d4022813d020e)))) (q (q (q (w 0xee05f843b0d0e 0x179c17182830d71 0x11601d80150526 0x206c3ab84310db1) (w 0x1a1409d88b90462 0x1dda05fc2931046 0x11c4242801d063a 0x114269831908b6)) (q (w 0xec14980bf020f 0x186205fc81f002a 0x46c49b8cef16da 0x1d5c2e980d1018e) (w 0x4ec0e782311192 0xa4c1c686971046 0xf4c36a8756818f 0x7e44648bb51026))) (q (q (w 0xec1c6870d018e 0x207c05f88250a82 0x208a05fc015103a 0xec14986ad020e) (w 0x31e05f881f002a 0x1abc1f48c631191 0x2094114881d0cce 0x31c00a86ad1046)) (q (w 0x118205fc81f017e 0x208c07c84fb1912 0xe3402284950e1a 0x1acc269881b1026) (w 0x207c00a85fb1172 0x16fc22c40c7817e 0x340c0698c091572 0x1edc411868509f6)))))) (q (q (q (q (q (w 0xe34393870d1032 0x30142028ae081a7 0x74c21980d3009e 0xd5436a87570fa2) (w 0xa4c40d86b31026 0x207440f88250a82 0x54063838d0e1a 0x31e45c80bf002e)) (q (w 0x114159892d0571 0x2fc0638017005e 0x208a069c01509a6 0x1c341f48c0b009e) (w 0x20941c685410cce 0x5440e881b01a6 0x207c0638229017e 0xfc429283dc81a7))) (q (q (w 0x41e1cf86d500f2 0x1d5c1d284b500c5 0x20742bb8813020e 0x1c34069881f018e) (w 0x1afc21d8677071a 0x4f600a80bf0a7a 0xfa402785770449 0x34c09e88250cce)) (q (w 0x207c05f80c70452 0x2fe00a87b7103a 0x1d3c063c4fb045d 0x4ec11887610ebe) (w 0x454108860281a7 0x10341a88270827b 0x90c12287d903ee 0x5c194822107ae)))) (q (q (q (w 0xae21d86350056 0x19fc4398c47045d 0x112401d83e100da 0xa4c1c68697067a) (w 0x144a0a6c0bf002a 0xe3434b833d07c2 0x8960ba829a83ef 0x3c35a86c30db5)) (q (w 0x129c1d280dd025a 0x237c20a422f81be 0xdf2069c29301a6 0x12d41d280d3116e) (w 0xa4c05f88b90bf6 0x1e3c06340d38076 0x12d41be89830f42 0x19b42ac86e709d6))) (q (q (w 0x22e41c6869701a6 0xa4c01d85fb017e 0x11445c84d2818f 0x532063c015018e) (w 0x1e1a069c0c71172 0x53611c878500ea 0x23242ac82a91345 0x1a5c2428303074e)) (q (w 0x1daa122c38d0e66 0x1e341e982af054a 0x5343c681bd1116 0x5406380bf048a) (w 0xe7c4a640c781a6 0x24b41d2834113ba 0x34e21d86770526 0x34c33685130175))))) (q (q (q (q (w 0xcfc0a782fd038a 0x2fc149838d0d2e 0xa4c0fb8015018e 0x12f205dc015018e) (w 0x1cc418c40d385ee 0x11602284d3037b 0x7de00a80bb0076 0x121463d8a1b0815)) (q (w 0xaa46788bb518c6 0x2acc28988c90f1a 0x1a5c05f86af0ce6 0x7dc06380bb071a) (w 0x94e29d8d00848b 0x12f4138c4850552 0x222c17f814d0cfe 0x1a5c01d80bf048a))) (q (q (w 0x5406380bb071a 0x41c3b540bb83ee 0x12941b240c7910a 0x1e920a6c3a5096a) (w 0x1d620fbc763028e 0x1e8a122c761051a 0x9140a3879b051a 0x23ec4974245802e)) (q (w 0xfb40fb824507d2 0x8be45c822f096a 0x8bc13ac4b50059 0x5435980bf029a) (w 0x7320a6c2930176 0x42436f82eb0086 0x18942e9865b01ba 0x2c64116872b0896)))) (q (q (q (w 0x21ac4428cb905fe 0x1ccc39386970892 0x24d432c41cd871a 0x3742d2824301a2) (w 0x8be05d802f0076 0x8b4118814b02bd 0x13cc2678b190896 0x1a5c09883a705fe)) (q (w 0x4c607c87330e4e 0x4c446481f907bd 0xf8406f81cd045e 0x1b405f84490526) (w 0x540a680bb071a 0x114424d86588263 0x3042d2824301a2 0x2ec017803b0ba6))) (q (q (w 0x1dac0a4878c8183 0x352c1b783d88297 0x1acc0a582ff09e6 0xf8401781310182) (w 0x1b405f84490526 0x53405d838d0e66 0x4f41f9406d802a 0x304098cd810eca)) (q (w 0x5414983e100da 0x94a036c14d0176 0x1d43c6413d890a 0xaa4157813d0512) (w 0x1b401d83d30182 0x2fc00a838d0d2e 0x1cac65c415f829a 0x8b61d383de839b))))))) (q (q (q (q (q (q (w 0x169c0e685b51151 0x1a5c11682ff03f2 0x1d40e641f98e66 0x1e120e6c38d0d2e) (w 0x73419582af13ce 0xb40a58c6307d2 0x1b405f815f03f2 0x53405d838d0e1a)) (q (w 0x4f43c3414d802a 0x4c406082a9055e 0x1b405d803b029a 0x16d439a80b080db) (w 0x238c22382f700e6 0xa2422d81cb0712 0x44c336848901ca 0xa4c1d284b5180a))) (q (q (w 0x19dc1c68697005e 0x30625682290876 0xd7a098c4b503ed 0xbf425a874d020e) (w 0x238c69e82b10396 0x24b413a414d8452 0x2fc0608131029a 0x1c3434b853d0d7e)) (q (w 0x2ec21d8677071a 0xec022806d002a 0x5143d34045802a 0xe9425a80c18f0e) (w 0x99c49684968263 0x11409889dd1b02 0x1b405d80bf002a 0x1241da85a4808b)))) (q (q (q (w 0x18b4372816d0e5a 0x238c5d4801302e2 0xbec4398d2f075a 0x72c2678cb905f2) (w 0x1a5c05f803b0452 0x10ec33b80d9071a 0x1260368015008a 0x5b402582250769)) (q (w 0x8841118b610cae 0xc0424985ed09da 0x347444482ff04ee 0x124436888b10fe) (w 0x2fc01d829307c2 0x19dc06c86350d0e 0x1b400a80450876 0x1e3413b82888097))) (q (q (w 0x1e120a6c3d3027a 0x53465a814b04ee 0xaa4157838d0d2e 0x2fc01d82290092) (w 0x1b400a80bb008a 0x24d4430403b8096 0x1e9c0a28b7b0f0e 0x21fc13b89dd07a6)) (q (w 0x18d4025803b1116 0x2ec03680450876 0x19c401dc015017e 0xa540cb89a8808b) (w 0x1ba439f8b61049e 0x126155843b0cee 0x12342f6802b107d 0xae39f81510562))))) (q (q (q (q (w 0x12e19483ad1305 0x17ec40d826108c1 0x1ec1da406d808a 0x239c00e825900fa) (w 0x7241d2856d0c16 0x1e843a681c502ee 0x1b9c25a87a51306 0xac42ac863d00da)) (q (w 0x10ec343838d0d2e 0x5409d82230442 0x15ac022803b0526 0x102468d407b8076) (w 0x89c4d4876900e6 0x208c0ff8ca1043e 0x114441843b0cee 0x15ac01d8293002a))) (q (q (w 0x91203dc03b00f6 0x5dc04d81d9013a 0x1b42b788170ada 0x1294022881d1036) (w 0x10ec343867700f6 0xa22036c03b002a 0x284204ec1f7074a 0x27402584ed0bd2)) (q (w 0x1294022806d096a 0xe3434b82b100f6 0x5421d86870cee 0x1b624187768097) (w 0x1e5c0a2814708c1 0x12a04ec5fb096a 0x1ec2ff803b0ad6 0x1ee123830e8097)))) (q (q (q (w 0x1ea05dcb030a19 0x1b0414b81ef0446 0x1ee21d86870ab2 0x2fe0df822111a5) (w 0x1b0403d8307070d 0x15fc19a82e50ab2 0x1edc2ef85fb0076 0x1c744f481771032)) (q (w 0x10ec33b80bf0c4e 0x5440e881b0096 0x18603080ec80f7 0x1120a6c25106b5) (w 0x12d44c1407b80f6 0x1140bb855902bf 0x1ec21d86871766 0x736238896e82db))) (q (q (w 0x21d425882fd0e7d 0x5b41578045029a 0xec00a807b04a2 0x15ac025803b0dba) (w 0x175404e407b8076 0x83c197414d80f6 0xc9c16e829d008a 0x274128814d0656)) (q (w 0x10ec33b86870c6a 0x27603d80150526 0x10e414082010d25 0x18842f382e3053e) (w 0xa4c269809d0a3a 0x1ec017804b002a 0xe1a025c03b0ad6 0x1a5c19986c10612)))))) (q (q (q (q (q (w 0x1ee31389e9071a 0x1ec15582ad1665 0x206c4128177017e 0x1edc40c881d066a) (w 0x10ec33b803b0afe 0x54025862713d2 0x27622781f680f7 0x7c402285e500f5)) (q (w 0x12c21d86870cee 0x28203dc045002a 0x27a401d83350ada 0x5c02280150c4e) (w 0x32bc1c5407b80f6 0xbfc0bb81eb088a 0x1f2c44288750416 0x94426c84410202))) (q (q (w 0x18d438e804500f6 0x10ec31386770d0e 0xa3203dc0150096 0x286c00c40a187d2) (w 0xabc3bb8685090a 0x1140bb810b0552 0x1ec01d82931036 0x1eac17088648033)) (q (w 0x10b43c581d90a0e 0x12c01d80150526 0xed40f582968203 0x21240fe807d032e) (w 0xec343856d195e 0x2fc0bb88730fb6 0x6444283ad0446 0x21f4305843b0cee)))) (q (q (q (w 0x11400a804b1a5e 0x2d840cb884880fb 0x239c17c824f0ada 0xeb40bb860b039e) (w 0x1f6c439887d1122 0x8e408040bf838a 0xa4c21680bf1176 0xe3439986970076)) (q (w 0x10ec31a86870cee 0x54025853d0dae 0xea05fc0450032 0x4f43c241018f26) (w 0x23dc504413d8ec6 0x544024844f0736 0x40409e84ed0e7e 0x8e433f8bbd0552))) (q (q (w 0x2fc03e82ff09e6 0x1ec01d8019008a 0x18d41c687330d2e 0x12c29e86d70876) (w 0x3142284019802a 0x42a024c02f0cb2 0x2fe0bb807d8656 0xfb2080c87d075a)) (q (w 0x28440b410b848a 0x207440d8813009e 0x1794411404f802e 0x17b444140a1808a) (w 0x53403e83ac829b 0x2ff4015407d82ee 0x89c3b0856d0812 0x21f443d827705fe))))) (q (q (q (q (w 0x19dc2bf807d10ea 0x28429e86cb0876 0x1ec00a804b0076 0x13a015c0450032) (w 0x9c42f1404f8386 0x113c43a809d0512 0x9dc05f8a1080fb 0x13c03e810109da)) (q (w 0xec22787931192 0x19dc1c6869700f6 0xac00a804b0876 0xea00ac019008a) (w 0x1e1200ac0150ad6 0xdfa00cc7630292 0x1e7a015c8850e56 0x19cc15d403b8466))) (q (q (w 0x12e05a83a0808b 0x144c407892d0cd9 0x1fe400d88090ce6 0x21d203dc6b3002a) (w 0x21ac40e887f008a 0x19dc06c838d0e1a 0x30646b140458876 0x2763fb828a80fb)) (q (w 0x143c15e81370f19 0x28611485130ce6 0x2844308c770f0d 0x38403e8955013a) (w 0x429e86cb01d2 0x1f6359807b01e6 0x143c3d584110281 0x1f441188890452)))) (q (q (q (w 0x12c3dc407d8d66 0x238c0e388191036 0x12f4022827903d2 0x27741098cff0ba2) (w 0x1cc046809101ae 0x10ec33b857300fa 0x3bc03d404b8d66 0x234037404b8096)) (q (w 0x114441406f80e6 0x1f607087f6808b 0xdf204ec81f0a26 0xe143c382bd096a) (w 0x27407080150142 0x1ec359804b0ae6 0x224428784d08097 0x12c44480750452))) (q (q (w 0x1ec2b98045013a 0x2ce437c40458d66 0x3a400c86df0097 0x3a436f409d81c2) (w 0x2fe49080628143 0x10441b584650d31 0x12c42640d78282 0xbf431c80d7005a)) (q (w 0x42405f84ed064e 0x5c070814101d2 0x1ec02286b3013a 0x3a43dc404b8ae6) (w 0x274025809100de 0x1ec022843b0cee 0x1ec07786b30ae6 0x18f43a640458ada)))))))) (q (q (q (q (q (q (q (w 0xe3434b82bd0466 0x1da411382128097 0xbe423c407b99fe 0x10ec35785130cee) (w 0x15dc02240918452 0x1e5417e86ae808b 0xa431040d7810a 0x4062bb802989a6)) (q (w 0x1e540b984ab1001 0x201c114850f0e82 0x544048557193a 0x71405041378d66) (w 0xaa4669816f1752 0x3bc4aa81230a26 0x10ec33b81370c2e 0x2050c0450d66))) (q (q (w 0x16d416b81b901e6 0x334c0b78a9f1752 0x185c28986af0552 0x1acc21d8677026e) (w 0x101a091c0a1008a 0x11440f814d976a 0x5409b87f882db 0x36c00041378ae6)) (q (w 0x9bc4aa81ab01e6 0xaa40748c4d19a6 0x15cc359828b066a 0x36e022813701de) (w 0x34745da83990f4d 0x1acc09180a110c2 0x4dc30b80db0ae6 0x5b435940a1808a)))) (q (q (q (w 0x23dc14740db8142 0x104c4aa8bb51192 0x1acc1c6869701d2 0x284022813701de) (w 0x35c40440a181b6 0xe1206bc0150ff2 0x4043598015029a 0x15b40508573008a)) (q (w 0xbf429a80908143 0x2862bb80a081b7 0xb4091c2c51969 0x1b6a09bcbb511ee) (w 0x1fc021891f096a 0x238c31c80130292 0xca417f82fd04aa 0x4242768273001a))) (q (q (w 0x714037814101d2 0x10ec33b809d01b2 0x70c2b980ef079a 0x11405080150036) (w 0x56c2a5400d8d66 0x3bc09b895501d2 0x6c2b9800d0202 0x15b40508045002a)) (q (w 0x341b08812801b 0x204c00a80910027 0x10e006883d0f76 0x1ec43488113101d) (w 0x13ec386873305fa 0x2014406838d0f2a 0x1fe44048085086e 0x2092022c00d002a))))) (q (q (q (q (w 0x1be41180e7094a 0x143a03fc5c30f55 0x2463b487ab0462 0x5ec4248c870899) (w 0x251446284fb046e 0x1da43038890813b 0x129427e802b013a 0x4006806f0986)) (q (w 0x1f42037c04501e6 0x49c34a87bd1832 0x174c07080ef01d2 0x34079800100de) (w 0x3cc022406f808a 0x206c2968756813b 0x28600688231026 0x39e41d85490d45))) (q (q (w 0xd5427a8d5d0e21 0x384080c41901ce 0x14f4365809d0002 0x1be022800d00de) (w 0x40708d5b0fa1 0x34421804501e6 0x116037888910ee 0x1ccc2528303101d)) (q (w 0x3cc3fc838d0d2e 0x1be022801508e2 0x5f40fa82b50e31 0x124436a86c10dd2) (w 0x1ddc3ab823107e2 0x13fc0f283770ba6 0xcd427280ef09f2 0x204c1aa84c30f3a)))) (q (q (q (w 0x543db88190ff2 0x2314484898d001a 0xd8c291409d928a 0x1e541aa84c30dce) (w 0x5404284370ffa 0x1a844a288c5001a 0x16640e941378876 0x247c1aa860f0b9a)) (q (w 0x12943de86df1192 0x3a4084811b024e 0x46e00685d301de 0x8c41bf84a51091) (w 0x19f20a6c00d0eb2 0x13943a6876b0b06 0xac37484c90462 0xd5425384a51192))) (q (q (w 0x4dc261811b029a 0x25144628001013a 0x114037838d0e66 0x3a4093869480df) (w 0x1ba204ec5d301de 0x129c08dc2311306 0x1bc402809d0ec2 0x44c3aa406f802a)) (q (w 0x66c374880f0462 0x10dc400879505fa 0x1ccc00a87f9010a 0x1b5c21d8635071a) (w 0xdec3de409d8a7a 0x185c0cc41378f8a 0x34e410f800b06fe 0x42b2813700a6)))))) (q (q (q (q (q (w 0x38407780e901e6 0x14f436585d30116 0x5360228181001a 0x322422d8a070d81) (w 0x205c3ab85bd0462 0xe34386800d1026 0x3a4108813682b7 0x1d641af847482db)) (q (w 0x1b0c3ae4173801a 0x5b40b9837b0f3e 0x3cc000815b01de 0x14f4365809d029a) (w 0x2760378045001a 0x53600a80f31009 0x118c374839108b1 0xe541de85c908be))) (q (q (w 0xf4c08487831306 0x5440285d301c2 0x20fc43487c71036 0x1b2c21d86a1001a) (w 0x119a0adc53d0dae 0x130c135887506a2 0x56c3b0823107e2 0x177c0a6800112f6)) (q (w 0x3441f87c71036 0x114037809d10ba 0xdec5d28860808b 0x436586b5011e) (w 0x21dc079853d01de 0x11440481151086 0x33a022c00d002a 0x109a037c01501e6)))) (q (q (q (w 0x1e5440382fd094a 0x543fc80850986 0x3bc09382d2813b 0x12940a940cf8ba6) (w 0x34411881d09f6 0x130c26986b1019e 0x1d2a0a6c045013a 0xcc644846501c2)) (q (w 0x1c9c365809109f6 0xe3429e8173131a 0xb4a019c4d3128a 0x532048c12d08e6) (w 0x24406780010066 0x27426184d30d62 0x1d82037c04500de 0x33c048806f0236))) (q (q (w 0x27426184d30d62 0x3843c3406f808a 0x2224048837d057a 0x540378809022a) (w 0x1264252880e80df 0x1d43b54091802a 0x49c2e9872b0eae 0x156411882a90312)) (q (w 0x129c25288c90dd2 0x1d606886b10986 0x1ccc251847d0605 0x10ec1c6888b0d42) (w 0x24403a881f094a 0x1be022806f0986 0x200440383b90f29 0x1fe404287fd0986))))) (q (q (q (q (w 0x1d6037800d002a 0x844048c0ef05a5 0x1fdc2aa409d81d2 0x13ec07080f3102a) (w 0x2c2067c8231036 0xd3400580b18712 0x12b412e8113180a 0x90c32c40d18116)) (q (w 0x344464860f0237 0x3cc084812f143a 0x2742e980e101d2 0x5360798074824f) (w 0x90c4c18a110c1d 0x53400086590066 0xe3439380cf09a6 0x1d403780450986))) (q (q (w 0x1bfc118839a8067 0x18d435088c90056 0x1b5c1c687330876 0x3a4019402b8a7a) (w 0x33c04e84d3024e 0x114261838d0e4e 0x2dba019c07500de 0xadc1de860f0382)) (q (w 0x6741cb810f0732 0x2184444887f0dfe 0xdf4436881f1086 0x27401985950f4e) (w 0x1b5c21d86a1002a 0x1d400684c30a7a 0x247a019c04500de 0x16d436f86b50e4a)))) (q (q (q (w 0x12d41c185f101de 0x306c259847d069a 0x3a41e9821118c6 0xe3439984c3001a) (w 0xd24354813e824f 0x130c269827f095a 0x2ac477821c827f 0x384029805b1802)) (q (w 0x1d5a02dc08f0ba6 0x21fa015c2310056 0xac40f886104fa 0xaa4074818900b6) (w 0x23243748559043e 0x1142618127027e 0x10ec31a807500de 0x14f436b838d0e66))) (q (q (w 0x2015c033001a 0x1f143de8695051a 0xfa407786df01e6 0x34074821118c6) (w 0x11606b802a8067 0x16e0748d370121 0x34411807d0bf1 0x3f4289406f808a)) (q (w 0x3bc0aa81590d6a 0x232203ac0e91a6e 0x1d425e84a7094a 0x28f203ec0450056) (w 0x208c40d87f7102a 0x144c17e840e811f 0x23e04781278d5e 0x38404784e71111))))))) (q (q (q (q (q (q (w 0x3a416980f319c2 0x23e015804501de 0x263427e822b01fd 0x3cc02240ff928a) (w 0x14bc18b815e827f 0x128406c8d5701fe 0x144c4c689311212 0x277400689450d5e)) (q (w 0x4015806f0ce6 0x2634260406f827e 0x12f42e185211116 0x99c1bf89450d82) (w 0x21dc4448765092e 0x23c4ee806f103e 0x1be03e802b001a 0xaa43d780a31809))) (q (q (w 0xf4c35785131192 0x14c6a880ae811f 0x284c040821f041a 0x1e9c35a86e90732) (w 0x210c43b88610b2a 0x3cc000808f103e 0xac1e980ef01d2 0x2514484804500fa)) (q (w 0x1a2a022c00d00de 0x138c10a407d89c6 0x1d5c644807904c6 0x3fe00688131036) (w 0x260a09fc37118c5 0x1e4131821500fa 0xbf409f874d02e6 0xaa44ee898d01fe)))) (q (q (q (w 0x24c448484bd0ba2 0xac0378045128a 0xdfc25a888a80df 0x12f4037881f0b2a) (w 0xae015804513ba 0x8c430840459172 0x204c3ab8825103a 0x35c022406f801a)) (q (w 0x345c25a80c680fb 0xdac67080730ae2 0x19cc09380e9178e 0x263449880e10fee) (w 0x144c4a286bf0552 0x1f4015800d0a7a 0x1e1a06bc0450452 0x33843d380e10466))) (q (q (w 0x125c2b88266824f 0x207c006802b13ba 0x3bc09386b4829b 0x207c1c68697029a) (w 0x11406b8889022a 0x36c35740d780fa 0x25144c682290942 0x1d5c083881c81b7)) (q (w 0x4fc2b8804301b6 0x36428982a9011e 0x1afc01584e1002a 0x2514498898d0a7a) (w 0xe62021c04501ae 0x1d43d38861036a 0x10c40f814d07a6 0xac022807d01ae))))) (q (q (q (q (w 0x116c38880e68057 0x10e00b8113094a 0x81c201819b0331 0x24644a98043019e) (w 0x11dc36586d71156 0x384006853d0c4e 0x3a407782d3013a 0xac00d85d300b6)) (q (w 0x28740684043802a 0x46c16f404581c2 0x2fc48c80451192 0xb4c02d804308ee) (w 0x42426184d3013a 0xbc2e980e101d2 0x54015801b01de 0x30140a184888087))) (q (q (w 0x284c0298113095a 0x3bc169808101c2 0xa9c0d480aa808b 0x183c15482430b16) (w 0x1a5c022843f0396 0x38408480bf071a 0xb4c0408a1300a6 0x6c077802f01d2)) (q (w 0x10e02180150056 0x220c3c282bd1971 0x1d601a8274808b 0x27403ec0e10059) (w 0x10c01580150036 0x2ae070801a811f 0x1a2a05fc0150056 0x1e0c3a5877b09f6)))) (q (q (q (w 0x38413a40cf857a 0x34600a802b0036 0x311c424868b0ed5 0x263434b80a1099e) (w 0x2860068945071a 0x355a06bc0150155 0x25140508909019e 0x3400b80d101ae)) (q (w 0x23c02189dd0056 0x3a467082d28087 0x2862b88042811f 0xe2462580e905a5) (w 0x44c2568c050912 0x1fac02240cf81de 0x10ec24686970552 0x33c4648045871a))) (q (q (w 0x28405f822900c6 0xbc077808f1172 0x54015801b0086 0x1bc17f80448143) (w 0x2fc13a814b0ae2 0x10c05088b913ba 0x10e00a802b0036 0x3bc35a83ef024d)) (q (w 0x6c08a8889103e 0x3602037c0150056 0xac00d806f01c2 0x100a021c043002a) (w 0x284c084806f9286 0x2b2c00b80e9189a 0x10c07780e107a6 0x28601580150036)))))) (q (q (q (q (q (w 0x100c1af837b1305 0x1b2c00681cb00c6 0x5c1c686970a7a 0x14c0058d38817f) (w 0x174c04580e9025e 0xaa416182bf017e 0x3841e98acb0142 0x5400d804301de)) (q (w 0x3014056400b8056 0x17cc2fa81b708f6 0x301460080408117 0x14c04585a90a3a) (w 0x3a462680811426 0x3bc07083d31596 0x16a42f78d008083 0x25415084be80a7))) (q (q (w 0x2c02080530117 0x3840608acb005e 0x10c1e980150036 0x644509400b8056) (w 0x44c60987ae812b 0xaa404a8d468143 0xe3434b81cb0806 0x22e40708acb002e)) (q (w 0x28446480150036 0x5741f240ad87a6 0x72c34b88b301b2 0x10415480630452) (w 0x28446480ad0ae2 0x30400584e11172 0x5400d83d301c2 0xca005c02b0086)))) (q (q (q (w 0x5400d80338986 0x2b60b3814a80c7 0x277419880ff05fe 0x6c091813f0552) (w 0x24c44c6800b002a 0xe3434b89451212 0x129c03180430056 0x52a031c0430056)) (q (w 0xbdc2da81cb0952 0x58c08b80510116 0xaa401786cd0636 0x3a409f82bf0586) (w 0x48c6c080630066 0x6c021800b094e 0x95a045c0150056 0x52c00c82ff0a82))) (q (q (w 0xbc2698345009e 0x4fc1548c6307d2 0x3604031803313ba 0x6c02184a70246) (w 0xce00580150056 0x6c01980ef0115 0x2b2019c0150056 0x27741c68697099e)) (q (w 0xaa4091806d1172 0x6c021800b027e 0x18e019802b002a 0xf0422e88d70fb9) (w 0x52a045c15902c6 0xdac03984b511ae 0x2b4077808a815b 0x15c445c89dd0032))))) (q (q (q (q (w 0xb0c15f803300c6 0xfa460d842b027e 0x340748c63094e 0x48c0368d81005e) (w 0x2c00a801b0086 0x2c091802d0056 0x54015801b0086 0x1e12015c6710017)) (q (w 0xce40e87a50466 0x10e3b1836d0f49 0x18e3ac836d0f35 0x1ee0068d3d00f5) (w 0x4c504835f05d5 0x3bc0474013801a 0x409a80328117 0x2c0e48569074a))) (q (q (w 0x23243488824815b 0x344098817015a 0xf14056803a817f 0x342b483a50026) (w 0x1ccc05f86710afe 0xee005838d0d2e 0xaf410f891d0f19 0x156437486910482)) (q (w 0x300446483c90796 0x2a94338803b0976 0x16c1c6808b0e66 0x2c20484c5086e) (w 0x724000403b802a 0x4343d58369013e 0x22c01d882310ca 0x14f439986350dae)))) (q (q (q (w 0x10dc02d838d0876 0x2c00a8409098a 0x1ba415e80fa8077 0xec25288c90ab2) (w 0x2c283802b094e 0x129c113807e815b 0x2b441187690056 0x25cc262407f8076)) (q (w 0xe343ca873318a2 0x1fe4042880d086e 0x2b6005857f002a 0x2fe0068429050d) (w 0x33e3ab87f705a1 0x3461c686970495 0xaf424f8bbd0e95 0x12d41c6869701a2))) (q (q (w 0x2c0ec80d1819e 0xac1c686970076 0x207403c850881af 0x204c3ab88171036) (w 0xe7c3a540db801a 0x12c0e280e101f7 0x15a406d80630086 0x34079800101ae)) (q (w 0x2b4015803b0016 0x36e03f843b0cee 0x1d3207fc0e1019d 0x19dc1cf875d0732) (w 0x15c4021410d8876 0x3fc031810d038a 0xe3434b80db01ae 0x2b4015803b001a))))))))) (q (q (q (q (q (q (q (q (w 0x15a403d406380fe 0xec005843b0cee 0x357201dc02b00c6 0x39c20c871106aa) (w 0x2c0ec816680c7 0x1fc13d814a80ff 0x764077808f00da 0x5401d801b0016)) (q (w 0x1da40778d7080ff 0x76403f878b0292 0xec00d800b01d2 0x2ac01d407f802a) (w 0x34dc48f408f802a 0x232460085fd01d2 0xbc20481671a92 0xb400580150036))) (q (q (w 0x23e03f803b011e 0x6a055c5070059 0x27a056c01501de 0x1b5c31a878b0a0e) (w 0x14f421d81450e66 0x23c07287ab071a 0x2c01d807f015a 0x1dfc1bd87828077)) (q (w 0x1b2c200407f8ef6 0x113c005408f8a7a 0x342af409f8076 0x1e9206bc53d0d96) (w 0x31a43aa40db832a 0x1e5417e86e9044e 0x543fc801b086e 0x39e015809f0016)))) (q (q (q (w 0x17d42c0828504dd 0x1e8a08bc00b0d06 0x1a5c37387a101b6 0x36e4a286fd071a) (w 0x3408b845b011d 0xec3c9800a824f 0x340098812825f 0x4d6398803a8027)) (q (w 0x45c15480db01ad 0x15a4009834b026a 0x177c005857f0bf6 0x3cc0008945118a) (w 0x27c015812f01ce 0xaa409340d78076 0x406b88c90ab2 0xac04f812f01e6))) (q (q (w 0x1b6a06bc0e70076 0xb42018145012a 0x2b429e86cb00fe 0x5c091879301d2) (w 0xec00680e701ae 0x2c2b5809f0016 0x2c28382188077 0x1fe4042879505fa)) (q (w 0x8fc0004095802a 0xadc33c80ed017a 0x183c36581e7033a 0x43c29e86e90ab2) (w 0xbf404a88010732 0x203440280850f2a 0x543fc88030ffa 0x3ea000c03b001a))))) (q (q (q (q (w 0x2fc019804b038a 0x1a5c33b807b019e 0x16c253838d0876 0x42b486710a0e) (w 0x34403d40338016 0x1a5c0ec809d0116 0x15a421d8677071a 0x2c2025c0010016)) (q (w 0x196449780810e06 0x3cc204811305a6 0xec12e800b01de 0x10c0e2810c8103) (w 0x4c1c6869701fe 0x300407084888027 0x3a42628aa50102 0xac009840901da))) (q (q (w 0x134c00680330096 0x2c01d80010ad2 0x42b5800a8003 0x129c02d80aa8003) (w 0x54000801b0016 0x1d2c2df86128027 0x88c11082270cf2 0x13b402280b90656)) (q (w 0x19dc03d849309e6 0xe3421d87270e66 0x71400a801b002e 0x1b40a582ff0032) (w 0x76404e808b096a 0x54000801b0ad2 0x1f2019c00b0076 0xcc5f980e90102)))) (q (q (q (w 0x2c00a80010036 0x3846a440458026 0x5400d802f0812 0x401980451802) (w 0xcc03e800b0026 0x600a80010036 0x19c43aa82270dd1 0x1e5417e801b1596)) (q (w 0x1fe40058001089e 0x175c4074013802a 0x1e543fc803b0dba 0x20040058001089e) (w 0xd22009c0150026 0xec006806117e6 0x198a006c00b0002 0x89c31a81c50ebe))) (q (q (w 0x10ec021819d0442 0x2019c5590dd2 0x1d5a021c00b0f26 0x1ba415482270082) (w 0x4c2b4804f0ab2 0x34464803b0056 0x2c000844f0086 0xcc1548040808b)) (q (w 0x14c2dc40338ab2 0x1f42048041154a 0x134c0228033005e 0xac0098569002a) (w 0x10c00688c90076 0x15ac0058001089e 0x2e16a80018016 0x2006c25b0001)))))) (q (q (q (q (q (w 0xc4c000401384be 0xae0eb8000802b 0x2019c1df0001 0x4a4000403b89e2) (w 0x10e09280008083 0x2022c2e90001 0x484000404b8232 0x14e1768000809f)) (q (w 0x202dc2f10001 0xbbc000406185e6 0x1ee17a800080db 0x2040c1db0001) (w 0x754000408b84d2 0x27618a8000812b 0x204fc2e70001 0x27d400040ab92c2))) (q (q (w 0x2c65b88000815b 0x205cca6b0001 0x176400040bd8196 0x32e2988000817f) (w 0x2067c70b0001 0x2df400040d197de 0x36e607800081af 0x2073cc5b0001)) (q (w 0x185400040fb8e86 0x436637800081ff 0x2005c00b061d 0x1684000410f8d36) (w 0x4666b78000822f 0x2090cd670001 0xf6c000412399a2 0x49e6b48000824b)))) (q (q (q (w 0x2094c5ab0001 0x19a4000412f89de 0x50e4878000826b 0x20a4c5b10001) (w 0x172c000414b8492 0x4ae0958000829b 0x20a9c1a10001 0x634000415b8d92)) (q (w 0x57e5b3800082bb 0x20b6c4d50001 0x176c00041738e8a 0xf601e800082f7) (w 0x20bec8a70001 0x297400041818e02 0x17e02f80008313 0x20c6c2650001))) (q (q (w 0x25c000419583a2 0x65e5f18000812f 0x20ccc98f0001 0x77400041338266) (w 0x47608e80008337 0x20cec9570001 0x356400041a1868e 0x6160c280008353)) (q (w 0x20d5c3a30001 0x11d43aa4001835e 0x16bc2ee41af9012 0x1ff2066c5cf019a) (w 0x6d6402880111d6 0x6de41d884b10c1 0x1b20e0cd2b0e91 0xedc3de41c38486))))) (q (q (q (q (w 0x13c02181090156 0x4de09b8694838b 0x14fc4a1831110bd 0x20461540db81b6) (w 0x20401e81988103 0x73e212880e838f 0x1e54407830d0dfd 0x6d440341d1810a)) (q (w 0x4d40568562836b 0x4d61f781d0815b 0x16a0e1c2f70385 0x1b1a0eac2f70376) (w 0x66c35983af018a 0x476261811d0082 0x29c03180dd0f79 0xfa403980970126))) (q (q (w 0x66c2c784c50282 0x1b2c35f86b3003a 0x4740cd84c30a7a 0x1acc0db801d0322) (w 0x4742618945118a 0x10f421b41918336 0x74313819108b6 0x476338819b023a)) (q (w 0x1ef434a87050d69 0x2ffc03980930af2 0x130c020812d0282 0x4b60cd801d0d66) (w 0x66c0a0809301ed 0x4b6338812c8323 0x1a5435a80730e09 0x163c0a085790f7a)))) (q (q (q (w 0x20220dbc0dd01be 0xbdc19941d783e6 0x75c14c824300da 0x1a1c39381b70cda) (w 0x7421d838d0d42 0x76e33886b30336 0x58c0b281610d99 0x10c0cd80df03bb)) (q (w 0x46c2d241df809e 0x1c9c33681d70237 0x4740ef819b071a 0x13c26184d3025a) (w 0xb6a08ec67103b6 0x15f40b1816103b2 0x66c00e80dd036e 0x50404985c50ba6))) (q (q (w 0x18c02441618b1e 0x1b2c0b085e117fe 0x2e140a484d30a7a 0x163c0a080970126) (w 0x4740cd801d0b8a 0x14f420b82c08093 0x37c05586df0f7a 0x4240cd801d03be)) (q (w 0x1acc021804f0986 0x46a031c0490082 0x6c08084d30cda 0x13c261853d0d96) (w 0x124020811d0d66 0x1260cd801d00c6 0xabc3b381c30b49 0x6040dd81b500fe))))))) (q (q (q (q (q (q (w 0x1bf429e86cb003a 0x1acc0cd812d128a 0x1d9c0d740638986 0x1b2c0be82f700fe) (w 0x6dc2e980630a7a 0x66c00e86b3025a 0x1d2c1fb878480c7 0xabc3bd87870f06)) (q (w 0x642049c5a5059e 0x66c00e86b3036e 0x49410d80b8812f 0xd2404b808b017a) (w 0x4b40cd8063017e 0x18e02484c309a6 0x18a02dc32300b5 0x1d9c3bd40638ce2))) (q (q (w 0x250c05540978916 0x19a08dc10901be 0x20ec3ae83930a86 0x2c460886110be) (w 0xabc36081ef1286 0x1fc231845f0ece 0x1ebc05083e9011e 0x17ec29e86cb08ee)) (q (w 0x64c0dc8151048e 0x36c2b186890b6a 0x1b5c03481bb013e 0x1c7429b81090a7a) (w 0x1acc08d80410c4e 0x7402480630986 0x60a005c1950336 0x1bfc6468771043e)))) (q (q (q (w 0x2b417b80150ece 0x654005843b0d42 0x1b5c034804f0086 0x46c02081090a7a) (w 0x7403184c30d66 0xb3c52c400b8336 0x250c033c8670f3e 0x2a04fc43b0d42)) (q (w 0x1a408d809f0ce2 0x1b5c0258109003a 0x18c02086b30a7a 0x24a005c19b0986) (w 0x1d9a013c0270112 0x19c1db87851312 0x77c21d86a1012e 0x134c359800b0692))) (q (q (w 0x424020804b0092 0x2e0cd84c300c6 0x200440383b70ff9 0x42402086b30016) (w 0x702005c4c300c6 0x59c053845703aa 0x23c22d84c507d2 0x1ccc29e86bf003a)) (q (w 0x3140398451071a 0x5840a085e10186 0x4b4359800b0336 0x1ba031c4c309a6) (w 0x4240cd801d0236 0x9c003406f8096 0x11401d802d0aa6 0x77c05f86590486))))) (q (q (q (q (w 0x12c021804f00de 0x2c00d801d00c6 0x1acc02484d3025a 0x1e338819b0986) (w 0xdbc41c87bf0b2d 0x24bc1b4829101ea 0x1a005c53d0dae 0x6a2013c07b0102)) (q (w 0x1c07780270b1e 0x10c0278090804f 0x240a022c007004e 0x2efa024c0ab035a) (w 0x14f436580ef026e 0x9c021804f0d66 0x71c26184d3031a 0x22e4003819b008a))) (q (q (w 0x91c1558296800f 0x10741e987a2804f 0x2ea022c00702ee 0x142c305819f037e) (w 0x1be27c858880c7 0x2064a289310425 0xc82044c45306b9 0x68c05b40838106)) (q (w 0x11b4106813b0d82 0x189c4f48cf30e3a 0x5dc0138083037e 0xa6a041c43b0d0e) (w 0x85411480630562 0x1a1c33b80270106 0x27a467983730876 0x9e0bb83210c4e)))) (q (q (q (w 0x18e161818702f5 0x20e15b83070665 0x164a00ac0150d71 0x131c43640938aba) (w 0x170204bc4db09ba 0x5ec2bd818f02d2 0x5340068604814f 0x2b8c1a1400d80be)) (q (w 0x55c0c040ab86ae 0x5040118098815b 0x49c5598770816f 0x2ee02780430162) (w 0x1b613680d300d9 0x2406580051709 0x5f2036c00700da 0x5403640bf85ee))) (q (q (w 0x32e186811e80db 0x604136816b03c1 0x2fc37440db8252 0x1e1c196876c817f) (w 0x3d638382af0f1a 0x46e0ab815900c1 0x46405886ad024d 0xbdc0dd80ce8163)) (q (w 0x1a8433b869f0426 0x1dcc01f8694819f 0x56c056403f8ad6 0x4765c28128815b) (w 0x1c2061c0c30251 0x3c08d8071844e 0xd54044411b800e 0x1dbc26480268113)))))) (q (q (q (q (q (w 0x9e3c087850f06 0x43e095810f0d8d 0x1a5208fc0570301 0x1ef43da83c107f2) (w 0x21e0438140824b 0x2b208fc11f01b5 0x1ea096c0f301d6 0x3140af8b850a72)) (q (w 0x3160968179015a 0x4de0d48c2b00f5 0x3160968179018a 0x117c20b80ab03a5) (w 0x23c4cc807f1926 0x121c10b85370ae2 0x1b2c36b86770e3a 0x2d429e843b0c4e))) (q (q (w 0x1cc03d81bb003a 0x4b40038141170a 0x1fe0ad80ad018a 0x2ae0f1856913b9) (w 0x1ea05aca13026d 0x4b60d480c582ae 0x57417b85690979 0x3a405a8007025a)) (q (w 0x277405f407f80fe 0x1fe2b9807e816b 0x16cc28b823b0365 0x11c4036841f039a) (w 0xa6a036c1c9000e 0x6d418280bf883a 0x1bec11a89dd0ad6 0x10ec23b86a10d0e)))) (q (q (q (w 0x254252806d0cda 0x45c0e481810376 0x1b602a800700fe 0x58c0ab816500b5) (w 0x1a8407a405b9426 0x2564ee843b026a 0x6c43b54117800e 0xaa4096c63d0ab2)) (q (w 0x15ac0c5863e826f 0x1b402d8471022e 0x45c336812c822f 0x16e036800700b6) (w 0x1fc02d811f0171 0x3d40e8405b800e 0x142c19d406d93ba 0x4b4330822703a2))) (q (q (w 0x3da08bc43b0d42 0x24061405b80b6 0x16e03f805b000e 0x55407e858500c1) (w 0x30e02d81a902ae 0x6941fe809308f9 0x5ec051896f0a32 0x1c03182c30a5e)) (q (w 0x36069800c80c7 0x215c3ad81390ef9 0x15ac25281010127 0x18c29e86cb001a) (w 0x3650980070296 0x1d040dd803d00c1 0xbdc154817b02de 0x28e4ee84bd0d82))))) (q (q (q (q (w 0x113c2b58137014d 0x432051c0070146 0x81c46380510376 0xbdc14984250616) (w 0x31c445405184f2 0x138408040a79092 0xbdc09980a700a2 0x12f43608093012e)) (q (w 0x1afc50989dd01b2 0x10ec33b853d0d96 0x146079838d0e1a 0x89c3a582bd0ed1) (w 0x1c9c1ba812d084a 0x310c03540c7871a 0x129c063878d1122 0x24c2b581010126))) (q (q (w 0x28c29e86cb00a2 0x3cc0618a13001a 0x3a4003807f00b6 0x67408d400d80b6) (w 0x2d2028c00d05b2 0x3400382d90ada 0x2ac003400d80a2 0x6040dd8571010e)) (q (w 0x36c2b9800d000a 0x340028003000e 0x47a001c00d01de 0x50406e80df015a) (w 0xe001800701c2 0x2192002c107116d 0x36400877f0752 0x15a403b82290101)))) (q (q (q (w 0x1cc003807b0376 0x5040118a13170a 0x1c5098b850252 0x16e0a0802300a3) (w 0x15a410180750acd 0x26401980590c66 0x16c0a08023000e 0xce2b9800301ae)) (q (w 0xb40e582a9027d 0xbdc21d86a11b02 0xbc5e2803d00c2 0x1c011809900ae) (w 0xf6001814100b6 0x2f1401e844f00f9 0x50400380230132 0xf6001802f00b6))) (q (q (w 0x5bc2a0806f09ed 0xf1c00c8275014e 0x15ac0398d8113ba 0xf40808419069e) (w 0x16c017810f09ae 0x14f436586bf0282 0xe34386843b0cee 0xc00b8033000e)) (q (w 0xc070811e8007 0x8c00380990012 0xe019805b0282 0xcc001819d0239) (w 0xe00381410046 0x55c0b2832300a5 0x12c021815902c6 0x1af2004c003009e)))))))) (q (q (q (q (q (w 0x23c22d84c50812 0x2407780f1003a 0x12c2b880a11802 0x2c200cc0030082) (w 0x10c003856905a6 0x32011c003009e 0x104089845b1272 0x3bc078801d0006)) (q (w 0x15a447a833e8067 0x3bc33680330a26 0xc02580070046 0x250c00b40198032) (w 0x12c08480190806 0x14a00cc0030082 0x5640ab800f00e2 0xc0278043000e))) (q (q (w 0x11f4595840a8047 0x31042b483bf0c66 0xc02180410f5e 0xac0c280aa8067) (w 0x15c400380330376 0xce016806c8057 0x1c21d86a10ad2 0x12c01680230056)) (q (w 0x8c07780190006 0x64001804b005a 0x10ec35080328057 0x1c2b485d08067) (w 0x64001804b005a 0x222201ec02b0cda 0x3cc25b80931aae 0x1afc38684bd0ba2)))) (q (q (q (w 0x15c42b4853d071a 0x148400385fb007a 0x64001804b005a 0x1094221403d8056) (w 0xb44ee8207025a 0xac01e85690096 0x6600180070032 0x3d407880690039)) (q (w 0x10ec36b86a10176 0x424020804b0a7a 0x5c1b484028057 0x7404f8436807b) (w 0x10242b5893d098a 0x14f436b803d0056 0x12c0208c010212 0x1660e286de80af))) (q (q (w 0x1c050805701de 0x64001804f0086 0x3c40058d2680af 0xbdc02981bb0102) (w 0x441368097097a 0x4244ee80bb002a 0x12c02b802d009e 0xe34386843b0d42)) (q (w 0x1c00c80030082 0xfc09289028017 0xabc05f40118dbe 0x740348027060a) (w 0x2c2b5801101e2 0x12c02b802d0bf6 0x1b5c21d86870d42 0x10402780190a7a))))) (q (q (w 0x1c00181090086 0xc14126801c8017 0x19841138135013e 0x1a84005812d00da) (w 0x1c02081090876 0xc0258057005a 0x3c07e87508017 0x39c0c281550ee2)) (w 0x13c021806300be 0x15c00380190006 0x118016 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120410953040010),(1,1261683),(2,500951145502347229560335446381924788330513),(3,46),(4,16912531571),(5,1121509569127972979),(6,74961444416261848979685463),(7,657604719695413264),(8,1139547608748064883),(9,12148170866),(11,704545),(12,129206441934963),(13,12214255649),(14,14362787926),(15,1121515066619011186),(16,74962256289203565623631904),(17,79173830729760),(18,833264348562579503),(20,9335174026262545555570),(21,41875550224947931177952776137547833376),(22,85772108693537),(23,1761313),(25,76171181892617922881388591),(26,139098489511969),(27,8855473083357954695207),(28,1116978479159509025),(29,98415552807026),(30,104580126879726673447886874),(32,1794203),(33,1269899),(34,75264118592969943887872016),(35,136905372590233),(36,57493857431445468206970034344101306394),(37,1286299),(38,596752993288739498590337114226),(39,1269907),(40,10335953030),(41,12617924778),(42,14429650968),(43,1121509567114649715),(44,8634004053241258655878),(46,119310971953307),(48,103366039781530),(50,139104395567159),(51,792357795512762158821604253728),(61,11946770586),(65,1441218404769071133),(66,12215099446),(67,10335953031),(68,886468442723354571917809344559),(69,12013690994),(72,136351723962506),(74,623994322064326024244335337504),(76,7600707155339020124207),(78,12684992669),(80,16980582545),(83,61151262878705704721993241784654725167),(84,136901345615986),(88,74962256073002742742114336),(91,927826195298467887),(92,1286286),(94,93468824330354),(96,1080949682677350433),(98,801725405866311814),(100,14363025563),(101,4612194984012307234845),(102,9298276030116714438770),(103,130874300156121042271862798),(104,1540235),(106,7748177509190992330807),(107,1540250),(114,1139547055636545569),(118,119861197521010),(122,792357796324418898062475649056),(125,129207314825355),(126,100617260679225),(127,136903292002418),(129,3800385093794521276433),(130,129207247757426),(131,911224825362320089969479507985),(133,569518312129205122825842196513),(136,9335174016363585175666),(137,16980312209),(138,16107331696),(139,5111736727550173083004097102348302),(140,136349844815992),(144,10402971676),(145,1540253),(147,131951798304880),(149,1053962723153567791),(150,9297861653860079493152),(151,8633769856713981050927),(152,1139542656851771425),(154,1135007165279764512),(155,9297992264852248584224),(158,75264266175962172908306448),(161,15772041355),(166,1053945678844493871),(167,792356587398950580700332810272),(169,16174719090),(170,91819019944070),(171,94018043199622),(172,98416089710726),(174,15772123275),(177,95117554827398),(178,99515601338502),(182,1499250),(185,139103456174248),(189,136901547188390),(191,463918595677175822),(196,14698381490),(203,2072733),(204,14698299562),(206,1695883),(208,136901480063111),(211,36574175471412439178207279),(213,131955824672880),(222,139104932913266),(226,113260100632683),(228,16980304017),(229,1441214007192518703),(231,9297978697971830882333),(236,16174522521),(238,8043744266731232739442),(251,1053928084376207393),(260,8855473083357954768943),(286,8855234372788240302127),(314,139098422640673),(326,3948067152569081397327),(337,1139547609419292786),(356,9298275986130812846194),(364,13892796561),(399,11807033199947459985440),(408,175925887434800),(412,4612194984014521802769),(416,74962256181103973447884832),(454,413),(466,16979796113),(469,1558330690402738255),(477,963221926005094775713949827087),(488,11806461172968749006865),(489,16711393425),(494,1504246261309063182),(497,9335174026812032729202),(508,32342566095827116572925966),(513,981870490875019297),(526,8486322008206566809616),(528,120410953375858),(529,16980517080),(535,517972787999858726),(541,432),(547,66528238829624),(551,16712081565),(564,4612194984014454693905),(565,34155954825249060334985233),(576,6125881981042939786662924838977583),(581,1135020366264647741),(582,4026990640),(617,15705358563),(640,16980517017),(641,9335174024062515658866),(643,16175030425),(649,62126165450784),(653,134705409581170),(654,139104933027954),(659,1135033560404377661),(663,1080992568866095151),(670,428),(684,4026990624),(688,1085495067303846033),(689,9335151511563211866284),(707,1053936882281472047),(722,3758546994),(726,9298276030116244635762),(727,15168348274),(732,9003029041347177382002),(736,9298280537012527595635),(744,1080943079164600352),(752,819739804778512417),(768,1139547610761625714),(787,420),(798,30789479956497),(801,3481873),(805,1139547609419415666),(815,3219821),(816,819738704729284624),(822,136351656902713),(823,16711811276),(827,3547439),(835,3547447),(848,3547457),(855,62126433886240),(858,1080944184179867760),(863,3514703),(864,3758489632),(870,8043744285425212391538),(874,1657386792527716369),(875,3514715),(879,1053922586415644778),(885,96723215973965194959642656),(892,13893189777),(909,1117021357562339383),(911,299615645461887276137289482254),(920,16980582617),(922,9335151511563211866289),(924,16980582641),(936,30789479899153),(990,927821796849270862),(1008,13577366650333239574575),(1010,68727597850653),(1098,13429788191944845393964),(1104,2941249),(1113,3383599),(1115,1117024661197946937),(1125,1116992772810154000),(1133,1441214006924009504),(1146,1135039057962598461),(1147,1135026966757605521),(1156,3481935),(1160,3449143),(1167,1134987379708313724),(1170,16980312271),(1174,16980238489),(1176,3481903),(1185,63228026216474),(1186,424),(1187,3449175),(1196,819739253143093302),(1203,3383631),(1220,1135035759427665981),(1222,3481969),(1250,176475374805042),(1262,131951059410991),(1264,1711436585461702716),(1268,3449191),(1289,10335953035),(1293,1769677),(1294,136353804820632),(1310,36574175471422334782791712),(1324,1441220603993653277),(1362,1745104),(1381,16711901329),(1440,1121523315305160857),(1456,14315123789751940145186),(1462,981904030141407378),(1498,16711803037),(1506,117659959230603),(1515,16980582607),(1516,119861130453138),(1529,1974499),(1536,138553096478876),(1538,14228791441),(1544,1558304301049831450),(1547,9150548930945954291766),(1549,1080981022584717456),(1567,108202698242195238399959087),(1604,1657386792259280913),(1609,8486430115490425069607),(1615,1117005969499996217),(1616,9150620988537844391975),(1626,16711614617),(1653,14497210513),(1700,1117010369292337304),(1712,36574175471422334178689049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3c48f8469024d 0x10c09086df0f7a 0x5600180ef009e 0x9e027804300b1) (w 0x213a01fc0190006 0x217202cc851085e 0x1644a1885f085e 0x3cc2e0816f09f2)) (q (w 0x68409682a902f6 0x15ac02580410212 0x2c0088015007e 0xc0258057005a) (w 0x32005c0070032 0x122006c01d1286 0x14f436b800d01de 0x13c02181090392))) (q (q (w 0x2c00c80030082 0x352407881c48023 0x156420489891802 0x14f436b803d0056) (w 0x10402581090cda 0x10c00380110122 0x2c00c8003009e 0x1d64608875c8023)) (q (w 0x14f436b863d0ec6 0x6402081090cda 0x44016800b000e 0x18f2005c0030096) (w 0x5640aa800f01fa 0xb40278043000e 0x5607780030096 0x22005c0110016)))) (q (q (q (w 0x37c011400981be 0x2400583a5006a 0x1446540098016 0x27740a783410d82) (w 0x19dc350853d0d7e 0x161c6870d0876 0x22005c5730011 0x2f5c00440118ada)) (q (w 0x4240e4800c8033 0xc7a006c0030082 0x1a84006802d13ba 0x6402580070876) (w 0xfec02e400d8006 0x3400a8ceb0033 0x3600480030022 0x12c02088f70065))) (q (q (w 0xec41e180ae8023 0x3bc37c83fb047a 0x1040218007011a 0x540048003009e) (w 0xc003800b0022 0x242b6800d0012 0xfa419c86de8017 0x13140938573001e)) (q (w 0x104242804711ee 0x24b4027891f0096 0x2c06f81210086 0x247a006c0030012) (w 0x10c496804f0fca 0x37c00681190242 0xe00180090016 0x3fc29980c900c1))))) (q (q (q (q (w 0x5cc165860d0026 0xf8c28e864b0546 0x1dec15787fc8013 0xabc04487828017) (w 0x27a44a38911000e 0x21452c8794801b 0x1543be400f901e 0x2006c2af001a)) (q (w 0x3ac07d80f102ae 0x8400340018842 0x4e00180ec8023 0x2600187310011) (w 0x2a00ac5130411 0x189c00a800d801a 0x8e00385690ae2 0x1d440a280450535))) (q (q (w 0xae21d8687000e 0x1d2c18683d30ed9 0x1e1c3c1846b0396 0x1c015877b0f1a) (w 0x341c68697002e 0x8c01780090c4e 0x4d2006c5690ae2 0x8e00d80030a06)) (q (w 0x8a401180090269 0x15a4006801b1012 0x3da004c0070ae2 0x15c4010400d810e) (w 0x8e0048569000e 0x1e6c015c355034d 0x48c00b81450f46 0x72c14d82f71942)))) (q (q (q (w 0x10ec10486970d0e 0x30fa019c007071a 0x1e0c31384fb13d2 0xcc3bd878b0f0e) (w 0x15a400380170cda 0x8e00480230ae2 0x28f4019c5691011 0x6c0038001182e)) (q (w 0xc2b88805101a 0x35840768c168003 0x1dd400d8003000e 0x20140008033101a) (w 0x2433680230ae2 0x178425280948003 0x10400380010256 0x40a004c4a71596))) (q (q (w 0xabc3308783044e 0x15ac39c812d0016 0x409585e10012 0x129c5658041000e) (w 0x1c5c3f0880e8013 0x202406783f1094a 0x1d5403c8227100e 0x8e00387fd1596)) (q (w 0x89c0118739039d 0x129c00487950eaa 0x409585e11596 0x12004c041000e) (w 0x10400680090bc2 0x8e00380010256 0x8c019c5130355 0x409585e10006)))))) (q (q (q (q (q (w 0x243368041000e 0x334006812c8047 0x15ac25384d3094a 0x1784004866d0046) (w 0x400180410256 0x6f42974009800e 0x4a006c003000e 0x2f1405b40138012)) (q (w 0x3d402583d30047 0x34009838d0d2e 0x9d2006c0070002 0xeac06b40358142) (w 0xf617b848b1312 0xabc09e89e10f19 0x8a401e848d0552 0x26c1e984030182))) (q (q (w 0x1b5c1c687330006 0x3400480350a7a 0x8a01ac0070002 0xbc01a802d0096) (w 0x6f2006c007001a 0x32c40740238006 0x2143ca88090046 0x14bc006801b100e)) (q (w 0x132006c0070002 0xf242f585930ac2 0x16bc33784c50b72 0x54c5f9840901da) (w 0x1e433040358006 0xb408b812d0016 0x113c2b58739006a 0x2e0048007001a)))) (q (q (q (w 0x3600380030065 0x4544448bd901a9 0xce00380030a26 0xca01fc5131011) (w 0x144c3c3888908ca 0x1c006801d007e 0x36005866d0012 0x183439a82050165)) (q (w 0x12342da82f70ac6 0x116c1c48229088e 0x44c09880e5069a 0x9d40cb8a1d180a) (w 0x19b40038001095a 0xce005800d005e 0xbdc091803d0805 0x1b5c1c686970396))) (q (q (w 0x178201fc0070a7a 0x11608a80c10096 0x40068033007e 0x36005866d0012) (w 0x1940a682430b49 0xeec5b04033800e 0xe5c041817f051a 0x20343ca8801100a)) (q (w 0x1ecc40187fd100e 0x1b5c17b81230066 0x14f436085590d2e 0x4009801d071a) (w 0x15ac3368009000e 0x19a009c00b001a 0xbdc0078123007a 0x14f42ac86970dae))))) (q (q (q (q (w 0x240008013071a 0x16e2007c00b0cda 0x39422385b5095a 0x24211819708b6) (w 0x15ac269800b0cda 0xbc000800d0006 0x10246a44013801e 0xce017802d1802)) (q (w 0x2742f085870179 0xcc02580b90246 0x2c006800f0026 0xc00380010012) (w 0x4001816c8003 0x5040fd85868003 0x2602081990312 0x2005c5770001))) (q (q (w 0xc014400d8ae6 0x15b45da80f4801f 0x4007838d0d2e 0x4e0058007001a) (w 0x4c40482290269 0xc2b6800702da 0x34000800b001e 0x19b400a8006801f)) (q (w 0xc0b6800b001e 0xb62005c0010ada 0x65c492802d0032 0x23da007c0010016) (w 0x2c5da802d1596 0x1782009c00f0002 0x1c02080090116 0x34005800302da)))) (q (q (q (w 0x48c47b802c801b 0x3400780010016 0x72c2b68044801b 0xe3434b800d05ee) (w 0x5b400580130cda 0x600180070002 0x4440b9855b0c01 0x4001801f0546)) (q (w 0x1c7a005c00307c6 0x1214005400d87e2 0xbdc06b400b8002 0x37c00386af004e) (w 0x284c35a400f8002 0x4e06e80df024e 0x37c0138a13025d 0x560008003000e))) (q (q (w 0xc021804103b9 0x4e00980008033 0x14200fc0e30001 0x37406f801f0032) (w 0xec062401f8002 0xa6465812c804f 0x8c39c800b0a5d 0xc082400b800e)) (q (w 0xd5445084e88047 0x1d643b084fb11b6 0x1da43b288cb083a 0x22242358846805b) (w 0x37c00c403390f6 0xf600080dd0282 0xc444a865f0c75 0x7b41ee80a50722))))))) (q (q (q (q (q (w 0x322436a83f10a0a 0xdc649817502e2 0x190c24082150426 0x1a744598967131a) (w 0x1c01983d10d2e 0x2012018c00101f2 0x2564404880d001a 0x17ec4ee802d0062)) (q (w 0x14840058007074a 0xf4039801d0ae2 0x449684a50046 0x15ac002400d8ad2) (w 0x2c1d2800d000e 0x82006c001125a 0x24b4005800d0a02 0x1742006c001000e))) (q (q (w 0x15a465a801f0552 0x15c400880070002 0x3c00940118ad2 0x32d42b582a90ba2) (w 0x3e00380110002 0x37c16480b11425 0x406e8003000e 0x440038005001a)) (q (w 0x1a002c56b001e 0x3e00280110a5e 0x1c65a8035026d 0x4e000850703b2) (w 0x149c4c483f90269 0x1bac64f822700f2 0x4c00a812d0052 0x3b400e843b0d42)))) (q (q (q (w 0x14007850703b2 0x400180070022 0x12c1914005801a 0x58c0b2807b00a6) (w 0x37c0ce803b02ae 0xc0068005001f 0x14a002c00101ba 0x37c00181570076)) (q (w 0xac424682f701a2 0x374003856b13ba 0x41d280050036 0x90c4e28330801b) (w 0x2640ae814305ee 0x11ac3cd4011800e 0x5c0a387a70f46 0x1d6401587608027))) (q (q (w 0xe9400b80130eca 0x1c00682b10002 0x2c0cb80e50036 0x2e0008501000a) (w 0x50428d802509ed 0xc00380410012 0x12ec04e81228013 0xde42f880090d9a)) (q (w 0x13142058c1b0a22 0x2a465a8b411436 0x260018001090a 0x122c18681070e99) (w 0x7dc158848d11ea 0x242449880a70072 0x1c6a006c945131a 0x22dc64f88cb020e))))) (q (q (q (w 0x3409182f7091a 0x25144c689311212 0x15c400a89dd0012 0x2c002801b005e) (w 0x284c0134009800e 0x37400180df0032 0x42006c02f0002 0x465a82a901be)) (q (w 0x4e017803d0036 0x4446582b10065 0xbc01e801301be 0x24000801b002e) (w 0x1c002800d13ba 0x1e00380090a5e 0x2db42d640098ad2 0xfa42628aa5090a))) (q (w 0x2426981f70216 0x1c28381d90ad6 0x374001800b001a 0x16002802f0002) (w 0x374002892d001d 0x407080010006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h75 h79 h80 h95 h96 h97 h110 h111 h112 h114 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4040,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),Z2053,(R Z3199 u61 61)⟩,⟨⟨(R u79 Z328 79),Z4159,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1316 82),(R u112 Z2266 112),Z3572⟩,⟨(R u75 Z595 75),Z1507,Z2655,Z3810⟩,⟨Z948,(R u98 Z1836 98),Z2871,Z3932⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1184 32),Z2102,Z3318⟩,⟨Z373,(R u75 Z1370 75),(R u112 (R u110 Z2356 110) 112),Z3619⟩,⟨(R u79 Z656 79),(R Z1550 u96 96),Z2700,Z3847⟩,⟨(R u18 Z984 18),Z1880,(R (R Z2935 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4109,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1233 u96 96),(R u98 Z2157 98),Z3384⟩,⟨(R u75 (R u65 Z443 65) 75),Z1428,(R u63 Z2399 63),Z3688⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2755,Z3882⟩,⟨Z1032,(R u110 (R u98 Z1936 98) 110),Z2984,Z3996⟩⟩,⟨⟨⟨Z244,Z4129,Z244,Z244⟩,Z1271,Z2231,Z3501⟩,⟨(R u79 (R u75 Z544 75) 79),(R (R Z1471 u31 31) u61 61),Z2594,Z3769⟩,⟨(R u82 Z901 82),Z1780,Z2795,Z3912⟩,⟨Z1072,(R Z1984 u55 55),Z3086,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R u112 Z2057 112),(R u110 Z3222 110)⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,(R u82 Z1329 82),Z2273,Z3589⟩,⟨Z618,(R u32 Z1513 32),Z2670,Z3817⟩,⟨Z960,(R u98 Z1840 98),(R Z2881 u55 55),Z3937⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4081,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u32 Z1191 32),(R Z2111 u97 97),Z3325⟩,⟨Z398,Z1394,(R u110 Z2363 110),Z3639⟩,⟨(R u79 Z660 79),(R u32 Z1620 32),(R (R Z2721 u55 55) u61 61),Z3859⟩,⟨(R u82 Z999 82),Z1898,Z2948,Z3958⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1241,Z2171,Z3434⟩,⟨(R u65 Z450 65),Z1440,Z2499,Z3721⟩,⟨(R u32 Z794 32),(R u98 Z1736 98),Z2762,Z3886⟩,⟨Z1043,(R u110 (R u98 Z1948 98) 110),Z2992,Z4006⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4141,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1280,(R u112 Z2250 112),Z3521⟩,⟨(R u79 (R u75 Z550 75) 79),Z1490,(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),(R u127 (R u119 Z2834 119) 127),Z3916⟩,⟨(R u18 Z1081 18),Z2011,(R Z3096 u59 59),Z4024⟩⟩⟩,⟨⟨⟨⟨Z88,Z4051,Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),Z2067,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u79 Z341 79),Z4167,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1337,(R (R Z2297 u46 46) u61 61),Z3596⟩,⟨Z637,Z1532,Z2681,Z3828⟩,⟨Z967,Z1854,Z2904,Z3942⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4095,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 Z1202 32),Z2117,Z3335⟩,⟨(R Z404 u80 80),(R u32 Z1401 32),(R u112 (R u110 Z2369 110) 112),Z3668⟩,⟨Z671,(R u32 (R Z1628 u31 31) 32),(R u119 Z2730 119),Z3868⟩,⟨(R u82 Z1009 82),(R Z1903 u97 97),(R (R Z2961 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4119,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1248,(R (R Z2195 u11 11) u59 59),Z3473⟩,⟨Z472,(R Z1445 u96 96),Z2525,Z3735⟩,⟨(R u18 (R u1 Z838 1) 18),Z1751,Z2769,Z3899⟩,⟨Z1051,Z1963,Z2998,Z4010⟩⟩,⟨⟨⟨Z287,Z4149,Z287,Z287⟩,Z1287,(R u112 Z2255 112),Z3539⟩,⟨(R u79 (R u75 Z556 75) 79),(R (R Z1497 u95 95) u125 125),(R u119 Z2626 119),Z3792⟩,⟨Z922,(R u34 Z1800 34),(R u127 (R u119 Z2843 119) 127),Z3921⟩,⟨(R u18 Z1089 18),Z2021,(R (R Z3118 u123 123) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R Z113 u11 11),Z4057,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u119 Z1168 119),Z2077,(R u63 Z3269 63)⟩,⟨Z349,(R (R (R Z1364 u11 11) u31 31) u59 59),(R u110 Z2307 110),Z3615⟩,⟨(R u79 Z647 79),Z1536,Z2691,Z3833⟩,⟨(R u18 Z973 18),Z1867,Z2922,Z3947⟩⟩,⟨⟨⟨Z187,Z4103,Z187,Z187⟩,Z1227,(R u98 Z2145 98),Z3349⟩,⟨(R u1 Z423 1),(R u32 Z1411 32),(R u110 Z2375 110),Z3682⟩,⟨(R u110 Z716 110),(R u32 Z1632 32),(R u119 Z2742 119),Z3877⟩,⟨Z1021,(R u34 Z1917 34),Z2969,Z3986⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4123,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1260,(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨(R Z509 u66 66),Z1453,(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,Z2787,Z3906⟩,⟨Z1059,(R Z1979 u55 55),(R Z3015 u114 114),Z4014⟩⟩,⟨⟨⟨Z310,Z4155,Z310,Z310⟩,(R u18 Z1299 18),Z2259,Z3553⟩,⟨Z565,(R u32 Z1501 32),Z2647,Z3801⟩,⟨Z936,(R u98 Z1826 98),(R u127 (R u119 Z2850 119) 127),Z3926⟩,⟨(R u82 Z1103 82),(R u112 Z2045 112),(R Z3123 u128 128),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),(R u112 Z2054 112),(R (R Z3200 u46 46) u61 61)⟩,⟨⟨Z329,Z4160,Z329,Z329⟩,(R u82 Z1319 82),(R u112 Z2267 112),Z3575⟩,⟨(R u75 Z599 75),Z1509,Z2656,Z3811⟩,⟨Z949,(R u98 Z1837 98),Z2872,Z3934⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4063,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u32 Z1187 32),Z2103,Z3319⟩,⟨Z377,(R u75 Z1375 75),(R u112 (R u110 Z2357 110) 112),Z3620⟩,⟨(R u79 Z657 79),(R Z1552 u96 96),Z2707,Z3849⟩,⟨(R u18 Z985 18),Z1882,(R (R Z2938 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨Z194,Z4110,Z194,Z194⟩,Z1235,(R u110 (R u98 Z2160 98) 110),Z3395⟩,⟨(R u75 (R u65 Z446 65) 75),Z1429,(R u112 (R u110 Z2472 110) 112),Z3716⟩,⟨Z788,(R u34 Z1719 34),Z2756,Z3883⟩,⟨Z1037,(R u98 Z1938 98),Z2989,Z3997⟩⟩,⟨⟨⟨Z249,Z4130,Z249,Z249⟩,Z1273,Z2232,Z3505⟩,⟨(R u79 (R u75 Z545 75) 79),(R (R Z1473 u31 31) u61 61),Z2604,Z3773⟩,⟨(R u82 Z902 82),Z1782,(R Z2802 u114 114),Z3913⟩,⟨Z1075,(R u119 Z1990 119),(R Z3092 u59 59),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4047,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1130,Z2060,(R u110 Z3223 110)⟩,⟨⟨(R u79 Z334 79),Z4164,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1331 82),Z2276,Z3591⟩,⟨Z625,(R u32 Z1515 32),Z2671,Z3823⟩,⟨Z963,(R u98 Z1841 98),(R Z2883 u55 55),Z3938⟩⟩,⟨⟨⟨Z146,Z4083,Z146,Z146⟩,Z1192,(R Z2112 u97 97),Z3327⟩,⟨(R Z400 u80 80),(R u32 Z1395 32),(R u110 Z2365 110),Z3641⟩,⟨Z663,(R u32 Z1623 32),(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨(R u82 Z1000 82),(R Z1899 u97 97),Z2958,Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,Z2175,Z3437⟩,⟨(R u65 Z452 65),(R Z1441 u96 96),Z2511,Z3722⟩,⟨(R (R Z799 u15 15) u48 48),(R u98 Z1739 98),Z2763,Z3895⟩,⟨Z1044,(R u110 (R u98 Z1949 98) 110),Z2994,Z4007⟩⟩,⟨⟨⟨Z275,Z4143,Z275,Z275⟩,Z1282,Z2252,Z3524⟩,⟨(R u79 (R u75 Z551 75) 79),(R Z1494 u95 95),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),(R u127 (R u119 Z2837 119) 127),Z3917⟩,⟨(R u18 Z1082 18),Z2014,Z3111,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4053,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1153 u31 31) u55 55),Z2070,(R u63 Z3265 63)⟩,⟨(R u79 Z343 79),Z1341,(R (R Z2299 u46 46) u61 61),Z3602⟩,⟨Z638,Z1533,Z2682,Z3829⟩,⟨Z970,Z1855,(R Z2911 u128 128),Z3943⟩⟩,⟨⟨⟨Z172,Z4097,Z172,Z172⟩,Z1211,(R u34 Z2119 34),Z3337⟩,⟨(R Z405 u80 80),Z1404,(R u112 (R u110 Z2370 110) 112),Z3670⟩,⟨Z674,(R u32 (R Z1629 u31 31) 32),Z2733,Z3873⟩,⟨(R u82 Z1010 82),Z1905,(R (R Z2964 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4120,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1251,(R (R Z2196 u11 11) u59 59),Z3488⟩,⟨Z475,(R Z1446 u96 96),(R (R Z2537 u97 97) u114 114),Z3737⟩,⟨(R u18 (R u1 Z840 1) 18),Z1752,Z2776,Z3900⟩,⟨Z1052,Z1967,Z3003,Z4011⟩⟩,⟨⟨⟨Z300,Z4151,Z300,Z300⟩,(R u18 Z1290 18),(R u112 Z2256 112),Z3540⟩,⟨(R u79 (R u75 Z557 75) 79),(R Z1498 u125 125),(R u119 Z2632 119),Z3794⟩,⟨Z924,(R u34 Z1802 34),(R u127 (R u119 Z2846 119) 127),Z3922⟩,⟨(R u18 Z1093 18),Z2027,(R (R Z3119 u123 123) u128 128),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u119 Z1171 119),Z2083,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z353,(R (R (R Z1366 u11 11) u31 31) u59 59),(R u110 Z2309 110),Z3616⟩,⟨(R u79 Z648 79),Z1546,Z2693,Z3835⟩,⟨(R u18 Z974 18),Z1872,Z2932,Z3949⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4104,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1229 u96 96),(R u110 (R u98 Z2148 98) 110),Z3352⟩,⟨(R u1 Z424 1),(R u32 Z1412 32),(R u110 Z2380 110),Z3683⟩,⟨(R u110 Z717 110),(R u34 (R u1 Z1663 1) 34),Z2745,Z3879⟩,⟨Z1023,(R u34 Z1924 34),Z2971,Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4125,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,Z2223,Z3495⟩,⟨(R Z510 u66 66),Z1455,(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,Z2788,Z3907⟩,⟨Z1063,(R Z1981 u55 55),(R Z3016 u114 114),Z4015⟩⟩,⟨⟨⟨Z316,Z4156,Z316,Z316⟩,(R u18 Z1303 18),(R u112 Z2261 112),Z3559⟩,⟨Z585,(R u32 Z1502 32),Z2652,Z3803⟩,⟨Z937,(R u98 Z1827 98),(R u127 (R u119 Z2852 119) 127),Z3928⟩,⟨(R u82 Z1107 82),(R u112 Z2046 112),Z3177,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),(R u112 Z2055 112),(R (R Z3201 u46 46) u61 61)⟩,⟨⟨Z330,Z4161,Z330,Z330⟩,(R u82 Z1323 82),(R u112 Z2268 112),Z3577⟩,⟨(R u75 Z600 75),Z1510,Z2664,Z3813⟩,⟨Z951,(R u98 Z1838 98),Z2875,Z3935⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,Z2106,Z3321⟩,⟨Z378,(R u75 Z1381 75),(R u112 (R u110 Z2358 110) 112),Z3632⟩,⟨(R u79 Z658 79),(R u32 Z1617 32),Z2710,Z3854⟩,⟨(R u82 Z997 82),Z1892,Z2946,Z3956⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1236,(R u110 (R u98 Z2161 98) 110),Z3397⟩,⟨(R u75 (R u65 Z447 65) 75),Z1430,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3718⟩,⟨(R u32 Z789 32),(R u34 (R Z1729 u2 2) 34),Z2757,Z3884⟩,⟨Z1038,(R u110 (R u98 Z1942 98) 110),Z2990,Z3998⟩⟩,⟨⟨⟨Z261,Z4131,Z261,Z261⟩,Z1274,Z2233,Z3517⟩,⟨(R u75 Z546 75),Z1478,(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨(R u82 Z903 82),Z1789,(R Z2804 u114 114),Z3914⟩,⟨Z1076,(R u119 Z2000 119),(R Z3093 u59 59),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,Z2064,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u79 Z335 79),Z4165,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1332 82),Z2291,Z3593⟩,⟨Z627,(R u32 Z1516 32),Z2673,Z3826⟩,⟨Z964,Z1850,(R Z2884 u55 55),Z3939⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,(R u32 Z1197 32),(R Z2114 u97 97),Z3328⟩,⟨(R Z401 u80 80),(R u32 Z1399 32),(R u112 (R u110 Z2367 110) 112),Z3644⟩,⟨Z664,(R u32 Z1626 32),(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨(R u82 Z1007 82),(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4116,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1245,(R Z2191 u59 59),Z3452⟩,⟨Z460,(R Z1442 u96 96),Z2512,Z3724⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2767,Z3896⟩,⟨Z1046,Z1958,Z2995,Z4008⟩⟩,⟨⟨⟨Z277,Z4145,Z277,Z277⟩,Z1285,Z2253,Z3536⟩,⟨(R u75 Z554 75),(R (R Z1495 u95 95) u125 125),(R u119 Z2621 119),Z3789⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1798 u97 97),(R u127 (R u119 Z2840 119) 127),Z3918⟩,⟨(R u18 Z1083 18),Z2015,Z3112,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4054,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1154 u31 31) u55 55),Z2074,(R u63 Z3266 63)⟩,⟨(R u79 Z344 79),Z1343,(R (R Z2300 u46 46) u61 61),Z3613⟩,⟨(R u79 Z645 79),Z1534,Z2683,Z3830⟩,⟨(R u18 Z971 18),Z1860,Z2912,Z3944⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,Z1214,(R u34 Z2125 34),Z3339⟩,⟨Z406,(R u32 Z1406 32),(R u112 (R u110 Z2371 110) 112),Z3672⟩,⟨(R Z694 u46 46),(R u32 (R Z1630 u31 31) 32),(R u119 Z2738 119),Z3874⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),Z2965,Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4121,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1254,(R u75 Z2200 75),Z3489⟩,⟨Z498,Z1447,(R (R Z2538 u97 97) u114 114),Z3738⟩,⟨(R u82 (R u65 Z859 65) 82),Z1763,Z2778,Z3901⟩,⟨Z1057,Z1971,Z3004,Z4012⟩⟩,⟨⟨⟨Z306,Z4153,Z306,Z306⟩,(R u18 Z1293 18),Z2257,Z3542⟩,⟨(R u75 Z558 75),(R (R Z1499 u95 95) u125 125),(R u119 Z2633 119),Z3795⟩,⟨Z934,(R u34 Z1810 34),(R u127 (R u119 Z2847 119) 127),Z3923⟩,⟨(R u18 Z1094 18),(R u112 Z2039 112),(R (R Z3120 u123 123) u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4060,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R Z1176 u95 95),Z2093,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z362,(R (R (R Z1367 u11 11) u31 31) u59 59),(R u110 Z2311 110),Z3617⟩,⟨Z650,(R Z1547 u96 96),(R Z2696 u114 114),Z3837⟩,⟨(R u18 Z981 18),Z1874,(R (R Z2933 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4106,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1230 u96 96),(R u98 Z2151 98),Z3353⟩,⟨(R u1 Z426 1),(R u32 Z1413 32),(R u63 Z2394 63),Z3684⟩,⟨(R Z718 u80 80),(R u34 (R u1 Z1666 1) 34),(R Z2751 u125 125),Z3880⟩,⟨Z1025,(R Z1929 u46 46),Z2977,Z3994⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4127,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1265,Z2226,Z3496⟩,⟨(R u79 (R u75 Z539 75) 79),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨(R u18 Z891 18),Z1770,Z2793,Z3908⟩,⟨Z1064,(R Z1982 u55 55),(R Z3017 u114 114),Z4016⟩⟩,⟨⟨⟨Z319,Z4157,Z319,Z319⟩,(R u18 Z1306 18),(R u112 Z2262 112),Z3560⟩,⟨(R Z588 u11 11),(R u32 Z1503 32),Z2653,Z3806⟩,⟨Z938,(R u98 Z1828 98),(R u119 Z2855 119),Z3929⟩,⟨(R u82 Z1109 82),(R u112 Z2051 112),Z3195,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,Z2056,(R u110 Z3220 110)⟩,⟨⟨(R u79 Z331 79),Z4162,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1325 82),Z2269,Z3579⟩,⟨(R Z617 u80 80),(R u32 Z1512 32),Z2665,Z3816⟩,⟨Z952,(R u98 Z1839 98),(R Z2880 u55 55),Z3936⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4079,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u32 Z1190 32),Z2109,Z3324⟩,⟨Z386,(R (R Z1389 u95 95) u123 123),(R u112 (R u110 Z2359 110) 112),Z3635⟩,⟨(R u79 Z659 79),(R u32 Z1618 32),Z2719,Z3858⟩,⟨(R u82 Z998 82),Z1893,Z2947,Z3957⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4112,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1239,Z2170,Z3399⟩,⟨(R u65 Z449 65),Z1436,Z2488,Z3719⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),Z2761,Z3885⟩,⟨Z1039,(R u98 Z1943 98),Z2991,Z4005⟩⟩,⟨⟨⟨Z262,Z4132,Z262,Z262⟩,Z1277,Z2239,Z3519⟩,⟨(R u75 Z548 75),Z1481,(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),(R Z2805 u114 114),Z3915⟩,⟨(R u18 Z1077 18),(R Z2006 u111 111),(R Z3094 u59 59),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4049,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1141,Z2065,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z340 79),Z4166,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1334 82),Z2294,Z3595⟩,⟨Z628,Z1525,Z2678,Z3827⟩,⟨Z966,Z1852,(R u119 Z2889 119),Z3941⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,(R u32 Z1200 32),(R Z2115 u97 97),Z3333⟩,⟨(R Z403 u80 80),(R u32 Z1400 32),(R u112 (R u110 Z2368 110) 112),Z3665⟩,⟨Z669,(R u32 (R Z1627 u31 31) 32),(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R u82 Z1008 82),(R Z1901 u97 97),(R (R Z2960 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1247,(R (R Z2193 u11 11) u59 59),Z3458⟩,⟨Z471,(R Z1443 u96 96),Z2513,Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2768,Z3898⟩,⟨Z1048,Z1962,Z2997,Z4009⟩⟩,⟨⟨⟨Z281,Z4147,Z281,Z281⟩,Z1286,(R u112 Z2254 112),Z3538⟩,⟨(R u79 (R u75 Z555 75) 79),(R (R Z1496 u95 95) u125 125),Z2623,Z3791⟩,⟨Z917,Z1799,(R u127 (R u119 Z2841 119) 127),Z3920⟩,⟨(R u18 Z1087 18),Z2017,Z3113,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1155 u31 31) u55 55),Z2076,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u79 Z346 79),(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3614⟩,⟨(R u79 Z646 79),Z1535,Z2690,Z3832⟩,⟨(R u18 Z972 18),Z1866,Z2920,Z3945⟩⟩,⟨⟨⟨Z186,Z4101,Z186,Z186⟩,Z1224,(R u34 Z2131 34),Z3341⟩,⟨(R u1 Z414 1),(R u32 Z1407 32),(R u110 Z2374 110),Z3680⟩,⟨(R Z695 u46 46),(R u32 (R Z1631 u31 31) 32),(R u119 Z2739 119),Z3875⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),Z2966,Z3985⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1259,(R u75 Z2205 75),Z3491⟩,⟨(R Z507 u66 66),Z1452,(R (R Z2539 u97 97) u114 114),Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),Z1764,Z2779,Z3902⟩,⟨Z1058,Z1973,(R Z3012 u114 114),Z4013⟩⟩,⟨⟨⟨Z307,Z4154,Z307,Z307⟩,(R u18 Z1296 18),Z2258,Z3543⟩,⟨(R u75 Z562 75),Z1500,(R Z2644 u123 123),Z3800⟩,⟨Z935,(R u34 Z1811 34),(R u127 (R u119 Z2849 119) 127),Z3924⟩,⟨(R u18 Z1095 18),(R u112 Z2042 112),(R (R Z3122 u123 123) u128 128),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2096,Z3317⟩,⟨Z372,Z1369,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨Z652,(R Z1549 u96 96),(R Z2697 u114 114),Z3840⟩,⟨(R u18 Z983 18),Z1877,(R (R Z2934 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4108,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1232 u96 96),(R u110 (R u98 Z2154 98) 110),Z3378⟩,⟨(R u75 (R u65 Z434 65) 75),Z1424,(R u63 Z2396 63),Z3686⟩,⟨(R u79 (R u75 Z761 75) 79),(R u34 (R u1 Z1668 1) 34),Z2753,Z3881⟩,⟨Z1027,(R u98 Z1932 98),Z2978,Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4128,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1268,Z2227,Z3498⟩,⟨(R u79 (R u75 Z543 75) 79),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,Z2794,Z3910⟩,⟨Z1069,(R Z1983 u55 55),Z3071,Z4017⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4158,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1311,Z2265,Z3566⟩,⟨(R Z590 u11 11),(R u32 Z1504 32),Z2654,Z3809⟩,⟨Z941,(R u98 Z1829 98),Z2859,Z3930⟩,⟨(R u82 Z1113 82),(R u112 Z2052 112),(R (R Z3198 u46 46) u61 61),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
