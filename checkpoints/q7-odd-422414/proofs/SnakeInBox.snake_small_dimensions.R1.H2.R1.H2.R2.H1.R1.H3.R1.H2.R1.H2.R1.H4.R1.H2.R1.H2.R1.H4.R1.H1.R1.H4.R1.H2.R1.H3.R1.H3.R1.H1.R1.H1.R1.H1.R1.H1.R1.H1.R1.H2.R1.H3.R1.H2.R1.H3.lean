import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2563551 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 30790016974886) (lf 57181517430822) (lf 141838208024582)) (node (lf 12013756563) (lf 5839069255) (lf 63779392602162) (lf 12013756563)) (node (lf 123705863938193) (lf 1522263958689046546) (lf 3178773) (lf 123705863938193)) (node (lf 11879686315) (lf 136904298930329) (lf 126454307012636) (lf 11879686315))) (node (node (lf 84122371432583) (lf 66524279136297) (lf 13282196222757367775272) (lf 84122371432583)) (node (lf 47832446984211) (lf 14564335817) (lf 13724936103172250435636) (lf 47832446984211)) (node (lf 127005338443943) (lf 14564368595) (lf 3227973) (lf 127005338443943)) (node (lf 792729753094504590) (lf 1810525) (lf 1835104) (lf 792729753094504590))) (node (node (lf 13624369291) (lf 32439015923739) (lf 1071986469458690250) (lf 13624369291)) (node (lf 101715631349911) (lf 6241755149) (lf 66527433523256) (lf 101715631349911)) (node (lf 11879653543) (lf 999917878962176198) (lf 3309929) (lf 11879653543)) (node (lf 63225878454323) (lf 16980353181) (lf 138553901154406) (lf 63225878454323))) (node (node (lf 96216999387275) (lf 68723570860077) (lf 138554371817676) (lf 96216999387275)) (node (lf 837755303000948874) (lf 6510223433) (lf 139104597410012) (lf 837755303000948874)) (node (lf 102816082665643) (lf 66526426767385) (lf 128652524994576) (lf 102816082665643)) (node (lf 1482805) (lf 1013431976714698912) (lf 1482805) (lf 1482805)))) (node (node (node (lf 9799024774) (lf 101717107957927) (lf 1071984270166999238) (lf 9799024774)) (node (lf 10182981059645284720658) (lf 118210990497927) (lf 133605898215603) (lf 10182981059645284720658)) (node (lf 1417385) (lf 14295916691) (lf 3309861) (lf 1417385)) (node (lf 15906250925) (lf 14967087307) (lf 1490998) (lf 15906250925))) (node (node (lf 110511187435657) (lf 11511025036863824265240) (lf 128108541313192) (lf 110511187435657)) (node (lf 47832446984199) (lf 7181279307) (lf 139104664576213) (lf 47832446984199)) (node (lf 127005875364007) (lf 14832836821) (lf 3244363) (lf 127005875364007)) (node (lf 1071952929991475342) (lf 53332555702301) (lf 2031736) (lf 1071952929991475342))) (node (node (lf 95118293082253) (lf 32438948806682) (lf 1071985919098699946) (lf 95118293082253)) (node (lf 7969822190145161560200) (lf 15906513101) (lf 136905574121656) (lf 7969822190145161560200)) (node (lf 12416589993) (lf 1777753) (lf 3309941) (lf 12416589993)) (node (lf 11289920815357093109778) (lf 123709890863261) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 360314359609671692) (lf 139100906021037) (lf 16040943791) (lf 360314359609671692)) (node (lf 121508719763613) (lf 663569) (lf 1139544861982818492) (lf 121508719763613)) (node (lf 102816082649227) (lf 119311441764505) (lf 100065759117336) (lf 102816082649227)) (node (lf 7852204085) (lf 63229100089443) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 11208302727) (lf 828762948696850582) (lf 1071983720075411622) (lf 11208302727)) (node (lf 954862087519248530) (lf 5436416071) (lf 133605831098546) (lf 954862087519248530)) (node (lf 1368103) (lf 16309182611) (lf 3309867) (lf 1368103)) (node (lf 26941189316623) (lf 14967005387) (lf 128655075131446) (lf 26941189316623))) (node (node (lf 2885902347) (lf 136901614297257) (lf 59380809351242) (lf 2885902347)) (node (lf 118207768879239) (lf 13758980235) (lf 139104933028021) (lf 118207768879239)) (node (lf 1035923583082487942) (lf 48934106488855) (lf 3342675) (lf 1035923583082487942)) (node (lf 3288719377) (lf 15101305045) (lf 138552827412566) (lf 3288719377))) (node (node (lf 3154255887) (lf 102816351084699) (lf 7315742765) (lf 3154255887)) (node (lf 3959660571) (lf 5033746447) (lf 68727329366077) (lf 3959660571)) (node (lf 58827026571307) (lf 53332287348761) (lf 3219847) (lf 58827026571307)) (node (lf 133603213615283) (lf 15101321431) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 1812127763) (lf 851282596235411612) (lf 7248609360) (lf 1812127763)) (node (lf 8117414157133615890572) (lf 123709085524113) (lf 3187075) (lf 8117414157133615890572)) (node (lf 1053937981860438154) (lf 136903762043081) (lf 123155503644696) (lf 1053937981860438154)) (node (lf 12685090997) (lf 133606435250403) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 11208417415) (lf 101167352037526) (lf 7047274537) (lf 11208417415)) (node (lf 3691192343) (lf 14027399367) (lf 68727329415253) (lf 3691192343)) (node (lf 10847144907794660253702) (lf 7852433491) (lf 3211577) (lf 10847144907794660253702)) (node (lf 25841342136334) (lf 122060556353690) (lf 117660227125306) (lf 25841342136334))) (node (node (lf 10403045515) (lf 1116994424494424216) (lf 131407546245323) (lf 10403045515)) (node (lf 819738705199775878) (lf 6241755211) (lf 2039929) (lf 819738705199775878)) (node (lf 7046766631) (lf 47834259308566) (lf 3318163) (lf 7046766631)) (node (lf 97318323159184) (lf 16980353237) (lf 136354475212896) (lf 97318323159184))) (node (node (lf 3154239499) (lf 846779546229620890) (lf 13429788191944845393964) (lf 3154239499)) (node (lf 10537361547) (lf 4966629390) (lf 68726725247036) (lf 10537361547)) (node (lf 58827026554891) (lf 66526426865689) (lf 102264245534736) (lf 58827026554891)) (node (lf 133603213598867) (lf 6510313552) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 5570256915) (lf 1745097) (lf 1990771) (lf 5570256915)) (node (lf 180238) (lf 123159329702032) (lf 3293443) (lf 180238)) (node (lf 3020251149) (lf 123709622493337) (lf 102265050841116) (lf 3020251149)) (node (lf 16443220149) (lf 1892455) (lf 16443220149) (lf 16443220149))))) (node (node (node (node (lf 1138823) (lf 30790016974870) (lf 56631426072614) (lf 1138823)) (node (lf 14161240211) (lf 6912811079) (lf 63228495937586) (lf 14161240211)) (node (lf 123705863905425) (lf 1522279351851835410) (lf 3178789) (lf 123705863905425)) (node (lf 12684992683) (lf 136903761928345) (lf 128653330300956) (lf 12684992683))) (node (node (lf 92918464454791) (lf 66524279136281) (lf 136904835915977) (lf 92918464454791)) (node (lf 3691175943) (lf 15638077641) (lf 139104933028083) (lf 3691175943)) (node (lf 100616656707719) (lf 14832804051) (lf 3293509) (lf 100616656707719)) (node (lf 1071953480082866342) (lf 68725987057749) (lf 1884262) (lf 1071953480082866342))) (node (node (lf 13624500363) (lf 32989308665898) (lf 1071986469458690218) (lf 13624500363)) (node (lf 7969714099905612644488) (lf 14027432139) (lf 136905641107641) (lf 7969714099905612644488)) (node (lf 12416524455) (lf 999917878962176150) (lf 3244397) (lf 12416524455)) (node (lf 32439284424723) (lf 139103322218709) (lf 136355146301546) (lf 32439284424723))) (node (node (lf 96216999387271) (lf 68723570860061) (lf 130307833036972) (lf 96216999387271)) (node (lf 51131384569883) (lf 663625) (lf 139104597409980) (lf 51131384569883)) (node (lf 96218878664843) (lf 103972048106303450790821912) (lf 136349106503696) (lf 96218878664843)) (node (lf 3825639475) (lf 1013431976446263456) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 1105927) (lf 101717107957911) (lf 1071984270166999206) (lf 1105927)) (node (lf 86321931657363) (lf 127008023044231) (lf 134156727894226) (lf 86321931657363)) (node (lf 1482921) (lf 16309215443) (lf 3326245) (lf 1482921)) (node (lf 12684992653) (lf 14832787659) (lf 117659958689846) (lf 12684992653))) (node (node (lf 1812062219) (lf 101717107974297) (lf 136355079848104) (lf 1812062219)) (node (lf 100615582834835) (lf 7181262859) (lf 139104664576181) (lf 100615582834835)) (node (lf 127005338427527) (lf 16443449557) (lf 3342667) (lf 127005338427527)) (node (lf 1450033) (lf 68725987057693) (lf 2064508) (lf 1450033))) (node (node (lf 112710479126669) (lf 103916399648939) (lf 1941613) (lf 112710479126669)) (node (lf 1269787) (lf 15906611405) (lf 136905573990584) (lf 1269787)) (node (lf 15637815465) (lf 53332287348821) (lf 3342709) (lf 15637815465)) (node (lf 102816619602099) (lf 139103322218653) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 6493974569610265067656) (lf 139100906021021) (lf 16040911023) (lf 6493974569610265067656)) (node (lf 121508719730837) (lf 6510223437) (lf 1958111) (lf 121508719730837)) (node (lf 129205167055019) (lf 123709622509769) (lf 102264782405656) (lf 129205167055019)) (node (lf 12416622771) (lf 194620672491619) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 10134610055) (lf 101167352135846) (lf 1908841) (lf 10134610055)) (node (lf 1237015) (lf 5973286983) (lf 2007157) (lf 1237015)) (node (lf 30239724216359) (lf 1089988771796639890) (lf 3326251) (lf 30239724216359)) (node (lf 26391433527334) (lf 14967005339) (lf 136351656640566) (lf 26391433527334))) (node (node (lf 5033385995) (lf 136901614297241) (lf 59380809351210) (lf 5033385995)) (node (lf 118209782161559) (lf 15772246155) (lf 1117027414004367540) (lf 118209782161559)) (node (lf 1035927981128999046) (lf 48384350765126) (lf 3211609) (lf 1035927981128999046)) (node (lf 11215841098488869093392) (lf 15101305037) (lf 126458870415456) (lf 11215841098488869093392))) (node (node (lf 139279) (lf 103366643826858) (lf 68726792478765) (lf 139279)) (node (lf 3959644179) (lf 5369315398) (lf 68727262249052) (lf 3959644179)) (node (lf 58827831877675) (lf 66526426882073) (lf 83572547584016) (lf 58827831877675)) (node (lf 102816619585683) (lf 1827031) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 3422740499) (lf 1135011022027194524) (lf 7248609328) (lf 3422740499)) (node (lf 1812127759) (lf 123159329734856) (lf 3195139) (lf 1812127759)) (node (lf 1053944578930204810) (lf 119311441666201) (lf 126454038577176) (lf 1053944578930204810)) (node (lf 12416622741) (lf 15705358563) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 13355901063) (lf 100617260679318) (lf 66527500755017) (lf 13355901063)) (node (lf 5838675991) (lf 14564270279) (lf 68727597867061) (lf 5838675991)) (node (lf 10847144912192706764806) (lf 6241853525) (lf 3350935) (lf 10847144912192706764806)) (node (lf 97318524510351) (lf 122060556288154) (lf 123157785346106) (lf 97318524510351))) (node (node (lf 11476787339) (lf 1531963) (lf 131407546245291) (lf 11476787339)) (node (lf 963853893275631750) (lf 6241787981) (lf 66528238960728) (lf 963853893275631750)) (node (lf 3825606697) (lf 119311441649815) (lf 3162467) (lf 3825606697)) (node (lf 1466419) (lf 14832803997) (lf 138553498501216) (lf 1466419))) (node (node (lf 3154239495) (lf 102816283967642) (lf 139104127639757) (lf 3154239495)) (node (lf 12550643867) (lf 1712209) (lf 139104664527037) (lf 12550643867)) (node (lf 58827831861259) (lf 66526963769417) (lf 1179664) (lf 58827831861259)) (node (lf 837769598330101906) (lf 6510280784) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 10403111059) (lf 1745101) (lf 63228563054643) (lf 10403111059)) (node (lf 1745010702) (lf 1728595) (lf 3326211) (lf 1745010702)) (node (lf 4094042157) (lf 136903762026649) (lf 1277980) (lf 4094042157)) (node (lf 1499191) (lf 57731273252903) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 30790016876566) (lf 128108608643271) (lf 1204359)) (node (lf 14161436819) (lf 6912925767) (lf 134706483716275) (lf 14161436819)) (node (lf 88521156264080) (lf 14430150867) (lf 3195173) (lf 88521156264080)) (node (lf 15906218155) (lf 9150562459341049888920) (lf 138548935098396) (lf 15906218155))) (node (node (lf 110510650499207) (lf 66524279119897) (lf 136904835915945) (lf 110510650499207)) (node (lf 5838659591) (lf 15638143177) (lf 136905641320661) (lf 5838659591)) (node (lf 127005875314855) (lf 16443416787) (lf 3342661) (lf 127005875314855)) (node (lf 1071953480082866318) (lf 53332555767837) (lf 1917034) (lf 1071953480082866318))) (node (node (lf 7453250302387237781643) (lf 32989308665882) (lf 1071986469458493610) (lf 7453250302387237781643)) (node (lf 7969822190145161576596) (lf 14832738507) (lf 136904835801273) (lf 7969822190145161576596)) (node (lf 11342766217) (lf 999917878962077846) (lf 3285391) (lf 11342766217)) (node (lf 63225878470707) (lf 123709890928797) (lf 138554169589866) (lf 63225878470707))) (node (node (lf 79174434898054) (lf 139100906021045) (lf 138554371571884) (lf 79174434898054)) (node (lf 270231922305826828) (lf 794705) (lf 139104597278908) (lf 270231922305826828)) (node (lf 129204361732267) (lf 123709622509781) (lf 138548129792016) (lf 129204361732267)) (node (lf 7852171315) (lf 1013430876934635680) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 1543626759) (lf 101717107859607) (lf 1044962122311188646) (lf 1543626759)) (node (lf 117110136283283) (lf 117661167575174) (lf 134156727894194) (lf 117110136283283)) (node (lf 1482925) (lf 14430134419) (lf 3309863) (lf 1482925)) (node (lf 15906349229) (lf 14832787611) (lf 123157516910646) (lf 15906349229))) (node (node (lf 2885804043) (lf 136901614297269) (lf 1925227) (lf 2885804043)) (node (lf 118207768879251) (lf 1486246156249423882) (lf 134706483601589) (lf 118207768879251)) (node (lf 127005875298439) (lf 16443482325) (lf 3162451) (lf 127005875298439)) (node (lf 3288719405) (lf 12839366271999003951132) (lf 123159664394326) (lf 3288719405))) (node (node (lf 918828892453707914) (lf 103916399648923) (lf 8389501035) (lf 918828892453707914)) (node (lf 1946378259) (lf 8707854109071898132620) (lf 136904768684216) (lf 1946378259)) (node (lf 15637881001) (lf 53332287348809) (lf 3252619) (lf 15637881001)) (node (lf 100617462112403) (lf 9298167940976408625308) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 7674638247921714299016) (lf 139100905971869) (lf 131407344877742) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 6510223433) (lf 1949918) (lf 8117288054694580748428)) (node (lf 129204361715851) (lf 136904298930391) (lf 1245208) (lf 129204361715851)) (node (lf 12685058227) (lf 194621209362531) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 11208351879) (lf 101167352135830) (lf 8121032807) (lf 11208351879)) (node (lf 1677910035) (lf 5973352521) (lf 68727597867123) (lf 1677910035)) (node (lf 30239724199943) (lf 5973385299) (lf 3244337) (lf 30239724199943)) (node (lf 26391433527310) (lf 122060556353738) (lf 138550679928886) (lf 26391433527310))) (node (node (lf 5033517067) (lf 136901614280857) (lf 59380809154602) (lf 5033517067)) (node (lf 118209782145171) (lf 128656552321162) (lf 1135041812513849524) (lf 118209782145171)) (node (lf 3288670247) (lf 48384350765078) (lf 3244381) (lf 3288670247)) (node (lf 97318524526737) (lf 16980386013) (lf 128657893703776) (lf 97318524526737))) (node (node (lf 3154239499) (lf 103366643826842) (lf 8389501005) (lf 3154239499)) (node (lf 3959644171) (lf 5369315342) (lf 68727262249020) (lf 3959644171)) (node (lf 32438747488267) (lf 66526963769429) (lf 85771570872336) (lf 32438747488267)) (node (lf 133603213631667) (lf 1843297) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 5570224147) (lf 178126521466952) (lf 7248412720) (lf 5570224147)) (node (lf 213014) (lf 114912656949392) (lf 3227907) (lf 213014)) (node (lf 3288703019) (lf 136903762043033) (lf 136349643374616) (lf 3288703019)) (node (lf 16443187381) (lf 16242229475) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 13356032135) (lf 1515577) (lf 66527500754985) (lf 13356032135)) (node (lf 3691175955) (lf 15638012103) (lf 13724918087124272185396) (lf 3691175955)) (node (lf 100617059377319) (lf 7852499029) (lf 3178821) (lf 100617059377319)) (node (lf 131403519221931) (lf 120960373571738) (lf 138550948364346) (lf 131403519221931))) (node (node (lf 13624270987) (lf 33539064487963) (lf 130307900137643) (lf 13624270987)) (node (lf 1253401) (lf 7315529805) (lf 66528238960696) (lf 1253401)) (node (lf 3288670217) (lf 118211661586583) (lf 3309923) (lf 3288670217)) (node (lf 32439284441139) (lf 16980353229) (lf 128658296356966) (lf 32439284441139))) (node (node (lf 122887) (lf 1548349) (lf 139104127639725) (lf 122887)) (node (lf 12550627475) (lf 6510223437) (lf 139104664395965) (lf 12550627475)) (node (lf 10994520702001000833034) (lf 53332287234073) (lf 123154966773776) (lf 10994520702001000833034)) (node (lf 1089971177462849682) (lf 1013431976714764496) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 12013723795) (lf 14228750536) (lf 63779392733266) (lf 12013723795)) (node (lf 88521223381137) (lf 63227757764691) (lf 3350935) (lf 88521223381137)) (node (lf 7315267629) (lf 136904298930377) (lf 117658213859356) (lf 7315267629)) (node (lf 31339772698647) (lf 57181517660230) (lf 31339772698647) (lf 31339772698647))))) (node (node (node (node (lf 1204363) (lf 30239925518358) (lf 127008828350631) (lf 1204363)) (node (lf 7748434236364146507923) (lf 127008023060679) (lf 134706483585203) (lf 7748434236364146507923)) (node (lf 160532187676712) (lf 16309199059) (lf 3227941) (lf 160532187676712)) (node (lf 12685025453) (lf 14967087315) (lf 1425454) (lf 12685025453))) (node (node (lf 92919001391241) (lf 66524279021593) (lf 136904835670185) (lf 92919001391241)) (node (lf 5838921751) (lf 1663051) (lf 136905641320629) (lf 5838921751)) (node (lf 100617059360903) (lf 14295916693) (lf 3162443) (lf 100617059360903)) (node (lf 1071953480082833550) (lf 68725987057741) (lf 1982578) (lf 1071953480082833550))) (node (node (lf 86321394720907) (lf 32989308600346) (lf 1062978719843958954) (lf 86321394720907)) (node (lf 7969822190145161576584) (lf 15906480331) (lf 136905574121688) (lf 7969822190145161576584)) (node (lf 15637749927) (lf 999917328870719638) (lf 3178869) (lf 15637749927)) (node (lf 63225610002451) (lf 139103322218701) (lf 138555109113976) (lf 63225610002451))) (node (node (lf 360297316978098184) (lf 103916399599773) (lf 16040943847) (lf 360297316978098184)) (node (lf 414364153013288972) (lf 6510223377) (lf 139104060407996) (lf 414364153013288972)) (node (lf 102815948431499) (lf 136903762043093) (lf 85772107743256) (lf 102815948431499)) (node (lf 4094107701) (lf 1859683) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 2617434119) (lf 100617327796375) (lf 1071984270166769830) (lf 2617434119)) (node (lf 99516339658901) (lf 126457260597382) (lf 134156727763122) (lf 99516339658901)) (node (lf 12081004712) (lf 133605092909203) (lf 3326247) (lf 12081004712)) (node (lf 1433647) (lf 14832722075) (lf 126456051843126) (lf 1433647))) (node (node (lf 5033287691) (lf 101717107875993) (lf 58830516477995) (lf 5033287691)) (node (lf 100615582834823) (lf 15772262603) (lf 139104933028053) (lf 100615582834823)) (node (lf 819750800968704134) (lf 14832803989) (lf 3277139) (lf 819750800968704134)) (node (lf 3288719401) (lf 12839492372788570325020) (lf 136353804124246) (lf 3288719401))) (node (node (lf 1171471) (lf 103916399583387) (lf 7315742797) (lf 1171471)) (node (lf 1946378251) (lf 5436399631) (lf 2072701) (lf 1946378251)) (node (lf 1400875) (lf 66526963769431) (lf 3187075) (lf 1400875)) (node (lf 133602945179827) (lf 1843423) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7674638256168252833928) (lf 139100905906333) (lf 7315726385) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 123709085556881) (lf 3162371) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 123709622509721) (lf 117657945423896) (lf 129205167022219)) (node (lf 16443154611) (lf 194621209395299) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 13355835527) (lf 828762948696850582) (lf 7047274569) (lf 13355835527)) (node (lf 1677910023) (lf 7047159881) (lf 66528306159669) (lf 1677910023)) (node (lf 56628540203047) (lf 6241820755) (lf 3309875) (lf 56628540203047)) (node (lf 26391433494542) (lf 999920077649821850) (lf 1523770) (lf 26391433494542))) (node (node (lf 9597722763) (lf 136901614182553) (lf 58830449360938) (lf 9597722763)) (node (lf 118209782145159) (lf 5436448843) (lf 1135043461982617780) (lf 118209782145159)) (node (lf 3825541159) (lf 48384350666774) (lf 3342685) (lf 3825541159)) (node (lf 97318524493969) (lf 15101304989) (lf 133055940280416) (lf 97318524493969))) (node (node (lf 122891) (lf 103366643761306) (lf 8389500973) (lf 122891)) (node (lf 10537361555) (lf 5369282574) (lf 68727262117948) (lf 10537361555)) (node (lf 58827831894059) (lf 53332287332377) (lf 100065222246416) (lf 58827831894059)) (node (lf 133602945163411) (lf 6510313560) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 3422773267) (lf 1679561) (lf 6979977264) (lf 3422773267)) (node (lf 213006) (lf 123159329734800) (lf 3260675) (lf 213006)) (node (lf 4094009387) (lf 136904298930389) (lf 138548666662936) (lf 4094009387)) (node (lf 12685058197) (lf 16242262243) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 9740205152083657170950) (lf 66524279136309) (lf 8121032745) (lf 9740205152083657170950)) (node (lf 5838659603) (lf 13490512009) (lf 13724936101522781667380) (lf 5838659603)) (node (lf 96218610196615) (lf 6241820693) (lf 3195205) (lf 96218610196615)) (node (lf 97318524477583) (lf 122059885199514) (lf 1753174) (lf 97318524477583))) (node (node (lf 11476885643) (lf 33539064422427) (lf 129207851638955) (lf 11476885643)) (node (lf 48932092846103) (lf 7315628109) (lf 66528238829624) (lf 48932092846103)) (node (lf 7046897705) (lf 122609976533143) (lf 3342691) (lf 7046897705)) (node (lf 63225610018867) (lf 14832738461) (lf 136354877866086) (lf 63225610018867))) (node (node (lf 385039) (lf 68723570860085) (lf 139104127393965) (lf 385039)) (node (lf 12550627467) (lf 663629) (lf 139104127525053) (lf 12550627467)) (node (lf 10994736881380184383498) (lf 66526963769369) (lf 126453501706256) (lf 10994736881380184383498)) (node (lf 1089973376486105234) (lf 1013431976714764448) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 14161207443) (lf 1630279) (lf 63779392733234) (lf 14161207443)) (node (lf 123705863938201) (lf 63227757748243) (lf 3211529) (lf 123705863938201)) (node (lf 7315365933) (lf 123709622395033) (lf 123155772080156) (lf 7315365933)) (node (lf 30239992635415) (lf 57181517660198) (lf 30239992635415) (lf 30239992635415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x161a2e4c30b0681 0xb4a2e5c55b0362 0xa8413e45cd85ca 0x16cc20a85b88b9f) (w 0x16cc1af85728ba3 0xfc420445d38b7e 0xdce1b9827c8bab 0x14222ebc4150975)) (q (w 0x9d408385230a72 0x176e0a182148bb3 0x173a2eec30b0729 0x105423b45cf8586) (w 0x14842a685428bbf 0x6a222cc27508b2 0x45c0c9454382d6 0x2bc09382188bc3))) (q (q (w 0x17960ea82528bc7 0x652058c0b10689 0xd3c1ed45e782ae 0x17ae0ec80088bd3) (w 0x13522f6c1f5096d 0xd1224dc49b04be 0x76a2f7c2990542 0x3fc2d045f183d6)) (q (w 0x16841da85aa8be7 0xf8419085ce8beb 0xf3c1cd839907be 0x17e6094840a8bef) (w 0x17ee2d5826b0b2d 0x36606b80d90011 0x17f61e383c304f9 0x9121b4c36906e5)))) (q (q (q (w 0x58c0d243738376 0x1806094821a8bff 0x164a301c3bd04f9 0x18162c6858b069e) (w 0x9d2303c2330429 0x13f428546098a3a 0x128c26544fd820e 0x95401f82528a17)) (q (w 0x183618683428c17 0x110a307c4a30919 0x128c263461187e2 0xcbc07580908c27) (w 0x11ac20740eb83ee 0x4a40d441f78252 0x185620a8400865f 0x3b230bc3e90b69))) (q (q (w 0xb1415a40ed877e 0x95230cc399073e 0x13ba30dc1eb03e2 0x4281861d8a9e) (w 0x5440ac861f820e 0x188e0ab81988c43 0x13be27884ef0001 0x5ca278c4950901)) (q (w 0x45c0cc46258302 0x135e24a84d68c4f 0x1122314c1170805 0x1122315c03f0082) (w 0x1302316c03b007a 0xee4301462f882a 0x374186839e8c07 0x18ce1c682568c63))))) (q (q (q (q (w 0x138231ac0dd0731 0x69231bc4e703f2 0xc4a31cc183030e 0x153c296463b864a) (w 0x149e2a785268a5b 0x16a231ec44d09b1 0xa6c147463f8446 0x190e1a383430c83)) (q (w 0x11d2322c30b073d 0x176c0984647889a 0x19261d9839a8bb7 0xe52325c3b304f9) (w 0x98c2bd464d8766 0x1946194827c8c9f 0xe62329c29b0685 0xdac13e4655858a))) (q (q (w 0xdf413e465786ca 0x1966084823886fb 0xfd232dc1570b2d 0x12d232ec44708ce) (w 0x7d626384cd03ea 0x169232fc3b10c95 0x10a2330c5a307d2 0x198e26384cb029a)) (q (w 0x14722edc5db0435 0x147613a80010c3a 0x1876235846907e5 0x86a332c1f9096d) (w 0x75412d466783aa 0x19ae19584e08cd3 0xa32336c427098d 0xc2c1a1466f8536)))) (q (q (q (w 0x19ce1b480b08ce3 0x132a33ac32d0915 0xd1a33bc4c7029a 0x119c30846538ca6) (w 0x19e605b80088c23 0x19541cf467b816a 0x20412680e08cab 0x19fe0ea84908cfb)) (q (w 0x12fa340c1cd0429 0xfc42454683892a 0x1a1e1b683428d0b 0xe641ca80410569) (w 0x7bc24384b28d13 0xf7c08082f48d17 0x1a3613d827907ba 0x1a3e21b82410905))) (q (q (w 0xdf2348c44d0861 0x7e4129437786ee 0x14c07b437d83de 0x1a5606880f48d27) (w 0x123234bc05f01ed 0xbb4238469983aa 0xb94238469b882e 0x1a7e15984488d3b)) (q (w 0xcda350c05301f1 0x29c07a46a3814e 0x11602380448d4b 0xf6a353c2e107b5) (w 0x13c07c46a985ca 0x1ab614283368d57 0x1abe091822f0431 0x3d2292c52504e9)))))) (q (q (q (q (q (w 0x10541fe46b18196 0x1ace05380f887fb 0xa3c1a046b580a6 0xd0400d83428d6f) (w 0x1aee11984ca8d73 0x1b235ec0a70405 0x1ae435b40238046 0x1afe17284748d6f)) (q (w 0xf72360c36d07b9 0xcca361c2cb0592 0x52410c46c5850a 0x1b2603f82148d8f) (w 0x102620484130d39 0x123234ec1250815 0x13b2365c4a7039e 0x148413a46cd88ce))) (q (q (w 0x1b3e11a810e8a43 0x1382368c1f904a9 0xdb435b46d38946 0x1b5e17283d88dab) (w 0xabc32646d98742 0x1b6e0a384288c9b 0x9d236ec02f0559 0x7bc25b45238a46)) (q (w 0xf6a36fc48b0922 0x1162370c2e50692 0x14c16a445982fa 0x1b9606f839e8dc7) (w 0x11c22e6c2850b99 0x1382373c2e508aa 0x17f427046e98786 0x1bb61e784ec8dd7)))) (q (q (q (w 0x24c1a2827f05ad 0x84a377c05301f2 0x1912378c2150032 0xf44360464587a6) (w 0x1abe05786ae8d83 0x2346c3c50d19 0x13ec00044f989f2 0x13ce279800089f7)) (q (w 0x227ac4f50001 0x140c083400189ee 0x140e282810689ef 0x41a282c507020d) (w 0x147c13a41078a12 0x141e2a7853a84eb 0x140a279c55109e5 0x154413a45038aa2))) (q (q (w 0x13d62a684f484eb 0x1482282c54d0a09 0x151400045098a9a 0x13e629c84f88003) (w 0x143a28fc5390a45 0x146c289450f8a36 0x13ee28d84fa8a27 0x17c228dc3250d15)) (q (w 0x4409845218416 0x4c614a85d88023 0xa5620d841d0bb1 0x5c220dc18304e5) (w 0x20c12d82550306 0x13e428b441d800e 0x148e06882448a2f 0x19d229cc09b0669))))) (q (q (q (q (w 0xc94248453b8646 0x6342314545891a 0x1ba42a7c4e50a9b 0x29404f84fa8aa3) (w 0x26c350467581f2 0x182e30581708d17 0xbbc374c10107c1 0x13ec29846f38792)) (q (w 0x88e11184be8deb 0xe6237bc2e905a9 0x1bee06586f985f6 0x1b0418582c30729) (w 0xd1a37ec3b3079e 0xf4436a46ff8516 0x14e61a985388dab 0x22380c09301e9))) (q (q (w 0x124c23e4703802a 0x150628f85408e0b 0xcd2383c07b0011 0x113426a470985f6) (w 0x1c3606886928e17 0xf7a387c44d08e1 0x7c40874711879e 0x153e2a784e08e27)) (q (w 0x7e425944af895e 0x147238ac4e109ce 0xca4335471780ba 0x4ec25e466b8e2a) (w 0x134a20fc41f08ee 0xa2c0584719889a 0x175623385d48163 0x127a38dc3f10dbd)))) (q (q (q (w 0x7a625d84c103d2 0x123224fc0b30689 0xae4169471d8956 0x3427d471f8576) (w 0xbe16b82d3005e 0xccc19b80750605 0x1c8e16382b48e43 0xebe2848535075d)) (q (w 0x142616b86dd05a5 0x116229ac0b70dfd 0x10542388477057e 0xafc15c843088b3) (w 0x1bfe24a87188dbb 0x1c6606f82b30735 0x102a392c2a705a9 0x952393c411053a))) (q (q (w 0xa2c1a2472981b6 0x95c0f681dc8517 0x22c043472b84b6 0xe6c0418312810f) (w 0x123c06583728117 0x21420e43738732 0x1cb617d8480883b 0xa9c1cd472f8376)) (q (w 0x1cce15a839a8e63 0x1a2418980070106 0x1cde24984be8e6b 0x9f239cc1d50425) (w 0x18221ddc3bf0776 0xefe15c85090a4e 0xf62210c5410841 0x7ac0ef45278756))))))) (q (q (q (q (q (q (w 0xd122a0c21b0432 0xce239dc28706e2 0x9f239ec2ff013e 0xa2a1b3c37106ce) (w 0xdec13e428b816e 0x1ac41ce437b8706 0xe9c1ec47098e12 0x22e04583948e7f)) (q (w 0xba3a0c0d70731 0x4ba3a1c331013e 0x103400c8143041a 0x8b4264412f868a) (w 0x4bc266420d8962 0x9a4273412f850e 0x2040ee474588ba 0x7d23a3c25304ae))) (q (q (w 0x14aa3a4c2790546 0x142402b805d09f6 0x1d2e142873d05ae 0x86a3a6c0b30209) (w 0x8b4265474f83a6 0x1d4e0fc84b48ea3 0x9be22e826f09cd 0x10943aac2310999)) (q (w 0x10a408584b48eaf 0x1d6e172870e8eb3 0x1d423aec01b0cdd 0xc44248475f894e) (w 0x1d8e0c684e48ec3 0xe523b2c09901e9 0x1b4a3b3c2cb058e 0x1d9c1b34769877a)))) (q (q (q (w 0x9523b5c30b07a6 0x744247476d83aa 0x1dac3b4476f894e 0x124035476986ce) (w 0x1dae04d80f880d7 0x11f424181e50941 0x12be257827c83cb 0x19d23b8c2a3098d)) (q (w 0x1b423b9c0f7019e 0xeec1cd46d183de 0x9f422d87148eeb 0x1de604980f88eef) (w 0x3da274c51b09d1 0x152424e477b8196 0x2d41a1449d8a3e 0x1294245477d861e))) (q (q (w 0x1e060ec825a8eff 0x10da2a4c51f0a91 0xc443a0478382b6 0x109411b84cc8e83) (w 0x1384164854c8f0b 0x9ec231454d89ca 0x1dde2fe87768f0f 0x1e26264832b0969)) (q (w 0x96a3c5c16904ad 0x98c26c478d82d6 0x34c06a84fa89b3 0xf241e2827c8f1f) (w 0x95c0f6825a8f23 0x1e5606d82568f27 0x1e5e19583210915 0x1e5a3ccc063034d))))) (q (q (q (q (w 0x7b4272479b87e2 0x192e194864a8f3b 0x18960d386250351 0x7a23cfc1210815) (w 0x76412a41e98a92 0x744253848c8a93 0x1e8609081a283a3 0x1e8e12b808104a5)) (q (w 0xe623d2c6030731 0x198a3d3c27d0652 0x9ca3acc1f50eb2 0x1eae0c387a983da) (w 0x223d6c20f04b5 0x114c26a47af80fa 0x1ec6185849088a7 0xc2c24581ef0921))) (q (q (w 0x1ecc0ed84908f67 0x5a439547b58616 0x195414d87a68f6f 0x1e9a3dcc3470686) (w 0xad41cb47a78caa 0x1eee0948218872f 0x9f23dec2cb08c9 0x71410047bf850e)) (q (w 0xa9414e83448f83 0x1d4e26e87528f87 0xd1c1a180170c81 0x1f160c684648c83) (w 0x5e00a80170821 0x1e9a3e3c1bb09e1 0x1e9e1a38343050e 0x90a3e4c3230625)))) (q (q (q (w 0x139a3e5c1bd04be 0xfa423f445f88be 0x1a6625186988f9b 0x7b4223824b03b5) (w 0x116c27084e3058a 0xe2c1258446858b 0x18ca1c5c4e109c6 0x13ac1cd444789be)) (q (w 0xe4427646338892 0x93431943918872 0x139221cc44709ca 0x10ec12584ed070e) (w 0x17c41c583910872 0xb1413e82a50992 0x128c246848b010a 0x9a427142c58f2e))) (q (q (w 0x17c40f5810f08ba 0x21416284cb0cee 0xb16251848d0916 0xe2e22182c70891) (w 0x11da1c8c28505ad 0x17c07c443985d2 0x111e174855c8877 0x19222f8c04f01ed)) (q (w 0x1aca319c3cf055e 0x1aa42c6464980be 0x1f4621d85868f9f 0xb523e9c0930875) (w 0xa1416c47d585ca 0x110c3e282568faf 0x13e428847c58716 0x11ac09947d982ba)))))) (q (q (q (q (q (w 0x1c0a099c1a50342 0xe60d281a30072 0x12ca381c2570f46 0x1f6e27384e3065a) (w 0x86a3eec161021d 0x17b23efc127015e 0x9523f0c48d0a8a 0xa323f1c25b0306)) (q (w 0xfc4208428d8e4e 0x168c142859e8fcb 0x1fa61f8840a8fcf 0x68a3f5c1f104a5) (w 0x1d1a3f6c1490286 0xb2c23147ef84d2 0x13823f8c4e509c6 0x59431247638ec6))) (q (q (w 0x117422147f38352 0x95a3fac46902ca 0xfda3fbc1610c72 0x1fe6207840d08ce) (w 0x1faa3fdc46909d9 0x11ac27647eb83d6 0xd0c261848a8ffb 0x1ffe093821a8987)) (q (w 0x163a400c4a309c5 0x994129480387d2 0x150e2348542900b 0x201e1a186b90171) (w 0x202600b812b034d 0x682405c11f0f31 0x6dc08f880d80c6 0xbbc178827c823f)))) (q (q (q (w 0x4c00c81a6901f 0x84c3d784eb1023 0xa9436d48138432 0x133240ac4c90996) (w 0x12d419582790db6 0xaec0984817902a 0x11c40bd813b03ce 0x4c623984d509a6)) (q (w 0x4ee17b827705f1 0x7e41be803f04a9 0xec0b9417b83de 0x4243f682bb834e) (w 0x11ca17bc1490286 0x9ac3ca42f9882a 0x1e561e7868886fb 0x138a020c04101c1))) (q (q (w 0x1392070c4b104ca 0x55c219481984da 0xa9414d85d49037 0x1e9e1e987a68bab) (w 0x15c2201c3e90805 0x16e240ec34f06a6 0x15d640e857506a2 0x16bc2d6835f0add)) (q (w 0x7bc10945af8aea 0xd0414e86b6903b 0x208601d81a2903f 0x864109807d03bd) (w 0x208641081a69047 0x51e0a58147034d 0xa761a0829d0999 0x95412b81690f5d))))) (q (q (q (q (w 0x17de1db85f6904b 0x192a413c65707c5 0xcb43a9464b86d6 0x17261e985c8865b) (w 0x1ffa3a9c46b0f41 0xdc414e47a1816e 0x19361e7864c853b 0x118a3dbc0070f6d)) (q (w 0x49c2a047ff830a 0xcbe235832e9053 0x1592415c3e907fd 0xb9c2aa482d85ce) (w 0x20840c28172905f 0xa142e048318346 0x20d609488149067 0x2241bc0830921))) (q (q (w 0x73c0eb810f02c6 0x20d641a821882c7 0x10ae20587270855 0x20e6209827f03ed) (w 0x8a628185190451 0xe2e221838b08c9 0xe6a146c28d0821 0x89c2ec4465879e)) (q (w 0x14660ea87e08a07 0x139a2ecc3d309d9 0x72c08747e1876a 0x20f620a84bc9077) (w 0x1c0e0b584690e05 0x1ae241fc30b0915 0x33427d48418616 0x25c27d40cd819e)))) (q (q (q (w 0x210e06d839a819f 0x95a372c2b30dc9 0x211612d883b04ce 0x85232ec65d0889) (w 0x1ce60ea87390032 0x64091883b0429 0xd1c14d86508033 0xba4323429b8686)) (q (w 0x1f6c3c384b28ca3 0x4c10c47878fe2 0xa842664847802a 0x72c25a48498546) (w 0x49c0d444b583aa 0x213623484489097 0x18b62a184690c59 0x1f6e3c381890fb5))) (q (q (w 0x84a427c2a7073d 0x49441d48518252 0xe2429c2150432 0x714101403981ba) (w 0x1fac3f6810e90ab 0x8b4118810e8fd7 0x215e13282548fdb 0x191601f80430c89)) (q (w 0x2166117811d0431 0x15ba42dc1cd0425 0x16622b7c0a70132 0x162a2b5c56b0136) (w 0x15a62b785690136 0x1442b7c117032d 0xf4c18587b88b17 0xa6415085c88b33)))))))) (q (q (q (q (q (q (q (w 0x217602f82d88f73 0x81a42fc0d10ec9 0x15427c48618386 0xf4c05385ac80ab) (w 0x2196226881a90c7 0xd0a433c1d5091d 0x43432c486980fa 0x147e1d1851e8cb3)) (q (w 0x21ae1d383a30a49 0x147a353c35b0d4d 0x2bc10c451f874e 0x11e4411486d825a) (w 0x14f629e83ec90df 0x10aa438c00f0231 0x13f2439c40b028e 0xffa10fc221043e))) (q (q (w 0x5b40d244fd822e 0x21de06a84ee90eb 0x10ca43cc3810995 0xf14407487b889a) (w 0x6821e2c3e307be 0x28c277487d8222 0x98e131852290ff 0x222250c3190941)) (q (w 0x124c3964089863e 0x148e1e78398863f 0xf7c1f08379101d 0x1cb625184e486f3) (w 0x652440c0a301f1 0x3cc103488380be 0x34c43b48858332 0x45408984f710ef)))) (q (q (q (w 0x90c3e5888504c2 0x27443f41158492 0x21fe0ab82428f97 0xdda442c37707c5) (w 0xf261f083e30792 0xfac23f84a10905 0x16c02a43eb8a96 0x76e04281da80ab)) (q (w 0x80a1f5c53f07d5 0xfc414644a18ad2 0x9d429983628a97 0x6040c4844484eb) (w 0xa0c17082d286c7 0xa0e2958525055a 0x84c41088110f5d 0x205a169c1290f76))) (q (q (w 0x204a299c81503de 0x2ac00447af9042 0x10a415284ca9027 0x1fc2106c20d0962) (w 0x205e08684b103da 0x1c7234ec14d0d39 0xe0c266471d839e 0x84a443c2330846)) (q (w 0x1ba20f8c1ed03e2 0x47441146e9876e 0x222e1bb83de9113 0x7221bcc10306f1) (w 0x14435941c98a2e 0x145e09387ae80a3 0x1aa2446c34f0b51 0x36c422488f869e))))) (q (q (q (q (w 0x95420d825a908b 0x13ec02b80f68837 0x224e17385569123 0xf6a03bc0770391) (w 0xa1431441c99126 0x224e3fb85868c53 0xcda44ac4270999 0x1622140c281069a)) (q (w 0x43a44bc55b0d6a 0xcc416b417b82f6 0x103a44cc3db01f2 0x1e24266489b884a) (w 0x22761a783d68f13 0x58444fc1b50349 0x18fe31f856c9143 0x69a451c09b0875))) (q (q (w 0x132a452c1b7023a 0x43a258c4b1046a 0x182c12948a78456 0xb5c19883da8c17) (w 0x192632485889153 0x10f6021843d0e45 0x2262222c2b30889 0x161c02f872385ca)) (q (w 0x17c16b48998b42 0x22b61d586d69157 0x2264457c3d30b3d 0xea41d285249133) (w 0x22ce06880f69163 0x20ec42b48b58af6 0xb6c03748b7821e 0x3ee06580fa80df)))) (q (q (q (w 0x191a25ac4b50995 0x129c265464785ca 0x5140084235846a 0x51613f84088023) (w 0x161a204c2fb0739 0xbf428e48b980be 0xe261c484e685fb 0x43a28ec0930fa1)) (q (w 0x45c41547d18302 0x85437888129177 0x204e15980088de3 0x22f608684ab0fe1) (w 0x16c245fc18f1131 0x7a22bbc57706a2 0x4c33341e9863a 0xd1c00e8642863b))) (q (q (w 0x1e5c36f401d8432 0xd1e20383468f2f 0x77a203c4a31029 0xbb40f448c183de) (w 0xf6c1eb85d705d6 0xcec33741e9882a 0x2ac34042eb8036 0x4940a5840a85db)) (q (w 0x19be1d586fe8677 0x15f62b383510af9 0x172a340c3d31081 0xf3c4314841831e) (w 0x17e623585f890c7 0x1faa28bc4eb0a2d 0x11ac16947eb8c3a 0x1ebe27587ae85a7)))))) (q (q (q (q (q (w 0xf0e25483c30aa1 0x1cca150c2a10e91 0x1864189832304f6 0x12a60c2810e8627) (w 0x1a522a8c44d0b69 0x173c04547338136 0xba41c845cf87c2 0x230e1da83e08e93)) (q (w 0x12f2462c1d30011 0x11a422141318262 0x16ec1a785b0918f 0x23261f485c48b63) (w 0x1ada0d2c1650349 0x232e185864d0cae 0x1612444c10b1111 0x68a2c2c59d1166))) (q (q (w 0x44430a42bb8576 0x18443a459d84fe 0x183605a860c90eb 0x2336354835f0ad9) (w 0x2cc1a1872f0bb5 0x16ac2d3859f092a 0x1aa4466834f0692 0x125422681308bb7)) (q (w 0x16ac2d385a5082a 0x176c1aa87fb0b46 0x2142a041318d52 0x2cc33845db8436) (w 0x1aa41a4834f0b3e 0x22da098c8cd0262 0x1f72397c25704d2 0x22da3eec25b10ae)))) (q (q (q (w 0x22aa0b3c72f02ce 0x1cbe1a2827f05ca 0x167a42bc8c504a9 0x223e46680b3111e) (w 0xd241a7872f0b3d 0x1cbe2c3888f0d52 0xd3c447c3430b3d 0x20c35488b78692)) (q (w 0xc3445b408380f6 0xe8437c8482919b 0x169417283e907b2 0x43c2d3811d0c5a) (w 0x7541fa81bb0b46 0x682316c16904b6 0x9a431648cf8d56 0x18b60b4825704ca))) (q (q (w 0x23461a2859d0a81 0x167c2b680b30b32 0x1aa41a4834f06be 0x18b631680070b46) (w 0x1a7e234816d0d3d 0x18b6397862d0261 0x22dc2cf830b11a1 0x24c3548349069e)) (q (w 0x32c00385a301ea 0x1d3a316c62d01be 0x1aa41a7859f016a 0x240e987dd023a) (w 0xd142ce85da8e9f 0x167c05a877d116e 0x243548349069e 0x167c05988cc8b3b))))) (q (q (q (q (w 0x24354834f0ba6 0x4c41ea874f0b3a 0x96a098c62d0e5e 0x222cec16b03a6) (w 0x20e31681310106 0x1de2098c3c10731 0x20c2d4462d809e 0x1cbe0eb87608107)) (q (w 0x16923a7c46910e9 0x1d862d185a70806 0x1b223bec78b10ad 0x7bc3ce46c9810a) (w 0x16ac1d5857a83df 0x1e7604088368f17 0x1f762cf834f0d89 0x1ce217ec2ff05f9))) (q (q (w 0x116c37542ff8a32 0x5a412d445b84ee 0x1bae15883948a33 0x1ce613d82c70115) (w 0xac615880df0735 0x1a2241bc30d0c69 0xb2433546eb8dd6 0xe5a164c36d0cae)) (q (w 0x19321cbc00700f6 0xd943bb86570616 0x9ec183868890af 0x22de3df85c890eb) (w 0xad21a0c2990681 0x1be427848cd8586 0x31c0f980908df3 0x18fc2c440918186)))) (q (q (q (w 0x18fe029855483e7 0x14822b2c0530ac9 0x1014245452180fa 0x40c1f14405898e) (w 0xa2433948d185e2 0x7cc10185888513 0x201e43488068ce7 0x5c23ccc12b0f31)) (q (w 0x220a023c0470092 0x48444d41719082 0x15442dd486988d6 0x220e0b480088aa3) (w 0xc8e19183290d6d 0x86c3d080b50011 0x5ec3a8810e8653 0x1d540a5882082f7))) (q (q (w 0x5ee275817b023a 0xce23a8c0131095 0xd74292484b850a 0xed4360435786ae) (w 0x8b440e84ca86bb 0x37c3d681a0903b 0xe8431e47ad82d2 0x1f0e3e184288c7b)) (q (w 0x222244dc09509f5 0x1c05d48d38292 0x55c12448d58006 0xd8c0c3838891af) (w 0x8e21c4c4eb08ba 0x184450445d8c36 0x236e174855a91b3 0x237606e807f0c31))))))) (q (q (q (q (q (q (w 0x18f22cec0dd0b3a 0x12542d5463d84ba 0x2386094841091bf 0x1ea43d581090265) (w 0x1ea61f485c28267 0x1b3a471c1970b0d 0x9a412b46cf846e 0x1cd61da873491cb)) (q (w 0x1eba473c81f098d 0x43a3d7c231023a 0x59444f48e982ca 0x117e134845e913f) (w 0x7b60fc81ed091d 0x1fe22b3c68b0acd 0x1d74266468b84fe 0x624381475d8432))) (q (q (w 0x2140ee4703831a 0xdfe1bf88d091d7 0x17f61e783790bfa 0x332468c5af07b5) (w 0x23b607b80f90146 0x187a477c3fd0b45 0x91c016800d02a6 0x14920a9c0f501ee)) (q (w 0x149230fc34b069a 0x134a16fc2e305be 0xdac42b42e3892a 0xe54020839886d7) (w 0xc06f877c8083 0x11ac00b832e89a7 0x6a403081b890af 0x1e342c348f19042)))) (q (q (q (w 0x23d60e2824891e7 0x1c06e841d0c31 0x1a3634682f2883b 0x10a413c82a50969) (w 0xa960e581d50f12 0x229425ac6a10ab5 0x72c28b87510fa2 0x13ac46288470126)) (q (w 0x16ca28bc51d0416 0x63c236451d8c2e 0x75435883128c2f 0x145c05b809303a6) (w 0x83c3e985870a86 0x145e10588c5108e 0x222a358c4fb0c3d 0x1e463c886f30202))) (q (q (w 0x2ea22fc3c708bd 0xac2445c36706f6 0x1334264888b065a 0x1eb40c3810f0296) (w 0x37c1e9877d0c5a 0xc0e581d303aa 0xc05d820b0a2e 0x2ee2c381d30a2e)) (q (w 0x134e2c384d30a2d 0xcbc0d0814b0549 0x72c0ea87890c5a 0x145c0b4820f0416) (w 0x6a42758654854b 0x83c28b824d02d2 0xf401b82cc8c5b 0x18ec19684db0c5a))))) (q (q (q (q (w 0x1334264813b1116 0x74c0ea814b036e 0x59c05d80b30006 0x134c28b820b049a) (w 0x24c4678587054a 0x161c28b8169041e 0x5ec21387a4806f 0x145c126826902ce)) (q (w 0x21e431d8587054a 0x13340ea81d30166 0x82c05d80370702 0x104201bc7d309a6) (w 0x2ce275828d067e 0x226205dc2e5088d 0x5ac463413b879e 0x5ee1c3848a82cf))) (q (q (w 0x43a107c2e905ad 0x1a420a1c1430c36 0x5c3f942a5854e 0x4a4235828d0006) (w 0x43c08e82ba859b 0xcfe01b8218865b 0x130200ac0150639 0x60c0a1431d86a6)) (q (w 0x85410d876d0cd2 0x1f342d3438783aa 0x1b2223c5a50b46 0x4343f744d3804a) (w 0x145e1a785d689b7 0x118e3ff84db08c5 0x84219fc33f0425 0x8460578123045e)))) (q (q (q (w 0x48e0918231067d 0x230c19582c90b9d 0x14c2b142c987be 0xc2c1a383f28657) (w 0x214444c43478f62 0x9ac39443df879e 0x18361e9860c8b9f 0x122a2eec3d30bb9)) (q (w 0x119c3f4448b8946 0x18ee1e988368c5b 0xbb21e1c27b0785 0x11ac3cc42ed8456) (w 0x1db61e788c28e53 0x1ce23c4c46b0f3d 0x9dc14442cb8596 0x1ce600388dc8513))) (q (q (w 0xe5a381c70302cd 0x9e4191439780fe 0x1676003859c8647 0x11823ccc3d1104d) (w 0x9e4346446188c6 0x1a3623487c488c7 0x1d523cfc3d11195 0x8c410c840d05d6)) (q (w 0x20a175c425024a 0x8b410647a58972 0xdae1b6836a841b 0x1cd2231c27b08c5) (w 0x5ac3464735879e 0x1eb61ba86808d1b 0x212a28cc0df0a31 0x98422947c5814e)))))) (q (q (q (q (q (w 0x17c0d2858688a7 0x4742c341a5809e 0x11b60d0846c823b 0xf6c2bb85270af9) (w 0x16dc28e83fe8a4f 0x129420245778b66 0x1296349855a880b 0x15f63c4814b0ea5)) (q (w 0x76618781d90921 0x1920a0c1410d8d 0x15c2032c005000e 0x78c03b45b78eca) (w 0x78e2e986a880ef 0x174e396818d0da5 0x202a363c1b50e9d 0x2062369c1b709d6))) (q (q (w 0x1f241cf47538956 0x12a422447898736 0x89428144418882 0x22112c35906c2) (w 0xbb611582ed0bc6 0x161a1acc0a70b1d 0xddc266436188d2 0xd0c38383988893)) (q (w 0x177418586b90566 0xa141ac450387a6 0x23c2199c3350666 0xb84435470782da) (w 0x17da3e4c3d707b6 0xbc43c847cd81b6 0x8403542f18792 0x118c407406b80c6)))) (q (q (q (w 0xf2637987990cae 0x118e2d185df0b51 0xff614283e907f9 0x155a2efc4a30ced) (w 0x19de07a80a70d26 0x11b2379c5df021d 0x3dc104840d009e 0xf7442482990546)) (q (w 0xf3c27684af06ee 0x6243a2845f07ee 0x61412982570196 0x1e52206c26909ce) (w 0x94c28d874508be 0x103413484e7030a 0x1f82206c3b50ec6 0x9a420685e5030a))) (q (q (w 0x1036119886c830b 0x117e2ad88410ca1 0x1660aa80590c4d 0x10c20aac0a110c1) (w 0xffa15ec2b7057a 0x1c4a236c13f026e 0x142e396850b0bbe 0x177e0eb807b0c01)) (q (w 0x1f92389c8030b21 0x14440af474588ce 0x14462f5878c82bf 0x197a33ac6750c3d) (w 0x24c1c3437f86fe 0x1d8e35980f90b12 0x22ea285c5d30a15 0x175413e45d3882a))))) (q (q (q (q (w 0x17a42d445d58f36 0x30e19080c28f23 0x86410d814d1075 0x1f8600288288f37) (w 0x161a061c3270185 0xfa443d432780c6 0x1e5e3cb86b88fcb 0x4ae00b812b10e5)) (q (w 0x102e205814d0855 0xe2a215c0af0fc1 0x15429e438b8e06 0x14f60ab85e70bc2) (w 0x141c02a862707d9 0x6b40d784f7020e 0x1560ab88650a7a 0x23820d6c3410d6d))) (q (q (w 0x1a2c16b434188d6 0xf220cfc04f033e 0x11a41c543c98202 0xf04421438b82d6) (w 0x1dec392839e8a0f 0xbc38f861e8a7b 0xcda2f0c331005f 0x1a2e1ed80f9059e)) (q (w 0x682381c1eb0c01 0x226c1ab4725829e 0x94c0c387ea86af 0x11ac09481a310a2) (w 0xa9c37b855a8fd3 0x52441d8363036a 0x11ac0d18543009e 0x12d237bc16b0252)))) (q (q (q (w 0x211c049800900c2 0x150c0e986f70f76 0x18ac00444b58252 0x1e343f4807b0ea2) (w 0x11ac0b584b50c02 0x67e209819e896b 0x180404986ab065d 0xf3c44e85a08a87)) (q (w 0x16a41ce839f0742 0x11ac14687ed087e 0xca42cf816510a2 0x2403d807f0252) (w 0x1ee300854302da 0x104c3f6831d0b51 0x1d143fc856d0b3e 0x4c05787a10fe6))) (q (q (w 0x87403d80030036 0x11ac094860110a2 0x5fc27b4013896a 0x92443b84730486) (w 0x53c20984c1044e 0x6c3a881ab0ff2 0x240f0800b1022 0x11ac09481df0a82)) (q (w 0x12d400981bb0b2e 0x69c027876a80f7 0x1f441182390282 0x12d42358129039a) (w 0x1ea057c0bd0026 0x4a4057854111aa 0x12e405e859f096a 0xba40cf847680f7))))))))) (q (q (q (q (q (q (q (q (w 0x2be0da855b0356 0x5060b287f30346 0x7344118231021e 0x4c2358129000e) (w 0x59603d85a9096a 0x11cc12184d108fd 0xf9c124878f07d6 0x1fe4208814f0826)) (q (w 0x24005801b0ea2 0x8b416987070356 0x1504085810d03c2 0x1ec2d4816503be) (w 0x10b4235812907f2 0x169c00981bb0b2e 0x1c0a0407b896a 0x20743ab81df021e))) (q (q (w 0x1ec1a483530b52 0x167c009846b0252 0x2bc197407b896a 0x4c0e687d1021e) (w 0x5062c384b511a6 0x77c004810d0e0d 0x11ac09488d30282 0x1ec2b6842b0026)) (q (w 0x23a20a0c587096a 0xb4c0d181eb045e 0x4a403d856d0282 0x1ee2c3801308d6) (w 0x68c404814d02c5 0x506235812905a6 0x1f4408781890c21 0xfc40e781410296)))) (q (q (q (w 0x50600981290c5a 0x43c0e687790a81 0x12d40a080130252 0x234c19780af009e) (w 0x1502057c4b50282 0x5b43e881cd0cf2 0x12d409488d3015e 0x1e9a057c1410026)) (q (w 0x14842ed85410102 0x50403d80af05a6 0x161c09484b50026 0x11ac094840a8027) (w 0x161c169801307ee 0x4a4306828c80f7 0x1ec262858708d6 0xfdc23580170bf2))) (q (q (w 0x242c382d30026 0xfdc0cd803b002e 0x5e2c3846b0026 0xa34059833d073d) (w 0xfdc1a0846b0252 0x150400185870026 0x1894003803f0086 0x4c2358129002e)) (q (w 0xcec40840078b0e 0x94441d879b104a 0x4a400381610496 0x4c1fb85f908d6) (w 0x2ac32c40078b0e 0x102a00bc1730012 0xfdc003885108d6 0xee2c381290026))))) (q (q (q (q (w 0x1f4441083290519 0x180400d8129045a 0x1c428869d0682 0x161c235801307ee) (w 0x2d414640078076 0x156a00dc46b0252 0x24030803b841e 0x215c1a0827f0036)) (q (w 0xcbc027801307ee 0xea00dc587000e 0x18040f5810f036a 0x15f4027801b0f76) (w 0x9fc003832f0346 0x11ac09483f70682 0xcda003c0130b0e 0x138c2d5401b9072))) (q (q (w 0xcb4242818310f6 0x5430083e71062 0x53c00488111012 0x11ac09481a31042) (w 0x1c00985a50b0e 0x156c20984388077 0x10e13f820e807f 0x6ac01f807b83ee)) (q (w 0x5ca01fc55b0b0e 0xec004810d002a 0x11ac01f81a31042 0x4a400380650026) (w 0x52c03d403b8b0e 0xcbc0c0855b0372 0x11ac094803b034e 0x524453403b8b0e)))) (q (q (q (w 0xec029855a807f 0x184322832e8077 0x1c0e786010cf6 0x161c0da81b7021e) (w 0x6c26040658076 0x16a4032859f06a6 0x87401f822d0ada 0x73c30088510126)) (q (w 0x161c0da81b7021e 0x5a00dc03b000e 0x21ec2d5401788ba 0x1fb425481831002) (w 0xb4c2d28017045a 0x2ac00985df029e 0xca414683e70c02 0x2084003800903ae))) (q (q (w 0x1ca423581290346 0x5e2c3803b0036 0x16a443383530e6d 0x15b400b823105ee) (w 0xca403f80ab0b3e 0x87400481d70c02 0x6c16988210e52 0x11ac00980070076)) (q (w 0x152a009c5870252 0xa9c347401788ce 0x4c41e082fb0736 0xe6c31e82568037) (w 0x1a4421982a7029e 0x11bc0c9403b889a 0xc2c1b9403f9056 0x125438540658b4e)))))) (q (q (q (q (q (w 0x1fe3dc865e80f7 0x169a057c7450b4d 0x55c08a40b3858a 0x6f40e18054822b) (w 0x169a02ac115038a 0x1bec24041418f62 0x155a0a5c1c511ea 0x2642b6416380a6)) (q (w 0x5ce1da852282cb 0x11ec0bfc4910b4d 0x1d220c0c2fb07ce 0x1fdc087418380a6) (w 0x66e3c085a68327 0x67e2d5807b0b49 0x22420d1c2db083d 0xb7430f80a5013e))) (q (q (w 0x6f61ec83d701ea 0x187c3b1805d0199 0x165c1ec83d705ba 0x6f60de80cb01a2) (w 0x3cc06682811161 0x1f9c39040cd80ba 0x13ec00985310c3e 0x3d4352809f0b12)) (q (w 0x17c02b805d019a 0x3361d483a50b3e 0x32c2cb83870b11 0x3dc45986b30126) (w 0x167c23c80cd01f2 0xf4c2cf857b037a 0x1332066c3cf0b42 0x43a0a3c237028e)))) (q (q (q (w 0x161a0dec1b7036a 0x12b434241c380c2 0x18402241cd8e36 0x77e18585a6808b) (w 0x169a0e7c1cf0b4d 0x12ac2d341eb894e 0x89e24685a683ef 0x169a11cc48f0b4d)) (q (w 0x11e4259424387e2 0xb162f585a68493 0x169a17bc47907ed 0x12242d3430b890a) (w 0x77623c81dc863b 0x169a196c4a30b4d 0xc442d34307860e 0xc3e18785a68623))) (q (q (w 0x169a19dc4870b4d 0x75c2d341d583aa 0xcf623c83f483af 0x169a0fac47903e9) (w 0x1b7c2d343418cfe 0xe9633385a686e7 0x169a1e1c3c30b4d 0x11e438a43eb8dfa)) (q (w 0xfd629d85a687e3 0x169a1fbc5450b4d 0x1da42d3440b8b92 0x22e23c808a8823) (w 0x169a150c4790541 0x11e43bb441f8ebe 0x10e623c866a8857 0x169a21fc7410b4d))))) (q (q (q (q (w 0x1ecc2d3445d8f6a 0x11ce34c85a688df 0x169a23dc4790eb1 0x11e43db41d183a2) (w 0x121e26185a6890b 0x169a244c5490b4d 0x1a042d3448d8c1e 0x124641f85a6891f)) (q (w 0x1e1a251c5e50b4d 0x11e43ed44a788f2 0x12ae3b785a68953 0x169a256c7b90b4d) (w 0x11e432e44b38b32 0x130636585a6896b 0x169a261c72d0b4d 0x11e429944c58e3a))) (q (q (w 0x138e23c874689a3 0x169a290c8bd0b4d 0x1e7c2d345318d0a 0x101e20385a68a67) (w 0x1d8229dc4791111 0x1cbc2d3454188f2 0xb2e23c82ca8a87 0x169a17fc2ff0b4d)) (q (w 0x21d42d345458f3a 0x152e2ee85a68a93 0x1fe22bec8b70b4d 0x19a42d3459988f2) (w 0xc4e23c83128b93 0x169a2edc4790e69 0x184c2d3448b8916 0x7b60f685a68bbb)))) (q (q (q (w 0x169a230c47908c1 0x11e4223417b82f6 0xe1e1c385a6888f 0xb222efc4790e55) (w 0x11e42bb42c988f2 0xd1e1a385a68aef 0x169a2f2c7ad0b4d 0x10142d34015802a)) (q (w 0x136e23c84da880b 0x1e222f5c77f0b4d 0x1bcc2d345f988f2 0x140e28185a68c1b) (w 0x169a307c7530b4d 0x17542d341d983b2 0x184623c87e08bab 0x169a285c50b0b4d))) (q (q (w 0x19c42d345118a22 0x189623c88c08c27 0x169a315c47911d5 0x11e4003462d8f2e) (w 0x5e00b85a6800f 0x169a03fc07f0b4d 0x3342d34235846a 0x7360e685a6819b)) (q (w 0xde223cc5cb11c5 0x3f4076437986fe 0x1224441825681db 0x12260ef861886ff) (w 0x832219c3e90865 0x714223420d8216 0x22ec2c445a78b12 0x235a2e5c5a30b4a))))))) (q (q (q (q (q (q (w 0x1b842c6463d838a 0x197635085568c8b 0xbca03dc07b0b29 0x1a2413e850306ca) (w 0x152c25681df0586 0x206040823885e7 0xf120bdc24302f5 0xa9c23242398202)) (q (w 0xedc3884365876e 0x12b6359859e878b 0x80227ec4fd0b45 0x168a101c20310e2) (w 0x11e410783fb0b32 0x161c42084770826 0x12ca107c55b05d2 0x11740a0854500fa))) (q (q (w 0xa340b682f680fb 0x22fc009428d8012 0x11760cf85a887f7 0x161a23cc64f0b55) (w 0x2dc308416782ce 0x162a327c0830a8b 0xf3c37441b18362 0x13c04980fa8b17)) (q (w 0x16c62d885c681f7 0x165a333c7910b41 0x62c036447988f2 0x1e437a830280db) (w 0xa143568339062a 0x3e407a802b00ba 0xd241d0850a80f3 0x8b400c833e8317)))) (q (q (q (w 0xee42574019821a 0x64091810e8607 0x48e1e686888033 0x10da067c095019d) (w 0xf2218ac42d0cc2 0x6d440643b987a2 0xf36349855e8793 0xc8e18283230731)) (q (w 0x772257c305101d 0x1d74207466983de 0x10942758231024a 0x140c3268656881f) (w 0x119c2ec442583be 0x195e21e83f08c9b 0x7360e681f70a61 0x16242d180a700f1))) (q (q (w 0x1572298c3d30b3e 0xf3c2cd857f0e1a 0x167c2d485e90aff 0xb9c2ad459b87a6) (w 0x18fa2cdc57f0b36 0x58a31fc5650756 0x6ec35280930c0e 0x98c06886951166)) (q (w 0x20bc173882d0ab2 0x35433a83da8cd7 0xeac1d3857901ee 0x19ac1ec863f0b0a) (w 0x166c2bf83d30b3e 0x4f427f801e8757 0x294034806709e6 0x1a84160807101aa))))) (q (q (q (q (w 0x15541d780530d26 0xeac26780bd0af2 0xf6c1a5834d07b2 0x7e1e9859f0afe) (w 0x29404f80570d61 0x1dca033c6951166 0x19c2ac861f00a6 0xf6c1ec801f0752)) (q (w 0xb942bf83d30b3e 0x22cc2b5401f8afe 0x167c2b380530d42 0x1552033c01f07a6) (w 0x19c2a985590e66 0x7e1e9859f003e 0x2012033c85b10dd 0x20d2034c10f1076))) (q (q (w 0xf6a038c13b0466 0xf6205ec337059e 0x46416e82850e3e 0x13e427d850d0c3e) (w 0x3e406a805d017a 0x20a05ec43b01ea 0xf8208cc6010c0e 0x4f61e78799078e)) (q (w 0x184a160c3d10d0d 0x11a444f43ab87a6 0xde61e78378878f 0x121a1e8c3d30c61) (w 0x1fd4346448787a6 0xd1e1e9834689e7 0x1222095c46b0255 0xf4c191448987a6)))) (q (q (q (w 0x13fe45a85968647 0x19c20981111055 0xa340e74067899a 0xb4c1ef80ab0fa2) (w 0x4a4207840d0f76 0xf4c2758233065e 0x77c1cc413b8276 0x7660ec807c851b)) (q (w 0xf4c1f9831d0a69 0x28605085e085a7 0x11d409f844f0841 0xd24345413f88ee) (w 0x168c0c1855a865f 0x11de15587828843 0x6e227bc7cb09ed 0x1160b68363008a))) (q (q (w 0x3220dcc65b0b49 0x10ca064c23706f6 0x5b4222403f807e 0x8de38187ba82db) (w 0xb7416a82b907b1 0x4940a6859885ab 0x25604a84f8829b 0x2021b1c3750961)) (q (w 0x5243e84081861e 0x127a0a4c1a70352 0x6842c341a987a6 0x13d429482ac8343) (w 0xcdc14883da855b 0xa461d3886b0c3e 0xeaa19bc05d0f1d 0x77c31644458126)))))) (q (q (q (q (q (w 0x13d60b08586893f 0xf4c2b683510b3d 0x13c44943518b42 0x3d407c843b0196) (w 0x1b44265452989d6 0xf3c1a845538c36 0x81c0dd818086a3 0x16fa0c0c1170c52)) (q (w 0xd44354455580f2 0x16821a8c3cf0b42 0xc1c2f545598d16 0x1ab434585b28acf) (w 0xbec255810e8ad7 0x14b43044335866a 0x1c7c1d182e10e42 0x22ba170c3d707b6))) (q (q (w 0x1f3a1ebc5a1111a 0xfec34584ab814e 0xf5e45783d70b42 0x12c408783890349) (w 0x14320d2c35109d6 0xa442d5438989f2 0x1b5c02e81a50f1e 0x3d41a887850b2e)) (q (w 0x6961e9859f01f2 0x81c09f81350179 0x165c0e280d310aa 0xfe417285a50b12) (w 0xf4c2cf80f50972 0x154c0c940bd834a 0x32c02780bd027f 0x1e1427580f501f2)))) (q (q (q (w 0xbc36b40bd86a2 0xbe198809f05ca 0x167c1a5834d017a 0x22642d0834907a6) (w 0x4fa05ec3d707f6 0x15642cf413f89d6 0x167c25580bd07a6 0x2f605e83d307f6)) (q (w 0x1d2a0c1c1830ab9 0x1b5c17282850e3e 0x163c35a855e8327 0xd2c1a683be834b) (w 0x173414286d705ca 0xefe1d084088523 0x3e4065804f027d 0x1c7c17e413f81ea))) (q (q (w 0x1b5c142805d0672 0x3e407a802b069a 0x2f42d1802f805e 0xe4205ec8af0d52) (w 0x1c7c39e82ab0e2e 0xa142e682e50326 0x2f42d041938dae 0x4fc0278146817b)) (q (w 0xd4427580a70d66 0x51e3518349027f 0x4442ad8043041d 0x10e2c38841032e) (w 0x1f3a05ec3cf0179 0x73c109420f8c0a 0x2f41a881290456 0xaae0a487ba8427))))) (q (q (q (q (w 0x148217ec34f03d1 0x183c13681f702f6 0x2ec1ed417b817a 0xc44095800883ef) (w 0x2f412181cd0d3e 0x2f4066412b9132 0x1b4c00b82ba819b 0x13ac0848121036e)) (q (w 0x5e44c80bd07a6 0x1a2a090c6050391 0x1acc19581c9869e 0x4862cf8121014e) (w 0xd3c1a583a70939 0x1aa436b82810e16 0x1a941038597047a 0x6ac15d8111014e))) (q (q (w 0x2f427585a50c8e 0x167c10785ab1132 0x434095817b07a6 0x33444c821303c2) (w 0x3c41c981ec8257 0x7dc07e804b01da 0xd241c1837b0776 0x334047812b046a)) (q (w 0x12e2d080bd06a2 0xf4c2cf82e50ccd 0xf41ce408f8b42 0x75c004831d01b2) (w 0xb3409d83df0776 0xf4c119840d110e 0x3b61a88899017a 0x3b41e988970b3d)))) (q (q (q (w 0x23c025810f019a 0xf64014806e81e3 0xa607e83a10776 0x32c027863901dd) (w 0xa427586a50d66 0x3f402481b50b12 0x22641e9859f01e2 0x43c06680ed06a2)) (q (w 0xa62d0808f0096 0xf4c1fd81210b41 0x162200bc029002e 0x1e1413f83490d46) (w 0xa400b840f10d2 0xf4c2cf83511132 0x183c137810e802f 0xa605e80cd0782))) (q (q (w 0x22640db874f0011 0x12e35085628093 0xd3c025406f8bd2 0x1e42d9404b8e12) (w 0x12400f83c10096 0x1abc04980ab1026 0x226405e802910b2 0x5c1e9859f06a2)) (q (w 0xcc419582d6803f 0x2ec03783db0bd2 0xa61e9859f0b42 0x36415980450e9d) (w 0x13ac11582ed0bc6 0x21a022c3511132 0xc440eb80ab01ae 0x6d4363806b0012)))))))) (q (q (q (q (q (q (q (w 0xa407e8045021e 0x2f41a88899019a 0x16843de804a8053 0x24409804902da) (w 0x216435780930156 0x13ac00f80290212 0xf4c2cf83511132 0xa60538588803f)) (q (w 0x2f4022c1c90aa9 0x167c01483d30b3e 0x168400f801707a6 0x1a8403c855e803f) (w 0x5c1e9859f017a 0xe0c21484c88093 0x2f4085841f03d6 0x1bc2025c3510466))) (q (q (w 0x2f4363800903ae 0x1eba035c3510bc6 0x12c035810f036e 0x12e1a882331132) (w 0x24038830b0d3d 0x178c05e860703ae 0x1ae1a888990466 0x12c03580930091)) (q (w 0x14c200fc01f002e 0x7e05e801f002e 0x1262d9802900f1 0x6f445285ff021d) (w 0x168a025c4eb00c2 0xd241704061802e 0x101c20985ab099a 0x24c10c81110802)))) (q (q (q (w 0x167c030828500f2 0x2f41a8823307a6 0x60a030c08f002e 0x1842d980090096) (w 0x8cc26085430bc6 0x167c1a88899017a 0x5c00f83f307a6 0x2f4298401f811e)) (q (w 0x5e00b801f0097 0x2405580dd070d 0x2f40ea85190fbe 0x226200fc3511132) (w 0x1861e9859f027e 0x7c2cf865d065e 0x1ae047801707a6 0x18c01c82c50fc5))) (q (q (w 0x58446c88a1036a 0xe644c80bd09d6 0xd4411a8785021d 0x1a2c1a48063817a) (w 0x1ac1e9859f0072 0x22a2035c08f002e 0x29c2ab816305ce 0xe4322806280df)) (q (w 0x167c03580a700de 0x23c00b83d3003e 0x9fc43483348073 0x1840a385290692) (w 0x23c01c858d10c6 0x7c2cf8899017a 0x7c02583d3002e 0x14fa00bc3cf002e))))) (q (q (q (q (w 0xaaa00fc3ef09f6 0x24c0278129046e 0x1fea01cc0f501ee 0x17f40b2404b802e) (w 0x18e00b86cc80c3 0x1a5c2c3846b0071 0x12e02585868073 0xf0c1e5880f07c1)) (q (w 0xb7439f406b802e 0x1c600b84ec80df 0xed42fa847909ad 0x21e1ea83a1076e) (w 0x4d400783890235 0xafc0a2871e801f 0x179c0078622811f 0x17c21d80d501a6))) (q (q (w 0xfe40fd80070072 0x14941aa87c8800f 0x80a007c06f0d4e 0x87c25e87c10272) (w 0x114c08a800f0a1e 0x1f2a055c1c5092a 0x1824459869500ae 0x11ac2c340bd875e)) (q (w 0x2f416a808f00be 0x2ac35486d706aa 0xfe435380070b12 0x16942d4859705ee) (w 0x46a047c0630b42 0x5c3fe40ab8a1a 0x35e3758008819b 0x3b600b80d9887e)))) (q (q (q (w 0x5c0ef83c101b1 0x336066858681b3 0x199c29e81df0b3d 0x17c2d0808f05ca) (w 0x3d2078c0170026 0x13ea084c0f9066e 0x42e08480a3013a 0x1b5c1aa86dd0179)) (q (w 0x11dc085800f0d52 0x16942cb807d07ce 0x1a2a08ac6a70b12 0x4542cf834f014e) (w 0x18c2d4808f0b12 0x1692047c0f10b42 0x1e0318597000e 0x2d41a38659042d))) (q (q (w 0xdbc020867d04e2 0xf7406c863709ce 0x1e5429a86eb0ece 0xed40ef82f3051a) (w 0x192c2be40b5802e 0x85a06cc3b10766 0x75c04083470bda 0x1bac07680410cf6)) (q (w 0x14d406c8549051a 0x10605a801703be 0x65427c81350155 0x35406980a50c46) (w 0x1042cf80390876 0x1694009815700be 0x18c1fc80070b2e 0x1db2003c1fb011e)))))) (q (q (q (q (q (w 0x5c1da82c90a9a 0x1061b783aa8073 0x156a040c1650ce5 0x217c349856d0206) (w 0x2042c440ab81a2 0x2ac07f857a8103 0xae437181b28157 0xb7c28a83ad08ea)) (q (w 0x88410f85050a6e 0x24c1a4888e816b 0x2d442a86830d7a 0x97c130831705f6) (w 0x113437f826309e2 0xe42d5845d00aa 0xf540e280810156 0x16942d48597011e))) (q (q (w 0x5c00380630b12 0x15b42fe855a8073 0x2ae068885f0d26 0x167a035c10100d5) (w 0x1a4c35980cb051a 0x15ec035855b00a6 0x16242cb83b50156 0x1942cf4053802e)) (q (w 0x1c2c35283a10926 0x15ec23c80d109b2 0x5c2d5844d0b2e 0x14fc1f6887a80cb) (w 0x20407a81090482 0xa92035c58902ca 0x32c29f846507da 0x167a040c0f50212)))) (q (q (q (w 0x20404980a70082 0x16ac03283b700d6 0x16942c4803900a6 0x23c03183f90b2e) (w 0x1a542bd4007800e 0x10630885868073 0x161a029c5450f49 0x21f42c3406b8e4a)) (q (w 0x14e00b8052811f 0x1162055c0170c9d 0x1aa436b835506b6 0x113c23840b585ca) (w 0xdbc2cf40ed857a 0x3d427b822881e3 0x10cc01a823f02ee 0x4560f3846d0862))) (q (q (w 0x3d408380970129 0x45401a823f02ee 0x79c23684310866 0x2562fa84e6806b) (w 0x91403981c102a5 0x2542d5409781ea 0x16a405a85a0812b 0x45621680070b46)) (q (w 0x4f42ad810109fd 0x16ac3f382e9059e 0x46e16d8115000e 0x6442c38469034d) (w 0x4440d580f7009e 0x15ec2c588da8243 0x46c30a812101a2 0x165c17c847105b6))))) (q (q (q (q (w 0x1c2d185a9082a 0xc941f8411b822a 0x32c0b983b509c2 0x112c1ea80948243) (w 0x110c23488b88253 0x4a412e8247029e 0x46c225812101ee 0x16ac2cb833d022a)) (q (w 0x6c2bd4115800e 0x5c2cb80cb01a2 0xd5405e85888037 0x1b5c353858700a6) (w 0x165c02f87e70d52 0x168c20a88ef01da 0x19842d2801b01ee 0x6ac03540538b56))) (q (q (w 0x1ae17c881b0866 0x124c04b846d0979 0xed404a84e104ba 0x14c2d0806b0896) (w 0x44400d80f7009e 0x45433085a507fe 0x16a42cb85ab082a 0x1be2029c0070b46)) (q (w 0xb8c26a83a1047a 0x1ae00b80cb092a 0x1624200827f0351 0x15b4083821f026e) (w 0xd7c2cf851f10d6 0x12ec1a4834f06b6 0xe8c1308295097a 0xb8c26a849b074e)))) (q (q (q (w 0x1a5a04ac4950b2e 0x2ac005858710ee 0x149410f85890f4a 0xd6c2cf84570c12) (w 0x145c04a86e706aa 0x175c41e84150b2e 0x14c24a80070b46 0xf9204ac0170b52)) (q (w 0x7042f982290346 0x894278856d038a 0x148c22a845705f6 0x344043857b00d6) (w 0xd2424a85970196 0x234004406b8b42 0x9c010880f021e 0x31406383e5078e))) (q (q (w 0x161c2ad869f0206 0x3dc027805f0d26 0x24c05f856d010e 0x2542d0806b01ea) (w 0x175c41e8349043a 0x14c24a85a3067a 0xd2013c0070b52 0x169422e883d089a)) (q (w 0x168c2cb80270cc2 0x14c24a84cf000e 0x3cc03c40278b52 0xa9c2cf80358fae) (w 0x1ae163854e80a7 0x1e8410c81cf0291 0x21e05b8469024e 0x18ba046c6970095))))))) (q (q (q (q (q (q (w 0xeac00e8349043a 0x35a04ac01703be 0xe842814097802e 0x2ae35486d70692) (w 0x1e94007800b09f5 0xcc156400b802e 0x2941c882d9056e 0x2061db8080814b)) (q (w 0x162200ec0170039 0x16ac007800b0216 0x17a4055859e8017 0x16842d4802705ca) (w 0x1094029839a817b 0x32c068857b076e 0x14ca029c0170b2e 0x31600b81df0ca6))) (q (q (w 0x168c01380530119 0x1f72046c0bd000e 0xf04098828d05f6 0x34c2bd800b002e) (w 0x165c06580d101aa 0xd240f4400b8b46 0x167a05ec4cf0756 0x2f626780bd05fa)) (q (w 0x27c041849f0b3d 0x3c08584fb0b12 0x17402b80bd0b56 0x2c07a80f70126) (w 0x9c2d185a90b2e 0x5c003808d07e6 0xe641db857a8017 0x3e00b80cb01a2)))) (q (q (q (w 0x3c07a80930129 0x168c2cb81df00fa 0xd41b2857a801f 0x156a01ac0cb01a2) (w 0x15b401a869306f2 0x3c2cf80790136 0x2c2d085a30b2e 0x9c2d4808d07e6)) (q (w 0x19844774007800e 0x3e02e88808017 0x9e00b8371025d 0x1c9c13e83070809) (w 0x1754004812d015e 0x130422082af0566 0x119c12182eb0a86 0x176118853a806b))) (q (q (w 0xd241d0848f012d 0x77c35486d70156 0x1dec3e984b280f3 0x1044473408d80be) (w 0x25600b81df065a 0x198c04bc2fb0e09 0x422055c0170d6e 0x1382057c275019e)) (q (w 0x124c17d854f0ece 0x1cc205ec47f0906 0x9fc143885d0c06 0xc143df40cf802e) (w 0x34e00b8343068a 0xc6418040d586d2 0x14bc06bc48308fe 0x23d41f4815b0002))))) (q (q (q (q (w 0x28c04e86a5038a 0x6fc31040ed81ea 0x3e4103805b038e 0x81c03b8204820f) (w 0xae015811700b6 0xc40ba84f902bd 0x28c07986270ade 0xcc3ea4031813a)) (q (w 0x3e2019c05701ee 0x167a015c0f50056 0x15e0498029018a 0x16e0b280a701e1) (w 0xce203bc0170161 0x55400f80a90302 0x45c142862900b2 0x62c1ec401f885a))) (q (q (w 0x5c05e40598d52 0x12340ed848a8153 0xbec42784368163 0xd1205ec0170906) (w 0x5c1f140c5802e 0x45600b83dc81e3 0xe6a08dc0170bdd 0x5c1cf4121802e)) (q (w 0x4ae00b83948253 0x1952096c0170685 0x5c344412f802e 0x4de00b86b8826b) (w 0x22a09cc0170e31 0x5c145408b802e 0x4f600b86c28277 0x18d209fc0170ecd)))) (q (q (q (w 0x5c3204145802e 0x52600b8642828f 0x18620a9c017103d 0x5c3724155802e) (w 0x57e00b829c82b7 0x1dd20b0c0170535 0x5c0414163802e 0x5b600b82ca8107)) (q (w 0x1baa098c0170261 0x5c158417b802e 0x60e00b83968303 0xa220c5c017100d) (w 0x5c4214191802e 0x69e00b83128347 0x1ce20d4c0170f85 0x5c2ce41b3802e))) (q (q (w 0x6de00b841c836b 0xbc20dec0170bf1 0x5c0d641c1802e 0x71e00b862c835b) (w 0x221201dc0170075 0x5c0a541c9802e 0x73600b86ee8297 0x8e20e7c01705e5)) (q (w 0x5c39d41d7802e 0x48e00b812283b7 0x4620f3c0170a0d 0x5c1464119802e) (w 0x7a64268586802f 0x161a0b5c16b0b0d 0x5a42c34127824e 0x6760ce858682d3)))))) (q (q (q (q (q (w 0x161a0f5c61d0b0d 0x47c2c341ed890a 0x80e3ef8586823f 0x161a102c7a10b0d) (w 0x63c00842138efa 0x11e0c780468023 0x161a10bc3290b0d 0x13cc2c341338266)) (q (w 0x6d60da8586843f 0x6da110c18f0c15 0x14642c341b7831e 0x8a62888586844b) (w 0x161a115c38b0b0d 0xdfc2c342359106 0x8e61e48586846f 0x10a08cc1190b0d))) (q (q (w 0x63c0134043831e 0x17602e8586804f 0x161a0c7c5450b0d 0xc7c0a94087810e) (w 0x8742cf84cd0996 0x80410383490142 0x71408b86a90dae 0x165c2d185a105ca)) (q (w 0x165c00f85a28143 0x12c05080950b3e 0xba40e6401f800e 0x81c030855a812b) (w 0x7142d181170362 0x186025801f0b2e 0xddc2ee841309f9 0xcb4059845b07ce)))) (q (q (q (w 0x7ec00f804b00c2 0x42c141401f800e 0x1bc36b80330746 0x10b42d185a10b56) (w 0x156a030c597003e 0x2561b683b9012a 0x1084050c1010381 0x98c2bd80950b3e)) (q (w 0x16ac2cb81c500c2 0x168a00fc007003e 0x7ec02b80f500a6 0x167a00fc061003e) (w 0x24c053805b0756 0x18c00f40538876 0x14941498508803f 0xcc08540578a56))) (q (q (w 0x186188817e80b7 0x3b2059c2790605 0x168c2d286610036 0x16f2076c597003e) (w 0x2d62da85c3016a 0x1b5c24182a7077d 0x16ac2d286610d22 0x105c38741b18b42)) (q (w 0xaa4085852505be 0x169c34884770932 0x168c2d585a50cc2 0x3b42cb801f03f6) (w 0x9fc06240ed819a 0x124c0a5410b8692 0x9742bd83c109ca 0x18f443f80d10b56))))) (q (q (q (q (w 0x16940e2805502ae 0x15600f80ed0b2e 0x7ec24688170161 0x1c2058c055003e) (w 0x2c600380b103d6 0x1c02cc2e500b1 0x1492068c5a100aa 0x1bc02d83a3052e)) (q (w 0x165c35486d70eb6 0x3442d085ab0b4a 0x154032405b803e 0xf12032c01f0b4a) (w 0xf541c080650be6 0x1be02d80070162 0x17dc2cf81010841 0x59407a80cb00fa))) (q (q (w 0x16c02a81fb00ca 0x2c4037801f07e6 0x1940b2808080fb 0x1542d585a50b2e) (w 0xfe4037801f00b6 0x14a00fc0b100fa 0x7e02d801f00aa 0x14e2d488df088d)) (q (w 0x162202ac27b0165 0x3142cf401f803e 0x1c8c049834904fe 0x17c21d86a91156) (w 0x1962d082e500b7 0x19c312406f8096 0x15b411986bb0232 0x24c006804106ae)))) (q (q (q (w 0x1c00d80f501ee 0x6e00985a30692 0x1a6c0c980af10d5 0xcc00d85ab089a) (w 0xf6c1ec86dd0636 0x169400985a30cc2 0x6e00384b905ca 0x6a013c423004d)) (q (w 0x7c2d082e500b6 0x42200dc06f0b2e 0x1e4435859f0e86 0xf643878543052e) (w 0xb942d285970d52 0x1bc2d583f30b42 0x4c02c801b003e 0x6c00f80070b42))) (q (q (w 0xb4c102401380ca 0x5240a38487010e 0x7d200dc1df003a 0xc14147829906ba) (w 0xdb416081a9018a 0x165c04a8038803b 0x6b404b854e8073 0x2ac13b81150542)) (q (w 0x24c01c404186da 0x7c02e818f003a 0x75a00ec0070026 0x1ccc356857b0692) (w 0x10841bc856d0136 0x742cf80398b2e 0x15a200ec5a30026 0x82c224405986f2)))))))))) (q (q (q (q (q (q (w 0x77c1f5814102a6 0x1c40f5836d0036 0x167c01c80128037 0x7400f80070036) (w 0x22d200dc5a30026 0x167a00ec59700be 0x168c01c801d012a 0x6e003801b0026)) (q (w 0xdb40ef81ad0d81 0x16e066801a8073 0x5c402180350371 0x4c02f801d0142) (w 0x16c003801f0036 0x197c17786c0800f 0x60a009c1db01a6 0x197c05c86c105de))) (q (q (w 0x1a009c3790026 0xe3c334401b8476 0x51200ec0070bbe 0x743d1808509be) (w 0x7bc253401d800e 0x1c13585cf0782 0xb4447688b0803f 0x15ec47786a70dae)) (q (w 0x16242d08661062a 0x53c00f80358b52 0x13a200fc4cf016a 0x173c1e08131087a) (w 0x1c06d826b03ce 0x13d4025801e80b7 0x144c0ae401f800e 0x118c23888b102fa)))) (q (q (q (w 0xcc35384150dae 0x168c17280350af6 0xd600d85a90b42 0x1c1be84cf016a) (w 0x171a00fc04b003e 0x168a02ec5bf0fca 0x19e2d285ab0fca 0x1be2d985510865)) (q (w 0xd2033c14f00cd 0x67c12e825701b6 0xd600385a500ce 0x16a2033c8ad0af5) (w 0x7e025801f006a 0xd63f288ad0b01 0x3d40f287cb0a8d 0x48409580cb05f6))) (q (q (w 0xe8418d8437054e 0x1aa436b803307d2 0xd403ec5950b82 0x7b43158154806b) (w 0x206003879304b6 0x16d2043c3e90b81 0x72c003406f80de 0x25e1328006812b)) (q (w 0x1a050c16f000d 0xb1400340af82d6 0x2ce06f80068163 0x1a068c0dd000d) (w 0x94400340d381b6 0x376126800681b7 0x1a06fc253000d 0x96400340ed84ae))))) (q (q (q (q (w 0x46612a80068213 0x1a095c25b000d 0x13d4003413183aa 0x51e0b48006828b) (w 0x1a0a4c1d3000d 0x9a4003414b8496 0x55e133800682a7 0x17ea0aec24f000d)) (q (w 0xd0400341698036 0x5be1d2800682d7 0x1a09cc139000d 0x11cc00341718336) (w 0x60e0e8800682fb 0x1f620c7c1ed000d 0x38400341938036 0x66e1be800681c3))) (q (q (w 0x1a0dcc83b000d 0x128c003415b82b6 0x71642980068383 0x1a0e5c2ff000d) (w 0x60400341cd8426 0x74620d80068303 0x1a0d1c1a3000d 0x138c00341d38b92)) (q (w 0x75e479800683ab 0x1a0f2c21f000d 0x211400341b38366 0x6d60da800683cf) (w 0x1a0f6c221000d 0x6dc003416782ce 0x7be2308006836f 0x1a0fdc63b000d)))) (q (q (q (w 0xcfc0034201844a 0xde01b80068417 0x1a0a1c143000d 0x177c0034213870e) (w 0x5600a8006843f 0x1a110c4db000d 0x1f340034185830a 0x8a61148006844b)) (q (w 0x1a115c22b000d 0x1e4c003403b8076 0x8d611a80068467 0x1a11bc237000d) (w 0x64003423b918a 0x8f61e880068033 0x1a11fc8e5000d 0x6c018400780d2))) (q (q (w 0x6e00d802a8063 0x19b2015c04b0b49 0xef430184dd06ce 0x582034c1210232) (w 0x139c04983bd071a 0x1a4065815d01ea 0x1a6070823d03ba 0x43c03486d90115)) (q (w 0x10dc22582a701c2 0x168c0a783e90866 0x12c02a802b028a 0xbec0aa4055803e) (w 0x29c14280cb0672 0x43c034859f0d4a 0x10dc22582a701c2 0x16342d9851d0866)))))) (q (w 0x53c00f804b00aa 0x1560158147028a 0x1b5c15383a10345 0xd403e844d086a) (w 0xac02a806f006b 0x53c00f84b90096 0x57 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(3,1139511322582794408),(5,1053968764763004998),(7,450567),(8,126455045496879),(9,41376968024649069232171032028288000134),(10,100614911615090),(11,120960708722802),(12,136901479989383),(13,513466986060439574),(14,76473302761647025555849331),(15,9150621011631749881902),(17,62870636635062723996123271),(19,9187519004480523280431),(20,12214525975),(21,8486511180289959419950),(23,517970588506726487),(24,3911173644627768205335),(25,794635),(26,623991299749614837741365501994),(27,136901480046743),(28,9187514500331475755122),(29,84670784823394),(31,4243233078741328805926),(32,616564870211082537489744683106),(33,79172555104270),(34,9150620951152905871382),(35,8633846428353745231919),(36,8486511180286134059095),(37,1925166),(40,47832447180817),(41,9298276034515498328114),(43,15053020594641400627276),(44,1013427576117534743),(45,139104865312925),(46,76171477256676090655367210),(48,124256760520818),(49,1925351),(50,1835055),(51,10470006881),(53,9335151509913944686795),(54,62871116281949231200190600),(56,238),(59,1040450275608043655),(60,118207298814049),(61,76169041795563252294844470),(63,1013431426623348850),(64,8633895975097075654702),(65,1117019163707097185),(67,9298194909241348546659),(68,10183021592041931055122),(70,14429339695),(71,792727002435403815),(72,534854175943384603354314457224),(74,12282405043),(75,16980091061),(80,15771984011),(82,262474421378404430624191561742),(84,9335106464563835191346),(85,75264118746180302953930850),(87,15771983918),(88,98415552807026),(89,1269899),(90,9150639029331612893290),(93,15033565265),(94,5682115147490138669098),(97,7859263322892843270280),(98,118761685827734),(100,75263159303789047847223432),(102,1892398),(103,9335092951021811613743),(104,1269907),(105,1286299),(106,1040449725114032278),(107,12470516961666646032402),(108,1040455223813529714),(109,12013887643),(110,12685041819),(111,12617924778),(117,121508719665298),(118,12617859226),(120,123709555343520),(125,10403111055),(131,284758549830665695489943715862),(132,103366039781530),(133,118207567044679),(138,123709823844560),(140,12617924762),(141,118211527385238),(142,100616656707630),(143,765704855117422638),(144,14765605018),(145,76170960720871012934713500),(147,100616522227758),(148,14094516378),(149,11946770586),(150,118761685926038),(151,14094540954),(152,12282388594),(153,5111635216467800313120342752149550),(154,128657626120396),(155,118761685926023),(156,15772385419),(157,1040450275608289415),(158,130307229155533),(159,15906521293),(160,124259243802738),(161,101716369662106),(162,11611234350),(163,11476754478),(164,12282388627),(165,12685041835),(166,8523287576497140080755),(169,16980091053),(170,128656954572938),(171,12684992669),(173,15772303499),(174,12684976283),(175,1121514518809747640),(177,111064097464474),(178,10200997911),(179,129758144512046),(180,12684861564),(181,124258908299378),(182,130306490867827),(183,100616455241842),(184,93468824330354),(185,139103322128538),(189,128657626120331),(190,1139547610090496114),(191,124258908258418),(192,14765629579),(193,136904365744242),(194,139103321907373),(197,7969961829223347151000),(199,819739803905843246),(200,118210990121095),(201,1697298636805591089158),(205,16979935389),(206,131403519189038),(207,1135035757078929468),(208,792727004046802990),(210,1035927979517853783),(211,8634040081488521805939),(212,1049465171444301974),(214,1035946675981140177),(216,76170960747899204009877554),(217,15704711315),(218,100615448584238),(219,15704678447),(220,100617327837352),(222,963881381267652723),(224,103366375325810),(225,79724190720046),(226,1040432681274671254),(227,76171477238713925323776114),(228,1121520016233693344),(229,9298276030114297864306),(230,846777345595457582),(231,120960709173362),(232,1135006074090520730),(233,100616723710066),(234,846776797584769139),(235,129204562903086),(236,1017931725500735602),(237,1121523315238314134),(239,14430134386),(241,9150621011629736509537),(242,1058470168857100334),(243,100616723824797),(244,1058470170803388462),(245,16040878126),(246,1053945678844493871),(247,1067481768238956659),(248,103916131229862),(249,136351656902713),(250,9298280537014675341427),(251,123154966782040),(253,14765711507),(256,11946516526),(257,824256598612434990),(258,968374537145081902),(261,136901547188390),(262,1139547610358931637),(263,1117015867252981814),(264,824256599686324359),(265,100615649935474),(267,7932924208294592069678),(271,819748601005752435),(272,1139510772894089331),(273,544999332492271641),(274,15100805277),(275,134155586650226),(276,8670663344861400154158),(277,138554237534254),(281,12148097178),(282,94018043166766),(283,846761401334513710),(284,6383339152709354840110),(285,100617327558790),(287,139099832139930),(292,1117027411990839411),(328,477438191860392023),(336,1135044009322422387),(379,15705333875),(387,14295916658),(391,118211661160562),(401,126458267345050),(403,79724190687278),(406,139104933027954),(409,1035927975759634514),(413,134704335839346),(414,15436898419),(428,1035927976699158551),(432,16040943662),(433,1139547609352282265),(435,136903762043084),(437,1139539913442271447),(441,9298276030116244635762),(443,136904298930380),(444,15100747921),(486,126453501706266),(501,1121520016703463538),(504,9335169523761758765171),(506,124259646742642),(507,124259109585010),(510,544998784011919447),(513,517972787932479526),(517,118761685827698),(533,76473708734155476956676211),(540,9335169523761758806131),(541,385046),(542,15906463915),(546,118761685139479),(558,1135043461243625532),(559,79173226684463),(562,123709823729818),(567,124259243827314),(573,76171514150217021142925427),(580,1053960520640577650),(581,1139547610090717298),(582,1139547610090455154),(583,118761685311602),(584,134155586953330),(592,7896026202246511779890),(594,1179674),(595,76473708729631534216478835),(596,76473708729631534216519795),(598,14361747470),(599,1013428127820030097),(601,118207835979890),(602,1062978718233084019),(608,1121520564311597170),(609,1139547609687883890),(610,1139534962821079154),(616,76171514150199426742018163),(617,62871559003791606865297543),(631,213856219643910),(632,563016481592983602),(635,2029376059480614297610),(637,224851335921670),(645,1139547609688113266),(653,136355885244595),(654,8634112177563386011744),(657,123709823795354),(659,9298122869241979609168),(668,66526292623385),(672,1053968764359983142),(673,124257096065138),(677,120960709116018),(679,1139544861848600780),(690,138548129792015),(691,136904366006386),(692,117659959230487),(693,1035951065503817750),(698,1117015863091470423),(699,70730646958599258543751206),(727,1117015867252736089),(728,9298276029016866521177),(731,1008889885857603610),(741,8634112154473641869359),(744,1117019166458323040),(745,4464630038625643847727),(747,66528238952536),(748,1949911),(749,76473192180279369501606003),(754,1121514514984001650),(760,1171482),(766,139103321661585),(774,9335174016363585175666),(779,131407344877615),(784,32340684347767820887670790),(789,950359589014364275),(793,129207717437594),(803,68726658179120),(804,12214525999),(805,123709890961623),(806,15772475607),(808,68726657777681),(811,76473708666594335116320883),(815,15101305032),(816,128658296430691),(818,1135043461982617789),(823,4612231017211399774237),(827,100065222516762),(829,118209782145162),(830,851278746333962378),(841,213009),(843,385050),(848,180241),(850,5838921754),(852,794712),(857,5838921742),(863,7248551984),(864,1121520017039089872),(866,56630755123282),(868,116010826260627),(871,136901614207129),(874,9187514500331140169928),(875,794716),(877,128108541313191),(886,1949921),(895,563016481593188444),(896,1237018),(904,123709823844512),(905,8634112154473641828406),(934,7932924198948072251536),(938,1121523865061089449),(946,3691200537),(952,1121530462131069129),(962,1121523315305160857),(965,138548934877277),(980,9150638968851158327395),(981,1135011021960126620),(990,138554371711148),(994,56630687973431),(995,806213060897169490),(1002,6510166030),(1010,563013182521401386),(1011,15436791879),(1016,1139544861848338604),(1031,123709286916241),(1034,1121530463070388391),(1049,1135033558256771143),(1054,66528238952504),(1056,9664077871),(1069,828762948898177171),(1098,1121515067961442473),(1105,5838856217),(1109,5369282607),(1110,8389402653),(1124,9298212923639857995875),(1126,128656887865482),(1128,9150593984534414106704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563551,get4 s2563551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xea404e84fb00ad 0x3c01980f50636 0x32c35486d705ca 0x16442da85830102) (w 0x7fc054400f8336 0x1b5c16883a10806 0x3d407b83e9086e 0x43a019c0810196)) (q (w 0xf342b9811f06c6 0x88404c80330012 0x32c07a80d10166 0xd62019c5890102) (w 0xbe07a86a9005e 0x15622881750d7d 0x1cc03a87130905 0x1540c94057813a))) (q (q (w 0x167c0198055805a 0x3dc006800f005e 0x20406580f500ae 0xdd40c880aa801f) (w 0x242db86a50b3e 0x3c017c58d0a3a 0x20406880b30196 0x17144568582801f)) (q (w 0xcc02a80348067 0x34c00784b9005e 0x3dc00680d10166 0x20406580f500ae) (w 0x3e025801f0056 0x7e11a80b100c1 0xae0a080db0911 0x83c05380450b41)))) (q (q (q (w 0x51c015802f8b3e 0xd602583f3001e 0xcb4246814b0fe1 0x15614885bc808b) (w 0x15422682d10869 0x55417d83391066 0x1a94359856b0196 0x53c2d08589014e)) (q (w 0x1140a3802b0b3e 0x12c01a83f3028a 0x71c0044035801e 0x1682022c1df03b2) (w 0x1561f981d900f2 0x142c306838d047d 0x122c17d83330692 0x1542cf802f0306))) (q (q (w 0xd4007804b07e6 0x3741c684c2805f 0x186027808e80ab 0x11425b83f502f5) (w 0x116237849103be 0x102c087829f0191 0xd9c13e815701d2 0xc05c80eb0246)) (q (w 0x12242598017025e 0x16da034c1df01da 0x123c2f283490d52 0x1a406580b30162) (w 0x50423780450ace 0x12c1f9858903b2 0x1a60178035001e 0x29c3598061040d))))) (q (q (q (q (w 0x5a432385a480c3 0x1622037c1ab0f56 0x6ec037806180c2 0x1622037c0ed0256) (w 0x167c03780cb0d4a 0xbc034859f0092 0x3e007804b006a 0x120c11783e903c5)) (q (w 0xbec10c81bb0372 0x69c0aa8205016e 0x49c0028147028a 0x1c0410d402f8106) (w 0xbc06580db006b 0x20c09384cf016a 0x2d43e385c28093 0x554017820505f6))) (q (q (w 0x20c0028147034e 0x16c4337805c805f 0x8142bd86a90066 0x12401780db01a6) (w 0x2342017c083029e 0xac019c2e50406 0xfcc041802f0262 0x36c05e402f828e)) (q (w 0x4442d682170376 0x53c28e857707fa 0x1262da85b3028e 0xbec2d685390ae1) (w 0x5ac004802b0406 0x174402481310a86 0x12c1f9802f0b72 0x7da015c147001e)))) (q (q (q (w 0x814108811f0b5e 0x54c003402f8106 0x974017845d000f 0x1984241402f81be) (w 0x682024c15505f6 0x1a62f880530952 0x25402480cb01ba 0xc093802f0376)) (q (w 0x20a017c5a10106 0x80c2ba40338066 0x16cc00485ad0d8a 0x8040a082fb0066) (w 0xbc098854302d6 0x12c00783f30056 0x8c408e820a8057 0x216c0fc8814805f))) (q (q (w 0x3440e6810f045a 0xbc0a28019046a 0x149a019c00f0056 0x80c00382390176) (w 0x2400c8127040a 0x4ac10080d1005e 0xcc01781e701be 0x82a003c00f0056)) (q (w 0x8fc0d8404989a2 0x1be01781b90376 0xe840c484e70f15 0x2ec2f883d90342) (w 0x37411d81270472 0x12c03780cb0166 0x1c0dc803303ce 0x1e007802b005e)))))) (q (q (q (q (q (w 0x64037c1270471 0x34434980090aba 0x1ce09582010196 0xee11f803b0b75) (w 0x1a4c11d806f0ab9 0x6e401d80cb0166 0x1c2da851d00e6 0xac019802f0096)) (q (w 0x540d04007801e 0x9cc0048187024e 0x150c0e084c10402 0x79c003813102fa) (w 0xfcc015802f0066 0x16fa003c00f0096 0x23242e0400f8f52 0x165200ac00f092a))) (q (q (w 0x4b2015c58f0fca 0xa407c40338692 0x51400c82348053 0x8d418681548033) (w 0x5cc3de403b815e 0x59c0f2830d03f6 0x63c01d8081043e 0x176c09e83f080df)) (q (w 0xd2412e845d076a 0x21418483330232 0x2bc11a815505f6 0xcf4037859f031e) (w 0x12c040406f800e 0x195c232406f80de 0x13c40434073876a 0x97408c81bb017a)))) (q (q (q (w 0x1cc2d2805d033e 0x5540d382fb060a 0x1410f814f015e 0x176003818f00de) (w 0x1be1d883070a45 0xdcc1f9815b0451 0x5c0b9864b026e 0x1be003806f03be)) (q (w 0x153a00fc147003d 0xed40b981810a36 0x3fc0f984a080eb 0x1bc0998589044a) (w 0x5c400480750376 0x12c1f9801f0256 0x1d6003805d046e 0x167c03a804f0051))) (q (q (w 0x45203ac05d00de 0x89a03cc465119a 0x1f9c19c407d8cca 0x19dc01480f30107) (w 0x1ac23240298b3e 0x15b2035c3b509c2 0xa41bc833306a6 0x55417d85a90b3e)) (q (w 0x1bc02580750006 0x1642014c00700ba 0x88c007402b8056 0x16241b7847d0ada) (w 0x4fc09e82fb0692 0x139c24981ef02da 0x157a007c3b50fe2 0x1762b285610fca))))) (q (q (q (q (w 0x40c04880c3026d 0x5941b7805d0042 0x3dc07a86930126 0x3c01586a50b3e) (w 0x34c0688235001f 0x5140a780cb000e 0x86057802902ba 0x3d40b285fd0949)) (q (w 0xa406580070b12 0x21612e845c80eb 0x1ee2c9807b0b21 0x39c07287650111) (w 0x14040bb817900f6 0x3c01684ef0326 0x75408681e10012 0x3d402b800d010a))) (q (q (w 0x2cc065800701ee 0x15ec010804b01a2 0x3601480d300ea 0x139c2a582c70269) (w 0x504022867d076a 0x3e05980d303be 0x8633b805901e9 0x167a016c59f0196)) (q (w 0x3c01640218042 0xa4006804b07e6 0x1f406f400d800e 0x2e3f3800a801f) (w 0xa60ef815f0da9 0x15624680550915 0x8aa02bc36d091d 0x75c0f48167003a)))) (q (q (q (w 0x64401d401d815e 0x167c3e281a480b3 0xed432f802b00b2 0xbec1c0837900f2) (w 0x2040a7818f02aa 0x166003833d003a 0xd241b683330b3d 0xec0ce84d280eb)) (q (w 0x20c2cf407b8bb2 0x13c02e880f00f6 0x1640b280f90d42 0xed401583b10cbe) (w 0x5141db804d029e 0x1d403c83b30102 0x740c7815505f6 0x76003800d067a))) (q (q (w 0xed401686610081 0x1c006801d0096 0x1b04150847a8057 0x24c096838d060a) (w 0x32c01080f506da 0x7400680070056 0xcb402a806a803b 0xae03881eb06c2)) (q (w 0x1fc0e480c10315 0x77c25981410052 0xa601c836d07d6 0x80417a833b0ee1) (w 0x148c23280790586 0x8da016c07106c2 0xc0a3803d0266 0x131c19d812902aa))))))) (q (q (q (q (q (q (w 0xedc32f81d10546 0x60c1b0880f005a 0xac03881eb0ace 0x43c02680228007) (w 0x5140a3801f033a 0x94036402383d6 0x3b409982730f56 0x2c2011c1d10046)) (q (w 0x74401181c3064e 0x1b3c44a810e8047 0x6ec0304025828a 0x41401280ed0f56) (w 0xecc32f81d10046 0xc08a80f1076e 0xa42cf802b0306 0x3400e807103d6))) (q (q (w 0xbec03a4003800e 0x340018377025e 0x203c33b4003800e 0x8e01c81150b3e) (w 0x5fc05880570041 0x159c0658023071a 0xc059807103d6 0x76003800d003a)) (q (w 0x32c00e836d0041 0xe00680070006 0x1202006c20909a1 0xbec0dd8483002a) (w 0xec0398155040a 0x1bc1918007028e 0x1ac02940158006 0x8cc09582490376)))) (q (q (q (w 0x1c0378323002a 0x7c1018384802b 0x139c21c82770296 0x1e421e82b50642) (w 0xc00383b508ca 0x51c0aa801507e6 0x1b240a1821a803b 0xc11a823b0366)) (q (w 0x12c0a38155028a 0x140d381ca803f 0xc0a3801d003e 0x16025801507e6) (w 0x11740b9851b00d5 0x74c076812b04ba 0xc0258007000a 0x560938008800b))) (q (q (w 0x6e411681b50429 0xbc0a28019021e 0x6a40fa40198006 0x68200ec36d0646) (w 0x6f40d3803d001a 0x6e40c28187003a 0x3b40958149006e 0x1400c81d3005e)) (q (w 0x160258003000e 0xd2005c00b0b51 0x32c0688235024e 0x36001800501b6) (w 0xc00582050011 0x1405980d10096 0x25406e84a68017 0x1400381850016))))) (q (q (q (q (w 0x5ba00cc0030096 0x474087401f8e02 0x61400c84c5003e 0x1406583f3000e) (w 0x1a200cc04b0006 0x2cc11d401f824e 0x25400680cb003e 0x2c0dd800501ba)) (q (w 0x3a005c0030096 0x64005813107ee 0x3402583f30006 0x3e04b810e8017) (w 0x66017818501be 0x9cc07d81870341 0x2cc00a81f10436 0x6400280d301a2))) (q (q (w 0xc003800b001a 0x156a00ac00d01be 0x6ac2d285ab0ca2 0x8ec11c85f10342) (w 0x3402580cb0166 0x6140248209000a 0x2c098802f0372 0x33400a8003000e)) (q (w 0x16324859e8007 0x3da003c5fd0ad9 0x17c2d185890062 0xc005c42d0876) (w 0x16242e985a4801b 0xc00685a30b52 0x167c1ba80c4802b 0x24c04c80a70ada)))) (q (q (q (w 0x106413f803f020e 0x342d285cb0a82 0x542d18589022e 0x44c27b400d8006) (w 0x65c07c815102b2 0x17c0014015832a 0x6fc21780d68033 0x6bc2d086210faa)) (q (w 0x29c04c856d0bfa 0x564000852f1082 0x3e40518003013a 0x60018199032e) (w 0x18ac08781530211 0x7e1ba812d0f0a 0x120425f82fb0065 0x78400f85a9092e))) (q (q (w 0x24c0ca8015029e 0x29c2cf80f70196 0x5607c80990ada 0x1b5c15383a10241) (w 0x21042fe85a10faa 0xc04c856d002a 0x7fc0fe80f70196 0xa000c0f90002)) (q (w 0x42d24015819e 0x62c4800d0032 0x6615980a10969 0x600680630001) (w 0x168200fc43b0005 0xabc319816300ce 0x16ac2b680d504ee 0x24c04c80f70196)))))) (q (q (q (q (q (w 0x3400084ad01f2 0x1682010c00300be 0x9fc45582e50026 0x117c1ba8077018a) (w 0x76c00185a50ada 0x264359859f0b56 0x401080f90126 0x36001805f001a)) (q (w 0x4e077804701d9 0xe84071857b01fa 0x117c22e86ff04ba 0x32c2d485a50ada) (w 0x3dc07c80990b56 0x4006805f0006 0x62c480210006 0x42a006c05b0335))) (q (q (w 0x10ec35488ab0126 0x6343de402185ca 0x2cc050801901da 0x49410540198272) (w 0x842d040238462 0x109c36d40218006 0x9611887550416 0x941068185021d)) (q (w 0x32c00e402986da 0xdb4012867b0d2e 0x6600180290032 0x10ac407874d0235) (w 0x45438881ad060a 0x64006836b076a 0x3603180010042 0x15b40088103018d)))) (q (q (q (w 0xd2410e80bf0432 0x10c04985d7107a 0x17c2d4843b092a 0x6400685a30b56) (w 0xc00080630042 0x10c4518006801b 0x1e001805f0b3e 0x1f9c34b809f0149)) (q (w 0x168c02f859f0876 0x18c2168003001a 0x460328002801b 0x6140dc800f03d9) (w 0x1b04257817a801f 0xc0db865f0012 0xdb4013813b08be 0xc011800f0b56))) (q (q (w 0xde42b640198b4a 0x167c07c80430136 0x3400882f70032 0x66001805f0002) (w 0xc00c861700e1 0x5340e24019801a 0x6140078007002a 0x32c21d80930022)) (q (w 0x3400180010d2e 0x15ec08080128003 0x1bfc12e83a101c6 0x32c00085ab08ba) (w 0x16942d486970086 0x44006800300be 0x185c37640018032 0x4400680030002))))) (q (q (q (w 0x1e2b4801e8003 0x3dc04980cb0425 0x17c00080030876 0x234001400d8006) (w 0x1e00680070002 0x3e00080d9002d 0x4e000801b0005 0x1934002c0050005)) (q (w 0x4b2005c0030016 0x4003830f015a 0x2e006800a802b 0x41b781cf0229) (w 0x156a00bc3b5000e 0x662cf858900a2 0x1c2fe8003002e 0x2cc00440178022))) (q (q (w 0xdbc03b8015001e 0xde40034009800e 0x24002400f8022 0x111400940098022) (w 0x242c485a30032 0x1c00883810006 0x12001c00f0002 0xfcc00b8001008a)) (w 0x3400480030016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h32 h39 h55 h56 h59 h61 h64 h79 h95 h96 h97 h103 h109 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2563551 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),(R u39 Z1751 39),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z449 65)⟩,⟨Z818,(R (R Z2086 u33 33) u45 45),Z3412,Z818⟩,⟨(R u82 Z1103 82),Z2268,Z3955,(R u82 Z1103 82)⟩⟩,⟨⟨Z172,Z1403,(R Z2671 u50 50),Z172⟩,⟨Z528,(R u98 Z1836 98),(R Z2991 u50 50),Z528⟩,⟨Z950,(R u98 Z2145 98),Z3635,Z950⟩,⟨(R Z1176 u95 95),Z2329,(R (R Z4070 u32 32) u96 96),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1464,(R Z2747 u125 125),(R u65 Z238 65)⟩,⟨Z597,(R u34 Z1923 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z597⟩,⟨(R u82 Z997 82),(R Z2217 u123 123),Z3799,(R u82 Z997 82)⟩,⟨Z1242,(R u109 Z2365 109),Z4157,Z1242⟩⟩,⟨⟨Z329,Z1509,(R (R Z2800 u114 114) u120 120),Z329⟩,⟨(R Z665 u79 79),(R u39 Z2016 39),(R (R Z3224 u125 125) u128 128),(R Z665 u79 79)⟩,⟨Z1051,Z2243,Z3913,Z1051⟩,⟨Z1288,(R Z2485 u128 128),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1369,(R Z2641 u123 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z483 u2 2),Z1781,Z2958,(R Z483 u2 2)⟩,⟨(R u82 Z906 82),(R u109 Z2097 109),Z3495,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R u109 Z2304 109),(R (R Z4035 u32 32) u96 96),(R u82 Z1115 82)⟩⟩,⟨⟨Z185,(R Z1415 u32 32),(R (R Z2696 u114 114) u120 120),Z185⟩,⟨Z532,(R u39 Z1855 39),Z2997,Z532⟩,⟨Z961,(R u98 Z2154 98),Z3665,Z961⟩,⟨(R Z1181 u95 95),Z2344,(R (R Z4077 u32 32) u96 96),(R Z1181 u95 95)⟩⟩,⟨⟨Z287,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2752 u125 125),Z287⟩,⟨Z617,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z617⟩,⟨(R u82 Z1007 82),Z2223,Z3848,(R u82 Z1007 82)⟩,⟨(R Z1260 u17 17),Z2370,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1535,(R u127 Z2847 127),(R (R Z377 u16 16) u136 136)⟩,⟨Z713,(R u56 (R u39 Z2021 39) 56),(R Z3228 u125 125),Z713⟩,⟨Z1063,Z2253,Z3923,Z1063⟩,⟨(R u18 Z1303 18),Z2499,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1388 u95 95),(R Z2646 u123 123),(R u65 Z117 65)⟩,⟨(R Z510 u66 66),(R u34 Z1800 34),(R (R Z2964 u123 123) u125 125),(R Z510 u66 66)⟩,⟨Z917,(R u109 Z2109 109),Z3524,Z917⟩,⟨Z1135,(R u109 Z2313 109),Z4045,Z1135⟩⟩,⟨⟨(R u1 Z211 1),Z1429,(R (R (R Z2721 u55 55) u61 61) u181 181),(R u1 Z211 1)⟩,⟨Z547,(R u109 Z1887 109),Z3004,Z547⟩,⟨(R Z966 u81 81),Z2179,Z3706,(R Z966 u81 81)⟩,⟨(R u56 Z1192 56),(R u109 Z2356 109),Z4123,(R u56 Z1192 56)⟩⟩,⟨⟨(R u15 Z308 15),Z1490,(R u56 Z2757 56),(R u15 Z308 15)⟩,⟨(R u15 Z621 15),(R u39 Z1971 39),Z3195,(R u15 Z621 15)⟩,⟨Z1027,Z2230,Z3868,Z1027⟩,⟨Z1268,(R u127 Z2414 127),Z1268,Z1268⟩⟩,⟨⟨(R u1 Z417 1),(R Z1547 u96 96),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),(R u1 Z417 1)⟩,⟨Z723,Z2055,Z3318,Z723⟩,⟨(R Z1072 u81 81),Z2257,Z3931,(R Z1072 u81 81)⟩,⟨(R u82 Z1325 82),Z2525,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1392 u95 95) u123 123),(R u56 Z2654 56),(R u65 Z128 65)⟩,⟨(R u15 Z518 15),(R u98 Z1826 98),Z2971,(R u15 Z518 15)⟩,⟨(R Z940 u17 17),(R u34 Z2125 34),Z3582,(R Z940 u17 17)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R u109 Z2325 109) u125 125),Z4054,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1446 u96 96),Z2729,(R u65 Z231 65)⟩,⟨(R Z559 u79 79),(R u34 Z1910 34),Z3071,(R Z559 u79 79)⟩,⟨(R u18 Z974 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3756,(R u18 Z974 18)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u109 Z2361 109),Z4139,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u39 Z316 39),(R Z1498 u125 125),(R Z2778 u50 50),(R u39 Z316 39)⟩,⟨(R u109 Z653 109),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u109 Z653 109)⟩,⟨Z1039,Z2239,Z3902,Z1039⟩,⟨Z1280,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z1280,Z1280⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1736 98),Z2912,(R u1 Z424 1)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R Z2062 u103 103) u120 120),Z3325,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1082 18),Z2262,Z3945,(R u18 Z1082 18)⟩,⟨(R u82 Z1332 82),Z2594,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R u39 Z1752 39),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z450 65)⟩,⟨Z821,(R (R Z2089 u33 33) u45 45),Z3488,Z821⟩,⟨(R u82 Z1107 82),Z2269,Z3956,(R u82 Z1107 82)⟩⟩,⟨⟨Z173,Z1404,Z2681,Z173⟩,⟨(R u15 Z529 15),(R u98 Z1837 98),Z2992,(R u15 Z529 15)⟩,⟨Z951,(R u98 Z2148 98),Z3639,Z951⟩,⟨(R Z1177 u95 95),Z2341,(R (R Z4073 u32 32) u96 96),(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2748 u125 125),(R u65 Z239 65)⟩,⟨Z613,(R u98 Z1932 98),Z3113,Z613⟩,⟨(R u82 Z998 82),(R Z2219 u123 123),Z3813,(R u82 Z998 82)⟩,⟨Z1247,Z2367,Z4160,Z1247⟩⟩,⟨⟨Z332,Z1510,(R (R Z2802 u114 114) u120 120),Z332⟩,⟨Z681,(R u56 (R u39 Z2017 39) 56),(R (R Z3225 u125 125) u128 128),Z681⟩,⟨Z1052,Z2247,Z3916,Z1052⟩,⟨(R u18 Z1290 18),(R Z2486 u128 128),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨Z88,Z1370,(R Z2642 u123 123),Z88⟩,⟨Z486,Z1792,(R (R Z2959 u123 123) u125 125),Z486⟩,⟨(R u82 Z907 82),(R u109 Z2102 109),Z3496,(R u82 Z907 82)⟩,⟨(R u82 Z1119 82),(R u109 Z2307 109),Z4039,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1423,(R (R Z2699 u114 114) u120 120),(R u1 Z205 1)⟩,⟨Z541,(R u39 Z1868 39),Z2998,Z541⟩,⟨Z962,(R u98 Z2157 98),Z3670,Z962⟩,⟨Z1182,Z2345,(R (R Z4078 u32 32) u96 96),Z1182⟩⟩,⟨⟨Z288,Z1478,Z2753,Z288⟩,⟨Z618,(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),Z618⟩,⟨(R u82 Z1009 82),Z2224,Z3849,(R u82 Z1009 82)⟩,⟨Z1262,Z2371,Z1262,Z1262⟩⟩,⟨⟨Z400,Z1536,(R u127 Z2850 127),Z400⟩,⟨Z716,(R u56 Z2025 56),(R u127 Z3260 127),Z716⟩,⟨Z1064,Z2254,Z3924,Z1064⟩,⟨(R u82 Z1316 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),Z2647,(R u65 Z125 65)⟩,⟨Z512,(R u34 Z1801 34),Z2965,Z512⟩,⟨Z922,(R Z2114 u97 97),Z3525,Z922⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u109 Z2315 109),Z4048,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z212 1),Z1430,(R (R (R Z2722 u55 55) u61 61) u181 181),(R u1 Z212 1)⟩,⟨Z548,(R u109 Z1898 109),(R Z3015 u114 114),Z548⟩,⟨(R Z967 u81 81),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3726,(R Z967 u81 81)⟩,⟨(R Z1203 u32 32),(R u109 Z2357 109),Z4135,(R Z1203 u32 32)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1495 u95 95) u125 125),Z2762,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z630 15),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u15 Z630 15)⟩,⟨Z1032,Z2233,Z3895,Z1032⟩,⟨Z1273,(R u127 (R u109 Z2420 109) 127),Z1273,Z1273⟩⟩,⟨⟨(R u1 Z420 1),(R Z1552 u96 96),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),(R u1 Z420 1)⟩,⟨(R u15 Z735 15),(R (R Z2058 u103 103) u120 120),Z3319,(R u15 Z735 15)⟩,⟨(R Z1074 u81 81),Z2258,Z3934,(R Z1074 u81 81)⟩,⟨(R u82 Z1328 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),Z2655,(R u65 Z129 65)⟩,⟨(R u15 Z519 15),(R u98 Z1827 98),Z2978,(R u15 Z519 15)⟩,⟨(R Z941 u17 17),(R u34 Z2128 34),Z3613,(R Z941 u17 17)⟩,⟨Z1158,(R (R u109 Z2326 109) u125 125),Z4056,Z1158⟩⟩,⟨⟨(R u65 Z232 65),Z1447,Z2730,(R u65 Z232 65)⟩,⟨(R Z560 u79 79),(R u34 Z1916 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z560 u79 79)⟩,⟨(R u18 Z981 18),Z2205,Z3765,(R u18 Z981 18)⟩,⟨Z1235,(R u109 Z2362 109),Z4140,Z1235⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1499 u95 95) u125 125),Z2787,(R u15 Z317 15)⟩,⟨(R u109 Z654 109),Z2011,Z3221,(R u109 Z654 109)⟩,⟨Z1043,Z2240,(R (R Z3903 u32 32) u96 96),Z1043⟩,⟨(R Z1282 u81 81),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1739 98),Z2932,(R u65 Z443 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2064,Z3327,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1087 18),Z2265,(R (R Z3946 u32 32) u96 96),(R u18 Z1087 18)⟩,⟨Z1341,Z2604,Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2623,(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R u39 Z1763 39),Z2947,(R u65 Z452 65)⟩,⟨(R (R Z824 u79 79) u96 96),(R u109 Z2091 109),Z3489,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1109 82),Z2273,Z3960,(R u82 Z1109 82)⟩⟩,⟨⟨Z174,Z1410,Z2682,Z174⟩,⟨(R u15 Z530 15),(R u98 Z1839 98),Z2994,(R u15 Z530 15)⟩,⟨Z952,(R u98 Z2151 98),Z3641,Z952⟩,⟨(R Z1179 u95 95),Z2342,(R (R Z4074 u32 32) u96 96),(R Z1179 u95 95)⟩⟩,⟨⟨Z244,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2750 u125 125),Z244⟩,⟨Z614,(R u98 Z1936 98),Z3117,Z614⟩,⟨(R u82 Z999 82),(R Z2221 u123 123),Z3823,(R u82 Z999 82)⟩,⟨Z1248,Z2368,Z4161,Z1248⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1533,(R (R Z2805 u114 114) u120 120),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R Z692 u16 16) u142 142),(R u56 (R u39 Z2019 39) 56),(R (R Z3226 u125 125) u128 128),(R (R Z692 u16 16) u142 142)⟩,⟨Z1053,Z2250,Z3917,Z1053⟩,⟨(R u18 Z1297 18),(R Z2487 u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1375,(R Z2644 u123 123),(R u1 Z99 1)⟩,⟨Z495,(R (R Z1794 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z495⟩,⟨(R u82 Z910 82),(R u109 Z2103 109),Z3505,(R u82 Z910 82)⟩,⟨(R u82 Z1120 82),(R u109 Z2309 109),Z4041,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1424,Z2700,(R u1 Z206 1)⟩,⟨Z542,(R (R Z1877 u33 33) u45 45),Z3001,Z542⟩,⟨Z963,(R u98 Z2160 98),Z3697,Z963⟩,⟨(R u56 Z1186 56),(R Z2351 u45 45),Z4115,(R u56 Z1186 56)⟩⟩,⟨⟨(R Z298 u66 66),Z1479,(R u56 Z2755 56),(R Z298 u66 66)⟩,⟨(R u15 Z619 15),Z1955,(R (R Z3122 u123 123) u128 128),(R u15 Z619 15)⟩,⟨(R u82 Z1011 82),Z2228,Z3854,(R u82 Z1011 82)⟩,⟨Z1264,Z2381,Z1264,Z1264⟩⟩,⟨⟨Z402,Z1545,(R (R Z2855 u103 103) u120 120),Z402⟩,⟨Z719,(R u56 Z2028 56),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z719⟩,⟨Z1065,Z2255,(R (R Z3925 u32 32) u96 96),Z1065⟩,⟨(R u82 Z1319 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),(R u56 Z2652 56),(R u65 Z126 65)⟩,⟨(R u15 Z513 15),(R u34 Z1810 34),Z2966,(R u15 Z513 15)⟩,⟨Z934,(R u34 Z2119 34),Z3547,Z934⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R u109 Z2323 109) u125 125),Z4049,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z213 1),Z1436,(R (R (R Z2724 u55 55) u61 61) u181 181),(R u1 Z213 1)⟩,⟨Z554,(R (R Z1901 u97 97) u103 103),(R Z3016 u114 114),Z554⟩,⟨(R u18 Z971 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3745,(R u18 Z971 18)⟩,⟨Z1211,(R u109 Z2358 109),Z4136,Z1211⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1496 u95 95) u125 125),(R u56 Z2767 56),(R u15 Z314 15)⟩,⟨(R u15 Z632 15),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u15 Z632 15)⟩,⟨Z1037,Z2235,Z3896,Z1037⟩,⟨Z1274,Z2435,Z1274,Z1274⟩⟩,⟨⟨(R u1 Z421 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),(R u1 Z421 1)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R Z2060 u103 103) u120 120),Z3321,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1077 18),Z2259,Z3938,(R u18 Z1077 18)⟩,⟨(R u82 Z1329 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1394,Z2656,(R u65 Z130 65)⟩,⟨(R u15 Z524 15),(R u98 Z1828 98),(R Z2989 u50 50),(R u15 Z524 15)⟩,⟨Z948,(R u34 Z2134 34),Z3632,Z948⟩,⟨Z1159,(R (R u109 Z2327 109) u125 125),Z4064,Z1159⟩⟩,⟨⟨(R u65 Z233 65),Z1453,Z2736,(R u65 Z233 65)⟩,⟨Z565,(R u34 Z1917 34),(R (R (R Z3093 u59 59) u64 64) u188 188),Z565⟩,⟨(R u18 Z982 18),Z2211,Z3773,(R u18 Z982 18)⟩,⟨Z1236,(R u109 Z2363 109),Z4153,Z1236⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1500,Z2788,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u109 Z663 109),(R u39 Z2013 39),Z3222,(R u109 Z663 109)⟩,⟨(R Z1044 u17 17),Z2241,Z3909,(R Z1044 u17 17)⟩,⟨(R Z1285 u81 81),(R Z2482 u128 128),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z446 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u65 Z446 65)⟩,⟨Z814,Z2067,Z3328,Z814⟩,⟨(R u18 Z1089 18),Z2266,Z3950,(R u18 Z1089 18)⟩,⟨Z1349,(R (R (R Z2615 u55 55) u59 59) u179 179),Z1349,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2636,(R u65 Z28 65)⟩,⟨Z455,Z1780,Z2948,Z455⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u109 Z2096 109),Z3491,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1113 82),(R u109 Z2303 109),(R (R Z4019 u32 32) u96 96),(R u82 Z1113 82)⟩⟩,⟨⟨Z184,Z1414,Z2693,Z184⟩,⟨(R u15 Z531 15),Z1852,Z2995,(R u15 Z531 15)⟩,⟨Z960,(R u98 Z2152 98),Z3661,Z960⟩,⟨(R Z1180 u95 95),Z2343,(R (R Z4076 u32 32) u96 96),(R Z1180 u95 95)⟩⟩,⟨⟨Z275,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2751 u125 125),Z275⟩,⟨Z616,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z616⟩,⟨(R u82 Z1000 82),(R Z2222 u123 123),Z3842,(R u82 Z1000 82)⟩,⟨Z1251,Z2369,Z4167,Z1251⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z1534,(R u127 Z2843 127),(R (R Z375 u16 16) u136 136)⟩,⟨(R (R Z695 u16 16) u142 142),(R u39 Z2020 39),(R (R Z3227 u125 125) u128 128),(R (R Z695 u16 16) u142 142)⟩,⟨Z1057,Z2252,Z3918,Z1057⟩,⟨(R u18 Z1299 18),Z2488,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1381,(R Z2645 u123 123),(R u1 Z102 1)⟩,⟨Z497,(R (R Z1795 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z497⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2106,Z3506,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1129,(R u109 Z2311 109),Z4044,Z1129⟩⟩,⟨⟨(R u1 Z207 1),Z1428,Z2719,(R u1 Z207 1)⟩,⟨Z546,(R u109 Z1886 109),Z3003,Z546⟩,⟨(R Z964 u81 81),(R u98 Z2161 98),Z3703,(R Z964 u81 81)⟩,⟨(R u56 Z1189 56),(R Z2354 u45 45),Z4122,(R u56 Z1189 56)⟩⟩,⟨⟨Z300,Z1481,(R u56 Z2756 56),Z300⟩,⟨(R u15 Z620 15),(R u39 Z1965 39),Z3177,(R u15 Z620 15)⟩,⟨Z1023,Z2229,Z3866,Z1023⟩,⟨Z1265,(R u127 (R u109 Z2411 109) 127),Z1265,Z1265⟩⟩,⟨⟨Z405,Z1546,(R u56 Z2872 56),Z405⟩,⟨Z721,Z2052,Z3317,Z721⟩,⟨Z1069,Z2256,Z3929,Z1069⟩,⟨(R u82 Z1323 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1391 u123 123),(R u56 Z2653 56),(R u65 Z127 65)⟩,⟨(R u15 Z517 15),(R u34 Z1813 34),Z2969,(R u15 Z517 15)⟩,⟨Z935,(R u34 Z2122 34),Z3560,Z935⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u109 Z2324 109),(R (R Z4050 u32 32) u96 96),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z221 65),Z1440,(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z221 65)⟩,⟨Z558,(R u34 Z1906 34),(R Z3017 u114 114),Z558⟩,⟨(R u18 Z972 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3749,(R u18 Z972 18)⟩,⟨Z1214,(R u109 Z2359 109),Z4138,Z1214⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1497 u95 95) u125 125),(R u56 Z2768 56),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u109 Z651 109),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u109 Z651 109)⟩,⟨Z1038,Z2236,Z3901,Z1038⟩,⟨Z1277,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z1277,Z1277⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1735 98),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),(R u1 Z423 1)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R Z2061 u103 103) u120 120),Z3323,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1081 18),Z2261,Z3939,(R u18 Z1081 18)⟩,⟨(R u82 Z1331 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1398,(R u56 Z2665 56),(R Z165 u2 2)⟩,⟨(R u15 Z525 15),(R u98 Z1829 98),(R Z2990 u50 50),(R u15 Z525 15)⟩,⟨Z949,(R u34 Z2135 34),Z3633,Z949⟩,⟨Z1161,(R (R u109 Z2328 109) u125 125),(R (R Z4068 u32 32) u96 96),Z1161⟩⟩,⟨⟨(R u65 Z237 65),Z1455,Z2745,(R u65 Z237 65)⟩,⟨Z575,(R u34 Z1922 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z575⟩,⟨(R u18 Z985 18),Z2214,Z3774,(R u18 Z985 18)⟩,⟨Z1239,(R u109 Z2364 109),Z4156,Z1239⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1507,Z2799,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u109 Z664 109),(R u56 (R u39 Z2014 39) 56),Z3223,(R u109 Z664 109)⟩,⟨(R Z1048 u17 17),Z2242,Z3912,(R Z1048 u17 17)⟩,⟨(R Z1286 u81 81),(R Z2484 u128 128),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z447 65),Z1746,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z447 65)⟩,⟨Z816,Z2080,Z3352,Z816⟩,⟨(R u18 Z1094 18),Z2267,Z3952,(R u18 Z1094 18)⟩,⟨Z1355,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1355,Z1355⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
