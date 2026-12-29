import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12483084346) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 63227757748243) (lf 8657969217)) (node (lf 936845489248239752) (lf 4094074931) (lf 136903762026649) (lf 3506497)) (node (lf 3959660571) (lf 1414163272303001626) (lf 16242204834) (lf 3342709)) (node (lf 352291) (lf 5436416071) (lf 134156727763122) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 6241820755) (lf 3244303)) (node (lf 14161240211) (lf 1396146674501730326) (lf 121510733373595) (lf 3359063)) (node (lf 120409073868947) (lf 68723570860077) (lf 66527500755017) (lf 3359103)) (node (lf 56628003282983) (lf 58829979623499) (lf 136905641320629) (lf 12886237248))) (node (node (node (lf 614411) (lf 14630600794) (lf 614411) (lf 614411)) (lf 106114751733905) (lf 48934106587207) (lf 3211559)) (node (lf 3691175943) (lf 66524279136297) (lf 16980353243) (lf 3260771)) (node (lf 990879889489084556) (lf 70922862534689) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 7046766631) (lf 14832738507) (lf 13872528070709319761976) (lf 16912449571))) (node (node (node (lf 918828892453707914) (lf 917610) (lf 918828892453707914) (lf 918828892453707914)) (lf 92487031319405306755432466) (lf 66526426882133) (lf 3424567)) (node (lf 48932092846103) (lf 106115288703129) (lf 778327) (lf 3244397)) (node (lf 4362346521) (lf 11953940565911115726914) (lf 62129722695729) (lf 10201096216)) (node (lf 32438747504683) (lf 62127843418129) (lf 14020102025498824769596) (lf 105565330604086)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 118211795902611) (lf 3227907)) (node (lf 1204243) (lf 7852236853) (lf 136903761928345) (lf 3195205)) (node (lf 3959644179) (lf 12550815914) (lf 958565) (lf 3424633)) (node (lf 1400995) (lf 7047094345) (lf 68727597867123) (lf 10469851164))) (node (node (node (lf 13356032135) (lf 16241279043) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 7852499029) (lf 3359007)) (node (lf 954862087250813074) (lf 100617327796375) (lf 120960977617050) (lf 3490135)) (node (lf 981886983818403986) (lf 35738221912093) (lf 108807456308923179341512744) (lf 3473791)) (node (lf 56628003266567) (lf 13758980235) (lf 139104933028021) (lf 14631067738))) (node (node (node (lf 11476770955) (lf 138553095848026) (lf 11476770955) (lf 11476770955)) (lf 105564995911824) (lf 12617996333166656798742) (lf 3309867)) (node (lf 100615582834823) (lf 35737953443865) (lf 139103053766861) (lf 3408231)) (node (lf 270363) (lf 11806492703664571285536) (lf 62129722712109) (lf 9664544784)) (node (lf 7046897705) (lf 15906513101) (lf 136905574121656) (lf 12885426222))) (node (node (node (lf 385035) (lf 16241279088) (lf 385035) (lf 385035)) (lf 102816485367955) (lf 66526426767385) (lf 3211577)) (node (lf 119307817394327) (lf 136902151184537) (lf 14564335777) (lf 3408241)) (node (lf 88521223381137) (lf 14228750536) (lf 13577380161131920359472) (lf 10201382936)) (node (lf 58827831894059) (lf 14027432081) (lf 16980541676) (lf 12214640694)))) (node (node (node (node (lf 1105927) (lf 119859653066816) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 120410953375891) (lf 3326211)) (node (lf 5570256915) (lf 16443187381) (lf 50033349713947) (lf 3162439)) (node (lf 6107389979) (lf 102816283967642) (lf 1612345848116297798) (lf 3187075)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 68727329415221) (lf 138548935098396))) (node (node (node (lf 92919001391241) (lf 14362132566) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 14295916693) (lf 3522847)) (node (lf 47830433718291) (lf 101167352037526) (lf 68725718605909) (lf 3440987)) (node (lf 51131384569883) (lf 68723570745373) (lf 16644907176) (lf 85771570872336)) (node (lf 88859811120682653817520134) (lf 5436448843) (lf 1135043461982617780) (lf 868387))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 63225878454323) (lf 119311441649815) (lf 3457327)) (node (lf 118209782145159) (lf 94298575369917379513745432) (lf 16980353229) (lf 3211625)) (node (lf 778267) (lf 12953518256) (lf 68727060930605) (lf 138548129792016)) (node (lf 15637749927) (lf 15906480269) (lf 1121530463204868280) (lf 827438))) (node (node (node (lf 5435957257) (lf 138554706460786) (lf 5435957257) (lf 5435957257)) (lf 133602945163411) (lf 14564384969) (lf 3506491)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 14765654176) (lf 3539313)) (node (lf 12953329821) (lf 12027664485213765386246) (lf 1666395641519816786) (lf 136349643374616)) (node (lf 90068884478223274941366282) (lf 14027432081) (lf 139104597410012) (lf 133053121708086)))) (node (node (node (node (lf 2617434119) (lf 12885819456) (lf 2617434119) (lf 2617434119)) (lf 3288719403) (lf 1089988771796639890) (lf 3482023)) (node (lf 10403111059) (lf 31339772796951) (lf 12765561280206010400794) (lf 3244363)) (node (lf 120407060603027) (lf 68723839311931) (lf 1908841) (lf 3416479)) (node (lf 1482925) (lf 15638143177) (lf 112434676543674628493180980) (lf 12215148598))) (node (node (node (lf 900812294652502150) (lf 136353804124246) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695639569) (lf 16443482325) (lf 3260709)) (node (lf 47832447000599) (lf 31339772813337) (lf 68725718491165) (lf 3244381)) (node (lf 121506572230797) (lf 35738222010401) (lf 58830516477995) (lf 100065222246416)) (node (lf 100066766635142) (lf 6241787981) (lf 66528305946681) (lf 16241279011))) (node (node (node (lf 112710479126669) (lf 917606) (lf 112710479126669) (lf 112710479126669)) (lf 63225610002451) (lf 972895731106496662) (lf 3277107)) (node (lf 963870386017198214) (lf 106115288719513) (lf 139103053652125) (lf 3391851)) (node (lf 2214830105) (lf 581699) (lf 16913375436) (lf 10200924184)) (node (lf 12416524425) (lf 1712327) (lf 68727329235005) (lf 16241279022))) (node (node (lf 114910844559501) (lf 8929043885775664726162) (lf 119311441666201) (lf 3375425)) (node (lf 7969822190145161560200) (lf 33539064487963) (lf 63229100089443) (lf 3473779)) (node (lf 12953329809) (lf 118210990497927) (lf 134706483716275) (lf 10469359644)) (node (lf 102266058326154) (lf 63227757764691) (lf 8658067569) (lf 12482797626))))) (node (node (node (node (node (lf 1138823) (lf 12483117114) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 63228026183699) (lf 3162371)) (node (lf 936845490254913676) (lf 7852171315) (lf 16711885001) (lf 3522881)) (node (lf 6107144219) (lf 1414163272302936090) (lf 827491) (lf 3252619)) (node (lf 417827) (lf 5973286983) (lf 1099011914909499570) (lf 119857237147676))) (node (node (node (lf 13355786375) (lf 835651) (lf 13355786375) (lf 13355786375)) (lf 35737416622125) (lf 7852433491) (lf 3490065)) (node (lf 14161436819) (lf 1396146124410372118) (lf 120410684874907) (lf 3408215)) (node (lf 120409073868939) (lf 68723570860061) (lf 66527500754985) (lf 3383707)) (node (lf 56628540153895) (lf 58829979607051) (lf 139104664576213) (lf 1335363))) (node (node (node (lf 2885902347) (lf 14630649946) (lf 2885902347) (lf 2885902347)) (lf 105564995944616) (lf 47834326425623) (lf 3326247)) (node (lf 5838659591) (lf 66524279136281) (lf 14832853149) (lf 3309923)) (node (lf 990878240020267148) (lf 11806208974138999439392) (lf 1941613) (lf 119856431841296)) (node (lf 3825606697) (lf 15906480331) (lf 136905641238713) (lf 16912769148))) (node (node (node (lf 139275) (lf 16241279082) (lf 139275) (lf 139275)) (lf 102816619602099) (lf 66526426882121) (lf 3473719)) (node (lf 84628054252200188107210760) (lf 136902151184565) (lf 14832836817) (lf 3342701)) (node (lf 4362346513) (lf 1679561) (lf 13577380161132188991568) (lf 117657945423896)) (node (lf 58827026571307) (lf 62127843385361) (lf 14020102025498287898684) (lf 12214362166)))) (node (node (node (node (lf 1335435) (lf 138550948364346) (lf 1335435) (lf 1335435)) (lf 11611234445) (lf 133605361361107) (lf 3260675)) (node (lf 3422740499) (lf 12416622771) (lf 9150562459341049888920) (lf 3227973)) (node (lf 6107127827) (lf 12550815898) (lf 57731273482311) (lf 3449251)) (node (lf 1466531) (lf 14027399367) (lf 66528306159701) (lf 10469900316))) (node (node (node (lf 891803995751907463) (lf 16643981379) (lf 891803995751907463) (lf 891803995751907463)) (lf 35737416622097) (lf 14564368595) (lf 3408159)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 120960977551514) (lf 3539287)) (node (lf 981886983818403978) (lf 68723839311917) (lf 108807751456828358694338600) (lf 3506559)) (node (lf 56628540137479) (lf 14698504331) (lf 136905641074869) (lf 1335397))) (node (node (node (lf 13624254603) (lf 835685) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 12617996332616565440534) (lf 3359023)) (node (lf 118207768879239) (lf 66524816023593) (lf 139103053766813) (lf 3424615)) (node (lf 270359) (lf 11806492703664302850080) (lf 68726792478797) (lf 9664593936)) (node (lf 11879653543) (lf 14027432077) (lf 136905573990584) (lf 548910))) (node (node (node (lf 385031) (lf 16643981424) (lf 385031) (lf 385031)) (lf 133603213615283) (lf 14564384981) (lf 3359035)) (node (lf 119309428007063) (lf 136901614182553) (lf 14765719760) (lf 3441009)) (node (lf 10805813401) (lf 1630279) (lf 1990771) (lf 10201415704)) (node (lf 58827026554891) (lf 1712329) (lf 16980541660) (lf 12214648886)))) (node (node (node (node (lf 188423) (lf 12885729344) (lf 188423) (lf 188423)) (lf 15906218125) (lf 133605092909203) (lf 3350935)) (node (lf 5570453523) (lf 1098979476296319124) (lf 12765570287955625001034) (lf 3211591)) (node (lf 50031738707987) (lf 35738222026805) (lf 1612345848116297766) (lf 3219847)) (node (lf 1482915) (lf 14564335817) (lf 68727597867093) (lf 376867))) (node (node (node (lf 110512261177481) (lf 14362165334) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 14832836821) (lf 3178789)) (node (lf 1677910023) (lf 100617260679318) (lf 68725718605901) (lf 3473755)) (node (lf 85837127663781805736280084) (lf 95509714816837451367415836) (lf 15638003880) (lf 9663963152)) (node (lf 100616656707719) (lf 6241755211) (lf 2039929) (lf 1335402))) (node (node (node (lf 86321394720907) (lf 16643981413) (lf 86321394720907) (lf 86321394720907)) (lf 63225475784723) (lf 118211661586583) (lf 3522863)) (node (lf 819738705199775878) (lf 106115288719541) (lf 14832738461) (lf 3260777)) (node (lf 778263) (lf 12953518240) (lf 110016382146554406048989228) (lf 85772107743256)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 2072701) (lf 835630))) (node (node (node (lf 5436219409) (lf 138555109113976) (lf 5436219409) (lf 5436219409)) (lf 133603213598867) (lf 16711885015) (lf 3522875)) (node (lf 7969714099905612644488) (lf 9150449853405299277976) (lf 14497218720) (lf 3359091)) (node (lf 106113677861009) (lf 12027736542807803314182) (lf 1666395641519816754) (lf 138548666662936)) (node (lf 90068884532266470469812234) (lf 14027399313) (lf 1056863) (lf 136351656640566)))) (node (node (node (node (lf 4764917767) (lf 133053792796736) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 1089990970819895442) (lf 3514795)) (node (lf 12013723795) (lf 31339772698647) (lf 12765570287405265141786) (lf 3342667)) (node (lf 102814874558603) (lf 33539064504349) (lf 66528037642343) (lf 3441021)) (node (lf 98967590600866) (lf 14564270217) (lf 112434676557187076642734132) (lf 12482723875))) (node (node (node (lf 1138699) (lf 138552827412566) (lf 1138699) (lf 1138699)) (lf 62126769446929) (lf 14832803989) (lf 3309861)) (node (lf 3691175955) (lf 35737953558569) (lf 12839352759550854397980) (lf 3318163)) (node (lf 720662262378037388) (lf 70922862567481) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 1384489) (lf 7315529805) (lf 13872528070710125199448) (lf 16241680498))) (node (node (node (lf 112711552966797) (lf 16241279078) (lf 112711552966797) (lf 112711552966797)) (lf 63225878437907) (lf 118761685827734) (lf 3309875)) (node (lf 963870385950048390) (lf 136902151184567) (lf 9298154428528259072156) (lf 3441003)) (node (lf 2214830097) (lf 614467) (lf 15906472108) (lf 100065759117336)) (node (lf 15637881001) (lf 1663175) (lf 68726792364093) (lf 16643981358))) (node (node (lf 97317584773257) (lf 8929061900174174208146) (lf 136903762043033) (lf 3408193)) (node (lf 1269787) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 864779649611399312) (lf 14430036103) (lf 134706483585203) (lf 100066027552796)) (node (lf 1417261) (lf 63227623530515) (lf 8658067521) (lf 117660227125306))))) (node (node (node (node (node (lf 1204359) (lf 12483166266) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 120410953392339) (lf 3187075)) (node (lf 936845490254913672) (lf 4094107701) (lf 14564270233) (lf 3547567)) (node (lf 50029725442067) (lf 1414162721943142426) (lf 860261) (lf 3375481)) (node (lf 811043) (lf 7047028807) (lf 133605831098546) (lf 10469810204))) (node (node (node (lf 11208417415) (lf 868419) (lf 11208417415) (lf 11208417415)) (lf 62125695688749) (lf 6241853525) (lf 3490073)) (node (lf 117108525703317) (lf 101717107957911) (lf 120960977617098) (lf 3424599)) (node (lf 837755303000948874) (lf 35738221977629) (lf 66528037642313) (lf 3408255)) (node (lf 30239724199943) (lf 12175256454401242972170) (lf 139104664576181) (lf 14362001443))) (node (node (node (lf 5033517067) (lf 133055537627226) (lf 5033517067) (lf 5033517067)) (lf 97318323159184) (lf 12617996333166656897094) (lf 3162411)) (node (lf 5838921751) (lf 35737953542169) (lf 139103053766869) (lf 3342691)) (node (lf 990879889489035404) (lf 11806492703664571351088) (lf 68727060930667) (lf 9664503824)) (node (lf 7046832169) (lf 13758980237) (lf 136905641107641) (lf 12214255662))) (node (node (node (lf 139271) (lf 16643981418) (lf 139271) (lf 139271)) (lf 100617462112403) (lf 66526426882073) (lf 3506487)) (node (lf 88520954929301) (lf 106115288604825) (lf 14832836769) (lf 3285391)) (node (lf 18143888220177) (lf 1745097) (lf 13577380161132188991536) (lf 119856968712216)) (node (lf 58827831877675) (lf 1513254010118275088) (lf 139104664527069) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 120410819158163) (lf 3285391)) (node (lf 5570224147) (lf 16443154611) (lf 1794139) (lf 3293509)) (node (lf 3959644171) (lf 12550750362) (lf 57731273482279) (lf 3473785)) (node (lf 1859747) (lf 14564270279) (lf 66528306159669) (lf 133051376877596))) (node (node (node (lf 84122371432583) (lf 119861129461846) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446959) (lf 14832804051) (lf 3440927)) (node (lf 1237015) (lf 101167352135846) (lf 120410617757850) (lf 3359067)) (node (lf 981886983751221386) (lf 68723839311901) (lf 108807751488355205353373736) (lf 3539327)) (node (lf 88858040197222780681601030) (lf 119860459298954) (lf 1117027414004367540) (lf 835619))) (node (node (node (lf 11476885643) (lf 868453) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 119311441748167) (lf 3408175)) (node (lf 118209782161559) (lf 66524816023577) (lf 16980353237) (lf 3457383)) (node (lf 221207) (lf 106115288670369) (lf 68726792478765) (lf 133050571571216)) (node (lf 12416524455) (lf 15906611405) (lf 1121530463204868280) (lf 14362001454))) (node (node (node (lf 1215997189231296518) (lf 16912449648) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 102816619585683) (lf 136903762043093) (lf 3391803)) (node (lf 119309428007061) (lf 7084382990303170461848) (lf 120960776274080) (lf 3457393)) (node (lf 106113677893777) (lf 56630687899719) (lf 64329148555315) (lf 10201464856)) (node (lf 58827831861259) (lf 14027399313) (lf 16980476124) (lf 12214681654)))) (node (node (node (node (lf 319495) (lf 12885737536) (lf 319495) (lf 319495)) (lf 1062946280693907596) (lf 133605361344659) (lf 3416479)) (node (lf 10403094675) (lf 1499191) (lf 12765570287955625000986) (lf 3342663)) (node (lf 50031738707979) (lf 35738222026797) (lf 1612345848116068390) (lf 3375485)) (node (lf 1417385) (lf 15638077641) (lf 68727597867061) (lf 1335342))) (node (node (node (lf 756688309946753158) (lf 14362214486) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416572945) (lf 16443449557) (lf 3195173)) (node (lf 3691192343) (lf 1515577) (lf 68725718605853) (lf 3490139)) (node (lf 121506840682651) (lf 1581121) (lf 59930565173291) (lf 10939924496)) (node (lf 100066833784994) (lf 7315497035) (lf 66528306077785) (lf 917539))) (node (node (node (lf 112711552835723) (lf 16912449637) (lf 112711552835723) (lf 112711552835723)) (lf 32439284424723) (lf 118761685926086) (lf 3211569)) (node (lf 963853893275631750) (lf 136901614297269) (lf 16980353181) (lf 3342697)) (node (lf 1288081172622163990) (lf 12953452704) (lf 110016824881924623227781164) (lf 10200834072)) (node (lf 11879653513) (lf 14027415751) (lf 68727329366109) (lf 868398))) (node (node (lf 44533509529617) (lf 6863008549520194945170) (lf 14564384921) (lf 3277117)) (node (lf 7969822190145161576596) (lf 1531963) (lf 120960776274080) (lf 3391859)) (node (lf 10805780625) (lf 14430052551) (lf 1666395641519685682) (lf 10469269532)) (node (lf 102815948431499) (lf 1728595) (lf 25636634718) (lf 138550679928886)))) (node (node (node (node (lf 4765048839) (lf 136352327729216) (lf 4765048839) (lf 4765048839)) (lf 3154468903) (lf 1089990970954113170) (lf 3547567)) (node (lf 14161207443) (lf 1396146674501828646) (lf 121510733439179) (lf 3244369)) (node (lf 120407060603019) (lf 68723570860085) (lf 62129454243913) (lf 3473789)) (node (lf 1368103) (lf 8560262142083443769480) (lf 139104933028083) (lf 12483584058))) (node (node (node (lf 221195) (lf 14630559834) (lf 221195) (lf 221195)) (lf 91882494582086001678942224) (lf 16443416725) (lf 3326245)) (node (lf 5838659603) (lf 35737953558553) (lf 14832853205) (lf 3514795)) (node (lf 8117288054694580748428) (lf 35737953509409) (lf 1630362445917470762) (lf 105562780467216)) (node (lf 3288670247) (lf 7315628109) (lf 13872528070710125199416) (lf 16643981347))) (node (node (node (lf 918820095555379338) (lf 16643981414) (lf 918820095555379338) (lf 918820095555379338)) (lf 92484965266054652776169490) (lf 118211594469526) (lf 3359031)) (node (lf 1253401) (lf 136901614297257) (lf 6376087639) (lf 3457387)) (node (lf 4362346525) (lf 680003) (lf 70926084186217) (lf 102264782405656)) (node (lf 15637749897) (lf 13960298694) (lf 14020102025498824900700) (lf 16912449582))) (node (node (lf 792721505079361672) (lf 1482805) (lf 16711885013) (lf 3440961)) (node (lf 1946378259) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3277173)) (node (lf 1335331) (lf 117661167575174) (lf 134156727894226) (lf 102265050841116)) (node (lf 3288703019) (lf 63228026216531) (lf 8658034801) (lf 119859250413626))))) (node (node (node (node (node (lf 1335431) (lf 133053390143546) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 133605092925651) (lf 3195139)) (node (lf 7674638256168252833928) (lf 7852204085) (lf 16711884953) (lf 3178821)) (node (lf 50031738724379) (lf 102816283967642) (lf 893029) (lf 3408249)) (node (lf 1368227) (lf 5973352521) (lf 2007157) (lf 10469818396))) (node (node (node (lf 13355901063) (lf 917571) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 7852466261) (lf 3522845)) (node (lf 954848893111279762) (lf 101717107859607) (lf 990912328639266970) (lf 3473751)) (node (lf 981870491076804746) (lf 68723839311925) (lf 66528037642281) (lf 3441023)) (node (lf 56628540203047) (lf 14698520779) (lf 139104933028053) (lf 14362632278))) (node (node (node (lf 10403029131) (lf 136354072559706) (lf 10403029131) (lf 10403029131)) (lf 105564995944592) (lf 12617996333166656897046) (lf 3244331)) (node (lf 47832446984199) (lf 66524816023605) (lf 121510733455517) (lf 3359079)) (node (lf 2214813719) (lf 11806492703664571351072) (lf 62129722712141) (lf 9664512016)) (node (lf 3825541129) (lf 14832771277) (lf 136905574121688) (lf 12482723886))) (node (node (node (lf 385041) (lf 16912449642) (lf 385041) (lf 385041)) (lf 133602945179827) (lf 66526426865689) (lf 3522871)) (node (lf 101715631349911) (lf 136902151184553) (lf 14832771233) (lf 3375473)) (node (lf 35736342732825) (lf 1745101) (lf 13577380161132188794928) (lf 10201374744)) (node (lf 32438747488267) (lf 1712333) (lf 139104597410012) (lf 119858981978166)))) (node (node (node (node (lf 89070240874630) (lf 117660629778496) (lf 89070240874630) (lf 89070240874630)) (lf 11879686285) (lf 133605361377491) (lf 3293443)) (node (lf 3422773267) (lf 12416622741) (lf 51133398278219) (lf 3342661)) (node (lf 6107127819) (lf 102816283967642) (lf 56631493189671) (lf 3539321)) (node (lf 368681) (lf 15638012103) (lf 68727329415253) (lf 136349911810076))) (node (node (node (lf 110510650499207) (lf 14362124374) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688721) (lf 16443416787) (lf 3490079)) (node (lf 1677910035) (lf 101167352135830) (lf 1810525) (lf 3391835)) (node (lf 1286173) (lf 68723570810909) (lf 136904835670185) (lf 83572547584016)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 1135041812513849524) (lf 1335398))) (node (node (node (lf 13624369291) (lf 917605) (lf 13624369291) (lf 13624369291)) (lf 63225610018867) (lf 119311441748119) (lf 3440943)) (node (lf 118209782145171) (lf 66524279021593) (lf 14832803997) (lf 3178857)) (node (lf 6375563287) (lf 106115221553312) (lf 68727060930637) (lf 136349106503696)) (node (lf 11342766217) (lf 14832738445) (lf 136904768684216) (lf 14630469678))) (node (node (node (lf 1187857) (lf 136355683172466) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 119311441764505) (lf 3473723)) (node (lf 119309428072601) (lf 9150449853405433594024) (lf 14765719712) (lf 3482023)) (node (lf 10805813393) (lf 56630687883271) (lf 64329148424243) (lf 133051108442136)) (node (lf 90067113590792198824411146) (lf 1712273) (lf 139104597410012) (lf 12214730806)))) (node (node (node (node (lf 581639) (lf 12885770304) (lf 581639) (lf 581639)) (lf 26941189349415) (lf 981902380739747986) (lf 3449251)) (node (lf 12013707411) (lf 31339772796967) (lf 12765570287955624935450) (lf 3162443)) (node (lf 102814874558611) (lf 35738222026781) (lf 1612345298024710182) (lf 3391869)) (node (lf 1482921) (lf 14027399305) (lf 112434528969722038816768052) (lf 12214255651))) (node (node (node (lf 900812294115631238) (lf 133055269191766) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446953) (lf 14564368533) (lf 3227941)) (node (lf 5838675991) (lf 35737953558581) (lf 68725718556701) (lf 3539291)) (node (lf 121506572230805) (lf 35738222010417) (lf 59930564976683) (lf 9664053264)) (node (lf 92370185240710) (lf 5167996941) (lf 66528306077753) (lf 1335408))) (node (node (node (lf 95118293082253) (lf 868454) (lf 95118293082253) (lf 95118293082253)) (lf 63225878470707) (lf 118761685926038) (lf 3162419)) (node (lf 963870386017198226) (lf 106115288719529) (lf 139103053717661) (lf 3359083)) (node (lf 1318945) (lf 106115221553312) (lf 139104127393965) (lf 10939990040)) (node (lf 15637815465) (lf 1712331) (lf 68727329366077) (lf 917550))) (node (node (lf 82209907429036952849055752) (lf 8929061901273753084066) (lf 136903762043081) (lf 3350935)) (node (lf 7969822186296669536392) (lf 33539064487979) (lf 1859683) (lf 3424627)) (node (lf 12953329817) (lf 13490512007) (lf 1666395090623021106) (lf 10940022812)) (node (lf 94569476931722) (lf 50033618231379) (lf 8658067577) (lf 105565599039546)))) (node (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (lf 1360113478899417126) (lf 1744981) (lf 3383707)) (node (lf 12013756563) (lf 1396146674501828630) (lf 121510733439131) (lf 3342673)) (node (lf 120409073885339) (lf 33539064438813) (lf 62129454243881) (lf 3539325)) (node (lf 30239724216359) (lf 1663051) (lf 136905641320661) (lf 12885426211))) (node (node (node (lf 352267) (lf 14630568026) (lf 352267) (lf 352267)) (lf 106114751766673) (lf 1761367) (lf 3162407)) (node (lf 47832446984211) (lf 66524816023607) (lf 14832853197) (lf 3162467)) (node (lf 990879889489084564) (lf 70922862534705) (lf 1630362445917274154) (lf 9664225296)) (node (lf 3825541159) (lf 14027432139) (lf 13872528070710125068344) (lf 16644333688))) (node (node (node (lf 918828891648401546) (lf 16912449638) (lf 918828891648401546) (lf 918828891648401546)) (lf 92487031301390908245950482) (lf 1777753) (lf 3408183)) (node (lf 48929945346069) (lf 136901614297241) (lf 778331) (lf 3178861)) (node (lf 2214797329) (lf 811075) (lf 62129722695761) (lf 105563317338136)) (node (lf 1400875) (lf 1712209) (lf 14020102025498824900668) (lf 102266795671606))) (node (node (lf 936836693155217544) (lf 3825639475) (lf 14564368537) (lf 3473729)) (node (lf 1946378251) (lf 1414163272303001642) (lf 1859746) (lf 3309941)) (node (lf 319523) (lf 1646665) (lf 134156727894194) (lf 105563585773596)) (node (lf 4094009387) (lf 50033618214931) (lf 8658034753) (lf 12483076154))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2243ac40f08a9 0x1cf243bc22f0476 0x21e643b8737045a 0x21ee1ac835f0a21) (w 0x21f60bf81850a25 0x115243fc39306d1 0x21e42b4488186d6 0x221603387469107)) (q (w 0x18a2443c7230d8d 0x1c8c33c46298e46 0x222e08881549113 0x1a02341c61d0d05) (w 0x1a06317834b0c36 0x1c22446c0fb0615 0x19f633e888f8e16 0x2246384870b0dd5))) (q (q (w 0x192a23cc47906d1 0x146c2dd48938e46 0x20fc0888800912b 0x187c39085f4912f) (w 0x226e39187049133 0x1c1244ec7230e41 0x2254288889f910e 0x1c8c33548a18a36)) (q (w 0x1a3435d863a9147 0x1b32452c3610322 0x22a628b88a78c32 0x17d444ec89d0e09) (w 0x192a456c8951157 0x226c32e48af9112 0x22c61df887e9137 0xdec1b483a9001d)))) (q (q (q (w 0x1c8c37348b386ea 0x17d42b48721116b 0xfa41f68368916f 0x22ee30e86309173) (w 0x87a311c6bd0c45 0x77c18648bd834e 0x230613782ae917f 0x17d2461c22d0695)) (q (w 0x187439648c58e56 0x18c631888c78bea 0x116a464c3170f15 0x146c44148cb8196) (w 0x62c139800e9107 0x18cc3888656919b 0xa7232bc19104be 0xc641a248cf857e))) (q (q (w 0x234e14885b091a3 0x17dc2ca831d0bbd 0x8a4293856491ab 0x2366010803891af) (w 0x236e1c5839308b5 0x22462e088910ac9 0x23762fb85450a36 0x17a246fc28b04e9)) (q (w 0x228c33c48e1841a 0x2044260881e91c7 0x239e21588b091cb 0x12ac25484ef09e2) (w 0x23ae381868a91d3 0x12ee25d83610d72 0x160235cc47b0b9d 0xb840cd48ed8b3a))))) (q (q (q (q (w 0x23c624284f291df 0x1c52479c7a7001d 0x185c33048f58c3e 0x1c5c38c867a91ef) (w 0x3a47dc34911f3 0x1ab247ec119023a 0x1c6433648ff8e46 0x3a481c62b1203)) (q (w 0x23fc38a47a98f52 0x241e3e1800e920b 0x3a484c7a1001d 0x184c347479d8f3a) (w 0x24361f583689217 0x13bc27984d1099a 0x243625f890c921f 0x13c2393c7270be9))) (q (q (w 0xda4268891187ce 0x244e487848508fe 0xda2463c8c70ccd 0xd5248ac4d1099a) (w 0x23ba48bc5ed0422 0xe9c25548ef85ca 0x11e248dc4c91233 0x1864328446f88de)) (q (w 0x194615a82a088f3 0x4a609580090251 0x20ea095c3e706d1 0x1384407491d89c2) (w 0x2486391865c923f 0x249615089238cf2 0x249e28185070a75 0x18bc150861b0cc9)))) (q (q (q (w 0x1a9638586a49253 0x18b2495c4490c5a 0xf242f3492d91ee 0x3a497c3690b5a) (w 0x187432947998f32 0x1f9415f88388ca7 0x13241b44931901e 0x24d638c87169267)) (q (w 0x172a30dc61b0c5d 0x7440cd462f88f6 0x1a8644486a0926f 0x18e4130860d0cb1) (w 0x1e9e3d3819a8c1b 0xc2249cc68706c1 0x23be47781890316 0x18f23e1c7c30335))) (q (q (w 0x172a309c1910c26 0x24ee243863d8b3a 0x24f61a882090611 0x172c2e785a1126d) (w 0x104422b4937830e 0x61c0c582b2927f 0x250e480865e9283 0x1aba4a2c59d0afd)) (q (w 0x252635189478e32 0x20724a5c59d0b8d 0x13c24a6c5fd0c02 0x5dc1a9494f8782) (w 0x1f324a9c2d912a3 0x137c416495589c2 0xeac252495789c2 0xc6418b879092b3)))))) (q (q (q (q (q (w 0xd24444872092b7 0x257e196895d8bea 0x258640083170f0d 0x258e3bc832d0fb9) (w 0x25963c4832d10cd 0x14524b3c4df108d 0x138441c49698a36 0x1e563ca800e92d7)) (q (w 0x2aa4a0c941001d 0x2ae04a843b026e 0x1caa09bc187036d 0x98c18441b78d7a) (w 0x25b630c86ec8e57 0x1c144b7c7230dad 0xc8c0f4830292e3 0x6540cc82f092e7))) (q (q (w 0x25de115834a92eb 0x1b5a37bc70b0ded 0x1c8c37946d7916a 0x6540cc82ee916b) (w 0x25e60e681b485df 0x20fa4bdc37b0055 0x1b9a4bec7e7034e 0x92c184497f916a)) (q (w 0x1bce47a86f29303 0x1c1a47ac28b0615 0x260e2de85dd126a 0x180a4c2c8e30601) (w 0x431989878e22 0x78c0f589898322 0x263638c86f49317 0x1bd637a87190d91)))) (q (q (q (w 0x205a4c7c6790691 0x14ea4c8c865057e 0x92c1554993873e 0x18143018000932b) (w 0x187c32e829e8c07 0x1ba2302c7050496 0x16242ba4997926a 0xa8444d85c09333)) (q (w 0xaf415f87709137 0x238e47183029337 0x1f6a4cec1870369 0x1f224cfc80903d2) (w 0x19ca4d0c7c5057e 0x16242f0461d8c3a 0x268e0d385168ce7 0x1c52280c18d0a01))) (q (q (w 0xafc1a549a59146 0x26a628d85c0934f 0x179a4d5c6190cfd 0x7644bd49ad8b0e) (w 0x26ae4d586ec935f 0x161c2f549b18696 0x24ce26289329367 0x10d42d649b5894a)) (q (w 0x26b62a189ac936f 0x1b724a1c94305fd 0x95c18049b98dde 0x1b6638c86d89377) (w 0x10624dec5870bd1 0x150c2f649bf885e 0x270e30e82fe9383 0x1a5a4e2c4390bd9))))) (q (q (q (q (w 0xd841d286870e22 0x243625e890c8d2f 0x17aa4e3c4ef09e6 0x8ac3a549c98b4e) (w 0x272e116822b8fae 0x26a2115c8790455 0x15142f149a98be6 0x273e161881c939b)) (q (w 0x115c1ba846b06d1 0x3c20889d188ba 0x137c40883ab074e 0xeac40849d38f42) (w 0x2756067890909be 0x274a4ebc4df1021 0x116a4e9c91f13aa 0x116a4eac47106ea))) (q (q (w 0x10ac21684eb07aa 0x27664ea89d106d2 0x11c41b483a713ad 0xa422d845d0856) (w 0x274e4e98025123e 0x274c1ee88db0255 0xa422d845d0856 0x12b246dc025123e)) (q (w 0x15142b349db881e 0x1b2e38586ca93bb 0x13aa4efc3eb0255 0xdd42268369097e) (w 0x10144ef83dd080a 0xf741ba836893c3 0x27964ac84bf13c7 0x13aa4f3c4bf06d1)))) (q (q (q (w 0x12924f4c46b097a 0x3c06789d1097e 0x13ba4f2c9e913ca 0x33425388fd02f6) (w 0x277c4e8846b097a 0x27844f283e707de 0x274c46d84df1022 0x1dfa46dc91f0f42)) (q (w 0xa422e48fd8646 0x10cc1b449d3804a 0x279601483dc93c3 0x6e4012802908b5) (w 0x236c48f87a108d6 0x277c4f281b893d7 0x27ae4f588db0f42 0xda24f6c09908ad))) (q (q (w 0x137c40883a713d2 0x27ac48f83d506ea 0x236c3d081b893d3 0x274c473845a8373) (w 0x944f489eb123e 0x14d42b248e78372 0x1bac4e9c21f0a26 0x187c30b864b0d8e)) (q (w 0x21e44d487050e12 0x207404082c30a36 0x11d423983c50ebe 0x205c22f81cb13b2) (w 0x116c40a81b51032 0x1e842f988e70f92 0x236c3f0891f033a 0x8401289e913d6))))))) (q (q (q (q (q (q (w 0x10d41b441b58372 0x192e1eb84ea8373 0x1b1e235847106d1 0x25ea46dc37b08b9) (w 0xda4484845b0736 0x1e8420284111166 0x6d44e883a70756 0x120c1b441b5874e)) (q (w 0x275c0da891e8f43 0x22ce0ca82f2836b 0xf72473c6c708b5 0x27660da897b93be) (w 0x27624f4c1e90fed 0x276648f845d080a 0x203c1ee83e711cd 0x276440881b509ba))) (q (q (w 0x2766216836891cf 0x171c2e782910b5d 0xda44ea891e93d7 0x27be40884bd097e) (w 0x159410f850d0a79 0x1864373864d0dba 0x19b4337861f0c2a 0xc8c2a283030cd6)) (q (w 0x247a30ac1e90be6 0x27bc27584a5089a 0x6d640888e7036a 0x6d2326c4bd13cd) (w 0x11942df41b589be 0x9240ca82468cd7 0xf9c20289d0848f 0x247c26f881113be)))) (q (q (q (w 0x12741ee41b5836a 0xdd4336c4550493 0x12f41b483eb11cf 0x205a4f7c4bf0d8e) (w 0xf724f8c81509f2 0x1b1c09589f3874e 0x9c22a847108d6 0x1152095c0991212)) (q (w 0x1b1c27583d587aa 0x4ac25389f5874e 0x129a095c9ef036a 0x27de09589ef0756) (w 0x4ac4fb804f0949 0x277c275412b93de 0x6d422789ef13ef 0x1b9a095c12b080a))) (q (q (w 0x161c2e341b59242 0x15942ee89ef8a32 0x27e62f986e70e2a 0x1b9c32786cd13a5) (w 0x198c30f86170c32 0x146c150865d0cc2 0x185e0d385f30586 0x14ca30cc28b05d9)) (q (w 0x187e2e385cb03b6 0x1592095c12b13ad 0x4ac48f465d8a1a 0xabc0e681368257) (w 0x3a48fc2b30cc3 0x8841ab47578eae 0x275e1ec845493a7 0x261c34349fb89e6))))) (q (q (q (q (w 0x2622343c3610002 0xbc24c3c24d04aa 0x27f61aa835303a6 0x13ba4ffc26f0565) (w 0x122c500c4f3078e 0x179a501c36306ce 0xf5c4a74a058ab6 0xb5c1a9494f875a)) (q (w 0x13c41c984ee940f 0x282e21584a49413 0x28363e684dd0f9d 0x283e3e282bd0eb1) (w 0xda2508c52f0b8d 0x103c22b40338066 0x11be23788ca9427 0x12a4465c4390af9))) (q (q (w 0x26141a44a158816 0x285e26085ea930b 0x76e2e381db0b95 0x286622e838d08ad) (w 0x248e14f89230695 0x1f1450dc0670e71 0x18363068190943b 0x287e1e383cf0101)) (q (w 0x288625683c10951 0x288e27080b702a9 0x18aa512c26f0b09 0xfc42784a278e32) (w 0x22742df4a2982f2 0x28ae2c4889d8bea 0x115a516c9470e49 0xcb41a34a2f88e6)))) (q (q (q (w 0x15ec2d64a318bf6 0xbf42bb4a33851a 0x151429d42fd8a82 0x8c1c88038946b) (w 0x289e51386ae8047 0x1a761b088eb0d39 0xfdc34348eb87ca 0x1ca42fa4a3787fe)) (q (w 0x1b3451cc6ef0e53 0x121423f83688d9b 0x1e8623e87a09477 0x124c36e86ef0d65) (w 0x4040aa46b38a82 0x1cbc0ad87528dbb 0x28f60ec80368ddf 0xa7a51fc26f0afd))) (q (q (w 0x18c40aa48c7918e 0x24b6496829e9483 0xd5a495c92b02a9 0xb641a94a438482) (w 0x291e0e58136948b 0x1c64524c7250be9 0x6dc3544a4b8e2e 0x293622481b78bea)) (q (w 0x1772318c6311115 0x1c643924a4f9496 0x1a3c1b047178e2e 0x29360628a4c8d1f) (w 0x1f5c28d86cd0a21 0x29461ef84ea8d9b 0x187a529c1771225 0x1af43544a5588fa)))))) (q (q (q (q (q (w 0x17d438b85e28d53 0x295e0ba84f28e2f 0xc1452cc61d0e59 0x1a143334a5b8bea) (w 0x297619187788ccf 0x297e22a802708ad 0x1ac2530c3230601 0x13c2384c7090e16)) (q (w 0x199c151470b82ae 0x299622f845494c7 0x299e01480270561 0x1bb2534c2dd0b9d) (w 0x28e62b186ed9472 0x13aa535c4730c3d 0x9409b4a6d88e6 0x29c615682af14df))) (q (q (w 0x29ba539c11114b5 0x29be15682af032e 0x55253ac42f0c3d 0xf242754a77818a) (w 0x1e8453a4a79879a 0x22ac2e04a7586d2 0x29ee28d85109157 0xa7a345c68b06c1)) (q (w 0x265c2ee4a7d818a 0xb0c0bb8758932f 0x179a4d0c7c51342 0x1f7448a8a7f8b3a) (w 0x7442994a818bf2 0xaba542c5cf1507 0x125a543c2df0192 0x16742f44a898222)))) (q (q (q (w 0x1a3634683609517 0x15f42c2828d0b61 0xd844858642951b 0x145c0e0852c8c87) (w 0x1af435a41c18a22 0x242e09184ac8d6b 0x1ab252cca590be9 0x22b43eb46ad9112)) (q (w 0x1b3636687d29113 0x220a444c8890fa5 0x1d6439181770dce 0x22242fa84650e42) (w 0xc02390c7d70fa6 0x29ec3eb472394b2 0xad41a94a598fa6 0x17d45168494951f))) (q (q (w 0x13c421984f2945b 0x2a4e48a85e69523 0x1c6435781030929 0x12bc357c5f50e4a) (w 0xd2a38cc4d30ef2 0x22243ed4725857a 0xabc01282ac952b 0x2a042fe87da952f)) (q (w 0x23660e788d89503 0x9ea27fc18d09fd 0x62c13c427b8316 0x7de0c481f684f3) (w 0x9d213bc18b04ed 0x6240fc42758316 0x237e0c588de83f3 0x25e2115c3350455))))) (q (q (q (q (w 0x6040f84979830e 0x22562fe889483e3 0x1662294c5050a51 0xd6c1d245998a12) (w 0x7ce0c081f2874b 0x14b2295c5050a55 0x14242cd452d8a0a 0x165e28485968b37)) (q (w 0x97a130c18304c1 0x60c12e425f8306 0x6b60bf81ac84bb 0x154a2aac5070aa9) (w 0x6040f745538a0e 0x6c60bf81b083df 0xdca0d7c17f035d 0xd641b8437386b2))) (q (q (w 0x13f60c284fc86e3 0x222a27dc18509f5 0x17f446b488b89be 0x22862fe88a091af) (w 0x262a32bc1830cad 0xd7451b498b8302 0x257e2fd895e946f 0x254cc15f1115)) (q (w 0x1844000460f8c1e 0x181e30380008c23 0x2304c6090001 0x18cc0c840018c16) (w 0x18ce31a81908c17 0x64231ac6370321 0x18ec0c846378c72 0xd8634483608323)))) (q (q (q (w 0x18922fac72d0be9 0x1a1431346258d7a 0x18e638886be8c4f 0x18fa31dc7110d21) (w 0x1c44322463f8e22 0x181e38986068c8b 0xd82319c7130c65 0x1c0c30443618e26)) (q (w 0x18d638186348c13 0x1b02342c7030d15 0x1b9436946898dca 0x637280008d17) (w 0x183a31bc6e50c6d 0x1aec346460f8d76 0x184633b86108d1b 0x3a0c3c187001d))) (q (q (w 0x63400741938326 0x5f60be800e831b 0x3a0c4c189001d 0x1e8c007418b8316) (w 0x1a463d5800e8cef 0x3a35dc7af001d 0x1edc00746bd8f76 0x1b063bb800e8d7f)) (q (w 0x3a369c7bf001d 0x1cd400746e58f66 0x1e003819a801f 0x66a005c00b0335) (w 0xd7c27e400d801a 0x13ee1af84fa8337 0x13ea0cdc5030335 0x10bc51944fb8a06)))))))) (q (q (q (q (q (q (q (w 0x1c0e1e4855a89fb 0x29da388c5fb11a1 0x17f4441471389c2 0x1cd62708a4c8e5b) (w 0x1dde23184610d19 0x17dc1ef83ef0e41 0x1f6c4eb87cd141a 0x10e427584ef0fba)) (q (w 0x161c21a85a30b3e 0x1f72390c4ff0afa 0x158c2a185451526 0x1f6c3d1c7d50a36) (w 0x1ca44b687d714ea 0x1eae3e98369085e 0x1f6a3d7c5fd0fad 0xf7c3d587af14ea))) (q (q (w 0x101c2158a0d09d6 0x1c861b48721085a 0x15f23d5c10714c1 0x137c44c47b389fe) (w 0x1eee19b85bc8f6f 0x24d438285650bbe 0x1ca4524889912da 0x12d40b887788f7f)) (q (w 0x129421a864a9107 0x1c8420584bd0afa 0x4da390c4ff06d2 0x1c0c548d18042) (w 0x4445114a338016 0x29360ab816b0eb2 0x1e8e1ef87a30fad 0x1eac3bc84d309e2)))) (q (q (q (w 0x1ca4524896d1202 0x29de05a88c694c3 0x137c3e74a9b8586 0x9bc54d87c4953b) (w 0xf242784a9b8496 0x29843ee84d11526 0x1d6454e8a9b0f8e 0x92c3e78a0108ea)) (q (w 0x29861b380a3082e 0x25b43d1871909d5 0x1c661fa84df0e52 0x1e8e3e289a114ed) (w 0x126c4d0c39f07b9 0xc5c1a34a778222 0x9bc53b87c69537 0x92c46286b50f46))) (q (q (w 0x11d4274875909be 0x105c5308719089a 0xd9c27f857f0146 0xfd43e987cf0e42) (w 0x41c3bc47198f66 0x1e8e25784d3092a 0x1f6a530c2cd1461 0x293448847198e32)) (q (w 0x24043d5877909a6 0x29364628a490c36 0x111c05c891f0f89 0x27405188c50d52) (w 0x283420b8759000a 0x117c23984870f9a 0x1c643d983f50c3e 0x1f6a38cc72106ce))))) (q (q (q (q (w 0x29de38c87af0c3e 0x2a7e20b80a30afd 0x1ebc3ed8a7708e6 0xd9c27f87190afa) (w 0xf9c27547198e42 0xd9c54684d114ef 0xe1e1c388a49543 0x2a8639084ff1541)) (q (w 0x2222551c2cd0695 0x2a9622f87cf09be 0x1c6455087db0b0e 0x148429188a49543) (w 0x1f3c3db8714954f 0x17742a287d68f6f 0x161c3ea84af0f6e 0x1c64550859d0fba))) (q (q (w 0x14ea3dbc72114ee 0x28dc0c883a30a9a 0x6ac287836d0d1a 0x11241fb81bf0572) (w 0x2e422388c70546 0x1aa4333826f0f8a 0x23142fa87c70db2 0x28343ac8a4d1492)) (q (w 0x117c23984870f9a 0x1f442c2824b0f6e 0x1f4c27f87930f96 0x1f543e78721075e) (w 0x1c64550859d0fba 0x134c52e85e08573 0x1340fb47b7895e 0xc2c1848199146f)))) (q (q (q (w 0x297648a85b1149b 0x2a86002809d123d 0x2aa6185804d024d 0x19e2555c0a10615) (w 0xdac1ee4aad9132 0x126429c8a59155f 0x187447f88870606 0x41c191871f0e2a)) (q (w 0x1f7452e87c70f6e 0x134c48a83c70ef2 0x1f3c1b384af0782 0x15ec1fa85870faa) (w 0x1c6415c8a770fb6 0x223424a44998e42 0xfd43e78a49128e 0x29763e784df095e))) (q (q (w 0x1c5447f84df0f45 0x1f3c52e87c70f6e 0x159a3d1c7dd07ea 0x1e8c53b46ed8dda) (w 0x161c39084990b3a 0x126638c82b90af6 0x161c24c8aa50fb5 0x2a843e247a38e32)) (q (w 0x231435484470172 0x1f3450684170eb2 0x117c3d18473090e 0xae41fa857b0932) (w 0xae638c872106ce 0x1f5a24cc7af0fb5 0x1ebe3ee87a38bf2 0x196a3dbc4990b3a)))))) (q (q (q (q (q (w 0x1edc15c4a0d8c1e 0x186c51142b98e32 0xe9c2524719918a 0x12fc53b47b7897e) (w 0x29de0db844694bb 0x2a9613787c50172 0x2ac6222836b13e5 0x117c4aa83e7036e)) (q (w 0xfd420787cd14ba 0x6de39082b90f6e 0x2a043eb47b78932 0x2972540c3c914bb) (w 0x246252ec4a50786 0x55c25f8a2301f6 0x22ec25f8a8109e2 0x29741fa8ab10d56))) (q (q (w 0x117c24387cd0eb2 0x1edc54084eb14da 0xae425f81b70be6 0x199c14f41b78e42) (w 0x1aae08187128573 0x1612390c42d1195 0x1ca23dbc57f085e 0x1f543eb8a351372)) (q (w 0x177444188769197 0x21de37387150ace 0xf7c1f788790acd 0x246619586129107) (w 0x28da52ec09d082d 0xc241858355047e 0x2ac60b784f09503 0xd2a1f8c4d307e2)))) (q (q (q (w 0x19f42e04aad955a 0xfd42c0467d8696 0xca416589889567 0x4c03180bd064a) (w 0x19e40aa83490696 0x8ac46288990c36 0x2ade0f288a4956b 0x1de455cc1031445)) (q (w 0x55c0bb81710eb2 0x1f5c2a287169577 0x151437647178faa 0x2af6115895c8ddb) (w 0xab255fca230eb1 0x9bc1854ac18396 0x15c437985dc9587 0x1f542c484f90a8a))) (q (q (w 0x1bce3eb87d307fa 0x12bc37989fb0f99 0x13343ee842d0866 0x1f641b484bd0f9e) (w 0xd52379c4e7036e 0x1bcc3ed4ac58442 0x125438488948de7 0x1b22384c3fd08ca)) (q (w 0x151452c85dd126a 0x11541b587d509f2 0x1d6408187090f9a 0x10b421984af02ee) (w 0x12f43e784cf0ef2 0x1f740db87d90b12 0x1f5c3e98369099a 0x258c52585e08d93))))) (q (q (q (q (w 0x12bc27986c90f92 0x1f642c484cf0866 0xda426687dd036e 0xda425e87cf09be) (w 0x1aba364c6f30fb6 0x187a357c7cd07fa 0x1b241b484390866 0x288c51384948d93)) (q (w 0x55c0bb87590206 0x1eac2b784948de7 0x1a841a547098bc2 0x119416680b7088e) (w 0x5ac43c87c90eb2 0x1a860ab816f02e2 0x17aa3d5c9d30acd 0x23ec2f049d3885e))) (q (q (w 0x23ee2c484b5065a 0x5d43418a610eb1 0x23ec2f088790e3e 0x16243e484b5065a) (w 0x1b2427748fb82ae 0x150c2f687dc94b3 0x1de455d888311f6 0x1f5c36483fd0d42)) (q (w 0x231430d88990dce 0x116a441c1b70fb2 0x40c0aa83d9015a 0x13ac0ab81710ef2) (w 0x23ec39687d291f7 0xf7c44187cd07de 0x1b9c3eb86c909d6 0x2964462861b1132)))) (q (q (q (w 0x2dc53b472d8fb6 0x11fc3ac845f1107 0xda423587cd07fa 0x1cb639681b70fb2) (w 0x111a47dc6110da9 0x25c451a4a61816e 0x25c62c484f9112a 0x1f4425480fb1569)) (q (w 0x29de39b87930f96 0x2b1e0ab832d1579 0x2b1e5638a170fb9 0x1f243bc8a77085e) (w 0x1d640bb817502d6 0x55c364836908ca 0x297c04c879494ef 0x1294254804f08ae))) (q (q (w 0x1b241b48795880a 0x1f2455a87789593 0x1f2c3e8817702d6 0x2afc39b81570f26) (w 0x12a407d85f51176 0x1f2255ac3ef02ae 0x1de41f78177158e 0x1f5c55a83f50d42)) (q (w 0x1a8444187588d43 0x29dc55a83f5085e 0x13bc2758ac90f9a 0x1f3c3ed86c906d2) (w 0x56452046a18e5a 0x57c5114a77816e 0x13c41f78737156b 0x12a407d85f51176))))))) (q (q (q (q (q (q (w 0x2afc0ab8718957f 0x1f343ac84a901f6 0x1a84235842b08fe 0x1b241b4872d0f9e) (w 0x2a743ca89548d43 0x1cb423589548e5b 0x1a8636483690d42 0x1cb62a8854f1149)) (q (w 0xda4350847d14b1 0xf5c53a84a48f2b 0x161c44c887694b3 0xfbc39b83df14aa) (w 0x1f3c3ea854509d6 0x11f436487d70f2a 0x1f723cac3690d42 0x1a8436487951392))) (q (q (w 0x3ec255479586d2 0x13aa53ac39f10ef 0x29661b4847d14b2 0x1e5635086c90f2a) (w 0x2afe1fa839f0949 0x1c22563c31912b9 0x15a2384c4b5020e 0x173a4d5c34b1356)) (q (w 0x296454e4ac985b6 0x1a8636486a10f2a 0x1b2608184b50929 0x1d623cac0a31541) (w 0x5ac3e488791546 0x29660b7815702e2 0x1ac2550c24b0615 0x123c2b84aa38dee)))) (q (q (q (w 0x14a60e48528891f 0x135e26b84d906d1 0x1772371c6130dc5 0x15142ee4acb926a) (w 0x115404e841a959b 0x1b842a94acf88b6 0x170414385988aa7 0x168c203857c8b33)) (q (w 0x16662cc85ba95a3 0x15fa569c0cd08b5 0x14a42df4ad58b4a 0xa6412e45298b76) (w 0x111c1fa857c95af 0xef41d9853a95b3 0x2b7630986d495b7 0x29ba56fc5891599))) (q (q (w 0xda2537c5b111a6 0x19e41a54ae186f2 0x12ac050841895c7 0x8dc165871095cb) (w 0x2ba60518aaa95cf 0x1cb416582370689 0x178c2f085950b26 0xd941c58ace95d7)) (q (w 0x2bbe13782ac95db 0x1f1405682b51181 0x57435581550696 0x26cc44e48c18206) (w 0x2a961fa8aa495e3 0x191e31a864703e1 0x9ea579c2db06a1 0x2bd615982b10516))))) (q (q (q (q (w 0x11b623b846d06d1 0x1206244848106d1 0x21fa244c43913d5 0x172a43fc433078e) (w 0x2b942524af78b5e 0x2be617485ce95cb 0xd2257dc319068d 0xb542e44afd8632)) (q (w 0x16a42f54aff8b52 0xc3404f82789603 0x158c3eb4b038612 0xe544f54b058a32) (w 0x19140f74b0786ca 0x1bdc2b841ef8c16 0x9b41594b098e4e 0x2c3616a85ca9617))) (q (q (w 0x2c3e1b283670d41 0xefe1df83c114d9 0x2c4629981970b5d 0x1f343ac83fd1105) (w 0x2c32441c473090e 0x10542c24b0d8b42 0x2c5605a81549627 0x2c5e1e683c30949)) (q (w 0xda258cc20f0289 0x9ac2c043c7878e 0x231c3e24b1b8b42 0x2c7612580ad054a) (w 0x1c2254fca9f0af9 0x75c29947098646 0x2c860a38494963f 0x14f42c780450d2d)))) (q (q (q (w 0xf0c2f346978bba 0x2c961d38ae49647 0x19520dec1bd1149 0x187a11ec23d0c66) (w 0xda232ac3650b4e 0xd9c59249c99392 0x232c2a28696964f 0x226438a87cb0fa2)) (q (w 0x1f5c3ea8a490db2 0x2ca61d88b048d2f 0x2b3a595c5870ba1 0x1a4a596c36506ea) (w 0x8dc309436186c2 0x68c2894b2f8466 0xa5c2de4b318a46 0x2cd613f86569667))) (q (q (w 0xd4a59bc36b0a21 0xb6c1a94b3982da 0x1a3437f85969677 0x2cfe1e089e0967b) (w 0x23ba5a0c587153d 0x2d0e1a98355047e 0x23142c386a915b1 0x109c59e4ad99112)) (q (w 0x33c22b4b458512 0x167c2be4b478826 0x17725a5c4071693 0x160a5a2c5e3168a) (w 0xf044ec4b4d854a 0x2d4632c825c969f 0x1bfa5a9c24b0aed 0x10ac20d4b558d1a)))))) (q (q (q (q (q (w 0x161c2ce8a9496af 0x2d661b3855a952b 0x17aa5adc59d0bd5 0xff42234b5d952a) (w 0x2d861fe844496bf 0x22225b1c51b0ad1 0x104c22a4b658b12 0x23341854b6786ea)) (q (w 0x163c058868696d3 0x15c4223801b06da 0x1f343ac83fd16c2 0x1f4422f8473090e) (w 0x6f200dc7930f96 0xa240ff858f0702 0x158c28885130aca 0x12bc28c87170bba))) (q (q (w 0x14f400d84eb13d6 0x24d44b683a30742 0x1aa436586f70db2 0x1c9c52487291196) (w 0x1f443ec84f9118a 0x2c3c4ef87930f96 0x1f5c3ea85450fa6 0x2b0c507401b8fba)) (q (w 0x1a0c18c834b0f8e 0x1f2443c85f50e2e 0x5bc0b8816b026a 0x13ac0ab84af09b6) (w 0x6dc1b1848309e6 0x1f5c58789df0036 0x232a00dc7cf0fba 0x13e42c48adf091e)))) (q (q (q (w 0x1c9c37b87cf0fae 0x6c3ed8a49126a 0x2c63ee87d50fa6 0x117c2388b411111) (w 0x6c3ed84ff161e 0x6f605887d9036e 0x13cc2758a5909b5 0x1f640db8363037a)) (q (w 0x1f6c2fa86830162 0x1f5c58789df0036 0x11cc25f8ae48037 0x2d943ed40b18f42) (w 0x6c587845f0162 0x1f6427c88cb073e 0x2c63ee87d50fa6 0xdfc4f58b290d2d))) (q (q (w 0x12fc56f86a10fb6 0x25b405884eb095e 0x292439488cb126a 0x2c3c4ef87d909f2) (w 0x1f5c3ea85450fa6 0x2c600d848d0fba 0x1f343ac80b715b1 0x120c23884850fb6)) (q (w 0x2c40db84ff08be 0x103c1ba8454837b 0x2c141f08b44891f 0x1f2c3e885b30b8e) (w 0x1a5e2ee858706fe 0x2a9434b84650fb5 0x15f42bf87590e6e 0x1f1c2c3817702f2))))) (q (q (q (q (w 0x258c19185dd0f92 0x1ca438b893512da 0x1de424787cd1492 0x13cc27584af0986) (w 0x2c42b581b7037a 0x13fc3eb85450036 0x2c3c4ef87dd0faa 0x2c622f88828037)) (q (w 0x24542f683c307b9 0x6c58789df0d42 0x1a5e12582ac837b 0xff416185770f8a) (w 0x11c424287cd0eb2 0xdac0ce82b5037a 0x146c36685130b82 0x1b2c37b888f09f2))) (q (q (w 0x1f6c39387d50fa6 0x1f3c3ec87d70162 0x2cb435740b188be 0x1f6448a84af0f9e) (w 0x2c427584d50ef2 0x2c600d8b0f13be 0x11c427f8a95153d 0x6dc00d8b0f08be)) (q (w 0x2c744ea41bd8162 0x172c54f857f056a 0x6dc00d8b0f0b3a 0x1a8627f81bd0162) (w 0x11541fa89a10925 0x23043e346af86ea 0x5d455e8879062e 0x2a543e484650eb2)))) (q (q (q (w 0x1abc3e68a9f1576 0x231434188bb0d6a 0x13fc35087db0bea 0x55c25784d50ef2) (w 0x1f5c0de84f309d6 0x6c3e78b0f13be 0x285a058c0b1036e 0x17b42ad81990b5a)) (q (w 0xf720dec4c10f42 0x1a86252844d889a 0x13ac0de83a715ca 0x277c00d80b10982) (w 0x13ac22f8b5d161e 0x277c00d80b10982 0x16a42e5401b961e 0x6f61fe86f28163))) (q (q (w 0x13cc27884831229 0x1bce30e83028d9b 0x6a38bc6670541 0x6f43bc47378f5e) (w 0x1a9453041bd82e2 0x1f5a3c9cabb0c5a 0x1e4c3e3c7c90c02 0x1d643ec84f107fa)) (q (w 0x6dc48a83e70f9a 0x120c3d08473090e 0x117c39b87cf0036 0x1f323c9c01b0932) (w 0x1f3c3ec8b2d037a 0x24542578793121e 0x289c35741bd8e6e 0x13fc05a8a9f02aa))))))))) (q (q (q (q (q (q (q (q (w 0x16742e582db0f8a 0x5dc3ac8103037a 0x12bc48781570f9e 0x13543bc8915099a) (w 0x1f1c39b879309d6 0x6f600d84990036 0x1f5c2fe89c90fb5 0x6f41f383eb09ce)) (q (w 0x6c39b8793121e 0x13040db8b24837b 0x120c3d0847308fa 0x6f400d87a30fba) (w 0x1cde1f387a08d5f 0x12623acc1250951 0x1eba357c01b0d5e 0x1f723c9c4eb0982))) (q (q (w 0x12f43eb85f91392 0x1e4c1f389df07d6 0x6c0de86af0932 0x6f610885e88037) (w 0x16ba24cc22106a1 0x1e4e2e486af886a 0x116a3d1c1070929 0x19140f947af86f6)) (q (w 0x11d422d47c58c16 0x220e16687f28f8f 0x1cb2444c3230bc5 0xd1a460c5250a4e) (w 0x182a465c2c7064e 0x2bf24b1c223044e 0xda2507c31911c6 0x13ac52cc4d3099e)))) (q (q (q (w 0xc4c162834694c3 0x88c1138190952b 0x226418b898e954b 0x340058798931f) (w 0x2af608f830c9577 0x15f255dc0071575 0x105a56cc4350856 0x10cc4f34b058856)) (q (w 0x12ac05084a493cf 0x29762158a5c961f 0x13c22cccb550b31 0xb941ab4b1d87de) (w 0xb841a94b298482 0x2d1611f83549683 0x28ea5aac2730615 0x7540114b5d87e2))) (q (q (w 0x19f2011c07f0106 0x145233ec22d0a36 0x17b244fc5c1113e 0x23345894b658422) (w 0x27c1844b6b8f32 0x41c4b94b6d861a 0xb841728aba96df 0x2dce1bd83dc96e3)) (q (w 0xc8c4b989a51399 0x2dd649984a8934b 0x187a244c4890b8d 0x158a588c9eb1622) (w 0xa3413c497f92fe 0x2de631a869896ef 0x15ca5bdc3c90bd9 0x85c29e46f58dea))))) (q (q (q (q (w 0x229c4dc85650a26 0x1c745bec5f312da 0x238e471834896ff 0xd2a491c2bd1245) (w 0x10b41e34b81924a 0x9d21e3c4ad0956 0x2e0e2c2857d051a 0x16125c2c40f0b09)) (q (w 0x2e1e207857d051a 0x16125c4c1ff1311 0x2e2e2078b8704ea 0x2e02491c5f31245) (w 0x10ac22d4b81857a 0xaba5c6c37b11b6 0x4dc0cb81cd04f6 0x6844c44b8f95ea))) (q (q (w 0x13e42b841a98352 0x2e4e12b85749723 0xdc25cac6450c15 0x15d21b0c35906c2) (w 0x194c10f4b97931a 0x2e6e12b829c9733 0x87a392c22d0e49 0x140c4c448af915e)) (q (w 0xe3c22d4b9d86be 0x85c17f4b9f8732 0x2e8e5cf85ce9743 0x12aa5d2c3df0acd) (w 0x2e9e4858419085a 0x17a45d4c2110ab5 0x67434b4bab86a2 0x194c30e821f05fe)))) (q (q (q (w 0x2eb621684188d2f 0xbfa5d7c2cd0ec5 0x277a5d8c24d063a 0x2ed62798bb3899e) (w 0x17b25dbc9210541 0x1cdc3664bb98aae 0x13bc39b84f09777 0x2efe1c7837c977b)) (q (w 0x177a5e0c2150015 0xe341be4bc38a8a 0x2f1e27c8572978b 0x1e2a5e4c0c5088d) (w 0x21b25e5c8050202 0x17e42b14bcd8c02 0x270e4e185f4979f 0x1c35e4bd18632))) (q (q (w 0x1c3ce4bd38016 0x106a5eac00d0016 0x16b25ebc49f085a 0x2f662f685e90872) (w 0x1c005800d1211 0x15fc3db88d297b7 0x2f76216841691a7 0x238410689c50b59)) (q (w 0x2f7e47081f6938b 0xc225f0c20d0ab5 0x1b140cd4be38516 0xf2c0a246c58c26) (w 0xbb21e5c4d309e2 0x10241b44be583b6 0x23d413c830a8813 0x2fa62c4886297cf)))))) (q (q (q (q (q (w 0x2fae3a885890e99 0x2fb62778a0109b5 0xc325f7c4f90fd5 0xf342ad4bf18412) (w 0x2ace2c38ab297e7 0x2fd61b1836509b5 0xb9c1ab4bf79412 0x17a45f985ea97f3)) (q (w 0x2fee22f84ee97e7 0x297c0694bfd895e 0xe645414bff88ae 0x2a12600c5c90b96) (w 0x30042d7843506ca 0xa141dc8386950b 0x17742b182030386 0xe1e2fc85650bbe))) (q (q (w 0x8b4601c51b0ac9 0x14062bc8500980b 0x15e613f808b15ad 0xd4256bc9150bd9) (w 0x47c2544c0785ce 0x17e42a28a389813 0x302e2368b049473 0xab2606c1e90a79)) (q (w 0x22a43944c0f85b6 0x11943ae48a989f2 0x11943ad4c119012 0xff43d14c138fe6) (w 0x1d5c23286d2982b 0x306616b8356982f 0xa342bd80a304f5 0x307647284ea9837)))) (q (q (q (w 0x161260fc28d0559 0x26c13d4c2189fe 0x2812611c2b1055a 0xda502c367099a) (w 0xf4402f4037872e 0x4fc0a285ed008e 0x2c560ac8b1487a3 0x173a612c2e912a1)) (q (w 0x182613c455071e 0x90455d4c298096 0x130c4744c2b847e 0x13c423589de985b) (w 0x30c636384f2985f 0x1c0a619c47113cd 0x113c52e47038422 0x2f5e0508bd694bb))) (q (q (w 0x2ca25b8c2d916e1 0x17ec57e4b2982e6 0x2a2626f8a8895fb 0x28ca4eec5f913b9) (w 0x17dc3394a33801a 0x27362fc89cc8ce7 0x2d7a5e4c4e11791 0x137c3644b5f89ba)) (q (w 0x2bb61c98aec8d93 0x232a55cc1591571 0x6145ce48cb8bee 0x30162fe8c04973b) (w 0x2cf2613c477184d 0x17e44d24b3d8a12 0x22b62fe88ac934b 0x1cb2515c5f71455))))) (q (q (q (q (w 0x1414460472d8a0e 0x6a60bf81a89183 0x29da553c505154d 0x138438c4a7789c2) (w 0x1efe2fb87be8e33 0x35e06b800501b1 0x2cb206cc4dd16c1 0x17f456f447788ee)) (q (w 0x283e2fd8a0e95bf 0x2b1a392c6010e49 0x17ec5e84ac78bf6 0x19f6300867c96c3) (w 0x1b6304862100d9 0xeb2310c97506a1 0x15fa5e8c04f0942 0x49261ac7b70b62))) (q (q (w 0x1fea092c003000a 0x1df407d8a7706ea 0x29de0b781750eba 0x17ec27584c11015) (w 0x1fdc0b7812914ee 0x4a61c6838b02f2 0x22921c5c4f90a25 0xb4c1a84a778a8e)) (q (w 0x9ec0028136986f 0x30ee05085849873 0x30f640f85450a79 0xb46319866905a1) (w 0x19a642f851b10e5 0x14aa61fc6410359 0x265c2b2452b95ba 0x2b760ab8352932f)))) (q (q (q (w 0x310642d851b10dd 0x310e42b851b10c9 0x30562578c1511c9 0x1c005800d0da5) (w 0x311e2c4883a988b 0x161c2c14c49906e 0x313621784569897 0x241636489050bc1)) (q (w 0xc2a627c0990615 0x6643958a37946e 0x314626085ec8e57 0x234a629c0cd055d) (w 0x13fc61a4c5584de 0x31661fe857098af 0x1cb262dc17906a5 0xcc40c84c5d87c6))) (q (q (w 0x241c2c48bd298bf 0x1c005800d0da6 0x318e02e821498c3 0x1c005800d0319) (w 0x319e1318a3298cb 0x31a6436858910d1 0x31ae3c784b5108d 0x19d20f7c1ff03dd)) (q (w 0x1e8427546758c6e 0x1fca637c3a718db 0x13c0934c718b12 0x2d7a639cb6d061a) (w 0x304c3f24c75816e 0x31de21c8b109827 0x15f263cc51b0b79 0x103c52f4c7b881e))))))) (q (q (q (q (q (q (w 0x31fe2c38c7a98fb 0xc1a640c26f0611 0x941574307822e 0xaba641c26f15de) (w 0x9601281b318ce 0x321627e8bd70bd5 0x115c22e838d13c1 0x321e2328b5e93c3)) (q (w 0x2fcc5ec8b590b59 0x12862508c7296b3 0x31ce1ca83930b9d 0x352644c37707b9) (w 0x16ba645c473090e 0x144a2d7c26f04c6 0x8445ec46f58dea 0x18cc61f4c8d96b2))) (q (q (w 0x32461cf84ac991f 0x292e2fb8a4b0ce5 0x1c5424a8ab30bc1 0x2ace46288990d6a) (w 0xac23c9c7931591 0x1abc2e74c9381a2 0x118c2dd4c958b92 0x1cb62fb872d1182)) (q (w 0x162428d8b7f0bbd 0xd5a5bfc5450bf2 0x2e444d4c9782ee 0xa7a44dc2c308ca) (w 0x1444ed4c9984ae 0x13843b14c9b809a 0x327436388e6993b 0x327e25e84bf06d2)))) (q (q (q (w 0x327c650c4df0ec9 0x327c4868ca0993f 0x2c0068756993f 0x1c0c44ca3800e) (w 0x319461a4ca5801a 0x1e0a632c2db05ae 0x16742e44ca78202 0x329e0888ca68b93)) (q (w 0x318a4ecc9d914bd 0x2d43b141f983f2 0x7a43f64c63818a 0x11c02f4ca98fbe) (w 0x1df202fc145027e 0x2dc3fd4cab8206 0x2dc3f24cad8eba 0x1da2657cc630eb6))) (q (q (w 0x3a658c1a7016a 0x1c35d4cb38016 0x2f4a65ac00b001a 0x19c39d4bd3801a) (w 0x32e60338748996f 0x1d0a65dc21f03d2 0x2e642fa4cbd80ce 0x1fcc0d3885c9733)) (q (w 0x3306033874c997f 0x12a2661c0670e9d 0x33162078a2113c2 0xa82663c5f90e51) (w 0xfc5c44cc9818a 0x26c46024b89843e 0x22bc1a249b1845a 0x332e1168348915f))))) (q (q (q (q (w 0x333615e8161068d 0x642667c2550545 0x334628481bf050e 0x2e4a669c0690c1d) (w 0x21e440c4b9387fa 0x74c1214cd59396 0x18042ff886a99af 0x336e2a28c0c99b3)) (q (w 0x2ab266ec1610ed1 0x17ec4824aad857e 0x1602482c32d096a 0x26c22b4cdf84de) (w 0x22ce0cc88b299c3 0x1f34671c0670e81 0x2466193891899cb 0x339e10f803f03e5))) (q (q (w 0x308a674c22d0f99 0x540d84ceb8ad6 0x640d741b1843e 0x16f42eb8564835f) (w 0x182c31f81b099db 0x33c64dc853c99df 0x25bc1818a750a81 0x4343014a759146)) (q (w 0x33d624385ca99e7 0x1e022a9c6350aa5 0x33c466346358202 0x1bcc2fa4cf78a8a) (w 0x32640a783008de7 0x33e61f784f2829f 0x8ec3a04cfb890e 0x2d765ae8cf899fb)))) (q (q (q (w 0x13bc67fc4cf1171 0x2d743c04d0189e6 0x5d467c4d038e82 0x19e40a383469a0b) (w 0x341e44c8723118e 0x95c49088a3029d 0x1d0467f8780829f 0x57424384ef09e6)) (q (w 0xd1c3b1815702c6 0x5746814cff999a 0x5843b1815702c6 0x16143db84169a07) (w 0x178c29b84969a13 0x130c0b888e88a6f 0x342e07d81010f02 0x2c961b384bf1649))) (q (q (w 0x342e0888d0b1059 0x34362d082e30b95 0x28ea687c0c10c05 0x13bc2788d1187ce) (w 0x13ba68ac4c31a27 0x7b41814d179476 0x16f44d6856483db 0x5ac48949ad8a36)) (q (w 0x346e211859a9a33 0x20d231fc63f0c15 0xd24489817519fa 0x40418088a30cf2) (w 0xc5c3f2883704ae 0x13044ab4cfd901e 0xad449d89309a3b 0x347e21b81449277)))))) (q (q (q (q (q (w 0x13bc278847f1171 0x348612b872288ff 0xb0c1a981770ec5 0xb844a84d23856a) (w 0x349e2fe8c789a4b 0x20d2694c22d158d 0x54c1504d2b845a 0x34b66958ac682a7)) (q (w 0x87c697c1e91065 0x34ce0d388309a63 0x2bf433c88931a62 0x1f943fd8d2b1a06) (w 0x34c6407883b0f9a 0x144c28b83850a59 0x250e4a1829c8a5b 0x34d6160819f0539))) (q (q (w 0x67c0f48ac5043d 0x34e60a682a29a6f 0x182c679c10919e5 0x34e419081a5033e) (w 0x199c52d82ff1762 0x20d269cc5f50c3a 0xfbc27884af139a 0x20cc033874102f2)) (q (w 0x1f3418188a30e2a 0x20ec3fd8d311a16 0x1ac69b89869a77 0x296c329883300d2) (w 0x1e9441788210bea 0x17dc68587cd0fca 0x1e040b883211072 0x1fec41d8d3b0646)))) (q (q (q (w 0xfbc67149879a62 0x255c26184f11a6f 0xc8c3c08171130e 0x20ec3e687fb1a76) (w 0x28ec65749879a62 0x343e05d8d0e9a77 0x1fec3e68d2f130d 0x29242fc8834930f)) (q (w 0xfc43d04d3d9202 0x19c3a08d3f99f2 0xc0c191878102e2 0x1e8269ecd0b1a7a) (w 0x33e46a0cbbd097e 0x130c5de4d4382f2 0x350c6714d4582e2 0x261c6978d3d12ae))) (q (q (w 0x1fec698883b0f9a 0x34c625f8a3a930f 0x270a69ec2e306a5 0x1e8427949c383d2) (w 0x133c26989df1a8f 0x13cc26987a09a93 0x346c2bb4d4b89e2 0x1c0427d8d1b8ae6)) (q (w 0x353630586130c72 0x64427d858d0ae5 0x13fc4a24d4f8d86 0xd9c39089c89aa3) (w 0x1ac6694d5386ca 0x35560f0821e99a7 0x1b0a13ac0a304e9 0x334a0cdc19b19a6))))) (q (q (q (q (w 0x22bc55287a51042 0x93412a883303d2 0x69c2ff87a5105e 0x1b0c69789428d87) (w 0x26b441a46c3834e 0x193c449888f0dce 0x17fc17b8d2b043e 0xc5c3c084d5034e)) (q (w 0x544182464f8d86 0x24042fa883303d2 0x193c467865f0cce 0x24c441885ff034e) (w 0x1f344c38839101e 0x17b2327c7fb0fca 0x5e458e465f89aa 0x22be68e8ce30d87))) (q (q (w 0x6424a1c5fd1069 0x32ba4d6c22919a6 0x199c1508d2f94a6 0x117c2754d578fca) (w 0x168c2df89df1ab3 0x255c68e8a170b0e 0x355c3878d5b8bea 0x1f9412b8d33106e)) (q (w 0x1d8a6abc8391286 0x355c6aec2c314a6 0x261c3e687e50ff6 0xa7a6abc64f1072) (w 0x1c146ad4d5f9a5e 0x1f926adc9210cce 0x348c4a18d5b1abe 0x193c41c89870fca)))) (q (q (q (w 0x69c6a74d239aae 0x78469a829d0c1e 0x30405d81e903ce 0x231c52d898d0cce) (w 0x22bc4a18a490bea 0x1e9441788211a16 0x1f3441b88390fca 0x79c6ae883883cf)) (q (w 0x1fec3278d571a46 0x34120f3c9870fca 0x2494666464f890e 0x1d043278763195e) (w 0x1e02457c7e500ce 0x249618b8b5b09aa 0x24943f28d33115d 0x250e3008834915f))) (q (q (w 0x24ec3b148af915e 0x22bc40787e5057a 0x19e467f48af901e 0x53e12b8d07029e) (w 0x5844638d2b1245 0x1e0468c8763195e 0x1f9412b814f062e 0x13540b588e8829f)) (q (w 0x4040888781105a 0x250c0a748e981f6 0x5ac67e8780829f 0x248e40789131a06) (w 0x87c66981e10321 0x186c0aa829b0176 0x26ec337867108f2 0x17cc1a0833b067e)))))))) (q (q (q (q (q (q (q (w 0xaf43b188e91246 0x20dc0a782bb056e 0x1e944178821115e 0x261c3e687e50ff6) (w 0x1b320a7c80f03ce 0x19c3a0817907de 0x261c3e681e7029e 0x79e0f482fe829f)) (q (w 0xc0c17f808f1669 0xcfe27c8cf68677 0x2a121a0cd2d0f99 0x17a2337cc01051a) (w 0x13e42bb46718522 0x17241cc8b1e915f 0xe642e545c98c7a 0x23a657f85a90a66))) (q (q (w 0x664491c5a917e5 0x261e1338ad49277 0x1fea371c6e30aa9 0x8b44ae46358c6a) (w 0x96c3808d1a9377 0x6fc02081a90c26 0x11e41a58541043e 0x1ca433c86d9131a)) (q (w 0x20dc27c88991492 0x7a43d2882f1042 0x2d6c2658a9e95ff 0x1e0457f859d1aa6) (w 0x257418a83170626 0x16cc2e9883109fe 0x2bfe4198835045a 0x150245bc51b116d)))) (q (q (q (w 0x2c7e27c8a490db2 0x2cd630986d50a59 0x3336166816b0ec5 0x13aa558c4c31561) (w 0x27bc2ef4cfd9476 0x33fe6698aa493df 0x300a683c3170f01 0x1eee2ff851b0f76)) (q (w 0xd24489816b1a0d 0x1bc416686830ec6 0x341e1168c051362 0x2c942d387a113ed) (w 0x130453f85e71a17 0x348e32a89f694ff 0x20ea696c7a109dd 0xd0640787fb0682))) (q (q (w 0x20cc0f48151141d 0xd0441a8ce90f9a 0x54640787fb1076 0x263c3c085430cbd) (w 0x20e42ff88311a0e 0x54440788350f9a 0x180457f43418ff6 0x1fec1a087cd106a)) (q (w 0x1f321a0c151101e 0xd04407865f9a56 0x11fe0ba847e8683 0x17cc41889c11a0d) (w 0x20d44ab84c10f9a 0x1fec40781510682 0x25b432e821e9383 0x19e433f889314ea))))) (q (q (q (q (w 0x285a449c1e90692 0x150c44989251a16 0x29fc3e688311066 0x255c4e088390982) (w 0x54440787fb106a 0x203c32f83410be6 0xd06681880e82a3 0x2d143d3415182a2)) (q (w 0x53c0a882d305ae 0x1e4232fc15106a6 0x1dea449c78d0b12 0x28341304925857e) (w 0x2706033801a84c3 0xa7a506c3fd0ae9 0x982507c0c51542 0xd2a130c183011e))) (q (q (w 0x24b43894a75846a 0x19d4199492d818a 0x19d629785ce8667 0x1d4253fc0670e95) (w 0x19c3984aa180ce 0x2fc65f8835095ff 0x25da674c4390b5d 0x1d6a4bbc8990cf2)) (q (w 0x1d7a441c99b1106 0x32924cdc99b139e 0x31450e49cf8016 0x341e033873c994b) (w 0x49a685c59d153d 0x362695c00d0016 0x2db2699c3dd06d6 0x353e13c800903ee)))) (q (q (q (w 0x1ce251bca370611 0xab26a9c74f057e 0xcb44364187830e 0x40c4214d578f16) (w 0x34ac1884d5b8f16 0xad42e74d2b939e 0x357e12587229abb 0x358628485050b75)) (q (w 0x20b641680c50fcd 0x1fa6b1cc670615 0x140934d6580ae 0x1346404d678006) (w 0xd1c4618d569ad3 0x34aa6b6c6831ad7 0x346594d2b9466 0x140964cb3800e))) (q (q (w 0x4443ef412d8006 0x35c6033800e9adf 0x21920c3c18b030d 0xe2459e499f933e) (w 0x17fc1168aac967b 0x230646085689ae7 0x26ea6bac05300fd 0x16bc2e549bb8c02)) (q (w 0xc601880f08b5f 0x3ca078c4f70a2d 0xc2a219c4330876 0xfc3074d7784d6) (w 0x2496492878e9af3 0x2c003800d0d81 0x35f626585ec9af7 0x2c003800d0d7d)))))) (q (q (q (q (q (w 0x213c41388a49aff 0x73c4684d818f6a 0x95c5d08b9a91a3 0x15fc05188de9743) (w 0x45430748df8afa 0x360e1e085ec822b 0x1a1a089c1130229 0x7a4539411587f2)) (q (w 0x1a1e125826f0fee 0x29ce1fe8b2116bd 0xe2a590c209139d 0x31e44324d85834e) (w 0x20226c3c85710c2 0x3626400880518f2 0x21826c5c19917e5 0x9126c6c80503d2))) (q (q (w 0x2fca6c7c1970332 0x1cba2d2c1990b4a 0xb4c6224d9180ce 0xd541a9823f0482) (w 0x2c00387a89b27 0x5b45a24d95801a 0x211c08888089b2f 0x366e4e783089b33)) (q (w 0x36760338a230e5d 0x4ca6cfc23f1afd 0x2bbc3c940df81be 0xb5c0cb81cb03ae) (w 0x20ec55c87908267 0x28ac5e94da18ee6 0x50421d80a89b47 0x8fc1a7413b8276)))) (q (q (q (w 0x315e3958c56869f 0x2a323acc9590eb1 0x5b432f4da595b2 0xb4c5198c6482db) (w 0x202c08888489b4f 0x1d0c088873a9b53 0xd426d5c15500ce 0xb4c6324dad8396)) (q (w 0x1f0c6d18c4498cb 0x21b451588689b47 0x224c44a87869b5f 0x202c0f488669b63) (w 0x267c19f886a9b67 0x21cc437885d10ca 0x1cae131872a867f 0x2bda6d7cdaf10d5))) (q (q (w 0x1e4c29983650732 0x2bde16d8a7104c6 0x2192099c13315e5 0x127c6b34db589f2) (w 0x6f45f94db7826a 0x18f452e857c837b 0x36b409b4db98b3a 0x36f628d88aa9b77)) (q (w 0x36fe1568dad14e1 0xa3413d4dc18496 0x26dc62685ac84f7 0x370e4db85ea989b) (w 0x17b41aa8db70311 0x289410682090f2a 0xc2c02684ff03ee 0x17aa026c26f1902))))) (q (q (q (q (w 0x319a626cc4d13c2 0xd4415782b10396 0x371611281909b6f 0x159a6e3c2110489) (w 0x363c57948c19182 0x372e5428c229b93 0x308a6e6c029026d 0x300a61cca711872)) (q (w 0x1d443a4874b0a8a 0x31a45e34dcf80ce 0x2fa26e8c86910c2 0x16245e14be98a8a) (w 0x216442f885b10ae 0x373e6e788849787 0x1e0a6e9ccd30cb5 0x2bda6eac6dd1116))) (q (q (w 0x151452741338266 0x37661d581869baf 0x1f404183970071 0x1b4c6de86be80fb) (w 0xf045e84ddb8d76 0x33460bf8cd097a3 0x5426cfc2411b3d 0x26c627416d82da)) (q (w 0x377e17289509bbb 0x300a461c6011185 0x13342f54c038bfa 0x14ae282852a9bc3) (w 0x154a0f7c18103dd 0x5a45ae45538a0e 0x1b8e28386e296bb 0x1e4a4d8c6011361)))) (q (q (q (w 0x1284186479385b6 0x30560958c148943 0x29ca5bfc4f916fd 0x17dc46044dd89ba) (w 0x16666b085989183 0x3782539c60115d5 0xe4c58345a38b46 0x2ab62ff8aac95d7)) (q (w 0x1a1a376c5f90dd9 0x374442c468789be 0x15143a44b0790d6 0x31a43354dd18aca) (w 0x37863b6886b106a 0x273a6f1cc031085 0x28cc6cd4de5841a 0xaae0ce82aa9b37))) (q (q (w 0x12aa6f3cd8f186d 0x8240fb4de99bb2 0x30661208c189bd7 0x31726f6c2d306a5) (w 0x15a42ca8593059e 0x31762dd85c10aca 0x2b7a6f7c06717d5 0x215c5e18d9d0262)) (q (w 0x22b453f86691b62 0x22ec6f785bb14fe 0x22642fa87050e2a 0x4c66618ce31982) (w 0x4c467184651b21 0x5e40bb81319986 0x1cea6c8c15702e2 0x1cba6d8c0671586))))))) (q (q (q (q (q (q (w 0x36c26f8c74f08ca 0x186c6ce80fb0202 0x5e40bb88c515fe 0x338c0ab8d9102e2) (w 0x8345ac4d9182f2 0x12926d8cbd9061a 0x26fc2758df387ae 0x13040908a17136e)) (q (w 0x338a6fac72b1b62 0x3ec462861b1b3a 0x55c3958db11bef 0x37e66c8817702f2) (w 0x2bfc6fdc101196d 0x231430d8ce31b3a 0x5e40bb8df91b3b 0x36726fcc15702e2))) (q (q (w 0x5c40bc8177009a 0x36466c881571bf2 0x372a6fcc4af14a1 0xc06a4dc99b92) (w 0x2fc40fb826d1b6e 0x55c6fb830d0616 0x364416d895302f2 0x254c0b881571b3a)) (q (w 0x2a442454bf182f2 0x2ff45154d9189e6 0x1ff425a877c9b3b 0x1e9c232889c9bef) (w 0x37f66518c61188a 0x292a60bcc171bb5 0x9b41834d9d9b3a 0x22ac5158668860f)))) (q (q (q (w 0x28ac55a87729bb7 0x37fc55a876e9bff 0x3ec44e8c4917d6 0x117c26d83070276) (w 0x280c27984f11522 0x186c1a982d3056a 0x36844244307918a 0x1dac0af87489b43)) (q (w 0xf7c0988da10dda 0x133c68f84ee9b43 0x36846ffc9df1a3f 0x83c1048cc3060e) (w 0xd5411082d7048a 0x1c146f088c50c36 0x2fc41a982b51132 0x1e9c05b8c86860f))) (q (q (w 0x36545e98ca3188a 0x1c9c3528307047e 0xd4c16982d706aa 0x57c3b2430797e2) (w 0x57c3984da18e86 0x2fc452283069c03 0x23061ef88c0860f 0xc7427987610eaa)) (q (w 0x117c608846508c2 0x2a62701ca2b1b3a 0x202c4248a99816e 0x381670187510ee6) (w 0x1d344038a991089 0x330c6718e050ede 0x8846f08dfd047e 0xd5415a82d705a6))))) (q (q (q (q (w 0x1b9c1838bf106a6 0x231430d88990e0a 0xb645f88352860f 0x5643c84307860e) (w 0x11940ac87809533 0x4c43778a991456 0x914104830d023e 0xd4c1aa82b505ae)) (q (w 0x4c6661830717e2 0x1e9a6fec1590f15 0x8fc6d18ca308ca 0xd4c1aa82b505a6) (w 0x4c46c98da39832 0x368c660413197e2 0x4c65f8813110de 0x22c627888b115c9))) (q (q (w 0x4c65f88a450261 0x13cc233831d1181 0x1d8c3d288210ff6 0x36745158e0308be) (w 0x1dcc6f7866a863b 0x8846f0831d1076 0x1b9c1a98355056a 0x4c466188990e0a)) (q (w 0x2a6436e431d97e2 0x368c18e47a58f22 0x56436e48c197e2 0xc744608d929b3b) (w 0x2c6402f431d97e2 0x122c21b83551b46 0x1e3426184ef1412 0x201c50180b71b3a)))) (q (q (q (w 0xc743b7883710de 0x231430d830717e2 0x28ec279405f8262 0x12f425f88b90263) (w 0x291402f430788fe 0x564700405f97e2 0x75c3c9431d8dde 0x2cec02f46ef832e)) (q (w 0x24bc278405f97e2 0x370c2774793922a 0x13342d681bc9183 0x32341aa48c19182) (w 0x2cec5f8805f1bda 0x2fc4503405f97e2 0x32041048c64925f 0xd7c3214a0784de))) (q (q (w 0x336c29f81b10762 0x6c62a281e913ba 0x2292321cda700bd 0x164c293852507c2) (w 0x19ac62e86ed0b2a 0x2014608873b1006 0x202c3ff87f90f36 0x1b9c3fd875d1012)) (q (w 0x6c2335c8990e0a 0x149c28d85250b26 0x22ac44e8d610cd2 0x1b6444c87050dce) (w 0x149639484791492 0x13cc3b983df0dd9 0x149e292845f08ca 0x21742a2865d19b5)))))) (q (q (q (q (q (w 0x7a45cc852710e6 0x292436c88990dce 0x215c2328dbc8a4f 0x149e29388650ed6) (w 0x20c441985451805 0x1b9c293883b1072 0x140c36245279132 0x151466d88d711aa)) (q (w 0x29fc14a85268cbb 0x190c0fd823f0cd6 0xad416c8a070442 0x24bc5f8835506a6) (w 0x3460b405f80be 0x363d380070016 0x243c22f889d1985 0x161c15a800d047e))) (q (q (w 0x37b44978355037a 0x2fc402f835305b2 0x1e1c083883e801b 0x149e26084f080bf) (w 0x2d42321c26d0315 0x376c62040018002 0x404511466b9156 0x217c1918bc28d8b)) (q (w 0x1db45e58a22914b 0xe1c2de48ab906a 0x2356006801a870f 0xde279803701f1) (w 0x273207cc66b1b5d 0x1a32335ca391bf2 0x2b1446e43e387c6 0x24be6fe876c91af)))) (q (q (q (w 0x22643738dcf1985 0x281e110801b02f2 0xd4a522cd9f14fd 0xa941854ac5940e) (w 0xf644fd845b17ae 0x3e422f84f309de 0x2c6615a88d5140e 0x2b1458c8d931985)) (q (w 0xa140f74a07940e 0x177c2de81bf008a 0x223c289853b0a7a 0x1bac443896f126a) (w 0x16242b286e70dd2 0x1f5428d854509f2 0x1f6c3ee87d30fb2 0xda20f7c7d70fa2))) (q (q (w 0x13bc26784c315da 0x7ba374ca0109e6 0x7be17a8221140e 0x16f23e8c51b1109) (w 0x1b9c3e8856517d2 0xd823e8c8990e0a 0xf8453d8513003a 0x13e423484670ad2)) (q (w 0x217c3b986690ea2 0x1f44438885510ce 0x1c9c36588990dce 0x1d1c5f58c7886c3) (w 0x1c1453f8361045e 0x10fc0bc889901f2 0x5e46614361856a 0x7bc46a835106c2))))) (q (q (q (q (w 0x7be00d81ef06aa 0x1d1a1b0c26f18ad 0x7ba3e8c859045e 0x146c65a41ef86c2) (w 0x1f4e6bf8c610b7a 0xb643eacac506a1 0x72c61c41ef83de 0x22943c347db9846)) (q (w 0x1a541b848a59002 0x281e24683a48d2b 0x224a374c1710dd1 0x13cc0b8866b0646) (w 0x218c403856307be 0x1c54373858917d2 0x1c142de80f908be 0x2b46ce4ac59132))) (q (q (w 0x1ba41b5889308b6 0x1dcc40584f914f6 0x16f4562887110ce 0x22ec16c88d50a36) (w 0x1b2c44c87050bea 0x7bc07c845f0e4e 0x2292449c7d5056a 0x117c44c87150dd2)) (q (w 0x152c25c8a4e914b 0x9443748aa70f16 0x2c1c40285bd08ce 0x21b463488610eda) (w 0x224c43487b5104e 0x117c3e981fb114a 0x292407c8705131a 0xad40f788d51132)))) (q (q (q (w 0x1f5416b82d905a6 0x37da19fc1ef067e 0x177c2f1858718f6 0x151424c8c028973) (w 0x2b43d287728933 0xd4c158817702e2 0x22ec329821f033a 0xd5c0bc87508dd3)) (q (w 0x36cc3748221045e 0x5e465c46e99016 0x17d4374849906a6 0x7bc00d88990dce) (w 0x197419086968933 0x15ac110801b03d2 0x26e438a83510f5a 0x331c2fa889912da))) (q (q (w 0x126442f880110ae 0x20fa24cc33f03de 0x222425a85df18fe 0x7a434b46e98646) (w 0xd4c0b8878a8d2f 0x88400d86970646 0x20142fa886110da 0x12660f7849906a2)) (q (w 0x15a422f83df09e5 0x2264373851b1b7a 0x119c0c781b08d2f 0x1da4292865d08d2) (w 0x212c42f880110ae 0x1c5436c86970f5a 0x226452486530dce 0x7bc14a801b0bea)))))))))) (q (q (q (q (q (w 0xb6415a833f0ad6 0x63e24c834d0442 0x1b241fa8b4d08ad 0x16f42c38c7b0ffa) (w 0x1b9c37588ff111e 0xad446e8c0308be 0x17720d8c5450a36 0xf8a25bc593096e)) (q (w 0xe8424b43e187c2 0x31ec34787fd0206 0x17042c385d908d2 0x1bac47f888f0b7a) (w 0x184c1f085630dce 0x1ffc2a2832f0322 0x6c411c879b0ff2 0x1cec3be84b70972))) (q (q (w 0x146c15a817902e2 0x7ec16c875d0a8a 0xd5416b82d317aa 0x63c19f84ff11aa) (w 0x6420d8c1ef0932 0x5e439d823907c2 0x164c2ca845f09e6 0x158c2de85c107be)) (q (w 0x1c6c4b6888f0aca 0x2f540fd81b10e3a 0x7bc3ff87f90f36 0x126416b82d3056a) (w 0x1cc20d8c5450a36 0x5e40b8832300e6 0xd5422f8a390cd6 0x36f44b687150aca)))) (q (q (q (w 0x15140d88cc71132 0x146c0c78499056a 0xc8c25a80de8363 0x5c43c481111baa) (w 0x31ec1aa884102ae 0x189c38285bd0b0e 0x17d444c8dbd1176 0x23540d888030ed6)) (q (w 0xad419f81ef09fe 0x146c0c7849905b2 0x6c655087dc81bf 0x63c06f835502f2) (w 0x1e1c0b8835481bf 0x151444c87150dd2 0x37c42f880110ae 0xcfc0f784ff11aa))) (q (q (w 0x2e1442140df831e 0xc8c4e18b6f0496 0x1874430886d0fae 0x27043a5418f8bea) (w 0x35fc0c7878b1b2e 0xb4c16b80df100a 0x7bc27f88d50932 0x31fc63540df867e)) (q (w 0x1e3c19188890bbe 0x8e60b88352831f 0x267c66d850d1731 0xd5411085650036) (w 0x26e438a818f02e2 0x2354663889912da 0x21ac43285451012 0xcfc06f885d10e6))))) (q (q (q (w 0x1f6a06fc1ef09fe 0x103c252418f9b1e 0xb4e080830083df 0x5643c642d98646) (w 0x3214626433f8ede 0x155c6f28309054a 0x2f64646819506a2 0xf863958db116b2)) (q (w 0xf8e41f8de3108d 0x13406f83e111a9 0x5e40c743e181be 0x37b4460418f869a) (w 0x63e1f080df031e 0x11a622a83d909d5 0x26dc2d6842f099a 0x139459689148933))) (w 0x12de24c8a170bd6 0x6c00680df186e 0x63e0c78355031e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,74961296891865898507026479),(7,657604719695413264),(13,770094),(17,7674741838960152158348),(18,6899911046515666509959),(24,55616823422429918951276689),(25,954875282531164297),(27,534845713757813220527819587718),(38,1139544309341053111),(47,981870487519322139),(54,19948973277228446670471174),(62,53198934889711963091337350),(85,121508115734677),(88,1139547609419415733),(107,117659959230615),(108,12618090910408166268998),(111,9298276011972355948638),(120,1612413468081176614),(124,623996742129448424512479232056),(137,122407096840672632358789126),(138,156546505898354161178027518096747805097990),(146,102265051635847),(148,60755865077534504210538554),(149,12885680192),(150,119859250946183),(152,114362900807833),(153,9298280542510689771703),(155,11275657350),(157,54407565547911714012545164),(167,117660227911766),(168,117660630597718),(169,1396168115045720102),(182,963872585375948886),(190,80273610948643),(195,828762946549137542),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,9150675037784915312734),(200,14905419600110310195234),(201,99515601338502),(205,34458149440700618375446546),(212,2089335797133173826439968242941962),(214,10846928735012546469894),(215,10847144907794660253719),(216,16912613500),(218,3023159),(219,16309092398),(220,134704738697416),(222,16980541617),(224,7302553858654636807934968194465862),(237,136905573990569),(243,11585037196439035723823),(246,11585037196439035527179),(247,1094495670428688586),(248,10994736874783114616842),(249,10994736881380184383498),(251,11544125578),(252,584369360622481359912893022346),(277,9664208945),(284,12953518237),(286,2271877479334687806636249575604240),(291,12886352016),(292,995415928333795526),(302,11289668611578937106450),(303,11289920813158069854226),(304,282270278373146871828672757766),(314,950361788171845811),(315,1089973376620331187),(316,1089971177462849682),(317,1103514962096447634),(341,828762948696719399),(348,1950089428668399638),(360,2028399433919380983149711151349784),(361,1414163272303001629),(364,1414199006430904349),(375,1116998273120780461),(382,7505387856700126030729720984199195),(387,120407261913233),(398,85772108693537),(409,2515266397298923014271456770277404),(413,52174511276858908223245567086349860904),(415,1089956881932107809),(416,117660629778465),(423,869295894763405457),(432,1135043461848195255),(440,1468220762355195910),(441,1468229558448218118),(451,2329674612335321987952040174553594976192864104722763104290),(453,13208386729564038815782),(466,1486237360156401674),(479,136903627743435),(483,986403230916870298),(485,112710680551572),(488,76472675432724834878128272),(490,972895731106586827),(496,9150454358104639275102),(497,13577920650811833794608),(504,13758603409),(516,968389932053233811),(537,8154420235271450837128),(550,977399330801057994),(564,120960776331474),(566,136903762043084),(567,968386083359498375),(571,1121529362753708233),(572,3481903),(575,14765203601),(576,136903761952921),(580,9298280542513307295960),(583,1094495120471548105),(588,9335169528711037509812),(592,995407130629849244),(603,9335169527059957842081),(605,247616118703174372530829410332),(619,139103053611165),(622,856757874586225719177231654945),(637,194620672491619),(638,136355885244595),(639,227),(640,16443531443),(659,139102919458976),(660,7627077366491404415415201427030088),(661,297137347494716228791800496162),(662,891425031574052344718489354278),(667,517286689427102108695301729244003095109658),(681,277331515939561726010775109666),(682,13429788193594314162220),(700,1378133375638200343),(715,13724918087124272185396),(716,511805950012342414503419243233543486767170),(717,13724936103172250435636),(721,16980533461),(722,16980533429),(727,623997043402050974995499638963),(740,1139547611231355057),(762,28992077918),(769,14351864145614343323654),(770,1697955469567909910),(771,14499438098204019736582),(772,14647012050793696149510),(773,14315123789751604543522),(774,2312442300355490579888528234397714),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,20771479611374824904953459660200058906),(779,20106865613482366968483541731550371862),(780,7084382990303103352984),(781,3514655),(782,3547451),(783,136905573990600),(784,9150454355355390812312),(785,3514641),(786,3514649),(788,3383583),(791,1121530462063755417),(792,4722789871266356789270),(793,14499591230488700059682),(794,963872585308356635),(795,14794739135668052885538),(796,3187043),(797,3187015),(798,1139547611231617208),(799,10884029392041627942946),(801,842273747645841542),(802,3186987),(803,2150183021712667094620374800023562),(805,14765719755),(806,14832853192),(807,16711360657),(808,1396217593001721878),(809,3547439),(810,139104932790485),(811,282280554095039643588122443794),(815,963872585577275478),(816,824256599552082054),(819,3547447),(820,1135043453861634153),(822,8154447287659701862598),(823,9298280542510085726375),(824,139104060121269),(825,14020088512500852293692),(826,1121515067961442473),(827,80273610948675),(830,299615645461891771489036132384),(832,10589007594799472443424),(833,3547457),(834,14647165200672710262850),(835,4929100957977402257311998371430447),(836,3285347),(837,3285353),(838,14942313105852063088706),(839,15052993570294320398402),(840,80273610948709),(842,1837515931799576582),(846,12433555911827564068930),(848,8117553800062038573258),(850,3449175),(852,3514711),(853,10551947485560401297437),(854,2842945),(855,1135041812513890484),(857,264948790558054204299589271594),(858,3514715),(860,1121523864993988761),(861,80273610948710),(862,1089951383434608754),(863,80273610948720),(864,702641815480746012),(865,14765531281),(866,10551929455767185498137),(867,14564384972),(868,1558314196654506013),(869,3449191),(870,139104932724896),(873,1116972981198831736),(875,3023211),(876,3416427),(878,10551960980964577091606),(881,307042983687456028022492430370),(882,80273610948714),(886,4612194984015461744688),(887,76171514204247570341306537),(889,4722789854223926640666),(890,35063091988392191935791142),(891,3449203),(897,15906513073),(900,63145348290971402350547985950191345693),(901,14765654049),(904,11806479192865622130736),(905,1288077325875019802),(907,1950089428668301334),(908,576508583206928409),(912,133605831188693),(913,4722789854223926706202),(914,96718234826095207838384153),(915,28186771550),(916,28455207006),(918,4192710258614144095408718211193115768867061794),(922,576509136654090295),(923,16711885009),(939,684627416971264024),(940,8117553796211801292946),(955,122408203798455938494070850),(969,76473708765673526717218976),(970,14161469587),(972,819735405792378934),(974,837749804301860922),(976,16711885004),(977,104575551798932480008347677),(979,963869287847886934),(980,981864992377716826),(981,911182206373958753625257640016),(983,118761685434503),(985,16376553682),(987,133605831123122),(989,7627097171416228316220263823319101),(991,309521584107542002496432750657),(993,1135006073687965820),(994,2150183023526277184971203076702218),(995,118210788794518),(1000,79171682705455),(1046,981902378725490711),(1082,1094495120471548102),(1083,120960977551387),(1084,105562780868657),(1085,196819561537603),(1086,196819561537571),(1087,14832836817),(1088,118761685925959),(1089,1116992773347090489),(1090,9664512047),(1091,3383655),(1093,1288079525166710806),(1094,12550815771),(1095,3449209),(1096,316949224232551299505336025136),(1098,13872496542763753201752),(1099,119859250511899),(1100,27717009502),(1101,38690090808156164995727385),(1102,4722911482202540408888),(1103,316949223900487379383126261798),(1104,36574286196931022469922886),(1105,3383611),(1107,3481959),(1108,38689869460746878073749542),(1109,86446092146664836478926880),(1110,4464634545523806421080),(1111,13651108587333000773682),(1112,73148129640485127041220768),(1113,1116998273120706712),(1114,3383667),(1115,38690090848697360352673840),(1116,14228791441),(1117,3547423),(1118,11142297321521979711530),(1119,12550619179),(1121,11806425149669892284448),(1122,28723642462),(1123,4722789852024635015190),(1124,702623118883528763),(1125,11806479223652350337056),(1126,1094477525801844870),(1127,11437526296992653131814),(1128,1368201),(1129,9298276039463032791218),(1131,3914901232100740197498375316897848),(1132,109962371203209),(1133,118211594076295),(1134,309521583996834513706558095408),(1135,9003105606937009922230),(1136,139104596893867),(1137,316932297315501115712523730970),(1138,995401079087382592),(1139,8154447287659701862601),(1140,9335173998771600531624),(1141,30226244908203468663570448),(1142,1139547611231568050),(1143,869297544836251801),(1144,114362699481241),(1145,963850593868234838),(1146,102816753819802),(1147,3449143),(1148,3121473),(1149,13318846477486608433158),(1150,7084252354570109820987),(1152,3416379),(1153,2580767),(1154,4612208486017445404701),(1155,1134987379708313724),(1156,864771402066083904),(1157,986403780672577675),(1158,14832853201),(1159,16980312224),(1160,14765629600),(1161,16979853465),(1162,16980353224),(1163,1139531664957218976),(1164,123617277192009961460531234),(1165,139102919434394),(1166,138552827412575),(1167,100617260548230),(1168,3383607),(1169,139104932503724),(1170,9150404801458388541468),(1171,199018786103370),(1172,1292563883072208918),(1173,28413003779752411122581526),(1174,3209985700644520198170),(1175,85772108431393),(1176,9150548936445525671993),(1177,139103053766856),(1178,3416445),(1179,9187573042176412975271),(1180,14315123807345938333762),(1181,16980582581),(1182,869297544769192109),(1183,986407080079573139),(1184,824241204979908742),(1185,117656401920065),(1186,1139547611231699122),(1187,3416411),(1188,2842967),(1189,1139547611231748312),(1190,136352327802993),(1191,119860391837834),(1192,12953518233),(1193,12953510041),(1194,14362075182),(1195,14631485535),(1196,120960977617035),(1197,1134992872366907451),(1198,4722789856972772868128),(1199,4612109392529710120989),(1200,837755299443515453),(1201,117269494144196338226946082),(1202,1134992875118403645),(1203,136354072559711),(1204,13208413754460270542886),(1205,136353804124255),(1206,3481969),(1207,3383659),(1208,309521584070648513799190675530),(1209,94905289007684416478355482),(1210,1116994424628682904),(1211,38689094508318756245340177),(1212,12416630951),(1213,14228734150),(1214,981884780365078567),(1215,13688060625574446301264),(1216,12550750259),(1217,316950433453554850310979813432),(1218,316932297315501116812438011930),(1219,1139544311555612853),(1220,2028404384168011861222355525255174),(1221,2170465435547780508135207559380998),(1222,3416435),(1223,38689094508320405579890717),(1224,1116998267818156087),(1225,1630414672786972770),(1226,828762947891413043),(1227,316950433269073898775002185776),(1228,13651153631026661179442),(1229,1116998270905163831),(1230,12215189671),(1231,136351925076011),(1232,13960265803),(1233,13208332681418425950255),(1234,309519165923766777377276010522),(1235,96718788480624496352821280),(1236,113643491664804369251631160),(1237,316946806048744554688024018976),(1238,2292159893169690539688289613660178),(1239,7932933210546044584071),(1240,299615645646426766220542205984),(1241,16980344949),(1242,1139531116342493384),(1243,1117027414004408500),(1244,3481963),(1245,4169387534761486311456),(1246,16980476021),(1247,1103514963975757970),(1249,38689574254271261716135983),(1250,9335169527057608974507),(1251,14698610848),(1252,1139547609688015048),(1253,79169199677487),(1254,14020088508102268911676),(1255,98967590625448),(1256,118211594518678),(1257,139102986608851),(1258,14430052502),(1259,118761685926097),(1260,8154433776310325674119),(1261,1094495120404332698),(1262,13577366650333239574576),(1263,1736913),(1264,995413729243398294),(1265,968390482077515978),(1266,114362766647431),(1267,121510733488328),(1268,7084387452663326171179),(1269,9298280542513307254996),(1270,972895731106144403),(1271,940909693458729988911014944828),(1272,105560834596928),(1273,120410483564742),(1274,990912328974876875),(1275,14765719764),(1276,8356969316130658788217708012601392),(1277,118761685926048),(1278,9150454355355659141272),(1279,1094477526070509718),(1280,14497194144),(1281,1117010369090683032),(1282,139104597221548),(1283,1486308278656393226),(1284,14765596832),(1285,990912329109119178),(1286,13651113095329869389874),(1287,11437823583498474553399),(1288,1121530462131003561),(1289,1094495120471548054),(1290,1094498968963555482),(1291,16980541659),(1292,118211594494102),(1293,100065222246447),(1294,12214992950),(1295,995408229403074696),(1296,120410617782426),(1297,1288077324331466777),(1298,1094498968359362743),(1299,2842911),(1300,120960037953681),(1301,4612231017210527285304),(1302,4722789871818260496410),(1303,136903627784342),(1304,11806479192865420607517),(1305,98968060395688),(1306,13356005721448725102666),(1307,12550815916),(1308,4612194984016132948048),(1309,14564294809),(1310,900821639964467334),(1311,1099011914909311159),(1312,576512431497625622),(1313,869295894494970001),(1314,869293696008192047),(1315,11879637126),(1316,27918336094),(1317,4612231017210527318076),(1318,12550840498),(1320,14765719633),(1321,16980123801),(1322,136905573966024),(1323,118761215697041),(1324,14832697501),(1325,4722789853673566847002),(1326,119861331779735),(1327,118761685926023),(1328,118761216082077),(1329,1950088878576943126),(1330,118211594469465),(1331,109413756493959),(1332,1121523865061089449),(1333,136905573982408),(1334,136903963369680),(1335,9298276040561604878514),(1336,101167352135848),(1337,4237577169922119083631047376055497164277121058),(1338,96718788228417968478093329),(1339,153825742750172195952898288667683769876514),(1340,15906570445),(1341,13208413754460270772294),(1342,1396163716999209010),(1343,9664593967),(1344,869297544366391441),(1345,15638003879),(1346,9298280542510085734567),(1347,1121496924475826311),(1348,1558296054712582203),(1349,139104933011692),(1350,9298276039463033012434),(1351,12953321529),(1352,14295892128),(1353,139104597409992),(1354,96718788228419618550841369),(1355,101167352135815),(1356,1134992876326101017),(1357,96718788228419618752167965),(1358,14630510638),(1359,9003105606939157643476),(1360,138548129792047),(1361,3039579),(1362,122105197422654854925770786),(1364,8043622687135694553234),(1365,116011027546259),(1366,4464535439940503601184),(1367,13960298567),(1368,120410483171473),(1369,4929066279031579845472555744329754),(1370,1288077323928805393),(1371,145657470096019569166547312004427082432546),(1372,1288079527045734425),(1373,819754099772031030),(1374,120409073991837),(1375,120960976576587),(1376,828762948696940713),(1377,133603213631642),(1379,4612109392530448449568),(1380,1121523865061171383),(1381,15385161086953331720284),(1382,114852675792886373922201692),(1383,8929206035155875692742),(1384,1139544311555875029),(1385,972895730301067417),(1386,1139544311555596466),(1387,16980476104),(1388,133605831155925),(1389,1630361895557636173),(1390,12953518113),(1391,114852565094406983399596124),(1392,968390481809039495),(1393,15200693613226860347424),(1394,8929215044004330766538),(1395,96718677800186443045756969),(1396,14161502355),(1397,1135044011537080521),(1399,1094477526137757862),(1400,76472675234545006568734776),(1401,136902151168176),(1402,8929061901822569136274),(1403,76171514204247570609791144),(1404,1121523865061171353),(1405,96718788498638895130804256),(1406,11806479192865622065184),(1407,85771571027996),(1408,139104932823221),(1409,1089973926376145066),(1410,981904030141407378),(1411,13651725658006848667698),(1412,4722888963654916227154),(1413,842273746773524627),(1414,1121529912375042229),(1415,120960977551507),(1416,9298280542512233480392),(1417,1094498968963268755),(1418,10551960978765352484889),(1419,130306826453197),(1421,1121529911972421813),(1422,14765260945),(1423,38689869460746878073782314),(1424,98967926169768),(1425,1139544860908953803),(1426,133055605555405),(1427,1089992070801309901),(1428,106114214731921),(1429,1121523865061097589),(1430,1089990971088363721),(1431,123616834470152191827386402),(1432,13208413748962376736809),(1433,930969599633468175430514532391),(1434,487304290122605574901487157182466651111458),(1435,1612398074985767010),(1436,106115221397649),(1437,136902151168160),(1438,2434178864865653283477311055216692),(1439,121510599155912),(1440,106115020095641),(1441,869297543158374545),(1442,106114483224721),(1443,1094493471136735379),(1444,1121529913046376658),(1445,1121529913046393045),(1447,121510196502728),(1449,1666430276136091730),(1450,133603213394067),(1451,1089990971155439762),(1452,1139547061408399532),(1453,139104933011676),(1454,10537345169),(1455,12618090910408166268950),(1456,4612109392530448465962),(1457,111225898316026437949849648),(1458,139102986313901),(1459,1094493471136882835),(1460,1094477524124123270),(1461,601707171482019217629267410998),(1462,12550750355),(1463,94905289007702009469853725),(1464,869296444452053046),(1465,118211460284551),(1466,1139531116342476954),(1467,1103514961828012178),(1468,12212194965348715659298),(1469,139102986576077),(1470,8620303888645783627377463232553007),(1471,2535600816706752625042970483589167),(1472,316932297130984129881297854486),(1473,8966135548799832473746),(1474,1094498968963571890),(1475,1094498968963571893),(1476,3367548648892260790728930442054176270729756678),(1477,73450582456316567458594962),(1478,118211795402887),(1479,8929061901821495361670),(1480,13651113095330943262802),(1481,111829918476942290041921591),(1482,11031603344631304355874),(1483,1878064824006098994),(1484,4722789847626051567654),(1485,11437499272096421175334),(1486,29922832695026112912244742),(1487,128107534688406),(1488,6369444173129812637842476311650351),(1489,9187451444437859106966),(1490,13577744960948678787120),(1491,599229175598864247485581377675),(1492,15906472113),(1493,1139544859835113656),(1494,1089992620221554834),(1495,7895891077217273782329),(1496,11585118260682304167978),(1497,14832771229),(1498,121510531694749),(1499,1860017436120891414),(1500,139102986543277),(1501,139104932798624),(1502,16711909536),(1503,128107467563142),(1504,71333264977856660927250571),(1506,119311374540934),(1507,13651113095330943262770),(1508,1540279456911474743),(1509,102265051283483),(1510,138547123159105),(1511,13577366650333306880080),(1512,14832722075),(1513,1089970077414260850),(1515,133055739748507),(1516,1139547061408858292),(1517,864790096045736000),(1518,995415378779332754),(1519,139104596877450),(1520,15906472107),(1521,102816753819818),(1522,616567892008974101967443230872),(1523,8929066406522781909138),(1525,9298248963432396005392),(1526,9298140916629864972444),(1527,819718361281486902),(1529,16980541612),(1530,1135028616763613340),(1531,1135026966354985116),(1532,1121502421899878560),(1533,14765260889),(1534,10738180185),(1535,7969961829223346929810),(1536,136905573728423),(1537,13577348635934797389872),(1538,111225640025577860217970735),(1539,136902151110825),(1540,990912328639144093),(1541,9187460452737296728210),(1542,13355929156955920621615),(1543,1121502422369714342),(1545,9150548930945954291766),(1546,7018260950393856756761524911431709),(1548,869295344739156113),(1549,134704335896755),(1550,7969930294126457864256),(1551,1103483076057931942),(1552,16309174450),(1553,8929061902373466046630),(1554,16711688345),(1555,1121514518809747640),(1556,918845935957803149),(1557,7121262966551994310710),(1558,120407261946010),(1559,120960843440288),(1560,118211460300960),(1561,121510733488343),(1562,9298276039463032750258),(1564,8929061902373466046632),(1565,1094498966211616915),(1566,896344757853309730557782392874),(1567,14462490573459618586630),(1568,1117025756146180201),(1569,136347026014313),(1570,1116991675178483832),(1571,9298122849998177460310),(1572,9298249001915302977622),(1573,1094498968359288949),(1575,102816283811987),(1576,16980476123),(1577,968375087236792473),(1578,76171477315281164759933111),(1580,13651113095330339184727),(1581,12953518225),(1583,1000293334364073782189368819741),(1585,117657945169943),(1587,842273747646120104),(1590,136903963312332),(1591,1121517268192854219),(1592,9150404784419448447030),(1593,136903225057464),(1594,12618090910408166268953),(1595,76171514217785309808754888),(1596,113643749955257346237980728),(1597,1099011914909573335),(1598,1094495120471548039),(1600,133603213631658),(1601,1094477526137757831),(1602,9335169527059689398427),(1603,103367622207080622914215958),(1604,114362766925959),(1605,1121515614361501830),(1607,2028374673607142817089751238328326),(1608,120410617364555),(1609,968375087236694151),(1610,9298280542513306992820),(1611,106115221553305),(1612,11437499272096421175318),(1613,1094495120404078731),(1614,117657945497624),(1615,121506236194840),(1616,119856968753176),(1617,810742502202212376),(1618,100065222516759),(1619,119857236893723),(1620,837769589873303595),(1621,837755298705260571),(1622,963872585039691799),(1623,117659959230487),(1624,684577383084515351),(1625,810742502202146832),(1627,102264245534767),(1628,9664544815),(1629,11142481971305725157414),(1630,119856431841327),(1631,1116992771199459367),(1632,133050571571247),(1633,136349106503727),(1634,1094495120403939478),(1635,233104854622302),(1636,1396163716999208998),(1637,96718788444595699669393440),(1638,64683471908106063044943929),(1639,11437247068317056942099),(1640,1819518574713471015),(1641,1823994136123162642),(1642,105562780344367),(1643,105565532856492),(1644,16644055105),(1645,109412398870107956040917039),(1646,83569729347617),(1647,1099011913835569335),(1648,972895731106341011),(1649,117657408553007),(1650,14362476630),(1651,747805852612901954708832616486),(1652,9298262516566905512115),(1653,6863017558368784269427),(1654,62481180045575623294736281731837919280),(1655,411078048925814595148352666896638757109794),(1656,1914089222441812010),(1657,14351864159359312551942),(1658,136905573728409),(1659,4612194984015730294826),(1660,14496825489),(1661,136899936329873),(1662,120960239370393),(1663,247607957531410640065261748242),(1664,118757994504337),(1665,117653516066849),(1666,14496768145),(1667,105562780467247),(1668,8966135553199758000274),(1669,76473745663672971553325268),(1670,1121529912375124149),(1671,14351864157160289263626),(1672,14564335769),(1673,14765260953),(1674,120407261946009),(1675,120959970574489),(1676,16979828889),(1677,921139219441970303187357696050),(1678,139103053725791),(1679,117108727062668),(1680,38689869402176441069002778),(1681,139104932823256),(1682,12953493657),(1683,13872496542763753201720),(1684,37783101250491923128770592),(1685,8043622688235273388188),(1686,136903963279520),(1687,1139528366422409239),(1688,121510733488281),(1689,103370832332375810365915223),(1690,11437526291494759424041),(1691,117661770629167),(1692,174245343079428345645767602044337928880162),(1693,977398780575268887),(1694,136902151151776),(1695,136899936362641),(1696,136903896277152),(1697,136903896080529),(1698,136903896080541),(1699,136903157973152),(1700,136904030027933),(1701,136903157612701),(1702,4125806661722910743014263376384913609589063714),(1703,8929066404873380454572),(1704,139104933011634),(1705,9150404794861318774800),(1706,11142099159290017587238),(1707,1134992875521056829),(1708,14765654105),(1709,119857237327899),(1710,136904768684089),(1711,6604510890821396422682),(1713,842273747176325274),(1714,7674624745370176069768),(1715,119857237680263),(1716,1094477526070419595),(1717,792357793225239745061015904288),(1718,1072132242103735687188217978912),(1719,837769592356388891),(1720,657604719695413295),(1721,36574175430877293685628960),(1722,7674566196924947456136),(1723,133603213615258),(1724,14942159960921925107718),(1725,810742502202245148),(1726,139104060399773),(1727,98967590600816),(1728,33853022344527157685223464),(1729,139104060285131),(1730,108203104088588605979025455),(1731,13873068506513700372536),(1732,113648177466575609580175416),(1733,16980541621),(1734,102262097961003),(1735,12148154512),(1736,9150548945242827260056),(1738,981883686357368922),(1739,106114483200145),(1740,1117012566838542363),(1741,102816418201768),(1742,10551960980964375732246),(1743,869293696008462448),(1744,981868291314892833),(1746,9298276039463033053394),(1748,1135026965348057115),(1749,708167595791243879978815979542),(1750,106115221495975),(1753,1135009369000632363),(1754,1116958686003912803),(1755,7121285486749557293206),(1756,76473745663672971553079447),(1757,106115221479558),(1758,38690090848697360352739384),(1759,106115221610674),(1760,106115221610547),(1761,9335169527060293689524),(1762,1000289707586574404256400736290),(1763,130304007536784),(1764,623997044361196097885720469648),(1765,76171514204243722117767348),(1766,13356040359),(1768,911167394966475503928498061328),(1769,1382641372640854034),(1770,86446239585475346231984150),(1771,38690238436166247341867100),(1772,8080588236176491692166),(1774,12550594707),(1775,12953395353),(1776,7626810007715157915155291628765240),(1778,130304208887976),(1779,106115154485392),(1780,66499000581471836478521478),(1781,11879669898),(1782,106115154485408),(1784,9150269686874108518416),(1785,120960977617105),(1786,76473708765677375947497655),(1789,837748698682466331),(1791,114909703807116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11542a1837515ad 0x22b44b6845f1806 0x1ca45228cc3110a 0x6f42c384ff130e) (w 0x341a88221031e 0x29c225cc01b01be 0x15ec25c450d9582 0xd440de81790a1a)) (q (w 0x245225cc0df031e 0x15fc2f582a513aa 0x3ec5ba8ca68a1b 0xa942bd830513aa) (w 0x1cfc6e945258496 0x60c045828104be 0x3754379830500ce 0x7a42928b85194e))) (q (q (w 0x18744478d891b0e 0x23142fa87270c36 0xad427f856b052a 0x1541e945258b0e) (w 0x24544a083db0aae 0x236c22e89d113be 0x9c42bd8a3313aa 0x14942864055854a)) (q (w 0x13fc25c817102f2 0x63c1f0801b001a 0x13c21e9c15701be 0x243c4ef8471122a) (w 0x6c00684ff15a2 0x3606f83d3031e 0x8fc65181591af5 0x1c0c2f640df863a)))) (q (q (q (w 0x63e26a84f106aa 0x19f21e9c0cf127d 0x73c09b43db859a 0x9bc33089fe839f) (w 0x12e61ef8aae87c3 0x149613680cf123d 0x2e9a2abc6611615 0x7d46b145938756)) (q (w 0x2f842f741f5861a 0x1706136830a8b5b 0xc34185826d0311 0x164e00485928bb3) (w 0x2022f7c56b171d 0x12a20e7ca47039e 0x4c6bc46278996 0x132c3c7465d8322))) (q (q (w 0x19ae1388b128cc3 0x155a34bc31304bd 0xff4457455784da 0x206c45488168dd3) (w 0xb2c53a4703902a 0x9c43ca85848e3b 0x164e2c985d88e57 0x195a2ecc795171d)) (q (w 0x27c61d47a583fa 0x129e1d384a68fa7 0x452155c2b50555 0x277c4f241158802) (w 0x161415987b70946 0x17cc4c247d589fe 0x1f7627081508fb7 0x25ea444c1251a8a))))) (q (q (q (q (w 0x1f543db84a3004e 0x222427f826f144a 0x24d44f78b7c8fab 0x15141a4867b0cfe) (w 0x19ee11685f3065a 0x19ea33fcd1d1a45 0x20d4419883709f2 0x19ee27088310f02)) (q (w 0x55c33d81330255 0x1e8433f891d138e 0x47c4aa87d5164a 0x29e456b41339112) (w 0x10141bc83691622 0x11cc22b8c7d08b6 0x2792099c13301a2 0xabc15985c51646))) (q (q (w 0x222609989568fab 0x27fc20d842f14d5 0x116c0148379025a 0x2224068847308ae) (w 0x20ca099c0050266 0xe9c3d0488989c2 0x229663784aa9127 0x1fec41a89a50f01)) (q (w 0x247431ac4e10c6a 0x1fee25784c10986 0x229650a89df114a 0x22be16d8d431b91) (w 0x130c325c64b0955 0x55c457812b0cf6 0x1e8433f89c7123a 0x13fc44488a5164a)))) (q (q (q (w 0x4aa452c9550266 0xda433d852f15ee 0x192c25e84c30912 0x271c33f8157123a) (w 0x25545618b250f42 0x12aa325c133114a 0xde41b483bf097e 0x11cc22b845b080a)) (q (w 0x255c099864b01a2 0x34423987ae8267 0x277a099c13306f3 0x192e4e384f115b2) (w 0x19c3a081790cbd 0x197e3ee895509c2 0x63a33fc42b0831 0x1341b0418f82e2))) (q (q (w 0x3702026c65f0266 0x1be42de8bc7056a 0x146c27c8b7d0e1a 0x20c441b88350a8a) (w 0x37d4270891d1892 0x25ac2f98955009a 0x13632f88890266 0x322427580ef0915)) (q (w 0x127c25189df0c96 0x9bc5128ac30f6e 0x3be32f81331906 0x117c51d8baf0cf9) (w 0x347469b84ea86c3 0x25545928d0306c2 0x197e099896b0256 0xcb44d88ccd0f01)))))) (q (q (q (q (q (w 0x197c48e8b7f0a8a 0x20d46818361138e 0x2c942708831106e 0x2224099896b01de) (w 0x13fc4aa804d0256 0x3be62a8c82809b 0x2e344ef89f306d1 0x13406889d506f6)) (q (w 0x37b405483ca809b 0x1f6a1b0c36702e2 0x1344ab465f92b6 0x116c2038ae08fb7) (w 0x1852452c6c714be 0x21243a1822f194e 0x210c42087fd0f06 0x137c41f461589be))) (q (q (w 0x5e44a78b72915f 0x13f41b0850d0c2a 0x1400182b30562 0x134457813309fe) (w 0xdec3e383e711b6 0x3444528363036e 0x137c424450d8fb6 0x5e42f686149183)) (q (w 0xd844a783c3169e 0x14001850d13ca 0xf9c46d804d115e 0xd8c0db837b0f8e) (w 0xd863ed80d1114a 0xac413389af05e5 0xdec3e381330566 0x1d92286c7db01a2)))) (q (q (q (w 0x55c26f884307b6 0x4ac28689e5129e 0x259c00181b706c2 0xd8c02688af0266) (w 0x117c3e388a507ce 0x1f6c068837b08b6 0x359c0b882f2836f 0xc2c48a81b309e2)) (q (w 0x9bc07789ff15aa 0x13fc09981b71906 0x106c1bd87c713aa 0x2e344ef800511b6) (w 0x1363ed80d1009a 0x145c6841b11b5 0x279c074864a81df 0x5dc3ee40e9890a))) (q (q (w 0x4cc07489c68267 0x4ce02680d515de 0x3ac073890f11a5 0x30d2075c2df054a) (w 0x3a42e784eb0982 0x65c0e887b713be 0x3ac09981370552 0x13fc026872b01aa)) (q (w 0x241c56686e481d3 0x13aa075c5f30d7e 0x102c4ef83dd178a 0x62c3fd83ab12b2) (w 0x25541f0872b123e 0x3a427f8889009a 0x2a34613836881d3 0x129426084bf097a))))) (q (q (q (q (w 0x19ac02682a51bb2 0x2562099c40f0b0a 0x4cc4e8818b097e 0x103c2c2866b009a) (w 0x1ea2074c0e909fe 0xb5c5e0413389be 0x12c0288dbf069a 0x335c0ec8080836f)) (q (w 0x73c15688b305e6 0xf7402581b702f6 0x243c27584d50bca 0x4cc0668945130e) (w 0x1340748957019e 0x303c5fa8a82836f 0x29a20e7c1711592 0x91c10a800b0a5e))) (q (q (w 0x2d3c2ac84db02de 0xf741df80510096 0x29b458684f3039e 0x114c4ef81b714de) (w 0x15fc2c287b714ba 0x3a44ab80cf0266 0x210a0dbc4ff009a 0xea41ee41cf89be)) (q (w 0x277c27584510d8e 0x32f43e741d195a2 0x1a721dfc4df06c3 0xeec44383e510f6) (w 0x26ac23386790a0e 0x1bc33e88c31362 0x4ac0bd82cd045a 0x11540ab857b1756)))) (q (q (q (w 0x1b1c1bf8375121e 0x13542688c9f122a 0x36e44b3851b03a2 0x13fc0db8a9d054a) (w 0x4cc45780cd0be6 0x255c0e7804d019e 0x297454641d181d2 0x27da286c47308d6)) (q (w 0x329c32f464b880e 0x197e11684df0ffa 0x255c286864b08d1 0x26aa234c1d101d2) (w 0x11a2325c51b059a 0x5e41df446989fe 0x21044458802877f 0x26c433c85450c52))) (q (q (w 0x4ac11682cd0696 0x15ec2e58967077e 0x6dc0ab826f054a 0x2b42f984f3153a) (w 0x33465081cf115e 0x277c0e8850d1182 0x3a44ab84690e42 0x1a7632f812a836f)) (q (w 0x13cc54e8157077e 0x1154125837514c2 0x277c0db8585144a 0x7440e7850d0e42) (w 0x13fc23480e912ae 0x7462f9864a836f 0x259a234c59f14d5 0x161c27b836b1142))))))) (q (q (q (q (q (q (w 0x161422e845f08e6 0x9c42098b470b02 0x13c4269861489ef 0x1132286ca9d077e) (w 0x275420383690752 0x22bc0e784f70266 0x1340748957036e 0x13de48a84ea889b)) (q (w 0x247c54e824b0cbd 0xefc095804d07c2 0xda45008a6102ae 0x113427b81cf080e) (w 0x3a44ab81b713aa 0x19f416b812a889b 0xac454e82b500aa 0x67423582670b62))) (q (q (w 0x2254382888712d2 0x11741b5858708be 0x55c22b847312ce 0x11ac2d8891509e2) (w 0x15f422b826708e6 0x73c4ea844d0b0a 0x3a44ab81b7115e 0x277c20389d080ab)) (q (w 0x13fc02a426787ce 0x3a44ab81b704ce 0x20d44b8883680ab 0x2474074c4e11062) (w 0x12b4254839f0982 0x3544b58099013a 0x2c9422f8a3b0f42 0x138447941b792ae)))) (q (q (q (w 0x12bc2c98634889b 0x12a4260891d0986 0x255c2268099013a 0x255402680551112) (w 0x185627088308b27 0x20d231ac5451361 0xb3431a464b89c2 0x1fec254465f8256)) (q (w 0x247c3ca8557013e 0x22244ab804d12aa 0x1ea609085c08e57 0x223c3738715070d) (w 0x28d423386db12de 0x151428d85f312e2 0x164c395438789f2 0x2e9a226c04d089a))) (q (q (w 0x271a233c0090246 0x6dc06a859382ee 0x240268151171e 0x255c22683ab08ce) (w 0x6de44484e100aa 0x64c226c4990bd5 0x6dc02a804d0982 0x19544ef8a6c8327)) (q (w 0x13040db819308e6 0x2c3c1d389d08327 0x13040c980cf0822 0x379c2264193836e) (w 0x275448a80550d86 0x26c2208c1b7019e 0x1e4c2a182cd02ae 0x11d423585ed1942))))) (q (q (q (q (w 0x247c3ca826508ae 0x2454457804d153a 0x9964b380cf13aa 0x10264ea840913a1) (w 0x15420882650255 0xf9c53681b7039e 0x33c4ea89150812 0x6dc02681930266)) (q (w 0x101422789f68327 0xfd45324265894a 0x29ec5c885bb06d6 0x1c6c44388b5111e) (w 0x146c27c85f30e2a 0x1d5c1cf83868823 0x1a440be80cd04ca 0x25042c4804d0cee))) (q (q (w 0x162420880eb095e 0x13437286bf120e 0xe1e1ea84a481d7 0x11cc53689df080a) (w 0xe3c1f5866c87ab 0xf5425e84891622 0x1aec07586d308e6 0x6dc02a804d0d7a)) (q (w 0xe9c20440eb8326 0xf546198b0e87ab 0x6dc07580cf07a6 0xf4e26f884481d7) (w 0xf5606780a3123d 0x22bc54e83bf0cbd 0x13ac23a8ca102ae 0x33c20483e709e2)))) (q (q (q (w 0xefe0e781b71182 0x1a72226c4df1081 0x8c125850d063a 0x22bc54e891f0aae) (w 0x11d41e784d3039e 0xefc1ea845d09ca 0x13420483e7089a 0x115a011c1b7019e)) (q (w 0x33c0c980230f2a 0x6dc075804d0266 0x259c2398b108047 0x275420483670046) (w 0x64c0758133019e 0x8e0db8055009a 0x2e3a075c4df0e85 0x13413284ab0246))) (q (q (w 0xeac00481b700aa 0xd41ce41338046 0x277c4f141938a62 0x104456f4265836e) (w 0x8c1d58264877f 0x4ce09984bd097e 0xefa132c3f51721 0x17cc4cb43bf8b12)) (q (w 0x1b0c6f38dc287ab 0x13c40ab83db0256 0x11d42358ca113be 0x73c457805508be) (w 0x4cc4b381b7153a 0x1546f384b68813 0x3344e989d08823 0x4ac43c81d11942)))))) (q (q (q (q (q (w 0xfbc1f389df0822 0x243c275815707be 0x6dc0e788af0812 0x2cb20e8c13312ce) (w 0x24540e8440988e2 0x1540db81330812 0x3ae11780ea83a3 0x230422681cf11ba)) (q (w 0x36ec1584411953a 0xf742288411056a 0x55c1ed812b0d86 0x277c1d484f1153a) (w 0x11d423586c71942 0x8c0db804d08be 0x7444b381cf115e 0x99422a40238266))) (q (q (w 0x2a7466083d90b12 0x158c37388b507de 0x146c2f984eb07be 0x1540db80230a8a) (w 0x74446088af12ce 0x8e099844d039e 0x8c46084af077d 0x22bc0db896703a2)) (q (w 0x113402a83d3039e 0x277c27b40238266 0x275c536404d8caa 0x1345888439085e) (w 0x1024011847314d6 0x8e02a8133036e 0x17cc29d86d70ac5 0x15144bf8b9080ab)))) (q (q (q (w 0x3ac0e741338be6 0x6644db8a1681d7 0x2c9426085ed0ab6 0xd9c1e18ae4836f) (w 0x99616688c283a3 0x277a208cb7b0d8d 0x13843a0445d880a 0x1266325822f08d7)) (q (w 0x4aa25bc1790255 0xe9c36344f782ee 0x1f92286c4eb0d42 0x3a232fc02309c2) (w 0x2c943d0896b08be 0xe7c2868889123a 0xe7c074466d894a 0x117c336842b15ca))) (q (q (w 0x247459287a112d6 0x1e840db850d1112 0x3a6275850d164a 0x1562a284f900a9) (w 0x3a41f386c7070d 0x31220dbc0e908ba 0xeac233445d89c2 0x15455f813288cf)) (q (w 0xf7c270851b106e 0x117448e80e90c96 0x18540db888912d6 0x19ec0954055836e) (w 0x37cc074413392aa 0x10344df861e8a1b 0x1cdc4ef83eb0a1a 0x15602a81b701d2))))) (q (q (q (q (w 0x277c2f5842f1be5 0x1f9a02ac05501d2 0x2a72074c02309be 0x162444a870d16fa) (w 0x13e40e7851b0a8a 0x259c6ac83d3115e 0x2f1a0dbc055089a 0x22d444785131666)) (q (w 0x158c37386eb110e 0x1514457851b09f2 0x11340db83df039e 0x259c2c480e90be6) (w 0x154460805507a6 0xafc27b8ca0836f 0x275a206c0e90586 0x277c575861f085e))) (q (q (w 0x6dc536895708e6 0x2a720dbc05512ae 0x1c144438513034e 0x13e40e789a90a36) (w 0x13c422f840d115e 0x113407483d309d6 0x255c536805512ce 0x220453d44df80aa)) (q (w 0x10bc2de8705110e 0x277c2f985eb0b0e 0xf9c363890f081a 0xf4c22684f9036e) (w 0x259c4ab88af0a36 0x13402a84df039e 0x137c1f583e70d8e 0x15602a81b712ae)))) (q (q (q (w 0x15420789f50949 0x4ac0bb8c9c836f 0x137e32f82c3057e 0x55c24c89b1096d) (w 0x255427bc64b09be 0x1854325854511ba 0x25ac44484f109be 0x143622f81b7123a)) (q (w 0x19b64ef840b1be5 0x13aa286c0550a1a 0x143628680550cda 0x146c0d38aaf113d) (w 0x197c2f9861512aa 0xa82336c64b09be 0x19de4aa81a7195e 0x16fc38786670c2a))) (q (q (w 0xe9c51d85eb0b0e 0x197c01185f30cda 0x13c426f84eb08be 0x6de0db896b0a1a) (w 0x6dc336c5a313bd 0x29b20dbc0550a1a 0xe1e2078473070e 0x2552038c0710acd)) (q (w 0x4ac0bc846b00ce 0x143664e865f057a 0x5e4235849900e1 0x19e407188c30256) (w 0x1994490896d0c4a 0x151428682a10cc6 0x192c0ab88890be6 0x32bc64e8955034e)))))))) (q (q (q (q (q (q (q (w 0x2472038c0230cbe 0x121c30a807116b6 0xe1c5de84eb08be 0x187a038c1b700aa) (w 0xfac4ef87370b3e 0x1c602a81b700e2 0x2a740d380b50541 0x22bc4d4870f0cce)) (q (w 0x3284161845f039e 0x255c536896708ea 0x38e275807101d2 0xa7c2de824b1895) (w 0x103427741b78be6 0x1bac333888f036e 0x259c28d85630de2 0x22bc27f84690a8a))) (q (q (w 0x101c2d180ad1182 0x277c13381cf0d8e 0x38c1ef83eb07ce 0x255c07485f3089a) (w 0xda202ac05500e2 0x30cc02a407191ce 0x12f425f807081c7 0x152038c05501c6)) (q (w 0x192a038c071121a 0x1c1c49a85dd0a8a 0x327c16188890b7e 0x12bc2f9845f1476) (w 0x12fc260891d0cbe 0x1e02071c07100aa 0x1c402a84c309c2 0x243426f84f2836f)))) (q (q (q (w 0x2b2a1c3c07100aa 0x16f444487070a8a 0x12bc2f986150a36 0x154260845d123a) (w 0x38c1c380710c96 0x1c402a84c108ba 0x8841a8813288bb 0x12bc2e5858707aa)) (q (w 0x13cc0ab85190986 0x24344f588890a8a 0x11744b587a10c96 0x1c448e84bd097e) (w 0x27e2099c0550982 0x5dc24c8caf176e 0x19ec0d3812b02f2 0x151409982b512aa))) (q (q (w 0x192c0ab86151112 0x11744b587a109e6 0x197c26184af0046 0x12fc48684c1123a) (w 0x327a099c07100aa 0x12fc16183871476 0xe1e038865f00aa 0x13fc4d486050afd)) (q (w 0x32bc2c3864b0c2a 0x8c22f8a3b01c6 0x4cc02a84bf0cbe 0x38e038896b070e) (w 0x1b9c27984f71805 0x25540d38969110e 0x154486865f06d6 0xf74038864b0c2a))))) (q (q (q (q (w 0x151427f8a8d093a 0x130448e84bd1112 0x25ac0998055121a 0x38e038864b01c6) (w 0x28c40958af90ced 0x177438f86830cce 0x173c2e382b50b0e 0x197c25780230be6)) (q (w 0x55c0db84c1123a 0x38c3d0861509e6 0x1c402a890d097e 0x126411684b6836f) (w 0x192c48687a109e6 0x255402a84bf01c6 0x9242be40e380e2 0xe3c07183d50b0e))) (q (q (w 0x151427f81b70a32 0x247425788890c96 0x12fc1b481330982 0x1c402a890d097a) (w 0x73c1df88ae80e3 0xf4c4b384af089a 0x255c20489151182 0xda071c07100aa)) (q (w 0xafc64f812b1bbe 0x3a402a82b50586 0xdd448a403780e2 0x6de2f989828267) (w 0x92c2b281b50539 0x161c0bc857f01d6 0x103431a81b70256 0x15425785f302ae)))) (q (q (q (w 0x69c4b3851b01c6 0x1c40e7854501d2 0x235c116812a836b 0x11d464f82c31122) (w 0x15140da84f308be 0x3a44ab80550be6 0x1c44b381cf0a36 0x327c0758616836b)) (q (w 0x230c0958a5302f2 0x103415089210cf2 0x275448780ad02ae 0x6d4460891508e2) (w 0x22bc27f8a9d034e 0x259c0748055039e 0x3ae038844d12ae 0x92c37880370571))) (q (q (w 0x13fc28d85830ac6 0x2b44608545115e 0x73c203843b0872 0x277c13389d9121e) (w 0x139c27183ef07d6 0x113407583df07ce 0x259c07480550be6 0xde038895701c6)) (q (w 0x54a071cc770c3d 0x145428c85cf056a 0x199c44383dd06d6 0xda438f87150782) (w 0x161c21c81a70bba 0x187c4578a9d0a8a 0x12bc2f9844d039e 0xdc4ab847301d2)))))) (q (q (q (q (q (w 0x1c402a89151182 0x39c31e8bf481d3 0xeb41ee40eb82d6 0x3ac06980030257) (w 0xdd45968b6713aa 0x8c27980e906c6 0x255c01b847300aa 0x10e430f402380e2)) (q (w 0x11cc01183eb13be 0x1540388957006e 0x21640d388ce8047 0x83c03040378fde) (w 0x13aa02ac07f010a 0xcb44e640718492 0xde01b87d681d3 0x172c0ed86190afd))) (q (q (w 0x1dec4b987de82a7 0x1b1c48741b58fda 0x73e0118898836f 0x21b2124c99b0fc1) (w 0x1daa15cc5fd0bee 0x17e443543878586 0x57439843bf8bee 0x44424a43d382c6)) (q (w 0x222c51383d58046 0x113601188c4881b 0x2b1a22ec08b0cad 0x5743c144698046) (w 0x1dfc0ac875e88d7 0x12de0b087528933 0x2aca26fc6ad0695 0xc8c08380231abe)))) (q (q (q (w 0x13de1f984f289c3 0x143616081a30541 0x160e2fc85fb1031 0x21ca2eec1711a95) (w 0x57425b45f38572 0x18160118d28896f 0x295a03dc07b0739 0x336440c461587e6)) (q (w 0x24a40aa4617929a 0xb1c30546198046 0x18d611683448c4b 0x3ac2bf82a502a5) (w 0xe545cf84ff0d9a 0x16742e3863d122a 0x13de0bc84f682a7 0x2452325c0b50c31))) (q (q (w 0x232440c465f88e2 0x19961208bf88cc7 0x126233bc02312b9 0x57440f4499896e) (w 0xefc2f9467b8f22 0x1a7647c8cca8be7 0x1a863a381a70e71 0x13ca356cce117fd)) (q (w 0x1a744e646bd88ea 0x160c5e6881e8d3b 0x21640d387ee8b07 0x1b5e01187268da7) (w 0x188236dc0231559 0xc22375cbf3037a 0x8c51646f19552 0x1c360e985c88e0f))))) (q (q (q (q (w 0x552387cd691585 0x8c22241558046 0x125e0118496888b 0x124a24ac0230929) (w 0x8c22444938046 0x112e011844a8893 0x126a223c023088d 0x8c4af449b8046)) (q (w 0x1c7e0118a2a8e37 0x231a36ec0230db9 0x8c44e47278046 0x1d0601187be8e57) (w 0x29222fac0230be9 0x8c39447938046 0x1e560118a5a8e53 0x1c223dfc0231481))) (q (q (w 0x8c00d47098046 0x1ace01186b28037 0x1e8a3e7c02316c1 0x8c51c47a38046) (w 0x1f7601188a88fb7 0x263a3fdc0231611 0x8c45648798046 0x221e0118b149103)) (q (w 0x1c8a444c0231495 0x8c55947238046 0x22660118cc69123 0x14da44ec02319ed) (w 0x8c4e145378046 0x1bb601186ec913f 0x2c7a450c0231a71 0x8c5cc48a58046)))) (q (q (q (w 0x1bce01186f29153 0x26ea456c0231ae5 0x8c69048af8046 0x3e601180f8916b) (w 0x375a460c0231b79 0x8c6ea48c58046 0x23260118daa918f 0x3246ac0231b39)) (q (w 0x8c4bb400d8046 0x1c0e011870291af 0x24aa45bc023116d 0x8c31848dd8046) (w 0x8e0118af08c63 0x239e3a680670fb1 0x1cf247cc6a90891 0xc8c0f348ff82be))) (q (q (w 0x207c40b877f0fee 0x248632684ea923b 0x24a631589470929 0x24ae0aa888b1955) (w 0x6a49fc39f0925 0x17e43e1494d80ce 0x1f0e17382e31afe 0x172a4a7c19d0a59)) (q (w 0x1eba4aac2d5183e 0xa3460047af81a2 0x25765cf853292af 0x257e001800901a9) (w 0x14aa4b3c1bf043d 0x259c677452b8392 0xb941708bd292d7 0x25be5218bd285cb))))))) (q (q (q (q (q (q (w 0x2962018c03117a5 0x1fa4b8c4ef09ee 0x51209cc4e30272 0x4e203cc4f100f2) (w 0x216a09cca590736 0x21bc22f85fd1182 0xfc40ab89710f42 0x17d24b9c869056a)) (q (w 0x25cc59c49779176 0x25cc0af874c92e7 0x3ca19fc33f0ede 0x1c52055c4ef0156) (w 0x25ce2f180f3839e 0xf2c3a6815b0f19 0x28ec1728157047e 0x55c1aa833f01da))) (q (q (w 0x2ecc3c6497f95ba 0xd5411f874d02b6 0xb944bf84ef09e6 0xcfe19f815715ba) (w 0x244651d84d31221 0x73c341871514e5 0x25fe2fd83190bea 0x1d3419f81631035)) (q (w 0x5745ae878c9307 0x260e4c1833f1036 0xd144c2c1cf0cf1 0x260c0b0876e930f) (w 0x1e5219fc33f1036 0x17fc011498383d2 0x263e1968cca8047 0xf724cbcb5f1021)))) (q (q (q (w 0x2696273899b97a2 0x1dfa4d4c3fd0e0d 0x289c24d49ab9572 0x13040a98ace935f) (w 0x160c30b89df09d6 0x160c4ef84eb0266 0x185c32a858282a7 0x54e30b847302a6)) (q (w 0x277c2d384cd0b59 0x16b630b858307ce 0x26c643486011035 0x26ee40783fd11c9) (w 0x180441a83fd1085 0x27062c185d31376 0x704225801911f5 0xe8c45386a90a2e))) (q (q (w 0x15c435986f90df6 0x210c430885909f2 0x20d43da8827109e 0x157459b83dc8033) (w 0x1be445389b90a7a 0x15764708bf28383 0xe7c0e085710b0e 0x205447284f90d66)) (q (w 0x160c2e988171032 0x70627584af03be 0x4141ee836b0031 0x15c437d86b5092a) (w 0x1acc1cf855d0b0e 0x1e2c42c837f09f2 0x18041b4884310c2 0x77c2d989c10382))))) (q (q (q (q (w 0x134426684d5095e 0x26c200cc58309d6 0x133427f80191a16 0x54c30b85ad09d6) (w 0x2f8c58140198b06 0x12c5df83dc820b 0x179410a81f90006 0x135426885cb0b9e)) (q (w 0x11c02e41c189d6 0xc342e585e5042a 0x640a982470382 0x185c27584d509a2) (w 0x18045ed41c18b06 0x19d448a455d9afe 0x160c30b81c10aba 0x160c30b80b109d6))) (q (q (w 0x185c175817a8163 0x160c05884d509e6 0x248c2ae41c189d6 0x7062c186170382) (w 0x13cc05882df02f5 0x185c2c184eb09aa 0x26ec47689b085d7 0x251c125849507ea)) (q (w 0x1aac081862b125a 0x20443bf82eb0fc2 0x185c0a985d3101e 0x160c27584d5095e) (w 0x2c415a84f302ae 0x92c184880485d7 0x1bdc1a18577062e 0x180435b86b10d06)))) (q (q (q (w 0x3ec18688048687 0x13e41a184950f46 0x8ac54f89b11382 0x210c26684af02a6) (w 0x160c43084d50f16 0x6442c84ff0c02 0x2c415a84f302ae 0x157627582eb0c02)) (q (w 0x1fbc6ad89290d55 0x16b63c5884302ae 0x13e440283430f45 0x218442c804703ea) (w 0x91c115821500ba 0x17944d889c10b5a 0x210c3c5855d0b3a 0x6541758601106a))) (q (q (w 0x55c05882b50382 0x13cc25784d109aa 0x185c0a9858309d6 0x272430b40198032) (w 0xf9c4ef8583099a 0x6600c805d87d6 0x2c62d384c50bd5 0x13044fb41c18b06)) (q (w 0x185c00c85830382 0x70624186168033 0x1e8430b42eb8032 0x2b921a1c019074e) (w 0x185c260847d16b6 0xd0c2c1801902a6 0x160c26885ea8687 0x1bec3548d32898b)))))) (q (q (q (q (q (w 0x13e426285870ae2 0x13fc68589b107fa 0x277c22f8815102e 0xbac23e83690b06) (w 0xd0c4088153101e 0x131630b80190c02 0x69c12587d50fdd 0x229c4c685170aee)) (q (w 0x36401386a70d46 0x216422f836b178a 0x13e41ee883507fa 0x218400d8d0b1362) (w 0x1314421885909fe 0x11f44ef836909a2 0x640a985830c2e 0x360a1a1c34305d6))) (q (q (w 0x185c23e83690786 0xd0c17580190b06 0x201430087f68033 0x1e2c300877e85d7) (w 0x204430088428687 0x1db4300875e898b 0x40c48d84c48abb 0x203a2d6c58301f6)) (q (w 0xff44d846759286 0x19d42c184c51a16 0x1a8c44984a48d47 0x18b4352844707ea) (w 0x16b405b8a2309fe 0xda41a1855d0cea 0x185c239848308fa 0x117c0ab816f02ea)))) (q (q (q (w 0x11f600c84eb09e2 0x18f458d8cdf17c9 0xfd44e089b10b3a 0x288c3158947092a) (w 0x185c25785830cea 0x1eca2d6c55d098a 0x27044d8862d8b3a 0x2dc175840d07ea)) (q (w 0x40c0a986750b5a 0x1b3430a81570aba 0xda41a184c50382 0x133426884d50c2e) (w 0x160c23e84af0982 0xc0a00cc05d0032 0x92202ec2070402 0x5bc27741539106))) (q (q (w 0x2a8c5c941c189aa 0x2a8c24a4201982a 0x92612580fb0aea 0x1252175c1cf15c5) (w 0x24ac3fe434387fa 0x13164bb847d918e 0x1b5a2aec985068d 0x2e022c1c5730dee)) (q (w 0x1b9a2d6c0b502c2 0x5e41ab4617839e 0x1a8e0eb85308ceb 0x1a9e23280b7088d) (w 0x288a270c4b509c1 0x8ec03646ab82c2 0xd2c087810b06de 0x584355844b1186))))) (q (q (q (q (w 0x1aa422546b3816e 0x3ce07985de8df3 0x1fea3eac0190899 0x8b417548c78b0e) (w 0x248e5cb879291f7 0x24a60c081850a81 0x1d8a496c103110d 0x1e040a7815912a6)) (q (w 0x4e44b8416d82da 0x5643c088f500f2 0xb843b18355051e 0x1e60ab816d06a6) (w 0x1e43d3824106a9 0x33941a08157168a 0x2c0c1088a8a80f3 0x20ec17187a71642))) (q (q (w 0x53c2fe85f91072 0x230c41a413983a6 0x65c0cc824282db 0xa3e07d81548487) (w 0x1ca2170c2e306a1 0x17e407943419372 0x8b42d640f38a8a 0x1e0603c82ea8b5b)) (q (w 0x250e3e68c5b19c5 0x121c41c89310cf9 0xfbc0ba84f308be 0x203c67185ad0ec6) (w 0x69c03c89430032 0x362a2d6c7cd0fca 0x28c13c467d851a 0x16b62d688308fcb)))) (q (q (q (w 0x245430ac4850c29 0x180447d493188fe 0xad43e680791287 0x5cc5a249718b5a) (w 0x3ec47a498591de 0x90409c87a70f7e 0x32bc03c8355168a 0x16b44b8880f130a)) (q (w 0x25c44078179029e 0x53e4e281048273 0x4e63e6813919c5 0x16b6110817906a9) (w 0x8241088a8b0209 0x1e9e140860c820b 0x2c0a3e6c019039d 0x150c3dd49718332))) (q (q (w 0xa5c29649858b0e 0x26ee161872a9363 0x2e4a09cc1391069 0x3145e48c990b72) (w 0x1bdc35286b70cce 0x13ba4e0c3fd0d62 0xec41d249c38c9a 0x4c0f28988938b)) (q (w 0x24043df8303007e 0x74c59049898f26 0xe724e8c35506a6 0x2766273891509ca) (w 0x25ca47cc8f90899 0x8d431249738632 0x8c61a483470462 0x18963a580670fad))))))))) (q (q (q (q (q (q (q (q (w 0x13e442c49e382f2 0xcbc198860a93cf 0x27ce0ae8a9a93df 0x1afa4fac15d0f15) (w 0x1afa08bc1170236 0x1e4a067c0cf01a2 0x57438d49f98032 0x11ae23588108e37)) (q (w 0x205a1a0c3410a81 0x11222a0c78902ba 0x1fda224c0d9105a 0x2c72416c809057e) (w 0x1df2513c485167e 0x33e2515c7831512 0x5743c74a27944e 0xb45e24a2d903a))) (q (q (w 0x28ec1e7807f07ba 0xfbc67c847f08ea 0x44440243cf944e 0x298c2fa4a279086) (w 0x28e618c80f29463 0x87a520c2570f29 0xb0c3a74a43845a 0x240c16c4a458e5e)) (q (w 0x240e2fc844c85b3 0x25cc2ef84290b2d 0x165e0e787150632 0x3302523c3130321) (w 0x2bcc13c4a4982f2 0x292e186830b1bd6 0x2742527c23b1749 0x35252bc3530516)))) (q (q (q (w 0x16ba52dc47319ea 0x325429983650732 0x160a1ccc26304de 0x8b44ee458389f2) (w 0x12941e18ba88b5f 0xa941a84a5d8bda 0x9bc377839894c7 0x2972377ca63054a)) (q (w 0x1bbc50b84c1137e 0x190c068826f04da 0x49c52549bf94c6 0x9bc59d8171137e) (w 0x34b24dfc26304da 0x292e52c83f102de 0x9bc64a81d70731 0x183a52ec263054a))) (q (q (w 0xf40c885750122 0xc9c2eb82c9131a 0x19dc17589f90f7e 0x209440b876b02c2) (w 0x15142a888630f62 0x185a531c0190a0e 0x298c2b246178032 0x8b400d4a638032)) (q (w 0x205c4d0853e94cb 0x1b6400d822d0432 0x642b183df13f2 0x1514532881694d3) (w 0x298e30b8a6314d2 0x5bc534c3c51851 0x20404283dd032a 0x19c3a583ef0732))))) (q (q (q (q (w 0x9c00f82a50fae 0x82c0fb47d78c86 0xf7c1868a6d8102 0x8b403385690ea2) (w 0x5843df80fb0036 0x1f5c5318773103e 0x44056824b0c2e 0x64013801f0192)) (q (w 0x325428c8643137e 0x297413182a504de 0x1f5e5dd890e8c2f 0x243e4ef87370ca9) (w 0x26fe26084d10759 0x265e40d8997101d 0x1e8452ec3c30bd9 0x243c1ee89bf09d6))) (q (q (w 0x29be2688bb894c7 0x190c0138a630c2d 0x11b424080d48c2f 0x21145e3884094c7) (w 0x1e345e3878894e7 0x20fa539ca730206 0x263453987870206 0x29ce00c89f90f7e)) (q (w 0x296a53ac42f0835 0x355c1a446af8d5e 0x8b440f4a799032 0x1241864a8990da) (w 0x2d5c53a85ca9537 0x296e52d85ca953b 0x296c6458ce909dd 0x55c3eb4a5b84da)))) (q (q (q (w 0xc1528a5a9547 0x296e0ab8aa30c2e 0x35448a84c108ed 0x1bbc64589531a46) (w 0x185c001826d04de 0xe3c4cd81f48ddf 0x29ca0facc730a5e 0x173c0fa893309ae)) (q (w 0x29ca26bc5cb0b0e 0x12402881430956 0x643df80fb061a 0xc0918de88093) (w 0x2b4054804892a7 0x46c54d81409547 0x2a8c0248a7301ca 0x161c2d384d712a6))) (q (q (w 0x296c056824b0b96 0x9bc13182a50dde 0xdf2024c26d0c2e 0xf2456b40e588a2) (w 0xd8c1d480e507ba 0x185c001804914c6 0x298c071404984da 0xc35740e5943e)) (q (w 0x5041f784ea8283 0x1d2a072c00301ca 0x335403387511ba2 0x7740e786e701ca) (w 0x9b41cc81d70a5e 0x325428c80190c2e 0x1bbc00d8263054a 0x1cc2024c04904de)))))) (q (q (q (q (q (w 0x2b40aa40e5865a 0x77621884188283 0xd440e5870d1845 0xabc12587228397) (w 0xe242954399815a 0x135e0b78d3e8793 0x14ae16f84870b9d 0x14be1c083850ac5)) (q (w 0x17b230bc9e50561 0xc3457b8dcd134a 0x36fa357c1951676 0xaa6154800d05b6) (w 0x34377c1791675 0x254e2ce81bc8e1b 0x2bfc16cc2d90db9 0x2b465b89a582ae))) (q (q (w 0x254c55081710496 0xb6c5798d8f1846 0xaa4386800d181e 0xaa60068b3b0036) (w 0x88465d84790e51 0xac40ce801b15e6 0x1c3600682db0552 0x30645a28ded1465)) (q (w 0x1c3465b4a1f82f2 0xb6c157801b143e 0x3112154c2a9001a 0x2d14386cd7f0bfa) (w 0x287e0bc8c191bda 0x36b2377c2a90dde 0x65c0e54a3385ae 0x269440241cb85ae)))) (q (q (q (w 0x5c400d8aa10bf2 0xac4607824b015a 0x1bbc0e582a91466 0x72e16b835305ae) (w 0x17f416bc94d0e9d 0xaa40e586258c4a 0x2dc20641cb8dde 0x1bbc31282a8934b)) (q (w 0x30e42e48af29467 0x278c1a945c99bce 0x17224f1ca3305b6 0x28cc0e586ef05b6) (w 0x1bbc4f185f90362 0x37c467141b18552 0xe643df41cb80ce 0xe6626081268553))) (q (q (w 0x172666185fd14fd 0x360068a1f0c49 0x303c312c0490561 0x82435746ef85b6) (w 0x1246db83510422 0x6c400686ef05b6 0x1abc49e8a368d5f 0x1abe0d8800d05b6)) (q (w 0xabc49b8c4f1915 0x1abc1378c83127a 0x6c400682db0dde 0xa401389fe801b) (w 0x32046ee81888363 0x146ee83e085b7 0x1bbe251897a8d5f 0x9bc51287b71a12))))) (q (q (q (q (w 0x13646b349378362 0xbcc61a846f0bda 0x24dc3d7840f0b8a 0x1abc0d88c811bca) (w 0x289415981cd1586 0x9bc157857f0522 0x73627f800d07c2 0x1edc0d886ef1acd)) (q (w 0x6c627f8a2504de 0xf863af8719101d 0x6c427f811f1a11 0x6c606886af04de) (w 0xb6a237c6810d55 0x734561870f0362 0x7360b382ea8363 0x55c24c8dff1a95))) (q (q (w 0x1db4511883485b7 0x136634188bb1186 0xb6c1f080fb0bea 0xad416f80fb0032) (w 0xc2c184820b14e2 0xb6e0ca801b001a 0x203c40d86e91021 0x36821f0c817102a)) (q (w 0x1daa340c1571a7e 0xd6c43087b10d66 0x1ace1fe849b0dd2 0x1acc24c811f0d01) (w 0x136403c8cdd067e 0x22ec35486b50dee 0x17d422686d70d06 0x12b226cc0fb0032)))) (q (q (q (w 0x210c2bb839f07ea 0x216437484f9114a 0xbac37b822d10c2 0x77c12580190dae) (w 0x1ace47d88688d03 0x20d2340c0190d02 0x1a0600c868111f6 0x1a040ab813b0931)) (q (w 0x66426c830d0416 0xe7c452420b8496 0x136618684ad03be 0x3ec08f84991445) (w 0xf842bb83f509b2 0x17d436b88bb0dee 0x1d7c407881b09f2 0xb7c1058817102a))) (q (q (w 0x92c0068019056a 0x206a105c1b104da 0x6440b88150b06 0x13262648b2684db) (w 0xb7426cc6250559 0x104445845838366 0x10d62778527086a 0xf4c3bf815b0e79)) (q (w 0x1a062ce857c8c4b 0x1492362c1590d89 0x17ec57d4525800a 0x1c663008cca8ddf) (w 0x7423dbc7c30031 0x142ab41d1879a 0x37e06f84988aaf 0xf3a300c601131d))))))) (q (q (q (q (q (q (w 0x17fc38e43cf82ea 0x1c7649788aa8bff 0x191a34ec5f90d39 0x17cc6f046478302) (w 0x22ae2fc88c48f87 0x3aa458c5fd116d 0x10fc22440eb890e 0x4561ae81148893)) (q (w 0x33b245bc01914f1 0xae407c48c58bfa 0xcd400c834881f3 0x1ede3db85f28573) (w 0x1c0a460c5fd1181 0x17ec4b947038032 0xb5616a88e891f7 0x53a208c4e30821))) (q (q (w 0x64343414f8332 0x3e62d980f889c7 0x112a343ca890035 0x146c44d48e986d6) (w 0x25ce33684ea926f 0x13ba49ec9751279 0x17f43a5497b82e2 0x56c3c1498f8e9e)) (q (w 0x27fe0ce84d893c7 0x202238ec61b0e39 0x161250fc75d059a 0x982512c41304e6) (w 0xa8c1508a3384fe 0x20b641687de94b7 0x1fbc40c82bf10d5 0x29ce0ec802a94c7)))) (q (q (q (w 0x211c53cc2bf0ddd 0x2a6e1fa86c89513 0x256c3be832d1015 0x2a8e099845492b7) (w 0x2a9e2558bad0959 0x317a554c63b0d9d 0x3143f54aad850a 0x5440068138955f)) (q (w 0x2ace23d845682a3 0x1fbc3f58c030fe5 0x2b061158676957f 0xbfc02181fd0c8d) (w 0x193427846478602 0x28240dc4ac58c2a 0x30c20dcc4d50382 0x30820e0c3f107de))) (q (q (w 0x1262209c2710826 0x3842254ac799f6 0xc72070c3fd01b2 0x14ca564c4d51226) (w 0x269c4324395872a 0x20724d3c8170fda 0x6440c881516c6 0x20ac53b88649597)) (q (w 0x146c28f851d0f7a 0x29de2b485670a0a 0x26f61fe89bd0ff5 0x32bc4b8840d196d) (w 0x340bb81790036 0x82410889bd0032 0x10360ab83fd087e 0x26f600c81791109))))) (q (q (q (q (w 0x3ec02f830d1001 0x13e400d89bd1352 0x12bc10484f3081a 0xe545b284c109aa) (w 0x17e1088a8b032a 0x3ec083830d1005 0x5e465c801a881b 0x13cc20689a90032)) (q (w 0x1354104805f0f12 0x2d940ca84af072a 0x6411f836080bf 0x20442358878872b) (w 0x1e0c3628765184a 0x2c0c2e184d8881b 0x67420687fd0bd2 0x1ca445d88a70a26))) (q (q (w 0x66411083950bea 0x84454585190412 0x210441f84f909aa 0x17e5b284c100be) (w 0x1dbc081861b0d55 0x8fc1e7881b0faa 0x1304422801b1982 0x2a2c5b284d50f1a)) (q (w 0x17e02f83958422 0x1bd2206cacf106d 0xc2426c824b033a 0x17a427c85870b86) (w 0x54441888330272 0x17c2068acf0a32 0x13341048915071e 0x2d9426082111516)))) (q (q (q (w 0x10361a687d680bf 0x173a225c9490895 0x261a206c05f081a 0x17c11085cf056a) (w 0x80447246f5862e 0x161c2e986f50fc2 0x2d9402f80190b8e 0xff412b89228403)) (q (w 0x135410087830ef6 0x171c2c38b650982 0x2692100c01900be 0x1e0c1fe875301be) (w 0x135425781950332 0x8042958b650982 0x41c4d446f580be 0x7344084841895e))) (q (q (w 0xad437a88410eca 0x64100852b0b9e 0xe5402f8221081a 0x11ba0e6cb650982) (w 0x59c07d88110032 0x1ff43b28811061a 0x2d9426082090442 0x173c15a800d0a56)) (q (w 0x26043fb420180be 0x1a0c37b834b141a 0x40c24a86b70d62 0x88410083fd01be) (w 0x12bc10481950332 0x2d942e3858709aa 0xad400680190a56 0x922100c05f0b9e)))))) (q (q (q (q (q (w 0x1e0c186830907fa 0x12bc10482010efa 0x171c2c384c109aa 0x1df2100cb6500be) (w 0x137c24a424992e2 0x25c2206c10302ba 0x11be1088a8b0412 0x6a206c4af0819)) (q (w 0x1ac611f84df996e 0x11bc110840d0fee 0x844545824907fa 0x8041048b6509aa) (w 0x92435880188493 0x17c6ae820108de 0x9244b887fc8493 0x8241ca81cd0402))) (q (q (w 0x2d9426082111516 0x203c00c8780839b 0x173c15a8139001a 0x17e02f8221039a) (w 0x2a2c02f8133159d 0x2d9426084cd0422 0x334099845a80bf 0x25d2099c8b305de)) (q (w 0x4cc006834d1226 0x64a099c05f16ca 0x2754351839d003e 0x8fc0ca891506ea) (w 0x4cc1a9817709ce 0x91a099cb6500be 0x6dc1ba86a300f6 0x1334099891513be)))) (q (q (q (w 0x1ee02f8b6509a2 0x1df2099c545179d 0x263a0c9c1030222 0x64c3fe41b7968a) (w 0x56c3c44193994e 0xcc04241cd8e92 0x16740ed40338482 0x8060f486f283b7)) (q (w 0x27f2124c5871101 0x58c39c42ef801a 0x58c3a1434d8fc2 0x35bc3f343959022) (w 0x9160bc8244881b 0x641a3871914c5 0x29bc3d08d2288df 0xc2427e8df289cf))) (q (q (w 0x26dc27585ed041a 0x1a8e0cc85eb09ce 0x210c43086e910b1 0x159c358c83510d2) (w 0x6413683ef0456 0x1ca437b896d07be 0x161c00680190dae 0x834184824b0a86)) (q (w 0x139c4db84eb0bda 0x275c35181990bd6 0x139c27e89b709d6 0x83418485eb0332) (w 0x26a41f144e78bda 0x171c0408c4119c6 0x266c48a8bc50722 0x8b42b285191ace))))) (q (q (q (q (w 0x1bdc4b683e10d62 0x3400c86d70e52 0x84c10885e5095e 0xc24125801b01f6) (w 0x13042a1820d061a 0x266a108c4e709aa 0x8444f08aa308a2 0xc34266841b14de)) (q (w 0x139c260820d16da 0x84627384cd13be 0x14cc1c781f50255 0x55c46182b50b9e) (w 0x6c34184c109e6 0x92c37b826d0d62 0x2a8c16d85f50dae 0x277c0ca855714ea))) (q (q (w 0x139c26684c10b0e 0x17a43d0800d0032 0x29bc0cc821117b2 0x29d455182da83eb) (w 0x1e840fa8ddd0092 0x6641088bd90bd2 0x12627384c114de 0x8342f684d50731)) (q (w 0x32043878ac30d5e 0x14c44ec41f58092 0x1fc1234211832a 0x2140fc420f841e) (w 0xa410889df041e 0x13340fa82b111a2 0x2a2c45984d509a2 0x6426241f9801a)))) (q (q (q (w 0x7d426a84c10932 0x7e60fc80ad001a 0xb343bd800d0efd 0x25243d1420f8586) (w 0x1d4a108c3fd16be 0x9ac4e8420f841e 0x182a109c30b061a 0xadc15d89631aaa)) (q (w 0xb6e05f8cce848f 0xe661d883bb0a75 0xec60e481bf0a25 0x22a433c82970e21) (w 0xc640f481cf113e 0xf8646f85ca852f 0xf8e40184f91001 0x22f2228cbef0fd9))) (q (q (w 0x2a4c40f44c583d2 0x150c440858706fe 0x33441c544e78a8a 0x204c27385990d1a) (w 0x1b5c365888f101a 0x2204460851b0032 0x139e2a385450a92 0x207c2a188e50bcd)) (q (w 0x139c21184290926 0x643c989470a8a 0x108e40a88810b0e 0x3352249c6150c99) (w 0x146c6c244e787de 0x14c63d0863c89fb 0x155e40c81630e95 0x166624283eb09d9)))))))) (q (q (q (q (q (q (w 0x17961fe89c107a9 0xf7c2af899307b9 0x7ac2a381148bcf 0x2dc452853b088e) (w 0x14ac1ee875f073e 0x443cf881307de 0xe1422686a9101e 0x146428d881d0fba)) (q (w 0xa4453819d0716 0x13e400c87291372 0x3440b88191036 0x110446385c68053) (w 0x146c40e802908be 0x6741c587dd0a32 0x205c27c8819101e 0x6439488a71036))) (q (q (w 0xe744904029801a 0x20441f78027003e 0x15c412583fd0566 0x13e42e3858704da) (w 0x3440d8815102e 0x1c042cd457188be 0x7ec1cf8613146a 0x28441f68bdb07ba)) (q (w 0x161c14184270c3e 0xdac22087fb0aee 0x14641c585110342 0x204c2d989550ae2) (w 0x13e440c87c90f3e 0x229c40d8815102e 0x1e4c4c687291372 0x68622f800d0032)))) (q (q (q (w 0x20742328d050ebd 0x686006845f0342 0x2b45af88e50bd5 0x161c2c482b1103e) (w 0x20544608895056a 0x206c0e787051032 0x11060068019101e 0xacc16e820b18cd)) (q (w 0x343e482b115ea 0x224c51a8c1c8417 0x2d7c4cb83dd073e 0xfbc10580ad004e) (w 0xa40d08441103a 0x113439486a91372 0x205c40a881909f2 0x242400c881b0f92))) (q (q (w 0x108a014c00d101e 0x14fc26b881d08ca 0xf74362839f0efe 0xfbc06480270ebe) (w 0x1fdc40b81e91032 0x26e4226861b0f92 0x68600680190e52 0x20443bf816f1859)) (q (w 0x260c07d84e30202 0x205c0d082b30496 0x343fb80190f92 0x686006880f0362) (w 0x29a440f81f90bd9 0x150c2a2816f02ea 0x88429f80850102 0x7a439488a91372))))) (q (q (q (q (w 0x6c1cf88171032 0x6840ce802113ca 0x6c43fb801907de 0x344848029001a) (w 0xfbc0b78a908053 0x7e60068d068343 0xa4105cd070035 0x151442f4029801a)) (q (w 0xe92159c53f114a 0x141c1da820716f2 0x25ac1948786840f 0x81c29e850309f2) (w 0x22a4020817f037e 0x1ca44dc85f50ca6 0xedc03b41bf850a 0x71c4e283a50e8e))) (q (q (w 0x18444c5869b0762 0x15cc2bb85090802 0x14e40f583090496 0x229c0df818103be) (w 0xa143c9898d0e52 0x33041ad867705d6 0x10045a9407787a6 0xec40ef898b0612)) (q (w 0x1ca445384f9114a 0x1d1c0dfc793131a 0x338c66080670e7e 0x249c33b82eb050a) (w 0x47c67183d300ee 0x1de39489b9091a 0xd7c4b581bf1981 0xd040fd8ce30a0e)))) (q (q (q (w 0xc340ef81f70a7e 0xa541758677050a 0x24a42fa86530036 0x3400c87291372) (w 0x12a40ee813e837f 0x6fc0ab86250986 0xa5403b8aa7073e 0x1f5431180110032)) (q (w 0x6c400680290036 0x32e4014801b1396 0x10f42e640778036 0x32401682df01ee) (w 0x13b433f84a881ef 0x55c08f81bf8986 0xb402a41c78362 0x55c0e38499164a))) (q (q (w 0x1dc1f781b1001a 0x6c15a8d6c838f 0x236400f82b10bea 0x3400c802d005e) (w 0x14ec2af8510805f 0x1da20eec4f914ee 0x772103c8310d56 0x73c37382b303c6)) (q (w 0x77639489b9114e 0xac641986ab0ed5 0xace41b86ab0edd 0x107c10382b103ba) (w 0x128407d84eb0916 0x64226861b061a 0x776116839f001a 0xe2a194cdeb14d9)))))) (q (q (q (q (q (w 0x940fd8a770bce 0xdac20f802b033a 0x73c37381dd0916 0x8b439489b9114e) (w 0x13e430b84a109d6 0x3ec10382b10566 0x64226861b061a 0x13ac3d081b1001a)) (q (w 0x185c45782850942 0x8644524025856a 0x22dc434885910c2 0xbc30b839f004a) (w 0x17d43418d6b056a 0x9600680190362 0x186c056828f0619 0x7760068019089a))) (q (q (w 0x13e41c58a350cd1 0x3ec10382b10566 0x92c3378b07061a 0xddc015819d055e) (w 0x77430b8025073e 0x6c6b582b50652 0x186c017805502ea 0x229c2fa8683089a)) (q (w 0x1e4c4c687291372 0x960d8800d0032 0x9408f816f037d 0x1dc1f781b1164a) (w 0xc32012c1c70052 0x9c30b402f8652 0xc012407787ba 0x156c2f64025800a)))) (q (q (q (w 0x9426484c103ea 0x316441740258362 0x1424281883d10a2 0x1d4428d88c4837f) (w 0x71e0b1874f0e8e 0x7766a4873709dd 0x81e0ab81fb9a96 0x13bc1e8843713bd)) (q (w 0x71c56481f50e16 0xd142ab8625040e 0x1a0c373870502ae 0x33542fa81cf05d6) (w 0x14014800d0032 0x71e00d82b50006 0x19c3a386e90e91 0x263400d8ce5197a))) (q (q (w 0x9400680190f26 0x81e0d8801b1982 0x71c103824b152d 0x21641328768838f) (w 0x161c5f9420790ba 0xf6c3e185bf0092 0x81c0e78705059a 0x3400c85f50d06)) (q (w 0x12600180050052 0x21bc4238c750ee1 0x162c47542659072 0x301444a836d0776) (w 0x36606c822d1162 0x1d8c3b0876f0eda 0x1bc13280490eca 0x1c1437387d50d52))))) (q (q (q (w 0x1e4c4c681bf039e 0x17d43418207038e 0xa40068019004a 0x23aa024c003000a) (w 0x8b44588c050776 0x1d843b6846308c2 0xb340b642658ec6 0x15da0b6c26508ca)) (q (w 0x42c5c480010a1e 0xa1416480e1007a 0x8b445788c30d56 0x1ef43b8886b07fa) (w 0x20e4415886f108e 0xa54103804902da 0xc00280290022 0x1aa430d806f05ea))) (w 0x17d432986830faa 0x26340df81cf0dce 0x9400680190f26 0x49838e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,1581239),(7,657604719695413264),(12,1572993),(13,46),(17,9335043359741414219832),(18,986405978689167495),(20,963870935370252352),(23,7674687792465619009672),(24,40212879281571180919325734689263722610),(25,64080743203950447631270033),(27,11437801047360073637938),(36,5030636809369059645100501466734624),(38,139104932790472),(42,62871669612204502599942280),(46,1414190210337841178),(47,1139547609419358381),(54,19948973277228446670471174),(56,986407079811612870),(59,936859785516998791),(60,14362001441),(61,1139529467410391213),(62,53198934889711963091337350),(85,65288635807717673672032392),(88,139104932815061),(103,968374535333167216),(107,117659959230615),(108,2305148694995743031956417392027292113755690357095802462224),(111,6641625096038930120737),(113,9298280542512569057480),(114,5756032738067560767504),(116,114852565058373786924490781),(117,616567589962103741432240218263),(119,1089990971020722311),(120,1612413468081176614),(121,563013732679901244),(123,616564265231609832570635821191),(124,1135040155125219384),(130,76473745411448850015985837),(137,122407096840672632358789126),(138,2332724718724998253256490438705158),(139,842259452384034928),(146,102265051635847),(148,60755865077534504210538554),(149,981899081667887242),(150,119859250946183),(152,114362900807833),(153,13577366650333239771216),(155,11275657350),(156,14362787926),(157,54407565547911714012545164),(160,157240296472602),(167,76473708765659781815255213),(168,14362820694),(169,1116998272919207993),(170,157232310468630),(190,80273610948643),(195,828762946549137542),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,16980123805),(200,14905419600110310195234),(201,119859250954267),(205,34458149440700618375446546),(208,14295474321),(212,2089335797133173826439968242941962),(214,10846928735012546469894),(215,10847144907794660253719),(216,16308986039),(218,777482566437148365988521435162),(219,9150454350406514384912),(220,9335155995366663626897),(222,16980541617),(223,1666464917665529957),(224,118208238690449),(227,963873136876585095),(229,9150548914452743004207),(230,85771571511329),(231,3383424),(232,1090001416650145997),(237,1139547611231617193),(238,136903224721565),(243,11585037196439035723823),(246,11585037196439035527179),(247,1094495670428688586),(248,10994736874783114616842),(249,10994736881380184383498),(250,139100771770541),(251,11544125578),(252,100614978142255),(253,16711418013),(256,4722848401019082498074),(261,12886081600),(263,702645112874147868),(264,284754017687192385712879280150),(265,1094480824873779354),(277,9664208945),(280,64474048483590812123112580156039102481),(284,12953518237),(286,2271877479334687806636249575604240),(289,12886384817),(290,869292046405664929),(291,64473683330876377718920003313610309666),(292,1103448436743397464),(302,11289668611578937106450),(303,11289920813158069854226),(304,282270278373146871828672757766),(306,500931204039734537095778170192480367214608),(307,133605092892822),(310,1089976670725079090),(314,950361788171845811),(315,1089973376620331187),(316,1089971177462849682),(317,1103514962096447634),(331,316950432936816305724792897583),(340,55617339787097661344317466),(341,824256598410469415),(348,1441187618913386528),(360,2028399433919380983149711151349784),(361,1414163272303001629),(362,1139547607204798632),(363,16644178040),(364,4611951758295341178902),(365,11437373171306787553299),(368,136902151151792),(370,8929093428119875035250),(373,576496490189815840),(375,1116998822540869784),(382,7505387856700126030729720984199195),(387,120407261913233),(398,85772108693537),(404,936842740469153928),(409,2515266397298923014271456770277404),(413,52174511276858908223245567086349860904),(415,16241279009),(416,576519582752784426),(417,12765664863547799822362),(422,864791193677381665),(423,869295894763405457),(432,14630912090),(440,1468220762355195910),(441,1468229558448218118),(444,136903627563143),(451,684613670927802423),(453,13208386729564038815782),(458,981890281547448353),(460,1630361895557537869),(466,1486237360156401674),(472,1612345298024603689),(479,16644055165),(483,986403230916870298),(484,297137347494756763937762803746),(485,112710680551572),(487,1253521),(489,85771571175457),(490,1558296054712647739),(496,75264635376617605148655798),(497,102262299713594),(504,13758603409),(516,133055538454729),(518,981886985562406939),(520,139102785298641),(521,133605092679827),(537,8154420235271450837128),(538,9335156016261411594400),(546,1540279456911474758),(547,1540279456911474710),(548,103371201177185291808202822),(549,1562796904956870678),(550,3506304),(552,100063276458038),(558,282280554095039643588122443799),(563,1089991520709730443),(564,562985691509030944),(565,981890282352754721),(566,136903762043084),(567,792356585627828898119075356704),(571,1121529362753708233),(572,3481903),(574,10552519497145680920598),(575,14765203601),(576,136903761952921),(580,9298280542513307295960),(583,1094495120471548105),(585,121510732963985),(586,1558296054712647706),(587,1558296054712582170),(588,105563586494497),(589,1558295504352788506),(595,990912328639291546),(603,85772108046369),(604,13556654151),(605,247616118703174372530829410332),(610,91277847448039477437923375),(612,1139543761330290893),(619,16711393425),(620,1121499123901980838),(622,856757874586225719177231654945),(623,12483428410),(624,8965694149300729634845),(627,114911850405935),(635,118760746262673),(637,194620672491619),(638,886401642377635721902182293551),(639,227),(640,16443531443),(646,11437526317883373985814),(658,118210050842771),(659,139102919458976),(660,7627077366491404415415201427030088),(661,136904768413849),(662,891425031574052344718489354278),(663,13577380161132188737607),(664,1139547611231518904),(667,63145347830456800377835441619514777626),(672,105563586117665),(681,277331515939561726010775109666),(682,13429788193594314162220),(683,105562780860449),(686,576496490458316832),(700,1378133375638200343),(705,1121499123834757255),(713,120411020337305),(715,7545373322991838050063339166851124),(716,120959769247897),(717,13724936103172250435636),(721,16980533461),(722,16980533429),(726,12953198641),(727,111225787599529898595065903),(736,102816619380883),(740,136349106577455),(748,8929174493463661691014),(750,136903157883037),(754,36574249208860685067837495),(759,6863013036624933077107),(761,16913465473),(762,3539072),(767,11806461178465904492561),(768,96718677764131256539545629),(769,14351864145614343323654),(770,4612194960923368480800),(771,14499438098204019736582),(772,14647012050793696149510),(773,14315123789751604543522),(774,2312442300355490579888528234397714),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,13490135185),(779,7674755362955254218887),(780,2066283055127843782678),(781,3514655),(782,3547451),(783,136905573990600),(784,9150454355355390812312),(786,105563586428961),(787,1139531116342124698),(788,3383583),(790,139104933011666),(791,1121530462063755417),(792,576510784042172438),(793,14499591230488700059682),(794,96718788444595699669467183),(795,14794739135668052885538),(796,3187043),(797,3187015),(798,1139547611231617208),(799,10884029392041627942946),(801,842273747645841542),(802,3186987),(803,52174349017582079009859655311515041832),(805,2066283055127843782681),(806,14832853192),(807,16711360657),(808,1396217593001721878),(809,3547439),(810,139104932790485),(811,282280554095039643588122443794),(814,2028404384168011874736454016098322),(815,139103053750487),(816,9335169515515353694236),(817,864776897878794299),(818,1121502421430042769),(819,3547447),(820,1135043453861634153),(821,1094498968963309715),(822,16980533457),(823,9298280542510085726375),(824,139104060121269),(825,14020088512500852293692),(826,106115221553297),(827,576496490458251296),(829,1135012669683630113),(830,16980025523),(832,1139547611231699154),(833,3547457),(834,14647165200672710262850),(835,138551351017521),(836,3285347),(837,3285353),(838,14942313105852063088706),(839,15052993570294320398402),(840,80273610948709),(842,1837515931799576582),(843,757653760826863226768471777298),(846,309519165923766780676683456544),(848,819734300173066256),(850,3449175),(851,1540297598853333017),(852,3514711),(853,1288077326546059289),(854,7969961829223347151000),(856,13651680605516021497906),(857,73144734966614030121558048),(858,3514715),(860,1121523864993988761),(861,80273610948710),(862,118211459940505),(863,80273610948720),(864,702641815480746012),(865,14765531281),(867,14564384972),(868,1558314196654506013),(869,3449191),(870,139104932724896),(873,100063074705447),(875,3440768),(876,3416427),(877,544971292731113504),(878,1288061931168702486),(881,307042983687456028022492430370),(882,80273610948714),(885,9335169528157993091224),(886,563012083009585200),(887,11806479192865622130720),(888,981887535050621074),(889,576493741612023834),(891,3449203),(892,1932092074401251350),(897,1089976667638071334),(899,576511335945879578),(900,7708172398800220013494626989596701),(901,14765654049),(902,1116991675178483841),(903,133603213631627),(904,11806479192865622130736),(905,1288077325875019802),(907,1950089428668301334),(908,11806425149670160719904),(909,68723839205405),(910,15828270287828104183920),(911,563016481593032760),(912,133605831188693),(913,576493741612089370),(914,96718234826095207838384153),(915,576491542320398358),(916,3473536),(917,576527280542253112),(918,4192710258614144095408718211193115768867061794),(922,576509136654090295),(928,37783396497502685851615297),(939,684627416971264024),(940,8117553796211801292946),(955,122408203798455938494070850),(969,3408000),(970,576493191252230170),(972,819735405792378934),(974,837749804301860922),(976,16711885004),(978,2312442299146564760276648040136722),(979,2312442301262406305528384630046738),(980,120409074098323),(981,911182206373958753625257640016),(983,118761685704839),(985,16376553682),(987,138550881648769),(989,7627097171416228316220263823319101),(991,70370891874326),(994,2150183023526277184971203076702218),(995,118210788794518),(998,3383488),(999,562985691509047338),(1000,79171682705455),(1001,133605830647955),(1002,3506368),(1003,16980582560),(1005,563012083009781840),(1006,4722884455657577693222),(1010,1089987120515678387),(1021,576524531696156754),(1046,9150449853955188408377),(1082,1094495120471548102),(1083,120960977551387),(1084,4722659249284238802973),(1085,196819561537603),(1086,196819561537571),(1087,14832836817),(1088,544999334170386520),(1089,1116992773347090489),(1090,9664512047),(1091,1288059731944095769),(1092,563016481593065532),(1093,1288079525166710806),(1094,12550815771),(1096,601692661014597148005957599258),(1097,136903896277195),(1098,13872496542763753201752),(1099,119859250511899),(1100,28455182449),(1101,38690090808156164995727385),(1102,563012083009732650),(1103,4722848401019082522671),(1104,21270183481367067735327128900281384994),(1105,3383611),(1106,4722884455657577725994),(1107,3481959),(1108,576487143736950822),(1109,563013732679901276),(1110,4464621008333423632416),(1111,508942496047685664),(1112,544997684231667760),(1113,1116998273120706712),(1114,4722884429816101527578),(1115,96723363592960381469196320),(1116,14228791441),(1117,3547423),(1118,11142297321521979711530),(1119,12550619179),(1120,544997684231733304),(1121,11806425149669892284448),(1124,86446239720610822038487062),(1125,11806479223652350337056),(1126,1094477525801844870),(1127,11437526296992653131814),(1129,9298276039463032791218),(1130,1288061930967343126),(1131,4722659247634904252433),(1133,118211594076295),(1134,3247018808625516986390),(1136,139104596893867),(1137,316932297315501115712523730970),(1138,995401079087382592),(1139,16241524850),(1140,1540340479806816278),(1141,30226244908203468663570448),(1142,1139547611231568050),(1143,869297544836251801),(1144,114362699481241),(1145,963850593868234838),(1146,102816753819802),(1147,3449143),(1148,576509136654090262),(1149,563009333223759931),(1150,7084252354570109820987),(1151,864770297587572761),(1152,3416379),(1153,28723617905),(1154,4612208486017445404701),(1155,1134987379708313724),(1156,864771402066083904),(1157,986403780672577675),(1158,14832853201),(1159,16980582609),(1160,119307750318233),(1161,16979853465),(1162,16980353224),(1163,1139531664957218976),(1164,123617277192009961460531234),(1165,139102919434394),(1166,777502514082242013876017578031),(1167,100617260548230),(1169,576524531696025650),(1170,9150404801458388541468),(1173,10552375365460568571926),(1174,1288079524898250777),(1175,85772108431393),(1176,16979796113),(1177,139103053766856),(1178,3416445),(1179,316949224232528772159135596569),(1180,14315123807345938333762),(1181,16980582581),(1182,74960522101592658541912216),(1183,1558357077675171922),(1184,824241204979908742),(1185,508942495779250208),(1186,1139547611231699122),(1187,3416411),(1189,1139547611231748312),(1190,17),(1191,891425033308082321392344514600),(1192,12953518233),(1193,139104933011633),(1194,1121515066753458342),(1195,1121497474433179815),(1196,120960977617035),(1197,1135009371148263485),(1198,128107534418070),(1199,117657945956491),(1200,837755299443515453),(1201,117269494144196338226946082),(1202,1134992875118403645),(1203,11142090152090762821673),(1204,13208413754460270542886),(1205,411078048925822023393198867443441444667426),(1206,3481969),(1207,599221316474133020535635976306),(1208,1089973926376087722),(1209,139104530170072),(1210,1116994424628682904),(1211,2351232),(1212,12416630951),(1213,120960776151197),(1214,981884780365078567),(1215,20771641885506027784754795814830170146),(1217,4722848400468722704410),(1218,7627097208897392872371151748735037),(1220,1427393350175690777636576004053539818221813778),(1221,2170465435547780508135207559380998),(1222,3416435),(1223,136349106577424),(1224,1116998267818156087),(1226,828762947891413043),(1228,13651153631026661179442),(1229,121509995135131),(1230,12215189671),(1231,136351925076011),(1232,13960265803),(1233,13208332681418425950255),(1235,792356585627828932756778647584),(1236,4722884447410435317786),(1237,86445280354781865947168793),(1238,2292159893169690539688289613660178),(1239,1292583126337929242),(1240,59822521210098784730594229708680224808),(1241,16980344949),(1242,1139531116342493384),(1243,1117027414004408500),(1244,3481963),(1245,4722911482202137485337),(1247,139103053635722),(1249,120411020394656),(1251,14698610848),(1252,1139547609688015048),(1253,79169199677487),(1254,14020088508102268911676),(1255,98967590625448),(1256,106114953076896),(1257,139102986608851),(1258,14430052502),(1260,9335097457919906816136),(1261,1094495120404332698),(1262,13577366650333239574576),(1263,1736913),(1265,981870486713802769),(1267,63229435666531),(1268,7084387452663326171179),(1269,9298280542513307254996),(1270,972895731106144403),(1271,117270416639030957860732957),(1272,105560834596928),(1273,11806492703664504242205),(1274,85769423691809),(1275,14765719764),(1276,3408064),(1277,118761685926048),(1278,9150454355355659141272),(1279,1121499123901980711),(1280,14497194144),(1281,1117010369090683032),(1282,139104597221548),(1283,1486308278656393226),(1284,14765596832),(1285,990912329109119178),(1287,11437823583498474553399),(1289,1094495120471548054),(1290,1094498968963555482),(1291,16980541659),(1292,118211594494102),(1293,100065222246447),(1294,12214992950),(1295,9150422813657874776121),(1296,120410617782426),(1297,1288077324331466777),(1298,1094498968694907027),(1299,119859250593819),(1300,120960037953681),(1301,104580127014836859749089308),(1302,1116998271174115361),(1303,136903627784342),(1304,576490992228941846),(1305,282270278373169389826809610246),(1306,13356005721448725102666),(1307,12550815916),(1308,4612208498113751031867),(1309,14564294809),(1310,900821639964467334),(1311,1099011914909311159),(1312,4722884429266077171738),(1313,11142342363015744405542),(1314,9150269686871960772624),(1315,1000285777286429109445917474850),(1316,1089977223501201455),(1317,136902620717201),(1318,12550840498),(1319,111228886720091576624226321),(1320,14765719633),(1321,16980123801),(1322,136905573966024),(1323,106114885968032),(1324,14832697501),(1325,51509897194785923004818461721001803782),(1326,139102986543307),(1327,118761685926023),(1328,118761216082077),(1329,1116998272918880313),(1330,7583834161),(1331,109413756493959),(1333,136905573982408),(1335,16980222125),(1336,101167352135848),(1337,7305743912039919829127),(1338,1103514964244193426),(1340,96718677800160054364004384),(1341,13208413754460270772294),(1342,1396163716999209010),(1343,9664593967),(1344,869297544366391441),(1345,15638003879),(1346,9298280542510085734567),(1347,1121496924475826311),(1348,6490985157319089344654892337651744),(1349,139104933011692),(1350,9298276039463033012434),(1351,12953321529),(1354,96718788228419618550841369),(1356,1134992876326101017),(1357,1558361477936275485),(1358,9187568539678109270162),(1359,9003105606939157643476),(1360,138548129792047),(1362,122105197422654854925770786),(1363,8929210537655118545042),(1364,2957639),(1365,116011027546259),(1366,1000293334364073784938147889181),(1367,100062403944471),(1368,120410483171473),(1369,1121514518809354390),(1370,1288077323928805393),(1371,145657470096019569166547312004427082432546),(1372,1288079527045734425),(1373,819754099772031030),(1374,120409073991837),(1375,13577920631020624199728),(1376,648588719448096800),(1378,986402678342099089),(1379,9187343327807212232737),(1380,1139532212498202657),(1381,13577920636516303372336),(1383,8929206035155875692742),(1384,1139544311555875029),(1385,972895730301067417),(1388,133605831155925),(1389,1630361895557636173),(1390,12953518113),(1391,114852565094406983399596124),(1394,8929215044004330766538),(1395,96718677800186443045756969),(1396,14161502355),(1406,11806479192865622065184),(1407,85771571027996),(1408,139104932823221),(1409,1089973926376145066),(1410,981904030141407378),(1411,13651725658006848667698),(1419,130306826453197),(1422,14765260945),(1428,106114214731921),(1429,1121523865061097589),(1430,1089990971088363721),(1431,123616834470152191827386402),(1432,13208413748962376736809),(1434,487304290122605574901487157182466651111458),(1438,2434178864865653283477311055216692),(1439,121510599155912),(1440,106115020095641),(1441,869297543158374545),(1442,106114483224721),(1444,1121529913046376658),(1445,1121529913046393045),(1450,133603213394067),(1452,1139547061408399532),(1453,139104933011676),(1454,10537345169),(1455,12618090910408166268950),(1459,1094493471136882835),(1460,1094477524124123270),(1461,601707171482019217629267410998),(1462,12550750355),(1463,94905289007702009469853725),(1464,869296444452053046),(1465,118211460284551),(1467,1103514961828012178),(1473,8966135548799832473746),(1474,1094498968963571890),(1475,1094498968963571893),(1476,3367548648892260790728930442054176270729756678),(1477,73450582456316567458594962),(1482,11031603344631304355874),(1485,11437499272096421175334),(1486,29922832695026112912244742),(1488,6369444173129812637842476311650351),(1489,9187451444437859106966),(1496,11585118260682304167978),(1497,14832771229),(1498,121510531694749),(1508,1540279456911474743),(1509,102265051283483),(1513,1089970077414260850),(1515,133055739748507),(1516,1139547061408858292),(1518,995415378779332754),(1519,139104596877450),(1523,8929066406522781909138),(1525,9298248963432396005392),(1526,9298140916629864972444),(1529,16980541612),(1531,1135026966354985116),(1533,14765260889),(1534,10738180185),(1535,7969961829223346929810),(1536,136905573728423),(1537,13577348635934797389872),(1538,111225640025577860217970735),(1539,136902151110825),(1540,990912328639144093),(1541,9187460452737296728210),(1542,13355929156955920621615),(1545,9150548930945954291766),(1549,134704335896755),(1552,16309174450),(1553,8929061902373466046630),(1554,16711688345),(1557,7121262966551994310710),(1558,120407261946010),(1559,120960843440288),(1560,118211460300960),(1561,121510733488343),(1562,9298276039463032750258),(1564,8929061902373466046632),(1566,896344757853309730557782392874),(1567,14462490573459618586630),(1569,136347026014313),(1571,9298122849998177460310),(1575,102816283811987),(1576,16980476123),(1577,968375087236792473),(1581,12953518225),(1585,117657945169943),(1590,136903963312332),(1592,9150404784419448447030),(1593,136903225057464),(1596,113643749955257346237980728),(1597,1099011914909573335),(1598,1094495120471548039),(1601,1094477526137757831),(1602,9335169527059689398427),(1603,103367622207080622914215958),(1604,114362766925959),(1607,2028374673607142817089751238328326),(1608,120410617364555),(1609,968375087236694151),(1611,106115221553305),(1612,11437499272096421175318),(1613,1094495120404078731),(1618,100065222516759),(1620,837769589873303595),(1622,963872585039691799),(1623,117659959230487),(1624,684577383084515351),(1625,810742502202146832),(1627,102264245534767),(1628,9664544815),(1630,119856431841327),(1631,1116992771199459367),(1632,133050571571247),(1633,136349106503727),(1634,1094495120403939478),(1636,1396163716999208998),(1641,1823994136123162642),(1642,105562780344367),(1643,105565532856492),(1645,109412398870107956040917039),(1646,83569729347617),(1651,747805852612901954708832616486),(1653,6863017558368784269427),(1656,1914089222441812010),(1657,14351864159359312551942),(1658,136905573728409),(1660,14496825489),(1662,120960239370393),(1663,247607957531410640065261748242),(1664,118757994504337),(1667,105562780467247),(1670,1121529912375124149),(1671,14351864157160289263626),(1672,14564335769),(1673,14765260953),(1674,120407261946009),(1675,120959970574489),(1676,16979828889),(1677,921139219441970303187357696050),(1679,117108727062668),(1682,12953493657),(1683,13872496542763753201720),(1685,8043622688235273388188),(1687,1139528366422409239),(1688,121510733488281),(1690,11437526291494759424041),(1693,977398780575268887),(1694,136902151151776),(1695,136899936362641),(1696,136903896277152),(1697,136903896080529),(1699,136903157973152),(1702,4125806661722910743014263376384913609589063714),(1703,8929066404873380454572),(1704,139104933011634),(1705,9150404794861318774800),(1709,119857237327899),(1714,7674624745370176069768),(1715,119857237680263),(1720,657604719695413295),(1722,7674566196924947456136),(1723,133603213615258),(1726,139104060399773),(1728,33853022344527157685223464),(1730,108203104088588605979025455),(1732,113648177466575609580175416),(1734,102262097961003),(1735,12148154512),(1736,9150548945242827260056),(1738,981883686357368922),(1739,106114483200145),(1740,1117012566838542363),(1741,102816418201768),(1743,869293696008462448),(1746,9298276039463033053394),(1748,1135026965348057115),(1753,1135009369000632363),(1754,1116958686003912803),(1762,1000289707586574404256400736290),(1763,130304007536784),(1765,76171514204243722117767348),(1774,12550594707),(1778,130304208887976),(1781,11879669898),(1789,837748698682466331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x362070c1610ee1 0x1d943b0876d04ca 0xcfc66e80e102c2 0x26340df804900f2) (w 0x1e4c35486e70e0a 0x3400c87d5039e 0x1bc00180050052 0x940d8801b038e)) (q (w 0x3da024c1c7079e 0xfa445c85330902 0xb42c1832907da 0x5a46b240d98006) (w 0x169c18688b9024e 0x364003866f1802 0x320c26c82af04c6 0x14064802d05be))) (q (q (w 0x160c0e380250006 0x266c52e40078092 0x22e41ee802f075a 0xc3378c010b4e) (w 0x320c0128a67038e 0x160c53884d90042 0x230c35840218092 0x26342fa86830496)) (q (w 0x9bc00680190f26 0x55c69f8498805f 0xbc00d40d9801a 0x9400180050052) (w 0xad40e3800701b2 0x20d2012c0490042 0x186c116876d0d56 0xc2c07d87d505d6)))) (q (q (q (w 0x14014800d0032 0xad401280070006 0x1c06c801b0042 0x1e52003c1c70092) (w 0x11a46d988490222 0x9665687be8043 0x2a544b18cf30d55 0x209c42787b5100a)) (q (w 0x186c341822d0eda 0x643ea85f505d6 0xbe00d8011001a 0x1aac3b64049856a) (w 0xf0426d40d9944e 0x185c27984eb02d6 0x9ec3408b4913be 0x121c54385011836))) (q (q (w 0x1406482df19ea 0x13ac1e083ac81ef 0x71e4ef800302db 0x256c0c987230049) (w 0xf1427881570286 0x71c24187a1167e 0x4b400680190496 0x3dc05480030052)) (q (w 0x30844ef8077000a 0x167c20b85a10b3a 0x55c0174025800a 0x9415a85c509e6) (w 0xa407b859f13be 0x960a88003000a 0x2a600284170f66 0x94054836514a9))))) (q (q (q (q (w 0x64c26b88c8804b 0x643ea87bf0c36 0xb5412580208153 0x308c156822d032e) (w 0xbc30d82b501b2 0xa400680190faa 0x6c0a88003000a 0x29c44ab8c388043)) (q (w 0x8401781b3056a 0xc002802901ee 0x2a2010c02502a2 0x3dc0068021195a) (w 0x7ec24c40218036 0x34010802582ae 0x1262010c37901ee 0x641a48157158a))) (q (q (w 0x130448d8c6c805f 0xfbc092802f12b6 0x1da017c3ef1562 0x13ac17582b51126) (w 0x1c01080190e16 0xc00283790052 0xad46e540a9801a 0x55c2cf85ab05d6)) (q (w 0xda448784ef0c3e 0xfac00680190f42 0xd2207bc90d07ce 0x1304261895b07a6) (w 0x1a0c01780f70152 0xc00280290bea 0x1c00680190042 0x1784343402f86f2)))) (q (q (q (w 0x157415a85cb0b0e 0x73c38a84f302ae 0x12bc017800d0032 0x1401484c112b6) (w 0x1c01084c30006 0x8425f87a106f2 0x1da054c379000e 0x55c24388930092)) (q (w 0x54405484f109d6 0x8400180050052 0x8aa010c379000e 0xa4017802107de) (w 0x86001800506f2 0xbe1a582210429 0x12600680190be9 0x189203bc0d111b5))) (q (q (w 0x34054c499079e 0x24240ae86c081ef 0x4b630a89c2824b 0x297a0a1c70f12b5) (w 0x15842ef41b39b4a 0x277c27941c7868a 0x1624455878883f7 0x19c3bc42078f1e)) (q (w 0x1cc210ac1750e62 0x176c23f84f1149e 0x17f40e786e7095e 0x3cc3c4422b842a) (w 0x1e3c2c482070456 0x1eac2a287888457 0x117c1ef871f056a 0x1b9c25784ef09e2)))))) (q (q (q (q (q (w 0x1dfc10a85fd039e 0x81e3c782070456 0x81c1078c790f0d 0x16242fe81cf0e0a) (w 0x22f40cd42078f1e 0x8944d6419b83d2 0x1bc20cdccdb0336 0x1f8c4c442159556)) (q (w 0x60404582990fd2 0x1c8c3df823504fe 0xc64234855d0de6 0x181448442258bf6) (w 0x165a115c9070d7e 0x1f3c597856d0e02 0x26e42a28bb10a7a 0x3cc2fa861d1132))) (q (q (w 0x51c14f42658632 0xadc12686ef0e46 0xc642fa86670d06 0x15b459e8564828f) (w 0x2ec429e87cf04ca 0x187444c89b912da 0xc6407984290bea 0x9962a288fb0772)) (q (w 0xee41328389156d 0x1c4437685650576 0x17d4341889912da 0x23ec18c80f30852) (w 0x20ac3de8a650a8a 0x202443283bf10a6 0x51e40483bf028e 0x1960aa806519e5)))) (q (q (q (w 0x28120e0c16f0381 0x22e40dc8d1f00ae 0x135402bc4f107e2 0x5cc5a282e48373) (w 0x9941a7803084cb 0xd3c4b7403182e6 0x2f4c17389fc84cb 0x5e41328b45001a)) (q (w 0x9a404b88e70062 0x29241a940318136 0xc413c828b0fb2 0xb941a94031801a) (w 0x19c3a68173168a 0x34f44e840978fb2 0xc444687be84cb 0xcfc00687f1016a))) (q (q (w 0x21c2018c0970ede 0x17f42fc886f0fae 0x5e44348031012f 0xc63ec80670e9a) (w 0x25a134c11f0615 0x25e3ec88691492 0xd5411084c510b5 0x194c403800d0fe2)) (q (w 0x1f644318a490bea 0x1b0a018c0970062 0x27fc10f40978982 0x1f6418a81ff100e) (w 0x88c33b80311036 0x1ca423c881b0fb2 0xbaa137c0310032 0x1e3213dc2270592))))) (q (q (q (q (w 0x2bc3df80fd09ae 0x1a4035860b0c06 0xb143f8886f04de 0x9ec15a82bd059a) (w 0x20a442880670e9a 0x1dbc0b080190f72 0x1acc3ec80311036 0x643ec876f02c2)) (q (w 0x3302018c0311036 0xc601887d9079e 0x344a137c2c30541 0xa1c2ae428f82ee) (w 0xac6597891901e6 0x1efc2ae82f90e4d 0x4c2159c3350032 0x1194011413182ee))) (q (q (w 0xe7c17e42c9859a 0x151445f853c85bf 0x94c1fd857685cb 0x1b7c37086030d0a) (w 0x7142b085550dc6 0xe140208017040a 0x1ca4453838b1152 0xd041da8793131a)) (q (w 0x117c4dd41c589f2 0x12bc4f7867284a7 0x5c1fa84a90c06 0x1a9c07d80ff01fa) (w 0x22ec35482cf02aa 0x23e438f81590e2a 0x1dec0e785f5089a 0x1e5c3f187e90fce)))) (q (q (q (w 0x3fe006845f04a6 0x2202129c00d0dd5 0x2454167c45f1366 0x11cc3b8876d08e2) (w 0x19d439743298ed2 0x6c116822f0ebe 0x23042b282b50442 0x1b9c3b6851b0a8a)) (q (w 0xca43b985f7039e 0x1dc43b4876b08be 0x301400d422f88e6 0xcfe0e0872e8653) (w 0x1d4a1a2c58901e5 0xaa41a7c1c10202 0x1db41a4823b0e5e 0x29421bcc75f0032))) (q (q (w 0xcdc3a9856909aa 0x643b6822f062e 0xd3c45a43898ebe 0xde411d875b0e5e) (w 0x173c28c83890692 0x1d7c3b6822f056a 0x640e786e70cf2 0x1d4c11d833e8693)) (q (w 0x643b689f305d6 0x146c3b4434f8ebe 0x1dc40a983790712 0x1db41a782b50692) (w 0x640e786e70cf2 0xd3e26a84ee8693 0x8bc1a481570932 0x58c23443498062))))))) (q (q (q (q (q (q (w 0xde43ad43b78476 0x27cc08082b5116a 0x1cbc0e087530932 0xc640e78679076e) (w 0x643b683490ee6 0x15a21a4c0310ebe 0x1d721bcc5bd067a 0x58c19f43498692)) (q (w 0x1dc219fc75f0932 0xad431e83890a36 0x2bf438c834b0ee6 0x8b43e686790dce) (w 0xcfc3ae875f0032 0x1da4117876d0692 0x27343b5433f8036 0x12640aa862b126a))) (q (q (w 0x8bc50984c3015a 0x1ab21a4c4af0eda 0x6c4383889107ea 0x6411783490eca) (w 0xd263b984af067e 0x1154244838f01c5 0x2224383877107ea 0x12bc00c822f0eca)) (q (w 0x38e1a480310ee6 0x1dc405682b51745 0x8bc44487bf0aba 0x1264018875f0032) (w 0xd2407184c30c9a 0x6a071c773095e 0x1db42618499115e 0x27ac3b843498ebe)))) (q (q (q (w 0x133c567838f1112 0x1d94081875314b2 0x12bc11780310692 0x32221a4c0e30ee6) (w 0xfd448186b5127e 0x27540d8845501a6 0x1d941ba83eb16ce 0x1db411784c314b2)) (q (w 0xe263b984af067e 0x1d9443a83750c99 0xe2411787530206 0x1d4a071c0e30692) (w 0x1d7c071832d0712 0x130c52c8b2d0ee6 0x1dcc071832d0ea6 0x2cb2071c75f045e))) (q (q (w 0x38c2608915045e 0xc4df8b728693 0x2d9c4ea81b101a6 0x38c48a834907d6) (w 0x1cba071c33f045e 0x8bc275894d07de 0x5e467c40e381c6 0x8be071822f067f)) (q (w 0x8bc1a4c94d0e5d 0x34346f2830c845f 0x2d9c4ea80d31ace 0x13040068a8b03b6) (w 0x167427f83e08713 0x7a445043b9801a 0x93412a819a8777 0xeec32989b904ae))))) (q (q (q (q (w 0xc20cdc5f50e52 0x112c24a424d970a 0x359c01a89d906d6 0xefe26084af01f6) (w 0x1bec4ec86a911d1 0x92c0028575006a 0xff41df830b17ce 0x130400d8caf197a)) (q (w 0x170c174817102f2 0x161c2f68bd906a2 0x238410689d10412 0x3409c803112e2) (w 0x188201ac1950332 0x3447082090b3a 0x16742e487be8413 0x18b437542e9995e))) (q (q (w 0x3400d817905d2 0x2db42d1841701f6 0x82601a8209061a 0xd4c1aa810513f9) (w 0x1882082c199001a 0x342f68b5b1b8e 0x55c10442e9832a 0x5e417484c1020a)) (q (w 0x2aa082c035020a 0x4c448a8a3b072e 0x13045b68d6701b6 0x84c48b89d109aa) (w 0xd40cc800d02ee 0x2fca01ac10514de 0x173a055c0350b3a 0x301c0eb81d309ca)))) (q (q (q (w 0x2c0c4e880351b36 0x16a4082c0ab001a 0xd4c0bc8dc68413 0x4140cb828b06a2) (w 0x29a082c2090bd2 0xa4a04ac43b012a 0x13942e840a785c6 0x366c60381d303ae)) (q (w 0x99409a8095014e 0x824082830b0612 0xd451b4095806a 0x2ddc00481f6814f) (w 0x17ac5808b03014e 0xd400680ab012a 0x1a8449b8746812b 0x19c397874f131e))) (q (q (w 0x6c50e800d14fe 0x29e00680950272 0xd4c4fe829117e5 0xd400680a702f2) (w 0x2e43f74095812a 0x23bc4a840a78eda 0x1efa01ac035012a 0x245204acaff1bf6)) (q (w 0x11cc5818b5b0712 0xd40c78c251276 0x11d403d40ab801a 0x1d442fc874a80f7) (w 0x4d605a822e820b 0x19c0824209995e 0xba60bb822e8527 0xd4c3db823f0525)))))) (q (q (q (q (q (w 0x5e414943898032 0xe2600c8389072f 0x9dc1718c5b1b1d 0xefe00c800d12a6) (w 0x641e2c1790b91 0x1c3403381b687a3 0xf441a9828b03a6 0x6de1c48019077e)) (q (w 0xd4c4fe807b11dd 0xf1400c8035001a 0x1f94356407b8032 0x1ec4a98c2508e6) (w 0x6dc01a81bd051a 0x1ee1c48019001a 0x3413b814f1a9d 0x28ba0a7c28b0032))) (q (q (w 0x1f940a780351bba 0x64006827704f2 0x2ac1dc414f8516 0x2d6c54584e51bca) (w 0x640bc85c905ce 0xd541a8828b029e 0x62055c07b0032 0x6403d8355072e)) (q (w 0x40c30c407b8156 0x53e26084a88157 0x32ca0dbc8d30061 0x161401841bd80ce) (w 0xd440bb82f083a7 0x9de00c800d06aa 0xc2c378821513d9 0x25d462885c5006a)))) (q (q (q (w 0xc2451b820d11c2 0x85600c818f001a 0x9dc05885c513ed 0xd442608a170522) (w 0x5643ae40b18032 0x1edc1cb83528713 0x8fc2e443978032 0x640cc819504ee)) (q (w 0xd4c1228350847f 0x91600c870d0522 0x90600c82410b91 0x91412083c506a9) (w 0x642f9823f17e6 0xdac08888dc847f 0xf0c26483dd197a 0x4e465785ed0ab6))) (q (q (w 0x11cc27484e5196e 0x75c6a885cf08be 0xd440ab8179072e 0x346128a3706a6) (w 0x8fc00c82e700f6 0x19c3eb810483af 0xa4c49d81bc820b 0x75c11f801902f2)) (q (w 0x6f43eb823e837b 0x75c3db835283af 0x2d120dec1bd0032 0x75e00c829302f2) (w 0x41600c8b450209 0x64c39786a10c95 0x640068a1d00ce 0xd4415a82150162))))) (q (q (q (q (w 0x55c612818f032a 0x1ec00c810502f2 0x1ee11f81bd03ae 0x371c02f84e50bd9) (w 0x75c082817900f6 0x8fc00c81bd032a 0xc6c12883008033 0x1ee476803080bf)) (q (w 0x4e2058c13518c5 0x41622f847316be 0x25dc00cc0190035 0x17d20c7c713026b) (w 0x75e33381bd8032 0x207c40b83451031 0x198c4fa8676842b 0x8fe00c88051032))) (q (q (w 0x4b2120c47519f1 0x55c183412d890e 0x2042122c4990c4a 0x24c440f824509c2) (w 0x643bf84990c4a 0x85610a881c84ef 0x251c384846b025a 0x73c3c987151202)) (q (w 0x207c19181570062 0x1dfc24c86251262 0x1892096c2770032 0x58c40a4277958e) (w 0x4b43fb42938e8e 0xb9e06c8818825b 0x1cba183c0190c69 0x1ff21cbc16302c2)))) (q (q (q (w 0x81c3c543b7876e 0xefe62188608773 0x641fe85890ff5 0x44418c83008787) (w 0x201453d8800878b 0x95c10e8a3087a3 0xc21e9c0191482 0x9ac01843db881e)) (q (w 0xf862bf803084d7 0xc21f3c57d0061 0x233401843e98b02 0xd2e00c834a87db) (w 0x106a13cc56b04f1 0x167401843fb8ad6 0x103e00c85ba8803 0xc220dc0190b79))) (q (q (w 0x102c0184407880e 0x10662b584188817 0xc220ec56b0839 0x15ec0184415882a) (w 0x108e00c8566883f 0x178a21ec0190ac5 0x642b244418032 0x120600c85de8897)) (q (w 0xc2244c0190bc1 0x9c4018427384e6 0xd1e00c834684e3 0xc224ac0190ad1) (w 0x15ac4db44a193b6 0x133e50a80308993 0x1c9a271ca8d0061 0x6439a44e98032)))))))) (q (q (q (q (q (q (q (w 0x14062d1803089db 0xc2287c56b159d 0x640e7453995a2 0x14fe00c872a839f) (w 0x1b5a294c0190a51 0x643c945558032 0x113600c844c8abf 0x1e522b1c0190e51)) (q (w 0x1c8401845658032 0x15a600c87be8acf 0xc22b6c0190e11 0x15ac57245719696) (w 0x15f654f80308af7 0xc22bfc56b1659 0x2d9c018458195b2 0x123e24780308b07))) (q (q (w 0xc223bc56b08ed 0x2e1c01845859716 0x165e5b580308b17 0x1f722cec56b17ad) (w 0x15ac542459f8032 0x168e5aa80308b43 0xc22d3c0190ff5 0x15ac5f545a9928a)) (q (w 0x16ee61a80308b57 0xc22dec01910f1 0x31ec01845bf98fa 0x172651f80308b87) (w 0x226a2e6ca8b0061 0x15ac5ec45d18032 0x177e2b58b588bb7 0xc22f0c56b1909)))) (q (q (q (w 0x326c01845e39706 0x17a600c87228bcf 0x14da2f9ccc50061 0x6444f45378032) (w 0x17de00c86768beb 0x22922fccb5b0061 0x6445445fb8032 0x185e00c86f28bfb)) (q (w 0x362230cc56b1605 0x6445a46218032 0x16962d280308c47 0x30e207cc56b01f1) (w 0x15ac583462d8ad6 0x10262b584088c6b 0x1c0a31ec01911ad 0x19ac018464b8ad6))) (q (q (w 0x17662b585d88cd7 0x742318c0190c61 0x15ac07741d18ad6 0x99e133803081df) (w 0xc2233c56b08cd 0x1f4c01840eb81d6 0x7be0f780308cdf 0x1382339c0190e0d)) (q (w 0xc2270c0310032 0x644d4467796d2 0xbae00c82ea8cff 0xc2340c6810061) (w 0x644f946859296 0x1a8e00c8a408d0f 0x8c2355c0191311 0x641a042318032))))) (q (q (q (q (w 0x1ab600c88f88683 0xc20d8c1b10061 0x15ac54e46af92e6 0xaa600c82a88d63) (w 0x14ba136c56b04d9 0x15ac21a452f8032 0x1ace00c8922886b 0x2a9a35bc56b14e9)) (q (w 0x84c01846c18ad6 0x1b1600c8ac08427 0x260a2aec0190ab9 0x76c01846d78032) (w 0x104e209803083b7 0x269a36fca250061 0x50c01846e18032 0x9ee00c827a8287))) (q (q (w 0xc2298c5310061 0x6410046e39aee 0x6fe2b581be8403 0xc20e3c019038d) (w 0x6401746e99426 0x15ae2b587e4805f 0xc20d9c1b30061 0x6414b40318cda)) (q (w 0x19b600c88e2852f 0x712158c0190561 0x6407f41c58032 0xde600c837881ff) (w 0x66a1ddc0190775 0x6404a419b8032 0x2566a9873c8033 0x2012249c49308fd)))) (q (q (q (w 0x73c38a46638cc6 0x1bc62c384890dd7 0x106a379c9470abd 0x14dc18146f58b12) (w 0x41e08384b50646 0x33c2181c5870911 0x19e229bc56309f2 0x167c40046fb839e)) (q (w 0xa2435947039006 0x6f430e825103ce 0x1c1e0bb80b083cf 0x112a384c51b0715) (w 0xb521e4c4230792 0x36143ef42d5832e 0x1f82386c8031002 0x1bf468d470f9b0a))) (q (q (w 0x205438788168e43 0x1c8e12b86d68e1f 0xcb43f084e506a5 0x1fd438f8889056a) (w 0x12bc23987f30cbe 0x220a272c77b08be 0x1fcc22f871f08ea 0x1ce451487e08cbf)) (q (w 0x1fba0b2c16502ce 0x1fcc22f8c711102 0x13241468a4c8e4f 0x1c9e39387f50bd6) (w 0x1faa011c1530045 0x1c9e27284730e4e 0x1f7c18b88af0fdd 0x1ca426881648e53)))))) (q (q (q (q (q (w 0x1c9c3bd8475045e 0x197a393c01b0fea 0x197e363872708e6 0x2872393c1df0681) (w 0x1f8436384e51452 0x282c2bd44e58cbe 0x1ca649887388cbf 0x1fbc2a1823b157d)) (q (w 0x24c448a87390bda 0x73c3738487090a 0x11343548b5f195e 0x13943f3813908be) (w 0x1cac69787e08e57 0x1f9c22686a916be 0x1cae272813908be 0xb240e88a3b0eb5))) (q (q (w 0x139409c87f30bda 0x32ba164c72b0982 0x74469d4735890e 0x139439584c10bda) (w 0xd446a87de8e6f 0x1134164861b0fc2 0x17b40e88a3b0eb6 0x139439584c10ef6)) (q (w 0x130432f88930e6e 0x15a20e8c4e50e56 0xfd425482c981f6 0x121c3ad8165088e) (w 0x2d7c3f387a1097e 0x4e422f844d0d52 0x139439a877b09ca 0x12042b087ee82cb)))) (q (q (q (w 0x1fba32fc32d0e36 0xb4238dc7ed068a 0x197c38d832f0662 0x1dec3cb87e9016e) (w 0x1c1420781c90e2a 0x139409c8c71039e 0x1fd40b287f30e3e 0x54a197c45f03a2)) (q (w 0x1c7c638875b01fe 0xcbc5af81650fe6 0x7443fa844d0d52 0x3fe272813908be) (w 0xebc3468aad0e35 0xe141fc80ff1476 0x72419786ad088e 0x1fcc638871f081e))) (q (q (w 0x113438286a902ca 0x4e40e887f5039e 0x1e5c3f4877b09ca 0xa3a07fc45f0fc6) (w 0x59607f848514b2 0x180c67981ed09f5 0x154429441d18c72 0x12040e886cf0c16)) (q (w 0xcac1a241d18632 0x1a2c31b84fb0a52 0x74412e86590d12 0xe144cc85a70a16) (w 0x1f8c3cb87e90886 0x18742aa86f70e2a 0x1c1420781c9037a 0x1c7c1638589039e))))) (q (q (q (q (w 0x30e05e80c308be 0x1fb43f78a390fbd 0x112422283f51812 0x246444441d18272) (w 0x111c1fc868f0976 0x7441c280c316be 0x29641d781650fc2 0x11d42428a3b0272)) (q (w 0x4bc3f187970fd2 0x72422686a901fe 0x16240e78705081e 0x54a061c45f0e3e) (w 0x1c7c15a80c30472 0x30e07f845f0b66 0x1ce455a80fb094d 0x111c3f383f51496))) (q (q (w 0x113430d86a916be 0x4e465784d30eb6 0x11cc3d08483090e 0x3fc22f80c30fe6) (w 0x120c5258a1c8187 0x10d450b412f81fe 0x12a407d856902ae 0x1a9c5af83f50fce)) (q (w 0x4e4657844d0d52 0x1fcc3ad84d508be 0x3fc06187f5025e 0x5c401187e082cb) (w 0x135422f841109e2 0x1fd40b2812f0fe6 0x344a011c0ff0186 0x1fd426a802302d6)))) (q (q (q (w 0x1552011c0ff0186 0x1dea061cb5f0d4a 0x1d6c26a80ff82b2 0x4bc0ad8728825f) (w 0x4bc26a877a825f 0x24c407f875a825f 0x15e097815700ae 0xd4c51d80ed0795)) (q (w 0xd340af875b09de 0x15c39c812f02ae 0x3b40ad877a81db 0x34aa02bc0570e72) (w 0x1ce2076cb451682 0x5640ad875b08fe 0x55c12040ff8ef6 0x56c1f78738825f))) (q (q (w 0x3b659480ec82cb 0x1f7c09c867f09c1 0x12bc02b87f501da 0x2b143f38103025e) (w 0x56c39c80ff02ca 0x1dec0ab81590eb6 0x3b40ae87e081db 0x3fe5ae80ed8ef6)) (q (w 0x2dc40a2805b1a2d 0xd34076815715ba 0x3fc1a6405b81fe 0x16c5d980ec81ff) (w 0x4bc2698130825f 0x16e076805b01fe 0x16c05289df0e15 0x23c452c40ff81da))))))) (q (q (q (q (q (q (w 0x2940ab89df01fe 0x2aea02dc0ed00b6 0x1f8433a8d9703b2 0x16c3ad80ed02c2) (w 0x3fe0b087e0814b 0x55c05283ef0109 0x21461580fe810b 0x1d6a042c05b0eb6)) (q (w 0x1ce2052c05b02c2 0x16c3ad808502be 0x3fe1fa83e6810b 0x1ce438f81c11825) (w 0x1d6c02b87f502be 0xb8c3f982b500b6 0x1f840ab80ed06a6 0xfa2052c085014a))) (q (q (w 0x113435486a707ea 0xa2c05281c10272 0xd4c17187f30522 0x1f840af873902ae) (w 0x21402d875b02c2 0x5bc680405b81da 0xe6c6ba812a810b 0x13c46c884c3071a)) (q (w 0x34fc1f8808507de 0x2960b78b5d0382 0x3b60b88c2f12f5 0x296426983eb1861) (w 0x13ba076c17101da 0x7742ee412b976a 0x29450e412f82e2 0x5164538562814b)))) (q (q (q (w 0x1bf436a89b11a35 0xadc15d86370c26 0x7261138b3482cb 0x10ec07a8a3d0865) (w 0xa7c0d7829c81eb 0x1df42f2878e835f 0x8443b241d18f06 0x117c0e881590eba)) (q (w 0x55c1f984f70d9a 0x3402b80b1063a 0x245424c803500f2 0x30c202bc4c1095e) (w 0x133426880571172 0x15e26a8157063a 0x15a0e8c1571591 0xf4a02bc1d11262))) (q (q (w 0x17ca0e8c14b0292 0x1614126866f0136 0x7b651086c683bb 0x28841b4848f07b6) (w 0x84627f83db099e 0x138c25f8b170bd9 0x16041ed84730d8e 0x48c2cb85bf0473)) (q (w 0x236a12ec21103ba 0x13fc12e42e387b6 0xcbe2e284c884bb 0x1132198c2bf068d) (w 0x23f440f434d8df2 0x1bac4e6438d92b6 0xf2e2a28536875f 0x10f21f2c06707c9))))) (q (q (q (q (w 0xad415443f387be 0xfe62618c088553 0x1072077c0d101dd 0xf72208c1b108ce) (w 0xfbc1ee44339172 0xab426c8c1a886b 0x172c63985cf1506 0x19c39782cd0e9e)) (q (w 0x113c1cb82eb056a 0x341c0068cd5019a 0x3421a83dd0036 0x10d608889ae855b) (w 0xc343a1873b1192 0x13c0fc839700ce 0x6c6b883ab00a2 0x15720fcc39f07ea))) (q (q (w 0x7e4156443b859a 0x27422787af019a 0x10d444541f9815a 0x6c4a180ce886b) (w 0x274484875702c2 0x33422787af001a 0x135c23e40cf856a 0x156401786790c52)) (q (w 0x1adc30f402f8b52 0xb74005802f0afe 0x13fc18882b512aa 0x19c42bf81b6805f) (w 0x2040ec82f30072 0x6de459855b19ae 0xbc40884350fed 0xbe188800d07ea)))) (q (q (q (w 0xbc0ecc15709e5 0x341eb84ff036e 0xeac1d4839f0f5e 0x1fda017c04f0096) (w 0xba025c8051286 0x334227809d015a 0x33c0fc82a5054e 0xab40678051055a)) (q (w 0x143c21684ea805f 0x33e0c9856880a3 0x76402881b1010a 0x113c05683ab07ae) (w 0xbc0c381f9055a 0xbe04e844f0f5e 0x61c35f82b51285 0x1c2028c09d0192))) (q (q (w 0x111c22f81cb07de 0x1c0a885550d4a 0x6c02880d50042 0x27401483f5015a) (w 0x6844644051805e 0x11342b4861b0326 0x105c05681b10036 0xbc028809d083a)) (q (w 0xfbc5588b0480a3 0x27424c8397010a 0x4945ae800e810b 0x1440b180850192) (w 0xbc006809d0052 0x55c68a80f6801f 0x2f740ab84ee80a3 0x2322028c051160a)))))) (q (q (q (q (q (w 0x4f2042c01b026a 0x2140b480530592 0x105c2188411019e 0x257c02880ad17ba) (w 0x21604e802f001e 0xeac21980190035 0x47426184aa8193 0x144056840b0192)) (q (w 0xbc04e841112be 0x32600780850756 0x106421688770ad1 0x257c02880ad0192) (w 0x27400780850756 0xfd41a6400f805e 0x2b4208815106d6 0xbe0078453013a))) (q (q (w 0x1461f7817509e9 0xdac1fa834d11e5 0x3c2298027005e 0xbaa007c0ad013a) (w 0x139c0338acb012a 0x73c37383ef07be 0x3ec0ab8568805f 0x243468883c709de)) (q (w 0x33f2042c3d707d6 0x2141ee849d074e 0x36c01380d7015a 0x1d22042c00f013a) (w 0x32639c87471b0a 0xc2c0fb819904f1 0x1bb43a840cf861a 0x1fda06ac06714fe)))) (q (q (q (w 0x1b82092c38d12b6 0x139c33c815701aa 0xf7c0e7828f09de 0x6c1d685eb07ba) (w 0x35c1b383650c3e 0x3c06d80270006 0x105c2178bdd160a 0x2f74028809d010a)) (q (w 0x27406b8085160a 0x2cac3a74027801e 0x13e438485190b4e 0x1b2c03387490192) (w 0x69c32881a70aaa 0x14650e81bd0cce 0x21600d8a7f110a 0x3c1fa80ad0866))) (q (q (w 0xf6c2028453089e 0x2b404240c9804e 0x2042c44f07ea 0xbf401e8283011e) (w 0x442b485a70aee 0x1e6402d87ed08a2 0x155437b87970fc6 0x212008c55f0db2)) (q (w 0x21601383db001e 0x1e7427c82fd0e45 0x32fa09ac6e50d76 0x161c3b485cb0586) (w 0xa8c2ba82b5034e 0x146438682571932 0x4d400f80cb073a 0x1bdc36c80cf0036))))) (q (q (q (q (w 0x157c00886670d96 0x21445c81bd0aaa 0x113c04e83f5015a 0xda4251839f08a6) (w 0x3241d58405074e 0x4601383db001e 0x296a00fc65106ad 0x19c035873f0d42)) (q (w 0xbd401d801b143a 0x2160de85690cce 0x1d42064c4010c3d 0x1d1439987490336) (w 0x1c2067c73b0e7e 0xf72038c40513be 0x1443e8413582da 0x6c65c80d514fe))) (q (q (w 0x101c217842d0bd6 0x4d41ef83ef13be 0x3c05683f500e2 0x1460138453089e) (w 0xa3c279842d13bd 0xbc00d40d582ee 0x277c21684ef02ae 0xfec0428018805f)) (q (w 0x5d40b5842d00e2 0xbc27984eb02ae 0x35400d8453015a 0x3c028800301a6) (w 0xbe013844f013a 0x15a40ca8a370325 0xfec075841f0a66 0x10b431785cf0022)))) (q (q (q (w 0x13ac0ab816b01ce 0xc06980ad09e6 0x113c04e800f00a2 0x13ba008c02f004e) (w 0x101c21686b101ce 0xbc00889df080a 0xc0698027089e 0x4604e800f00a2)) (q (w 0x1aec37281a70b3d 0x3b406d40278f32 0x9ba017c00d0006 0xce450740518172) (w 0x6c0f4834080e3 0x2163fc835f06b6 0x145a05cc16305d5 0xd7c1ac81a7028a))) (q (q (w 0x39e0ff87c481b7 0x36e3e580db1045 0x1f8a042c0851049 0x21604280db0362) (w 0x171a06dc31705a5 0x209c53d882b08e6 0x161c365887b0a32 0xd7c1ac85a70aaa)) (q (w 0x3ae411808506ba 0x16d428c85c71055 0x1b2c222887b08be 0x169c2aa86a90b0e) (w 0xd741af8359089a 0x3ac4108823010a 0x3ae4f88340810b 0x15205cc23b0171))))))))) (q (q (q (q (q (q (q (q (w 0xf451940558736 0x199c38982a31992 0x1d7a09ac0851176 0xa8209ec39711fe) (w 0x23dc36987ef014e 0x1b1a053c5551286 0x7043a841459452 0x11ba0b4ca9902be)) (q (w 0x33fa0b6c1cf0cf2 0xdc150808b0502 0x15540b686db11ee 0x1fbc3da884f0da6) (w 0x21419a8a6310d6 0x1ac10d8134806f 0x5d606281bd05d6 0x103a0dbc3df1341))) (q (q (w 0x72e29085110706 0x1c9a0ecc2a90ab9 0x7e62d18b6d09f2 0x9be09081230d7d) (w 0x56c152c9310e95 0x1572153c78b125e 0x185a154c8190cc6 0x198c402823f0432)) (q (w 0xb4e27f866a855b 0x9440fe81c30cb9 0x17a430b82a9047e 0x201442787b50ad2) (w 0x21440c89f50cc6 0x3ec044800d05a6 0x21aa11fc1190242 0x68c5cd82c11566)))) (q (q (q (w 0xfc41a86030c16 0xa9c2b487130182 0xc6c443886d0eda 0x186c47b831f0646) (w 0x11342aa85e90d46 0x213c3da808904ae 0x2014050809901f6 0x216408c878b0242)) (q (w 0x266042823f0fde 0x27e04f84ff0499 0x3ec04f818f1069 0x26604c823f0fde) (w 0x24bc0ad84930e95 0x46404c818f8f16 0xd1c0e1833a8133 0x466341861d0572))) (q (q (w 0x160a11fc4c3031d 0xfa421c83691866 0x12a451085f30136 0xfa2153c4150132) (w 0x18ac12589350606 0xc8c06286dd05b2 0x130c0a7878b10da 0x105404c84a9095e)) (q (w 0x1fbc1538835100a 0x105404c84a9047e 0xa9e313886c847f 0x20641f483190de1) (w 0x21b420a800d04e2 0x12a425784c1100a 0x8fe20a823f0132 0x19da154c4c30151))))) (q (q (q (q (w 0x2404c823f000a 0x17ec6c6801a847f 0xb0611f886110b2 0x26405184ad073e) (w 0x21840fc885885a7 0xb4c256839f0132 0xb02051c0a30132 0x264256839f0b82)) (q (w 0x27400285d883f3 0x15da04ec23f15d2 0x2743f7825713ce 0xfd4430855f131a) (w 0x27611f8ae9100a 0xeec15341f983f2 0x201442787b51796 0x1fbc12b8723010a))) (q (q (w 0x218411f801b03f2 0x2764028099013a 0xc2a0fcc4c3051d 0x266051809d0132) (w 0x14204ec4f910c1 0x244409540a3834e 0xa9e1e78556847f 0x8fa160c0ad0ad1)) (q (w 0x1344278423f82d6 0x2144c542d39862 0xb76042877685b3 0x183a179c0850c11) (w 0x2143084303810a 0xc7e04289388637 0x180a19ac0850d1d 0x214303433b810a)))) (q (q (q (w 0xd6604284ba86af 0x1cb20d4c0850351 0x2145c4435b810a 0xd7e0428cd286bb) (w 0x9821b3c0851a1d 0x2140894261810a 0xe36042897e8227 0x23aa1cbc0850d55)) (q (w 0x214036439d810a 0x6042800080db 0x66a032c08500c9 0x2140e2419b810a) (w 0x1b4c38b81bc810b 0x313a0e2c7ef0036 0xc421d4c6bf07da 0xd52188c26f0bce))) (q (q (w 0x56c3a58d251b3e 0xc446ad856902ae 0xbc3c580d3015a 0xc4600683a90012) (w 0xad43a58d9f192d 0x356c2b484e902b6 0x92c13580d30f16 0xea41888009005e)) (q (w 0xbe056800d0fde 0xbc1ed83ab1215 0x9bc2f9402f8752 0x11d41ec84f281a7) (w 0x9be06e87c705d2 0x1b4c15142e9805e 0x2d4185824b0036 0x199c3f782e90eda)))))) (q (q (q (q (q (w 0x1db2174c00d037a 0x45c3c5892d04de 0x1fbc226861b05d2 0x3401780d31086) (w 0x34e37986c8805f 0x63c16082e3005d 0xbc0028003024e 0x2674015400581f6)) (q (w 0xae0168b2906f6 0x9ba002c0ed0009 0x13a2016c02f0196 0x5c410940cb8496) (w 0x113430d892d0f16 0x1fbc421802d0eda 0x16fa016c005001a 0x1401683db03da))) (q (q (w 0xb241084005805e 0x1e2c002881902ba 0xb605683db07f2 0xb437484ff0471) (w 0x92c05a829e805b 0x161c2e483e10fde 0x13fc2aa853f11ee 0x1440c82cd08be)) (q (w 0x11d43b6847310d6 0x21b4482878a805f 0x29ac0648a610b0e 0x277c0d8801b006e) (w 0x210c002881913aa 0x115c20383f5005a 0x55c0fd402d805e 0xbc22b8407005a)))) (q (q (q (w 0xbe01b801a805b 0x11540e9836b01e1 0x1db4151847b0496 0xaf453188f70d96) (w 0x6c0e286d30aaa 0x2b4002881910b2 0x6c43f7802d0022 0xb6148832e800b)) (q (w 0xab2064c00d1279 0x3c600d80fb001a 0x17ac48e8125115d 0x240448f824b1836) (w 0x6c400180f10abe 0x474054849f001e 0x205a007c01b001a 0x13044728125075e))) (q (q (w 0x12ac257848d0986 0x3440c81b10756 0x1134457871c81e3 0x1284362801b079e) (w 0x50c00682a90362 0x12ac26080f10986 0x4a40bd40f18756 0xe3c6a3852b0bd2)) (q (w 0x13044cd84e3024a 0x1d6407d800d13be 0xd8c0d88009023a 0x13fc0e9824b06ca) (w 0x200a08bc0f1001e 0x1fdc402880b0d3a 0x207c38c886c824f 0x228c33c87150912))))) (q (q (q (q (w 0x161c12581270602 0x13fc00d83e703a6 0x1d6425780a901f6 0x45c4da81250012) (w 0x6c4006800f0756 0xab2007c0f1023a 0x49400d80fb115e 0x80440b40f1801a)) (q (w 0x6c07887f7001a 0x2a407d800d024a 0xf2c40a40f1801a 0x49e0808616822f) (w 0x12b4094c0110bdd 0x3c1d580090006 0x50a078c0f10287 0x1932078c0f1023a))) (q (q (w 0x242c008817b93aa 0x119c09183ab0956 0x12aa078c00f01e2 0x3c41d581230982) (w 0x11520a1c143031f 0x24cc1ba899b0726 0x4a425241d38b3a 0xeac004800303a6)) (q (w 0x50c0c780f1001e 0x12944e9857a8253 0xeac007812901e2 0x17bc30d81408253) (w 0x3ec0948057089a 0x3c00480030286 0x12aa007c18f01e2 0x1fd202bc3ab097a)))) (q (q (q (w 0x1fb43f0877b01d2 0x1a0c38a88b7018a 0x4e40de81cf069a 0x1304261817b0c4a) (w 0x12ac1fa8011095e 0x277c1ee836b095a 0x3c1d58cd500ae 0x29e443240578036)) (q (w 0x219c3f688171006 0x33e067874a81d3 0xdac078ccaf0699 0x5ec1ee81310272) (w 0xfd4008890d097e 0x3c1d584ad0956 0x1934255405780ae 0xdd436041298756))) (q (q (w 0x2409483650866 0x3c2094c0570756 0x3c09c83f50c2a 0x1284001837d06d6) (w 0x4a4256840b0866 0x1cea02bc3ab00ae 0x19c50e87490e46 0x329400c40f18036)) (q (w 0x3c07881dd0272 0x15c091811d01f6 0x1f82078c01b09fe 0x1dec3ef82210b7a) (w 0x314040807f02e6 0x15a41be8391195e 0x178c20588b90866 0x2400181dd0272))))))) (q (q (q (q (q (q (w 0x11c08e80fb0756 0x15c09184ff01e2 0x151c1d24003801e 0xc6c60683410d36) (w 0x1fb43f78ca90fbe 0x31405e879708a2 0x17b2023c55f0db2 0x30343fa854303a6)) (q (w 0x11443f681b50fbe 0x6f430e811d01f6 0x15c091855f0db2 0x167a040c01b001e) (w 0x69c18d851d0d2a 0x2014400879b0e1a 0x1ae443241298e46 0xd745948d3512ba))) (q (q (w 0x17c10c82b5102e 0x2e6c12b8623062e 0x1e243b581a70d46 0x1ec442688571006) (w 0x20405d80b50252 0x2b400980470272 0x194c333861d0d96 0xc0de85550ad2)) (q (w 0x3ec01d848d01e2 0x15c091801b023a 0x2fec5e44003801e 0x11341fa849f0d52) (w 0x240ee81390bc6 0xc02d815709fe 0x11e00780570246 0x56439d84930eb9)))) (q (q (q (w 0x3141e9877d00ce 0x3ec001805b0272 0x11c08e800f0036 0xa8a02fc0570246) (w 0x69c094808184b2 0xf4c400880300d6 0x155436581bd0cce 0x11c02f843f0296)) (q (w 0x3c01d800300b6 0xe09180fb0036 0xc8c30b400f80ae 0x32a43bd87df0fea) (w 0xf6c254403b8036 0x15e36f81dc808f 0x211a02fc4ff09c5 0xb2c30540f18c62))) (q (q (w 0x232c2fb82eb0656 0xab208ec1cf0cf2 0x161c07f41239796 0xbfc021830081ff) (w 0x5845ae876c8087 0x4a640c89f50aae 0x4c62f482990ad1 0x176190805d0881)) (q (w 0x50634281db12b9 0x182a0a1c9e9102d 0xce417f414b8676 0x6f447b861d1932) (w 0x14da0bdc2570aaa 0xa241a34085810a 0xc0a0c7c59b058a 0x4443fb41b5815e))))) (q (q (q (q (w 0x74402d41d39022 0xb0c46041d1801a 0x7b62398cf883b7 0x2a020fdc35f0321) (w 0x66c274877d0496 0x16c05a891502d2 0x3400d87850eea 0x8bc0ab81590f12)) (q (w 0x11c427b41698382 0x5160a284ee8423 0x7b43c782c302d1 0x5640a2800d00b6) (w 0x8bc0e0821102ae 0xc720a2c1c1125e 0x1a4a0a2c14501da 0xee43c8416986ae))) (q (q (w 0x11d406a89fa83db 0x5160ab81450423 0x8e60c6818b0b75 0x9be24c81c10279) (w 0x1fc04181d50071 0x1fe363812a8073 0x21ca0eac15d0ef9 0x2841fd4147828e)) (q (w 0xdd400884548143 0xa2627a8a5913aa 0x1af2070c0e11039 0x71c20d429182ae) (w 0x51406e826e838f 0x37414880e281bb 0x1892137c3ef028a 0x38c23a826f0256)))) (q (q (q (w 0x3760a2815701ba 0x1f20a2c1630129 0x6a203ec1970486 0xdca121c5fd007a) (w 0x15a2137c31f0c76 0x5c2cf42918216 0x70c4b34015802a 0x119405b80f08533)) (q (w 0xaa604c86be81e3 0xab642483b70e85 0x4620d7c63f035d 0x4942ae41198446) (w 0xb260e081508583 0x1d72171c9310e75 0x291a174c73b079e 0xc0c11885ff062a))) (q (q (w 0xd7c32d42318676 0x97e140808b04be 0x24aa140c3670c15 0x1d740588c870592) (w 0x5bc58e42c99262 0x1184137430189aa 0xd340618383002e 0x113435a849b0766)) (q (w 0x1d9200bc67f07fa 0x7ea137c395079e 0x7ee32b86d70f62 0xc4628285070895) (w 0x1d3a18dc1e912d5 0xe7218fc0e116ba 0x1922190c46308c2 0x7c60f883238606)))))) (q (q (q (q (q (w 0xc541898237035d 0x4c434341af8662 0x73c33c8101062e 0x5fc52187b4865f) (w 0x11a418c811882ff 0x2014427886d1b1a 0xc42934357837a 0x9fc045839686c7)) (q (w 0x36c36e87e90f2e 0x24940e18101065e 0x186c092855d0bee 0xcbe0de861d089a) (w 0x51e53182bf028d 0x55c11f8b1d0279 0x49a1b9c4c306cb 0x19842554375862e))) (q (q (w 0xb7a1bec0fb0202 0x1eb418d42df87ea 0x6ba18dc8571096 0x95c36d82bf115a) (w 0x216442587ad0fd6 0x155447b81cf0cf2 0xe3e6298150835f 0x3ec088814f108d)) (q (w 0xfd412d8251072e 0x1ef442985a70ae6 0x14f21c8c5550dee 0xc0a0f2c1e5040a) (w 0x15a41a080130082 0x346c12d82f905ee 0xc5430981910e02 0xbe62aa86f70626)))) (q (q (q (w 0xf541cf837d108d 0x15bc214839705fa 0x1dc468d818f04b6 0x1d3c59789310e02) (w 0x17dc1c8823b050e 0x1ef442983b105f2 0x1ad40e7867910e6 0x155437b86cb089a)) (q (w 0x8dc17c418f89f2 0x13e40c7855d05d6 0x21ac4fc86d910ca 0x214c3de885d1012) (w 0x2bc0318302831f 0x182c11e80650166 0x2c464c40658322 0x8f64988730815f))) (q (q (w 0x17dc50f823b05c5 0x19c64742878aba 0x24c4601873b0a92 0xafc16382cb066e) (w 0x1ffc0e786e7143e 0x6b2171c2870f36 0x285c32087fd0592 0x161c2c6873b0c66)) (q (w 0x188405c8233046e 0x74171804b05d6 0x200c1f1870907a2 0x1ffc3cd8801100a) (w 0x186c0e78705031e 0x1554365844d0d52 0x198c05c823c8593 0xbf62a183f285c7))))) (q (q (q (q (w 0x8ee3c5823b0479 0xfc009825b03e1 0x36c0c0821903fa 0x113430d83750dba) (w 0x92206dc1bd0c3a 0x150c2a385f105ba 0x300c0a8819109aa 0x1d9c3aa8769041e)) (q (w 0x7c63b5876d01c6 0x1cc432080670359 0x24c43198a7b003a 0x1dd43c284f90e12) (w 0x1b2c33189610f12 0xcdc0f882bf0aaa 0x73c37382cd0596 0xb2c19b81f1047e))) (q (q (w 0xc5c0e786e7059a 0x30fa0f8c3150626 0x18cc288820f803a 0x230c11b870909f2) (w 0x1e243ba87850a36 0x19211ec66312c2 0xc044e5874b046a 0x1963da884f0eda)) (q (w 0x17c211ac3010e8d 0x117c2c384eb05fa 0x8d428d88c11a4e 0x8f426a80650172) (w 0x1c143738679015e 0x23dc226861b039e 0xc4c18b85550d96 0x1960f882eb062a)))) (q (q (q (w 0x7c4032823f05c5 0x83c53d4065862e 0x1c240f2822d0c66 0x1d9c3aa876909f2) (w 0x6a057c76b0eda 0x8ec08080db0402 0xb2c057823f0bee 0x17dc19882c7059a)) (q (w 0x63c16480650aba 0x155436581cf0cf2 0x6b2032c9f90db2 0x19042a3838107ca) (w 0x18cc60184950d3e 0xafc16583370c26 0x1f0442a81cf0dce 0xc4c00e886710da))) (q (q (w 0x10f2057c80b062a 0xcd205cc3990a8e 0x349c59784270706 0xc4c05782eb01f2) (w 0x215440581cf0e0a 0x13e453d87090f82 0x1554365885f10ce 0x8cc64740af90da)) (q (w 0xcc445782c70596 0x2e4057855d0bee 0x13e43848a7b003a 0x1f04436866910ce) (w 0x1b64032885f10aa 0x27e433c86e70d96 0x760c781cf0aaa 0x542032c93109bd)))))))) (q (q (q (q (q (q (w 0x14bc28840af88ea 0x2b6c2c783350a3a 0x13e41d780f30562 0x26e40e188650a8a) (w 0x11a42ae896d114e 0x202443583191132 0x2e642987bd10ba 0x25a44cc819d1329)) (q (w 0x2b4c22b836b07ea 0x64416e8151019a 0x287c165854f0aa2 0x1d0446582b5105a) (w 0x1c1436586f70836 0x155428d845f0cf2 0x20044028881039e 0x3ce2c487ff0f36))) (q (q (w 0x22540c882dd02a1 0x1db43aa876901c6 0x92c16e838e81c7 0x15840c88647081e) (w 0xc6442c87ad0c0a 0x154a07cc2050a0e 0xd6c1c7418f8f6a 0x191c43e84250496)) (q (w 0x63c302851b112a 0x36c0f680a501f2 0x155436587050ba6 0xad40e181bd0c3a) (w 0x141c2ae82c7057e 0x12041028889077a 0x162418c81cf0e2a 0x360206dc4690172)))) (q (q (q (w 0x13e42d381cb0842 0x38c06d854510b2 0x120428383bd040a 0x1b2c0e182c7059a) (w 0x157444487050e2a 0x16240e7855508d2 0x7405c80f30632 0x15a414082d0803b)) (q (w 0x14dc02282fb03fe 0x155436583b10a76 0x12ac0e940b9850a 0x2cc0da40db81f6) (w 0xbec0ff85690322 0x14ec29b80b9008a 0xa142aa86cb0762 0x189c16f80da808b))) (q (q (w 0x74c080877f0996 0x155437b87f701f6 0x1f22059c9f90db2 0x10412d82510352) (w 0x205440980eb0aca 0x36e606801a8173 0x152405c81e90035 0x146c28980b301b6)) (q (w 0x1b644f885550d96 0x205c3fb881513f2 0x7440e881f1032 0x349c2a280448173) (w 0x27c440b8819042a 0x73c4fc87050db2 0x20543fb88130f3e 0x207405c85890ba6))))) (q (q (q (q (w 0x26142f5401d803a 0x289c14380458bda 0x73c373870509aa 0x36a40c988091002) (w 0x36e0d188ce8173 0x5bc45c8a091b21 0x38e26a89310382 0x2e4088850106c2)) (q (w 0x2e600e8da90326 0xa1c2f68985142d 0x1b9c38288050982 0x20244058801039e) (w 0xc4c18a824281e7 0x6c4cf88af045a 0x2174435810910a6 0x1d4c4988afe81f3))) (q (q (w 0x1dec06282b2831f 0x63c00d41a3924a 0x5ac1a4418f8202 0x102c0c78c2d01c6) (w 0x741ed81510d4e 0x1aa407d814f07ea 0x2e407980f9089a 0xe9c2cc836881c7)) (q (w 0x1a9c3b9814f82d6 0x11c1fa840b02a2 0x1e4426184a90956 0x3e422686a901c6) (w 0x7405c80f30202 0x245402240b981f6 0x202c400828713aa 0x2b40e787050dce)))) (q (q (q (w 0x38e40488050ad2 0x202c07180651959 0x1e3a032c0b90ad2 0xb4c3a7831702de) (w 0x267c01880670cda 0xc6435801b045a 0x2dc3b8893105ad 0x21cc01881510ad2)) (q (w 0xc603280b9003a 0x38e3b489310e8d 0x29fa031c0630461 0x6c1b4812307e2) (w 0xb2c22e40f393aa 0xc54022831a81f3 0x22bc4a1822d0626 0x3cc4ea89150036))) (q (q (w 0x1b9c14a84ff0a72 0x6f432981cf0e0a 0x18c1524045815a 0x3663da884f01b2) (w 0xc6c0fd85071809 0x8b418983150596 0x6c079c8af1286 0x1140a880bd01b2)) (q (w 0x1b9c30d86530026 0x11340de85690cf2 0xc400e8295039e 0x1592022c0b900ca) (w 0x1fa4189831501f2 0x22b40b68ca91286 0xc400e802f0036 0x2e4022856900ca)))))) (q (q (q (q (q (w 0x1161e78772805f 0x25344a18751059a 0xbc018886d0036 0x27c03b879c805f) (w 0x932018c00f07b6 0x3c1ed80770316 0x196c34b40d98cd6 0x3e61af86d70402)) (q (w 0x3620c7c7bd10ca 0x26d40278077031a 0xf6c2f98a19013e 0x6a027c569015a) (w 0x21820c7c295031e 0x6c07987b501f2 0x13c0a880bd031e 0x6f42b486e70ca6))) (q (q (w 0x241a027c295039e 0xf6c2f98077013e 0x124c3a8409f801e 0x2dc05e877300c6) (w 0x2b4009809f02a2 0x1f040e785690cf2 0x194027887310aa 0x13e01780b9003a)) (q (w 0x1ba4402845f1181 0x1f7c41680c502a2 0x2b400e88091002 0x27e27f81dc80cb) (w 0x1fcc079c0c502a2 0x1e5c031872881f3 0x32bc38980bd0fd2 0x19407c809f02a2)))) (q (q (q (w 0x73c33c801d005e 0x15a4226861b0026 0x1fd2031c0b9009e 0x13c2b4806301e6) (w 0xbe01780b9003a 0x13e3f981310ab9 0x1d9451383cf0559 0x6ac1304063859a)) (q (w 0x1c4c6648a7d021e 0x20043fe87df105a 0x15141944065803a 0x200c0e786e7100a) (w 0xbc05cc8091002 0x444031884681e7 0x174c0e786790dde 0xbc05c831903b2))) (q (q (w 0x14343d3829e80c7 0x98406d860a8173 0x42c05c80c106ce 0x99c14440b9821e) (w 0x2d43ae847502d6 0xcac05c8569015a 0x20b44658331024a 0x202440087fd0fbe)) (q (w 0x155447b87ff0f36 0xbc2e981cf0cf2 0x2a2205cc01d00c6 0x1b206dc40d0222) (w 0x60c045803f0026 0x15a42f486170402 0x2e418c80db044a 0x174c0e7867901d2))))) (q (w 0x192036c063005e 0x292032c8091196 0x19419780db0e26 0x23dc074806d02a2) (w 0x11342aa86790c36 0xbc2e98063039e 0xc7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,14698111115),(2,118210050277488),(3,117660295028871),(5,98967590600843),(6,1581239),(7,1794187),(8,1728663),(10,63229100089351),(11,299616249887962148147464192022),(12,6862891436129814577174),(13,46),(14,1116998273187340320),(15,93698872256067711965380630),(16,16711606407),(17,119309226369078),(18,136902083805217),(19,55011511863305574212485167),(20,963870935370252352),(21,64986884067238024915853447),(22,134704738541683),(23,9150449853951296151584),(24,66196621561622788830019642),(25,64080743203950447631270033),(26,139102583791803),(27,9150404777269132648480),(28,62871522038249713900290182),(29,9297996782746332479514),(33,1414163272303001611),(34,138548196900888),(35,990912328974418034),(36,3539127),(37,7084387425724754419744),(38,139104932790472),(39,614073270037852426632794734618),(40,11437526309087280939033),(42,537328848719651893593303556234),(43,8338914727844826472562),(45,12214255649),(46,114859537981668596111482906),(47,1135043459768008818),(49,9150566950844303417376),(56,767579347320991777959719657505),(59,118211594346631),(60,14362001441),(61,1139547609016713330),(62,58035117783516396238504070),(63,118211191505053),(64,11437499269896189689875),(66,20605366676720917908702815054700265506),(74,9150449851753615007760),(75,139102919336081),(76,14698045552),(78,63229435633763),(79,986406528377864306),(80,981901281160552563),(81,93696215596118192817561625),(82,12215099446),(83,55011732994512940620439584),(84,12886179873),(85,27505128679287941568372758),(87,119309495115862),(88,10200997911),(89,626455695180450689506892840987),(97,517963990832963606),(100,9150454358104304099480),(101,98410049232918),(103,9297996761848833499152),(105,68725584314397),(106,118761417351321),(107,117659959230615),(108,1017933926738878578),(110,1761313),(111,6641625096038930120737),(112,1116998270905679905),(113,139095066214416),(114,5756032738067560767504),(115,2150183024433192946639856491315210),(116,792357796619728951528634794016),(117,7084067697090454093866),(118,14429986973),(119,981902928548782195),(120,74961443997391345747755033),(121,9150449853947336671264),(122,4482947376886669760739649415938182),(123,12282200097),(127,124252666609747),(130,103372345032980684209872918),(131,940939013525403961419945697309),(137,14942272559708702466054),(138,2332724718724998253256490438705158),(139,58033051545496714509549610),(140,589388003034407264476092094394349966934048),(142,960679253881880512021227913248),(145,864793393506418735),(146,1135012671697158205),(147,32989308600349),(148,12885819425),(149,14496825501),(150,864793393506025505),(151,16711688349),(152,2213875032562933694490),(153,13577366650333239771216),(154,8782565635006407006921444038983686),(155,11275657350),(156,14362787926),(157,54407565547911714012545164),(158,105563317993505),(160,9335174016365933805682),(161,864793387331870763),(162,74960485185565614680776737),(163,623996740285035259453069795383),(165,247603725516224686323537100806),(167,8117553797312453779609),(168,14362820694),(169,1116998272919207993),(170,157232310468630),(178,276899572657911084732245871725231149004965029429477410),(180,1472695771055865862),(182,74960485185522183635853344),(186,282276625491981290012196331552),(189,34759015656392788417978390),(190,80273610948643),(191,1360122824748253219),(195,828762946549137542),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14905419600110310195234),(201,119859250954267),(205,309519165923802806174831992866),(208,14295474321),(209,614073271366117081880463671324),(212,255045873156951779398740230154),(215,55010589422501501763805216),(216,12550856818),(217,76171477238713925323776114),(219,13288218699),(220,139098959618193),(222,432),(223,1666451723256750181),(226,100063074779158),(227,63145956778113885530151118148204986424),(228,32702437332454480851705718958408879864043574444066),(230,85771571511329),(231,413),(232,869257953960910881),(233,981890284365807643),(234,837755296960430113),(235,311),(237,4464621029226359218201),(238,8338914727845095194738),(243,4243233067197262110767),(246,1135043456009134108),(247,990912328974811250),(249,10994736881380184383498),(250,139100771770541),(251,11544125578),(252,120409476538521),(256,481918149437284378),(259,9150287690829002579996),(260,100065759125527),(261,12886081600),(264,118210453307545),(265,869297543158382706),(277,623979813626244000692549574688),(279,14429650968),(284,76171477031510404481728626),(287,1286297),(288,118208238657681),(290,120409409421345),(291,64473683330876377718920003313610309666),(294,1017933926738837618),(297,1139547061542723736),(302,986406528108871734),(303,34456636605016344623333399),(304,34456525915544701768908806),(306,136902151069856),(308,120409074057373),(309,102816485367922),(310,864754907847589938),(311,981890277923102744),(312,100617327632498),(313,102816350888050),(314,950361788171845811),(315,1121501871070216225),(316,819754100241612915),(317,292759817054060569),(327,14765531289),(328,50029926727699),(329,105562780778529),(331,37782879758955350617096239),(332,1360118426701742121),(339,105563384840225),(340,120405785362544),(341,824256598410469415),(348,1441187618913386528),(352,76169411023201239434723360),(359,9335043412520187338855),(362,139104932520117),(364,264949393471234821048244518918),(365,11437373171306787553299),(368,136902151151792),(370,109414686451030577359183970),(371,86446239747655516593979479),(372,102258473893904),(373,35737886392352),(375,1116998822540869784),(377,1787947744971800582),(380,1382809556954843590091062292451449501923950624),(384,16979828881),(385,1823976541990764550),(387,11806425149670160793647),(392,202317723639856),(397,6125540257904577696971302927458348),(398,85772108693537),(399,9150449838008108851216),(400,36573695793025475473408016),(401,1346594981489491974),(409,2515266397298923014271456770277404),(413,1751918947952836614),(415,14497095825),(416,58830449360938),(417,12765664863547799822362),(418,4612231017211802509372),(419,1441187618913452064),(421,1441187618644951072),(422,47834259308566),(423,139102717739165),(427,623977999056805826507577876512),(428,30226576990133590396829724),(430,411077715827796721407849408258558233034758),(431,222654259019794),(433,139102919065714),(434,120959165243425),(440,1468220762355195910),(441,120409409429537),(444,7627097171416228316218063256559649),(451,684613670927802423),(452,837753097467207709),(453,13208386729564038815782),(454,2535600816101810032318700593831970),(458,981890281547448353),(462,3689727161645931233296),(472,1612345298024603689),(479,16643866729),(481,4612231017210795745367),(482,11585118278275161350194),(484,61146921975065661993044060364001869858),(485,4612203994514123972650),(487,1253521),(493,120410953375858),(496,134155586650226),(497,102262299713594),(499,134155586912370),(502,842271545871089778),(512,139104933027954),(516,119861197480051),(517,120410819158130),(521,118209782112370),(522,120410684416114),(527,134704335839346),(529,1657386792527724592),(541,544971293066526745),(542,1657386792527921232),(547,1540279456911474710),(549,1657386792527921200),(550,428),(552,100063276458038),(564,562985691509030944),(565,981890282352754721),(566,136903762043084),(571,1121516168412733555),(572,3481903),(576,1711436585663037500),(580,1711436585662906428),(585,14698094737),(586,1657386792259289136),(587,1558296054712582170),(588,105563586494497),(603,85772108046369),(604,13556654151),(610,91277847448039477437923375),(615,1017933926604423282),(619,16711393425),(620,1121499123901980838),(622,856757874586225719177231654945),(625,9298276030116244635762),(628,30790016974870),(630,48384350666807),(635,118760746262673),(638,886401642377635721902182293551),(639,227),(640,16980287602),(658,118210050842771),(662,891425031574052344718489354278),(664,1139547608614109298),(667,517973337956999210),(668,1139534964968824946),(672,105563586117665),(682,420),(686,35738154893344),(687,416),(689,424),(691,124259646742642),(692,2147696662),(693,950359589014364275),(694,940939013525403965817992208413),(696,1121520566459342962),(700,1378133375638200343),(702,9003029041347177382002),(704,124259378307186),(709,1017933926738862194),(713,120411020337305),(719,517972787932479526),(720,9298280510623979987059),(722,16980025458),(723,63779392733266),(724,1139547610090455154),(725,9297807598024261525520),(726,12953198641),(727,111225787599529898595065903),(733,9298276030114096889970),(737,1099002568590942322),(742,139104932954226),(744,4464580488031405129753),(749,1139547061005746291),(751,1139547057247584371),(752,9335169510015111487603),(756,32989308665882),(761,986406526230118514),(762,481918149437308975),(763,35738154827808),(764,139104932823154),(765,517972787932512298),(766,26391433527334),(768,96718677764131256539545629),(770,4612194960923368480800),(773,14315123789751604543522),(774,2312442300355490579888528234397714),(779,32989308600346),(780,842273197957398643),(781,3514655),(782,3547451),(790,6863017558368784285811),(792,50031738748950),(793,14499591230488700059682),(794,13651725657998325841970),(795,14794739135668052885538),(798,292764765259038737),(801,842273747645841542),(802,3186987),(805,864754355071877158),(806,14832853192),(807,16711360657),(809,3547439),(810,139104932790485),(811,282280554095039643588122443794),(818,1121502421430042769),(819,3547447),(820,1135043453861634153),(821,1017933924591100018),(825,50583642456090),(829,1135012669683630113),(830,16980025523),(831,517964540790104090),(832,1139547610090717298),(833,3547457),(840,80273610948709),(848,819734300173066256),(850,3449175),(851,1540297598853333017),(852,3514711),(855,139102986633330),(857,63779392602162),(858,3514715),(861,80273610948710),(863,80273610948720),(864,8080637785666051260531),(865,14765531281),(868,1558314196654506013),(869,3449191),(873,100063074705447),(875,481917599077490714),(876,3416427),(877,544971292731113504),(879,1017931725836279922),(880,96723216019022085041291296),(881,102816485163122),(882,80273610948714),(890,13872514559911175979064),(891,3449203),(893,321),(897,837732757307605030),(899,106113677058071),(900,108203325485551235583762470),(902,108205723864023092169228335),(903,108205945224951976683896879),(904,11806479192865622130736),(905,1288077325875019802),(908,11806425149670160719904),(911,563016481593032760),(912,990463861641951598581708652594),(913,4243233054552609906714),(914,96718234826095207838384153),(974,837749804301860922),(978,2312442299146564760276648040136722),(980,120409074098323),(983,118761685704839),(989,7627097171416228316220263823319101),(995,118210788794518),(999,562985691509047338),(1002,3506368),(1005,563012083009781840),(1086,196819561537571),(1087,14832836817),(1088,544999334170386520),(1098,13872496542763753201752),(1099,119859250511899),(1102,563012083009732650),(1107,3481959),(1109,563013732679901276),(1110,4464621008333423632416),(1111,508942496047685664),(1112,544997684231667760),(1116,14228791441),(1117,3547423),(1118,11142297321521979711530),(1120,544997684231733304),(1121,11806425149669892284448),(1125,11806479223652350337056),(1127,11437526296992653131814),(1146,102816753819802),(1147,3449143),(1152,3416379),(1156,864771402066083904),(1161,16979853465),(1162,16980353224),(1165,139102919434394),(1167,100617260548230),(1176,16979796113),(1177,139103053766856),(1178,3416445),(1181,16980582581),(1184,824241204979908742),(1185,508942495779250208),(1187,3416411),(1191,891425033308082321392344514600),(1196,120960977617035),(1200,837755299443515453),(1202,1134992875118403645),(1204,13208413754460270542886),(1212,12416630951),(1214,981884780365078567),(1222,3416435),(1224,1116998267818156087),(1228,13651153631026661179442),(1231,136351925076011),(1232,13960265803),(1233,13208332681418425950255),(1237,86445280354781865947168793),(1251,14698610848),(1252,1139547609688015048),(1253,79169199677487),(1255,98967590625448),(1258,14430052502),(1262,13577366650333239574576),(1265,981870486713802769),(1272,105560834596928),(1275,14765719764),(1276,3408064),(1280,14497194144),(1281,1117010369090683032),(1283,1486308278656393226),(1284,14765596832),(1293,100065222246447),(1294,12214992950),(1295,9150422813657874776121),(1297,1288077324331466777),(1299,119859250593819),(1301,104580127014836859749089308),(1302,1116998271174115361),(1306,13356005721448725102666),(1307,12550815916),(1309,14564294809),(1313,11142342363015744405542),(1314,9150269686871960772624),(1321,16980123801),(1323,106114885968032),(1324,14832697501),(1329,1116998272918880313),(1333,136905573982408),(1337,7305743912039919829127),(1340,96718677800160054364004384),(1341,13208413754460270772294),(1343,9664593967),(1351,12953321529),(1357,1558361477936275485),(1360,138548129792047),(1362,122105197422654854925770786),(1364,2957639),(1367,100062403944471),(1372,1288079527045734425),(1374,120409073991837),(1391,114852565094406983399596124),(1395,96718677800186443045756969),(1407,85771571027996),(1422,14765260945),(1428,106114214731921),(1429,1121523865061097589),(1432,13208413748962376736809),(1434,487304290122605574901487157182466651111458),(1440,106115020095641),(1441,869297543158374545),(1442,106114483224721),(1454,10537345169),(1463,94905289007702009469853725),(1465,118211460284551),(1482,11031603344631304355874),(1485,11437499272096421175334),(1486,29922832695026112912244742),(1488,6369444173129812637842476311650351),(1496,11585118260682304167978),(1508,1540279456911474743),(1518,995415378779332754),(1519,139104596877450),(1526,9298140916629864972444),(1531,1135026966354985116),(1534,10738180185),(1535,7969961829223346929810),(1536,136905573728423),(1537,13577348635934797389872),(1541,9187460452737296728210),(1542,13355929156955920621615),(1545,9150548930945954291766),(1566,896344757853309730557782392874),(1571,9298122849998177460310),(1592,9150404784419448447030),(1603,103367622207080622914215958),(1608,120410617364555),(1609,968375087236694151),(1620,837769589873303595),(1623,117659959230487),(1624,684577383084515351),(1628,9664544815),(1631,1116992771199459367),(1633,136349106503727),(1636,1396163716999208998),(1646,83569729347617),(1651,747805852612901954708832616486),(1653,6863017558368784269427),(1658,136905573728409),(1660,14496825489),(1667,105562780467247),(1673,14765260953),(1676,16979828889),(1677,921139219441970303187357696050),(1682,12953493657),(1685,8043622688235273388188),(1688,121510733488281),(1694,136902151151776),(1695,136899936362641),(1696,136903896277152),(1697,136903896080529),(1702,4125806661722910743014263376384913609589063714),(1709,119857237327899),(1726,139104060399773),(1730,108203104088588605979025455),(1734,102262097961003),(1735,12148154512),(1736,9150548945242827260056),(1738,981883686357368922),(1740,1117012566838542363),(1748,1135026965348057115),(1753,1135009369000632363),(1754,1116958686003912803),(1762,1000289707586574404256400736290),(1774,12550594707),(1781,11879669898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33450f84c30581 0xba2032c0470be6 0xfd400d86a700ce 0x54427f84cf09c6) (w 0xbc2e980fb00ca 0x1aa4404801d00c6 0xc42f94065889a 0xcec552811c8063)) (q (w 0x19e4465806906be 0x2f400d806d839e 0x2b4009803102a2 0x7401780650ad2) (w 0x20243cd87ff00c6 0x1e3c263805e8063 0x17c21d822e80bf 0xf6c2f98047019a))) (q (q (w 0x267c08c404781f6 0x6f423482950036 0x120202fc8530632 0xd62032c5090a0e) (w 0x16e42408489077a 0xd34223838308c2 0x13fc26784e307ea 0x1134354848d0ba6)) (q (w 0x5340e7871500ca 0x11c0a8855d00be 0x742e980fb0202 0xbc018831900c6) (w 0x17e27f80d8808f 0x9fc0fe80650cad 0x185c0e18715017a 0x73c2ae85690bd2)))) (q (q (q (w 0x11c02f815108d2 0x7414a80310632 0x1fca018c063005e 0xc642ae85d3028e) (w 0x11e017803101e6 0x68c0238a790149 0x5440e786790202 0x18c01880f3013e)) (q (w 0x1e92023c01d005e 0x185c2b482c70116 0x11c02781310bd2 0x15740e1871500ca) (w 0x3cc18c8469039e 0xbe00e802f0062 0x275448a82cf0d5d 0x24c41054031815a))) (q (q (w 0xc40a880b70ebe 0x104c5b989408063 0x288c3f083ad02a2 0x1d7c058805900a6) (w 0x1cf40b783cf0106 0x300c1ef822100e6 0x41c2a287db0efe 0x206428d8031103e)) (q (w 0x1c5430d86b50c3a 0x11340de80ad0dce 0x74c40b8631039e 0x20743fb801d1022) (w 0x772018c02f102a 0x19ac014404781b2 0x130c3bf40298fc2 0x13e07d81010952))))) (q (q (q (q (w 0x1a9c255814f0ebd 0x1dfc1fa840b0986 0x13e07d8101009e 0x54402787130051) (w 0x186c354800f008e 0x207401884ff089a 0x7600e802f0fee 0xa4c3c38b5d19b9)) (q (w 0x153c190402982ba 0x1624240888106f2 0x52400e402f8632 0x28b411f80e08063) (w 0x344c1b284b6808f 0x1e433f84af02ae 0xbc424404f81ba 0x1d9442189310a36))) (q (q (w 0xa402787fd072a 0x1bdc0df8031008e 0x155437387050e2a 0x58c06e8079039e) (w 0x300a017c01d02c2 0x225446085d5067a 0xb1c2ca81c6808f 0xa6014801c809f)) (q (w 0x740548163063d 0x230419e849480b3 0xd3c278845f07be 0x17e28d815709aa) (w 0x142428387bb00c9 0x17c022875080c7 0x2a40b081630252 0xa402c81cf0dce)))) (q (q (q (w 0xa9c1734045803a 0x195a02fc0dd00f2 0x13c1b6846309da 0x2b9c1e2838d00ba) (w 0x19cc1ff82e90632 0x73c38a87050cf2 0x146c43e81bd0c3a 0xde2027c5550d96)) (q (w 0x118c1ce843d0baa 0x13c25984b1008e 0x1b9c0b0816300f2 0x146c06e81cf0e0a) (w 0xc4022805f00c6 0x1b9c014802f00b2 0x186c0e787150e0a 0x584137801d089a))) (q (q (w 0xdcc1224029803a 0x112a014c029003a 0x207c099854500ea 0x55c09e873d1226) (w 0xfdc1d0839c805f 0x2964339849706fe 0xd9422686b5095e 0x1bc0dc881f0266)) (q (w 0x206428d8817005e 0x20440e981cf0dce 0x204c06e807902ae 0x205400e812d103a) (w 0x7409683730052 0x8dc1a5401d8052 0x4240d440298576 0x1f3c42f402f821a)))))) (q (q (q (q (q (w 0x1ec444e87c08063 0x136a022c181030a 0x13bc500807f085a 0x11e056870708ae) (w 0x5e427784f70c99 0x344c6988592809f 0xe1c432405982ee 0x11c23a80b080bb)) (q (w 0x1d7411f877c808f 0x17e39d815f02b6 0x18e3a1812f13c5 0x2164425819b10bd) (w 0x69c110801e80cb 0x1b5c0c18065098a 0x194c2aa88f70292 0x3402d8157037a))) (q (q (w 0x1961cf85fa803f 0x1b5c100825f0ad1 0x2ec0b4837080df 0x212039c0c50182) (w 0x93c16c40758796 0xa8c035807f84b2 0x982041c55511ee 0xdbc16c409f84fe)) (q (w 0x147c12c824f00ea 0x69c38682a30e06 0x1f7c400879b0ffe 0x155436588f71006) (w 0xa8c04f82a080eb 0x55401e81a700d6 0x3d201ec8bb0cce 0x35422c8bf706f6)))) (q (q (q (w 0x90423a89c717da 0x544529823f051e 0x2b406280b10e0e 0x2de00687df013f) (w 0x34011833f1439 0x1d9407881da8173 0x18c451388971b32 0x11d42c940cd8ad2)) (q (w 0x35606280b102a2 0x4fa06cc15b0f0d 0x122c21b856901f6 0x4ac07680d51412) (w 0x5c426181f9025e 0x1daa06dc00d014a 0xd8c00f80cf02be 0x3140ab805f03a2))) (q (q (w 0x3402d80dd00f2 0x12fc02a864c819f 0x5e41f78cf90d86 0x6606d800f0032) (w 0x40439c80970075 0x2dc06a877b00ce 0x6c00680db0032 0x7e436180ce8033)) (q (w 0xee00c801b0986 0x17c3be84930711 0xd4c2e284e280ab 0x7441b183e70b02) (w 0x2f241fa803b00aa 0x1e402d89c708be 0x6c00c815701ba 0x3427f844d0d52))))) (q (q (q (q (w 0x1d740ed88088033 0x138a01dc801100a 0x6e40d0801b03a2 0x2914150405582e2) (w 0x15400d80670d42 0x2f241fa803b019a 0x11340de86a90cce 0x3b4058845f02a2)) (q (w 0x5c4097823f0256 0x6400684ff014a 0x2c406280ae8077 0x1fb405c806e80ab) (w 0x2dc00d80550f2e 0x64c0068cf90ad2 0x287404f856880ab 0x15404bc193001a))) (q (q (w 0x25a02ac03b0032 0x6401d805502f2 0x28ec0ac876480ab 0xe7c1e084971456) (w 0x12bc276836b07ba 0xfbc67c86c308be 0x16c00c819302ae 0x37422686b500f2)) (q (w 0x7c00d4019801a 0xc740e6805f14a6 0x1e402d80c50032 0x3401d805501ba) (w 0x79c24883048033 0x7e0de861d04a2 0xee2d482750d01 0x15dc1fa8c910681)))) (q (q (q (w 0x174202ac5550dee 0x146c3b6405f8a36 0x34c414740978146 0x2be6a089c6813f) (w 0xea03cc0dd00f1 0x1c7c432403b8b4a 0x2bc22f809f00ba 0xd7202ec867138e)) (q (w 0xa8c16d8181018e 0x39a058c1a7117a 0x1e6c40088bd007e 0x2c43d68d4c816f) (w 0xa1405b8257062a 0x8b445780291286 0x199c32981cf0cf2 0x2c62aa86f7037a))) (q (q (w 0x2de28485030ae5 0x7fc0f9808b0645 0xa8401f80130302 0x69c45e8b9b053a) (w 0xc4c0cf8d4c807f 0x1eb412b83151736 0x8b4183803f1002 0x8b401f83068173)) (q (w 0xa8c009833a807f 0x353430581a705b6 0x10c17f818103c2 0x2e419c82bb056e) (w 0x33612b80b700f2 0x145435985191655 0x116c22b836b07ea 0x6f433382a3015a))))))) (q (q (q (q (q (q (w 0x4e423d85550d96 0x2c43b981a7019f 0x181439282b510be 0x19e42d982951286) (w 0x155437b80b7039e 0x8fc09e40d584ae 0x1cea070cd3f01b7 0x55c0ea81631a7e)) (q (w 0x3860ab80e081cf 0xb6c06380430675 0x1fda021c2470546 0x1d92073c01901ce) (w 0x2e8438840ed847e 0xc6434186670c3a 0x3ce116844a81e3 0x1d2204ec09d10b1))) (q (q (w 0x55c2a081631a7e 0x18dc12c872081eb 0x290c0ff801505b2 0x146c28f8719056e) (w 0x1fdc402804b034e 0x20041f1870d1006 0xa5400c879b0ffe 0x6f432981cf0cf2)) (q (w 0x6c2aa86f70d96 0x13142b08c0c81f3 0x206440b89f10e1e 0x33a080c295102a) (w 0x1dac05881a7056a 0xa5443088570172 0x2dc33381cf0cf2 0x3e408086f704ae)))) (q (q (q (w 0x1b2c2af86d90036 0x640de86530aaa 0x22b439288650b66 0x4040e7867910c2) (w 0x157c36c801b01f2 0x6f432985550d96 0xcdc5cd40b18032 0x95c2fa81a7098a)) (q (w 0x44c6be897c8173 0xf240c881a50a86 0x8b44a180291486 0x2e442c81af12c2) (w 0x17d40bf8313062a 0x40405881e90e46 0x6407c8257016e 0x73c3738679052a))) (q (q (w 0x1b2c0de86670ca6 0x157c36c85550dee 0x1fda058c5d30036 0x6f432980190202) (w 0x157c36c85550d96 0xa0c2d340cf8036 0x290c22182d90aee 0x268c28f80c7017e)) (q (w 0x200c4028075034e 0x1ffc40083e30e1a 0x1b2c0de8653052a 0x33c00d85550dee) (w 0x33415f803e80eb 0x73c33c886110ae 0x6f430e86670ca6 0x33c00d85550dee))))) (q (q (q (q (w 0x2c403c80750ba6 0x2e4557817a817f 0x1e403a80bf03d2 0x199c32982950162) (w 0x1d6067801b037a 0x16bc058c36b036d 0x201440589a3146a 0x1b9c40083e31006)) (q (w 0x1b642aa86cb039e 0x1d4067801b0abe 0x218406a80e8817f 0x73c33c82950032) (w 0x2fc03a80cf0036 0x7a405c8030818f 0x10c03c403184ae 0x31c0788319034e))) (q (q (w 0xc43d8886710ae 0x1d405f8257016e 0x187437b801b019e 0x6f42aa86530cce) (w 0x64073801c8063 0x58c69f87508087 0x5fa03ac1570cf6 0xcac1e440b78302)) (q (w 0x246c4e440b98a8a 0x8b437040bf9266 0x6400e40c790c2 0xc414a803a803b) (w 0x2ec1ae40cd89fe 0xaec329806b019f 0x6f40d3803d056e 0x1e6c4008943115e)))) (q (q (q (w 0x643fb822d0ffe 0xcac37383c881ab 0x250c45781cf056e 0x6a073c8ad045a) (w 0x10c402803101aa 0x10e066801c8063 0xc4409879f0335 0x10c40f88171032)) (q (w 0x217a066c01b0032 0x8b43028867098a 0x2a9412a835e81ab 0x36342348bb10f9e) (w 0x2dc06a884f10da 0xc40de86530c3a 0x35600d80cd0086 0x3a6430860510cd))) (q (q (w 0x3c605484d506c9 0x8b403a829701e9 0x35402180310032 0x1d600e80cd0036) (w 0x2dbc3b684931085 0x272c69f878b02ce 0x1d44368861052e 0x10c0de861d003a)) (q (w 0x3540ab801b019a 0x93c19940318062 0xbac14e8203044e 0x10e0de86670aba) (w 0x1d60f182231179 0xd1c17583270391 0x155436581cf0cf2 0x35615d8b34819b)))))) (q (q (q (q (q (w 0x205c40f89f11469 0x440a040f99032 0x11cc23b804c8203 0x41e00c8142809b) (w 0x4264a182ab1485 0x42e09e83010931 0x250c17c86530531 0x1e5c22881bd115e)) (q (w 0xec3f6805b0fd2 0x1f8400e85b309fe 0x32a43f787df0032 0x181401887f50036) (w 0x6402d87df0fc2 0xee00d80310fde 0x17dc39d84d70249 0x2014086c22d00ce))) (q (q (w 0x6c00e80190fee 0x1cf426b877e821f 0x187403389470ada 0x73c02489f90e2a) (w 0xec00c881f1022 0x446087801b003a 0x7400d80190219 0x2b448f410d900a)) (q (w 0x2cc18285690496 0xf2c4fc881f1202 0x205440b810713e2 0xaa400d80190fee) (w 0x3c01d801d0042 0x437f8d1a8167 0x6035806906be 0x27e4457898d050a)))) (q (q (q (w 0xf8c025879d0112 0x16cc01880190f36 0x7401082a90036 0x15ca089c00f0076) (w 0x17f42c38b9d05ee 0x2240ce8c010376 0x1a40c38ceb0c5a 0xc4c18a82b500d6)) (q (w 0x27e44578943131a 0x84154822d0032 0xec16a801b001e 0x2cc2e98113003a) (w 0x22403582d88227 0x202c3ce83b10796 0x1ffc401880107c6 0x22bc14285550d96))) (q (q (w 0x17f208cc01b1286 0x1a442a8db30352 0xc54302831b0112 0x194c14281190456) (w 0x640de88af1286 0x44c00d822d0062 0x7401082a90166 0x15da044c00f0076)) (q (w 0x414884030116 0x27e4457898d050a 0x20141f1804b0ffa 0x16cc01880190f36) (w 0xba025c01b003a 0x1bc2fe8313062a 0x1a4411688af03d2 0x24243ce86bb02fa))))) (q (q (q (q (w 0x3c33582a90dca 0x7401080310032 0x3a2017c4ff0036 0x642037cda900de) (w 0x6a410f835f0452 0x2e614280b88233 0x17e208ec00f0551 0x105403d412d97ba)) (q (w 0x62c1f0407b84e2 0x84007807b031a 0x2f408c407b8802 0x15a400f86530a92) (w 0xe8c024853702a2 0x205402681d31022 0x7401d80b301d6 0x205c409879f0fee))) (q (q (w 0x7e00d81070032 0x6c65c84d70f11 0xa6417c4049803a 0x6f432981e909f2) (w 0x2dc18d80490167 0xc5c1898315037e 0x22bc4a1898d0ca6 0x13402589f9037a)) (q (w 0x16cc01880190226 0x7c11685d3003a 0x135c091401f8036 0x7400c80670e96) (w 0x215405940498036 0x250c02280e910be 0x2240888605115e 0x6c00e85b3021e)))) (q (q (q (w 0x1dfa00fc049003e 0x1cf426b8125024e 0x643fb810700ce 0x29aa022c01d0036) (w 0x1a042be801113aa 0x126200850109fe 0xbc01d404b80f6 0x12c022402f803e)) (q (w 0x11600e803b003e 0x2dc086860500dd 0x6c01881bd0ca6 0x7401d801f0096) (w 0x1141ab8045005e 0x7c025801b0062 0x3da00fc01d0076 0x7401d801901c2))) (q (q (w 0x12bc2774019803e 0x2044643875e803b 0xbe0968680803f 0x21ca018c2f50031) (w 0x1bd201dc85d0796 0x219443383bf1322 0x1160e787050fda 0x62025c03b10d5)) (q (w 0x194360406f957a 0x62032c09910b2 0x9ac00c407b84c6 0x2661f680188113) (w 0x62059c1210031 0x46c00c40e9823e 0x3de184801881d7 0x62083c30d0031)))))))) (q (q (q (q (q (q (q (w 0xc2c00c410d861e 0x44601881f2821f 0x15e2089c2730031 0x23d400c41198062) (w 0x47e6ee80188237 0xcca090c03119cd 0x149400c41238062 0x49e6958018824b)) (q (w 0x62098c6190031 0x6c400c4133946e 0x3260648018827b 0x183209fc4d90031) (w 0x1ea400c41438062 0x5360fa8018828f 0x620a7c2130031 0x1b8c00c41518dbe))) (q (q (w 0x56e134801882ab 0x62003c0070031 0xb9400c4035806a 0x59e5a1801882bf) (w 0x62038c0710031 0xc409a41698c86 0x5ae0188174826b 0xf2002c0050031)) (q (w 0xc402140198062 0x60188000807b 0x22c04684510aed 0x6cc11c40318176) (w 0x10e1ed80570b16 0x256202bc49f0bf1 0xf6c02185b10ace 0x2172021c58b0b86)))) (q (q (q (w 0xf2c3fa41719b6a 0x195405041758fd6 0x102c25440a188ae 0xcb415c417b897a) (w 0x1f84052877b0fea 0x1fb40ba87ee8307 0x6161e5874682eb 0x3c20c1c6fb0305)) (q (w 0x27c2078c0dd006a 0xec0af834500e2 0xee03c80dd00ca 0x41a02bc0570d01) (w 0x4c2b4407183be 0x57e61e88168027 0x37ac5ef802d06a1 0x15ac04d800908ae))) (q (q (w 0xb6087803504f2 0xbc414e81730d41 0x7dc1a88195056a 0x295c00480671bd6) (w 0x23dc087824b04f2 0x77c00d81750aaa 0xad4065409b805a 0x29fc03381848197)) (q (w 0x273a0c2caa11972 0x6140bc8b450cca 0x6c01681df0136 0x19a46c2402d820e) (w 0x26e3fa885f10ce 0x23dc14e8cb109d1 0xdc40c41858aaa 0x1b4c5318cc88317))))) (q (q (q (q (w 0x176c10685de831b 0x7c1e7873c831f 0x1aa440e80c500ce 0x16c03c801b0faa) (w 0x2abc0a48016803f 0x290c45e8cbf12fa 0x1e42b18479045a 0x3740df801f00b6)) (q (w 0x5e00d89f9131a 0x62c04d88ad022d 0x229c022804b02ea 0xec04d401f8ac6) (w 0x1b64022817500ca 0x23dc2b188a713f2 0x6c00f80dd0aaa 0x5c53181c48077))) (q (q (w 0x7c03c80c50076 0x77c016801b02ea 0x205a00bc107031e 0x205440e87e109fa) (w 0x1cf4498875e8077 0x205440e80670146 0x12e00d855511ee 0xfc0a989310289)) (q (w 0x6c0b1816101c6 0x11e447b804b00b6 0x73c2b185550cf2 0x116a01fc05b00f2) (w 0x3143af813908f6 0x21404180ad016a 0x1c3c325851f06d6 0x1e7c40981a7102e)))) (q (q (q (w 0x5c01688150fc2 0x6c2b188a70ba6 0x7fc5ca81208097 0x77c45e80e280cb) (w 0x8b42b1847900ce 0x6c0e786790e4a 0x152051c04b020e 0x15a43f381df011e)) (q (w 0x40188291020e 0x16cc05184510fda 0x27e44c685d3002e 0x158c23c80b7005a) (w 0x12c4578943050a 0x1c445e404b8036 0x30419282d880ab 0x7142ae82270062))) (q (q (w 0x1d40b2803d05d6 0x263423c88a7010a 0x21844fc85630b3e 0x21643698819013a) (w 0x12c3da884f0fde 0x16cc016801b0ba6 0x1914088403d802e 0x28e03980828097)) (q (w 0x167c28e851f03d6 0x205c38781a70796 0x20543cf8813103e 0x217a071c563114e) (w 0x15405cc8570172 0x8b44578943016e 0x11e40e786e701c6 0x2c42cf40558ac6)))))) (q (q (q (q (q (w 0x1fb42d78a35043a 0x1fd43f0845102ea 0x27e436c80550fd6 0x1562d981cf0dce) (w 0x2c612782b70539 0x218403a80d50199 0x23dc05880cd813a 0x158c2aa8479114e)) (q (w 0x216443686d31032 0x1543da884f0fde 0x16cc016801b007a 0xd7c6e2403d802e) (w 0x158c23c85fd0532 0x77c0864055834e 0x964127805501ab 0x69c66482a30496))) (q (q (w 0x23dc40a879f1026 0x1e1a02ac0c50aaa 0x6c0d386a109ae 0x290c12580d48223) (w 0x5740b181110546 0x16c03c80c500aa 0x155447b856308f2 0x1fa02ac1290036)) (q (w 0x167c28f82a306de 0x205c38781a70796 0x1fe40a8813103e 0x96403582d901e9) (w 0x2c452182a30576 0x58c18881111992 0x31403f822d02ba 0x1b9c02d80790036)))) (q (q (q (w 0x158c4538479039e 0xf206ac55511ee 0x5e00b802d00aa 0xb64127858d04d9) (w 0x21404180310182 0x1c3c0d385230b3e 0x1f843cf8813102e 0x158c4538815103a)) (q (w 0x52a016c5550dee 0xd0400a854d0082 0x182a00ac2d90a6e 0x194521403d8096) (w 0x8b445788c30576 0x66433e81328083 0x22f42d687488097 0x1c1c15140558796))) (q (q (w 0x434125828b06a6 0x26c033805503be 0x23dc2b188a708f2 0x1560d3804b0aaa) (w 0x2cc412c806b0029 0x21b404e88610c6a 0x1543da884f10d6 0x1bdc2b188a704fa)) (q (w 0x1d1a00ac04b0aaa 0x2b7c25780670d86 0x1c5442c885f10ae 0x12c00a885d039e) (w 0xb840bc8d8e802b 0x1ca00ac0151a7a 0x167c0f58055870a 0xcdc18880831b0a))))) (q (q (q (q (w 0x2dc15d80c71486 0xb40b680371186 0x1b9c33c85d31276 0x158c4538479039e) (w 0x147c051402d834e 0xe1428281eb0302 0x167c2b188a71b0a 0x7c0c58065834e)) (q (w 0x1a401e401f808a 0x290c18881ff00ca 0x22bc46180b70576 0x1b9c33c80e3045a) (w 0x69c2b18479039e 0x21b40668818807b 0x16cc01e87b5109e 0x9f40d3802d003e))) (q (q (w 0x7e2b188a708f2 0xafc05c893b10b9 0x205411688af1186 0x5400f87ad10b2) (w 0x560e786e70cf2 0xa2c2b985cb18e1 0x77c086824b051a 0x1bdc02587f502ea)) (q (w 0x7e22880230aaa 0xdac1ef89a10681 0x1c2453d88b1043a 0x7a016c563114e) (w 0x5600b801b002a 0x20200fc1a70bf9 0x1c400f40458176 0x19608d8352803f)))) (q (q (q (w 0xa4c40a893119b9 0x81a038c0dd006a 0x57466e80d516ba 0x217c149881510b2) (w 0x5c00a815700ca 0x5400f805a8103 0x206200fc0810036 0x314664833d00fe)) (q (w 0x158c453805b00f2 0x69c00f855511ee 0x55c00b80650102 0x7e00d801500b6) (w 0x6441b780450605 0x7ac05b85050a3e 0x290c6c280750b3e 0x69c0c6803f0076))) (q (q (w 0x7c01a80711276 0x155423c88a711ee 0x37403c805b0ac6 0x6c00b827d002a) (w 0x1d14036874e802b 0xd7200bc0670e66 0x8b401482b70536 0x216440a88c30e32)) (q (w 0x59a00fc7ad1096 0x5cc120402982e6 0x2d403387470ed2 0x186c38981390ad2) (w 0xee07d801b089a 0x1afc3a5802b0ed9 0x167c28e8072807f 0x1d2439980459b0a))))))) (q (q (q (q (q (q (w 0xac1174065834e 0xe140be80728057 0x229c37280271b0a 0xfc032802b0ac6) (w 0x158c45380b30006 0x15a405a80ad00ce 0x186c389813900d2 0x144a001c0fb089a)) (q (w 0x1ed404e89a300aa 0x9e0d38563114e 0x4e42b48003008d 0x3ec226861b0e26) (w 0xe00d80150076 0x11e40e78679003d 0x15a400d80130ac6 0x2c401e402b81f6))) (q (q (w 0xac0d3802701c6 0x15a401880690006 0x1bdc47b801501f6 0x7a001c01b0aaa) (w 0x6c3a387690052 0xae042859e803f 0x77c3b587670eaa 0x12c03281310052)) (q (w 0x174c2b188a7004e 0xa60d38069016a 0xf60c0817f0f3d 0x10201fc1a70089) (w 0xfc42688170162 0x69c0148027007a 0xc405a8069003e 0x3ec2b480670026)))) (q (q (q (w 0x199c32981cf0cf2 0x155437b86cb037a 0xe00a80030036 0x464142802d1a35) (w 0x19e446188af045a 0x1fbc2aa86f7039e 0x1fb43f584510fc2 0xc41af86ff0cb6)) (q (w 0x3ec2aa86f70ad2 0xc3cb801b002a 0xed4503401f8ba6 0x63c1a085370142) (w 0xd4025813103be 0x1fac0118451003e 0xbcc34c80ad0fda 0x155437b85690062))) (q (q (w 0xc009879700d2 0x4e00a80fb0036 0x108c1cf84b90a2d 0x151451a821d0432) (w 0x73c37387ef02ea 0x157c36c85550d96 0x1fd43f687eb08a2 0xe00d80030026)) (q (w 0xd1a009c3cf1435 0x177a00fc2c7064a 0xdc2011c13300f6 0xe2c29683851552) (w 0x13e4035821b0b3e 0x9e2aa86cb044e 0x18cc09f86d1129d 0xcac19382b50762))))) (q (q (q (q (w 0x1b2c2d985f705d6 0x23c4cc40298aaa 0x15a4035806d0122 0x1aca018c5550dee) (w 0x1b201fc08b011a 0x86c015404180d6 0x175c2ae402b8432 0x85c09f8537056a)) (q (w 0x18cc368852d033a 0x155436585b30b22 0x11601482270446 0x3400781471211) (w 0x203c4d5875e808f 0x2044026893109ae 0x6c033873d008e 0x113430d8021001a))) (q (q (w 0xfc2b4404d8006 0x7fc1ae812301fa 0x4dc52185870376 0xa1409f819d1802) (w 0x250c457822d056a 0x340de8653007a 0x141c079884e80ab 0x24c2d340658a0a)) (q (w 0xa142c380010ae6 0xbac15a813f1802 0x218404e802b0bee 0x1ac032805510b2) (w 0x6c2e9803d009a 0x842d9800d052a 0x73c37381bd0ca6 0x600185550dee)))) (q (q (q (w 0x86432584b913b9 0x20541cf83cb043a 0x1b9c00d881901f2 0x207c2af86d9039e) (w 0x4001800d102e 0x1c605e8290809b 0x1b9c032805510d9 0x156010806b039e)) (q (w 0x4fc09b81970b41 0x1ce00d8943056a 0x14dc1b6854b0229 0x86401385a70b3e) (w 0x27401480450436 0x154039886110b2 0xf4032806900d6 0x842d9800d0036))) (q (q (w 0x73c37381bd0ca6 0x60018001009a 0x860078169021d 0x311c018803f00d9) (w 0x9e03588391076 0x77c0c4811f0211 0x4740b4801b01ee 0xb2014c00f008e)) (q (w 0x194c01e85d30056 0x205c40e8813037a 0x57a015c00d1032 0x27c4384802b043a) (w 0x207440b88151032 0x1b642aa86cb001a 0x534011402b8abe 0xb341e787688047)))))) (q (q (q (q (q (w 0xb2018c85d0e8e 0xb6439886709f2 0x5bc02983cf0071 0xfc148403987de) (w 0x5c3a787430b56 0xb430081ed0072 0xad40c380230062 0x1a0c4a1822d00d6)) (q (w 0xac2048067024a 0x6f432980290036 0x92c0118634807f 0x356c2b480ad123e) (w 0xfc3a586bf0072 0x1bdc09280670812 0x194c014801b0aaa 0xac00d4039837a))) (q (q (w 0x247a015c0030002 0xfe0b48187023e 0x14c1e7807d0275 0x26075800902de) (w 0x1ac00b80710e85 0x5c004803e802f 0xc4016860103da 0x250c1168027056a)) (q (w 0xf401180670d06 0x1bdc01c81bf001a 0x6f432980290aaa 0xf0c43640098036) (w 0x21ac41a8843013a 0xe401580230012 0x40de86530052 0xad464940098006)))) (q (q (q (w 0x206438488c1033a 0x3440e8817102a 0x178429a8964802f 0x16dc083806f01e6) (w 0x15dc2ba81df02e2 0xabc0ce824b043e 0x22bc11682b51926 0x1b9c0de86531286)) (q (w 0x34407785550dee 0x73c003807707ea 0x92c251810e8047 0x27445c857716e6) (w 0x5c03380230e96 0x3bc1fa842b08be 0x2400380770f5e 0x6c2aa86cb0dee))) (q (q (w 0x1ba000c0010006 0x2001c15b14ae 0x1c0104009848a 0x37400480e9002a) (w 0x25c6c240078002 0x27c0ac87690ee2 0x2bc4e3805d03da 0x6f42aa86670d96)) (q (w 0xd402d801501d2 0x55c00d8007001a 0x1e000807901ba 0x9da004c0eb1bd5) (w 0x34a00bc15701c2 0x11ac33d81ed07fa 0x5c078800700f2 0x2d146ca40178002))))) (q (q (q (q (w 0x55c69e80630043 0x349459480208047 0x3b2010c7650e86 0x2c72013c81102c2) (w 0x4ac22f84dd095e 0x113435a86a902ae 0x5c01380db00f2 0x8a00bc0070002)) (q (w 0x8e0ab80630cca 0x8c1a181050039 0x3402d80c502ae 0x144010401d80f2) (w 0x1e40ab897d108e 0xd0a010c00d00b6 0x7401080c317fa 0x5406280fb00ce))) (q (q (w 0x199c00b800d00b6 0x11340de86a90d6a 0x1e40ab801b000e 0x3943a840018002) (w 0x4f2003c63d0aba 0x640de40158002 0x250a00ec0b5002f 0x69c02f4021857a)) (q (w 0x1f8440c8815103a 0x54c05380238ebe 0x1f8400e8814804f 0x409e801b0ebe) (w 0x10042e18048803b 0x72014c00109fe 0x1401481531286 0xa6000813d0036)))) (q (q (q (w 0x14c44bc8a7305d9 0x26448d80bf06ee 0x44c096800f00ae 0x35c49d85a90d02) (w 0xa4000813d09fe 0xa409c801b004e 0x9e0858001027a 0x6c00082bd02d5)) (q (w 0x1db42a280e68053 0xa43aa87730ed6 0x21fc0f740298036 0x11b41bd83a707ba) (w 0x5441268bff0132 0x3c000813d07b6 0x6c00b8028801f 0x8b40c140298002))) (q (q (w 0x32bc00e80290fde 0x6c27f800f0272 0xa60138001027a 0x6c01080170ed1) (w 0x6a41ae40218002 0x1ac03482c50656 0x250c45782910ca6 0x1f9c3fa81bd04f6)) (q (w 0x1e5c3f4875b0fd6 0x8600d822d0042 0x1fbc3b682bd0389 0xd72015ccaf0042) (w 0xa1465880bb0576 0x1ac032803d0306 0x250c45786e70ca6 0x4f401081cf037a))))))))) (q (q (q (q (q (q (w 0x1400d822d0002 0x409e801d0056 0xda010c029004e 0x409e801b1286) (w 0x4f4010801d02a6 0x8c00d401d8002 0x94000813d00f2 0x75c6644021803a)) (q (w 0x1e400d8cdd034e 0x74012815300b6 0x760108001027a 0xf340088c0b0281) (w 0x17e42e6800f0d02 0x7401a84ff02a2 0x32409940118002 0xb0c6614021803a))) (q (q (w 0xd40c2822f02f2 0x92c00d804b05de 0x8e00e80110042 0x8c3f588810fe5) (w 0x8420f8bff08be 0x54400882530b0e 0x401a800509fe 0x20fa008c01d001a)) (q (w 0x1e1c3a381031a86 0x8242b4801900ce 0x740de800d0036 0x6600e812f0002) (w 0x11cc5ff8a9b0fcd 0x1dec0008151001e 0x3e00e800d014a 0x2ae43f38d431435)))) (q (q (q (w 0x2943bd800f0272 0x157c22689470c36 0x1fd43ad84ff0036 0x4400e800d0032) (w 0x400b801a801f 0x55412585ba802f 0xb0c27f803b030a 0x82400b876910ba)) (q (w 0x3c00880010036 0x22aa00cc01d001a 0x1425a86c901fe 0x86006825d0fce) (w 0x3ec3f3817b09c5 0x111c5118ab907ea 0x8409c8caf1826 0x2943bd84ff0fda))) (q (q (w 0x113435289470c36 0x1d6c3fa85550abe 0x4008800f0032 0x3da007c01d001a) (w 0x994008c3530196 0x374657805b02ae 0x6600e800d001e 0x2c06f8061010d)) (q (w 0x22e41b480330736 0x13c06e80191406 0x55c001831d168a 0x4ca005c01d001e) (w 0x1b0c25e800b0112 0x4001831d168a 0xe00e800f02ae 0x53c1aa80090021))))) (q (q (q (q (w 0x2fdc1f78d908013 0x37401a8157063a 0x32bc00c80030012 0x16c06e81570002) (w 0xe00e800d001e 0x1f8440a80c5002d 0x25405587308013 0x402005c7430d42)) (q (w 0x1a04089802f08f6 0x3e00180010b52 0x2e40d380cf002d 0x11e40358065007a) (w 0x158c15d82b70dce 0x8b44a188af039e 0xafc42e40118036 0xa00cc01702d6))) (q (q (w 0x11d44fb401d9a32 0x42fc40218006 0x19c04a816a8047 0x8c260800e804b) (w 0x6c0008024801f 0x6c09c8d071436 0x8626080208047 0x2ec46782270285)) (q (w 0x1cc436d801f00ea 0x1a8439987450e92 0x43a787470016 0x155447b81cf0cf2) (w 0x6c683856308f2 0x8450d801b00ce 0x13fc00780230a72 0xc49880010036)))) (q (q (q (w 0x193c001400b803a 0x7600d8d07001f 0x7e01184930005 0x161c244832d15fd) (w 0x2a8425782b519ea 0x6c11f89f7000e 0x27e449a8003090e 0x15c400e800f0016)) (q (w 0x4d2003c4ff0002 0x286c03586a1018a 0x1c00ec13900ce 0x6c000800f037a) (w 0x4021801e800f 0x3e00384ff0016 0x1f1c1b589691031 0x69c00b8139015a))) (q (q (w 0x1f8440a881d0012 0x42004c0030036 0x400d8005115a 0x1c2aa86cb0012) (w 0x6c00180130016 0x6c0628018800b 0x1c402040118002 0x1fa43f987e70fea)) (q (w 0x1409c80110f2e 0x1554365800f0012 0x16005801b000e 0xc002823f0151) (w 0x2d040934005802a 0x140b98b29168a 0x3643a340078006 0x1402c80028013)))))) (q (q (w 0xc5ae80068017 0x740de40078016 0x5dc00382110036 0x40028003001a) (w 0x69c5478cc88003 0x402d823f0012 0x84409c81bd0cce 0x5dc006801b000e)) (w 0x50006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h7 h15 h31 h55 h59 h61 h79 h94 h95 h97 h103 h111 h112 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4059 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2080,(R u63 Z3273 63)⟩,⟨(R Z402 u71 71),(R u18 Z1293 18),Z2265,Z3618⟩,⟨(R u15 Z621 15),(R (R Z1470 u31 31) u61 61),(R (R (R Z2538 u97 97) u114 114) u115 115),Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z3950⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u34 Z2122 34),Z3385⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),Z2311,Z3716⟩,⟨Z663,Z1509,Z2655,Z3880⟩,⟨Z924,Z1860,Z2995,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4128 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1225,Z2172,Z3500⟩,⟨(R u15 Z529 15),Z1403,(R u112 Z2358 112),Z3771⟩,⟨(R Z721 u94 94),Z1625,(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R Z3096 u59 59),Z4015⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4158 u117 117) u120 120),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1260,Z2226,Z3575⟩,⟨Z575,Z1432,(R u63 (R u15 Z2401 15) 63),Z3813⟩,⟨(R u15 Z783 15),(R u34 (R Z1729 u2 2) 34),Z2872,Z3926⟩,⟨Z1025,Z2027,(R Z3200 u61 61),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4063,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2094,Z3321⟩,⟨Z406,(R u18 Z1306 18),Z2269,Z3633⟩,⟨(R u15 Z630 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2966,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R u34 Z2134 34),Z3460⟩,⟨(R Z509 u66 66),Z1381,(R (R Z2325 u111 111) u125 125),Z3722⟩,⟨(R Z667 u79 79),Z1514,Z2670,Z3884⟩,⟨Z936,(R u103 Z1882 103),Z3004,Z3998⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1233 u87 87) u120 120),(R Z2195 u59 59),Z3524⟩,⟨Z546,Z1411,Z2363,Z3786⟩,⟨(R u15 (R u7 Z726 7) 15),(R Z1630 u31 31),Z2757,(R Z3913 u117 117)⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),(R Z4019 u87 87)⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),(R Z4162 u120 120),(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1267,Z2243,Z3582⟩,⟨Z598,Z1439,(R u112 Z2479 112),Z3827⟩,⟨Z814,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2884 u55 55),(R Z3934 u115 115)⟩,⟨Z1038,(R u103 Z2041 103),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨Z88,Z4069,Z88,Z88⟩,(R u82 Z1115 82),Z2103,Z3327⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),Z2294,Z3642⟩,⟨(R u15 Z634 15),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),Z2972,Z3960⟩⟩,⟨⟨⟨Z184,(R Z4118 u115 115),Z184,Z184⟩,Z1196,(R u98 Z2152 98),Z3467⟩,⟨Z516,(R (R Z1392 u95 95) u123 123),Z2335,Z3737⟩,⟨Z681,Z1520,(R (R (R Z2695 u114 114) u115 115) u120 120),Z3896⟩,⟨Z941,(R u34 Z1906 34),(R Z3017 u114 114),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1242,Z2205,Z3540⟩,⟨Z558,Z1415,(R u112 Z2369 112),Z3794⟩,⟨(R u15 (R u7 Z739 7) 15),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2768,Z3917⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),(R Z3123 u128 128),(R Z4026 u87 87)⟩⟩,⟨⟨⟨(R u7 Z360 7),Z4166,(R u7 Z360 7),(R u7 Z360 7)⟩,Z1277,(R u112 Z2254 112),Z3595⟩,⟨Z612,Z1444,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3832⟩,⟨(R u112 Z819 112),(R Z1768 u39 39),(R (R Z2933 u59 59) u61 61),Z3938⟩,⟨Z1046,(R u112 Z2052 112),(R (R Z3229 u94 94) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4075 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u7 Z1132 7),(R Z2114 u97 97),Z3335⟩,⟨(R u65 Z443 65),Z1344,(R Z2301 u61 61),Z3665⟩,⟨Z651,Z1504,Z2647,Z3875⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2990,Z3984⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4122,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1201,(R u98 Z2160 98),Z3493⟩,⟨Z522,Z1397,Z2349,Z3745⟩,⟨Z706,Z1618,Z2719,Z3901⟩,⟨(R (R Z969 u87 87) u115 115),(R u34 Z1916 34),Z3087,Z4011⟩⟩,⟨⟨⟨Z288,(R (R Z4154 u115 115) u120 120),Z288,Z288⟩,Z1251,(R Z2220 u123 123),Z3559⟩,⟨(R Z563 u79 79),Z1426,Z2375,Z3803⟩,⟨(R u15 Z778 15),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2800 u114 114) u117 117) u120 120),(R Z3922 u87 87)⟩,⟨(R u82 Z1010 82),(R u119 (R u103 Z1990 103) 119),Z3196,(R Z4031 u87 87)⟩⟩,⟨⟨Z395,Z1285,Z2258,Z3614⟩,⟨Z617,Z1453,Z2499,Z3839⟩,⟨(R u112 Z823 112),Z1781,Z2947,(R Z3943 u87 87)⟩,⟨(R (R Z1075 u87 87) u117 117),Z2067,(R u63 Z3266 63),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4060 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z2083,Z3317⟩,⟨(R Z403 u71 71),(R u18 Z1297 18),(R u112 Z2266 112),Z3619⟩,⟨(R u15 Z622 15),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R Z2962 u123 123),Z3951⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4091 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1184,(R u34 Z2125 34),Z3397⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),Z2320,Z3718⟩,⟨Z664,Z1510,Z2656,Z3881⟩,⟨Z926,Z1872,Z2997,Z3991⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4129 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1230 u87 87) u120 120),Z2185,Z3506⟩,⟨(R u15 Z530 15),Z1404,(R u112 Z2359 112),Z3773⟩,⟨(R Z722 u94 94),(R Z1627 u31 31),Z2753,Z3908⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z3112,Z4016⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),(R Z4159 u117 117),(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,Z1262,Z2231,Z3577⟩,⟨Z590,Z1433,(R u112 Z2472 112),Z3817⟩,⟨(R u15 Z785 15),(R u98 Z1735 98),(R Z2880 u55 55),Z3929⟩,⟨Z1027,Z2030,(R Z3201 u61 61),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1108 82),Z2096,Z3323⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),Z2273,Z3635⟩,⟨(R u15 Z631 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2597,Z3861⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2968,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4099,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1190,(R u98 Z2145 98),Z3462⟩,⟨(R Z510 u66 66),(R Z1388 u95 95),(R (R Z2326 u111 111) u125 125),Z3724⟩,⟨(R Z668 u79 79),Z1515,Z2671,Z3885⟩,⟨Z937,(R u103 Z1893 103),Z3007,Z4003⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4141 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,(R Z2196 u59 59),Z3536⟩,⟨Z547,Z1412,Z2365,Z3787⟩,⟨(R u15 (R u7 Z729 7) 15),(R Z1631 u31 31),Z2761,(R Z3914 u120 120)⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),(R Z4163 u120 120),(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1268,(R u112 Z2250 112),Z3589⟩,⟨Z601,Z1440,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3828⟩,⟨(R u112 Z816 112),Z1746,Z2912,(R Z3935 u117 117)⟩,⟨Z1039,(R u112 (R u103 Z2042 103) 112),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4044 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1121 82),Z2106,Z3328⟩,⟨(R u1 Z426 1),(R Z1337 u94 94),(R Z2297 u61 61),Z3644⟩,⟨Z637,Z1501,(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2977,(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z186,(R Z4119 u117 117),Z186,Z186⟩,Z1197,(R u98 Z2154 98),Z3488⟩,⟨(R u15 Z517 15),(R (R Z1393 u95 95) u123 123),Z2337,Z3738⟩,⟨Z694,Z1525,(R (R (R Z2696 u114 114) u115 115) u120 120),Z3898⟩,⟨Z951,(R u34 Z1910 34),Z3071,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z275,Z4149,Z275,Z275⟩,Z1245,Z2211,Z3543⟩,⟨(R Z559 u79 79),Z1421,(R u112 Z2370 112),Z3797⟩,⟨(R u15 (R u7 Z742 7) 15),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2776,Z3918⟩,⟨(R u82 Z1007 82),Z1955,Z3177,(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4167,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1280,(R u112 Z2255 112),Z3596⟩,⟨Z613,Z1446,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3833⟩,⟨Z820,(R Z1769 u39 39),(R (R Z2934 u59 59) u61 61),Z3939⟩,⟨Z1048,(R u112 Z2055 112),(R u63 Z3235 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u7 Z1135 7),(R Z2115 u97 97),Z3337⟩,⟨(R u65 Z446 65),Z1349,(R Z2302 u61 61),Z3670⟩,⟨Z652,Z1506,Z2652,Z3876⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1840 98),Z2991,Z3985⟩⟩,⟨⟨⟨Z194,Z4123,Z194,Z194⟩,Z1202,(R u98 Z2161 98),Z3495⟩,⟨(R u15 Z524 15),Z1399,(R Z2351 u48 48),Z3756⟩,⟨(R Z718 u94 94),Z1619,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z970,(R u34 Z1917 34),(R Z3092 u59 59),Z4012⟩⟩,⟨⟨⟨Z293,(R Z4155 u115 115),Z293,Z293⟩,Z1254,(R (R Z2221 u111 111) u123 123),Z3560⟩,⟨(R Z564 u79 79),Z1427,Z2380,Z3805⟩,⟨(R u15 Z779 15),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2802 u114 114) u117 117) u120 120),Z3923⟩,⟨(R u82 Z1011 82),(R u119 (R u103 Z1996 103) 119),Z3197,(R Z4032 u87 87)⟩⟩,⟨⟨Z396,Z1286,Z2259,Z3615⟩,⟨Z618,Z1455,Z2511,Z3840⟩,⟨(R Z824 u79 79),(R u103 Z1790 103),Z2948,Z3944⟩,⟨Z1076,Z2074,(R u63 Z3268 63),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4061 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z2091,Z3318⟩,⟨(R Z404 u71 71),(R u18 Z1299 18),(R u112 Z2267 112),Z3620⟩,⟨Z625,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4093 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1186,(R u34 Z2128 34),Z3437⟩,⟨Z498,Z1370,(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨(R Z665 u79 79),Z1512,Z2664,Z3882⟩,⟨Z934,(R Z1874 u39 39),Z2998,Z3995⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4130,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1231 u87 87) u120 120),(R Z2191 u59 59),Z3517⟩,⟨(R u15 Z531 15),Z1406,Z2361,Z3774⟩,⟨(R Z723 u94 94),(R Z1628 u31 31),Z2755,Z3910⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),Z3113,(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),(R Z4160 u117 117),(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,Z1264,Z2233,Z3578⟩,⟨Z592,Z1437,(R u112 Z2474 112),Z3823⟩,⟨Z788,(R u98 Z1736 98),(R Z2881 u55 55),Z3930⟩,⟨Z1032,(R (R Z2033 u39 39) u48 48),Z3220,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),Z2097,Z3324⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2276,Z3639⟩,⟨(R u15 Z632 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2598,Z3862⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z2969,Z3958⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,Z1191,(R u98 Z2148 98),Z3463⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R Z670 u79 79),Z1516,Z2673,Z3886⟩,⟨Z938,(R (R Z1903 u97 97) u117 117),(R Z3015 u114 114),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4143 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,Z2198,Z3538⟩,⟨Z548,Z1413,(R u112 Z2367 112),Z3789⟩,⟨(R u15 (R u7 Z735 7) 15),Z1649,Z2762,Z3915⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R Z3121 u123 123),(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u39 39),(R Z4164 u120 120),(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1273,Z2252,Z3591⟩,⟨Z607,Z1441,(R u112 (R Z2483 u111 111) 112),Z3829⟩,⟨Z817,Z1754,Z2921,(R Z3936 u120 120)⟩,⟨Z1043,(R u103 Z2044 103),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4073 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1126 u94 94),Z2109,Z3331⟩,⟨(R u65 Z437 65),Z1341,(R Z2299 u61 61),Z3651⟩,⟨Z638,Z1502,(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2978,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4120 u120 120),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1199,(R u98 Z2157 98),Z3489⟩,⟨(R u15 Z518 15),Z1394,Z2339,Z3739⟩,⟨Z701,Z1606,Z2707,Z3899⟩,⟨(R (R Z965 u87 87) u115 115),(R u34 Z1911 34),Z3085,(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z283,Z4151,Z283,Z283⟩,Z1247,(R (R Z2217 u111 111) u123 123),Z3546⟩,⟨(R Z560 u79 79),Z1424,(R u112 Z2371 112),Z3800⟩,⟨(R (R u15 Z747 15) u31 31),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2779,Z3920⟩,⟨(R u82 Z1008 82),(R u103 Z1985 103),Z3194,(R (R Z4029 u87 87) u117 117)⟩⟩,⟨⟨Z373,Z1282,(R u112 Z2256 112),Z3602⟩,⟨Z614,Z1447,(R (R u112 Z2487 112) u128 128),Z3835⟩,⟨(R u112 Z821 112),(R u103 Z1777 103),(R (R Z2935 u59 59) u61 61),Z3941⟩,⟨Z1057,Z2064,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4077,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u7 Z1141 7),(R Z2116 u97 97),Z3339⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),Z2307,Z3691⟩,⟨Z653,Z1507,Z2653,Z3877⟩,⟨Z917,Z1850,Z2992,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4125,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1205,(R u98 Z2163 98),Z3496⟩,⟨(R u15 Z525 15),Z1400,(R u112 Z2356 112),Z3763⟩,⟨Z719,Z1623,(R (R Z2722 u55 55) u61 61),Z3903⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),(R Z3093 u59 59),Z4013⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4156 u115 115),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1256,(R (R Z2222 u111 111) u123 123),Z3572⟩,⟨Z565,Z1429,(R u63 Z2394 63),Z3806⟩,⟨(R u15 Z780 15),(R u34 (R u1 Z1668 1) 34),Z2870,Z3924⟩,⟨(R u82 Z1012 82),(R (R u103 (R Z2006 u71 71) 103) u111 111),(R Z3198 u61 61),(R Z4033 u87 87)⟩⟩,⟨⟨(R Z400 u71 71),Z1288,(R u112 Z2261 112),Z3616⟩,⟨(R u15 Z619 15),Z1464,Z2512,Z3847⟩,⟨Z830,(R (R Z1796 u97 97) u115 115),(R (R Z2959 u123 123) u125 125),Z3945⟩,⟨(R u18 Z1077 18),Z2076,(R u63 Z3269 63),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),Z2093,Z3319⟩,⟨Z405,(R u18 Z1303 18),(R u112 Z2268 112),Z3632⟩,⟨Z628,(R (R Z1494 u94 94) u95 95),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2965,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4095 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,(R u34 Z2131 34),Z3458⟩,⟨(R Z507 u66 66),Z1375,(R Z2324 u111 111),Z3721⟩,⟨(R Z666 u79 79),Z1513,Z2665,Z3883⟩,⟨Z935,(R u103 Z1880 103),Z3003,Z3996⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4131,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1232 u87 87) u120 120),(R Z2193 u59 59),Z3521⟩,⟨Z532,Z1407,Z2362,Z3784⟩,⟨(R u15 Z725 15),(R Z1629 u31 31),Z2756,(R Z3912 u115 115)⟩,⟨(R u18 Z984 18),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),(R Z4161 u117 117),(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,Z1265,Z2239,Z3579⟩,⟨Z597,Z1438,(R u112 Z2476 112),Z3826⟩,⟨Z789,(R u98 Z1739 98),(R Z2883 u55 55),Z3932⟩,⟨Z1037,(R u112 (R u103 Z2039 103) 112),(R (R Z3224 u125 125) u128 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4068,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1114 82),Z2102,Z3325⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),Z2281,Z3641⟩,⟨(R u15 Z633 15),(R (R Z1498 u94 94) u125 125),Z2610,Z3864⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),Z2971,Z3959⟩⟩,⟨⟨⟨Z174,Z4116,Z174,Z174⟩,Z1192,(R u98 Z2151 98),Z3465⟩,⟨(R u15 Z513 15),(R (R Z1390 u95 95) u123 123),Z2329,Z3735⟩,⟨Z671,Z1519,Z2693,Z3895⟩,⟨Z940,Z1905,(R Z3016 u114 114),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4145 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1239,Z2200,Z3539⟩,⟨Z554,Z1414,(R u112 Z2368 112),Z3793⟩,⟨(R u15 Z737 15),(R (R Z1653 u94 94) u95 95),Z2767,Z3916⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z353,Z4165,Z353,Z353⟩,Z1274,Z2253,Z3594⟩,⟨Z610,Z1442,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3830⟩,⟨(R u112 Z818 112),Z1766,Z2922,Z3937⟩,⟨Z1044,(R u112 (R u103 Z2046 103) 112),(R (R Z3228 u94 94) u125 125),(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4074 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1130,(R Z2112 u97 97),Z3333⟩,⟨(R u65 Z440 65),Z1343,(R Z2300 u61 61),Z3661⟩,⟨Z650,Z1503,(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2989,Z3983⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4121,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1200,(R u98 Z2158 98),Z3491⟩,⟨(R u15 Z519 15),Z1395,Z2348,Z3741⟩,⟨Z704,Z1617,Z2710,(R Z3900 u87 87)⟩,⟨(R (R Z966 u87 87) u115 115),(R u34 Z1912 34),Z3086,(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z287,(R (R Z4153 u115 115) u117 117),Z287,Z287⟩,Z1248,(R (R Z2219 u111 111) u123 123),Z3553⟩,⟨(R Z561 u79 79),Z1425,Z2374,Z3801⟩,⟨Z777,(R (R Z1657 u95 95) u128 128),Z2799,Z3921⟩,⟨(R u82 Z1009 82),(R u119 (R u103 Z1987 103) 119),Z3195,(R (R Z4030 u87 87) u120 120)⟩⟩,⟨⟨Z379,Z1283,Z2257,Z3613⟩,⟨Z615,Z1452,Z2488,Z3837⟩,⟨(R u112 Z822 112),(R u103 Z1779 103),(R (R Z2938 u59 59) u61 61),Z3942⟩,⟨(R (R Z1072 u87 87) u117 117),Z2065,(R u63 Z3265 63),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4078,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3341⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),Z2309,Z3696⟩,⟨Z654,Z1508,Z2654,Z3879⟩,⟨Z922,Z1852,Z2994,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4127 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1222,Z2170,Z3498⟩,⟨Z528,Z1401,(R u112 Z2357 112),Z3765⟩,⟨(R Z720 u94 94),Z1624,(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R Z3094 u59 59),Z4014⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4157 u115 115),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1259,Z2223,Z3574⟩,⟨Z569,Z1430,(R u63 (R u15 Z2398 15) 63),Z3810⟩,⟨(R u15 Z782 15),(R u34 (R u1 Z1669 1) 34),Z2871,Z3925⟩,⟨Z1023,Z2011,(R Z3199 u61 61),Z4034⟩⟩,⟨⟨(R Z401 u71 71),(R u18 Z1290 18),(R u112 Z2262 112),Z3617⟩,⟨(R u15 Z620 15),(R (R Z1469 u31 31) u61 61),(R (R (R (R Z2537 u97 97) u114 114) u115 115) u117 117),Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R (R Z2960 u123 123) u125 125),Z3946⟩,⟨(R u18 Z1081 18),Z2077,(R u63 Z3271 63),Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
