import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1515577) (lf 16242229475) (lf 3473779)) (node (lf 7674638247921714299016) (lf 6912794631) (lf 62129722695761) (lf 133051376877596)) (node (lf 121508719730837) (lf 16174948557) (lf 1121531563521933528) (lf 133056611369066)) (node (lf 58827831861259) (lf 136904298930389) (lf 3506487) (lf 58827831861259))) (node (node (lf 13356032135) (lf 33539064487963) (lf 1044962122311188646) (lf 3375485)) (node (lf 14161240211) (lf 15638143177) (lf 1666395641519816786) (lf 1425509)) (node (lf 6509830173) (lf 7718215763) (lf 139104597410012) (lf 6509830173)) (node (lf 96218744414351) (lf 190221015138330) (lf 3342661) (lf 96218744414351))) (node (node (lf 13624254603) (lf 68723570860077) (lf 16712016073) (lf 102264245534736)) (node (lf 188423) (lf 7315628109) (lf 2007157) (lf 138550679928886)) (node (lf 15100813465) (lf 16443416787) (lf 3293443) (lf 15100813465)) (node (lf 32439284441139) (lf 123709890928797) (lf 3539291) (lf 32439284441139))) (node (node (lf 1215980696489771014) (lf 12617908384) (lf 1941613) (lf 126454038577176)) (node (lf 237595) (lf 14966939791) (lf 16712130743) (lf 126458870415456)) (node (lf 15503646887) (lf 1777753) (lf 3440927) (lf 15503646887)) (node (lf 3825639475) (lf 123710025179297) (lf 3309929) (lf 3825639475)))) (node (node (node (lf 9799024774) (lf 1405154423445291032) (lf 893029) (lf 3309941)) (node (lf 1812127763) (lf 126457260597382) (lf 13577380161132188991536) (lf 12214255651)) (node (lf 8117414157133615939724) (lf 14027399313) (lf 1121530463204868280) (lf 136355548954736)) (node (lf 129205167055019) (lf 123709622395033) (lf 3440955) (lf 129205167055019))) (node (node (lf 84122371432583) (lf 1414163272303001626) (lf 66528037642343) (lf 3506557)) (node (lf 117108525670547) (lf 7181279307) (lf 135806129692899) (lf 16241770610)) (node (lf 18143888220177) (lf 133604958691475) (lf 3129472) (lf 18143888220177)) (node (lf 96218677297294) (lf 8389402717) (lf 3342667) (lf 96218677297294))) (node (node (lf 13624369291) (lf 11658617006051033448476) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 100615582834823) (lf 13758980237) (lf 112434528969722038816768052) (lf 126456320278586)) (node (lf 352291) (lf 16443482325) (lf 3482023) (lf 352291)) (node (lf 63225878470707) (lf 139103053717661) (lf 3440993) (lf 63225878470707))) (node (node (lf 11745239183) (lf 614467) (lf 68727060930637) (lf 136349643374616)) (node (lf 221195) (lf 122059750981774) (lf 1117028513516142774) (lf 136354475212896)) (node (lf 1450151) (lf 6510288969) (lf 3178789) (lf 1450151)) (node (lf 7852204085) (lf 123709622460577) (lf 3244397) (lf 7852204085)))) (node (node (node (lf 4764852231) (lf 12416639129) (lf 57731273252903) (lf 3408249)) (node (lf 5570256915) (lf 5973352521) (lf 132507057856721) (lf 15704342563)) (node (lf 1288047087359016974) (lf 132506252353741) (lf 14020102025498824900668) (lf 138555109113976)) (node (lf 128655344124075) (lf 1117012018828214424) (lf 3326269) (lf 128655344124075))) (node (node (lf 1138699) (lf 103916399583387) (lf 13282196226605860028488) (lf 3441023)) (node (lf 1237015) (lf 15772246155) (lf 135805995344083) (lf 12214362166)) (node (lf 88521223381137) (lf 5973385299) (lf 8658067569) (lf 88521223381137)) (node (lf 11879702673) (lf 6241755165) (lf 3424599) (lf 11879702673))) (node (node (lf 24740957921293) (lf 16980091037) (lf 130307900334283) (lf 85772107743256)) (node (lf 6789122479188201341064) (lf 15906480269) (lf 136905641320661) (lf 136351925076026)) (node (lf 1368103) (lf 5973368903) (lf 3424519) (lf 1368103)) (node (lf 102816619585683) (lf 1843297) (lf 3539297) (lf 102816619585683))) (node (node (lf 82208726765350394861289480) (lf 696397) (lf 139104396091627) (lf 100066027552796)) (node (lf 85772310036618) (lf 62128917192781) (lf 70926620893241) (lf 16643981413)) (node (lf 1515697) (lf 5973286937) (lf 3309863) (lf 1515697)) (node (lf 1396146674501828630) (lf 1013431976446263456) (lf 3375473) (lf 1396146674501828630)))) (node (node (node (lf 10134610055) (lf 2039993) (lf 1612345848116068390) (lf 3506553)) (node (lf 14161191059) (lf 15638012103) (lf 132506990543024) (lf 12215238710)) (node (lf 157231907782670) (lf 132506252353681) (lf 139104664527069) (lf 157231907782670)) (node (lf 4094042157) (lf 5570650139) (lf 3195205) (lf 4094042157))) (node (node (lf 5033287691) (lf 103366643761306) (lf 16712016103) (lf 83572547584016)) (node (lf 3691192343) (lf 6241755211) (lf 1108019665061036210) (lf 128655075131446)) (node (lf 123705863938193) (lf 7852466261) (lf 8657969249) (lf 123705863938193)) (node (lf 1450129) (lf 68725987057741) (lf 3359067) (lf 1450129))) (node (node (lf 112160656171146) (lf 12416589985) (lf 129758144512202) (lf 102264782405656)) (node (lf 7969822190145161560200) (lf 14027382927) (lf 138554908754132) (lf 16241279043)) (node (lf 12282355879) (lf 188022394601542) (lf 3490065) (lf 12282355879)) (node (lf 102266796662930) (lf 12986944727638820388896) (lf 3359079) (lf 102266796662930))) (node (node (lf 114908697043081) (lf 1745101) (lf 131957302051020) (lf 10469810204)) (node (lf 85837127663781805736280076) (lf 53331750363153) (lf 13872528070709319761976) (lf 133056342933606)) (node (lf 1908921) (lf 66526963769417) (lf 3162419) (lf 1908921)) (node (lf 1107986675685277862) (lf 106994141352965631956762658) (lf 3506545) (lf 1107986675685277862))))) (node (node (node (node (lf 1138823) (lf 31339772813337) (lf 16242262243) (lf 3506547)) (node (lf 7674638256168252850312) (lf 12027736542807803314182) (lf 70926084153425) (lf 136349911810076)) (node (lf 121508719730829) (lf 14027432081) (lf 1121531563521933496) (lf 136355146301546)) (node (lf 10994520700901422022666) (lf 123709622493337) (lf 3522871) (lf 10994520700901422022666))) (node (node (lf 7305658333200028598407) (lf 32439015923739) (lf 1108013067185733798) (lf 3391869)) (node (lf 14161436819) (lf 14564270217) (lf 1666395641519816754) (lf 15436464230)) (node (lf 2214797329) (lf 942163) (lf 139104597409980) (lf 2214797329)) (node (lf 96768768688294) (lf 1810525) (lf 3162439) (lf 96768768688294))) (node (node (lf 10403045515) (lf 68723570860061) (lf 1925227) (lf 123154966773776)) (node (lf 450583) (lf 14027432139) (lf 68727597867123) (lf 12482797626)) (node (lf 15100813457) (lf 14832836821) (lf 3326211) (lf 15100813457)) (node (lf 63225610018867) (lf 139103322218701) (lf 3318163) (lf 63225610018867))) (node (node (lf 9731956875) (lf 12349472928) (lf 68727060930667) (lf 128653061865496)) (node (lf 3959660571) (lf 14966907023) (lf 16577880295) (lf 128657893703776)) (node (lf 100617059360903) (lf 6510288981) (lf 3473695) (lf 100617059360903)) (node (lf 4094074931) (lf 123709890961617) (lf 3391851) (lf 4094074931)))) (node (node (node (lf 1105927) (lf 1515703) (lf 958565) (lf 3342709)) (node (lf 3422740499) (lf 1646665) (lf 13577312604388730732592) (lf 12482723875)) (node (lf 8117414155484147122316) (lf 16175079633) (lf 2072701) (lf 138554572243056)) (node (lf 129204361715851) (lf 136904298930329) (lf 3473723) (lf 129204361715851))) (node (node (lf 10268844169) (lf 1414163272302936090) (lf 62129454243913) (lf 3359103)) (node (lf 117108525703317) (lf 7181262859) (lf 135806129692883) (lf 16644423800)) (node (lf 53328528777241) (lf 16242082003) (lf 2023647) (lf 53328528777241)) (node (lf 1450033) (lf 6510321693) (lf 3211601) (lf 1450033))) (node (node (lf 13624500363) (lf 12685107357) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 100065759912082) (lf 14832771277) (lf 112434676543674628493180980) (lf 128655343566906)) (node (lf 417827) (lf 14832803989) (lf 3514795) (lf 417827)) (node (lf 63225610002451) (lf 139103053652125) (lf 3473761) (lf 63225610002451))) (node (node (lf 11745222795) (lf 680003) (lf 68727060930605) (lf 138548666662936)) (node (lf 483355) (lf 122059750949006) (lf 2039929) (lf 138553498501216)) (node (lf 1515687) (lf 8120967257) (lf 3195173) (lf 1515687)) (node (lf 7852236853) (lf 1013431976714764496) (lf 3309933) (lf 7852236853)))) (node (node (node (lf 4764917767) (lf 16711622839) (lf 56631493189671) (lf 3424633)) (node (lf 10134659219) (lf 7047094345) (lf 132507057856689) (lf 16241279011)) (node (lf 157232310468630) (lf 123709085556881) (lf 14020102025498824769596) (lf 157232310468630)) (node (lf 128655344099466) (lf 1117015867454455960) (lf 3350935) (lf 128655344099466))) (node (node (lf 2885787659) (lf 102816351084699) (lf 136905372803303) (lf 3473791)) (node (lf 1677910035) (lf 128656552321162) (lf 135805995344051) (lf 123157516910646)) (node (lf 10805813401) (lf 6241820755) (lf 8658067553) (lf 10805813401)) (node (lf 16174686383) (lf 8389369885) (lf 3473751) (lf 16174686383))) (node (node (lf 42333143965709) (lf 138551150198940) (lf 130307900334251) (lf 10200834072)) (node (lf 7969822190145161576596) (lf 14966989003) (lf 139104664576213) (lf 138550948364346)) (node (lf 56628540137479) (lf 5973368855) (lf 3326217) (lf 56628540137479)) (node (lf 133603213631667) (lf 53332555800657) (lf 3162467) (lf 133603213631667))) (node (node (lf 82209907429036952849072140) (lf 11953940565911115726914) (lf 132507057873101) (lf 102265050841116)) (node (lf 102265051635858) (lf 53331750395921) (lf 13872528070710125199448) (lf 16912449637)) (node (lf 1450121) (lf 8120901657) (lf 3326247) (lf 1450121)) (node (lf 1396146674501730326) (lf 1859683) (lf 3441009) (lf 1396146674501730326)))) (node (node (node (lf 11208351879) (lf 16711622809) (lf 1612345298024710182) (lf 3539321)) (node (lf 10403111059) (lf 13490512009) (lf 132506722107568) (lf 12483674170)) (node (lf 1318945) (lf 8855446076609772716176) (lf 139104664527037) (lf 1318945)) (node (lf 7315267629) (lf 190221686292554) (lf 3227973) (lf 7315267629))) (node (node (lf 5033385995) (lf 102816283967642) (lf 136905372803273) (lf 85771570872336)) (node (lf 3691175955) (lf 7315497035) (lf 1108019665060905138) (lf 131953610063926)) (node (lf 15100813469) (lf 7852499029) (lf 3162371) (lf 15100813469)) (node (lf 1974449) (lf 53332555702301) (lf 3391835) (lf 1974449))) (node (node (lf 1171471) (lf 103366442483872) (lf 129758144512170) (lf 10201096216)) (node (lf 1269787) (lf 14966988943) (lf 138555110105300) (lf 16643981379)) (node (lf 11745419399) (lf 188022394601494) (lf 3391773) (lf 11745419399)) (node (lf 133053390700723) (lf 12987084341976316444704) (lf 3424615) (lf 133053390700723))) (node (node (lf 114910844559501) (lf 14228750536) (lf 138554371817676) (lf 126454307012636)) (node (lf 121506840682651) (lf 62128917192721) (lf 136905775554777) (lf 136354877866086)) (node (lf 1044936280432230536) (lf 53332287234073) (lf 3309875) (lf 1044936280432230536)) (node (lf 1107986675685277846) (lf 106994141370980030466244642) (lf 3359091) (lf 1107986675685277846))))) (node (node (node (node (lf 1204359) (lf 66524279136309) (lf 827491) (lf 3539315)) (node (lf 7674638256168252833928) (lf 15503794375) (lf 70926084153393) (lf 138548935098396)) (node (lf 8117288054694580748428) (lf 15101206729) (lf 1121531563521802424) (lf 138554169589866)) (node (lf 10994736873683535806474) (lf 136903762026649) (lf 3211577) (lf 10994736873683535806474))) (node (node (lf 13745036271623) (lf 11584825526706189451290) (lf 1108012517094375590) (lf 3416479)) (node (lf 7748434236364146507923) (lf 8560262142083443769480) (lf 1666395641519685682) (lf 15704899690)) (node (lf 6509830169) (lf 679955) (lf 139104597278908) (lf 6509830169)) (node (lf 96768768688270) (lf 6510321749) (lf 3342663) (lf 96768768688270))) (node (node (lf 11476787339) (lf 68723570810909) (lf 59930565173323) (lf 126453501706256)) (node (lf 3691175943) (lf 14832738507) (lf 66528306159669) (lf 123157785346106)) (node (lf 1008894837687255184) (lf 16443449557) (lf 3350935) (lf 1008894837687255184)) (node (lf 63225878454323) (lf 123709890863261) (lf 3375457) (lf 63225878454323))) (node (node (lf 96216999387271) (lf 103366442483872) (lf 62129722712109) (lf 131951596797976)) (node (lf 3959644179) (lf 122059750981830) (lf 16577880247) (lf 131956428636256)) (node (lf 127005875364007) (lf 8120901717) (lf 3490079) (lf 127005875364007)) (node (lf 7852171315) (lf 123709890961569) (lf 3457387) (lf 7852171315)))) (node (node (node (lf 1543626759) (lf 12416639129) (lf 1892455) (lf 3252619)) (node (lf 5570224147) (lf 5436416071) (lf 13577380161132188794928) (lf 15033172003)) (node (lf 2214813719) (lf 15101206673) (lf 68727329366109) (lf 136355683172466)) (node (lf 129205167022219) (lf 136903761928345) (lf 3506491) (lf 129205167022219))) (node (node (lf 13490069641) (lf 1414162721943142426) (lf 66528037642313) (lf 3383707)) (node (lf 116558702747794) (lf 12175328511995280900106) (lf 134706483716307) (lf 16912859260)) (node (lf 53328528777233) (lf 14228807826) (lf 2015454) (lf 53328528777233)) (node (lf 62125695672337) (lf 8389369941) (lf 3359063) (lf 62125695672337))) (node (node (lf 7453250302387237781643) (lf 16980091067) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 100065759912070) (lf 15906513101) (lf 112434676557187076642734132) (lf 131953878499386)) (node (lf 811043) (lf 16443416725) (lf 3547567) (lf 811043)) (node (lf 92484965266054652776169490) (lf 1135028616360984732) (lf 3490145) (lf 92484965266054652776169490))) (node (node (lf 11745222791) (lf 811075) (lf 110016382146554406048989228) (lf 10469269532)) (node (lf 102814874558611) (lf 122059348295822) (lf 70926621122617) (lf 15704342629)) (node (lf 1368201) (lf 6510288921) (lf 3309861) (lf 1368201)) (node (lf 1499191) (lf 1013431976714764448) (lf 3342701) (lf 1499191)))) (node (node (node (lf 79187223900077411688054791) (lf 136901614297241) (lf 1612345848116297798) (lf 3449251)) (node (lf 10403094675) (lf 14027399367) (lf 132506990739664) (lf 16643981347)) (node (lf 157232310468622) (lf 132506252353737) (lf 14020102025498287898684) (lf 157232310468622)) (node (lf 4094009387) (lf 6241804363) (lf 3547567) (lf 4094009387))) (node (node (lf 1812062219) (lf 103366643826858) (lf 16175145191) (lf 3506559)) (node (lf 3691192343) (lf 1679437) (lf 133605898215603) (lf 12214640694)) (node (lf 123705863938201) (lf 7852433491) (lf 8658034801) (lf 123705863938201)) (node (lf 11879702673) (lf 68725987057749) (lf 3490135) (lf 11879702673))) (node (node (lf 86321394720907) (lf 12685090977) (lf 130307900137643) (lf 11678187544)) (node (lf 7969822186296669536392) (lf 14027415695) (lf 139104933028053) (lf 15033172035)) (node (lf 1324087979878400006) (lf 5973270551) (lf 3244303) (lf 1324087979878400006)) (node (lf 133602945163411) (lf 53332287299617) (lf 3309923) (lf 133602945163411))) (node (node (lf 114908697059469) (lf 1679561) (lf 139104127639757) (lf 10469531676)) (node (lf 102265051635850) (lf 62127843418129) (lf 13872528070710125199416) (lf 128658296356966)) (node (lf 1908913) (lf 66526963769429) (lf 3309867) (lf 1908913)) (node (lf 1396146124410372118) (lf 63229100089443) (lf 3457393) (lf 1396146124410372118)))) (node (node (node (lf 13355835527) (lf 16711622809) (lf 1108013067185963206) (lf 3187075)) (node (lf 12013723795) (lf 14564335817) (lf 1990771) (lf 1425475)) (node (lf 2214830105) (lf 1728595) (lf 139104664395965) (lf 2214830105)) (node (lf 7315365933) (lf 190221686292506) (lf 3260741) (lf 7315365933))) (node (node (lf 5033517067) (lf 1548349) (lf 16712081641) (lf 11678122000)) (node (lf 188435) (lf 6241787981) (lf 1099011914909499570) (lf 133053121708086)) (node (lf 10805780625) (lf 14564368595) (lf 3187075) (lf 10805780625)) (node (lf 16174686353) (lf 68725987057693) (lf 3440987) (lf 16174686353))) (node (node (lf 1140973579) (lf 12617973936) (lf 129758144315562) (lf 123155503644696)) (node (lf 1946378259) (lf 14966939847) (lf 16712130803) (lf 16912449603)) (node (lf 15503581351) (lf 188022394503190) (lf 3359007) (lf 15503581351)) (node (lf 133053122240658) (lf 12987084341976316379168) (lf 3457383) (lf 133053122240658))) (node (node (lf 114910844559497) (lf 1630279) (lf 138554573168844) (lf 128653330300956)) (node (lf 103914386186381) (lf 12396716465226405969936) (lf 136905775456473) (lf 138553901154406)) (node (lf 1400875) (lf 66526963769369) (lf 3408183) (lf 1400875)) (node (lf 1107986675685179542) (lf 133606435250403) (lf 3391859) (lf 1107986675685179542))))) (node (node (node (node (lf 1204363) (lf 66524279136281) (lf 860261) (lf 3277173)) (node (lf 1204243) (lf 15503777927) (lf 13577380161132188991568) (lf 1425443)) (node (lf 8117414157133615939732) (lf 16174948553) (lf 1121531562716496056) (lf 133057014022256)) (node (lf 102816082649227) (lf 136904298930377) (lf 3391803) (lf 102816082649227))) (node (node (lf 1188989885655097350) (lf 1414163272303001642) (lf 1908841) (lf 3441021)) (node (lf 86321931657363) (lf 1663051) (lf 1666395090623021106) (lf 16107552880)) (node (lf 6509830161) (lf 7718199315) (lf 139104060407996) (lf 6509830161)) (node (lf 96768768655502) (lf 6510321741) (lf 3162443) (lf 96768768655502))) (node (node (lf 13624270987) (lf 68723570745373) (lf 59930564976683) (lf 128652524994576)) (node (lf 100615582834835) (lf 15906480331) (lf 68727597867061) (lf 12483076154)) (node (lf 319523) (lf 14564368533) (lf 3449251) (lf 319523)) (node (lf 32439284424723) (lf 139103322218653) (lf 3408225) (lf 32439284424723))) (node (node (lf 9731956871) (lf 581699) (lf 68726792478797) (lf 133051108442136)) (node (lf 221203) (lf 114362766901390) (lf 16577781943) (lf 133055940280416)) (node (lf 127005338427527) (lf 5973385241) (lf 3522847) (lf 127005338427527)) (node (lf 4094107701) (lf 123709890896033) (lf 3539307) (lf 4094107701)))) (node (node (node (lf 2617368583) (lf 16711622839) (lf 57731273482311) (lf 3375481)) (node (lf 3422773267) (lf 7047028807) (lf 13577380161131920359472) (lf 15435874339)) (node (lf 1812127759) (lf 16174948497) (lf 14020102025498824900700) (lf 138554706460786)) (node (lf 102266259726474) (lf 1008925627771322520) (lf 3522875) (lf 102266259726474))) (node (node (lf 900803498022609030) (lf 103916399648939) (lf 13282160193960349040712) (lf 3408255)) (node (lf 116558702772373) (lf 15772262603) (lf 134706483716275) (lf 102266795671606)) (node (lf 53328528744465) (lf 1744981) (lf 8658067577) (lf 53328528744465)) (node (lf 1450159) (lf 6241820701) (lf 3408215) (lf 1450159))) (node (node (lf 15944059559947) (lf 139100906021021) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 100065692762246) (lf 15906611405) (lf 139104933028083) (lf 133053390143546)) (node (lf 1315106070263595042) (lf 9003002018649834406036) (lf 3383707) (lf 1315106070263595042)) (node (lf 92487031319405306755432466) (lf 1843423) (lf 3514795) (lf 92487031319405306755432466))) (node (node (lf 783705509597364358) (lf 630857) (lf 110016824868412175078228012) (lf 11678220316)) (node (lf 102814874558603) (lf 1712209) (lf 70926621024313) (lf 16241279077)) (node (lf 1908903) (lf 8120901705) (lf 3326245) (lf 1908903)) (node (lf 1396146674501828646) (lf 1013431976714698912) (lf 3285391) (lf 1396146674501828646)))) (node (node (node (lf 9597689991) (lf 1515673) (lf 1612345848116297766) (lf 3473785)) (node (lf 12013707411) (lf 14564270279) (lf 132506990739632) (lf 16912449571)) (node (lf 157232310435854) (lf 123709085524113) (lf 114852675792886373586534460) (lf 157232310435854)) (node (lf 3020251149) (lf 6241804315) (lf 3178821) (lf 3020251149))) (node (node (lf 2885804043) (lf 103366643826842) (lf 136904835915977) (lf 3539327)) (node (lf 204823) (lf 5436448843) (lf 1108019665061036242) (lf 126456051843126)) (node (lf 10805813393) (lf 6241853525) (lf 8658034785) (lf 10805813393)) (node (lf 16174686383) (lf 53332555767837) (lf 3539287) (lf 16174686383))) (node (node (lf 112159850864778) (lf 12685025441) (lf 129207851638955) (lf 100065759117336)) (node (lf 7969822190145161576584) (lf 14966988999) (lf 136355885498580) (lf 15704342595)) (node (lf 1324114368157466630) (lf 5570617367) (lf 3457297) (lf 1324114368157466630)) (node (lf 133603213598867) (lf 12987084341976316444752) (lf 3342691) (lf 133603213598867))) (node (node (lf 114909770817679) (lf 1745097) (lf 139104396091597) (lf 123155772080156)) (node (lf 33537319477275) (lf 62128917192777) (lf 13872528070710125068344) (lf 131956831289446)) (node (lf 1515657) (lf 53332287332377) (lf 3326251) (lf 1515657)) (node (lf 828762948696850582) (lf 106993846205060452603936802) (lf 3482023) (lf 828762948696850582)))) (node (node (node (lf 11208417415) (lf 1531963) (lf 1108013067185963174) (lf 3219847)) (node (lf 12013756563) (lf 15638077641) (lf 64329148424243) (lf 15033811040)) (node (lf 2214830097) (lf 696403) (lf 139104127525053) (lf 2214830097)) (node (lf 97318524510351) (lf 190221686226970) (lf 3293509) (lf 97318524510351))) (node (node (lf 9597722763) (lf 33539064504349) (lf 16175145161) (lf 100065222246416)) (node (lf 3691175943) (lf 7315529805) (lf 1108019114164240562) (lf 136351656640566)) (node (lf 123705863905425) (lf 14832804051) (lf 3227907) (lf 123705863905425)) (node (lf 1466419) (lf 139103322218709) (lf 3490139) (lf 1466419))) (node (node (lf 1140973575) (lf 12617973920) (lf 129207784521898) (lf 10201374744)) (node (lf 3959660571) (lf 13624729743) (lf 16712130791) (lf 15033213024)) (node (lf 12282290311) (lf 188021991850006) (lf 3408159) (lf 12282290311)) (node (lf 133053390676114) (lf 12987084341976047943712) (lf 3211625) (lf 133053390676114))) (node (node (lf 6493974569610265067656) (lf 6912811079) (lf 1974385) (lf 131951865233436)) (node (lf 121508719763613) (lf 15101206733) (lf 136905641238745) (lf 131957099724906)) (node (lf 58827831877675) (lf 66526426767385) (lf 3424567) (lf 58827831877675)) (node (lf 1107986125593821334) (lf 15705358563) (lf 3424627) (lf 1107986125593821334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ea389c40908dd 0xa541744715853a 0x18b42ec471785da 0x1c6e316855c8e33) (w 0x1c7637084290dd1 0x8da38fc0eb0225 0x1854309472181b6 0x184c30a85f28e47)) (q (w 0x1c9e07586c48e4b 0x1722394c3fd0839 0x1cb6309872b8c2a 0x10a4279472f87be) (w 0x1cce38d85c48e63 0x1cd62a7862b0a51 0x171439bc62d0c55 0xf7c39dc5290e73))) (q (q (w 0x1c6638c860e8e7b 0x191637b82fb0c89 0x53c2cf85c30ad9 0x15242ee473f84e6) (w 0x183a3a1c41b0e83 0x1d1629487378e6e 0x18b42f847478e62 0xc0c184827a8e93)) (q (w 0x1d2e2a685668613 0x11bc2cd860d0bd1 0x173c2ac446f84e6 0x166e0e981fa8ab3) (w 0x14a22f4c0db0471 0x153431b474d8c6a 0x1d462b3874f8a52 0xbaa3a9c0c30e3d)))) (q (q (q (w 0x3ac08a475584fa 0x1d661b5873c8eaf 0x15e23adc1d70011 0x1d242ec45798c3a) (w 0xc0413d45d9890e 0x11c22e4749852a 0x8f4390475d834a 0x49405a81168e43)) (q (w 0x1d8623884948ebf 0x1d8e128824b0da5 0x1d9631186250b8d 0x18823b3c30b07e1) (w 0x173c2e647698a9e 0x1db618a83f08ed7 0x15722a3c5470afd 0x1ccc1ee455d8ed2))) (q (q (w 0x223b4c1110aff 0x16e2077c0ed01de 0x1dc62e2876f8c5a 0x161a3b9c54b0b19) (w 0x1dd62af85878c4a 0x18823b9c7730b7d 0xc1413d47778ede 0xfb41f883c3077e)) (q (w 0x1dee31885288ef3 0x9ec1e182ff07dd 0xf3c3bc83890706 0x1d3e3a785828efb) (w 0x1dfe1e183bf04f5 0x3ce07a800701e5 0x8a207ac2ff04f5 0x152c2c04781837e))))) (q (q (q (q (w 0x16c23c1c56503e6 0x1e1e2b087858c2a 0x18b42d6478986ba 0x15823c6c60f0f17) (w 0xdac35f478f8a8e 0x1e2c2e247918d66 0x1e5631286228f27 0x1b022a5c54b0ac9)) (q (w 0x165c13945658efa 0x53c2a2856e8f2f 0x15be272852c8a8b 0x141a3ccc4cf0a09) (w 0x93411b479b82de 0x1e7e0c481a28f3b 0x9723d0c18908b9 0x161c2be47a3836e))) (q (q (w 0x1e960fa82290afb 0x116a3d3c4cf0971 0xf3c29647a987fa 0x1eb618a877e8f57) (w 0x1aea3d7c6250b75 0x1ba23d6c6c10f5a 0x1ba23d8c5330a5e 0x108a3d9c5350a72)) (q (w 0x1afa3dac15d086a 0x141a3dbc6b30a6e 0x14c433247b982ea 0x40405647bb8cd6) (w 0xb1413d40ad8696 0x45a080c3ef05ca 0xbfc08047bd8f12 0x24e04980ac8203)))) (q (q (q (w 0x19da056c4290831 0x14dc37d47bf81c2 0x1d2424d47c18dc2 0x1f0e0d781a68e93) (w 0x173c31a47c582b2 0x1f1e3a881168c6b 0x1ecc37285370e11 0x31c0e881fa8f67)) (q (w 0xa74150849a83f7 0x15262a485f48f93 0x1baa3e5c36b0d55 0x11f23e6c6770766) (w 0x18542ff47cf859a 0xaca3e8c5890bff 0x1f4e17582ed0586 0x11ea2fdc62d0bf5))) (q (q (w 0x1f5624d8497059a 0xbbc17547d782f2 0x1f6e30e853a8fb3 0x1f760a780010ad2) (w 0x17f23efc37d09ed 0x14ec00045fd8c4a 0xa54144453b8a7a 0x89c2be81f48a7b)) (q (w 0x14f417447e18392 0x64c0d4453d85da 0x1f96129825c8fc7 0xc1c13d47e78376) (w 0x15362a6858e8fd3 0x1f7a3f5c4c30a25 0x11c22f47df840e 0x11c422d47ed808a)))))) (q (q (q (q (q (w 0x1fc626085208fdf 0x1fce260823d0a49 0x14822bec57d03dd 0x137420047f588e2) (w 0x139c20047f789be 0x17dc2f247f989ca 0x1fee0b481a48bcb 0x178a3fec1c90451)) (q (w 0x76425e45e38c4a 0x82c12e47ff89ca 0x200e0dc807e9003 0x169a402c54d044d) (w 0xc2c1f545a78c3a 0x20261268524900f 0x202e12684d50a49 0x5ea406c1ab0919))) (q (q (w 0x145214dc29b0532 0x18542ed480f88c6 0x204e1a1827a9023 0x205624a81750931) (w 0x9ea40bc38704f5 0x13642804819867e 0x20761b984f69037 0x207e28081790a09)) (q (w 0xb9207ac30501e9 0x6ac13148218616 0x153c31085149047 0x43ed85968a9f) (w 0x71c3ee459784e6 0x5c412f47db8382 0xc5413d482584c2 0x209e0e9823a862b)))) (q (q (q (w 0x20a61f7829d07d9 0x9ea14dc29b0511 0xbec1ef402d805a 0x20b62b786989057) (w 0x1e622fcc5cf0bf1 0x1494356479989ba 0x44c39983da905f 0x20ce05b81129063)) (q (w 0x157a41ac1d3097d 0xc4c1f748378c4a 0x1cdc27b48398286 0x20f6261883b8a52) (w 0x18ba41fc73b07b5 0x14a41cd88418f5e 0x211629983a91087 0x20cc423c7750455))) (q (q (w 0xb3c23d484981be 0x113c11184a69097 0xe6c2a785b88447 0x21360dd84968a9f) (w 0x2082427c4630891 0x1e4c1ef4821879e 0x4cc12f479386ba 0x20de41b85ba90a3)) (q (w 0x214e192831f0b2d 0x17dc319c6330a51 0x140a2eec5dd10ab 0xe0c13d485789be) (w 0xe0440b48598712 0xc561888314902f 0x454399c73307bd 0x217606f811290b7))))) (q (q (q (q (w 0x10a41be872f09f1 0x2dc1b687888e5f 0x47c328485f9066 0xea41cf48618c72) (w 0x1fee3fd81a890c7 0x1dc61ce877107b5 0xab42a185930b51 0x17e42e648658002)) (q (w 0x10ac17b848690cf 0x10740b784248857 0xff4158845e90d3 0x12fc0c681d890d7) (w 0x1c29583fd10d6 0x1d3e3a781f090d7 0x1a6a436c0ab0cdd 0x1d44089486f846e))) (q (q (w 0x44c3c781f090e3 0x21ce23886ac8f1f 0x1a9a43ac52b103d 0x14d4297887390e6) (w 0x16c439583da90ef 0xbbc02d82e68e57 0xf3c34f87930f7a 0x17443a588328f27)) (q (w 0xbbc33783df01c2 0x18c02682e700aa 0x1361e7869f024a 0xf6c41583a910e5) (w 0x494026863d0e76 0x21d41b083850caa 0x14ac26884b708a6 0x1a9a43cc3cf0d3e)))) (q (q (q (w 0xb9c177830f0e5e 0xf3c34f812500c6 0xd6c3c3875e8e5f 0xbcc173885300b6) (w 0x18f439e80c305de 0x1e4c13f82810e5e 0x1a1c34e8207024a 0xf3c34f80310d42)) (q (w 0x17e4243472f8186 0xf7c35385cd0852 0x18c17382ef061e 0x17e61e7869f0d46) (w 0x1e1e1ad8787022d 0xbcc173885300b6 0x18f439e82f385de 0x1e4c13f82810bf2))) (q (q (w 0x118435086870d3a 0xf3c34f86a30062 0x1f4068487b8186 0x85c13180ab05ce) (w 0x48431e866f00c6 0x195443d811b024e 0x21e435587cb0e5e 0x1f61e7869f0d46)) (q (w 0x21ce29c853310e5 0xa24067869f00fa 0x21ac34c8007079e 0x1954092873c80fb) (w 0x134443a8361070a 0x1cce3998112819f 0x1f3e12f82510f9d 0x18f4337830f042e))))))) (q (q (q (q (q (q (w 0x1ccc08d81270242 0x1aac3e5872f0caa 0xf3c34f86a3019e 0xb9c43982ef0186) (w 0x1a641e782890d3e 0x1f402180db10d6 0x1cbe3c4811280fb 0x63441347898186)) (q (w 0x58421a841e904f 0xff425b84d308fa 0xbca435c52b04f2 0x18f4179c27f0502) (w 0x134092885f0e66 0xd841c28655016e 0x134425b845310ea 0x14ac35086870d3a))) (q (q (w 0xf3c34f86a30062 0x171417c83de809b 0x18ac1d3862d04e6 0x164c2d08529107e) (w 0x30405e80010a86 0xbe635086870d3a 0xbe43c982f30e65 0x1a1c34e85f90c7a)) (q (w 0x1a8c01884610d42 0xc607583cf0d3e 0x834179c1b904c5 0x49409386550c7a) (w 0x1aac3e580310236 0xf3c34f80eb009a 0x136413869b065e 0x13217cc1210cdd)))) (q (q (q (w 0x13603e886b0512 0x195409280b70e65 0x134443a8361070a 0xc434d479381b6) (w 0x143c26084bb03a6 0x173c35686290752 0xf7c18d85cd08e2 0xcbc13c84610bf2)) (q (w 0xbbc1e7869f0a56 0xc3c10687ce8063 0x48432a863d0cde 0xc408d8125024e) (w 0xbbc3c986ab0f96 0x10c1e782e70d3e 0x1f44358289009a 0x205c439869e8063))) (q (q (w 0x21dc35584d110ea 0xc613c8031009b 0x189403ec62f0a51 0x17e6288820d8c46) (w 0x19ba3c9c1250ca9 0x14441d9823d0216 0x18b4310810b8a1e 0x1ab443b85290c56)) (q (w 0x134c1a683490d56 0x114425b84c109a2 0x118401880410092 0x16c3e340318a56) (w 0x33c17782e70093 0x9e440b869f024a 0x21d41c286550172 0x18d42da40cf89a2))))) (q (q (q (q (w 0x1f3e1ae86358a52 0x12dc1fe8289019d 0x8ea067c52b09a2 0x14ac3ad84bf08a6) (w 0x217e3a8871e904f 0x18f4435c21705e5 0x46c09281270caa 0xf3c34f80c310be)) (q (w 0x209e413869b10e7 0x48431285c707b5 0x3bc287866f0c46 0x1a7c34d87cb0752) (w 0x21e623083cf10e6 0x1ab243dc3bd107d 0x12ec26084d310f2 0x242958827013e))) (q (q (w 0x63a067c0cf0062 0x12fc22f88278eb6 0x9e402648798a56 0x21f60b4849a809b) (w 0x1a9c21382ef03f2 0x1cc427983d70402 0x189430885c709ee 0x14ac1d4850f0c46)) (q (w 0x21fe35587cb0d46 0x21fc440c3cf0d3d 0x130426884d30d5a 0x33c34c81d50976) (w 0x118443c83fd009a 0x33e01880090a56 0x3ac287877710c5 0x21dc1e7869f0752)))) (q (q (q (w 0x1d6c34d84d10d56 0x130426986ad097e 0xa9c2958451096e 0xc601880cf08c2) (w 0x19ba067c85f0d35 0xeac3568777849e 0xea441788798752 0x33c39d83db105f)) (q (w 0x1a7c32a80b7024a 0xd8440b83850686 0x21fe13c84d110ea 0x8d411d824b01e1) (w 0xc41a81d308a6 0x8342874883800a 0x134c35683a9110b 0x8440fe48878982))) (q (q (w 0xea441f415f82be 0x2dc0af86549113 0x57a445c0cf0162 0x222c09286550192) (w 0x20ba064c52b1106 0x92c428415f8746 0x1954337882f842e 0x57c41f81250242)) (q (w 0x1a64439869b110e 0xf3c34f87cb0192 0x189431740c988c2 0x168413948738c46) (w 0x220e12888508b43 0x322443c0c30f9d 0xc6026803110fe 0x1a9c21485dd0829)))))) (q (q (q (q (q (w 0x326018852c809b 0x17c424382ef07d5 0x105438c84f88bbb 0x1c6635186a70852) (w 0x10523bec1410ef9 0x137429645d98bb2 0x143a445c03110ff 0x1ab41d483d70eca)) (q (w 0x20fa3b2c4c109a6 0x114413488d824e 0x33a447c4b308be 0x1bc09380430476) (w 0xe5c1eb40cf8c7a 0x16cc2e5811906b6 0x121c2fa85f70ac6 0x33c18786a70852))) (q (q (w 0x16c35184610186 0x223c25e845305de 0x1d9406484e50d32 0xbbc17684610f96) (w 0x1aac018828905ca 0x21542fa40cf9116 0x1a9c21485b3890e 0x1aac067869f1042)) (q (w 0xa2417282ef1116 0x33e351803108c2 0x215634f8381103d 0x1452445c5cf0b69) (w 0x1d6a439c52910e6 0x4fc1f8488f831a 0xecc436834e9123 0xbc0bd486d8746)))) (q (q (q (w 0x764003818e805f 0x224e2a6863682f7 0x98a44ac529045a 0x5cc06c4897842e) (w 0x109c32a811b0936 0x1f7c1ed86a70402 0x171c39884f709e6 0x143c31186250c22)) (q (w 0x11843b283a905de 0x1ab41a683450982 0x1c94243461189a6 0x1a8c35384290e62) (w 0x1a7c1f582ef0616 0x1a6435184610c22 0x130426e86ab09ca 0xfb2308c349068a))) (q (q (w 0x1a7c32a87258282 0xd2430887cb06e6 0x184626e86ab068a 0x18942dd80eb10c5) (w 0x1d6c34d85290c5e 0x98a3b2c2a70562 0x6ac100863d027a 0x121c24484f905f6)) (q (w 0x1cd43efc5f10c1e 0x1ab423886a70852 0x1a8c23083930eca 0xe4e34f84dd0d56) (w 0x114430887650979 0xbe441f47658d3e 0xd3c17cc3a30792 0x12f41588009012e))))) (q (q (q (q (w 0x1a7c1c987650d5a 0xc40648611097a 0x160a1c9c0cf08a2 0x81c3a745838b2a) (w 0x90c33747658172 0xd3c1d183c10a2a 0x1d9432a8383069f 0x243ad80970d36)) (q (w 0x18ac31686210562 0x137435586990a52 0x226627284bd037e 0x195431683830bb9) (w 0x1a6429487650c56 0x1dfc23886a70852 0x11841c988990d5a 0x137435584e50d46))) (q (q (w 0x32430884bd037e 0xe4e06784510062 0x1d6c04b834f0d35 0x18b431082b10012) (w 0x1c921a7c5290c56 0x19541a786ad0efe 0xd843e583730d3e 0x118430884bd0726)) (q (w 0x1aac06784510062 0xb92067c0c909ba 0xf5a1a7c2e9003a 0xd3c17783938e76) (w 0xbb413e85d88bbb 0xd3c177831b00ce 0x1a7a2ecc6a70852 0x219c1eb4725900e)))) (q (q (q (w 0xbbc1a7473b890e 0x117c0c7815f0e76 0x1a9c2ec842907e6 0x1a7c00186a308c2) (w 0x1ab41d485dc8bb3 0x18443e585d908e2 0x33c06484dd0d56 0x176634f82790062)) (q (w 0x19c175827d110d 0x1a6417782fb0c7a 0x57c3ff45dd8d4e 0x1774214873a8fff) (w 0x177635184610d4e 0x46c433c20104c5 0x2266061883f0e9e 0x1454431823d0bd1))) (q (q (w 0x173c31686290b72 0x98a2dcc5cd0b8a 0x6ec24d85e982f2 0xbbc44dc11b0c53) (w 0x1f2c2dc83d707b6 0x11c435681d909ba 0x115425e87ff0bba 0x1f2c2ec82a708a2)) (q (w 0x139400284610d3e 0x33c30884dd0d56 0x16ca2dcc0c90062 0x1a9c214834f05de) (w 0x137435586a308c2 0x16ce0648031019e 0x33c2d9830b069d 0x11f22d9c5b90062)))))))) (q (q (q (q (q (q (q (w 0x1dfc40445d98a16 0x140ec85d90d5a 0x19540a086288bbb 0x1aac27286990eca) (w 0x177418581bf09ba 0x114425e84e504f2 0x32430885b90b66 0x322018c031019e)) (q (w 0x1a7a018c03109c6 0x1a9c40f8539102e 0x33e29988548193 0x134406484710d5a) (w 0xc443b86ab09ba 0xd3c144403184f2 0x130444240c985ca 0x1ab429884b70b67))) (q (q (w 0xd840ba88988b73 0x1d3c100881f0a06 0x1f7c32a45dd8186 0x1aac3e584290eca) (w 0x14a4315862d0bba 0x12bc35186990d4e 0xea435385310b72 0xb9a257c1bf0d5a)) (q (w 0x46c38f45b98512 0x214c060820b04be 0xe7c1ce823d007a 0x16ec2158515045a) (w 0x17c431085670b1e 0x18bc31685950c4a 0x3ac294862b0c6e 0x14c435086870d3a)))) (q (q (q (w 0x12bc0e9869b0752 0x1a9c15a8461037e 0x11d435684730d46 0x12ea257c03104f6) (w 0x11841d484af0b66 0x1ab423986a70a62 0x12be018827b08ea 0x163e022888f031d)) (q (w 0xe2c32a80b70f9d 0x1eac34f45b386c2 0x322257c4af0bbb 0xb3416384af0a56) (w 0x5ea257c03104f6 0x107c0108161111e 0x117c26d8439083a 0xff427184b7097e))) (q (q (w 0x9ec1638475095e 0x41c33740318062 0x46c11e80db01ee 0x5ee093863c81ef) (w 0xfaa257c0c30225 0x19ba308c2cf059a 0x1f7e08d8121020a 0xd843e584c1103d)) (q (w 0x1f7c310883f0a1e 0x264294862b0c5a 0x118419683a90142 0x9e435385390062) (w 0x11d435682d1059e 0x1ffe08d82608fbf 0x132c2cf85c30c11 0x13e417881e904e6))))) (q (q (q (q (w 0x183c215848709e6 0x1cd421485390be2 0x1aac2ecc7cb0bb2 0xcbc19e8341103e) (w 0x1a7429c87df04f6 0xc4230849d0d42 0x14b444086a70d46 0x215619e881e8fbf)) (q (w 0x1f7c239827b0682 0x6f444b48998062 0x49c092863d0caa 0x1e141ad489d8236) (w 0x228644e883e913f 0xea444c88a38f96 0x22663ef84710d5a 0x2202452c63506b1))) (q (q (w 0x1aaa44cc52d1132 0xd0444c8877103e 0x1f7c239827b067a 0x5ac28347df8062) (w 0x9ea44cc439083e 0x215623a84cf10aa 0xbec08d80850c79 0x18942e383d707b6)) (q (w 0x5a41d4850f0c46 0xb34168841f02da 0x13041a0827b0872 0x1ab43ef83fd08c2) (w 0x11f2311c03110aa 0x12e4051832d04f2 0x1a9c3ef83fd0c46 0x7c2311c03110aa)))) (q (q (q (w 0xd8444c48a78186 0x22043ef83fd0c46 0x130408546238a5a 0x28c04c86ad0972) (w 0x11d416782d10142 0xc4230827b065a 0x8aa04cc7df07fa 0x5f434d810b81d6)) (q (w 0xb74143845f111e 0x11f4292823d07fa 0x9e41a0833f0972 0x173c310858d0132) (w 0xd642d685b50c5a 0xc418e852d0f96 0xff4311886904fa 0x140204cc5dd0fbe))) (q (q (w 0xea445142d18866 0xb4429683cf0d3e 0x1ab413d833d0682 0xc404c847108e6) (w 0xd0428040998fbe 0x11cc219881704f6 0x14c429986a70d3e 0x21dc35588550d5a)) (q (w 0x26601887df0132 0xb7616382cd0191 0x1184350869d0bb1 0x1a8c35586a710ee) (w 0x17660a086548b6b 0x17622eec699040e 0x177427c85d986e6 0x121c2fa85f70c2e)))))) (q (q (q (q (q (w 0x1a7c1f683eb05de 0xcbc19e833f0b6a 0x1a9c21482dd04f6 0xc42958461093a) (w 0x21dc27284e30d46 0xb7604c84dd0d56 0xe6c17782a70191 0x18542e285bd07ae)) (q (w 0x16d62d685b10c5a 0x16d42fac0c306b5 0x1f2c1d486990a56 0xcfc39286ab10ee) (w 0x11cc356827b067a 0x139426e82dd08e2 0xc7404c852b09c6 0x133c29040318062))) (q (q (w 0xb763dc82628133 0x46c09286550436 0x17141eb83dd06c2 0xea4294862b0c5a) (w 0x1a7c3bf80988b6b 0x185e29885390d5a 0x9ec07a82af0191 0x207c260850e8c47)) (q (w 0x10541b084810e4b 0x18ac3168621110e 0x14a431886150bb6 0x3a4429835a8f73) (w 0x16c08b811907aa 0x1ee413e828105ce 0x165430a85670b62 0x18dc31882ef05ee)))) (q (q (q (w 0x1a7406185290b6a 0x1a8c35386a10d0e 0x8541c743d58752 0x143c260881f0a06) (w 0x45a3dcc4270902 0x7fc05880c70f26 0x19c031800903aa 0x9f40a882e700b6)) (q (w 0x176c3dc8415082e 0x185431e86210ace 0xbbc17d862d0b2a 0x16d431586370c62) (w 0xea435186a70a52 0xad434f83d50d32 0xabc22c83f304f6 0x1a9c30b827b079e))) (q (q (w 0x2dc32a40c78062 0x7fe075839e83ab 0x16e2063c0c70a59 0x8bc0c78003008a) (w 0x12ec16282cb08ba 0x1ab426780990a46 0x31e13d8031018e 0x13e21eac59f04e5)) (q (w 0x81c2cfc5290e6e 0x13041f984b68b6b 0x176c39884150e6f 0x18c431686150c1e) (w 0x1e4e21485350c56 0x1a623dcc4db096d 0xe8c29047df83fa 0x1cc41d187f090ab))))) (q (q (q (q (w 0x14d42e2860f07ae 0x11be0cd846e8fe3 0x12ea396c72d09e5 0x13042c7c0670b1e) (w 0x183c181873105ce 0x49c316827d0c7a 0x14a441f862b0f26 0x11741d482af0a6a)) (q (w 0xc0e35586a3055e 0x1304173858f0c79 0x1fc439882ef05f6 0x1e4c316827d0c1e) (w 0x163e22e85350c56 0x1e4e25d822f0a45 0x14d4157858f0a51 0x1a8c3e583030d5a))) (q (q (w 0x14b444086ab0d4e 0x31e018827b018e 0x166a181c4310829 0x1ddc34d4431842a) (w 0x149a2c7c0eb01c2 0x1dde337859b84a2 0xc43f8c3011029 0x16fa063c0c704f6)) (q (w 0x224c29445bf8b9e 0xd84092883e90ef 0x207c1c28655103e 0x220406383a909a2) (w 0xd0c40f48818a5a 0x2204447c6ad0132 0x220606384d10062 0x134444784d1019d)))) (q (q (q (w 0x33e06380311102 0x1a8a440c7470d4d 0x2204351404d809a 0x201c2ecc5d91103) (w 0x218c0748852911f 0xbc406482a7108a 0x17142dd83d705de 0x18ac317862d0c4a)) (q (w 0x134294827f0502 0x1a84343869d0d4e 0x2052449c3a90d46 0x3dc28948a38616) (w 0x16f431383db10c6 0x8a207bc3a90b92 0xefc290462790ee 0x1ab434f84d310ef))) (q (q (w 0xbca454c52f0a6e 0x18f430784f90402 0x18ac08d81270c5a 0x1482455c5291112) (w 0x10a445586ad05f2 0xbe645486a30d4e 0x1a6a446c3a91119 0x1e4c11e858f044a)) (q (w 0x163444686ad0a46 0x49c1ef85cd0b9e 0xc3c22e863d02fa 0xbe440a82ef05a6) (w 0x6fc1e7869f0f96 0x1aac454852d0976 0x89601880c7019e 0xb4e27984271099))))))) (q (q (q (q (q (q (w 0xf5c2e685cf0c32 0xea4440881505de 0x1ab41e7869f0f96 0x14b411284c109a6) (w 0x31c06786ab1152 0x1ce41ee40c78062 0x8961d480cf8a52 0x22e6c23d04b9)) (q (w 0x170c1cf854101d2 0x11642ea886d054e 0xfec19281530caa 0x10641b0837307e6) (w 0x1a74443804d06be 0x10a422186a10d0e 0x16ec06186a30d4e 0x176c2d8862f0c4a))) (q (q (w 0x106629486310c2a 0x4d4082830d00ad 0x3240c683c10156 0xa9c34d866f08ba) (w 0xe6c06d80eb01c2 0xd4432a886d073a 0x2ae13c836106e6 0xfc40d582ef091d)) (q (w 0x8042ee838304c6 0x2ac2da84f90caa 0x17c430785bb0832 0x18ac317862d0c4a) (w 0x1a9c21486990a52 0x21041ce40ab8d46 0xd0c1f8418d8a52 0x16c6295841987de)))) (q (q (q (w 0x1394295849d0155 0x1aac01888770d5a 0xc445180c709ba 0x1a7c3e582f88157) (w 0x31c26e86ab0156 0x8bc0c742f98062 0x116c22c84bd0096 0x92c11b45bb8a46)) (q (w 0x8ec22b82ec8b9f 0x9f406d805b0d36 0xd7439981170e3e 0x18f22edc0c3113a) (w 0x1a7c3e5830f111a 0x31c26e88150156 0x176a2eec2f90062 0x165431685670b5a))) (q (q (w 0x12cc1eb85d10b8a 0x1ab429085bb0746 0xbe440a82ef0bba 0x139434c852b0062) (w 0x1374055869f0f96 0x1dfc29040ab818e 0x159e18a881485f3 0x31c2cac52b0c45)) (q (w 0x224c35645ad8156 0x116416583f30a42 0x1f2c3f882af0192 0x2ac13d85ad0d3e) (w 0x1374355852b0062 0x223c1f640ab818e 0x188c26083450692 0x2ac26e86ab0a56))))) (q (q (q (q (w 0x3dc35645ad818e 0x9ec269834d0692 0x1cc43098615055e 0xb4a2ddc2a70982) (w 0x1ab407b86150c26 0x9ec269834d0692 0x16ec35388150586 0xa9c2d6869f0f96)) (q (w 0x2ac26084a908b2 0x137435586a30062 0x159c34f40ab818e 0x14d429b88a90d4e) (w 0x31c26e86ab0156 0xa1c41340ab8062 0x12c27184bf10d2 0x3de1e78806818f))) (q (q (w 0x1ea41fe80c708b1 0x14b2055c0310156 0x10cc24a40c789c6 0x185c29a86aa8587) (w 0xd36272883485a7 0x612168c4df05a1 0x14d439841858292 0x10be203842e8acf)) (q (w 0xab2265c40b0995 0x102c26642ad84d2 0x132620584c8899b 0x7320e7c14b039d) (w 0x51c0aa41cd8296 0x1026204846c82ab 0x55a0c1c1490305 0x99c1414157828e)))) (q (q (q (w 0xfe60a683f88507 0xfea1fbc14d07ed 0xf3c3bc43fb829a 0x16b626e879a88db) (w 0x22622ddc5391055 0x9a443245db89be 0x184e13588528bbb 0x40230bc5390e75)) (q (w 0x1504000410184ea 0x150e2a180008a83 0x52000c53f0001 0x15a40a740158aa2) (w 0x15462b5814e8a7f 0x9ca0a7c56d029d 0x167413945698b32 0x14a631b852884e7))) (q (q (w 0x522adc6250ab5 0x17dc2ab40158c2a 0x15ae30e85d28aaf 0x15422b6c61d0b45) (w 0x187c2b445518c3e 0x630680008ad3 0x1502139c5ef04e5 0x170c1ea45418b86)) (q (w 0x154e2c9855287ab 0x15da2b9c5930ae5 0x164c2c845778b26 0x150e2c985428b23) (w 0xfda1fcc26d07f1 0x9b41fd43f784da 0xfe620283f887f7 0xfea1fbc40507ed)))))) (q (q (q (q (q (w 0x47442443fb880a 0x166629988888b27 0x121a112c5330449 0x1ebc2a4839b0a1a) (w 0x10a403e86330bb2 0x14bc15380f70d4e 0xfb4355845905de 0x14ac26e84b107d6)) (q (w 0xd0417c86ad0f56 0xc413d833f067a 0x143635180ab063a 0x1eaa2cec27d05c9) (w 0x143413c85958b2a 0x1ab2286c3cf018e 0x121c230846305f2 0xbe628686a50852))) (q (q (w 0x17622d1c5870451 0x1ab429783ed0616 0xbe435345c387d6 0x174e3d7807c85f3) (w 0x12e22ecc2cf0931 0x20522f7c32d0146 0x1c841ce45f788ee 0x1f431087af0a26)) (q (w 0x15042bd460d8e6a 0x13dc3c6835a8af7 0xc4416986a68c2b 0xc2c17c42cd859a) (w 0xb4e26e86ab05de 0x195416981410b61 0x6fc39a87650be2 0xffc19f8349097a)))) (q (q (q (w 0x1aac27286990d46 0x1434296827b09ba 0xd1426985c285f3 0x14b426e86ab0982) (w 0x19540df87648623 0xfac19e8383097a 0x1cd42f8831105a6 0x1a6435183ff05f2)) (q (w 0x9ec26e86ab09ca 0x157a169c50d0a5a 0x12f441981bf0b46 0x46c0a0833d0caa) (w 0x38c18585b107d6 0x934128869b0cde 0x1dfc2698525047a 0x14bc29a86ad0d4e))) (q (q (w 0x1aac28683ff05a6 0xb4e13d852d09ba 0xb4c16282cb0191 0xc4607084ae85f3) (w 0xe4409a850d8cde 0xbfc1f783eb0236 0x1a6417c85290e96 0xb4c13c84dd09ca)) (q (w 0x17dc35342f98a5a 0xb3429785350d5a 0xb4c29684dd0d56 0xd0425f42cd85f2) (w 0xf3c16642d38972 0xb9402382b2859b 0x31c16642f985d6 0x30405e8542859b))))) (q (q (q (q (w 0xf3c16645a3822e 0xc4c09c83ee859b 0x8f428a45b1878a 0x186610b825e8b87) (w 0x45230ec2071075 0x384419461f80b6 0x4ec32a866f0c47 0x21ca312c11b0282)) (q (w 0x18ae35286a708c6 0x227a316c0b70f79 0x149a317c56106e6 0x8042e64631849a) (w 0x18de3a888328b9b 0xe8c390c0e10319 0x9ec1e083230cde 0x1852398c2cd0d52))) (q (q (w 0xc8c39046158172 0x1ce626f852c8e43 0x20cc39dc8370739 0x46c0a0865501c2) (w 0xc14482ea8ef3 0x1e361598047808e 0x92c084807b04c1 0x17f40df84a480f7)) (q (w 0xfb2084c07d0c1a 0xc8c0c6460d879e 0x1e6e230880c8f27 0x18323d4c8230919) (w 0x2dc31747bd8e62 0x50432a83230c4a 0x1fc605c835a8c5f 0x18be166862f0d51)))) (q (q (q (w 0x1cc43d5852b07da 0x6c00447318d56 0x2036445835a900f 0xd84411c0b70e9a) (w 0x9ec19183830caa 0x1cc639882cd0d52 0xd6a30ac2070c29 0x13042504827816e)) (q (w 0x2106273852c906b 0x67420483d50bd5 0xd7402d87549093 0x187442086988eab) (w 0x20ca429c4c31102 0x11a439f48658246 0xe043de486988d6 0x207a398c27b0e62))) (q (q (w 0x1d2c31247bd89aa 0xecc3bc486d8a52 0x1f1a439c13b0cde 0x21b43984889816e) (w 0x150c2d282828e63 0x223e23c8520911b 0x224e07083b30739 0x226606d81bf046d)) (q (w 0x19ba44fc4d70a41 0xeac3bb48a984a2 0x149a3bbc4770746 0x13ca43cc3a310f2) (w 0x11c440a442f885e 0xf241e5827a9157 0x88e11183a08793 0x12821e5c0eb0741))))))))) (q (q (q (q (q (q (q (q (w 0x67420448ad8646 0x9820cec50f0a26 0x18f43378251037a 0x4ae08d812f0256) (w 0x4be14c82950929 0xa5624c829f092d 0x1ee214fc1bd0935 0x132a204c4e307fa)) (q (w 0x132e27984f903d2 0x1184238844d0d49 0x22be0b081fc8f73 0x9820eac85103a9) (w 0x177c21748b1826e 0x9440ea442f8ad2 0x123c160846e83ab 0x11be21482c1890e))) (q (q (w 0x102620482770155 0x6761ea85eb0339 0x121e2128299083d 0x132a2efc4a908b5) (w 0x17b4305871304e2 0x13e40cd81e90a8a 0x1524391848f0ace 0xf5c30b85cb0b92)) (q (w 0x15fc089419b8852 0xa74150876084e3 0x182439184ca853b 0xe9423783d50be6) (w 0x66e214819b074e 0x12941ce82210a25 0x1f42ff87af0f2a 0x138c394446f8ef6)))) (q (q (q (w 0x130c19181088aff 0x35c04980d88213 0x11dc44f409384be 0x8041b0850481af) (w 0x172e239845881b3 0x9ea21bc4370839 0xbca2f5c38d070a 0x86c13145ed8436)) (q (w 0xb441a4881a8be7 0x1c52168c43309be 0x206a30bc3430596 0x141a389c2770876) (w 0x874283471582e2 0x195416084270e53 0xf7c19b836d06d2 0x142c34e86a107ba))) (q (q (w 0x8e404f81dc866f 0x17fc25041dd846a 0x9e4398481b8ef6 0x30c1af48b384ee) (w 0x22de2008458916b 0x150a45cc3150ec1 0x1a6c1118181064e 0xe9c1d288790b42)) (q (w 0x113c343869d0d42 0x126a111c44908c2 0xc8c41148bb85de 0x148a411c38b0caa) (w 0x2d408948bd88c2 0x23060b8849a917f 0x12da461c4cf103d 0x230428345ef8bde))))) (q (q (q (q (w 0x1672463c43b118b 0x1140c7459d854e 0x232e086839c9193 0x233644585bf06b6) (w 0x322467c47304f5 0x20fa468c2e5052e 0xc8c466c74d119a 0x1694137828291a7)) (q (w 0xec04485430bba 0xd641cd839d0026 0x36c08a426f86b6 0x19c03180088b4b) (w 0x1e5c2d382ac80c7 0x9f4086835e80cf 0xa0420a45a785ca 0x23c280853b084e))) (q (q (w 0xfd425084a70982 0x129c0f284cc91ab 0x135413d48d78942 0x236e46a879691b3) (w 0x181c2ea83f711ad 0x141246ec27307aa 0x1a840ce84c10436 0xdb43f8419d8d3a)) (q (w 0xf7417880668fe3 0xa9c1ce85a70076 0x237e01d80668b4f 0xd8c2e285a70735) (w 0x1cd43c287af06d2 0x1a9c3bd807d11a6 0x169e191869d0d42 0x10ec022829f00dd)))) (q (q (q (w 0x32422f82e9069e 0xd3e428850c80df 0x8f428a84611029 0x1fc432a821b069e) (w 0x1dbc3a587850c42 0xa9c1cd85c10b7a 0x138434c87f700de 0x137c22185a70646)) (q (w 0x10f43b0406f8d5a 0x110c2d3889b00de 0x11643cd826280df 0xf74153821b0236) (w 0xdb42e2839b0caa 0x234c39a87af0a92 0xc8c353807d0c66 0x8f428a86ac8a1b))) (q (q (w 0x11641a7846108e2 0xe6c32a82a70436 0x1e2c3b787950fe2 0x17442e285c70e96) (w 0x1a643fb812707ba 0x1434187863d09c2 0xc8c3fb806f05de 0xa04062835e80df)) (q (w 0xaa415587970a76 0xd8c253839b0396 0x1e142ff87af06d2 0xfd43bd807d11a6) (w 0x1a84191806f0d4a 0x137c35186870d3a 0x1422037c4e10d32 0x1bc29641cb906a)))))) (q (q (q (q (q (w 0xa0a037c6a90d3e 0xa0e1ad83590026 0xd3e13d8475113d 0xba2137c32304dd) (w 0x103445b450d808a 0xabc2e545a7854e 0xbce09e82f28b7b 0x45a2e5c24d0469)) (q (w 0x234c354479b8186 0x1be34f806f0f96 0xc8c13785a70735 0x9be3b7878b0886) (w 0xbca2d3c20105e5 0xa9c1744835842e 0x227e0d584889137 0x132245bc13704bd))) (q (q (w 0x204a264c3d50c12 0x1cdc02648d3858a 0xce4264404d9102 0x143c17881eb83d6) (w 0x7ac28743398a2a 0xb1c24a41eb8a2a 0x1fa618087e88e6f 0x1a62470c4331189)) (q (w 0xb1c23d48e3895e 0x99611e826488f7 0x11ee064847b1029 0x8ea40ac4351099) (w 0x6ac43348e583ae 0x17c4307848909f2 0x227a433c4630e6a 0x13e4100826310d2)))) (q (q (q (w 0x131c2f8860f0516 0x220439a831f0156 0x219c35288cd063a 0x1a9c214883f0236) (w 0x1a8c343869d0d42 0x1f2c27186ad1142 0x14b426e86ab0d3e 0xb1440c486780de)) (q (w 0x12ac258852108b2 0x1952258c0ab0062 0x169e34c82070b4e 0x139417d863d0b3e) (w 0x1a8c35384290f96 0xe4c26e86ab09c6 0x20fa1c9c4dd0f96 0x227e26e88198f96))) (q (q (w 0x4b433782510c31 0x4ae09586550236 0x4ac31e830f0c51 0x219c1c9889f0236) (w 0x1be34f806f0a5a 0xbc4096c8df0739 0x21141b483630b7e 0xc8c41f874d044a)) (q (w 0x1ab434f869d0d42 0xe4e22186a70d52 0x130c084846f0d35 0x1a8a084c3230d56) (w 0x176c1ce879711aa 0x17f440882f10556 0xd841b483630b7e 0x1f43bd8225108a))))) (q (q (q (q (w 0x1a94201883f0e9a 0x1a1c34e86a10726 0x1a9c08483230a56 0x1a7c03786ad0d52) (w 0x19542f6863c8727 0xe4c08d8125024e 0x1aa4356869f0212 0x188415b819c8213)) (q (w 0x67639a8225108a 0xa9c22c84610e49 0x171c3b787950736 0x67432a43938b8a) (w 0xd841b4836306da 0x14ac34f84430b32 0x1bc35483230d5a 0xe720cec10908fe))) (q (q (w 0x204415482ab11b6 0x1dec42285bf0bfa 0x176c351874d00fa 0x16641b0836906c6) (w 0x1a840ce86a50806 0x14ac34f86870d3a 0x1bc35483230d5a 0x6743e58598833b)) (q (w 0x42444e86ad0d3e 0x166435641098d3e 0x11be1fe85da833b 0x10541a8812d0735) (w 0xf5424085d507f6 0x1e5440882f103d6 0x1f43bd82250f5e 0xda41b1846f0d46)))) (q (q (q (w 0x1a84221819d06c2 0x1a9c24e86ad0d3a 0x188419c412d89d6 0x20fc1b48735044a) (w 0x13ac09686a508c6 0x1274356869d0d42 0x140a096c8190d4e 0x118428784c11182)) (q (w 0x2ac183843b092a 0x19520cec5c70f2a 0x2dc34d86990862 0xd6c07580b10186) (w 0x1e2c0ce831d0ee2 0xce635683db0b8a 0x1a6c11b82bb0b85 0x3a407584b500ce))) (q (q (w 0xe6c1ce839301b6 0x6743b78795063a 0x1a7435085c50b8e 0xadc46f40678886) (w 0x9ea0cec39b073a 0x141426884ad0b7a 0x231421d80ab0436 0x195403383dd05de)) (q (w 0xd841b4836306da 0x1a7a033c6ad0672 0x54c30942bb907e 0x1a6428781f508ce) (w 0x12fc1a684c1037e 0xd4075869b096e 0xc741a987c710e2 0x1cd431086870d42))))))) (q (q (q (q (q (q (w 0xc0a19cc77b0a8e 0x11142f085430502 0x39c0f583d50b42 0xe6c1ce82a90556) (w 0x238435183ff0672 0x18842df881105de 0x1cd43a6877b044a 0xaec1b0836906c6)) (q (w 0x1a8427580670d4a 0x1ab429586870d3a 0x424096847f093a 0x1a7c40c869f00de) (w 0xe7c01c811880cf 0x150c2a585bf01d2 0x1a8c1ab82810e9a 0xc7c204804d0b42))) (q (q (w 0x1a74350831d064a 0x632026c6ab0d0e 0x13431a835b021a 0x17141eb82f105ee) (w 0x1ffa026c6a70e6a 0x436093863d0372 0x8f444e804d0c55 0x18f42f687cb021a)) (q (w 0x46c09281270caa 0x1a7c356810900ce 0x672026c06f0a56 0x1cd42e283dd0ba6) (w 0x110c41f836906c6 0x19e191869d0d42 0x150c087801106bd 0xaac07385a10b46)))) (q (q (q (w 0xf741cd839d05e2 0x17142a5888b0b7e 0x1cd43a6836906c6 0x1a7435086a5107e) (w 0x19c35383230d0e 0xf6c13785c480cf 0x16f446c85048213 0x10cc21d84010436)) (q (w 0x17141ee82ef0ec2 0xdb432a87cb0e6a 0x1a74238810906c2 0x1822084c6a90d0e) (w 0x235c154810f87aa 0x1f42df85fd0736 0x176c35183f50e9a 0xdac3e5836906c6))) (q (q (w 0x1a94201883f06c2 0x1aa419180670212 0x142c295869d0d42 0xd8446187ca80cf) (w 0x19c295883f0213 0x19e34f806f009a 0x1be183843f0ec1 0x36c2c780eb10dd)) (q (w 0x484454810c825b 0x13634f804d00ce 0xf7c2798293085d 0x1ab2033c5c50c1e) (w 0x436026869f0752 0x1a6c34c81d10259 0x4b608a87570ebe 0x41a0cec1690845))))) (q (q (q (q (w 0x19542c780a70262 0x29e02d812d022a 0x116422d82b1031d 0x4b62388879020f) (w 0x10e420e84510b35 0x137c1d5866f0746 0x17143b783ca83d7 0xa4e30784f284df)) (q (w 0xa0a15dc16f0839 0xc0e3cb856d0c6a 0xc7e191869d0d42 0x9bc18f82f707bd) (w 0xe941d3815f0d36 0x9be191869f009a 0xbdc216872d07bd 0x1aac13784c1063e))) (q (q (w 0x43417282a703d6 0x1a7c02683a5074e 0x9be353840d0d52 0xc7e43c88c908b9) (w 0x1ef41a385a50209 0xc6c13d807700ea 0xbb402d831f08ea 0x1a7c1d5866f0746)) (q (w 0x137c46e828b03d6 0x142c34e86a109d6 0x1341d283a7021a 0x1de20684430d3e) (w 0x16c03185a5014d 0x1e5c2b6828280c7 0xeac0ea866e814f 0x13e4100835b021a)))) (q (q (q (w 0x10343c580a7085a 0x1a7402683a7074a 0x1dc35586a70d42 0x17443a585c50bf6) (w 0x172439186a90646 0x1a7c13782ef07be 0x1dc13e88a480ef 0x180a03bc6a90646)) (q (w 0x7ae46e80a71116 0x195434c8215115d 0xd6c05880b70186 0xbdc1ef85c50f16) (w 0x1a7435084eb03d6 0xc8c1d283a70a16 0x22ba0f5c40d0886 0xa3c34c84f90402))) (q (q (w 0xd6405380b10186 0x17243c5872306b6 0xe9c34e86a10b8a 0xc0a10ac40d074a) (w 0x1aac10a83df05ee 0x1dc29581eb042b 0xe9c34e86a10d4e 0xc8c34f804d074a)) (q (w 0x1de206810d0d52 0xe8c03b84710b35 0x1a7c02683ab0cde 0x3a42a14077821a) (w 0xb9c15383a10112 0x9f42d080630113 0xbbc17b863d0026 0xf7c2dd835b06b2)))))) (q (q (q (q (q (w 0x17142a5888b0b7e 0x4b435387350e9a 0x1a7435080770802 0xe9c08683a30d0e) (w 0x1341d5866f074a 0x1de35483230d3e 0x222c1ef82f7014d 0x1a9c39a874d0b8a)) (q (w 0x21f20f5c69d0d42 0x1e142e483df05de 0x107420f827d06b2 0x35a137c4df0866) (w 0x94429240d784f2 0xd643c580670982 0x1a8406b82f904fa 0xeac33783a30d3a))) (q (q (w 0x7ac13786ab08fe 0x1341d383a5081a 0x1aa419180770806 0x75206bc69f021a) (w 0x29c14784f90402 0x1e2c391835b06b2 0xbbc1ef85c50b92 0x1aac206869d0d42)) (q (w 0x5a420f40a784de 0x35c29584350936 0x43420681eb014e 0xeac33783a5074e) (w 0x1aa4191869f009a 0x150a053c0770806 0x22c2d082230556 0xd64253801304fe)))) (q (q (q (w 0x16fc2f185fd06b6 0xfd43a6807d1116 0x1dc35280a70d46 0x434343869d0d42) (w 0x1a7c02683a5074e 0x1ca203bc6a90646 0x1a62045c4df0872 0x235c270840f116a)) (q (w 0x222c2fe83370582 0x1d3403e85c50be2 0x110c09686a70e6a 0x182408683230a16) (w 0xe9434e86a107aa 0x1a8c026869f074e 0x1f42fe88d6814f 0x100405386a507ea))) (q (q (w 0x1954304808b0d46 0x1f2c1b4836d07aa 0x1dc1b083d306d6 0x1a841d383a50646) (w 0x142c026869f0d3a 0x10da03bc6a9021a 0x1d44257408b850a 0xa1415d8486814f)) (q (w 0xc206bc3fd0156 0xc61fe80990116 0x1fd4256806f0155 0x852037c3a3025a) (w 0x103406b8031063a 0xe9c1d1869d0d42 0x1dc03786a7074a 0xc634f804d021a))))) (q (q (q (q (w 0xd5c06081550835 0x22e1cb84af0226 0xd6c13e82810111 0x15ac1fd808b06b2) (w 0x16843cb80630ae6 0x16ec17782f70c7a 0x16fc3b5881107be 0x1d343bd854b1116)) (q (w 0xe8c343869d0d42 0xe9c0868077093a 0x1341d5866f074a 0x110c01886a30d3e) (w 0x43403b806f0d4e 0xbaa018c69f009a 0x1c643a5827d00c6 0xfec26585a70c36))) (q (q (w 0xbec2b586090c7a 0x66c3cb83d505de 0x1a8c355828b0852 0x139427184dd0962) (w 0x1bc35380310a56 0x1a1c34e86a10886 0x1dc24e850b0746 0x19bc1d283a7021a)) (q (w 0xc634f804d0756 0xaca031c5f704f5 0x324031804704f2 0x15ac1fc844e808f) (w 0xbdc3098797006e 0x21c408a83df0182 0xe5c2a5876b0bc6 0x7ac3a6807d072a)))) (q (q (q (w 0x1a1c34e86a10d4e 0xe941d38077093a 0x1be352869f009a 0x44c25780b10fbd) (w 0x14942c7816902e2 0xa140ce40898746 0x126c04484d304f6 0x5844714089886a)) (q (w 0x108c26985250b1e 0x22418382d704f6 0x1aaa044c4350746 0x149426084cf00ce) (w 0x1ddc044871b04a2 0x1a84206806f08fe 0x43403b83a30d3a 0xeac33783a5074e))) (q (q (w 0x1aaa033c69f009a 0x1be26084cf1102 0x8f42c787810d35 0xe8c292815f0972) (w 0x22e0dd849a8113 0x1bc35584f3084e 0xbbc04484c1099e 0x1dac391858707be)) (q (w 0xffc3a6877b00fa 0x1dc086852d00ce 0x19e018869f009a 0x10a431e85a709f1) (w 0xcc038406f8b76 0x1ee43098027006e 0xe5405c80c50356 0xd641ae849b05fa)))))))) (q (q (q (q (q (q (q (w 0x4bc14c85530b56 0xbe42d0856904fa 0x1a9c02382750516 0x178c1ef82ef00de) (w 0x1564445876b0e46 0x1aac3a6877b00fa 0x138c26e86990d46 0xc4033852b09ca)) (q (w 0x434343869d0d42 0x1341d283a700ee 0x42403b40278d3e 0xc634f8027021a) (w 0x9c01884dd0f95 0x11e2013c0770d3e 0x152c3cd403184f2 0x136191835a808f))) (q (q (w 0xa9c033c3230741 0xc8c1ac406f85d2 0x49441a865480e3 0x1a7c0bd869f004e) (w 0xf3c4294027804e 0x16d44164077804e 0x1aa42bf86a30852 0xbe414f86a700ee)) (q (w 0xa8414b86ab0caa 0xd84398881710b2 0x3d41e783f10b62 0x9c09c86ad1166) (w 0xbac14b839080ef 0x9c45980f5079e 0xf3c175827d0b66 0x22601388b301ea)))) (q (q (q (w 0x26605b83230f0d 0x224055c05b1111 0xfbc08d81350caa 0x22cc07a83cf07d6) (w 0x222432a4089804e 0xa5c175805b10b2 0x2241e2873107e2 0x9c45980f5079e)) (q (w 0xfc442c86550246 0x18f445980f5079e 0x9c04483c500ee 0x224a03bc0270276) (w 0xc8c03885af0f5e 0xd841e6810104fa 0x3d41e783f107de 0x19bc35680271166))) (q (q (w 0xc8c3bc408980ee 0x1ab41d98027018b 0x22604480770cde 0xbaa06bc7730455) (w 0xa5c08d86550156 0xf341f583ef0712 0x1dc45980f5079e 0x22435482cd04ea)) (q (w 0x13744634077804e 0xd8441180268113 0x4063bf834e8157 0xd841f7811b0131) (w 0xbac02d83890caa 0x22cc07a83cf052e 0xe8c4214109804e 0xb9419182a70212))))) (q (q (q (q (w 0x3d41e78101052e 0x2ac01380771166 0xf3c03740ab8d52 0x16c01388b301ea) (w 0x4ec33780e1022a 0xf3c3bf83ef0236 0x9c03b88b301ea 0x1d342df85290e96)) (q (w 0x40614b82f880df 0xf3c055806f04ea 0x1aa401388b301ea 0xa5c14e82f880df) (w 0xe8c39040ab84ea 0xfac1e3866f0d52 0xf3c45980f500de 0x1eaa037c077004e))) (q (q (w 0x1aac103869909ca 0xb341c48655070e 0x15fc35184290b3e 0x22cc07a83cf05f2) (w 0xa841b086a704ea 0xb341c386ab052e 0x1eaa084c02700de 0xc4434c410d89ba)) (q (w 0x14a43a587ab09ca 0xf1c33783f10236 0x1bc084807707d6 0x9c1e788b301ea) (w 0x2ac43683f08213 0xf3c03782cd0212 0x9c03b88b301ea 0x1be21e808a804f)))) (q (q (q (w 0x14e435385370d56 0x140c28d825c80ef 0x19ba045c1bb0432 0x86428340c5818a) (w 0x4b610c85088213 0xfc41f783870efd 0x55623a8520825f 0x1fc20afc54d0455)) (q (w 0x1a642e283230f16 0x137427083d90d52 0x86433785030756 0x195426a852504a2) (w 0x17ac13d843d0256 0xc0418386170c7a 0xd8403b82ef061e 0x14cc35685370d56))) (q (q (w 0x4b203bc5390d4e 0xc1c13d84d5087a 0x1ab403b806f0602 0x14e429986ab0d4e) (w 0x21ca037c0270a6e 0xe1c16686a90646 0x1de013852f0d56 0x4ae16782c311a1)) (q (w 0x205c03b83ef058a 0x1a9c185852f0d56 0x1bc34f80270a62 0x31609d80c480ef) (w 0x1dc1f880f70746 0x1ab429886a70616 0x4b6037869f004e 0x4b435480890599)))))) (q (q (q (q (q (w 0x1a9c355830b00ee 0x9c35685310a5e 0x209a03bc06f0d3e 0x22631285610f0a) (w 0x195435483ef0646 0xe2c166877f05fe 0x1bc34f8387102e 0xfba096c36100ee)) (q (w 0x14d4353830b0c5e 0x1a7c013812d0d56 0xc2c055877f00de 0x4b435585350d4e) (w 0x1dc037869f004e 0x11b406286a88157 0x1a7c03b83a30156 0x2ac1f5810d00de))) (q (q (w 0xd72096c06f0d3e 0x1ebc3c2839f0b3a 0x189405b855f0ac2 0x50432a80e106e6) (w 0xf1c337812d0d56 0x2ac23683eb0746 0x4b6037869f00ee 0x8f420981c90f49)) (q (w 0x149435186990d36 0x1ef426f84e11016 0xd7c139860711ae 0x2242fe878506e2) (w 0xc8c2af85610762 0x1a8431280c5016e 0xcbc1f3850b0d3a 0x135418282cd0d52)))) (q (q (q (w 0x195407a85350d56 0x4ec33780e10282 0x9c096830b0d4e 0x1a7c03b80ab08da) (w 0xbfc40b406f80de 0x10f4045884c80ef 0x14cc35586a70d5a 0xf3c34f85370a72)) (q (w 0x9e037852b004e 0x140c037c34509b1 0x22e270852c8113 0x141a055c0e30739) (w 0x62411d40c589c2 0x5862168868825b 0x5a61e283c104f5 0xeac3b8417b87d6))) (q (q (w 0xd1419e84b68337 0x19603281a6833b 0x19c20eac1890471 0xe42ee41eb8b26) (w 0x88e0ae841e842b 0xfba087c10f0995 0x75c11b426f861a 0xa1603481a684e7)) (q (w 0x8d2147c15d0345 0x41204fc239013e 0x38408a405780ae 0x12ac1a084d6853b) (w 0xaee18382e4853f 0x7f2160c09d0011 0x15f411442d782ca 0xbf60c7845e85cf))))) (q (q (q (q (w 0x1292181c1c90949 0x7240f7431b8bfa 0xc7e28e84d883df 0x3d2192c2fb0e0d) (w 0x4ba19bc3f10782 0x1f24467433980ee 0xd3614c82888683 0x13e02780510fb9)) (q (w 0x17ba028c43b0929 0x13740ce834f899e 0xd4626e84cf103e 0xd5e22d82c708bd) (w 0x19fa1acc189004d 0xf6a1c9c6cd01be 0x11f422d4395877a 0x201429443cb86ae))) (q (q (w 0x60c2a0857487b3 0xfe60da864a8307 0x6940d18043100d 0xfee0c380088087) (w 0x27c02144098472 0xd2426b40438472 0x136a11cc5270a46 0x68a169c4b905a6)) (q (w 0x1092207c17102d6 0xcfc196441584fa 0xea41d58684883b 0x10c618a849a885f) (w 0x10de36283ab0ce5 0x192a222c471092d 0x132228c64f0986 0xfd435b44678e56)))) (q (q (q (w 0x11d6167847888df 0x1082243c18908bd 0xf3224ac4e30806 0x1f321e6c27504ee) (w 0xf3441444ad885e 0x12d610c82628963 0x12ec0c484e307fd 0x9cc050809f097a)) (q (w 0x148c23a85248973 0x107620e84bc88eb 0x9ea032c15b00c9 0x69a189c313062e) (w 0x7e1608019003e 0x12fe29581fd03f2 0x64a265c16f0a05 0x103c26cc1a7008a))) (q (q (w 0x12222a9c17102d6 0x93412e44898852 0x3122b4c2190ab3 0x9fc39f456b8426) (w 0x15f62f581448ae7 0x185220fc439083d 0x1a4174457f86e6 0x1c422c7c3cf061a)) (q (w 0x166e3d886eb0a6e 0x16761fa87430c65 0x168e36883730cb1 0x169635f83730cad) (w 0x169e1b583730cb9 0x169c334836d0dd1 0x16ae10582628b4f 0xdb433145af835e))))))) (w 0x199c1b686e68b67 0xb6b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(10,127242025229758921382625287),(15,806241102067851402),(19,174),(22,116561923940489),(23,574464631308591722941127983238),(24,131957302051029),(33,846779546095444138),(35,235848935407630),(36,78623671582742),(38,188024206589974),(39,2028404384167642876792489273040902),(40,1121528814205796553),(43,544755278406032920444406988938),(49,1139543211104665800),(50,96768768483463),(51,190223229730842),(55,138554908754137),(56,188024206590022),(59,136904298930385),(61,66498631660088516987273361),(62,3408000),(68,76171514222288910174331064),(69,16711925943),(73,8154433759264942268552),(76,517962337806917646),(79,103366643761299),(83,70372435427354),(85,1558296054108479517),(86,13208413754460270542886),(98,1121523865061097655),(99,16309346526),(100,1035949974046195912),(103,576514084792041504),(107,1562782060006162458),(108,1121531563520761913),(119,102814874558598),(121,12483526811),(122,15101231313),(123,132506252443864),(128,8634076144924318335177),(131,1062978719843827886),(132,136905708339416),(133,172627352576042),(134,16712098017),(135,4192714342501109059612010883309064809450373186),(149,616566985536100941863201644746),(150,1058448728716075162),(151,9335174021314206367904),(167,1819509228529090594),(170,1139544861915709645),(171,161635054706694),(175,1950091627960025114),(176,20771641885508748347590385332159676450),(180,123709890822301),(189,8302034751047790559389),(193,163425616233561760373040824326),(194,1342130966025822218),(198,70374918864922),(205,38689205292380282576674842),(206,1108019114164297941),(229,916150893263714542975009439826),(230,11289668611578937106450),(231,11289920815357093109778),(234,1058449279075868826),(238,1089974476467519658),(245,55011880446865041688707097),(247,11437499272096421175334),(253,9076640358562769608851),(255,190221686227003),(262,3121280),(266,32039338462675541940101126),(273,1108013067185963183),(274,68725986951200),(284,1139547061408858300),(306,101166882226237),(311,1013431976714305681),(312,38689205310393581574504470),(313,1094478076094660755),(321,12619041175976855355464),(322,96768768655505),(327,127005405601962),(329,15200693644017212915800),(330,132506990485680),(333,8486398591399122747526),(334,157232310493198),(335,136356019740883),(342,1486246156249423882),(349,1085489569544609990),(352,98416425255046),(353,1121528814205984976),(358,133605763907758),(360,76171514204273961841959128),(361,9298276041113441419442),(363,9076838516946374090902),(366,1121531561642492064),(371,18136064262251954405949466),(377,12349284497),(380,1053964372555694278),(382,8670987639222433071242),(385,13651113095329265180727),(388,14228791441),(392,157233854021661),(393,123709286916241),(394,132506252378321),(397,1878064824006098994),(399,1103514964445528253),(402,8929305058264664907793),(411,8302034753797106172061),(412,9335174021314206441632),(416,8892398125846871310512),(422,128108541304966),(423,9335174032860487893204),(424,139104933011682),(427,129207784546474),(428,15772115115),(457,1080966175620202523),(458,106390195055573522660458525),(484,139103053611165),(485,1135039063265132714),(486,138553297805468),(490,14942313105852063088706),(492,576493741612089386),(507,194620672491619),(508,1089968428347703312),(509,842269349062525062),(516,6936818041062713081990),(519,12416573610),(522,1108012517094113351),(524,1013431976244936864),(526,9003105606939358675090),(527,1121531562649469094),(533,111225898279994892151955529),(535,138548934877277),(536,1085495068646342832),(539,1008908581582118970),(546,1139543212648366256),(552,9298248963432396005392),(563,38689869415704834083127318),(566,139103322177696),(567,8486321992267675230262),(570,1139544862251368636),(573,76171219020333937552130248),(579,1058470170803527855),(580,111225898316026438285582384),(586,9113745542284175786150),(598,138553498763357),(599,157233854021658),(600,9298172445125053251740),(602,16711549088),(604,73753440960891748728823955),(607,67404403669590202182320266),(612,2434178864865468816033824912195636),(613,1121531563521540263),(614,13724936103172250435636),(620,8633913992795529765030),(646,999913480042930315),(660,3539072),(669,14351864145614343323654),(670,1035949973643051142),(671,1747451634491162658),(672,14942159955973048975366),(673,15089733908562725388294),(674,1842027226665943074),(675,3449143),(676,3481969),(677,3514655),(678,3547451),(679,38690238400125903772926012),(680,1769969632628015138),(681,128655344214191),(683,3481873),(684,139100771778736),(685,3416349),(686,3121439),(690,8301854576272678551606),(691,13872496542763753201752),(692,139104932552880),(693,136904768684215),(694,3187015),(695,16309272759),(697,2089335802574225566519824145023010),(699,3350827),(700,3186995),(701,11326598117525976858630),(702,75263897389748968135819408),(703,4722911482201734832153),(705,3547447),(707,3416379),(711,123708615549073),(712,3350845),(713,270248416054059033),(714,1058472371370492104),(715,2028448957264014187361744988487686),(716,68725987016736),(717,138555109933185),(718,4722884455657577693222),(719,576527279736946744),(720,15052993570294320398402),(721,1116994972370542650),(722,1116992773347287094),(723,136354475475033),(725,12282364064),(726,1121529912375050407),(727,12282355872),(728,1013431975707648145),(729,1053925882802741337),(730,1089994265327452249),(732,8486439133692984148102),(733,12987016787981636993041),(735,3514715),(741,139100771729578),(742,11811659833),(743,102816283861146),(748,1085489020191482032),(751,9113795087927726661802),(753,3416427),(754,3481963),(756,15637807264),(757,136903761952921),(759,1108019665061036244),(761,136901010129049),(762,188022394601527),(764,576529479565672508),(766,3416435),(767,3449203),(774,123709823844512),(776,1067476821644869837),(777,30226207992195121533763590),(779,14832836817),(782,4722911482202137485337),(783,157239759601690),(785,157232310493209),(787,576493741612089370),(788,16174940320),(790,396355252263264270),(792,139104060407995),(793,3473536),(795,70370891874329),(802,8855473062466563088465),(905,76171514222288910778302665),(906,1121531562716496049),(907,122059348320398),(909,3383583),(910,9150621011627119288416),(911,157234122457110),(913,3449209),(915,123157785346075),(916,1121531562716496025),(919,396355252263272470),(921,38689205292379183065022486),(922,3383424),(923,1085495067505434827),(924,16711999710),(925,157786093273114),(926,576514084523606048),(927,247613398103517356856889933858),(928,3481959),(930,3088512),(931,4722911482203815600216),(932,1085495067773821104),(933,3547423),(934,3506304),(935,576491542320398358),(936,2351232),(937,157234122645536),(938,12618572859889724604431),(939,157234122457102),(940,576527279267119136),(941,1094477525801844870),(942,8707921645472109117579),(943,1288082823433101326),(944,1139543212648366288),(945,103914385932346),(946,576527276448301081),(947,1085491220154351776),(948,316941969902744220258340618254),(949,3514721),(950,8892344075504450085024),(951,3383643),(954,2580767),(957,3440768),(958,16980385945),(959,139103322218696),(961,1292563883072208918),(962,3449175),(964,396355253806825498),(966,70730646949643193291464904),(967,2066283061724913549334),(968,1117015865104736310),(969,70376462450714),(970,3416445),(971,14315123807345938333762),(972,1139547611231617208),(973,157233854021646),(974,139100771729562),(975,1058448728581857446),(976,1062978718233223343),(977,132503769120943),(978,18136064257745605194104854),(979,9335174032860487893170),(980,111227964527011325895606352),(981,2015457),(982,68010231755555856700014646),(983,3416411),(985,136355549806721),(986,1108018014988058799),(987,1117015865105063990),(989,1135039057694302232),(991,123155772080155),(992,1117019166458519654),(993,11745411214),(994,12282355854),(995,70370891841550),(996,132505715417264),(999,70374650331158),(1000,3039547),(1001,1053964371884097674),(1002,1135039612953886896),(1003,1135039612953501872),(1004,122059079401553),(1005,2028404386284037923462672724082694),(1006,247607957051759257103510880262),(1008,34758831188952051322503190),(1009,8633913992245169733770),(1010,1135009373028221084),(1011,1135039609732268188),(1012,16174973137),(1013,114852675792889122835365948),(1014,129207784038539),(1015,1139543212648317098),(1017,139102985822269),(1018,1139544862318485724),(1019,16712130787),(1020,16577749175),(1021,11745443982),(1022,11585073225236054728730),(1024,12617965744),(1025,720655664502898824),(1028,139104597278907),(1030,235851150409750),(1031,114852675792884724251983932),(1032,3449191),(1033,121510599164104),(1034,16175169767),(1035,136904298930380),(1037,576524531696156754),(1038,13872528070710124806169),(1039,136905708437720),(1040,132506252296390),(1042,1540256),(1045,106390195001530327132012561),(1047,12550643865),(1048,38689205310397979621015574),(1049,157232310468633),(1050,1253521),(1051,2842911),(1052,1013431976714674321),(1053,576527280542253112),(1054,4722929499351238246456),(1055,576514084792107040),(1056,15503966391),(1059,1292566082363932698),(1060,2271899778577775247328590166507581),(1061,138554371817693),(1063,13356005721448725102666),(1064,103366442328217),(1066,139104597409885),(1067,1121530463204991160),(1068,123709622419609),(1069,38689205292379183065022478),(1070,1288061931168702486),(1071,70372703862806),(1072,702645114417455128),(1073,1558314197057093658),(1074,157231907807249),(1077,10738671761),(1080,70370891874326),(1082,136905574047960),(1083,1139544861982859477),(1085,4722929486155286315037),(1087,16712098014),(1089,139100570230937),(1090,576529479565672540),(1091,70374650331191),(1093,3514711),(1094,252561531298705554139634548742),(1095,9335151511563212128460),(1096,8302034751047790174353),(1097,190223900885021),(1098,576493191252230170),(1099,11812470937),(1100,103366642786331),(1101,122059750490187),(1105,16175169761),(1107,170428060852274),(1109,139104396075216),(1110,203417436708962),(1112,103365905457297),(1115,103366442328209),(1116,9335137998015416770772),(1117,132506721845329),(1118,139104597016685),(1119,1288059732145422361),(1121,1139547611433165016),(1125,1558296054108266519),(1129,121510599155912),(1131,921139219441970303187357958226),(1138,1094477525197996179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77a022c0450345 0x2760fe81f9013a 0x69a0c5c18b0eb9 0xd141a04045808a) (w 0xd0628387d50a06 0x5d42dec16f034d 0x9d415987168b87 0x171e21e87d48567)) (q (w 0x169a2e4c11d117d 0xffa2e9c3610a0e 0x15dc2d445db82ba 0x86c125825e8aef) (w 0x4ae469812a8b53 0xe3a020c04100b1 0xc7a2eec27504f2 0x13743d3431f8692))) (q (q (w 0x16a609985a88693 0x203a2f0c52f0fd5 0x47431145ed8a62 0x132620584c88bef) (w 0x1d1a0c1c1490305 0x14bc41e45fb8a6a 0x58620381608c0f 0x32e06580050199)) (q (w 0x12e2066c5390855 0x4dc03d41d783ae 0x42aa806080f7 0x1861fa84168003) (w 0x10ae22a804b0325 0x69a25cc4d90345 0x77a2aac05b02a2 0x640fe81f709ca)))) (q (q (q (w 0x12c29e4019800a 0x15442c2820883bf 0x1bf421487108413 0xb5e27382d68aa3) (w 0x161637c84290e19 0x14f600182b10a79 0x10a30ac04d0dcd 0x26c07846198312)) (q (w 0xc3c18581448137 0x20603480808c37 0x188e24c82d508b1 0x125a312c1bb1001) (w 0x6bc12e462b88a6 0x13d231ac2190c5f 0xc426b463d8852 0x1412018c4750472))) (q (q (w 0x68a11cc4d50686 0x8342f044d7835e 0x186c24d420d8a5e 0x19be185849a8cab) (w 0x1a1e21e80890ad5 0x117a34dc1af051d 0x1bc283469d85aa 0x86426f843910ae)) (q (w 0xfb40b9809280df 0x1a6a049c14104c6 0x50413141738312 0x1422350c2170d3f) (w 0x215a18fc31f07ca 0x7240f846a38432 0x8440ac81fc8d4b 0x1d443ab41fd8a56))))) (q (q (q (q (w 0x1aae3d180268d4f 0x1ab626e84cf0a05 0x125c28d85eb0a11 0x9440a2849b0602) (w 0x10f40dd86ab096a 0x4f412886548e33 0x6ec21e84b50e32 0xfa428446558d56)) (q (w 0x195424b849b0a36 0x1aac0dd843d096a 0x93429143e98432 0x5440be81a28cab) (w 0x14dc1be883e8e33 0x1cf21bec6e70cce 0x64c0d247218a6e 0x19ca392c0030036))) (q (q (w 0x2dc32c472b81c2 0x30c05b86568e5b 0x48c09286428e63 0xc3e187849a8e87) (w 0x17223a3c0c30d5d 0x9f4011475781be 0x1d7621c81088047 0xc0a3b8c8371125)) (q (w 0xf1442c43038646 0x1dde0da82608ee7 0x69a06bc0d7073d 0xed41ea477982b6) (w 0xee41da85a08f03 0xee61dc87808f0f 0x7fa3c0c2050a89 0x16c44d478b854e)))) (q (q (q (w 0x1ec62f2844a8f4f 0x6923dcc3a907b9 0x57420f47bd80d6 0x57e0af8528883f) (w 0x1f2e23982af08b9 0x1f361e7830d07e1 0xfc41f683c10625 0x13e02780728fbf)) (q (w 0x1ce28a8447073d 0xa3a223c05b034d 0x46226cc15d09b2 0x1ee23f5c22b0eea) (w 0x14223dcc53105f6 0xbfc42c47f1902e 0x20060da88b08fff 0x10960d382e30849))) (q (q (w 0x2aa402c0f507d5 0x10ec21848078756 0xfbc1c183129017 0x1464280438387da) (w 0x5e422285528a03 0x203e29a863c8a33 0x12643e482cf04f5 0x1d9e1e78766859f)) (q (w 0x3d440cc81707e1 0x205a1e0c3c1078a 0xf161f783f1078a 0x53c1fb84c50945) (w 0xe41d0414f8baa 0x17562388498898b 0xb3a137c14304dd 0x28420e42cf8686)))))) (q (q (q (q (q (w 0x11400f441d897a 0x7e0b282d703f2 0x14620b2c2db034d 0x11425f42d78366) (w 0x12fe1fa84a685b7 0x1ab228cc1590971 0x178c227482382ea 0x9ea227c3f500fa)) (q (w 0x1e9c2264827887e 0x20a640b83ec8f4f 0xe0a416c3170efd 0xd0424b413f827e) (w 0x73e2bd81ce8683 0xb6a1c1c3230949 0x1b40d3416382c6 0x99c135835e894b))) (q (q (w 0x20f60d380268af7 0x210e0d5805b02a2 0x23e0a5808f039d 0x171a0e7c43d0935) (w 0x30c3c748458312 0x213603587fa8f1f 0x192429c43d0681 0x1b40d440658362)) (q (w 0x219e02d879a90af 0x224a434c1bb10a5 0x384418486d8646 0xbec1b587089063) (w 0x21a2437c3dd07b6 0x10e421148698a56 0x21e629886e490e7 0x140c1a182a1071d)))) (q (q (q (w 0xea423342a18a0a 0x16fc1a9839c90fb 0xd4e41f874d10e2 0xd6a418c3ab1061) (w 0x20fc438888b072e 0xea432748818e9a 0x2226070867e8c9f 0xede1dd83b70b41)) (q (w 0xd4a1ddc74b0539 0x152c14e435381d6 0x144c15f88489137 0xadc1cf450f8a1e) (w 0xe9c03e80cf0f5e 0xc00280f0856f 0x21262cc86c081e3 0x27244ec0eb0d5d))) (q (q (w 0x14ac062879902de 0x3160e48626813b 0x9ea313c3a90e09 0x54420a489f8882) (w 0xc8c465804c882b 0x3a415583a09143 0x22a606f8114914b 0x1c0a1ddc3bb0b81)) (q (w 0x22be38286ff07d2 0x1bd437f863d0e05 0x484093863a8deb 0x14e4299870a9163) (w 0x22d6090885c9167 0x220245fc11f0ced 0x1942440c36d016e 0x1b42460c1250242))))) (q (q (q (q (w 0xdb433548c581d6 0x186e30d8498918f 0x23260dc81370969 0x232e0dc813704c5) (w 0x233609381250c71 0x1dec3e387850ea9 0x1d52467c0b70eab 0x22da3aac73d05de)) (q (w 0x11041c748b784a2 0x6763568799033a 0x14f2087c33b021d 0x21f4383438f8fda) (w 0x181c38344418e16 0x159a29ec7090e16 0x1934322864908a2 0x1916105868688a3))) (q (q (w 0x167a343c4cf0995 0xbdc08747998852 0x20fc2fd860f05e2 0x43e21487350e42) (w 0x2212178c1ab04b5 0xbec33f42f788c6 0xdb432c47ed8c76 0x23461b6865090fb)) (q (w 0x9ba3aec4df0eb9 0x6c00c426f879e 0x6e10b80928033 0x1912049c5350911) (w 0x9dc405448987d2 0x276109809c8c8b 0xf02343c4dd0d0d 0x52c3ed43c1879e)))) (q (q (q (w 0x202e1f488688fb7 0x122200fc4e7003d 0x484418448989c2 0x114617d84509063) (w 0x20fc39e83ab0fd9 0x66e071819a90d3 0x1b8a2d5c1b90b55 0x4cc33b48d588c6)) (q (w 0x45405b80df0cba 0x1d342a5811b0f8e 0x236e05b885c91b3 0x10661f884190721) (w 0x15462cf86070aa1 0x19fa31dc1230c75 0x21641f848dd823a 0x218408e863a90b3))) (q (q (w 0x218623180928c77 0x1f1a46fc1af004d 0x8bc470c1f70162 0x68c02d819311c7) (w 0x9c0ac87c5008a 0x82c46f825d0236 0x68c02d88e291cf 0x1102471c1590f8a)) (q (w 0x171430a83df08a2 0x158438d87230f0a 0x6fc1ec4441822e 0x1104058872d03ee) (w 0x4cc09b85a7047a 0x16c0be818904a6 0x9c0ac81a70346 0xf66105825d0236))))))) (q (q (q (q (q (q (w 0x9c220c1590f3d 0x239c1ec813b04a6 0x210410588df04ba 0x11461b586c487b3) (w 0x161230ac3730cc9 0x19822a8c59f0aa2 0xe4c419458586e6 0x37c43848338cca)) (q (w 0x19a43688683016e 0x19941c9863691cf 0x23a631283d88c6f 0x95408d88e3004d) (w 0x1f9c471c8e904ae 0x23ae1ec88e904aa 0xb942488307005d 0x64c14d862308aa))) (q (q (w 0x1f140d180450032 0x95c475813702b2 0x238c01388410802 0x661ec88e904aa) (w 0x238c00c81330fcd 0x661ec88e904aa 0x9a017c1af04c5 0x92c41241378b5e)) (q (w 0x6600c81368537 0x4de45888bf0c85 0x236a183c5510a79 0x15bc00c43d9823a) (w 0x198446d867a8033 0x236c34144558d92 0x190229ec6690da2 0x18e22a8c6c50b76)))) (q (q (q (w 0x237433248bf919e 0x23760b784b8919f 0x193a471c11d0ced 0x67c174464f85f6) (w 0x47434048e988ba 0x82c3f348eb8cce 0x237c105855891db 0x1dfc29348ef8032)) (q (w 0x95c45e809291e3 0x6bc28c42578356 0x15462a886cc917b 0x1cf42dd82ef117d) (w 0x1d5245fc74d0ed6 0x1d563728665016e 0x2f41db805d0a85 0x22d443781150182))) (q (q (w 0x1a0c326836901be 0x1a5436d86f10da2 0x1e6422a43b786d6 0xa1236dc8330a7a) (w 0x9c0a281b502b2 0x17ec2608256850b 0x46c45f86e10dd2 0x1d5431985490b4e)) (q (w 0x94412e85a70236 0x82c00c8285116e 0x236402d87c4850b 0x1544099802710d2) (w 0xa1409e874d0ed6 0xeda2a8c8ef0236 0xede3a6876b0a96 0x1e5c42182f5091d))))) (q (q (q (q (w 0xd5405e853b015a 0x217417ac00d00ba 0x1c7446c836f06ca 0x1b5434686770c86) (w 0x1b1437086e90dbe 0x1d342a5811b076e 0x18cc2a4877b1022 0x1c241b586e4876f)) (q (w 0x4f40998551076e 0x1f1a142c8ef050a 0x6fc47043b78e5a 0x16c0be83b7044e) (w 0x8f40ac87c50346 0x804260825704ba 0x1b6c29e84550ace 0x152c2a687230a92))) (q (q (w 0x1d34294877b0c66 0x18dc0a0813b0236 0x23bc0a0813b0236 0x95e1428019004e) (w 0x152443882f50229 0x18cc06f854b1022 0x194431c874d0ef6 0x10a432f86530cb6)) (q (w 0xdbc1b2858506e6 0xbd62d1811b11ce 0x95c17a86150e11 0xa1409d81410286) (w 0x1144368425791de 0x9c12b85ae850b 0xbd60a887e284af 0x22f41b7c4710c45)))) (q (q (q (w 0x6dc2b784010f8a 0x644778257004e 0x49c2dd40199082 0x52c0a684a684af) (w 0x10a6025850c876f 0x1312228c323097d 0x5c40d344558646 0x13160a88044897f)) (q (w 0x1132286c7d10ff9 0x13740ee453d88c6 0x14d4297870a8aa3 0x14bc29887088acf) (w 0x16ee075839c8b0b 0x197230ac71f106e 0x1762311c8cd0e86 0xc5c1f842cb8596))) (q (q (w 0x18de09d83c48bb3 0x1c4216ec21905b9 0x235437246398ace 0x194e0d784b48c87) (w 0x4cc32dc217005d 0x1a3618b88908cbf 0xa5236dc7830225 0x1dd4116429588e2)) (q (w 0x1c0c29a86fe8dbf 0x17660a185d88dff 0x1c7637d85350ded 0x1d0e08d87770c45) (w 0x1d561ff84390d45 0x224a3b5c1b90969 0x161431c43bb8776 0x18e607085c88b0b)))))) (q (q (q (q (q (w 0x1baa3bac15d10e5 0x21e437546438c86 0x226c3a647839166 0x1c1c1f4870e8fa3) (w 0x1e323f1c5390a66 0xc2c24c80c9058e 0x19140db86a88f1b 0x20ce41b839e8c8b)) (q (w 0x1d9c08d80e10622 0xe8c0b488d30d02 0x13f439b4843854e 0x3da27ec30b102e) (w 0x191406484fd1086 0xf3c27084df0d7a 0xa9c41944fd8616 0x191607080c90bee))) (q (q (w 0x5a434081410cce 0xf3c18583a30ece 0x205a168c77f05a2 0xc2c1e782d10256) (w 0x9f402d862c8257 0xf3c16382e505d2 0x1912163c11b0616 0x4ec38786810766)) (q (w 0x199c16382c307d2 0xf3c1f783610716 0xc2c09580f7102e 0x1c4c28080f68257) (w 0x4ac1c380510876 0x422028c30b09fa 0x8640448109887a 0xb32044c3e9087a)))) (q (q (q (w 0x12641c3812b836e 0x205c18a83ff08e6 0xb0c21986a28587 0x9a161c4dd0bde) (w 0x4ac21842c7836e 0x4ae16184ff070e 0x10c2084c4dd0211 0x4ac21e84dd0e2a)) (q (w 0x1374268881e8257 0x146028812b0702 0xa9206bc0e301ad 0x171a00bc01d002e) (w 0x4ec129401d87d2 0x6241f487a304c6 0x5bc337401d803a 0x7610c801d0346))) (q (q (w 0x1caa095c16f0345 0x72161c1130e3e 0xeea00ec027036e 0xb36298867f0646) (w 0x157c1b085fd0395 0xc8c14e809907ea 0x1a1433586fd0e0a 0x5bc03784010796)) (q (w 0x16c16681a30432 0x9340ee41cb834a 0x4ec08d81ca853b 0x72e14e801d0282) (w 0x1aec19187710621 0x15ca14ec5310cfe 0xec419d846503ca 0x112c25084a706be))))) (q (q (q (q (w 0x17f43c283f5073a 0x158437e87af0bc6 0x3842fb806f0abe 0x19ac38587050646) (w 0x1a5c36e86f30d0a 0x6242b48731053a 0x4ec08d81cb02fa 0x1c3a037c141003a)) (q (w 0x1bc38385310ad2 0x1be0d7810d003a 0x72e1bb837b0b41 0x165a059c0b30a85) (w 0x200a048c3330122 0x6d4354429d81fa 0xb4610b825a859b 0x199c32582cd112d))) (q (q (w 0xc5608d8125024e 0x46c199c7770d51 0xcec0bb829c8677 0x8c004429d8236) (w 0x76c0b580a5110e 0xcf4082805500f2 0xfbc189807b068e 0x14d400c86bd06c2)) (q (w 0x46c3ef88170e1a 0x8e18a86e70b62 0x5a415182cd0105 0x32c14e802307c6) (w 0x205c38685350032 0x1b9c2d8811b0fbe 0xa8c20c4023862a 0x1c1c0de83190106)))) (q (q (q (w 0x46c3ef88170046 0x8e18a86e70b62 0xc6402ac2cf07dd 0x40c1994079837a) (w 0xfbc15182cd010a 0x1f7c40b807b8832 0xc5437385b10236 0x6f63a881188207)) (q (w 0x185c1a3810501b6 0x16c081831300ea 0x14d433380b70046 0x205c38680790e0e) (w 0xc5437385b10fbe 0x5843d440238236 0x20ec2cf85f103ca 0x1a4c36c87350e9e))) (q (q (w 0x1c3c38687070a6a 0x1c1c29a80190d7a 0xc4c19788b70e1a 0x1f7c40b836105de) (w 0xc5437385b10236 0x1af4011820700f6 0x1e438385350032 0x1f7c40b80b70e1a)) (q (w 0xc54373811b0b62 0x6bc35440238cce 0x8c091864a80eb 0x98a011c8eb0cce) (w 0x8c10b811b00ea 0x1e62a581188047 0x9c03dc1890ff5 0x41617181a68207)))))))) (q (q (q (q (q (q (q (w 0xa7629b87e30e19 0x220ccc1990a89 0x1842166c85700d6 0x2bc05242e38722) (w 0x10541af43198656 0x14ac2a3878503ea 0x11c414a88f08657 0xcce06f878e852b)) (q (w 0xcee2e0874b11b5 0x9a19ec8271171 0xc0a1a3c16f0346 0x604309437b8a1a) (w 0x20dc1d043918742 0xeee08d8866873b 0x16341f1c54b095d 0xc03581de882b))) (q (q (w 0x9a001c1910326 0x10543fe4191881e 0x3841ce83108327 0x137425b41df8646) (w 0x105626f841e873b 0x14221a7c4dd069d 0x135443b441989aa 0x3ac423871e883f)) (q (w 0x10ee3fd80268867 0xd1a21ec32306bd 0x6c401344658926 0x12de0ae80268363) (w 0x98a268c159004d 0x197c01344fd8286 0xab42bb818489ff 0x65401e82b9055b)))) (q (q (q (w 0x8b411485bb0742 0x1814301854d0b7e 0xd7a01ec0eb094e 0xd641e5422d9116) (w 0x140609d82608573 0x18ba18dc31b00f9 0x103c131450d8416 0x9a2b9c189036e)) (q (w 0x14c42fc45778ef2 0x28419645bb88c6 0x170634381a2865b 0x1a321eec2fb07b9) (w 0xb6421043898712 0xcb216cc1a70936 0x6ec14a432d867e 0x1a6214ac6c10d76))) (q (q (w 0x1eb424c833f836e 0x1aec29786c10a4e 0x149e3db86bf0a6a 0x1dfc14c833f0e91) (w 0x14ac1df87ad05f2 0x14bc36084770f6e 0x17de35f85350d76 0xd1413d833f0f91)) (q (w 0x1aec23b87b701ee 0x1b042fb85250a6a 0xa5429386bf0a5e 0x1edc35f85350a5e) (w 0xa5623888a281ef 0x1a6219fc6bb0d82 0xc2c24d816f0972 0x3dc12681bb067e))))) (q (q (q (q (w 0x14d429786bb0d82 0x165a07bc6bf0f6e 0x7fc04683310072 0x342df82b70156) (w 0x21c43a6854b022a 0x33c41f829101be 0xd8c1b485a08157 0xcc6423811483ff)) (q (w 0x98c12e811b047a 0x1dfc1f282a4867f 0x130c44242a587ce 0x149e23887a088ef) (w 0xba4175829711a5 0x17de15586128b2f 0x14ea2fcc0250029 0x21ac32446038502))) (q (q (w 0x18b611e87ea8c23 0x5601281530029 0x7e2012c20b05b5 0x1e2435e42db82b2) (w 0x1af4011879a8c5f 0x1a3609680268c8b 0x14ea351c51f1095 0x72444a46dd8072)) (q (w 0x1c56298874c8e27 0x92395c1b3051d 0x172a012c1af02b2 0x12cc1ff865508a6) (w 0x1b5a259c4e30952 0x9a6134826d0892 0x14bc38380510e19 0x37c34040518a62)))) (q (q (q (w 0x21401f805884db 0x15d40c2403f8106 0x21605a885e80b3 0x1c1a0c2c7f708b5) (w 0x85c42845758366 0x34c15188128b97 0x185c16740d381a2 0xb3e0ac84d68547)) (q (w 0x185e0138635045e 0x195637081250cc1 0x5a42d881391051 0x106164804082d3) (w 0xce61e7833908d9 0x9c2d8c1871099 0x143628680268cc3 0x143411782cf004d))) (q (q (w 0x14ac26881f8859f 0xe0a167c20b059e 0x9401343838986 0x16c3a888a8804b) (w 0xd4e1d4835289a3 0x14360a181b504c5 0xa3c21084530929 0x20540ae84350f6a)) (q (w 0x1b5e05c835c892b 0x1cde29584e10031 0x50c2d547498a5a 0x16ae3a4808b0f66) (w 0x14b43fc810705f1 0xf0c3bf851f052e 0x97c23680f507de 0xa9c19d83a0820f)))))) (q (q (q (q (q (w 0xe3c17e80e30646 0x139c3fc888f0e1a 0x14b4368858509ca 0x41c13c83450686) (w 0x16bc12886830252 0x19a4105846d04be 0x41e2c287b30efa 0x97402d817d0c59)) (q (w 0x5640d787c50346 0x1a0c06f80b7004e 0x1df433481070276 0x82c29a86d10c9a) (w 0x18b2083c5850f66 0x97402d817d1112 0x6bc3e281a30276 0x9c10581590b5e))) (q (q (w 0x1df433286cd016e 0x22c08385850f66 0x1c3a045c5ab0e92 0x166c00c405180a2) (w 0x641b7859a820f 0x14642b784890802 0x6dc105801f0f8a 0x23b42388518803f)) (q (w 0xc2c09d8499036e 0x6dc1058263003e 0x7e012808b004e 0x22e27087b30e6d) (w 0x7c04582cf0a59 0x83c30b82da8117 0x6bc2ac412989c2 0x4a410580190b0a)))) (q (q (q (w 0x9c04583cf003e 0x7c167856e8033 0x1892045c0190912 0x6400f8107049a) (w 0x10fc3c6408b8116 0x6ec420808b0cde 0x9c0db84410032 0x660128019003e)) (q (w 0xf6a00fc8270861 0x185c0fc402586d6 0x8440fb408b89c2 0x4a60368026820f) (w 0xe720ddc4df0ee9 0x14cc1ca41f7899e 0x83e29c83dc8417 0x202a12fc4e10aa1))) (q (q (w 0x49444042978432 0xb6e29882f6859f 0x24217bc53310f5 0x13740ce409184d6) (w 0xbe62b38306833b 0x1e6217ec2190b09 0x14bc23b43078a6a 0xd0e37f86f48677)) (q (w 0xbe21b7c52b0849 0x1b43bc42f989d6 0xe5621c83fe871f 0x12ea1cec65b004d) (w 0x202420e832d0966 0xfb2196c24d046e 0x37c36843dd8276 0xe4e1c985350d06))))) (q (q (q (q (w 0x107632685350c91 0xebe1d883af07a9 0x1b4a212c8df04b9 0x1e2218c6d10a5e) (w 0x14d433f407981d6 0x14d436844398d06 0x237c13144418d9a 0x1a14298867e88db)) (q (w 0x2304471865c88ef 0x19743b286e88913 0x3ac19844b38d66 0x16c3e180268663) (w 0x1396070867089c3 0x1acc32e80b510e1 0x7cc0f0808e89cf 0xeac055455183ea))) (q (q (w 0x136e1a284da8157 0x6a22b3c1790935 0x30c35b41a9859a 0x16ae08d865a859b) (w 0x188a0e7c1b3039d 0xc5c0b445af8b56 0xe244694169878a 0xf3c2c787cd027e)) (q (w 0x3840758672827f 0x6e4016803e862f 0xfe39d8112805b 0x161c35285cd0ff9) (w 0xe262b085470abe 0x161c3fe87f30605 0x170c01343c58bfa 0x9a2e6c05b0b1f)))) (q (q (q (w 0x17343e346178c32 0x18960b984008b9b 0x45c06184e50229 0x1afa316c54b09cb) (w 0x6433846f58186 0x54c20d4737840e 0x1cdc328473b8502 0x21c444c874e8e6f)) (q (w 0xe1c26f85948e93 0x11bc35c43818702 0x1d963ab868088df 0x1bba266c60b0999) (w 0x182e2058405115a 0x1c3438788610e01 0x129401347718df2 0xac4214845c8eeb))) (q (q (w 0x14dc29988ae8563 0x1dde03480268853 0xcea01dc03b011d 0x1cd42e283d70902) (w 0x11fc17987ec87af 0x79c0cc42f38402 0x53a0ccc511091a 0x118c235816103c2)) (q (w 0x1e1c1dc82f30332 0x19e42fd84f3085a 0xed426186750cda 0x188430785f10e6e) (w 0x14d43bd85ff0e6a 0x643c0867083c3 0x1e1c0cc846b05e7 0x18840f0837907a6))))))) (q (q (q (q (q (q (w 0x19b433c87350be2 0x66626185350cea 0x19e4339824105e5 0x181c34141e18cda) (w 0x19dc341819906d6 0x5840f1814e8333 0x130c29a84f50c7a 0x87c124414f88d6)) (q (w 0x16440a781e703c2 0x11ac23485a107aa 0x1dec106833b0bfe 0x14d433a866d0cf2) (w 0x183c0a7c4c305b6 0x14d41ba83790e6a 0x7860cc86770d06 0x78439a83d70525))) (q (q (w 0x130c29a86770332 0xc8440d41998d06 0x5842a285d707ee 0x83419d81e708d6) (w 0x14d433a866d0cf2 0x13dc27984c305b6 0x1d1426185fb0a6a 0x96a0f0c6830a6a)) (q (w 0x123c10081ab0282 0x10b4148865109ea 0x78e11e853506fe 0x183c0f18365029d) (w 0x78439a820d0be2 0x66434184c30a6a 0x19b41d68160829f 0x8f417841618cea)))) (q (q (q (w 0x8140b08511091a 0xbbc30384f30402 0xe8c1f683ef06c2 0x1cd4310860f0be2) (w 0x19c426181410a6a 0x53c0cc83cf0032 0xdcc303414f8d06 0x1a0c0a787370ca2)) (q (w 0x5860c483ca829f 0x6661f787ff07d9 0x11cc24c88e9031d 0x63e18087cb055e) (w 0x112a0f0c0b50e3d 0x14020a6c149029a 0x18940b041e384a2 0x8362da883e83cf))) (q (q (w 0x205a105c36b0415 0x1c3a120c3ed1072 0x14c438686e70672 0x6a124c535053a) (w 0x17943d3401b8716 0x1c3212dc6330f8e 0x1543b3429386d6 0x640c481dc80ab)) (q (w 0x21c411081f0855f 0x8862948583016a 0xb6216dc05b0ff5 0xb6621a815d0366) (w 0x1ef2178c0e10d01 0x199a179c6a9030e 0x81c0f943218c72 0xa7402886e68673))))) (q (q (q (q (w 0x6940be815e8677 0x1a0406f82430d52 0x1d4367870f0676 0x1a0419d811b09a2) (w 0x14c15643658d9e 0x8ac1cf81970066 0x156c2c387af01f2 0x14e1b986d68067)) (q (w 0x3e61e781410331 0xfc20cbc13b06c9 0x982156c3cf0b2e 0x29c35e4365835e) (w 0x29e285833b0032 0x85c1bfc2210ccd 0x643d186bd0402 0xeb6354815f047a))) (q (q (w 0xed635482d70f45 0x1a842a587570ccd 0xed411e822b0b1a 0x1a0400c86bd043e) (w 0x1c3c14e86e703c6 0x1aa41d681b7014e 0xed62a58756875b 0x57c11e821704b9)) (q (w 0x80411043b980ea 0x199c0af823d04ba 0x1d400c86bd0772 0x8ac11e86348443) (w 0x1d5c1dcc55f0b0e 0x4ec0a086810cce 0x924373870d0d7a 0x88414e85350032)))) (q (q (q (w 0x8861d687070d52 0x199a124c3b90d51 0x86c09d83ad8eca 0xa7412e82610dce) (w 0x80410d837e8773 0x1d411e83b904ba 0xee600c86bc86ff 0xeb21bfc24906fe)) (q (w 0x1af41e781e30036 0x57c14e80190dce 0x1c3c03a824906fe 0x12bc1dc40a7814e) (w 0x199c0fe86bc8493 0x21c405880b70186 0xf3c373829d0d52 0xdfe07586ce83fb))) (q (q (w 0xbc43258131112d 0xf3c373831503fa 0x69c0a885508263 0x1f1c02d803500be) (w 0x1dec2a386a90db2 0xc540fe80c305e3 0xeb61e786e7053a 0x7ec0b182f30011)) (q (w 0x87c1d686bd0422 0xdfc098852b0d52 0xf3c373831503fa 0xa4c29587288263) (w 0x17c40d5848f084e 0xc5439e83610e6a 0x15d41e786e7053a 0xc920b1c1310d52)))))) (q (q (q (q (q (w 0x1aa40fdc3f9036e 0x4c40fd81628423 0x4c61e786e70d52 0xc5410885b50e79) (w 0x4c41e786e7053a 0xddc15f84c882c7 0xdf428985150522 0x199c36c80cf107e)) (q (w 0x1b9c14e87350c42 0xf3c37383150752 0xafe13686ce83f7 0x5ac3af805b0f85) (w 0x1aa400c825d0d7a 0xa74179c74d0a96 0x4c433383cf0dce 0x94415f432582c6))) (q (q (w 0xc540fe8325049a 0x7c20fec3cf0dce 0x7ec2a381c10406 0x1b9c14e86cf0ef6) (w 0x2d40fe870f079e 0x8320fdc1310cce 0x7ec1258681077a 0x1b9c18a829d047a)) (q (w 0x1af40fe870f079e 0xa7417981310032 0x4c433383cf0dce 0x12c3e9413182c6) (w 0x93c30c404b85da 0x69402d86a682c7 0xa7409880230d52 0x5f4075822083f7)))) (q (q (q (w 0x1aa40b186cf03f6 0xeac34083a90e1e 0xa740988023019e 0x152c075824882c7) (w 0xa7409880230e9a 0x93c2b4803083f7 0xea438781fb0d9e 0x8c06783ab0d02)) (q (w 0x11fc0b1829d0262 0x2ce05981ca83f7 0x8c14e82930e79 0x16c32241cb8262) (w 0x1c1c1f481ca83fb 0x58c2e341cb83f6 0xa4c0e581fb0e0e 0xa7409880230e7a))) (q (q (w 0x104040416380ea 0xba40d3816d1192 0x4c4354864b00d2 0x1060b1821105de) (w 0x10417d81cf0e0d 0x1060b182ef0d52 0xbac13e836b110d 0xa7409886a900d2)) (q (w 0x1c3400c86bd05de 0x16f2020c1630082 0xbec383849b03fa 0x84400c80410c96) (w 0x1d342a5816305de 0x10614e81310d52 0x126a0b1c13103f9 0x152c3a941cb8b7a))))) (q (q (q (q (w 0x4c439c41cf8e9a 0x1b3c01181ce83f7 0x1c1c0fd870d0a6a 0x73e09888410d7a) (w 0x1aa40c481dd049a 0x79c0e781311082 0x19ba0e7c1cf0d52 0x6dc02086e7086a)) (q (w 0x1aa20e7c1cf0d52 0x125438341e782ba 0x1f1c1ae853504fa 0x1a84386866706e6) (w 0x1043738023082a 0x1af406181cf0806 0x16c32285610f0a 0x6435481e7034e))) (q (q (w 0x1c320e7c0750262 0x1b9c354853500de 0x37c17841e78082 0x7ee098802310e2) (w 0x11e429a841f0e19 0x3d418582ff0e0e 0x192c05a81fb00a2 0x5040a186810cce)) (q (w 0x1d402086e70276 0x1c34183870683fb 0xfb425a82d706c2 0x1be4098877f049a) (w 0x98c1008261039e 0x83635480410dce 0x167c17c84270fa9 0x84403b870c8423)))) (q (q (q (w 0x98c10081cf06c2 0x84619d80410dce 0x17b438385e9092d 0x8441f683a30d46) (w 0x1c3c19d87350c42 0x7f4130823d041a 0x1c0402086e70262 0x7b40b141fd80ea)) (q (w 0x23720b1c5290e96 0x14403183451012 0x199c32580b503f6 0x4ec0a081430d02) (w 0x1b9c09882a307de 0x1aa40db849b0082 0x1dfc425406383fa 0x6dc24c806307d6))) (q (q (w 0x10437381310d52 0x504190406383fa 0x1a0438787150a96 0xfc41f5817b0efe) (w 0x7f402086e70262 0xba20bdc0630e0e 0x1dfc469833b02c6 0x7f402086e70262)) (q (w 0x384438416382f6 0xe42106c1310046 0xa9c3d7827f0502 0x3242af862f014e) (w 0xad436782c301c2 0x14d4386881703ce 0x199c34080b5041a 0x1bbc34981410276))))))))) (q (q (q (q (q (q (q (q (w 0x7b40e786f90046 0xd8403187070e02 0x7f40b183ef02f6 0x18e09880410dce) (w 0x7a0b1c4e90a59 0x7e13b8275036e 0x192c34080b503f5 0xd841f885d90276)) (q (w 0x1b9c0988207060e 0x18c0e786f90082 0x50442c417b8356 0x17c0c1825a83cf) (w 0x91c3e3803501ba 0x87c2f680b50b92 0x65c1d1864b0d02 0xfc41f585d90276))) (q (q (w 0x1cd431080230db2 0x1c1c23185290e96 0x1c3c38086a9003e 0x18c13a81e70cce) (w 0x17e09880410dce 0x17c4386817b0ee1 0x73c00f87070e6a 0x9d40f386670d52)) (q (w 0x4c402086e700c6 0x7c40b805e803f 0x104373806304ea 0x18c02086e7060a) (w 0x1b9c1828062803f 0x18e4340405f8082 0x9d40f38667078e 0x37609880410dce)))) (q (q (q (w 0x4ec398820d0d01 0x17c0f381ed07de 0x104373806304ea 0x7c02f80dd0262) (w 0x7e03185290e96 0x9f402d80150c25 0xaac15482e50e2e 0xfc3d7839f054e)) (q (w 0x18e4070855f0ac2 0x1a4c0a1864b016a 0x1b9c09880230dde 0xa2c0e786f90082) (w 0x17e0db87c8802b 0x4bc38685350e0e 0x14409886a907e2 0xfaa06ec0410dce))) (q (q (w 0x1c0400a83a30202 0x79c333813b0d02 0x4c402086e704ea 0x7c031830501ba) (w 0x1b9a00ac0410dce 0x65a00fc041060a 0x10437386a902c2 0xaba031c1cf0802)) (q (w 0x5403186a9049a 0x4c4011887081bb 0x1e2c22f4101816a 0x29c1f5817d0746) (w 0x40429a870d102e 0x1d5c06f855f0f5e 0x50409d86670d02 0x8c38380dd0d9e))))) (q (q (q (q (w 0x100402086e70262 0x7c13a8015039e 0x67c14c82ea81bb 0x4062ea87ef0ec2) (w 0x5ee02081970dcd 0xf3407f80fb03a9 0xfac1c384e881f7 0x4040bd852d01f6)) (q (w 0x104373813101ba 0x540f681cf0802 0x1db206ec01f0d52 0x104373813100be) (w 0xc1a02fc0dd0d52 0x199c1b080fb840e 0x206438681e707e2 0x7c06e805f0e0e))) (q (q (w 0x104373813104ea 0x172200fc1cf0df2 0x192c10f80b505e2 0x50c0bd86670d02) (w 0x4c401181410276 0x1aa40db80410dce 0x58a02fc5290e96 0x13ac0e781ed0262)) (q (w 0x1b3c1ec868081bb 0x6c333856903c6 0x6bc09880410dce 0x17c03140ff8d52) (w 0x1d2c07f8075096a 0x37438680150a52 0x5f411e859280bf 0x68c36786810c6a)))) (q (q (q (w 0x199c354856903c6 0x4c402086e70036 0x151c0f98151035e 0x3fc33385610172) (w 0x1aa402f80510036 0x1b9c06e870d0262 0xb542e140638082 0x205c26a83eb0a12)) (q (w 0x1dfc1ab845f04f6 0x4c41ee826c80eb 0x55207fc0410dce 0x29c07f881709f6) (w 0x1d40be81890d9e 0x144100852d0efe 0x374386805f00c6 0x8c3548015003e))) (q (q (w 0x100402086e70262 0x98a00ac3b9039e 0x130c2dd401f8276 0x7bc38c82268047) (w 0x1060e485830a9a 0x1461d283a70f2d 0x14e433483e90cc9 0x17e299866b0a6e)) (q (w 0x18e20182d90061 0x134c0bc87e90935 0x10c119825d065a 0x20ac3844075849a) (w 0x169c40e86e90c9a 0x17142b087230f66 0x9d417140a78e36 0xaa42fb40dd88f2)))))) (q (q (q (q (q (w 0x1d2438e839f02a6 0x169434a86f10db6 0xa2c1ae835f06e6 0xe8c152877f04fa) (w 0x31c1a180dd0c62 0x5e410080a7079e 0x11d40bb84d30982 0x97410c861900ea)) (q (w 0x1e14391855f0f5e 0x98408d81110ac2 0x1cc402d80db049a 0x1ecc0de40a78032) (w 0x16c13080a70286 0x97410c807501b6 0x29e00c8731049a 0x199433485350379))) (q (q (w 0x86406d8075014e 0x64398824d04ba 0x12943ad407580b6 0x61c0d080750f3a) (w 0x5ac0d3824d0086 0x85c03ac24d04ba 0x29e0d7824d04ba 0x5e40b581650935)) (q (w 0x51207fc24d04ba 0x18c274410180d2 0x62401880ff0a5a 0x6bc00c856903ba) (w 0x9c031c24d014e 0x1aec29c86b2814f 0x17e02f865c81ff 0x44632681270dd1)))) (q (q (q (w 0x10a2098c83f0965 0x14d435f41558a72 0x520b1c0190d76 0x5543714165818e) (w 0x1acc29986c082ab 0x14bc35f417b8032 0xf0c01641838d82 0xcc2016c31307de)) (q (w 0x107421c8441023e 0x60e00c8182832f 0x73e36285370da1 0x75636285330da5) (w 0x28c267875503ed 0x1e0c12681d903b6 0x152051c0190f66 0x1b120ecc3cf0616))) (q (q (w 0x19da0eec6cd0a72 0x1cfa0f1c67f0a72 0x7cc1ad820306ce 0x22a20f6c0b904fe) (w 0x20b412041ef8dbe 0x4be1e78143025e 0x7de1a484cf0ea9 0x11041c981c903dd)) (q (w 0x1b4a0f7c43902c6 0x18520fdc6cd0a62 0x8a20fec3c50746 0x19920e2c23f038a) (w 0xc7440642038a6a 0x12442498054841b 0x80e101866880ab 0x7f2108c0df0711))))) (q (q (q (q (w 0x157c07580c30646 0x14dc34141fd8ea6 0x29c16b42218cee 0x8ce01387b30f46) (w 0x2bc05284a50011 0x6fc26980f30196 0x7bc199829f002a 0x1140be852500b6)) (q (w 0x110421c852d034e 0xb5c0b5840f02c6 0x97410083cf0032 0x98409d81410236) (w 0x7be0538233004e 0x9841f3856704b9 0x2211fc23303de 0x2bc0bc80a5002e))) (q (q (w 0x69c02280cb0efe 0xf9c1df83e50032 0x5441d1803f063a 0x6fc08d80e10db6) (w 0x15842a381f101e6 0x4ec21c81ef0c72 0x80c05a825d0402 0x8cc01382610282)) (q (w 0x9c031823f02c6 0x9a00bc027035e 0xcc200bc0170c6a 0x140c2e1804580b6) (w 0x116422e87f702fa 0xb2c16281dd0f66 0x9c126823d0786 0x95408d851f0a3a)))) (q (q (q (w 0x8e444f40a5802e 0x73a057c7f70a06 0x8f41e781ef8662 0x16c08d8017049a) (w 0x93411e81ee83e3 0x65a0f7c05b002e 0x8f40f783bf067a 0x16c08d824d04a2)) (q (w 0x9540528459015e 0x7be00b851d0a3e 0x8f416a85d5032d 0x16c00b824d04a2) (w 0x3fc0ef81e28467 0x32c18c41df8032 0x240ef8141077e 0x540ed806d01e6))) (q (q (w 0x115c11983e906a2 0x94400c81ef054e 0x5c28f818b049a 0x32e0be811b004e) (w 0x95401385bd063d 0x35c0f140f3802e 0x115c1a880f303ba 0x934128823d054e)) (q (w 0xfa40be80170746 0x1474057845881af 0x29400b82550a3e 0x111206bc0cb01ae) (w 0x3ce01387b30b86 0x38c0f080330abd 0x10e4220841d0406 0xf9c29685d501ee))))))) (q (q (q (q (q (q (w 0x35c07983cf0282 0x94411e80190196 0x5c1d18443049a 0xb7c15240338236) (w 0x5bc0b684970f66 0x69422e845b015e 0x9c28f851d0346 0x296052801704aa)) (q (w 0x8f40798045039d 0x14340be811b049a 0x9540528033004e 0x164c0f14045802e) (w 0x17c02283e903ba 0x5f4019850d027a 0x94411e8255014a 0xce0138017049a))) (q (q (w 0x16c0cb4045896a 0x103c01681a702fa 0x934128823d02d6 0xefc00b803304c6) (w 0xb60228027079e 0x5c12682d7004d 0xb60198263005a 0x11401682d70f65)) (q (w 0x934013803304c6 0x12a400a402d802e 0x38c1bd84590a5a 0x73c11e82d503e2) (w 0x643db8017049a 0x1fd426087b308e2 0x4ac0be82210f66 0x175416b844504c6)))) (q (q (q (w 0x93412880f30f66 0xce00b8027005a 0x177c2904045852a 0x1214241804e814b) (w 0xe82027c4170e76 0x117c25e82a7063a 0x29428d804f07e6 0x1b6c10386f10e12)) (q (w 0x68c0d2815100b6 0x7040be871d0af6 0x138c0a581bf038e 0x155c00a82290456) (w 0x161c3d787851022 0x157c2b085630712 0x107405a875701be 0x3dc11e811b0286))) (q (q (w 0x10e400c83cf0a5a 0x80c126844104a2 0xb401986a1008a 0x1632052c027002e) (w 0x103c0be822b076a 0x80c052826301c6 0x3dc02284390882 0xcc1e786a10a5a)) (q (w 0x934128823d0032 0x1632019c017004e 0x68c0be8227008e 0x9c25a811b047a) (w 0x540e4805b002e 0x15f2022c03309ba 0xd5c28d8509102e 0x1140d0816f030a))))) (q (q (q (q (w 0x5c10c84b504a2 0x11601987f7004e 0x7b4304841311ad 0xdc40d683b1075e) (w 0x264245803f06be 0x118418b84270646 0xcbc26a84590a12 0xfac40282ef05aa)) (q (w 0x151c3c285490702 0x157c2b085630bfa 0x6c3968659022e 0x1a2c36186410d92) (w 0x1140ee86cd0d8e 0x13ac12682510a16 0x12d408d821907d2 0x137c2958017005a))) (q (q (w 0x1fdc02d84dd002a 0x146c3f840458066 0x68c0c2835702de 0x1abc06f833f02fa) (w 0x93400c804501fe 0x9c00b821907d2 0x11602d80330fee 0x11433881fd0ce5)) (q (w 0x12d408d824d04a2 0x137400a8019002e 0x8443ab40458066 0x7740f1805f0e62) (w 0x64286813d01fe 0x5c1268251004e 0xe0420c8804808f 0x11c02285c30a56)))) (q (q (q (w 0x12d410c84dd002a 0xcc1f48027005a 0x8f406187e103ba 0x5f40d38151049a) (w 0x540238045034a 0x5c25a821909ba 0xb6013803307d2 0x1abc00d81eb0cad)) (q (w 0x6940be802d01fe 0x137400a8047008a 0x94411e80190a56 0x86425a83e9049a) (w 0x6e01380170066 0x3fc25a811b07c5 0x9440f180df0032 0xf3c00b824d03ba))) (q (q (w 0x5f42e0402d87d2 0x16343fe822b002a 0x7740f180df005a 0x6c29683cf01fe) (w 0x6401983e90432 0x5c1268251047a 0x6e01381af004e 0x12e40a880eb0f49)) (q (w 0x5c126823d004e 0x540e488df0036 0x1852016c10d0186 0x12ac33780dd10aa) (w 0xca439887ab11ba 0x6c00b824d0032 0x1a7c18e83cf005a 0x237c01382630236)))))) (q (q (q (q (q (w 0x213439280088067 0x93401380030346 0x31c022c01b002e 0x154c01988df079e) (w 0x9c00d8017049a 0x5c12685528067 0x17e2023c01b004e 0x81c37887db0502)) (q (w 0x15ec0a8805b0db6 0x6040bf81a3034a 0x1e14115822902fa 0x44c2af85610b0e) (w 0x80c20e80c301be 0x8f421c86ff0e3a 0xf3c063801704a2 0x98c08d850d0036))) (q (q (w 0x9c01686a1008e 0x6fc3d2404791be 0x12e425e815101d6 0x237424b87310a36) (w 0x31c1ff8033008e 0x5c126823d0032 0x9c35083cf0036 0x574274403391be)) (q (w 0x9c00c852d0972 0xf3c00d8017049a 0xb601988df005a 0x5fc04681e90fb9) (w 0x128c20380130302 0x112c0a68269094e 0x17942ff80610836 0x1e942c585890e82)))) (q (q (q (w 0x118411e87fd05ce 0x5541fa81c902a2 0x125c25c815d0f82 0x6c12687b311ba) (w 0xb400b802711be 0x13bc06f86828067 0x5c128874100c2 0x7a42a284cc808f)) (q (w 0x5fc19a840b09da 0x89c25384a30292 0x142c023858b0c02 0x11e1fa8017047a) (w 0x18142248399094d 0xcc02380410bce 0x55411e81c907ea 0x5743e0815108c2))) (q (q (w 0x1ecc46e84970972 0x9c46f801b049a 0x882019c02d002e 0x5c128802d01be) (w 0xa0437887da8083 0x5fc2fa835f09e2 0x8ac134831d0302 0x161c2f18785097a)) (q (w 0x1b6c2af8561037e 0x10406184af0f4a 0x5743e08033002a 0x146c25c81510bb6) (w 0x98c24b811b08c2 0x9c3d982d711ba 0x237c00b824d047a 0xce00d802d02aa))))) (q (q (q (q (w 0x12d408d823d0325 0x28c0fb801511be 0x5c019802d07d2 0xfa40f180df0036) (w 0x5c128802d0066 0x1edc1f480fe805b 0x3dc29640338032 0xcc1e7801907d2)) (q (w 0x14fc301841a8083 0x21c23781c502a2 0x7dc02280150346 0x204435b8229037e) (w 0x157c2b0828f0b0e 0x21940be818102fe 0x18fc06f86570b26 0x1a840208163025e))) (q (q (w 0x19c40d78033079e 0x1a2435886b50d72 0x8f40138019005a 0xb600d801704a2) (w 0xfd40fa81c3009d 0x21c02d801502a2 0x1143fd810d0346 0x6c36586c90006)) (q (w 0x1a2c36382510ce6 0xf3c08d86cd0d86 0x12d406181430c82 0xfa40ee8027035e) (w 0x93400c802d0d5e 0x15844088547002e 0x1362019c5630aae 0x5c12681af0036)))) (q (q (q (w 0xc3fd4041804e 0xcc3cd805b008b 0xf3c08d80410036 0x77401381af096a) (w 0x6401686af07d2 0x19ba019c017049a 0xcc22081cf11ba 0x93400d802d035e)) (q (w 0x42a00bc027002e 0x984207823d02fa 0x9c2c281b704c6 0x19ba00dc0170862) (w 0x6c09d87e702f2 0x5c2c281b70b36 0x6e2af8587004e 0x19ba016c5e90fa9))) (q (q (w 0x166c0138585036e 0xf3c23d4033802e 0x10d409581890616 0x166c00d8033087e) (w 0x9c00b8585036e 0x16f41dd80548037 0x60c33788a3079e 0x5c2c281b70b36)) (q (w 0x5200dc01b004e 0x1fdc34e403390fe 0x126c2e382190682 0x69400d80170256) (w 0x98a020c027036e 0x11e00b804105fa 0x94a027c2190035 0x13c12e805580de)))))))) (q (q (q (q (q (q (q (w 0x4ec00d80270032 0x5c0208783008e 0x11b2020c027035e 0x152023c01705fa) (w 0x6c00c80470276 0x18d400b80270f06 0x6a023c0270036 0x13e01381b7096a)) (q (w 0x15600d8109008d 0x152c3cd85550fc1 0x5f40e482270b1a 0x46c01381b70082) (w 0x13c00e817b0186 0x752027c0170036 0x15400a804f108a 0x5c10c825d047a))) (q (q (w 0x7401381b70082 0x2112023c01b008e 0x9c0db8041002e 0x86442940558036) (w 0x17e00d84dd002e 0x1bc23b859303f5 0x974131823d0276 0x64020817d004e)) (q (w 0x11c3c1838b0f76 0x10617e80170036 0x11e46f805f002e 0x8f402a804f03a9) (w 0x5c00e821904ba 0x10402380150036 0x5e01381af002e 0xb6c08a401b8ea2)))) (q (q (q (w 0x36c00b874d0a96 0x1ba409f864c803b 0x474090811f0cd2 0x74020c6830236) (w 0x6c257401d81da 0x13e02d8116808f 0x19a2024c0170091 0x13c08d812301a2)) (q (w 0x30c0fa85810a96 0x8ec0df82c1012e 0x544034864d081e 0x1b4004801d02da) (w 0x56435f884d0ff6 0x1a84334401d89ae 0x1564728014809f 0x1afc33481d1020d))) (q (q (w 0x68405880c3016e 0x1ac0368009003a 0x48c027811080bf 0x17c00b87c70c9a) (w 0x16c00e8069033e 0x17e0b7808a809f 0x141a030c2e108b9 0x1be10e806b8b86)) (q (w 0x9a043c1b50be5 0x14ac16e408b82ce 0x25e00b874c811b 0xb204cc0170f8d) (w 0x53c33f402d836e 0x29626e80148147 0x52057c4bb0029 0x1d6c00a40c787fa))))) (q (q (q (q (w 0x34624e84028197 0xf6a06bc01707bd 0x133c00a40dd802e 0x3de00b84f881e7) (w 0x145a07fc0170a29 0x5c2894107802e 0x42e27180148213 0x52086c49d09d1)) (q (w 0x5c3b4411783a6 0x4fe2d68014825f 0x153a0a1c49d0801 0x5c41f414b802e) (w 0x5562b78014829f 0x1cca0b1c0170e9d 0x5c4434167802e 0x5ee00b873482f3))) (q (q (w 0x14a20bfc0171075 0x5c3bd4181802e 0x1f600b807c8307 0x15fa0c2c0170c65) (w 0x5c4384189802e 0x64e2f780148317 0x16720cbc0170e79 0x9cc00a419f802e)) (q (w 0x6d60eb8014835b 0x33a0e0c2d30029 0x5c13840cf802e 0xc624e80308387) (w 0x1ca0e2c6ad0029 0x5c2274073802e 0x73e00b8830838f 0xada0e8c0170a1d)))) (q (q (q (w 0x5c0af41d3802e 0x75600b846682bf 0x3120ebc017059d 0x5c08740c5802e) (w 0x76e24e82f8821f 0x66a0eec0170d4d 0x67400a419b802e 0x77e3438014833b)) (q (w 0x6320f0c01710bd 0x1274044418d802e 0x78e00b87928113 0x1c4a0f4c34f0029) (w 0x5c04241eb802e 0x7b600b87d0810b 0x92055c0170155 0x5c0de4025802e))) (q (q (w 0x7be00b87ce837b 0xc6a0f8c01706a5 0x5c42d41f7802e 0x7f6461801483f7) (w 0x1872101c0170b99 0x5c2594211802e 0x89e00b84e68443 0x1d62114c49d0c15)) (q (w 0x1d400a4233802e 0x5e00b813080eb 0x102200ac8230029 0x5ec3104131835a) (w 0x90c039822a835b 0x422039c0e30766 0xfd43d840e38982 0x16c3ec4109830a)))))) (q (q (q (q (q (w 0x1b1421b814e8457 0x8fe090814e8473 0x8fa120c3ab0ce1 0x8fe120867106c2) (w 0x222c026877d0e61 0x8fc3598361012e 0x9060a08730847f 0x132121c38b0e61)) (q (w 0xd84124c0971116 0x1acc09082f6849f 0x90c360867106c2 0x1aea121c23f049e) (w 0xecc2f0424f8046 0x914123820884b7 0x1a2435a80b704b6 0x181c0bd86210ce2))) (q (q (w 0x8fc36082430d7e 0x25c445804d06c2 0x6bc34c420986c2 0x181c100813b04c6) (w 0x92211fc20906c2 0x1afc1c582438e62 0x90a11fc361047e 0x4d40cc424386c2)) (q (w 0x1b041e383cf0486 0x82211fc209047e 0x115408a42098b52 0xa34028853b01d2) (w 0x2f40608721029e 0x25c2df854b0492 0xea405386c0848b 0x82435f82451142)))) (q (q (q (w 0x25c44585bf00e2 0xd8435886890d6a 0x195a104c23f0d66 0x824121424783ae) (w 0x90e32d86988413 0x47c32b88350c7d 0x34a12dc671023a 0x90a069c2790696)) (q (w 0x16ac01342438236 0x5de0bb84fc84d3 0x25a136c1bf015d 0x1cc412586af00f2) (w 0x90c12d811b04c2 0x5dc186808300b6 0x18fa03cc1b90236 0x1e412186570246))) (q (q (w 0x1e409286b280f3 0x1f7a03cc2430cae 0x1cc40f040838272 0x1cc4024413980f2) (w 0x9f42d887d282ef 0x222c02d869906ba 0x90e03c80970132 0x26402d807b0d31)) (q (w 0x4e4357824300f2 0x4e61e785a50e62 0xf3c121c3370c19 0x90a12dc13b047e) (w 0xf3c09d863700ee 0x6643b9824280ef 0x4e409ac1350333 0x2943d54139879e))))) (q (q (q (q (w 0xc3a09cc25b0272 0x96e03481a702de 0x1222138c1dd0d5d 0x1d0c0134273906a) (w 0x9de1b5830684eb 0x91a136c4c104d9 0x91e11f86b30bd6 0x1c213cc3230505)) (q (w 0x91c3c286bf048a 0x1a2435a83610306 0x8fc35980790d62 0x1e5c36e8066848b) (w 0x3ac1468013017a 0x1c412481dd074a 0x1f40cb87850f5e 0x1ad41b0814f0306))) (q (q (w 0x1acc03c86b10d12 0x1abc12282b5047e 0x130c0c440138412 0x10bc1e286708313) (w 0x78c1d184370756 0x8b404b420980fa 0x6b60d685ec845b 0x229a084c4630211)) (q (w 0x92c130423f8402 0x91e086852c848b 0x196213dc065004d 0x2e419c427f824a) (w 0x26412284888507 0x1acc32e80b5088e 0x5ac10b81710032 0x24a05ac02f0aa6)))) (q (q (q (w 0x93401640938356 0x219a016c1b704c2 0x1f5404b85c30a96 0x6dc05a811b0d66) (w 0x37c1f141ab8032 0x9443628677012e 0x6ac00c86b30ab2 0x1e8c0db80b50236)) (q (w 0x1f5c031855301bf 0x1d2031c0df036e 0x1d610c82170062 0x85c110803b044d) (w 0x5f41fd844d0016 0x131c26181b50086 0x1c8c2f1880f0982 0x1bac321818300fa))) (q (q (w 0x1b5410c86e900ea 0x1b8c03186e50236 0x80400c86e1043e 0x2e05a825504b2) (w 0x92c37584ad0359 0x1b9412e8559047a 0x6bc00586e300c6 0x16c0ae81a68017)) (q (w 0x2c05a811b0f36 0x6435980970a96 0x30c0f0400b835e 0x46c00c86b30077) (w 0x2e05a800b0d8a 0x8b2021c10b0845 0x18ac11140638186 0x1d62958435051e))))))) (q (q (q (q (w 0x18e135826700c5 0x18e03180190d61 0x58c12484c101b1 0x194c01340b583ee) (w 0x64a06fc11b01b3 0x3cc0e28385072a 0x42e10e852b03fa 0x16640a7864f0e15)) (q (w 0x64e0bd85c501ae 0x4160ae81050375 0x5640fc81170a31 0xb2404041178a56) (w 0x1a418485b90bd6 0x170c283838d070a 0x14ac015806500d2 0xae0138105043a))) (q (q (w 0x13941b0805b00d5 0x17cc00581330326 0x25c2a581170056 0x14ac08581af0b8e) (w 0xae013821d01be 0x1ec0e2865f0fc9 0x9c015821d0b86 0x41c06e86ea80cb)) (q (w 0x1e542e283610982 0x1c6c09f84cb08c2 0x13943cf87a10abe 0x4cc11e8253095a) (w 0x14ac00c85f304ba 0x16c015821d01be 0x1ae013806505c2 0x8f41e483310471)))) (q (q (w 0x5f422985230a42 0xe340d1879f03d2 0x3cc0ef8361070a 0x19402d806b03fa) (w 0xac10e80df0a56 0xae01381af004e 0xe2c28381750d3d 0xae295821d0056)) (q (w 0x1cc41f082030a0d 0x37c00c821904c6 0x362032c52b0056 0x14ac0ba850707c2) (w 0x68a032c06502e2 0xa84013852108a6 0x3cc0ce81df002a 0xac2190a56)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19948530483311984024567814),(1,1053968771541581995),(5,128657894269024),(9,119309226369078),(10,76473745627643075357769842),(11,614085966046746476140827131936),(12,183),(13,287),(14,1116995523670524024),(15,123707407597725),(17,4612231017211802509372),(18,1585333595798208544),(19,174),(21,136904164188274),(22,1085496165607530656),(23,12349464736),(24,9335169525961721348211),(25,16711925874),(29,3959873568),(30,4243228572395271315506),(31,414376247842521110),(32,1116988925325279265),(33,1044962120431878258),(34,8634112176468639735950),(35,3691249690),(36,9596829718),(37,1053964371884335246),(38,188024206589974),(39,1116995523670302840),(40,14315123814493904764994),(41,1540297597712261145),(42,842266599142613106),(43,544755278406032920444406988938),(44,1819512526527094794),(47,1121524412870754487),(48,1062978719642370191),(49,67),(50,136904298979442),(51,190223229730842),(55,9187586552974690951310),(56,188024206590022),(57,114860719424487788259008541),(58,8892389116448995672239),(59,16711950493),(60,12214255649),(61,129205167054990),(62,416),(65,1013431976445845649),(66,32439284269081),(67,1121492525221355665),(68,136905708413043),(69,15503515783),(70,136904164704416),(71,282270278373146871828672757766),(72,2028471242300489109506482273075206),(73,13577600841912312234087),(75,428),(76,2147663886),(77,85772310077578),(78,9335174020214291906743),(79,103366643761299),(81,9150666010240803037212),(82,16712130674),(83,2072763),(85,30226724455986042302103581),(86,13208413754460270542886),(87,1108019662846050418),(89,16617317561419301641822431885672923142),(90,75264708587053972040597526),(98,517946946456313882),(99,129208120270962),(100,1035949974046195912),(101,842271545871089778),(102,13577312604388663763017),(103,53332488618016),(104,15705333875),(105,8154420248466060157078),(107,1585320401054597152),(108,2039968),(110,1585320401323098144),(111,2039841),(113,1711502556964552764),(119,102814874558598),(120,10470252679),(121,139104933027954),(122,15101231313),(123,1693419987324829752),(124,15101296793),(125,4464621029226359218201),(127,1711436585126035516),(128,8264929563477825224847),(129,15772115086),(132,4612203994514123972650),(134,1117028512710443123),(135,20605488388512722794080815482061471776),(136,1117015862554853409),(148,1171591),(149,128104917229738),(150,1058448728716075162),(151,29319845686869884164816910),(152,6936818041062712983666),(154,123709957578905),(155,123155772473377),(156,123707273224246),(159,1121515066820452466),(161,15436898419),(165,4612172457770182328380),(166,199018853261347),(167,53332488683552),(170,14899667058),(171,161635054706694),(175,32989308600346),(176,9298240006267967332527),(177,30790016974870),(178,15503966322),(179,3579064711049474424854),(180,9187491980680044454033),(185,129208119943343),(187,100065759846432),(188,5906153527),(189,413),(191,66528238829624),(192,432),(193,420),(194,424),(196,4612231017209721708569),(197,2147696662),(198,6174687258),(199,8892389111499985469578),(200,1515690),(201,9298239956231530414112),(203,53332220182560),(204,1013431972687749273),(205,3579064712150798041117),(207,517972787932479526),(212,96218677297298),(216,1450129),(222,1745010702),(224,9298276041112300175474),(225,3579082725447983906838),(227,517972787932512298),(229,1085481871218172046),(230,11289668611578937106450),(231,53332219764758),(232,517249969260297448407461202620828797698114),(233,53331481591834),(234,4243188036700492529686),(235,794649),(236,132506252083360),(237,76171182108771461058199608),(238,3959685134),(240,3959685142),(241,7718273050),(243,1013431975909359769),(245,517946396431958042),(246,2147721230),(247,5906153494),(248,68725986779168),(253,3579064711049474424846),(254,1139547611432943730),(255,15052993577442018426946),(257,15636627478),(260,67706708906955555543457818),(261,12987070844371908952093),(262,235859404849174),(263,12987016787981905428497),(264,544999332492271641),(266,32039338462675541940101126),(274,68725986951200),(276,24831221861),(277,122059078901775),(278,5503500310),(281,66526963695648),(287,170436717895730),(288,123707273256983),(289,1013431976445870237),(291,1117019166324736115),(292,7718240278),(295,594266229594006014790428229686),(299,1585329197751664657),(301,132502963740817),(303,1121532109519282346),(306,101166882226237),(308,1253409),(310,1108000964906729523),(311,15101296785),(312,837769589873180686),(313,123155772481569),(314,123157920022561),(315,544997684231807032),(316,12619041183124620509256),(317,1187975),(319,837753100084658209),(321,1396182408629633049),(322,1117015865373171770),(331,16712081631),(333,12550668445),(336,75264709168096400438132888),(342,1013431426153185422),(344,1062978719575572619),(345,1053964372085424266),(348,1135039063265132731),(349,1085489569544609990),(353,1288131758478589974),(355,1974449),(358,126456051843095),(360,103365905481881),(364,132506655146159),(378,8633913992243559088167),(379,563003285641101341),(385,1666395641519497271),(392,157233854021661),(395,12483526683),(405,1042415336883305605417190965270),(419,15637807274),(422,128108541304966),(428,15772115115),(434,12617900192),(439,8523413698176957669542),(449,1666400589724934194),(455,11812593799),(462,1310873),(475,203417369329699),(480,1121520017105748125),(500,16980582641),(509,842269349062525062),(530,1540280),(533,130305752514731),(535,138548934877277),(537,270248416054083606),(539,1008908581582118970),(541,1392782),(542,188024206442518),(546,1139543212648366256),(552,1666395091227172914),(554,1558308694733742091),(562,132507057856682),(567,8634112154473641828406),(579,1058470170803527855),(598,138553498763357),(599,157233854021658),(600,9298172445125053251740),(603,1892519),(604,1053944579198673062),(607,101716570980494),(610,96768768434215),(621,138555110105305),(624,1359887),(639,1286297),(659,9335137998013403193519),(669,14351864145614343323654),(670,13356005721448724906026),(672,14942159955973048975366),(673,15089733908562725388294),(675,3449143),(677,3514655),(678,3547451),(686,3121439),(690,8301854576272678551606),(693,136904768684215),(694,3187015),(697,1085496715363344544),(699,11812323463),(700,3186995),(705,3547447),(711,1908878),(714,1058472371370492104),(720,15052993570294320398402),(721,1116994972370542650),(723,136354475475033),(724,136901748301977),(725,11745304609),(727,123157047541793),(728,12550791307),(729,1053925882802741337),(735,3514715),(737,15637799054),(739,1135044011470176432),(741,12617752729),(743,102816283861146),(745,9076843042536300937305),(746,1139543212648169648),(750,123159866613912),(752,14020088512500852293692),(754,3481963),(762,188022394601527),(766,3416435),(767,3449203),(774,123709823844512),(776,1080951881767714832),(777,30226207992195121533763590),(778,414376249654509590),(779,129205234262192),(780,1058449279075877039),(781,8892393589807892365464),(783,157239759601690),(785,123155504037921),(787,1135035756072149085),(788,16174940320),(790,1932144306169315342),(794,16711647407),(797,85772108693537),(801,9298240005718076661856),(809,16711540896),(810,1035951069798907937),(813,11745362073),(815,11745337497),(816,1532043),(823,132506722246832),(838,129205167079578),(845,15503581354),(848,15100936345),(850,11437499272096421175318),(853,16174776504),(890,136351656640535),(906,28723617905),(915,123157785346075),(917,132506654728362),(919,396355252263272470),(920,12215058455),(924,16711999710),(931,102266795671575),(933,3547423),(937,157234122645536),(942,16711999704),(943,1288082823433101326),(945,103914385932346),(949,16711418001),(951,3383643),(954,11812520071),(955,1187983),(958,16980385945),(962,3449175),(967,252231819058216986),(968,1117015865104736310),(970,3416445),(971,14315123807345938333762),(973,157233854021646),(975,1058448728581857446),(977,132503769120943),(983,3416411),(988,12987070839973862440977),(991,123155772080155),(993,11745411214),(998,123709554950289),(1001,1053964371884097674),(1002,1135039612953886896),(1003,1135039612953501872),(1010,1135009373028221084),(1011,1135039609732268188),(1019,16712130787),(1021,11745443982),(1024,103365838348433),(1027,1558298802887548957),(1030,235851150409750),(1032,3449191),(1039,136905708437720),(1040,132506252296390),(1042,1540256),(1047,12550643865),(1050,1253521),(1054,11812520078),(1056,15503966391),(1060,9297978721614015414304),(1063,13356005721448725102666),(1070,1288061931168702486),(1073,1558314197057093658),(1074,157231907807249),(1075,157239759790112),(1078,190223901155357),(1082,136905574047960),(1086,837753100084912186),(1089,139100570230937),(1092,131951865233435),(1093,3514711),(1094,252561531298705554139634548742),(1095,9335151511563212128460),(1102,102266795638811),(1106,190222692925451),(1109,139104396075216),(1110,203417436708962),(1112,85771571437601),(1117,132506721845329),(1122,136351925075995),(1123,1134990677303369817),(1125,12349317265),(1127,1080949682677350433),(1128,702645111263797276),(1134,1053970418393022639),(1135,177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b12035c0490f85 0x1843fd40818326 0x11f4040843302fa 0x5bc09f85d30bba) (w 0x94c465873100d6 0xa5c10c80df0a56 0x540138635047a 0x5600c802b00ca)) (q (w 0x5403d824b0201 0xac01386530c6a 0x234406e401580ca 0x62c2e280e10f7e) (w 0x232c39884ad02f6 0x19400c821901be 0x92c0a240618056 0x18401386530c6a))) (q (q (w 0x64a030c02b00ca 0x2c0d788dd0ba6 0x9c14b82190a56 0x6e446587e480d7) (w 0xac06f806100d6 0x18600a821900ca 0x3cc2ee82a1111d 0xa5c00a806103fa)) (q (w 0x194015852b0432 0xae42486b2802b 0x18624382e100f5 0xd407380111119) (w 0x2640c5822d06d2 0x19603183230492 0x21a035c36d01ad 0x17c2b54081827a)))) (q (q (q (w 0x16c03d405f8426 0x157407f407b8f36 0x3b406585ce810f 0x1bda06bc007000a) (w 0x109c13e84110086 0xa0c07b805302a2 0x20c3848361040e 0x160c445864902d2)) (q (w 0x60404b81230c1e 0x35c366808502f6 0x10c0cc86648087 0x10c0aa86ba8087) (w 0x922021c3cf0276 0x1aec1b080538186 0x1c22042c0430032 0xf1c38581890782))) (q (q (w 0x13fc33280190d76 0x15a06bc0430646 0xbfc07a80db0152 0xf3c3a583ef10ca) (w 0x18341b0804d0b6e 0x10c003864901ae 0x1aec27f80c30cca 0x2143e640078032)) (q (w 0x62a003c13b000e 0x1842021c0071112 0x10c08d88cf023e 0x1e06180070cfe) (w 0x150a021c0630a81 0x18c3cb405780c6 0x2a603185a0810b 0x74206bc0630a75))))) (q (q (q (q (w 0x18c04740dd80c6 0x3d6031810e811f 0x2aa07bc06303fd 0x18c00040ab80c6) (w 0x14603180508003 0x9a031c0630165 0x4c401340b387f6 0x5fc136816281ff)) (q (w 0x41600c82408203 0x18fa055c1210155 0x41e35d86b3041e 0xc0423982b1031d) (w 0x43e0c380268217 0x58c04b849f1019 0x45e10380b90422 0x4414682bd0121))) (q (q (w 0x12bc035814f006a 0x5ec2e281250ebe 0x222c05c835b0a96 0xaec064406b812e) (w 0x9c1e885ae8123 0x2a415580568193 0x74c1cf800d064e 0x3840f6818b031a)) (q (w 0x272054c0970b7e 0x6c08a405f80be 0x4c60928668813b 0x1a1209ec24b0c31) (w 0x2c01340a38146 0x1e0038008827f 0x51641a81250cc5 0x49e0a281270c8d)))) (q (q (q (w 0x19f202cc04300b1 0x1ae406181cf105e 0x78436541458032 0x1e5438a80dc82ab) (w 0x3842af854b0386 0x16a4260867d0622 0x1c0c10d80a50a0a 0xd841b1836b06d2)) (q (w 0x29c0a287050c4e 0x1ae406181270dda 0x30c09381550032 0x19f2052c0190d72) (w 0xdac07087030b52 0x29c31381d5007e 0x6435c80c3024e 0x19f206ec0a50646))) (q (q (w 0x189c1d582011106 0x72407586150f1e 0x29419180dd0d96 0x6435c80c3024e) (w 0x3761b5814e814b 0x7d2093c0a50b65 0x2642c1805b05ea 0x1ac0f741458302)) (q (w 0x2e409386ed0d22 0x6435c80a50cc6 0x296073818a80d7 0x3e0078011033d) (w 0xc0c302874b0ea5 0x46c3b580c8824f 0x32632e85a7024e 0x197406480a710f9)))))) (q (q (q (q (q (w 0xd842d3805f0cae 0x174c0b584be80bf 0x264101802700b6 0x17c07940c98a56) (w 0x197446385a70982 0xd8429585a7103e 0x8f4071881e80bf 0x2d443e81bf046e)) (q (w 0x6432b873101d6 0x78c0bd80db0c42 0xea42d383610a56 0x54191805f0cba) (w 0x2dc064405f8b4e 0xd84046405f80be 0xf3c02f811b0b4e 0x25c445804d00bf))) (q (q (w 0x1ba205ac0b7011b 0x1ec01340b78262 0x31e063806080f7 0x14ac04b820d0201) (w 0x1acc10380b90193 0x2d402f81d70dd2 0x23205ac3cf0032 0x5a046c0190e62)) (q (w 0x23c1cb829b0276 0x4410285f50ca2 0x196444580e101d2 0x62c04c81790192) (w 0x19a402f81e1012e 0x1cc404680b50cae 0xf3c31140178032 0x32410082630372)))) (q (q (q (w 0x23432b866900be 0x1cc400b811b016a 0x15b402840178032 0x222c038828d04f2) (w 0x17e04b814f032e 0x5e00b808d0029 0x15c2035c06b0dc5 0x452021c1570086)) (q (w 0x152c0e98067042a 0x1d2038c0970b7e 0xcac2b040758366 0x30c0e483230ea6) (w 0xfcc01e408d8f22 0x1e4404681c90646 0x15841f9832a811b 0x30c1918753007a))) (q (q (w 0x30402b403d8392 0x1940e980f7017a 0xb34032405f80be 0xaa4042408f8d1e) (w 0x3c05280d7038e 0x1e6c19188a502fa 0x7438186950186 0x25c2df854b0f22)) (q (w 0x3e03e85fd0452 0x14ac3cd805b00dd 0x1be04b854b002e 0x22b205ac36110e9) (w 0x1bc23780b50982 0x1f42fe8027001e 0x21b4338400f86c2 0x4e4338406f8272))))) (q (q (q (q (w 0xfe21b803e816b 0x227402f845503b9 0x25c2df86b30d5e 0xc8c03e85fd076e) (w 0x12bc032872680bf 0x8a41db805f0186 0x25c03e854b0bfa 0x1714083405f8646)) (q (w 0x201c046876f0102 0xc8c00b83ab0336 0x19c2032c0190d66 0x5c35780650cbe) (w 0xc5c01f40658032 0x194061803d0cbe 0x110c0b98323002e 0x16ac00b403d80ea))) (q (q (w 0x196a01ec03d007f 0x5c01e80658282 0x5740d7836e807b 0x5a01ec03d01a2) (w 0xf4013406580ca 0x30c10486b2807b 0x197c18b80190316 0x9a03ac017004e)) (q (w 0x374027403f807e 0x18400587d50b86 0x197c0db84ad0112 0x9c05381430a56) (w 0xd8c0074061802e 0x33c0a780250522 0x5ec2e2800b011e 0x9c0a180a702c2)))) (q (q (q (w 0xf401f807500c2 0x20bc256400f8032 0xfc03a80a7001e 0x3e0138065002e) (w 0x1acc35780ab0ce1 0x30c01ec6b50d12 0x3d2030c3170316 0x1afa032c36b03e2)) (q (w 0x1d635b86b501ea 0x9c32f801900c1 0x1a0a030c03f002e 0x1e441b5874b0622) (w 0x6400a814f0302 0x29c256803f001e 0x3c063403f80c2 0x226417801680fb))) (q (q (w 0x22403e803f0015 0x35201fc02700c2 0x2540b680af09b6 0x4b43cf809b0142) (w 0x2406581c107fe 0x5410b81af071e 0x3c295803f0b62 0x9c0308089014e)) (q (w 0x5041ce400f802e 0x2104007c00f002e 0x5e0078164802b 0x7ea01fc00f0a59) (w 0xdac124406180b6 0xe8c18b81e280fb 0x23600787388113 0x10a04ac00f0065))))))) (q (q (q (q (q (q (w 0x72407281f5028e 0xd8400881170cb2 0x4ec09a8243087a 0x60c2a380971116) (w 0x3c4628317006a 0x62c03e87268087 0x2640c588c50086 0x65a021c0c3081a)) (q (w 0x1f600780990456 0x10e00787390085 0x17c03781410ac9 0x1cc400c80970b7e) (w 0x17e0218019081a 0x1e440f7827d00f9 0x217433881390d66 0x25c2a586af00be))) (q (q (w 0x4c3ae80190086 0x3c0b280190086 0x10e14282488027 0x804017c11b005d) (w 0x1a92037c16300bf 0x60c2a3804300be 0x4c00c80790186 0x8640174043804e)) (q (w 0x9c009804300bf 0x9bc18682ac8087 0x4d4339406980d2 0x1904091811f0cb2) (w 0x30c037407d801e 0x6403c81c9004e 0x196c32c406f8026 0x22204dc11b0246)))) (q (q (q (w 0x9241b083ed0106 0x9c037809b0c82 0x1e4061811b0086 0x4e00780130032) (w 0xb42021c26904fd 0xa6014807f01fa 0x4e007801302c9 0x1b02037c20104c9)) (q (w 0x64013800b03e2 0x195c099836480ff 0x18fc12b805d00c6 0x3403f82511002) (w 0x9c40f081d30b8a 0x9c005817b007a 0x227435d86890d6a 0x19ea01ec03b0032))) (q (q (w 0x2da02ec6550cbe 0x80413b805f0b56 0x85c332405f805e 0x174092805f005e) (w 0x9c01e800b0242 0x44056400b8026 0x204405f81530132 0x65402c40118306)) (q (w 0x7ac05d8149006e 0x1aca017c00d018a 0x2f40384037808e 0x3401786890d66) (w 0x25c0c5854b022a 0x3ac00584430032 0x1aec03286be8017 0x6401d86b70d6a))))) (q (q (q (q (w 0x3c00580330026 0x2c06186b28017 0x2e07580190316 0x5440af806f03e5) (w 0x151c0d281a702fa 0x16c08d81af0306 0x6403c80c3037a 0x2c017c0eb004e)) (q (w 0x51426281f48017 0x6dc0c185470186 0x227201ec00b0392 0xd540cb40598032) (w 0x72c0a882ef033e 0x62c08a805b034e 0x1adc04b854b00b2 0x1ac0098019007a))) (q (q (w 0x69201ec00b036e 0x6dc04c805b0006 0x3c00580c30026 0x237445d82328007) (w 0x640db80330d7e 0x2c01e8003001e 0x10ac0954003804e 0xf624c849b0122)) (q (w 0x1f9a02cc03b00b1 0x91a02ec2170cbe 0x17e007801907d2 0x62c00c805d0e61) (w 0x164009800b00be 0x19c417b86c080bb 0x17e00c87310cbe 0x175417780610b85)))) (q (q (q (w 0x17e0db805f088a 0x59c13e82ef0079 0xcc3c8805f0e5e 0x6dc01d805900ba) (w 0x2c00180130032 0x1c9c001c027001e 0xc00c80368067 0x96c2d740038066)) (q (w 0xc0058027036e 0x2e00c87468007 0x184c0c640338006 0x218c1d480cd0552) (w 0x16fc0bd85f108c6 0x5443e14037812e 0x44368403b80b6 0x1ee432080010102))) (q (q (w 0x1b2434588830da6 0x7cc10085c50d8a 0x152c16180a50076 0x2640c58035012e) (w 0x60c2a386cd02f6 0x6400186af0026 0x75c32c40118066 0x9c00186c50022)) (q (w 0x4600186c50086 0xb0c17782250ec5 0x25c2a586c50396 0x5440f982010f46) (w 0x26402d81b7034e 0xc35781830a8e 0x9c00880330032 0xe00186c50086)))))) (q (q (q (q (q (w 0x1b442d180fb0cb1 0x2c1618077026a 0x152c35786c90006 0x3c0098019012e) (w 0x34c2ca40118d9a 0x85c3be80f90962 0x30c39881390282 0x4c00180190162)) (q (w 0x4600881e1001e 0xc5c185813b0c51 0xd3441040338006 0x186c095806d0856) (w 0x6dc0ec866f0396 0x9c001830b0026 0x440198046806b 0xcc09c80348067))) (q (q (w 0x64185810b03ce 0x4600780110006 0x1f4019c069004d 0xbc008811b0006) (w 0x68409540118022 0x6dc25c866f0396 0x9c001830b0022 0x196407d86d0805f)) (q (w 0x1fea01ac6c90d9a 0x16c013800f0096 0x9f401a80eb037a 0x90c061836102f2) (w 0x4e409d8077026a 0x4400980030032 0x15943984035801e 0x11c35c867100e6)))) (q (q (q (w 0x16fc2a686210016 0x25c0c0817b0316 0xc5c00180190022 0x4140c5400b806a) (w 0xd40058003062e 0x16c02280268007 0xc03c80c3037a 0x4c00c8035062e)) (q (w 0x18ea001c00f0022 0xbc001400b873a 0x4600782b28007 0x12a009c00f0fa5) (w 0x56c013400f801e 0xd62b98026805f 0x9a01dc527004d 0x6a4013403d8e56))) (q (q (w 0x11616c80268087 0x9a025c04f004d 0x104013401d803a 0xb601680268083) (w 0x9a027c69b004d 0x11840a54027827a 0x16622f845b054e 0x4600980110511)) (q (w 0xa02ec21f0005 0x43401f405f814e 0x1bec084871080c3 0xd6400140638e12) (w 0x1a6065800280cb 0xa036c24b0005 0x8d4001406f81da 0x1ce11b800280e3))))) (q (q (q (q (w 0x73203bc23b0005 0x43c001405d80ba 0x1fe117800280fb 0xa040c2310005) (w 0x27c001405580aa 0x22607780028107 0xa048c68d0005 0xd400140998b9e)) (q (w 0x26e30b8002806b 0xa01dc03b0005 0x97c001409f8206 0x29633080028143) (w 0xa053c2b90005 0x74001404b8096 0x2ae0598002803b 0xa056c29b0005))) (q (q (w 0xb400140af81fe 0x1ee03d8002805b 0x1aea001c0270005 0x82c3384027895e) (w 0x1c42058c6bf0d82 0x22c2059c7030a7a 0x8400940b98eee 0x2fe09487750043)) (q (w 0x8040ed82170b4d 0x1ac212817d00c6 0x1b02031c143014e 0x2062c6b70212) (w 0xbc02140bb8176 0x2c2004c0550012 0x2bc036801110ce 0x19405288df017e)))) (q (q (q (w 0x6043a58061005f 0x15602f817b0b8a 0x2bc008806d0171 0x15403288df017e) (w 0x19409f80a500c2 0x15603080a50012 0x18a057c2731161 0x18e02a808100be)) (q (w 0x62c1b580c300e9 0x62c01386f500eb 0x6043a580db0a16 0xb32058c06300aa) (w 0x112c1558405006e 0x34231814d089a 0x5f408a818b00ea 0x6142f281810e96))) (q (q (w 0x1ac031805501b6 0x3405d403780ca 0x4540c582ab0f72 0x1a5435f80b30e22) (w 0x17140be806b006e 0x2c40c285e502f6 0x1940c0874b004e 0x3a006c05501b6)) (q (w 0x5e408c827d00b6 0x1d2c1b580650186 0x6c4014400f8302 0x44405b80410022) (w 0x19406d800f0096 0x15400680790236 0x16c04e400d814a 0x15400680db0876)))))))) (q (q (q (q (q (q (w 0x9e30f843a801f 0x1a402181290041 0x9a010c0710106 0x14c03c40278e96) (w 0x4da014c01d06d6 0x27c09487770112 0x8403680ae806f 0x340078029006e)) (q (w 0x2fa006c055014a 0x27c32180110126 0x5ec0de85f100b6 0x36c05280c300be) (w 0x1ba437286b300aa 0x19a006c00d0dc2 0x8b2007c0970b7e 0x16c009827d0646))) (q (q (w 0x6043a580c30f36 0x74c07b82568027 0x1a2435d800100ae 0x45401c80bd0182) (w 0x1d2c0078113095e 0x8a40bd85c50302 0x212000c1830bfe 0x79402e82a90af2)) (q (w 0x213c250836906c6 0x11bc360802b08a2 0x4c07386bb0d72 0x8a4000808f0646) (w 0x17fc0c285e5014a 0x17c0a180a70306 0x27a000c00d012a 0x37c000400f80b6)))) (q (q (q (w 0x50c0534001801a 0x34009c09500be 0x22aa000c001027e 0x19401d843b05aa) (w 0x27c16a849a801b 0x116c22f8465058e 0xa603281430043 0x10bc17780c3025d)) (q (w 0xd1c001849b00b6 0x3403282c7013e 0xa4052800901b6 0x1742015c00100ca) (w 0x1b041d48025004e 0xa400480db0056 0x74000800d014a 0x8f4050401d80ca))) (q (q (w 0x1bf414080d6804b 0x3a41b483a900a2 0xedc1af839b01ce 0x8a41918067009a) (w 0x15843d785fd0f0a 0xa9c061807b0abe 0x9e03287f708be 0xc8c1d4802500b1)) (q (w 0x1943fb80950d82 0x7401f8095004e 0x45200ec001001a 0x8f42568461010e) (w 0xd1c001849700b6 0x194163809f0136 0x294014800901b6 0x7400686eb00ca))))) (q (q (q (q (w 0x46c01a40038002 0x1a12001c0010006 0xdd434b86f30152 0x10bc0a785e106f2) (w 0x163c11e806d0096 0x1ac3eb87d50d56 0x360bd8621058e 0x200ec3470fa9)) (q (w 0x36001805f001a 0x743558081005d 0x3400082c70fae 0x5ec2e281810e96) (w 0x171a006c00300be 0x17c006801d858e 0xc09f80010006 0x3408d802c801b))) (q (q (w 0x600c80030002 0x25a001c8df0aed 0x237c0c8801f0c5a 0x42006c43b00b6) (w 0x1f403280bf02ee 0x7e00088df0d42 0x4543cd80e10169 0x9602d80970a96)) (q (w 0x18400f80a50011 0x1ae406286ba8013 0x1ae412786c0803f 0x3c08a40278d7e) (w 0x3e00d800901b6 0x16c09c80f10021 0x29406d8115095e 0x2404b854b0002)))) (q (q (q (w 0xcc0054009801e 0x4004811b015a 0x3e13d80aa8013 0x2403280210025) (w 0x42433e40118286 0x222407086850cf6 0x7400f80c30316 0x5f406c805f0276)) (q (w 0x4400680090002 0x37c00480950002 0x1382000c0190012 0x17c013879b096e) (w 0x2442a58073047a 0x172c13a4009812e 0x4fc09080a300da 0x24006c09100be))) (q (q (w 0x9441e40098002 0x2400084b711be 0x46c04c800a8013 0x4a42c784208017) (w 0x122008c08b050e 0x3c00180c30016 0x1cc11e805f004e 0x19a2001c0910156)) (q (w 0x474331866b0046 0x2c05181b10d42 0x1cc048823d00da 0x2403c800d000e) (w 0xc002807d00be 0xe03b8001002e 0x6fc46f823f04b9 0x6042c1800300fe)))))) (q (q (q (w 0x1afc1c186c0800b 0x6fc0c180050bfe 0x400b805f0006 0x1608d88248007) (w 0xc003c04f0001 0x2602280008007 0x2e03280d10006 0x2c000803d0005)) (q (w 0x78a001c001002e 0x28c02386c10766 0x44055806f0062 0xc04080db0002) (w 0x204002806501a2 0x34400440038006 0x400b800300ca 0x2340008015000e))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h95 h96 h97 h103 h107 h109 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1394,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3839⟩,⟨Z402,(R u43 Z1766 43),Z2871,Z3958⟩,⟨Z716,(R u103 Z2040 103),(R Z3118 u128 128),Z4159⟩,⟨Z1043,Z2261,Z3578,Z1043⟩⟩,⟨⟨(R u65 Z130 65),Z1453,(R Z2643 u119 119),Z3873⟩,⟨(R u65 Z450 65),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),(R Z4026 u23 23)⟩,⟨(R u15 Z781 15),(R u43 Z2067 43),(R (R Z3224 u125 125) u128 128),(R u15 Z781 15)⟩,⟨Z1167,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3641,Z1167⟩⟩,⟨⟨(R u65 Z227 65),Z1509,(R u84 Z2693 84),Z3902⟩,⟨(R u43 (R u15 Z530 15) 43),(R u34 Z1922 34),Z2965,Z4049⟩,⟨(R u96 Z822 96),(R u98 Z2151 98),Z3325,(R u96 Z822 96)⟩,⟨Z1236,Z2368,Z3741,Z1236⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2753,Z3934⟩,⟨(R u45 (R u15 Z622 15) 45),(R u103 Z1999 103),(R u127 Z3051 127),Z4135⟩,⟨(R u84 Z952 84),Z2223,Z3463,(R u84 Z952 84)⟩,⟨(R u18 Z1290 18),Z2468,Z3799,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1415 u20 20) u32 32),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨(R u1 Z417 1),(R (R Z1796 u97 97) u107 107),(R Z2881 u55 55),Z3983⟩,⟨Z721,(R u103 Z2044 103),(R Z3123 u128 128),Z4163⟩,⟨Z1064,Z2267,Z3593,Z1064⟩⟩,⟨⟨Z172,(R (R Z1470 u31 31) u61 61),Z2652,Z3878⟩,⟨Z492,(R u45 Z1860 45),Z2940,(R Z4031 u23 23)⟩,⟨Z788,Z2100,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z788⟩,⟨(R (R Z1181 u95 95) u119 119),(R u45 Z2332 45),Z3670,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1521 u32 32),(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨Z546,(R u98 Z1938 98),Z2989,Z4059⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2160 98),Z3335,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1248,Z2374,Z3760,Z1248⟩⟩,⟨⟨(R u103 Z336 103),(R u34 (R u1 Z1666 1) 34),Z2767,Z3938⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R u103 Z2008 103) u119 119),(R Z3068 u107 107),Z4139⟩,⟨(R u84 (R u82 Z997 82) 84),(R u43 Z2228 43),Z3488,(R u84 (R u82 Z997 82) 84)⟩,⟨(R u18 Z1303 18),Z2479,Z3813,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u84 Z1428 84),Z2604,Z3859⟩,⟨(R u1 Z424 1),(R u34 Z1810 34),Z2897,Z4007⟩,⟨(R (R u15 Z746 15) u47 47),Z2051,(R Z3199 u61 61),Z4167⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z2273 u107 107),Z3604,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨Z194,Z1481,(R Z2673 u20 20),Z3883⟩,⟨Z512,(R u103 Z1894 103),Z2952,Z4036⟩,⟨Z814,(R u34 Z2119 34),(R u63 Z3266 63),Z814⟩,⟨(R u84 Z1214 84),(R u45 Z2338 45),Z3719,(R u84 Z1214 84)⟩⟩,⟨⟨Z261,(R u96 Z1542 96),Z2732,Z3918⟩,⟨Z612,(R u98 Z1950 98),Z2994,Z4063⟩,⟨Z917,(R u43 Z2172 43),Z3343,Z917⟩,⟨Z1273,Z2435,Z3764,Z1273⟩⟩,⟨⟨Z374,(R u34 Z1723 34),Z2781,Z3944⟩,⟨(R (R Z666 u79 79) u109 109),Z2025,Z3090,Z4149⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u43 Z2232 43),Z3505,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2486 u128 128),Z3826,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 (R u84 Z1438 84) 96),(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨(R u65 Z441 65),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),(R Z4017 u23 23)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2057,Z3220,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R u45 Z2294 45),Z3633,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1497 u95 95) u125 125),(R u84 Z2682 84),Z3895⟩,⟨(R u43 Z522 43),(R u34 Z1910 34),(R Z2960 u125 125),Z4045⟩,⟨Z818,(R u34 Z2131 34),(R u63 Z3272 63),Z818⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2343,Z3733,(R u96 (R u84 Z1225 84) 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u96 Z1649 96),(R (R Z2747 u119 119) u125 125),Z3924⟩,⟨Z617,(R u103 Z1991 103),(R (R Z3016 u90 90) u114 114),Z4097⟩,⟨(R u84 Z948 84),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3397,(R u84 Z948 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2457 u47 47),Z3784,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z392,(R u98 Z1739 98),(R (R Z2802 u86 86) u114 114),Z3953⟩,⟨Z695,Z2029,(R Z3096 u59 59),Z4155⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2240,Z3553,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R Z1389 u95 95),Z2512,Z3831,(R Z1389 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1397,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3840⟩,⟨Z404,(R Z1769 u39 39),Z2876,Z3959⟩,⟨Z717,(R u103 Z2041 103),(R Z3119 u128 128),Z4160⟩,⟨(R Z1044 u23 23),Z2262,Z3579,(R Z1044 u23 23)⟩⟩,⟨⟨Z139,Z1464,(R Z2645 u119 119),Z3874⟩,⟨(R u65 Z452 65),(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),(R Z4028 u23 23)⟩,⟨(R u15 Z782 15),(R u45 (R u43 Z2076 43) 45),(R (R Z3225 u125 125) u128 128),(R u15 Z782 15)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2329,Z3642,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1510,Z2700,Z3909⟩,⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1932 98),Z2966,Z4051⟩,⟨(R u96 Z823 96),(R u98 Z2154 98),Z3327,(R u96 Z823 96)⟩,⟨Z1239,Z2369,Z3756,Z1239⟩⟩,⟨⟨(R u103 Z330 103),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2755,Z3935⟩,⟨(R u45 Z628 45),(R u103 Z2002 103),(R u127 Z3055 127),Z4136⟩,⟨Z960,(R u43 Z2224 43),Z3464,Z960⟩,⟨(R u18 Z1293 18),Z2472,Z3803,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u84 Z1425 84) 96),(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨(R u1 Z420 1),Z1799,(R Z2882 u55 55),Z3985⟩,⟨Z722,(R u103 Z2045 103),Z3177,Z4164⟩,⟨Z1065,Z2268,Z3594,Z1065⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1471 u31 31) u61 61),Z2653,Z3880⟩,⟨Z498,(R u45 Z1872 45),Z2941,(R Z4032 u23 23)⟩,⟨Z790,(R (R (R Z2111 u97 97) u107 107) u109 109),(R u127 Z3258 127),Z790⟩,⟨Z1182,(R u45 Z2333 45),Z3690,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1529 96),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1942 98),Z2990,Z4060⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2161 98),Z3337,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1251,Z2375,Z3761,Z1251⟩⟩,⟨⟨(R u103 Z342 103),(R u34 (R u1 Z1668 1) 34),Z2768,Z3939⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R u103 Z2009 103) u119 119),Z3071,Z4140⟩,⟨(R u84 (R u82 Z998 82) 84),(R u43 Z2229 43),Z3489,(R u84 (R u82 Z998 82) 84)⟩,⟨(R u18 Z1306 18),(R Z2482 u128 128),Z3816,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u84 Z1429 84),Z2610,Z3860⟩,⟨(R u65 Z434 65),(R u34 Z1811 34),Z2898,Z4011⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2052,(R Z3200 u61 61),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2274 u107 107),Z3613,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z200 1),Z1490,Z2678,Z3884⟩,⟨(R u15 Z513 15),(R (R Z1903 u97 97) u109 109),Z2953,Z4041⟩,⟨(R u96 Z815 96),(R u34 Z2122 34),(R u63 Z3267 63),(R u96 Z815 96)⟩,⟨(R u84 Z1215 84),(R u45 Z2339 45),Z3721,(R u84 Z1215 84)⟩⟩,⟨⟨Z262,(R (R Z1551 u86 86) u90 90),Z2733,Z3920⟩,⟨Z614,(R u103 Z1986 103),Z2997,Z4064⟩,⟨Z937,(R u43 Z2174 43),Z3359,Z937⟩,⟨Z1274,Z2446,Z3765,Z1274⟩⟩,⟨⟨Z377,(R u34 (R Z1729 u2 2) 34),Z2782,Z3945⟩,⟨(R (R Z667 u79 79) u109 109),Z2026,(R Z3092 u59 59),Z4151⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u43 Z2233 43),Z3506,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2488,Z3828,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1439 96),(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨(R u65 Z443 65),(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),(R Z4018 u23 23)⟩,⟨Z777,Z2063,Z3221,Z777⟩,⟨(R u18 Z1089 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3635,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1499 u95 95) u125 125),Z2690,Z3896⟩,⟨(R u15 Z524 15),(R u34 Z1911 34),(R Z2961 u125 125),Z4046⟩,⟨(R u96 Z819 96),(R u34 Z2134 34),Z3317,(R u96 Z819 96)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2344,Z3735,(R u96 (R u84 Z1226 84) 96)⟩⟩,⟨⟨Z300,(R u96 (R Z1653 u95 95) 96),(R (R Z2748 u119 119) u125 125),Z3926⟩,⟨Z618,(R u103 Z1993 103),(R (R Z3017 u90 90) u114 114),Z4099⟩,⟨(R u84 Z949 84),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3452,(R u84 Z949 84)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z2458 u47 47),Z3787,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z395,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2804 u86 86) u114 114),Z3955⟩,⟨Z701,Z2031,Z3100,Z4156⟩,⟨(R u84 Z1021 84),Z2241,Z3560,(R u84 Z1021 84)⟩,⟨(R Z1390 u95 95),Z2513,Z3833,(R Z1390 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1398,(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨Z405,(R u103 Z1778 103),Z2877,Z3960⟩,⟨Z719,(R u103 Z2042 103),(R Z3120 u128 128),Z4161⟩,⟨(R Z1046 u23 23),Z2265,Z3582,(R Z1046 u23 23)⟩⟩,⟨⟨Z146,(R Z1468 u31 31),(R Z2646 u119 119),Z3875⟩,⟨Z455,Z1850,(R (R Z2935 u59 59) u61 61),(R Z4029 u23 23)⟩,⟨(R u15 Z784 15),(R u45 (R u43 Z2077 43) 45),(R (R Z3226 u125 125) u128 128),(R u15 Z784 15)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u45 Z2330 45),Z3651,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1519,Z2706,Z3912⟩,⟨(R u43 Z532 43),(R u98 Z1936 98),Z2969,Z4056⟩,⟨(R Z825 u79 79),(R u98 Z2157 98),Z3328,(R Z825 u79 79)⟩,⟨Z1242,Z2370,Z3758,Z1242⟩⟩,⟨⟨Z332,(R (R u96 Z1658 96) u128 128),Z2757,Z3936⟩,⟨(R u15 Z630 15),(R (R u103 Z2005 103) u119 119),(R u127 Z3057 127),Z4137⟩,⟨Z961,(R u43 Z2226 43),Z3465,Z961⟩,⟨(R u18 Z1297 18),Z2474,Z3806,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1426 96),Z2594,Z3854⟩,⟨(R u1 Z421 1),(R u34 Z1800 34),(R Z2883 u55 55),Z3999⟩,⟨(R u15 Z725 15),(R u103 Z2046 103),Z3194,Z4165⟩,⟨Z1069,Z2269,Z3595,Z1069⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1473 u31 31) u61 61),Z2664,Z3881⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1875 u39 39),Z2946,(R Z4033 u23 23)⟩,⟨Z792,(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z792⟩,⟨Z1198,(R u45 Z2335 45),Z3716,Z1198⟩⟩,⟨⟨Z244,(R u96 Z1530 96),(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1943 98),Z2991,Z4061⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2163 98),Z3339,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1256,(R Z2380 u109 109),Z3762,Z1256⟩⟩,⟨⟨(R u103 Z345 103),(R u34 (R u1 Z1669 1) 34),Z2776,Z3941⟩,⟨Z650,(R (R u103 Z2010 103) u119 119),Z3084,Z4143⟩,⟨(R u84 (R u82 Z999 82) 84),(R u43 Z2230 43),Z3495,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1341,(R Z2484 u128 128),Z3817,Z1341⟩⟩⟩,⟨⟨⟨Z113,Z1430,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u65 Z437 65),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z4013⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2054,(R Z3201 u61 61),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R u45 Z2281 45),Z3620,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1495 u95 95) u125 125),(R u84 Z2680 84),Z3885⟩,⟨(R u15 Z518 15),Z1905,Z2958,Z4042⟩,⟨Z816,(R u34 Z2125 34),(R u63 Z3269 63),Z816⟩,⟨(R u96 Z1216 96),Z2341,Z3722,(R u96 Z1216 96)⟩⟩,⟨⟨Z275,(R u96 Z1644 96),Z2736,(R Z3922 u23 23)⟩,⟨Z615,(R u103 Z1988 103),Z3003,Z4085⟩,⟨(R (R Z938 u20 20) u23 23),(R u43 Z2179 43),Z3385,(R (R Z938 u20 20) u23 23)⟩,⟨Z1277,Z2453,Z3773,Z1277⟩⟩,⟨⟨Z383,(R u98 Z1735 98),Z2787,Z3947⟩,⟨(R (R Z668 u79 79) u109 109),Z2027,(R Z3093 u59 59),Z4153⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2235,Z3524,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2499,Z3829,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u84 Z1440 84),(R Z2641 u119 119),Z3866⟩,⟨(R u65 Z446 65),(R u98 Z1836 98),Z2912,(R Z4020 u23 23)⟩,⟨(R u15 Z778 15),Z2064,Z3222,(R u15 Z778 15)⟩,⟨(R u18 Z1094 18),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3637,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1500,(R u84 Z2691 84),(R Z3900 u23 23)⟩,⟨(R u43 (R u15 Z525 15) 43),(R u34 Z1916 34),(R Z2963 u125 125),Z4047⟩,⟨(R u96 Z820 96),(R u98 Z2145 98),Z3318,(R u96 Z820 96)⟩,⟨(R u96 Z1228 96),Z2345,Z3737,(R u96 Z1228 96)⟩⟩,⟨⟨(R u15 Z302 15),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2750 u119 119) u125 125),Z3931⟩,⟨(R u15 Z619 15),(R u103 Z1995 103),(R u127 Z3045 127),Z4101⟩,⟨(R u84 Z950 84),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3460,(R u84 Z950 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2459 u47 47),Z3789,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z398,Z1746,(R (R Z2805 u86 86) u114 114),Z3956⟩,⟨Z705,(R Z2034 u39 39),Z3105,Z4157⟩,⟨Z1023,Z2242,Z3574,Z1023⟩,⟨(R Z1392 u95 95),Z2525,Z3835,(R Z1392 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1404,(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨Z406,(R u103 Z1791 103),(R Z2880 u55 55),(R Z3981 u23 23)⟩,⟨Z720,(R u103 Z2043 103),(R Z3122 u128 128),Z4162⟩,⟨Z1063,Z2266,Z3591,Z1063⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R (R Z1469 u31 31) u61 61),Z2647,Z3876⟩,⟨Z486,Z1852,(R (R Z2938 u59 59) u61 61),(R Z4030 u23 23)⟩,⟨(R u15 Z786 15),(R u45 Z2083 45),(R (R Z3227 u125 125) u128 128),(R u15 Z786 15)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u45 Z2331 45),Z3661,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1520,Z2710,Z3913⟩,⟨Z541,(R u98 Z1937 98),Z2978,Z4057⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2158 98),Z3333,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1247,Z2371,Z3759,Z1247⟩⟩,⟨⟨(R u103 Z333 103),(R u34 (R u1 Z1663 1) 34),Z2761,Z3937⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R u103 Z2007 103) u119 119),(R u127 Z3062 127),Z4138⟩,⟨Z962,(R u43 Z2227 43),Z3467,Z962⟩,⟨(R u18 Z1299 18),Z2476,Z3809,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1427 96),Z2597,Z3858⟩,⟨(R u1 Z423 1),(R u34 Z1802 34),(R Z2884 u55 55),Z4005⟩,⟨(R u15 Z735 15),(R u103 Z2047 103),(R Z3198 u61 61),Z4166⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2271 u107 107),Z3596,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R Z189 u66 66),Z1478,(R Z2670 u20 20),Z3882⟩,⟨(R (R Z511 u66 66) u90 90),(R u103 Z1881 103),Z2947,Z4034⟩,⟨Z795,Z2117,(R u63 Z3265 63),Z795⟩,⟨(R u96 (R u84 Z1213 84) 96),(R u45 Z2336 45),Z3718,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨Z249,Z1536,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1948 98),Z2992,Z4062⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2166,Z3341,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1260,(R u127 (R u103 Z2416 103) 127),Z3763,Z1260⟩⟩,⟨⟨(R Z347 u79 79),(R u34 Z1719 34),Z2778,(R Z3943 u23 23)⟩,⟨Z652,Z2011,Z3089,Z4147⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u43 Z2231 43),Z3496,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2485 u128 128),Z3823,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 (R u84 Z1437 84) 96),(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨(R u65 Z440 65),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z4015⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2055,Z3203,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1082 18),(R u45 Z2283 45),Z3632,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1496 u95 95) u125 125),Z2681,Z3886⟩,⟨(R u43 (R u15 Z519 15) 43),(R u34 Z1906 34),(R Z2959 u125 125),Z4044⟩,⟨(R u96 Z817 96),(R u34 Z2128 34),(R u63 Z3270 63),(R u96 Z817 96)⟩,⟨(R u96 Z1217 96),Z2342,Z3724,(R u96 Z1217 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u96 Z1646 96),Z2745,Z3923⟩,⟨Z616,(R u103 Z1989 103),(R (R Z3015 u90 90) u114 114),Z4093⟩,⟨(R (R Z940 u20 20) u23 23),(R u43 Z2185 43),Z3395,(R (R Z940 u20 20) u23 23)⟩,⟨Z1280,(R Z2456 u47 47),Z3774,Z1280⟩⟩,⟨⟨Z388,(R u98 Z1736 98),Z2793,Z3952⟩,⟨Z674,Z2028,(R Z3094 u59 59),Z4154⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2236,Z3525,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R Z1388 u95 95),Z2511,Z3830,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1447,(R Z2642 u119 119),Z3868⟩,⟨(R u65 Z449 65),(R u98 Z1837 98),Z2922,(R Z4025 u23 23)⟩,⟨(R u15 Z779 15),(R u45 (R u43 Z2065 43) 45),Z3223,(R u15 Z779 15)⟩,⟨Z1158,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3639,Z1158⟩⟩,⟨⟨(R u65 Z221 65),Z1506,(R u84 Z2692 84),Z3901⟩,⟨(R u15 Z529 15),(R u34 Z1917 34),(R Z2964 u125 125),Z4048⟩,⟨Z821,(R u98 Z2148 98),Z3321,Z821⟩,⟨Z1235,Z2367,Z3739,Z1235⟩⟩,⟨⟨(R u15 Z305 15),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨(R u15 Z621 15),(R u103 Z1997 103),(R u127 Z3049 127),Z4133⟩,⟨(R u84 Z951 84),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3462,(R u84 Z951 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2460 u47 47),Z3794,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z400,(R u43 Z1754 43),Z2859,Z3957⟩,⟨Z713,(R u103 Z2039 103),Z3111,Z4158⟩,⟨Z1032,Z2243,Z3575,Z1032⟩,⟨(R Z1393 u95 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837,(R Z1393 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
