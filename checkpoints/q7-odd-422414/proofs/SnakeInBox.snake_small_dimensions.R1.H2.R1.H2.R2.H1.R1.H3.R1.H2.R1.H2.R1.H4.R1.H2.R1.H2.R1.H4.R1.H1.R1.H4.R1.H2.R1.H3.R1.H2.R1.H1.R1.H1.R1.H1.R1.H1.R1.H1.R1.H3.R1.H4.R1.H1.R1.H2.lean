import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2526260 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1499191) (lf 136904835915977) (lf 3449251)) (node (lf 14161240211) (lf 68723839311901) (lf 134706483716307) (lf 12214255651)) (node (lf 1482925) (lf 5436432399) (lf 8657969217) (lf 15435874368)) (node (lf 11611234445) (lf 1558296054712647706) (lf 3473729) (lf 11611234445))) (node (node (lf 10134560903) (lf 1515577) (lf 62129722712141) (lf 95667175669776)) (node (lf 84023517546404981246148614) (lf 811075) (lf 112434676557187076642734132) (lf 16241680498)) (node (lf 100616656707719) (lf 14027399313) (lf 3375385) (lf 15435874390)) (node (lf 1450033) (lf 139103053652125) (lf 3359063) (lf 1450033))) (node (node (lf 95118293082253) (lf 136901614297257) (lf 139104127393965) (lf 11677319192)) (node (lf 50031738707979) (lf 15436677319) (lf 13872528070710125199448) (lf 133052584837166)) (node (lf 15637815465) (lf 1744981) (lf 3162407) (lf 15704342629)) (node (lf 32439284441139) (lf 1053968771944571042) (lf 3309923) (lf 32439284441139))) (node (node (lf 7674638247921714299016) (lf 846779546229620890) (lf 13577380161132188991536) (lf 95667980976156)) (node (lf 157231907782670) (lf 99740291233316286277107722) (lf 14020102025498824900668) (lf 12482773050)) (node (lf 129205167038635) (lf 1540279456911474710) (lf 3277107) (lf 133056611369066)) (node (lf 6863008549520194945170) (lf 1612345848116297798) (lf 3342701) (lf 6863008549520194945170)))) (node (node (node (lf 1204363) (lf 1396146674501828646) (lf 136904835670185) (lf 3391869)) (node (lf 1677910023) (lf 139100906021037) (lf 134156727763122) (lf 1335360)) (node (lf 1368103) (lf 183623811153934) (lf 3227907) (lf 16643981376)) (node (lf 15906349229) (lf 68725718605909) (lf 3178821) (lf 15906349229))) (node (node (lf 13355901063) (lf 35737953558553) (lf 68727060930605) (lf 9664380944)) (node (lf 10330573028832560988180) (lf 1745097) (lf 139104664576213) (lf 16912769148)) (node (lf 1384489) (lf 50033618231379) (lf 3359007) (lf 16643981398)) (node (lf 62126769446959) (lf 14832771233) (lf 3490135) (lf 62126769446959))) (node (node (lf 1140973575) (lf 33539064487979) (lf 1974447) (lf 704536)) (node (lf 1286173) (lf 7047028807) (lf 136905641238745) (lf 12214337590)) (node (lf 1400875) (lf 7852466261) (lf 3162411) (lf 16241279077)) (node (lf 63225878470707) (lf 827491) (lf 3424615) (lf 63225878470707))) (node (node (lf 3422724115) (lf 102816283967642) (lf 16175177905) (lf 10469687324)) (node (lf 352291) (lf 6241755211) (lf 139104664395965) (lf 15369453626)) (node (lf 6862972516324592599178) (lf 66526426882133) (lf 3424567) (lf 136355548954736)) (node (lf 4094074931) (lf 15504007335) (lf 3457393) (lf 4094074931)))) (node (node (node (lf 1105927) (lf 101717107957927) (lf 1630362445917470794) (lf 3408255)) (node (lf 47832447000599) (lf 1441187618913452080) (lf 68727597867123) (lf 1335386)) (node (lf 30239724199943) (lf 7583965261) (lf 3326211) (lf 1876035)) (node (lf 26941189349391) (lf 68725718491165) (lf 3244363) (lf 26941189349391))) (node (node (lf 2885804043) (lf 35737953542169) (lf 139104396091627) (lf 126453501706256)) (node (lf 6107144219) (lf 1876181) (lf 9298276040563618513108) (lf 11677491246)) (node (lf 3825606697) (lf 63228026216531) (lf 3490079) (lf 15435874394)) (node (lf 62126769446953) (lf 14497218720) (lf 3440987) (lf 62126769446953))) (node (node (lf 3154239499) (lf 1414163272303001642) (lf 131957100691630) (lf 15435874328)) (node (lf 121508719763613) (lf 15638077641) (lf 136905574121656) (lf 12214640694)) (node (lf 32438747488267) (lf 16443416787) (lf 3359023) (lf 16912449637)) (node (lf 92487031319405306755432466) (lf 1876195) (lf 3228009) (lf 92487031319405306755432466))) (node (node (lf 3422773267) (lf 35738222026781) (lf 1085497268139327664) (lf 126454307012636)) (node (lf 1400995) (lf 7315628109) (lf 139104060407996) (lf 133053390143546)) (node (lf 4094009387) (lf 66526426882073) (lf 3391803) (lf 138555109113976)) (node (lf 4094074901) (lf 62129454243913) (lf 3473779) (lf 4094074901)))) (node (node (node (lf 4764852231) (lf 101167352135830) (lf 15772442795) (lf 3539327)) (node (lf 3691175943) (lf 1441222253865271344) (lf 68727329415221) (lf 15704809578)) (node (lf 88858040197222780681601030) (lf 16174948557) (lf 3514795) (lf 16643981379)) (node (lf 1360112928808026126) (lf 16980353229) (lf 3490127) (lf 1360112928808026126))) (node (node (lf 10403029131) (lf 66524816023577) (lf 139104127639725) (lf 136349106503696)) (node (lf 3959644171) (lf 56630687899719) (lf 9298276040562678857908) (lf 15369355310)) (node (lf 11879653543) (lf 102157552558725185994768402) (lf 3227941) (lf 16643981402)) (node (lf 97318524493969) (lf 106993846205060452603936802) (lf 3244381) (lf 97318524493969))) (node (node (lf 385039) (lf 103916399648939) (lf 70926084186193) (lf 16643981336)) (node (lf 157231907782670) (lf 7181393995) (lf 2072701) (lf 131953610063926)) (node (lf 90068884478223274941366282) (lf 16443482325) (lf 3522863) (lf 133056342933606)) (node (lf 133603213615283) (lf 1892455) (lf 3457387) (lf 133603213615283))) (node (node (lf 10403111059) (lf 68723570860061) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 1417379) (lf 15906513101) (lf 8658067569) (lf 704576)) (node (lf 7315267629) (lf 51133398278219) (lf 3350935) (lf 7315267629)) (node (lf 16443154611) (lf 66528037642281) (lf 3342709) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 31339772796967) (lf 136904835915945) (lf 3187075)) (node (lf 14161436819) (lf 103916399665309) (lf 134706483585203) (lf 12215148598)) (node (lf 1876141) (lf 5436399631) (lf 3162371) (lf 15704342592)) (node (lf 15906218155) (lf 1558296054712582170) (lf 3506497) (lf 15906218155))) (node (node (lf 10134610055) (lf 35737953558581) (lf 68726792478797) (lf 100065222246416)) (node (lf 10134634630) (lf 696397) (lf 139104933028083) (lf 16643981347)) (node (lf 100617059360903) (lf 16174948497) (lf 3490073) (lf 15704342614)) (node (lf 35737416622125) (lf 1135028616360984732) (lf 3408215) (lf 35737416622125))) (node (node (lf 112710479126669) (lf 101717040857256) (lf 8855504637150434525356) (lf 12214255640)) (node (lf 102814874558611) (lf 1646665) (lf 13872528070710125199416) (lf 136351119769646)) (node (lf 15637881001) (lf 5973385299) (lf 3211559) (lf 15705350250)) (node (lf 63225878454323) (lf 1089997568963535010) (lf 3342691) (lf 63225878454323))) (node (node (lf 7674638256168252850312) (lf 103366643826858) (lf 13577380161132188794928) (lf 100066027552796)) (node (lf 10805813393) (lf 13691871370) (lf 14020102025498824769596) (lf 12482953274)) (node (lf 102816082649227) (lf 1540279456911376406) (lf 3309875) (lf 136355146301546)) (node (lf 8929043885775664726162) (lf 1612345848116297766) (lf 3285391) (lf 8929043885775664726162)))) (node (node (node (lf 1335435) (lf 1396146674501828630) (lf 8855486620552901755048) (lf 3416479)) (node (lf 3691192343) (lf 139100906021021) (lf 1099011914909499570) (lf 704547)) (node (lf 30239724216359) (lf 183623811121166) (lf 3260675) (lf 16912449600)) (node (lf 8707709976289488486540) (lf 51133398294557) (lf 3227973) (lf 8707709976289488486540))) (node (node (lf 7305658333200028598407) (lf 66524816023607) (lf 110016382146554406048989228) (lf 9664413712)) (node (lf 10330573028832560988168) (lf 1876169) (lf 139104664576181) (lf 100067235512366)) (node (lf 3288670247) (lf 63227757764691) (lf 3408159) (lf 16912449622)) (node (lf 62125695688721) (lf 14765719760) (lf 3539287) (lf 62125695688721))) (node (node (lf 3154255887) (lf 33539064487963) (lf 1925351) (lf 737304)) (node (lf 10478164998020038606868) (lf 7047094345) (lf 136905641238713) (lf 12214362166)) (node (lf 32438747504683) (lf 7852499029) (lf 3244331) (lf 16242221170)) (node (lf 63225878437907) (lf 860261) (lf 3457383) (lf 63225878437907))) (node (node (lf 1812127763) (lf 1548349) (lf 16175145169) (lf 10469720092)) (node (lf 417827) (lf 7315497035) (lf 139104597410012) (lf 126456320278586)) (node (lf 8633859947400709554314) (lf 48934106603545) (lf 3506487) (lf 138554572243056)) (node (lf 3557187605) (lf 1044962122311188646) (lf 3482023) (lf 3557187605)))) (node (node (node (lf 1006706695) (lf 101717107957911) (lf 1630362445917470762) (lf 3441023)) (node (lf 3691175955) (lf 11806492703664571351088) (lf 66528306159701) (lf 15435874339)) (node (lf 56628540203047) (lf 5436448785) (lf 3350935) (lf 15704342595)) (node (lf 1360113478899417126) (lf 12839492372788570325020) (lf 3408207) (lf 1360113478899417126))) (node (node (lf 5033287691) (lf 66524816023605) (lf 132507057873101) (lf 128652524994576)) (node (lf 50031738724379) (lf 125358554317000) (lf 9298276040563618513076) (lf 11677646894)) (node (lf 3288670217) (lf 50033618214931) (lf 3522847) (lf 15704342618)) (node (lf 62126769446929) (lf 120960776274080) (lf 3473755) (lf 62126769446929))) (node (node (lf 122891) (lf 1414163272303001626) (lf 1974385) (lf 15704342552)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 136905573990584) (lf 15369420854)) (node (lf 58827831894059) (lf 14832836821) (lf 3408175) (lf 16913309820)) (node (lf 102816619602099) (lf 1908965) (lf 3309929) (lf 102816619602099))) (node (node (lf 5570256915) (lf 68723839311931) (lf 1990771) (lf 128653330300956)) (node (lf 1466531) (lf 14027432139) (lf 1139544861982818492) (lf 136351925076026)) (node (lf 3020251149) (lf 16711885013) (lf 3440955) (lf 3020251149)) (node (lf 7852236853) (lf 62129454243881) (lf 3506547) (lf 7852236853)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 1062978719843958954) (lf 9663873040)) (node (lf 5838659591) (lf 581699) (lf 68727597867093) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 14027432081) (lf 3547567) (lf 737366)) (node (lf 11879702699) (lf 14832738461) (lf 3539279) (lf 11879702699))) (node (node (lf 10403045515) (lf 66524279021593) (lf 139104396091597) (lf 138548129792016)) (node (lf 6107127819) (lf 6912925767) (lf 2039929) (lf 126455514972206)) (node (lf 12416524455) (lf 102158438002440724053245970) (lf 3260709) (lf 16912449626)) (node (lf 132503030833297) (lf 106994141352965631956762658) (lf 3318163) (lf 132503030833297))) (node (node (lf 96216999387275) (lf 103916399648923) (lf 62129722499121) (lf 16912449560)) (node (lf 19193348118) (lf 6107521035) (lf 68727329366109) (lf 133053121708086)) (node (lf 90068884532266470469812234) (lf 48934106587207) (lf 3211569) (lf 136354877866086)) (node (lf 102816619585683) (lf 57731273482311) (lf 3539307) (lf 102816619585683))) (node (node (lf 12013723795) (lf 35738221977629) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 1417385) (lf 15906611405) (lf 8658067521) (lf 737344)) (node (lf 7315365933) (lf 51133398278171) (lf 3375425) (lf 7315365933)) (node (lf 12685090997) (lf 108807751456828358694338600) (lf 3252619) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 31339772796951) (lf 136905372803273) (lf 3219847)) (node (lf 1237015) (lf 139100906021045) (lf 134156727894226) (lf 12482723875)) (node (lf 1876149) (lf 5033746447) (lf 3187075) (lf 16107044928)) (node (lf 12685025453) (lf 1558295504352788506) (lf 3522881) (lf 12685025453))) (node (node (lf 11208351879) (lf 31339772813337) (lf 68726792478765) (lf 102264245534736)) (node (lf 12215050386) (lf 11953940565911115726914) (lf 136905641320661) (lf 16644333688)) (node (lf 127005875364007) (lf 1080978823225868432) (lf 3522841) (lf 16107044950)) (node (lf 35737416622121) (lf 14832836817) (lf 3424599) (lf 35737416622121))) (node (node (lf 1171471) (lf 136351858458792) (lf 1974507) (lf 12482723864)) (node (lf 102814874558603) (lf 5436416071) (lf 13872528070710125068344) (lf 138550143057966)) (node (lf 15637749897) (lf 6241820755) (lf 3309863) (lf 16107044965)) (node (lf 63225475784723) (lf 1089999767986790562) (lf 3359079) (lf 63225475784723))) (node (node (lf 1204243) (lf 103366643826842) (lf 13577380161131920359472) (lf 102265050841116)) (node (lf 10805805200) (lf 1679437) (lf 14020102025498287898684) (lf 12482986042)) (node (lf 129205167055019) (lf 1540278906820018198) (lf 3359031) (lf 138554169589866)) (node (lf 8929061900174174208146) (lf 1612345848116068390) (lf 3375473) (lf 8929061900174174208146)))) (node (node (node (lf 1335443) (lf 1396146674501730326) (lf 1925227) (lf 3359103)) (node (lf 5838675991) (lf 139100905906333) (lf 133605831098546) (lf 1335382)) (node (lf 56628003282983) (lf 183623408467982) (lf 3285391) (lf 704579)) (node (lf 1433647) (lf 68725718605901) (lf 3293509) (lf 1433647))) (node (node (lf 1138699) (lf 66524279136297) (lf 110016824868412175078228012) (lf 9664503824)) (node (lf 1269787) (lf 1745101) (lf 139104933028053) (lf 102266258800686)) (node (lf 3825541159) (lf 63228026200147) (lf 3440927) (lf 827482)) (node (lf 62126769446957) (lf 14765719712) (lf 3359067) (lf 62126769446957))) (node (node (lf 139279) (lf 33539064422427) (lf 1925295) (lf 827416)) (node (lf 10478164998020038606860) (lf 14027399367) (lf 136905641107641) (lf 12214517814)) (node (lf 58827026571307) (lf 14564368595) (lf 3309867) (lf 16643981413)) (node (lf 92484965266054652776169490) (lf 893029) (lf 3506535) (lf 92484965266054652776169490))) (node (node (lf 3422740499) (lf 35738222026805) (lf 16174948529) (lf 10469810204)) (node (lf 811043) (lf 6241787981) (lf 139104597409980) (lf 128655343566906)) (node (lf 1417261) (lf 66526426882121) (lf 3522871) (lf 136355683172466)) (node (lf 4094107701) (lf 1908841) (lf 3391859) (lf 4094107701)))) (node (node (node (lf 1543626759) (lf 100617327796375) (lf 1630362445917274154) (lf 3473791)) (node (lf 5838659603) (lf 1441222253865304120) (lf 66528306159669) (lf 15436374118)) (node (lf 56628003266567) (lf 7583965257) (lf 3449251) (lf 16107044931)) (node (lf 1360113478899417102) (lf 16980353237) (lf 3440975) (lf 1360113478899417102))) (node (node (lf 2885902347) (lf 35737953443865) (lf 132507057873069) (lf 131951059927056)) (node (lf 3959644179) (lf 1630279) (lf 9150688575524852891828) (lf 11677679662)) (node (lf 7046832169) (lf 63227757748243) (lf 3178789) (lf 16107044954)) (node (lf 91882494582086001678942224) (lf 1859683) (lf 3490139) (lf 91882494582086001678942224))) (node (node (lf 3154239495) (lf 1414163272302936090) (lf 62129722695761) (lf 16107044888)) (node (lf 8117414157133615890572) (lf 1663051) (lf 136904768684216) (lf 126456051843126)) (node (lf 58827026554891) (lf 16443449557) (lf 3440943) (lf 128658296356966)) (node (lf 133602945179827) (lf 1941733) (lf 3342697) (lf 133602945179827))) (node (node (lf 5570453523) (lf 68723570860085) (lf 64329148555347) (lf 131951865233436)) (node (lf 1859747) (lf 14832738507) (lf 3129472) (lf 138550948364346)) (node (lf 7315234859) (lf 16711885001) (lf 3506491) (lf 7315234859)) (node (lf 12416622771) (lf 66527500755017) (lf 3539315) (lf 12416622771)))) (node (node (node (lf 4764917767) (lf 101167352037526) (lf 1941613) (lf 9663963152)) (node (lf 5838921751) (lf 614467) (lf 68727597867061) (lf 16107462768)) (node (lf 88859811120682653817520134) (lf 132505178579089) (lf 3383707) (lf 827478)) (node (lf 11745452199) (lf 16980353181) (lf 3293523) (lf 11745452199))) (node (node (lf 11476885643) (lf 94300641436780481642561560) (lf 139104396091565) (lf 10469212184)) (node (lf 6107389979) (lf 5839052807) (lf 66528305946681) (lf 128654538260526)) (node (lf 15637749927) (lf 102158438020455122562727954) (lf 3309861) (lf 15435874405)) (node (lf 132503030800529) (lf 106994141370980030466244642) (lf 3514795) (lf 132503030800529))) (node (node (lf 96216999387271) (lf 103916399583387) (lf 70926084153425) (lf 10469269532)) (node (lf 19193348110) (lf 7181262859) (lf 68727329366077) (lf 136351656640566)) (node (lf 102816082665643) (lf 48934106587159) (lf 3309873) (lf 138553901154406)) (node (lf 133603213631667) (lf 57731273482279) (lf 3178861) (lf 133603213631667))) (node (node (lf 14161207443) (lf 68723839311925) (lf 1666395641519685682) (lf 11677319203)) (node (lf 1482921) (lf 15906480269) (lf 8658034801) (lf 827456)) (node (lf 11879686315) (lf 50033349713947) (lf 3408193) (lf 11879686315)) (node (lf 16443187381) (lf 108807751488355205353373736) (lf 3375481) (lf 16443187381))))) (node (node (node (node (lf 1335431) (lf 30239992635415) (lf 136905372803241) (lf 3375485)) (node (lf 1677910035) (lf 103916399599773) (lf 134156727894194) (lf 524323)) (node (lf 1026919682631073954) (lf 183623811153990) (lf 3195139) (lf 16241279040)) (node (lf 15906250925) (lf 1810525) (lf 3547567) (lf 15906250925))) (node (node (lf 11208417415) (lf 35737953558569) (lf 68727060930637) (lf 9664200720)) (node (lf 12215050374) (lf 1679561) (lf 136905641320629) (lf 16912449571)) (node (lf 8486285992611741450374) (lf 1728595) (lf 3522845) (lf 16241279062)) (node (lf 35737416622097) (lf 14832836769) (lf 3473751) (lf 35737416622097))) (node (node (lf 1140973579) (lf 1531963) (lf 1974503) (lf 524312)) (node (lf 85772310036618) (lf 5973286983) (lf 13872528070709319761976) (lf 102266795671606)) (node (lf 8560118009301034123400) (lf 7852433491) (lf 3326247) (lf 16108003440)) (node (lf 32439284424723) (lf 1876069) (lf 3408231) (lf 32439284424723))) (node (node (lf 1812111379) (lf 103366643761306) (lf 16175177937) (lf 10469507100)) (node (lf 319523) (lf 5436448843) (lf 139104664527069) (lf 12483076154)) (node (lf 129205167022219) (lf 1777753) (lf 3408183) (lf 133057014022256)) (node (lf 3825639475) (lf 1612345298024710182) (lf 3408241) (lf 3825639475)))) (node (node (node (lf 89070240874630) (lf 1396146124410372118) (lf 58830516477995) (lf 3383707)) (node (lf 47830433718279) (lf 35738222010417) (lf 2007157) (lf 737315)) (node (lf 56628540153895) (lf 1712209) (lf 3293443) (lf 737347)) (node (lf 26941189349415) (lf 68725718605853) (lf 3342661) (lf 26941189349415))) (node (node (lf 1812062219) (lf 66524279136281) (lf 110016824881924623227781164) (lf 15369109520)) (node (lf 3959660571) (lf 1876173) (lf 139104933028021) (lf 11677466670)) (node (lf 7046766631) (lf 63227623530515) (lf 3473695) (lf 1876058)) (node (lf 35737416572945) (lf 14765654176) (lf 3391835) (lf 35737416572945))) (node (node (lf 3154255887) (lf 32439015923739) (lf 1892527) (lf 1875992)) (node (lf 121506840682651) (lf 14564335817) (lf 136905574121688) (lf 12214550582)) (node (lf 58827831877675) (lf 14832804051) (lf 3326251) (lf 16644874360)) (node (lf 92487031301390908245950482) (lf 958565) (lf 3539303) (lf 92487031301390908245950482))) (node (node (lf 5570224147) (lf 35738222026797) (lf 132507057856721) (lf 15369207836)) (node (lf 1368227) (lf 7315529805) (lf 139104597278908) (lf 131953878499386)) (node (lf 3288703019) (lf 48934106505241) (lf 3211577) (lf 138554706460786)) (node (lf 7852204085) (lf 66528037642343) (lf 3424627) (lf 7852204085)))) (node (node (node (lf 2617368583) (lf 101167352135846) (lf 1630361895557480490) (lf 3506559)) (node (lf 47832446984211) (lf 1441222253865304112) (lf 68727329415253) (lf 15704342563)) (node (lf 56628540137479) (lf 7583965201) (lf 3482023) (lf 16241279043)) (node (lf 1360113478899384334) (lf 14832803997) (lf 3457359) (lf 1360113478899384334))) (node (node (lf 5033385995) (lf 66524816023593) (lf 139104127639757) (lf 133050571571216)) (node (lf 6107127827) (lf 5839069255) (lf 9298262528114529304756) (lf 11677769774)) (node (lf 7046897705) (lf 63228026183699) (lf 3195173) (lf 16241279066)) (node (lf 97318524526737) (lf 63229100089443) (lf 3539291) (lf 97318524526737))) (node (node (lf 122887) (lf 1414162721943142426) (lf 62129722695729) (lf 16241279000)) (node (lf 1812127759) (lf 6107537483) (lf 1121530463204868280) (lf 128655075131446)) (node (lf 90067113590792198824411146) (lf 14564368533) (lf 3457327) (lf 131956831289446)) (node (lf 102816485367955) (lf 2007269) (lf 3391851) (lf 102816485367955))) (node (node (lf 14161191059) (lf 68723570860077) (lf 64329148424243) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 8658067577) (lf 548928)) (node (lf 4094042157) (lf 136354006204616) (lf 3522875) (lf 4094042157)) (node (lf 12685058227) (lf 66527500754985) (lf 3277173) (lf 12685058227)))) (node (node (node (lf 4765048839) (lf 100617260679318) (lf 68727060930667) (lf 10939924496)) (node (lf 47832446984199) (lf 680003) (lf 112434528969722038816768052) (lf 16241279011)) (node (lf 100617059377319) (lf 16174948553) (lf 3211543) (lf 1876054)) (node (lf 792729753094504590) (lf 139103053717661) (lf 3342675) (lf 792729753094504590))) (node (node (lf 13624369291) (lf 136901614297269) (lf 132507057627309) (lf 286744)) (node (lf 50031738707987) (lf 6912794631) (lf 66527500640313) (lf 131953073193006)) (node (lf 12416589993) (lf 14228807826) (lf 3326245) (lf 15436914790)) (node (lf 1466419) (lf 133606435250403) (lf 3162467) (lf 1466419))) (node (node (lf 44533509398543) (lf 102816351084699) (lf 13577380161132188991568) (lf 10940022812)) (node (lf 19193315342) (lf 58829979607051) (lf 14020102025498824900700) (lf 138550679928886)) (node (lf 102815948431499) (lf 1540279456911474758) (lf 3162419) (lf 131957099724906)) (node (lf 133603213598867) (lf 56631493189671) (lf 3244397) (lf 133603213598867))) (node (node (lf 12013756563) (lf 68723839311917) (lf 1666395090623021106) (lf 11678277678)) (node (lf 1876137) (lf 8707854109071898132620) (lf 8658034753) (lf 1876032)) (node (lf 12684992683) (lf 1558296054712647754) (lf 3440961) (lf 12684992683)) (node (lf 16443220149) (lf 136905372803303) (lf 3424633) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ae0d581b30d5d 0x6ac31081a90c4d 0x1dce11c86548357 0x18e23bac2cf0565) (w 0x6ac23247778366 0x171630785c48ef3 0x15ec294c60f0a51 0x183c2bd477b81b6)) (q (w 0x1dfe05e80da8efb 0x160a2c2c51b0b09 0x160e29882990a32 0x17fa3c0c0ad04c9) (w 0x15fe2bf85ff8c02 0x13023c1c60f0aa1 0x2f4375478587de 0x183427a47878e62))) (q (q (w 0x8e4262451d8a3a 0x1e2e307860c8f13 0xf9c3c6c5170b95 0x1e2e3c585fc8f1f) (w 0x1e4e3c2879189ea 0x8622a8c77d0aa1 0xbcc3ba47958442 0x183430785e48eeb)) (q (w 0x14ca3cbc4f508ca 0x2f406e87998a36 0x177a3cdc4f50c32 0x3dc21685390bf6) (w 0x1e760898192885b 0x1e7e056814904cd 0x98a3d0c0ad04cd 0x6a414c47a383ba)))) (q (q (q (w 0x1e9e30b84f48f4b 0x14ba3d4c5310a32 0x19d23d5c5570bd6 0x2f406e47ad84e2) (w 0x1de61f787788f5f 0x3a3d8c1530329 0x157a3d9c0f303be 0x73c29a855f8c06)) (q (w 0x8ac10447b581ee 0x1ee613982928f6f 0x3723ddc1fd0971 0x9ac3c047bd8f56) (w 0x1efe0fa81e08f03 0x1f060bf818309d9 0xa942dc85fb0b15 0x1f1625184888f87))) (q (q (w 0x1f1e385828b0dc1 0x165a3e4c405099d 0xc2c30a87cb8bd6 0xc7c1d847cd89ea) (w 0x16662de85988f9f 0x15f228ac5150ad1 0x16b22b4c6090c16 0x14642ba457d8c1e)) (q (w 0x1f4630585708aeb 0x15d42da47d38a56 0x1a46348800e8aeb 0x3a3eac57d0c0d) (w 0x144c2c746898d12 0x13d23ebc53f054a 0xe5415947d98c26 0x145c2ab47db8732))))) (q (q (q (q (w 0x1f7e2c081970fbb 0x13122b2c60f0ac9 0xf5c275457f8afe 0x18042d247e187aa) (w 0xd8c3f2c52d0fc7 0x168630785a08fcf 0x1fae1b187e98bfa 0x3a3f6c5150a59)) (q (w 0x17ac30a46838d06 0x155e0cb84f50aae 0x65c2acc51b0ab1 0x1f8c2ca47ef8b56) (w 0x1b3411587288fe3 0x182c30447f38df2 0x146628c85308feb 0x3dc2b786050a6d))) (q (q (w 0x74428685608adf 0x1a34083450d8a76 0x1624152468d8e3e 0xf541eb84ec8fef) (w 0x1d4c35481068ff3 0x3dc289853e8d53 0x14fe25184d28a27 0x98a3fdc3d7090d)) (q (w 0x1f442b347fd807a 0x1ffe25184868acf 0x168c400c60b0b5d 0x13ec27b87089007) (w 0xacc18c83aa900b 0x135425684050fb6 0x13fc394480789a6 0x202e25184ce9013)))) (q (q (q (w 0x203627e85010e11 0xc2c407c7cb0a5d 0x204e3f380de9023 0x20563ac83310e61) (w 0x205e13982710cf5 0x13d414b877d0c19 0x1bac13886708efb 0x19dc13886f09033)) (q (w 0x1bec19887069037 0x198414086c4903b 0x20861f783e4903f 0x3a411c58301bd) (w 0x3bc09348258cfe 0x20a62de8616904f 0x1ea406f45318a62 0xf4c1eb84d09057))) (q (q (w 0x20be28b85e8905b 0xa522f7c6010bdd 0x98a2b4c4e30ad2 0x17f42634831837e) (w 0x7d40fd82649067 0x20de2bd8294906b 0x14d441cc6030a05 0x55441dc0f70002)) (q (w 0x182c2f64155829a 0x20fe0a98198907b 0x171e2f6860b0b8d 0x17b63b1822b0e05) (w 0x2420c2290c91 0x179a281c5050a06 0x124423e45058fea 0x15c430585528bcf)))))) (q (q (q (q (q (w 0x210e11c86488aa7 0x1962422c8410529 0x1b0a423c2290456 0x1aba424c6f302a6) (w 0x662425c6ab0456 0x146c2bb484d8226 0x213e24884e28a37 0xf0a428c11307cd)) (q (w 0x20ca1e1c0f507a2 0x145c2c0483387de 0x160624784ea8a2f 0x118c14c85170bd1) (w 0x123c13584ee8a2f 0x5a6132816890a7 0x13ba42ac3550969 0x159c1284857891e))) (q (q (w 0x17662f585d88acf 0x216627881ff09d5 0xa522ebc60b0bad 0x146c128485b9086) (w 0x217e1ac84f090bb 0x6a435f81a70c69 0x107c2724861831a 0x2196117870890c7)) (q (w 0x199a433c6010b91 0xd54159486984f2 0x21b61ba82b290d7 0xf0a122c0fb0489) (w 0x12da437c41b0896 0x21c626784d503fa 0x21ce38083b70e05 0x135243ac13f0485)))) (q (q (q (w 0x50c205487787da 0x105243cc4cf09a6 0x4ec413487b8bb2 0x21fe10f887d8432) (w 0xa9400088390b11 0x113c22683c08b13 0x7040e3883a9073 0x13a40ff84b89103)) (q (w 0x221618f82b29107 0x221e26783d710e1 0x22261d882f70759 0x1dd61d787750759) (w 0x3da445c1dd04d1 0xb3c1d647d78fae 0xd54275488d875e 0xc6423382b3111f))) (q (q (w 0x224e25184ea9123 0x87a1e0c3d10781 0xd64242489583ba 0x133c0a184d2912f) (w 0x143628680f68287 0x123244cc08d01b5 0x182c295489b83ba 0x13d43c584c4913b)) (q (w 0x184244fc4910f17 0x13d41bf88a19002 0xb5c16d85889147 0x229e1df8484914b) (w 0x22a610587ed01bd 0x22ae27d82810529 0x15fe27f857f0529 0xeac1d680e30649))))) (q (q (q (q (w 0x11fa456c2ad0552 0x1042127c417049e 0x22742d748af883e 0x2f41c1877f113b) (w 0x22ce19485889163 0x22d61b1835f012a 0x462459c3331165 0x22de1f383e107e6)) (q (w 0x17ac45cc61509e9 0x22dc2e5c5cb1177 0x428785bb0a8a 0x25416d82bb0136) (w 0x5c1f888b306ca 0x165c1f383e10616 0x18042f585a50b92 0xb6c15d86130c2a))) (q (q (w 0xdcc43648b785ae 0x221618c888490db 0x22f616c80b10705 0x22fe0fc81ff04c5) (w 0x372460c0af01b5 0x14c602c84f50a62 0x1ab2461c1dd090d 0x1fb410548c584ca)) (q (w 0x10c436247ed81b6 0x7d421a8106918f 0x10d6269814310f2 0x1afa464c2210415) (w 0x231e27e84f7118e 0x232e1b087e501bd 0x36a466c7a901b5 0x21b421a47e78fce)))) (q (q (q (w 0x1ae433f84a50912 0x184427a48cf855a 0x1824469c60b11a3 0x233246ac4e10c13) (w 0x34c33048d7817a 0x137c270838f04d6 0x13d441485a881a7 0xaec46cc3631053)) (q (w 0x2376145866091b7 0x137a46fc08d0c81 0x163c15248e18c12 0x169446f83628b1f) (w 0x237e27a86130c02 0x237c471c3710c81 0x233c36186b30576 0x172c1f048cf8d76))) (q (q (w 0x239635f83ef0b97 0x10d2473c46f099d 0x16f42d448e986e6 0x236604e88d891d7) (w 0x146c30c48ed8d56 0x15b2477c4f504ae 0x82c30c856d8b0e 0x9e433048f189ea)) (q (w 0x17a645d85e891e7 0x14b406d48f588be 0x233a47bc5a50c02 0xefc47448cf8896) (w 0x1b0c25284850912 0x1ae433f88cf118e 0x233e12084d4877f 0x1acc1b382bb11bd))))))) (q (q (q (q (q (q (w 0x1afc36284f90756 0x10cc17d82f90d76 0xefc35c82b3086e 0x8640138826877f) (w 0x112c1df48df842e 0x23a61a88878877f 0xeaa47cc09d01b5 0x13d247dc2fb05f2)) (q (w 0x16f430bc61709f2 0xc9c359835f0b52 0xacc43688e88b53 0x23f647383aa91d3) (w 0x19023c8c791098d 0x23dc1af48ff8472 0xaec1b8808d0162 0xacc45686410cc2))) (q (q (w 0x238c1af48f78d72 0x240e1f783e09203 0x21e424386c3076a 0x34c1af848f06ce) (w 0x180430385a50b92 0x13d430686130c1e 0x1b14040808300ee 0x10dc17d82fd067e)) (q (w 0xc9c20e86b9055a 0xaec35a86bf077e 0x240203bc6bb0d66 0x23a4069c6c31052) (w 0xefc19386b900ee 0x1de35d86b30576 0x1b0c362843711d1 0x1afc03b88c709f2)))) (q (q (q (w 0x172a03bc3bf0d72 0x10d41f68487076a 0x20a41af42fd899e 0xaec17e80d2886b) (w 0xd441a683270cfe 0x1dc21982b30d66 0x34e35d83bf0d72 0x34c17ec4fb0d5d)) (q (w 0x1de03b84310d8a 0x137a069c58b0549 0x15c21dfc45f0a0a 0x141612a843391a6) (w 0x133a03bc44b00ed 0x2f412b457187fe 0x1b143ed889284af 0x1aba2c5c6b909f2))) (q (q (w 0x123c463c4e3103e 0xd9c1d588790736 0x136435c88d911a7 0x183c30386bb0576) (w 0x198246cc30f0c1a 0xe1c1c782ff0086 0xc3c18b862111b2 0xdf406d40438d7e)) (q (w 0xaec183809d06ca 0x169430c85870a66 0x17ac2cb86130c02 0xbfe35d84f50c2a) (w 0xe3c3ba80e30cc1 0x23640218621070e 0xacc27a82ff062e 0x1acc021c6bf0d72))))) (q (q (q (q (w 0x1dc35f858b0d56 0xe6444942ff8d6a 0xacc17f837d8d8a 0x102a17fc0770d72) (w 0x2ec1c1413d827a 0xca404d88b5114a 0x16bc1af83630666 0x18042d286110c16)) (q (w 0xc3c18a88d30c26 0x1ae435b867d0d62 0xaec26c86bf05ca 0x183430786070d76) (w 0x1ab40a482568a67 0x123444d841b037e 0xc1c16a88b7076a 0x1adc33e86b10a66))) (q (q (w 0x161c2bb82bb0402 0x18542f585970c32 0x1afc2c586bb09ea 0x38c310453380ee) (w 0xc3c18b83af0aef 0xc6c02686208eeb 0xde41af83670756 0x19843ba830b060e)) (q (w 0x165c2998387071e 0x185430085eb0b4a 0x1afc2c584f50c26 0xacc35d82bb00ee) (w 0x1ad435986b905fe 0x1dc35c82b306fa 0xde605e838285ff 0xc3c18b85770765)))) (q (q (q (w 0xa962c682a486fb 0xf8424783b50909 0x18042fe85c90f0a 0x13f430686130c1e) (w 0x7e425c453387de 0x13d22bbc485091a 0x14ce36184fd0a66 0x16022c6c2bb0b95)) (q (w 0x238c2994581870e 0x1acc15d86b30d86 0xbfe35f82ff0d76 0xf841f3812f07f9) (w 0x2c446e86ac825f 0x111417f4533817a 0x17ac29780dc85ff 0x13418585a58b2e))) (q (q (w 0x172e14b86ae8b93 0x16322dac5bd0b69 0x1ae443684cf07da 0x129424283b5055a) (w 0x163635d86b305fe 0xbf436283951125 0x180604e820a8bd7 0xbfc03b85eb0b19)) (q (w 0x17ae3c986be8b1b 0x1aea309c8e50d75 0x1fac26045eb8bd6 0xaec1f78371011a) (w 0x185622286bf0c82 0xdc411c881f0afd 0x15fe45686410d5e 0x163436186150d65)))))) (q (q (q (q (q (w 0x239230ac48f0d76 0x1dd635d86b30576 0x111424283b50d86 0x1aba30ac6150b1a) (w 0x10cc12947eb91fe 0x207e1ca84ea8867 0x22d627b86c50952 0x165a45bc09d0d55)) (q (w 0x1343e645979176 0x22d430a47cd8c42 0x163403b82ff0d86 0x16362cb830685ff) (w 0x185627a88a10701 0x22861d783530761 0x184a45dc7db09d5 0xaec18346138576))) (q (q (w 0xbfe22582fe91a7 0x1b1427c83b50ee9 0x1dc17f84811176 0x1dd622286bf0d72) (w 0x182c2d780b10701 0x20aa2d7c4f50c22 0xaec21a460b809a 0x1b0c43c83670d66)) (q (w 0x22ec36284f90eea 0xc9c03b86b90902 0x111435f86bb05fe 0xeac187858c886b) (w 0x120617f834d069e 0xbcc1d583670b51 0x1ae424082b305ea 0xaec22286bf05fe)))) (q (q (q (w 0x1dc20d82d50d66 0x12061b385ea85eb 0x1b0c15982f30756 0x22ec449848f06a2) (w 0x106c17a86c50fb6 0x1aec17f80770d72 0x1b0a179c435088a 0xd341a788e911ee)) (q (w 0xbfc19386b9055a 0x5a217ac6bb088a 0x5a625c88830202 0x86410f813b024d) (w 0x19fc0218168824f 0xbd426c844500ee 0x10e21a84870d72 0x5a6187831b0f99))) (q (q (w 0x5a41d5836711d9 0x20c09386ab0086 0x14004807d0102 0x19fc17a82b3067e) (w 0xaec35a82ff0d72 0x10e17986bb0d66 0x238c26387e906bd 0x1403e81271096)) (q (w 0x120c361833f07de 0x1f6c45d889306a2 0x1acc15d80430d8a 0xc9c03b86b90cfe) (w 0x111435f86bb05fe 0x183c30388c68087 0x198405883810b5a 0x13406e41278d8a))))) (q (q (q (q (w 0x183c2f2877882d3 0xc3c18d84f50c1a 0x13f436142f38756 0x111435f80430b16) (w 0x3d41e0404380ee 0x79607981e480ef 0x12d217ac3d70961 0xf5c25b42ff87ae)) (q (w 0xf1607a83c48783 0x5aa0f1c0f303c5 0xf5c259416b81e2 0x78607981e0886b) (w 0x12e2258c3d70f75 0xf5422144b387ae 0x102e1e9840a8887 0x215225ac0f30f7d))) (q (q (w 0x3d441c44b787ae 0x162e1ac88828973 0x1e120acc0e902b1 0xa74170458d89fa) (w 0x56e074815a85c3 0xff21fdc3cb07f5 0xf3c25043fd8796 0x127e1e7849e8943)) (q (w 0x73a0e8c0eb03a1 0x3ac0e641cf81d6 0x4660738118839b 0x10aa217c3cd085d) (w 0xa7c19e442b879a 0xce614f8338867b 0x55a19dc29f0675 0x39c08e415781d2)))) (q (q (q (w 0x46e073811a823b 0xee21ddc0ed0775 0x3b41de43b981da 0x16a607587b4877b) (w 0x5522d6c3971159 0xa74452415581d2 0x183e1d288908c1b 0x201a308c29f1165)) (q (w 0x143c000467f905a 0x144628880008a1f 0x2283c5070001 0x142c00045098a12) (w 0x142e29a80f68003 0x3da29ac53701ed 0x14ec07b45378a72 0x3de29e80f68a73))) (q (q (w 0x148a27ac61909e9 0x161c29245238b7a 0x149e2c385268a4b 0x150229dc6030b7d) (w 0x180c2a4453d8c06 0x141e30285068a83 0x174229ac6050a69 0x17ec28445498bf6)) (q (w 0x14de2fd85368a13 0x2069c5fb01a5 0x178c29c40018bc6 0x161e2dd859c8a73) (w 0xa92287c5bb0a1d 0x15e42a342a58b76 0x153e2bc854e8a8f 0x3a288c5790a21)))))))) (q (q (q (q (q (q (q (w 0x3d400740ef81de 0x3c6078800e81eb 0x3a079c0f3001d 0x1a5400740f981f2) (w 0x1676350800e8af3 0x3a2ddc69d001d 0x1a9400745bd8cbe 0x174634c800e8b7f)) (q (w 0x41a007c61f001d 0x2c0834007800e 0x3600681068017 0xee2083c2a10775) (w 0xa841de43b98542 0x41e1e481068777 0xeea1dcc3c90771 0xf441e243bb8792))) (q (q (w 0xf161e884b8877b 0x1ee225cc3d70b15 0x13f43bc458b89f6 0x17ee18f860e8bc7) (w 0x180e1b683690549 0xc3210dc21b0d55 0x1f2c1c2836501ae 0x1f6445c88010fc6)) (q (w 0x20c19f460591a2 0x10e22580428c1f 0x1f2c30cc2d911a5 0x197e359861f9172) (w 0x1aec18786bd0d6a 0xeac36286c309ee 0xd5425484a506b2 0x1a560218077090a)))) (q (q (q (w 0x1acc021861f0d79 0x119c35f46998d76 0x133a34ec8b509fa 0x1a7436188e908d6) (w 0xd441d5830f0d32 0xacc34a834f069a 0x186234ac6b50d72 0xa3c2614699861e)) (q (w 0x1fd42fe846109c2 0x22e4468851d105e 0x1a8604184868d3b 0x1a96005800701e5) (w 0x1a8624286a1067d 0x19043bac0bd1131 0x1e1604588f08ef3 0x2f43dac2d90709))) (q (q (w 0x1eee13882948f73 0xe6c1c080b30cc1 0x14643bc47bf870e 0x200446847798f4e) (w 0x1fa616c88a28f9b 0x183a403c2fd0d89 0x1dc2428487055a 0x1afa307c6950086)) (q (w 0xe641d5831905e6 0x1b0c15686b90aee 0x10c34a86bb00ee 0x20e618c845085e7) (w 0x172a2f5c3190bd5 0x13041f684710342 0x13d428e85850bfa 0x120421d84f104d6))))) (q (q (q (q (w 0x1ae42bb83990bd6 0x10c34a82ad00ee 0xbcc1b386c3091e 0xfdc3eb42f38c1e) (w 0xa04357448187ea 0xe6c330860909c6 0x128c362848f070e 0x172e34a860f05e6)) (q (w 0x172c1d5830f0cbd 0x10c35e86b50d76 0xb7c21284108b97 0xae4152861101ee) (w 0x4b4112811707be 0x23c410783630652 0x774355809106c2 0x1ab42eb88eb0ada))) (q (q (w 0x1de446887a709ea 0x172c1b386b30c82 0x1ac435b848d037e 0xb9435d80770cfa) (w 0x10c35e86b50d2a 0x183c17984a30d8a 0xe6c47984e2844b 0xf40b542b9870e)) (q (w 0x12cc13282630202 0x21fa179c7db0972 0x15ea25cc00500fa 0x1ae417945cb8a3a) (w 0x1ab430482b885e7 0x1ae43ed86c505e6 0x120c2478043055a 0x17ae41c83aa85e7)))) (q (q (q (w 0x183c112804305e6 0x1e041c042f38d2a 0x181c40084e389c6 0xc9c35a851d11a2) (w 0x1efa32fc3870d8a 0x1ab415c86070afa 0x1b1419386b50cbe 0x15f62f484628573)) (q (w 0xbcc25182b90bd5 0x120c24780430d2a 0xdda15cc60f044a 0x12e435542f3855a) (w 0x1e9c47583610122 0xd9c359833f0c82 0x89419384830572 0x8963078695055a))) (q (q (w 0xae636184ff0d5d 0x120e15c84a3100d 0x158a25cc89d01b9 0x120c11245eb8a1e) (w 0x146444c42258c1e 0x2341b044838f4e 0xd9c32088290c1f 0x1a5602680de8cbf)) (q (w 0x225a3bcc0b111f1 0xd442464781869e 0x16d445e4351890e 0x111c35f47bf8f4e) (w 0x176441cc8af100f 0xed436282d91172 0xe543c086bd0d6a 0x2fe05f81569097)))))) (q (q (q (q (q (w 0x107440f88390d89 0xed445c85d90822 0x111c2bf483985b2 0x1b0c2bfc6b3044a) (w 0x123c1aa84a9094a 0x212c35e86b51072 0x10c11286b90566 0x22bc2ec88b89073)) (q (w 0x15fa42ac6bd0d7e 0xd5425286c3091e 0x20e424284a91096 0x10c35c82b3044a) (w 0x153405f85028aff 0x5d417882a50fee 0xe1401882bd056e 0xc1c208841706fe))) (q (q (w 0x1f2c2ec85b50612 0x1ac435b88b90f4e 0xe1205fc2d90cfa 0x62422147f7913a) (w 0x207c441c4ef1073 0x225e05b850e9123 0xe142e082bd005e 0x16d40838309060e)) (q (w 0x22e43d380bf0f96 0x11cc16c867d0d62 0x1acc1a083d90d7a 0x1ad442583ab061e) (w 0xacc2bf8327069a 0x2fe02182250d72 0xe0a2bfc27f0a25 0xe3c05984e50faa)))) (q (q (q (w 0x12942b847d584f2 0x212e1c788bc8ae3 0x6ac11c83170a2d 0x1abc07186410c42) (w 0x228e2e582988a2f 0x182a452c37d0cc1 0x22b63208621011a 0x38c1d748b381c6)) (q (w 0x231e1cd831b116b 0x14c02b83150c21 0x226444b85c091a7 0x1464083805300ae) (w 0x1ac43d388551056 0x23435e82d90cfa 0x236609885a8912f 0x11cc35988970c81))) (q (q (w 0x225e021822507b2 0x209246ec5110b3d 0x2096005800d000e 0x225e1128447112d) (w 0xb642cc804d0611 0xc3c18d86210f4e 0xddc1cc86bd0756 0x1b1405f8043055a)) (q (w 0x14cc4664043912e 0x128c2778641011a 0x1b141cc86b30086 0xc22021c0bf112e) (w 0xb64299804d0b4a 0x226205fc62109e2 0x1f341c145a58162 0x15f620f857c912f))))) (q (q (q (q (w 0x85a179c2f30755 0x10c35a48e58272 0x15c61b985708087 0x10c474c5010d5d) (w 0x1652021c225100e 0x1832112c4790bde 0x1efc35e4595866e 0x111434c86bc900f)) (q (w 0xa5234cc6bb0d66 0xcc42d747eb8fd6 0x2c424145af8d66 0x1acc33084838c82) (w 0xacc35a839711db 0x16d42e648f38d72 0xb6415d83e106fe 0x23de2e588aa8b9b))) (q (q (w 0xe02482c5cb0529 0xdb41af4907913a 0x25404d83050c1a 0x23ac28c88cd01ba) (w 0x234440083850f4e 0x23fe47f82989213 0x23323f6c1c90fd9 0x8e444f490b810a)) (q (w 0x1acc198865e921b 0x13bc13589048cbf 0xdc404688ca921f 0x244e41e84789223) (w 0x1312487c90f0d89 0x16142fe829510a6 0x1b1430785ab0b42 0x238c3208239121a)))) (q (q (q (w 0x23cc35983310d5e 0x169a262c0430d82 0xedc1af84110bb2 0x238e19882d90576) (w 0x1abc11c890d121d 0x1314361490d8c82 0x13448844c58d6a 0x9cc3f5490f8c82)) (q (w 0x1fae28e857b0d5e 0x1f5e21484270fad 0x13141b988f30759 0xc92488c6b90566) (w 0x244a48ac3ab088a 0x1a6435985930662 0x1aec26783b7091e 0xeac192844708d6))) (q (q (w 0xacc1b980430d82 0x38c47646998d72 0xdcc4798911122a 0x1ad426286b90566) (w 0x16d4425866091db 0x23cc34c87a701c6 0x20e234cc911098a 0x12b427584ef11ce)) (q (w 0x23cc1d586990d8a 0x1ae415984c506e6 0x131635a88ed0d7a 0x12b434cc88309d5) (w 0x220e139877c9073 0x23fa444c8890989 0x1882473c6af0356 0x49a476c0e3121e))))))) (q (q (q (q (q (q (w 0x198426c8491071e 0x20041c58380824f 0xe2e05888d11212 0x1982479c1ff05fd) (w 0x23fe19888ed0716 0x1b0c33e86b70d66 0x1ad444480430d82 0x239e07188e69113)) (q (w 0x242605681bf04c9 0x13c2487c5ef0b61 0x2092479c4eb11e6 0xedc20848258d72) (w 0xe84159491185b2 0x1984278839f873e 0xe8635c80b10a66 0x223a299c5130bc1))) (q (q (w 0x2cc462488f86a6 0x223c4794915815a 0x245e20f84de911f 0x1aba215c5df0855) (w 0x12ac24349198532 0xbb417483068957 0xcc00a851085db 0x73248dc30b060e)) (q (w 0xba4208491d840a 0x15242ef491f85e2 0x248628985d48a93 0x78a259c1ff0965) (w 0x9a4133892383ee 0x249e0628266924b 0x1fac361492982ce 0x1ee619887b88fd7)))) (q (q (q (w 0x1fae35687eb0d89 0xbca309c6130d75 0x1fa2179c4c50632 0xbcc1c386b50662) (w 0x1b0435984450d7a 0xeac1b3890c85e7 0x1fa41c3831f0d86 0x111435e86b50662)) (q (w 0x1acc17982a905ea 0x23b409342f38d82 0x49e35983310d86 0xd7a17ac09b0c19) (w 0xc9c48048ed8576 0x1aec03b82bb0aee 0x11143ec87e3088e 0xaa435986c30d72))) (q (q (w 0x2222179c2f30086 0x15de26282ad06ee 0x49c446838709c5 0x1ad4198847d037e) (w 0x17bc3f586b30aee 0x23443fa88010fb2 0x1b0c36286c10922 0x198426e8516824f)) (q (w 0x8e43c588ab052a 0x13d42c286c30d5e 0x22b2271c3670c82 0x223427183ab0642) (w 0xbcc35f86b30d8a 0x41a271c1270086 0xb6428588550a76 0x112c27286bd04fe))))) (q (q (q (q (w 0x127424d86bb0fae 0x131c3c583ef07f2 0x1adc1b386410472 0x1b14361867d0d62) (w 0x23443fa87d90bfe 0x10c16184730d7e 0x112c20f86bc87f3 0x178c0d586bb08c6)) (q (w 0xfe41d8830f0642 0x20bc36286c30d5e 0xfe602186bf1172 0xfe224dc44b0d75) (w 0x49c271838705e6 0x138c1d188e70d6a 0x1afc27a85850d86 0x10c15482a705e6))) (q (q (w 0x126c35e4127824e 0xc2418582d90576 0xc3c1908621009a 0xc44213845e85e7) (w 0xc7c18c84c487f3 0xab447943198756 0x22341d784c505f2 0x19842d786b485f3)) (q (w 0x49c17c8387073a 0x10ec47942f98d82 0x1acc47f86b4893b 0x1b0c360867d0d6e) (w 0x111440342f985f2 0x1ad41ce8661070e 0x49c17c8043111a 0x112c2f186ba89c7)))) (q (q (q (w 0xc3c19087bf0d7a 0x19841c386c30762 0x10c44686b5073a 0x22e4417812705f2) (w 0x462272c4e30d7e 0x8ec117808f0a8e 0x131c1f283630b86 0x184c1f782bb0776)) (q (w 0x1b0c206844b0d76 0x219c3f182f908e6 0x201c35f87d90bfe 0x13941b386b30c82) (w 0x1ad41ce8661070e 0x49c17c8043111a 0x77410b408f89c6 0x8ee1798042845f))) (q (q (w 0xbce3c588530529 0x13d42c286af0472 0x19041b381270d86 0x120c35a44c78632) (w 0x13d42c288e70cc2 0x1b0c04784c70d7e 0x203c184408f8d66 0x233417a83828907)) (q (w 0xe2c05883290666 0x19f435b88d11002 0x19841c382c30d86 0x10c04786b5073a) (w 0x23e359812705f2 0x49e29b854b02b1 0x7920acc43b09d5 0xbd610f821d03ea)))))) (q (q (q (q (q (w 0xbe619a809506c9 0xa5219ac35910e1 0x9cc14b438b84e6 0x12bc11f84d0898f) (w 0x464287854489c7 0x10e414484f089cb 0x12bc14284ee8a2f 0x99c03f81e28a8b)) (q (w 0x15040ab454784c6 0x17bc23c454b8a16 0x13441145778fb2 0x7fe0ff83c08b5f) (w 0x13c22f1c0ad1199 0x1312309c439051a 0x246a3dfc2a9055a 0xa9415b836500da))) (q (q (w 0x13923ebc5c10b86 0x4ac00d820705b6 0xd941f2830700da 0x11f43eb83b90576) (w 0x119422f84db08f2 0xe241c7866106fa 0x19f435886b7070e 0x19021bec3f90662)) (q (w 0x1adc18a858f06d6 0x35c18544db8d62 0x1ac00d851109b6 0xaec1af836507ca) (w 0xdfc01b844b0d76 0x17bc1fc837d0702 0x166447585b510ce 0x14743d387d90bca)))) (q (q (q (w 0x111443886bf07da 0x103433e86b10d72 0xcc436287bf011e 0xdf635986b50d82) (w 0x12bc269823f116d 0x1314204882489b7 0x86a272c4370872 0x132c23e81bf040e)) (q (w 0x81e0848085091e 0xdfc3e082d50835 0x13ac0a18387104a 0xcc426d84e5040e) (w 0x22da103c3ed07ca 0xb541c2421b8482 0x1984356841b0166 0x13c4309851702fe))) (q (q (w 0x2454330441b8872 0xe1c1ce84e90702 0x6fc10d88250836 0x133c26a848f08fa) (w 0xd94103833109b6 0x23ac2da88670bde 0xf0c15d87a70fb2 0x1ad4198844b0d76)) (q (w 0x1acc1be808f0d82 0xe1c1c788a4840f 0x1fa423a84de8437 0x1794303845f0436) (w 0xb64360851d10aa 0x1af435f841f0d6a 0x21c41f683ff040e 0x1b143df808f0d72))))) (q (q (q (q (w 0xdf615d86b28437 0xdf41f083ed110d 0x1aec1db87d910ce 0x81c35e86c10436) (w 0x1dfa10dc7bf011e 0x151435986ad09b6 0xe121e1c441104a 0xb6436083310742)) (q (w 0x86c35a82070d7a 0x14642da83c30d66 0x131435a808f0f4e 0x100435c821b0fb6) (w 0x23121d0c08f0806 0x1abc14a826b0496 0xe1423e80ad037e 0x884267848f0662))) (q (q (w 0x16d428e857b09aa 0x1b043d387d90bde 0x1af435a82d90742 0xe86359808f040e) (w 0x5d40978549085d 0x105c16582ef08aa 0x175c18383e10822 0x1f64468859910ce)) (q (w 0x1aec1db837d0f4e 0xb6410d84d90742 0x12ec35b82070d7a 0x81e36086b5011e) (w 0x23b210dc32d0b29 0x197c103437d8662 0xdf2103c6b50d82 0x17bc3ec43a19052)))) (q (q (q (w 0x10fc0dd84708787 0x106e0c484ee87ff 0x99221fc08b01b5 0x764244445583ba) (w 0xaec24d4475894e 0x136e21e84ec8937 0x1396159843b1125 0xaec1f083b50d41)) (q (w 0x1efc3ec88670d66 0x152620086bb07da 0x165604782070086 0x14742bd88ab0d5d) (w 0x38c1d146138cc2 0xe04035850e8cbf 0xeec30885c106ca 0xf941f082db002e))) (q (q (w 0x16d443383070616 0x1e9c3ec859911d6 0x109c20f86b30576 0x19f435886b7077e) (w 0xfb436282c308e6 0x81c02184010d76 0xefe2ca848f011e 0x18841d8865f0755)) (q (w 0xa9c3df83bf062e 0x81c02182d106ea 0x237a1dfc6b5011e 0x35c1c0459583ba) (w 0xb6c02b861106ca 0x1acc24d83070616 0x137c213841f0d7a 0x181c2cc88eb0b6a))))))))) (q (q (q (q (q (q (q (q (w 0x1adc35a851d0f4e 0x123c36282c30cfa 0x10c1ba83bf099e 0x2462213c08f040e) (w 0x15ec30384df08b6 0x133c24786c50a3a 0xdd41df84d50442 0x109c04782070086)) (q (w 0x7743c286aa877f 0x9cc3568265037e 0x34432086af0ad2 0x1f3c3098207019e) (w 0x135424782210632 0xefc35f8405099e 0x23c103804306ea 0x22cc35940cf8d8a))) (q (q (w 0x10c1ba82d10766 0x208a1dfc08f040e 0x1abc0d5804d011a 0x109e07186210c82) (w 0x109c1d985970475 0xefc26a82210d66 0x19841c3808f06ea 0x1ad41038043071e)) (q (w 0xc6211dc0cf0d8a 0x1afa18cc04306ea 0x33c1c383190476 0x133a067c08f040e) (w 0xdd406784a30a92 0x23e04782070086 0x33e0da85350ab5 0x81e15484ad10f1)))) (q (q (q (w 0x144a11dc8390565 0xf8a18cc1ad0362 0x37a1d9c3f7021e 0x79c2d443bf813a) (w 0x126e03b8780884f 0x73226fc1df04d1 0x23ac2f945498ac2 0x1276156849c8ab7)) (q (w 0xd822f9c2ad0885 0x1ecc13246138662 0x23419888ca8c43 0x197e28e88328c83) (w 0x134a2bac57504a9 0xbf40474661895e 0x19f6474808e85fb 0xec41d783750fb5))) (q (q (w 0x1ab627384ce8d57 0xe54358c46f09d5 0x133c35c8885095a 0x1ade35c8885095a) (w 0x1e1605884b91095 0xedc24789130b45 0x1aec35e84eb06fa 0x1afc22384450876)) (q (w 0x1b0419886af0a02 0x21b41d380430d66 0x23c35c86ab06ea 0xae41b382fd0d8a) (w 0x392357c6b5011e 0x4fc41286bb8376 0x133c25784e708e2 0x19f435f867f080a))))) (q (q (q (q (w 0xe7435c87db0762 0xbf436286af0756 0x2c425c88bc8cfb 0x23c33e82b88973) (w 0x19f647486be8573 0x1b1404786b90bf6 0x1adc33e46af85fa 0xae435782fd0d8a)) (q (w 0xe5405f467d811e 0x221419184670d7a 0x1b0c27e86bf088a 0xc3c17e86c50cfa) (w 0x1ad404786b90572 0x2fe26484ea811f 0xe0215cc3550781 0x1f407742fd8166))) (q (q (w 0x15040ad4467804e 0x58c133467d8a16 0x1ade0a481948d5f 0xa5235cc2390db9) (w 0x142a35ec23304fa 0x143a361c1a3034a 0xaca362c0b70176 0xeac3dfc39b072e)) (q (w 0x1fae177842e8faf 0x201e13682310529 0x203e0d181a501ed 0x1b4c006800b0d05) (w 0xd342424683800e 0x234321434d86aa 0x20960fb84ee9047 0xdda414c08d1025)))) (q (q (q (w 0x1b4c341483386aa 0x20e60ef82648d07 0x214e0c2818709e1 0x2156133807f04c5) (w 0x133a438c0b101b9 0x7e40f14335866a 0x171e2e3847a83c7 0x20ea443c07b01e5)) (q (w 0x58c492488982e2 0x22b62a98254914b 0x22ce08a810d1075 0x11f245bc1c908f9) (w 0x15640c948c5907a 0x239e0e482089197 0x8222a8c5510325 0x7fa474c57b0aca))) (q (q (w 0xdc43c441ff89d2 0x70413a825089d3 0x110622084f084eb 0x1e26251881f0d41) (w 0x1a82479c3b708f5 0x24061a688ff8946 0x1a9421c828909d9 0x133c25a81f507a6)) (q (w 0x20c48084d30286 0x7d62518487090a 0xc2a25ac3170b91 0xc5c23245c98576) (w 0x243602c882a9203 0x19d22abc1130aad 0x22a2489c6ef015e 0x14043b548a9813a)))))) (q (q (q (q (q (w 0x1d5c15d830c922b 0x217642e84f49233 0x143c2a6491b84e6 0x1c2ce415782ae) (w 0xbfa2a6c74b0016 0x24ae27884ed06b2 0x1c005800d0d11 0xd4425846898dfe)) (q (w 0xaec37c44b1890e 0xa242a3492d8e02 0xd3e1a7833e925f 0x110a42fc85f05fd) (w 0x13b40b582fb0892 0x13aa498c7c109de 0x217c21a441b8836 0x217e1e28486886b))) (q (q (w 0xc22499c2d9060d 0x50c121493585b2 0x24e64438268926f 0x1da49dc15f04cd) (w 0x24fe222893d888e 0x18424a0c4a309d9 0x110a16dc2db05ae 0xaa41d1461185f6)) (q (w 0x20424443a3854e 0x184427749439072 0x23a4149461189da 0xc6c19082b291d3) (w 0x134c169813c928b 0x4f426a494789a2 0x251c1e083550552 0xd561f78460827b)))) (q (q (q (w 0x1fc418343c18352 0x1b448e47f186be 0x1014238491d83ce 0x252e3ed84f09293) (w 0x2536257828509d9 0xeaa4a7c28b01c9 0x254e2568951910a 0x54c46885d70825)) (q (w 0x255e25784ea92ab 0x23d24acc2d90705 0x104a47ac4f9083e 0x1004159495b82a6) (w 0xe7c14684f292bb 0xedc3c788b8873f 0x225e05988968f1f 0x257e37983710c89))) (q (q (w 0xc924b0c33105f9 0x1d924b1c2a9055a 0x1ec0f2496585b2 0x13ca4b3c21d042e) (w 0x25a615683950886 0xcc4309855b08fd 0x99c0b188868ab7 0x208c366488784ca)) (q (w 0x7fe1ac81fe9047 0xffa1acc4fb098d 0x34352431d863a 0x131e27b884e87ff) (w 0x1af2352c4f910c5 0x13f41e046bd89ee 0x81e15882068783 0x251a0abc0e902ad))))) (q (q (q (q (w 0x40c1cf484f905a 0x1e4e27e8792873f 0x15a2431c4f7113d 0x39c459456989f6) (w 0x12061e58480913f 0x29a34ec4f70d39 0xfe2052c0a5000a 0x77c4a140a789f2)) (q (w 0x229600488a487f3 0x246a441c4fb1105 0x9c43be48b389f6 0x250e04586449237) (w 0xf8a2b4c2810ad1 0xaec1f24947876e 0x25b62e183ba92d7 0x7960f28005104d))) (q (q (w 0x872413c2bb0eb9 0x49442740238046 0x1d741f7877092df 0x25ce2a1811892e3) (w 0x1db21fdc92107f5 0x1d8a490c75907de 0x1bea4bac75507de 0x16fa4b0c38712c2)) (q (w 0x1d3c003800b001a 0x25e616c841692ef 0x120e06c82d90905 0x9924bdc21104c5) (w 0x774258497d80f2 0x25fe19884788963 0x10d621e843509b5 0x136e2ca8139045d)))) (q (q (q (w 0x67a2cac8550b7d 0x3407a497b92f6 0x26061e880070016 0x3ba4c1c1d307fd) (w 0xc5c31b4985801a 0x1dac2488766930f 0x262e0b8854a9313 0x31a4c6c44f00ed)) (q (w 0xfe42a8267007e 0x130a4c7c3b71205 0x113436b499187de 0xa1c4c14993883e) (w 0x9824cac26904ce 0x9a2130c28303a6 0x9c10c499780f2 0x8624ccc1dd045e))) (q (q (w 0x9e01381211306 0xbfa4cdc3710c25 0x17ce308892b0be6 0x1352011c0250045) (w 0x982012c2d1059e 0x171c1f14261818a 0x171e41e847a859f 0x26762f981871255)) (q (w 0x17324cfc53512e5 0x182426345cd8662 0xae426a44c789ee 0x72410542b989a2) (w 0x1826142826489a3 0x26863d385990619 0x3400580070ba1 0x57442a45d18e86))))))) (q (q (q (q (q (q (w 0x3400380f09347 0x8640fd813b134b 0x2bc33549a7843e 0x26ae1db87309353) (w 0x22c24d4c0bd1351 0x112404748b185b2 0x2740458648935b 0x26c60588664935f)) (q (w 0x26ce322808d0dc5 0x3a411c9af1045 0x1c2bc400f8016 0x15e639f800b001a) (w 0x13d22a6c00d0a99 0x13e445c48cb9196 0x26de02c830c936b 0x27410649b98576))) (q (q (w 0x64c01888889377 0x154414949bd832e 0x26fe0d482968aa3 0x83a4e0c2290529) (w 0x16406f49c3838e 0x271e028850e938b 0x133a45bc331116d 0x1d524e4c3d707a6)) (q (w 0xc2c18482bb05b2 0x21840d587049397 0x140427f87688357 0x273e11588a2939b) (w 0x5aa244c1dd0911 0x91220cc3c50832 0x15d41c142458202 0x1b3441187ec8aeb)))) (q (q (q (w 0x15fe13e857e8fdb 0x7bc24f83190bf1 0x210e4218298893f 0x64c0ca80170239) (w 0x46e00d811a93a3 0x2746285853d13a1 0x104a4e9c11307c5 0x2f438d49d58bb2)) (q (w 0x27662bd884493af 0x24124edc0b90a05 0x10aa4eec27309f6 0x14744ec442b8a6e) (w 0x1be413984fb0d9a 0x107c4ea89b48a6f 0xeb41cb8944936b 0x6cc48049d98762))) (q (q (w 0x12341a8833e9203 0x277e084820e867f 0x67a4f0c8231055 0x279602289e38212) (w 0x38612a87d301c1 0x82a4f3c0990a05 0x227445e49e99046 0x27b6114890493d7)) (q (w 0x27be28084490e49 0x27c6466824b11e1 0x27b24f9c43b10d9 0x1924114882313e2) (w 0xd1c25049ed8d9a 0x27c629e850a868f 0x27d61db844f0e41 0x1b8c37c89ef13d9))))) (q (q (q (q (w 0x3561ab80d493db 0x26421abc4a309dd 0x6a444149ef89fa 0x1b8c29b872a93ef) (w 0xf9c16483fc8a6f 0x159c10449f987c6 0x66406b820e8acf 0x27f60a9872293f7)) (q (w 0x142c4edc0b513b5 0x9dc088810b13ff 0x23bc128827513f6 0x13d428d856d0ab2) (w 0x9de04989e684eb 0x544088810b1101 0x54c42e49e78296 0x14444b683b290bb))) (q (q (w 0x21b21d9c1c71102 0xe6e1d783b10736 0x11fa4b6c4450e49 0xee41a3c47b068e) (w 0x142c289853b0bf2 0x306060871a8773 0x741f283ef12d9 0x27ee00a888087cb)) (q (w 0xaa415687810475 0x271e02a89c69403 0x25b2041c08303c1 0xf9410641e18352) (w 0x52c2b285c50766 0xa4c2a8857b02a2 0x1c74386872303c2 0x52e08984ff0d16)))) (q (q (q (w 0x546345870d138d 0x5444268783106d 0x52c0a98551101e 0x1a2c38e81c1038e) (w 0x27f20a5c11309fe 0x546474856703c2 0x13fc0a881c90295 0x17941e0414b8226)) (q (w 0x10c40c987250f06 0x27ea0a8c41d03c2 0x6641068033034a 0x15642b684150326) (w 0x70646884f50bae 0x13c420e81510e46 0x1a2c38e870d0492 0x9bc135811309fe))) (q (q (w 0x52c1388669073a 0x1edc2b684f48297 0x13fc089814b02a3 0x6a422387248297) (w 0x71c2e58292838f 0x1fcc0a5872109fe 0x1acc29b87290df2 0x71e37186cd13da)) (q (w 0x52c390844b0e45 0x52c22587208767 0x27b435987290fe6 0x14dc37186cd0df2) (w 0x1c7438681c08783 0x25520e0c4ff0d16 0x42c285853b020e 0x10741e087230382)))))) (q (q (q (q (q (w 0x1c740e4824909e2 0x1fcc0a584ff0d16 0x1b344f686b30e52 0xe74136826f04d6) (w 0x1b8c0e382710cd2 0x11ea0a5c5370df2 0xc8c45a41c18786 0x54627f81508783)) (q (w 0x23bc03580c10a1d 0x306345870d11e2 0x3da1e1c39d09e1 0x544088810b0182) (w 0x9b40a583b302a6 0x1fcc27f81c704de 0x1b8c345871d0df2 0x14dc4f686b30d9a))) (q (q (w 0x14544f440c18e52 0xe74334410b8ae6 0x446135827106ae 0x14644f3856b0419) (w 0x16441180db01c2 0x1b34345871d0e1a 0x1b32070c11113ae 0x94a0a5c6f91082)) (q (w 0x4440a580e10216 0x38637c86cd13ae 0x1c9c42089d70fd9 0x1acc36686e301c2) (w 0x1be4060853713da 0x3863ed83ac8183 0x42e22583bd07d5 0x1a32088c7ab0329)))) (q (q (q (w 0x9420a8c23f0482 0x6ec34641c782a6 0x27dc35943b3837a 0x14de1db89b487cb) (w 0x4f642781f90279 0x14ee0fe81fb09d9 0x1df22a8c3b708fd 0x123c3c9456584d6)) (q (w 0x102c16984d28acf 0x1842271c4e3095e 0x7de08084af03ee 0x12aa2b5c5cb0f49) (w 0x14cc21741d583aa 0x14ce175842e8957 0x10ba2b9c1a90ef9 0x105c28982eb0bc2))) (q (q (w 0x12bc30845c592b6 0x1e5e1f787968f07 0x23443d5c5d7082d 0x216a3f9c3b70fdb) (w 0x9cc27d851d0af6 0x1eba41bc6f90dc6 0x13fc421484180b2 0x213627f885a9087)) (q (w 0x203a2e5c5cb1085 0x1ea44204843938e 0x21b40a8867e8f53 0x54638f843b087a) (w 0x1e26222893d0f11 0x128c38f8a010d41 0x1cac41b8728909f 0x9543e987ae906f))))) (q (q (q (q (w 0x1c8c0a980bd00b2 0x9cc22484450d66 0x21b42d689448fa7 0x18a407188c70736) (w 0x1f5433488830366 0x113439182d9083e 0x1f4c39284fb0e3e 0x216e43683ac8fab)) (q (w 0x1f4c39287d507c9 0x1be4371872b0e36 0x21410e43e5906e 0x1ca427f85ca8fa7) (w 0xf0e20e83c28b97 0x10422e5c5cb0df1 0x175c13586690786 0x27d4468877d1236))) (q (q (w 0x1c8c280872705b2 0xf142268725109e 0x1ec21e1c71b0892 0x105c2ed855900b2) (w 0xb640a98727076e 0x54439087230f12 0xf940608447088a 0x1ea23eac6e30e36)) (q (w 0x1acc3ea87250a02 0x1be437185cb0786 0x1be21e1c71b07ca 0xe7442b45cb909a) (w 0x9c414786690986 0x15ec2fe85cb04d6 0x1c94390851d07de 0x1b8c1f28449089e)))) (q (q (q (w 0x1be439484ff0786 0x172c3d486b28b97 0x1c6c37c872909fe 0x27941f145cb8dc6) (w 0x104422d84570612 0x16642eb88670292 0x1e9c46887d90fe6 0x140439382d913ea)) (q (w 0x1c9442787210e46 0x11241e2844f089a 0x1eaa22dc1a10e36 0x2104393852b076e) (w 0x54c390878905b2 0x1c94391844702a2 0x116c35981a903c2 0x1b8c38d83c30b96))) (q (q (w 0x5461f286f90182 0x7860a988ad0f61 0x7421e1c3310bcd 0xcc423e41d18bd6) (w 0x116e0b1892687cb 0x7422e5c9090415 0x142a0e8c0eb00e2 0x243404745eb8446)) (q (w 0x1ea60ff84d28f13 0x190a3d5c0590329 0x191a35cc8470d72 0x27123eac84710ca) (w 0x2c4d247f3811a 0x3400580c6906f 0x21363f28612908f 0x1532427c04b0c71)))))))) (q (q (q (q (q (q (q (w 0x3bc10b454d8e96 0x2196027862690af 0x22b633a80b10e69 0x22d627a879910e1) (w 0x10ca474c22109a9 0x54c282491b837e 0x2fe21d80be924f 0x24f608482210439)) (q (w 0xa62126c24d0329 0x162249ec197127a 0x140634955816e 0xa1c49d496d8006) (w 0x1c006800e9277 0x269605e86c6801f 0x1d8a42bc0f310ad 0x147c05048499092))) (q (q (w 0x13fc0d489ce8143 0x15ce28085728a3f 0xf9a4b5c11312d5 0xc428749d78576) (w 0x1a0c115897693cb 0x1c00685bc8d07 0x342dd45bd8016 0x199a4f3c00b000e)) (q (w 0x15bc11e47c78f8e 0x95e0a98256847b 0xb7e05d82df0709 0x3722b7c17d106d) (w 0x3419f49e9815e 0x264437949ed87fe 0x1a424c8c6eb0dde 0x36006800b000e)))) (q (q (q (w 0x279a348c08d0cb1 0xaec3ab49e78e8e 0x36397800c93eb 0x18f2007c62f001d) (w 0x164438462f8fe6 0x22744ac49fb8cf6 0xffc3ff49fd81ba 0x1bd405e873a9403)) (q (w 0x1dac43187669407 0x281e02c8196940b 0x282637a81530ec9 0x2612502ca050ed1) (w 0x1b924c2c00b000e 0x259a505c6650162 0x23ca0f2c8df03ca 0x28363b3875f1312))) (q (q (w 0x283e460877f0cd5 0x16f23dec7bd0329 0x13c31b45bd8cde 0x6ae0c681aa9423) (w 0x240249dc0c51275 0x1ec4be49018a02 0x1e9628087a480f7 0x22421aac4fd06a9)) (q (w 0xf2c1fd4891872a 0x10d6080843487f7 0x262a2a5c0e90a95 0x5fc4d3497d81d2) (w 0x10ae1e6842a9317 0x2202255c3cd0955 0x20b409e40eb81d6 0x12a62548890827b))))) (q (q (q (q (w 0x15f2440c4ff139d 0x28343ab457d89f2 0x23446048918ed2 0xec445083769183) (w 0xb8e171886e9143 0x1e2a371c95f0dc5 0x218c4b8478b86e2 0x3541d649a78f22)) (q (w 0x1dd439d40d5872e 0x19521cbc65b0dea 0xaec39847758fe6 0xd524e7c3630c26) (w 0xc5c2e44a0d883e 0x3ce0ed80f29427 0x24822a4c0010a91 0x19423c8c791134e))) (q (q (w 0x23a4d3c72106e2 0x113c0474a15889a 0x1e463c88a04942f 0x67a241c0b10905) (w 0x2b40b44a0580b6 0x286e05782529433 0x23ba503c559140d 0x239446f48ef82a6)) (q (w 0x2396046865491bf 0x21f60ee887d1129 0x3d607a84b110ad 0x99c13281db01e1) (w 0x287611c865690af 0x215a50fc3310df5 0x1ed437d4a218516 0x544f247b58e06)))) (q (q (q (w 0x8e432549e581ee 0x154619885509447 0x184c1b182bb0eb1 0x289e16c89b6944b) (w 0xbce28e857b05e5 0x215a514c4450e05 0x7e441246af8d5e 0x16a60b785a8904b)) (q (w 0x215e03f80810919 0x2662515c3b712f1 0x10dc45d44b18962 0x22c1064a2d854e) (w 0x28c614086a4945f 0x41407f82431059 0x28ce3a382b28487 0x1daa3eac7d50d91))) (q (q (w 0x256251ac4fd09ee 0x22c32d4a378f9a 0x13dc27c87689473 0x1b4c045864e9477) (w 0x28fe05e8380947b 0x6cc04582290b5d 0x38c37086450c4a 0x1dfc44e8a3e8b5f)) (q (w 0x290604588d6913b 0x233a2bac2d90ae9 0x43c10648cf880e 0x272443c422d845a) (w 0x13e427d870490f3 0x29160d988829487 0x22ba523ca350ee1 0x9c42ba4a4985b2)))))) (q (q (q (q (q (w 0x19e43b188490166 0x1bea2bac24709fe 0x1c12525c73909fe 0x1b22406c80d139a) (w 0x1c124e6c7d511e2 0x13fc38547ad8f5a 0x2412402c8050ee2 0x27ac4fd4a4d8d72)) (q (w 0x291a4f5c67b0eca 0x13c18649fb9476 0x28ee381862705b2 0x291e39d84fb0df5) (w 0x293e20f84f911c1 0x199c02c80b10f79 0x7640ae83fe8f7b 0x188622d862083b3))) (q (q (w 0x76613381d904c9 0x1ecc06180f104c5 0x2a22dc45b0c42 0x2454385400b9276) (w 0x58c07846219486 0x1d5c08986d8922b 0x199c25c87029277 0x28064c08a008973)) (q (w 0x1e8a122c2451331 0x2a01ec455007a 0x7ec2a6400b84c2 0x12b40a184d309de) (w 0x1d2c21d843d0566 0x134e04687e684c3 0x986256826109d5 0x1aac2fd831f01c1)))) (q (q (q (w 0x206c05981e08fcf 0x10420f0c6770de2 0xf7c08683130956 0x65c186830904f6) (w 0x15643e585d90522 0x25642db85b30b0a 0x28440f08267015a 0x5b40be81bb0c6e)) (q (w 0x11c40d0813f0a9a 0x8840fe81ff09ce 0x19dc33f84cf05b2 0xe9c1d484050e6e) (w 0x114c1c387db073a 0x1d6422287610d3e 0x1f9c22486c1088e 0x1d2c38384fb0ede))) (q (q (w 0x6f45088828821b 0x61432b82bb0a9a 0x255c27883670e4e 0x1d6423684690756) (w 0x1dbc22486c1088e 0x6ee086870709f6 0x22144a889f308e1 0xaa41b9826083c3)) (q (w 0x78405f886c83ff 0x4340dd81ff12a2 0x1d2c38384fb0ede 0x4363f084e4817f) (w 0x6ee39584fb0df1 0x1b220ffc93f0d41 0x196a130c6df09f6 0x1c02189c64709f6))))) (q (q (q (q (w 0x1fca1d3c75d09f6 0xf7e2d583a98f32 0x11a63a984fb0dfd 0x24408987ef06c5) (w 0x139602c882888db 0x154e3d88553038d 0x13922d9c82709c9 0xc4c2d984fb125a)) (q (w 0x111c22480430376 0x10e1ba810d06ce 0xeac02189c91109 0xdcc1d540438086) (w 0xdcc267846b0086 0x10e05f8043094a 0x71a086c87508e1 0x1c0c33386e104f2))) (q (q (w 0x13ec25c41c78e16 0x112404789eb00b2 0x1efc5238387088a 0x1d9213cc04308d2) (w 0x28ec16c84e589f6 0x16429787cb061a 0xe9c04782bb0fe6 0xc4c22284470892)) (q (w 0xec413c83a301c6 0x9e60dd8a470086 0x23c52384fb13d5 0xc740de89ec8747) (w 0x136c0df81c6863b 0x166c130851b11be 0xc744328a3b08da 0x133423881a10746)))) (q (q (q (w 0x23c15d84a70992 0x111449f84490d42 0xd9c0dd8a4708d2 0x1efc1898447074e) (w 0x2fc1c3837306ea 0x11a413c886d05f6 0x16cc04741c78086 0x15c4222849a84c3)) (q (w 0x10c05f81c7110a 0x1f941b241c788d2 0x128c1ca81fe84f3 0x133c20287da83ff) (w 0x1c8445486d485f7 0x10c0ff81c6863b 0xaec2bc4043817e 0xb644e587228747))) (q (q (w 0x1cc42e4871a88db 0x129e3d483aa8937 0x15c606d877f1361 0x285a2cdc04d1425) (w 0x21434a45b3937e 0x1ec643b84608f53 0x37a3f2c1b30c6d 0x2405141118222)) (q (w 0x1cc2c447e78006 0x4b40c947ef868a 0x6c096888890eb 0x65c0ca806b006a) (w 0x1e642ac80df01ba 0x9042a6488983da 0xfee09b83fa9153 0xa5a43ac87513a1))))))) (q (q (q (q (q (q (w 0x22262c282991112 0x21c054806701b5 0x16142ac893c80cf 0xbce27f82f2927b) (w 0x265a01fc03f10dd 0x234323495783b6 0x48c0ed80ee932f 0x1c2a077c21d0432)) (q (w 0xcc430a49998922 0x26fe2da89589363 0x1f1a088c1530221 0x23a3e3c0bd0162) (w 0xcc41c249cb9372 0x27ae0fd84ee93a3 0x27b63cc85a50c8d 0x1a324f9c3b70ec5))) (q (q (w 0x19522a2c1510a8a 0x213444c4a118b4a 0x11242238260909b 0xc4c0dd83670c42) (w 0x231c34a862684c3 0x16ac3cc85a50cce 0xd9c0e3808d0c26 0x201443683130376)) (q (w 0x98427d862108d2 0x13943814261948e 0xcc411289328627 0xeac2478a47061e) (w 0x11cc2348335099e 0xedc0dd82bb04c2 0x11141898447074e 0x8964028621038e)))) (q (q (q (w 0xeac1c385cd148d 0xedc11283ed08d6 0x111c22283a70626 0x201431081c70376) (w 0x204434a41bb84c2 0x13fc37041c7809a 0x13fc3b642258de6 0x140438342618e0e)) (q (w 0x287c37c43138ece 0x1c941988734866b 0x1bba19ac3350a02 0x1f0c1c943a78392) (w 0x229c254446986de 0x6ec19383310626 0xdd61ba880c88d7 0x133e3b184ff0e05))) (q (q (w 0x13964bb84ff0d11 0x173632c84ff0c8d 0x28cc28086ff0565 0x1bbc28086e08c43) (w 0x19d428086668f87 0x1bec2808734900b 0x195428086469023 0x1be4280872492ef)) (q (w 0x202640486f89427 0x14fc23a8489126d 0xc9c19a83130946 0x226429588010702) (w 0x20341c381bb1426 0x10ba23ac9771022 0x21b426744898bba 0x2fe05f8260926f))))) (q (q (q (q (w 0x1c0427f886d0eb5 0x17ec3f081ba84c3 0xd321d2c1bb074a 0x244364434d927e) (w 0x24436e493f8c8e 0x24fe49f84ff0cb2 0x238c50fc44704c1 0x24dc1b3888f083a)) (q (w 0x292c404834d017e 0xd4c15682b1088a 0x1f52158c3730376 0xe1c1bf434d8d72) (w 0x168c20e8801111e 0xb641be88e30662 0x6ec13088091496 0x1392130c4cf06ce))) (q (q (w 0xd4e08280ff0206 0x1b2224ec3990939 0x9823eac6dd09fe 0xd4c24e8445088e) (w 0x21b4130c0bf0376 0xdfc401837c893b 0xe1c16c83310e7e 0x1c7c3a1872f088e)) (q (w 0xd9c0dd849d0fc2 0x8a4148449d817e 0x1c0432886d50e3f 0x194c38f86d68e7f) (w 0x237c39f83b71452 0x20f423c847d037e 0x6842d585a30b0a 0x24410e86d48e3f)))) (q (q (q (w 0xdf42bc86510272 0xcc438f8a25010a 0x1f7c148437d8892 0x12aa38fc2290226) (w 0x654208823102ea 0x16142ac85d90522 0x6fc23d85f50be2 0x13c38f86cd11be)) (q (w 0x1a2c16c8129076e 0xecc37c86290e46 0xdf42a286490e42 0x23c22981bb09b2) (w 0x168a0cac1a10892 0x1ccc4e783b70b8e 0x4e410e80850e36 0xabc46f81bf07fe))) (q (q (w 0x253c0dd4291830a 0x164411881286fb 0x6140ca8291011e 0x13240f082e504d6) (w 0x56424784cd055e 0xe6442c84f10892 0x12740dd84470876 0xd9c15880bf04c2)) (q (w 0xecc1be41958576 0x13240f0819502a2 0x10ec42c84f102b2 0xe641d282af0d56) (w 0xac413081bb093a 0x724114831c832b 0x13c4b386eb0daa 0x6f409c863106fa)))))) (q (q (q (q (q (w 0x6542bc87010ca2 0x133404781e1030a 0x216427884490992 0xe6421d81590d56) (w 0x6ec24e82af088e 0x98405f82b1074a 0xac41bb404f888a 0xb4c02784730086)) (q (w 0x1d6c27f8700817f 0x155428a8a2e82b3 0xd343ea8113032e 0x191c0de886502b2) (w 0x2164278818509ca 0x684224808f0376 0xe9405f844708e2 0x65602784730086))) (q (q (w 0x87411280850221 0x111c267819509b6 0x219409f81390342 0x13c40c284e5037a) (w 0x13c42c84730086 0x112404784710376 0x892088c3a5017e 0x237c26d81bf0aa6)) (q (w 0x196209cc08f0342 0x213c09c87d50e3e 0x6f409f811109fe 0x6140ac808f09ca) (w 0x11c422384490342 0x2164278826b017e 0x10c26783a50376 0x287a05fc04f08e6)))) (q (q (q (w 0x20241b388290576 0x11cc02183530cb2 0x2fc21d8059009e 0x24b205fc08f0376) (w 0x20241b38829088e 0x10c05f84ff0c8e 0x23c02c804f08e6 0x26e205fc4450892)) (q (w 0x44616c85a70f96 0x15d423881a10f79 0x24fc44d822502a6 0x4441af8363064e) (w 0x1a842738449011e 0x111c03b81590576 0xb4c52589371012 0x1f6c1cc839d088a))) (q (q (w 0x10c1a980bf070e 0xe94158804f08e6 0x23fa027c3670376 0x13c4068373131a) (w 0x1d5a05fc40d0376 0x186449681118a02 0x13c50983670fe2 0x1c40ab413985b2)) (q (w 0x105c1278175002e 0x238c1f3802f0ab6 0x1d5c48c83b70576 0x17643c687cb0e2a) (w 0x20041c2883d0b4e 0xb6419883610b46 0x11644718700827f 0x113c09c813f0a02))))) (q (q (q (q (w 0xd9c1b085a70f96 0x2fc1898331031a 0x1c0205fc04f1426 0x23405f41118222) (w 0x2fe02789771426 0x13c509808d12ed 0x4e41ef83608273 0x25dc50983670662)) (q (w 0x4e605f808f009e 0xed420883a90bb5 0xc4c44988ff083a 0xe644bb8a130272) (w 0xdd440683730c42 0x23c16c81bb009e 0x2fe0278811017e 0x190409cc0591429))) (q (q (w 0x10dc44983131022 0x284c1b385010ebe 0xdcc310839912ee 0x2fc0dd8375101a) (w 0x1f1c426413f809e 0x13c418986fb011a 0x4fc38184371126 0x25dc3108399017e)) (q (w 0x20341ba83731426 0x6ec26c8367009e 0xe7407183ac809f 0x184c4f685aa817f) (w 0x25dc49684d2827f 0x1a620cac80d0802 0x22ec43c88fb0896 0x202c25181950fb6)))) (q (q (q (w 0x2014058813f0626 0x203402781bb017e 0xb6c184413f8dfe 0xadc3f187cb06c2) (w 0x71c296852f057a 0xc5c0cac04d01be 0x1a1c37e813f0c4e 0x44209fc9970e0a)) (q (w 0x117422583b507c2 0xc4c02b830b11fe 0x258416d835b0e06 0x1f2c1bc8a3f1162) (w 0x14bc3e1880110ce 0x169423a852b0a5a 0xe541618977011a 0x1bfc40683870fb6))) (w 0x4fc38286870dfa 0x13c05f88050162 0x1bd8376 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,68915671624569631903293579),(6,98967590600794),(7,810742502202146832),(17,101167351849095),(18,136903225057464),(19,68915671629080378624761991),(30,1094478076094898315),(31,73148720008337135053914268),(33,136905371951218),(39,1777793),(51,10552798666439797186579),(59,15705358563),(61,103366643605651),(65,950361788171845811),(71,1425454),(80,118477903405421912725274630),(82,1491095),(83,1657393389933232205),(95,139102717714577),(96,12483739734),(103,2271877479334687806636249575604240),(105,14647165200672710262850),(106,959370085461631116),(112,1139536064547455136),(117,2028404386284037923462673126735878),(119,6899911046515867697290),(120,94018043199622),(121,842273747645841542),(122,623996742166607659126263726214),(123,14905419600110310195234),(124,95117554827398),(131,194621209362531),(133,1089998668676251814),(134,72846488539933673860284596),(136,131956831428710),(140,10846928735012546469894),(141,10847144907794660253719),(142,10847144912192706764806),(147,2150183021712667094620374800023562),(151,7302553858654636807934968194465862),(156,1925135),(158,623997044361407791257462661287),(159,8855018169766200926272),(161,136905573990569),(165,12214517817),(168,1523798),(170,2170465435547780508135207559380998),(171,163425616307353245215308726278),(172,136354877939814),(173,10994736881380184383498),(180,19193348113),(181,1053937981860438154),(202,247615514166491101916758720529),(213,131951059410991),(221,2064513),(222,72543703290851200680517696),(224,576524531696156722),(227,43985162911761),(230,11289668611578937106450),(231,11289920813158069854226),(232,282270278373146871828672757766),(234,1139544311555612853),(236,73450656103665879947215002),(241,1103514961828012178),(242,599232499111769452597506064552),(250,9335174031210683580598),(251,9335174029561348661427),(255,1139547611231822045),(259,9335174029561080512725),(269,284756435538809090376894529542),(278,11437526317883373985814),(279,1094477526137757862),(285,626472924366164552817562976456),(286,2434136759790973803798492227059736),(289,16711983286),(290,9150679538086008168583),(294,91276150149420264703877134),(299,11585037213481465954351),(314,21270183481367067735327128900281384994),(315,14351864157160289263626),(316,1292580927314640918),(338,14942313105852063088706),(348,9298280542513306992820),(359,35063091988392191935791142),(365,247615514129579596624601300998),(367,1558304301049856011),(368,12175328519691929477130),(369,8929287110393790283914),(374,183624683593798),(377,9335043359741414219832),(378,8929061901822569136274),(380,1540294300318351379),(381,76473745668184818189050072),(382,12765561280206010277917),(383,1117027414004367540),(393,133057014145138),(396,123616834470152191827386402),(410,131950053318739),(412,12470404365078758055954),(413,12470512451469814947858),(414,12470512453668838203410),(415,133605830836370),(419,921139219441970303187357696050),(422,16644489273),(423,14832787602),(424,133605831123122),(426,13577348635934797389872),(427,1139547611231649980),(428,1441220604597854256),(453,11806492736650255753272),(459,1288168044376326231),(461,1121521665500774557),(463,9335151509361906786461),(464,4722884453457749278807),(465,8486313016408595423303),(467,8855274888140710928435),(476,4125806661722910743014263376384913609589063714),(477,194621209395299),(478,16242262243),(479,157236001693710),(480,132505916383377),(481,111830250545370408986271794),(482,1859759),(498,13651113095329869389874),(508,1099011912359174291),(509,297137347494716231541116469282),(510,13282196226605859799080),(511,1026919683100868776),(517,1080992019110232232),(524,124806113878154),(525,139104597278893),(531,282280554205729115229634494482),(533,277331515939561726010775109666),(534,2515288693821595256373964144181282),(535,13429788193594314162220),(537,576493741612089370),(538,9335169527061702738093),(543,157233853972505),(544,1139531665762648237),(545,1080994218401956012),(554,1094478076094898330),(557,8965964399368870273158),(563,116009685147786),(564,20605062405910310313730373769880633369),(565,4949502224333189880500564592877651),(566,100953940049925979601723406),(576,2454431560583041301546289728946210),(577,3948013103322346209294),(580,14315231909132372639788),(589,1504328725419393038),(591,19940793260981850140194676532354359330),(592,13724936103172250435636),(595,9187568538578396356792),(596,9335147007963584700620),(597,307042983687456028022492430370),(600,76171477315281164759916679),(601,1135043461982617789),(602,62127104802833),(603,1117027414004408500),(604,8633778838621582262286),(610,918844286824349742),(611,563016481593065532),(615,136355146375274),(616,11437499272096421175318),(623,1094477525197996179),(625,626472924366146514227314466984),(628,113643749955257344492838937),(634,3539072),(641,14351864145614343323654),(642,576493741612023834),(643,14499438098204019736582),(644,14647012050793696149510),(645,14315123789751604543522),(646,2312442300355490579888528234397714),(647,14942159955973048975366),(648,15089733908562725388294),(649,15089887040847405711394),(650,3449143),(651,1139539913106481325),(652,3514655),(653,3547451),(654,3383424),(655,544997681681326127),(657,3514649),(658,3547417),(659,3547421),(660,3383583),(664,8590319642),(665,13429788193594314154028),(666,14499591230488700059682),(667,4612203994514123972650),(668,14794739135668052885538),(669,139104060121269),(670,3186983),(671,1139547611231617208),(672,3186987),(674,9335174018562071527510),(675,8929070911221921120426),(676,1338782651207984607975840436797446),(677,247605539200129040543652315146),(678,1089970077414260850),(679,3350827),(680,111829881547431942942285874),(683,4722830383871055749134),(684,3547439),(687,3186995),(690,103912439291952),(691,1103448436743397464),(692,4612208486566060294173),(693,576522879072927791),(694,3547447),(695,1026919682966642856),(696,1288131758479073302),(697,62126769537071),(699,576524531696156754),(700,1035926881885814886),(702,563012083009585200),(703,123617277192009961460531234),(704,139104059564125),(705,1292603466162044976),(706,3547457),(707,3318099),(708,2028448957264014187361744988487686),(709,11806479192865622130736),(710,13872496542763753201752),(711,15052993570294320398402),(714,74960337634145321691955320),(715,2744448),(716,3514703),(717,1504264404861640721),(718,1089951383434608754),(720,3383639),(722,1288079527045734425),(724,2312442299146564760276648040136722),(726,131955892592797),(727,56220991170807508924579895),(729,11806956609064363630652),(730,3514715),(733,1080944184179867760),(734,810742502202245148),(735,1116972981198831736),(738,33067857343278268256500813882572209388418291269666),(740,1504258906229702670),(741,93698687838109396166205462),(742,16644055064),(744,1053941280395296874),(747,3416427),(748,3481963),(753,10402922518),(755,13651153631026661179442),(756,3022976),(757,960671696029278924051612762146),(758,1117021357562339383),(759,3449203),(761,626472622208523650349258932396),(765,1139543212178481361),(767,3449209),(768,1396163716999209010),(769,122408203798455938494070850),(770,4722776358269995270214),(772,1139513522210095258),(773,8590114833),(774,247615514018863101733507317766),(775,1540279456911474713),(776,9335151511563211866284),(777,12618090910408166268950),(778,576511335945879578),(779,28723617905),(780,12322906983029065572432),(783,4722848424660730306640),(791,1288115261173784604),(815,4722911480553876947000),(816,1139547609419415733),(830,2150183023526277184971203076702218),(831,1139547611097399480),(833,74960116241692341310070841),(836,98967590600768),(838,98967590600790),(840,136347495620631),(842,19193315345),(844,9335151511563212128460),(846,37783396497502685851615297),(848,134156727894228),(850,14020088508102268911676),(852,1135006073687965820),(854,9335174027911947329752),(855,6936818045462168944774),(856,9335151512112900833489),(859,1360181098931675150),(860,136351656190009),(861,1085464828586500252),(862,1441220608355999797),(865,117269494144196338226946082),(866,14942272563556993163270),(881,136351924822074),(953,1080930438539124793),(954,1288161442340200495),(955,9150233644884560453681),(956,1288079527045947421),(957,21542158358),(958,70373106745392),(959,157236270161942),(960,133605831188693),(961,76473745650166568704188588),(962,563008783400542222),(963,126456320278555),(964,11677990934),(965,4722911482202070384665),(966,3481959),(967,4722884455657577693222),(968,5111781311528574055189794104475704),(969,544999334170386520),(970,100617260548153),(971,4722911480553876881456),(972,3547423),(973,70374851567630),(974,11142297321521979711530),(975,103366642720795),(976,103366643761179),(977,1094478076094898346),(978,1441214007528063023),(979,3506304),(980,19194372113),(981,166029477404714),(982,1080949679992578107),(983,157236270161934),(984,911199132516133065542171721776),(985,1094477525801844870),(986,1558374119434092570),(987,11437526296992653131814),(988,12765664871794137030715),(989,11806492703664504242205),(991,125359158263965),(992,139104596893867),(994,1139547611231568050),(995,851248505401376795),(996,1121530463808848073),(997,3481935),(998,2842752),(999,132505648308384),(1000,3416379),(1001,101167352037399),(1003,1026939476256555165),(1004,3440768),(1005,139103523545288),(1006,3481903),(1008,16980418780),(1009,3449175),(1010,8928872712701510950961),(1011,1237131),(1012,576519582350270546),(1013,13429788193594314203180),(1014,576519582752784426),(1015,16617236416925606785221221818539524102),(1017,157236001628185),(1018,3416445),(1019,1292583126337929242),(1020,16980418748),(1021,133606032556210),(1022,846779546229497995),(1023,1139547611231699122),(1024,3416411),(1026,131951865372700),(1027,11806492703664504217625),(1028,16644055126),(1029,1139547611231748312),(1030,16644964481),(1031,122105197422654854925770786),(1032,16107184218),(1034,1089997560506671187),(1035,1134992872366907451),(1036,8486340029205837258813),(1037,8929061886975671803965),(1038,133046746112064),(1039,139104597410005),(1040,13208413754460270542886),(1041,1490967),(1042,139102986346675),(1043,1135033558256771143),(1045,8590114830),(1046,16711983288),(1047,3481969),(1048,103366643761203),(1049,136355885293768),(1050,102816753819802),(1051,1026919682631098536),(1052,1094478076094660755),(1053,2028404384168011861222355525255174),(1054,3416435),(1055,11142315338119445266446),(1056,157236270161967),(1057,2028404388097315963414624241598479),(1058,11806492715209779019831),(1059,8412526040113757782171),(1060,9150639005139001606187),(1061,1558314197728321565),(1064,13208332681418425950255),(1065,139102986313901),(1066,103366643761299),(1067,133605830647955),(1069,1121521666306441376),(1070,4722848401019082522671),(1071,134156727500975),(1072,1080943079768596527),(1073,563016481593032760),(1075,3449191),(1076,702630265642000443),(1077,1103507267595632840),(1078,136904500256972),(1079,1090000867967975594),(1080,157236269916174),(1081,1053968764360220736),(1082,411078048925822023393198867443441444667426),(1083,136903694680169),(1084,9187577558973267247304),(1085,1914089222441615402),(1086,73450729886136376067539078),(1087,8486326530506415587462),(1088,66524816007216),(1089,68723839295536),(1090,132506453704913),(1091,6936818041062713122950),(1092,8782600301256811104263360223657998),(1093,1094477526070542490),(1094,14765596832),(1095,9335169527061367455961),(1096,7505115550093248009750285254524978),(1097,1139547611231781084),(1098,1094477526070509718),(1099,4722780864068108902429),(1100,157236001456153),(1101,1094498968359362743),(1102,414381199000559638),(1103,2089335797133173826439968242941962),(1104,136353402126496),(1105,70373106712624),(1106,8929066404873044705419),(1107,1099011915513651410),(1108,75264561328408890006929522),(1109,1441220604597829661),(1110,131951865233435),(1111,13356005721448725102666),(1113,562985691509047338),(1114,70374851321870),(1115,111829918476942290041921591),(1116,3473536),(1118,1558304301117038621),(1119,134702725243050),(1120,1288077326143430681),(1121,1099011914909311159),(1122,1878064824006098994),(1123,13758603409),(1124,1396217593001820182),(1125,576487143736950822),(1126,8590147606),(1127,1121528812863414441),(1128,3408000),(1129,2292159900726768337505962799939599),(1130,576529479565672508),(1131,70374851567638),(1132,2312442300053332916468614301057042),(1133,576517383058546710),(1134,12507189738243388162054),(1136,576529479565672540),(1138,131948912238615),(1139,11437499272096421175334),(1140,136904768684089),(1141,3514711),(1142,1540287703315832914),(1143,4722848400468722704410),(1144,576491542320398358),(1145,13651113095330943262770),(1146,563012083009781840),(1147,576529476142694429),(1148,157236001693722),(1149,15906570445),(1150,9187577559523492856024),(1151,1139547611231699156),(1152,1657386792259166225),(1153,13208413754460270772294),(1154,70373106745400),(1155,1292583676697788442),(1156,103366642786331),(1157,10134487066),(1158,8590319638),(1159,3039579),(1160,13355960682703672369243),(1161,1080966175620202523),(1162,842269349062525062),(1163,114852675792886373922201692),(1165,806214706070511642),(1166,1378133375638200343),(1167,1630361895557636173),(1168,9150675058121249792105),(1169,1089975025887764626),(1170,8929066404872709161106),(1171,4722848401019082498074),(1172,1058449279075721355),(1173,9335169527061367193780),(1174,15435620416),(1175,76473487157030168680571050),(1176,9335151508261589835914),(1177,1504261105521393734),(1178,1504261105521393678),(1180,6899847980176555196550),(1181,8855473083357954695207),(1182,1072111387911986405949902807054),(1184,1139547611231781052),(1185,102258474147863),(1186,125358554357905),(1187,13208386729564038815782),(1188,9187564045973885362352),(1189,1139540463399272636),(1190,1139547610761617589),(1192,1085492869287575764),(1193,76473745672688417816412376),(1194,16617195854582279560451134473835200518),(1195,842273747041968275),(1196,1558304301117038618),(1197,13355929156955920621615),(1198,9187528014429429596364),(1199,1116994968142667834),(1201,131955691233424),(1202,1135035757280059467),(1204,76473561182725833286451372),(1205,13208337187767973240879),(1206,10470252679),(1207,75264635363083714307678375),(1208,9298276032309361516649),(1209,14462490573459618586630),(1210,9150639029324163661929),(1211,16107184152),(1212,1630361895557619754),(1213,465521978879489530049099808910),(1214,247606446115881703097323814922),(1215,13651113095330339184727),(1216,124806650757288),(1217,8412557571359201657000),(1218,1026919682631073959),(1219,1089950282312196177),(1220,9298249016208954138736),(1221,68915745411550324989280394),(1223,108203325485551235583762502),(1224,7626800101776549144912080545464376),(1225,6715403041492127555638),(1226,68915671624569631903293594),(1227,5838995479),(1228,1134973634403524672),(1229,103367622207080622914215958),(1230,626472622208523650349258932401),(1231,2028374673607142817089751238328326),(1232,70373710807054),(1233,846779546028318867),(1234,837769592356388891),(1235,126451958202457),(1236,10469466139),(1237,1035891143395270746),(1238,1974318),(1239,450583),(1240,4722884447410435317786),(1241,12482723863),(1242,563012083009732650),(1243,183623408468015),(1244,1504258906229653551),(1245,1396163716999208998),(1246,3367548648892260790728930442054176270729756678),(1247,1932103070188789786),(1248,11806492703664571342873),(1249,11437247068317056942099),(1250,19193520150),(1251,14942159963120948363279),(1252,16711983320),(1253,1504297939966287946),(1254,9150404786065158586390),(1255,12618608837559453409302),(1256,12765664862997775466522),(1257,13208337187768711438383),(1258,1914089222441812010),(1259,1612345298024849446),(1260,1026939473034977425),(1261,14351864159359312551942),(1262,68723839295544),(1263,1396207697397170198),(1264,12214861838),(1265,792729753094307879),(1266,16616688715104353277841031299877453839),(1267,1080962878159519856),(1268,157234122432526),(1269,1139544860908789941),(1271,13872496542763753201720),(1272,10884029392041627942946),(1273,9150638968851158327395),(1274,1080990361923018823),(1275,563012080190840879),(1276,891425031574052344718489354278),(1277,138555110064257),(1278,481935743770640398),(1279,2028404386283927211470834052063238),(1280,76473745663674068514472104),(1281,138550948364315),(1282,6494042137350181625995),(1283,238047489024038),(1284,9298212957725321977899),(1285,102265050841115),(1286,111225787635561995961163824),(1287,157240632238102),(1288,10552618535651191218205),(1289,16107184214),(1290,1925166),(1291,1892398),(1292,19194404881),(1293,1414163272303001629),(1294,1089937637928083513),(1296,76471457997153916479946886),(1297,66526493810745),(1299,1504261105521311791),(1301,13355960682153648021546),(1302,1139544861915775181),(1304,114852565058373786924490781),(1306,138554572284025),(1307,576519582350270490),(1308,138546787049495),(1310,15369420823),(1311,1558296054712647739),(1312,576510784042360857),(1314,563012080190840849),(1316,13356005721448725102683),(1317,16644055130),(1318,1116992771736477756),(1319,563013732679901276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526260,get4 s2526260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1724381844b0221 0x2341d5830f0906 0x25dc2d2852f0f96 0x13c05f8805037a) (w 0x113c10341e18376 0x25140f08059011e 0x13c0dd81bd0756 0x3920dec6ff101a)) (q (w 0x13c1d681bd0192 0x16e41c9838083c3 0xb5c30680d3016e 0x89640087cb0612) (w 0x14ac297835b057a 0xdbc1b580df038e 0x13640f08977011a 0x1bdc34386fd0376))) (q (q (w 0x1343828317027e 0x241a0f0c1bd0c4e 0x2c425a887106b6 0x7841c3839d100a) (w 0x4fc0de8627009a 0x204450987050376 0x6f60e4820e827f 0x8920f0c90f116d)) (q (w 0x14ac297835b06d6 0x1340648695032a 0x6ec26c80e5011a 0xc3c3a287150d36) (w 0x204402783ad0756 0x18d415b82bd12ee 0x1d7a0cac13f0a02 0x20041c282d90896)))) (q (q (q (w 0x12b423585a50a56 0xc6c4a28805115a 0xaec0888195017e 0x14043a3880d0376) (w 0x204402783ab027e 0x9e42d2419592ee 0x12b4103846b011a 0x2fc18d8945100a)) (q (w 0x13c1d5880d0376 0x18d404681c6844b 0x14043a38195044a 0x13c1d5830f027e) (w 0x140439289771022 0xa340724195827e 0x4441da812e838f 0x128c45384850ba6))) (q (q (w 0xb5c18982a5057a 0xc9c19a832905b6 0x22f41c083830ebe 0x14ac296880110ce) (w 0x12ec50988ad1422 0x1d1438a869b101a 0x1d1c3ed82c3070e 0x2014408813f0a02)) (q (w 0x4460dd8195073a 0x382086c4e70219 0x132c08640e18f9e 0x272433f888512a2) (w 0x6ec25684af009e 0x4be256881e821b 0x4bc27583d712a1 0x11f44878380825f))))) (q (q (q (q (w 0x173209fc1bf015a 0x5620cac0df011a 0x14bc3e585c9088e 0x2024088830f032a) (w 0x896222811082b3 0x12e445e84ff0cf1 0x14ac4008225099e 0xe1c1ce8a4b032a)) (q (w 0x6ec02781590756 0x1644d641599012 0x5660888159032b 0x11c20cac1950221) (w 0x18bc33442258d5a 0x233c0868142849f 0x436027811102b2 0x2544112839d0d75))) (q (q (w 0xaa4202831f0f9e 0x6ec0818159009e 0x71c0dd42618222 0xeac0888323075a) (w 0x254c27941c7809e 0x40c0ac804f038e 0x1f6c0dd8111087a 0x71e08181bb04c2)) (q (w 0x221420286bb0449 0x5641ca839d0fb6 0x13c088810301c2 0xe7c07242258376) (w 0xeac15484ad0646 0x135a072c22512a2 0x11bc2e884af13d6 0x4be1d5812f0862)))) (q (q (q (w 0x11142e8853b0cfd 0x139c3e482b2844b 0xe6411283d504c3 0x2542097c12f072a) (w 0x89621d83d504c2 0x564256839511f9 0x8940dd804f0222 0x6ec027811102b2)) (q (w 0xdfc2c08478844b 0xc342c98801107a 0xcc416c83b70576 0x2f43fb87ae84c3) (w 0x15e44a686ea84f3 0xcc41c38544851b 0xa3405e827913fa 0x10c09782d9088e))) (q (q (w 0x8940ca810d038e 0x6ec027811102b2 0x984123815084f3 0x71c097822504f2) (w 0x6540888043021a 0xa360dd804f02b2 0x1f2c1d5830f0611 0x3744fe852f070e)) (q (w 0x9842a2429185b2 0x71c097822504f2 0x6540888043021a 0x10e0dd804f02b2) (w 0x9862de894d0cc9 0x2c4130839d0085 0x4bc112828d0522 0x65402781bb038e)))))) (q (q (q (q (q (w 0x10e0888159021a 0x13bc0fd86b109ad 0x12bc17d84af0756 0x444021872f02b2) (w 0x392097c1bb009e 0x384097800d087a 0x56408680430e5e 0x3602781bb0222)) (q (w 0x88445140439146 0x3861988380809f 0xd92072c00d1055 0x15c4372410d8662) (w 0x9ac14a4111941e 0x56602280dc825f 0x118a0cac3710c1d 0x23ac1b241bb8366))) (q (q (w 0x8961448440838f 0x2342130c00d0f4d 0xa364008279801a 0x1d82148c00d0a61) (w 0xa964ac87231362 0x2342158c46d0611 0xb5e19882d3918a 0xe241c282df12a9)) (q (w 0xaf415b8801071a 0xb6430288d10fd2 0xf3c1e48576856f 0x3a40768416857b) (w 0xaf414d82b685b7 0x175c16d83310c0a 0xd9215bc2d911a2 0x3661c280d9060a)))) (q (q (q (w 0x235215ec87b1171 0x15aa16dc41f09f2 0x1b428642df8a02 0x82410681e905cb) (w 0x6b42c2856d052a 0xbee45184f50362 0x2112182c1e90a19 0x15ec37c86cd04d6)) (q (w 0x4043c14309801a 0x208c2e5843e8617 0x52c32480c10d9a 0x13d428c856d0612) (w 0x3428e800d0f4e 0x52e10189f88183 0x13d2101c2d90579 0x344f042bd801a))) (q (q (w 0xc4e40e87b48613 0xc400a814f1075 0x146446680dd04aa 0x95646887d10f4e) (w 0xc5618a83110b1d 0xc6e05982710a09 0x4c0bb81f11075 0xa6403380a90266)) (q (w 0x2382033c0df0156 0xcc439241338922 0x1f641db85ef08fe 0x113439a800d0ebe) (w 0x98c3d181bf0ece 0x1c920bbc1250eae 0x1c143b482390f16 0x1844185848f001a))))) (q (q (q (q (w 0x5940ae88370caa 0x5de08f874702ee 0x5dc142828913cd 0x7ec10c4177823e) (w 0x47c3a3898313ce 0x86411088f68617 0x340bb876b04b6 0xc2c14386750e0a)) (q (w 0x6fc09e8890850f 0x161414a82210432 0x9ac3ec84f50bde 0x1c14143888b089a) (w 0x494185817f001a 0x48c357428782ee 0x26c4392430b850e 0xc7409e89fa863b))) (q (q (w 0x31439a8675071e 0x1dac03f82110b76 0x1d9c091830b015a 0x5dc14387a3024a) (w 0x30c06285ba80ff 0x98c0ae807e824b 0x15a203fc28702ba 0x1c141fc87691312)) (q (w 0x1dac11081fd047e 0x1cd41c780ef0cea 0x260c4f387fd0b76 0x1dac08f874700fe) (w 0x49433a828702ee 0x87403fc1230616 0x5de0068294824b 0x88428e857b0e0a)))) (q (q (q (w 0xa1e092800d04d6 0xb6439285b513a1 0x1d7c05687350f4e 0x22543b3844d0d5e) (w 0x34143807f0006 0x1f642f78890850f 0xbac255430b933a 0x74c09785f2863b)) (q (w 0x15ec09282210e0a 0x1f642f788910a3a 0x2254226844f001a 0x67a097c1bf00fe) (w 0x99c18580ad02b2 0x2244097815d0512 0x1e9c3ec85190bde 0x1fc44a844f089a))) (q (q (w 0x4be00681d3037e 0x1741338a190c69 0x68414a819f04d6 0x16143d385191146) (w 0x884382800d09ea 0x4bc12089e702ba 0x76c2dd81d3024a 0x1fc10f807f050e)) (q (w 0x19e033829480ff 0xbc29185190af6 0x20ac3d3851d119a 0x343a2869b0e2a) (w 0xdc439241258e0a 0x1fc1108085024a 0x279a097c6550ed2 0x4be097823f0482))))))) (q (q (q (q (q (q (w 0x9ac056877b0529 0x884042826304d2 0x4bc0ae807f0426 0x2332097c705001a) (w 0xc2e0568287801a 0xdc438282390249 0x1da404286550e4a 0x21dc1f0412580fe)) (q (w 0x1f6446d886706ce 0x123218fc2bb076e 0x1d9c0ee822f08ce 0x113c1e28757063e) (w 0x494097807f010a 0x113400687250ebe 0x4943f3807e824b 0x1d941c7867280ff))) (q (q (w 0x1bcc11586e0824b 0x8be1df86da825f 0xca639a80bd0ddd 0x1c4a0c9c1a90325) (w 0xa8614e82a10822 0xcd645182290cad 0x89c13789ff01b9 0x1df43cc80990446)) (q (w 0x3427a882b1146 0x94c136850a86a7 0x17aa1adc0d704ee 0xd6c46688f113b6) (w 0x3427a851b01d6 0x89c029805701d7 0xa5c14c835304de 0xd4e006851d0af6)))) (q (q (q (w 0x7021adc0c704cd 0x3430541c1876e 0xdbe2f1826686bf 0x24321bac00d0f11) (w 0x1f1c37d4377801a 0x231c071885a86f3 0x6141b7437d8f7e 0x2140a080070ade)) (q (w 0xae4079800d105a 0xdbe0e9821303ba 0x3dc23e80730a1d 0x137411a883d005e) (w 0x9e4466882b04fa 0x1c0c329877d1146 0x10a43b086970e26 0xe2600683cd083e))) (q (q (w 0x11821c6c00d0bd1 0x1c6a1c4c00d0712 0x18c07186690162 0xcc439940638c52) (w 0xc0c20a83650ec2 0x1e240cf81490602 0x2334415805f00c6 0x1f643f182790bae)) (q (w 0x3422f830f001a 0x18e15d810c80bf 0x23c22787550e66 0x1d8439187030352) (w 0x1f643f1805f083e 0x17e1c6800d0712 0x21403f890d0d7d 0x6040b5410d801a))))) (q (q (q (q (w 0x18ec187826700c2 0x15cc025846504d6 0x1d72030c08f0352 0x2b4030844f063e) (w 0x1c2c3b288cd1056 0x43402f876f0e56 0x85404281bf071a 0x3401080230022)) (q (w 0x77415c83ed01e6 0x17e1b781d30426 0x1c3ed82250475 0x18608584030802) (w 0x1e82085c3990449 0x13240a388cd0336 0xe6430884f111f6 0x1df41bc410d8216))) (q (q (w 0x9640cf81a1119a 0x42c1ff810d04d6 0xd6a086c4d9001a 0x129c003839d02ba) (w 0xacc01284090756 0x43443684d5040e 0x77402f806108a2 0x85404281d303b6)) (q (w 0x20b401480210046 0xdd2010c0f30426 0x860428021089a 0x84042844906e9) (w 0x1cdc47987328043 0x1b02011c47d0662 0xa63b387070ae6 0x76c01080030145)))) (q (q (q (w 0xfe0b3803e80bf 0x1be2030c15f0315 0x862051c6470fe6 0x23a086c0851236) (w 0xb2c1fd4147836e 0x4ec41a883682bf 0x5ae43684d482cf 0x23320c0c08d1139)) (q (w 0x17c10e410d821a 0x255c0bf807a8317 0x59c4c087fa80f7 0x4ec0ee888b02fe) (w 0x106444d413b83f6 0x244ab807d00f6 0x87c09d845480f7 0x21f209dc1dd0432))) (q (q (w 0x4ec42b83c507d2 0x774002807b043e 0x59e2c1889880f7 0x1bea0bfc00d1215) (w 0x1c0437c87070aa2 0x704383419b8e06 0x70600687030e02 0x85a109c101125d)) (q (w 0x896120818b8316 0x8a432941218242 0xae625184848567 0xe2a156c2ad0951) (w 0xabc51642cb89f6 0xc0e3fc894a8603 0x1e5a093c0e9024d 0x14042d9431f89fa)))))) (q (q (q (q (q (w 0xdbe14f87ee86b7 0xfa1bac00d1399 0x28d43c8403f9252 0xe2e00682968713) (w 0x4ca1c6c4fd0cbd 0x8fc271413389ee 0xe2625d83888727 0xe7e017801703a1)) (q (w 0xbf2158c2b10935 0x234419883871002 0x19ac460864a85fb 0xea608f808e874b) (w 0x21b21d6c19f08a1 0x166415843b38206 0x21407243df84c2 0x20f4011881487cf))) (q (q (w 0x1464130402385a6 0x191411c86f287d3 0xfee145845a87f3 0x1cea201c0b10cc5) (w 0x4bc363441992ca 0x1c141158768825f 0x62444944298db2 0x8ac165418986ae)) (q (w 0x10de04586468863 0x205c33282810de9 0x1b540488650887f 0x49a220c8ed06c2) (w 0x94c128803502de 0xe6c190837c88ab 0x2fc446886a86fb 0x40c4ae4459873a)))) (q (q (q (w 0x116e4298399072a 0xe1c16c828d06fd 0x11761988853051b 0x1bb2233c00d1361) (w 0x119c05680b304ce 0xe740be845d0ce6 0x11764298387030a 0x13b42a384cb0315)) (q (w 0xf8c08483a50dca 0x13d445c87990f1a 0xfb40be8101001a 0xe740c281871282) (w 0x1ccc22d8731076e 0x22e21d2c85308ba 0x6dc4e5445d801a 0x11743e58619130e))) (q (q (w 0x1d8439b876705b2 0x6140c389410eb2 0x116c3ed8405074a 0xb3a0dbc10310a6) (w 0x98c0c581bf0212 0x13b41db848f0996 0x54439087230182 0x116c0db872707da)) (q (w 0x6140c3894102fa 0x1b1c0068896836f 0x173a167c6630d9e 0xe96089896b140e) (w 0x205437581e106fd 0x78616783a50e62 0x7843ac83a50db5 0xfc0f28151011e))))) (q (q (q (q (w 0x1f6c200844d05c6 0x13b416a848f0996 0x6841f681b710de 0x5f408180fb0202) (w 0x25041cc839d070e 0x6de4298185030e 0x1c1c006804f09a9 0x6140c389410342)) (q (w 0x60431e404f836e 0xe741c3866b0662 0x228c37d418190a6 0x1354110818105fa) (w 0x13c0db81a1001a 0x340b3418190a6 0x192c13380ad0df6 0x6140be81a10dca))) (q (q (w 0x59e0db84d50442 0xa641f288310dc1 0x16dc2d885850bde 0x59c19880b10702) (w 0x123c1c3817d0342 0x6140c3885309da 0x6dc26a8221001a 0x98c198813e82cf)) (q (w 0x59c332866b04ce 0x123c1ce838702fa 0x6140c3885309da 0x1be2027c04f0302) (w 0x13c26a82210086 0x263a027c1b70342 0x19bc3ed413f8576 0x26a45054167873a)))) (q (q (q (w 0x164438824e82fb 0x61620087da8303 0x1c1a0a1c4a30285 0x1f3418941b7943a) (w 0xaec48141e1801a 0x1b3a0f2c7310e72 0x240431b424f934a 0x2222167c7070ece)) (q (w 0x1d1438a800d0356 0x1c9216ac7050d36 0x26ac39942fd8eea 0x79638d873703ca) (w 0xa9c15482ff0d31 0x1c8c16b8760854f 0x13a432542a98406 0x3438d86fb0e72))) (q (q (w 0xc4e3f9864685af 0xeb20ddc3170375 0x37410883eb008a 0xeac01282cd05a2) (w 0x14641de823b10da 0x42c081800d0f4e 0x2b421e81870a2e 0x13c40c1826304ce)) (q (w 0x15443ab423b8512 0x1c943b387350ebe 0xb462d6896c859b 0x1464262818105ad) (w 0x343ec85ff0f4e 0xcdc0ab82a88303 0x248402b82d305ae 0x113c03f845f01ba)))))))) (q (q (q (q (q (q (q (w 0x20bc1508181031a 0x22e42eb85190bfe 0x2c13c87a70fb2 0x3ec16880f9005a) (w 0x91c006816d0206 0x215420e848f0216 0x99c0568263037e 0x10f428b82a70306)) (q (w 0xc3c17f828909e2 0x106c11d84b70756 0xfc171400b8202 0xa24085843902c2) (w 0x21b40278060807f 0xa2408581030072 0x268c0ae8267018e 0xa24080892b08a2))) (q (q (w 0xe601f800b073a 0x1861338855018d 0x1ccc38d813f0e61 0xa940f240c78e72) (w 0x9e43ec880110ce 0x1fc0cf897b12de 0x2b41c3800d08a2 0x60c03082670076)) (q (w 0xfc01c84e7030e 0xe6144800b073a 0xcc44d8890905a5 0x123c00683870512) (w 0x15ac359403b8016 0x88401d86f90e4a 0xbfc436840109aa 0x113c1ca810b0202)))) (q (q (q (w 0x40c3ed800d0072 0x28dc391403b8016 0x99c05689b1001a 0xe1c144803b0f82) (w 0xee005800d007e 0x1f7443a879f12b1 0x9ec45c88a30b6a 0x1d8401481a904c2)) (q (w 0x1c1c3b386770d82 0x5b401d87490d3e 0xe741c382890402 0xfc01c844f07b2) (w 0x192a014c00d0016 0x1ad413085190fe6 0xe422780290e36 0x1f6c44289488053))) (q (q (w 0x10f41d9804f072a 0x40c0058029086a 0x912005c2890216 0x1ec0c180f11282) (w 0xa2400587a3007a 0xa611c86668017 0x5cc03481eb11b1 0x3340658295052e)) (q (w 0x18f201cc5270b0a 0x25c4e140298052 0xb9c17784108077 0x4dc09683e2807b) (w 0x27240fd8a00807f 0x13e1ab853f0286 0x18637683b70dd5 0xff2034c1530f39))))) (q (q (q (q (w 0x62402740978baa 0xd415f8588809f 0xb1419b832d12f2 0xedc4ac830d007a) (w 0x1f2c16c89350fd2 0x1e9c2da88b90bb2 0x33644c86468197 0x2222078c41f0eb9)) (q (w 0x194a025c1a70096 0x1c7207cc7231132 0xf24396874912fe 0xf0c31d40fb879e) (w 0x2342085c62b0c72 0x28343b040238046 0x4b63ac876d0ede 0x1952025c04b09e9))) (q (q (w 0x4ea09bc3291132 0x226c19f808100fa 0xdc4334407d83ba 0x19e4014863d10c6) (w 0x18cc0d987028103 0x3b44bc8696827f 0x1244ed414381d2 0x25a2024c0df01b6)) (q (w 0x251422c80d50082 0x1061ce83af118e 0x18dc18781b30af9 0x3563a5837d0736) (w 0x58607187e50e0d 0x236a0b9c80713fd 0x8d44514181811a 0x3428e4183834a)))) (q (q (q (w 0x1e643f98726830f 0x1b0432b800d09ea 0x233403783848313 0x7963d385b5016e) (w 0x7c4009824b03a1 0x2a4055820b005e 0x14942b6822f11f2 0x1b6c04e87170f32)) (q (w 0x11340c4401386e2 0x2ae177842c8153 0x22c466824b0415 0xc2a0f5c4f50ada) (w 0x281416741f1810a 0x14743be85e50342 0x9ac00687071242 0x99c3b3805f042a))) (q (q (w 0x112422788a504d2 0x7c60f8818902c6 0x7c42ce80791271 0x1df409481b483f7) (w 0x1c1c2a6841f084a 0x19dc14582830ede 0x15c36280b10aba 0x1a7c415860b01b6)) (q (w 0x9ac0c4818d0e2e 0x1cdc10187a70a32 0x5240548761010a 0x62444381fb02ba) (w 0x7c42ce8079001a 0x37c1cf80da80f3 0x842f941b58e2e 0x57449881e303f2)))))) (q (q (q (q (q (w 0x7c6224826504ce 0x8e436d81210ed9 0xa2448289c10a9a 0x195c0f8826b050a) (w 0x15ec00280030312 0x21446680ad0a3a 0x2a403c800d0e0e 0x107c101873683e3)) (q (w 0x9a20fcc7610ede 0x7e40a489250042 0x233405680050006 0x2a403c8085001a) (w 0x624224876703e2 0xc641a483148007 0x28741c488f50d3a 0x1db409689210d7a))) (q (q (w 0x113c3b3841f0006 0x17940f8876f0892 0x34383851d0af6 0x1c5c34f80a90ec2) (w 0x102001c1890e92 0x86229874b02c2 0x1e60ae800b0425 0x260c2f9811f0449)) (q (w 0x47e3088263117e 0x17ca0b0c0ef0311 0x58c0b081fd1152 0x18440c4874b023e) (w 0x6d4105411f88a6 0x47c36d82fb0116 0x9c413d800300f2 0x8432b86771036)))) (q (q (q (w 0x6cc28a85190c6e 0x2a445187d90f4e 0x14040c487490d3e 0x25406c400384d6) (w 0x7bc48240218666 0x36618c857f05b6 0x1d9c08fc4490311 0x6d6224876682c3)) (q (w 0x135433084090a99 0x7e6227818883e3 0x35439380130ed9 0x1dbc455867701c6) (w 0x195c11489050006 0x15ec27a87610402 0x6cc19a40138a3a 0x1c1c0b080130c6e))) (q (q (w 0x94a009c0a9001a 0x206c059831b0072 0x146c38387490de2 0x19dc009800d09ea) (w 0x107401283028073 0x1df4231822104d6 0x179418787071146 0x81a054c00d0a3a)) (q (w 0x6cc31b894506e6 0x1c1c0fc874b0152 0xc48240a988a6 0x1db432b82390007) (w 0x6d400687070152 0xdc417940a98312 0x3400140b38472 0x22f43b040038e0e))))) (q (q (q (q (w 0x19dc1c385b5088a 0x1db206ac737073a 0xc11081b703e2 0xe400580d50ece) (w 0xe1c3ed839d0e6e 0x1e9c054874b0756 0xe00986db001a 0x3432b81810e4d)) (q (w 0x4e1b381f90eb2 0x107c3d840038006 0x8842268761025a 0x1dbc38381891146) (w 0x14742f280130006 0x340fc811f0ece 0x38c51886768073 0x1dbc1d583b1070e))) (q (q (w 0x147430380130006 0xe40d98637001a 0x1d84383811f0ece 0x28c2054c189089a) (w 0xfc433b858f0722 0x251447a83410b5a 0x1d8406c80a9061e 0x6cc0d8844d0c6e)) (q (w 0x1d9c28e86070072 0xc3b78013023e 0x7e43ac800d0e0e 0x1c5c3a4874b0312) (w 0xcbc23f40038d3e 0x177c28180d3038a 0x115c21784ab0bba 0xcc00c8179026a)))) (q (q (q (w 0x251c0cc88cb0592 0x22e43c684f50ab2 0x1fb417588d1107a 0x124416d4013876e) (w 0xe60d3861a8033 0x24ca054c34d0595 0x61440540d38b2e 0x3452640d5809e)) (q (w 0x47e1db8a4881b3 0x942096c1f50005 0x5860e488e7031e 0x188a0c0c15304e9) (w 0xdc439c4185809a 0xd8c1b283310c96 0x6d624680028313 0xa0dbc7c50005))) (q (q (w 0x293438441c5890e 0x7d6006826b03e3 0x112402e87770ed1 0x99a0fcc1a1033e) (w 0x15920fac88b03ea 0x34384812303f2 0x99c00281f51246 0x7c20fdc59503f3)) (q (w 0x9ac0fc85bf03b6 0x1da20f8c00d03f6 0x22e42ec811f0892 0x11343b141f9801a) (w 0x7e639c877103f2 0xcdc0ab80571169 0x25e423f841102ea 0x11343b183b705b2))))))) (q (q (q (q (q (q (w 0x17640fc828b0cf2 0x1ce43ec88b90bde 0xb40c682470e32 0x1d6c00181bf04ce) (w 0x9a400681f103ea 0x7d626f800283e3 0x1bbc38287ad0ef9 0x25d43af41f9801a)) (q (w 0xcc4248857683f7 0x2dc01041fd801a 0x1bbc48186ea8043 0x7241118454840f) (w 0x121400142138262 0x8962458002842b 0xa62117c7b30005 0x341494235801a))) (q (q (w 0x91625180028477 0x130a13ac00d0981 0x34231427b801a 0xa26006845e8507) (w 0x1382149c00d08c1 0x7740014295801a 0xa5e252800283bb 0x11920efc1df0005)) (q (w 0x344784299801a 0xa9644a80028543 0x1812153c2ad0005 0x343ec42a9801a) (w 0xb163c08002855b 0xa167c3510005 0x341d042d18d42 0xbfe239888e85f7)))) (q (q (q (w 0x1e3a17ac47305e9 0x20e40014303801a 0xc6e00685768617 0xa196c7ff0005) (w 0x230c001432f90be 0xcd623985f28667 0x10ca19bc4731339 0x344e04341801a)) (q (w 0xd5e00689a086a3 0x1df21c0c00d10b9 0x14fc0014391801a 0x7560ea8002872b) (w 0x4f219fc33f0005 0x34465413d88e6 0xe6e00685568733 0x26421cfc00d0a09))) (q (q (w 0x11cc1c443a1801a 0xb8e23982e28713 0xa1d2c00d11ad 0x3d400143ad8962) (w 0xece42b800281eb 0x248a0ecc1d90005 0x3430a43bd88e6 0xf8e00685ae8787)) (q (w 0xa1f2c00d1111 0x3449e43f19116 0x100647f800287fb 0xa15cc2b90005) (w 0x7fc00144059016 0x78e23981e283ff 0x95220dc00d0f75 0x345204255801a))))) (q (q (q (q (w 0x19e0068066885b 0xada217c00d11b5 0x3445a42b7801a 0x10d600687ec8867) (w 0x187a101c00d0405 0x11cc0cd4439801a 0x436006810c8337 0xa0e0c4730381)) (q (w 0x11cc492413b8276 0x1ee03d8002887b 0xb32169c00d05a5 0x11cc0f042cd88e6) (w 0xfee1fd800283c3 0x6ea228c00d1209 0x3447741bb801a 0x1166006891688af))) (q (q (w 0x60a22dc00d0f35 0x340254183801a 0x117e00689268097 0x8a065c00d0195) (w 0x3ea011c473001a 0x13c00140fb88e6 0x5ce0068172809f 0x7aa03ec07d0005)) (q (w 0x340f241eb801a 0x1e6239807883cb 0x34a009c00d0025 0x35400140d3801a) (w 0x3600681808007 0x1c0a06ac7ad0ddd 0x60637d86e104ae 0x95e3808a2b0df5)))) (q (q (q (w 0x1186185891504cd 0x982231c1870c0d 0x9ea232c38f137e 0x8a4228446b8922) (w 0x11be114864488db 0x11ce22e83b713a9 0x176410189ab0825 0x80c36b447588ba)) (q (w 0x11e61f789468407 0x57e141815f0525 0x115a07ec0fd0725 0x208c14343938392) (w 0x11f63f182ac88af 0xc9c10a44838c26 0x1b241a68066842b 0x2341b888990176))) (q (q (w 0x1b7436586810da2 0x15ec29085190c86 0x1b3c060818704c2 0xdc607189d880cf) (w 0x1b4c071837d00cd 0x121641183a480cf 0xc22243c88d1065 0x19e0338623009a)) (q (w 0x1c020b3c16709e5 0x1e3422e448b93a6 0x17540a58346891b 0x89c29c85130bee) (w 0x6841c8414b8446 0x2c605882908937 0x46e105811b0411 0xcae195834b0635)))))) (q (q (q (q (q (w 0x5da1fec08507f9 0x71c130449d8456 0x10fc434870a838f 0x118e23186a48947) (w 0x1f82252c4830e5d 0xa362268743051a 0x9cc13881670ea5 0xf541eb82ab04d6)) (q (w 0x11c4191800e82cf 0x3fc08281a1034e 0x1d1c1ea83d30206 0xccc374400f8352) (w 0x14a42d0877f0c26 0xcca155c3d707a2 0x5dc0b386e9094a 0x1a3404682ab0af6))) (q (q (w 0x20b432783670442 0x1a241eb83d11392 0x41408180ff0e5e 0x1aa41db81fc82cf) (w 0x414226828d0e86 0xccc198810301fe 0xcca146c3d107ae 0x1a341e883d705f6)) (q (w 0x41407f81030af2 0x14435b82e28557 0xb61ea82af005a 0xb43d5817502b5) (w 0xc7c177858f0a9e 0x1d0c222874706aa 0xccc1238711078e 0x8ea016c3d107ae)))) (q (q (q (w 0x1d4c25e84ed04d6 0xb41db81fd0636 0x3c155836906da 0x1f742bd828d011e) (w 0xcc422e8187105e 0xf541eb83d10666 0x59c3a7872f0d12 0x414081868d0af2)) (q (w 0xc3c144402d81fe 0x6560ca864e82cf 0x98428c88990c9d 0x1a3401686e9017a) (w 0x41407f81030e5e 0xad45138742805b 0x65c08483eb0896 0x1f2c1e983d100b2))) (q (q (w 0x23c007845d0fba 0x3fc344802d089e 0x3e3978103020a 0xab428a8a3d0419) (w 0x8844168682805b 0x7f608180ff020a 0x41407f8689005a 0xb600786d30206)) (q (w 0xd9415a83eb0745 0x3fc1e881050662 0x1f8c08483d30206 0x89419381948477) (w 0xf5c1e887e30476 0x1a3404e874f0e5e 0x6fc07f81050206 0x2742b6820b055a))))) (q (q (q (q (w 0x1a240fe868d057a 0x90c08280ff0206 0x3e016800f0da6 0x1fda016c2210219) (w 0x1b8207fc77f017a 0x1b82081c6ef05be 0x85a082c4a3087e 0x3c3ed410d8442)) (q (w 0x7f600785fa832b 0x1a10bc00f10d9 0x3c3eb4007801e 0x8ee00783fe844b) (w 0x260a121c00f1289 0x3c4ca428d801e 0x9e00780268557 0x211a157c00f1315))) (q (q (w 0x3c41b42b5801e 0x76600781d885c7 0x5aa177c00f1309 0x3c1be416b801e) (w 0x1060078040863f 0xdc2001c00f0005 0x237419e400f801e 0x10bc0e3834300e6)) (q (w 0xa1c01780570576 0xd2c24f432381ca 0xb6c23184510722 0xd8419381b68667) (w 0x98415088eb037e 0x9c0c540918122 0xd62013c101047e 0x40613982cb0426)))) (q (q (q (w 0xaa20b8c1710cf9 0x1c3414f829d0536 0x9c450d41b78e1e 0x9c09082e28427) (w 0x14c05d80dc8537 0x1e0908006853b 0x18c2090c1e10df1 0x6cc021416982d2)) (q (w 0xa7e03f86ee83c3 0x2772154c2390cb5 0xb1c13a433d8452 0x1a1acc3f507c2) (w 0xbb42c44007804e 0xd5c1bf8385005e 0xcc41b683690c1a 0x275c3494027836e))) (q (q (w 0x1142176c0e701da 0xadc3ae402d805a 0x1c1406a8450856f 0x14640c889e886cb) (w 0x1bbc13081f9073e 0x21fa0c8c0d50cea 0x27944f44369831a 0x14640e1816f0262)) (q (w 0xd041cf836503f2 0x1d1434d8261050e 0x6dc06a86750dde 0x210c1cc41f99226) (w 0x6dc22e87dd107e 0xc2c135846c86db 0x1bba185c0c30e0a 0x195439a830b085a))))))))) (q (q (q (q (q (q (q (q (w 0x1c9404683a48617 0x18d4026845a86e3 0x1ec1b886ee86fb 0x195418586d90e6a) (w 0xdc60bf82188617 0xca41bfc2730059 0xaba1ccc7050dde 0x9a4132805907ce)) (q (w 0x30c0ed807f011e 0x28820edc0090732 0x2600480050186 0xba41b0836b08d1) (w 0x14b444e80ff0fc6 0x1d141988137011a 0x6dc32a86ef0e6a 0x2418580c90e4a))) (q (q (w 0xd7a004c1db0ed6 0x18d400486d9135e 0x26bc1b384828193 0x1cd418580090db2) (w 0x2639280c9001e 0x2445688e5050d 0x6dc0aa40098e4a 0x3fe0db86028193)) (q (w 0x209bc1b70a11 0x6dc2874001836e 0x76e0db851082ab 0x140a157c1b70b1d) (w 0x6dc28342e9836e 0xcc60db86c48617 0x227a0abc1b702ad 0x6dc240435f836e)))) (q (q (q (w 0xdae0db89bc86c3 0x9da1ccc1b7138d 0x6dc4ed4277836e 0x7460db81d08747) (w 0x9521e3c1b707c9 0x6dc0754255836e 0xd4e0db835281d7 0x12a18ac1b70629)) (q (w 0x6dc065404b836e 0x5ce0db81728197 0x1221e8c1b70a91 0x6dc0094049836e) (w 0x360db800c8027 0x8d20dbc1b70645 0x1dcc1b243238442 0x374126838a87a7))) (q (q (w 0xaf428c85850ab2 0x2bc1cf424d84c2 0x10440ba81568717 0x251a0abc2d912f2) (w 0x5bc2134175891a 0xf5e3f9864487ab 0x10c13f82370a15 0x61c2bd86bd0722)) (q (w 0x1bac4d9806287cb 0x244c0c843e78dca 0x23b424782148323 0xd412942158b1a) (w 0x814143425384a2 0x17bc0a542058682 0x10c1db826f0f1a 0x220c1c8845d055a))))) (q (q (q (q (w 0x1a6c3a2875f1102 0x49e018812687d7 0x1b621abc2bb06ad 0x7a40bb43a7874e) (w 0x5da1fac1cd0462 0x7ce250823103e6 0xffe02b82bf0619 0x104637d80bd0dc1)) (q (w 0xaf2050c30b0141 0xe3c0404427878e 0x19ea1c7c4bb098e 0x67c04740818102) (w 0x11b40f58102833f 0x6a4213443f8452 0x4dc2c882e0884f 0xd401b8434826f))) (q (q (w 0x5760ae808e85c3 0x113e34781b70e61 0xa1a231c42f0e01 0x100e03386cf0806) (w 0x6f2048c2290121 0x6fc01141bd813a 0xe9c1664023891e 0xa7a166c279107a)) (q (w 0x40214fc73506fa 0x9e43e881870af6 0x3a407381988203 0xe9e139833286fb) (w 0x46a16dc2db027d 0x3fc2e0411b93e2 0x29c1da83bb042a 0x85642086fa814f)))) (q (q (q (w 0xeee33186b90835 0x2f4234c291142d 0x120e1bb8a168903 0x120c06b8427142d) (w 0x1b9c34286ef08d2 0x542240c481088e 0x120e32289af1336 0x2fa1ddc0670775)) (q (w 0x6ec31580e3090e 0xe7427884ef083a 0x9ac139817d0e76 0x1cd4372835b08d2) (w 0x61c2f282bd0b0a 0x11a20ddc4470902 0x1b620ddc1bb0822 0x5542b1435b935e))) (q (q (w 0xf3414941cf839e 0x16412644698796 0x220c44086de8903 0x127e13b8048891b) (w 0x6c4029805701d5 0xd4e1a980e5035a 0x26c1d182330d85 0xddc148824d08a2)) (q (w 0x16421344a180b2 0x12960a782508947 0x64e07381930d35 0x1b9c34284a30ddd) (w 0x12a64d78352894f 0xdd636489af06e9 0x23a1c5c2710715 0xc5414444ab93c6)))))) (q (q (q (q (q (w 0xe8c2854315883a 0x53c2128412895b 0x70c1af836c884b 0x117c1c080b9016a) (w 0x1a8c3a6808f1092 0x127c067436d8ec6 0x14cc21a445f8a16 0x17e41a382490826)) (q (w 0x9b413785130bc2 0x1ce224fc2ad0bde 0x72c0e18255017a 0x17bc351874d08f6) (w 0x5e420944af855a 0x11241b644b1829e 0xfc24f83910962 0xedc22986a30e9a))) (q (q (w 0xab4433875b0ec6 0x5d225ac6f3088a 0x10c24f81350256 0x12d425bc3b708a2) (w 0x11143b182790bae 0x1d6c351874d08a6 0x12225ac6f30376 0x196431c8151011a)) (q (w 0xfcc1d7850b01c6 0x10741418293061e 0xa3c33c839d09e2 0x9ac138826d04de) (w 0xa0e37986a30e9a 0x179414185731429 0xa0e1308519030e 0x2fc071848709dd)))) (q (q (q (w 0x9ac31c8679073a 0xa0c22881e10836 0xa0e0c3857b0de6 0x10d400a803302a9) (w 0x92c124828701ba 0x3dc2fc83470396 0x1464136826f0a26 0xce15685ef04c2)) (q (w 0x11dc1a58a3f0e71 0x17e432c834703e6 0xe4425781ef0632 0x1a8c3a6803f0066) (w 0x9842da81870af6 0xedc15685ef10ce 0x10c0d8803283e7 0x1d8c1db81f308a2))) (q (q (w 0x1dc425a87690506 0x1d34351875b0de6 0x11c06e40338376 0x224043817302aa) (w 0x3dc28580cf0092 0x18ec1b3800e808f 0x1261548450801f 0x542043c9af09a1)) (q (w 0x1464224808f07ae 0xfe4228408984c2 0x12fc00d842e819f 0xaec18183e10232) (w 0x14d40a88543076e 0x219c329864d0c7e 0x6ec0c68651055a 0x7cc240808e83e7))))) (q (q (q (q (w 0x8ac11c8237051e 0x17120f9c26f04da 0x19b4124c3b702a6 0x92e33986710cba) (w 0x18c430e862d0491 0x92c1ce83c10c66 0x112404781a7034a 0x9b413781f30086)) (q (w 0x1114229803304e2 0x2240dd82790bae 0x84c0e5825483e7 0x194c326863f015e) (w 0x8cc15e851b0052 0x72e22882370472 0xf042248039011d 0xe4411c81cb073a))) (q (q (w 0xcc04481f308a2 0xc7420b41cb888a 0x23c504818312b6 0x9b413784490cb6) (w 0x1d9435386f508a6 0xedc02482790bae 0x11140e5875d0eca 0x2aa0c1c0330376)) (q (w 0xa3c1aa829902f6 0x2ae1f78233046e 0x124c289831509d9 0x6b40d8848f092a) (w 0x9ac05580430742 0x1b9c0c385fd0bca 0x60c37783ef0d0a 0x10340dd86eb0066)))) (q (q (q (w 0x1b9424181188397 0x6c424a85350a86 0x40c02183a1035a 0x11e4103801f07f2) (w 0x33c0e586ed00c2 0x1b9c34286eb0dde 0x61c2fe81830066 0xab4433826111d6)) (q (w 0x2ac32840cf8376 0x8e432a864d0c7e 0x2cc0a84103881a 0x2ce3388651073a) (w 0x72e06a87a51429 0x19541fb8861008d 0x9ec05f869b0e8a 0xbcc247836713de))) (q (q (w 0x2cc0e5839d09de 0x14640c385fd0af6 0x9b4138826b04c2 0x1794081804304de) (w 0x49c4f440b3830e 0x40e13085190716 0xebc093c41d02cd 0xe7405f80e305fe)) (q (w 0x6b430d81030052 0x19441f781b30352 0x61c2f286550c9a 0xe4411b82390466) (w 0xcc20680b308a2 0x2ce06781bb0306 0x108427980ff0acd 0x54407b839d083a))))))) (q (q (q (q (q (q (w 0x18fc328802906aa 0xa3c32986550c9a 0x61c2f28239046e 0x9bc136827104d6) (w 0x2fe00f89728053 0x11e41db853507c2 0x19b41f787a50362 0x35440c86730cba)) (q (w 0x106071804081ab 0x218431a81af008d 0x1a6c3a286550082 0x106020863082cf) (w 0x123c1d5812709e5 0xfbc1c689ef06ce 0xe740b381e10082 0x17942bd808701aa))) (q (q (w 0x98428c81870bfa 0x9ac15688670a2a 0x10c137826d04e2 0x2fc48140298052) (w 0x11e425881a90a6a 0x193431f8651076e 0x8e411b86530caa 0x11441c8849d0466)) (q (w 0xcc06780b30052 0x219c0c3857b0306 0x6ec13c85d7055a 0xe240f0800e8053) (w 0x61c2f281050156 0x1dac35387510eba 0x6ec0198049081a 0x462007c1830052)))) (q (q (q (w 0x142c2a183a30522 0x1d4411582370a6a 0x9bc136801f0d4e 0x108414440418dea) (w 0xb1c157403d807a 0xe244f783190692 0x17f413680410086 0x1a9c3a886f5030e)) (q (w 0x1d941db890308f2 0x1dac15688670eba 0x8dc0d6899e8083 0xe4424e85730466) (w 0x7c01e804108a2 0x1d941db84791206 0x1a9c3b58971001e 0x175c014875d0ea2))) (q (q (w 0x9e42bd85e510ce 0xcc0dd8187055a 0x8c4023400f8306 0xdb40c686590262) (w 0x14642bd85d70962 0x61c1db827908a2 0x1d8c139888304c2 0x1d34351875b0de6)) (q (w 0x1114229800f0376 0x108c48f8132803f 0x9ec13f834306c2 0x1af41fc845110c6) (w 0xc6c2bd85fd0bae 0x1bb4030818704f2 0xa624886850dd6 0x5441ac832b055d))))) (q (q (q (q (w 0x18fc32883b70a26 0x219c0c385fd0ca6 0xf341788179055a 0x4c41198239052a) (w 0x220c22884c70c0e 0xa41398491030e 0x3c0dd8445003e 0x5cc02b80e4803f)) (q (w 0x1d340a88899011a 0x61c2bd86f30d46 0x9cc32c84510262 0x1da43798883035a) (w 0xa63b486170a32 0xfbc2fe83f904f5 0x124437586ef030e 0x3dc07f81508067))) (q (q (w 0x195431f86510b1a 0xa541e682f102f2 0x181c09882330472 0x220c22884c70bfa) (w 0xcc1398491030e 0x3c0dd801f0052 0x1b40e18254801f 0x54200fc2870682)) (q (w 0x98428c86471132 0xbca007c00f0822 0xe7437983f90dc6 0x1eda014ca0302fa) (w 0x12c3154033821e 0x1a3c22483c1011e 0x2ac16f403d8e5a 0x1034226808f0ae6)))) (q (q (q (w 0x2282020c1870bca 0xe740718243111a 0x11c480862a808f 0x1cd41f78041054e) (w 0x61c2f2839d007a 0x1ce4398868f0e5a 0x280c0be8029017a 0x26b2014c00f0376)) (q (w 0x26cc143403d8522 0xa1a024c0290083 0x15e01481510d22 0x1861f4813901b9) (w 0x11e14f804707a5 0xaec11b81191041 0x150c023865113de 0x6ec17680530616))) (q (q (w 0x219c0c385fd0402 0x25404d808d055a 0x98428c80dd050e 0xa9c168848f011e) (w 0x54403080770522 0x15c01e800f0376 0x23e41dd403d8052 0x14640c3857b02a2)) (q (w 0xa4024803d04c2 0x14641cb81508053 0x1142014c02904c2 0xf5201ec6dd040a) (w 0xd042288131012a 0x5444418287073e 0x9cc05e803d0402 0x3c3a686f30e72)))))) (q (q (q (q (q (w 0x288c228403d8052 0x12602e808e808f 0xca410383ef014d 0x1b9c37582bb0112) (w 0x23ac0c385fd0bca 0x544156886704c2 0x26c0e7845480af 0x1cb40db82370942)) (q (w 0x2d444182cb0e62 0x15c13980bd0172 0x544007840d05da 0xaf428d82ad10ce) (w 0x6ec0c3857b0d7a 0x15e1008029007a 0xa402b837f0081 0x2ec08b81d08083))) (q (q (w 0x4bc47c89bb0c02 0x6ec37586e50d8e 0x2542d44057801e 0x1b441438341073e) (w 0xb2c2188237049e 0x10402b8273091a 0x15ec28c85150d7a 0x5440c38261055a)) (q (w 0xa426c800f007a 0x2f40238738807b 0x106139802d04e6 0xd5c06b895f085d) (w 0x1912023c6e505b2 0x1bac37680471132 0x104130851902a2 0xf601e80290376)))) (q (q (q (w 0x10611683050415 0x9dc0e880330a15 0x2ec05b80410132 0xcc4a182868067) (w 0x4bc35e849d04fe 0x1bcc37586e50d8e 0xab428a86e70d0a 0xa40dd81870af6)) (q (w 0x15ec054800f007a 0xa601e8029030e 0xe64174880f07c9 0x61c2bd86bd00a2) (w 0xb9c01b81368067 0x194201ec5c9061a 0xab443382ed036e 0xf3c1e682948083))) (q (q (w 0x1c41168304808f 0x1144150851504fe 0x10440304051855a 0x265c19d40578052) (w 0x1bc1a281db0b3e 0x1a1c3da895900a6 0x116c00a87030822 0x16d437086fb074a)) (q (w 0x3c02b805384c2 0x26c013400f8052 0xbec15d802100c6 0x16d447585990a32) (w 0x18c39c402184c2 0x2f432540278eb6 0xd5c46983068053 0x8d202bc2bb070a))))) (q (q (q (q (w 0xe9202ec2270362 0x12c40a540619472 0x1d92044c3b7096e 0x1d7204ac7410202) (w 0x9bc07540999166 0x109c2b980b900aa 0x61c2bd805d0726 0x22604483ea814f)) (q (w 0x3b434b89b50d4d 0x2b422b40a981d2 0x8340f381d08157 0xbc0898055041e) (w 0x1e642b680db01be 0x1bac03186e48167 0x4c42840b788fa 0x20c15c401392b6))) (q (q (w 0xc5c47a4083865a 0x34a05cc6f50c4a 0x18ec413873b062e 0xf6c18b8306817f) (w 0x2e431282d91492 0x1bbc37a86e50dda 0x2fe05f876a8173 0x23a067c165011d)) (q (w 0x58c04740d38246 0x16e02d808e81ab 0x23a06dc1b9011d 0xf1404740eb833a) (w 0x3fe197808e81db 0x23a080c993011d 0x3bc047410f83b2 0x1fe03f808e81df)))) (q (q (q (w 0x23a03cc079011d 0xfec047411783e2 0x48e48a808e8233 0x23a093c461011d) (w 0x10dc268408f853e 0x1bec2168646825f 0x3a404f836a8263 0x44c3ce820f0076)) (q (w 0x1e7401881708077 0xc634286eb0736 0x9bc01d86930771 0xb7c0f680310392) (w 0x15ec0d4857300ba 0xaf42b68559030e 0x11ea018c2ad0bde 0x2da01dc3cf0792))) (q (q (w 0x39c256409f813a 0xefc0de88f9002e 0x2de21f8644802f 0x26bc10741378dc2) (w 0xaf42b687010226 0x80401880c08273 0xec26c84bb081a 0xc600782ad0bde)) (q (w 0xc449d835b041d 0x80409b81c90272 0xc650a82bd0ada 0xfb41b282df0915) (w 0x13c2028221073a 0xc041da8217072a 0x219c0188245025a 0x3c1008a15055a)))))))) (q (q (q (q (q (q (w 0x38e071831e8063 0xf8c082846d0c89 0x80404f80c0820b 0x4b618f8624813f) (w 0x1cea09bc9af06ed 0x4b2030c03100c2 0x4144d781110d2a 0x1e6401886e10dde)) (q (w 0x812018c00f057a 0x9cc19e82cb0052 0x4c40c3857b00c2 0xd42014c4450062) (w 0x15ec32d822903d6 0x112c0144031830e 0x4ac073811a8053 0x10c473826f04da))) (q (q (w 0xec15e856d08a2 0x1860e482ad0bde 0x15b428d81610b15 0x1d5a073c2730b0a) (w 0x175c433869b0112 0x17bc0e4803b04f2 0x9f44be4089855a 0x17bc0e4819a820b)) (q (w 0x12a43af411b855a 0xbb41a9412b8d2e 0x219c10080c1013a 0xab42f781c90076) (w 0x3c25d8089025b 0x17bc0e4803b0256 0x27c08d84d9055a 0x47c38140898052)))) (q (q (q (w 0x1c0438587050df6 0x9e42eb812d0237 0xb3404f80290112 0x239a044c0290402) (w 0xe040898069051e 0x54c04c80698392 0x285c04440998392 0x1b840e48180823f)) (q (w 0xa408f82bd0a36 0x27dc05387648257 0x17bc0e4803b0152 0x343af412d855a) (w 0x2dc08f400d8ed6 0x3a40c940b78256 0x9bc05383b88263 0x1743d285730446))) (q (q (w 0x136425d81870af6 0xab42f781c90076 0x1d7c1948392814f 0x6ec1ec80b7014e) (w 0x156409581310112 0x22608f8029057a 0x72401d812d0019 0x4ac0988089016e)) (q (w 0xab42f782bd0ab2 0x20a006c029023e 0xa4100832d03ee 0x29e0768089801a) (w 0xd9c06080910c89 0x3c04480770006 0x1b84014800d0402 0x105416c81b68007))))) (q (q (q (q (w 0xefc47c802f0a96 0x107c37580c1013a 0x9e42eb82610a32 0x8040c3857b00ba) (w 0x12ec199827f04fa 0x1bbc3738685001e 0x1bd401486ed001a 0x412017c6e10006)) (q (w 0x22bc20988f9006e 0xbc1ec81070182 0x175c1308519083e 0x15fc2e1820104f2) (w 0x3400784bb0666 0x17434286e70dda 0x1b8401481870af6 0xbe00186f50dde))) (q (q (w 0x156402a809306d5 0x44c0598223044e 0xb7c2b982bd084e 0x6a437386850dd6) (w 0x17940af40378dc2 0x15cc0c3822304fe 0xf6428f81a905be 0xc37a841f006e)) (q (w 0x1bb4342800d005e 0xe37786e10052 0x1bea017c0a7001d 0xde3238003085a) (w 0x194c32a863f074d 0xc4139833d008e 0x3c25d81870c0e 0x340018037005e)))) (q (q (q (w 0xf02001c1370052 0x26b4001400d873a 0x5340d1879c805f 0x127c252814a806f) (w 0x219c15e851b076e 0x72401d82790bae 0x11e11382ad0bde 0x21cc0a981130025)) (q (w 0x219c34387030e02 0x72401d82790bae 0x194a009c2ad0bde 0xaf42b6855900d2) (w 0x1a6328805d8452 0x27c15e856d010d 0x11cc0bd8250810f 0xfc2fb8539029e))) (q (q (w 0x1c0443981ef068e 0x146c34387030382 0x17bc01d8867057a 0x1a40174089855a) (w 0x72404380890452 0x12ec26c8029013e 0x20940414069801e 0x1dc03481ff065a)) (q (w 0x3c00180290402 0x702034c003088e 0xce2041c7091332 0x10b42c38287016a) (w 0x8f400b80f70116 0x109423f812f007e 0x21cc38584970932 0x1a1c38181c10e02)))))) (q (q (q (q (q (w 0x219c15e856d0f32 0xec25d82790bae 0x5e15685ef0392 0x11e35380470eb9) (w 0xb2c03086a7096d 0x9e42eb81870af6 0xab42f781c90076 0xe0426e895a80c3)) (q (w 0x1c0c0e088730026 0x4e0e482790bae 0x1d943aa805d01cd 0x20a009c0130132) (w 0x1a437081c9002e 0x5bc22f40178052 0x22cc441825301d2 0x88c113804704e6))) (q (q (w 0x114c00784bb00c2 0xc15e851b0f32 0x72401d8017012a 0x1a415685ef013e) (w 0x4c04f40178052 0x1a415e856d0ab2 0xb92009c0170052 0x824106827d034a)) (q (w 0x61c2bd81770086 0xdc23782bd0ada 0x1bac37a802f0226 0x1a1437386ed0dc2) (w 0x1a415e85590026 0xa402940178052 0x10406040298026 0xcf40098201135e)))) (q (q (q (w 0xb2c1398205017a 0xc400b81870af6 0x111c00b802900d2 0xfc00f40038006) (w 0x1d9409f88828027 0x6c40f38102802f 0xe441a0845102de 0x7e05782710716)) (q (w 0x273a014c9e90c79 0x62415d8027134e 0x1e341db8012804f 0x7c057841b04e2) (w 0x61c331845d0af6 0x1a0436880670daa 0x4e00186c90d8e 0x98447583e702a1))) (q (q (w 0xbe20880cc803f 0x23401682710c79 0x1e6407181111352 0x4c017802d857a) (w 0x3c15e879902a2 0x18ac3dc8632805f 0x11743e58a150b36 0x7c01782610b6a)) (q (w 0xb40b4401f82a2 0x7c38086eb0f0e 0x4c0a882bd0f32 0x1ea431a4013801e) (w 0x7e408480e305ea 0x5444fa82f90606 0x1d5c0048a150ebe 0xaf43cc80030db2))))) (q (q (q (w 0x3c009826111d6 0x1b1c24286ce8027 0xc4402b40038006 0x38c16c843902fa) (w 0x1a1437386e50dda 0x9842da845d0f96 0xb60168002803f 0x7a017c2a70801)) (q (w 0x28540a88053005a 0xe9a00fc013001e 0x2a405f8a450c5a 0xbc00f80b9002e) (w 0x11743e585d900a6 0x285403b84bb02a2 0x23a00bc013001e 0x1c143778151005a))) (q (q (w 0xe001800f002e 0x1d5401783a70eb9 0x3c25d8a1500ee 0x1c0437586930e7a) (w 0xe00980030eae 0x1202009c4690945 0x85437040178356 0xc00b84a6803f)) (q (w 0x38c4d48290802f 0x146400f84a7002e 0x285c001800f04c2 0x98428c801e8007) (w 0x4c400940178006 0x1f7441780170352 0x9c00308ba 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,16107651118),(3,1121499123834781831),(4,16107331696),(5,139100771770541),(6,139104395436177),(7,2031802),(9,16107651185),(12,4612231017211802509372),(16,36574249258405229039902754),(17,9039958564886335610967),(18,136903225057464),(19,12618689965576476614678),(20,1288115259294547982),(23,9335174029561349030002),(25,2535600812171509643803119000346630),(28,648554083757973528),(29,203417369485362),(30,454634856566628982002297147014175602622470),(36,79724190687278),(37,450395700019347473),(39,1139547609688113266),(40,1393961290517341956294181018002773818021732374),(45,79724190720046),(47,1121499123834839191),(49,12618090917005437362198),(51,12215099446),(59,15705358563),(60,1139513521672708142),(61,102816619323506),(62,124257364795506),(63,1080966727187955758),(64,1135043456009134108),(65,76171477274750962304024626),(75,15053083657681976754216),(80,212942008510136900825406062598),(81,19193659439),(82,1491095),(85,1491099),(88,6107291677),(96,1491030),(99,108208011494538635434139738),(100,264949393471234821048244518918),(101,284758551601791844287768707086),(103,129205167022126),(105,100616522227758),(106,102815813951534),(108,136351656190012),(109,97318121644078),(112,12765664863547799822362),(113,16711393425),(114,180238),(117,11476983854),(118,1859630),(119,6899911046514189877294),(120,9298194903193631940710),(121,842273747645841542),(122,623996740100554288130782445682),(123,14905419600110310195234),(124,157245867114522),(125,24831221861),(126,9335174029561080242357),(127,134152364900398),(128,6715177854913420378158),(133,916151800548050767197394845712),(134,100617260679225),(135,6936818037214422122542),(139,74961887160647514367918126),(140,9334894760748007702574),(141,109417084915129658790273088),(142,10847144912192706764806),(144,128650578493466),(145,842267148361449518),(146,9298212941231439978587),(147,6936818029516498550830),(153,563016481593196636),(157,842273745968218226),(158,623997044287575753677247668339),(161,199027308847139),(163,97318390079534),(168,1523798),(170,1823976541990764550),(171,7342497225312351914061631659786246),(172,19194306586),(173,10994736881380184383498),(174,102815948431406),(181,136904768585912),(186,517972787999858726),(187,175926223011896),(191,1237018),(194,100065222246415),(195,413),(197,1121499123901980838),(200,1080966175620202543),(202,16980353224),(205,13651644583309428129842),(207,792727004046802990),(218,124258908258418),(224,8634112118189757825074),(226,134155586650226),(227,47834259308566),(230,11289668611578937106450),(234,1139534962821079154),(237,1841990940500246534),(238,102816619585650),(239,102816350888050),(241,1103481976277581939),(242,6107512851),(250,842266599142613106),(253,9150666053128802877545),(254,139104395927761),(257,8633895941007986835498),(269,284756435538809090376894529542),(274,118761216082077),(279,842271545871089778),(282,175926222979120),(285,98968060395688),(289,14228791441),(290,139104933027954),(294,292766414593712142),(299,13356478600509110353962),(304,428),(314,1693419988130267224),(316,416),(323,213014),(326,842273747646120104),(328,385050),(330,1711436585663037500),(331,136905641074802),(333,9187320822454533054599),(334,19193880587),(338,842273746773524594),(341,6899906535768945041562),(342,420),(344,1504330933837889550),(345,1053900591283511351),(346,810742502202245275),(347,76170812655968332265775191),(348,1139547610090717298),(350,432),(354,124259646742642),(359,124259109585010),(360,134155586928754),(361,63779392602162),(362,15975961310915394396174),(363,206724829970522),(365,70727473672762767750692913),(368,58830448975883),(369,98967590625448),(372,1751918947952836614),(375,98967590600871),(382,157246269816879),(385,517972787932479526),(388,1490958),(393,157236001767471),(397,63779392733266),(401,175934276116528),(406,1139547610090455154),(408,1824007879146037254),(410,626472622134709627167352127603),(411,626472622134709627167352168563),(412,12470404365078758055954),(415,124256760512626),(422,16644489273),(423,14832787602),(428,113652235457531251960594505),(431,255045873156951779398740230154),(436,8486326530504804843567),(439,2028471242300489109506482273075206),(440,101167352135706),(442,136351656181810),(443,385046),(444,103912170848283),(446,166029410197518),(455,5755947167478973161532),(456,4362567728),(468,100616656707630),(470,76171477238698530349047922),(473,124255217016946),(478,851280397144834163),(479,157236001693710),(481,50583642456090),(483,130869909614858717284810766),(488,143617366974359995321851920390),(491,1288131753848291375),(495,128658296143886),(500,287),(504,842273747041992818),(506,792374110366181863118170431506),(510,130872971774374953070288910),(511,183625354657799),(513,12214255638),(517,1080992019110232232),(524,138554169589835),(532,1117024661197946937),(533,277331515939561726010775109666),(537,6107144206),(538,58830449360938),(542,6899902032168378056819),(544,12618608874393092939858),(545,1080994218401956012),(551,1035890592498507798),(552,4362567736),(555,1490970),(556,14020088509751939129436),(558,424),(561,1035876298645831702),(562,563008783400542234),(563,517964540790104090),(565,13872514559911175979064),(566,35738154885145),(569,517973337956999210),(570,1035891143462445098),(580,14315231909132372639788),(589,11878801468),(597,792727002435403815),(601,1135043461982617789),(611,563016481593065532),(649,15089887040847405711394),(652,3514655),(667,4612203994514123972650),(670,3186983),(672,3186987),(684,3547439),(687,3186995),(694,3547447),(706,3547457),(707,3318099),(716,3514703),(730,3514715),(747,3416427),(748,3481963),(755,13651153631026661179442),(758,1117021357562339383),(759,3449203),(768,1396163716999209010),(772,1139513522210095258),(776,9335151511563211866284),(836,98967590600768),(862,1441220608355999797),(865,117269494144196338226946082),(956,1288079527045947421),(962,563008783400542222),(966,3481959),(969,544999334170386520),(970,100617260548153),(972,3547423),(995,851248505401376795),(1001,101167352037399),(1006,3481903),(1013,13429788193594314203180),(1017,157236001628185),(1018,3416445),(1024,3416411),(1031,122105197422654854925770786),(1041,1490967),(1043,1135033558256771143),(1054,3416435),(1061,1558314197728321565),(1075,3449191),(1081,1053968764360220736),(1084,9187577558973267247304),(1110,131951865233435),(1124,1396217593001820182),(1127,1121528812863414441),(1140,136904768684089),(1141,3514711),(1148,157236001693722),(1149,15906570445),(1160,13355960682703672369243),(1166,1378133375638200343),(1174,15435620416),(1187,13208386729564038815782),(1201,131955691233424),(1238,1974318),(1239,450583),(1243,183623408468015),(1244,1504258906229653551),(1250,19193520150),(1256,12765664862997775466522),(1263,1396207697397170198),(1273,9150638968851158327395),(1274,1080990361923018823),(1290,1925166),(1291,1892398),(1301,13355960682153648021546),(1319,563013732679901276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1640c880e305a9 0xc0078013057a 0x1fcc02c80288007 0xe4d680028027) (w 0x1fcc12680e30071 0x98428c80590026 0x98428c831307ae 0xe0a88003001e)) (q (w 0x3e32580630ca1 0x1d743b288270605 0x5e12380028027 0x1dc200fc1e30c21) (w 0x11aa014c75b0a6e 0x1d8c3b281fb0bda 0xb60c385fd0dae 0xa018c1d30005))) (q (q (w 0xa14001403783ae 0xfe06780028073 0xa020c22f0005 0x96c001404384be) (w 0x14e0628002808f 0xa02bc0c30005 0x99c001405d84c6 0x1a6132800280c3)) (q (w 0xa043c28b0005 0x5c0ad408984d2 0x23600b81cc8117 0xa047c1dd0005) (w 0x354001409182ba 0x2560ef80028127 0xa04cc2590005 0xa94001409f84ba)))) (q (q (q (w 0x2a60fa8002814f 0xa057c0171239 0xaac00140b3851a 0x2de3048002816b) (w 0xa05cc3ad0005 0x43c00140bd81ea 0x30e1f88002817f 0xa062c0ef0005)) (q (w 0x62c001407f80fe 0x17e02f8002819b 0xa067c13b0005 0x2c00140d5887a) (w 0x39e00b83d08017 0xa03ec07d0005 0x45c001407980f2 0x3be08c800281d3))) (q (q (w 0xa07ac1230005 0x3cc0014103824e 0x41614d800281e7 0xa003c0070005) (w 0x5c0ab400380f6 0x41e00b83f480f7 0x23e404e801700a1 0x1d5c3b4876b0852)) (q (w 0x1b6434d87450e0a 0x184200bc2bd0f32 0x146122832d0132 0xefc10780450955) (w 0x43e2b68799013a 0x562088c337033d 0x20a089c2bd0f32 0x67c08881a1046a))))) (q (q (q (q (w 0x20e0c3857b0226 0x44612083a90199 0x1d6a089c13d0199 0x9ac02e411793e6) (w 0x47e1a681768233 0xde04c80370669 0x3fa091c26b00c1 0x1b3a07fc0990966)) (q (w 0x1cd2093c6d51456 0x1cd2095c7571456 0x79403d40c7818e 0x1d743b28419076e) (w 0x1e6414e845d0bb2 0x41407a412d857a 0x2b404441058122 0x17e042805f050e))) (q (q (w 0xb641db83ff00f5 0x142097c29d00f7 0xcd2028c9ad0122 0x95c38140998132) (w 0x1a4135811f0263 0x11742ec81870af6 0x26b40a48037023f 0xde0488a1501ea)) (q (w 0x26b408f83bd003d 0x52450a8037000a 0x14dc399401f8122 0x3c201bc7310e76) (w 0xdc39a40f19456 0x11d4078812a806f 0x17640a48037005a 0x7c4d68a1508ba)))) (q (q (q (w 0x1c040978702803f 0x19413580d90df6 0x146400f80d500c2 0x11742ec82610b32) (w 0x404101401f942a 0x1b243bc8666805b 0x9ac06080d90df6 0x98428c810301de)) (q (w 0x208c300840281ab 0x30419f81bf069a 0x35400282bd0ada 0x35600f803f00ee) (w 0x1b7a077c2cf01fd 0x3ba016c6cf005a 0x10604981030082 0x1802077c4b30389))) (q (q (w 0x1dc19f81bf069a 0x1401f82bd0ada 0x30400b802d0182 0x1dc0a4801f0082) (w 0x164d6803f01aa 0x5e13580d906e9 0x1b5c331884b0dbd 0x5a00fc6cf00ce)) (q (w 0x140308089037e 0x5e09386d6800b 0x12016c0ef00b9 0x277c0cf40058156) (w 0x15b40728045030a 0x16d400f89af057a 0x1104060403f84c2 0x8c308404186ce)))))) (q (q (q (q (q (w 0x11b4007402380d2 0x30404e802304d6 0x175c0a480170262 0x285413088eb04f2) (w 0x43c201400f80f2 0x115c18481a101ae 0x9ac060819b0722 0x3c0448061037e)) (q (w 0x285413c883d057a 0x18c15b8754801f 0x126c0874017806e 0x22403081bf04d6) (w 0x27400b8149057a 0x9844758801003e 0x3c06085d70236 0x26b40558a1504f2))) (q (q (w 0x13c054834e801f 0x3b450a80510572 0xc8414b8878803f 0xb6c1c840238486) (w 0x240e3892d104e 0x1a419f832704d6 0xac07a4009836a 0xb040a080a5007e)) (q (w 0x1354012840b028a 0x83c10581090442 0x123c00481bf012a 0xeac011896305a2) (w 0x100c15e856d008a 0x304184845701ae 0x26b40768a15003e 0x92015c005001e)))) (q (q (q (w 0x2419281bf1192 0xaf42b6802305ee 0x8e16282d1091e 0x22b433d84590ce5) (w 0x1024474820a804b 0x34400480bf037e 0xec401280e3044a 0xb14168848f0046)) (q (w 0x113c3bc802b070e 0x1fd428c856d0806 0x9e413082bd01ae 0x26b4060830908ae) (w 0x3c00f8a1501da 0x293c1594009800a 0x113c0df837b0416 0x209c0da84570806))) (q (q (w 0x1041b1832713ea 0x123c23188eb0ada 0xb444118261057a 0xd9c1b980c1005e) (w 0x7c0558008803f 0x3c4d68a1501da 0xb640924005800a 0x222004c46713a2)) (q (w 0x264047400f8166 0x434228401f8062 0x11742ec81310047 0x9ac17183a900fa) (w 0x1dc00f8069016e 0x2440a48a15000a 0x4c40758022803f 0x1f40a4845d0bb2))))) (q (q (q (q (w 0x14034826b00ee 0xae0858628804b 0xbe026831707bd 0x9c39180190e51) (w 0x114411080c5010a 0x984475807700fa 0x107c23a4019800a 0x9fc07b833101f2)) (q (w 0x1464096801904fa 0x17640a1813104c2 0xab42f780fb08ba 0x285403b800500fa) (w 0x9650a80248033 0x3cc09480110031 0x1f401b80250166 0x5240488093003e))) (q (q (w 0x1403f8a1500ee 0x6841c883788023 0x37c1438045033e 0x88410e808504d6) (w 0x9ac15e879908a2 0x6fc05983a90336 0x136400580610112 0x4406182ad0bde)) (q (w 0x114200cca15000a 0x4c395401f8246 0x4241d480b5071e 0x96030826b0186) (w 0x9e06d81470165 0x67c024805b01e5 0xbc0158027004a 0x640638089037e)))) (q (q (q (w 0x1174156878d0bde 0x285400880c301d2 0x1c82008c00500fe 0x5c01b8723025e) (w 0x14642cc88eb0bb2 0x864130845d010a 0x194001823f01fa 0x24408282e30166)) (q (w 0x140888a150292 0x3e005800e8007 0x2240898221003d 0x3c22e85d90236) (w 0x4408880030186 0x3e4d68a15000a 0xb6414e81e500f5 0x146438087030df6))) (q (q (w 0x11742ec82610b32 0xb0c345821a8023 0x65407083830786 0x5e13085b5070e) (w 0x1d8c3aa83670f25 0x1074221847511f6 0x37400a82868033 0x5c00ac2610a32)) (q (w 0x31c07d801909e2 0x1174156878d0bde 0x1403f8149015a 0x24450a8611091e) (w 0x1403e800f013e 0x1d8a00bca1500ee 0x68419140198052 0x204140838e803f))))))) (q (q (q (q (q (q (w 0x3d4069821e804b 0x214096802500ae 0x640988287002a 0x2b422e85d9006e) (w 0x1fc00780430292 0x6600b8a15000a 0x6405c83b30179 0x285403b8005002e)) (q (w 0x5e4d6800f0126 0x6601880470669 0xad41d480230021 0x1741358039010e) (w 0x285400b800f0032 0x29a008c0050016 0xea4177401982fe 0x2c00881d50032))) (q (q (w 0x1400780ad00ee 0x8841b84011942a 0x46415e858502ee 0x46c00b800f015a) (w 0x285422e85d90022 0x1f4c1434019800a 0x34c0418221004b 0x9400f819e804f)) (q (w 0x37402282bd0b0a 0x1c8a00fc2610a32 0x31c096800908ca 0x9c07980530102) (w 0x16d400b80ad002a 0xc422e878d04c2 0x640df800f008e 0x260028a150022)))) (q (q (q (w 0x2404782cf0059 0x285403b80050022 0xbbc0114009802e 0x17413580390d12) (w 0x26b400440118016 0x42001c0030013 0x17c3ca40118222 0x44135811b08a2)) (q (w 0x11742ec80090006 0xc02e8a15000a 0x1450a807700fa 0x84400f81208023) (w 0x23c059800b0226 0x2b450a80030022 0x140048111001e 0x552001ca17135a))) (q (q (w 0x41c23d400585ba 0x405084950ac2 0xba424440018192 0x11cc21a811505d6) (w 0x2622e87dd0332 0x131c14a82f106dd 0x3e03a80e703d2 0x3c08a801d0605)) (q (w 0x146407280dd05c2 0x17bc23d860704c2 0x11743c68359055a 0x25a007c1870bfa) (w 0x74164813503b6 0x461818175032e 0x5618480590005 0xdda00bc0c90331))))) (q (q (q (q (w 0x6602c82bd07fa 0x1464051401f8352 0xbf2011c00304c2 0x98428c8023003e) (w 0xc6a00fc003002a 0x111c00f400f801e 0x240c780108047 0xdf403583b705c2)) (q (w 0x332012c2bd0ab2 0xc411d81090482 0x1ac17083690022 0xddc1488559010a) (w 0x1c0c3808873057a 0x16400384bb0d0e 0x7f421d8470804f 0x90420388cf02d6))) (q (q (w 0x2141b480310476 0xc00c83770342 0x114c013800b000e 0x54001800b088a) (w 0x5a003c023003e 0x694361853d023a 0x12640df81c08017 0x44084835f043e)) (q (w 0x156404282e100d6 0x5b415e83770522 0x1c04439870b004e 0x12ec34386fd0e06) (w 0x1e14398401780b2 0x1d5431880e30ce2 0xc02c84450eba 0xf42198672804f)))) (q (q (q (w 0x18cc15d809b01c6 0x1ac13085990e46 0x15641be83770522 0xa60018059057a) (w 0x63c22884dd08e5 0x87c11081bf08f6 0xb840088109019a 0x9c01483b7004a)) (q (w 0x1ac0d181a706fa 0x642ac85ef010a 0xaf415683770522 0x111400b80590976) (w 0x8c003800308a6 0x11ea003c01f002a 0x2344db8199081e 0x2c2af801d0036))) (q (q (w 0x22c0cc400b8d86 0x9842cc800a802f 0x15641be82ad0bde 0x179a005c059057a) (w 0x154019807300e2 0xab42f7828701ca 0x1b403782d28033 0x5243e380608037)) (q (w 0x2b42eb82570df6 0x1114381829104f2 0x21cc007401d8006 0x7424884450e06) (w 0x1a1c37e87010e12 0x7c00a820100b2 0x7600380230006 0x92013c445003d)))))) (q (q (q (q (q (w 0x1d8c3ad83c70346 0xdf414883770e9a 0x9615e855900b2 0x2c4318800d0ce1) (w 0xdf439e87310096 0x3615e855900b2 0xedc065837b0635 0xb5a014c7230e36)) (q (w 0x61c2fe80290042 0x1564001805906fa 0x244438d4029857a 0x14399402b8e46) (w 0xac01089b90136 0x203c28985e10fd6 0x68c0d28029092a 0x175c1308599078e))) (q (q (w 0x156402c837d04f2 0xddc148806b057a 0x3415880fb0006 0xab42f782610b32) (w 0xc229802500b2 0x4c15f8000800b 0xb84004818f0606 0xf1c1db81a3034a)) (q (w 0x143ae87510eca 0xa441be806b004a 0x114c100805906ee 0x17bc15e85590b0a) (w 0x540138003055a 0x740038023003e 0xd1421581328003 0x2342f383390546)))) (q (q (q (w 0x203c36185870abe 0xdf41e381a3034a 0x162c286bd0ab2 0x1b0c1af8541002d) (w 0x15641be83c70346 0xd741ee82748013 0x66404685e708f6 0x2ec01a855f000a)) (q (w 0x3741e380090d86 0x17f42ac82610a32 0x1af415685ef030e 0x6400d82bd0b0a) (w 0x11ec0578450800b 0x55424c827d0ac6 0x68c008811506be 0x1d6c08b83c705c2))) (q (q (w 0xab42f7874d0ec6 0xaf42ac805906fa 0x261bb829100d6 0x1cf43aa800b078d) (w 0xaf42ac805906fa 0x2e1bb829100d6 0xdf400283b7001d 0x1624882bd0ab2)) (q (w 0x251c170811501cd 0xf2c1e487410076 0x124435e800b000a 0xa441be806b0012) (w 0x15642c2805906ee 0xab42f78867057a 0x8c00e8001088a 0x541008003000e))))) (q (w 0x33a000c01f08a6 0x271406e8085015a 0xc02c80010006 0x1507d2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h95 h96 h97 h107 h109 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2526260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1341,Z2681,Z3861⟩,⟨(R u65 Z450 65),Z1516,Z2946,Z3983⟩,⟨(R u82 Z910 82),(R u39 Z1962 39),(R u63 Z3273 63),(R Z4073 u96 96)⟩,⟨(R u82 Z1108 82),(R (R Z2299 u47 47) u61 61),Z3617,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1394,Z2756,Z3900⟩,⟨Z536,(R u34 (R u1 Z1669 1) 34),Z2991,Z4012⟩,⟨Z951,(R u112 Z2055 112),Z3432,(R Z4118 u107 107)⟩,⟨Z1182,Z2375,Z3716,Z1182⟩⟩,⟨⟨Z287,Z1429,Z2799,(R Z3922 u76 76)⟩,⟨Z638,(R (R (R Z1793 u97 97) u103 103) u107 107),(R Z3092 u59 59),Z4031⟩,⟨(R u82 Z1009 82),Z2117,Z3498,Z4143⟩,⟨Z1236,(R Z2537 u97 97),Z3773,Z1236⟩⟩,⟨⟨Z402,(R Z1494 u95 95),(R Z2881 u55 55),Z3943⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1877,(R Z3199 u61 61),(R Z4050 u96 96)⟩,⟨Z1058,(R (R Z2193 u47 47) u59 59),Z3559,Z4159⟩,⟨Z1282,(R (R Z2615 u55 55) u59 59),Z3817,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u31 31) u59 59),Z2693,Z3874⟩,⟨(R u15 Z517 15),Z1535,(R (R Z2961 u123 123) u125 125),(R Z3988 u96 96)⟩,⟨Z917,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3321,(R Z4077 u96 96)⟩,⟨(R u82 Z1120 82),Z2335,Z3632,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1400,Z2768,(R Z3907 u107 107)⟩,⟨(R Z588 u16 16),(R u98 Z1736 98),Z2997,Z4016⟩,⟨Z970,Z2065,Z3460,(R Z4122 u107 107)⟩,⟨Z1191,(R u112 Z2476 112),Z3722,Z1191⟩⟩,⟨⟨(R u15 Z305 15),Z1452,(R u127 (R u119 Z2841 119) 127),(R (R Z3929 u76 76) u107 107)⟩,⟨Z671,(R u34 Z1802 34),Z3111,(R Z4035 u96 96)⟩,⟨Z1023,(R u34 Z2131 34),Z3517,Z4147⟩,⟨Z1248,(R u34 (R u18 Z2551 18) 34),Z3787,Z1248⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1499 u95 95) u125 125),(R u119 Z2889 119),(R Z3950 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z3222,Z4058⟩,⟨Z1070,Z2226,Z3575,Z4163⟩,⟨(R u18 Z1293 18),(R u119 Z2633 119),Z3829,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨Z88,Z1369,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨Z522,(R (R Z1627 u16 16) u31 31),Z2966,(R Z3998 u109 109)⟩,⟨Z934,(R u39 Z2014 39),Z3327,Z4088⟩,⟨Z1132,Z2349,Z3665,Z1132⟩⟩,⟨⟨(R u1 Z206 1),Z1406,Z2781,Z3912⟩,⟨(R u15 Z622 15),(R u98 Z1742 98),Z3012,Z4020⟩,⟨(R u18 Z981 18),Z2076,Z3465,(R Z4127 u109 109)⟩,⟨Z1200,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3737,Z1200⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1469 u31 31) u61 61),(R u119 (R Z2855 u103 103) 119),(R Z3934 u76 76)⟩,⟨Z713,(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),Z4042⟩,⟨Z1037,(R u98 Z2151 98),Z3536,Z4151⟩,⟨Z1260,(R u98 (R u82 Z2577 82) 98),Z3795,Z1260⟩⟩,⟨⟨(R u1 Z423 1),Z1503,(R Z2911 u128 128),Z3955⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),Z4062⟩,⟨(R u18 Z1081 18),Z2233,Z3591,Z4167⟩,⟨(R u18 Z1305 18),Z2653,Z3839,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1390 u95 95) u123 123),(R u119 Z2739 119),Z3886⟩,⟨(R u15 Z529 15),(R (R Z1631 u16 16) u31 31),Z2972,Z4008⟩,⟨Z938,(R u112 Z2051 112),Z3337,Z4099⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2369 112),Z3686,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),Z1413,Z2788,Z3916⟩,⟨(R u15 Z632 15),Z1754,Z3017,Z4027⟩,⟨(R u82 Z997 82),Z2086,Z3491,(R Z4131 u109 109)⟩,⟨Z1214,Z2511,Z3745,Z1214⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1478,Z2873,(R Z3938 u76 76)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u39 Z1866 39),Z3177,Z4046⟩,⟨Z1046,(R u98 Z2160 98),Z3543,Z4155⟩,⟨Z1268,Z2594,Z3806,Z1268⟩⟩,⟨⟨(R u65 Z443 65),Z1510,(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),(R u63 Z3266 63),(R (R Z4068 u96 96) u107 107)⟩,⟨(R u18 Z1089 18),Z2281,Z3613,(R u18 Z1089 18)⟩,⟨(R u82 Z1323 82),Z2665,Z3849,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1343,Z2682,Z3866⟩,⟨(R u65 Z452 65),Z1532,Z2948,Z3984⟩,⟨(R u82 Z912 82),(R u39 Z1965 39),Z3317,(R Z4074 u96 96)⟩,⟨(R u82 Z1109 82),(R (R Z2300 u47 47) u61 61),Z3618,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1395,Z2761,Z3901⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u34 Z1723 34),Z2992,Z4013⟩,⟨Z960,(R u112 Z2057 112),Z3437,(R Z4119 u107 107)⟩,⟨Z1184,(R Z2380 u109 109),Z3718,Z1184⟩⟩,⟨⟨Z288,(R (R Z1441 u76 76) u96 96),Z2802,(R Z3923 u76 76)⟩,⟨Z650,Z1799,(R Z3093 u59 59),Z4032⟩,⟨(R u82 Z1011 82),(R u34 Z2119 34),Z3500,Z4144⟩,⟨Z1242,(R Z2538 u97 97),Z3774,Z1242⟩⟩,⟨⟨Z404,(R (R Z1495 u95 95) u125 125),(R Z2883 u55 55),Z3944⟩,⟨(R u112 Z818 112),(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z3200 u61 61),(R Z4054 u107 107)⟩,⟨Z1063,(R (R Z2195 u47 47) u59 59),Z3560,Z4160⟩,⟨Z1285,(R (R Z2616 u55 55) u59 59),Z3823,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1364 u31 31) u59 59),Z2696,Z3875⟩,⟨(R u15 Z518 15),Z1536,(R Z2963 u125 125),(R Z3995 u107 107)⟩,⟨Z922,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3323,(R Z4078 u96 96)⟩,⟨Z1126,Z2336,Z3635,Z1126⟩⟩,⟨⟨Z139,Z1401,Z2776,(R Z3908 u109 109)⟩,⟨(R Z590 u16 16),(R u98 Z1737 98),Z2998,Z4017⟩,⟨(R u18 Z971 18),Z2067,Z3462,(R Z4123 u107 107)⟩,⟨Z1192,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3724,Z1192⟩⟩,⟨⟨(R u15 Z308 15),Z1453,(R u127 (R u119 Z2843 119) 127),(R (R Z3930 u76 76) u109 109)⟩,⟨(R Z694 u16 16),(R u34 Z1811 34),Z3112,Z4036⟩,⟨Z1025,(R u34 Z2134 34),Z3521,Z4148⟩,⟨Z1254,(R u34 (R u18 Z2557 18) 34),Z3789,Z1254⟩⟩,⟨⟨(R u1 Z417 1),Z1500,(R u119 Z2891 119),(R Z3951 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),(R (R Z3224 u125 125) u128 128),Z4059⟩,⟨Z1072,Z2227,Z3578,Z4164⟩,⟨(R u18 Z1296 18),(R Z2644 u123 123),Z3830,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1370,(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R u15 Z524 15),(R Z1628 u31 31),Z2968,Z4005⟩,⟨Z935,(R u39 Z2015 39),Z3328,Z4093⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2355 u48 48),Z3682,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1407,Z2782,Z3913⟩,⟨Z628,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3013,(R Z4023 u107 107)⟩,⟨(R u18 Z982 18),Z2077,Z3467,(R Z4128 u109 109)⟩,⟨Z1202,(R (R u112 Z2487 112) u128 128),Z3738,Z1202⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1470 u31 31) u61 61),Z2859,(R Z3935 u76 76)⟩,⟨Z722,(R u98 Z1839 98),(R (R Z3120 u123 123) u128 128),Z4043⟩,⟨Z1038,(R u98 Z2154 98),Z3538,Z4152⟩,⟨Z1262,(R u98 (R u82 Z2583 82) 98),Z3799,Z1262⟩⟩,⟨⟨(R u1 Z424 1),Z1504,Z2912,Z3956⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R Z3229 u128 128),Z4063⟩,⟨(R u18 Z1082 18),(R u112 Z2261 112),Z3593,(R u18 Z1082 18)⟩,⟨(R u18 Z1306 18),Z2654,Z3840,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1391 u123 123),(R Z2751 u125 125),(R Z3895 u76 76)⟩,⟨(R u15 Z530 15),(R u34 (R u1 Z1663 1) 34),Z2977,Z4009⟩,⟨Z940,(R u112 Z2052 112),Z3339,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u119 Z1159 119),(R u112 Z2370 112),Z3688,(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1414,Z2793,Z3917⟩,⟨(R u15 Z633 15),(R u39 Z1763 39),Z3071,Z4028⟩,⟨(R u82 Z998 82),Z2088,Z3493,(R Z4132 u109 109)⟩,⟨Z1224,Z2512,Z3756,Z1224⟩⟩,⟨⟨Z329,Z1479,Z2875,(R Z3939 u76 76)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1867 39),Z3194,Z4047⟩,⟨Z1048,Z2172,Z3546,Z4156⟩,⟨Z1273,Z2597,Z3809,Z1273⟩⟩,⟨⟨(R u65 Z446 65),Z1512,(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R u63 Z3268 63),(R (R Z4069 u96 96) u109 109)⟩,⟨(R u18 Z1094 18),Z2283,Z3614,(R u18 Z1094 18)⟩,⟨(R u82 Z1325 82),Z2671,Z3854,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1344,Z2690,Z3868⟩,⟨Z512,Z1533,(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨(R u82 Z914 82),(R u39 Z1971 39),Z3318,(R Z4075 u96 96)⟩,⟨(R u82 Z1113 82),(R (R Z2302 u47 47) u61 61),Z3619,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1397,Z2762,Z3902⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),(R u34 (R Z1729 u2 2) 34),Z2994,Z4014⟩,⟨Z961,(R Z2060 u103 103),Z3439,(R Z4120 u107 107)⟩,⟨Z1187,(R u112 Z2472 112),Z3719,Z1187⟩⟩,⟨⟨Z300,(R (R Z1446 u76 76) u96 96),(R u127 (R u119 Z2834 119) 127),(R Z3924 u76 76)⟩,⟨Z652,(R u34 Z1800 34),(R Z3094 u59 59),Z4033⟩,⟨(R u82 Z1012 82),(R u34 Z2122 34),Z3505,Z4145⟩,⟨Z1245,(R Z2539 u97 97),Z3784,Z1245⟩⟩,⟨⟨Z406,(R (R Z1496 u95 95) u125 125),(R Z2884 u55 55),Z3945⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1905,(R Z3201 u61 61),(R Z4055 u109 109)⟩,⟨Z1064,(R (R Z2196 u47 47) u59 59),Z3572,Z4161⟩,⟨Z1286,(R (R Z2619 u55 55) u59 59),Z3826,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u31 31) u59 59),Z2700,Z3880⟩,⟨(R u15 Z519 15),Z1546,(R (R Z2964 u123 123) u125 125),(R Z3996 u107 107)⟩,⟨Z924,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3324,(R Z4081 u107 107)⟩,⟨Z1129,Z2337,Z3639,Z1129⟩⟩,⟨⟨Z194,Z1403,Z2778,Z3910⟩,⟨Z618,(R u98 Z1739 98),Z3003,Z4018⟩,⟨(R u18 Z972 18),Z2070,Z3463,(R Z4125 u109 109)⟩,⟨Z1197,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3733,Z1197⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1455,(R u127 (R u119 Z2847 119) 127),(R Z3932 u76 76)⟩,⟨(R Z695 u16 16),(R u98 Z1826 98),Z3113,(R Z4039 u107 107)⟩,⟨Z1027,(R u98 Z2145 98),Z3524,Z4149⟩,⟨Z1256,(R u34 (R u18 Z2560 18) 34),Z3791,Z1256⟩⟩,⟨⟨(R u1 Z420 1),Z1501,(R u119 Z2895 119),Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),(R (R Z3225 u125 125) u128 128),Z4060⟩,⟨Z1076,Z2231,Z3579,Z4165⟩,⟨(R u18 Z1299 18),Z2647,Z3835,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1381,(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R u15 Z525 15),(R (R Z1629 u16 16) u31 31),Z2969,Z4006⟩,⟨Z936,(R u39 Z2017 39),Z3333,Z4095⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2367 112),Z3683,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1411,Z2783,Z3914⟩,⟨(R u15 Z630 15),Z1746,Z3015,(R Z4024 u109 109)⟩,⟨(R u18 Z983 18),Z2080,Z3488,(R Z4129 u109 109)⟩,⟨Z1205,Z2488,Z3739,Z1205⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1471 u31 31) u61 61),Z2871,(R Z3936 u76 76)⟩,⟨Z723,Z1852,(R (R Z3122 u123 123) u128 128),Z4044⟩,⟨Z1039,(R u98 Z2157 98),Z3539,Z4153⟩,⟨Z1265,(R u98 (R u82 Z2586 82) 98),Z3800,Z1265⟩⟩,⟨⟨(R u1 Z426 1),Z1507,Z2920,Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4064⟩,⟨(R u18 Z1083 18),(R u112 Z2266 112),Z3595,(R u18 Z1083 18)⟩,⟨(R u82 Z1316 82),Z2655,Z3841,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1392 u95 95) u123 123),Z2753,Z3898⟩,⟨(R u15 Z531 15),(R u34 (R u1 Z1666 1) 34),Z2978,Z4010⟩,⟨Z941,Z2053,Z3341,(R Z4116 u107 107)⟩,⟨(R u119 Z1168 119),(R u112 Z2371 112),Z3704,(R u119 Z1168 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1420,Z2794,(R Z3918 u76 76)⟩,⟨(R u15 Z634 15),(R u39 Z1764 39),Z3087,Z4029⟩,⟨(R u82 Z1000 82),Z2089,Z3495,Z4141⟩,⟨Z1227,Z2513,Z3763,Z1227⟩⟩,⟨⟨Z332,Z1481,Z2876,Z3941⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1868 39),Z3195,Z4048⟩,⟨Z1051,Z2174,Z3550,Z4157⟩,⟨Z1274,Z2598,Z3810,Z1274⟩⟩,⟨⟨(R u65 Z447 65),Z1513,(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R u63 Z3269 63),(R Z4071 u96 96)⟩,⟨(R u82 Z1103 82),Z2294,Z3615,(R u82 Z1103 82)⟩,⟨(R u82 Z1329 82),Z2673,Z3858,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1355,Z2691,Z3873⟩,⟨(R u15 Z513 15),Z1534,(R (R Z2960 u123 123) u125 125),(R Z3987 u96 96)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3319,(R Z4076 u96 96)⟩,⟨(R u82 Z1115 82),Z2329,Z3620,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1399,Z2767,(R Z3903 u96 96)⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),(R u98 Z1735 98),Z2995,Z4015⟩,⟨Z966,Z2064,Z3458,(R Z4121 u107 107)⟩,⟨Z1190,(R u112 Z2474 112),Z3721,Z1190⟩⟩,⟨⟨(R u15 Z302 15),Z1447,(R u127 (R u119 Z2837 119) 127),(R (R Z3925 u76 76) u96 96)⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1801 34),(R Z3096 u59 59),Z4034⟩,⟨Z1021,(R u34 Z2125 34),Z3506,Z4146⟩,⟨Z1247,Z2541,Z3786,Z1247⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1497 u95 95) u125 125),(R u119 Z2888 119),(R Z3946 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),Z3220,Z4057⟩,⟨Z1069,Z2223,Z3574,Z4162⟩,⟨(R u18 Z1290 18),(R (R Z2620 u55 55) u59 59),Z3827,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1367 u31 31) u59 59),Z2719,Z3881⟩,⟨Z521,Z1617,Z2965,(R Z3997 u109 109)⟩,⟨Z926,Z2011,Z3325,(R Z4083 u109 109)⟩,⟨Z1130,Z2339,Z3641,Z1130⟩⟩,⟨⟨(R u1 Z205 1),Z1404,Z2779,Z3911⟩,⟨(R u15 Z621 15),(R u98 Z1740 98),Z3004,(R Z4019 u96 96)⟩,⟨(R u18 Z974 18),Z2074,Z3464,(R Z4126 u109 109)⟩,⟨Z1199,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3735,Z1199⟩⟩,⟨⟨(R u39 Z310 39),Z1464,(R u127 (R u119 Z2850 119) 127),(R Z3933 u76 76)⟩,⟨Z701,(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨Z1032,(R u98 Z2148 98),Z3525,Z4150⟩,⟨Z1259,(R u34 (R u18 Z2561 18) 34),Z3792,Z1259⟩⟩,⟨⟨(R u1 Z421 1),Z1502,Z2897,Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),(R (R Z3226 u125 125) u128 128),Z4061⟩,⟨(R u18 Z1077 18),Z2232,Z3582,Z4166⟩,⟨(R u18 Z1303 18),Z2652,Z3837,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1389 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨Z528,(R (R Z1630 u16 16) u31 31),Z2971,Z4007⟩,⟨Z937,(R u39 Z2021 39),Z3335,Z4097⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2368 112),Z3684,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),Z1412,Z2787,Z3915⟩,⟨(R u15 Z631 15),(R u39 Z1751 39),Z3016,Z4026⟩,⟨(R u18 Z985 18),Z2083,Z3489,(R Z4130 u109 109)⟩,⟨Z1211,Z2499,Z3741,Z1211⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1473 u31 31) u61 61),Z2872,(R Z3937 u76 76)⟩,⟨(R u15 Z735 15),(R u39 Z1854 39),(R Z3123 u128 128),Z4045⟩,⟨Z1044,(R u98 Z2158 98),Z3540,Z4154⟩,⟨Z1267,(R u98 (R u82 Z2587 82) 98),Z3803,Z1267⟩⟩,⟨⟨(R u65 Z441 65),Z1509,Z2922,Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),(R u63 Z3265 63),(R Z4065 u96 96)⟩,⟨(R u18 Z1087 18),(R (R Z2273 u76 76) u107 107),Z3596,(R u18 Z1087 18)⟩,⟨(R u82 Z1319 82),Z2656,Z3847,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1393 u95 95) u123 123),Z2755,Z3899⟩,⟨Z532,(R u34 (R u1 Z1668 1) 34),Z2989,Z4011⟩,⟨Z948,(R u112 Z2054 112),Z3424,(R Z4117 u107 107)⟩,⟨(R Z1176 u95 95),Z2374,Z3706,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1424,Z2795,(R Z3920 u76 76)⟩,⟨Z637,(R u39 Z1765 39),Z3091,Z4030⟩,⟨(R u82 Z1007 82),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3496,Z4142⟩,⟨Z1235,Z2525,Z3765,Z1235⟩⟩,⟨⟨Z363,Z1490,(R Z2880 u55 55),Z3942⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1872,(R Z3198 u61 61),Z4049⟩,⟨Z1057,(R (R Z2191 u47 47) u59 59),Z3553,Z4158⟩,⟨Z1280,Z2610,Z3813,Z1280⟩⟩,⟨⟨(R u65 Z449 65),Z1515,(R (R Z2938 u59 59) u61 61),Z3982⟩,⟨(R u82 Z909 82),Z1955,(R u63 Z3271 63),(R Z4072 u96 96)⟩,⟨(R u82 Z1107 82),(R (R Z2297 u47 47) u61 61),Z3616,(R u82 Z1107 82)⟩,⟨(R u82 Z1332 82),Z2678,Z3860,(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
