import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2511220 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 16913309820) (lf 548875) (lf 548875)) (lf 8707709976289488486540) (lf 114912858300615) (lf 7785300018)) (node (lf 14026940557) (lf 16443154611) (lf 48384350765078) (lf 3350935)) (node (lf 1269787) (lf 102816351084699) (lf 14967038159) (lf 15369109520)) (node (lf 127005875298439) (lf 127008023060679) (lf 59380809351210) (lf 11677491246))) (node (node (lf 4764917767) (lf 3288719405) (lf 5436416017) (lf 2039929)) (node (lf 14161207443) (lf 101717107957927) (lf 5973401685) (lf 3326247)) (node (lf 1826967) (lf 4094074909) (lf 893029) (lf 15369175064)) (node (lf 15637749927) (lf 7047159881) (lf 1941613) (lf 126456051843126))) (node (node (lf 1812062219) (lf 132503030800529) (lf 696403) (lf 136904768684216)) (node (lf 47830433718279) (lf 3825639449) (lf 119311441666201) (lf 3342661)) (node (lf 1859747) (lf 4026990640) (lf 127558852821190) (lf 126454307012636)) (node (lf 90068884478223274941366282) (lf 58829174300683) (lf 139104396091565) (lf 14362001475))) (node (node (lf 95118293049483) (lf 102816485367955) (lf 14564368595) (lf 139105067180221)) (node (lf 14429642899) (lf 1116994424628641944) (lf 1810525) (lf 3309933)) (node (lf 56628540153895) (lf 1876181) (lf 132506789404873) (lf 14362632278)) (node (lf 3288703019) (lf 7315628109) (lf 62129386946608) (lf 14362124374)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 26941189316623) (lf 122059751022790) (lf 8121131093)) (node (lf 1204243) (lf 16443220149) (lf 119311441748167) (lf 3326223)) (node (lf 10537361555) (lf 846779546229620890) (lf 6174736464) (lf 136349106503696)) (node (lf 8486322021408760414342) (lf 127007486173319) (lf 130307900334251) (lf 15369355310))) (node (node (lf 11208417415) (lf 3288702993) (lf 114912858316945) (lf 66527500640313)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 5973401625) (lf 3326251)) (node (lf 1286289) (lf 8389107741) (lf 1941733) (lf 136349643374616)) (node (lf 15637881001) (lf 15638012103) (lf 68726792478797) (lf 138550679928886))) (node (node (lf 5033385995) (lf 1080961228892078224) (lf 679955) (lf 16846250171)) (node (lf 10256632912558071889926) (lf 8120639513) (lf 977398781112287384) (lf 3162443)) (node (lf 1417379) (lf 4026990640) (lf 127008761233574) (lf 138548935098396)) (node (lf 129204361732267) (lf 113813212455051) (lf 9298240007368016167084) (lf 15704342595))) (node (node (lf 43431850270731) (lf 837769598262853778) (lf 14832836821) (lf 1139548161054703804)) (node (lf 14429905047) (lf 33539064487963) (lf 761885) (lf 3309941)) (node (lf 56628540137479) (lf 56630151028807) (lf 136905372803273) (lf 15435874339)) (node (lf 4094042157) (lf 14832771277) (lf 132506789224625) (lf 131955757547606)))) (node (node (node (node (lf 89070240874630) (lf 136355548954736) (lf 89070240874630) (lf 89070240874630)) (lf 25841342136334) (lf 44535523155985) (lf 139104933028053)) (node (lf 3422773267) (lf 31339772796967) (lf 118211661586583) (lf 3178789)) (node (lf 12550627475) (lf 9224218816401005428890) (lf 1859683) (lf 10939990040)) (node (lf 3825541159) (lf 1035941177416278150) (lf 138004481728683) (lf 136351119769646))) (node (node (lf 9740205152083657170950) (lf 7583703057) (lf 132505178579089) (lf 66527433523256)) (node (lf 117108525703317) (lf 100617260679318) (lf 5973385241) (lf 3326265)) (node (lf 1335331) (lf 103916399599773) (lf 57181517660230) (lf 95667980976156)) (node (lf 32438747504683) (lf 15638143177) (lf 110016824868412175078228012) (lf 12483076154))) (node (node (lf 13624254603) (lf 3557187603) (lf 14363025554) (lf 68727329366077)) (node (lf 118207768879251) (lf 101717107875993) (lf 6241804363) (lf 3162467)) (node (lf 1876137) (lf 811075) (lf 62129454243881) (lf 12215148598)) (node (lf 129205167055019) (lf 128656552321162) (lf 1974385) (lf 117661569302606))) (node (node (lf 43433863536651) (lf 7852171315) (lf 14832803989) (lf 1139544861982818492)) (node (lf 48932092846089) (lf 32989308665882) (lf 8389369933) (lf 3219847)) (node (lf 100617059377319) (lf 56630151012359) (lf 8855486620552901755048) (lf 16107044899)) (node (lf 11879686315) (lf 1695823) (lf 132506722107568) (lf 15436914790)))) (node (node (node (lf 1543626759) (lf 11812593834) (lf 62127843434513) (lf 1135043461982748884)) (node (lf 12013707411) (lf 30790016974886) (lf 972895731106496662) (lf 3309861)) (node (lf 414364153013288980) (lf 4094124077) (lf 128658163130530) (lf 10201096216)) (node (lf 7046897705) (lf 5973286983) (lf 1126029664987136170) (lf 113261912113206))) (node (node (lf 900803498022609030) (lf 97318524493969) (lf 1080978823225868432) (lf 136905574121688)) (node (lf 954862087250813074) (lf 3825655833) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 811043) (lf 139100905906333) (lf 128108608643271) (lf 113260167282716)) (node (lf 58827831894059) (lf 5302231115) (lf 132507057873069) (lf 131953878499386))) (node (node (lf 909820593553113227) (lf 3959840787) (lf 7852433491) (lf 68727262117948)) (node (lf 100615582834823) (lf 136901614182553) (lf 6174687306) (lf 3309929)) (node (lf 1026919682631073954) (lf 1745097) (lf 108807456308923179341512744) (lf 1335363)) (node (lf 8633913991695816810658) (lf 7315497035) (lf 62129454063665) (lf 128656685744206))) (node (node (lf 1187857) (lf 7852236853) (lf 48934106587159) (lf 3187075)) (node (lf 119307280507017) (lf 103916399648923) (lf 139103053652125) (lf 100065222246416)) (node (lf 127005875314855) (lf 98531217821732469624815622) (lf 59930565173323) (lf 16912449571)) (node (lf 12685025453) (lf 43985767317574) (lf 7852417075) (lf 16108003440))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128658296356966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1433647) (lf 999913480378728646) (lf 6577340466)) (node (lf 114910844559501) (lf 12685090997) (lf 48384350666774) (lf 3293449)) (node (lf 3959660571) (lf 138001260109995) (lf 1827031) (lf 126453501706256)) (node (lf 6715398561535624495238) (lf 118210990497927) (lf 59380809154602) (lf 113261375242286))) (node (node (lf 4765048839) (lf 3288719401) (lf 7583965201) (lf 66528306077785)) (node (lf 12013756563) (lf 101717107957911) (lf 66526426882133) (lf 3162411)) (node (lf 14966546583) (lf 8389107765) (lf 958565) (lf 126454038577176)) (node (lf 12416589993) (lf 5973286921) (lf 68727060930667) (lf 128655075131446))) (node (node (lf 2885804043) (lf 797232803100295312) (lf 5704933395) (lf 1121530463204868280)) (node (lf 47832447000599) (lf 8120639541) (lf 136903762043033) (lf 3162439)) (node (lf 368681) (lf 491576) (lf 127558852821158) (lf 128653330300956)) (node (lf 90068884532266470469812234) (lf 7181262859) (lf 132507057627309) (lf 827459))) (node (node (lf 112711552868493) (lf 102816619585683) (lf 14832804051) (lf 139104664527069)) (node (lf 118209782145171) (lf 1116994424494424216) (lf 761941) (lf 3342701)) (node (lf 30239724199943) (lf 125358554317000) (lf 132506789404841) (lf 1876003)) (node (lf 4094009387) (lf 14027432139) (lf 132507057856721) (lf 15369683030)))) (node (node (node (node (lf 1204363) (lf 131957099724906) (lf 1204363) (lf 1204363)) (lf 26391433527334) (lf 122059683872966) (lf 8121131061)) (node (lf 1812127763) (lf 16443154581) (lf 119311441748119) (lf 3162391)) (node (lf 10537361547) (lf 1126003273486450858) (lf 753752) (lf 138548129792016)) (node (lf 8486322024707295297670) (lf 127008023044231) (lf 138004616011979) (lf 126455514972206))) (node (node (lf 13355901063) (lf 7583703085) (lf 132505178595529) (lf 66528238960728)) (node (lf 99516339626131) (lf 101167352135846) (lf 66526426882121) (lf 3211569)) (node (lf 1253521) (lf 95509714816837451367415836) (lf 2007269) (lf 138548666662936)) (node (lf 15637749897) (lf 13490512009) (lf 68727060930637) (lf 12482797626))) (node (node (lf 5033517067) (lf 1466419) (lf 118211795902611) (lf 138555311341754)) (node (lf 10256777027746147745798) (lf 94300641405253634983526424) (lf 1117012018962530456) (lf 3244369)) (node (lf 1482915) (lf 581699) (lf 1908841) (lf 11677319203)) (node (lf 102815948431499) (lf 129206509461643) (lf 8855504637150434525356) (lf 16107044931))) (node (node (lf 25839664226311) (lf 1482805) (lf 16443449557) (lf 1139548161054572732)) (node (lf 118209782145159) (lf 33539064422427) (lf 8389369885) (lf 3342709)) (node (lf 88858040197222780681601030) (lf 56630687899719) (lf 136905372803241) (lf 15436374118)) (node (lf 3288702989) (lf 15906513101) (lf 132506990739664) (lf 136353804124246)))) (node (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 97318524510375) (lf 5436465225) (lf 139104933028021)) (node (lf 5570453523) (lf 31339772796951) (lf 999917878962176198) (lf 3195173)) (node (lf 12550627467) (lf 1126002723126591642) (lf 7181492323) (lf 95667712540696)) (node (lf 7046766631) (lf 1035945575462789254) (lf 129207851638955) (lf 138550143057966))) (node (node (lf 84122371432583) (lf 91882494582086001678942224) (lf 132505178546321) (lf 136905641238745)) (node (lf 117110136316053) (lf 1515577) (lf 8120901705) (lf 3277117)) (node (lf 319523) (lf 139100906021037) (lf 57181517660198) (lf 100066027552796)) (node (lf 58827026571307) (lf 14564270217) (lf 110016824881924623227781164) (lf 15369453626))) (node (node (lf 11476885643) (lf 32439284424723) (lf 1744981) (lf 68726792364093)) (node (lf 10268893319) (lf 136901614297257) (lf 6241804315) (lf 3309923)) (node (lf 1482925) (lf 696387) (lf 66527500755017) (lf 12482723875)) (node (lf 129204361715851) (lf 1679437) (lf 62129722695761) (lf 13825253454))) (node (node (lf 43433863536647) (lf 4094107701) (lf 16443416725) (lf 2056415)) (node (lf 10268893333) (lf 32989308600346) (lf 6241755165) (lf 83572547584016)) (node (lf 96218610196615) (lf 56630687883271) (lf 9150634525732254580904) (lf 16107462768)) (node (lf 12684992683) (lf 44535523139655) (lf 1085497268139327664) (lf 15704342629)))) (node (node (node (lf 2617368583) (lf 11812593830) (lf 7583965261) (lf 1135043461982748852)) (node (lf 14161191059) (lf 30790016974870) (lf 999917878962077846) (lf 3326245)) (node (lf 414364153013288972) (lf 4094124061) (lf 1876069) (lf 113259898847256)) (node (lf 11879653543) (lf 7047028807) (lf 1062978719843958954) (lf 117659958689846))) (node (node (lf 900812294115631238) (lf 132503030849705) (lf 1728595) (lf 136905574121656)) (node (lf 954862087519248530) (lf 8120639543) (lf 136903762043093) (lf 3227973)) (node (lf 1368227) (lf 851282596235411612) (lf 128108608643239) (lf 117658213859356)) (node (lf 58827026554891) (lf 7181279307) (lf 139104127639757) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 92484965266054652776169490) (lf 6241853525) (lf 68726725247036)) (node (lf 118207768879239) (lf 833265998702641304) (lf 6174687258) (lf 3342697)) (node (lf 1368103) (lf 1876169) (lf 108807751456828358694338600) (lf 13825064995)) (node (lf 8633859947400709554314) (lf 6241787981) (lf 62129655578704) (lf 131955220676686))) (node (node (lf 44533509398541) (lf 12416622771) (lf 48934106488855) (lf 3195139)) (node (lf 14563877013) (lf 138001394393267) (lf 121510263619740) (lf 102264245534736)) (node (lf 100617059360903) (lf 118211393167559) (lf 59930565173291) (lf 16912769148)) (node (lf 11879686285) (lf 43985767317518) (lf 6644457523) (lf 16643981413))))) (node (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 26941189349415) (lf 114363102478534) (lf 2007157)) (node (lf 14027202705) (lf 12416622741) (lf 47834259308566) (lf 3326217)) (node (lf 3959644179) (lf 138001260109979) (lf 1827023) (lf 128652524994576)) (node (lf 8486322024707362447522) (lf 127008023109831) (lf 58830449360938) (lf 117659421818926))) (node (node (lf 11208302727) (lf 3288719377) (lf 101553901283135817486237712) (lf 66528306077753)) (node (lf 14161240211) (lf 101717107859607) (lf 5973401673) (lf 3244331)) (node (lf 14899429526) (lf 4094009373) (lf 1876195) (lf 128653061865496)) (node (lf 15637815465) (lf 14027399367) (lf 62129722712141) (lf 131953610063926))) (node (node (lf 5033287691) (lf 1080961229026328720) (lf 712787) (lf 16980599019)) (node (lf 47832446984211) (lf 3825541145) (lf 136903762026649) (lf 3211591)) (node (lf 10773348927599370633250) (lf 491568) (lf 1044962122311188646) (lf 131951865233436)) (node (lf 102816082665643) (lf 99740291179273090748661770) (lf 139104127393965) (lf 1876035))) (node (node (lf 918828892453707914) (lf 819754100241744018) (lf 16443416787) (lf 139104664527037)) (node (lf 12282159239) (lf 1531963) (lf 761933) (lf 3285391)) (node (lf 56628540203047) (lf 1630279) (lf 136904835915977) (lf 1335397)) (node (lf 3020251149) (lf 14832738507) (lf 132507057856689) (lf 126458199326806)))) (node (node (node (node (lf 1335435) (lf 136355146301546) (lf 1335435) (lf 1335435)) (lf 26391433527310) (lf 1712209) (lf 8389566517)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 122610110881991) (lf 3293463)) (node (lf 12550643867) (lf 1126003273486450842) (lf 753744) (lf 85772107743256)) (node (lf 1384489) (lf 1035945575865450695) (lf 138004616011947) (lf 128654538260526))) (node (node (lf 13356032135) (lf 3288670225) (lf 114912858284177) (lf 66528238960696)) (node (lf 117108525670547) (lf 101167352135830) (lf 66526426882073) (lf 3326259)) (node (lf 10537345169) (lf 103916399665309) (lf 1892455) (lf 10469269532)) (node (lf 8560118009301034123400) (lf 14564335817) (lf 68727060930605) (lf 113262180548666))) (node (node (lf 10403029131) (lf 3691421747) (lf 14363033811) (lf 2072701)) (node (lf 10268893331) (lf 101717107974297) (lf 1117012018962432152) (lf 3211609)) (node (lf 1417385) (lf 614467) (lf 66528037642343) (lf 11678277678)) (node (lf 129205167038635) (lf 128656686547147) (lf 9298226494919463764140) (lf 16643981379))) (node (node (lf 43431850270727) (lf 3825639475) (lf 14564368533) (lf 1139548160517701820)) (node (lf 7896026202252887867526) (lf 32439015923739) (lf 8389369941) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 136904835670185) (lf 15704342563)) (node (lf 7315267629) (lf 15906611405) (lf 132506990739632) (lf 138552827412566)))) (node (node (node (node (lf 2617319431) (lf 138555109113976) (lf 2617319431) (lf 2617319431)) (lf 96768768688294) (lf 7583965263) (lf 136905641074869)) (node (lf 10134659219) (lf 31339772698647) (lf 8191327264458147414166) (lf 3227941)) (node (lf 837755303000948874) (lf 1548349) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 3825606697) (lf 1646665) (lf 138004481532075) (lf 102266795671606))) (node (node (lf 92918464454791) (lf 97318524526737) (lf 1080978823360118984) (lf 136905641238713)) (node (lf 117110136348821) (lf 3825655861) (lf 5973286937) (lf 3350935)) (node (lf 352291) (lf 139100906021021) (lf 57181517430822) (lf 102265050841116)) (node (lf 58827831877675) (lf 15638012041) (lf 139104396091627) (lf 126456320278586))) (node (node (lf 13624369291) (lf 3959873587) (lf 5973385299) (lf 68727262249052)) (node (lf 12282175639) (lf 136901614297241) (lf 6241738779) (lf 3342691)) (node (lf 1876141) (lf 11953940565911115726914) (lf 66527500754985) (lf 12483584058)) (node (lf 129205167022219) (lf 5436448843) (lf 62129722695729) (lf 15369617486))) (node (node (lf 9961448974183116652550) (lf 3825639445) (lf 9003002018649834406036) (lf 2048222)) (node (lf 12416393367) (lf 32438948806682) (lf 8389369885) (lf 85771570872336)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 9150666052578913616040) (lf 16643981347)) (node (lf 11611234445) (lf 44535523106831) (lf 7852548179) (lf 15705350250)))) (node (node (node (lf 4764852231) (lf 11745444006) (lf 5436448785) (lf 1117027413064843444)) (node (lf 10403111059) (lf 30790016876566) (lf 999917328870719638) (lf 3162407)) (node (lf 8117414155484147122316) (lf 8389107771) (lf 827491) (lf 117657945423896)) (node (lf 12416524455) (lf 5973352521) (lf 1126029664986939562) (lf 12214640694))) (node (node (lf 900812294652502150) (lf 132503030849681) (lf 5839167571) (lf 136905573990584)) (node (lf 1237015) (lf 66524279136297) (lf 119311441764505) (lf 3260741)) (node (lf 1400995) (lf 1135011022027194524) (lf 128108608413863) (lf 10469810204)) (node (lf 58827831861259) (lf 7181295691) (lf 139104127639725) (lf 138550948364346))) (node (node (lf 95117487743115) (lf 102816619602099) (lf 5973385237) (lf 139105067245805)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 6174621722) (lf 3178861)) (node (lf 30239724216359) (lf 1745101) (lf 108807751488355205353373736) (lf 13825761358)) (node (lf 8633913990596238000266) (lf 7315529805) (lf 62129655578672) (lf 136353267253326))) (node (node (lf 360314359609671692) (lf 12685058227) (lf 47834326425623) (lf 3293443)) (node (lf 14564139161) (lf 103916399583387) (lf 138553297895580) (lf 113259361976336)) (node (lf 127005875364007) (lf 127007486189767) (lf 59930564976683) (lf 100067235512366)) (node (lf 15906250925) (lf 43985767284750) (lf 7785431122) (lf 16644874360))))) (node (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 26941189349391) (lf 122059751022794) (lf 8389599349)) (node (lf 936845489248239752) (lf 16443187381) (lf 122610110882003) (lf 3211535)) (node (lf 3959644171) (lf 138001260044443) (lf 6241853521) (lf 131951059927056)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 138004616012003) (lf 11677769774))) (node (node (lf 13355786375) (lf 7583703087) (lf 132505178595533) (lf 66528305946681)) (node (lf 14161436819) (lf 100617327796375) (lf 8120901719) (lf 3309867)) (node (lf 1286297) (lf 8389107757) (lf 1908965) (lf 131951596797976)) (node (lf 12416524425) (lf 14564270279) (lf 62129722712109) (lf 136351656640566))) (node (node (lf 2885902347) (lf 1080961229026295952) (lf 5839151123) (lf 16980598971)) (node (lf 47832446984199) (lf 8120639529) (lf 136903761928345) (lf 3342663)) (node (lf 1384611) (lf 458800) (lf 127558852591782) (lf 136349911810076)) (node (lf 96218878664843) (lf 129206509478091) (lf 9298240007368016167116) (lf 15435874371))) (node (node (lf 918828892453732493) (lf 837768498751226002) (lf 14295916693) (lf 1139548161054703836)) (node (lf 14429642887) (lf 33539064487979) (lf 1024093) (lf 3277173)) (node (lf 56628003266567) (lf 47834058006599) (lf 136904835915945) (lf 1876131)) (node (lf 7315234859) (lf 15906480331) (lf 132507057660081) (lf 128657222615126)))) (node (node (node (node (lf 1335443) (lf 138554169589866) (lf 1335443) (lf 1335443)) (lf 26391433494542) (lf 5436465229) (lf 112434676557187076642734132)) (node (lf 5570224147) (lf 1499191) (lf 119311441649815) (lf 3326231)) (node (lf 102814874558603) (lf 1126003273486385306) (lf 720976) (lf 10200834072)) (node (lf 3288670247) (lf 963883583378350214) (lf 130307900137643) (lf 131953073193006))) (node (node (lf 891803995751907463) (lf 7583703081) (lf 132505178595473) (lf 66528238829624)) (node (lf 99516339658901) (lf 101167352037526) (lf 8120901717) (lf 3211577)) (node (lf 10470228112) (lf 139100906021045) (lf 57731273482279) (lf 10940022812)) (node (lf 1400875) (lf 15638077641) (lf 110016382146554406048989228) (lf 117660227125306))) (node (node (lf 11476770955) (lf 3959857203) (lf 14228807826) (lf 68727329366109)) (node (lf 100615582834835) (lf 136901614297269) (lf 1117012018828214424) (lf 3318163)) (node (lf 1482921) (lf 680003) (lf 62129454243913) (lf 12214255651)) (node (lf 102816082649227) (lf 113263389532298) (lf 9298240007367613317292) (lf 16912449603))) (node (node (lf 43433863553039) (lf 4094074931) (lf 16443482325) (lf 9335178535360133824700)) (node (lf 1253401) (lf 32989308665898) (lf 6241820701) (lf 3187075)) (node (lf 88859811120682653817520134) (lf 47834057990151) (lf 9150666052579048063176) (lf 15704809578)) (node (lf 7315365933) (lf 15906480269) (lf 132506990543024) (lf 15435874405)))) (node (node (node (lf 4764803079) (lf 96768768688294) (lf 5436465169) (lf 139104664330421)) (node (lf 10403094675) (lf 30239992635415) (lf 999917878962176150) (lf 3260709)) (node (lf 1286173) (lf 4094124085) (lf 126459139874978) (lf 102264782405656)) (node (lf 7046832169) (lf 5436416071) (lf 1126029664987136202) (lf 12214362166))) (node (node (lf 92919001325703) (lf 132503030849709) (lf 941365585509941392) (lf 136904835801273)) (node (lf 954848893111279762) (lf 3825655849) (lf 8120901657) (lf 3178821)) (node (lf 417827) (lf 139100905971869) (lf 56631426072614) (lf 10469531676)) (node (lf 32438747488267) (lf 1663051) (lf 132507057873101) (lf 128655343566906))) (node (node (lf 13624500363) (lf 3691405331) (lf 6241820755) (lf 68727262249020)) (node (lf 14429659287) (lf 136901614280857) (lf 5570650139) (lf 3211625)) (node (lf 1876149) (lf 1679561) (lf 66528037642281) (lf 548899)) (node (lf 6862972516324592599178) (lf 6241755211) (lf 62129722499121) (lf 126457662455886))) (node (node (lf 9961593089371192508422) (lf 7852204085) (lf 1761367) (lf 3162371)) (node (lf 14563877015) (lf 103916399648939) (lf 139103053717661) (lf 95667175669776)) (node (lf 100616656707719) (lf 98531217785703672605851654) (lf 1925227) (lf 16644333688)) (node (lf 15906218155) (lf 43435743043599) (lf 7852548147) (lf 16107044965)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 7583965257) (lf 1135041811574325428)) (node (lf 12013723795) (lf 30239925518358) (lf 1777753) (lf 3211559)) (node (lf 1826971) (lf 68723570860061) (lf 860261) (lf 10201374744)) (node (lf 11342766217) (lf 7047094345) (lf 1126029114627145898) (lf 15369420854))) (node (node (lf 1138699) (lf 132503030833297) (lf 5839167571) (lf 1121530463204868280)) (node (lf 47830433718291) (lf 66524279136281) (lf 136903762043081) (lf 3293509)) (node (lf 1466531) (lf 4094107697) (lf 127008828350631) (lf 15369207836)) (node (lf 90067113590792198824411146) (lf 5302214667) (lf 139104396091597) (lf 13825065027))) (node (node (lf 112709673787531) (lf 100617462112403) (lf 7852499029) (lf 139105067180253)) (node (lf 12282159251) (lf 1116994424628740248) (lf 5503533082) (lf 3244397)) (node (lf 56628003282983) (lf 1876173) (lf 136905372803303) (lf 14362001443)) (node (lf 1417261) (lf 5436448781) (lf 62129655382064) (lf 138552290541646))) (node (node (lf 360314359609671688) (lf 12148170901) (lf 48384350765126) (lf 3326211)) (node (lf 7969822186296669536392) (lf 138001394393259) (lf 138553297830044) (lf 117657408552976)) (node (lf 127005338427527) (lf 113812943986823) (lf 59380809351242) (lf 102266258800686)) (node (lf 15906349229) (lf 43435675926542) (lf 7785431090) (lf 16912449637))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bda40bc5210b61 0xfe240cc231044e 0xd44298481b882a 0x4e4299481d8696) (w 0xeb41b1481f8266 0x102c1d284069043 0x209625b87229047 0x209e40884b70e4d)) (q (w 0x201a414c429080d 0x13041b14825904a 0x20ae2a6862a8983 0x20b640284230e05) (w 0xab2417c19d0559 0x6842ba48318566 0x20d61f188209067 0x10b41b148378812))) (q (q (w 0x1bb436f44298852 0x20ee2d886951073 0xd542d888390d75 0x20e60e8821c8b63) (w 0xd1a41ec1650415 0x13a43a2483f844e 0x210e18d87449083 0x102a422c4230a1d)) (q (w 0x6e41064837906e 0x2126253850e908f 0x1cea425c7af0f76 0x12dc38e84e9024e) (w 0x2136287850d094e 0x143c427c6290bc1 0xe143814851868e 0x3a409248538dfe)))) (q (q (q (w 0x215e15d829890ab 0x19cc21383c90805 0x216e18e834090b3 0x126a42ec0250079) (w 0xd8a42fc3a5075a 0x21861d28391084e 0x218e0f981f70cd1 0x17b2432c5b50bd5)) (q (w 0x118441a48678abe 0x21ae0be854290d3 0x165a436c4c30c81 0x1d84008486f8b6a) (w 0x21ce3bd801090e3 0x42c3aac7550021 0x1a0436048758212 0x100a43bc69b06aa))) (q (q (w 0x12f42604879870a 0x21ee0be82168983 0x4243ec2b30539 0x199a3b3c3630ece) (w 0x4243fc5290a56 0xaec3f547518ea2 0x5f415848818f36 0x221612a829e9107)) (q (w 0x221e3cd84a70f4d 0x1a4a444c4c30c79 0x1abe0a286af0de2 0x1d863f1876102b1) (w 0x19a2445c6b706a9 0x562446c5290a56 0x1a6a3bdc8010ef6 0x1b04340c1450d02))))) (q (q (q (q (w 0x87213ac35504ea 0x1a6e0e2830b0542 0xc2a400c6470ce9 0xac2447c30d00a6) (w 0x492448c13b027e 0x141409248938226 0x20ee41d8144912b 0x204a44bc25505e1)) (q (w 0x1f9244cc8090abe 0x151a44dc7e90abe 0x87244ec1750ac6 0xe4c02b889f82fa) (w 0x1d22450c409080e 0xd12451c31d0636 0xc6c3a048a58652 0x73c10e48a78f6a))) (q (q (w 0x1d0c194880e9153 0x22b62a685349157 0x1abe3fd86af0595 0x42457c74d0021) (w 0x1d7400848919122 0x22c60e782188ebb 0x125a430c8610be1 0x22d625e88b38896)) (q (w 0x15ca0c3c13b030d 0x22de2f785ed075e 0x18ea45cc28104cd 0xab245dc5270a56) (w 0x22fe06788bd84c6 0x23061d683b10be1 0x102c1d683e30871 0x129c3c848c38812)))) (q (q (q (w 0xfac2e748c58f0a 0xd7421c48c78a52 0x53c16f48c986b2 0x8941a342df85c2) (w 0x232e1f183d085c3 0x1022466c4090816 0x181c32c48cf870e 0x234e003811491a3)) (q (w 0x4246ac1a30485 0x173246bc0e701c2 0xa0c18648d98a52 0x1bbc33b48db84f6) (w 0x514001869111bb 0x23860d981bb11bf 0xaa2471c2bb1019 0x19dc00148e58496))) (q (q (w 0xe941c946778cf2 0x239e01584088cf3 0x101a474c6070c01 0x77233cc40b0cf2) (w 0x23ae10e821b03e2 0x872476c2550535 0x23ae475813b027a 0x23be15c82bb0e51)) (q (w 0x1e420c2c13b0309 0xd8a478c7bb0372 0x59429b48f38856 0x504292851691eb) (w 0x14c02a859e8a2f 0x14be297829891ef 0x166247cc2bb068d 0x74410c48fb8b6a)))))) (q (q (q (q (q (w 0x181418a866a91fb 0x24062da866691ff 0x1872481c2550c05 0x1814335490588d6) (w 0x862484c4e1120f 0x24360f9890b83f2 0x1872487c19b0431 0x14c10e49118502)) (q (w 0x10bc097491391d6 0x245e2158408922b 0x19b248cc5e70b95 0x15842f5491b8b42) (w 0x247e2d0857e923b 0x17c2490c5a10bd5 0x11bc3364923843e 0x1b2637786c8924b))) (q (q (w 0x19aa493c6070fbd 0xea40d649298c22 0x894383492b8756 0x80c113892d8f1e) (w 0x24b640c892c925f 0x492498c5a30cb5 0xe9c1c849338052 0x177a49ac49d092e)) (q (w 0x20bc0c349378b46 0x24e61c2840a905f 0x24ee014802d0939 0x92249ec46906c5) (w 0x21a424d493f82a6 0x17bc0d2857290d3 0xecc1b149418bd6 0x1541e8494388d6)))) (q (q (q (w 0xcee0fc833a928b 0xac24a3c3870939 0x53417149498496 0x1904143861e9297) (w 0x12b4317494d8c72 0x534122494f8c0e 0x152c3204245848e 0x113a4a8c2b3048f)) (q (w 0x6a42b8495388c6 0x19024aac6390c7a 0x71c12481a3034a 0x8724abc21b043a) (w 0x19242cb495983a6 0x20be41782b092b7 0x1ada388c7110021 0x1ade1aa800311ba))) (q (q (w 0x25320a3c1470021 0x113a46ec6390a56 0x257e24d895d88c2 0x152c31d4961893a) (w 0x21de43b814492c7 0x1cea4b2c46b0ccd 0x24ac1c949678206 0x25a61d3838e9257)) (q (w 0x13f627e835d09fd 0x13fe31c81a90c79 0xab24b5c53f0a2d 0x181c317496d84be) (w 0x25c627384d892df 0x25ce1dc83bf0d6d 0x25d61d783a50a8d 0x17324bbc3290685))))) (q (q (q (q (w 0xbb430145cd87da 0x123c23a49798b0a 0x11143cd497b8922 0x168c2bf497d8a06) (w 0x9c1d5803c92ff 0x17c24c1c1a71303 0x10f435b49858abe 0x152c2f8443d888e)) (q (w 0xd1c318821f088f 0x7f42e649878592 0x5624c4c5f10bd6 0x5fc0ba8011038e) (w 0x17b42e183629317 0xa24185498d9182 0xe1424e498f8502 0x139c26e49918a02))) (q (q (w 0x243e487821c9327 0x165a4cac055080d 0x26661e389978b76 0x266e2a7841f0bb5) (w 0x150a4cec4150bb5 0x143a4cfc1790ac6 0x66c0c349a18826 0x269627a850a9347)) (q (w 0x13a43c983350e61 0x139c28549a789ce 0x1b0636083549353 0x1e3c4d5c54d0a61) (w 0x26be2f18638935b 0x26c6249802b092d 0x124a4d9c31f05e1 0x177a4dac9b10722)))) (q (q (q (w 0xe4c20249b7882a 0xa40c349b98a02 0xaba4ddc2ab055a 0x67432049bd8346) (w 0x150a4dfc5670a86 0x270e2b389c182f2 0xe3a35dc6bb06a9 0x27162a08543005a)) (q (w 0x15224e3c3890a91 0x18e2419c5411066 0x1d3446b49c98abe 0x235e1e384068e9b) (w 0x19624e5c1a10ae1 0x1afc1aa49cd8c0a 0x273e0f685b08d7f 0x14c429b81930ab9))) (q (q (w 0x274e415878e93a3 0x1e2a4d6c9ad0f15 0x15c1e749d393a6 0x1e4a4eac5990b2e) (w 0x275e27084e70cce 0x206a4ecc36d07f1 0x152c31549db86da 0x277e1c2849293bb)) (q (w 0xd0a4f0c55f0bd5 0xd941fe49e38592 0x279e15c834693cb 0x27a615680290555) (w 0x99a42ec19f10b9 0x4ec0c14267827e 0x62e09d818a8307 0x187230cc52b0c31))))))) (q (q (q (q (q (q (w 0x14ac30f461d8a56 0x14660a085188c3f 0x75a132c13f04c9 0x4f40ec41d7827a) (w 0x77609e81dc83b3 0x6220edc13d03b5 0x4fc13441898276 0x186e295861a84d3)) (q (w 0x15ba2e5c5290b95 0x149c2b8456f8a4e 0x15d629385748ae3 0x171a2e7c5290b9d) (w 0x14a42e445c78a52 0x15ce29385728b93 0x101a45cc13f1171 0x140443c49eb8a0a))) (q (q (w 0x250e295894290f3 0x102a482c52b1209 0x14ac48849ed8a0a 0x70609a81c09223) (w 0xde22acc51f0ab1 0xd341e243798696 0x70e09a81c2878b 0x15722adc51f0ab5)) (q (w 0x148c307455d8a3e 0x96e09b825a8c1f 0x16ca0b5c13302d5 0x14842d745b38a42) (w 0x6fe09a81be8b5f 0x5b20b7c13302dd 0xd2c1bb416d8266 0xdd61a5837486ef)))) (q (q (q (w 0x22d228ac1390a29 0x14044a348b581a2 0x24ce2828932928f 0x49248cc5291231) (w 0x1dd435749ef8a06 0x262e09e898a8d5f 0x25ca470c13511c1 0xd3c21e4973869a)) (q (w 0x19f633e8002887b 0xa33fc67f0005 0x1a440a240038cf6 0x1a4634981448cf7) (w 0x512349c6950289 0x1a640a246958d2e 0x1a5e35c8354828b 0x1b421aac6bd06a9))) (q (q (w 0x1bbc36146998dde 0x1a2e377868a8d73 0x1a8a34ec6ef0d39 0x1bc400146a38dde) (w 0x1a4637886908007 0x1a4a34bc6f10d2d 0x1bb435d46938dda 0x1a5637286948d77)) (q (w 0x1a0a1aac6e506a9 0x1b3c34646838d9e 0x19f6367867c8d1b 0x1a1235ec6cf0d7d) (w 0x1ad434446858d6a 0x1a3e35a868e8d13 0x1aa2350c6b50d41 0x1ad435646a98d6a))))) (q (q (q (q (w 0x1ac635a86b08d5b 0x4233fc6b50cfd 0x52c008413b8276 0x5060a080108297) (w 0x42098c1310021 0x4fc008413d827a 0x5260a48010827f 0x4235ac7590021)) (q (w 0x1dac00846bf8eca 0x1b3e3b980108d87 0x42368c72f0021 0x1dbc00846e58eee) (w 0x2600481588023 0x562006c00d02b1 0xd4428a400f801e 0x149428c41598a3a))) (q (q (w 0x146623289108a2b 0x2282376c3eb1231 0x128c35e46ef800a 0xef44ec44a38956) (w 0x5342b985f08957 0x1bc64a088d903fa 0x18b2397c1031365 0x1d662ee8657067e)) (q (w 0x1d960068009027d 0x17ba3b5c31b0685 0xe7443b476f87da 0x154c2aa88768ee7) (w 0x228602981da8eef 0x244600380a1105d 0xc4c18681f303b5 0x26ce2df89409233)))) (q (q (q (w 0x17ac2f881fd11b1 0x19ac0ff85ca93b3 0x27ce086830c93e3 0x196a4fac3270d01) (w 0x1ada4fbc31f09d6 0x1a024fcc36f06ce 0x87c1a349fb832e 0x22ba4ffc5ef13fb)) (q (w 0x2806006800f0012 0xd12418c24b1061 0x157c2f88a03843e 0x281e0cd82aa940b) (w 0x2826036837107f9 0xfe2505c44912e5 0x4441324a0d86ca 0x1952507c30f0616))) (q (q (w 0x284626c85fd0af2 0x14509c3930811 0x285e20383d1142b 0x196439785f909b5) (w 0x2866081831f0bf3 0x25ca50dc0c30901 0x287e1b78a1d86ce 0x1b62510c6050bf9)) (q (w 0x16d44ea4a238d7a 0x16bc35e86e0944b 0x1b5c2ac45af83de 0xec07f45598d22) (w 0x16b42d588768daf 0x289e2d185da8b5b 0x19ac2de82831401 0x184427f863d0cce)))))) (q (q (q (q (q (w 0x27c43334a298f12 0x157c4e249f18c22 0x28b621d84969457 0x18f2517c5b90bd9) (w 0x19641598a318c0a 0x28d618e83449467 0x17e627581030bf1 0x19b2488c0a71221)) (q (w 0xa2430e4a378512 0x28ee1de84d89473 0x28e63338a390cd9 0x16ca51ec3e50b2d) (w 0x161451fc57f03ce 0x28063c48a009483 0x269e27089a70cd9 0x11fc26c83f30a11))) (q (q (w 0x291600e83789487 0x291e20a83fb1036 0x1422524c5030ce9 0x11145214a4b882a) (w 0x7433f86c69487 0xfec52384490082 0x105426c84dd1036 0x293606b8496948f)) (q (w 0x17f421d8a4f8a06 0x13dc27c836294a3 0x1b8a52ac66d14a7 0x127c2844a578d02) (w 0x2596234896494b3 0x137a52dc23f1401 0x168c32a497992f2 0x4b440c885094bb)))) (q (q (q (w 0x13a425b87310e26 0x124a40cc50d0a1e 0x29861b28a5f8876 0x2062531c18f0289) (w 0x113a40cc791082a 0x299624d84930142 0x143420b812b0ded 0x29a62b0854094cf)) (q (w 0x299c3894a6b8702 0x299e2858791096e 0x19d2536c5110bfd 0x3740c14a6f8c92) (w 0x13a4093873094e3 0x1e4425b871314e7 0x261c3894a7594ce 0x103420b86f7025a))) (q (q (w 0x13a439887910a1e 0x29d440c878f14ce 0x299e1c085409033 0x29d61d483a50bd5) (w 0x29de2f783af0bd9 0xfe253cc0d70935 0xffa522c3fb148a 0x29ee1b784830032)) (q (w 0x29f61ed83d707f1 0xfe402280190cfd 0xcdc5004a7f87fa 0x17841f089ce9503) (w 0x2a0e2a689cf8bb6 0x2a161f083d70afd 0x2972543c6810db5 0xea42a14a898c0e))))) (q (q (q (q (w 0xccc0ed4a8b8a92 0x10342f54a8d8626 0x2a461c5849a951f 0x2a4e187827d04c9) (w 0xec44324a958626 0x43c1874a97875a 0x3444574a9983aa 0x28c15640d181b6)) (q (w 0x136c174865881b7 0xdb423f42e98c02 0xd641d28a649537 0xd641c08a64953b) (w 0x2a8621d8600953f 0x23fe31788ff0685 0x156a551c6810dd5 0xacc1a14aa5832e))) (q (q (w 0x2aa6206850c954f 0x1a940e04a05940a 0x39c54846938d26 0x2aae073849a8d4b) (w 0x60a511ca230ab5 0x2ab62a18541005a 0xac4157827b04cd 0x2ac60728181155f)) (q (w 0xe061c084bf0935 0x2ace159849f0c79 0xd1a55ac3430a16 0x3844574ab78566) (w 0x10da55cc9b1092e 0x17b42f581a314b6 0x2aee2b4836294b7 0x2af625f84bb06c5)))) (q (q (q (w 0x299a55fc5650a81 0xe9c4e24a678aca 0x13141b14ac18a82 0x11bc4a64ac3898e) (w 0x2082562c55f1392 0x2532410c46907d2 0x2802563c3590ad2 0x184c32081f90346)) (q (w 0x24042af866d0bda 0xb645004ac98b6a 0x152c31c86410c26 0x12a42528713139e) (w 0x1e1c286850f08b6 0xd0a565c64d0f02 0x65c5114acd863a 0x176c2ef83a11447))) (q (q (w 0x239615988e4959f 0x2b4630982cf0c75 0x19b2569c4570d81 0x19aa56ac5bd0666) (w 0x99256bc613065e 0x253256cc30f0146 0x6fa56dc359075e 0x17f20dfc67b0d46)) (q (w 0x152c2a04add8a26 0x2b8620a850c95bf 0xd9440d4ae38f1e 0x2b9621d84d70926) (w 0x1212573c2630561 0x1e3c1b7841514fe 0x181404889c912e6 0x14b40ac85fd0c06)))))))) (q (q (q (q (q (q (q (w 0x1b4c36084450e96 0x1e043c383b90d7a 0x2ba62a585348da7 0x25cc302801f0c72) (w 0x12142d0808b0caa 0x1e2c28b836d0b2e 0x25c41db84db0da6 0x111452184a50942)) (q (w 0x15dc40c874b0f0e 0x18f2575c79309ce 0xc32576c615059e 0x187a577c32d04ba) (w 0x140c3c24af18512 0x2802575c67515d6 0x139c2864af3937e 0x105c09486f695eb))) (q (q (w 0x139c50c873115ea 0x2bac324877f0f26 0x16f419c866c9433 0xedc26c4aeb8c8a) (w 0x28040f8859d15ef 0x138432086130346 0x2b242af89c90bda 0x2b2622286450b6a)) (q (w 0x13a43988aeb1595 0x1e3c20a857709c2 0x12843694ac99592 0x290c26d84d9094a) (w 0x15dc40c84451592 0x13fc54046d39432 0x191433a4a438cd6 0x1e142818a191503)))) (q (q (q (w 0xb4c50046d38da6 0x176c2a5864115a2 0x1902564c5a10b7a 0x2be62b38acb85a6) (w 0x15ac2f681a30c81 0x17fa57ec5b515f7 0xd0c0a2826f0a5e 0x152c32082b30456)) (q (w 0x177c2ed877d0d7a 0x1e1c2d08ac91336 0x1e3c0c6874b0f02 0x704179452f95fa) (w 0x1b741df84d50d46 0x176c1b488171036 0x8ac320854b139e 0x1e1c1a183450566))) (q (q (w 0x105427184e50f02 0x269c336877f062a 0x2bf43c784150a5e 0x290c30286131402) (w 0x138c274873115d6 0x19342bb84e109ca 0x1e2c50c86451032 0x184c50041c18da6)) (q (w 0xf942f7890103e2 0x165c4ea859907c6 0x2b8c32285b515fa 0x286436985170382) (w 0x289a0e0c81907e2 0x1e343c7852f882a 0x11c2d486b68da7 0x16142bf837106d2))))) (q (q (q (q (w 0x157c3c585130a62 0x110422489930da6 0x1d2c3c087871476 0x139c3c683bd1032) (w 0x296c3c745a98a96 0x185432a85a10b46 0x19041ac835d0c0a 0xfc43c4894d0c72)) (q (w 0x16a4273878d1032 0x269a35bc1c10f26 0x41433f46d38c8e 0xd9c26f86c10082) (w 0x28024a6c01d088a 0x29924d3c3370672 0x19b433886730c22 0x1dfc4a68785134e))) (q (q (w 0x138c27487310da6 0x1d2c3c0878709c2 0xe64523494d86ca 0x253451d8a4b088a) (w 0x176c1fd85a10b4a 0x159c3c784151036 0x1d2c3c0852d0abe 0x152c35b83bd1032)) (q (w 0x19fa4e7c1c10f1a 0x1dfc4bc81bd0892 0x139427186d30d82 0x16143a587810f0e) (w 0x124a4bcc57f0b42 0x28ec21d8a198a06 0xdc41b4878512f2 0x144c298836506da)))) (q (q (q (w 0x1e341de89cf0f16 0x273e2a586b70382 0x137426c850315c9 0x291e2e08af29487) (w 0x177c2ed839b1445 0x291c3c784151036 0x18843c087870b42 0x10345064a238a5a)) (q (w 0x1512506c5eb0a82 0xfec1b2894d033a 0x28343c784151036 0x18e432086131446) (w 0xd0a2a2c4e309ca 0x181415985ff05ce 0x1b4c3bf86390c82 0x144c2bf85850b42))) (q (q (w 0xef428a85450f16 0x206435b81c10f1a 0x28343c74545939e 0xf4c5118a43129b) (w 0x11043c28a6706c6 0x14543c48a3b088a 0x15140e0878d077a 0x273c31c86130c22)) (q (w 0xc4a506c6b71032 0x92c176877f0c8e 0x6bc31c86050bfe 0x144c26e85850202) (w 0x273c2a28a0d0f16 0x1e341de88190d6e 0x110450541c18382 0x151624f89a885db)))))) (q (q (q (q (q (w 0x14ec15746b78382 0x282e5408792939f 0x2bac3984a0d8d6e 0x19c2511c4e109d2) (w 0x168439889a7934e 0x292c2ed84e109d2 0x157c2b3878f082a 0x70424f854b0c66)) (q (w 0x290e40c86b70f26 0x103420a88650f1d 0x206c2e2894c948f 0x15044e183651402) (w 0x20643c48abd15a2 0x290c35b87930382 0x296e20a850e929b 0x290c0e083f11581))) (q (q (w 0x17c2564ca0d0a2a 0xfe43c78ae3881a 0x2ab41b2819b1036 0x2b244a685410a86) (w 0x25365218a0d0a2a 0x25341de8a810f19 0x143a4a6c6b70f26 0x1e4c0e0849f148e)) (q (w 0x291e5218a0d8d6e 0x1454560848d0a81 0xfc4521894d148e 0x275c285448d8382) (w 0x127c3c48abd0b76 0x1adc3c986450c66 0x2a6a40cc8190382 0x25e4285494d888a)))) (q (q (q (w 0x1e4c298837106d2 0x1e342d483bd0a26 0x25343c2854b1032 0x70424f848d0f16) (w 0x127c28545a9941a 0x25e20e0c1c11033 0x144c1de837106d2 0x104c00d897886e3)) (q (w 0xdc41fc83ff0a6e 0x144c35b87930382 0x1e2c2d4878d077a 0x26fc55641c1891a) (w 0x123618e8a0486e3 0x18f22d4c1ff0cd5 0x12a428746b785aa 0x283616a871313af))) (q (q (w 0x142432a840d1241 0x1704334492189ce 0x17e618f85f89487 0x1502523c5b706c5) (w 0x10ec55c4ac9870a 0x2b960fb81d69573 0x1e2c579c5130a61 0x100c43c8aff86ca)) (q (w 0x277c57f84929603 0xedc4b88aff8876 0x101c3c14b039602 0x2ae44b84b058382) (w 0x2ae658283b70796 0x2c1e3c681c10f06 0x152c0e087831606 0x2c2630a863c9607))))) (q (q (q (q (w 0x8ce11986910d55 0x2c1a355cb030f25 0x16842f5878f0b46 0x1aac31c86050caa) (w 0x18444aa46ab8f26 0x16ec2da83631607 0x21e41bd85170b2e 0x28a2583c6450806)) (q (w 0x2bfc26c44f789ee 0x1a02514cb01076e 0xb4c3608a0103be 0x9543c7877d0a9e) (w 0x19743bf85eb049e 0x1d2c3c087870c8e 0xf4c33a86130a96 0x17fc1b181930882))) (q (q (w 0xd941bd85370bfa 0x18443c58a650a26 0x18e43208ac90c0a 0x1e3428a8a290a96) (w 0x7043c187891502 0xd6458141938d56 0x28060b4877c8d57 0x64a57fc46506c5)) (q (w 0x265a0c9c8191552 0x2a7453283630802 0x1b241e249978c8a 0xf5428643c59116) (w 0x1e043c38577078a 0x157c0c346c98092 0x289c3c74b018ad6 0xdc2581c54b0abe)))) (q (q (q (w 0x28365818641141a 0x19dc2a583730a61 0x180c30280910c72 0x183a1b9c5130bfa) (w 0x9c62fe860304e2 0x2724215861106c5 0x15e4567878f084e 0x1e2c506879304e2)) (q (w 0x1b9c582840d06e6 0x14541dd888b06aa 0x1e1c3c486c90f1a 0x7043c1874b0f02) (w 0x142c25084a50c42 0x136426d8049076e 0x5641384373888a 0x13de32284f68af3))) (q (q (w 0x20640c983730f09 0xdce2548a1a8327 0xdc632082d506e1 0x19fa364c9f106c5) (w 0x180c3be803f04ae 0x10ec06e874d0d8e 0x8c249849b06ea 0x14c429983650732)) (q (w 0x1b1e3c2874b0f02 0xc323a6c3850811 0xacc31f49f1813e 0x841bb4a0d8c0a) (w 0x282a1bbc48108fe 0x23142854a0b8c0e 0x1e0c0c9874d1437 0x103452c4acf8382))))))) (q (q (q (q (q (q (w 0x10ec57b840a94b3 0x142257bc9df070a 0x103452c8af7118a 0x64c0e08783159e) (w 0x127c50589d2918b 0x191455c87929417 0x2aa433a81c10f06 0x1e444628a0b1436)) (q (w 0x19144804a0b8326 0x24864ee892094b3 0x127c32287930c0e 0x1c4a4eec7910cea) (w 0xba425b843b149e 0x181c324877f1242 0x2992174c6450f26 0xba23bfc35906f6))) (q (q (w 0x286c33a879113ba 0x1c4a174c1931416 0x127c25b849b01a2 0x2486074899081a3) (w 0x126c389800514e1 0x277624f84b701a2 0x188c2fe843b1499 0x127c25b87131452)) (q (w 0x144c0e087830a16 0x2942505c7910f16 0x12dc38986c70c46 0x282c2068509093e) (w 0x1e2c28981c108ee 0x7842c046c78f22 0x6440a285a70bba 0x182c31885330d7a)))) (q (q (q (w 0x153420f841b0c12 0x1e043c3878f13a6 0x1d2e3c585130e96 0x1b1e3c686c71435) (w 0x1b1a362c6970d89 0x64e0c982e9118a 0x1a02174c35909f5 0x14ca363c22b045e)) (q (w 0x100a2aac55502c2 0xf2c20348c58752 0x17aa457c8af1417 0x157c43c8a1b87ce) (w 0x109c4794879884e 0x246048867691e7 0x16d454b896506c5 0x28a60d185f092cb))) (q (q (w 0x2762526c37b0811 0x14140c94a1b9436 0x2b220c9c1c10f06 0x158c4ee4a518abe) (w 0x1e441c28ac90a92 0x10404849dd94a2 0x6f60de85848123 0x29c60c984e70f25)) (q (w 0x102254bc181138d 0x1e0c55cc50f081a 0x14043a64acf8382 0x14041c28ace95ef) (w 0x2b3e3c281c10f06 0x22ba581c40d0a1d 0x13da457c501119e 0xabc3be44f78976))))) (q (q (q (q (w 0xacc2608713057e 0x18c423a897b02b6 0x274c2a686050a6a 0x112c05684f70f22) (w 0xf1c1b2837b06c6 0x1e2445784070812 0x13a43988a7109c2 0x7043c185010326)) (q (w 0x1e3c287840d0f16 0x14cc0118530815b 0x13442bf89790ba6 0x1934289874b04e2) (w 0x107c35e86e90f16 0x138c3c087870f1e 0x1e323a5c19309ca 0x29c4287874b015a))) (q (q (w 0xf2c0eb40ad8f0a 0x288c36985970b32 0x101a369c6450b6a 0x17ac2d0857f076e) (w 0x10241b285310a96 0x1e34289850f081a 0x1e2c28b80ad0da6 0x29c43c28501159e)) (q (w 0x2b60e087830326 0x102c3c883cb01a1 0x14041c28a6509ee 0x12cc54140d1893e) (w 0x2c1a3bec5070e97 0x1dfc1b18997078e 0x1e3c3be879109ee 0x3443c585170da6)))) (q (q (q (w 0x1e043c387890aee 0x1cc428084e30c9a 0x7043c1819309d2 0xa9431e40d1893e) (w 0x20cc0d080290306 0x2774532849b08ca 0x277c54f85490a82 0x127c2808789070a)) (q (w 0x25e40748a0089ef 0x17f421d84d1092e 0x152c1d086390c0a 0x26b429885370f22) (w 0x1e0c2808a710326 0x1e2c289849f0382 0x153452f82708da7 0x1ba41ba80230a66))) (q (q (w 0xe6444586bd0d72 0x1e1c3c786d306ca 0x1394538864d0f02 0x1e14280819309c6) (w 0x144c24f81c10f06 0x26bc4d346d38f16 0x1c4a3bec61109fe 0x1df43c884b714f2)) (q (w 0x1024213842b06c6 0x13a439884e10f12 0x2902398c49f0a02 0x274431185fd09a2) (w 0xe8435e86d90dc2 0x174439883650a62 0x13dc3c585130da6 0x2b4068878d0a2a)))))) (q (q (q (q (q (w 0x1e0c3c087870f0a 0x1394538864d0382 0x20ca056c19309c6 0x143a068c5410762) (w 0xd9423f44f7883e 0x1cc630286008da7 0x10223bec5111441 0x1e261b287878a0a)) (q (w 0x1e0c287847f081a 0x70605684450382 0x1114369c6d30811 0xd742df8a388f17) (w 0x159c16c86408f1b 0x1c4c53981928f1f 0x2b605681c10952 0xd8a0c9c37d157d))) (q (q (w 0xb0c34041c187d6 0x22be1ae85ca86fb 0x143c31885d9068d 0x265e222848092f3) (w 0x13624d3c44508fd 0x92c15549ad888a 0x274e18a834493a3 0x1b024eec3a70811)) (q (w 0x18f212dc25b0d5a 0x208431c46ad8c26 0xfb42f54a018cce 0x157c2a04a2386c6) (w 0x290631985ea9473 0x19a252fc5bf0cce 0x11ac30f4a7183fa 0x29e6144863a94e7)))) (q (q (q (w 0xaac15780df04cd 0x2b3e08184da957f 0x2c1601480a10275 0x70a583c3870935) (w 0x1cca351c67b0d46 0x139c27487a9066a 0x2c360e7830e9617 0x7ac1ef845d04e9)) (q (w 0x46608d8119032a 0x136a0f5c1090ea1 0xb243d34275888a 0xb1c139814487bf) (w 0x35c38a445d83de 0x2c460e88312961f 0x1e9c44384b7161d 0x126c2308836961f))) (q (q (w 0x7aa589c947070e 0x75418941eb8216 0x2c5e0948732962b 0xd0a58cc6070f4d) (w 0x196258dc2c30646 0x2c76191834304ee 0x2c7e11082230cf5 0x142a590c3dd0b65)) (q (w 0xb041a14b2389d2 0x88c0a24b25862e 0xf1c4144b278442 0x260c0d586409653) (w 0x9f418949839302 0xc6c1a24b2b861e 0x3c0068750965b 0x181c2fe4b2f8f3e))))) (q (q (q (q (w 0x2cce16386809663 0x2cba59ac4e909b5 0x8f410c4b2f8012 0x19240e8830e966f) (w 0x2cee2f382189673 0x14ec59ec5e90435 0x2d0611b8218967f 0x2d0e48781890439)) (q (w 0x8725a2c27d0cd5 0x191c3364b47805a 0x2d2e322866c9693 0x150a5a6c23d0435) (w 0x163433a4b4f82ea 0x4443a84b518bde 0xf9c1e74b538226 0x13325aac59f0b32))) (q (q (w 0x2cba265c4cb06b2 0x6840c444cd8f3e 0x2d5e0ba8216965f 0x2d6618780a30615) (w 0x15225adc1f90bdd 0x10ac2014b5d8a2a 0x2d862d0858096bf 0x9925b1c6050c7d)) (q (w 0x2c1424d4b658502 0x8dc45b4b058926 0x9f419e4b67829a 0xa9c1894b6983f2) (w 0x2db604f813e96d7 0x2d0c0c4814d03b9 0x2dbe5a1805311d6 0x3fa465c8cb0811)))) (q (q (q (w 0x10225b8c0b3059a 0x78c46f486990d2 0x2dd60e78a9496e7 0x8725bbc17d055d) (w 0x2c4a5bcc13d0276 0x15c5a14b7b81ce 0x2df62048407070a 0x15042a481a10305)) (q (w 0x2e0612a829896ff 0x126a5c1c1b90415 0x2e161c3894708c2 0x2b962cf8ae50b2d) (w 0x2e1e38e80e10e21 0x18ea5c4c3850a91 0xe145bf4b8b8ae2 0x67413382ac971b))) (q (q (w 0x2e3e5578187029e 0x2e460b3815f11bd 0x19ac33483ed09f5 0x2e5612a86009727) (w 0xdd25cbc5170b35 0x279a1bac34b0d8a 0xfa421c4b99844e 0x149c56487f09737)) (q (w 0x21a44c84b9d8a4a 0x20da434c3851272 0x237a244c4610912 0xa7246fc3510a3a) (w 0xea424d4b9f8572 0xa0c16d4ba18762 0x173a5d1c63d09fe 0xb2441f4ba583fe))))))))) (q (q (q (q (q (q (q (q (w 0x2ea6303862c974f 0x28d242fc85f1499 0x37c4384a4d844a 0x6bc02c4bab81ca) (w 0x2a36546830c975b 0x2ebe002800b01d9 0x27425d8cbab0249 0x274610582ef02b6)) (q (w 0xabc15580e516d9 0x245e1bf89169767 0x10ac4ec83a90811 0x2ede2af8542976b) (w 0x19b2223c40d088d 0x144c2c045c58b8a 0x291e4608a469773 0xf424a4c15b1291))) (q (q (w 0xea41c94bbb87ca 0x2efe1d38392977b 0x17aa5e0c5130bfd 0xf9c2cf4bc38ad2) (w 0xdb41fe4bc58b32 0x106620c85e0978f 0x18ea5c5c14f1715 0x16e42cc4bc98346)) (q (w 0x16645d2830e9797 0xc741774ba5978a 0x340048754979b 0x4ec10b4bcf8f66) (w 0x2f460068009027a 0xc225e7c00f179d 0x73c09e4bd384ca 0x2f5e089830e97ab)))) (q (q (q (w 0x8625e8c00f17a1 0x11bc30e4bd9838a 0x23625edc66d0cd2 0x2f762f685f107d6) (w 0x2f7e06681110249 0xc325f0c12b0491 0x86a5f1c1250ce6 0x3f45274be5846e)) (q (w 0xc4c0f9830c97cf 0x2fae545838e97d3 0x15225f6c2830615 0xccc5074bef86ca) (w 0x2496492861c97e3 0x2fce10e81c911d5 0x16625fac5c116cd 0x2fde32281c90b7a))) (q (q (w 0x2fe60e2890d061d 0x126c1c88359089d 0x2ff6093873297f7 0x186a5f6c27b17d9) (w 0x108c3ed461b924a 0x13a43a44925882e 0x5ec10e4bff89ce 0x300e09d82b09803)) (q (w 0x1c325fdc95d17f5 0x15ca602c747096e 0x29c1334c079742 0x2ac60038ab09813) (w 0x1cd2605c17b155d 0x16d42f64c0d89d2 0x30461de83f8981f 0x24ee49d802d12bd))))) (q (q (q (q (w 0xac24afc0e91121 0x19245aa4c1382f6 0x44c49d8890982b 0x140c0738124982f) (w 0x1de43bb88089833 0x306e28f86070c16 0x76a60ec6070e15 0x27c5e94c1f8c92)) (q (w 0x144c3d04c218612 0xefc1dc843c9847 0x19d4183821c877f 0x309e1f685ca984b) (w 0x3052614c32f0615 0x7442cf4c1583a2 0xd6c29389c49857 0x19aa617c525185b))) (q (q (w 0x30c63348c27984e 0x10d2619c17f0435 0x10d61f583af0bc6 0xaac5b680290435) (w 0xfa427d45e3855e 0x2f2a61ac46f14a6 0xec44e54c378392 0x190261cc63b0c7a)) (q (w 0x187c23583591396 0xf6c3b94c3b9872 0x176c0f4819504e6 0x1dce2ee86570caa) (w 0x561d180150061 0x79400a86830289 0x10da00ac07d00fe 0x14c186407d86ba)))) (q (q (q (w 0x19cc1408289131e 0x7dc0fe821683cb 0x68c0ce821a987b 0x31062a685dc987f) (w 0x5c0184c43844e 0x1fc28783fd0746 0x28dc4804017882e 0x30d433640318b6a)) (q (w 0xef41fd43a38cd2 0x184c19786689203 0x16d43344a378c8e 0x31161de84dc986b) (w 0xe42623c43306c5 0x31262278a65000e 0x150a625c1b90b01 0x26e42034c4d8ace))) (q (q (w 0x284e3398a129373 0x313e52983390ce1 0x2c12628c5130a6d 0x15d2629c005005a) (w 0x4ec5d94c55875e 0x129c254872898af 0x316e25b871c98b3 0x862604c2811811)) (q (w 0x31761d785710bd2 0x317e0a78171157d 0x318662c8c5b0fd5 0x1f42631c3bd101d) (w 0xaaa632c71b0952 0xed40434c678502 0xab405188b898d3 0x124c1d489b49173)))))) (q (q (q (q (q (w 0x31b6254872498d7 0x862637c465089d 0x11ac5234c7183a6 0x291e3208bdd0c76) (w 0x31ce0d281a10435 0x44c63ac1111121 0x102263bc0e910aa 0x2ed263ccbbd18ba)) (q (w 0xf444114bb586ae 0x15ac5ee4c7b86ae 0x31fe11885de98fb 0x320624983a90c81) (w 0x2f8a45ec0df1179 0xc3a5f1c11104c2 0x44c0e781250ce6 0x127c3208c609907))) (q (q (w 0x149c2648638990b 0x321e1ad852b06c2 0xc3418781cf16d9 0x138448d85de9913) (w 0x1e9420a87989917 0x323e30b8362991b 0x32461ab835d0991 0x254a376c1fd0dd9)) (q (w 0x14a42e64953814a 0x272e29389ca8b9b 0x2eaa56bc64715ad 0x140c42a4bab81d2) (w 0x24e6280893890ab 0x277a62dc4a718b5 0x192454c49df8a02 0x2b563228ad49533)))) (q (q (q (w 0x2f0a3b2c00f0ec9 0x14045c24c938856 0x2fd60aa8bf4970b 0xc264ac1c91681) (w 0x3ac60940318c8a 0x2a761d68a9c9827 0x2b1a467c501119d 0x14043bf4ac786b6)) (q (w 0x27761d689dc8eff 0x2ec25bdc50116f5 0x4e446f4bb190aa 0x2586339896091bf) (w 0x1aaa640c4bf1901 0x19144b246ab86c2 0xf161a683c492cb 0x217a5bec00516f9))) (q (q (w 0x1404434485f8a02 0x30e645d8c3890d3 0x31f2627c155189d 0x5544c64c7d829a) (w 0x16b629085ac931b 0x2e4264bc5051199 0x147c3bb4b918266 0x306e3048c1a8eef)) (q (w 0x2df23bfc4bf0efd 0x5545b34b7d8a02 0x2dd60058b7496cf 0x31da243c4870911) (w 0x140458944898a06 0x31de4878c789627 0xff263cc1f70b95 0x32661b6841700de))))) (q (q (q (q (w 0x19625e7c7b3179d 0x7bc43b4c9b8652 0x327e2898532993b 0x2cba469c00511a5) (w 0x5aa650c02d0a7a 0x105c385416b8046 0x105c39c4ca38fbe 0x7dc0ee4ca58dea)) (q (w 0x14d2653c58f00ae 0x37c4b64ca986da 0x32b61f183ce9957 0x2752657c27d0559) (w 0x1494658c35f0a52 0x32d60d08abe9967 0x32de1338007030d 0x32e629385290bd9))) (q (q (w 0x202265dc1c90a29 0x22da65ec7df06da 0x30e265fc17d02e2 0x22e40924cc182fa) (w 0x325c63d83929173 0x331602b86789987 0x1452663c0530431 0x2a2c2ba4cc98b22)) (q (w 0x37c09e4ccb8a86 0x32ae655800e999b 0x333e404854d1029 0x75a668c179157d) (w 0x1664669c59700ae 0x335e543855a99ab 0x19d266cc19b157d 0x157c31d4cdb8c96)))) (q (q (q (w 0x337e1b5843c99bb 0x33865d9817b0275 0x338e06f80e516f1 0xaa2672ccab19c1) (w 0xa041564ce784ce 0x2f142e74ce98c76 0x3c5bc4ceb8b32 0x3400786e499db)) (q (w 0x2aba677c7fd0012 0x2fac2a44cf181ca 0x36e06f80da97d7 0x33ce00283cb0cf1) (w 0x338467180db1129 0x33de30387ec99eb 0x150c5f585e913d5 0x33ee1de858499f3))) (q (q (w 0x338267ec5031269 0x119424b4cff800e 0x340e0e482169a03 0xaa2682c3b50079) (w 0x307c1864d0782e2 0x307e005809d0612 0x17b2684c0dd0559 0x191c5ed4d0b8b12)) (q (w 0x34362e0866c97b7 0x290a687c4450bf9 0xc2a688c5c10c36 0x3c0a04d1383ee) (w 0x34562928009001a 0x345e2c081af0615 0x4ea68cc25d0ec9 0x119430f4d1b801e))))))) (q (q (q (q (q (q (w 0x347e30388129a3b 0x12c690c1e3037d 0x1a54359404b826a 0x119c232828c8d67) (w 0x349628989aa9a47 0x23162b883af1189 0x145a693c54d0c59 0xcc468c4d29913e)) (q (w 0xc22695c313061e 0xaba696c32d04ba 0x34641564d2f8056 0x145a698c02902ee) (w 0x1b1c3604d3382fa 0x34de32386689a6b 0x34da69cc6490b31 0x254c3354d3b8c36))) (q (q (w 0xe9c49e45198a32 0xc2a49ec497093a 0x12b44cb4d3d862a 0x309e6138d369a7f) (w 0x309a6a0cbed141d 0x22bc30e4c278c8e 0x22be61386471a76 0x309e30884690c79)) (q (w 0x350e1d783ad0c81 0x34b26a2c25d0c3d 0x2741564d2d821e 0x16626a3c2630612) (w 0x332a6a4cceb03fa 0x38c1564d4b834a 0x353e0be82aa9a9b 0xab415781791a31)))) (q (q (q (w 0x354e12e88ae9aa3 0x18ec6aaca730c81 0x35660748b769aaf 0x86c475805719f1) (w 0x1454558817d113e 0xb3c1698d1499f3 0x191c197830c9ab7 0x11dc0738b869abb)) (q (w 0x37c0728710970f 0x3400787109abf 0x358639080090e42 0x3c00680090021) (w 0x5c41574d638fea 0x2409e4d6585a2 0x243ae4d67801e 0x35a63ea800f001a))) (q (q (w 0x17b42f885bf086d 0x1f5c0b28798886f 0x35b612f82aa9ad7 0x2ab247dc64511f5) (w 0x25343d74d6f8abe 0x2b0c3214d718f6a 0x1e540dc87a29ae7 0x35de31a85ec9aeb)) (q (w 0x314a6bcc4e90da1 0x77410c4c538ce6 0x243614d7b800a 0x35f63f8800d001e) (w 0x160a6bfc1651701 0x201a6c0c5a1076e 0x2dca6c1c7a702ca 0x2dce107820b0086))))) (q (q (q (q (w 0xa7a6c2c2270689 0x36260458d8784a6 0x4ea6c5c0df19c1 0xa240a981e5183e) (w 0xa1c15582ad0052 0x11145ca41e58502 0x14ac2938638972b 0xb5c16c8d68983f)) (q (w 0x252e0a9894a9b1b 0x143261ec17d1879 0x5cc10d4d8f89c2 0x364e27686bc9b23) (w 0x20aa4fac32313e9 0x42c4384d958c0e 0x177420d8c9c9b2f 0x8e43b04d998bc2))) (q (q (w 0x13b43604d9b846a 0x12cc4d04d9d89e2 0x364e2788d929343 0x271a6cfc0d9055d) (w 0x5f46a549c782fe 0x6c0b74d4b90d6 0x5b26d0c20b041a 0x1824315416d803e)) (q (w 0x2cca6cccd99095e 0xd1441f8319062e 0x31cc6654b33844e 0x1a746d04da38a86) (w 0x117c4154da58cf6 0x12bc34e850b1b42 0x2ccc18c86c10cf6 0xb1c16183450372)))) (q (q (q (w 0x5ac2994da1907e 0x16c20b5c54d1356 0x35b455f45b187c2 0x35b60bd821a9357) (w 0x31326d3c11110e1 0x7dc5ee4c4d82ea 0x168c2c04da990ce 0x8ec11b87609b57)) (q (w 0x106611884189b5b 0x13726d7c4170a19 0x143a2bec65b0afa 0x108c57a4db198c2) (w 0x36d64b382f09b67 0x36de19b83390ec1 0x294a6dcc563181d 0x36ee2e0866d14ee))) (q (q (w 0x2b3a6dec41b1a69 0x11643074acf89d2 0x1a7634e867a9b7f 0x17b26e0c6130ec1) (w 0x2b0c3204dc38ad6 0x371616c85bf0ad6 0x2a826e3c5c10ec1 0xae41a14aa18c0a)) (q (w 0x1c7415c89fc9b93 0x37360ad821a9b97 0xbd26e7c2b91702 0x372c6e74dd1820e) (w 0x1ebc3cd81270e3a 0x373e21185de9b97 0xc6c3cd82551b69 0x36d63d78dcb0e76)))))) (q (q (q (q (q (w 0x101a6e5c1290dfd 0x371a5cdc8231736 0x13a42864dc7987e 0x375628287d09ba7) (w 0x28d24c6c46b1319 0x4246cb4dd7844e 0xae4095871c9b2f 0xc7452683430dfe)) (q (w 0x14dc1cd855c9bb3 0x36241784ddb8a66 0x37643f6425384a6 0x36d43c2879b0f5e) (w 0xaf40ae82989b13 0x376627388d0857b 0xbba6eec4e70cb1 0x2f443e4ddf8372))) (q (q (w 0x259e4b387ae90fb 0x89c2a58c0f0fd1 0x841078535043e 0x6c40a2867d0032) (w 0xbbc14f87e7036e 0xadc15a82551bbe 0x1f843e082531afe 0x1ebc3cd81650ebe)) (q (w 0x94e6c48db50f0a 0x37863cd8b810f5d 0xbbc6f1c2050681 0x1e6c3d78de104aa) (w 0x37864408db50f0a 0x180a6f2c61111e5 0x5646dfc5ff1b7e 0x19ec34086990dd6)))) (q (q (q (w 0x37a615b82b51bcf 0x6c46f48de30531 0x1f8412a8ddf05de 0x1e143cd87af0ebe) (w 0x18846c4864d1b6a 0x3742129c2531bc2 0x180c047867d036e 0x2e6459085829ba3)) (q (w 0x19f407780491b62 0x6e417a808b0196 0x1a643718dd102b2 0x51433d86810d1a) (w 0xa6c5c082bd02c6 0x1f843e08d7f04aa 0x36d43c2879b0ebe 0xc5c18c8d890c9a))) (q (q (w 0x22043f587af04a6 0x183c22f84da857b 0x6433e808f0c02 0x83c37581b705d6) (w 0xcfc0a286810416 0x9545c0829f056e 0x1d7c3f087c102ca 0x188418b83190c9a)) (q (w 0xcfc5c18de88d1b 0x2e0e12a83190532 0x374608381050cf9 0x36fc0ac81b905ea) (w 0x19ec34086990dd6 0x2e0c0b1815d028a 0x1f843e0868d04aa 0xc5c18c864d0ebe))))) (q (q (q (q (w 0x1ebc12982bd0c42 0x36246da87850f36 0x6c60d8820a84a7 0x177c2ee839f0ab5) (w 0x17ba15ec1e903de 0xc746ec468d8b6a 0x1fac3d787ed1707 0xb3c16987609b13)) (q (w 0x37662b587609b6b 0x12e634b86cd0971 0x1a5e0f881fd0b39 0x17bc2f885c31575) (w 0x2aee2188c468d9b 0x8fc3b04c478d9a 0x1bc37f8de18482 0x2ad26f1c21f041a))) (q (q (w 0x72410c4ab5939a 0x37ae0be821a9bd3 0x37b618e84e71569 0x36266c487af0fda) (w 0x37be61c82811875 0x178e65f8c710bc5 0x85a6f8c2830cd1 0x37ce11b81c9197e)) (q (w 0x1d846f8c2871be1 0x1f8c32285b51be6 0x37de58189869beb 0x37e63f5871d18c2) (w 0xe8a6fdc5130c05 0x37fe2f78dfd94ee 0xb3467c8bf50ec1 0x94c61f8df51bf2)))) (q (q (q (w 0x5f428b88fa9beb 0x32ac670895903a6 0x16d42f18df30476 0x87c57145e38fc6) (w 0x189431183470a1e 0x144c29985ff0a96 0x2ddc125815b0fca 0x37e406a82ad055e)) (q (w 0x1fac12985e30fce 0x178e3f48d891bea 0x18d4627876b0e75 0x36b46e385ed14ee) (w 0x1ebc15982cf1b6a 0x138440c4ae384a6 0x36b430980310c7a 0x138418a86709b8f))) (q (q (w 0x18f424f850b068a 0x36b456886130bca 0x37ce12987e9043e 0x31c46f4856b19c9) (w 0x1f8c2da8dc70bda 0x26343b04ce584a6 0x152c56886410c76 0x56c0b885130a66)) (q (w 0x37cc6f5821b0fca 0x178c5718ce50fce 0x178e6c482530fd2 0x1d2a4c6c2b313f9) (w 0x1f94286850f09c6 0x1d2e3f587e10f82 0x5aa571c0cf10e1 0x8bc11583170d3a)))))))) (q (q (q (q (q (q (q (w 0x1f941a383430a26 0x94c147875f0fc2 0x20ea672c7af0fd6 0xd1c620841b058e) (w 0xd144288319062e 0x1f4420a874a9b8f 0x37523a5c5770a0a 0x87c4288dd5882a)) (q (w 0x1e1433a874b1bd6 0x193432287eb04a6 0x214420f8d988e97 0x144c0b54d99868a) (w 0x1f8411586910d3e 0xb1c129828f0ebe 0xb1c1618d990586 0x1f043f28ce50a9a))) (q (q (w 0x5ae3f5875f0fc2 0x17446f585151a95 0x1d2c3f3816b04a6 0x5ae3c285e31b12) (w 0x145c0be89fd042d 0x36d42de81c90b32 0x1a4612986450566 0xc546ea8c8b0a19)) (q (w 0x1a7e10f8645068a 0x5c461c81c91b81 0x174434f821b0432 0x1a4412986450cea) (w 0x309c52984fa8d3f 0x1594334866b0b76 0x2afc568861304fa 0x1a4434f817d1a9e)))) (q (q (q (w 0x1a4612987e30c8a 0x14cc29880230cf9 0x16042c285d50786 0x1bac6df825905ce) (w 0x2c9411786c7028a 0x1f9428983470686 0x19343af87e10f82 0xacc3f387af0c42)) (q (w 0x36d40ef82d50e3a 0x27f410d469f84a6 0xacc34f817d0e97 0xec431e469f84a6) (w 0x309e56886130ae2 0x143c285841b15a5 0x1904127849f0d02 0x15440ef85ff0bfa))) (q (q (w 0x1d84302854b0a9e 0x56c0b88c390a66 0x1d7c3f087c1157e 0x1ebc3f282530ba2) (w 0x2b4c0a78c2695a7 0x174412987e50a26 0x19cc04286ee95a7 0xe3c1248b6d1862)) (q (w 0x54c309827d0056 0x2afc4e18a8b0a92 0x2ddc6f582ab0a2a 0x1f9c34f8ad302fa) (w 0x178c2e8816b0d22 0x5ae6c482530f0a 0x178e3b081f91a21 0x19142da8df10346))))) (q (q (q (q (w 0x1a7e18a83428d23 0x1a443468a770746 0xacc32287e30b6a 0x27060d489c08d23) (w 0xacc348883f0fd1 0x145c66988fa8d23 0x16d4322820302a6 0x3442569c16b1b12)) (q (w 0x165c02b81d703e6 0x80c569851711f6 0x36242da864502d6 0x294c596873a95a7) (w 0x10cc48e4cd38fc6 0x87c1218cd3123b 0x2aa43464ce58b6a 0x54c01884e119ca))) (q (q (w 0x5ac10187af029e 0x1a4466c4ce59b12 0x178e32285e304a6 0x7cc47d853b157d) (w 0x36e453b87610746 0x33942f1868d181e 0x94c3f185b515a6 0x36240b586910c8a)) (q (w 0x15dc1138dc68bc7 0x1ebc3f0875f0c9a 0x178c3f487eb0fca 0x142a348cd8902d6) (w 0x182425785fd08ae 0x107c36a86c102b2 0x14b44288b330836 0x178c3f482270d22)))) (q (q (q (w 0x1d7c3f087c10aee 0x115e3f5816b0f5e 0xb1c2f1ca570b65 0xd141a38319062e) (w 0x114c1b486ba8d23 0xd8c36f85310fa2 0x16cc2a5842f0862 0x17b42f78a770dfe)) (q (w 0x1a4410f82250442 0x312c2c285a107b2 0x1f843e085d10a26 0x1fac326875f0fc6) (w 0x1a463d787e50372 0x214420d841f1b41 0x1a4452bc7e9044e 0xa3c3af87e10f82))) (q (q (w 0x1f9c3d787eb04a6 0x16141ec85b28d23 0x3692599cc4b15a7 0xc6418b8347058e) (w 0xa3c3af87e1068a 0x1ebc0dc87eb04a6 0x14446254cd98a5a 0x5e42f685430b42)) (q (w 0x10cc2f84ce58ac6 0x4b44b344338ac2 0x259e3d781b905e6 0x259c18d812d0e75) (w 0x336411286ff1bf2 0x295c34887af0fce 0x1f043f584570fce 0xa3c3d7875f0fc2)))))) (q (q (q (q (q (w 0x115e0b58d8904a6 0x75c39d81f11b75 0xd1402b83150636 0x1f8c28b88fb0b2e) (w 0x75e2da86450f5e 0x36dc348cdd30e75 0x29dc206856b0746 0x75c10f868d181e)) (q (w 0x80c3f186450b6a 0xf640af85e283af 0x144c62585850416 0x1f841a28319062e) (w 0x6e42e8864d0ebe 0x1b8c2d949678f5e 0x312c2c2868107b2 0x1f842898ddf049e))) (q (q (w 0x6e42e8864d0ebe 0x259c11082230f5e 0x1b8c2898b3294af 0x88452b83170d02) (w 0x1f9c0dc89670446 0x1d7c3f087e503ae 0x75e2e8864d0f5e 0x6bc32088350b39)) (q (w 0x1f440fc8de31b6a 0x19b241ac7e311e6 0x280430888351b1e 0x16d44328c0f081a) (w 0x157c56887e30c8a 0x1d8241ac25303ae 0x87c43385c119ca 0x157c56887af068a)))) (q (q (q (w 0x313a4b3c7e704a6 0x278453a89c51bca 0x270c2a087610b82 0x259c18d873b0a2a) (w 0x75c2af8ad1106a 0x75e12987af0fc6 0x1fa441ac22713a5 0x36240b5845703ae)) (q (w 0x1b04271850a92cf 0x106c3208681093e 0x266c2ef854b0aa2 0x145c66a85a10bba) (w 0x36d41a28319062e 0x1ebc3af87e10f82 0x266e3f2864504a6 0x1bfc1598c690c81))) (q (q (w 0x1034211849f068e 0x143428581f103ea 0x145c2708cd30b32 0x1ebc4cd85bd0cda) (w 0x75c3f482270406 0xe9c2a3499b8c8a 0x15940bc8af914af 0x19b43098cd30ec2)) (q (w 0x1ebc12986450cd2 0x5e452b84c89667 0x19043b086111586 0x36d43f18ad10c76) (w 0xd8c529892894af 0x2ccc2dd8a570aca 0x1f8c1a2831b0e76 0x16ee32282530f5e))))) (q (q (q (q (w 0x1f44494c5050ce9 0x2cce1138ab694af 0x159459988190c81 0x16f433684e119a6) (w 0x19144b3899b0b76 0x75c3f482270f5e 0x16ee0b58d8908ae 0x1a0412c86eb1b7d)) (q (w 0x82c0c880451722 0x144c1a38585108e 0x6e43af87e10f82 0x1f941a28319062e) (w 0x1fa411386210c9a 0x101c3e849678fce 0x172c4ce83eb07ce 0x294c33986710b42))) (q (q (w 0x184c2a585651862 0x14544e1876115a2 0x1f8c6c2831b0e76 0x75c3f4883512ce) (w 0x82a2e5c7af04a6 0x89c2a1899b82b6 0x2afa634c1d70fd2 0x159462786351336)) (q (w 0x1fa4113825318d2 0x1772634c15303ae 0x82c0ad85430a96 0x1cec28a8c690b42) (w 0x259c2e58d850636 0x89c2dd87e70372 0x5ac22b81d70fd2 0x17820b5cd890f5e)))) (q (q (q (w 0x247452a41d78a9a 0x16ee289858488af 0x172e34086db1bb5 0x247613e82830555) (w 0x259e39d81270e39 0x17b252ac15b157d 0x1bc1064a47948e 0xaec3994c69844a)) (q (w 0x33660fc833c99a7 0x142c2538daf0fb9 0x352e5ff850519cb 0x5126c4c4e71029) (w 0xd1415a82b70452 0x89447c4d998686 0x36d602483c49b43 0x142a6a5c1271a95))) (q (q (w 0x129c0938db797fe 0x300a6a5cd4b0e12 0x34640078009001a 0x370625389a89807) (w 0xc3418981f30679 0x1af41ee865a9b8f 0xc3a6eac2b5164e 0x37ce0ff8de383ee)) (q (w 0x12126a5c12b1a95 0x2b26fac34b069e 0x56c1048df98436 0x8b41a34209843e) (w 0x3662701c2b71c03 0x380c36086bd13ea 0x143425284a1083a 0xcaa6ccc4e71352))))))) (q (q (q (q (q (q (w 0x127c07f432b8d66 0x381619487388d67 0x1bd2703c3291569 0x1cf4396812b1b32) (w 0x49c6a58e070e6e 0x1e646d786f89c0f 0x2ffc70385050256 0x7e44334e07824e)) (q (w 0x328c2864e0983fe 0x2ffc282812b1c17 0xd9c25284829c1b 0x49c7038e0c9c1f) (w 0x127c398863c9c0f 0xc3412584451352 0x2ad416a8673062a 0x381c706811f17fe))) (q (q (w 0xd12398cd4b024e 0x111451d4d4b844a 0x3836253850a9c0f 0x142c708c4a70e11) (w 0x32944244ce599ca 0x328c4244e138e8e 0x339470984f5102a 0x1e842af87a49c2b)) (q (w 0x38661da803a9c2f 0x249437e84150e0d 0x387620b87029c37 0x142c21184a71021) (w 0x19cc4474e1f8a1a 0x38862b38546911f 0x1322711c46f1a89 0x18f431d84690762)))) (q (q (q (w 0x15ac12085f09c4b 0x862714c42f1c4f 0x38b60e28e2b846a 0xf7e47783df0e29) (w 0x86a717c9a90e55 0x38ce11c8e3182e2 0x34da6b3c00d1acd 0x18f271ac52b0a52)) (q (w 0x3fa71bc61305ae 0x36143a24e398176 0x38f60b2820e9c77 0x34ea71fc19b1559) (w 0x1d92720cd370502 0x269a721c23f0482 0xb346014e4586ca 0xccc6894e4785a2))) (q (q (w 0x391c1564d138ce6 0x54c0fb8ad89c8f 0x76c5ac4ad98ce6 0x30c430982650016) (w 0x314256cc67315b2 0x1662724c16506da 0x392e3398d151ace 0x378e33983331bc5)) (q (w 0x2c5618e3704c9 0xc3c56c81db0b7e 0x2b666f185290ce6 0x127c726ce1b0a1d) (w 0x19943b284ff1b8a 0x1d126e2c529065e 0x24bc2ef8e4f9ba6 0x371456c85b51c36))))) (q (q (q (q (w 0x2b660568de30b42 0x17bc6e2ce1b0a19 0x11bc0f884fb07d2 0x19b469b830f09c2) (w 0x1d92728c6730666 0x1c0410f892d1b86 0x2d6418a8d4b068a 0x2c056867303b6)) (q (w 0x20643c74dc384ca 0x13ec1f2895b0a2e 0x34dc3b284e108de 0x28dc3398e350cda) (w 0x127c5918e3a92b7 0x34541f1878f13c2 0x16742cc83cf0a2e 0x370c4ad831505ee))) (q (q (w 0x3944132800b0ce6 0x256e0568ad9146e 0x381a56ccd4b0df9 0x352c37a870509d2) (w 0x24b4206868c9a97 0x370e1a2850d043e 0x352c63486f509d2 0xc540d780ad15b2)) (q (w 0x19cc4ad830d0626 0x47c09387310a0a 0x37f4366495b8256 0xc3c52181f10c22) (w 0x37f633983331bc6 0x19cc71dc3331a19 0x394e6f18d3a9ca3 0x339667284e91c25)))) (q (q (q (w 0x384e38482bb0df1 0x39561a28343044a 0x1414093812b19c9 0x26da4adc95b1caf) (w 0x4ec15549b7844e 0x82a72cc009001a 0x393272dc6fd044a 0x190424f84c7086e)) (q (w 0xb54263c19b0342 0x13846fe8dc49cbb 0x397468c8de30cda 0x37f616a88bb0ce6) (w 0x37f419984c70ec9 0x131e12e82d51176 0xaba6fec06f041d 0x48409582ad098e))) (q (q (w 0x1cc428282d5023e 0x26dc36744c792b6 0x168405688af03aa 0x38e2457c6731a76) (w 0x22bc21b83591182 0x34c40cf819b0342 0x6bc6f18e5b0eca 0x19cc71a830f1a76)) (q (w 0xab412e88bf015a 0xd1221bc2af02b6 0x16d405688af925e 0x14946a88516917f) (w 0x2b646a588bf0b32 0x10dc18a833305ee 0x10de0568673055a 0x38d41868e530ec9)))))) (q (q (q (q (q (w 0x13ec43f48bf8ce6 0x26de339835f06c2 0xb346018333117d 0x4ac4db843705a2) (w 0x1414093811f0242 0x10de263895b0e62 0x2ea263c673141d 0x1c2a04bc09708e6)) (q (w 0x19cc6f940bb89ce 0x1d1419488128e63 0x1d946b38312917f 0x2b661c8849892b7) (w 0x1a42601c6bd164d 0x1f4437f8417024e 0x10de28184370a0a 0x13be27984ef0d81))) (q (q (w 0x10da279c3210d01 0x140c3e844378256 0xb0c60146918a0a 0x34ee68c8e469807) (w 0x1ec437d8d990f79 0x36663ca87530f56 0x2ffc4518ab51c15 0x2ad60b58d99024e)) (q (w 0x49c6cccdd30e69 0x1bec6f9c4171bc7 0x1a0c00b4e0b8f5a 0x1cb439c814500de) (w 0xc5c18c8e030e7a 0x1a0e11283450636 0xc6c2748dc31a95 0x2b434186f50dfa)))) (q (q (q (w 0x352e1128b2c8d07 0x49c34186f90e66 0x2ad470580ad01de 0x4ac21b816b0a0a) (w 0x14140938ce48d07 0x4ac341843702d6 0x14146f987ac8d07 0x2ad609584370df6)) (q (w 0x1ce2672c3391a19 0xd1418d86f51bfa 0xc6c08182f09a1b 0x92c68682250dea) (w 0x48415782ad02b6 0x2ad416a8505024e 0x1a0e09580ad0d06 0x18aa55ac4a71645))) (q (q (w 0x512686c5230a3e 0x1af416182c70632 0x370e21082e1068a 0x395a6f9cb230e71) (w 0x10de21b816b0d06 0xdf6277837d0685 0xd1c0ad82b3055d 0x92c6844683841e)) (q (w 0x140c21b4dfd8566 0x382e2af8640886f 0x195432c83dd0b5d 0x1a3411f8e4a8b5f) (w 0xf5426e4e358b6a 0xc3a71cc4e50a1a 0x19cc5774e478396 0xd0c41f88be95df))))) (q (q (q (q (w 0x1cc40e68598917f 0x34646ae4e4b8ce6 0xcc47234e53801a 0x27d46ce4e478ce6) (w 0xcbc199895a9caf 0xa043b2495b8ce6 0x19cc27c85c49cb7 0x32d432044f98672)) (q (w 0x32d63b28e588b8b 0x109272cc4e510ed 0x2032212c6bb0d96 0xf546da46cb91e2) (w 0x36d611388f891e3 0x18f213bc2770cad 0x13e41b14e5d9a8a 0x6a40ce85429cbf))) (q (q (w 0x137417684da9cc3 0x2d563398b5485db 0x52a731c4e904e9 0x19cc7204e6581a6) (w 0x32a60b28ca89c83 0x1f6a733c36d0a6d 0x2d52734c7d90b46 0x14146b3800d1a2a)) (q (w 0x334e66987469cd7 0x39b63cc82bb0fb9 0x39be26682bb19dd 0x34004800f0da1) (w 0x39ce095892c9ce3 0x2e5273ac5b713c1 0xb643bd4e778c0a 0x3c3674e7985ae)))) (q (q (q (w 0x180a73dc00d0012 0x39fe12a8e7d888a 0x39dc31e4e818a22 0x1fdc3e588769d07) (w 0x139c4074e858ee2 0xd9456f899c9d0f 0x2fbe0ad8bee95bf 0x337e2408cdf0905)) (q (w 0x2782722c49f1c89 0x23cc73a4e898b7e 0x157c32084c51586 0x7c46b344c585aa) (w 0x327a745c1a51ceb 0x144c67d4e8d82ca 0x202c693880c9d1f 0x349c3dd4e919006))) (q (q (w 0x2032693c7b50f72 0x202a749c7bb0372 0x32d274ac7b90372 0x34546584cb5801e) (w 0x1bc37f4cb19cd6 0x3a5e712866a9cd7 0x201273dc7f91cf5 0x12dc3ee4e9986da)) (q (w 0x12dc3dd4e9b8e36 0x1c2425b86f29d3b 0x142c2868e9b082e 0x3a8616786ac9d3f) (w 0x3a8e6b485010ec1 0x3a9639584b71029 0x328a74ece9d0e2d 0x3a9e287850b09ce)))))))))) (q (q (q (q (q (q (w 0x3a7e74f84e71d49 0x3aa639584a90fd9 0x37ba74fce9f1d4d 0x10544134eab9aa2) (w 0x3ab6285850d1d36 0x1f7a757c4a90e45 0x4341874eb19cd2 0x1f7c734865a9d67)) (q (w 0x1fac67b86589cd3 0x4345774eb58fda 0x3ade30a84c895df 0x24d266ac5b519a9) (w 0x3ae6157849d005a 0x133a75dc05d010d 0x3ac0a04ebd86ba 0x26040434ebf81c6))) (q (q (w 0x3b0e4b788129d83 0x3b163de81b9101d 0x2e740688a9f1065 0x1b02068c52d070a) (w 0x20ce20d841f0962 0x20aa54fc14f19a1 0x1c244168707183a 0x33461c2849a983b)) (q (w 0x346e00680091a35 0x133a538ca711861 0x3b1e24b849d074e 0x20da764c54d0c61) (w 0x340430e4ecb870a 0x158c5ee4d01920a 0xac24789689d9b 0x266e4cd82aa92d3)))) (q (q (q (w 0x2afa067c0cf12d9 0x61a4b6c8bb1876 0x32dc55f4ecf805a 0x347c5e04cb79376) (w 0x108c49b4ed19016 0x39c639f8e709da7 0x204276ac46701fd 0x1fa276bc7091b9e)) (q (w 0x1d1276cc7270952 0x386a76dc6f50846 0x1f9a76ec40d0812 0x12a43d74edf98da) (w 0x12a439d4ee18e2e 0x6045d94ee38e1a 0x1bc3ee4ee598ae 0xf944a24ee78e12))) (q (q (w 0x34160d58d04928b 0x245a04bc28b012d 0x35c5c3428b8a0a 0x357e06a8d5e970f) (w 0x33a2087c10f1c8d 0x191466a4ce9859e 0x391e2808eca99ab 0x2b6a45bccb9116d)) (q (w 0x191c546435b86b6 0x2b6e1418cae951b 0x3442657c51f19ad 0x4d40df4cd782a6) (w 0x344609a8d20837f 0x17122d8c5210b61 0x14842f145c585a6 0x218665c88608bc7))))) (q (q (q (q (w 0xaf25d2c6491749 0x55436642bd8286 0x311e0aa8c468d9b 0x37ba61dc8bb1875) (w 0x5546dd4d219176 0x291e65c8a469b77 0x342661c5051985 0x4d400a40d18a02)) (q (w 0xd6e1d6835a802b 0x311a2e2c14f0b89 0xce46dd4c47847e 0x37be20b8bc69b77) (w 0x333203ec35900f9 0x3b444024ccd81ca 0x108c60e4ecb9022 0xd2c4d387c0983b))) (q (q (w 0x3ba609f83129da3 0x1bd260bc0e9182d 0x7dc6b34eeb89d2 0x3bbe13a88709ddb) (w 0x44c0808ef19af2 0x3bd62e085ee9de7 0x1f6a77bc15b0551 0x1d0a77cc8051932)) (q (w 0x25bc6674efb8206 0x37d43e04ccf8c62 0x3c09d8bea9beb 0x1d0277ec009001a) (w 0x98c09f4eff8206 0x333e6678ec29e03 0x1eba665c17d1995 0x129c3f647af894e)))) (q (q (q (w 0x14cc01183749d87 0x3c1607482ac9e07 0x26ea783c4230175 0x129c6774a07940e) (w 0x129c3f44f098ec2 0x1ebc3dd4f0b9022 0x3c3e30587769e1b 0x3c461b2815b1159)) (q (w 0xd9430189490a6d 0x252624b849b0876 0x359a789c2631a99 0x168c76b4f15838a) (w 0x3b5e4088815101a 0x252260ecc1d0a1d 0x36543da49498a26 0x2ea26cac7bd0f72))) (q (q (w 0x209475288270a9a 0x10545e34ba9999e 0xa9c1988308978f 0x22c4487821d0492) (w 0x3bca78bc113039e 0xb247174ef3821a 0x38c4174f199752 0x168c3b94f1b84c6)) (q (w 0x207440f871f0e4a 0x12bc4128ea5104e 0x3c643148627096e 0x231a314ca6f1752) (w 0x8645cb840703fa 0x3a923b9c1d30796 0x18a478c8e9d1706 0x18a40958c1c8c53)))))) (q (q (w 0x2ea64d48812972f 0x3744484b97972e 0x15342d18758983b 0x2a223acc7e50fce) (w 0xd1c74886c71b3a 0x14741258d090566 0x17f4300813906a2 0x1d6406e84970876)) (w 0x129c24f8b1b0c0e 0x7598966 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,136127736052550021139351646821938815442958),(11,79792018896323945596854286),(24,1139543212648267957),(37,247610677466957843638193053736),(62,117112015798416),(72,117570471157442691406618630),(75,134700644655253),(86,1425454),(93,138548129538064),(103,828762948898070675),(104,9150666051479267893455),(109,101167351947411),(135,1004405532851937419),(140,1115162498626862568999740453831568170053509146),(152,80273610948643),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,124804368777350),(162,14905419600110310195234),(163,92918531571846),(164,95117554827398),(165,99515601338502),(172,194620672491619),(181,14362820694),(182,10847144907794660253719),(183,10847144912192706764806),(193,819750800968704134),(194,1035927981531660455),(195,1035923583082487942),(196,1035927981128999046),(197,1035927981531652230),(201,1121523315976560841),(216,265738769448411174),(222,481939041164943371),(223,247605539200129040543652315146),(224,1067478470241165512),(225,10994736881380184383498),(235,544997684231667760),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(242,9039909001651203514542),(245,819741454247182390),(260,3288653839),(281,2271877479334687806636249575604240),(290,131953275027600),(291,136903694680169),(297,117660227911766),(301,16617053857906804222975521130776256530),(306,100067639189650),(307,102266662445202),(308,102266796662930),(312,13724936103170975367250),(314,6174728218),(315,563009331076210741),(325,132505044328583),(350,13282196227155414196269),(367,136351858475160),(368,3758481425),(372,121509726724252),(374,30226540047099247187935238),(405,2515266397298923014271456770277404),(413,851282596235452572),(426,14794739153262386675778),(429,138555176919241),(440,75264192600716640590872729),(441,47834259185689),(442,247614002861602096447494873094),(443,98531217830747915955060808),(444,12027736550504451858438),(446,20106601907485828151786728867494117405),(448,9187519002281500024982),(465,76473782525637020488368316),(479,247614305056168015007240699910),(482,262473514573395310948597170186),(495,136351656902713),(524,62129386938385),(530,2271877489007275099306782794203152),(532,1026937277300465809),(537,1085494517279621265),(538,130307765969102),(539,14966702233),(542,247614305056154502556540813318),(547,132502963167313),(555,5132068672590003842837173687787665),(558,122105972384090723415695394),(579,1026940026482221263),(580,118210050842758),(582,9187564043219535364155),(593,122408203798455938494070850),(597,481941790816600143),(604,2434136767347830231678982132613144),(608,1026940026482163865),(610,616566986015761329823170355353),(611,8228094636420958159018),(613,136354006220952),(614,819754099772031030),(631,15052993575241854238749),(633,123616354679154344234074141),(635,7584022601),(636,1139533315029967005),(638,16913244316),(639,136905573990569),(650,1917155),(651,1884387),(652,76473782579670868758519963),(663,563012083009781839),(674,1777789),(682,544992186337779753),(684,2271889873848535090615370251567138),(685,13282196222757367775272),(686,13282196226605859799080),(695,1117024664621465800),(696,1080992019110232232),(697,1117020816129196200),(698,1117024664621220008),(700,921134383738691839723125243986),(702,4612167954169078308890),(724,9335178535360200933549),(726,2535581007851665260734022372622370),(727,20771540470983943131799324541116284994),(728,307042076882487431396084695084),(729,13429788193594314162220),(733,58830784905258),(738,1121515066954801321),(739,1135039063399416012),(740,1135039063399415980),(741,19940691821695221934719340174572306466),(742,1135037413930541228),(743,1135039063399170220),(753,307042983687456028022492430370),(764,8389091357),(775,13724936103172250435636),(780,138555110105300),(781,9224489064268377325748),(782,136355885252788),(783,138554908508340),(788,76171477301772567249617017),(827,14351864145614343323654),(828,8486502190685307355270),(829,14315123789751604543522),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,824241198402494478),(834,3350793),(836,3350799),(837,3186967),(838,1139543212648169648),(839,3350807),(840,14965981262),(841,2150183021712667094620374800023562),(842,14794739135668052885538),(843,1126029113016328365),(844,3187043),(845,75564800543960885636751533),(846,10884029392041627942946),(847,1548344),(848,3350823),(849,2150183023526277184971203076702218),(850,1040453574210543751),(852,3350827),(853,9335174029561080512725),(854,1139547609419415733),(855,614054529363309102598229131288),(856,3350841),(857,6789090952341407989849),(858,80273610948675),(859,1121530462130856089),(860,3187015),(861,14647165200672710262850),(862,14942313105852063088706),(863,80273610948709),(864,15052993570294320398402),(865,1035908187906162790),(866,12064621030353373036610),(867,15089945614031377539106),(868,5132068675008003069529822743593160),(869,9150639005139001606187),(870,9187564032779745624237),(871,1080944184179867760),(872,702641815480746012),(873,8191291231254893748306),(875,4381495706021261461097490666356870),(882,1116972981198831736),(886,130307833077937),(887,549710062648836114465542234251),(888,5111781311226121239412233716990152),(904,684627416971264024),(919,68723436568605),(920,1067475719784079514),(933,11745411128),(934,1040453574143377615),(936,819735405792378934),(938,837749804301860922),(940,337599989572097870006552064976600351776857),(942,927821796849270862),(944,963869287847886934),(946,1026919683100868776),(947,7822338331537795268742),(949,3959881757),(951,1085489020191482032),(953,623994324020014200917109104779),(955,2454431560583041301546289728946210),(957,1135006073687965820),(958,16443531346),(959,136903627759817),(963,13960339654),(964,13960339527),(965,999913480377794647),(966,9335178537559492624589),(967,1121523315305160857),(983,963872582959571002),(1024,16980361403),(1035,13429788191944845393964),(1036,1777756),(1037,62127709175878),(1038,6980165699),(1039,6980165667),(1040,125359158403281),(1041,122059683872969),(1042,1117019161626460249),(1043,1117024659184681049),(1044,999912930488696977),(1045,544999334170386520),(1046,1080990364070625361),(1047,8486326530506415587462),(1048,100615380738099),(1049,123314603015261730619539481),(1050,12684501039),(1051,8412715216040072175814),(1052,129205167055014),(1053,2515288693821595256373964144181282),(1054,463901001410535466),(1055,7583760431),(1056,131951865233501),(1057,1080949679992578107),(1058,7584022545),(1059,481917598943272974),(1060,8120885328),(1061,1117010367814959162),(1062,14362288208),(1063,4464621021529240969264),(1064,66528037437488),(1065,7637848342013284106256),(1066,14429905050),(1067,66524144877606),(1068,9261351006325603614859),(1069,68723436617776),(1070,109962371203209),(1071,118211393167510),(1072,72846340956976084891861126),(1073,1139548161054187691),(1074,1139543212648366288),(1075,1121528814205984944),(1076,1040456872678252694),(1077,1044962122311065775),(1078,1121523864993988761),(1079,9335178533710799323338),(1080,963850593868234838),(1081,1134987379708313724),(1082,837755852756664378),(1083,2028448957264014187371642338213922),(1084,9187564043225576104141),(1085,1040432131049119914),(1086,101714959458342),(1087,139105000005852),(1088,1117010367546572857),(1089,1040432131183337622),(1090,32439284318230),(1091,1117010367546597430),(1092,1121530462063755417),(1093,14315123807345938333762),(1094,139105000005820),(1095,1004406083547447435),(1096,824241204979908742),(1097,122058341269643),(1098,13892796566),(1099,32989308706842),(1100,9298280537558256320614),(1101,9187528005075795230806),(1102,1085494517078286505),(1103,127005875364010),(1104,1053937981860438171),(1105,138548934582331),(1106,8389001245),(1107,1035930179346415677),(1108,102816082608267),(1109,1135035759427665981),(1110,544997684231585830),(1111,131951059501103),(1112,102816149790859),(1113,8191327264458348347539),(1114,999917329071677587),(1115,9150670557827942449320),(1116,9039904497501887455382),(1117,16711983288),(1118,102816686727315),(1119,1135039057962139695),(1120,132505715417264),(1121,8855437073808765796496),(1122,72544146395566073112510632),(1123,1135039063399211180),(1124,131955691233424),(1125,8634076139426424602762),(1126,1053964372488536202),(1127,118211460325511),(1128,68727597662268),(1129,102265051635847),(1130,833263249520951440),(1131,1058467972183089357),(1132,1135037413930401964),(1133,1126002723596443802),(1134,1135044010866049236),(1135,29922832695026112912244742),(1136,2170465435547780508135207559380998),(1137,1117021357562339383),(1138,824250001340702771),(1139,999913480378310791),(1140,68727597580338),(1141,1053944579131490442),(1142,32439351566358),(1143,136349642858551),(1144,262473514573408822846990909467),(1145,1085492868750647503),(1146,463924642386993199),(1147,1126029114626760843),(1148,8120623152),(1149,1139543212648317098),(1150,129205167063215),(1151,9335178522158275690552),(1152,58829241442318),(1153,53881573171255),(1154,136355885293748),(1155,1139548159443697781),(1156,1139548157295632477),(1157,103915594293418),(1158,12685009069),(1159,11745444009),(1160,1035943925054292115),(1161,1053944579131490459),(1162,1085482423054205080),(1163,1085489569880154247),(1164,75566497644411818020651146),(1165,1139548159443697773),(1166,103916131229862),(1167,130299309342794),(1168,1040449725517127863),(1169,132506722107441),(1170,131955220422673),(1171,1135020363916157006),(1172,2048207),(1173,569517102945257209550647640198),(1174,131953073455153),(1175,131951059410991),(1176,563012083009683516),(1177,113810661916807),(1178,69521425950599287017750662),(1179,563012083009585200),(1180,127008023109834),(1181,8191322734466214019207),(1182,68916963067816319242567830),(1183,1080963428250878096),(1184,74962293209726508034818248),(1185,134704738697353),(1186,128657693171867),(1187,968389382498336903),(1188,67103352950426296988295271),(1189,136351858401432),(1190,56630755123279),(1191,563016479713722393),(1192,136903694032953),(1193,14832787611),(1194,75264635363109006095352008),(1195,75264487681039784630943883),(1196,129204361674891),(1197,76472970810329540158881946),(1198,14564352146),(1199,968374534997622918),(1200,1130521717258764434),(1201,136905573728361),(1202,9335137998015148269772),(1203,117653515763736),(1204,119310837670039),(1205,15235342503),(1206,623997044287575754777094971572),(1207,68727597629496),(1208,8389279818),(1209,247613398214211335395356065798),(1210,127007620407462),(1211,8389066781),(1212,66528037503032),(1213,73752592532275843088703636),(1214,122607760990262),(1215,563012083009732682),(1216,109412682498185),(1217,1121515067826962569),(1218,1121528813870252208),(1219,1085481867526471705),(1220,76171219020335037466517712),(1221,69823878608786598065922194),(1222,1515697),(1223,1126034609567867050),(1224,1040449725517127830),(1225,8389214234),(1226,999913480378343563),(1227,5906292758),(1228,9335178530411660304589),(1229,6789226075716680278058),(1230,62129655578703),(1231,1085494518957400233),(1232,8120819785),(1233,1035925232752582790),(1234,8389328925),(1235,5906292806),(1236,1024088),(1237,837770698042949779),(1238,6174728266),(1239,9187577559523492823249),(1240,999917878962176135),(1241,626472622171585122908373622984),(1242,69521425955105635693084872),(1243,139103590670492),(1244,8486439136441897910406),(1245,8486331036855090659496),(1246,824256049930616982),(1247,1121523315976634537),(1248,1040455771153162409),(1249,1121523315976364201),(1250,8560329705974331457736),(1251,1040455772629491847),(1252,1121530463808970968),(1253,1080992019110232231),(1254,134698563764284),(1255,8597223194669492920470),(1256,55617339480852336189235242),(1257,1548336),(1258,9224435015574619799756),(1259,5839126553),(1260,9298244509318241714380),(1261,508963388580814922),(1262,122060355002569),(1263,1040450275608510671),(1264,1121528814205984976),(1265,8120664089),(1266,109406776320014),(1267,3691380761),(1268,101167352135815),(1269,13960339658),(1270,13893189830),(1271,14429667478),(1272,9224218816399394660499),(1273,1126003273486450845),(1274,15089999657227509891106),(1275,68726724976669),(1276,16617114724944771795730637837180223498),(1277,123616539322239865447612450),(1278,1450040),(1279,132506990542904),(1280,626473226929705890196754301137),(1281,1450044),(1282,1121528813869301820),(1283,8486331036855090684078),(1284,463914747386011655),(1285,1058467972183089291),(1286,1121523865060548665),(1287,9224218816401273946282),(1288,563013732277125202),(1289,75868581646976570466304134),(1290,69521425946094587946270859),(1291,579425459811504063240736440520),(1292,118761685926086),(1293,9298244509318241714379),(1294,2028456387322359833842423351623686),(1295,247614305093061503154592694290),(1296,16442474578),(1297,72846340947973834312122568),(1298,76473782548158868056817868),(1299,563012083009781840),(1300,1085495067505270953),(1301,75264524642109967228846280),(1302,999917878961684563),(1303,1085496718383251629),(1304,136903694680181),(1305,9187451394952519974969),(1306,8389091376),(1307,1139547610761617589),(1308,1121528813870399686),(1309,58830046773327),(1310,9224435015574619922637),(1311,901257829432717505183217172523),(1312,9187582063123053093072),(1313,9335178535360469106861),(1314,98531217821736868208263240),(1315,76171514199765411257778348),(1316,2048215),(1317,62128581705807),(1318,68723436544017),(1319,118761685926041),(1320,9187564043226314367183),(1321,1139536064882999453),(1322,837770698043064359),(1323,137453315473486),(1324,1139544862318485724),(1325,7584022607),(1326,563013732679901276),(1327,626473226929692370600772370637),(1328,999917878961135687),(1329,122105197364106410166902818),(1330,999917878962192582),(1331,1121523315976626377),(1332,1085494518957547718),(1333,1085494518957662409),(1334,15234662450),(1335,15772401851),(1336,76473782561672416254722225),(1337,138554908549300),(1338,132506990485703),(1339,132506990485680),(1340,1121523863249158325),(1341,396364601266618375),(1342,51132592922694),(1343,1012659133566734209357168435218),(1344,16980467934),(1345,168800160858396484364908356664655144878146),(1346,58830449516621),(1347,13318999609771288756258),(1349,127008761258150),(1350,76473192009122789901680778),(1351,132506990739537),(1352,8523395679932774531207),(1353,75564763627951440673325202),(1354,9224214310052061986962),(1355,1040455772629557383),(1356,1058449279075721355),(1357,463919145969926223),(1358,122060220801225),(1359,1040433780853498025),(1360,16443400242),(1361,13761721467540317995042),(1362,13282196222757367775281),(1363,1515580),(1364,1712220),(1365,999917878962077831),(1366,8560329705972183711912),(1367,837770147146154130),(1368,127006076756103),(1369,136905572950073),(1370,8120885277),(1371,1515568),(1372,122059683840088),(1373,1085492868750647441),(1374,1121521666105204940),(1375,837770698043064486),(1376,8560329705974532849870),(1377,1121521666105114777),(1378,76171514199764864455123160),(1379,1135044011470029001),(1380,1044962122311327951),(1381,1121523865061089449),(1382,8389091384),(1383,5503410205),(1384,1139547610493149365),(1385,901257829432726517331750387754),(1386,1139539913106481325),(1387,1139547609687875765),(1388,569517707998579937309006938246),(1389,103916131229846),(1390,63778855903314),(1391,8523413637699253952583),(1392,7584055375),(1393,64684283546847403920375894),(1394,75566534713553545852207242),(1395,842273746773524627),(1396,128100017422374),(1397,1139539913106366621),(1398,1121515068766740661),(1399,1004405533523222685),(1400,138554908508349),(1401,58830852251718),(1402,1024080),(1403,127008023118031),(1404,1121523315305275561),(1405,1121528814205862057),(1406,9335174030111171870889),(1407,1103507267192979656),(1408,9187564044322335940742),(1409,1712216),(1410,8191327264457341853834),(1411,8191327264457945694343),(1412,1121515068766748853),(1413,851283146124795958),(1414,9224218816400803971211),(1415,1116992773280178230),(1416,9224430485583491883162),(1417,1026938926433222791),(1418,9224430485583491711115),(1419,100065289355292),(1420,1116992771535577142),(1421,8389599285),(1422,8389361717),(1423,14315123789751940145186),(1424,13429788193594314203180),(1425,720925),(1426,3959857177),(1427,14905419600110645796898),(1428,1058467972115964049),(1429,1126002723327918234),(1430,3959816221),(1431,1049465169229701254),(1432,68727597711442),(1433,12416065583),(1434,5503164442),(1435,132502896590993),(1436,1058449279075868826),(1437,1085497816351367338),(1438,1085495617328111782),(1439,8892380109250009637039),(1440,132502896615594),(1441,1035927981598785670),(1442,9335178535359059763379),(1443,109413152407687),(1444,1139540462862303419),(1445,1139540463869198524),(1446,132502896558225),(1447,1044962122311000233),(1448,8892389111500186714283),(1449,842273196279382070),(1450,8670987650768647307402),(1451,1040428282691272873),(1452,1126003273486385299),(1453,1085497266528559277),(1454,128658364219558),(1455,8892330556458291241158),(1456,130299309342762),(1457,1121523865061097589),(1458,134702389682322),(1459,9150670557827942441133),(1460,1135011021960126620),(1461,75564763632450092297044119),(1462,98416425255046),(1463,70730646787499311108415622),(1464,65289853396423623583121544),(1465,136123914136696357036982884273683326713862),(1466,9224214310052397531275),(1467,1040432681274695830),(1468,96217066455174),(1469,125358755668103),(1470,7933036814229268979851),(1471,8523413684433464967302),(1472,32439351566374),(1473,8389599291),(1474,968391031765778567),(1475,118207634554904),(1476,1040455773166624934),(1477,75264635363109004216041653),(1478,69823804979453883109982342),(1479,69520097640890996886749318),(1480,2089335797133173826439968242941962),(1481,9335178535358522949788),(1482,63777513365559),(1483,76171477301772567249363032),(1484,62126098341913),(1485,8855437076007789084816),(1486,125908511481958),(1487,30239120105494),(1488,1049460773398061206),(1489,9187577545776375971992),(1490,76171182131347188388020378),(1491,66528037167129),(1492,138554572144728),(1493,100615448510550),(1494,909811796520558635),(1495,963870386017198219),(1496,999899732926087254),(1497,101167352037514),(1498,9298244509317570617545),(1499,1121528813870399654),(1500,59380809392170),(1501,128657693171850),(1502,1049465171377447046),(1503,1035947225669755014),(1504,63778855903282),(1505,1121528814205796553),(1506,1126029114627170474),(1507,508963388580814862),(1508,1121530463204548777),(1509,9224457533572756381866),(1510,68723436568618),(1511,837768498281513018),(1512,8412526042313250930856),(1513,56826413423925238221193362),(1514,842269349062525062),(1515,1126003273486385291),(1516,102816149790893),(1517,9335169523759611076788),(1518,9298244509318241452204),(1519,122058341294227),(1520,1080961228892078233),(1521,846779546430783635),(1522,132502896615590),(1523,118211594363033),(1524,1126002723126616218),(1525,8523413693231168536710),(1526,1126002723596443818),(1527,127008760193063),(1528,76473782304935348033396906),(1529,837765749569536138),(1530,9335169526511208620205),(1531,1139539913509036205),(1532,1126002722925289626),(1533,569519521387313862849040892038),(1534,100065826226204),(1535,16912711773),(1536,100617059385479),(1537,20106601885204116591857456178193096738),(1538,1116978479696125980),(1539,74961998034795331998515350),(1540,134704335896755),(1541,6863013050369096958087),(1542,102265051127866),(1543,1139543212648366256),(1544,58829241442374),(1545,968374537145409671),(1546,8670987641421523443850),(1547,67103315930837361144062098),(1548,14429667463),(1549,623991297499098544450279325740),(1550,7932924194549354545286),(1551,16711983320),(1552,56826413423925238221193367),(1553,1035927977034801206),(1554,999901933358858395),(1555,626472924366146514227314466984),(1556,9335178504020361101482),(1557,9224430507025579335855),(1558,1040457423172321486),(1559,127008962691278),(1560,76473782561672416254722220),(1561,127005405601927),(1562,9335178535360469491900),(1563,9224457533572756398253),(1564,9187577558973266985127),(1565,76171514195260712118812839),(1566,1067480117562171565),(1567,12416573609),(1568,544997684567400496),(1569,544997684567400495),(1570,58830046748698),(1571,1121528812594897041),(1572,569519521424225368697598492872),(1573,486447590205251631),(1574,1121523315976298665),(1575,9335151509361906786461),(1576,58830784872486),(1577,1130522268155568263),(1578,1117024664621293736),(1579,828762946549137542),(1580,136349643120727),(1581,117657945710681),(1582,8597218681173656813736),(1583,837770698043023529),(1584,136353804386393),(1585,1135035757279961163),(1586,963883580156223566),(1587,1103483076057931942),(1588,43433863757841),(1589,70428415494743934782554318),(1590,1053925882802675799),(1591,16443400338),(1592,129204428857483),(1593,15637799081),(1594,6899906527521399718022),(1595,576949579732933302139034615942),(1596,1080994218401956011),(1597,1053964372488560778),(1598,9298280541963685331113),(1599,62129655382033),(1600,9187478466036227449016),(1601,846779546028130443),(1602,1044952773643403353),(1603,136904567341208),(1604,75564800543955386132258950),(1605,76473782309401008670375984),(1606,1080977172481056822),(1607,9335156008563756302517),(1608,119311374590104),(1609,1121528814205788361),(1610,132506923163821),(1611,128656753606794),(1612,463918595676954641),(1613,68727262117917),(1614,18112759891526742782501747786997104674),(1615,58830852251686),(1616,128106460790951),(1617,1135020365459718225),(1618,927827294809628700),(1619,130305752514731),(1620,3837386685927263756335),(1621,8412544060559849750675),(1622,114912791191690),(1623,297137347494716228791800496162),(1624,75566534700044945590681768),(1625,137454725931214),(1626,8412544060560386654376),(1627,69520097645399546329940136),(1628,16175112368),(1629,124806315221163),(1630,9298194954321929101383),(1631,614091105974070521880817033383),(1632,75264635363083714307678375),(1633,8634112172072002207878),(1634,69521425946094035774038150),(1635,96768768565387),(1636,16846184619),(1637,74962256293718160435437736),(1638,100616790794378),(1639,76171477301772560471097400),(1640,8523395679932774998166),(1641,1116992773615460380),(1642,76473450479738993033724076),(1643,9335178537559492362413),(1644,1135011022027235484),(1645,138554170392762),(1646,1121530463808970936),(1647,2089335803783557237004478867128326),(1648,828762948495360138),(1649,100617059229834),(1650,9335178533709792256157),(1651,56221839838157080735432850),(1652,1121523862846480534),(1653,76171551088751611135492266),(1654,68915413334124902462079110),(1655,1116991675178483832),(1656,837770147146121351),(1657,8671005664617938149515),(1658,932346290217803914),(1659,1135024761962668118),(1660,72846414748457077996708015),(1661,58830449401898),(1662,8486470663288824971398),(1663,828762948495294599),(1664,9150688564528863936662),(1665,1058442681200779430),(1666,128103306305670),(1667,6789226075725204103318),(1668,968375087236792473),(1669,8892389116999019921579),(1670,8121000024),(1671,7785431127),(1672,247606446115881703097323814922),(1673,9335119977016817238189),(1674,124806650757288),(1675,75564800543957032312332386),(1676,8412557571359201657000),(1677,1026919682631073959),(1678,138554908500148),(1679,1135039055613829232),(1680,76171514195260712118804647),(1681,7859263338288086687922),(1682,544997684500291654),(1683,74962256289192566078259256),(1684,124806852108458),(1685,619038935314314707081465405594),(1686,6899906541816393212043),(1687,896317493198766215),(1688,68915671629080378624761991),(1689,124806852108455),(1690,2292159898610742275262896285294626),(1691,1139544861982556347),(1692,1062978719843836074),(1693,68915671624570731414888598),(1694,1126002723126591549),(1695,66526292156438),(1696,9224218816401475289258),(1697,136903225057464),(1698,9298262511619103187123),(1699,6936818046012461760659),(1700,76171551088751611135533226),(1701,32438747373585),(1702,968375087236792467),(1703,1040432681274720431),(1704,69823878640316744065187990),(1705,5132063720527541265758797658742956),(1706,9298280544162574434484),(1707,1135044010865787060),(1708,1040449723772100783),(1709,1121521114201645228),(1710,1139513522210095258),(1711,100615448510488),(1712,810742502202212376),(1713,1053941280395296874),(1714,824254950418882710),(1715,1026919682631098536),(1716,927840490828922958),(1717,8486430115490425069607),(1718,100617126535303),(1719,75264524642109965081100456),(1720,8486466146487138639930),(1721,75264635327079107953885337),(1722,8633913996085943459883),(1723,9187582063123052830896),(1724,702641815480746077),(1725,8633913992795529773191),(1726,1035926881885814886),(1727,463903200970727471),(1728,130305751867434),(1729,9150620988537844391975),(1730,7583793199),(1731,265742617134940179),(1732,138555109081181),(1733,828762948495401098),(1734,9187406391946964574286),(1735,1810512),(1736,96768768680071),(1737,14942425704639981224002),(1738,76171182108807195588755514),(1739,963856642323038294),(1740,102265051021370),(1741,7896017208799139078230),(1742,15053106169082238533698),(1743,828762947891437703),(1744,66524144853009),(1745,9150666051479267565734),(1746,16949685320931284596141119062757670946),(1747,7896048721899419648086),(1748,623997044324487282614945054891),(1749,563012083009732650),(1750,8892294512816187367510),(1751,6174662673),(1752,136353804386384),(1753,8389533713),(1754,66528037232687),(1755,16912711768),(1756,9335137998015349260457),(1757,9335178533706839466141),(1758,2292159898610926742703633380810786),(1759,13724936103170975105074),(1760,8389599319),(1761,164713282643604503729814963435785513353233),(1762,131955220938844),(1763,76171550850030591093735578),(1764,4026982425),(1765,117658280968208),(1766,11812593703),(1767,62129655119889),(1768,14942159969718018203654),(1769,655389),(1770,11419096704145475143537921923629227783118892949538),(1771,68727060521007),(1772,75264524651110567131840598),(1773,108807751488354105707266086),(1774,8389558332),(1775,481918149437308975),(1776,8892294512816187121750),(1777,102264849694778),(1778,76473745672688417816322255),(1779,20605468086292753856943703840346406946),(1780,129204428857517),(1781,127005875372207),(1782,16711131195),(1783,463918595676708878),(1784,1139548160517415093),(1785,113260167364686),(1786,14361845782),(1787,132499272040473),(1788,11812519982),(1789,58830784970802),(1790,968374535466721331),(1791,76473782548159417946702000),(1792,3758432273),(1793,3691323409),(1794,927827293534535741),(1795,58830046814287),(1796,1121528813870096557),(1797,1121528813870317752),(1798,8120926295),(1799,47834058006550),(1800,1116971878398484496),(1801,1116992772810154000),(1802,9298276019117369720919),(1803,9187527987483609186358),(1804,1049431081818857606),(1805,131955220938833),(1806,1035907085978181711),(1807,1117024655157944337),(1808,1121523314097201318),(1809,9298262516566905512115),(1810,9187577548526832779416),(1811,1121528812326428817),(1812,1121528812259319953),(1813,96218878656657),(1814,102816082665617),(1815,138548666368024),(1816,100617126535337),(1817,100617059377297),(1818,5132046387855612792625309716643985),(1819,1139547609419391129),(1820,630810),(1821,9335178533709792370861),(1822,463901001410535438),(1823,70126220951324129169359015),(1824,76473708738657975461699763),(1825,8892357563211104788625),(1826,14564253783),(1827,8523422702080295076047),(1828,3948067150369521066031),(1829,8670987650767372263578),(1830,131955220938840),(1831,131951865233488),(1832,9335137991417541386413),(1833,626466575550026989830371754123),(1834,1116992772810178607),(1835,309515236398254127625273671714),(1836,2028471242602572963445848871862306),(1837,1103507265045233832),(1838,623997043402050974995499638963),(1839,76472970810342185415057565),(1840,127008761127081),(1841,5838708762),(1842,815235655328219274),(1843,463924643528040486),(1844,76171182126832587268276284),(1845,7895855029178331422735),(1846,1117005969499996217),(1847,9150404814659709632569),(1848,810742502202245148),(1849,131953073528881),(1850,1026919682966642856),(1851,134696013357111),(1852,9298280511173198815356),(1853,1080962878159519856),(1854,6577381426),(1855,53881908715575),(1856,124800408707127),(1857,9187451427387777441847),(1858,594245071879327059109264850984),(1859,138554169442397),(1860,9335174030110903369933),(1861,1049464069583937707),(1862,481942341645951023),(1863,58830784946218),(1865,9150639005135377129515),(1866,8855491099955487432747),(1867,626473226929705878099173245080),(1868,8855473044873370263623),(1869,1117005967486820430),(1870,1116994972370542650),(1871,1135043459364880528),(1872,1139547609419407541),(1873,8228058599376661692494),(1874,1135043455740772441),(1875,138552290705496),(1876,1135024764043100249),(1877,343046002946017638736012063498856568250518),(1878,1117024662808887388),(1879,1035911484024758359),(1880,9298240005716868702286),(1881,1126003273486385309),(1882,9298276023511120789564),(1883,75264672153005564112576664),(1884,569519521387309359251695526038),(1885,7674638263315078406280),(1886,1117012018358452376),(1887,1022435325195247754),(1888,62871485216827957081940108),(1889,1135024762164027481),(1890,9298212957725321977899),(1891,74961592138866218084008086),(1892,544997684231733304),(1893,76171477301774766809415730),(1894,76171219020334484220641449),(1895,1035937327380496551),(1896,14362017859),(1897,563012083009323025),(1898,65289853522526062416937096),(1899,76171477301774761038118960),(1900,1080981568514555993),(1901,1080949682140225564),(1902,1080985969648336977),(1903,1053959970750283865),(1904,963872585039945786),(1905,963856092365529116),(1906,1040432681274458250),(1907,9150512881256066572303),(1908,75564763573894499638788230),(1909,85771571404816),(1910,1067478468093370536),(1911,7895864064968579842074),(1912,7895909105363168837658),(1913,963873134997553286),(1914,1139543210835968173),(1915,828762948696719399),(1916,72544035606954758604447761),(1917,1053928081825685531),(1918,571997215260455925765106925736),(1919,1035913683047768091),(1920,842273747645841542),(1921,17282053281010712182678097677928431687),(1922,118209849516210),(1923,1134986278518628433),(1924,9150548929847785488473),(1925,1117024663345430617),(1926,1117010367815032890),(1927,2454461271749148072789298374869026),(1928,896308143188746343),(1929,968376736571383955),(1930,8412557569709665771688),(1931,594267742891346063099780268171),(1933,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2511220,get4 s2511220 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2511220 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b0c40780dd1291 0x127c53787591012 0x202c21d8adc8eb3 0x3c2c53780dd092e) (w 0x127c3ac88051a3e 0x195a3acc629172e 0xc7451a86070bae 0xc641a249499012)) (q (w 0x1b040a286c71513 0x207c415845f0d7a 0x34344a4854d103a 0xb1c161841b083e) (w 0x3654667850f0a16 0x7b41a249498eb2 0x13b431586570eee 0x333c46882c309e2))) (q (q (w 0x347c40287cb0ee2 0x36544a48813063a 0x37f430044ed8eb2 0xc746ee47779a4e) (w 0x10ec30387771293 0x5ac06e849f092e 0x29c5574777894e 0x1ddc4044add8562)) (q (w 0x56c24d8365115a 0x37424f849715ba 0x13b431484a702d6 0x347c4a444ed8eb2) (w 0x1d6427688130f72 0xc3c1998e5289db 0x72c72946298c8e 0x168433746298c52)))) (q (q (q (w 0x181427083151886 0x89c415850b068a 0x2e9c391466f8c8e 0x19be27680ad0cde) (w 0x1c4444980e918c1 0x19bc25b8c611e36 0xc4c0d7820c8cdf 0x1dde06a81248eb3)) (q (w 0x354a5cbc9970dfd 0xc3c18681d50396 0x98c09e4ccf8c8e 0x19ba68fc30f061a) (w 0x349e08987778eee 0x1ddc69380d518e9 0x374571466f8cde 0x44408686d08eef))) (q (q (w 0x34fc3f44ae38226 0x1c9c09280bd01d2 0x274c6674c758cde 0x31d663a84ed1ce6) (w 0x333e393812b115d 0x31d468f831513c6 0x19bc2768647015a 0x44c08886ce98eb)) (q (w 0x19be3378c751a4f 0x327263ac8a71b09 0x207c16382c30a42 0x20fc621841b103a) (w 0x15341138d8510a2 0x12bc304882a993b 0x89c0eb841f193a 0x20b44284c9d815a))))) (q (q (q (q (w 0x327463a82270252 0x5aa63ac0ad0cde 0x327624f84a7092e 0x34fe04e87770e21) (w 0x4a4383892f1b85 0x142c1ed884109c6 0x1fdc3e587710a1e 0x365659687449aa7)) (q (w 0x354c4138e73024e 0x31d433787b9015a 0x142c08488408cdf 0x280c10a4c75993a) (w 0x32241898315054e 0x5aa10ac647039e 0x3546308215132e 0x13b40928855017a))) (q (q (w 0x296c6f942158cde 0x354e2748ae09913 0x87c4568b2d0e81 0xd9410e821902b6) (w 0x3034203840900ae 0x143c206850b1912 0xd140f78c409b87 0x117c36086c70d02)) (q (w 0x3b2441582c70586 0x34342a6881d103e 0x22b40ad8aae903b 0x13a4416850c903f) (w 0x207c41287410256 0x5ac074849b06ca 0x42c6e1849f094e 0x207240fc00b0226)))) (q (q (q (w 0x143c285841b083e 0x85440f866e903b 0x3c1598d06842b 0x357418a83330686) (w 0x1f8c1318d1f0eee 0x1dde32388710e3a 0xd0c1598f1318ad 0x12dc3bb8d1f062a)) (q (w 0x207e323881d094e 0x142c115841f06f9 0x34221bec3450a1e 0x129c41287e505a2) (w 0x359c3a0818d06fa 0x357418a83350666 0x1b0c1318d1f0626 0x1da43e387ef0fe2))) (q (q (w 0x2b721bec647103e 0x38c64e849b1e22 0x207e60e87108fe3 0x129c25b816b0fe2) (w 0x22523f8c81d093e 0x10241b28483017a 0x143c52d840d0fae 0x22543eb482b82d6)) (q (w 0x20ae41580e314b6 0x1d04118812d0e05 0x35341598acf068e 0x37464e843b014e) (w 0x20ac253882502d6 0xdf43f886c30f6a 0xdf610a866f09da 0x13b60e882630625)))))) (q (q (q (q (q (w 0x19be33c83b709bd 0x51c0a580ef05c5 0x224240fc81f18ae 0x207425384b71a7e) (w 0x854088881d8d86 0x1114337482b86fa 0x32740808a5b0fae 0xdf440e80a5013a)) (q (w 0x85441587f10fca 0x353415989788cdf 0x2944158c9d0cde 0x85440e80a3013a) (w 0xcd468f421586fa 0x19142cf437d8c8e 0x10343c387da8cdf 0x120c287836506da))) (q (q (w 0x215405e87e91e16 0x1fc610a8805024a 0x2cb46e9807b0235 0x1c9c09587070636) (w 0x1d14420831b13c6 0x404089810b0f72 0x2940888c7480f7 0x1fc403d86cf013a)) (q (w 0xc54553407b842a 0x16041db8bac8237 0x16c2d1851312fe 0x1d1c54c8ed7101a) (w 0x20546c288a5062a 0x16e4088227100e 0x16046df85a71545 0x6bc0ea880d0a26)))) (q (q (q (w 0xc3418782730496 0x1dd46c28315107e 0x191c314818d0ff6 0x201c3fe805b0c9a) (w 0x266a02dc8110f22 0x20fc18482b3035e 0x1b941318d85062a 0x20443c8822700b6)) (q (w 0x15442a78e5880b7 0x21142f0850d08b6 0x4a438442158846 0x1f343ba82150fe3) (w 0x361418b83190ff6 0x89c3dd8b2d0e8e 0x16c40387911022 0x229440a405b80f6))) (q (q (w 0x22c4487821f0c52 0x16c0e7807b0ffa 0x224c0948f16842b 0x16c03d82150e8e) (w 0x196c11785ac842b 0x205422a88a50652 0xedc1358d5d09b2 0x38b4719840719de)) (q (w 0x108c20f87dd0e12 0x142c2868ae1081a 0x16b63e6877509d2 0x10ec3f580e30151) (w 0xedc05584d9088a 0x38b4719840719de 0x2b84384840d0fba 0x20542738db30a1a))))) (q (q (q (q (w 0x20442d6874706fa 0x1ec10a86e504c6 0x9b469a405b80b6 0x38e4178841f08aa) (w 0x374c56783430a16 0xc6c2748b2d0206 0x1c246308844842b 0x1d1c136c129024e)) (q (w 0x1f343fd87bb042a 0x16c40888550eea 0x9dc1a1405b80f6 0x115618c868084ef) (w 0x16a2d6c0df1129 0x42c3a347918226 0x1fec3e68775042a 0x204402d87910f76))) (q (q (w 0x444372479180f6 0x207602d807b0f22 0x1dd410a81090e8d 0x20443dd87fb0f9a) (w 0x207402d87910dca 0x44c372405b80f6 0x3184285407b8222 0x207609280d50f23)) (q (w 0x1ce2415c0d5025d 0x143c4a6840d0f16 0x13a43a0873b094e 0x1e1240ec81d0f17) (w 0x269c38e482d932e 0xb8420482c906ca 0x20b42878b97081a 0x49409380bd18c2)))) (q (q (q (w 0x11cc08e48ad8252 0xa0430e804f1337 0xcd4335830f061a 0x142c75384e10c8e) (w 0x34b44cb87609533 0x15c4878237017a 0x19e445688b1024a 0x16c40e812718c2)) (q (w 0x49c63081291532 0x180a40ec855103a 0x2d82456c1370272 0xf7412d4a99835e) (w 0x284432a85ff0892 0x3ad47618cf70646 0x19a508c7e10f82 0x15c2034067884e))) (q (q (w 0x1f9c2898a109547 0x129c25784b30fca 0x2e5e5ff850b0a1a 0x2eb66bc8e0d10e1) (w 0x2eb41318a8d172d 0x207a5cbc2e5051e 0x182c12d4bad9e36 0x2242fe8603072e)) (q (w 0x21cc289844508fe 0x139474387ed1012 0x26a47688d0d09c6 0x143212dc50b0a1e) (w 0x1f9c27385131422 0x12bc2598ec30fca 0xa3c12dc25b094e 0x30762228dfa9423))))))) (q (q (q (q (q (q (w 0xb945cb837d1421 0xd0a508c81d175a 0xc541cb83451806 0x1de468f844508fe) (w 0x343427184e50fda 0x142c28789a91da2 0x139c2d7850c972f 0x3b0c3e087e119ee)) (q (w 0x2e5c25384af0966 0x15dc3248a81015a 0x2eb402d85d11422 0x7447744a11903a) (w 0x24aa276c64909da 0x8ec0b884090566 0x39c420687390686 0x3574287894d062a))) (q (q (w 0x98c39d87411a3e 0x191c2858d7909d2 0xa3c172825b17ea 0x284440e805b09da) (w 0x2074276825b06fa 0xdf6508828f05ca 0xdf425384b70eed 0x13b4172828f04b6)) (q (w 0xd0a1bec81d1422 0x1f3c60d834703d2 0x26a4318862f09ca 0x87c43044ed8a16) (w 0x125c24d844b068e 0xacc07184ed093e 0x5c460388011e26 0xdf440f80e315ce)))) (q (q (q (w 0xdf640e805b1422 0x13b600580e9171d 0x4923bbcbfb1269 0x129c4cb881d817a) (w 0xb1c700486182d6 0xdf442a88609257 0x3fc166800c86fb 0x2cdc10c803b046e)) (q (w 0x101c59d859a90c3 0x211a508c1d30796 0x26cc1b14b3b844a 0x1a2c4c380c89367) (w 0x269c01083971116 0x3b442068d0d132e 0xd942048cbc972f 0x143c4d4840d134e))) (q (q (w 0x7cc66b4bad894e 0x2fee3228cd511f6 0x21ca601c12717fd 0xd1a5c1c7551706) (w 0x109c4d949239246 0x5c410b49b386ba 0xb341564c078476 0x23ec0f98cd49837)) (q (w 0x2c365868d1e98eb 0x2d12683c13f1519 0xeac07f4b458502 0x23cc20143ab874e) (w 0x34b6089837c9a3f 0x207a12dc2e504b5 0xa3c696825b0222 0x1dda12dccdb06fa))))) (q (q (q (q (w 0x4246db4cdb81d2 0x29bc12d4b839706 0x34b45d6816a9a5b 0x2eb469684ec975b) (w 0x13b45088cda89db 0x96c02d800b175a 0x34b45c1825b8a2e 0x29440f44ed86fa)) (q (w 0x12dc0b58d3f193a 0xdf412d84ed094e 0x207c779425b9a5a 0xdf4088837d0226) (w 0x207e40f887089db 0x1e2c07489950eed 0x454285850f081a 0x1b4a3c5c4ed06fa))) (q (q (w 0x143c222875d081a 0x42c361881f129a 0x4ba369c37d0f16 0x2cdc1b0846710c2) (w 0x42c22781711046 0x1ddc5c7805500a6 0x3a440f8c9d155e 0x1b4c253816b093e)) (q (w 0x1b4e276805b06fa 0xf6c0b584e3172d 0x4ba3c5c50b0a1e 0x2fd407e81dd166e) (w 0x2c6a6882f092e 0x424052809d0146 0x96c02d828f0f16 0x2740528c9d0112)))) (q (q (q (w 0x2a04276837d0da6 0x15433c425b84b6 0x13b6630899686fb 0x1fac09280bd01aa) (w 0x2c8a369c25b10aa 0xacc77b478b98c2 0x21860d18248903f 0x3c52508c17b11d5)) (q (w 0x2e0e10d821d0346 0x2e14003844f128d 0x2e5e0e78312970b 0xb8a5d6c2631519) (w 0x4fc62b82b101aa 0x336e0a581470276 0x1bc2696c13b155d 0x3aea378c9d90a4e))) (q (q (w 0x7441214d35847e 0x149c29485ea9a7f 0x27064e08a9e9b87 0x23426eec00507a1) (w 0xca44984df38652 0x27364e686389bf7 0x1e92555c3871555 0x37f63cc86f90832)) (q (w 0x34fa700c55f1581 0x16642f581a503e2 0x37ec3f64d3f8bde 0x394e39d87e70fd2) (w 0x157c2a1819b18f9 0x26bc3384c7d9ade 0x39660e78b42935f 0x842738c3d10815)))))) (q (q (q (q (q (w 0xfa43b74e7382ca 0x2b621f4c3e50d2e 0x2b2a34bc007013e 0xb54684476f8ad6) (w 0x255660f895495b3 0x32e2352c5030d49 0x8f42194d09843e 0x3a9e2da8a769d23)) (q (w 0xd02174c35705d1 0xf7c1a34341844e 0x381670287de9d6b 0x3aee38181650df1) (w 0xde2766c14d1d99 0x5d471043798d72 0xe2c0bf85489c43 0x3ba610f82189daf))) (q (q (w 0x3bce23184691369 0x3bde40281650f49 0x1f72788cee9068d 0x38c09e4927924e) (w 0x3552609c2b11826 0x219c66e855f0b82 0x1a4036843c9aab 0xef425583ff0822)) (q (w 0x864056406986da 0x34be0168d2e8823 0x284c20380051775 0x2eee0ad8dda9427) (w 0x17842ef81ef195d 0x2fc63238bf09e27 0x272470582871a39 0x12c425a86c09e2b)))) (q (q (q (w 0x3c6614382da9e2f 0x361410f8deb0159 0x32ec5f54f1b868a 0x32ee11a8c33042e) (w 0x6041c48a6f16b9 0x97e12f8d4c96bb 0x106c28683e10bbd 0x14040758b069a9b)) (q (w 0x18f42b48afe960f 0x13942864aff8c82 0x140424b4f1d881e 0x2e842b846978d2e) (w 0x3c7e0d18c5e9743 0x319e1678c6719b9 0x9da790c1910415 0x9de6ce868113ea))) (q (q (w 0x27225adc5c116b5 0x13d464d4f238c22 0x27840fe89849937 0x1c48889349e4b) (w 0x3c9e2738dae9223 0x205a794c5b910cd 0x3342795c1b9146a 0x6646574cd18a02)) (q (w 0x3cb67908da4995f 0x2c52797c3650905 0x167258ac1130c92 0x6e417a4f3187d6) (w 0x3cd61948d849e67 0xd1c1a1818f13e9 0x3ce60bd88389e6f 0x19e203806700b1))))) (q (q (q (q (w 0xab40bd82630275 0x29bc28a4f3b855e 0x2c463248b109e7b 0x73c5fc890f0019) (w 0x3d0616982ac9e7f 0x4927a1c17d0a91 0xb44664f45984a 0x3d2604284389e8f)) (q (w 0xaba7a5c9611491 0x39c0888503182e 0xa7c5f78484982f 0x15ac5e485f097df) (w 0x3d3622284de9793 0x18f47a7c2830cd5 0x18f27a8c6730c26 0x3d4e33986131be2))) (q (q (w 0x3d560b58ad70ec1 0xf3a69fc6491a7d 0x246764f5787ca 0x3d6664a8ced801a) (w 0x23aa7adcb7d0159 0x146624f5d96fa 0x76a7afc1dd198b 0xb5c6b34cc5998a)) (q (w 0x235c1b14f6185b2 0x2b246bcc9311e6 0x15a450b4f63842e 0x17bc4c285f10b7e) (w 0x19145094a178d1a 0x179431a86690ce2 0x284e50b85690abe 0x3bea7b2c5e50c81)))) (q (q (q (w 0x101a77dc2f11bbe 0x102455e8bbf1bba 0x3d9e22284849bbb 0x27247b4cc6b0c71) (w 0x3126624844c9ed7 0x32da7b6c2290d01 0x2bf428a4f6f8666 0xb843c14afd937e)) (q (w 0x311c43386fd046e 0x2bf47918d690b82 0x382c15989c90c26 0x16fc0c987669ee3) (w 0x3454007800d0012 0x3dc44798f2513c2 0x3c8c57e852b0c26 0x263432047679392))) (q (q (w 0x14142014f718be2 0x14c42bf8365076e 0x16d46b18d7d0a26 0x15ac2a585a10b82) (w 0x1e2429844039ee2 0x2400885130a96 0x3c6b38d1511f6 0x3dce6e1856b001a)) (q (w 0x35f27bac6471251 0x3dce7b8856b1ee6 0x293a7bbc1130c51 0x18f433882db08c6) (w 0xf2442a83630c22 0x14144ca8407142a 0x15ac2b48dc30292 0x100c7b98b5b1ee2)))))))) (q (q (q (q (q (q (q (w 0x125c05281249ef3 0x19cc2048bbd01c2 0x26e27bccf711ef2 0x19b4308836307ca) (w 0x15a46e18f790cd2 0x100c7b98b5b1ee2 0x19b44a284069373 0x99432384c70622)) (q (w 0xf944f54311800e 0x19a4336861106c6 0x279c39144c79b86 0x2bcc3d14f798f42) (w 0x3de47bdc53502ca 0xac0928115024e 0x131c339840906ca 0x15a42a580ad0622))) (q (q (w 0x23ec11b821f1ee2 0x142f781f10a2e 0x3dcc5ad89b9000e 0x284c50343118806) (w 0x131e467823716b6 0x19cc4f486350cd1 0x131e2f78b5b098e 0xc442638f7504cd)) (q (w 0x100c7b989b9000e 0x141450b43119ee2 0x131e4ca81248807 0x11d44bd844b0296) (w 0x19d432f8a170812 0x16fc1b185e5050a 0x184c31e8dc30ad2 0x25ee2828f710622)))) (q (q (q (w 0x10247bc83651ef5 0x191410f8f5d015a 0x6244bd8df10bde 0x15ac2a58a13119e) (w 0x18f414182cf1c6e 0x3dd47b883110c26 0x26ba188c7670a0a 0x10ac4798a530c22)) (q (w 0x25ee2958de4919f 0x26ba4dcc5b50745 0x25ec31e811b1b1e 0x1473849af881a) (w 0x33c24f4cb01005a 0x26bc1884a07800e 0x165c1f189d48623 0x1f440748496935f))) (q (q (w 0x142a509c43b088a 0x19b421b84e118ca 0x3d4c6b48b5b046e 0x1dbc33a85ef0a06) (w 0x33c655b863c942f 0x144c50985fd0c0a 0x19142f787d9043e 0x285e3eb8a170ce6)) (q (w 0x191c6f2c76b0f59 0x39c434f8a429ce3 0x15a41598c4f0e72 0x35a42e086390c7a) (w 0x1bf2521c76f1d42 0x30dc623878305c2 0x88c0af820a9ce3 0x312c2c283d90bc6))))) (q (q (q (q (w 0x1dac39c4f538372 0x3d4c3c182371b76 0x1f6428985ff049e 0x1d6c2e8864d1ce2) (w 0x8dc5ec4dbb83be 0x92c31a89ba9ebb 0x8fc55d85ff0be2 0x1f6428982e10dfa)) (q (w 0x3d743c187d51ce2 0x184428b8dbb0f5a 0x35a43eb8a430c0a 0x19b26ddc76f1d42) (w 0x170447d83e903e6 0x17041d18a1687d3 0x1f543b78ea11ad2 0x36ec15986410ad2))) (q (q (w 0x86a50bc3110ece 0x1eb47a987831776 0x144c50b81f90666 0x1b6c1b183e90fb2) (w 0xb0432086810ad2 0x18846dd82b3058a 0x1d6c3e985d10c9a 0x18440ef87d70faa)) (q (w 0x3a846b48a430a2e 0x285e3b383110ede 0x29562898a550a65 0x3d744dd824b0bfd) (w 0xfa43ec851314aa 0x19042a5856906c6 0x1f5450b871b05aa 0x1dbc7508d690fae)))) (q (q (q (w 0x290c28b86110c0a 0x17f250bc3110ece 0x19143ec85131426 0x290c3028a170ce6) (w 0x284e3b383110fae 0x181421d8f6b0fa1 0x144c2ff86031cfe 0x19143d687d904aa)) (q (w 0x285e3eb86730c8e 0x2f423e84990fa1 0xacc298829b06ca 0x10ec31c863d0a96) (w 0x9542ff86030c0a 0x1d9c50987990fae 0x2a3c2864a438622 0x35a2331c4e10cc6))) (q (q (w 0x2956336833315f6 0x29542d086651a2d 0x184c52187ad142e 0x1d9c30285ff0496) (w 0x19961888a130f32 0x3d74751856b0cc5 0x1262331c6130cea 0x152c1b2864110fa)) (q (w 0x1e0c6b5853318a2 0x285c3eb87d10cc6 0x17f421d8a430f5a 0x284c3cc87670c0a) (w 0x17f422286650622 0x2a6433444998c0a 0x1e0c1a183151e22 0x152c15985331ad6)))))) (q (q (q (q (q (w 0x1f5c24c86390c7a 0x1d9c5098799142e 0xc443eb85130622 0x3d5c52c44998ece) (w 0x285c2da859700ae 0x23ec3b38a130f32 0x198e18884990fb2 0x35a42b58a03181d)) (q (w 0x3d5c336831503e6 0x165c02b86630c26 0x284c3cc8a1711f6 0x12643ec85b50ece) (w 0x12663b385170622 0x1502331c2c90e35 0x14c21d2c9c5074a 0x11141bb466586d6))) (q (q (w 0x213e42783468ecf 0x2fa243ec1c91c55 0x11143004a178ce6 0x295621785ee9487) (w 0x1d82547c5150749 0x85c5ab853b145e 0x143a517c1d11b5a 0x158c2f84a99893e)) (q (w 0x29e61418a7895f7 0x19025ddc12d0e39 0x195a5f4c6391e32 0x7f447e4d178b46) (w 0x20ce419850c9b77 0x2e6438e84370ce9 0x94c3cd86470f0a 0x259e4f389669c57)))) (q (q (q (w 0x39c63c282271e6a 0x1fb278cc4e715c1 0x38ae3cd8e2b1ce2 0xd1c39d82b91775) (w 0x1c725ddc79b114a 0x108c2864e7193ce 0x18f44c787609ea7 0x192467585170f1e)) (q (w 0x54c4858a0e99d7 0x174432481d119d6 0x220415982531c56 0x242e3cd82b90e3a) (w 0x17740a2839f1b25 0x195c19f83270bbe 0x168c31e860514ba 0x1d7c3f0890b0fce))) (q (q (w 0xadc44082b30f82 0x15143f6879b056a 0x13a439d490b8fda 0x211437f812d19d7) (w 0x295a7b5c49f0a16 0x242c32384e915c2 0x373a52bc73b04a6 0x8c41a2832b03de)) (q (w 0x295c08b812d0dfe 0xad438e890b0c9a 0x1d7c3f082b9056e 0x242e12982e50f36) (w 0x8bc195826f0531 0x45c1a1834703d2 0x1934172875f0fc2 0x107c22086bc94af))))) (q (q (q (q (w 0x13a471c850d09b6 0xa64125830d0202 0x7a4190822f028a 0x1f841a18347062a) (w 0x1cec32387c10ebe 0x94c3cd890b14ae 0x373e0bf821c94af 0x25dc1188dcb0e75)) (q (w 0x242c52b87ed068e 0x14146a987d09217 0x1fb427a8e5294af 0x144c6df4dcb8e76) (w 0x3dac3b0878f0fca 0x372c3268333065e 0x1c7437f86eb025a 0xad414882310d8e))) (q (q (w 0xd1444082b90576 0x1f8412983150686 0x242c2e8879b0ebe 0x366c10d4e538aee) (w 0x184c6184d9b9c6e 0x366c7154f7182a6 0x366e7b5890b02b6 0x1af4277841b0a19)) (q (w 0x12cc19081450d02 0xd0c117822b095e 0x1fac44088f912f2 0x1e6c3e0875f0fc2) (w 0x20ce419850a9ed7 0x3dce20f84b50a1d 0xc84340883309de 0x279c1a1822f0456)))) (q (q (q (w 0x3dac6cd871d0572 0x1e6c3e0875f0fc2 0x366c094873a9b37 0x108c6458f529b37) (w 0x191c6cd86ff0462 0x3b4a645ce5304a6 0x3dcc13b4d9b8462 0x3cdc117822b1066)) (q (w 0x4b438e82b913ce 0x372c2d18d9b0dfe 0x1d7c3f08c8b0fda 0x242c2e8879b0f82) (w 0x87c4e942778aee 0x56c41c82529067 0x38ac13b87e71216 0x242e0ba821a84ef))) (q (q (w 0x150a645c7611b5a 0x263c69b4dcb8bca 0x1e6a715c647065e 0x74447d4e5391f2) (w 0x143c22386309da7 0x156279bcc5b088f 0x4441864559832e 0x1d84619887104c2)) (q (w 0xc540e281cf1216 0x94c32383431e22 0x18844408e53043e 0x16042d08dfe9ed7) (w 0xd0c7888315035e 0x22047b587e50a26 0x1f8c3108e53043e 0x1fa476987e70c8e))))))) (q (q (q (q (q (q (w 0x17b26ffc25304ee 0x16042d08a371bb2 0x1c726ecc1af038a 0x376410c4e539ae6) (w 0x376613b87e904a6 0xae42df85e51ca5 0xd1c3098a370566 0x144c6ec821f1b5a)) (q (w 0x1f8c3cd82530fca 0x376613b87e90fce 0xb5c1d384690991 0x1d84309863b1392) (w 0x157c7ae85411eaa 0x37fc3f58dd9189a 0x9dc3f482531da6 0xc240898da6874f))) (q (q (w 0x29e413d8bdd0426 0x2f646454da782a6 0x18ec6d38c8b9b5a 0x157c2a18541005a) (w 0xa1c6454da78fd6 0x101c339830a9917 0x23cc5238a1b0426 0x11ac0a982890502)) (q (w 0x322c7058ac114e6 0xe9c3f182531b4e 0x1fa43f5855f0a86 0x263c66e4a1b84ee) (w 0x30dc0e8876117da 0x1fac6268a1b0c92 0x286e12982770fd2 0x152c645c8810c59)))) (q (q (q (w 0x179c47e4da78c42 0x23f632481d10b32 0x376610f8881068d 0x23f42f84dff8c42) (w 0x1fa41298dff1b4e 0x87c47c4e5384ee 0x322e3108c8a9da7 0x3d563cd8ed30431)) (q (w 0x37fc6d3cda717b9 0x33dc7298f55038a 0x9dc3f482531436 0x7146d34a1b874e) (w 0x9dc3f4825303a2 0xe9c3cd8ed30432 0x190c5618e709b4f 0x16645f6898f0bca))) (q (q (w 0x87c3f18649178a 0xa446ed4dad9b5a 0x27d42ff86db1bff 0x144c1a38345056e) (w 0x1f943af87e10fce 0x394c0e88dac9ca7 0x394e3f587e9043e 0x144c2a58dcd0a65)) (q (w 0x7440e287e717ba 0x94c3cd8e530432 0xe9c3f682770fd2 0x369e6d38a1b0fca) (w 0x193c6e6caa90bdd 0x1f9c28985810b42 0x94c10c81af03a2 0x1fb43f282770fd2))))) (q (q (q (q (w 0xd1432885808c9f 0x6bc0e887e70a26 0x12c2c04e538fca 0xd1415b86510afe) (w 0x36b43f38513068e 0x1fac327821f1ca6 0x1f946d386070c1a 0x1f841d387ed1436)) (q (w 0x1fa412982e50f36 0x1962025c20304ee 0x376410c43a789d6 0x19245f6898f19ba) (w 0x9dc3f48517145e 0x94c025851503a2 0x283c4198db88097 0x145c7158bf10ec2))) (q (q (w 0x14542da82530c92 0x3a9a306c2770fd2 0x27fc1d18abb0486 0x1f8c3b086131102) (w 0x34dc324866d08de 0x94c13b87e90b6a 0x2f6c4108afc8c9f 0x53c2da86490cda)) (q (w 0x145428b856310ca 0x87c3f189d31067 0x1d84197864e9437 0x286c6dc464f84a6) (w 0x9dc3f4804b0c9e 0x94c30681cd0a2e 0xafc317460d8a2a 0x1684273865a857f)))) (q (q (q (w 0x382a50dc3150fda 0x2354517ccdd14e6 0x1fac4338e091bc2 0x369e15d834294e7) (w 0x145c18a8a1b14e6 0x18bc0938c5a9437 0x183467b879b0576 0xb8437f4a738e76)) (q (w 0x1fb464d8a729b5b 0x94a539c60d19ee 0x23544334c9b941e 0x192464d81cd0b12) (w 0x1e6c0258a1b0a2a 0x29cc3f58a2f04a6 0x9dc3f485170c1a 0x168427386549437))) (q (q (w 0x286c6f088671937 0x1fa430687ed0a2e 0x286e53987eb04ee 0x36b46f08b031309) (w 0x286c30289c9093e 0x29cc3f58a2f0566 0x9dc3f4804b0f0a 0x350250dc60d0a2e)) (q (w 0x219c5238a790b12 0x145c13b87e90abe 0x183412985150c92 0x286c0a9814f0486) (w 0x36843f54a798096 0x1e6c37f8a791b5b 0x1faa53cc04b0f0a 0x2eec3f64a7394e6)))))) (q (q (q (q (q (w 0x272253cca790c1a 0x291c20682871532 0x157c53c821f0be2 0x183450d815314e6) (w 0x183613b87e90a2e 0xae478b89f50685 0x13d439d812d0e3a 0x1f043af87e109e2)) (q (w 0x46c31e4a1b8f36 0x13ba08dc6110cd6 0xd0c096873b09e6 0x1fac4408c611342) (w 0x286c3f686470236 0x1f8412982230442 0x2aec3c287c10ebe 0x138413b87e90fc6))) (q (q (w 0x191c08d44f3893e 0x2eec47c87ed0fd6 0x2aec3cd825309e6 0x127c28684e10fc6) (w 0x103413b87e90a1e 0x279c00b411b8096 0x1b0434282251c06 0x143c22d83d70732)) (q (w 0x1bc1fd83fd0a1a 0x1f843e8811b0dfe 0x12c3c2879b0f82 0x233c6d64017881a) (w 0x13a43f6873b066a 0x10bc37f87e309ce 0x94c286850f093e 0x103402587850f36)))) (q (q (q (w 0x5e13b87e9002e 0x21940e681a50c9d 0x1fa412988fb0d1a 0x46e025860d04ee) (w 0x322a279ce6b0419 0xcc017464f99ee 0xa7c15c80bd0e3a 0x22412b88710532)) (q (w 0x88c11086ff11be 0x14cc038807300de 0xe340c2826b0416 0x15a43b081651ce6) (w 0x1fac2b5889b0abe 0x1fa43cd854b0c9e 0x12c3c287d104ee 0xe365dd84f2830b))) (q (q (w 0x7340c285f1043e 0x1fa412981af03aa 0x1e1408d87ed04ee 0x13ce00b87d10096) (w 0xe36025838d0f09 0x2cc30a84fd08e9 0x1d841b1812d1586 0x21c2b585691a0a)) (q (w 0x2c02887eb08a2 0x152c0c2864f000a 0x87c11285f10dfe 0x46c3f687e3071a) (w 0x5c3e8804b0f0a 0x167c13b87e91796 0x192430684f3178a 0xcfc14c40b384a6))))) (q (q (q (q (w 0xf6c32a865b0bee 0x81c59383fb0d7a 0x2eec7358e3c830b 0x14cc2298369030a) (w 0x5941b1826b0a6a 0x15ac44d85690ec2 0x1f842a5864f0fd6 0x1f8c3cd87c10ebe)) (q (w 0x12c3c282770fd2 0x22944b341858fda 0x6141c6c5f1043e 0x46c3f6879b0166) (w 0x1fa45e580170fa2 0x167c1db8bc504ee 0x183427985990b42 0x35ca059c2530c92))) (q (q (w 0x184c51b83ed0bca 0x226c2a1411b95ae 0x83c71e815b0fca 0x46c6f086ff00de) (w 0x1fac15982b90e3a 0x1f8c10f88f9068e 0x17d42bf41858fd2 0x19ac27083bd1476)) (q (w 0xd8c645832f0c2e 0x2bec2b087eb0ec2 0x170474687e51136 0x17bc2a585a10b7e) (w 0x94c32381850be2 0x9dc3f487e30f36 0x2cc3f380170c1a 0x61602587850fa2)))) (q (q (q (w 0x193c746889b0fd5 0x1e1413b879b0a96 0x6143f6838d0096 0x1fa43cd80b30fce) (w 0x2f22059c01704ee 0x1fac121814f0c3e 0x12c3cd88f91776 0x17c410f85eb03fa)) (q (w 0x1fb400b82770fd2 0x9dc3f489d906ba 0x94a0c2c577002e 0x61605981851eea) (w 0x6143f386491251 0x3cda0c2c0b304a6 0x1e1417086ff0256 0x22044ff85e50fd6))) (q (q (w 0x6142af80170096 0x14d2129c2770fd2 0x6142a580b30f12 0x94c3f2879b02ca) (w 0x5e0258785002e 0xc2a025c3bd0b05 0x137a059c30d1142 0x94e2228185877a)) (q (w 0x1b0213bc7990f46 0x2db21c6c4a1094a 0xfb641c8b110052 0x1432279c8c91725) (w 0xc6c179460d89ea 0x8ec6c846178206 0x1a161b684828c9f 0x196a3cdc31f11a1))))))))) (q (q (q (q (q (q (q (q (w 0x181c32a4881863a 0x191c6938b0c9143 0xccc73d48cf82f6 0x233e0b888cf065e) (w 0x346473d82830559 0x3b2a46fc1710ff2 0xacc156824b1a42 0x145c69c83150686)) (q (w 0x5f446f81ff03e6 0x19cc09248cf919e 0x349c467817b161a 0x9745c148cf82f6) (w 0x233c3fc82af0562 0x1b3c6938b96919f 0x237e46780df01ca 0xa944548ccd0439))) (q (q (w 0xa9c10e4967919e 0xc2246fc8cf11be 0x300410e82a71a4e 0x5f412d4a1b919e) (w 0x300450d82fb0556 0x20444b388df0ce6 0x237c0e78ccc91bf 0x362c46748df919e)) (q (w 0xa246604a1b92ce 0x5c418486291876 0x259c46787f9054e 0x227c0028d2711be) (w 0x73c10e8a1b039e 0x13ac3a142899436 0xaec3dd4629901e 0x237e02b8218919f)))) (q (q (q (w 0x2df456489390bd2 0x754549496781d2 0x170445b4a1b962a 0x95417a48b7829a) (w 0x29ce113820a946f 0x317253cc9650931 0x2a4e282899500a6 0x33cc63b81cf1ebd)) (q (w 0x33d40028a9310aa 0x54c0a78505059e 0x2a8c5978b3c9527 0x3d12586c505000a) (w 0x16545de81dd01c2 0x86c2f484070f0e 0x141433a8b2f027a 0x3d140ee4b15961a))) (q (q (w 0x1e1c47385951942 0x2cbe2828675080e 0x3284205859507a1 0x2cbc21385e90436) (w 0x141433a8b0d162a 0x31746508786961b 0x157c5498b0d043a 0x1f22549c153029e)) (q (w 0x2c361a683510afe 0x235a58ac3b10ae1 0x74c2cf48d78b6e 0x2744f84b2f8796) (w 0x1a340d28864813b 0x8640cd883893e3 0xcd47594b3d83a2 0x283c02a8bb296fb))))) (q (q (q (q (w 0x87c6dc4b83861e 0x27ce19a89f2972f 0x126a5ddc1d517ad 0xec472e4bc9886e) (w 0x9746ab857106b2 0x300611b876497af 0x317612e8c07042e 0x322e33a83030439)) (q (w 0x1f643eb8c1d0fa1 0x33de7118e249983 0x24da6b9c4a90de5 0x19fc1c64d8b844e) (w 0x364675489968cff 0x3cc26d6c36d1ecd 0x3947804dd987c6 0x16fc21885f29c57))) (q (q (w 0xecc07c89430072 0x73c62e4039835a 0x6b63248bca81f3 0x35121d9cbc10e85) (w 0x472218ce231336 0x1842648cf708da 0x44c06a80e90662 0x15ac3b285691c56)) (q (w 0x97415188bb1aae 0xf3621783cc9287 0x4bc02c8e43010e 0xd7408980d504ba) (w 0x6b400280d51a0a 0x15ac3b28e2b0396 0x28bc28b88bb1aae 0x266e4a182a304ba)))) (q (q (q (w 0x2f0638186850dfd 0x1fb439d82251149 0x317602e812e9797 0x3544a184c91336) (w 0x1d9471580e90ad2 0x97445d8d570ad6 0x18421845698546 0xf3402c49438662)) (q (w 0x44c721805d010e 0x72c00280d51a0a 0x250c415825d0eca 0x15a431e8d4506ba) (w 0x145c3b281cb035a 0x9746ab8a2f0ad6 0x38ac08982a31176 0x191c4e9830e80bb))) (q (q (w 0x15a60378bc0879b 0x15a466085051989 0x20cc4cf882d041a 0xf340d782f703aa) (w 0x127c01c821f0482 0x5342b5876f0c76 0x3a4089805d1eee 0x2f412588bb01f2)) (q (w 0x38ac00282a70546 0xc5402b8b828073 0x10346c28647080a 0x142c287884117fe) (w 0x127c28288c30252 0xe415382a304ba 0x3a47158005177e 0x2ae45de864080bb)))))) (q (q (q (q (q (w 0x17428280050546 0x38ac45480e9105a 0x297202ec0bd054e 0x178207cca270a0e) (w 0x10142068429125e 0x1aac2b683630792 0x127c07c8ea91eee 0x145de854b1dbe)) (q (w 0x127c3208ed90a4e 0x354151849f1462 0x17407480391c56 0xa9c71588a9015a) (w 0x1fb46fd873a80bb 0xf36241889b0fce 0x18f430280f91d51 0xf3424f8edf1db2))) (q (q (w 0x152c122812917fe 0xf242e3820101f3 0x3172100c1cb00a2 0x3e4043406180c2) (w 0x3e60028d05025e 0x149c7bb83310401 0x72c089806100b2 0x18402c840101f2)) (q (w 0x149c7bb87650396 0x15242a189c306ca 0x974454805d0a5a 0xe415382a3017a) (w 0x38ac08980d501d2 0x296c3f4405d8a2a 0x3aa2030ccc1132e 0x3e676c8edf0a5e)))) (q (q (q (w 0x19d464286470a96 0x14545f580611982 0x3540748005017a 0x38ac01c805d0242) (w 0x17612582a3054e 0x2eea030c5a7037d 0x6fe0568649106a 0x6fc3f48ed9132d)) (q (w 0xa9c05e805d12b2 0x38ac06a80e90072 0x3ec23680b88073 0x98c218811d0c7a) (w 0x89c409405d84ba 0x2574637863c81f7 0x8064978346837f 0xa8e1578a2f030d))) (q (q (w 0xf36169856b1aad 0x392c28b8e09117d 0x44c0e5830f021e 0x3e428544318ce6) (w 0x355c151854b1cd2 0xc540a683430566 0xabc29d8d5681f3 0x392c21885170566)) (q (w 0x86421b80ad01f2 0x43c1878bff16d2 0x19cc01c825d0396 0x14142818113000a) (w 0xf3475582ae81f3 0xe412e876505a6 0x22ec16a8c86821f 0xa8c07c810e8547))))) (q (q (q (q (w 0x37345eb40f98a06 0xc3c5b48bff0e62 0x19cc0aa814d1a56 0x2a9c13180f91dca) (w 0x43e339830f062a 0x33046228edf0a15 0xf362828203086e 0x8745a082a11a41)) (q (w 0x145c5aa83cd015a 0x40428280f90496 0xf36087810d17fe 0xca45028ae10fd1) (w 0x10c63f6873b0fa2 0x4345ff83cd04ea 0x43e282810f0202 0x142c6368e0718c9))) (q (q (w 0x1f9c74787e4879b 0x14141e687d10862 0x1bfa218c43717fe 0xf361e687d11b5e) (w 0x2e403e85ef0401 0x138402e811d0566 0x9740948505079a 0x3c9c37b405d84c6)) (q (w 0x4a402e87830f26 0x7c40e684370862 0xc040e281f703ea 0x141408781af05ee) (w 0x43e0e88d3880bb 0x7d676c841518c9 0x25fa17bc39f195d 0x77c5e743cd876e)))) (q (q (q (w 0x2fac0028bf28863 0x2304264452f82fa 0x14ee66e8e0b08d6 0x15a625480c30905) (w 0x227a2b6c0e1002d 0x3a46718cf303a6 0x141be45c78a0a 0x331c042899486fb)) (q (w 0x1cc62478bbe8def 0x10223c1ce3117a1 0xf421f1c40b07c6 0x1e4e4e588c506ae) (w 0x272a415cecf0811 0xe4157482d8a7a 0x202c60e8804906b 0x23165a282649183))) (q (q (w 0x17c24a1c15317e1 0x20d4155499b847a 0x272e2b585f0906b 0x28be0bb82d31069) (w 0xc461f88abd0621 0x3bb204ec09d0249 0x89c74a4a318a52 0x2ae63238b7c94bb)) (q (w 0x27ca5b4c6451869 0x19245dd49f38c8e 0x2e0e3248c2a96fb 0x33a0d6c1cd0359) (w 0x71c5a040cf859a 0x295e2818a569777 0x43a5d6c00b1759 0x370c4c44bbd9b76))))))) (q (q (q (q (q (q (w 0x25066e189409313 0x38d21d1c88d0745 0xd647794bd793e2 0x28963228a2497e3) (w 0x1a5a349c1350d25 0x147c2ac40a7814e 0x1a5e0898f3e8ab3 0x286a485c23b1215)) (q (w 0x14944194a1b8016 0x30ae0f38f2a9067 0x1cc261ac33f1ba9 0x141450547318056) (w 0x96e310825a9417 0x35521f4c64507d1 0x27c0534c5d82a6 0x309e1678c26814f))) (q (q (w 0x26e2071c0e31221 0x192450d49118c8a 0x46e16b811a9373 0x104250dc0d30249) (w 0x147c2994c87843e 0x147238b04998b 0x2c165c68b89070a 0x70641181c1080d)) (q (w 0x20b2411c6731961 0x33242a4482d8752 0x33de03787069963 0x30ea682ca5b0e89) (w 0x2c5431d4d2b829e 0x3aa43068ee2962b 0x54c65b4d398a1e 0x1726a2ce09029a)))) (q (q (q (w 0x351417d86750a06 0x3dbc704814d1376 0x176704814d02a6 0x17217dc40d1531) (w 0x26a202ec1f31682 0x139c7544d458952 0x355623b850f0a1a 0x27526ddcb450ec9)) (q (w 0x352410c4dc38b9e 0x17bc74585ea9a93 0x16de5e285b7135e 0x26be38b82c90f75) (w 0x2f160c1819b1d99 0x344e1998d131691 0x35222d4c5a90ccd 0x66c4de4d498ce6))) (q (q (w 0x37561718cb4937b 0x1e52427c231109d 0xaec40848cf919e 0x16dc5124dfb8f4a) (w 0x388e52d88108b6f 0x26a2715c2bb1599 0x1f7271ac7df1d36 0x391e3ed871b174e)) (q (w 0x1ef2729c4e70fbd 0x228e45187350652 0x397639589871025 0x3ac2600c23b1801) (w 0x39a62f085dd082a 0x167a1e2c3d50789 0x2602735c5971462 0x2252096c087025a))))) (q (q (q (q (w 0x3a643ed498181ee 0x11a44108a229ce3 0x3a2e09486fa9447 0x272a74cc4150f71) (w 0xed407f49cb8476 0x143c2098d9c876b 0x7843494d9d8a16 0x78617882ef008e)) (q (w 0x462755c2b31e09 0x8ec7184119873a 0x3ace3038d169c63 0x26262f5865f1311) (w 0x3b2e2af8a231589 0x2032766c0051199 0x1672769c7a311f2 0xc6c39c4eed9eae))) (q (q (w 0x3c161688c5e9de7 0x1142793c1b90fb1 0x290c3e84f2b8142 0x230646087e89e63) (w 0x14c279bc2270bbd 0xa1c7a74f039e06 0x388c3ee4f3f8ce6 0x143c2748ca49c47)) (q (w 0x359469d4f4f8a16 0x1fc63f887469a77 0xadc58f81b10cf5 0x3146c341b1856a) (w 0xf541ee857e9b0f 0x6640c8853287ab 0x219c1f589849eab 0x235e1ae88d69ebf)))) (q (q (q (w 0x1ed27b5c8ef0685 0x1e8a7b7c7b70a26 0xb47664c239846 0x3b36282821d1686) (w 0x90a7b9c1b91079 0x28924f8c68d13e2 0x28f632285b5147a 0x2edc433819b1add)) (q (w 0x38660d58e189eeb 0x21927bcc3cb0815 0x32fc10d4f7b9222 0x3df620b850e997f) (w 0xb8a7bfc0e51129 0xabc01981a704ba 0x1d02019c02f0562 0x36ea0d3c8090652))) (q (q (w 0xebc2044f8190fe 0x15c62b88f8386fe 0x2fb27c2ca6f07a1 0x6b469f80090b1e) (w 0x10ac5af83d10c92 0xdfe002835706fe 0x101c2f785c307a1 0x355437f442b800a)) (q (w 0x2b22e1c40d05c2 0x10ac2e18b5f9ada 0xb3c537800913fa 0x145c1bf857305aa) (w 0x2d740d482b30a4e 0x20045ae81a90ae2 0x20d453787928353 0x15ba1bfc005145e)))))) (q (q (q (q (q (w 0x27a21bfc37f1f06 0x29bc0bd802d07c6 0x343c3f0456f906a 0x269a2b8c5230a3a) (w 0x11fa3c9c807094e 0x144c2fa880d094e 0x17d673e87931486 0x17d43f28af30fcd)) (q (w 0xbc15483650496 0x15cc0d081ab01ca 0xdfc2b7854b18f6 0x17d60d4800516ba) (w 0x15cc0d081ab005d 0xdfc2b780e50516 0x1bfa017c1a916ba 0xedc7a681ab9796))) (q (q (w 0x43418088fb0b3e 0x2d7428b8f7f0202 0xaa479c80ad0c92 0xbc016802b0adf) (w 0x6a45ae837f0bea 0x6a61598200805f 0x87410d81c510c1 0x6a60d480ad02f6)) (q (w 0xac15483011efd 0x5ec10e8f39119a 0x34da1bfc1a9000a 0x11240d588e116c2) (w 0x180c7bf810d0c0a 0x3d5418a82730bfe 0x1f9c1708d850a26 0x4c37f87e50f82)))) (q (q (q (w 0xdfc4608571015a 0x13cc20341ab96ba 0x361418a866b128a 0x13ce3238f7f021a) (w 0x75c328863b1029 0xedc203840d0bbe 0x4046c28f4d034e 0x18142798f7f021a)) (q (w 0x6a401781ab1486 0xdfc460892d015a 0xac46641ab96ba 0x3d1c154437f800a) (w 0x140d5824b06fe 0x4047a641a98352 0x19242cf830f076e 0x6a653781a88357))) (q (q (w 0xac1f18f850815 0x4347bf437f800a 0x143425384e90e8e 0x1faa279c40d1606) (w 0x13ce20684f3109a 0x355c15982d50b85 0x13cc33a8ce90c8e 0x15ba279c37f005e)) (q (w 0x235412183d10336 0x17c42f581fd07ce 0x2b41bf84f3080e 0xbe0d4802f000a) (w 0x23340158c8b0561 0x14017817b1e72 0x66e4968346805f 0x36c2017c505005d))))) (q (q (q (q (w 0x117c78741a9881a 0x18bc3e5877103d2 0x18c45d389e3068e 0x143c28583db0592) (w 0x13ce094874686ff 0xbc1bf856f89d2 0x1af422e437f8a16 0x36146218979083e)) (q (w 0x1c3c38c872709c6 0x142c1ed837f0e52 0xdfe63085710a1e 0x201439182c912f1) (w 0x2b4630837f100e 0xf6c271842486ff 0x269c287850b06d6 0x1c7c391871918c2))) (q (q (w 0xbc03c83f10e3a 0x31844c340798ba2 0x15bc285407980f2 0x6a41bf8c6100f2) (w 0x1e6017812b005e 0x6041c480e50065 0x3382019c02f00f2 0x1400383470566)) (q (w 0xcc0bd821b043e 0x346416682a88067 0x10a43c340799cea 0x34843088c388353) (w 0x390c282842a8553 0xaa40d6c42f035a 0x34c412e85170352 0xbc41a89bb1a5e)))) (q (q (q (w 0x6aa0d4c033145e 0x1fa418a81ab839a 0x92c41f83431182 0x145c0d680ad0a2e) (w 0xb3c00482b3005e 0x6b60198a2f0352 0x16e418586730855 0x8fc52a81f703fe)) (q (w 0x39415841ff885e 0x1a0436d8ddb02b6 0x2304405826f0a26 0x20142b882230686) (w 0x6ac1a382270ee2 0xd1c18a82270fd2 0x6b40ff85170686 0xacc167800903be))) (q (q (w 0x2b451786210352 0x3cf2017c02f0066 0xbe0178a970a0a 0xbe01782a30065) (w 0x5ec10d898d1069 0x22017c033005e 0x140178bf30546 0x86c0178f1f02f6)) (q (w 0xb3c67f403382f6 0x367a019c0050066 0x11cc1b141a985aa 0x2b0c07f8d430c7a) (w 0x36441583e30546 0x604019843705aa 0x6a4012802d02ee 0x1ee40948842804b)))))))) (q (q (q (q (q (q (w 0x66c1a18347044e 0x22e461c4177815a 0xbc28280e5140e 0x66c15981768337) (w 0x2e120bbc02f0066 0x66e54b80051d7e 0x6040cd802f140d 0x66e0038c0a8303)) (q (w 0x1414204802d140d 0x25744a341a9805e 0x1c0d48b0701d6 0x103454c8b068353) (w 0x293437941ab8352 0x5ac77084a91d52 0x10bc1f8849f1426 0xcc01280ad0a1e))) (q (q (w 0x6a420681ab005e 0x940d58176804b 0x1450840258302 0x5de0028e588067) (w 0x2bfc23283c91a3d 0x60628088bb0926 0x85a0d4cecf1791 0x6b60bd81c5046e)) (q (w 0xf2402f8aa300b1 0x175c440405f932a 0x24fa0ffca350a1a 0x89c42842a9829e) (w 0x10962dc859c86ff 0x66a215c17f1b45 0x145443540d981b2 0x42c08486e488bb)))) (q (q (q (w 0x346c68a8bb68adf 0x2e340148b128b3b 0xf8c1b140299712 0x170e2618a4e8b3f) (w 0x175e2b58a290c81 0x17d64398dd70d9d 0x167e1c28b9d0b3d 0xac55783030561)) (q (w 0x33246588beb000e 0xac7a28ab08ca3 0x1e4e0be8f4317d6 0xac44de827b1ce9) (w 0x258c29a482b99c2 0x20ae109882a909b 0x21860958daf0df5 0x1db245cc1f30431))) (q (q (w 0x230609a813919f6 0x862496c1030e8d 0xbac501893f835e 0xd12365c6cb0f76) (w 0x20d413349459dd2 0x18f40c380a70502 0x1b02053ce0b1376 0x142c28784e30826)) (q (w 0xd1a4a3cf1d1e2e 0xb82162c223058a 0x3c403f495d8592 0x105c1128f7d05c2) (w 0x7e4336407f80de 0x3c62da868d13e2 0x269430681190685 0xf7441d496389ea))))) (q (q (q (q (w 0x26561098bdc9077 0x7445f6898f0c75 0x1924507498f8ce6 0x24467538910937b) (w 0x11d24f4c2d50559 0x36ec15644758c2a 0x284627088fe93e3 0x284e792855f0749)) (q (w 0x2dda514c27b1105 0x15c4664a9781aa 0x15c63d4af38816 0x36a2583c3930cf2) (w 0x27d46d34b138abe 0x12bc13c887693eb 0x18c431681e9073a 0x5f45734b5d8686))) (q (q (w 0x5ec0be825a96c3 0x86c6508408970b 0x1a36488868c974f 0x166c0fe85e7118d) (w 0x27b44f5896b0cde 0x179e5d385f083fb 0x862463c17f1071 0x12b447f49118bca)) (q (w 0x18941a144ad8592 0x944221860292d7 0x1b7436f86770d76 0x65c2ea85b30bc6) (w 0xe6c022801d03da 0xf6464f82110416 0x1372022c5130b0a 0x2b32128c4eb0206)))) (q (q (q (w 0x246a221c31d1466 0x2cfc4ea44dd866a 0x342c4e24435886a 0x2fa462c4435886a) (w 0x42409e45b3893e 0x25cc26c46dd8216 0x138c272888a9237 0x139420785089467)) (q (w 0x2e0410282ee8a13 0x47c46d4b3f84aa 0x2f260e28942974f 0x2f2e39380c30f49) (w 0x3fc1d580270075 0x11f400b4027892a 0x11f62958e5a8757 0x125a24ac503092d))) (q (q (w 0x29dc1d14bdd9812 0x38fc2a14a778bde 0x30262818a8097db 0x2512605cdcf00f5) (w 0x23dc59c4945862a 0xedc4f64b398c92 0xd947aa8d110b0a 0x2ce44068c510a26)) (q (w 0x9cc6a386e5007e 0x145c1a383450566 0x87c0ad817b100e 0x1fec10c821d113e) (w 0x2ce64a2820305ca 0x1e9c10e815b053d 0x2514184824b1672 0x31ee7a3821c9887)))))) (q (q (q (q (q (w 0x1924185824b053d 0x2ce43d38945119a 0x2d0c016800502b6 0x310c59c85051816) (w 0x49405e8945843a 0x225259cc1110ce6 0x44459c831316da 0x33ba59cc0070016)) (q (w 0x243c595830f121a 0x310e2068dd29817 0x87401687470812 0x322e03d810d0a0a) (w 0x31ec3724c0b9816 0x14369817698f7 0x10242f48c549943 0x2f46414c558a82))) (q (q (w 0x33bc033832d128a 0x16440881fb0106 0x87c2068401126e 0x243c28a821918aa) (w 0x2ce463d8c8b1942 0x191c40a8649101a 0x25c202ccc0b0ce6 0x111402c8407076e)) (q (w 0x328462a83850fd6 0x145463d82191916 0x19cc3238649102a 0x1664878b391816) (w 0x33b2041c1c91a91 0x14520fdc239046a 0xcb651588670b72 0x78249bca1f07f5)))) (q (q (q (w 0x7860ca8255056a 0x296a4a2c2371a05 0x1bc6b54a1f893e 0x33dc3ed4b399d76) (w 0x1a44061871a9817 0x2ba43204c7b886e 0x249e493862e95d3 0x12dc15f89090a15)) (q (w 0x156c0f3883c9213 0xe8435e86d9028a 0x1dd479b85e107c2 0x156e11387fb0f9a) (w 0x1d9468a85270a85 0x5f40e4821c9907 0x328642187b89917 0x3fc0cf812b0075))) (q (q (w 0xa8404f8099000e 0x3742618bdc813f 0x19cc16a888915b2 0x27c04c83b4833f) (w 0xb54750864104ce 0x27e281849a8133 0xb4c1678bf3001d 0x37c00582af15ce)) (q (w 0x3d1401689608543 0x39c00385030cea 0xd846918d1a876b 0x26841764889889e) (w 0x25860168f4a85db 0x44c56cc3b516f1 0x3840924ae78222 0x2b66573850315b2))))) (q (q (q (q (w 0x1d425eec0e113dd 0x21545ba4cb192be 0x22c2664cad915ce 0x1e6267bcad91406) (w 0xaa437c89671b5e 0xca427387330252 0x191c28188930f52 0x14541da8b431162)) (q (w 0xc545e98cc90c92 0x2c573885519ee 0x92c14f8ad9039e 0x56c67b83150612) (w 0x73c44980bd043a 0xed62818ae715b2 0x13ac18f857d05e5 0x74c5a1431f8206))) (q (q (w 0x42c09244eb800a 0x24e446f8b788afb 0x49405e829c91bf 0x140c1a3821f198e) (w 0x2c5a3a5c74b02b6 0xed43ca8dfd165a 0x10542f0496790aa 0x259c15c872715cf)) (q (w 0x140c09280d7068e 0x152c3a582b90e36 0x259e281812501ae 0x2f406b88850e2d) (w 0x1c5c596870c910b 0x3bcc6088692962f 0x30344304693946e 0x178428f86930f5a)))) (q (q (q (w 0x9240ef83451942 0x80c58b812b1c36 0x125a349c21f076a 0x3d3c18a849f1112) (w 0x1a4c5dd8b37068a 0x4040298cc7043e 0x56c44281250afa 0xae415a82b706ca)) (q (w 0x2d3c2a18ac90566 0xfc281874b0a82 0xed4005828f04d2 0x87c02989668d27) (w 0x56c10d821d1712 0x1a4c12a855f053e 0xae41ef87110e2e 0x35c07080bd1dae))) (q (q (w 0x1d52349c3b501d2 0x3b5c349874b11da 0x1a4e1da80e1017a 0x1d2e44f81d319f1) (w 0x19b433585bf191d 0x12c3cc488582ae 0x19460be86509113 0x259e3eb8bb90fb1)) (w 0x259c0d785a10095 0x2c5e2d081af0b1a 0x127c5ddcc491369 0x647c6731352))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,136127736052550021139351646821938815442958),(11,14362787926),(18,136903090692231),(19,36890458415883496521294012752573137040),(20,69823878815974173573562542),(23,963884132261617799),(24,1139543212648267957),(25,1053944579668435079),(28,1121499123834839191),(34,168798166894700920821188868643951332343842),(37,59380809195562),(44,9150517408498885935224),(45,9150666050929243381894),(46,9187564020133751349421),(47,8191291231262745960587),(48,18777556488058128429460754557214982154),(51,40047496580520834706544935627272618123),(52,2170472873465177121375744549994513),(60,37886791143605540932545076570524688534),(61,1116995522328051832),(62,117112015798416),(63,43433863618577),(65,76171182131347190803980461),(72,117570471157442691406618630),(75,134700644655253),(76,5132066189152294008878099034480790),(78,9224371939338695688339),(79,118761685827734),(83,41377109964375070710318123545596854406),(86,1425454),(89,75566497648920365718945964),(93,138548129538064),(103,100617461899411),(104,9150666051479267893455),(108,837770147750158471),(109,101167351947411),(113,69521425950597086451187859),(120,626473226634517443823051063440),(124,76171514118675878886400139),(125,1135039055814598703),(135,1062978719843836079),(140,136128234695661932878741025752085136908314),(141,626472924403030996824612020377),(150,62871485216827957417484428),(152,80273610948643),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,124804368777350),(162,14905419600110310195234),(163,92918531571846),(164,95117554827398),(165,99515601338502),(172,194620672491619),(181,14362820694),(182,10847144907794660253719),(183,10847144912192706764806),(187,1035930730847658123),(192,5050926654774266365506549070626955),(193,819750800968704134),(194,58829375660058),(195,1035923583082487942),(196,1035927981128999046),(197,1035927981531652230),(201,1121523315976560841),(205,837770147750133895),(207,9261387039519393898649),(211,1135033560404377661),(212,569517707998417786829486104726),(213,118211393020039),(214,8892172917275381571719),(216,960671695807917995167299452962),(222,481939041164943371),(223,136903359135890),(224,8744783633713387397322),(225,10994736881380184383498),(235,544997684231667760),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(240,262473513687866016570915823662),(242,9039909001651203514542),(245,819741454247182390),(250,8855401038960740999249),(253,1026919682966675601),(254,8670902070828909019303),(255,68727060791355),(256,131951059468335),(260,3288653839),(266,4169414556908939132957),(281,2271877479334687806636249575604240),(290,131953275027600),(291,136903694680169),(296,68724443275293),(297,58829711204378),(301,1035949972367917177),(303,968375087236817043),(306,100067639189650),(307,102266662445202),(308,102266796662930),(310,1117010365869129841),(312,13724936103170975367250),(314,6174728218),(315,8634004068080705519642),(324,1080966727188471920),(325,132505044328583),(336,9187505470039456530579),(337,136904567341239),(340,131953543487632),(350,13282196227155414196269),(351,544999332492271641),(354,3154452505),(367,136351858475160),(368,3758481425),(372,14832705692),(374,36573695806531873154482182),(379,297137347494756763937762803746),(381,1777873),(392,76473745654666871608828108),(399,68726657867805),(405,2515266397298923014271456770277404),(406,616566985868110803944730919085),(413,851282596235452572),(416,62126433959983),(426,14794739153262386675778),(429,138555176919241),(440,75264192600716640590872729),(441,47834259185689),(442,247614002861602096447494873094),(443,98531217830747915955060808),(444,14352026303791855362054),(446,8486502190685306970251),(447,66528037437487),(448,9187519002281500024982),(454,15052993573043837698114),(465,9335178530960275210428),(466,8560329705974331482318),(467,68727261855773),(469,963870381386031127),(473,8633778851816526987292),(474,14429937839),(479,247614305056168015007240699910),(482,262473514573408822846990909450),(486,914299451417124962),(490,58830449418317),(495,136351656902713),(497,122059683897542),(500,9335137998015013953709),(502,8670811983991410974858),(513,76473745654659174557671600),(520,11812552750),(524,62129386938385),(530,9224457533571145769130),(532,1026937277300465809),(533,9150666051479267565703),(536,837768498012176429),(537,1085494517279621265),(538,2787921221068797820072601568814898310083371179),(539,14966702233),(542,247614305056154502556540813318),(545,1121515062860415035),(547,1085464275340427320),(554,123616354679162591376637986),(555,5132068672590003842837173687787665),(558,1053969871657164975),(570,75263749811297729922900116),(574,134702188298408),(579,1026940026482221263),(580,118210050842758),(582,9187564043219535364155),(586,118761685926038),(588,1139547611097399374),(593,122408203798455938494070850),(597,481941790816600143),(598,9335178522158275682329),(604,2434136767347830231678982132613144),(608,1026940026482163865),(610,616566986015761329823170355353),(611,999913480378302603),(613,136354006220952),(614,819754099772031030),(622,9335178522162705440877),(629,1058472368484507787),(630,1117010365533315094),(631,15052993575241854238749),(633,136349173612572),(635,7584022601),(636,1139533315029967005),(638,16913244316),(639,136905573990569),(644,5906227277),(650,1917155),(651,1884387),(652,76473782579670868758519963),(663,571996610354788220889556443309),(669,75264524642103368145567896),(674,1777789),(682,544992186337779753),(684,277330306866150144393750085666),(685,337580048697650298455405906063481494691880),(686,13282196226605859799080),(692,47833453879321),(694,100065692770390),(695,1116979029653635192),(696,1753189),(697,1117020816129196200),(698,1117024664621220008),(700,921134383738691839723125243986),(702,122056328003723),(718,75264524642111064458494120),(719,69823657405504043890573414),(724,1139548161054572717),(726,113811735658643),(727,20771540470983943131799324541116284994),(728,307042076882487431396084695084),(729,8560108997702591389783),(731,626473226634517448222305796276),(733,58830784905258),(737,136903627784345),(738,1121515066954801321),(739,1058459724167897239),(740,1135039063399415980),(741,19940691821695221934719340174572306466),(742,1135037413930541228),(743,1135039063399170220),(747,1121528812863619241),(753,307042983687456028022492430370),(755,72845971923012668978757807),(762,76171181730478439482744879),(764,8389091357),(774,8389263389),(775,13724936103172250435636),(779,3959767069),(780,138555110105300),(781,9224489064268377325748),(782,136355885252788),(783,138554908508340),(788,1135035759427666013),(807,132502896582791),(808,75868618540463616762962091),(817,927825094242844729),(818,468430992672743497),(823,1139539913509257386),(827,14351864145614343323654),(828,8486502190685307355270),(829,14315123789751604543522),(830,14942159955973048975366),(831,2028461339989100619057313886584838),(832,15089887040847405711394),(833,824241198402494478),(834,463919145969901590),(836,3350799),(837,3186967),(838,9335137998015148032176),(839,3350807),(840,14965981262),(841,8523413693778843852855),(842,14794739135668052885538),(843,9224398960386234507403),(844,3187043),(845,75564800543960885636751533),(846,10884029392041627942946),(847,1548344),(848,3350823),(849,2150183023526277184971203076702218),(850,127008090284167),(852,3350827),(853,9335174029561080512725),(854,1139547609419415733),(855,614054529363309102598229131288),(856,3350841),(857,6789090952341407989849),(858,80273610948675),(859,1121530462130856089),(860,3187015),(861,14647165200672710262850),(862,14942313105852063088706),(863,80273610948709),(864,15052993570294320398402),(865,1035908187906162790),(866,12064621030353373036610),(867,15089945614031377539106),(868,5132068675008003069529822743593160),(869,9150639005135377096731),(870,9187564032779745624237),(871,1080944184179867760),(872,702641815480746012),(873,9150621010532305682566),(875,4381495706021261461097490666356870),(878,94018781536390),(882,1116972981198831736),(886,130307833077937),(887,549710062648836114465542234251),(888,623996742093032377856596476104),(891,8191286710067577102475),(904,684627416971264024),(919,68723436568605),(920,126458401448087),(933,72846303991416048709918859),(934,1040453574143377615),(936,819735405792378934),(938,837749804301860922),(940,75564763609923290080337934),(942,927821796849270862),(944,963869287847886934),(946,1026919683100868776),(947,12027736551604970176584),(949,3959881757),(951,1121528812863414441),(953,623994324020014200917109104779),(955,69521425950597084236365958),(957,1135006073687965820),(958,16443531346),(959,136903627759817),(961,8412539555311223431340),(963,13960339654),(964,13960339527),(965,136353804386333),(966,9335178537559492624589),(967,1121523315305160857),(968,136353804386396),(969,69823805010982930402959535),(973,563016480049291293),(983,963872582959571002),(1016,136347495137296),(1024,16980361403),(1035,13429788191944845393964),(1036,1777756),(1037,62127709175878),(1038,14899429399),(1039,824256598410469415),(1040,125359158403281),(1041,8670974130622171545768),(1042,1117019161626460249),(1043,1117024659184681049),(1044,999912930488696977),(1045,564555972801316400685026263178),(1046,131957033328807),(1047,8486326530506415587462),(1048,100615380738099),(1049,9335137993614417158313),(1050,1121499123901980838),(1051,8412715216040072175814),(1052,129205167055014),(1053,2515288693821595278891962281033762),(1054,463901001410535466),(1055,7583760431),(1056,131951865233501),(1057,1080949679992578107),(1058,7584022545),(1059,481917598943272974),(1060,8120885328),(1061,1117010367814959162),(1062,9187577528178417647654),(1063,544997683292143633),(1064,66528037437488),(1065,7637848342013284106256),(1066,14429905050),(1067,66524144877606),(1068,9261351006325603614859),(1069,68723436617776),(1070,109962371203209),(1071,118211393167510),(1072,837753649505099834),(1073,1139548161054187691),(1074,1139543212648366288),(1075,1121528814205984944),(1076,1040456872678252694),(1077,1044962122311065775),(1078,1121523864993988761),(1079,9335178533710799323338),(1080,963850593868234838),(1081,1134987379708313724),(1082,837755852756664378),(1083,2028448957264014187371642338213922),(1084,9187564043225576104141),(1085,1040432131049119914),(1086,129204361732241),(1087,139105000005852),(1088,68726725247035),(1089,1040432131183337622),(1090,76473782548150619974631605),(1091,1117010367546597430),(1092,7600878272881325686826),(1093,14315123807345938333762),(1094,139105000005820),(1095,1004406083547447435),(1096,824241204979908742),(1097,122058341269643),(1098,13892796566),(1099,32989308706842),(1100,9298280537558256320614),(1101,9187528005075795230806),(1102,1085494517078286505),(1103,127005875364010),(1104,68727597793372),(1105,138550948626493),(1106,8389001245),(1107,1035930179346415677),(1108,102816082608267),(1109,1135035759427665981),(1110,671779),(1111,131951059501103),(1112,102816149790859),(1113,8191327264458348347539),(1114,999917329071677587),(1115,9335169526511208628397),(1116,103915661418669),(1117,16711983288),(1118,102816686727315),(1119,1135039057962139695),(1120,15704121379),(1121,8855437073808765796496),(1122,9335178522162370076818),(1123,1058472918575865991),(1124,131955691233424),(1125,8634076139426424602762),(1126,1053964372488536202),(1127,1116994974383554617),(1128,68727597662268),(1129,102265051635847),(1130,833263249520951440),(1131,75264524660125465786835149),(1132,1135037413930401964),(1133,1126002723596443802),(1134,1135044010866049236),(1135,69823399115038421580660870),(1136,2170465435547780508135207559380998),(1137,1117021357562339383),(1138,824250001340702771),(1139,999913480378310791),(1140,68727597580338),(1141,1053944579131490442),(1142,32439351566358),(1143,136349642858551),(1144,262473514573408822846990909467),(1145,1085492868750647503),(1146,463924642386993199),(1147,1126029114626760843),(1148,8120623152),(1149,1139543212648317098),(1150,8892389113699277168815),(1151,9335178522158275690552),(1152,58829241442318),(1153,53881573171255),(1154,136355885293748),(1155,1139548159443697781),(1156,9335178504566089375769),(1157,132506654728361),(1158,12685009069),(1159,11745444009),(1160,1085497817961980074),(1161,1053944579131490459),(1162,1085482423054205080),(1163,1085489569880154247),(1164,75566497644411818020651146),(1165,2028468766722863386124562865471494),(1166,103916131229862),(1167,130299309342794),(1168,1040449725517127863),(1169,132506722107448),(1170,131955220422673),(1171,76171477148590247542112312),(1172,2048207),(1173,8120508433),(1174,1116978477548396571),(1175,131951059410991),(1176,563012083009683516),(1177,113810661916807),(1178,69521425950599287017750662),(1179,2028456387322396745344969280208910),(1180,127008023109834),(1181,8191322734466214019207),(1182,68916963067816319242567830),(1183,11812593707),(1184,9150670557827942711496),(1185,1139513522277163178),(1186,1085496714558021798),(1187,1837523628850692121),(1188,8389558331),(1189,136351858401432),(1190,56630755123279),(1191,563016479713722393),(1192,136903694032953),(1193,14832787611),(1194,9187577558973267247304),(1195,75264487681039784630943883),(1196,129204361674891),(1197,76472970810329540158881946),(1198,66523607801873),(1199,968374534997622918),(1200,968365739173101703),(1201,309515235402075895101768572954),(1202,9335137998015148269772),(1203,8634112167667311427626),(1204,119310837670039),(1205,66528306077756),(1206,623997044287575754777094971572),(1207,68727597629496),(1208,8389279818),(1209,247613398214211335395356065798),(1210,127007620407462),(1211,8389066781),(1212,66528037503032),(1213,9335174032310597722319),(1214,122607760990262),(1215,563012083009732682),(1216,119310904410265),(1217,1121515067826962569),(1218,1121528813870252208),(1219,1085481867526471705),(1220,9261351021170822717648),(1221,69823878608786598065922194),(1222,1515697),(1223,75264303285683031262011567),(1224,1040449725517127830),(1225,8389214234),(1226,623994626214584597785366323367),(1227,5906292758),(1228,9335178530411660304589),(1229,1085495067505189009),(1230,62129655578703),(1231,1085494518957400233),(1232,8120819785),(1233,1035925232752582790),(1234,8389328925),(1235,5906292806),(1236,1024088),(1237,837770698042949779),(1238,6174728266),(1239,1116994972370288697),(1240,999917878962176135),(1241,626472622171585122908306514120),(1242,69521425955105635693084872),(1243,139103590670492),(1244,1058448728984338571),(1245,8486331036855090659496),(1246,8670816494189987397802),(1247,1121523315976634537),(1248,1040455771220271273),(1249,1121523315976364201),(1250,8560329705974331457736),(1251,1040455772629491847),(1252,1121530463808970968),(1253,1121528812326477993),(1254,9187523502576551821372),(1255,8597223194669492920470),(1256,55617339480852336189235242),(1257,1548336),(1258,9224435015574619799756),(1259,5839126553),(1260,9298244509318241714380),(1261,508963388580814922),(1262,122060355002569),(1263,1040450275608510671),(1264,1121528814205984976),(1265,8120664089),(1266,109406776320014),(1267,3691380761),(1268,1121496924475826326),(1269,13960339658),(1270,13893189830),(1271,14429667478),(1272,5132068668660404421585347592650902),(1273,139100771729565),(1274,123617277286604794686144546),(1275,68726724976669),(1276,16617114724944771795730637837180223498),(1277,123616539322239865447612450),(1278,1450040),(1279,132506990542904),(1280,626473226929705890196754301137),(1281,1450044),(1282,1121528813869301820),(1283,102266863665287),(1284,463914747386011655),(1285,129206576603275),(1286,1121523865060548665),(1287,9224218816401273946282),(1288,9335178467730571067448),(1289,75264524642109967228846253),(1290,69521425946094587946270859),(1291,1004405533187612826),(1292,118761685926086),(1293,122056126701703),(1294,2028456387322359833842423351623686),(1295,14563549263),(1296,16442474578),(1297,8892375604000712237256),(1298,9335137998015013961932),(1299,563012083009781840),(1300,8523229028602338467990),(1301,75264524642109967228846280),(1302,999917878961684563),(1303,1121499123834757255),(1304,130304208887976),(1305,1747451637242855490),(1306,8389091376),(1307,32439284351002),(1308,1121528813870399686),(1309,58830046773327),(1310,9335137998015014084814),(1311,901257829432717505183217172523),(1312,9187582063123053093072),(1313,7785340978),(1314,98531217821736868208263240),(1315,76171514199765411257778348),(1316,2048215),(1317,62128581705807),(1318,68723436544017),(1319,118761685926041),(1320,9187564043226314367183),(1321,1139536064882999453),(1322,1085497266461343889),(1323,122603130503197),(1324,1139544862318485724),(1325,7584022607),(1326,8855491099951259574315),(1327,626473226929692370600772370637),(1328,999917878961135687),(1329,122105197364106410166902818),(1330,999917878962192582),(1331,1121523315976626377),(1332,1085494518957547718),(1333,1085494518957662409),(1334,15234662450),(1335,15772401851),(1336,76473782561672416254722225),(1337,62125561430054),(1338,132506990485703),(1339,9335178533710866120880),(1340,76473745654670720771915854),(1341,396364601266618375),(1342,51132592922694),(1343,1012659133566734209357168435218),(1344,16980467934),(1345,168800160858396484364908356664655144878146),(1346,58830449516621),(1347,13318999609771288756258),(1348,3959816237),(1349,127008761258150),(1350,76473192009122789901680778),(1351,8634121188617576128718),(1352,8523395679932774531207),(1353,9187564044324550647983),(1354,9224214310052061986962),(1355,1040432681274695833),(1356,1777744),(1357,463919145969926223),(1358,122060220801225),(1359,1040433780853498025),(1360,16443400242),(1361,999913480378474635),(1362,13282196222757367775281),(1363,1515580),(1364,1712220),(1365,999917878962151559),(1366,8560329705972183711912),(1367,837770147146154130),(1368,127006076756103),(1369,136905572950073),(1370,8120885277),(1371,1515568),(1372,139100771664029),(1373,1085492868750647441),(1374,1121521666105204940),(1375,837770698043064486),(1376,8560329705974532849870),(1377,1121521666105114777),(1378,76171514199764864455123160),(1379,1135044011470029001),(1380,1044962122311327951),(1381,1121523865061089449),(1382,8389091384),(1383,5503410205),(1384,1139547610493149365),(1385,901257829432726517331750387754),(1386,1139539913106481325),(1387,1139547609687875765),(1388,118210050777226),(1389,103916131229846),(1390,950361788238839958),(1391,8523413637699253952583),(1392,7584055375),(1393,102814740168732),(1394,75566534713553545852207242),(1395,62129386938416),(1396,9187451427388851273766),(1397,1139539913106366621),(1398,1121515068766740661),(1399,1004405533523222685),(1400,138554908508349),(1401,1053964372488536235),(1402,1024080),(1403,127008023118031),(1404,1121523315305275561),(1405,1085494517749383337),(1406,9335174030110903435433),(1407,75264524628593670587252920),(1408,9187564044322335940742),(1409,1712216),(1410,4685801187413950132322926469759150),(1411,579425459811504062690443485318),(1412,1121515068766748853),(1413,851283146124795958),(1414,15704358979),(1415,1116992773280178230),(1416,1058448728716075162),(1417,76171514199766513923522731),(1418,75264635363109005356892328),(1419,9261333004571544739947),(1420,1116992771535577142),(1421,8389599285),(1422,8389361717),(1423,14315123789751940145186),(1424,13429788193594314203180),(1425,720925),(1426,3959857177),(1427,14905419600110645796898),(1428,1058467972115964049),(1429,1126002723327918234),(1430,3959816221),(1431,9224430507025914781835),(1432,68727597711442),(1433,12416065583),(1434,5503164442),(1435,132502896590993),(1436,69520835506133846053937167),(1437,481917598875918350),(1438,129205167055017),(1439,2213875032013178019887),(1440,132502896615594),(1441,1035927981598785670),(1442,1139548159443640499),(1443,109413152407687),(1444,1139540462862303419),(1445,1139540463869198524),(1446,132502896558225),(1447,1044962122311000233),(1448,8892389111500186714283),(1449,842273196279382070),(1450,8670987650768647307402),(1451,1040428282691272873),(1452,1126003273486385299),(1453,1139543210836074669),(1454,20106683054458123760519791090359140386),(1455,100617126207534),(1456,8523238035801190350995),(1457,1121523865061097589),(1458,134702389682322),(1459,9150670557827942441133),(1460,1139544862318485692),(1461,75564763632450092297044119),(1462,98416425255046),(1463,70730646787499311108415622),(1464,65289853396423623583121544),(1465,136123914136696357036982884273683326713862),(1466,9224214310052397531275),(1467,1040432681274695830),(1468,96217066455174),(1469,125358755668103),(1470,129205234262155),(1471,8523413684433464967302),(1472,32439351566374),(1473,1058470170803527855),(1474,999899734335611001),(1475,118207634554904),(1476,1040455773166624934),(1477,75264635363109004216041653),(1478,69823804979453883109982342),(1479,69520097640890996886749318),(1480,2089335797133173826439968242941962),(1481,9335178535358522949788),(1482,63777513365559),(1483,9335137998015349202993),(1484,62126098341913),(1485,8855437076007789084816),(1486,125908511481958),(1487,30239120105494),(1488,72544146395566073649102998),(1489,9187577545776375971992),(1490,76171182131347188388020378),(1491,1126022514939994293),(1492,138554572144728),(1493,100615448510550),(1494,76473192009125538680750227),(1495,963870386017198219),(1496,999899732926087254),(1497,101167352037514),(1498,9298244509317570617545),(1499,1121528813870399654),(1500,59380809392170),(1501,69521425955105635827302600),(1502,1058470169796796589),(1503,1035947225669755014),(1504,69521130482871455388450832),(1505,1121528814205796553),(1506,623994626214580098034163835014),(1507,508963388580814862),(1508,1139513522277179565),(1509,8855256894083166822423),(1510,68723436568618),(1511,837768498281513018),(1512,8412526042313250930856),(1513,56826413423925238221193362),(1514,842269349062525062),(1515,626470506330030858474769252497),(1516,102816149790893),(1517,9335169523759611076788),(1518,14429667475),(1519,122058341294227),(1520,1080961228892078233),(1521,846779546430783635),(1522,132502896615590),(1523,118211594363033),(1524,9187523502580377649304),(1525,8523413693231168536710),(1526,8560329705972183736494),(1527,69823804402924402805981206),(1528,8486502194534135013582),(1529,837765749569536138),(1530,9335169526511208620205),(1531,1139539913509036205),(1532,1126002722925289626),(1533,76473708761182573218447534),(1534,100065826226204),(1535,16912711773),(1536,8892357563211104788655),(1537,16912687197),(1538,1116978479696125980),(1539,1085468127255675049),(1540,16980467927),(1541,8855364976076176875535),(1542,102265051127866),(1543,1139543212648366256),(1544,58829241442374),(1545,64986515114354248252702858),(1546,8670987641421523443850),(1547,7932942225992777425031),(1548,14429667463),(1549,824258249557745814),(1550,58830785011762),(1551,16711983320),(1552,56826413423925238221193367),(1553,1053968768856514614),(1554,999901933358858395),(1555,76473745650164369345388712),(1556,9335178504020361101482),(1557,110016271317445334075301931),(1558,1040457423172321486),(1559,127008962691278),(1560,76473782561672416254722220),(1561,127005405601927),(1562,1393932703142758196232656484804509070822596642),(1563,9224457533572756398253),(1564,9187577558973266985127),(1565,76171514195260712118812839),(1566,1067480117562171565),(1567,12416573609),(1568,544997684567400496),(1569,1712157),(1570,58830046748698),(1571,1121528812594897041),(1572,69521425955103986492752072),(1573,486447590205251631),(1574,1121523315976298665),(1575,9335151509361906786461),(1576,58830784872486),(1577,1130522268155568263),(1578,614088083290559595431540957352),(1579,828762946549137542),(1580,136349643120727),(1581,117657945710681),(1582,9187564043223495475373),(1583,837770698043023529),(1584,136353804386393),(1585,1135035757279961163),(1586,963883580156223566),(1587,9187564043223428407462),(1588,43433863757841),(1589,70428415494743934782554318),(1590,1053925882802675799),(1591,16443400338),(1592,129204428857483),(1593,15637799081),(1594,76473450479738993235148974),(1595,576949579732933302139034615942),(1596,1080994218401956011),(1597,8228175694060444901399),(1598,623997044324487282064853745838),(1599,62129655382033),(1600,9187478466036227449016),(1601,8523206508404574322854),(1602,1044952773643403353),(1603,11408908334),(1604,113260167569496),(1605,1058472918307430573),(1606,1080977172481056822),(1607,75868581651482369049821309),(1608,119311374590104),(1609,1121528814205788361),(1610,132506923163821),(1611,128656753606794),(1612,463918595676954641),(1613,15905824884),(1614,8191300226913437425753),(1615,58830852251686),(1616,1080966175620202557),(1617,1135020365459718225),(1618,927827294809628700),(1619,130305752514731),(1620,3837386685927263756335),(1621,8412544060559849750675),(1622,114912791191690),(1623,297137347494716231541116469282),(1624,968354193495605302),(1625,137454725931214),(1626,8412544060560386654376),(1627,69520097645399546329940136),(1628,16175112368),(1629,69823362217046124644319377),(1630,9298194954321929101383),(1631,74962293209725405503029423),(1632,8634112172071934607410),(1633,8634112172072002207878),(1634,56631627628582),(1637,74962256293718160435437736),(1638,100616790794378),(1639,1080925487246991384),(1640,1040450275608486038),(1641,1116992773615460380),(1642,76473450479738993033724076),(1643,9335178537559492362413),(1644,1135011022027235484),(1645,1116993322700849286),(1646,1121530463808970936),(1647,2089335803783557237004478867128326),(1648,828762948495360138),(1649,100617059229834),(1650,9335178533709792256157),(1651,56221839838157080735432850),(1652,1121523862846480534),(1653,117658213916758),(1654,1026919682832433320),(1655,1116991675178483832),(1656,136905573990448),(1657,8671005664617938149515),(1658,932346290217803914),(1661,58830449401898),(1662,8486470663288824971398),(1664,9150688564528863936662),(1666,1080949678382112796),(1667,626468388938715869480406302854),(1668,16175112241),(1670,8121000024),(1673,9335056924972766609581),(1674,124806650757288),(1675,563013732679901244),(1676,8412557571359201657000),(1677,1026919682631073959),(1678,138554908500148),(1682,544997684500291654),(1683,1080966725309087856),(1684,124806852108458),(1685,76171514195260712118722727),(1686,6863013036624933109894),(1688,68915671629080378624761991),(1689,124806852108455),(1690,8892267487367984668808),(1691,1139544861982556347),(1692,1135024764311765072),(1693,68915671624572380950765718),(1694,1126002723126591549),(1696,9224218816401475289258),(1697,136903225057464),(1698,8389320729),(1701,32438747373585),(1702,7583932464),(1703,1040432681274720431),(1704,69823878640316744065187990),(1705,7583948829),(1706,138548666359888),(1707,1135044010865787060),(1708,1040449723772100783),(1709,1121521114201645228),(1710,1139513522210095258),(1711,100615448510488),(1712,810742502202212376),(1713,1053941280395296874),(1714,824254950418882710),(1715,1026919682631098536),(1716,927840490828922958),(1717,8486430115490425069607),(1719,75264524642109965081100456),(1720,8486466146487138639930),(1721,684626314170916880),(1722,8633913996085943459883),(1723,9187582063123052830896),(1724,702641815480746077),(1725,8633913992795529773191),(1726,1035926881885814886),(1727,463903200970727471),(1728,130305751867434),(1729,9150620988537844391975),(1730,7583793199),(1731,391845606865551379),(1732,138555109081181),(1733,563012083009585199),(1734,9187406391946964574286),(1735,1810512),(1736,9298122867041077223446),(1737,14942425704639981224002),(1738,1080949679992561712),(1739,963856642323038294),(1740,102265051021370),(1741,68727060914193),(1742,15053106169081903046722),(1744,66524144853009),(1745,9150666051479267565734),(1746,16949685320931284596141119062757670946),(1747,8120664119),(1749,563012083009732650),(1750,56630687948822),(1753,8389533713),(1754,66528037232687),(1755,16912711768),(1756,9335137998015349260457),(1757,76473782489603823409397928),(1758,2292159898610926742703633380810786),(1759,13724936103170975105074),(1760,8389599319),(1761,623997346519053198424234623148),(1762,131955220938844),(1763,76171550850030591093735578),(1764,4026982425),(1765,8892398123648451748006),(1766,132506990280796),(1767,127005338452103),(1768,14942159969718018203654),(1769,655389),(1770,74961813355662319786721432),(1771,68727060521007),(1772,1126029113486319786),(1774,5050899416769298836588735709700300),(1775,481918149437308975),(1776,8892294512816187121750),(1777,102264849694778),(1778,927843783054655517),(1779,20605468086292753856943703840346406946),(1780,129204428857517),(1781,127005875372207),(1782,16711131195),(1783,463918595676708878),(1784,1139548160517415093),(1785,68727597662237),(1786,14361845782),(1787,132499272040473),(1788,11812519982),(1789,1117024661197946937),(1790,8855364996969045753910),(1791,7301964596777753263759890567290920),(1792,75264524642109967430238414),(1793,3691323409),(1794,1135020366264647741),(1795,58830046814287),(1796,1121528813870096557),(1797,1121528813870317752),(1798,8120926295),(1799,47834058006550),(1800,1116971878398484496),(1801,1116992772810154000),(1802,9298276019117369720919),(1803,9187527987483609186358),(1804,128102769434758),(1805,131955220938833),(1806,1035907085978181711),(1807,1117024655157944337),(1808,1121523314097250473),(1809,1117024662808625240),(1810,9187577548526832779416),(1811,1121528812326428817),(1812,1121528812259319953),(1813,68727597391927),(1814,102816082665617),(1815,138548666368024),(1816,132503433502889),(1817,100617059377297),(1818,1135043459364880462),(1819,1139547609419391129),(1820,630810),(1821,9335178533709792370861),(1822,463901001410535438),(1824,76473708738657975461699763),(1826,14564253783),(1827,9150666037730405367855),(1828,3948067150369521066031),(1829,8670987650767372263578),(1830,131955220938840),(1831,131951865233488),(1832,9335137991417541386413),(1833,138552290287694),(1834,1116992772810178607),(1835,309515236398254127625273671714),(1838,76170001165871622382288984),(1839,76472970810342185415057565),(1840,127008761127081),(1841,5838708762),(1842,815235655328219274),(1843,463924643528040486),(1844,76171182126832588677775408),(1845,9224430507025579278504),(1846,1117005969499996217),(1847,9150404814659709632569),(1848,8855473096552094556231),(1849,463901001343385614),(1850,1026919682966642856),(1851,134696013357111),(1852,9298280511173198815356),(1853,1080962878159519856),(1854,6577381426),(1855,53881908715575),(1856,124800408707127),(1857,9187451427387777441847),(1858,594245071879327059109264850984),(1859,138554169442397),(1860,9335174030110903369933),(1861,102265117949968),(1862,481942341645951023),(1863,58830784946218),(1864,1085494517279613073),(1865,9150639005135377129515),(1866,8855491099955487432747),(1867,626473226929705878099173245080),(1868,1080966170586767418),(1869,1117005967486820430),(1870,1116994972370542650),(1871,1135043459364880528),(1872,1139547609419407541),(1873,8228058599376661692494),(1874,1135043455740772441),(1876,1135024764043100249),(1877,118209782366265),(1878,1117024662808887388),(1879,1035911484024758359),(1880,9298240005716868702286),(1881,563016481458970684),(1882,136351656902704),(1883,75264672153005564112576664),(1884,569519521387309359251695526038),(1885,8486322008206566809616),(1886,1117012018358452376),(1888,62871485216827957081940108),(1889,1135024762164027481),(1890,9298212957725321977899),(1891,74961592138866218084008086),(1892,544997684231733304),(1893,76171514199764864455123144),(1894,8634112168222034092202),(1895,1035937327380496551),(1896,14362017859),(1897,1117021362663014448),(1898,65289853522526062416937096),(1899,1040455773166362759),(1900,1080981568514555993),(1901,1080949682140225564),(1902,1080985969648336977),(1903,1053959970750283865),(1904,963872585039945786),(1905,963856092365529116),(1906,1040432681274458250),(1907,9150512881256066572303),(1909,85771571404816),(1910,75566571647584536620253322),(1911,7895864064968579842074),(1912,7895909105363168837658),(1913,927827290380279867),(1914,1139543210835968173),(1915,8855473083357954695207),(1916,72544035606954758604447761),(1917,8633778821027248619567),(1918,571997215260455925765106925736),(1919,1035913683047768091),(1920,842273747645841542),(1921,2109625644654627951987072470450248),(1922,837770147750289561),(1923,1134986278518628433),(1924,9150548929847785488473),(1925,1117024663345430617),(1926,1117010367815032890),(1928,11745443896),(1929,19940712101622899919530775388484861986),(1930,9298280541963484332243),(1931,15052993573043099418649),(1932,8389533775),(1933,127005874855996),(1934,647245),(1935,837770147884556457),(1936,256731570193645609),(1937,9335174030110903435477),(1938,1121528813870252205),(1939,8634004010904221769771),(1940,9187564045425672847533),(1941,14363025559),(1942,16949685328359529442341665865445228578),(1943,109407313256470),(1944,963883577740214322),(1945,481917599077490714),(1946,68727060422685),(1949,6899911046515867697290),(1951,1139533316036698293),(1952,1121496924475957398),(1956,1080978823225868465),(1957,118210788769938),(1958,5839077402),(1959,113260167823448),(1960,9335174020214560587957),(1961,7584055313),(1962,56631425966121),(1963,121509860958346),(1964,8892389114796842541224),(1965,7933036814229268684846),(1966,132503701938349),(1967,1121528813870227632),(1968,9187505471138766872729),(1969,96768433111086),(1970,9187564046524177907889),(1971,5839044630),(1972,616567892525618061064776859854),(1973,136349642883127),(1974,123616354638624696366809105),(1975,1053968769124950074),(1976,76473782584190414391574709),(1977,3948067134974747607087),(1978,75264524664630714949877934),(1979,9335079424828693086347),(1980,1058467972115906699),(1981,76473450479742294387392700),(1982,5906227217),(1983,113811735658631),(1984,9335178522162168692904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2511220 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203a450c4e71141 0x203a647c647191e 0x2eea450c6471142 0x2c5c6474bbb8ce6) (w 0x191c46c835d06ae 0x18f2647c58d03ee 0x195440686051ec2 0x127c76f8e87094e)) (q (w 0x203c64787e7129a 0x259c0fb85290c8e 0x2c5c40185a1035e 0x20746d64c8f8b1a) (w 0x774029867302d6 0x23b2663c58d03ee 0x35c3d187250572 0x331c3bb80bd10aa))) (q (q (w 0x1edc002800b00a6 0x2c5c4018c8f03ba 0x6bc2d0867312ce 0x1e8a4b3c1f70b1a) (w 0x145409288550d26 0x76402989670ce6 0x2c5e2c6864703ee 0x2ebc07980f50519)) (q (w 0x2fac134898b024a 0x14a43398b170ca2 0x2c00289670a2a 0x76432e866100a6) (w 0x3ce2c681f70c8e 0x145463e88a11019 0x14542448bea84d3 0x2c9c251862a9143)))) (q (q (q (w 0x20342a5820b0c0e 0x12243f38a2b138a 0x28c413588a102b6 0xf4c0568269133e) (w 0x172440781cf06ae 0x14079864b11b2 0x14540fb81af0b42 0x1db43e487f312ce)) (q (w 0x304c32840f38b1a 0x2ac08e426982fa 0x30cc56c8bea8157 0x172428a85430bca) (w 0x7dc0ed81dd0c8e 0x128e2c6896701e6 0x181c05586290ca9 0x4ec5898a31101a))) (q (q (w 0x128c109817502fe 0x23642e4880f07de 0x191c18382ff0b9a 0x168407981dd03b6) (w 0x2ae2c6896703ee 0x3ce5db82131625 0x192a1f7c9950a85 0x372c10d44a38b1a)) (q (w 0x2d605a811c8c57 0x12c3cc8e6d1701 0x195602587ac8ca3 0x6bc2d086518ca2) (w 0x18ac0be815b0156 0x16340fb81d90a2a 0x2af41d248a192ce 0x22842af89851392))))) (q (q (q (q (w 0x14a42df862b0426 0x7dc0ec89670a2a 0x84e251865d0b1a 0x222412a881d053d) (w 0x56c0be86730caa 0x2ac4b381af0b42 0x16340fb81d900a6 0x4942478cf08c57)) (q (w 0x86c2a48beb043e 0x259c28a86730c56 0x7dc0ec8053000a 0x128e251858d0cba) (w 0x368c0ad817d0ca1 0x6bc2d082130946 0x76405589670a2a 0x3a7a055c58d03ee))) (q (q (w 0x4b608e80af025a 0x84e33989690249 0x84c5278ec1025d 0x28c4323812d089e) (w 0x150c5f585630bca 0x145463e8bc516fe 0x14c005800512ce 0x17340e782ff009e)) (q (w 0x172446c83eb06ba 0x7dc2c680ab0c8e 0xb3406a8d50825b 0x4b44cf8a310a52) (w 0x191c2e489670a2a 0x84e0fb858d0156 0x19cc5f582a50249 0x186414684890a2a)))) (q (q (q (w 0x25a467444898c8e 0x28e451582cf014e 0x1222053c99f0abe 0xbfc0298213016e) (w 0x29c005835d0606 0xd5c096899f1462 0x7dc32385c911b2 0x259c00280ab039e)) (q (w 0x3a7a05bc58d0a2a 0x56c105821f010e 0xf41558647015a 0x2dc08e80af050a) (w 0x4b44cf8a31014e 0x23642e4835707d6 0xbfc18181cf0b9a 0x14c02780ab0c8e))) (q (q (w 0x14540fb81af000a 0x492053c9670b1a 0x19cc16f828d012a 0x2f7c18382ff0606) (w 0x3cc1ae86190ce6 0x30cc09e830304d2 0xfbc2b18a310bca 0x17244b3851503b6)) (q (w 0x29c0ee864711b2 0x101a053c1f70b1a 0x19cc46c842707ce 0x2ae05381f70b1a) (w 0x1eec057cacf0e8d 0x1ccc12a8856816f 0x111405b8ab50e6a 0x126424f89a681e7)))))) (q (q (q (q (q (w 0x262c0b580b501e6 0x19841f8893902fa 0x13c029800b0cbe 0x102c1b285290382) (w 0x1bb410d815b194e 0x77405386731546 0x7dc055864703b2 0x31443a040f38b1a)) (q (w 0x84e6e9812d8e86 0x9a63db8c510f69 0x1e82155c29d0f45 0x2f41558c51053a) (w 0x119c058849707be 0x2d408e878308da 0x19e418882130ce6 0xd9410d815b01e6))) (q (q (w 0x102c0e0840d0dda 0x14029804f1546 0x16fc0ee81d9194e 0x2ac32386610cbe) (w 0x7dc2c685290ce6 0x2a8c0ee4053814e 0x31e42e483eb0c8e 0x16340fb80a700a6)) (q (w 0x9e430040538ce6 0x327a055c24f1bbe 0xbdc2ee40b18a9a 0x53c61340b58bbe) (w 0x766410867081e7 0x1edc3da8e8d0f29 0xaae20f8dbc8427 0x142a17bc4e10a15)))) (q (q (q (w 0x1b9c6df42ff981a 0x1ee452d87ac8607 0xf9e12a8f32860f 0x9d21f5cf7d0df1) (w 0x127c59143ef8206 0xd5c75e446d8e66 0x128e52d87a48913 0xd122c6c4f50f35)) (q (w 0x107c15586c108aa 0xc644fd834688ab 0x182c4b586250d82 0x290433845c98c12) (w 0x5d411c821a8b9b 0x1e9479a87328473 0x1e5456687a88bcb 0x152c2af8dfc8c57))) (q (q (w 0x195636582ee8ca3 0x38f232ec5c11785 0x87c11b80ad00de 0x19863238e3a8cbf) (w 0xeb466b89890ce1 0x170462783390762 0x2f6a1d6c153120a 0x17321d8c1530666)) (q (w 0x17362e0849f1606 0x1bb63398a9d1775 0x9543db84ab0f69 0xa3c37680171486) (w 0x35ba376c40d07e2 0x1e0e0a68867046e 0x5c0568b950425 0x17ac5dd82370a96))))) (q (q (q (q (w 0x1e0c3768bc30bde 0x14542e6849907e2 0x339457586050c22 0x170414786610ce2) (w 0x197452945cd8672 0x363a32ec5cd02aa 0x17362e6865d081a 0xce466b86450759)) (q (w 0x29d453443ad8b9a 0x19740aa8a528cbb 0xce466b86450a2a 0x23ba32ec5c10b9a) (w 0x954376c29b149e 0x1034608479b817a 0x233c3db87ad13fe 0x125c4ef828f0f36))) (q (q (w 0xaec253862e8f37 0xce432e86710c0a 0xd943cd481d8b82 0xa3c40e80170926) (w 0x335c32286730762 0x54c30e8465075a 0xce432e86710b9a 0x2f4376479b8b82)) (q (w 0x290c00b46ed892e 0x1e6c3dd82550dda 0x19c4302861d08ca 0xec40a9828f0cba) (w 0xce466b86730b82 0x201a1d6c3ad0b9a 0x3b4c47c87bb1ee6 0x2fd445b80ad043e)))) (q (q (q (w 0xec466b8645075a 0x173419c85c1051e 0x173615a832a875b 0x38643398ed5092d) (w 0x3fa32ec6731522 0x1974227809b1c32 0x2a6406b8a4f0d4a 0x22dc2f785ed081a)) (q (w 0x53414782dd0b82 0x2bdc7a740ff82a6 0xba424f88211282 0x254c60c86d68cbb) (w 0x293c231844f0136 0x7e433882e90cba 0x4ac06b8d0101fe 0x19cc1d685c102aa))) (q (q (w 0x534147815305ba 0x1eec3d782fe8137 0x143c20689fe81ff 0x129c23c80ae889f) (w 0x5c07f88ed089e 0x191c1d685c1051e 0x89410640ff8136 0x6446e88144889f)) (q (w 0x2f46fa829f0266 0x15c459d806b024a 0x404139812b1c26 0x9541478f331bbe) (w 0x2124274874680d7 0x17bc20681918a1a 0x5c03580ad046e 0x3fc46788e30136))))))) (q (q (q (q (q (q (w 0xeb42e081df051e 0x1ae32286470ce6 0x3ad204dcde50e71 0x3ad207fc28f043e) (w 0x15241b283fd0412 0xd9404f420982b6 0x8245c08d988cbb 0x103414783df0a2a)) (q (w 0x82448a809a8413 0x170407f88b70bde 0xf7c3228647075a 0x1eda035c28f00d6) (w 0x225a07fc7430ed6 0x1b5e08182098636 0x191c1d687430f6e 0x3a3c77f46ed8c8a))) (q (q (w 0x18cc0ec479b946e 0x22e40d7879b0932 0x1e0c1d681550432 0xa3c322851500d6) (w 0x17042f685ef0dda 0xf9c7468efe83b3 0x17b42a581d9015a 0x14540358783075a)) (q (w 0x1bb414785c10c8a 0x6e441e8efe83b3 0x87c11b80ad07ce 0x1ac3c183ad03b2) (w 0xa3c2e086450a2a 0x37fc6df41d98dda 0x1a5434086e70db6 0x17ba36dc2b5056e)))) (q (q (q (w 0x3dbc36d89fd1886 0x1cd43d887530f6a 0x1ac310878303b2 0x174432386450a2a) (w 0x17040ef828f0c9a 0xc5453b406b875a 0x1d4c36d89fd0686 0x77c32685d10f62)) (q (w 0x172a0ecc06b0b82 0x33140b286ed8446 0x27f45ec80ad02ca 0x1e6e0ef85d1068e) (w 0x1e6c36d82911989 0x18142ff8137049a 0x17440ec83331a6e 0x7662e081df0c9a))) (q (q (w 0xfa451283f114f1 0x324c511429182aa 0x12643ec83e98c66 0x1c123cdc5c102aa) (w 0x170453b8c470cbe 0x34dc308879b00d6 0x144c7b783331692 0xa4431085c103b2)) (q (w 0x233c34f41d98a2e 0x197e2e08cd70762 0xccc2e089fd14ed 0x11142e180168f37) (w 0x1f5a3d7ca3b0876 0x1c8c3d7849907d2 0x34dc270879b0572 0x1ed440183331692))))) (q (q (q (q (w 0xa3c32f829103b2 0x145c03585c102aa 0x3bfc104874083b3 0xfa636b81d88413) (w 0xeca32fc5130e85 0x19a466b86050522 0x197c36d42918b82 0x7cc1a188fb0576)) (q (w 0x1cb439e8291062a 0x76412a820907d2 0x77c32685d10a2e 0x219a0ecc06b075a) (w 0x29b43c14209843e 0x17043348cd70c0a 0x18146c786668523 0xece20685110bfe))) (q (q (w 0xecc47d8da70d95 0x7cc5ad889705de 0x95414883151c12 0x1ac2e0828f05ca) (w 0xba433641f383b2 0x157c70485151ef6 0xa462e081550f06 0xc540f988cf0685)) (q (w 0x7641488cd70762 0x1ac1d685c1051e 0xa6c0b6829880d7 0x53c638818282db) (w 0x25343d041d98296 0x259428a8e0103e7 0x127c1f884150f4a 0x1ea43cf8abd002e)))) (q (q (q (w 0xbec3c489a68523 0x1e643cf8abd002e 0x127c28785450522 0x10fc22f85fc8523) (w 0xeb61cf866485f7 0x27cc3358b451209 0x13842368b0b0c8e 0x96408282f48763)) (q (w 0x1a2c0a280c9036a 0xe5c3d18a330d7a 0x265c4d389650042 0x130422a80170f4a) (w 0xf7c16482c70586 0x1e7c3cb874f0f3a 0x1e9c27284e30a1e 0x26a43d483b10f2a))) (q (q (w 0xece24f850b0522 0x18c4317839f0b91 0x1e5c3a7879d0766 0x1e543d384e50a1e) (w 0xa444d487a90762 0x183a148c49f0a16 0x41430082f104f2 0x26a43d4439f84b2)) (q (w 0xece11e8f5e8763 0xfaa1f4c1270911 0x127c5bd87990252 0x1e1a1f5c46d0f3e) (w 0x10343cc8125091e 0x4a437c850f1efa 0x11b41f581eb093e 0xfac09384c887d7)))))) (q (q (q (q (q (w 0xa441ae835708da 0x103452f87a887d7 0x143c4d487a509c2 0x14143cc8a5b0a16) (w 0xa441f483eb0ce6 0x1eb2148c49f08da 0xfa6125825513e6 0x33b21f5c107146d)) (q (w 0x2ffc6e2443f98e6 0x35a44ce8e7a88ab 0x16a42a585670b42 0x117e712863b0cce) (w 0x11b64be8acf0e65 0x122628681f50a15 0x1e622e4ce071ac5 0x30c4cb44a38946))) (q (q (w 0x25bc14986008cbf 0x1ca422289970c0e 0xec2149c7150e56 0x5c63082930cbe) (w 0xec66a287a88527 0x1c3438b84e907dd 0x1ee420a8de28ccb 0x14143d68bcf00d6)) (q (w 0x2da43dc46678f2a 0x138451d8a4b0f6e 0xa0c79f82871e1a 0x296c3dc46cb85ae) (w 0x14bc7868515128a 0x199c5e782d502fa 0x14143d68c3f0d96 0x10dc281816b088a)))) (q (q (q (w 0x1eec786896e8a5f 0x1b2e16b8bce8ccf 0x1ee464a86671216 0x139c51d87b71e32) (w 0x111421b852f0f7a 0xacc28287ad0e2e 0x25ca297c50302d6 0x2b32333c0c5018e)) (q (w 0x322c28a46d78566 0x5f44418beb1906 0x140c55882d101aa 0x246a3c4c4370a0a) (w 0x12942508105018e 0x111452582750536 0x287426c479b84aa 0x4140638609134e))) (q (q (w 0x111413a829b0c02 0x2054253860984aa 0x3254485877b05ae 0x1de4159879b1026) (w 0x111451d880f0ffe 0x1e2616687888f37 0x1ebe3c486d70f51 0x1b5c21b8c030f35)) (q (w 0x1e6e281816b0f5e 0x1cbc3d7c1270e71 0x1e6c3cc87df04aa 0x1caa3c4c5050f12) (w 0x14bc1598789159a 0x1a3454789848f13 0x1b1c1c6479b8abe 0x3c743cd872714b6))))) (q (q (q (q (w 0xd1c18a8317043e 0x1c64387871f0686 0x20760b582b30e42 0x86c0ad8b8108d9) (w 0xb544fe8437024e 0x38242ce48218566 0x20723cdccb90f36 0x14bc28285031042)) (q (w 0x30fc16e452f8f12 0x368a16ec4371bd6 0x113210bc2170b12 0x15d44e2444d88c6) (w 0x42410c82e90b12 0x33428285030152 0x30c410b817f03b2 0x54c0a784370ce6))) (q (q (w 0x49c70380fe8153 0x1a34270850302d6 0x37c4142844d0152 0xa0c79f828704f6) (w 0x263416e8157059a 0x2a628182b30ce6 0x1ca407fc2f711fd 0x19cc29780a918c2)) (q (w 0x2a63c485030566 0x2a438d81270135 0x3c42054c2b30a0a 0x74428a41d9838a) (w 0x68c7308b57042f 0x14140ec8d6885bb 0x43459a873883b3 0xb740ec88db0202)))) (q (q (q (w 0x1a4438d8445086e 0x2a415985050ce6 0x11363398ba685d3 0x14be4418301113d) (w 0x15d60e281d10b91 0x15d410c8cd91a81 0x2f24676457597fe 0x14bc00b8575136e)) (q (w 0x140c339810d0246 0x48e226843705ba 0xc3c2ba89b712b5 0x19cc21b844d05ba) (w 0x14be28180170246 0xcc468a8c2d001d 0x141428182650a5e 0xc4c226843705ba))) (q (q (w 0x14be3398123061e 0x5f443d81f91905 0x19cc189830f0a5e 0x48c226843705ba) (w 0x34546168d668247 0xb742268123038a 0x48e2828503086e 0x36e457d840d1aa9)) (q (w 0x1454389883f0e4e 0xacc0d18e6105ba 0x734656842485bb 0x284c704851516fa) (w 0x141428186731e4a 0xc542708b48884b 0xd0c395850d187a 0x105441f8f19015a)))))))) (q (q (q (q (q (q (q (w 0x358417184250e4e 0x1c7422682dd05b6 0xacc05482e90246 0x13e436440a98a06) (w 0x1384386856515aa 0x374c3958c61190a 0x19cc78c8a5b0a1a 0x48e39384150e42)) (q (w 0xb7619983311b6d 0x318416e8cd71c5d 0x2a43398123084a 0x48e28185050e36) (w 0x26a424f8e0b18c1 0xb763958f190e4e 0xba635685671ac1 0x1902199c49f190a))) (q (q (w 0x296c39342e985d2 0x18cc6b08ac11066 0xccc1748e970c26 0x3b92174c71b0ce6) (w 0x16245be89bd16b2 0x18741ac89c50a2a 0x1414281867317b6 0x40459a870c889b)) (q (w 0x113227cc30d13e6 0x2674393444d8502 0x36ec226854b0ac6 0x168428584e10cd6) (w 0xba463084f91c82 0x1c7422287210ce6 0x141438d82dd0246 0x142a174c5030152)))) (q (q (q (w 0x1c34274878b0666 0x48c16e82e9066a 0x2a428285030e36 0x22644cd88128247) (w 0x386a16ec40d1946 0x2b047448d150472 0x141428186411586 0xba620688bb086e)) (q (w 0xba42af85671cf5 0x296c28782dd15ae 0x14b428584e109ce 0x2ea216ec4370a0a) (w 0x10944a182e994b6 0x10dc54b82dd038a 0x263c485882285bb 0x382c2af8e010a2a))) (q (q (w 0xcd62828503084a 0x39ea212c2310bc1 0x2262226c6131792 0x2f42226c44d15ea) (w 0x138412586131a26 0x143430080bb043e 0x181422684250bc2 0x152c2828e1b088a)) (q (w 0x1e3c0958503002e 0xb7424f863d0c82 0xcd445d8a970a5a 0x2f246b442dd886e) (w 0x2cf428a44258c26 0x1f7a226c437189a 0x10964928af5084a 0x24942128a990c79))))) (q (q (q (q (w 0x109409586fc884b 0x141419a82dd089a 0x19aa16ec437152e 0x18ba19ac32f05ee) (w 0x242c0ec83350c0a 0x129c49389790fb6 0x14143398e6d0fba 0x35720ecc503002e)) (q (w 0x47e0a9847d023e 0x27cc14684711725 0xcd619786730cd6 0x2032212c11316e9) (w 0x28ec40787431be6 0x5c0938bff088a 0x76421b8a970a06 0x76621b8a9705ba))) (q (q (w 0x52c0bf8dcb1865 0x47c69b833504c2 0x2a5c21281d9065e 0x145421b890b0ce6) (w 0x240bf8be4823f 0x2fac7ae8d1a83b3 0x1454616811f03b2 0x140c28284371216)) (q (w 0x4444638b78823f 0x32540e888231656 0x1094282890b023e 0x47e3398437152e) (w 0x5fc0ecc8390a29 0x20e421b43358856 0x5d45fc8d1a889b 0x5040888b2b089a)))) (q (q (q (w 0x19cc65981d1182a 0x2f8a226c4370a0a 0x37146768bff065e 0x3340938bf90256) (w 0x368c0ba813b0222 0xcd42268515185a 0x140c28282dd023e 0x19cc21b8a97084a)) (q (w 0x379a08fc0a90246 0x185c39c42dd8632 0x2b3c43043358f5a 0x3a0c3a3444d89d2) (w 0x129c22687350e66 0x6bc7a78335093e 0x2a421b8a970a0a 0x3bc08f816b088a))) (q (q (w 0x210219ac1270a06 0xad415b8f131c16 0x14340c8849f094a 0x3d3c47c8347068a) (w 0x1cb43998ca50a5a 0x1eb2226c21f02d6 0x113427483ef10c2 0x5ac0548a970a0a)) (q (w 0x49c28180ef023e 0xcd621b83350432 0x2de45f581d30a29 0xcd6095833487df) (w 0x11365678d050e71 0x113477184e90911 0xc1a226c017088a 0x113622684719dc2)))))) (q (q (q (q (q (w 0x16cc03e8afd11b9 0x5c630855f130a 0x14be19a812e89f3 0xb3c03e879b11b9) (w 0x2be4705855f130a 0x152c1598c848aeb 0x35cc1188419068e 0x16ce76c8c650833)) (q (w 0x1a0a2e4cc610aea 0x25743ac87eb0072 0x37ac3c2806f044a 0x5ac37f87d1021a) (w 0x141428186730e3a 0x375230ec52f066a 0x138474f8afb19ca 0x143c285840d1c36))) (q (q (w 0x158444246338ce6 0x138474f85f1066e 0x18cc287850b081a 0x30bc3398e4d0aea) (w 0x1414281861d0b92 0x16ca297c52f066a 0x1bca27cc01709f2 0x197c37c45619efa)) (q (w 0x158600b85611efa 0x158438d865f0f31 0x5c19a850509f2 0x386a27cc52f0a06) (w 0x132c54c840d130a 0x141419a850309f2 0x15c436287668997 0x108420e84e31da2)))) (q (q (q (w 0x13e6287850b082e 0x1bf44d383f50d05 0x143c4cb84f9017a 0xdcc37c452f8a5a) (w 0x14bc22284f90de6 0x1fc3e844f98a5a 0x1414281871d0dfe 0xacc170407f866a)) (q (w 0x127c6308d731c16 0x80c122807f09f2 0x87c19a85050a06 0xa1c2ce407f8996) (w 0x8ec11b8e0b1392 0x20d40fc869a848b 0x5ac57c817d0492 0x91476c8419002e))) (q (q (w 0x19cc24f8c6118ca 0xcd42818505185e 0x106603f80ad0996 0x13e620c85051c99) (w 0x167430982b91c5d 0xf7c7058cdd0522 0x14be61783470566 0x32d45d9825d0e95)) (q (w 0x140c2828c2f1a9e 0x140c2978ab702fa 0x106410f83350a0a 0x2b427c82370476) (w 0x305203fc4cb00fe 0x52a20cc8c70282 0x106428a8f710856 0x19cc212832f17c6))))) (q (q (q (q (w 0x140c2828c2f03f6 0x11320fdc07f047a 0x7ec28285030252 0x7ee03f823d066a) (w 0x122220cc12900fd 0x7ec20c842b97fe 0x1fc19a8505047a 0x2f8c0a541fb8a06)) (q (w 0x38b46b3842b065e 0x1414281844d1162 0x2e0417f44198432 0x2fa2226cc6107be) (w 0x23645188f3f1446 0x14ec2af832d086a 0x19cc1d9898510ce 0x10d67488219185e))) (q (q (w 0x3184226846d05fd 0x7ec094821b02b6 0x1136281833500fe 0x11b61ef869f17c5) (w 0x359c236865f0ea1 0x113409188b11c5a 0x4a420c843518c2 0x30bc0fd8c330432)) (q (w 0x140c00b83350a0a 0x128a0fdc07f0472 0x7ea20cc7150952 0x287c5e541218242) (w 0x18145f7863d18f6 0x111473f8b950a22 0x5c20c82550566 0x141419a812108e2)))) (q (q (q (w 0x20fc5e541fb8a06 0x11c412a81fb0536 0x5c0908419015a 0x7ee28283350a06) (w 0x3b6221ac44506e5 0x106406189971732 0x14140fd8123002e 0x4840568503066a)) (q (w 0x7ee25489968243 0x106600b80c3002e 0x47c38b8e7719b9 0x5c19a84190152) (w 0x2fa220cc1210a06 0x1c5414883b115fa 0xcd4090855f0832 0x12b2090c503002e))) (q (q (w 0x10663d383b185ee 0x106620c80c309d9 0x1c5c3948a110c11 0x1c6c387871f0e2a) (w 0x318400b8673023e 0xcd4090829307be 0xa4c20c85030a0a 0x19cc00b812118c2)) (q (w 0x1f72090c3350a06 0x267c67743b18762 0x10cc34688850a2a 0x12b418a821f19ae) (w 0x106617b8343068e 0x106417b84ad1c45 0x1af4593868285ef 0x138c05e836707ea))))))) (q (q (q (q (q (q (w 0x269c285850f0a12 0xb043ba87cd132e 0x15c41d882f70592 0x397217bcc61185e) (w 0xb244a7883f1606 0x11366c4850a8833 0xbde63082f70832 0x1fac52d8df70fd1)) (q (w 0xbde63082f70fa2 0x1fb456b8de10be1 0x13843f4889b081a 0x142c52d850f1352) (w 0xb3c2ce441982d6 0x10340fa8f251c16 0xef42bc446d893e 0x143457a8a4509a2))) (q (q (w 0x1b9c34c86b908da 0x12c457c83551116 0x3c7420c849f096a 0x1f043108c2f0a5a) (w 0x2b5220cc7d10fc2 0x1d840e685bd1dda 0x7360b58ea11eee 0x1fc090841905ed)) (q (w 0x19cc2818505066a 0x181422f88128833 0x92c1bb860114b6 0x2f444582ad0d72) (w 0x3b4427284e3072e 0x143c4d489a7132e 0x111429684a90a16 0x117e11f853a86ef)))) (q (q (q (w 0x54c22f857106ed 0x140c19a807f05ee 0x106428281210ce6 0x142c094884086ef) (w 0xcb222fc83f0952 0xbdc20c845f0866 0x19cc281833500fe 0xddc15985050242)) (q (w 0xcb61bb82b313fa 0x3bf21bbc835153d 0x30bc16982cf1ab6 0x3a5c0948db68867) (w 0x2f41568adb08fa 0x270c65a84a9132e 0xcb42198419185e 0x19cc19a807f05ee))) (q (q (w 0x117e28185050242 0x265c05e89cf19d1 0x5e41bb44718952 0x1454238882302f3) (w 0x1064196843308be 0x1414281867305ee 0xbde090807f066a 0x10cc670800507dd)) (q (w 0x141465d8c2f0542 0x4840be821d0a06 0x338c51442a180fe 0x332c28a81d31766) (w 0x2d3410e8ced0542 0x30bc0be82391976 0x48403f85030a0a 0x2f467289f080ff))))) (q (q (q (q (w 0x265c270872b0e4e 0x8e628589a914b6 0x15943088e5f0665 0x11b4642863d1aaa) (w 0x199411c849f18c2 0x47c38d871d153e 0x19cc05682f70152 0xcd42818505185e)) (q (w 0x200403fc07f0242 0x47e03f86748153 0x1d72090c1110139 0x4447a68011077a) (w 0xe2464b42398202 0xd947b342a180f6 0xcb605e8c9705ef 0xa8603f82a1024a))) (q (q (w 0x27ac1db8bff1359 0xcce1248129010a 0x694199855f0541 0x1454454821b0a86) (w 0x2f41ef829c834b 0x1ec5ea812517be 0x120a03dc7a700b2 0x2f40ba8be9093e)) (q (w 0x1fc0888bdf024a 0x1902150c53d06ca 0x44c5d7898101ea 0x1ec1508b791126) (w 0x14544e3807f0a7a 0xaa203dc1a502b6 0x1e1c45885e9010a 0x1504293843f119a)))) (q (q (q (w 0x29bc03f851500f6 0x2d845ea407b80fe 0xbc44f88a9199a 0xfb419640f582fa) (w 0x1fc08881250016 0x271a0d2c0f5002e 0x276210bcdcf042e 0x31541e484010a7a)) (q (w 0x49c28a824900ce 0x243c5d786490256 0x22c444984250226 0x85c5bc8bd51152) (w 0x1fc03d8621034a 0x492033c0f5002e 0x115203dc07f0472 0x2f7c0a540f5824e))) (q (q (w 0x5fc1a181a587be 0x1fc10bc21b1162 0x373c5bc42a1862a 0xcb6088811305fa) (w 0xa8618a8a030541 0x33bc67689e30e41 0x5d4501821a8667 0xcf4093833302eb)) (q (w 0x39ea150c3150542 0x358c75983491a12 0x33b47378529021e 0x5d43bd8d1519de) (w 0xd1410f821682eb 0x373c09d421780fe 0x74441c8b7d0242 0x85c0ba41218c92)))))) (q (q (q (q (q (w 0x18b414e87a682eb 0x18641ac89c50a96 0x25416f828d0c0a 0x2f409d8bdf04c2) (w 0x145400b807b034a 0x5fc0ad807f0242 0x6960958e14812b 0x224c5d78217824e)) (q (w 0x25603f8017012a 0x5c2768bdf1cc9 0xa3610e81cf00fe 0x3b4c7a683bd1c09) (w 0xb7e0928101021a 0x5c16f80bd0519 0x86c10f807f0242 0x3c244b74095812a))) (q (q (w 0x13343bd8cef0576 0xa346398b4e851b 0x48428a8175012a 0x1fc05480670542) (w 0x4ac094842a812b 0x19c10d8bb70492 0x1ea0bac515189a 0x1ee0bf807f1126)) (q (w 0xa3602586531475 0xa863d48b9f0e55 0x265c632828d18d9 0x56c00b82a1088a) (w 0x4ac07a428d817a 0x3dc70540f5851a 0x1ec14680f505ae 0xa7c3a840f5802e)))) (q (q (q (w 0x6bc184824b04c2 0x5fc0ad823901ea 0x3d600b807b017a 0x4ac07b8e0b0491) (w 0x8e64588baf05ae 0x9865158e01158d 0x116c1cc813710ed 0x1964242860103da)) (q (w 0xa8422289970cae 0x4ec1b18bdf07a6 0x18f4302861502b6 0xd141a182b3032a) (w 0x265a135c07f04d6 0x3d2146c0bd093e 0x159446e40f5862a 0xa3407a826b06b2))) (q (q (w 0x2f46fa82390ae2 0x33b40ba817f00f6 0x30bc00b8515189a 0xcb4595407b80ce) (w 0x20e459e81211a36 0x1ec03f864903a2 0x2a40338095185e 0x5f40ec879280f7)) (q (w 0x2a403f806700f6 0x12ac3fa4067815a 0xd7c29287d513aa 0x168c5dc407b8a52) (w 0x1fd408780ac812b 0x4860f381c281eb 0x17ac0bac40d15e9 0x5443bd85290a4e))))) (q (q (q (q (w 0x1c820bfc15702aa 0x280c65c41d9824e 0x1384554898883cf 0xc54338888d16d2) (w 0x14a4293852b03ce 0x129c4bc417f82fe 0x3ac0cd41e78576 0x21ac11cc05b01d7)) (q (w 0x9ae0bf85270a4a 0x2b82150c2ab0a19 0x55c751887f09c2 0x5fc3fc815502a2) (w 0x105403d42df8cea 0x1fc2828d7d0faa 0x1fe40aa815102ae 0x1ee16f867502fe))) (q (q (w 0x2e743fe83651a49 0x127c3ea8c1f14ca 0x1fe41b0850b15c2 0x4a45cd42df82fe) (w 0x28ec26c87d5076e 0x138416f8761088a 0x1f143b182150e7e 0x1fe40aa815702a2)) (q (w 0x16a16fc51b02fe 0x149443582a30066 0x1914339817f0a4e 0xdcc0ec42a380f6) (w 0x85439f82a30f3e 0x146c3fc87c50ec6 0x5fc22284770f66 0x22ec1358e6e83b3)))) (q (q (q (w 0x7643f183430566 0x14ac16f8671062a 0x5540ab81510a52 0x19143fa86730f66) (w 0x112426d41d980f6 0x5141e186771ba2 0x144c0af85850cf6 0x150c270801b1afa)) (q (w 0xc640ad8671108e 0xd141058315062e 0x76405682270372 0x149403d86450fea) (w 0x14a4293851b0a56 0x55c0a887c50ec6 0x1ecc0bf87f902aa 0x76627381fe80f7))) (q (q (w 0x5543d9807b0ef6 0x5fc3fc815702a2 0x9ae16a886c80f7 0xa8e03d864710fd) (w 0x1dea16fc42318fd 0x55427082a309ce 0x3d2196c15102ae 0x1dec19489311b0a)) (q (w 0x149439f84fb0546 0x544294836106be 0x5fc3fc815502ae 0x1c0203dc32d00f6) (w 0xcb403d81291ea6 0x177a03dc17f0ff2 0x20fc3dc40f5881a 0x5562488f2a82a3))))))))) (q (q (q (q (q (q (q (q (w 0x14320abcec31029 0x2bcc10e417f8176 0xcb60748f2a8547 0x1202199cf1f0491) (w 0x10ec05e801718c2 0x4746024335865a 0x143c286831509d2 0xf4402a80510686)) (q (w 0x23cc213846708c6 0x1414204807b081a 0x143219ac3350922 0x144141811d17fe) (w 0x13fc1e882db00aa 0x119c232846315fe 0x1e1c20688f3084e 0xfc424584910932))) (q (q (w 0x14603d8335065a 0x3b45d7802b1195 0x141405080510507 0x2841414051865a) (w 0x1c42141c32d0a0a 0x18f40c087510572 0xa0c073848b0922 0x28402882b307be)) (q (w 0x25c44394051865a 0x39c09e814111f6 0x10ec02883cb1e56 0x2b2028c3b70142) (w 0x2e1c5bc87511732 0x39c19680a10d9e 0xf7c05081be8303 0x2f414e82838566)))) (q (q (q (w 0x3bdc5cc8722866b 0x20fa19ac33502ca 0xa0e19a87a50506 0xa0c19acb430159) (w 0x237a141c0e7065a 0x2b245c683af1e92 0x284141874d0a2a 0x15c073832d0a0a)) (q (w 0x1440c083cb0792 0x3caa028c0a108a2 0x102a028c05101ae 0x146282805102aa) (w 0x1b0c008816518a1 0x12f441b40a18ea2 0x55603d8501091e 0x6061fe8d6b041d))) (q (q (w 0x832141c56b10d9 0xd8a196c20b1672 0x1ec260433d80f6 0x3e03d800e86bf) (w 0x22006c07b0019 0x1ec562400980f6 0xd8e03d8abc86c3 0x2b0a1bbc07b1401)) (q (w 0x1ec5bd43ed80f6 0x100603d886887df 0x121a204c07b0ec9 0x1ec479441980f6) (w 0x10ce03d8d188857 0x34c2224c07b1955 0x1ec49e445180f6 0x115e03d845688bf))))) (q (q (q (q (w 0x2f5a232c07b12b5 0x1ec6b3446780f6 0x11c603d84c488db 0x26ca240c07b1969) (w 0x1ec7ac448780f6 0x122e03d8f608913 0x33b2247c07b1575 0x1ec6ee44ad80f6)) (q (w 0x130603d8696897b 0x39d2262c07b1eed 0x1ec21444cb80f6 0x46e03d811a8853) (w 0x346a268c07b14f1 0x1ec58244ed80f6 0xc4603d831089f3 0x34ea0e0c07b0381))) (q (q (w 0x1ec51144fb80f6 0x146e03d8c008a13 0x16da292c07b11ad 0x1ec765452780f6) (w 0xa603d80288a53 0x1672295c07b1ef5 0x1ec65f452f80f6 0x158603d882a8a7b)) (q (w 0x1a3203cc07b00f1 0x1ec21f457580f6 0x91603d8244887f 0x27aa03dc07b0399) (w 0x24dc1fe41cd876e 0xb3c228883487fb 0xd44598445182a6 0x1446684579869e)))) (q (q (q (w 0x24fc2c2459d93be 0x1f322d9c351069a 0x10342d088f913c2 0xd2c1fc8b0d0b6f) (w 0x16cc10f8577069a 0x2c3410385b68b67 0xd2c2c283ff07f2 0x2b42bb8351069a)) (q (w 0x16721ffc7bf0b66 0x16de43c85b386c6 0x80c23b8f5d00cd 0x29442bc87cc8b7b) (w 0x191c3e785bd0f82 0x15dc28a83ff0cea 0x272425387cc8af3 0xa43e0847f093e))) (q (q (w 0x14542bc85fd0c0a 0xa3c1a783510696 0x240a014c3ff0aee 0x1eac2bcc34f06a2) (w 0xffc28280290b7b 0x2b340f08a348053 0xc542ba43ff863a 0xaec1a38da7043e)) (q (w 0x1eac324811e8b93 0xa601487c90af2 0x74408789111245 0xa428b85790f56) (w 0x16f428b88fc821f 0x1e02087c029021e 0xd441a5810f11ea 0x37d2087c0290f8e)))))) (q (q (q (q (q (w 0x14c414a854b10da 0xae43e687190a6e 0x1f1c1a8834b0576 0x43c14ac2b30052) (w 0x87c14a8346821f 0xd2c298854b0bda 0x1f241a8857f0b42 0xd3401487c7021e)) (q (w 0xd441a588f48053 0x1a5415b8348821f 0x9c433486e7062a 0xd4c3ab87c30c42) (w 0x9342fe8605044e 0xd4401487cb0c06 0xd2214ac7cf069e 0xa543e682bb1a7a))) (q (q (w 0x92c2d087cf0c8e 0x6cc301857f12fe 0xd441a68585035e 0xa43e58227069e) (w 0x43c08f87c6852b 0x1e0414a87c90c92 0xa560f186a2821f 0x1612087c10f0b79)) (q (w 0x29bc3e48b0d00c2 0x93414b8df50a02 0x14c429b86030aa2 0xd441a6834b05ca) (w 0x80c1a780010f86 0x16f401487cb021e 0x20e458640018f8e 0x14dc1fc815b0ba6)))) (q (q (q (w 0xd441a6834b0a62 0xa43e587c7021e 0x62de80010f7e 0x2c44030c10109bd) (w 0x3214bc34f069a 0x243c32389431852 0x373c4bf86b50f9e 0xa5c3e48585035e)) (q (w 0x1f2c1478351069a 0x43e08780010052 0xd44087824b0c05 0x2252087c5bd069e) (w 0xd346fa80bd00c2 0x3842004061869e 0x6087800100c2 0xd2c000881b0f7d))) (q (q (w 0x601487cb069a 0x424557893b0d69 0x3a4281810d0216 0x1a0a014c0010f2e) (w 0xa442a4061844a 0x11fa014c0010f2e 0xd2c09387190952 0xa601487c1069e)) (q (w 0x43e1a7834b08fd 0x92c1a783510c05 0x1c6406a89e9052f 0x43c25384a90f9a) (w 0x1eaa087c0010f2e 0xca418d87cf1002 0xa5c15682b30686 0x43c3e0850301d2))))) (q (q (q (q (w 0x43cb80290e6e 0xa623e89e88003 0x43e2288a2f08d9 0xa6c4cb86051565) (w 0x192428a42978c02 0xd2e51780088693 0x18c4317860b0ab1 0xd3e30a833c869b)) (q (w 0x21ca1a8c40f0a19 0x12b21a9c0e701c2 0x74459e8bf91656 0x156625b850a88ff) (w 0x11a624b84691d8d 0x26a42858f071025 0x108c6b945798a1e 0x15fe2bc8d551db2))) (q (q (w 0x16f640888f90f49 0x178a150c0010541 0x178e0f682270446 0x37c2f5c1090249) (w 0x88413786808c13 0x251c14d8343058a 0x185600082b913ce 0x18666c28dfb0685)) (q (w 0x18763ed8e6d107d 0x1e9c3d0841503ad 0x116c2ad41d7844e 0xadc711841515c2) (w 0x20fc13981d71b6a 0x19da0ebc61d0c32 0x1c6000807300e2 0x2ffc039cc451155)))) (q (q (q (w 0x19243238101021a 0x1ee418a830b0612 0x1c410881af05ce 0x92c046826f163e) (w 0x37ec14e829911f2 0x1dc43d28ef71022 0x186430e81d70fee 0x1fc4a6880480e3)) (q (w 0x1a020ebc5050fb6 0xc2e0008947058a 0x156e39387710fee 0x82c06086a102dd) (w 0x78c4cb894713ce 0x1fa43fb81430442 0x476c852d0e4e 0x9bc13c8a428287))) (q (q (w 0x50e3f481430ab6 0x317a018ca3d0061 0x75447d416f85a6 0x9be228834a83ab) (w 0x28ca1a5c07f0f25 0x137c48082970122 0x1e843f78769100e 0x3044255836f08f6)) (q (w 0x129c51d83bd0a0e 0x2460008445094a 0x7243da848b1d05 0x201c2758b55182a) (w 0x145c28287231006 0xa5e281801700fe 0x114626c850707f1 0x15c422888ad12e5))))))) (q (q (q (q (q (q (w 0xdb424280c5018e 0x1294253849f052e 0x24422284a10952 0xa5e281801700fe) (w 0x105c504808d0191 0x181437c868f1486 0x3c7431e812b0d82 0x2d5424281c90916)) (q (w 0x1e843d1836d09d6 0xa5c3ce88870e2a 0x111403f85170122 0x12a42528505093e) (w 0x428180170942 0x3260938e148123 0x3aba14bc22715cd 0xa5c76c855f1952))) (q (q (w 0x12a438a8c610a96 0x1af214bc503002e 0x9341a38b271e3a 0x190430282b31486) (w 0x1c7c38782970c72 0x129425484a10e2a 0x244056843718c2 0x42818017093e)) (q (w 0xa5e2128c148123 0x95428987ad0fb2 0x145c3eb8f310bfa 0x1e64339844500fe) (w 0x181428180170a0a 0x156e21b8639084b 0x2fdc10c81f914e1 0x145c339806b10c6)))) (q (q (q (w 0x5a433f41f980fe 0x330464f83bb04ae 0xedc0248e6b0fb2 0x1f7c729897104ea) (w 0xb5c31a8d8d03f2 0x1d6c3e9867305b2 0x1f7463284370f32 0x5c222854b094e)) (q (w 0x1fc3eb85170a06 0x18f20fcc0010a0a 0x1f742ad81f9084a 0x2446328437094e) (w 0x140c00b8505093e 0x4e473387688123 0x3abc3f241f98266 0x30dc69989448777))) (q (q (w 0x21243ee44258ce6 0x261403e88dc8ab7 0xa5e33982968c5f 0x141c51983991821) (w 0x137402546318002 0x19dc08380471ae2 0x13a451988090e82 0x1fbc3b4867312e2)) (q (w 0x3d342228a3b09c2 0x269c1b383bd14f6 0x12e00087e51006 0x22c025847b08a1) (w 0x1f941de8f4d088a 0x49c1dd404b9006 0x13a43a0804b132e 0x1f5c3f284451476))))) (q (q (q (q (w 0x68441a404b9006 0x149a228c2d31596 0x22043da40318062 0x10dc2cb82970b42) (w 0xdcc4b88723076e 0x139c28187e5088a 0xfc433980311012 0x27e226ec7a10a2e)) (q (w 0x10cc61445278002 0x32841a146338012 0x120c1fa850e8c6b 0x19fe76c8f7c8caf) (w 0x393a346c5131015 0x225409581271c36 0x1cbc409468f819a 0x210464e850a8d2f))) (q (q (w 0x28c06689e91022 0x4240038d27014a 0x328444b46998d1e 0x1c69387b90202) (w 0x1a643d2868f0212 0x1b44b983f88d1f 0x12942508e7107fa 0x1fdc3b881d700fe)) (q (w 0x14143ed85030fd2 0x141409587071c36 0x142a036c0890d1e 0xae4170468f9082) (w 0x1dac41882f08d33 0x1d14650869b8206 0x14142f586a185ca 0x1a8e15c876a8bd7)))) (q (q (q (w 0x1c9c2f587a50e8a 0x42444a45eb80da 0x87c10d45eb8bd6 0x1a641a386ad815a) (w 0x1d140ad81290e0e 0x1c9c15c86a3053a 0x1ad676c868e8d33 0x1e9405e806d0d31)) (q (w 0xc2a2f5c5eb01be 0x3b640eb4699964a 0x2c947b689468d8b 0x4a438389e71c06) (w 0x1b439387f70ee2 0x1b2600085eb0fb6 0x1c1a362c6c50fd1 0x1f6c03681290cfe))) (q (q (w 0x1e9406f89ef0bd6 0x1a822f5c1090d92 0x1c9a33fc5eb01be 0x17ac3a2806d0d46) (w 0x2f722f5c67f0f4a 0x19fe2f587b90222 0x142c40989f31081 0x17ac3dc82631352)) (q (w 0x17ae036867f1db2 0x3b642f58bcb132d 0x1b6036867f0fd2 0x17ae1de8a3f19f5) (w 0x19f233fc00111c1 0x4541467d8002 0x1a8e00086ba8d43 0x1af21aac00106a9)))))) (q (q (q (q (q (w 0x436046bb8002 0x19de00086768d7b 0x29fa001c0010005 0x45c846c18002) (w 0x1c060008d928d93 0x16c2388c00116e5 0x427745b18002 0x1c4e0008c3489df)) (q (w 0x37422d7c0010b5d 0x410a47198002 0x1c860008f16842b 0xe3225cc0010971) (w 0x4155438d8002 0x46600081188557 0x251a39bc0011b39 0x44b1473f8002))) (q (q (w 0x1d5e0008b5c8e97 0x395a022c0010089 0x451947598002 0x2b477b829c8003) (w 0x192423f47638f4a 0x1d96322886e88ff 0x18ca263c505098d 0x2f140c546338c8e)) (q (w 0xc632280308317 0x13e2078c64501e1 0x96479944f98a02 0xd14175820c84b3) (w 0x5360a681888a03 0x1e063d28f530df1 0x1e8c3db8e2b1019 0x31443814785901e)))) (q (q (q (w 0x195a3c4c7051d76 0x34a459746579d52 0x5f4633478b83a6 0x127c7b282188f27) (w 0x1e2c3ef894d0b32 0x145c404867303a6 0x38c421284810f26 0x10943f6844919c2)) (q (w 0x1dea10cc5031c62 0x109410c82cf05a6 0xedc5c18c628433 0x145c64c83f9015a) (w 0x1fb41b6852d082e 0xd54373839e884b 0x129425084790d82 0xee4424850f071a))) (q (q (w 0x1ffc21287bd07f2 0x1fb41b684170ef2 0x28241df83f8873f 0xdb41cf8e0f090a) (w 0x105c3f687790ffe 0x1b0453e838c873f 0x228a1dcc0c508f6 0x31421dfc1130216)) (q (w 0x328c28743f982b6 0x157c122862e884b 0xd0c47282f08893 0x339c0d184ac88f3) (w 0xc541d1447b8436 0x6f61e081bc8903 0xbc22ccc1270e4d 0x1b6a023c2ef008e))))) (q (q (q (q (w 0xd141a385130632 0x1fdc40588f9146a 0x19dc33d462f8ee2 0x1160228bb88d83) (w 0x21ca3bdc4a112e5 0x534475478b9352 0x1d2c1a2414d83ba 0xe84657474b8652)) (q (w 0xd141a38a5b04e6 0x3d7c1b189c88743 0x157c62e8a468f2f 0x3d7c1b18e0a8f37) (w 0x1e7c14387968f3f 0x1eae5148b768f3f 0x1eec74e82bf0e2d 0x20e5fb8082857f))) (q (q (w 0x103c1fd83d70a19 0xfee1208afa87af 0x17842ef81ef0741 0xb0413c83428f67) (w 0x326c3d442798c1e 0x18140d18afd10ce 0x385c4e48e0b17d2 0x11442e2460f8f4a)) (q (w 0xc640c782328b8b 0x369c47c8857062e 0x1f062618e368f7f 0x55620081550b39) (w 0x132a3e1c8eb0159 0x86e10d821d0346 0x1f1610f85ef125d 0x2b2231c4630679)))) (q (q (q (w 0x38445947c7966e 0x1b436747c98a06 0x1f3611e80ac8f97 0x2f45c38165173d) (w 0xe2e1c58f4a8f9f 0x1b2232ec49f0cb9 0x10610585010082 0x140c24d84190939)) (q (w 0x1462988ea8833 0xacc1b28ae88937 0x2f4028829d0926 0x23c44b844938a06) (w 0x2e0435d8a62893b 0x19ac32387b709ca 0x18143058607101e 0x12bc25987f30eda))) (q (q (w 0x139435d450189c2 0x2f451647d5828a 0x1f54126829b0c02 0x1db4280862d032e) (w 0x12bc259849f0fe6 0xc5425387e70a06 0x17c4405450183d2 0x87c316854b0bb2)) (q (w 0x118c22f45d9881a 0x200c33585bf14d6 0x1edc29986471a6e 0xa745c085f7017a) (w 0x1f9c281851510ae 0x203c3118605094e 0x1674401445f8c0e 0x103c11987d902ca)))))))) (q (q (q (q (q (q (w 0x117c0c78757083a 0x188c30582a11016 0x7a4280850d0bb2 0x3b4c3f38343062a) (w 0x1fcc3b684a7095e 0x8ce24f8621051e 0xa8600d801d18a1 0x5ac16781e50c79)) (q (w 0x3c820f2c503002e 0x14140fa4195832a 0x363c22fc5d10a06 0x177c55285da88c7) (w 0x19b42d085fd0a26 0x2bac19c86d918da 0x13a4272870d0d76 0x316c33984450a1a))) (q (q (w 0x1c7425284a10e3e 0x118c302850308be 0x363a22fc5031d52 0x18446238d73082e) (w 0x140c63084990e3a 0x35dc02e4463893e 0x19b467286610676 0x1ac2e0871508c6)) (q (w 0x184c339845f1db2 0x1762818ea918c2 0x127c63085c50121 0x184c02e8d610a06) (w 0x1762818ea918c2 0xdb429a801f1b59 0x1fc38d83bb12e6 0x1c3c38f81050a0a)))) (q (q (q (w 0x1c7413a84a50942 0x28c4187433b8a06 0x3b8423288db0cd2 0x9d408084d90676) (w 0x13fc31e8ea90ce6 0x318402e86390a96 0x140c38e8445093e 0x3d442d48d608677)) (q (w 0xcea22fc4ff0ce6 0x3aa402e845f09c2 0x17624f850318c2 0x2e0c21982cf1375) (w 0x175c76f8e4b1cd6 0x1c6c0fa85171476 0x103477085050246 0x127c3398af50886))) (q (q (w 0x11144b883b718c2 0x17427382750202 0x36b2091c5030e3a 0x1fc38d83bb0cce) (w 0x1284387871f0a0a 0x1c54281871d094a 0x111402e89710246 0x3c0202ec5030e3a)) (q (w 0x8dc05640f981f2 0x8de0e280ac8247 0x18f4578888f19c1 0x3a84576825d117a) (w 0x5ac00b81e5059e 0x295c77141e58a06 0x1b7c0d785eb1572 0x3b7c35185131d1e))))) (q (q (q (q (w 0x1fc03d8f1d0776 0x19cc75485050d22 0x12c425a8c61093e 0x140c3f0816b002e) (w 0x3b8a03dc05d0952 0x285c0808d970e96 0x1f843af816b01f2 0x3e63268503002e)) (q (w 0xc2c0d6c1ad0159 0x3e401287d103ea 0x1ec2738af5163a 0x1d7c0b5876103be) (w 0x31840f280170fc2 0x1742548503093e 0x12a400b816b08a2 0x1742818c61093e))) (q (q (w 0x1ee71080ac80bb 0xd3207cc31d1b91 0x25e41a3834303d2 0x25341b388070592) (w 0xec471a41e5934e 0xb2450887ec8677 0x19cc3f589a90a16 0x7e40f243678a06)) (q (w 0x1fc28286730676 0x1e620f2c05d06ce 0xc6479641f383e6 0xd9e23f80ac8677) (w 0x1744a6807f0e45 0x141438d85030e3a 0x3c6a0f2c1e50763 0x3adc7054443863a)))) (q (q (q (w 0x1ae4000445199ba 0x143c4d383970ece 0x33ac28543978a16 0x117e281816b15de) (w 0x2ec231c12917fd 0x3a5c7be850b08cb 0x2f4156847d04fa 0x54c0a78673132e)) (q (w 0x140c22f81e5059e 0x2d14156427d80ba 0x142c05e87df09c2 0x9f433989971352) (w 0x1740f282cf08be 0x117e32f81f284fb 0x1fc02e827d002e 0x39443b0427d8a06))) (q (q (w 0x138420686c51c4e 0x143c52d87ed0dfe 0x1a444d48f7d0a16 0x79402e850302d6) (w 0x75c2338cbc88fb 0x296c4d48703081a 0x25340258f7d0a1e 0x11f402e8503134e)) (q (w 0xdcc7a081f288cf 0x92c5aa8aeb08da 0x9e42898a430fb2 0x19dc374803f04e2) (w 0x13a400086bb0e72 0x138472984e309ca 0x2f405f80c106d6 0x265c4d3850b1352)))))) (q (q (q (w 0x119c3ad87d7088a 0x188402e857108fa 0x140c03f851703ca 0x2b2000c50504fa) (w 0x272c056405d9682 0x600083b08183 0x332a0f0c33f03c1 0xb741a241e59382)) (q (w 0x3c344d487bc84f3 0x5ac10b800084fb 0x1fc28b80310a06 0xa042a286b686d7) (w 0x86462f82ad1046 0x10dc61b82d501aa 0x145c01886730002 0x5ac4a684dc8433))) (q (q (w 0x394c28543b18a06 0x24428b80310762 0x8661b5807f0432 0xa5c1b5c0d509f5) (w 0x86414bc001086e 0x421b8673186e 0x31c210cc07f0a2e 0x406a8d6517c2)) (w 0x763 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1826968),(1,1769933346462318598),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(10,136127736052550021139351646821938815442958),(11,14362787926),(18,136903090692231),(19,36890458415883496521294012752573137040),(20,75264671999860084890083478),(23,963884132261617799),(24,1139543212648317134),(25,1053944579668435079),(28,1121499123834839191),(32,17115838832783799473107897694283849746),(34,2515283741154743727621145616498722),(35,32989308665867),(37,8634112177020274851942),(40,14161666199),(41,16846266539),(44,9150517408498885935224),(45,9150666050929243381894),(46,132502762373166),(47,8191291231262745960587),(48,824241198335139854),(51,1040449174217523246),(52,2170472873465177121375744549994513),(53,139104395567159),(54,16107331696),(56,9150666050928169631791),(57,76170960414560258783420442),(60,3793263735438554786575352534868118),(61,1121523314097201198),(62,117112015798416),(63,1892575),(65,8855495625552797491373),(72,14966767705),(74,563012083009773610),(75,134700644655253),(76,5132066189152294008878099034480790),(77,927843788289327160),(78,9224371939338695688339),(79,118761685827734),(80,579425458335458254081504100399),(83,138004615774379),(84,16980435131),(85,481930244065239087),(86,1425454),(87,1116978477548585019),(88,544997684500291622),(89,75566497648920365718945964),(90,2434168959531839468935591106019362),(91,1116994972639232082),(93,138548129538064),(96,1121528812326428718),(100,9298276019117168394327),(103,100617461899411),(104,9150666051479267893455),(108,837770147750158471),(109,101167351947411),(113,69521425950597086451187859),(117,968376186748395655),(120,76473450479735695975235728),(121,9335174029561080242357),(122,114906549289008),(124,68723436609561),(125,1135039055814598703),(127,1139548152799100984),(135,9187320822454533054599),(140,16617216149372794319487497537677664282),(141,76473745654644329338511513),(143,2048231),(144,10994750418568285085706),(145,132503030833198),(150,8634112140176970268700),(152,80273610948643),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,124804368777350),(161,594281042218956349055420571695),(162,14905419600110310195234),(163,92918531571846),(164,95117554827398),(165,99515601338502),(166,579425458483194356601214550150),(168,1080966169043075119),(170,127008023109785),(171,1135043459901522009),(172,194620672491619),(181,14362820694),(182,88859811129698100147765288),(183,1121498574078992553),(186,1712253),(187,1035930730847658123),(188,1121523313157791913),(191,138548129431568),(192,569514684465960249142689521678),(193,819750800968704134),(194,58829375660058),(195,1035923583082487942),(196,1035927981128999046),(197,76171219020307546051502214),(200,136349911539792),(201,1121523315976560841),(202,31339235852329),(205,837770147750133895),(207,9261387039519393898649),(210,9298276019117369794647),(211,1135033560404377661),(212,569517707998417786829486104726),(213,118211393020039),(214,8892172917275247042606),(216,960671695807917995167299452962),(222,481939041500487691),(223,136903359135890),(224,1067475171706265802),(225,10994736881380184383498),(230,13960339531),(234,9335137998015013806219),(235,1080986513632329815),(236,8389533755),(237,1053937981860438154),(238,1053944578930204810),(240,32040223834346132827676718),(242,74962256293718160636829871),(243,66528037494839),(245,819741454247182390),(249,8486430115491096485942),(250,8855401038960740999249),(252,126449676312611),(253,5838675990),(254,8670902070828909019303),(255,68727060791355),(256,131951059468335),(260,1121528814205984817),(265,70730646787499306342891567),(266,508961737433956381),(267,1135043459364888663),(268,132506923557070),(269,101716906598566),(281,8633621220331071406135),(283,102815948431406),(284,614090803521227685334101713071),(290,9187564043225642967215),(291,136903694680169),(296,68724443275293),(297,58829711204378),(300,481917598875992083),(301,1035949972367917177),(303,968375087236817043),(304,76171514199764864320848078),(306,100067639189650),(307,102266662445202),(308,8634112156669644849190),(309,1121523864993980569),(310,1117010365869129841),(311,1121499123834781831),(312,13724936103170975367250),(314,6174728218),(315,8634004068080705519642),(316,168799994562910239596341085287648025968674),(318,1135043459902029882),(321,9187564034427402395801),(324,1080966727188471920),(325,132505044328583),(326,14563860567),(328,14564114486),(329,1135043459901997208),(330,2150183024433192946639856491315210),(331,8670987650768647446700),(336,58830784421895),(337,8634076139426088870054),(340,131953543487632),(341,34155844131274918505881634),(350,13282196227155414196269),(351,9150422813661297328183),(354,3154452505),(366,168799994562910239596414903790239901614114),(367,7584186385),(368,3758481425),(372,138554571948111),(374,36573695806531873154482182),(379,13355376662),(381,53882311598165),(383,102265051086906),(385,14757953771298709995570),(387,1080977172749549626),(389,30226060310142397576396825),(392,9335174030109829619916),(399,68726657867805),(405,2515266397298923014271456770277404),(406,69520835506133846121111594),(409,72542412189929220768891024),(410,1035927981262946350),(413,138851822291063284518041120235633787617314),(414,14228750536),(416,62126433959983),(420,16846184635),(421,8523413693231168676015),(422,2454448891441507397899174430474274),(423,1121531011081502901),(424,6174662733),(425,1135025313731919996),(426,1805998431794724936),(429,138555176919241),(431,119311441690777),(432,9298280541963484373208),(433,136903762043084),(435,129205166882862),(437,842273747377684633),(440,75264192600716640590872729),(441,47834259185689),(442,247614002861602096447494873094),(443,76473782584192613549408465),(444,14352026303791855362054),(446,8486502190685306970251),(447,66528037437487),(448,9187519002281500024982),(453,1040449721490096263),(454,1837523629521952844),(459,459422143479472206),(463,9298122851646505082897),(464,297139765457171045324903776290),(465,9335178530960275210428),(466,8560329705974331482318),(467,68727261855773),(469,963870381386031127),(470,463924643528056905),(472,72544220150995727934652555),(473,9187564043224904753297),(474,14429937839),(476,2028471244114283703351585555103767),(477,1035945572240769113),(479,138548868112445),(482,262473514573408822846990909450),(486,914299451417124962),(490,58830449418317),(491,5302231054),(495,136351656902713),(497,122059683897542),(499,481917599413035034),(500,9334980329137169162291),(501,32439284350987),(502,136903761952921),(503,14430101639),(508,91816402411590),(509,1085494517749325969),(510,247614305093066008950760161294),(511,4612163454967430438958),(512,127008023109782),(513,76473745654659174557671600),(516,98968060395688),(520,11812552750),(524,118211393142934),(530,1135020365459718232),(532,116562259992721),(533,132505379938511),(536,837768498012176429),(537,842273747646120104),(538,5838921753),(539,14966702233),(542,247614305056154502556540813318),(543,128105185665196),(545,1040432127626059835),(547,1085464275340427320),(548,623997044324473763018292191376),(550,138555109081176),(551,25841341964302),(552,616566985868110800645122334872),(554,1135039061318402192),(555,626473226634521953468650070161),(558,1053969871657164975),(559,8486430115491096485913),(561,16912621661),(562,16912195600),(564,74961592165889465115672726),(566,98967590625448),(568,75264524660127114047447193),(570,75263749811297729922900116),(572,6752256010983238492186),(573,460569009612024922586586726546),(576,9335178530960275210301),(579,76473708761179823164465352),(580,1085496714893582504),(581,1121498023584948377),(582,9187564043219535364155),(583,132505379938449),(585,616559429491410846713211445286),(586,118761685926038),(588,1139547611097399374),(589,75868729229940206278664327),(590,2535563673971032216321502497800219),(593,1080977172481114166),(597,481941790816600143),(598,98967791960232),(604,297135835857889432578000748568),(606,616564870211069025041126121676),(608,1126002723260850315),(610,1139513522344231051),(611,114363102052491),(613,98967926169768),(614,819754099772031030),(616,9335174030111171772494),(629,1058472368484507787),(630,98967590600871),(631,1837523629790265373),(633,136349173612572),(635,7584022601),(636,69823804979456633566838958),(637,6899906538517992513686),(638,16913244316),(644,1085495068377948360),(650,1917155),(651,1884387),(652,76473782579670868758519963),(653,1085466478256726191),(658,9187564045425069121741),(659,2028456387322359838346022978994186),(660,9298280541963484373192),(661,9335137998015416565948),(663,9187564043223227007144),(669,75264524642103368145567896),(670,9150670557824788332719),(674,1777789),(682,544992186337779753),(684,8120926233),(685,1117005963124670542),(686,13282196226605859799080),(688,55314887182995331025617034),(692,47833453879321),(694,100065692770390),(695,1116979029653635192),(696,1753189),(697,1117020816129196200),(698,1139543212648005808),(700,138554572406872),(702,122056328003723),(703,9298239994718128832599),(710,68727597391901),(716,131951932342296),(718,127008090284239),(719,69823657405504043890573414),(726,113811735658643),(727,2535588436399407120580972234022984),(728,37480722275694266527842348),(729,1121523315238363340),(731,1121528813870309583),(733,58830784905258),(734,1117024661197946928),(737,136903627784345),(739,1058459724167897239),(740,1139543212647456823),(741,19940691821695221934719340174572306466),(742,20605062326672777517428756394535043100),(743,1135039063399170220),(747,1121528812863619241),(753,37480722140563735369343010),(754,8855256896283062222895),(755,72845971923012668978757807),(762,76171181730478439482744879),(764,8389091357),(772,122058072891539),(774,8389263389),(775,616563963000015300279711612982),(778,30226060323653195787345942),(779,3959767069),(780,1117024661197520943),(781,9224489064268377325748),(782,9150666037732418633775),(783,138554908508340),(788,1135035759427666013),(789,1135009372893020214),(791,72544182757564033626726448),(792,14315155341340563939407),(793,76471457997162163891142791),(794,1080966175620202552),(807,132502896582791),(808,75264229494193790611750966),(810,614088988508725332521232252955),(811,623986462939549733805560610831),(814,118207567044679),(815,48384350543897),(816,1139543211641364653),(817,927825094242844729),(818,837755302799138840),(823,1139539913509257386),(827,1751918947952836614),(828,8486502190685307355270),(829,14315123789751604543522),(830,1823976541990764550),(831,264949393471234821048244518918),(832,15089887040847405711394),(833,824241198402494478),(834,463919145969901590),(836,3350799),(837,3186967),(838,1080992560946405475),(839,131951865233496),(841,8523413693778843852855),(842,14794739135668052885538),(843,9298239938636793921565),(844,30226060341667594967990297),(845,824241199207899165),(846,10884029392041627942946),(847,1548344),(848,20605488386034727095325727131915911240),(850,127008090284167),(852,3350827),(853,9335174029561080512725),(854,11140472878),(855,614054529363309102598229131288),(856,3350841),(857,6789090952341407989849),(858,1080981568783319152),(859,1121530462130856089),(861,1824012830304206920),(862,1837523629186318408),(863,80273610948709),(864,247603725516224686323537100806),(865,1035908187906162790),(867,15089945614031377539106),(868,255045873156951779398740230154),(869,75262495293066586417733690),(870,9187564032779745624237),(871,1080944184179867760),(872,702641815480746012),(873,9150621010532305682566),(875,12416163899),(877,20605468101148336560030340228317544482),(878,94018781536390),(882,1116972981198831736),(886,163354147403327258089220857231943164805154),(887,549710062648836114465542234251),(888,623996742093032377856596476104),(891,8191286710067577102475),(896,1824026575273435208),(904,16616587303057544092882480982233595910),(905,170157800676606225126056659271741363052578),(908,1823990286959992838),(912,1837523629521862681),(919,68723436568605),(920,126458401448087),(923,1837537374155505743),(927,224307083599897),(933,563004931284639770),(934,1040453574143377615),(936,819735405792378934),(938,837749804301860922),(940,37782621630646255477915682),(942,927821796849270862),(945,72544035498902454085812246),(946,1139543212648317130),(949,3959881757),(951,1121528812863414441),(953,623994324020014200917109104779),(955,69521425950597084236365958),(957,2028461339989211340075044584964102),(958,16443531346),(959,136903627759817),(960,1080963975791476790),(961,75264524664630714949877933),(962,9298276034512546087018),(963,13960339654),(964,70730646769464014830690320),(965,1134987379708313688),(966,9335178537559492624589),(967,1121523315305160857),(968,136353804386396),(969,9187564043223428407471),(971,9187577559523090161840),(973,9298280541963484070064),(975,9187564043225575891120),(981,1040432131384664214),(983,113259965956124),(985,297139765346391501691716763682),(991,2454448890835974500371092287537168),(992,1139547609352282265),(993,1053944578527281198),(994,1062963870932803631),(995,132502560841774),(996,118761685950611),(997,131950657454192),(998,132503030603822),(999,7932780071112055119919),(1016,136347495137296),(1024,16980361403),(1035,13429788191944845393964),(1036,1777756),(1039,824256598410469415),(1041,8670974130622171545768),(1042,1117019161626460249),(1043,1117024659184681049),(1044,999912930488696977),(1046,131957033328807),(1047,8486326530506415587462),(1050,1121499123901980838),(1052,129205167055014),(1053,2515288693821595278891962281033762),(1054,463901001410535466),(1055,7583760431),(1056,131951865233501),(1057,1080949679992578107),(1058,7584022545),(1059,481917598943272974),(1060,8120885328),(1061,1117010367814959162),(1062,9187577528178417647654),(1063,544997683292143633),(1064,66528037437488),(1065,7637848342013284106256),(1066,14429905050),(1067,66524144877606),(1068,9261351006325603614859),(1069,68723436617776),(1070,109962371203209),(1071,118211393167510),(1074,1139543212648366288),(1075,1121528814205984944),(1077,1044962122311065775),(1080,963850593868234838),(1081,1134987379708313724),(1082,837755852756664378),(1086,129204361732241),(1089,1040432131183337622),(1091,1117010367546597430),(1096,824241204979908742),(1097,122058341269643),(1098,13892796566),(1099,32989308706842),(1102,1085494517078286505),(1103,127005875364010),(1105,138550948626493),(1106,8389001245),(1107,1035930179346415677),(1109,1135035759427665981),(1110,671779),(1111,131951059501103),(1112,102816149790859),(1114,999917329071677587),(1118,102816686727315),(1119,1135039057962139695),(1120,15704121379),(1121,8855437073808765796496),(1122,9335178522162370076818),(1124,131955691233424),(1127,1116994974383554617),(1128,68727597662268),(1129,102265051635847),(1130,833263249520951440),(1134,1135044010866049236),(1139,999913480378310791),(1140,68727597580338),(1142,32439351566358),(1143,136349642858551),(1146,463924642386993199),(1147,1126029114626760843),(1148,8120623152),(1149,1139543212648317098),(1152,58829241442318),(1155,1139548159443697781),(1156,9335178504566089375769),(1158,12685009069),(1159,11745444009),(1161,1053944579131490459),(1163,1085489569880154247),(1164,75566497644411818020651146),(1166,103916131229862),(1167,130299309342794),(1168,1040449725517127863),(1172,2048207),(1173,8120508433),(1174,1116978477548396571),(1175,131951059410991),(1177,113810661916807),(1178,69521425950599287017750662),(1180,127008023109834),(1184,9150670557827942711496),(1185,1139513522277163178),(1186,1085496714558021798),(1188,8389558331),(1189,136351858401432),(1190,56630755123279),(1192,136903694032953),(1194,9187577558973267247304),(1195,75264487681039784630943883),(1196,129204361674891),(1198,66523607801873),(1199,968374534997622918),(1200,968365739173101703),(1204,119310837670039),(1206,623997044287575754777094971572),(1207,68727597629496),(1208,8389279818),(1210,127007620407462),(1211,8389066781),(1212,66528037503032),(1213,9335174032310597722319),(1215,563012083009732682),(1216,119310904410265),(1217,1121515067826962569),(1218,1121528813870252208),(1219,1085481867526471705),(1224,1040449725517127830),(1225,8389214234),(1227,5906292758),(1228,9335178530411660304589),(1230,62129655578703),(1231,1085494518957400233),(1232,8120819785),(1233,1035925232752582790),(1234,8389328925),(1235,5906292806),(1236,1024088),(1237,837770698042949779),(1238,6174728266),(1239,1116994972370288697),(1240,999917878962176135),(1242,69521425955105635693084872),(1244,1058448728984338571),(1245,8486331036855090659496),(1247,1121523315976634537),(1249,1121523315976364201),(1251,1040455772629491847),(1252,1121530463808970968),(1254,9187523502576551821372),(1256,55617339480852336189235242),(1257,1548336),(1259,5839126553),(1261,508963388580814922),(1262,122060355002569),(1264,1121528814205984976),(1265,8120664089),(1266,109406776320014),(1267,3691380761),(1268,1121496924475826326),(1269,13960339658),(1270,13893189830),(1271,14429667478),(1273,139100771729565),(1274,123617277286604794686144546),(1275,68726724976669),(1281,1450044),(1282,1121528813869301820),(1283,102266863665287),(1285,129206576603275),(1286,1121523865060548665),(1287,9224218816401273946282),(1289,75264524642109967228846253),(1290,69521425946094587946270859),(1292,118761685926086),(1293,122056126701703),(1294,2028456387322359833842423351623686),(1296,16442474578),(1299,563012083009781840),(1306,8389091376),(1307,32439284351002),(1309,58830046773327),(1313,7785340978),(1316,2048215),(1318,68723436544017),(1322,1085497266461343889),(1324,1139544862318485724),(1325,7584022607),(1326,8855491099951259574315),(1328,999917878961135687),(1331,1121523315976626377),(1335,15772401851),(1337,62125561430054),(1338,132506990485703),(1342,51132592922694),(1344,16980467934),(1346,58830449516621),(1347,13318999609771288756258),(1348,3959816237),(1349,127008761258150),(1350,76473192009122789901680778),(1353,9187564044324550647983),(1354,9224214310052061986962),(1355,1040432681274695833),(1357,463919145969926223),(1360,16443400242),(1361,999913480378474635),(1363,1515580),(1364,1712220),(1365,999917878962151559),(1366,8560329705972183711912),(1367,837770147146154130),(1368,127006076756103),(1371,1515568),(1375,837770698043064486),(1376,8560329705974532849870),(1379,1135044011470029001),(1381,1121523865061089449),(1382,8389091384),(1383,5503410205),(1384,1139547610493149365),(1385,901257829432726517331750387754),(1387,1139547609687875765),(1390,950361788238839958),(1391,8523413637699253952583),(1392,7584055375),(1393,102814740168732),(1394,75566534713553545852207242),(1401,1053964372488536235),(1402,1024080),(1406,9335174030110903435433),(1408,9187564044322335940742),(1411,579425459811504062690443485318),(1412,1121515068766748853),(1415,1116992773280178230),(1418,75264635363109005356892328),(1420,1116992771535577142),(1421,8389599285),(1424,13429788193594314203180),(1425,720925),(1426,3959857177),(1427,14905419600110645796898),(1428,1058467972115964049),(1430,3959816221),(1433,12416065583),(1439,2213875032013178019887),(1440,132502896615594),(1441,1035927981598785670),(1443,109413152407687),(1445,1139540463869198524),(1446,132502896558225),(1448,8892389111500186714283),(1449,842273196279382070),(1450,8670987650768647307402),(1455,100617126207534),(1457,1121523865061097589),(1458,134702389682322),(1459,9150670557827942441133),(1460,1139544862318485692),(1461,75564763632450092297044119),(1462,98416425255046),(1463,70730646787499311108415622),(1464,65289853396423623583121544),(1466,9224214310052397531275),(1467,1040432681274695830),(1468,96217066455174),(1471,8523413684433464967302),(1472,32439351566374),(1474,999899734335611001),(1476,1040455773166624934),(1477,75264635363109004216041653),(1478,69823804979453883109982342),(1479,69520097640890996886749318),(1481,9335178535358522949788),(1482,63777513365559),(1483,9335137998015349202993),(1484,62126098341913),(1485,8855437076007789084816),(1487,30239120105494),(1488,72544146395566073649102998),(1489,9187577545776375971992),(1490,76171182131347188388020378),(1493,100615448510550),(1494,76473192009125538680750227),(1495,963870386017198219),(1496,999899732926087254),(1497,101167352037514),(1498,9298244509317570617545),(1499,1121528813870399654),(1500,59380809392170),(1502,1058470169796796589),(1503,1035947225669755014),(1504,69521130482871455388450832),(1507,508963388580814862),(1510,68723436568618),(1511,837768498281513018),(1513,56826413423925238221193362),(1514,842269349062525062),(1518,14429667475),(1519,122058341294227),(1523,118211594363033),(1524,9187523502580377649304),(1525,8523413693231168536710),(1526,8560329705972183736494),(1528,8486502194534135013582),(1529,837765749569536138),(1530,9335169526511208620205),(1533,76473708761182573218447534),(1534,100065826226204),(1535,16912711773),(1538,1116978479696125980),(1539,1085468127255675049),(1540,16980467927),(1541,8855364976076176875535),(1542,102265051127866),(1543,1139543212648366256),(1544,58829241442374),(1545,64986515114354248252702858),(1546,8670987641421523443850),(1547,7932942225992777425031),(1548,14429667463),(1549,824258249557745814),(1550,58830785011762),(1552,56826413423925238221193367),(1553,1053968768856514614),(1554,999901933358858395),(1557,110016271317445334075301931),(1560,76473782561672416254722220),(1561,127005405601927),(1564,9187577558973266985127),(1565,76171514195260712118812839),(1568,544997684567400496),(1570,58830046748698),(1572,69521425955103986492752072),(1573,486447590205251631),(1574,1121523315976298665),(1576,58830784872486),(1579,828762946549137542),(1580,136349643120727),(1584,136353804386393),(1586,963883580156223566),(1588,43433863757841),(1589,70428415494743934782554318),(1591,16443400338),(1592,129204428857483),(1594,76473450479738993235148974),(1595,576949579732933302139034615942),(1598,623997044324487282064853745838),(1600,9187478466036227449016),(1602,1044952773643403353),(1603,11408908334),(1604,113260167569496),(1606,1080977172481056822),(1608,119311374590104),(1609,1121528814205788361),(1611,128656753606794),(1612,463918595676954641),(1614,8191300226913437425753),(1615,58830852251686),(1618,927827294809628700),(1623,297137347494716231541116469282),(1624,968354193495605302),(1627,69520097645399546329940136),(1632,8634112172071934607410),(1633,8634112172072002207878),(1638,100616790794378),(1639,1080925487246991384),(1641,1116992773615460380),(1642,76473450479738993033724076),(1643,9335178537559492362413),(1645,1116993322700849286),(1646,1121530463808970936),(1647,2089335803783557237004478867128326),(1648,828762948495360138),(1649,100617059229834),(1652,1121523862846480534),(1655,1116991675178483832),(1657,8671005664617938149515),(1658,932346290217803914),(1661,58830449401898),(1662,8486470663288824971398),(1664,9150688564528863936662),(1667,626468388938715869480406302854),(1670,8121000024),(1674,124806650757288),(1675,563013732679901244),(1678,138554908500148),(1683,1080966725309087856),(1685,76171514195260712118722727),(1686,6863013036624933109894),(1690,8892267487367984668808),(1691,1139544861982556347),(1692,1135024764311765072),(1696,9224218816401475289258),(1697,136903225057464),(1701,32438747373585),(1702,7583932464),(1705,7583948829),(1706,138548666359888),(1707,1135044010865787060),(1708,1040449723772100783),(1711,100615448510488),(1713,1053941280395296874),(1714,824254950418882710),(1716,927840490828922958),(1717,8486430115490425069607),(1719,75264524642109965081100456),(1721,684626314170916880),(1722,8633913996085943459883),(1724,702641815480746077),(1725,8633913992795529773191),(1726,1035926881885814886),(1727,463903200970727471),(1728,130305751867434),(1729,9150620988537844391975),(1730,7583793199),(1731,391845606865551379),(1732,138555109081181),(1733,563012083009585199),(1736,9298122867041077223446),(1738,1080949679992561712),(1741,68727060914193),(1744,66524144853009),(1746,16949685320931284596141119062757670946),(1747,8120664119),(1749,563012083009732650),(1750,56630687948822),(1753,8389533713),(1754,66528037232687),(1759,13724936103170975105074),(1760,8389599319),(1761,623997346519053198424234623148),(1763,76171550850030591093735578),(1764,4026982425),(1766,132506990280796),(1767,127005338452103),(1769,655389),(1771,68727060521007),(1772,1126029113486319786),(1775,481918149437308975),(1779,20605468086292753856943703840346406946),(1780,129204428857517),(1782,16711131195),(1783,463918595676708878),(1788,11812519982),(1789,1117024661197946937),(1792,75264524642109967430238414),(1794,1135020366264647741),(1796,1121528813870096557),(1797,1121528813870317752),(1798,8120926295),(1800,1116971878398484496),(1801,1116992772810154000),(1802,9298276019117369720919),(1805,131955220938833),(1806,1035907085978181711),(1807,1117024655157944337),(1809,1117024662808625240),(1812,1121528812259319953),(1813,68727597391927),(1814,102816082665617),(1817,100617059377297),(1819,1139547609419391129),(1820,630810),(1822,463901001410535438),(1826,14564253783),(1827,9150666037730405367855),(1828,3948067150369521066031),(1831,131951865233488),(1833,138552290287694),(1834,1116992772810178607),(1841,5838708762),(1844,76171182126832588677775408),(1846,1117005969499996217),(1848,8855473096552094556231),(1849,463901001343385614),(1852,9298280511173198815356),(1854,6577381426),(1856,124800408707127),(1858,594245071879327059109264850984),(1859,138554169442397),(1861,102265117949968),(1862,481942341645951023),(1863,58830784946218),(1865,9150639005135377129515),(1866,8855491099955487432747),(1868,1080966170586767418),(1869,1117005967486820430),(1870,1116994972370542650),(1871,1135043459364880528),(1872,1139547609419407541),(1874,1135043455740772441),(1876,1135024764043100249),(1877,118209782366265),(1878,1117024662808887388),(1880,9298240005716868702286),(1882,136351656902704),(1884,569519521387309359251695526038),(1885,8486322008206566809616),(1890,9298212957725321977899),(1891,74961592138866218084008086),(1892,544997684231733304),(1894,8634112168222034092202),(1895,1035937327380496551),(1899,1040455773166362759),(1900,1080981568514555993),(1901,1080949682140225564),(1902,1080985969648336977),(1903,1053959970750283865),(1904,963872585039945786),(1906,1040432681274458250),(1907,9150512881256066572303),(1909,85771571404816),(1911,7895864064968579842074),(1912,7895909105363168837658),(1913,927827290380279867),(1914,1139543210835968173),(1915,8855473083357954695207),(1916,72544035606954758604447761),(1917,8633778821027248619567),(1919,1035913683047768091),(1920,842273747645841542),(1921,2109625644654627951987072470450248),(1922,837770147750289561),(1924,9150548929847785488473),(1925,1117024663345430617),(1926,1117010367815032890),(1928,11745443896),(1930,9298280541963484332243),(1934,647245),(1937,9335174030110903435477),(1938,1121528813870252205),(1939,8634004010904221769771),(1940,9187564045425672847533),(1942,16949685328359529442341665865445228578),(1943,109407313256470),(1944,963883577740214322),(1945,481917599077490714),(1946,68727060422685),(1949,6899911046515867697290),(1957,118210788769938),(1958,5839077402),(1959,113260167823448),(1961,7584055313),(1962,56631425966121),(1963,121509860958346),(1965,7933036814229268684846),(1966,132503701938349),(1967,1121528813870227632),(1969,96768433111086),(1972,616567892525618061064776859854),(1973,136349642883127),(1975,1053968769124950074),(1976,76473782584190414391574709),(1977,3948067134974747607087),(1978,75264524664630714949877934),(1980,1058467972115906699),(1982,5906227217),(1983,113811735658631),(1984,9335178522162168692904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2511220 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c1d8813d16a9 0x406a8d651046 0x1fc28b808301b2 0x394a041c001086e) (w 0x142c79884e1120e 0xc54281867314b6 0x2d5412a81af05de 0x13ac18381f303ae)) (q (w 0x421b80830122 0x5ac03f82190a2e 0x2ef414b40838a06 0x145c00084370106) (w 0x3c14000408380fe 0x20e2828082819f 0x203460d824b1839 0x140c0b584a71e12))) (q (q (w 0x75e0008437019e 0x394c6b48f811835 0x19cc285894d09c2 0xa435b42198002) (w 0x5ac10c849f03ae 0x140c06a8437019e 0x7dc5a040298002 0x33e000843716ce)) (q (w 0x290c1b686051099 0x2afc125815b1982 0x54c06782d513d2 0x5ac02580d50052) (w 0x1fc04185030002 0xdac21b40cf8a0a 0x421b8f5d0002 0xfa472940cf819e)))) (q (q (q (w 0x142c7a7894d1982 0x12c04881f30256 0x5c041807f0002 0x141428180cf0123) (w 0x1f5c52d8804819f 0x20341de89da83af 0x129c78587dd03e7 0x2afc04c896c83ef)) (q (w 0x127c0fb82d513d2 0x140c0b5804b0002 0x8660958e1a83ef 0x54c0fb82978a1e) (w 0x12c00080d50052 0xacc78840298a06 0x427d81c51e76 0xa427d81530982))) (q (q (w 0x421b867301aa 0x1414041807f019e 0x628285030122 0x1212014cdd707fd) (w 0x86c5bb404b887a 0x20440f9880680ff 0xb5454b40838fba 0x2b8470687dc8123)) (q (w 0x5b634e816c819f 0x7161088a5d041d 0x1fa0f9cd0d0ff5 0x1daa03fc17d0f56) (w 0x53c12141f78592 0x15d45b484570c36 0x8462da864519ae 0xce41a28b9719dd))))) (q (q (q (q (w 0x8461088315066e 0x225a10dc2550f7d 0x90e3d38815063a 0x37606e8add1939) (w 0x1ef219bc0011501 0xce63dd88cf12de 0x43ee80dd1d35 0xdae09d8b8881bb)) (q (w 0xec6118842310a1 0xfa624f859d1e19 0x127c253859d02d5 0x1eec4678978886f) (w 0x178222bc3e9087b 0x30421d0c4150742 0x14842ee446794c2 0x6e4796447d8a3e))) (q (q (w 0x103c278850c88ff 0x1a043908736881f 0x2342160c40f0582 0x1ef439a88a309ea) (w 0x12d633e86a68963 0x20543fd857707fd 0x315c06c871a8983 0x36615982c91356)) (q (w 0x1f7425380dd02d5 0x25e44ac80d881bb 0x1f743ed817d01ba 0x37620a837e81b3) (w 0x5b20f2c1e50159 0x137618c8317045e 0x1eea278ca890741 0x33c40844f59c1a)))) (q (q (q (w 0x124456e44fb9c1a 0x1de43ff821a89ff 0x3743dc421b8f52 0x2b7c53e40dd8f5a) (w 0x14844ce43e187c2 0x13746d345018a3e 0x1af4257873689bb 0xbba281c40f1342)) (q (w 0x115c3dc4505836a 0x5f44d58c5688af 0x4cc53987708b53 0x14f629e80ac8b8b) (w 0x2b22eccdd70fbd 0x2943bb419b8336 0x449a80010da6 0x40412987dc8bb7))) (q (q (w 0x94e00086d304b6 0x1a0435d84ef06a1 0x5aa1a8c321028a 0x102c20683871092) (w 0x245c24383d1080e 0x96a1c3c001000a 0x2662203c0010356 0x411c45eb8c8a)) (q (w 0x268425786a08473 0x140420a8a5b15c2 0x2b400082a28a03 0x1fbc3b4847e8547) (w 0x36d426e447f9006 0x1e8412a88f90576 0x137640287ef0ed2 0x114c2598a8506e9)))))) (q (q (q (q (q (w 0x10a428788490a1a 0x1c2a1bac3f1081a 0x12cc2d745f1873e 0x139c57a89a9095e) (w 0xb9c56985808b5f 0x1a0437186eb1b7e 0x16022fbc3170632 0x327a0dac1b503da)) (q (w 0xd1c2fb8197031e 0x20ea0f6c5130686 0xcfc62085e103de 0x16062a682c3058e) (w 0x1c9c38f870f0e46 0xe6435e461b8592 0x18b635d86e08c47 0xf541ce8b21095e))) (q (q (w 0x20fa1eac50d0a16 0x19a66c286678b02 0x212448b840d1281 0x2502339c00104b6) (w 0xe1c12d43a98752 0x6143cc46918002 0xea443241858f46 0xcc05643a98b6a)) (q (w 0xc546a1852a8067 0x87c1a383450566 0x123a34ec865181e 0x191443283770c22) (w 0x91446a43778b6a 0x284c70089851c16 0x35ba350c55f074a 0xfec297823d15a2)))) (q (q (q (w 0x8f62af8f25130a 0x123c1d284bb1e45 0xcf211ec55f047a 0x2a0422e43a58c22) (w 0x8bc1a343fb8002 0x117657a87bc845f 0x8ba247ce990f59 0xb3c12f422f856e)) (q (w 0x2b342a58a0c84bf 0x184618e8a271a2e 0x1a8e43e8e330959 0xd8629484bf06c1) (w 0x1e5c1b18d1d092d 0x1a8224bc0011ebe 0x157c34e8515047a 0x87c159879a8a53))) (q (q (w 0x19d234eca35159a 0x13fc2a446758002 0x33540f885748d4f 0x2b1a0f8cc7511f6) (w 0x145411e44bf897e 0x133211ec55f06ee 0x2fa416b88670b82 0xa4457e8e0b048a)) (q (w 0x1b5c70543778abe 0x1b6a266c2910f52 0x15d628981ed036a 0x1ae63f983ff101d) (w 0xd12362cbcd1011 0x10ec51046d78f66 0x1b7e00089b512aa 0x1de22bac5750c5d))))) (q (q (q (q (w 0x4d409c876d1b56 0xdae0a0836a8dd7 0x14b42ce84bb0b3d 0x10ac3a6459f8002) (w 0x42ce899108c2 0x102c5a38b4288c3 0x1a04390440b8002 0x13de25984f68dff)) (q (w 0x1c763da8dad0f59 0xe03b80030d0d 0x160c30285a10ce1 0x138426984d50c02) (w 0x10340e6899280ef 0x16ba0e6c45d0f7a 0x11144b844d38c0e 0x3bdc6d9880889ab))) (q (q (w 0x1c222c1c1651d76 0x55c78584a71b66 0x36cc3dc45798af2 0x212a2d7c6fb0f7a) (w 0x1a1e37d87b90846 0x93c05584d705e9 0x1b2438c82588157 0x169c1e180ab028a)) (q (w 0x1e746118bb90b0a 0x1e840b3815f0e9e 0x3ab410c850c82bf 0x96674e8306849f) (w 0x1dea17ac48f08b9 0x26a44b880c7018a 0x11743de871d0826 0x31622288ad0f5a)))) (q (q (q (w 0x394c6c484a705d1 0x13dc78142e989f6 0x144c2a684e509c6 0x1f5c3e987db0fba) (w 0x135e0008f688787 0x10ec2a58a2704e1 0x139631084d70c72 0x139430284670bf9)) (q (w 0x1b7c1ca83550dce 0x2b8424f845b150a 0x1ee47b78307091e 0x12a233c0010f62) (w 0xee453e83c10542 0x276c5e38ae1094a 0x1ee4183848f06da 0x12e0fc87b10f6a))) (q (q (w 0xee63ee8e531c19 0x123c409831f0e89 0xc7e5ff850d15c2 0x1ea21e0ce9d05fd) (w 0x1cbc38544e595ea 0x13dc211869689ef 0x143476d85af04aa 0x167441244f797fe)) (q (w 0x1dfc2cf4639893e 0x30347a986fa8d2f 0x108c30646c98f72 0x1ee43de86fb0e6a) (w 0x1c860008aaa8e3b 0x1caa1acc35911b9 0x3a747be4435886a 0x492397c6fb0f5a))))))) (q (q (q (q (q (q (w 0x445a41258002 0x1d3600088c28e6f 0x20a2377c0010ddd 0x44d847578002) (w 0x1d9e00089b48ec3 0x28523cbc0011001 0x44ee479b8002 0x1efe0008b288f67)) (q (w 0x2ec23eac00116a1 0x453747e18002 0x1fd60008c6a8fc7 0x2f7a3fcc0011849) (w 0x464047fd8002 0x206e0008bb49003 0x31da40ec00119e5 0x433c48218002))) (q (q (w 0x208e0008b9a8cf3 0x3b1a412c0011a01 0x475c48298002 0x20c60008edc9057) (w 0x16a12dc00104b5 0x43b9405b8002 0x1dde00087768ee7 0x2a8a369c0010da5)) (q (w 0x444948338002 0x20ee0008bf0906f 0x38a425c0011741 0x425e40e38002) (w 0x21360008c48897b 0x27237bc0010ded 0x41f1409d8002 0xdf6000837c87c7)))) (q (q (q (w 0x702428c0011435 0x429241c18002 0x17e000805e8a4b 0x2c1a430c00111cd) (w 0x457948638002 0x179e00085e690cb 0x9a433c0011709 0x47bc40278002)) (q (w 0x15f6000857c90d3 0x11a21c0c0010701 0x430444698002 0x1eb420b860c8003) (w 0x18263de86fb0e6a 0x1c2231cc63918c1 0x17e440a406980d2 0x5c405645f98f76))) (q (q (w 0x60e101818282e3 0x2b20e9c1d30159 0x74405641c98392 0x5ee0bd80ac83a3) (w 0x2b20b9c1730159 0x80c0ed423b8476 0x87610e80ac83b7 0x2b20e7c1cf0159)) (q (w 0x8d4056417d82fa 0x71e0e380ac846b 0x2b20c3c203030d 0x243405646ef8dde) (w 0x21be4ac80ac90db 0xdc243bc9570159 0x80c55643718406 0x21ee44e80ac90f3))))) (q (q (q (q (w 0x2e3a43ec20315c9 0x80c417487f8406 0x22065bc80ac905f 0x2b2442cb6f0159) (w 0x80c546488996ea 0x22361018b7e9117 0x2b2447c2031719 0x1fe4056489397ea)) (q (w 0x22665f980ac8ff3 0x2b244dcc150159 0x338405648399072 0x228667a80ac913b) (w 0x2b2454c2031601 0x227c05648b19162 0x208641080ac913f 0x2b2435c86b0159))) (q (q (w 0x35ec05648b39ab2 0x22de10189ba916b 0x2b245cc2031add 0x38b405648bb921e) (w 0x231e1018cb69187 0x2b2465c20317f5 0x1dcc05648cd980e 0x23561018d068ee7)) (q (w 0x2b20f8c20303e1 0x31c405648d799c6 0x236e10189a291b3 0x2b246fc20318f9) (w 0x80c48c48e1989a 0x239676b80ac91c7 0x2b2473cc130159 0x80c76744898912)))) (q (q (q (w 0x38e10180e291d7 0x2eb2256c4ad0159 0x80c05948f18406 0x220e44180ac8167) (w 0x2b2144c2890159 0x2a4c056464f8c9e 0x1bde37b80ac91e7 0x2b227cc20309f1)) (q (w 0x80c0c545c78b8e 0x146e28d80ac8317 0x3dd2078c20301e1 0x30cc05648fd8406) (w 0x240e76680ac91ff 0x2b22b0c5610159 0x2d34056434b8696 0x6a610181a8920b))) (q (q (w 0x2fb20bbc1770159 0x16405649078406 0x179e2f380ac80b3 0x2b2485c9450159) (w 0x2f54056486790ce 0x10fe21f80ac921b 0x2b2122c2450159 0x1a4c056490f938e)) (q (w 0xece1d980ac8d27 0x2b2275c4eb0159 0xed405649119b9e 0x244e48980ac876b) (w 0x2b248acde90159 0x80c3b143338666 0x112622480ac8ec7 0x2b23c9c7930159)))))) (q (q (q (q (q (w 0x11ec05640918122 0x5360a680ac88f7 0x2b23d5c7ab0159 0x8e4056449b8936) (w 0xfee1fd80ac8473 0x2b2101c2030421 0x5bc05642118d46 0x1fe03f80ac82df)) (q (w 0x2b22d4c5a90159 0x364056440b8816 0x3ae07580ac81b3 0x18f2056c3770159) (w 0x5a1bbc565074a 0xe9624f84a90b3a 0x215c0ad81651bf1 0xa3c47c84dd043e))) (q (q (w 0x209c28746a384aa 0xb409381291062 0x20c61a3821f1bf2 0xd1c356c15b0d59) (w 0x49c47749179702 0x4ac37d4919922e 0x3b241d88e9d1237 0x233c3dd87b90f6a)) (q (w 0x20c431a4923851e 0x7be0f785b09063 0x248a2d8c1af190d 0x15dc01446a38d46) (w 0x1eec40a88110ff6 0x17b2351c3370d46 0x5cc4f685730b1e 0x225436e828b005a)))) (q (q (q (w 0x37e40ad829d017a 0xd0c10f88a30822 0xaec351833711f2 0x1ef46bf880882e7) (w 0x4a445145738576 0x38ac17086fb0686 0xaec19b81730ae6 0x27d41168e8a82e7)) (q (w 0x23e41a188a30a06 0x1d4c3d887bd0f5a 0x49c752422d8576 0xa3c10d84170a1e) (w 0x17443ef83431146 0x5cc11682bb0d46 0x5cc1168e2b066e 0x4a4385421b866e))) (q (q (w 0xd0c451831d0a07 0xcdc116821b05c2 0x1eea0b9c1730576 0x86e0b983370982) (w 0xc74147812b1ca9 0x205418e821b1ed6 0x5ce19b81730f76 0x190431e8aa10fe9)) (q (w 0x30c09587168437 0x37e437d815b053a 0x8b61a3821f0462 0x1c42260c1e109e1) (w 0xa7c6c38135018e 0xb9c2b9c165107a 0xd8c355833c8bdb 0x10c14a46a38efe))))) (q (q (q (q (w 0x1d4c3da8e3d107a 0x15cc3b48de6852b 0x9cc14a82550632 0x89c6c2822f107e) (w 0x148c28e85fe8ae7 0x86e261821a8a3b 0x78c0e1808d0969 0xa740218019026a)) (q (w 0x38f441e8b810532 0x5746f3401982ca 0x95418c8b81062e 0xd0400c87b50ed2) (w 0x5942994019844e 0x8bc15a82948087 0x1ee40a882271b0a 0x152c5b1415d8f62))) (q (q (w 0xd9421d85350c02 0xa7c05e809f092a 0xa5622984b88387 0xd1c39a82311d15) (w 0x4ac38e434192ee 0xd0415c8717024e 0xd0619b87bd0f72 0x1cac1a281271145)) (q (w 0x245c1ff81e10572 0x147419b857708a7 0xd061a084b584aa 0x5c0e1c4c30385) (w 0x15cc39581650a47 0x375c5cc82b31012 0x1474310828f107e 0x4ac393453384aa)))) (q (q (q (w 0xc7407c8cce8c03 0x57419b85331026 0x3e61a081730aee 0x58c0aec7190289) (w 0x1b76080874a8d57 0x13461f885eb09a1 0x21840a589ad0ad9 0x27ac44a8489076e)) (q (w 0x139c20681010182 0x1ef4275845d039a 0x2372060c51709a2 0xd9422585350a96) (w 0x124c04f84950eaa 0x128424e41cd8e42 0x73400b844504ea 0x10341ce849f1416))) (q (q (w 0x59422e84e71352 0x1ec43da87bd0182 0x13441f88577051e 0x3060b980f90a2e) (w 0x73612a851d08a5 0x31c33b81b707d5 0x1cac0e180171b0e 0xa7c0d882b30572)) (q (w 0x1de440481651702 0x37b412a851d051e 0x134406081cd036f 0x5cc07c85770a2e) (w 0x9cc15b85ec8183 0x7361a28347107a 0xe7621383c713d5 0x197a1f5c1231229)))))))) (q (q (q (q (q (q (q (w 0xa3c00b87171dc2 0x49c56787488897 0x114e3de8445086a 0x2252249c4d50f79) (w 0x1f7a24ec86111a6 0x134612a851d07fe 0x135615c80c311d9 0x1bec3e687d50f8d)) (q (w 0x1eb422e840d082e 0x30407c85170062 0x86e73c821a8a6b 0x2e0418c81610d01) (w 0x1cfc15c8dc9164a 0x17c20b0c2550a3a 0x584395812b0436 0x14741ff87791012))) (q (q (w 0xc429a825509a2 0xfac06081730aee 0x1caa10dc0f90a2e 0xa5229aca3513ce) (w 0x1d9c451884d1b92 0x127c37d84bf0252 0x26a420b8413002e 0x1ef422e840f018a)) (q (w 0x188414787b10f5a 0x7c40b980c1036e 0x30610d80f90a2e 0xfbc20080e11101) (w 0xe5a062c38510d2 0x2cb466940f9894e 0x15c448c891703c2 0x15f20b9c28f0aee)))) (q (q (q (w 0x5cc22b41b7975e 0x304062828f0182 0x964427891a818b 0x123c3dc87bb087a) (w 0x86e1ef891682e7 0x86a12ccc0909ed 0x5cc48c82590256 0x245a10dc0c5051e)) (q (w 0x21243ba88110982 0x147429685770ab6 0xa3c062817304aa 0xaec71142598182) (w 0x13ec48b82590a0e 0x316062828f02e6 0x5a12cc0bd0249 0x31610d828f018a))) (q (q (w 0xc5c0c7813302d9 0xd0c1a38b810632 0x9e20b6c2550a3a 0xadc15a81e10eea) (w 0x14741ff816d0576 0x30c394418f84aa 0x21bc0fe84108187 0xafa0fec05503a6)) (q (w 0xe9c39a421b824e 0x1ef4303821b1146 0x31410dc7bb0b92 0x3042968577031e) (w 0x1eec6da87b8818b 0x24bc2de418f818a 0x9e4094863484f3 0x3146da82bb051e))))) (q (q (q (q (w 0xadc15a82dc84f3 0x20fc6eb82959b0a 0x9e43ba87fb1022 0x314060852d0aee) (w 0x216a0c7c18f04aa 0x228a13cc31d167e 0x369c7158da10a06 0xafe10d80c50b92)) (q (w 0xadc15a82211bcd 0x80c3a3876b165a 0x147429685770c9a 0x24b2101c77504aa) (w 0x90c52687090252 0x86c15f8203102a 0x63c06280c1051e 0x63e2178786818b))) (q (q (w 0xa7a101c7130a19 0x2eba10dc0c702c6 0x80c1a242438256 0xfb41bb86408407) (w 0x1ec722878e857f 0x159c56089be80f7 0xdde11385dc85bb 0x10ec31f85391431)) (q (w 0x17fc30182b30c0a 0xe16288825511da 0x1eb424782270dad 0x1f6a1d3c7530f72) (w 0x15941a7440f8bb2 0x2f3c16b86410c7a 0xdcc38b83ed00f6 0xa3c2d98017088a)))) (q (q (q (w 0x1ee25a80c1018a 0xd8c1c280bd0929 0x95428886030876 0xd3c2228016869f) (w 0x30414785110c06 0x6fa1a7c0c504aa 0xcf424a82b30f92 0xd8c533869302da)) (q (w 0x90c12443738a5a 0x165402a8411024a 0x96414f4243879e 0x92447f8beb02b6) (w 0xbbc08088a30252 0x90c2cd81af146e 0xd3c6e188e106e6 0x173c06080c5051e))) (q (q (w 0xcdc17a8255066e 0x228c179407b80f6 0x32444c081270202 0xaa40d1861f0c7e) (w 0x14e429f8df90492 0x1efc6ec8597035e 0x70434b89eb13da 0xbba0d1c3c706ba)) (q (w 0x872121c59b035e 0xc7412185910a7e 0x70400b84530346 0x16bc12a89ed0d2e) (w 0xd7419b80c5051e 0x30403d83c70f7e 0x1de4278881280f7 0x5b428e83ff03c2)))))) (q (q (q (q (q (w 0x15dc17a825509a2 0x31431080c10a5a 0x3a2a03dc07b066e 0x361457a88a30846) (w 0x68e19b87b90f7a 0x204c0e0c295107d 0x37b412a851d0ef2 0x90e310852d0aee)) (q (w 0x128456684a50405 0x80e273831d0a16 0x31406082430345 0x1ee03d81a3866e) (w 0xfb4705878f0d95 0x1ec2db85250896 0x12d4121c0c1018a 0x11cc040811c8493))) (q (q (w 0x9144e48449130a 0x12fc1b08363067a 0xd742a288dc8103 0x228c18a855f0102) (w 0x2442040c4e7140a 0x20443a88e50b22 0x1ef42738a051146 0x127c22440818cea)) (q (w 0x20422589a90256 0x31403d83370f7a 0x1232040c2490182 0x23641a9425989ce) (w 0x9161228f15092a 0x127c1b183b30849 0x3a041304245848a 0xa3c1228295802e)))) (q (q (q (w 0xcdc03d82490102 0x20412c80c1018a 0x206062807b0182 0x382c3c782d70a5d) (w 0x1c3c101424587da 0x91421a84d50e3e 0x16dc2928243002e 0x31403d8337051e)) (q (w 0x1252101c0810182 0x90e26180d71e2a 0x1cac29a82210d31 0xa52122c7ff0ef2) (w 0x1ef43ef82450486 0xcdc06280c1051e 0x916101808100f6 0x175c70586cb0e2d))) (q (q (w 0xc9c206849f0616 0x2814286850b0646 0x1d4c3d887ad09ce 0x30410182450d3a) (w 0x20403d8337018a 0x2060d1834080f7 0x3c94206833708b9 0x1ec06080c50102)) (q (w 0x16dc3c180171d02 0x31414780810b72 0x33720d1c07b0182 0x8fc03e861f156e) (w 0x2047928f29043e 0xcdc06080c50346 0x5a03dc07b02a6 0xa3c3d6804b08ce))))) (q (q (q (q (w 0x1732025c07b0f6e 0x174c1a283471ba6 0xd942d385310baa 0x240c0d788651772) (w 0x1d4c147864d0096 0x1edc7b787b50f62 0x1ec3dc822f1246 0xedc205804a8103)) (q (w 0x1ef404a897f035e 0x1edc49187b90102 0x1ec14787b51ede 0xf7c04288768097) (w 0x56c06b8f5b1bf2 0x23b414f8863029a 0x225405e87310056 0x6bc4328a370202))) (q (q (w 0x95403d828f1206 0x1f6428088028103 0x201a060c80b101a 0xc5c36040c589ba) (w 0x4cc0b4808f0456 0x2e0447683470686 0x23e11782550a3a 0xae425c83691821)) (q (w 0x10540de808f0c4e 0x116428e83c314b6 0x2a1412a85ff0c06 0x5a614780c50a26) (w 0x20e0b481e70105 0x182c4d081b51d09 0x204431787db0aaa 0x11641278a850106)))) (q (q (q (w 0x31428985ff0c06 0x20e0608255051e 0x1c94060c1270e85 0x1f644018161042a) (w 0x95428e876d1016 0x5a60948e1a818b 0x85424f87390a1e 0x1474660875b09ae)) (q (w 0x129435d86e88347 0x135c15a80171b7e 0x6f424f8a85011e 0x18140d18a5b15c2) (w 0x180c2ff843b08b2 0x95428e828f0a26 0x138c311408f8c42 0x2b843638f1d1822))) (q (q (w 0x1f5c27882b5082a 0x23c3b4816d03ae 0x31431082550a3a 0x1dc42ba8804811f) (w 0x31404782550a3a 0x193404080830c42 0x2e2040c04b00f6 0x2324411811d0552)) (q (w 0x3d6c02b804f1bf2 0x218c0a6815b01c2 0x4a405e802b053e 0xc544518895024e) (w 0x219451b82ef0202 0x1ec1478903035e 0x13e040804b04aa 0xc7c0b081270e55))))))) (q (q (q (q (q (q (w 0x1ec35c88090fbe 0x366c23281fe8107 0x13c35c86eb0106 0x20e025807b0102) (w 0x1f6c18f816915e9 0x13c35c80831026 0x12e025807b0102 0x225a027c68d1009)) (q (w 0x95403d8da70caa 0x1a5412b83028103 0x78c15080838cfe 0x361415a81c514e6) (w 0x5440b2854d0aa2 0x3dbc10987b70f72 0xa3c3a987b10f6a 0x148a047c04b00f6))) (q (q (w 0x1c942b981650566 0xa3c40588030032 0x12c04782550a3a 0x2e64406862100f6) (w 0x1ec025880b1b6a 0x3dcc19f8b808033 0x2e612a8ddf02ca 0x31611786ab14e5)) (q (w 0xc5c18c80b9100a 0x6e41f38ddf0b8a 0x23c12a851d0032 0x1eb200cc64d0096) (w 0xedc1fb840d080a 0x25fc6c581c506ca 0x1ee43de816511ea 0x1ec3da8f6f0f6e)))) (q (q (q (w 0x1e12047c0190096 0x1ec147880b0a66 0x47604780190096 0x9540dc80b90d89) (w 0x64047811d02c3 0xd9460840198096 0x5c06881728097 0x145414788cf045a)) (q (w 0x23e3dc801900f6 0x1eb4247865d1821 0x14543498401060e 0x47600c807b0f6e) (w 0x1b2426c83b70ead 0x1b5a0b4c127181a 0x1eb4247838d0d8e 0xafc1e98169060e))) (q (q (w 0xad415c8717088a 0x47400b822d0566 0x1d4c00c852d051e 0x23c31087b90f62) (w 0x4760938746811f 0xaec04088ef0636 0x167a0b4c52d02da 0x127c1cb417394ce)) (q (w 0x5c5ca86050c7a 0x145414783f102e6 0x5b415982550a3a 0x8543d741738a5a) (w 0x27a0d1c75b0e36 0x13c424f81e10096 0x230415d841514b6 0xae412a851d0346))))) (q (q (q (q (w 0x6fc2e1404b82da 0x1a4c025806d0e4e 0x5b415c82b30a2a 0x1c9a025c1730a5a) (w 0x127c1cb8a5b052e 0x5c5ca86050c7a 0x147414781730096 0xae4159807b04aa)) (q (w 0x23c0b4852d02da 0x49c0db404b8032 0x5ce325811e811f 0x12e025801900f6) (w 0x1a0209ac1350b89 0xe3471b878f0862 0x13e400b8397093e 0x1d4c29683a707e2))) (q (q (w 0xafc1e9835d0f62 0x1ee441f88cf0566 0x168c19380b48347 0x1c5c0d187bd036b) (w 0x36146da8b99056a 0x1ee4113822f107e 0x145414787530f6e 0x1ec02580190a5a)) (q (w 0x3ad40938cd28347 0x186418d8227107e 0x4a449741b7851e 0x1d1440888f9037b) (w 0xa3c30c831b036e 0x14740e0880a836f 0x3120e0c13504aa 0xf9c0dc81350a3a)))) (q (q (q (w 0x9546ef8319062e 0x142c1d2859883cf 0x4a4383407780ee 0x1d1403b87db18d2) (w 0x377c18a831b03ce 0x18840e081b907ce 0x954296828f036e 0x1ec02580190c9a)) (q (w 0xa440740198346 0xa612a851d1016 0xc5c18c80c51025 0x6e41f38ddf179a) (w 0x147400c81350052 0x1ec02581a304aa 0x202c6eb880e8033 0x12e48988948053))) (q (q (w 0x13bc35e841d0a19 0x1bec39a892b0d02 0x215c0958127049a 0x56c74e84af0966) (w 0x87c0f48df9088e 0x1d4c00c88f90686 0xa3c46787bb0f62 0x1a2c25380ca80ef)) (q (w 0xc6410f867b088e 0x215c00f808111f2 0x7e00c82550536 0x31642b86ad11f1) (w 0x201c28986db03d9 0xc64062880d0eea 0x147432685d10102 0x6403d807704aa)))))) (q (q (q (q (q (w 0x28da03bc07702d2 0x8140a280c58e32 0x2e0428e813302c6 0xb84745831704aa) (w 0x1dc47c82230442 0x2ee2065c2bb0686 0x84277867f07aa 0x23412686810aa6)) (q (w 0x3dbc39a821304d2 0x215c3a987b10f6e 0x229c0b28b81053a 0x642e8807b051e) (w 0x88c11082bb0686 0xd4439a408d91f2 0x7a0b4c7530f62 0xf9c39e872d0116))) (q (q (w 0x5a418d831711da 0x12bc25984370136 0x2342238233096e 0xd0c326807b0196) (w 0x88410f80190576 0x7e03b88f90446 0x201a046c4a701fd 0x1dc40687bb0172)) (q (w 0x39b204dc07b003e 0xb846348eb502aa 0x32e0948709044a 0x57207fc2e10fe1) (w 0x5c10d80ff056e 0xf9c18c83170196 0x1eec147808104aa 0x3a4c3ba880d0ff6)))) (q (q (q (w 0x26c03d801f00ee 0xc6c0404077822e 0x7c3dd80770e8e 0x1de126832a803f) (w 0x56c0c48299031a 0x87c0f48df9116a 0x1ec1478343068e 0x1ec43a9806b0c9a)) (q (w 0x49c38b82b90032 0x15a400b409b822e 0x87c5e783650f3e 0x14544f388e10a82) (w 0x26c2af81270e2e 0x7c035807b051e 0x2a1c2ae409b8032 0x327c0c6839b0197))) (q (q (w 0x22d40ad818904d2 0xc94190821f1bf2 0x1ac2e88343068e 0x1edc3d887530c42) (w 0x6400f807b0f6a 0x8a437d40ff851e 0x1c5c192812b068a 0x3dbc07f82b90db6)) (q (w 0x19342e8807b0f6a 0x1ec43a9801f0c42 0x3fe04d87350032 0x127c5e786131391) (w 0x3fc28a82ff11c2 0x64035807b0136 0x88c03b409b803e 0xd0c1a3829903d2))))) (q (q (q (q (w 0x6cc110883c80ef 0x1dc19086ec81ff 0x3dbc36d8343068e 0x188432680190ba2) (w 0x3fc0b287b10ea6 0x1ec3db87b5003e 0xafc1b1853a80ef 0x241c2df8afd033a)) (q (w 0x157c2a188fd1172 0x1dc0aac515022f 0x6403d828f0136 0x141436d4077803e) (w 0x1c9459680c08137 0x95428e807b03c2 0x17dc04d40c18572 0xadc12a851d0a26))) (q (q (w 0x229c77f88968137 0x174404d8723024e 0x6400f86210c9a 0xeaa0aec9170572) (w 0x1c3c628829f0386 0x57409988ad0ed2 0x245c15982b90182 0x7c03b828f04aa)) (q (w 0x2e041598cdc8183 0x150c297815b0c26 0x157c035851511c2 0x6403b807b0182) (w 0x31459340c1803e 0x4cc0b18317040a 0x14745c08343068e 0x31603b80c104aa)))) (q (q (q (w 0x73433b833f008d 0x70c00b80c71b0e 0xa7c3b687250362 0x147414781650172) (w 0x11e15c82b304aa 0x211c105801b0e31 0x377c18c833f028a 0x200c3b481b91e66)) (q (w 0x31415a82b7008e 0x1dc03d82550a3a 0x3040aa80c1003e 0x7c00c807b051e) (w 0x103410f85e68037 0x3a7409384b0803f 0x6c14787bb0672 0x20448c88a280ef))) (q (q (w 0x12c203bc01b00ee 0x6c3dd8da11d16 0xa3c3c2807702c2 0x373203bc07b0036) (w 0x6bc5dc85a10ca6 0xd0c1a3821f0822 0xd1400f860c8103 0x49c45186090e6a)) (q (w 0x20415c87170256 0xa3c3db87b50f7a 0x7e00c807b0036 0x2063bc809b1011) (w 0x20451a85b11799 0x5b43bc81ec8103 0x20412a851d159a 0x174400f82550d72))))))))) (q (q (q (q (q (q (q (q (w 0x188403d801b0032 0xc8c376401f80ee 0x172a040c343068e 0x3fc04082b5056e) (w 0x3dbc3da87bd02ca 0x17443a987b10f6e 0x6603d801b0032 0x203c401804704f1)) (q (w 0x188400f801902c2 0x6603d801b00ee 0x5ca00fc1230d99 0x6600c807b0036) (w 0x6e0a0813b176d 0x1e543d281d90f51 0xaa423d40478032 0x22040bd8b5f1132))) (q (q (w 0x1de44a81290212 0x225403b88d300b5 0xcdc3b980470b8e 0xd941ba878680f7) (w 0x153429886f90046 0x1e8c61183b10162 0x1e743d287a70f42 0x20603d80238032)) (q (w 0x20404dc03300b5 0x158410e407b80f6 0x14003817b16be 0x1de2be80768103) (w 0xcdc00b8dc10f51 0x643d382910b3a 0x1fe2e3807e8173 0xe5a05cc07b0172)))) (q (q (q (w 0x3443ce8017110e 0x6405c851503ca 0x1ee03d852d07e2 0x4ba05cc337008d) (w 0x228416a82cf0422 0x171c19b80770ee6 0xcd205cc07b0172 0x154437f40c1829a)) (q (w 0x169c2988b25108a 0xd9438a86f90b4a 0x219409381291772 0x8544818733035e) (w 0x1e8c3d2879d0e9e 0x643ca87a11846 0x87c07a40c58172 0x6bc1db841113d6))) (q (q (w 0x3dbc2d1809512fe 0x1edc3dc87b50f7a 0x10a4031808681eb 0xd7401e812f046a) (w 0x1a8c0cf877f00ee 0x3cc256802501d2 0x265a01ec67502de 0x3541528063990a)) (q (w 0x225410e8821017a 0x330c33c837d00ae 0xf6012803d02d6 0x228c1a285b105e5) (w 0x3a442a80770202 0x35451a8d9080ef 0x104444a821f017a 0x19e4661837d00ae))))) (q (q (q (q (w 0xf407a807702d6 0x31403d80250172 0x132c16785a8807b 0x5bc44f8df903a6) (w 0x49c38a407782fa 0x8541cb8733074a 0x1e743a7852d07e2 0x5ac00c87950f4a)) (q (w 0x2e601e807b0d2e 0x71c41980850665 0x227c03b8df90f86 0xf405c802502fa) (w 0x14540f2403d80f6 0xc7446887a680ef 0x1ee27380190f2a 0x1ec4e688f3087d))) (q (q (w 0xc74148803d09ce 0x1ea41f580190f2a 0x1ee01e8019066e 0x22542068b0f0a1d) (w 0x240c06088851066 0x1e9c03d803d070e 0x2ff41ef40858032 0x2143d4862b0b1a)) (q (w 0x21600c87a70f2a 0xa4404284990c95 0x19d403d803d07e2 0x2f424240858032) (w 0x7ac64b889506ca 0x11145678733011e 0x243c148859d02d6 0x145404280190f2a)))) (q (q (q (w 0x2c2419e407b80f6 0xcf2042c4bf06c6 0x324c31d864108d6 0x19e42ca858b1042) (w 0x9424482cf010a 0x23e33a839d066e 0x1744108ad109d9 0x330c5df80570546)) (q (w 0x2e601e80330cf2 0x12b41e4825f1121 0xf8c00f89eb0e62 0x2e418884bb084e) (w 0x2dc200fc033007a 0x42c01d812f06be 0xcf407488550dee 0x4243e3812e8077))) (q (q (w 0x228444081dd059a 0x12c0b884ed0076 0xf4074885510be 0xdf4369403b8066) (w 0xea019c0331986 0xcc074885f090e 0x1ec19b803d1126 0x1f3421780868067)) (q (w 0x21744a5812f00ca 0x28c39b81090562 0xcf444a88a11102 0x6ac2e3841906f6) (w 0xee2e3889503fa 0x96c40a82510e8d 0x220433c8109076e 0x9f42e3889503fa)))))) (q (q (q (q (q (w 0x171c040807b0066 0x133c24a404b80f6 0xdec052835d17ce 0x1064658803b1142) (w 0xf400c804b0356 0x1ec2e3889503fa 0x12e32586748077 0x1262019c0330076)) (q (w 0x5bc047864b003e 0xf41f880330cea 0x1fc03d401f80f6 0x17a43774033803e) (w 0x2e2454587c31bf2 0xf4019851510d6 0x7e03d801f02fa 0x1e743a786670c31))) (q (q (w 0x1e543d28dd70f4e 0x7c00c87a10032 0x4a446940338aee 0x19a201dc0e5024a) (w 0x193430d403d9bae 0x49c2bc8201115e 0x454203816b0252 0x1c00280e5112a)) (q (w 0xcc00f857700b6 0x1d1c0d5826c80f7 0x1fec408821500b6 0x7c09a807b0f76) (w 0x28c43f40338066 0x1ee0748855105e 0x200a011c0330045 0x1fcc3db880b007a)))) (q (q (q (w 0x16c011403d826a 0x26bc095868680ff 0x207c539408182a2 0x18b4590408f907e) (w 0x13c5dc82fb075a 0xc64125808f100a 0x6e41798f33063a 0x21240f983db0102)) (q (w 0x6ac0b584a71c1a 0x40400f8033007a 0x1fc01180e5112a 0x3ccc125808e807b) (w 0x1eec4088e93101a 0x39444a8101007a 0x8c019801f00fe 0x4041258f328047))) (q (q (w 0x3a442a8033905e 0xce0198124807b 0x49c37c83df05c1 0x142a03fc0190252) (w 0x13a40818dd30232 0x20618d8b2d0ed6 0x3954047c12b0e29 0x1fc399831b03ee)) (q (w 0x1fe00c87a70f2a 0x36044a040b9803e 0x96c3dd40c193d6 0x2043a340c58172) (w 0x1fec3ba856f01eb 0x31407fc25b0da6 0x113c38440c58172 0x4a407841039d26))))) (q (q (q (q (w 0xbfc20684e104fa 0x8c786850f09ea 0x7c06281ab02d6 0x2cb408e40f18172) (w 0x275c3848729044a 0x456206842f1092 0x1c2c08cc95d0e55 0x4a4093831d102a)) (q (w 0xea4016849d08f2 0x3c4080801f0f0e 0x8c06280e5112a 0x5ac00f81150172) (w 0x31405c80f10356 0x3dbc48f40f18046 0x27ac1db87b70ce6 0x101c0b58849081a))) (q (q (w 0x8c07880b90f76 0x2e43488022823b 0x3b142dd412381e2 0xedc091880f1012) (w 0xb423c831d13d6 0x4040b581150f0e 0x39400f80f1112a 0x2e401181ab023a)) (q (w 0x3044064123818a 0xa2c08a81231d26 0x31401181ab02d6 0x47405c801f01e2) (w 0x17841ee8c2a8047 0x5642ff862506ee 0x1a0417386d50dc6 0xc5c18c82c71b4a)))) (q (q (q (w 0x3061138d85107e 0x361441f83170675 0x3043ca40c5844e 0x14b400c879d0e9e) (w 0x1e943d3801f0aee 0x246a078c0230032 0x20fc28789af0846 0x8c00f87b907d2)) (q (w 0x282c06087ca822b 0x143c20681f3026a 0x7c00c84370aee 0x8c55880230a5a) (w 0x1ca2060c0f1022a 0xb9c6f38127058a 0x31418b83190e8e 0x89c6eb8d85165a))) (q (q (w 0x3043fd88110eea 0x14b400f8019022a 0x2962060c0230aee 0x1ea427081f10efa) (w 0x5ac4d4850b088a 0x10dc00f82910b3a 0x30400c87a70046 0x8c07484008183)) (q (w 0x49c08c80ba81e3 0x7c2858bff0252 0x37040118437066e 0x45606080f102d6) (w 0x142c31c8127015d 0x9f408a8d89088a 0xcdc29680f102d6 0xe5a057c0230182))))))) (q (q (q (q (q (q (w 0xfc4068816b03e6 0x10dc05785150a5a 0x3a423040af8046 0x3041cb816a8183) (w 0x7cc057852d07e2 0x2be01184370172 0x18e41cb885502d5 0x2043a3856f024e)) (q (w 0x2bc3dd87fb0eea 0x8c558852d07e2 0x2f479740238172 0x1ea2057c4c70f0e) (w 0x9cc0da40b99bae 0x38244bd86708183 0x34627685c11e4a 0xcdc45181290b5d))) (q (q (w 0x2114049800281e3 0x6ec00e85fd0bfe 0x71429b8605093e 0x68461c8acb14e6) (w 0x3cc55f88c702b6 0xe00f802307e2 0x1ef44518d9b1d15 0x3c43db8f6f0006)) (q (w 0x54411382b3068a 0x1d4c3ca87b90f6a 0x102001c01f0032 0xedc7a682eb020a) (w 0x1a8c0b5881d10fa 0x19142f583170632 0x1e841138047068a 0x8c00c879d0f4a)))) (q (q (q (w 0x10628b801f0006 0x205c271854f0c59 0x108c16f8f530bc2 0xc6445181290e16) (w 0x3ec4048d851a9a 0x11e00f87ff1026 0x1b4367807b1039 0x15dc00180471bae)) (q (w 0x10419b8025003e 0x57c10540418046 0x1e946ba87a3044e 0x5aa023c01f0032) (w 0x18141738a4300f6 0x2afc0ad8c3914e6 0x9441f8d850566 0x8c00f804701e6))) (q (q (w 0x17dc2f189d08127 0x3d541ec80ab0566 0x13c5dc858503da 0x1fdc4028e951016) (w 0x7c31081350126 0x8c0018041008e 0x59c66f404f8c9a 0x29cc062841b1d52)) (q (w 0x26a2049cd551bae 0x15c404988131db2 0x37c06a85f5007e 0xf4019816b017a) (w 0x6409a80290372 0x1040238025003e 0xe02780230006 0x643ca80b90f49))))) (q (q (q (q (w 0x282a014c01f066e 0xce3de875502ea 0xf67728b330d9d 0xc643bc84a5195d) (w 0x375c28785e104e6 0x106113883f1b0a 0x142c497812b1db1 0x10440984e7146a)) (q (w 0x282c49c840d02d6 0x1884019803d0796 0xcdc00f80250a5a 0xce00180230052) (w 0x20fc15980db0b59 0x7c019806d0083 0x35d406240298052 0x1e543a7879d0f4a))) (q (q (w 0xa4001852d0032 0x15ec40b4033803e 0xddc2fe82bd032a 0x181436c86e10596) (w 0x18f435d86b10a96 0x1284254838d0c82 0x11141cb849f094a 0x9cc0df892102d6)) (q (w 0x36146a6847d0566 0xfc400c8227107e 0x8c2968621003e 0x5ac76c8396808f) (w 0x185c3a28697024e 0x11c3fb87b91d2a 0xcc326852d07e2 0x8c00f80290006)))) (q (q (q (w 0x4a4093857e808f 0x1a5c0b58d851146 0x11c00f80230006 0x28d40de87448007) (w 0x1ee44098e950c2e 0x7c01480470006 0xcc020801e8007 0x1262001c00300da)) (q (w 0x6401183f10522 0x4a44fb87328053 0x89437c8a550b42 0xa43d48a35043e) (w 0xc00c8795003e 0x129425083c48053 0x7c2db807a8067 0xca023c023004a))) (q (q (w 0x9d44d48af50092 0x1ec43de849309ce 0x5ac19b857707e2 0xce0018029008e) (w 0x37c41780a30b59 0x20746f6802510e6 0xc0148337008e 0xce019801f0046)) (q (w 0x1263de8ee11351 0xfc43ff8ea9072d 0x11c402482590a5a 0x11c0b583370066) (w 0xce01180030052 0x8c012807b003d 0x324416a8bb2808f 0x100c25e879b11b6)))))) (q (q (q (q (q (w 0x7c023850f081a 0x1ecc24f8033004a 0x8c01483f10932 0x1424068401f8006) (w 0x157c5db89c315a2 0x12643d98515003e 0x8c014800307e2 0xcc02540038066)) (q (w 0x23c37c40038006 0x1e9c25183b1096e 0x7e00180190f4a 0x1b424f8a5b01b1) (w 0x1dc56e8aaf092a 0xc11c80e902fa 0x3b2409586628047 0x156c25387d71c36))) (q (q (w 0x5ac00187dd01b2 0xd12014c01f0046 0x8c416f8a3503de 0x1284252812b0e12) (w 0x296c4248c611e1a 0xc0678029082a 0x15dc00f802302d6 0x14541a5809a8053)) (q (w 0xb2430040338006 0x1b3c42488311c36 0x2044036886710de 0x8c0b580330052) (w 0x139200fc003003e 0x2002011c019066e 0x9c41a3843b0566 0xd5459286e70d8e)))) (q (q (q (w 0x1b7c1ca84b90d7a 0x1d3c3108c23150a 0x1e8c14887a50f3a 0x643ca845b08ee) (w 0xe641bc40298006 0x24046088631003a 0x143430880290a5a 0x1e743ca801f0946)) (q (w 0x8c3d187990522 0x643d28003191a 0x12ac3d0401d88ee 0xdbc08380748053) (w 0x304448082770d12 0xf8436b838d0462 0x128c28680290a5a 0x14543d1801d02d6))) (q (q (w 0x1e943cc8c8d0046 0x643ca874f0f3a 0x7600f86210006 0x127c04f83590721) (w 0x212c07480030a1e 0x3ac00f833702de 0x1f7a011c01d01d2 0x296c10f87ad146a)) (q (w 0x12540e4849f1ec6 0x220c3d58add0812 0x5bc001802302fa 0x74074801f066e) (w 0x215436e87388047 0x1d6c3e987df0252 0xc01184151c36 0x1c2a011c01d066e))))) (q (q (q (q (w 0x2024395839f0256 0x275c7298af50053 0x394c0ff40338a1a 0xc20a848f0fbe) (w 0x3aa42218ee0808f 0x11c28780330122 0xcdc011816b0006 0x2152011c01d003e)) (q (w 0xc67e8777014a 0x74024c0e901d6 0x1a9c31b84948097 0x12c0be88b310d6) (w 0x145400f801d01d2 0x26455f404b8046 0x13e16a80d513d2 0x127c6328e531d42))) (q (q (w 0x1d6001850f0a1a 0x1aec1a38f550289 0x142c59282fb0556 0x77c0958c650e36) (w 0x106c02380f31ad2 0x144c03a8e1b083e 0x1f643ad87d30fae 0x741a5816f0f5a)) (q (w 0x8c025816b0a2a 0xeea023c01f0006 0x3cc0278edf0956 0xc0b585150696) (w 0x296c019849f082a 0x5ac1a58047082a 0xc01185150096 0x1dda00fc01d003e)))) (q (q (q (w 0x3ac0748aaf02fa 0x236444e40238006 0x28d4566821f0566 0xce03683371026) (w 0x2f406a8ed90d09 0x31440ad8aaf008f 0x201473880331016 0x5ac00187db0f72)) (q (w 0x7400f806d0046 0x1b3c43785148067 0xcc0be8ab10696 0x7400f806d0046) (w 0x25442f0401d8006 0xa4400fc227107e 0x74646837f0f4e 0xce00c87a50006))) (q (q (w 0x75c47480b10b01 0x10ec04f849f1c46 0x92c6c2882b11d6 0x4d4113847d1d56) (w 0x20fc15982af02b6 0x1054779404b81d2 0x19bc749837f01ba 0x1540858f4b0a7e)) (q (w 0x53c0258ee5077e 0x29cc06d81af04ce 0x3aac157815b10aa 0xc41f8d850566) (w 0x12e00e803301d2 0x53c07488eb1e95 0xe840858ef2809f 0x13c2968ee5074e)))))))) (q (q (q (q (q (q (w 0x28c539826703c6 0xabc156885502b6 0x20fc6c281350566 0x3a4001801d044e) (w 0x12e02586210066 0x13e0018f270f59 0x742ad82191c8d 0x156025816b0006)) (q (w 0x3c3425483190d5d 0xdfc2f0819904e6 0x105441f8d8514b6 0x12c0b5801900aa) (w 0x1b5a02ac01d044e 0x1054113837f0eea 0x2f406a806280eb 0x231c55f82ad0342))) (q (q (w 0x3bcc079800104ce 0xacc00187ad081e 0x5ac00e8d85107e 0x154435882ca80c7) (w 0x17844eb86d7071a 0x9cc6a6841514b6 0x89c23e883f1b0a 0xcdc0278f2c80ef)) (q (w 0x18c20783190a5a 0x11f409a80770f5a 0x188441f8d8504e6 0x12c0b5822700aa) (w 0xcc001801d0032 0x2abc4b0805a8097 0xcc074804b00da 0x42c0408744809f)))) (q (q (q (w 0x13c55886cf10aa 0x1ee43fb87710066 0x1c9a027c04b00da 0x4a4095884313c6) (w 0x13c0b588491c36 0x12c00187b91022 0x744b0887e809f 0x12c03680e9155e)) (q (w 0x2aa404340558066 0x4a442a8841009a 0x1a0a026c21f125e 0x4a46ca40639816) (w 0x9ac42e804d00c6 0xe043678f4b105a 0x3a455780551562 0xc03687b9003a))) (q (q (w 0x136019804f0096 0x40454d85fb05e1 0x49429b8ed91086 0x2abc0ad812b0252) (w 0x39c477c8707008e 0x1f6c03687b9100a 0x22ba023c00302d6 0x1d1409481270286)) (q (w 0x1f6c02680470102 0x12c3b887f70f72 0x76001801d0066 0x66a019cdad0eb9) (w 0xc6c34d404781ca 0xb4557404b8dea 0x3a40718f4b0eee 0x1c04593404d8006))))) (q (q (q (q (w 0x28d458d831d11a2 0xa0c0d482ae809f 0xb0202ac2d50986 0x18e51a8acd0442) (w 0x2b203bc90b1a29 0x742af801907f6 0x5bc03b851480f7 0x1de435879302fa)) (q (w 0x7400c84cd0f29 0x742af807700f6 0x1c5425b844680ef 0x7400c87a707be) (w 0x14f4029867480f7 0x4ac3e6807b003a 0x1ea2029c01d0f8e 0x614018857709a6))) (q (q (w 0x27bc24a81010876 0x2124287816b161e 0x1e9c14886f9082e 0xc00c879d0f32) (w 0x1ee00e85170ba2 0x23e00e80030061 0x176a049c0031c29 0x24c0b5809b81d6)) (q (w 0x1ec06a81270006 0x28e0018e9e8127 0x14c28b808f0126 0x1c1420b8848811f) (w 0x26a049c80d0fb2 0x1a405b409b8006 0x12943ba87dd100e 0x5ac2b88093094e)))) (q (q (q (w 0x49c0018f4f0136 0x24e03d806981aa 0x140bd81dd0439 0xc07f872e8137) (w 0x7444980930136 0x24e047805300f6 0x23c04980690145 0x3a3a029c05300f6)) (q (w 0x1ea446587a31aea 0x1e843d389a1009e 0x1e543a7879d0f32 0xc28b801d0032) (w 0x143c1618014809f 0xb844958c69041e 0x1bec0378225082e 0x5600187b10f5a))) (q (q (w 0x1a637e8d4b0e71 0x1ee0018ee70205 0x13ca047c4631c19 0x23e0b5808f0bf2) (w 0x232c12d82531019 0x5ac28b801d011e 0x13c01d8003009a 0x7c406480a28077)) (q (w 0x1340b58517003a 0x23e01d8003009e 0x24e38d895d0df9 0x24a04dc94d1c39) (w 0x21247a7809b024e 0xec047807b094e 0x14c027804d02d6 0x3f4171403b8006)))))) (q (q (q (q (w 0x1ccc25b8b22809f 0x24140be87a70e2a 0x7400c812b0252 0x23e58c894880a7) (w 0xd940b58b0f013d 0x1e8c60888490a1e 0x105c04787a90c8a 0x1e9c14886f90cea)) (q (w 0xc00c87950f32 0x25d4414838e811f 0x267c2c485f300fa 0x233443d856305a2) (w 0x220c56e800f0a36 0x16a466d80df0f56 0x74001890b10de 0x13a007c17d1562))) (q (q (w 0x22cc27f84950f56 0x267c2a4834b01d2 0x23c0be800f0a2a 0x7401d800300a6) (w 0xf02027c07f001f 0x1c7c04040538256 0x1fe25b8c050e1e 0x261c38780810e19)) (q (w 0x1fc2878d0d081a 0x4a4029801d0256 0x1fec3ba80f4811f 0x4a4029808f0137) (w 0x105c4c386f280a7 0x5ac6308849081a 0xcdc03d88550126 0x336c08581270146)))) (w 0x3c00e80030002 0x14c01d804f1562 0x77 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12282208403),(1,1695930),(4,98967590600839),(6,98967590600843),(7,16644522030),(8,1053922586415644778),(10,6862837380290640732184),(11,14362787926),(12,1523767),(13,9187564043220945027206),(14,1966266),(15,1121515062055010351),(17,968376186748157998),(18,136903090692231),(19,4381532852081048213366829793575056),(20,9298194958719975546904),(23,963884132261617799),(24,1139543212648317134),(25,62265066780993348455555094),(28,1121499123834839191),(29,16644522141),(30,72544072396878809714966575),(32,932345738045562927),(33,468430992672481327),(34,2515283741154743727621145616498722),(35,102266863411246),(36,1035946124278947886),(37,6752210974992601931792),(38,1035946124278947887),(39,16644522166),(40,14161666199),(41,16644522129),(42,616566985831221806749401137199),(44,9150517408498549981230),(45,1117024664419754118),(46,132502762373166),(47,936862535705043083),(48,824241198335139854),(49,309515235881686736319480610841),(51,1040449174217523246),(52,7600761199080277237807),(53,139104395567159),(54,16107331696),(56,9150666050928169631791),(57,76170960414560258783420442),(58,1116954836840603695),(59,136904701329454),(60,3793263735438554786575352534868118),(62,117112015798416),(63,9150287705672812011579),(64,54979541090333),(65,11327975879683879833388353687338122365277422501894),(66,76171514199756066751185077),(70,1139548152799092792),(72,1121523313090437166),(74,563012083009773610),(75,134700644655253),(76,5132066189152294008878099034480790),(77,136349911810107),(78,1126003273486254227),(79,118761685827734),(80,579425458335458254081504100399),(83,138004615774379),(84,16980435131),(87,936862531275391063),(89,75566497648920365718929455),(90,2434168959531839468935591106019362),(93,138548129538064),(96,2535598340221989761005131152097314),(97,9150269673679834505239),(101,2434166482744992814041768730624034),(124,544991636716445774),(135,9187320822454533054599),(139,76473745654668521614262319),(141,76473745654644329338511513),(143,2048231),(144,10994750418568285085706),(146,1261718),(150,8634112140176970268700),(152,80273610948643),(154,16106512419),(158,94018043199622),(159,98416089710726),(160,124804368777350),(163,92918531571846),(164,95117554827398),(165,99515601338502),(171,1135043459901522009),(181,14362820694),(187,1035930730847363118),(188,1121523313157791913),(189,100616522227758),(191,138548129431568),(192,569514684465960249142689521678),(193,819747502366441519),(195,1035920284480225327),(197,76171219020307545581469743),(199,132505044304017),(200,136349911539792),(201,1121523315976560841),(207,9261387039519393898649),(210,9298276019117369794647),(211,1135033560404377661),(213,118211393020039),(214,8892172917275247042606),(223,136903359135890),(231,102815813951534),(232,129205167022126),(234,9335137998015013806219),(237,1053936882281431087),(245,819741454247182390),(246,2515315930316106640202566845530146),(248,9335137998015013797935),(249,16643825752),(250,8855401038960740999249),(252,126449676312611),(253,5838675990),(256,131951059468335),(260,1121528814205984817),(267,1135043459364888663),(270,11409866798),(283,102815948431406),(285,132503030800430),(286,9335174030110903353489),(289,9298280541963484323993),(291,136903694680169),(301,126456119214201),(304,76171514199764864320848078),(306,100067639189650),(311,1121499123834781831),(314,6174728218),(315,8634004068080705519642),(321,9187564034427402395801),(324,1080966727187955758),(326,14563860567),(328,14564114486),(329,1135043459901997208),(336,58830784421895),(354,3154452505),(366,9187519004480456212649),(368,3758481425),(372,1135043461647024215),(374,36573695806531873154482182),(379,13355376662),(383,102265051086906),(406,69520835506133846121111594),(410,1035927981262946350),(411,2072811),(414,14228750536),(420,16846184635),(422,2454448891441507397899174430474274),(425,1135025313731919996),(429,138555176919241),(433,136903762043084),(435,129205166882862),(437,8523364149782950002822),(440,75264192600716640590700591),(443,62129655578671),(447,66528037437487),(453,1040449721490096263),(454,1837523629521952844),(465,9335178530960275210428),(474,14429937710),(476,1135043459364347982),(486,914299451417124962),(491,5302231054),(495,136351656902713),(497,13893214406),(503,14430101639),(508,91816402411590),(510,247614305093066008950760161294),(520,11812552750),(533,132505379938511),(537,842273747646120104),(538,1134990677303287863),(550,138555109081176),(552,616566985868110800645122334872),(554,1135039061318402192),(559,8486430115491096485913),(564,9150580474289180573846),(566,98967590625448),(570,75263749811297729922900116),(575,38884584083475230939862803614034944044),(576,9335178530960275210301),(581,1121498023584948377),(587,623997044324473762466791555222),(589,75868729229940206278336558),(604,297135835857889432578000748568),(606,75264266383184387462783180),(607,1135044011470020809),(610,1139513522344231051),(617,563016481391853668),(626,138550679568438),(629,1058472368484212782),(630,98967590600871),(637,1117024662808395863),(638,16913244316),(650,1917155),(651,1884387),(652,76473782579670868758519963),(659,2028456387322359838346022978994186),(660,9335174030110903419086),(661,9335137998015416565948),(663,9187564043223227007144),(684,8120926233),(696,1753189),(702,10537320587),(703,9298239994718128832599),(705,623994323835330544506744725543),(747,1121528812863619241),(753,37480722140563735369343010),(754,8855256896283062222895),(760,9298122862643030843471),(763,20605468101149545485849957056783908898),(775,616563963000015300279711612982),(778,30226060323653195787345942),(779,3959767069),(780,1117024661197520943),(782,9150666037732418633775),(788,1135035759427666013),(789,1135009372893020214),(793,76471457997162163891142791),(807,132502493650990),(808,75264229494193790611750966),(811,623986462939549733805560610831),(816,1139543211641364653),(818,837755302799138840),(826,250),(828,1035945575932575878),(830,1823976541990764550),(839,131951865233496),(843,136904701567183),(847,1548344),(848,75264524642109967228846224),(850,127008090284167),(852,3350827),(857,6789090952341407989849),(858,1080981568783319152),(859,1121530462130856089),(861,1824012830304206920),(863,80273610948709),(865,1035908187906162790),(871,1080944184179867760),(872,702641815480746012),(873,1117019163707261062),(875,36271944012010681358745634),(882,1116972981198831736),(888,623996742093032377856596476104),(904,16616587303057544092882480982233595910),(920,126458401448087),(933,563004931284639770),(934,1080983221473689744),(936,819735405792378934),(940,37782621630646255477915682),(942,927821796849270862),(944,118761685926023),(945,72544035498868365467181078),(946,1139543212648317130),(947,8486475169637500305608),(949,3959881757),(951,1121528812863414441),(955,8486470661086043586694),(957,2028461339989211340075044584964102),(959,136903627759817),(960,1080963975791476790),(963,13960339654),(964,70730646769464014830690320),(965,1134987379708313688),(966,9335178537559492624589),(967,1121523315305160857),(968,136353804386396),(971,2072763),(973,8486466158589753491595),(992,1139547609352282265),(994,1062963870932803631),(995,132502560841774),(998,132503030603822),(999,7932780071112055119919),(1008,100615649837142),(1009,1925307),(1020,102815478538286),(1022,12550611091),(1024,1121514518809747640),(1036,1777756),(1037,1135039612953682121),(1042,1117027412192166038),(1043,1117024659184681049),(1049,114363102224523),(1050,1121499123901980838),(1051,12550586507),(1052,129205166981166),(1053,1035949424760234190),(1055,7583760431),(1056,131951865233501),(1058,7584022545),(1060,8120885328),(1064,10336018567),(1065,7637848342013284106256),(1066,14429905050),(1067,66524144877606),(1068,9261351006325603614859),(1072,114363102060679),(1078,12684992558),(1080,963850593868234838),(1081,1134987379708313724),(1084,8560329705972183662639),(1087,69520097640877802478682159),(1092,9224214310050988122158),(1093,76473192009122788559372335),(1094,8523413684433464639535),(1095,69823804979453883109654575),(1098,13892796566),(1101,8670987641421523140654),(1102,828762946549137454),(1103,127005875322926),(1105,138550948626493),(1106,8389001245),(1108,9187564044321865908271),(1109,1135035759427665981),(1111,131951059501103),(1112,102816149495854),(1115,8486331036855090610223),(1117,11409891374),(1118,102816686727315),(1119,1135039057962139695),(1121,102815948218414),(1122,9335178522162370076818),(1123,69520097645399546329890863),(1130,626468388938625793089275478063),(1131,100615448510510),(1134,1135044010866049236),(1135,623997044324487282064853745711),(1137,75566497644411816678342703),(1139,64986515114352048893673518),(1144,76473192009125537338515503),(1147,1126029114626760843),(1148,8120623152),(1149,1139543212648317098),(1152,58829241442318),(1154,132502292406318),(1156,9335178504566089375769),(1158,842267148361449518),(1160,127005002620974),(1166,103916131229862),(1172,2048207),(1173,8120508433),(1175,131951059410991),(1177,113810661916807),(1185,1139513522277163178),(1190,56630755123279),(1199,968374534997622918),(1204,119310837670039),(1207,68727597629496),(1208,8389279818),(1210,127007620407462),(1211,8389066781),(1217,1121515067826962569),(1227,5906292758),(1232,8120819785),(1234,8389328925),(1235,5906292806),(1236,1024088),(1244,1058448728984338571),(1252,1121530463808970968),(1257,1548336),(1259,5839126553),(1264,1121528814205984976),(1266,109406776320014),(1267,3691380761),(1268,1121496924475826326),(1270,13893189830),(1271,14429667478),(1273,139100771729565),(1281,1450044),(1283,102266863665287),(1287,9224218816401273946282),(1292,118761685926086),(1294,2028456387322359833842423351623686),(1306,8389091376),(1309,58830046773327),(1316,2048215),(1325,7584022607),(1337,62125561430054),(1338,132506990485703),(1354,9224214310052061986962),(1363,1515580),(1364,1712220),(1368,127006076756103),(1371,1515568),(1379,1135044011470029001),(1387,1139547609687875765),(1392,7584055375),(1393,102814740168732),(1402,1024080),(1418,75264635363109005356892328),(1420,1116992771535577142),(1426,3959857177),(1427,14905419600110645796898),(1445,1139540463869198524),(1449,842273196279382070),(1458,134702389682322),(1461,75564763632450092297044119),(1462,98416425255046),(1477,75264635363109004216041653),(1481,9335178535358522949788),(1487,30239120105494),(1489,9187577545776375971992),(1490,76171182131347188388020378),(1493,100615448510550),(1495,963870386017198219),(1499,1121528813870399654),(1504,69521130482871455388450832),(1513,56826413423925238221193362),(1518,14429667475),(1523,118211594363033),(1525,8523413693231168536710),(1535,16912711773),(1538,1116978479696125980),(1541,8855364976076176875535),(1547,7932942225992777425031),(1548,14429667463),(1552,56826413423925238221193367),(1553,1053968768856514614),(1560,76473782561672416254722220),(1565,76171514195260712118812839),(1570,58830046748698),(1573,486447590205251631),(1576,58830784872486),(1580,136349643120727),(1584,136353804386393),(1586,963883580156223566),(1591,16443400338),(1603,11408908334),(1604,113260167569496),(1606,1080977172481056822),(1611,128656753606794),(1612,463918595676954641),(1618,927827294809628700),(1624,968354193495605302),(1632,8634112172071934607410),(1633,8634112172072002207878),(1638,100616790794378),(1641,1116992773615460380),(1645,1116993322700849286),(1652,1121523862846480534),(1661,58830449401898),(1683,1080966725309087856),(1685,76171514195260712118722727),(1686,6863013036624933109894),(1690,8892267487367984668808),(1691,1139544861982556347),(1692,1135024764311765072),(1696,9224218816401475289258),(1705,7583948829),(1706,138548666359888),(1707,1135044010865787060),(1711,100615448510488),(1713,1053941280395296874),(1717,8486430115490425069607),(1721,684626314170916880),(1722,8633913996085943459883),(1724,702641815480746077),(1726,1035926881885814886),(1729,9150620988537844391975),(1730,7583793199),(1733,563012083009585199),(1750,56630687948822),(1763,76171550850030591093735578),(1764,4026982425),(1769,655389),(1783,463918595676708878),(1788,11812519982),(1789,1117024661197946937),(1794,1135020366264647741),(1796,1121528813870096557),(1797,1121528813870317752),(1798,8120926295),(1800,1116971878398484496),(1801,1116992772810154000),(1802,9298276019117369720919),(1805,131955220938833),(1807,1117024655157944337),(1812,1121528812259319953),(1820,630810),(1822,463901001410535438),(1828,3948067150369521066031),(1831,131951865233488),(1833,138552290287694),(1834,1116992772810178607),(1841,5838708762),(1844,76171182126832588677775408),(1846,1117005969499996217),(1849,463901001343385614),(1854,6577381426),(1859,138554169442397),(1862,481942341645951023),(1863,58830784946218),(1871,1135043459364880528),(1874,1135043455740772441),(1876,1135024764043100249),(1880,9298240005716868702286),(1882,136351656902704),(1900,1080981568514555993),(1904,963872585039945786),(1906,1040432681274458250),(1909,85771571404816),(1911,7895864064968579842074),(1912,7895909105363168837658),(1914,1139543210835968173),(1916,72544035606954758604447761),(1917,8633778821027248619567),(1920,842273747645841542),(1925,1117024663345430617),(1938,1121528813870252205),(1942,16949685328359529442341665865445228578),(1946,68727060422685),(1957,118210788769938),(1958,5839077402),(1959,113260167823448),(1963,121509860958346),(1976,76473782584190414391574709),(1982,5906227217),(1983,113811735658631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2511220 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x563dd84b70029 0x12c030c06f00c1 0x54034807f01aa 0x5404d80031e9e) (w 0x3c001803b1e9e 0x33ea007c053009e 0xcd461187a3035e 0x27bc070875109d6)) (q (w 0x49c38a89d702d6 0x7ac09486f9082e 0x5600c80030f32 0xcdc0df82b30c55) (w 0x275c0b5849b0ec2 0x1c5409486f9082e 0x19d400a8007024e 0xc00c87990522))) (q (q (w 0x37bc391401580ee 0x1f8201dc71b0de6 0x3a4011857d0212 0x8e007801508ee) (w 0x235c69681090249 0x560078015008e 0x11e38d8dad0e45 0x542be80bd03f6)) (q (w 0xc093802302d6 0x279200ac00f00ee 0x1be404f806f082e 0x1e640b5812901ae) (w 0xd12011c0190006 0x17dc2c283d90bc6 0x308c3d18d751896 0x2c9403187a903e2)))) (q (q (q (w 0x145c0938715058a 0x1d3c3ca86210ba2 0x1e6400e800f0f3a 0x12e00a80190006) (w 0x25d42958243071d 0x14547928e090a8e 0x1e3c1b8852f0306 0x2724143855f0006)) (q (w 0x7400c82911c16 0x1744025852d0c1e 0xa4400e800f002a 0xa44011404b8032) (w 0x16d45a540238032 0x138464c8e0b08fe 0x9cc18a83190f52 0xd1451a850d0566))) (q (q (w 0x89420b802305c2 0x3c3ca812b0df2 0xc3cc8291003a 0x602011c0150032) (w 0xd940378225082e 0x1a94073809f0df2 0x1e64148816b0252 0x117a027c0190006)) (q (w 0x18c37c87a9047a 0x13c25482c51efa 0x1e6402580230e2a 0x643ca874f0f3a) (w 0x54007801d0006 0x3a42be895e8047 0x31944cb404b8002 0x2f02027c16b0006))))) (q (q (q (q (w 0x275c01d40539ae6 0x13c029806f082e 0x2f40b580030252 0xee025800110fe) (w 0xd6c03e84c911b9 0x14542c3833713c2 0x157c08f81290d42 0x74093804b0076)) (q (w 0x540018023001e 0x2fc38883448077 0x13c1628b25044a 0x1eb43ad871b0dfa) (w 0x12e001857102d6 0x1843818d731299 0x49c026816b0096 0x3940948a0702b6))) (q (q (w 0x8c01d80131562 0x6bc30b4015802a 0xc6c1a2821f0822 0x8e00c87950e66) (w 0x1f4c3ad80810f59 0xee00187390006 0x2ffc45186590051 0x127c35b80990c0a)) (q (w 0x4ac07780031e9e 0x3544f4803b055e 0xb5433a8091033e 0xa600780150046) (w 0x1f1c3e680a70bdd 0x12a44eb8f4f081a 0x19d400e80030cca 0x54011804902d6)))) (q (q (q (w 0x7b43a140238052 0x3c03b80228053 0x1e743a780808047 0x643ca80150e66) (w 0x1d6c04087388077 0x231a024c0030f5a 0x1dbc31e88b70502 0xacc40c804b803a)) (q (w 0x7c45ff88a30686 0x1d02027c517003a 0xa63b5873d0052 0x14e39c89a50fbd) (w 0x1863a0836d0259 0x18e025828d055d 0xb540148ee105fd 0x188400e85d10566))) (q (q (w 0x5ac2b8804903f2 0xab41258efa8053 0x265c03080bd0636 0x18c24f815b05fe) (w 0x1934451404b8096 0x12c15980290686 0x1342b8816b0092 0x3c0118015009e)) (q (w 0x2a9c70540238076 0x1e5414887330636 0x125a00cc01d0032 0x4bc11e88a31406) (w 0xc074819f19d2 0x6400e811f0abe 0x6600780150046 0x9841a285870411)))))) (q (q (q (q (q (w 0xc29488a30c96 0x8c08f8019003a 0x2022001c00f002a 0xb94001400f8be2) (w 0x6612e8002802b 0xa00ec32f0005 0x74400140238c92 0xee18280028053)) (q (w 0xa024c1130005 0xbe4001404b8602 0x13e0868002809b 0xa030c1110005) (w 0xc340014063861e 0x1de323800280d3 0xa03dc3130005 0x8dc001407d8612))) (q (q (w 0x2060e7800280ff 0xa047c2630005 0xcc400140918396 0x26617e80028127) (w 0xa04dc7970005 0x2d4c001409f95ae 0x2963f180028147 0xa053cba50005)) (q (w 0x222c00140ab9112 0x2c63fc8002815b 0xa05bc7fd0005 0x2f4c00140b99842) (w 0x31644d8002817f 0xa064c8390005 0x34dc00140cf8866 0x366458800281a3)))) (q (q (q (w 0xa06dc8c30005 0x20dc00140dd91aa 0x3ae45e800281c7 0xa077cae30005) (w 0x349c00140f19b8e 0x3d6471800281e7 0xa054c0a90005 0x283c00140fb9a82)) (q (w 0x3fe60b800281fb 0xa081c8f10005 0x2cc0014105898a 0x41e14480028167) (w 0xa084c9b90005 0x20d4001410b8236 0xe601c8002821b 0xa04ec09d0005))) (q (q (w 0x27cc0014111952a 0x4564a180028227 0xa08cc1770005 0x1984001407980f2) (w 0xbe01780028237 0xa08ec1ad0005 0x2434001405980b2 0x5600a81208247)) (q (w 0xa090c3b50005 0x3c04001406780ce 0x43e0878002825b 0xa09dc3490005) (w 0x2dac001414384de 0x5361b38002828b 0xa0a8c1d50005 0x1d2c3a240038c66))))) (q (q (q (q (w 0x5563b887f71026 0xba029ca5b00a5 0x2c642fe41598356 0x1f7a0aecc230f52) (w 0x96c372400f801e 0x1e8404a87a882bf 0x58664684e4812b 0x58e3d08e8f0f31)) (q (w 0x59e01188f70189 0x145c0b380ab0189 0x96c02c40ab8046 0x14369405982b2) (w 0xa402c80c502ce 0x239c1b283f88053 0x20340258c971986 0x96c3698081100e))) (q (q (w 0x48a025c15900b2 0x225202cc07f021e 0x330c016802b0162 0x4840528119192e) (w 0x2034269880e8163 0x2ffc0938434818b 0x3141de8a3b12e2 0xba42e8844502ba)) (q (w 0x15c400b809b0772 0x43e0588121014a 0x59e3ee8e6d0119 0x12a0b4c4e91889) (w 0x492014c5170052 0x5ae369804b81ca 0x1f9c3e881690e75 0x5be731873882db)))) (q (q (q (w 0x37e4097823b00f1 0x41c08e8905043a 0x5b40c8816f082a 0x57c072817b0192) (w 0x404027804900c2 0x43c014812102d6 0x325c0158cc28053 0x48408c8895029a)) (q (w 0x326254845e80f3 0xcd2019c0330d85 0x2f402380cd0246 0x48400b80c9024a) (w 0x324023410780f2 0x214409280bd008f 0x5c03c8107021f 0x2c405540798242))) (q (q (w 0x4046bc82748157 0x41e0308049009e 0x122c01b86b31e9d 0x354c38640378256) (w 0x25c01b81198d6a 0x13c7b88c310012 0x9d201bc09900ee 0x47604f809789c2)) (q (w 0x48e05e80d3008d 0x47401b864f0011 0x13c080816f00fe 0x5c08381230192) (w 0x274c07e40378242 0x3bac420809f0462 0x1dc70d850d09c2 0x27c0958118813f))))))) (q (q (q (q (q (q (w 0x4bc08584ec813f 0x1f1c208821d1176 0xa401b8115013e 0x324027810102de) (w 0x5c03c80b10156 0x2ffc13a40378242 0x40400b8037013f 0xde0908079009e)) (q (w 0x1e60408ccd0249 0x2a9c040c0eb1139 0x1e4096807d062a 0x87c4e9807c8157) (w 0x2c607180d90072 0x1e4058804b0155 0x21c203cc029006e 0x321c1a340ab820e))) (q (q (w 0x18404080590566 0xa401b80790092 0x1e8c04a87a48053 0x1660b187a2806f) (w 0x1e67028dc90e35 0x9d47a683bd0c51 0x1a204ac0790103 0xcc5d540b1862a)) (q (w 0x2e2019c0bd01ca 0x52205cc89510da 0x124014807f1222 0x49c6aa40d980c2) (w 0x48400b81291c36 0x36405c80a908aa 0x19c06d815300fe 0x17205cc0290242)))) (q (q (q (w 0xa4090806700fe 0x1fc44f405d8172 0xa402e812100ce 0x200c06088088053) (w 0x93415a829880bb 0x1fe16c828280cf 0x39cc0cb81b30195 0x8c52440b99c7a)) (q (w 0x10ac53a87868197 0xf947ab846f067a 0x1d9404c866d01a2 0x145c47d85b502a2) (w 0x11462840998046 0xd1c0cc8082808b 0x3a34150820711f2 0x59403380450366))) (q (q (w 0x95c010867c8107 0x2e415d8857053a 0x20c1078227164e 0xe6c02281bb00ce) (w 0x860b28c511d1a 0x3832033c157132d 0x107c06085570eb2 0x362c41f8d8506ee)) (q (w 0x5e2041c5a3044e 0x3046c240b985a6 0x747b840d1907e 0x14841bb87f6803b) (w 0x1aa41c640d98a3e 0x16ac32980150a16 0xc9c3f380b51e5a 0x361411382730182))))) (q (q (q (q (w 0xa406c8621107e 0x4346958186802b 0x306014883f0566 0x355a06dc42f1a69) (w 0x4344548187029e 0x4e473e875e81c7 0xf6c26c40e5826e 0xdbc2938a1d07fa)) (q (w 0x41e09e811081d7 0x1e9413280b11b91 0x7a058c06d0e4e 0x3ba00fca5b093e) (w 0x7c3f4410b9ba6 0x2ebc092401f8fa2 0xa406e81158256 0x4765b681248233))) (q (q (w 0x21cc3678f350da1 0x48e5708e048243 0x1e415c84150e4d 0x2ffc45f81610a1a) (w 0x4a404d80290256 0x2fac16e818280f3 0x9940a981da825b 0xd4a07ac0f50222)) (q (w 0x3ac209bc12515ea 0x302c09985df0dae 0x386c497820d0416 0x6bc5b2807c8267) (w 0x18844b481330c7a 0xd1c18a82b3024a 0x2c446892f115e 0xa4296809b026e)))) (q (q (q (w 0x29428a80791c36 0x145409641339832 0x4b601480a50266 0xae40698e690e4d) (w 0xd1c092854b0ca2 0x4cc09682dd10f2 0x1e449780a50a2a 0x361203cc09b0052)) (q (w 0x4b603681238246 0x1d9c24f80530d1d 0xacc09681bf1002 0x14e0948bff117e) (w 0x10d46aa81f51351 0x14c095801702c2 0x14e01480790136 0x2d940a78b150c79))) (q (q (w 0x474005812d817e 0x6bc18a82b300fa 0x1e419688af0402 0x4ce0148053125e) (w 0xc54159812d00f9 0xcb44578201035e 0x14c4978133000e 0x552029c02900f2)) (q (w 0x4040278bff0246 0x26c014805300f3 0xf601e802880a7 0x24740ad8a730d69) (w 0x1ec03480f1035e 0x4a4092812b0072 0x1a404880ce80f7 0x24bc1a2831500c6)))))) (q (q (q (q (q (w 0x1fb203dc85500f6 0x541078e050cae 0x2f435a82271b0a 0xa409481250256) (w 0x2d200ac03f051e 0x78c605806f1d62 0xd1c105820f04e6 0x24bc70d817f115e)) (q (w 0x4ec5f5815b002a 0x188401e807b0046 0x215409a80b90a5a 0x5601480530136) (w 0x415682b3117d 0x52000c08f01be 0x26c01480010096 0x53c45b400180a6))) (q (q (w 0xacc01c810d1876 0x5609488bf024a 0x5fc00f80c11df1 0x442a80151c36) (w 0x12c014809b00a6 0xa404d807900a6 0x29c0418d628003 0x52c0a381490262)) (q (w 0x50435f86cf10e6 0x223200ac029027a 0x42405e851505ee 0x1a5c00b8015112a) (w 0x404d852d0052 0xd947548482802b 0x4ec455888d01a2 0x49404e80bd0046)))) (q (q (q (w 0x5c29681290256 0x1b41138345062a 0xf62bf8016803f 0x4d400f8053816e) (w 0x188401480150d2e 0x44200ac0010136 0x152409d85150b26 0x1c1c4893313da)) (q (w 0x2c200ac001002a 0x7401480d71b0a 0x7e000889500ee 0xc5400f8119115d) (w 0xcdc00e826500d2 0x1c3200ec02900ee 0xae439587271e6a 0x160c105401f917e))) (q (q (w 0x7c094892f00d3 0x4240d780d7006e 0xa40838111112a 0x7c2f287a880f3) (w 0x1f203dc1290256 0x2e2a041c13d027e 0x23e03e80bf16ca 0x23c0d78069006d)) (q (w 0x22bc10083150566 0x8c3bf807b125e 0x54000802900f2 0x4540904037803a) (w 0x91c02140698252 0x22ac5ff85130f02 0x2ebc07b8127034e 0xacc04188950212))))) (q (q (q (q (w 0x1a44578201062a 0x4014801d006e 0x474056401d802a 0xde0058029066e) (w 0x19e428983cd0f51 0x4a409588ab003e 0x174029806d1b0a 0x20fc18a809d0046)) (q (w 0xdc09a8d85044e 0x4310802917ba 0x5600e806d002a 0x361200ec023192d) (w 0xf4435a858f0902 0x7e0148129085a 0xacc1d78b650c85 0x8043a684390226))) (q (q (w 0x444014801f025e 0x7e1f189ed003a 0x7c69c81290079 0x34c0158861081a) (w 0x1400388951832 0x12e200ac001002a 0x9d4285844113ce 0x136c71c8227083e)) (q (w 0x3cc08586bf1af2 0x13c02481010146 0x26c04f401f80c2 0x41f78037802e) (w 0x5400f804f0202 0x225200ac0290c42 0x1dc494401f81d2 0x6bc03e403d8002)))) (q (q (q (w 0x22540ad82a714e6 0x20fc18a82b3021a 0x3b62021c0291b0a 0x204c44a89a901aa) (w 0x401e801f0086 0x257c777401f802a 0x12402780611af2 0x54012801f0202)) (q (w 0x1d430e40018002 0x209a00ac0710a5a 0x8841a6801f8256 0x20444d08347125e) (w 0x187429680151bf6 0xa4000813500e2 0x223c41f8762802b 0x2f406b851507be))) (q (q (w 0x20a012c8950212 0x186418a802517ba 0x9600a80010052 0x334c70984e91c3d) (w 0x2ebc4978127068e 0xf600b8895022a 0x3ad403b812b00a5 0x20c0368227013a)) (q (w 0x9430c8315007a 0x9600a80010052 0x34c00b8c59132d 0x9444a8c19017a) (w 0x334a00ac001002a 0x96727883f1ba6 0x3ad409584231c25 0x142a01ec227107e)))))))) (q (q (q (q (q (q (q (w 0x37ec4208201003e 0x540278025007a 0x1f4200ac0010052 0x14b403a87dd01f2) (w 0xa442a80d900b6 0x3aa00fc0150002 0xfcc26f808b07ea 0x11144cb89a709c6)) (q (w 0x1fa478584fb1092 0x2044367803f10aa 0x1b43ed87f70ee2 0x7e00a8001003e) (w 0x361418a80410105 0x1dc5ff40258052 0x2bc42980630252 0x103429687871066))) (q (q (w 0x143c285884500b6 0x9444a80d518c2 0xa46c2831510aa 0x9600a801f0002) (w 0x1fa402d852d01f1 0x9442a87f71022 0x54000801f07e2 0x3fa00fc0150096)) (q (w 0x6443f54025956e 0x31840958e1b06fe 0xa411380251912 0x54024806119b6) (w 0x96000801f009e 0x1dc4408884105d9 0x40401287db0fee 0x18466d8013009e)))) (q (q (q (w 0x400a801f0092 0x1240308cdb02b2 0x60008015003e 0x32c436187cf0eed) (w 0x45c46f40138036 0x185439140158052 0x1c6a00fc7ef0ed2 0x1c92012cd6b173e)) (q (w 0x59414e82b91d1e 0x7e02c8025003e 0x2e8c16d827b00f9 0x1d9c2eb8c6f037e) (w 0x142c286849f081a 0x960888077097e 0x2ec20b806f1201 0x394c5ff8e870252))) (q (q (w 0x6bc0888077004a 0x2f406b8109003e 0x42428a80150eee 0x4e00080290026) (w 0x1b0c0118e491ac5 0x51c0a4875d0ea2 0xa400d81070296 0x196c2d087c48037)) (q (w 0x10346528329114a 0x1c1200fcbff0a1a 0x89437e87031c92 0x3552012c059065a) (w 0x49c38d86f3082e 0x1dc00780c9003e 0x5c01281af0222 0x45408485150d42))))) (q (q (q (q (w 0xa400980170036 0x1dec26c400f8002 0x104c4a6844509ce 0x1c6c391872b018e) (w 0x11c6aa870f0e2a 0x392439240138192 0x32400dc7150e46 0x4a00fc0171982)) (q (w 0x5400f824b015a 0x5c2b880a50a2a 0x2c04480b717ba 0x2e0008029001e) (w 0x3e0118109020d 0x142c75289771809 0xf7c74f812917fe 0x4c06b81248027))) (q (q (w 0x7e0058a4900ee 0x3d3c0b384171c21 0x3b40938e150322 0x2c0838115024a) (w 0x2faa01ec01f002e 0x202201fc0770316 0xef40ae89711c92 0xfc1dc8445018a)) (q (w 0x5c2b8803d00ee 0xa40078515003e 0x3e00580010ba2 0x2c05b809b0025) (w 0x85c149400b801e 0x54087400f802e 0x306400b85150002 0x3064007800b014a)))) (q (q (q (w 0xa405280f500ee 0x2e0058007000a 0x4a40958bff0f21 0x4e0748776801f) (w 0x1d7c3f380450fc9 0x2f40a28997035e 0x434092815b0ae2 0x19343b782d3093e)) (q (w 0x1b4c054810500ee 0xa408180dd0026 0x2a009c04b0152 0x1a7c03e401f90aa) (w 0xe4019800d0122 0xb3c169812501be 0xa413080e30566 0x2c05280130a2a))) (q (q (w 0x3a7a019c01f0002 0xcc09280d5001e 0x2c0528013003e 0x2e005804b0002) (w 0x34042828508e9 0x1bc4714898301b6 0x28402f84fd067a 0xdec398849101c2)) (q (w 0x10bc0c7812506ca 0x145444781290256 0x109c04240138052 0x1f4048883308da) (w 0x18f43208b650ad6 0xb841a282b3062a 0x1cc40508789044a 0xa428a888f06ca)))))) (q (q (q (q (q (w 0x26a41a9401f81c2 0x28641b1849f10b2 0x26c0098675003e 0x2c02880a50002) (w 0x1bcc05d8558803f 0x7c1ef82e10e12 0xa404d801301ae 0x49400580a50002)) (q (w 0x2ffc55487868027 0x206c0938393003f 0xe4c3c3403381da 0xd5c25e8ac6807b) (w 0x3346aa840d007a 0x5c28a80150066 0x29400080130136 0x49c00f40338016))) (q (q (w 0x2c222848506ca 0x3b405e80170136 0x25bc226401f8026 0x7c0668c6107be) (w 0x5c05e803300ce 0x4e092809b0026 0x225407a802b0039 0x2940098005000e)) (q (w 0x1e2a002c00b0052 0x2eac6af80dd0952 0x355a003c0df0052 0x64c2af82a508a2) (w 0x1d643f64013976e 0x89449580af068a 0x39405d840d0842 0x7cc007850b0a1e)))) (q (q (q (w 0x4ba007cc61089a 0x10bc03e800d0126 0x1e6c02b82cf05a6 0x4c40d867901c6) (w 0x1c04d800f0072 0x401480e901aa 0x1400580a50a2a 0x2c0028f7f024a)) (q (w 0xc46228010800b 0x1afc098874b10e6 0x3bc3ae81411af2 0x18402780490202) (w 0x2e011811e800f 0x27a006c0610715 0x32c00b800b0132 0x1402781010002))) (q (q (w 0x36073800c8017 0xf7c4cb808d0185 0x3e03b801718c2 0xc5405980971189) (w 0x3c0958e550027 0x5c13b807700d6 0x3c0d28094801f 0x54006801704ee)) (q (w 0x18402781010052 0x14540008005000e 0x144c010400d8016 0x1c94391870f001f) (w 0x20ec5c940158e3e 0xc540598b65118a 0x193403580151b92 0x5a43d1401d80ee))))) (q (q (q (q (w 0x2200fc7990e66 0x1ac00e807f0f82 0x92c6c182988013 0xd0c18a80b31212) (w 0x1dc32683df002a 0x53c13f8026802b 0x2cc07e80fb0a32 0x39547a78315093e)) (q (w 0x39c02780150256 0x1ac02481db00ee 0x7c00380610012 0x1d82004c101009e) (w 0x142c24f84db0876 0x13c003800917fe 0xf5c35d40078202 0xd1415a8b27040e))) (q (q (w 0x129425080130686 0x6c09580251e9e 0x1dc0b780c903f2 0x5c2b8801f00d6) (w 0x1c00b816f0102 0x4014800b001a 0x14030804f0202 0x3a41c58cb0800f)) (q (w 0x2614780610092 0xd0c702808102d9 0x2a477282b30012 0x18402780490202) (w 0x260528007000a 0x50c2e083a31de9 0x19ac5f384688017 0xec07f88250a32)))) (q (q (q (w 0xb41588019009a 0xa3c0248cb11e96 0x4ba006c0e900c2 0x50c02a800b047e) (w 0x13c0008029001a 0xac4026803b0706 0x1246588f4b005a 0x2e0748061051e)) (q (w 0x2ffc1a180731c09 0x32c407f82b30016 0x18402780490202 0x294003828f000a) (w 0x12405540098012 0x9d40b6400b80c2 0xd41208086801b 0x64420685071e9e))) (q (q (w 0xc3c6806502da 0x46c03b814303b6 0x2c00684e117fe 0xa400380a50012) (w 0x13c02481010002 0x2640084003800a 0x35f43a5800f10e6 0x52c0a4813106d6)) (q (w 0x28c07786bf028e 0x12408080010052 0xfbc001800500c2 0x6ac4af40018006) (w 0x1403080490002 0x40401b40018006 0x1e0008005009e 0x4003802f1de1))))))) (q (w 0x12402780610006 0x50202 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h45 h48 h55 h57 h59 h61 h71 h79 h80 h95 h96 h97 h109 h112 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2511220 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4152,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1126,Z1985,(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185)⟩,⟨(R u80 Z394 80),(R u82 Z1323 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3328⟩,⟨Z618,Z1490,(R u127 Z2425 127),Z3911⟩,⟨Z963,Z1780,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4020⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1184 32),(R u48 Z2029 48),Z3071⟩,⟨(R u65 Z447 65),Z1369,(R u48 Z2224 48),Z3506⟩,⟨(R u80 (R u79 Z757 79) 80),(R u32 Z1512 32),(R u34 (R u18 Z2560 18) 34),Z3933⟩,⟨(R u82 Z1000 82),(R u34 Z1813 34),Z2753,Z4044⟩⟩,⟨⟨(R u1 Z205 1),Z1227,(R u57 (R u45 Z2070 45) 57),(R (R Z3122 u123 123) u128 128)⟩,⟨Z521,(R u32 Z1406 32),Z2258,Z3641⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R Z2641 u119 119) u123 123),Z3955⟩,⟨Z1046,Z1868,Z2794,Z4081⟩⟩,⟨⟨Z281,Z1267,(R u98 Z2145 98),Z3212⟩,⟨(R u79 Z551 79),(R Z1445 u96 96),Z2329,Z3816⟩,⟨Z926,(R u98 Z1742 98),Z2679,Z3996⟩,⟨(R u18 Z1077 18),(R u34 Z1922 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1135,(R (R Z2009 u71 71) u119 119),(R u57 Z2968 57)⟩,⟨Z406,(R u82 Z1332 82),Z2198,Z3390⟩,⟨(R u79 Z645 79),(R Z1494 u95 95),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3916⟩,⟨Z967,Z1791,Z2733,Z4027⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1196 32),Z2041,Z3091⟩,⟨Z455,(R Z1388 u95 95),(R u48 Z2230 48),Z3525⟩,⟨(R u80 (R u79 Z805 79) 80),(R u32 Z1516 32),(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨(R u82 Z1011 82),(R u98 Z1828 98),Z2761,Z4049⟩⟩,⟨⟨(R u1 Z212 1),(R Z1234 u96 96),(R u57 (R u45 Z2083 45) 57),(R u127 Z3165 127)⟩,⟨(R Z533 u15 15),(R u32 Z1413 32),(R Z2271 u112 112),Z3661⟩,⟨(R u82 Z902 82),(R (R (R u32 (R Z1632 u16 16) 32) u64 64) u160 160),(R (R Z2646 u119 119) u123 123),Z3960⟩,⟨Z1053,Z1882,Z2801,Z4093⟩⟩,⟨⟨Z304,(R Z1287 u121 121),(R u98 Z2154 98),(R Z3225 u128 128)⟩,⟨(R u79 Z557 79),Z1453,(R u48 (R u45 Z2333 45) 48),Z3848⟩,⟨Z937,Z1752,Z2690,Z4005⟩,⟨(R u18 Z1087 18),(R u98 Z1942 98),Z2904,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4163,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2015,Z3003⟩,⟨(R u1 Z423 1),Z1343,Z2211,Z3488⟩,⟨(R u79 Z656 79),Z1498,Z2488,Z3921⟩,⟨(R u18 Z972 18),(R Z1795 u97 97),Z2744,Z4032⟩⟩,⟨⟨(R Z165 u2 2),(R u32 Z1202 32),Z2053,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),(R u48 Z2236 48),Z3587⟩,⟨Z830,Z1534,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3943⟩,⟨Z1025,(R u98 Z1839 98),Z2778,Z4057⟩⟩,⟨⟨(R u65 Z227 65),(R u57 Z1245 57),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3195⟩,⟨Z542,Z1428,(R u45 Z2281 45),Z3765⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1669 1) 34),Z2654,Z3984⟩,⟨Z1064,(R (R Z1903 u97 97) u109 109),Z2859,Z4103⟩⟩,⟨⟨Z316,(R u18 Z1297 18),(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨Z585,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 Z2343 48),Z3868⟩,⟨Z948,Z1765,Z2696,Z4009⟩,⟨(R u82 Z1103 82),Z1958,(R (R Z2910 u119 119) u128 128),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2021,(R Z3012 u121 121)⟩,⟨(R u65 Z440 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2220 u123 123),Z3495⟩,⟨(R (R Z694 u16 16) u142 142),(R u32 Z1502 32),(R (R Z2539 u97 97) u121 121),Z3926⟩,⟨(R u18 Z985 18),(R u34 Z1801 34),(R Z2748 u119 119),Z4038⟩⟩,⟨⟨(R Z189 u66 66),Z1214,(R Z2063 u112 112),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z509 u66 66),(R u32 Z1400 32),Z2247,Z3633⟩,⟨(R u18 (R u1 Z840 1) 18),Z1546,Z2623,Z3949⟩,⟨Z1038,(R u45 Z1854 45),Z2783,Z4061⟩⟩,⟨⟨(R Z244 u71 71),(R u57 Z1254 57),(R u34 Z2125 34),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z546,Z1440,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3799⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1736 98),Z2670,Z3991⟩,⟨Z1071,(R u34 Z1911 34),Z2878,Z4109⟩⟩,⟨⟨Z353,(R u18 Z1306 18),Z2174,Z3318⟩,⟨Z600,Z1479,Z2375,Z3901⟩,⟨Z952,Z1770,Z2706,Z4015⟩,⟨(R u82 Z1113 82),(R (R (R Z1979 u47 47) u55 55) u167 167),(R u57 Z2922 57),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4153,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1129,(R Z2005 u119 119),(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185)⟩,⟨Z395,(R u82 Z1325 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3357⟩,⟨(R u45 Z628 45),Z1491,(R u127 (R u79 Z2427 79) 127),Z3912⟩,⟨Z964,Z1781,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4022⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1187 32),(R u48 Z2031 48),Z3085⟩,⟨(R u65 Z449 65),Z1370,Z2226,Z3517⟩,⟨(R u79 Z763 79),(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3934⟩,⟨(R u82 Z1007 82),(R u34 Z1814 34),Z2755,Z4045⟩⟩,⟨⟨(R u1 Z206 1),(R Z1229 u96 96),(R u57 Z2074 57),(R Z3123 u128 128)⟩,⟨Z522,(R u32 Z1407 32),Z2259,Z3642⟩,⟨(R u18 Z890 18),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z2642 u119 119) u123 123),Z3956⟩,⟨Z1048,(R u45 Z1872 45),Z2795,Z4087⟩⟩,⟨⟨Z289,Z1273,(R u98 Z2148 98),Z3220⟩,⟨Z554,(R Z1446 u96 96),(R u48 (R u45 Z2330 45) 48),Z3817⟩,⟨Z934,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680,Z4002⟩,⟨(R u18 Z1081 18),(R u98 Z1932 98),Z2897,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4158,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2010 u71 71) u119 119),(R u57 Z2969 57)⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),Z2200,Z3422⟩,⟨(R u79 Z646 79),(R Z1495 u95 95),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3917⟩,⟨Z969,Z1792,Z2734,Z4028⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1197 32),Z2043,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z491,(R (R Z1389 u95 95) u123 123),Z2231,Z3546⟩,⟨(R u80 (R u79 Z808 79) 80),Z1525,(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨(R u82 Z1012 82),(R u98 Z1829 98),Z2767,Z4051⟩⟩,⟨⟨(R u1 Z213 1),Z1235,Z2094,(R (R Z3175 u109 109) u121 121)⟩,⟨(R Z534 u15 15),Z1418,(R Z2272 u112 112),Z3691⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1663 1) 34),Z2647,Z3981⟩,⟨Z1057,Z1894,Z2802,Z4095⟩⟩,⟨⟨Z306,Z1288,(R u98 Z2157 98),(R Z3226 u128 128)⟩,⟨Z558,Z1455,(R u45 Z2339 45),Z3849⟩,⟨Z938,Z1754,Z2691,Z4006⟩,⟨(R u18 Z1088 18),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),Z4122⟩⟩⟩,⟨⟨⟨⟨Z88,Z4164,Z88,Z88⟩,Z1156,(R u48 Z2016 48),Z3004⟩,⟨(R u1 Z426 1),Z1344,(R Z2217 u123 123),Z3489⟩,⟨(R u79 Z658 79),(R Z1499 u95 95),(R u57 Z2499 57),Z3922⟩,⟨(R u18 Z974 18),(R Z1796 u97 97),Z2745,Z4033⟩⟩,⟨⟨Z172,Z1205,Z2056,Z3111⟩,⟨Z501,Z1394,(R u48 Z2240 48),Z3602⟩,⟨(R u18 (R u1 Z833 1) 18),Z1535,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3944⟩,⟨Z1027,(R u98 Z1840 98),Z2779,Z4058⟩⟩,⟨⟨(R u65 Z237 65),Z1247,Z2117,Z3197⟩,⟨(R u79 Z543 79),Z1429,(R u45 Z2283 45),Z3773⟩,⟨(R u82 Z910 82),(R u34 Z1716 34),Z2655,Z3985⟩,⟨Z1065,Z1905,Z2871,Z4106⟩⟩,⟨⟨Z319,(R u18 Z1299 18),(R u98 Z2163 98),(R u127 Z3255 127)⟩,⟨(R u80 Z592 80),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u48 Z2344 48),Z3895⟩,⟨Z949,Z1766,Z2697,Z4010⟩,⟨(R u82 Z1107 82),Z1959,(R Z2911 u128 128),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u48 Z2025 48),(R Z3013 u121 121)⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2221 u123 123),Z3496⟩,⟨(R (R Z695 u16 16) u142 142),(R u32 Z1503 32),Z2541,Z3928⟩,⟨(R u82 Z997 82),(R u34 Z1802 34),(R Z2749 u119 119),Z4039⟩⟩,⟨⟨(R Z190 u66 66),Z1215,Z2064,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z510 u66 66),(R u32 Z1401 32),Z2252,Z3635⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1547 u96 96),Z2624,Z3950⟩,⟨Z1039,(R u45 Z1860 45),Z2787,Z4063⟩⟩,⟨⟨Z275,Z1256,(R u34 Z2128 34),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z547,(R Z1441 u96 96),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3800⟩,⟨Z917,(R u98 Z1737 98),Z2671,Z3993⟩,⟨Z1072,(R u34 Z1916 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4110⟩⟩,⟨⟨Z369,(R u82 Z1316 82),Z2179,Z3319⟩,⟨(R u80 Z604 80),Z1480,(R (R Z2377 u109 109) u112 112),Z3902⟩,⟨Z960,Z1777,Z2707,Z4016⟩,⟨(R u82 Z1114 82),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u57 Z2932 57),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1130,(R (R Z2007 u71 71) u119 119),Z2965⟩,⟨(R u80 Z399 80),(R u82 Z1328 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3359⟩,⟨(R u45 Z637 45),Z1492,(R u127 (R u79 Z2428 79) 127),Z3913⟩,⟨Z965,Z1789,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4023⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1190 32),Z2034,Z3086⟩,⟨(R u65 Z450 65),Z1375,(R u48 Z2228 48),Z3521⟩,⟨(R (R u79 (R Z776 u71 71) 79) u95 95),(R u32 Z1514 32),(R u98 (R u82 Z2577 82) 98),Z3935⟩,⟨(R u82 Z1009 82),(R u98 Z1826 98),Z2756,Z4046⟩⟩,⟨⟨(R u1 Z207 1),(R Z1232 u96 96),(R u57 (R u45 Z2076 45) 57),(R u127 Z3152 127)⟩,⟨Z528,(R u32 Z1411 32),Z2265,Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R Z2644 u123 123),Z3957⟩,⟨Z1051,Z1875,Z2799,Z4088⟩⟩,⟨⟨(R Z298 u66 66),(R Z1285 u121 121),(R u98 Z2151 98),Z3221⟩,⟨(R u79 Z555 79),Z1447,(R u48 (R u45 Z2331 45) 48),Z3823⟩,⟨Z935,Z1746,Z2681,Z4003⟩,⟨(R u18 Z1082 18),(R u98 Z1936 98),Z2898,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2011,(R u57 Z2972 57)⟩,⟨(R u1 Z420 1),Z1337,Z2201,Z3428⟩,⟨(R u79 Z647 79),(R Z1496 u95 95),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3918⟩,⟨Z970,(R Z1793 u97 97),Z2735,Z4029⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1199 32),Z2044,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z492,(R (R Z1390 u95 95) u123 123),Z2233,Z3561⟩,⟨(R u80 Z814 80),Z1532,Z2594,Z3941⟩,⟨Z1021,(R u98 Z1836 98),Z2768,Z4053⟩⟩,⟨⟨(R u65 Z225 65),(R u57 Z1239 57),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3177⟩,⟨(R u79 Z539 79),Z1423,(R Z2274 u112 112),Z3726⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1666 1) 34),Z2652,Z3982⟩,⟨Z1058,(R (R Z1899 u97 97) u109 109),Z2804,Z4099⟩⟩,⟨⟨Z307,(R u18 Z1290 18),(R u98 Z2158 98),(R Z3227 u128 128)⟩,⟨Z562,Z1464,(R u48 Z2341 48),Z3854⟩,⟨Z940,Z1763,Z2693,Z4007⟩,⟨(R u18 Z1089 18),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4167,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1176 u71 71) u95 95),(R u48 Z2019 48),Z3007⟩,⟨(R u65 Z434 65),Z1349,Z2218,Z3491⟩,⟨(R Z669 u109 109),Z1500,Z2511,Z3923⟩,⟨(R u18 Z981 18),Z1799,Z2746,Z4034⟩⟩,⟨⟨Z173,Z1211,(R Z2058 u112 112),Z3112⟩,⟨Z504,(R u32 Z1395 32),(R u48 Z2241 48),Z3613⟩,⟨(R u18 (R u1 Z836 1) 18),Z1536,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3945⟩,⟨Z1032,(R u98 Z1841 98),Z2781,Z4059⟩⟩,⟨⟨(R u65 Z238 65),(R u57 Z1248 57),(R u34 Z2119 34),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z544 79),Z1430,(R u45 Z2285 45),Z3774⟩,⟨(R u82 Z912 82),(R u34 (R Z1729 u2 2) 34),Z2656,Z3986⟩,⟨Z1069,(R u34 Z1906 34),Z2872,Z4107⟩⟩,⟨⟨(R Z321 u15 15),(R u18 Z1302 18),Z2166,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u80 Z597 80),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u48 Z2345 48),Z3896⟩,⟨Z950,Z1768,Z2699,Z4013⟩,⟨(R u82 Z1108 82),Z1965,(R u57 Z2920 57),Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u48 Z2026 48),(R Z3015 u121 121)⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2222 u123 123),Z3498⟩,⟨Z722,(R u32 Z1504 32),(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨(R u82 Z998 82),(R u34 Z1810 34),(R Z2750 u119 119),Z4042⟩⟩,⟨⟨(R Z191 u66 66),Z1218,(R u45 Z2065 45),(R (R Z3120 u123 123) u128 128)⟩,⟨Z512,Z1403,Z2253,Z3637⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1552 u96 96),Z2630,Z3953⟩,⟨Z1043,(R u45 Z1866 45),Z2788,Z4064⟩⟩,⟨⟨Z276,Z1262,(R u34 Z2132 34),Z3208⟩,⟨Z548,(R Z1442 u96 96),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3810⟩,⟨Z922,(R u98 Z1739 98),Z2673,Z3994⟩,⟨Z1074,(R u34 Z1917 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4112⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R u82 Z1319 82),Z2185,Z3325⟩,⟨(R u80 Z610 80),Z1481,(R (R Z2378 u109 109) u112 112),Z3906⟩,⟨Z961,Z1778,Z2710,Z4017⟩,⟨(R u82 Z1115 82),(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1132,(R (R Z2008 u71 71) u119 119),(R u57 Z2966 57)⟩,⟨(R Z402 u71 71),(R u82 Z1329 82),Z2197,Z3384⟩,⟨(R u45 Z638 45),Z1493,(R u48 Z2446 48),Z3914⟩,⟨Z966,Z1790,Z2731,Z4026⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1191 32),Z2040,Z3087⟩,⟨(R u65 Z452 65),Z1381,(R u48 Z2229 48),Z3524⟩,⟨(R u80 (R u79 Z804 79) 80),(R u32 Z1515 32),(R u98 (R u82 Z2583 82) 98),Z3936⟩,⟨(R u82 Z1010 82),(R u98 Z1827 98),Z2757,Z4048⟩⟩,⟨⟨(R u1 Z211 1),(R Z1233 u96 96),(R u45 Z2077 45),(R u127 Z3154 127)⟩,⟨Z532,(R u32 Z1412 32),Z2269,Z3651⟩,⟨(R u82 Z901 82),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z2645 u119 119) u123 123),Z3959⟩,⟨Z1052,Z1881,Z2800,Z4091⟩⟩,⟨⟨(R Z299 u66 66),(R Z1286 u121 121),(R u98 Z2152 98),(R Z3224 u128 128)⟩,⟨(R u79 Z556 79),Z1452,(R u48 (R u45 Z2332 45) 48),Z3847⟩,⟨Z936,Z1751,Z2682,Z4004⟩,⟨(R u18 Z1083 18),(R u98 Z1937 98),Z2901,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u48 Z2013 48),Z2991⟩,⟨(R u1 Z421 1),Z1341,Z2205,Z3430⟩,⟨Z652,(R Z1497 u95 95),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3920⟩,⟨(R u18 Z971 18),(R Z1794 u97 97),Z2736,Z4030⟩⟩,⟨⟨(R Z139 u71 71),(R u32 Z1200 32),Z2047,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),(R u48 Z2235 48),Z3582⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1533,Z2598,Z3942⟩,⟨Z1023,(R u98 Z1837 98),Z2776,Z4054⟩⟩,⟨⟨(R u65 Z226 65),(R u57 Z1242 57),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3194⟩,⟨Z541,Z1424,(R Z2275 u112 112),Z3756⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1668 1) 34),Z2653,Z3983⟩,⟨Z1063,(R (R Z1900 u97 97) u109 109),Z2805,Z4101⟩⟩,⟨⟨Z310,(R u18 Z1293 18),(R u98 Z2160 98),Z3228⟩,⟨Z565,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u48 Z2342 48),Z3866⟩,⟨Z941,Z1764,Z2694,Z4008⟩,⟨(R u18 Z1094 18),(R u98 Z1950 98),(R (R Z2909 u119 119) u128 128),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1177 u95 95) u119 119),(R u48 Z2020 48),Z3010⟩,⟨(R u65 Z437 65),Z1355,(R Z2219 u123 123),Z3493⟩,⟨Z671,(R u32 Z1501 32),(R (R Z2538 u97 97) u121 121),Z3924⟩,⟨(R u18 Z983 18),(R u34 Z1800 34),(R Z2747 u119 119),Z4036⟩⟩,⟨⟨Z175,Z1212,(R Z2059 u112 112),Z3117⟩,⟨(R Z507 u66 66),(R u32 Z1399 32),(R u48 Z2242 48),Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),Z1545,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3947⟩,⟨Z1037,Z1852,Z2782,Z4060⟩⟩,⟨⟨(R u65 Z239 65),(R u57 Z1251 57),(R u34 Z2122 34),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z545 79),Z1436,(R u45 Z2294 45),Z3794⟩,⟨(R u82 Z914 82),(R u98 Z1735 98),Z2665,Z3989⟩,⟨Z1070,(R u34 Z1910 34),Z2875,Z4108⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1303 18),Z2170,Z3317⟩,⟨(R u80 Z598 80),Z1478,Z2374,Z3900⟩,⟨Z951,Z1769,Z2700,Z4014⟩,⟨(R u82 Z1109 82),Z1971,(R u57 Z2921 57),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R u48 Z2028 48),(R Z3016 u121 121)⟩,⟨(R u65 Z446 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2223,Z3500⟩,⟨(R u80 (R u79 Z754 79) 80),Z1510,(R u34 (R u18 Z2557 18) 34),Z3932⟩,⟨(R u82 Z999 82),(R u34 Z1811 34),(R Z2752 u119 119),Z4043⟩⟩,⟨⟨Z194,Z1224,(R u57 Z2067 57),(R Z3121 u123 123)⟩,⟨Z516,Z1404,Z2257,Z3639⟩,⟨(R u82 (R u65 Z864 65) 82),(R u32 Z1617 32),Z2636,Z3954⟩,⟨Z1044,(R u45 Z1867 45),Z2793,Z4079⟩⟩,⟨⟨Z277,Z1264,(R u34 Z2134 34),Z3211⟩,⟨(R u79 Z550 79),(R Z1443 u96 96),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3813⟩,⟨Z924,(R u98 Z1740 98),Z2678,Z3995⟩,⟨Z1076,(R u34 Z1918 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4113⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R u82 Z1322 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3327⟩,⟨Z615,Z1482,(R (R Z2379 u109 109) u112 112),Z3907⟩,⟨Z962,Z1779,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4018⟩,⟨(R u82 Z1120 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z4151⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
