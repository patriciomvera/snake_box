import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3825606697) (lf 22951952466) (lf 3424567)) (node (lf 2080514063) (lf 26941189365777) (lf 53332555735073) (lf 3457387)) (node (lf 2080563219) (lf 32439015923739) (lf 62129722712109) (lf 133051108442136)) (node (lf 121506572230805) (lf 14832738507) (lf 16712016057) (lf 128654538260526))) (node (node (lf 9597689991) (lf 32438747488267) (lf 136904298930389) (lf 3178821)) (node (lf 711647915559436422) (lf 16174686381) (lf 1053967672365564066) (lf 3309941)) (node (lf 84628054252200188107210760) (lf 1515697) (lf 13577380161131920359472) (lf 133051376877596)) (node (lf 10671571094) (lf 7583965261) (lf 3162371) (lf 14631329882))) (node (node (lf 900812294115631238) (lf 8633859947400709554314) (lf 1558296054712582170) (lf 3293523)) (node (lf 936845489248256136) (lf 1089973376486105250) (lf 1908841) (lf 3473791)) (node (lf 50029859676187) (lf 1876173) (lf 1666395090623021106) (lf 136350046027806)) (node (lf 1335331) (lf 132506252353681) (lf 3326229) (lf 128657491050586))) (node (node (lf 13624369291) (lf 15906218125) (lf 68725718605853) (lf 3408225)) (node (lf 7748434236364146507923) (lf 170427658059798) (lf 58830516477995) (lf 131951059927056)) (node (lf 120407194820755) (lf 7181393995) (lf 134706483601589) (lf 15704809578)) (node (lf 1482925) (lf 5973385299) (lf 3309861) (lf 16241279077)))) (node (node (node (lf 1597575) (lf 12416524455) (lf 1777753) (lf 3178809)) (node (lf 3154239499) (lf 62125695688721) (lf 12987084341976316379168) (lf 3285391)) (node (lf 2080563207) (lf 1414162721943142426) (lf 68726792233005) (lf 10469269532)) (node (lf 14832345229) (lf 15906513101) (lf 68727329366109) (lf 11677958190))) (node (node (lf 11208351879) (lf 90067113590792198824411146) (lf 123709622395033) (lf 3342661)) (node (lf 26940249612303) (lf 8855234388183685070992) (lf 860261) (lf 3424633)) (node (lf 119309428007061) (lf 811075) (lf 132506990739664) (lf 10940039198)) (node (lf 18144022470681) (lf 7584096337) (lf 3326211) (lf 1597541))) (node (node (lf 2885804043) (lf 3288703019) (lf 120960977617098) (lf 3424599)) (node (lf 3422773267) (lf 7852171315) (lf 8121032777) (lf 85771570872336)) (node (lf 32437673615371) (lf 5973352521) (lf 16309313715) (lf 12482723875)) (node (lf 811043) (lf 6107603027) (lf 3522845) (lf 14630748250))) (node (node (lf 24740957921293) (lf 25841409253391) (lf 123709890978005) (lf 3539297)) (node (lf 86321931657363) (lf 3825541145) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 120409073868947) (lf 129207314784459) (lf 2031858) (lf 16241680498)) (node (lf 1368103) (lf 7852466261) (lf 3244331) (lf 1015909)))) (node (node (node (lf 1335443) (lf 15637815465) (lf 8120967257) (lf 3326265)) (node (lf 3154370575) (lf 132503030849709) (lf 123709823844560) (lf 3482023)) (node (lf 87421443301511) (lf 102816351084699) (lf 132507057873069) (lf 10469531676)) (node (lf 18144022454287) (lf 15906480269) (lf 1711438235534458972) (lf 123157785346106))) (node (node (lf 40133852274697) (lf 129204361732267) (lf 1008925627771322520) (lf 3359055)) (node (lf 82209907429036952849072136) (lf 63225878454323) (lf 1908965) (lf 3375485)) (node (lf 972878684850667668) (lf 11953940565911115726914) (lf 1085497268139327664) (lf 13087522846)) (node (lf 53328528793625) (lf 53331750395921) (lf 3514795) (lf 16107724912))) (node (node (lf 5033517067) (lf 1417387) (lf 990912328639266970) (lf 3178841)) (node (lf 10403094675) (lf 1515701) (lf 108807751488355205353373736) (lf 102264245534736)) (node (lf 87421711769747) (lf 15638077641) (lf 2007157) (lf 14630469667)) (node (lf 1859747) (lf 7718199315) (lf 3473695) (lf 131956428636256))) (node (node (lf 112710479126669) (lf 1360112928808026126) (lf 121510733389981) (lf 3342691)) (node (lf 117108525703317) (lf 12416622745) (lf 129758144512202) (lf 95667712540696)) (node (lf 8043618172539944263826) (lf 1679437) (lf 66528305946681) (lf 1335420)) (node (lf 385063) (lf 14832836821) (lf 3408175) (lf 136355146301546)))) (node (node (node (lf 1543626759) (lf 1400875) (lf 66526963769429) (lf 3506491)) (node (lf 96216999387271) (lf 11879702673) (lf 123709823844560) (lf 3424627)) (node (lf 1253401) (lf 1532061) (lf 70926084186161) (lf 10469810204)) (node (lf 1288047087694594062) (lf 22415015950) (lf 8658067553) (lf 131953878499386))) (node (node (lf 92919001391241) (lf 129205167055019) (lf 51133398212635) (lf 3490127)) (node (lf 114908697043081) (lf 92487031319405306755432466) (lf 24025825378) (lf 3359103)) (node (lf 1269787) (lf 1679561) (lf 63228563054643) (lf 15369224222)) (node (lf 53328528777233) (lf 123709085556881) (lf 3178765) (lf 1597564))) (node (node (lf 10403045515) (lf 11879686285) (lf 68725987057755) (lf 3473755)) (node (lf 14161207443) (lf 3825524759) (lf 1080992018976014504) (lf 123154966773776)) (node (lf 120407060603027) (lf 15638012041) (lf 68727597867093) (lf 1876003)) (node (lf 1482915) (lf 1089990970819895490) (lf 3293473) (lf 15704342629))) (node (node (lf 17043571204103) (lf 96768768688270) (lf 995415378645057692) (lf 3506535)) (node (lf 1237015) (lf 16711622825) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 10478164982626875818004) (lf 7315529805) (lf 13872528070710125068344) (lf 119858445107246)) (node (lf 92370185240710) (lf 14832803989) (lf 3522863) (lf 16107143280))))) (node (node (node (node (lf 1138823) (lf 7046897705) (lf 188022394601494) (lf 3473719)) (node (lf 3154255887) (lf 62125695688749) (lf 53332287299617) (lf 3506539)) (node (lf 2080563219) (lf 172627285393450) (lf 68726792478765) (lf 136349643374616)) (node (lf 10537361549) (lf 15906480331) (lf 16711884985) (lf 131953073193006))) (node (node (lf 10134560903) (lf 58827831894059) (lf 123709622493337) (lf 3227973)) (node (lf 783705509597364358) (lf 11879653521) (lf 1089996469384528034) (lf 3252619)) (node (lf 119307280507029) (lf 1507504) (lf 132507057856721) (lf 136349911810076)) (node (lf 10671571086) (lf 6510223433) (lf 3187075) (lf 15033172035))) (node (node (lf 900812294652502150) (lf 8633913990596238000266) (lf 1558295504352788506) (lf 3342675)) (node (lf 936845489248239752) (lf 1089970077883973778) (lf 8121098345) (lf 3506559)) (node (lf 50031738724379) (lf 1876181) (lf 16443662563) (lf 10604216350)) (node (lf 319523) (lf 1008921229187940496) (lf 3490073) (lf 131956025983066))) (node (node (lf 13624500363) (lf 1433647) (lf 68725987057749) (lf 3440993)) (node (lf 15944596496403) (lf 1515577) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 102815008776331) (lf 6107521035) (lf 1103514964915290292) (lf 16107044899)) (node (lf 1876141) (lf 6241820755) (lf 3326245) (lf 16242221170)))) (node (node (node (lf 1204363) (lf 15637749927) (lf 6510288981) (lf 3211577)) (node (lf 25840603750407) (lf 62125695672337) (lf 12987084341976047943712) (lf 3375473)) (node (lf 253975) (lf 12550824107) (lf 110016382146554406048989228) (lf 10940022812)) (node (lf 990878240020267148) (lf 14027432077) (lf 14020102025498824900700) (lf 12482797626))) (node (node (lf 11208417415) (lf 90068884478223274941366282) (lf 136904298930329) (lf 3162443)) (node (lf 44532435656719) (lf 1466419) (lf 893029) (lf 3449251)) (node (lf 119309428007049) (lf 1663171) (lf 132506990739632) (lf 95668115193886)) (node (lf 18144022470673) (lf 6510223377) (lf 3350935) (lf 1876163))) (node (node (lf 5033287691) (lf 7315234859) (lf 990912328639266970) (lf 3473751)) (node (lf 5570256915) (lf 7852204085) (lf 8121032745) (lf 86871082516496)) (node (lf 50031738740763) (lf 7047094345) (lf 16309182643) (lf 12483584058)) (node (lf 1368227) (lf 7718215763) (lf 3359007) (lf 15033213024))) (node (node (lf 9887797121270329483274) (lf 1360113478899417126) (lf 123709890977997) (lf 3162467)) (node (lf 99516071190675) (lf 8120639529) (lf 130307900334283) (lf 86871619387416)) (node (lf 120409073868939) (lf 129207314768011) (lf 2039929) (lf 16643981347)) (node (lf 3154452519) (lf 7852499029) (lf 3309867) (lf 1876092)))) (node (node (node (lf 1597587) (lf 12416524425) (lf 6510288921) (lf 3391803)) (node (lf 87420906365067) (lf 11879702697) (lf 15101296856) (lf 3506545)) (node (lf 86871620378770) (lf 102816283967642) (lf 1067481769849749676) (lf 13087506460)) (node (lf 18144022421519) (lf 5436432399) (lf 3129472) (lf 12483076154))) (node (node (lf 84122371432583) (lf 129205167038635) (lf 1117012018828214424) (lf 3408207)) (node (lf 114908697059469) (lf 3959840787) (lf 1941733) (lf 3391869)) (node (lf 7969822186296669536392) (lf 1646787) (lf 1990771) (lf 119857371365406)) (node (lf 53328528793617) (lf 62128917192777) (lf 3547567) (lf 16241279043))) (node (node (lf 9597722763) (lf 11611234445) (lf 120410617757850) (lf 3359067)) (node (lf 12013707411) (lf 1482901) (lf 136905372803273) (lf 9664225296)) (node (lf 87421711769739) (lf 14027399305) (lf 68727597867123) (lf 14631067738)) (node (lf 10773348927599370633250) (lf 102158438020455122562727954) (lf 3490079) (lf 133055940280416))) (node (node (lf 918828891648401546) (lf 97318524510351) (lf 123709890928797) (lf 3359079)) (node (lf 954862087250813074) (lf 16711622837) (lf 129758144512170) (lf 102264782405656)) (node (lf 8043618172539944263818) (lf 5436448843) (lf 66527500640313) (lf 102266258800686)) (node (lf 319495) (lf 16443449557) (lf 3440943) (lf 15704490090)))) (node (node (node (lf 2617368583) (lf 32438747504683) (lf 66526963769417) (lf 3522875)) (node (lf 96217938927759) (lf 16174686383) (lf 1859683) (lf 3506547)) (node (lf 48929945346057) (lf 1482909) (lf 13577380161132188991568) (lf 15369207836)) (node (lf 1288047087694561294) (lf 22414966798) (lf 8658034801) (lf 133053390143546))) (node (node (lf 110511187435657) (lf 129204361715851) (lf 50033349713947) (lf 3539279)) (node (lf 114910844559497) (lf 102816485367955) (lf 196819561496614) (lf 3383707)) (node (lf 17044376608787) (lf 1745097) (lf 1666395641519816786) (lf 128653464518686)) (node (lf 53328528744465) (lf 132506252353737) (lf 3375377) (lf 123159932829786))) (node (node (lf 11476787339) (lf 15906250925) (lf 53332555816989) (lf 3490139)) (node (lf 12013756563) (lf 170428060811302) (lf 1117020815994978472) (lf 9664503824)) (node (lf 120407060603019) (lf 1663051) (lf 68727597867061) (lf 1335397)) (node (lf 1417385) (lf 981901281160872082) (lf 3178789) (lf 15705350250))) (node (node (lf 25839664226311) (lf 96768768655502) (lf 1008927826794610844) (lf 3539303)) (node (lf 2080579607) (lf 16711622809) (lf 129207784521898) (lf 15369175064)) (node (lf 10478164982626875817996) (lf 7315628109) (lf 13872528070709319761976) (lf 123156980039726)) (node (lf 1384489) (lf 16443416725) (lf 3309875) (lf 136355683172466))))) (node (node (node (node (lf 1204359) (lf 89464347826477860678582280) (lf 22951952406) (lf 3506487)) (node (lf 25840603750411) (lf 26941189333009) (lf 12987084341976316444752) (lf 3244397)) (node (lf 188435) (lf 172627285393434) (lf 68727060930637) (lf 10201563160)) (node (lf 121506572181645) (lf 13758980237) (lf 1121530463204868280) (lf 133052584837166))) (node (node (lf 11208302727) (lf 58827026554891) (lf 136903762026649) (lf 3260741)) (node (lf 783713206178758790) (lf 16174686377) (lf 1876069) (lf 3375481)) (node (lf 101715094462601) (lf 614467) (lf 132507057660081) (lf 10469998620)) (node (lf 10671538318) (lf 7583965257) (lf 3227907) (lf 15033983072))) (node (node (lf 1138699) (lf 8633913991695749628042) (lf 121510733439131) (lf 3359063)) (node (lf 1204243) (lf 1482805) (lf 7584161865) (lf 3539327)) (node (lf 32437673615379) (lf 1026937276964864194) (lf 16443662547) (lf 11677319203)) (node (lf 352291) (lf 1080978823225868432) (lf 3440925) (lf 133055537627226))) (node (node (lf 7453250302387237781643) (lf 26941189349415) (lf 68725987057741) (lf 3490145)) (node (lf 29139004497941) (lf 3825639449) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 120407194820747) (lf 7181262859) (lf 1117027413064843444) (lf 16107462768)) (node (lf 1876149) (lf 7852433491) (lf 3522857) (lf 16643981413)))) (node (node (node (lf 1335435) (lf 12416589993) (lf 8120901717) (lf 3277113)) (node (lf 2080497671) (lf 62125695639569) (lf 123709890961617) (lf 3441009)) (node (lf 188423) (lf 12550824091) (lf 110016824868412175078228012) (lf 95667980976156)) (node (lf 1302559) (lf 15906611405) (lf 1711438235534524524) (lf 13087752250))) (node (node (lf 13745036271623) (lf 90068884532266470469812234) (lf 136903761928345) (lf 3244363)) (node (lf 44533509398537) (lf 3959857203) (lf 958565) (lf 3187075)) (node (lf 828746454143238280) (lf 1728707) (lf 132506990543024) (lf 102265185058846)) (node (lf 53328528793629) (lf 7583965201) (lf 3449251) (lf 15705071722))) (node (node (lf 2885902347) (lf 7315267629) (lf 120960977617050) (lf 3490135)) (node (lf 5570453523) (lf 1482931) (lf 66528037642313) (lf 10939924496)) (node (lf 50031738707987) (lf 7047159881) (lf 133605898215603) (lf 1597475)) (node (lf 1400995) (lf 7718264915) (lf 3408159) (lf 15369764960))) (node (node (lf 95117487743115) (lf 1360113478899417102) (lf 123709890977949) (lf 3260771)) (node (lf 117108525670547) (lf 8120639513) (lf 130307900137643) (lf 10200834072)) (node (lf 6862900449933387776138) (lf 981896882577490058) (lf 66528306077785) (lf 16644333688)) (node (lf 335911) (lf 14564368595) (lf 3326251) (lf 131957099724906)))) (node (node (node (lf 873787397950750854) (lf 15637881001) (lf 8120901705) (lf 3440955)) (node (lf 96216999387275) (lf 97318524493969) (lf 15101296848) (lf 3359091)) (node (lf 83573018345606) (lf 1532085) (lf 1080994217999302828) (lf 119857237147676)) (node (lf 17044242358287) (lf 22415016010) (lf 8658067577) (lf 15369453626))) (node (node (lf 92918464454791) (lf 129204227498123) (lf 1794139) (lf 3440975)) (node (lf 97316511015049) (lf 7718002739) (lf 2007269) (lf 3416479)) (node (lf 972878684850667656) (lf 1679555) (lf 64329148555347) (lf 123155906297886)) (node (lf 18143888220177) (lf 62128917192721) (lf 3383707) (lf 16241942642))) (node (node (lf 10403029131) (lf 15906218155) (lf 1810525) (lf 3391835)) (node (lf 10403111059) (lf 2007221) (lf 136905372803241) (lf 13087408144)) (node (lf 102815008792731) (lf 15638143177) (lf 68727329415253) (lf 15033172003)) (node (lf 1384611) (lf 133605361361107) (lf 3522847) (lf 136354475212896))) (node (node (lf 918828892453707914) (lf 792729753094504590) (lf 123709890863261) (lf 3424615)) (node (lf 954862087519248530) (lf 136901614280857) (lf 1062978719843958954) (lf 13087473688)) (node (lf 8043618171440365453450) (lf 6241755211) (lf 13872528070710125199448) (lf 11677491246)) (node (lf 96218610196615) (lf 14564368533) (lf 3457327) (lf 133057014022256)))) (node (node (node (lf 2617434119) (lf 58827026571307) (lf 66526963769369) (lf 3350935)) (node (lf 96217938911371) (lf 132503030849681) (lf 7718396003) (lf 3178869)) (node (lf 48932092846103) (lf 1417373) (lf 13577380161132188991536) (lf 128653330300956)) (node (lf 1288046537603203086) (lf 1712209) (lf 8658034785) (lf 136351925076026))) (node (node (lf 110512261177481) (lf 129205167022219) (lf 1558296054712647754) (lf 3162451)) (node (lf 792713258540826760) (lf 133603213598867) (lf 24025825318) (lf 3408255)) (node (lf 17044376608779) (lf 1876169) (lf 1666395641519816754) (lf 131951999451166)) (node (lf 10625756950164884652048) (lf 123709085524113) (lf 3522833) (lf 14630559834))) (node (node (lf 13624270987) (lf 1417357) (lf 68725718605909) (lf 3318163)) (node (lf 14161240211) (lf 170428060811286) (lf 1925227) (lf 15369109520)) (node (lf 120409073885339) (lf 6107537483) (lf 112434528969722038816768052) (lf 1876131)) (node (lf 1482921) (lf 1089987672217763986) (lf 3195173) (lf 16107044965))) (node (node (lf 1140973575) (lf 96218677297294) (lf 1843297) (lf 3309929)) (node (lf 2080579607) (lf 1116994424494424216) (lf 1941613) (lf 128653061865496)) (node (lf 10478164982626875768844) (lf 7315496973) (lf 16712114409) (lf 11677769774)) (node (lf 3825541159) (lf 9003002018649834406036) (lf 3359031) (lf 16241361010))))) (node (node (node (node (lf 1335431) (lf 11879653543) (lf 22951903254) (lf 3522871)) (node (lf 2080497675) (lf 62125695688745) (lf 12987084341976316444704) (lf 3309933)) (node (lf 2080563207) (lf 172627285327898) (lf 68727060930605) (lf 86871887822876)) (node (lf 14832345237) (lf 14832771277) (lf 70926889558125) (lf 136351119769646))) (node (node (lf 10134610055) (lf 58827831861259) (lf 136904298930377) (lf 3293509)) (node (lf 1187857) (lf 16174686353) (lf 827491) (lf 3408249)) (node (lf 119309428007063) (lf 680003) (lf 132506789224625) (lf 10603487262)) (node (lf 87421510402190) (lf 5436416017) (lf 3293443) (lf 1876035))) (node (node (lf 1812062219) (lf 1417261) (lf 121510733373595) (lf 3408215)) (node (lf 5570224147) (lf 3825639475) (lf 7584161833) (lf 83572547584016)) (node (lf 50029859659795) (lf 1646665) (lf 16309313747) (lf 11678277678)) (node (lf 417827) (lf 1728595) (lf 3490077) (lf 136354072559706))) (node (node (lf 15944059559947) (lf 26941189316623) (lf 68725987057693) (lf 3514795)) (node (lf 10182981059645284720658) (lf 8120639541) (lf 1630362445917274154) (lf 9664692240)) (node (lf 120409073901723) (lf 99740291233316286277107722) (lf 2040051) (lf 16241279011)) (node (lf 1026919682631073954) (lf 6241853525) (lf 3162411) (lf 16644874360)))) (node (node (node (lf 1597579) (lf 11879653513) (lf 6510288969) (lf 3309881)) (node (lf 3154239495) (lf 11879702701) (lf 123709823844560) (lf 3457393)) (node (lf 87421443301523) (lf 12550758555) (lf 132507057873101) (lf 102265050841116)) (node (lf 18144022454295) (lf 14832738445) (lf 1711438235534524508) (lf 119859250413626))) (node (node (lf 22541666230281) (lf 102816082665643) (lf 1117015867454554312) (lf 3342667)) (node (lf 82209907429036952849072140) (lf 7717953587) (lf 1876195) (lf 3219847)) (node (lf 972861642219094152) (lf 1859779) (lf 132506722107568) (lf 10603749406)) (node (lf 18144022437905) (lf 62128917192781) (lf 3482023) (lf 16107044931))) (node (node (lf 5033385995) (lf 11879686315) (lf 120960977551514) (lf 3539287)) (node (lf 10134659219) (lf 12148170901) (lf 66528037642281) (lf 95667175669776)) (node (lf 50031738707979) (lf 14564335817) (lf 1099011914909499570) (lf 1597603)) (node (lf 1466531) (lf 6107586579) (lf 3440927) (lf 128657893703776))) (node (node (lf 95118293082253) (lf 1360113478899384334) (lf 121510733455517) (lf 3309923)) (node (lf 99516339658901) (lf 11511308765289616048152) (lf 129207851638955) (lf 10939990040)) (node (lf 8043492070650799079562) (lf 1053954476615417994) (lf 66528306077753) (lf 1015843)) (node (lf 3154436103) (lf 14832804051) (lf 3359023) (lf 133056611369066)))) (node (node (node (lf 1105927) (lf 15637749897) (lf 8120901657) (lf 3473723)) (node (lf 87420906365063) (lf 132503030849705) (lf 15101264080) (lf 3391859)) (node (lf 86871620378758) (lf 1532077) (lf 1974385) (lf 123155772080156)) (node (lf 1288047087694594070) (lf 183623811153934) (lf 8658067569) (lf 128655343566906))) (node (node (lf 92919001325703) (lf 102816082649227) (lf 51133398278219) (lf 3457359)) (node (lf 114908697059465) (lf 7717937171) (lf 7047241767) (lf 3506557)) (node (lf 972878684850651272) (lf 1745091) (lf 64329148424243) (lf 10604027934)) (node (lf 53328528777241) (lf 132506252353741) (lf 3522823) (lf 16644595832))) (node (node (lf 13624254603) (lf 1450157) (lf 53332555817037) (lf 3440987)) (node (lf 12013723795) (lf 3825623063) (lf 132506789159081) (lf 119856431841296)) (node (lf 120407194837147) (lf 14564270217) (lf 68727329415221) (lf 15033720928)) (node (lf 1417379) (lf 133605361344659) (lf 3244321) (lf 15033401440))) (node (node (lf 1171471) (lf 96768768688294) (lf 1008927827197329612) (lf 3457383)) (node (lf 954862087519273109) (lf 12416524441) (lf 129758144315562) (lf 119856968712216)) (node (lf 1286173) (lf 6241787981) (lf 13872528070710125199416) (lf 13087653934)) (node (lf 95668787273890) (lf 16443482325) (lf 3506479) (lf 136355548954736)))) (node (node (node (lf 9666265043505212620807) (lf 58827831877675) (lf 103972048137830297449857048) (lf 3547567)) (node (lf 96217938911367) (lf 11879686289) (lf 106994141370980030466244642) (lf 3277173)) (node (lf 84628054252200188107210772) (lf 102266662387868) (lf 13577380161132188794928) (lf 131951865233436)) (node (lf 87421510402190) (lf 6510223437) (lf 8657969249) (lf 12483264570))) (node (node (lf 110512261243017) (lf 6862972516324592599178) (lf 1558296054712647706) (lf 3277139)) (node (lf 936845489248256140) (lf 837768498751226002) (lf 24025776166) (lf 3441023)) (node (lf 32437673631771) (lf 1745101) (lf 1666395641519685682) (lf 133051511095326)) (node (lf 10625756950164884619280) (lf 132505178546321) (lf 3178773) (lf 15369715802))) (node (node (lf 11476885643) (lf 1941677) (lf 68725718605901) (lf 3375457)) (node (lf 14161436819) (lf 170428060712982) (lf 59930564976683) (lf 128652524994576)) (node (lf 102815008776339) (lf 7181279307) (lf 112434676557187076642734132) (lf 15704342563)) (node (lf 1876137) (lf 1744981) (lf 3227941) (lf 16108003440))) (node (node (lf 25840603766799) (lf 1450033) (lf 53332555800609) (lf 3391851)) (node (lf 204823) (lf 1531963) (lf 68727060930667) (lf 131951596797976)) (node (lf 10537361557) (lf 14027432139) (lf 16712016089) (lf 15369355310)) (node (lf 7046766631) (lf 5973368855) (lf 3408183) (lf 16644014200))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200636c82890ef5 0x12ea401c3a90729 0xd12402c1c30392 0x1aec3394807869e) (w 0x172e35d85ca9013 0x19d4405c6ab0be5 0x203e26187d4901b 0x1fdc3e8841d0dfd)) (q (w 0x204e35586a89023 0x1e42346c6ab0d19 0x1aec2f748158296 0x1aa435586628bdf) (w 0x205e26185748cc7 0x164a40cc5cb0cbd 0x1a922dac5b50d72 0x1aec32f481b8d76))) (q (q (w 0x207e35d86b8903b 0x208e2c988218cbe 0x202435248258916 0x20a62d78676904f) (w 0x207c352482b897e 0x17f2416c593103f 0xdfc403481b9036 0x1ae435d868a905f)) (q (w 0x20ce2c985211063 0x1a1241ac5b30ba9 0xcc428686230d46 0x188e11c827c8a1b) (w 0x1a2a342c1f104d5 0x116c38f45ef8bde 0x1b0c2c948378f86 0x20ee2e985b11073)))) (q (q (q (w 0x20f62c985b30d89 0x20fe2fa86910ba1 0x210639582390e59 0x9b2421c14b0331) (w 0x2116395872d0446 0x211e0e782bd0029 0x21262ca855b0b19 0x212e0d880fb0335)) (q (w 0x124c24a83ed105d 0x1e7a426c44f089a 0xbc40f3484f8632 0x214e214849690a3) (w 0x198242ac29b0645 0x199242bc6b30d6a 0x1a4431b48598cce 0x21761dd849690b7))) (q (q (w 0x17dc42fc6670c71 0x16b62d6860090c3 0x218e0ac815b0029 0x1862329c6bb0ca5) (w 0x1ad430946198b62 0x196a433c5cd10cb 0x1d4c00a46198c32 0x194c35847538f42)) (q (w 0x1dc43dc801490d3 0x1d5c3d2801490d7 0x1e343a580148eaf 0x21b60a881530e97) (w 0x21be1918257063d 0x178c19885ab0c51 0x21ce35f859290e3 0x214241ec83d0c0d))))) (q (q (q (q (w 0x16bc2fa485185ee 0x5cc005817090eb 0x3c009816c82e3 0x5ce3ae801482db) (w 0x59400a475d868a 0x112243cc16110ef 0x17f243dc32b065a 0x16c430245fd8d76)) (q (w 0x21fe355864890fb 0x1aec32248818b9e 0x174c43e82e09107 0x221e34886c0910b) (w 0x9bc2fac5930bea 0x17e62d985f89113 0x18d2445c64f04de 0x197a446c40510fe))) (q (q (w 0x1ad4359488f9106 0x16c62d885d29123 0x74c30586af0bb9 0x1fac3b888508bbb) (w 0x1884198460b862e 0x1fac3b881e68d5f 0x74c2d585e28ee3 0x178e06c844c8b57)) (q (w 0x6823f5c09d0345 0x22560af8893821e 0x1d4a44bc167034d 0x22660b3816302be) (w 0x17fa44dc23909ed 0x2276170830510ca 0x195244fc6bb0c61 0x228e32388a18d6a)))) (q (q (q (w 0x1742452c5950e85 0x1f52453c39910b6 0x1f52454c5990b2a 0x192a455c59b0b3e) (w 0x202c30048ad9052 0x1c142cb86fe8c03 0xfe40c380f49017 0x229c0cd48af85a6)) (q (w 0x33c45748a78e7a 0x11ac0b880649163 0x5fc07a48b38702 0x130c25e48b581a2) (w 0x1d1c3bb8014916f 0xfe40c080f49173 0x127439d418181a2 0x22f624e87ce9177))) (q (q (w 0x22fe38b81410f75 0x66a460c23704f1 0x136a461c26f107e 0x2316296852b06a2) (w 0x66a361c6670d85 0x16743fb48c79076 0x10ba455c8ab0fa2 0x14ba217c33d0686)) (q (w 0x1a3a464c34f06aa 0x10443c345af8b5e 0x1f5c23087ba8d1f 0x97c27b48cb8e2e) (w 0xe2428a48cd84a2 0x43c43b48cf8966 0x21de0d281a30222 0xbf2468c223060d)))))) (q (q (q (q (q (w 0x1a62469c1db03c2 0x1aec34a46998d56 0x235627e852a8d2b 0x14bc29583890a25) (w 0x68a46bc1df042a 0xb4418f48d980b6 0x2376352857a91b7 0x9c246fc4b30a25)) (q (w 0x94412046018c02 0x238e35685a091c3 0x23960e980010bb6 0x15e210ec21d044a) (w 0x154c3a04225883a 0x23a635a869691cf 0x3d2475c22304e1 0x4d418a88ed87ea))) (q (q (w 0xd5c02048ef825a 0x239e473874291e3 0x16862d185a10001 0x15ea2d1c1570345) (w 0x90a40dc2df1036 0x1ad42f848f3849e 0x9f4479827a91eb 0x72c0e6827c91ef)) (q (w 0x7da47bc8f711f3 0x77418f41f78396 0x88c3c348fb83b6 0x59c22648fd8f3a) (w 0x16ce2d9861a91ff 0x69a112c2ed0449 0x7c425f490181f2 0x74425784a29207)))) (q (q (q (w 0x241e233858a920b 0x242602f806109f5 0x14ac29683510785 0x16c02e84fa9217) (w 0x243e11c8278921b 0x2362488c20f0269 0x159c251491380be 0x245606c81a08947)) (q (w 0x113234bc8f50d2d 0x1a4434048f582d2 0x94412b82788d03 0x24661038278922f) (w 0x9f4103802b03f1 0xad4182491b84f2 0x247e11184e6923b 0xafa33fc6b50cfd))) (q (q (w 0xa8c05e4921859a 0x24962d983029247 0xc4a2f7c5ef04d9 0xcb4229492782ce) (w 0x1ab431e49298656 0x18aa495c6210c7b 0xd5c061462b8d5a 0x24be27f8590925b)) (q (w 0x147a498c8830d15 0x1aac33a493389fe 0x24de2358344926b 0x136a49cc3f10689) (w 0x24ee294852d0422 0x24da49ec4270689 0x105c2bc493788d2 0x250611d827c927f))))) (q (q (q (q (w 0x9b24a1c68109cd 0x251e30b894590ea 0x524a4c25f119d 0xc8a377c6f50dde) (w 0xb44191494b84fe 0x253e3588590929b 0xcc400088e30c41 0xab415988e491c7)) (q (w 0x254e16a856492a3 0x524aac3ef0925 0xeec1a241d583aa 0x256604981a292af) (w 0x256e24b83870925 0x257619c833f0866 0x257e0d180d50349 0xc8a438c87103a5))) (q (q (w 0xd3c249496184ae 0x12bc2504963892a 0x77c01e83448943 0x25961da848a807b) (w 0x9e2349c6670d25 0xe0422649678532 0x3f40cb496988a6 0x25b61dc849492d7)) (q (w 0x207e2c9881f0af1 0x208c243496f8aa6 0x25ce45086bc92e3 0x238a4bac593087a) (w 0xc1a4bbc35d06c6 0x25e609f896b10ce 0x1134224806106dd 0x144e1c6851292f7)))) (q (q (q (w 0x114c4bec4ef0625 0xa94295497f82ce 0x260e27f84e29303 0x2616202888f0915) (w 0x19540ce83930881 0x1af430f86b50baa 0xf2447145d58d8a 0x108c1a24987879e)) (q (w 0x130429749898852 0x24f6210893c9317 0x11024abc3b712ad 0x144a4c6c3610282) (w 0x263e297852904b6 0x1ba24c8c13f032d 0x10a4c9c6c70356 0x265606180bf0042))) (q (q (w 0x9f24cbc4590881 0x84c02049199232 0x1a4e34986649333 0x266e26283b30a35) (w 0x28a4cec3a90911 0x20f416e499f921a 0x67e049819e907b 0xb7443ec87d0c99)) (q (w 0x268e36085929343 0xe6c4d2c6370d22 0x26a641d8196934f 0x1e224d5c081118d) (w 0xea428d49ad8b2a 0x26c61d1848a935f 0x1c324d9c2a30645 0x127c25c49b5835a))))))) (q (q (q (q (q (q (w 0x1b0c32649b78cde 0x164a361c4050b26 0x119c4b849b98d7a 0x211c12a823e9377) (w 0x26fe22c8788937b 0x1af24e0c45912e1 0x164c4e1c6b30d6a 0x18a419849c58b16)) (q (w 0x271e10983228c53 0x115423789b5090d 0x272608586c2936b 0x1ac42c649cb8e56) (w 0x164c4438676939b 0x19de3c184c30972 0x15ea443c1250179 0x1e0c26184b9104e))) (q (q (w 0x1ade33386b6904f 0x116424288570b15 0x26f242bc5510f12 0x26f62a484fb00b6) (w 0x207635c881d0909 0x16424e7c6670c99 0x10124e1c5931386 0x1aac0d2864901f2)) (q (w 0x274e2c989d18d7e 0x261a4eac23d108d 0xe7c1d18363021a 0xe641cd84050802) (w 0x1dc33386390c9a 0x1d143ba89d31072 0x1a3c4e4872b0efa 0x275e1ce849693a7)))) (q (q (q (w 0x19cc35d868b0a36 0x19ce20484c30972 0x27661f983f70925 0xc2c15f800b047d) (w 0x153c27d8255059a 0x108c4a4849693b7 0x126c41382ed0de2 0x68a413c74713b6)) (q (w 0x26f44ea823f1212 0xe524dec54f09f6 0x277624b89d5873a 0x1bc4264842312ee) (w 0x41407f810d0972 0x193435584050cea 0x164c33386bf0c72 0x1df43a287751072))) (q (q (w 0x26f44efc49b07be 0x209c28889c90e56 0x274c3bd878713b2 0x1d1c3bc87770ace) (w 0x276c24d8672937b 0x19ce27e87470f06 0x164c18485b30d89 0x2341e789768613)) (q (w 0x19340ce8395080e 0x175433385d30c72 0x42c0a085931072 0x174e3be87450eea) (w 0x125c29288510645 0x124c1fb86730a22 0x26f420484170de2 0x159c3c389d30ef6))))) (q (q (q (q (w 0x17563bf87470ef2 0x42c4da8819032d 0x1dec0d685670d1e 0x218c39584690e1a) (w 0x114c43c84490272 0x17563bb87470baa 0x14bc09b820f03cd 0xb8c26086f10a22)) (q (w 0x15e42ba82250f06 0x1acc35a86a7102e 0x215c22c839d0b16 0x154427e877f0e8e) (w 0x1e241fd83f30ac2 0x18e435b858c87f7 0x1dec247839d072a 0x1e1c1ad84fd07f6))) (q (q (w 0xfcc2a887790ace 0x1dea2b0c78907ee 0x19ce34786398926 0x159c1f983f70ac2) (w 0x1cac0a589968ac3 0x1af435a81a10caa 0x36c06b87730b26 0x1ddc3a38015108e)) (q (w 0x27240d1872a8cab 0xd6c32a890900ba 0xb8c191465589d6 0x1e22359c27f0d4f) (w 0x153c3bc877b0caa 0x19562ea84eb0ac2 0x1caa303c61f0c0d 0x1744e484051202)))) (q (q (q (w 0xbb441e46b79212 0x11542c846bd81fe 0x1bc421183fd10a3 0x1adc00a80d30d7a) (w 0x1aec35586b10c92 0x1d1c2c986b90d7e 0xaac2b387870eee 0x13f432a87890a9e)) (q (w 0x15862ea84eb0ac2 0x1b04348863713b9 0x1a3c3bd835b0b26 0x159c2ea85610812) (w 0x1d1c43c89ca8ac3 0x11544e145d58eee 0x19ce20486728cab 0x1e2432a844d0baa))) (q (q (w 0x158627e85670ac2 0x1de43c3868f07f5 0xfdc1f985670c72 0x1ac4483870c87f7) (w 0x1ae439586bb02ae 0x13f434785931392 0xfec22686390f12 0x159c2a883f307ee)) (q (w 0x146c349848487f7 0x159c4e945d58752 0xc8a32ac7790ef6 0x1a4e152852f042a) (w 0xfec2b388270f0d 0x3e40d046b78caa 0x153c18584fa904f 0x215e2b3878713be)))))) (q (q (q (q (q (w 0x215c11f89df09f5 0xc3a386b70a22 0x15841fd85670f0e 0x4ba35bc6550ef2) (w 0x1cac08881a50042 0xfe4239870d0ba6 0x1054378849308aa 0xf7c35b8409082e)) (q (w 0x1de42b085670f0e 0xcfc3bb836d0caa 0x26e22e9c5610006 0x270c3c446558d6a) (w 0x174c27e844908aa 0x1ade1ce84948d6b 0x21da42bc4090925 0x1a4431b839b00ee))) (q (q (w 0x164c39586f10d82 0x1d1c34789c90d7a 0x1bc2431c7870eee 0xb3c35e83fd0846) (w 0x11a4226830d057e 0x153c15588630ef6 0x174c35a835b09d6 0x142b3878707f6)) (q (w 0x1e1a167c7470ac2 0xb3c1fdc9ad0ace 0xff64168816859f 0x165c22c868f0ba9) (w 0x13ac24a877a89d7 0x11243c387790986 0xe341c184fd0ace 0x1e2428787830712)))) (q (q (q (w 0x1dfc3bb82cf068a 0x146c4988400859f 0x13ae347859f0752 0x100432286bb129d) (w 0x174e08581968ac3 0x18822eac8310b25 0x127c198866b0d5a 0x205c25c83a50ab2)) (q (w 0x1a2c35286790a36 0x191432686bb0cce 0x12e2310c4c30802 0x1a3428d464d8986) (w 0x188420083a10c92 0x149419146218986 0x184e32a86128d1b 0x19cc3104655860e))) (q (q (w 0x1d143ba838d0f12 0x26b427e84dd0efa 0x13aa310c7830f0e 0x1e1c3c184c309fa) (w 0xd141f683ef0c72 0x14cc3bb877f0c42 0x13ae2b382cf078e 0x13f434784590ac1)) (q (w 0x1de431c8787135a 0xd141ea83ed07de 0x159c275850f0f12 0x1ddc3bf82cf078e) (w 0x8641ad84f6859f 0x25dc082840689d7 0x11ac2244561930e 0x19744db462186d2))))) (q (q (q (q (w 0x44c385a7098a 0x10141b183cf0032 0x191440183990802 0x199c35d86790c62) (w 0xea424286650cbe 0x19ce07c81a48c73 0x18dc1cc807713a1 0x110235ac6c10d22)) (q (w 0x223c24247478296 0x189c198482d880a 0x1436126850c8c4f 0x12e425f81ff09a1) (w 0x207640e859283ff 0x741e783c912ed 0x12fc1ca84010992 0x19e431886450972))) (q (q (w 0x199432f86670d76 0x762ce8485105a 0xf4c322c92b0661 0x6cc15386ce8ccb) (w 0x196e333865a905b 0xb72418c16b08a5 0xff43c148778216 0x13c4031836c90f3)) (q (w 0x184c182488f89e6 0x13241cf86648c27 0x100425c8395018e 0x192433a8637080a) (w 0x1afc36086ab0d22 0x24ae1ce84908ccb 0x1d143ba89bf0039 0x2084244401d8efa)))) (q (q (q (w 0x24c622c88218b26 0x223c4a7c49b0ced 0x265e19f8777086a 0x186c10c82ab0605) (w 0x126c30f84f30a9e 0x1dcc2c986770d8a 0x215c4e4872b02ce 0x265c3bc8469089a)) (q (w 0x186e16785670f0e 0x15824cbc139087d 0x13240f9836306ba 0x18dc25c84bf072a) (w 0x1aac34886490cea 0x126c2c986bf0d82 0x1d143ba8435111e 0x159c3c387770efa))) (q (q (w 0xe522b0c3df067e 0x11a4224835b134a 0x24ec1ce85610ef2 0xb3c2b3877f0c36) (w 0x164c4b9843e8ac3 0x12541f884968c37 0x192624d801c8c6f 0x10d43bb888f0752)) (q (w 0xcfc3c382cf0f06 0x159c2b0877b0d1e 0x1ddc324888e8ceb 0x13042954649886a) (w 0x24ec1ce86488d23 0x1e1c167877f0cea 0x15843bd868f067e 0x19dc3c346498ace)))))))) (q (q (q (q (q (q (q (w 0xaac43146758ace 0x1afe278854f06b6 0xb3c2b386750936 0x19243bc85610ef6) (w 0x112422a84848ceb 0x199435d835b0cbe 0x1dd424d85930d72 0xf7c3c385330efa)) (q (w 0x19962b3868f0ef2 0x1afa35cc0d70341 0xe743bc85670cca 0x1dec32486751276) (w 0x159c167877f0ac2 0x215c1c384968ac3 0xe9435746498812 0x1cac33586b50d5a))) (q (q (w 0x19dc4e48559093e 0x1d143ba859310f2 0x1924332c7830efa 0x24ea33ac37109ba) (w 0x14cc3c4867512ae 0xd142b38787059e 0x19d63bf87770ac2 0x1d143ba89bf0c71)) (q (w 0x1e0c1b884dd0efa 0xda44a784f08c73 0x1de231cc6390ef2 0x13c4224849b003a) (w 0x24ec1ce837f070e 0x19d43bd868f0c72 0x1ddc3bf8561068a 0x159c3c382cf0a66)))) (q (q (q (w 0xd1432483fc803b 0x1ddc3bf878313b2 0x742a885670f0e 0x24ec4ec89568ac3) (w 0x159c3bb877f0ac2 0x200a2b0c2cf003a 0x205c35486ab0c6a 0x121231cc35b0aa2)) (q (w 0x55c32f870d08ce 0x2724318872b0d76 0x1ddc1b6844d072a 0xd141fb878906b6) (w 0x1e0c49d839d06fe 0x15843bd868f0c72 0x150c27984f100c6 0xb3c3bb877f003a))) (q (q (w 0x1e1c4d685670f0e 0x2040cc401d8ace 0x158619789048a87 0xf6a250c1d10941) (w 0x12d42b143db865a 0xb0e0e782c28ac7 0x90a11fc1cd047d 0x7341204243839a)) (q (w 0xdb6195836c8483 0xf721ecc32d07b1 0x72c0fc43dd865a 0xb060e782c083f3) (w 0x159215fc1cf057d 0x7341224565896a 0xdbe195836e848b 0x1362318c32b105d))))) (q (q (q (q (w 0x12cc28a44d98962 0x136e25884da8a2b 0x23ca251c1d10945 0xfdc4a94639839a) (w 0x8ae0e2822a8c93 0x8b21b3c32506cd 0x12a4268422d838a 0x157e256855e89a3)) (q (w 0xae22aec4ad0ab9 0x12ac28542b9838e 0xf4e19383d28a17 0x127a114c1c50451) (w 0x1674112449f8392 0x19d604e8940844b 0x2482354c8f91235 0x167c4b246ab839e))) (q (q (w 0x1aee23984928d6b 0x87235fc4751165 0xc944bb421d838a 0x205e19389868d83) (w 0x2417c1cd11c1 0x16a400045a78b4e 0x62d280008b53 0x74a00fc5b7003d)) (q (w 0x177c0e945a58bb6 0x74e2f081d28b6f 0xcc2102c5e50409 0x1b142c943318c4a) (w 0x170e33385c28b27 0x16f22e3c6670b8d 0x187c2e445bd8c3e 0x7e30f801e8b93)))) (q (q (q (w 0x19aa102c61f0409 0x1ab42f345db8d5a 0x635180008bbf 0x19b22dbc6a30b6d) (w 0x1a2419845e18d12 0x176632e85d88663 0x169a2f2c65d0c81 0x197431345a78cba)) (q (w 0x170630e85c08bcf 0x18422f6c61d0bd9 0x18742d446118c3a 0x72e0e580148b53) (w 0x520ecc1d90029 0x70400a41d183a2 0x7360e680148383 0x520e7c1cf0029))) (q (q (w 0x1d6c00a41d783ae 0x187e39480148c3b 0x52312c7690029 0x1c2c00a46278eca) (w 0x19763b680148c83 0x52333c7610029 0x1c0f340158d9a 0x3600681e6800f)) (q (w 0x79a008c01103cd 0xca424f41e78e9e 0x1eac0b9449f894e 0x19ae19784a082e7) (w 0x1922251c32f0945 0xcbc0e84649896a 0x7063a681c083a3 0x79a30ec7a90c39)))))) (q (q (q (q (q (w 0x1cc430f41e78f56 0x18963da86248c3f 0x1902313c7b10c4d 0x1edc32e46418e26) (w 0x199e3d686668cbb 0x1afa00ac6d50029 0x6a44bc438f871e 0x1a262cc89c08cdb)) (q (w 0x223a351c5991261 0x1ddc1a283d50a8e 0x1ab600e82cf0efe 0x1afe20a840d0bcd) (w 0x110c20381950735 0x268c450887f10b6 0x127a362c9b910e6 0x215c33246cd8cde))) (q (q (w 0x16541bf83811276 0x151c3c384f10f12 0x1dfc35683710ace 0x7416784dd0a66) (w 0xb3e1b08394803b 0x130c28d84ff0f11 0x18ca332c01d0f02 0xe7416746ad9142)) (q (w 0x1ca60a183048e17 0x1d360068007039d 0xe741db86650f05 0x10fc0a1870c8ccb) (w 0x26e23a7c45508ea 0xd844ba475b9142 0x1d9601381148ec3 0x3743b4c82f0625)))) (q (q (q (w 0x1ac42c7476d8016 0x175428f47a98b6a 0x218e2da89cc905f 0x1e0243cc5a70bf5) (w 0x18dc3bc801d0e16 0x1dfc1a289a310b6 0x159c3c389ad0eee 0xf5400e897a9167)) (q (w 0x1ddc3bf834508d2 0x11c40b48b39166 0x110421e81f3074a 0x196c25e851b0736) (w 0x20e449a868b10b6 0xd8443985b51346 0x1e243c184ff0986 0x11541c683871276))) (q (q (w 0x1e1c3a2877d0efe 0x1de445983710ace 0x1252470c01d0f02 0x23844d1885b0e16) (w 0x7600e87810ef2 0x159c3c385d50cc9 0xfec00e846b092a 0x4e40d1401d9166)) (q (w 0x237a332c07707f7 0x22ce294852f04b6 0x1e0c4c186811345 0x14c0c548e18f02) (w 0x1252479c1530346 0x175428d48f993aa 0x246e230898c920b 0x62c06782d301e5))))) (q (q (q (q (w 0x26941cb40f38342 0x24c623a896c9243 0xc5c4a0c05b0481 0x190a4a7c1a30626) (w 0x1c45c49538b52 0x207a4b2c00d0022 0x140ba497385da 0x25de03b81a492eb)) (q (w 0x1e0c4bcc4ff1385 0x1d6c22049878f02 0x263633f84e28eb7 0x1122417c4ff105d) (w 0x1ddc44749ad86fe 0x1c2c356843c936b 0x1e04385c361079a 0x26f631b8344936f))) (q (q (w 0x154c4dfc4550b1d 0x743c287870f12 0x1dcc4da894e9383 0x50c24d82ab0e56) (w 0x14ec29f81390282 0x1ac43298695087e 0x1c3422a89491382 0x1e1c3c48553079a)) (q (w 0xd14234877908e6 0x743c287770efe 0x26d607c8406929f 0x1dfc1a2894f0c6d) (w 0x9c4cf494f8eee 0x1cac3c081a10346 0x4e40a083610936 0x1a5421f843d0a76)))) (q (q (q (w 0x154c2c786b10ca6 0x1c3422a83c1079a 0x253c31b87890ef2 0xd1423484730f0e) (w 0x743c287770efe 0xd844c686328ca7 0x1e0424e84ff059e 0x25243bc8777111e)) (q (w 0xe743c287830f12 0xd1423485610c6e 0x18ce00e87770efe 0x1dfc17982f912c9) (w 0x148c28885850d2b 0x1ddc3858781111e 0x13f4296494f8ef2 0x11544a78636931b))) (q (q (w 0xfc4319856108d2 0x1ddc3bf834507ee 0x18ce00e87850ca6 0x163c3948537087d) (w 0x253e4a5851e8ca7 0x124a4cfc2550a29 0xa40e546338c66 0x272e2f3867c9383)) (q (w 0x142e28585e70d0d 0x100427186810c95 0x1a1e1e68361093a 0x150a4e6c0970349) (w 0x154c4b949d19076 0x1bc420489d58f12 0x1dfc1a286330846 0x743c287870eee))))))) (q (q (q (q (q (q (w 0x141c282887093b3 0xc8c13f852093b7 0xaa24efc2e30ade 0x15ea4f0c32304ae) (w 0x15d434586a513be 0x4e441349df8d4a 0x5940b088b893c7 0x279627f851a9173)) (q (w 0xd144ec84210c65 0x1132319c7770efe 0xd6c22449e78272 0x217c2038395078e) (w 0x27a6439883910fe 0x14aa4f5c4210925 0x50c32949ed8a22 0x256c319465388c2))) (q (q (w 0x100c16b853e93df 0x21cc4b7887f0d32 0x743c283cd0aa6 0x1de43c484090f0e) (w 0x1dc1cb49ef93de 0x25963bf896493e3 0x27ce439887f0801 0x20724fac08d11c5)) (q (w 0xf344f949f78752 0x27e62a987a893e7 0x14ba4fdc5530b1d 0x641cd49fd854e) (w 0xb642bd49ff880a 0x1df419884c9097a 0xb6640989350eea 0x18fc1e985530b19)))) (q (q (q (w 0x13f43c4846505b2 0x31c1f189b91122 0x21cc43f8401080a 0xddc1ba83948af7) (w 0x12c03e85a886ef 0xefc1cc83950d9e 0x1d143ba8529073a 0x1dfc1ce893a877f)) (q (w 0x12c00c85a89403 0x2802501c399072a 0x10040638a03077e 0x1dd43a2868f080a) (w 0x15d426084c90c52 0x18fc1e987890aa6 0x31c2bd837705b2 0x217c200840507c6))) (q (q (w 0x21cc41c887f1026 0x274c3c387750efa 0x31c1e942d98d1e 0x19141dfc401080a) (w 0x146c2c485748af7 0x16bc43988130986 0x1e243c183a91346 0xb663c3868f05b2)) (q (w 0x18fe287836909e1 0xd9a322c2a70645 0x28061cc83950096 0x146c290837b0a19) (w 0xdd4271450d8986 0x27ec3c44a0586f6 0xb643c389b91122 0x1ea42ac857a940f))))) (q (q (q (q (w 0x274c3c387750efa 0xe8c439887f140e 0x20e442c8485073e 0xb66347878905b2) (w 0x238a2bdc36b089d 0xb34161468f810e 0xf72503c31313a7 0x1884504c44f01ba)) (q (w 0x282e19f846b06d2 0x275437889890925 0xb643bd877f0eee 0x24ac1ca49d58f0e) (w 0x20e442f89d50812 0xb643bd844906b6 0x283622a87a893ab 0x2132507c7870aa6))) (q (q (w 0xb643bd877f0eee 0x2754508c3dd01ba 0x282c4ec833b141e 0x1e243c282d90ef6) (w 0xb644f7877a93ab 0x283e4ab849493df 0xb643bd896313dd 0x1e142a989d5141a)) (q (w 0x283a4eac7870f12 0x1dec3bf8777067e 0xcec50849ef85b2 0x1ddc4f789d912f6) (w 0x16324ecc2d90ef6 0x154c4ec878309fe 0x26e444887870f0a 0x1e142a989bf0f02)))) (q (q (q (w 0x26fe4dc88910f0e 0xd843b0845511f1 0x217c4df8779079a 0x1dec4ea87811072) (w 0x23e63c4878505b2 0xb643bd89630039 0x14a41aa8496937f 0x22442c884fd13ab)) (q (w 0x1dfc3bb89571372 0x26fc22a801d0676 0x1e2416c877b11f2 0x19bc24f867693b3) (w 0x163c28285590bce 0x13744dc88910b22 0x11544ec8783130e 0x1e1c3ba877d137e))) (q (q (w 0x741a385330f12 0xb6616c877b11f2 0x1b0233bc4fd0a61 0x10f40a388f98212) (w 0x1db24dfc43f080e 0x8cc28a476d81be 0x4da4ecc4fb09e2 0x146a458c1351162)) (q (w 0x18ca4f7c3a10a0a 0x283624783bb076e 0x26d2508c36f089d 0x26d622681a1078e) (w 0x4e40b3891d0ee5 0x26e443f8865136a 0x284e3c2872b10e6 0x6840d280971171)))))) (q (q (q (q (q (w 0x7fc29a840701f2 0x179c2c786cf0cfa 0x103c244839f0756 0x24d444888590816) (w 0x26e441c897110fe 0x1dd43be851710e6 0x14d639582d90ad6 0x1e0c50ac3a91041)) (q (w 0x11bc1a245358a6a 0xbec322447188e2 0x6e40db86cf0de2 0x28662418404942f) (w 0x68403b80f90732 0x285c38681570346 0x21cc4d1887f10b6 0x115429a872b05b2))) (q (q (w 0x267a29ac7850f12 0x267e27884fb071a 0x68c0d281111171 0x216c378839900ee) (w 0xea44fb89a30826 0x284c22a85350f06 0x8aa29ac72b0ef6 0x1aba2f4c5b70bd2)) (q (w 0x22c2315ca010c56 0x14d43bc48b985f6 0x280603b83988a6b 0x1122509c0770345) (w 0x40c2034a17878e 0x1a3a50ec3d11437 0xe6c1e583a3073e 0x27fc50e8401072a)))) (q (q (q (w 0x118c20584848d1f 0x10b4212834493ff 0xf1c4f385d2884b 0x27244f484070906) (w 0x21cc43f87790216 0xc8a216c8390b62 0x10b43bd49e785f6 0x21c4fa442d8a6a)) (q (w 0x2874347839b0816 0x201a347c39f0746 0x231a403c3f1070e 0x1a3c20283930906) (w 0x1d143ba877d0216 0x216c439887f0f0a 0x61c09b49e99346 0x1bc4238803b05f6))) (q (q (w 0x6cc0d8870d0d9e 0x27a4367c489035a 0xb6422a877f0eee 0x2322378c83910b2) (w 0xfc42438345105a 0x20e442c86f10812 0x1dfc3bb85610c7e 0x143c29446f188aa)) (q (w 0x102442c86ce8e1b 0x1e0c1d489f71072 0xb643bf87770de2 0x14d421684550ef6) (w 0x2824224442d8ef2 0x1bc60ac844c8d9f 0x8a42ab82b10a79 0x1d143be85ed0b56))))) (q (q (q (q (w 0x118c2aa858a8563 0x92426382b10c52 0x266c272851b0a3e 0xea427f836506be) (w 0x1dd43be878311c2 0x16d4358868b093a 0x26e433f88730d32 0x1a3c1ca458b8f02)) (q (w 0x7fa2f6c9cf10be 0x103c20585e70cfa 0x1df42f689c906be 0x24d424e87450eea) (w 0x162c41c88730a2e 0x1e043c282d90ad6 0x14d43bd842d0f12 0xcec1ad86ce83ff))) (q (q (w 0x217c5058633072a 0x1de4247839d1072 0x155429d442d83fe 0x92415883c70c52) (w 0x139422484c5098e 0xd941af851f0a36 0x1a2c34c867f06b6 0x16d443989b911c2)) (q (w 0x1e143ba877d093a 0x1e0427f848f073a 0x28343c18789085a 0x2772158c1ff0ef2) (w 0x158442e899f06b6 0x11ac319883910be 0xd7e0ff87790562 0x11543c4885d130d)))) (q (q (q (w 0x1de4158846b0c66 0x14ea158c35f03fe 0x12521afc8730d32 0x11ac21086cf0c62) (w 0x1de43bb877f127a 0x7fe0ff82d90562 0x10fc09c8827080d 0xf3441c89cf0cb6)) (q (w 0x1cac3c281ff08b2 0x273c32d89be8563 0x1d143be88390562 0x27cc205840f079a) (w 0x1e140ff878908b2 0xb542b142b18ef6 0x68422a8996885b 0x3e4085872b0926))) (q (q (w 0x20e44e7865b080e 0xac43c281ff079a 0x14d61e684008563 0x1e140ff840913e5) (w 0x255c38641ff8562 0x162e1d489e48563 0x7fe16c856703fd 0x157a16cc255047d)) (q (w 0x157e29d85410592 0x121a2f6c5510b09 0x7b425d46338cc6 0x42c0cd46638996) (w 0x179c350855c8cfb 0x1a861c089388d1f 0xc4a386c2d50ac9 0x1044245472b857a))))))))) (q (q (q (q (q (q (q (q (w 0x2d605a80408e8b 0x1a6a378c3d70de1 0xf34201469b939e 0x209e30c83068efb) (w 0x1dec416c5990f11 0x1d3c18a877291c3 0x14d432388a1092a 0x1ddc204893d079a)) (q (w 0x134c00e87850efe 0x16543c384d512ca 0xa840ff85970f06 0x125c0ff85970f06) (w 0x143c34387808e9f 0x1dfc3bb8409127a 0x16543c385970f06 0x14b424b868789fa))) (q (q (w 0x134c00e87850e9e 0x16543c385970f06 0x1a1c3c2474f83fe 0x16543c38427003a) (w 0x1de43a78529092e 0x1e242cb878311c2 0x223c4db468783fe 0x148c2b0849308aa)) (q (w 0x1ddc4ab84210ef2 0x1e142ca87870efe 0x1a1c1dd83b7003a 0x1e242cb878311c2) (w 0x1444447452383fe 0x1c2c2c287810d2a 0x128c249845507ee 0x108400e87850a46)))) (q (q (q (w 0x1a1c4ab83b70776 0x165c2ca87830f0e 0x1de43bf87770f12 0x1a0a00ec1ff11c2) (w 0x181c16f43b790be 0xd141c685288a47 0x1a1e15a889c8d07 0x283a34ac82d03fd)) (q (w 0x1e1c49e842108d6 0x1ddc2cb85950f06 0x1a543bd87890efe 0x1dea34ac01d03fe) (w 0x1a540ff882d092e 0x255c23484928e17 0x16642cb877b0f06 0x7fc3bf87770f12))) (q (q (w 0x763858695003a 0x7fe2ad855913b5 0x28a34ac143087d 0x8e4189470b84c6) (w 0x1dce14c827a8e9f 0x12223bbc3610881 0x133c4ed47798756 0x141428f477f899a)) (q (w 0x1e1e11e83128f03 0x1e260a281490b51 0x20b623a84730689 0xc4a447c16708a5) (w 0xa6c13b48e1859a 0x261e04c827a92cb 0x8e444d852504f1 0x26de1488278932f))))) (q (q (q (q (w 0x26fe0b0810f034d 0x24f24eec24304ed 0x9ea4f2c4210562 0x5540d149e9853a) (w 0x114c11c836e93eb 0x13a2504c31312d2 0x153c2b44a0d86c2 0xe0c1b644a18942)) (q (w 0xc8a50ec4fb09e6 0x28861518a1f85ee 0x30c10b83591329 0x289610581f89447) (w 0x1ca513c2570a59 0x2342514c18b04ba 0x5040cc4a2b8286 0x28be0dc8706945b))) (q (q (w 0x28c60ed82911189 0x17ba519c5f904d9 0x73a2f7c9330446 0x140c2c64a3581ae) (w 0x28e611b8a06946f 0x28ee0e681cb04f9 0xb6627d82d909e1 0x14fa51ec2890da1)) (q (w 0x13f427b4a3f856a 0x14fa521c35b1483 0x17e41354a4591d2 0x292615a82da948f) (w 0x292e19484a711c9 0x1452526c08304dd 0xed43fa4a4f84be 0x290610c8a4094a3)))) (q (q (q (w 0x20c41ee83ef089d 0xc005811494a7 0x262e1ce898a94ab 0x239252bc2ad0605) (w 0x14f2033c06700d2 0xe0c27d4a59893a 0x244365438389e6 0xeb42904a5b8106)) (q (w 0x17d62fa827094bb 0x222252fc091118d 0xeb436c488983e2 0x230e08588c294c3) (w 0x1c7a531c10b0805 0x29963cc873d027e 0x13ca533c467090d 0xea41cb4a698a22))) (q (q (w 0x26be2cf89ae94d7 0x29b61c18a4f09e5 0x17aa492c9250b25 0x1b8a537c2290b4e) (w 0x1c3124a718532 0x1a539c7e3001a 0x1d3253ac293051e 0x9da53bc293051e)) (q (w 0x79c0068007039a 0x72e00680070396 0x1e5400680070e95 0x72e0f381ca94f3) (w 0x44453dc09f0349 0x29fe0b0889294fb 0x1104356c6ad072d 0x9dc02c89c09503)))))) (q (q (q (q (q (w 0x4453c49c184f2 0x72e00881ca94f3 0x1ce4003800d0c3d 0x1b2a541c7390022) (w 0xe2446f4a85875a 0x245a543c52b0a5e 0x4440d24a89813e 0x27404f81d89517)) (q (w 0x15e63198578951b 0x18ce106820904ed 0xdba547c3ef07b5 0x69a548c45312d2) (w 0x82413a4a93813e 0x116c3924a95841a 0x57c3ab4a9788b2 0xf0a54cc79102c6))) (q (q (w 0x107437b4a9b867e 0x255c2974a9d8f8e 0x2a860178066953f 0x2a8e3c8845b0e1d) (w 0x27c552c20903f1 0xbf2553c27904ee 0xd841cb4aa985a2 0x2a5402f82429557)) (q (w 0x27400a4a958346 0x1a556c09f0136 0x122a557c2f305f2 0x119c3e44ab18756) (w 0x1f1254bca970e2a 0x256c23c4ab38aa6 0xe2c03a4ab58926 0x4b255bc0bd0182)))) (q (q (q (w 0x44401b813511da 0xd8c1ae8816806f 0x2ae618a8a7491db 0x4255dc1630345) (w 0x2af61478293062a 0x68255fca350341 0x8e450e4ac1822a 0x2b1601581a49587)) (q (w 0x72a563c23909f5 0x2b2618b83150c66 0x2a42565c38b0929 0x11e248ac00b122a) (w 0x232a566c3390676 0x2b344b148cb952e 0x2b462c18492959f 0x215a569c2f90645))) (q (q (w 0x8e45434ad588aa 0x7d44c34ad784ee 0x26404a861e930f 0x7d404c827495b3) (w 0xef41a24adb852a 0x165c2c64add8772 0x2a6e19d8a9a95bf 0x18cc13d805b0485)) (q (w 0x2b86106820903b6 0x2482571c4c30a39 0x1dc13c492186c2 0x2b9e1ce882095cb) (w 0x1dda574c2f90b09 0x1cca575c9b91142 0x13fc4824aed86c2 0x116439949058b2e))))) (q (q (q (q (w 0x2bc6430826e95df 0xbe018802f10e1 0x22a43eb859d0ffd 0x127441589a28063) (w 0x1d6e0a1875a9057 0x22a63ce84170de5 0x2bce37784170cb9 0x2bd60f1825f1189)) (q (w 0x2bde20884170df1 0x2bdc38184130fa9 0xcec19f83c495ef 0x2bee1b087f295f3) (w 0x1bf257ec68b0a35 0x2c063e78aff8826 0x2c0e38084130fa5 0x102582c05b04ed))) (q (q (w 0xc6c5414b0786a6 0x2c1413d4b09863a 0xce44c4885c960b 0xa941508a829617) (w 0x2c3e1e08a5a961b 0x2c4617c82f31505 0xf343be869b0a81 0x2c5626a8a869627)) (q (w 0x232a4b5c1a912d5 0x1d258bc455089a 0x11b4426405780ae 0x2c6e048819a9633) (w 0x10b2251c4af0945 0x12cc289442d87ee 0x1a8619586a08a27 0x1d32499c5971265)))) (q (q (q (w 0x16544fd474d8022 0x24be2cb892e93f7 0x292a4e6c1111399 0x167c4ce4a4b8392) (w 0x25ee43d897a933b 0x162a347c4ad0d1d 0x714537458b8b3e 0xde0ee803694df)) (q (w 0x2c5248ac1611229 0x166c1fe4b1583b6 0x25be2ca896e87fb 0x276a4fbc59f13ed) (w 0x12a43bf49db8956 0x7fe25581fe8eff 0x277a3c0c5970f01 0x1408b49df8b36))) (q (q (w 0x18c1b641138226 0x1d3208bc4f109e6 0x167c4cd436d83ce 0x266e2cc89fe8e9b) (w 0x28c24f7c59713dd 0x2c51c49ff83c6 0xde00280369463 0x14322f7c5970bdd)) (q (w 0x20c1cc450d8b36 0x1c9258ec3ab1473 0x29e258fc7d7035a 0x90c5534a798f2a) (w 0xb45504b218646 0x16f62de80b1015e 0x12ea550c4550899 0xc4ba4b23893a))))))) (q (q (q (q (q (q (w 0x2c961d586e692eb 0x90a593c3ab0d91 0x13b40318b2984aa 0x9dc5828b289657) (w 0x237e19c88de9653 0x2cb603b81e904f5 0x45a597c671093d 0x2cc625783410966)) (q (w 0x2cce25884b30a55 0x2cd658280a104f5 0x270246fc8df09b5 0x115435b4b3780be) (w 0x2ce626187fe8d6f 0x27459dc1530345 0x13c4031823e967b 0x1f4058406389e6))) (q (q (w 0x26c0d240b1805a 0x13cc1c18514967f 0x2d0626187fa8707 0x28ea5a1c4c30fe1) (w 0x29d40068b458022 0x2d1e147829303ce 0x1c00680110cb9 0x7fc2c84b498fce)) (q (w 0x1d25a6c58f1697 0xc540e54b4f8722 0x158408b4b51862e 0x14ee1e6853a96a7) (w 0x7425aac23909e5 0x12bc003800d0022 0x2d661d686e296af 0x2d6e3fc85530fe9)))) (q (q (q (w 0x2d7639084610f89 0x15da1b7c37f06dd 0x3940334b5f8986 0x38e0bd817901c6) (w 0x5e609e813b0b51 0xc5c18a82a31505 0x6e43658b618646 0x20c61b5883096c7)) (q (w 0x2d9618a83171505 0x9da29fc69b0a7d 0x96c279469b94ee 0xa24365425b8706) (w 0x2a16542852096cf 0x2a8246fc8df150d 0x16544fc4aa1878e 0x2d8c17b86ea93f3))) (q (q (w 0x2a0c18c8707036e 0x27025b1c317062a 0x16645734b6982d2 0x1c1c3a18ae788ce) (w 0x2dae39a8b630632 0x2dac29684fd1385 0x1c1c3a184670b32 0xc5454182a50632)) (q (w 0x28525b5c735062e 0x1cd42338b630b32 0x1cf418c87070e86 0x83c4584b6396d6) (w 0x15d25b5c3230926 0x16544ed877f082a 0x105c07f881a96db 0xad416e481b85da))))) (q (q (q (q (w 0xb443198b5696df 0x3400886ee96e3 0x2dce37d80070df6 0x4400680070ccd) (w 0x1c0e64b758fb6 0x4fc38a4b778022 0x14f434b826a96f3 0x13464e584d08d2f)) (q (w 0x2de24e5c3610f75 0xa945694b798296 0x2df624e84be96f7 0xad416d86031052) (w 0x86413b42db83e2 0x20c1384b7f83d2 0x2e0e2ce88209703 0x19043ab845b0ea5))) (q (q (w 0x440038756970b 0x6e400a4b87801a 0x6dc3634b898c82 0x16744124b8b8372) (w 0xa41218278971b 0x52c3834b8f8006 0x3400a4b918286 0x2e1e3e68b869727)) (q (w 0xc1a539c01114e5 0x21841cb4947928e 0x291c2c9486184da 0x2e562cb89a2948f) (w 0x1cd25cbc10b05bd 0x9c0d04b998122 0x2e7615982e09737 0xc0c182804d0455)))) (q (q (q (w 0xe461c885148457 0x12b40fe82cb03a5 0x28fe1e68a3e973f 0x2e861a980b70081) (w 0x20ba5d1c1f104dd 0x11025d2c597075a 0x7d413d4827904e 0x179e23185e6974f)) (q (w 0x124622a84090921 0x2ea623284630c51 0x26c25d5c36b09f5 0x11942f349b18836) (w 0xbac17385aa8bcf 0x2ebe1ad8746975b 0x15be28e856f0b19 0x23d25d8c1511125))) (q (q (w 0x26c0d14bb387ae 0x2ede11d8278976b 0x1392460c0951181 0x11642444bb98d02) (w 0x2ef60a989589777 0xf5c2a784ef08a5 0x2efe0a485a089df 0x2e525e0c3a91049)) (q (w 0x14b25e1c4ff1772 0x130446a4bc58782 0x124c2398adc91ab 0x24c44c48bc7892e) (w 0x19e03380ae9793 0x2be2c884df0881 0x9d226fc07704f5 0x219c0ce427583d2)))))) (q (q (q (q (q (w 0xed45dd4bcb860e 0x41c2d04bbb8b2e 0x4b401288f0979b 0x9616882d30262) (w 0x1a52478c0291449 0x134c54f4a2588b6 0x2f3e56e849889a7 0x2b724f5c9eb141d)) (q (w 0x2f4624984950846 0x9e25e9c2b50c25 0x166c5af4bd58136 0x2f5e22d882096bf) (w 0xd125ecc8651239 0x2f6e29688c9071a 0xb7a511ca230a61 0x65417046a78d4e))) (q (q (w 0x5145df4bdd84e2 0x2f360808bcc977f 0x8840f781eb12a1 0x106c2424bdf8436) (w 0x2f8e164858e97c3 0x24925f2c4590b1d 0x1acc16f4be78446 0x127c25f4be984de)) (q (w 0x2fb614381fe97d7 0x125a5f7c93d10b9 0x11d449e4bf1927a 0x169a5f9c495092e) (w 0x12525fac08b010a 0x102424b4bf78782 0x2f6a5fdc39d17f3 0x20fc1364bdb87e2)))) (q (q (q (w 0x2ff61118302907f 0x18a41b383a30729 0x12742a0462f8c5e 0x277658289dc97ff) (w 0x30064dc867f09d1 0xd12601c0911085 0xd8448f44d789ae 0x301649e8492923f)) (q (w 0x2fca603c4950772 0x251a604c47312ae 0xef442949478446 0x30360ab81a09817) (w 0x303e39085530e49 0x1f1a43cc8790571 0x1fda608c7ff08b2 0x26743fb498d931a))) (q (q (w 0x30561e38a629827 0x7260bc327080d 0x7a41338c1984f6 0x21e2133c27f00ee) (w 0x240a064c1c70192 0xe8c4c24879926a 0x10443724985881e 0x1d123bcc779090e)) (q (w 0x1d1260dc723164e 0x306c23387ff164a 0xd6402047458ef2 0xeac1d486e086b3) (w 0x306e2cb87d08ef3 0x1baa3d4c4590f51 0x2dda60ec10b01fe 0x5ba5bbc1e7001a))))) (q (q (q (q (w 0x20aa0b7c011001a 0x1f8c5394c1f83e2 0x308604186e294e7 0x308e37384590dad) (w 0x1f0a577caef0e85 0xc4a612c71f0282 0x26a2613c36d16ee 0x2bc41cc4c298296)) (q (w 0x126c4814af183e2 0x12b425485749857 0x30be2d88a2c985b 0x208445083730881) (w 0x2e4a618c4571372 0x62a5c9c0070022 0x1fc2237c46f01e2 0x1dfc29048fd91fa))) (q (q (w 0x180630082e09867 0x2f8261ac0390259 0x7c425e4be18746 0xfc41fc812e986f) (w 0x30ee403818a9873 0x3400380110c81 0x67e0a9819e987b 0x3400380110c4d)) (q (w 0xad41e68540987f 0x1f743d788709883 0x97c5434c438ec6 0x11643e04c458a56) (w 0x17741774c478fe6 0xd6c22a84508bbb 0x31261e588e288a3 0x2dda625c25f0a55)))) (q (q (q (w 0x6b43874c4d849e 0x31460f88b22989f 0x30da629cb1d0da1 0x6cc3644c558986) (w 0x2d9c39e4c57835a 0x1c8c51587c696cf 0x1fe2515c79d0fe2 0x1d0a62cc59f0b32)) (q (w 0x88c3f64b1f963e 0x7841544c5b8f32 0x28bc3654c5d83ba 0x2443964a2f98ae) (w 0x28f651e879898af 0x26425eccbd90b99 0x6ac38b4c5f835a 0x34003875298c3))) (q (q (w 0x6b43744c638022 0x6dc3834c658362 0x30fa632cc650dd6 0x52c3ce4c3f8fbe) (w 0x1efc6314c678f8e 0x1b9420e86c698c7 0x31a624384890756 0x1b22635c6dd1725)) (q (w 0x2e2e5c586e90376 0x31b65b981b71879 0x1076382841d0ffd 0x2c92637c4670e45) (w 0x31c6245848708b2 0x31ce3fc84670e3d 0x107263ac3a90fbd 0x1c1220ecc6908b2)))))))) (q (q (q (q (q (q (q (w 0xa9c61f4c778826 0x31bc3ff4c79853e 0x107620e8c7098df 0x2042638c2a315a5) (w 0x11f424384890752 0x31ee04186d69023 0x1b5c63d828904dd 0x11643824c7b8f86)) (q (w 0x31f661181bb0dee 0x31fe37f81b70e3d 0x6dc38d4c8193ee 0x29ca636cc6d16e6) (w 0x321618e8c838636 0x113c229854d133d 0x308c54e8ab08a9b 0x1f2220ecc69083a))) (q (q (w 0x112a54ec79f0296 0xeac3714ab182b6 0x1fe44b787f498d3 0x1e7c11187f2990f) (w 0x321e64387f69913 0x130c46ec5b511b9 0x2a8e551878e9917 0x2bf2646cc711611)) (q (w 0xff44fb85b50b12 0x1cf257ec3a90986 0xc7461f4c8f8752 0x2dd2649c31b1923) (w 0x325e18d8c95863a 0x2e4e36e831b1725 0x147a64cc6450dbd 0x2d6c52c4c339866)))) (q (q (q (w 0x267252cc7f50fda 0x1c6c61e4c9b98de 0xda44cf86ce987b 0x119c5934369867e) (w 0x104c37f4b25964a 0x327649787c2964f 0x1ba264fc4130de5 0x244c11f4ca18826)) (q (w 0x24c0b281a2847f 0x320664089709227 0x28a625c2a11895 0xd4c0214ca380b2) (w 0x1b92021c0bd017e 0x9845a74ca58106 0x2e860108ba0969f 0x2e7a130c2610721))) (q (q (w 0xa8c63c43918386 0xac61a082b0973f 0x2daa585c3331615 0x16644834b6b85ee) (w 0x2b8e2cd8ae2920f 0x2f82012c1dd0049 0x2ccc4624be18b3a 0x142e255850a918b)) (q (w 0x2f7a269c33b09a5 0x71c4a84bdf838e 0x1ea62cc87a892a3 0x30ca54ac1db1529) (w 0x6d40714c338b2a 0xac619a82b081c7 0x26c2585c33d1615 0x16645f249b18b3a))))) (q (q (q (q (w 0x134e19984d297cb 0x2f6a417c597105d 0x18fc1b44bdb9666 0x31e61d5839886d3) (w 0x1fda529c05d14a5 0xcfc5084a5994b2 0x284654883dd07de 0x1bca653c25516ed)) (q (w 0x902654c6d10376 0x13fc3e7424f849e 0x294e0058a529957 0x1b7a656c85b0731) (w 0x316e1118c5b0512 0x10ce24b86370865 0x2ce2657c95d078a 0x1bda658c8dd12de))) (q (q (w 0x32ce39986d7035e 0x28b265ac1af0d91 0x1c9403f8a2d8356 0x32de3a186e70f92) (w 0x1c924c9c9930dd5 0x1c7a65cc7430352 0x2d2265dc73d0352 0x29ca65ec317062a)) (q (w 0x1b3a65fc317062a 0xc6c5c34cc18c62 0x33164c484969987 0x2f44234846b15ba) (w 0x264c0d48cb4998f 0x124c2118a0e996b 0x69465181a09993 0x332e1d683989947)))) (q (q (q (w 0x26522f7c3ad0bdd 0x1e42496c497125a 0x32c45a049958822 0x8e41c14cb191ba) (w 0x326c3fb4ccd862e 0x237e46f88c49937 0x16442c68461181d 0x1cd2559c58d1566)) (q (w 0x303e51786d918c2 0x2c1e24b8b07026d 0x1f5a630ccb1190d 0x32ec37f4c878822) (w 0x200640087d09963 0x21c265dc1a90e2d 0x163450283eb0aae 0xed461145578b22))) (q (q (w 0x1d0c04086e690e3 0x333e1e284969847 0x19256fc9db15bd 0xa242f74cd186b6) (w 0x334e09f83048bdf 0x335638081a90e41 0x1dda66bc091128d 0x211439d4cd98cb6)) (q (w 0x1c1c0da86ca908b 0x2a0a4c9ccb51326 0xa7c5b98c3d0352 0x12743264cb59326) (w 0x337610c830299b7 0x337e5a48411170d 0x33863fb84110fa1 0xc8a671c9950f39)))))) (q (q (q (q (q (w 0x7a447b4ce58526 0x2ede04a8bb699cf 0xe62674c1cd0705 0x58c4ac4ceb8752) (w 0x2aee04e8aba99db 0x33be0af81550c81 0x19725d5c23b1755 0x2ffa678c15f02c6)) (q (w 0x14444ff4bff879a 0x33d63bb873a99e7 0x312267bc49d1419 0x7a458243d187a2) (w 0x12c425985289893 0x17be04185ee99f3 0x33ee19f83d512f5 0x33a60e881d719d1))) (q (q (w 0x1d22bdc1650af5 0x13bc395425984b2 0x33f6104832289df 0x47c09080e5005d) (w 0x57c0b18626805f 0x257c08a81a481cb 0xc8c46988da823f 0x1f7c3d883448243)) (q (w 0x340649b8cfa99ff 0x2424681c90d0345 0x166c2ca87f89a0b 0x1fcc3bb87c89a0f) (w 0x327664e87c09a13 0x14b2685c2ed0df9 0x165c3fb4b299652 0x20436b4d0d8b2a)))) (q (q (q (w 0x209a687cc29118e 0x34461b088278286 0x1572689c59712f1 0x2174416469f8d3e) (w 0xce419d84769a2b 0x17d60f885f488ef 0x14b426a85111505 0x2bac3e74d178a5e)) (q (w 0xe1c1c6893a95d7 0x2dec18e8cc2870f 0x346e1de84969a33 0xb7a68ec1f3116d) (w 0x199a68fc2eb03da 0x94411f4d21977a 0x24bc43487769a47 0x349668387fe90d3))) (q (q (w 0x2b4a655ccab0fa1 0x20c00a4d278526 0x34ae27f891e9a53 0x3392696c3a90f85) (w 0xc745ab8d2f85ee 0xd844c14d318636 0x34d65c883049a67 0x25aa686cd0d1a49)) (q (w 0x1c0c39187410282 0x34de42387689a4b 0x1d0c39d8d330e79 0x32ae65587d69a73) (w 0x226a69dc2370399 0x334244dc38d0702 0x306c3eb4235846a 0x10244fb4c1b98b2))))) (q (q (q (q (w 0x34f604086d099a3 0x1cea408c8231021 0x30bc41c482395da 0x30be2cc87fc95db) (w 0x24f41c6857f0a51 0x1ed43f18497092a 0x32165bd8c849a7f 0x20c6a0c2790039)) (q (w 0x259400e4d4380ee 0x130425e8c3703d2 0xa8412f82510a56 0xa6c5788784897b) (w 0x2dec539496584fe 0x24d425e8965129a 0x34fc1ce83990c6a 0x2dec48b8a72897b))) (q (q (w 0x20c00e829b129a 0xf0437184bd00ee 0x268420144bd9a7e 0x268612f852c92cb) (w 0x1012413c461104d 0x222e07f81f11116 0x14c225ec5670979 0x34fe0ed820d0a26)) (q (w 0x16126a2c87b13d5 0x351e24b842d0a4e 0x12f429983231a8a 0x263c18a82d89a93) (w 0x1a8424681e7001e 0x2dec625829b126e 0x15fc21383231a8a 0x7e2350c4a31a92)))) (q (q (q (w 0x79c49b498f8052 0x16046a2885d1896 0x1a842c182f905e6 0x1a860418af08b03) (w 0xa6c1ce86dd003a 0x2ccc67c827f054e 0x222a2c0c5811a8b 0x7e459a4d498106)) (q (w 0xbe417981ca966b 0x9dc47882789a97 0x5be0b78c2691e3 0x309e61f85970ee1) (w 0x9da6a6c2f905e6 0x66a4c7c279131e 0x20642444d4f8102 0x354e5ed84969aa3))) (q (q (w 0x1a2c244837b0a3d 0x1cfa1bdc3af0cbe 0x2441cc4d558122 0x356609f81989aaf) (w 0x1fc41fc83f0335 0x6840a886249ab7 0x18920cfc19f139a 0x20726aec0970126)) (q (w 0x11bc1ee4d5f873a 0x1674208881c88df 0x279c13f88889ac3 0x358e6b087fb185e) (w 0xf7422c8ab10f89 0x115447980f10ffa 0x1e1463487011ac6 0x1dc04e805d0376))))))) (q (q (q (q (q (q (w 0x2c5de8b3b0dc6 0x44408786249677 0x60c4918a729ac7 0x60e011831d0636) (w 0x1b8c6ae86250346 0x2cec6b187010376 0x130433b85909247 0xbb446e86b11abe)) (q (w 0x27dc3fd85b50fea 0x1ff41518c710b32 0x357e18e831b14e6 0x1ff422c844d0f89) (w 0x3545818d5f08aa 0x6ec371892301b2 0x11f459d8d630e02 0xa9c44386449247))) (q (q (w 0xe746b087fa910f 0x1a3a59dc0bf13ce 0x27dc2b88505081e 0x1ff416f85910b1e) (w 0x1f84309865517be 0x164c30382c50f66 0xf242cf85b50d62 0x1e142cf8a730c36)) (q (w 0x2cec14c829f0546 0x116c3cd88870fea 0x1f1409c816300aa 0x358c04989130346) (w 0x6dc0dc87010dc6 0x141607c89230e42 0x16c4491c0910339 0xbdc1788a729677)))) (q (q (q (w 0x320a6b2c3231abf 0x201c09b4d678546 0x359c6b24d698316 0x1c043718721063a) (w 0x1cfc0d881b3035a 0x26cc53945058a0a 0xc746af80ef1acb 0x4b401c8c8281df)) (q (w 0xc746af80ef1ad7 0x6cc0d686e30e42 0x3be28281a10e7e 0x35ae0bf8d5f1ad5) (w 0x35b609788070185 0x1b8c390831d1ad5 0x3bc28281b3035a 0x166422c881c9ad7))) (q (q (w 0x4d609a87fd0812 0x31a409a831d1abd 0x67c31287c50042 0x69402c815102ae) (w 0x9bc5f6850a826b 0x2f7c1f28be10b22 0x17e4358835d06c2 0x195430987a910b2)) (q (w 0x164c2da861b0eb6 0x1ff401887fb1072 0x1f84123829f13ce 0x1e1423e87670f66) (w 0x33443fa419f88b6 0x67c6af86450262 0x5843cd87c508b6 0x2cfc6ae815f01a2))))) (q (q (q (q (w 0x4d439081b90dc6 0x35ac39f81a500ee 0x34628280ef0272 0x6840a88d5d0349) (w 0x1cfc371872101df 0x1c040d881bb036e 0x3592068c50501a2 0x9b209ac31d0636)) (q (w 0xb7c2db8bdf0506 0x20f443a8607055a 0x67e2cb8b950b26 0x2fdc0c4c1890185) (w 0x67c3cd45058782 0x84c28283190fea 0x253453987fd03f6 0x1dc04d87850642))) (q (q (w 0xc743b387b30fc2 0x4d609a82e301f2 0x68c4af81830c49 0x2ef42eb80ef026a) (w 0x3443e9873f037a 0x272209ac0a702ee 0x24f43fd859b0812 0x1f8c3da8931178e)) (q (w 0x60e09a80d10fa6 0xf0406083570865 0x24f40c187f5054e 0x3443e98931178e) (w 0x12520c1c7e30f6a 0xa9c1e0819f97b6 0xd5c1908188837b 0x2f1c49e8433092a)))) (q (q (q (w 0x1ed406887d31262 0x20ec0ce45058fc6 0xfd40c581390b6f 0x141456e80b3100e) (w 0x1c0407e818300ee 0x1fec0de87f50b36 0x1ed44988bc7127a 0x4d406887d30fc6)) (q (w 0xb243bf894e8307 0x20f440f88dd0d16 0x166c3b387b30b6a 0xf7c3fe87fb0fea) (w 0x24f4204839d15ba 0x3443e98931178e 0x622164c7e30f6a 0x10cc24a83571ace))) (q (q (w 0x60c176831d0592 0x24f407e87fb037a 0x1f8c4988135178e 0x1c0406887d30f6a) (w 0x207c3588b4a826b 0xc7453981fb0b6a 0xbb43b387b30636 0x145c683882d068e)) (q (w 0x1ed45f987fb0ffa 0x1c0424a84550fc6 0x60e20480d10fa6 0xc7418d8d2714e5) (w 0x6f41a78cae837b 0x145c09a80d10fa6 0x32bc3e942c98306 0x60c1a7851701a2)))))) (q (q (q (q (q (w 0x13dc3f74505826a 0xc744a3823f0baf 0x3cc09c81550f36 0xdfc1c4838b1842) (w 0x3443e9893d0842 0x201c38081af0e7e 0xa243f187b50306 0x4d437182c90f0a)) (q (w 0x2f7c16f41838a0a 0x164c32a8607047f 0x9ea164c0ff0d7a 0x824164801d013e) (w 0xa942ca832305c6 0x54453987fd0c4a 0x28a43cd831b0272 0x25741fa88f30632))) (q (q (w 0x1f843da87e3141e 0x32143fd831d0f66 0x3443e981830fea 0x4d437181af0e7e) (w 0xa945ed42c98e02 0x13f42ca89c28a0b 0x20b43fe83550a52 0x1fec1648455091a)) (q (w 0x1f8c0c187f5190a 0x60e06887d30f6a 0x30841cb84eb04d9 0x24fa164c6e30512) (w 0x147c52e84cf03fe 0x20b41a387670f66 0x1ff42cb87b50fc6 0xa345a643558ff6)))) (q (q (q (w 0x6f43fd82ed06aa 0x24bc3f782c9003a 0x17e434586a50d62 0x20e42c985b510be) (w 0x115437187670f66 0x1ed43f1882d068e 0x3443e987fd0b2e 0x34541ce89490fea)) (q (w 0x4d40c18493092e 0x3443e987b50fc6 0x2d4c3f741358e02 0xee42da86b1125e) (w 0x11a422a85171292 0x1b8c3da8add0926 0x1c0409a8721036a 0x60e06887d30fc6))) (q (q (w 0x9fc09088ff1565 0x13342ad89db0a3e 0x207c34586b1099e 0x1d9c3d985b511ba) (w 0xbb409a8cd50e7e 0x10841f687fb0e02 0xf7c0c18409100e 0x1ed43f1839d15ba)) (q (w 0x6d437180d10fa6 0x60e38081350e42 0x10240dec0ff0d85 0x1f4c0c184970593) (w 0x60e3fe870101a2 0x60c1aac5970ff9 0x29cc12e892c8307 0x2fdc4a684970a0a))))) (q (q (q (q (w 0x60c3fa82a70782 0x4d439081b50dc6 0x3443e987b50e02 0x17e45ef826e826b) (w 0x60e2c986130caa 0xee63d987e11842 0x1e1465f879b0286 0x9fc15382a50536)) (q (w 0x1f143fe85950a5a 0x24dc3fd838d0e42 0x12542158989105a 0x2c2c3da87e3092e) (w 0x123609a80d10fa6 0x13360988111160d 0xb7a282c09d136d 0x164c32a860704ca))) (q (q (w 0x358c28287850772 0x2e84097426581f2 0x50c1288265034a 0x1fec18b85950f36) (w 0x133417182fb1abe 0x1ff40d5873f16d6 0x11a41fc87210f8a 0x1b8c2118493105a)) (q (w 0x2c2c24683c112ae 0x3443e987b50fc6 0x1dfc46e4265826a 0x10fc204858f07ca) (w 0x1f1455a8ab308c2 0x3443e987670f66 0x196c3fe872105c6 0x166c2da86b11072)))) (q (q (q (w 0x9943fa82fb0ff6 0xa341dc43e5826a 0x5c53e89510f0a 0x1441f28a7f0c4a) (w 0x195442f82ad072e 0x1f8457c88390c26 0xbec3fd859b0f66 0x1dc13287f5026a)) (q (w 0x6940d080590272 0xc74123839d0dc6 0xa360ed8cbf0f36 0x166c30982ad07c9) (w 0x1fd409a82fb0ff6 0x214c24a893704ca 0x1f4c3da87e30c6e 0x35b21f2c13501a2))) (q (q (w 0xa345e88add07f2 0x9743cd83e51742 0x1f8c18e8257197e 0x6940ed81350f6a) (w 0x68409c80d10fa6 0x124c0c0812e851b 0x254418b879a8303 0x19d43c281ef03d6)) (q (w 0x7a43fe892f0fde 0x16d430386b105be 0x124c22a883d0b26 0x3e46b18127008a) (w 0xbec3fd859b051a 0x1f4c3d987e105c6 0x9943fa813501a2 0x1e1a123c961048e)))))))))) (q (q (q (q (w 0x11d4479428d82c6 0x2dac18f89890246 0x25643f582a918ba 0xbac2ec81d287cb) (w 0x2f7c05382df037e 0x1f843c282a90436 0x6fe15687670f66 0xbac2f4824b1385)) (q (w 0x98c13e81e905be 0xc1c18282ad037e 0x1d9c3f086070b66 0x3e40c6811901a2) (w 0x9943fa859b008a 0x137409a8d630ffa 0x1f140ee84610b26 0x17c0b2872110de))) (q (q (w 0xf9409c805902a6 0x1ed43f1828d0f36 0x357c08789d30646 0x166c06887d3048e) (w 0x358c3fe82650fea 0x214424a4045826a 0x13fc2da839d0d62 0x1ff402287ef105e)) (q (w 0x91c6af832304fe 0x166c09a80d10fa6 0x1163fd82650fea 0x22c445780bb0999) (w 0x10ac249849716d6 0x357c191810f008a 0x3443e98135048e 0x2dac5d088b0808b)))) (q (q (w 0x2d20dfc493092e 0x29cc169812d0042 0x83c45a812c816b 0x10a421180b503ba) (w 0x1140d281a1037e 0x1f4c1238d5f0646 0x1f12022c13501a2 0x18c422583b90296)) (q (w 0x3a43cd849507ba 0x166c18c818702fe 0x4b40d587fb0e42 0x1b8c21584230f0a) (w 0xa8c5b58293041e 0x9943fa81350fc6 0xc8c13f80450e7e 0xbfc0d10fa6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1425454),(15,15975051516713879273479),(18,815243352043864208),(23,209530010094338696736556621852831749666599765115322385),(24,16644833409),(27,6789163014883785252999),(30,7822338328240803946633),(33,53198934853679317580349574),(34,133051578204193),(43,918845935957803149),(49,8707921672960638042284),(51,203543699298603833271004418297796624095009789440016390),(87,7708172342585058639872490431930394),(88,82209907429036953385967623),(90,40213203810029871260399491743787114610),(100,282270278373146871828672757766),(104,133048558166049),(113,386577386038278509654456906192164514570246),(114,8855279415932480438384),(119,8928940290337905188978),(121,66498742214450520209424524),(137,10604445847),(139,1062978719844090060),(143,87421376118918),(144,1116994973981704344),(154,133051108442145),(182,878304192523108507),(183,564566551271195428713596698780),(184,981886983952629915),(185,125903880405126),(188,123615100178952994481725446),(191,8929052886925658964001),(192,68010047157495888950247560),(193,316942875637783672602652524558),(196,8154397726069675401352),(207,8892344072755134087344),(222,8590655513),(224,80273610948643),(229,8412526042313250930856),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(251,11678318759),(252,11275657350),(255,2535600817311215543840439949131810),(258,130870057148278909912268808),(270,2170465435547780508135207559380998),(274,1693419988130209817),(276,10994520702001000833034),(277,94911671576630320557309996),(278,10994736881380184383498),(282,71030775169441384855855179),(287,6287794585089327899150326666977302),(288,1053937981860438154),(289,1053944578930204810),(290,1053944579064422538),(295,1053939631262097546),(300,918831641232777354),(301,1080993118353236138),(304,16108069005),(306,133057081131041),(307,3288653839),(314,792729753094307879),(326,1058448728715944075),(344,8892389116998885998797),(348,11289920815357093109778),(351,102266662445202),(352,133053390684339),(353,133052988022930),(356,14563672089),(359,183625623232592),(364,8670987639222433071242),(365,517972784979574831),(388,576493191252230170),(408,14794739153262386675778),(426,133049564938353),(428,1049431081818857606),(431,576524531696156754),(435,12175328519691929477130),(436,1090000317608321229),(438,1026919683100868776),(439,128656887865482),(443,22415122509),(445,124524082295749764014538784),(449,1080993118353195178),(451,9150670553429292196040),(455,557139818393957665187208216715),(456,1819518574713471015),(475,2974031),(476,599206505066510105367445626906),(479,12619095225769587834964),(488,2332724717515814161207132285911046),(489,12470512453668838203410),(492,133055538430163),(493,119860996235410),(509,10671472667),(510,66528239034456),(526,871584749101188862991967985696),(530,9187505488733100589209),(534,16443654365),(535,136354811609305),(537,1117016416606290072),(552,986403777450582091),(567,599229175487981102918083428492),(568,8412710713539151020189),(571,123160135155913),(584,123709017530457),(591,194621209395299),(592,9150684067525970903218),(593,2040035),(606,136905372737650),(616,2434166482744992868098160277864488),(617,9187564041576979701936),(619,72846377841457033391915177),(620,131957033337000),(621,136355079848104),(623,96768768655375),(629,129758143275051),(631,604188190085763268651303256211),(645,277331515939597768003812868140),(646,500916249596007452945072035872107003445314),(649,130307833176236),(650,131957301805228),(657,238048025821206),(666,188024206614616),(669,1666395641519816795),(671,1544798451580682290),(673,1288047087694594065),(678,73451099037210425460940954),(683,284382826461062936443496834307393108806680231052378146),(686,13724918087124272185396),(687,921139219441970303187357958226),(688,1982691),(689,134706416484532),(690,136355885252788),(695,7708226811946787259666526789640240),(700,316949224343182217754622492704),(701,1058466873409265803),(704,136905372737755),(709,13577366650333239771233),(713,3539072),(720,14351864145614343323654),(721,120407194837134),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,3449143),(727,3481969),(728,3514655),(729,3547451),(730,3383424),(731,576477796478664718),(734,39553003206428811355513983346237819938774190268430),(736,3350805),(737,3514649),(739,3514653),(740,3547421),(741,3383583),(745,157232310509594),(746,3022976),(747,8929287092249566265450),(749,3187043),(750,297135834677144667480610062360),(751,3186987),(752,3285347),(753,990912324880752787),(754,3318099),(755,122408351372412926619615298),(758,1121523865061097589),(759,4612194984013112664081),(762,70371898638350),(764,3547439),(766,3383607),(768,1844886099645736075278),(771,3547447),(773,102816753590396),(776,3350841),(777,70372704010266),(780,2842939),(781,576511335945879578),(782,80273610948709),(783,711649014735487006),(784,1058469622188753101),(785,1058448728514674830),(786,1089951383434608754),(787,1080944184179867760),(788,15052993570294320398402),(789,6774587281134452704862011895906370),(791,67797402372311844229080462914914631690),(792,1026940026280878283),(793,101716571013289),(795,15101239504),(796,1053944579265749130),(798,3187027),(799,1085496717980950733),(800,702641815480746012),(802,16174743697),(804,16645005533),(806,196820702470242),(809,7708172398800220013494626989596701),(810,70372703944730),(813,3514715),(814,1116972981198831736),(817,196820702347305),(818,10670530575),(819,1053922586415644778),(821,1917155),(822,265735469839654937),(825,10671472663),(827,1085495067505197165),(830,157232310509582),(831,3416427),(832,3481963),(833,596757225045801650684908077250),(834,166029477404714),(835,517946395290976278),(836,563003285842886688),(838,132507057660088),(839,297140974714950986839901093940),(840,132506990280809),(841,16174940329),(842,12765561280206010277917),(843,287236849347309189185243791398),(844,3449203),(845,564559297458018821956389093522),(847,14757935755252007075892),(848,43983686721553),(849,563003285842821152),(851,170436113776662),(852,96218677174414),(853,12483715218),(854,190770636734478),(855,14315123807345938333762),(857,466993),(858,12987016787981636993041),(859,15100256337),(860,98416962257043),(861,123709555384477),(862,70376864759833),(863,14942407690241203339330),(864,247615514018863101733507317766),(865,8590655510),(866,576510785586020383),(870,222109000089699),(871,1089992070801293514),(887,684627416971264024),(888,1094495670428213395),(901,648596970684858415),(902,16645005524),(916,1414180314733232157),(917,1094477525197996179),(930,106394622413788642609471520),(931,12765561280205473407007),(933,837749804301860922),(934,1657386792527863881),(935,1058448728716075162),(937,981864992377716826),(939,1008886590141939808),(941,4722780864068108902429),(942,64080595611984007657504902),(944,576519582350270546),(946,83573018345615),(948,8633918497494601515146),(950,1053958323832209555),(952,98967590600828),(953,96218408689806),(955,1558304301117038618),(956,131951059804241),(958,1540294300586934294),(959,2535600816102142132265419658395682),(960,13577366650331427610672),(964,123615100291544634567647238),(1013,96217939001483),(1024,8855446057364291846193),(1025,183626025934922),(1026,24025825315),(1027,1026942225639678146),(1028,3383655),(1029,131951596937240),(1030,2941231),(1031,1117015860474355808),(1032,74962255937879908031365152),(1033,3449209),(1034,8264979067335235330075),(1035,247615513981974117185715519494),(1036,2892063),(1037,576527279736537113),(1040,576514084792041504),(1041,1053962170175938590),(1042,576514084523606048),(1043,4612095886679368613917),(1044,3481959),(1045,70376462573606),(1046,8412728729037172129949),(1047,563012083009585200),(1048,1058466323049701515),(1049,576522881690370096),(1050,3547423),(1051,8855419025868775497821),(1052,3506304),(1053,2351232),(1054,70372502683670),(1055,14508844018487257410486286),(1056,8670739917045080899614),(1057,10551947470165694996494),(1058,747786512751789650465547075598),(1059,8965991420966902775942),(1060,1711436585998581813),(1061,1288082821822488590),(1062,8412728728488691384474),(1063,10537107514),(1066,16174743727),(1067,15101296729),(1068,3514721),(1069,3481935),(1070,132506252411081),(1071,3514703),(1072,2951812344557387202574),(1073,70377133736044),(1074,3416379),(1075,2580767),(1076,4612194984015327617050),(1077,80273610948732),(1078,6862904954082770862138),(1079,102266930888860),(1080,8043428996612623147089),(1081,3440768),(1082,3481903),(1083,170428060811295),(1084,28253634607),(1085,14765744323),(1086,2810167),(1087,3449175),(1088,2810143),(1089,3383639),(1090,157783274340374),(1091,8892019777293851410572),(1092,70371965788174),(1093,396343158641991694),(1094,22482190358),(1095,986403780672577695),(1096,3416445),(1097,87421510426771),(1098,102815008759955),(1099,986391133402873998),(1100,842260551895662682),(1101,1058467422225785007),(1102,265739868355903510),(1103,3383631),(1104,3416411),(1105,2842967),(1106,86870076629022),(1107,72541378852452183578951694),(1108,1116994972370542650),(1109,136355549806721),(1110,2941271),(1111,14832279698),(1112,995414277253963912),(1113,1085496168627699916),(1115,196820702470182),(1116,1121517817746890888),(1117,1053929181941620766),(1118,1053965465825337440),(1119,8265123215508995563547),(1120,842269899086766219),(1121,1771099121151472033806),(1122,1117025214578163880),(1123,576478346570022926),(1124,132505715417264),(1125,123159933321309),(1126,15772237997),(1127,131957301846188),(1128,1414189110826229786),(1129,136351858401432),(1130,132502963200105),(1131,8892384587557446713513),(1132,94018915745931),(1133,102266997932188),(1134,576527279736946744),(1135,9150670556724806910120),(1136,102816485294234),(1137,2028448957264014187361744988487686),(1138,2028404384168011861222355525255174),(1139,1116979576859156510),(1140,3416435),(1141,11142315338119445266446),(1142,30226503171627150095958022),(1143,56524071171448703609356424),(1144,128104917229738),(1146,990912328639144083),(1147,8633913992245169733770),(1148,2028466290842526529400892819693586),(1149,12483633308),(1150,9150639005139001606187),(1151,990912328639144095),(1152,87421510336535),(1153,24025776175),(1154,563012083009781840),(1155,14020088509751603503133),(1156,129207784136843),(1157,8892393616199057277072),(1158,129207784038539),(1159,1058448728581857422),(1160,7969822199492084179094),(1161,120407194738827),(1162,128657558593683),(1163,11745468558),(1164,96218677321870),(1165,12765709907790410276893),(1166,172631043563546),(1167,13355929156955450859567),(1168,576519582283071502),(1169,1288055334031802390),(1170,70372704010282),(1171,986391134678106271),(1172,14698438810),(1173,123709823844433),(1174,68009751991583457846370444),(1175,1711436585461702748),(1176,123708816728209),(1177,13577366650333239574576),(1178,3449191),(1179,8412728729038447247554),(1180,8412710712439907877058),(1181,9150670557827808493768),(1182,9187505493132019597506),(1183,13872528070710124806169),(1184,1053937981860438159),(1185,1914089222441615402),(1186,1914056233065988110),(1188,16108069073),(1189,1507377),(1190,1482928),(1192,247607957310045204831870730246),(1193,12507189738243388162054),(1194,123709555384531),(1195,8892357587952331268290),(1196,87421510361227),(1197,15101264077),(1198,136354543018136),(1199,10671513742),(1200,1507501),(1201,15101296841),(1202,396361850943848470),(1203,96218677125262),(1204,120410617782426),(1205,1288046537804562457),(1206,123709823754385),(1207,563016481593032760),(1208,576514084792107040),(1209,576527280542253081),(1210,981886983818403975),(1211,10671538191),(1212,576529479364337756),(1213,1053963273782313164),(1214,8670992143371883397274),(1215,71032767710572707816292511),(1216,132506990739625),(1217,13356005721448725102666),(1218,576514083516579862),(1219,792729753027223687),(1220,8412728726838417309849),(1221,132502963167313),(1222,9150521906047507890285),(1223,96768768688296),(1224,10551803340134145040406),(1225,711654513233231905),(1226,1008908579233275962),(1227,72846451542859436610936974),(1228,900821639964467334),(1229,1585335794821406800),(1230,1585329197751697440),(1231,1080993118353596618),(1232,132505111232685),(1233,3473536),(1234,2744448),(1235,8590540814),(1236,576478346570055702),(1237,576478346570022929),(1238,990912328639324365),(1239,1657386792527921249),(1240,1585333595798052896),(1241,12349415569),(1242,1540352033537908890),(1244,3408000),(1245,4722929486155286315037),(1246,8412728721890615034050),(1247,986375739837407374),(1248,7158129430352400441490),(1250,576529479565672540),(1251,11812544649),(1252,8590655519),(1253,1008926170479853643),(1254,87421443252359),(1255,3514711),(1256,576478346570055697),(1257,16241811602),(1258,1085497267669565641),(1259,15101263953),(1260,8855495625551522644155),(1261,2535581007851665260734022372622370),(1262,8633913992795529773222),(1263,15200662114420969373776),(1264,1080965077316993168),(1265,10670530583),(1266,616566986015765833424005963970),(1267,16711549081),(1268,1085463728604979342),(1269,9187564041576979857602),(1270,1085496718383251629),(1271,1657393389933232205),(1272,183628039061578),(1273,70376462442584),(1274,102815008792718),(1275,62128917282904),(1276,68727597850716),(1277,1711436585998639196),(1278,132506722107537),(1279,1117025214578155693),(1280,22415532112),(1281,123624987840961327449432082),(1282,1630361895557636173),(1283,1089973925570625682),(1284,66196437098682903925309578),(1285,1090000317541212365),(1286,1630361895557619754),(1287,8892357587952868163778),(1288,8929278094395086880906),(1289,10671570959),(1290,576522881220706336),(1291,120960977551443),(1292,1540284404310745110),(1293,188021991530515),(1294,1058470171877130378),(1295,11812544665),(1296,11342651537),(1297,72846488431829688402452620),(1298,12765583798204147130397),(1299,132506990543021),(1300,66498447057536491931697290),(1301,777501306706093033125370069039),(1302,10551947454772330766350),(1303,711654512695975969),(1304,1089973925906169995),(1305,1950085030084952078),(1306,873796744135131270),(1307,14020102025498824892461),(1308,183623810932753),(1309,7158124910807975280774),(1310,8855274904080005603375),(1311,1666395641519759419),(1312,129206173147179),(1313,129204025663563),(1314,1878064824006098994),(1315,576487143736950822),(1316,1396179110363332646),(1317,29922832695026112912244742),(1318,1360113478899384337),(1319,16108069068),(1320,8929305058264664907793),(1321,8929210522808490254475),(1322,10201784459),(1323,172627285418026),(1324,111834788989416825521307698),(1325,86871082655759),(1326,13577380161131920097297),(1327,576486592974413846),(1328,1008885488952279121),(1329,188022394601503),(1330,8855274911783164182555),(1331,106390195055573522660458525),(1332,1085496717980573866),(1333,1504264404458881038),(1334,131957167767722),(1335,163425616307353245215308726278),(1336,1089968428347703312),(1337,1089970077414260850),(1338,1026919682966675591),(1339,68915929865480813361356946),(1340,837768498281513018),(1341,96217938968711),(1342,96217938993287),(1343,120407194804371),(1344,3394610781114079592462),(1345,810742502202261534),(1346,911171626797153476288197296158),(1347,1085496168627437740),(1348,96218878566535),(1349,87421443227783),(1350,7158151948349799022735),(1351,121510666330258),(1352,1053962723422060682),(1353,788217356300238983),(1354,70729023469513376347185294),(1355,119857237205085),(1356,8264857502583775559738),(1357,123159598211216),(1358,981886981669904411),(1359,72846340947976033335263408),(1360,120406858768467),(1361,8265123232005697019962),(1362,12416508038),(1363,833262699832230047),(1364,136351858360472),(1365,1504261105521393678),(1366,788217355763310608),(1367,1121521663957368967),(1368,8117553796212875042955),(1371,53199082445646305766228104),(1372,1026923531257372807),(1373,102816082550923),(1374,1026923531257372819),(1375,7158142932354115649670),(1376,716157013348991110),(1377,8670987648018593210506),(1378,91819892392071),(1379,1058470170803527855),(1380,8412557572458511982762),(1381,123709823754381),(1382,121510666248348),(1383,123709689503900),(1384,136904298954937),(1385,16711549097),(1386,15100256345),(1387,72846340763301508094984358),(1388,6457072074813548388382),(1389,788223404620783751),(1390,8412728724089973784721),(1391,63140865388220204789723465664258441250),(1392,1053944579802652841),(1393,1657391190910009392),(1394,96768768688143),(1395,941321048106991645),(1396,1121530463204868265),(1397,70730425165314363635752986),(1398,4722776328030002585614),(1399,981871586695684126),(1400,43983686721550),(1401,9150269687976908865625),(1402,1117025210551607464),(1403,136354475475033),(1404,131955691233424),(1405,128651182694475),(1406,4722929499351104102488),(1407,1053925882802741337),(1408,1053965468308422745),(1409,1089994265327452249),(1410,96768768655499),(1411,557138306461838821665126088838),(1412,92369581219870),(1413,132506252288153),(1414,1085466478122352670),(1415,8892344068353730928655),(1416,1121498023584841758),(1417,4243192539750364233750),(1418,1121528814071316649),(1419,1008921775722152029),(1420,8412728727937257545882),(1421,1288055334098952214),(1422,183624951783441),(1423,1008893188419584033),(1424,70729023428980979902177418),(1425,1612351895698735142),(1426,702640713217318993),(1427,1080947480969617497),(1428,72846414644858892733243558),(1429,130305752514731),(1430,96768767614991),(1431,224308023345251),(1432,15772459226),(1433,16175112368),(1434,6494042136250133119110),(1435,7158129430351393734795),(1436,136347764269161),(1437,1932070080745783318),(1438,96217939026059),(1439,96217938968721),(1440,1117025756146180201),(1441,1117021358032502889),(1442,4624869764775942602002249773301894),(1443,1026919682966675598),(1444,1116991675178483832),(1447,130302598029450),(1448,1026923531190263976),(1450,1062978719843836079),(1451,124806650757288),(1452,1089950282312196177),(1453,1090003059340124272),(1454,8929206002164486258781),(1455,1693419988130340920),(1456,842274295992426526),(1457,123157852962846),(1458,102815612780574),(1459,8855148803289835233310),(1460,66195846802871445708161179),(1461,123709555024025),(1462,511805451490984386646572033744089213370402),(1463,1396179110363332630),(1464,1022418831984132266),(1465,810742502202212376),(1466,1053941280395296874),(1467,1026919682631098536),(1468,981870484633411611),(1469,16712081577),(1470,196820299767846),(1471,96768767647783),(1472,1360112928808026129),(1473,544988887400448032),(1474,67707889381477186628796509),(1475,1008905284121591904),(1476,47153494062834282639663137),(1477,702645114417979425),(1478,544988887132012576),(1479,70729023428980979902242951),(1480,711654509138894875),(1481,774711505421729808),(1482,28455182449),(1483,170428060712991),(1484,1008893184392421391),(1485,87421510344839),(1486,1396148322628190227),(1487,98967925956720),(1488,114910240563337),(1489,166029477404686),(1490,563012083009323025),(1491,792729753027199111),(1492,123315045737123898500644930),(1493,1058470171944280203),(1494,15089981642828732006434),(1495,12766061180315008196639),(1496,87421711753363),(1497,1094495670428459155),(1498,96217939001489),(1499,1058442681200550027),(1500,1914089222441812010),(1501,106390084321065885076029457),(1502,87421711687819),(1503,117570471193471488694116358),(1504,576522881220673568),(1505,563012083009732650),(1506,1085497267669303441),(1507,8412728726287990104209),(1508,8412728714190879137937),(1509,2176904968926251892750),(1510,14351864145615215845386),(1511,68917073743777711762456721),(1512,8412728728487013326993),(1513,70376462180378),(1514,792729753094447249),(1515,4722803382066648186909),(1516,157787636588570),(1517,8892326058356624605360),(1518,767614100101202774585883484187),(1519,30225580726323877744304167),(1521,14020102025497213837363),(1522,1711436585662947419),(1523,576519580135342127),(1524,11438341438628461461518),(1525,1612483287808032806),(1527,75264524628598617919791298),(1528,9187505493131415617730),(1529,9187505493131415535773),(1530,122406174417886809864421391),(1531,132506252443793),(1532,15101198425),(1533,15100223569),(1534,1414189110826254383),(1535,1666395091227074610),(1536,576519582752784426),(1537,10551947470166701637663),(1538,9187505493132220924098),(1539,9187505493132220842129),(1540,75264524628598619060584605),(1541,123708548259985),(1542,120407194837142),(1543,1008893188419747873),(1544,1117012562409168989),(1545,106394622792077815088644128),(1546,188030649040927),(1547,22951780374),(1548,96768164479022),(1549,16107962497),(1550,10604445719),(1551,70376462573615),(1552,1089950282311655439),(1553,86871083286543),(1554,8855419025868774957083),(1555,1080962878159519873),(1556,4722776342873476685846),(1557,24026832943),(1558,1693423836756484184),(1559,133049564938337),(1560,4722803382066446860314),(1561,61147023406922231373257586619848196130),(1562,6789163011584847675537),(1563,24025825327),(1564,995412625906122888),(1565,564566249851460306447029665932),(1566,810742502202245148),(1567,1080962878159519856),(1568,1666395090623094843),(1569,594245071879327059109264850984),(1570,132506856521904),(1571,1053962166686457949),(1572,96768768434215),(1573,16175136941),(1574,1026919682966642856),(1575,6862891410292029530143),(1576,1612351895698735151),(1577,12323262789940018626607),(1578,196820702470191),(1579,837756396002205711),(1580,16107184225),(1581,594281947880267333963476230187),(1583,10551974491763392094230),(1584,74962330121172971688755256),(1585,981883686357368922),(1586,711654513232846881),(1587,9150566947541339070491),(1588,1089950282312065105),(1589,810742502202146832),(1590,54408008319310178454085665),(1591,1116978477548707933),(1592,16711491729),(1593,1080949679992873053),(1594,131956764057681),(1595,83571206004825),(1596,183624951537678),(1597,91282754799923772919242790),(1598,8043465042452072341537),(1599,8855139800492855271457),(1600,72541305245646266477281368),(1601,1089965679099224178),(1603,123153624801369),(1604,1053944575707963435),(1605,576527280340926520),(1606,1121483179171127326),(1607,1080950778497736734),(1608,1080962877890994288),(1609,131952670908528),(1610,1053941280126771306),(1611,128654136025194),(1612,1085496165405638672),(1613,106394622792097607841488928),(1614,114856808354507320143347802),(1615,837753100084912186),(1616,702645111263797276),(1617,783713756404383878),(1618,1116971880478531599),(1619,1067478468093370536),(1620,6862873421734660751393),(1621,1080992568462647392),(1622,28521922574),(1623,9150666048178987663504),(1624,8855148809893817745441),(1625,8043492068451037167649),(1626,54408192786752015330115617),(1627,86446239594516636052193327),(1628,711654511353274393),(1629,8264843959342521901081),(1630,136351992578168),(1631,133053457694834),(1632,73148424792895005734371537),(1633,1008900885806555232),(1634,8412728721890614984857),(1635,8412728727937257513105),(1636,8892357587952868016281),(1637,183626025279502),(1638,1080993118353318063),(1639,8855450584057690783888),(1641,1414162721943052317),(1643,3947868970543292342298),(1644,1932103070188789786),(1645,1612355194770563179),(1646,172634801659954),(1647,9150593965844059193433),(1648,1117024664016519257),(1649,1117015865373171770),(1650,12349464745),(1651,8633913992243559088167),(1652,8855495607955443761286),(1653,183626025934862),(1654,102815008694411),(1655,6899798441129537486876),(1656,9150427321111833264248),(1657,1117025214511046829),(1658,104580717184511244448808986),(1659,1630366294208110634),(1660,16175112400),(1661,1094503367077224661),(1662,11812544679),(1663,1080980472493310064),(1664,601709589665870997346227650754),(1665,1058470167917576331),(1666,129207784169611),(1667,16107184249),(1668,12766200861174904094746),(1669,1053925883809447993),(1670,16644964481),(1671,65891770407783708416532502),(1672,3948017612971300962333),(1673,68727060914268),(1674,72846193360510446021918877),(1675,616566986015657720641381187614),(1676,1121528813400072288),(1677,123709555286161),(1678,196820702470151),(1679,170432422813718),(1680,70728027219216661935603818),(1681,102266259726495),(1682,86447346399161059162128475),(1683,16711540905),(1684,5387097863744825712655),(1685,109412398870107955571154991),(1686,1080983763846643793),(1687,11745435801),(1688,124806315090073),(1689,13356005721448725102683),(1690,11585266932798737309746),(1691,601709588411321238805166506118),(1692,109416642166208501696389150),(1693,7158178969948368552070),(1694,837748699420680207),(1695,72846414752964527391187113),(1696,96768432914478),(1697,96768431890447),(1698,1974501),(1699,616567288468550136919527719089),(1700,396343158641991697),(1701,9187505471139035340972),(1702,1121528261027135617),(1703,1288047087694561297),(1704,10589007612394074669088),(1705,8892344074954157342896),(1706,1089957978893049871),(1707,183623810932767),(1708,10551803340134145040398),(1709,14508844018487257410486289),(1710,8928940284290255675506),(1711,1089972826193207410),(1712,66526963794000),(1713,8928940288138948984946),(1715,8929021363378004828274),(1716,37887237383853617200278203406392328328),(1718,37887480772766443021092091777892057224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38410c838f0c49 0x11ac1ec81710caa 0x1b8c05a8bd10066 0x165c4c484290846) (w 0x4c4096813f0356 0xb4c3cd87210ffa 0x29cc65f831b059a 0x1f8c191825702fe)) (q (w 0x4d406887d30f6a 0x11439f82650fea 0x1b8c6b68bd0816b 0x97418e87210356) (w 0x1f8c094812b0642 0x1cfc06887d30f6a 0x4d405a8d5f008a 0x196c5d780648253))) (q (q (w 0x20e45d080330c4a 0x1f140b8812f01c2 0x2b7449b83f907de 0x1c840d586e3077a) (w 0x94418e879b0582 0x1ed43f1831704ba 0x124c24b84550e7e 0x357c3fd859b0252)) (q (w 0x2d417b82fb05e2 0x1fd409a80d10fa6 0x16da032c04504ca 0x6ac37180bd00ee) (w 0xc743cd8721027e 0x166c190831704ba 0xbec6af81250ff6 0x1cfc13287f5026a)))) (q (q (q (w 0x2d603280f9008a 0x1e6c41c813f1675 0xd541518785197e 0x1c840d586e314e2) (w 0x11439f82650fea 0x2d4191806501f2 0x35a409c83b8808b 0x1e1423a84950716)) (q (w 0x83c2cb89890246 0x29cc3fe8b6b0526 0x2f2418c831b0f36 0xc8c13f8257008a) (w 0x1ed43f18065016a 0x1fd409a80d10fa6 0x2c59b404584ca 0x2d611c891880cb))) (q (q (w 0x110a068c9890931 0x36454841238d5a 0x2464006412982d2 0x24fa095c237122e) (w 0xf3430d41358aa6 0x95c12e80c282ff 0x83e1ad84f0837f 0x91e00680071689)) (q (w 0x1e62132c4550925 0xbd42c24321856a 0xe3e13e801c85eb 0xee60f882b50d2d) (w 0x25921ecc24b060d 0xd442c243dd856a 0x11d607a812e87cb 0x1b5a246c0470b41))))) (q (q (q (q (w 0x217c16783991a86 0x133624e84b90cf2 0x141600780130029 0x101a2ecc3cd087d) (w 0xdfc08b45e9879a 0xa4050467589e2 0x1a5e24f84b88cf3 0x26e2356c9cf080d)) (q (w 0x2b241914787948a 0x2d423d4c2390536 0x354c5fb481d943e 0x250c4d1481f8782) (w 0x2c2c4168cc890a3 0x22d622c848690a7 0x3d2059c0b31875 0xd3c23a48f387f2))) (q (q (w 0x2440cc434f8676 0x13fc2cb886288eb 0x24fe1d4882e90c7 0x12224a1c0df0585) (w 0x258c1a24947876a 0x11024a7c96d19f6 0xd8442849658272 0xd3e1a9834e90a3)) (q (w 0xfbc22280dd07b5 0xfbe14d801c87b7 0xe5a222c2e30c89 0x22943a049b786b6) (w 0x270e2928494914b 0x9bc1388c5b1479 0x102c2078628948b 0xb3e4d282ce9567)))) (q (q (q (w 0xe961d283a10c51 0x2ad62cc84671041 0x2b2613e891903f1 0x62a59bc3d71521) (w 0x2cee51484950716 0x24da5a2c0f9167d 0x205c2004b4b8776 0x195c43f8404969b)) (q (w 0x24dc3e184410caf 0x102422a87df0f62 0x2ebe2138d0c96a7 0x3e409c839316a6) (w 0x6940d18495092e 0x2dda5a9c077073a 0xc8c4a689170412 0x1e0c14c827904f6))) (q (q (w 0x1f7c04080910dc2 0x2d4e5a9873d00ee 0x1f7c3d88bf31a19 0x1ec45d7893697c3) (w 0x222c3c14baf8fbe 0x1024569829304fe 0x30fc2c189608f07 0x125c21586ff0f06)) (q (w 0xf342b387f48b07 0x102422a8657087e 0x3fc5d787c30286 0xc543cc842b0dfe) (w 0x1c7c24b84950b06 0x2d4c1ce8d0d17c2 0x11433e45838fa2 0x1f0c0a587988caf)))))) (q (q (q (q (q (w 0x222e4e9828c8f07 0x159c2a286490899 0x2d4e12f85128a8b 0x240a5d7c5670061) (w 0x1a446284be19052 0x2ff430b88291836 0x263c15a877b17ce 0x1f3c0ed825f04a2)) (q (w 0x1dc444469184ae 0x1a4418b879097db 0x30ee4148c368d23 0x9444c7877b1346) (w 0x203c5d7825703b6 0x1dee34887d30ace 0x1f425d7c251131d 0x1f4c2b3877b15ea))) (q (q (w 0x1a4612b81db0d22 0x334a3bdc2b50611 0x165c41c4c5b90ce 0x101c1f083d298bb) (w 0x12f43fd4c85880a 0x33462cb85950fea 0x304061805300e9 0x5a43b68a908183)) (q (w 0xa945394cd38016 0x3ec6144cd58542 0x350e06285a899f7 0x4b409883571271) (w 0x3596048839a9273 0x6dc58f8a7f0e09 0x2f6a6b4c7d70e4a 0xa441b64bdb900e)))) (q (q (q (w 0x14fe29f84028523 0x1cf2519ca330b25 0x162c3a14a85950a 0x1b1a2c5c73b0e7a) (w 0x2a842014d6b8826 0x2a86439887f12e2 0x24c641689311809 0x1f4202bc38500ad)) (q (w 0x2bbc39a4385964e 0x1de453087d0964f 0xc03680428ef3 0x1b614d8b328087) (w 0x210a2bcc59d0af1 0xa64191483b9076 0x301607f84049087 0x316c4c84d6f8826))) (q (q (w 0x35c6465892e98b7 0x2d246b9c5950ee1 0x334666887fc9aeb 0x35ce18a8d731979) (w 0x121a26bc4d7153d 0xa742974d778822 0x35e620887f0853b 0x1b92653c4b3194d)) (q (w 0x244c3334d7b8102 0xac26beca7f139a 0x58c67742b1867e 0x134e19e84d299df) (w 0x192533c59914cd 0x167c4a34065801e 0x22d62cc88b4928f 0x4d2688c4611a21))))) (q (q (q (q (w 0x167c1bd41358b2a 0x4a6005812886f7 0x2cda6bfc9291631 0x2ccc5ed4b378016) (w 0x10e0ed804297b7 0xe1a49dccf91275 0x85469f43878672 0x91e0f382469a7f)) (q (w 0xf424ddc5991375 0x2c44543d1864e 0x2bf62cf8afc9117 0xba630cd0718c1) (w 0x3534686402f836a 0x322e2cd8c8a9a0f 0x294a1c3c341070d 0x167c5e04a5382d6))) (q (q (w 0x4ae04e812a8b3f 0x1a5e0c56b18c1 0x153a630c2f705e2 0x44454945458a8a) (w 0x1284197854e9527 0x15e620885789a9b 0x2e1a6c0c1430e2d 0x9544624d838d22)) (q (w 0x36160b3884c918b 0x361e3e385950f91 0x362637385950dc9 0x362e63580811505) (w 0x36363a088b70e79 0x288e12e825f1445 0x1e7a4d0c2a11341 0x1f0a6c7c79d0b2a)))) (q (q (q (w 0xc7a6c8c6d71996 0x20c37048cd919a 0x1c942cb871e9b27 0x20c4468cca9b2b) (w 0x3282446c5970dce 0x32864128c77156a 0xe626cbc9a51995 0x2c944b84d99934a)) (q (w 0x116437b4b25904a 0x122c244841318ee 0x319465d86f898ef 0x366e28a81169977) (w 0x34226cec0fb0ded 0x263a6cfc743153a 0x2c0504da18462 0x2c9c4104da3800a))) (q (q (w 0x2bee57d87c8964f 0x369637c80fb1351 0x1eec3e78cab10a1 0x3ec4634da79836) (w 0xb1c0644da98362 0x36b65c886549b57 0x36be3ea859f0fed 0x11d641c85b108e9)) (q (w 0x29821f9c3f30ac9 0xe5a2b2c39714d6 0x2c9c39a43b7876e 0x2c9e048873c94c3) (w 0x13ba148c2970521 0x303a14bc169057a 0x2d743fe44ef8636 0x7a40f8838e96bb))))))) (q (q (q (q (q (q (w 0xfc440386829b63 0x201e45684068d07 0x1e62456c3c70805 0xc943154db38752) (w 0x36de1ca8db586ea 0x68c088816503b1 0xe8c5d44db9834a 0x2c626ddc4870916)) (q (w 0xc646324dbd82ba 0x253c3994dbf8e6a 0x1cfc497845508c2 0x218c4dc88e71122) (w 0x1d0c39887390e76 0x18ca6e0c73d114a 0x85456b8dc11082 0x1c1c54182f90412))) (q (q (w 0xc6418b82991086 0x210617f8263062a 0x30746e0c4170d85 0x21064208dbe9b87) (w 0x24c65f983bd1261 0x21064208d2f16c9 0x22926dfcdc30dd5 0x186448e4dc3897a)) (q (w 0x1d0230ccb910d2a 0x1d0c39f845513f2 0x2c3450f8a829b8b 0xf34107843c9b8f) (w 0x24bc2c8873b09fa 0x16d43588c5d0cb6 0x1ccc22a873d0b2e 0x1ce43988743126e)))) (q (q (q (w 0x2d92107c5610e7e 0xf3430c872d16f6 0x1c1c49b873308aa 0x1cfc39c8731105a) (w 0x159c107c20f1b8a 0x36b452085908c33 0xd6c00e89970e5a 0x1b2c39d80770106)) (q (w 0xf041678399072a 0xe1c4de4997873a 0x1ac44d1885b132e 0x14cc6e186190b6a) (w 0x24dc3998743041e 0x115439c8731105a 0x22dc2b38740870f 0x268c41481f10c33))) (q (q (w 0xe1c3a1873d0b2e 0x350c56c4997841e 0xe6c36583a506c6 0x1dc1ef8d970732) (w 0x1ce444d8623068a 0x1cdc393872f0e62 0x11040288950874b 0x36b469a859107b2)) (q (w 0x7cc1d2872d1722 0x7430c81e903da 0x115439b872f132e 0x217c41689370e66) (w 0x16d43588c5d0cb6 0x268c41485930b66 0x1cc43a1873d0b2e 0xe9610783870e72))))) (q (q (q (q (w 0x11541d2892f0e75 0x1cf42cb85b50d62 0x30f21c3c3870e86 0xf7e63583a58356) (w 0x1866041828915e1 0xd461a8852709b1 0xd842eb4527892e 0x2e4438745d786b6)) (q (w 0x2de43c7889b8282 0x1b7c0d5871c932f 0xa8c01e80c0937b 0x29061a981368183) (w 0x195256cc10b1351 0x23440b4b658446 0x146c67f4b79810e 0xe2627e839d0712))) (q (q (w 0x33fe39e864d0e81 0x34d63e18bff0fd9 0x350e3a084170dd5 0x1a526e1c1f3097d) (w 0x228e1e6877d1146 0x13ea6e2c2ed0dd1 0x372611c832f0656 0x68c6e5c0770735)) (q (w 0x1ddc09c885f06c2 0x246c36588390cb6 0x373623088390cb6 0xc5c5bd831518d5) (w 0x37346c485970dc2 0xe74478852e9b9b 0x216c13c80771556 0x7437086590536)))) (q (q (q (w 0x86411188690eee 0x37343688d110286 0x2242fa465988c2 0x4145ce48698442) (w 0x80c0fe84ba973b 0x27162cc89c49a23 0x20926e6c49d0f2d 0x88c3424dcf8822)) (q (w 0x21cc27088789ba3 0x13864d2839b0bea 0x1d3a116c5eb0459 0xd841cd45eb908e) (w 0x26964d1885b10f3 0x2f7e3098bdf0ca9 0x4ba10bc21706b1 0x11646b0435981d2))) (q (q (w 0xeac0dd88249ba7 0x55c5cd85a29bab 0x1ef429d87e09737 0x1cea29dc4ad094e) (w 0x1cf26ebc73317fe 0x100a6ecc6e100fe 0x16643f94ddb939e 0x377e2a983fc9bbb)) (q (w 0x2ea42c685071759 0x16d43588ddf0836 0x166c38887090e32 0x25bc3914ddf8aa6) (w 0x1c5c3918ddf0822 0x37864fc87229bbf 0x282c38a4ddf9bbe 0x13fc3bf871d08ba)))))) (q (q (q (q (q (w 0xb9c2c687110e12 0x10244c4896f0aea 0x14cc389871b0926 0x16d435886a508aa) (w 0x37846ef85530b36 0x9946f0459b8e46 0x166c6e2896f0812 0x22da132cddf0e46)) (q (w 0x2fd42fa459b83da 0x3744141828703a6 0xf341ee47118446 0x1d0c482873c87bb) (w 0xeb40418aaa9b8b 0x377e04186de9557 0x196636b86590d91 0x42021c0930085))) (q (q (w 0x13e26f0c31b063a 0xc7453c44f989fa 0x9ec67e81f89bc7 0x33f600282990136) (w 0x2d1a6f2c2170b09 0x23c2487c90f062a 0xc5c5434de784a2 0xc5c10a81ca9bd3)) (q (w 0x37ae5998323129a 0x206c3ea4de99bd2 0x2314478481b8df2 0x65c03c8bbe918b) (w 0xc5c6af41978336 0x37b610a8c44977f 0x30ca6f7c00b140d 0x308451945d58baa)))) (q (q (q (w 0xa8c14f8c829467 0x16bc13f851f16b2 0x72619c4ff1346 0x247c1048c8384ee) (w 0xc6418e879b14e6 0x864619894d0646 0x268c34084ff10a2 0x247e66887fd0fea)) (q (w 0xc7453982f91681 0x241413f894d0646 0x11b424a839d105e 0x1ff43fa891f0f8a) (w 0x12462488776923f 0x356a5a0c5611999 0x16542c94c3381f6 0x356e41a87fb0ffa))) (q (q (w 0xc5c6af89b3197d 0x1b8c03f86569be3 0x195e3c28df11ab6 0x68c6b1805b1bdd) (w 0x2efc4774d5b8342 0x358c0d2802102aa 0x22546ad81630c4a 0xda32bc6570e7e)) (q (w 0x23be18b8cbf1abe 0x58c2cb8bed0345 0x1ff45bd86250fea 0x225413f8cbf11de) (w 0x195c18c878513ce 0x9fc0f888c291df 0xc6439081ab13ce 0x1b8c477873f00fe))))) (q (q (q (q (w 0x195e3c286571be2 0x230e23e8b030b3d 0x125c477c39d0731 0x2efc2048404977f) (w 0x21cc41c887f10be 0x195c3fa88c30fa6 0xd5432b870101fe 0x1ff21aac0450fea)) (q (w 0x27d439048c388ce 0x30bc0228a151186 0x2f8c15c48c380ee 0xb942ae858e8573) (w 0x17ec15c883d0d7a 0x12c2d085a70d3a 0x10fc22083c9079e 0x20e44dc865b1122))) (q (q (w 0x1ff466887b30ece 0x3e43e2801716ba 0x4e40b381630c4a 0x68c4af81a513ea) (w 0x1c0417f88c30fa6 0xd5403b87f50cae 0xae63c283551aaa 0x1fea1aac0fb14bd)) (q (w 0x3fc65f8b7b1b82 0xae615c86570e02 0x10fe6178cd10fa5 0x10ac5b542b98572) (w 0x164c2fc8dd08abb 0x7bc03d82708bf7 0x2f9c5b2814f12a2 0x1ecc2fd82850502)))) (q (q (q (w 0x164c2fc82230fc2 0xf0469f8bf68503 0x1c8418e891f14e6 0x25341918b650286) (w 0x17ee14086e309ba 0x4e40a581a30e7d 0x2241ec8a4a8caf 0xc241598851141a)) (q (w 0x7ac03b82c50cae 0x291c1368a7303de 0x17ec13f82a3053e 0x88c3e282810dc6) (w 0x164c2d985f90f36 0x20ea140c9a30d02 0x1f1439f807f008a 0x332c3fa43098dc6))) (q (q (w 0x1f8c07f870110a6 0xb7a2fdc6e30f6a 0x20ee19182e317be 0x164c303818304fe) (w 0x230e10c8a1c8307 0x1f843d985fb0305 0x1e6c610883910be 0xe5c27e85d68bf7)) (q (w 0x1fd41448b590a3e 0x1ed43f18a5510a6 0x9c051805b0dc6 0x4e432b81a100ee) (w 0x268c42f85af0bf6 0x10fc18487c51072 0x175e3c282b90f36 0x3e40d089751945)))))))) (q (q (q (q (q (q (q (w 0x1c840a18c210306 0x1f843d983090bae 0xae421f87c50f36 0xb1447243098f0a) (w 0x88410d81ef03d6 0xa7c136826f14e6 0x1ecc3b3827f0546 0x4342d0426f8fc2)) (q (w 0x5ec1ae806b0b72 0x88410d8b5d0eb6 0x1640ba80c50caa 0x1d9c07c81a1034a) (w 0x20e42e380a70f66 0x1f143cd87210286 0x181c41d406b808a 0x128c27c417b8b26))) (q (q (w 0xbac10187fb0a3a 0x2f7c10d895105be 0x164c30386550c26 0x5ec13f89a30b5e) (w 0xa9c3fa87b30fc2 0x5d402f806102f6 0x23c04481a312be 0x1ecc035818300ee)) (q (w 0x50c14087ef0fc2 0x17e3e2879b0e42 0x1cfc030c0451805 0x16c43e2879b00be) (w 0x3bc39f405f9072 0x5ea030c0f900c2 0xc743f087b31ace 0x18641c85b100c2)))) (q (q (q (w 0x2cc10981890929 0x33c4a6832305fa 0x6841378bb11262 0x1cfc03b8d5d178e) (w 0x4e40a6814b0cae 0x164c2fc805f00c2 0x1f143cd87b50fc6 0x10fc15c87850612)) (q (w 0x8441628a7280bf 0x15441bc85850d1e 0xbec12b8be50b22 0x104420587fb13ce) (w 0x2244204840f1606 0x1ecc4dc86891042 0xc8a030c7d308b2 0x1843fe406b99aa))) (q (q (w 0x1f1421f805f008a 0x14c2378ab080bf 0x2e6c6ae80a300ba 0x119c39085a302ae) (w 0x115402f8a7f0ffa 0x11f441088251606 0x27f2029cc2f008a 0x1861538323042a)) (q (w 0x288c0198a7f0c49 0x25340308a73037e 0x31a43fa8913054e 0x17c029839d0752) (w 0x2446178da880a7 0x33e1d48d5680c3 0xc7418d8d5f00d5 0x356439080cf0fea))))) (q (q (q (q (w 0x11441c85b110be 0x1cfc04880610e02 0xae43cd8c2f00a6 0x24dc66440538f0a) (w 0x2be466040619616 0x18424a8bd10926 0xe5a035c7e30f6a 0x216c3f78a3309d6)) (q (w 0x2e542f789490512 0x125c3718c2116b2 0x262460587fd19a2 0x1fd4035846b126e) (w 0x1e6c3f187b500c2 0x4840ab8d7e80d7 0x156c2ac85d504fe 0x124c1ce840912e6))) (q (q (w 0x1ff43d98767092a 0x11466883550e7e 0x1ac38087fb0fc6 0xae402f80530fa6) (w 0xb7a067c7f50f0a 0x7ac46e82050236 0x156c2ac81ff0efe 0x4842c8827f0b1e)) (q (w 0x115449b846d068e 0x1ecc3b387f5019e 0x22442c986070ffa 0x1f8c3da8cd11372) (w 0x1ac38087fb05da 0xae402f80530fa6 0x8fc51940cf8f0a 0x9fc15380ff0d7a)))) (q (q (q (w 0x1f843d9846d0242 0x1e6c66885930c0e 0x3be38087fb05da 0x33c07782c90925) (w 0x1f4c035870119a2 0x1e1415c805f00a6 0x11ac5f7893680d7 0xa2444440cf93d6)) (q (w 0x24f468d86e31842 0x1fd4668846b126e 0x3be3f187b5019e 0x1b8c50585ef0fdd) (w 0x3bc2498c07127a 0x1ff403580cf0fea 0x1f4c3cd87b50fc6 0x1e1415c805f00a6))) (q (q (w 0x17e6a9849480a7 0x51c4d480c70885 0x1012035c8390cb6 0x15cc26840ef8822) (w 0x37a208dc203069a 0x9c31141478536 0xbb416f417b8056 0x9ec0f486a68313)) (q (w 0x7ae1ce89f0837f 0x3012101c3a91569 0x76c5d74205882e 0x886029894d063e) (w 0x8fe0ed820b13b9 0x2942137c3cf1435 0xa060298a710536 0x16aa15cc47d1605)))))) (q (q (q (q (q (w 0x1e6c11582ad098e 0x1d9c28f85071682 0x1a2c02982630fc2 0x145c4dc88650b6a) (w 0x1fea115c7fd09ba 0x209415c841113ce 0x1fba15cc045185e 0x177c3fe822b1266)) (q (w 0xdec1a686af0c52 0x1ecc14d87f50a42 0x16d434580530fc2 0x30bc412882107ce) (w 0x11615c827f008a 0x14b44a6825f14e5 0xe7414083a90fea 0x854322422b808a))) (q (q (w 0xea43fa852f0456 0x114140839d18d2 0x8ae21f81bc808b 0x3212140cbdb1a29) (w 0x20bc3fe42b98c86 0x14c13f829b0fea 0x3112164c39d0fde 0xc2646e8bc10982)) (q (w 0x1fec4f381bd0e01 0xc8c17184090612 0x37ac11041bd887e 0x2d4c49787f50a56) (w 0x6f42498455105a 0x1ff421f85b50d62 0x1f4c02987b50fc6 0x6f616487ef008a)))) (q (q (q (w 0x1143e987b5033d 0x67e0de80530536 0x9540cf8513091d 0xa6c297852d11e2) (w 0x6f402287d300a6 0x11424b87d2833f 0x1ff421f89788443 0x67c3fa87ef08aa)) (q (w 0x6f402287d3092a 0x135c46288de833f 0x255c14d88b309a6 0x322a0dec33b0672) (w 0x1f4c17682c997f2 0x6f43fa87fb008a 0xce4662870100a6 0x1ed402287d3033e))) (q (q (w 0x24f411043098fc6 0x1f4c0cf83390612 0x8863f187b5008a 0x1b3c184c455125d) (w 0xb3c1ca87c506b6 0x6f43fa8221073a 0x14c3da87e30ffa 0xcec3f780450fa6)) (q (w 0x217c2da86b1033e 0xa6c464419f9072 0x1f4c668819e837b 0x4e430d419f808a) (w 0x1f41ca81a311da 0x20e46cb885f00ee 0xd1c3f087670f8a 0x111c5098d9680fb))))) (q (q (q (q (w 0xe742b0807d133e 0xef437183bb0fea 0x1f4c4b18455087e 0x2046cb407d808a) (w 0xeec3fa807d0e7e 0x1143e983bd0dc6 0x217203ec19f087e 0x14c02287d3037a)) (q (w 0x8861768c8a837b 0x331424b87010812 0x6f43fa8bf10ff6 0x1ed43f1833900fa) (w 0x15a203ec0450fa6 0x8ac38041bd8ad6 0xb542c284090856 0xa3c26c8a7305e6))) (q (q (w 0x1f4029829b0526 0x1143e981bd0ff6 0x263c1188d4a808b 0x2b4c02987e30646) (w 0x6f43fd819f008a 0x14e0d78d4e808b 0x218a03ec0830d8d 0xa6c622419f8aa6)) (q (w 0x8ae24e8d32837b 0x2924118cb7f0605 0xad430385b30673 0xd564768406869b) (w 0xdee0a981510399 0x103c24188ed0729 0x273c42f86c3080e 0xe7c242443f9072)))) (q (q (q (w 0x159c022445788ae 0xab4159871088df 0x123e2c98be70bf2 0x1cd2268c5990e09) (w 0x1be2269c741171a 0x6cc3ea44d189a2 0x186226bc7410dca 0x13ae36c87d10ef2)) (q (w 0x7c43e884c31035 0x1bfa27cc8ab0faa 0x1674245451d81fe 0x14cc6a383228a57) (w 0x1f3c21582fb097a 0x1f3c21584931bba 0x3fc44e45739bba 0x27ac604871d0286))) (q (q (w 0x15cc3e086fd03e2 0x1eb425e82b5019e 0x1fb46ee87cf0fb6 0x23f42ca8c888ae7) (w 0x167613187970ae6 0x2dec18b831516e9 0x16743f985950fe2 0x165c3f9459d8fda)) (q (w 0x1664644459d8b3a 0x16e62ce82230f22 0x68c52a80270145 0x35408a40a38342) (w 0x171e05189751946 0x17563dc85950f6d 0x175e0f281df1ae9 0xc5c6ba82a511ad))))))) (q (q (q (q (q (q (w 0x2f8430145fb9a1a 0x7c424e82df0c4b 0xc5c32bcb7301fe 0x1b82347c42b097a) (w 0x3fc38246a18d42 0x1a82371c597111a 0x309a350c6e30b06 0x17ec17c868f062e)) (q (w 0x1a3e18a859d05c6 0x11f461382a30d41 0x1b8e215827f0812 0x19145b98d4918d5) (w 0x102421586e316f6 0xc8c13f8961062a 0xa946ba46e38d1e 0xc8c4b086e31a1a))) (q (q (w 0xc8a347c3150d1e 0x35ca371c2a511ae 0xbec32b4701862e 0x161232bc2e305e6) (w 0x149e191842d0a4e 0x20c293892b15e1 0x191413f831518d6 0x14cc18b86570646)) (q (w 0x16743718701097a 0x1612371c68f062e 0xc8c293842d0422 0x1c0668683171a0e) (w 0x1c4637385970dc1 0x34342b387010925 0x19ea347c68f0dc6 0x1ec0168dc3003e)))) (q (q (q (w 0xadc322821d0da2 0xb8417182e505d2 0x1e4c07f862505be 0xb60f882230f16) (w 0x1ee041839d15e1 0x9fc29386d10932 0x279c17d842b0c8a 0x14cc5bd802d0de6)) (q (w 0x37341118d8f097a 0x363c2cb8799097a 0x1674111868f1912 0x2e1c2cc8770805b) (w 0x2dec24cc315043b 0x16e460d8031062e 0x165c3d8402d805a 0x165c3f4459d8f72))) (q (q (w 0x165c39e45b98fba 0x165438146258e86 0x166436c468f8e0a 0xc5c24c46e38dce) (w 0x1a144068c508933 0x17cc49a8b7c8e03 0x1c12390c1f10d0a 0x1d940d1473f8b2e)) (q (w 0xbdc61a47658342 0x1e442cc879e8ecf 0xc41528b148f0b 0x1a143598a488f17) (w 0x185c30a88750b5a 0x18560f882b50606 0x1e14018802d08de 0x35d230bc78b0932))))) (q (q (q (q (w 0x287c4f3894d15ea 0xbf446988d68d67 0x1e2c30a84bc8f17 0x1e2e1688617005a) (w 0x14b4260839d0999 0x363c25e8797188a 0x33c53c825104be 0x363c3c6879505f2)) (q (w 0x1acc30b82d10f16 0x3fc16f44cd8646 0x7c45c085f30b5a 0xbec17c8c6b16e6) (w 0xc8c1718315062e 0x35ca359c02d099a 0xc5c19186b311ae 0x287c3c544cd899a))) (q (q (w 0x253418e884f0ee2 0x17ec18f46b38646 0x26846ba45fb83b6 0x288c3b8479b8bf6) (w 0x1acc3cd89e716f6 0x13341e0894d0646 0x195c19146b38c2e 0x185c6ba8b75097a)) (q (w 0x195c12f8bc48caf 0x133630b84cd129a 0x25341918b7b0bf5 0x1e2c3ce45fb899a) (w 0x16541918b7b143e 0x17ec18c84cd0d66 0x15cc18a8796899b 0x2834631457396ea)))) (q (q (q (w 0x27aa2fdc581062a 0x16143c684270d06 0x79425e82d50c2a 0x161c1dc461585e6) (w 0x17ec30a877114f2 0x127438084e50982 0x9ac2f8867f097a 0xa9428b81f10ae6)) (q (w 0x133430b827f0542 0x16543f843b9805a 0x23bc24a45738fe6 0x24dc28989d48b0f) (w 0x21e46c385871696 0x1a142fb885f0106 0x1754016861704fe 0xa9c6c482a10bae))) (q (q (w 0xee61dc8573099a 0x33d21dbc3b709cd 0x112266c7331722 0x165c3f644e79a02) (w 0x26cc61345138fe6 0x15ce18b83151a0e 0x2bec2c3c5970f85 0x11ba2cac51306c2)) (q (w 0x3fc39f45398a72 0x1fc31245f18a3a 0x219c4b545fb8e22 0x29943cc86ff11a2) (w 0x19b43cf4615831a 0x365430a85970e0a 0x279c613831d062e 0x3434016894d15a6)))))) (q (q (q (q (q (w 0x335a30ac3b90a26 0x9fc1dc8513027e 0x42c41f46178c2a 0x15cc38885fb0356) (w 0xb430b879f0bf7 0x185413f818d0772 0x185c2fd87988caf 0xee401686570b2e)) (q (w 0x17ee30a827f031a 0x278230bc1af1865 0x195e21582fb16d6 0x98c05386170dfe) (w 0xee460d8d0d005a 0x1c42341c61504fe 0x34343ef86831262 0x17ec6ca8c1b0b3a))) (q (q (w 0xc6c61346838772 0x3434638829f0d67 0x185c32b87048e03 0x1a0c2cb87010e22) (w 0x185413f85fb1b2a 0x306c686802d04c6 0x159c2b145fb8772 0x844249858508e6)) (q (w 0x55c2ca44738646 0x1574051808310c2 0x77c13f8bf3073a 0xb413189e10646) (w 0x18940538c1b0b3a 0x158e1dc8d0d0bf6 0xee42b1831d1a0d 0x34345688c1a8ac7)))) (q (q (q (w 0xb6c02246158772 0xee42898d0d0ace 0xee417180a7147a 0x109c49b85c685b7) (w 0x306c2ce8d0d04c6 0x1ec24b45c78772 0x189418b82db0b8e 0x158c0538c1b0bf6)) (q (w 0x341c0f18d0d05f6 0x1a8203dc6150772 0xc8c13f855d18b2 0x29c131807b13c2) (w 0xee460d8d0d0812 0x171e4ad8cce85b7 0x29c1dc8c1b05b6 0x2b340b380a28c2b))) (q (q (w 0x17ec312855d0c2a 0x158c18f8d0d1836 0x1ec4f081dd12c2 0x1ee05382630772) (w 0x306c03d82db0925 0x78c613407b8772 0x1120eec1e503be 0x343401685670e42)) (q (w 0xc8c13f83b90a26 0x68a16dc3b91a0e 0x1f0a2b1c95f02ea 0x14643fc8799104e) (w 0x158c03b8861076e 0xe741de89370b2a 0xbec12e8043125a 0xb6c4b0829f062e))))) (q (q (q (q (w 0x36546038513005a 0x1ec38881dd1262 0x34342fd86250b3a 0x1c4463883b91836) (w 0xb61dc8d0d00f6 0x10e3cc85970f3d 0xcbc016826305b1 0x79a03dc32b001e)) (q (w 0x16745bd8317062a 0x161c3e4407b80f6 0x86c2d3839084bb 0x28fc0f7814f029a) (w 0x23a417083050606 0x72419486070b66 0x1df4589864f0c8e 0xaa20a6c2b507ba))) (q (q (w 0x3654380831b08e6 0x53e19189610286 0x98c0a781f11139 0x5360a68409056a) (w 0x24740a1831d1b29 0x341c16e85ff10ca 0x17c415a814d05c6 0x53e1d68582829b)) (q (w 0x53612e814d08dd 0x7be2608807186d 0xb8c2c2842d0925 0x101c327860705be) (w 0x1a820f7c1f103de 0xb8c191827f0ae6 0x1df4327860705be 0x11f40f881ef0812)))) (q (q (q (w 0x97402283cd0be2 0x5360a680430ace 0x10140418cad0c95 0x301c204839d0e22) (w 0x38a0f7c493092a 0x4e431385c9002e 0x5940b0863b050a 0x2bc43b187af0146)) (q (w 0x20c30c88a70732 0x2fc4388839d036a 0x11ac6ca84271a36 0x7bc22a846d126e) (w 0x5340ee85b90be2 0x2872071c07b04c6 0xbcc2888ca7001a 0x2dec4ad8527022e))) (q (q (w 0x12f429985610b02 0x45c2bf89e4822f 0x1604598811793d6 0x38e03d802d01c6) (w 0x1ec01686fb022d 0x1ee071880b01c6 0x38e2fc860717d1 0x101c1e38c2b0a9d)) (q (w 0xb546c782b5008a 0x1ec17082ab062a 0x3fc49a887f0b5a 0x293403d868f0be6) (w 0x253413f82a71b12 0x2f1208bc07b1a1a 0xa9c40f414d854e 0x45e0f8811683df))))))))) (q (q (q (q (q (q (q (q (w 0x45c17e89611ae9 0x18ec1cc411780f6 0xe7434780ff01c6 0x207c6c4805f0106) (w 0x17546868117054a 0x175a03dc1f100f6 0x25346ba40e383c6 0x26246628b6b0a4a)) (q (w 0xa9450f411781c6 0x4dc0118b06850b 0xfe46ba82f10262 0x33244c48345029a) (w 0x2c2c14280e3022e 0x2c2c26d82b11896 0x3434142802d0baa 0x22bc098411780f6))) (q (q (w 0xd4c02080050046 0x124c24b88b10176 0xbec21589e716d6 0x180a03dc07b022e) (w 0x1ee205dc2e11876 0x27b208bc7a50b32 0x2dec10e414d8542 0x872154c07b05aa)) (q (w 0xaa216dc2f905e6 0x536016857d029a 0x2ee3c282b50175 0x143c1b486750a51) (w 0x260424c80628553 0xb403d84a304c6 0x1ec16d868d00c7 0x9fc6a486e285bb)))) (q (q (q (w 0x134416e852f13fa 0xaa403184b3084a 0x161420485670946 0x53416d8117005a) (w 0x45e2bf806380f6 0x3fc169813109a1 0x7c405d414d81f2 0x53424c84c100f6)) (q (w 0x87408b8567008a 0x1ec16d806309aa 0x2ee1288a6880c7 0xb62518063005a) (w 0xc4016807b1835 0x204665402d80f6 0x89c1b284e880c7 0x45e693801c80f7))) (q (q (w 0x8241ce8a0104f5 0xc42ea832300be 0xb400e8d0d0536 0x34320a6c5d110b6) (w 0x876016801d10aa 0xdec14080ed0315 0x18cc04f8121039a 0x2b5c07185d5153e)) (q (w 0x6f4158807304f6 0x82458281db143e 0x87410a852f0782 0x3434016801d0536) (w 0x42c02940e38062 0xf046c480e3114a 0x53410e82150a5e 0xa6c0188a1f0d1e))))) (q (q (q (q (w 0xc6016801d1a1a 0x27fc018825f1ae9 0x343414d894d1aea 0xc6018802d003a) (w 0x29f458340e393ce 0x1894613842b05a6 0xa4c14782991836 0x7417d80e30536)) (q (w 0x124a071c031005a 0x3b601885670a4e 0xa643888c59029d 0x536016801d0536) (w 0x18ec193876f0b79 0x2a041cb812308c2 0x252427b4123836a 0xd6c60d8455092a))) (q (q (w 0x53c451846e829f 0x10d40a181230b2a 0xc407f84090b72 0xdfc06c844a8247) (w 0x24dc0b084950342 0x3140a6812304ba 0x1c4413f8077151a 0xc6c6ca82c50532)) (q (w 0x167449e83150086 0x341c076842703ba 0x306c149828f184e 0xc4016801d0536) (w 0x47c015827c8247 0x202c3128123034a 0x38c016801d0536 0x74569898e81c7)))) (q (q (q (w 0x38c091c031005a 0xa6c5bd898e81c7 0x536018802d003a 0x3654021813f0d0d) (w 0xa3c613831b062a 0xb400e81230526 0x53e071814d0216 0xa4c0a6828f0d65)) (q (w 0x876016801d0246 0x2f62113c5670061 0x10c03b8d59027e 0xa3c61383151b62) (w 0x1c4410e8d950356 0x1140a780e30532 0x740918293044e 0x3b2071c14d005a))) (q (q (w 0x94468383230526 0x306c071802d003a 0xc8c1288d4a81db 0xa6c59980e30062) (w 0x3b4091c02d003a 0x69452a856281db 0x3654021866d0c4a 0x38c10c831b062a)) (q (w 0x3b460d842b1016 0x944683414d8062 0x48e07181230646 0x18940a7c1650fd5) (w 0x3654505866d0c72 0x864021831b029a 0xa4c5bb8273044e 0x167449e828f01c6)))))) (q (q (q (q (q (w 0x306c215880b03ba 0x48c14d803101da 0x2ddc18a802d003a 0xa6c149828f03ba) (w 0xb400e80e30246 0x1862018c6c3005b 0x1edc34d4043875a 0x1f9c47083130e56)) (q (w 0x42c4428d4e81c7 0x1b9418c87230356 0x7a40fc82071182 0x1f9c095874101c6) (w 0xc18982ab11c2 0x1fc449087c681c7 0x35ec46340ed805a 0x32f43918adb0352))) (q (q (w 0x1c0c07d802d0632 0x287c65e41238e82 0x23843f3812314ea 0x2a2448c8b488247) (w 0x38c4238123013e 0x38e3db831311c2 0x2b92091c00513a6 0x8ac3fb89a50522)) (q (w 0xb44d186810fce 0x48c32e82bb0ffe 0x1f1a0a6c0e3008a 0x37c3f8814d1522) (w 0x2d20a6c1230cba 0xd6c12f8b491b96 0x217c0a68ac716aa 0xaec07185611072)))) (q (q (q (w 0x48e01681230cba 0x53649784511305 0xc4c0718a310245 0xc5c5b8832281c7) (w 0x38a091c2390532 0x2ae44e041dd8472 0x1edc3f380a11b46 0x87611c81dd00b2)) (q (w 0x2b0a113c09f19e1 0x26432e81690246 0x7741138059043a 0xe741d6898c80b3) (w 0x1fc43e380ed10a2 0x4a40d04123805a 0x1dc10c82730246 0x27c32e8059044e))) (q (q (w 0x38c04d86e5013a 0x287c3814123844e 0x1c8c65e88c70352 0xa6401683190216) (w 0x48c3a080771b46 0x26404a865c8253 0x6ac6de8722812b 0x1d043db87e709ae)) (q (w 0x42c4d540998dca 0x1b9404c81dd805a 0x48c3a08129012a 0x1c0c14d881c812b) (w 0x7741d681af0fee 0x1d043f3807701da 0x16604a80590246 0x349204cc72b0089))))) (q (q (q (q (w 0x16c43f3881d0632 0x2543e381231072 0xb402c86e50532 0x256016847480b3) (w 0x3b60c6831d1975 0x20e2091c29913cd 0xb44194129805a 0x87601689d083bb)) (q (w 0x7140e381c30c01 0x89e5a187ec838f 0xb41d58d511a9d 0xa06048873084bb) (w 0x112154c9bf1b71 0x211c02242b18a9e 0xb162a380448577 0xb0a16dc5490089))) (q (q (w 0xb424542c38a66 0xc16016848685bb 0x15da1b4c02d0ae9 0xf5402243b7805a) (w 0xf561eb80448773 0x147a1ebc54b0089 0xb428d43dd805a 0x11ce016859088a3)) (q (w 0x122223ac02d0b19 0xb42424487805a 0x1226016858e890b 0xb02245c5330ad1) (w 0xaf402242c18a66 0x12660168520857b 0x158225ec02d118d 0xb44b844d18a66)))) (q (q (q (w 0x13a6016883c89b7 0x272227bc02d0d79 0xb43624511805a 0x146601685b48a27) (w 0x21ca28dc02d0b25 0xb44dc451f805a 0x149601689a28a43 0x26a2293c02d0ec1)) (q (w 0xb43294547805a 0x152e29986ce8a93 0x27ca2a7c5331415 0x1bc40224561805a) (w 0x15a601688248acf 0x28c22b9c533140d 0x14cc21645758a66 0x15de016875a885b))) (q (q (w 0xd7a2bec02d1055 0xb452e435f805a 0x160601688208aff 0x184a2c1c53316b5) (w 0xb44d34587805a 0x2be01680ae8b1b 0x24922c7c02d17cd 0xb45eb4591805a)) (q (w 0x16565d980448b27 0x30b22cbc02d148d 0xb44444599805a 0x16d60168a5e8b3b) (w 0x19522dcc02d1861 0xb44c245bd805a 0x175601687448ba3 0x2f4a2ebc02d183d))))))) (q (q (q (q (q (q (w 0xb42ab45f1805a 0x15362a680448aaf 0x296220ec02d0839 0xb446e45fb8a66) (w 0x18060168c808bff 0x30a2309c53314a5 0xb42fa4615805a 0x185e016861a8beb)) (q (w 0x11230cc02d1a1d 0xb40bf461b9a6e 0x18962998a1082ff 0x11231ccd4d0089) (w 0xb43bd463b929e 0x193e0168cfa8c8f 0x2bb2329cb370089 0xb46004655805a))) (q (q (w 0x19b601688508caf 0xb3a33ac5331115 0xb46bb42cf805a 0x1a1e0168aa08d07) (w 0x31da2dbc02d0b6d 0xb4650468d805a 0x1a6e0168a848d1f 0x1e1a350c02d1649)) (q (w 0x151402246b3805a 0x1af60168d968a8b 0x3662361c02d146d 0xb456c46c5805a) (w 0x1b8e01688108d9f 0x25ca378c02d1b7d 0xb46dd4701805a 0x83e299820e8e23)))) (q (q (q (w 0x3692390c02d14c1 0xa5c022472b805a 0x1cfe0168dac852f 0x21a21c4c02d0711) (w 0xb45b24745805a 0x1d860168aea8eb7 0x14ea270c02d09c1 0x17ac022453b8a66)) (q (w 0x60e0168182808b 0x3752299c5331285 0xb403545eb805a 0x1dee0168dce80d7) (w 0x10fa2b7c02d0add 0xb422b443f805a 0xb6016848e88af 0xb84247c5ad0a3d))) (q (q (w 0x1d8646587608f0b 0x27040e8829b1999 0x372411c815f02c6 0x4ac26880448f0f) (w 0x1e1c4708dc9095e 0x3364094412b8472 0x2bc183478788c2 0x2b22057c14308c2)) (q (w 0x8ee001809d0476 0x2ee23c5c2b509d1 0x1f1a3cdc525093a 0x1e5a3d9c7bb0822) (w 0x84411f47b58afa 0x1e642cf8790847f 0x1e4455184da8f8b 0x1c740d6873a8fa7))))) (q (q (q (q (w 0x104178812c8fc3 0x1fbe046819c8fc7 0x26ea3fac14302fd 0x13f423a47fb836e) (w 0x201e23389f88ffb 0x152a405c5190cbd 0x3ca1f6c44907da 0x28a21c5c3450716)) (q (w 0xcfc1fa8a550166 0x12540d181a10716 0x2ce0ab846d12c6 0x1df41c5c87f0a3d) (w 0x203632f84848a97 0x24dc23483bd0181 0x1045d08a8a9023 0xbec24b88b106a6))) (q (q (w 0x24e2020c55d0856 0x2f3a19fc33f07f2 0x342078c0f1030a 0xec41680710172) (w 0x61641a851a81a3 0x1c44c480f1025d 0x3c60ab8b1880e3 0x1602097c1850331)) (q (w 0x20a4292481b8b12 0x2086041859c903f 0x1672412c13f0be1 0x26543e9482780fe) (w 0x36043dd47d38f3a 0x4c44cc8c389057 0x1424239482f87f2 0x1ce40d6871a8a13)))) (q (q (q (w 0xbdc00647398f9a 0x6cc00a483385e2 0x34bc54148398eae 0x20f62088c8a9077) (w 0x1cd241fcca90f21 0x4e42c3484798ca 0x213e0d08587856a 0x30f2428c4d11439)) (q (w 0x1b4242acc6b0372 0x68a42ec70f0372 0x15d414685731282 0xfac1af428d82c6) (w 0xd2c25c435f8796 0x21861d585688697 0x80a160c2cd0581 0x1e7c387879910ba))) (q (q (w 0x1f1c176896e859b 0x217607f854b0f92 0x154c4b782d70d65 0x1c1438183cd0a96) (w 0xad419c42d78dee 0x152e1ce868c8673 0x1b62433c1630ae9 0x30443ea48699ad6)) (q (w 0x5840b2874a90e7 0x21be16a886e90f3 0xc2442c4610bb1 0x222637d87cd0826) (w 0x1f6c689806d0fbd 0xb7c0f8801d16aa 0x1e2c3ca851b0c0e 0x7943b884b3095e)))))) (q (q (q (q (q (w 0xb8c22a81e303be 0xbec37d80ff08de 0x1b625a84b10b0a 0x3fc03684931111) (w 0x12c42c282fb0df6 0x3fc018406d896a 0x102421586fb0f17 0x27e43f3488980da)) (q (w 0x78c0ef87711112 0x72445c45503ca 0xa6c1ce86dd1472 0x24ec599888d8782) (w 0x227644484b3067a 0x141c5d686710d2d 0x1f7c64584ff0efe 0x1e9c3ac84a5113a))) (q (q (w 0x149442d851f126a 0x12242ac855b08e6 0x1f9c290889108aa 0x166c0ff44a59112) (w 0x125a34bc7a70eb2 0x1a5c3ef8b33111a 0x12242528409082a 0x24d4448885b08e6)) (q (w 0x1f9c28f85210a4a 0x78c22a87711112 0x129644581e503be 0x103420a82e715bd) (w 0x1e9c3ac83fd16be 0x166c29088911026 0x277a1fec51f126a 0x130c42b8495073a)))) (q (q (q (w 0x129428c88890fce 0xe6404183ee894b 0x12cc2588529073a 0x149442d86dd1666) (w 0x12cc25885290782 0x1e6a252c4a50fbe 0x1024036459b89fe 0x1a5e25287cd0ad2)) (q (w 0x1dfe2528c750f99 0x1a5c42bc39d19f2 0x12943bd87cc8d2f 0x1a5e42b86970fce) (w 0x1b741da851913bd 0x1d7236ec4a50f9a 0xcf45d88b9b177a 0x215e3d583430682))) (q (q (w 0x28d409882e30bfd 0x5cc1ea80e90562 0x5ce3d584b5095e 0x147c158887f1829) (w 0x12d425781e5057e 0x222600582bf8632 0x22240b98005057d 0x77c0f288571506)) (q (w 0x35143ef86dd03c6 0xbac4ed847282e7 0xecc448855b0ab2 0x374c29083fd0bfe) (w 0x1f343d3875908b2 0x130c2528cdf0ee2 0x77c0f18d450fbe 0x20f215fc7e703ca))))) (q (q (q (q (w 0x1f340b986fb05da 0x122c2528cdf085e 0x78c6a287df0986 0x1efc3f381e503be) (w 0x244c3ae4173857e 0x1ce442a8a7f139a 0xafc3df817318da 0x78c0ef833d03ca)) (q (w 0x1f343d583430682 0x12120b9c697094a 0x215423386450efe 0x1dc425287cd0e36) (w 0x79428c865f0d2e 0x161420481e303be 0x12d4258817305f6 0xa6c0a687de857f))) (q (q (w 0x150400e87bf078e 0x1f6c24e8dd117fe 0xc0c09c821909e6 0xc643ca82b50be2) (w 0x12bc4f3827f057e 0x16cc2fc87710966 0x19fc28f86990a36 0x5cc23785211122)) (q (w 0x5360f181df03ca 0x5cc0a6843100d9 0x1b62528343067a 0xce20a6c289104d) (w 0x11b443d417385c6 0x33144c9416d82da 0x1ab409441df80da 0x79664387fe83c7)))) (q (q (q (w 0x187a15fc1b30dad 0x6c437943399072 0x6c437b433d8e5a 0x175c33343418e66) (w 0x16dc5b388448687 0x146c2fc801d14b6 0xfc01c83c287fb 0x1b418e81ca8073)) (q (w 0x37b42878980807f 0x165a217c215054a 0x217416b443183e2 0xd16036834485af) (w 0x2132252c06d0c61 0x1b44ab44af80da 0x12ce036893c8963 0x4225ac06d1311))) (q (q (w 0x1b4006401180da 0x1e0368006801b 0x11c2287c06d141d 0x1b4212447180da) (w 0xdb6036836c884b 0x29d22acc06d14ed 0x1b456e455b80da 0x1a5e0368aae8c63)) (q (w 0x72a356c06d1579 0x1b45a341cb80da 0x1bee0368b508dbb 0x2fca38dc06d17a1) (w 0x1b45e4473980da 0x1d760368b768eb3 0x20b23bfc06d126d 0x1b46b6479580da)))))))) (q (q (q (q (q (q (q (w 0x91e03682468f4f 0x352a0b7c06d02dd 0x1b45e347ab80da 0x1f3603688528f7f) (w 0x1ea231dc06d0c75 0x1b462647a980da 0x1f7e0368b4a8fb7 0x36123f3c06d1631)) (q (w 0x1b4630482780da 0x20e60368dbc905b 0xa42422c06d1261 0x1b440e429180da) (w 0x21360368de0903b 0x243a030c06d00c1 0x1b4067485380da 0x215e0368c06819f))) (q (q (w 0x332242ec06d13d5 0x1b4663487b80da 0x139e03684e69113 0x3022445c06d17e1) (w 0x1b4662488d80da 0x2ce03680b2913b 0xcfa408c06d1021 0x1b4068433f80da)) (q (w 0x1c6036807081a3 0x20ca078c06d01e1 0x88c218406d80da 0x1f3c13f829b003a) (w 0xad42c748338f22 0x228e0f8801c8b1f 0x5dc111882b060d 0x62607f8188860f)))) (q (q (q (w 0x1be450f82a9170d 0x11bc34887d50312 0xaa63e787a5060e 0xaa2183c1390eb5) (w 0x228c47580770b1e 0x147c2d6801d0f9e 0xaa628d85b30bf2 0x25341918ded170d)) (q (w 0xaa61548717063a 0x25341918ae10395 0x312a415c31d0d23 0xaa44a68b871bce) (w 0x20cc3c882a915c2 0x272a154c8330646 0x15943ab8833922a 0x1dc04e809f0136))) (q (q (w 0x22963e7812910be 0x19413c89170485 0x1b645d287d680cb 0x1f44032827f0532) (w 0x1eea032c7cf0552 0x4e40aa81670ec2 0x1d8645287d08487 0x19612182a900ca)) (q (w 0x1592121c2a90ec1 0x4a43e8885f1066 0x26c3ab8243028e 0x1f3c03b809d013e) (w 0x15ba032c0650346 0x90e171832304fe 0xc7419182931985 0x1e4409f872a8adf))))) (q (q (q (q (w 0xc740768717062e 0xbcc17d82f9170e 0x11bc41287908e57 0xa3c38b8b87062a) (w 0x1cac191856f0526 0x2b8a2b7c0650e6a 0x1f543e8872b84fe 0x14643458cab129a)) (q (w 0x32ea3b0cd830ade 0x3ec26f84bd0632 0x83403287350df2 0x2b843b0820905ee) (w 0x1cac19140658ec2 0x14643458cab0faa 0x1963e8856f00ca 0xc8c0a38ae11b05))) (q (q (w 0x196032829b129a 0x159226fcded11bd 0xf4a2b2c6d90102 0x78c1f080cb12a6) (w 0x151c023808d0062 0x43420240cb897a 0xe8c30b844111da 0x4a432d89cf0902)) (q (w 0xc7418d883a87a7 0x1cae5b1872c8adf 0xa6c697831b007d 0x130414e86d2807f) (w 0xe5425c8081073a 0x192c42d88290736 0xca4192810b182e 0x192e19381e2853b)))) (q (q (q (w 0x694369c0770b19 0x1cbc32580f9064a 0x207c25f429d853a 0xca414e877503e2) (w 0x10244eb87a2853b 0x216c2008803072a 0xc9428f852510fe 0xa7614e87af064e)) (q (w 0x25ea192c0770b45 0x16a415c432788f6 0x188c05a81f88653 0x245c47082468c97) (w 0x7da05ac239016a 0x9640ed825304f2 0x9443ae41f780ea 0x9660ed8da084a7))) (q (q (w 0xb845cb80471b55 0x20d430385d30cfa 0x21c43fc472f853a 0x197c16e868909b6) (w 0x19f439847618a32 0x15a422d8d2c8eeb 0x3c409047a389b6 0x238a3d7c29b019e)) (q (w 0x10f4221804706ee 0x105420686c10b1a 0x194240fc29d079a 0x107c1cd8443091a) (w 0x12fa20fc29d0d82 0x1b2a246c1c30392 0xeac4344651963a 0x14aa347c68f0d42)))))) (q (q (q (q (q (w 0x161c3cc452b8822 0x234194482582d2 0x174c2e7887f010e 0x10d43b180c50216) (w 0x20940b0873d0272 0x1cf409c812f053a 0x2224370412f82c2 0x32c40d681ab0fa2)) (q (w 0x4bc194c71f0e7a 0x4be0ac81610026 0xca40d8846d0fa1 0xbdc64841598e7a) (w 0x3a409b882585e2 0x1bc3d348338076 0xbdc0938b9f187e 0x2e7c191406f85e2))) (q (q (w 0xec419806f0636 0x1a1a01dc01301d2 0x1be39e810b02b2 0xec37081b304b9) (w 0x4c238806f0dfe 0xf54097844d08aa 0x33843e8873d0216 0x264440c86828077)) (q (w 0x1f4401d871f0652 0x4bc22684550026 0x42c3fb879907aa 0x29942a3403b8e7a) (w 0x42c236806f8652 0x1134009803b0e7a 0x1a0a01dc3d5025e 0x105c01841279016)))) (q (q (q (w 0x3e43fb8a7f0dfe 0x11bc01d812f0342 0xaec4be85448077 0x114c01d8013000a) (w 0x2a44005812f07aa 0xee1ea812f0016 0x56638f832918b5 0x169a12ec2c10075)) (q (w 0x21dc170839103e6 0x1cf2160c29d0216 0x42c25e415982b2 0xc2c26884f288e3) (w 0x25a401d83170a2a 0x4bc06f800b1522 0x1cf4593847081bf 0x37e06f825c8617))) (q (q (w 0x213212ec3190651 0x42c2da45159a5e 0x61c44a80f68f4f 0x23fc07082d307f2) (w 0xe7413f80c281ef 0x68c03b839704da 0x86413180a3007a 0xe143fd403d924e)) (q (w 0x1bfc23487f90fa2 0x21d4094885f007a 0x30fc03a871f0a4a 0x3dc08783150632) (w 0x249c4b4835b04a2 0x4c185888f11fe 0x204201ec12f0016 0x23fc3e886e112d2))))) (q (q (q (q (w 0x1c7c1948c7f036a 0xc5418b8319187e 0x225412e40f78dfe 0x4bc009803d01ee) (w 0xf4504801c807b 0x101a01ec12f0016 0xf41e3873d0216 0x17aa07bc129139e)) (q (w 0x61e37f87d1070a 0xf406c81a101ed 0x1fb201ec0df025e 0x34403840df893a) (w 0x1c45658a2880e3 0x4c074846d0316 0x56423685e30016 0xf43cc812f0026))) (q (q (w 0x14c42286e080e3 0x4a427b85b10fee 0x1bfc03782b50216 0x4c15a810b00e2) (w 0x1cf401d803d0f32 0x1be07e803080a7 0x1c639e86ff070a 0xb8438f85151145)) (q (w 0x147c2d885ad18be 0x14c03887d10252 0xec01e8799056a 0x224c029c73d0216) (w 0x33944264071825e 0x68407c84e905c6 0xf43cc82b5025e 0x1f42068c0530076)))) (q (q (q (w 0x2c403340e98d1e 0x11ac24a4067853a 0x3a4033839d1116 0xb943fb832304fe) (w 0x13a427b82e305d2 0x2ed407c80770dc2 0x31400981a10346 0x16ec09787dd0ec6)) (q (w 0xad403886ff0a32 0x14c01d803d0f32 0x1b82033c0d10e3e 0x1c7c03381b5176a) (w 0x1bfc029812f01a2 0x7c4170406780e2 0x4bc0d080f900e3 0xad428f85ad00a6))) (q (q (w 0x7401d803d0f32 0x102c08d403b80ce 0x30dc01882df06ba 0x217c3ee81f10736) (w 0x16b429288290252 0x1b1201ec29d0a3e 0x1f4424a839d12ee 0xec0878455106e)) (q (w 0xac2029c89302a2 0x240c244849b0aa2 0x19e59f801d0ff2 0x23b42ed81f317d5) (w 0x25dc1cc83a70d5e 0x1ddc1ae80670dc2 0x217c32d88290882 0x4a429283c90d62))))))) (q (q (q (q (w 0x1d8c3fa86170a32 0x4e408787c30fba 0x3943cc80dd01b6 0x54438f803b000a) (w 0x14e14e80531126 0x19e28c83d31019 0xf628e803d0fa1 0x2c642282050fed)) (q (w 0x2ed403b801d007a 0x54437f80130346 0xec3e18129139e 0xe7439c403d80a6) (w 0xc420b87f70d8a 0x1b840c381a300ee 0x1bfc009851d007a 0x1b1201ec15100a6))) (q (q (w 0x102424b80d1873a 0x14742b180770062 0xf417f80530016 0xe143d140db8076) (w 0x36c3e88c7f0fa2 0x14c01d803d0e3e 0x20dc63f84da807b 0xec3e883850632)) (q (w 0x14e01e879900a6 0x7206dc1f10311 0x11bc250812b0bea 0x86424485510562) (w 0x1dc00980050132 0x1fe40d080d90346 0x37601e879902be 0x3743be8409177d)))) (q (q (w 0x4a4358885f139e 0x3e43fc84610a32 0x1f0c0d181a100ee 0xf43cc815f0076) (w 0x1455f871f00a6 0x1e640af800b0026 0xf43cc8319007a 0x273c05886e0807b)) (q (w 0x1e643278129035e 0xec3e180130632 0x1e0a029c03d0e7a 0x42c04085b70632) (w 0xec01e86e10e7a 0x4c02986ff0eb2 0xa7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(14,1425454),(15,15975051516713879273479),(18,815243352043864208),(22,279806791333816718213689655327),(23,25577393810344079191474197003519500690074068238353),(24,720918),(27,6789163014883785252999),(28,8265082709505528242313),(29,131956093378672),(30,131952066846832),(31,132502896484505),(32,9187491980130221498512),(33,7583686673),(34,581890458266250536891381235826),(41,1080987616164339824),(43,111611974221965),(44,1116995523670302840),(47,1085491219214647472),(48,1085491219952844953),(49,183626025394193),(50,128657894269024),(51,247617327702812495246753275930),(53,409868250168680467),(54,101716369547403),(55,5905834009),(56,170427658133526),(61,1630361895557357579),(62,684626311351828495),(74,25840670990362),(76,842266599142613106),(81,783713756672884880),(87,940939013525403961419945697309),(89,68010158004614958299717784),(90,1058448728514576526),(93,132506923581613),(96,524949448326766572244862992529),(100,282270278373146871828672757766),(101,34457706570206468450279446),(103,1121528813467689154),(104,1712142),(109,170432422862873),(111,1080992561147805795),(113,9150427329908933083256),(118,1008901434487611423),(119,188024609316886),(120,1013430325702025373),(121,66498742214450520209424524),(137,10604445847),(139,16711491630),(143,87421376118918),(144,1116994973981704344),(145,136900942962833),(147,66526963793952),(148,428),(154,13872514559911175585817),(163,132506856153263),(166,62125561339921),(167,120408268595339),(182,8302021228702559617179),(183,65893357062023359596052636),(184,981886983952629915),(185,94912114654336789968216123),(188,123615100178952994481725446),(189,1058448728514551943),(191,63228093358106),(192,68010047157495888950247560),(193,30225580726321677311590414),(194,287),(196,170432422789145),(203,7890565457472423925014783756255249),(207,563016481593237611),(222,132506856521903),(223,1396212653253312534),(224,80273610948643),(227,25840872243214),(229,810744701695393960),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(238,62129386946608),(239,557135889348186451694786314273),(241,671766),(242,136354475245657),(243,107214464712872),(245,183632468762698),(247,132506252230801),(251,7527023768982705512586),(252,11275657350),(255,2535600817311215543840439949131810),(257,563012082338103325),(258,22952222745),(263,8302030238648714027038),(267,128102769434758),(270,17594266632209),(272,66528037503001),(274,1693419988130209817),(275,1117024664687558761),(276,10994520702001000833034),(277,13356005722548639457371),(278,14905446625006609326090),(280,11585348008035242885159),(282,71030775169441384855855179),(285,129204361617547),(287,1053970418393014441),(288,1053937981860438154),(289,114861530230044503286054969),(290,1053944579064422538),(291,810744151738220686),(295,1053939631262097546),(297,12080996520),(300,129204428857517),(301,1080993118353236138),(304,16108069005),(306,9150287690829002579996),(307,3288653839),(311,188022595510291),(314,792729753094307879),(320,107212987293711),(322,16174620825),(326,56523849882580711399055475),(328,1085466478256726191),(331,9003069574291767058546),(334,67),(340,8892384608998594437216),(344,1099002567986659442),(348,15054083457897757589522),(349,7158178972145177116786),(350,102816350888050),(351,8043428987816059871263),(352,767558187282032082789154832394),(353,98968060182643),(354,15235440754),(356,1013424273488748600),(358,8855274910682847125562),(359,7181394000),(363,1117012564556800088),(364,8670987639222433071242),(365,15235178610),(366,1585320401054597152),(378,9187577554574280925337),(386,1585320401323098144),(387,85219332284463),(388,1711489362825191531),(400,1080966172868739123),(402,120407194837007),(403,70730425575205709320650908),(404,72543629724567234864349217),(408,14794739153262386675778),(412,67705675727151245697269793),(414,6862900447730471485473),(415,8154420253965228908694),(416,8043492068447883051041),(417,8633733827916962095151),(418,116561924391106),(421,196819158704201),(422,15975673097581874339896),(423,63173790476715710720688274),(424,128107131838632),(426,846781213374335704732260286470),(428,7969700589106730524808),(431,63228496027733),(435,12175328519691929477130),(436,1693419988130267224),(438,98968060395688),(439,128656887865482),(443,22415122509),(445,7158106903557298151558),(449,1080993118353195178),(451,1013431425616298014),(452,111230030909170938604486760),(453,343),(455,93469629595694),(456,1819518574713471015),(466,54408008319310170467590161),(475,1693419988130267192),(476,120410819158130),(479,12619095225769587834964),(488,284756435243629658348332335110),(490,120410684416114),(491,14161436786),(492,1414190210337841178),(493,14832787611),(494,1657386792527724592),(495,54408008319310177916690463),(498,9187577545777718304952),(502,990912329109028979),(503,16174686254),(505,136355885293748),(509,10671472667),(510,594281947880402496384498090006),(526,106394622693016218626695200),(527,258938448241304237175224310355406605562163499878203398),(530,1121515617918664857),(534,16443482227),(535,132504909979817),(536,3221610538),(537,1117016416606290072),(543,30226724568562289023827974),(546,16174424121),(552,1657386792527921232),(555,1585320401255989325),(567,2039922),(568,2147737614),(569,208915598770268),(570,208915598835820),(571,123160135155913),(578,1585320401323098192),(579,1585320401323032608),(580,208915598835804),(581,2031731),(582,2932771),(583,311),(584,104580385368306145383096346),(588,1657386792259289136),(591,194621209395299),(593,2040035),(594,119311240405195),(599,1013430877135847578),(600,1085491219483205826),(601,1121520016837673154),(602,1013429226861772953),(606,17594266599438),(614,856725237389422676683484782622),(616,1859699),(617,74961665669069155716038686),(619,9150593953747551846433),(620,131957033337000),(621,53332488683552),(623,9150670556725410922668),(624,7181033486),(627,70730462468694405824397426),(628,3758506006),(629,1080987065535692847),(631,1008905832937685025),(636,9150666047626010165295),(642,107212048482320),(644,1711436584052170797),(645,277331515939597768003812868140),(646,500916249596007452945072035872107003445314),(647,1085491220020101314),(648,720927),(649,50033282596895),(652,413),(653,432),(655,420),(656,416),(657,238048025821206),(658,424),(659,58830046847058),(661,1585333595798110240),(665,116010557792371),(666,188024206614616),(668,136895842115635),(669,203424281813093),(671,4280162587441778540566),(673,1288047087694594065),(674,8338914725095779025010),(675,17594266632214),(676,940939013525403965817992208413),(677,12987489727519457550368),(678,72544220132991775053922418),(679,1058469622188712051),(683,34714700491650171653799959228928220677404614787106),(684,7158147446950403104914),(685,98967926202503),(686,136904298537113),(687,921139219441970303187357958226),(688,7718264920),(689,8043618173089699971210),(690,100953570727747033158467615),(691,990912325082046578),(692,53332220182560),(695,788216806745776158),(697,842266599142604915),(698,842269347921617011),(699,414381198463688733),(700,4464634536726974890016),(701,1058466873409265803),(702,7718395942),(703,1657386792259026961),(704,53332488618016),(705,1080930438875078768),(707,10402816059),(709,111230030895630445861150750),(710,606222),(711,63229099728943),(712,3959832618),(713,436899197002973213),(714,990912327095312498),(715,26391433527334),(716,206716307021912),(717,563013182924087338),(718,3221610510),(719,62128917250080),(720,14351864145614343323654),(721,120407194837134),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,3449143),(727,3481969),(728,3514655),(729,3547451),(730,25840670990358),(731,17044175241230),(732,436899196801646618),(734,3959767066),(736,3350805),(737,3514649),(739,1080987620124197008),(740,3547421),(741,3383583),(744,53331213156374),(745,157232310509594),(746,12987624806370683658272),(747,7718395951),(748,1558308699163549722),(750,297135834677144667480610062360),(751,3186987),(752,3285347),(754,3318099),(755,122408351372412926619615298),(756,188024206614550),(758,1121523865061097589),(759,4612194984013112664081),(760,7718002714),(762,3154460686),(764,3547439),(765,111834788980406319745728562),(766,3383607),(767,66527433523256),(768,8855139800491848597592),(771,3547447),(773,102816753590396),(776,3350841),(777,986391132329042035),(778,409860003831472150),(779,50583642456090),(780,8043428966921446613014),(781,579414578187675272741955616882),(782,80273610948709),(783,711649014735487006),(784,1058469622188753101),(785,1058448728514674830),(786,8634062599486658658419),(787,1080944184179867760),(788,15052993570294320398402),(789,6774587281134452704862011895906370),(791,67797402372311844229080462914914631690),(792,1013426478418247825),(793,101716571013289),(795,15101239504),(796,9150684067525970772082),(797,70730462473201303583596658),(798,3187027),(799,1085496717980950733),(800,702641815480746012),(802,16174743697),(803,63225878364186),(804,16645005533),(805,1058448728514478214),(806,196820702470242),(808,12323136689150452162590),(809,1053962719663906930),(810,409845160357371918),(811,58830449360938),(812,8043483056852460986384),(813,3514715),(814,1116972981198831736),(817,196820702347305),(818,10670530575),(819,1053922586415644778),(821,1917155),(822,59380809293866),(825,10671472663),(826,1058448727440711795),(827,1085495067505197165),(828,752188008854315146),(830,157232310509582),(831,3416427),(832,3481963),(833,1585333595798208544),(834,166029477404714),(835,8080367511959618453526),(836,563003285842886688),(838,12987489696179685031968),(839,8264843990136297103392),(840,1053944579198673068),(841,16174940329),(842,12765561280206010277917),(843,136901614207111),(844,3449203),(845,111230030553349177599197214),(847,14757935755252007075892),(848,702640713217277984),(849,563003285842821152),(851,170436113776662),(852,96218677174414),(853,12483715218),(854,102816216899731),(855,14315123807345938333762),(857,63779392602162),(858,12987016787981636993041),(859,15100256337),(860,98416962257043),(861,123709555384477),(862,7583440910),(863,14942407690241203339330),(864,247615514018863101733507317766),(865,1711436585663029293),(866,655374),(870,222109000089699),(871,2147737626),(873,1171530),(878,98967926202510),(881,9150666008039900545056),(887,684627416971264024),(888,86871620132894),(893,102816149790888),(896,66528238829593),(901,648596970684858415),(902,16645005524),(904,1010265462141132823407404531744),(909,1013430875457790097),(912,8265123216607433457694),(916,1414180314733232157),(917,123155905986590),(919,1072090530546991801924535369734),(924,1121520016233611421),(927,711654509138894890),(930,3959808011),(931,12765561280205473407007),(933,837749804301860922),(934,1657386792527863881),(935,1058448728716075162),(937,981864992377716826),(939,1008886590141939808),(940,1013416579323601041),(941,58827831894042),(942,98967590625448),(944,72543592605865566609801248),(946,87421510418578),(947,761192459732680849),(948,8633918497494601515146),(950,1053958323832209555),(952,98967590600828),(953,96218408689806),(954,1288136706415132686),(955,1558304301117038618),(956,131956428898385),(957,66526963695648),(959,1013431426891710658),(960,13577366650331427610672),(961,8855419042361449373723),(962,3355754518),(963,563008783400542234),(964,123615100291544634567647238),(965,720921),(970,1013431425616593053),(973,63229167231018),(979,3154378783),(980,132506923262127),(981,1121498023853416620),(983,596755109093454320271275319448),(985,1117015867520663641),(986,1053944575104073766),(991,1013428676434567313),(994,8855446063957603205152),(998,1085491218274820249),(1001,74961665939339014528516128),(1005,98967926169768),(1007,8892344074954895663298),(1008,8633787881006215995425),(1009,495230725806284813912507547782),(1011,1013430325702008986),(1013,96217939001483),(1015,1288046537603203079),(1021,563003285641076761),(1022,208923115102324),(1024,8855446057364291846193),(1025,183626025934922),(1026,24025825315),(1027,563016481593106461),(1028,3383655),(1029,353),(1030,1855536378965327952),(1031,1117015860474355808),(1033,3449209),(1034,8264979067335235330075),(1035,247615513981974117185715519494),(1037,4612212999513684181024),(1038,102816149790873),(1039,57495885442121480975145892091965620230),(1040,3221610513),(1041,1053962170175938590),(1042,1080965625931833456),(1043,8302025745496863629471),(1044,3481959),(1045,1053944579198673053),(1046,101716369547399),(1047,547234787217611050929297162374),(1048,1058466323049701515),(1050,3547423),(1052,1013430325702254749),(1053,6641616091038832861214),(1054,66528037576760),(1055,8264979098125117898785),(1056,6899870500373311791134),(1057,12349464721),(1058,1121520015293784209),(1059,8264852999535111446558),(1060,1711436585998581813),(1061,1288082821822488590),(1063,87421241679931),(1064,1058465770609131635),(1065,129205167054990),(1066,54408008319310177917214753),(1067,1121520017038917777),(1068,3514721),(1069,3481935),(1070,1121528813467697346),(1071,3514703),(1072,53332219789329),(1073,68727262290027),(1074,3416379),(1075,842269348257161331),(1077,80273610948732),(1078,6862904954082770862138),(1079,134702658158748),(1081,1117015867520909405),(1082,3481903),(1083,170428060811295),(1084,8080511661237051899962),(1085,1085491220019953817),(1086,2810167),(1087,3449175),(1088,2810143),(1089,3383639),(1090,12765709912188456771610),(1091,8892019777293851410572),(1092,1013430325701976209),(1093,1121520016233693378),(1094,9187564039927443767453),(1095,986403780672577695),(1096,3416445),(1098,102815008759955),(1099,986391133402873998),(1100,842260551895662682),(1101,6862900449929091866651),(1102,1013424279059447961),(1103,3383631),(1104,3416411),(1108,1116994972370542650),(1110,188030649040918),(1112,995414277253963912),(1114,12987070831177367224352),(1115,196820702470182),(1116,1121517817746890888),(1117,1053929181941620766),(1118,1053965465825337440),(1119,8265123215508995563547),(1121,1058470171876868139),(1125,123159933321309),(1126,1058456975590195356),(1127,131957301846188),(1130,132502963200105),(1132,94018915745931),(1133,102266997932188),(1135,9150670556724806910120),(1136,102816485294234),(1139,1116979576859156510),(1140,3416435),(1141,11142315338119445266446),(1142,30226503171627150095958022),(1143,22416072718),(1144,128104917229738),(1145,995394484165582994),(1146,990912328639144083),(1147,8633913992245169733770),(1148,2028466290842526529400892819693586),(1149,12483633308),(1150,9150639005139001606187),(1151,990912328639144095),(1152,87421510336535),(1153,24025776175),(1154,563012083009781840),(1155,14020088509751603503133),(1156,129207784136843),(1157,8892393616199057277072),(1158,129207784038539),(1160,7969822199492084179094),(1161,120407194738827),(1162,128657558593683),(1163,11745468558),(1165,12765709907790410276893),(1166,172631043563546),(1169,1288055334031802390),(1171,986391134678106271),(1172,14698438810),(1175,1711436585461702748),(1177,13577366650333239574576),(1178,3449191),(1183,563012083009724464),(1184,1053937981860438159),(1186,1914056233065988110),(1187,12987016787981905428497),(1188,16108069073),(1189,1507377),(1190,1482928),(1192,247607957310045204831870730246),(1194,123709555384531),(1196,87421510361227),(1197,15101264077),(1198,136354543018136),(1201,15101296841),(1202,1558330689396105290),(1203,96218677125262),(1204,120410617782426),(1206,123709823754385),(1215,71032767710572707816292511),(1216,132506990739625),(1219,792729753027223687),(1221,132502963167313),(1223,96768768688296),(1224,10551803340134145040406),(1225,711654513233231905),(1227,8043618172539943247899),(1229,1585335794821406800),(1230,1585329197751697440),(1231,1080993118353596618),(1238,990912328639324365),(1239,1657386792527921249),(1240,1585333595798052896),(1241,12349415569),(1242,1540352033537908890),(1243,183632065593358),(1246,8633778867209890963487),(1248,7158129430352400441490),(1249,1085497817425477809),(1250,563013732344275036),(1251,11812544649),(1253,1008926170479853643),(1254,87421443252359),(1255,3514711),(1260,8855495625551522644155),(1262,8633913992795529773222),(1263,15200662114420969373776),(1264,1080965077316993168),(1265,10670530583),(1267,16711549081),(1268,1085463728604979342),(1271,1657393389933232205),(1274,102815008792718),(1275,62128917282904),(1276,68727597850716),(1277,1711436585998639196),(1279,1117025214578155693),(1280,22415532112),(1281,123624987840961327449432082),(1282,1630361895557636173),(1286,1630361895557619754),(1289,10671570959),(1291,120960977551443),(1292,1540284404310745110),(1294,1058470171877130378),(1295,11812544665),(1296,11342651537),(1297,8892267489019131265169),(1298,12765583798204147130397),(1299,132506990543021),(1301,777501306706093033125370069039),(1302,10551947454772330766350),(1303,711654512695975969),(1306,873796744135131270),(1309,7158124910807975280774),(1310,8855274904080005603375),(1311,1666395641519759419),(1312,7969934802677914607764),(1313,129204025663563),(1314,747788327911460538984306098190),(1316,1396179110363332646),(1317,29922832695026112912244742),(1319,16108069068),(1322,10201784459),(1323,172627285418026),(1325,86871082655759),(1329,188022394601503),(1331,12987070831177165439005),(1332,1085496717980573866),(1333,1504264404458881038),(1334,131957167767722),(1335,163425616307353245215308726278),(1340,837768498281513018),(1341,96217938968711),(1342,96217938993287),(1343,120407194804371),(1345,810742502202261534),(1347,1085496168627437740),(1350,7158151948349799022735),(1351,121510666330258),(1352,1053962723422060682),(1353,788217356300263559),(1354,70729023469513376347185294),(1355,119857237205085),(1356,8264857502583775559738),(1357,123159598211216),(1358,981886981669904411),(1362,12416508038),(1363,833262699832230047),(1364,136351858360472),(1365,12322934006825852723217),(1366,788217355763310608),(1368,8117553796212875042955),(1369,15052993577442018426946),(1370,563003285104230429),(1371,53199082445646305766228104),(1373,102816082550923),(1376,716157013348991110),(1377,8670987648018593210506),(1378,91819892392071),(1380,96218677100678),(1383,123709689503900),(1385,16711549097),(1386,15100256345),(1392,1053944579802652841),(1395,941321048106991645),(1396,1121530463204868265),(1399,981871586695684126),(1401,9150269687976908865625),(1402,1117025210551607464),(1403,136354475475033),(1405,128657491198027),(1406,563016481458888792),(1407,1053925882802741337),(1408,1053965468308422745),(1412,92369581219870),(1413,132506252288153),(1414,1085466478122352670),(1415,8892344068353730928655),(1416,1121498023584841758),(1418,1121528814071316649),(1419,1008921775722152029),(1421,1288055334098952214),(1422,183624951783441),(1423,1008893188419584033),(1424,70729023428980979902177418),(1425,1612351895698735142),(1427,1080950779504091151),(1428,72846414644858892733243558),(1429,130305752514731),(1430,96768767614991),(1431,224308023345251),(1434,6494042136250133119110),(1436,136347764269161),(1437,68010194627865137105731722),(1438,96217939026059),(1439,96217938968721),(1442,96217938927639),(1446,6936831699963037726547882750853126),(1447,130302598029450),(1450,1062978719843836079),(1451,124806650757288),(1456,842274295992426526),(1457,123157852962846),(1459,8855148803289835233310),(1460,66195846802871445708161179),(1461,123709555024025),(1462,511805451490984386646572033744089213370402),(1463,1396179110363332630),(1464,1022418831984132266),(1465,810742502202212376),(1466,1053941280395296874),(1468,247615513981974117185715691535),(1469,16712081577),(1473,544988887400448032),(1474,67707889381477186628796509),(1475,1008905284121591904),(1476,47153494062834282639663137),(1477,702645114417979425),(1479,70729023428980979902242951),(1481,774711505421729808),(1482,28455182449),(1483,170428060712991),(1484,1008893184392421391),(1485,120407194837127),(1486,170428262039571),(1489,166029477404686),(1490,563012083009323025),(1491,792729753027199111),(1492,123315045737123898500644930),(1493,1058470171944280203),(1494,15089981642828732006434),(1496,87421711753363),(1498,96217939001489),(1499,1058442681200550027),(1501,106390084321065885076029457),(1505,563012083009732650),(1506,1085497267669303441),(1509,2176904968926251892750),(1510,14351864145615215845386),(1514,792729753094447249),(1518,767614100101202774585883484187),(1522,1711436585662947419),(1530,122406174417886809864421391),(1531,132506252443793),(1533,15100223569),(1534,1414189110826254383),(1541,123708548259985),(1542,120407194837142),(1543,1008893188419747873),(1545,106394622792077815088644128),(1548,96768164479022),(1550,10604445719),(1553,86871083286543),(1554,8855419025868774957083),(1563,24025825327),(1564,995412625906122888),(1566,810742502202245148),(1567,1080962878159519856),(1568,1666395090623094843),(1569,594245071879327059109264850984),(1570,132506856521904),(1571,1053962166686457949),(1572,96768768434215),(1575,6862891410292029530143),(1576,1612351895698735151),(1577,12323262789940018626607),(1578,196820702470191),(1579,837756396002205711),(1582,28723617905),(1585,981883686357368922),(1587,9150566947541339070491),(1589,810742502202146832),(1591,1116978477548707933),(1592,16711491729),(1593,1080949679992873053),(1596,183624951537678),(1597,91282754799923772919242790),(1598,8043465042452072341537),(1601,96768433111086),(1602,12619095225769587294226),(1605,66528037503032),(1606,1121483179171127326),(1607,1080950778497736734),(1609,131952670908528),(1610,1053941280126771306),(1611,128654136025194),(1612,1085496165405638672),(1613,106394622792097607841488928),(1614,114856808354507320143347802),(1615,837753100084912186),(1618,1116971880478531599),(1623,9150666048178987663504),(1624,8855148809893817745441),(1625,8043492068451037167649),(1626,54408192786752015330115617),(1627,86446239594516636052193327),(1628,711654511353274393),(1629,8264852999535111446559),(1630,136351992578168),(1637,183626025279502),(1638,1080993118353318063),(1641,1053962721878720659),(1645,1612355194770563179),(1646,172634801659954),(1647,9150593965844059193433),(1648,1117024664016519257),(1649,1117015865373171770),(1650,12349464745),(1651,8633913992243559088167),(1652,8855495607955443761286),(1653,183626025934862),(1654,102815008694411),(1655,842260551895662620),(1657,1117025214511046829),(1658,104580717184511244448808986),(1659,1630366294208110634),(1662,96217938944145),(1663,13208985781435626176542),(1665,1058470167917576331),(1666,129207784169611),(1668,12766200861174904094746),(1669,1053925883809447993),(1672,196819158507561),(1673,68727060914268),(1675,616566986015657720641381187614),(1676,1121528813400072288),(1677,123709555286161),(1678,196820702470151),(1679,170432422813718),(1680,70728027219216661935603818),(1681,102266259726495),(1682,86447346399161059162128475),(1683,16711540905),(1684,5387097863744825712655),(1685,109412398870107955571154991),(1686,1080983763846643793),(1687,11745435801),(1688,124806315090073),(1690,111834493805470746535657522),(1692,109416642166208501696389150),(1693,7158178969948368552070),(1694,837748699420680207),(1695,8892384607350803603625),(1696,96768432914478),(1697,1116979579207753758),(1703,1288047087694561297),(1712,66526963794000),(1714,183623408279583),(1716,8265127719112046247969),(1719,22952026137),(1720,114856217986605282539479147),(1724,1117021357562667097),(1725,1116971880478400527),(1726,8634062602235907547242),(1733,6641602578040927420431),(1734,13208985781435625685022),(1736,12323506025004981239822),(1737,1080943082922696719),(1741,8855495625552462184620),(1742,981868287690530839),(1743,104580717454778903634608220),(1745,86871284777103),(1747,8855491120853322301482),(1751,9150666047623862616096),(1753,1080966171660525626),(1754,6774587281134563412350251209154632),(1755,826975986466621510296661524552),(1762,8855148782952561377310),(1763,8892141386029535010846),(1764,129205704024239),(1766,1053944575104409658),(1768,1360145915297792047),(1769,563016480385097808),(1771,111834272372451282633768990),(1772,8855148803294063091727),(1773,235851150409750),(1775,1053921484755820559),(1777,837768498012987450),(1778,75264635254997320633229446),(1779,128104917229741),(1782,1085496165473321129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16da058cc250a8d 0x1dca06ec73d164e 0x374362801d00ee 0x3761ce873d0216) (w 0x37437081ab0a8d 0x1424b8b6b03f2 0xec0298c250e3e 0x37601e873d0216)) (q (w 0x1cf406e84090a21 0x3f439e40dd807a 0x2c439e40e5807a 0xec01e80531962) (w 0x14e06e86ff01ca 0x2058c29d0d7d 0xa742d34001853a 0x39614e85a881bb))) (q (q (w 0xcc2074c29d0a19 0xa7435740f7853a 0x4ae14e86288237 0x280a097c29d0b41) (w 0xa743154159853a 0x62e14e81fe830f 0x29ba0dac29d0f11 0xa740bc41ff853a)) (q (w 0x97614e850a82f3 0x179a136c29d16d9 0xa745d442e5853a 0xc2e14e862e85d3) (w 0x2f32198c29d17e9 0xa744a84385853a 0x32614e80c8874f 0xba1e9c29d0aad)))) (q (q (q (w 0xa74559402f853a 0x13de14e87108943 0x65a0c1c29d0305 0xa740164197853a) (w 0x32e14e80ca805b 0x7c414ec5230a35 0x63465d450b803a 0x14560c689968a1b)) (q (w 0x211a28ec18d1135 0x223442e450d8a1a 0x155e5c789dc8a47 0x1d0a060c1db0181) (w 0x76e39a8707156a 0x1fe22d0c5b50039 0x4bc08d45a78b3e 0xd4c1ac8a8e8b53))) (q (q (w 0x1c94249889d08da 0x1ee41a284b50356 0xd6468d86e686b3 0x25543dc84b5068a) (w 0xd663dc84b50e86 0x21ac27482ab01c1 0xb8c305803302e2 0xfe419f8c390216)) (q (w 0x1d0c24988890eb2 0xce1ac87b9096a 0x1b9c0d586bb0e49 0x1ee425a87430066) (w 0x42c54e85b68067 0x124c2368c230632 0x1d0c37381ab0e4a 0xd1460587b9096a))))) (q (q (q (q (w 0x8d422040e18f72 0x5c429088a11b3e 0x1b405c80b70a3a 0xcfc61c87c90c16) (w 0x2274444875908aa 0x1ee425a87430926 0x124a05bc0e10066 0xcc00180b7105e)) (q (w 0x1ee425a80e10676 0x1ffc20b806e8067 0x32e437387b9108a 0x1d0c0198705035e) (w 0x1be12581fe8067 0x2de1b08a0d09c6 0x128205cc1390129 0x4140ac80e186ee))) (q (q (w 0x4a429b8dda82e3 0xbb407f870109d2 0x8d630a87c683ff 0x9da125c1851245) (w 0xf64239425b84b6 0x14bc10a82fc8677 0x19da19fc323129a 0x253417e8473042a)) (q (w 0xeac36382a70646 0x21643588485073a 0x27dc37f81290a32 0xd6638286f708b2) (w 0x31aa19fc29b067d 0xf6618d831d1a5e 0xfe617882f718d5 0x91228ec31d1725)))) (q (q (q (w 0xc3c494424585b2 0xd0e1a1801c8a6f 0x1464358845908e5 0x27d423c8bf68b77) (w 0xcb44478335066e 0x16ec3ab44798656 0x34a4447875308f2 0x21ac2fa80770502)) (q (w 0x13c427e801d065a 0x7444ec832b03a2 0x8641a1832b066a 0x7440e6832b048a) (w 0x7410c85f48687 0xe7429887b088f3 0x30dc16788030982 0x223c3a9875706c2))) (q (q (w 0x189a298c32b065a 0x11bc5e287b718aa 0x149442f88290a62 0x11e41408d290252) (w 0x199c120824f04aa 0x7341958245003a 0x101a127c34303a2 0x3743a98105079e)) (q (w 0xa04044808f111e 0x226195832d0382 0xf041c484c30c4d 0x2d3c23780bf0f6e) (w 0x1dc1408d2913ea 0x1a2c342827104fe 0xccc33d88090bf2 0x1b3212ac1f1066e)))))) (q (q (q (q (q (w 0x95426e89030112 0xcac122824f09e2 0x73400e834303a2 0x744e785f50432) (w 0x2862044c1290432 0x217c1cc87750216 0x17cc2fb887f0b62 0x7c430f828104e2)) (q (w 0xb8212ac757003a 0xac415583111202 0x271428f85510b5a 0x17d403b886b08b2) (w 0x1d5c12a888f0ea6 0x93c27884fd0112 0x9140f8832d0432 0xd0c0e881cd0656))) (q (q (w 0x102c3604089803a 0xd2440b81e2848b 0x19b4167803106f2 0x52c3c68dc90cce) (w 0x18740e08219032a 0x21c0468089039a 0x1b520e0c7530d9e 0x1dec07c83ab167e)) (q (w 0x73423787b701de 0x1cc409489cf0112 0x1dda127c1cd0382 0x3e409c803115aa) (w 0x372433381a50346 0x224094865b0ea6 0x4e42de4255839a 0x1d2c10c81a30623)))) (q (q (q (w 0x93c3d2825584aa 0x7340e0873100ee 0x1d2c1fd8646849f 0x1a0467b87ad0472) (w 0x704398824f0a4a 0x2243a980770432 0x3bc3db41c1839a 0x191c12a846f0eae)) (q (w 0x284c09c815510da 0x1dc10c8129139e 0xe405e424f839a 0x9ec0fb81f9017e) (w 0x2e240db82990dea 0x93c32082550eae 0x70403b81cd066a 0xe603b86730112))) (q (q (w 0xa644218aa504f5 0x20436a8089017f 0x1dc0e680390c3e 0x1b5403b80be8073) (w 0x734044861f0102 0x5b60b689288383 0x1d2c0fbc3111251 0x86401c81c1111e)) (q (w 0xe60e6832b065a 0x7343a5821903ed 0x16320e0c1cd0a6e 0x199c01c81f786c2) (w 0x1d4c04481cd1b92 0x4345a640398382 0x93e15a83028113 0x1c3415842558432))))) (q (q (q (q (w 0x744355825508de 0x146c2d98337065a 0xe60e680390e96 0xe2199c2050dfd) (w 0xdd42c043438026 0x4a442f839f072e 0xde621c839486eb 0x1d021c4cc4f0e59)) (q (w 0x4821fdc7030362 0x3e44274439854e 0x14c6421801c88f3 0x1f3c15485ef0fa1) (w 0x118413245378f22 0x2f52230c56b13f2 0x4c00480390532 0x2e642db45bb801e))) (q (q (w 0x178e0f887848bb7 0x1c7a2f3c31b03cd 0x26f2132c72504ca 0x6b45c345eb9a26) (w 0x28842f7cc3d1506 0x1cf40d6871e8be7 0x3419c45f78fa2 0x7c463d4339800e)) (q (w 0x187e28c880c8c3b 0x9ec13e820d0fb5 0x2ce0598492841b 0x11ca314c8910a41) (w 0x62e0c584510902 0xecc6b0858908a1 0x1a9417583690316 0x14642ff88910d16)))) (q (q (q (w 0x2dd20c5c4110a42 0x43c69042eb9442 0x54433343698342 0x5464e6836902a6) (w 0x54e18e831b05d5 0xc2175c9f70fd9 0x1bf407f847d1602 0x22b4558415382a6)) (q (w 0x303433380f900ba 0x115462385a31736 0xa143f683b5090a 0x273c18d831d16ea) (w 0x1bf45d8812910b2 0x1b7c0d9873b0376 0x17b4244436982a6 0x1fc44f38c970422))) (q (q (w 0xda4204841108fe 0x22440dd86fd0fe6 0x8460a986df0a42 0x84417b82f11929) (w 0x54c36f81bb0dfa 0x1f0422d82ea82a7 0x1b7c0db86fd1afa 0x54c38e87e10372)) (q (w 0x68c0d28055110e 0x6e436f87e10126 0x54c38e81b70dfa 0x68409c80668127) (w 0x27340498667021e 0x1f0422d87d90ebe 0x1b7c0db86fd1afa 0x54c38e87e10372))))))) (q (q (q (q (q (q (w 0x130416a82f480cf 0xa7c3f681dd16ea 0x279c638864504fe 0x120c20887f105f6) (w 0x1b7c37e80670812 0x54c38e81b9036e 0x1f0422d858100cf 0x225467686668127)) (q (w 0x9742394153939a 0x116c3f983a90676 0x1f040a987970286 0x28942dc83e11afa) (w 0x1484358865b10ca 0x24c1a485190252 0x54c3cb814300ce 0x54438e8d7d0f82))) (q (q (w 0x54438e845b09b6 0x24e0338d7d0f82 0x24c36f806710c1 0x1c74573852c82a3) (w 0x25345ba8c9704be 0x54e3f9828500ce 0x13f408882170a51 0x11cc0988137073a)) (q (w 0x1c741698ab508ce 0xa845ba82f10636 0xa14049806702a6 0x4c628c86b10fe6) (w 0xb8209bc1510812 0x154415a853d096e 0x1264260858508de 0x1fc417d89e704fe)))) (q (q (q (w 0x1024033877b07fe 0x4dc3f683b502a2 0x146434580930dbe 0x146c303852111d2) (w 0x141c5d683b6826f 0x3a4228881b05d2 0x1d7c3f882270836 0xf9c3f680670fb2)) (q (w 0x1acc26085ec82a7 0x11bc13f82b50932 0x251c0a982fb13ce 0x102409887ed076a) (w 0x54432f868b0d4a 0x1b7c03381370a32 0xdc33341318126 0xb0c12b828d16ea))) (q (q (w 0xbec4f3831508de 0x21846bc8319112a 0x1b7c03381310f2e 0x18b41b340378126) (w 0x18543e040018002 0xdc39d80670216 0x1fb41d485808127 0x24c3cb8c47028e)) (q (w 0x42c03385b5003a 0x151a049c0370e76 0xdc39d810b00ce 0x183428480f68263) (w 0x122207bc2ef0bba 0x3de07b81378596 0xf2c2aa840b0a7d 0x42c03385d082a3))))) (q (q (q (q (w 0x1e120a9c0370e76 0x18a40a980f703fa 0xad43f981510232 0xdc39d810b0f2e) (w 0x18a44fd875f0fb2 0x1e5c15a84e90fe6 0x54e01b873b0216 0x1b7c0ddc1230039)) (q (w 0x6d40cb808b0423 0x1d7c20784a10236 0x1cec08580670fb2 0x1cec03385d3006e) (w 0x61420887f1006e 0x42c3cb82b502a2 0x54c23280370e76 0x1cec08580310fe6))) (q (q (w 0x12842024151806e 0x6d448e418588ca 0x21fc170818503e6 0x17342e788650b5a) (w 0x1fcc0a981510cfa 0x1f643af8797056a 0xdc39d810b00ce 0xec464c87ec82a3)) (q (w 0x16b42e24153875e 0x1a40f9817d172e 0x26cc17785ab0dbe 0x39c18a8b7503f6) (w 0x1f643af82af062e 0x1c7430885c10232 0x6c17040698632 0x42c2e585fd0cfa)))) (q (q (q (w 0x7f409b82ee830b 0x4de085887705c2 0x65e04580790421 0x19f42e785ad026d) (w 0x1a40c286b1032e 0xc6438e813b02f2 0x1d7c20584110fe2 0xdc39d811900ce)) (q (w 0x184409881510fe6 0x197c441840480d3 0x1fc20bcc10b060a 0x5e4208806905f6) (w 0x1a601b873b00ce 0xbec3f885530af1 0x5e63f9806705c6 0x136a093c067024d))) (q (q (w 0xdf4239418580ce 0x4dc15780e702fa 0x65c09785bf0c12 0x172430388910cfa) (w 0x121c3348661106a 0x61420584a102a6 0xc6438e813d0276 0x1a40bc81270fe2)) (q (w 0x46403387d90ebe 0x5443f980370e76 0xc6438e40698262 0x5443f9806908ce) (w 0x42c03385a080d3 0xc6c5ba82f719ca 0x1c7401b873b063a 0x11ba073c7f308ce)))))) (q (q (q (q (q (w 0x1a620887f100d2 0x174c093c1390d0d 0xc140498669106a 0x1cec08580e700ce) (w 0xb8201bc069006e 0x12f4303807719ce 0xdc57f40698a36 0xdc3c586fc8127)) (q (w 0x262c2ff40378126 0x6c2be40938ad2 0x134027865681cf 0x4c615a82e0825f) (w 0x4de10081fd04d5 0x72081c10302b1 0x245c00e413b845e 0x105c07e8234827b))) (q (q (w 0x5463a880ca81fb 0x7c4481853905c1 0x5e61fd87d482a7 0x7205ac0b50039) (w 0x2cbc1a5417d867e 0x46a0c2c8ed01ca 0x118c1d183bf0c7a 0x15a443f885b06ee)) (q (w 0x65e28f852509b6 0x1c120fdc28f04b1 0x20543dd41fd832e 0x85e6a786d08423) (w 0x36d2098c10b0261 0x26741d4840b081e 0x1e643c987c51006 0xcac01c84fa845f)))) (q (q (q (w 0x5ac07142358026 0x26720b5c65d046e 0x34d2070c10301c2 0x40e29088e90642) (w 0x95e0e281c304e1 0x78a12cc0110671 0x9440e5426b87a2 0xa7e28a8922851b)) (q (w 0x1f0c3d986b50dad 0x62e261818a8543 0xb3a169c8cb09b5 0x1f1c3fb87f10752) (w 0xbae64781da85ab 0xbd625e84111af5 0xc2182c76b0195 0x104418242f585ea))) (q (q (w 0xb2c23a43058062 0xc1608583048597 0xc8624f80e50ce1 0x1f0219cc5990fc9) (w 0x7c46c6402d805a 0x1e4467188b48697 0xe7c232848686cf 0x197c0da84a106d3)) (q (w 0xc428c8547011a 0xea45c1437d897a 0xebe3ce87910f32 0x13da1d8c6831825) (w 0x12ac4d743b38942 0x106427b43b58952 0x4ae1b489b10256 0x151a0cdc1070335))))) (q (q (q (q (w 0xc041704127824e 0xfb40ad836e8603 0x11b424a84930fce 0xdbe13a801c82b7) (w 0x1a2c20c841b01d1 0x1e4c28c83af0b3e 0x2f92074c7990752 0x1e743cf878f0aa6)) (q (w 0x13921d7c5190d62 0x26721dbc21f0a06 0x32a1bcc3a906f2 0x63462b43cb8216) (w 0xfee62b801c87c3 0x1b3220dc4091915 0x13c00044518162 0x61cc839b06e6))) (q (q (w 0xdce25684ab08e9 0x9bc2f48109103d 0x196c4e7885f0ac2 0x105440b445b8252) (w 0x64c04680870062 0x23e2221c4430b1a 0x10dc20081e3082a 0x9bc22f845d0886)) (q (w 0x10de094865b139e 0x1ddc1b083770885 0x205c00d88b688bb 0xffe1ff8415033a) (w 0x10562c6843b080d 0x64c08481850731 0x123422e803106c6 0x24d4094865b10be)))) (q (q (q (w 0xffc0c2c3cf0a3e 0x146434589ef06c6 0x24d426188050b62 0x196c22086170a3e) (w 0x39415c41938252 0x1fbc2038087019a 0x3364e785b1033a 0x190c31a887f1909)) (q (w 0x6440a281b50002 0x6142214001831e 0x104422d84570802 0x196c4e785190cbe) (w 0xb3c63141858252 0x1a8c3cf418f96ea 0x2340cd42b98f1e 0x36cc1678796811b))) (q (q (w 0xd8e4cf844e8337 0xda408481b50765 0x1d8c3ee87f906fa 0x32c070859e8213) (w 0x197c3c987991b66 0x1234094885f0a32 0x1dba070c51f126a 0x7140e4875f1786)) (q (w 0x124c68d877e836b 0xb7445a8d2c86fb 0xece032801c85bb 0x1b1a093c411024d) (w 0x9444ee43cf87b2 0xffe68587f087b3 0x101e57b803f0e2d 0x14f43e485530f8d)))))))) (q (q (q (q (q (q (q (w 0x110601f85148877 0xa6414784ef04b1 0x72a221c3230526 0xc6c69782590532) (w 0x109c3bf4259863a 0xf1222bc37d10ae 0x378a22ec49512c6 0x1bcc3878d2f0636)) (q (w 0x1f3a0d5c1af0356 0x1ef4016406780ce 0x6440a58783038e 0xafc108402d8216) (w 0xb449141af8296 0x71e09485b10216 0x147c2d6823105c1 0x29e2118c51b0b66))) (q (q (w 0xafe18e831b1442 0x4c222fc0370f9d 0xdcc3f4413183e2 0xa1c14182e1074e) (w 0xdce0a48dd103e2 0x295c307841305dd 0xcc43438127026e 0xdcc3b187d10a16)) (q (w 0x1464358845f0446 0x16cc2fc851f0b5a 0x51409c810b0a36 0x16c433e808b0ba6) (w 0xe9a093c01d0252 0x17d209bc2870506 0x6443ad42838446 0x7422f81270506)))) (q (q (q (w 0x2f740458136824f 0x37440f885f50f7a 0x88c0a581490f06 0x146c2fc851f0b5a) (w 0x117c09485b10ba6 0x1d6a141c127003a 0x740938283005a 0x87c3cd402d88be)) (q (w 0x127429e83910a02 0x2dbc170801b01ba 0x16b40da810b097a 0x5140a4851f0d32) (w 0xb0429e401b856a 0x1d8c3fc849d076e 0x1a642d682b50036 0x524290867f0a3e))) (q (q (w 0x6d4065401b828a 0x6c084810b0296 0x197c016806508be 0xba44ce401b8a32) (w 0x6c2e9410981ca 0x2dca00dc1290b62 0xbec17c82f301da 0x1c8a076c18d0886)) (q (w 0x20f4076817904b2 0x6b40c6844305c6 0x209437f41278362 0x63409384430bee) (w 0xb400d80650362 0xb62d982548037 0x13440fd83830a36 0xe0a0a2c01b024f))))) (q (q (q (q (w 0x11bc182417999ba 0x5160a2814b036b 0xf2a0bcc2b502f1 0x6c0a28755024e) (w 0x8642de41278296 0x49e09386ce828b 0x49c10fc7a70039 0xb8c4a5859c824f)) (q (w 0x7260e483208507 0xa4c14c851d181d 0x6cc085818d0462 0x123c0984287856a) (w 0xa1e14382c1803a 0xbbe094885f19d5 0x42c1778ce10061 0x8c2177c46f0322))) (q (q (w 0x1dac26b8299019a 0x3bc094810b031a 0xbce0858129139e 0xa1c237843505de) (w 0xc042fa4287824e 0x42c0c882ef83e2 0x147c2d6801d0603 0xc860938287060b)) (q (w 0xc84125c10b0495 0x1592143c287003a 0x4e414c836306b6 0x4c400e85f10462) (w 0x1f4408584d1056a 0x147c2d6812910be 0x137468e80008643 0x8c2000c755086a)))) (q (q (q (w 0x18c06686d90532 0x4a442f87550216 0x10d423787d50002 0x176a000c51f126a) (w 0xc84000801d0602 0xa1c3e8851f0b5a 0x49c085801b031a 0x8c414c81ae8003)) (q (w 0xad4098801d0be2 0x147c2d680010216 0x96400e40cd824e 0x52c28a82ef0682) (w 0x4085818d0322 0x6be093851f0b5a 0x1dac3f287ef087d 0xbcc07781290b62))) (q (q (w 0xa1e0858129139e 0xa1a0a2c14504f1 0x92c00e428788de 0x3340d7828705e7) (w 0x2ac24c41af824e 0x9fc14c880f0db2 0x1464345814508de 0x34441d340ab80ee)) (q (w 0xb7c2cb81c90436 0x22c04281370566 0x2ac00e85e303e2 0x3342db85ad126a) (w 0x1f2c3e882110a3e 0x6c26e8001035e 0xb82000c1270216 0x16b408580691892)))))) (q (q (q (q (q (w 0x415a829b0a3e 0x42c23782f48037 0x11046ce401b8036 0x2ae46a879a80d3) (w 0x7a4066c44505bd 0x12f42d6807713d2 0x6c08581278a3e 0x9da00dc21f0002)) (q (w 0xc0c10c82790cf2 0x1a415a829b1756 0x52c00d8001031a 0x6e268851b0b66) (w 0x16b425e8b2d05c1 0x11141a640698a3e 0xad4034801b0536 0x6d428d80010536))) (q (q (w 0x24a00dc6cf0296 0x6c10f4093888a 0x1942c7801c8037 0x3ec034413788be) (w 0x6be14d803f0df2 0x13cc2d284fd0595 0x86410d8a490402 0x164435885ad0b3a)) (q (w 0x146428f8b99070a 0x742f181f10fae 0x4fc0a48717035e 0x13443aa87cb031a) (w 0x400d8137056a 0x2bdc01841378be2 0x42c01f846f0293 0x1c5c08585a1035f)))) (q (q (q (w 0x4dc00d8001027e 0xa6c118401b8d9e 0x4de15a82c10216 0x2534570828d131d) (w 0x6d60c6829b0886 0x248c28f85ad0601 0x6d400e81290b62 0x80600d810b0002)) (q (w 0x25340e582f70291 0xa6c22180ed03f6 0xc140a4c10b031a 0x6c00082010362) (w 0x8040a4801d0496 0x80600d80010362 0x16b411183010b79 0x117c032851f003a))) (q (q (w 0x6bc68c848a8423 0x409f8717060a 0xc20d7c01b0402 0x7ec3d581a9080e) (w 0x63414d84430292 0x8440d782f30216 0x6000801b0402 0x217c3c88db30731)) (q (w 0x1ba00dc1950252 0x150432b84e3056e 0x113422783c706b6 0x66c4ce878f08aa) (w 0x1a6428c865f0f22 0x1e64290867f0a3e 0x1e5c25e80e71b9a 0x3734097801b0002))))) (q (q (q (q (w 0x4e413180010f2e 0x197c1bc80e08037 0x1e64094885f0a32 0x174c00087910036) (w 0x1ed200dc1290b62 0xb1c064406f83e2 0xb7c04580850193 0x42c2a384bd05c2)) (q (w 0x740f8806f010b 0x428f85ad0036 0xcf415f83888037 0x6c0d986d1031a) (w 0x21200dc0010f22 0x428f85ad03e2 0x1e406482de810b 0x49c13d86d103d2))) (q (q (w 0x12f40348077008e 0x7414d810b0a8e 0x428f85ad010a 0x403780478036) (w 0xe7455a879e80d3 0x7a43da406f9652 0xa6c01f870f00de 0x3ec3798069003a)) (q (w 0x4023801b0f22 0x8640558b22807f 0xa6c13d827903d2 0x12f403b83e1003a) (w 0x24d43cb8047007e 0xfe00d80010a3e 0x7415381f10d4d 0x6cc0da810b0da2)))) (q (q (q (w 0x147c2d6801b007e 0x1e7a00dc0010f22 0x16b4066403f8316 0x11e00e81f10a3e) (w 0x13412480dd0459 0x41c0ca85f50b3a 0x315c0cc404d8202 0x13743a4818d009a)) (q (w 0x409485b10036 0x13c072830a809b 0x29ac1ba837907ce 0x1e4c0ca87c5133a) (w 0x6c26e87910e92 0x217c28c865f0f32 0x408081070252 0x1e7409580e880d3))) (q (q (w 0x21c36880e50246 0x1e4c0348199043a 0x6c26e87910e92 0x4a42d885190cbe) (w 0x3ec3798101020e 0x136026801d0002 0x21c0cc804f14d5 0x151c1bc822e809f)) (q (w 0x6c26e8791009a 0x217c28c865f0f32 0x6ea00dc0010252 0xc46758ce318ae) (w 0x6cc19e810b0da2 0x1e64094885f0036 0x6e0008791031a 0x16b400d829b037d))))))) (q (q (q (q (q (q (w 0x42c25e80770a3e 0x63408584bd07f6 0x16b4353404d8002 0x11c36840698a3e) (w 0xe2419e82590216 0x63400d804d0366 0x72a000c0010f22 0xa640fd898705a2)) (q (w 0x7436880bf1086 0x12f42da8d4f00ee 0x6e09485b10216 0x319c37b80fd0441) (w 0x11e2a386150f06 0xb840f48cdd04f9 0x16cc28f85ad056a 0x13625e80770a36))) (q (q (w 0x32a037c5b5003a 0x4fc3f380798e12 0x5b421a85470272 0x216037818d0002) (w 0x1be00d810b00dd 0x214037861502a1 0x8d200dc01b0216 0x1be1978009001e)) (q (w 0x18c204837d0da1 0x42c00087990062 0x1612031c12910be 0x10b4259888b06a2) (w 0x210c245829308ba 0x4c4171801d0462 0x153c03182b516de 0x146c303810b0002)))) (q (q (q (w 0x21e2f4878e810b 0x210c0c8814b1b21 0x4c4171801d0be2 0x181c042808716de) (w 0x4a428d885f139e 0x122a042c01b0216 0x22e0428001019e 0x4dc055c38b010d)) (q (w 0x21608580850116 0x7c437981890f39 0x32620480308117 0x336085800106fa) (w 0x34bc17883a507f1 0x11b41a989931162 0x125c249895b078a 0x11b44c940dd831a))) (q (q (w 0xf1c310845d096a 0x33406e84090806 0x42c000818d03f6 0x38600d8129139e) (w 0x33452d83010b6d 0x181c031810b031a 0x38400e40cd8a36 0x2602070c01b019a)) (q (w 0x18cc1dc84491656 0x72c25887df042a 0x7ec19f8323129a 0x406780610536) (w 0x3f609c87e681d3 0x7bc52d89930b6e 0x38403080e9003a 0x6c0858001031a))))) (q (q (q (q (w 0x106c3df40e1810a 0x1dc2db851518ce 0x18cc01c80bf00a6 0xb8c16881cb130e) (w 0x44218299176e 0x11bc0fd80e10216 0x6ac36840e9810a 0x34bc3ae8382820f)) (q (w 0x1b02091cd310636 0x1d1c04083c90db6 0x11542db87ef0c2e 0x52c137848d068e) (w 0x25746598caf08ba 0x273c2d8810b031a 0x147c49a81290cb6 0x1aa4012827c824f))) (q (q (w 0x51436e85bd0432 0x48c28a85b700ee 0x11bc0748107024e 0x6c085800103f6) (w 0x1efa012c0e1010a 0xa7a042c10b0192 0x4a42d880e10216 0x16dc20a8d9081d3)) (q (w 0x634074808514b6 0x217c070810b0002 0x72074c129139e 0x2f2a012c0e9004a) (w 0x9ec10c814b00ee 0xa1410486331966 0x41c191894d0396 0x42c0c6829b03f6)))) (q (q (q (w 0x6c01281ef01c2 0xc043c740e98002 0x16dc4e78607082a 0x7452d81290a36) (w 0x38401281ef01d2 0x6c0858001031a 0x10c368401b80de 0x2fc48b8556804b)) (q (w 0x12f436880770532 0x4a42d8810b1a9e 0x3f42a340e18036 0x1e2074c0010216) (w 0x10d40858991009a 0x3a407081290b62 0xa640b9863a809b 0x1e62d986071086))) (q (q (w 0xf1c03c89ad08b9 0x124c24a840914c6 0x1e609489cf0a36 0x222422b82990241) (w 0xcc0138b3481c3 0x3742f5828f122e 0x3844c98d2f096a 0x1154235846d0652)) (q (w 0x634026806300f2 0x87c026c01b0002 0x136026801d019a 0x10241bf8a170801) (w 0x18e249849508ba 0x258c287815b09cd 0x6c000804d08da 0x87c14d812080f3)))))) (q (q (q (q (q (w 0x40268061019e 0x33c21c40cd80f2 0x18403c80cd1326 0x136000818d009a) (w 0x1e6437982210f39 0x3074204804700f3 0x6343ac88450f7e 0x85a023c001009a)) (q (w 0x134023810b0c32 0x2023c1290b62 0x9400e4085810a 0x1af2066c799020e) (w 0xf3c18d8c3f1b16 0x37608c831d1a5e 0x741fe8a5b05dd 0x3a628d8607031a))) (q (q (w 0x49c0a585f108dd 0x33407480dd1966 0x634023810b010a 0x11e00d804d0002) (w 0x11c042c5150d9d 0x94413a40cd809a 0xa6417188db05be 0x71c62b40dd9086)) (q (w 0x181c0c680dd003a 0x42c2db80770a36 0x134023801b0a2a 0x196461140dd819a) (w 0x16dc06e89bd0102 0x11c28a80cd0216 0x11e026801b031a 0x2fdc1918d3f1551)))) (q (q (q (w 0x148c3e683c1054e 0x12f430c8d3c819b 0x3a60c8841481bb 0x7414d8145020d) (w 0x16dc03b80fd94b6 0x273c06e8cb301d2 0x1f3408580cd0252 0x134000801b031a)) (q (w 0x134042801b808e 0x1dc0f780fc810b 0x634042810b0b6e 0x6c28a80470002) (w 0x11b4225401b809a 0x52c09f87a10e26 0x11e195832d0272 0x20400e89670da9))) (q (q (w 0x2400980391246 0x16dc026c077001e 0x4a42d880470216 0x6000801b0f1a) (w 0x374200dc4550b01 0x11e3c882a91002 0xb82042c2b517f9 0x1b92066c2b508f2)) (q (w 0x79467084111776 0xd9c3cf40dd8ec2 0x11c22f40e98f1e 0x3741504047803a) (w 0x68a06ec12910b2 0x23ac03b80fd860e 0x1972083c51b0bf2 0x104c375412794fe))))) (q (q (q (q (w 0x2c22095c0010ade 0x47419186eb1222 0xb8452480f905c6 0xad4095801d03e2) (w 0x428d86070e5a 0x323c2cf81db0812 0x47600087350e7a 0xea44ce83b51b6d)) (q (w 0x1bfa095c40f0816 0xee01d862714fa 0xe0c10c824f045d 0x10d426884dd03f6) (w 0x16cc094885910be 0x7c4066412f8a36 0x6a09bc74b0263 0x6e489857b0ef2))) (q (q (w 0x4bc00e8131045d 0x216442f843509ba 0x47428d86070252 0x7466e825a825f) (w 0x134406681e903e2 0xad428d85b30c0e 0x47608e812f0f22 0x4be18e831b1b8d)) (q (w 0x201c11287070dd6 0x1464352874111ce 0x194400e413f8e86 0x1bac4f3829b054e) (w 0x217c4e7813f1ade 0x51600087350252 0xc8a0a4c1651a05 0x52e0fd829b0f56)))) (q (q (q (w 0x327c58e89cd0da1 0x181c094885f0262 0x288c46d415b8a36 0xe7415389cd0646) (w 0x2e6c0ad85690d42 0x58436981a282b7 0x146c303815b026e 0x52c00e82d906b6)) (q (w 0x13440a281490916 0x740a5848a826f 0x146c30380cd03e2 0x4740a281370f22) (w 0x4de6478720823b 0x21420a4c0010e6a 0x1dca0adcd231a0a 0x36cc15c41658136))) (q (q (w 0x181c098878e82db 0x280436e418d8a36 0x1a344f38a970636 0x5943bc80dd0b02) (w 0x216442f80cd03d2 0x5b428d86070252 0x4c206ec11d0292 0x5b40c8c51b0c0e)) (q (w 0x5b406e801c82db 0xe6206ec11d0292 0x207c03b841f0692 0x43407f8105034a) (w 0x17a42b083e901f2 0x1d543dd83cd147e 0x52406e87cb0f22 0x217c4e7865b0d32))))))))) (q (q (q (q (q (q (q (q (w 0x37608e81290a3e 0x1b2c2a48c8d0e0d 0xeac32d85b30d62 0x4a428d8519027e) (w 0x1cb439987430e42 0x5cc1d741498002 0x181c14d814b0646 0x13440ad851b0b66)) (q (w 0x278c0f141498292 0x1e443dd83cd0be2 0x47406e81490e6a 0x323c3bd40dd8002) (w 0x68453d8878823b 0x2bdc20881268293 0x68407c8686824f 0xa9c4e6812082b7))) (q (q (w 0x169a0b6cb9b0baa 0xec4439841105ba 0x10ea0cac80b02e7 0x28720cdc2b51882) (w 0x39c1e841a99a0a 0x28142a08ceb081e 0x167c4ce88bb00f6 0x1c9c396873d056a)) (q (w 0x4a442c885f0e6e 0x148433f851f0d32 0x24542c3862480f7 0x39c13541ab829e) (w 0x103c0b8837706ca 0x36cc4018ceb133a 0x217c3c987990f8a 0x24d4246812910b2)))) (q (q (q (w 0x28040d140e78a3e 0xea42f8813902e3 0xea0d7c12910be 0x6bc0818d6f029e) (w 0x1ec0738085003a 0x4a44e7845f0002 0x1ee06e851b0b66 0x19445e89030039)) (q (w 0x37403d851f126a 0x7414d869080f7 0x409f873481cf 0xa6c5538322827f) (w 0x3e40a4878e835f 0x175c0778561003a 0x273c22f879d19c6 0x6ce09f82a90252))) (q (q (w 0x7a414d83d9035d 0x6cc04280cd003a 0x16cc303845f027e 0x379c58840858a36) (w 0x4fe14d8323188a 0xad409f8bfd0039 0x94a09fc0010e5a 0x6ce14d81af129a)) (q (w 0x4fc0d985d70039 0x2145bd851b0b66 0x21603d80dd08be 0x47206ec1fb1075) (w 0x11bc3a0411d8002 0x21439a811d027f 0xa9c049411d8002 0x1cd426983ab0d96))))) (q (q (q (q (w 0x11bc3a084110e82 0x2140008735023a 0x3bc5a287788127 0x47609489cf0ef6) (w 0x4341f187450b51 0x10046d9839f020a 0xec4077848d0672 0x1a944e784110ef6)) (q (w 0x26c428f89350a32 0x47400e812910b2 0x164c095411d8126 0x1464345885f09ba) (w 0x4ae09488590752 0x6c2b38b9b0cb9 0x1154095872310e6 0x4746d787f7133a))) (q (q (w 0x4a442c8093010a 0x3140ac80308037 0x19c467487790162 0x8ec53e81650cde) (w 0x7437c81e9093e 0x30dc10288b70c9a 0x1f5440787d713de 0x6c3e587550fa2)) (q (w 0x217c4e7868b126a 0x137409485190a3e 0x78a00dc093010a 0x2e740e4810d02a6) (w 0x13740f889030e8a 0x147c49a851b0c0e 0x214237801a8163 0xa1419c81fc8037)))) (q (q (q (w 0x11bc11d81b3024e 0x47628c86a5086a 0x136c20083e3077d 0x341433781270bca) (w 0x74481849b093e 0x11bc26e8d6f023a 0x24d409489cf086a 0x4a442c816d0a3e)) (q (w 0x21f4102411d88de 0x474049412b81b6 0x1d5a08ec0850036 0x126c0e48d05002e) (w 0x7c43a28903173a 0xa1453f81b3003a 0x181c49a82050df2 0x4a428d851f139e))) (q (q (w 0x137408e87910faa 0x21400d846f0126 0x240c24d81a8823b 0x1a4a0a9c01d1a46) (w 0x54a0acc2850a96 0x4a442c81590366 0x1be20acc51f126a 0x54c0d98205050a)) (q (w 0x273c49a81590faa 0x11bc08e81290a3e 0x6e04980850036 0xb9442486c303a5) (w 0x267427f84cf0ada 0x1d0c2c5859f1362 0x1cdc393873d0e82 0x1ac4345812910b2)))))) (q (q (q (q (q (w 0x55c4da40938a32 0x4a44e7877b18de 0x2e6c313411d88aa 0x1de41d4891318e6) (w 0x24c48a83b1023a 0x117c000812910b2 0x24e042846f0036 0x24c08ec46f0329)) (q (w 0x25c07e4093810a 0x1e4448a89130eae 0x14dc11186d91b4e 0x1e4403287d7003a) (w 0x117c00080930e6a 0x7c408340658036 0x1cd207ec01d0127 0x4fa0acc0010552))) (q (q (w 0x1cdc21a81970822 0x1a0c3a0413f8002 0x13341d586cb191a 0x4fc3998aef0d46) (w 0x1d0c094865b10b2 0x337a09fc0010e5a 0x45434382850636 0xc740ab81a101f2)) (q (w 0x6d60eb831e8353 0xa9c489832305a2 0x11bc0b681a90baa 0x4fc48a812910b2) (w 0x21400d806502b2 0x1dc43448c6282db 0xc74142831b19be 0xa9c41580fc8353)))) (q (q (q (w 0x216407481a9083a 0x3a60ac845f0252 0x10443d980af0e45 0x196c2d986b103ca) (w 0x146c28c87d309b6 0x117c0748a970252 0x11bc074c159027e 0x21400d806502da)) (q (w 0x19620881968037 0x47209fc31108a5 0x267422a807b0892 0xcb43d8812910b2) (w 0x1ee00d87a50656 0x4765488157064d 0x2dec389831d0bcd 0x4743d080e9015e))) (q (q (w 0x146432d85b30d62 0x117c3dc81290a36 0xe403d808509f6 0xcac19a87310f1a) (w 0xcb419b800f0026 0x400d832f0012 0x1ee23384728037 0x1b2404182891745)) (q (w 0x23ec4c740858e3e 0x864111801d0536 0x47620b81fe81d3 0x29120b6c3ad059d) (w 0x146c2fc81071bbe 0x1e64548078832f 0x6a63f882050df9 0x6fe5b38a5b0b39))))) (q (q (q (q (w 0x71e21580410925 0x6340e5c13902fd 0x3fc04341d38146 0x99c66540878de6) (w 0x363444486cb0d36 0x1d0426187310de2 0x216c2d780010e7a 0x1cf43a18b951052)) (q (w 0x86439f41db8002 0x740fd825b0246 0x33fc61b81e90936 0x76c39986f11b1a) (w 0x1d045ca84c31052 0x4396873d0e86 0x7964a484f283b7 0x7f63cc8c550f39))) (q (q (w 0x53c0ffca7d19d1 0x7f4100ca7f003a 0x84628f893500f2 0x7fe0a78a7f03fd) (w 0x130c2bf82050d8d 0xfa40c342158666 0xeb401884890f02 0x1fdc3ff86e501fe)) (q (w 0x115410a87030fca 0x48422e834704fe 0x3840ff895d195e 0x217c078843509ba) (w 0x1ac43458129139e 0x3152070c1db0a32 0x7a0c3c51f126a 0x16740e480ad021a)))) (q (q (q (w 0x1b843a289030732 0x181c0f88b9d1b26 0x61c02186e4803f 0x4a442f851b003e) (w 0x72200fc51f126a 0x1d144818031021a 0x7c1be8409015b 0x38400e81f1173a)) (q (w 0x24d428d860709ba 0x76c24582110a3e 0x61e2a98a3e81c3 0xbb424c8bfb0bfd) (w 0x7fe28c868b0986 0x1f8a108c0770d79 0x594087801101d6 0x48c0fc8ce9159e))) (q (q (w 0x8ec0fd8d2f14fa 0x48e261833281d7 0xeb407f83550729 0x1fdc37287030f8e) (w 0x59465783470246 0x12fc25481e903e6 0x54a091c48d0972 0x76c0f9c51f126a)) (q (w 0xe452784f483f3 0x3c009832b066a 0x1bf210bc32f0012 0x41c3f887ed03fe) (w 0x10a437841ff83e2 0xe7424a8497070e 0x1d0439d84c31b8a 0xeb4482421b8e7a))))))) (q (q (q (q (q (q (w 0x199c32e821d8986 0x29f401d801510d6 0x65a00ac119029e 0x5400e81fd03e2) (w 0x5653f851f126a 0xee000821b1112 0x1fdc3ff8ba50dc9 0xa6400e4119842a)) (q (w 0x9fc08c81ff032f 0x1e40d480f10242 0x14643458129139e 0xee01d80010436) (w 0x4940ba80550179 0x26c3ac8299021e 0x15659f8843176a 0x1fc43f981870f81))) (q (q (w 0x66c3ce40bd8f2e 0x40c05e849d19b6 0x277c228864c817b 0x89c36f89ef075a) (w 0x1f643f887ed0fe6 0x5b43e440f18d16 0xe7416441258dce 0x49427f89050486)) (q (w 0x1464358868b0986 0x2bc59e871e830f 0x1e643e187f90c4e 0x5b4372403d807a) (w 0x3c401e81870f8e 0x4a432d8a7d00aa 0x1464358851b0b66 0x410d851f126a)))) (q (q (q (w 0x41c1138c3680ab 0x15400e81fd03e2 0x147c34c8935017a 0x156000821b0076) (w 0x210c04d8a951551 0xc7459e8b20817b 0x32bc08c8acf04fe 0x86c01d868b017a)) (q (w 0x15428c81a90002 0x6a407e8129139e 0x410d8129139e 0x22c201dc05500f2) (w 0x125c249838706a6 0x5e202ac42b05f6 0x740fd846f0946 0x2c2205ec457037e))) (q (q (w 0x7ec58883230526 0x1c1c42281bf003a 0x2f439987430a92 0x317432d872d08de) (w 0x1ac428d85b30e86 0x2f6000873d0a32 0x11b446d842d07c9 0x12cc445845d078a)) (q (w 0x3c622b81fb0a9e 0x3f63688a3d1041 0x3c400e81f1019a 0x2f422b851b0c0e) (w 0x26c2b140f188de 0xe0427a4119908a 0x7944458495071a 0x4640e3808704aa))))) (q (q (q (q (w 0x4a44e780bd0476 0x1344078851b0b66 0xbec437858482db 0x136404381798856) (w 0x273c4228c71159e 0x3343cc80250252 0x2f40b6801d03e2 0x11bc078851b0c0e)) (q (w 0x30740174025842e 0x1c1c1b8840907d6 0x2c2422e849310c6 0xc8c569845505c6) (w 0x2e9413f828b125e 0x1cf439387370d96 0x1154266402f8dd6 0xbc422885708ae))) (q (q (w 0x1cb43a1873b00aa 0x4a432d85c30002 0x21e01285190d62 0x115407c80c90925) (w 0x3f400e892f0292 0x2f63cc879f0f2e 0xfb2059c46d0165 0x124c24a8421094a)) (q (w 0xe6403b88f68193 0x324235888b073a 0x33400e81e9029e 0x181c094885f0322) (w 0x21c22b80bd0a36 0x11bc01285190d62 0x1e7c4978796817b 0x9428c86b10f32)))) (q (q (q (w 0x2cfa064c85708aa 0x11ba078c11914aa 0x324078801d0322 0x31c456784d902f2) (w 0x32605e8087108a 0x1b441b083ad0729 0x3c63cc878f0f2e 0x1ce418e839d031d)) (q (w 0x1f0208ccd270636 0xf4a0a4c71d0e52 0xedc25c84ff098a 0x4640a4849d024a) (w 0x14ec00e81c303da 0x64415a80cd0206 0x1ac428d85b30c0e 0x147c34c89350a32))) (q (q (w 0x2f406480f1010e 0x4a442f85210cfe 0x4943fc40bd804a 0x2f605e846e8193) (w 0x1bf2078c30908b9 0x1bc2081c7f101b6 0x37614d894d01ba 0x167413f88ef00bd)) (q (w 0x7bc06e801d14b6 0x376000812910be 0x329430380db00f9 0x7413f859d0a36) (w 0x18405987af0242 0xfd459d407d83de 0x1e5404f849306f6 0x12c410488db04f6)))))) (q (q (q (q (q (w 0x8ec02f83230776 0xa6c0d781b303f6 0x1f40f9405f83de 0x184378407d80be) (w 0x1f3437840db8002 0x36c39980af0e0e 0x146432d85b30d62 0x1d0439d81290a36)) (q (w 0x2be000872d0e86 0xffc17680e90de5 0x9a40d280f905be 0x10c42ce88fd00ee) (w 0x2cc00e812104fe 0x146c30380610f5e 0x199427040b3815e 0x36e3c787970eee))) (q (q (w 0xcec1ae83c904b9 0x50c2bb869508e6 0x41c3f9871d0f82 0x7c461b84c901b6) (w 0x11540d9801d1456 0x145c43d82850f9a 0x146c2d981290cb6 0x147c49a85190d62)) (q (w 0x40a059c0b3015e 0x181c0f8808b020e 0x8fc0de408b8a36 0x22c074c01d0366) (w 0xe1a045c0af0166 0x148c42e80cf159e 0x74a059c001015f 0x11bc00e84550082)))) (q (q (q (w 0x17c42e80cf03de 0xf2434f40418166 0x1a5415685e10912 0x1c743e08149093e) (w 0x24c0c889030fe6 0x16cc358893501b6 0x146428f865b003a 0x115409481b30a36)) (q (w 0x148c42e80cf16f6 0x1062b580410166 0x7202fc2390039 0x27c00e40b383ea) (w 0x33e1318240813f 0x72081c2370039 0x27400e41078526 0x26e04d801c813b))) (q (q (w 0x72052c2630149 0xa5400e411984e6 0x496147801c8243 0x1db20a1c6a90039) (w 0x98c4f0414984c6 0x5e651d801c82db 0x720c3c9ff0039 0x156400e418f8aea)) (q (w 0x66e2ad801c8323 0x720d4ca7d0039 0x270400e41bd952a 0x796319801c83a7) (w 0x720f6cac30039 0x1ab400e41ef8c46 0x7d6556801c83e7 0x720ffc6dd0039))))) (q (q (q (q (w 0x1bec00e4215951a 0x88659f801c843f 0x72112cba70039 0x2da400e422796e2) (w 0x8be1318940845b 0x72118c7eb0039 0x33cc00e42359756 0x8e61318768846f)) (q (w 0x7211fc2630c35 0x2ed400e424191e2 0x91e123801c8487 0x72127c74f0039) (w 0x1ea400e42559a5e 0x96e5aa801c84b3 0x334a12ec98f0039 0x2a4c00e426784c6))) (q (q (w 0x9be420801c84d7 0x72139c2910039 0x207400e4275930e 0x9e667e801c84ef) (w 0x7213dc9e90039 0x11400e427d9592 0xa1e666801c808b 0x72144c8530039)) (q (w 0x38c00e417b82f6 0x16602c801c81c7 0x28a145cdc90039 0x34ec00e40a384c6) (w 0x8ee11d801c851b 0x72147cabb0039 0x51c00e429190ce 0xa4e325801c828f)))) (q (q (q (w 0x7205fc0bf0039 0x29ec00e420d841a 0x5ae0b5801c852b 0x720fdc1fb0039) (w 0x98c69142998b76 0x11e13180468537 0x720d7c1af0039 0x6ac00e416582ca)) (q (w 0x3b6076801c8357 0x720a5c14b0039 0x6cc00e429f8886 0x53e0a7801c8367) (w 0x72075c0eb0039 0x98c0fc41238246 0x7601e801c83f3 0xd0a01ec26302a5))) (q (q (w 0x1d0a0a9c009001e 0xd2c14f42638316 0x147c41e893505c6 0x439a87410e7a) (w 0xb4446642a18036 0x40978a2f0c8a 0x13f451388da8553 0xe5403d8645073a)) (q (w 0x4bc1ad8707145e 0x1bc400087430552 0x146409486b110be 0x439a82a10e82) (w 0xba407b407b8036 0x2e7426384c501ca 0x7c461b808f1492 0x12c37582fb053e)))))))) (q (q (q (q (q (q (w 0x33ac4018d6f1336 0x15ac39b8727191e 0x181c28c86b10cbe 0x147c49a887f0a36) (w 0x1cf439a812910be 0x4396846f0e86 0x514025c07b0036 0x52c000872d0162)) (q (w 0x61a025c07b0096 0x11ca03dc0e704be 0x292c072824d05d2 0x1d1452b84c90996) (w 0x88c6e88c371206 0x3bc063810d00f6 0x1cdc39387430802 0x17e428c86b10e76))) (q (q (w 0x24d443f851b0b66 0x1044396804b0a3e 0xa8400087350e82 0xa7c4a58dd080f7) (w 0x1ec6b786eb05f6 0x146c28f85f910fe 0x1cb439a804b0e76 0x1e62025c01b0002)) (q (w 0x1d243c8879d007e 0xc40888af6807f 0x69407c80d502f2 0x1ee1cc80770346) (w 0x3f430380cd003d 0x33a200fc1f10a36 0x59404d806f158a 0x49c57e40b184f2)))) (q (q (q (w 0x21ac3ab86270cba 0x31e4898a7f139a 0x24d45ce80cd0159 0x146c28f80790c0e) (w 0x2c40638af703e2 0x2b626e804b1226 0x1bc094885f00f5 0x2b400f87790476)) (q (w 0x91a00fc4dd0096 0x14c40ba82090636 0x90c13c81650136 0x60a056c23b03f6) (w 0x724086808f05de 0x24d43a28903094e 0x181c0f88b9d0a3e 0x181c098808f8a36))) (q (q (w 0x54c13e40e58a36 0xe6403d80770012 0x39411d80ad0ef2 0x217c26e804b007e) (w 0x7e00d801f0252 0x21aa03dc23b0161 0x232c5d887531ba6 0x3640e040b19ac2)) (q (w 0x2e6c27681a108a6 0x236c0b2890b02ae 0x6cc1918209085e 0xfbc11b823b035e) (w 0x5840ab81b481cf 0x244c0d281a1012e 0xa7207bc2a7129a 0xc8c17180f701f2))))) (q (q (q (q (w 0x314a07bc04b054e 0x3f6094885f011e 0x3f4093c08f0f21 0x122c07381f101ee) (w 0x7c26e804b00de 0x147c49a803c81cf 0xf6073804b015a 0x2a6c1bd847701e5)) (q (w 0x5f4039809f0786 0x954104842f041a 0xc8c4a688db02a6 0x8dc11d81af0366) (w 0x394629407387de 0x1e42079c12910be 0xf403980f301ca 0x7c26e804b01ce))) (q (q (w 0xe0c016883e803f 0x1bc25182010a36 0x7ec0a5807b08de 0xb6025801b003e) (w 0x694379811110f1 0x33ac03b8d6f0346 0x23a01ec7910f32 0x146c303803d019a)) (q (w 0x4a442f851f10fe 0x29a453c407383e2 0x11bc251894d019a 0x13740f88073054e) (w 0x31c428d86070536 0x1ce025801f005a 0x11bc0668c530f21 0x217c28d860703e2)))) (q (q (q (w 0x7c025802d0252 0xc6c53c402d80e6 0x230c1814073859a 0x1cc15a851b0b66) (w 0x2a425b81dc80e7 0x1eec0668c411996 0x1cc3c887d10db2 0x4a4303869910be)) (q (w 0x1de4268851b0a3e 0x52c08b80ad08de 0x12c00d823b03f6 0x682039c02d003e) (w 0x1e7c07c84590396 0x181c0c681310156 0x49a03dc46f0a36 0x12c3c881f1019a))) (q (q (w 0x1cc28d860709ba 0x7c016807300f6 0x26c6a0401f8096 0x31c17e402d832e) (w 0x26c298894d037a 0x2e2a039c0e9032e 0x217c00a8399064a 0x3a403987790252)) (q (w 0x6c025801f0766 0x2e2c0d48b88802b 0xf40d5846e80e7 0x4a40d9887f10be) (w 0x12c00a81170a3e 0x94c0164015803e 0x26c298894d037a 0x62c3e1402d832e)))))) (q (q (q (w 0x3243bc8dd30ea2 0xecc22f82d5005a 0x12c00f80e9002a 0xc7434b402d8036) (w 0x35452a811502ea 0x90c04d8531034a 0x24cc00e407b8376 0x764f381a904fe)) (q (w 0x31f45c5892f1925 0x1ec0648779003a 0x117c074802d022e 0x1464358868b0766) (w 0x1484450851b0b66 0x6c00f804b002a 0x21fc049803c802b 0x147c025812910be))) (q (w 0x7600f845f002a 0xc8c26f8ded15e9 0x7600f801d054e 0x12c00d8093007d) (w 0x6e00f845f002a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,15033909294),(13,136355549806778),(14,1117015867588558993),(15,15772418234),(18,1121528264383013050),(23,517275725750593207055911163714714525851678),(24,720918),(25,8301953654364767748129),(27,15704342625),(28,94018043199622),(29,9150666053128468054202),(32,1121528813467484346),(33,7583686673),(34,581890458266155952502844833838),(35,747786514153796243819200249903),(37,15033909406),(38,10552415829133376012303),(39,100955857984391784306040843),(41,131956496031856),(42,1121520012877832222),(43,111611974221965),(44,1116995521522630702),(47,129205167022126),(48,1085491219952844953),(49,12618653934037726093456),(50,37783396488488339032981536),(51,128657893703713),(52,11811471382),(53,409868250168680467),(54,101716369547403),(55,1925315),(56,170427658133526),(57,393712085986813761698077720609),(60,1117024661466710074),(62,74962293205220157346496671),(66,11142914370202709123100),(67,9187559536326004392094),(68,6936831699963037726547882750959626),(69,9150670556728095424698),(70,157232310509575),(73,87418355540015),(74,25840670990362),(76,842266599142613106),(77,87420906364974),(78,87420772114478),(79,87420772081710),(81,716157013348974639),(82,711647365468045359),(87,9187564039925631533086),(88,4543799541135549255702529100750928),(89,92919940833326),(90,1058448727105191982),(91,7342497225312351914061631659786246),(92,85215305531423),(93,132506923581613),(94,1121528263711670458),(95,79724123570222),(96,64080743203950997387051153),(101,4206262991466086522902),(103,1053936882281431087),(104,1712142),(109,856725237389548779122318589999),(110,72846451614912632535105657),(111,1080992561147805795),(112,74962256311732011605180602),(113,9150427327159079993390),(114,87418288431151),(117,594282251550901615966958067758),(118,9187487380314869981208),(119,188024609316886),(120,940906973708019533340325322859),(129,102815813951534),(131,11879653422),(132,479138344104275398406549013151618129018886),(137,10604445847),(139,16711491630),(140,97318255845422),(141,1747451636638908488),(142,8121114649),(143,87421376118918),(144,97318121644078),(145,487341180702542583256113739391910881804334),(146,11879686190),(148,428),(149,8120557593),(154,13872514559911175585817),(155,72543814300094359056678942),(157,102815948431406),(158,11610996782),(159,986403780671529002),(161,93468622962734),(163,132506856153134),(164,1053958323831988271),(166,62125561339921),(167,120407194689582),(168,8043293875975055728662),(169,1597611),(172,1085496168090648672),(173,8080390061294441136160),(181,74961481332264697276071982),(182,1080965076914143279),(183,65893357062023359596052636),(184,183629113409616),(185,106394622792134997813501984),(189,1058448726903808046),(191,63228093358106),(192,68010047157495888950247560),(194,299611716231630588814611963930),(196,170432422789145),(197,4612231016111216541729),(199,842257802042695726),(200,7158147446950402867246),(201,20771641887985837167477294823094083610),(202,9150666047630439358496),(203,11879456814),(205,98967925874734),(207,563016481593237611),(212,87421443170350),(215,132502560956462),(217,132502426738734),(221,136899466502190),(223,1080950781651574814),(224,986382336437338246),(227,1121520012944941200),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,7158129427602614665262),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(237,9150666053678223802526),(239,557135889348186451694786314273),(241,671766),(242,101716235460654),(243,107214464712872),(245,183632468762698),(246,8670987648018592907310),(247,1058448727910498350),(249,102816216670254),(250,716152614697680912),(251,7181393934),(252,74962256311732011538006063),(253,15772000302),(254,13208985781437504897071),(255,98967925932078),(257,563012082338103325),(258,22952222745),(263,8302030238648714027038),(264,9597493265),(266,7158151939552833560622),(267,16108052675),(269,9150666053128467759134),(270,563016481458970641),(271,102816149733422),(272,87421241925678),(274,792726452680319022),(275,1022418831782789166),(276,10994520702001000833034),(277,13356005722548639457371),(278,66195846802871445372493870),(279,1053936882281472047),(280,87421510311982),(282,1058470171943985198),(284,8633918497493259206703),(285,129203287711790),(287,579414578187585191953046585391),(288,128104917188654),(289,87421510361134),(290,2028481148239134660655546336690182),(291,810742502202130478),(293,3154370586),(295,1058448728715903022),(298,11342651438),(299,166029410197518),(300,132506923261998),(301,1062978719843835950),(302,96768433127470),(304,16108069005),(305,47757034495803776601169950),(306,1117024659453141020),(307,1053962721878499375),(309,716157013416009774),(310,62476251402708055010567875211961892898),(311,6899793932026177134622),(313,1085466478256726062),(314,792726452881645614),(315,102816149610542),(317,1085458779393343534),(320,107212987293711),(321,3825590286),(322,16174620825),(323,1080993118353317934),(324,129205166784558),(325,129205704024110),(326,7158178967747667476526),(327,102815008645166),(328,842260550821765166),(329,1058448726299820078),(330,87421241843758),(331,9003069574291767058546),(332,107213055205422),(344,1099002567986659442),(349,7158178972145177116786),(350,102816350888050),(353,98968060182643),(354,15235440754),(359,7181394000),(361,8265123215509063139360),(362,9150666053127997685857),(363,1117012564556800088),(365,15235178610),(373,72543814029877281902821406),(412,206724829847640),(418,116561924391106),(423,63173790476715710720688274),(428,9150566928848098361368),(431,63228496027733),(436,1585335794821341216),(438,98968060395688),(439,792727002435403815),(446,1013430327178707089),(450,1751918948825358346),(451,1013431425616298014),(453,343),(455,93469629595694),(472,12987624852547017867296),(473,128657893621806),(476,120410819158130),(490,120410684416114),(491,14161436786),(493,14832787611),(494,1657386792527724592),(495,54408008319310177916690463),(503,16174686254),(505,136355885293748),(527,258938448241304237175224310355406605562163499878203398),(530,1121515617918664857),(534,16443482227),(537,1117016416606290072),(539,2535600812172542859629631346303002),(555,1121520016971808913),(557,4464630034776547672095),(559,15705309290),(560,5755947167478973341787),(567,2039922),(568,2147737614),(570,208915598835820),(581,2031731),(584,104580385368306145383096346),(593,2040035),(599,1013430877135847578),(601,1121520016837673154),(602,1013429226861772953),(606,17594266599438),(616,1859699),(621,53332488683552),(623,9150670556725410922668),(624,7181033486),(629,1080987065535692847),(636,9150666047626010165295),(642,107212048482320),(646,1008893188419813409),(648,720927),(649,50033282596895),(652,413),(653,432),(655,420),(656,416),(658,424),(659,58830046847058),(661,1585333595798110240),(664,12349218862),(665,116010557792371),(666,188024206614616),(669,203424281813093),(673,1288047087694594065),(674,8338914725095779025010),(675,17594266632214),(678,72544220132991775053922418),(686,136904298537113),(687,921139219441970303187357958226),(688,7718264920),(697,842266599142604915),(702,7718395942),(704,53332488618016),(705,1080930438875078768),(710,606222),(714,990912327095312498),(717,563013182924087338),(718,3221610510),(719,62128917250080),(726,3449143),(728,3514655),(730,25840670990358),(731,17044175241230),(737,3514649),(739,1080987620124197008),(745,157232310509594),(746,12987624806370683658272),(747,7718395951),(748,1558308699163549722),(751,3186987),(756,188024206614550),(759,67706487500997274711064609),(761,554651545608124637337055535137),(762,3154460686),(763,8855446048569004261409),(764,3547439),(765,111834788980406319745728562),(768,8855139800491848597592),(771,3547447),(773,102816753590396),(777,986391132329042035),(782,11142914404287569936431),(783,53332488683600),(786,8634062599486658658419),(787,1080944184179867760),(792,1013426478418247825),(795,15101239504),(796,9150684067525970772082),(797,70730462473201303583596658),(799,1085496717980950733),(802,16174743697),(804,16645005533),(809,1053962719663906930),(810,409845160357371918),(811,58830449360938),(813,3514715),(817,196820702347305),(819,1053922586415644778),(821,1917155),(826,1058448727440711795),(830,157232310509582),(831,3416427),(832,3481963),(835,8080367511959618453526),(838,12987489696179685031968),(839,8264843990136297103392),(841,16174940329),(844,3449203),(849,563003285842821152),(859,15100256337),(860,98416962257043),(862,7583440910),(871,2147737626),(881,9150666008039900545056),(887,684627416971264024),(901,648596970684858415),(909,1013430875457790097),(917,123155905986590),(919,1072090530546991801924535369734),(934,1657386792527863881),(939,1008886590141939808),(942,98967590625448),(946,87421510418578),(947,761192459732680849),(952,98967590600828),(955,1558304301117038618),(956,131956428898385),(959,1013431426891710658),(963,563008783400542234),(965,720921),(998,1085491218274820249),(1021,563003285641076761),(1022,208923115102324),(1025,183626025934922),(1031,1117015860474355808),(1033,3449209),(1041,1053962170175938590),(1043,8302025745496863629471),(1044,3481959),(1046,101716369547399),(1048,1058466323049701515),(1050,3547423),(1052,1013430325702254749),(1061,1288082821822488590),(1066,54408008319310177917214753),(1067,1121520017038917777),(1068,3514721),(1069,3481935),(1071,3514703),(1077,80273610948732),(1082,3481903),(1083,170428060811295),(1085,1085491220019953817),(1088,2810143),(1090,12765709912188456771610),(1092,1013430325701976209),(1095,986403780672577695),(1098,102815008759955),(1099,986391133402873998),(1100,842260551895662682),(1102,1013424279059447961),(1103,3383631),(1104,3416411),(1116,1121517817746890888),(1117,1053929181941620766),(1118,1053965465825337440),(1119,8265123215508995563547),(1125,123159933321309),(1127,131957301846188),(1132,94018915745931),(1135,9150670556724806910120),(1136,102816485294234),(1139,1116979576859156510),(1145,995394484165582994),(1146,990912328639144083),(1151,990912328639144095),(1155,14020088509751603503133),(1156,129207784136843),(1158,129207784038539),(1162,128657558593683),(1165,12765709907790410276893),(1171,986391134678106271),(1178,3449191),(1183,563012083009724464),(1186,1914056233065988110),(1196,87421510361227),(1198,136354543018136),(1202,1558330689396105290),(1204,120410617782426),(1206,123709823754385),(1215,71032767710572707816292511),(1225,711654513233231905),(1230,1585329197751697440),(1240,1585333595798052896),(1241,12349415569),(1243,183632065593358),(1249,1085497817425477809),(1250,563013732344275036),(1251,11812544649),(1253,1008926170479853643),(1254,87421443252359),(1255,3514711),(1276,68727597850716),(1280,22415532112),(1294,1058470171877130378),(1295,11812544665),(1296,11342651537),(1302,10551947454772330766350),(1303,711654512695975969),(1306,873796744135131270),(1312,7969934802677914607764),(1313,129204025663563),(1322,10201784459),(1325,86871082655759),(1331,12987070831177165439005),(1334,131957167767722),(1345,810742502202261534),(1347,1085496168627437740),(1352,1053962723422060682),(1356,8264857502583775559738),(1364,136351858360472),(1365,12322934006825852723217),(1370,563003285104230429),(1371,53199082445646305766228104),(1376,716157013348991110),(1383,123709689503900),(1396,1121530463204868265),(1401,9150269687976908865625),(1403,136354475475033),(1405,128657491198027),(1413,132506252288153),(1414,1085466478122352670),(1415,8892344068353730928655),(1418,1121528814071316649),(1419,1008921775722152029),(1421,1288055334098952214),(1422,183624951783441),(1423,1008893188419584033),(1436,136347764269161),(1451,124806650757288),(1456,842274295992426526),(1457,123157852962846),(1459,8855148803289835233310),(1461,123709555024025),(1466,1053941280395296874),(1468,247615513981974117185715691535),(1469,16712081577),(1474,67707889381477186628796509),(1475,1008905284121591904),(1477,702645114417979425),(1490,563012083009323025),(1531,132506252443793),(1541,123708548259985),(1543,1008893188419747873),(1548,96768164479022),(1550,10604445719),(1553,86871083286543),(1563,24025825327),(1567,1080962878159519856),(1569,594245071879327059109264850984),(1576,1612351895698735151),(1578,196820702470191),(1585,981883686357368922),(1592,16711491729),(1596,183624951537678),(1601,96768433111086),(1607,1080950778497736734),(1613,106394622792097607841488928),(1614,114856808354507320143347802),(1623,9150666048178987663504),(1626,54408192786752015330115617),(1627,86446239594516636052193327),(1630,136351992578168),(1645,1612355194770563179),(1652,8855495607955443761286),(1655,842260551895662620),(1658,104580717184511244448808986),(1663,13208985781435626176542),(1668,12766200861174904094746),(1675,616566986015657720641381187614),(1679,170432422813718),(1682,86447346399161059162128475),(1684,5387097863744825712655),(1685,109412398870107955571154991),(1692,109416642166208501696389150),(1696,96768432914478),(1697,1116979579207753758),(1712,66526963794000),(1714,183623408279583),(1716,8265127719112046247969),(1720,114856217986605282539479147),(1734,13208985781435625685022),(1741,8855495625552462184620),(1745,86871284777103),(1747,8855491120853322301482),(1771,111834272372451282633768990),(1772,8855148803294063091727),(1778,75264635254997320633229446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x217c58e80930da1 0x146c2fc80470252 0x117c00a804b003a 0x116406d401d803e) (w 0x2284049878f0f3e 0x12c00d81590a42 0x7c22f8015003a 0x6c2eb846e8037)) (q (w 0x5600f845f002a 0x76a00dcaf70c01 0x43a0801501ba 0x540208086803b) (w 0x38400a401d803a 0x7f40758078803f 0x7e4075402d802a 0xf600e801f002a))) (q (q (w 0x7ec6cd849b0245 0x257409489cf10be 0x39428f8935002a 0x24d400f802d007a) (w 0x1f400e84dd0a3e 0x9200ec01d002a 0x1bc00e80150082 0x74045803a803b)) (q (w 0x8743d8401f802a 0x24c14c81af0a0a 0x1cc43d687b70f72 0x7c00481530f1a) (w 0x5200fc001003a 0x54020801f017a 0xcd4078401f803e 0x4fc3d040258f62)))) (q (q (q (w 0x9414c82231a56 0xcac19687b10f72 0x439887ad0f1a 0x148433f85190d62) (w 0x5600a801d003e 0x1eb400a8093035d 0x7c0a9878d0e62 0x2ba000c001003a)) (q (w 0x140c62140158e62 0x7e04e81a4803b 0x1cc460583870e35 0xb62f486f6804b) (w 0xa1a01dc2ff0001 0x153201ec00109a2 0x2cc022824f06d6 0x2d5c0838c83045a))) (q (q (w 0xa1c02f8317062a 0x10601e803f8002 0x9ba023c3190001 0x20a466d404b835a) (w 0x12c51740798a4a 0x106400e404b8002 0x299c33182af120e 0x17ec2c183691362)) (q (w 0x197c03c87f901be 0x149441485190d62 0x12c64d851f0d32 0x117c1d9804704ca) (w 0x7602085190cbe 0x113a03cc1b101d9 0x115432b835b061e 0x146432f899d093a))))) (q (q (q (q (w 0x1bfa03dc0010432 0x1de41c981bb1096 0x37c38f8657156a 0x864023807b0ff2) (w 0x1e422f851b106a 0x7439580410766 0xe1434e407b8076 0x4e41e385470abe)) (q (w 0x195c1ad844f0892 0x13c24e845507ce 0x197c3b7859f133a 0x216c28d88350a32) (w 0x166c28f86990a4a 0x63c2998a9080fb 0x21e00088e10626 0x3ec61181bb0e09))) (q (q (w 0x1c6408081088117 0x13fc3a682030032 0x197c03e81c50092 0x1b8200cc5190d16) (w 0x3ec2a186ff0376 0x6642a3808b0032 0x1ec02380870272 0x1cac22f83b300f2)) (q (w 0x15ac020851b106a 0x1d0a00cc03b003a 0xc54000401d8b36 0x1ee11980008093) (w 0x203ec23d0001 0xaec000405f80be 0x23e0b480008117 0x2049c15d0001)))) (q (q (q (w 0x58c000409d82ce 0x2ae18680008153 0x2056c1550001 0xc4c00040af82be) (w 0x2f601d82288167 0x2063c13b0001 0xc5c00040c98206 0x35615e8000819b)) (q (w 0x206dc30f0001 0x226400040dd912a 0x3864bf800081bf 0x2072c1490001) (w 0x23d400040e7912e 0x26604c800081d3 0x2075c5730001 0xec54c40ed831e))) (q (q (w 0x3ce0f6800081e3 0x207bc1ef0001 0x20c400040fb83e6 0x40610f800081fb) (w 0x2081cb630001 0x16540004109845a 0x49e65e80008247 0x2097cb610001)) (q (w 0x33bc00041318c26 0x4fe11c80008277 0x20a2c23f0001 0x93c000414982de) (w 0x54e47f80008297 0x20aac60b0001 0x96c000415784b2 0x576133800082b3)))))) (q (q (q (q (q (w 0x20afc6750001 0x209c0004161911e 0x59641c800082c7 0x20b3c2970001) (w 0x114000416984ee 0x5be1438000808b 0x20bac2890001 0x38c000417982f6)) (q (w 0x5ee470800081c7 0x202cc0590001 0x249c000417d8516 0x61e14680008307) (w 0x20c6c28f0001 0x51c000418f8522 0x6ae1498000828f 0x1cba05ac0b50001))) (q (q (w 0xec05b41ad8076 0x60b580008077 0x1cd205bcc1d0979 0xf542a2416b85d6) (w 0x9d20d7c1870116 0x70c06541218242 0x146c21a810b035a 0x1d0403287428197)) (q (w 0x70400b80cb0e6e 0x10d41d884550246 0x3241d985190cbe 0x6423780410032) (w 0x19603b836e802f 0x40c065c4110a21 0x5aa071c0e30766 0x38c09c80930ba6)))) (q (q (q (w 0xb82071c51b106a 0x20d4085867d00ca 0x11bc07140658c0e 0x5e00c8041002e) (w 0x62a025c1770095 0x17dc58f87230e12 0x1041d980470096 0x5e00c846f002e)) (q (w 0x5e00b814702ae 0x65200cc04704c9 0x30740774041802e 0x12412a875c8097) (w 0x273c16a804b018e 0x38e00b805f0252 0x1432091c2db02dd 0x11c0668a2f0be6))) (q (q (w 0x38e071804102f6 0x5ae10c805f1b4d 0x15c4206826d08e9 0x21dc68f803105ce) (w 0x5ac05982ab0216 0x146430386a50d62 0x1f543aa87d70a36 0x5c07187d10e6a)) (q (w 0x5ae48480f281c7 0x1645ab82550095 0x5ac0fd81750092 0x98a025c129139e) (w 0x1f0a065c0cb0e4e 0x32c3b1873d030a 0x12c16a84110672 0x10409c85190d4a))))) (q (q (q (q (w 0x3da020c0e3002e 0x66425d807703d2 0x146c29288351052 0x4e41d9816b0936) (w 0x64a025c7d1101e 0x12c3eb843708b6 0x1f543e587550f76 0x4e402087d10e6a)) (q (w 0x3ca020c01701c6 0x128c025c16b01da 0x1ac01d40cb88de 0x2bec24e804f011a) (w 0x5bc3fc87c90fe6 0x217c28d883509a2 0xee29286810252 0x92408d85df0179))) (q (q (w 0x13fc49f84630e9a 0xda44ce804f0b36 0x20d43de87c30f82 0x1464345865f0a36) (w 0x10f2027c12910be 0x11641e6867d0726 0x196c01d804f0d46 0x5bc28d8129106a)) (q (w 0x5c23784d1026e 0x1e4081403b8082 0x10201dc0410076 0x11ba020c0170196) (w 0xe845bc403d807a 0xc42c685130692 0x1043e789cb059e 0x1f2c3aa87bb0216)))) (q (q (q (w 0x5c01d87d10e6a 0xee268804a802f 0x402020c157002d 0x2712025c3ef162a) (w 0x5a027c4ad0956 0x2d200bc041028e 0x10611d8045013e 0x104457b826b0001)) (q (w 0x7040c14001813a 0x39c00f83d7013e 0x1a1c22a80f9089a 0x274329800109b6) (w 0x122c00b809d0082 0x122c02083b28003 0x5c04e8001002e 0x75c02388548003))) (q (q (w 0x27c10a875703aa 0x53c12181a3122a 0x5c04e80410002 0x27c0ba40018916) (w 0x104057816b03a2 0x122c00b801f8476 0x43c0c3406b8002 0x197c0a3817280f3)) (q (w 0xecc000806b0a32 0x2c45c5406b80d6 0x27c0a380470ef2 0x90c0d1823100b2) (w 0x1ac000848b0082 0x5e40d54059802e 0x4ec3c380de811b 0x9ec00d40b18272))))))) (q (q (q (q (q (q (w 0x342405881a90056 0x232c09c81290cb6 0x19c04d81a5015a 0x1cc04d81a5011a) (w 0x16405680a9015e 0x600b806b0002 0x6a407882310ead 0x273c10286f901ba)) (q (w 0x5c00087d50252 0x52c35c80ea8003 0x274015c05f0082 0x24540c34041802e) (w 0x10400b809d010e 0x78a02cc00108de 0x2a4407383c701f2 0x10402c8003013e))) (q (q (w 0x4ca020c017013a 0x68400b40599bca 0x1ae209878a80cf 0x28d401680790165) (w 0x273c0c7806701f2 0x5c020806b0252 0xb2033c00108de 0x3e4237802d80d6)) (q (w 0x273c04f826b034e 0x5c000812900ce 0x2e142ec40678082 0x2a4056813901be) (w 0x4440164073815e 0x1cc4e7829501f2 0x10403381290cb6 0x5e000846f002e)))) (q (q (q (w 0x4141a4835f083d 0x217c32d810d01fe 0x22f40f182cf0a4e 0xf342b087cf0252) (w 0x1eec3aa87cb0076 0x15ac020801708de 0x66c11240018002 0xee42264017848e)) (q (w 0xb1411a404188d2 0x66c641406781fa 0x5ec03380450052 0x6ba014c05f016a) (w 0x81c12340458192 0x5ec09e8d41071e 0x1e61eb80b280e7 0x122c014866b008a))) (q (q (w 0x114c02e8072810f 0x26405981cf010e 0x122c014866b008a 0x5e0248016810f) (w 0x2f6043808d818e 0x5a460e84bd1a85 0x1dc08c838b0802 0xc54883c7017a)) (q (w 0x1e42458029010e 0xa404380031522 0x7439d40798916 0x1f242cd87c0803b) (w 0x174c0a08018810f 0x21c00e81290b62 0xec10c818700a6 0x306200cc0790002))))) (q (q (q (q (w 0x14e54388df0416 0x1e401d81470031 0x23403b867c8033 0xec09485b10436) (w 0x1e401d8019028e 0x79419140198002 0x3ec075408784ba 0x6600c8087810e)) (q (w 0x1dc04080bf0d91 0x54425e85470282 0x287c10d8047183a 0x31c024875d020e) (w 0x403c801900be 0x5c03b80b6811b 0x41c50f821b011a 0x31c00080490eba))) (q (q (w 0x208c2c6401780be 0xfbc029807708e2 0x1e402f80c7002e 0x5c09180b2802f) (w 0x19428d40538032 0x2640c880b30556 0x14c10d80b302f6 0x6600c80170002)) (q (w 0x90403b80d10a5d 0x2cc00c827300e6 0x1cf200bc01702f6 0x166c36f4019803a) (w 0x14e06d8016803b 0x74a01fc48b007d 0x2d5c29881071b46 0x5d40fd8049044e)))) (q (q (q (w 0x5c01f816b00be 0x56422389c2807f 0x19602f810909f6 0x42201fc157007d) (w 0x2a0a029c01700a6 0x14c08381250d9e 0x14e00b81390092 0x33d4039c6b7059d)) (q (w 0x196c367873b0e66 0x4e401f80530252 0x28200bc001002e 0x49402481ff000e) (w 0x19c0848197020e 0xfe02f848b0052 0x2434079403b8076 0xfc05a814b05b6))) (q (q (w 0x41c191403b8076 0x7ec024822716ae 0xfc01d816b00be 0x95409089928077) (w 0x11c02480450eba 0x18c4060403f819a 0x2cc1b682551326 0x104257846b007e)) (q (w 0xfe06680470092 0xe741cc80771831 0x217c19184330412 0x524094810704aa) (w 0x11c066803f159e 0x5c33580010092 0x18e201fc48b0076 0x18ec1ed86490156)))))) (q (q (q (q (q (w 0x77c0a1834e808b 0x16dc235877f00ee 0x86c4e7810b00c6 0x23c0a381390252) (w 0x1144c980db0092 0x5c000803b0916 0x3502022c03f0126 0x4946a04053832e)) (q (w 0x11c4c982550292 0x1dc06d804900a6 0x86c2d8810b033a 0x40a380450252) (w 0xfc09c803b002e 0x12408b875c802f 0x34e201dc017018e 0x21a01fc7331176))) (q (q (w 0xee00b846f0076 0x5c00080650079 0x1540178742807b 0x422b86cf0e76) (w 0x4a42e180170272 0x134401e85190d62 0x5c01e804b0076 0xfa017c4d10076)) (q (w 0x4e429286810d9e 0xec268802f02d6 0x1344017816b0096 0x5c237803b002e) (w 0xef445c8992805f 0x125c249877f06a6 0x25b44c9403b82ca 0x109c21584b30efe)))) (q (q (q (w 0x52201dc1650076 0x12408b80cd008e 0x400b802f0076 0x7d435e8626802f) (w 0x68c48a8077013e 0x274014809d029e 0x452017c0170916 0xee0d081a3013e)) (q (w 0x401780610ca6 0x5c04e848b0052 0x122c00f80168053 0x61c059401f8052) (w 0x27c657808b01ba 0x6340d18047159e 0x844313402f8486 0x6a411881a303ea))) (q (q (w 0xbc000403d81ba 0xbe014848b002e 0xbe017801f028d 0x37c33380730eed) (w 0x2a409c80010352 0x47a01fc017015e 0x3340cb8ab70046 0x2b3c657809b0442)) (q (w 0x1bbc579878a808b 0x196c01f804480a7 0x7c01480010252 0x5c01780a9015a) (w 0x5a000c01f028e 0x2740b5401f8056 0x400b84a3003e 0xa60668010803f))))) (q (q (q (q (w 0xf402481170076 0x12a015c0170002 0xae000802b003e 0x2dd461f822b0ee1) (w 0x1a0423780cd18c6 0x12408b81b30a4a 0x400f8017013a 0x1b3c3a040018056)) (q (w 0x7e0ab8146802f 0x21d452d81f104e1 0x34943e3402b8a4a 0x30c0f58ab6805f) (w 0x4a442f805706b6 0x98446780c28077 0xd4268803b09e2 0x1ec3ae807d0546))) (q (q (w 0xac03e8ce9008e 0x17d201dc0010432 0xec00cc0190122 0x2ada01dc2190002) (w 0x1400580a5138e 0xac03d80110546 0x401d80470432 0x2e10c80010032)) (q (w 0x666ec807f0039 0x2c00ec4d114d9 0xee6b8845e8057 0xf60cf84610f81) (w 0xfe3a0814d0dc9 0xf43f98b3918a1 0x1b8201fc03f007b 0x1cf46ec87c3145a)))) (q (q (q (w 0x16c40238265007e 0xfe29288290252 0x1d9c2fd803d005d 0x57415580d301ae) (w 0x33407580b306da 0x20a409485b1008e 0xf628f86990a4a 0xf4075815d007d)) (q (w 0xae00580010056 0x16201ecc1d00e1 0x25a4216803d084a 0x428f85ad01d2) (w 0x9a400c4005800a 0x30746eb847105c2 0x1a642d6855d1326 0x195438f40198a3e))) (q (q (w 0x2c5c01d8c9d1bb2 0x32dc00c8103181e 0x35c17c8c71000a 0xdb407282ab01a6) (w 0x11c06680eb0166 0x146435881290b62 0x4005802b003a 0x2e3fe84f2800b)) (q (w 0x345c27d839d136d 0x16742fa827f0432 0xb7c04882828033 0x147c2d6810b03e2) (w 0xb8c09a401d8002 0x2a0c5bd848a8057 0x1cea01dc4d10176 0x400e803b0bae)))))))) (q (q (q (q (q (q (q (w 0x1492002c049000a 0x2e4002401d928a 0x2c3c081403b8002 0x6658680191a2e) (w 0x6447380db0015 0x217c358803b0e86 0x1400081290a32 0x3632005c4d10092)) (q (w 0x33454181bf18e2 0xec0f885251052 0x2e000800b0092 0x7c4005857d0e75) (w 0x14aa005c0010076 0x16d40004019991e 0xf7410c8a428077 0x4bc01586ea807b))) (q (q (w 0x2c2c1074025804a 0x2e92015c10310f6 0xfe39e86cb16ce 0x11658d888101dd) (w 0x5b2025c0cd0bdd 0x115c4c9855d05f6 0x92c00040578002 0x318a002c0050272)) (q (w 0x1b5c0248a21019a 0x11c60740598dee 0x1f1c0c4805880bf 0x83c42b405983e2) (w 0x15402b8993159e 0x2c0028103002a 0xf439d400b808e 0xfc1d6801d072e)))) (q (q (q (w 0x1a2c094885f14b6 0x2d9c365873d0a32 0x1d0c28c86a5004a 0x2c3a080010206) (w 0x140154015800a 0x4743754015802a 0x140058741002a 0x2e0e680ea800b)) (q (w 0x68c0d080270e15 0xb0c0f080ce802b 0x68a00ec13f01d6 0x91421e4025812e) (w 0xe8c2b083cd08b2 0x1bb437b8705021a 0x273c035802d0d1a 0xae09488590cb6))) (q (q (w 0x1eec37c80ff0bd1 0xb609489cf0056 0xf6002815f0015 0xb5a005c8d90015) (w 0x4c4312403f95ee 0x16c075405582ba 0x31c437184f880af 0x3640248b170022)) (q (w 0x18e00080470342 0x11c031868f09d5 0x2ba2031c001000a 0x11ec1f883f709aa) (w 0x36402481530022 0x11c066863f0342 0x1fa402787ca80cb 0x122c032802d1196))))) (q (q (q (q (w 0x31406e84d100c6 0x1401e80cd008e 0xa9c5548322805b 0x1400580ea809f) (w 0x18e69484e08017 0x149c02380e5162d 0x57422f87bb079a 0x57429d802b0002)) (q (w 0x1a6400580c501ba 0x14000802d0a3e 0xc01280148017 0xe00280010016) (w 0x1dc40588a1d006d 0x7540ec81d703a2 0x2bc05480f1039a 0x2e0028003013a))) (q (q (w 0x1de40bf85810f75 0xb602480068057 0x27340158285019a 0x1eec03586f68057) (w 0x2c465802b02fe 0xc09c809d015a 0x1fec3814003800a 0x35a44fc87d50e46)) (q (w 0x44638803f15ee 0x37406c8049162e 0x33401e8047002a 0x68c013800102be) (w 0x2e00180050342 0x540248c710051 0x6843b28a55007e 0x7602b801c8053)))) (q (q (q (w 0x2c02a8029021e 0x140d081a30002 0x1c540dc86d68017 0x273437b402982fe) (w 0x1eec38a8029036e 0x2b4465817f01be 0xc0058139013a 0x7340594003800a)) (q (w 0x44401e801c8017 0x760d180dd0342 0xa637b811d0f8d 0x84c03a80d10185) (w 0xa8c638832312ba 0x44023815f00ee 0x9c01e80cd0092 0x1400181a10346))) (q (q (w 0xae00280010146 0x44ac8a35027d 0x140d081a3004e 0x1400080a30056) (w 0xac00e80008057 0x73450e401d800a 0xde054802b83a2 0x1400e809d015e)) (q (w 0x199c058886a807b 0x287201fc0af0152 0x2a40668c710eba 0x14024801d013a) (w 0x2214382405589a2 0x10243c580850dee 0x4a432d8acf0b8e 0x1a02bc51b0bf2)))))) (q (q (q (q (q (w 0x15c032cb7b019a 0x4e40008055007a 0x12400e80ad013a 0x1a02ac0050006) (w 0x19e02480cd18e2 0x2b409c80570001 0x27402a803f00ce 0x1940028003003a)) (q (w 0x740248055007e 0x27401b4055800a 0x124c2048534806f 0x273c014817f08aa) (w 0x27400181390252 0xa602a8005003a 0x3d409680cd1059 0x69401081810846))) (q (q (w 0x2b401e80218222 0x124002801d015e 0xfa01ec0030052 0xa4024803d0042) (w 0x7405780ad0006 0x162378003800a 0x2b0200ecc1d0075 0x9441174021804a)) (q (w 0x9604e81830346 0x27401280d50ec9 0x4ac3a040258002 0x14000801d0dd6) (w 0x19240b38020803b 0x404e81630146 0x4ac3ea40298006 0x2740ad403b8df2)))) (q (q (q (w 0x2bdc01d82d3003a 0xf60238001000a 0x68c52a80270289 0x9e00180010342) (w 0xb202ac39d02e1 0x6940118ab70546 0x11c65780cd012e 0x7c416f4023800a)) (q (w 0xb628f85ad01f2 0xb8c0168a010349 0x12400382a50646 0x2bc0298023019a) (w 0x149442d80550152 0x2b3c219839d0002 0xa600280470052 0x1c15284df0645))) (q (q (w 0xfc01180cd0092 0x9c04e8acf0152 0x8e00280470052 0x143200ec01d007a) (w 0x30a013c01d008e 0xd5c0068cb500ea 0x257431883450182 0x264c066837d000a)) (q (w 0xb6013801d008e 0x20a42d8819d19fd 0xb8c16f86030c0a 0xa8c55b832300ee) (w 0x126c0e88b57006a 0x3f409c80ab0562 0xb40b383b90082 0xdf40028c1d07e6))))) (q (q (q (q (w 0x11c0f88993019a 0x400e80270006 0xd41e08636806b 0x11c4c98049005a) (w 0x1a201ac027003a 0x7c402481490546 0x30740008993019a 0xd60238035003a)) (q (w 0x18ec23480490059 0x7400180471326 0x1ba2016c035004e 0xf046c686fd1236) (w 0x10cc0f8812b00b2 0x264c567802f014e 0x16b4089895d0066 0x1484450851f126a))) (q (q (w 0xb402381290b62 0x40138005006a 0x3842a24027803a 0x1d940d080d501b2) (w 0x232c00d402d813a 0xb4023800109f2 0x6e0028003004e 0x1a4c1ce861f0075)) (q (w 0xb44658001009e 0x2bdc0018027008e 0xea00dc01b000a 0x4002801b1716) (w 0x9c014801d008e 0x9c00180248037 0x1e2c1ac401b8036 0x42378af70076)))) (q (q (q (w 0x9c01180030036 0xfc4ac81448037 0x6c0018001139a 0x2564045800a803b) (w 0x3744e68003006e 0x10c3fb400b8036 0x9662a86e08047 0x1cd2013c0490019)) (q (w 0x5e00b85d30032 0x6c41689b3000d 0x440138ce88033 0x33402480191442) (w 0x42c02240118036 0xbc40818127170e 0x443228285019a 0x46002801b0002))) (q (q (w 0x6c51080490095 0xa2016c0930053 0x9a008c011008e 0x33400c81451442) (w 0x5c09c80198092 0x409485b110b2 0x44001801b000a 0x6c00c8000802f)) (q (w 0x5c01680110006 0x33415388de802f 0x440028017050a 0x31e436540118036) (w 0x197c41a889f0cfa 0x1cd200bc5d50cd2 0x11c2d885d50cfa 0x296c28c81290cbe))))))) (q (q (q (q (q (w 0x17c00280010022 0x3340a440118022 0x6c51080490033 0xa60088027808e) (w 0x5c39a88bf0129 0x4237802914b6 0x303c00880470006 0x60a008c029008e)) (q (w 0x37400181cd0116 0x6c04e81a10222 0x60c1eb8160802f 0x68c00b805b00ba) (w 0xa60088003013a 0x7401b89590055 0x7600d80dd139a 0x146b080230dc9))) (q (q (w 0x232c00e877909d6 0x4402380010052 0x117c05881448053 0x1914005806d02aa) (w 0x3340018001139a 0xe008801b0052 0x21642ea8049170d 0xc00280470252)) (q (w 0x6c0148285019a 0x12442a8b86800b 0xa140668003000a 0xe00d80470052) (w 0x6c4448061037d 0xf7a002c0010006 0x11ac06684b516d6 0x19f42db8139095e)))) (q (q (q (w 0x4a42d880050216 0x4023888914b6 0x1600d80030092 0xa1400c400b804e) (w 0x6c00180490f9a 0x6fc0004011800a 0x21200cc0110016 0x18742db8141008e)) (q (w 0x1428d85f914b6 0x6408580110002 0x12d452040058016 0x23cc066806d113a) (w 0x58c00b846b0efe 0x1406e80470092 0x12005c01b0006 0x1b92008c00b003a))) (q (q (w 0x428f8935004a 0xc0028011038e 0x132404440178036 0x30dc2fa840500a2) (w 0x273c42f82570736 0x102419c89350252 0x12d41b8851f1026 0x18740238acf0b8e)) (q (w 0x8c28d85f90016 0x1400881c7002e 0xe000801b0006 0xc00b80830001) (w 0x18c01b86668007 0x3340068007002a 0x1240008003050a 0x6c008800501ba))))) (q (q (q (q (w 0x2001c0090003 0x3c0004005865a 0x260098000800f 0xe2005c32b0001) (w 0x3600380030012 0x16da007c2170001 0x114c09c87310216 0x46000800b000a)) (q (w 0x4a42db85b10099 0x1cc422981390216 0x4e002800b0002 0x3c3d683611ac9) (w 0x1e84398812910be 0x1412007c0130002 0x1dc0408d41032e 0x3c0be87ad03ee))) (q (q (w 0x439880130f42 0x2006c00d0006 0x3340f3400f80de 0xfc01080491442) (w 0x4a442f8aab0a0a 0x1e84313800f0f5a 0x24000800d02c2 0x1c00580050006)) (q (w 0x4e424880308027 0x1414110824301f2 0x200c1ce83ad0f4a 0xd84167885f0cb6) (w 0x4c0be87ad0252 0x189c00681610f42 0x1c00480010006 0x42006c0050016)))) (q (q (q (w 0x1e82008c0010502 0xa04008801383ee 0x7c000800f0f5a 0x5840094011801a) (w 0x1400787ad0022 0x1dda009c00b0002 0x68c09c80ad170a 0x5843d0801300ee)) (q (w 0x1eb4094865b0022 0x240018007001e 0x5600580050002 0x2fdc0d1845512c9) (w 0x5400980771a52 0x1e841b081290cb6 0x3c3d6801102c2 0x240018007001a))) (q (w 0x51c00580050002 0xd001e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h27 h31 h39 h43 h51 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u35 := (R u51 (R u43 (R u39 Z1763 39) 43) 51)
  have u103 := (R u39 Z1958 39)
  have u115 := (R u51 Z2594 51)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z981 18),(R (R (R u43 (R Z2191 u35 35) 43) u47 47) u59 59),Z3575⟩,⟨(R u39 Z309 39),Z1185,Z2450,Z3806⟩,⟨(R u27 Z524 27),Z1464,Z2757,Z3937⟩,⟨Z704,(R u98 Z1936 98),(R u123 Z3106 123),Z4029⟩⟩,⟨⟨(R u65 Z115 65),Z1037,Z2261,Z3632⟩,⟨(R Z348 u103 103),(R u96 Z1223 96),(R Z2537 u115 115),Z3848⟩,⟨Z590,(R u96 (R u94 Z1643 94) 96),(R Z2884 u55 55),Z3958⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u39 Z2014 39),Z3317,Z4084⟩⟩,⟨⟨(R Z190 u66 66),Z1072,(R (R Z2300 u47 47) u61 61),Z3704⟩,⟨(R Z404 u80 80),(R Z1283 u91 91),Z2647,Z3884⟩,⟨Z622,(R u98 Z1740 98),(R (R Z2938 u59 59) u61 61),Z3979⟩,⟨Z830,Z2057,Z3420,Z4128⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1121 82),Z2339,Z3759⟩,⟨Z455,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2719,Z3914⟩,⟨Z657,(R u39 Z1866 39),Z3001,Z4008⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),Z3495,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z998 82),Z2223,Z3581⟩,⟨(R u39 Z316 39),Z1192,(R Z2459 u47 47),Z3823⟩,⟨(R u43 Z530 43),(R (R Z1473 u31 31) u61 61),Z2773,Z3941⟩,⟨(R u94 Z717 94),(R u98 Z1943 98),Z3194,(R Z4033 u126 126)⟩⟩,⟨⟨(R u65 Z126 65),Z1044,Z2267,Z3641⟩,⟨Z361,Z1231,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨Z607,(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z3962⟩,⟨Z778,(R u39 Z2019 39),Z3327,Z4089⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1077 18),(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),(R u51 Z2655 51),Z3896⟩,⟨Z632,(R u34 Z1810 34),(R u123 Z2953 123),Z3985⟩,⟨(R u18 (R u1 Z840 1) 18),(R u43 Z2065 43),Z3458,(R Z4132 u126 126)⟩⟩,⟨⟨Z261,Z1141,Z2356,Z3764⟩,⟨Z486,(R u27 Z1402 27),(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨Z663,Z1886,(R u123 (R (R (R Z3068 u91 91) u107 107) u115 115) 123),Z4012⟩,⟨Z917,(R u34 Z2131 34),Z3521,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1009 82),(R u43 Z2229 43),Z3587⟩,⟨(R u39 Z320 39),Z1212,(R (R Z2483 u80 80) u111 111),Z3830⟩,⟨Z543,Z1490,Z2783,Z3947⟩,⟨Z726,(R u98 Z1950 98),(R (R Z3201 u30 30) u61 61),Z4056⟩⟩,⟨⟨Z159,Z1053,(R Z2271 u107 107),Z3680⟩,⟨Z378,Z1242,(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨(R Z614 u80 80),(R u34 (R Z1729 u2 2) 34),(R Z2911 u128 128),Z3968⟩,⟨Z784,Z2026,Z3337,Z4096⟩⟩,⟨⟨(R u1 Z213 1),(R u94 (R u82 Z1107 82) 94),(R Z2327 u125 125),Z3725⟩,⟨(R u65 Z437 65),(R u94 (R u82 Z1325 82) 94),Z2673,Z3902⟩,⟨Z645,(R u98 Z1837 98),Z2965,Z3997⟩,⟨(R u82 (R u65 Z866 65) 82),(R u43 Z2080 43),Z3464,Z4137⟩⟩,⟨⟨Z288,(R (R Z1155 u31 31) u55 55),Z2364,Z3774⟩,⟨Z498,(R u96 Z1432 96),(R (R Z2747 u119 119) u125 125),Z3922⟩,⟨Z667,Z1905,Z3087,(R Z4016 u126 126)⟩,⟨(R u51 (R u27 Z935 27) 51),(R u98 Z2154 98),Z3538,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1023,Z2235,Z3595⟩,⟨Z332,(R u96 Z1216 96),(R (R Z2487 u80 80) u128 128),Z3837⟩,⟨Z565,(R u96 (R u94 Z1529 94) 96),Z2874,Z3953⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R u39 (R Z1983 u35 35) 39) u47 47) u55 55),(R u63 Z3267 63),Z4061⟩⟩,⟨⟨Z184,Z1064,Z2285,Z3686⟩,⟨Z392,Z1260,(R (R (R u51 (R Z2615 u35 35) 51) u55 55) u59 59),Z3880⟩,⟨Z618,(R u98 Z1735 98),Z2932,Z3974⟩,⟨Z792,Z2052,Z3372,(R Z4102 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1114 82),Z2332,Z3738⟩,⟨(R u65 Z447 65),(R u27 Z1349 27),(R Z2696 u115 115),Z3909⟩,⟨Z651,(R u98 Z1841 98),Z2977,Z4002⟩,⟨(R u82 Z903 82),(R Z2111 u107 107),Z3473,Z4143⟩⟩,⟨⟨Z305,(R (R Z1179 u95 95) u119 119),(R Z2380 u126 126),Z3791⟩,⟨Z512,(R u96 Z1438 96),(R Z2751 u125 125),Z3931⟩,⟨(R Z694 u30 30),(R u34 Z1917 34),(R Z3094 u59 59),Z4024⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z2161 98),Z3543,(R Z4164 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z985 18),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3577⟩,⟨(R u39 Z310 39),Z1186,Z2453,Z3808⟩,⟨(R u43 Z525 43),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2762,Z3938⟩,⟨(R u94 Z705 94),(R u98 Z1937 98),(R u123 Z3107 123),Z4030⟩⟩,⟨⟨(R u65 Z116 65),Z1038,Z2262,Z3635⟩,⟨(R Z349 u103 103),(R u96 Z1225 96),(R Z2538 u115 115),Z3854⟩,⟨Z595,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2897,Z3959⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u39 Z2016 39),Z3318,Z4085⟩⟩,⟨⟨(R Z191 u66 66),Z1074,(R (R Z2302 u47 47) u61 61),Z3706⟩,⟨(R Z405 u80 80),(R Z1285 u91 91),(R u51 Z2652 51),Z3885⟩,⟨Z628,(R u98 Z1742 98),(R u123 Z2940 123),(R Z3980 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2059 u103 103),Z3437,Z4129⟩⟩,⟨⟨(R u65 Z239 65),Z1129,Z2341,Z3760⟩,⟨Z460,Z1394,(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨Z658,(R u39 Z1867 39),(R Z3016 u126 126),Z4009⟩,⟨(R u82 Z912 82),(R u34 Z2122 34),Z3496,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1000 82),(R u43 Z2224 43),Z3582⟩,⟨Z317,Z1198,(R Z2460 u47 47),Z3826⟩,⟨(R u43 (R u27 Z531 27) 43),(R u94 Z1478 94),Z2776,Z3942⟩,⟨(R Z719 u80 80),(R u98 Z1944 98),(R Z3198 u61 61),Z4051⟩⟩,⟨⟨(R u65 Z128 65),Z1046,Z2268,Z3661⟩,⟨Z362,Z1235,(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z611,(R u98 (R u65 Z1692 65) 98),(R (R Z2907 u119 119) u128 128),Z3963⟩,⟨Z779,(R u39 Z2020 39),Z3328,Z4090⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1083 18),(R Z2324 u111 111),Z3721⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R u51 Z2656 51),Z3897⟩,⟨Z634,(R u34 Z1811 34),(R u123 Z2954 123),Z3986⟩,⟨(R u82 (R u65 Z859 65) 82),(R u43 Z2067 43),Z3460,Z4133⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1151 u31 31) u55 55),Z2357,Z3765⟩,⟨Z488,(R u27 Z1403 27),Z2732,Z3919⟩,⟨Z664,Z1898,Z3071,Z4013⟩,⟨(R u27 Z922 27),(R u34 Z2134 34),Z3524,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1010 82),(R u43 Z2230 43),Z3591⟩,⟨Z328,(R u96 Z1213 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3831⟩,⟨(R (R Z561 u91 91) u107 107),(R (R Z1499 u95 95) u125 125),(R Z2804 u126 126),Z3948⟩,⟨Z729,(R u39 Z1962 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4057⟩⟩,⟨⟨Z172,Z1058,(R Z2273 u107 107),Z3682⟩,⟨Z383,(R u27 Z1247 27),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨Z615,(R u98 Z1730 98),Z2912,Z3971⟩,⟨Z786,Z2028,Z3339,Z4097⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1108 82),(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R u65 Z440 65),(R u94 (R u82 Z1331 82) 94),Z2690,Z3904⟩,⟨Z646,(R u98 Z1838 98),Z2966,Z3998⟩,⟨(R u18 (R Z900 u2 2) 18),Z2089,Z3465,Z4138⟩⟩,⟨⟨(R Z296 u66 66),Z1158,Z2368,Z3784⟩,⟨(R Z509 u66 66),(R u96 Z1433 96),(R (R Z2748 u119 119) u125 125),Z3924⟩,⟨Z668,(R u34 Z1906 34),Z3091,Z4018⟩,⟨(R u51 (R u27 Z937 27) 51),(R u98 Z2157 98),Z3539,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1025,Z2240,Z3596⟩,⟨Z334,(R u96 Z1217 96),Z2488,Z3840⟩,⟨Z574,(R u96 (R u94 Z1538 94) 96),(R Z2880 u55 55),Z3954⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R u39 (R Z1984 u35 35) 39) u47 47) u55 55),(R u63 Z3269 63),Z4062⟩⟩,⟨⟨Z185,Z1065,Z2294,Z3688⟩,⟨Z398,Z1267,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3881⟩,⟨Z619,(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z3976⟩,⟨Z795,Z2054,Z3392,Z4124⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1115 82),Z2333,Z3739⟩,⟨(R u65 Z449 65),(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z2697 u115 115),Z3910⟩,⟨Z653,Z1852,Z2978,Z4003⟩,⟨(R u82 Z906 82),(R Z2112 u107 107),Z3488,Z4144⟩⟩,⟨⟨Z306,(R (R Z1180 u95 95) u119 119),(R Z2381 u126 126),Z3792⟩,⟨(R u27 Z518 27),(R u96 Z1439 96),(R (R Z2752 u119 119) u125 125),Z3933⟩,⟨(R Z695 u30 30),(R u34 Z1922 34),(R Z3096 u59 59),Z4025⟩,⟨Z970,(R u98 Z2163 98),Z3560,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z995,(R (R (R u43 (R Z2195 u35 35) 43) u47 47) u59 59),Z3578⟩,⟨Z314,Z1188,(R Z2456 u47 47),Z3813⟩,⟨(R u43 (R u27 Z528 27) 43),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2767,(R Z3939 u126 126)⟩,⟨Z715,(R u98 Z1938 98),(R Z3123 u128 128),Z4031⟩⟩,⟨⟨(R u65 Z117 65),Z1039,Z2265,Z3637⟩,⟨(R Z352 u103 103),(R u96 Z1226 96),Z2541,Z3858⟩,⟨Z599,(R u34 (R u1 Z1666 1) 34),Z2901,(R Z3960 u126 126)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u39 Z2017 39),Z3321,Z4086⟩⟩,⟨⟨Z194,Z1075,Z2309,Z3716⟩,⟨Z406,Z1288,(R u51 Z2653 51),Z3886⟩,⟨Z630,(R u98 (R Z1745 u66 66) 98),(R u123 Z2941 123),Z3981⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2060 u103 103),Z3454,Z4130⟩⟩,⟨⟨Z244,Z1130,Z2343,Z3762⟩,⟨Z471,(R u27 Z1397 27),(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨Z659,(R u39 Z1868 39),(R Z3017 u126 126),Z4010⟩,⟨(R u82 Z914 82),(R u34 Z2125 34),Z3515,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1007 82),(R u43 Z2226 43),Z3585⟩,⟨(R u39 Z318 39),Z1201,Z2472,Z3828⟩,⟨(R u43 (R u27 Z532 27) 43),(R u94 Z1479 94),Z2778,Z3943⟩,⟨Z724,(R u98 Z1948 98),(R (R Z3199 u30 30) u61 61),Z4052⟩⟩,⟨⟨Z146,Z1048,Z2269,Z3665⟩,⟨Z372,(R u27 Z1236 27),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨(R Z612 u80 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2909 u119 119) u128 128),Z3965⟩,⟨Z781,(R u39 Z2021 39),Z3333,Z4094⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1089 18),(R (R Z2325 u111 111) u125 125),Z3722⟩,⟨(R u1 Z426 1),(R u94 (R u82 Z1319 82) 94),Z2664,Z3899⟩,⟨Z637,(R u34 Z1813 34),Z2958,Z3990⟩,⟨(R u82 (R u65 Z862 65) 82),(R u43 Z2076 43),Z3462,Z4134⟩⟩,⟨⟨Z276,(R (R Z1153 u31 31) u55 55),Z2359,Z3771⟩,⟨Z492,(R u27 Z1404 27),Z2736,Z3920⟩,⟨Z665,(R Z1900 u103 103),Z3085,Z4014⟩,⟨(R u51 (R u27 Z926 27) 51),(R u98 Z2145 98),Z3525,Z4158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1011 82),(R u43 Z2231 43),Z3593⟩,⟨Z329,Z1214,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3833⟩,⟨(R (R Z562 u91 91) u107 107),(R u96 (R u94 Z1527 94) 96),(R Z2805 u126 126),Z3951⟩,⟨Z735,(R (R (R u39 (R Z1979 u35 35) 39) u47 47) u55 55),(R u63 Z3265 63),Z4058⟩⟩,⟨⟨Z173,Z1059,Z2276,Z3683⟩,⟨Z385,(R u27 Z1248 27),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨(R Z616 u80 80),(R u98 Z1731 98),Z2920,Z3972⟩,⟨Z788,Z2031,Z3341,Z4098⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1109 82),Z2329,Z3735⟩,⟨(R u65 Z443 65),(R u94 (R u82 Z1332 82) 94),Z2691,Z3905⟩,⟨Z647,(R u98 Z1839 98),Z2971,Z3999⟩,⟨(R u82 Z901 82),Z2096,Z3467,Z4139⟩⟩,⟨⟨(R Z298 u66 66),(R Z1176 u95 95),Z2370,Z3787⟩,⟨(R Z510 u66 66),Z1436,(R Z2749 u119 119),Z3927⟩,⟨Z669,(R u34 Z1910 34),(R Z3092 u59 59),Z4020⟩,⟨Z949,(R u98 Z2158 98),Z3540,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1027,Z2242,Z3613⟩,⟨Z340,Z1218,(R u51 Z2499 51),Z3842⟩,⟨Z575,(R u96 (R u94 Z1540 94) 96),(R Z2881 u55 55),Z3956⟩,⟨(R (R Z750 u31 31) u47 47),Z2011,(R u63 Z3270 63),Z4063⟩⟩,⟨⟨Z186,Z1069,(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨(R Z400 u80 80),Z1280,(R (R (R u51 (R Z2619 u35 35) 51) u55 55) u59 59),Z3882⟩,⟨Z620,(R u98 Z1737 98),(R (R Z2934 u59 59) u61 61),Z3977⟩,⟨(R Z801 u32 32),Z2055,Z3399,Z4125⟩⟩,⟨⟨(R u65 Z233 65),(R u94 (R u82 Z1119 82) 94),Z2335,Z3756⟩,⟨(R u65 Z450 65),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2700,Z3911⟩,⟨Z654,(R u39 Z1854 39),Z2989,Z4004⟩,⟨(R u82 Z907 82),(R Z2114 u107 107),Z3489,Z4145⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1181 u95 95) u119 119),Z2435,Z3799⟩,⟨(R u43 Z519 43),(R Z1444 u91 91),Z2753,Z3935⟩,⟨(R Z697 u30 30),(R u34 Z1924 34),(R u123 Z3099 123),Z4026⟩,⟨(R u18 Z972 18),Z2166,Z3572,(R Z4166 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z997 82),(R (R (R u43 (R Z2196 u35 35) 43) u47 47) u59 59),Z3579⟩,⟨(R u39 Z315 39),Z1189,(R Z2458 u47 47),Z3816⟩,⟨(R u27 Z529 27),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2768,Z3940⟩,⟨(R u94 Z716 94),(R u98 Z1942 98),Z3188,Z4032⟩⟩,⟨⟨(R u65 Z125 65),Z1043,Z2266,Z3639⟩,⟨Z353,(R u96 Z1228 96),(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨Z601,(R u34 (R u1 Z1668 1) 34),Z2904,Z3961⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z2018 39),Z3325,Z4088⟩⟩,⟨⟨(R u1 Z205 1),Z1076,Z2311,Z3718⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),(R u51 Z2654 51),Z3895⟩,⟨Z631,Z1799,(R u123 Z2952 123),Z3982⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,Z3456,Z4131⟩⟩,⟨⟨Z249,Z1135,Z2345,Z3763⟩,⟨(R Z483 u2 2),(R u27 Z1398 27),(R (R Z2724 u55 55) u61 61),(R Z3917 u126 126)⟩,⟨Z660,Z1877,(R u127 (R u123 Z3045 123) 127),Z4011⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2128 34),Z3517,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1008 82),(R u43 Z2228 43),Z3586⟩,⟨(R u39 Z319 39),(R u96 Z1210 96),(R (R Z2482 u111 111) u128 128),Z3829⟩,⟨Z539,(R u94 Z1481 94),Z2782,Z3945⟩,⟨Z725,(R u98 Z1949 98),(R (R Z3200 u30 30) u61 61),Z4055⟩⟩,⟨⟨Z158,Z1051,(R Z2270 u107 107),Z3670⟩,⟨Z377,(R u27 Z1239 27),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R Z613 u80 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2910 u119 119) u128 128),Z3967⟩,⟨Z782,Z2025,Z3335,Z4095⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3724⟩,⟨(R u65 Z434 65),(R u82 Z1322 82),Z2665,Z3900⟩,⟨Z638,(R u98 Z1836 98),(R Z2963 u125 125),Z3992⟩,⟨(R u82 (R u65 Z864 65) 82),(R u43 Z2077 43),Z3463,Z4136⟩⟩,⟨⟨Z287,(R (R Z1154 u31 31) u55 55),Z2362,Z3773⟩,⟨Z497,(R Z1420 u32 32),Z2745,Z3921⟩,⟨Z666,(R Z1901 u103 103),Z3086,(R Z4015 u126 126)⟩,⟨(R u27 Z934 27),(R u98 Z2148 98),Z3536,Z4159⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1012 82),(R u43 Z2233 43),Z3594⟩,⟨Z331,Z1215,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3835⟩,⟨(R (R Z563 u91 91) u107 107),(R u96 (R u94 Z1528 94) 96),Z2859,Z3952⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 Z3266 63),Z4060⟩⟩,⟨⟨Z175,Z1063,Z2281,Z3684⟩,⟨Z386,(R u27 Z1251 27),(R u51 Z2598 51),Z3878⟩,⟨(R Z617 u80 80),(R u98 Z1732 98),Z2922,Z3973⟩,⟨Z790,Z2051,Z3349,Z4100⟩⟩,⟨⟨(R u65 Z227 65),(R u94 (R u82 Z1113 82) 94),Z2331,Z3737⟩,⟨(R u65 Z446 65),(R u27 Z1344 27),Z2692,Z3908⟩,⟨Z648,(R u98 Z1840 98),Z2972,Z4000⟩,⟨(R u82 Z902 82),Z2109,Z3471,(R Z4140 u126 126)⟩⟩,⟨⟨Z300,(R (R Z1177 u95 95) u119 119),(R Z2376 u126 126),Z3789⟩,⟨(R Z511 u66 66),(R u96 Z1437 96),(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨Z671,(R u34 Z1916 34),(R Z3093 u59 59),Z4021⟩,⟨(R (R Z965 u91 91) u115 115),(R u98 Z2160 98),Z3542,Z4163⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z1032,Z2249,Z3620⟩,⟨Z343,(R u96 Z1222 96),Z2513,Z3847⟩,⟨Z588,(R (R u94 Z1551 94) u126 126),(R Z2883 u55 55),Z3957⟩,⟨(R (R Z771 u80 80) u95 95),(R u39 Z2013 39),(R u63 Z3272 63),(R Z4064 u126 126)⟩⟩,⟨⟨Z187,Z1070,(R (R Z2299 u47 47) u61 61),Z3703⟩,⟨(R Z403 u80 80),(R Z1282 u91 91),(R (R (R u51 (R Z2620 u35 35) 51) u55 55) u59 59),Z3883⟩,⟨Z621,(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),Z3978⟩,⟨(R Z802 u32 32),Z2056,Z3412,Z4126⟩⟩,⟨⟨(R u65 Z237 65),(R u94 (R u82 Z1120 82) 94),Z2337,Z3758⟩,⟨(R u65 Z452 65),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2710,Z3913⟩,⟨Z656,(R u39 Z1855 39),Z2991,Z4007⟩,⟨(R u82 Z909 82),Z2117,Z3491,Z4146⟩⟩,⟨⟨Z308,Z1182,Z2448,Z3803⟩,⟨(R u43 (R u27 Z522 27) 43),Z1447,Z2755,Z3936⟩,⟨(R u94 Z703 94),(R u98 Z1932 98),(R u123 Z3105 123),Z4027⟩,⟨(R u18 Z974 18),(R u43 Z2174 43),Z3574,(R Z4167 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
