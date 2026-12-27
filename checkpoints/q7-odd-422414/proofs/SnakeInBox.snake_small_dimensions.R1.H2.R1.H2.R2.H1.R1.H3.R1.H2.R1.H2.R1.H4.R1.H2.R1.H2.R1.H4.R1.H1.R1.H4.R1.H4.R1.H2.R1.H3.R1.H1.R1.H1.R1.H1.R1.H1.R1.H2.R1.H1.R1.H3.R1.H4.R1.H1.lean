import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 12483035194) (lf 548875) (lf 548875)) (lf 11611234445) (lf 1712209) (lf 16846315739)) (node (lf 113811198697611) (lf 133603213615283) (lf 120410684874907) (lf 3440955)) (node (lf 14698111115) (lf 138001394393259) (lf 1044962122311188646) (lf 3359091)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 16175194287) (lf 100066027552796))) (node (node (node (lf 13355835527) (lf 16241279043) (lf 13355835527) (lf 13355835527)) (lf 131403519221931) (lf 114912858284177) (lf 2048238)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 6510321741) (lf 3293509)) (node (lf 10805797007) (lf 499765) (lf 132506789404841) (lf 3375485)) (node (lf 7046766631) (lf 129206375243915) (lf 132507057856689) (lf 12482723875))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (lf 62125695688721) (lf 14698569875) (lf 3162395)) (node (lf 14161436819) (lf 101167352135846) (lf 1585320401323032608) (lf 3539291)) (node (lf 6509830161) (lf 680003) (lf 130307900334251) (lf 10939924496)) (node (lf 58827026571307) (lf 14027432139) (lf 138005152948451) (lf 16241279011))) (node (node (node (lf 43431850270731) (lf 16242221170) (lf 43431850270731) (lf 43431850270731)) (lf 1080961229026295952) (lf 1728711) (lf 3359023)) (node (lf 50031738707987) (lf 136901614297269) (lf 1908965) (lf 3539303)) (node (lf 10773348927599370633250) (lf 13893181639) (lf 62129722712109) (lf 10939990040)) (node (lf 129204361715851) (lf 52232104501263) (lf 112434528969722038816768052) (lf 136351119769646)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 62127843434569) (lf 16846119099)) (node (lf 13892968591) (lf 133603213598867) (lf 1126020867820241050) (lf 3350935)) (node (lf 8043618171440365453450) (lf 846779546229620890) (lf 66528037642343) (lf 3539315)) (node (lf 100616656707719) (lf 1908937) (lf 16040911055) (lf 119857237147676))) (node (node (node (lf 110511187435657) (lf 13825253454) (lf 110511187435657) (lf 110511187435657)) (lf 131403384971407) (lf 941365585509941392) (lf 3260675)) (node (lf 7674638256168252833928) (lf 12685058197) (lf 121510666338508) (lf 3293515)) (node (lf 10738679950) (lf 103916399599773) (lf 136905372803241) (lf 3473789)) (node (lf 11879653543) (lf 129207314768011) (lf 1085498367919587504) (lf 13825761358))) (node (node (node (lf 11476885643) (lf 1876064) (lf 11476885643) (lf 11476885643)) (lf 7583703081) (lf 1744981) (lf 3522845)) (node (lf 86321931657363) (lf 3825655861) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 88521223381137) (lf 1679561) (lf 131407411962027) (lf 9664225296)) (node (lf 58827026554891) (lf 14832771277) (lf 133605898215603) (lf 100067235512366))) (node (node (node (lf 43433863536647) (lf 131956831289446) (lf 43433863536647) (lf 43433863536647)) (lf 63225610018867) (lf 2040009) (lf 3506479)) (node (lf 10537361555) (lf 833265998702641304) (lf 57731273482311) (lf 3359083)) (node (lf 1417385) (lf 13490512007) (lf 7584194605) (lf 10201096216)) (node (lf 8633859947400709554314) (lf 12322848423588720590862) (lf 1117027413064843444) (lf 119858981978166)))) (node (node (node (node (lf 89070240874630) (lf 13825065027) (lf 89070240874630) (lf 89070240874630)) (lf 26941189349415) (lf 62127843434513) (lf 7852499005)) (node (lf 44532435656719) (lf 1482805) (lf 1810525) (lf 3473729)) (node (lf 121508719730843) (lf 1126002723126591642) (lf 66527500754985) (lf 3375481)) (node (lf 127005338427527) (lf 58829174317131) (lf 1974385) (lf 128653330300956))) (node (node (node (lf 1138699) (lf 131955220676686) (lf 1138699) (lf 1138699)) (lf 1071953480082866318) (lf 63228026183699) (lf 3350935)) (node (lf 3422740499) (lf 31339772796967) (lf 6510338139) (lf 3539279)) (node (lf 2214830105) (lf 4094042145) (lf 1925227) (lf 3383707)) (node (lf 12416589993) (lf 1053962173263995018) (lf 1085497268139327664) (lf 1335392))) (node (node (node (lf 1155085) (lf 16241279072) (lf 1155085) (lf 1155085)) (lf 97318524493969) (lf 7852433429) (lf 3260709)) (node (lf 30238247673875) (lf 31339772715033) (lf 1089997568963535010) (lf 3162467)) (node (lf 352291) (lf 1876181) (lf 9224444023324234498250) (lf 9664503824)) (node (lf 90068884532266470469812234) (lf 15906480269) (lf 1099011914909499570) (lf 119858445107246))) (node (node (node (lf 9731956871) (lf 133056611369066) (lf 9731956871) (lf 9731956871)) (lf 63225878437907) (lf 1794139) (lf 3309875)) (node (lf 102814874558611) (lf 33539064487979) (lf 1612345848116068390) (lf 3244397)) (node (lf 1876141) (lf 15503777927) (lf 130307900154029) (lf 15369175064)) (node (lf 3288703019) (lf 113813078204559) (lf 1693419988130267192) (lf 126456051843126)))) (node (node (node (node (lf 4764917767) (lf 1876035) (lf 4764917767) (lf 4764917767)) (lf 1360113478899384334) (lf 62128917192721) (lf 208914994659388)) (node (lf 114910844559503) (lf 7852204085) (lf 53332555816989) (lf 3178821)) (node (lf 8117288054694580748428) (lf 4094124061) (lf 108807751456828358694338600) (lf 3506553)) (node (lf 8486322021408760414342) (lf 120410416455883) (lf 1657386792527921232) (lf 11677319203))) (node (node (node (lf 2885902347) (lf 14630559834) (lf 2885902347) (lf 2885902347)) (lf 3288719405) (lf 16309199059) (lf 3514795)) (node (lf 10403094675) (lf 1396146124410372118) (lf 1585320401457348688) (lf 3359067)) (node (lf 6509830173) (lf 175925887369248) (lf 1630362445917470762) (lf 3506559)) (node (lf 15637749897) (lf 6241787981) (lf 1666395641519816786) (lf 15704342563))) (node (node (node (lf 112711552868493) (lf 15705350250) (lf 112711552868493) (lf 112711552868493)) (lf 132503030800529) (lf 1810645) (lf 3309863)) (node (lf 12416393353) (lf 3825541145) (lf 860261) (lf 3408231)) (node (lf 1400995) (lf 43435608825863) (lf 9224435015574619766954) (lf 131951059927056)) (node (lf 102815948431499) (lf 52232238784587) (lf 7852679253) (lf 126455514972206))) (node (node (node (lf 13892722831) (lf 136355683172466) (lf 13892722831) (lf 13892722831)) (lf 102816619602099) (lf 12765570287955625000986) (lf 3473719)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 131407143526567) (lf 3457393)) (node (lf 56628003282983) (lf 7047028807) (lf 1080994217999302828) (lf 133051108442136)) (node (lf 7315267629) (lf 936862535504150670) (lf 16712114361) (lf 136351656640566))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483076154) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 53331750412365) (lf 16846315707)) (node (lf 11745222791) (lf 102816619585683) (lf 138003407855771) (lf 3473723)) (node (lf 14698373275) (lf 102816351084699) (lf 1071984270166769830) (lf 3391859)) (node (lf 100617059377319) (lf 13490512009) (lf 16040943847) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 97318524477583) (lf 132505178595473) (lf 3162371)) (node (lf 7674566190327676371080) (lf 16443154611) (lf 6510321693) (lf 3342661)) (node (lf 10738679950) (lf 499757) (lf 136904835915977) (lf 3391869)) (node (lf 3825606697) (lf 129207314800843) (lf 132507057660081) (lf 12483584058))) (node (node (node (lf 10403045515) (lf 133055537627226) (lf 10403045515) (lf 10403045515)) (lf 3288702993) (lf 16309182611) (lf 3244315)) (node (lf 945853788618653843) (lf 12349530278) (lf 1859683) (lf 3318163)) (node (lf 10805813401) (lf 811075) (lf 138004616011947) (lf 95667175669776)) (node (lf 58827831877675) (lf 14832738507) (lf 138005152948403) (lf 16241680498))) (node (node (node (lf 43431850270727) (lf 16643981413) (lf 43431850270727) (lf 43431850270727)) (lf 1080961228892078224) (lf 1720518) (lf 3408175)) (node (lf 50031738707979) (lf 101717107875993) (lf 1941733) (lf 3211625)) (node (lf 1384611) (lf 127007486189767) (lf 7315742797) (lf 95667712540696)) (node (lf 129205167022219) (lf 12322848423588720623686) (lf 136905641320661) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 44535523123217) (lf 1130536563082215610)) (node (lf 7600842263877932630150) (lf 6863008549520194945170) (lf 1126020867820175514) (lf 3375425)) (node (lf 1286173) (lf 1126003273486450858) (lf 62129454243913) (lf 3309941)) (node (lf 127005875314855) (lf 1646729) (lf 16040911023) (lf 10469769244))) (node (node (node (lf 900803498022609030) (lf 15369617486) (lf 900803498022609030) (lf 900803498022609030)) (lf 131403384938639) (lf 1080978823225868432) (lf 3285391)) (node (lf 1204243) (lf 16443220149) (lf 121510666338460) (lf 3359055)) (node (lf 1310862) (lf 103916332548268) (lf 8855486620552901755048) (lf 3506557)) (node (lf 12416524455) (lf 1053962173398221003) (lf 8892402629997261095088) (lf 14630469667))) (node (node (node (lf 13624369291) (lf 15435874400) (lf 13624369291) (lf 13624369291)) (lf 7583703057) (lf 6241820755) (lf 3178789)) (node (lf 99516339626131) (lf 3825655849) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 88521156264080) (lf 1745097) (lf 131407411765419) (lf 113259361976336)) (node (lf 58827831861259) (lf 15906513101) (lf 1126034063570518226) (lf 102266258800686))) (node (node (node (lf 9731956875) (lf 133056342933606) (lf 9731956875) (lf 9731956875)) (lf 63225878454323) (lf 1646745) (lf 3522863)) (node (lf 10537361547) (lf 1116994424628740264) (lf 57731273482279) (lf 3391851)) (node (lf 1482921) (lf 15503843527) (lf 110016382146554406048989228) (lf 113259898847256)) (node (lf 8633913990596238000266) (lf 12322848423038629232654) (lf 2039929) (lf 12214599734)))) (node (node (node (node (lf 1105927) (lf 14630469699) (lf 1105927) (lf 1105927)) (lf 26941189349391) (lf 62128917192781) (lf 7315628093)) (node (lf 44533509398541) (lf 3825639475) (lf 53332555817045) (lf 3506497)) (node (lf 121508719763613) (lf 1548349) (lf 66528037642313) (lf 3408249)) (node (lf 127005875298439) (lf 58829979639883) (lf 62129722695761) (lf 131951865233436))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 1071953480082833550) (lf 12470404363979179180050) (lf 3416479)) (node (lf 3422773267) (lf 1396146674501828646) (lf 6510338127) (lf 3162451)) (node (lf 53328528777241) (lf 3825606689) (lf 59930564976683) (lf 3408255)) (node (lf 15637815465) (lf 1679437) (lf 1990771) (lf 1876003))) (node (node (node (lf 9887797121270329483274) (lf 16643981408) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849705) (lf 1745107) (lf 3309861)) (node (lf 30238247673863) (lf 66524279136281) (lf 1089999767986790562) (lf 3309923)) (node (lf 417827) (lf 125358554317000) (lf 9224444023324234498218) (lf 15369109520)) (node (lf 102816082665643) (lf 8707854109071898132620) (lf 1126033512673722546) (lf 11677728814))) (node (node (node (lf 96216999387271) (lf 136355146301546) (lf 96216999387271) (lf 96216999387271)) (lf 92484965266054652776169490) (lf 52233044189211) (lf 3326259)) (node (lf 120407060603027) (lf 33539064422427) (lf 1612345298024710182) (lf 3285391)) (node (lf 1876149) (lf 1035941177416278150) (lf 132507057627309) (lf 126454038577176)) (node (lf 4094009387) (lf 131405532717199) (lf 206716307144760) (lf 128655075131446)))) (node (node (node (node (lf 11208302727) (lf 15435874371) (lf 11208302727) (lf 11208302727)) (lf 1360112928808026126) (lf 132505178595533) (lf 208914457788476)) (node (lf 114910844559501) (lf 7852236853) (lf 6241869853) (lf 3195205)) (node (lf 8117414157133615939724) (lf 499771) (lf 108807751488355205353373736) (lf 3539321)) (node (lf 8486322024707295297670) (lf 129206509478091) (lf 1657386792527921200) (lf 11678277678))) (node (node (node (lf 5033385995) (lf 15369715802) (lf 5033385995) (lf 5033385995)) (lf 3288719401) (lf 14295916691) (lf 3547567)) (node (lf 14161191059) (lf 101717107957927) (lf 1585320401457348640) (lf 3391835)) (node (lf 2214797329) (lf 175925618933792) (lf 1630362445917274154) (lf 3539327)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 1666395641519816754) (lf 15704809578))) (node (node (node (lf 918828891648401546) (lf 16107044965) (lf 918828891648401546) (lf 918828891648401546)) (lf 797232803100295312) (lf 2007253) (lf 3162411)) (node (lf 828750302635262088) (lf 8120639529) (lf 893029) (lf 3424615)) (node (lf 1466531) (lf 56630151012359) (lf 9224444022773874507946) (lf 133050571571216)) (node (lf 129205167038635) (lf 52232104534087) (lf 7852679221) (lf 128654538260526))) (node (node (lf 113811198713999) (lf 100617462112403) (lf 12765570287955624935450) (lf 3522871)) (node (lf 12550627475) (lf 1414163272302936090) (lf 127008828350631) (lf 3482023)) (node (lf 56628540203047) (lf 7047094345) (lf 16175194347) (lf 136349643374616)) (node (lf 7315234829) (lf 1071971074416656526) (lf 16712016057) (lf 12482797626))))) (node (node (node (node (node (lf 1138823) (lf 15369453626) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 62127843434573) (lf 16846250203)) (node (lf 13892706439) (lf 133603213631667) (lf 1126020867820241098) (lf 3506491)) (node (lf 120409073868947) (lf 138001260109995) (lf 1071983720075411622) (lf 3424627)) (node (lf 96218610196615) (lf 1712329) (lf 16040943823) (lf 10469531676))) (node (node (node (lf 891803995215036551) (lf 119860592590926) (lf 891803995215036551) (lf 891803995215036551)) (lf 96218744414351) (lf 132505178579089) (lf 3187075)) (node (lf 7674638247921714299016) (lf 12685090997) (lf 121510733455517) (lf 3162439)) (node (lf 10738679950) (lf 499741) (lf 136904835915945) (lf 3416479)) (node (lf 7046832169) (lf 120410416439435) (lf 132506789224625) (lf 1335363))) (node (node (node (lf 11476787339) (lf 136354072559706) (lf 11476787339) (lf 11476787339)) (lf 7583703085) (lf 133605361344659) (lf 3293467)) (node (lf 15944596496403) (lf 12282380454) (lf 63229100089443) (lf 3375457)) (node (lf 10805813393) (lf 630857) (lf 130307900137643) (lf 100065222246416)) (node (lf 32438747488267) (lf 15906480331) (lf 134706483585203) (lf 16643981347))) (node (node (node (lf 43433863553039) (lf 16644874360) (lf 43433863553039) (lf 43433863553039)) (lf 1466419) (lf 2040021) (lf 3440943)) (node (lf 10404224881745549475850) (lf 136901614297257) (lf 2007269) (lf 3309929)) (node (lf 1417379) (lf 113812943986823) (lf 7315742765) (lf 100065759117336)) (node (lf 6862972516324592599178) (lf 12322785372643846045710) (lf 136905641320629) (lf 12214362166)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 8707709976289488486540) (lf 62128917192783) (lf 7852630109)) (node (lf 1187857) (lf 8929043885775664726162) (lf 9224362949183415074970) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 1126003273486450842) (lf 62129454243881) (lf 3342709)) (node (lf 100617059360903) (lf 1663051) (lf 16040714415) (lf 15369207836))) (node (node (node (lf 900812294652502150) (lf 126457662455886) (lf 900812294652502150) (lf 900812294652502150)) (lf 792729753094504590) (lf 1728595) (lf 3293443)) (node (lf 3422724115) (lf 9002857885867424759956) (lf 121510666272924) (lf 3457359)) (node (lf 1261710) (lf 103915929829532) (lf 9150634525732254580904) (lf 3539325)) (node (lf 11342766217) (lf 981897982156300426) (lf 1085498367919390896) (lf 14631067738))) (node (node (node (lf 13624500363) (lf 15704342624) (lf 13624500363) (lf 13624500363)) (lf 97318524526737) (lf 7852433491) (lf 3195173)) (node (lf 954862087250813074) (lf 3825655833) (lf 133606435250403) (lf 3514795)) (node (lf 1335331) (lf 1745101) (lf 129207851638955) (lf 119856431841296)) (node (lf 90067113590792198824411146) (lf 15906611405) (lf 1126034063570518194) (lf 11677491246))) (node (node (node (lf 96216999387275) (lf 136354877866086) (lf 96216999387275) (lf 96216999387275)) (lf 32439284424723) (lf 2039961) (lf 3162419)) (node (lf 12550643867) (lf 1116994424494424216) (lf 1612345848116297798) (lf 3457387)) (node (lf 1876137) (lf 13893165191) (lf 132507057873101) (lf 119856968712216)) (node (lf 8633913991695749628042) (lf 114912858300615) (lf 66528306077753) (lf 12214640694)))) (node (node (node (node (lf 2617368583) (lf 786499) (lf 2617368583) (lf 2617368583)) (lf 1360113478899417126) (lf 62128917192777) (lf 208914994790492)) (node (lf 97317584773263) (lf 4094074931) (lf 53332555817037) (lf 3522881)) (node (lf 121508719730837) (lf 4094124085) (lf 66528037642281) (lf 3424633)) (node (lf 6715398561535624495238) (lf 50033081278475) (lf 62129722499121) (lf 133051376877596))) (node (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (lf 1071952929991475342) (lf 12470512450370236071954) (lf 3449251)) (node (lf 5570256915) (lf 1396146674501828630) (lf 6376087631) (lf 3277139)) (node (lf 2214830097) (lf 175925887434800) (lf 58830516477995) (lf 3441023)) (node (lf 12416524425) (lf 5436448843) (lf 64329148555315) (lf 1335397))) (node (node (node (lf 86321394720907) (lf 15436914790) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849681) (lf 14832804051) (lf 3326245)) (node (lf 31337759301653) (lf 3825639449) (lf 1876069) (lf 3342691)) (node (lf 811043) (lf 1630279) (lf 8781713157805590528170) (lf 126453501706256)) (node (lf 96218878664843) (lf 1695823) (lf 2007157) (lf 11677769774))) (node (node (node (lf 113809185431687) (lf 133057014022256) (lf 113809185431687) (lf 113809185431687)) (lf 92487031301390908245950482) (lf 51133398278219) (lf 3408183)) (node (lf 102814874558603) (lf 32439015923739) (lf 128108608643239) (lf 3375473)) (node (lf 1026919682631073954) (lf 1646665) (lf 1080994218402152620) (lf 128653061865496)) (node (lf 7315234859) (lf 131405532684431) (lf 206716307046456) (lf 131953610063926)))) (node (node (node (node (lf 13355786375) (lf 15704342595) (lf 13355786375) (lf 13355786375)) (lf 97318524510375) (lf 114912858316945) (lf 3129438)) (node (lf 114910844559497) (lf 7852171285) (lf 6510321749) (lf 3227973)) (node (lf 8117414155484147122316) (lf 4094124085) (lf 136905372803303) (lf 3187075)) (node (lf 3288670247) (lf 129207314784459) (lf 1657386792527724592) (lf 12214255651))) (node (node (node (lf 9597722763) (lf 126458467762266) (lf 9597722763) (lf 9597722763)) (lf 3288719377) (lf 120410819158163) (lf 3383707)) (node (lf 12013756563) (lf 101167352135846) (lf 12986944728738600452128) (lf 3473755)) (node (lf 53328528744465) (lf 581699) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 1400875) (lf 5436448781) (lf 1666395641519685682) (lf 16107044899))) (node (node (node (lf 918828892453707914) (lf 16108003440) (lf 918828892453707914) (lf 918828892453707914)) (lf 1080961229026328744) (lf 16443482325) (lf 3244331)) (node (lf 1269787) (lf 8120639513) (lf 958565) (lf 3457383)) (node (lf 1859747) (lf 12027628456416746422278) (lf 1941613) (lf 136349106503696)) (node (lf 102816082649227) (lf 43435743043599) (lf 8121131093) (lf 131953073193006))) (node (node (lf 11745222795) (lf 133602945179827) (lf 12765570287405265141786) (lf 3359035)) (node (lf 14698111123) (lf 1414162721943142426) (lf 1071984270166999238) (lf 3506545)) (node (lf 56628003266567) (lf 14027399367) (lf 16175194343) (lf 10940022812)) (node (lf 11879686315) (lf 1071971074416623758) (lf 136905574121656) (lf 113262180548666))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 53331750412361) (lf 16846250171)) (node (lf 113811198697607) (lf 133602945163411) (lf 990912328639266970) (lf 3522875)) (node (lf 120409073868939) (lf 138001260044443) (lf 1908841) (lf 3473779)) (node (lf 127005338443943) (lf 15638077641) (lf 16040943791) (lf 113260167282716))) (node (node (node (lf 84122371432583) (lf 13825212494) (lf 84122371432583) (lf 84122371432583)) (lf 131403384971431) (lf 132505178546321) (lf 3227907)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 121510733389981) (lf 3244363)) (node (lf 1310874) (lf 103916399665309) (lf 136905372803273) (lf 3441021)) (node (lf 7046897705) (lf 129206509461643) (lf 1085498367919587536) (lf 13825064995))) (node (node (node (lf 13624270987) (lf 827488) (lf 13624270987) (lf 13624270987)) (lf 3288670225) (lf 1089990970819895442) (lf 3490077)) (node (lf 29139004497941) (lf 1515577) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 10805780625) (lf 11953940565911115726914) (lf 131407411962059) (lf 102264245534736)) (node (lf 58827831894059) (lf 13758980237) (lf 138005018599635) (lf 16644333688))) (node (node (node (lf 43433863536651) (lf 128658296356966) (lf 43433863536651) (lf 43433863536651)) (lf 32439284441139) (lf 1745049) (lf 3457327)) (node (lf 10404368996933625331722) (lf 136901614297241) (lf 1892455) (lf 3342697)) (node (lf 1482915) (lf 15503794375) (lf 7584194637) (lf 102264782405656)) (node (lf 8633913991695816810658) (lf 12322848423588720623630) (lf 1103514964915290292) (lf 113261912113206)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 53331750412305) (lf 7852630077)) (node (lf 26939175854093) (lf 8929061900174174208146) (lf 1126020317460381850) (lf 3440961)) (node (lf 85837127663781805736280076) (lf 1126003273486385306) (lf 66527500755017) (lf 3252619)) (node (lf 127005875364007) (lf 50033081294923) (lf 8855513644349823500462) (lf 126454307012636))) (node (node (node (lf 900812294652559497) (lf 128656685744206) (lf 900812294652559497) (lf 900812294652559497)) (lf 1071953480082866342) (lf 63228026200147) (lf 3326211)) (node (lf 1812127763) (lf 1499191) (lf 121510263619740) (lf 3490127)) (node (lf 1318945) (lf 4094107697) (lf 9150666052578913616040) (lf 3359103)) (node (lf 15637749927) (lf 1053955576194228362) (lf 1085498367650955440) (lf 786467))) (node (node (node (lf 7453250302387237781643) (lf 16107044960) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849709) (lf 7852499029) (lf 3227941)) (node (lf 954862087519273109) (lf 8120639543) (lf 1053968771944571042) (lf 3539297)) (node (lf 319523) (lf 1876173) (lf 138004481532075) (lf 9664462864)) (node (lf 90068884478223274941366282) (lf 14832738445) (lf 1126034063570387122) (lf 113261375242286))) (node (node (node (lf 113809185431691) (lf 131957099724906) (lf 113809185431691) (lf 113809185431691)) (lf 63225878470707) (lf 136353670561944) (lf 3277107)) (node (lf 14698127515) (lf 1531963) (lf 1612345848116297766) (lf 3506539)) (node (lf 1482925) (lf 127007486173319) (lf 132507057873069) (lf 10201333784)) (node (lf 1417261) (lf 114912858267791) (lf 206716307144808) (lf 15369420854)))) (node (node (node (node (lf 2617434119) (lf 827459) (lf 2617434119) (lf 2617434119)) (lf 1360113478899417102) (lf 53331750363153) (lf 208914994790460)) (node (lf 114909770817679) (lf 4094107701) (lf 6510321755) (lf 3547567)) (node (lf 6936696433977169445004) (lf 4094124077) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 8486285992611741450374) (lf 99740291233316286277107722) (lf 62129454063665) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 14630518874) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 14698586323) (lf 3482023)) (node (lf 5570453523) (lf 1396146674501730326) (lf 53332555735073) (lf 3342675)) (node (lf 53328528777233) (lf 175925887434784) (lf 1630362445917470794) (lf 3473791)) (node (lf 15637881001) (lf 6241755211) (lf 64329148424243) (lf 15436374118))) (node (node (node (lf 112710479126669) (lf 15704342629) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 16443416787) (lf 3162407)) (node (lf 12416458905) (lf 8120639541) (lf 827491) (lf 3359079)) (node (lf 1368227) (lf 56630151028807) (lf 9224444023324234301610) (lf 128652524994576)) (node (lf 129204361732267) (lf 44535523139655) (lf 8121131123) (lf 15369355310))) (node (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 92487031319405306755432466) (lf 12765570287955625001034) (lf 3424567)) (node (lf 120407060603019) (lf 1414163272303001642) (lf 128108608413863) (lf 3408241)) (node (lf 1368103) (lf 5436416071) (lf 1067481769849749676) (lf 131951596797976)) (node (lf 4094042157) (lf 1071971074416656582) (lf 16712114409) (lf 133053121708086)))) (node (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 132505178595529) (lf 2056431)) (node (lf 114910844690577) (lf 12416622771) (lf 53332555767837) (lf 3260741)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 132506789404873) (lf 3219847)) (node (lf 3825541159) (lf 120410282221707) (lf 1657386792259289136) (lf 12215148598))) (node (node (node (lf 10403029131) (lf 128657491050586) (lf 10403029131) (lf 10403029131)) (lf 7583703087) (lf 16309248211) (lf 3244301)) (node (lf 14161240211) (lf 12349530290) (lf 1585320401457250336) (lf 3490139)) (node (lf 6509830169) (lf 614467) (lf 130307900334283) (lf 85771570872336)) (node (lf 32438747504683) (lf 7315628109) (lf 1666395090623021106) (lf 16107462768))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 1080961229026328720) (lf 14832803989) (lf 3309867)) (node (lf 50031738724379) (lf 101717107974297) (lf 1876195) (lf 3506535)) (node (lf 434217) (lf 12027736542807803314182) (lf 7584194667) (lf 85772107743256)) (node (lf 129205167055019) (lf 52232104534031) (lf 8121131061) (lf 133052584837166))) (node (node (lf 13892706443) (lf 102816485367955) (lf 138003542139083) (lf 3391803)) (node (lf 12550627467) (lf 103916399648939) (lf 1071984270166999206) (lf 3539313)) (node (lf 88859811084653856798556166) (lf 1646791) (lf 16175194319) (lf 95667980976156)) (node (lf 12684992683) (lf 1071970524325265550) (lf 16846315755) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ee3a782410fa5 0x21f6125823f0e85 0x21fe20684b307c5 0x220619e834309d9) (w 0x220e0a7815509dd 0x1b5a442c38506a5 0x142442948878e62 0x1cc434548899096)) (q (w 0x223620e83fa9117 0x18ec34a488f80f6 0x1c52448c33b0d2b 0x1a3e34788938e2e) (w 0x13f244ac38508dd 0x11ac1a94897899a 0x2266398866088d7 0x1b2638a87170d91))) (q (q (w 0x17ba38ac5f3097e 0x1cbc30e489b8a12 0x1cc4397489d8c7a 0x228630e86c5113f) (w 0x221c38848a3897e 0x229e398867c914b 0x10643aa48a98d8a 0x1b0c32948ab90d2)) (q (w 0x22b61a381610d42 0x13cc457c6370db9 0x22ce0d582be9163 0x187444fc89f0e21) (w 0x19864458660916b 0xafa45bc3a30909 0x6bc29748b9858e 0x22f621f84849177)))) (q (q (q (w 0xff4442c3c11109 0x230639886f4917f 0x108620e842106a5 0x174a461c287057d) (w 0x77c11a48c5817a 0x23260bd8214918f 0xcea465c8990de9 0x12643c948cd847e)) (q (w 0x1ce430e48cf9082 0x1e4a469c63911a3 0x4f425f48d58632 0x22fc1ff48d78832) (w 0x23660e38216917f 0x236e0ad82890021 0x19b246ec36b1079 0x58413a864b0e3a))) (q (q (w 0x237e16782b28cdb 0x23861c084f70a59 0x17a2471c31b0669 0xf2c2d442a7854e) (w 0xb2472c61f0b5e 0x230436b48e78036 0x142427885990daf 0x106c1a948c18abe)) (q (w 0x23ae1be837311d3 0x23b611880470aad 0x1a2a477c29f0515 0x114c44248f1914e) (w 0x23ce0c784fe910b 0x1b1a47ac6050c41 0x188247bc7230e4a 0x2243f348f98b1a))))) (q (q (q (q (w 0x18f439048fb8f92 0x23fe06e812691fb 0x1a4c480c6cd0d95 0x1ab2482c4bd1207) (w 0x241e39b86ad8df6 0x19a4357c6cd0d5d 0x242e31a86769213 0x243639187250d19)) (q (w 0x3dc008490f8672 0x1cc435c491181e6 0x1a1248ac6c51227 0x1c9433f46398c72) (w 0x18e631c86be922f 0x24463d189110ffd 0x3d43d6c7ad0021 0x244648880f901e2))) (q (q (w 0x4248cc9130e41 0x1e8c008491b8f62 0x247607480eb0f47 0x187248fc36b07ed) (w 0x248631a87358e6a 0x2092235c46708d5 0x2092491c7d10112 0x199a492c7ad00fe)) (q (w 0x1a4410c89278c6e 0x246c03f88269253 0x209c04487d29257 0x2124258883a925b) (w 0x24c634785f2925f 0x1cda499c79f0021 0x199e30e86670df6 0x18ec33549358432)))) (q (q (q (w 0x24de0c782c48cd7 0x1c8a49cc58b0c41 0xb3c429493b8e4a 0x8c249fc7eb127b) (w 0x18ac33749418112 0xd1a13bc65104ee 0x18c432a462b8d32 0x1824310463182c2)) (q (w 0x195603e81288ca3 0x1732337c0fb024d 0x251626f894389ca 0x1eb24a3c0450621) (w 0xce24a4c91b0962 0x40c096494b9206 0x55c0ad82c4929b 0x3fc07d87ac929f))) (q (q (w 0x1f409649518206 0x424aac0ff12a7 0x155a4abc0ff01f6 0x4b24acc60703be) (w 0x245c33a495b8112 0x257e15c82f912bb 0x154a4b0c8f70981 0x24a419c4963899a)) (q (w 0x259e07e812692cb 0x1aaa4b4c0fd0021 0x25ae36286ab8e62 0x1f6235dc7250d75) (w 0x1f843ee87db1182 0x25b60c782349183 0x187419c888b0e5d 0x1e424b7c3250e5f)))))) (q (q (q (q (q (w 0x1e6c0084971864a 0x253e4a7801092e7 0x21323d4c7a90021 0x13942e54975898a) (w 0x774118497789be 0x23ac2d749798102 0x65e0ab819692f7 0x16b42d483870a59)) (q (w 0xa8c2e1828e92fb 0x138427285fc8b87 0x260614182be92ff 0x260e1c283890b5d) (w 0xffc1c283c10855 0x18dc37c442b87fa 0x1e2c24d8836930b 0x7fc1058556930f))) (q (q (w 0x138c1e585789313 0x26362eb85f29317 0xff24c7c7310dd1 0x71c17d499186de) (w 0x8f419d4993863e 0x8f4494833a932b 0xe34216848e9253 0x1c1638b8704932f)) (q (w 0x49a398c7310e01 0x222c37449998286 0x5a40b782ea8dd3 0x5ec494874c85d7) (w 0x12c4412892300f2 0x42445c05f0966 0x243419b4923810a 0x128c192899b8c32)))) (q (q (q (w 0x1fa40bd883c933b 0x267609c899c933f 0x1bd24d0c98f0e41 0x1c9433a49a38e62) (w 0x23f438046758e06 0x9bc18f85bb0c32 0x23f607481268e03 0x15da4d2c5ad10dd)) (q (w 0x22a426049a789c6 0xa7c152830c9153 0x1c4e49d87129353 0xbe24d5c68b066d) (w 0x26be19b89ad91e2 0x26c641384b5106d 0x192c4d9c71d0c45 0x1d1a4dac1610006))) (q (q (w 0x1d324dbc7fd00f2 0x26e6081895100e2 0x1c424ddc7250e05 0x8dc2d649bd8e62) (w 0x27060e3821a937f 0x198610b86610671 0xa4e1c23d0636 0x1b62311c6250c46)) (q (w 0x24ec37b4625922e 0x271e2eb85bc938b 0x7aa4e4c0fd1235 0x1c9433149cb83fa) (w 0x12ba4e7c67f139b 0x115425749d18226 0xb34167877a93a7 0x23c647882fa93ab))))) (q (q (q (q (w 0x276618d89d7866e 0x276e40781c70fc1 0x12cc3c382cf1339 0x12cc419499d8bae) (w 0x12cc3f349dd90a2 0x12cc41a49df8fd6 0x40c24449e190a6 0x12c4259882493c7)) (q (w 0x107c1a949b19362 0x279e13782fc93cb 0x1a1a4f4c17b0435 0xc7c30c463b8c76) (w 0x5ec27946878946 0x57426f84d093d7 0x27b6453872089a3 0x21409549ef85f2))) (q (q (w 0x19e631b867893e3 0x27ce024804b0ab5 0x1e2c18f89ef0c31 0x9bc48d80e9130e) (w 0x3743d889571002 0x255e1d183fe8f63 0x19d615986750b79 0x27be02280470ab5)) (q (w 0x17d24fac2cf0675 0x18dc34849f78a12 0x26be18c89ae93f3 0x1be24fdc8890b35) (w 0x257415949f993f2 0x27f613789ae92bb 0x16fa4ffc26f0b7d 0x273438149a39346)))) (q (q (q (w 0x273608284888e07 0x8c2500c6fb0dd9 0x8c2501c1ff040a 0x19e436e4a058352) (w 0x279a33cc4f30566 0xbe236ec4f30c4a 0x71c29d4a0784de 0x282e39286ea9413)) (q (w 0x283648d84b30f51 0xff2507c4230295 0x18ec17b4a11883e 0x232e46582169427) (w 0x1e7c4ef807f1245 0x1ff425988008f3f 0x24ac25889249247 0x24964d883d5010a))) (q (q (w 0x200250ac17b0565 0x3ec50bc7ff0962 0x15742d34a1981fa 0x212c258883c9437) (w 0x2134258883e943b 0x212c259882c943f 0x288e16789e09443 0x1a64359c71d0d65)) (q (w 0x289e1a38433144b 0x25ca4b4c9691089 0x17d2514c0850112 0x8f43ac4a2b8a0e) (w 0x83c11f8a2d8fba 0x28b643e8a2c945f 0x4b2518c55f0c35 0xf6c2794a33810a))))))) (q (q (q (q (q (q (w 0x18d437586db0a7a 0x86c33186650c66 0x123a1edc4c5038e 0x167231ac601087e) (w 0x1c5c36d46eb8abe 0x1c5e45981968db7 0x22ce2c4836b07fd 0x118a48fc589123d)) (q (w 0x11641a94a358046 0x28e61e48385146f 0x28ee044858d07f5 0x28f600f802307f1) (w 0x16fa51fc36107ed 0x3f409647038e06 0x98e0b782629483 0x169c2d681b30a59))) (q (q (w 0x29161b684629487 0x16f2523c16905d9 0x29262eb85f3137a 0x166c10a84eb0a71) (w 0x18dc37a86630dda 0x19fc341863d0c66 0xc7c2af82fb0cfa 0x5a412f44eb838e)) (q (w 0xe641fc425f84c2 0x167c36b84f084c3 0x18de0f082348c67 0xffa33eca010a75) (w 0x65a33fc58d0112 0x1c5c16246d78356 0x1d863b080108ddb 0x18f631e87210c35)))) (q (q (q (w 0xd1c00189b30d31 0x162c2c384ce8d33 0x58e0b180109367 0xb12525c06b0251) (w 0x141c2fe4a4d850a 0x273c4f34a4f858e 0x294e142831094a3 0x8f43e74a558c3e)) (q (w 0x295e516857f0e96 0x29662af849b0c35 0x133a52dc2ab0659 0x12cc42644cf89be) (w 0x12cc3e94a5d905e 0x252c25d4a5f8f9e 0x12ac1a684ac9297 0x12b620c84be8957))) (q (q (w 0x1bf2530c43f0911 0x11742e54a638d9a 0x26b64d6833888bb 0x29962c283a307ed) (w 0x582533c37f08c5 0xf3c052427784ee 0x160c4b14a698792 0x123c1e1848892c7)) (q (w 0x180c14285d294d7 0x29be27d84d094db 0x17ca538c27b057d 0x175c44fc61d113e) (w 0x29d645084ba94e7 0x11dc53bc6bb0e65 0x12c424b8a798c3a 0xe3c1ca869894f7))))) (q (q (q (q (w 0x121402583ae871f 0xc9419b43958912 0x24c6498833694fb 0xc322bbc3cd0aed) (w 0x18f435c4a7f8206 0x1534188463d88ee 0x12e22a6c103091e 0x1ae620683e712d6)) (q (w 0xb2540c55f0a6d 0x6d41c1c01d0706 0x2a1628e85ae9507 0x8dc543c5070b5d) (w 0x2a2616e833b0bea 0x16bc2d382090aed 0xa8c155830a9517 0x2a3e3018620951b))) (q (q (w 0x2a461a984370759 0x11ea549c36b08c5 0x281411a4a95892e 0xfea54bc58d140b) (w 0x12ea54cc04b0086 0x4aa54dc479122a 0x2a7e03c8a9d828e 0x166a531ca630d95)) (q (w 0xa142e64aa18492 0x142c20a85989547 0x2a8628a8aa0954b 0x19da553c0ef0251) (w 0x51c09146779242 0x25ac1f1412380d6 0x78c5294921897e 0x148427f4a538bfe)))) (q (q (q (w 0x101c25f4aa98316 0x2ab6399861c9557 0x29d2557c4a314e9 0x1c943994ab1892e) (w 0x1854391c61d0e46 0x1a8e35183468e4b 0x1882399c7210c2d 0x2ad62c28ab38bfe)) (q (w 0x4b255bc5850c41 0x243430d4ab980fe 0x2af609781269577 0x1cea55fc1e311b5) (w 0x187417e8ac18c76 0x2b164f6861a9587 0x29f2563c31f05f2 0x4a2564c6cf0d2a))) (q (q (w 0x1a5c33d4acb825e 0x2b3609f8a748cf7 0x2b3e1fd802107ed 0xbe2568c0710e85) (w 0x298c25c4ad3863e 0x160c3104ad58b32 0x2b6601182c295af 0x12e256dc40d0b39)) (q (w 0x22d444d4add9142 0x2b862068adc95bf 0x125c3ee8ab50f9e 0x1cdc30e4ae38962) (w 0x1be637c86fb0e6f 0x22d42fa46fb8b32 0x2b960d882c2916b 0x13fa573c5831565)))))) (q (q (q (q (q (w 0x1a741a34ae98316 0x2bae1b785048d3b 0x22ee27e88bb0a09 0x1b3439c8a5f0c39) (w 0x297c20684b90d96 0x12142488ab50f9e 0x17fc57187d1073a 0x1f4c3ee87d706a6)) (q (w 0x2b8e2fc82be8e73 0xd1a576c1af0a55 0x1b0c1ab86a18d42 0x584261865309da) (w 0x17742ef81a30b96 0x226c2fa859f0baa 0x1b3438c86df0dfa 0x2b5425c85690d96))) (q (q (w 0x1212365c40d0a12 0x130c2e546fd873a 0x174c15185e88e33 0x68428d4aef8b96) (w 0x2aca0d0c4ed09e6 0x1ce639c8af18af6 0x4ac07480710021 0x49c3bf874301d6)) (q (w 0x1e6c09781390282 0x2bce2bd86208f37 0x1afa512ca25068d 0x119439c4af58d9a) (w 0x2be6083848e95ef 0x290a560cac10c39 0x116c39c4afb8af6 0x1b2c2b38ad495fb)))) (q (q (q (w 0x103428487d1092e 0x15ec2a387dd090a 0x17fc3ea87990f9a 0x1f4c55b87cf0c42) (w 0x172c3ec8af70fc2 0x2bf42ff873908b2 0x151c55b8a5e8a8f 0x2b2425d45478bfe)) (q (w 0x154402683ac8d97 0x2b0417c47398aa6 0x228645084bc9583 0x29de30e8a7708f1) (w 0x151a564c9ed0c31 0x169a2a3c5ff15ae 0x234c35f4ad58a3a 0x234e021812a8d7f))) (q (q (w 0x241c30e4af7824e 0x2bf6166833a920f 0x133a473c1ad11cd 0x56c14744cf82ba) (w 0x6560ab8194851f 0x179a0cdc1570335 0x57426945e789ca 0xa360ad828c89a7)) (q (w 0x79a0f2c15903c9 0x5640f541e782b2 0x7a60ac81e883d7 0x23820ccc1570331) (w 0x56c14548e189c2 0xa9e27282a68517 0x7b22f4c4e50bd1 0x138429541ed82b2))))) (q (q (q (q (w 0x14be270852e8a57 0x15d22bcc4e30af1 0x1384296457589c6 0x23be0ad88ee8a5b) (w 0x28a22e1c15b0b85 0x5644e54a2980fe 0x26ce0ae89b29397 0x73a4b1c5ff12c5)) (q (w 0x136428b41cf82a2 0xd7e19e835e8a2f 0x7421cbc33f072d 0x136428c41d182a2) (w 0x146e26c851a8a33 0x9d22f0c4dd0bc1 0x54c139427582a6 0x15ae26d856a84e7))) (q (q (w 0x10d2219c3410865 0x5440e644358682 0x6060a78180839b 0xd720bfc14f02fd) (w 0x554264435d867a 0x131e0aa84c68993 0x25e2265c1550995 0x163444749798b1a)) (q (w 0x18de03e8636911f 0x25a254ac4b11529 0x54c33649698f8e 0xe3e19f838e8cdb) (w 0x24822a6c6070a99 0x12c455849218966 0x2a6e2588a9a95ff 0xa580c4190981)))) (q (q (q (w 0x18bc001462d8c5a 0x189e31380028c5f 0x582001c6290005 0x19340b046298c96) (w 0x193632781608c97 0xd1a0b0c65302c1 0x1a7c1a3464f8d36 0x187639d861c868f)) (q (w 0x1922323c6cd0c8d 0x1c7436846498d2e 0x1a5e38e86a48ca7 0x195a320c71d0c81) (w 0x1c7432d46578e3a 0x192e38f864a8cb7 0x189a327c71f0c9d 0x1c3c32646278e1e))) (q (q (w 0x1a6e387869c8c9b 0xd1a001c6f30005 0x1b0c32243478de6 0x1a7636186a88c8b) (w 0x1a82316c6c30c59 0x1a24339469f8d86 0x18be344862e8ce7 0x420abc1570021)) (q (w 0x574008416782ce 0x5360a6801082bb 0x420acc1590021 0x594008415b82b6) (w 0x1a263d2801082cb 0x42350c7b50021 0x1f0c00846a58f6e 0x1b0e3df80108d53)))))))) (q (q (q (q (q (q (q (w 0x42366c77d0021 0x1eec00846d18f8e 0x463a080108de7 0x5d2004c00902e9) (w 0x3c0ba400d801a 0x5d61a184c8801f 0x132a263c343098d 0x135c0ba44c98686)) (q (w 0x131e26b84c682eb 0x134a264c4d70991 0x6bc47044cb89be 0x1c3e26f89b289a7) (w 0x22da31bc5870c6d 0x12cc35c471d8c0a 0x5a429685ae8d73 0x2b4a38fc9a70412))) (q (q (w 0x6c0cb473b81be 0x1df600f82c48e83 0x1e96006800902b5 0xcda3daca2d0671) (w 0xe4c53c47b78632 0x1efe1e685ac8f77 0x1f0e28785111159 0x1bb23e3c04903d1)) (q (w 0x7fc0f448b7800e 0x26ce188830d11c3 0x1a2a53cc00b017e 0x1be42ce4b03913a) (w 0x117622a845c960b 0x115e2e684570ba5 0x2c1e02f80dd0251 0x15f43104b0988f6)))) (q (q (q (w 0xfdc02383b09617 0x8244d34b0d87fa 0x1672587c5a70b5e 0xc8c3184b118496) (w 0x186c48c847a9627 0x246618f849b01be 0x2c5618d89f90671 0x167238cc42d0e31)) (q (w 0x2aec19c4b17930a 0x2c6e26185d29633 0x7a2483c90707cd 0x2c0c19d4b1d808a) (w 0x2c862c48620963f 0x17d2591c0dd0235 0x141c347c33b0d1e 0x2c962d685a7046e))) (q (q (w 0x422593c42d0b9d 0x10b458d4b29800e 0x70c4564b1b84ca 0x186c4f682fa9657) (w 0x2cbe28e8a8a965b 0x2c62598c2651171 0x169c2d7855d046e 0x180445e4b198a3a)) (q (w 0x2c162af8b04917b 0x25cc599c37108c5 0x18c1ad83e8966b 0xe3e218838e966f) (w 0x188259cc93b0db1 0xe4c31e4b3b8afe 0x2c0c19b463d8abe 0x2cfe2ae85ac967b))))) (q (q (q (q (w 0x24ec5a0c2370c36 0x18624b7caad12de 0x16dc30c4b438e46 0x2d1610185788b6f) (w 0x11f25a3c5510ab6 0x7c0ab4b498d76 0x2d265a48aac9697 0x2d3632586e30a2d)) (q (w 0x22b25a7c0710255 0x25ca2b3c5690ace 0x2d1a4b9c10101fa 0xc6c3974b478746) (w 0xc944878a5896a3 0x22de06088b694b3 0x47c08d80b90199 0x47e01084628173))) (q (q (w 0x10d25a9c1391295 0x240425c4a25944a 0x145e0d3851696ab 0xcda5abc89f0bde) (w 0x68c2f84b59827e 0x15aa28ac5150b3e 0x147c27e456b8de2 0x286a378c3670afa)) (q (w 0x181c3104a1b8a0e 0x2d7626686f096b7 0x29d244bc583112d 0x13342a84b5f8f36) (w 0x2d8e24b8b5e96c3 0x2d9622d84390b95 0x1b8c39a889316ad 0x145c2f94b578c9e)))) (q (q (q (w 0x193c37185178bde 0x16740fb86168c9f 0x16ec14981610ad2 0x144c34f86d3098e) (w 0x175c53985150bde 0x24ec39a88930e0a 0x144e39b8985155a 0x172a28ac33314e5)) (q (w 0x2dc2194b67885a 0x151a05bc5bb0b72 0x15422a3c43f16ba 0x12fa5aec56d073a) (w 0x175c5ab84070f36 0x234448087cd0faa 0x2cd23cdc4e70b22 0x1214244839f01e6))) (q (q (w 0x180421f8547072a 0x1f841ea879b0fbe 0x12845b187d10922 0xe7e251877f093a) (w 0xc8c30b81f90671 0x1f5425b82d702c2 0xdc1cb44b78f32 0x131401bc3e907c6)) (q (w 0x1acc25b80b709d2 0x1a6c34f862b0d4e 0x175c2f785110a1e 0x1a543e687d514e6) (w 0x1cd444987050c3a 0x23443578aad1276 0x12221cbc49d0942 0x1244300843f01de)))))) (q (q (q (q (q (w 0x2d5a25bc4a30efe 0x1f54203840d072e 0x175c24e84a10f9a 0xe7c1cb87d88a23) (w 0x1f4425b87df0fc2 0x14542ce439796c6 0x1f7444d85130abe 0x175c28884bf072e)) (q (w 0x128424e84b70fbe 0x1f843cc87cd0faa 0x1cd44498b630fa2 0x1cdc4c288d11202) (w 0xefc1db8536872f 0xede31886e6873f 0x12ea1cbc39716bd 0x144e30c851191ee))) (q (q (w 0x13fa28ac9030975 0x2a3a1c0c5050702 0xc645a9454794aa 0x2d841e187388d4f) (w 0xa841464739899a 0x1e6e1888799861e 0x78c52ac0f5061d 0x2d4e345833a966b)) (q (w 0x238a5abc0bd057d 0x29e25b0c24905b6 0x92419a4b638182 0x177c2ee856705b6) (w 0x1f4a5b4c61b0c32 0x147c5874397872e 0x167a28fc3490afa 0xaf25b5c4110496)))) (q (q (q (w 0x18c43864b6d850a 0x2dc6163833696df 0x129625384a506a5 0x2d125b9c60515ad) (w 0x2d162a8855b079a 0x186416385d50bf9 0x1b1c34a893b066e 0x2c6420084bd0d9e)) (q (w 0x193432e81ce9633 0x2dd63028af2839f 0x1f745bbc40d1145 0x2b425bdcb7516f3) (w 0x3bc3bf812b026e 0x4de0978abd12e6 0x147458c4ad196f6 0x1f4456887d29633))) (q (q (w 0x2de65858b7895a3 0xe345bdc60d0a6d 0x3bc359848b016e 0x128c24e877f0c56) (w 0x13143e887cd0faa 0x2ab450587350e0a 0x1ace53a8403080e 0x10b41c68b7b0b71)) (q (w 0x1dfc07784890916 0x1acc25e4b7d8946 0x1c14505890116fa 0x131439a8aad11a2) (w 0x1f6c3e88b790fb2 0x12f447b861a8d67 0x49a47bc4a3063e 0x128c3bf8b79828a))))) (q (q (q (q (w 0x2df653a840f0e86 0x1dfc251831f12dd 0x10343ee8b7d01de 0x234448084bf0802) (w 0x1acc30f86090f96 0x2b443e987d10fbe 0x25be0778abc8d67 0x1aca568c05f0251)) (q (w 0x1ace3e987d1026e 0x13fc27e80230329 0xb0c14f828e96fb 0x2e060c98b7f858a) (w 0x29d2597c57d165d 0x1f4c3598491026e 0xb1c2fe41378fa2 0x2e0e2b685508d67))) (q (q (w 0xd4a5aec60516b9 0x11941a945278a4e 0x148c27e4b8588d2 0x2e1e18d83368a47) (w 0xce25c4c0f30911 0x2dec05b4b8b8636 0x13420d0c1a107ae 0x196c0e64b7b8b06)) (q (w 0x1c142dc4b8d8c52 0xa0c1624b8f8e6a 0x2e4e0fe825a9723 0xe3a58acb150b3d) (w 0x4fc57f438f885e 0xe5c2368763172b 0x13d41614137826e 0x2e5e18d894a89eb)))) (q (q (q (w 0x1f4a27ac5fb09e9 0x2e543e94137826e 0x2e661cb846d0ec6 0x16c2571cae30b99) (w 0x2c625cdc57304ae 0xe1428f4b9d8636 0x2e7e2c786208a3f 0xc325d0c3c906a5)) (q (w 0x12dc5664ba3850a 0x1f4c1cb846d0ec6 0x4de09b8b990fa2 0xe5e2f282810b9d) (w 0xafa25bc6f90b3d 0x51409446f9850a 0x15b41a9476380f2 0x16241b584fc9733))) (q (q (w 0x2e9e03c812a974b 0x1c725d4c0790251 0x80c0f2471d88a6 0x1f6426284ec9757) (w 0x2eb61fb891f06aa 0x23d25d7c5970675 0xaac1864bb18b0a 0x2ed6252848a9767)) (q (w 0x1c725dbc04507f5 0xe6c5c1471d88b2 0x175c30c4b838b0a 0x1b2636484ba9773) (w 0x2eee12282490c61 0x6525dec2930cd9 0x1c2c2f04bbf803e 0x2d7c3e9470b8d3e))))))) (q (q (q (q (q (q (w 0x2dbe5b785e096bf 0x29325e0c3a707f5 0x223238bc2850e2e 0xf142d3488d8736) (w 0x15fc28e891f1787 0xe6c1fb4bc58836 0x279620d89e4978f 0x16aa51fc41f147d)) (q (w 0xd8458645ab8aba 0x1c7e1e2871e961b 0x290a5e4cbc3161d 0x9942e6471f8e3e) (w 0x166453184be9797 0x2f3e28e8ba4979b 0x121a587c507161d 0x13b25e8c46307e2))) (q (q (w 0x11045e84bd386f6 0x1244077812d1452 0x125c3e881370f9e 0x1f4c5af84a30efe) (w 0x1f3e0c98aea826f 0x2bae30084451711 0x2d7e0c9836f0a05 0x2a4a5c4c453088d)) (q (w 0xe2445d4bd5817e 0xd8c29148bb89fa 0xf141fb45238b12 0x12fc5d785f497af) (w 0x227448088930d16 0x4925d7c8d10e6a 0x175c4984bd981d2 0x2f7646d830c97b7)))) (q (q (q (w 0x1a8a5efc63905f5 0xbea139c2730ce6 0xf342d346738c76 0x147427e4be186a6) (w 0x2f9622d85e697c7 0x159a5f3c2ab0bf9 0x21022eec5df0bba 0x7425f4c4b50c6a)) (q (w 0x174a0e8c6290cb6 0x125c5cb454d8a9a 0x2e5e0ee830e8cb7 0x1b2a5f5c0e91265) (w 0x128c4a546cb8946 0xfc42474bed864a 0x1fe25f7c44108c6 0x77c1884bf185ba))) (q (q (w 0x125c4828b8a97e7 0x2fd658188e2920b 0xffa5fbc31f0c35 0x29141b68bf98902) (w 0xdb422988be97f7 0x3ac5f54bfd948a 0x2aee55d8b8a97d7 0x1baa5ffc1e30621)) (q (w 0xc8419b49f993f2 0xa6430c4c0185ae 0x18a2601c321066e 0x2e2a602c2390476) (w 0x302618d8c0791e2 0x1a9a605c6031615 0xb5419b46a78932 0x8ec0b04c0d862a))))) (q (q (q (q (w 0xe6c4474c0f8472 0xc3c15083109823 0x3c00689329827 0x175c2dc4c158fde) (w 0x30662078744982f 0x8ca60ac0091829 0x9541184c1b80e6 0x181c0ef830e983b)) (q (w 0x30862a78620983f 0x308e0a0823d1209 0x2d92612c5a30461 0x93c1184c27899a) (w 0x30ae04083fe9853 0x30b654b81990469 0x8d2617c0230469 0x2732618c2331396))) (q (q (w 0x2fc24249cd8c12 0x61c27f4c338916 0x16b42a18620986b 0x30e604483fc986f) (w 0x11da61dc3c10761 0x24ca48ac4bb122a 0xeb261ec0ff01f6 0x30fe2ad8553078a)) (q (w 0x3052620c96b07cd 0xa241864c158fde 0x8fc284868e8513 0x17d445284f08d1f) (w 0x662452c2dd0a12 0x17942e64c43835e 0x1c645404c458502 0x311e0c3822e8e33)))) (q (q (q (w 0x312618780bd0615 0x1f2447d80771831 0x312e06f89929833 0x24fc626c46d0edd) (w 0x6d40174c4f859a 0xc4c19c402f81b2 0x264c4f68a3098a3 0x1d41fc49ed863e)) (q (w 0x1c843434c5386da 0x1d41fe4c55914e 0x18042e94c5786da 0x316e36d84ee98b3) (w 0x317620c89611461 0xa3220fc41f07ed 0x1c445154c5f8546 0x2f422c84889457))) (q (q (w 0x5a4127897c98c3 0xafc163893098c7 0x2be63048af89263 0x1882632c7211461) (w 0x19ac10b4c678906 0xfdc51f88e898d3 0x1bac0e388ca91d3 0x28fe12586ea9197)) (q (w 0x1ca65188729130a 0x1dc3a7892d0822 0xc7c3028a5d0922 0x1e2c24786091002) (w 0xdfc07e8487094a 0x1f4506844108c6 0x2244d8820f0106 0xb0c49f4c6b9092)))))) (q (q (q (q (q (w 0x278423780d7164a 0x213c2d38b2f09ee 0x11641a983cd18d6 0x123c24386051472) (w 0x212407e8127025e 0x1104231837f06e6 0x2244d8807d141a 0x27344004c6b8106)) (q (w 0xcdc3c5831b094a 0x1c6c34a884914fa 0x14744f0893d0bea 0xdcc093812f0a0e) (w 0x110407e846306fe 0x26c4041807d141a 0x2394214471b8112 0xf04214493d8b5e))) (q (q (w 0x1164302848898db 0xb0a637c353075e 0x1c6c23789df01ae 0x49c5e18ad509ee) (w 0xd3403b8c6d06e6 0x118c1bf8c6f078a 0x20c506844101fa 0x212403e80891362)) (q (w 0x1bd451f471b98d6 0x213c20883e50d56 0x31bc1ce8a5d0e36 0xd541bf8c6b071a) (w 0x26c422080fd08c6 0x20c0448a0d0e9e 0x17c03e892d00ee 0x28d21f2c849041e)))) (q (q (q (w 0x23d4618471b8902 0x28340818a35147f 0xf944d88a410202 0xf9409689b118ce) (w 0x31ae5c48a449787 0x4b450c80ff1236 0xf9431086090c06 0x2e82636c8011786)) (q (w 0x2e86247848b08aa 0x30b40cc816903d5 0xbbc51f4c719862 0x8c38d867e947f) (w 0x40407e891b147e 0x31b45e183e5025a 0x30b40248c708e37 0x31d617382be98e7))) (q (q (w 0xff2462c4431189 0x52a61dc67f1876 0x213a447c0d7111e 0x221c38889f7141e) (w 0x174442884c509e6 0xd4c5c2845b10a6 0x5dc42483ed111e 0xdac50e836106aa)) (q (w 0x35c163871b1786 0x3c12680a4910f 0xf1c23782e10296 0x221c1fd83b1069a) (w 0x60c15f80d70706 0x31cc07480bd017e 0xdac1b08157099e 0x2f0c4248c3b06da))))) (q (q (q (q (w 0x4b438d8c6d05de 0x221e42683e50256 0x17f24fbc2e70295 0x22244fb82bf0b86) (w 0x8dc427852b0c66 0x23ac233814a8b87 0x27c0cc8a1d0b86 0x8c454b835506d6)) (q (w 0x12420083850cfe 0x2c0758a990096 0x5dc3108887000a 0x31b41778bc31092) (w 0xf94095812d0e36 0x8d40248c30910f 0x31b4177888713ef 0x1552443c3e5025a))) (q (q (w 0x2ad42e18a6f0b46 0xd540bb84010c42 0xdac0cc8a1d013e 0xe1433f8231152e) (w 0x2a6402580490c6e 0x2f0c002800b01d6 0x4b438d8c6d05de 0x170e44383e50256)) (q (w 0x213c5c288a510a5 0x1dbc0a582551822 0xafc231835501ae 0x2f405f8a1d185a) (w 0x21240ab8bd501d2 0x4ac096871b1786 0x8c40bb85c3110e 0x22141fe4a0f87ca)))) (q (q (q (w 0xdb4522867f110b 0x108c452884e98ef 0x11943b788530296 0x31e61aa817708ce) (w 0x92c23688890c65 0x213c608874f0296 0x100463c88eb06a6 0x3a40bb88870256)) (q (w 0xd841aa8bd5143a 0x31dc0ab80bf08c6 0xf9409685c31092 0xfea2e1c71b1786) (w 0x221c50785c31842 0x21241f28bc318ee 0x8dc0de8c088b87 0x4bc2e18233046a))) (q (q (w 0xf94096812b01ba 0x259c50643e598da 0x26c4095807d0106 0x1c6e1bf83728b87) (w 0x283e220888788c6 0x162c03e8083141a 0x4b25e1c58d1362 0x29045068c118202)) (q (w 0xf942c689b11786 0x31b621f85d29843 0x31e6132826f10a2 0x10fc2e582a30ba5) (w 0x31ec14585d298f7 0xf645404c7b887e 0x1a0c4c28a010b3a 0x8dc18f855f05f2))))))))) (q (q (q (q (q (q (q (q (w 0x213c4138a35045a 0x3bc3c580dd0b02 0x2774262880118f2 0x4b408182af18f6) (w 0x26c45e18a411842 0x161c52e861f0e1e 0xf942c6858b1442 0x1c2431d8ad287b3)) (q (w 0xf64569c42d0b7e 0x31e463d89dd098a 0x2884387861f055e 0x29042c38a5d0b16) (w 0x1e2c081880101ba 0x26c45e1812d01de 0x26ba1ecc3e50b1a 0xb141618265058e))) (q (q (w 0xf644ef818d135f 0x200406e85c3025e 0x4b4077878b0206 0x16344d88bc31842) (w 0x35c23743d987ca 0x118c22d85f906d2 0xb0c147843f0b96 0x157c29c4c7d858a)) (q (w 0x131463fc6831402 0x31ec63c89dd05fa 0x7ac0b78c7d13be 0x20041ec81bd044e) (w 0x1409680dd0206 0x170c5e18a411842 0x26c4510884f14ba 0x1c3c2c585810b0e)))) (q (q (q (w 0xbf61f2861f0b1a 0x27742628c7f13cd 0x31ec510883114ba 0x1c3c2c585810b0e) (w 0x37400382af0c3e 0x20c09681030ffa 0x6f417e84b31362 0x28fc6338a3487b3)) (q (w 0x4b408187fd000a 0xbf425989b10106 0x9bc5698a3487cb 0x40c18c87fc947f) (w 0x20c09680ef0f0e 0x26b417e84b31362 0x9bc51f822d046e 0x288452e89dd098a))) (q (q (w 0x162c2c383d918f6 0x1e1c1f2861f0e1e 0x37408180ef0ffa 0x12cc0038083025a) (w 0x170c09789b105fa 0x29ac5c243d9855e 0x290460887a887cb 0x12cc4d883d91786)) (q (w 0x7743cd49ad85fa 0x1ea4024812c947f 0xbf42598a41046a 0x2782569c3d91362) (w 0x26760a5899d08da 0x20c420c824b1629 0x278427f8ad50a0e 0xf041e28bdb0996))))) (q (q (q (q (w 0x121c1668605075e 0x50c252876b0912 0x2774097831b133a 0x12cc41589b10e96) (w 0x1104231837f06e6 0x1f403b8121141a 0x170c4d882fd15a6 0x1ea24cec9ad07b2)) (q (w 0xdfc63749ad947e 0x118c2478a6b147f 0x18244d6800b0882 0x20ac4ce87fd0206) (w 0xabc4d882fd0966 0x15341d7499d87b2 0x18040818a6b11b6 0x44c52d85ca8a9b))) (q (q (w 0x8b4187870f040a 0x153402381dd046a 0x10fc08186350912 0x1c3c11a454d8c02) (w 0x2c023804d18f6 0x28fc23149ad8c02 0x20ac31a8a6b135a 0x1534300843f055e)) (q (w 0x26c42e183d9133a 0x28322a6c2fd0966 0x26764d8810101fa 0x18d44d6ca6b18dd) (w 0x26b42474a3f8c02 0x92c4fc8b8a935b 0x296e097841913f3 0x297452d893d1061)))) (q (q (q (w 0x26b430486050ffa 0xdfc3a5837309ee 0x118c03b822b0446 0x20ac0ab84411482) (w 0x170c4d882fd0966 0x8ae1ec899d0a9a 0x15364f08a231319 0xf644ce89530455)) (q (w 0xb0c14f8c7c8457 0x26740c683d9858a 0x2f0c520812d0206 0x170c4d8861f0e1e) (w 0x188449ec22b13be 0x11641d78486931b 0x13fc2fd846f069a 0xdfc1b9818f0586))) (q (q (w 0x20c4a7844108c6 0x8ac4ef812d00fa 0x181430084cb127a 0x30c252dc9b1131a) (w 0x404090899d031a 0x24f411589df0b86 0x26c44c686050c12 0x26360c782c2927b)) (q (w 0x118c1bf80d706e6 0x1f4041894f0882 0x277c49e812d14b6 0x8ae4d885c30456) (w 0xdce0ac81570469 0x19fa2e1c95b0455 0xdcc1b68a450902 0x2242e1810101fa)))))) (q (q (q (q (q (w 0x31da2e1c22b0b1a 0x8aa49ec58d0112 0x2940a548f991f2 0xafc1e380d71506) (w 0x153c63883b11396 0x25a22a7c3ed0b1a 0x210400788a505c2 0x52c3b68255049a)) (q (w 0x8c40bb82bf01ae 0x153c11a8a97185a 0x2874231835511f2 0x2f5407480bd017e) (w 0x4ac2c6804b0f5a 0x24f4044812d12a2 0xbf425885c31076 0x35c0a5454f8456))) (q (q (w 0x30b411882bf013e 0x108c42048f98b1a 0x28ec095814b114a 0x153c33f88dd06aa) (w 0x8ac044812d01d2 0x170c17e84b10eda 0x35c4478b8512d2 0x2f416282bf02ee)) (q (w 0x153c3d6812d01d2 0x170c41d893d0256 0x8ac04482fd0962 0x279c25188a8911f) (w 0x1fa463985ff1086 0x163447c81bd111e 0x1ffc06e812b025e 0x100433f836b12a2)))) (q (q (q (w 0x1e2405e854f1476 0x20ec49e87ad01d2 0x170c1158089025a 0x163431082fd0962) (w 0x27c0a5488f8456 0x21042848632914b 0x11ac236841b108a 0x100446e8355114a)) (q (w 0x170c41d867f01d6 0x8d40bb82fd0962 0x223c0248231046e 0x153c51d858d025a) (w 0x8ae11580890256 0x4ac0938bd51249 0x6bc0ca42fd9362 0x1d322a7c4fd0a0a))) (q (q (w 0x8fc11e88410846 0x1db423688448b87 0x4aa447c2cd059e 0x2e9c3a6488b9116) (w 0x1db2445c88b0282 0x223c44548a5827e 0xbf450e88371362 0x223e05e86ec9117)) (q (w 0x4ac0938925010a 0x23e617e89b10456 0x1fa24e5c9cf05f5 0x2132445c8f91116) (w 0x2ad442648f9838e 0xbec13781c710a2 0x296e11587d305f2 0x1faa541c9250255))))) (q (q (q (q (w 0x8640bb817b058a 0xc6419c868b1132 0x1d3c3c5823d026a 0x1e450c80e9017a) (w 0x2a0c095812700be 0x1f4c4d882fd143a 0xbf6115888b0962 0x222e18c81350671)) (q (w 0x2912541cc4f0fd5 0x4044e44ad388a6 0xbf409389f11393 0x181447c8800962b) (w 0x16244c848f98c12 0x303c0e2862c9323 0x1a5431d833505f6 0x19e4370826d04ce))) (q (q (w 0xbe233cc17b09e6 0x19e42618c7912ba 0xdc45418a2102f6 0x211c40a846306aa) (w 0x277c11587d30f5e 0xdc4282495d8026 0x2f0e0bb817b1096 0x99413782c513bd)) (q (w 0x1a2c45382f91823 0x10fc4458c2193ba 0xc643a78463047a 0x1e2c038801f0042) (w 0x40c077899d1002 0x49c11587d301ba 0x222e17e8b150256 0x85c4e7c9cf05ed)))) (q (q (q (w 0x29465288216962b 0x2eae2ad8bab0aa1 0x1b340e383190cc1 0x49c08180ef0f46) (w 0x28a400886f30282 0x1fc02f888b05fa 0x295c4b3808500f2 0xbf411580790b0a)) (q (w 0x3082627c88b0966 0x295c2318339087e 0x7c01081390632 0x26743fe878700e2) (w 0x49c06e810301de 0x12cc17e822b189e 0x140a445c6211116 0xf3426883530712))) (q (q (w 0x295e24585570ab6 0x2882610c36b0a09 0x130c1aa83710cf2 0x277421f8c7b08c6) (w 0xc644ef801313fa 0x222e445812a8cf3 0x2e824fec52b0bf9 0xdf61ff83fb06fa)) (q (w 0x153a627c1010251 0x8f45284c6786d6 0x49c4a780dd0f3e 0x1bcc00886a9038e) (w 0x1fc03c80850f46 0x180430286091452 0x17c17e888b12ce 0x2674241811e8f3f))))))) (q (q (q (q (q (q (w 0x49c3cf888b05fa 0xe8c2ad42fd8256 0x13cc26286f30c0a 0xc7c17c8683115e) (w 0x1894279479f82ba 0x71c26286dc8c4b 0x1e7c2c286f30dbb 0x31ea3cfc17b04de)) (q (w 0x10b42df488b8c02 0xd5434084630e0a 0x71c262879f13ce 0x16142c486f30d4a) (w 0x253c499826f02b2 0x29465fc846293cf 0xd541b5879f0d49 0x222c35489e714a2))) (q (q (w 0x1e8c0ac894f1266 0x3f44b986cd02ba 0x37408180ef0202 0x1b760bd86dc8f3f) (w 0x15542ae84a3158d 0x1f4413786dd107e 0xafa4b9c22b0962 0x65c0b581ab051e)) (q (w 0x25cc3f489e796fe 0xd5446e836b09a2 0x12c02480dd07fe 0x12c43ff80eb0f12) (w 0x8ac3cf894901fe 0x2e2423149738b66 0x1fa436e835514a3 0x162441f8a1d13ce)))) (q (q (q (w 0x3742d989730b0a 0x3fc25887ff0fa2 0x25ce115879f1292 0x8ac25889930fa1) (w 0x2fe611f8214958f 0x5ec5638683124e 0x20fc4208a1d038e 0x3742c2857f0b12)) (q (w 0x2b1e11584b10fa2 0x1a0c49385c30429 0x264c258822b0fa2 0x1f4406e883f038e) (w 0x2ad42e1c22b0962 0x2a641ff88dd02f6 0x1e243e8804b158e 0x1e7c25887ff01d6))) (q (q (w 0x26ba46ec0ff0456 0x2a6455a85c302ee 0x3ac3c480dd025e 0x23743f480ff0ffe) (w 0x12c411582fd0f3e 0x237609789ae8b87 0x210450e823f09d5 0x16142bf8589107e)) (q (w 0x1ffc4b988430b86 0x37425887d10f12 0x1e7c4a480ff01d6 0x8fc3e945c38456) (w 0x37427549738456 0x2004075878b0fa6 0x8ac3cf894901fe 0x26be2e1884f12e6))))) (q (q (q (q (w 0x13442aa83cb1709 0x5ec3198889156a 0x139c4b9822b0fa6 0x1a0a319c4010b0a) (w 0x155c39d855d162e 0x279c37685ff04ca 0x24bc11586330fd6 0x1e2c41b804b0092)) (q (w 0x25cc07f880101d6 0x161454c840109ce 0x16141ff83551292 0x252402589af109a) (w 0x170c427822b0f3e 0x15745628a5a8c67 0x13444f385550fd6 0x261c18f86210bfe))) (q (q (w 0x12c02480dd0456 0x3fc40080eb0f16 0x2b124d7c9490afe 0x296e625849b063e) (w 0x2b160be81791369 0x31c06287c309e2 0x1dbc4578647021a 0x1a142b2856310a6)) (q (w 0x296c23284670d06 0x21344c38c4b063e 0x23ac1aa8449135e 0x18cc2bf8a9907fe) (w 0x1e2c40088b3143a 0x211c3d787d3106e 0x12c07f85c3102a 0x4bc4a4803101d6)))) (q (q (q (w 0xbf43cf892f01ba 0xc7c56440c58456 0x17444c385d51896 0x14c436e84cf10a2) (w 0x20dc11587d3143a 0x2ce430c40c78f16 0x173c26185d509e6 0xaca224c5ff0ba6)) (q (w 0x242c3b7810d01aa 0x1a14340846d0c8e 0x175c39d895f10a6 0x112442887b104de) (w 0x374097849b063e 0x20dc17e846306aa 0x213411587d302f6 0x3743c587eb018e))) (q (q (w 0xd5411586ed143a 0x69c45640c788c6 0x11441de81fb06f6 0xacc30c861b053a) (w 0x13c4086810f0982 0x191c480890b0e42 0x1a1434088a7115e 0x210c13782f90d06)) (q (w 0x20fc251831f0892 0x20e417e80dd025e 0x1f440bd88130f56 0x264a06ac22b0962) (w 0x210c2e885d518aa 0x35429886dd099e 0x12c43e887890fd2 0x1bb42318355018e)))))) (q (q (q (q (q (w 0x3a405e80bf143a 0x3140058bd51432 0x31606e822b0f3e 0x31e3758a630981) (w 0x128c192890f1461 0x71c60440d5825e 0x3543c480ed0ffe 0x12c411f80dd025e)) (q (w 0x2ad42bf883f1082 0x24bc22387d117fa 0x291456980070456 0x35625882fd018a) (w 0x229c42c89930f19 0xcdc20e868b06a6 0xb1c06b814b0636 0xe1417e812f057e))) (q (q (w 0x1fcc137887083f7 0x229c17d82f9038e 0xc6c11f83390d16 0x111e25189ec853b) (w 0x1e32224c7570e7e 0xd4c11f885909d6 0x229c17c4451883a 0xce40fd868b04ca)) (q (w 0xbf4097831b053a 0x161422884490482 0x10fc24083f9070a 0x291406a80ef17f6) (w 0x3740628ad306da 0xa76120874683f7 0xd4c251841d018e 0x7ec40287831012)))) (q (q (q (w 0xfe41c284010b0a 0x40c0778bfb0902 0x2b4c1b68a4501aa 0x7ee17e812f018a) (w 0xd4c62e841d0e85 0x1f2c3ed831f0946 0x8ac0fd877f0fae 0x3bc0818ad3025e)) (q (w 0xfe41c28bfb0b0a 0xdb452280d50902 0x1e3a0fdc2fd018a 0x1f644038867088e) (w 0x40c06e822b03f6 0x2fec2c4858501de 0x264a0fdc0c501aa 0x1e4c40584a31152))) (q (q (w 0x10040fd886f0fba 0x12042c2857f07f2 0x35408180ef17f6 0x291406e812f0456) (w 0x35617e80c506da 0x25cc17e812f1811 0x200411587d3038e 0x213c2c2884d01ba)) (q (w 0x3144248bfd0afe 0x29643c541fb81aa 0x7ec08180ed106e 0x15fc426884f12e6) (w 0x3544248bfd0b0a 0x31617e812f018a 0x219206ac58516b5 0x19ac10a41fb92fe))))) (q (q (q (q (w 0x1d3c258874c883b 0x1dbc258876c8893 0x1f4c25887d088a3 0x170e13782b289d7) (w 0x137c2708ba510a9 0x1e7e11f8afc8c67 0x1ec63f584b10fd1 0x2a4a275c22b09d5)) (q (w 0x1f461b588b3110a 0x22162298461117d 0x22a642784b11081 0x23ae42884b11085) (w 0x243e1a184d71369 0x252642284b110a5 0xbda4afc36b0a05 0xc7c262826f0c4a))) (q (q (w 0x1896439887913b6 0x2122062c0c50259 0x2e824d7c82b0966 0x10fc4ae49b5870a) (w 0xbec13788f913ba 0xce434588a705f2 0x297c17e812f0632 0x20044ce80dd0456)) (q (w 0x26c4077878b0206 0x3140968973055e 0xf6c63d89dc92bb 0x297451084cf02f6) (w 0x26c430f857b0afa 0x209c400822b14be 0xf6c51049ed855e 0x132c2318bc306e2)))) (q (q (q (w 0x18042418a5d13ba 0x1944f686210c0a 0x20044ce822b14be 0x27b641389b10206) (w 0x1dbc18c82cd13ad 0x4bc4f6874f028e 0x40c40080dd05fa 0x275e4d880ef0f16)) (q (w 0x23e40e38af314b9 0x257442789d711f3 0x40c400822b14be 0x257606289b1025a) (w 0x200411588f914bd 0x2dfa47cc9b10206 0x275e3008483146a 0x13cc29e8a0b0db1))) (q (q (w 0xf6c26283e107be 0x5dc51a843f13ba 0xf6e1158a5f1362 0x15ec52e84cf07b2) (w 0x23e458586211442 0x275c413880105fa 0xf664d8899d0206 0x27ea1efc8dd05f9)) (q (w 0x2bb434185fd130a 0x15e418f834905f2 0xa8c0f285590aba 0x99414782bb02de) (w 0x25cc40089af0456 0x27821f0c4d1109e 0xbf409782e10d1e 0x2376163822b14be)))))))) (q (q (q (q (q (q (q (w 0x15c42ac81bd13b1 0x237400482ed170a 0xf8415f82c701ae 0x213c4d782fd025e) (w 0x10fc2688a210312 0x20041ef8193146a 0x71c1ed43e19362 0x288424083e114ba)) (q (w 0xf641ef8193146a 0x1e2c4ae89df13ae 0x8ac52f8801104e 0x3bc081899d01ba) (w 0x3144d8812d0202 0x297c2238a5c87b3 0xf6e25988310456 0xa3c15f82c713b1))) (q (q (w 0x4bc11581e502de 0xc7c59643e185fa 0xf842ac855d0946 0x28d421f84d107b6) (w 0x12cc3fe83df0326 0x18fc02943e19362 0xef405684190c4e 0x43c08682f90982)) (q (w 0x1cac324863b1202 0x128c18f861b0e5a 0x6fc0e285590aba 0x20c41ed83e1037a) (w 0x8ac52f82fd025e 0x13443d388110026 0xf7c0c98a35087e 0x14e4d884b30ffa)))) (q (q (q (w 0x1d2a056c57b1755 0x23c0288401014a 0x86c08784c1046e 0x249c3238901042a) (w 0xc7c4c986830d0a 0x2b452e81c70946 0x120421f84d100a6 0x5dc00d8193146a)) (q (w 0xbf409789d707be 0x267406e822b14be 0x1e1c08187fd0202 0x4b407783d90966) (w 0x288200dc0c51362 0x118c1aa83710dba 0x18042418a5d13ba 0x8ac52f89b10c0a))) (q (q (w 0x17f2028c99d01ba 0x288c33c40538bce 0x8ac52f82fd025e 0x1e1c3d388111052) (w 0x1ff406e80ef00a2 0x26c408183d90966 0x4b44ce801b13be 0xb3433c408f818a)) (q (w 0x297c4d882fd025e 0x11b43b589df0456 0x6c4ef8051011e 0x20443d387fd0f0e) (w 0x3bc1ec84b31052 0x4b406e899d0206 0x26c452080c51362 0x12cc3b7401b818a))))) (q (q (q (q (w 0x12cc41840518ed6 0x28e42d8408f909e 0x121c04789e10bf6 0x157c21685d70586) (w 0x8dc0bb838d0aba 0x14f429c85bf0b76 0x280438282170436 0xbdc3418681124e)) (q (w 0xbf400d812100be 0x297c0e389af1362 0x1bb2056c31b0456 0x2b41328c11003e) (w 0x2884262801b0456 0x27a413789ce815b 0x71c18d80ad13be 0x8ac52f801b00be))) (q (q (w 0x265c2df40ad9442 0x198c50589bb0a7a 0x2742062c4c513d2 0x11044e68c6114d6) (w 0xc4418782a1051a 0x17c4ef80c5037a 0x297c17e801b0242 0x26c430489dd0456)) (q (w 0x118c010871a821b 0xf66236814a877b 0x12440898bb913c2 0x283403580470916) (w 0x182400d82fd0242 0xc4c4d880ad1246 0x7c5b882c287b7 0xc3c141831307b6)))) (q (q (q (w 0x1824090812f0622 0x2b4491810d1362 0x1cc439087090d2a 0xbf41de842d0b7e) (w 0x277451084c50036 0xbf4097833687b7 0x17ec2d843df858e 0xf7c30785f313c2)) (q (w 0xb0c4da808f058e 0x7f40bb838d0abe 0x86c29e85390406 0xf6c0de804503d2) (w 0x1a543358a010e22 0x16fc38487070e62 0x297c090805f021a 0xef421689af0456))) (q (q (w 0x1314298801b05fa 0x2b449186091442 0x2382086c9b113ba 0x994188830d008a) (w 0x2b44918609021a 0x6c090822b13ba 0x2b629889b105fa 0x11b4047879f00a1)) (q (w 0x224c345854d15e6 0x277c4f486651132 0x114506801f058a 0x4bc1328311037a) (w 0x8ac52f812100be 0x18144ee84411442 0xef421f80ad14ba 0x4364d8801b05fa)))))) (q (q (q (q (q (w 0xd5c1bb84c1104d 0x186c2b3850b09e2 0x14424582d10922 0x2bcc236839d011e) (w 0x135c2ec85db170a 0x153415981550686 0x1b6c48085bf0b7a 0x26ec49d88931216)) (q (w 0x27a433186650cd2 0xb1418989df02f6 0x48402f812f061a 0x28844d7822b14be) (w 0x297430289dd085a 0x6f4086843f015a 0x11040228a0d003e 0xbf400d89b1077a))) (q (q (w 0x11a457989fc85a3 0xa8c33288930a9a 0xa344f4816b053e 0x8ac52f805f13be) (w 0x18144ee84411442 0xef421f80ad14ba 0x27821edc9b10036 0xb1c00482e51492)) (q (w 0xb441ed82c304f2 0x1140ed8a0d003e 0x110421689af037a 0x10fc0568a5d13ba) (w 0x4344d8801b077a 0x15ec44d808e85a3 0x1c8430b855d0aa6 0x175c2de87310e22)))) (q (q (q (w 0x13444ee842d1442 0xb441878313021a 0x10fc0568a5d0c0a 0x6c09089b1077a) (w 0xf342ac410d85fa 0xf6e302839d0916 0x4344f083df970a 0x13444d7812105a2)) (q (w 0xef421f80ad14ba 0x4364d8801b05fa 0x134405683df14b9 0xef44d78121087e) (w 0x2b617e801b1362 0x5ec1378a230ce9 0x2dfa168c22b14be 0xb421efc9e7003e))) (q (q (w 0x86a168c9e10bae 0xb4405681bd139e 0xf7c4ef817b04de 0x17c08689230636) (w 0x10b4510822b14be 0xef421f89dd0882 0x312056c9b10036 0x8428240c5838e)) (q (w 0x175c2f8410d803e 0x1d3c259874a85a3 0x111e304830e87c3 0xce41898b8b1246) (w 0x26c417e8121025e 0x1ac1f0823d008a 0x271a241c22b14be 0xc444f0842d04ca))))) (q (q (q (q (w 0x248c28e860915f2 0x85c0bb81c709fe 0x1a2c44c87310432 0x132c1f0823d0906) (w 0x11c022863513ba 0x297c090805f00d6 0x26c4056857d0456 0x120e52e82fd0036)) (q (w 0x434231843f0995 0xb745ed454d8042 0x248c28e831b13c2 0x28fc30489dd0b5e) (w 0x11042318367135a 0x51c04a8051141a 0x120c2a6808b012e 0x26bc090812f0456))) (q (q (w 0x6c4d880ad0afa 0xd9c4d6405185fa 0x2dd4028436788c6 0x104449540519362) (w 0xc3c49144838832 0x85c51881c70626 0x1bfc37b866b1276 0x18842c18a5d0dd6)) (q (w 0x48402f848b0922 0x11c05689b105fa 0x8ac52f8241008a 0x2c03583e10906) (w 0x6c028808f000a 0x248c4658a5c8a9b 0x120c2a686090c0a 0x2c03583e10482)))) (q (q (q (w 0x26c400d805f000a 0x144047822b14be 0x71c11f86608907 0x18144918a5d0636) (w 0x6c02f812f0c12 0x8ac52f89b105fa 0x2a422a6c051011e 0x140c52b8389073a)) (q (w 0x6f40e38a5d0b06 0x17c18d8c11162a 0x7c21f89dd086e 0x1c41f082410042) (w 0x15341b38441141a 0xbf409089af015a 0x23c00d84831362 0x159e1158a5f00a2))) (q (q (w 0xc3a2b8c54d0c41 0x19ac10b81bd18a2 0x141c2cd86ff0d2a 0x2974265855f0a02) (w 0x159c49185710b06 0x7c21f805f025e 0x1c41f082410042 0x15341b38441141a)) (q (w 0xbf409089af015a 0x23c00d84831362 0x1461158a5f00a2 0x862047cc690dc1) (w 0x285c0bd826f0e06 0x1bb453c84c50f62 0x110c060824111d6 0x24942248a1f143a))))))) (q (q (q (q (q (w 0x17c11584eb1152 0x16242bf808500f2 0x1441fa8463085a 0x9bc06240ad8036) (w 0xf860e389c2818b 0x1a9406283110f45 0x56451489330de6 0x2fbc354894f02b6)) (q (w 0x16241f980ad0c6a 0x48402f86210b0a 0x144042807f05fa 0xf843d140ad8036) (w 0x28a45d886090de6 0x17c09789250022 0x21403c807f05fa 0x21d2062c01b00a2))) (q (q (w 0x1d6c54584c10832 0x1314283886110a2 0x1b6c48084f309e2 0x71c4f486650cd2) (w 0x1e402f82fd025e 0x124430f801b00a2 0x293c31243f382f6 0x2ee415984f10baa)) (q (w 0x24ec48586db0d0e 0xc7c13786630cca 0x8dc12089a48907 0xf343c884830432) (w 0x21343ab8353094a 0x8ac1f9885910e2 0x6c028807900be 0x124430086090c3e)))) (q (q (q (w 0x16b440543f382f6 0x19ac10c82370482 0x13141e684f30dc2 0x20244db880d06a6) (w 0x17c0bd83f3100a 0x187c02883d50036 0x289a1f9c6010c12 0x26ec26085bf082e)) (q (w 0x2eb436f86d91202 0x31743ee8a8b0a0e 0x1dfc380831f0bb2 0x1294262826f0766) (w 0x1f6c3ef874306a6 0x1f343e987d70f96 0x4bc11583f30faa 0x6c028807905fa))) (q (q (w 0x180430484710c3e 0x21a21f9c47f0922 0xc7c62e8b15137e 0x71c13783cd0f1e) (w 0x219c4358353094a 0x212c3ec88070eaa 0x4bc11583f30c66 0x2ac30f807900be)) (q (w 0x116424886010c12 0xd841aa812117a2 0x1104028846307de 0xfce17e801b018a) (w 0x141c11b808f09d9 0x31743fa8a8b0b5a 0x13141e68781063e 0x1fac1a984a5038e))))) (q (q (q (q (w 0x1fc43f987e30fee 0x8ac3f787c90e8a 0x187c03c805f025e 0x116424886010c12) (w 0xd841aa812117a2 0x1104028846307de 0xfcc17e801b018a 0x21641f08804811f)) (q (w 0x52c25287d70ea6 0xd8404782c301ae 0x11043048bd108c6 0x48402f812f0456) (w 0x6c028807905fa 0x2c32047c0ad018a 0xf821f9c349070a 0x13ac17e805f025e))) (q (q (w 0x6c02880790892 0x86223fc08f143e 0x1b843358483847a 0x5ec260c35509e6) (w 0xa0c06087b108c6 0x1e422484eb00be 0x1302280c01b00a2 0x14403c844900be)) (q (w 0x1306275817b0036 0x22a420d8bd70b59 0x13ac30f82370482 0xd7406982b68a9b) (w 0x17f434b8451058e 0xde44a4862b08da 0x175c2ec833d0a0e 0x13cc27784dd0baa)))) (q (q (w 0x26ec48586db0b72 0x153410c86630cca 0x10b422983530766 0x1ec40bd84c108c6) (w 0x23ac26285010dda 0xfcc23f8a170c06 0x13ac2248a1d143e 0x17c115808f125e)) (w 0x144042807907aa 0x2b4062861f0036 0x11f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,1163359),(23,109963579097225),(27,6775141880085588885621298107613254),(40,1687647),(41,9187568547374757773492),(71,128658296848479),(86,2048095),(91,111838108835827811588194388),(92,544757697290793403921059741836),(98,16845520991),(99,34156102444244794788413472),(106,15772278971),(134,1071983720074961031),(143,14094033031),(145,84672664182923),(155,11677712430),(166,80273610948643),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(176,14905419600110310195234),(177,92918531571846),(178,95117554827398),(179,99515601338502),(186,194621209362531),(191,10847144907794660253702),(192,10847144912192706764806),(202,819750800968704134),(203,1035923583082487942),(204,1035927981128999046),(205,1035927981531652230),(208,1247046469598402444110914919839952431605977935049799202810015844524104),(230,10994520702001000833034),(231,2150183021712667094620374800023562),(232,2150183023526277184971203076702218),(242,837765199746654346),(243,1053944579064430763),(244,1053937981860438154),(245,1053944578930204810),(246,1053944579064422538),(253,15369437304),(277,1433695),(303,131953275027600),(304,8080610766820489085070),(305,1080963428250878096),(313,16617053857906804222975521130776256530),(314,11289920813158069854226),(315,2312442300355490579888528234397714),(324,9224466514930870468755),(325,837769598330101906),(326,1089971177462849682),(327,1089973376486105234),(334,6862837375892594237487),(339,136355885252793),(360,1693419988063158328),(373,136351858475181),(382,1310815),(419,14794739153262386675778),(431,1468229558448218118),(435,619039843521474583676897673354),(441,8781438389294415822982),(446,619041959141658907628417532046),(448,1071983720075436198),(449,109412682498185),(455,2332724719933924086383570313297926),(458,75566497793053148128592076),(459,9224493566766748229813),(463,1630361895557636173),(475,13318999609771288756258),(478,126457931743375),(492,136900003463312),(493,8670987648569556943002),(495,73148498426729119146459279),(496,3947868969992529780750),(498,9224493558521015189658),(526,1950085030084952102),(527,8892402614052329169094),(528,1026937277300465809),(533,8855509125904641163406),(537,1522266157712302098),(538,1522279351851835410),(547,986391685037899930),(548,119856431882256),(555,1126033512673747122),(558,1126033512673812693),(565,15302492313),(577,1360112928539418638),(594,1026942225773822109),(597,14832844956),(598,12987016787982039646225),(603,508963938806399024),(611,194620672491619),(612,194621209395299),(613,16242262243),(615,15705358563),(616,16242229475),(617,136355079839911),(629,14630510638),(634,1121524415823896759),(648,1715924790651093024),(649,4280081525947691925536),(650,1445708813008863264),(651,113652309244507547402813512),(652,13282196222757367775272),(653,13282196226605859799080),(655,132506856513737),(657,1121523315976560841),(659,9187564044325960188108),(661,1080992019110232232),(662,1117020816129196200),(663,1117024664621220008),(675,1094477526070542490),(678,621511793816305288586774061073),(679,71939609680754869359984774),(693,14610325769466728251436),(698,131957302050988),(699,1067481769849888940),(700,131957301805228),(725,8892402627796626964589),(731,14020043460559512240179),(737,11437499272096421175334),(750,2454461274167221145002836253540386),(752,13724918087124272185396),(755,134706416484532),(756,136355885252788),(782,3539038),(785,14351864145614343323654),(787,14647012050793696149510),(788,14315123789751604543522),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,15369625702),(794,133605361270938),(795,129204361674891),(796,2842939),(797,3547451),(798,279806791112572900514021892156),(800,3186971),(802,3318043),(804,3547421),(805,14499591230488700059682),(806,14647165183078376472610),(807,62476170260689030679343860028145205314),(808,15973703867),(809,3187043),(810,96218006110347),(811,3186983),(813,3579091738696364720160),(816,2213825487468602064910),(819,2482270),(821,3547439),(822,282280554095039643588122443794),(823,12550668435),(825,1950091627960025114),(827,2547806),(829,3547447),(830,1914089222441615402),(831,113813011087535),(836,80273610948675),(839,4464621029224211669024),(842,3547457),(843,3187015),(844,2028448957264014187361744988487686),(845,14647165200672710262850),(846,3318091),(847,14942313105852063088706),(848,80273610948709),(849,15052993570294320398402),(850,1035908187906162790),(851,3579091738696364720157),(852,1089951383434608754),(853,3383631),(854,3481935),(855,3514703),(857,136905574121529),(860,4169401060405050687502),(861,3416411),(863,2842718),(865,1080944184179867760),(868,1697910392141611040),(869,436900844659802141),(870,702641815480746012),(872,1116972981198831736),(875,1035929630799093894),(877,3449191),(884,2974017),(885,1657386792460615728),(886,1035928531555958918),(888,132506655146185),(889,1053922586415644778),(892,133603213639863),(893,508966138500857936),(894,9224430503728185491661),(898,3449203),(901,2434178864865468816033824912195636),(903,16040878255),(905,3121529),(906,36574286124868479421448224),(907,8966153550553756844166),(908,896344155309446778159685591114),(910,129207314849999),(911,5030634340744270197681624243069128),(913,3121246),(914,63778922938460),(916,4169446096401391386641),(919,51681073430560),(921,226507180834876),(922,3440734),(923,3473502),(924,5071204111711804489546561457176782),(925,1414180314733232157),(928,1035923583082487945),(944,684627416971264024),(945,113809990828177),(958,100617260490887),(972,619043166554678859631886024850),(973,75566792792319196128297106),(975,11806425144171730042905),(977,837749804301860922),(978,8412526043962317013138),(980,927821796849270862),(982,981864992377716826),(984,119858982019126),(986,11806997166751857737760),(987,1441184320109936669),(989,3948026620722459328591),(991,8892402621749313249456),(993,20106703344301110340738612848971055138),(995,1053937981860438171),(999,8781690634858376126599),(1000,1071983720209703054),(1085,783705507583754289),(1086,95667176218673),(1087,12322934001327489499206),(1088,196819561537603),(1089,196819561537571),(1090,1071982069801410702),(1091,126457931743366),(1092,1117019159009239136),(1093,8966135553747634798738),(1094,8781708638811390615694),(1095,8486326528306117238918),(1096,238048025903136),(1097,3449209),(1098,136353670635672),(1099,1094503917638443206),(1100,3383599),(1101,1693419988130340967),(1102,3383390),(1103,66528238878776),(1104,436900847076114464),(1105,53332622835744),(1106,981868288160776225),(1107,3383611),(1108,131956025983071),(1109,8855473062466563088465),(1110,2028448957264014187371642338213922),(1111,3481959),(1112,1914086473058533414),(1113,127007486197902),(1114,66527433572408),(1115,1035943925054292115),(1116,12282380345),(1117,74962256325246109626417350),(1118,133605428519114),(1119,8781677116362912743566),(1120,5030631863655117981070903338188838),(1121,133603012305043),(1122,1126033512673271955),(1123,8781708627814261244046),(1124,11142297321521979711530),(1125,34156102367665457033764878),(1126,1441214006924009504),(1127,8855419025868775497821),(1128,3506270),(1129,10738688139),(1130,1080949679992578107),(1131,12987016787982039588881),(1132,11142315338119512449038),(1133,1094477525801844870),(1135,1396182408629731366),(1137,175925820325936),(1138,1130536013192077488),(1139,109962371203209),(1140,72846562308897770688823494),(1141,133055537627231),(1142,619041959436878853357566247051),(1143,837771247731761298),(1144,1445688469694529562),(1145,8781695141208057634991),(1146,15973834971),(1147,32644576221327636767703069),(1149,819733752497750062),(1150,10738704531),(1151,1310747),(1152,3514721),(1153,2892097),(1154,29319919523412165397970976),(1155,423382350740144142),(1156,2744623),(1157,3449143),(1158,3121473),(1159,245127845437653925773738852358),(1160,707150362641645626),(1161,3383643),(1162,29319919527921813883011104),(1163,3416379),(1164,3984920108318981578781),(1165,80273610948704),(1166,837755852756664378),(1167,127007553347786),(1168,3579028681705518579744),(1171,3481903),(1172,2066247026330824744974),(1173,657604169670852686),(1174,78621524475950),(1175,15369715807),(1176,6752310038239606439968),(1177,819735405792378934),(1178,423364756406321166),(1179,127005875388591),(1180,16779108527),(1181,3416445),(1182,125358218535047),(1183,136351656443961),(1184,1071970522580246698),(1185,1126033512875180210),(1186,137455262802098),(1187,9224214307851964899467),(1188,136354072559711),(1189,3579091739246187642912),(1190,14698373262),(1191,100615112966278),(1192,102814740168794),(1193,11745312907),(1194,12550791307),(1195,8781708645408595034254),(1196,8781713157803979792559),(1197,13892968602),(1199,1071984270166843558),(1200,1715924790516776992),(1201,1094504467595583658),(1202,2213825487468333629454),(1203,14698152083),(1204,9150283194377475915866),(1205,2892111),(1206,8781690611216728539278),(1207,14698127393),(1208,128653330300989),(1210,1053905541636317280),(1211,137455262802130),(1212,932347939015483531),(1213,4888650044064936480041814698885254),(1214,614091106047893552814687125672),(1215,16711983288),(1216,102816686727315),(1217,132507124703408),(1218,3481969),(1219,119857237196893),(1220,9224444022772263788717),(1221,131957301846188),(1222,127005942538415),(1223,3383659),(1224,1040445877024571527),(1226,1441182670238515217),(1228,10537353369),(1229,522468138336845856),(1231,8486484158686758821927),(1232,3121515),(1233,1661891490995650610),(1235,130307833036972),(1236,1126002723596443802),(1237,226503422312480),(1241,75566497644411818020651146),(1243,837748151007264784),(1244,842258352066740240),(1245,3416435),(1246,3088755),(1248,11142315338119445266446),(1249,2176927492972105310222),(1250,3121521),(1251,1666398390298755122),(1252,120406926213216),(1253,1364623676401860634),(1254,990912328639144083),(1257,121510196510876),(1258,136349642858551),(1261,9150422825756194070571),(1265,1126020867820241083),(1266,1085492868750647503),(1267,73148498426729119146459270),(1269,13208332681418425950255),(1271,9224444022773874024587),(1272,13892845703),(1273,9224444022773874122891),(1274,1441218404903419936),(1275,71939720181062681064857742),(1276,4169446089802912104465),(1278,75264635363109004216041640),(1279,13651108582383788974135),(1280,3481963),(1281,1071960626908471438),(1282,1071952929991499918),(1283,11585073225236054728730),(1284,13355929156954310008879),(1285,3416427),(1287,1035948324644085894),(1288,8892402614052262035598),(1289,1950091627960090666),(1290,11437445227251558137903),(1291,119859250454586),(1293,1085498366039531625),(1294,126458467762271),(1295,128657491050591),(1298,282280555201983913344918634514),(1301,226515032678456),(1302,131953073455153),(1303,131951059410991),(1304,1711429987989159996),(1305,13892796551),(1306,14094229639),(1307,125359158296776),(1308,15302631633),(1309,114363102478511),(1310,936862535503896711),(1312,14698045582),(1313,614091106047893552814687387848),(1314,14094557319),(1315,1116994424494465176),(1317,87971266175115),(1318,133603213631654),(1320,133055538315410),(1321,8966176068551893532811),(1322,9224218816400468451467),(1328,1126033512271143066),(1329,3023201),(1330,1058466322915647686),(1331,1720521),(1332,8154384215269987958920),(1333,1126020317460406426),(1334,1094498968359362743),(1335,133056142303399),(1336,101167352160403),(1337,66528171769912),(1338,53332622934048),(1339,423388948615282714),(1341,53332421525578),(1342,175925618802717),(1343,1126020315983863986),(1344,1630365194696540234),(1345,12214599737),(1346,9187564047074940551344),(1347,1085498366040080489),(1348,931027632500577751654765690905),(1349,72846562335930364978766032),(1350,1126034609567867050),(1351,16309403835),(1353,15503868111),(1354,1558298803491651610),(1355,932341341543014542),(1356,1071971074416271499),(1357,3579082731498653351962),(1358,10268844174),(1359,13892788369),(1360,1657391190910009385),(1361,9224471048769685119159),(1362,13577312604388663763017),(1363,120407261945998),(1364,8892402627248079167657),(1365,12986944728737727979552),(1366,3407966),(1367,53332622442525),(1368,53332622925856),(1369,16309403883),(1370,16309379279),(1371,16779141327),(1372,13892796555),(1373,3984911084076289884192),(1374,1261601),(1375,8966176068551625236614),(1376,423371354281492506),(1377,423370803921633306),(1378,17115838850114959986196219847254360074),(1381,10335928353),(1382,53332622934041),(1383,1071971074416656519),(1384,10738679823),(1385,14295883911),(1386,9187564047075276284112),(1387,16779141351),(1388,109413756493959),(1389,13577312604388260962352),(1390,53332622934096),(1391,544999334170386526),(1392,508960090515800143),(1393,9224493566767821938866),(1394,100617193595046),(1395,16309379303),(1396,8781695141208057634985),(1397,1094495670428213395),(1398,8855486620552901755047),(1399,75567014405474952301674706),(1400,16309428459),(1401,16779190507),(1402,3514715),(1403,1310859),(1405,614091105974102072920221810888),(1407,6510305312),(1408,12987016787981905428497),(1409,2629726),(1410,508965588073840688),(1411,10737639439),(1412,104577986778157959283818511),(1413,16779190503),(1415,8892402628896138821737),(1416,1657386792527724561),(1417,15089887045795744907298),(1420,5050916750347810588588703731908640),(1421,1126033504149856307),(1422,1053937981860438159),(1423,51680804995104),(1424,16779108559),(1425,8117414157133615824923),(1426,72846562344924362911973408),(1427,1126034063570124883),(1428,8043618171440365387911),(1429,145657470096019569166547312004427082432546),(1431,75264524655623515829674192),(1432,12281389107),(1433,15503868039),(1434,9224430486133851529355),(1435,100949106390483070995275783),(1437,16779190479),(1438,51681073496096),(1439,1085498366040080493),(1440,114856845266004366298939441),(1441,63777983397948),(1442,75566719235055623102767306),(1443,619042563973575664457735594188),(1444,423388398255423514),(1445,91819019985034),(1446,2271889873848535090615370251567138),(1447,10738606215),(1448,51681006321696),(1449,226503153811488),(1450,1932097572764876880),(1451,101167351947411),(1452,1441205211099496473),(1453,15973834939),(1454,8892402629447102718157),(1455,8781695141206782566535),(1456,1441218408795824169),(1457,9224425995178608017555),(1458,137455262777557),(1459,1126034063570518099),(1460,63144820470472317848695823777978089506),(1461,1657386792259280913),(1462,1094477526137757862),(1463,2434178864865468816020628893401122),(1465,15772475611),(1466,16175161563),(1467,508960090515693600),(1468,10537353361),(1469,133056947904739),(1470,71939646596776408078729384),(1471,1089973376687325330),(1472,8929264565456209068167),(1473,9224457533572756660429),(1474,16711975116),(1475,175925820325920),(1476,133055538421906),(1477,175925820260384),(1478,2028384577127457100133599765872650),(1479,522480785271013458),(1480,102816619479187),(1481,797232803033186448),(1482,6510305305),(1483,9224218816400803971211),(1484,8892398125847609508040),(1485,8892375593004521857169),(1486,5050916750347810588588703731900448),(1487,9224453029423641903278),(1488,75566276427615165891543194),(1489,9224466514930870706330),(1490,127558852821199),(1491,13892845713),(1492,113810192154769),(1493,619041959399944847107890200714),(1495,4464621025928226996256),(1497,9224475521579966939290),(1498,75566276427611317466275994),(1499,8781587041621250498699),(1500,1711434386572542012),(1501,15089945614031377539106),(1502,282280554205729115229634494482),(1503,819750800968704143),(1504,8781708639361280622731),(1506,1121528813870244045),(1507,8781708639361281138886),(1508,8892402628897749467339),(1509,1126034063570518067),(1510,34156139369260889317965856),(1511,1121528813870399695),(1512,8117553796213210562703),(1513,13208332681419164295238),(1514,127007485812883),(1516,87971467518094),(1518,75566829690313690879967366),(1519,1562782060006162458),(1520,596759038582136555363808968904),(1521,9187564047074940698822),(1522,16443654324),(1523,1121523863249158325),(1524,73451098888555897589325903),(1525,819741454247182390),(1526,436900844122931229),(1527,9224358438982959390863),(1528,1116992766971658265),(1529,9224430485583491883162),(1530,51681006387248),(1531,1711427238203187229),(1532,1360149213027319846),(1534,1071982069532442759),(1535,9224430485583491711115),(1536,175929981050912),(1537,1711543786435682336),(1538,14315123789751940145186),(1539,2213875027614258954266),(1541,133606837903547),(1542,1441184319908610073),(1543,14905419600110645796898),(1545,1126002723327918234),(1546,819754099772031030),(1547,1666398390298886226),(1548,6715258910908740976686),(1549,8781442908838572466311),(1550,8892402596457995182222),(1551,1058449279075868826),(1552,1071983720075485350),(1553,29319919523412165397962769),(1554,72846562349428515919970446),(1555,1126033513277874389),(1556,8892402596458196713614),(1557,8781582535272575656075),(1558,589328979572240649896141635718),(1559,8781546491630270398599),(1560,71939720181062681064751242),(1561,1126020867820175507),(1562,8781695141208057569449),(1563,8892402629445894406315),(1564,1071971074416623791),(1565,589330188904001236782330003594),(1566,842273196279382070),(1567,619041959399944855905325367434),(1568,13023824698389683585038),(1569,1049465169229701254),(1570,9224493566767821971637),(1571,8781690607368437842089),(1572,1126003273486385299),(1573,11585037213481465929757),(1574,16710893592),(1575,120407261823115),(1577,936862535503716487),(1579,1071971074416189575),(1580,1094498968963530930),(1581,1896072624640639014),(1583,1103514961828012178),(1585,614091106047893552814687117485),(1586,1855545176065015868),(1587,71939609680759817162309766),(1588,1950085030084952078),(1589,1089990970483818631),(1590,1126033512673796274),(1591,4624931670845994360392716953796746),(1594,136901480038553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1534454898306a5 0x24bc30f82370482 0x14403c844909d6 0x34e00d846308a6) (w 0x86444c868b1715 0x1ec40bd80d306bb 0x8ac23180c10dda 0x21417e805f025e)) (q (w 0x6c02884eb018a 0x18143038a17143a 0x114611e8b8a87e7 0xbf409788990d16) (w 0x285c03c844909d6 0x2b404786050c0e 0x18b223fc0510036 0xbe40b084731026))) (q (q (w 0x186c13284dd0bb6 0x1ec42ae86ed0c2e 0x5e42aa88a71276 0x1a2c346817b02fa) (w 0x5440de81c5037e 0x270c18d84510432 0xfcc1f8847f047a 0x287426888eb142e)) (q (w 0x17fc30384eb0892 0x314055808f0c0a 0xbf402f812f0456 0x6c028808500f2) (w 0x167a047c0ad0c3e 0x1ec4454826f1346 0x23ac200841b142e 0x2f1c30382c501a6)))) (q (q (q (w 0xd4c26580c10882 0x130c0ae85070712 0x18cc21684530b8e 0xdac54985050a06) (w 0x2b430f808f09ce 0x6c028808500fe 0x16240698620811f 0x285a056c05106d6)) (q (w 0x132c2df826f01aa 0x8ac157854f0986 0x23ac216836b0b12 0x1fc0ab8a930886) (w 0x198c4dd8051010a 0x23c0bb80ad0432 0x2b600d805f09d6 0x1ec415f82c71251))) (q (q (w 0x4bc54980c1015a 0x23c0ab817700be 0x13ac17e808500fe 0x6c02880790892) (w 0xd340298948815b 0x16bc45485790a12 0x13c42628a1f0aaa 0x9ec50e817709e6)) (q (w 0x7940d481af0356 0x13440cb81690506 0xfd41aa828711d6 0x30423183f107de) (w 0x8ac056819b0dda 0x21403f808f02ae 0x22a2029c01b00a2 0x19ac10c82410b5e))))) (q (q (q (q (w 0xfd41f780530dc2 0x6bc0d480c108c6 0x2b40cd81970dda 0x17c11584eb0892) (w 0x23c0ab817700f2 0x6c028808500fe 0x1f741f0886e80a7 0x26da056c80b0eb2)) (q (w 0xce418d88011602 0x19a444c89010d16 0x2b4516849107aa 0x6a45e8845912f6) (w 0x5b40d7861f08c6 0x18142208a93032e 0x55c0298bef0c12 0x484042807f011e))) (q (q (w 0x6c02f805100f2 0x31611582fd025e 0x1f4c3a184191181 0x28b405680c50432) (w 0x6a44bd85e70bfa 0x9ec0b681ab035e 0x65c22c83550dda 0x2a4c5e884630336)) (q (w 0x182430286010c3e 0x55c0298bef0882 0x1e4042808f02ee 0x17c090805100fe) (w 0xbf4097822b0036 0x14e0de804e8037 0x1732047c7130c2d 0x5ec42540ad899e)))) (q (q (q (w 0x15fc1b28a10818b 0x5e628e84fe81a7 0xbda0bec401150d 0x26420cdc267063a) (w 0x260c5cc422b810a 0xbf626285ba84f7 0xd962a983c50ab5 0x20921f0c54b0c41)) (q (w 0x1d2a1f8c82715fe 0xfce2cf8419081a 0x1d3c1fac4110b3d 0x199c10d4449904e) (w 0x17c096447382f6 0x5ec333821b08ff 0x20c43fa886917d2 0x1fac3cf876e8983))) (q (q (w 0x1a2c37a83f308da 0x130443e82171132 0x4b4038805f0a0e 0x4da260c127025e) (w 0x161426084eb8036 0xc0c55f83e10c42 0x5ac14581bd03be 0x172c06083890a56)) (q (w 0x10345e643e18b9a 0x210457f884e8983 0x152e08c832c8a03 0x1cba2a6c17b1269) (w 0x5142b3c50110fa 0xf442a5812f065a 0x159a2b8c313079a 0x3143f5456780e2)))))) (q (q (q (q (q (w 0xfcc208874e818b 0x1a44355898507ce 0x140443e83390d16 0x17c038831307e2) (w 0x103462084be8b8f 0x4bc2e380248bcf 0xf1c1d0854b02b6 0x15c42ac838d0786)) (q (w 0x11b42308051019a 0x2bb428383db061e 0x5ac14581b902d2 0x161c2e680c10a56) (w 0xe241a983650b0a 0x14627085cb16ca 0x48401280ff02c5 0x3040b5828b08c2))) (q (q (w 0x20da1d0c5cd0b96 0x1e2a1e3c5e71692 0x159c26083db864a 0xf1c1c685590aba) (w 0x56c02f83f10a02 0x10fc09580ff01da 0x2bb4283842d0742 0x14406e85850372)) (q (w 0x1734060816b0516 0xf841b285870a56 0x172c5b2838906a6 0x125c23c41b989c2) (w 0x5ec41e884b0517 0x1bd433589130432 0xa2c3f543a18dfe 0x1bd41d089130fd2)))) (q (q (q (w 0xfcc224428b81ba 0x1d640a0884e8743 0x1c4516828b0742 0x4ac021815b00be) (w 0x17342e580c1085a 0x6e421f812f026e 0x161c02885850a0e 0xe241a983e106ca)) (q (w 0x6c27085cb16ca 0x6e650a813680a3 0x4aa145c43f0b95 0x1db446b81271372) (w 0x12e425f8497025e 0x19dc0dc43a1881a 0x8fc09f833a8373 0x1d941d086cf0d2a))) (q (q (w 0x1f9c3fa87c90fd6 0x1e7a1e3c8ef058e 0xe843678695027e 0x212c3ec88690ee6) (w 0x161c1e381b9105a 0xa2c2368621156a 0x17f416388ef0036 0x172c060826500a2)) (q (w 0x128c25d40518b9a 0x14657380508373 0x1421e3c16b13f9 0x8fc2cd405195e6) (w 0xfc6509861c87c3 0x18b432f43f38636 0x243544449839a 0xc42260c861001a))))) (q (q (q (q (w 0x4aa280c1030c12 0x162c0cc454b8106 0x8ba2b3c231045a 0x34004815902ae) (w 0x8bc0218b4a8ae3 0x180c14645c78462 0x171a2f3c30f0612 0x3c2b8460f9892)) (q (w 0x183e307830e8ae3 0x17c2312c0bf0779 0x1604631408f811e 0x173422b82a68c57) (w 0x191e2c0822e8c7f 0x16a42d783cb134d 0x198e07d812c8cbf 0x17ca332c0d70255))) (q (q (w 0x2f409345f38d92 0xa941854675858a 0x19e60a38b4e8cef 0x123c5358089075d) (w 0x1a0e05e82c48d03 0x1a1e11a81d71861 0x1b2625184970f11 0x1b660e98a03061d)) (q (w 0x2d6a36ec6090915 0xa7c33b46df8b0e 0x6c40d5822c8cef 0x103c20c88308dc3) (w 0x3fc07d891a8def 0x20c33247019002 0xef40c7808a8e07 0x187c38785cc8e0f)))) (q (q (q (w 0x1c4e24b84bc8e13 0xba38dc57d1305 0x172a017c02508d2 0x163444347318bf2) (w 0x1aac1f347438b16 0x18c436a81748eff 0x1e9e1c983e28dab 0x423d8c443110d)) (q (w 0x1f2e041807700fa 0xeba3e9cb891469 0x4b21d7c48f14d6 0x1a0452047d58106) (w 0x18243ea81590882 0x1a060ef81dd0206 0x1f5e09682290c41 0x30fa3ecc18d0589))) (q (q (w 0x2e923edc5870c0e 0x1c44a747dd8bf6 0x40c22348a980d6 0x86010812c888f) (w 0xa22460c08b0259 0x175c41942898c06 0x23762eb875a91af 0x133a470c60314a1)) (q (w 0x1fc2475c57b0afa 0xc1c11a48ef898a 0x88433b48f98c42 0x77c3ed42218c3e) (w 0x231e2c388c68fb7 0x2c9a491c1df0ab5 0x1b244c349258baa 0x4340c882329253))))))) (q (q (q (q (q (q (w 0x614039822c821b 0x132c27f407384a2 0x30a2497c6070c06 0x17fc26849358b0e) (w 0x2bb24a4c5570aaa 0x2f944aec5fd0712 0xea407b848a92e7 0x261e1a6842892f7)) (q (w 0x12f24c8c21d0579 0x1140f54993881a 0x14242cd49978466 0x16a24d1c23f133b) (w 0x241a4d2c51d0afa 0x8c2483c4b50726 0x6c56649ad80be 0x26c62c08620935f))) (q (q (w 0xd4a4dac39308f5 0x8dc4484427884e 0x3e430484889123 0x1bee2af86fa9373) (w 0x14ba32dc01b0cb5 0x26fe2fd81b70712 0x19c40c0815f04e9 0x54059862d0cb2)) (q (w 0x85410b82f705f6 0xcd43458899114e 0xcc17d415f838e 0x1a2c44c88a7042e) (w 0x57e0e3833502be 0x9d61c4837f112d 0x16ba32cc52509fd 0xb3458f46718afe)))) (q (q (q (w 0x22c439b4897827e 0xe1c29748b1898a 0x1714060828e870f 0x4040ab49c38546) (w 0xa8c15e49cf81fa 0x25b62c5896c93a3 0x8ba2ccc6f50b31 0x78447649d7808a)) (q (w 0x275e4eb823291db 0x197c2fe845b04f5 0x1462ff805084f7 0x4b407f80fb129d) (w 0x277609c890493b3 0x1f9a4efc5290cbd 0x15da4f0c7f5081a 0x1384576457789c6))) (q (q (w 0x27b62bd8b5c93d3 0x309a4acc58712b1 0x15f456a49fb8bfe 0x28363008c6c93fb) (w 0x2e6a508c6071669 0x16145e34a13884a 0x1e9600787a4942b 0x311a50bc6031889)) (q (w 0x75c49a4a198b16 0x24be30f892e926b 0x2e9a50ec5891841 0x5544874a1f828a) (w 0x23b62c388ec921f 0x2d1a4bbc97715dd 0xd045124a218c0a 0x28960038b809447))))) (q (q (q (q (w 0x30b2385c4dd0e15 0x5442244a278b1a 0x28a62c48c668893 0x2fb24aec97f12b9) (w 0x12c46114a3f8272 0x277e0b489de9493 0x241239cc5ff0e71 0x15ec61b49058962)) (q (w 0x177626d85dc949f 0x1f0a528c14f1589 0x12c44ee47c389b2 0x1c1e00f870693bb) (w 0xe821b3ca9306cd 0x15f458c43a18966 0x238630488e094af 0x28824c9c4b31325))) (q (q (w 0x12c43534a218b0a 0x1f462c487d08d4f 0x2b82315c1710c55 0x12d43dd4a598966) (w 0x1ce62c187388f77 0x1cba52dcc6f0759 0x17a42e64a5d8632 0x6345bf445788ae)) (q (w 0x297e28487f48bd3 0x2ca253cc4c509dd 0xe8c1be4a87800a 0x8c27b8c429523) (w 0x2afe48084ba89ef 0x2b1639f840f0f0d 0x8bc4eb820303d5 0x2b261a489a6958f)))) (q (q (q (w 0xafa56ac5070cbd 0x1c0cb42a18542 0x138c2d44197851e 0x60c4be428f89c2) (w 0x14b2570c581031e 0xa1c1624ac99592 0x171e02485c695db 0xe0627f83810a5d)) (q (w 0x4ac57b80830d85 0x2bbe5ab81268a5f 0x188257cc0eb0251 0x1ec1fe4afd8c02) (w 0x154402681e49603 0xedc28c4b0d8aa6 0x146628e85fc876f 0x55a069c08501a5))) (q (q (w 0x209a58ac2c3031a 0xafa58bc74f0822 0x15e258cc5fd0546 0x21e21b2c55306ca) (w 0xdca2bcc86b0a12 0x3c3684b27801e 0x2ca64328009001a 0x256a341c6830259)) (q (w 0x14f2596cb1516ae 0x16045ad4b358726 0x2d1e0eb86469673 0x2d6a5a4c07b0149) (w 0x180c1854b4b8af6 0x2dc6142863e96bb 0x2e0643285d710c1 0x3c36885d70981)))))) (q (q (q (q (q (w 0x13065c08009001a 0x24006800f02b9 0x9e43d24b9989be 0x2eb600781569737) (w 0x21125d8c5d710e9 0x19425e1c7970936 0x161c3104bc78b1a 0x2f5e2eb87f8979b)) (q (w 0x183a5edc5090be1 0x2fa630381df0b0e 0x2fb630480f90915 0x271651889c50dd5) (w 0x2e6a5fdc5811839 0x3026188830f0652 0x2dee2ab8b7b0ab1 0xc225aec28516b9))) (q (q (w 0x2e6c15f4c1181e2 0x2eec3514c218312 0x309e3038ad69847 0x28da616c6070aa5) (w 0xb0a51bc46306fe 0x8242a94c37803e 0x2b2432f4c3f86ca 0x1c8e3918bb89593)) (q (w 0x249623c89250c31 0x234444e8af50e42 0x310e5f285fc9883 0x2e625f1c61f17c5) (w 0x2a8a622c2e105ca 0xfaa5d9c6031766 0x18d2623c8d10d5e 0x85a628c049009a)))) (q (q (q (w 0x2437949cb9396 0x315642c800f001a 0x3176007800902b1 0x3c00680090f51) (w 0x5ec3f34c619056 0x131441e4c63905a 0x209c1c9883698cf 0x31be2be8b7c98db)) (q (w 0x71c3f94c718a3a 0x29d44004c738fc6 0x12643d64c778036 0x246a63cc6cd1236) (w 0x31ee006800f0012 0x31ea63ec00d0021 0x243524c7b9092 0x31fe42a800d001e))) (q (q (w 0x242610b890907cd 0x21b220ec41d0c39 0x13fa640c7f902f6 0x108c3384c838afa) (w 0x29ac51b84888ce3 0x116c1534c85887e 0x321e0de8214854f 0x972644c23f0671)) (q (w 0x2ad43fb425d8362 0xb3c58f4c8b8fe6 0x307603b8c1c963f 0x11ea523c16f148d) (w 0x7e430b4bdf97be 0x323e24e869e991b 0x2c4a648c2dd16b1 0x6f429d4b138642))))) (q (q (q (q (w 0x32565dd870c9927 0x325e250849d0d45 0x325614c8c950bc1 0x185a5e5c5d51795) (w 0xea42ad4c999626 0x323e2508c8e9937 0x1b562eb85df0da9 0x85410b80150301)) (q (w 0x5e00b817e802b 0x5631486570029 0x14e20bfc0770251 0x20411841819402) (w 0x21c0c68232993b 0x18c464b8a74993f 0x22743628c011556 0x328e0758a4a9943))) (q (q (w 0x328644e868b1941 0x2932652c3a3159d 0x61c32c4ca7803e 0x15ae326856a8cb3) (w 0x19364d282030cbd 0x32a62af81810e6d 0x155a339c6730c39 0x155a655c56d0736)) (q (w 0xd4a656c56d073a 0x14cc23d40298052 0x1aec4924caf8c36 0x106438949259276) (w 0x308e2098c228e27 0x167232bc6570c51 0x12644504cb18832 0x32d6203851a9967)))) (q (q (q (w 0x13bc27983790a35 0x260c1e683528a37 0x125c30c49838b5a 0xfc60e383f0996f) (w 0x16b265cc1bf0429 0x11644c14cbb8af6 0x27bc024837c9307 0x8242ab437d8ab6)) (q (w 0x15cc2934cbd83fa 0x109a293c5ad0b5e 0x71c17b4425884a 0xbdc0598bbc884f) (w 0xa8c4b9457385f6 0x7ac3234bbd92ba 0x124453a4cbf93ae 0x2ba60db8ae89983))) (q (q (w 0x1b9e31886e70a35 0x2822661c23f16a1 0x60c1614a098726 0x272e0e389ca998b) (w 0x1e5213dc27b0b51 0x125c4224cc78bae 0x27d611e89f49993 0x47252ac1dd14a9)) (q (w 0x2cfc43b42018402 0x332e123833a967f 0x20454b4ccd8596 0x33461928786999f) (w 0x1462e285c900a1 0x171610582051349 0x1d62669c0870469 0x1bde37b874b081a)))))))) (q (q (q (q (q (q (q (w 0x209266ac2370e5d 0x12fc24b8cd7881e 0x125c5a14cd98976 0x336e12682309687) (w 0x2fc43b24cdd83a6 0x60c1194bf193aa 0x8fc397425184a2 0x31760068c5c99bf)) (q (w 0x1e92670c49914e9 0x198212cc25704b2 0x1d12671c23d00ca 0x8f4672c75d059e) (w 0x2b6a673c339066e 0x55c15e4adb847e 0x2b6c531899299d3 0x33ae24b874c94c7))) (q (q (w 0x2652676c3c90851 0xc943c94b039606 0x264c48188cc99df 0x33ce16d8b1299e3) (w 0x1d14524c40f1491 0x33de1328ac099eb 0x17ba67cc18b0585 0xb0a67dc4dd09b2)) (q (w 0x86419d8177058e 0xcdc4668cee99fb 0x19a655f866899df 0x31f255fcb13192d) (w 0x1e9263ec009001e 0xc943cb42a38546 0x836189820c99ff 0x21ca674c15b19d1)))) (q (q (q (w 0x9f415f49db93b6 0x1c2a681c2df1a03 0x8fc58f470b86f6 0x341e1378ac09a0b) (w 0x392684c40d1609 0x1cfa072c6270c86 0x572313c1390282 0x12e2321c4cf0326)) (q (w 0xe3c23c4d0b880e 0x157c418438f88f6 0xb3c41a4d0d905e 0xb3c5944d0f8fce) (w 0x3ac0914c15982a 0x2400786c29a23 0x4e43c34d13801a 0x345e09c8a5c9a2b))) (q (q (w 0x20e43d588131159 0x216c40f88ac9a33 0x6b43a048ad8f7a 0x1d0624b883e835b) (w 0x12361c684910919 0x21ca0fec1fd18b9 0x2f6e433886f17b6 0x346e40781c710e5)) (q (w 0x2112155c2ab0b99 0x203c43987971896 0x202c0e3886e9a3b 0xa7614e880a9a3f) (w 0x348641882410e95 0x1fa20ddc1770375 0x4fc3bb4d2395fe 0x3400487ac9a4b))))) (q (q (q (q (w 0x21746894d27801e 0x349e41d8d269a27 0x1e1a63ec75318f9 0x4cc3c94d298946) (w 0x343430d41338eee 0x46c22f80cc9a1b 0x162457e4117822e 0x118c01188869a57)) (q (w 0x2d944bb4d2d8586 0x17f4234852a96cb 0x12ec66c8cea9a5f 0x34ce4e185fc9a63) (w 0x11ba016c38b0059 0x3dc2434d35869a 0x20cc207875a9a6f 0xfb61f684869a73))) (q (q (w 0x22ea69dca7310e9 0x1e3a45dc36b0c66 0x22ea69eccc71136 0x34ec43b48bb89ce) (w 0x130444d88549a7f 0x9e46898b291736 0x1d6446e889a9a83 0x1dfa455c75d1156)) (q (w 0x2eb23bfc6c5081e 0x11ba46ec00d0012 0x28f25d6c46306fe 0x142445a4d438762) (w 0xdac2c488be9a8b 0x22743068598917f 0x10342848adf14b2 0x351e290865e8b33)))) (q (q (q (w 0x25ce4bf89730585 0xb0a25bc509096d 0xbf20cbc2bf032e 0xbf643a886f1762) (w 0x1c926a4c4190dd5 0x5642ad4d4b8abe 0x1d7465888768ab7 0x35361d28ce89963)) (q (w 0x228c6a7c4a31589 0x28c44204d5194ea 0x355661b8ce89aa7 0x230c093812b01d6) (w 0x313e0358c4e9aaf 0x356667481930585 0x4aa6adc5d715bd 0x1fc3e84d5d9152))) (q (q (w 0x22c5ea894e9abf 0x10fc08f4d618086 0x49c6b0812a9ac7 0x359647e8d5c9ac3) (w 0x359e3ae80651069 0x2aa2145c6010515 0x180c5514aa98afa 0x23ce2c588f29547)) (q (w 0x30721cbc603072d 0x12d43d34c1d8b02 0x22362c2888c8f4f 0x334a655c5851955) (w 0x5146514cd38b1a 0x2c661708b189947 0x2aaa5d9c2791765 0x12c43894aab8966)))))) (q (q (q (q (q (w 0x25f6147897c8e27 0x14ba5b8c60316e1 0xa94150452f8b02 0xede26c83b68543) (w 0x1b525c6c1511719 0x136c2b546d582aa 0x149e0b885268ad7 0x2ef2623c4b5188d)) (q (w 0xa3c13d4bbd92fe 0x35a62588ce084f7 0x30e24abc58512ad 0x18046424c398b1a) (w 0x12ce2598d0a990b 0x1b524dac4b51369 0xa3c4c146d589ba 0x12c62588b429307))) (q (q (w 0x2e72365c1390d95 0x12d41c74b438afa 0x12d620783e6871f 0x226a4c3c34b130d) (w 0x226e418882d11ae 0xbf643b82fd10d1 0x2762455c4191155 0x1f4e09081030fa6)) (q (w 0x31725cecb89023d 0x35342454d0b8406 0x35ae31d82f89a9b 0x4ac0218aef1aa9) (w 0x157c4264d55824e 0x347c12087569adb 0x2bbc6ac4241838e 0x35c6651891a9adf)))) (q (q (q (w 0x214c42889290e45 0x26e621689b89ae7 0x56a6bac20b06c9 0x162c1c04d778506) (w 0x29cc2bc4d79831e 0x2b244be4579916a 0x185c2518cc692fb 0x15e469f4ac98c36)) (q (w 0x331e2c38ab28af3 0x35ee4008aaf0f05 0x197c4be81af197d 0x6f417d4cbf8b02) (w 0x87c1fd4d7d8462 0x23d26bfc5871292 0x162445d48f58b0e 0xa9e15385d09177))) (q (q (w 0x25da6c0c66b11b1 0x110c5494d8388ba 0x265e4cb822e9b0b 0x31726c3c9871759) (w 0x157c6584d8983a6 0x228a658c87710e6 0x22ae39a88931156 0x202c4038d5b1019)) (q (w 0x36360c189d69b17 0x2eb26c7c15906c9 0x110c14385cf08b6 0x1a3e16e868e88b7) (w 0x364635286c30ec2 0x1ddc3b98d5b0ef1 0x1f2a3b9c57905ba 0x4fc3b347cb8282))))) (q (q (q (q (w 0x2db41138a8c9b27 0x1c3c3848b7108ae 0x115a113c603050a 0x180c52984cf1766) (w 0x2bf43ff4709850a 0x330c3ff4a538b1a 0xe942c74b6d95fe 0x177c3e14bb38752)) (q (w 0x8e445183b9093a 0x2d44566889f116a 0x21a4405877705ba 0x365609b87bd103e) (w 0x1dac6cbc31b1921 0x1dda6ccc58d0ffa 0x19d26cbc80b1b2e 0x1bb236bcaef0dae))) (q (q (w 0x2bdc4a74d9b8506 0xa1411386ec95ef 0x36763b98227951e 0x25241fd82091315) (w 0x7841d380810462 0x12c6c84d9f8b0e 0x10fc22d8489090a 0x29d45b684910c02)) (q (w 0x367409b87731b2a 0x4bc36b8af688b7 0xb746a2445b88b6 0x2bf424b883d0eda) (w 0x1a2c6cb8b771b32 0x1f2a242c89d14ea 0x4ac09380890c4a 0x1dcc22d8485025e)))) (q (q (q (w 0x1f2c095445b9b3a 0x18964c08485825e 0x1dce3548d5b0d49 0x2af407f81231155) (w 0x116c6cd877301fe 0x122c5d986208247 0x210424880f50c12 0x2abc57f8a750f26)) (q (w 0x1e4c651875895ef 0x1b0c57b81390282 0x19ba091cd9b0246 0x303c3974af7828e) (w 0x29d464b8c8f1626 0x1cbc189830896db 0x333c66e82371a82 0x226c2c689791532))) (q (q (w 0x2ddc388840100da 0x77444e88a31156 0x260416385789137 0x226e091889b0ee6) (w 0x226c097866f0909 0x26e45c7489b8246 0x131424887931082 0x21bc53a8aaf15fe)) (q (w 0xb1c31248ab90d2 0x21d436f88ab1a76 0x89c091889b1762 0x4ac02187728247) (w 0x330c09788fd024e 0x89e11f8d171a7a 0x189609788ff05f5 0x143c3e18b6d037e))))))) (q (q (q (q (q (q (w 0x18642f784a1093a 0x207c4348bb10636 0xb6c16b82270f7a 0x4dc6c5857919f6) (w 0x18ec44e87210e22 0x2a72113c1230c3a 0x165430b477380ee 0x21ac18d8b510bae)) (q (w 0x2eec18b872e9137 0x113c34f86a302c2 0x1424440888315be 0x104c20a8cfb1136) (w 0x1c8436d82db05ae 0x15e44518a750e22 0x30ca209c89d0e6a 0x121244dc3a30c0a))) (q (q (w 0x4bc09c8d3d11fa 0x362c44e84130e22 0x23fa113c123044e 0x18943974413825e) (w 0x185c3e181f903ea 0xb5c250849d0bde 0x1c8c38887210c76 0x1ef444e861d0af2)) (q (w 0x21d45d88869103e 0x144465b45798636 0x89c2bc4625892e 0x2032113c1231b16) (w 0x2dfa2bcc3370636 0x201a455c2c50182 0x1bd466186131346 0x25e644e8cdf14ea)))) (q (q (q (w 0x26742cf84150bb9 0x1424440888315be 0x1cd436d889d0dea 0x1b5c65186a48b3f) (w 0x167a2eec78f0eaa 0x17742cfcd4505b6 0x25e409781390282 0x17760918137047e)) (q (w 0x166457f8a530ff9 0x204464b4599900e 0x2bf40a8858d0c62 0xcdc67d8d190ae6) (w 0x105412482451802 0x1c4431d84a1093a 0x228c57f8b510d16 0x227430e8b7714ea))) (q (q (w 0x166418d85b3055e 0x3514199859e8b33 0xccc3b987548667 0x89c2ee85990282) (w 0x2ed2199c45b0246 0x347c1d4859981ee 0x2db42b986c306ea 0x8ec11c8aeb0c02)) (q (w 0xcdc24887931082 0x2abc57f8b511802 0x207c3de85b314ea 0x1a2c18d885d10b6) (w 0x202c30e863b113a 0x1b5c65186c28b3f 0x4e40a087930eb2 0xabc09b859f025e))))) (q (q (q (q (w 0x1b402a80a68b3f 0x163437b85dd8292 0x8dc5758afd0d86 0x124420087931082) (w 0x228c5578aff16a2 0x1dcc3ac488194ea 0x202c2cf88810282 0x89c091845b0666)) (q (w 0x89e03b814a8247 0x1982199c06b0259 0x56222dc1bd0626 0x167e187830d0506) (w 0x198607d80ed0d99 0x36a440c5b313cd 0x2eaa441c0c90292 0x253a4bcc3a30b0a))) (q (q (w 0x51c3bb499d81fa 0x26e60f08c9a9347 0xc42529c58d07fd 0xc4254ec1df0506) (w 0x18ec6be4adf82b2 0x1bc1c6805295d7 0x131441a8a810a72 0x21cc02a855f1a12)) (q (w 0xc4c3cb8a111962 0x337c51f86f51416 0x1c2443c889d155a 0x1f8443b823f10da) (w 0x14c6cd86d080a7 0x21dc66187e080a7 0x14e0918053101e 0x316202acb771069)))) (q (q (q (w 0x152037c287088a 0x48c43b805312b6 0x48c558884480a7 0x1c26029810100ab) (w 0x1c2436880fd00a9 0x1b42029c0530246 0x1b4202ac0fb01fe 0x1e5c3ae88fd1946)) (q (w 0x14c09781390282 0x2e241de40538246 0x4b44a9807f0e2e 0x1b2453a41238016) (w 0x1c5e0268bb68e13 0x221a036c06d17f5 0x366c4a74a119712 0xc42558c123147f))) (q (q (w 0x181c54e81df02b6 0x2eae2c08a8e953b 0x17bc16d850f16d9 0x224c2eb8a731802) (w 0x2ec644e868b0e6a 0x17bc2dd850f04e5 0xe7c2eb8c01093a 0x204c17782af14ea)) (q (w 0x224c26280ab1072 0x227434587350e0a 0x20fc41e8aad1416 0x1eb44218ab1153a) (w 0x366a139caff0246 0x2bfc3d682731756 0x279a139c0530246 0xb6c6654a9d8016)))))) (q (q (q (q (q (w 0xfec61285549563 0x7842c083a70102 0x54c56187a09757 0x94c6c64bb382a2) (w 0x175c18d8624976b 0x1f0a5dbc7a30d52 0x30042f7861703f2 0x12742eb831b16a2)) (q (w 0x227439087110d16 0x2fee4518a750772 0x16041298183045d 0x1eac4098bfa984b) (w 0x2bfc3ff8843107a 0xddc2784c5984e6 0x204c3e18d191937 0x17743a64cb18f56))) (q (q (w 0x275c0bb8cb10486 0x1eb22eec2370802 0xb6c3b685dd1186 0x300419b8c91058e) (w 0x1b6c49484a1093a 0x29d44518b510d16 0x177618d889d0e6a 0x8ec2b982111961)) (q (w 0x300424e83370472 0x1a2c41c831b16a2 0x18ec39a86db113a 0x29d445183b90c3a) (w 0x4dc41e85b3055e 0x16042ee4cb18ffe 0x20f43ff8c591962 0x9ce029827315fe)))) (q (q (q (w 0x32822cfcb970b3d 0x175c46b88210f82 0x20843e08b6c8bbb 0x17bc2de837b11af) (w 0x1cd438288a30bba 0x8ec11c871119f6 0x1a2c19b82d70e5e 0x141c2d545bd913a)) (q (w 0x1aa22d5c5ef0c2e 0x1a940a686891762 0x9942de46a18d42 0x13418783110626) (w 0x1224245842d074a 0x28fc09b8a750922 0x8c22dec2730c12 0x253c0ee804719aa))) (q (q (w 0x1244244848b0882 0x16042cf831314ea 0x9cc30480530b7a 0x1a825b6ca9d0b7b) (w 0x12442448b6d0882 0x1a86139813714ea 0x121c4f3c8b713cd 0x235a5b6ca750922)) (q (w 0x1c7c16d85d706ea 0x141c27088b50bde 0x10045b68c011792 0x187c02988a319f6) (w 0x181444e87110d16 0x16f409b82730d42 0x18c4646872e8d43 0x5541a18c971626))))) (q (q (q (q (w 0x12241bd842d171e 0xb5c16d85ef19f6 0x29cc38887210922 0x175c44e8a751146) (w 0x235e06082be85af 0x5840bb8c9b191d 0x14ec0de81c3045e 0xb6c30685ed071a)) (q (w 0x300419b85ab0916 0x1b6c50584910802 0x8dc34587110e42 0x1cd45568a751146) (w 0x21c418d8b51113a 0x21ac42f88210f82 0x17b62c082d7101a 0x34e421e80291105))) (q (q (w 0xb1c1d483a30d52 0xcdc244848b0ef2 0x1a2c24887951922 0x227453a88a3155e) (w 0xb5c406831b10c2 0xa62f684d113da 0x169c64b855d1931 0x54c283837b0686)) (q (w 0x271c2f78b8f05b6 0x1c1439085d714e6 0x1c4467d84010e6a 0xfdc2ee42d7913a) (w 0x16ac0f78ac709a6 0xb6c65f85ad0b5e 0xc6c5a88337046e 0x121c21682d7101a)))) (q (q (q (w 0x1244390868b0b02 0x33ec451840114ea 0x18c216bc89d0e22 0x21c464b853b0386) (w 0xdd440688210f82 0x1c7c16d860d0bae 0x141c27088b50bde 0x33ec16b838d1792)) (q (w 0x1c4450584011802 0x2ab453a88a30d16 0xa43028581113a 0x14c13985bd0d42) (w 0xb5e30289b88053 0x9cc014860114c1 0x3d438440299982 0xdd60148a3f04e7))) (q (q (w 0x204c41e8bb11085 0x22743888aff19f6 0x3741ba81371766 0x9cc01443758052) (w 0x253c078870884e7 0x26c2139c02904e6 0x14c1ba82730c16 0xdd65db87ac84e7)) (q (w 0x1aa419284a30e45 0x3e408281070d9a 0x71c55787908753 0x134e6bd831b0ce6) (w 0x228c6a884011531 0x134c09b858100da 0x3de06e804901ee 0x1a24352814d17f5))))))))) (q (q (q (q (q (q (q (q (w 0x16aa0a6c7a30d52 0x68c0f8866d0bae 0x19cc19b8293046e 0x33ec18d8ac10e5e) (w 0x1a2c38887210802 0x160444e8d7b1146 0x2ac07984d3026e 0x37415780f7029a)) (q (w 0xa402982730752 0x27cc36f8a3e81ef 0x3dc029857b0c0e 0x2a74139c02909a2) (w 0xea45d58a108753 0x134407b80530016 0x175c18d89308753 0x2f457f88430ffe))) (q (q (w 0xea4139802906ea 0xb6c2b58ac886eb 0x2b0419b81f10526 0xee418d86730e5e) (w 0x228c6bd868b0e42 0x14c45d9889d14ea 0x27cc06e814d01e6 0x9cc1ba84d10c0a)) (q (w 0x14c2c880f70af6 0x335c3a640f78052 0x9ce44886ce829b 0x115a149c1011339) (w 0x2fc4a78049151a 0xa143018a6d1546 0xb6e26780f70052 0x3dc16d8aff1961)))) (q (q (q (w 0x33ac54c8cd885b7 0x228c53a86c50802 0x253c024806d113a 0x14c16d85810052) (w 0xa9e15382be85b7 0xa416d80bd017e 0xa414984cf01ee 0xa457880528053)) (q (w 0x4fc39e402981ee 0x2af401440f78282 0x3fc09c866085b7 0xea609788d286eb) (w 0xa41d4888f129d 0x4e436643a985b6 0x16ae22e84a889a7 0x3a409580770c4d))) (q (q (w 0xa416d812f090a 0x196c40740298752 0x2af43ae823d0246 0xa43f086d1108a) (w 0x254c01486d10666 0x1f82091c0290da2 0x1e5a16dc80f08a2 0xb6c3ae814519c2)) (q (w 0x2af444e868b1b36 0xa40918127108a 0x1d7420788a28247 0x48c4ad8077106a) (w 0x48e55e8029025a 0x111c1d4c0450259 0x8f4199875c890b 0x1b4424283130e5e))))) (q (q (q (q (w 0xb6c3ae45bd8fc2 0x16f444e868b0666 0xa43688123157a 0x16f601486d112a6) (w 0x1d7403c84410779 0x366c44e868b05b6 0x16f40968123157a 0x2af445141238052)) (q (w 0x4b403b875d081e 0xa4091895b106a 0xb6e11e865a8247 0x1a1419b8b3105f1) (w 0x99421345bd8d26 0xe8c5d08a648bbb 0x19b65b886f88bdb 0x21c350c58d1861))) (q (q (w 0x6c46c446df831a 0x1e0a384c233046a 0x31aa38fc31b064a 0x1c5ce473d800e) (w 0x140c4df82c08fc3 0xb0650e85890b92 0x2ae2281c31b084d 0x2241b948618202)) (q (w 0x33408e48838b1a 0x224637082ec911f 0x234e27084e30b4d 0x2732498c07f1781) (w 0x3fc4a3499d8882 0x33e24a3c9d9050a 0x35746b049b995d2 0x271e3408310937f)))) (q (q (q (w 0x266a51fc1651b1d 0x28fa530c3250bae 0xba44bf4a3f82ba 0x277a174c17302da) (w 0x31c428e8c830352 0x3ec07f86c294db 0x2a760ee8a26951b 0x4aa564c24b0e8d)) (q (w 0x21741a94ae98112 0x2dc605d80cc96db 0xc425cbc3cb0aa1 0x6c44e4b9d8182) (w 0x2eae35f89b49743 0x2cf21d5c3c30755 0x2d4259ec01b0636 0x354c41f4b518036))) (q (q (w 0x244c58483ea9763 0x238a584c01b0d56 0x187c34587211682 0x343c5a0c89d0636) (w 0x4bc25e4bb38036 0x24fc5a04bb78036 0x2c5c4fc4bc18036 0x1d2a5e4c84f0e9e)) (q (w 0x1ca25fdc8270282 0x21343a7831b162e 0x5043a64729909e 0x31ae57a85bc98b3) (w 0x4dc02f8d211195 0x328c32a8af90dee 0x20bc41887a901d6 0x49a465c01b104e)))))) (q (q (q (q (q (w 0x4bc3618af981d6 0xf9c58389b498e3 0x6c1c986ab1226 0x320e11b8b50960f) (w 0x102c646c1450e9d 0xc1ac87a71612 0x113421a8a230d6a 0x11dc30c80e301c2)) (q (w 0x1aac489893b136a 0x8dc5c5868b0d1a 0xecc1e4831b1306 0x12a442388150f5e) (w 0x16cc24883930956 0x6c41384590c3e 0x17fc4264003906e 0x355454140038006))) (q (q (w 0x1a545c380e1858e 0x51418d8a310e5a 0x12ac4268bc9109e 0xe00185ff0922) (w 0xb1c127815f026d 0xabc6aa84e718f6 0x11bc5e08a431a06 0x2054424861f0b66)) (q (w 0xc6c2ff884d0f5e 0x2d02071c01b046e 0x38c2fd8d551506 0xf3454589830366) (w 0x12a442483490792 0x11642ff861f0922 0x38e00d8003025e 0x26d40afc01b0d7d)))) (q (q (q (w 0x3740bf813686b3 0x244c4c789b51412 0xc6c2af8a310e42 0x20dc426884f0e52) (w 0x4bc2ff849101c6 0xe00d8003104e 0x6c06f831f17bd 0x2eca205c39301c7)) (q (w 0x1dac630846d1a06 0x196c5fd813f04ae 0x330221ac237104a 0xc6c4e546bf8036) (w 0x50433c87568e53 0x1f2c09b87290de6 0x17c06e80eb01d2 0x6c097812b024e))) (q (q (w 0x282609f87748e53 0x2af406e88a5136a 0x1afc39488d115ea 0x10d400d84ab0922) (w 0x2a2c4c182370366 0xd3c2ff861f0922 0xc22c84a90792 0x49c07488ca886b)) (q (w 0x2fec09f876b0cf2 0x1cac48084bb025e 0x1afe00d831b1a1a 0x216c226856516dd) (w 0x32dc30d81a30f7a 0xc6c6018b871462 0x1a541c984770cb6 0x24ec36289130d9e))))) (q (q (q (q (w 0x229600d84bb0d8e 0x29d2465c31b1761 0x19e45164a238036 0x3a435c8c710f96) (w 0x1ca4095812700be 0x2c1c36246b9825e 0x1ae4692840d0972 0x1ae600d812f0726)) (q (w 0x232c2068b550e55 0x1bca394c01b1082 0x1dd4651867911fa 0x1ae40a0813f0eae) (w 0x1afc511812f0e52 0x12ac2ff8491086a 0x19448440038006 0x244c47f89b4886b))) (q (q (w 0x1afe4cc846e8d73 0x12d459b806101c9 0x1d1a030c01b081e 0x2cbc403806116f2) (w 0x11ec06e80b50d7e 0x245436286ab1226 0x1e8422c84910976 0x202440083930ff6)) (q (w 0x201451c85ff0216 0x1e8a030c01b0c06 0x49c688867901d2 0x4bc6c981410e8e) (w 0x31c0a28ac881cb 0x1b1440586b9081a 0xd2407284bb00c2 0x124425584a91002)))) (q (q (q (w 0x17fc40487ff08b2 0x6c30180030ffa 0x6c67b8c408007 0x31e0e3840a80c3) (w 0x102e0e3831b19c5 0x12a235cc0030c41 0x11da1a5c3490696 0x71c213853d1636)) (q (w 0x263c48988a70726 0x1dfc25e46bf8036 0x1cae00d840f00ca 0x3dc3b7813b0e9d) (w 0x1ae62bd86b881ef 0x1823bfc0031361 0x6c23940618636 0x13341e685aa88e7))) (q (q (w 0xf243df45ab8e72 0x232e2618d828f7f 0x6c4138bab1099 0x2a2e18d8d0c9487) (w 0x18f2564c24b0ead 0x24e409b463d8036 0xbe45e58618960f 0x1a741ab80369613)) (q (w 0x177c39c8161107a 0xd14204855d0ad2 0x2d845b4861b0c32 0x234434a893b0d5e) (w 0x14c4248861d155a 0x20943d588391026 0x2114420801b0636 0x28c435f8720806f))))))) (q (q (q (q (q (q (w 0x15a600d88a086af 0x1822efc0031615 0x1244030c14311fe 0x11bc00184ab0d3b) (w 0x1ca239cc34b08b2 0x1ce441288371616 0x1ce600185ab0922 0x1dac545813f0a21)) (q (w 0x213a288c01b104e 0x29643bb47ab9ada 0x24ec30d87ab159a 0x213241cc01b155a) (w 0x34921abc84f06ae 0x16cc45286bf18ca 0x8fc09f8904907b 0x20f44378775081a))) (q (q (w 0x20da1abc31b06ae 0xb345ac47298e52 0x1ca41ab8b06907b 0x17ac2368b2f0a22) (w 0xc24885ab0e72 0x116425483c9069e 0x1c40ad43578036 0x175409285cd00d6)) (q (w 0x3164584861901ba 0x29d448b893b025e 0x18441b831b155a 0x11bc26789770886) (w 0x1a7423740618036 0x2bec01b469d88b2 0xc24880610d3a 0xf241a7834b0956)))) (q (q (q (w 0xd5c22c84a9079a 0x173431d85dc806f 0x26c42ea86cf026e 0xc6c09f85130976) (w 0x1dac417851100c3 0x109a288c01b104e 0x10b413284770c72 0x18642ea85cb0b9a)) (q (w 0xc6c1c986bf0e42 0x1eea289c01b109a 0x12c43ba85d516ce 0x144c18d801b159a) (w 0x14444d88137099e 0x20e2289c01b099e 0x144c23684910636 0x11b41ab84cf0a22))) (q (q (w 0x144e2488003006e 0x20dc41f80610e51 0x124428885130eda 0x133c01b846d0006) (w 0x1562030c01b06ae 0x34b415f81bd0b92 0xb640fc87e70ae6 0x2d6430d82c7059a)) (q (w 0x1b1c34a863b1276 0x4fc25d894b0d9e 0x209c414876b0636 0x4da288c01b0b66) (w 0x6c18d8bcd19be 0x8fc0708bf48a27 0x144c0978bcd026e 0x38600d8af3109e))))) (q (q (q (q (w 0x3492289c57b1305 0x124457f8af314b2 0x11b428880e108da 0xd5c01b80610922) (w 0x116425483cd0786 0x8fc42040e18006 0x8dc5e68513026e 0x20dc09f831b1296)) (q (w 0xc24880e10eda 0x11b422c84a90792 0xde00d8061006e 0x186412840d1081) (w 0x2132070c3931501 0x23443dd89010976 0x13845be43578036 0xd5a288c4df02da))) (q (q (w 0x2b343b645138922 0x18e600d88370bbb 0x1eec34eca091099 0x144e24886390a26) (w 0x1e2231cc2550465 0x8fc19a46bf8272 0x1ce64d7876a8e53 0x1c62397c01b0e5d)) (q (w 0x352c3dd8a0b0baa 0x2ab238cc393155a 0x6c38c47898036 0x20a6166876c8e33) (w 0x1d1241cc90d1911 0x13a450c75502f6 0x5a46a3404f80fa 0x29545ee48a58afa)))) (q (q (q (w 0x1ce639c8826921b 0x306a333c01b0ccd 0x236c4d949838322 0x2a2e0c98a4c9413) (w 0x2e8c02480f102b1 0x3944004acd96ba 0x2664289873881cb 0x11e406e842d0922)) (q (w 0x25dc2168aad0d76 0x133c22e84ab0922 0x144e00d80030bbe 0xdc24880e518ed) (w 0x124439c4aad8956 0x2a0c581874e8e73 0x16c412c8a750036 0x10b42e985cb0bee))) (q (q (w 0x6c2678a1706ae 0x1dfc24881370e72 0x12a41e683c9069e 0x26642ef84cf08ba) (w 0x144c55684ab01da 0x2b8a1abc01b0006 0x2af41ab43c9850a 0x144c55680ed0792)) (q (w 0xc25585df099e 0x144e00d85dc86af 0x144c2eec0ed1331 0xd5c41b85138ffe) (w 0xd5e25580370922 0x38430a8aa10da9 0x244c4c28a010e42 0x18f423b83230d7a)))))) (q (q (q (q (q (w 0x11de00d855f0726 0x6c2068b550ddd 0x177c46580e08bbf 0x203c23b842d1002) (w 0x12443fe88091016 0x1774237447789ce 0x11dc1a585df88b2 0xc01b84ab06ae)) (q (w 0x18f6206886e88ef 0x1bd44c983310dd5 0x1034377898f1202 0x3844d08a308663) (w 0x13a35ec84d109e 0x644282404f81da 0xc2a36ac58b06e2 0x243446d80f102b2))) (q (q (w 0x162c32c46ef94aa 0x1ce600189388cb3 0x8fc20683311389 0x202c400813701c2) (w 0xcc600d87fd1012 0x1dac09f85150f3d 0x6c41388310fce 0x38437488cc8a2b)) (q (w 0x1dfe426884f1506 0x1fcc437879f0ee9 0x1b1434a898f166a 0x4bc3bf84bb0d9e) (w 0x3d41878117037a 0x3d600d84c302ba 0x3c607a80f10511 0xfac1f483930c79)))) (q (q (q (w 0x3c428a40f58036 0xe5c2488acd026e 0x137c5c283cf08da 0x130c1988b330036) (w 0xc25584770e72 0x3c6248803706ae 0x3c42e480ed0619 0x12ac39c84c30662)) (q (w 0x124401b83570006 0x31140c582bc81e3 0x1bdc56e4289850a 0x6c337815d1946) (w 0xc4c23685150d7a 0x2e6414481370226 0xcc40788329064e 0xdc1ab84ab0986))) (q (q (w 0x6c39c84770922 0x172408f81288513 0x44c14480051366 0x130c19880f10222) (w 0x12ac1ab80370922 0x364a078c7390006 0x4dc2af8a6308da 0x1ff4404880b1002)) (q (w 0x20e451842898036 0xe4c58b8434857b 0x6c426884f0e9e 0x85416381ba8663) (w 0x1b3c34a866b0676 0x149419886f7176e 0x236c0de81d918ba 0x4bc12f8a2f0056))))) (q (q (q (q (w 0x49c0a2830d061e 0x6c09b80ed0bba 0x285c56681370a2a 0x85a015c01b08da) (w 0x6f402f83310cd2 0x5141878a2f025a 0x3b408b801b025e 0x1c54581370a2a)) (q (w 0xf3c1a784910056 0xae00d846d142e 0x44408bc113024d 0x117425482890056) (w 0x11dc1a5873901e2 0x12ac01b80030922 0x296441b402b86ae 0x3c641288410922))) (q (q (w 0x4b2015c3570056 0x3b43ea41bb81da 0x2024248871883b3 0x13a12fc80b0ffa) (w 0x19bc56f404f83ba 0x1bbc027811311b6 0xf3c1d580ed03b2 0x97c267845d0952)) (q (w 0xd5c0158003006e 0xc0158b9f0956 0xd5c078402b86ae 0x39457f402b8056) (w 0x13e01b88010956 0xcdc11b83130c1d 0xf341e1895881e3 0x13c2ef84aa84bf)))) (q (q (q (w 0xd4425442898696 0x8dc6434331869e 0xf342bd87bf0aae 0x3944c9434b8786) (w 0x4dc0bd834b1016 0x20043fe8491179a 0x19ac362801b100e 0xdc3f1861d113a)) (q (w 0x16ac22c84a90956 0x39600d80030056 0x45e0768117061d 0xd2e434817b0fe9) (w 0x17c10d8217047e 0x4dc08b81bd0376 0x1ae400d861d0cd6 0x12a4072825f0956))) (q (q (w 0xac00185ab08b2 0x2d74088854681cb 0x12ac5ad83c90a92 0xc015828901ca) (w 0x12442894003809e 0xc01b84ab106e 0xae00d87348007 0x1e4201bc01b163d)) (q (w 0x3c419d404f8272 0x3c668a882681cb 0x4463c98139109d 0x29da08bcba10d89) (w 0x89c09641378036 0x14a42d341bb824e 0x6c2f942278af6 0xa2600d84be84bf)))))))) (q (q (q (q (q (q (q (w 0x11ea1a8c01b0975 0x6c23c43578036 0xeae00d84bc872f 0x11f21e4c01b0971) (w 0x6c1f343cf8036 0xfa600d83e887cf 0xfaa1f1c01b07c5 0x6c4a543eb8036)) (q (w 0x11de00d84ac886b 0x227a23cc01b14e5 0x6c30e447b8036 0x12ae00d88d088fb) (w 0x2b0a256c01b0e6d 0x6c48c44b98036 0x12f600d8b428977 0x295a25fc01b11ed))) (q (q (w 0x6c45145138036 0xfce00d83f28a2b 0x22c22d5c01b0df5 0x6c5c745df8036) (w 0x183e00d87148be7 0x297230ec01b112d 0x6c484463d8036 0x1ae600d87248cd3)) (q (w 0x2b0235ec01b0e45 0x6c5ef46ef8036 0x1c5600d8ca88df7 0xfc238cc01b195d) (w 0x6c58243f18036 0x1c9600d8cc28e47 0x32ca39ac01b1249 0x6c20e47378036)))) (q (q (q (w 0x153600d854c883b 0x3362365c01b0d95 0x6c33947398036 0x1dfe00d8d168ce7) (w 0x337a3dfc01b1a09 0x6c68348398036 0x227600d8d44912f 0x35ca44fc01b1a7d)) (q (w 0x6c25a48a38036 0x6e600d81b8896b 0x22d2458c01b1a61 0x6c55748b58036) (w 0xa600d80289197 0x1892468c01b1605 0x6c02946258036 0x23de00d8b7680a7))) (q (q (w 0x12da484c01b175d 0x6c48a44b78036 0x6e00d8122921b 0x13aa091cbe50a31) (w 0x17c03289158462 0x15bc65e85ac9233 0x7e00f81988adf 0x16a2492c60b0c41)) (q (w 0x2a9a4a5c28f1a16 0x71c3344959828a 0x2634275498f8726 0x100c24a83aa9343) (w 0x14ae1c4852a892b 0x30a24e2c2831821 0x3e46044a178b02 0x295e480828894ab))))) (q (q (q (q (w 0x274617089d10a31 0x2a4a10ac19f0429 0x15f45424a598882 0x29ce4fe820914bb) (w 0x22de00388b7110d 0xeda53ac0ed16f1 0x85400a4a77834e 0x1a543358cfc802b)) (q (w 0x49c07486a8842b 0x1d6c68886790d53 0x1de409c87950282 0x20ca542c12f027e) (w 0x1f450b43f787ee 0x3fc3038bfe9517 0x2ab61e58b7a9543 0xcd4557cba10d15))) (q (q (w 0x2a1654288509583 0x171a561c93b0f11 0x6f418445c78016 0x2b7653a880c959b) (w 0x2b8e2c381df1409 0x3222581c1c70971 0xdfc5324b05864a 0x40c36e437f870a)) (q (w 0x1df63be86ec8dbb 0x334a3e9c6f90fa5 0xca44e24a65831a 0x2c1e3038bf2938b) (w 0x32282c58b0a09 0x2c260ee86d9140a 0x12d258dc2e5057d 0x12d620783ab12d6)))) (q (q (q (w 0xb0a47cc8f90259 0x271a3e9c0fb0fa6 0xf0c1d6496b8c12 0x271e10c84ea8787) (w 0x2c7e0068009164d 0x3741cb4935926a 0x2cbe06e895a964f 0x23ca59bc23d0eb9)) (q (w 0x21a43fa898d0bf6 0x19a603286689683 0x4bc5a1cba116a5 0x20043db878a96a7) (w 0x26ae5d089aa96ab 0x1c5bf4b5b8626 0x4ee09d88d096c3 0x1daa5b3c7050055))) (q (q (w 0x126c39a4b6985ba 0x75e0eb8cda8e6b 0x123a5b7c6031745 0x19f42564b778746) (w 0x2dee24b83508cfb 0x2f9a08cc0c90231 0x28042564b7d854a 0x1cce5d08732971f)) (q (w 0x7c1174b9f8abe 0x304146401f8462 0x2eae05882769747 0x39213bc29504ed) (w 0xa22072c1df0b0e 0x12641ab4baf881a 0x2ec60c88cd286af 0x2d325d9c24b1a91)))))) (q (q (q (q (q (w 0x1abc25541a5834a 0x19f61c9867c969b 0x1f1e18687c70615 0x180c2bd88eb0556) (w 0x186a140c28102de 0x4bc39742ab9586 0x86c120829c976f 0x1c4454442418432)) (q (w 0x1014351429d8d16 0x128c2b444058812 0xd5e06f83568813 0x281611a8a050331) (w 0xaaa544c1350c79 0x175c35c42ab8636 0xbee38c82fa8d73 0xafa38cc58b00a5))) (q (q (w 0x21745cd8d13054a 0x2abc53e4bc18306 0x2a325e4c2bf058e 0x2ef417e4bcb831a) (w 0xcdc16382bf04ca 0xac23e87050d2a 0x161c6164bdd8626 0x2f7c0888bdc97bf)) (q (w 0xca45e5854709a2 0x63c5e0820b03fe 0xb84163889e9783 0x21745cd8d13057e) (w 0x2f2e5b382fc9737 0xc2413282bb177a 0x2dbc3038b9b03a6 0x63c0c681830b3e)))) (q (q (q (w 0x167e0c68a8d1782 0x8dc5a14b9b8586 0x167c04187089783 0x1b0c42e8b9b04f2) (w 0x2f2a384c9550506 0x2934384858b0b0e 0x8b25e5c2650b3e 0x2f765a182370106)) (q (w 0x1c245ee812f0a5d 0xb9468981d3058e 0x1b0c13c8b9b1796 0xb142cf89550506) (w 0xc6c37d452f8b3e 0x1c2624d87908b3f 0x203a5cdcb8f0a79 0xefc2b54bcb859e))) (q (q (w 0x2a840f18798877f 0x2d5418c88f083c7 0x12e613784b88f33 0xcfc1a185371039) (w 0x185c22785e091e3 0x2e84390831b0556 0xdf61d1837c8bc3 0x2c0828b63075d)) (q (w 0x122c4e9848e9543 0x274e62d802a891f 0x248a3d2c24f0f49 0x25d442549238b0e) (w 0x2f7611f86ea92eb 0x5e2556c3c11559 0x15845c641798afa 0x1bdc58b884e8ac3))))) (q (q (q (q (w 0x2e36517872e962f 0x2f9e00281071a99 0x2d0a5f9c3250e7d 0x77c5ef4bf5847e) (w 0x2fee449802a97bf 0x213441380c70f15 0x31e4948801106e 0x29da5ffc41107d1)) (q (w 0x26a462e4a7786f6 0xb846804c038356 0x171c04f8a989813 0x60c4cb45c78b1a) (w 0xf041fe45718ae2 0x17e42e643c187fe 0xafc14088eb08ae 0x2a3c30189b1050a))) (q (q (w 0x300c5cc89428503 0xa14301854703fe 0xb145b782a50356 0x20920ffc285057e) (w 0x1a343c387350206 0xc4c5cc83350652 0x20c45ae8677047e 0x13ac26780d50a92)) (q (w 0xa04301870f09f2 0xafc0d582c7151e 0x7fc06e8285058a 0x17342fc866c8357) (w 0x6ac14282bf0c06 0xa06081896a8357 0x33a2152c5810b5d 0x14a4152433597ce)))) (q (q (q (w 0x115e17282c2854b 0x15fc47441898312 0x14a62718d0a89f3 0x2ed22a3c23f1a3d) (w 0x161c16b45498b02 0x173607f866085af 0x2502330c60913c5 0x18145bb466d8b1a)) (q (w 0x23a630389228cef 0x29c2491c60914fd 0x1c6cd42df85be 0x107e2bf841e9283) (w 0x24c24a1c58d1855 0x3a45bc49318b0a 0x265e0038a0e92d7 0x25ea4c1c58b1305))) (q (q (w 0x754545497b8c0a 0x283e2bd8cac93c7 0x251a53fc58b1869 0x15ec2b74947800a) (w 0x29563048a548adf 0xb238cc5810e31 0x1c36b402d836a 0x17b630285ec836b)) (q (w 0x73a36bc58d1875 0x13640d241cf82a2 0x2a2e3048aa0834b 0x12121bec58506f9) (w 0x180c504448581fe 0x24d62bd89349413 0x78a547c0ff1611 0xb0454941e38016))))))) (q (q (q (q (q (q (w 0x39630380e48583 0x115a550c1391ad1 0x181450744578316 0xa62f58028941f) (w 0x25e24a3c603128d 0x5bc09149798c0a 0x1f4e3e98d548247 0x2a3a536c57d14d9)) (q (w 0x181c0f14a8f80fa 0xb061b582c083c7 0x13aa584c0ef1331 0x8e40d24b5d8cda) (w 0x97e169825e96df 0x1d62169c0df0f15 0x180449c4b7780ca 0x10342af84be9273))) (q (q (w 0x25764e1895c897f 0x128c24589110f05 0x1d3a245c4710922 0x25d44e94911847a) (w 0x288a4e1c84b10a2 0x32724e9c5151a9e 0xb344d54b798b1a 0x2f9e4f78ae2976b)) (q (w 0x1f6a282c18f0a09 0x10b41cb4be797ce 0x1d9c16e880e872f 0x6540d488a49807) (w 0x29fc0d98a18832b 0x1d1c482874c8367 0x6a60d48ae4914b 0x209c42687ab0cf9)))) (q (q (q (w 0x103c2b44a7f906e 0x2f2e5e587e295cb 0x30463fa82cf10ed 0x20d442988f710ed) (w 0x30a61678b869837 0x22963a786f71149 0x20c43b5868f1069 0x125c412468f905a)) (q (w 0x6963e181a49857 0x2d3a3d2c2530f49 0xc6c55d47c3828a 0x16661d285989577) (w 0x29c05281490705 0x116451c8be0814f 0x1e2c09a874e8293 0x103440541358c4e))) (q (q (w 0x94e12982a48707 0x325a113c56d044d 0xa961a88289080e 0xbdc01c81f1039d) (w 0x2b0c51841cf85f2 0xbee18f82fa83e3 0xa1c46185f90ba1 0x110c6c284cf054e)) (q (w 0x15f40a442a7850e 0x1436b41498a3a 0x28e61c983e68887 0xd1a561c1c70ce5) (w 0x10445884be18766 0x30b611f859c9623 0x30d606f83190ce5 0x5323d8c0070f61))))) (q (q (q (q (w 0x288c28a8ac50932 0x301465c8628829b 0x11ca562c2c90596 0x14da61dc1c500ce) (w 0x13ba1dac3b50776 0x2a420cfc1a7033e 0x29721ddc5850c0a 0x23124d2c9a50796)) (q (w 0x2d62548c4cd0bfe 0x238a5acc77b13aa 0xfc420e868b0562 0x310618d81c71742) (w 0x31163af81390edd 0x311409f81310f15 0x2024262880698b7 0x23be47787f298cb))) (q (q (w 0x8d451380230885 0x71c46444438112 0x1c741bf835298e3 0x2a6654c8ab886ff) (w 0x1a62643c8db160d 0x10bc59a803906b6 0xfac1da83770862 0x28e43dd84c5136a)) (q (w 0x12b450086ad0726 0x10d21dac4ab15ea 0x9d41a946998272 0x2b84119427593f6) (w 0x4f428a49fb8b02 0x16245af4ae1881e 0x326609789f096bf 0x29923e7c5890f9d)))) (q (q (q (w 0x30b429c84eb037a 0x2144427884d12ea 0x299626587cf0f56 0x213c42689751501) (w 0x327651e82c29937 0x2d0a3c7c3250f1d 0x1c944274ca1945a 0x2d7a656c8011953)) (q (w 0x2144ab4b5f8a3a 0x1f3c1b78d2b0996 0x64c160873c86df 0x17a2160cb5f06de) (w 0x2145fe436f800e 0x9ca2f4c57f11a6 0xa3c64c8289058e 0x15fc5c2884912fe))) (q (q (w 0x9ce2f4841b0802 0x34ca2f4c3d50355 0xb0416182bf13d2 0x161405648d384e6) (w 0x10ac2fc82bb0c3e 0xb0404288d3005e 0x29141b685e904e6 0x10643a940ad88d2)) (q (w 0x1cf41cc835316da 0x2b4c2008c9d015a 0x17a628a827308d2 0x83c2f482c71941) (w 0x9845b645e984e6 0x2d0c28a823f0802 0xdb4569873d08d2 0x9862f4807504e6)))))) (q (q (q (q (q (w 0x314c349840114ad 0xd3c42e83b1119a 0x8dc10643b1800a 0x24a2106c33b066e) (w 0x1a4c48083510f86 0x16462983c5041a 0xec40048b850842 0x6ac21f8ab503da)) (q (w 0xb941308a4515a6 0x141ea82c705c2 0x7b62f4820f04e6 0x2914161895d057d) (w 0xafa106c2730582 0xb0437c82c3177a 0x7b60f6820d04e6 0x10ac012809d07f9))) (q (q (w 0x21c0c6823306da 0x14ea04ec2730b1a 0xb1c0e38b870dd2 0x6ac10688010f56) (w 0x21341c683991712 0x1d4210888d18a6 0x2b4c5228273000e 0x13ac0f68849170a)) (q (w 0x2e2203ac3d5013a 0x1d45228007015a 0x1bd45008a64815b 0xfe45d084ad0802) (w 0x1614056843f0732 0x2e141b682730856 0x27427581ed1092 0x32640428075148a)))) (q (q (q (w 0x2762c68c9e80eb 0x3292056c0050dbd 0x1c5c2ab41ed8b0a 0x2a72106c585074e) (w 0xaaa130c0050102 0x9ce5a885690b2a 0xe02131c16b04c5 0x26aa0dbc4ff036e)) (q (w 0x240c5d742c18e3e 0x85423e4381919a 0x10ae6ba85528763 0x1b422a9c0790fa1) (w 0x2e1a2abc0eb01d2 0x26945c245e99206 0x5e236fc57d051e 0x2ff2374c8dd1732))) (q (q (w 0x1be650e8a29177e 0x32aa1e0c3c106a5 0x35fc0f2488d8bfe 0xe6c2b6856f0b5a) (w 0x106c2bf85ff111a 0x1fc6c2815c83cb 0x15be26f88bf010a 0x1d3a446c7250d85)) (q (w 0xf0245fcb1713f2 0x30c21e0c36b0c66 0x2382469c15d0106 0x286a47cc8f90046) (w 0x27cc08449038802 0x255e26685ff1522 0x17824aec4970ad1 0x2eec2da85e18e1a))))) (q (q (q (q (w 0x157c0cd853907e6 0x11f431d84ad1402 0x1782386c31b173e 0x1c2c2cd45e19776) (w 0x14e41f9870d0b6a 0x12b450089850336 0x2e7c227847d0c76 0x157c15583b90636)) (q (w 0x1c2c1bd8b2a8e17 0x1c8c2cd82cb0772 0x1a54256898511c6 0xc6c5cf844f08fa) (w 0x20d2385c55f0556 0x1abc29a83e31176 0x11d405a84328a6b 0x21b429a85bf1502))) (q (q (w 0x208c35183790a16 0x12b450084ab10c6 0x113c2c887891376 0x157c155831b173e) (w 0xeda05ac6b7101e 0x2d41a2839f098a 0xaac2568a010b2e 0x203c2af85e11776)) (q (w 0x218c12487c5048a 0x10143368834816b 0x281c26580b50b56 0x13ac0de85b304de) (w 0x8fc3868bbb0bc2 0x208c3e2870b046e 0x113c23e863b10c6 0x157c155831b173e)))) (q (q (w 0x1bba05ac80f10e6 0xb241338b870826 0xc6c23e8695016a 0x63438c40b5901e) (w 0x1dc118822d10a6 0x22e4060870684cf 0x63403e86d11356 0x21dc2c086470462)) (w 0xbcc133875d0496 0x6f411b866d101e 0x34593b6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,133605495619790),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,411078048925822023393198867443441444667426),(11,10847144907794660253719),(13,9150620989089882620001),(15,71939572589096243238879400),(16,13355925639),(20,1035928528602734689),(21,420),(22,101715027239046),(23,75262938014921055301386375),(27,66524144861216),(39,1053928081825996833),(40,9187573052623585460403),(41,9150666050926625734753),(42,1116995522328051832),(48,8855419053355559501905),(54,1085463728873414795),(55,1094498968963309715),(57,788223404620783751),(58,136903090692231),(71,4464634542775094181944),(78,932345739992227975),(83,515043206896254627164032450700),(86,8634008573885799587975),(90,9150639005135377670199),(91,111838108835827811588194388),(92,544757697290793403921059741836),(98,1035927976296177703),(99,70730204155715732374290479),(105,132505044328583),(106,15772278971),(112,13355951674954057736271),(113,3394610777814538207261),(114,11806974655902626807840),(120,113260167282721),(122,827016490425324027076103684110),(123,10201727009),(134,8781690634856295686279),(136,131951865233441),(139,353),(140,66496823744058005826723980),(143,14094033031),(145,9187568552323835166893),(153,8855139800492855271457),(154,10470162465),(155,50583642456090),(157,30789479899153),(164,9187564043226448634056),(166,8043708243432174264352),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,347),(176,14905419600110310195234),(177,92918531571846),(178,95117554827398),(179,99515601338502),(186,194621209362531),(188,1121528813870399654),(190,1085498363892015185),(191,96218006110353),(192,1914089222441812010),(196,136901479964807),(202,72846414748439485005226118),(203,599232499111769452597506064552),(204,1035927981128999046),(205,1414162722278776874),(207,1612345298024603689),(208,1247046469598402444110914919839952431605977935049799202810015844524104),(210,164715276911536210420766502787198669389858),(212,12282372265),(213,133603213631566),(214,126455515504777),(217,1040455770481967273),(218,1035928531287408787),(219,74962256325246109491863718),(220,193520556310557),(221,96217737674904),(230,10994520702001000833034),(231,52174349017582079009859655311515041832),(232,2150183023526277184971203076702218),(235,8781708621217057087630),(236,102816082534535),(241,8929282580404407320715),(242,601711705544332251379747209354),(243,1053944579064430763),(244,1053937981860438154),(245,1053944578930204810),(246,1058466322915647623),(248,62129588371516),(253,15369437304),(254,1026919682966642856),(255,133603213631642),(256,66497856833793073716871316),(262,9224435015573411848331),(266,15975704552955713945614),(272,8818385942080457679023),(275,9187564045424129581225),(277,127007553347719),(288,747788327911460538984306098190),(296,8781474434036165386382),(297,1121528812326477993),(300,8892357563211104788625),(302,1080965627274182828),(303,36574286124867378231902233),(304,8486434621845811880075),(305,131953543487632),(307,74960153117167739622006904),(313,508960090381312032),(314,1094503917571309772),(315,2312442301262406305528384630046738),(317,75264524673638461141811372),(320,120409074057391),(324,193520556703776),(325,134156727894235),(326,1089971177462849682),(327,132507124932784),(329,120408805433478),(334,124528251822921401642516505),(336,12685074613),(337,1103507265045233832),(338,123323420558933361697505312),(339,1094503366204514451),(341,7248511035),(350,4169446096400049102880),(352,102265050824736),(360,1693419988063158328),(361,702614324535320603),(363,1058470171944280203),(365,3579078210304491126801),(367,100617461899411),(372,136904567079064),(373,136351858475181),(381,7708172398799445101611547197939738),(382,916150591401302634678472015922),(408,15369740506),(409,10335953035),(410,5071147160726529591529529175851142),(418,5030616993865802483977701634080795),(419,14794739153262386675778),(421,8855473083357954695207),(424,193520556802080),(427,12765583798203610259485),(428,481935743771074586),(430,2176931999320914526222),(431,1468229558448218118),(434,75566719235055623102365866),(435,75566387148617502889820298),(439,1089973376687399047),(441,8781438389294415822982),(442,842258351462817825),(446,75566534722573941461344395),(447,1058471271456170188),(448,4169401053256681381920),(449,8855274878243026100282),(451,1117024664621293736),(455,57491443542417847953778846112267059206),(458,75566497793053148128592076),(459,1558361475721682970),(464,106393515748760205524738127),(468,11476877451),(469,1585320401323032608),(471,75566497788544600430035082),(472,824185123242246158),(474,19109822912281631034617071769791774734),(477,8670996655768945770638),(478,126457931743375),(479,277331515939638287204440408098),(480,71939609617709423586820198),(481,995415378242396298),(483,75264635363109004216041653),(484,193520556802128),(487,1558295504352788506),(492,136900003463312),(493,10469769277),(495,73148498426729119146459279),(496,1657386792527921199),(497,1504246261309063238),(498,9224493558521015189658),(499,1504246261309063182),(500,1504246261309030414),(501,1504245711217672206),(502,66499000698579723998519450),(504,481918149437308975),(505,3959832618),(506,13577312602188029493265),(507,73148793673723937272250446),(516,53331682918429),(517,3947959048583153713169),(526,26391433527334),(527,1085481323207401670),(528,1026937277300465809),(530,1085492868750647441),(531,11585037196439035723823),(533,75566719235055623102505130),(537,1522266157712302098),(538,436899745416740896),(545,589330189346772639095532675242),(547,120409141239978),(548,163425616307353245215308726278),(552,1441184319505956881),(555,136904701305001),(557,6973639401789924311054),(558,1126033512673812693),(565,15302492313),(569,463901001343385614),(571,1585329197751205905),(572,8121114680),(573,8121122872),(574,432),(575,1261583),(577,1360112928539418638),(578,120409141239947),(581,619036215784636387380016422970),(582,9224358440632226390091),(583,9224358437336913248410),(586,12986944727088460570656),(594,1026942225773822109),(597,428),(598,424),(600,63778184716348),(601,1585320401323024457),(602,29319845682389374684241934),(603,544997684231667760),(604,517946396431958042),(605,486438792501616669),(606,75264524642039040540368928),(607,34156102444237646553415709),(608,9150675030637351862389),(611,194620672491619),(612,194621209395299),(613,16242262243),(615,15705358563),(616,16242229475),(617,5756041752418271895585),(629,1425454),(634,1121524415823896759),(635,128106460790951),(636,8892357580805170086086),(640,120409074057386),(641,1414189110826254383),(642,1040455772025577647),(648,1071983720276607150),(649,75264524642039040540377120),(650,6510215200),(651,113652309244507547402813512),(652,1121530463808970936),(653,891425031574052344718489354278),(655,132506856513737),(657,1121523315976560841),(659,75264524673627467636146349),(660,130304208887976),(661,131957033582760),(662,1117020816129196200),(663,1080966727188471920),(675,8855491099951259574315),(676,1085468127255666827),(677,11745362055),(678,463901001410535438),(679,71939609680754869359984774),(681,127008895525009),(683,1116979029653635192),(685,619041959399944847105205551238),(688,18777556488058128429460754557214982154),(691,55012618834602977764950150),(692,53332488618016),(693,277331515939561726010775109666),(695,1094501718279487695),(696,4827792910523117849955081175556268),(697,52174511276858908223245567086349860904),(698,131957302050988),(699,130307833176236),(700,11807006180546168946720),(716,75566276427614066245345419),(719,3394610777814538207258),(725,62129588469840),(731,14020043460559512240179),(734,15791237118816493502490),(737,11437499272096421175334),(738,1121528813870096557),(739,7637740264971633303691),(742,102814740168732),(750,12550643865),(751,517972787932479526),(752,2434171436923296868801944423374882),(755,56826413423925238221193362),(756,194067762184224),(758,71032804604059206840533146),(761,63779392733266),(775,4464634536726169583648),(782,53330005327897),(785,14351864145614343323654),(786,522470889196322848),(787,85771571437601),(788,14315123789751604543522),(789,9150670557827942441133),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,15369625702),(794,133605361270938),(795,129204361674891),(796,8892402596457726746766),(797,3547451),(798,32438814507037),(799,9224489063168194584754),(800,3186971),(801,8634098644228005576842),(802,3318043),(803,1085464278964977830),(804,3547421),(805,14499591230488700059682),(806,616566986126455307264943587499),(807,62476170260689030679343860028145205314),(808,15973703867),(809,3187043),(810,96218006110347),(811,10884029392041627942946),(812,1121523315976298665),(813,436899195593818144),(815,8892402628897749205164),(816,120960977617083),(817,12550561934),(818,12416393358),(819,303),(820,24181431311148993462222865),(821,3547439),(822,113811266068650),(823,12550668435),(824,1085495067438088337),(825,32989308600346),(826,100616455323795),(827,1058466323049865370),(828,10268844167),(829,3547447),(830,486447589735653418),(831,113813011087535),(832,120409074032811),(833,100616455217294),(835,71937949244090909535092874),(836,80273610948675),(839,614090803521155593098198638624),(842,3547457),(843,3187015),(844,436899745416740893),(845,14647165200672710262850),(846,128653061865505),(847,14942313105852063088706),(848,70729798237268071574257802),(849,15052993570294320398402),(850,1035908187906162790),(851,436899195593818141),(852,8928944793936727162994),(853,3383631),(854,3481935),(855,3514703),(857,136905574121529),(860,66528171884636),(861,3416411),(862,66528171753532),(863,981870487184031777),(865,1080944184179867760),(868,119857237205085),(869,6510018589),(870,702641815480746012),(872,1116972981198831736),(874,127008761045127),(875,70730204160225930346872970),(876,75566645218362758362513550),(877,3449191),(878,120960977551547),(879,136905372786864),(880,833262149740863630),(883,487304290122605574901487157182466651111458),(884,75264524642111064458494120),(885,1657386792460615728),(886,1035928531555958918),(887,32989308665882),(888,132506655146185),(889,1053922586415644778),(891,1080977169931051089),(892,589329282578656980625832394920),(893,27808651491857247890653210),(894,9224430503728185491661),(896,85221144526906),(897,101716570873991),(898,3449203),(899,63476206412576950701908106),(900,1053928081825964123),(901,19940712114008344720112716849116217378),(903,16040878255),(905,12987016787981838319633),(906,62129588420650),(907,1071971074416402571),(909,132506654941360),(910,129207314849999),(911,12483526717),(914,62126366777376),(916,1441214007192518703),(917,29319845682389375690997777),(919,4026925088),(920,9224493566767822160057),(921,7785513020),(922,1032517559593652374177608605722),(923,436899197002973213),(924,12987489725866498588689),(925,1414180314733232157),(926,133055538389127),(928,1053962166686457949),(929,131405733814406),(944,684627416971264024),(945,113809990828177),(953,11745304721),(958,1035928531555958927),(959,53330273763357),(964,416),(967,126454307012669),(972,3772914452587864376276426210648090),(973,75566792792319196128297106),(975,11806425144171730042905),(977,837749804301860922),(978,8892357563211104788655),(979,12322906976431257542726),(980,927821796849270862),(981,131957099700320),(982,981864992377716826),(984,133606099501203),(986,11806997166751857737760),(987,1441184320109936669),(989,481935743771099215),(991,544997681010171936),(993,10537279623),(995,75566497648920365718945964),(997,788210208736026657),(999,1040455772629557383),(1000,127008895525006),(1001,102816686727323),(1002,11745312903),(1003,137450698924186),(1004,100617260753031),(1005,71032730812578761746538634),(1006,1121523315976560825),(1008,133055537864839),(1044,981868287690743863),(1052,62126433886240),(1054,1441205211099488281),(1072,14698537099),(1085,783705507583754289),(1086,95667176218673),(1087,12322934001327489499206),(1088,69520097640890996618215539),(1089,932341339932147846),(1090,1071982069801410702),(1091,126457931743366),(1092,1117019159009239136),(1093,8966135553747634798738),(1094,72540936247717693487439904),(1095,4462655056206179551408873255616652),(1096,74960226922158432969752718),(1097,3449209),(1098,136353670635672),(1099,517946946456313882),(1100,3383599),(1101,1058466873409659027),(1102,66528037625912),(1103,1117025764601888824),(1104,8486322008206566809616),(1105,9150675051526998458428),(1106,594277112915047836308685979664),(1107,3383611),(1108,100615113023631),(1109,1089987120784138406),(1110,594245071879327059109264850984),(1111,3481959),(1112,12987489725869653237792),(1113,127007486197902),(1114,8121024568),(1115,1035941176275222675),(1117,1117024664487215311),(1118,133605428519114),(1119,594273483849863944170635747360),(1120,7600842269375557877894),(1121,133603012305043),(1122,1126033512673271955),(1123,1058448728514674830),(1124,11142297321521979711530),(1125,6509821981),(1126,1441214006924009504),(1127,8855419025868775497821),(1128,30789479956497),(1129,589330189235948041871939485834),(1130,1080949679992578107),(1131,116010826260627),(1132,11142315338119512449038),(1133,1094477525801844870),(1134,1026919682631073959),(1135,1396182408629731366),(1136,138001998373010),(1137,175925820325936),(1138,1130536013192077488),(1139,109962371203209),(1140,1058470170803527855),(1141,16175194339),(1142,9224435015571264102539),(1143,8634112154473641828406),(1144,199027308986435),(1145,1044962122311065775),(1146,15772377263),(1147,62128917176352),(1148,75868876673266413844152455),(1149,819733752497750062),(1150,10738704531),(1151,1310747),(1152,3514721),(1153,1085498359395721297),(1154,3579078221850168655904),(1155,481935193277063182),(1156,544997683828817952),(1157,3449143),(1158,3579082731498653696032),(1159,29922832695026112912244742),(1160,79171280052271),(1161,3383643),(1162,1071953479747092526),(1163,3416379),(1164,8781442906083953877007),(1165,80273610948704),(1166,837755852756664378),(1167,127007553347786),(1168,3579028681705518579744),(1169,120409141239986),(1170,1090001967412625594),(1171,3481903),(1172,14631010397),(1173,657604169670852686),(1174,78621524475950),(1175,1130531065322496166),(1176,129206576603275),(1177,819735405792378934),(1178,72846451628415734097707150),(1179,127005875388591),(1180,133606166716591),(1181,3416445),(1182,125358218535047),(1183,136351656443961),(1184,1035930730914758803),(1185,932356186829086859),(1186,137455262802098),(1187,133603213631627),(1188,8781713157805858963626),(1189,72846562326894574931632296),(1190,14698373262),(1191,100615112966278),(1192,102814740168794),(1193,11745312907),(1194,12550791307),(1195,601710798849972050053532188827),(1196,120407060521102),(1197,13892968602),(1198,53332421509152),(1199,1071984270166843558),(1200,1715924790516776992),(1201,1094504467595583658),(1202,2213825487468333629454),(1203,14698152083),(1204,9150283194377475915866),(1205,10537296017),(1206,1040432130981970062),(1207,14698127393),(1208,128653330300989),(1209,75264561576132708304085172),(1210,1053968764360220768),(1211,9224489063168194805970),(1212,71032730817082911062605962),(1213,1058466873409249419),(1214,614091106047884545611942690984),(1215,16711983288),(1216,102816686727315),(1217,1040428282691068039),(1218,3481969),(1219,117112015798416),(1220,9224444022772263788717),(1221,131957301846188),(1222,127005942538415),(1223,264946674421302480245042307086),(1224,6789226075725338370219),(1225,12987016787981905813536),(1226,1441182670238515217),(1227,126458535723155),(1228,10537353369),(1229,522468138336845856),(1230,120960977428627),(1231,8486484158686758821927),(1232,127005942538286),(1233,1080952430986657816),(1234,1121528813870227632),(1235,130307833036972),(1236,1126002723596443802),(1237,4026990624),(1238,1071953480082866191),(1239,6510313497),(1240,16779190447),(1241,75566497644411818020651146),(1242,12765628834750780792858),(1243,837748151007264784),(1244,1071983720075288745),(1245,3416435),(1246,3088755),(1247,8523220016453871878278),(1248,11142315338119445266446),(1249,8929278100439044980774),(1250,6899906537418346700947),(1251,1360182748199043086),(1252,120406926213216),(1253,32340979549718945017839630),(1254,990912328639144083),(1255,120407731691654),(1256,9187564043223428407462),(1257,927827294809759776),(1258,136349642858551),(1259,1071953480082833547),(1260,102816619282566),(1261,9150639005139001606187),(1262,3579078221850168655901),(1263,9187564047075141615785),(1264,8855364996965891448886),(1265,132502896615563),(1266,1085492868750647503),(1267,73148498539320759702372486),(1269,13208332681418425950255),(1270,1085496717980950733),(1271,9224444022773874024587),(1272,13892845703),(1274,11806461172968749006865),(1275,71939720181062681064857742),(1276,4169446089802912104465),(1277,614091105974070521880817033358),(1278,1121528814205984976),(1279,13651108582383788974135),(1280,3481963),(1281,1071960626908471438),(1282,71939572589095693147291782),(1283,11585073225236054728730),(1284,73450877460084016599351430),(1285,3416427),(1286,133605831172274),(1287,1085496717511073962),(1288,8929260079450311245958),(1289,1085495067303846033),(1290,1058460275534569670),(1291,1085463729074946190),(1292,1040428282691272873),(1294,127008761307302),(1295,13892821137),(1296,8855495625552529318092),(1297,6510313504),(1298,1089998115900416135),(1299,69520872399639044158505094),(1300,8523413689381267292294),(1301,226515032678456),(1302,131953073455153),(1303,131951059410991),(1304,1711429987989159996),(1305,13892796551),(1306,14094229639),(1307,125359158345932),(1308,12322906976431257542670),(1309,114363102478511),(1310,936862535503896711),(1311,75566719235055617733378182),(1312,14698045582),(1313,8634004020802041372698),(1314,14094557319),(1315,136351858401432),(1316,3579078221300412833809),(1317,87971266175115),(1318,133603213631654),(1319,1085496716772638891),(1320,2089335797133173826439968242941962),(1321,932356186829086862),(1322,68916852234211894783967389),(1324,127008291545235),(1325,564564134120640577691844821130),(1326,1121528813870252208),(1327,8855256877040266960950),(1328,4464630030376152334365),(1329,34156139337732942140399648),(1331,1720521),(1332,8154384215269987958920),(1333,1126020317460406426),(1334,75264524655623515695136942),(1335,133056142303399),(1336,101167352160403),(1337,1121528813870252205),(1338,12550643857),(1339,297137347494756763937762803746),(1340,13208386729564038815782),(1341,53332421525578),(1342,175925618802717),(1343,8855491117553982111786),(1344,1630365194696540234),(1345,12214599737),(1346,16241279009),(1347,981886983818403975),(1348,32438814482449),(1349,8634062628076712738963),(1350,1080966725309087856),(1351,75566645403016940624404619),(1352,1094503917570711699),(1353,15503868111),(1354,1558298803491651610),(1355,932341341543014542),(1356,130855844044939),(1357,3579082731498653351962),(1359,13892788369),(1360,6510305309),(1361,1099011914909311159),(1362,13577312604388663763017),(1363,120407261945998),(1364,1085494518957400233),(1365,1585320400450560032),(1366,9224462037171243163818),(1367,321),(1368,1441218403963764753),(1369,16309403883),(1370,16309379279),(1371,16779141327),(1372,13892796555),(1373,486439341250707488),(1374,1261601),(1375,247617327739620402908436430882),(1376,4026990640),(1377,481918149437284378),(1378,7870322672225898957079418149060642),(1379,71939831077705953421156518),(1380,1053921485226065969),(1381,10335928353),(1382,846779546229489707),(1383,1071971074416656519),(1384,10738679823),(1385,14295883911),(1386,8892402628893991075945),(1387,16779141351),(1388,109413756493959),(1389,13577312604388260962351),(1390,1089957431218159674),(1391,75564763609923296657752198),(1392,53331615752209),(1393,1058448728514699406),(1394,436899746691678225),(1395,16309379303),(1396,13892968608),(1397,1072128011601448510448441188378),(1398,133602945056915),(1399,101167351988371),(1400,16309428459),(1401,16779190507),(1402,3514715),(1403,102814606057617),(1404,10738704523),(1405,614091105974102072920221810888),(1406,16309403867),(1407,6510305312),(1408,8781587041620982096017),(1409,481917599077490714),(1410,1441214006319906845),(1411,1058448728716075162),(1412,14698127513),(1413,16779190503),(1414,619041959436878880846095171756),(1415,8892402628896138821737),(1416,1657386792527716369),(1417,1842027227269890082),(1418,828762948495360138),(1419,131955220938833),(1420,136904768413877),(1421,136901480038569),(1422,1053937981860438159),(1423,71939498793112199188775054),(1424,16779108559),(1425,8117414157133615824923),(1426,72846562344924362911973408),(1427,1558330689396105298),(1428,1116991675178483832),(1430,932346290217803914),(1431,13892968475),(1432,12281389107),(1433,15503868039),(1434,13355924648408021327914),(1435,1116971880478548015),(1436,132506923262127),(1437,16779190479),(1438,3959881760),(1439,74962182403131582148640877),(1440,75264487726075777280426038),(1441,3758489632),(1442,75566719235055623102767306),(1443,8892389086209204658342),(1444,62871780364736984255660168),(1445,16175161531),(1446,335),(1447,10738606215),(1448,3959816224),(1449,10804985904),(1450,11806753962473153822752),(1451,101167351947411),(1452,96723215838844014482128951),(1453,12684034080),(1454,113811266027566),(1456,1089973376687325319),(1457,9224425995178608017555),(1458,1126036262593773778),(1459,371),(1460,927825094242844729),(1461,1657386792259280913),(1463,277330306866150144393750110242),(1464,954879131560116373),(1465,15772475611),(1466,16175161563),(1467,8855085735304879267855),(1468,932341891634380939),(1469,193520556793888),(1470,136904768463029),(1471,1089973376687325330),(1472,136355684065397),(1473,9224457533572756660429),(1474,16711975116),(1475,175925820325920),(1476,133055538421906),(1477,175925820260384),(1478,1080943079433035808),(1479,363),(1480,102816619479187),(1481,797232803033186448),(1482,6510305305),(1483,75566645434563580439142602),(1484,124806650757288),(1485,58830449360938),(1486,9224322399191897948307),(1487,63779258589244),(1488,413),(1489,1089987120515678387),(1490,127558852821199),(1491,13892845713),(1492,113810192154769),(1493,2312442300355490579888528234397719),(1494,136353670643864),(1495,1585329197751590944),(1496,1040445325121503367),(1497,1657386792460754961),(1498,32989040082969),(1499,10805018672),(1500,1711434386572542012),(1501,15089945614031377539106),(1504,11878727712),(1505,1117012564825276509),(1506,1121528813870244045),(1507,120410416308399),(1508,100617259581469),(1509,1116994974383554617),(1510,16779141295),(1511,1121528813870399695),(1512,8117553796213210562703),(1513,13208332681419164295238),(1514,127007485812883),(1515,1116992770998689846),(1516,87971467518094),(1517,931005871798913197877985361976),(1518,1657386792460615727),(1519,1062978719843836079),(1520,14795212040019890470978),(1521,9261387053816065310918),(1522,16443654324),(1523,5071191731404348259576426551173289),(1524,1058449279075877039),(1525,819741454247182390),(1526,990912328102273181),(1527,9224358438982959390863),(1528,136351656902713),(1529,85771571142672),(1530,62126165450784),(1531,1711427238203187229),(1532,1360149213027319846),(1533,377),(1534,1071982069532442759),(1535,12322933991431280402446),(1536,175929981050912),(1537,1116994972370288697),(1538,14315123789751940145186),(1539,2213875027614258954266),(1540,136905506611381),(1541,133606837903547),(1542,1441184319908610073),(1543,14905419600110645796898),(1544,1117024661197946937),(1545,1126002723327918234),(1546,9150404814659709632569),(1547,1666398390298886226),(1548,6715258910908740976686),(1549,1117024662808625184),(1550,132502896590993),(1551,1058449279075868826),(1552,68915671629080378624761991),(1553,18777373921608059924081185396179214370),(1554,1085468127255675049),(1555,15772475579),(1556,1441218405171912736),(1557,981897974974750798),(1558,1657386792527724591),(1559,8781546491630270398599),(1560,71939720181062681064751242),(1561,1126020867820175507),(1562,50031738830877),(1563,101167351849095),(1564,114363102445743),(1565,3800385095994014294027),(1566,842273196279382070),(1567,75566719235055623102406826),(1568,481917599413043247),(1569,1121529363692978356),(1570,85772107784216),(1571,409871001766641678),(1572,1126003273486385299),(1573,11585037213481465929757),(1574,16710893592),(1575,120407261847691),(1576,133605361016971),(1578,1053941280395296874),(1579,1071971074416189575),(1580,981863890114265121),(1581,10470228001),(1582,1026919682631098536),(1583,1103514961828012178),(1584,927840490828922958),(1585,8486430115490425069607),(1586,8634112156672665083962),(1587,8486484121854260568154),(1588,1950085030084952078),(1589,12802864578875546140698),(1590,981897975645864011),(1591,72846340961487379959759016),(1592,91277847448039477437923375),(1593,8633913996085943459883),(1594,136901480038553),(1595,102260755873824),(1596,8043483057952845250653),(1597,98967590600800),(1598,810742502202146832),(1599,1035926881885814886),(1600,9150620988537844391975),(1601,11878752288),(1602,133605965389978),(1603,73450914353572713774268550),(1604,1441214007192444960),(1605,932345186075099190),(1606,88521222914064),(1607,14942313113000029519938),(1608,1441218407722090521),(1609,1630397080600928330),(1610,2434178864865948503441732438204450),(1611,15052993577442286829634),(1613,109416642166248085255880778),(1616,1080959577744670752),(1617,10537279627),(1619,1094477526070321287),(1620,1080916691086860320),(1622,1080966171593138208),(1626,891353100192605840606174502952),(1627,1711431636585504828),(1629,1085497268340654256),(1634,101167352111273),(1635,16309379247),(1636,1117012562409168989),(1638,1441182120080048145),(1640,113260167282749),(1641,932341341542989959),(1649,2914855805465093472273),(1650,1116992772810154000),(1651,96723215973965194959642656),(1652,828762946549137542),(1653,981863890114289680),(1654,995410430440046736),(1655,11806997156850347401248),(1656,34155733486838174024327200),(1657,15089981642829000548386),(1658,450653699208462768013983531055),(1661,25233924197),(1663,136349911810109),(1665,133602945179801),(1670,114856808354500720858873916),(1671,1117005969499996217),(1677,9150639005135377129515),(1678,777501306706093033125370069039),(1679,8855491099955487432747),(1681,981884780834897952),(1682,1080947480969617441),(1683,981883686357368922),(1684,927827291655610446),(1685,133606166716623),(1686,1035943376842064055),(1687,9187577558973266985128),(1690,136353200799896),(1691,8117553796212875042955),(1692,8929151952371149709393),(1697,579421832517504857890245132423),(1706,12349530272),(1707,1094475876803018909),(1708,1040432681274458250),(1710,100616052555921),(1711,127008895525003),(1713,133605360787591),(1714,100616052646033),(1715,9150512881256066572303),(1716,53332421115933),(1717,1950091627960090650),(1719,1040432681274572938),(1720,707145415577878624),(1723,842273747645841542),(1724,74962256293718160435437736),(1727,584378731421040985658298343599),(1728,15975362285431414972430),(1730,133606166618259),(1731,9150530931394476179600),(1743,8855495627750747005067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa41bcc40f10a5 0xb240b0862d0032 0x1fe443188230f8a 0xacc15c81a3015e) (w 0x20d4117891902ee 0x19ec3fc82370cda 0xe7e25686ad08fa 0x14cc0978ad107cd)) (q (w 0x10441258b110e5e 0xede25686ad130a 0x4bc0a389d51355 0x20d41db875d02fe) (w 0x160443b81bd0cda 0x1dc13382310ff2 0x2edc0bf4267837a 0x21cc3ae8267046e))) (q (q (w 0x276c40782f301ba 0xede55e872e84cf 0x16041cf8abd0689 0x99c1db824b10ee) (w 0x70c4ed81cb037a 0xbcc17a80dd10e6 0x92c5a141cb901e 0xbce333821684cf)) (q (w 0x26aa17acca30d51 0x1f043188b1305aa 0x30fc5f4434590be 0x181c0ef85870856) (w 0x18141be8978873f 0x4fc5fa87de86fb 0xdec0d2440585ba 0x22d414d81f7089e)))) (q (q (q (w 0xee44d58b4308f6 0x1f0408b83510512 0x101416e813f1042 0x26bc3bc41178ef2) (w 0x7de3048b3a834b 0x2e1c166832f0ae5 0x1a5442f82390476 0x21c40e3847d0c76)) (q (w 0x11f434a8b8b0fbe 0x1a5409f8b8a8537 0x4fc14d440588fa 0x20841a282a48537) (w 0x20ca1a2c13f10be 0x12ac480834503ee 0x20343ef823b0472 0x6f422341f78536))) (q (q (w 0xb1c1618177083a 0xce419d87f70626 0xa6c40681f70c3a 0x11f434a8779027e) (w 0xcd20fbcb750fbe 0x2b6c41980751302 0x261424886090c26 0x203214dc7df095a)) (q (w 0xb1c3fb829b080a 0x8fc5fa88390c3a 0x4fc3ef81f710ea 0x69408b88790ef2) (w 0x1de45ca8842822f 0x101c3514117822e 0x125451185150926 0x2d0a0d2c4ab1202))))) (q (q (q (q (w 0x21420fbc23b05b2 0x24045bd4117822e 0xb6620085148537 0x45c33c814705e9) (w 0xcd611e8a8885eb 0x8f45a885dd1019 0x2a143ef82f50eb6 0x232c3ca4117822e)) (q (w 0x45e5428851022e 0x197a17ac5810c71 0x22408b4345843a 0x104e16e8b86880b) (w 0x1fda1d3c3a71165 0x26ac16382cf131a 0x10ae406831b022e 0x24da23ac40d0811))) (q (q (w 0x13436b4493853e 0xa644d5450b94a6 0x14d65dd8b13173e 0x2a1408b80e50af1) (w 0x15e628e864c81cb 0x18b658982cf1355 0x21c231cca850a29 0xe3460f830f1926)) (q (w 0x184c5f6860901f2 0x2bfc51188430922 0xc945c58795101a 0x28045d0868b022e) (w 0x2a143978313095a 0xd541eb83f68c9b 0x2c021ebc38d0802 0x1064419875b0b1a)))) (q (q (q (w 0xfde2008117081a 0x105c0b08c8f1445 0xa443ad86678486 0x191c119852900f6) (w 0x20843e08177033a 0x16b41298a8510be 0x193411b81170b02 0xff2148c6390802)) (q (w 0xa442788355080a 0x2974435802b0db6 0x45c2c085af0a0e 0x193411b86390802) (w 0x101603b81168523 0x6f4527853b10e1 0x28041eb84050462 0x16042d6855d095a))) (q (q (w 0x10043268237022e 0xf5e31c82911a72 0x13c40bb80770465 0x141c1488d3907ae) (w 0x1b6c52e85af10d6 0x8dc31c84010056 0xa4608b85810c9a 0x1a2c6008ab10ccd)) (q (w 0x63c01443d79742 0x2b743ca4647831a 0x1fdc1678a7d170e 0x8dc20282330c8e) (w 0x2e8434581170b02 0xa4443c83d70eb6 0x217c54286390c9a 0x1782148c7c11042)))))) (q (q (q (q (q (w 0x1fdc164880d0856 0x21c40c780e5073e 0x6f4278853b10d6 0x8c41c6817714de) (w 0x163403d83fb0466 0xfdc419875b06aa 0x103420c85950b2e 0x193411b829110ea)) (q (w 0x2a1408b885f0f82 0x2e84345802b0db6 0x18e420084ad1402 0x8cc27b83fc81cb) (w 0xdb404383fe822f 0x262a148c5870746 0x29bc2aa82090b46 0x16ba104c67f1476))) (q (q (w 0xfbc27e4117822e 0x107a1b6ca5d0a3a 0x2d343d3436386c6 0x45e2c0811687af) (w 0x257a072c0e510a1 0x171419543ef8b12 0xffe51788d887ef 0x2e7a18fc31f0d79)) (q (w 0x160427544058bae 0x10ae55980e4883f 0x3822cbc2c717e9 0x3a40ac40e1898a) (w 0x125c2cf45a381d6 0x18e647e87608b3f 0x18e2323c1b51ab9 0x3dc6228ca3169e)))) (q (q (q (w 0x84417b4639825e 0xfca326c26f0b86 0x129c5c2466784de 0x1a8e50680e48cdb) (w 0xfa2354caf101c9 0x31b433446b18d62 0x1d3c427882710f6 0x19a62758b17109a)) (q (w 0x39235bc60301c9 0xef4096470d9816 0x1c8e4d385b08e33 0x2492151c4e50545) (w 0x2cd4693475b8b66 0x174c072476198c2 0x83c28886f88ba7 0x1be657380e48a23))) (q (q (w 0x250a32ac1010ca9 0x2f541b586d10096 0x1e56432893c8ef3 0x21ca3bccbb10ef1) (w 0x39426885df11d2 0x250c0d5817706aa 0x2040258261046a 0x1e9e43683d50b1a)) (q (w 0x1de43d387950da1 0x334c01186d68ef3 0x22454b46d7810e 0x214c6648a228f2b) (w 0x1f0607d895a8f4f 0x280c5bc808702c9 0x304c1878b29040a 0x21e3e087950b1a))))) (q (q (q (q (w 0x21c3bcc7c10ef1 0x1b5e36b86d0810f 0x14130801b10a5 0xff42d2838684c3) (w 0x1de4130836b09fa 0x132c36b808116f2 0x21c30486030c0e 0x21e2c687950f82)) (q (w 0x98643989071089 0xc444aa87d511b5 0x21c44343878c06 0xff63ea86d10182) (w 0x21dc1da87a51359 0x218c41180e10c1a 0x1c142dd88650f8a 0xe4c29b82650056))) (q (q (w 0x13f62568a01098a 0x11241da80630eb9 0x21dc0fa860d00da 0x38459a85370862) (w 0xe4c26285bf0b76 0x211443987051402 0x1824303802b095a 0xbbc3e288631046)) (q (w 0xc40438835041e 0x3842c088768063 0x18e2568a0109fa 0x27bc5f38935073d) (w 0x219403188730b0e 0x9940188087106a 0xc460984d1108a 0xe1c43680e504ca)))) (q (q (q (w 0x1234540406387fa 0x1604547406d9462 0x16fc216806d10ee 0x12b438287211402) (w 0x21cc262802b1742 0xc3c189806305ae 0x9941fe80311826 0x1344072886d10ca)) (q (w 0x18342f94031870e 0x12b450085370f76 0x2f4c1eb40638726 0x112432e835b0d36) (w 0x1b6c1c98b9b039a 0x2a54429406d8056 0x10c4217806d0072 0x14dc2b1856500c6))) (q (q (w 0x12b45cd8af51402 0x131442283930956 0x2c1c18888730c12 0x21b41c380e50062) (w 0x83c17788631046 0x1862018c087106a 0x2ca418983291786 0x214a036cc13061e)) (q (w 0x1a7a070c845092e 0xfac1f383b306ee 0x3941c683ad0bb2 0x162c4b1898911da) (w 0xd7a0e6c20b040a 0xe4c1f583770032 0x1a5c0e6887304c2 0xa64165862902c2))))))) (q (q (q (q (q (q (w 0x1c8415c82b300da 0x11f45d086af0cf6 0x1f1443188230956 0x7bc2738087106a) (w 0x17c1888265108a 0x63c3fc81770db2 0x162c1878205045e 0x2b8c36c8b2880db)) (q (w 0x77c3038c130b0e 0x63c5d18366810f 0x1b4023822f12c6 0x2ca44c482050416) (w 0xc3c018858710ca 0x181c0ef83111826 0xc4c1db406d810e 0x286411b8607061e))) (q (q (w 0xc60ef806d0062 0xc4036c08300a9 0x10042088b3e8063 0x21e42282610cfa) (w 0x21ca0e6c8731246 0x3041d78087810e 0x6f441a81cd060a 0xbfc1408086839b)) (q (w 0x6f4114821f039a 0x22441a806d00be 0x1f404186d10062 0x1402043c0770eba) (w 0x73630483af0182 0x21c0e6837904c1 0x22441a806d00be 0x1f404186d10062)))) (q (q (q (w 0x392018c0770eba 0x1c842db406d8f62 0x21e5d086ef026e 0x2e20e6ccd11a19) (w 0x73a05cc207040a 0x73e0d1826f0592 0x34da0f7c24f168d 0x318a0fac3a5094a)) (q (w 0x20c2102c8a100ca 0x10fc072420b96ee 0x98630080e4845f 0x39213ec27d01c9) (w 0x172c07242818bca 0xb5e2e780e48533 0x39217fc5d101c9 0x1334072435b8bfe))) (q (q (w 0xdde2d984ca86bf 0x3921bcc5c901c9 0x16cc14643878b82 0xe7e21c80e4851b) (w 0x182a1d6c44501c9 0xa1407243b78b66 0xf5e2f180e4850b 0x392143c28701c9)) (q (w 0x16cc26843fd8c6a 0x10c64bb80e4885f 0x39221cca4d01c9 0x1174072443f9186) (w 0x11262d98a24888b 0x39222ecab501c9 0x16cc5bf448d9116 0xf7e2d983de894b))))) (q (q (q (q (w 0x392265c73101c9 0x2bf407244cd8c7e 0xa2e14580e489a3 0x130227ec5b31701) (w 0x2a8c07244c18b66 0x158e2d98be48a03 0x3922dbcc5101c9 0x340c07245c1990a)) (q (w 0x172e2d9889e8b93 0x65a2e7c5b312e5 0x16cc45141978b66 0x176666380e48ba3) (w 0xbf22f1cd5701c9 0x1bc07242fd8b66 0x17962d989e680df 0x22aa2ffc5b30fc1))) (q (q (w 0x16cc39e46018b66 0x182e2d98a108c07 0x392306c94701c9 0xc0724635918a) (w 0x18fe45e80e48007 0x392028c05101c9 0x16cc5b0465d9412 0x48e2d981228d2f)) (q (w 0x78a34dc5b318bd 0x6ac07241e38b66 0x1b5e49c80e48357 0x2e2236cc5b31885) (w 0x1cd407247318b66 0x7fe0ff80e48e6b 0x1e6a39ec5b31559 0x16cc4e147798b66)))) (q (q (q (w 0x1e6e65380e48f2b 0x3923d8c94501c9 0x361407247bb9812 0xa9e15380e48f83) (w 0x3923efca9101c9 0x255c072427584ea 0x15be2b780e48fc3 0x3921b7c5b306dd)) (q (w 0x2d9407247f7990e 0x7960f280e4901b 0x392410caed01c9 0x16cc10448339ac6) (w 0x39669580e48413 0x202a2d9c87d138d 0x22245b5484391aa 0xb0c46b870690a3))) (q (q (w 0x20c03e891b0112 0x4b43ca86348e0f 0x1c3e30f870f0b0e 0xb1c42fcb530255) (w 0x1e2a435c12d16ae 0x3a40de82c70f32 0x37407d8b570e02 0x4ac0968231025e)) (q (w 0x1c387886b046e 0x8c6341818f02ee 0x4bc07d8aaf16a9 0x1c3e095812d12d6) (w 0x1d3a3ccc3191355 0x1c3e42f824b0e1e 0x160450b824f1295 0xb84007870f109e)))))) (q (q (q (q (q (w 0x21243418183058e 0x1c620c1c2310a0e 0x60c59688d716ae 0x60e0058683031e) (w 0x1c040e989c50375 0x2cf2118c0071002 0x3c1188683858e 0xb9c17282e101ee)) (q (w 0x21240c180770e0e 0x8c604487d08307 0x1c1e00388f90c41 0x2134636815f079d) (w 0x57e08180dd106e 0x57c387c9291445 0x20c095812f03b2 0x28d421685870b1a))) (q (q (w 0x920afc7d50206 0x2eb423784610716 0xe2e5218836804b 0x161c06e89290ad2) (w 0x7642c68581162e 0x40c041812b025e 0xc0c448485f8faa 0xa7e16187d9053e)) (q (w 0x29fa435cbc10459 0x6f4438c9291446 0x76414f8bf110d6 0x161c2c68581025e) (w 0x1dcc0af87d50206 0xa7e041812b10be 0x16342c3858110e1 0x2df40044871837a)))) (q (q (q (w 0xc2c039824d0a56 0x40c0ec8871045a 0x160430f812f0faa 0x4ac174815f0b16) (w 0x217c3b9829f0106 0x2411085fc83b3 0x1cc126852b0546 0xba40ec8303045a)) (q (w 0x57c2c585810faa 0xa7c041885f0ee6 0xb1c181886a80e7 0x57c03982c30fb2) (w 0x20c095812f0faa 0x1cc041870680e7 0x57e6368c9a80e7 0x3740ecc49b06b1))) (q (q (w 0x1bcc3d489510b9a 0x57408188830fb6 0x88607d80ff00e6 0x17c1f5835511c1) (w 0xdcc03988830f52 0x12ac35780730c3e 0x1cc44187a90726 0x8b40ac8778845b)) (q (w 0x8b603982af0442 0x1eb434086090ef1 0xabc1108073045a 0x93611783ae845b) (w 0x8b435b815b15bd 0x1fda116c0730442 0x1bcc30381df0ef2 0xabc1108073045a))))) (q (q (q (q (w 0x8b6236877483bf 0x26ac16782cd10e6 0x4bc6248313179a 0x1f5a14fc1df0cde) (w 0x298214fc29f0442 0xf6443942a3859e 0x4bc38487910546 0x182441f812d00ee)) (q (w 0x1adc30382210cde 0xc9c1948c548547 0x181c1bb81b30546 0x21ba0d9c3010d6e) (w 0x2b24439801f13be 0x26ac39782cf046e 0xabc18983010366 0x4b403b866f025e))) (q (q (w 0x181c30f822103be 0xe8442641b3853e 0xa8e4ef886f08da 0x175c5ed8ad50be1) (w 0x2ffa181c031059e 0x1d5c56483f509d2 0x21bc2fb865e86b3 0x20bc2ea85f306b2)) (q (w 0x1abc5d086f510ce 0x69442643598956 0xab416389ab1626 0xc0c1518c5d06b2) (w 0xc2466681d3043e 0x30434586c50e22 0x1c645d0842d0176 0x20fc02f866f025e)))) (q (q (q (w 0x216409680770eae 0x20bc3dc881d10ae 0xb4205dc22112b6 0x21bc0bc8031059e) (w 0x1d5c497850716d6 0x181c35b837700ee 0x21ca0d2c7110dea 0x13dc46f85630bfa)) (q (w 0x3041598463058e 0x894184826504fe 0xac48581a502ee 0x20bc09682af1742) (w 0x181c05d822112b6 0x6cc30f86090d6e 0x210205dc1df053e 0x2c5c2d588311472))) (q (q (w 0x1abc304812d00be 0x25d403141a58956 0x33aa031c531106e 0x18c5118515081e) (w 0x1d2c39c892c80c7 0x147438c842d00c6 0x4bc5d086c5034a 0x1adc304812d0cde)) (q (w 0x1c4416840638a0e 0x18c01882cf1742 0x1dc4ad820f0a0e 0x18e11086b7025a) (w 0x20da0d2c4790d6d 0x239458b8a390a2a 0xabc23682e9170a 0x20c20d9c4ab0d5e)))))))) (q (q (q (q (q (q (q (w 0x6cc472874b0496 0xba45c28b43046e 0x256c0d2803108da 0x1dc02f866f025e) (w 0x8841578609025a 0x2bfc3b7406380c6 0xc42368829034b 0x182403182cf059a)) (q (w 0x19bc0978221025a 0x8a45ce87428063 0x2ec01880638c42 0x1cc11081df025a) (w 0x2ee4a789328063 0x23ec02f8c19120d 0x18a0d9c7e9041e 0x18e110812d00e6))) (q (q (w 0x88409681b30fd5 0x18c30387f30c12 0x8945ad830880c7 0x26041418b91058e) (w 0x19bc096812f00c6 0x88403980310176 0x126c17d403192aa 0x11041b3406381be)) (q (w 0x2812039c0fd0c0a 0x161c002807d03c2 0x74e20083aa8367 0x1b3a0efc0eb12a5) (w 0x10d41a8823715d6 0x1f544a98156843f 0x89633e87e68443 0x60625684c50301)))) (q (q (q (w 0x14e2114c82d105e 0x12b4500867d18ce 0x185a13fc1bd0aba 0x31941f9831b0b6a) (w 0x12b43908a010a72 0x157413f86091742 0x150c1148543037a 0x2132114c55d037a)) (q (w 0x182441f86b9092e 0x2bfc236869c84ff 0x157413f8873109a 0x150c1148609107e) (w 0x1244a981e68453 0x150c114820303d6 0x2c0c784a48453 0xa7e2a1820303ce))) (q (q (w 0xddc536827f10e5 0xedc2ba81dd13b2 0x80c2ae8005008a 0x47213fc5430452) (w 0x23c4b880cb8196 0x4342eb8159059e 0x14842d088730a52 0x187c27f81790a0e)) (q (w 0xc0418383770aba 0x269c1e885750aee 0x7ac18289370fe6 0x8a413f820303d2) (w 0xb3c2f8408f8a86 0x1c2430a87271126 0x21cc28385d70196 0x55c2bc865f0a52))))) (q (q (q (q (w 0x23c10e81870322 0x15d41e889370fe6 0xc041828577134e 0x9fc0f581e9060e) (w 0x80c2ae861f107e 0x1fca047c5430452 0x7ac404829f0cce 0x150c0de808f0c12)) (q (w 0x15e2047c2290406 0x43630f8179043a 0x61e40786670ff1 0x1cca0c8cbfb0be1) (w 0x13fa10ecbcb0636 0x64213fc61f068a 0x141c0c385d7043a 0x15d414f810d04fe))) (q (q (w 0x8a41bb81bd0aba 0x4362a1820303ce 0x61e3fe867d0ffd 0x29c09788b118d9) (w 0x33fc30d40a78236 0x24a45d087210d72 0x12ac4808609014e 0x16842568a010a76)) (q (w 0x6542a784ff0a42 0x6f42ae861f14da 0x14047822906ee 0xc0402280410092) (w 0x269c1e5857703ba 0x80c2a1810d0aea 0x10402289d88083 0x7a2020c10d000a)))) (q (q (q (w 0x150c02081eb0062 0x19f442240418406 0x23e0c388088093 0x14a44be827d1321) (w 0x7ac30f8549131a 0x150c2ba86b703ce 0x8943f940a78406 0x23e471808e821b)) (q (w 0x1a2c515865f046e 0x9840de855d0c3e 0x80c2a185750d6e 0x43208dcba10082) (w 0x150c0de855d059e 0x10408d82c7014e 0x43416787e8821b 0x98408d82c7014e))) (q (q (w 0x12443940a78082 0x6f42ae80a7106a 0x12602082610a86 0x8dc1638aaf011d) (w 0xa0430f85790a32 0xf2c0f382530a52 0x80c2ba8049134e 0x150c02086b704c2)) (q (w 0x23a053c55d037a 0x1a5411b85a10d66 0x29c0cc847d158e 0x140de855d0c3e) (w 0x14a43dd828103d6 0xf2c35b81e704a6 0x80c2ba8049134e 0x1062a1804104c2)))))) (q (q (q (q (q (w 0x7a41e2808907f5 0x1044d3841b0e2e 0x15d4101861f0a86 0x29e2020c5430406) (w 0x29dc2cd40498a12 0x2f8435a408f8b3a 0x308a053c433170a 0x4fc31c410d882a)) (q (w 0x35c20c3cc7b0237 0x3dc08d8191969e 0x23dc3fe419591fa 0x79e405880103bb) (w 0x24ca101c8f70fcd 0x1d1447e8ca3169e 0x2fc423c413d827a 0x12cc1c7421d8ff2))) (q (q (w 0x8962558af51202 0x1e02114cae10e89 0x1fac3c081391196 0x9fe1a48d3484a7) (w 0x1e02140c4a3063d 0x2faa14fc7f5160a 0x4e43f542a38cf2 0xa8c56542ad8f02)) (q (w 0x1c449942a3855a 0x4bc06d42d180d6 0x36c06482d081b7 0x972064c2a3055a) (w 0x28605080a3084a 0x1dcc05088fd05a1 0x11b4235805705d6 0xab409787ef08ce)))) (q (q (q (w 0x2fac09340a18192 0x28401382ad025e 0x1d140a087ea804f 0x10b414c4027804e) (w 0x4bc09e87ea8143 0x9e0138765055a 0x2342051c7e3167a 0x69c55f40c997e2)) (q (w 0x4f60e582f681b7 0x72e3c181391001 0x1b9a0eac1d516f1 0xb4c41b425d8476) (w 0x1e5c06f88448533 0x1a4c48083aa8547 0xad400b82b2855b 0x123431a85c0802f))) (q (q (w 0x8bc33042b584c2 0xf92168c7ef056a 0x40c3f7822f04c2 0x1fbc15a822f0862) (w 0xb461688261088a 0x10042068afb0fe9 0x14fc3f58b851242 0xdc43f384cf073a)) (q (w 0x118c522835506d2 0xb4411787ef004e 0x24ca168c63f071a 0x122402582d101fa) (w 0xb4611782610c7e 0x1fac24880271445 0x6043f842d185a2 0x1fcc63985890abe))))) (q (q (q (q (w 0x24ca169c1ed159e 0xba63f785991866 0x157c0c0891f0fe1 0xba430287f318e6) (w 0x2fb43e4834905a6 0xb4e1cc8253094e 0x7d424380f31265 0x106c27c8acf08c2)) (q (w 0xd241a684a70732 0x7d62bf82530fde 0x1fe45eb8b0f0bdd 0xac44987ef170a) (w 0x1fbc0fa837f0afe 0x17bc1bd864e83eb 0x14541dc849d1126 0x1fe45eb8a230056))) (q (q (w 0x1f943f684e714da 0xddc3fa87eb004e 0x1fd416c81f485d3 0x2e120fac7eb004e) (w 0x2afc20242eb8fde 0x69c34f86e50a2e 0x2f5c23c85ef06f6 0x1f943ce87ed093a)) (q (w 0xbee3fc83b90fd6 0xbac3f7846b0439 0x2dc26282fa843b 0x17bc1bd83470d6a) (w 0x1fb428a87f91126 0xac38287e50766 0x2bfc5eb8a23093a 0xbae10e80270fd6)))) (q (q (q (w 0x1fcc26389ed14bd 0x1ad405b84c305d6 0xdec64783470da6 0x127444987050bde) (w 0x288c01585150fd2 0x1fb43fc8bd715fe 0xecc3f580270fca 0xb4c10140b7843a)) (q (w 0x100457f87e9043a 0x80e3f580270a2a 0x130c4f682e911dd 0x1fac57f87e9043a) (w 0xb4e10187f5004e 0x1fcc17481a10fe1 0x1c1436d80b70bd6 0xb4c3c48a0b0056))) (q (q (w 0xd1c35a8c8f0dca 0x80c0fa87e7080e 0x1fb428a8aff0fd2 0x1fac0138a23093a) (w 0x2de3f2821d0766 0x2dc1ce856d07a5 0x1f9c207874500ae 0x100410187f503ea)) (q (w 0x288c28a87e90922 0x1fac129802715fe 0x152c5f540b7843a 0x68613f89990286) (w 0x4ac3f381450451 0x1fac3f78083127a 0x2dc0d0846d0eca 0x4b20d0c253043a))))))) (q (q (q (q (q (q (w 0x1fac01385151832 0x6845f580b7041e 0x50467540b784a6 0x20c3e5891a8343) (w 0x50448d41f580fa 0x19410a42038022 0x8a61678336843b 0x94e07e81010f45)) (q (w 0x602018c03109d5 0xb1c6aa42d38abe 0x8fc3978729025e 0xb1c56042e9955e) (w 0x137c272828a85d7 0xa2e145883a85f7 0x6f429e83dd08e5 0x1f1c19680f90ef2))) (q (q (w 0xabc0bd828d0bbe 0x13ac304817102e6 0x1e245058859098a 0x4bc58e8aa68603) (w 0xb1c07c89ab0622 0x1f1c15f8313065a 0x3e6304817102e6 0xb9c24889af0ee1)) (q (w 0x10b427e83950db2 0x3e413285bf0b76 0xac38283010fde 0x31fc4158a8b098a) (w 0x16042be857f10b2 0x2124270834f0af6 0x5c40b682fb0c12 0x1d4a07cc65102e6)))) (q (q (q (w 0x100412a895d0282 0x13842c085a7051e 0x3e441d884909c6 0x169c20083c885f7) (w 0x212424b84e309c2 0x4b2180cba10d8a 0xed44da805f01ba 0x1354180857f1056)) (q (w 0x20ec24b88190f66 0x1e2435d884901f2 0x3e45a5885881f3 0x27c04c812a81f3) (w 0x15f42d3828f04b6 0x138c27080f910aa 0x3e617d817102da 0x237c0fdc2c703f5))) (q (q (w 0x5ec015890b0566 0x26c42758c6f18fe 0x5cc0b684e109be 0x140413287ef02e2) (w 0x137c07c86b70f62 0x5045a840f989ca 0xa3c11b82550ea6 0x3e440288490b02)) (q (w 0x1e34553883a85f7 0x219426082810962 0x5c40b6831b1092 0xbac4bf428182e6) (w 0x1e32140c31b0502 0xe4c0e386fb1646 0xcc442c849713ba 0xa04130835b1076))))) (q (q (q (q (w 0x1e32180c31b1092 0x2e2c16381390bc6 0x109c453868b11c6 0xc6c42487b104ca) (w 0x31043f7828109d6 0x20ac1808b0d10b2 0x108c04f809b0132 0xa3c200823704b6)) (q (w 0x138c27084df0b4e 0x5b407c88050656 0xbec275817302e2 0x5b417581968133) (w 0x9941f9409b82e6 0x1fbc04d809f8f62 0x20140e3831b1882 0x71c04f409b89d6))) (q (q (w 0x42c073409f900a 0x1d84607848f0c8a 0x3741c6803b0726 0x2e6c50580b304d6) (w 0x13143c483f11586 0x20ac0e3809b013e 0x15f42bf885918fe 0x13ac04c861f0af6)) (q (w 0x3e4402831b05f6 0x5b43d984d5069e 0x1dc201dc17102e6 0x1e3406e813f1332) (w 0x21243bf8ac30e5e 0x3bc0bf409989d6 0x4e40a0878d18fa 0x5c40b9816d025e)))) (q (q (q (w 0xdbc029409b9092 0x212427084df11e6 0x26640c3409f8076 0x2a8413980dd0f1a) (w 0xc6c4248497010e 0x5cc0b68171100a 0x27a059c03b10ba 0x2e1c27582c70b9e)) (q (w 0x20145d0868b0e4a 0x27e0b9803b10ba 0x50404d864718f9 0x5cc0b6809f025e) (w 0x2cc41d884902e2 0x17c11f854c813f 0x4bc04d812509d6 0x7ea07cc03b10ba))) (q (q (w 0x37407c8b870452 0x20ec04f87ef112e 0x2e84345831b0166 0x5b40b88c7f100a) (w 0x2a9464b409f82e6 0x1ecc26a855f0a6a 0x217412488491032 0x125c04340b38076)) (q (w 0x4bc093883b01ba 0x13ac58687250c0a 0xec42e884909c6 0x160c40281710636) (w 0x3052043c09f09be 0x19ec15982c70bfa 0x5c40b684e508fa 0x160c27f817702e6)))))) (q (q (q (q (q (w 0x9bc3f784df09c2 0x137c04388f30fde 0x21e04f880509c2 0x1c2c04d810d0511) (w 0x135426f88f30fde 0x27c40c87b309c2 0x127420284ab1202 0x125c41d8b9f0bb6)) (q (w 0xc6c043885903e2 0x212401d885d100a 0x13ac11f80988137 0x217404388590136) (w 0x21e402831b0076 0x137c0f884970515 0xec42e884909ca 0x26604388050636))) (q (q (w 0x161c2758abd0e49 0x1bbc0de80dd06ca 0xd6c3d8826507e6 0x137c043809910b2) (w 0x5c418d803b10ba 0x17743c64087900a 0x212409f81390ee2 0x157c5314099810e)) (q (w 0x23dc424409b892e 0x2c4a04fc03b10ba 0x1cbc5a1859b034e 0x1ecc26a80b3192e) (w 0x2e8437a8aa51032 0x212401d885d0abe 0x27c41586331446 0x2f7c42c88490132)))) (q (q (q (w 0x21e04384e309be 0x27e04c8a231091 0x30b42cd841501b5 0x20643d984d50c26) (w 0x2fd441c823f1092 0x13ac5d086f50132 0x27c01d885d010e 0x21e5fa880a8077)) (q (w 0x2663a78ceb0755 0x27e2c6850b0469 0xbfa059ca2709d5 0x2e1206dc35b099e) (w 0x81463440f98076 0xd4a086c41d08fa 0xec235416d8076 0x3e01d800e82e3))) (q (q (w 0x22006c03b0019 0xec49e40098076 0x61e01d8bfc82e7 0x296a0cbc03b0fa1) (w 0xec1b341a78076 0x81601d888483f7 0x3082140c03b13c9 0xec51b42898076)) (q (w 0xa3e01d85c08517 0x357a175c03b18b9 0xec27c42fb8076 0xc0601d85ec85ff) (w 0x109212cc03b04b1 0xec58f43038076 0xc1e01d8a54860b 0x10820fec03b03f9))))) (q (q (q (q (w 0xec2b8431f8076 0xcb601d88dc8657 0xeea198c03b0f49 0xec0a443458076) (w 0x9d601d82748293 0x27ea1a3c03b0dd1 0xec2a943498076 0xd4e01d837c869f)) (q (w 0x8c21acc03b0cd9 0xec03942318076 0x29e01d80a680e7 0x28ea01dc03b0569) (w 0x113c64a42b5871a 0x2e7c0f889ab0e5e 0xb8414482c283e3 0x36c16b428982de))) (q (q (w 0xcfc5c78a8081b7 0xd0c60b42d78686 0x71c5cd43658682 0x1fec1a1833f09d6) (w 0x16b41e2817086cf 0xfaa1b4c57d123e 0x2e6c35781bd135a 0xd0c19f833d0956)) (q (w 0x27f4411437d8afa 0x1004048855d006e 0x282c1f583e311e2 0xcf425587890d5e) (w 0x9543a48531067e 0x4aa048c37d046e 0x208c01b837d825e 0x84c200855d13fa)))) (q (q (q (w 0xfac1f188f100be 0x1e245cd86af1416 0xd0c19f833d0956 0x204404884eb0a62) (w 0xdfe5e280f88123 0xb3c1b289bd0be9 0x2e945e785071046 0x14c438683770122)) (q (w 0xd94118836686cb 0x73c5c540918122 0x9d20e7c31b170e 0x9d61ad835f1706) (w 0x27fa17fc71d05fd 0xbfa1b2c3410686 0x207217fc3a306d6 0xd921c7c0910df2))) (q (q (w 0xe3e1c7836596ce 0x20741c78c270ff5 0x2cbc1e740918122 0xe761b287fa871f) (w 0xe3e1a0833f071d 0xe863548b390739 0x5ec27988af0959 0xcf41d083b58f9a)) (q (w 0xe86048881b0686 0xb34411846d0ed1 0x240c29b43b9859e 0x1ab450084ed07c6) (w 0xcf401584ad0db6 0x24440d8343067e 0xeee2c083a1103a 0x1a541dc81410675))))))))) (q (q (q (q (q (q (q (q (w 0x1d242d4823708fa 0x141c2d388150846 0xcf401586db09da 0x12b450085370aba) (w 0x206c1d0881d0686 0x20442c0833f0122 0x24440d83b50776 0x27aa048c343067a)) (q (w 0x207a1d0c343067a 0x206a16bc09105ae 0xac36d83a115ae 0x1f3416b881d0c0e) (w 0x7460f981d085af 0x1ab41dac87f1029 0x207c19f833d095a 0xb5c1ce43b98122))) (q (q (w 0xd4c53d88128777 0x1b6c1d0881b06be 0x1f341a0833f0056 0x20741dd83b91022) (w 0xb5e40a82d706ce 0xd9e52085b70d11 0x204c2558af5071d 0x2240b98a2706ce)) (q (w 0x2e6a1b3c2d7055e 0x35440e88f10ac2 0x13b42df850d04d2 0x12b436d87051402) (w 0xcfc19e82ef0056 0xd0400088170686 0x24440f82d7041e 0x640d8367073a)))) (q (q (q (w 0xf8c2c985d911e1 0x1b6c3568a0109da 0xcfc19e802b095a 0x440882d70686) (w 0x24440f881b06ca 0x231c47840d58ff6 0xf8c0bb805f0b26 0x280427684f307d6)) (q (w 0xac25686db0d5a 0xb5c1a1833f067a 0x2044048881f1036 0x16fa000c0d50002) (w 0x65c00040d596ce 0x2042000c2d70112 0xcfc19e8001076a 0x12ac3578091103e))) (q (q (w 0x24618c8c068003 0x2b643c282c70d95 0xa3c231829301de 0x205400087e5045e) (w 0xd0419f8a7a84d3 0xf22134c2691026 0x9a440a42d78922 0x1d24207892084d3)) (q (w 0xcf4093812f028a 0x1cc451a433d867e 0x3ac07484a50d12 0x1f9413480ef01da) (w 0xcf619e833f8002 0x2243e6823d0761 0x4b402f833d1022 0x49c0a28749025e))))) (q (q (q (q (w 0x205400087e5067e 0xd041a180d4867b 0x4e45e4826504d2 0x43f2833d0f0a) (w 0x12bc1ca4001902a 0x1adc303837681ab 0x149417286d88273 0x260c4800884d3)) (q (w 0x7b219ec52f1015 0x161451083a3172e 0xd06038812c867f 0x61a1a1c28b1339) (w 0xd962c28187810a 0x35921b3c42318ad 0x1154145438f828a 0x11645d6439d8952))) (q (q (w 0xec657f87ea8743 0x2c003896b1181 0x4c43db43b581d2 0x21dc614880a8263) (w 0x30444d543b98fea 0xeee5d0868b1912 0xf164188d0f17e9 0x1fc425b840d0fd5)) (q (w 0x306a1e4c23f0ff2 0xf261e283c90f7e 0x403480670c45 0x125c4da897080cf) (w 0x210430380dd01da 0xc4c223830b0612 0x6f4178880b109e 0xa5460280670436)))) (q (q (q (w 0xacc01b82650162 0xd2c43b8c11056e 0xf2442d87bd0fea 0x242c3c486bb078a) (w 0xeec25689270056 0x2c60a28bd880d3 0xea14ac50f0bdd 0xa2400442f1899e)) (q (w 0x41408386c28013 0x41e42189aa820b 0x15ca144c20f0dd9 0x18ec19c83370346) (w 0x23d4275430b8d2a 0xf2e07e828e8793 0x347c2758b411af1 0x18141bb89b907e6))) (q (q (w 0x265c27381fb0c3e 0x202c13283cb055e 0xf3e07e80c10016 0x1dda1e8cc110b95) (w 0xf44236884f107a 0x221a1e8c7f50636 0xf441e541fb83f6 0x202c1e78ba10d16)) (q (w 0xdec16b848687a3 0x3e442784ed0732 0x118c17e80a706aa 0x1b14238885b0156) (w 0x113425688af1742 0x21a426285bb0b7e 0x26ec132886f14b2 0x3f41e886770f12)))))) (q (q (q (q (q (w 0x29e00083cb0182 0x182416bca6b0685 0x29e07e80c1014e 0x182407e80c105ad) (w 0x21bc23f89c085af 0x3f425689270cee 0x5dc16242fd8882 0x202c1f9826505fa)) (q (w 0x110433b84eb1a3e 0x199c3fa42fd81fa 0xf2c2758d1f05fa 0x202c07e84410cee) (w 0xbf407e895a85fb 0x26ca1a1cbc705fb 0x19dc1a1800b014e 0x110407e82fd0c12))) (q (q (w 0x2c30481fa814f 0xc320fdc0c1000e 0xb5e30480fd05ae 0x4540458af7019d) (w 0x30c4a682a908be 0x30e330800b000e 0x2a620082370151 0x3f405380c305ad)) (q (w 0x2c1c1d740c3841e 0x182400580c309d6 0x7ec22080fd014e 0x14a061c0a701fa) (w 0x202a067c93718ea 0x304208ac0c3167a 0xabc55e811508da 0xf3c067411581fa)))) (q (q (q (w 0x51c520884f0116 0x1c08a87f512ce 0x45606180a70016 0x24dc16383b5020d) (w 0x29c1e78997057e 0x41e4b3812f0186 0x5143ac8ae1109d 0x1e4c4b387771062)) (q (w 0x41c3fa82cd0262 0x2e8434581150eee 0x29e061880b014e 0x2ea2039c00b00e5) (w 0x198c42140c3828e 0x51c0a187b50116 0x41e0058007025e 0x1e4c4278b170e6d))) (q (q (w 0x1dcc0938999025e 0x456053884112b6 0x2e843458107024d 0x26644674107822a) (w 0x2654349890106a2 0x11b44278c110282 0x13ac08380c30eb2 0x210a083c0a7022a)) (q (w 0x1e4c06b86991302 0x28b442780a7119e 0x2664093814712b6 0x9946b54115820e) (w 0x33c367884301be 0x22c1d5852f067a 0x1e4c4678115162e 0x4bc0a3812d109e))))) (q (q (q (q (w 0x1c08381271332 0x33e05388410016 0x3a405388cf109d 0x4444278a23019e) (w 0x2082067c0cf01d2 0x4cc1a84107831e 0x5140bf4115919e 0x32e15080ca8267)) (q (w 0x50624b82ad170d 0x23f20fdc45d054d 0x45457f82a9825e 0x2e8436280cf109e) (w 0x1bba053c0a71082 0x2b3410d40cf9662 0x11f44d5866b0626 0xab657f8840822b))) (q (q (w 0x18ba16bc46d0eed 0x434f42fd8002 0xd0e0008a50867b 0x325a1bdc001191d) (w 0x415243998002 0x60008abe854b 0x2532082c105051d 0x3492082c1051066)) (q (w 0x44642781110bba 0x44442781050559 0x4462c381d6820b 0x2e20ebc5830fc1) (w 0x16241b640b982de 0xdb62c483c0855b 0x2d421e0c7311525 0xaf440443cb847a)))) (q (q (q (w 0x5a40cc43cf9016 0xcdc1258ce482d3 0x66623e86950e5e 0x1fcc3f189f90e89) (w 0x128c4cd43d18fea 0x275c27b865e87a7 0x2024614887287c7 0x2fdc40043e58fe6)) (q (w 0x1e521fac7ab0f16 0x226c2ad4405818a 0x21840ae88610c0a 0x1222210c6051866) (w 0x1562212c261045e 0x174a218c5550c3e 0xde4599443386b6 0x19410b4379899e))) (q (q (w 0x63c4e84445847a 0x15b410681e4889b 0x3ac38f41e58836 0x26c4275420d81fe) (w 0x11562ec84ea889f 0xc1222fc1fb00d9 0x118611982c30362 0xbe2050c5d50141)) (q (w 0x108201cc2f70072 0x1d2a0f6c1ed0746 0xe9a235c0770112 0x1dcc27543a780fe) (w 0x7ac0b48c30891b 0x123e1638b4282d3 0x9ea24dc6c5175d 0x2632091c51d0246))))))) (q (q (q (q (q (q (w 0x97c3b3427b8926 0x1841f4425f901e 0x125c3d640f581ea 0x23f46758ca3169e) (w 0x110407986768927 0x64647e819081e7 0x19bc3808a4b1235 0x58224ecb4f05de)) (q (w 0x360423e416186f6 0x1bca254c84d1002 0x2bd421689b50866 0x10ce0ae84ab026e) (w 0x10b462c81a1026d 0x213c17487ea826f 0x1884425857b0a9a 0x272c426835b0df2))) (q (q (w 0x20043a7831b047a 0x17c2ff811f026e 0x152c275812701ba 0x4d42ee8b09025e) (w 0x1cc4231411f80e2 0x4bc08f812a826f 0xdf403880f6823f 0x6c40fe4071823e)) (q (w 0x246a08fc233046a 0x4d4092806b09a6 0x4bc4b3807112de 0x3bc26989c88343) (w 0x4bc4b381a10202 0x1c7c44b41a180e2 0x8620fec0dd0363 0x1abc33583e90152)))) (q (q (q (w 0xcb402c84ab08fa 0x5dc0c580d906aa 0x19d457781b508c6 0x4bc0fe802705be) (w 0x17c3b984eb0396 0x2fc03c817101e2 0x316c09a81a10212 0xfac1c9804e80b3)) (q (w 0x118c1aa84ab0d5e 0x3c402c806d0fbe 0x2fc09a805f00f2 0x4ac0d086bf0212) (w 0x2b0c426404f825e 0x174406e806d0fbe 0xc641be807908da 0x684084804f0f16))) (q (q (w 0x4d43b984eb0396 0x13e097812718b6 0x4d4027806b0255 0x1e41be404f825e) (w 0x2a6074811880b3 0x1eb404684930865 0x15c05487a902b6 0x2360388ca3025e)) (q (w 0x684046831b112d 0x2a43d1838f004e 0x1c4651812f00ae 0x15e09788ff00b2) (w 0x9bc18d83f10de5 0x5740ac87a30862 0xf0c00183cd11fa 0x46c3b984eb00ae))))) (q (q (q (q (w 0xe3c0138071025e 0x13c0d080591946 0x166533816c80af 0x64402b81710235) (w 0x80a02bc04f025e 0x4bc57c80710552 0x13aa027c04f00ae 0x29c3614057983a)) (q (w 0xe7c1eb80da811b 0x1ee03d84ea8153 0x49a06cc25509d5 0x4bc09a849d06ea) (w 0x652038c04f00e2 0x4bc02780710bba 0x2bcc305835a809f 0x71c36186f316ea))) (q (q (w 0x1a942a68473047e 0x1c402f812a80e3 0x1b42038c8fd0f46 0x58c0b283471852) (w 0x1a2c47b86c302ce 0x13c27580711742 0x2e9c3d487a31266 0x5145a788fd1946)) (q (w 0x1dc0954071871e 0x29d40a2819100e2 0x36e102846280e3 0x3c628a817d1169) (w 0x2ed208cc24f09d5 0xc5c00a411b8636 0x58e2f48b7a802b 0x596200823714b9)))) (q (q (q (w 0x59e41688f710d1 0x73a0bec4150a29 0x1e2448b8ba10d16 0x86a0cac7250323) (w 0xfd20d0c151029e 0x47c4c641b59252 0x73e18d81f08397 0x1e043f984bf0fe9)) (q (w 0x5a0fec7e70fc6 0x151c10c40178cae 0x33ec43142038436 0x63c13d81ca840b) (w 0x4c616e81308397 0x86e4c682c70581 0x8d63fc831b140d 0x1ff441a8c290fcd))) (q (q (w 0x203c5e58478849f 0x204285896c84ab 0x1f04056850502ba 0xb3c59e408186d6) (w 0x210447b88368553 0x242440042c1904a 0xee216fc80f1796 0x72a174c47d0d2a)) (q (w 0xd7c45d41cb8b16 0x100c25083aa86eb 0xe7e31882a486fb 0x128c35e42d585aa) (w 0x185a1dcc7830e3e 0x175c60086bd077e 0xefe11d82390636 0x13aa1e1c40f0a29)))))) (q (q (q (q (q (w 0x29640ab43cd8b16 0xddc3e78861143a 0x105646587828807 0x1ef2218c6d709d5) (w 0x13aa219c14f17f2 0xb3c05a43498692 0x2fc30540b59822 0x38a239c8870036)) (q (w 0xb1c44e40e38932 0xdbc443860b11ae 0x27e04f84ea88f3 0x1e8a249caff0ffd) (w 0x3ce43080f30522 0x14e212ac2af04a9 0xe6224ec1c30aca 0x7e429c4399954a))) (q (q (w 0x1a8427541c38386 0xb0c13e811e83f3 0x47e2c3818d0fb2 0x8bc522815b0d45) (w 0x13aa037c06f10c2 0x4c17e40ad815a 0x13aa17ec029054a 0x136c30b409d813a)) (q (w 0x116425744a189ba 0x12be2b680f888b3 0x24a438f8513018d 0x926124833a8963) (w 0x1ff2259c95d0ffd 0xb2c12443838706 0x73e0e7884c8493 0x1a1225bc2e114e1)))) (q (q (q (w 0x12bc65d429b8536 0x4441288304895f 0x9461c184b28223 0x1b7a182c491090d) (w 0xb1c09144bf846e 0x3e2260cb87046e 0xb9466244c393da 0x4462c3811085cb)) (q (w 0x9841178a6b01f1 0x15f42608b50898f 0x642260cba10d16 0x71c1f944d390ae) (w 0x55438a87b889ab 0x14d41cc415582a2 0x137e08d82d68733 0xdb2270c6050df9))) (q (q (w 0x11ba1b6c4e708ca 0x2a4c229828106d2 0xddc45d43698e36 0x1fd4639871489c7) (w 0x13ba272c8ef0fe6 0xc12274c4d909ae 0x30bc5134305885a 0xfc2277c58d14a6)) (q (w 0x124a135c26b063a 0xad454a403b8076 0xad63ff84b30802 0xc7645087130695) (w 0x1ffc3a387131015 0x184031879289e7 0x1b242b489930706 0x18ec255890115ea))))) (q (q (q (q (w 0x1865d0872108fa 0xdb2031c95d0fd1 0x128c5fb436d88d2 0x1e0c20c84088947) (w 0x1ff227bc80b0e8e 0x13e63b3874715c2 0x1d7c39f8ae10f0d 0x1ff4207840889fb)) (q (w 0x13f227fc7470f06 0x152c51f41b98372 0x19542c3860512ce 0x14162c384ea89fb) (w 0x13aa0f0c1e109d5 0x614275418d831a 0x20e04184ea830b 0x13aa045c20f0115))) (q (q (w 0x83c0f442338466 0x96e107825a83d3 0x13aa0c7c18f09d5 0x1dc275407d80fa) (w 0x88e11184ea80ef 0x163a044c08909d5 0x1634275450d841e 0x144e33f84ea8a1f)) (q (w 0x2d8a28bc63709d5 0x83c4404525841e 0x5ce0b984ea8a53 0x13aa1b9c37309d5) (w 0x83c2a7452b8c56 0xf7e10783de8a5f 0x13aa29ac20f1451 0x1a1c27545378a96)))) (q (q (q (w 0x14ee2b384ea8a73 0x13aa29fc70309d5 0x1f6427545438dc2 0x152e4ad84ea8a8f) (w 0x13aa2a7cb1509d5 0x30e42754553965a 0x15665a484ea8aab 0x13aa2adc8f309d5)) (q (w 0x83c4a045619afe 0x159610785e48ac7 0x13aa1a9c20f06a5 0x367c2754567984a) (w 0x15c610789be8ad3 0x13aa2bac95309d5 0x83c0d645498a92 0x15de1078a6c835b))) (q (q (w 0x13aa0ddc1bb09d5 0x83c4d945798cb2 0x1616107865c8b03 0x13aa2c3c6d509d5) (w 0x83c5c9458b9306 0x5fe0bf84ea8b1b 0x22da2c7c20f0ef9 0x278c2754593841e)) (q (w 0x166e49b84ea8b33 0x2a2a00fc01f09d5 0x171c275459d841e 0x16ae5bc84ea8b4f) (w 0x13aa195c32b09d5 0x83c65043318662 0x110e22184ea8b6b 0x13aa17ac2f509d5)))))))) (q (q (q (q (q (q (q (w 0x1f5427545c191a6 0x172e10786688b8f 0x13aa285c50b09d5 0x45c27542098412) (w 0x7be0f784ea822f 0x16ca148c29109d5 0x88427545b3841e 0x87e10f84ea8443)) (q (w 0x13aa118c23109d5 0x6cc27541d583aa 0x60e0c184ea8367 0x13aa2e7c88309d5) (w 0x7d427541df83be 0x174e4fb84ea83eb 0x13aa107c20f0769 0x4cc2754107820e))) (q (q (w 0xed61f184ea8267 0x13aa1f1c44d09d5 0x5a4275444d88c2 0x9ee13d84ea82d3) (w 0x13aa230cae909d5 0x86c275446b88d6 0x44608884ea8437 0x13aa172c2e509d5)) (q (w 0x72c275447988f2 0x13be27784ea8397 0x13aa040c08109d5 0xad4275436f86de) (w 0x47e08f84ea856b 0x13aa079c0f309d5 0x19e451f44eb89fa 0x118227ec967189e)))) (q (q (q (w 0x227440345d58286 0xabc5e5880f1016 0x23f40fa83728bb3 0x18e424685370c4e) (w 0x17620fac12f027e 0x176602782cf167a 0x3841ad814709f9 0x9cc0ca81990a0a)) (q (w 0x214c29882af0e4a 0x13c18d887710c6 0x2e8418d868b16b2 0x3862ec880f10a6) (w 0x144c29685450b51 0x168c0698023030a 0x1c7c5ae82330a96 0x15ec01b89ab046e))) (q (q (w 0x34e04482cf01c2 0x1d1c4d580710e3d 0xb3c0698b3d11a2 0x616038874681a7) (w 0x1c7c152862d048e 0xdc5d089ab0d8a 0xb3c3d088030ffa 0x6661ad844e806f)) (q (w 0xda119c0710ea9 0x200201bc0d30552 0xde1678037167a 0x34e2bd81b303e9) (w 0x58201bc04f006d 0x14545118243082e 0x6ce246875d16a2 0x2cf44ea82cb0592))))) (q (q (q (q (w 0x34c40788630f8a 0xabc070803710a6 0x218c3e281b281a7 0x13c465a83e88367) (w 0x243c0618019106a 0xe406e80af0426 0x9bc44b83f30572 0x192c371851b0992)) (q (w 0xb2456282390ca6 0x26ac5a88ce70596 0xc6c43187c5055e 0x19ec3358ba10d16) (w 0x12ac357847d0c76 0x2d64027802b0db6 0x34c6408ba10d16 0x203c429886d0636))) (q (q (w 0xabc0708591006e 0xd40e840198a62 0x1e84403854d1192 0x137426b85ba806b) (w 0x9241648034806f 0x202c043823f1072 0x19ac5d0868b1006 0x11b43b3403588fa)) (q (w 0x92c0c24087859a 0x1a2c53e8b430f06 0x51c23040d39742 0x1e0a070c5d509ee) (w 0x94423a84eb0286 0xb343b380e10ffa 0x386400880b01a6 0xac38280370321)))) (q (q (q (w 0x6461378531030b 0x2d1421040e181c2 0x74630283a3067e 0x1ddc061c0dd0185) (w 0xc6c08d8b8d112e 0x7d629880350e4a 0xaac251849701cd 0xb24320856b015e)) (q (w 0x30ec44b82390476 0x2e1c56282b906fa 0xd2c418831b16a2 0x7d439287bd10d2) (w 0x19ac33d8705006e 0x9bc34586c50e42 0xd45d0847d0056 0x14c415780e1195a))) (q (q (w 0x9bc0c240e1809e 0x3860708454830b 0x38401a872509bd 0xaaa01ac5310032) (w 0x13c01a40e18ad6 0x1c7c245861a806b 0x15442ae80f30522 0xd42bd86050746)) (q (w 0x10bc2498ba10e42 0xd4c24940f39002 0x3ce40080f3085e 0x39e41b88cb01cd) (w 0x2bc0738aff1505 0x84431482b90c82 0xb2444b803902a2 0xc6c1f982390476)))))) (q (q (q (q (q (w 0x6141a98b51170e 0x10bc079826f006e 0x2e843458531055e 0x1c1423e863b0cf6) (w 0x79407c40398056 0xd401c80f386b6 0x15842d640398032 0x15ec2b6841b0736)) (q (w 0xe6027803883cb 0xd20f2c1e501f1 0x293c02b41f596ea 0x1004207874701b2) (w 0x7d440087fd0966 0x14c40c28039006a 0xe601a8199009e 0xd421784c30031))) (q (q (w 0x191457f80e68333 0x225c60782b9015e 0xb240a881c50422 0x2e1c1f9831b16a2) (w 0x1a2c249826f006e 0x1c1423e867b1742 0x46c62640af8056 0x640cc80af1002)) (q (w 0xd4354804f0072 0xd607e83448033 0x1d3a01cc2310031 0x24fc42780af84ce) (w 0x5a0cccb170a2a 0xc5c18a819d029e 0x19ec4d58b430b86 0xac382803708fa)))) (q (q (q (w 0x8242d5401784de 0x12e02581e10a2e 0x50c4cc85371239 0x1ffc0f687fc829f) (w 0x124424b8401081e 0x1d1c0a7825f0c1e 0x200400c858300e2 0x6761578bcb101e)) (q (w 0x67438f83d30f05 0x20044078bcb0bae 0x155c093419d855e 0x6720f0c1430a6e) (w 0x6160278531030a 0x202a0cec04f17e9 0x7b60c2880f0f7e 0xba20fac72510ed))) (q (q (w 0x7d40c282af0f7e 0x238a0f6c18503da 0x1a5433d863b0c9a 0x13c0f641f58636) (w 0x826154825483db 0x1c41518a0f02e1 0xfcc3ae8b59037a 0x214c11a84510636)) (q (w 0x11f4345863b0412 0xabc12a826f1742 0x5c602781ed030a 0x5c60b886f90031) (w 0x20c20c2cb730031 0x3f42a541ed8e4a 0x84612888008413 0x61401c804f0322))))) (q (q (q (q (w 0x26dc05887a28073 0x1064498822b0e8e 0x20e44ae871f0802 0xf5400c880b0ffe) (w 0xdc0ca88408163 0x646137802b0e0a 0x32b4058853115fe 0xb2407040b1809e)) (q (w 0x125c3de81bf0476 0x12541f98b5103ea 0x9bc0f681910e4a 0x11f42988cad0422) (w 0x13c0588ba10d8a 0x12f201cc1850072 0x124c40040b1892e 0x6140b880190982))) (q (q (w 0x6437c804f0072 0xe655281608033 0xe3403b84ef03cd 0xb4c5408747037a) (w 0x202440588011766 0x1bd4157880718ca 0x643c48a0b1742 0x5860388b1681c3)) (q (w 0x5c606e80ef0361 0x6162df838d0609 0x157c13985db0071 0x1bd426285bb093a) (w 0x9bc01b87891416 0x1a2c124802b0e0a 0x134c0aa81671742 0xb24165839e8073)))) (q (q (q (w 0x20c42628b870386 0xe43de886916a2 0x282c5d086c50d16 0xac38280370f12) (w 0x9bc0b8854b09a6 0xaaa01cc0e10032 0x1eac4ba8c9b030a 0xac38281710072)) (q (w 0x9bc00c87891416 0x3742a5403981c2 0x143c22181bd0972 0xe40708019055e) (w 0x24a406e813282cf 0xc6c1398ceb112e 0x134c5d086f51766 0x5c607080190072))) (q (q (w 0x2104030816112b9 0x59c26981711062 0x57c07080190072 0x38401c816709a6) (w 0x13c00c87891416 0x8a409e88968073 0x11f431d8ba10d16 0x170a030c26f0032)) (q (w 0xfc40bd8c71065e 0xfe43fe40e184de 0xe341ee840100be 0x2a045ee820306aa) (w 0x2024405817b13d6 0x2e8437a880718ca 0xac36d847d0cd6 0xe400c87891416))))))) (q (q (q (w 0x57e392886e827b 0x58609e80390032 0x5820b3c26f09a9 0xe409e8167009e) (w 0xc640f087968073 0x5c167806113aa 0xad4108401789ce 0x19e40bf80dd04a6)) (q (w 0xb343a38767028e 0x1bd440080d31766 0x20242558af51742 0x1d3a069c80b0032) (w 0x245403b846b0936 0xfcc11b824b037a 0x4f61378ba116a2 0x1f411b81bd0a75))) (q (w 0x29c3618b5107e6 0xf341578587027a 0x5c1bb857904de 0x13c06980190072) (w 0x2f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,30226724577590380878692386),(1,121510666289266),(4,1121499123834781831),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,3367551376800415157656411500290138221190660130),(11,1080966172868272174),(12,15772106807),(13,9150620989089882620001),(15,71939572589096242903318574),(16,13355925639),(18,9150539914950606962823),(19,12214255649),(20,1035928528602734689),(21,420),(22,101715027239046),(23,75262938014921055301386375),(24,1531950),(26,1058466322848047246),(27,203417369485362),(28,1080990366889304119),(29,68311171816739779178348576),(32,16846266539),(36,108203325485551235583762470),(37,71939757169115423730196526),(39,33),(40,9187537010630480781426),(41,9150666050926625734753),(42,1116995522328051832),(43,132502560841774),(44,14228799692),(48,74960263522849375241297952),(49,8043600124601229033504),(51,14351922699557398528015),(52,74962256289203565623631904),(54,126457662824562),(55,1017933926202007666),(56,1286289),(57,129208120205459),(58,136903090692231),(59,9731956782),(61,113809185431598),(62,9597706286),(64,579425761895353477014722854958),(65,9597673518),(67,1121498565689417783),(68,13892706350),(69,7600707155339020124207),(70,131950657454192),(71,61146921975065661993044060364001869858),(72,2176931996571732779034),(76,12987489691780497276944),(77,34156102444244244965482528),(78,932345739991900206),(79,70730204160225929742893102),(80,1126024159509233747),(81,102266795655222),(83,16107331696),(84,1121522765348094066),(86,8634008573885799260206),(87,648580475191230496),(88,75264524642039040473260064),(89,69520872399636293500321838),(90,74962256307206969016918071),(91,12214755382),(92,66498742295524109997809816),(93,80273610948662),(97,113809722318875),(98,1035927976296177703),(99,70730204155715732374290479),(100,9150404799258157121553),(101,66497672402373436857540748),(103,824191721117523994),(106,619040749883766376124615590044),(108,132503030603822),(109,130855776862350),(112,767614102499549753682281553967),(113,3579078218551633723421),(114,127008291545202),(115,85237313468589054642765834),(120,72846562074660554903322656),(121,75264524660126564291657842),(122,6774919089568719059797132448415758),(123,10201727009),(124,2040012),(130,131953945624688),(131,1040432129102463022),(134,69520835506133846121111594),(136,8670793972341076508718),(138,463043377573554475933295181838),(139,72845455409661261185663022),(140,132503030833198),(141,32439284269081),(143,8670793951449684262958),(145,75264524673637911385997427),(152,1441218405171699737),(153,86321998733358),(154,10470162465),(155,119860056178803),(156,16846184635),(157,30789479899153),(160,3579078221850168721440),(164,1121528813870358728),(166,8043708243432174264352),(167,837755852621824046),(170,15704399907),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,8855491055971465551904),(177,436899195593883680),(178,1121528813869211697),(179,517972784979566639),(180,39549279527957141547039506851506995246),(182,14228750536),(185,13892640814),(186,194621209362531),(188,1121528813870399654),(190,62128917127200),(192,517973337956999210),(193,1121496922394984494),(195,15973605511),(196,136901479964807),(198,100616522227758),(199,127005875298350),(202,34760786755517787174002720),(203,15503843470),(204,9150666037732419174432),(205,1414162722278776874),(206,7583760431),(207,1612345298024603689),(208,166029410197518),(210,83568990879768),(211,63476206507172337844174986),(212,12282372265),(213,102816619053134),(214,126455045496879),(217,5030416427628989114033180749660192),(218,114856808354507324237512800),(219,74962256325246109491863718),(220,106393072887290850127388704),(221,85772242976814),(229,127005875093550),(230,114856808354500725153955918),(231,4746380987322474644059965683417120),(232,8855509141299683614927),(233,1585381974309830688),(234,932341891499909166),(235,71032915280008501645238386),(236,481935193209544730),(238,7600896290027943182368),(239,10537230382),(241,8670811987839701573747),(242,9187564045425605992494),(244,1053936882281431087),(245,1053944578930204810),(246,8855364939788736389152),(247,1085496714423746606),(248,297140067983796383705364447264),(250,15975398314228970872879),(251,25841274978329),(252,70729798237263122161287214),(253,113811735601266),(254,4868357723081329178405716147748896),(255,102816619380850),(256,66497856833793073716871316),(258,25234964581),(260,120410415980590),(261,8855364976076176875535),(262,10403012669),(263,113260234956847),(266,15975704552955713945614),(269,8523233532200287060000),(270,130872971837425347853549585),(271,4827565089960100205710253523992602),(272,91819556880430),(273,97317987409966),(274,2332724721747644911244232848785414),(275,9187564045424129581225),(276,1441218405239021600),(277,127007553347719),(278,136904902000664),(279,14698569842),(280,15503843374),(281,126454374121488),(288,747788327911460538984306098190),(292,1441214006856851488),(294,75566497788542397916987506),(295,96723216082074683948253216),(298,1116994969887260727),(300,1085466478256726161),(301,797231703320035375),(302,3991996744684384869592982791661288652735299618),(304,16846119026),(305,131953543487632),(308,9187518980838674210931),(309,517972784979550255),(313,508960090381312032),(314,1085496718316396658),(315,2312442301262406305528384630046738),(317,127005875413038),(318,100617462112370),(319,16644677784),(320,132505379938511),(322,102816619585650),(323,100617327632498),(324,1035928531555631151),(325,14832779468),(326,819754100241612915),(327,14698102898),(329,120408805433478),(330,1693419988130259017),(332,981870487116668955),(333,173179591680032),(334,124528251822921401642516505),(335,96722920826066612273930272),(336,12685074613),(338,15054128486197920129056),(339,1053956124540297330),(340,66524413354016),(342,75264524642109966758838415),(350,4169446096400049102880),(352,1080983771161509920),(360,120408737988662),(362,58488060295680909584238072413102014489),(363,136905304703000),(364,14026547232),(365,3579078210304491126801),(367,9150422830153770418208),(370,136901479964718),(373,98967590625448),(376,8634112174819372351602),(377,26391433527310),(378,1085458779393343534),(381,15503843467),(382,479155791641540742072264695844878703280138),(383,1085496718316495055),(384,8670956116774760267930),(385,132505379938449),(387,8080516178031825715357),(389,8782565638935489725668479102959648),(398,58490900162348604317835842496829382688),(399,116562259992721),(405,589330187723301519778324512814),(406,98967590600871),(408,1085466478256726062),(409,10335953035),(410,32438747373585),(414,1824012830304206920),(416,10335953031),(417,255045873156951779398740230154),(419,9187564043223227007144),(420,74962293209700666021363758),(423,15503843473),(424,193520556802080),(425,8670987648569691291695),(427,12765583798203610259485),(428,136904030511261),(429,16846250098),(430,2176931999320914526222),(431,129208120270962),(433,1085494517682487497),(434,15772278919),(435,1085498365972717703),(436,1117025214242873520),(438,136904701501582),(439,837770145065492526),(441,8781307782705930354734),(442,9150666053678626627698),(443,15705333875),(444,1053967119388041330),(445,1824012831176761416),(447,136905372786895),(448,4169401053256681381920),(449,8855364999164914704442),(451,138005152817266),(453,8634058124470977789978),(455,12282208401),(458,75566497793053148128592076),(459,1558361475721682970),(460,4103490942106231338197887437792529710309457952),(462,14832845004),(464,136354274623640),(467,129208120107147),(468,11476877451),(469,1585320401323032608),(470,120410684416114),(471,75566497788544600430035082),(472,100061665476640),(474,4888650044668255484531183413452846),(475,1130532163961700467),(476,6862891423489994793018),(477,9150666024530091565088),(478,126457931743375),(479,517282369294114183203967239032105620226080),(480,1040451374582743155),(481,53331615809553),(482,74962256181103973447884832),(483,75264635363109004216041653),(484,15772377134),(485,32438747398161),(486,16040910894),(487,594281947880033147333212758048),(488,594281947880438517480640921632),(491,136905641074802),(492,136900003463312),(493,10469769277),(495,69520097640875603253944367),(496,1657386792527921199),(497,9187564043223428407342),(498,96723216208175473514856480),(499,1504246261309063182),(501,1504245711217672206),(502,66499000698579723998519450),(503,127558852665510),(504,481918149437308975),(505,3959832618),(506,114856808354489730037710940),(507,9187564043223831101620),(510,120410080493682),(511,91282754466637057448337422),(513,8634116678420409016435),(514,70730646769448074194190383),(516,53331682918429),(517,3947959048583153713169),(521,1441218405171724313),(522,837755299107913760),(526,26391433527334),(527,16175194158),(530,120960977158258),(531,11585037196439035723823),(533,15973834866),(535,15436898419),(536,127008290783278),(537,1360219032015683619),(538,436899745416740896),(540,102816619479154),(543,101167351881842),(545,589330189346772639095532634158),(546,1360130521329647633),(547,120409141239978),(548,1040433780785995891),(550,71937838586143915658821678),(551,16779190318),(552,1441184319505956881),(554,15771516974),(555,136904701305001),(556,14832730268),(557,6973639401789924311054),(558,15772278898),(559,126456119320690),(560,13892845614),(569,614087780763884715802421518433),(571,1585329197751205905),(572,38219726954197445398378956761013739566),(573,8121122872),(574,432),(575,1261583),(577,1360112928539418638),(578,120409141239947),(582,10268844078),(583,12415533088),(592,25502195772),(594,837770147146121331),(596,8633913948806540812302),(597,428),(598,424),(599,1121528814138687664),(600,41377110008945748492052139452068651040),(602,29319845682389374684241934),(603,136901480063123),(605,486438792501616669),(607,136905372786737),(608,9187564043218864005152),(611,136903895761010),(613,9224493557420899377266),(614,9224489053819594227826),(615,15705358563),(616,15973703794),(624,1058466873409683661),(625,9150666053128870813811),(626,594281949503770031258660683823),(628,196819494412326),(633,871582331249702756118868475936),(634,1121524415823896759),(636,7600896311471574360122),(639,62266542601589535667601440),(640,1099002566443196530),(641,1414189110826254383),(645,70730204160225930078437422),(646,8855513644349823500335),(647,16040714286),(648,71939609680759817162260527),(649,113813011087406),(650,6510215200),(651,129203757473838),(652,1121530463808970936),(655,132506856513737),(657,1121523315976560841),(658,9224425995178607796271),(659,75264524673627467636146349),(660,69520097640875602649964591),(661,9150670557827942424622),(663,71939609680754869359657007),(666,8523413689381266964527),(667,10738524206),(668,71937949235079860379009070),(671,101715094331438),(673,833259400894464046),(675,100617260425262),(676,1085468126852767790),(677,13892796462),(679,828762946549137454),(681,932346290217500718),(682,114363102445614),(683,1116979029653635192),(684,62871780364720491245666350),(685,1044962122311065646),(689,1035930730914537519),(690,69521019991610427974770735),(691,1085468126920122414),(692,8855495627750746710062),(695,1040456322721112178),(696,8523220008756350861359),(697,52174511276858908223245567086349860904),(698,10335903790),(699,75264524655623515695136815),(704,75566497644411816678342703),(706,70729060223369592003510319),(709,1040428280677720110),(710,797231153564221487),(711,1035928531555704879),(713,1035941176275001391),(715,101712409255968),(716,132502762119214),(717,127005875388462),(718,8634062628076712517679),(719,3579078218551633723418),(721,94018781536390),(723,7637677211277644095534),(729,11142482000992471924750),(730,1080943079164600352),(731,120407999996018),(734,15791237118816493502490),(736,589330189235948036922794917934),(738,1121528813870096557),(739,10335871022),(740,100617461899378),(741,594281949061138224590182801450),(742,102814740168732),(743,932325396476641326),(744,9150566931048329642044),(745,71939720181057732524228654),(750,12550643865),(752,2434171436923296868801944423374882),(753,828762947488817266),(755,56826413423925238221193362),(768,950361788238839923),(769,119860660068467),(773,8486484171884657164403),(774,102816619257970),(782,53330005327897),(786,522470889196322848),(796,10200817688),(797,3547451),(798,32438814507037),(800,3186971),(801,8634098644228005576842),(804,3547421),(809,3187043),(813,436899195593818144),(817,12550561934),(818,12416393358),(821,3547439),(823,12550668435),(824,1085495067438088337),(825,32989308600346),(826,100616455323795),(827,1058466323049865370),(828,10268844167),(829,3547447),(833,12415623200),(839,614090803521155593098198638624),(842,3547457),(843,837770147146031219),(845,1103481976277581939),(851,436899195593818141),(852,16175161458),(853,3383631),(855,3514703),(856,1945599024791339022),(859,16845856882),(862,66528171753532),(865,1080944184179867760),(868,119857237205085),(870,702641815480746012),(872,1116972981198831736),(876,1121523862913581171),(877,3449191),(878,120960977551547),(879,136905372786864),(883,487304290122605574901487157182466651111458),(885,1657386792460615728),(887,32989308665882),(888,132506655146185),(889,1053922586415644778),(891,1080977169931051089),(892,15772475506),(896,85221144526906),(898,3449203),(902,132506654826610),(903,119857237205024),(907,1071971074416402571),(908,126457931743386),(911,12483526717),(913,72846414752957380297097388),(914,62126366777376),(917,29319845682389375690997777),(919,4026925088),(922,1032517557195287414219215183898),(924,12987489725866498588689),(925,1414180314733232157),(926,9224430497679931687027),(928,1053962166686457949),(941,1071985368805884019),(945,113809990828177),(956,75564763627946491797192819),(967,126454307012669),(972,32439351377949),(973,842273745229897842),(975,11806425144171730042905),(977,837749804301860922),(979,136354072559648),(980,927821796849270862),(981,131957099700320),(987,1441184320109936669),(989,136901480063090),(991,544997681010171936),(993,10537279623),(1001,102816686727323),(1006,1121523315976560825),(1030,1126036261452791922),(1049,120406120915058),(1052,62126433886240),(1064,111230326025496487155851281),(1072,14698537099),(1091,126457931743366),(1092,1117019159009239136),(1094,72540936247717693487439904),(1095,4462655056206179551408873255616652),(1098,136353670635672),(1100,3383599),(1104,8486322008206566809616),(1106,594277112915047836308685979664),(1107,3383611),(1108,100615113023631),(1110,594245071879327059109264850984),(1112,12987489725869653237792),(1114,8121024568),(1117,1117024664487215311),(1119,594273483849863944170635747360),(1124,11142297321521979711530),(1125,6509821981),(1126,1441214006924009504),(1127,8855419025868775497821),(1128,30789479956497),(1130,1080949679992578107),(1131,116010826260627),(1132,11142315338119512449038),(1136,138001998373010),(1138,1130536013192077488),(1139,109962371203209),(1141,16175194339),(1143,8634112154473641828406),(1147,62128917176352),(1150,10738704531),(1152,3514721),(1154,3579078221850168655904),(1158,3579082731498653696032),(1160,79171280052271),(1161,3383643),(1162,1071953479747092526),(1165,80273610948704),(1166,837755852756664378),(1172,14631010397),(1173,657604169670852686),(1176,129206576603275),(1177,819735405792378934),(1181,3416445),(1183,136351656443961),(1188,8781713157805858963626),(1191,100615112966278),(1192,102814740168794),(1196,120407060521102),(1200,1715924790516776992),(1202,2213825487468333629454),(1203,14698152083),(1204,9150283194377475915866),(1205,10537296017),(1208,128653330300989),(1210,1053968764360220768),(1213,1058466873409249419),(1216,102816686727315),(1218,3481969),(1219,117112015798416),(1223,264946674421302480245042307086),(1225,12987016787981905813536),(1227,126458535723155),(1228,10537353369),(1230,120960977428627),(1231,8486484158686758821927),(1232,127005942538286),(1233,1080952430986657816),(1234,1121528813870227632),(1236,1126002723596443802),(1237,4026990624),(1242,12765628834750780792858),(1248,11142315338119445266446),(1252,120406926213216),(1254,990912328639144083),(1255,120407731691654),(1257,927827294809759776),(1263,9187564047075141615785),(1264,8855364996965891448886),(1270,1085496717980950733),(1271,9224444022773874024587),(1272,13892845703),(1274,11806461172968749006865),(1280,3481963),(1289,1085495067303846033),(1290,1058460275534569670),(1294,127008761307302),(1295,13892821137),(1297,6510313504),(1303,131951059410991),(1305,13892796551),(1306,14094229639),(1310,936862535503896711),(1312,14698045582),(1314,14094557319),(1315,136351858401432),(1316,3579078221300412833809),(1326,1121528813870252208),(1332,8154384215269987958920),(1333,1126020317460406426),(1337,1121528813870252205),(1342,175925618802717),(1345,12214599737),(1347,981886983818403975),(1350,1080966725309087856),(1353,15503868111),(1356,130855844044939),(1357,3579082731498653351962),(1359,13892788369),(1364,1085494518957400233),(1365,1585320400450560032),(1371,16779141327),(1372,13892796555),(1373,486439341250707488),(1374,1261601),(1377,481918149437284378),(1385,14295883911),(1394,436899746691678225),(1399,101167351988371),(1401,16779190507),(1402,3514715),(1403,102814606057617),(1407,6510305312),(1409,481917599077490714),(1410,1441214006319906845),(1412,14698127513),(1413,16779190503),(1416,1657386792527716369),(1417,1842027227269890082),(1419,131955220938833),(1420,136904768413877),(1421,136901480038569),(1424,16779108559),(1426,72846562344924362911973408),(1427,1558330689396105298),(1432,12281389107),(1433,15503868039),(1435,1116971880478548015),(1437,16779190479),(1438,3959881760),(1441,3758489632),(1445,16175161531),(1447,10738606215),(1448,3959816224),(1450,11806753962473153822752),(1451,101167351947411),(1452,96723215838844014482128951),(1460,927825094242844729),(1463,277330306866150144393750110242),(1464,954879131560116373),(1466,16175161563),(1469,193520556793888),(1475,175925820325920),(1477,175925820260384),(1478,1080943079433035808),(1480,102816619479187),(1484,124806650757288),(1485,58830449360938),(1488,413),(1490,127558852821199),(1493,2312442300355490579888528234397719),(1497,1657386792460754961),(1498,32989040082969),(1500,1711434386572542012),(1509,1116994974383554617),(1512,8117553796213210562703),(1515,1116992770998689846),(1521,9261387053816065310918),(1525,819741454247182390),(1527,9224358438982959390863),(1528,136351656902713),(1529,85771571142672),(1530,62126165450784),(1536,175929981050912),(1537,1116994972370288697),(1538,14315123789751940145186),(1542,1441184319908610073),(1543,14905419600110645796898),(1544,1117024661197946937),(1549,1117024662808625184),(1555,15772475579),(1556,1441218405171912736),(1557,981897974974750798),(1562,50031738830877),(1563,101167351849095),(1566,842273196279382070),(1571,409871001766641678),(1573,11585037213481465929757),(1581,10470228001),(1586,8634112156672665083962),(1589,12802864578875546140698),(1590,981897975645864011),(1593,8633913996085943459883),(1595,102260755873824),(1596,8043483057952845250653),(1601,11878752288),(1604,1441214007192444960),(1605,932345186075099190),(1606,88521222914064),(1608,1441218407722090521),(1617,10537279627),(1620,1080916691086860320),(1622,1080966171593138208),(1627,1711431636585504828),(1640,113260167282749),(1649,2914855805465093472273),(1650,1116992772810154000),(1651,96723215973965194959642656),(1652,828762946549137542),(1653,981863890114289680),(1654,995410430440046736),(1655,11806997156850347401248),(1656,34155733486838174024327200),(1657,15089981642829000548386),(1658,450653699208462768013983531055),(1671,1117005969499996217),(1677,9150639005135377129515),(1678,777501306706093033125370069039),(1679,8855491099955487432747),(1681,981884780834897952),(1684,927827291655610446),(1686,1035943376842064055),(1687,9187577558973266985128),(1697,579421832517504857890245132423),(1706,12349530272),(1708,1040432681274458250),(1715,9150512881256066572303),(1716,53332421115933),(1719,1040432681274572938),(1723,842273747645841542),(1731,9150530931394476179600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a069c1510865 0x1efc164855f0646 0x202c11f88cd1072 0xe427387a11012) (w 0x5c5d086f50d16 0x65443740398032 0xac382826f006e 0x18ec01c826f0a06)) (q (w 0x13c00c801708fa 0x288c0be8000802f 0x200416f85eb03e2 0x1a2c12488030f42) (w 0x202c00b82af1742 0xf9a01bc0191012 0x2c4403284110a66 0x13c01b4039888a))) (q (q (w 0x1a2c05a8b86806f 0xdc00c82af1742 0x232c3c9408f809e 0x17842ca8514816b) (w 0x12845a885eb02aa 0xb5c18d8ba10e42 0x23c18d89ab0592 0x6401b811b002e)) (q (w 0x211c0e7884e827b 0xdc00b813d0f5e 0x13c04785eb0032 0xde020844e802f) (w 0xbc2033c0671381 0xac4033408f855e 0x1cbc1f88c0504da 0x19e164847d0cd6)))) (q (q (q (w 0x4f60e082391191 0x55628a81651685 0x8b20b0c4bf1685 0x11f433d866b01c2) (w 0x8dc08b40e1859a 0xc6c03041178802 0x74c2d6406184aa 0x6f40c0855d0c26)) (q (w 0x2d0c11b89df003e 0x2e84362868b066e 0x45c2044165883e 0x13fc3c1872f0112) (w 0x1d9c246814f0e3e 0x20044038165059a 0x18400c82af1012 0x277c00f4117802e))) (q (q (w 0x2d441f98237037a 0xabc20f811704de 0x7e0308019002e 0xcdc5a1832104b9) (w 0xac36d8ba10d16 0xb2416586e6822f 0x201c0bd813d022e 0x1e84401880918ca)) (q (w 0x11f433580170b22 0x45e00c802b0db6 0x59c43380e103e9 0x1842f5801f022e) (w 0x7e027801908fa 0x7c26782af0075 0x464293403b8032 0xec40040e1883e))))) (q (q (q (q (w 0x31dc308847a8077 0xabc4078bcb0452 0x2eaa08bcba10d16 0xacc15b83210476) (w 0x2e8434583371686 0x23a09ec47d0cf6 0x6ca047c019003e 0x214c5ac82c90596)) (q (w 0x1a2c18d8c29170e 0x11b401d814f9742 0x1dbc57f876c82cb 0x7c268811b02ca) (w 0x7e00b841f0076 0x30a467380711a39 0x1a2c157808f0636 0x6423e863b1742))) (q (q (w 0x6920b2c01f0076 0x190401980e708da 0x9b41588c051382 0x8b456183f102a6) (w 0xc6c250847d0cd6 0xb245a8811b0e42 0x23c5d0868b170e 0x7c01d801902ca)) (q (w 0x53c08b401f809e 0xfec1c68b9a8067 0x194c211807902ea 0x339c0338c05049e) (w 0xc6c5a88b870336 0x18415488630f8a 0x15f42738117038e 0xf9423e863b003e)))) (q (q (q (w 0x6400b8ba10d16 0xce0278033055e 0xcc00f8155002d 0x1d1c20b80008077) (w 0x36428a8a230e5e 0xb1c1658123046e 0x1e8440188010076 0x7c01980170afa)) (q (w 0xcc00f80170982 0x58400b4001809e 0x21c01dc033003e 0x320c4d240618066) (w 0x146428f83d702da 0x64030803b058e 0x400f80170066 0xe1c5854001809e))) (q (q (w 0xddc01d82c70a32 0x7c00b80010aee 0x13c00c8033055e 0xa0421e83ec8003) (w 0x5740ab8178802f 0x1fa424b82728033 0x43f187f50fd6 0x14e4131844c803f)) (q (w 0x3a42e7818d013a 0x224095850f028a 0x14c2e840338a96 0x152c019871f150e) (w 0x143c0e88569003e 0xb642aa403b885e 0x23bc28484ed06aa 0x1fd43f587f90fe2)))))) (q (q (q (q (q (w 0xec01586db0002 0x144c1d2809e80c3 0x13b40bb835503f2 0x25d442688890092) (w 0x14c427884b10a6 0x1b6c0448061015a 0xca01dc03b0056 0xec22a403383be)) (q (w 0x186268801e8093 0x1c8401984d10369 0x18405680531742 0xee287803b0092) (w 0x72c024c001016d 0x1fa2030c03b0112 0x18421880678762 0x2240e580010076))) (q (q (w 0x143c0e8403b8076 0x52a030c42f003e 0x154c17382e10222 0x18409580330ad2) (w 0x2ca030c03b0112 0xe62043c50f02d2 0x157c5a88273033e 0xac37a86db0146)) (q (w 0x1fc43f988ef1742 0x1e743f687f50fd6 0x23e03080010fc6 0x143c430820906e5) (w 0x27e3ad809d8112 0x143c030808f00ea 0x6f42b940618076 0x143c0ea832a811f)))) (q (q (q (w 0x20fc5d9874c8147 0x914185872c8167 0x157c24b8abb0c36 0x110c64581bd0636) (w 0x1fac268845d0fd2 0x43f187ed0fea 0xf62073c0610a1e 0x173c09580330b4e)) (q (w 0x1d404481fb025a 0xce01d806101ce 0x63c50e84f507dd 0x18601d80330092) (w 0x1fd43a2841907a1 0x1ec1b640e78002 0x18437c87eb01ce 0xee000803b0066))) (q (q (w 0x18437c80e50101 0xce02780330076 0x117201dc0890395 0x12437c40618092) (w 0x7ac11b83b480f7 0x43f1852b16a2 0x1c5c05482808103 0x5cc17b808704ca)) (q (w 0x1f8c18d87e90536 0x142c0208081037a 0x12426884430112 0xcc03080010c42) (w 0x8c400087eb0a1e 0x36421185588083 0x239c523814b00ba 0x2f423380e9058a))))) (q (q (q (q (w 0x152c23085530b9e 0x143c06d836102da 0x143c025405d8112 0x12c301805c8097) (w 0x1994237405d8a96 0x1742a98361069a 0x224019850f01b6 0x1042a5804b0792)) (q (w 0x12c056809e8097 0xeda025c0410a1e 0x1d4227809d03ca 0x12e02080330096) (w 0x152400681190145 0xa9c1b940338066 0x169c0a5405d8a1e 0x4b42e4812b03be))) (q (q (w 0x2b402e80330112 0x104025808908ba 0xcc01d80408067 0x1c943fa4033809e) (w 0x43f180270077 0x1f0c54340418066 0x2f4294404b8682 0x10402ec12d0512)) (q (w 0x2ac1a140618066 0x21e51782148103 0xd4c430803502b9 0xa1c14440358066) (w 0xcc0298cac8113 0x13c1b2809d8082 0x28e0af8808813f 0x200c40380810f45)))) (q (q (q (w 0xa5c0f988d90392 0x85c2da8b8d0146 0x1e403f8241145e 0x19ac04f806100be) (w 0x1e2a030c03308fa 0x145451788010c7a 0x120451e8401063e 0x2914569869701de)) (q (w 0x10451980330c06 0x994581406180c2 0x206096828901ba 0x28e02f807907fd) (w 0x9fc44a8d430049 0x2b4c03781090286 0x1c0428a3313e2 0x133c030809d000a))) (q (q (w 0x960278041013e 0x3dc48d8ca30f15 0x50c06487448083 0x45f58125028a) (w 0x401a8d2280c3 0x1d9201ac0010fd6 0x4c45618ce70186 0x1f8c03087810632)) (q (w 0x2e8434580010ff2 0x401a87f30066 0x8640e28342806b 0xc5418b80ab042e) (w 0x1d146738933047a 0xd402f807900fe 0x2e8423e868b0cd6 0x43f887ed0fc6))))))) (q (q (q (q (q (q (w 0x11443a240358066 0x2e84345857f06ce 0xcc00087e3006a 0xa44004035804a) (w 0x1e5a030c035101e 0x21142ab806f9ad2 0x10aa00dc0290036 0x942bf803300ba)) (q (w 0x8f410a409d806a 0xcc014875d013f 0x1e402f803508fa 0x27c3a740a9813a) (w 0x27402f80790152 0x276019803508fa 0x17c03c8b3711b1 0x11c44308969025a))) (q (q (w 0x19ac014801b10e6 0x20442640a988fa 0xd404e80610152 0x244425440ab8066) (w 0x1d7411e8216815b 0x1e405640bd9a36 0x18405480ab00be 0x61c019809d006a)) (q (w 0x9602780250afe 0x2fd433583150029 0x5611f847d1072 0x1d1a01ac07b0049) (w 0x14546018419153e 0xcc405880117ea 0x24c4392808c80c3 0x32a401985150802)))) (q (q (q (w 0x18401280330892 0xdd40124061806a 0x13ec300406180c2 0xd8c07e83010cee) (w 0xd4c43083a3129e 0x23601284490066 0x291c176805b0195 0x285406b839d0296)) (q (w 0x2fc140818b024e 0xd3c1e0860111ae 0xdac549845305f6 0x24aa02dc08d004a) (w 0x2360a1812b11fa 0xd402d82750049 0x3f4244403580c2 0x21841308933075a))) (q (q (w 0x1244200822b1a46 0x1240008a230a2a 0x16e00087eb004a 0x16c01280350805) (w 0x9401a84e280c3 0x16941638b24813b 0xf041b485a111ae 0x16241b58ba508c6)) (q (w 0x9402d809d06ee 0x2f204ec061006a 0x19ac2ab876308fe 0x21146b4847d0f2e) (w 0xd40198061013a 0x18602d80250892 0x4b422880790e9d 0x141c338409d9392))))) (q (q (q (q (w 0x2d0c45a874f046e 0x2343b782dd11a2 0x27441b8c350f16 0x71c34a8015109e) (w 0x211c3d7884d08fa 0x4030880110a6 0xd4273803307aa 0x5602d80250892)) (q (w 0xbec0cb8085129d 0x16c00a8061854e 0x560278025006a 0x1d8a008c4510021) (w 0xd4c38f84f3123a 0x43f180750066 0x1d8c3a34025802a 0x202438f8bb3123a))) (q (q (w 0x1cbc48086f5004a 0x1d411f84ab1742 0x43f1880b1002 0x962178033002a) (w 0x10bc0198353003d 0x28bc03c805c803f 0x1d4019802516a2 0x139200fc015003e)) (q (w 0x20201ac0330002 0x11f4335815f0146 0x7c01a80750066 0x1f8a00fc015004a) (w 0x1172012c0010076 0x940194035803e 0x83424b83ce804b 0x1fc430812d0ffe)))) (q (q (q (w 0x1d401988010f46 0xee01a8025002a 0x229c390835107e9 0x16f449482f91202) (w 0x374075820d04ca 0x218403f812d0512 0x1d401a803b111a 0x2240198015004a)) (q (w 0xcc00f802500ea 0xd603d801f802a 0xe9c6ac85970d85 0x5401a803300ea) (w 0x2d5c096403b803e 0x2fd410a82c700be 0xec053847d047e 0x1e8a01ac0350066))) (q (q (w 0x1fc1b6403b911a 0x1d4019801f0076 0x235a01dc015004a 0x18454983770fba) (w 0xd4012803b00b7 0x1fa200fc015003e 0x348a012c0b105fe 0xcc000842f06a6)) (q (w 0x1f8c00a802501e6 0xa6c2b940258002 0x58c32d81a30472 0x1fb405b82d10fd2) (w 0x1fac0128c730636 0x7c01980010fc6 0x16b42c68948804b 0xe6c2b6841b044e)))))) (q (q (q (q (q (w 0xdfc02e807901f2 0x15fc21580750066 0xd6012801f002a 0x3e45e884a70295) (w 0xa4c2b28079024e 0x1d4019846d00ba 0x9431083b7002a 0xee01a801f0afe)) (q (w 0x1e41568a7304b5 0x55c0a4812d002e 0x115c5f18523139e 0xedc430803b02f2) (w 0x188403a803306ee 0x5400f857f004a 0x106c54c4017806a 0x15fc0fd80bb01f2))) (q (q (w 0x7c012801700ea 0x560278001002a 0x4073807103f9 0x232c3c34017802a) (w 0x14542068b17071e 0x34a200fc049002a 0x9cc03b8c2b12b2 0x542068383162e)) (q (w 0x265c1498220804b 0xdbc252818f0c16 0x7c0538033802a 0x265c23c40358092) (w 0x43f580151096 0xb1c03b80ae8077 0x214c01d89a10396 0x43f580330306)))) (q (q (q (w 0x1ac201ac035109e 0x1c7c21a403b842a 0x268a02ec23f1252 0x145446a8b171922) (w 0x4b4095813701de 0x21dc02983df0046 0x5401a8ba10d16 0x7c05384a51016)) (q (w 0x22a404340618092 0x35a43c9407b80be 0x4b414980eb0582 0x18422486c300f6) (w 0x7c23e80a70092 0x1dda030c015006a 0x1f0c33c88d51922 0x127c11c88ac80ff))) (q (q (w 0x23543c984070e5e 0x3bc28a8a230766 0x7dc606813701f2 0x1ddc011812d0d16) (w 0x11b429483df1742 0x54418880b006a 0x18400f80a7094a 0x28bc1ae40818092)) (q (w 0xa4c096805f1152 0x74a042c0a71016 0xfc2de80a51202 0x4b446a88cf01ba) (w 0x8dc51788a9071e 0x82c01d4087814e 0x1e4a01dc831162e 0x21c01d838f0d4e))))) (q (q (q (q (w 0x4dc1aa846d11ce 0x11a436180851082 0x12940bb80810892 0x54053880b006a) (w 0x7e0248061003e 0x1946aa8c8d0f15 0x20e410a82c70632 0xee11f847d17ea)) (q (w 0x2002030ca6b0515 0x1fac00a88270076 0x7c656403b8002 0x7ac2a1401f806a) (w 0x9f429f8a4705da 0x20c08f85470a9e 0xd622f8053000a 0x72c0db807d0b81))) (q (q (w 0x1be40c781071342 0x77201ac035079a 0x9428a4081802a 0x47c1bc8546804b) (w 0x34b444383bd0996 0x47a042c261045e 0x2c9c2ba40878106 0x226443894f085a)) (q (w 0x72c041807d129d 0x306c47b8b6880fb 0x24143f4408d9686 0x1f8c4f082d1047e) (w 0x1a3a04ec0150002 0x34b433282c70702 0x28e029822f1066 0x4ac54381430119)))) (q (q (q (w 0x5423e807b025a 0x14c0518025047e 0x9400f809d0b26 0x124421a408d802a) (w 0x3bc26784e10e3e 0xa3c69684cb00b2 0x542328261045e 0x11f410e81ec8147)) (q (w 0x1741c788a50102 0x27404680a3002a 0x206012823f003e 0x8bc1478b330525) (w 0x20437c8016811b 0x1c943fe4017803e 0x2414059409d802a 0x85436786ff09e6))) (q (q (w 0x1741c788a500ca 0x23437c809d081a 0x54012823f002e 0xd200bc01f0102) (w 0x400b87f5003e 0xd600f8454804b 0x153c48980050111 0x5041d582c70d8a)) (q (w 0x31ac1ab405d892e 0xe3c096879301ba 0xc6c02e8b1700ee 0x29c04288410726) (w 0x43fa880b1062 0x21bc00a8025003e 0x29c03e8017006a 0x9600080170fea)))))))) (q (q (q (q (q (q (q (w 0x1fc517820b0429 0x1fd400a880b0d2a 0x1fd4029847d0002 0x5c43b80250002) (w 0x28bc105898e806b 0x38c3c9838f162e 0x21044378d1f0726 0x43fa808d0df2)) (q (w 0x14e00a88311016 0x9400b801f006a 0x7453484e0806b 0xef402c8237145e) (w 0x8bc0518463110e 0x400b87f5004a 0x5401a801f08ca 0x2c5c5178904803b))) (q (q (w 0x9400b880b002a 0x221c57a839680b3 0x4b406f8a870b7a 0x1641c788a90f26) (w 0xc6c0538841092e 0x202c00a80010fea 0x133c2654059802e 0x984117801d1a5a)) (q (w 0x1fd400f801500b2 0x7601a8001002e 0x7201ac1010665 0x7c00b802500a6) (w 0x1e2c098876e802f 0x21443a7838f091a 0x12b423e89850d2a 0x200400087eb10a6)))) (q (q (q (w 0x22fa00ec015104e 0x31b425d878b071e 0x20dc22a884d0f56 0x200400e8085109e) (w 0x5c3f58015109e 0x213c01d801f0002 0x41c03e401d802e 0x7c00080170fd6)) (q (w 0xa640484025803a 0x71c2e5838f0f16 0x8fc04686f9109a 0x200400e8025109e) (w 0x400f80170fd6 0x265c0194017802a 0x171c4a7401d802a 0x182c01184a4803f))) (q (q (w 0x8e00a8593026e 0x964b58ca3129d 0x4ac577804319d1 0x10201dc2e7024e) (w 0x316c085896b027e 0x4bc5a7803b0c72 0x178c6b783de8083 0x3ac173812b0a9e)) (q (w 0x4d407b88fd1332 0x4013812f0082 0x5e02780168083 0x2ee4021c37b181d) (w 0x2aac5a88c010636 0x2e84480868b0e42 0x8e416a40538956 0x2e6202ccb51170e))))) (q (q (q (q (w 0x63c172837703de 0x1474024855b07c6 0x2fc4078405d802e 0x5c00087eb0ff2) (w 0x5c01b834880fb 0x1fe2d18132806f 0x123406c803700f9 0x5c20f805700ee)) (q (w 0x7600e8048806f 0x23f42ab80291235 0x77c0a189990a6e 0x17441b7847280fb) (w 0x20603e871f002a 0x200442984130edd 0x5434586c51162 0x1b42044cba1010b))) (q (q (w 0x20404240918052 0xdc0248ba1003a 0x1f9c02987f8803b 0x1f8c3ce87ed0fd6) (w 0x24201bc0150002 0x51c33c803512ce 0x9c417e8d2880a7 0x8145118151038a)) (q (w 0x105406e867305f2 0xa43e183410e3e 0x2e8438884ab1202 0x20600a847d0c76) (w 0x20d43bd81f700b1 0x16640788630f8a 0x12ac48080530102 0x20600a8ba10d16)))) (q (q (q (w 0x1ebc42983bf16a1 0x1a2c00b85911002 0x274a048cba10e42 0x244040809d9612) (w 0x7401b80150a62 0x2a61ef812c8147 0x28c0dc80ef041e 0x12ac48080910102)) (q (w 0x7401b80150a62 0x1e4409887748103 0x105406e8ac31012 0xa43e183410e3e) (w 0x14c02c8ba10d16 0x2e8434584ab1202 0x112c19e4053802a 0x18642dc8295181e))) (q (q (w 0x9ac2eb8b510636 0x21340e3853d0722 0x209c429884b12ea 0x1c4440088470f5e) (w 0x12b45008ba10e42 0x16600a802b0e0a 0x2463ab83350f21 0x28e3a583350f0d)) (q (w 0xc643db8b3105ed 0x71c05184450e7e 0x19ac5d0868b0122 0x24600a847d0c76) (w 0x28e00a8d670179 0x541dc8b0909f1 0x24407780a88157 0x28c01480070156)))))) (q (q (q (q (q (w 0x11f4335805900a6 0x8c00e80370102 0x1e6200ec01d006e 0x63c3c087e317e2) (w 0x3642c582f500fe 0x402b8077091a 0xf0c3a24029802e 0x43f587e700a7)) (q (w 0x1cc4a74059802a 0x2060c784490a2e 0x9ec33a80d705d9 0xddc55480331342) (w 0x1640c780810123 0xa600b801d0052 0xc6424c80df043d 0x1f8c3f587e90f02))) (q (q (w 0x162c03f82f5031e 0x402b807701b2 0x32da02cc0170afa 0x2f5c18d849712c2) (w 0x1f9c3a287e9081e 0x5400087e30fd6 0x15046c385b080ef 0x159c29082e31552)) (q (w 0x166c300800f0662 0x145c4d0894f04f6 0x112400b801503de 0x1dc0c78091031e) (w 0x5c00e802900b2 0x253a01bc0370053 0x1660a3803512ce 0x11240398035129d)))) (q (q (q (w 0x121a03bc037003a 0x110413f828b034e 0xa4c3788035129e 0xddc02c8017002a) (w 0x7401b844900ee 0x1f8c1e5874480b3 0x5404e40778002 0x270411e875680ff)) (q (w 0x129402f8177042a 0x444bd866b025a 0x6e424880ef041e 0x1a2c362807f06a2) (w 0x540558ba108fa 0x1cc252401180ee 0x338c4b28d1b02ee 0x1d746b3831b047a))) (q (q (w 0x54008880f106a 0xa402c80770892 0xf2c3a74011803a 0x16400880779002) (w 0xb1c07840118052 0x1ac10a8d6f046e 0x15f40a3812b00be 0x1d7a02cc47d002e)) (q (w 0x100414e876d1ad2 0x5c2be80590a2a 0x112401280291742 0x1660088037003a) (w 0x9402c806f1089 0x7400880370892 0x1e2c18c85d080b3 0x4401280591002))))) (q (q (q (q (w 0x16600e80370892 0x253c07589990109 0x11240148015041e 0x2e8402c801d006e) (w 0x4400a814d0022 0xa402c807700b2 0x1d1c032809e8023 0x4200ec0150ffa)) (q (w 0x50c01d4011809e 0x12447e80328053 0x10a42fd88e4806f 0x4b411180e1070a) (w 0x235c21d8601001e 0xcc44384b701d2 0xb94227805d002a 0x4400b804906de))) (q (q (w 0x223a007c037028a 0x29cc2e2898719da 0x4b458c803d068e 0x3ac28e84690316) (w 0x1c44a78529094a 0xa400a820f002e 0xa600780490022 0xf7c09680ef0045)) (q (w 0x12410780290892 0x42007c015001e 0x2fc0dd402988da 0xdbc00a8033110e) (w 0x174014800f0092 0x2dd401140298022 0x31942df4023802e 0xb1c15f82650dde)))) (q (q (q (w 0x374216871f1356 0x14a4252812d146a 0x124007859307be 0x54014802b0e0a) (w 0x13c01480490046 0x4ac005808a8047 0xce00a814b0ae2 0x1b7c1348257068d)) (q (w 0x12400b851d1632 0x11b401980110046 0x3c00880490892 0x14a007c0230052) (w 0x1fac00a87e700e2 0x35a43f440118002 0x443c082d10002 0x46000800f0fd6))) (q (q (w 0xe8413f86a90729 0x8bc69683bd0cca 0x98400a8011002e 0x1a0c6aa4023801e) (w 0x21403e8143003a 0x8c0388ba108fa 0x12c00d401d8022 0x33a00dc015029a)) (q (w 0x1e2c5aa82990632 0x8c00e801b1002 0x6e0088ba10d16 0x174a00ec04b0049) (w 0x7c041818d010e 0x5c20f81df129e 0x3c1684023801e 0x3c04640258002))))))) (q (q (q (q (q (q (w 0x8a014c0110036 0x44007801b020e 0x234459e87468047 0x50c0758d6f058e) (w 0x7401180891332 0x76008801b0052 0x74008821b0035 0x75c4f7812c8047)) (q (w 0x5c2be835f06b6 0xce007843f1ab2 0xb1c0198a23018d 0x24a438f80151356) (w 0xa4008801b003a 0x125c39540118046 0x1ffc40487470726 0x1d3c205884c8037))) (q (q (w 0x13c008401d904e 0x90c04789148023 0x241402f82370346 0x1d1420784b50282) (w 0x125c18d829b00e2 0x107c22a87f30726 0x1fb43f1800f002e 0x1fac00a87e7004e)) (q (w 0x8e00080250fd2 0x1f9c3f1807119e9 0x943f487eb002a 0x12ba011c0230002) (w 0x2e2c1d582370802 0x99439a868d0d8e 0x5c1ad829b0e76 0x9c18c800f0022)))) (q (q (q (w 0x1fa406f87eb0932 0x8c3c087e3004a 0x24c3a240298002 0x15c19c810f0756) (w 0x31cc34a86490d8a 0x38c3608913037a 0xa43f98393136a 0x943f4849901be)) (q (w 0x1fac01187810632 0x1f9c01387e3002e 0x34b2011c001002a 0x23ac130822f0996) (w 0x5413084d11616 0x8c0078011002e 0x20c0c685d2804b 0x1aa400080bb003e))) (q (q (w 0x5c20f800f0046 0x4083806c8003 0x8c007801503be 0x1aa4038801a803f) (w 0x5c00880250082 0x543fe8801001e 0x12c6518018804f 0x7a014c011002e)) (q (w 0xb6c3a54027804e 0x9400f8041104a 0xce01380150022 0x374132858f0259) (w 0xe4c14d859f084e 0xc6c67187570e9a 0x20fc5248756806f 0xcc01bc037038e))))) (q (q (q (q (w 0x9c020800f0d52 0x7c0118071004a 0x1c400e80170022 0x10400b800f0d52) (w 0x5400f80270022 0xdc40c9802e803b 0x484075894f1ab2 0x261c06680b9023a)) (q (w 0x6a412d820714e6 0xfdc00186df08da 0x5c008800f0f76 0x7c107801d0052) (w 0xe0128023002a 0x362cc85490019 0x8c007845f0001 0x4400787bb001a))) (q (q (w 0x200ec0170046 0x1eec006801d020e 0x8c00b8011001e 0x10b406e8a9a8003) (w 0x12c4548887025a 0x1043fe87ff0036 0xc01280c71252 0x3c22f80150d52)) (q (w 0x5c00880010046 0x20bc14d8c4a801b 0xb0a00dc787104a 0x964052802d035a) (w 0x253c144812d007e 0xdc02588a90606 0x117c236800d0036 0x31c3dd804108ca)))) (q (q (q (w 0xc01280150002 0x3c01180110d52 0xc00084b1002e 0x1aa400a8041004a) (w 0x600b800f0022 0x414000400385de 0x3e13c8000801b 0x2008c3270001)) (q (w 0x76c00040158c0e 0x6e0818000802f 0x200ec0ff0001 0x3ec000401f81da) (w 0x9618780008047 0x2013c30d0001 0xc2400040298622 0xbe3048000805b))) (q (q (w 0x2019c6b70001 0xa0c0004037850a 0xf619480008077 0x201fc9510001) (w 0x149400040418872 0x12e61e80008093 0x2029c70d0001 0x111c0004057939a)) (q (w 0x176001870080b3 0x2032c8e10001 0x179c000406b8cc6 0x1be337800080db) (w 0x203bc9a90001 0x2d2c000407d8a02 0x206613800080ff 0x2041c5630001)))))) (q (q (q (q (q (w 0x2bdc00040859302 0x15602a8000810f 0x2044c5cd0001 0x1774000408d951a) (w 0x2462c08000811f 0x2049c5850001 0xc1c000409d9722 0x28e36e8000813f)) (q (w 0x2052c7d30001 0x78c00040a98b3a 0x2b64ce80008157 0x2057c1ab0001) (w 0x1de400040b183fe 0x2de3cd80008167 0x205cc60d0001 0xc400040bd890a))) (q (q (w 0x2fe6bb80008063 0x2061c1390001 0x45400040098012 0x31e00182768003) (w 0x213a001c0030279 0x8bc40640b5816a 0x278403140c9805e 0xfc0ec87a880c7)) (q (w 0x8c00e80dd0112 0x4401e82ea807f 0x6f40124089813e 0x4419640cb8626) (w 0x23dc49f4011807a 0x267c18e80c4807b 0x15e0308056819b 0x1442030c05f05e5)))) (q (q (q (w 0x162450e8ba5035e 0x62c00b832c819f 0xafc162802900ee 0x2c4c19b4017802a) (w 0xa9411c823b05aa 0x1af4250804280ef 0x2aac5b785f1065e 0x1c8438884ab1202)) (q (w 0x11f434a8c011742 0x33cc5a140438bae 0x240415280430e5e 0xf8442d40d98956) (w 0xb206dc4d909b6 0x56405940df8576 0xc4c41c80a681c3 0x30638c80c1004e))) (q (q (w 0x2ac060834101c1 0xc4045812c8183 0x1860de806081c7 0x2a0a012c025025a) (w 0x17c668835501ea 0x4b46448bf508c6 0x38405380a90092 0x1a5425586af0062)) (q (w 0x2c1436640e588fa 0x264c63640e78d86 0x17c668897107d6 0x39c053812d1912) (w 0x187c494852f06aa 0xddc01880e5005e 0x1a5425589010d5e 0xd04038833308fa))))) (q (q (q (q (w 0x5bc0f440e58102 0x39e04880b3051a 0x3a600583a90165 0x2d0c04c87391505) (w 0x2c5c51784ab1202 0xc407180e9005e 0x6f417940e981ca 0x4b403080b281d7)) (q (w 0x3a4003837100ca 0x18601880e5145e 0x18401880150181 0xc4286862080cb) (w 0x862032c06100ca 0x334402f8993018a 0x29c11f8839025a 0x11f433584ab1202))) (q (q (w 0xbc03889290c16 0xd04018806100ca 0x1a6c0b58d2e80cb 0x38c00580c180da) (w 0x6f418982c7005a 0x1840868b8d0b6a 0x38e0188065145e 0xc4c16380c10059)) (q (w 0x4345c685b5037a 0x19451780e3000e 0xf6a030c03100c2 0x240441c8cd11326) (w 0x7c49484ab016a 0x18405ac01b00cb 0x8fc05340618062 0x4b402f821500f6)))) (q (q (q (w 0xc4030807b88fa 0x1cf2030c031016a 0x1e450a8a2f01d6 0x3e4061837700be) (w 0xc429a836b06da 0x2d60308a3300c2 0xb343bb8b050ebd 0x33420e40c199de)) (q (w 0x39655c80e081c7 0x287c54f80c1053d 0x5640ad802c81d3 0x1b434d83c681d7) (w 0x6f4071406d805a 0x16d418982c700da 0x11a40748a2f171a 0x240434a80e5005e))) (q (q (w 0x18401884ab08fa 0x11dc450406d816a 0x240433585b3018a 0x17c03c84ab08fa) (w 0x18401880a7025a 0x184519806d016a 0x17463c8a2280db 0x6c011801f003a)) (q (w 0x6c301806080bb 0x16a036c06d00ba 0x253c05f8083002e 0x18403a80311572) (w 0x8c4a7401780da 0x1b403a8017003a 0x2fd200bc04f00c2 0x2d0a01ec3c5007a))))))))) (q (q (q (q (q (q (w 0x213c60888770086 0x1a41e284e7007a 0x5c23e866b01a6 0x22c03540438062) (w 0x290202dc00b010e 0xbc43080e117de 0x86445d80cc80c3 0x9402f80790186)) (q (w 0x3ac053823f025a 0x240433583131572 0x184255847d0776 0x28cc02180170062) (w 0x4c11240258086 0x213c3618841119e 0x1bd401e83c501b6 0x11f433580d31742))) (q (q (w 0x12c3df808c8087 0x8c021860300aa 0x37400e801b003e 0x5e00b8031004a) (w 0x9600b807b0061 0xc411f848f0149 0x892021c025002e 0x1ef44278841119e)) (q (w 0x374021883110b6 0x253c009801f0036 0x5c012801d0046 0x6c011894f0c06) (w 0x13c00b8025003a 0x2cc1d480e08027 0x643054017805e 0x182c2bb80308033)))) (q (q (q (w 0x4c00c80ab06ee 0x288c2024019802e 0x187c49485af0a0e 0x1c64220807f0092) (w 0x254038809714ba 0x2c037812d0116 0x6600980310032 0x240445880710e1d)) (q (w 0x5e00b80258956 0x8a43a7807107b5 0x5c42987eb13ea 0x6423e86950062) (w 0x10e0398024802f 0x10c025c0a90049 0x10c53e878a8087 0x10e5f8847d0d2a))) (q (q (w 0x9405689ed08b1 0x1c4021842f0096 0x9602d800b0116 0x1c401283db1355) (w 0x2fc4005812d0116 0xc400c801700b6 0x2bcc00940178026 0x8409b4015802a)) (q (w 0x39c0178019800e 0x1c0028031002a 0x1af44294007802e 0x44c0a5846d13a6) (w 0x2f405183130922 0x2ec0938035008e 0x5e05482af025a 0xd640448201013d))))) (q (q (q (q (w 0x1c8a004c1890012 0xbb452383890352 0x2413f889508de 0x30dc06b814b16e2) (w 0x4b40938437001e 0x141a083af0122 0x4c018802f002e 0x1b62002c015000e)) (q (w 0x52c58c801101be 0x11b40bc851d008a 0x182c05d88a908ae 0x26093812d055e) (w 0x2c6c28e8a13068d 0x20c25b80f90116 0xc4004800b0076 0x1d2a004c12d0026))) (q (q (w 0x8f43a8875d01b2 0x11f433582150342 0x20dc6368c46801f 0x139c0078827109a) (w 0x4dc30588a906aa 0xa84016400f80be 0x291c55481e9065a 0x16c041809d010a)) (q (w 0x24007800b0076 0xddc2c88031025a 0x4c0038015000a 0x4b2002c0050032) (w 0x12402b400780f2 0xc4017886101ce 0x2e6758a228013 0x19ac10c8aff133d)))) (q (q (q (w 0x8f4005400f88fa 0x314241400b801e 0x11f4335800b0e9e 0x4b402f83770a6a) (w 0x1401880070012 0x1e0028a33002a 0xc4096805f0001 0xafc16382c502ee)) (q (w 0x140038ab9017e 0xe2a000c0051466 0x6c00f89291446 0x16000801501ba) (w 0x15fc0c3805d0001 0x60278013000a 0x164688bf31355 0x8c00e803f0de5))) (q (q (w 0x437c8068800f 0x1fac03b87648013 0xc8c001400b8fda 0x6c1474003976a) (w 0xa402f845a801f 0xcc018812d004e 0x13c38c80510002 0x204018800d047e)) (q (w 0x13c01880650002 0x22008c001001e 0x260088031009e 0x46000801b098d) (w 0x240403880390131 0x1b2444c86ab130a 0x1a2c34886930e82 0x103402788cd19e2)))))) (q (q (q (q (q (w 0x13c16680628027 0x1dd404d876c802b 0xc40088013002a 0x46000800d009e) (w 0x1244494801b0849 0x1d3c03883db057a 0x226435589850072 0x21343cf868b0d22)) (q (w 0xc4008876f0fd6 0x24000800d009e 0x1c469481cc8023 0x24ec4c286eb0dee) (w 0x20bc3cf868d0d22 0x44413876b0fce 0x3411f804f0012 0x4a2004c0310002))) (q (q (w 0x11c06a80590226 0x10941268a6b009a 0xcc00d822f07fa 0x2fc40ce80308023) (w 0x26000800d0012 0x31a009c2330f1d 0xacc068815309d2 0x8e4009817b056e)) (q (w 0x187409d81f7176a 0x13c0008031059a 0xac36d847d0cf6 0x4c5bd876c8027) (w 0x560278ba10d8a 0xc9448680a10c49 0x1cac3a280710f02 0x1fcc3f48393092e)))) (q (q (q (w 0x18844758031002a 0x1194008804f0066 0x4600086a900a6 0x1fac06282cd0005) (w 0xc43d788470ede 0x4c3f340038002 0x13c00180110ed6 0x46004800100a6)) (q (w 0x6c02c85b70499 0x402940138066 0x4c00a40178012 0x402789ab0626) (w 0x1e7400587e68027 0x1b143458b430026 0x1fc018804f1742 0x2402780170006))) (q (q (w 0x3a001c01117e2 0xf6c39a40098002 0x1a34678878b106e 0x7c163833b1252) (w 0x2c415f823f01ba 0xdc0198031001a 0x240018001015e 0x316c00f8abc8013)) (q (w 0x17e426640098012 0xafc011864300fa 0xc405c80910082 0x1fc00080370066) (w 0x1174001c0030012 0xcc59d40098002 0xc0198b208017 0x28cc049400f8002))))) (q (q (q (q (w 0x4018801b10c2 0x2600180090023 0x28bc5c680cb0839 0x30400f8763019a) (w 0xcc59d83d5015e 0x2e84362868b0002 0x3c01880030012 0x41ea80af00ce)) (q (w 0xe02780030012 0x4006400988da 0xc43df87a6801f 0x3e004800f00ce) (w 0x119c01e856f019d 0xc0008031001a 0x1c093400d8012 0x32003c1470cf2))) (q (q (w 0x36027800100a6 0xc40348a9f0005 0x4e0048199001a 0x560008033156e) (w 0x5400780110025 0x1fc003400f809e 0xc54f8003001e 0x466728004800f)) (q (w 0x343a009c07f001d 0x24a4008893f15ca 0xc04780c9000a 0x4c00484cf0062) (w 0x2c000800d000e 0x160278001001e 0x8c4a780b70cc9 0xdc05882bf003a)))) (w 0x18001000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h62 h75 h79 h95 h96 h97 h107 h108 h111 h112 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4056 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1108 82),Z2011,(R u127 Z3162 127)⟩,⟨Z342,Z1268,Z2320,Z3593⟩,⟨(R u79 Z659 79),Z1482,(R Z2644 u123 123),Z3833⟩,⟨Z941,(R u98 Z1828 98),(R u127 Z2841 127),Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4097,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1159,Z2044,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z400,(R u82 Z1319 82),(R u62 Z2343 62),Z3639⟩,⟨(R u79 Z752 79),(R u62 (R u32 Z1513 32) 62),Z2680,Z3873⟩,⟨(R u18 Z974 18),Z1888,Z2898,Z3985⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4129,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1192,(R u107 Z2103 107),Z3441⟩,⟨(R u65 Z452 65),(R (R Z1391 u75 75) u123 123),(R (R Z2461 u44 44) u64 64),Z3741⟩,⟨(R u32 Z797 32),(R u34 (R u1 Z1668 1) 34),Z2733,Z3899⟩,⟨Z1027,(R u98 Z1932 98),Z2943,Z4011⟩⟩,⟨⟨⟨Z304,Z4148,Z304,Z304⟩,(R Z1233 u96 96),(R u108 (R u107 Z2198 107) 108),Z3536⟩,⟨Z637,Z1424,(R u98 (R u82 Z2583 82) 98),Z3792⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1777 107),Z2757,Z3921⟩,⟨Z1065,Z1976,Z2989,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),Z2017,(R u127 Z3166 127)⟩,⟨(R u79 Z346 79),Z1280,(R Z2325 u111 111),Z3613⟩,⟨Z669,(R Z1494 u95 95),Z2652,Z3841⟩,⟨Z951,(R u108 (R u98 Z1839 98) 108),(R u127 Z2849 127),Z3951⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,Z1171,(R Z2059 u112 112),Z3323⟩,⟨Z405,(R u82 Z1331 82),(R (R Z2376 u112 112) u126 126),Z3668⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1534,Z2691,Z3877⟩,⟨(R u82 Z997 82),Z1898,(R Z2907 u128 128),Z3994⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4134 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1200 32),Z2117,Z3458⟩,⟨Z486,(R u32 Z1395 32),Z2512,Z3760⟩,⟨Z814,(R u98 Z1735 98),Z2739,Z3904⟩,⟨Z1039,(R u98 Z1942 98),Z2958,Z4017⟩⟩,⟨⟨⟨Z319,Z4154,Z319,Z319⟩,Z1239,(R u108 (R u107 Z2257 107) 108),Z3542⟩,⟨(R u79 Z645 79),(R Z1441 u96 96),Z2597,Z3801⟩,⟨(R u82 Z906 82),(R u107 Z1781 107),(R u62 Z2768 62),Z3926⟩,⟨Z1072,(R Z1983 u55 55),(R Z3017 u126 126),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4079,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1130,Z2021,(R u62 Z3196 62)⟩,⟨Z362,Z1288,Z2329,Z3617⟩,⟨Z707,(R Z1499 u95 95),Z2656,Z3858⟩,⟨Z962,Z1855,Z2859,Z3956⟩⟩,⟨⟨⟨Z194,Z4110,Z194,Z194⟩,(R Z1179 u95 95),Z2083,Z3328⟩,⟨(R u1 Z420 1),Z1343,(R u63 Z2385 63),Z3688⟩,⟨(R u32 Z789 32),(R u32 Z1620 32),Z2700,Z3881⟩,⟨(R u82 Z1007 82),(R Z1903 u97 97),(R Z2911 u128 128),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z4138 u112 112),Z247,Z247⟩,Z1214,(R u34 Z2137 34),Z3493⟩,⟨Z515,Z1402,(R Z2538 u97 97),Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2747,Z3910⟩,⟨Z1048,(R u98 Z1950 98),(R Z2962 u123 123),Z4024⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4159,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1254,Z2276,Z3560⟩,⟨Z650,Z1452,(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨(R u82 Z912 82),(R u107 Z1792 107),Z2789,Z3933⟩,⟨(R u18 Z1077 18),Z1997,(R (R Z3093 u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1154 u31 31) u55 55),Z2031,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z389,(R u18 Z1303 18),Z2333,Z3632⟩,⟨Z719,(R u32 Z1503 32),Z2671,Z3863⟩,⟨Z967,Z1880,(R (R Z2880 u55 55) u64 64),Z3981⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4125,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1184 32),(R u107 Z2093 107),Z3337⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),(R (R Z2456 u44 44) u64 64),Z3733⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z4007⟩⟩,⟨⟨⟨Z289,Z4144,Z289,Z289⟩,Z1227,(R u108 (R u98 Z2154 98) 108),Z3505⟩,⟨(R u108 Z611 108),(R u32 Z1411 32),(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨(R u82 (R u65 Z862 65) 82),Z1753,Z2751,Z3914⟩,⟨Z1057,Z1960,(R u62 Z2971 62),Z4028⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4165,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1262,(R Z2299 u61 61),Z3577⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),Z2633,Z3829⟩,⟨Z924,(R u34 Z1802 34),(R Z2805 u126 126),Z3937⟩,⟨(R u18 Z1089 18),(R Z2006 u111 111),(R u108 Z3113 108),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4057,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),Z2013,(R u127 Z3163 127)⟩,⟨(R u79 Z343 79),Z1273,Z2321,Z3594⟩,⟨(R u79 Z660 79),Z1490,(R Z2645 u123 123),Z3835⟩,⟨Z948,(R u98 Z1829 98),(R u127 Z2843 127),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1161,Z2047,Z3317⟩,⟨Z401,(R u82 Z1323 82),(R u62 Z2345 62),Z3641⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u62 (R u32 Z1515 32) 62),Z2681,Z3874⟩,⟨(R u18 Z981 18),Z1892,Z2901,Z3986⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1196 32),(R u107 Z2106 107),Z3445⟩,⟨(R Z455 u75 75),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2488,Z3756⟩,⟨(R u79 Z804 79),(R u34 (R u1 Z1669 1) 34),Z2735,Z3900⟩,⟨Z1032,(R u98 Z1936 98),Z2945,Z4012⟩⟩,⟨⟨⟨Z307,Z4149,Z307,Z307⟩,(R Z1234 u96 96),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3538⟩,⟨Z638,Z1428,(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨(R u82 Z901 82),Z1778,(R u62 Z2761 62),Z3922⟩,⟨Z1069,(R Z1979 u55 55),Z2994,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),Z2018,(R Z3175 u126 126)⟩,⟨Z349,Z1282,(R Z2326 u111 111),Z3614⟩,⟨Z671,(R Z1495 u95 95),Z2653,Z3848⟩,⟨Z952,(R u108 (R u98 Z1840 98) 108),(R u127 Z2850 127),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4107,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1174,(R Z2063 u112 112),Z3324⟩,⟨Z406,(R u82 Z1332 82),(R (R Z2378 u112 112) u126 126),Z3680⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R (R Z1548 u96 96) u126 126),Z2696,Z3878⟩,⟨(R u82 Z998 82),(R Z1899 u97 97),Z2908,Z3997⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4135 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1202 32),(R u34 Z2122 34),Z3488⟩,⟨Z491,(R u32 Z1399 32),Z2513,Z3762⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1736 98),Z2742,Z3906⟩,⟨Z1043,(R u98 Z1943 98),(R Z2959 u123 123),Z4018⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4155,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1242,(R u108 (R u107 Z2258 107) 108),Z3543⟩,⟨(R u79 Z646 79),(R Z1442 u96 96),Z2598,Z3803⟩,⟨(R u82 Z907 82),(R u107 Z1789 107),Z2776,Z3928⟩,⟨Z1074,(R Z1984 u55 55),Z3071,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4083,Z88,Z88⟩,Z1132,Z2025,(R u62 Z3197 62)⟩,⟨Z369,(R u18 Z1290 18),Z2330,Z3618⟩,⟨Z713,Z1500,Z2664,Z3859⟩,⟨Z963,Z1866,Z2871,Z3957⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1180 u95 95),(R Z2086 u43 43),Z3331⟩,⟨(R u1 Z423 1),(R (R Z1363 u31 31) u59 59),(R u63 Z2390 63),Z3697⟩,⟨Z790,(R u32 Z1623 32),Z2710,Z3882⟩,⟨(R u82 Z1009 82),Z1905,Z2912,Z4002⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4139 u112 112),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1215,(R u108 (R u98 Z2145 98) 108),Z3495⟩,⟨Z520,Z1404,(R Z2539 u97 97),Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2748,Z3911⟩,⟨Z1051,Z1955,(R Z2964 u123 123),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z332,Z4160,Z332,Z332⟩,Z1256,Z2280,Z3561⟩,⟨Z651,Z1455,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u82 Z914 82),(R Z1795 u97 97),Z2795,Z3934⟩,⟨(R u18 Z1081 18),Z2000,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4091,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1155 u31 31) u55 55),Z2040,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z395,(R u18 Z1306 18),(R u62 Z2339 62),Z3633⟩,⟨Z721,(R u62 (R u32 Z1504 32) 62),Z2673,Z3864⟩,⟨Z969,Z1881,(R (R Z2881 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4126,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1187 32),(R u107 Z2094 107),Z3339⟩,⟨(R u65 Z441 65),Z1369,(R (R Z2458 u44 44) u64 64),Z3735⟩,⟨(R u32 Z794 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z1021,(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z4008⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4145,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1229 u96 96),(R u108 (R u98 Z2157 98) 108),Z3517⟩,⟨(R Z612 u75 75),(R u32 Z1412 32),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,Z2752,Z3915⟩,⟨Z1058,Z1969,(R u62 Z2972 62),Z4029⟩⟩,⟨⟨Z336,Z1264,(R Z2300 u61 61),Z3579⟩,⟨(R u79 Z656 79),(R (R Z1471 u31 31) u61 61),Z2636,Z3830⟩,⟨Z935,(R u34 Z1811 34),(R u127 Z2834 127),Z3938⟩,⟨(R u18 Z1095 18),(R Z2008 u111 111),(R u108 Z3117 108),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4058,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),Z2014,(R u127 Z3164 127)⟩,⟨(R u79 Z344 79),Z1274,(R Z2323 u111 111),Z3595⟩,⟨Z663,Z1491,(R Z2646 u123 123),Z3837⟩,⟨Z949,(R u108 (R u98 Z1836 98) 108),(R u127 Z2846 127),Z3947⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4104,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1167,Z2053,Z3318⟩,⟨Z402,(R u82 Z1325 82),Z2362,Z3642⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u62 (R u32 Z1516 32) 62),Z2682,Z3875⟩,⟨(R u18 Z983 18),Z1893,Z2904,Z3991⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4131,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1197 32),Z2109,Z3447⟩,⟨Z460,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2499,Z3758⟩,⟨(R u79 Z805 79),(R u34 Z1719 34),Z2736,Z3901⟩,⟨Z1037,(R u98 Z1937 98),Z2948,Z4013⟩⟩,⟨⟨⟨Z310,Z4150,Z310,Z310⟩,Z1235,(R u108 (R u107 Z2252 107) 108),Z3539⟩,⟨(R Z639 u15 15),Z1429,(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨(R u82 Z902 82),Z1779,(R u62 Z2762 62),Z3923⟩,⟨Z1070,(R Z1981 u55 55),Z2995,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1126,Z2019,(R u62 Z3194 62)⟩,⟨Z353,Z1285,Z2327,Z3615⟩,⟨Z694,(R Z1496 u95 95),Z2654,Z3849⟩,⟨Z960,Z1852,(R u127 Z2852 127),Z3954⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4108,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1176 u95 95),Z2064,Z3325⟩,⟨(R u1 Z414 1),Z1337,(R (R Z2379 u112 112) u126 126),Z3684⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R (R Z1552 u96 96) u126 126),Z2697,Z3879⟩,⟨(R u82 Z999 82),(R Z1900 u97 97),(R Z2909 u128 128),Z3998⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4136 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1211,(R u34 Z2125 34),Z3489⟩,⟨(R Z509 u66 66),(R u32 Z1400 32),Z2525,Z3763⟩,⟨Z830,(R u98 Z1739 98),Z2745,Z3908⟩,⟨Z1044,(R u98 Z1948 98),(R Z2960 u123 123),Z4020⟩⟩,⟨⟨⟨Z329,Z4156,Z329,Z329⟩,Z1247,(R u108 (R u107 Z2259 107) 108),Z3553⟩,⟨(R u79 Z647 79),(R Z1446 u96 96),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u82 Z909 82),(R u107 Z1790 107),Z2782,Z3930⟩,⟨Z1075,Z1985,Z3086,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4085 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1151 u31 31) u55 55),Z2028,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z387,(R u18 Z1293 18),Z2331,Z3619⟩,⟨Z716,(R u32 Z1501 32),Z2665,Z3860⟩,⟨Z964,Z1867,Z2875,Z3958⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4112,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1181 u95 95),(R Z2088 u43 43),Z3333⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u59 59),(R u63 Z2396 63),Z3703⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2719,Z3883⟩,⟨(R u82 Z1010 82),(R u34 Z1906 34),Z2921,Z4003⟩⟩,⟨⟨⟨Z275,Z4142,Z275,Z275⟩,Z1218,(R u98 Z2148 98),Z3496⟩,⟨Z568,(R u32 Z1406 32),Z2541,Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2749,Z3912⟩,⟨Z1052,Z1958,Z2965,Z4026⟩⟩,⟨⟨⟨Z333,Z4162,Z333,Z333⟩,Z1259,Z2281,Z3574⟩,⟨Z652,Z1464,Z2624,Z3826⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,(R Z2801 u126 126),Z3935⟩,⟨(R u18 Z1083 18),Z2003,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1156,Z2041,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z398,(R u18 Z1308 18),(R u62 Z2341 62),Z3635⟩,⟨Z722,(R u62 Z1507 62),Z2678,Z3866⟩,⟨(R u18 Z971 18),Z1886,(R (R Z2883 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4127,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1190 32),Z2097,Z3341⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),(R Z2459 u64 64),Z3738⟩,⟨Z795,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨Z1023,(R u34 Z1918 34),(R (R Z2935 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4146,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1230 u96 96),(R u98 Z2160 98),Z3521⟩,⟨Z618,(R u32 Z1413 32),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1768 u43 43),Z2753,Z3916⟩,⟨Z1063,Z1971,(R u62 Z2977 62),Z4030⟩⟩,⟨⟨(R u79 Z340 79),Z1265,(R Z2302 u61 61),Z3589⟩,⟨(R u79 Z657 79),(R (R Z1473 u31 31) u61 61),(R Z2641 u123 123),Z3831⟩,⟨Z936,(R u98 Z1826 98),(R u127 Z2837 127),Z3942⟩,⟨(R u82 Z1103 82),(R Z2009 u111 111),(R (R Z3119 u123 123) u128 128),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),Z2016,(R u127 Z3165 127)⟩,⟨Z345,Z1277,(R Z2324 u111 111),Z3596⟩,⟨Z664,Z1493,Z2647,Z3839⟩,⟨Z950,(R u98 Z1837 98),(R u127 Z2847 127),Z3949⟩⟩,⟨⟨⟨Z172,(R Z4105 u112 112),Z172,Z172⟩,Z1168,Z2056,Z3321⟩,⟨Z403,(R u82 Z1329 82),Z2364,Z3665⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),Z1532,Z2690,Z3876⟩,⟨(R u18 Z985 18),Z1894,(R Z2906 u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4133 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1199 32),(R Z2115 u97 97),Z3456⟩,⟨Z471,Z1394,Z2511,Z3759⟩,⟨(R u79 Z808 79),(R u34 (R Z1729 u2 2) 34),Z2738,Z3902⟩,⟨Z1038,(R u98 Z1938 98),Z2955,Z4014⟩⟩,⟨⟨⟨Z316,Z4153,Z316,Z316⟩,Z1236,(R u108 (R u107 Z2253 107) 108),Z3540⟩,⟨(R Z640 u15 15),Z1430,Z2594,Z3800⟩,⟨(R u82 Z903 82),(R u107 Z1780 107),(R u62 Z2767 62),Z3924⟩,⟨Z1071,(R Z1982 u55 55),(R Z3016 u126 126),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2020,(R u62 Z3195 62)⟩,⟨Z356,Z1286,(R Z2328 u111 111),Z3616⟩,⟨Z695,(R Z1497 u95 95),Z2655,Z3854⟩,⟨Z961,Z1854,Z2855,Z3955⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4109,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1177 u95 95),Z2070,Z3327⟩,⟨(R u1 Z417 1),Z1341,(R (R Z2381 u112 112) u126 126),Z3686⟩,⟨Z777,(R u32 Z1617 32),Z2699,Z3880⟩,⟨(R u82 Z1000 82),(R Z1901 u97 97),(R Z2910 u128 128),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z244,(R Z4137 u112 112),Z244,Z244⟩,Z1212,(R u34 Z2134 34),Z3491⟩,⟨(R Z511 u66 66),(R u32 Z1401 32),(R Z2537 u97 97),Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2746,(R Z3909 u112 112)⟩,⟨Z1046,(R u98 Z1949 98),(R Z2961 u123 123),Z4022⟩⟩,⟨⟨⟨Z330,Z4158,Z330,Z330⟩,Z1248,(R (R u108 Z2275 108) u112 112),Z3559⟩,⟨(R u79 Z648 79),Z1447,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨(R u82 Z910 82),Z1791,Z2783,(R Z3931 u112 112)⟩,⟨Z1076,Z1991,(R (R (R Z3092 u44 44) u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1153 u31 31) u55 55),Z2029,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z388,(R u18 Z1299 18),(R u62 Z2332 62),Z3620⟩,⟨Z718,(R u32 Z1502 32),Z2670,Z3861⟩,⟨Z966,Z1877,Z2878,Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4124 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,(R u107 Z2091 107),Z3335⟩,⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2450,Z3706⟩,⟨Z792,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),Z2922,Z4006⟩⟩,⟨⟨⟨Z288,Z4143,Z288,Z288⟩,Z1224,(R u98 Z2151 98),Z3498⟩,⟨(R u108 Z610 108),(R u32 Z1407 32),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,Z2750,Z3913⟩,⟨Z1053,Z1959,(R u62 Z2966 62),Z4027⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4163,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1260,(R Z2297 u61 61),Z3575⟩,⟨Z653,(R (R Z1469 u31 31) u61 61),Z2630,Z3827⟩,⟨Z917,(R u34 Z1800 34),(R Z2804 u126 126),Z3936⟩,⟨(R u18 Z1087 18),(R Z2005 u111 111),(R u108 Z3111 108),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,Z2043,(R u127 Z3254 127)⟩,⟨Z399,(R u82 Z1316 82),Z2342,Z3637⟩,⟨Z723,(R u62 Z1510 62),Z2679,Z3868⟩,⟨(R u18 Z972 18),Z1887,(R (R Z2884 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1191 32),(R u107 Z2102 107),Z3375⟩,⟨(R u65 Z450 65),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2460 u44 44) u64 64),Z3739⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1666 1) 34),Z2732,Z3896⟩,⟨Z1025,(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),Z4010⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,(R Z1232 u96 96),(R u98 Z2161 98),Z3524⟩,⟨Z628,Z1423,(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨(R u18 Z891 18),(R Z1770 u43 43),(R u62 Z2755 62),Z3918⟩,⟨Z1064,Z1973,(R u62 Z2978 62),Z4031⟩⟩,⟨⟨(R u79 Z341 79),Z1267,Z2310,Z3591⟩,⟨(R u79 Z658 79),Z1478,(R Z2642 u123 123),Z3832⟩,⟨Z940,(R u108 (R u98 Z1827 98) 108),(R u127 Z2840 127),Z3943⟩,⟨(R u82 Z1107 82),(R Z2010 u111 111),(R u127 Z3161 127),Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
