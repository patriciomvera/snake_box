import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2576532 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105565599039546) (lf 90119) (lf 90119)) (lf 4094042157) (lf 63227757748243) (lf 3211543)) (node (node (lf 9664848006) (lf 15033253984) (lf 9664848006) (lf 9664848006)) (lf 16443154611) (lf 123709622509721) (lf 3293509)) (node (lf 101715631349911) (lf 1414162721943142426) (lf 2007269) (lf 3449251)) (node (lf 1400995) (lf 118210990497927) (lf 139104933028083) (lf 10469810204))) (node (node (node (lf 2617434119) (lf 119859653066816) (lf 2617434119) (lf 2617434119)) (lf 35737416622125) (lf 5973385299) (lf 3309861)) (node (node (lf 5570256915) (lf 16643981414) (lf 5570256915) (lf 5570256915)) (lf 101167352135830) (lf 190221619118106) (lf 3424599)) (node (lf 3959644179) (lf 35738221977629) (lf 1117020815994978472) (lf 85771570872336)) (node (lf 1368103) (lf 15638143177) (lf 13872496542763149099064) (lf 1597603))) (node (node (node (lf 92919001391241) (lf 1597541) (lf 92919001391241) (lf 92919001391241)) (lf 1466419) (lf 1540279456911474710) (lf 3244337)) (node (lf 117108525703317) (lf 35737953443865) (lf 15101173917) (lf 3408231)) (node (lf 1279038238836817932) (lf 106115221553312) (lf 15906480301) (lf 136349106503696)) (node (lf 3825606697) (lf 5436448843) (lf 1711438235534524476) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 14362132566) (lf 11476787339) (lf 11476787339)) (lf 133603213631667) (lf 53332287348809) (lf 3506491)) (node (lf 47832446984199) (lf 136901614280857) (lf 15101272273) (lf 3309933)) (node (lf 123705863938201) (lf 11953940565911115726914) (lf 134156727894226) (lf 10201382936)) (node (lf 58827026571307) (lf 6510223377) (lf 3227907) (lf 16643981358)))) (node (node (node (node (lf 9518817198302440800262) (lf 119859250413626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 120410953392339) (lf 3391773)) (node (node (lf 97316511015053) (lf 835685) (lf 97316511015053) (lf 97316511015053)) (lf 31339772796967) (lf 136904298930389) (lf 3408207)) (node (lf 6789122479188201341064) (lf 12550815898) (lf 1612345848116297798) (lf 3375485)) (node (lf 827445) (lf 5436416071) (lf 139104664576181) (lf 133051376877596))) (node (node (node (lf 11208302727) (lf 12885737536) (lf 11208302727) (lf 11208302727)) (lf 35737416622097) (lf 1745107) (lf 3309863)) (node (node (lf 10403111059) (lf 16912449642) (lf 10403111059) (lf 10403111059)) (lf 35737953558581) (lf 15101288661) (lf 3359067)) (node (lf 6107389979) (lf 68723570810909) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 30239724199943) (lf 1663051) (lf 136905641107641) (lf 14631067738))) (node (node (node (lf 756688309946753158) (lf 868419) (lf 756688309946753158) (lf 756688309946753158)) (lf 32439284424723) (lf 119311441748119) (lf 3326259)) (node (lf 30238247673875) (lf 94298575369917379513745432) (lf 1135030266031145164) (lf 3539303)) (node (lf 10537361557) (lf 106115221553312) (lf 1941681) (lf 10939990040)) (node (lf 12416524455) (lf 1712333) (lf 16980541676) (lf 12482723886))) (node (node (node (lf 7453250302387237781643) (lf 138552827412566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8929061901273753084066) (lf 66526426882073) (lf 3350935)) (node (lf 118207768879239) (lf 136901614182553) (lf 123709555343520) (lf 3359091)) (node (lf 106113677861009) (lf 1679561) (lf 133605831098546) (lf 138548666662936)) (node (lf 58827026554891) (lf 14027432081) (lf 3326211) (lf 12214362166)))) (node (node (node (node (lf 1597575) (lf 12483084346) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 120410953375891) (lf 3440927)) (node (node (lf 7674638256168252850316) (lf 16241279077) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396146674501828646) (lf 123709622395033) (lf 3539279)) (node (lf 7969822190145161576584) (lf 35738222026797) (lf 1908841) (lf 3383707)) (node (lf 1482915) (lf 7047159881) (lf 9298262528114529304756) (lf 1335342))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 106114751766673) (lf 16443449557) (lf 3359023)) (node (lf 14161240211) (lf 35737953558553) (lf 16980336853) (lf 3490139)) (node (lf 102814874558603) (lf 1581121) (lf 1941613) (lf 117657408552976)) (node (lf 88858040197222780681601030) (lf 7181393995) (lf 136904768684216) (lf 1335397))) (node (node (node (lf 900812294652559497) (lf 16643981379) (lf 900812294652559497) (lf 900812294652559497)) (lf 92484965266054652776169490) (lf 118761685926038) (lf 3473719)) (node (lf 30238247673863) (lf 106115288719529) (lf 1135026967093543068) (lf 3342697)) (node (lf 720662262378037388) (lf 614467) (lf 15906709713) (lf 105563317338136)) (node (lf 11879653513) (lf 183623811153990) (lf 8658067521) (lf 14362001454))) (node (node (node (lf 9887797121270329483274) (lf 14630568026) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825639475) (lf 66526963769417) (lf 3473729)) (node (lf 819738705199775878) (lf 1531963) (lf 1876069) (lf 3506547)) (node (lf 864779649611399312) (lf 1876173) (lf 66528306159669) (lf 100066027552796)) (node (lf 102815948431499) (lf 15101206673) (lf 3514795) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 166029477404714) (lf 8043744303020015894674) (lf 3178789)) (node (node (lf 1812127763) (lf 16912449637) (lf 1812127763) (lf 1812127763)) (lf 101717107957927) (lf 9150593986187708924056) (lf 3293523)) (node (lf 1946378251) (lf 68723570860085) (lf 13282196222757233557544) (lf 3506559)) (node (lf 1482925) (lf 13490512009) (lf 66528305946681) (lf 12483584058))) (node (node (node (lf 7305658333200028598407) (lf 14631329882) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953460905) (lf 48934106587207) (lf 3506479)) (node (lf 46732801187861) (lf 66524279136281) (lf 16980336797) (lf 3440993)) (node (lf 120409073868939) (lf 1441222253865304120) (lf 13429720636300764741676) (lf 15369109520)) (node (lf 1384489) (lf 99740291233316286277107722) (lf 70926889492541) (lf 1335402))) (node (node (node (lf 9814001136677395988491) (lf 119861129461846) (lf 9814001136677395988491) (lf 9814001136677395988491)) (lf 133602945179827) (lf 1777753) (lf 3359035)) (node (lf 47832446984211) (lf 136901614297257) (lf 193520556769360) (lf 3506539)) (node (lf 2342934) (lf 1663171) (lf 1666395641519816754) (lf 119856968712216)) (node (lf 15637749897) (lf 1712209) (lf 14167680481138641207360) (lf 1876014))) (node (node (node (lf 112711552966797) (lf 138553095848026) (lf 112711552966797) (lf 112711552966797)) (lf 7852204085) (lf 136903762043093) (lf 3178821)) (node (lf 31337759301641) (lf 32439015923739) (lf 958565) (lf 3342709)) (node (lf 352291) (lf 56630687899719) (lf 66528305913909) (lf 13087506460)) (node (lf 1417261) (lf 63227757764691) (lf 3391755) (lf 12214681654))))) (node (node (node (node (node (lf 155655) (lf 12482797626) (lf 155655) (lf 155655)) (lf 3288702989) (lf 63228026183699) (lf 3522841)) (node (node (lf 1187857) (lf 133055940280416) (lf 1187857) (lf 1187857)) (lf 16443187381) (lf 136903762043081) (lf 3342661)) (node (lf 119307817394327) (lf 102816351084699) (lf 57731273482311) (lf 3539321)) (node (lf 1466531) (lf 109964519030918) (lf 136905641320661) (lf 15369207836))) (node (node (node (lf 4764917767) (lf 123158187999296) (lf 4764917767) (lf 4764917767)) (lf 26941189365777) (lf 7852433491) (lf 3326245)) (node (node (lf 5570453523) (lf 16912449638) (lf 5570453523) (lf 5570453523)) (lf 101167352037526) (lf 1558295504352788506) (lf 3473751)) (node (lf 6107127827) (lf 68723839311925) (lf 59930565173323) (lf 9663963152)) (node (lf 30239724216359) (lf 14564270217) (lf 13872528070709319761976) (lf 14362001443))) (node (node (node (lf 110511187435657) (lf 1876163) (lf 110511187435657) (lf 110511187435657)) (lf 32439284441139) (lf 1540279456911376406) (lf 3162419)) (node (lf 954862087519248530) (lf 66524816023593) (lf 16980385949) (lf 3424615)) (node (lf 1279055281468375052) (lf 12953518256) (lf 1135037413527748780) (lf 138548129792016)) (node (lf 7046832169) (lf 7315497035) (lf 1711438235534458940) (lf 16912449571))) (node (node (node (lf 13624270987) (lf 14362165334) (lf 13624270987) (lf 13624270987)) (lf 133602945163411) (lf 66526963769431) (lf 3522875)) (node (lf 84023517546404981246148614) (lf 106115288604825) (lf 15101272225) (lf 3342701)) (node (lf 106113677893777) (lf 1646787) (lf 134156727894194) (lf 10201415704)) (node (lf 58827831877675) (lf 12396644407632368042000) (lf 3260675) (lf 16912449582)))) (node (node (node (node (lf 1138823) (lf 123157785346106) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 133605092925651) (lf 3490077)) (node (node (lf 114909770817677) (lf 1876070) (lf 114909770817677) (lf 114909770817677)) (lf 31339772796951) (lf 123709622493337) (lf 3440975)) (node (lf 7969714099905612644488) (lf 12550750362) (lf 1612345848116297766) (lf 3391869)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 139104933028053) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 12885770304) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 16443416787) (lf 3326247)) (node (node (lf 12013723795) (lf 136355683172466) (lf 12013723795) (lf 12013723795)) (lf 31339772813337) (lf 15101288653) (lf 3391835)) (node (lf 85232590957988797898440714) (lf 68723570745373) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 56628540203047) (lf 6107537483) (lf 136905574121688) (lf 15033172003))) (node (node (node (lf 900803498022609030) (lf 1597546) (lf 900803498022609030) (lf 900803498022609030)) (lf 63225878470707) (lf 118211661586583) (lf 3359031)) (node (lf 1677910023) (lf 94300641405253634983526424) (lf 1008926177527169180) (lf 3178857)) (node (lf 10537361549) (lf 106115221553312) (lf 1908945) (lf 10200924184)) (node (lf 11342766217) (lf 1941709) (lf 3129472) (lf 12885426222))) (node (node (node (lf 15944059559947) (lf 123159932829786) (lf 15944059559947) (lf 15944059559947)) (lf 8929043885775664726162) (lf 66526963769429) (lf 3375425)) (node (lf 118209782161559) (lf 7084382990303170461848) (lf 1859683) (lf 3391859)) (node (lf 123705863905425) (lf 1745097) (lf 2007157) (lf 10469269532)) (node (lf 58827831861259) (lf 15101206729) (lf 3350935) (lf 13087719478)))) (node (node (node (node (lf 1204363) (lf 12483117114) (lf 1204363) (lf 1204363)) (lf 1062946280693907596) (lf 133605092909203) (lf 3473695)) (node (node (lf 7674638256168252850312) (lf 16242221170) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146674501828630) (lf 136904298930329) (lf 3244369)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 66527500755017) (lf 3408255)) (node (lf 1417385) (lf 14027399367) (lf 9298276040562678857908) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 12953460909) (lf 2007253) (lf 3408175)) (node (lf 14161436819) (lf 66524816023607) (lf 14698586269) (lf 3539291)) (node (lf 120407060603019) (lf 35738222010417) (lf 68726792478797) (lf 119856431841296)) (node (lf 88859811120682653817520134) (lf 6107521035) (lf 1121530463204868280) (lf 835619))) (node (node (node (lf 1138699) (lf 16644595832) (lf 1138699) (lf 1138699)) (lf 92487031301390908245950482) (lf 972895731106496662) (lf 3506487)) (node (lf 47832447000599) (lf 106115288719513) (lf 1135030265628426396) (lf 3391851)) (node (lf 19193348118) (lf 680003) (lf 129757943038128) (lf 10201096216)) (node (lf 15637815465) (lf 22415016010) (lf 8658034785) (lf 14630469678))) (node (node (node (lf 86321394720907) (lf 14630600794) (lf 86321394720907) (lf 86321394720907)) (lf 4094074931) (lf 53332287234073) (lf 3506497)) (node (lf 963853893275631750) (lf 33539064487979) (lf 827491) (lf 3539315)) (node (lf 1008894837687255184) (lf 1876181) (lf 68727329415221) (lf 102265050841116)) (node (lf 102266125508770) (lf 1008921229187940496) (lf 3547567) (lf 12214640694)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 166029477404710) (lf 8929188018558074372242) (lf 3195173)) (node (node (lf 3422740499) (lf 16913309820) (lf 3422740499) (lf 3422740499)) (lf 101717107957911) (lf 1794139) (lf 3342675)) (node (lf 3959660571) (lf 33539064438813) (lf 16712016073) (lf 3539327)) (node (lf 1876141) (lf 14564335817) (lf 13872528070710125199448) (lf 12885426211))) (node (node (node (lf 13745036271623) (lf 15033172035) (lf 13745036271623) (lf 13745036271623)) (lf 11879653521) (lf 48934106587159) (lf 3522863)) (node (lf 10182981059645284720658) (lf 35737953542169) (lf 16980386005) (lf 3490145)) (node (lf 837755303000948874) (lf 1441222253865304112) (lf 13429788191944442740780) (lf 9664512016)) (node (lf 3288670247) (lf 119860459299010) (lf 68727329366077) (lf 16241279011))) (node (node (node (lf 11476770955) (lf 123159664394326) (lf 11476770955) (lf 11476770955)) (lf 102816485367955) (lf 53332287348821) (lf 3391803)) (node (lf 3691175943) (lf 136901614297241) (lf 193522637217880) (lf 3539307)) (node (lf 19193348118) (lf 1728707) (lf 1666395641519685682) (lf 123155503644696)) (node (lf 8560118009301034123400) (lf 6510223437) (lf 3162371) (lf 835630))) (node (node (node (lf 918820095555379338) (lf 15033213024) (lf 918820095555379338) (lf 918820095555379338)) (lf 7852236853) (lf 119311441764505) (lf 3195205)) (node (lf 10330573028832560988180) (lf 1414163272303001642) (lf 1876195) (lf 3252619)) (node (lf 417827) (lf 6912925767) (lf 112434528969722038816768052) (lf 117658213859356)) (node (lf 3288703019) (lf 63228026200147) (lf 3178765) (lf 133053121708086))))) (node (node (node (node (node (lf 286727) (lf 13087752250) (lf 286727) (lf 286727)) (lf 7315267629) (lf 102157552558725185994768402) (lf 3244315)) (node (node (lf 1225005488064790536) (lf 136354475212896) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 1098979476296319124) (lf 119311441666201) (lf 3244363)) (node (lf 119309428007063) (lf 102816283967642) (lf 57731273482279) (lf 3187075)) (node (lf 1859747) (lf 117661100425350) (lf 136905641320629) (lf 10469818396))) (node (node (node (lf 9666409167489918369799) (lf 12885729344) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 35737416622121) (lf 7852466261) (lf 3162407)) (node (node (lf 10403094675) (lf 16241279082) (lf 10403094675) (lf 10403094675)) (lf 100617260679318) (lf 14698569883) (lf 3490135)) (node (lf 3959644171) (lf 68723839311917) (lf 59930565173291) (lf 10939924496)) (node (lf 56628003282983) (lf 15638012041) (lf 136905641238745) (lf 14362632278))) (node (node (node (lf 110512261177481) (lf 835651) (lf 110512261177481) (lf 110512261177481)) (lf 63225610018867) (lf 1540278906820018198) (lf 3277107)) (node (lf 1237015) (lf 66524816023577) (lf 16980287645) (lf 3457383)) (node (lf 10805813403) (lf 12953518240) (lf 1941737) (lf 85772107743256)) (node (lf 7046897705) (lf 7315529805) (lf 1711436585663037500) (lf 16912769148))) (node (node (node (lf 11476885643) (lf 133055269191766) (lf 11476885643) (lf 11476885643)) (lf 133603213598867) (lf 53332287348761) (lf 3244349)) (node (lf 118207768879251) (lf 136902151184553) (lf 15101206689) (lf 3285391)) (node (lf 123705863938193) (lf 1679555) (lf 134156727763122) (lf 133051108442136)) (node (lf 32438747488267) (lf 15101206733) (lf 3285391) (lf 102266795671606)))) (node (node (node (node (lf 1204359) (lf 12483076154) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 133605361361107) (lf 3359007)) (node (node (lf 7674566190327676371080) (lf 868453) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 31339772698647) (lf 136903762026649) (lf 3457359)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 1612345848116068390) (lf 3416479)) (node (lf 1384611) (lf 7047028807) (lf 139104933028021) (lf 138548935098396))) (node (node (node (lf 10134610055) (lf 133053792796736) (lf 10134610055) (lf 10134610055)) (lf 11215841098488869093392) (lf 14295916693) (lf 3162411)) (node (node (lf 14161207443) (lf 138554706460786) (lf 14161207443) (lf 14161207443)) (lf 66524279136309) (lf 16980386011) (lf 3440987)) (node (lf 102814874558611) (lf 95509714830349899919687724) (lf 1630362445917274154) (lf 105562780467216)) (node (lf 56628003266567) (lf 7181279307) (lf 136905574121656) (lf 15033720928))) (node (node (node (lf 900812294115631238) (lf 16241279043) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225610002451) (lf 118761685926086) (lf 3408183)) (node (lf 3691192343) (lf 106115288719541) (lf 1135030266031145116) (lf 3211625)) (node (lf 10805813397) (lf 1597507) (lf 1908913) (lf 100065759117336)) (node (lf 15637749927) (lf 1679501) (lf 8658067577) (lf 548910))) (node (node (node (lf 24740957921293) (lf 14630559834) (lf 24740957921293) (lf 24740957921293)) (lf 8929061900174174208146) (lf 53332287332377) (lf 3408193)) (node (lf 118209782145171) (lf 9150418326558640242840) (lf 63229100089443) (lf 3424627)) (node (lf 123708011454617) (lf 1876169) (lf 68727597867123) (lf 10940022812)) (node (lf 90067113590792198824411146) (lf 123709085524113) (lf 3449251) (lf 117659958689846)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 26941189349415) (lf 133605361344659) (lf 3490079)) (node (node (lf 7674638256168252833928) (lf 16643981413) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146674501730326) (lf 136903761928345) (lf 3162451)) (node (lf 1269787) (lf 68723839311931) (lf 66527500754985) (lf 3441023)) (node (lf 1482921) (lf 14564270279) (lf 2039929) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 11879686289) (lf 1745045) (lf 3440943)) (node (lf 15944596496403) (lf 31339772715033) (lf 16980336845) (lf 3318163)) (node (lf 120409073885339) (lf 1441187618913452080) (lf 68726792478765) (lf 123154966773776)) (node (lf 100616656707719) (lf 7181262859) (lf 2072701) (lf 1335398))) (node (node (node (lf 2885902347) (lf 16912449603) (lf 2885902347) (lf 2885902347)) (lf 92487031319405306755432466) (lf 118761685827734) (lf 3522871)) (node (lf 3691175955) (lf 136902151184567) (lf 1843297) (lf 3441003)) (node (lf 19193348118) (lf 811075) (lf 1990771) (lf 13087473688)) (node (lf 12416524425) (lf 22415016006) (lf 8658034753) (lf 15033172014))) (node (node (node (lf 95118293082253) (lf 133055537627226) (lf 95118293082253) (lf 95118293082253)) (lf 7852171315) (lf 66526963769369) (lf 3522881)) (node (lf 963870385950048390) (lf 33539064487963) (lf 860261) (lf 3277173)) (node (lf 1008911880453062800) (lf 1026937276964864194) (lf 68727597867093) (lf 105563585773596)) (node (lf 94569476931722) (lf 1728595) (lf 3383707) (lf 15369420854)))) (node (node (node (node (lf 873787397950750854) (lf 13087801408) (lf 873787397950750854) (lf 873787397950750854)) (lf 166029410254886) (lf 8929206032956583854226) (lf 3227941)) (node (node (lf 5570224147) (lf 868454) (lf 5570224147) (lf 5570224147)) (lf 100617327796375) (lf 190221619183690) (lf 3359063)) (node (lf 6107144219) (lf 68723570860077) (lf 16712016041) (lf 3277185)) (node (lf 1876149) (lf 15638077641) (lf 13872528070710125199416) (lf 12886237248))) (node (node (node (lf 40133852274697) (lf 15033983072) (lf 40133852274697) (lf 40133852274697)) (lf 12953460881) (lf 48934106488855) (lf 3178801)) (node (lf 86321931657363) (lf 66524816023605) (lf 15101239453) (lf 3514795)) (node (lf 981870491076804746) (lf 1441222253865271344) (lf 16980484301) (lf 9664544784)) (node (lf 3825541159) (lf 112163810721930) (lf 1711438235534524524) (lf 16241680498))) (node (node (node (lf 13624254603) (lf 14362124374) (lf 13624254603) (lf 13624254603)) (lf 133603213615283) (lf 66526426882133) (lf 3440955)) (node (lf 5838659591) (lf 106115288703129) (lf 193522637217872) (lf 3178861)) (node (lf 88521223381137) (lf 1859779) (lf 1666395090623021106) (lf 10201374744)) (node (lf 1400875) (lf 5436448785) (lf 3187075) (lf 868398))) (node (node (node (lf 918828892453707914) (lf 15369764960) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416622771) (lf 123709622509769) (lf 3227973)) (node (lf 10330573028832560988168) (lf 1414163272303001626) (lf 1908965) (lf 3375481)) (node (lf 811043) (lf 6912794631) (lf 112434676543674628493180980) (lf 119857237147676)) (node (lf 4094009387) (lf 63228026216531) (lf 3490065) (lf 136351656640566))))) (node (node (node (node (node (lf 548871) (lf 117660227125306) (lf 548871) (lf 548871)) (lf 7315365933) (lf 102158438002440724053245970) (lf 3326235)) (node (node (lf 79724190736521) (lf 138553498501216) (lf 79724190736521) (lf 79724190736521)) (lf 1499191) (lf 136903762043033) (lf 3359055)) (node (lf 119309428007049) (lf 12550815914) (lf 56631493189671) (lf 3219847)) (node (lf 434221) (lf 1646665) (lf 139104664576213) (lf 10469851164))) (node (node (node (lf 9597689991) (lf 15369502784) (lf 9597689991) (lf 9597689991)) (lf 26941189333009) (lf 14564368595) (lf 3211559)) (node (node (lf 12013707411) (lf 16643981418) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 120410617757850) (lf 3539287)) (node (lf 6107127819) (lf 68723839311901) (lf 58830516477995) (lf 9664053264)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 136905641238713) (lf 14630469667))) (node (node (node (lf 110512261243017) (lf 1597542) (lf 110512261243017) (lf 110512261243017)) (lf 63225878454323) (lf 119311441748167) (lf 3309875)) (node (lf 1677910035) (lf 66524279021593) (lf 16980222109) (lf 3506535)) (node (lf 86322065875085) (lf 12953452704) (lf 1941713) (lf 10200834072)) (node (lf 11879653543) (lf 1679563) (lf 16980549869) (lf 12214255662))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 6863008549520194945170) (lf 66526426882121) (lf 3277117)) (node (lf 100615582834823) (lf 136902151184537) (lf 123709622460577) (lf 3482023)) (node (lf 123708011454621) (lf 1745091) (lf 1099011914909499570) (lf 136349643374616)) (node (lf 58827831894059) (lf 123709085556881) (lf 3293443) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 15369453626) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 133605361377491) (lf 3408159)) (node (node (lf 7674638247921714299016) (lf 1876074) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 30239992635415) (lf 136904298930377) (lf 3490127)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 1612345298024710182) (lf 3359103)) (node (lf 1417379) (lf 5973352521) (lf 9150688575524852891828) (lf 376867))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 11215908654132547092496) (lf 1777877) (lf 3309867)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 35737953558569) (lf 15101288605) (lf 3473755)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 1630361895557480490) (lf 13087408144)) (node (lf 56628540137479) (lf 58829979623499) (lf 136905573990584) (lf 1876003))) (node (node (node (lf 900812294652502150) (lf 16241942642) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225878437907) (lf 972895731106496662) (lf 3424567)) (node (lf 5838675991) (lf 136901614297269) (lf 1135030266031079580) (lf 3309929)) (node (lf 10805813389) (lf 581699) (lf 1712305) (lf 102264782405656)) (node (lf 12416589993) (lf 5436432455) (lf 8658067553) (lf 1597486))) (node (node (node (lf 42333143965709) (lf 15369715802) (lf 42333143965709) (lf 42333143965709)) (lf 1482805) (lf 66526426865689) (lf 3440961)) (node (lf 118209782145159) (lf 9150449853405299277976) (lf 125359560868002) (lf 3473779)) (node (lf 123708011454609) (lf 1745101) (lf 66528306159701) (lf 10469359644)) (node (lf 90068884532266470469812234) (lf 14027399313) (lf 3482023) (lf 119858981978166)))) (node (node (node (node (lf 1597579) (lf 136351925076026) (lf 1597579) (lf 1597579)) (lf 1360113478899417126) (lf 8929206034056162730178) (lf 3522847)) (node (node (lf 1204243) (lf 16644874360) (lf 1204243) (lf 1204243)) (lf 1396146124410372118) (lf 8265118743802991411352) (lf 3277139)) (node (lf 1946378259) (lf 33539064504349) (lf 13282128667113555558440) (lf 3473791)) (node (lf 1876137) (lf 15638012103) (lf 66528306077785) (lf 12482723875))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 106114751733905) (lf 1761367) (lf 3457327)) (node (lf 46731190542357) (lf 66524279136297) (lf 14698520733) (lf 3375457)) (node (lf 120409073868947) (lf 11806492703664571351088) (lf 59930564993069) (lf 9664503824)) (node (lf 92370185240710) (lf 58829979607051) (lf 70926889558125) (lf 868387))) (node (node (node (lf 5033385995) (lf 16913031292) (lf 5033385995) (lf 5033385995)) (lf 102816619602099) (lf 118211594469526) (lf 3211577)) (node (lf 5838659603) (lf 101717107875993) (lf 1585337444088873040) (lf 3457387)) (node (lf 2342938) (lf 1630403) (lf 1666395641519816786) (lf 117657945423896)) (node (lf 15637881001) (lf 22414966854) (lf 8657838145) (lf 827438))) (node (node (node (lf 112710479126669) (lf 136354072559706) (lf 112710479126669) (lf 112710479126669)) (lf 4094107701) (lf 123709622509781) (lf 3547567)) (node (lf 1253401) (lf 33539064422427) (lf 893029) (lf 3309941)) (node (lf 319523) (lf 1630279) (lf 68727597867061) (lf 10469531676)) (node (lf 102266058326154) (lf 50033618231379) (lf 3522823) (lf 12214648886)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 1744981) (lf 3260709)) (node (node (lf 3422773267) (lf 16241279078) (lf 3422773267) (lf 3422773267)) (lf 101167352135846) (lf 190221619183642) (lf 3408215)) (node (lf 50031738724379) (lf 68723570860061) (lf 15638012073) (lf 83572547584016)) (node (lf 1026919682631073954) (lf 14027399305) (lf 13872528070710125068344) (lf 1335363))) (node (node (node (lf 84122371432583) (lf 1876035) (lf 84122371432583) (lf 84122371432583)) (lf 864788446778294416) (lf 1540279456911474758) (lf 3211569)) (node (lf 99516339658901) (lf 66524279119897) (lf 16980385997) (lf 3539297)) (node (lf 1286173) (lf 106115288670369) (lf 16980484269) (lf 133050571571216)) (node (lf 7046766631) (lf 1679437) (lf 14020102025498824900668) (lf 16643981347))) (node (node (node (lf 10403045515) (lf 15369683030) (lf 10403045515) (lf 10403045515)) (lf 102816619585683) (lf 48934106603545) (lf 3473723)) (node (lf 5838921751) (lf 136902151184565) (lf 1585337444088873040) (lf 3244397)) (node (lf 106113677893785) (lf 696397) (lf 134706483585203) (lf 15369175064)) (node (lf 32438747504683) (lf 6510223433) (lf 3195139) (lf 16241279022))) (node (node (node (lf 9664848010) (lf 15033221216) (lf 9664848010) (lf 9664848010)) (lf 12148170901) (lf 136904298930391) (lf 3260741)) (node (lf 84122774184073) (lf 1414163272302936090) (lf 1941733) (lf 3424633)) (node (lf 1368227) (lf 56630687883271) (lf 112434676557187076642734132) (lf 123155772080156)) (node (lf 7315234859) (lf 50033618214931) (lf 3277077) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdd2458c40f0899 0x1c4430648b38736 0x55445ac66b0c1b 0x22e63808634916f) (w 0x11d43b048bb8d86 0x22fe388866a917b 0x19d2460c12902a9 0x230e19e86758be6)) (q (w 0x231636187010c21 0x22f645088bd10fd 0x185419e85f10ce5 0x232608a8308918f) (w 0x202a465c7010dfd 0xe6c24c48cd8252 0x23462428374919f 0x1bf2469c7110c61))) (q (q (w 0x1c0435c48d58c1a 0x183435b46b98dfe 0x172a46bc1590dff 0x1c3a2fac5f50e1e) (w 0x172c35b88d98e22 0x196246ec4df11b7 0x17bc36246598e22 0x1bf246fc50f0d8b)) (q (w 0x23862e588d991b2 0x185a318c8bf0c61 0x1af42fe46178be6 0x238e0d582168bfb) (w 0x86408a81dd0615 0x239e130830691cb 0x17c4474c7190b95 0x17cc38d48eb8c2a)))) (q (q (q (w 0x1b9c30948ed8b96 0x3a422a48ef8c6e 0x23ce094815691e3 0x7247ac1e70431) (w 0x190a47bc18304ca 0x94c30c86438e0a 0xacc14848f98316 0x23f618a833691f7)) (q (w 0x115247fc2830b25 0x55a480c3930736 0x23240ab490391de 0x241631b85ef0c26) (w 0x99a483c0cd02b1 0x82c2e4490984fa 0x243632c866a9217 0x243e0af81611045))) (q (q (w 0x208441184ad1061 0x19f637d867c9223 0x16c2489c4870b61 0xb740cf49158926) (w 0x246628d85aa922f 0x246e41a87a50039 0x1a3235dc6bd0d75 0xfac274491d8dce)) (q (w 0x1d442eb875a923f 0x1a3e35e868e9243 0x13722f6c5ed0c9d 0x1c3433649238dfe) (w 0x4cc00e49258e16 0x1c44354412f825e 0x1982354c6b70267 0x1c3432d49278be2))))) (q (q (q (q (w 0x1ac2495c60f1253 0x175c4054927924e 0x1744443492d9002 0x21ac2eb8820925f) (w 0x1e6409788089263 0x1ea400e412f900a 0x4b409887a99072 0x72097c12f026a)) (q (w 0x72499c7c510ae 0x723cec81d0f3a 0x723d6c7ad107a 0xd123ccc8050f32) (w 0x17ac341493585a6 0x172a49bc62306c2 0x23b432a47158e2a 0x12fc25d837491db))) (q (q (w 0x245e17189169273 0x18da23dc47b11a1 0x19c410d88d18bde 0x24ee28085c88ce3) (w 0x6c09d493d89fe 0x1c44325413b802e 0x194a49fc66b0c97 0x185414a89418be2)) (q (w 0x1a8638086a09287 0x251e22189458c22 0x184234ec7110d39 0x250414b49498bda) (w 0x1e5400e494b8c2a 0x1b9c38b47958fd6 0x86c4a6c5cb0c6e 0x18ee2f9863a929f)))) (q (q (q (w 0x254e35389518436 0x219a4aac6a10d15 0x255e40f87ed0566 0x1ff24acc4b506e9) (w 0x256e3f887ed08c6 0x18524aec70d0e15 0x121c2d745f18be2 0x25860e6819e92bf)) (q (w 0x1fc441182b31109 0x195c383861a92c7 0x179432249658316 0x67a2f2c61f04aa) (w 0xd823d2c85f0f4a 0x60c18349678cf2 0x24f448b49698302 0x1f140cf491792d2))) (q (q (w 0xb8c48b87c59136 0x17ac311496985ba 0x16042d745eb8316 0xc1a4b5c4930c47) (w 0x25824b6c3430412 0x16bc2d885010b0a 0x14042b1496182fe 0x194183496f89f6)) (q (w 0x104422849718612 0x5fc0c182a492e7 0xd5c1ad845692eb 0x25e6494864c92ef) (w 0x158a4bdc29705fa 0x1c44343497d8b02 0x1aaa4bfc6b70d0f 0x260e34f89818e1a)))))) (q (q (q (q (q (w 0x26162e885cd105d 0x16c44c3c51b1271 0x262e2ea88669313 0x184a4c6c5810b55) (w 0x26461ea898f923a 0x264e2e785cd1109 0x265641185d3105d 0x26542eb85d51109)) (q (w 0x1fc42e987fc932b 0x193e45c864e932f 0xd1245cc233068d 0x26440ac499982da) (w 0x17bc30981589323 0x251c0ac45ef8c6e 0x21c24cdc7d10c6f 0x1e324cec89f07fa))) (q (q (w 0x1c3a4cfc3150626 0x22fe2e5833b117e 0xc4c3c249a1864e 0xc4c40a49a39022) (w 0xc9c3f149a58f12 0x231c0ac49a78ede 0x22544b282ca9353 0x1e443e7801c8597)) (q (w 0x25dc4ba801c8f23 0x10d40a480c292cb 0x13b444040a5814a 0x30e13f80c2886b) (w 0x25d63bf811d10d5 0x26ae43f85d31141 0x26b627d85010ac1 0x6da4d7c5ef0435)))) (q (q (q (w 0x46c3c241b782fe 0x1af438c49b19022 0x56230ac6150e33 0x95c18349b391d6) (w 0x13f428085ac936b 0x1f4423187e0936f 0xc7c0f382fe9373 0x64c0cc82ec9377)) (q (w 0x26fe114833c937b 0x1ba24e0c7010dd9 0x73c11f46e98e22 0xd5c1ad844e847f) (w 0x24964928338889f 0x270e3f781ab10e1 0x2716375870d0c99 0x150a4e3c241060d))) (q (q (w 0x9f418449c989fe 0x273633583389397 0x18644e7c7050bb5 0x7a44e8c18b0012) (w 0x1c3437549d383c2 0x275e0f3821c93ab 0x1b06375870d0d81 0x18c610c86310675)) (q (w 0x176e2ee85db0011 0x156a2eec56b0b7d 0x1c3431949d98ada 0xac4159876693b7) (w 0x243648682fe93bb 0x1f824efc2390685 0x1f2a4f0c81703ce 0x8724f1c7c70566))))) (q (q (q (q (w 0x17cc33149e58356 0x198e0d5850e8be7 0x156a4f3c6590e11 0xacc19e49e9938a) (w 0x2074159885293d7 0x2566258895893db 0xa4a4f7c4310b1d 0x276c375493f927e)) (q (w 0x27c637386d68dd7 0x14b24f9c24b05f9 0x1c3436949f583ce 0xd0a4fcc64d13ef) (w 0x13b429749fb85a2 0x1bb438086d493fb 0xbea36ac5570a52 0x276c36946ed8be6))) (q (q (w 0x276e0d582908da7 0x27fe1ac835b094d 0x19e434ac7050d29 0x280e2b5859e9403) (w 0x20ba502c1dd0619 0x103c2534a078572 0x282e27184509413 0xdd2361c7010d85)) (q (w 0xc7c3ba47018956 0xcc01b8456941b 0x28462178374941f 0xdd2509c39508a1) (w 0xdd250ac4310746 0x85a50bc47708fa 0x123c1ba464f8c9e 0x286e12082a49433)))) (q (q (q (w 0x164250ec19305dd 0x287e2d585b10506 0x167a510c4a90e01 0x9041864a2388d2) (w 0x20a4276882a944b 0x28a60e782ea944f 0xbaa515c56b0b55 0x234410c4a2d84fa)) (q (w 0x6da518c65f145f 0xa94519c2a10392 0x1d543a4801c946b 0x244e786788e93) (w 0xf401d867986c2 0x3ec07e80b7016a 0x90c12489d0807b 0x3ee0c6801c816f))) (q (q (w 0xd1c1a281cf05d9 0x6361f5837481fb 0x273e2d58501143d 0xa9251bc4eb0ac5) (w 0xf242744a3984c2 0x28f628885ac9477 0x62a51fc2d10689 0x13ec2774937926e)) (q (w 0x65c022837489df 0x173c2eb8830808b 0x13341b784ce9483 0x133e1308308899b) (w 0x23c2521c40f08a1 0x10cc2b048f188f6 0x16ba523c40d148b 0x115a524c5ab03ae))))))) (q (q (q (q (q (q (w 0x17940c54a139426 0xf241e6808e8bcb 0x293637f84da9497 0x552527c3c7094d) (w 0x9842b44a51819e 0x2956386860e94a7 0x167a52bc92b02ad 0x15b446cc5cb11b2)) (q (w 0x296e46d84da94b3 0x127452ec9810e25 0x29862e78a5f8b96 0xece1d583b30cf1) (w 0x1142531c92b05fd 0x25240ac4a6588fe 0xc9c19c4a678526 0x157c2c74a698ba2))) (q (q (w 0xf2c2a14a6b8502 0xac1cc804e8a87 0x29b60af83448057 0x230452aca550d55) (w 0x1a4a537c1290942 0x19e233ec3610cfa 0x172a1ffc3ff07ee 0x1c5e37386938e2e)) (q (w 0x122e248848b06e9 0x63250cc4891431 0x474250418d87ca 0xcfc5144a718762) (w 0x15342d585b10b0a 0x1b5c37386ae94e7 0xec4297849d0daf 0x29de140830694eb)))) (q (q (q (w 0x55237fc6ff09bd 0x11944a34a798236 0x13a53dca51019e 0x9e04a8091004e) (w 0x29f624f86a909b5 0x18562e5861502ad 0x1ac42ab86bd0de1 0x29fe13085628de3)) (q (w 0xf42540c8ed0525 0x25043524a8392fe 0x1c5c34649418526 0x552542c3d70e2f) (w 0x263c0ac4a8791d6 0x25241494a8987a6 0x11044a281589517 0x2a3e18687c8951b))) (q (q (w 0x55237fc6ff02a9 0xf7c26f4947928e 0x2a4e23a84da9523 0x172a54ac2370691) (w 0x2a663868a978e26 0x1c643524a9b8e16 0x2a7622187198b96 0x1c343894a9f86f6)) (q (w 0x2a6c2de470b8e16 0x1a0e34183609543 0x1d2a54ec0df1539 0x1af43524aa381d6) (w 0x172c38585c28d4b 0x2a960b584e88e17 0x172c18085f30e35 0x2aa61c1844c954f))))) (q (q (q (q (w 0x1952555c67514d1 0xc7c3b746558cee 0x113401a8450955b 0x2ac616d85ae955f) (w 0xd22559c31f05f9 0x8e41a34ab583ae 0xc7c18387c8956f 0x2aa65578aa89573)) (q (w 0xb642d84abb88b2 0x2afe01981b6957b 0x2afa560c29f0542 0x2afe14f82a1032a) (w 0x552561c37b087d 0x23842d14ac581be 0xb4414f48e18572 0x161412c8562958f))) (q (q (w 0x2b2e06f82929593 0xbfc32dca990cb5 0x2b3623f8aa89533 0xc02567c5a90541) (w 0xb6c1514ad18252 0x2b561bb845295a7 0x1c3c38886b709b9 0x116452d470f8b96)) (q (w 0x2b5e2b585c08e23 0x126256cc1290941 0x2b6e226845701d6 0x164a340c68106c1) (w 0x2b762b085690502 0x142428781bf0a31 0x1144072874a95bf 0x1722072c45908ea)))) (q (q (q (w 0x173c52d4ae18b02 0xf4c4bf84dc95c7 0x55a573c3e115cb 0x1a3634686e70c26) (w 0x28041b046e787aa 0x1ac635e86b09403 0x2aa2574c139094d 0x196c17e4aeb88ee)) (q (w 0x278c1628aa28cb7 0x10c455449e38f96 0x172c52e849e9547 0x10bc2744a5d823e) (w 0x2bbe0eb834295db 0x1702578c37b07a1 0x47424f49e793ce 0x1aae38686ab15e7))) (q (q (w 0x1dbc389c5cb0e26 0xb542d74af58982 0x30e05380c295ef 0x9b2277c18509dd) (w 0xd6c20c426d8306 0x163e280858e8833 0xe122c8c5010b21 0x60c135438586ae)) (q (w 0x10761ad841c84d7 0x7d20f9c18103e5 0xd6c20b41f58302 0x106e1ad841a882f) (w 0x9a21c1c3570705 0x60c13342698306 0x23fe28088fe84cf 0x7da2c9c5010b25)))))) (q (q (q (q (q (w 0xd641de41f78302 0xeee1ac83ba877b 0x2422290c4fd0a41 0x140450a49098306) (w 0x27be28089ee942b 0x145a535c50114d5 0x13e42be451789ea 0x137e2eb84de8afb)) (q (w 0x7ba1dcc3510771 0x13d428c41ef82f2 0x15fe27c857e8a33 0x9522bdc4f90af5) (w 0x5ec129425582f6 0x9460bd825084a7 0x14ea0d8c1770361 0x13dc29c453b89ee))) (q (q (w 0x10161a984048a73 0x7b2203c353080d 0x5dc0d941ed82f2 0x23e60bd88f88367) (w 0x274a165c7bf0595 0xd441d949d382f2 0xffe1a983fe8767 0x26824c4c9b71311)) (q (w 0x179c00449a18ba2 0x17a62f480088bcf 0x222efc5df0011 0x178c00445e18bc2) (w 0x962fb80248013 0x62a02cc5f900b1 0x186c0c545e38c32 0x17e630e818a8bef)))) (q (q (q (w 0x62a30cc61f0315 0x19ec1b0418b8c42 0xd8633f83608c37 0x17622e5c71b0b95) (w 0x1c3430445d98e3a 0x16638680588c13 0x180a305c6bd0c15 0x19dc01246038cee)) (q (w 0x18763828624804b 0x177a30fc7050c59 0x1c1c2fb45df8e0e 0x186e383861a8bef) (w 0x17e22f0c6fb0bc1 0x1b9400445f98df6 0x186637286188013 0x1a621b0c6e506c1))) (q (q (w 0x1ad42f346218d6a 0x189635a86808bcf 0x18aa303c6690c0d 0x19a4324462b8cd2) (w 0x17a633485e88c5b 0x720bfc17f0039 0x61400e41918322 0x6060c0801c830b)) (q (w 0x720c1c1830039 0x1e7c00e418f831e 0x19a63d8801c8c93 0x7233bc7b50039) (w 0x1db400e467b8f7a 0x1a063e0801c8cff 0x7234cc7b90039 0x3c0cf401d8e4a))))) (q (q (q (q (w 0x5600a819e801f 0x67a00cc019033d 0xd74277419f8f42 0x1af62158a6a8d6b) (w 0x19220c2c35d0309 0x21043344649869a 0x67e421819e8cd3 0x19ea33bc8470ced)) (q (w 0x1de433f467b909e 0x1a0642986808cff 0x7234cc84b0d31 0x174447e401d8e5e) (w 0x1bee2e7870e8dcb 0x2bc2382c91d07ad 0x13bc52247078762 0x152c2d5470d8f9e))) (q (q (w 0xdd4214870c8e37 0x1a22386c7cf0fb2 0xf6438346899302 0x1c7608f8ab28e0f) (w 0x1582392c29b1211 0x6da397c7cf09de 0x3c0c1476d8052 0x13043b7479f802a)) (q (w 0x1e8654b89290e3a 0x1f8a3d8c0cd1501 0xfd457a47b5897e 0x1ef618983388f73) (w 0x1cbc3e987b90e19 0x127c08f876e8f73 0xec452f47c18982 0x1f7447ec3f51087)))) (q (q (q (w 0x24e43f1472f8e5e 0x297e3ec87cf0b9a 0x1f1c535c0cd14cd 0x1f2c0b682d50e96) (w 0x90449c87e30ba2 0xa9c51d87d90f9e 0x158c52f87e10b5e 0x1c343dc87cf09de)) (q (w 0x2bc61d88a6e9567 0x2bd620c80b30ac5 0x297c3f08ab308fe 0x1f3c27787b90ac2) (w 0x2b723dcc70d06de 0x1f3c27787d9097e 0x24da52fc70d06de 0xd0a559c5130a2a))) (q (q (w 0x29cc2a98af98b4e 0x1f2c3e4816d04c2 0x2a6c2e08327063e 0xf2c26083c90ede) (w 0x297c2c087e30ad6 0x1f3c27785690f72 0x14a2539c70d1476 0xffc0c583b70a6a)) (q (w 0x6bc28383790c4a 0x110c1fb81bd0556 0x34c2208a81052e 0x1a9432a82610f8e) (w 0x23a42e587c913ee 0x1f443a587a1152e 0x29cc22c847f0926 0x1f343eb85690482)))))))) (q (q (q (q (q (q (q (w 0x1f6c3e784ef0f1e 0x1f743e9870d077e 0x1ee452f85810fc6 0xede54d85c086f3) (w 0xfde260876f063e 0xffe2608aad0b81 0x6643d0c06503e9 0x164c52fc309060e)) (q (w 0x2b451a4a739272 0x4f41844aad801a 0x2bf6058830895f7 0x29ca57fc5f50cd5) (w 0x1f22539c7cf0fb2 0x24e43f18a7307ee 0x15ac1b787d90f9e 0x1c343dc83790abe))) (q (q (w 0x2604464849e87ef 0xfd43e988c9952e 0x1c2409987c094e7 0x1f4c53987c907fe) (w 0xfdc2c087e307ea 0xde42af856b0e1a 0x17343da43798f72 0x29421fbc70d0fc2)) (q (w 0x1d2c08e8a7114aa 0x13043b78a3b02da 0x1ed6271834487ff 0x2b343e883ff0b52) (w 0x1f2c38687cf0fba 0xfdc2c087e30ba2 0xffe52a815687ef 0x12743b787c1823a)))) (q (q (q (w 0x1f743e983b10982 0x179c3234a7387ea 0xde453983f69603 0xde63e9870d0f72) (w 0xde21fbc0cf02b1 0xf5a1bcc70d0956 0x10a4522470d92aa 0x158c21585688f73)) (q (w 0x1a3634683d692ab 0x291647486b114e1 0x17a2539ca550945 0x2c0e0ac80dd01ae) (w 0x1062582c3250bd5 0x33c4d94b07815a 0x2c2e0b0874b1613 0xcf2586c2a70689))) (q (q (w 0x295c17f4b0f95fe 0x2c4e2f4869a9623 0x5400c800f0f21 0x2c5e1fa8564962b) (w 0x185c0ac4b198482 0x28de1208a369637 0x1f4258ec1c7053d 0x269c1db4b1f9552)) (q (w 0x155c4e0868a9643 0xff43ee84ed0e0e 0x1f7c3e78aa90fa2 0x10a421787db06f2) (w 0x1f8c1bc87df0ada 0x12a43e987e10976 0x1a2e3e787d906ea 0x33c24f89830881))))) (q (q (q (q (w 0x47458f83fd08d2 0x1f7c214816d0e96 0x12f43b784e906f2 0x10bc3f084a90fa6) (w 0x1a2c3e787d906ea 0x155c27687dc8d17 0x1c1c1fe8b1e8e0f 0x269c2e087090dd2)) (q (w 0x15b4214868b0f96 0x12f43ed83790fbe 0x12a43e984bb0fc6 0x1f641ba842f0fc2) (w 0xff4389468b8f9e 0x127435886c68dd3 0x1b1e1d8837b0a12 0x1f42383caff14d1))) (q (q (w 0xde43ef86e9159a 0x1dbc25487d30852 0x1f3c3ec8375097a 0xb9458a468b8d16) (w 0xce2389c7d905be 0x148c2de4b1f95fe 0x2c8e4ae849d0aae 0x2754592c2410ab5)) (q (w 0x54a464ca971192 0x47430a4153928a 0x2ca60628454964f 0x33c47486a50881) (w 0x1b3a595c74b08b2 0x33c5464b2d8c4a 0x27542ab4b2f88d2 0x14e431286e09663)))) (q (q (q (w 0x27c43514b33840e 0xdec276843f0a52 0x185259ac3fd0762 0x46c0ab4b37822a) (w 0x2cee0b3876f1673 0x29a259ec5f30e39 0x114259fc5af054e 0x15ac2d74b4187ea)) (q (w 0x2ab25a1c5c1054e 0x26045384aad8166 0x13043b78a970fba 0x1ab25a2c7d30d16) (w 0x1bc424e4b479382 0x2d261698a6c8de3 0x14ea5a5c03108ad 0x2c525a6c52903fe))) (q (q (w 0x28042034b158fb2 0xec42768528880f 0x131426383749403 0x2d462f586e2969f) (w 0x2d4e22c8a5b0fa9 0x2a825aac2351629 0xfd42264b578ada 0x2b420e4b5986ee)) (q (w 0x14e25adc455089a 0xddc1eb45398dbe 0x23a41d8868f089a 0x1f7436fc84307ea) (w 0x296c22c89b916bb 0x2d8611e834696bf 0x87c11e833d0f95 0x161c205856096c7)))))) (q (q (q (q (q (w 0xd2e11e834a96cb 0x9425b3c5890ac5 0xfd42b04b698516 0x155c051840496d7) (w 0x4540ab4b6d8ab2 0x2db40518b1296df 0x165c0d785570ab2 0x1f1c284850f00a6)) (q (w 0x2abc07583770f22 0x1f340728451089a 0x11ac23184590f1e 0x14a2072c4750e96) (w 0x1a0c2f183ad0a6e 0x69c02985e90bb6 0x3a43e38791049a 0xddc1be845501d6))) (q (q (w 0x165c2b885090a16 0xfd420885570aba 0x1e3c3e687d701ca 0x1f4c235847108b2) (w 0x1f6c27684750e96 0x2a5c36189c113ee 0x26e43ef87dd0e2a 0x3965af87e114b6)) (q (w 0x114429bc0c51365 0x1164072840f0f23 0x296c5af87d31372 0x26e6061810e81cb) (w 0x2afe2c988ff157d 0xa4a491c92302a9 0x19c1854b138482 0x2dc618a88be96bf)))) (q (q (q (w 0x154a5b9c4ef15b9 0xff44214b758a62 0x12ac5bcc7d316ef 0x3943ea868b0fba) (w 0x23625bdc7df0fa2 0x13a41a28459054e 0x5b41fb874a96fb 0x17044d387cb16fa)) (q (w 0x1f7c2b687d1095e 0x3943ea83eb0fc2 0x172c30b87e316f6 0x1f745bc8a9712ba) (w 0x10fa5bcc7df0fa2 0xdec56e8b7b87ea 0x1f3c22c87db09de 0x2df61b587d10fb2))) (q (q (w 0x29a45bfc5990b81 0x1d2c0b687cb134e 0x2b741fa843f08d2 0x13a43ed84ef06f6) (w 0x19d4350895d16fa 0x1dbc2e58715152e 0x1f843ec87cf095e 0xfac1b587d10fc6)) (q (w 0x3943ea8b7906f2 0x2df458584e8934f 0x269c38a86a109a2 0xfac1b583690fa2) (w 0x3943ea8b7906f2 0x2bf60598afc934f 0xdec2214b0b8836 0x23261fe88c896f3))))) (q (q (q (q (w 0x3943ea84af1641 0x1f8c3ef856d0f96 0xe4c5ad4b218fc2 0x11f448f4b7d86d6) (w 0x2dd25c1cb451703 0x16742de821f0a22 0x19d4465895d067a 0xb142e58715152e)) (q (w 0xdac26881610e96 0x2e0c2728b4506d2 0x15b407287d5134e 0x2c843f087e30fbe) (w 0x2e041bc4b218f96 0x1dbc4f1870696eb 0x1f8420784af08a2 0xde423e87cb0fc6))) (q (q (w 0x3943ea89a71642 0x2e060628b4093c7 0x11f44f18b5d0fa5 0x1f544d38b2106f2) (w 0x12ac5a249e381ca 0xfd42ad4b218d16 0x39459087d4968b 0x2d161208b449643)) (q (w 0x4545aec30908a2 0x31459d81570f92 0x23a44d989c10be2 0x2c8423e891f0e2a) (w 0x3943ea89e3134e 0x1f843f187df0ada 0x1f544d38b751643 0x1aac3074b3b81ca)))) (q (q (q (w 0x13442078b728d57 0xda41b58b3b02ce 0x269c4f18b2106f2 0x3943ea87d90f9e) (w 0x130c522876e934f 0x3943ea84ad0fa6 0xa7a072c7dd134e 0x12cc1ba49a784c2)) (q (w 0xe0422a44b7896e 0x2c8616a834293c7 0xa94151827d04d9 0xa9c22c85ae9677) (w 0x154a5b9c33914b6 0x16c42e382a716c6 0x1164393851b0b56 0x137452d83d907c2))) (q (q (w 0x19d447486bb01ca 0x35c2224b638b96 0xdec1eb4b758802 0x120c23c83749707) (w 0x12542468374970b 0x2e1e1738348891b 0x22ca5c4c433143d 0x287a459c42f0792)) (q (w 0x16c25c5c36b0a36 0x2d8c4ac4b8d85ce 0x2e3e18a833896c7 0x11525c8c3150675) (w 0x1a3c5c14b938a6e 0x6c42f38628972b 0x110c1da81bf0042 0x14242878b75153a))))))) (q (q (q (q (q (q (w 0x1e3c3e6837b172a 0x2b7a0d8c6a509da 0x118422d86250d9e 0xdec5ca81b1075a) (w 0x6c627687cd0fae 0x144428483771725 0x2e2c5548429143e 0x1c5436181b10fa2)) (q (w 0x1f3c3ed84ed11d2 0x1f7c07285950fb2 0x1f3c5b187110fba 0x6c63ea87d30fb2) (w 0xc1c18580af04d5 0x18a630b8156837f 0x1a2a50fc37b07a9 0x6c43e984ab1716))) (q (q (w 0x155a54ec7d901ca 0x13b45b1c7151382 0x6c42568a9c9727 0xfd45274a9d8fa6) (w 0x33c0aa8441022a 0x17c4249874b08b2 0x1f6450c88e90d4a 0x11fc3e887d30f9e)) (q (w 0x6c60d880e5153a 0x16ba54ec25f0549 0xdbc3454b97859e 0x4a40f6468b86d6) (w 0x100c02a85e70c5e 0xdf40ff88430942 0x13b4284852f0a52 0x1ac436189f70fb6)))) (q (q (q (w 0x1f344748715152e 0x1f741d887df0f1e 0x2a3a0f6c5110362 0x15ac2ac824105f2) (w 0x14bc08a81dd0b56 0x1ac44e089f70942 0x13b44748715152e 0x1f7c07281ed0fb6)) (q (w 0x7b60d887dd0762 0x2b0a17cc45915c5 0x2b8c3ea4a8f87fa 0x2e6e5a981ec9733) (w 0x1f441fe84931655 0x7b40728b9b08fe 0x2a3a0d8c1b10fbe 0x270438a41ed8e32))) (q (q (w 0x2b3e56785628e33 0x1702595c585172d 0x10542b44925924a 0x2e6e11a8552972f) (w 0x2aa25cec0cd02a9 0x11343e78b9f872e 0x2e8e25a8b849743 0x1f1a5b5cb6b1085)) (q (w 0x6c25d2c29b1502 0xf7c3874ba78e5e 0x108405084071753 0x1f741d888430942) (w 0x160c28d8375077e 0x1f5c3ec87cf174e 0x3940d885550f9a 0x2e6447486b10faa))))) (q (q (q (q (w 0xe2c2034b998fc6 0xe2e26b83d10842 0x154c39381cf16a9 0xe2c26bc3d907c2) (w 0x210c29984a10142 0x16f429887dd0762 0x16ac2d8856b0b0a 0x1c2434786b11732)) (q (w 0x1f5c2fa88e90d6e 0x3940d885550f9a 0xe2e3ea87e316a6 0x1a3c393c3b107ad) (w 0x1f6c3ee837b11d2 0x103c5d0438b8716 0x15a41208ba496ab 0x2d542d882a709de))) (q (q (w 0x1f3c2078451018a 0xe2c3e98b5301ca 0xc8c19c4b558362 0x1f1c0d385eb1733) (w 0x1d2c17382db0f96 0x11941df81f90d06 0xdd458a846108b6 0xfd4206827d087e)) (q (w 0x16bc2b08563054e 0x1f343eb87d90f9e 0x2d4c3ea80e50f1e 0x6c41c587d30fc6) (w 0x148c1eb438b86f6 0x14341c5856b0b7a 0x1f6c277837b0a12 0x14443ee851d0a36)))) (q (q (q (w 0x19ac3f180e50f9e 0x1a9434785f50e12 0x1f4438a86c311d2 0x135c26e438b96aa) (w 0x15ac2c285bd0a62 0x1c241c585ab0b62 0x3940d885f50d6e 0xe2e3f18b530faa)) (q (w 0x172226bc37b0fb5 0x160439744ef8a7e 0x1f4c072838b0362 0x1f643e7851b12b2) (w 0x2d4c1c585810b56 0x15821c5c0e50362 0x984560452395ea 0x9843d887c68e5f))) (q (q (w 0xc543e483090482 0x59c3a587cb124a 0xe2c0d88161028a 0x1ec619f85528f1f) (w 0x29a42de87cb0a62 0x1dbc2fa866b0e12 0x15ac153891f0f1e 0x63428d85ab0b62)) (q (w 0x123c34587d90f9e 0x3941c581b106f2 0x2c078468b8fc6 0x1a2c2c089188f1f) (w 0x6c41c58379091e 0x17dc31f40e581ca 0x9d42bf41b1845a 0x2c0a1c5c5570aba)))))) (q (q (q (q (q (w 0x16ca31fc1570232 0x15b42e045b38ad6 0x1ae635c84da8d17 0x142a3e4c36b0995) (w 0x5623e6c515034e 0x9c447c47d781be 0x2d4e1bb850895eb 0x15ea5aac2d50689)) (q (w 0x28422bdc6250dee 0xa9c1484ba1878e 0x9ec212857a974b 0x104c076845084f7) (w 0x2eae2c18560974f 0x9ee2e1827b0b79 0x127a5d6ca5502b5 0x19141284baf87fe))) (q (q (w 0x2ece213841c9763 0x2e925dac3fd0881 0x23dc1844ba58caa 0x2a361fe8a8c976f) (w 0x249c17f4bb9819e 0x9443168682924f 0x2ef62c685ae9777 0x16941ba83cb0b91)) (q (w 0x10bc3ec87cf0742 0x2f063898342977f 0xf242e4843306e9 0x1f3c1ce85511787) (w 0x16342e445518fb2 0x2f0629f8bc0978b 0x15142a68af90b91 0x2c542c685ac978f)))) (q (q (q (w 0x2f2611982390e26 0x22cc2d54bc19782 0x1f643e788b29797 0xff45be87d0979b) (w 0x2f341e486f106ea 0x16042c587df09da 0x2f042a98bcb0ad6 0x1f741d88bc71792)) (q (w 0x1f2c3f087e30fb6 0x1f542eb85d30b9e 0x2f2e3e987d90f9e 0x2f36274848f1271) (w 0x17225e7c5c70b55 0x1a3c36c4bd18b12 0x13b42db86f08db3 0x1f443ef83fd166a))) (q (q (w 0x1164247847f06f2 0x16de1d885cd0fc2 0xffe08e83ff14e1 0x16dc27481670ede) (w 0x17443e587db0fba 0xffc3ee45b781ca 0x16dc3f184c30ede 0x16de0728bcb0fa6)) (q (w 0x152c24484330b55 0x1f3c2e687e1031a 0x6322a5c0e50fb2 0x152c3f187db8976) (w 0x1f643e78bcb0b6e 0x2f042a9454b81ca 0x1f2c5df85b79792 0x1f8c2e987e10bae))))) (q (q (q (q (w 0x1f643e788b30b9e 0x135c4cd47dd81ca 0x124c3e8874b019e 0x11642e687e108fe) (w 0x266e25687e289af 0x3943ee87d509ae 0x2f1c2db44d78a96 0x173c3e587e10fc6)) (q (w 0x17122dbc5d70ba6 0x90455c860f12ba 0x299c298820b02b2 0xcfc3e38553019a) (w 0x15ac15382d50e26 0x5b43a585ab0b62 0x17443f087cb0a36 0x1f8c1ba876f0b9a))) (q (q (w 0x12b425484af0956 0x1f3c2db87d509d2 0x135c2a580e50fb2 0x33c1bd89908b6f) (w 0x1dbe254818c8e27 0x1f3c3f185cf0faa 0x16dc2a580e50fb2 0x264617285b08fbb)) (q (w 0x2e345e48173068d 0x25641f784b90aa2 0x1f7426b85d70f96 0x16dc2a587cf0fb2) (w 0x25622a8c7d501ca 0x1f3c3ee855107d6 0x15462db854b0fb2 0x174c2e6899b0fa9)))) (q (q (q (w 0x152c07285510fc2 0x152e14185c881cb 0x16422a8c21f0685 0x1f2e2d685b78862) (w 0x5fa3eac11f093d 0x1ff23eec033015a 0x1940c0499b858a 0x2efe19387fe9573)) (q (w 0x12825e0c31f0b85 0xf8426e4bc78762 0x2f4e23a8a5a9797 0x2f5609081250bd1) (w 0x17025ccc2bd1731 0x2f5e191833904f2 0x2f6611082250bc5 0x243618a890d1721))) (q (q (w 0x2e4609181270bcd 0x2f6e26084bd06e9 0xce25eec3c50a75 0x62a5efc30f0576) (w 0x1e525f0c221044a 0x2f8e3fa8019002a 0x130425f8bbf0ee1 0x2f961f08728977f)) (q (w 0x2f8a09ac1350615 0x109c2b04be3801e 0x109c20c44318862 0x1c06217870097cf) (w 0x2c1a31bc0cf0c6d 0xec42974b07884e 0x136c354849c97d3 0xdec3868a8e8d53))))))))) (q (q (q (q (q (q (q (q (w 0x2fae12e83068e1b 0xd225f1c7f517c5 0xd125f6c23705c6 0x8c41a34bef85ba) (w 0x2fce132830897e3 0x9a5fac5d711d1 0x9e04a81d9074a 0x1fac3ca88f7172d)) (q (w 0x9742c28562972f 0xc2c057830697ef 0x2fee08f89ba97f3 0x1d6a5fec11d02ad) (w 0x2ffe1588963090e 0x14608381d500a1 0x16aa083c1a10435 0x14c42954b899712))) (q (q (w 0x1b0636085569803 0xa52083c63b020d 0x15ac1538557138a 0x11524e2c5ab0b62) (w 0x8623eec44d0fba 0xa041334c038c76 0x16fa602c5690ac2 0xe541c14c078a6a)) (q (w 0x1044604c45708a2 0x302e20785688823 0x103c2b082810ad1 0x7f60fe89d0981b) (w 0x103c60682670ad1 0x2ffe5ff87f0981f 0xa82608c4eb0a5d 0x6dc0ca81c904da)))) (q (q (q (w 0x6944e841c99676 0xf2c2654c13835a 0x13b42ab4c158b92 0x3066125855a982f) (w 0x85c14b81dd1449 0x306e4db8896944b 0xa4260ec63b042d 0xa042e44c1f8496)) (q (w 0xd5427989d09843 0x308e119834286ab 0x30961d0839708a9 0x1a2613c21505f5) (w 0x106a034c20b0422 0x21fa20dcae90852 0xc6417d4c298356 0x68450d4c2b8486))) (q (q (w 0x160425d85229437 0x30be2768872985b 0x1ae035806d13a1 0x29fa036c4ed0ab1) (w 0x13fc2e44c318b02 0x17be2f7821c9867 0x87261ac0cd1365 0x6ac4a74c37929a)) (q (w 0x30a661487f09873 0x1d3461dc37b0c6d 0x276c26b4c3d8fee 0x276e08d877e89af) (w 0x134261fc0df14cd 0x172a620c4e9028a 0x310e18a86ed8dda 0x224c00a800f0cf5))))) (q (q (q (q (w 0x540078798988b 0x1a241e94c47901e 0x311e00c8c468d13 0x1294624c4290839) (w 0x3136219858e9897 0x643ce4c4f8b92 0x3146413800f002a 0x314e2b1895511fd)) (q (w 0x207a35cc6b90b3d 0x159262ac82906f6 0x232c5014c578162 0x316621484189407) (w 0x316e2538a4f0779 0xc1a485c90b03e9 0x26342684c5d84fa 0x1e2c23a874498bf))) (q (q (w 0x21dc23a875898c3 0x3196612852098c7 0x319e22885a90ac1 0xf42068c0d10079) (w 0xec41e943d18762 0xddc38286ae98d3 0xb940074705893a 0xe8c0284c6b85be)) (q (w 0x272c135830880a3 0x31be1f0874098db 0x31c63a1856d0e7d 0x1342639c5490b91) (w 0x13b43fb4a3b9476 0x31de104830a98eb 0x2c5a63ccc5d0689 0xdac2684b178ad6)))) (q (q (q (w 0xb941a44c7b86d2 0x315e62b8bf298fb 0x3c263fc4a518b1 0xdd2640c451155e) (w 0xc221f3c3e707da 0x320e1408a7700ca 0x2da2642c0430215 0x154a5b4c2710136)) (q (w 0x14842a94c878a36 0x322e2eb8a5a9913 0xdd221cc43915bd 0x87c4614c8d87de) (w 0x1b0636085089187 0x10745ad800d0705 0x32460f3852a991f 0x22ba649c6430bc5))) (q (q (w 0x264e4c988870ba6 0x24be520892f1045 0x2c3a520c2d5053d 0x1a4a64ac5d70562) (w 0x1d3a46fc4ed11be 0x1d3264bc81708d2 0x1f5264cc7fd08d2 0xb542d84c9b87fa)) (q (w 0x21f42318c1a993b 0x118c234875a993f 0x1d9c23288849943 0x11d43ab4ca19942) (w 0x2cc1364ca390b6 0x329e140855f194b 0x15a2654c37b0a19 0x328c4334cab87ea)))))) (q (q (q (q (q (w 0xec44544ca19942 0x25964b2891a9947 0x220a5cfcb9f0899 0x9b2656c76508ca) (w 0x32be151829f0156 0x247a658c38308a9 0x2662659c3690916 0x6434c4cb585ce)) (q (w 0xb7c4478c6b002a 0xe5c2d84c6b85ca 0xb9c1a24cb7889a 0x8e41198be29973) (w 0x32f608d87709977 0x44a65fca1709d1 0x12341708cc1817e 0x2c1e2248b069987))) (q (q (w 0x150a625c0b11895 0x57c5f7454389fe 0x2fb60b48bec998b 0x32e25d0c3591741) (w 0x643cf4cc782be 0x1a2e2e6868a8f3f 0x2e2a5bec39b16f9 0x17345cc4b8b86da)) (q (w 0x2ffe1988bfe9733 0x32da1aac17d06a9 0x444784cb78906 0x2b764d68adc91e3) (w 0x15ea203c353080d 0xd6c4ac457b89f2 0x330e0ce8cc29993 0x249252cc5cd14b1)))) (q (q (q (w 0x17445eb49258ba2 0x304e0bb8c1297af 0x202559c4f51565 0x1e7a03fc07f0016) (w 0x99462b4081833e 0x24362e8890c8f3f 0x310a5b8c5d116e1 0x11fc62f4c438ba2)) (q (w 0xdec1f083d498af 0x332e141834298bf 0x311a666c9bd0685 0x164c2b14c47901e) (w 0xb45a54ccf92aa 0x334616f83449697 0xd0a669c4ed0a15 0xf843a14cd5859a))) (q (q (w 0x1c361d8870c99af 0x336616882cd1629 0x9b6136800d036d 0x1e1266dc37b1145) (w 0x2c42b44cdd86f6 0x17dc32b82c899bf 0x16b414082a08593 0x326e64d89108caf)) (q (w 0x3c00a80190d01 0x2ed442d4ce1912e 0x21a2671c88310d6 0x227a672c8650ada) (w 0x10ac2284ce786f6 0x13e1d2804e99d3 0x2c821d2c14502e5 0x2a41844ceb8466))))) (q (q (q (q (w 0x1e863d0830899db 0x27ea4dac199136a 0x3ac1504cef8472 0x33ce1308c5299e3) (w 0x333a67ac6d70a5d 0x33e61308cf78d6a 0x13ba67dc3fd0aad 0xf942a94c4d989a)) (q (w 0x33f62608a1687cb 0x269a67fc16f0689 0x226a680c72f038e 0x340e44b88930ada) (w 0x1a04499856d1889 0x340c00780150032 0x341e03d82129a0b 0x3c00a80190309))) (q (q (w 0x774183418589f6 0x342e12b80809a13 0x199a215c42b0b21 0x15b43fe45918c32) (w 0x34362af8c808ccf 0x2aba687c40f0ac1 0x45c2f44d11881e 0x32c2f441178232)) (q (w 0x1c603881429a27 0x9844d380330541 0x6d468582a09a2b 0xe5450840338066) (w 0x345e228845712ee 0x106268cc4691769 0xe6c2d84d1b894a 0x27542ac4d1d873a)))) (q (q (q (w 0x1b1e1fe86c69a3f 0x1a2a690c44914a5 0x170254dc5cd1536 0x1ac4384849f162e) (w 0x327258bc8e90bea 0x349628e8d238f96 0x16c2693c37b0a1d 0xd22694c5ad0b6e)) (q (w 0xa4a695c2e302da 0x19c5044d2d8496 0x643a44d2f80ca 0x1d7c007875f002a) (w 0x34ce38c855a9a63 0x6400a800f0d31 0x23ac4794d35911e 0x64007818091d7))) (q (q (w 0x34e608d877c9a6f 0x1b1a69dc15711e6 0x1bac10b4d3d89da 0x18ec47a46eb8ab2) (w 0x13643cc86bf1a7f 0x743d683e1060e 0x540078d350302 0x1164040819f0032)) (q (w 0x2f242d884e30b1a 0x153460d83450b5a 0xd0c10f823d0466 0x18423ccc59513be) (w 0x16b25e4c5591382 0x25fc26c4d418b02 0x25fe1d8886a89b3 0x34e253dc37b14f5))))))) (q (q (q (q (q (q (w 0x169c2e44d398252 0xcfc2a784e89a87 0xd1c27285529a8b 0x350c2e485a91a8a) (w 0x28645e74d438f32 0x14fc0cf84ff0a7a 0x1e6416f82e51a86 0x13fc29f819f130e)) (q (w 0x1e6417282df1a86 0x32444fc82909a87 0x14fc58a49f98356 0x35163cc82e505be) (w 0x27e612584ed13f1 0x19dc4fc8307188d 0x25f433d81811a8a 0x20400c800f1a6a))) (q (q (w 0x2f8c0c2819f002a 0xa9c27f85310a7e 0x1e6417282d505be 0xf0c2118b2c9a8b) (w 0x15641c681c30a32 0x142c287852f0aba 0x13b40f389f9042e 0x19444f886c511a2)) (q (w 0x92c148864d13aa 0x311c6358b2d8356 0x19dc4be8c45060e 0x60c0c086690c92) (w 0xb545f182a70b2a 0xb7c172819f030a 0x24ec00746498f32 0x1e6417282df0c92)))) (q (q (q (w 0x24ec00a46499a8a 0xb7c1728d450c92 0x24ec00c46498f32 0xb9416f8d450c92) (w 0xb9416f8b150f32 0x29ac3f646498f32 0x11945dc46698eae 0x1fbc49dc7f10e9a)) (q (w 0x30fc3fd4b15987e 0x2df41208669162a 0x58c0a283f30612 0xb9c16a82a70996) (w 0x22e42c58ae11a86 0x17242d385530792 0x351432482330f32 0x45453d891a8cd3))) (q (q (w 0x27fc3d686771902 0x441ad801b0eaa 0xfbc109895903e2 0xb9c16a81730116) (w 0x16a445c819b1a86 0x1e642e485a70aa6 0x12e432482331a8a 0x7dc68346698cd2)) (q (w 0x13b4125881294f7 0x20524e2c9c50ab6 0x27544e288a513ae 0xa54328864d11a2) (w 0x92c4f4464d8356 0x1934408889f1a5a 0x1fbc49d87ec8c9b 0x304c14a493b8ff6))))) (q (q (q (q (w 0xd4c2f6880d1022 0x1844125824d048a 0x19360ac8a670c9a 0x271606f80cd0ead) (w 0x229440a8af110e9 0x14c49d89c50c9a 0x53c5ad821303ee 0xfcc0b983930972)) (q (w 0x53e1e48ae103f2 0x84c4ac801703ed 0x58c04583ef0996 0x154c1e48347029e) (w 0x15ac2d385a90b16 0xb9c16a82a70b92 0x8cc0cd8d430f32 0x19a40728d450c92))) (q (q (w 0xa4c4bc83008117 0x1f940f387f8829f 0x19362e9870e8c93 0x1d3c334c5d317a5) (w 0x19a43b247999016 0x1eb24bcc8831277 0x1eb600a8019001e 0x201a4f4c11d0ee5)) (q (w 0x1fb258ac74f019e 0x2f4e4e2874d019e 0x341e0d580cd0ec1 0x34b610c88ef11e5) (w 0x1eb200ec0150039 0x3c33b47ad90fa 0x350e44580150032 0x26ba622c0191889)))) (q (q (q (w 0x28c417f4d458356 0x351e1208ac09463 0x228260ecc1d0b95 0x345a6a4c7fd0356) (w 0x22c26a5c40f149e 0x22c26a6c3970742 0x2e7a1cdc3930736 0x27fc5048d4d1742)) (q (w 0x37c14a4ba1881e 0x354608d8b9c9a9f 0x28da327c64f0521 0x167447d850b0ad6) (w 0x28de46585ed0d86 0x193a6a9c25d16cd 0x92414b464f8356 0x24bc2c689949aab))) (q (q (w 0x356610f89ae9aaf 0xa846adc0c502b1 0x54403b84c89abb 0x35861c885169abf) (w 0x30626b1c2291351 0x12e43bd4c1987fa 0x16aa6b2c86910b2 0x22726b3c50109fa)) (q (w 0xf541e9837b0762 0x1fe40d5889c9ad3 0x2c3a6b5c21b11ea 0xd9c56e4d6d8566) (w 0x239a6b7c35d06b6 0x9842b24d7183e2 0x35d605584509ae7 0x128250ec1991439)))))) (q (q (q (q (q (w 0x79c6964927924e 0x2c161918b049aef 0xc22548c4711521 0x4b448d4d7984b6) (w 0x35f605084069af7 0x296a6bfc9f10a55 0x27342fa870916fe 0x4942ed4d818bea)) (q (w 0x36164ab8b1e9b07 0x14e26c3c4930b5d 0x46c3bd45398bf2 0xc542e88d849b13) (w 0xc5458f4d85903e 0x36362e885f49b17 0x13a41f3c4bd07cd 0x2a1a6c7c4c10916))) (q (q (w 0x10626c8c65b0516 0x1c3a6c9c56912aa 0x12bc3bd4d9587c2 0x59c1a34d978236) (w 0x366e0b383449b33 0x367617f892b02b5 0x365e0948d9710b1 0x367e2c282df0b5d)) (q (w 0xbf26d0c0db0bb5 0xc7c08d8da394ae 0x369e2ea8d6c9b4b 0x23626d4ca5514e1) (w 0xac458f4dab9942 0x36be17a8a809b5b 0xac45e98dad150e 0x15fa6d6c7ed0eae)))) (q (q (q (w 0x25ac4ab457f8846 0x87c587496b854e 0xd140b687569b63 0x26626d9c2a70572) (w 0x18a435f499985ba 0x5626dbc4dd1b6b 0x4942ed8db981b6 0x36445ec85f10242)) (q (w 0x364658f88bf17ea 0x36466c882a9163d 0x1e8c42e883310b6 0xc542e887d10fda) (w 0x2a926ddc869103e 0x124c3988dbd87e2 0x17445b88dad0452 0x177629885dc9b5b))) (q (q (w 0x21a46c28dad103d 0x36164038dbb0fa2 0x2dce2e5867516e5 0x142c287838d0a31) (w 0x36ee4f288609b5b 0x1f443f6886303ce 0x216c2e785cb0c76 0x218a6dfc80710d2)) (q (w 0x6ac4304dc183ce 0x360e0908d829b87 0x6a40d18dc58bc6 0xbec615821d063a) (w 0x172c2f9863b154e 0x371e62983449857 0x37266cb85cd0c29 0x219a6d0c0d51b41))))) (q (q (q (q (w 0x201c6df88691b92 0x197c4688dba9b93 0x373611987a49b97 0x2e341a0858503a6) (w 0x2f4c24982e71b0e 0x36ec31c85f102b6 0xc7c3bd81670fda 0x365c3f68dcb05fe)) (q (w 0x6a40d180b69b77 0x36ea0f2c1df03ca 0x36146df8dc91b82 0x36163e8880710d2) (w 0x365c1808dcb0fd9 0x370443287ed0496 0x201c6df8d850fa2 0x36ee66887a49b0b))) (q (q (w 0x247a376c1e70dd9 0x28642744dbf9432 0x13a42608a189b93 0x20cc2eb8d909b97) (w 0x207c42d87a310ba 0x36463e888070fda 0x15726e7c5d7163d 0x8722bfc5590afe)) (q (w 0x18ec32a88fb05e6 0x37462eb81ab0b96 0x14bc29583c30a75 0x219c6e888609ba7) (w 0x1f4442d881f1b22 0x148a6e8c8070fda 0x131425c8dd58d6a 0xccc10d44c58b02)))) (q (q (q (w 0x19542628865183e 0x175c0d585cb0c76 0x2184189877b10b6 0x201c40f8d911ba2) (w 0x13166c287d10fda 0x172c31d89d710c5 0x154410d4d918356 0x174c6c888608aa3)) (q (w 0x219c3e887ed100e 0x13146c2808b10b6 0x77e0ef8216898b 0x14ea6c8c0b304cd) (w 0x234c4e64dd18dc6 0x175443181e713ca 0x17541798c3691a7 0x23ea469c8d30356))) (q (q (w 0x17540d588d311da 0x273657f833691a7 0x207c4ab88d310c1 0x201c3f687d110ce) (w 0x1c6638c855891a7 0x18cc4948d9705fd 0x36724f2c1e7043a 0x79c4f2828f1b2e)) (q (w 0x2e724f2c7ed10c6 0x2f4c14a86530be2 0x373257fc7ed0eae 0xd144cc834705c6) (w 0x370c57f8dcd82da 0x36cc3f689e505ea 0x13143e887ed100e 0x53a4f2c8d310ce)))))))) (q (q (q (q (q (q (q (w 0x79c3f68d9717a6 0x201c6d98dcd10c6 0x219c26287d10fda 0xc020a7c9e511a6) (w 0x3592469c9291b82 0x27962da811b0252 0xc4c57fc4c30ef5 0x365e4c385aa9acb)) (q (w 0x160441a885f0926 0x79432982949b67 0x2f4c0aa8d9d0be2 0x1e8c42e88331b66) (w 0x37066b289e50fda 0x1fb4158896b0ead 0x36cc5e9496b903e 0xbf432e85ed0526))) (q (q (w 0x27946b2896b1b82 0x2bfa32ec81f0fda 0x183c0ab496b8236 0x1fb4125896b11a6) (w 0x25ae52b89f291a7 0x201c32e88d310c9 0x53c2628d850fa2 0x53e6c2814f0116)) (q (w 0x249a262c8ef0431 0x175c6c0465d8762 0x21a442d88d3862a 0x3232477c867100e) (w 0x17742a949e587d2 0x79c17d45dd8b5a 0x8ec11a87a495ff 0xbec04f8af4991b)))) (q (q (q (w 0x2b5c5b94af585fe 0x175c2fa87090bae 0x201c42d8ad7862a 0x23be40f88ef10d2) (w 0x2d9a5b9c4ed0ab9 0x2bd419c4b6784b2 0x168c212857c9acb 0x2d4429d457d8b3a)) (q (w 0x36166c4880696a3 0x17ac6c4c3c31ba1 0x14ba6d9cc910a5e 0x370e54b8dc193ee) (w 0x36246484dcd89da 0x91c2768dcd0bd6 0x19ac49489f71aca 0x17d454b82250442))) (q (q (w 0x217443086ed117e 0x175c0a782870f46 0x36263e8880703ce 0x360a6e6c8f5100d) (w 0x8740ab89b30042 0x1a4c46888e90be2 0x23446e68bd91ba3 0x1e8c42e88330d26)) (q (w 0x79c187885b0bae 0x16d46c487d1100e 0x207c477885b10c6 0x36263688dac91df) (w 0x185c4794dcd8bd6 0x30b635a8c2c9baf 0x35924fac3b113e9 0x88433585f31536))))) (q (q (q (q (w 0x17d42e581e7044a 0x21743e8886316e2 0xc542e8814f050e 0x21a440f8867100e) (w 0xc542e886309acb 0x68406282a29bb3 0x377610e8ddb82b2 0x197c33088d10be2)) (q (w 0x1474560824105f6 0x1c2419c82a70bba 0x1cc41f88d8d0cd6 0x79c6ec821f0452) (w 0x23bc0a787d110c6 0x21a46b283150ba2 0x23aa2eec807103e 0x216440f88670baa))) (q (q (w 0x13b46e0465f900e 0xec447988650c1e 0x218c0f38861185a 0x201c42c865f0fa2) (w 0x23bc25685dd11de 0x6346e545dd8bba 0x79c518465f897a 0x173c52688f28cc3)) (q (w 0x28c6571883091df 0x952616c2b30ee1 0x8a44f54b019602 0x3596685830893d7) (w 0x18162f086050255 0x2f8a6c6c1dd0bdd 0xd4c2224dc18a3a 0x17c45fa4dd9869e)))) (q (q (q (w 0x5ec04f8b009bbf 0x378660185ca9603 0xcf26f1c3c50b79 0x2b12115c2af0456) (w 0xcba6f2c0df1516 0x1646139832f8b22 0x1b0c331c37b0cc5 0x37a6020810e9bcf)) (q (w 0xf52641cc830029 0x23744d9868f087a 0x71c1a1443d91d2 0x17d433589be9bd7) (w 0x10bc1d084969bdb 0xdd224bc5af0b5a 0x234410e4def80ee 0x30fc3a64df18ca2))) (q (q (w 0x27744cd874c9be7 0x277450387509337 0x67c00a8d36940f 0x163417085ae9a6f) (w 0x37de08b86829beb 0x37e6358843b093d 0x37ee00c80150279 0x37f611a823b0101)) (q (w 0x2a1a6ffcb270f0d 0x37e652d88e91bf2 0x2fe2700c9ad1125 0x380e135801303ea) (w 0x31123d0c7a1060d 0x8a43184c459126 0x1d0415987288c63 0xcec19c82291c0b)))))) (q (q (q (q (q (w 0x35b61148d6c9c0f 0x540bfc17f053d 0x34dc1864e09801e 0x34dc1834e0b8102) (w 0x382a707c0811c1b 0x185c5b74dfb9bf6 0x384648182189c17 0x212211fc23f0b61)) (q (w 0x384e1a988371086 0x207a70ac3210bd5 0xa8a70bc85b0bae 0xa9c2d84107820e) (w 0x37e60948df89c33 0x29a270dc129150d 0x31408348b5916a 0x196a083c9b30b96))) (q (q (w 0x79c54c465b8482 0x55c17b8de09533 0xa9c1514ddf9bbe 0xbdc10c4de18342) (w 0x86c6f0833c9c3b 0x216406f87ee9bc3 0x17041e28b329c3f 0x7c41854b338b7a)) (q (w 0x388e6858ac09c43 0x4f26bdc1311af5 0x76a712c00b001a 0x6400e41db8a3a) (w 0xa04040401d801e 0x38a609487e49c4f 0x5fa704c0811c11 0x72c151417f8306)))) (q (q (q (w 0x27864f088a69c57 0x244a6efc5d71bbd 0x38be1748e2d8a3a 0x872718c60101c5) (w 0x2f62719c17902ee 0x2fc0864e359b42 0x55c17b8dd09c6f 0x2fd46ef85f117b2)) (q (w 0x1a3217bc30f0bae 0x23aa346c34f06a2 0x1040844bf58ba2 0x32a60d58ca89ba3) (w 0x377e00b801b0ced 0x19fa616cc2d0f15 0x38e600a800f0032 0x38ee23083df11b9))) (q (q (w 0x21b43d38837126d 0x72e0e5876c926f 0x1db61258c27183d 0x15842b180b31211) (w 0x38f628e8d40984f 0x275a715ce2b0221 0x38fe2e5863b0356 0x16b2720c241052d)) (q (w 0x39041834e438b0a 0x39161fc86789c83 0xed41d683df035a 0x287c5ba88df087e) (w 0x24741bd84631706 0x2dd638a86a10d26 0x13ba568c1e715a1 0x33d456c4e478ad6))))) (q (q (q (q (w 0x82469b4cf583ce 0x204c53887729c93 0x39360d58cd29c97 0x393e49e82390101) (w 0x1cca728c1dd037d 0x22c4534e539b2a 0x646c94e559152 0x23cc4094e578102)) (q (w 0x204c59c87869cb3 0x397669d88089cb7 0x364a72fc23319c1 0x2fec43b4e618102) (w 0x205c45388af0f16 0x398e08d89ba97f7 0x2062732cbfd1cb9 0x11642294e6791e6))) (q (q (w 0x67c00c8e0888a7 0x3ac4dc8cf09c13 0xd2e0b4834a9373 0x1dca734c4591371) (w 0x32f43f24e659cca 0x39ae0b48b60997b 0x21ca6f5cdeb0545 0x13b46484e599cb2)) (q (w 0xc244b8813c9cdb 0x1d64479874e9cdf 0x640c28e609ce3 0x5400787a89cc3) (w 0x2c941504e738032 0x39d60b18bf0964b 0x205a739c86f1ce5 0x39c44798e7788ea)))) (q (q (q (w 0x376c10d4e7998c6 0x1d0423a871e9bb7 0x39ee26d84dd07c2 0x39f61a1821f020d) (w 0x383649e8d0b1c19 0x22ba00ec7390039 0x1d3a73fc76908ea 0xfdc3a24e779cee)) (q (w 0x3a0e11e83429d03 0x31f25b0c16316c1 0xd22742c23702c6 0x348a743c23702c6) (w 0x6540e381d3134e 0x2ff43c64e8985a2 0x3a3652c8c449d17 0x21a44338ce50b81))) (q (q (w 0x3a4652a8bc69d1f 0x147455e4e9382ae 0x2b045648080957b 0x306c0404ac98d6a) (w 0x8c611883409d2b 0x148a1a0c08112f9 0xb543974e978862 0x3cc05484ce9d33)) (q (w 0x2a61308d150542 0x33ca626c1991899 0x3a763978e9b8d6a 0x342c18389b51a6d) (w 0x3a7e49e808b189a 0x202750cc230f49 0x3a8468785011846 0x3a8635a8ac104b2))))))) (q (q (q (q (q (q (w 0xa8c22b80371811 0x23fc1b58aa29d47 0x2a8e5848ea091ff 0x3a8626a8ca114b5) (w 0x3a8420788ff1a1d 0x23fe16a8d6f0d6a 0x2a8e67780f71546 0xd141a1823702e5)) (q (w 0x3a865e38862846f 0x4a4479860f1302 0x1322752c859100e 0x115424c8ea786d2) (w 0x3aa607782a3006e 0x29be7398a6f188d 0xb544db8c231591 0x34d41d88a6e9593))) (q (q (w 0xa8c0628c231ce6 0x2b0412c8ea9036e 0x34d2537c40b09aa 0x55a754ce731086) (w 0xeec0348115149a 0xe41b485530306 0x1442238499119e 0xe0a01cc4d508b2)) (q (w 0x1e410940519d4e 0x7dc1ba80698a82 0x1154028800b0702 0xd1c0b1807f0072) (w 0xe6119819b09aa 0x24a435b8a9317f5 0x29f2028c60f0c1a 0x39e47328e5d0252)))) (q (q (q (w 0x21e2028c0f700a2 0x319401c40799cce 0xb3414c829b1d52 0x14435a8a6f18a6) (w 0x3dc1fa84130816 0x2c247528ac91ade 0x10c455440399546 0xe435a8add06d6)) (q (w 0x2a8c7528ac91ade 0x235c73d40399612 0x15a2028c2371d0e 0x2584224807f8d6a) (w 0x7de1688193158e 0xa666538b0715ed 0x32dc025823903b5 0x3bc0fb829d0532))) (q (q (w 0x329c2d6404b85a2 0xa841518ea3039a 0x135411b8e850096 0x314028404b85a2) (w 0x37ac02582d109aa 0x3dc752803905a2 0x21e201ccaa31612 0x3182025c8190252)) (q (w 0x1262028ce7714f2 0x65467b41db86de 0x8de74c8e9c83ef 0x98415082d51d35) (w 0x2a42078b068533 0xa8435a8c9d14a6 0xb4456381cd19f2 0xe413089b5046e))))) (q (q (q (q (w 0x3a34670403981ee 0xf8439f42378f8a 0x2c8410f894e86df 0xb541ddc2a30342) (w 0x1afc31d85508863 0x68421880f71cf6 0x111e74185370546 0x219c6508a5910c9)) (q (w 0x2cc604444990d2 0x154659d82a5001a 0x29366708475046d 0x84404788db1cf5) (w 0x115421388cf0aa6 0xdc0178a0f0466 0x6dc6328a4d0052 0xa9c16684490aa2))) (q (q (w 0x14dc21884d5088e 0xa607b8b090072 0xbe40c81e71151 0x18ec10e805502ad) (w 0xe647485cb0be2 0x2ab459d80370391 0x10c622884550423 0x388a014ccef0051)) (q (w 0x111e16a89b719d6 0x2c01b84990fb9 0x1e940db836d06e6 0xa8c12b8d0b033e) (w 0x11262238ac11846 0x26d23eecb6f0615 0x65469248db84ae 0x15c33c49b585a2)))) (q (q (q (w 0xddc1eb83d50782 0x31c065815708aa 0x11b422c89b3018a 0x3dc26a8ca108e6) (w 0x11d444a87bf10a2 0x293647485f10d1e 0x29be52d8029088e 0x29341688e890685)) (q (w 0xa60148a5b14de 0x8cc2a989011785 0x33846328a4d8a7e 0x22c44b886710a6) (w 0x2040078a3494df 0x1ad45b38a4d14fb 0x29360458c6512ee 0x2a4e0a284a51c49))) (q (q (w 0x3382551ccef1d3d 0x1ad45b38c2313be 0x14dc5374ac78116 0x1ad45b38ac705a2) (w 0x2b7c5ac838a94df 0x186c1b086cd0dea 0x1b0c297852b0786 0x2a5c38a89f713aa)) (q (w 0x29bc45588bd09da 0x328422c85b513c2 0x229c44a885109aa 0xec4539438b8116) (w 0x45463183f502ae 0x1ad41848c0b0ad2 0x229c1c58aa304c2 0x11b423984751942)))))) (q (q (q (q (q (w 0x3dc26a808b14b6 0x1262014c0291612 0xe2e2288457072a 0xe564f78ce90b1d) (w 0x27be1a38a930301 0xa8415181c71a15 0x29f2537c93d0686 0x26d42234a7385a2)) (q (w 0x82405889ee9527 0x35c44738a530612 0x36140ab49ef84c2 0x1dcc08e88089547) (w 0x2b2608d8614958f 0xa8c01b80b30391 0x3ac678845508a2 0x2fee01b81b696b3))) (q (q (w 0x118c40b8b390f15 0x9b46574c619546 0x18ec6ee426d9582 0x79c47485cb0be2) (w 0x329e014874f0ec6 0x36943c14ce994da 0x9040408c470f8a 0x33a456082591846)) (q (w 0x40c1dd4cf793be 0x9b41408af7068a 0x33dc65389df1582 0x11645ac8c608777) (w 0xeec47485f114b6 0xeee6748cf7194e 0x127c1d780a3080d 0x24a44c08ad10942)))) (q (q (q (w 0x37e423584710c1e 0xebe477812911e6 0x1d8c1d788ff0eb1 0x1da416a87670eba) (w 0xa41dd82d30e9e 0x6842a843af8aaa 0x79c31d80c5043a 0x1d8c2e58dab1366)) (q (w 0x15b43a782a709aa 0x1d9c3b483af0eca 0xeec16a802905a6 0x17c425c8e70875f) (w 0x2d241d7802911d2 0xeec56487448777 0x1e2a2a8c0290e9e 0xeec04588171592))) (q (q (w 0x6844eb43af875e 0x17c431d82a31cb6 0x26cc47485cb018a 0x29e4460877c91df) (w 0x1cac1f0864c91ff 0xb4c1d7834b11de 0x25821d7c3bb0aa2 0xa8405486b51a42)) (q (w 0xb5413089a712da 0xebc01487671526 0x40c64e81f68153 0x340415081cd0692) (w 0xb4c13089a70e5e 0xeba0e6c3af0152 0xd2c63743bb9526 0xb4c0e683bb0e1e))))) (q (q (q (q (w 0x13b43b140a98152 0x31422883f50aae 0x116454b89d51366 0x1d942b68a591b56) (w 0xebc26a87611d36 0xa9c3b480a90b2a 0x2f2a054c0291cfa 0x2042fa87390d6e)) (q (w 0x2b0412b8c230696 0x33bc1d780a905a6 0x7363c18e388153 0xeee49e8c231c45) (w 0xd0c11c83af0152 0x1ce635a89ee8aa3 0x17c45b748ef8eaa 0x313c10588e90616))) (q (q (w 0xb541688d3111de 0x2a42a882cd05a6 0x201a014c3af0052 0x1e1a054c74f08ca) (w 0x2d2a1d7c77d13ea 0x7640274465881e 0x76627e8ba0809f 0x31322a8c5011905)) (q (w 0xb3c32b48ef8116 0x25860558cec8caf 0x2a424d3c3631965 0x22c4da49df8ba6) (w 0x14e627b8538936b 0x363a0f2c17b03c9 0x13dc5a84a9182ba 0x2de0bd80b69527)))) (q (q (q (w 0x348a1dbc5cf076d 0x65467c4b4b85aa 0x269e1b689a696a3 0xf4a4f5c5d513d5) (w 0xf242a94b5987c2 0x82c69b4ba18796 0x17241408ac09797 0x2d665ac872a98c3)) (q (w 0xd12637c20903e9 0x29cc5374c83859a 0x29346264a6f927a 0x24f446d8a6f0326) (w 0xa846528ea294df 0xb446198a7c94e7 0x30821cac39514e6 0x33541508a738a92))) (q (q (w 0x29bc4778395059a 0x26044ea8b22872b 0x29f667787ac94df 0x154a591cc4d11b6) (w 0x9046ae4c338a22 0x27042e586170ab2 0x21fa652c2a70e2a 0xa44418ca509da)) (q (w 0x220c2b6888111b2 0x2c92653c029110e 0x26cc4e080c50876 0x329c65082d30e2a) (w 0x221c44188850ada 0x1dfa592c02910b6 0x33c08d875b121e 0x32ce1948250994f)))))))))) (q (q (q (q (q (w 0x33a62b68b090ed1 0x1d8a676cb090e89 0x2c243b04cf79612 0x23646528cf709da) (w 0x2c243b24ca599d2 0xc2464b4ca5994a 0x55c12081150236 0x10ec2f889c10ab6)) (q (w 0x15b44d988e90e2a 0x11a43a287650ed2 0x4644e84ca5994a 0x1ac04281570446) (w 0x31c07c85fd0be2 0x23a415f82c70196 0x21743d18a591366 0x3a3a042c7311066))) (q (q (w 0x191c202855b1966 0x46c08b85e70d36 0x11bc0ab8bfd0232 0x31c2f887091382) (w 0x17d438a80850196 0x1dec43289b311d2 0x21a43d1883319ca 0x2161438ca50eae)) (q (w 0x2143b38b0910cd 0x2c940b3816f02da 0x216c584875a810b 0x46c40540f98052) (w 0x17c4150815704c2 0x1dfc4d988e9018a 0xcc407c82d3121e 0x2c5207cc0850052)))) (q (q (q (w 0x45408d89b3099e 0x23a467685f102ae 0x21407c816702da 0x31414c8aa2857f) (w 0xafc47489b30be2 0x21607c8167010a 0x202a07cc4ad0a45 0x243c3bf811b1646)) (q (w 0x26cc0ab80cf0eb6 0x216c47485f10662 0x393c4fd42998052 0xc2c1848bcb0416) (w 0x236c59b8c4f127a 0x2c544d942bf810a 0x2a8c0ab8ced0236 0xafc163c8e90be2))) (q (q (w 0x21414c816702da 0x26cc65381568533 0x294215fc8e90be2 0x32843ad859f11aa) (w 0x15ac4b682a705a6 0x194485811503ea 0x221413088e70612 0xafc40545fd90b6)) (q (w 0x21414c83310bfa 0x1ce215fc02910b6 0x7d4256813d0036 0x984473830900ca) (w 0xafc0b3816d058e 0x29e2042c0850532 0x87c5904299819e 0x21416a8e7c857f))))) (q (q (q (q (w 0xb1e1ad8560810b 0x17f645c8c830f59 0x325c4034739947e 0x243e08f878c91ab) (w 0xc1c5fc81310305 0x3a2c43c49d18616 0x21d45fe878893f7 0x34c423487a49547)) (q (w 0x122c2744b09846e 0xb345848ce09647 0x28fc45c8345054e 0x2d540428935010a) (w 0xdec4384935810a 0x2c962218bb51613 0xff47068a5d188d 0x12b42618e73039a))) (q (q (w 0x22e462280290f5a 0x28fc3d28c83147e 0x21449a8c831172 0x29760428a3e926b) (w 0x34d434988d111e9 0xb3410f8233188e 0x3a7464bc345068e 0x297649a808514ba)) (q (w 0x1d8a652cdd91065 0x3832653c86308d2 0x320c47383470412 0x1e1408f88709967) (w 0x14041b980f899d3 0x642568d9281f3 0x1ad43d680f90102 0x297464188b9147e)))) (q (q (q (w 0x21649a80850052 0x202a07cc11d02a5 0x2ec20a9c80708c6 0x21407249358012) (w 0x2ec666d863694bb 0x1da423488690ed2 0x118c4344ced90d2 0x7dc5604cf7910e)) (q (w 0x7de35a826119e6 0x33ce1ab836715b5 0x9b2594c3771651 0x2f1a657ccaf038e) (w 0x2c643ea4cf9823e 0x196632c813305fa 0xbf258cce7d01c9 0x87c6bb4d218236))) (w 0xd23868e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,810742502202146832),(18,15975195640698585022471),(19,70427603630808318149271692),(20,869295341987176495),(21,109412682498185),(23,1135009369000632363),(25,68915671629080378624761991),(28,70371898605579),(30,3122240455364105195389349438561857214248787978),(34,7822338328240803946633),(37,1135026965348057115),(39,128103306305670),(40,708176662734945064782347837462),(44,15384917846937680576523),(52,923334692245422237),(53,16616688715103144019930474951534026758),(54,13651113095330943262770),(56,5760867886269935744369492626636810),(60,1288168046524317820),(63,16309174450),(64,1026919683100868776),(66,9150548936995348938799),(69,16980582593),(82,12080865429),(84,7896044216647773003834),(91,2028404386284037923462673126735878),(97,116560246309013),(104,25577393810342749760629556947743772732714110763015),(114,46),(124,188572351307798),(125,873791246241448070),(126,9150454355355659141272),(131,828762945340440623),(139,15089733908563463725062),(151,707150362641645626),(153,3383643),(154,120409073991837),(157,107214867234971),(167,117660227911766),(169,8265105217604838694970),(191,7158165463545855164550),(192,873792345753075846),(193,873796743799586950),(194,124806650757288),(197,14905419600110310195234),(198,1026944424327389378),(199,873793445264703622),(200,873797843311214726),(207,107214464712872),(216,247603725700719154157431570448),(217,10847144912192706764806),(219,11275657350),(223,1089973926376145066),(228,8929061901821495361670),(229,1368201),(230,810742502202245148),(236,1094502817254269082),(237,9150593986187239162008),(239,11142099159290017587238),(242,247607957310063223079140941863),(246,4722884453457749278807),(247,10994736881380184383498),(249,12483657899),(250,11544125578),(251,1135043461848195255),(254,16616688737389691836617105506075492358),(264,8929174500610688868502),(277,11806492703664235683857),(280,869295894763405457),(283,623996742129682639735615062072),(287,75264192533143951865381008),(296,11289668611578937106450),(297,11289920813158069854226),(298,11289920815357093109778),(307,837769598330101906),(308,1089973376620331187),(309,1089971177462849682),(310,8929061902373466046632),(317,517250467903357363642553964614383215116354),(332,1288077326143430681),(351,136902151168049),(355,134156727894211),(356,2028399433919380983149711151349784),(357,614054529363309102598229131288),(379,247617326743464694981815820322),(380,14563647585),(407,2515266397298923014271456770277404),(416,626472924476817994559859818664),(421,106115221364881),(426,29922832695026112912244742),(432,14794739153262386675778),(439,1089950282312065105),(444,133605763907630),(449,13423403142),(450,14362927238),(453,74961665925842512922214550),(458,76473708765675175514923158),(461,1094495120404390089),(466,1008894837620146320),(471,109415830158160997132918812),(473,247615514018863101733507317766),(475,68727262158908),(476,12175328519691929477130),(477,9334921798841802350760),(478,13691871370),(488,1504261105521393734),(498,1062977070509433008),(499,8412728722439699406993),(507,19193847833),(511,7181393949),(514,12470404365078758055954),(515,282280555275775397087943393298),(520,986406525961658502),(523,1089990970954121427),(524,981902380739747986),(525,73148092724470733335576715),(526,1089990970819895442),(533,1135041812513841332),(536,8929197027404918743190),(538,1008869545362612320),(540,59822521210096064536819649945113616456),(542,70375254450256),(547,1121502422638190760),(548,4543737652597209624804435369836630),(551,118761685803158),(553,968389381894357081),(562,1094495120403849351),(573,8412692696941886718105),(581,8412728726838417309849),(582,9187505488733100589209),(587,9187577550176100221080),(603,1026941124987076765),(610,157783140196394),(614,138553499271324),(615,133603213631642),(619,11437958663447668777010),(620,184174707933264),(623,1585320401054597185),(631,16980541613),(651,1621353597059530792),(652,1621361843598065704),(656,136355079848104),(657,9003105606939157643476),(667,1237120),(668,32947139636544433371283490),(669,1639378441399271468),(673,16913375404),(677,139104060121269),(680,1103484724587069579),(701,297140974714950986839901093940),(702,7627107077052457967525339045756980),(703,921139219441970303187357696050),(711,1117027414004367540),(712,2515266397298923009767857142906908),(713,1135043461982617780),(729,1121523865061097589),(731,1135041812513890484),(741,3539072),(748,14757976291497346859072),(749,14351864145614343323654),(750,117660630597718),(751,14499438098204019736582),(752,14647012050793696149510),(753,14315123789751604543522),(754,2312442300355490579888528234397714),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,3449143),(759,25841342136342),(760,3514655),(761,3547451),(762,3383424),(763,14499591230488700059682),(764,14647165183078376472610),(766,8265010640366551171168),(769,3547417),(770,1825580289944514897476308764278790),(771,3350811),(772,3416349),(773,3514653),(774,3383583),(778,1048602),(779,3547423),(780,14794739135668052885538),(781,14499591248083033849922),(782,3186983),(783,3186987),(784,3318099),(785,1139547611231617208),(786,14942313105852063088706),(788,3547162),(789,3350823),(790,3350835),(792,4722659249833927589905),(795,48384350666777),(797,3547439),(799,15090724729621026455581),(801,3186995),(804,837769589873303595),(805,3383607),(806,8120967248),(807,31131906138138427236147242),(810,3547447),(811,1121523862846480534),(812,1022612225890248079824574980122),(813,806214706070511642),(814,3948013092329243361306),(815,9187505493130475733149),(816,3947873480190300905498),(817,13208332681419566800943),(819,9150404784419448447030),(820,8120967193),(824,176474837868582),(826,3547457),(827,80273610948710),(828,2028448957264014187361744988487686),(829,1089951383434608754),(830,12433555911827564068930),(831,702641815480746012),(832,1116972981198831736),(833,15052993570294320398402),(835,3383631),(836,23287431242),(837,1711436585998639164),(838,548890),(839,3514703),(841,3473536),(842,3187027),(844,80273610948714),(846,3383639),(848,3449175),(850,3514711),(852,4722803382067185467466),(853,157786026164253),(856,3514715),(858,227),(860,4722911482202741735480),(861,3514721),(862,136355885244595),(864,35063091988392191936053318),(865,3449191),(866,3481959),(867,34760565385583355289624663),(873,2973999),(874,35063092006408789468790858),(875,2974043),(876,2974031),(879,972895725602824283),(882,11806479192865622130736),(883,5369282586),(884,576523980329639965),(885,287236849347309189185243791398),(886,4722848401019082522671),(888,4280162592939940921418),(893,8389402704),(895,4722803380417380696086),(896,8412728727938801402050),(898,109407514542154),(899,576529476142694429),(901,70377133670460),(902,4243233078744281972823),(903,8590729296),(904,14563672161),(905,56630687957017),(906,3440768),(907,2744448),(908,576524531696156722),(909,136905573990609),(910,11585118278274758623261),(914,837771247530205330),(915,183625623232582),(919,1094477526137757864),(924,1008912431685304416),(932,684627416971264024),(950,6369444173129812637842476311650351),(951,1026944424797151426),(967,819738705199775883),(968,118761685926016),(970,819735405792378934),(972,1008908581313912890),(974,864771402066083904),(975,134156727574675),(976,12550815916),(978,963869287847886934),(980,981864992377716826),(982,1008905284121591904),(984,8707908152266621132961),(986,123709622329528),(988,16309305557),(990,11806492703664504242205),(992,23287521309),(994,1135006073687965820),(996,1008926176990273692),(997,76171514204269013099806900),(998,13208413748962376736809),(1002,1558295504352665629),(1003,19193847863),(1005,1139536065151508674),(1006,19194667178),(1057,70375925571666),(1112,1094495120471548102),(1113,125358889902274),(1114,1292601816894603293),(1115,21542158358),(1116,12953428128),(1117,2941231),(1118,1117015863091576921),(1119,70373106745392),(1120,157236270161942),(1121,1950155954020950072),(1122,2941215),(1123,1292603466162044976),(1124,6899658808099068403799),(1125,3449209),(1126,1008908577555570715),(1127,9150593986187708997784),(1128,3481903),(1129,563016480384884795),(1130,9150548933144977547322),(1131,2891798),(1132,576527280542253112),(1133,12550856885),(1134,70375254458448),(1135,4722884455657577693222),(1136,4722911475605067718681),(1137,11142297321521979711530),(1138,1360189895024697371),(1139,133603213631658),(1140,3506304),(1141,8590680123),(1142,2547840),(1143,139104462839981),(1144,8412683683694915035271),(1145,19193880635),(1146,1360145915297792047),(1147,8965991420966902775942),(1148,282280554095039643588122443794),(1149,11437526296992653131814),(1150,116007067541595),(1151,1288149350664855574),(1152,118211527385238),(1153,2482202),(1154,20335517874),(1155,19193585689),(1156,837771247731761298),(1157,139104596877450),(1158,4611978784841981575194),(1159,9297861642867312123931),(1160,864759304619245632),(1161,1121523864993988761),(1162,1121523865665077401),(1163,9334921798841869369497),(1164,136905573990601),(1165,963850593868234838),(1166,3481935),(1167,123709555286176),(1168,1008911879848861720),(1169,576514083986292758),(1170,563013729458290744),(1171,3357640720776872411162),(1172,3416379),(1173,2580767),(1174,1008911882130563130),(1175,138553499058305),(1176,1008926176184377434),(1177,1134987379708313724),(1178,1338782651207984607975840436797446),(1179,539769061058762446553242501160),(1180,1139536065151434946),(1181,1089954680828477537),(1182,2072805),(1183,1445686270402904086),(1184,1544765462205054998),(1185,1292563883072208918),(1186,2810143),(1187,396364600662245398),(1188,2547999),(1189,1292563332980850710),(1190,2482304),(1191,70371965788198),(1192,238047489024038),(1193,188569465774118),(1194,133605831123122),(1195,9150548936445525671993),(1196,1139536064748781762),(1197,9150593984536427307062),(1198,3416445),(1199,1121530462063755417),(1200,12550594707),(1201,9150593972441799458873),(1202,6752183951195412414550),(1203,14315123807345938333762),(1204,7121285487298574753916),(1205,517946946456313882),(1206,869297544769192109),(1207,16309330098),(1208,12550815883),(1209,986407080079573139),(1210,1008926173768187931),(1211,14430003350),(1212,1089994265327509618),(1213,18136064257745605194104854),(1214,1139547611231699122),(1215,1008926170479853643),(1216,3416411),(1217,2842967),(1218,136352327803005),(1219,9335174025712655671490),(1220,9335174021313803600056),(1221,1117010363989803073),(1222,1139547611231748312),(1223,2744607),(1224,1121523865061171369),(1225,138555109933185),(1226,136354475802753),(1227,1117015865105063990),(1228,123708011618457),(1229,1116992773347090489),(1230,1089990963436904531),(1231,1134992872366907451),(1232,68723839205405),(1233,837755299443515453),(1234,8929061886975671803965),(1235,123708548317337),(1236,576496490189815830),(1237,136354475286630),(1238,16309330130),(1239,26391433494550),(1240,102265051201563),(1241,1048598),(1242,1121529361075724457),(1243,16711983288),(1244,534855084556336815274632355976),(1245,94905289007684416478355482),(1246,1116994424628682904),(1247,11806492703664302841873),(1248,3449203),(1249,981884780365078567),(1250,117657945169943),(1251,12550750259),(1252,138554371571884),(1253,102816753819802),(1254,576496490458316848),(1255,9298280542513307254996),(1256,873801143456866438),(1257,2170465435547780508135207559380998),(1258,3416435),(1259,1360145915297783846),(1260,13651153631026661179442),(1261,1008892084880891931),(1262,1116976274834137143),(1263,193522167455817),(1264,136351925076011),(1265,972895730502123655),(1266,1026937277300359313),(1267,1418704259755442236),(1268,837755298705260571),(1269,11806461178466844139537),(1270,1116999922856960055),(1271,73450582343714482213544109),(1272,3481963),(1273,11585073225236054728730),(1274,13355929156955450859567),(1275,3416427),(1276,284758853980834193189330411567),(1277,1288168046524072060),(1278,13355960682153647882282),(1279,14698438810),(1280,13355960682703672369243),(1281,15533261962349013303352),(1282,102816283836459),(1283,1116998270905163831),(1284,1094495120404332698),(1285,1013428127752528022),(1286,7084252354570109820987),(1287,118211594215559),(1288,1026940025743933634),(1289,118211594494102),(1290,1103501219409182857),(1291,8412728726839155589314),(1292,9187505493132019597506),(1293,100615380688935),(1294,1116998273120706712),(1295,183625354764368),(1296,1026944424797077698),(1297,113643749955257344492765209),(1298,6288294749438710112992674367979542),(1299,105560834596928),(1300,7084382990303170535576),(1301,136904768684149),(1302,7084382990303103352984),(1303,233649442512938),(1304,1135012665723912256),(1305,824256599552082054),(1306,100617260548230),(1307,69955552220664109067963232467118645286),(1308,1094477526070509718),(1309,76170628652458287555674268),(1310,136905573728361),(1311,106115154387104),(1312,1121502422369714342),(1313,1094495120471548054),(1314,70375925571613),(1315,133605831172309),(1316,136905573990569),(1317,923334690366144648),(1318,626471110534627685467914829974),(1319,120410617782426),(1320,157236001456153),(1321,1094498968359362743),(1322,2842911),(1323,2580506),(1324,563016481593032760),(1325,8590729304),(1326,1117010368285565056),(1327,12550840498),(1328,563003285842837578),(1329,1292566082363932698),(1330,1121520016703504534),(1331,30790016974870),(1332,1441220604597829661),(1333,30790016974873),(1334,106115221397657),(1335,1032480683002443316612723073106),(1336,190222692999197),(1337,139100369084593),(1338,481939042305982506),(1339,134702725243050),(1340,157234122432534),(1341,584369360622481359912893022346),(1342,8265010640367356575840),(1343,1099011914909311159),(1344,576491542320398358),(1345,194069171617862),(1346,8590540870),(1347,8590147606),(1348,5369315350),(1349,1292563883072307222),(1350,517963990832963606),(1351,12618090917005437370455),(1352,8412728714190879137937),(1353,37480722140563735033741346),(1354,869295894494970001),(1355,3408000),(1356,4722848401019082498074),(1357,68727597850684),(1358,842273746773524627),(1359,576517383058546710),(1360,70377133736044),(1361,1288162548965933170),(1362,1013428677374058641),(1363,576493191252230170),(1364,972895731106513090),(1365,1950127362490695709),(1366,14161469587),(1367,118761685926023),(1368,1121530462130856089),(1369,2454431560583041301546289728946210),(1370,1049444827861950624),(1371,12953395360),(1372,873792346357121158),(1373,968389382028935257),(1374,136903694672041),(1375,9298276040561604878514),(1376,101167352135848),(1377,1540287703315832914),(1378,157236001693722),(1379,981886983817609243),(1380,8590417949),(1381,1396163716999209010),(1382,9187491976835109552322),(1383,75264598406563314047271062),(1384,11585037213481465954351),(1385,1121496923670519958),(1386,972895731106103367),(1387,1121465033202081851),(1388,190221619118139),(1389,614085967264501865862003212471),(1390,9298276039463033012434),(1391,891425031574011810672575840326),(1392,139104933011692),(1393,8389402712),(1394,70375254392906),(1395,70375254343697),(1396,986403780672577675),(1397,8302003224201265742018),(1398,123709354016928),(1399,128106058088617),(1400,58829979475990),(1401,190221619183645),(1402,52174511276858908223245567086349860904),(1403,1121530462130938039),(1404,1121531013027602608),(1405,8043622687134687838346),(1406,14161502355),(1407,11585037196439035723823),(1408,282270278373146871828672757766),(1409,15090724729621026455562),(1410,123617277192009961460531234),(1411,119861331779735),(1412,119852807938119),(1413,1089988771796639931),(1414,12953321529),(1415,70373106712624),(1416,32989308600346),(1417,1396214294534086678),(1418,963872585039691799),(1419,73448811159008440851333146),(1420,106115221610624),(1421,3547158),(1422,828762948696940713),(1423,70373106745400),(1424,136902151168176),(1425,68917073689727917956006041),(1426,12618554794363924963350),(1427,8590680093),(1428,118761684787223),(1429,1121529912375042229),(1430,19940752678828459972228400124432670767),(1431,66526292623385),(1432,1878064824006230098),(1433,63140926257732843958019143356415279170),(1434,34760602292582301121052759),(1435,1269888),(1436,19193618461),(1437,8929061901822569136274),(1438,15975443367817631907869),(1439,96723253146716106056540189),(1440,118761685434451),(1441,114857140314786375599095865),(1442,1666447872617250931),(1443,3039579),(1444,106115154288793),(1445,76171514204269011489185972),(1446,901329760961706433388141428779),(1447,1139536063473664157),(1448,9298276039460415529129),(1449,1612398074985767010),(1450,136902151168160),(1451,576529479901274220),(1452,12323262789940018757690),(1453,8929206035155875692742),(1454,916140918998382802898674155635),(1455,111612980838539),(1456,12953297041),(1457,576524531696156754),(1458,1139544311555875029),(1459,1139544311555612853),(1460,1378133375638200343),(1461,9003105606933116969051),(1462,916177787583101432530488442964),(1463,2343067),(1464,68723839295536),(1465,13651108587333000773682),(1466,174244678769698794867704280008054574276642),(1467,576523981403414615),(1468,1540287703315832854),(1469,1540347076943732806),(1470,1089990971021205705),(1471,114852675792889121090273337),(1472,118761684885527),(1473,183625354764362),(1474,9187505488733838868674),(1475,1121502421899804825),(1476,9298280542513307353304),(1477,1135044011537137865),(1478,1121523865061171353),(1479,11806492736650255753272),(1480,14942272563556993163270),(1481,4722888963655520280658),(1482,235852157083722),(1483,601707171482019217629267410998),(1484,1441220608355999797),(1485,1062977069368320145),(1486,157233853972505),(1487,1049457474863251650),(1488,15570935984),(1489,76473745596115128784969922),(1490,1950160347168391206),(1491,1094493471136735379),(1492,8590729289),(1493,1121529913046376658),(1494,23286988822),(1495,6107578394),(1496,1134975281724579865),(1497,1089990971155439762),(1498,12618090910408166268950),(1499,8965991420965225054342),(1500,517963990832963609),(1501,16617053857906804222975521130776256530),(1502,1139547609419415733),(1503,8301958171152829882422),(1504,14020102025498287628317),(1505,9335115476167445512386),(1506,139104932954293),(1507,190222692999194),(1508,1292596872448065586),(1509,1067478468093370536),(1510,76473745596118426715701408),(1511,1139547610829095128),(1512,139104530301109),(1513,117659959230487),(1514,15089733922307694616582),(1515,1711543788650373173),(1516,117269494144196338226946082),(1517,1026944423521960093),(1518,1639378441399312428),(1519,11806492703664504217625),(1520,122105197422654854925770786),(1521,819754099772031030),(1522,819734303528853558),(1523,981904030141407378),(1524,1630361895557619754),(1525,133603213615274),(1526,106114214731921),(1527,106115020095641),(1528,106114483224721),(1529,133603213394067),(1530,68725584175163),(1531,1121529913046163637),(1532,12550750355),(1533,13356040359),(1534,19193880605),(1535,67707852753721205614714937),(1536,1630433364417462314),(1537,238047489024042),(1538,8966135548799832473746),(1539,114852675792886373519163437),(1540,118211594076294),(1541,1094498968963571890),(1542,1094498968963571893),(1543,73450582456316567458594962),(1544,1630427866859126826),(1545,2089335797133173826439968242941962),(1546,9335151502766045298844),(1547,13651113095330943262802),(1548,111829918476942290041921591),(1549,15369437304),(1550,576487143736950822),(1551,11437499272096421175334),(1552,139104060088499),(1553,12953518253),(1554,128107534688406),(1555,9003105606937009922230),(1556,1008906378531954727),(1557,21270183481367067735327128900281384994),(1558,9150404801458388541468),(1559,981847947598389338),(1560,9335174031210079281335),(1561,129756332163177),(1562,8590385177),(1563,70371898638374),(1564,576517380843634735),(1565,56630755123225),(1566,819738700971434038),(1567,47832514355250),(1568,623989789920938291659305222299),(1569,562985691509047338),(1570,1089970077414260850),(1571,837768498281513018),(1572,133055538421906),(1573,16242073755),(1574,139104865894573),(1575,1139547061408858292),(1576,864790096045736000),(1577,9298276039463032791218),(1578,117660629655616),(1579,5050921700294358184761058471280796),(1580,119861130453138),(1581,120410617364618),(1582,102816753819818),(1583,1504258906900848657),(1584,9335115451976444715176),(1585,9150566928848098377817),(1586,1117020815122301078),(1587,75264598406562216347639958),(1588,183625623232592),(1589,1121502422503882858),(1590,8929066406522781909138),(1591,11879669898),(1592,9298248963432396005392),(1593,16980541617),(1594,819718361281486902),(1595,102816216883354),(1596,869297544567799968),(1597,138553096478876),(1598,1121502421899878560),(1599,117661905412242),(1600,7969961829223346929810),(1601,106115154485408),(1602,65289410570967669760229521),(1603,1121526063547621552),(1604,9150648024434629542056),(1605,6510280769),(1606,963869288183242838),(1607,73148055839996933675049160),(1608,13355929156955920621615),(1609,11326751249810657181730),(1610,436884901674221593),(1611,58337533809452379156774959),(1612,9150404799260976144438),(1613,7018189129319507144295165100253213),(1614,1121523865061171383),(1615,1031447472318914647),(1616,1117015867252736089),(1617,138546787344459),(1618,188030850195478),(1619,963853891262038105),(1620,13208337187767973240879),(1621,133605830836307),(1622,8929233021562488823895),(1623,8929061902373466046641),(1624,972895730435014790),(1625,76473524077542662844252320),(1626,136904298733721),(1627,1121514518809747640),(1628,136902150979737),(1629,869294795721678902),(1630,837769596718465051),(1631,68917073721255315042222240),(1632,65288783476248604570755208),(1633,616555801939071663091001532552),(1634,106115020071065),(1635,136902150955161),(1636,1139536064748871880),(1637,134703127896240),(1638,9150454355355390812312),(1639,9298276039463032750258),(1640,136902151151776),(1641,13208386729564038815782),(1642,106115154485424),(1643,1134986279256858705),(1644,869296445190406190),(1645,138546787311687),(1646,85767746019356),(1647,1094498966211616915),(1648,1116991675178483832),(1649,846824135148410040490903928854),(1650,9298249001915302977622),(1651,133048558084167),(1652,981870487519322139),(1653,136902151168173),(1654,1135024764043100281),(1655,12953510057),(1656,968375087236792473),(1657,74961665925841412739850423),(1658,3948044634570071957551),(1659,9298167937122211668057),(1660,1558304301049667613),(1661,13651113095330339184727),(1662,8412728726839155507357),(1663,123708011643025),(1664,1094477526137757873),(1665,1135043461781430389),(1666,76171477310752275358351477),(1667,684577383084515351),(1668,12550815787),(1669,8412557571359201657000),(1670,606664069463339737252917084306),(1671,1099011914909573335),(1672,1094495120471548039),(1673,123615100178949695544115210),(1674,1094477526137757831),(1675,1026938926634991766),(1676,103367622207080622914215958),(1677,963886882651070610),(1678,136903225057464),(1679,1878064824006230066),(1680,1414163272303001629),(1681,7121163847222245679151),(1683,1612345298024849446),(1684,9298280542513306992820),(1685,1013416030842986649),(1686,409860004905345066),(1687,1094495120404078731),(1688,810742502202212376),(1689,576524531696025650),(1690,98967590600810),(1691,1026919682631098536),(1692,119857236893723),(1693,157244793782331),(1694,4243233079294843117655),(1695,1950117466483327023),(1696,1139547611231748280),(1697,98967590600806),(1698,463901001410535446),(1699,101167352053811),(1700,1116992771199459367),(1701,8966144560948835467414),(1702,1094502817254269129),(1703,1396163716999208998),(1704,1288061932712206361),(1705,1139544311555645621),(1706,11437247068317056942099),(1707,1103505066894467201),(1708,97309933486102),(1709,2343063),(1710,157242512302258),(1711,5111721883152100106344667381137553),(1712,1621353597059670056),(1713,4722659247634904170513),(1714,8412557571358731862170),(1715,16711983320),(1716,183624549458000),(1717,1360187146983833647),(1718,4722911454162376318993),(1719,138555110088899),(1721,1099011913835569335),(1722,972895731106341011),(1723,481935191867523119),(1724,102816485163155),(1725,7896048723000072126550),(1726,282280555275775397087943393307),(1727,1914089222441812010),(1728,4722929499350030098492),(1729,14351864159359312551942),(1731,1121530462734844057),(1732,123323642009937538569273382),(1733,576529476142719032),(1734,94011398602774),(1736,950361788171845811),(1738,8590729233),(1739,76473745668177671162101954),(1740,123708011577501),(1741,123708011643037),(1742,270248416054034454),(1743,1121529912375124149),(1744,14351864157160289263626),(1745,32989308665882),(1747,66524816007216),(1748,157787099979805),(1750,108816532174561988472799270),(1751,38687876996188294187540502),(1752,97315369525304),(1753,4036603678768488501333539082732380446903304226),(1754,2891802),(1755,70375254392858),(1756,19193585671),(1757,75263528346763511171645526),(1758,123709554892945),(1759,75264044999730357515862176),(1760,9187527987488173162550),(1761,576519582752784426),(1762,2028404386283927211470834052063238),(1763,76171477315281165162528928),(1764,75264044999732556740444320),(1765,75264044999732556069077149),(1766,59485386955573298366970991795922845730),(1767,53330676514872),(1768,55616823422429918951276689),(1769,110025605586145804856688682),(1770,1099011914372661460),(1771,29058883643),(1773,11143121551181348208687),(1775,13087326310),(1776,792372905794208221733037932591),(1777,14020102025498824679501),(1778,391843957598208026),(1779,15532622434706970304559),(1780,65288783422201560281809041),(1782,576496490189807633),(1783,68916594038347704447410317),(1784,170977212579878),(1785,6715299437806151417880),(1786,1139547609419391129),(1787,2028448957264014187361745726824454),(1788,576514084724990011),(1789,68916815340722098231640220),(1790,1026919683100909713),(1791,85770497769563),(1792,15369650290),(1793,8929066404873380454572),(1794,9150404794861318774800),(1795,792356585258722914493996171311),(1796,8412544060560386654376),(1797,3547291),(1798,9334894775044746346664),(1799,1026923531458674856),(1800,26391433527322),(1801,14630780995),(1802,1012665177679282903948303024157),(1803,1008923977161121878),(1804,136904768684089),(1805,70374851567638),(1806,11142108172536653406235),(1807,981902378725490711),(1808,102815948292235),(1810,119857237680263),(1811,1103507265045233832),(1812,837769592356388891),(1813,65288783485260751829147798),(1814,1121514517064655001),(1815,136903627448473),(1816,118477903405421912725274630),(1817,20267261987),(1818,16616688747294119177346791548467208202),(1819,65288783476248604570755222),(1821,70375254450249),(1822,1139547611231355049),(1823,4722848424658582560815),(1824,11437823592292419944470),(1825,1121529913448792245),(1826,156546505898354161178027518096747805097990),(1827,16979959925),(1828,1026919682966642856),(1829,1558347736121303098),(1830,108203104088588605979025455),(1832,1089973926376144939),(1833,981863892194697306),(1834,106111194562666),(1835,601707776203323071159241900200),(1836,157244794028138),(1839,9150454354255946252408),(1840,73450656238788712510881960),(1841,11585118287070851620893),(1842,1288149352678916154),(1844,532378296750379157181982376025),(1845,12953264273),(1846,109412029912708484048576559),(1847,981887535050621074),(1849,981883686357368922),(1850,106114483200145),(1851,9150422813660022513722),(1853,12987624804171660656737),(1855,9298275989428407902297),(1856,1288115265536188444),(1861,1288168042363060315),(1863,940910601334199779887436972092),(1864,157787099979802),(1865,7181393946),(1866,6789212565475876470904),(1867,9003105606939157668054),(1872,1558363124921974810),(1873,968389380955103382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576532,get4 s2576532 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576532 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a5a0c4591681 0x347a3f1c7e30052 0x2a5c120856d09da 0x33c443f88831102) (w 0x3940b9802905a6 0x2d7268fca5d0fc6 0x2d762b68a5908b2 0x10245e5818d0aa5)) (q (w 0x224c5518a0b0616 0x4544bb8c6516ba 0xcfc4d98157018a 0x2c6415382cd05a2) (w 0x2a5c4ea88e90be2 0x942551ca5d1a3e 0xfd42ae8b630ae2 0x4642f38a0b0c8e))) (q (q (w 0x55c06280990196 0x22b43b484ed1366 0x215445488a30f1a 0x17c44ea8aa30f86) (w 0x347c0b688e9152e 0x2a8e52e82f1050e 0x45422482a716b9 0x27544d98157018a)) (q (w 0x220c4748a970be2 0x1f8c67780e50052 0x10dc551816702be 0x11643c8444994ba) (w 0x9046ae82a714b2 0x27542ab855907ea 0x2a5c2b684ed0be2 0x21fc441888111d2)))) (q (q (q (w 0x5bc3f180e50052 0x2aa2224ca5d0892 0x13b45b1891f07ea 0x31146828d4308b2) (w 0xb3411b819f1a6a 0x1ce411bc345054e 0x28fc45c80e50052 0x2aca224ca5d0892)) (q (w 0x29642ce875b08de 0x91c6ae82a705a6 0x156429783c30482 0x13b40f38c910a6a) (w 0x1eac44188810ada 0x202c3f1887f1076 0x17c42fa86fd0052 0x2a5c4ea89f711d2))) (q (q (w 0x314218473981ca 0x17c452c845902b2 0x398c452443191d2 0x10c43f1c789102a) (w 0x172c2f98b19054e 0x10c639c816701ca 0x10c440c8b390f19 0x23a42f8873902ce)) (q (w 0x17f2218c44914ba 0x2972224ca3f0052 0x112445c8a3f046e 0x94211bc43101ca) (w 0x13b42ae8b630ae6 0x191c50588a707ea 0x32c08d81190bce 0x26cc0ab80c5018e))))) (q (q (q (q (w 0x23a454b85f113aa 0x59c0b6878b0ece 0x21443df8a5d050e 0x10c60148885115e) (w 0x28fc45c8c8319c1 0x22843f088ab0862 0x34ec7324237846e 0x23a4224c5f10863)) (q (w 0x103c3dc8adc8bfb 0x7dc52e86b50bfa 0x352c4354739846e 0x3140ab88f3022a) (w 0x21f447489b30be2 0xa439c81671016 0x297411b81f701ca 0x282e51f8c968e73))) (q (q (w 0x8dc0fb80e50e72 0x189c00181b2846f 0xe0bd85f711f2 0xc27984f71921) (w 0x87410082730376 0x79c47a8ad105fe 0x383416683ba8007 0x27ba1ddccef189a)) (q (w 0x15a403281f506b6 0x98447386b50612 0x2b021ddc2370776 0x9045684627963a) (w 0x338423187ac8e73 0x3e468c49ef8f4a 0x29760a9881681f3 0xddc2ae8a1b0a1d)))) (q (q (q (w 0x286e228845507ea 0x14dc1ca8cef1499 0xa411b808510fa 0x59c2fe408581ca) (w 0x2141dd8237095a 0x2161dd80e51416 0xe561b1835b19e5 0x25ca1ddc4ed1435)) (q (w 0x28cc51c45fd81da 0x3b451a497384c2 0x28d2551c25f1417 0x15b40758451168a) (w 0x2c66418882d103e 0x2c624b2c0eb12c9 0xeea58cc46308b2 0xc5440a43bb81d6))) (q (q (w 0x2c762cc856d0672 0x28ce12f8a331539 0x359254ec2d71bd1 0x1d625a2c30b03e2) (w 0x21c25aec745164e 0x602632c785164e 0x325e185830904be 0x256416b80471371)) (q (w 0x2a740ba4047968a 0x17720bac2d71c56 0x2a7622c846308a2 0x14606280eb00a1) (w 0x3ac73b88c118c5 0x12e40284cf3818a 0x347e47485f11a33 0x1d2212fc25f0611)))))) (q (q (q (q (q (w 0x3dc177474992ca 0x1d240bf80fb0322 0x1e2a0bfc437072a 0x2d0424f42ef8972) (w 0x31447486b114b6 0x109c6584395950e 0x136a20ec41d06d6 0x1aec40f842788c6)) (q (w 0x25960ee8c008e93 0x2eea5a0c6bb09b5 0x2a842ac8403078a 0x33dc672832314de) (w 0x1c544e08a971d1e 0x217441985f50e12 0x25946274a6f90ca 0x25965a2830b032a))) (q (q (w 0x259467b8a6f0df5 0x217c432886309da 0x118c235847110c2 0x2a5c4fb874914b6) (w 0xbc426a828711d2 0x2423a4c4cf010a 0x2dd40724a6f82ba 0x1e9c436883710e6)) (q (w 0x2164267887510e2 0xeec3c447498e92 0x116423a811d16ba 0x1b0c4e08a5b072a) (w 0x1d2438a8c651bfe 0xeee2768964872b 0x20a4416882b1062 0xa9c0834965904e)))) (q (q (q (w 0x2c62083c2291bda 0x11d44b287510b6a 0x13b429b8a1a92cb 0x116438a89c10d86) (w 0x1c3c2b68b3296bb 0x2d7444688491152 0x11c423585f50e12 0xeee49e83ba96bb)) (q (w 0xeec39e8a6f0ec5 0x95c62785470a92 0xc2c184805b00c2 0x11d454b89f716ba) (w 0x312422843bb820e 0x4c3b28a6f81d6 0xeec53788bc96bb 0x116423a896516ba))) (q (q (w 0x2a5c4e089f714b6 0x135404280e50e2a 0xe561ca87490026 0xeee23a8b190ea1) (w 0x25ca4b2c041011d 0x30221cac3950a6e 0x26cc0628a1b1766 0x21cc276887110ea)) (q (w 0x270436188750026 0x1d241ca88710e2a 0x2a8c0bf4395899e 0x19dc1fe8b7282ff) (w 0x20d4425884f0482 0x5fc64b83090036 0x1c544e0808509aa 0x1ea23a4c4cf072a))))) (q (q (q (q (w 0xe563a4839504be 0x1d265da8ce70885 0x1e220ec41d1811 0x118c52d40798be2) (w 0x2a8e0428a6f8bba 0x23cc58cc8431025 0x2a8c6798a9d07ea 0x2141ca88e90be2)) (q (w 0x1e44744aa394b6 0x16645f0833c80f3 0x1c3c1e08b330c4a 0x1c243358b9914c2) (w 0x1666238846b0bea 0x288a556caad1811 0x2dfc19c4a23858a 0x17d4384866b062a))) (q (q (w 0x21cc17b86ec96bb 0x2144108a350482 0x33cc3d3886d106e 0x39447485f114b6) (w 0x2a8c0428a6f1012 0x4c20d4395872a 0x2e4c4154a6f80ce 0x3ac22883f51052)) (q (w 0x118c23a881f0ea2 0x20c42b68a5b08b2 0xc2a551c085105a 0x2dce4ff8c9714de) (w 0x25e44b2c23b12c9 0x39fa5bacc450e7e 0x27646828c7112ca 0xf640838b750ab6)))) (q (q (q (w 0x95c25383f50e1e 0x19c02d80610482 0x1354185830903e2 0x2a8c52d87151382) (w 0x3945b9817f072a 0x16e1ca84d5010a 0x13b43b180eb02e9 0x9040618d0b0aba)) (q (w 0x11641848c4d127a 0x26e2061c7151382 0x2d144ac82d70086 0x1354449897906de) (w 0x11c45e41078972 0x1c3c08380c31116 0x129c1fa84290972 0x11644ff84d5010a))) (q (q (w 0x2dcc0bf8b5f08ea 0xe5426a808514b6 0xeec52d404780b6 0x72202dc7151382) (w 0x305c40940c3818a 0x170418a8811102a 0x165c5a94107963a 0x13b40758b6308aa)) (q (w 0x228c45688a90ed2 0x116425383f5020e 0x1b0c2fa87090cd6 0x20520bac7151382) (w 0x19ac083417f96ba 0x1c544e085f50e12 0xbc4fe88a8820f 0x39da16bc8a3115a))))))) (q (q (q (q (q (q (w 0x2a740758a9b062a 0xb5c0bf810707ea 0x2a5c4fb81750752 0x21423185dd08ea) (w 0x11c02d80e514b6 0x72202dc085072a 0x41e22c85fd1a3e 0x118c2ee8d191539)) (q (w 0x118c08385dc82eb 0x16c023808514b6 0x12cc56e4047872a 0x103c22880510d6a) (w 0x116423185f10bba 0x11c2678a5b11d2 0x5d2028c085072a 0x17c423185dd081e))) (q (q (w 0x14426788e914b6 0x11e0428395008e 0x11628f8045074d 0x11a028c1fb11f1) (w 0x230c35f4047966e 0x2004736882c80b7 0x239a083c82b1052 0x2bc66f417580ca)) (q (w 0x5fe2178aa8815f 0x2fa216bc4110bb9 0x1004722439589da 0xeac22d89668777) (w 0x176c5c181ed1c76 0x219c4d980d701ba 0x14c44a88510f7e 0x2284474868f1156)))) (q (q (q (w 0xeac6ad841c8757 0x1a0447485f110ee 0x23cc40b43ab808e 0x106c1d48b828803) (w 0x13b4453441b90ce 0xfd4120855d08eb 0x5640628c09146a 0x17c445586810836)) (q (w 0x1c544e088e90d1e 0xfe42ad441b9142 0xf043418279048e 0x10f471d8b030596) (w 0x21443df80cf1706 0x1c544e0868f112a 0x9e647485f102b2 0x17c420d80c302b1))) (q (q (w 0x30e1d5804711d2 0x2bd2165c2411955 0x22fc0e0822113c2 0x172c2f982f71b9e) (w 0x1f8444a88510f7e 0x30c26788170aaa 0x11c042882f050e 0x26cc0628a328187)) (q (w 0x17c420083ab8186 0xfe6023887711d2 0x704110827905ad 0x373c45f80c5024a) (w 0x205c17b89b302ae 0xa1c47485f10756 0x20bc44a88510f7e 0x22843f080c3010a))))) (q (q (q (q (w 0x9e61fc80471156 0x22844338b9511d1 0xb5c0768d4a85af 0xfe420a84a70752) (w 0x30c023889704f2 0xde01b84548187 0x9e613184130ad1 0xe9a16bc0ed0821)) (q (w 0x11fc6b340498092 0xd6c1ab844c85ef 0xfe61cb83828757 0x3202200c4ed0d81) (w 0x11fc1d544118202 0x106e1198d36882b 0x584080862318f5 0x34600080d0887b))) (q (q (w 0x16ac153856b1249 0x28b42b1451f8b62 0x26da2cbc5af1492 0x17f60ce819705d6) (w 0x3012205c40b1599 0x1b061ae835b0036 0x21e245eca070fcd 0x21e2461c8a9178e)) (q (w 0x35143f3490f921e 0x23cc43949259052 0x243433581e70c1a 0x1ea2486c5d10676) (w 0x314077869915e2 0x1fd4066875e92cb 0x27f6094849e92f3 0x28ce4608a2d94aa)))) (q (q (q (w 0x4a41d88689178d 0xf640c6886f111e 0x34d46bb8e72953b 0x2272551c239043e) (w 0x249a578c7f91872 0x1dc258ec11f063e 0x23863c5874511c2 0x2c5a58ec3b11639)) (q (w 0x24ac69d4b178cb6 0x1aca4ddcd391376 0xfd424f8b459bae 0x2d4e63d81291552) (w 0x2d4c43989bb0ef9 0x185c4fd49bb81ca 0x21e44878bc70d66 0x2b624ddc9bb1152))) (q (q (w 0x27ee1d888f314aa 0x4a418a82291219 0x24364fd882b0e7a 0x79c18a85d10c61) (w 0x243443988210e66 0x1d0c1148d2c8c63 0x18c443c8831005e 0x13a4072816702ca)) (q (w 0x26ec25e82f1153a 0xda41b584c8897b 0x2436421873c8c63 0x2aa24ddc23918f9) (w 0x335c1e94a9d91fa 0x4a418a8b1696a7 0x2d7e0d58c3696bb 0xf6c1ef8bd70af5)))))) (q (q (q (q (q (w 0x1c3c33a895d084a 0x172c54b83b715c6 0x15ee1f08db6876f 0x2dce25e892f11d5) (w 0x2a5c6e7895d1685 0x8ec11a8e7296eb 0x36045ba887696ff 0x2dcc4358821062a)) (q (w 0x2f1a5b9c4bd125e 0x2d160948881168a 0x2d12516ca2d11e5 0x2dd625e88eb0b9e) (w 0x26ec45c8cd10f59 0x2e5671f87ee9727 0x21cc438808501ca 0x154c5c380269777))) (q (q (w 0xf2c1e4823d02c6 0x2e1e7298027879a 0x2eec35a87b90992 0x21ac2e7886b099a) (w 0x2dce25e8b7316ea 0x24bc03cc2f100f1 0x1e25bacb73097a 0x12f45b980799326)) (q (w 0x13240138b529777 0x1abc35a891d0f72 0x133445488c30762 0x2dd45dd8879110e) (w 0x12f45b988790252 0xc7c08f8b16897b 0x2dce1f684e8962f 0x2dd60ce84fb199d)))) (q (q (q (w 0xa525ddc41304cd 0x101a600c2b7034e 0x305e21083db07be 0x33c2632c0ab0e49) (w 0x1ce42b14c7185b6 0x33d435984eb0be6 0x1ce609483b1178e 0x15842b182df1775)) (q (w 0x1dc25ddcaf70b5e 0x2c5c3ba4c7d819a 0x11fc4c28b5d130a 0x20841628d8a96bb) (w 0x12045ae88770eb2 0x2d7625e847f130a 0x26b41fa8843111d 0x2d7467e886f192f))) (q (q (w 0x2d7625e847f130a 0x104c2e6808504cd 0x6744d6889716ea 0x1e1c29a83ae84cf) (w 0x15dc2ba8ab301ca 0x27dc37e82b90b3e 0x1ddc3a2877111c2 0x17d43c587850ed6)) (q (w 0xebe0428b17152e 0x27843c58b1d114d 0xebe17883af0b9a 0x144c49b853510e5) (w 0x168c2bb85750a2a 0x1bf415c8bc10b82 0x2a5c2fa87ef12ba 0x21c42e6831f010a))))) (q (q (q (q (w 0xebc43b87590efa 0x99c67e8a17077e 0xbc423f848116ba 0x21aa133c4bd08b2) (w 0x319c75143af94b6 0x15d65a2886a8a27 0x15de64480410129 0x12f413382f90ae9)) (q (w 0x19bc501865884cf 0x175416283390cd6 0x243c3c68879133e 0x13ac1208dc685f3) (w 0x394017852f0602 0x27c4454890f05e2 0xec435986af0be6 0x243c43c88a91186))) (q (q (w 0x22bc3b482f91062 0x11fc24084e319fa 0x99c44d84bd08b2 0x13ae47e8adc85f3) (w 0x196645485a38d6a 0x221c22c8c8b1061 0x1dde25e82f904ce 0x1e617c826700f1)) (q (w 0x9c66b84d916a5 0x116443c88a90762 0x221c264877700f2 0x10bc13382f9099a) (w 0x1f543c34079897a 0x99e54b89811086 0xfd422880c511fd 0x99e47485f104ce)))) (q (q (q (w 0xbe647485f11a75 0xbe21f6c3ed1549 0x197217cc0790986 0x229c4f0811f0626) (w 0x12f617885d50f16 0x136643b85d51041 0x12f44798e911055 0xe061c088f08cbb)) (q (w 0xbe426c81290cb9 0x322a17cc0790986 0x1976410886b18c6 0x1dde4408cf90efd) (w 0x79c08f8313124d 0x2386440877f12fe 0x2a62133c99504cd 0x20843be88730626))) (q (q (w 0x26540728d3904ce 0x25fc56c426785f2 0x2ac2b448f19102 0x1e42479c451180a) (w 0x2a5c4c089fd07ea 0x15f23c8c2f9132a 0xce4188830f1566 0x44407587ee91fb)) (q (w 0x10c47e82a70566 0x1ccc37b887102ba 0x11ac1ed83e10c4a 0x1c3c33a86fd18c6) (w 0x15542e585f514b6 0x1e9c43688370b6a 0x21bc5a7838710ee 0x1e43c8882110d6)))))))) (q (q (q (q (q (q (q (w 0x99e13382f9132a 0x1ea217cc94302a9 0xda43e446f780e6 0x1ea607789e28f23) (w 0x10f42b1829b0b2d 0xe7461286b5179a 0x16ac6b386231272 0x2d9460a439d8b02)) (q (w 0x99c1ce85810d6a 0x104c392443d80f2 0x309435a8b9f0ac6 0x188c178843d169e) (w 0x99c2c085ab1ace 0x359c4c3426780f2 0x1ce4435443d8b56 0x1ce472a45979102))) (q (q (w 0x165c2e988770ba6 0x39640f383008e4b 0x127c35986170be6 0xc0239cc2f10252) (w 0x79c69c8d3b1256 0x9041fa873910e6 0x39435a85630ac2 0x1f260f38a748e73)) (q (w 0x158247ec0ab01e1 0x2e5443848ff8d6a 0x23a435889fd10e6 0x165c3928029121f) (w 0xfd426185b501ca 0x1ce403c826711fe 0x322457785528b2f 0x1eb42e98ce08e73)))) (q (q (q (w 0x1ce41198aa291ff 0x16242e385011786 0x99c03c80e50b2e 0x6ac06685ee93c7) (w 0x1fbc3ac81e71407 0xfd4516887310e2 0x247c0b686b511e6 0x99c07289e30f22)) (q (w 0x1bc0a04aa585e2 0x23e423780b5126e 0x6ec18b83010b42 0x367430489291196) (w 0x183c30885ef1c22 0x1d640ac81e71a72 0x21dc439877d0e66 0x2e7c1fa8a2d10da))) (q (q (w 0x308c2a982a70a22 0x259400a81f90466 0x1e440c6891f02de 0x31407589e3070e) (w 0xa1c5d38cef149a 0x99c2aa80e5154a 0x171c2c385010ad6 0x5603c85970b12)) (q (w 0x2202037c6b511e5 0x3940f389e10ba6 0x174c43540b585e2 0x26044fe814190ee) (w 0x6ac05a821d0c66 0x39448789ab132e 0x130c178806f07ea 0x154a237c079002a))))) (q (q (q (q (w 0xe4c04085a18466 0x18262268569173e 0x18241fa8a330281 0x1ad46778a4d018a) (w 0x130c5a7846f010a 0x14042e38589002a 0x5603c82670b2e 0x2e72237c16f16e5)) (q (w 0x165e3f8875b0252 0x2eea304c5d30051 0x99c00a85810d6a 0x24e200ac07905e2) (w 0x2384411426788fa 0x23ce4ca871091c3 0x24f413380e511c2 0x26541d78079002a))) (q (q (w 0x5422c893d04ce 0x79c60843af80f2 0xfd42b580e50ac2 0x2a5c42188d913ee) (w 0x1d6c162888112fe 0x21f4442882308f6 0x2654263801508b2 0x238603c83af0986)) (q (w 0x1e447084c311e5 0x1972470c3af002a 0x131c470886f08f6 0x5403c83af0986) (w 0x99c4c08776875f 0xcf232ecc97152e 0x8cc64447779336 0x27d454981b90f5a)))) (q (q (q (w 0x1abc60a89f10b12 0x249c5e3831b062e 0x25fc1df83cb023e 0x1e44265877f016a) (w 0x22cc13387ab1102 0x16d4072865d127a 0x1e41d78015085e 0x23c452a85968cbb)) (q (w 0x238629f85a08b2f 0x1ad46778b670f59 0xe8447084c30b2e 0x21f423d83751166) (w 0x10bc32e84c3098e 0x165e03c83af002a 0x19762cb87110029 0x1ce42c482391cbd))) (q (q (w 0xebc32e85d3182a 0xf2c1e4879100f2 0x135400a842f0996 0x2a8c2a9465d8b2e) (w 0x1c4439285c70b12 0x126446783a111c2 0x135400a842f0b6a 0xebc03c80e50b2e)) (q (w 0x1e449e84c708f6 0x1c421d7c0150cba 0x99c43b886b0ba6 0x1e400a83af10de) (w 0x16042178c14875f 0x541d7847f00f2 0x165c49e8b4e8b2f 0x541d7848300f2)))))) (q (q (q (q (q (w 0x24a418982fc802b 0x29e41a2860f103a 0x25dc27180c50536 0xd9c265867f0756) (w 0x6c008801706ca 0x1e641c81290482 0xd9c6b784150991 0x130c56d43af86ca)) (q (w 0x158403c83af0b02 0xd5c1b386c10ad2 0x541ae836306b6 0x27ac3fc401585e2) (w 0x210c453873d1056 0x31f43a2407981ca 0x127c08e89b30b2f 0x20c232eca971302))) (q (q (w 0x1c464c288af0baa 0x1c963888a9d1025 0x233e53f8261157d 0x2aa435a83f50cba) (w 0x5463d87250e22 0x6ac421889c8cbb 0x1c964cd8bbf0522 0x90439288431055)) (q (w 0x195424f81150612 0x1c9654b85cb1302 0x204c478c3ff0ee5 0x243e522877491e7) (w 0x19d403c49279056 0x1ad41fa88cf0b96 0x19740b588f31552 0x1c4463d80151476)))) (q (q (q (w 0x10a45544079899a 0x204a03ccc7b00f2 0xce22d1c7110b46 0x172c33a89271336) (w 0xfd41bc88cf0e4a 0x13442d186b515ba 0x5403c842f0902 0x1e638884cd18f6)) (q (w 0x1e344548da91d15 0x47442187868b47 0x197654b8981093e 0x1c962e582b31555) (w 0x25ca49bc42915d5 0x1fba01bca39006e 0x1ad449b88cf0e4a 0x202443c871118f6))) (q (q (w 0x20843be8877002a 0x2bca03cc4cd00f2 0x17343c587258f82 0x154a3e0c5a30cba) (w 0x26ba4b2cc89156a 0xfd43e04985819a 0x31ec35a893715ba 0x30d43ac47c1899a)) (q (w 0x30e410f8c891a56 0x173411b87ef06f2 0xf24438887910ee 0x1f0449b84d10796) (w 0x1e663d84cd00f2 0x1c242e0856b167d 0x127435981330cea 0x20041d885d1064e))))) (q (q (q (q (w 0x202440988190ee6 0x1f0654e88a8846f 0x24de56683f50cb9 0x29a40b582b10eb1) (w 0x17d4114866b0e66 0x20843f78327117e 0x28ec49b88790efa 0x24de1bc847f0816)) (q (w 0x278e08a8bad093d 0x2dfc525804f0aa5 0x5c409e805f13c6 0xc2401b80c501de) (w 0xf2c49b826118e2 0x104c11b8bf709a2 0x63435a8acd07ea 0x11fc2058a3b1ace))) (q (q (w 0x31ec2668079002a 0x17e393882a809f 0x168c2e887250ee9 0x1744410423787ea) (w 0x13c11b872790f2 0x1e42668c7b159a 0x1dcc3558e64809f 0x147422342379012)) (q (w 0x2bcc3c346ab993a 0x56249bc49d0762 0x1acc30b8bfd0b2e 0xa9c6114597926e) (w 0x17b428e82951ce6 0x56410f86110aa6 0x1d640d580cd135e 0x1aac2cb88710fde)))) (q (q (q (w 0x5b41bc823717ee 0x2b3435a83f5009e 0x6342688a3b0796 0x359c63d80150816) (w 0x13e03c84cd08fe 0x384203cc1750279 0x1ca211bc775023a 0x32021bcc73b0356)) (q (w 0x48c5e3440b9aea 0xfd456a44cd880e 0x165e1d8884307ae 0x1664203c46b080d) (w 0x165c3db888d114e 0x17c406281570246 0x11641c783db123a 0x1a4c47489b31c26))) (q (q (w 0x155421b8a5b0e1e 0x1cc03a81f48b33 0xf4c60b84da8d57 0x260448e86b7093a) (w 0x278e30786130c1a 0x114422a83f50e09 0x19409681808e0b 0x22024fec8e7099e)) (q (w 0x37b44864a2d9086 0x11541bb805f1336 0x247407289b3018a 0x5840b287110d26) (w 0x325c5ed8cfd123e 0xfd458c804f119e 0x1c4435a87b915ba 0x1664415490d802a))))))) (q (q (q (q (q (q (w 0x1c4451686591086 0x39435a8add07ea 0x166635a87b9121a 0x1c1415380c51ac5) (w 0x146c0b285b10e56 0x11fc5ed818d1b96 0xc8c5ec4659901e 0x1e5c61c8da1076e)) (q (w 0x20642e88803101a 0xede4098e93024e 0x144c22c83f50d51 0x3141db87e50e0a) (w 0x3a4c09189e302b2 0xec42e886591016 0x2064400881101ca 0x155421b8813101a))) (q (q (w 0x1ad43dc804f002a 0xc221dbc5990b2a 0x5842678bf31a1a 0x146c48f8c410b56) (w 0x11fc6b38bdb031a 0x90426b45138982 0x2aa42b485ed17fe 0x1fc451683f50e2a)) (q (w 0x196635a882310fe 0x1fe457880571c69 0x127c4d987b7111a 0x2f5c1fa884314c2) (w 0x19ac22c87c11552 0x296c709898112ba 0x20aa354ca970bea 0x296c35484590dbe)))) (q (q (q (w 0x18c4072892f0cb2 0x13c2cc83b70a26 0x2b3a32cc6b50f72 0x3bc4fe46a9960e) (w 0x98452986a9006e 0x13c2cc83b70cb2 0x81c64940378d6a 0x2a842e082550a2a)) (q (w 0x333c2b5826f0b3a 0xa54120809b0ac6 0x257437e85ed11f6 0x17d438a82b30356) (w 0x1f4c46787ef152e 0x21b43dc855510ee 0x208440488790f4e 0x18121dbc72710e2))) (q (q (w 0x26cc0ab80d501b6 0x6ac47485f10072 0xe63d38837027e 0x169c18382090aa5) (w 0x1aa455e8e730e5e 0x1fbc1308a5314fe 0xf241e587d30072 0xedc5fb85130992)) (q (w 0xdc40488710e4e 0x13c00a86b50f72 0x1ad43dc84ea806f 0x204c40c88170b9a) (w 0x12042744039802a 0x153c629827d05da 0x59c1a383450472 0x2344472849e876f))))) (q (q (q (q (w 0x39454b86931302 0xf241e58739043e 0xedc31889930992 0x7dc3dc8add07ea) (w 0x13c01b80390d6a 0x59c0c684e88073 0x1c5c5ac44eb88fe 0x202c26485cf004e)) (q (w 0x204c40c83b109d6 0x30d43ad454f901e 0x165c39e45998fe2 0x26cc22c83e1018a) (w 0x24742cc8a5b0e1e 0x363418545978d26 0x1d6c0a281ab019a 0x331c5c9887f0fe2))) (q (q (w 0xf4c4c789068b33 0x1ffc66b87690762 0x165c2cc85cf1152 0x13240138cc701ca) (w 0x1ad43dc854f0a26 0xdc0278039002a 0x9c6778446804f 0xe435a87b90a9e)) (q (w 0x9e01b804f002a 0xf2c39c821f1871 0xedc31884c90792 0x1ee43e981f70fde) (w 0x21dc2e686b510e2 0x54013880910f2 0x2e1a01cc04f006e 0x13ac43584c90b9e)))) (q (q (q (w 0x21e401c86b50f72 0x13c01b802710de 0x4b40c08306804f 0xde5db813111ee) (w 0x302201cc15f05d9 0x59c48f404f81e2 0xacc51b412d97b6 0x5fe214817e8263)) (q (w 0x2a040fbcd070521 0x35ca1dbc7150bda 0x1d62264c4290866 0x173c014451394d6) (w 0x1acc30b8e648a9f 0x204c1fa83b1093a 0x99c261880900de 0x1be00a8027101e))) (q (q (w 0x137426d83db080d 0x1ac44ef8bc70142 0x210c2fa88e90d6e 0x202c4068437102e) (w 0x2daa050c92d1026 0x2842c088130d6a 0x20240138555125a 0x1dca050c01500de)) (q (w 0x174c4098809148a 0x54037880b102e 0x2b9c5b0872a880f 0x202c40b85d3080e) (w 0x202440983b100de 0x28404580a1002a 0x2e1448c406f804e 0x175464b40a1969e)))))) (q (q (q (q (q (w 0x101e4378897104e 0x27aa2cbcded0e75 0xeda2ccc2290ce2 0xb2e35a865d0596) (w 0x154c10f89050435 0x144412085630b8e 0x6ac2f6813111f6 0xb2c1f685970e2a)) (q (w 0xb2e15986b501ca 0x1cca1dbc94302b1 0x3343ac83ed0b32 0xb2c43881ab076e) (w 0x2082165c0e50566 0xffc4534597924e 0x18c643b85998f16 0x12ec0c685970596))) (q (q (w 0x1bc20382671272 0xffc41542cb804e 0x17542cc44078eea 0xb2c2ccc4d9080e) (w 0x19662ea8a448597 0x1ff43b887f90fce 0x2c4a165c2cb0fde 0x345c2b48655018a)) (q (w 0x197642183f50b96 0x1aa63c58a45114d 0x220236fc40b0ad1 0x4c23e0c77f148a) (w 0xfd455d47d39866 0xcf2467c84314b6 0xacc0d586718ce2 0x1fc446787f891cb)))) (q (q (q (w 0x1f4c30849058fde 0x6ac4728bfd043e 0x1f044678787113a 0xc844e946a98d52) (w 0x19bc31a8339043a 0x3542a985110262 0xedc10f822501b6 0x21c415981ab11ca)) (q (w 0x21b43be887310ee 0x384c48285970d52 0xf243c8899501ca 0x1ad45b284cb0796) (w 0xeda098c2cb004e 0xacc33842cb819a 0x25403980368b2f 0x1d8c0ae80430702))) (q (q (w 0x314066873d1202 0x165c1db821f0452 0xacc072889d0356 0xe0437b8094806f) (w 0x1d640ae80430826 0x33439989011a2e 0xedc10f8229018a 0x197443881ab0b2e)) (q (w 0x265426382b3006e 0x9c49e8b4f0986 0x154a01bc0e50d6a 0x15a45cf85c71bfa) (w 0xf6422c87410ac2 0x1c3c52d8ae707ea 0x229c44283b11086 0x130c4ca803710ee))))) (q (q (q (q (w 0x1ad46a98131127a 0x133201bc06f004e 0x296c4c083db08d6 0x1fe44218a970c9a) (w 0x1fbc3fe87f30fe2 0x26542aa8437006e 0x24f45a783870986 0x345a01bc0270262)) (q (w 0x20ac42183f50a6e 0x20844ca84c7104e 0x9c09880370986 0x4c6165875a806f) (w 0xb2a266ca2d10d5 0x165e44e87630356 0x1ce411c82331c1d 0x354c26583c90796))) (q (q (w 0x24f449c86b502fe 0x1bc01b864d804e 0x19be71283088cbb 0x165c22583b10e09) (w 0xd0c0ea82a7074e 0x158c2a285490102 0x354c49e85c909de 0xffc3fc41d58d6a)) (q (w 0x1ad436f81d50ee2 0xa9c28987ee8897 0x17242a483430896 0x104c73782410abe) (w 0x247c072816d0dbe 0xda450b836b031a 0x19743c8893d0d6a 0x112e013803700de)))) (q (q (q (w 0xf520fbc1f714cd 0x195434381f717ca 0x133473d86bf0d6e 0x265c0ea85128cbb) (w 0xa9c22a83770cba 0x1524005834301e2 0x157c2e4890b0a8e 0x90435a86df07ea)) (q (w 0x296c26641d581ca 0x4c42e98766899b 0x26ac4cb81ab14d6 0x13c15383f5099a) (w 0x7d411c800b0686 0x22cc1d088e10102 0x2d3c07281d508b2 0xc2c5f98163127a))) (q (q (w 0x3f40a283090482 0x112c26186b51aa6 0x13e013803700de 0xd1c48b820913a1) (w 0x13c0af8a6d0702 0x24f422584c7169e 0xde013806f006e 0xe72027c2390835)) (q (w 0x5fc60a406f88fe 0x9c01b85810263 0x6141a041d58f22 0xdc03781d4830b) (w 0x9c01b808b004e 0x131c49e80a083ab 0x9c01b858103aa 0x204c32c8816806f))))))))) (q (q (q (q (q (q (q (q (w 0x5440488010ee6 0x7563d480468143 0x17540ea84850f31 0x2d3c40588171002) (w 0x5440780a10986 0x2ae2050c037004e 0x99c26788e70f52 0x9e453f85011272)) (q (w 0xec4344849c83ab 0x9e403c84ce8683 0x5d426740798d6a 0xdc03c80a082eb) (w 0x7d41c08a1c80f3 0x24f40ba8d1506ea 0x1e426389fd11ce 0xdc01380a10992))) (q (q (w 0x202c26188f080f3 0x204c40b80850ba6 0x1e401380151012 0x1ad40ea40a1806e) (w 0x7543c8864c83ab 0x1e401b80a1004e 0x7540a28cb283ab 0xdc130830919de)) (q (w 0x1e601380790142 0x1bc2c087910261 0x25f2037c02700f2 0x16ac61286b50536) (w 0x131c5a78b850c46 0x1e42c0803700de 0x1be00a880f004e 0x2b82050c6b51861)))) (q (q (q (w 0x1bc57b8b850796 0x1e42c080a1101e 0xde00a8027006e 0x2a0446c80c508a5) (w 0xd5c40e89ed0baa 0x5c00d8a530f2a 0x15ac2b482410022 0x214c1ae835b0ac2)) (q (w 0x120427180fc80df 0x12640828a6c80f3 0xeac4bb80790996 0x1bc1b2836706c6) (w 0x354c52985610b02 0xd741ad8805075e 0x323a00ac015006e 0xde00a8aa902fe))) (q (q (w 0x1be2e7808b1159 0x251a03cc11d05f1 0x288401b40a1819e 0xb7c45c8c44820b) (w 0x2642098c9bb068a 0x46c52b41458a3a 0x7563c488150fc6 0x3341a182a7076d)) (q (w 0x227c22387fb0356 0x1f2c0a242798fbe 0x22c0ca851d05ca 0x6ac6ac8278873b) (w 0x1fec06687df113e 0x32d43b2839d088e 0x4c40b381d484f3 0x22c45687df04f2))))) (q (q (q (q (w 0x7563ed8bcc8263 0x20544d2811f0cc1 0x2a4c29442798f12 0xc8428381a507ba) (w 0xcd410d83d707a6 0x19d431d891d13e2 0x4545e386b30d5e 0x8d439f82790616)) (q (w 0x73c62281f90412 0xa0c2e38553043e 0x26242d583b1054e 0x139428d88750f12) (w 0x24e425684c309c6 0x1f7c44f88a50f76 0x20b42e888ad03aa 0x4c6449884f0262))) (q (q (w 0x207a0eac35d058d 0x17f213cc8690ba2 0x1f9a141c4ff0f62 0x1102163c7ff0ba2) (w 0x17443b443359282 0x1744414435d8ea2 0x96474a43af9146 0x226c2e8882684b3)) (q (w 0x215c2e8881c8837 0x6ac4a984428883 0x15042d0444b81a6 0x174462a863688a7) (w 0x148c2c28e56890b 0xb1c16d835c8993 0x154a266c0df019e 0xc7c57f45079452)))) (q (q (q (w 0x20c441587751002 0x168c2e884068a27 0x110420d8bdb0e4e 0x151e2e888a88a83) (w 0x24741eb805f0762 0xebc1bd83f70c26 0x150463d816106ba 0x150613c872709d2)) (q (w 0x168639385d10b45 0x189c68082410a25 0x112c34882c70be6 0x154c10f85a100be) (w 0x3941bd85a50b52 0x9e439386b50a46 0x124c1ae83af08b2 0x4c4244848f17b6))) (q (q (w 0x11042a08a190796 0x110409880270836 0x6342c1871a804f 0x1104098802709c2) (w 0x226433e40278836 0x174422f83c107c6 0x32941eb83d50106 0xd740b885130886)) (q (w 0xb6c49486a1123a 0xb1c30786110c26 0x13341bd8c3f02b2 0x9042af845104f2) (w 0x2514222405f854e 0x13341bd815907c7 0x15a460583f504f2 0x1ad41d780e500be)))))) (q (q (q (q (q (w 0x30fc228886880bf 0xc1c16382410abe 0x106c5e584cd91ce 0x154c10484cc8a27) (w 0x154a266c7c50a26 0x144e0c981cf0a86 0xb1c61f8451103d 0xc1c47382410abe)) (q (w 0xb1a2a0c209058f 0x31442a085531796 0x106c02f84cd0ba2 0x16c415385ab0b0a) (w 0x9e41bd844480bf 0x1a842b48c0b07ea 0x56417586110536 0x16c402f80c50202))) (q (q (w 0x12202fc5ab0b0a 0x144c02f4049870a 0x247c2d886b5075e 0xe1c24783eb0a36) (w 0x106c01384af1442 0x9e09884d50882 0x160425d84ad1ba9 0x17c23f843c80bf)) (q (w 0x1b7a02fc58103aa 0x13ac62b840f0d6a 0xdac1b483631ace 0xb1e28d8c9d171a) (w 0x62c0d28227135d 0x117c1e083290c4a 0x28437385c51706 0x1e4c4ae891d06f6)))) (q (q (q (w 0x1ca43b887ff0fe6 0x299c30786130fda 0x1fda113c1590d1a 0x1d5a175c861187e) (w 0xbac11383859be6 0x15a42538241022a 0xc7c408422797a6 0x336c2e2837b0f0a)) (q (w 0x18444ae86a1088a 0xc1c0a781590c1e 0xef411383f50abe 0x2f2c4e4800b03f2) (w 0x2f4c2a980490a62 0x11bc19f80e50d6a 0x5146b384af123e 0x2e341f5838706d2))) (q (q (w 0x16ac2c2856b193a 0xb1c28d85b1054e 0x126098805f004e 0x3984113c1671171) (w 0x5146b3804918f6 0xb1c28d85ab0b0a 0x126098805f004e 0x111c5cb82a7187d)) (q (w 0x4ec00b80111846 0x20d40cf85690482 0x28844ff835b0756 0x367c0a28d67095e) (w 0xef64798808858f 0x13441e48af908a5 0x148c2648233044e 0x1ad43dc82c7002a))))) (q (q (q (q (w 0x9c6b381450092 0xd12024c13100be 0x1ad429182278b52 0x1224098805f004e) (w 0xb1e02484e308fe 0x123c380822703a9 0x34c19a422789c6 0xb541fa82411976)) (q (w 0x1d7c2b18553054e 0x13fc4db89ad10be 0x89c0ce850109fa 0x124c27082c70d6a) (w 0x9c024845908fe 0x112a024c13100be 0x154c1bd87f5043e 0x222c42f875f1696))) (q (q (w 0x22c0ce84fd09fe 0x22e4668819e844f 0x138c27082270e02 0xe7422c847f091e) (w 0x3940248555196a 0x142446283f6833f 0x377c1bd84ed044f 0xeac41a884b0eaa)) (q (w 0x2e2c51085110022 0x32d40cf8d671712 0x67e02485550116 0x27fa163c54d0685) (w 0xdec225413b8276 0x6c3aa8ddf0f2a 0x324219ac011002e 0x24a44fb82fb0b72)))) (q (q (q (w 0x13b40f388f50c66 0x2b04140826c887b 0xbaa225c2d515ee 0xbae3fb88110496) (w 0x114e1d88d6910c5 0x117e4388a1f10b1 0x21c442c8ca90fdd 0x1dec538886288df)) (q (w 0x2ff2244c93707fa 0x1dec403871d1256 0x112a247c86910b2 0x112e67780490aaa) (w 0x1fbc22584591649 0x184449486a113e6 0xa6418f80cf0c1e 0x22c3be88790eb2))) (q (q (w 0x59c0b680491a72 0x23044f444c9833e 0x2bcc3c244cd82aa 0x1114275c3fd06f6) (w 0x183c30889810d42 0x59c02483fd099a 0x67c2648808899b 0x90459e86b28993)) (q (w 0x1d143b482a115e6 0x2f4c58a80cf05aa 0x13241fe84cd018a 0x1240b68167086e) (w 0x90424744c98116 0x59c0a782d50542 0x1336264819f0116 0x2e2c2a0c3ab006d))))))) (q (q (q (q (q (q (w 0xf522a1c47f0116 0x150c266455f923a 0x13360248555033e 0x15540cf80ad1891) (w 0xe0a266c4cd0092 0x22c557844d1716 0x53a2a1c0490aaa 0x112e26485430896)) (q (w 0x123c16a8cef1a8d 0x59c225847f029e 0x1334264819f0116 0xec42cb87f88897) (w 0x67c01b448f9512 0x1242aa8b8b0756 0x3ca264c47f0116 0xa84520803312c2))) (q (q (w 0x33ac4da89b71a16 0x122423744cd85aa 0x183c30889810d86 0x7d453b446f82b2) (w 0x641a1854d0b5a 0x26dc0248555073a 0x66009844b1846 0x20d20c8c9710321)) (q (w 0x16da19ac459066a 0x1242aa85ad0322 0x39404583350a9a 0x133400c8343043e) (w 0x15540b6844b0992 0x154457d41918092 0x59c00c81910b5e 0x15541ce8c23033e)))) (q (q (q (w 0x59c337844b0092 0x16b200cc44b033e 0x6474a82810a9a 0xe7461185950686) (w 0x21c200cc0490aaa 0x24742af8a1f09d6 0x56430786131302 0x359c27382828323)) (q (w 0x123c42c428389fa 0x11ba0c8cbd30322 0x6441ec85530a22 0xa9c5e980491796) (w 0xb7c19f8283037e 0x59c072801905ca 0x112c26484cd033e 0x660b680490aaa))) (q (q (w 0x183a0c8c199037d 0x2ca41ea42839662 0x11b42398682866b 0x11be0fc8c448897) (w 0x17a2244c3db09b9 0x13140ac448f818e 0x2c00980f2898b 0x840de81fc8993)) (q (w 0x86c10c809900aa 0x185c31d815902ae 0x3455641fd84ee 0xcf40fe833a899b) (w 0x18ec6f041fd8cea 0x279404644e78cea 0x3fe07f80c109d7 0x150e17182dd1889))))) (q (q (q (q (w 0x31122a8ca951889 0x79414a455f9ba2 0x296052810a83cb 0x22aa2c1c1e7154d) (w 0x251a037c5d300de 0x2b462d4597818a 0x11c41740ad826e 0x16de1f1815a8b43)) (q (w 0x14a22dcc3fd0945 0x11645d845c58dae 0x124c1ae847f04f2 0xd74242892f0e22) (w 0x1c4423f82790926 0x20aa1aec92f08b2 0x106c5c444858a8e 0x1c44013835d0aaa))) (q (q (w 0x1b1c3934547925e 0x13b42a385111442 0x9e45c583af090a 0x9c2aa841b0882) (w 0x9e61ae892f0e22 0x9c2aa8b8b0209 0x1104388835d04f2 0x1eb2013c92f0836)) (q (w 0x1f9a13ccc510bae 0x20a4415882d165a 0x1fc21aec8251036 0x21fc4408883165a) (w 0xd721d7c87b1076 0x9e21aec3af0bae 0xebe0ce81970336 0x106e41e85d71039)))) (q (q (q (w 0x2002220c5c9004d 0x22aa242c8170baa 0x127a2a3c82d0baa 0x20a2326c981022a) (w 0x20aa32cc87f0bae 0x6fa32ec8810bae 0x175c441466198ba 0x1964295810709da)) (q (w 0x41e496865d03ce 0x19be3f885d70fcd 0x19c644185d71059 0x19f645385d51055) (w 0x1a1e67085d518a1 0x1a0634085d50f39 0xd7416c82cf04f1 0x1a364c5881e8d13))) (q (q (w 0x1dd2354c6dd0a75 0x34fc36d45d78bae 0x41e32e82f1020e 0x2cd433885811d2d) (w 0x265422c80271262 0x29bc0fa46c79c2e 0x9e416c89088daf 0x25f42b0827d0166)) (q (w 0x9e236fc995004e 0x1b7c34446e785b2 0x26542ca85ad054e 0x1a2649680e50d6a) (w 0x6fa36fca6f1215 0x14fc36f8c5d0dce 0x1b7e01389950b8e 0x1a9c32a84d70cdd)))))) (q (q (q (q (q (w 0x29fc12083f5087e 0xa9c36f897d0ac2 0x14fc2e385ad0d12 0x1ad44ca8459004e) (w 0x135e32c8e1706f6 0x6fc08a85970545 0x64c0e386d70616 0x71e32c8e1706f6)) (q (w 0x90408a8bc902ad 0x8242cbc3070616 0x19c427681c704f2 0x11042b585810b52) (w 0x265422c8027178a 0x71e26b865d0cb2 0x71c4968ae1020d 0x1b1c26b8553043e))) (q (q (w 0x265401383a10906 0x39432e86590d6a 0x14a44a886da820f 0x24c20e3c4ed0762) (w 0xebc0e384d792b2 0x87c013865d0836 0x19bc07286590356 0xec426b41c78c4e)) (q (w 0x156437789f10a52 0x13b42a981c70482 0x16a41ba86710a7a 0x15ac2c585810b4a) (w 0x106c1d78995004e 0x71e083865d0cb2 0x71c220853d1421 0x106c1d78027020e)))) (q (q (q (w 0x154c2d285c8820f 0x9c0838531132a 0x6ac12586ea838f 0x135c657866e89af) (w 0x87c072892d03ce 0x16b632c867109da 0x9042ac8c030de5 0x2e8c70b4689843e)) (q (w 0x1b0c5f486631262 0x85c319863513ee 0x1a24313866f0356 0x87c072841b075e) (w 0x19c427685a90ad6 0x14c40e384410b02 0x19644ca8027020e 0x16a42d68e510cba))) (q (q (w 0x163432e856b0b02 0x41c29881c70882 0x376a2d6c027132a 0x1564379863b0c2e) (w 0x13b42d686270482 0x15ac2c085a90ce2 0x14c40e3821f0882 0x196432e80e5020e)) (q (w 0x22ca083c995004e 0x41e08383af0836 0x41c4258a190cf9 0x4c60988546838f) (w 0x175445088471431 0x1a02220c1071052 0x151e00880170036 0x1f9a2d6c4e1020d))))) (q (q (q (q (w 0x1ff2340c75101a6 0x1a042ea876701a6 0x81c0ff82fe8d03 0x1a264cd88bc840f) (w 0x1a34256870d09b1 0x11640138a170882 0x110633e8547020e 0x6740cb819b0d0d)) (q (w 0x19f425f84408cfb 0x11060838131004e 0x20d441c870d1bbd 0x116450c81c70022) (w 0x41c220847f0262 0x12744c18a8e8d0f 0x21bc1d883fd1116 0x12b4343885f111e))) (q (q (w 0x11fc0988459004e 0x9c25f81070882 0x17544144131820e 0x24745c144419142) (w 0x8da2eac3b10d46 0x79c25e8553043e 0xfd43408a53090a 0x3942ea843f0886)) (q (w 0x11041bd85230b8e 0x13640e3868d0d6a 0x130c13384910742 0x19f449c84ad097e) (w 0x4c42aa80490a8e 0x116401385ad085e 0x92c14b4107820e 0x326c5a38c188263)))) (q (q (q (w 0x8de2e38506838f 0x16aa1d0c3ab1069 0x247c49c4441973e 0x6342d38236890b) (w 0x16340838d671312 0x135a11bc0270b16 0x41c2d544bd89da 0x105e647841689b3)) (q (w 0x28ac36a45078b16 0x1272291c3b109da 0x377c1d884ed0b8a 0x12b4008884b1072) (w 0x14c427f851b1272 0x156c5a3849e8a8f 0x522d6c241022a 0x130c2cc45c5895a))) (q (q (w 0x16660138995095a 0x7ca2eacbcf0aa5 0x355c2d541f38dae 0x175411a823b04f2) (w 0x12d425883750a36 0x1664256841b075e 0x175211dc027020e 0x12c41ba851b047e)) (q (w 0x12b420d83af096a 0x8ec01381070b32 0x6fc1ae892c8477 0x1dea11fc5990b2a) (w 0x17c450d835d9d02 0x31408d89d50d86 0x384431986350c72 0x41c0f388f5098a)))))))) (q (q (q (q (q (w 0x165c496467d89da 0xa9c11f82db0cfa 0x824277856b0b62 0x1964276823b0332) (w 0x197433884b901ca 0x146c2ea821f131a 0xebc25a84b106ea 0x12b408385990836)) (q (w 0x240470b423b804e 0x6ac1db80c501be 0x8fe2cc8d1d054e 0x3141fa828302b1) (w 0x1c4c70b8455089a 0x8fc33782db1242 0x197432c80e509da 0xe4c013898d0ce2))) (q (q (w 0xf642d5856b1a3a 0x8ec08385990a36 0x12c41d7841b06ea 0x8ee01384ad096a) (w 0x8fe0ac898f07ad 0x73c2ea42838762 0xeac01b85b116fa 0x8da01bc51d131a)) (q (w 0xf4c22989311072 0xf640ac8613123a 0x73c174855317a6 0x147452485b10b8e) (w 0x166411d8037157a 0x25d201bc027020e 0x8de498811d0bae 0x1972226c4d90b31)))) (q (q (q (w 0x8de5a782371d26 0x1664013844d0a36 0x8ec498841b075e 0x106c1d78236889b) (w 0x8de013823b1262 0x385c5be8c770ba9 0x196427686f107fa 0x163413c856b020e)) (q (w 0x8dc28d8671006e 0x1664013844d0b02 0x4a449681150762 0x8ec498865d1d26) (w 0x13b41fe87c8846f 0x6fc17585dd11e6 0x40416d82a70e0a 0x8240b880e50b62))) (q (q (w 0x247c2ea84c3046a 0x1554083851b07d6 0x6642cc82370092 0x19fa13cc3b1004e) (w 0x4400b801b07fe 0x66c11b84c31272 0x204a13cc279004e 0xb6c46881bf1ad6)) (q (w 0x2624072861302e2 0x2ff410f82350412 0x63428d87870baa 0x155425d84c31272) (w 0x12140cc85990092 0x8dc0cd82791096 0x262213cc027020e 0xbae4258d350a96))))) (q (q (q (q (w 0x171c425891906e9 0x12ec25f82eb09fe 0x146c2a485d485d7 0x14f427f818d06ea) (w 0x9c25d8236875f 0xff42a385228837 0x106c1d783a1108e 0x12413c82eb0a62)) (q (w 0x41c2cc8037046e 0x2f140e643af804e 0xebc749811d0986 0x41c013827905d6) (w 0x9e62cc8237006e 0x21bc2cc858d1b2d 0x8dc11d82791072 0x2022175c027020e))) (q (q (w 0xb6c3f781bf165a 0x26240728171054e 0x17544398b7f0412 0x130c49c84e50a36) (w 0x20dc02485550b2a 0x21c4437848510da 0x20e401b82eb1ce6 0x9c0838599046e)) (q (w 0x1f92013c23b04f2 0xde6b588111872 0x1dfa083c3fd0889 0x9c411880b0f7a) (w 0x8ee22983d2846f 0x29642ce86d11ac1 0x21744348ce5160a 0x219440f80270f46)))) (q (q (q (w 0x246c6bd8d7884f3 0xebe4d38bda85d7 0x106e2ee8b49029d 0x17c4226c02711d1) (w 0x136c1d7885a88a7 0x9c42f883508b2 0xb8c53644d98d6e 0x148c2298b6e8a47)) (q (w 0xf6464680948a8f 0x136430681568b1b 0xb408544d9822a 0xfc04a8093028e) (w 0x20d406089e48b2f 0x22dc19e459990be 0x44c08582a7018a 0x35ec01f81150292))) (q (w 0xcf45a086728baf 0x116440f8027054e 0xf640a5808c8cb3 0x454062802d0dfe) (w 0x216c20d8d7b007e 0x9c42f88351522 0x14b88b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,492781045625923436017268661065435742330906),(4,14794586003383372562438),(7,1026919682631073927),(10,16309240023),(12,1121520015226708097),(14,810742502202146832),(18,15975195640698585022471),(19,1572993),(20,869295341987176495),(21,109412682498185),(23,1135009369000632363),(25,68915671629080378624761991),(27,11142671190115408543791),(28,614076596982460083579682824349),(30,3122240455364105195389349438561857214248787978),(34,4381525423837087609684343861354641),(35,9150409292967616389217),(36,136904298209394),(37,1135026965348057115),(39,1026926829993599147),(40,2312442299146564760276648040136722),(44,15384917846937680576523),(45,1589867983831310392),(47,139104933011681),(52,923334692245422237),(53,16616688715103144019930474951534026758),(54,13651113095330943262770),(55,1089977221353717857),(56,5760867886269935744369492626636810),(60,3357559653233391280150),(63,16309174450),(64,1026919683100868776),(66,136352395354240),(69,16980582593),(80,396364600662245401),(82,65288635807717673672032392),(84,7896044216647773003834),(86,986391132865978506),(87,133605830647955),(90,1117015861547720747),(91,2028404386284037923462673126735878),(97,9150409303963135377505),(104,3122240455364105195389350213347628507411390471),(114,46),(124,36574249204354882524618774),(125,873791246241448070),(126,9150454355355659141272),(127,37886933063521479356946121169770233996),(130,8412728726289399742658),(131,12618090910408099020822),(139,15089733908563463725062),(150,8412728726287990399133),(151,707150362641645626),(152,11437499272096353927190),(153,3383643),(154,120409073991837),(157,120409610993820),(160,1117015867520983130),(162,136903694753961),(165,36059650296738362421332883159947288662),(167,117660227911766),(169,8265105217604838694970),(186,133603213631627),(191,118211795812546),(192,873792345753075846),(193,873796743799586950),(194,76473745663674068514472104),(197,14905419600110310195234),(198,1026944424327389378),(199,873793445264703622),(200,1089973926376087722),(207,1121520016971800705),(216,247603725700719154157431570448),(217,10847144912192706764806),(219,11275657350),(223,1089973926376145066),(227,261357463182259675386108484179011524026397),(228,8929061901821495361670),(229,1368201),(230,810742502202245148),(234,16376553667),(236,1094502817254269082),(237,9150593986187239162008),(239,11142099159290017587238),(242,51509613241051774149857492653679403030),(246,4722884453457749278807),(247,10994736881380184383498),(249,1089991520709607595),(250,11544125578),(251,11437665903633299292207),(254,1072094763337013074250898464802),(259,1414190210337841178),(264,8929174500610688868502),(275,3837386691975114702873),(277,11806492703664235683857),(280,869295894763405457),(283,96722330575308749361905720),(285,183632803881040),(287,4966629398),(296,11289668611578937106450),(297,11289920813158069854226),(298,11289920815357093109778),(300,73449032767664997121982584),(303,102816619380883),(307,9335079445721696100546),(308,1089973376620331187),(309,1089971177462849682),(310,8929061902373466046632),(316,511826555439831694352334177835153040539688),(317,517250467903357363642553964614383215116354),(321,58829979566102),(332,1288077326143430681),(351,136902151168049),(355,15637946552),(356,2028399433919380983149711151349784),(357,30790016876569),(363,986406528176251014),(373,64684431246904081698046038),(375,1139547059864403996),(379,136904567431383),(380,252231818252861462),(407,2515266397298923014271456770277404),(410,1504321037226606615),(416,58829979664464),(421,106115221364881),(426,29922832695026112912244742),(430,1288147151642361884),(432,14794739153262386675778),(439,1089950282312065105),(444,819734300173066256),(448,8412683683695116361863),(449,13423403142),(450,7896026202246511738904),(453,74961665925842512922214550),(458,13355960682153648021546),(461,1094495120404390089),(462,136905439584425),(464,14497112150),(466,1008894837620146320),(469,14497276099),(471,8412728714191080497305),(473,247615514018863101733507317766),(475,30790016876566),(476,12175328519691929477130),(477,19109680895795185690677187267669344262),(478,119859250954298),(488,1504261105521393734),(497,1292580927314640918),(498,1062977070509433008),(499,8412728722439699406993),(502,1013428676904296593),(507,19193847833),(508,15637995654),(511,7181393949),(512,35063092001903540909523014),(514,12470404365078758055954),(515,105563585994816),(517,7969961829223347151000),(520,534855084482554342030001234066),(522,136904298913987),(523,8929206035155674357960),(524,981902380739747986),(525,963872585376014422),(526,8929206034601757261958),(531,1585337445699559511),(533,1135041812513841332),(536,157244794028188),(538,1008869545362612320),(540,59822521210096064536819649945113616456),(542,2616740358641452210813483381817391),(544,9187577545778121031874),(547,1121502422638190760),(548,235859875414172),(549,123314123386405014953541657),(550,3506368),(551,118761685803158),(553,2351296),(559,1504322136671207504),(562,1094495120403849351),(567,1089970077145382957),(570,1116958686003912803),(573,8412692696941886718105),(578,9335079445721628819616),(580,193522637217869),(581,8412728726838417309849),(582,9187505488733100589209),(583,123615100178949695544049670),(587,9187577550176100221080),(603,1026941124987076765),(606,2353044272575195376354240345006122),(610,26391433527318),(612,117657945956491),(614,118209782136979),(615,133603213631642),(619,2353044271366085089298874074783786),(620,537330661665474808533979701334),(623,1585320401054597185),(627,130872972157224903070056495),(629,564564738140630336964068999304),(631,16980541613),(643,626472924550668016853850939592),(649,1135034663406346409),(651,1621353597059530792),(652,1621361843598065704),(655,9187523502576551600188),(656,136355079848104),(657,106114214764697),(667,1237120),(668,32947139636544433371283490),(669,1639378441399271468),(672,119861264703688),(673,8929093428119875035250),(675,92919269908633),(677,139104060121269),(679,869295341785849903),(680,599221316474133020535635976306),(687,40212879281571180919325734689263722610),(698,123159932829755),(699,5030621952275679074940377227206796),(701,70375253950481),(702,7627107077052457967525339045756980),(703,921139219441970303187357696050),(705,4722848400468722704410),(710,529892744379636618477653639249),(711,1117027414004367540),(712,2515266397298923009767857142906908),(713,1135043461982617780),(715,4381515510643743258064598974210183),(716,64685242795554735576457302),(720,74960485190063720978194496),(721,138548935098459),(726,6604632500109654581330),(729,1121523865061097589),(731,391858252255805462),(732,12765664862997775466522),(738,139104530211031),(741,3539072),(746,9335174025162094411952),(747,2408771794221341598379598874980558304946167856),(748,14757976291497346859072),(749,14351864145614343323654),(750,117660630597718),(751,14499438098204019736582),(752,14647012050793696149510),(753,14315123789751604543522),(754,2312442300355490579888528234397714),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,3449143),(759,25841342136342),(760,3514655),(761,3547451),(762,3383424),(763,14499591230488700059682),(764,14647165183078376472610),(766,1121522214183026840),(769,3547417),(770,1825580289944514897476308764278790),(771,3350811),(772,869295341517414447),(773,3514653),(774,3383583),(778,1048602),(779,3547423),(780,14794739135668052885538),(781,14499591248083033849922),(782,3186983),(783,3186987),(784,3318099),(785,1139547611231617208),(786,14942313105852063088706),(787,101167352135857),(788,3547162),(789,3350823),(790,3350835),(792,136354072854648),(795,48384350666777),(797,3547439),(799,15090724729621026455581),(801,3186995),(804,837769589873303595),(805,3383607),(806,229258577010770),(807,31131906138138427236147242),(810,3547447),(811,1121523862846480534),(812,65592121785350020206870576),(813,806214706070511642),(815,9187505493130475733149),(816,1089973926577488042),(817,13208332681419566800943),(819,9150404784419448447030),(820,8120967193),(826,3547457),(827,80273610948710),(828,2028448957264014187361744988487686),(829,1089951383434608754),(833,15052993570294320398402),(836,1116998272919207993),(837,1711436585998639164),(839,3514703),(841,3473536),(842,3187027),(844,80273610948714),(846,3383639),(848,3449175),(850,3514711),(852,1747464832456163372),(853,94018781454477),(856,3514715),(858,227),(860,4722911482202741735480),(861,3514721),(862,136355885244595),(864,133603750527158),(865,3449191),(866,3481959),(873,2973999),(876,2974031),(882,11806479192865622130736),(884,576523980329639965),(886,4722848401019082522671),(888,4280162592939940921418),(893,8389402704),(898,972895727079088202),(899,576529476142694429),(901,70377133670460),(903,8590729296),(905,56630687957017),(906,3440768),(907,2744448),(908,576524531696156722),(914,6107578397),(919,1094477526137757864),(932,12618662867560842321942),(950,6369444173129812637842476311650351),(951,1026944424797151426),(955,96723215973969597569703984),(967,819738705199775883),(968,123159933690012),(970,819735405792378934),(975,134156727574675),(976,12550815916),(978,963869287847886934),(980,972895730502393991),(982,1008905284121591904),(986,123709622329528),(988,16309305557),(990,11806492703664504242205),(994,1135006073687965820),(998,13208413748962376736809),(1002,1558295504352665629),(1003,19193847863),(1006,19194667178),(1057,70375925571666),(1112,1094495120471548102),(1113,125358889902274),(1114,1292601816894603293),(1116,12953428128),(1117,2941231),(1119,70373106745392),(1120,157236270161942),(1121,1558384024166039578),(1123,1292603466162044976),(1124,6899658808099068403799),(1125,3449209),(1126,1008908577555570715),(1128,3481903),(1129,563016480384884795),(1130,9150548933144977547322),(1131,2891798),(1132,576527280542253112),(1133,12550856885),(1134,70375254458448),(1135,4722884455657577693222),(1136,1139538263033782445),(1137,11142297321521979711530),(1140,3506304),(1141,8590680123),(1142,2547840),(1143,139104462839981),(1146,1360145915297792047),(1147,8965991420966902775942),(1148,282280554095039643588122443794),(1149,11437526296992653131814),(1150,819753548673900678),(1151,9150593965844059193473),(1153,2482202),(1155,19193585689),(1159,7084252356222263189568),(1160,864759304619245632),(1161,1121523864993988761),(1162,1121523865665077401),(1163,9334921798841869369497),(1165,963850593868234838),(1166,3481935),(1167,123709555286176),(1169,576514083986292758),(1170,7084369414624242950166),(1172,3416379),(1177,1134987379708313724),(1178,1338782651207984607975840436797446),(1180,1139536065151434946),(1181,1089954680828477537),(1182,2072805),(1183,1445686270402904086),(1188,2547999),(1189,1292563332980850710),(1190,2482304),(1191,70371965788198),(1194,133605831123122),(1195,9150548936445525671993),(1196,1139536064748781762),(1197,9150593984536427307062),(1198,3416445),(1199,1121530462063755417),(1200,12550594707),(1201,9150593972441799458873),(1202,74962108616168486349439136),(1203,14315123807345938333762),(1204,7121285487298574753916),(1205,517946946456313882),(1206,869297544769192109),(1207,16309330098),(1209,1094477526070378630),(1210,1008926173768187931),(1211,14430003350),(1212,125906296438807),(1213,18136064257745605194104854),(1214,1139547611231699122),(1215,1008926170479853643),(1216,3416411),(1218,247724370938871833),(1219,9335174025712655671490),(1220,9335174021313803600056),(1222,1139547611231748312),(1225,138555109933185),(1227,1117015865105063990),(1228,123708011618457),(1230,1089990963436904531),(1231,1134992872366907451),(1232,68723839205405),(1233,837755299443515453),(1235,123708548317337),(1236,576496490189815830),(1237,136354475286630),(1239,26391433494550),(1240,102265051201563),(1241,1048598),(1242,1121529361075724457),(1243,16711983288),(1244,534855084556336815274632355976),(1245,136902151053472),(1246,1116994424628682904),(1247,11806492703664302841873),(1248,3449203),(1249,981884780365078567),(1250,117657945169943),(1251,12550750259),(1253,102816753819802),(1254,576496490458316848),(1255,9298280542513307254996),(1257,2170465435547780508135207559380998),(1258,3416435),(1259,1360145915297783846),(1260,13651153631026661179442),(1261,1008892084880891931),(1262,1116976274834137143),(1263,193522167455817),(1264,136351925076011),(1266,1026937277300359313),(1267,1418704259755442236),(1269,11806461178466844139537),(1270,1116999922856960055),(1271,74961665921321318558793817),(1272,3481963),(1273,11585073225236054728730),(1274,13355929156955450859567),(1275,3416427),(1276,284758853980834193189330411567),(1277,7181393979),(1279,14698438810),(1280,13355960682703672369243),(1281,463901001343385625),(1282,102816283836459),(1283,1116998270905163831),(1284,1094495120404332698),(1285,968374537145180294),(1286,7084252354570109820987),(1287,118211594215559),(1289,118211594494102),(1290,1103501219409182857),(1291,8412728726839155589314),(1292,9187505493132019597506),(1295,183625354764368),(1296,1026944424797077698),(1297,113643749955257344492838937),(1298,6288294749438710112992674367979542),(1299,105560834596928),(1303,233649442512938),(1304,1135012665723912256),(1305,50033282474006),(1306,100617260548230),(1310,136905573728361),(1311,106115154387104),(1312,1121502422369714342),(1313,1094495120471548054),(1315,133605831172309),(1316,136905573990569),(1319,120410617782426),(1320,157236001456153),(1321,1094498968359362743),(1324,563016481593032760),(1325,8590729304),(1326,9150593984536695742522),(1327,12550840498),(1329,1292566082363932698),(1330,1121520016703504534),(1331,30790016974870),(1332,1441220604597829661),(1333,30790016974873),(1334,106115221397657),(1336,190222692999197),(1337,139100369084593),(1338,481939042305982506),(1339,134702725243050),(1341,584369360622481359912893022346),(1342,8265010640367356575840),(1343,1099011914909311159),(1345,194069171617862),(1346,8590540870),(1347,8590147606),(1349,1292563883072307222),(1350,517963990832963606),(1352,8412728714190879137937),(1353,37480722140563735033741346),(1355,3408000),(1356,4722848401019082498074),(1357,68727597850684),(1359,576517383058546710),(1360,70377133736044),(1363,576493191252230170),(1364,972895731106513090),(1368,1121530462130856089),(1369,2454431560583041301546289728946210),(1371,12953395360),(1374,136903694672041),(1376,101167352135848),(1377,1540287703315832914),(1378,157236001693722),(1379,981886983817609243),(1380,8590417949),(1381,1396163716999209010),(1384,11585037213481465954351),(1385,1121496923670519958),(1387,1121465033202081851),(1390,9298276039463033012434),(1391,891425031574011810672575840326),(1392,139104933011692),(1393,8389402712),(1394,70375254392906),(1395,70375254343697),(1396,986403780672577675),(1398,123709354016928),(1402,52174511276858908223245567086349860904),(1406,14161502355),(1407,11585037196439035723823),(1408,282270278373146871828672757766),(1409,15090724729621026455562),(1410,123617277192009961460531234),(1412,119852807938119),(1413,1089988771796639931),(1414,12953321529),(1415,70373106712624),(1416,32989308600346),(1418,963872585039691799),(1421,3547158),(1423,70373106745400),(1424,136902151168176),(1425,68917073689727917956006041),(1427,8590680093),(1429,1121529912375042229),(1431,66526292623385),(1433,63140926257732843958019143356415279170),(1435,1269888),(1436,19193618461),(1437,8929061901822569136274),(1441,114857140314786375599095865),(1446,901329760961706433388141428779),(1447,1139536063473664157),(1448,9298276039460415529129),(1450,136902151168160),(1451,576529479901274220),(1453,8929206035155875692742),(1455,576517380843626538),(1456,12953297041),(1457,576524531696156754),(1458,1139544311555875029),(1459,1139544311555612853),(1460,1378133375638200343),(1462,916177787583101432530488442964),(1463,2343067),(1464,68723839295536),(1467,576523981403414615),(1468,1540287703315832854),(1469,1540347076943732806),(1472,118761684885527),(1473,183625354764362),(1474,9187505488733838868674),(1477,1135044011537137865),(1478,1121523865061171353),(1479,11806492736650255753272),(1480,14942272563556993163270),(1483,601707171482019217629267410998),(1484,1441220608355999797),(1485,1062977069368320145),(1486,157233853972505),(1487,1049457474863251650),(1488,15570935984),(1489,76473745596115128784969922),(1490,1950160347168391206),(1492,8590729289),(1493,1121529913046376658),(1495,6107578394),(1497,1089990971155439762),(1498,12618090910408166268950),(1500,517963990832963609),(1502,1139547609419415733),(1505,9335115476167445512386),(1507,190222692999194),(1512,139104530301109),(1513,117659959230487),(1514,15089733922307694616582),(1515,1711543788650373173),(1516,117269494144196338226946082),(1517,1026944423521960093),(1518,1639378441399312428),(1519,11806492703664504217625),(1520,122105197422654854925770786),(1521,819754099772031030),(1523,981904030141407378),(1524,1630361895557619754),(1525,133603213615274),(1526,106114214731921),(1527,106115020095641),(1528,106114483224721),(1530,68725584175163),(1531,1121529913046163637),(1532,12550750355),(1533,13356040359),(1534,19193880605),(1536,11437526317883373985814),(1538,8966135548799832473746),(1539,114852675792886373519163437),(1540,118211594076294),(1541,1094498968963571890),(1542,1094498968963571893),(1543,73450582456316567458594962),(1545,2089335797133173826439968242941962),(1549,15369437304),(1550,576487143736950822),(1551,11437499272096421175334),(1552,139104060088499),(1553,12953518253),(1555,9003105606937009922230),(1556,1008906378531954727),(1557,21270183481367067735327128900281384994),(1558,9150404801458388541468),(1559,981847947598389338),(1562,8590385177),(1563,70371898638374),(1564,576517380843634735),(1565,56630755123225),(1566,819738700971434038),(1567,47832514355250),(1569,562985691509047338),(1570,1089970077414260850),(1571,837768498281513018),(1573,16242073755),(1574,139104865894573),(1575,1139547061408858292),(1576,864790096045736000),(1578,117660629655616),(1580,119861130453138),(1581,120410617364618),(1582,102816753819818),(1583,1504258906900848657),(1584,9335115451976444715176),(1586,102266997989527),(1588,183625623232592),(1589,1121502422503882858),(1590,8929066406522781909138),(1591,11879669898),(1593,16980541617),(1594,819718361281486902),(1596,869297544567799968),(1597,138553096478876),(1599,117661905412242),(1600,7969961829223346929810),(1601,106115154485408),(1602,65289410570967669760229521),(1603,1121526063547621552),(1604,9150648024434629542056),(1605,6510280769),(1606,963869288183242838),(1608,13355929156955920621615),(1610,436884901674221593),(1612,9150404799260976144438),(1615,1031447472318914647),(1616,1117015867252736089),(1617,138546787344459),(1619,963853891262038105),(1620,13208337187767973240879),(1622,8929233021562488823895),(1626,136904298733721),(1627,1121514518809747640),(1628,136902150979737),(1629,869294795721678902),(1630,837769596718465051),(1631,68917073721255315042222240),(1632,65288783476248604570755208),(1633,616555801939071663091001532552),(1634,106115020071065),(1635,136902150955161),(1636,1139536064748871880),(1637,134703127896240),(1638,9150454355355390812312),(1639,9298276039463032750258),(1640,136902151151776),(1641,13208386729564038815782),(1642,106115154485424),(1644,869296445190406190),(1645,138546787311687),(1646,85767746019356),(1648,1116991675178483832),(1649,846824135148410040490903928854),(1652,981870487519322139),(1653,136902151168173),(1654,1135024764043100281),(1655,12953510057),(1661,13651113095330339184727),(1662,8412728726839155507357),(1663,123708011643025),(1665,1135043461781430389),(1666,76171477310752275358351477),(1667,684577383084515351),(1668,12550815787),(1669,8412557571359201657000),(1671,1099011914909573335),(1672,1094495120471548039),(1673,123615100178949695544115210),(1675,1026938926634991766),(1677,963886882651070610),(1680,1414163272303001629),(1681,7121163847222245679151),(1683,1612345298024849446),(1684,9298280542513306992820),(1687,1094495120404078731),(1688,810742502202212376),(1689,576524531696025650),(1690,98967590600810),(1692,119857236893723),(1693,157244793782331),(1694,4243233079294843117655),(1696,1139547611231748280),(1697,98967590600806),(1700,1116992771199459367),(1701,8966144560948835467414),(1702,1094502817254269129),(1703,1396163716999208998),(1704,1288061932712206361),(1705,1139544311555645621),(1706,11437247068317056942099),(1709,2343063),(1711,5111721883152100106344667381137553),(1715,16711983320),(1718,4722911454162376318993),(1723,481935191867523119),(1725,7896048723000072126550),(1726,282280555275775397087943393307),(1727,1914089222441812010),(1729,14351864159359312551942),(1731,1121530462734844057),(1732,123323642009937538569273382),(1736,950361788171845811),(1738,8590729233),(1740,123708011577501),(1741,123708011643037),(1744,14351864157160289263626),(1745,32989308665882),(1747,66524816007216),(1750,108816532174561988472799270),(1751,38687876996188294187540502),(1752,97315369525304),(1753,4036603678768488501333539082732380446903304226),(1754,2891802),(1755,70375254392858),(1756,19193585671),(1757,75263528346763511171645526),(1758,123709554892945),(1759,75264044999730357515862176),(1760,9187527987488173162550),(1761,576519582752784426),(1762,2028404386283927211470834052063238),(1764,75264044999732556740444320),(1765,75264044999732556069077149),(1766,59485386955573298366970991795922845730),(1767,53330676514872),(1769,110025605586145804856688682),(1777,14020102025498824679501),(1778,391843957598208026),(1779,15532622434706970304559),(1782,576496490189807633),(1783,68916594038347704447410317),(1784,170977212579878),(1786,1139547609419391129),(1787,2028448957264014187361745726824454),(1788,576514084724990011),(1789,68916815340722098231640220),(1790,1026919683100909713),(1792,15369650290),(1793,8929066404873380454572),(1794,9150404794861318774800),(1795,792356585258722914493996171311),(1796,8412544060560386654376),(1797,3547291),(1799,1026923531458674856),(1800,26391433527322),(1802,1012665177679282903948303024157),(1804,136904768684089),(1805,70374851567638),(1806,11142108172536653406235),(1807,981902378725490711),(1808,102815948292235),(1810,119857237680263),(1811,1103507265045233832),(1812,837769592356388891),(1814,1121514517064655001),(1815,136903627448473),(1816,118477903405421912725274630),(1817,20267261987),(1819,65288783476248604570755222),(1822,1139547611231355049),(1824,11437823592292419944470),(1825,1121529913448792245),(1827,16979959925),(1828,1026919682966642856),(1829,1558347736121303098),(1830,108203104088588605979025455),(1834,106111194562666),(1844,532378296750379157181982376025),(1845,12953264273),(1847,981887535050621074),(1849,981883686357368922),(1850,106114483200145),(1865,7181393946),(1872,1558363124921974810),(1873,968389380955103382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576532 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19640a581490211 0x106c6bd803f0bae 0x217c41a8a9110b6 0x2520a4c81f004e) (w 0x3040a3814b93ca 0x35ec01f885f106a 0xf644914147843e 0x13640858597018a)) (q (w 0x9c0a4821f028e 0x106c6bd803f022a 0x217c41a8a9110b6 0x39d466287a4828f) (w 0x2a420a3c547028e 0x51a0a4c85f106a 0x378c341441b82ba 0x954238846b0ada))) (q (q (w 0x17ac32184db09ba 0x9cc100832f0bc6 0x257433586b70672 0x3d4307860d012e) (w 0x219c0ac8a671352 0xa9c17480c5005a 0x1e8c42e81130216 0x4fc17887ed1066)) (q (w 0x148c40f80270372 0x73c0a542e9829e 0x3d407d811100e6 0x2f4060885f106a) (w 0x52442d804105d2 0xe9c6f744d982ba 0x73c0eb89e5012a 0x136401680310222)))) (q (q (q (w 0x217c41a82e90182 0x1040a4885b02ba 0x7f435f84da85d3 0x216c41987a310ba) (w 0x148c40f80270292 0x1aac18544d988b2 0x1040ae88b3012a 0x20d43e884d9043e)) (q (w 0x136620d814f10be 0x151e03b83e90129 0x22ca174c4d905d1 0x42a26cc85f106a) (w 0x1afc30b84d91ab6 0xf644f284df0182 0x217c41a8c8d0126 0x6540a4885b02ba))) (q (q (w 0xba4291881f0082 0x137e46b84dc89b3 0x73c062809307b2 0x216c0ae81130216) (w 0x148c01380410292 0x44e26c845905d2 0xd41d345238b32 0x1dc08880fb06ea)) (q (w 0x2340e781d300e6 0x30405e85230126 0xba426c84590226 0x1040ae885f106a) (w 0x2f4710891a806b 0x51c0a7807502a2 0x16c049408d82ba 0x16e22c88b309b6))))) (q (q (q (q (w 0x2fc0a8807305d5 0xd40ae81470f4a 0x26a2046c08d029e 0x137c1ec8093043e) (w 0x31415382dd103e 0x1e9466188670ba6 0x23401f883500ea 0x5740a38151079a)) (q (w 0x3ee0a4885b006a 0x29b440f895700b5 0x219c2e980fb1982 0xf3403a87a51986) (w 0x216c42f883502a2 0x5740a48147006a 0x3fa07dc08d007e 0x3ec05f87a500ea))) (q (q (w 0x57401a885f106a 0x1e9403a84ea81f7 0x217c41a80c1017e 0x16c40f40ff82ba) (w 0x1e9443382dd0ba6 0xf3403a82a7091a 0x3fc0a881090216 0x20d4046803f01f6)) (q (w 0x51c01a885b10be 0x9e202dc15d0292 0x95411685550356 0xcbc32186410b6a) (w 0x8040dd85e30bf2 0xcf419c8293052a 0x9c40f886712ae 0x1e941a3826f1986)))) (q (q (q (w 0xf3403a8089010e 0x232c2f6866b02a2 0x18443068097017a 0xb40ac8d7b01ea) (w 0x1e8c42e8835018a 0x4fc17887ed0106 0x16c0a7803502ba 0x11640138a5a805b)) (q (w 0x1e94085810905ba 0x5740a88075010e 0x16c01a814910b6 0x87c0a5402d805a) (w 0x163426e86bf03fa 0x217441a803f0fa2 0x21e42f88330f46 0x21c48d80610615))) (q (q (w 0x1d473a8027103e 0x30405e80bf0f4a 0xd402d841b005a 0x53c0ae814910b6) (w 0x16c42498756805b 0x390a01ac2a70562 0xb7c1a1405b85be 0x7d410f8ccc810f)) (q (w 0x23440ee80650432 0x90430983070612 0x2f4c15c8a6b02b2 0x53c43387ed0eae) (w 0x195451240898fa2 0x1234311408d8c76 0x2ce059826a812f 0x24e407dc49107d9)))))) (q (q (q (q (q (w 0x19841058c4e81ff 0x83c57086608217 0x23b414841138412 0x2f4c14a41478482) (w 0x52e04d85e48293 0x17220a8c2730bc9 0x5841d741d394ee 0x8b61448dac82c3)) (q (w 0x2d7c12ac1dd0fb9 0x53c43085cb0c2e 0x36ea13cc7d10fda 0x216c00c88b91376) (w 0x9c2e685cf10ce 0x216c4cc808885bb 0x21a404588670ba6 0xba613c802705ba))) (q (q (w 0xd0c009806518d9 0x1e940df823903ea 0xb7443488ef05d2 0x1960a78279004e) (w 0xd0c171808b0111 0x37da044c7a50472 0x2b9c2bd80db075a 0x11ac2388863076e)) (q (w 0x174c43086b90356 0x5b4398877b10b6 0x1f44153816902be 0x22e461189bd0ad6) (w 0x20cc3d1885d09de 0x9e604588670fda 0xc242b2879f18fd 0x224174c25d0b12)))) (q (q (q (w 0x2260a7806504f2 0x1941538e3d12ad 0x51c3d042798112 0x9e4013814f0fda) (w 0x21846a981ab0f4a 0x1943f687d10d6a 0x346a0a3c089029e 0x9e61848569015e)) (q (w 0x1444175c9e50aa5 0x26fc2ce821f0e62 0x192c33586fd067a 0x6ac13c82410522) (w 0x219c4ab86b510c2 0x2b842b585870fa2 0x20d40a3853f09de 0x53c032885f0fda))) (q (q (w 0x226044881f004e 0x10a425280b10831 0x21a416e8706828f 0x124c26d885a874f) (w 0xac42d7875708b2 0x21a416e87ed12ae 0x2d7a1d6c81f0112 0x1b142df850b0a4a)) (q (w 0x6ac2fa86930e12 0x2d7a1d7c86110c6 0x17b414882411a12 0x95410e43b78356) (w 0x6ac1db86350c22 0xb743f687d110c2 0xa9c0a7808910d2 0x2241d342558686))))) (q (q (q (q (w 0x35b439843a7903e 0x1fb41d3877b005a 0x207c044886905ba 0xb745e989b2874f) (w 0x1dea1dbc08910d2 0x1cc4335802d14d2 0x21a416e8ded0bea 0xe9c1db402d8112)) (q (w 0x954072895710ce 0xa9c61183ac84ab 0x1fb42b182410522 0x1940a78bf70f4a) (w 0xccc1d743a78a3a 0xb743f685111872 0xeb6430808910d2 0x207c1d6802d0291))) (q (q (w 0xe9c2b585a71846 0x172c35b87a50caa 0x6ac35a85f517ee 0x21a416e80650fda) (w 0x218428e814f0112 0x1f42016c0e504aa 0xb743f688611872 0x19610f808910d2)) (q (w 0x116426d402d805a 0xa9c01a85b110b6 0x195447d829110ce 0xb742fa85cb0d6e) (w 0x6ac016808910d2 0x172a016c2410fda 0x21a416e8343174a 0x224120802d103e)))) (q (q (q (w 0xb63f681ab00ca 0x2dbc18681dd0439 0xb742e5863b0c2e 0x1fb40d5802d10d2) (w 0x297a016c14f0112 0xb4430403584ba 0x2ce43b8402d8fa2 0x116c230868280cb)) (q (w 0xd140e78e488113 0x22c3ff4149868e 0x95618a870a829f 0x9a16eccb5004d) (w 0x11fc082430d868a 0xeb61e18a92874f 0x20021d7c027152d 0x253a1dbc8170566))) (q (q (w 0x23bc4c943ed8342 0x1b143314419804e 0x12461258aa68837 0x136638f82b90e81) (w 0x137e2e680491155 0x4c09b8afd18b5 0x8cc11c8c44826f 0x148e0ae8c8489d7)) (q (w 0x39ca292c96914d9 0x1f5a2bdc2d1059a 0x15621f1c0df07c6 0x13b438c45879382) (w 0x165e01385368b1b 0x1d6a223c9b5088d 0x166643f885b1876 0x21fa2d3c0271365))))))) (q (q (q (q (q (q (w 0xdec0834435886a 0x2e1424680f2820f 0x984223859681e7 0x165e0368872888f) (w 0x1b43c345d790ea 0x156c1fe85d680db 0xb6428e8d288ab7 0x175e12b82610102)) (q (w 0x1eb4670860919b1 0x1ae2168c2d1059a 0x306c70446098ba6 0xa82325c59505aa) (w 0x202a32cc0c50cb6 0x196e4f080b50ba6 0x131232ec2db1229 0x17343e2466f805e))) (q (q (w 0x2ce41ae467199c2 0x137e26f88ac86bb 0xd760ac835d1629 0x23fa339c9930109) (w 0x22c51f88b91906 0x19fe08d8e108cfb 0x34ea340cd7710c5 0x1acc24f46878c2e)) (q (w 0x1a041fe86870252 0x201c46a8bb8893f 0x127e072849f0e9e 0xa8a32cc659150d) (w 0x129400a4447888e 0x255452984cf04f2 0x25844b9426184c2 0x231c5284279801a)))) (q (q (q (w 0x20a42c6882c894b 0xa7a2c6c0271056 0xbac39e429f888e 0x2dea175c84b0452) (w 0xb6414f444786f6 0x1bc01341b5836a 0x15862c0856080df 0xb5a00cc019004d)) (q (w 0x17445c742d7801a 0x67e0cf80268d03 0x9a168c2d505a1 0x174c023467d8cfa) (w 0xe061b48380808f 0x2aa2056c0130159 0xeac5cf46878756 0x1a8e49e8bc28d1b))) (q (q (w 0x144a0bfc36b02fd 0x9c2d041d783ae 0x3e606780f88a27 0xeea022c36b0089) (w 0xeac082435386a6 0xbae10f82ea820b 0x141a002c00501a1 0x9c19d40d18b4a)) (q (w 0x1654023436b8662 0xe061b68380808f 0x2d5a0bfc36702fd 0x174412a43678b9a) (w 0x1161f7804484ab 0x42a076c0ed0999 0x223c175410b8332 0x16003800485d7))))) (q (q (q (q (w 0xa003c58101a1 0x121c68840038252 0xeee1bd83e281a3 0x142a1f1c4630c11) (w 0x57c0a444cd89ea 0x26f44b64507998a 0x174618e8c068b43 0x1aae29686d30439)) (q (w 0x5ca168c2d10685 0x21dc61182d30972 0x19f440b88a713f6 0xb461688673010a) (w 0x324431385311841 0x2d9c4fb88ab09da 0x8e410c8ce10c66 0xb4410f833f0466))) (q (q (w 0x2d43f088a10cfa 0x1ad44538085102e 0x190411742d18ce6 0x9cc18d81a50bf2) (w 0x234417f8301043a 0x384430786131252 0x58c3c5811b1672 0x205c05a82d10106)) (q (w 0x228444a87bf0662 0x1f8433980850cfa 0x313435a8260816b 0x58c46d8ce082c7) (w 0x2d633980b519de 0x27dc648853118c1 0x864441863309da 0x1ad432d888116ce)))) (q (q (q (w 0xb340ca887f05e2 0x3943398cd5043e 0x65604280b50ba6 0x174c0ca88db1015) (w 0x29f20cac0b5010a 0x2142e9867302c6 0xa620b1c195016a 0xdec21f86a70c2e)) (q (w 0x302c1fa885b1942 0x1662130c75b0ad2 0xa6c1c582999942 0x12e43bf82610d7a) (w 0x1ee4277880b10fe 0xb4c0b186b50832 0x2142e987ad1846 0x58e3398195016a))) (q (q (w 0xb4c0b180150531 0x6543d684191846 0x33bc05a80850ba6 0x2ce408d8a62816b) (w 0xb34119867082c7 0x137a0cac345068e 0x13246098d0f049e 0x158c456405380a6)) (q (w 0x29ec2988c9109da 0x12ac25782a500a6 0x226442a88a901ca 0x68412084ad1032) (w 0xc0410e86710b26 0x24a44fb88d119aa 0x46c3078613043e 0xc6c18b8b390cfe)))))) (q (q (q (q (q (w 0x6540b6816f02c6 0x3946778819005e 0x1ad445184af0f1a 0x21425685cd0952) (w 0x382c36d4053816a 0x14c4105852b0616 0x84c09c807a849f 0x1734676407b8616)) (q (w 0x63c09c8e2084c3 0x5b427182610f52 0xdd467781950ce2 0x215c25584a91136) (w 0x2d425680850b9a 0x14e02988db026e 0x1ea4433837b044d 0x1ec28881f10302))) (q (q (w 0x12a41ba84af0aa6 0x214c44b876f0956 0x1d9c11984e302de 0x214677819502da) (w 0xd4a03dc0b5095a 0x1c4c06785b707ba 0x114400f886706f6 0x312c09c829b0306)) (q (w 0xc2c18381e9022a 0x1d0403d820b049e 0x5bc2718c230ece 0x33bc0ca867102da) (w 0x164c53f88ab09da 0x1efc07288db026e 0x22841c388a7112a 0x12a444b83750d6a)))) (q (q (q (w 0x12b402988530956 0x58a03dc0b5010a 0x1ec40b89e1063e 0x12bc02988af0f16) (w 0x21e2029c0b5095a 0x168a03dc8770b9a 0x2d40b386310b9a 0x4de029808500f6)) (q (w 0x58e3a185cd0e81 0x24a444e80031021 0x184c468860f13ee 0x1d8c65380a08007) (w 0x2865c1837b0762 0x2844038ad110c5 0x294c07282410006 0x47414386b50ad2))) (q (q (w 0x184c48e860f1252 0x33c3a4400397fa 0xc432876508d2 0x2ff430886a107ea) (w 0x218c59787628007 0x260400184a30762 0xe08e8bfd0c1e 0x1d142348cdd0c6d)) (q (w 0x2c2431b40a18ef6 0xc42c875908d2 0x59c0b680530142 0x5443a4003816a) (w 0x14c00a40a180a6 0xffc3c441818006 0x2d40b38181114a 0x34c2001c0030142))))) (q (q (q (q (w 0x1e9473981cd01f2 0x3e611d845e8143 0x9b45608a730685 0x34d44fd8c468303) (w 0x14c0c082cd0af6 0x39ba0c0c13711de 0x3b449e81811a16 0x23bc05a816700a6)) (q (w 0x23d443940ed826e 0x184c46883bd093e 0x87c46d80e506ba 0x33bc07680a119aa) (w 0x59c0b6805311de 0xc2aa8137016a 0x2d40b380530c62 0x205c2e688188007))) (q (q (w 0x2d600188b88143 0x2140018a3f0329 0x311c6918d34810b 0x4de49e8e0e81db) (w 0x2146418e7301da 0x2d40728a3f00a6 0x26043ea40038006 0xa029ca9707fa)) (q (w 0x192c001408596aa 0x3b65908002816b 0xa7c0d082bf135d 0x33ac2eb82a1018a) (w 0xb542ca8c1b0116 0x189a0c0c0e50006 0x142a0c7c00305aa 0x220c288887f086a)))) (q (q (q (w 0x63c14e82590cae 0x165410d86350d86 0x2d410f81a105aa 0xc07682330472) (w 0x144466988a2832b 0xa7412c865700de 0xb542ca88a9031e 0x153c10d86350d86)) (q (w 0x22c1198239016a 0xa40d0821f0006 0x19ba014c0ed032a 0xa8c0628343043e) (w 0xc045854f05aa 0x8cc11c8258816b 0x2c8400182d50b2a 0xa40c080b481db))) (q (q (w 0xc0768a40816b 0x10f44a640ed8052 0xd0c10f887f11ea 0x90416a80ed1106) (w 0x221c0c0880b1482 0x2d401480030116 0xa607280b51102 0x21400180190a6d)) (q (w 0xfb415140b58052 0xb5410f80e5016a 0xa404280030032 0x2672001c0031642) (w 0xa669989d50ab6 0x2163ac80cd0fdd 0x2d63a782c5102d 0x43c08681690099)))))))) (q (q (q (q (q (q (q (w 0x6064a5815881db 0x63e20982650ad1 0x1f920cacca310f1 0xacc34041f1876e) (w 0xf4a113c8770417 0xc9c40c423b8db2 0xcf2127c99f0ee6 0x57401542598582)) (q (w 0x1fda015c091011e 0xc016426181be 0x28642d842998bba 0xa763528b788537) (w 0x170c5eb82050bc5 0xafe19d83390382 0x17ac05d82030285 0x2ee1b086830bfe))) (q (q (w 0x11642318d110531 0x80e1f38dca8287 0x32fa166c0fb1441 0x361a168c4c107e2) (w 0x11fc08242d385b6 0xe8469e884685ab 0x144441c884f1096 0x12b41078ae1130e)) (q (w 0xec445243178336 0x87c0d5821a8637 0x1284359863b01ca 0xeba19dc11f0636) (w 0x12843fd89810006 0x21d408f831b0676 0x227c2618789095a 0x2c3a18dc20f15c2)))) (q (q (q (w 0x20b401385b1054e 0xcec00181908677 0x82410f831b102a 0xc6e18b820f15c2) (w 0x87c2d882a71399 0x244219dc313062e 0x135419d87e7038e 0x9c2d5856b0b6a)) (q (w 0x92c69941c7862e 0x71c3be877107fa 0x16ac2b584ad0986 0x28ca0e3c027062e) (w 0x1df41fe8745019e 0x71c32e84ad0986 0x2c3c41041c7862e 0xa9c0e380530677))) (q (q (w 0x87c04580270b62 0x14e256831b062e 0x45441080270949 0x87c40487590616) (w 0xc32e84ad0412 0x1ba418b85b1054e 0x16b20e3c003004e 0x1df4185830707fa)) (q (w 0x130c10481c70ee6 0xc5c2d5856b095a 0xd4e0c88772838f 0x2b841a983fd0e49) (w 0x71c10484c3041e 0xd4c0c8880886a7 0x82418d8053038e 0x14e256820f15c2))))) (q (q (q (q (w 0xcf433581331d41 0xb4001881f004e 0xc2c2d88115054e 0x87c029829910b2) (w 0x14e18b84ad0412 0x4ce0138b0f121d 0x71e0138b0f1055 0x71a104c0270675)) (q (w 0x12b410484c30266 0xe4c15384e9067e 0xe845ad85b11272 0x2b8418b8053086e) (w 0x12ec107819b043e 0x546274053895a 0x14c10784ad0332 0x1e0c3bc89388267))) (q (q (w 0x34e456341c78986 0x83e2c08a488413 0x208218bc00301f9 0x1fba18dc7590562) (w 0x83c0c2433b9c52 0x21dc5118758830b 0x83e01388591042 0xa7a19fc3f70ea1)) (q (w 0x28642d48011036e 0x321a0dbc19b0326 0xd4e25d8939031a 0xeac42788c91069) (w 0x6dc02983531072 0x313429f84ef0ad6 0xc013819b095a 0x12b409e4053897e)))) (q (q (q (w 0x5d426782790986 0x6bc287405380a6 0x282400a417586fe 0x9e62aa8b8a836f) (w 0xc24185825d0291 0x2f640ef85e286a7 0x35520efc2a9055e 0xf1429440d981b2)) (q (w 0x6f428543878782 0xa2437241bd838a 0x17d43768c1d0cd6 0x16ba1c5c31503ce) (w 0x173c5504393984e 0x204c27688108743 0xf1663a87f8876f 0x238a1eecde50fe1))) (q (q (w 0x279c17f43e783ce 0x104e368851887db 0x2d7c38a85271bcd 0x10661bd871707ae) (w 0x10f60138c551509 0x10f221fc62f03dd 0x10f6410882b0762 0x2fa402a837d0cf1)) (q (w 0xe1c1c4840307f6 0x210c2768bc707ae 0x27c448e83b118d2 0xfee47486b10d26) (w 0x25c3118a19092d 0x146c28f44038b02 0x228c3c28a19064e 0x12b425784ab1442)))))) (q (q (q (q (q (w 0x2b4a22fc88b108e 0x21340fe40e781ce 0x125e11481fc88d3 0x127e45183270f09) (w 0x21b44488cfb10b9 0x2a5a250c4f909e6 0x125c2e540298052 0xcf410f8212894b)) (q (w 0x174c2e78e548427 0x2fec22a44a9804e 0x10b40a689b88993 0x72c088810f08a2) (w 0x122a087c0eb0546 0x562088c4e9079a 0x594168414d9b42 0xb4633083448397))) (q (q (w 0x26ca1e6cbdf1b89 0xdbc387442d80de 0x124474436f80de 0xae40ac88ab0be2) (w 0x5b43b280cd14d6 0xc3fd836f1106 0x141c185436f8482 0x1fec5868a6a89c7)) (q (w 0x7441a445078006 0x42408683a3009a 0x13445c8542809b 0x9041b785070eca) (w 0x13605380ab001a 0x4260b48bf10a85 0x5a408482310abd 0x74611885508213)))) (q (q (q (w 0xc62282e501f9 0x1d920e8c1d117e2 0x8c600187fb186a 0x7440b7888300de) (w 0x96c053804d0212 0x6ac44f404d8156 0x1f7c30885ed052e 0x1fea053c0030ff6)) (q (w 0x562084c003186a 0x9043fd80cd014e 0x88c2f141d18006 0x77410e82190346) (w 0x55c08c830b1b42 0x10b42e5863b0c2e 0x1fec448884d0f76 0x1cfc3c4806f0006))) (q (q (w 0x220c1a2816902be 0x1f7c0e887651332 0x134135827d04de 0x1bc59b41d18006) (w 0x29c0aa42e583a2 0x220c4cc8765019a 0x9ac12087fb05ca 0x74408a8003009a)) (q (w 0x2e7415c8a8a809b 0x23bc3d040a7819a 0xc22172c04d03a3 0x17342e5436f809a) (w 0x185c45582e5115a 0x4541b742e582ae 0xdbe65c82e585ca 0x227c0018c390ff5))))) (q (q (q (q (w 0x220c1a1821f00de 0xb9c3ef836f02da 0x137a118c23105ca 0x8c4037888303a2) (w 0x47c749404d809a 0x137c26188750f12 0x229440a806f1106 0x23ac40a4231809a)) (q (w 0x8c6118804d10ea 0x422172c4eb0691 0x150c172410980de 0x1e240af88b9198a) (w 0x1d9447485f11672 0x13440a806f0212 0x1be4d38a20809b 0x426449884f02da))) (q (q (w 0x1d9425684df1869 0x8c402688830212 0x2882026c0030ff6 0x17aa084c4ab1b7e) (w 0x2f5c29a8be104b2 0x224442687bb04f6 0x13441680270fbe 0x17ac28e846e82bf)) (q (w 0xb0415d85b1177a 0x8c644887bb054e 0x2f8419084b90f11 0x22b41188b1f161e) (w 0x112c31288a502be 0x11cc4ae866b07b6 0x17d4387845908da 0x21343dd8a5b152e)))) (q (q (q (w 0x1d9401387df1122 0x24ec455804d105a 0x32b42398d7c82bf 0x136c4218bc708da) (w 0x1ac426a8891114a 0x9c47486bb0912 0x1d940af8875009a 0x12242258a5a82bf)) (q (w 0x2c3a118c8e90d76 0x2c7a12cc2250582 0x176c5ec82bb0642 0x21940e587890232) (w 0x7f40ab80c70196 0x213c44989b307ee 0x224424b873f0c2e 0x9c2e587bb109a))) (q (q (w 0x20b43b2815f1106 0x13420afc7df009a 0x44457685770796 0x3fc0b582cd01f6) (w 0x8a439f83f102c2 0x1f7c4278893043e 0x7f40af804d105a 0x1f7c448884d0f76)) (q (w 0x13401385cb105a 0x22443dd846881f7 0x9c2e5882d0fbe 0x36f439f4111809a) (w 0x20b43ef81110452 0x57c07d8493009a 0x2a1c04e84a281f7 0x44647486b10246))))))) (q (q (q (q (q (q (w 0xc403a80451889 0x151c049809506ea 0x5744278893007e 0x1aec26d8882807f) (w 0x13401388e901f6 0xdd40348c44808b 0x25403080430082 0xfc33d80730122)) (q (w 0x2f406080bf13ca 0xfe0ae884f1126 0x2c146af841f0d05 0x1c3c5d488ad07b6) (w 0xa9c25b8b4f163e 0x116401f8523021a 0x213c449815d008a 0x26cc062888302be))) (q (q (w 0x21340fe8225043e 0x45444887bb0b96 0x20b407d87df02ae 0x13401388e90be2) (w 0x2e41908070807f 0x176c3418be10bf6 0x8c1ed81170bce 0x8841eb83d30712)) (q (w 0x2ea020c1190132 0x2f5c19385c1084a 0x874293850e808b 0xa9c7348b0a80c3) (w 0x6ac19087fb1b9e 0x229444f80611826 0x11445689590086 0x1c3c5d483db079e)))) (q (q (q (w 0xea4253842914b6 0x2ce443a88150082 0xfc3c4811d0232 0x88411281150132) (w 0x19ac4d981fd02ae 0x1a3c36188d112ba 0x17d42e5860b0be2 0x23a438a8693152e)) (q (w 0x224c448884d0f76 0x3dc01387df109e 0x3ec026882d1106 0x2b9201fc08302be) (w 0x36da020c4a70752 0x1292020c041022a 0x1f7c448884d0f76 0x1cfc026882d004e))) (q (q (w 0xb6c150403f807e 0x11606b815a8087 0x2c7a026c48f0895 0xcc40138a871b5e) (w 0x1a60b68b2280c3 0x1c63af875504cd 0x91c16483150b81 0x17440de85590496)) (q (w 0x1c5438486c31382 0x173452c856d0bea 0xfc27689390ed2 0x1d543af875d0e8e) (w 0x392039c7670ec2 0xacc18a8af503ce 0x1d1203ac5cd0ba2 0x17342e0831f1b36))))) (q (q (q (q (w 0x71403a87510ece 0x1d7446c859b054e 0x116423e80730aaa 0x1c2437e85cb0be6) (w 0x1d8c3a785cd0bea 0x5203ac47f0ece 0x1d42b580919a1e 0x1d3c03986b50ed2)) (q (w 0x116423f847d0ec6 0x1d7c3aa847d1272 0x1d65a8872e80e7 0x2d8c1fa85371d45) (w 0xa9c03a803f09da 0x17343b1876111b2 0x236203ac7670ed2 0x1da42e680750d12))) (q (q (w 0x30e43a540758ece 0xd0c001874d043e 0x116403a88d9054e 0x1da42e680730ec2) (w 0x1ce23f876700e2 0x15ac2b68091007d 0x1c43b4807300eb 0x1c623f87670d6a)) (q (w 0x1ce35a80750ecd 0x88c0f4814d0bc5 0x1d4c3a38c3916be 0x1c7c001874d0eba) (w 0x172c30b874b19fe 0x1d843b187690b9a 0x1d343b382ad056e 0x1e8203ac2a70006)))) (q (q (q (w 0x6ac14882410b42 0x172c32a80750e96 0x1d9c2e680030e9a 0x1c7a03ac7690ec2) (w 0x1d1c25240918452 0x72c38f875d0ea6 0x1c242e083270e8a 0x1d543af874b0bea)) (q (w 0x173403980750ea2 0x1a02039c7690ece 0x1d1203ac7510d12 0x1d7c2e0831f025a) (w 0x1d12049c0710eaa 0x24c03a40959672 0x172c2fa86750e12 0x1d3c3b387690b9a))) (q (q (w 0x23f42b2407580e6 0x1c42078a431a22 0x15ac2b6803f002a 0x1d63b3876900ea) (w 0x5410f8d4d0aa5 0x2a6c298803f117e 0x1d7c08283eb04aa 0xc543b385cd00e2)) (q (w 0x1da403a80030ea2 0x6da039c0730e9e 0xea407886b5015e 0x5c434883d70006) (w 0xddc68880831636 0x1c452180c51162 0x56203ac015095e 0x1c7c0b78751116a)))))) (q (q (q (q (q (w 0x1c452180c500ea 0xa9c00a84af0e8a 0x146c5c5891f0536 0x1d543af810506d2) (w 0x1ce039876900e2 0x31414140758b8a 0x1d8c5ad83770eb2 0x1cc03884ad00ea)) (q (w 0x9d42b78ab28127 0x15743b3838703fe 0x16ac1e885090a52 0x247436289f11382) (w 0x29d435786ad0ad6 0x11441fa849d0de2 0x1d8c27683b10126 0x1d1c5ad8377072e))) (q (q (w 0x24e43b0803f0ea6 0x1d7c03884ad0eb2 0x12ec03a80730eaa 0xe6c510407380e6) (w 0x2d0c3404093802a 0x31942d840b9862a 0x2f619a81588177 0x27c42e4853113e9)) (q (w 0x30aa060cbc70d5e 0x302c01f40fb83ce 0x174c0458766821b 0x1d6c08bc5cf0ed2) (w 0xd1c08980fc825b 0x3f60cc8003068a 0x24e4245839f0149 0x389400b80f500d2)))) (q (q (q (w 0x130c2568bf9027a 0xc0b683530292 0x12fc4778199127a 0x22c4de8c22814b) (w 0x29600180a50227 0x118c2cf86290e05 0x1fa09ec3dd0ba6 0x4f41208309028e)) (q (w 0xa9c05288ef005a 0x30fc3f8407f8006 0x454184824107c6 0xa9c052802d00fe) (w 0x353a03fce470006 0x56430885ed1a92 0xb9c03f87fd01be 0xc072802d054e))) (q (q (w 0x1fe00181131846 0x30f2052c2df0509 0xc045802d1932 0x7742f68e408227) (w 0x6ac0ac85ef0c22 0x29ac12087a0827b 0x4f445087610572 0x394045807f0226)) (q (w 0x194a089c00317a6 0x338a09ec295053a 0x74a0a3c75b01a6 0x152409b87a10606) (w 0x245c0a4c3430472 0x3b20a6c11300fe 0x132c3c880f5085e 0x14f463781f30016))))) (q (q (q (q (w 0xa0412d827f0b92 0xc2411c804f05d2 0xd140b6814d0616 0x44c29289170686) (w 0x16d4001893d00fe 0x1fe045865a809f 0x46c15c81e5014d 0x12a416e888081db)) (q (w 0x25ec069802c81eb 0x31ec08f831f05aa 0x22740d5865f0f0e 0x42407a88730ec6) (w 0x12400c8e550496 0xc3fc85950116 0x2204447884b004e 0x4a405340f58952))) (q (q (w 0x42601380030ff2 0x422089c2670909 0x9c00187f90496 0x18442f680ec8213) (w 0x59c3c38d51019a 0x223401380030ff2 0x3b625488811092 0x34c44e81ab0279)) (q (w 0x12140898459005a 0xc3fc82b901da 0x2204447884b004e 0x269c49c40ed8952) (w 0xbc076876302da 0x204c07a89e10b9a 0x2204447884b004e 0x29c3b140ed8952)))) (q (q (q (w 0x44c120811502da 0x13c183830b1caa 0x212c00187f90b6a 0x9c2548881111e) (w 0x3d66358344814f 0x173445380191172 0x9c07680a71152 0x29e254888103ba)) (q (w 0x1fc40585cf005d 0x1fe05381e7004e 0x3b625684c30779 0x44e14a81ab1021) (w 0x3b605381e701d9 0x4dc07e84810265 0xd1c330825d039e 0x3b40278307068a))) (q (q (w 0x3b60ee80270006 0x3f642b85cd10a5 0x4f60ce81970ce1 0x140d180c913a5) (w 0x18ec301821b007a 0x1ffc461878d0d66 0x9c001889910aa 0x1605381e902f2)) (q (w 0x142e683ff0f15 0xa9c13e8305022a 0x19c40b1826f068a 0x259410f8239047a) (w 0x130425583cb00f6 0x4f450b818d077e 0x11f423b88b901fa 0x9c23f848100e2))))))))) (q (q (q (q (q (q (q (q (w 0x116407680a703ba 0xf663c8026800b 0x19c411c81d70691 0x138401388b9007a) (w 0x1a7c326808c80e3 0x39cc1fe8bb50d4e 0x350c06981ab033e 0x1244dd8cbb1a62)) (q (w 0x22e410f80270006 0x124c001802d08b2 0x774076800500e2 0x33440138347004e) (w 0x3b40ee802700e2 0x1c620d8650800b 0x350c0d584ed052a 0x2366988be301a6))) (q (q (w 0x1ee401f83fd0681 0xf643b7818d00f6 0x26ec07e86b509d2 0x19c2064c027032e) (w 0xf601388b9007a 0xa9c16f82e70119 0x22e41a280270006 0x32401e8049004e)) (q (w 0x1407680a703ba 0x2366b38104807b 0x24c013800305a1 0x247c04680fd027a) (w 0x22e401e802d09d2 0x3b40ee80270006 0x9144e94005800a 0x68c0d4803d849a)))) (q (q (q (w 0x1b22064c2950526 0xec0ba837f004a 0x93467f89d30e56 0xa5c15382ab056a) (w 0x9c0698071052a 0x6ac0f38803101a 0x1d3c173830c804b 0x2840248027004a)) (q (w 0x232012c1e71022 0x94016847f123e 0x19240508049076e 0x9c00180ed000a) (w 0x1f12002c0a703ce 0x3344012c7ad0b9e 0x9c45c808b1376 0x31740e781368077))) (q (q (w 0xec4c98345068e 0x1403f80271172 0x17b4089400583ba 0x278415c81590c22) (w 0x1fc0b680190e9e 0x1405381e7004e 0x1c64e38a6a8077 0x333a046c03b03ba)) (q (w 0x1ad46a482970482 0x17b40ee800317d6 0x9c01d81590c22 0x22842768dac8143) (w 0xfc01380031a92 0x56430886c30142 0xaac2f586d10572 0x23415a80a703c2))))) (q (q (q (q (w 0x13541d240a182f2 0x2842da830b0bb2 0x20c00281dd0662 0x9c01d82b901ee) (w 0x29c0f082ab0c32 0x28604682b502f2 0x34e43f85cf1145 0x87c4d780ed8356)) (q (w 0x28404580190686 0x9c002808d054e 0x21542e7883a811b 0x286013808b0032) (w 0x3de1a7835107ad 0x1c2082c613123a 0x173c43d40718572 0x22c00c81139132))) (q (q (w 0x9c0468071112a 0x1c601d800503ba 0x9c0018c290529 0x15a4223802c811b) (w 0x514120891308b2 0x30a401282970a3a 0xc5f586b510fe 0x22c35085ed03ba)) (q (w 0xb9c61180050032 0x9c42fb4145804e 0x36b414b814d8d9a 0x21fc21a8c29037a) (w 0x1d6c0468145007e 0x29c0f081790006 0x44c2ca86c30bda 0x9c04580050032)))) (q (q (q (w 0x7140a68dac811b 0x6ac72684ed052e 0x5e401f80c91146 0x44c2ca80a703c2) (w 0x9c04580050032 0x317c489802c8193 0x2fac45180250a3a 0x45c1738c230192)) (q (w 0x22c00c808d0b9e 0x9c00281dd0006 0x1d9a046c6c30bda 0x264c0b687690b9a) (w 0x5b40394117804e 0x5266118148828b 0xc2c1208a67054e 0x1c40468117060e))) (q (q (w 0x1844309891d020a 0xec00281dd02b2 0x174c39a4071804e 0x8f426c874102da) (w 0x17b414982a70686 0x90408a81550c22 0x9c183830b0116 0x8f42e78734811b)) (q (w 0x9c5fb83430192 0x1b0c2f680050142 0x190411789ae8143 0x28401281b90bf2) (w 0xa5414b82710d6a 0x9c1988c2301da 0x264c05381e102f2 0xec038808d0226)))))) (q (q (q (q (q (w 0x2862f681dd000a 0x28415389c70525 0x2860ee803b0bda 0x286050861102b1) (w 0x2840b7801902c5 0x9c01d8071011a 0x198201dc00503ba 0xc2c0a480718b8a)) (q (w 0x1ff42e687ff009e 0x23601380030032 0x1fc44cb85cf029d 0x9c00187e5011a) (w 0x2fdc200803e811b 0x28601283f506ee 0x114422a856b0d6a 0x308c288851d1146))) (q (q (w 0xb9c489848712be 0x3264c980270ed2 0x15ac35a80a101a5 0x144428e845108aa) (w 0x244c243895f1846 0x3242e7875b05ce 0xc2a050c0271326 0x55a064c0270292)) (q (w 0x26ac0d582911292 0x90408a80c9054e 0x284183830b0116 0xb406680c5028a) (w 0x14046803b01be 0xc0ee80a703ce 0x5b43a740c9804e 0xec06680c900fe)))) (q (q (q (w 0x79c002808d004e 0x1c2002c1dd014e 0xee013804f0006 0x9a038c6cb1b59) (w 0x12a4440407f825a 0x238c45d8e4c811b 0x1fc42e787fe814f 0x29a064c0270006)) (q (w 0x153402d40a7947a 0x34c06480a7007e 0x264c01282df0502 0x9c1198239043e) (w 0x140468c7300b7 0x37c4cb40a78502 0x23fa076c0270006 0x23402d808b014e))) (q (q (w 0x9c11c8233000a 0x31cc2808e2680b7 0x29e01382390466 0x9f465d864f1a85) (w 0x9040028003054e 0x9c1198239043e 0x1ffc2e687fc820b 0x45c26280cd0227)) (q (w 0x4b601380030032 0x16c0538105068a 0x16e10f8005004e 0x380a053c0cd00e5) (w 0x9c00182690216 0x37c4148410584fa 0xc4cb89ab0356 0x904002808b004e))))) (q (q (q (q (w 0x16c0138343054e 0x13c4b08a648217 0x9a413580b3020a 0x2ce13e80270006) (w 0x1fba03ac0750709 0x59c3b88bfd095a 0x6da082c0270006 0xec18181f500ce)) (q (w 0x155402489bd009e 0x9c001816d0166 0x1f9408d83008077 0x41430789290076) (w 0x2cc03a8a6b0ee2 0xa9c085816d02ce 0x9c00183470686 0xee02d8241000a))) (q (q (w 0xc08b8a6b0225 0x322033c019004e 0x264c173807f14d6 0xd1c1a182a700ce) (w 0xec02d8241004e 0x3340398bd28077 0x9c001811280b7 0x202c2e9881680cf)) (q (w 0x202c2e7881880eb 0x286050802c8167 0xb9c085c2cb00fd 0x3240d58343054e) (w 0x282089c0271326 0x26bc3eb80c5019a 0x32404680270006 0x1e342e7877e8143)))) (q (q (q (w 0x1fe4c2807e828b 0x15ac2c284bd007d 0x51403f80bf014a 0x17c405080b30cfe) (w 0x8cc47180250c72 0x6ac089821f0472 0x23401d8005004e 0x9606980c91326)) (q (w 0x6408b8a0300cd 0x228c2e688a080ff 0xd1c00c807f0143 0x660128005004e) (w 0x350a03fc0150059 0x4b4119823919a2 0x940028019043e 0x334465d40a5804e))) (q (q (w 0x87c09680a50356 0xc01280050032 0x3d401340b3804e 0x33445f48e72817f) (w 0x1242768027033e 0x29410b863313ee 0x8cc11c80b3017e 0x64012821f025a)) (q (w 0x229a024c005004e 0xfa052c8a90b9a 0x13b41bd807f80fe 0x126c1d88be907ae) (w 0xfa059c0270006 0xfd427680bf8ad2 0x11640168ac30cc6 0x1dbc25584e9197e))))))) (q (q (q (q (q (q (w 0x1b0c34780b300f6 0x18d431c89f70d42 0x1ad405088e30c66 0x87c096803b0006) (w 0x19c07e8005004a 0x9c00c8233027a 0x22e200cc049014a 0x6640c98c230072)) (q (w 0x214a012c08b0006 0x42a01cc83d0ba6 0x8e41a182a705c6 0x22c4cb89ab0356) (w 0x12600c80270006 0x14aa033c23b0a59 0x6ac276821d0da6 0x2562050c9ab00f7))) (q (q (w 0x9c045893d0072 0xc05089968073 0x9c045808d000a 0xfd41dd40a18032) (w 0xfc1cd8569005a 0xe435a89ab0142 0xf6403383b10282 0x265c046803b000a)) (q (w 0x64013808b0006 0xfd407684448073 0x238447f85890ace 0xb41bd8ca90a22) (w 0x1a8436181411816 0x1aac01f86350762 0x26ac0d5807b043a 0x23401d80050d6a)))) (q (q (q (w 0x22c0248003132e 0xe601c8019004e 0x15ac3d084d700e9 0xec4d584ed0b92) (w 0x87c0018997011a 0x23fc5e8803f000a 0x12401c85310466 0x19e00c80270116)) (q (w 0x23bc2e48ccb11fd 0x1d62aa80270116 0xeec0168c0b0029 0x1ad42b489ab07ea) (w 0x14c40338075007e 0xc4cb80490072 0x9c00c808b0076 0xd0c0b682ec8073))) (q (q (w 0x1260138003068e 0x19e5e880270116 0x8cc0e6867f188d 0x540278067043e) (w 0x9c5e884ad0986 0x1401c854900cf 0x28cc4e140758032 0x1a45e985ef077a)) (q (w 0x15941ad83f5031a 0x12ec2618015009e 0x140018589095a 0x24f401c80270076) (w 0x14f403a80490032 0x9c045800500ce 0x302024c0190072 0x7d41838805023e))))) (q (q (q (q (w 0x5c42588390ef2 0x1d8a033c0190076 0x4a406088a70212 0x1d601380190116) (w 0x21c43ac82b913f1 0x1d43f7887310ee 0x9c00c808b0006 0x1ec40840758a62)) (q (w 0x1d43d088130fca 0x171c033818d00d2 0xc25684bb0986 0x13fc01d8005004e) (w 0x6429e853f0a62 0x19e024803f0072 0x87c10c84490c71 0x12b42c7854b0686))) (q (q (w 0x1425d85c90986 0x640e880390116 0x12403380270076 0x1cc48381048093) (w 0x17bc31c8bd30be2 0x9c0b68003043a 0x241c039835c80cf 0x12b453887ee80d3)) (q (w 0x4143b8860f1302 0xd1c013800302ce 0x6401c80030ff2 0x1d601380490472) (w 0x16203dcab7004d 0x92405b806b076a 0x26c411182930486 0x222442288110f0a)))) (q (q (q (w 0xc1bc8d07113a 0x6a40d581770372 0x17b430782a700ce 0x184c46882190c22) (w 0x64c1a187a100d2 0x5bc0b682390076 0x1d403d802702ce 0x1401c80190092)) (q (w 0x6623f8686800b 0x9e2fc86650659 0x271201ccca90059 0xed4297403b814e) (w 0xe4c01f404983d6 0x1600280e480b3 0x1430a4067953e 0x52035c11500d3))) (q (q (w 0x144d94075859a 0x23600288e880f7 0x141fe856d16c5 0x11609180448143) (w 0xfa052c40f007d 0x23dc01f40a78ace 0x2de002833c8167 0x9aa060c005066d)) (q (w 0x1426d40c98aaa 0x3b62c0803e81a7 0x167207ac0050b35 0x103401f40fd800a) (w 0x42600285bc820b 0x1372085c0050b7d 0x142e04113800a 0x4b6132803e822f)))))) (q (q (q (q (q (w 0xce209ec263007d 0x282401f4141800a 0x5262aa89ce828b 0xfa0a6c00514b5) (w 0x2b7401f414f948e 0x57e5b2803e82b7 0x17d20b1c0051509 0x1446c416b800a)) (q (w 0x5c600285ca82df 0x2a5a0bac0050e29 0x14349419f800a 0x7360028842836f) (w 0x2a1a0e7c7b9007d 0x22c401f41d1800a 0x75e595803e83a7 0xfa0f2c00503d9))) (q (q (w 0x15540e441eb981e 0x7b6606803e8393 0x23720f9c5551675 0x2fdc01f41ff800a) (w 0x8665cb803e842f 0x2d8a11dc00511bd 0x25f401f423d800a 0x926688803e8487)) (q (w 0x1c3a12acd0f007d 0x1554681425b800a 0x98e2aa8c4c84bb 0xfa132c5551a09) (w 0x2b8401f426994fe 0x9ee2aa8c4e84d7 0xfa13fcd41007d 0x34bc01f4281980a)))) (q (q (q (w 0x7660ec803e8507 0xfa142c39b007d 0x354c01f42939a96 0xa866a6803e853b) (w 0x22fa155c0050dd9 0x142be42b5800a 0xb2e0028c1c8583 0x26fa168c0051bf1)) (q (w 0x1461c42d5800a 0xb7e0028b3285bb 0x9b2115c0050455 0x1554108426d8aaa) (w 0xb8e2aa88ee8423 0x386a172c0051bd9 0x155420e42e9800a 0x30e00280c28607))) (q (q (w 0xfa057c0af007d 0x145af4015802a 0xc1e0028776860b 0xe72186c6c1007d) (w 0x14244431f8aaa 0x7f600281fc865b 0x2c3a0dfc555037d 0x142734335800a)) (q (w 0xde0028036866f 0xfa19cc555082d 0x75401f433d8ac2 0xd064c6803e83ab) (w 0x10aa02fc05f007d 0x143de43458aaa 0x25e04b803e868f 0x381a1a4c0050921))))) (q (q (q (q (w 0x145bb434f800a 0xd4e0028b2686a3 0xfa1aec0051b85 0xd401f436f899e) (w 0xdfe0028ac8806b 0x34a21c2c005084d 0x1432c43898aaa 0xe5e2aa858c8727)) (q (w 0xfa1cdc5551765 0x1469940d181a2 0xe7e4b7803e873b 0xfa0c8c5550321) (w 0x61401f43a39756 0xe960028b1e830b 0x23aa1ddc0050b05 0x50c01f43bd800a))) (q (q (w 0x63e0c7803e8287 0x232215fc005057d 0x146d843cb800a 0x9660028258879f) (w 0xfa1e8c0050949 0x1454c43d38806 0xfae00283fa87bb 0xfb21fdc0051b29)) (q (w 0x1420c43ed800a 0x1554002802887fb 0x10062aa84a08053 0xfa118c0050461) (w 0x1424b44039486 0xf3600283cc881b 0xe2a109c0050425 0x119401f438b800a)))) (q (q (q (w 0x1060028040881f 0x30da088c0050221 0x1405c4417800a 0x24e049803e8173) (w 0x51a002c00501f5 0x1d401f40fb8aaa 0x1d6702872c807f 0x51e41483951041)) (q (w 0x45a20cc0a518b5 0x13b46bf441b8ad6 0x118c43b441d836e 0x121c078442590d6) (w 0x109e0b5866a81e3 0x204c4088e4d0fc9 0x1f9c12583968853 0x20ac72687e68857))) (q (q (w 0x92c1dd442d9052 0x11160a687f0885f 0x532223c45908fe 0x11963f8844988b2) (w 0x99e3f587f504ce 0x1f9c57187b50fe1 0x296454d82a7064e 0x111c3fe82670ffe)) (q (w 0x76a133c77108b2 0x12fc24541db86d2 0x11243f887eb0fea 0x124c5e9436997a6) (w 0xda61338368888f 0x11641b480670fed 0x2862033c267005a 0x1fbc3fa87eb0956)))))))) (q (q (q (q (q (q (w 0x116404686a5176a 0x1fc21b4c267005a 0x11641b4846995c6 0x11a21b4c0670ffe) (w 0xda422387ff08b2 0xf921b4c26700ce 0x2684085821f0a62 0xb221f2c511064e)) (q (w 0xf9434583290656 0x1fcc5e980cf0916 0x1dc43f587f50f26 0x1bf407a81c50e12) (w 0x99c016866702d6 0x1ffc1b487fd14b2 0x1fc403d845900ce 0x1fd40b040678892))) (q (q (w 0x99e03381c58fd6 0xa9c1338d9b0d11 0x19c22c859514b2 0xb265e9807a84cf) (w 0x99c3fe847f0926 0x99c26187fe84cf 0x49c0ab406780ce 0x19e033846484cf)) (q (w 0x1d32194c4270181 0xb404685f107ee 0x1fd43f58a910396 0xda61e887c68657) (w 0x1fd403d8cfd17a5 0x1fcc1b443e58fd6 0x1f9c39487e90f26 0x520b3c32b02ce)))) (q (q (q (w 0x247c5ed432b895e 0x1fac3fa81c507ca 0x8ac70a416782ce 0x20bc3a0808906d6) (w 0x214444a87bf0f16 0x5ac0a6866b08c6 0xda6231814c838b 0x22821f2c6c5036d)) (q (w 0xb445387e107fa 0xff443f4427850e 0x3941b484479102 0x12b4143802d084e) (w 0x277449f830686d3 0x4e449281830702 0x39410f8e490616 0x23842a982410502))) (q (q (w 0xa1408680c50156 0xda40528d170542 0x66414389590d6a 0x12d429f819b0326) (w 0x6ac4f682f88307 0x45442388b90f9e 0x51406284990206 0x12c40cd8d170756)) (q (w 0xd6c1b184b5095a 0xf8a081c18306b2 0x15ac186804f13da 0x20f4081802d09de) (w 0xa1c256818310a6 0x2db2081c53f04d6 0x186c34b86cd0872 0x8f41c3842106c2))))) (q (q (q (q (w 0xe3c36189c113e2 0x5d40db84ed029a 0x212c41e884704b6 0x60e2ca834d1082) (w 0x16c439682a70425 0x154c11a8e49041a 0x66412d83d907c2 0x19d428d819b0326)) (q (w 0x38641e7420d82e2 0x84e28d853f0aa6 0x16c407282a705a9 0x208c10989e50e6a) (w 0x256428d84b1041a 0x12b4277856b0306 0x19d429f819b0936 0xa0608182e302e2))) (q (q (w 0x1d6c41182b1079d 0x22cc24680d30aa6 0x146c25a828108b2 0x13bc2b5818312b2) (w 0x66c29f849b095a 0x40c171816b0d6e 0xa061f78b9a8307 0x40e081818304c5)) (q (w 0x32220c1c44701c9 0xa86265879107d2 0x161a17cc51b0501 0x201427681750496) (w 0x208a183c84b108e 0x22c29f8213041a 0x454502835c841b 0x3241d88bc709da)))) (q (q (q (w 0x20e44258847060e 0x15ac1068b4f0036 0xa1c0cf89810b92 0x14fc135819b0332) (w 0x2202106c4c30206 0x96c48e886b18d2 0x40c10683d9036e 0x53441e420d8986)) (q (w 0x53435080fa8427 0x2e14246802d02ea 0x131c10684590426 0x66c143826b0986) (w 0x98c07dc1030a7e 0x208c1c2807e841b 0x834261816b0d6e 0xb203fc2870206))) (q (q (w 0xf6400a81130306 0x3f41e785110aa6 0x232c35b807f0566 0x130c081817502d6) (w 0x14fc10685c90ad6 0x144401c407f850e 0xe61438281002a 0x8ac15483e7065d)) (q (w 0xd3c3a082d50452 0x19d431d86c30072 0x22845a7817102ea 0x1efc429882f114e) (w 0x16d4072807f112a 0x40c0fc819b050e 0x14fc10680fb027e 0x13942654025804a)))))) (q (q (q (q (w 0x1fe1b183651912 0x5b43c886a31911 0x10cc03f8c2305da 0x14fc0c981990b92) (w 0xa1c45c82330116 0x208a03fc0250206 0x74207dc335038a 0xc4c4b5418381be)) (q (w 0x1b44116857e841b 0xabc30c85eb0dea 0x8946e642138552 0x6ac26681ab0457) (w 0x1b0c0fc833501ca 0xa24266422d82ea 0x5ec122822d0426 0x16d42e4856b0ab2))) (q (q (w 0x2704361853f03f2 0x1c346417b82ea 0xb2c175851b0b4a 0x6441e581dd005a) (w 0x15ac2c580e50356 0x13b41db88730b92 0x165429f828702f6 0x7740df40078206)) (q (w 0x20ac276882b17d2 0xa1c00388211002 0x1fc0db89f10332 0x29c443840078206) (w 0x98c003889d0f0a 0x40c012819f1302 0x1e141068828800f 0x30bc109417b99d2)))) (q (q (w 0xacc08f817910da 0xc4c1a389f305f6 0x19d412581f90b6a 0x270436181710be6) (w 0x1fc003817b02ea 0x10aa08fc103004a 0xa1c08f85c90ad6 0x47e003807f0a7e)) (q (w 0x14fc2e4856b00d9 0x5d44e0817b023e 0x1fc01280070496 0x258c11b40078206) (w 0x47e15983a480db 0x1cb40e782350541 0x14fc0c9882307f6 0x17b8d6a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1581239),(2,2535566149850446600698311792255010),(3,139099831689271),(4,14794586003383372562438),(7,1026919682631073927),(10,14631493746),(12,1121520016703504584),(14,810742502202146832),(18,139099832033335),(19,2515266398205728086472866987835426),(20,981848498159411250),(21,515043206896254627164032450700),(22,14362787926),(23,1135009369000632363),(25,68915671629080378624761991),(26,12550840434),(27,1360189354261479471),(28,59487739999844059140753386599445094447),(29,123705259122711),(30,19109822904843713564198842739080888326),(31,68917073721247615037874290),(32,120410616897616),(33,1121496924475826326),(34,157236270391315),(35,100614307520609),(36,1630361895557357579),(37,1135026965348057115),(38,16617317561419301641822431885672923142),(39,139102583791803),(40,2312442299146564760276648040136722),(41,1139534413333717165),(44,75264635300050911911919730),(45,1013409981917487127),(47,139104932864114),(48,292766415130648598),(50,1288129559455555638),(51,119309226369078),(52,26),(53,155),(54,792356586808465621361402019936),(55,8412728727937257570457),(56,117279012911864392695742502),(57,123709487775768),(58,9150449851753615007760),(60,3357559653233391280150),(61,22),(63,139101174341687),(64,1026919683100868776),(66,981884784526180375),(67,136902151151792),(68,123314123386405015691821122),(69,16980582593),(70,428),(72,5608458752491461664792),(73,8412728725739241226354),(74,1288115265535959064),(75,626472923923307568365598613618),(80,4612231017210795745367),(82,120410953375858),(83,1099002567986659442),(84,7896044216647773003834),(86,120409073836179),(87,124255217016946),(89,7158178972145177116786),(90,9150422813657874776121),(91,175926222979120),(92,114859759901112008570314811),(93,9187523502580646174871),(94,1504359520201793616),(95,124258908258418),(96,1441187618913452080),(97,1116993323237687393),(100,819754100241612915),(104,9187464955233519591538),(105,23623114840),(108,11437373171306787553299),(114,46),(115,1121496923670519943),(118,139104933027954),(120,75263639126312641648279686),(121,616563056342643179739413627014),(122,1693419988130267224),(123,2736195),(124,183633073324112),(125,337597330264061858118026259113480137605164),(126,1693419988130267192),(127,9335079445720152088721),(129,139102919172151),(130,120410819158130),(131,12618090917005437362198),(132,208915598835820),(133,1711436585663037500),(134,1017933926738837618),(135,972895729361543321),(136,6107512851),(137,23623114832),(139,208915598835772),(143,66524816048183),(150,102816350888050),(151,707150362641645626),(152,11437499272096353927190),(153,9335065929974877135021),(154,120409073991837),(155,1139513522142937256),(157,120409610993820),(158,100617327632498),(160,175926223011896),(161,66195551420748845068066905),(162,986406529451376754),(163,109415830320294435230318634),(164,9298280537014675341427),(165,2312442300355490579888528234397719),(166,794712),(167,124259512524914),(168,2312442301262406305528384630046738),(169,8265105217604838694970),(173,9298276030116244635762),(175,1139534964968824946),(176,1026944423119003801),(177,606278),(179,123707273224246),(181,413),(183,66528238829624),(184,432),(186,420),(189,5132063715691247709496622369882176),(191,1761493),(192,30239925518358),(193,5838921754),(194,76473745596113477034147954),(197,14905419600110310195234),(198,1026944424327389378),(199,1017931725836279922),(202,138553095848011),(207,416),(216,247603725700719154157431570448),(217,10847144912192706764806),(218,1121499123834757255),(219,424),(222,1612345298024603689),(226,41209962478257110346344394412121260076),(227,139103322046492),(228,6863013036624933077107),(229,8412728725738234290321),(230,7181394002),(231,15168348274),(232,213014),(233,986407080079966322),(234,16376160370),(235,1121515066753458290),(236,1049459124130234482),(237,1117015867454496920),(239,64473683330876377718920003313610309666),(242,517970588104065111),(245,68312389450507019835555954),(246,1017933926738862194),(247,10994736881380184383498),(248,9150449853955188408377),(249,6863013045421294633075),(250,11544125578),(251,11437665903633299292207),(254,130869909619371662828232738),(255,6510280784),(257,75264044999724857205956753),(259,1414190210337841178),(260,119859250954267),(261,11806479223652350386231),(263,931005870987166365753912754266),(264,7785422317698141044851),(265,33801217365467661710456948560858443338369357676578),(267,1121520564580032626),(268,559615093345517799776568885302),(275,792356586586802898517442912311),(277,3991996743188942522144407684479892077878231074),(280,1837523630058651673),(285,517972787932479526),(286,63779392733266),(287,4966629398),(289,1139547610090455154),(292,986407080079450226),(295,1135009371148263485),(296,11289668611578937106450),(297,11289920813158069854226),(298,1099002568590942322),(300,35737282355225),(301,794704),(302,1135043460908097651),(303,102816619380883),(304,100062403944471),(306,76171477031524700146016371),(307,19193880587),(308,1099002566443196530),(309,139104932954226),(310,6863017558368784285811),(316,1135044009792184435),(317,1139547061005746291),(319,1139547610493157490),(321,986406527370879090),(322,986406529921523826),(329,8412701704137785655410),(332,14362820694),(333,75264192587205291147804856),(334,1139534963089514610),(335,1121499123901980838),(341,481918149437308975),(346,4362567728),(351,960756330244797695200795787298),(352,931043344219167655751412285492),(355,15637946552),(356,14362787992),(358,8412728727937257513105),(360,53332421566523),(361,1121530462734835865),(363,120410953146515),(366,56628540211247),(367,7707625169460216035142700422987842),(369,139101174341747),(370,35737886384145),(372,6107389974),(375,1139547059864403996),(379,136904567431383),(380,1121526063077630097),(385,8043748772530420236403),(386,56628540203050),(390,107214867447922),(395,1116998822540869784),(397,8043645190834743615543),(399,136902151053427),(404,35738154893360),(405,123709487816818),(406,23623114829),(407,2515266397298923014271456770277404),(410,4362534960),(411,15975704609032015052847),(412,8043753310219270684787),(413,981886985562406939),(414,1139547610090717298),(415,1288135056745488448),(416,1139547610493419634),(418,1135041810433212531),(419,1441187618846343197),(420,517946396431958042),(421,106115221364881),(424,63229099991127),(425,745501),(426,29922832695026112912244742),(430,58830449360938),(435,68727597850732),(437,175926223011888),(439,102816619380850),(444,819734300173066256),(447,483357),(449,13423403142),(450,193522167455831),(451,1630361895557537869),(452,9298280537012527595635),(453,37782879758955350617096239),(457,828762940777127962),(458,13355960682153648021546),(459,864754907847589938),(461,981904029939548275),(462,63779392602162),(463,15369388146),(464,68727262249057),(465,1121520566325100658),(466,4362567736),(467,9187505493131885347010),(469,14497276099),(470,37480722136060135406370850),(471,3408064),(473,247615514018863101733507317766),(475,102262299713594),(476,12175328519691929477130),(477,481917599077490714),(478,745531),(482,100063276458038),(486,435578046347548528560927475474117658091526),(487,11878801464),(488,3689646088054599073809),(489,626472923923352609860101800050),(494,481918149437284378),(498,359),(499,91277847448039477437923375),(501,34760565381078105924845602),(502,4612208468973471481882),(507,19193847833),(508,15637995654),(509,794641),(510,481941790816395311),(511,7181393949),(512,1666451723256750181),(513,986407080079573106),(514,12470404365078758055954),(515,105563585994816),(517,7969961829223347151000),(518,130869909619371662761017361),(519,986406525491798130),(520,534855084482554342030001234066),(521,1837534625711849512),(522,136904298913987),(523,3154460710),(524,986406526230020210),(525,208923651973180),(526,517973337956999210),(530,9150593986729276547159),(532,108205723864023092169228335),(534,108205945224951976683896879),(535,4243233054552609906714),(536,157244794028188),(538,123153020641376),(542,119861130297408),(543,14905446625006609326090),(544,9187577545778121031874),(546,123157516845110),(548,1777761),(549,123314123386405014953541657),(550,3506368),(551,118761685803158),(553,2351296),(559,1121520016971055169),(570,1116958686003912803),(573,8412692696941886718105),(591,1134992874849968189),(603,1026941124987076765),(612,972895728287670422),(625,8412584595154512593049),(649,9150449852302700060736),(651,1621353597059530792),(656,136355079848104),(668,32947139636544433371283490),(669,1639378441399271468),(672,119861264703688),(698,123159932829755),(703,921139219441970303187357696050),(712,2515266397298923009767857142906908),(713,1135043461982617780),(715,111833681617250121631350834),(723,1572886),(729,1121523865061097589),(732,12765664862997775466522),(746,9335174025162094411952),(749,14351864145614343323654),(751,14499438098204019736582),(752,14647012050793696149510),(753,14315123789751604543522),(754,2312442300355490579888528234397714),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,3449143),(760,3514655),(761,3547451),(766,1121522214183026840),(770,1825580289944514897476308764278790),(771,3350811),(772,544999333096521784),(774,3383583),(779,3547423),(780,14794739135668052885538),(781,14499591248083033849922),(782,3186983),(783,3186987),(784,3318099),(786,14942313105852063088706),(789,3350823),(790,3350835),(797,3547439),(799,15090724729621026455581),(801,3186995),(810,3547447),(819,9150404784419448447030),(820,8120967193),(826,3547457),(827,80273610948710),(832,1441220604597854264),(833,15052993570294320398402),(835,118761685926088),(836,1116998272919207993),(839,3514703),(842,3187027),(844,80273610948714),(846,3383639),(848,3449175),(850,3514711),(852,1747464832456163372),(856,3514715),(858,227),(861,3514721),(865,3449191),(866,3481959),(882,11806479192865622130736),(893,8389402704),(898,972895727079088202),(950,6369444173129812637842476311650351),(967,819738705199775883),(968,123159933690012),(970,819735405792378934),(976,12550815916),(978,963869287847886934),(980,972895730502393991),(994,1135006073687965820),(998,13208413748962376736809),(1003,19193847863),(1120,157236270161942),(1125,3449209),(1126,1008908577555570715),(1128,3481903),(1129,563016480384884795),(1137,11142297321521979711530),(1148,282280554095039643588122443794),(1149,11437526296992653131814),(1153,2482202),(1160,864759304619245632),(1166,3481935),(1172,3416379),(1177,1134987379708313724),(1178,1338782651207984607975840436797446),(1180,1139536065151434946),(1182,2072805),(1196,1139536064748781762),(1197,9150593984536427307062),(1198,3416445),(1201,9150593972441799458873),(1203,14315123807345938333762),(1210,1008926173768187931),(1211,14430003350),(1212,125906296438807),(1215,1008926170479853643),(1216,3416411),(1220,9335174021313803600056),(1233,837755299443515453),(1240,102265051201563),(1243,16711983288),(1248,3449203),(1249,981884780365078567),(1253,102816753819802),(1257,2170465435547780508135207559380998),(1259,1360145915297783846),(1260,13651153631026661179442),(1261,1008892084880891931),(1263,193522167455817),(1266,1026937277300359313),(1269,11806461178466844139537),(1270,1116999922856960055),(1271,74961665921321318558793817),(1272,3481963),(1275,3416427),(1279,14698438810),(1280,13355960682703672369243),(1283,1116998270905163831),(1285,968374537145180294),(1286,7084252354570109820987),(1287,118211594215559),(1289,118211594494102),(1290,1103501219409182857),(1291,8412728726839155589314),(1295,183625354764368),(1299,105560834596928),(1303,233649442512938),(1304,1135012665723912256),(1306,100617260548230),(1319,120410617782426),(1324,563016481593032760),(1326,9150593984536695742522),(1330,1121520016703504534),(1331,30790016974870),(1336,190222692999197),(1345,194069171617862),(1350,517963990832963606),(1353,37480722140563735033741346),(1357,68727597850684),(1368,1121530462130856089),(1369,2454431560583041301546289728946210),(1374,136903694672041),(1377,1540287703315832914),(1378,157236001693722),(1381,1396163716999209010),(1384,11585037213481465954351),(1387,1121465033202081851),(1391,891425031574011810672575840326),(1393,8389402712),(1396,986403780672577675),(1402,52174511276858908223245567086349860904),(1407,11585037196439035723823),(1408,282270278373146871828672757766),(1409,15090724729621026455562),(1410,123617277192009961460531234),(1416,32989308600346),(1418,963872585039691799),(1436,19193618461),(1446,901329760961706433388141428779),(1456,12953297041),(1460,1378133375638200343),(1464,68723839295536),(1472,118761684885527),(1473,183625354764362),(1474,9187505488733838868674),(1478,1121523865061171353),(1480,14942272563556993163270),(1484,1441220608355999797),(1488,15570935984),(1489,76473745596115128784969922),(1495,6107578394),(1498,12618090910408166268950),(1513,117659959230487),(1514,15089733922307694616582),(1515,1711543788650373173),(1516,117269494144196338226946082),(1518,1639378441399312428),(1520,122105197422654854925770786),(1521,819754099772031030),(1523,981904030141407378),(1524,1630361895557619754),(1526,106114214731921),(1527,106115020095641),(1528,106114483224721),(1530,68725584175163),(1533,13356040359),(1534,19193880605),(1536,11437526317883373985814),(1540,118211594076294),(1545,2089335797133173826439968242941962),(1549,15369437304),(1551,11437499272096421175334),(1553,12953518253),(1556,1008906378531954727),(1558,9150404801458388541468),(1569,562985691509047338),(1571,837768498281513018),(1576,864790096045736000),(1580,119861130453138),(1581,120410617364618),(1583,1504258906900848657),(1591,11879669898),(1597,138553096478876),(1600,7969961829223346929810),(1604,9150648024434629542056),(1605,6510280769),(1608,13355929156955920621615),(1610,436884901674221593),(1615,1031447472318914647),(1620,13208337187767973240879),(1627,1121514518809747640),(1630,837769596718465051),(1635,136902150955161),(1636,1139536064748871880),(1641,13208386729564038815782),(1645,138546787311687),(1667,684577383084515351),(1673,123615100178949695544115210),(1680,1414163272303001629),(1683,1612345298024849446),(1688,810742502202212376),(1692,119857236893723),(1693,157244793782331),(1697,98967590600806),(1700,1116992771199459367),(1703,1396163716999208998),(1715,16711983320),(1729,14351864159359312551942),(1731,1121530462734844057),(1732,123323642009937538569273382),(1736,950361788171845811),(1740,123708011577501),(1744,14351864157160289263626),(1745,32989308665882),(1747,66524816007216),(1750,108816532174561988472799270),(1753,4036603678768488501333539082732380446903304226),(1754,2891802),(1756,19193585671),(1760,9187527987488173162550),(1764,75264044999732556740444320),(1766,59485386955573298366970991795922845730),(1767,53330676514872),(1769,110025605586145804856688682),(1786,1139547609419391129),(1789,68916815340722098231640220),(1790,1026919683100909713),(1792,15369650290),(1806,11142108172536653406235),(1807,981902378725490711),(1814,1121514517064655001),(1815,136903627448473),(1816,118477903405421912725274630),(1817,20267261987),(1819,65288783476248604570755222),(1829,1558347736121303098),(1830,108203104088588605979025455),(1845,12953264273),(1873,968389380955103382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576532 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c5d0821f0569 0x5ec3c881cf0a42 0x9408181930d6a 0xb20bdc00700fe) (w 0x5ea0c8c015038a 0x5ee003853f04d6 0x40c08f84071041 0x1d208fc07f004a)) (q (w 0xa1c50380ff07a2 0x1efc4288895074a 0x66c072811f105e 0x1fc003817b00be) (w 0x27b41d2881c823f 0x1fc0bd805f023e 0x10ec14a411f800e 0x39401686550356))) (q (q (w 0x73400a817102de 0x212c42989ed0cee 0x4400b801b1072 0x9ac03f8103050e) (w 0x14fc2e4856b000e 0xe4172874082f7 0x5d4361882f1142 0x4cc1e7843c8073)) (q (w 0x3f422c85110aa6 0x5d4465803902de 0x24e4072856b0206 0x1724219817b031a) (w 0x1c29f826b0336 0x474481403980fe 0x30b443b8d490436 0x4ce14382b30666)))) (q (q (q (w 0x20bc1de82b7004d 0x4cc412879b1042 0x16d4072803904ee 0x1fc012810303f2) (w 0x14fc08f800704d6 0xefc0fc8190804f 0x8d41438963043e 0x132c1e48c8900fe)) (q (w 0x1e440c985c90866 0x9ac0128103004e 0xb201cc0070a7e 0x8d401c801501f6) (w 0xefc1e48c89043e 0x10cc01387910996 0x1fc00385c904d6 0x7e429f8103004a))) (q (q (w 0xa4a003c2870326 0x7ac08680af0156 0xc2c1418c6e804b 0x182415386890686) (w 0x2e1450b87fd0fe2 0x15ac3f5845908f6 0x1ad43fa802504aa 0x23a013c0a5149e)) (q (w 0x1fd41f087291bfa 0xe454181128073 0xa6c2088dc88073 0xe43f884ad02b6) (w 0xddc1cc806300ba 0x9c12481d30f2a 0x293c1ba83a9050a 0x1fac0ec814f028a))))) (q (q (q (q (w 0x43409681ed014a 0x9e3fa86b5004a 0xa4a01cc4ab142d 0x34a013c7f5004e) (w 0x86412484591b6a 0x9401381150272 0x92401c87f10fea 0x943f581390432)) (q (w 0x9e35a80270fea 0x50201cc0c5066d 0x2834418405d8566 0x2a344374063849e) (w 0xc4c0e3889a80ff 0xca2055c36d062a 0xfc400e40af854e 0x67410f82290aa6))) (q (q (w 0x13fc27e819b032e 0x2ed4134880e803b 0x13ec306869d1182 0x1fc13440fb8a02) (w 0x19ac0a080ab101e 0xa9c3d280cf01f6 0x26dc17b875f08b2 0x140427d82d31ace)) (q (w 0x66c0cb886f18a2 0x172444d407f833a 0x9a444784ed0142 0x21bc27f850109f6) (w 0x1e946a1807f112e 0x2860cb819d0336 0x7406082a704d9 0x203c055816b0cd6)))) (q (q (q (w 0x66c0ce819718a2 0xfd45d740c181ca 0x368c0608241014e 0x28440780ab0252) (w 0x21bc628850109f6 0x2860ce81970336 0x65c628801d01c9 0x43a00ec19b033a)) (q (w 0xa9c162875f0902 0x5c433a801d016e 0x314403f88970142 0x1fe0cd819d032e) (w 0x2862fe84931acd 0x65c628801d1b4d 0x225c3fa819b033a 0xe4a03fc07f0142))) (q (q (w 0x7415a40a1854e 0x66c0cb819d18a2 0xc9c2578782803b 0x314425687c5003a) (w 0x1fc0cd819d032e 0x1fe120839e803b 0x2b0c14882a7193d 0x350c2f686a10356)) (q (w 0x1fd43d2817501ca 0x9a412a824107ea 0x13ec0ce839f1c02 0x740cd8501032e) (w 0x2ae0cd87a0814f 0x9740a484591915 0x270405582410ab2 0x223c6a184ed02ea)))))) (q (q (q (q (q (w 0x21f462884fd06e6 0x66c0cb80a7003a 0x13c41f5401d833a 0x74437883f0f5e) (w 0x306a00ec88b111e 0x17b414888fb054e 0x3946a181ab02ea 0x66c0ce819718a2)) (q (w 0xe7c13482410fea 0x7628084fb003a 0x66c62880af04d9 0x310a053c19d032e) (w 0x29c055c39f0482 0x314418a838b0fea 0x79c0cd819d032e 0x3142053c0e5101e))) (q (q (w 0x66c0ce81970156 0x275a055c80f03ce 0x27c12380571826 0xaac1ee835d0c76) (w 0x88405584ed02e2 0x223c6a181e7014e 0x74407831501ca 0x314441f84f10f8a)) (q (w 0x24f40cd819d032e 0x7417389b6803b 0x13b41fa823c814f 0x296422c89ef0d0e) (w 0x1f1426a836d0ada 0x66c6a1888f127a 0x2ae2ca819d032e 0x1954055807f0521)))) (q (q (q (w 0x66c6a181ab02e2 0xc3fa819d032e 0xb7203fc0e5003a 0xdb41f98553043e) (w 0x1fd427f84fd06e2 0x350c26a801d0006 0x1f640ce819b032e 0x225c153807e8157)) (q (w 0x2ac00e80a70696 0xa9c4bc8294814f 0x350c0b886550356 0x1f640ce81970336) (w 0x29c00e80030fea 0x306c15c807e8157 0x1fd4053875f0156 0x217a03fc01d0006))) (q (q (w 0x13ec6548cd304aa 0xc3fa81ab0a02 0xf642a940a7803a 0x247427f84fd07aa) (w 0x1fd416e821f036e 0x2ae00e800301ca 0x140c132803d0ab1 0x67405382550a2a)) (q (w 0x66c280819709f6 0x1b0c3fa883f09e2 0x7400181751382 0x21f417b889706fa) (w 0x36643c1403d80fe 0x4dc01e886f14e2 0x275c10f885f101e 0xb741fe83050156))))) (q (q (q (q (w 0x66c0cb87f50356 0x26040b8863b033a 0x1fc43e80e5033e 0x222c447801d0006) (w 0x18c1278800803b 0x18e0f38304807b 0x72a03fc01d09c5 0x741ba40a7803a)) (q (w 0x2be00e89388157 0x285a05bc01d12b1 0x7400740c1803a 0x3ee00e8ba2801f) (w 0x12da087c01d1991 0x740404113803a 0xce00e80328103 0x37f208fc01d0525))) (q (q (w 0x744f24133803a 0x51600e8dfa826f 0x25a0b0c01d02c1 0x7407f4097803a) (w 0x5be00e83a681ff 0x612079c01d01e5 0x7414d417b803a 0x63600e8202830b)) (q (w 0x1ba0c8c01d07a5 0x74166406f803a 0xfe00e803e8327 0x24a0cbc01d1b91) (w 0x740124093803a 0xb3c019829e803b 0xa3419a40258332 0x23434780f68067)))) (q (q (q (w 0x3409e8a0a81ef 0x66622c80b8827b 0x34820cdc2c50749 0x31c689419d8626) (w 0x99c063c07b01ee 0x1e6c41287510462 0x3dc0b886171046 0x3e0da800e837f)) (q (w 0x6d610282251525 0x5dc01987f303f9 0x23440b8807b0436 0x36820e2c0f7036e) (w 0x71e07b806900aa 0x3a0e5c0df00f5 0xecc0b1400f804a 0x1eca012c46708ba))) (q (q (w 0x5f60bb817d1a4e 0x2bd2050c0a10749 0x17cc1b581410382 0x23444eb41cd8cea) (w 0x2d345f441eb836e 0x3dc4e942038762 0x86607b85e0841b 0x179a004c0f70011)) (q (w 0x3dc2f4422d81ee 0x8d607b8b028467 0x259a11bc0f70c49 0x3dc341424981ee) (w 0x97607b861a849f 0x177a131c0f70bb5 0x3dc5c8426581ee 0x9b607b8bd484d3))))))) (q (q (q (q (q (q (w 0x2aca13bc0f71825 0x3dc6d0428181ee 0xa2607b8d82850b 0xb7a149c0f70c09) (w 0x3dc580429b81ee 0xae607b863e8543 0x112a0fec0f703f9 0x3dc04442cb81ee)) (q (w 0xb3607b83d08113 0x8c2167c0f707d5 0x3dc206423181ee 0xb5607b83cc85a7) (w 0x13216fc0f71269 0x3dc002404d81ee 0x120404984e8800b 0x5be20a816e81ef))) (q (q (w 0xb96400837f0ee9 0x1c843c0876b0599 0xbb670e836a85d7 0x17c433a863b02ae) (w 0x334a17bc44d02e2 0xfdc3a7430787ca 0x14ac28282c08653 0x17ac0da86f9083a)) (q (w 0x27c418a830f0666 0x45c29d41b5836e 0x15e407e85051922 0x9dc36e8249057a) (w 0xaac1ee809f04c6 0x6dc4f8816b0e12 0xcde14285e28583 0xbee17d805505f9)))) (q (q (q (w 0xa2e6d1828b03a1 0xeca1a5c2630bc5 0x1140b1846108b6 0x2342f8837b03ca) (w 0x38e11880e2869b 0x58a09dc4b90275 0x31c118416386f6 0x17c413387930fe6)) (q (w 0xf6c12d40c7811a 0xaec1398140869f 0x4a4400436184a2 0x15c11943639042) (w 0xda61328e3086cb 0xa140a6846b0491 0xdae04685f104ce 0xc3c18881bb0361))) (q (q (w 0x6c602e8da711f6 0x1d6a1b6c0cd00f5 0x121c6fa407380e6 0xdce35a815a86e3) (w 0xdd60e88b81175d 0x121c5c682e7058d 0x86434283b8858f 0xe061de88728433)) (q (w 0x8741a781c70491 0x6ac0b8807b0c76 0x1fe444687b701ca 0x11ac238889d0006) (w 0xb1e16388a7029a 0x1adc174832d06d5 0x72c43142e982d6 0xb1e00187f9058e))))) (q (q (q (q (w 0x1d8c001836d0ff1 0x15c1ae42c7858e 0x12e43bf438b80aa 0x41608283a28727) (w 0x21aa163c2c71101 0xb8471b4399919a 0x205c0a9814c85c3 0x4c606f813082a7)) (q (w 0x8ca1cfcc5f0e51 0x144466943a381ba 0x29741688424874f 0x98c36543b98532) (w 0xf261168be0877f 0xe921e5c1670ee1 0x277c1b543cd807a 0x203440b87e506d7))) (q (q (w 0xf3e04686bb065a 0x202a05ec4590179 0x29c14c43cf879e 0x7c452c8818814f) (w 0xb443f843d1902e 0xba4238814c87a7 0xf5607f873285d3 0x17ac1ecc2cb01a5)) (q (w 0x2f215dc32d0576 0x2340ff86170d1e 0xaf45ec40bd82e2 0xbdc1d280dd0512) (w 0x34a0ffc07b00d2 0x92c0ce43db8112 0x67640b87fd0f16 0x34a05ec3e10179)))) (q (q (q (w 0xcb44ef824f08d6 0xc4c1458346849f 0xf8e0b5866b0236 0x7321f2c11f0531) (w 0x35411943e983ce 0x2f621f5c07b01b6 0x55c1768e330512 0xe941bf8c2c85db)) (q (w 0x392c40443ef807a 0x21ac4bf85b887e3 0x7c13186dc87e7 0x99c02382030222) (w 0x1f941db832d0762 0x1e5c40b880b1026 0x17c40b586b71012 0x2c418143fd811a))) (q (q (w 0x84422840b18186 0x2c460440c388aa 0xe6c50781f28163 0x30c2ba80b1001a) (w 0x2342f88159018a 0x2c61dc814c801b 0xe04058839907e5 0x3414c808d0d62)) (q (w 0x3419d8068801b 0x16d41d789f707fa 0x2643348368801b 0x10dc03d80690716) (w 0xedc0238153003e 0x205c40588130fca 0x6b416040b18f2e 0x79c4eb89df036a)))))) (q (q (q (q (q (w 0x1e2c3c08221044a 0xd3c71982f70f0e 0x1a44d8811b024a 0x18ec0b586fd0d6e) (w 0x39403489db02e2 0x3600684b90162 0x19604685f100c9 0x5e43be878105d1)) (q (w 0x1b40ce834907c6 0x19ac143820907e2 0x17cc04686b102d6 0x7ec2c8406d82e2) (w 0x1741ca87cd14ce 0x20441db83cf1b4e 0x1e5c40b881303e2 0x19ac1438809101a))) (q (q (w 0x27dc0ba86c302d6 0x1b6036813f075e 0x21b443b83fb0361 0x5ac33583bd0f4e) (w 0x2c612581750bda 0x2c4438806310e5 0xe640ab40b1877a 0x2342f8806d0162)) (q (w 0x62c196823680db 0x9cc2ac40b18642 0x11ac058832f0ae2 0x277c0a687cd0402) (w 0x20441db8da700ba 0x20343cb88171016 0x5ac35b866b0b6a 0x2c60ba89c10d86)))) (q (q (q (w 0x6bc02480d50695 0x1841878311034e 0x30b402e88fb09da 0x1e143c3876b0f02) (w 0x5ac3358287033a 0x5c42f981750bda 0x2c425c83e30496 0x341d789f700da)) (q (w 0x2b44072400d8b6a 0x1b60b885f30496 0xe4a058c11b05dd 0x18b412740c38236) (w 0xa041c3825a827f 0xf4407e832508d6 0x94414382b300ba 0x2e642ac80a3027e))) (q (q (w 0x1aec37e89c113ee 0x5ac0ba83af0cea 0x5c42b6808d047a 0x204c40c8811076e) (w 0x4fe4068797102e 0xbdc36e82210a75 0xf0c0a9c0690512 0x3940178c9106ba)) (q (w 0x13b43e18047003e 0xebc4fb88a31152 0x1b434d8404833b 0xc4406a84230bd6) (w 0x2b2c2ae8559061e 0xacc02e87cd14ce 0x27040ce87ff0496 0x5d433a86550d86))))) (q (q (q (q (w 0x1f0c454817109da 0x4fc45188af1132 0x14d4295406d801a 0x9dc0f5419d83c6) (w 0xaac0928121048e 0x229c44a80e507ba 0xebc4fb819d034f 0x228445381b189da)) (q (w 0x3409f806d062a 0x3409f806d11a6 0x4fe18a8a9a80db 0x1b44058885110e) (w 0xbcc6e9400d801a 0x17ac37186f90afe 0x5d44e0830f0622 0x78c102852a80db))) (q (q (w 0x1b415a81a7036b 0x13b43df8895037a 0x5d436188a1114e 0x6ec18341a7902e) (w 0xe9419a806d0386 0x27dc0d381bb89da 0x1efc44a88a7075e 0x10c20d3c8171142)) (q (w 0x17c40b081e3895a 0x78a0f5c805011a 0xb343958329014e 0x2342f881eb01ca) (w 0x343cb880d100a 0xccc17b80e4814f 0x13b40f38db283c7 0x1e1c3c2876b0f02)))) (q (q (q (w 0x39411284c303d7 0xc3c18881e3066a 0xebc4fb800d0626 0x2ce40f541e3814e) (w 0x2342f880e50442 0xe9416182bd056a 0x27dc05381e30986 0x29e0d3800d075e)) (q (w 0x96464883ad0a5d 0x5843b480e5005e 0x206401e830f0622 0x27dc45488570f86) (w 0xdfc3c641e3875e 0xe94162876902c2 0x215c45484ed03c6 0x3405388191146))) (q (q (w 0xc540d840a7834e 0x29c4508817114e 0x42c29a8618834f 0x584128803d0c8a) (w 0x16d405a82b30586 0x6c63cb880d100a 0x1084140853306cd 0xe9452c80fd064a)) (q (w 0x2e642ac80a30362 0x19ac37e87091382 0xedc0b58175047a 0x15b43cb88111026) (w 0x78e24082988363 0x340d3813f0361 0x3244072400d814e 0x289c1d789f71002)))))))) (q (q (q (q (q (q (q (w 0x8dc37040a79056 0xe1c1c78bdd08d6 0x1dd209fc25b029a 0x81c1b1811b0972) (w 0x2094053813f1002 0x27dc0b885f3105e 0x20c44158a27075e 0xef448840a7801a)) (q (w 0x29e00680a71002 0xe5c0ab82f51535 0x200441780a70ada 0x36006808d0be2) (w 0x5645c1860101c5 0x11c00f82650466 0x23434785f1050e 0x29c1e78158814f))) (q (q (w 0x205c3cb880d0762 0x202409181271022 0x204c26a808d0be2 0x29c261880a814f) (w 0x732053c04b0412 0x79c1768187061e 0xa1c023801f01ca 0xd3c12440e38c76)) (q (w 0x1840a6828508d6 0x277c071833b0566 0x5c443687a7024a 0x17c40b586b70cd6) (w 0x21dc0948873011a 0x130c1cc40e38252 0x12c10480a701c6 0x50c069404b801a)))) (q (q (q (w 0x29e0b586b7008e 0x53435a801d14b9 0x205c00684d5014e 0x38c256880a81c7) (w 0x72c3fe40e39032 0x2c605888ae827f 0xa620a1c6b50039 0x29c0a181a7870a)) (q (w 0xe4a053c16b0d6e 0x37c03041b1895a 0x736616877100c3 0x1864b180610fe1) (w 0x46c00680a70361 0x6c62598372814f 0x5ac35b81a7014a 0x69c2578886834f))) (q (q (w 0x2c408d80a70f1a 0x12e006804b01c6 0x29e08f80ef008d 0x2c606280df07c9) (w 0x1cea025c04b00d1 0x38e43f876101fe 0x69e3fe828b0749 0x11c127801f0465)) (q (w 0x49c0d782a0840b 0x7c45628d4f1596 0x3440888090fca 0x81e0068014835f) (w 0x84641c81610411 0x11c00f83c901c9 0xb143ac82110732 0x21b45b883a5057a))))) (q (q (q (q (w 0x49409088770f4e 0xc5405083150252 0x8461d881628143 0xa6440888131012) (w 0x28602582070142 0x966571845906e9 0x89e19d8129044d 0x6be40b8b99035d)) (q (w 0x2b143f7816707a5 0xa640d783ef044e 0x19ac2f885ed040e 0x2840b5808d02ea) (w 0xf32050c04b0b6a 0x3ac40580b5095e 0x2d640b811f014e 0x98c1498327057d))) (q (q (w 0x1ec02b809901ba 0x1c24335849b02c6 0x2d414c81af82d6 0x28402585b5022a) (w 0x20443cb880d001a 0x2d604685f102ae 0xf5c1e080570431 0x6c43c54207943e)) (q (w 0x29c0cd80728363 0x29408f80eb0362 0x8d40444073822a 0x5ac35b832d1586) (w 0x225404686a50be2 0xfd444288a10f7e 0x49435a814f02b6 0xc5408d80730532)))) (q (q (q (w 0x46c3c584af0b6a 0x13e427b810a814f 0x5f40ff80e481d7 0x1c2407581750d86) (w 0xa64053831502d6 0x342da811b00e6 0x12c05a83150142 0x90435a810c80e7)) (q (w 0x3a8a053c92905fa 0x1a040aa82a7018a 0xc54053866d0c1e 0x3ac47c40a7814a) (w 0x1c2406b827103f6 0x7446d18b110382 0xa645b8816b074a 0x2d418a8073014e))) (q (q (w 0x284025800d050e 0x29e062807a80e7 0x2d60e98377047d 0x3405080a7023d) (w 0x30040a840a7822a 0x299c2f68325013e 0xa6406f8175074a 0x2034006804b014e)) (q (w 0x1f9440888170f2e 0x50a04fc07303e2 0x29e03980a1001a 0x27c05381830531) (w 0xa6204fc0730fca 0x2840398143027e 0xe1403040a7801a 0x734053820b02ce)))))) (q (q (q (q (q (w 0x5ac35b866b0236 0x1cc04f81430532 0x186006804b0142 0x74415e809b00a1) (w 0x69c1458da31622 0x70438480eb00c2 0xc545b8816b074a 0x340258073013e)) (q (w 0x20041de8820801b 0x1f9a028c00d0097 0x484127820507d6 0x2004412879b024a) (w 0x20bc034816b0d6e 0x12bc3ba4061801a 0x208c40080690236 0x36006805100c2))) (q (q (w 0x11408380dd0049 0x1a942f881e506f6 0x38cc0fe4025811a 0xdf41eb40518c76) (w 0x80c36e826300c3 0x1a3c4fb832d04ce 0xebc08886b70be2 0x204c0b5808d0762)) (q (w 0xef43cb8811076e 0x7c1d940738b6a 0x1c1419c8383083e 0xd3204fc68708aa) (w 0x31404f829901ba 0x55c13c812300f6 0x2b8c2f883df08b2 0x204440c808d0df6)))) (q (q (q (w 0x1cc1de880d0f2e 0xec44094073801a 0xa64168881102c6 0x75c623409f802a) (w 0x1cc04f40a1957a 0x91c1a78a9280e7 0x5c42f98aff1922 0x1b415a81b501ca)) (q (w 0x21cc27681bb037a 0x21b43d388090b2a 0x27e43881750d86 0x2bfc4eb824704ed) (w 0x1a407280490242 0x21cc2768049833a 0x17cc4fb809f062a 0x340b883af0c76))) (q (q (w 0x1cc43688711012 0xb6c2638096813f 0x2343ac85f10862 0x5414c807b019e) (w 0x48413b40a79072 0x132415140cf824a 0x21e2075ce2d090e 0x202404f80a715ae)) (q (w 0x1a2039c00d00e6 0x1ce03980a78732 0xa62085ce1f00f5 0x224221412385a2) (w 0x5414c837b01be 0xcb41338db90466 0x1adc2f886a50222 0x204c0b5808d0762))))) (q (q (q (q (w 0x20343cb88110fca 0x44400a81228223 0x48c00a810a8247 0x29c039809f0217) (w 0x120c28d85d480e7 0x5fc04fc137016e 0x3741b28088814f 0x29c14c814d1706)) (q (w 0xd3c04c872b043e 0x1a403d82cd03fa 0x5c43cb880d01ca 0x48e408808d0d1e) (w 0x2fec1fc80e70e9d 0x2af40a484550596 0x34c5eb84590bd6 0x20643cb880d02fe))) (q (q (w 0x7f406282250442 0x1e5c40680e500f6 0xcb4384866b02e2 0x287a073c16b0d6e) (w 0x15ac56f84ed0536 0x118412e8ab10d9a 0xdec22c845b0152 0xcb40738299029a)) (q (w 0x1a3c36181231032 0x2340ba86b70e12 0x1654406881102d6 0xc3c0f540a9801a) (w 0xd1c4fb82250442 0x19ac1d782f7074a 0x146c2d882a702d6 0x16d425c80b70906)))) (q (q (q (w 0x39e054800d01ca 0x12e40a687810111 0x4940be82350247 0xd3c2f886c30236) (w 0xa64046817500d2 0x1a1a073c0a901ce 0x9e209fc40908f2 0x223416a41438906)) (q (w 0x7c0d0836913ae 0x88471981c903e6 0x49409080c5044a 0x1ec17b866b0c76) (w 0x3940b5817100d2 0x2a4143843705ae 0x2e444c414f80e6 0x19ac0a684590112))) (q (q (w 0xf6a05cc16b0e12 0x9b405c41519112 0xd3c03d815701ba 0x1b0c0be808d0be2) (w 0x2240a6415582ea 0x53c0aa829882b7 0x3403980a901ce 0x1ec06281c88153)) (q (w 0x2a605480110036 0x293c07780f30175 0x2ee052811f03b2 0x14c405082f90d0d) (w 0x1adc069810908b2 0x55c307860d12ba 0x15ac40c80bb022a 0x1ad412a833d017e))))))) (q (q (q (q (q (q (w 0x4f402083e10e56 0x12d404b4041814a 0x2c540d782db1032 0x10414c807b00d2) (w 0x10640687971022 0x29407680fb0881 0x3bc07980b4812f 0x47c52783a9018a)) (q (w 0xba050c0a5094e 0x90417e8301062a 0x29404b86b5017e 0x4540ab860f1252) (w 0x2d6020813d0142 0x9b405c834f0245 0x1b0c08d80dd02fa 0x5d4034807b069e))) (q (q (w 0x10602080b50532 0x4540f3831507d9 0x4ec34c89330ad6 0x6c40281d513fe) (w 0x3940208011002e 0x5e03980a9001a 0x10640580c300d1 0xc5444084350091)) (q (w 0x202c43d8041110e 0x21fc0b885f30c76 0x5c1d789f700e6 0xbfc0f388808093) (w 0x4540ab860f1252 0xc5441e813d0142 0x1240728041110e 0x5c405800d00e6)))) (q (q (q (w 0x8841f482068143 0x1a434780d701ba 0x2340b8807b16e2 0xc54050829906f6) (w 0x126c0728041110e 0x21ec3d5880b050e 0x5c039804910fe 0xdc47168c468083)) (q (w 0x325419a874f054e 0x12410f80a68093 0x1f9405e81030e56 0x275c39e40498276) (w 0x5fc04f80a186f2 0x18ec05e81c5043e 0x4ec02480e502e2 0x17c43eb87e48093))) (q (q (w 0x3740a9409f811a 0xf1403d834f1922 0x5f40e580e50ff2 0x16d40248299013e) (w 0xebc4fb81750d86 0x12600680730082 0x1ec11281c700e1 0x3940d58305038a)) (q (w 0x1e5c40887e5076e 0x1c60ba86c30b2a 0x6c4bb80f10755 0xc401540118022) (w 0x115403b851d07f2 0x6e03387710292 0x22344548315057d 0xc662188a28057))))) (q (q (q (q (w 0xa1401581e7060a 0x28409b801b0496 0x46c09280c51c66 0x714034807b043e) (w 0x1c2433580bd01ca 0x1c40b8863b02d6 0x50c09f80110156 0x37413681568023)) (q (w 0x534196807b0112 0x1adc0be81cb0fe6 0x1b0c04685f102d6 0x4414c809f02ea) (w 0x104039800d0092 0x1dc415383468023 0xc3425c84b50322 0x53200dc0270fca))) (q (q (w 0x1f9400d87ff0332 0x6e0b587090cd6 0x1012015c16d00dd 0x1262ae85590846) (w 0x26c400284b91145 0x5dc4e181ab1112 0x10bc1258129043a 0x5c431d81e70006)) (q (w 0x2c41828870800b 0x14094807b022a 0x1be072806903ce 0xda2038c9d701c9) (w 0x1ec069815b009a 0x1fcc092812104da 0xf0c0b586b70f26 0xc0f387f7083a)))) (q (q (q (w 0x18ec03881ad00d2 0x79c1e2817106ba 0xc03787f701ca 0xaac13a811680e3) (w 0x275c11180cf0632 0x1fdc0728729006e 0x18ec0b587090fe6 0x94c155407782e2)) (q (w 0x191c1178187063a 0xa2411681a50c7a 0xcc406e803713ae 0x48409287930fee) (w 0x5c431d80270532 0x46c3b884b90ffe 0x20c0ac80030676 0x17c425c87ff00ee))) (q (q (w 0x46c19d8771011a 0x1c403780e50006 0x39201bc2c700d2 0xc3f882c7000a) (w 0x2c403d4005806e 0x1fc408a80050732 0x160348003006e 0xa6400e81111011)) (q (w 0xde35a87e501be 0x1ec00280031016 0x18f41fd822e80df 0xb740f081c70386) (w 0x1e5c1988429060a 0x1b0c409880b1022 0x143f2806f02ea 0x1603d80e50006)))))) (q (q (q (q (q (w 0x1540fd822d087d 0x35406d830505ba 0x1c6257800480df 0x1ec01d8cbd02ad) (w 0xc04685f10056 0x78a038c071000a 0x1ea03bc03b01be 0x59c01dc1610076)) (q (w 0x1a2041c0050006 0x1c603880830412 0x46c41c84af0ef1 0x113c14c40838252) (w 0x74456280c500ee 0x2014041808d0be2 0x1403887eb0113 0x364419e40058006))) (q (q (w 0x1400640718486 0x2860628456813f 0x29e27c84f30ab1 0x14341ce85110b65) (w 0x1154228837707ea 0x5c432a8297018a 0x2a624381750d86 0x5940c640ab805a)) (q (w 0x1dc201802c8163 0x1ec14380c501be 0x20841b1825880ef 0x2e61968150816b) (w 0x19542f9876d0dc9 0x21aa05dc3150cea 0xccc60f40bf97ea 0x92c15581ab07ce)))) (q (q (q (w 0x92c0f380310187 0x1400e80b48063 0x894122832e816b 0xe9419a82910402) (w 0x238a067c1710caa 0x8aa069c1e10442 0xe9419a80cf0642 0x16542da83b70426)) (q (w 0x1b0c0d5880d0f2e 0x18ec06981751382 0x2004408809f02e2 0x162067c813000a) (w 0x1ad406780ed0892 0x5202cc09f050e 0x1640724097812e 0x18c41440599016))) (q (q (w 0xc3c17640639056 0x19ac60f83a50352 0x195430b863b02d6 0x270412580a702e2) (w 0x164072806302ea 0x2ac3b140d7800a 0xa1c0d580c30262 0x92c0b886550c76)) (q (w 0x1ecc1aa806c8157 0x49410e83110352 0x79c1dd82ab0242 0x18ec2ca80ab113a) (w 0x29c0cf89f702e2 0x1b60ba89c10496 0xb74131833305f5 0x2a401680e101b2))))) (q (q (q (q (w 0xa5c3db876303be 0x18ec14381ab0186 0x29c0b885f30caa 0xa9c0ba89c10496) (w 0xabc03640a98562 0x35c15382a90562 0x1642da800500c6 0x9fa02cc0e5013e)) (q (w 0x1c413e826b0a8a 0xa1c35a80590486 0x33c0724059813e 0xe9426189a280db) (w 0x307c07280630356 0x5c432a8059000a 0x11fc4c4406d80da 0x2ae0e5802c80e3))) (q (q (w 0xa9c02c828700e2 0x164044809f00da 0x16602c809f00be 0x50419a83230455) (w 0x5d4361816b0cd6 0xaa41578dcc80bf 0x20640d580d300be 0x204c40083b71022)) (q (w 0x18ec0028797101a 0x1640ba86c302e2 0x227405480ba80db 0x1b403180311152) (w 0x195404f859501ca 0x16400281710c76 0x740d7802c8063 0xa1c01b810b03a2)))) (q (q (q (w 0x20343cb80310d6a 0x206440880051002 0xf201bc80b00b2 0x5ac33581410076) (w 0x14400880500b2 0x361c01e841a8077 0xa9c158874f02c2 0x5ac384800d0076)) (q (w 0x20640028801100a 0x52a006c03700b2 0xa4414a8323044a 0x5ac3358141066a) (w 0x2aa01bc1710caa 0x144118831016a 0x16401886b5050e 0x1403b804a8077))) (q (q (w 0x228a01dc03b0062 0x39402c802f060a 0x1ad400e80aa805f 0x2fa00ec031050e) (w 0xbc04f801d15ae 0xc6a018c03b001a 0x2fd41458d3902c2 0x1a0418a80050112)) (q (w 0xc400e816b0cd6 0x36006803b005e 0x6a00ec3f70129 0x10403987f10022) (w 0x3aa008c00d000a 0x8d40ad401b85b6 0x185c092801b0532 0x5c4034834f018a))))))))) (q (q (q (q (q (q (q (q (w 0x20943f3882300f6 0x1400888010f36 0x14172402f801a 0x3403287e48063) (w 0x64c218403b82c2 0xbaa020c1610e56 0x10459c8d3b0326 0x5c415a86170452)) (q (w 0xec16d8989007a 0xbc0b084930062 0xbe002809f01ca 0x5bc19584c304f1) (w 0x1340a6403188fe 0xd3c06581250077 0x1e6c40085a700d2 0x143a88823104a))) (q (q (w 0x4604f8011005e 0x11fc0b784ad04f1 0x17c40188430807b 0x27c0088005089a) (w 0xc401e80a48063 0x27c03d80c514ca 0x1419f40318022 0xbdc0588090807b)) (q (w 0x11342f8801d07ee 0x11342f8803d0652 0x394017809f000a 0x4601882990022) (w 0x8ea00ec23717c1 0xbe45188a919b6 0x207400680170fd5 0x16008883d000a)))) (q (q (q (w 0x14402808300d1 0x3617880058022 0x12008c1350009 0x95c00240178616) (w 0xf605980048063 0x12020c1390009 0x340f7404b8612 0x1660068250809b)) (q (w 0x12031c00d0255 0x340974065825a 0x1c6574800480db 0x2da2039c2170009) (w 0x272c0024077801a 0x22614e80048107 0x12048c00d065d 0x2b40024095828a))) (q (q (w 0x2a612f8004813f 0x12056c36f0009 0xa7c0024035806a 0x2d600685e48167) (w 0x12029c0530009 0x3416f40bb831e 0x13e0278004817f 0x1203fc07f0009)) (q (w 0x341b04005801e 0x30e00681ae801f 0xda037c00d00dd 0xf142ae400d801a) (w 0xde06a809b013a 0x164a05bca13016d 0x33e0f68255039e 0xf143ff86670aad))))) (q (q (q (q (w 0x36623a88a081af 0x3162070c0cd018d 0x90c19e8065002a 0x13e427b83a081cf) (w 0x1141d1815a81d7 0x99c44e8863020e 0x3b6120804a808b 0x1f5c70f811d0795)) (q (w 0x17c4016807b02ae 0x32dc00c40ef811a 0x77400b4019814a 0x65c080840a81e3) (w 0x47c08680190126 0x6623f84ab014a 0x1dc2049c3b50459 0x3ce3fc87ef07fe))) (q (q (w 0x3ee22c811d06e9 0x4060ba85ed03ed 0x41e03d806f02ad 0x42612282a90521) (w 0xb8c064801303e9 0xe5a009c0170096 0x36c10682450ae2 0x145420b807b006e)) (q (w 0x2094415842d0356 0x1b14414882f0fce 0x3260ba89c1036e 0x1b2c2b8851701f9) (w 0x534142835508e2 0x14ac29680e300ae 0x55c2988037019a 0x88410a827b00f6)))) (q (q (q (w 0xacc4f58da7113a 0x35240d581a90346 0x19ac04685f102ee 0x6dc4f8816b0dfa) (w 0x38e07281751382 0x89418384f50419 0xb74083803701b6 0x270404685f100f6)) (q (w 0x5e40ba85ed0212 0x83410e410b860a 0xa5412680db0223 0x350c15988fb0372) (w 0x42c44488a1113a 0x234400380e30212 0x3940ba85ed036e 0x1074298827a81c7))) (q (q (w 0x45e10a80508213 0x15c4322800f0ab1 0x3e106800906d2 0x1ec01b802306f6) (w 0x5d44e0816b0cd6 0x143c3fc81e90f26 0x1fcc08b850b0a2a 0x6dc36283c502e2)) (q (w 0x1ff43fc81090fee 0x32407280e30fee 0x1b2a071c0e50026 0x1ec0f48dad050a) (w 0x1c62884170372 0x1e6c4158a270356 0x6dc36288290fce 0x45e0d5810a8213)))))) (q (q (q (q (q (w 0x37c3b08e2f0059 0x45c6a1807b06da 0x98c35440df800e 0x10741ae81ad0786) (w 0x45e0db88d1043a 0x8ec6d6837d077d 0x8941108117042a 0x1ec0e280990716)) (q (w 0x1fdc1e287f900d2 0x16542da80df0f26 0x165408481b70d8a 0x4e072801301c6) (w 0x2342f88e33020d 0xa4206fc1b711a2 0x62a071c245055a 0x393411687cd09ea))) (q (q (w 0x36c0f481e109da 0x38cc18280df006e 0x6dc36288d100f6 0x17b40d580e31382) (w 0x3622083c0e502ea 0x36c0e181e90466 0x1ec16e8305006e 0x6ac28581751382)) (q (w 0x229c084c1b70d8a 0x39408387bf01b2 0x1a541348404820f 0xe4428b86cb0d9e) (w 0x296407e839d0842 0x1bf40d1828d051e 0x46e06d856d02d6 0x83415b81c301f9)))) (q (q (q (w 0x46c071821b043a 0x1f5c0ab803701b6 0x1bf404685f100f6 0x17b40db88d102d6) (w 0x22243d981751382 0x2284451856d113a 0x2a6a071c0e5020e 0x28e05180bf04e6)) (q (w 0x28c0d680230475 0x17c403d81570716 0x5d44e08559011a 0x1ff433387f90147) (w 0x1fdc06b87ff078a 0x5d44e080e30f26 0x42206bc01301ca 0x234471980df09da))) (q (q (w 0x37e0728595036e 0x2f84134811310e1 0xe9419a8323093e 0x144415382e7085a) (w 0x11441a285ab0b5e 0xb43b08143090e 0x55c06280db019a 0x2342f8807b0fae)) (q (w 0x1ecc07281b70d8a 0x4c06f88a31112 0x3b42ac40fd81ae 0x1fcc0fc82770ae6) (w 0x104a076c1751382 0x8c1c681c30466 0x41e11d83070436 0x1445f083230749))))) (q (q (q (q (w 0xc7c2d887e7054e 0x3b41168be31b82 0xdc1c58107035a 0x1e4c2ca807b02ae) (w 0x5c403387ff0fe6 0x6dc468808d0be2 0xf143fb81751382 0x4c06b80fd0ff2)) (q (w 0x28bc0db401381ca 0x19e041834280a3 0x7840f481a3066d 0x2344028821b00f6) (w 0x9bc0728083836e 0xb8206bc8890f66 0x464243878502ba 0x334142802d0ec2))) (q (q (w 0x1ec3eb8157018a 0x3b63d9808d0be2 0x20a41668bd90e76 0x38c06b821f010e) (w 0x1ecc072801304de 0x20a043c89d1112 0x20e44487b304de 0x228408c809100b9)) (q (w 0x1ec0ab80ed050a 0x2f6411282210e76 0x87c0338829059a 0x227404385b50106) (w 0x4c13787b31112 0x5ac335808d0be2 0x42c064405d81ca 0xb7410f806701be)))) (q (q (q (w 0x394009805d0356 0x78401b827680bb 0x14410d807b03d2 0x5d44e081b711a2) (w 0x1fe43fb87f304de 0x9dc011850e80a3 0x55c01b838b045a 0x1b1404685f100f6)) (q (w 0x2f840ba89c1036e 0x87c03387e70442 0x1fdc1e287f900a2 0x39402e87930fe6) (w 0x4e035801304de 0x442019c0330435 0x1c1201bc2a9051a 0xb34394405188b2))) (q (q (w 0x5c401c807a80bb 0x373c58283d88073 0x8c41b440678576 0x20e04c81270466) (w 0x21e15e83210281 0x77400081b30439 0xa1c24d801100c6 0x46051823c8003)) (q (w 0x1a5c0ad81bf0091 0x2411982db0482 0x6840d680b3054a 0x31404c838b020e) (w 0x1a41a7863b1382 0x289c0b8817500f6 0x209441588231052 0x262ca80030f36))))))) (q (q (q (q (q (q (w 0x1e1c01dc1190075 0x32c04188730972 0x22344408763069e 0x12e401d87848093) (w 0xd3c065808310e2 0x41a01dc87f0ec2 0x13b41c58117042a 0x5c431d8e330132)) (q (w 0x18c444803a80c7 0xa1c21b801b0092 0x31403485b50b2a 0x5c431d8e3300f6) (w 0x37402282068077 0x218c44e834f06f6 0x1a9434785f11102 0x872022c099011a))) (q (q (w 0xb6c05981a101e2 0x18c43083f70ec2 0x1ec2da8595008a 0x1a408a808d0be2) (w 0x1260b8863b1c66 0x12444480631119 0x1ec03482210076 0x242da85950072)) (q (w 0x2ca01dc0e50026 0xc404081a105b2 0x2641c58a35020e 0x1ec034863b018a) (w 0x20ac4148a2702e2 0x142ca80030f36 0x138429e85528093 0xb6428e8abd030a)))) (q (q (q (w 0x31451a80310102 0x39401c807b043e 0x14c0248053000a 0x16009803b01ca) (w 0x23435d832d00cd 0x21c400087848077 0xd44303862b0572 0x1d8400d88610172)) (q (w 0x228c44e887f0076 0x23435d85f11112 0x1a403d8099018a 0x38cc01c82250442) (w 0x1d8a000c1710c76 0xee45488810076 0xc8c02f838b04ed 0x26401d806309da))) (q (q (w 0x18ec71982250442 0x2fa029c3a502e2 0x29c3ae838b0196 0x27042798189111a) (w 0x41a02fc09902ea 0xa9c1c580b30342 0x17c01d805309da 0x1ec04c8595050e)) (q (w 0xe4112822100d2 0xee0b8863b1c66 0x29c1c483a70089 0x2cc12080310342) (w 0xec00d82db0086 0x27040628e330002 0x1ec034863b0d86 0x442000c17102ea))))) (q (q (q (q (w 0x8945ec861d0366 0x600080088037 0xa942b98241072d 0x26408381a104ee) (w 0x1a431d80c50716 0x1240fc817100f6 0x20ac4148a271062 0x1654001879b104a)) (q (w 0xffc22f88708013 0x227439d80b10f0a 0xee0a1816e8063 0x2c410383530f0d) (w 0x218c39e837b01ba 0x1a404c808d0d1e 0x5c431d8e3300f6 0x16ec20e404381ca))) (q (q (w 0x9042ac8215074a 0x68405982a5054e 0x13b4031838b020e 0x38cc018803b0086) (w 0x31404c82210452 0x1a401c863b1382 0x16540b8817500f6 0x1400080e50012)) (q (w 0x142000c01301ca 0x164108a310762 0xf5c10e85270ab1 0x190c011802100b2) (w 0x872004cbd90036 0x1a3c004401b809a 0x38cc0ba89c1011a 0xe72004c1710c76)))) (q (q (q (w 0xe5a010c09b013a 0x98c12082490ade 0xd3c4ef801f0096 0x20bc412879b0a26) (w 0x8e001808d0d76 0x208c25680f1028d 0x45404c89f70046 0x1ec034819f0716)) (q (w 0xc418882b144e 0x20ac51380108047 0x20a441780230ada 0x4c00182870f36) (w 0x72011c00101ca 0x18a00ec5710ade 0x229c45081fd0442 0x38cc034807b112a))) (q (q (w 0xe2018c1710c76 0xfd4053839d003a 0x2c0258c5b0482 0x1aec023834f13be) (w 0x38cc0ba89c1011a 0x1a408a81710c76 0x8341be823a8017 0x884112811704ee)) (q (w 0x1dfc0fe838b010e 0x21ec440887f086a 0x38cc33a84b90016 0x1a404c81710c76) (w 0x21c2005c03100f6 0x7401480830b2e 0x12c12080a703fa 0x11c1a789df003e)))))) (q (q (q (q (q (w 0x270404686bb050e 0x18ec719807b02ea 0x76034811502e2 0x21fc43580f10729) (w 0x27dc005801d1102 0xc40348115033e 0xd4c26187848017 0x1ea4057401d90e2)) (q (w 0x216200fc0c10606 0x83a014c863059e 0x1bf4014802507aa 0x18ec0728e3302d6) (w 0x280442c402982e2 0x24c439403990c6 0xe40128b8301ba 0x2f842f586e317ba))) (q (q (w 0x88411280290ae2 0x23434782cd03fa 0x18ec719819f13ee 0x1ec034809902e2) (w 0x7c07c840101ca 0x2c25f84ad003a 0x23434780030152 0x1ec06281751382)) (q (w 0x3940188069022a 0xbc1be800e8017 0xe2c08b82150476 0x7f42768221044a) (w 0x2c45188991152 0x1a471980990062 0x18ec33a828700f6 0x3940ba89c102e2)))) (q (q (q (w 0x2e01180010026 0x10141af853906cd 0x1884321805913b2 0x8841128be117b2) (w 0x2e6431d8e3303fa 0x187c00d400f8cea 0x7f41108bd904ee 0x3d200dc63b1c66)) (q (w 0x27642ac843b0a0a 0x190c007821d00b2 0x6c5ec812700aa 0x2342f8815703fa) (w 0x27040b586fd0c76 0x5c433a8b9902ea 0xe92007c07b0042 0xc8c323855900ee))) (q (q (w 0x6b413b822d0ae6 0x7f41c58221020e 0x225445388a101b2 0x18ec71981751382) (w 0x1ec034809902e2 0x227400481fc8037 0x5c431d8e331112 0x2603d80690132)) (q (w 0x38cc00784ed0021 0x3e2b681710c76 0x334c1c581ad017d 0x13d4279888d014e) (w 0x15b45cc8009001e 0x1a471980990036 0x5c431d867500f6 0x2c0ba89c10d86))))) (q (q (q (q (w 0xa1c07280010046 0x45405640018026 0x3ca004c00102ae 0x32005c167004e) (w 0x22007c3350442 0xdb43f3400988a6 0x404b40118ea2 0x106404f878e8027)) (q (w 0x9cc106401b823e 0x6e41d283050202 0x1d743b087631a62 0x1ec06a80cd01b6) (w 0x435a8089000e 0x44009868901ca 0x1fbc070807a8027 0x763a687f1004e))) (q (q (w 0x32009c0010026 0x18ec1108225006e 0x1da43b18171038a 0x36c683875d0e8e) (w 0x403d80d5019a 0x4c000801d01ca 0x1ea006c2c90022 0x4005801180b6)) (q (w 0x3600482c9001a 0x962009c0010029 0xabc01b401d80de 0x1f4207808e803f) (w 0xf409b81db142a 0x5cc64080070266 0x9c12a810d0082 0xc00d84b9014a)))) (q (q (q (w 0xc5c027815f0176 0x400680350116 0x402786b5002a 0x12b400a401b801a) (w 0x34000804f0036 0xd0c11c80808037 0x95464085a91846 0xd400180a5021a)) (q (w 0x400680130176 0x3400182c90d6a 0x2141a7836a8043 0x33c3ae87670eb6) (w 0x23445e980cd1c66 0x5ac0db807b0d6e 0x3400186b50002 0x34001801101ca))) (q (q (w 0x1fbc06387f08023 0x1ec5e980270016 0x6c00080110e9a 0x2e00680030042) (w 0x1f9a006c2d30e51 0x7403d40118396 0x20844188011005a 0x1e6c3f388231052)) (q (w 0xacc6a4401b81ca 0x1d403c8720803b 0x43a010c73306f2 0x40c19e817b092a) (w 0x8e00080730016 0xf403883c709a5 0x2c06880a5021a 0x5a012c001020a)))))))) (q (q (q (q (q (w 0x1b401e80178506 0x2c068810d004a 0x2ac00086b50936 0xd02011c6b50046) (w 0xcf408784950a36 0x1a2014c00b0002 0x1fdc01487ff0186 0x1f9c013802d0d6a)) (q (w 0x401187930fe6 0xa600080e68047 0x5ec032848717cd 0x2c0038243067a) (w 0x12003c00100e6 0x208c00d807b018a 0x6e0ca83d6800b 0x38cc5ec80570509))) (q (q (w 0x234403481c507ae 0x3ac5eb81b7123a 0x31422a83770036 0x19ac005848700f6) (w 0x3940db891d02d6 0x7a00dc6b5000e 0x1ec00780d501b6 0x1eac44388811852)) (q (w 0x2574468801b10f6 0x1c00283af036e 0x8c07286b50002 0x84401640058156) (w 0x1fdc3f78013000f 0x1601180050ff2 0x604007c0c5016d 0x6ac1208001014a)))) (q (q (q (w 0x299a00dc0e51052 0x9040728181003a 0x3c35a8001021a 0x43400d8001014a) (w 0x2ac00286b50002 0x9c4ad8444801f 0x3e002800f0002 0x1fc43ff895b15c5)) (q (w 0x6e067802d0396 0x1435a8001001e 0x1400980aa800b 0xec40308082801f) (w 0x1fcc3c9815700f6 0x1fe421b81b7123a 0x17c400387f70fde 0x1fe43f787f7089a))) (q (q (w 0x24002800f0fe2 0x1e0b0800a800b 0xb2007c0410031 0x1fcc02e40118022) (w 0x12b401440198f26 0x1e4c3f9800c803b 0xb400881cb001b 0x208200fc17101ca)) (q (w 0x2d2011c77517fa 0x34c06a88fb044a 0x1cf43908da7010e 0x841bc87230e6e) (w 0x19ac00087410e76 0x23440ba85ed02d6 0x11342f88023036e 0xcc0ac402181ca))))) (q (q (q (w 0x6dc46880210452 0x39422685f10046 0x17c42568023001a 0x1ad400e844d02e2) (w 0x1c00580ff01ca 0x72c0794007800a 0x4058803f005a 0x2a006c0050016)) (q (w 0x7600f80050326 0x1400581930019 0x58463d8540801b 0x4403d80c50806) (w 0x2c0028493000e 0x3c01e40118002 0x400580d1021a 0xb40e58018801f))) (q (q (w 0x39435a8005001e 0x4c006c011001a 0x36002800d01de 0x1c00080cf0039) (w 0x4c003c00d0d6a 0x24002800701de 0x40208016800b 0xf2003c005009e)) (q (w 0x1c08680b701d2 0x13c000800b014a 0x13c35a8015000a 0x532003c0050002) (w 0x1cd4399872101f6 0x13 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589363),(1,1581239),(2,1589440),(3,2072770),(4,8265123247948616040464),(5,1589400),(13,76171477238718873730465906),(18,623997043771039917259485626524),(21,1013430325702303897),(22,14362787926),(52,26),(53,155),(61,22),(63,106113409433753),(70,428),(74,981883686357368988),(80,118211594469399),(94,14429200401),(119,123709689610422),(123,8302003213752549449842),(177,6912925770),(304,100062403944471),(463,100952021201239344065208374),(760,3514655),(839,3514703),(858,227),(1003,19193847863),(1210,1008926173768187931),(1456,12953297041),(1526,106114214731921),(1527,106115020095641),(1528,106114483224721),(1635,136902150955161),(1845,12953264273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576532 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x360028e6b0015 0x1f5c3f8839f0fed 0xb404685f10d1e 0xc0058cc7004a) (w 0x1435a800d000e 0x1c00086b50036 0x252003c0050006 0x5a45f68bf117de)) (q (w 0x365b0800b000a 0x12007c97500d1 0x22006c007001a 0x45403f800f017a) (w 0x2342f8800d02ae 0x1e002800b000e 0x1f5c130839f0fe1 0x1a3c03d8007005a))) (q (q (w 0x14001808d0be2 0xac0054007801a 0x3dc0778005000e 0x1c005800302da) (w 0xd6c000c001000a 0x161ab80008007 0x129a003c3590001 0x1e003800300d6)) (q (w 0xc41a80a100f5 0x211a001c001000a 0x1c41c83b102c6 0x884b0006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h59 h61 h79 h94 h95 h110 h119 h120 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2576532 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4050,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1087 18),Z2080,Z3424⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R Z4136 u117 117),(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,(R u82 Z1323 82),Z2256,Z3639⟩,⟨Z597,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z2992,Z3953⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1184,(R u34 Z2119 34),Z3495⟩,⟨⟨(R u1 Z424 1),(R Z4156 u115 115),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1390 u95 95) u123 123),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3719⟩,⟨(R u15 Z630 15),Z1512,(R Z2697 u115 115),Z3896⟩,⟨Z917,(R u98 Z1839 98),(R Z3095 u59 59),Z3992⟩⟩,⟨⟨⟨Z184,Z4089,Z184,Z184⟩,Z1235,(R (R Z2193 u47 47) u59 59),Z3547⟩,⟨Z498,Z1411,(R u110 Z2370 110),Z3786⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z1653 u94 94) u95 95),(R u120 Z2795 120),Z3916⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R (R Z3200 u46 46) u61 61),Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4118 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1274,Z2228,Z3595⟩,⟨Z532,Z1436,(R u110 Z2472 110),Z3816⟩,⟨Z816,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),(R Z3934 u115 115)⟩,⟨Z1027,(R u39 Z2020 39),Z3321,(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4055,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),Z2091,Z3452⟩,⟨⟨Z382,(R Z4141 u115 115),Z382,Z382⟩,Z1343,Z2261,Z3682⟩,⟨Z612,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨(R u18 Z898 18),(R u34 Z1800 34),Z2998,Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4073 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1190,(R u110 (R u98 Z2148 98) 110),Z3505⟩,⟨⟨(R u65 Z443 65),(R Z4161 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1395,(R u110 Z2356 110),Z3733⟩,⟨(R u15 Z634 15),Z1519,(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨Z934,Z1852,Z3113,Z3998⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4093 u117 117),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1247,Z2200,Z3561⟩,⟨Z515,Z1415,(R u110 Z2376 110),Z3792⟩,⟨(R u110 Z704 110),(R (R Z1657 u95 95) u128 128),(R u120 (R u119 Z2889 119) 120),Z3921⟩,⟨(R u82 Z998 82),(R u110 (R u98 Z1942 98) 110),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4018 u87 87)⟩⟩,⟨⟨⟨Z244,Z4123,Z244,Z244⟩,Z1283,Z2233,Z3613⟩,⟨Z547,Z1440,(R (R Z2486 u111 111) u128 128),Z3833⟩,⟨Z820,(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z3939⟩,⟨Z1039,(R u120 Z2053 120),Z3327,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4059 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1121 82),Z2103,Z3463⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,(R (R Z1363 u31 31) u59 59),Z2267,Z3688⟩,⟨Z616,Z1502,Z2647,Z3881⟩,⟨(R u82 Z903 82),(R u34 Z1813 34),Z3016,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1222,(R u98 Z2157 98),Z3536⟩,⟨(R u65 Z450 65),Z1400,(R u110 Z2361 110),Z3739⟩,⟨Z652,Z1606,Z2753,Z3907⟩,⟨Z938,(R u39 Z1866 39),(R (R Z3122 u123 123) u128 128),Z4003⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4099,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1256,(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨Z520,Z1425,(R u110 Z2380 110),Z3800⟩,⟨(R Z718 u94 94),(R u34 (R u1 Z1666 1) 34),(R u120 Z2897 120),Z3925⟩,⟨(R u82 Z1008 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 Z3268 63),(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4127 u115 115),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1290 18),Z2240,Z3617⟩,⟨(R Z559 u79 79),Z1447,Z2541,Z3840⟩,⟨(R Z824 u79 79),(R u98 Z1740 98),Z2969,Z3944⟩,⟨Z1057,(R u120 Z2057 120),Z3337,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),Z2112,Z3488⟩,⟨⟨(R u1 Z417 1),Z4151,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1369,Z2275,Z3704⟩,⟨(R u15 Z620 15),Z1507,(R Z2673 u56 56),Z3885⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z3087,Z3986⟩⟩,⟨⟨⟨Z139,Z4084,Z139,Z139⟩,(R u120 Z1226 120),Z2172,Z3542⟩,⟨Z478,Z1404,(R u110 Z2365 110),Z3760⟩,⟨Z664,(R (R Z1629 u16 16) u31 31),(R Z2776 u56 56),Z3911⟩,⟨Z970,Z1877,Z3192,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R Z218 u7 7),Z4114,(R Z218 u7 7),(R Z218 u7 7)⟩,Z1265,Z2223,Z3589⟩,⟨Z528,Z1429,(R (R (R Z2457 u16 16) u46 46) u47 47),Z3808⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),(R (R Z2934 u59 59) u61 61),Z3930⟩,⟨(R u82 Z1012 82),Z2011,(R Z3290 u56 56),(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z293,Z4132,Z293,Z293⟩,(R u18 Z1303 18),Z2252,Z3632⟩,⟨Z573,Z1464,(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),Z1754,Z2981,Z3948⟩,⟨Z1076,Z2067,Z3363,(R Z4045 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4051,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1088 18),Z2083,Z3439⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,(R u82 Z1329 82),Z2257,Z3641⟩,⟨Z598,Z1490,Z2597,Z3864⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1795 u103 103) u115 115),Z2994,Z3954⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1185,(R u34 Z2125 34),Z3496⟩,⟨⟨(R u1 Z426 1),(R Z4157 u115 115),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3721⟩,⟨(R u15 Z631 15),Z1513,Z2706,Z3898⟩,⟨Z922,(R u98 Z1840 98),(R Z3096 u59 59),Z3995⟩⟩,⟨⟨⟨Z185,Z4090,Z185,Z185⟩,Z1236,(R (R Z2195 u47 47) u59 59),Z3553⟩,⟨(R Z510 u66 66),Z1412,(R u110 Z2371 110),Z3787⟩,⟨(R (R Z697 u16 16) u46 46),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2804 u117 117),Z3917⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R (R Z3201 u46 46) u61 61),Z4015⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4119 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1277,Z2229,Z3596⟩,⟨Z536,Z1437,(R u110 Z2474 110),Z3817⟩,⟨Z817,(R u98 Z1730 98),(R (R Z2960 u123 123) u125 125),(R Z3935 u117 117)⟩,⟨Z1032,(R Z2037 u56 56),Z3323,(R Z4033 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),Z2093,Z3456⟩,⟨⟨Z394,(R Z4142 u115 115),Z394,Z394⟩,Z1344,Z2262,Z3683⟩,⟨Z613,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z3003,Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4074 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R u98 Z2151 98),Z3506⟩,⟨⟨(R u65 Z446 65),Z4165,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1397,(R u110 Z2357 110),Z3735⟩,⟨Z643,Z1520,(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨Z935,(R u39 Z1854 39),(R (R Z3118 u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4094 u117 117),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1248,Z2211,Z3572⟩,⟨(R u15 Z517 15),Z1418,(R u110 Z2377 110),Z3793⟩,⟨(R u110 Z706 110),(R (R Z1658 u94 94) u128 128),(R u120 (R u119 Z2891 119) 120),(R Z3922 u87 87)⟩,⟨(R u82 Z999 82),(R u110 (R u98 Z1948 98) 110),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4019 u87 87)⟩⟩,⟨⟨⟨Z249,Z4124,Z249,Z249⟩,Z1285,Z2235,Z3614⟩,⟨Z548,Z1441,Z2488,Z3835⟩,⟨Z821,(R u98 Z1736 98),Z2965,Z3941⟩,⟨Z1043,(R u120 Z2054 120),Z3328,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4060 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1126 u94 94),Z2106,Z3464⟩,⟨⟨Z404,Z4148,Z404,Z404⟩,(R (R Z1364 u31 31) u59 59),Z2268,Z3691⟩,⟨Z617,Z1503,Z2655,Z3882⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z3017,Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1223 120),(R u110 (R u98 Z2160 98) 110),Z3538⟩,⟨(R u65 Z452 65),Z1401,(R u110 Z2362 110),Z3741⟩,⟨Z653,Z1617,Z2761,Z3908⟩,⟨Z941,(R u39 Z1867 39),(R Z3123 u128 128),(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z194,Z4100,Z194,Z194⟩,Z1259,(R Z2220 u123 123),Z3578⟩,⟨Z522,Z1426,(R u110 Z2381 110),Z3803⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R u120 Z2911 120) u128 128),Z3926⟩,⟨(R u82 Z1009 82),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R u63 Z3270 63),(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z275,(R Z4128 u117 117),Z275,Z275⟩,(R u18 Z1293 18),Z2241,Z3618⟩,⟨(R Z560 u79 79),Z1452,(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨(R Z825 u79 79),(R u98 Z1742 98),Z2972,Z3945⟩,⟨(R (R Z1071 u87 87) u117 117),(R Z2059 u103 103),Z3339,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),Z2114,Z3489⟩,⟨⟨(R u1 Z420 1),Z4152,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1370,Z2276,Z3706⟩,⟨(R u15 Z621 15),Z1508,(R u120 Z2690 120),Z3886⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),(R Z3092 u59 59),Z3987⟩⟩,⟨⟨⟨Z146,Z4085,Z146,Z146⟩,(R u120 Z1227 120),Z2174,Z3543⟩,⟨(R Z483 u2 2),Z1406,(R u110 Z2367 110),Z3762⟩,⟨(R Z665 u79 79),(R (R Z1630 u16 16) u31 31),(R Z2779 u56 56),(R Z3912 u115 115)⟩,⟨(R u18 Z971 18),(R (R Z1899 u103 103) u117 117),Z3195,Z4011⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4115,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1267,Z2224,Z3591⟩,⟨(R u15 Z529 15),Z1430,(R (R (R Z2458 u16 16) u46 46) u47 47),Z3809⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),(R (R Z2935 u59 59) u61 61),Z3931⟩,⟨Z1021,(R u39 Z2013 39),Z3317,(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4133,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1306 18),Z2253,Z3633⟩,⟨(R Z588 u16 16),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1763 39),Z2989,Z3950⟩,⟨(R u18 Z1077 18),Z2070,Z3372,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4052,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1089 18),Z2086,Z3445⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z4139,(R (R Z374 u7 7) u16 16),(R (R Z374 u7 7) u16 16)⟩,(R Z1337 u94 94),Z2258,Z3665⟩,⟨Z601,(R (R Z1494 u94 94) u95 95),Z2598,Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1798 u103 103) u115 115),Z2995,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R Z113 u7 7),Z4071,(R Z113 u7 7),(R Z113 u7 7)⟩,Z1187,(R u34 Z2131 34),Z3498⟩,⟨⟨(R u65 Z437 65),(R Z4159 u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1393 u95 95) u123 123),(R u110 Z2309 110),Z3722⟩,⟨(R u15 Z632 15),Z1515,Z2707,Z3899⟩,⟨Z924,(R u98 Z1841 98),Z3111,Z3996⟩⟩,⟨⟨⟨Z186,(R Z4091 u115 115),Z186,Z186⟩,Z1239,(R (R Z2196 u47 47) u59 59),Z3559⟩,⟨Z512,Z1413,(R u110 Z2374 110),Z3789⟩,⟨(R u110 Z701 110),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u120 (R u119 Z2886 119) 120),Z3918⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),(R (R Z3202 u46 46) u61 61),Z4016⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4121,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1280,Z2230,Z3601⟩,⟨Z542,Z1438,(R u110 Z2476 110),Z3823⟩,⟨Z818,(R u98 Z1731 98),(R (R Z2961 u123 123) u125 125),Z3937⟩,⟨Z1037,(R u120 Z2051 120),Z3324,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),Z2096,Z3460⟩,⟨⟨Z401,(R Z4143 u117 117),Z401,Z401⟩,Z1349,Z2265,Z3684⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R u82 Z901 82),(R u34 Z1802 34),Z3004,Z3960⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1205 u56 56),(R u98 Z2152 98),Z3517⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1398,(R u110 Z2358 110),Z3737⟩,⟨Z650,Z1522,(R (R Z2724 u55 55) u61 61),Z3903⟩,⟨Z936,(R u39 Z1855 39),(R (R Z3119 u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4097,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1251,(R (R Z2217 u111 111) u123 123),Z3574⟩,⟨(R u15 Z518 15),Z1421,(R u110 Z2378 110),Z3794⟩,⟨(R u110 Z710 110),Z1659,(R u120 (R u119 Z2892 119) 120),Z3923⟩,⟨(R u82 Z1000 82),(R u110 (R u98 Z1949 98) 110),(R u63 Z3265 63),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z261,Z4125,Z261,Z261⟩,Z1286,Z2236,Z3615⟩,⟨Z554,Z1444,Z2499,Z3837⟩,⟨Z822,(R u98 Z1737 98),Z2966,Z3942⟩,⟨Z1044,Z2055,Z3333,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1130,Z2109,Z3465⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,(R (R Z1366 u31 31) u59 59),Z2269,Z3697⟩,⟨Z618,Z1504,Z2656,Z3883⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z3071,Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1224 120),(R u110 (R u98 Z2161 98) 110),Z3539⟩,⟨Z460,Z1402,(R u110 Z2363 110),Z3756⟩,⟨Z654,(R (R Z1627 u16 16) u31 31),Z2762,Z3909⟩,⟨Z951,(R u39 Z1868 39),Z3177,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4101,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1260,(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨(R u15 Z524 15),Z1427,Z2435,Z3805⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2912,Z3927⟩,⟨(R u82 Z1010 82),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R u63 Z3271 63),(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,(R u18 Z1297 18),Z2242,Z3619⟩,⟨(R Z564 u79 79),Z1453,(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨(R Z827 u79 79),(R u98 (R Z1745 u66 66) 98),Z2977,Z3946⟩,⟨(R (R Z1072 u87 87) u117 117),Z2064,Z3341,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4066,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2115,Z3491⟩,⟨⟨(R u1 Z421 1),(R (R Z4153 u115 115) u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1381,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3716⟩,⟨(R u15 Z622 15),Z1509,(R u120 Z2691 120),Z3890⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),(R Z3093 u59 59),Z3988⟩⟩,⟨⟨⟨Z159,Z4086,Z159,Z159⟩,(R u120 Z1228 120),Z2179,Z3545⟩,⟨Z486,Z1407,(R u110 Z2368 110),Z3763⟩,⟨(R Z666 u79 79),(R (R Z1631 u16 16) u31 31),(R u120 Z2793 120),(R Z3913 u117 117)⟩,⟨(R u18 Z972 18),(R (R Z1901 u103 103) u117 117),(R (R Z3198 u46 46) u61 61),Z4012⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4116,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1268,Z2226,Z3593⟩,⟨(R u15 Z530 15),Z1432,(R (R (R Z2459 u16 16) u46 46) u47 47),Z3810⟩,⟨Z814,(R u98 (R u65 Z1695 65) 98),(R (R Z2938 u59 59) u61 61),Z3932⟩,⟨Z1023,(R u39 Z2015 39),Z3318,(R (R Z4029 u87 87) u117 117)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4134,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1316 82),Z2254,Z3635⟩,⟨(R Z590 u16 16),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1765 39),Z2990,Z3951⟩,⟨(R u18 Z1081 18),Z2076,Z3397,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4054,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1094 18),Z2088,Z3449⟩,⟨⟨Z380,Z4140,Z380,Z380⟩,Z1341,Z2259,Z3680⟩,⟨Z611,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2610,Z3868⟩,⟨(R u18 Z894 18),Z1799,Z2997,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4072,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1188,(R u98 Z2145 98),Z3500⟩,⟨⟨(R u65 Z440 65),(R Z4160 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨(R u15 Z633 15),Z1516,Z2719,(R Z3900 u87 87)⟩,⟨Z926,Z1850,Z3112,Z3997⟩⟩,⟨⟨⟨Z187,(R Z4092 u115 115),Z187,Z187⟩,Z1242,Z2198,Z3560⟩,⟨(R u15 Z513 15),Z1414,(R u110 Z2375 110),Z3791⟩,⟨Z702,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u120 (R u119 Z2888 119) 120),Z3920⟩,⟨(R u82 Z997 82),(R u110 (R u98 Z1936 98) 110),(R u110 Z3220 110),(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1282,Z2231,Z3602⟩,⟨Z546,Z1439,Z2479,Z3830⟩,⟨Z819,(R u98 Z1732 98),(R Z2963 u125 125),Z3938⟩,⟨Z1038,Z2052,Z3325,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),Z2102,Z3462⟩,⟨⟨Z402,(R Z4144 u117 117),Z402,Z402⟩,Z1355,Z2266,Z3686⟩,⟨Z615,Z1501,(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),Z3015,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1208 u56 56),(R u110 (R u98 Z2154 98) 110),Z3524⟩,⟨⟨(R u65 Z449 65),Z4167,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1399,(R u110 Z2359 110),Z3738⟩,⟨Z651,Z1525,(R (R Z2726 u55 55) u61 61),Z3905⟩,⟨Z937,Z1860,(R (R Z3120 u123 123) u128 128),Z4002⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4098,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1254,(R Z2218 u111 111),Z3575⟩,⟨(R u15 Z519 15),Z1424,(R u110 Z2379 110),Z3799⟩,⟨(R u110 Z712 110),(R u34 (R u1 Z1663 1) 34),(R u120 (R u119 Z2895 119) 120),Z3924⟩,⟨(R u82 Z1007 82),(R u39 Z1959 39),(R u63 Z3267 63),(R Z4021 u87 87)⟩⟩,⟨⟨⟨Z262,Z4126,Z262,Z262⟩,Z1288,Z2239,Z3616⟩,⟨Z558,Z1446,(R (R Z2537 u115 115) u117 117),Z3839⟩,⟨Z823,(R u98 Z1739 98),Z2968,(R Z3943 u87 87)⟩,⟨Z1048,(R u120 Z2056 120),Z3335,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4063,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1151 u31 31) u55 55),Z2111,Z3467⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,(R (R Z1367 u31 31) u59 59),Z2271,Z3703⟩,⟨(R u15 Z619 15),Z1506,(R Z2670 u56 56),Z3884⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),Z3085,Z3985⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1225,Z2170,Z3540⟩,⟨Z472,Z1403,(R u110 Z2364 110),Z3758⟩,⟨Z663,(R Z1628 u31 31),Z2763,Z3910⟩,⟨(R (R Z966 u87 87) u115 115),Z1872,Z3188,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4102,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3582⟩,⟨(R u15 Z525 15),Z1428,(R (R Z2456 u46 46) u47 47),Z3806⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),(R (R Z2933 u59 59) u61 61),Z3929⟩,⟨(R u82 Z1011 82),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u63 Z3274 63),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z288,Z4131,Z288,Z288⟩,(R u18 Z1299 18),Z2250,Z3620⟩,⟨Z565,Z1455,(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z2978,Z3947⟩,⟨(R (R Z1075 u87 87) u117 117),Z2065,Z3349,(R Z4044 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,Z1182,Z2117,Z3493⟩,⟨⟨(R u1 Z423 1),(R Z4155 u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1389 u95 95) u123 123),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3718⟩,⟨Z628,Z1510,(R u120 Z2692 120),Z3895⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1838 98),(R Z3094 u59 59),Z3991⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,(R Z1229 u87 87),(R (R Z2191 u47 47) u59 59),Z3546⟩,⟨Z497,Z1410,(R u110 Z2369 110),Z3764⟩,⟨Z671,Z1649,(R u120 Z2794 120),Z3915⟩,⟨(R u18 Z974 18),Z1905,(R Z3199 u61 61),Z4013⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4117,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1273,Z2227,Z3594⟩,⟨(R u15 Z531 15),Z1433,(R (R Z2460 u16 16) u47 47),Z3813⟩,⟨Z815,(R u34 Z1723 34),Z2948,Z3933⟩,⟨Z1025,(R u39 Z2016 39),Z3319,(R Z4031 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R Z4135 u115 115),(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,(R u82 Z1322 82),Z2255,Z3637⟩,⟨Z593,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R u82 (R u65 Z859 65) 82),Z1766,Z2991,Z3952⟩,⟨(R u18 Z1083 18),Z2077,Z3417,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
