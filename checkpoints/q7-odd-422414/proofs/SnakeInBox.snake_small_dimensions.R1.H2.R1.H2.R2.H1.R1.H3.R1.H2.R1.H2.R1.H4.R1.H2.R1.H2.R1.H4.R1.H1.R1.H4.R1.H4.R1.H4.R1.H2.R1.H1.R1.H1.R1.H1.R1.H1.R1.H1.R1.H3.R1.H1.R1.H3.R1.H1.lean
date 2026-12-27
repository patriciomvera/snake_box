import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2570664 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 117660629778496) (lf 141838208024582) (lf 141838208024582)) (lf 129204227498123) (lf 120410953375891) (lf 139104933028021)) (node (lf 918828891648401546) (lf 132503030833297) (lf 51133398278171) (lf 3522845)) (node (lf 100615582834823) (lf 66524279136297) (lf 128108608643239) (lf 3162451)) (node (lf 88521223381137) (lf 117661167575174) (lf 132507057873101) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 119861129461846) (lf 11208351879) (lf 11208351879)) (lf 1417387) (lf 14832836821) (lf 16712007896)) (node (lf 3288473615) (lf 32439284424723) (lf 999919527894007962) (lf 3244331)) (node (lf 972861642219094152) (lf 12550824107) (lf 62129454243881) (lf 3408225)) (node (lf 56628540153895) (lf 58829979607051) (lf 16040943847) (lf 100065759117336))) (node (node (node (lf 900812294115631238) (lf 136354877866086) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899384334) (lf 119311441748119) (lf 8658067569)) (node (lf 5570256915) (lf 1089971177462849682) (lf 121510733389981) (lf 3211577)) (node (lf 102814874558611) (lf 12953428125) (lf 1925227) (lf 3391851)) (node (lf 819750800968704134) (lf 630797) (lf 1990771) (lf 117658213859356))) (node (node (lf 13624270987) (lf 35737416605713) (lf 5973401625) (lf 3350935)) (node (lf 954862087519248530) (lf 31339772698647) (lf 194621209362531) (lf 3195205)) (node (lf 121506840682651) (lf 696397) (lf 1071986469458690218) (lf 3375481)) (node (lf 1044931881915957384) (lf 1728595) (lf 2007157) (lf 119858981978166)))) (node (node (node (node (lf 9799024774) (lf 131954281152576) (lf 9799024774) (lf 9799024774)) (lf 129205167022219) (lf 1089988771796639890) (lf 1135043461982617780)) (node (lf 1140973575) (lf 132504104607889) (lf 1558295504352788506) (lf 3473695)) (node (lf 118209782145159) (lf 35737953443865) (lf 131407143526599) (lf 3342675)) (node (lf 88521156264080) (lf 5973286983) (lf 130307900154029) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 133055269191766) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 14832803989) (lf 1711438235534524524)) (node (lf 6493974569610265067656) (lf 11289920813158069854226) (lf 8389369947) (lf 3408175)) (node (lf 1946378259) (lf 102816283967642) (lf 136905372803303) (lf 3539297)) (node (lf 56628540137479) (lf 120410282221707) (lf 1974385) (lf 117657945423896))) (node (node (node (lf 2885787659) (lf 136355146301546) (lf 2885787659) (lf 2885787659)) (lf 1071953480082866342) (lf 122609976631495) (lf 1056889)) (node (lf 10403111059) (lf 7852171315) (lf 1135028616763703500) (lf 3391803)) (node (lf 120409073885339) (lf 16979959965) (lf 58830516477995) (lf 3342701)) (node (lf 1384489) (lf 15906480331) (lf 1666395641519816786) (lf 131951865233436))) (node (node (lf 7453250302387237781643) (lf 62126769446929) (lf 5973286937) (lf 3547567)) (node (lf 3691192343) (lf 1396146124410372118) (lf 16242229475) (lf 3342661)) (node (lf 10805813397) (lf 1745101) (lf 1941613) (lf 3219847)) (node (lf 58827831877675) (lf 63227623530515) (lf 68727329415221) (lf 136351656640566)))) (node (node (node (node (lf 4764852231) (lf 1753174) (lf 4764852231) (lf 4764852231)) (lf 1053944578930204810) (lf 7852433491) (lf 13872528070710125199448)) (node (lf 9961448974183116652550) (lf 8855301943827497320592) (lf 121510733439131) (lf 3195173)) (node (lf 1253401) (lf 94300641405253634983526424) (lf 1071984270166999238) (lf 3539287)) (node (lf 160532187676712) (lf 14564270279) (lf 139104127393965) (lf 119856431841296))) (node (node (node (lf 110511187370119) (lf 128657491050586) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 48934106587159) (lf 16980549869)) (node (lf 792721505079378056) (lf 133602945179827) (lf 6241820701) (lf 3277107)) (node (lf 50031738724379) (lf 16980123835) (lf 136904835915945) (lf 3424615)) (node (lf 127005338443943) (lf 119860459298954) (lf 7584161841) (lf 131951596797976))) (node (node (node (lf 2885902347) (lf 138554572243056) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 999917878962176150) (lf 1056833)) (node (lf 14161240211) (lf 12148170901) (lf 1135028616360984732) (lf 3375425)) (node (lf 981870491076804746) (lf 1135012671294636188) (lf 1630361895557480490) (lf 3482023)) (node (lf 7046832169) (lf 15906480269) (lf 134706483716307) (lf 105564793733166))) (node (node (lf 112709673787531) (lf 106114751783081) (lf 136903762043081) (lf 3244303)) (node (lf 47832446984211) (lf 12282380438) (lf 57731273482279) (lf 3162443)) (node (lf 10537312397) (lf 56629748359175) (lf 68726792478797) (lf 3539325)) (node (lf 10994520702001000833034) (lf 63228026183699) (lf 13724936101522781667380) (lf 117660227125306)))) (node (node (node (node (lf 10134560903) (lf 1966192) (lf 10134560903) (lf 10134560903)) (lf 3288702989) (lf 14564368595) (lf 136905641238745)) (node (lf 95667176464522) (lf 32439284441139) (lf 999920078253867210) (lf 3326245)) (node (lf 119307280507017) (lf 172627285393450) (lf 1071983720075411622) (lf 3539291)) (node (lf 12081004712) (lf 14564270217) (lf 1135039063399170220) (lf 133050571571216))) (node (node (node (lf 110512261177481) (lf 138553095848026) (lf 110512261177481) (lf 110512261177481)) (lf 26941189316623) (lf 1540279456911474710) (lf 3129472)) (node (lf 1812127763) (lf 133603213631667) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 6107127819) (lf 16980074669) (lf 136904835670185) (lf 3211625)) (node (lf 100617059360903) (lf 6241755211) (lf 1085498367919587504) (lf 100066027552796))) (node (node (lf 11476770955) (lf 62125695688745) (lf 1777753) (lf 3227907)) (node (lf 86321931657363) (lf 16443154581) (lf 193522637176920) (lf 3506497)) (node (lf 1286173) (lf 175930450911280) (lf 131407411962027) (lf 3277173)) (node (lf 15637749927) (lf 925769) (lf 134156727894226) (lf 102266795671606))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 136903761928345) (lf 3277083)) (node (lf 47832446984199) (lf 66524279136309) (lf 1612345848116068390) (lf 3342667)) (node (lf 157231907782670) (lf 127008023060679) (lf 62129722466349) (lf 3441023)) (node (lf 96218878664843) (lf 120410953392339) (lf 136905641320629) (lf 131953878499386))))) (node (node (node (node (node (lf 1138823) (lf 119859653066816) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 133605092909203) (lf 136905641074869)) (node (lf 918828892453707914) (lf 106114751733905) (lf 1558296054712647754) (lf 3359007)) (node (lf 118207768879239) (lf 66524279136281) (lf 131407277777095) (lf 3227987)) (node (lf 106113677893785) (lf 126457260597382) (lf 132507057873069) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 16443449557) (lf 2072701)) (node (lf 88520417992841) (lf 63225878470707) (lf 1810525) (lf 3309867)) (node (lf 972865490711134344) (lf 12550824091) (lf 66527500755017) (lf 3440993)) (node (lf 30239724199943) (lf 1486237360156401674) (lf 16040943791) (lf 102264782405656))) (node (node (node (lf 900812294652502150) (lf 138553901154406) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360112928808026126) (lf 122610110881991) (lf 1056893)) (node (lf 5570453523) (lf 1089973376486105234) (lf 139103053766813) (lf 3277113)) (node (lf 120407060603027) (lf 16980123821) (lf 59930565173323) (lf 3457387)) (node (lf 1035927981531660455) (lf 7315628109) (lf 64329148555315) (lf 119857237147676))) (node (node (lf 11476885643) (lf 62126769446957) (lf 8120901717) (lf 3449251)) (node (lf 1237015) (lf 1396146674501828646) (lf 194621209395299) (lf 3227973)) (node (lf 10537361557) (lf 178126521466952) (lf 1071986469458493610) (lf 3424633)) (node (lf 1400875) (lf 50033618231379) (lf 68727597867123) (lf 126456051843126)))) (node (node (node (node (lf 1105927) (lf 133053792796736) (lf 1105927) (lf 1105927)) (lf 837765199746654346) (lf 1089990970819895442) (lf 2039929)) (node (lf 3154255887) (lf 7084346957107568115856) (lf 122610379350227) (lf 3490079)) (node (lf 819738705199775878) (lf 66524816023593) (lf 131407143526567) (lf 3359063)) (node (lf 105563922071704) (lf 7047028807) (lf 139104396091597) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 136353804124246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 16443416725) (lf 1711438235534524508)) (node (lf 720655664502898824) (lf 11289920815357093109778) (lf 6241869853) (lf 3457327)) (node (lf 1946378251) (lf 12953542837) (lf 132506789404873) (lf 3162467)) (node (lf 10847144907794660253702) (lf 129206375243915) (lf 7584194665) (lf 119856968712216))) (node (node (node (lf 1812062219) (lf 138554169589866) (lf 1812062219) (lf 1812062219)) (lf 1071953480082866318) (lf 122609976631447) (lf 8658034753)) (node (lf 12013723795) (lf 3825639445) (lf 995415378645057692) (lf 3506491)) (node (lf 120409073868947) (lf 864793395117523100) (lf 1630362445917470794) (lf 3285391)) (node (lf 3825541159) (lf 13758980237) (lf 1666395641519816754) (lf 133051376877596))) (node (node (lf 9887797121270329483274) (lf 106114751783085) (lf 8120901657) (lf 3383707)) (node (lf 5838675991) (lf 100617327796375) (lf 16242262243) (lf 3162439)) (node (lf 121506840682645) (lf 14228750536) (lf 68727060930667) (lf 3375485)) (node (lf 32438747488267) (lf 63228026216531) (lf 68727597867093) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 1785946) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 5973385237) (lf 13872528070710125199416)) (node (lf 96216999387275) (lf 8855301943827497287824) (lf 122610245066955) (lf 3227941)) (node (lf 119307280507029) (lf 94300641436780481642561560) (lf 1071984270166999206) (lf 3359067)) (node (lf 1417385) (lf 15638012103) (lf 1135039063399415980) (lf 126453501706256))) (node (node (node (lf 110512261111943) (lf 131956025983066) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 48934106488855) (lf 16980549853)) (node (lf 792721505079361672) (lf 133603213615283) (lf 8389369933) (lf 3309875)) (node (lf 3959644179) (lf 12550840477) (lf 136905372803273) (lf 3457383)) (node (lf 100616656707719) (lf 128656552321162) (lf 13577380161132188991536) (lf 133051108442136))) (node (node (node (lf 5033385995) (lf 136355683172466) (lf 5033385995) (lf 5033385995)) (lf 35737416622125) (lf 972895731106496662) (lf 3162371)) (node (lf 14161436819) (lf 16443154611) (lf 14967070935) (lf 3408193)) (node (lf 981886983818403986) (lf 1581121) (lf 131407546245323) (lf 3391859)) (node (lf 7046897705) (lf 1062970472097464460) (lf 134706483716275) (lf 1425454))) (node (node (lf 95118293049483) (lf 97318524493969) (lf 119311441666201) (lf 3178773)) (node (lf 3691175943) (lf 12282282134) (lf 56631493189671) (lf 3195211)) (node (lf 14832345237) (lf 56630687883271) (lf 68726792478765) (lf 3359103)) (node (lf 10994736874783114616842) (lf 12470404365078758055954) (lf 13724936103172250435636) (lf 119859250413626)))) (node (node (node (node (lf 11208302727) (lf 1982578) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 14832804051) (lf 136905574121688)) (node (lf 95667176464518) (lf 63225610018867) (lf 999920078253867162) (lf 3211559)) (node (lf 720660063086346376) (lf 172627285393434) (lf 1908841) (lf 3244381)) (node (lf 1368103) (lf 15638012041) (lf 16175194347) (lf 136349106503696))) (node (node (node (lf 110512261243017) (lf 128658296356966) (lf 110512261243017) (lf 110512261243017)) (lf 25841409253391) (lf 1540279456911376406) (lf 1958111)) (node (lf 3422740499) (lf 133602945163411) (lf 139103053766869) (lf 3506487)) (node (lf 6107389979) (lf 16980074653) (lf 1080992019110232232) (lf 3309929)) (node (lf 127005875364007) (lf 7315497035) (lf 132507124990128) (lf 102265050841116))) (node (node (lf 13624254603) (lf 35737416622097) (lf 5973401685) (lf 3260675)) (node (lf 99516339658901) (lf 1499191) (lf 1859683) (lf 3522881)) (node (lf 1279072873654468628) (lf 1441222253865271344) (lf 131407411765419) (lf 3309941)) (node (lf 11879653513) (lf 598033) (lf 134156727894194) (lf 105565330604086))) (node (node (lf 112710479126669) (lf 132503030849681) (lf 977398781112287384) (lf 3375389)) (node (lf 84023517546404981246148614) (lf 35737953558569) (lf 1612345298024710182) (lf 3178833)) (node (lf 19193348118) (lf 118210990497927) (lf 13429734148749316948012) (lf 3473791)) (node (lf 129204361732267) (lf 133605092925651) (lf 139104664576213) (lf 136351925076026))))) (node (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 133605361344659) (lf 1117027414004367540)) (node (lf 1171471) (lf 132504104607913) (lf 1558296054712647706) (lf 3408159)) (node (lf 118209782161559) (lf 35737953542169) (lf 131407277777063) (lf 3277139)) (node (lf 106113677893777) (lf 1646665) (lf 139104127639757) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 128657222615126) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 14564368533) (lf 68727329366109)) (node (lf 97316510998665) (lf 63225610002451) (lf 6241869909) (lf 3326251)) (node (lf 972865490711117960) (lf 12550758555) (lf 66527500754985) (lf 3490145)) (node (lf 56628540203047) (lf 1486246156249423882) (lf 16040911023) (lf 105563317338136))) (node (node (node (lf 1138699) (lf 131957099724906) (lf 1138699) (lf 1138699)) (lf 131403519221927) (lf 122610110881943) (lf 8658067521)) (node (lf 10134659219) (lf 1482805) (lf 139103053717661) (lf 3309881)) (node (lf 102814874558603) (lf 16980123805) (lf 59930565173291) (lf 3178861)) (node (lf 1035923583082487942) (lf 7315496973) (lf 64329148424243) (lf 126454307012636))) (node (node (lf 13624369291) (lf 35737416572945) (lf 5973385241) (lf 3482023)) (node (lf 1677910035) (lf 1396146674501828630) (lf 133606435250403) (lf 3260741)) (node (lf 10537361549) (lf 1679561) (lf 1062978719843958954) (lf 3449251)) (node (lf 32438747504683) (lf 63227757764691) (lf 66528306159669) (lf 128655075131446)))) (node (node (node (node (lf 1543626759) (lf 136352327729216) (lf 1543626759) (lf 1543626759)) (lf 1053944579064430763) (lf 5973385299) (lf 66528306077785)) (node (lf 3154239499) (lf 8855301943827497320616) (lf 122610379350171) (lf 3522847)) (node (lf 963853893275631750) (lf 66524816023577) (lf 127008828350631) (lf 3424599)) (node (lf 105563922071696) (lf 729161) (lf 139104396091565) (lf 1179664))) (node (node (node (lf 84122371432583) (lf 138552827412566) (lf 84122371432583) (lf 84122371432583)) (lf 1417357) (lf 1761367) (lf 1711438235534458972)) (node (lf 792713258540826760) (lf 102816619602099) (lf 68725718605853) (lf 3522863)) (node (lf 3959660571) (lf 12953542829) (lf 132506789404841) (lf 3309923)) (node (lf 100617059377319) (lf 129207314768011) (lf 62129722695729) (lf 126454038577176))) (node (node (node (lf 2885804043) (lf 133057014022256) (lf 2885804043) (lf 2885804043)) (lf 1071953480082833550) (lf 122609976533143) (lf 1056881)) (node (lf 14161207443) (lf 7852204085) (lf 1135028616763703452) (lf 3522875)) (node (lf 120409073868939) (lf 1135012671697354924) (lf 1630362445917470762) (lf 3375473)) (node (lf 7046766631) (lf 15906611405) (lf 1666395641519685682) (lf 136349911810076))) (node (node (lf 86321394720907) (lf 97318524526737) (lf 136903762043093) (lf 3244301)) (node (lf 3691175955) (lf 100617260679318) (lf 1892455) (lf 3211591)) (node (lf 10805813389) (lf 1630279) (lf 62129722712141) (lf 3391869)) (node (lf 58827831894059) (lf 50033618214931) (lf 68727597867061) (lf 105565599039546)))) (node (node (node (node (lf 4765048839) (lf 1884262) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 7852499029) (lf 13872528070710125068344)) (node (lf 96216999387271) (lf 8855301943827363070096) (lf 122610245066907) (lf 3260709)) (node (lf 88520954929289) (lf 1531963) (lf 1044962122311188646) (lf 3391835)) (node (lf 1482921) (lf 13490512009) (lf 1080994218401956012) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 133055537627226) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349415) (lf 47834326425623) (lf 16980484317)) (node (lf 1204243) (lf 133602810945683) (lf 6241755165) (lf 3326259)) (node (lf 6107127827) (lf 16980074677) (lf 136905372803241) (lf 3506535)) (node (lf 127005875314855) (lf 128657491845258) (lf 132507192074417) (lf 136349643374616))) (node (node (node (lf 9597722763) (lf 138554706460786) (lf 9597722763) (lf 9597722763)) (lf 62125695688749) (lf 999917878962077846) (lf 3187075)) (node (lf 7748434236364146507923) (lf 1482901) (lf 14967062742) (lf 3440961)) (node (lf 981886983818403978) (lf 1441222253865271344) (lf 130307900334283) (lf 3424627)) (node (lf 11879653543) (lf 925773) (lf 134706483585203) (lf 131953073193006))) (node (node (lf 112710479093899) (lf 132503030849705) (lf 136903762043033) (lf 3162391)) (node (lf 5838659591) (lf 100617260679318) (lf 1612345848116297798) (lf 3244363)) (node (lf 8117288054694580748428) (lf 1468220762355195910) (lf 68727060930637) (lf 3383707)) (node (lf 10994736881380184383498) (lf 12470512451469814947858) (lf 139104933028083) (lf 126456320278586)))) (node (node (node (node (lf 13355786375) (lf 2031736) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 16443416787) (lf 16712106216)) (node (lf 95667109314694) (lf 63225878454323) (lf 999920078253801626) (lf 3309863)) (node (lf 7969714099905612644488) (lf 172627285327898) (lf 66528037642343) (lf 3318163)) (node (lf 30239724216359) (lf 1044953874296258696) (lf 16175194343) (lf 138548129792016))) (node (node (node (lf 756688309946753158) (lf 131956831289446) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360113478899417126) (lf 1540278906820018198) (lf 1949918)) (node (lf 5570224147) (lf 133603213598867) (lf 121510733455517) (lf 3522871)) (node (lf 50031738707987) (lf 12953493661) (lf 1117020816129196200) (lf 3342697)) (node (lf 127005338427527) (lf 761933) (lf 132507124957360) (lf 105563585773596))) (node (node (lf 10403045515) (lf 62126769446959) (lf 5973401673) (lf 3293443)) (node (lf 117108525703317) (lf 31339772796967) (lf 63229100089443) (lf 3547567)) (node (lf 1279072873654468620) (lf 12953460897) (lf 129207851638955) (lf 3342709)) (node (lf 15637815465) (lf 925713) (lf 134156727763122) (lf 1490998))) (node (node (lf 112711552868493) (lf 106114751766673) (lf 1117012018828214424) (lf 3391773)) (node (lf 100615582834835) (lf 35737953558553) (lf 131407277777123) (lf 3211601)) (node (lf 19193348110) (lf 127007083520135) (lf 13429788193594314162220) (lf 3506559)) (node (lf 102815948431499) (lf 133605361361107) (lf 139104664576181) (lf 138550948364346))))) (node (node (node (node (node (lf 1204363) (lf 128655746220096) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 981902380739747986) (lf 1135041812513849524)) (node (lf 1140973579) (lf 132503030800529) (lf 1558296054712582170) (lf 3440927)) (node (lf 118209782145171) (lf 66524816023605) (lf 128108608413863) (lf 3293523)) (node (lf 106113677861009) (lf 598087) (lf 139104127639725) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 1450157) (lf 16443482325) (lf 14020102025498824900700)) (node (lf 97317584773257) (lf 11289668611578937106450) (lf 6241869901) (lf 3359023)) (node (lf 1269787) (lf 102816351084699) (lf 13282196226605859799080) (lf 3514795)) (node (lf 56628003266567) (lf 129207314784459) (lf 1080995317913796782) (lf 1245208))) (node (node (node (lf 1006739467) (lf 133056611369066) (lf 1006739467) (lf 1006739467)) (lf 792729753094504590) (lf 119311441649815) (lf 8658034801)) (node (lf 12013707411) (lf 3825639475) (lf 139103053652125) (lf 3359035)) (node (lf 120407060603019) (lf 16980025501) (lf 59930564976683) (lf 3244397)) (node (lf 1035927981128999046) (lf 14832738507) (lf 63228563054643) (lf 128653330300956))) (node (node (lf 13624500363) (lf 62126769446953) (lf 8120901705) (lf 3514795)) (node (lf 1677910023) (lf 1396146674501730326) (lf 15705358563) (lf 3293509)) (node (lf 14832345243) (lf 1745097) (lf 1071985919098699946) (lf 3187075)) (node (lf 58827026571307) (lf 63228026200147) (lf 68727329415253) (lf 131953610063926)))) (node (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (lf 1053937981860438154) (lf 6241820755) (lf 66528305946681)) (node (lf 3154239495) (lf 8855234388183685070992) (lf 121510733439179) (lf 3178789)) (node (lf 963870385950048390) (lf 94298575369917379513745432) (lf 131407143297191) (lf 3490135)) (node (lf 105563922038928) (lf 860233) (lf 132507057627309) (lf 117657408552976))) (node (node (node (lf 92919001325703) (lf 126458467762266) (lf 92919001325703) (lf 92919001325703)) (lf 1941677) (lf 48934106587207) (lf 139104664527069)) (node (lf 792721505079378060) (lf 100617462112403) (lf 8389369941) (lf 3162419)) (node (lf 6107144219) (lf 12953542813) (lf 136904835915977) (lf 3342691)) (node (lf 96218610196615) (lf 128657491853515) (lf 7584194609) (lf 128653061865496))) (node (node (node (lf 5033287691) (lf 136355548954736) (lf 5033287691) (lf 5033287691)) (lf 1071952929991475342) (lf 999917878962176198) (lf 8657969217)) (node (lf 12013756563) (lf 1482931) (lf 1135028616763637916) (lf 3350935)) (node (lf 837755303000948874) (lf 1135009372759752860) (lf 1630362445917274154) (lf 3457393)) (node (lf 3825606697) (lf 14832738445) (lf 1666395090623021106) (lf 138548935098396))) (node (node (lf 95117487743115) (lf 132503030849709) (lf 119311441764505) (lf 3162383)) (node (lf 5838659603) (lf 12282380454) (lf 57731273482311) (lf 3342663)) (node (lf 14832378013) (lf 56630687899719) (lf 62129722712109) (lf 3416479)) (node (lf 58827026554891) (lf 63227757748243) (lf 13724918087124272185396) (lf 1523770)))) (node (node (node (node (lf 9597689991) (lf 1917034) (lf 9597689991) (lf 9597689991)) (lf 7315234859) (lf 7852433429) (lf 13872528070709319761976)) (node (lf 79174434898054) (lf 1466419) (lf 122610245001371) (lf 3309861)) (node (lf 119307817394327) (lf 32439015923739) (lf 1071984270166769830) (lf 3490139)) (node (lf 1482925) (lf 15638143177) (lf 1135037413930401964) (lf 131951059927056))) (node (node (node (lf 110511187435657) (lf 136354072559706) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349391) (lf 1540279456911474758) (lf 139104597410012)) (node (lf 1543675923) (lf 102816619585683) (lf 8389369885) (lf 3359031)) (node (lf 3959644171) (lf 12550774941) (lf 132506789159081) (lf 3178857)) (node (lf 127004935774343) (lf 630859) (lf 132507124990184) (lf 138548666662936))) (node (node (node (lf 10403029131) (lf 138555109113976) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 999917328870719638) (lf 3195139)) (node (lf 10182981059645284720658) (lf 2007221) (lf 761945) (lf 3473729)) (node (lf 981886983751221386) (lf 175930450911288) (lf 130307900334251) (lf 3178869)) (node (lf 11342766217) (lf 630801) (lf 133605898215603) (lf 136351119769646))) (node (node (lf 112711552835723) (lf 106114751783057) (lf 136903762026649) (lf 3244315)) (node (lf 5838921751) (lf 35737953558581) (lf 1612345848116297766) (lf 3260747)) (node (lf 1812127759) (lf 1468229558448218118) (lf 68727060930605) (lf 3408255)) (node (lf 102816082665643) (lf 12470512453668838203410) (lf 136905641320661) (lf 128655343566906)))) (node (node (node (node (lf 10134610055) (lf 2064508) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 14295916693) (lf 16712106200)) (node (lf 1187857) (lf 63225475784723) (lf 990912328639266970) (lf 3162411)) (node (lf 972865490711134356) (lf 1414162721943142426) (lf 62129454243913) (lf 3375457)) (node (lf 56628003282983) (lf 1663051) (lf 16175194287) (lf 85772107743256))) (node (node (node (lf 900803498022609030) (lf 133056342933606) (lf 900803498022609030) (lf 900803498022609030)) (lf 1360113478899417102) (lf 122610110882003) (lf 8658067577)) (node (lf 3422773267) (lf 837769598330101906) (lf 139103053766861) (lf 3178809)) (node (lf 85232590957988797898440714) (lf 16980123829) (lf 1117024664621220008) (lf 3359083)) (node (lf 127005875298439) (lf 893005) (lf 132506990739632) (lf 1277980))) (node (node (lf 11476787339) (lf 62125695688721) (lf 8120901719) (lf 3326211)) (node (lf 954862087250813074) (lf 31339772796951) (lf 194620672491619) (lf 3178821)) (node (lf 10805813403) (lf 12953452704) (lf 1071986469458690250) (lf 3252619)) (node (lf 15637749897) (lf 1513271052548505616) (lf 133605831098546) (lf 117659958689846))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 1794139) (lf 3490077)) (node (lf 118207768879251) (lf 66524816023607) (lf 128108608643271) (lf 3260753)) (node (lf 19193315342) (lf 127008023044231) (lf 139104396091627) (lf 3539327)) (node (lf 129205167038635) (lf 133605361377491) (lf 139104933028053) (lf 1572928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4242cc3ff089d 0x1e2a3e8c25f04d2 0x1e163e8878504ba 0x1b44341c7750d05) (w 0x1eb23e8c17b0f17 0x1dd4368485b88d6 0x217e3c5835890bb 0x1fec430c13b02f5)) (q (w 0x19a436d4863906e 0x2102432c35b0db7 0x199c36c485b90b6 0x1d8a433c68b06b6) (w 0x21ae36a88698eca 0xdaa436c4e50a21 0x1dd4353486f88e6 0x1d8c3b2872290e3))) (q (q (w 0x1d8e28e86108e47 0x21ce417813b0fe9 0x5fc43ac6830e3d 0x19ac3b9863890ef) (w 0x21e63ba87728cd7 0x1b1a43dc6390e3e 0xf743c946c78eea 0x1c7434b487d907a)) (q (w 0xd8c43fc1910dce 0x1cce33287329103 0x21e43b0488389f6 0x1d8c442c63910f3) (w 0x1a9e42e86a6910f 0x1a32444c1d90a7d 0x814127468d8cd2 0x22360d2823c9117)))) (q (q (q (w 0x223e42783dd0f35 0x404448c1b905e5 0x225612e835a9127 0x225e41984ab0f91) (w 0x199c44cc77d0c71 0x38c178489b8d16 0x227e0818454913b 0x8fa450c13b02f9)) (q (w 0xaf400448a383da 0x1abe3b386ae914b 0xaa60c882a90d1e 0x10a453c2ff05c5) (w 0x143c22a48a98036 0x3a40bf48ab8c7a 0x22be36386d0915b 0x144a458c57f0b6d))) (q (q (w 0x11d431048b38376 0x22de2fa85dc916b 0x22e61ac878b02fd 0x22ee407832f0ff9) (w 0x22ec1a2833b0fd9 0x1db43b787209177 0x22fe299861a917b 0x1b64392c7270e49)) (q (w 0x198e33186b89183 0x1ae63b6876f0da5 0x230e0a181470011 0x1c7c389c7750e25) (w 0x231e33386ca918b 0x1a14364c76f0d91 0x231e46387169193 0x22465c8c30fe5))))) (q (q (q (q (w 0x232c466c141028a 0x1de63bc86389197 0x922237c46f10dd 0x1994355486f8376) (w 0x5540038152919f 0x5563ba86b682a7 0xa5c18d46b78da2 0x1c363b2870c91a3)) (q (w 0x1dea385c7750e15 0x234e31c86ab0ea2 0x19a435648d58482 0x235e0fc824a8d5b) (w 0xdaa46cc1bb05e9 0x1dbc3b648db897e 0x199e333868a91bb 0x662345c4750c3d))) (q (q (w 0x1da434848df83b2 0x662348c1910d82 0x1b7c1b146c184d6 0x644330869891c3) (w 0xd8c165887e8cc3 0x1a662fa861e8597 0x237a360c2710d81 0x21fe30f86210bf2)) (q (w 0x22471c8c106b1 0x100422848e58406 0x23a6102824891cf 0x176a475c2050ac5) (w 0x13942b048ed8bea 0x23c63b7871491df 0x23ce32886491019 0xb54214817301c1)))) (q (q (q (w 0x1994344817e82e7 0xb3c17746ab8d56 0x23de0dd86c111eb 0x1dca47cc1bb049d) (w 0x1dce31c835910ba 0x13e242ec203049d 0x219c0bf48fb8a3a 0x23f6348831090cf)) (q (w 0x5d247fc2d101c1 0x1aac12049018982 0x24160ec85bc9207 0x241e3fa812d0f89) (w 0x5fa3bec7270ef9 0x192442749099136 0xadc178490b8c9a 0xe5c2de490d81fa))) (q (q (w 0x2446332874e921f 0x244e110822f0ac5 0x16f239fc7750e7d 0x7b418e47758a36) (w 0x245e12d835a922b 0x2a23aac7650ea9 0x16ea48cc05900be 0x15a42dc491b8ad2)) (q (w 0x18ac35c8356923b 0x1f840d2882e923f 0x248e3b086169243 0xd5a492c3dd104d) (w 0x22bc18d49278da2 0x24ae3b386529253 0x24b60c880010d1e 0x1d4a497c1e703de)))))) (q (q (q (q (q (w 0x7b412147538ede 0x24ce1cc80409263 0x24d642482ff100d 0x249bc29705d9) (w 0x16f2329c6550ca6 0x1784314465584f2 0x24ee2f185cc9273 0x1ed249ec21f0421)) (q (w 0xc7249fc2fd05fe 0x6541a74941915e 0x7b43eb49438326 0x19a436647d78ff6) (w 0x1b362f1862a8cd3 0x1daa4a2c1a509f5 0x252618d89478d8e 0x252e03180650acd))) (q (q (w 0x253602f80610acd 0xd6a4a7c3dd0f19 0x1474491495185fe 0x254e2bf85609247) (w 0x18da332c6650dad 0x78c12749558bc2 0x1d3a4acc19b12af 0x15fc31b46658cca)) (q (w 0x256e1ee87b08e9f 0x236a492c9250f1d 0x236e24c84bb8976 0x12824aec94f1031) (w 0x25524afc14b0802 0x126a4aac5c90ad2 0x1d443a149618296 0x1d4616b86368e87)))) (q (q (q (w 0x258e11082270495 0x259631b82d70c09 0x1d024b3c2a30635 0x107420447418ede) (w 0x25ae26e855092d3 0xc624b6c39903c1 0x694171496f8cd2 0x1c063b3870092e3)) (q (w 0x1d9c37849738dbe 0x1bc61b183a30dbe 0x7824bac5e3103d 0x1e5a4bbc3950726) (w 0x9743eac7d504b6 0x1e143ea49798466 0x25ee2b5862c8fab 0x20324bec1e30651))) (q (q (w 0xffc250497f8606 0x1cc63b287309303 0x1d96012802908ad 0x14f24c1c42106d5) (w 0x26162db85bb03ba 0xe66211839906d5 0xa4614981930521 0xa4e40284dd100d)) (q (w 0x186a4c3c9550a95 0xd7a4c4c51b0bc2 0x1dac316498b84a2 0x449586de931b) (w 0x168c27346df86c6 0xa84496492b8b4a 0xb5c304498f8532 0xbd24c9c6331323))))) (q (q (q (q (w 0x146c30e49958572 0xca24ccc4f7132f 0x89c1af499b8572 0x267e12885be933b) (w 0x1f024d0c4230c6d 0x1f4a4d1c8210262 0x186a4d2c78d04b6 0xe41b549a78a72)) (q (w 0x190c328880e8073 0x26ae1c883809353 0x133a471c8e309b1 0x1142266c4cd06d2) (w 0xe9c24e44cf87fe 0x11bc44f49ad897e 0x26be21385d8913f 0xd624d8c3fd0936))) (q (q (w 0x11c430d49299252 0xe4422849b38a72 0x168447749b588ae 0x41c084800891df) (w 0xf1410e8880936f 0x18b4183830b082e 0xd5c0ad815d0c56 0x19ee368867b0ed6)) (q (w 0x5ec4dcc87509b1 0x12841e3849a9377 0x26fe075817a937b 0xbc24e0c2b90bbd) (w 0x1dbc34249c3855e 0x271e464817c938b 0x21e631c88790c29 0x1dda4e4c87b09b1)))) (q (q (q (w 0x18e424189cb91e2 0x19ea4e6c6430952 0x176233dc64b025e 0x1941d949cf89ca) (w 0x6624e8c49b0932 0x19141ab49d3845e 0xb4c2ea860493ab 0x275e1e685968c0b)) (q (w 0x27662a883170b9d 0x276e28d85e10c21 0x152a4eec2850b71 0xe5402149df8ad6) (w 0x14a42de49e1803a 0x21844e2871493c7 0x1b7a38ac13b090e 0x275a1f1c3ed07c6))) (q (q (w 0xfb62de85b70456 0x271600481f90331 0x10a4ebc12d02f5 0x279605980af002e) (w 0x13624f3c4a9090d 0x27a624288c5918a 0xe9432f86cf0df1 0x16142af43a58002)) (q (w 0x27b615c85da93d7 0x6624f7c89b02f5 0x12ac4e449f18b06 0x27d6036806893e7) (w 0xd7a4fbc2091335 0x11fc26a49f98506 0x27f625189c893f7 0x18e24ffc1d50389))))))) (q (q (q (q (q (q (w 0x1db43b78a018eee 0x281604289089407 0x1df631c877d0e1d 0x226c4304a078876) (w 0x282e25b89c89413 0x189a506c38308a5 0x6cc1794a0f9406 0x284e25489c89423)) (q (w 0x1db63b6876f0eed 0x281a374c6e906c5 0x1ae4316477781ee 0x1c3e393870e942b) (w 0x1db631c876d0c59 0x82a50bc2091149 0x1dfa50cc2bf000e 0x18e418f8a1b8cd2))) (q (q (w 0x1ca436d89d4943b 0x1af636e86bc943f 0x288631c82e50efe 0x288e227802708a1) (w 0x28965118383089d 0xbc4513c0250389 0x4ec50e4a2985de 0x1dee3bd86389457)) (q (w 0xbbc1788195144d 0x28b607b817a944f 0x13d2442c8850c2d 0x3341784a2f8a3a) (w 0x28ce2d0863c9463 0x176a51ac5310c41 0xd8a51bc5f90562 0x1c7c26c46e38dc6)))) (q (q (q (w 0x120e46284829473 0xe02462c0f705c9 0x28ee28885130052 0x222628888890a31) (w 0x186a51ec321057d 0x17d431b4a3f8a52 0x290e09d831e9483 0x14ea522c44510fd)) (q (w 0x17843154a4783b2 0x17e415885dc9493 0x293609d84869497 0x1262373c6e706c5) (w 0xb4c3044a4f874e 0xbca528c5d90bbe 0x7342934a538eca 0x18f20e6c4f509f6))) (q (q (w 0x14d40cc4a558b36 0x25ce4b9836294af 0x128238bc7270e2d 0x286c31c4a59829a) (w 0x296e22c89c89437 0x136252ec59b1309 0x19c1d84a1f943e 0xc6a52fc5610abe)) (q (w 0x272c2424a1b9436 0x88410549cb8c72 0x14a42db4a618642 0x29960cd84f694c7) (w 0xbba533c2fd06b5 0x22a2534c2f1004a 0x31c47f48a983ae 0x2606269898091ff))))) (q (q (q (q (w 0x264a3eac3530fa9 0x191c3b14993884e 0x28460808a108ec7 0x1dca471c65111c5) (w 0x19740004a6b8c8a 0x197e32f80008cbb 0x232bc6570001 0x196c00046598cb2)) (q (w 0x196e34781908003 0x642347c6930321 0x1a5c0c846938d2a 0x1a5637083628323) (w 0x18e21b1c6e506c5 0x1dbc33e46398efe 0x19fe393867e8cfb 0x1caa340c6dd0d01))) (q (q (w 0x1d9c37546978ece 0x19be3b3866e8dbb 0x1a7a33ac7670ce9 0x1da4379469f8ece) (w 0x195e3b486568dc3 0x1c0a34ac7690d29 0x1d7c32c46e58ebe 0x1a3e3af868e8cb3)) (q (w 0x1bda371c75f0dc5 0x1d2c37f46eb8e96 0x63a580008de7 0xd8a349c74b0d25) (w 0x1c7438343638e96 0x197638e865c8def 0x1a92373c71d0dcd 0x1b3c35a46a58d9e)))) (q (q (q (w 0x197e367865e8d6b 0xd52302c41d0c09 0x190c50943558c8a 0x64c29e85bc8d9f) (w 0xc6a29ec5970456 0x15a44c246ff8262 0x280446e86288e07 0x1c7600d81c48e0f)) (q (w 0x16ea393c8f11401 0x34c2ed472b879a 0x1494440474b880e 0x884107475f8a46) (w 0x1c06883290ecf 0x1dbe33586d08ed3 0x1aca3bfc6db06b1 0xa140cc4a138cba))) (q (q (w 0x29be096831a94db 0x29b23bec77d0871 0x106c4d74a7184fe 0x176c20e85de935f) (w 0x29d62ce863c94e7 0x16dc2de822b0b2d 0x1656117859494ef 0x5fc07a80ef0cbd)) (q (w 0x285650a835894f3 0x1cba53dc0cd080d 0x17c1074a7d8cbe 0x2a063b7835a94ff) (w 0x2a0e1ad886b0c2d 0xa5c542c3e10bb9 0x2a263938486950f 0xbc21f6c52907d9)))))) (q (q (q (q (q (w 0x94450a4a8b852e 0x14a42db85bd0ad2 0x2a360ea82ee942b 0x49c547c3e10935) (w 0x1c3c07589bf0872 0x266a548c8990cce 0xdfc22b47678ece 0x2a56501862a9527)) (q (w 0x18b23b7c76f06ad 0x1e2c1ab491b9236 0x159c1128598952f 0x2a6e01080089533) (w 0x172254ec2971139 0x15d44404a9f8bc2 0x89c14745758aee 0xa5c2e5428f86be))) (q (q (w 0x2a86093817a8aef 0x12722cac5950c6d 0x18da551c39f024e 0xf842284aa58bfe) (w 0x2aa62f0861e954f 0x2aae09784ad0909 0x115a518c0d31461 0x8c22b4aad86da)) (q (w 0x2ac61e3855e955f 0x1bba1fac97307e9 0x131c1b549738cbe 0x89c2dd44c5898a) (w 0x1d2633087489567 0x15ea4d0c4211341 0x14ac288457b8e8e 0x144255ac3790b3a)))) (q (q (q (w 0xe4c2db4ab786f2 0x21b62d0886c9573 0x168455dc4e50abd 0x185c16685f0957b) (w 0x17ec1fd85d88be3 0x17c62f88610957f 0xbca560c5fd0bb5 0x2f41fb4ac3836a)) (q (w 0x12e21fbc4370876 0xfca25cc6e30e36 0x1c6e2e585c90186 0x2b162c083a70abd) (w 0xd7a563c33d0331 0x2b2e0c28ac98512 0x2a4a458c59b1161 0xee42a54a938212))) (q (q (w 0x230426c43b98786 0x18f2567c357159b 0x51c4c04ad189a6 0x5341d6849c95a7) (w 0x5341d6849e95ab 0x2b6647f812095af 0x2b6e28c83930a25 0x2b761948339041d)) (q (w 0x1362513ca270c11 0xf1c52f4adf896e 0x1152570c4e51576 0xb3c1604ae386fe) (w 0xe5c4584ae58652 0x2ba606c80d495cf 0x19ea575c60f0c55 0x34c3b4467b895a))))) (q (q (q (q (w 0x16742958a768ed3 0x38c5534a7786ca 0x2bbe1f085cc95db 0x162c4b24af1852e) (w 0x2bce1d9849c92cb 0x38257ac2b905dd 0x3160918125018a 0x2bde26084bd06d5)) (q (w 0x2be634786a103e5 0x18da57dc0290381 0xe7c4c34afd8b16 0x261e24d849d07c2) (w 0x2bee2898afb0a21 0x187a1f6c59d07d9 0x2c064e48aff88b2 0xdaa581c53306d5))) (q (q (w 0x82a582c47108da 0x14bc55b4b0780c6 0x2b8e0848ae2956f 0x2c2628883911475) (w 0x2c2e23c847706d5 0x1882586c5290c41 0x181c30f4b0f8a66 0x2c4e2c2836a9623)) (q (w 0x187258ac1430935 0x197434e4b178c02 0x27ae1d389ea8d3b 0x26b42c283250ac9) (w 0x2c664f5863b074e 0x172258dc5a109d1 0x137458ec7790eaa 0x10742838452963f)))) (q (q (q (w 0x414310861f05e6 0x2c8e1f084529643 0x1882592c2d70c0d 0xd40914b278a6a) (w 0x2cae01389aa9653 0x187a596c4430a21 0x10142ef4b2f8bf2 0x2cce25d8a409663)) (q (w 0x2cd62c782810b7d 0x126259bc0e902f5 0x290259cc3cd0792 0x2ce45824b3b897e) (w 0x295259ec3ff09a6 0xacc2ee4b3f887e 0x2cf459d4b418bf2 0x1e40544b3b960a))) (q (q (w 0xdac2c58a40967b 0x17625a1c3fd0976 0xae4514474b8e96 0x2d1e001810a968b) (w 0x187a5a4c5a70c79 0x14a40e24b4b8bfe 0xb242f94b4d8a6a 0xdaa2e4c5c90b9e)) (q (w 0x29e2552c4bb154a 0x12725a7c17d0256 0x4c1bb4b5195ee 0x13621bbc439086e) (w 0x1a5437647238e46 0x2d4e19f81988ddb 0x99c3304b558686 0x68427b4b5784c6)))))))) (q (q (q (q (q (q (q (w 0x3dc0bf41a18a4a 0x2d6e16382a896b3 0x17ba5aec36d09e9 0x260a5afc6e70eb6) (w 0x5344fb4b61878e 0x100c083845096c7 0x2d9e2fb85d896cb 0x26841b54b6987f6)) (q (w 0x1ca25b5c57f15ce 0x3dc430486590ca 0x14f61e4853c96db 0x16ea5b7c2cf057d) (w 0x14f44c24b71845e 0x2dce15e83288a7b 0x1d6a5bac2b50bb9 0xe8c2a5475b8dce))) (q (q (w 0x2de607189ee96ef 0x102a58ac4051629 0xe5c4444b7b8832 0xda44b24b7d8a22) (w 0x2dfe298861c92cb 0x1b4430b85b106b5 0x16c63bc866b10d2 0x10da30bc3eb0871)) (q (w 0x19ac4914b8187d6 0x231e463831c9247 0x1ba25c1c29705dd 0x187a35ac2a70d6a) (w 0x19a418e4b858c02 0x2e2635e82e6970f 0x2e2e1b583cd0b6d 0x162c2db86190c6d)))) (q (q (q (w 0x2e3e2118606971b 0xf543744b918c3a 0x2e5609884849727 0x2e5e01280cd0011) (w 0x12ac3f5833b0f71 0x104c1654b998952 0x56c0e782190782 0x12dc50f421982ba)) (q (w 0x104e25b88e28597 0xca250fc30d0fd1 0x11ac3f44b9b840a 0x194c33980d6973b) (w 0x19ce05f82a881af 0x2b3e235830d159d 0x2e7e09981370cbd 0x18aa5d0c30706ad))) (q (q (w 0x196a5d1c357059a 0xd625d2c25304ae 0x4e432e49419282 0x12ac4714ba7826a) (w 0x94c12b81909753 0x2eb616783289757 0x2ebe21184190bb1 0x2eba5d8c0950499)) (q (w 0x63408d4bb389ca 0x2ede137824a976b 0x1c425dcc419080d 0x24f41274bbb8efe) (w 0x6c4289493d849a 0x29ee20c8a7a977b 0xec2241c4ab0905 0x2efe2b385610792))))) (q (q (q (q (w 0x22622f8c75b0be1 0xd04563475b8ca2 0x97428e8a829783 0x77c1cd89e49507) (w 0x7640e34bc38166 0x2aec2728a98978b 0x2aee1cb836a9533 0x2f1e15985f90bb5)) (q (w 0x6625e4c1b10491 0x2f361968bcb8656 0x2025e7c3cd1309 0x5f2040c175045a) (w 0x251c4bd4bd1825e 0x12ec24d4915922a 0x1ab40cd824097a7 0x113c5cb845497ab))) (q (q (w 0x2f6613785ba97af 0x2f6e1b584210935 0x89c5eec2cf06a1 0x2f865bd845497bf) (w 0xafa5f1c0cb0011 0x2f962ef85d905a6 0xe0a5f3c5730c51 0x2fa622b84510722)) (q (w 0xffc2ef4beb8802 0x176416985de97db 0xafc2ef4bef87fe 0x2b925f8c3ff17de) (w 0x14a432a4bf38406 0x2f6e4de8bda8cab 0x7025fac1bb05e5 0x2fde288851903b2)))) (q (q (q (w 0xf342cc4bf986f2 0x2ff61bc836a97f7 0x7140ca82c305e1 0x67c4964bff85e6) (w 0x12dc48a4c01834e 0x1bb637683749807 0x8f2602c7530b99 0xa8c1714c078d5a)) (q (w 0x299e12e8a669813 0x1542353c6a70479 0x19b40354c0b873e 0x2b43c6406b8cb2) (w 0x30363198b248cdb 0x1592607caa90c55 0x30461d3849d079a 0x1462609c22f0b31))) (q (q (w 0x127260ac0210046 0x305e52c84090836 0xc645c1c19b1705 0x30663568669047a) (w 0xc6260dc5290a25 0xbdc4964c1d8532 0x24de0cd8936983f 0x18a2610c4dd1061)) (q (w 0x13742e54c238ad6 0x309e2fa89ec984b 0x1872614c5330b6d 0x28f42b24abb9576) (w 0x161431b83c7059e 0x176c2ec80d31576 0x662615cbaf0bea 0x30ac30f4c2d8672)))))) (q (q (q (q (q (w 0xf242b34c2b8bea 0x1aac1214c2f8ac2 0x30c6045878c8d57 0x30ce40f86cf1025) (w 0x90a61ac0e91211 0x65451e48d391a6 0x176406983970a76 0x69446a4a3d8bb6)) (q (w 0x30ac6088c3291ab 0xdac617863b08b2 0x1f22608cbaf072e 0x10e2619c8511416) (w 0x193c5334c3781ee 0x65419182be94cf 0x28f460885db01a6 0x28f61cb85d90a76))) (q (q (w 0x1872608c9710fa5 0x4b43df4a3d947a 0x4b43e44c398fde 0xb3c0cc4c3b8ff2) (w 0x2c242c48531187b 0x1d2c2498abd1532 0x30ac51985a1087e 0x28f45d785db0bb2)) (q (w 0x1d2c5628aba947b 0x28f452a859b087e 0x158251ec5d9175e 0x214254cc59b0b06) (w 0x8bc2b04abb8c9e 0x16cc12e87fe957b 0x28f651e861e987f 0x304e6178c130ac1)))) (q (q (q (w 0x1a8a4b7c96f0c71 0x71a620c1f10cba 0x310e12582470b4a 0x92c124805d1535) (w 0x6e408082f49537 0x311e2cf8bd8988b 0x16f2624c59f0491 0x1c8c30a4c4b8b3e)) (q (w 0x313611083288e47 0x14621c0cadb0701 0x8bc31b4c4f89ca 0x1246302849118a3) (w 0x314e12781fb1279 0x158262ac58d188d 0x168c0fd8c578b0e 0x1f241ee878298b3))) (q (q (w 0x12a425587ce8f07 0x317649585da98b7 0x317e3e6846b0f3d 0x318641b846b0f55) (w 0x2fa2631c4ab0f75 0x26f41d94c658806 0x6e417a4c678942 0x31ae2d18bbe98d3)) (q (w 0x20e2636c5a10a2d 0x31be62d87c3096e 0x211a638c9751035 0x178c3cc4c738bc6) (w 0x16742734c758f3a 0x13743f14c778b36 0x31ee030898098f3 0x222a635c20518d5))))) (q (q (q (q (w 0x1784542488b8b46 0x25b61cb896c950b 0x31f62288a230215 0x2263fc1af1761) (w 0x320e04a8c818126 0x6bc642c095048d 0x941264c8784e6 0x2f8c31d8c89803e)) (q (w 0x2eda645c2f305de 0x7ec54c4c8d8b46 0x187c1cb8a46991f 0x291c3104c918c3a) (w 0x3244303842306ce 0x325632086289927 0x325e1d681470939 0x18ec112822b0491))) (q (q (w 0x93402f82109933 0x327628e85b29937 0xb5c3a74c9f84ba 0x328e29985be9943) (w 0x3296294859d0b71 0x2722653c065029d 0x14d42de4ca98ca2 0x32b622282f29957)) (q (w 0x2ee2657c1490935 0x12c18e4cb1960a 0x7b443886c7047e 0x32ce0f6854c90e3) (w 0x21b61cb839110d9 0x2aca65ac52f0c41 0x192442b4cb7845e 0xbf45404cb98c86)))) (q (q (q (w 0x220c3bd4cbb8ca2 0x4c4544488389ba 0x117c23087b49513 0x32fe23587a8997b) (w 0xb4c2ea80d30585 0x32f465f882a9983 0x32fe2308810997b 0xb4c1774cc38f4e)) (q (w 0x23e62d288f8998b 0x2892122c2450c79 0x922663c44f0726 0x32c1614cc980be) (w 0xbba665c2f305de 0x168c31e4245848a 0xbc0818122999b 0x3326664824c999f))) (q (q (w 0x33460ee81d90499 0x334e22783930c41 0x335622c86211979 0x18f24adc95b0f01) (w 0x126c6374cd78b4a 0xe540204cd98946 0x336e22a81230052 0x31c47f832f057d)) (q (w 0x337e13f819899bb 0x662301c60306d5 0x492670c27d0506 0x23432f4ce381b6) (w 0x2c2c6714ce58dd2 0xd941b4847a99c7 0x29ee2208a7a99cf 0x2162606c4271819))))))) (q (q (q (q (q (q (w 0x166c562485989a6 0x23ae2d188ea958b 0x27e2531c59d14c5 0x19141ac4ce9830e) (w 0x33b631f86cc99d7 0x2f224bdc64112f5 0x7ec6464bc98b4a 0x31a60848c68991b)) (q (w 0x2e8266ec2d119b9 0x191c64f4ba18c7e 0x33be3288356993f 0x2452669c47119a5) (w 0x193460149158c82 0x33c60ec82f29807 0x2c82443c647110d 0x191448f4b2188da))) (q (q (w 0x2b3e3248ace923f 0x30fa5d1c6451745 0x167c31e4c3f8c9a 0x33d631f870699e7) (w 0x26a50ac59d1429 0x2fca04cc0990006 0x1684570409b800e 0x2fce322896e95c3)) (q (w 0x2852541c64f1505 0x19c40484a158ca2 0x18242ed4cf78cb2 0x7c5574cf994e6) (w 0xc002814e955f 0x33f6251849a99f7 0x84267fc4dd09ed 0x34061248cc9044a)))) (q (q (q (w 0x340e042819b0499 0x712682c2cf05e1 0x1152683c2c3000a 0x34042dd4d098706) (w 0x342e2cf85ba9a03 0x25ea686c01f05e5 0x3242687c72111ba 0x7e40044d118376)) (q (w 0xac415d89c49a27 0x345668882f2938b 0x14fe2898adb0a7d 0x88e1258223015d) (w 0x345e421851d10ad 0x15842af80670415 0x346e28585da9a33 0xbc268ec36f07c5))) (q (q (w 0x166268fc61d05a6 0x1462690c561185e 0x178c41643818702 0x16342dd4d239052) (w 0x349e06481509a4b 0x20a694c39b0085 0x8946234d2b87a2 0x34be08282f09a5b)) (q (w 0x139a698c59b0b75 0xae457a8cf9036a 0x34d629b85bc9a67 0x34de5a281d515e9) (w 0x181a69cc2ad0331 0x178c4264d3b883a 0x12b441b4d3d90a2 0x14743094d3f8f9a))))) (q (q (q (q (w 0x350e06885de9a83 0x288a6a2c3ff0bb1 0x4a432f4d4787fe 0xeb452c412b8256) (w 0x167c13d824a9a93 0x353619b8d389a97 0x2c6c2b24d4f8652 0x3241944b1b8ac6)) (q (w 0xbc26a9c2f11aa3 0x355615c8af5004a 0x6cc6abcd3905e1 0x2d5c3744d59804a) (w 0x115c1c889829ab7 0x84686498388a2 0x18402a83d29a1b 0xae4156860680ab))) (q (q (w 0xca402e89629abb 0x35860dc824e9abf 0x354a6b1c2271991 0x168c2b34d53856e) (w 0x348411585609acb 0x35a608382f09acf 0x33f26b5c1bb05dd 0x6d469c4cfd87c2)) (q (w 0xe026b6c2f105e6 0x280c6764d6f836a 0x2a143154d718c7e 0x1c5c3b58a85890a) (w 0x33b26b9c8990cd6 0x188245ec4d9117a 0x33b629a8b919722 0xa146bac52d0b79)))) (q (q (q (w 0x35e60a58a9a9aef 0xb926bdc5311721 0xb5c4f64d7d8546 0x18c03389809aff) (w 0x360e0d682f29b03 0x1f726c2c4d31025 0xbba6c3c815034a 0x4b43e14d89855e)) (q (w 0x36360be88a11b17 0x1f1a6c7c3430331 0xc6418d81ed025a 0x36466c686850d92) (w 0x364e30e86310b7d 0x36565aa82850a6a 0x362a6cbc5f50c39 0x167457d4d8b8276))) (q (q (w 0x254e2cd895295f7 0x1ea257dc52915f5 0x1eea3d4c0f701d2 0x3ac3ef4d99825e) (w 0x1eb23d4c7a90f42 0x18e23efc1a501d2 0x6944204c07980e 0x16742894d9b8fd2)) (q (w 0x26f44c1849a9b3b 0x21626cfc4d307fe 0x331a6d0c393072e 0x2d844d7885909fe) (w 0x26f44c08da106d6 0x368e1ff84d30936 0xb9a6d2c6410ef5 0x7541274da781ee)))))) (q (q (q (q (q (w 0x315e0ff8c569b53 0xd5a6d5c25d06b1 0xa841744dad85fa 0xc6c02881f29b5f) (w 0xf442cc41f38632 0x72c16681909b63 0x3fc08180089b67 0x36de046865c9b6b)) (q (w 0x219e12d808b10cd 0x13646dcc5e115fd 0x1e144044dbb8c56 0x69441d478592f2) (w 0x25e612088a30fca 0x2a02659c56b1965 0x168c5834dbd85fe 0x2c1e2af85651632))) (q (q (w 0x83a58cc2b90bb9 0x32626dfc92b0ab2 0x22c0be4dc18376 0x1b9a6e2c13b1b87) (w 0xc346774dc7895e 0x93404a88a49b93 0x2d5c3ae4dcb9992 0x373e3688cea9b9b)) (q (w 0x374613682730331 0x374e25984af0dd1 0x37361668dcd0bdd 0x371a6eac3ad0acd) (w 0x4041794dc78966 0x17046654dd7837e 0x376e4d8836a9bb3 0x377618082f90cc1)))) (q (q (q (w 0x6626efc3ad0011 0x12bc3784de1835a 0x357a378c4a90966 0xf643784d5f8406) (w 0xd6436988dd12f6 0x302e0f18c0a8de3 0x25346f1c2070495 0x379e5ab8b929bcb)) (q (w 0x1ba26f4c7430a99 0x12dc3e04ddd9bba 0x1dac57589c89bd7 0x2bae33589270cd6) (w 0x302e1948c0b0939 0x1cfc18e8aa30aa1 0x4dc3294aa38d8e 0x37be294861c9bdb))) (q (q (w 0x24222bdc68f0af5 0x4b43e0468f81c6 0x2e1e5c386389be3 0x9d46f9c26f0331) (w 0x1d7e3af84f69beb 0x2476314851b1239 0x2f624f8c9f10b75 0xe9c2b14df78b06)) (q (w 0x2ae44c24df98b02 0x177c53984069bf7 0x23744788a84880f 0x37f61a08198950b) (w 0x9326ffc18306bd 0xb5c1a74e01810a 0x381619e86c09c07 0x66c1234dff9bfe))))) (q (q (q (q (w 0x38261ee878e9c0f 0x1b7a705c0f30ca5 0x105c05b800d071a 0x136431583c1008e) (w 0x5740ad817d02f6 0x19fc33387250ed6 0x12dc18d86cb0d8e 0x66205bc643025a)) (q (w 0x12121e0c3470692 0x34d40cc441787ea 0x16f269ac58b06d6 0x6c4994e0d8736) (w 0x24ce16a811f0236 0x2f12707c6510ee5 0x12ac5ca4bc58042 0x17ce20885f29c23))) (q (q (w 0x14d4709cb0b0c41 0x2bba70bc58b1c2b 0x9443b94aef8bc2 0x386e1518a1a9c33) (w 0x29aa70ec6471a81 0xe2c2934e1f84ba 0x298a710c4f709f6 0xf341b54e238b02)) (q (w 0xc6a487c5bb121e 0xb840bf4e258276 0xc040ce82e29c4f 0x38a60bb82e8833b) (w 0x4cc6f64e2b8486 0x382a716c65b1bdb 0x138c7104e0b81da 0x18aa717c72f0e7a)))) (q (q (q (w 0x7b44b74e318952 0x38d62bf8d309c67 0x173a71bc6510edd 0x172a2f9c5cb0be6) (w 0x1cb40c884df0bca 0x36de0478db69c73 0xafa71dc1e50479 0x36dc3964e3d81a6)) (q (w 0x36dc0c84e3f89c2 0x243e210890e9c83 0x1452721ce331049 0x2a12722cc6d09d6) (w 0xe02723c4a90276 0x371c5d54e4989ca 0x4ec4688e469c97 0x391e13d85ba91a3))) (q (q (w 0x393610f822b0ac5 0x15ac43886f10a9d 0xd64368873f03da 0x2c0a378c65104ba) (w 0x163e2dd85bd0b1e 0x246a438c1ed0631 0xac4514491b91ba 0xa1c14081989607)) (q (w 0xc6405f8b5a9c9f 0x29245804b5b863a 0x38c4304a498ca2 0x2d5c14e81f29ca3) (w 0x32245f141f38d4a 0x6ec5fa82ef1992 0x19ac3b58a488d4b 0x32441698c929493))))))))) (q (q (q (q (q (q (q (q (w 0x2f662c68bd89913 0x322a54eca9d0635 0x13742e74c8b9992 0x39565628aa49ca7) (w 0x187a72bc0fd0011 0x2c5c300853b072e 0x396e0ee88b09cb3 0x13e2560c2b11581)) (q (w 0x1d242be4e5d8336 0x37c66f887f08e93 0x38d272fc25d0ee5 0x11e43104e6184a2) (w 0x1d042a84e638a5e 0x399e26e8e659402 0x2eaa734c73d1c41 0x6b46654e6b9b6e))) (q (q (w 0x39be0cd8cca9cdb 0xbb2738c0db0699 0x24ce16781951266 0xf14024821d00d5) (w 0xc7431680e501ce 0x19a446e89d702ba 0x1ca4390868d0d02 0xa0c5e04049825a)) (q (w 0x178c3e7406b86be 0x117c40e421d8f96 0xaae50982aa878b 0x1dba340c155124d) (w 0x1f743ff892785fe 0x1352509c9a9103a 0x96c4a84e73885a 0x39d612d877292a3)))) (q (q (q (w 0x23946a74e778fa6 0x243464581ad0372 0x1ffc7398e770292 0xccc0cc4e779352) (w 0x26a470c8e769cf3 0x5146a74e778ffe 0x63473b8a129cf7 0x2d646818da69cef)) (q (w 0x39de73b878c9a07 0x66273ec3dd10a1 0xf1426c4e7f866e 0x3a0e50587b89d03) (w 0x340a742c45f05fe 0x1a0454b8e831c32 0x340e4d48e8508be 0x3a0e194822106a1))) (q (q (w 0x60440e8d03103d 0x117c5054d039cee 0x3a16407880d0f7a 0x974390891b0fcd) (w 0x12dc20984d904a2 0x4fa209c45f0f72 0x1b3c33bc6590cee 0x5ec0d1808d017e)) (q (w 0xb2c6d382e502fe 0xbfc07b8a970d02 0xc5440f845f0826 0x3a1468187d3103a) (w 0x68e73b81811352 0xca434180e31541 0xd6469c86d105e2 0x92c0d6825104da))))) (q (q (q (q (w 0x241018093049e 0xb2e48689a91126 0x104e02c805f0159 0x1efa48dc65d1755) (w 0x117c4d48a979416 0x2e8c47e4d03903e 0x1b443b5825704a6 0x4443358a6b0ede)) (q (w 0xb2c3e982db1352 0x340c42b87cd096e 0x26a40d18e850302 0x35a0d1ce770302) (w 0x56c2f685eb008e 0x1b4c33e891f02ba 0x371c0c8404793aa 0x1a1446e8dba81af))) (q (q (w 0x1d6a0adc6830e3e 0x2843c6415d8cce 0x1b441ac87dd16b2 0x1f4a050c15d0cd6) (w 0x66c11c82cb849a 0xaaa33ec251010a 0x60405042ab817e 0x116451c40a19352)) (q (w 0x247e132835a91fb 0x28e617981d91a99 0x36ee30f861d022e 0x1f4c3ea8c311171) (w 0x14d417980e30492 0xc8469c81d903ba 0x36ec5c78621066e 0x1f560c082b9055a)))) (q (q (q (w 0xcdc08b88df0c41 0x1f5417882ef0666 0x28605081a31352 0x30ba3eac08b1171) (w 0x16242b148df89ca 0x36ee17b8baa8b13 0x196a73bc8e50fa5 0x2f741944e8585ee)) (q (w 0x12dc3df4bdd840a 0x2844d48a491d0f 0x12dc52440a18346 0x3a2650a88188347) (w 0x1882745cb0b0c3d 0x3292746c36b0a72 0x207a747c22f044e 0xab41a840a18142))) (q (q (w 0x66c02882429d23 0x3a56140858e9d27 0x242274bc1ff0b11 0x2843ff4e998116) (w 0x1f5612d87d48143 0x2aaa74dc1010011 0x3dc3ee4e9d91e2 0x3a8661889091d3f)) (q (w 0x190c40f4ea38fa6 0x1efc25b881e9d4b 0x3a0643d8e811d4f 0x2f346688a5b0c41) (w 0x226c3ee8b59010a 0x61c0c18ea31d4e 0x3a8e1428caa94b7 0x10252dcea514b5)))))) (q (q (q (q (q (w 0x32e47404ea98736 0x296e0c18a5b1d57 0x188419685351a71 0x3abe16b81989d5b) (w 0x188430f8eb183b2 0xbc4177832d022e 0x257422c8eac9d67 0x45c6784ead89b2)) (q (w 0x18ac2f0861f0c3a 0x1f4a75ac32d1a72 0x237475a4eb78d82 0x190c0c38ead0e42) (w 0x3acc40f81831d0e 0x26ea52dc0a114b6 0x296c75549bb825e 0x145a050c0a10306))) (q (q (w 0xf5c36f4a5b8a62 0x3ab617f881c9d0f 0x204a759c4271ab9 0x3ae626c8eb58952) (w 0x1874210839708f5 0x12a454a4ebb8c3e 0x3afe14385bc9d7b 0x7dc760c26d0495)) (q (w 0x3b1604a80089d87 0x1e82763c0930495 0x1e9250fc93f143e 0x2a6249fc93f12fe) (w 0x6b4126497f83fe 0x33247624ec984e6 0x3b2e2fa874a9d8b 0x3b3638b84310909)))) (q (q (q (w 0x662140c2811a49 0x2382767c339066a 0xedc0468ed19c16 0x12142438bd1081a) (w 0x2724478838d0d1a 0x12ac4f78a010c72 0x23c6724ed3825e 0x2f441f8840d076e)) (q (w 0xe343468485090e 0x280431c89c911e2 0x662672c12f0956 0x33943e34ed5850e) (w 0x117c4f94ed7908e 0x36f433e89089db3 0x3b344f74edb8c76 0x26ea766c9c91132))) (q (q (w 0x120421c49bb8956 0x22644e489ef0e1e 0x118c2338e868903 0x1c940be84d90272) (w 0x1b6407980ed0d06 0x22c4a888670da2 0x3a1e19d818c92a3 0x1b5c4888997187d)) (q (w 0x3a2a76ec25d06b2 0x18c476e88190b16 0x18ec05085690fa6 0x14d414385b89d17) (w 0x3b7e0cc8edd8c76 0xcd419c8e5f1032 0x2843e98e871d16 0x257272fc7ff0c76))))) (q (q (q (q (w 0x19443ff4e8b8b76 0x3b8e29a85b69dc3 0x3b3c70bce171db9 0x194432688091dbb) (w 0x18ec0508e5f1d0e 0x1a0476d82e69cbf 0x207407b82ff1d0f 0x3b6e47987ff0fba)) (q (w 0x5740be4ee59cbe 0x3b9e1d6856282bb 0x29a40044ee98c76 0x104a775c14d0646) (w 0x4540cc800903aa 0x2bd46aa82f10652 0x1d7a08ac90d0572 0x94c18383bd0962))) (q (q (w 0x1dcc3b789c90e62 0x206c40b84dd0ef2 0x13a440a8dd50827 0x18ec1798d6d0336) (w 0x205433e84129ddb 0x13ac6b787731212 0x2eec21c44138c76 0x2b5c40c83e104ba)) (q (w 0x104c77486350afe 0x28440048eed01c6 0x20743df819908be 0xcd419c890d085a) (w 0x18ec05083211777 0x117c10484129adf 0x20743df81990012 0xca40718413885a)))) (q (q (q (w 0x4546b782f114d2 0x1f4c19c83351dd6 0x243431d80a10676 0xcec0c688f30ffe) (w 0x39cc31d80a11cbe 0x3b4c3df41159dca 0x397e6c28d6f8fba 0x3af440f4e738302)) (q (w 0x134c4084ed39b0a 0x1e7425487909dcb 0x3bb621588fe9dd7 0x11d430f85e11da5) (w 0x45477289a909aa 0x3bbe32987449da7 0x1a3448b8e270481 0x18e412d86db0d5a))) (q (q (w 0x12a417f8950922f 0x1f743ff881d0f1a 0x2eaa4a8cd85103e 0x25444084e278dce) (w 0x3b402349519352 0x1a0c0be817b011e 0xbfc09789d50da2 0x1f743ff881d0f7e)) (q (w 0x134c6378d85103e 0x3b4c4a881811022 0x11e3e981150222 0x1f743ff89170f19) (w 0x245e77087d31862 0x2132140c63b0501 0x25463e4883319ca 0x662769ce731021))))))) (q (q (q (q (q (q (w 0x11d470b8b850502 0x194432688011012 0x18ec2dd42819da6 0x12d425886e89da7) (w 0x20444798e72896b 0x1f4c02389170502 0x28e40c64047822a 0x20446978105116a)) (q (w 0x2042140c047022a 0x102c2294115822a 0xb40e28b210a0e 0xbcc0ec8eed0242) (w 0x41445a82b90c3e 0x4542698d2f08ea 0x11c48682810302 0x245e5ea82f28503))) (q (q (w 0x1e3251cc3071c4d 0x66c1214b219cea 0x2c8659087d297ab 0x389e3ff828111e6) (w 0xbc2739c68d17a1 0x3bce40d8ef18572 0x1f4c6c287bf19ca 0xa044798181020a)) (q (w 0x11e7138047022a 0x3b3208ac0f70fa9 0x30e44f742818276 0x3b363ee80f71c4f) (w 0x242431c80e3122d 0xa5c44e89d6922f 0x275a77bc15b1deb 0x1b4434186c7153a)))) (q (q (q (w 0xa5c50d4ef986b2 0x1efc61c8ef89df7 0x3bf661c8b869df3 0x30ec0ae4eff846e) (w 0x66c49887c682bb 0x5f41798e35025a 0x242433386ad01c6 0x1f4c0ae88990c72)) (q (w 0x3be4128825d1dfe 0x3be6045891682bb 0x332a145c1dd0515 0xe1c1fb4f01836a) (w 0x3c160f68b869e07 0x5f2783ce35102d 0x18e43468f099872 0x3c1e78388189e17))) (q (q (w 0x3c363e48e350f8d 0x6043b98eff1e15 0x11c3e987ef1642 0x2c860ea85b8808f) (w 0x29a408b8b4d0c41 0x11a77fc2f105de 0xc72023c7ff0ca2 0x1b643658359046e)) (q (w 0x3c4677d8d2e9e1f 0x1f82789c4d70909 0x245a78ac82101ee 0x22c78bc25b0ca2) (w 0x194408a87dc9e33 0x3c5c3e941158f1a 0x2044618878d022a 0x1adc6d341158fa6))))) (q (q (q (q (w 0x2fc11b8e2a8d6f 0x383c35686bd0cee 0xc54328863913de 0x369a78bc08d011e) (w 0x18e435e8e0f1b76 0x19f43b94dbb8ca2 0x27bc0948db71b76 0x4a607b86510c76)) (q (w 0x1ade32886b706b5 0x121a6ddc6511d0d 0x129c50088f1076e 0x1b6c33e83589d0f) (w 0x194431d86391e2e 0x24240ac847f01ee 0x19f640880f70ca2 0x1efc32881a3103d))) (q (q (w 0x19f409487be8347 0x135440887d30fba 0x204407b86511212 0x33943e041298fba) (w 0x28a233ec8291042 0x140a84f179a72 0x109447f4f1b8006 0x40453481230236)) (q (w 0x87c0544425805a 0x66278ecd4f00f2 0x3c7e1998d4f03fa 0x28446868f1d0331) (w 0x2ca78ec333005a 0x1b478f80351c32 0x19444868f1d0012 0x8840cc4f1d8292)))) (q (q (q (w 0x3c860a580089e3f 0xa340544f23829a 0x355c5148def0232 0x16402f81950c3e) (w 0x65c15682d70652 0x194404289168233 0x2c2c5a580c4851b 0xd414680ab00e2)) (q (w 0xce440c819904ba 0x3c8c08c81a31dba 0x3c74212890d0012 0x1f4c08a812909aa) (w 0x75448c4071808e 0x46615c8af50652 0x2eec190889d0825 0xcd40cc80350232))) (q (q (w 0x1c440e8d030672 0x3c8c328890d0012 0x4a44088f1d084a 0x135402387d3022a) (w 0x4565ac87dc80e3 0x55a08cc2d30331 0x187a094c003000a 0x338c58580370c06)) (q (w 0xa3609d87d8806f 0x23c0468133183d 0x27bc3b7825304ae 0x207c07b8a6b1212) (w 0x19443e987ef0fba 0x662209c0711022 0x187c2ff836b0a72 0x97470744258c42)))))) (q (q (q (q (q (w 0x385c48bc819113b 0x3a841a383490332 0x204432887d30826 0x48c1e98b0a8827) (w 0x2ac059801f0456 0x2c3c1b54919805a 0x307e73881749777 0x1ec671cb0b0249)) (q (w 0x3640cc8175006a 0x16ec14585b69a07 0xdc1a6428b8c76 0x39c678c878c806f) (w 0x24640044edd8fa6 0x51c0a1848d092e 0x387c40c448d80f2 0x3740ba44978fa6))) (q (q (w 0x163c24b4919897a 0x1e42468919044e 0x2844004448d8c76 0x66406d811a892f) (w 0x240808a11005a 0x1ec60f81470286 0x3b7424680370982 0x1c402384d5103e)) (q (w 0x2e1421240378826 0x76466544259616 0x664246c6210d32 0xb0c0ec8d969233) (w 0x5d408982f105e6 0x664508800900ea 0x230c68184c71232 0x39c41a381991422)))) (q (q (q (w 0x13542618349084a 0x1c43e98047006e 0x75c17940378826 0x20443288ecc808f) (w 0x1fba03ac03700e2 0xdc03a81a302ba 0xde03886510fa6 0x3dc40e82ff1b75)) (q (w 0x212203ac8110fba 0x3a4c32e41138fae 0x38c07a80ef05e6 0x1ab4346817d02fe) (w 0xe1c2f183f682bb 0x15a437b8dc70c52 0x12bc18385bb1756 0x2bac3b7870f0ed6))) (q (q (w 0x194431d875b0cd6 0x36da0d1c25108be 0x38cc0ae8b87017e 0xc1c7838bab03da) (w 0x94432886390ede 0x20640d1881f04ba 0x2074707825d08fe 0xdc03a84d50fde)) (q (w 0xde3e980711022 0x1c632884a91491 0x2e1470b8d250331 0x20643c68071103e) (w 0x383c128825d04b6 0x11d46c287d30c76 0x38da038c81d006e 0xcec40f407585fe))))) (q (q (q (q (w 0x12143df84a902bb 0x206c4f780bd19ca 0x2eac15c8ba70cba 0x1dbc38b83071a5e) (w 0x2346c286510eb6 0x24146a741a3811e 0x5f4121812703c6 0x206c67287bf0346)) (q (w 0x34bc17982b90336 0x1d6c31c86670d5a 0x383c128825d1032 0x361403a87dd020a) (w 0x31b20d1c6510c76 0x68c3e943f786fe 0x1f720d1c03700e2 0x3c42209c651124e))) (q (q (w 0x36143f7813b0ca2 0xdc0d180710826 0x192c12e8dbc806f 0x68e12d8ef880e3) (w 0x7b47198b830485 0x187a212c6390d5a 0x199c45044c79aba 0x24165848b0c8faf)) (q (w 0x206248cc63b177d 0x1efa493c8170ad6 0x18ec5b84a499cf2 0x2e0e75687dc96e3) (w 0x1c725d3c4ab0f7d 0x12a4418471d83ae 0x8b40ba4bbf9096 0x89c6924c1f869a)))) (q (q (q (w 0x15841108d189a07 0x38f42ed4dbb8c76 0x17e46f74e178bb2 0x14a431d89049ce3) (w 0x39e62c58a62920b 0x1ef2023c0470245 0x152412148bb9176 0x3a4e5a58e8c8a93)) (q (w 0xba2348c6910625 0x17e430e4ead852e 0x3b761f0849e9d9b 0x2c3277cca17185d) (w 0x1b7a482c90508ea 0x7b45154f1187ca 0x28ae14b82b90fda 0x10ea78cc5d30c39))) (q (q (w 0x290a68ec4391a3a 0x12ac3de4a4383da 0x4e41d084889e3b 0xde01b87fe9e4b) (w 0x2572793c28312b9 0x87c0cc4f29830e 0x3c9a795c1dd043f 0x60c72f4f2d850a)) (q (w 0x3cb45aa4f2f86be 0xdc4fd8f2f1e5b 0x69467f49fb8fa6 0x3cb6796835e9e5f) (w 0x20442698d8d0fe5 0x60c0c38c311d42 0xcc431c868d1e5a 0x27ee4fd87d3006e)))))))) (q (q (q (q (q (q (q (w 0x3654750c64d1031 0x3cc601b8649103a 0x3dc40849fb93f6 0x3cd626e88169e67) (w 0x22d428d8f3789ee 0x1de4398847f09aa 0x3ccc1744f39834a 0x1fdc41882a309a6)) (q (w 0x172c15187ee9e67 0x13dc28d861d0bc2 0x69479c8f3309ba 0x1de43aa87310cc6) (w 0x38ca79cc81b0fba 0x20ec41f8f3b8546 0x3cca79ec7f50fc6 0x212442585e31d7a))) (q (q (w 0x2872799c7790cc6 0x7b415182431c52 0x18e435687790cc6 0x1f740d28f330fde) (w 0x38a679e8f391036 0x188430e84771649 0x1cc40d28f3688ef 0x206c40a87dd0ef2)) (q (w 0x11de3e984770a36 0x11fc592ce5f09a9 0x3a044084e5f865e 0x11dc1978e5f1b0a) (w 0x1f4c01b89fb1c52 0x38a6196819888ef 0x11de4fd8ea508ed 0x1f72544c4ab1511)))) (q (q (q (w 0x1f4c40b87ef1e76 0x3386670835e9cbf 0xda035c18300d5 0x1f4a740ce5f0662) (w 0xdc72f832f164a 0x35ec0cc4b2588fe 0x117c195832d103a 0x1efc40884b71392)) (q (w 0xdc1978d85103e 0x11dc72f8e81164a 0x36544244b259036 0x2c926bdc84b108a) (w 0x24144284e5f9e62 0x397c321864d1972 0x11de592847709d6 0xd7c1a1833f14d9))) (q (q (w 0x1fdc6e28794920b 0x37166e2878c964b 0x204272fcd851021 0x204c2698e81822a) (w 0x3cc661886390d1a 0x2572799c6491039 0x36343f74f3784fa 0x3cc4346847f1e73)) (q (w 0x61c79dcc310c72 0xb5c2ed4f3d8306 0x47a7a0c2cf1e7f 0x1f4a7a1c44b087e) (w 0xa240cc833d1e76 0xdc1af8227050a 0x2a5e54b881e9e77 0x1f4c01b8f3d1e75))))) (q (q (q (q (w 0x66279dc9fb1d4a 0xcf41138f279e4e 0xdc79d8f3d86be 0x29605283d29e8b) (w 0x29408d80e30ef9 0x2c2c26a84930916 0x1774408845907c2 0xb54147868b0c3e)) (q (w 0xd3c0ca85f9059e 0x89c2c984771e8a 0x27ec79d803706be 0x19343218850814b) (w 0x10ac21181249e8b 0x2cac08d442b8c12 0xdf40044f47824a 0x124c1e9806906d6))) (q (q (w 0x5cc0b88cdd0bba 0x3d1c06e80d902c6 0x18ec70b84e70a2e 0x75404c842b067a) (w 0x37f414181db03ba 0x13541a0820d0b26 0x37601b835f067a 0x205c3f781ed1df9)) (q (w 0x11dc06e8f450fa6 0x27ec79d8f45014a 0x1fe40f68844814b 0x3cf46b7881281bb) (w 0x1f4c01b80a509a6 0x3ca44fd8f3b1e8a 0xd7a052c0371e76 0xdc196832b14da)))) (q (q (q (w 0x18ec6558e2882e3 0x207c381862c841b 0x31bc31d866b0ed6 0x14b429b881109a6) (w 0x32e431d85bd0332 0x2840c1820d16e2 0x5c41958a710c76 0x5c605289fb006e)) (q (w 0x5c41af832b1e4d 0xd7c79b8037014a 0x5c47948171006e 0x10943f740a5806e) (w 0x2b6469741718fa6 0x3ccc0b8420d820a 0x61c6188d95102e 0x29401b87d31e5a))) (q (q (w 0x5fc464831886fb 0x61c1be895c884b 0x2b221bec0371e5a 0x5c440b442b830e) (w 0xdc052842b1862 0x271c18c41718fa6 0x3bfc0f6812d052e 0x32e46bd87fd0f9e)) (q (w 0x30c40b886490c86 0xdf43e9835f0306 0xdc052842b0b52 0x11de618890282e3) (w 0x23d4499819b01c6 0x66412887d306ba 0x5c4142827f0856 0xc720b8c037014a)))))) (q (q (q (q (q (w 0x8f435486c91872 0x66c40b87ef03da 0x944035834f11ea 0x1f4c0c3835f044e) (w 0x25741be8037014a 0x414408417182e2 0x6640ec82f306bb 0xcb405085bd0656)) (q (w 0x2f2a1bec63b06be 0xdf42c9c27f050a 0x5c401b80a50662 0x61c4fc8bcc814b) (w 0xdc0b880a512ba 0x5c61428bc0814b 0x18e47988e730f7d 0x1f4c21581711862))) (q (q (w 0x2414752803706be 0xcfc6704171806e 0x5c44ae803706fb 0x27e46188b588d53) (w 0x275c3df833d0332 0x1c0e07b88990cce 0x18e4500866911a1 0x361409d8e1b1036)) (q (w 0x1f7440f87031022 0xd7c1138f450fde 0x1aa401b87d302e2 0x1aa65e887be82e3) (w 0x5c40c38f3b12b9 0x18ec7514171806e 0x19ac4c6881e8e07 0x32e46378ed30ad2)))) (q (q (q (w 0xcac0cc87031dca 0xcb41af80a1065e 0x27c2481ce350c76 0x164c48149058c76) (w 0x164e01b80a502e2 0x5c60b88bcd006d 0x5c4481cce912b9 0x6620b8c0370b26)) (q (w 0x164e1678905044e 0xd7c77f8cb91211 0x38c5aa87d31862 0x5c4215859305e2) (w 0x11da482c037014a 0x66c48282510856 0x164c17882ef01c6 0xdc05281710fa6))) (q (q (w 0x38c7a28e2688ef 0x66419e82cf05e2 0x11dc01b817116a6 0x29a472b4593844e) (w 0x11dc4ae490585e2 0xdc2c9835f030e 0x257223bc037179a 0x60c1af8593850a)) (q (w 0x38d44ae493399d2 0x294499834f19d2 0x11dc0ca8193006e 0xdc23b8ce90b26) (w 0x26361b3820c8b27 0xcc419085bd1a41 0xae40ea81d909d2 0x41469782f31586))))) (q (q (q (q (w 0x20a24e3c1930c76 0x53441589f71ae2 0x20b40048703096e 0xa141af80a10f82) (w 0xcbc4868a110c76 0x28619889c709aa 0x8247748db100d1 0xcc40508009029a)) (q (w 0x271c26a8ddf0326 0x2642c98a11121a 0x2940b8847719d2 0x2c944184037806e) (w 0x29677b80b68143 0x5c642887c90ff2 0x1fcc3e180a51071 0x18ec5968a34814b))) (q (q (w 0x1184075848088ef 0x1e9c0758e268903 0xcc44088233006e 0x1c0e235881c8b27) (w 0x27cc6c249c78f4e 0xdc4e385930f7e 0x30e450d49f18466 0x111417882970fde)) (q (w 0xcc419f8b55091a 0x25722c9c59313e2 0x4ec3fd49f1830a 0x11ac3fd49f3906e) (w 0x29b64e384d893f7 0x164e3ff83450b25 0x268e3f889a30635 0x29c626c84a9103d)))) (q (q (q (w 0x2b263db846b10ad 0x1e8a56ccc6f1391 0xdc4e349fb93f6 0x134c6304b258466) (w 0x37ac4164b2d997a 0x26fa5b8cc6f09a6 0x1f324dfc7a71872 0x3a9c26c4cdd896e)) (q (w 0x35ee43d8a709adf 0x29b26f5c08b02fd 0x35ec564887b0952 0x1f226bdc233006e) (w 0x35ba72bc851096e 0x31bc0524e739986 0x29b42548ac8814b 0x1edc230882c9dcb))) (q (q (w 0x337666e88569dd3 0xeca772cee514e1 0x3242cc849f1a32 0x3aec1b48419000e) (w 0x111423d84d5021a 0x18742808def0a5e 0xbc45148a690c3e 0x65c16782d711ea)) (q (w 0x134c73943b38c76 0x2960528233006e 0x1ca434689bf1cbd 0xd041198037014a) (w 0x23c05d865e814b 0x2dc4eb86e9011a 0x1efc0ad84651142 0xf5440f87a70fde))))))) (q (q (q (q (q (q (w 0x13641c685bb02e2 0x316c11980370c76 0xe7c489881682e3 0x4ec18e848703da) (w 0x1c7c33487130fde 0x29462d81710e52 0x6641a08227045e 0x8cc01b863b0766)) (q (w 0xdc5968d6e814b 0x2c9426c41718466 0x5c643d817118b6 0xd040b843b3867a) (w 0x2f3405283b30332 0x5c60c2835e814b 0x3a8c4ae43b38506 0x140605283b30c76))) (q (q (w 0x187c30e844519e1 0x155449c85d88a5f 0x10e41f0849f0a7a 0x1a1434388dd0e1a) (w 0x397c40f80e302fe 0x6141798ccb1862 0x764296853702be 0x16ec2de835f0ad2)) (q (w 0x2940ca863b050a 0x2cb426c84a3065e 0x257411980370a02 0x204c43d80a50766) (w 0x2e42280c5011af6 0x6540ea81dd15ea 0xdc43d8e728a7b 0x166626985010466)))) (q (q (q (w 0x56c40f46879026 0x4bc3df493998b6 0x38c49c817b164b 0x116431081d905e6) (w 0x1a1c2808c5b09b2 0x18ac40f4939814a 0x24e43908d6f91ba 0x316c26a852f0bc2)) (q (w 0x294280868708fe 0x14be43d8a6c814b 0x8cc01b859918de 0x207a052c0a50a02) (w 0x16662d98501924e 0x18b2343c8f51995 0x18aa390c81f124e 0x21ee416882b1a46))) (q (q (w 0x2962c980a50ffd 0x164e25489b910c1 0x24e663b8a370331 0x26e64e484a31521) (w 0x3baa62dc1851339 0x164c4094d7b87ba 0x31445a945938fde 0x14e423d4b538bea)) (q (w 0x39ce6cb8699175e 0x2dcc4e085590ecd 0x4340038a310192 0xae46aa863d05e2) (w 0x17d475d8b528ecf 0x3bde1a28e2696a7 0x2944dcc4611371 0x3bf6240881306a6))))) (q (q (q (q (w 0xef443484150be1 0x1de428e888707b2 0x15fc68c45f19392 0x7c4ca4d198b36) (w 0x2dc1a087c09dff 0x3c9e0cc882d0fe2 0x28941b586191669 0x274259accd316d2)) (q (w 0x2cd4304899306d2 0x6644ce83410312 0xac47938d4507fe 0x29d42738a29052e) (w 0x334c5364b6994aa 0x1a0c056871f0086 0x1745f480e302f6 0x53c67d827d00de))) (q (q (w 0x49c25181610312 0x294a037c4a10932 0x1bc1d680090212 0x20441ff8199133a) (w 0x28cc51482b10576 0x115c0148be880df 0x21d4536414f85e6 0x126409384a302f6)) (q (w 0xbbc28585de82c3 0x3c6627e8f1890eb 0x3cb6310850310b1 0x143e179850f08ad) (w 0xbac798c4470a29 0x3c646a28f2d0c32 0x1282796c3ff10ea 0x1084268416182c2)))) (q (q (q (w 0x376a79bc95d030a 0x3cdc42c83790a12 0x5841d4806513a2 0xac40cc8be3133a) (w 0x143c0718f2d10ea 0x169c40883ff1526 0xd4c05282330c7a 0x376e61c817a8a13)) (q (w 0x142279bcbaf14a1 0x44477e8b6900de 0x1be1198353014a 0x5bc24d83ff1021) (w 0xa141af834f02be 0x2042284c193032a 0x23f442c4b699dfa 0x334c0bd83830d06))) (q (q (w 0x12640b081270946 0x4240838ddf1302 0xffc519814f01c6 0x30c41d98c3891fb) (w 0x1ca4346817f02f6 0x19424d84a314da 0x38c796816117c6 0x169c549850f10ea)) (q (w 0x23f41ff82330c7a 0x14245b48353014a 0x4441a980a500de 0x11c429d406f9dfa) (w 0x204a284c61f0c3a 0x1a345b4c7ef10c2 0x31bc26c8f3b8e52 0x188422c895d030a)))))) (q (q (q (q (q (w 0x334c0a7853b01c6 0x6644ce85091982 0x166c1198a290562 0x14261a980a51466) (w 0x9f613e822d0159 0x9f479ec3410311 0xbcc00d8199133a 0x29b27a3c1091a1a)) (q (w 0xd0479dcc6f1e76 0x71417980e30332 0x8cc51482b11e8e 0x29431e85091466) (w 0x3bf4408811106a6 0x27c479d450980de 0xac40cc80e3133a 0x71400183b49e77))) (q (q (w 0x32c426682f307a6 0xd04116822f0882 0x24e45148cc10c3e 0x32c6201863d14ea) (w 0xbbc53d85050c41 0x14141794f4985e2 0x330430f861d0882 0x18f465885a71e92)) (q (w 0xd0459a81889963 0x31dc49c85d9133a 0x24e631e811114ea 0x140e3108503089d) (w 0x176428186191e61 0x143c43a82eb1e32 0x18f465889390b4e 0x1eec74e87f28a07)))) (q (q (q (w 0x3ce46c886850ffa 0x204c1cf87149273 0x24e404287ef00d2 0x8b41108c6f02a6) (w 0xbcc07181990682 0xac47a381c50012 0xf841198a29052e 0x318475c47158806)) (q (w 0x27a249ccee51072 0x271c3f788130276 0x33e259ac11118de 0x32c6177850b1e7e) (w 0x2cd465882b11bf9 0x3bf4408850307c2 0x18f403785090466 0x44438a8353014a))) (q (q (w 0x1bc77e88110a12 0x143c79d88748e2b 0x204428485030222 0x1c54119806f1dfa) (w 0xd4c052863d0b3a 0xd9c5d78a24966b 0x1c5459a84e714a2 0x204411985090a06)) (q (w 0xd4c0528efd00de 0x30c443b89388a07 0x207c4e385928a13 0xecc4ae45938222) (w 0x29453a87159286 0xecc284487786a6 0x31dc2ef45099286 0xbbc43f844112ba))))) (q (q (q (q (w 0xd4c052863d0326 0x330453d861e966b 0xa1429a81e09963 0x32c4669803f12ba) (w 0x2940848b3505d6 0x330430e403f86a6 0xbc4179814f03b2 0x2944a183b3007e)) (q (w 0x250a01fc87706a6 0x14220b8c28302e2 0x16fa284c03f01c6 0x257452a83af0792) (w 0x1ab412181e300d2 0x30c404c89390e52 0xd7c0b8816d02be 0x75400482331286))) (q (q (w 0xaec0cd81d90366 0x29428482f105e6 0x2044281803f06a6 0xfe0378efd0222) (w 0x1be3fe813b1071 0x140e4fd89d718bd 0x2b1a284c3c90b75 0x1b4057487798b6)) (q (w 0x1a34550899a966b 0x13644e087290ab2 0x18f407184590882 0x27dc3468aa098bf) (w 0x188453680090e52 0x41c1978c6f18be 0x2d143b388fd03b2 0x38c6aa8af51466)))) (q (q (q (w 0x29ea550c2b905e2 0x18844e0876707fe 0x76469982f109ce 0xcac5e682ef036a) (w 0x8cc01f82b91542 0xfe0888353014a 0x1d9e25b812d1229 0x29d2550c2cf0585)) (q (w 0x389a62fc353014a 0x317c071895d10ee 0xb0a658c2331452 0x32c406582eb11ea) (w 0x347c5c84cb1807e 0x2a860028aa09a67 0x18f25a6c233169a 0x34cc5a68c890a0a))) (q (q (w 0xd4c05282f105e6 0x1fbc6e28812969b 0x44449c87290d1a 0xd4c0528a549a67) (w 0x10040678c669b23 0x34141618f27000e 0x2d341a980a51a66 0x32c417882971dfa)) (q (w 0x16e25a6c03f1b22 0x71422b850f0a0e 0xd3c00280d3045e 0x2b2c16782c31e4e) (w 0xbcc14b8b4d0512 0xd4c052823305e2 0xa2677e803f1962 0x1fec42b80b70f99)))))))))) (q (q (q (q (q (q (w 0x278413e81988a1f 0x1c069809d08ae 0x28ca13ec2f10586 0x221a2dcc353014a) (w 0x32f441388231a46 0x341413e482b9056 0xd4c05282f3037e 0xfc65882331022)) (q (w 0xa244ae81111dfa 0x8743b187c48513 0x1ff40f6884a843b 0xbcc55081c493c3) (w 0x32c4144823305e2 0x1440be4289807e 0x18e433386ad0486 0x2ffa550c08d1132))) (q (q (w 0x2b2e51882f30052 0x12725a6c1951e01 0x16fc2cd85970792 0x20421e4c5930b7a) (w 0x38c5ff8a31029e 0xd4c05282330792 0x57c5a681931dfa 0x250c142835f02de)) (q (w 0x332c0ec8b910366 0x1c5401f8289032a 0xcb478b42898512 0x164e1968d388793) (w 0x21e22cbc2330791 0x14145c8471598e2 0x164c177863d0656 0x32c65e682888b27)))) (q (q (q (w 0x14ec1b383971621 0x2c4651482ad1722 0x21f43cb8c750ec5 0x65467647978f36) (w 0x31d61978a9690fb 0x1f2c25b8d0f09b1 0xa22687c855108e 0x28d440e428998ea)) (q (w 0x331c6614d3388b2 0x187c303841d08b2 0x11641a980a50c42 0x32c46998703032a) (w 0x44401f828908d6 0xa260718e26807f 0x205a20ece430fe1 0x19a43f788131486))) (q (q (w 0x10740a783ff0c72 0xbc414b8353014a 0x181e1ff814e883b 0x29541a282890839) (w 0xd4c052863d0b3a 0xcfc16142898662 0x1c0e0718ef6883b 0xd1424d814f1345)) (q (w 0xcfc1618a31019e 0x19a438182f1052e 0x317c4e486390946 0xfc1448353014a) (w 0xa2601f83311dfa 0x4441448d95138d 0x3cb453d4289807e 0x13f45a982f30bb2))))) (q (q (q (q (w 0x365c34c85310a0a 0x1945f144fd8bea 0xffc43a81610936 0x1efa0b0c10901c6) (w 0x584282c8131376 0x1a0c38f84d90946 0x38c40883451bb6 0xd4c052863d09fa)) (q (w 0xac40da8d8e82c3 0x5860b082f105e6 0x13f63f7813b1025 0x58243acba71025) (w 0x58601f8efd0222 0x141431e88fd0b4d 0x2941198811068a 0x176247ec0e306a6))) (q (q (w 0x268e2fa869914f6 0xa2477e811111f9 0x204247ec161007e 0x181e1a980a50c0e) (w 0x20ca521c89b16d1 0x225e61d889713d2 0x204c3df83a51511 0x39c44b83d50fde)) (q (w 0x1141a28a4301ca 0xd0c0cc81b30012 0x181c408814f07c2 0x3bf411985a70a82) (w 0xd4c052863d0512 0xac41798161007e 0x39e47e82f10576 0x39c22c8699138d)))) (q (q (q (w 0xfa073c03f0222 0xd1428241618e06 0x9f479e828e8c0f 0x6fc5a6833f0332) (w 0x39c088823305e6 0x29401f881102c2 0x58677e828906a6 0x127402e80570159)) (q (w 0x75c0ea80091bbe 0x128c20e82ef1452 0x376c341871f09b2 0x41c4ae8607068a) (w 0x29411980e30212 0x28c420e427d86a6 0x29413e82f1029e 0x2941198b4906a6))) (q (q (w 0xb0a13ec81106a6 0x7640e28a29000a 0x188430f86011996 0x8cc13e8459138e) (w 0xa2401f8efd0222 0x1fca073c16101ce 0xcc4073416198c6 0x21f41e4403f807e)) (q (w 0x9c22389aa81cf 0xa2601f87a684fb 0x1092147cbc1152d 0x5c40f687810116) (w 0x38c51987a30f5e 0x6d4177829705e6 0x1074499834e883b 0xfc14781950326)))))) (q (q (w 0x1f32147c353014a 0x107642788490ece 0x10963dd812f0fe5 0x14a46f782d71721) (w 0x1e0443b879e888f 0x1ec43d783dd0ece 0x270a303c7a30f6e 0x41466d470381fa)) (q (w 0xd7c1138e028f77 0xb440904877830e 0x23fa44bc2c30082 0x34bc228811f083e) (w 0x41f820a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(27,14966702233),(28,954875282531164297),(31,869295341986766873),(35,7969817691493806317718),(36,874024357973806524243017670672),(42,1062970472096981131),(53,106113409425553),(55,1135026965348057115),(56,544997681681326127),(58,8120705079),(64,544755278406032920444406988938),(76,11678122127),(77,8929066404873044705419),(80,86446830160559465074343983),(82,1004403330808021039),(91,68723436568605),(98,65289816489413132611166344),(107,4612104892778641981480),(110,8855491099955487432747),(115,5111783787408689519474229879693486),(137,9150639005139001606187),(138,157242377297934),(140,134702188298408),(148,119859250946183),(149,224852074258438),(167,8486502191235264340118),(169,119859250954395),(170,3383607),(173,1292669990843949148),(174,12550643836),(176,981886983817895994),(184,1135013221453078673),(185,14832279698),(200,222104838832168),(206,11437526291494759424041),(208,13208413748962376736809),(209,824229104915439633),(230,891425031574052344718489616454),(249,67963150245879735727764341935806201900),(262,65289927314005407328051336),(268,703177750891791868246561628186),(270,7626810005901326202649757012918300),(271,98967926169768),(273,71937580309209434941431950),(290,999899734537019567),(318,14564253847),(320,576511335945920571),(324,869295343598043183),(325,72846488499392480382648464),(326,837769592356388891),(327,623991602387195385980480323631),(328,1080969475564880016),(329,8634112159971199967296),(340,34456378341592113233592338),(341,34456525915544701768908806),(357,1071953479478657070),(426,1441220604597829680),(430,100615582834774),(433,220457719136328),(443,103375185313602399407587400),(446,139101174235281),(448,8781690634858845749382),(460,134704738697353),(466,3911052058430999183366),(473,106114214764689),(476,1630361895557636173),(480,16979919005),(482,16643727447),(484,8486371571451095793832),(497,27506272503542194532073478),(502,9298280541963685781725),(506,34457559077345613054541842),(507,8671014676765061988487),(515,8966135553199758000274),(521,12214804545),(523,57491423240200901257642513571950837778),(526,614090803668504350865918222383),(527,67103352950426297659785369),(530,981886983817609243),(533,132504104411281),(547,1135044011537342695),(567,119311441690777),(571,75264192600716641060970665),(576,70374851797017),(577,4722776358819751084061),(582,76473745542053789032677545),(584,76473708662090184122540187),(587,824251650810200202),(602,224306613780509),(604,37480131907821365445066780),(605,139103053766856),(610,139103053611165),(611,76171514087164425658622131),(614,138553297944732),(615,8966117539351138853014),(638,14631256091),(640,138554573144173),(641,86447346525261848728248342),(642,981870489264390166),(644,1085498365838975152),(647,9298276008122253246514),(663,136349643440220),(670,9298280512273448837289),(671,74962256325246109491724454),(676,91277847430033874484510734),(698,37783101318056363772248104),(699,1666430276203339874),(701,33853944816841031007174696),(708,8781708637711677890730),(711,9187564047073665220781),(713,5111783787408320548563958669697192),(714,9335151511563212128460),(715,8486371571451095744559),(716,911200040096166672033479721008),(728,4722911480552870125624),(732,8671010152272565895215),(740,921139219441970303187357958226),(760,38690201565196648218157144),(761,921139219441970303187357696050),(769,1121531011081502901),(770,136355885244595),(771,5111761502068359657796817379516440),(779,12618090910408166268950),(796,3539072),(809,213856219643910),(810,9187564047074940428463),(811,216055242899462),(812,218254266155014),(813,213308745809960),(814,222652312666118),(815,224851335921670),(816,224853617901608),(817,3449143),(818,3023169),(819,3514655),(820,3547451),(821,3383424),(822,792711609139134480),(823,3186959),(825,34456378341592113233592347),(826,3186967),(827,27202970889757340920266758),(829,124523971651310819905904669),(830,73148055830957293189120047),(831,3514653),(832,170982648586296),(833,3383583),(835,133053390708902),(837,136905573982361),(838,3547423),(839,10134487054),(840,36270136028414079079350296),(841,220455571390504),(842,216059672625224),(843,3187043),(844,139104933011672),(846,162179173138438),(847,3186987),(850,1071983717189550255),(851,1445681871819456550),(852,157240632500238),(853,211692274780913678),(854,3547439),(855,3186995),(858,207996898847108949220239237138),(859,3210026233591258021926),(860,3121473),(862,3547447),(864,106114953126063),(867,3383611),(868,3416379),(870,14020102025499160502364),(871,8389353560),(877,3547457),(878,3187015),(879,3099395317538511470598),(880,3219787),(881,218258695880776),(882,3252563),(883,222656742391880),(884,224306009833544),(885,3285323),(886,3173218324833016274950),(888,4612194984013515415599),(889,3285329),(891,3318099),(895,1414180314733232157),(896,3187027),(897,100617461899411),(899,70377133736044),(901,3383639),(902,3449175),(903,3514711),(905,3383643),(906,9298248954636302745656),(907,3514715),(909,916177787583101432530488442964),(910,126455515504777),(912,14020660535082456449116),(913,4722911482202406191160),(914,3514721),(915,2842752),(917,1085498366912733360),(920,3449191),(921,3481959),(927,3383659),(928,3416427),(929,3481963),(932,37480832969660159670714408),(933,9003105606939157643476),(935,1139544862318485724),(936,139104060407989),(937,3416435),(938,3449203),(941,3506241),(943,7261402250730260869058943500255270),(945,13872496542763753201752),(946,999917328870465671),(947,4612194984013112664093),(948,1053958323832209555),(950,70377133670492),(951,8590467128),(953,8590467120),(954,132507124498537),(955,576509136654090295),(956,3440768),(957,3473536),(958,576509136654188566),(959,238052857880624),(961,131951865495580),(962,8855301942176215605295),(965,2629919),(971,7626810007715158032291763967426576),(980,117659959230487),(989,4503229787094157187708899401343120),(1000,21542158358),(1002,576496489585623057),(1003,235851351547918),(1007,8486186851289478258711),(1045,623996742129952887602182029398),(1068,1094495120471548102),(1069,1117019161626460249),(1070,8781492448434473517195),(1071,157788509052976),(1072,157236270161942),(1073,10552654622728702066710),(1074,1589841041568497712),(1075,4722659247634904170513),(1076,3449209),(1077,3088705),(1078,1094503917571219657),(1079,8781690611216795689130),(1080,1414189110826254383),(1081,1035947773545725979),(1082,14631010397),(1083,76171366409614748820906129),(1084,576527280542253112),(1085,940910601334199779887437021270),(1086,1135044011537342633),(1087,1121529912374952103),(1088,3099395317540793450536),(1089,4722884455657577693222),(1090,576527279736946744),(1091,544999334170386520),(1092,74962256325246109491986630),(1093,1058448728514674830),(1094,11142297321521979711530),(1095,136355549151352),(1096,100617059221639),(1097,100617059246215),(1098,11806492730053185962031),(1099,329429224392297113891692491932930065694854),(1100,3506304),(1101,2351232),(1102,7583834159),(1103,8191322754810400415879),(1104,157236270161934),(1105,11142315338119512449038),(1106,1094477525801844870),(1107,11437526296992653131814),(1108,109962371203209),(1109,8523395679932774670486),(1110,157233853964302),(1111,2629947),(1112,139104396075240),(1113,8781695141208057634991),(1114,136904768675993),(1115,1139547611231568050),(1116,576496489652731918),(1117,864759302471499804),(1118,4722929499351238279256),(1119,1121530463808848073),(1120,2892097),(1121,120407060603014),(1122,1396163716999209010),(1123,190769227186202),(1124,2580767),(1125,707150362641645626),(1126,102814874558598),(1127,3481903),(1128,126042102344548467646095419),(1129,576486593645559822),(1130,4722830383871055749134),(1131,8781442908839042203787),(1132,1040432131183337622),(1133,9335052420824927125704),(1134,3416445),(1135,8966189605742276354218),(1136,213310893555784),(1137,50583440990256),(1138,842269349062525062),(1139,8191340775807120490643),(1140,8781708627814328426662),(1141,1062978718233223343),(1142,1139547611231699122),(1143,1094504467595583658),(1144,3416411),(1145,16644571265),(1146,12282405030),(1147,1040437629077037231),(1148,1040432130981970062),(1149,13208413754460270542886),(1151,116560246309013),(1152,66196252509633430609363084),(1153,131954348728473),(1154,100617260572810),(1155,1035930179346415643),(1156,8590114830),(1157,16644964481),(1158,102816619372691),(1159,1085498366912831664),(1160,3481969),(1161,130857655943341),(1162,37783101309053561691562010),(1163,16106659887),(1164,8670987650769452613770),(1165,19646963250823611354791942),(1166,940907276418963673328407969897),(1167,11806492703664302792721),(1168,8486484158686758821927),(1169,4722911480553876947000),(1170,131955757809750),(1171,131957099831405),(1172,4722659249284373151770),(1173,16040878255),(1174,1918659564040838266886),(1175,32340684347767820887670790),(1176,11142315338119445266446),(1178,9150639008432972570679),(1179,100615380688935),(1180,12987642871351694524544),(1181,13651153631026661179442),(1182,71939720181062681064751242),(1183,1116998270905163831),(1184,4722659249284238884890),(1185,138550948733084),(1186,13208332681418425950255),(1187,3121467),(1188,209460924923930),(1189,1071985919098314891),(1190,1071985919098216587),(1191,1179761),(1192,73148867505710934919086127),(1193,1139543212648317098),(1194,111834973357709642949214290),(1195,1071952929722843179),(1196,1071952928111419431),(1197,131951597060120),(1198,1966224),(1199,8191340775256492564627),(1200,8191345281055680061587),(1201,130853629173902),(1202,9335169527061703000269),(1203,1414193508872806426),(1204,1103514963975757970),(1205,13355960682153647882282),(1206,977391631870533798),(1207,70372704010282),(1208,11437445227251558137903),(1209,179771359182854),(1210,138546586230899),(1211,905332938320978086),(1212,747786514375139103323181146126),(1213,1711436585461702748),(1214,102816283836459),(1215,1085496717980688557),(1216,1094495120404332698),(1217,8191349782456284315798),(1218,9150670558927857172680),(1219,61484137663793644405439341881795108962),(1220,136903694131305),(1221,12953321521),(1222,65289927264465811426975880),(1223,17833685210871661313736710),(1224,138555110105300),(1225,16645005533),(1226,1094477526070509718),(1227,16712106089),(1228,13208990287230585815078),(1229,1094477526070542490),(1230,12953428128),(1231,132506990739505),(1232,139104060383445),(1233,9335174031210079535255),(1234,95667175825457),(1235,1121530462131003561),(1236,16913006721),(1238,9335110969269954388122),(1239,133605831188693),(1240,8966135555399117086874),(1241,1121530462063894697),(1242,999917328870744214),(1243,118209782145162),(1244,999919522390138905),(1245,576510785988304918),(1246,999919527894032538),(1247,1288131758479573079),(1248,1094498968359362743),(1250,73448995856160252103032966),(1251,16644243545),(1252,8590688344),(1253,576511335945879578),(1254,68725584314442),(1255,1099011915513651410),(1256,8634076146574324023500),(1257,15906275496),(1258,175930249584696),(1259,157234122432534),(1260,7505387856700126030729720984199195),(1261,13873055053439984148568),(1262,8892402629997260972201),(1263,13356005721448725102666),(1264,9298212957725321977899),(1265,1121528814340202672),(1266,60452784991338113027678348),(1267,1558314196654440474),(1268,4722780864069048614938),(1269,9335124487216131956941),(1270,1099011914909311159),(1271,8590147606),(1272,131954348662941),(1273,1117012566838542363),(1274,61057026490673648194666635),(1275,8966176068551893532811),(1276,106114214789265),(1277,1116994972370542650),(1278,14832107608),(1279,1035925232752582790),(1280,3408000),(1281,3121280),(1282,9597616150),(1283,576509136654090262),(1284,70374851567638),(1285,70377133506589),(1286,69521204589670402100478086),(1287,576529479565672540),(1288,100616656593031),(1289,138555109671094),(1290,9187564043219535364161),(1291,8966176068551625236614),(1292,56221766037669437796352171),(1293,70372704010266),(1294,576493191252230170),(1295,1116992773347090489),(1296,576491542320398358),(1297,999917878962176135),(1298,8486502191785355919560),(1299,623996742240588306150480822446),(1300,1035928531555958952),(1301,4929100957977402257311998371430447),(1302,157236001693722),(1303,13208413754460270772294),(1304,14161469587),(1305,15772475614),(1306,136904701575337),(1307,1121529913046130869),(1308,299606879753503327853232922671),(1309,8781695141208057888968),(1310,9187577560622870315190),(1311,1121530463808970968),(1312,1139547611231781084),(1313,119859250724886),(1314,75264598393051414915244183),(1315,1080992019110232231),(1316,102815881297948),(1317,1121529911972389045),(1318,1558296054712582203),(1319,8670969634721743126733),(1320,9298276039463033012434),(1321,8191322758107928641671),(1322,16175161566),(1323,1121528814004240556),(1324,8191340772507713495179),(1325,9187550532425552830630),(1326,9150670557828278436040),(1327,8781713157805590659276),(1328,98417969029258),(1329,136905372827879),(1330,1612380482799722594),(1331,11806425149669825175577),(1332,12282380423),(1333,8389140528),(1334,1585403418477854812),(1335,172627285393437),(1336,1585405615890194520),(1337,133605831123122),(1338,16175128798),(1339,1135039612953878729),(1340,1842129483595890698),(1341,119861331779735),(1342,195164521971718),(1343,1053937981860438159),(1344,70373106712624),(1345,36574175471422335386845231),(1346,1032515441575166157706788298778),(1347,134156726722611),(1349,12282150963),(1350,100617260769449),(1351,999920078253408339),(1352,67103500542363044443512857),(1353,8523395679382683443335),(1354,70377133736028),(1355,138548935131224),(1356,1085496717980573866),(1357,8781442908838840983698),(1358,1414230892267913239),(1359,1666466560019808338),(1360,70371898605579),(1361,1022605575950266458566918889514),(1362,9335174027361318961352),(1363,999917878961684563),(1364,16711876725),(1365,1558314196654506013),(1366,999917328870326343),(1367,999917328870269063),(1368,8781713157805590683853),(1369,132507124990125),(1370,1085494518957662409),(1371,9187550532427432255689),(1372,1085498367919333575),(1373,1135039056150757441),(1374,1071985919098462378),(1375,1139544311555875029),(1376,1139544311555612853),(1377,127005875314838),(1378,1085496717980950733),(1379,106114416181405),(1380,1135043455740772441),(1381,599232500034174211926862971030),(1382,176480206946392),(1383,66526628028441),(1384,15973703895),(1385,8966104026352293486731),(1386,8670969634721742938251),(1387,8670960626972128403595),(1388,1135026963334824024),(1389,1071983720075436198),(1390,76473192009122789901680778),(1391,1585337445967921181),(1392,8966180598543021744346),(1393,8523395679932774801543),(1394,8929066404872709161106),(1395,1139543212648243401),(1396,63475173277808086433841299),(1397,576529479901085761),(1398,999917878961135639),(1399,1666466566462398514),(1400,1666447872617250931),(1401,70730351792736861997449354),(1402,133603213631654),(1403,121510733349021),(1404,32038452888361113923944458),(1405,75264524642109965081100456),(1406,1139544862318362829),(1407,16712106073),(1408,136905573269596),(1409,8966153548354599370920),(1410,136903762043084),(1411,5132034008455146133830219586699419),(1412,8781695141208057913558),(1413,136903761952921),(1414,136905372786904),(1415,136905372664009),(1416,5111783787408652625982783657197736),(1417,1139541013624946888),(1418,8966117539901095518355),(1419,139104932921525),(1420,1099011913835569335),(1421,1090000867967975594),(1422,576524531696156754),(1423,4722888963655520280658),(1424,8892402629997260775591),(1425,972895730300797011),(1426,10469728283),(1427,136905372663977),(1428,7969754636150751019153),(1429,119311374540951),(1430,1117015313335664729),(1431,136905506881717),(1432,1094498968963268755),(1433,9335174031210750632136),(1434,6493974576207536177291),(1435,157233853972505),(1436,1067475172176052429),(1437,9335174031209609765079),(1438,53199119357155448965939336),(1439,1085496717376938195),(1440,1121529911972421813),(1441,76473745663681217957617864),(1442,8966153550553756844200),(1443,819738705199775883),(1445,139104932790485),(1446,1089998115900416169),(1447,1842129483596013582),(1448,8191340768109532520602),(1450,16980123816),(1451,1842034374364004401),(1452,157236001693710),(1453,777460801234050365134383431720),(1454,1612398074985767010),(1455,36272091640008665385730100),(1456,121510599155912),(1457,8966176086144348250251),(1458,8966117537701804040339),(1459,1121529913046376658),(1460,157244794028054),(1461,1139543212648243404),(1462,1288079527045980215),(1463,102266796662930),(1464,1135029712113606742),(1465,1094477525197996179),(1466,1099011913835520147),(1467,896368328807712184897381171210),(1468,10134487066),(1469,1089990971155439762),(1470,74962256325246109492125894),(1471,136905574113449),(1472,12618090910408166268998),(1473,136351656190009),(1474,139104932790453),(1475,70372703944730),(1476,1950089428668301334),(1477,8892402627797499674824),(1478,76473745654672369502593229),(1479,1135041812513890484),(1480,1135044011537268916),(1481,224307956056136),(1482,12765561280206010277917),(1483,116009685147786),(1484,842273192118280246),(1485,1058448728716075162),(1486,1116992769119141913),(1487,224854087524358),(1488,1441220608355999797),(1489,14020966716625669070901),(1490,1747432393037717551),(1491,10469744731),(1492,409875948964806685),(1493,1819489987075645487),(1494,102816485294234),(1495,133605831155925),(1496,8781442908838572466311),(1497,1094503917571219669),(1498,58034195414786414059061384),(1499,8892402596458196713614),(1500,981904030141407378),(1501,1121528812863652044),(1502,8781695141208057569449),(1503,1135035763588415581),(1504,12953387165),(1505,8596975459854200217740),(1506,1049465169229701263),(1507,1121529913046163637),(1508,1040428282691272873),(1509,106115422847144),(1510,12953542824),(1511,74962293218733706819772616),(1512,157236269916174),(1513,9335052420824927109274),(1514,1360178899841269774),(1515,8191327264457341853834),(1516,1139543212849225901),(1517,8191340776356541169818),(1518,623992811276126011666770133146),(1519,1135012671227568284),(1520,599230082440861471039386992786),(1521,98416425255046),(1522,8966135548799832473746),(1523,14020102025498824892461),(1524,8486502191235264069766),(1525,69521425968616430548181126),(1526,1094498968963571890),(1527,1094498968963571893),(1528,73450582456316567458594962),(1529,562985691509047338),(1530,127005875363990),(1531,71939609680754869359984774),(1532,589329282504820461436558229638),(1533,1135039063399309484),(1534,1040449725651321031),(1535,599232499111764944048062873734),(1536,31131758528153741401669642),(1537,37783101309035418944249882),(1538,1878064824006098994),(1539,576487143736950822),(1540,11437499272096421175334),(1541,7342781988398347997290846757937250),(1542,16443654365),(1543,14020647011082321240156),(1544,11437765008663691845682),(1545,9298240007917839073450),(1546,1071983720074961031),(1547,4908892835657731691631724427624587),(1548,15975704559003095130154),(1549,9187564047074940698790),(1550,1414162722278776874),(1551,5111711971772808855189187672096916),(1552,8634058074443668545626),(1553,14020102025498824941675),(1554,13651113095330943262770),(1555,9335174031210079281335),(1556,1121528814340243657),(1557,9335174031210683580598),(1558,139100771745960),(1559,1071985919098724522),(1560,9664061455),(1561,9298239962830680752216),(1562,70372435369998),(1563,1540279456911474743),(1564,12483526683),(1565,1080966175620202523),(1566,12013895848),(1567,13577668391508340703279),(1568,17531121683048928624328710),(1569,55012618834602977764950150),(1570,824256600088977543),(1571,132506990272685),(1572,1085464278964977830),(1573,132506721845423),(1574,102816283992218),(1575,8966189605742276296870),(1576,139104597278893),(1577,71937949244090909535092874),(1578,139104395583661),(1579,9335124487216131694765),(1580,1139539913509036205),(1581,106114483200145),(1582,1099011915781652655),(1583,8892371081157080514607),(1584,1117012564556595289),(1586,73450730043779953600913542),(1587,8634076146023963771018),(1588,968374537145409671),(1589,8670987648018593210506),(1590,1058473471284658342),(1591,138553096110173),(1592,138554706436213),(1593,8929278042715825545322),(1594,1135013221519851608),(1595,16175194339),(1596,8486321992267675230262),(1597,8966104026349072146571),(1598,67103352950441142543122578),(1599,8781442908838773792903),(1600,788210208870621318),(1601,96217066512527),(1602,6494042137350181625991),(1603,788223404620783751),(1604,76171514204273412018692263),(1605,8781654582419776725158),(1606,1085496714558021774),(1607,1085496717980590253),(1608,1121530463741853863),(1609,76171514204273412018700455),(1610,1711436585663078508),(1611,8670969634721742692491),(1612,1067475718978773158),(1613,589330187723269991831885406374),(1614,111225898316026438285582384),(1615,111225640025577860217970735),(1616,1139543212648267957),(1617,1121528814205739184),(1618,1121528814205984944),(1619,914332989407846546),(1620,6174736449),(1621,1121528814339752105),(1622,1004422028345139366),(1623,8191345281055680061597),(1625,109412398870107956040917039),(1626,136904701575369),(1627,16175186093),(1628,16913465473),(1629,35737819283481),(1630,136353804386393),(1631,14362026009),(1632,134704335896755),(1633,14362542169),(1634,134702456807590),(1635,8597218688323234226386),(1636,1071953480082833547),(1637,1089973376687440038),(1638,15772401839),(1639,7969961806681882173575),(1640,1071984816164249742),(1641,1121518367436062921),(1642,127557711364185),(1643,15503966383),(1644,9298158927726081425501),(1646,1135043456009175133),(1647,1085473625149415592),(1648,106114952986769),(1649,9187397371002539376776),(1650,576523980329312285),(1651,119311374590104),(1652,106114214731921),(1653,175930249584688),(1654,9298280542513910939817),(1655,21475369016),(1656,128105386942614),(1657,16175055023),(1658,68727597858924),(1659,1697181528371671154694),(1660,9298276039463032750258),(1661,102265051635847),(1662,999919524135018579),(1663,13208386729564038815782),(1664,72846562335905072721289382),(1665,139104396099757),(1666,12282405014),(1667,599232499111751435999570624679),(1668,69521425955105635021537414),(1669,132506990280879),(1670,12282093703),(1671,623994928445697202028563800152),(1672,9187577558970112794791),(1673,788225054022451334),(1674,9187577558970112794774),(1675,9298276032309361516649),(1676,76473450479738993033724076),(1677,9003105614086855344295),(1678,6936839127603273488371326264623110),(1679,1121523862846480534),(1680,76171182144862937689718954),(1681,9298249001915302977622),(1682,1139543212849234093),(1683,981870491076845706),(1684,1049431082355728518),(1685,1067447680156934282),(1686,132502896615595),(1687,118209782366361),(1688,132506990764208),(1690,626470506440751849264479862956),(1691,8966153550553756868782),(1692,842273747646120104),(1693,1135041812513841332),(1694,9298249016208954138736),(1695,9150566931049000927325),(1696,113643749955257346237980728),(1697,1094498966211616915),(1698,1099011914909573335),(1699,8966117539351138852999),(1700,8670969634171383144587),(1701,1085463728873414798),(1702,842273747646087325),(1703,6899906535768945041562),(1704,842270998262898835),(1705,102816619511955),(1706,133603213631623),(1707,842273747176325270),(1708,842273747176317063),(1709,34155253799430815851380785),(1710,9298262511619103187123),(1711,8781492450084345192587),(1712,8781474434036232470663),(1713,1071952930192801931),(1714,1058470170803429546),(1715,76171182144862937689759914),(1716,118209782366355),(1717,127005875388591),(1718,1040434330542112918),(1719,1878139591669481564),(1720,68727597850716),(1721,73448811159008440918695962),(1722,1085498367583584425),(1723,1085498367583723689),(1724,71939166783244619765596315),(1725,1135026962529394781),(1726,11437499272096421175318),(1727,1094498966815826101),(1728,1094495120404078731),(1729,100617059377302),(1730,14967038042),(1731,126456051392551),(1732,100617462005907),(1733,119857236893723),(1734,1288149350664855566),(1735,139101174399144),(1737,1139547611097530544),(1738,139104932995265),(1739,139104933011688),(1740,837755298705260571),(1741,9150620988537844391975),(1742,1085495069049110694),(1743,1094495120403939478),(1744,1094502817254269129),(1745,1094502817254269082),(1746,28455182449),(1747,1396163716999208998),(1748,8781447412438468468878),(1749,1441222257086570543),(1750,1441222253865263129),(1751,11437247068317056942099),(1752,1135039063398908045),(1753,1819518574713471015),(1754,118207768879242),(1755,222654258888719),(1756,16711065689),(1757,8707921672963121168558),(1758,576527277119430704),(1759,1076485117055426698),(1760,8744797145060078903469),(1761,157233317101585),(1763,222659493994568),(1764,175929981149209),(1765,601710797078850408706309669009),(1766,297140974715081595626671513649),(1767,226507784462384),(1768,98967926202513),(1769,224308761436232),(1770,8781708649257690808459),(1771,127005875183751),(1772,837770148085809267),(1773,157242646298646),(1774,36573105438660073663946796),(1775,1058466322579603590),(1776,824257699600760999),(1777,8781708621766947094667),(1778,8781708649254805168267),(1779,4169342502613838889009),(1780,1914089222441812010),(1781,157233317068817),(1782,213858971246598),(1783,136905574195431),(1784,963872585308356635),(1785,1085466478122492072),(1786,132503232192687),(1787,1085498367852011693),(1788,8892402629446632841386),(1789,9150670558927857172679),(1791,106114617417881),(1792,1071953480082833423),(1794,106114751783069),(1795,792729753094307879),(1796,117657408774230),(1797,213858702778378),(1798,1085498365570318473),(1799,532528),(1800,1558295504352665629),(1801,136904768585881),(1802,1121528812057993369),(1803,9003105606937009897652),(1804,11879317569),(1805,576523978181894170),(1806,13872496542763753201720),(1807,68727060570159),(1808,891425031574052344718489354278),(1809,1121528814138876109),(1810,172629432950834),(1811,102265051414550),(1812,106115422912680),(1813,767614100285683728870908674075),(1814,2176950012070290743302),(1815,8276109519629990815796426610901030),(1816,1711438235534524507),(1817,576519580135342127),(1818,139104396075184),(1819,532536),(1820,8195009592078595304595239553302568),(1821,11142099159290017587238),(1822,950361788171845811),(1823,4206317070396749398031),(1824,1918673077040220094479),(1826,1089998668676251814),(1827,1085498367919120529),(1828,73451025250240728497700998),(1829,37782363281649782474809391),(1830,1071985917487882413),(1831,132503232192657),(1832,157240296955963),(1833,13651108587333000773682),(1834,626472924403067052012930293960),(1835,1135039057962598493),(1836,9335174029561080225960),(1837,1139543212647915689),(1838,1612380482799722566),(1839,14966014038),(1840,139104396075057),(1841,136904701452441),(1842,576519582752784426),(1843,4722884455657577725994),(1844,1010267275345448851108805279782),(1845,2398310943704054120463),(1846,8929061901823508865193),(1847,1089973376687439911),(1848,1121529914053157045),(1849,76473745663672971284521112),(1850,70373106638865),(1851,842267148361449518),(1852,1139547611097522381),(1853,6899906535768945041547),(1854,138554572242961),(1855,102816418168989),(1856,157244525559822),(1857,76169411027718040785748122),(1858,14314966166514163875880),(1859,70374851715098),(1860,9187518948948272971841),(1861,130857722839184),(1862,1121515068699803817),(1863,136905372786861),(1864,76169411027719690120429724),(1865,1139547609419579561),(1866,9187564047073665196177),(1867,8781708637711678005421),(1868,70371898474513),(1869,824242854582960266),(1871,12214525975),(1872,1966209),(1873,1121528814339891369),(1874,2064513),(1875,16912711773),(1876,1049431081818857606),(1877,138555109376087),(1878,1396214294466838550),(1879,16443080872),(1880,134705812177063),(1881,9298262516566905512115),(1882,14630756445),(1883,106114953125934),(1885,1121530462466654360),(1886,70377133736027),(1887,1085498367650635921),(1888,8781438404139701903502),(1889,8781492448434943303822),(1890,71937580309205585711210639),(1891,8781442908838840901771),(1892,8781474434036165386382),(1893,76473745663672971553325268),(1894,136905507012789),(1895,16980074664),(1896,3099395317540994605066),(1897,132506990665904),(1898,1085466478122467473),(1899,73148645865543478868140079),(1900,576527278864523293),(1901,1117015316020772951),(1902,990912328102002771),(1903,75264524664626313816277137),(1904,1572993),(1905,1121528814340243625),(1907,8781713157805120503947),(1908,1135024764043100249),(1909,1135026962529230864),(1910,134702188167317),(1911,200662080110598),(1912,133603213631638),(1913,102816619348082),(1914,1288130102701744157),(1916,601710798849949524908637053062),(1917,98414881103898),(1919,8965959893569615552647),(1921,846853145309220565352855535689),(1922,576519580135317530),(1923,139100032991338),(1924,157242646298638),(1925,102265051414542),(1926,9334845220600874352668),(1927,129359785358014605865205775),(1928,284752506234715910802440798214),(1929,1558295504822616090),(1930,981902378725490711),(1933,119857237680263),(1934,864776896603971648),(1935,12080996520),(1936,986391133134340230),(1937,120409073868934),(1938,1558304301049856011),(1940,131954348662937),(1941,128105185681579),(1943,108203104088588605979025455),(1945,2031745),(1946,128650578813027),(1947,9298276039463033053394),(1948,1288149352678916110),(1951,133605830860978),(1952,16309305525),(1953,8228216246803560079508),(1954,16913399937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570664,get4 s2570664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f0443b8c5f12b9 0xfc51a861f0c0e 0x16e462f828f08b2 0x60c020820c90ef) (w 0xfec0da87bb06f2 0x2b8c22882f308aa 0x117c4ad8925020a 0x181a3ddc459111e)) (q (w 0x21dc3dd860782e2 0xfc1478c5f0b72 0x1fea47ec353014a 0x1fc220ec857083a) (w 0x209c3e0882d0ece 0x107c20e845f104a 0x23f40c3806b083b 0xfc1a980a50f76))) (q (q (w 0x16e462f828f08b2 0x34c44b441f90ee 0x2b8c22a845106f2 0x117c49281051a5e) (w 0x2d3422c888f12b6 0x10745a68bc08ecf 0x107c3b38607030e 0x116462f85b910ee)) (q (w 0xfc1a980a5051e 0x29452a895c851f 0x324c665441d86a6 0x16e601481c4883f) (w 0xc3c36183d906c5 0x1d8c44285eb0bda 0x19ac28e83d50ec2 0x1e7c77a80b6861f)))) (q (q (q (w 0x316c0b88ac6816f 0x1edc44c8667016e 0xfe20e803f0f46 0x26741418b03069d) (w 0xa3c119806b06be 0x2de20e803f030e 0x5c65148d071995 0xd8e0c3833d13f2)) (q (w 0x250c51482cf02e1 0xfc05b83630c0f 0xfe20e828f0466 0x2de3c48e330f29) (w 0xa5c44c86671bd6 0x75417982ef01c6 0xd8e5e0818306be 0x8cc51482b10331))) (q (q (w 0xfc0358362883b 0x22c784406b8512 0xfc44c8667016e 0x1ac1198a29052e) (w 0xfe0358943051e 0x61c1af82270839 0xa3c035803f1286 0x34f4612403f8512)) (q (w 0x31ca1b1c84d108a 0x178c611441d8ad6 0x20f4421883f1076 0xa3c11986068d87) (w 0xd1401fc06b007e 0x10ac6188f0a80d7 0xdf2035c28900d6 0xfc144895d030e))))) (q (q (q (q (w 0x21843e1403f80d6 0x11644fe406b93ae 0xdf626e8986851f 0x181e57a81b51799) (w 0x35b43cd80e31d31 0x181c19684470856 0x2942c9803e888f 0x2a5c22c8a3506a6)) (q (w 0x25ea2c9c03f065e 0x1dac197876799ba 0x215c42788490cd6 0x181c51984470b26) (w 0xd4c052803f0512 0x45c310881c888f 0x34dc17881d906be 0x8cc15c8af5168a))) (q (q (w 0x164e01f8289088e 0xf743b5862b0f39 0x336424d89510cd6 0x187c2f089691d66) (w 0xc8c0c38117020a 0x324c1af82ef05e6 0x243458881950a7a 0xd4c052823301ce)) (q (w 0x164c40e803f065e 0x19da073c4470512 0x22ac408444787de 0x116422f835d05e6) (w 0x39c144832f152e 0x164e1a980a5007e 0xe0a2cbc03f0b2e 0xbcc22a81d7131a)))) (q (q (q (w 0x116422f80e31022 0x10ac6188c751212 0x39c2c9803f065e 0x165c5088353014a) (w 0x3ca4023442b8512 0x2a5c22c845f06ba 0x39c01f8289065e 0x395a023c42b0b2e)) (q (w 0x1d844e4879707ba 0x117c49240e78cd6 0x22073c60b01ce 0xcc401f42898412) (w 0x1184413403f808e 0x25ec41940478f62 0x164e73e879c8857 0x164e2c98a0b0f05))) (q (q (w 0x165e3cf84610f81 0x34aa303c1df1a51 0x8c46d847838462 0x1e6e2698d468f2f) (w 0x22ca3c2c2330f09 0x14c423b479d8b4a 0x1e8e327889488ef 0x3272352c5a50d49)) (q (w 0x18ec64547bb8c8e 0x21f66ca887c90ef 0x56a442c6431d79 0x190c718415b8c86) (w 0x12360ca848c912b 0x2c1a44bc64b1b79 0x190c46848ab8b0a 0x205463887629167)))))) (q (q (q (q (q (w 0xd8c41e48d19032 0xda45794363909e 0x23f663384090836 0x8e557802317c1) (w 0x2c62112c2250331 0x171c2a849259326 0x126415d8ca69267 0x275a4a1c5df0936)) (q (w 0x24443dd495181d6 0x261e1f08cae92b7 0x89c195853d0331 0x263611985a68a7b) (w 0x26763e28131105d 0x4324d5c2710fa5 0xc841238d0d1e52 0x332c17782f3056e))) (q (q (w 0x26ac0ca87d3035a 0xadc00449ab807e 0x1fc622f87f09387 0x2346335876111a1) (w 0x178c3db89510ff9 0x30cc10e88871a1e 0x199c3b08cbd1056 0x19ac3b586c31132)) (q (w 0x178c2b58c9493f3 0x27e40c380e69513 0x1db24fccbcd1782 0x15ac5e0885719ba) (w 0x27e442b884f1092 0xcb41028d2093f3 0x25443db4aaf8b46 0x1d84333821d1416)))) (q (q (q (w 0x136210ec66b1132 0x1ec43e484b70092 0x27c3f7821d10a2 0x3ca465e882b12ba) (w 0x27e4557881d1782 0xfc3e98cd709d2 0x1a943e940499356 0x20ae7068040843b)) (q (w 0xfc4a8ccf30fa5 0x2f32024c0491357 0x39c44749f984e2 0x1582073c8f704ee) (w 0x39c1af48f78b46 0xd7c1358271158e 0x39e024803f0fa6 0x39c3e9827906bd))) (q (q (w 0x912024c03f0092 0x1243e98eb70562 0x2a443c04049807e 0x27241ee8eeb0f1e) (w 0x32f454b818502de 0x1b3c4dc883281cf 0x39c42888270f62 0x117c70440e7997a)) (q (w 0x1e0622f882c848b 0x60c0c382450b25 0x209c22f8592848b 0x9160c18187048a) (w 0x215c42787671091 0x60c335876b048a 0xfc3e98ccd01ce 0x39c024835e81cf))))) (q (q (q (q (w 0x39e702835e8093 0x122122c5f11085 0x299417740499356 0x13dc00a86ec8b27) (w 0x1e3e01f87d28ecf 0x38c4dcca05048d 0x378417782f30642 0x1e3c19689f90656)) (q (w 0x34c55684f894cb 0x332c161819b05d6 0xd043e34a91859e 0x2ab63fb819913ae) (w 0xef41c385eb0dd9 0x442b5897b0c52 0x275c19e87c68bd7 0x24242f587f7155a))) (q (q (w 0x38c0cd81ad09f2 0x147454882f105de 0x1dac31c868d085a 0x17ae3bc87310cd6) (w 0xbbc207819b0ebd 0x137414b829d163a 0x35c431485710ae6 0x34f442283630ff2)) (q (w 0x1cc436185eb109a 0x28043bc876b0ea6 0x2a442c945eb8cd6 0x345c26e87790e62) (w 0x2154428884b1086 0x148428f88808b27 0x7a4343819b09ee 0x15342f485e70772)))) (q (q (q (w 0x1ccc3a186290c5a 0x36942b584dd0ed6 0x21043fd88490cd6 0x164c2f58853109e) (w 0x147e0248a650f1e 0x35ea290cc6f12f5 0x14864bd8521030a 0x14822c9c33d18dd)) (q (w 0xd7c31485e11a8a 0x1242b587bb04a2 0xbc472888388a43 0x139c36082b117de) (w 0x2b242f845eb8ffa 0x275c0968a9c8d87 0x1bb631c86690d1a 0x1bb43e781830d85))) (q (q (w 0x17043fe85eb06be 0x20c22f5c6390d1a 0xac45f782f11ca2 0x1b0e3fb84e70d82) (w 0x1f1c0c283dd0f29 0x1fdc361835f0dda 0xfc3e985eb0a42 0x19ac346874d0ed6)) (q (w 0x299427380490c72 0x7b460c45218a3e 0x3514254882e8bd7 0x1dac4bd86290bc2) (w 0x210c41d856b0cd6 0x147c27380490a42 0x1b0e2f08d448a43 0x20622f5c5eb0fa5))))))) (q (q (q (q (q (q (w 0x1b0c69f45218a42 0x223a361c62d0c52 0x9442f546ed830a 0x18e4376835f01ce) (w 0x19ac3b586c30ff6 0x213c424856b0092 0x139c28f852110ae 0x33343c7404994ca)) (q (w 0x2a1c5ca40498092 0x39e36387130636 0x325228fc1951cd9 0x335c3c745218aea) (w 0x2a9a024c0490bd7 0x26bc52846c388b2 0x122376c3ff1286 0x1d7e19880499356))) (q (q (w 0x922429ca8d1451 0x21c32f488f9936 0x25cc1ba4087896a 0x213c22f8826896b) (w 0x1fc63f887fa904f 0x2d524a1c27106bd 0x1243c7875f0a3e 0x1fbc61c831a92e7)) (q (w 0xbbc14b83451357 0x363c31c8669035a 0x33344b984e71582 0x126024875f0f1e) (w 0xdb42e7893709f5 0x1d7e228845507c2 0x35a2024c5eb0091 0x13743af45eb856e)))) (q (q (q (w 0x92c54d8c7a926f 0x24c6f149739b02 0x239e08388e694cb 0x62a541c30d1505) (w 0x1b605880ad00da 0x2b2546c1d70389 0x33e2058c0b102da 0xae44fb84e71afe)) (q (w 0x1ffc6e487a682db 0x2a46024866b0da2 0x2a766e38bab0ee5 0x2ab62918aa79392) (w 0x4142288af105e1 0x202c40085e3155f 0x116444e8ac7901e 0x28043a987d308be))) (q (q (w 0x117c22c8ac695c7 0x2b8e0248ae2958f 0x34f44268aaf104d 0x2a44500875315c6) (w 0x201a557c8d108b2 0x2a26407880b1512 0xf5441f8d5b0f75 0x119c23185e3083a)) (q (w 0x1eee2b58cf4883b 0x1eec4234ae3904a 0x173414b8d2e8f77 0x41422883e10f76) (w 0x11645d0841d15c6 0x19ac3a686d108be 0x24da20eca010ea6 0x1e0442587bb820a))))) (q (q (q (q (w 0x2a2420e884310aa 0x1dac22c8049199a 0x1cc450087530cd6 0xf8458f441d8ef2) (w 0x33340828451108a 0x20f469e884d104e 0x234422c8aaf083a 0x53456c441d9522)) (q (w 0x117c004816d028a 0x1074778890d06ba 0x183c1ab435d9522 0x213644e87fe904f) (w 0x256a468c7d30092 0x248c6d2856b039e 0x20144078807061e 0x98c5d080d6861f))) (q (q (w 0x29ac36883d904ce 0xc3c122866b1392 0x44416d88d1199a 0x124548841d0b82) (w 0xeb40a38b50848b 0x2d6c004838501ba 0x95c1298b15154e 0xd5c25187c91066)) (q (w 0x282c3678a6b1742 0x19ac36885c11392 0x1f4c3fc86390cd2 0x24c59a426785b6) (w 0x2c54004895d0302 0x128c3e4883304a2 0x272450586cf14d6 0x914404885104ce)))) (q (q (q (w 0x10741ae8a910092 0x69c09e8652848b 0xf5447d848511c2 0x12a444c87330e2e) (w 0x244018da5008a 0x2274402880f0fda 0x2d9423384630fa6 0xffc22a836d07c2)) (q (w 0x117c408810508a2 0xd7420e824508b2 0xbca09ec0491522 0x25ea133c8fb0336) (w 0x99c417883b0952 0x19ac3bc876b0e62 0x41422c845506da 0x333440f845f1022))) (q (q (w 0x41422883ff027a 0x91422c845f1022 0x220209eca91083a 0xd5410d83bb033e) (w 0x183c2f6862d09f2 0x1b443b587310c1a 0x27343358779110a 0x20f423384630fa6)) (q (w 0x150c27a419f8952 0x1dac398860d0c5a 0x27343358779110a 0x12a40cf8ccd108a) (w 0x2024428883d1066 0xf841ff836d027a 0x2044082845108aa 0x1074122845908be)))))) (q (q (q (q (q (w 0x127209ec0491522 0x19c4f684070c66 0x67e4fb832909ce 0xce40cc81ad15e9) (w 0xae40cf4245866a 0x33943d9419f800e 0x20fa187c79f0f56 0xd763e2882f19ca)) (q (w 0x3b3c25d803b0419 0x107635383588077 0x1a9e3fa8a09105d 0x24de06c81810235) (w 0x116422f84511021 0x27fc54680ac92b7 0x2a2621c881093ff 0x26e2468c8d11031))) (q (q (w 0xbca548c0e305d6 0x1dcc1288a911bc2 0xcd419c87ff0406 0x2a4602482030652) (w 0xf64252866f11c1 0x19be4e483dd0122 0x10543748b570ee5 0x2abe4918887060e)) (q (w 0x2284337800d0d4d 0xf6455787f5105e 0x226433389c907aa 0x38c08285028cdf) (w 0x27ec4308c608a07 0x3c4a353c0e3020a 0x99c3fa882f0276 0x256c22a83e106da)))) (q (q (q (w 0x116422f88110d4e 0x1c5c33380450cde 0x19be3bc87311132 0xf541ec8aaf1029) (w 0x13744ec4ad99392 0xf841ff87af0f66 0x127424d839f075a 0x140c4fd84c313de)) (q (w 0x226433380e3020a 0x27ee50087530e82 0x2b8e22a836d04cd 0x11643bc873113f6) (w 0x205422f881108d6 0x1243ff866f15b2 0x3752337ca910466 0x4f2548c5a3040e))) (q (q (w 0x99a09ec8d10cde 0x2aba133c7790e62 0x19be4e483d507b2 0x2de422a836d04cd) (w 0x19bc22c845f1022 0x49c02487ff102a 0x17ac004413d827a 0x240838ae284cf)) (q (w 0x19bc22c845f1022 0x20543bc87310ffe 0xca209ec13d0092 0x200a2f5c205056e) (w 0x23464e4866f9e3a 0x2384006867501f5 0x1f047438bd113de 0x3ee44c86671042))))) (q (q (q (q (w 0x1a3a33ac4c30935 0x91c1798aaf810a 0x3b3c0d6877304a2 0xf6c0484ad98406) (w 0x197c32c86e90ce2 0x24da048c00d01de 0x4f440c4671806a 0x2f41fa413d903a)) (q (w 0x2bc615d8b3095c7 0x1c5c4e486c30909 0x67c0b646c39132 0x29962d18a6495e7) (w 0x2c0e4f780e30d85 0x2c1e06480cf05e1 0x19ac38f833b14e1 0xd9c20c8d0894e3))) (q (q (w 0x2e9c4e44b118816 0x3a42598c67d08be 0x8244a983291532 0x2cc659887d2966b) (w 0x2d264008ed90f79 0x1e025a6cad918dd 0x119c3e0867b15b2 0x19ac5a689c908be)) (q (w 0x2bcc0248b311692 0x3bc1b786de8cf7 0x2b6630b8b8101ea 0x1c3c56c833b10a9) (w 0x136425384a50d9e 0x1b7a598c8990e4a 0x2e0407a80ef070e 0x1c3c598883f0c2e)))) (q (q (q (w 0x1c9426c84a7094a 0xcec416483f9132 0x21ea41fc6cf107e 0x12a443dc66b0ed6) (w 0x117c19d8b318f02 0x19ec5798045107e 0x1eec3e5467b9026 0x1164235812f061e)) (q (w 0x1d545d389c91606 0x1de41ae8ed70e62 0x2d343de430f8fa6 0x1eec3e3435d8956) (w 0x4bc3cf87c50f96 0x2724581845908d6 0x1de4398875506ba 0x4721aec4e9166a))) (q (q (w 0xd74187479f831a 0x19ec09e8049166a 0xcec407430f89d2 0x576367815c86bb) (w 0xd743d28623158d 0x4144e3435d88d6 0x1d5439884dd0ebe 0x212a41fc4590ef2)) (q (w 0x1dac41f8bbf0d9a 0x3532366c33b0cd6 0x4140c082f11652 0x2bce3cc87b3107f) (w 0x1b3442d883f0f25 0x11ac1ae81a315e6 0x1de43aa815d08b2 0xc3c33d80490fa6)))))))) (q (q (q (q (q (q (q (w 0x68e0498d4a82bb 0x93c12581ad1be5 0x167c0718909010a 0x102c1b3838286bb) (w 0x11641ae845108aa 0x19ec003813d14e2 0xc3c0ae82030666 0x11ac56387a482bb)) (q (w 0x102e01a80ac861f 0x57609e8a5502b9 0x3bc40718b2513dd 0x204c0ae816d0676) (w 0x1ef41f5848282bb 0x21ea241c80b1002 0x2b7463789c908be 0x1b3a33dc009056e))) (q (q (w 0x1ad2366c80f061e 0x2c742e783870bca 0x13741f58437016a 0x20b442a88430012) (w 0x1b3c25284a7177e 0x1d5444c870f1392 0x117c59840b58ef2 0x394a05ac2db016a)) (q (w 0xcec05a46b587d6 0x57413383150cf6 0x1dcc51c8356816b 0x21541f58437070e) (w 0x1b3c25284a7105a 0x1b4444c870f1392 0x348c718467b8cd6 0x1b3433d845f0f02)))) (q (q (q (w 0x1dac3bc87550fa6 0x944786467b8cd6 0x272424184ab0ee6 0x120c22f867c8907) (w 0x15fc2af839f0676 0x2d42a0859b0cf6 0x1f4c274813d0b52 0x2d6024815d04ce)) (q (w 0x2d2241c5eb0011 0x83a05ac13d19e6 0xca41108cf314aa 0x57409e80b50572) (w 0x2e845568610816b 0x1b443bc88690bc6 0xc3471b420f8cd6 0x2448687ab0bd7))) (q (q (w 0x1240ae80b51006 0x5760718a42816b 0x4f233dcb1117d1 0xc2c48f467d94aa) (w 0x20ec12d88a28d9b 0x441ef88050fea 0x1a5437e83e306e6 0x204421d8439070e)) (q (w 0x1a564d288a287c7 0x205a37eca2b100d 0xbc414b883f9c66 0x2d43e987ef02ba) (w 0x1b0e09d86c282bb 0x33cc0ae487b89ae 0x14dc0cc415d827a 0x32844588349130a))))) (q (q (q (q (w 0x1ff425181610afe 0x24362cd86cf1392 0x1b9c3078bab06b5 0x2e844e683b70c56) (w 0x19ac3b586d10952 0x37ea48fc46708c6 0xf8448f87fd0afe 0x1fc4353895b08aa)) (q (w 0x2264333890d08b2 0x1f4c09e859b0fda 0x1a9c361490d8092 0x204425488990cce) (w 0x57448686cf08be 0x22c2361c81f016a 0x21a4251874f13b6 0xe0a486c7791392))) (q (q (w 0x204435384551572 0x2434333845908be 0x166c361857f1132 0x333405a815d027a) (w 0x28c42ef40b582ba 0x8844a9415d8576 0x36ca48fcd190d87 0x6b412449858dce)) (q (w 0x276e2cf8275134b 0x204a515c583188d 0x119c72540b5816a 0x83c5358ba11ae2) (w 0x3c0a51cc66b0da2 0x2e845d58aa70dee 0x117c4e48a6b095e 0x2264387866b0da2)))) (q (q (q (w 0xc2c129867294e3 0x1dcc719831d060e 0x243441881ed0ede 0x18e43348a711072) (w 0x254422f85c10fe6 0x19ce40182db1022 0x2eac3078dc70c55 0x1b445358ba106ae)) (q (w 0x2ab6233866b0ed6 0x261a55cca55100d 0x272458e87bd0946 0x201c26e89879416) (w 0x2b1e024880b100a 0x18441f084ef086d 0x128c3b0870f195e 0x19ac44c89870f7a))) (q (q (w 0x178c4008a0b1392 0x2b1c2cd8ad11016 0x178c40280b5027a 0x201a4c3c0491016) (w 0xf8452a8805163e 0x20043d2810508a2 0x261c22c845f08d6 0x124405880f0bc6)) (q (w 0x83c4164987827a 0x20b621c88231052 0x31c4308838f154d 0x1b441ab83070ec2) (w 0x1f4c40f8aa78cd6 0x2bce70c824a958f 0x1c60b806100ce 0x24743084b118b3e)))))) (q (q (q (q (q (w 0x153c15b897c923b 0x178c31288470012 0x1dac3a08251123a 0x19ac50087730ec2) (w 0x261c24e839f1392 0x27f405a813d0b3e 0x128c3a08c0a8c4b 0x272450082b709ba)) (q (w 0x2442188551096 0x4f45638b110c4a 0x2472312c987016a 0x1d843b5825118e2) (w 0x207c2cd866b0ee6 0x18964c3813d0c4a 0x210c42a8e531095 0x19c1948297154e))) (q (q (w 0x1d5424d849d07c2 0x1f4c4e487790946 0x18944c380b504ce 0x80c0308af2908f) (w 0x126c24e84010012 0x211c2cf89c90946 0x18944c380b5027a 0x18aa312c13d14aa)) (q (w 0x1e046918ba1153a 0x1dac368846708be 0x173440d48478cd6 0xf840338329052e) (w 0x18ac251849b093a 0x19ac3bc87550ed6 0x212c3dd8ac8923b 0x183c48e884310aa)))) (q (q (q (w 0x1d54423826706ae 0x19ac3bc86d10e62 0x11644c380b50fa6 0x2a3c58e47bb8c4a) (w 0x20946b884dd0946 0x1e0441188291a46 0x128c6b8881a923b 0x80c5798061093a)) (q (w 0x1d543af497d8b3e 0xd743afc4dd0e62 0x215442582ad0ef2 0x80c4be83291086) (w 0x1eec48e88e70012 0x11644c380b5027a 0x211a1aec62508be 0xd742cd87d315a2))) (q (q (w 0x2d44c38625027a 0x8141d68d648c4b 0x13a41ae86250906 0xdf4403435d816a) (w 0x243425187550e82 0x202c4e487791402 0x13747834625900a 0xa5c40a881b0b9e)) (q (w 0x1eee1f080670652 0x102e3cc840b0f65 0x243b982510f75 0x1d5424d849d0ed2) (w 0x16a44e487790946 0x4f405a835d0c4a 0xd7409e890d0092 0x4143af87788f77))))) (q (q (q (q (w 0x202c40087a51572 0x20923afc459100a 0x1c0438d84dd1c6a 0xd5c3078307174a) (w 0x1de412886d10eaa 0x208c41487730cd6 0x1c6e231845f08fe 0x137414b8d2f0f5d)) (q (w 0xd5c3078b1d0b9a 0x1de43aa866b0da2 0x200401d885a9003 0xf8420d84c31036) (w 0x11ac22c84a1093a 0x1734205403b94aa 0x102e24d83e11d9e 0x123c31a8cc70b7d))) (q (q (w 0x94412d860f0816 0xca414b877306ae 0xec030806700b6 0x19ac3bc86d10eaa) (w 0x1f4c3af871b04ce 0x1eec22c845f08d6 0x4f41ae80b50092 0x2201dc13d19e6)) (q (w 0xeb440882678802 0x13742778807086e 0x126c24e83e1163a 0x178c4e486110946) (w 0x2264387866b0ec2 0x1d54405880f061e 0x2ffa187c8050ef2 0x2264387882d01c6)))) (q (q (q (w 0x1c521aec3e10fa6 0x28e43d9440b861a 0x41420587b70f5a 0xc3c003835d17fe) (w 0x12401d87d3016a 0x2784733884a86bb 0x2e84725440b841e 0x2152247c84319d6)) (q (w 0xe1c247840b14e2 0x1b444e48811086e 0x99c33588990e1e 0x12741f0839f06ba) (w 0x11fc4e484a30936 0x12401d830f0fa6 0x83c40d4267816a 0x10dc40f8387091e))) (q (q (w 0x1c3c251849b07c2 0x19ac44c89c90da2 0x377a107c7d31022 0x27f424d849d0802) (w 0x2d41878267041e 0x209c315420f8092 0x11543068b5c84cf 0x1edc26e8105163a)) (q (w 0x99c42188551096 0x128424e83e10946 0x19ac3b586d108b2 0x212a133c7790e62) (w 0x210c42a89e112d6 0x1d04133839f155a 0x117c408846b1402 0x239c6ef84a084cf))))))) (q (q (q (q (q (q (w 0xd7622c845f1022 0x1dac36888270c4d 0x12742b484a3103e 0xeb4335859b0abe) (w 0x204447382670012 0x13a4107845908be 0x2d401d830f0fa6 0x4f46798049027a)) (q (w 0x92c1288a6a841f 0x99e2cf806100ce 0x1eb43d9837d0f5d 0x38c0828a88861f) (w 0xdf45188bfe86fb 0x1dbc1f0830d061e 0x18944e484a30936 0x1d5444c870f016a))) (q (q (w 0x247c50087410ef2 0xec09e820f09d2 0x27ec42d430f8092 0x239c0048bff020a) (w 0x130c281437d88b2 0x117c408849b12b6 0x11ac1be88108817 0x83c01d830f08be)) (q (w 0xee09e8cf3016a 0x83e1c883950241 0x1ffa0b6c16d0011 0x204423f881f14e2) (w 0x99c3ff430f8fa6 0x12409e8009103e 0x127420283ff061e 0xec2e080490936)))) (q (q (q (w 0x10144924267816a 0x12f4528416d82da 0x11441ae850309ce 0x117c333881107fe) (w 0x5b44e4889908b2 0x99c25180b50076 0x2b746c0819e82db 0x99e15c899b14aa)) (q (w 0x30c4120825b016d 0xbc40cd89ff052e 0x18e435687d305e6 0x1274030805b0ffe) (w 0x1c3c408843901c6 0x12413383ff1132 0x2434004849b07c2 0x10141ff881108be))) (q (q (w 0x2d401d816d0936 0xffc205405b827a 0x2724333845f1022 0x99c02d84a31132) (w 0x2d401d816d027a 0xe7201dc13d19e6 0x2202dc5370072 0x51c54b40b5829a)) (q (w 0x5b610a82a8816f 0x1f2c3e08ad90f89 0x1542133c4a50956 0x196449786f50746) (w 0x12c407a80ef0122 0x208426e89ef02fa 0x20bc41a88310f86 0x2264387866704ce))))) (q (q (q (q (w 0x27241de8a010e82 0x99e5bc867a8123 0x1dbc18583070122 0x49c022814511a2) (w 0x24601d80490012 0x2442cd894b0011 0x2c1c274803b027a 0x2f424240918076)) (q (w 0x3ec25589ef0e2e 0x3ee41087c11132 0xb6c004814504ce 0x11ac22f803b024e) (w 0x99e048846708c6 0x3440a0845101f5 0x49c16d82670192 0x11ac22f84590076))) (q (q (w 0x3c8c048846708c6 0x2de45ff40918076 0xec5838cf3024e 0x16fa048c13d0122) (w 0xf4c1b585371a6e 0x91419c86310332 0x15c16b899319f2 0x29cc068800900ca)) (q (w 0x4f415c89c113da 0x32627380910076 0x30c43f786950141 0x1bf43e982f313fe) (w 0x15c02e83e301c6 0x16a40048407008a 0x1c340938e8709ce 0x129431c868d0d5a)))) (q (q (q (w 0x1f4c3bc86731392 0x33cc583881108be 0x24401d813d0092 0x278418e40d18192) (w 0x18e436786690ffa 0x49207dc7d3024e 0xbcc3d3846f151a 0xc342c5816302be)) (q (w 0x1bf4302876f0c6e 0x54c5bc82f117d2 0x1f4c09389c90946 0x32440980fb027a) (w 0x34404880490076 0x1a9c43d87ee81f7 0x204c06886390d1a 0x4f467980fb0192))) (q (q (w 0x33e0678d428193 0x2d606480b50075 0x2de22f80b70011 0x38c17884910695) (w 0x51c24c83e10872 0x1c34251800900ca 0x2b0422f87791392 0x12401d80c9016e)) (q (w 0x2d440884e70122 0x11ac70787a4816b 0x16fc08282511392 0x12ec31789831b42) (w 0x126437684a3097e 0x27040048065028e 0x12405a83ff1a8a 0x139c06480cf027a)))))) (q (q (q (q (q (w 0xee33e803b0122 0x3c42048c9af0991 0xec40e40b587de 0x32636488b2816f) (w 0xc6a068c1071b3d 0x24f207dc6cb1516 0x140114141803e 0x54e10183288047)) (q (w 0x177a0afc8d70331 0x99e15d81638806 0xaa6003814d182d 0x1262187c10717d5) (w 0x53424e435d8752 0x23240bc437d8752 0xe461c9838282f3 0xdaa1aec35d13a1))) (q (q (w 0x69445343e3996a 0x102e6c5831c87df 0x16f41ce81db0079 0x8a61148082807b) (w 0x2c22247cbfd10b1 0x75465544918a52 0x126657d85291b3a 0x1f6a258c57f14bd)) (q (w 0x24543f344ef927e 0x20c2281c7eb0fca 0x4ec242442b8856 0x183677d8d728c0b) (w 0x183e6d680e90fa1 0x18961b283670991 0x1832317c5f9147d 0x234a306c4a30276)))) (q (q (q (w 0xaec0044635834a 0xf340484673812a 0x303a048cae109ca 0x181233dca0111ba) (w 0x181233ec13b118e 0xf3452e46958e4e 0x204c321860c8d4f 0x100c15f460d903e)) (q (w 0x190432288088ddb 0x1c5606486848dfb 0x1c6e30d84ff0bb1 0x227a393c9430331) (w 0x31844e4475f86f6 0x204c70887be8f67 0xfd405e89d68f77 0x3a1c1c6840d0f7e))) (q (q (w 0x199c392860509b2 0x4ec500889911e2 0x23cc2e084a30f87 0x200613d824c8fa3) (w 0x18123e8c42d0fa1 0x3a1c478846315c6 0xe145008a431392 0x10b440e84c50276)) (q (w 0xc5430685c10946 0x391a3e8c7d111e6 0x3fc08e48258c76 0x1f44409482781b2) (w 0x20a6183865a8fa3 0x2022412c57f1049 0x30fa416c64d0ca2 0x1f42332c7a30cca))))) (q (q (q (q (w 0xc7a3e8c60d0d32 0x1a3433480a103da 0xc5409d84850e32 0x317437685d88143) (w 0x1bb666b863d09ce 0x10b479987c31025 0x1f441a285c10946 0x1c6630686990c1a)) (q (w 0x2ea23e1cca90ffd 0x201c3e3884504ba 0x3ccc14787188fa3 0x62c05980a0851f) (w 0x33cc3e982f31152 0x100c1a582bf044e 0xa5c16783e114f6 0x298c27388ed0bb2))) (q (q (w 0x11c423a83150946 0xf3c1e6860d0bea 0x1c6414784210996 0x1ca4334840a8143) (w 0x20b426c40b383da 0x102e05987d0879f 0x4ec7128a870909 0x1c7c38987290cd2)) (q (w 0x17641f087ba8fa3 0x102c3e98cd709ce 0x2841e7871f0e26 0x1c6414785f508b2) (w 0xf3a050c4a30c1a 0x17643e884e714c6 0xf3422c80a1087e 0xa3c2fa84210996)))) (q (q (q (w 0x286251860d0e32 0x2cc3e3813101cd 0x3a8426c40b38e3e 0x3452059c0b30817) (w 0x1bb466b84e71346 0x1bb62fa8d95067e 0x17640cc8b7f09cd 0x2cc3e986ed087e)) (q (w 0x2846ca833f0686 0x17d422c83150946 0x204c38c828f0c1a 0xa3c238860d098a) (w 0x2cfc2ee40a18e32 0x14d44898199059e 0x2ce2fa88b10b36 0x39e6c580e70f7d))) (q (q (w 0x116405987d1079d 0x1c7c20540b38bea 0x11640598d9501ce 0x132c1e388130bea) (w 0xa3c30684210946 0x11c426280a10e32 0x2863068719051e 0x2ce4f682b9144d)) (q (w 0x1fba073ca030e41 0x29ec178428f8142 0x102e55587be879f 0x1fa4262c12f166d) (w 0x36aa306c7b50f9a 0x190431346ed8d72 0x1dac313c9271032 0x6943c347198e26))))))))) (q (q (q (q (q (q (q (q (w 0x16746ba47878f26 0x1eee4e387c28f6b 0x1f463ff8aeb1039 0x207a416c1bd1761) (w 0x128c1f689a90fa2 0x1f465c18e3687db 0x2652423c46307e9 0x132242dc1bf0212)) (q (w 0x26bc2cf8625179e 0x1ffa43dc3ed09ce 0x139c05987d18fa2 0x26bc050887b0fde) (w 0x1caa059c3ed09ce 0xa3c5e384c91bea 0xfb427389af0b3e 0x44155472b8166))) (q (q (w 0x151c27d86351c56 0x28941f089cd0a86 0x233c22c862d1746 0x237436886630e62) (w 0x1de43bd8b031392 0x361c5508a010cd6 0x1ffc40b88150fba 0x1f4c2e089a9103e)) (q (w 0x1f7465d87a68a87 0x16ec12887ff0a8f 0x128c2a1863b006e 0x13241e686250142) (w 0x1cac1f684e7135e 0xf3c5938e7e8a87 0x2f1c2a182b91382 0x139c26680b3051e)))) (q (q (q (w 0xa3a059c81307da 0x133405983ed865e 0x150e61a87a68167 0x1c43ee472b8fba) (w 0x1c63ff881d1032 0x265243dc99313d9 0x2c640da889f8896 0x205c493854c9167)) (q (w 0x6c452d48c7903e 0x6f428c48c98b4a 0x299a0dec5a506fe 0x20643ee87a7159a) (w 0x234622c84750ffe 0x2702376c6ed12f5 0x203a469c2b9079e 0x128c07386fd1576))) (q (q (w 0x2843f7832f0166 0xf1c47540b3899a 0xcbc50940e7879a 0x132420d84271632) (w 0xa3c05984cd01ce 0x106c2108a248dfb 0x235c35384c891af 0x239e05980910c4a)) (q (w 0x198c51087df05c5 0x2e7465447df8ef2 0x1e8650f87df0f42 0x20143ed84ef12e1) (w 0x1e863bc86630f42 0x106c21385dd052e 0x239c01b86a70992 0x189437e84a30fa6))))) (q (q (q (q (w 0xcbc05980911972 0x33e2353c28f099a 0x59c19483330ab2 0x333c0b581208fbf) (w 0x285c0cc8db5005e 0x175c2b2820903fe 0x20f20b5c2b3144a 0xb8c6088d9b0b62)) (q (w 0x5ac5c184590fa6 0xa5c3d087790cc6 0x18f43ef84a30fa6 0xf1c3ff8cb90fba) (w 0x133446b84c9079a 0x2cc0488625051e 0x1eea0b5c6fd0d4e 0x1bf4251816b006e))) (q (q (w 0x5ae266828f065e 0x158c10489b71de1 0xf341e387df0d4f 0x189426688d70992) (w 0x1e8615c80b30122 0x106e20d84271631 0x1e843ddc44b05e1 0x24420d8a271632)) (q (w 0x1bf40b582b90166 0x974603416b851e 0x78c3ff88191b0e 0x187c2e885650dfb) (w 0x1f9a3d0c9a9144a 0x1e823efc83d034a 0x1f4c4d484a311a2 0x28942e8861e8f43)))) (q (q (q (w 0x5ac52a87a08ba3 0xa3c07383c7079a 0x189404888d70992 0x1e8626683ed0166) (w 0x132458284270c3d 0x207a468c0e7084f 0x19ee25189a90cf6 0xf345a08edf0515)) (q (w 0x2d84582843f1d2e 0x1894468867b0c76 0x2cc0b587a10fde 0x1bf43e9428b8142) (w 0xf341e380e70ac6 0x26a43f7828b084e 0x2cc048816b0142 0x13341f687a10c76))) (q (q (w 0x42414485648143 0xa2677885d116ca 0x234c2ac81671335 0x1894266863d0512) (w 0x106c26483c7079a 0x2cc0b580910142 0x24431d86a68123 0x106c26483cd078e)) (q (w 0x24605080b3051e 0x105a050c825006d 0xe3423188f101da 0x272450089ef1d0e) (w 0x204c40e87bf025e 0x128c47985c1085a 0x59e66488a48167 0xa3a059c0b30fb9)))))) (q (q (q (q (q (w 0x2ce04880b30676 0x2cc0b5c331051d 0x11643e140b38122 0x17d425182898c3e) (w 0x3b8a059c0910166 0x10fc45b428b8b36 0xa3c19880b287db 0x142c57a40b38122)) (q (w 0x2cc31e887b09ce 0xc344324417851e 0x20643d38a6d04ba 0x109e47987ff103a) (w 0x22ca264c4e710f5 0x132419a8c2d0c66 0x2cc1478091082e 0x5ec3c58daa882f))) (q (q (w 0x13263e987ff1032 0x39c69784270fa5 0x106c15c84a30996 0x2cc147841714aa) (w 0x39e048828f0676 0x132c1e683c70d4d 0xcec31d80b30836 0x24420b828f01ce)) (q (w 0x1a62073c09102d6 0x17d415c8b19079e 0x24405980e7051e 0x2ce638881c8123) (w 0x358a073c01f1ac1 0x1674248416b8c76 0xf3e6c382e8851f 0x66213fc27f0b1d)))) (q (q (q (w 0x17dc30f44178c5e 0x109e01081c68837 0x12466248bc50495 0x207c40983eb0815) (w 0x21846cc44cb9022 0x21f45e5450b82f6 0x38822c7c32d0ab3 0x335c29d45d18336)) (q (w 0x18be2ce86548c4b 0x1ba200fc01f0045 0x872011c46508d2 0x8761ac8dab04a2) (w 0x35a232accc50c3d 0x128c4bd42af855e 0x1a9e096817c8cf7 0xc3a37ec0e50cbd))) (q (q (w 0x167c5db430f89a6 0x1f0e0a48d4e8f43 0x209600180070219 0x219620780c10dbd) (w 0x278a43dc1cb0479 0x5941e948b38b3a 0x22de0f68a1c82cb 0x3b0a468c64b0edd)) (q (w 0xadc6a848d38126 0x52c0668c6691cf 0x23ce2d2851891e3 0xbcc17881b91385) (w 0x24562f1880e921b 0x101c1a8816f0939 0x67e15c84e7033e 0x24764d18b3b0d31))))) (q (q (q (q (w 0x2e02492cb050c41 0x4bc45d493f8e1e 0xfac24448bb8276 0x250e68181988913) (w 0x256e2db81dd0b75 0x15f24b5c2750fa5 0xf1c1d849719dde 0x260e646819892fb)) (q (w 0xba2277ca1f09dd 0x331c30d49878546 0x26562948a3a8c37 0x1fba4d1c57f1ca9) (w 0x3a3c0cc49a98672 0x27ee51f8601146a 0x25e43fa88d50fb1 0x27f6770890892f3))) (q (q (w 0x1ae035850b0fe5 0x1de43988e6f09ed 0x1de2285c81b09ba 0x142a3f9c5cb0eaa) (w 0x146c36188170672 0x2e140cc88150c42 0x187c2fa84e9164e 0x172a285cee113f6)) (q (w 0x1de43aa82a31552 0x142e770850b0fba 0x1dca361c8bf0975 0xce40cc8535133e) (w 0x180428587ef0c62 0x187c40d87ff1dc2 0x205434c881b09ba 0x1b0c4be450b93f6)))) (q (q (q (w 0x15fc2af80670e9e 0x142c40b89530b36 0x88414581988d87 0x15fc4a986c30c02) (w 0x13a2145c50b102e 0xa2e4fd828b0d32 0x13d2285c1ad10ed 0x2e0c3ff460186de)) (q (w 0x204c34a87ee8d87 0x1f7407b89ee8d2b 0x25f61a1881e8e9f 0x2a124cfcc311211) (w 0x7ec76044ad895a 0x18ec360824c93f7 0x237e31d88de93ff 0x1f4a501c9630331))) (q (q (w 0x1b6c1ab4a1783ee 0x10f6387843c9473 0x207c32089270e0d 0x3b8444c4a3b9032) (w 0x296e44e87d2947f 0x177252ecc051401 0x2af2533c2d7059e 0x1882538c63b03f6)) (q (w 0x1362542c2f31656 0x199c51f4a878952 0x10a621480e0951b 0x1c1a547c03708f5) (w 0x1784383c56b0c82 0x92c2138248953b 0x2a865858698884f 0xb02095c12b1725))))))) (q (q (q (q (q (q (w 0xe9c47540d381a6 0x8144a942c18b0a 0x2aa616e8e20954f 0x2c32181c30310f1) (w 0x3cfa555cdef171e 0x1b7a556c2b318ee 0x293405e840d009e 0x3438b8e87172a)) (q (w 0x27bc44c866702fa 0x29364e4838d025a 0x13400681e91259 0x199c4f7817d063a) (w 0x2aee50086c91132 0x1ba622d845d0dd1 0x20a2560c5e3141d 0xd641ab826104ca))) (q (q (w 0xf5c1ed88e09053 0x2b362728918958f 0x332412780930529 0x2b7677089ee95b3) (w 0x1fb2570cee11401 0x1fe2579c7fb05fe 0x287257dc8330276 0x97411e4a1d8546)) (q (w 0x14f629e835e847b 0x5e2581c2751791 0xa2a0bcca6f025a 0x1a046be4b0796d6) (w 0x18a420a85ee8d03 0x17be335876b0eda 0xc6a01cc0390159 0x37b47424b1182ee)))) (q (q (q (w 0x263c58889ef1442 0xd4c77086390cd2 0x52c3b48c669623 0x3a45044769800e) (w 0xc601881209633 0x222a58fce5b1c69 0x8142d1824b03aa 0x2ca658f8198964b)) (q (w 0x28e09080a3023d 0x1e0c04183a71635 0x38c7a289088f07 0xae443e8331010a) (w 0x2aba595c2ad1c52 0x131a557cb2b1dc2 0x2e4429d8367072e 0x3122263c2ad0572))) (q (q (w 0x2cc615689db1be6 0x2a3a3f9c4dd0fe5 0x21f41e44a8f888a 0x270c19080e68793) (w 0xcec11440e78c76 0xcec0c540ab8156 0x30a2055c2830156 0x18ec19882910c62)) (q (w 0xd9468681e10156 0x2e4461683970c3a 0x6417582b9072e 0xab44e1810101ce) (w 0x357429c8c2c8157 0xd9c055861f0c42 0x1ad440840ab855a 0x204c40d8817102a))))) (q (q (q (q (w 0xa0e57087530453 0x173c21d836f10c9 0x1d4c38683b9011a 0x272448489ef0e82) (w 0xcc47708ae10ef2 0x205c40f8cc309ba 0x11fc72f881b102a 0x40400580e3052e)) (q (w 0x135415c89c30212 0x1352148c9c30212 0x2cd64e186b58212 0x1c3433b80c10871) (w 0x330c5058779011a 0x397c752890913de 0xa443118b3508fe 0x40400580e3062a))) (q (q (w 0x10e2148c9c30212 0x27bc386808d088e 0x190c50587791212 0x1f543c1866c888f) (w 0x294190833b03ba 0x20642ff864d0c3a 0x27ac4d1819906d6 0x330c223881f18ae)) (q (w 0xc5423f8e5f1036 0x343400580e3055a 0x404055863b0032 0x270c15c810909d2) (w 0x270c08484d50522 0x208c24087ac8033 0x118422340ab905e 0x1f4a148c7ab1042)))) (q (q (q (w 0x3aea00cc0e70032 0x1ae444a40e79d66 0x116454b444786b2 0x206c2e585e10c3e) (w 0x1ad43e187790eaa 0x14a40ff83391e8a 0x14c426d84eb0332 0x18ec00c85191c8a)) (q (w 0xbac15682b9052e 0x187a00cc9c3004e 0x102669d84090832 0x49c0718f4513dd) (w 0xadc15684090936 0x40408480e70572 0x2b7220cc0191386 0x126c09384190b1e))) (q (q (w 0xadc15c80e70812 0x40408480e3055a 0x18da073c0191386 0x126c24e89690aa6) (w 0x10643198eba8833 0xc8c47e44198646 0xae431e80e70832 0x640848101056e)) (q (w 0x33f421c40e79386 0x10663bc870d1392 0x4d4543865f0dd1 0xa461488834826b) (w 0x2a1c02383d50269 0x226439289ef0522 0x11e7708909011a 0x215441c8ee90c2d)))))) (q (q (q (q (q (w 0x3b843bc870d008e 0x1de43aa8228808f 0x2341ea8d1c826b 0x206466188131022) (w 0x1c341418a551212 0x2ae77080ab0ef2 0xc5419c80471021 0x40400580e30572)) (q (w 0x14c415681990212 0x2c0558a751c8a 0x9c00c80e70202 0x38c17589c30212) (w 0x4d2013c2970572 0x1f4c445863d0b4a 0xbac14b8ee1004e 0x644e181091a1a))) (q (q (w 0x91a00cc2b901ce 0xfa013c6c10642 0x2ae19880479e8a 0x9c15c858f0fa6) (w 0xbac4e18d0d0032 0x97440c4019855a 0x39e77087ff0ee6 0x1e4a09ac1931d9d)) (q (w 0x22c3ca87990fe6 0x3654770828713fa 0xe642c585be8507 0xa0c3e9429183c2) (w 0x18742f0829104ea 0x4d40cc8535164e 0x38c15682b9052e 0x80c598413585d6)))) (q (q (q (w 0xa462ce8c1a8507 0xbac15c84eb026a 0xeac5b58b0c826b 0x254c2bf8b1b09d2) (w 0x6415c81350412 0x2c14585810c826b 0x62c5e1899e8733 0x12063e98ee101c6)) (q (w 0x4142048cd91391 0x3b8419183370902 0x1dc22c8aab0792 0x18f42da85350332) (w 0x14cc1cc8369151e 0x6400182eb0506 0xae409a8b91056e 0x126c1144077855a))) (q (q (w 0x2b844f78753024e 0x3b84071810d006e 0x1e6461287928453 0x22c11680a90f2a) (w 0x2b844848753010a 0x414021818b1dc2 0x14d429980e30452 0x13a454c83c90fa6)) (q (w 0x39ec5ef861f0bc2 0x1dc30f8d3b1d66 0x7f400182b7052e 0xf245c885350332) (w 0xae415681351556 0x1de17580190506 0x4d641a8c251061 0x4bc3e58c250f8d))))) (q (q (q (q (w 0x4bc4174135826a 0x27bc3a981350f8a 0x1ffa09acee115c2 0x9c0fecee10ee6) (w 0x80c1238251055a 0x1f4a114c2eb0032 0xbac1568b2b004e 0x91c0ee84c6804f)) (q (w 0xae45c88aaf11f2 0x80c03b82eb055a 0x15411442838032 0x18741cc8c0d0c62) (w 0xadc15c81dd0c42 0xa0c00c8ecf0006 0xbac07189b90fa6 0x1f4c00c82031dc2))) (q (q (w 0x193401f4027804e 0x8a62208a5880ab 0x18ec1c0844d0a31 0x1a244888c3e8507) (w 0x207c0bd8927007e 0xaa21e4cf451032 0x3b3c73d84cd0452 0x2c6c31e85a70a62)) (q (w 0xe5c1e383cd151e 0x187c30e83990842 0x432114c003181a 0x34ea154c03709a6) (w 0xe6451a861f1d9e 0xdf456a849b0b4e 0xaa600182a90c7a 0x6641168a0500d1)))) (q (q (q (w 0x38c1d785a7146a 0x8a41548f450c7a 0x9c11983230642 0xadc156801900ee) (w 0x187c6ae83690572 0x64c055835080d3 0x1a4519837d898e 0x1a61568077004e)) (q (w 0x169c1b583ab1635 0x17fc3188a350a72 0xae431e80691d9e 0x9c11980770032) (w 0x1a6310861f0642 0x28d427485610269 0x17841988ecf0c62 0x13ac141837c826b))) (q (q (w 0x18ec09a800305d6 0x8a4154861f00d2 0xc8c15b82ad0466 0x38c00c80270642) (w 0xa0e03b82970572 0x1e1461888b90149 0x89c116818b13ca 0x13a451a8199065a)) (q (w 0x35741b382831826 0x18ec01b81351e8a 0x38c14b861f00d2 0xc8c19082290552) (w 0x6403b80270466 0x1a615c82b7055a 0x4d63e489bb1065 0x4d43ff825d11c5)))))))) (q (q (q (q (q (q (w 0x3d14034845901c6 0xc8411482a918de 0x1dc01382330646 0xab415c82b70032) (w 0x2ae03b80270156 0x2ac1988ee10a09 0xaa4071806908b2 0x8cc19183210452)) (q (w 0xab400c8077004e 0x39a00cc2b9056e 0x1dc0138019065e 0x204c12e84468033) (w 0x9e40c881f0ffe 0x1a631d82091825 0x33b41798d6d1911 0x6415682b90332))) (q (q (w 0x2ae2f2892e80ef 0x269209acf450f1d 0xab431d819904e2 0x32e419683210f1e) (w 0x81447b42098662 0xcc403b82088453 0xcac6f04209865a 0xe404286aa8507)) (q (w 0xd946a9808303c6 0x11ec08688250312 0x187422285f7065e 0x7640ea8b910c42) (w 0x14f43e98bcb032a 0xbc4071819b14d2 0xbbc1968283006e 0x1e3a01cc3310412)))) (q (q (q (w 0xe414183311972 0xe610482ef065a 0x20e31d8ad10121 0x1d2a086c6490e45) (w 0x6264d785d90916 0x8260cc82710a15 0x1f02154c343067e 0xb3c69742ad949a)) (q (w 0xac437f87ca856f 0x38c0bd437d852e 0x1a34334837d05e2 0x13644f4872907d6) (w 0xab609d82ad08be 0xab21bec2b105e1 0x207465c833d056e 0x32e429742ad8552))) (q (q (w 0x1f4c10482ad0552 0xaa4104847f0b26 0xab601c87ef0fa6 0x258a15bc0390fdd) (w 0x1f5c44c43af8c76 0xaa465c8085079b 0x37042dd42a9875e 0xab415482b68813)) (q (w 0x8bc74542a98fa6 0x226c2dd8f44855b 0x9ac31d8343045e 0x258c04286a6856f) (w 0xd043df87ef0c76 0x257215bc2b70072 0x1efa223c27704f2 0x376c341871f15be))))) (q (q (q (q (w 0x37c44f7447b88be 0x120423d881e8903 0xcf401c881d1972 0x11ee68280e3067e) (w 0x26fc40f8ea702b5 0x187c08b8ea50902 0x3414071803908f6 0x45e16b833d067e)) (q (w 0x20e441a8b2d1179 0x187c40e82a91972 0x11140828b7114ce 0x45c21684d30896) (w 0x8cc19f833d05ae 0x111c1af41179a0a 0xadc1044117822e 0x3a8c0234117822e))) (q (q (w 0x45c0cc87d30c76 0x365402a8818808f 0x11e08b87d3008e 0x1f4c01f864312f9) (w 0xbc2023c047022e 0xfa02ac0e31df6 0x11c08b87d31e66 0x56e08b878e808f)) (q (w 0x8267998d951d49 0xcfc7a2415b82b6 0xa02023c15b008e 0x357c693415b8952) (w 0x314a154c5a511b2 0x16941c08003182a 0x333451d42b78376 0x178416981990686)))) (q (q (q (w 0xbcc1788d15035a 0x2140bc44478092 0x38c14b82eb048e 0xbbc54e8d1082f3) (w 0x884666881702f2 0xd0c1a0881f0f7e 0x1fbc223804904d6 0x3abc68841799032)) (q (w 0x11ee0bc8049035a 0xb4c30e83970c49 0xbbc13886c10caa 0x27c41a742d38092) (w 0x17641f0877c8903 0x1a642fa881108b2 0x33342738481123a 0xd7c35288f50d0e))) (q (q (w 0x1240bc847b05a6 0x223a0bcc44701c6 0x26aa169c199035a 0x1e3a223c6850d92) (w 0x1220bccea102f2 0x18fc40e447b9972 0x82401f40498092 0x225201fc1790fa6)) (q (w 0x27ba240c6050b8a 0x33cc01f405580aa 0x11c3c7403f82f2 0xcc401fc03f022e) (w 0xbba09ac135022f 0x4d419680770506 0xfc01c811708f6 0x4d62838a46822f)))))) (q (q (q (q (q (w 0x5e6177801905e5 0x3c8c40882090831 0x31dc4e08a7b0882 0xbc40718d590c76) (w 0x21fc22c8d9500ee 0xfc08b832d02f2 0x1dc01c863c80ef 0xfc1968559007e)) (q (w 0xcc440f8049022e 0xe601f8039007e 0x33cc53a81931451 0x1064408403f8572) (w 0x29ec2208cd51e46 0xbc429a8b2701c6 0x1b446e4881d1aaa 0xfc0cc8ee10cd6))) (q (q (w 0xae463b89c1155a 0x18f401c87ff0222 0x1e340cf80a88093 0x1f5453f805900ce) (w 0x75c071814d1336 0xbc44298009080e 0x1e9c5088d2f15ea 0x1ffc01f81990092)) (q (w 0x31dc3e98aad02ba 0x18f452a8cf314ea 0xfe15c80391dc2 0x239a024c0211dfd) (w 0x36fc4e040598442 0x1c47380cd00b2 0x15942d340599de2 0x204c6aa8f2280ef)))) (q (q (q (w 0x207c0bd8685095a 0x3a0c0938ee10f7e 0x65c19c82b9066e 0x712054c0e30072) (w 0xb5c47a8c5d1a36 0x24ac26440cd832a 0x91403b41179dc2 0xd4408b85db0c62)) (q (w 0x38c01c814500ca 0x18f4066803f0152 0x3bc419281270572 0x1de31e80590012) (w 0x244fb82030b4d 0xfc02c80771336 0x6d457a403f8c7a 0xae4066803f0332))) (q (q (w 0x355431e8ef10152 0x20143f9880a807f 0x1ed203bcee1100e 0x117c3b140a984ea) (w 0x45e22f84d8819b 0x5e20a2c5351895 0xdec1ce415d8366 0x17ec1fe85dc833f)) (q (w 0xa0e6b580368367 0x1762023c0471dc1 0x3654145439d8bea 0x62604181888517) (w 0x2b7a104c2091dc1 0x16746bb44078c86 0x11ee25f89648883 0x36aa187c005061d))))) (q (q (q (w 0x169441644ad8c9e 0x13262cd8df8898f 0x2ef2052c0470149 0x192401d44cd8b4a) (w 0x14161b2875e8077 0x1b3229ec00711e1 0x8bc11445538c96 0x15661d388aa8453)) (q (w 0x235a106c4750419 0x1904376456586ce 0x12462cf84908b1f 0x2c1a2c9c6450d01) (w 0x3d1439045a59b2a 0x16e1b3805a8b4f 0x19922dac59f1a01 0x193c10e45ff86a6))) (w 0x16c632885b0843b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(12,1121499123834839191),(15,8929224050653896237191),(17,224306345377817),(19,76171182054767299065184303),(24,7969898747490334834823),(27,14966702233),(28,1581239),(29,9150621010532305518713),(30,4888650044064419849602861156663430),(31,133605562474679),(35,14966775937),(36,1094477526070321287),(42,100613904359450),(44,1094506113641406611),(45,72845750544066088493457553),(52,76171182131347190804078731),(53,1288149352678916118),(54,58034933280043013631991944),(55,1135026965348057115),(56,1117024661869609007),(58,8120705079),(59,73148646198845036336513074),(64,544755278406032920444406988938),(65,133605629862103),(67,28110181767801028426719238),(72,133605495619799),(76,11678122127),(77,8929066404873044705419),(80,9335137998014812201105),(81,7969682573058819367055),(82,122607827943471),(84,132506654728361),(85,2454461274771610029127131088437254),(88,792719855811936392),(89,138555110080629),(90,34759827421229969580310534),(91,9150621010532305518720),(98,65289816489413132611166344),(100,1878134643665625147),(102,13872496542763753201751),(103,133605830647955),(104,8966104026351018393747),(105,1089987120515678387),(107,4612104892778641981480),(110,8855491099955487432747),(115,16107700271),(125,1927641255895326746),(134,544999332760977464),(137,9150639005139001606187),(138,157242377297934),(139,1585337445699518551),(140,134702188298408),(148,119859250946183),(149,4169342502611422765062),(154,1080992017096958119),(158,74962256289212361784475776),(160,589330187723265483283046154375),(162,1121528810178994345),(167,8486502191235264340118),(169,842270998598467723),(170,3383607),(173,576529477887778875),(174,1121499123834757255),(175,71937727887666724293689483),(176,981886983817895994),(177,1094498968694833299),(178,8707854107422428995739),(179,601710797078850408706309668998),(181,1004398935782244491),(182,282266651374322594358569009170),(184,73148498426729119549341864),(185,14832279698),(188,136901748514982),(196,1099011914909606109),(200,222104838832168),(206,11437526291494759424041),(207,8560262145931733958791),(208,13208413748962376736809),(209,1085463728873414795),(217,1139544311086096562),(222,1040455773166362759),(230,891425031574052344718489616454),(249,67963150245879735727764341935806201900),(254,1572912),(260,1974401),(262,75263565325826098019377288),(263,905332936777318548),(268,703177750891791868246561628186),(270,1441278886633414721),(271,98967926169768),(273,71937580309209434941431950),(274,130304208887976),(276,1058470169796796589),(286,11142342363015744405542),(290,1139544308938367151),(307,1094498968694874259),(318,14564253847),(319,9187564047073665360045),(320,576511335945920571),(321,1040454121751462041),(324,136905573793884),(325,139104932995288),(326,837769592356388891),(327,9187564043226314383574),(328,1121528813870399654),(329,8634112159971199967296),(340,4685776416824698670783515229126811),(341,34456525915544701768908806),(342,130853696282768),(343,118209782390931),(347,69823804974938738677637293),(352,9335110967619747274927),(357,1071953479478657070),(361,589330187723301519778324537516),(385,4722911482202137485337),(391,1035948325248360595),(426,1441220604597829680),(430,8634076146574324023435),(433,7505115550093248009750285254524978),(443,103375185313602399407587400),(446,133602945179798),(448,8781690634858845749382),(456,128108541304966),(460,9187455941986816770182),(462,1139547611231699154),(466,3911052058430999183366),(471,122607291965582),(473,106114214764689),(476,1630361895557636173),(480,16979919005),(482,16643727447),(484,623994323982908978705278910486),(486,70374851567630),(487,93700237342093039540494358),(497,1121523315305513164),(502,76473745663671322218782898),(503,93696215596106098189680687),(506,34457559077345613054541842),(507,8671014676765061988487),(515,193522435817501),(516,596759038545220528325115895981),(517,1558331241366511698),(521,12214804545),(523,75264598474125007253766312),(524,67103463356140921245327382),(525,136905506881749),(526,4722659243236857823270),(527,623997044361407791257596911796),(530,981886983817609243),(531,71939572589096243238879400),(532,995394484165582994),(533,114856808354507320143347802),(542,1932092074401251350),(544,132506654875817),(547,157792402112562),(567,119311441690777),(571,9187519004481060266153),(573,9335169527061702992077),(576,940939006552489657315124273203),(577,71031291808897980798419078),(580,12765664862997775466522),(582,9335174016363987919017),(583,73450766923757856256327884),(584,72846377850447738093035690),(587,824251650810200202),(588,75264524673637914204618926),(598,175929444278319),(600,76473450493254742402875596),(602,3173164278885084381190),(604,37480131907821365445066780),(605,139103053766856),(610,1288079524898250777),(611,1040428282691068039),(612,1085496717511073962),(613,12766281925974237085811),(614,1044962122311000233),(615,8966117539351138853014),(631,1116998272919207993),(638,14631256091),(640,138554573144173),(641,5111761502067953406028900836171802),(642,999917328266371207),(644,1085498365838975152),(645,1004403334030155945),(647,9298276008122253246514),(655,1089973376687399081),(656,940872213068905544127873450024),(663,136349643440220),(670,8634076146022420242579),(671,74962256325246109491724454),(673,83571474096142),(675,100065759207472),(676,91277847430033874484510734),(681,1441218405574451217),(684,76473229078273864857125019),(690,1035949974918717653),(698,37783101318056363772248104),(699,1666430276203339874),(701,33853944816841031007174696),(708,8781708637711677890730),(711,4612194984015327404079),(713,37783174906860530037088278),(714,9335151511563212128460),(715,963856092365529116),(716,911200040096166672033479721008),(722,1139547611097555148),(723,1711506412973932636),(728,544997683224911928),(730,8892384588107202551974),(732,1035937327380496551),(740,921139219441970303187357958226),(744,891425033308082321392344514600),(757,8120705049),(759,112434824153659314663161908),(760,38690201565196648218157144),(761,921139219441970303187357696050),(767,4169450606597081858095),(768,13208337187768711700553),(769,1121531011081502901),(771,128103306305670),(774,86447346507247450219020379),(775,576496490122526745),(779,12618090910408166268950),(781,75264635318068610969821394),(787,14020606488581078155356),(791,1121528813870129327),(794,4722830383870988599310),(796,3539072),(809,213856219643910),(810,1121515066753458342),(811,216055242899462),(812,218254266155014),(813,213308745809960),(814,222652312666118),(815,224851335921670),(816,224853617901608),(817,3449143),(819,3514655),(820,3547451),(821,3383424),(823,981890282352779328),(824,6235706646178032672913),(825,73448995856160250357997706),(826,9335052420824926757018),(829,1711489362825191531),(830,414381199000559658),(831,3514653),(833,3383583),(837,136905573982361),(838,3547423),(839,10134487054),(840,36270136028414079079350296),(841,220455571390504),(842,981886981938839634),(843,3187043),(844,139104933011672),(846,162179173138438),(847,3186987),(850,127005875372207),(851,157234122432526),(852,157240632500238),(854,3547439),(855,3186995),(859,3210026233591258021926),(862,3547447),(864,106114953126063),(865,136352328237113),(867,3383611),(868,3416379),(871,8389353560),(877,3547457),(878,3187015),(879,3099395317538511470598),(880,3219787),(881,218258695880776),(882,3252563),(883,222656742391880),(884,224306345467980),(885,3285323),(888,4612194984013515415599),(889,3285329),(891,3318099),(894,1841985993033465862),(896,3187027),(897,100617461899411),(899,68727262290027),(901,3383639),(902,3449175),(903,3514711),(905,3383643),(906,1292666692107460667),(907,3514715),(908,12803121379716247748700),(909,75264635376620353927921863),(910,126455515504777),(914,3514721),(915,869293695874465952),(917,100065759723534),(920,3449191),(921,3481959),(927,3383659),(928,3416427),(929,3481963),(932,37480832969660159670714408),(933,9003105606939157643476),(935,100064148774938),(936,139104060407989),(937,3416435),(938,3449203),(941,3506241),(946,999917328870465671),(947,7261360160768925175141195842125895),(948,8634076146022420430995),(950,70377133670492),(951,8590467128),(953,8590467120),(954,132507124498537),(955,576509136654090295),(956,3440768),(957,3473536),(959,238052857880624),(960,1135024762164027481),(963,8486322008206566809616),(965,2629919),(971,138554573168781),(973,1094495120471548039),(974,1044962122311065775),(975,534848131166699065170480726152),(976,1085463729074946190),(977,1441214007528063023),(980,117659959230487),(985,9150566928850178768986),(986,132506654736553),(989,1004420928565076146),(993,8080516178031825715357),(1000,16644571318),(1002,576496489585623057),(1007,8855473083357954695207),(1016,1117010367815032890),(1024,8892402596457726746766),(1043,65289927079803932852248712),(1044,14316114623456235495441),(1045,72846562074686396581355654),(1055,1053912685508706351),(1059,299615947176828843780154654738),(1062,12885827631),(1068,1094495120471548102),(1069,8966158069546815512711),(1070,8781492448434473517195),(1071,157788509052976),(1072,157236270161942),(1073,10552654622728702066710),(1074,28110587807869520008265734),(1075,4722659247634904170513),(1076,3449209),(1077,3088705),(1078,1094503917571219657),(1079,8781690611216795689130),(1080,1414189110826254383),(1081,1035947773545725979),(1082,14631010397),(1083,1004403334030155942),(1084,576527280542253112),(1085,11142090152090762821673),(1086,1121529364297031849),(1087,1121529912374952103),(1088,3099395317540793450536),(1089,4722884455657577693222),(1090,8389558363),(1091,544999334170386520),(1092,74962256325246109491986630),(1094,11142297321521979711530),(1095,71939720181063231424790694),(1096,100617059221639),(1097,100617059246215),(1099,66524816007216),(1100,3506304),(1101,2351232),(1102,7583834159),(1103,73450471757835527735664806),(1104,157236270161934),(1105,11142315338119512449038),(1106,1094477525801844870),(1107,11437526296992653131814),(1108,109962371203209),(1110,157233853964302),(1111,2629947),(1112,139104396075240),(1113,136905372786864),(1114,136904768675993),(1115,4722848400468722704410),(1117,864759304283488283),(1119,1121530463808848073),(1120,2892097),(1121,120407060603014),(1122,1396163716999209010),(1123,13356577748428912345130),(1124,1121523314097250473),(1125,707150362641645626),(1126,102814874558598),(1127,3481903),(1128,8120705080),(1129,8781492448434943303819),(1130,4722830383871055749134),(1133,9335052420824927125704),(1134,3416445),(1135,8966176092743834116266),(1136,213310893555784),(1137,50583440990256),(1138,842269349062525062),(1140,8781708627814328426662),(1141,1062978718233223343),(1142,1139547611231699122),(1143,1094504467595583658),(1145,1040455772025512102),(1148,1040432130981970062),(1149,13208413754460270542886),(1150,599233709365912283561411625098),(1151,116560246309013),(1152,66196252509633430609363084),(1153,131954348728473),(1154,100617260572810),(1155,1035930179346415643),(1156,8590114830),(1157,16644964481),(1158,842273747377504394),(1159,1085498366912831664),(1160,3481969),(1161,130857655943341),(1162,9298023770806375309376),(1163,16106659887),(1164,8670987650769452613770),(1165,19646963250823611354791942),(1167,9335137998015013798062),(1168,8486484158686758821927),(1169,4722911480553876947000),(1170,136904768676044),(1171,131957099831405),(1172,4722659249284373151770),(1173,16040878255),(1174,1918659564040838266886),(1175,32340684347767820887670790),(1176,11142315338119445266446),(1177,109412029908191688335450154),(1178,9150639008432972570679),(1179,5792966772361025167496),(1180,12987642871351694524544),(1181,13651153631026661179442),(1182,71939720181062681064751242),(1183,15827824379233628250182),(1184,4722659249284238884890),(1185,1139543212849266856),(1186,13208332681418425950255),(1187,3121467),(1188,209460924923930),(1189,1071985919098314891),(1190,1071985919098216587),(1191,1179761),(1192,16175054894),(1193,1139543212648317098),(1194,111834973357709642949214290),(1195,1071952929722843179),(1196,1071952928111419431),(1197,132507124990121),(1198,1966224),(1199,8191340775256492564627),(1200,8191345281055680061587),(1201,130853629173902),(1203,1414193508872806426),(1205,132503030800430),(1206,977391631870533798),(1207,70372704010282),(1208,307042983687456023622700843014),(1209,601710798259604159010306146443),(1210,138546586230899),(1211,905332938320978086),(1212,6125867125761287662362824324538382),(1213,1711436585461702748),(1215,1085496717980688557),(1216,1094495120404332698),(1217,8892389088408227872910),(1218,35364179619045444489150503),(1219,11437499272096353927190),(1220,136903694131305),(1221,12953321521),(1222,1080995317913796655),(1223,17833685210871661313736710),(1224,138555110105300),(1225,16645005533),(1226,75264524673637914204881096),(1227,16712106089),(1228,13208990287230585815078),(1230,8486484144393913065499),(1232,139104060383445),(1235,1121530462131003561),(1236,16979959866),(1238,9335110969269954388122),(1239,133605831188693),(1240,8966135555399117086874),(1241,1121530462063894697),(1242,999917328870744214),(1243,118209782145162),(1246,999919527894032538),(1247,1288131758479573079),(1248,1094498968359362743),(1250,73448995856160252103032966),(1251,16644243545),(1252,8590688344),(1253,576511335945879578),(1254,68725584314442),(1255,1099011915513651410),(1256,8634076146574324023500),(1257,15906275496),(1258,175930249584696),(1259,157234122432534),(1260,7505387856700126030729720984199195),(1261,1085468127255675049),(1262,8892402629997260972201),(1263,13356005721448725102666),(1264,9298212957725321977899),(1265,1121528814340202672),(1266,60452784991338113027678348),(1267,1558314196654440474),(1270,1099011914909311159),(1271,8590147606),(1273,1117012566838542363),(1274,61057026490673648194666635),(1276,106115422888111),(1277,8781708621217057087630),(1279,8228117150570334437518),(1280,3408000),(1281,1071955679106105486),(1283,576509136654090262),(1284,70374851567638),(1286,69521204589670402100478086),(1287,576529479565672540),(1288,100616656593031),(1289,138555109671094),(1290,9187564043219535364161),(1291,102815948431406),(1292,56221766037669437796352171),(1293,70372704010266),(1294,4722884429266077171738),(1295,1116992773347090489),(1296,576491542320398358),(1297,999917878962176135),(1298,8486502191785355919560),(1299,623996742240588306150480822446),(1300,1035928531555958952),(1301,132506923163821),(1302,157236001693722),(1303,13208413754460270772294),(1304,14161469587),(1305,15772475614),(1306,136904701575337),(1307,1121529913046130869),(1308,238052857880632),(1310,9187577560622870315190),(1311,3506368),(1312,1139547611231781084),(1313,119859250724886),(1314,75264598393051414915244183),(1316,102815881297948),(1317,1121529911972389045),(1318,576511335945691165),(1319,8670969634721743126733),(1320,9298276039463033012434),(1321,8191322758107928641671),(1322,16175161566),(1323,1121528814004240556),(1324,8191340772507713495179),(1325,11677868097),(1326,576524531696025650),(1327,8781713157805590659276),(1328,98417969029258),(1329,136905372827879),(1330,1058442681200550027),(1331,16309174453),(1333,8389140528),(1334,1585403418477854812),(1335,172627285393437),(1336,1058470172212715693),(1337,133605831123122),(1338,16175128798),(1339,1135039612953878729),(1340,1842129483595890698),(1342,195164521971718),(1344,70373106712624),(1345,36574175471422335386771481),(1346,9187523501482006995110),(1348,1540348726211133462),(1349,12282150963),(1350,2351296),(1352,1058470171944280203),(1353,8523395679382683443335),(1354,70377133736028),(1355,138548935131224),(1356,1085496717980573866),(1357,8781442908838840983698),(1359,1666466560019808338),(1360,1139547611231518873),(1361,1022605575950266458566918889514),(1362,9335174027361318961352),(1363,9335137998015013806255),(1364,59822521210098784730594229708680224808),(1368,8781713157805590683853),(1369,132507124990125),(1370,1085494518957662409),(1371,9187550532427432255689),(1372,1085489568872742976),(1373,38689574096640875436392466),(1374,1071985919098462378),(1375,1139544311555875029),(1376,4722929499351238410332),(1377,127005875314838),(1378,1085496717980950733),(1379,26038927377),(1380,1135043455740772441),(1381,599232500034174211926862971030),(1382,73450914551757489952866442),(1383,66526628028441),(1385,8966104026352293486731),(1387,8670960626972128403595),(1388,4868367622369997219398796692471947),(1389,1071983720075436198),(1392,3408064),(1393,34457559077345613054541847),(1394,8929066404872709161106),(1395,1139543212648243401),(1396,63475173277808086433841299),(1397,576529479901085761),(1398,999917878961135639),(1399,1666466566462398514),(1400,1094498968963309715),(1401,9150449853946866901047),(1402,133603213631654),(1403,121510733349021),(1404,32038452888361113923944458),(1405,1080983769819512859),(1406,1139544862318362829),(1407,16712106073),(1408,136905573269596),(1409,1085494515534741673),(1410,136903762043084),(1412,8781695141208057913558),(1413,136903761952921),(1414,136905372786904),(1415,136905372664009),(1416,160950038792278780000107315206),(1417,1139541013624946888),(1418,8966117539901095518355),(1419,139104932921525),(1420,576510784042360857),(1422,576524531696156754),(1423,139104396075177),(1424,8892402629997260775591),(1425,972895730300797011),(1426,1058448728514699406),(1427,136905372663977),(1428,1139543212647940268),(1431,136905506881717),(1433,9335174031210750632136),(1435,157233853972505),(1436,1067475172176052429),(1437,9335174031209609765079),(1438,53199119357155448965939336),(1441,76473745663681217957617864),(1442,8966153550553756844200),(1443,819738705199775883),(1445,139104932790485),(1447,1842129483596013582),(1448,8191340768109532520602),(1450,16980123816),(1451,1842034374364004401),(1452,157236001693710),(1453,777460801234050365134383431720),(1455,36272091640008665385730100),(1456,121510599155912),(1457,8966176086144348250251),(1459,1121529913046376658),(1460,157244794028054),(1462,1288079527045980215),(1463,102266796662930),(1465,1094477525197996179),(1466,1099011913835520147),(1467,896368328807712184897381171210),(1469,1089990971155439762),(1470,74962256325246109492125894),(1471,136905574113449),(1472,12618090910408166268998),(1473,136351656190009),(1474,139104932790453),(1475,70372703944730),(1476,1950089428668301334),(1477,8892402627797499674824),(1478,76473745654672369502593229),(1483,116009685147786),(1484,842273192118280246),(1485,1058448728716075162),(1487,224854087524358),(1488,1441220608355999797),(1490,1747432393037717551),(1493,1819489987075645487),(1494,102816485294234),(1495,133605831155925),(1497,1094503917571219669),(1498,58034195414786414059061384),(1500,981904030141407378),(1501,1121528812863652044),(1503,1135035763588415581),(1504,12953387165),(1507,1121529913046163637),(1510,12953542824),(1512,157236269916174),(1513,9335052420824927109274),(1514,1360178899841269774),(1515,8191327264457341853834),(1516,1139543212849225901),(1517,8191340776356541169818),(1518,623992811276126011666770133146),(1519,1135012671227568284),(1521,98416425255046),(1522,8966135548799832473746),(1523,14020102025498824892461),(1524,8486502191235264069766),(1526,1094498968963571890),(1527,1094498968963571893),(1528,73450582456316567458594962),(1529,562985691509047338),(1530,127005875363990),(1531,71939609680754869359984774),(1532,589329282504820461436558229638),(1533,1135039063399309484),(1536,31131758528153741401669642),(1537,37783101309035418944249882),(1539,576487143736950822),(1540,11437499272096421175334),(1542,16443654365),(1543,14020647011082321240156),(1545,9298240007917839073450),(1550,1414162722278776874),(1551,5111711971772808855189187672096916),(1552,8634058074443668545626),(1554,13651113095330943262770),(1555,9335174031210079281335),(1557,9335174031210683580598),(1558,139100771745960),(1559,1071985919098724522),(1560,9664061455),(1563,1540279456911474743),(1564,12483526683),(1565,1080966175620202523),(1566,12013895848),(1568,17531121683048928624328710),(1569,55012618834602977764950150),(1570,824256600088977543),(1571,132506990272685),(1572,1085464278964977830),(1573,132506721845423),(1574,102816283992218),(1575,8966189605742276296870),(1576,139104597278893),(1578,139104395583661),(1579,9335124487216131694765),(1580,1139539913509036205),(1581,106114483200145),(1582,1099011915781652655),(1586,73450730043779953600913542),(1587,8634076146023963771018),(1588,968374537145409671),(1589,8670987648018593210506),(1590,1058473471284658342),(1591,138553096110173),(1595,16175194339),(1596,8486321992267675230262),(1598,67103352950441142543122578),(1599,8781442908838773792903),(1600,788210208870621318),(1601,96217066512527),(1602,6494042137350181625991),(1603,788223404620783751),(1604,76171514204273412018692263),(1607,1085496717980590253),(1608,1121530463741853863),(1609,76171514204273412018700455),(1611,8670969634721742692491),(1612,1067475718978773158),(1615,111225640025577860217970735),(1616,1139543212648267957),(1617,1121528814205739184),(1618,1121528814205984944),(1621,1121528814339752105),(1622,1004422028345139366),(1625,109412398870107956040917039),(1627,16175186093),(1628,16913465473),(1629,35737819283481),(1631,14362026009),(1632,134704335896755),(1633,14362542169),(1635,8597218688323234226386),(1636,1071953480082833547),(1638,15772401839),(1640,1071984816164249742),(1641,1121518367436062921),(1643,15503966383),(1647,1085473625149415592),(1648,106114952986769),(1649,9187397371002539376776),(1651,119311374590104),(1652,106114214731921),(1653,175930249584688),(1655,21475369016),(1656,128105386942614),(1657,16175055023),(1659,1697181528371671154694),(1660,9298276039463032750258),(1661,102265051635847),(1663,13208386729564038815782),(1665,139104396099757),(1669,132506990280879),(1670,12282093703),(1672,9187577558970112794791),(1673,788225054022451334),(1674,9187577558970112794774),(1679,1121523862846480534),(1680,76171182144862937689718954),(1682,1139543212849234093),(1683,981870491076845706),(1686,132502896615595),(1687,118209782366361),(1688,132506990764208),(1690,626470506440751849264479862956),(1692,842273747646120104),(1693,1135041812513841332),(1696,113643749955257346237980728),(1698,1099011914909573335),(1700,8670969634171383144587),(1707,842273747176325270),(1708,842273747176317063),(1711,8781492450084345192587),(1715,76171182144862937689759914),(1719,1878139591669481564),(1720,68727597850716),(1724,71939166783244619765596315),(1726,11437499272096421175318),(1729,100617059377302),(1730,14967038042),(1731,126456051392551),(1732,100617462005907),(1733,119857236893723),(1734,1288149350664855566),(1737,1139547611097530544),(1739,139104933011688),(1741,9150620988537844391975),(1743,1094495120403939478),(1745,1094502817254269082),(1747,1396163716999208998),(1748,8781447412438468468878),(1750,1441222253865263129),(1751,11437247068317056942099),(1753,1819518574713471015),(1754,118207768879242),(1755,222654258888719),(1756,16711065689),(1757,8707921672963121168558),(1761,157233317101585),(1763,222659493994568),(1764,175929981149209),(1765,601710797078850408706309669009),(1766,297140974715081595626671513649),(1767,226507784462384),(1768,98967926202513),(1769,224308761436232),(1771,127005875183751),(1772,837770148085809267),(1774,36573105438660073663946796),(1778,8781708649254805168267),(1779,4169342502613838889009),(1780,1914089222441812010),(1782,213858971246598),(1787,1085498367852011693),(1791,106114617417881),(1792,1071953480082833423),(1795,792729753094307879),(1797,213858702778378),(1799,532528),(1801,136904768585881),(1802,1121528812057993369),(1803,9003105606937009897652),(1805,576523978181894170),(1806,13872496542763753201720),(1807,68727060570159),(1808,891425031574052344718489354278),(1809,1121528814138876109),(1810,172629432950834),(1811,102265051414550),(1813,767614100285683728870908674075),(1814,2176950012070290743302),(1815,8276109519629990815796426610901030),(1817,576519580135342127),(1818,139104396075184),(1819,532536),(1820,8195009592078595304595239553302568),(1821,11142099159290017587238),(1822,950361788171845811),(1823,4206317070396749398031),(1824,1918673077040220094479),(1828,73451025250240728497700998),(1830,1071985917487882413),(1831,132503232192657),(1836,9335174029561080225960),(1838,1612380482799722566),(1839,14966014038),(1840,139104396075057),(1841,136904701452441),(1842,576519582752784426),(1844,1010267275345448851108805279782),(1845,2398310943704054120463),(1848,1121529914053157045),(1849,76473745663672971284521112),(1850,70373106638865),(1851,842267148361449518),(1852,1139547611097522381),(1855,102816418168989),(1856,157244525559822),(1859,70374851715098),(1860,9187518948948272971841),(1862,1121515068699803817),(1863,136905372786861),(1865,1139547609419579561),(1866,9187564047073665196177),(1869,824242854582960266),(1871,12214525975),(1872,1966209),(1873,1121528814339891369),(1874,2064513),(1875,16912711773),(1876,1049431081818857606),(1877,138555109376087),(1878,1396214294466838550),(1879,16443080872),(1880,134705812177063),(1882,14630756445),(1883,106114953125934),(1885,1121530462466654360),(1887,1085498367650635921),(1890,71937580309205585711210639),(1891,8781442908838840901771),(1892,8781474434036165386382),(1893,76473745663672971553325268),(1894,136905507012789),(1895,16980074664),(1896,3099395317540994605066),(1897,132506990665904),(1898,1085466478122467473),(1901,1117015316020772951),(1902,990912328102002771),(1904,1572993),(1907,8781713157805120503947),(1910,134702188167317),(1912,133603213631638),(1913,102816619348082),(1916,601710798849949524908637053062),(1921,846853145309220565352855535689),(1922,576519580135317530),(1927,129359785358014605865205775),(1930,981902378725490711),(1933,119857237680263),(1935,12080996520),(1936,986391133134340230),(1938,1558304301049856011),(1941,128105185681579),(1943,108203104088588605979025455),(1945,2031745),(1946,128650578813027),(1947,9298276039463033053394),(1948,1288149352678916110),(1952,16309305525),(1953,8228216246803560079508),(1954,16913399937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a302c65115d5 0x3b841ac40279e8a 0x1a0c368835986a6 0x9f4310462582fe) (w 0x14c40da82f30a2a 0x8142d1824a84fb 0xee305803a8a2b 0x12c2320c6471245)) (q (w 0x18fc56044b18b36 0x1916322876c8c7f 0x1262325c00712e5 0x9b411144998b3a) (w 0x96c42f817c8447 0x11d43cd425b8116 0x193e29884e68c9b 0x4920a9c14d02a5))) (q (q (w 0x9447004651831a 0x19b60d687d28ccb 0x2da209ac3930269 0xc6c36583938cce) (w 0x19dc3ea87888cef 0x4a40e282f301c6 0x134c0c78175024e 0xdc51482971dc2)) (q (w 0x4a63e98039014a 0xe4770883f0fdd 0x28a414b8b450fa6 0x32dc2cd8e8f0326) (w 0x11540918cc28cef 0x2b40c68a9708b2 0x1c740e285b91a1a 0x5c40bc8019066e)))) (q (q (q (w 0x3b8465b863b0cee 0x8b411381970072 0x71674781931452 0x12ec63b80910e95) (w 0x29044d08533121e 0x5c42fa86991b2e 0x64c0cb81c50672 0x342c1178e8f044e)) (q (w 0x1c6a0b8c227045e 0x2a346c641c58bee 0x16e601c84d30fde 0x1a1440f80c91025) (w 0x2c922fbc7ef1b1a 0x8ac61e4677929a 0x81c4a688ef1886 0x23cc00481bb0362))) (q (q (w 0x100c22485db037a 0x8ae31d89cf09ca 0x228233bc67718d5 0x1a463546818e2a) (w 0x25346b3824a8d0f 0x16ec79585b68d57 0x1f822dbcc2f0b02 0x48235ac7ab01d2)) (q (w 0x1ae60818453003a 0x20e43fe8a4d0f9d 0x143c3ff86050d97 0x1bb626985f68d9b) (w 0x207a37fc7a112b9 0x17844098715910a 0x2afc26983fb0bb2 0x436235810c8e37))))) (q (q (q (q (w 0x1c7c389840b103d 0x39fc63787b314da 0x112428c8bf70362 0x18ec5288cb907c2) (w 0x102e15c871b09a6 0x6c426681dd02cd 0x133631d8ef882cf 0x6642968b210a25)) (q (w 0x1c7631d83390b16 0x6641b5867717f1 0x134c31d8c57099a 0x114a266c2b90e36) (w 0xdac2ea837916fa 0xde6041863b0b2a 0x207423583030fb9 0x17642f083038f4e))) (q (q (w 0xde41b288890892 0xae4085863b1216 0x1c741b54721857a 0x1c6c2668721156a) (w 0x1864229440b8816 0x175430f44cd8bb2 0x18ec28884cd087e 0x1c7615e82b90216)) (q (w 0x5ac19680270fa5 0x18842f085290a0e 0x110c22485d9073a 0x11dc0cc88a50e3a) (w 0x1e7a205c4d30816 0x104328471d8082 0x18ec73f88d31dda 0x240cc8037065a)))) (q (q (q (w 0x18ec55b82bd0bb2 0x106205847708ea 0x39fc46988ff0e39 0x10422588a5065a) (w 0x11dc55b84750332 0x102c01b871b0c76 0x3d0c19c8a508083 0x234c19688ff031a)) (q (w 0xdc38d863b1cfe 0x10420588a50332 0x18ec205803702ce 0x131419b87be8083) (w 0x204c75686bb0cce 0x14640cd84d301d2 0x1e9c15c87dd0c76 0xdfc28c81b70332))) (q (q (w 0x1040de80370c76 0x12a438c84848083 0x17840b3c813103e 0xf8462681270bb6) (w 0x1124288852909a6 0x6de19c863b0bbe 0x18ec4a581ff1599 0x313419c8609036e)) (q (w 0x144428c81d90332 0x1042ef85db0892 0x10638d84d30c76 0x13f4476852902cd) (w 0x14442ed85e107c2 0x134c02085df0892 0x88446f41678c76 0x1c6c55b836b02ce)))))) (q (q (q (q (q (w 0x146428881d90332 0x59e31d85df0892 0x6de2c88ab31111 0x184c25384a51bb9) (w 0x204c3ee881d0d2a 0x14ac485877910d2 0xdaa0dec51b070a 0x66410981bd036e)) (q (w 0x18ec28c851103b2 0xbc426983e10892 0x17840b38cf90896 0x10438d85df0bb6) (w 0x143c302881e82cf 0x134c3e980a518de 0x1e9c2548ace836f 0x187c40f8813103a))) (q (q (w 0x33043e980a5087e 0xafc28c81bb006e 0x1040b384490806 0x664628863b09a6) (w 0x330415f8519036a 0x20c31d84030892 0x2b3a0dec1670082 0x20743df87a70956)) (q (w 0xdc3e980a51026 0x89c43782bf89a6 0x18ec2fa83490442 0x146422682f286ff) (w 0x1882287c63b0817 0x1442283c4430a0e 0xbac28384cd899a 0x102a287c63b0a1e)))) (q (q (q (w 0x18241bf8199036a 0x59c38d863b0a1e 0xc0a1bfc1bd0bb2 0x77c09083039216) (w 0x17d42f081990a5a 0x2acc29f440b8a26 0x17d420581930b22 0x14642218adb06d6)) (q (w 0x32c063871b0c76 0x59c020837f17ca 0x2c82205c1bd0bb2 0xdac2c589430a5a) (w 0xdc181450f956a 0x1e2c6c643038362 0x1fbc0518a1f06ae 0x258c04280970ffe))) (q (q (w 0xd2444484430686 0x70462c837906ca 0x143c48583030332 0x134c31d85f50816) (w 0x142ec85e10e36 0x2f9406580c7000e 0x59c02081bd06fe 0xc0e31d84cc8383)) (q (w 0x258c1a080850dd9 0x1f41e943578c76 0x18ec64c893d012e 0x1f626983b50106) (w 0x205c40f8c030f7d 0x134c3f788191b16 0x63c11380b086f3 0xde403f81750682))))) (q (q (q (q (w 0xdc3e9809d0086 0x2b32021c08300fa 0x144c29480430442 0x6641b583030a0e) (w 0x7045288477156e 0x1c06780c70196 0x6f41bf8be5000a 0x134c31d804102ce)) (q (w 0x8bc52f40418e36 0x18ec0c9853b06ca 0x1f654a87ce8087 0x90a04ec12f1025) (w 0x5f434488cf1b0e 0xac042807d013a 0x112c20184490012 0xd3c03483210bbe))) (q (q (w 0x21fc3e98f4518de 0x18ec69081e30c32 0x28f4021819903be 0x1caa03ec4d30082) (w 0x1e5c52f409d9e8a 0x21461880ad00f6 0x77c0ee807d013a 0xdc3e980430332)) (q (w 0x10e02084d30c76 0x66403ec1fb084d 0x18ec7958d668163 0x2c631d80b0818f) (w 0x58e776816301c1 0x214441986810ff1 0x58c0c0895c82cf 0x2746da81210246)))) (q (q (q (w 0x33240428a3d0e36 0x2c40ec81df19a2 0x10430c8043018e 0x157a021ca3d0c76) (w 0x2c631d83d10796 0x31e04280ad12b9 0x2c4063827312b9 0x2c1461781fb0332)) (q (w 0x662058c63b0c42 0x30bc12681fb03b6 0x2c458284711152 0x18ec0428621116a) (w 0x2c445a809c8163 0x177c1908a18813b 0x64c6908621087e 0x2af204ec09d0c76))) (q (q (w 0x10c04e81991e3e 0x298448c40438c76 0x385c0348687013b 0x134c0218cf90c12) (w 0x5740cc40438e36 0x24640048a2703fe 0x2c603482b913da 0x2c4063c0390699)) (q (w 0x1c6c020804304ce 0x18ec609822109a6 0x576538834c8163 0xe405884d30d0e) (w 0x1aac48c40438086 0xe40ae40b18c76 0x134c3438e1702bb 0x385a0bac0430bc2))))))) (q (q (q (q (q (q (w 0x34845308069018e 0x17840ba85db0c76 0x80455e40698086 0x5d404e80690c76) (w 0x134c02185e10bb6 0x2c14019819e8087 0x66429a871b06d6 0x18ec2db8a5f0b06)) (q (w 0x177a034c4d30086 0x2f5204ec403057a 0x30c4394802b0d5a 0x112c02d89390132) (w 0x32e4019837b087e 0x24034836b14a2 0x246410581e3013a 0x297c2c181990e36))) (q (q (w 0xdc269863b0b6e 0xf2019c0430fa6 0xdc21f844900b6 0x66438d836b0a6e) (w 0x134c2db8a5f0b06 0xcc001863b0086 0xcc4928a508067 0x66438d836b0a6e)) (q (w 0x18ec2db8a5f0b06 0x1822019c4d30086 0x9d438d8e17028a 0x160c0cc80330cee) (w 0x134c02185b714be 0x19dc0ae403d8c76 0x160c0cc8033007a 0x10c26985b714be)))) (q (q (q (w 0x75465640338c76 0xf631d8cab164e 0x16f2021c1d505e5 0x2944225804319e2) (w 0xf2201ec63b007a 0x2944310851b09fa 0x38c222844b0fa6 0x18ec57a82f305a6)) (q (w 0xcc01e819309a6 0x1bc440c405b8e36 0x1a63f78817103e 0x3bc204cc7d3014a) (w 0x6b404c89c10896 0xf638d8033007a 0x16a04cc89f1381 0x112c528862103ba))) (q (q (w 0xbcc01e871b088a 0x1740ab403d807a 0x63c0ab808080b7 0x1ce03c807300fe) (w 0x214312825d02cd 0x4a45f1806d014a 0x89c11082490fa6 0x20c31d807302e2)) (q (w 0x26401c84d30082 0x66413380df01c6 0x177c3108607007a 0x1c6c2258a51088a) (w 0x1b61798109020a 0x1ce49e81f9049d 0xa5c036844700d5 0xbcc071844b0bbe))))) (q (q (q (q (w 0x177a036c4d30132 0xbc403cc2eb0896 0x7e437f407f80da 0x6e400481990446) (w 0x10fc660861f036e 0x21401c818b0c76 0x24a2040c2970b72 0x1fbc12887ff1b16)) (q (w 0xe40dc8d130496 0x30c474a80688133 0x66404c87d3014a 0x1fc14b808114a2) (w 0x1c6c31d85b9010a 0xf413380470066 0x283203fc4d300da 0x11d445a839b0baa))) (q (q (w 0x1c6c304820d1a5e 0xdc0dc80790082 0x2714763408180da 0x47c090818d014e) (w 0x176c2ec8009087e 0x1fc01b81b90102 0xe438d863b01c2 0x1b403c803d04ce)) (q (w 0x204c254869480ff 0x134c2ec83e1103e 0xe442294081808e 0x34bc23a88b50baa) (w 0xdc0dc80810c12 0x1b403c80410e36 0x307c02d89628103 0x63c640896280b7)))) (q (q (q (w 0x16e01c81b900b6 0x89c11785bb00d1 0x18ec02d87d3014a 0x1fc04080df0332) (w 0x134c019871b0106 0x3bc4036803d04ce 0xeba01ec06d00f2 0x1040e181c70042)) (q (w 0x1ca02dc193007a 0x30c4036c7d30c76 0x35bc3424073810a 0x214034806c80ff) (w 0x31bc3ff807f1e72 0x1cc2fb406d9dc2 0x18ec03680739d2a 0x178402d803309a6))) (q (q (w 0x1c6c01e8e170c12 0x1ce31d807280db 0x9ac040c2210491 0x1e9a04cc63b006e) (w 0x140c40980c79632 0x362c04289ff0fa6 0x3d1404c86ed0fde 0x134c637806d00e6)) (q (w 0x385c304805b0066 0x1b61a0871b007a 0x1ce0028007012d 0x20631d826d0101) (w 0x20404cc26f12b9 0x16d44ae40df80b6 0x16c019808101be 0x18ec11382ac80b7)))))) (q (q (q (q (q (w 0x20474a80268103 0x1824036805b0fa6 0x134c31d8e170bc2 0x62a02dc03d0e36) (w 0x1b602d832d066e 0x257405780850e55 0x3b845ef822d0b76 0x8bc0368337065a)) (q (w 0x16c01e863b189a 0x20607489ee80db 0x3b847a2827f1971 0x2043d340af8c76) (w 0x49c05780818fba 0x1b601e871b00da 0x7dc213826d0131 0x64c02d806d006e))) (q (q (w 0x16e01e80410c76 0x5fc23181391da1 0x199c042881d02fa 0xf5c367824d1956) (w 0x1e3413a889907b6 0x1f740cc881f1d4a 0x1b64ae863b1026 0xdc02d803d09a6)) (q (w 0x9cc762824c8133 0x66401b863b015f 0x26604e805b0132 0xaaa06fc6430a85) (w 0xba41738129858e 0x1e9c07489ef028b 0x1af406f808d011e 0x6942e086430c72)))) (q (q (q (w 0x3d147518cb881bf 0x37c40a41579dc2 0x1f4c3ee80df903e 0x66404e8315015e) (w 0x10401e805b0132 0x1b43e940af8c76 0x10405787dd01be 0xc5402d803d09a6)) (q (w 0x18ec0ab406d8132 0x2be46e85a68133 0x169c06fceb5103d 0x55e7a28a0111ba) (w 0x18ec0ec81d50b7a 0xcc269806d0332 0x1c1c5df406d80b6 0x207c50088dd0c4e))) (q (q (w 0x5767a284d31032 0x1ab43e98c3112f1 0x18e41288275050e 0x66431d80991956) (w 0x385c2f0860902ba 0xcc01e805b00da 0x2aea019c0410e36 0x1fbc50d82990542)) (q (w 0x7243ee84fd1e66 0x17d40cc84d3102e 0x18ec68180331c2e 0x18ec681403d8066) (w 0x34d4769405b8066 0xcc38d863b00b6 0x1f4c3b980a480db 0x664128804704ea))))) (q (q (q (q (w 0xf601e805b00da 0x22744278dc90f61 0x11c05286390db6 0x1fb4430880280b7) (w 0x38c44c87730cce 0x1f4c16982510086 0xe4023863b00b6 0x4146c140438326)) (q (w 0xe4c51f4047806e 0xf4269804280b7 0x10fc2464043808e 0xcc021839d00db) (w 0x5764e98a408087 0x362c0b3c66701f5 0x21403c87ef1e72 0x88415f824b0492))) (q (q (w 0x134c31d8349044e 0x5c644d8f3880f3 0x20c0ae80790331 0x1f62021c0330086) (w 0xbfc427407995e6 0x20720bac7e71012 0x20640c7c8151a82 0x1de443485e10d86)) (q (w 0x385c2fa890b0082 0x67e01e80330086 0x1efc0dbc4ab1499 0x204c3f781bd868a) (w 0x385c2fa890b033e 0xcc269803d0086 0x63c0de86c2807b 0x1fbc40c877910d2)))) (q (q (q (w 0xcc269890b1026 0x10e70b85e10082 0x20620c7c5b70961 0x360c3e980a5193e) (w 0x282433580e30e9a 0x205448588130fde 0x15a42c38199103a 0x18ec269818f14be)) (q (w 0x240848d82833f 0x36ec11083ab0332 0x67c61785850abe 0x63c020804304ce) (w 0x18ec2698033007a 0x30ac036815c8087 0x20c01e8043073a 0x10fc30f403d8066))) (q (q (w 0x10e01985f5073a 0x1b62778e370ffd 0x48408f80350319 0xcc419d80e100da) (w 0x274019871b13da 0x3862258043007a 0x54402e8da91535 0x2540c6405d8652)) (q (w 0x6bc017802b023a 0x58c02e82030012 0x27438d84d30c76 0x1754224844b007a) (w 0xcc19d803701c2 0xf40198331007a 0xcc198806c8057 0xac021803d005f)))))))) (q (q (q (q (q (q (q (w 0x112c07085d505e2 0x17631d8dca8057 0x9cc0ed818d0189 0x18ec664833b0662) (w 0x229401e40e1806e 0x24c0c6411d8bbe 0xcec198824b018a 0x80c07081d503ae)) (q (w 0x18ec01b8103023a 0xf401580330e36 0x314021802e818b 0xbe01e802b1382) (w 0x20343d2866f0219 0xcec19884ef1c6e 0x17642f084d30066 0xac021803d1382))) (q (q (w 0x83c35c8382818b 0x114c062833b02c6 0x1c6c01585d9005e 0xae01e80330082) (w 0x92c0eb80931769 0x9cc5da402f8492 0x6bc08e404183b6 0x11140208249005e)) (q (w 0x1c6c19d81630662 0x177c2ec863b0642 0xcc01e802b087e 0xcc198806d006e) (w 0x10fc01e89c10086 0x21e440e402b8056 0xf40158c2c805f 0x1c7c49c402b8066)))) (q (q (q (w 0xf2c1d840338cd6 0xf611880570ac6 0x14ba020c741118d 0x134c6378ee11602) (w 0x24469895c8087 0xdc4b182490042 0xc8415e863b0086 0xcdc2e98ecf17be)) (q (w 0x16ec0158199065a 0x3b3c1178bdf0c76 0x860cc832d066e 0x11d40c589e512b9) (w 0x17741c1860908a6 0x100c2dd836506d2 0x19400483b11a4e 0x89c11789131e36))) (q (q (w 0x139401e832d066e 0xce4269863b03fe 0xac0cc8021189a 0x2c042f08026807b) (w 0xce46378ee10fa6 0x5f2013c19909a6 0x2142ee85e100fe 0x357c00489630806)) (q (w 0x3b84093863b004e 0x134c78d833918de 0xcdc0cc8021189a 0xf427381991d1e) (w 0x9e0cc832d0056 0x177422984230c11 0x349c12484030a1a 0x357c19b822702a2))))) (q (q (q (q (w 0xac269863b03ee 0x202021cc4d0672 0x9c65c8043006e 0x8419c8c4d024e) (w 0xac01e84e70332 0x163c744881c804f 0x205c40f87a7159e 0xaa401b87d3014a)) (q (w 0x9c42d88cd18de 0x8419c84d3189a 0xac01e84e70332 0x9e02086848043) (w 0xf60cc802106ad 0x31a020c08502e1 0x1fbc01c87dd1d4a 0x31c3f740439026))) (q (q (w 0xf401b804280af 0x6641a1802109a6 0x10e1178a40807b 0x3b841a4804112c5) (w 0x134c01b803d0c76 0x20da020c1990042 0x3243f7406580ea 0x20617b8b5680ff)) (q (w 0x207c03fc07f15c1 0x31e26980c59026 0x312064c2ff13a9 0x134c010803d0082) (w 0x1ffc30787a68083 0x38677087dd09fa 0x15e40980570fb9 0x8401e804101c1)))) (q (q (q (w 0x134c02d404189a6 0x31442e982f101c6 0x10426980c50106 0xac0cc8021007a) (w 0xf61368a648043 0x3b244db867305e9 0x106010863b035a 0x16e139863b18fd)) (q (w 0x11f2062c9770705 0x316062845312da 0x209c06a816508dd 0x31401a818101b2) (w 0x17ec347827300b6 0x290431b834b0ba6 0x8142ab855d010a 0x20c31d8249049a))) (q (q (w 0x100c2728ee10326 0x2994015805b0012 0x24da062c02104e6 0x134c070834b01fe) (w 0x75c02d80090326 0x9cc5328041018a 0x21d426c40418042 0x11640be86830e3e)) (q (w 0xec41b2838308a6 0x49c693863111d6 0x21419d8b730bba 0x10428a8205114a) (w 0x100c2728ee109a6 0x2994015805b0012 0x2dca020c02104e6 0xd441a68205119a)))))) (q (q (q (q (q (w 0x299402d80090326 0x106020802104e6 0x34c42de85570921 0x11b420d40c58c76) (w 0x3544d98b1281ab 0x8404185f51482 0x106020895c81ab 0x31406cc2750a15)) (q (w 0x1394010804104ea 0x18ec4ad40418056 0x207c4e386ce81c3 0xdc29a84d31026) (w 0x4360108b1f0082 0x4344928ee10065 0x134c58f80e10b02 0x38602080370042))) (q (q (w 0x1f743d382fd0edd 0x2a0a086c7ff1dc2 0x20643d3881d138e 0xdc086411d902a) (w 0x3244656411f8082 0x291417741518c3e 0xac0a885d305e2 0x2920a8c0210326)) (q (w 0x1043e98037023a 0x1394070811f02a2 0x2b0c27340418056 0x386010802b0082) (w 0x17fc3d3830d1039 0x1a431b85691032 0x2bd43e985d3014a 0x14b40ee8cc905de)))) (q (q (q (w 0x26dc51a85170a36 0x6d40708445089a 0x84041863b008e 0x11e015804109ce) (w 0x14c446484430c41 0x20e269805680d3 0xf32070c0471dc2 0x1b0c3f78a810cca)) (q (w 0x1a477088130ffe 0x18ec07080370362 0x104273802109a6 0xba070c0470056) (w 0x114c2f084590d86 0x78420184ff0bba 0x131c01a805d0012 0x36d407080471dc2))) (q (q (w 0x139c01081b11992 0x257431d802b0082 0x4840b4818c805f 0x145c22684430246) (w 0xbc0ee81db04e6 0x139c01081b10c76 0x11c036802b0082 0x104273802100d2)) (q (w 0x9742a3402f8056 0xdc3e988190ffe 0x1e32017c047005e 0x3a417e88671d7e) (w 0x1f4c3ee87ff0f4e 0xbc29680a9006e 0x3b8402084e7008e 0xbe010802b0c76))))) (q (q (q (q (w 0x8414287b509cd 0xca01ac02f0056 0xbc31d8ea309a6 0x8458f80210132) (w 0x31401b4033806a 0xa1401a84e50066 0xbc01c80210056 0x8401789030067)) (q (w 0xcc4858083006b 0xcc406a802f0072 0xcc40174041805e 0x15e4858056808f) (w 0x11c02b85311b2d 0xac269804109ce 0xcc01780390042 0x1784442402b806a))) (q (q (w 0x14bc36784590c3e 0xac04c80350952 0x134c409881f0042 0xfb45c240218056) (w 0x299a015c021059e 0xbe0108b2f087e 0x6540178b5510ad 0xbe32486430042)) (q (w 0xce010833f103d 0x2b8a01ac2d70041 0x5dc7438485081a 0x1c5c333806b1e72) (w 0x106367838d1132 0x31bc2e0842d1b0a 0x8419e832b0c46 0xbe019802f09a6)))) (q (q (q (w 0xce2ee82d51e85 0x204a023c021059e 0x31bc020c6cb0082 0x170421680470bfa) (w 0xbc770802109a6 0xacc01a803280af 0x482019c02100ae 0x8201ac43f0896)) (q (w 0xb5401a405794ce 0xcc053802100ae 0x46c22281248067 0x10fc2258122806b) (w 0xd416c82d10bba 0x63402340358042 0x8416b802f0066 0x6c00b824c8067))) (q (q (w 0x20ac4ae40478c76 0x65431d8035008e 0x63401980370042 0x19f43f74035805e) (w 0x362c5c340479026 0x92c0f1804702c2 0xf8421f844b0146 0xb3c2ee833505aa)) (q (w 0x3b8401084d30c76 0xd40198037005e 0x1b2c03f8812808f 0x24049824b0406) (w 0x31bc77084e7098e 0x109c102804080af 0x18ec2e0842d0456 0xbc7708021032a))))))) (q (q (q (q (q (q (w 0x11c6378033006e 0x100c5ba404189a6 0x10402b405d8042 0xdc01784d30c76) (w 0x17402380350066 0xa5c15986cc8067 0x3b8401080330bb6 0x134c0238c6f005e)) (q (w 0xce01082d70d16 0x2754306846b0f49 0x272436886671592 0x13bc770866b1132) (w 0xcc0178ee10f66 0x272a01ac4d318de 0x3b843d98e371176 0x38dc337404189de))) (q (q (w 0xb3c2ee83e10082 0x13bc01a86230bfa 0xcc017802109a6 0x17e401782888067) (w 0xcc0158c6f0042 0x1943f0402b89a6 0xd1c01780c68067 0xd601082b30056)) (q (w 0x3a1c4e580ed108d 0x27bc40987dd103a 0xaa020c9c9071a 0x37a023c0210666) (w 0x134c010802b068e 0x17e434587aa8057 0x1f8440180331b5a 0x134c010802f1dc2)))) (q (q (q (w 0x17741f086948067 0x1fbc09d804080af 0x15c77085c10bf2 0x19ac36880330056) (w 0xbc01a8ee1085a 0xae02384d30042 0x8401582b10f75 0x1cda010c02114ce)) (q (w 0x8942b3402b8dba 0x224c004402f8abe 0x10845c540338e06 0x1061d68ad2806b) (w 0x1f72023c51b1cb9 0x81c56c4057986e 0x14410a8af880bb 0x862032c31b0632))) (q (q (w 0x1e6c4084069871a 0x1db2036c45908be 0x2cf203fc5bb0ad2 0x2c32016c095005a) (w 0xd6294859d006a 0x1092041c4dd1029 0xa343f040999b16 0x29e51687dc8147)) (q (w 0x3192062c76709e9 0x355a063c0050042 0x38ec32d40d59b06 0x38617b82fb174a) (w 0x152a078c0f11b5d 0x13da08dc3b7077e 0x18f208ec1d30396 0x110466f411f8042))))) (q (q (q (q (w 0x5463218a0e824b 0x5863fb84dd0fe9 0xda0b1cc790fc9 0x22320b2c63b084e) (w 0x1cf4293416983da 0x62e2d08c4e82e3 0x2e6a0c6c6a303e9 0x2ac4258419f914a)) (q (w 0x3aea0dec59b0afe 0x3aa20e0c5f51542 0x21b41b541c383be 0x12dc4bd41db9766) (w 0x7dc1378c4883bf 0x2543e941e18372 0x29ac2d7864483f3 0x82e79b8a228403))) (q (q (w 0x1482106ca390e21 0x18a2107c3070616 0x1d842f186110b56 0x135c323866b0ed6) (w 0x35c43e642198f9a 0x223471f42198432 0x1382111c1ed1146 0x64434b8db70c6a)) (q (w 0x88c12a82590cb6 0x2892111c1ed1966 0x841b3846d07f6 0x176c2018b6e8457) (w 0x113a116c5f5073a 0x84582836b038a 0x9264fc85148463 0x2f3429a8cb900fd)))) (q (q (q (w 0x188c625832f18de 0x17ba03fc59f08fe 0x37b2133cb570eba 0x9ae0bf817b0112) (w 0x9fe10285a31825 0x1a2142c45f080d 0x167c40040698cfe 0x1fe13c807e8513)) (q (w 0x8a13cc3bf16bd 0xb343b740238dfa 0x2722146cb570e0e 0x6446e386e708c6) (w 0x154c13083db07ae 0x98633586d11742 0xaa60dc81bb0075 0x7560ee81d518d9))) (q (q (w 0x39220eec0390ffd 0x4c43de42ab8b42 0xafe1cf89d8855b 0x277c1cf867b0939) (w 0xa7c1f485ce85a3 0x1d143a386530dc6 0x7442d6857d0e92 0xe2c02780110436)) (q (w 0x1ab467f8243180e 0x1d4c3bd87330c72 0x137473283bb1402 0xb4e2f18706853f) (w 0x29aa175c59f0fa5 0x4bc3d5430384d2 0x62e0c5881a866f 0xcf625284a711c1)))))) (q (q (q (q (q (w 0xd36582841b06d5 0xa8c60482350631 0xa641508222869f 0x38cc35687430546) (w 0x123a111c6390ef6 0xd5e26084bd160a 0x1f721b4cbed1035 0xa6c49743798072)) (q (w 0x3b34275437b854a 0xdfe01c85290932 0xc621c1c5df1035 0x171c1c14391931e) (w 0x1f7a1c9c3e109b6 0x90c11f878704be 0x8261048ea0847f 0x29021cdc4d314a9))) (q (q (w 0x15644d643ab8122 0xec65828e92875f 0x3aba1daccd10c41 0x16ea1dbc61f164e) (w 0x82444d4225844a 0x206a1e5ca2d0793 0x82448440c7818e 0x20221e9c0f707a3)) (q (w 0xf5e407880705a6 0x2c21f4ce8f082d 0x18ec42e40b183f6 0x9de13b835e87db) (w 0x15ea201c63b10dd 0xbdc032440b8436 0x27d2032c1cf0546 0x11a4095440d8126)))) (q (q (q (w 0xffc40d412b88ca 0xb0e2e082c287ff 0x206a158c2b11035 0xad440d42b38566) (w 0x105e2fc881a856b 0x206a20dc5fd1035 0x177440d44218bb2 0x1096272881a8847)) (q (w 0x13aa21fc8a51035 0x174c40d44418b82 0x11262eb881a888f 0x13621adc20906b5) (w 0x17d440d444b8412 0x114e1048614889f 0x184a232c2090c21 0xfec40d44698412))) (q (q (w 0xff61fe881a87f7 0x18b2202c4051035 0x8242d9446b8412 0x11f6104862888ef) (w 0x206a242c2090c55 0xaf440d42b98572 0xaee15d881a857b 0x13a2246c9811035)) (q (w 0x8244e444918b82 0x12c64d8881a894f 0x288225bca511035 0x290440d44c18412) (w 0x1336525881a898f 0x19aa26cc2090eed 0x82443c44e58412 0x13ae104863889d3))))) (q (q (q (q (w 0x2802277c2090ef1 0x82444c44ff8412 0x141e104877a8a07 0x206a286c9af1035) (w 0x8244f7450f94e6 0x146642c881a8a27 0x206a290cb3b1035 0x2cbc40d45279686)) (q (w 0x14b65d7881a8a57 0x206a29bcb151035 0x2fbc40d453f97e2 0x151e613881a8a87) (w 0x26a2a9cbc71035 0x1704606409b8b82 0x157610488828ab3 0x2c722afc5c11925))) (q (q (w 0x23b440d45638412 0x15f662e881a8acf 0x206a2c1c79b1035 0x27b440d45879a8a) (w 0x16466cb881a8b17 0x206a2d9cbe51035 0x82450d45b59666 0x171e6d1881a8b73)) (q (w 0x38ca2e9cd9f1035 0x1a6440d45d58412 0x176651b881a8baf 0x25ba2edc5c11911) (w 0x82460345dd8412 0xa0610482808bbf 0x23522f7c2091e1d 0x82474345f58412)))) (q (q (q (w 0x17e61048b868bef 0x206a2fdce171035 0x82470d45fd9e82 0x17c610485f08bff) (w 0x2b2a20fc5c1083d 0x17041b146078b82 0x1836739881a86c7 0x147a307c2091c4d)) (q (w 0x82409e451f8b82 0x1846578881a827b 0x282220ec2090839 0x170423d46138412) (w 0x7e2e0801e88f7 0x206a122c2451035 0x82405b46158c96 0x346068881a816f))) (q (q (w 0x206a067c0cf1035 0x82431a40918122 0x123e247881a8c33 0x290a312c2091395) (w 0x170405946278412 0x18a62e0887c8167 0x23f2315c2090efd 0x824540462d8b82)) (q (w 0x18e6765881a8c6b 0x34ea1cec39d1035 0x82450e46438b82 0x19261048aba8c8f) (w 0x20a2325c2091631 0x82473246518412 0x1996533881a8cb7 0x45a0dbc209036d))))))))) (q (q (q (q (q (q (q (q (w 0x82420c41178412 0x19ae1048a068833 0x206a0adc20902b5 0x39c440d403f807e) (w 0x6260c4881a8ce7 0x1da02ac20900a9 0x170457240778b82 0x19ee2e08b7a8cef)) (q (w 0x2a5a326c64d1035 0x16440d467d8412 0x19fe1048a5c80b3 0x96a0d9c1b31035) (w 0x12440d425b8412 0x1a061048be68093 0x206a0e2c1c51035 0x10c40d468796ce))) (q (q (w 0x1a26104874e8087 0x206a297c2090a5d 0x82445b415d82ba 0xf3610483cc8d1f) (w 0x206a010c0211035 0x10440d406d80da 0x27604e881a8083 0x206a2ccc2090b31)) (q (w 0x8b440d411f823e 0x1a561048e74845b 0x3c120e0c1c11035 0x76c40d46978412) (w 0x8c6118881a83b7 0x206a0cfc19f1035 0x133c40d469996c6 0x34e2e080d2899f)))) (q (q (q (w 0x99a105c20b1035 0x8ac40d42678412 0x836104820c8457 0xa322e0c2091281) (w 0x824130428d8412 0xaae155881a84c3 0x303a14fc209053d 0xd3440d46a38412)) (q (w 0x8261048222869b 0x206a111c3571035 0xfa440d43578756 0xdf61be881a8757) (w 0x191a1f4c1811201 0xffc63346ab83c6 0x81433b819e8d73 0x141c26e8de88d77))) (q (q (w 0x1b3622f88368d97 0x11f22e1c5c308f9 0x147467f46ed928e 0x1bfe0ca8e588dfb) (w 0x1fdc3fa8f2f0fb1 0x1c661ec8de68e23 0x20144038f2f0fb5 0x1c76151868e8e37)) (q (w 0x185e30b870d09dd 0x4e40be804f0911 0x129c1c3833d0ca6 0x199c30b80ef01ea) (w 0x2aca244c5030e2e 0x129a30bc58d18ee 0x1ccc283472188be 0x2044390881c8e47))))) (q (q (q (q (w 0x264c2c347218946 0x126a30bc6170e42 0x1ffa2d9c5b3019e 0x204422f84e905fe) (w 0x31dc2d983ff103a 0x17841a18d250c76 0x89c16d833918a2 0x167468145b38c2e)) (q (w 0x89c6518aa48c2f 0x16342d98043097e 0xa2c22c844a8b67 0x1c86272871f0946) (w 0x173409383e117a5 0x1f4c38882a30bfe 0x14cc681863b0b3e 0x1cc42f082db0a36))) (q (q (w 0x12444a984ef0eaa 0xce46288e8f0442 0x89c2df85b30e42 0x1e471b458d8b1a) (w 0xfbc41d40798fda 0xc642ea8113100e 0x1af433480790546 0x315448f87d309d6)) (q (w 0xce41a182db0922 0x44e30b85b30b1a 0x482045c08b0be9 0x2aa42f943ef8386) (w 0x1a4c33087590e7a 0x109a2c6c2f705f6 0x7de0c9859f03ee 0x17fa03cc33900f1)))) (q (q (q (w 0x30842c645b3933a 0xbfc09881e312a6 0x16a467789670632 0xa8c24882130c46) (w 0x1cc427586690db6 0x26a42d984ef0eaa 0x17fa2dfc1130692 0xd0c2df88030262)) (q (w 0x1f1a2dfc9a90226 0x254c17f858d09ba 0x16fc3de82211c6e 0x13bc39887550b66) (w 0x188c2d484911352 0x44c1a183490426 0xab615688028b67 0x33ba098c131106d))) (q (q (w 0x20743ff846910d6 0x185c2d945bf8d86 0x4c609887cc8b67 0x128c2278aff094d) (w 0x1d409845cd8086 0xd2408982ad0b9a 0x38da03ac5b30686 0x166c34b8ab9126a)) (q (w 0x315469287d30c76 0x1f4a03ac0750686 0x173403a41138d2e 0x383a03ac2270b66) (w 0xb6c03c413184a2 0x16cc2e680750686 0x1e615a842280eb 0x11da156c45f0c81)))))) (q (q (q (q (q (w 0x12b412e86d71222 0x33c06585d2856b 0x22fa067c53f06d2 0x15fc2da844f15ce) (w 0xf9420a85628687 0xe3e1c7860087cb 0x11021bbc3eb06ed 0xe060048381040e)) (q (w 0x140a29fc2ff19dd 0x237427f443d887a 0x230408b457f92f6 0x15ac36545b38a7e) (w 0xbfc22f85b08b9b 0x180608488908be7 0x11da045c25f0115 0x1e0442b425f8ad2))) (q (q (w 0x16de2cd85b68c2f 0x3732320c11f1021 0x15fc71b8e0f082a 0x35640bc457f8e0e) (w 0x32941bf81248d27 0xdfe5818198824b 0x1b5e4ea806519d5 0x1c4617f8e6106b5)) (q (w 0x120a390c5290b21 0x120e0dc8a911e42 0x19e2395c4d113a1 0x14c09f83a30dd6) (w 0x4fe365865b0776 0x33ba33cc02109a9 0x3212375c17b0f16 0x1e2c1ad474584da)))) (q (q (q (w 0x159424d474782fa 0x2eb40cc456587f2 0x168c1028b2512c6 0x1f60c9807c8e93) (w 0x4a23a5c8650871 0x2d641748da70096 0x4a634686bd145a 0xed23a7c63b11d1)) (q (w 0x2a1428b43b5810a 0x6d6298863b036a 0x164228bc4d90fb9 0x18e2306c60d0c9e) (w 0x168408f452d8a5a 0x18e60d48998823f 0x148c27a838908c9 0xe5c5b085888713))) (q (q (w 0x175c11081c109ce 0x113c02181890b22 0x6f465041898c76 0x9bc11287a0837b) (w 0x2144b141c18c76 0x18ec3ee822196b2 0x204401b84eb0d1a 0xed45ac42258042)) (q (w 0xe5e31d87dd0332 0xdc40884eb0d1a 0x1164112852b0042 0x89631d8df68043) (w 0x1c943538087022d 0x3bc3ee80fb0cce 0x204407180f701ea 0x30e43df87ef09a6))))) (q (q (q (q (w 0x1e3461c83db0a26 0xa5c5374087903a 0x28b407187dd05e2 0x3ee346866913ae) (w 0x135c14586a3103d 0x2e3458543db88b2 0x112c40f84a30516 0x1efc31d83db080e)) (q (w 0x3ec394877112ba 0x20443f787bf1872 0x26fa043c08709a6 0x134c04388110792) (w 0x9de0c3827681f7 0x18ec635894b0135 0x63e0de818e87b7 0x28b404281270e91))) (q (q (w 0x73c5ad41bd96b2 0x1b6c334835919de 0x148e68a803689eb 0xba46d981a90cb9) (w 0x177a2c4c0f7118a 0x141c46789311cd6 0xbf407485928c9f 0x1ca626e88448d4f)) (q (w 0x114202cc0590c79 0x2e24275475981fe 0x1d763f387d30fbe 0x27ea267c4d3099d) (w 0x134c4af475f8b46 0x1d9e2ce89948ec7 0x1ae203ec5a300f9 0x134c2b246b989a6)))) (q (q (q (w 0x1762d1805c8acb 0x1f9440380c91091 0xa94174476d9096 0x87c1c082b08edf) (w 0x2fd4352828301fa 0x23e40dd81b51bae 0x6d601b84d30c76 0x126a10fc22f188d)) (q (w 0x274067477187fe 0x1c8e3918cfe8ee7 0xbfc22985c505c9 0x114e61883d085cb) (w 0x171628d8723102d 0x1dde18c80510635 0x1de62dc82df0a25 0x81c726840d0529))) (q (q (w 0xa7e14f86ca852b 0x3792206c2071dcd 0x388c220477b8c76 0x2c342218b050a22) (w 0x14a426986790c76 0x229c4ac831e8887 0x21440e87dd0546 0x1a0c0aa86c702fa)) (q (w 0x1b445c1835a863f 0x22bc29f431f863e 0xcec3df435b92ce 0x10b472f80df0956) (w 0x1a4707451189a6 0x4bc3ad84a71c6e 0xcec3ff87bf00d3 0x14442168e5f0662))))))) (q (q (q (q (q (q (w 0x5442f380c48efb 0x16ec2de85690a36 0x46c09884ef0e62 0x129c283838d0e86) (w 0x18ec221881509ba 0x144440b84d30cf2 0x1df440f807f0ffe 0x207203fc42d1cbe)) (q (w 0x1df440f807f1ae2 0x1fe26986790a22 0x22142f0861f0165 0x54640f86cf08b2) (w 0x254c248833506fd 0x1fc0a88a2b040a 0x10b472f84d30cf2 0x944221831e80ff))) (q (q (w 0x78c6ff824b0ffe 0x1f7432586470f4e 0x13f433c863b17ea 0xf3404281b70f7e) (w 0x397c269861301c6 0x54603f87ef085a 0x189402783f10749 0x1c5c40f80df13ce)) (q (w 0x544248431f8a06 0x17dc006831f031e 0x18ec2a083cd0c26 0x1fbc2168e5f0cf2) (w 0x546269807f09fa 0xc7e3df83470331 0x1fbc2168e5f036e 0x1aac3ee437f80fe)))) (q (q (q (w 0x18ec13a8d830496 0xf9c1f886de874b 0x279c312838d0742 0x17dc40f80df0d9e) (w 0xdfa1c6c5030e2e 0x341d2838d17b2 0xf34309808501c6 0x10b472f86790c76)) (q (w 0x134c03f84fd0fde 0x253a03fc151102e 0x5460fd840304da 0x11344db81d500b9) (w 0x110401c86a517ea 0x134c33c84910376 0x19e4248844102a2 0x54603f881909a6))) (q (q (w 0x1394368821d1031 0xe43ff807f03ab 0x188422282f083f7 0x1c8c2e5851b052e) (w 0x178462c881709ba 0x19e40cd8d110abe 0x2054277875509a6 0x5e46ec437f832e)) (q (w 0x65c269867906fe 0xbcc0b589b686ff 0x205c62c80b082d7 0x20740b5819b0dfa) (w 0x2064269867906fe 0x54403f84ef0e62 0x97a058c1fb102a 0x81c3bd856104a2))))) (q (q (q (q (w 0x18ec28e86fd102e 0x207c06f820082d7 0x5ac40e86ff04bf 0x6e40cc82af0012) (w 0x134c33c819b035a 0x1cc4272874d1032 0xe43ff807f09de 0x2c40fd881502a2)) (q (w 0x2141f684fc8163 0x4245f183d10a26 0x2c417982ef01c6 0xce438a40b189a6) (w 0x38c591867e82a3 0x5443f786130546 0x1a2c23a81350bc2 0x2c43ee8e5f116a))) (q (q (w 0x10b4269867900fe 0x144c0938c4c826b 0x1e9c32580e90fde 0x1f742168e5f026a) (w 0xcbc3ff416b8162 0x1efc0fdc2fd035b 0x199c07484c505ce 0xabe27586bd0a06)) (q (w 0x1e9c45a8eb10d15 0x66c3ee8e5f055e 0x5ae0b5842d0162 0x19a43f784fd12cd) (w 0x14fc3ff42af89d6 0x33da1bfc4e50da2 0xe361ee8487009e 0x1f4419787bf0956)))) (q (q (q (w 0x199c40c823302fa 0xabc0b585030e2e 0x397c03f84d30cf2 0x1f7407680f3085a) (w 0x14fc1eb43a18162 0x2e6c3df833b065e 0x144a1d2c127025e 0x5ac40e83a50742)) (q (w 0x1f7427286d1055e 0x10b472f807f0162 0xe320b5c4d30cf2 0x1efc35484ab025e) (w 0x4d40ec8118871b 0xcbc36188b50d16 0x3b407487a7071a 0xa5c17482e301e6))) (q (q (w 0x19e40cd82af02d6 0x8cc2168e5f09a6 0x140c38b86671032 0x1f7403f84eb0d7a) (w 0xb8471b41198162 0x205451a8a48826b 0x136c1ed88170e46 0x146c2f081510b96)) (q (w 0x1b0c45a868b08ea 0x1ffc09a8e3705be 0x3b41c68159065e 0x397c269867901e6) (w 0x199c40c8233085a 0x13bc3aa85030e2e 0x1fe05887dd00fe 0x1efc128832f03f9)))))) (q (q (q (q (q (w 0x144c042812f049a 0x397c31d807f07a2 0x6b203fc119085a 0x93412881359976) (w 0x22b426280850f7e 0x397c31d807f0f4e 0x1f742818667085a 0x255a03fc1190162)) (q (w 0x13f44508647010a 0x1f7408c807f0fde 0x18ec28186670162 0x10b472f84d30cf2) (w 0x192c02a87dc80ff 0x397c26987ef09fa 0x1fc01b87a7085a 0x144c2fb80228163))) (q (q (w 0x4bc047808d094e 0x199c3df86a90956 0x8bc52b41198a06 0x206419985bb0b7a) (w 0x464315825104ba 0x10b472f863b09d6 0x29405880370f4e 0x20720a8c07f0fa6)) (q (w 0x1f4c05281510bd6 0x29603f80370f4e 0x1af417382390269 0x4641e881fb09d6) (w 0x2c405287dd01d2 0x1fc3e980370f4e 0x1fb203fc42d1cbe 0xcf2052c8030276)))) (q (q (q (w 0x8643e440b18ca6 0x740e141198f9e 0x48e03f812308aa 0x12da09ac3a916a1) (w 0x26d41b5415189ce 0x11d42eb415980fe 0x6b612387d282d7 0x18f20e1c1a919ed)) (q (w 0x3fc06341d980fe 0x7ee2c284c681ff 0x189206bc5ed01ad 0x86603f851315da) (w 0x10ea117c98b0be9 0x12cc6e986e9070e 0xb7e0938418849b 0x101a170c07f19e5))) (q (q (w 0x1572199c6830e3e 0x20721d0c00f0022 0x397c08b84a715fe 0xe7c24f84a10946) (w 0x3d41e843a59026 0xe8435086e507e6 0x152c10b8c4103e2 0x140c3928127074a)) (q (w 0x30420883e10e82 0x1d4c2e585e10b9e 0x10ea0f8c4dd09fe 0x1b8c07a837308ba) (w 0x128437a8e5f0cb2 0x196c1dd839f0746 0x204c09381f10d96 0x10441f085030e1e))))) (q (q (q (q (w 0x13742e780c10b96 0x196a0f8c4ff0ea6 0x2042029c05100a6 0xe844728763169e) (w 0x1bd437c86590016 0x4fc1dd839f0746 0xca40f186cb0cb6 0x14c0f88297017e)) (q (w 0x49c26e85030cce 0x4fe3f788130fa6 0x3a320f8c1cf10f5 0x1fc26a42178582) (w 0xe9616b861e8583 0x1f4a1d4c07f1021 0x1fc65f41e183c2 0xa5c1c943d78f4e))) (q (q (w 0x4cc0e14393887a 0x6f43e941c3826e 0xf6e3a487d2837b 0x10e21f3c6cf0f6d) (w 0x21a4331870d05ca 0x1d6c244893e85cb 0x12c1de874a87db 0x129c38783870022)) (q (w 0x19ac1f8c51307a2 0xfc428144038a06 0xea4075840287e3 0xff434343d787ae) (w 0x10945848a34880f 0x10e603f863b0a62 0x124c0ed868707c5 0x10e4212802f074e)))) (q (q (q (w 0x1b7419e43e38c76 0x1c3c5c0838706ee 0x347a1bbc503094e 0xf5c3d34439808e) (w 0x110e792865287af 0x375c5fa80fd0701 0x18ec0bf808511f2 0xe060dd83d700fe)) (q (w 0xdc1c080e317e9 0xf141d4438187ae 0x140c3338380888b 0x113674f84028703) (w 0x11161d484450702 0x280a244c69d0355 0x18ec1e88085074a 0x204474f8a35074b))) (q (q (w 0xe0401b845900fe 0x2042222c3d7088a 0x3a7c222807f0806 0xe0603f83811022) (w 0x2572032c0651af9 0x16143a840a98152 0x1b54388881e888b 0x360a172c2e50b26)) (q (w 0xcc004898301fa 0xf5c449809707ae 0x117c20144939522 0x4540bb84b7903a) (w 0x45628186670d12 0x1fc26a83a90926 0xf5c01b83810922 0x32c338449392ba)))))))) (q (q (q (q (q (q (w 0x2e6c5ee86bb084e 0x1d3c6bc80950906 0x18ec1028aa70a2a 0x28ac13d8a9107ae) (w 0xcc06c81988907 0x144654884d387ae 0xb9228ac0f7130d 0x1f74361845f01ee)) (q (w 0x1fbc1d487ff103a 0x124c51584830a22 0xe04248807f09aa 0x662172c3d7006e) (w 0x17840598d8318a2 0x45c06680fd0946 0x205440e80090066 0x224c40c83d7006e))) (q (q (w 0xdc24884d51522 0x2062066c07f07ae 0x1ffc40e87dd0be6 0x139438f8761019a) (w 0x1fc1c082e51022 0x187c2998602819b 0x385458581991c26 0x3346478ac507ae)) (q (w 0x1fc26a83d7006e 0x662172c3810922 0xcc28f841f18b2 0x257220fc49107ae) (w 0x70c28a448385ca 0x20543ee8a2d16b2 0x8cc241809f0fde 0x1af428186671022)))) (q (q (q (w 0x334172841f09d6 0x124403f84d51522 0x27e1eb80370702 0x2c2c5a582170331) (w 0x8a413f8c2f066a 0x334172809f040a 0xdc03f863b09aa 0x27e1c0849107ae)) (q (w 0x194a066c3dd19ed 0x11420180ef01ea 0x45c1c783e511c2 0x137408d803308be) (w 0x205440b8199103a 0xf5c01b851f1022 0x13fc3a084e50e3e 0x27c03f84ef0e62))) (q (q (w 0x11c32a411b8702 0x10e417941c38c42 0x70c22c840301c6 0x187a0e1c4ef0e62) (w 0x85e22c842f153e 0x3bc1dc83e50dbd 0x11410b8403094e 0xdcc40b800909ba)) (q (w 0x1c0c40a81c306de 0x224c408811b0332 0x1d041eb80370a3e 0x27c03f84ff0ea6) (w 0xe0440a411b8702 0x85e059847c8387 0x70c40b877519fd 0x65c1378dd90336))))) (q (q (q (q (w 0xf5c01b863b0236 0x70e04f84ef0e62 0x207400c81530011 0x40420184d508be) (w 0xdc06a80e301fa 0x87c00cc07f07ae 0x70c1eb80370752 0xa2416c83ee81ab)) (q (w 0x6640e3861f0c42 0x116422f881d164e 0x20441c083d7006e 0xc06a8007021e) (w 0x3b7202fc05f00fe 0x17c25380570946 0x354408806300ce 0xb0403f85030e1e))) (q (q (w 0x36c1f7862080bf 0x117c40e8b270332 0x1c087881108b2 0x3ec03f800301aa) (w 0xf5c01b805f0346 0x9d40e340078582 0x127c030824b049e 0x129c02b84a307c2)) (q (w 0x68c07d8147000e 0xdc31d800300be 0x1c3c06a881107ae 0xb0403f83810a06) (w 0x71c04b893c800f 0x940a0405f8c76 0x6c12740258c76 0x36c0128121002e)))) (q (q (q (w 0x9ec07d805f0332 0x117c40e8b27084e 0xf5c01b863b08b2 0x1fc06a88110702) (w 0x27c00382110582 0x5e08a8810800f 0x100c03f8e9f1021 0x1fc06a8811000e)) (q (w 0x9bc6968164800f 0xf5c01b80070326 0x2072003c0d50702 0x204422c845f076e) (w 0x354408844d00fe 0x9bc0fb401b80fe 0x3541eb80370036 0x1712003c381000e))) (q (q (w 0xf143108dd90336 0x27c1c08459102a 0xf944c2401b832e 0x1bf41ec82ad110e) (w 0x1cc440b881909ba 0x129c1de881509de 0xa5c79a85ca804b 0x207468a82f10bc2)) (q (w 0x100c40a80e3004a 0xea427f87530036 0xdc1c0809f000e 0x6e08d821307ae) (w 0x5e43108433008d 0xdc22c83c5074a 0x96277873107ae 0x38c4ae88d31219)))))) (q (q (q (q (q (w 0x64c40a80250806 0x18ec1d4801b0032 0xe0400383d7006e 0x3bc07a84428033) (w 0x21241f58281067a 0x117c3f886cd10c6 0x2d200dc81108ba 0x6a42e7804b07aa)) (q (w 0xa8c5ac8a2d0a2a 0x205c3ee87ef09ba 0x2054226845d1032 0x13fc3a985030cce) (w 0xe0400384eb0d7a 0x1fc00c8811013e 0x1f7409f8a2c800f 0xb0423f8815102e))) (q (q (w 0x199c1eb80370466 0x204404f83810a06 0x1c18a807f0032 0x2d641da83a4800f) (w 0x140c333863b01ee 0x9626c84590033 0x11e3f784fd00a9 0x1b2427286d10dad)) (q (w 0x2db43fe405f89fe 0x17a031c8390fd6 0x9dc04340679c3e 0x2d600383d7013f) (w 0x3561a081830e4d 0x1a08dcdff07ad 0xcac003413f865a 0xb046ff80b48283)))) (q (q (q (w 0x2d61eb8037000e 0x20445e686290229 0x1fc00380b50072 0x50409f8198822b) (w 0xf5c08a8903016a 0xac41774007800e 0x19ca05ac0070376 0x9bc2044115800e)) (q (w 0xe1c00a8864827f 0x55421d8c3705ce 0x1b4410684b3026e 0xbfc06485b30dd6) (w 0x1f8c2f887e88283 0x59600385fc82ab 0x1f740d1cc390795 0x1fc4088037016a))) (q (q (w 0x9b443b41c387ae 0x22ca0fbc1bb0332 0x8361eb803704da 0x1f7403f81a31021) (w 0x70c0cc826d0d4a 0xb041eb8087006e 0x16c155888e8347 0x18ec0c981b104e6)) (q (w 0xf5c01b800700fe 0xf5c04381a30327 0x1fc00b41a38582 0xf5c01b80b50363) (w 0xfa424a8664816b 0x454585895d00f6 0x36c16080b50a56 0x2d600383d70346))))) (q (q (q (q (w 0xf5c01b863b027d 0xf5c01b81f712ba 0x1f7206dc0b50332 0x6c208ac81107a6) (w 0x18424f40db81b6 0xaec00484491186 0xadc0da828315ee 0x1c03f8dd71cc6)) (q (w 0x18616083d7006e 0x2d40cc8e8f12b9 0x15fc3f3413f81b6 0x8820dac7db0fca) (w 0x140c33381b50c76 0x1fc408813f041a 0xf5c01b83e30c16 0x1c0308349103e))) (q (q (w 0x36c05a81990346 0x130c31b40618582 0x1840c980a8816b 0x22030c3d7006e) (w 0xf5c01b827314ca 0x284406c80fd12ba 0x299426940a99b06 0x299206cca2b04f6)) (q (w 0xf5c01b80330262 0x2415d890481b7 0x1d7c01e80950263 0x21c3ff80db0332) (w 0x1c16083d7006e 0x1fc25b8810810f 0x1c1be80e301b7 0x664515895c827f)))) (q (q (q (w 0x4fe1eb8037027e 0x230c1d6829514c9 0xdc31d80331126 0x2ba20c9c2c107ae) (w 0x101415d80fd0286 0x9b401e802d0012 0x60406c81930332 0xf5c01b8087027e)) (q (w 0xdc05480070582 0xd24594402d87ae 0x257416080fb068e 0x28605083d6810f) (w 0x174004840500f1 0xdc00381970836 0x1f202ec2c107ae 0x1e61eb8037044e))) (w 0x1e40cc81c700b9 0xbb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(3,1826931),(11,16644751542),(12,9187482970183260889143),(13,7018421899527984078438875140087897),(15,8191336271652905345139),(16,9187482951490087043161),(17,3283862732437419278342),(18,9187482947637366800439),(19,10589566137372479602730),(21,2957639),(22,9150643529080802590903),(23,8781708649256550039720),(24,7969898747490334834823),(25,824258249356419210),(26,1121528813870358728),(27,14966702233),(28,1581239),(29,1035949972367917177),(30,1058442131310518411),(31,122058341539954),(32,8670956121169920614514),(33,1139547609687761010),(35,14631256247),(36,842273745229897842),(41,58830448975883),(42,12281405466),(43,1540331134025130066),(44,999901933895573618),(45,1004398935513636999),(46,5132043911975608008832258797797510),(47,37783175091511413495488558),(48,127008559857850),(49,86447494243346121168486487),(50,52178486666293327997505573863945519126),(51,37783175123059151278137399),(52,50583642316829),(53,1288149352678916118),(54,986362543550120025),(55,1135026965348057115),(56,1117024661869609007),(57,9866182799),(58,139104395567159),(59,70730646814484620961644594),(60,1058472371236028589),(63,1827031),(64,15089945594790259646513),(65,126451555590243),(67,1139539913307799696),(69,508963386433069073),(72,121510666362994),(76,119859250954267),(77,6899902034917157068915),(78,1017931725836279922),(79,67405694986716855682695321),(80,1139543212648292497),(81,981886985562406939),(82,981890284365807643),(83,157242377297946),(85,2454461274771610029127131088437254),(87,1878139599186640988),(88,3431504264859693957126),(89,138555109056627),(90,1139544861982810269),(91,1117019166324744326),(98,886396504000112936418603008072),(99,1035946121862733938),(100,1441220608355999799),(102,4169171336137829072902),(103,8338914727845095194738),(104,8080642278820318175346),(105,950359589014364275),(106,869293695874343065),(107,37783396501995287946297384),(109,16644825110),(110,8855491099955487432747),(111,16913219677),(112,960732746783178471124440047654),(115,16107700271),(120,11437373171306787553299),(127,1035946122064060530),(134,12886392984),(137,95664692748314),(138,14362787854),(139,193522167414871),(140,9298276037809067155484),(141,122608499941533),(142,1612345298024603689),(143,129208120172658),(145,70427898954353883036696720),(146,75264524664632364552954030),(148,1072090531616993042837090254854),(149,4169364996969925386246),(152,824242853710446706),(154,67103463585864089290883211),(158,9150666050929243381894),(160,309521583074407217135866011670),(162,6287829244992428595538186706436102),(167,8486502191235264340118),(168,76171477274750968814780530),(169,986391134678147211),(170,614087779435349809391328755766),(171,138554573144282),(172,968390482211733654),(173,68725584355387),(174,9335174018562608398450),(175,71937727887666724293689483),(176,8634112156672665083962),(177,8634112154473641828406),(178,15168430261),(179,1292633708436086810),(180,91277847448039477437923375),(181,1139547609352052850),(182,282266651374322594358569009170),(184,15053083657681976754216),(185,14832279698),(186,9150666030035837517881),(188,136901748514982),(196,76473745605124526861295730),(197,1058472919313989746),(198,14905446625006609326090),(199,9335137999664885547226),(200,222104838832168),(206,11437526291494759424041),(207,71031291772857637833588850),(208,13208413748962376736809),(214,792727004046802990),(216,16644825270),(217,1139531116543623282),(219,6107389981),(222,10552596058884471709742),(224,72846008690382434041397390),(226,75264155639667351533183090),(230,891425031574052344718489616454),(234,131956898979905),(236,1949911),(237,1058472920589369458),(238,1499200),(239,1711436585461702685),(240,8892172917275247042606),(248,1360118426701742121),(249,67963150245879735727764341935806201900),(252,79724190687278),(253,9335174026811630264434),(254,1572912),(256,68727060791361),(260,4612194984013112729647),(261,623996741539576004203577925746),(263,7707625170971742303089255634182201),(267,14020660539473187987564),(268,972895723186774042),(270,1441278886633414721),(273,75264155662188648540119154),(274,1085496717779263661),(277,1121522765482598514),(278,76473745587105728426328178),(279,7121163845020806406158),(280,75264155635162102235725938),(286,11142342363015744405542),(287,747788327763868571996120236046),(290,1139513522344288370),(292,1058452027854938254),(294,15054083463945273401366),(301,35737282232337),(303,138553095757889),(304,563016478237270033),(307,309521281802300122541683277873),(309,1752057489169498129),(315,106114617385105),(316,36272091640022409817948212),(318,1121523315976364201),(319,9298240006267967332527),(320,50583642497083),(322,1585335796432035869),(325,139104932995288),(326,15089999664377422684209),(327,9187564043226314383574),(328,1121528813870399654),(329,8634112159971199967296),(335,307043890308155370335036063782),(340,999899734335611001),(343,119859250618423),(345,102816485367922),(346,508966138500620335),(348,102816619585650),(349,100617327632498),(350,102816350888050),(351,7505387883296789250697935456788507),(352,1827034),(353,837768498751094899),(357,1071953479478657070),(360,7708211985079540732558256110395490),(361,563016481593237611),(367,8191340705429785370646),(368,16174997679),(373,16175194158),(385,68727060570129),(391,1035948325248360595),(399,139099765014556),(409,157788307914781),(411,981868283596857368),(414,213311497658440),(417,9335174030111171895410),(422,1121514518407086194),(423,777520040665255826518918438959),(426,1441220604597829680),(427,9335174027361251942514),(428,21475369008),(429,4464630015532946874394),(430,8634076146574324023435),(433,7505115550093174195750185911320626),(436,1017933926738837618),(443,517970038348251223),(444,1581110),(445,284758549830683712087677796358),(446,100617461874802),(447,12885893175),(449,124258908258418),(452,113652235457531251960594505),(454,856740951137478704002324643846),(456,777444178356398158001060528134),(457,445904196563525654),(459,5801385708189526117335332621221975),(460,9187455941986816770182),(461,132506923524311),(462,1139547610090717298),(464,517972787932028935),(469,9187564043225642893426),(471,76473229078275515064361132),(472,1139547609352470697),(473,106114214764689),(480,16979919005),(482,16643727447),(484,287),(486,6107389966),(487,93700237342093039540494358),(488,180238),(491,1826968),(493,1058448727105191982),(499,1134990675088703512),(502,517963990832963649),(504,48384350674966),(506,34457559077345613054541842),(507,8671014676765061988487),(509,118211795902578),(510,120410819158130),(511,120410953375858),(513,5906292758),(514,120410684416114),(515,1121520566727778418),(517,33853944816841031007215656),(518,8781713157805120544907),(521,12214804545),(523,136905640812658),(524,8191340741713736687638),(525,139104664068210),(526,292760367212609574),(528,134155586912370),(529,134154512908402),(530,129208120270962),(531,71939572589096243238879400),(532,995394484165582994),(533,114856808354507320143347802),(542,47834259308566),(543,842271545871089778),(544,15705333875),(546,1139539913106628789),(547,134705409581170),(548,124808731189362),(549,23623073880),(550,12214534231),(551,139104933027954),(553,9664061462),(562,1693419988130267224),(564,1693419988130267192),(565,208915598770268),(567,119311441690777),(571,1657386792527921200),(573,9335169526510470668403),(574,208915598835820),(576,940939006552489657315124273203),(578,208915598835804),(580,30829305680793252013359110),(582,986406529451376754),(583,69823546729544850863652978),(584,15436898419),(587,824251650810200202),(588,9187564043226314096814),(595,753752),(598,175929444278319),(600,8338928240844812271730),(602,3173164278885084381190),(603,16643710998),(604,37480131907821365445066780),(605,139103053766856),(608,30790016974870),(610,1288079524898250777),(611,1139547610761887858),(612,1085496717511073962),(613,12766281925974237085811),(614,1121511768218574962),(615,986407080079573106),(626,413),(628,66528238829624),(629,432),(631,420),(634,130870426123698828936052778),(638,14631256091),(639,416),(640,138554573144173),(641,428),(642,999917328266371207),(643,424),(644,1085498365838975152),(645,1004403334030155945),(646,124259646742642),(647,124259109585010),(649,213014),(650,11437499287489785290790),(651,100061464420422),(652,986407080079966322),(655,837770147750289523),(656,9335174018015335997554),(657,75264635363105154784239766),(659,76473745654661923538010226),(661,136903694655602),(662,76473745587107379774406770),(663,16644243548),(667,8191345281052122964082),(670,8634076146022420242579),(671,175929981149239),(673,1017933926738862194),(675,9335174021861613166706),(676,91277847430033874484510734),(681,1121520564580032626),(684,16443482227),(686,517972787932479526),(689,63779392733266),(690,1035948325248606362),(691,1139547610090455154),(698,37783101318056363772248104),(699,1666430276203339874),(701,33853944816841031007174696),(702,1099009712664731762),(703,4612226513062419324993),(705,986407080079450226),(707,1099002568590942322),(708,6287836686234260446678971253407754),(709,1099002566443196530),(710,4126125166683064173642484422395012804478689324),(711,4612194984015327404079),(712,139104932921458),(714,9335151511563212128460),(715,963856092365529116),(716,111230473644551594700505136),(722,1139547611097555148),(723,1711506412973932636),(728,544997683224911928),(730,9335174027361318928498),(731,1085496717980836020),(732,3959832602),(735,1116998272918913128),(736,292766414593671194),(737,14020088509201847705651),(739,1049459124130234482),(740,921139219441970303187357958226),(742,4612203994514123972650),(744,891425033308082321392344514600),(745,986406526230118514),(746,58827831918639),(747,139104932790386),(748,1121520564311597170),(749,76171514195260711783161971),(750,3959832618),(751,26391433527334),(759,15790705693509902614543),(760,4575337528514627559512),(762,463901001410535438),(763,6107537434),(764,3959767066),(765,9003029023752843591794),(767,63225878470682),(768,118209782341767),(770,68727597662273),(771,569516196250901509626647462003),(774,76473745623133974548381810),(775,12483526678),(776,1017933924591100018),(777,6107389974),(778,71939166909345409331716210),(779,1135043459901522009),(780,463901001343385614),(781,75264635318068610969821394),(787,14631256086),(789,29058670640),(790,579423041849184339849221587059),(791,1121528813870129327),(794,4362534960),(796,108208048432992958997258247),(799,563016481593196636),(800,15972843606),(801,1135041810433212531),(802,68726725247041),(803,517946396431958042),(804,3947868972741845794834),(805,50031738937369),(806,9187464955233519591538),(807,264938815628590130272194052114),(808,1747572585400901649),(809,213856219643910),(811,216055242899462),(813,58830449360938),(814,222652312666118),(815,224851335921670),(816,224853617901608),(817,3449143),(818,14094344306),(819,3514655),(820,3547451),(822,100616656707630),(823,981890282352779328),(826,9335052420824926757018),(827,6899902032168378056819),(829,981904029939548275),(830,16912711768),(831,63779392602162),(832,1711436585663029293),(833,3383583),(836,12214525978),(837,136905573982361),(838,3547423),(839,481917599077490714),(840,36270136028414079079350296),(841,1121499123834781831),(842,4362461201),(843,58827831894042),(844,8670956105778502656114),(847,3186987),(849,1711504762094985308),(851,4612203968122623287321),(854,3547439),(855,3186995),(858,981884784526180375),(859,3210026233591258021926),(860,8634062633022300176498),(862,3547447),(864,106114953126063),(865,136352328237113),(867,3383611),(868,3416379),(869,517973337956999210),(870,1117012560395837527),(871,8389353560),(877,3547457),(880,3219787),(881,218258695880776),(883,222656742391880),(884,224306345467980),(886,173181470933100),(888,4612194984013515415599),(889,3285329),(891,3318099),(894,108203325485551235583762470),(895,1139547611030405301),(896,3187027),(899,68727262290027),(901,3383639),(903,3514711),(904,96723400707168341942870071),(905,3383643),(907,3514715),(908,508952941743734833),(909,7261682063566002567025611843829807),(910,4243233054552609906714),(912,1139547611097522290),(913,517972787999858726),(914,3514721),(916,8855491060922825105507),(917,623992510151619887963641053340),(920,3449191),(921,3481959),(927,3383659),(928,3416427),(929,3481963),(930,6457139642003507781767),(931,292764765326098446),(935,8670974120176542671014),(936,139104060407989),(938,3449203),(940,8191327264458147045523),(941,3506241),(942,72544035498902454085812246),(943,1058442131310518414),(946,999917328870465671),(947,9187564043226314358984),(948,8634076146022420430995),(950,96723363845204846925234282),(951,11437499269896189689875),(952,8191345281056015335538),(953,8338914727844826472562),(955,172627285393419),(956,32439418675226),(974,1044962122311065775),(977,1441214007528063023),(980,117659959230487),(993,8080516178031825715357),(1000,16644571318),(1062,12885827631),(1072,157236270161942),(1074,28110587807869520008265734),(1080,1414189110826254383),(1081,1035947773545725979),(1088,3099395317540793450536),(1091,544999334170386520),(1094,11142297321521979711530),(1095,71939720181063231424790694),(1096,100617059221639),(1097,100617059246215),(1099,66524816007216),(1102,7583834159),(1107,11437526296992653131814),(1112,139104396075240),(1113,136905372786864),(1114,136904768675993),(1117,864759304283488283),(1121,120407060603014),(1122,1396163716999209010),(1123,13356577748428912345130),(1125,707150362641645626),(1127,3481903),(1128,8120705080),(1133,9335052420824927125704),(1134,3416445),(1136,213310893555784),(1137,50583440990256),(1149,13208413754460270542886),(1153,131954348728473),(1155,1035930179346415643),(1159,1085498366912831664),(1162,9298023770806375309376),(1163,16106659887),(1165,19646963250823611354791942),(1167,9335137998015013798062),(1168,8486484158686758821927),(1171,131957099831405),(1173,16040878255),(1174,1918659564040838266886),(1175,32340684347767820887670790),(1176,11142315338119445266446),(1177,109412029908191688335450154),(1178,9150639008432972570679),(1181,13651153631026661179442),(1186,13208332681418425950255),(1188,209460924923930),(1191,1179761),(1192,16175054894),(1194,111834973357709642949214290),(1198,1966224),(1200,8191345281055680061587),(1205,132503030800430),(1208,307042983687456023622700843014),(1210,138546586230899),(1213,1711436585461702748),(1215,1085496717980688557),(1217,8892389088408227872910),(1220,136903694131305),(1222,1080995317913796655),(1223,17833685210871661313736710),(1224,138555110105300),(1227,16712106089),(1235,1121530462131003561),(1246,999919527894032538),(1254,68725584314442),(1256,8634076146574324023500),(1258,175930249584696),(1259,157234122432534),(1261,1085468127255675049),(1262,8892402629997260972201),(1264,9298212957725321977899),(1265,1121528814340202672),(1273,1117012566838542363),(1289,138555109671094),(1290,9187564043219535364161),(1291,102815948431406),(1298,8486502191785355919560),(1302,157236001693722),(1303,13208413754460270772294),(1304,14161469587),(1305,15772475614),(1306,136904701575337),(1319,8670969634721743126733),(1321,8191322758107928641671),(1322,16175161566),(1323,1121528814004240556),(1324,8191340772507713495179),(1325,11677868097),(1329,136905372827879),(1330,1058442681200550027),(1333,8389140528),(1335,172627285393437),(1338,16175128798),(1339,1135039612953878729),(1340,1842129483595890698),(1342,195164521971718),(1348,1540348726211133462),(1349,12282150963),(1352,1058470171944280203),(1353,8523395679382683443335),(1356,1085496717980573866),(1359,1666466560019808338),(1361,1022605575950266458566918889514),(1378,1085496717980950733),(1379,26038927377),(1387,8670960626972128403595),(1389,1071983720075436198),(1392,3408064),(1399,1666466566462398514),(1403,121510733349021),(1404,32038452888361113923944458),(1405,1080983769819512859),(1406,1139544862318362829),(1410,136903762043084),(1413,136903761952921),(1414,136905372786904),(1415,136905372664009),(1416,160950038792278780000107315206),(1419,139104932921525),(1427,136905372663977),(1428,1139543212647940268),(1435,157233853972505),(1436,1067475172176052429),(1443,819738705199775883),(1452,157236001693710),(1455,36272091640008665385730100),(1460,157244794028054),(1467,896368328807712184897381171210),(1471,136905574113449),(1472,12618090910408166268998),(1474,139104932790453),(1483,116009685147786),(1484,842273192118280246),(1485,1058448728716075162),(1487,224854087524358),(1488,1441220608355999797),(1490,1747432393037717551),(1493,1819489987075645487),(1494,102816485294234),(1500,981904030141407378),(1501,1121528812863652044),(1504,12953387165),(1510,12953542824),(1512,157236269916174),(1513,9335052420824927109274),(1515,8191327264457341853834),(1517,8191340776356541169818),(1524,8486502191235264069766),(1529,562985691509047338),(1533,1135039063399309484),(1536,31131758528153741401669642),(1540,11437499272096421175334),(1550,1414162722278776874),(1554,13651113095330943262770),(1560,9664061455),(1564,12483526683),(1565,1080966175620202523),(1566,12013895848),(1568,17531121683048928624328710),(1570,824256600088977543),(1571,132506990272685),(1578,139104395583661),(1581,106114483200145),(1587,8634076146023963771018),(1588,968374537145409671),(1591,138553096110173),(1598,67103352950441142543122578),(1601,96217066512527),(1603,788223404620783751),(1608,1121530463741853863),(1611,8670969634721742692491),(1621,1121528814339752105),(1633,14362542169),(1635,8597218688323234226386),(1638,15772401839),(1641,1121518367436062921),(1643,15503966383),(1648,106114952986769),(1649,9187397371002539376776),(1651,119311374590104),(1652,106114214731921),(1653,175930249584688),(1655,21475369016),(1657,16175055023),(1659,1697181528371671154694),(1661,102265051635847),(1663,13208386729564038815782),(1670,12282093703),(1688,132506990764208),(1692,842273747646120104),(1700,8670969634171383144587),(1720,68727597850716),(1724,71939166783244619765596315),(1726,11437499272096421175318),(1729,100617059377302),(1731,126456051392551),(1732,100617462005907),(1737,1139547611097530544),(1741,9150620988537844391975),(1747,1396163716999208998),(1753,1819518574713471015),(1754,118207768879242),(1755,222654258888719),(1756,16711065689),(1761,157233317101585),(1763,222659493994568),(1767,226507784462384),(1768,98967926202513),(1769,224308761436232),(1772,837770148085809267),(1782,213858971246598),(1791,106114617417881),(1795,792729753094307879),(1797,213858702778378),(1799,532528),(1806,13872496542763753201720),(1807,68727060570159),(1808,891425031574052344718489354278),(1810,172629432950834),(1813,767614100285683728870908674075),(1814,2176950012070290743302),(1815,8276109519629990815796426610901030),(1818,139104396075184),(1819,532536),(1820,8195009592078595304595239553302568),(1822,950361788171845811),(1824,1918673077040220094479),(1831,132503232192657),(1844,1010267275345448851108805279782),(1851,842267148361449518),(1852,1139547611097522381),(1856,157244525559822),(1863,136905372786861),(1869,824242854582960266),(1871,12214525975),(1875,16912711773),(1877,138555109376087),(1883,106114953125934),(1892,8781474434036165386382),(1895,16980074664),(1898,1085466478122467473),(1901,1117015316020772951),(1913,102816619348082),(1921,846853145309220565352855535689),(1930,981902378725490711),(1938,1558304301049856011),(1943,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e40cc848b0cc9 0xb040308007005a 0x1b44385805680fb 0x944018835908b2) (w 0x93c1b583e1172e 0x6cc21182d5084e 0x1d4422282cf0aae 0x106c1eb80370c76)) (q (w 0x1e40cc8165000e 0x1ffc03e80030582 0x17404a807f1022 0xdc030802d0142) (w 0x2072018c08707ae 0x6541a5405d822e 0x18401680790062 0x207428e85be80f3))) (q (q (w 0x15542fd407d902a 0x206204ac0070c62 0x1784050806100fa 0x101424f8095016a) (w 0x9cc53280090286 0xdc043805b000e 0xc40ca84c307ae 0xc61608079005a)) (q (w 0x1fbc40e845f0281 0x1ffc40f807f1022 0x1fc4088e9f0fba 0x16d2016c031005a) (w 0x175c23c8b0b0b0a 0x260a018c00707ae 0x2064042852b164e 0x100c18183d108b2)))) (q (q (q (w 0x1e341eb8037000e 0xc440f807f1022 0xc601687ff0582 0x81c30e84c90a75) (w 0xcc20b84791616 0xdc00381950a56 0x4c2019c3d70582 0xf5c4498007007a)) (q (w 0x664139850a807b 0xf5c01b8033007a 0x148c2238a90807b 0x66415d82250012) (w 0xb040038d8305e2 0x16e1eb80371126 0xf402d80e30061 0xc601680610066))) (q (q (w 0xb41eb80210805 0x1fc40880311d3e 0x984535402d800e 0x1e340cc8c55103e) (w 0xdc4ae87ff103a 0x38c6c1837d07ae 0xf5c01b8007096e 0x2052018c07f1022)) (q (w 0x320c0e0403380c2 0x17c418580d6807b 0x206444385b107b2 0x207422f8117007a) (w 0xcc0cc82130ffe 0x1fc40885030e4a 0xc416084e70c22 0x38c1be80371b06))))) (q (q (q (q (w 0xf5c030802d01b6 0x57a018c1b1000e 0x18ec0498dd11d92 0x9ac22d8ac68067) (w 0xf628186670806 0x38842a282cd08f9 0x15fc5f982650622 0x62440f8a6b13aa)) (q (w 0xa5c0cd86c50e76 0xbc4179865d0332 0x38c07780f51b06 0x114019878d007a) (w 0x20543f788170012 0x1b6c3b587310ffe 0x44427584e509de 0xb6c305807f1022))) (q (q (w 0xb427386110bb2 0x224c160800700c2 0xb61eb80370062 0x15c20184350a2d) (w 0x204400383d70042 0x1fc01685030e1e 0x3f477940218062 0xae40a98c450012)) (q (w 0xb041eb8037000e 0x1fc76d8810805b 0xda018c021005a 0x1fc40883d70032) (w 0xdc1f880248033 0x1fc40880f707ae 0xb43ee801908b2 0x108a00cc0210062)))) (q (q (q (w 0xacc16b8bad092a 0xdc10282c1000e 0x27c01b402187ae 0x9600c82c107ae) (w 0x641eb8277006d 0x941988eaa805b 0x20441eb80370236 0x2572018c01900fe)) (q (w 0xdc01882770c5e 0xda019c01907ae 0x9400c83d71bfe 0x2fec4878120804b) (w 0x10342248ad70852 0x2e6c04b810f1522 0x1d3c6bc81af03ae 0x924197827100e6))) (q (q (w 0x18ec01082050332 0xcc401c82c1000e 0xdc00c832d00fe 0x86012802d07ae) (w 0x19f43338459072d 0x8427385530a06 0xcc41968031065e 0xdc0038033004a)) (q (w 0x6401c881107ae 0x29f4271400780fe 0x1ee40db87e08033 0x1c53a40218fb2) (w 0xb60038ccc804b 0x33ca018c11f1021 0xde3e98033800e 0x28ca018c0f70061)))))) (q (q (q (q (q (w 0xd6c3ee403d800e 0x1ffc3f784fd103a 0x18648b87d280b7 0x335a039c25f1031) (w 0x12943734079800e 0x1b0c31a407d8322 0x21e003863c80ff 0x2eac3808f031b8d)) (q (w 0xc1c38784af174a 0x38dc3ad8a6b0c0a 0xb43e9409588be 0x27e6b8881e812f) (w 0x1a3a050c1e90631 0x236c093839f1266 0x1c1f081ed17a6 0x4b43bc8cee8153))) (q (q (w 0x1dc205ac4e50da2 0x129c28984a3024e 0x9e424240d7800e 0x366272876b0c8a) (w 0x9345af86810cc1 0x117422d80d90966 0x49c17d82f70832 0x144c71b876b0e1e)) (q (w 0x1c07b84e50a06 0x36e1ae800881b3 0x3ee012807900c1 0x204207ec0790fa5) (w 0xb7c289410f8ba6 0x3ec3ff411b800e 0x234418687a681f7 0x4866f68ba4823f)))) (q (q (q (w 0x63a098c17d06b2 0x6dc3e3413f8b36 0x224405b41419062 0x1fbc0a086970fa6) (w 0x264010806b01c6 0x1c07d85030cce 0x506300803a8043 0x181a05bc007016d)) (q (w 0x115422880b71122 0x19ec5294143800e 0x50c00380b7000a 0x140c3338b6901c6) (w 0x100c43086cc8287 0x2c20afc5030cce 0xf345c0808d070e 0x204c25385030e1e))) (q (q (w 0x30f417640b18fa6 0x84405881b913b6 0x6c1a480b70006 0x38c28187170cce) (w 0x20440af80ef01ea 0x50c07d8491027e 0x843f787dd01f6 0x6e07d8491027e)) (q (w 0x3ec2488ccd123d 0x30e434b4021800e 0x1fbc4a880b1902e 0x1b2a05bc0070042) (w 0x20540f684dd12aa 0xf842778755102e 0xcc3e9800713a2 0x843f780b70986))))) (q (q (q (q (w 0x6e07d801b08f6 0xb6c71a825100fd 0xb6c02d40218036 0x24d426e884080b7) (w 0xf842e78e370a7e 0x1d5427286d113a2 0x1efa03fc00709de 0xa8c05a807f0986)) (q (w 0x8402d847b0fde 0x91a00dc0fb0036 0xafa010c7d303c6 0x381c3e9405b87c2) (w 0x2de003814080ff 0x100c07588930f4d 0xec05b881108be 0x14fc3ee40b7800e))) (q (q (w 0x206444e87d3016e 0x1394368801b103a 0x102c23e401b81f6 0xc2c259840a816f) (w 0x29ac5d0848508fa 0x207440f80b313aa 0x1dac36885a90a82 0x3892075c01b09ca)) (q (w 0x1b1c38988dd0902 0x11a2077c6d10da6 0x1dac2318467041e 0x178c27288870ec2) (w 0x1fe43fe87f50a3a 0x16bc23e413f8ff6 0x20642728a6b0ed6 0x3ac40f881d0bc6)))) (q (q (q (w 0x9841ef40eb8036 0x371c707863f0ae2 0x50635886b30de6 0x30c0a0853f054d) (w 0x1d545d083890b96 0x16a436d87610e62 0x178c2b184e509de 0x1fd40b0813f09d6)) (q (w 0x30e3fd87f70ffa 0x153209fc01b103d 0x2da0a0c1e90ae6 0x1dac25983070616) (w 0x139453586051c6e 0xaa4623888e816f 0x1a5a0a1c0070b3e 0x2dc0a187d31c5a))) (q (q (w 0xc2c23e85690436 0x38dc3b58251060e 0xec00584e514d6 0x22020a1c0070b52) (w 0x1a040b187e30712 0x12bc17f83070616 0x1d843b587310966 0x13bc3028e37016e)) (q (w 0x178c0a185e309ca 0x30c2d4813f103a 0x2de07d801b01d6 0xa34061c3d91ba5) (w 0x2124427897b027f 0x21120a1c4e50ed6 0x13741c4415f8b5e 0x57c169883d1102))))))) (q (q (q (q (q (q (w 0x11f425984af0436 0x50c2f18ba10c0a 0x207c53589d5039e 0x1b443b0876b0e62) (w 0x3ec05b84e509de 0x295200dc0eb0036 0x6c3ff40b7800e 0x49c24e80a48037)) (q (w 0xa7432440eb800e 0x50e28985b90176 0x130c33a805b01d5 0x49c052812d0f7a) (w 0x1d0427787550fda 0x8202dc00715c2 0x178c23e402184a2 0x5dc1f08a88814b))) (q (q (w 0x128c098849b0ee2 0x1b4468844b060e 0xcc01d87d30016 0x139438f86d1024e) (w 0x1c281870f0cce 0x1b4429f87e28017 0x1c44273406d89ca 0xf7a075c7dd019e)) (q (w 0x1bec21b836f0ca2 0x3d424d8ded07c2 0x45c20c84a3077a 0x1b4075881108be) (w 0x1c7c36881270016 0x16a4281870f09ca 0x207c00d80fb000e 0x2e27e87ef103a)))) (q (q (q (w 0x1c1ff86750f7d 0x1c15482f280db 0x3ac0aa817481d7 0x13a418381310fa6) (w 0x10dc1c384b9082a 0x3dc07a849b07c2 0x128c1de80e302ee 0x204422f81170832)) (q (w 0x1b44096847f00da 0x1c3c33384e50e3e 0x49c3f7881d0a06 0x2c07d801b09fa) (w 0xea005c81f000e 0x1e9a036c0070212 0x3ae18680eb0202 0x40607180f7021d))) (q (q (w 0x1fba087c4ad1031 0x2074209800b00aa 0x45e5d58e0e8017 0x284a06dc00701b5) (w 0x5560058623008e 0x12a436784590431 0x2e846db811682bf 0x54208bc4e50da2)) (q (w 0x1f3400484bd075a 0x1dc40828109023e 0xffc06885d3091a 0x1f4a068c007024e) (w 0x38dc01d809501d6 0x2074408847f000e 0x3ec311812d01a2 0x2c3f781550036))))) (q (q (q (q (w 0xc1c05d816c812b 0x144c2dc85f9039e 0xb6c40e8a6b1c6e 0x2c00d87ef012a) (w 0x207406487dc8037 0x2c00d84e50da2 0x3c94705400b8ffe 0x2561478b0c8037)) (q (w 0x1872064cb270755 0x6ec6ec40d1882e 0x7b42e040eb970a 0x9743f784fd102e) (w 0x1f74075803d0fa6 0x9440c800b055e 0xa0426b837681d7 0x204427688130fde))) (q (q (w 0x194c19e844a820b 0x1c9443080e50046 0x1b64046808f0d06 0x13f43d387470da2) (w 0xf6412e87a30fde 0x39615787dc8047 0x170447181e500f9 0x1e9c0118309060a)) (q (w 0xf6412e87ef09fa 0x1164409881907aa 0x11d401280790fa6 0x1132011c00b01d6) (w 0x8c082407d88b2 0x37c077821c8047 0x204c40c87ef103e 0x8e012802301ca)))) (q (q (q (w 0x15a43e989970569 0x1c227835719ae 0x12ac021831e81d7 0x3ac40882810946) (w 0x2dfc40987ef1032 0x940118073089e 0x4740a140238016 0x13bc26e87311c6e)) (q (w 0xd32039c815102e 0x34c42de85810a66 0x4cc60040eb8b36 0x41c06340ef826e) (w 0x7ec58285d6818f 0x41e29685d6820b 0x47e3af8ec90331 0x207a072c04701c9))) (q (q (w 0x50e0b5812d82be 0x4ec04881050259 0x204474f86128123 0x39440987ef0122) (w 0x4b2048c0470016 0x1fbc09d84e7045a 0x199c0838062820b 0x414408815b0a06)) (q (w 0x39440984e70fde 0x11c011800b0122 0xd42388b0c8047 0x2c341d38b04806b) (w 0xd60038035093a 0x278a023c1bf07ed 0x110404a406384a2 0x2c12048c5291162)))))) (q (q (q (q (q (w 0x230a04ac28b1cf2 0xd62948035008e 0x1f4c0f680630839 0x205c148879d0336) (w 0x285475380350882 0x14a42ce8095103e 0x207c0318cea806b 0xd427280910da2)) (q (w 0x1fbc00580230b3a 0x11e66b8060806b 0x175a01ac03503a9 0x2ce453140618a42) (w 0xd9c238848e80c7 0xff40e2409186ca 0x6fc0c58adb06d6 0xe9c1d681db0012))) (q (q (w 0x9f430885d9005e 0x4d2017c5a1084a 0x230a04ac007028e 0x1c1ff87711526) (w 0x2a8c1288dce81cb 0x1c3b384db1166 0x128c75380e514ee 0x207c3e98a1503da)) (q (w 0xbc40b872119e6 0x128c47140e5800e 0x2c5c28d82b4820b 0x10c26381990ad2) (w 0x11643e9825d020a 0x113c2eb8b7f00f2 0x13843bb8b768087 0x2d7c39686f50592)))) (q (q (q (w 0x12cc2578dc70dc6 0x23742d3847d07b2 0x1b4436986c70e7e 0x10c40f8927043a) (w 0xbc40b80e51032 0x182c27687ef006a 0xbe011847f0016 0x2b142b28b051775)) (q (w 0x11b451240358922 0x2c3a021c00707f2 0xa7407740e588e2 0xd440b85d51262) (w 0x383c0be8253024e 0x1ab428186670fde 0x205401987d309d6 0x2a454f40358016))) (q (q (w 0x205c25d8afd09ba 0xa2c48f8471160a 0x482054c7d30fde 0x8dc5f985f9053a) (w 0x2a4077c81f14d6 0xcc3e98035011e 0x1d543f788150922 0x2c570874109de)) (q (w 0x1cf42e882f2806b 0x199c1e88a7901c6 0x41627787310a06 0x166c54c8a570b79) (w 0x21c418c881703c6 0x94409882c5053a 0x1fbc1e88e0f01ea 0x13ac33485030cce))))) (q (q (q (q (w 0x5dc20141078016 0xa2c48f845900e6 0x3bc3f784910016 0xcc3e98107011e) (w 0x124401180351022 0xd63f784e50da2 0x2fa41f08a8b0b9d 0x13bc3aa83d101c6)) (q (w 0xf0461c4073800e 0x3be28f87ef00aa 0xc0c02a813319ed 0x1cc1d080ef103e) (w 0x114548881709ba 0x124411986010012 0xc3c40c87ef102a 0xd440c802314b6))) (q (q (w 0x19d451882c2808b 0x802039c0070dfe 0xbc4039881f0186 0x3d40938c39173e) (w 0x1fbc1e8817d01c6 0x1ce40c85030cce 0x1d5c1f0845b0b91 0x5dc6f686750806)) (q (w 0x1d543f781271872 0x30e003862309de 0x205c26e83a100aa 0x1fbc40a860b005a) (w 0xd4022881100e6 0x3be0058023005e 0x33dc12683a103e5 0x98c09b813302ee)))) (q (q (q (w 0x29ac181820100aa 0x8cc03980ef103e 0x1c3c3f788150046 0x2c27586690a06) (w 0x11440880351032 0xd440c8a5b005e 0xb42734035805e 0x168c08f4045873a)) (q (w 0x13446698af680ab 0x114115849b137a 0x2572039c00707fe 0xc6a02ac08500aa) (w 0xa5c2f081270dda 0x1c1c184210936 0x4241cc862081df 0xffc2e985c7137a))) (q (q (w 0x205a07ac0c7000e 0xd640f6825101d6 0x1a0c36486d1063a 0x2b2075c7ef0d0a) (w 0x33ec00e807b1c9e 0x2145f4845702b2 0x3ac0bd817d01c6 0x3d4093825b0f1a)) (q (w 0x133411580330fa6 0x186a00ec00707fe 0x1c1ff844f0a42 0x1a1402080ae80f7) (w 0x424251817f0012 0x30e42e9877101c6 0x1852056c007024e 0x9443e983691256)))))))) (q (q (q (q (q (q (q (w 0xd642568009052e 0x1b2436881090636 0x5f4342868302ce 0x2b63f78819015a) (w 0x243788041102d 0x174c03981090fa6 0x31c3f781271872 0x1212020c07b103e)) (q (w 0x178414b84a31292 0x249c2c3838301de 0x1ec40f83ff09ce 0x5ec071814e80e7) (w 0x1543e985ef0cce 0x1ec056804100e6 0x31c266801d1032 0x1c3f7800b07fe))) (q (q (w 0x66423c860c803b 0x17641ce83490a4e 0xd0c14584e70162 0x2c01987d30fde) (w 0x8d453c8e2e8083 0x13d40f681eb046e 0x207c535825704a6 0x16a401987d30082)) (q (w 0x13ac3f782db0c16 0x13bc39885030cce 0x8c01a801d1022 0xce005802f102a) (w 0xd946738095092d 0x130c2eb859502ba 0x15f414b8a6f0f7e 0x114016863d080a)))) (q (q (q (w 0x296c00386ff089e 0x10640c87ef0016 0x240f18d0d0495 0x325c27a85370b46) (w 0x98c2518ea70fa6 0x80470f881704a2 0x10440f857f14d6 0x13ac33480331032)) (q (w 0xbc01a87ef003a 0x2c16d80230c16 0x2a440a401d800e 0x1244277875505c2) (w 0x204403e828a805f 0x945708741005e 0xbe0058023003a 0x1a2a019c05f1095))) (q (q (w 0x1a9c2e587a70bc2 0x1f7440f84dd0546 0xdac5628817102a 0x1d5407280430fde) (w 0x8201ac49109de 0x2fcc042819b1b0e 0xa8c5ac851514d6 0x20443f787dd103e)) (q (w 0x199c331802f006a 0x2c012850309de 0x11c010c01d0046 0xf8454f402f800e) (w 0xd60038a250c3e 0x2c145c283b10331 0x2d43df8349075e 0x2ce431b4041800e))))) (q (q (q (q (w 0x173c2f083e10b2a 0x10440b84dd0b96 0xa8c40a87bf0986 0x843ee87ef016a) (w 0x7401184ef0eaa 0x1c005802f0922 0x1942bc84768083 0x1374278892d0dd2)) (q (w 0x30c40a88191b0e 0x72c00782f70cbe 0x145471b804b0266 0x1f7407b8b59145a) (w 0x104408844d0fde 0x1d3433386630cd2 0x139428184ef09d6 0x8c005860b005e))) (q (q (w 0x1f72017c021003a 0xbdc38c4041803a 0x80453589d5095e 0x1394368881f1032) (w 0x8601780210082 0x19c100813f14d5 0xbe3f7881f1032 0x10602581330199)) (q (w 0x2441ff80630461 0x15fc40b4043800e 0x1094021881f1032 0x8c30580cf00c2) (w 0x10e0058021003a 0x29ac10080810499 0x175c40f88191c6e 0x46c28184590e1e)))) (q (q (q (w 0x204401287dd01ee 0x8400e80230086 0x3dc31340438016 0x72c24440459022) (w 0x1e441d98bc0808f 0x1ad202ac86100d6 0x17e22c847507ce 0x57c3df8345103d)) (q (w 0x1fbc40984fd036e 0x11601c87dd008a 0x29f2031c007149d 0x17742e584df03d6) (w 0x1d5415180b30baa 0x36dc71c406589de 0x191c0be871d03ca 0x6743aa85030cce))) (q (q (w 0x19e15184ef0cc6 0x19403383451871 0x3b407980790fa6 0x19e3f7881d09da) (w 0x1a6c0d5834500c9 0x30e4180800f0cae 0x1304174804b0266 0x198c03383d10a26)) (q (w 0x20743f782a309de 0x335c089406589da 0x174c09387ef102e 0x38c01880f71022) (w 0xc6003804500ca 0x123a033c45f0235 0x1dc44de8459097a 0x19c40883ff01ae)))))) (q (q (q (q (q (w 0x1c28981271872 0x1140328031103a 0x1a2c57784508063 0x11c174406588ea) (w 0x11e1518d7d0266 0x3a440880650f4d 0x1fbc15180e301ee 0x8ec18c4065800e)) (q (w 0xba4025800f008e 0xa8c03283d10a26 0x198c3aa86690fde 0xc427684ef09d6) (w 0x1e9c23a84ce80d7 0x38c07b80e91022 0x7b4013817a80e7 0x2ce440b8127024a))) (q (q (w 0x8c426d8425137a 0xffc06780610122 0x1fbc66b87d30072 0x316c0cc4027800e) (w 0x1164618852b146a 0x204408d83d10c1e 0x335c3e98073004e 0x1c022803100d6)) (q (w 0x2052013c0390fba 0xa8c38e8e2b034a 0x13bc33181ed06f2 0x9c40b84eb0d5a) (w 0x11610488428063 0x96412a898f05d1 0x4dc0228169034a 0x1862308312808b)))) (q (q (q (w 0x19c0f88c1d0d8a 0x1143ae8db70832 0x205c0f6803906a6 0x19a435684ef0cc6) (w 0x4cc09380f709d6 0x199c5ac808f145a 0x11600387d30a06 0x1ae12c8255131d)) (q (w 0x5a40d282e91876 0x23c02283450f8a 0x28b45ac89d7026e 0x204440b837901ee) (w 0x199c3e98031019e 0x1ab427786630a06 0x9c01c84e709d6 0xe405186968063))) (q (q (w 0x11601887d3102e 0x1ce428815f1065 0x1864715808f00d5 0x4dc57d8169034a) (w 0x13bc33181ed10e6 0x11434b84eb0d5a 0xc43e98817004e 0x11609188b48063)) (q (w 0x294420827708ea 0x241c3d6856b0306 0x13943b580271086 0x10441f940799022) (w 0x137403ec5cf0b96 0x3a45cf870900f2 0x1d5407180f701e6 0xa8c099813b09de))))) (q (q (q (q (w 0x15bc0f486ca80f3 0x11c26e85cb1b66 0x35f4174800f0cba 0x198c119807907a2) (w 0x4cc09b84ef0eaa 0x18e400040478546 0x178420883f30e0a 0x5042e785cb0b12)) (q (w 0x20f4428836309ba 0x1cc433182a3008e 0x13fc3a084ef0eaa 0x4cc09b813b004e) (w 0x14ac360835e8003 0x241c3d688410306 0x128c2354047804e 0x1dac2a7839f093a))) (q (q (w 0x15ac27f874109ca 0x16243834079800e 0x198c03c831703d2 0x49c099813709de) (w 0x11c40c8817103e 0x19c20c845908c2 0x4067881101ee 0xc440b84e70072)) (q (w 0x1c093802706f2 0x1dac6e9842a8003 0x22402a404789ca 0x11c5cf80f307a2) (w 0x457d806f07b2 0xde428186670276 0xe42ff80ce8003 0x57c42140479022)))) (q (q (q (w 0x1342a74055905e 0x1d042b580cd009e 0x140c333817d09fe 0x17c13b804480df) (w 0x2382022c0e30072 0x119c23183f50036 0x60c02288570be2 0x1edc2fb81b70f9e)) (q (w 0x205c2ff806f1072 0x199c51687170466 0x3a407980ed0a06 0x11c02a80730a26) (w 0x139c0008a2d1022 0xde428186670062 0xd144834001804e 0x1624062401b804e))) (q (q (w 0x152c0f483bf0b56 0x12841c2839f0aa2 0x172c1f0841117a6 0x198c15184dd0b9e) (w 0x1d0427787550e62 0x13ea022c00709fe 0x6a41b982e90726 0x10427787310cc6)) (q (w 0x33c40880f716b2 0x140c3338039008a 0x1060938133026e 0x6c02083451875) (w 0x6e013823309ce 0x6e00d83450131 0x204c1c680d50f4d 0x140c38b86670466))))))) (q (q (q (q (q (q (w 0x3a4023833f1032 0x28b428980ed01e6 0x140c33380010036 0x205c01384e706f2) (w 0x6e01680018062 0x6a41e8801111f5 0xb6277873101e6 0xc6277875500c9)) (q (w 0x73c49682f91039 0x18642fa8c0903ca 0x1c2403e84df034a 0x5dc5cf80310e5e) (w 0x1d542a081370266 0xf3c07b80f308fe 0x13bc33182a30002 0xe4013801b0fa6))) (q (q (w 0x61c11740318bfe 0xba43c881770d6a 0x21cc57d89210116 0x198c3e980390276) (w 0x17fc151802709de 0x2232018c01b0062 0x2064020c31700d6 0xf4404783cf102a)) (q (w 0x198c09381370202 0x11627586ad09de 0x128c031846f0f4d 0x133c1ff8459094e) (w 0x28b407180e91022 0x140c33380450a26 0x27cc28d88b4808b 0x38b427182f909ee)))) (q (q (q (w 0x79412c872f05c6 0x18642fa8b9f062e 0x5dc0798f150d6a 0x21cc27787310cc6) (w 0x4ec01c80271242 0xba40478040808f 0x2bec490804707a2 0xe409d813710e6)) (q (w 0x13ac35684ef0cc6 0x50c3d34041804e 0x147440e40479026 0x20646c3804709ee) (w 0x642778731102a 0x3cc074808d1022 0x144c0be8a2d01da 0xe401880450082))) (q (q (w 0x199c3e980010a82 0xde4013801b0a06 0x660038cf30003 0x20ba00dc2a30ba9) (w 0x49c0bb81010c32 0x19c35f80608063 0x37b40e788110236 0x5a4067829905ce)) (q (w 0x205427e83cf1b0e 0x13bc331803906a6 0xf4404784eb0d5a 0x7b400d813b0062) (w 0x9c2738697004e 0x205c00c83790fa6 0x1fbc003800114aa 0x3cc07684b48003))))) (q (q (q (q (w 0x23c1bd401981ee 0x13bc33183d105d2 0x6940478144804f 0x19740c640318096) (w 0x18642fa8051042a 0x10607680f302ee 0x1af40bd803102fd 0x37c02e40318d1a)) (q (w 0x1c2008758808b 0x20744ba8c248097 0x38f41ce4055902a 0x33c408405d8ace) (w 0x186003845480bf 0x1272032c00708ad 0x1c250406b800e 0x1e6003845080e7))) (q (q (w 0x26f203ec0070ec9 0x1c2584081800e 0x22e00389608113 0x2f6a048c00714b1) (w 0x1c46d4095800e 0x28e0038bd68133 0x2fa2052c00718f9 0x1c66340a9800e)) (q (w 0x2be0038c66815b 0xea058c0071a91 0x1c09e403b800e 0x7e003801e816b) (w 0x1412061c00706b9 0x1c31640c5800e 0x356003853c818f 0xfa06bc0070ed1)))) (q (q (q (w 0x1c105403f800e 0x3ae00382d081cb 0x162077c0070e55 0x1c3b84059800e) (w 0x3d62d187d2800f 0x1f4a083c2050fa5 0x80c3e941098372 0x24e04987d28227)) (q (w 0x1f4a04dc09b0fa5 0x15f43e9411f990e 0x48e63487d28243 0x1f4a092c2330931) (w 0x8cc06b412d884e 0x4c60a987d281af 0x1f4a09ac19f0fa5 0x9143e9413b84fe))) (q (q (w 0x4fe3a287d2827b 0x2a0a1c0b712b9 0x43ff400b8002 0x20640a3c89d028b) (w 0x3c716414f812e 0x3e5ac8515145a 0xf8427c89890cfd 0x38c030807906da)) (q (w 0x1cc427586bd05d2 0x843f6415189de 0x23c58841538002 0x11d40a84155811a) (w 0x53e05b814e82b3 0x1af4334834f06a9 0x11d4025415b8db6 0xa4c02d85fe8097)))))) (q (q (q (q (q (w 0x840a78001100e 0x1ffa010c1530002 0xbe0008021005e 0x383a02dc7291079) (w 0x407d415384d2 0x58600d880681f7 0x172017c0fb005d 0xb6c02ec567059e)) (q (w 0x40214165805e 0x53c07d84e68087 0x207c07dc00b02ca 0x6a41b884f882cb) (w 0xe442ba85ad1076 0x99c2bf84af15f2 0x13ac334820104c6 0xbdc53584ef0e62))) (q (q (w 0x139436889d505f6 0x2bec06c805e82cf 0x1de409b8167108a 0xbc16d816513aa) (w 0x514005860b0fde 0x53c27286d109ce 0x51c017c1450086 0xa8416e864e8087)) (q (w 0x2fcc71b829900bf 0x10c428884501ba 0xbc0a280fb0fde 0x10e01b802f829e) (w 0x3660f382531119 0x14a409284410b21 0x1374050858c81bb 0xa8c39884eb0cd2)))) (q (q (q (w 0x194a050c4ef0eaa 0x204407c80f10eee 0xba43d780e102b2 0x1af435681a50036) (w 0xbf415184eb0cd2 0x139c010805c81c3 0x374005814f05b6 0xbc0a782db0086)) (q (w 0x245403b40218016 0x11d403c4043901a 0x38c07488110f4a 0x1761518d7d118a) (w 0x1bdc289813307e5 0x3c0c880e90c96 0xf8402e811d0d22 0x179c2f481410b9e))) (q (q (w 0x1dc4028293101e 0x13ac35e868d100e 0x182c27f87410e62 0x3e27787550546) (w 0x4b202ec0a11085 0x2fcc12881e31956 0x17671b805d14d6 0x28641d80e102b5)) (q (w 0x1fb4151800f0085 0x3e0a780210002 0xb6c005860b00b9 0xcc01782eb0b52) (w 0x843f782a3001e 0x2843b6400f829e 0x1fbc0b0801b1096 0x139436882db0002))))) (q (q (q (q (w 0x3c0a7802109d6 0x6e010881e801f 0x14cc035850906d5 0x116435186210946) (w 0x22408088110806 0xb6c0008023019e 0xbc175876b09ce 0x49c5358251001e)) (q (w 0x139436889d50ef2 0x2c00d87ef029e 0x95c0aa400b828a 0x210c446861901b2) (w 0x13ac356884b13c2 0x2c3f7814f0042 0x17c2ea400f828a 0xbdc005881703da))) (q (q (w 0x1394368800f13aa 0x2e0a287ef029e 0x2e0058025005d 0x1f72007cbb90bad) (w 0x740a2400b8016 0xe72000c0010016 0xc54000400b801e 0x6e1988000801f)) (q (w 0xf6c09a81f9129d 0xcec000401d8002 0x8e00d87d08043 0x141c3a184dd118d) (w 0xce40b802f902a 0xcbc000404383c6 0x2e40298c4080bb 0x6b4042817d07a2)))) (q (q (q (w 0x66c00a8251042a 0x147437e8a2f0b32 0x1a34272874d09ba 0x3c283873309d6) (w 0x207440c802f102a 0x25c0118043102e 0x207c2e68814802b 0x6c40c81e3005f)) (q (w 0x2ba021c097102e 0x2eb4194809b01a6 0x3b4066405f8002 0xbc026800d0fba) (w 0x49c0be85131032 0x205c021801b00be 0x10e04b84eb0d1a 0x2044c32b0001))) (q (q (w 0x7fc000409b866a 0x33608380008143 0x2067c43f0001 0x52c00040dd829a) (w 0x3c60a4800081c3 0x207cc3270001 0xca400040fb8646 0x49600781f4820f)) (q (w 0x2096c00f054d 0x285c00041338572 0x44e0898000826b 0x209bc32d0001) (w 0xc840004141857a 0x51e19c8000828b 0x232a0a4c3250001 0x2e64000414b801e))))))))) (q (q (q (q (q (q (q (q (w 0x22e0458000829b 0x20a7c5470001 0x154c00040918122 0x5660078c4082ab) (w 0x20adcd390001 0x162c00040b18162 0x5965e6800082c3 0x206ac0d50001)) (q (w 0x35c00041678f86 0xfe01f800081af 0x2098c1310001 0x19dc000416982f2) (w 0x5d64bf800082db 0x2024c0490001 0x1a64000409d813a 0x4ee09d800082f3))) (q (q (w 0x20bfc1e10001 0x4f40004181975a 0x60e73b8000827b 0x20c4c6930001) (w 0x3c094418b87b6 0x6360de80008253 0x202cc0590001 0x3c02040019d9e)) (q (w 0x3e00780308083 0x269a018c097102d 0x12fc25d8633160a 0x18d2035c14900d6) (w 0x1f742d7819105ee 0x117422d86e70ffe 0x7240358811089a 0x15bc1cf809b0332)))) (q (q (q (w 0x1374365865b0ada 0x4d4021881503c6 0x1ae40c80150062 0xc4035802f1031) (w 0x54c67b402f83c6 0x137432d804f0ffe 0x13ac346817d001a 0x17c093851301da)) (q (w 0x7f2018c7dd102a 0x58c2e7406b842a 0x54e07680bb017a 0xc4026806b02b1) (w 0x1a340be800d102e 0x49c289815309d6 0x36277875500be 0x1ec423a80c50069))) (q (q (w 0x2451680e91022 0x144c00687e700b6 0x13bc3aa84eb0d1a 0x17c07080dd024e) (w 0x25c00a8043005e 0x1fac14287b8801b 0x3e435c402f8fd2 0x19c40e403186d2)) (q (w 0xd640887dd01ee 0x3427381130062 0x5142b34043812e 0x3ac279881480b7) (w 0x207c0088129102e 0x2bc1f0843d1032 0x3dc5168b59024e 0x13ac34684e50ed6))))) (q (q (q (q (w 0x20443ee85070e86 0x139c02d81130062 0x4600680970086 0xffc3b980e50011) (w 0x387400d86c28063 0x13943b08815103a 0x20642c3807b0bc2 0x11642eb404389ce)) (q (w 0xe7438783e100ae 0x10c40880350a06 0xd6006809709ce 0x30a021c08500fd) (w 0xffc01886090a1a 0x338a02bc5430b0e 0xdac0b78519072a 0x42c0b980ef160a))) (q (q (w 0x174c00380810006 0x19f202dc3ff0d72 0x33c2c1805f88b2 0x101c02d80f101ba) (w 0x139c3b9836900ae 0x19e01a800d012e 0x3dc5ac804305d1 0x1f74021c6bd0d1a)) (q (w 0x1ffa035c2971d6e 0x1f6a03dc25106b2 0x1f9c3f587e50afe 0xa5c035807b0086) (w 0x2042021c60b020e 0x204402181270d12 0x55427584e50da2 0x4401a8067002e)))) (q (q (q (w 0x36006809709ce 0xf8414b80830b9d 0x44c06380af0246 0x13bc3aa80b5000a) (w 0x25c01f88170292 0x47c4ae4011801a 0x77c30b4017816a 0x408c867d102e)) (q (w 0x41c09180f1002e 0x2d4272876b1032 0x31c03682f28003 0x42400080fb103a) (w 0xfc05a8003000a 0x604b800d0022 0x3242008c66d02d1 0x60c0cc8d8905ae))) (q (q (w 0x400881350312 0x4fc4ae4017801a 0x38400481890212 0x400b81070262) (w 0x176c0b44035801a 0xd4008815b028e 0x6b201ac00d0002 0x2411381090092)) (q (w 0x18442ec813106a2 0x59c01a8133029e 0x139c0008011002e 0xdc0068039012e) (w 0x28c33d807c8003 0x1400f82cb0052 0x13c0768cf6801b 0xf745e884870a26)))))) (q (q (q (q (q (w 0x19bc3de802d1176 0x1a343ed8803100a 0x5e281871709d6 0x1f843dc814d00d1) (w 0x188c01080170a7e 0x206400d84eb0db6 0x48200bc81d0002 0xfec04381451322)) (q (w 0x204404e818301ca 0x1c7c2738015008a 0x400b80cd09ca 0x664481852e803f) (w 0x402e813718de 0xdfc00f8181002e 0x190200fc81d0fba 0x139438f8023008a))) (q (q (w 0x5607a80150002 0x3cc076806f103d 0x5c3ee88170a26 0x7c09380151032) (w 0x5e01087be802b 0x5a00fc813025e 0x1e9c23a82190956 0x5c07487dc802f)) (q (w 0x1a3400f817b1026 0x7c053401789d6 0x13ac34680171022 0x73200ac001002a) (w 0x5e70580190e6e 0x1dac248813b0b4d 0x207c40984a909ca 0x62c049801c803f)))) (q (q (q (w 0x204c0af895d024e 0x5400f8819103e 0xf240c6401d8002 0x55c3ee801d1022) (w 0x5601b8001002a 0x1b4030867b00c9 0x20441e283ec803b 0x28bc1b6801d0ffe)) (q (w 0x141c399803909ba 0x205405a80051032 0x7640b8813103a 0x1ffc408845f07d9) (w 0x25ac0ad401f9026 0xc1758123001a 0xe401d801f02fe 0x54000801d103a))) (q (q (w 0x4f44c84003812e 0xc09981610a1e 0xe00a809709ce 0x1bfc00881470331) (w 0xc04b800102ae 0x36e42b14001802a 0x207c26e83eb0d9e 0xe40a88171022)) (q (w 0x607e80370001 0x3622c812f0431 0x141c4678c31047d 0x56753852e8023) (w 0x4405083b30331 0x44674801503c6 0x78c00080a10332 0x4043898d0036))))) (q (q (q (q (w 0x165c2308336802b 0x33a43d484030a26 0x100a00ec8110766 0x76440887a91986) (w 0x17c30f401f99d2 0x129a010c0730c86 0x190c056402388b2 0x31bc011861f0c42)) (q (w 0x7c2ad8021003a 0x2840cc80110766 0x5400d81e30002 0x460f1801b0066) (w 0x22c40e84a3013d 0x2a428187170996 0x41c00280d30196 0x4400d805d02da))) (q (q (w 0x187c29c8094802b 0x7604585590c3a 0x7428187170995 0x1406980cb0152) (w 0x1740b681070332 0x4400a801b026e 0x460388000800b 0x5f200acd870479)) (q (w 0x1ffa00ec3d10082 0x2064000889d000a 0x141c4678014800b 0xa6c17b82e2802b) (w 0x12440ba8b28803f 0x179403b4021800a 0x54c079892f0536 0x14942ae829f004e)))) (q (q (q (w 0x1f6c403871b034a 0x141c3998805101a 0x366a011c4ef0eaa 0x427286d10a7e) (w 0x229c1528db68053 0x1572016c8491756 0x22340168033853e 0x7c28388cf0c32)) (q (w 0x24ba016c4ef0cc6 0x740a980f304ae 0x140c33383d10bea 0x13bc331801f0eaa) (w 0xd411b8e0e806b 0x36dc121402d805a 0xa945d580f3125e 0x229c44b81c905ce))) (q (q (w 0x210441d819905fe 0x1d4014801f005a 0x198c28388cf0c46 0x8c3ee800109de) (w 0x1400d86230042 0x16dc2d2401f8002 0x388470587368043 0xa7c0e4802703de)) (q (w 0x69403a89450332 0x20143ed88070526 0x141c39986230b52 0x69401988168047) (w 0x137406c858c804f 0xd411b88170c6a 0x182c2d481a5004e 0x1d542838733119e))))))) (q (q (q (q (q (q (w 0x9e311881509de 0x196c0d383bb12e1 0x141c46782430d96 0x8c01387dc8053) (w 0x6c00f860b0042 0x7e00284910002 0x72010c0b70009 0xb8a00ec5030cce)) (q (w 0x642011c29b05f2 0x79c26e865d0342 0x740a980f303de 0x141c39983d10c32) (w 0x198c0d280230eaa 0x86c720402789de 0x68449786cb0bbe 0x205c02a84dd054a))) (q (q (w 0x1ccc0118027011e 0x13bc3aa86630a0e 0x39a2011c001034a 0x3cc0e881ef0cbe) (w 0xf442fa861902a6 0x69427b84ef0eaa 0x2072013c5070e66 0x24b2011c8150046)) (q (w 0x196c1d08573009e 0x2192016c6190d96 0xd66b8847d0786 0xd40d380130ab9) (w 0x199c1e8817d00a6 0x1ccc1c4876b0a06 0xd627287610a0e 0x7c01080230fb9)))) (q (q (q (w 0x38842b485c28043 0x6640f8853513ba 0x36dc083873b03c6 0x369c17480bf052e) (w 0x76440880f7145a 0x199c0d2860b0b52 0x233c272876b0a06 0x13bc33185070e66)) (q (w 0x20445828150806f 0x198c0d282e901ee 0x369a01dc00109de 0x38841c5837503a6) (w 0x10e0d2894509ee 0x194c3ff8ba51c1d 0x234047859b006e 0xa942a0801d103e))) (q (q (w 0x2054000803b0536 0x842db8175003e 0x9a01bc491000a 0xb200ec01d09ba) (w 0x2fc163811d125e 0x5c28982e705d2 0x1374797855d0716 0x23c0468817103e)) (q (w 0x182c2d481a5003a 0x13bc33185070e66 0x7c01b88150002 0x5c2002c0050042) (w 0x4c1c581d10cbe 0x5e2ae87230482 0x224002c0050fb9 0x206400a87fe803f))))) (q (q (q (q (w 0x4002818103c6 0xe2c00c4015803e 0x7e0d285de8033 0x1dba010c0b70029) (w 0xd64403402781da 0x1cf402184dd0112 0x9c047865f0dde 0x13430581a50b52)) (q (w 0x1b44002801f0bea 0x198c283873309ca 0x8c000881509de 0x1ffa00fc0150042) (w 0x74047808d1236 0x198c2d482c5004e 0x7c04481a509de 0x5400280230c16))) (q (q (w 0x26c00088150042 0x3382002c7dd000a 0x3a43c687a7030e 0x199c6e185130112) (w 0x400281270a06 0x43c3ff40158fba 0x2dc27286d1002a 0x642ae40158002)) (q (w 0x20540d288171e5e 0x23428985070e66 0x54281866702fa 0x1f740008005024e) (w 0x560738000800b 0x6600280250036 0x59200ec03d0009 0x227423a87ff146a)))) (q (q (q (w 0x3a440888190f4e 0x140c33383d116b2 0x338200fc0050002 0x4ac59b40218112) (w 0x6143d387bf0cfa 0x22743ff8021030e 0x7c618808f1032 0x428186670032)) (q (w 0x207c2808216803f 0x6400f84e50ed6 0x1f740028025003a 0x401c884c800b) (w 0x1200cc819000a 0x2634043401d83ba 0x8e01a8562803f 0x364a013c0250031))) (q (q (w 0x26c0cc8535050e 0x77434a878d028e 0xb60008019000a 0x38841c5802b06e9) (w 0x23c11c855d19fe 0x17a42bb402b89ba 0x5c0cd8c0105ea 0x5f407180b900a6)) (q (w 0x94c12b802b07a2 0x1ab4281866709ba 0x13bc3aa873109d6 0x5f40298104802f) (w 0xae28186670c16 0x15c41d186e10e71 0x8e4365865b1c42 0xc015808d046e)))))) (q (q (q (q (q (w 0x383c12b8017085a 0x207c27784dd0e62 0x16a40ee8815102e 0x9c01680b70c16) (w 0xe00c80050002 0x24ea00bc1250485 0xf4408b80c1017e 0xae27787550a26)) (q (w 0xb605d80bd0cfd 0x172a01ac0b70031 0x157414b80130156 0xa40f18235020e) (w 0x2e4029825304ae 0xf440be862b024e 0x1d54281866709d6 0xca009c4dd09de))) (q (q (w 0x4c70782370472 0xd440a881d102e 0x9c00080190b52 0x18fa009c01d0006) (w 0xfcc1b0840f0af6 0x1bdc357812d1276 0x94c12b8bab174a 0xa636d8ba10c56)) (q (w 0x2e94600869f002d 0x5e356862b04a6 0x172c21884f108c9 0xa4121812d1276) (w 0x2e9409c80510d5e 0x199c0be862b002e 0x13943b086ad0a06 0x1b6c5d084ef0eaa)))) (q (q (q (w 0x5e015802d09d6 0x178c00b84dd0045 0xac0168116802f 0x205440e80b3002e) (w 0x9c00e80130c46 0x1416d80010006 0xfc001c0190b52 0x3e00784ea800b)) (q (w 0x174c35c80d5168d 0x3e00788148027 0x6c00bc0050219 0x4001800e8033) (w 0xf400ec0e9001f 0x5c01c87dd0f4e 0x1efc22c83328047 0x49c07880a502f6))) (q (q (w 0x400980d707fe 0x8c00b80390006 0x11aa009c019103e 0x1efc262868511ba) (w 0xf743c68021030a 0x8640f881301be 0x4c4088cc30235 0x6407480170042)) (q (w 0x8c00c85011032 0x1f743d380870b3a 0x1e9a009c0170072 0xe43ee8013003a) (w 0x2c46da4013802e 0x4c23a83ff099e 0x361c35b40178006 0x3dc01e800e8033))))) (q (q (q (q (w 0x5e3ee80171022 0xbc40bc80591d35 0x5c00180130266 0x4c6da84ce802f) (w 0x7600183ff0162 0x251439a87250895 0x136c081806506da 0x26425180310012)) (q (w 0x11bc23983a700c6 0x2c440a801d08b2 0x4c00183ff01fe 0x2601e8001002e) (w 0x1ffc12e86c30031 0x2440c88110002 0x263ee8017007a 0x5e40880f7001d))) (q (q (w 0x1f7401e80090736 0x1f72004c003007e 0x1040234019802e 0x4440008815001e) (w 0x643ee80130006 0x4401e80090a82 0x572004c0b7000a 0x113c5858b7f097e)) (q (w 0x4c001809b0bae 0xc11180068023 0x11e4293400781e2 0xc009839d0bae) (w 0x3a9c2c7881e8033 0x440008819102e 0x8e47074011804a 0x13ac1e8808f0252)))) (q (q (q (w 0x3c408080010006 0x4400388110006 0x4600f8000800f 0x36c04883c709a1) (w 0xffc0258369019e 0xc20380130c9a 0x460038010803b 0x12c00e814b00b5)) (q (w 0x101c23f80130c9a 0x6400b800309ce 0x1ffc00384e70022 0x3a3c76a40078012) (w 0xc29480d11166 0x1e00387dc8023 0xc00984750191 0x3dc00884528033))) (q (q (w 0x400a80191022 0x5040b5800a8023 0x2e00980030ace 0x13ec4e681770a91) (w 0x204c40b80471b0e 0xdb41f0881f102a 0x3c071806100f2 0x4c23a80030222)) (q (w 0x141c46784ef0e62 0x24273800b0002 0x4400b80070022 0x14fc40e40078fba) (w 0x1c3ff84e50da2 0x6c002c0050fba 0x146748164800f 0x944ae80098026)))))))) (q (q (q (w 0x3e00481428017 0x452008c05d0009 0x1c01c805d003a 0x139c00080091862) (w 0x4e002800f0016 0x443338b59005d 0x30c427285030e3e 0x15c40880010012)) (q (w 0xc00584e70026 0x1401c8007001e 0x19f400688128007 0xc02e87bf18de) (w 0x199c7408005000e 0x30c400280390a06 0x10012 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h92 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2570664 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4068,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1059,Z2103,Z3004⟩,⟨(R Z296 u66 66),Z1224,Z2283,Z3458⟩,⟨Z546,Z1403,Z2624,Z3697⟩,⟨Z814,(R (R Z1794 u97 97) u103 103),Z2782,Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u98 Z2154 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u40 Z363 40),Z1247,(R Z2328 u125 125),Z3521⟩,⟨(R Z615 u92 92),(R u94 Z1478 94),Z2654,Z3759⟩,⟨Z926,Z1872,(R u127 Z2843 127),Z3923⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4156,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2200,(R u63 Z3266 63)⟩,⟨(R u1 Z424 1),(R Z1285 u81 81),Z2364,Z3582⟩,⟨Z650,(R u94 Z1540 94),Z2700,Z3803⟩,⟨(R Z964 u81 81),(R u40 (R u34 Z1918 34) 40),Z2912,Z3950⟩⟩,⟨⟨(R u65 Z233 65),Z1196,(R u48 Z2230 48),Z3328⟩,⟨(R Z510 u66 66),Z1349,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3633⟩,⟨Z701,(R u34 Z1723 34),(R Z2748 u125 125),Z3858⟩,⟨(R Z1021 u92 92),Z2064,Z2965,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4075,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1069,(R Z2114 u97 97),(R Z3017 u114 114)⟩,⟨(R u15 Z305 15),Z1228,(R (R Z2302 u47 47) u61 61),Z3464⟩,⟨Z558,Z1411,Z2632,Z3706⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1801 34),Z2789,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1114 82),(R u98 Z2161 98),(R (R Z3199 u30 30) u61 61)⟩,⟨Z400,(R Z1259 u17 17),(R u48 Z2332 48),Z3538⟩,⟨(R u15 Z619 15),(R (R Z1499 u95 95) u125 125),Z2678,Z3764⟩,⟨Z937,Z1887,Z2859,Z3929⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4160,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1177 u95 95),Z2207,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),(R Z2376 u112 112),Z3591⟩,⟨Z654,(R u94 Z1546 94),Z2719,Z3817⟩,⟨Z970,(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨Z244,Z1202,(R u48 Z2241 48),Z3339⟩,⟨(R u15 Z518 15),(R (R Z1367 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3641⟩,⟨(R u94 Z709 94),(R u98 Z1739 98),Z2753,Z3868⟩,⟨Z1032,Z2074,Z2972,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4103 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1074 u81 81),(R u34 Z2125 34),(R Z3092 u59 59)⟩,⟨(R Z323 u39 39),Z1232,Z2309,Z3489⟩,⟨Z565,Z1418,(R Z2641 u123 123),Z3724⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1827 98),Z2799,Z3908⟩⟩,⟨⟨⟨Z176,Z4128,Z176,Z176⟩,(R u82 Z1121 82),Z2174,(R u94 Z3221 94)⟩,⟨(R Z404 u104 104),Z1265,(R u48 Z2342 48),Z3559⟩,⟨Z628,(R u94 Z1530 94),Z2682,Z3787⟩,⟨Z950,(R (R Z1900 u97 97) u103 103),(R u40 Z2878 40),Z3936⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4164,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,(R Z2219 u123 123),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),(R Z2381 u112 112),Z3614⟩,⟨(R Z666 u79 79),(R u94 Z1552 94),(R (R Z2726 u55 55) u61 61),Z3830⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),Z2946,Z4019⟩⟩,⟨⟨Z277,Z1213,Z2257,Z3385⟩,⟨Z528,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2598,Z3661⟩,⟨(R u94 Z714 94),Z1756,Z2761,Z3879⟩,⟨(R Z1044 u17 17),Z2083,(R Z2990 u50 50),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4110 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1088 18),(R u98 Z2145 98),Z3111⟩,⟨(R (R Z350 u79 79) u103 103),Z1236,(R Z2323 u125 125),Z3496⟩,⟨Z600,(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2646 u123 123),Z3741⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),(R Z2805 u114 114),Z3915⟩⟩,⟨⟨⟨Z186,Z4132,Z186,Z186⟩,Z1135,(R (R Z2193 u47 47) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z417 1),Z1274,Z2354,Z3575⟩,⟨(R u15 Z633 15),(R u94 Z1535 94),Z2693,Z3794⟩,⟨Z960,(R u34 Z1910 34),(R Z2907 u128 128),Z3944⟩⟩,⟨⟨(R u65 Z226 65),Z1189,Z2223,Z3321⟩,⟨Z486,(R u82 Z1334 82),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3618⟩,⟨Z671,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2739,Z3847⟩,⟨(R u82 Z1000 82),(R u48 (R u40 Z2028 40) 48),(R (R Z2959 u123 123) u125 125),Z4034⟩⟩,⟨⟨Z287,Z1217,Z2269,Z3446⟩,⟨Z532,Z1398,(R (R Z2619 u55 55) u59 59),Z3670⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1780,Z2769,Z3883⟩,⟨Z1052,Z2091,Z2995,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4069,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z2106,Z3007⟩,⟨(R Z298 u66 66),Z1225,(R (R Z2297 u47 47) u61 61),Z3460⟩,⟨Z547,Z1404,Z2626,Z3701⟩,⟨Z815,(R (R Z1795 u97 97) u103 103),Z2783,Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4118,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),(R u98 Z2157 98),Z3177⟩,⟨Z384,Z1248,Z2329,Z3524⟩,⟨(R Z616 u92 92),(R u94 Z1479 94),Z2655,Z3760⟩,⟨Z934,(R (R Z1874 u33 33) u39 39),(R u127 Z2847 127),Z3924⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4157,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2201,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u1 Z426 1),(R Z1286 u81 81),Z2365,Z3585⟩,⟨Z651,(R u94 Z1541 94),Z2706,Z3806⟩,⟨(R Z965 u81 81),(R u34 Z1922 34),Z2921,Z3951⟩⟩,⟨⟨(R u65 Z237 65),Z1197,(R u48 Z2235 48),Z3333⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3635⟩,⟨(R u94 Z703 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2750 u125 125),Z3860⟩,⟨Z1023,Z2065,Z2966,Z4044⟩⟩⟩,⟨⟨⟨⟨Z88,Z4076,Z88,Z88⟩,(R Z1070 u81 81),(R Z2115 u97 97),Z3071⟩,⟨(R u15 Z308 15),Z1229,Z2303,Z3465⟩,⟨(R Z559 u79 79),Z1412,Z2633,Z3716⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1802 34),Z2793,Z3903⟩⟩,⟨⟨⟨Z139,Z4122,Z139,Z139⟩,(R u82 Z1115 82),(R u98 Z2163 98),(R (R Z3200 u30 30) u61 61)⟩,⟨(R Z401 u104 104),(R Z1260 u17 17),(R u48 Z2333 48),Z3540⟩,⟨(R u15 Z620 15),(R u94 Z1527 94),Z2679,Z3765⟩,⟨(R Z940 u17 17),Z1888,(R u40 Z2871 40),Z3930⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4161,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1179 u95 95),Z2209,(R u63 Z3271 63)⟩,⟨(R u65 Z446 65),(R u18 Z1302 18),(R Z2377 u112 112),Z3595⟩,⟨Z663,(R u94 Z1547 94),(R (R Z2721 u55 55) u61 61),Z3823⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨(R Z270 u2 2),Z1210,(R u48 Z2242 48),Z3341⟩,⟨(R u15 Z519 15),Z1381,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3642⟩,⟨Z710,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2755,Z3873⟩,⟨Z1037,Z2076,Z2977,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4104 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u34 Z2132 34),(R Z3093 u59 59)⟩,⟨Z329,Z1233,Z2313,Z3491⟩,⟨Z595,Z1420,(R Z2642 u123 123),Z3733⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R Z2801 u114 114),Z3912⟩⟩,⟨⟨⟨Z177,Z4129,Z177,Z177⟩,Z1129,Z2179,(R u94 Z3222 94)⟩,⟨(R Z405 u104 104),Z1268,(R u48 Z2343 48),Z3560⟩,⟨(R u15 Z630 15),(R u94 Z1532 94),Z2690,Z3789⟩,⟨Z951,(R (R Z1901 u97 97) u103 103),(R Z2881 u55 55),Z3937⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4165,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1184,(R Z2220 u123 123),Z3317⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),(R u127 Z2420 127),Z3615⟩,⟨(R Z667 u79 79),Z1606,Z2729,Z3835⟩,⟨(R u18 Z985 18),(R Z1955 u104 104),Z2947,(R (R Z4022 u39 39) u103 103)⟩⟩,⟨⟨Z281,Z1214,Z2258,Z3412⟩,⟨(R u15 Z529 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2610,Z3663⟩,⟨(R u94 Z716 94),Z1766,Z2762,Z3880⟩,⟨(R Z1046 u17 17),(R Z2086 u33 33),(R Z2991 u50 50),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4111 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z351 u79 79) u103 103),Z1239,(R Z2325 u125 125),Z3500⟩,⟨(R Z612 u92 92),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2647,Z3745⟩,⟨Z917,(R u98 Z1841 98),(R u127 Z2834 127),Z3916⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,Z1141,(R (R Z2195 u47 47) u59 59),(R u127 Z3260 127)⟩,⟨(R u1 Z420 1),Z1277,Z2361,Z3578⟩,⟨(R u15 Z634 15),(R u94 Z1536 94),(R Z2696 u114 114),Z3799⟩,⟨Z961,(R u34 Z1911 34),(R (R Z2909 u104 104) u128 128),Z3945⟩⟩,⟨⟨(R u65 Z227 65),Z1190,(R u48 Z2224 48),Z3323⟩,⟨Z497,Z1341,Z2488,Z3619⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z1631 u16 16) u31 31),Z2742,Z3848⟩,⟨(R u82 Z1008 82),(R u48 (R u40 Z2029 40) 48),(R (R Z2960 u123 123) u125 125),Z4035⟩⟩,⟨⟨Z288,Z1218,(R Z2271 u112 112),Z3451⟩,⟨Z536,Z1399,(R (R Z2620 u55 55) u59 59),Z3689⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1781,(R Z2776 u50 50),Z3884⟩,⟨Z1053,Z2093,Z2997,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z2109,(R Z3015 u114 114)⟩,⟨Z300,Z1226,(R (R Z2299 u47 47) u61 61),Z3462⟩,⟨Z548,Z1406,Z2627,Z3703⟩,⟨Z817,Z1799,Z2787,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4119,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),(R u98 Z2158 98),Z3194⟩,⟨Z391,Z1251,(R u48 Z2330 48),Z3525⟩,⟨(R Z617 u92 92),(R u94 Z1481 94),Z2656,Z3762⟩,⟨Z935,(R (R Z1875 u33 33) u39 39),(R u127 Z2850 127),Z3925⟩⟩,⟨⟨⟨Z194,Z4158,Z194,Z194⟩,Z1162,Z2203,(R u63 Z3268 63)⟩,⟨(R u65 Z434 65),Z1288,Z2374,Z3586⟩,⟨Z652,(R u94 Z1542 94),Z2707,Z3810⟩,⟨(R Z966 u81 81),(R u34 Z1924 34),Z2922,Z3955⟩⟩,⟨⟨(R u65 Z238 65),Z1199,(R u48 Z2236 48),Z3335⟩,⟨(R u15 Z513 15),(R (R Z1364 u31 31) u59 59),Z2525,Z3637⟩,⟨(R u94 Z705 94),(R u98 Z1735 98),(R Z2751 u125 125),Z3861⟩,⟨Z1025,Z2067,Z2969,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4077,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1071 u81 81),(R u34 Z2119 34),Z3085⟩,⟨(R u15 Z314 15),Z1230,Z2306,Z3467⟩,⟨(R Z560 u79 79),Z1413,Z2636,Z3719⟩,⟨(R (R Z827 u79 79) u112 112),(R u40 (R u34 Z1810 34) 40),Z2794,(R (R Z3906 u39 39) u103 103)⟩⟩,⟨⟨⟨Z172,Z4123,Z172,Z172⟩,(R u94 (R u82 Z1119 82) 94),Z2170,(R (R Z3201 u30 30) u61 61)⟩,⟨(R Z402 u104 104),Z1262,Z2339,Z3543⟩,⟨(R u15 Z621 15),(R u94 Z1528 94),Z2680,Z3773⟩,⟨Z948,Z1898,Z2872,Z3934⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4162,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1180 u95 95),Z2214,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u65 Z447 65),(R u18 Z1303 18),(R Z2378 u112 112),Z3596⟩,⟨Z664,(R u94 Z1548 94),(R (R Z2722 u55 55) u61 61),Z3826⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3959⟩⟩,⟨⟨Z275,Z1211,Z2252,Z3375⟩,⟨(R u15 Z524 15),(R (R Z1388 u92 92) u95 95),Z2594,Z3644⟩,⟨(R u94 Z711 94),Z1746,Z2756,Z3874⟩,⟨Z1038,Z2077,Z2978,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4108 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),(R u34 Z2134 34),(R Z3094 u59 59)⟩,⟨Z332,Z1234,Z2315,Z3493⟩,⟨Z596,Z1447,(R Z2644 u123 123),Z3735⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R Z2802 u114 114),Z3913⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,Z1130,Z2185,(R u94 Z3223 94)⟩,⟨Z406,Z1271,(R u48 Z2344 48),Z3561⟩,⟨(R u15 Z631 15),(R u94 Z1533 94),Z2691,Z3791⟩,⟨Z952,(R (R Z1904 u97 97) u103 103),Z2892,Z3938⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1186,(R Z2221 u123 123),Z3318⟩,⟨Z455,(R u94 (R u82 Z1331 82) 94),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3616⟩,⟨(R Z668 u79 79),(R (R Z1628 u30 30) u31 31),Z2732,Z3837⟩,⟨(R u82 Z997 82),(R u48 (R u40 Z2025 40) 48),Z2948,Z4030⟩⟩,⟨⟨Z282,Z1215,Z2259,Z3422⟩,⟨(R u15 Z530 15),(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3665⟩,⟨Z719,(R (R Z1768 u33 33) u39 39),Z2767,Z3881⟩,⟨(R Z1048 u17 17),(R Z2088 u33 33),Z2992,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4112 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1095 18),(R u98 Z2151 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R (R Z352 u79 79) u103 103),Z1242,(R Z2326 u125 125),Z3505⟩,⟨Z613,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2652,Z3756⟩,⟨Z922,(R Z1850 u104 104),(R u127 Z2837 127),Z3917⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4154,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z421 1),Z1280,Z2362,Z3579⟩,⟨Z637,(R u94 Z1538 94),(R Z2697 u114 114),Z3800⟩,⟨Z962,(R u40 (R u34 Z1916 34) 40),(R (R Z2910 u104 104) u128 128),Z3946⟩⟩,⟨⟨(R u65 Z231 65),Z1191,(R u48 Z2228 48),Z3325⟩,⟨Z498,Z1343,Z2499,Z3620⟩,⟨(R (R Z695 u16 16) u30 30),(R u94 Z1646 94),Z2745,Z3849⟩,⟨(R u82 Z1009 82),(R u48 (R u40 Z2031 40) 48),(R (R Z2961 u123 123) u125 125),(R (R Z4038 u39 39) u103 103)⟩⟩,⟨⟨Z289,Z1222,(R Z2275 u112 112),Z3452⟩,⟨Z541,Z1400,Z2621,Z3690⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1782,(R Z2779 u50 50),Z3885⟩,⟨Z1057,Z2096,Z2998,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4074,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,(R Z2112 u97 97),(R Z3016 u114 114)⟩,⟨(R u15 Z302 15),Z1227,(R (R Z2300 u47 47) u61 61),Z3463⟩,⟨Z554,Z1407,Z2630,Z3704⟩,⟨Z820,(R u40 (R u34 Z1800 34) 40),Z2788,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2160 98),(R Z3198 u61 61)⟩,⟨Z396,(R Z1256 u17 17),(R u48 Z2331 48),Z3536⟩,⟨Z618,Z1490,(R Z2673 u50 50),Z3763⟩,⟨Z936,Z1886,(R Z2855 u103 103),(R (R Z3928 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4159,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1176 u95 95),Z2205,(R u63 Z3269 63)⟩,⟨(R u65 Z440 65),(R u18 Z1290 18),Z2375,Z3589⟩,⟨Z653,(R u94 Z1545 94),Z2710,Z3813⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),Z2932,Z3956⟩⟩,⟨⟨(R u65 Z239 65),Z1200,(R u48 Z2240 48),Z3337⟩,⟨(R u15 Z517 15),(R (R Z1366 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3639⟩,⟨(R u94 Z707 94),(R u98 Z1736 98),(R Z2752 u125 125),Z3866⟩,⟨Z1027,Z2070,Z2971,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1072 u81 81),(R u34 Z2122 34),Z3087⟩,⟨(R u15 Z317 15),Z1231,Z2307,Z3488⟩,⟨(R Z564 u79 79),Z1415,Z2639,Z3722⟩,⟨(R (R Z828 u79 79) u112 112),(R u40 (R u34 Z1811 34) 40),Z2795,Z3907⟩⟩,⟨⟨⟨Z175,Z4127,Z175,Z175⟩,(R u94 (R u82 Z1120 82) 94),Z2172,Z3220⟩,⟨(R Z403 u104 104),Z1264,(R u48 Z2341 48),Z3553⟩,⟨(R u15 Z622 15),(R u94 Z1529 94),Z2681,Z3774⟩,⟨Z949,(R (R Z1899 u97 97) u103 103),(R u40 Z2875 40),Z3935⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4163,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1181 u95 95),(R Z2217 u123 123),(R u63 Z3273 63)⟩,⟨(R u65 Z449 65),(R u94 (R u82 Z1319 82) 94),(R Z2379 u112 112),Z3613⟩,⟨(R Z665 u79 79),(R u94 Z1551 94),(R (R Z2724 u55 55) u61 61),Z3829⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z3960⟩⟩,⟨⟨Z276,Z1212,Z2253,Z3382⟩,⟨(R u15 Z525 15),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2597,Z3651⟩,⟨(R u94 Z713 94),Z1754,Z2757,Z3875⟩,⟨Z1039,Z2080,(R Z2989 u50 50),(R (R Z4053 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4109 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1083 18),(R u34 Z2137 34),(R Z3096 u59 59)⟩,⟨(R (R Z348 u79 79) u103 103),Z1235,Z2317,Z3495⟩,⟨Z598,Z1464,(R Z2645 u123 123),Z3739⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R Z2804 u114 114),Z3914⟩⟩,⟨⟨⟨Z185,Z4131,Z185,Z185⟩,Z1132,(R (R Z2191 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z408 1),Z1273,(R u48 Z2345 48),Z3572⟩,⟨(R u15 Z632 15),(R u94 Z1534 94),Z2692,Z3793⟩,⟨Z953,(R u40 (R u34 Z1906 34) 40),(R (R Z2906 u104 104) u128 128),Z3939⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4167,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,(R Z2222 u123 123),Z3319⟩,⟨(R Z483 u2 2),(R u94 (R u82 Z1332 82) 94),(R u48 (R u40 Z2446 40) 48),Z3617⟩,⟨(R Z670 u79 79),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2733,Z3842⟩,⟨(R u82 Z999 82),(R u48 (R u40 Z2026 40) 48),Z2958,Z4032⟩⟩,⟨⟨Z283,Z1216,Z2265,Z3445⟩,⟨(R u15 Z531 15),Z1395,(R (R Z2616 u55 55) u59 59),Z3666⟩,⟨(R u15 Z735 15),(R (R Z1769 u33 33) u39 39),Z2768,Z3882⟩,⟨Z1051,(R Z2089 u33 33),Z2994,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4113 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),(R u98 Z2152 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z353,Z1245,(R Z2327 u125 125),Z3517⟩,⟨(R Z614 u92 92),(R (R Z1473 u31 31) u61 61),Z2653,Z3758⟩,⟨Z924,Z1852,(R u127 Z2841 127),Z3918⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4155,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2197,(R u63 Z3265 63)⟩,⟨(R u1 Z423 1),(R Z1282 u81 81),Z2363,Z3581⟩,⟨Z643,(R u94 Z1539 94),(R Z2699 u114 114),Z3801⟩,⟨Z963,(R u40 (R u34 Z1917 34) 40),(R (R Z2911 u104 104) u128 128),(R (R Z3949 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1192,(R u48 Z2229 48),Z3327⟩,⟨(R Z509 u66 66),Z1344,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3632⟩,⟨(R u94 Z700 94),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2747 u125 125),Z3854⟩,⟨(R u82 Z1012 82),(R u40 (R Z2034 u39 39) 40),(R (R Z2964 u123 123) u125 125),Z4039⟩⟩,⟨⟨Z293,Z1223,Z2276,Z3456⟩,⟨Z542,Z1401,Z2623,Z3692⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1792,Z2781,Z3886⟩,⟨Z1058,Z2102,Z3003,(R (R Z4067 u39 39) u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
