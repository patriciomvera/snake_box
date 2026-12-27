import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126456320278586) (lf 141838208024582) (lf 141838208024582)) (lf 3288703019) (lf 1522263958689046546) (lf 139104664576213)) (node (lf 3154239499) (lf 7084346957107568115856) (lf 136904298930391) (lf 3490077)) (node (lf 819738705199775878) (lf 35737953542169) (lf 1612345848116297798) (lf 3244369)) (node (lf 1008911880453062808) (lf 127008023060679) (lf 13429788193594314162220) (lf 3441023))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 7852499029) (lf 1693419988130136120)) (node (lf 720655664502898824) (lf 11289920813158069854226) (lf 1810525) (lf 3162411)) (node (lf 720660063086346376) (lf 1414163272303001642) (lf 66528037642343) (lf 3539297)) (node (lf 10846928735012546469894) (lf 13490512009) (lf 16175194343) (lf 133050571571216))) (node (node (node (lf 1006739467) (lf 131956428636256) (lf 1006739467) (lf 1006739467)) (lf 1450033) (lf 12617996333166656897046) (lf 139104597410012)) (node (lf 12013723795) (lf 4094074931) (lf 1008927826794610844) (lf 3506487)) (node (lf 85772310036618) (lf 68723570860085) (lf 132506789159081) (lf 3244397)) (node (lf 3825541159) (lf 761933) (lf 132507057856689) (lf 100066027552796))) (node (node (node (lf 13624500363) (lf 136355683172466) (lf 13624500363) (lf 13624500363)) (lf 106114751783085) (lf 53332287348809) (lf 3326211)) (node (lf 5838675991) (lf 1396146674501730326) (lf 123709958095064) (lf 3506497)) (node (lf 1812127759) (lf 1581232) (lf 129207851638955) (lf 3375481)) (node (lf 10994520702001000833034) (lf 130855441318030) (lf 134156727894194) (lf 131953073193006)))) (node (node (node (node (lf 9799024774) (lf 136351925076026) (lf 9799024774) (lf 9799024774)) (lf 7315267629) (lf 133604958691475) (lf 136905641074869)) (node (lf 9731956875) (lf 8855301943827497287824) (lf 136903762043033) (lf 3473695)) (node (lf 963870385950048390) (lf 66524816023593) (lf 128108608643271) (lf 3342675)) (node (lf 1417385) (lf 15503777927) (lf 139104127639757) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 133055269191766) (lf 13355901063) (lf 13355901063)) (lf 1360113478899417102) (lf 16443416787) (lf 16712106216)) (node (lf 792721505079361672) (lf 133602945179827) (lf 53332555702301) (lf 3408175)) (node (lf 972865490711134344) (lf 102816351084699) (lf 66527500754985) (lf 3359079)) (node (lf 127005338443943) (lf 1044953874296258696) (lf 1958123) (lf 100065759117336))) (node (node (node (lf 2885902347) (lf 128658296356966) (lf 2885902347) (lf 2885902347)) (lf 35737416622121) (lf 119311441748167) (lf 139104597410012)) (node (lf 14161436819) (lf 7852204085) (lf 1826911) (lf 3277113)) (node (lf 10478164998020038606868) (lf 68723839311925) (lf 1117020816129196200) (lf 3441009)) (node (lf 11879653543) (lf 14832738507) (lf 132506990739632) (lf 1277980))) (node (node (lf 86321394720907) (lf 97318524493969) (lf 66526426882073) (lf 3482023)) (node (lf 47832446984211) (lf 12282380454) (lf 123709958062240) (lf 3195205)) (node (lf 88521223381137) (lf 178126521466952) (lf 1062978719843958954) (lf 3473785)) (node (lf 96218878664843) (lf 7584096333) (lf 68727597867123) (lf 117659958689846)))) (node (node (node (node (lf 2617368583) (lf 123158187999296) (lf 2617368583) (lf 2617368583)) (lf 15906218155) (lf 133055269986450) (lf 1135043461982617780)) (node (lf 11745222795) (lf 63225610018867) (lf 136904298930377) (lf 3195173)) (node (lf 10330573028832560988168) (lf 94300641405253634983526424) (lf 131407143526567) (lf 3490135)) (node (lf 1368103) (lf 598087) (lf 139104396091565) (lf 102264245534736))) (node (node (node (lf 84122371432583) (lf 1884262) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510351) (lf 14564368533) (lf 68727329366077)) (node (lf 5570224147) (lf 133603213631667) (lf 139103322218709) (lf 3178801)) (node (lf 1946378251) (lf 12550750362) (lf 13282196222757367775272) (lf 3539303)) (node (lf 127005875364007) (lf 13758980235) (lf 1958063) (lf 1245208))) (node (node (node (lf 10403029131) (lf 138553901154406) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 999917878962176198) (lf 1949918)) (node (lf 99516339658901) (lf 16443154581) (lf 15101321431) (lf 3506491)) (node (lf 121506572230805) (lf 68723570810909) (lf 1630362445917470794) (lf 3359091)) (node (lf 15637815465) (lf 14832738445) (lf 1666395641519816786) (lf 131951865233436))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 66526963769417) (lf 3211535)) (node (lf 47832446984199) (lf 100617260679318) (lf 194620672491619) (lf 3342661)) (node (lf 123705863938193) (lf 14228750536) (lf 62129722712141) (lf 3375485)) (node (lf 102816082649227) (lf 6510157841) (lf 68727597867093) (lf 128655075131446)))) (node (node (node (node (lf 4765048839) (lf 133053792796736) (lf 4765048839) (lf 4765048839)) (lf 1062946280693907596) (lf 7852433491) (lf 66528305946681)) (node (lf 3288473615) (lf 63225878470707) (lf 9150593986187843240136) (lf 3326245)) (node (lf 119307817394327) (lf 33539064487963) (lf 1044962122311188646) (lf 3318163)) (node (lf 30239724199943) (lf 860233) (lf 1080994218401956012) (lf 123154966773776))) (node (node (node (lf 900803498022609030) (lf 2031736) (lf 900803498022609030) (lf 900803498022609030)) (lf 1071953480082866342) (lf 1761367) (lf 1711436585663037500)) (node (lf 10403094675) (lf 1089971177462849682) (lf 139103322218653) (lf 3309875)) (node (lf 10404224881745549475850) (lf 35738222026797) (lf 136904835915977) (lf 3359083)) (node (lf 1035923583082487942) (lf 1679437) (lf 7584161841) (lf 131951596797976))) (node (node (node (lf 11476787339) (lf 138554169589866) (lf 11476787339) (lf 11476787339)) (lf 62126769446953) (lf 999917328870719638) (lf 3227907)) (node (lf 1237015) (lf 31339772698647) (lf 6510321753) (lf 3375425)) (node (lf 990879889489084564) (lf 1441187618913452080) (lf 131407546245291) (lf 3277173)) (node (lf 58827026571307) (lf 14966907023) (lf 134706483716275) (lf 100067235512366))) (node (node (lf 1171471) (lf 106114751733905) (lf 123709622509781) (lf 3178773)) (node (lf 118207768879239) (lf 35737953558553) (lf 16242229475) (lf 3162443)) (node (lf 123708011454617) (lf 1468229558448218118) (lf 68727060930637) (lf 3539325)) (node (lf 837765199746654346) (lf 1728595) (lf 13724936103172250435636) (lf 105565599039546))))) (node (node (node (node (node (lf 1138823) (lf 128655343566906) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 1522279351851835410) (lf 139104664576181)) (node (lf 3154239495) (lf 8855301943827497320616) (lf 123709622509721) (lf 3359007)) (node (lf 963853893275631750) (lf 66524816023605) (lf 1612345848116297766) (lf 3260753)) (node (lf 1008911880453062800) (lf 118210990497927) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 7852433429) (lf 1693419987324829752)) (node (lf 792713258540826760) (lf 11289920815357093109778) (lf 68725987057749) (lf 3244331)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 62129454243913) (lf 3162467)) (node (lf 10847144912192706764806) (lf 15638143177) (lf 1974511) (lf 136349106503696))) (node (node (node (lf 1812062219) (lf 133055940280416) (lf 1812062219) (lf 1812062219)) (lf 35737416622125) (lf 12617996333166656798742) (lf 16980541676)) (node (lf 14161207443) (lf 3557187605) (lf 1135030266232471708) (lf 3522871)) (node (lf 102264984453258) (lf 68723570860077) (lf 136904835670185) (lf 3342701)) (node (lf 3825606697) (lf 893005) (lf 132507124990184) (lf 102265050841116))) (node (node (node (lf 7453250302387237781643) (lf 138554706460786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 66526963769431) (lf 3350935)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 1013431976714764448) (lf 3522881)) (node (lf 157236471218198) (lf 1581216) (lf 1071986469458690250) (lf 3408249)) (node (lf 10994736874783114616842) (lf 130856783528078) (lf 134156727763122) (lf 136351119769646)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 133605092909203) (lf 1135043461982863540)) (node (lf 96216999387271) (lf 8855301943827363070096) (lf 136904298930389) (lf 3490079)) (node (lf 1253401) (lf 66524816023577) (lf 128108608643239) (lf 3359063)) (node (lf 1482921) (lf 127008023044231) (lf 139104127639725) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 1360113478899384334) (lf 14295916693) (lf 16712106200)) (node (lf 1543675923) (lf 102816485367955) (lf 68725987057693) (lf 3440943)) (node (lf 972865490711117960) (lf 102816283967642) (lf 66528037642313) (lf 3408231)) (node (lf 100616656707719) (lf 1663051) (lf 16040943791) (lf 102264782405656))) (node (node (node (lf 5033385995) (lf 131956831289446) (lf 5033385995) (lf 5033385995)) (lf 62125695688745) (lf 119311441748119) (lf 139104597410012)) (node (lf 10182981059645553156114) (lf 7852236853) (lf 6510338135) (lf 3359035)) (node (lf 10478164998020038606860) (lf 35738221912093) (lf 1117024664621220008) (lf 3457393)) (node (lf 11342766217) (lf 15906480331) (lf 1990771) (lf 123155772080156))) (node (node (lf 112709673787531) (lf 132503030849705) (lf 66526963769429) (lf 3514795)) (node (lf 3691175943) (lf 12282380438) (lf 123709823844512) (lf 3227973)) (node (lf 106113677893785) (lf 1679561) (lf 1071985919098699946) (lf 3539321)) (node (lf 129204361732267) (lf 6510190609) (lf 66528306159701) (lf 1490998)))) (node (node (node (node (lf 4764852231) (lf 126456722931776) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 1744981) (lf 2039929)) (node (lf 11745222791) (lf 63225878454323) (lf 123709622395033) (lf 3227941)) (node (lf 88520954929301) (lf 94300641436780481642561560) (lf 127008828350631) (lf 3539287)) (node (lf 30239724216359) (lf 5973286983) (lf 132507057627309) (lf 105562780467216))) (node (node (node (lf 92919001325703) (lf 1917034) (lf 92919001325703) (lf 92919001325703)) (lf 131403519221931) (lf 16443482325) (lf 68727329235005)) (node (lf 3422773267) (lf 133602945163411) (lf 123709890928797) (lf 3211569)) (node (lf 3959660571) (lf 102816283967642) (lf 13282196226605859799080) (lf 3178857)) (node (lf 127005338427527) (lf 129206375243915) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 11476770955) (lf 131957099724906) (lf 11476770955) (lf 11476770955)) (lf 35737416605713) (lf 999917878962176150) (lf 3162371)) (node (lf 117108525703317) (lf 1499191) (lf 1843423) (lf 3522875)) (node (lf 121506572230797) (lf 95509714816837451367415836) (lf 1630362445917470762) (lf 3391859)) (node (lf 15637749897) (lf 15906480269) (lf 1666395641519816754) (lf 133051376877596))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 53332287234073) (lf 3244303)) (node (lf 100615582834835) (lf 35737953558581) (lf 194621209362531) (lf 3162439)) (node (lf 123708011454621) (lf 1630279) (lf 62129722712109) (lf 3391869)) (node (lf 129205167055019) (lf 7584096273) (lf 68727597867061) (lf 131953610063926)))) (node (node (node (node (lf 10134560903) (lf 136352327729216) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 5704933397) (lf 66527500640313)) (node (lf 10035244958226898321416) (lf 63225610002451) (lf 8265118743802991411352) (lf 3162407)) (node (lf 119307280507017) (lf 33539064422427) (lf 1071984270166769830) (lf 3375457)) (node (lf 56628540203047) (lf 7047159881) (lf 1135037413930401964) (lf 126453501706256))) (node (node (node (lf 900812294115631238) (lf 2064508) (lf 900812294115631238) (lf 900812294115631238)) (lf 1071953480082866318) (lf 48934106587207) (lf 1711436585662906428)) (node (lf 12013707411) (lf 1089973376486105234) (lf 139103053717661) (lf 3359031)) (node (lf 102814874558611) (lf 35738222026781) (lf 136904835915945) (lf 3391851)) (node (lf 1035927981128999046) (lf 630859) (lf 1657386792527921200) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 133057014022256) (lf 13624270987) (lf 13624270987)) (lf 62126769446929) (lf 1777753) (lf 3260675)) (node (lf 1677910035) (lf 30239992635415) (lf 1585320401457348696) (lf 3408193)) (node (lf 990879889489084556) (lf 175926223011896) (lf 130307900334283) (lf 3309941)) (node (lf 58827831877675) (lf 16040648847) (lf 134706483585203) (lf 105564793733166))) (node (node (lf 1140973579) (lf 132504104607913) (lf 136903762043093) (lf 3424537)) (node (lf 118209782161559) (lf 66524816023607) (lf 16242262243) (lf 3244363)) (node (lf 123708011454609) (lf 14430052551) (lf 68727060930605) (lf 3359103)) (node (lf 1053937981860438154) (lf 63227757764691) (lf 139104933028083) (lf 117660227125306))))) (node (node (node (node (node (lf 1204359) (lf 131953878499386) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 133605092925651) (lf 139104933028053)) (node (lf 9961448974183116652550) (lf 8855234388183685070992) (lf 136903762043081) (lf 3408159)) (node (lf 963870386017198226) (lf 66524279119897) (lf 1612345848116068390) (lf 3342673)) (node (lf 1008911880453030032) (lf 15503909063) (lf 132507057873101) (lf 3506559))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 11142049619144025096206) (lf 14564368595) (lf 136905641238745)) (node (lf 792721505079378060) (lf 102816619602099) (lf 53332555767837) (lf 3309867)) (node (lf 972865490711134356) (lf 1414163272302936090) (lf 62129454243881) (lf 3309923)) (node (lf 100617059377319) (lf 14564270217) (lf 16175194287) (lf 138548129792016))) (node (node (node (lf 2885804043) (lf 136354475212896) (lf 2885804043) (lf 2885804043)) (lf 26941189365777) (lf 12617996332616565440534) (lf 16980541660)) (node (lf 12013756563) (lf 7852171315) (lf 1135030266232406172) (lf 3178809)) (node (lf 1286173) (lf 68723570860061) (lf 1117024664621465800) (lf 3285391)) (node (lf 7046832169) (lf 630797) (lf 132507124990128) (lf 105563585773596))) (node (node (node (lf 15944059559947) (lf 138555109113976) (lf 15944059559947) (lf 15944059559947)) (lf 132503030849709) (lf 53332287348761) (lf 3416479)) (node (lf 3691175955) (lf 100617327796375) (lf 1013431976714764448) (lf 3547567)) (node (lf 157236471218190) (lf 12953452704) (lf 1071986469458690218) (lf 3424633)) (node (lf 10994736881380184383498) (lf 130856783495310) (lf 133605831098546) (lf 102266795671606)))) (node (node (node (node (lf 4764803079) (lf 117660629778496) (lf 4764803079) (lf 4764803079)) (lf 11879686315) (lf 117661972979858) (lf 1117027414004367540)) (node (lf 9731956871) (lf 1466419) (lf 123709622493337) (lf 3522847)) (node (lf 31337759301641) (lf 66524279021593) (lf 131407277777063) (lf 3408215)) (node (lf 1482925) (lf 1035945575462789254) (lf 130307900154029) (lf 95667175669776))) (node (node (node (lf 7305658333200028598407) (lf 138552827412566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360112928808026126) (lf 14832836821) (lf 16712007896)) (node (lf 1812127763) (lf 133603213615283) (lf 68725718491165) (lf 3457327)) (node (lf 1269787) (lf 12550815914) (lf 66528037642281) (lf 3424615)) (node (lf 127005875314855) (lf 181424519471114) (lf 1958119) (lf 105563317338136))) (node (node (node (lf 5033517067) (lf 133056342933606) (lf 5033517067) (lf 5033517067)) (lf 35737416622097) (lf 119311441649815) (lf 3129438)) (node (lf 86321931657363) (lf 12148170901) (lf 794719) (lf 3391803)) (node (lf 121506840682651) (lf 68723839311917) (lf 1925227) (lf 3482023)) (node (lf 15637749927) (lf 13758980237) (lf 64329148424243) (lf 126454307012636))) (node (node (lf 112710479093899) (lf 106114751783057) (lf 53332287332377) (lf 3547567)) (node (lf 5838659591) (lf 100617260679318) (lf 1859683) (lf 3260741)) (node (lf 123705863938201) (lf 1745097) (lf 1941613) (lf 3187075)) (node (lf 102815948431499) (lf 7583932433) (lf 66528306159669) (lf 123157516910646)))) (node (node (node (node (lf 2617434119) (lf 128655746220096) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 5973385299) (lf 66528306077785)) (node (lf 783705509597364358) (lf 63225475784723) (lf 136904298930329) (lf 3260709)) (node (lf 84122774184073) (lf 1531963) (lf 1071984270166999238) (lf 3244381)) (node (lf 56628003282983) (lf 7047028807) (lf 139104127393965) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 1966192) (lf 92919001391241) (lf 92919001391241)) (lf 97318524477583) (lf 14832803989) (lf 68726792364093)) (node (lf 5570256915) (lf 133603213598867) (lf 139103322218701) (lf 3162419)) (node (lf 3959644179) (lf 102816283967642) (lf 136905372803303) (lf 3309929)) (node (lf 127005875298439) (lf 15772246155) (lf 62129722695729) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 133056611369066) (lf 13624254603) (lf 13624254603)) (lf 62126769446957) (lf 972895731106496662) (lf 3187075)) (node (lf 954862087250813074) (lf 31339772796967) (lf 1827031) (lf 3277117)) (node (lf 720662262378037388) (lf 1581121) (lf 1630362445917274154) (lf 3424627)) (node (lf 1044931881915957384) (lf 1062970472097464460) (lf 1666395641519685682) (lf 136349911810076))) (node (node (lf 918828891648401546) (lf 132504104607917) (lf 66526963769369) (lf 3375377)) (node (lf 118207768879251) (lf 66524279136309) (lf 133606435250403) (lf 3211591)) (node (lf 106113677861009) (lf 56630687899719) (lf 68726792478797) (lf 3416479)) (node (lf 129204361715851) (lf 1513262256455483408) (lf 13724918087124272185396) (lf 136351656640566)))) (node (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 6241853525) (lf 1693419988130267224)) (node (lf 97317584773263) (lf 63225878437907) (lf 9150562459341049888920) (lf 3211559)) (node (lf 119307817394325) (lf 32439015923739) (lf 1071983720075411622) (lf 3490145)) (node (lf 56628003266567) (lf 14564270279) (lf 1135039063399170220) (lf 128652524994576))) (node (node (node (lf 900812294652502150) (lf 126458870415456) (lf 900812294652502150) (lf 900812294652502150)) (lf 1071953480082833550) (lf 48934106587159) (lf 1711436585126035516)) (node (lf 14161191059) (lf 1482805) (lf 139103053652125) (lf 3424567)) (node (lf 102814874558603) (lf 68723839311931) (lf 136905372803273) (lf 3457387)) (node (lf 1384489) (lf 6241755211) (lf 132507192107185) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 136355548954736) (lf 11476885643) (lf 11476885643)) (lf 91882494582086001678942224) (lf 53332287348821) (lf 3285391)) (node (lf 1677910023) (lf 1396146674501828646) (lf 123710025212065) (lf 3440961)) (node (lf 990878240020267148) (lf 175926223011888) (lf 130307900334251) (lf 3342709)) (node (lf 58827831894059) (lf 130856783528134) (lf 133605898215603) (lf 1425454))) (node (node (lf 1140973575) (lf 132503030800529) (lf 119311441764505) (lf 3244315)) (node (lf 118209782145171) (lf 66524279136297) (lf 1892455) (lf 3342667)) (node (lf 864779649611399312) (lf 15503794375) (lf 13429734148749316948012) (lf 3383707)) (node (lf 1053944578930204810) (lf 63227623530515) (lf 136905641320661) (lf 1523770))))) (node (node (node (node (node (lf 1204363) (lf 133053390143546) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 118211795902611) (lf 139104933028021)) (node (lf 96216999387275) (lf 8855301943827497320592) (lf 119311441666201) (lf 3440927)) (node (lf 963870386017198214) (lf 35737953443865) (lf 1612345298024710182) (lf 3162451)) (node (lf 160532187676712) (lf 14430036103) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417126) (lf 14832804051) (lf 136905574121688)) (node (lf 792721505079378056) (lf 100617462112403) (lf 68725987057741) (lf 3359023)) (node (lf 972861642219094152) (lf 1414162721943142426) (lf 66527500755017) (lf 3342691)) (node (lf 96218610196615) (lf 15638012041) (lf 16040943847) (lf 85772107743256))) (node (node (node (lf 5033287691) (lf 138553498501216) (lf 5033287691) (lf 5033287691)) (lf 62125695688749) (lf 122610110882003) (lf 16980476124)) (node (lf 14161240211) (lf 4094107701) (lf 1135028616360984732) (lf 3211577)) (node (lf 51131384569883) (lf 35738221977629) (lf 1080992019110232232) (lf 3375473)) (node (lf 7046897705) (lf 7315628109) (lf 132507124957360) (lf 117658213859356))) (node (node (lf 24740957921293) (lf 106114751783081) (lf 66526426882121) (lf 3449251)) (node (lf 5838659603) (lf 100617260679318) (lf 123709958095008) (lf 3178821)) (node (lf 157236471185422) (lf 12953452704) (lf 1071986469458493610) (lf 3449251)) (node (lf 102816082665643) (lf 1071978770662473870) (lf 2007157) (lf 105565330604086)))) (node (node (node (node (lf 1543626759) (lf 1572928) (lf 1543626759) (lf 1543626759)) (lf 11611234445) (lf 133055135768722) (lf 1135041812513849524)) (node (lf 11745239183) (lf 32439284441139) (lf 136903762026649) (lf 3178789)) (node (lf 10330573028832560988180) (lf 94298575369917379513745432) (lf 128108608413863) (lf 3424599)) (node (lf 12081004712) (lf 1646665) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 40133852274697) (lf 1835104) (lf 40133852274697) (lf 40133852274697)) (lf 97318524510375) (lf 16443449557) (lf 2072701)) (node (lf 3422740499) (lf 102816619585683) (lf 12839492372788570325020) (lf 3522863)) (node (lf 1946378259) (lf 12550815898) (lf 13282160193960348811304) (lf 3457383)) (node (lf 100617059360903) (lf 15772262603) (lf 16040911023) (lf 117657945423896))) (node (node (node (lf 9597722763) (lf 136354877866086) (lf 9597722763) (lf 9597722763)) (lf 62126769446959) (lf 118211661586583) (lf 1958111)) (node (lf 99516071190675) (lf 16443154611) (lf 778327) (lf 3473723)) (node (lf 86322065875085) (lf 68723839311901) (lf 59930565173291) (lf 3539313)) (node (lf 11879653513) (lf 15906611405) (lf 63228563054643) (lf 128653330300956))) (node (node (lf 112711552835723) (lf 132504104607919) (lf 66526426865689) (lf 3383707)) (node (lf 5838921751) (lf 12282282134) (lf 63229100089443) (lf 3293509)) (node (lf 106113677893777) (lf 1745101) (lf 68727060930667) (lf 3219847)) (node (lf 129205167038635) (lf 7584096329) (lf 68727329415253) (lf 126456051843126)))) (node (node (node (node (lf 4764917767) (lf 131954281152576) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 6241820755) (lf 66528306077753)) (node (lf 1187857) (lf 32439284424723) (lf 136903761928345) (lf 3309861)) (node (lf 119307280507029) (lf 33539064487979) (lf 1071984270166999206) (lf 3293533)) (node (lf 56628540153895) (lf 729161) (lf 1135039063399416012) (lf 1179664))) (node (node (node (lf 110511187435657) (lf 1982578) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 16443416725) (lf 1711436585663037532)) (node (lf 5570453523) (lf 837769598330101906) (lf 123709890863261) (lf 3277107)) (node (lf 3959644171) (lf 35738222026805) (lf 132506789404841) (lf 3342697)) (node (lf 819750800968704134) (lf 128656552321162) (lf 7584194609) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 136355146301546) (lf 10403045515) (lf 10403045515)) (lf 35737416572945) (lf 999917878962077846) (lf 3195139)) (node (lf 954862087519248530) (lf 31339772796951) (lf 1843297) (lf 3350935)) (node (lf 8117288054694580748428) (lf 35738222010417) (lf 1630361895557480490) (lf 3228021)) (node (lf 1400875) (lf 14966939791) (lf 1666395090623021106) (lf 138548935098396))) (node (node (lf 918828892453707914) (lf 132503030833297) (lf 66526426767385) (lf 3490065)) (node (lf 100615582834823) (lf 35737953558569) (lf 15705358563) (lf 3342663)) (node (lf 123705863905425) (lf 1468220762355195910) (lf 68726792478765) (lf 3441021)) (node (lf 129205167022219) (lf 1513271052548505616) (lf 13724936101522781667380) (lf 138550679928886)))) (node (node (node (node (lf 13355786375) (lf 1753174) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 7852466261) (lf 1693419988130267192)) (node (lf 6493974569610265067656) (lf 11289668611578937106450) (lf 9150593986187708924056) (lf 3309863)) (node (lf 119307280490633) (lf 11584825526706189451290) (lf 1908841) (lf 3514795)) (node (lf 56628540137479) (lf 15638012103) (lf 16175194347) (lf 131951059927056))) (node (node (node (lf 1138699) (lf 128657893703776) (lf 1138699) (lf 1138699)) (lf 1071952929991475342) (lf 12617996333166656897094) (lf 139104664527069)) (node (lf 10403111059) (lf 3825639475) (lf 1135030266232471756) (lf 3473719)) (node (lf 837755303000948874) (lf 33539064504349) (lf 136905372803241) (lf 3178861)) (node (lf 3288670247) (lf 7315497035) (lf 132507192074417) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 138554572243056) (lf 13624369291) (lf 13624369291)) (lf 91882494649641645356941328) (lf 66526426882133) (lf 3293443)) (node (lf 3691192343) (lf 1396146674501828630) (lf 123709890961569) (lf 3473729)) (node (lf 990879889489035404) (lf 175926222979120) (lf 130307900137643) (lf 3252619)) (node (lf 58827026554891) (lf 122059348295822) (lf 134156727894226) (lf 123156980039726))) (node (node (lf 3154255887) (lf 132504104607889) (lf 123709622509769) (lf 3326235)) (node (lf 118209782145159) (lf 66524279136281) (lf 57731273482279) (lf 3211601)) (node (lf 1008894837687255184) (lf 13490512007) (lf 13429788191944845393964) (lf 3408255)) (node (lf 1417261) (lf 63227757748243) (lf 136905641320629) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7e3cc82510fbd 0x1f6e128825b0fb5 0x1f6c3c6824f0f25 0x1f6e03f82288f1b) (w 0x1a0a394c77d0e51 0x219e36c86838efa 0xf8a434c7670d55 0x1484422486b80b2)) (q (w 0x11d43da486d907a 0x1b62438c52110df 0x11d43dc48738efa 0x25243ac85d1082) (w 0x19b4371487780b2 0x213c437883c8dc7 0xd7c33586e090df 0x4b419748798d16))) (q (q (w 0x21f63b3876490f7 0x1d9c3a4487f8dba 0x841f247498eca 0x121e24383708ecb) (w 0x1872353c77d0d4d 0x1dec32648818a42 0x1df43b048838cde 0x221e3be877a910b)) (q (w 0x1d82444c64d0e36 0x148444085010e52 0x22363be86ca9117 0x223e42583f30f35) (w 0x61c37787190d2d 0x19a4397489186d2 0x1d8244ac5071127 0x225e3268887910e)))) (q (q (q (w 0x221435d48999102 0x226e1c283dc910b 0xf8a44ec1cd0a95 0xebc1f1489f80ae) (w 0x1a36336868c9143 0x1d02451c08d07c9 0x22962bf86930ebe 0x8fa33bc71f0ced)) (q (w 0x66c11348a783e6 0x4b40eb83309153 0x22b615882ea9157 0x22be07b81af05dd) (w 0xf92458c3f31069 0xac419648b38046 0x22de127835e916b 0x19ac45cc7850c99))) (q (q (w 0x1d3434448bb8d16 0xcec3e848bd8d5a 0x1e41b983e4917f 0x230e07982ea9183) (w 0xbc2462c0d905d5 0xfcc3c948c78322 0x3e607c84569193 0x22402782890431)) (q (w 0x232e0c780590122 0x8a2466c4cd105d 0xad400448cf83ba 0x207c1c2883091a3) (w 0x1ad63b686b491a7 0xa860c382a10d1e 0x16ea46ac2fb05b9 0x16ea46bc24b0a5a))))) (q (q (q (q (w 0x148446cc6230e92 0x37c0b348db8ade 0x237e108864291bb 0x8aa470c88d0db1) (w 0x5b440848e38d56 0x160c2e148e582d6 0x23a63af86ea91cf 0x178a475c4890c59)) (q (w 0x219c0b348ed8bf6 0x1c7c38e48ef86ba 0x1af2478c6e10e3b 0x1dd436648f38cce) (w 0x2247bc68511eb 0x1ff447cc13b027a 0x1e063c0864c91f7 0x12341b884b509cd))) (q (q (w 0x23f626984e90926 0x23fe25a84b106e1 0x1ab2243c47d090d 0x1df435d49018cd2) (w 0x241617086d91207 0x1a1c387c7670e1d 0x1c2a484c443120f 0x23cc343470b8efa)) (q (w 0x243605f81089217 0x1934356874d0f05 0x1aba488c22b121f 0x6c417846af8cda) (w 0x1fa423187f49227 0x1dd43b949158fda 0x19ae335868a922f 0x2112345c1cd031d)))) (q (q (q (w 0x24663f6881105f6 0x61c363876f0d21 0x246e47e87f68d8f 0x1ada48ec261031d) (w 0x197634a82a30cba 0x1a6248fc6e706d1 0x8fa331c1870cc6 0x17ec315469980ae)) (q (w 0xd84106832c9243 0x18b42ff868a9247 0x174196468b8c56 0x23c41ae4925865e) (w 0x24a60f88008924f 0xd82495c5b10ca1 0x22940c3492d84de 0x24be2fd85e0914b))) (q (q (w 0x1942498c4f50ac9 0x23fc270493389a6 0x24de1c283e4926b 0x189a49cc37b07c9) (w 0x163c2e2493b8bf6 0x6a429b851a927b 0x21a643486bc927f 0xd8a4a0c3c909cd)) (q (w 0x16c04a494382f2 0xdc24a2c3e507ba 0x251e27383dd0792 0x1ab4334868902cd) (w 0x252648481668d5b 0x8fa4a5c4cf103d 0xe34030894d8362 0x2442d883e507c6)))))) (q (q (q (q (q (w 0xcf419d87d6929f 0xd74439877a92a3 0x254e1a788738c9a 0x2556400833b0f99) (w 0x9942e282110471 0x2566290850492af 0xc4243cc87902cd 0x1a6419846c78d8e)) (q (w 0x35a34cc64f03e2 0x54605c843502a2 0x35a4adc4ef107d 0x7c411d495d859a) (w 0x1ab4115495f8122 0x1e1638f87848d5b 0xcb24b0c8bb02cd 0xabc1754963854a))) (q (q (w 0x171a4b3c0f312cb 0x19a43a549698746 0x1ce63be873892d7 0xe241f2496d8ec2) (w 0x25c628f85c692df 0x1d524b9c24d06bd 0x1df43a847558ece 0x25d62b685c48ea3)) (q (w 0x1e5a4bbc38707c9 0x25ee41a897987e6 0x25f63f5819b1061 0x25fe0eb828d0659) (w 0xf924c0c7610c45 0x245c3b149838052 0xd6a4c2c61f0c6e 0x238419149878db2)))) (q (q (q (w 0x262e3b686529313 0x26360c380010d1e 0x1d4a4c7c1d903be 0x9042e249918eea) (w 0x26560ee822c9327 0x1d4e3a987750e55 0xea4cbc43101ad 0xbec40a4999874a)) (q (w 0xa34173499b90ae 0x19543298000933b 0x195610683608ca7 0x188a4cfc5e70c71) (w 0x7f2442c2e1110a 0x1dd435449a1841a 0xbec3de49a38d9a 0x238419249a585f2))) (q (q (w 0x20240ee87e291c3 0x19b633686d28fc7 0x1f22369c5e90c75 0x66c28349a7868a) (w 0x26ae02f856a9353 0x26024d6c2fb06bd 0x148431149818a42 0x26c62c18564935f)) (q (w 0xd7c3a586690dbd 0x1d2e2f386448dbf 0x18324d9c3f30f71 0x1d3439e49b5885e) (w 0x26de0e4823a8e9b 0xc8239dc7750e75 0x9042e349b98cda 0x26f621986469377))))) (q (q (q (q (w 0x1be2383c76d0e0d 0xda41d686e70eda 0x26fe30286448df3 0x27063f0824d0f3d) (w 0x27024e1c21b049e 0x15bc31e49c18f1a 0x271e14682ea938b 0xdc24e4c2ff1035)) (q (w 0x1164229837b08f2 0x27361bd84569397 0x1d9c39649cf88fe 0x16b41c283e68e5b) (w 0x226e2d6889a93a3 0x11624e9c3450f89 0xdc24eac0270056 0xac1ef49d7885a))) (q (q (w 0x63414549d98046 0x140c2a785ba93b7 0x7442a4454f844e 0xdc24eec5c30b8a) (w 0xdc24efc42f074a 0x19424f0c47908fe 0xe1c22c49e38b46 0x21a6434822693cb)) (q (w 0x1fe24f3c49106e1 0x109c1b849e983ba 0x89c27f855293d7 0x1d1c354873d0b76) (w 0x1b3c33786650cd2 0x15bc19286cb0d9a 0x188227fc1dd068a 0x624143466588d2)))) (q (q (q (w 0x1cb447142878512 0x204c27788148513 0x1b2e26484e08d53 0x189a366c9030e8d) (w 0x153a367c51f0bce 0x19a43a386ab0e5e 0x1af435f866f0cce 0xbfc29082e10d76)) (q (w 0x168c1ee454f8336 0x19a648082288ccf 0xda4000898b0dcd 0x16bc2d584f68cdf) (w 0xa3c14b898c8d57 0x10bc2cc86408d77 0x25041db46bd86e2 0xac419a46bf8b52))) (q (q (w 0x1cbe21786408dcf 0x136a39ec86905c5 0xdbc2624869924e 0x121c07c44c38986) (w 0x131621985de81f3 0x136a471c98906b9 0x1fc3c7492788ca 0x61a4c4c7d91283)) (q (w 0xf44051465d8cba 0x24c62d389309317 0x27b626780e102c5 0xbaa4f7c2b10bc9) (w 0x5ec27342a7854e 0x1934443862093e3 0x136a4f9c5e9110f 0x120422949f59112))))))) (q (q (q (q (q (q (w 0xb7c485816693ef 0x27e61a7835a9217 0x15424fdc3cf0b35 0x134c33349fd8ade) (w 0x7c1d0803c8ccf 0xe8629a85c6807b 0x5ac1b149ff8c9e 0xda447487009403)) (q (w 0x12341b8470187ea 0x9044b848e98926 0xc2c1af86231407 0x279e24589e6940b) (w 0x171c2e1821513f5 0x2826167832c940f 0x1162505c13302c5 0x8fa506c4d5070a))) (q (q (w 0x25124dbc5b1136e 0x227a507c3e50046 0x16242b1489f80be 0xed42b54a11875e) (w 0x285645d81629427 0x285e220890702cd 0x286626a838d07c1 0x2426077890902c5)) (q (w 0x136a373c1f70dcd 0x12844fa4a1b88ea 0x287e0e481b8943b 0x19321f0c64f07c1) (w 0x1dcc3ba877f8efe 0x1dd603c89608ee7 0x110c32687850e21 0x288625589f48f0b)))) (q (q (q (w 0xbba511c7730c6d 0x1bc41b44a258356 0x1e1607787848de3 0x23f2513c5a90ca1) (w 0x1c7c3884a2982f2 0x28ae0bb84e88e23 0xc9c516c66d0f0d 0x1b8c4fc4a2f8c9a)) (q (w 0x1b9436149f98e42 0x193416f87870d87 0x28c607182ff0dcb 0x28ce228802908a5) (w 0x961f1802507b9 0x116c2704a358b52 0x28e613d8360946f 0xe3251dc45b08a1))) (q (q (w 0x136a51ec3dd004a 0x1df438d862b08b6 0x28623bdc64d0ef6 0x1204315477d8c9e) (w 0x28fe24084e09433 0xbac520c0270371 0x1e0c3264a4385d2 0xbac0c58a408f07)) (q (w 0x134c5134a4185d2 0x291e0778162948b 0x289a44bc8970c45 0x179c3154a4989aa) (w 0x293629085009497 0xbaa527c4250c55 0x169c3284a518186 0x295629d862c94a7))))) (q (q (q (q (w 0x295e2ff82a90bc1 0xb7a375c6eb06d1 0xe2428e4a5981de 0x145444e851c94b7) (w 0x31c064832e913b 0x297e29a862694bb 0x1152530c5fb0c81 0xebc51e4a6386e6)) (q (w 0x299e1b88a658b52 0xbaa534c1cd0a8d 0x179c31d4a6b81ee 0x17fc15485e294db) (w 0x29c62fd864294df 0x1842377c6ef06d1 0x29ce2ef85e5059e 0x18aa53ac59f0ca1))) (q (q (w 0x123c3154a7788b6 0x28b6516864c94f3 0x18aa53dc45b13e9 0x27e426d4a7d885a) (w 0x28b6516832293f3 0x29fe30084b10c81 0x2a06273842d09d1 0xdc2541c4d309c1)) (q (w 0xe142284a85875e 0x2a2629a85c2950f 0xba2545c2f906bd 0x2572546c2eb004e) (w 0x135444d40bb8176 0x25761aa89c09137 0x23724e0c4d1147d 0x16c44af48dd899a)))) (q (q (q (w 0x279626a89e492bf 0x924e7c4d1139d 0x3dc5124a3f89a6 0x2a3e26984e8944b) (w 0x1afa4abc5a312ad 0xdac4a346bf8c9e 0x197e32f8000928f 0x2330c6610001)) (q (w 0x196400046578cae 0x632d80008cb3 0x61a32dc68f030d 0x1a4c0c3468f8d22) (w 0x1a4e34a81868d23 0xda20c3c697030d 0x1bb41b446958dd2 0x19363c3864c86d3))) (q (q (w 0x1a0233dc7670cf5 0x1db439146818e3e 0x1ba63b686f28d2f 0x1a8234dc76d0d35) (w 0x1dbc32b46a18eda 0x1a3e3b7868e8caf 0x1d5a34ac76f0d29 0x1d7c32c46ed8ebe)) (q (w 0x1a463af86908cb3 0x1c0a375c75f0dd5 0x1d1400046f38e8a 0x1a4e3a286928003) (w 0x1c5a1b4c74506d1 0x1c6432f47038e32 0x1bbe38c86ee8cbf 0x198233fc6d70cfd)))))) (q (q (q (q (q (w 0x168c51f46618dae 0x1c5e2678a468daf 0x272a38cc003129d 0x133c3c2471f89a2) (w 0x119c22f86ee8e47 0x1d5e1e484e08e8b 0x6243afc5490b8d 0x27743b3c59b042a)) (q (w 0x1dbe27b85de8edb 0x18e43c2c3570c3d 0x25ac48b87610b76 0x1e1e3c1877f1106) (w 0x139a4a7c02305e1 0xcec1ad49cb896e 0x103406485e0947f 0x2a461cb8890948f))) (q (q (w 0x2a4e2c785a313b9 0x2a5629385291121 0x1b6254bc05d03f5 0x197c35c4a999106) (w 0x22e433589ec9537 0x2a7e0998322953b 0x163c4ee4aa18676 0x131621384c49547)) (q (w 0x2a962f084290bc9 0xeda553c5a10ca1 0xf941ee8aa980b6 0x2ab62d686509557) (w 0x170c2e382150b35 0x2ac61a68662955f 0x1032559c3ab07c5 0x5c42734ab58186)))) (q (q (q (w 0xd7a55cc4b7156f 0x21fc3114abb9532 0x90428f8abd86be 0xa8255fc5c50b86) (w 0x14d45034ac18612 0x2b161e586469587 0x22563c58f0c8d 0xba2564c0fd01fe)) (q (w 0xac41974acb8392 0x2b3e1c58458959b 0xd6a568c4d31559 0x13244f14a999532) (w 0x2b56120836695a7 0x16c001838d07c9 0xa342ea4ad7876e 0x2b6e120836095b3))) (q (q (w 0x231256ec0230011 0x38450b4adf851a 0x13442704a1788d2 0x2b8e02d800895c3) (w 0x13bc440896d13f9 0x2304221496d8bd2 0x15ec2bc88909183 0x2b9e302862a95cb)) (q (w 0xde2574c0e112c1 0x1c5a575c6610dee 0x3245284aed825a 0x2bbe146832e94a3) (w 0x12f41b84af1825a 0x2bd63238af38976 0x1cba57bc6630e85 0x15bc31b472f885a))))) (q (q (q (q (w 0x1144061840e95f3 0x1d042be4afb88ae 0x2bf6167832e8afb 0x2bfe31182c90bed) (w 0x2c0630084050bbd 0x115a57fcaff0c39 0x180c2f04b0381f6 0x110c0588402960b)) (q (w 0x5bc1b24403887e 0x1bac38a84ae960f 0x2c261e680a08e2b 0x2b3a473c59f11cd) (w 0xef42a84acf81fe 0x198c39b43bd878e 0x2be62f48af89617 0x136a520ca410c21))) (q (q (w 0xe2c22b4b0d8956 0x2c3e1c183708717 0xcc2588c3a311cd 0x1b641af4b13827a) (w 0x138e22d84e2962b 0x21ca58bc17309cd 0x186431d4b19867a 0x2c760f783309637)) (q (w 0xe061b6838115f5 0x2c7e14683f90ba9 0x221a590c2b105d1 0x1a8c0f1474b8e96) (w 0xac0db4b238d22 0x2b0a592c5170a2a 0x16142e14ac38b42 0xffc0738444964f)))) (q (q (q (w 0x2cae2c285629653 0xdc2596c53d06e1 0x145223dc48508f6 0x3fc1c54b2f8a72) (w 0x125c24783708717 0x2cce167860e9663 0x18b259ac2cf0c51 0x183c3154b378a7a)) (q (w 0x2cee19e835a9673 0xd72287c50f05dd 0x181c3144b3d867a 0x2d062c58646967f) (w 0xae25a1c6070c89 0xcb45a2c331018a 0x2d262d384f8968f 0x78632d86a103c1))) (q (q (w 0x2d2e3c087550ba1 0x147c2824b4d89de 0x11525a8c627169f 0xa94197445587f2) (w 0x2d560968a1496a7 0x4a25abc53f0c59 0xf244e04b59806a 0x151c0c5860e96b7)) (q (w 0x2d7e2688afa96bb 0x19125b0c5ff0c55 0x37c0b14b638942 0x17fc15685e296cb) (w 0x2da61a4835a96cf 0x177a5b5c5910c85 0xac45214a47948e 0x2dbe1d783dc96db)))))))) (q (q (q (q (q (q (q (w 0x1aca5b8c1d10a8d 0x115a12ec25d0d1e 0x18b2359c3870eca 0x22400447658a3e) (w 0x14d40dc4b73811a 0xb142fc4b758a7e 0xdc2162c5d10bae 0x9dc2e24b778c0a)) (q (w 0x26fc1b84b798b0e 0x1acc57183e496f7 0xde25bec3851136 0x2dfe220843f002e) (w 0xe145be80c308ad 0x16243234b7d950e 0xdec57d4b8186e2 0x21ac2b54b8386da))) (q (q (w 0x2caa435c5a9076a 0x1bd2595c5a9075e 0xdb42604b858d2a 0x95412c8662970f) (w 0x14a40cb85029713 0x2e3607781669717 0x14025c7c2bf0541 0x5bc1b14b9186e6)) (q (w 0x1bbc3ad85f49727 0x2e5e03c83e4972b 0x146a5ccc3c913ad 0x16b45be4b9b8a3e) (w 0xb2c20f8b9496fb 0x2e761da83e2972b 0x2e7e20580fd08a5 0x10145d0c5fd0bbd)))) (q (q (q (w 0x18f45ca86369747 0x2e961e585c2972b 0x2e9e2d185351136 0x18b2532c36b14c9) (w 0x1cbc1b84ba98a6a 0xf92397c5831622 0x2aa61c2889b1552 0x2c461b5836f0931)) (q (w 0xdac5d5c37b1555 0x1d9e1e58766975b 0x27725d2cba5155d 0xad419a47678ece) (w 0x27ae1e489ea975f 0x18aa5d8c6b7053d 0x1bbc3ad4b7796ee 0x2ed606c8a149767))) (q (q (w 0x2ede0da83890a35 0x2a1a5dcc425081d 0xe1426a84570186 0x15941da81f89777) (w 0xe8c44e41f98ac6 0x160c3234bbd8a2a 0x16b41be8b2e977f 0x2f060e481b6965f)) (q (w 0x16625e1c2030cc5 0x16e41af4bc586de 0x220c43e86d90c46 0xdfc1f245b98f02) (w 0xdec2058450978f 0x2f2e468832e9793 0x2e024c0c8831301 0x23fc3224b8191fe))))) (q (q (q (q (w 0x2f3e14682e8979b 0x242a5e8c6070c55 0x180c3224bd381be 0x2f5e336832497ab) (w 0x170a5ecc6c305c1 0x190a5edc371079e 0x10bc3074bdd842a 0x1d25f0c62917bf)) (q (w 0xfa43784be3879a 0x2f9e1c3845697cb 0x7925f4c3f30fd9 0x1e3a5f5c65b0d42) (w 0x120c22b4bed87e6 0x2fc61f987f297df 0x21a24fcc4ab13f1 0x1fca5f9c34f0956))) (q (q (w 0xc2c3fa4be997d2 0x2fde0f9833497eb 0x2b925fcc1d70475 0x1fca296c52b0a5a) (w 0x4dc3304bfb97da 0xc0c5b44bfd826a 0xd6c164863a96d3 0x92432d4bff8692)) (q (w 0x238459e4c018486 0x12cc1b848e1867a 0x300e27084b3896e 0x301619b830106b5) (w 0x301e1218249030d 0x2f02604c3090cc5 0x177a5e0c023046a 0x8f2605c42f084a)))) (q (q (q (w 0x7cc198408b8116 0x303e04883e6981b 0x8fa608c4250819 0x1942609c9b70376) (w 0x268411f4c1589aa 0x3844a449a1847a 0x305e0d485169293 0xcb255ac4251569)) (q (w 0x2ecc57f4c19855a 0x2ece15a832e95ff 0xf260dcab911d1 0xf605080a5039e) (w 0x2af612785211579 0x30760ad80b902bd 0x6ea60fc2150c8d 0x17fc2f04c21839a))) (q (q (w 0x6a411c4c23855a 0xcc4062832c984b 0x30a62d883e4984f 0x30ae1c3808d07bd) (w 0x1942451c3871145 0x6441154c2d8992 0x18b45ae862a985f 0x1d4e3a985d096bb)) (q (w 0x1712618c6af185d 0x8742a94c3384ca 0x224c3a685bb0a06 0x1abc1144c3592d6) (w 0x2416482835e986f 0x18e261cc0c10011 0x80c4c64c3b8aee 0x30fe0d882ee987b)))))) (q (q (q (q (q (w 0xf8c1c280611825 0x2412620c5b107ca 0x268c192490585f2 0x279421284569347) (w 0x16b44b74425870e 0x310e1d1851a92df 0xbaa622c3850a39 0xbbc0dc818b0576)) (q (w 0x6740ca898c988f 0x312e1e784c09893 0x1742626c6450c86 0x9443c84c4f89de) (w 0x2e762d48b9c98a3 0xdda629c6a10cb5 0x26442ea4c55970a 0x3166357822698af))) (q (q (w 0x2a2a62dc29905b9 0x11241f24a8b849e 0x317e13a836098bb 0x114a630c5e90c3d) (w 0x8542cc4c63893e 0x2f3a632c3610c86 0x19b411383210322 0x66c41e4bcf8d5e)) (q (w 0x31a62d18bc698cf 0x168c557839f07c9 0x31ae29a8516955f 0xc82636c42f0c51) (w 0x310a1a0c28f0682 0xd34448437d86fa 0x31be2ca86469887 0x20ca638c1911339)))) (q (q (q (w 0xe7c1c64c7389de 0x31de2b7863898eb 0xe3263cc4330c55 0x19c4c64c7b873a) (w 0x13bc2e9406580ca 0x168c29e85c280cf 0x31fe2c4864298fb 0x31fc1b883a30c51)) (q (w 0x17ec3158c0b0bf6 0x15941e5856a98ff 0x19442238a469903 0x8b2641c5df1816) (w 0x16a46414c85921e 0x24460cd89109907 0x1102633cc670fd9 0xd3c3e54c8781de))) (q (q (w 0x322e2648a269913 0x323640281330fa1 0x323e2cf85870ac9 0x18aa648c0ef1215) (w 0x26e43264c839906 0x2472649c33d1373 0x16bc0dd491d84ce 0x2b7264ac23b046e)) (q (w 0x2b7611d823900ae 0x79c64bc331184e 0x190c219860c9933 0x16946194c9b8c8e) (w 0x327e2d28238993b 0x1472650c3890059 0xfcc40b4ca389ea 0x329e213840c994b))))) (q (q (q (q (w 0x26824dec9bd0c19 0x3272654c23f03d6 0x162c2b24cab8b22 0x32b62d581eb0b17) (w 0x182a657c1e70661 0x11d43d3460b937a 0x11d43d849bd8faa 0x168c2e34cb19072)) (q (w 0x101e20383709967 0x318a65ac5a70a35 0x318e1b5836f081e 0x32de3e484ab1075) (w 0x1e8265cc5e910a9 0x1fba65dc7a50bd2 0x8341984cbd89de 0x4a44cb8120997f))) (q (q (w 0x33061e78598932f 0x330e322864303e6 0x1e4a5f6c26d17d9 0x16ac4534ca5994a) (w 0x33160f9856a914f 0x331e1b5836d098d 0x178a664ccb7105d 0x1912665cbb3018e)) (q (w 0x402660c6431982 0x8f2666c4531466 0x69c0454ccf8366 0x84013823c8117) (w 0x30e4669c64f19a3 0x323a66ac2ef05d2 0xe8c5344cd783d6 0x18b266cc6290c56)))) (q (q (q (w 0x183c217836d14d2 0xf045484cdb99b2 0x18dc10381c3058e 0xcba548c5bb0c72) (w 0x33761678a0900ba 0x193c10882150471 0x8f402c81fc99bf 0x338e29085ba99c3)) (q (w 0x176427c4ce5849e 0x2fbe2688bee99cf 0x190a674c53d0b91 0x23344fa4ceb8c0e) (w 0x14fc2e34ced89ae 0x33c613585c699df 0x278a679c5830c85 0x332c0a04cf589a6))) (q (q (w 0x33de196832f00ba 0xc923a9c7530a01 0x1a9c44682290086 0x7742a94cf983ba) (w 0x33f629d851699f7 0xf7a67fc05f0285 0x1df41f143df87c2 0x168c2d6854687c3)) (q (w 0x340e17c8aba9a03 0x225627788950f05 0x341640484690f55 0x341e3fa84690f51) (w 0x342623184690f65 0x34243de84651089 0x208423a87ae9a13 0x176c06482ba9a17))))))) (q (q (q (q (q (q (w 0x342c4154d0d859e 0xb3c1744d0b9a12 0x114c68682ea9a1f 0x16bc4a64d118c56) (w 0x344e27b85e4929b 0x8e268ac26106c1 0x30415d4d1780b2 0x194268cc2ef05d2)) (q (w 0x2446204d1b8b56 0x345e68b823c9883 0x191c02883d300e9 0x13a268ec15902be) (w 0x73411e4d1f91d2 0xdac5574d2183a2 0x348e1db83e2955f 0x349622d862d1a15))) (q (q (w 0x63a4d9c9b30f11 0x1da693c27b04ea 0x18241b84d2980aa 0x347e25b8d1e8c13) (w 0x34ae59880d10255 0x2ad2696c4391295 0x1545f14ab58896 0x2a262d08a8897c7)) (q (w 0x2a1a4e8c4d513a1 0x168449f4a8789aa 0x2dbe2d48b6e927f 0x30aa451c4d51145) (w 0x13542124c2b89aa 0x321e2678c86884b 0x3112612c5af1849 0x13543594c458b5a)))) (q (q (q (w 0x2e0e26a8b828d67 0x2e32594c4cf1651 0x133445c4b8d899e 0x251e1b789469a5f) (w 0x304a554c4d51551 0xc6204c138b62 0x2eb626a8bac9883 0x299a49bc4d5126d)) (q (w 0x133c50b4a6789a6 0x2c9e2cf8b26942f 0x19424a4c4cf1291 0x133c54e4d318b4a) (w 0x4140028106953b 0x41e26a8bc8820b 0x332a5e4c4851705 0x134c4a34ccb856a))) (q (q (w 0x2aa62d68aa8928f 0x24da620c4d51881 0x111c62e49378b5a 0x25de26a8976888f) (w 0x166262ec33b10e5 0x19cc0424d338422 0x17c1db46738cb2 0x2a9430885e09a6b)) (q (w 0xc002813e8c23 0x34de1058890827f 0x7f269cc4ef0a05 0x34ee2af80610422) (w 0x19ba2cdc36b0b35 0x140dc4d3d87fe 0x16942e24d3f8576 0x350e01082ee9a83))))) (q (q (q (q (w 0x33622a4c59b0a91 0x139a2cdc2ef0362 0x14844324d459732 0x13145234d4790a2) (w 0x352e269892a9a93 0x6826a6c4d51255 0x2c2c2984d4f8d3a 0x16c404989829617)) (q (w 0x18a416782ea9aa3 0x355615482e89aa7 0x16762b28c810b39 0x355e426852110c1) (w 0x3566424852110ad 0x356e41485e91059 0x5026aec5910b89 0xf4c03b4d5f817e))) (q (q (w 0x358e02b83309ac3 0xcba6b2c2111939 0x2a5c1974d67817e 0x258e0c68963152f) (w 0x1405f81b905cd 0x35ae07d82ea9ad3 0x2daa6b6c59f0b89 0xcb2305c5910c16)) (q (w 0x12dc4f04b6b8422 0x35c60bd83629adf 0x15926b9c4d309cd 0x7245904d758b52) (w 0xa940c74b6d96da 0x35e6214860e9aef 0x35ee42f85e910b5 0x1b520f0c20303c1)))) (q (q (q (w 0x17a43fa46d58d26 0x35fe13383609afb 0x309c198805f0281 0x360e68387e89b03) (w 0x27046c2c43316b9 0x3626290861e9b0f 0x1792289c51307bd 0x4bc3304d8b818e)) (q (w 0x5d41b14d8d8262 0x159c5a485689b1f 0x9cc13c8d768ad3 0x364605f83349693) (w 0xbaa6c9c02905dd 0x36561588b21004e 0x6ac6cbcd7705d5 0x2e243784d99804e))) (q (q (w 0x11641ce89d69b37 0x2f1430649d788a6 0x29f25e2ccc11936 0x8c6a14a7d8c0a) (w 0x36761bf83de9a87 0x367e24084950205 0x368615882a50c1d 0x15aa6d1c1af047d)) (q (w 0x85464d4da58b56 0x15926d3c361178a 0x353a6d4c59d042a 0x34846bb4dab8d1e) (w 0x36b60d78d4305d2 0xba22a4c5490b8d 0x6b46bb4daf8362 0x1b4a6d8c2eb05de)))))) (q (q (q (q (q (w 0x2f8431646d38ee6 0xbba5f0c53f0ee7 0x118c4fa4db381fe 0x14b4233861c9b6b) (w 0x38c442452d95ca 0xb7a442c2ff08d2 0x6941774db78532 0x36ee0f38c269b73)) (q (w 0x36f632185c10c51 0x5946dfc1330f91 0x36f66de83609b83 0x28e46de8607031d) (w 0x18a213ac36104ea 0x167c4d84dbd8bf6 0x3bc06f87ae9363 0x1f940ee87f09b87))) (q (q (w 0x1eac07087fa9b8b 0x1ea407087e89b8f 0x1fc3ce47e99b86 0x31643264dc383ba) (w 0x1fd40cd884e98b3 0x145e2d085169b93 0x30f26e5c0ef05c1 0x37361158227008a)) (q (w 0x1b7e12786df19c9 0x162a6e7c2ad1609 0x93c1ae458b83de 0x374e6cc82ee9ba3) (w 0x61a6eac29705c5 0x12fa6ebc1c10592 0x37660ac815500e6 0x197a6edc8bb0e2d)))) (q (q (q (w 0x1e3440b4ddd8102 0x66c424478d9386 0x377e11588cf0fe2 0xa0a6f0c56f19f5) (w 0x378e05280a1039e 0x22d255dc2fb1575 0x3042294de583da 0x85c10a80a49bcf)) (q (w 0x69e0d3823c9bd3 0x325a6f5c07f02c9 0x128c3774ded83e6 0x37c6185835a9bdf) (w 0x34da558c3491561 0x17926f9c5bb07d2 0x2e243ae4a5d94ba 0x37de02281e49beb))) (q (q (w 0x63a6fcc5b70c71 0x1bc26fdc26304d2 0x17d26fec4a70946 0x8aa6fac2c91bea) (w 0x37ba6fbc2271bee 0x3dc1774def894e 0x3462700c1b51bff 0x71c5854e038b96)) (q (w 0x8a400881a29c0b 0xaac1974e07844e 0xce419b8c089c13 0x3026127835d116e) (w 0xfbc25384a30df1 0xd7436d8917138a 0x1be609d80088db7 0x382e2dd86170c71))))) (q (q (q (q (w 0x383632d869b1c0d 0x27d470384211101 0x196c357846b0d36 0x302419c864d0de2) (w 0xc24181835d03ba 0xc24572469b916e 0x383e046896e9c0f 0x2f92559c0791565)) (q (w 0x1d342a94be59712 0x384e048823a9c23 0x268270ac6611bf9 0x6bc11e4e178126) (w 0x2c6c4fa4e198126 0x220c4c388830ee2 0x2c6e0b480a6930f 0x18a270dc1370ca5))) (q (q (w 0x12543154e1d8a6a 0x13d40d48cfc9c3f 0x1a442be4cfd8b56 0x2f5e5eb864c8afb) (w 0x38861358265031d 0x2254cc4cd1531 0xebc2b34e238126 0x30ca713c5851c4b)) (q (w 0x306c5474e298b0e 0x38ae0bb8a8e9837 0x1032716c4a11505 0x2fe2717c5e5154a) (w 0x1e411e4bf980f2 0x38ce07586529c63 0x2ac00783970cdd 0x18ec1e280410846)))) (q (q (q (w 0x5240b2816309b6 0x19ac38e87710296 0xc8c368888d0d02 0x13341a281330956) (w 0x8f41ec851c8083 0x52647484ea8157 0x23f20a5c0231841 0x10642fc43c582da)) (q (w 0x1336598862c8847 0x5dc27545f98a7e 0x1a062fd864489d7 0x2c62368c53d0b8d) (w 0xe5429948fd849e 0x18b271ac5030a0e 0xf3c1b84e378a72 0x32ca71cc5c512d2))) (q (q (w 0xa5c5174e3b84fe 0x5841714e3d826a 0x64c4c64e3f845a 0x4dc1a18e3f0332) (w 0xd0471e8a2f0642 0x193433686c30d5e 0x394075898c8683 0x386e09a8e1a9c7b)) (q (w 0x3947194e418cb6 0x26e60ee89b89c67 0x139c25b89e709d1 0x39162c18d6c9c87) (w 0x108e2e984230bad 0x198c34b875d09e2 0x13d463f4e478cb6 0x392670d8a2e98ff))))))))) (q (q (q (q (q (q (q (q (w 0x392e0cd8adb044d 0x3772726c53b0c51 0x32415b4ddd8106 0x13cc6ee87249c9f) (w 0x394630086448e4b 0x82c2dd83990a61 0x37740c34531840e 0x38e62168e389ca7)) (q (w 0x1462715c4951c55 0x8a265accb509f6 0x14fc0c748bd917a 0x83410a85669cab) (w 0x33e436d85549caf 0x1b6439c81dd0ade 0x1b6e19e824f06ba 0x17142e385931659))) (q (q (w 0x1a9c61782ee965b 0xd7447786d901b2 0x9f413b818e8d4f 0xc840598b8e985f) (w 0x29b43bd4b8f864a 0x33e603880a494db 0xba468b8cd11871 0x29b272cc1b1187e)) (q (w 0x336a536c8830ee2 0xc8a72dccd9059e 0x345c66a4adf95be 0x3976079800899ab) (w 0x338c1f483091149 0x1d1c19c833706be 0x397e44188730db2 0x24846de83a316e1)))) (q (q (q (w 0x1a041d18af296e3 0x18aa730c9211b7a 0x2cfc30385470746 0x6343038cc0967f) (w 0x39960e888e69cc7 0x1412582c2a91609 0x107c2fb4e678322 0x16022fbc61f0c46)) (q (w 0xcdc1848af795ee 0x1b64439835f0672 0xfbc34d4e699106 0x5a40ad469b87d2) (w 0x39b612788729cd7 0x220c36c87610d35 0xeac1ef469b849e 0x39c61208e449cdf))) (q (q (w 0x198c1df87430b01 0x18b2739ccfb0aae 0x38d273ac539092e 0x39e63318e778e6e) (w 0x390a73dc4c9154d 0x37746034e7d82e2 0x15062a083709cff 0x1e16290878519c5)) (q (w 0x1382740c1a51a31 0x2acc2aa4e83936a 0x64406c82ee9567 0x5dc2734e8582ce) (w 0x7744d188ce9d0f 0x28408f815e9347 0x1f4c2f487d69d13 0x3a2e17d87c08fa7))))) (q (q (q (q (w 0xd7a151ca9b0545 0x19ac36c8b8d0132 0xbec6e586c11206 0x64441c880f0fd6) (w 0x18cc3104a9b847a 0x1faa746c76106b6 0x3242747c079171a 0x203c3f582fb15de)) (q (w 0x4ec7114e9180f2 0x2a6c41c8e91027a 0x1a0c5c64e238306 0x9344d64e918db2) (w 0x1fac748880f1d27 0x310a74ac83900fe 0x23bc1f582f305ee 0x1f72621c0ef10f2))) (q (q (w 0x4e2711ce231d2a 0x1c5c643867f016a 0x129c1f886f100f6 0x1c7431084db0842) (w 0x3a44341870b10fa 0xd7c36c86dd0dc2 0xc543f5880f05f6 0x20e441d8241028a)) (q (w 0x3a4623188388cff 0x60c711867f8cfe 0x6bc66f8dac9c47 0x20d400485c50b8e) (w 0x36b64b3895f07e6 0xbbc0eb81910449 0x59c09680d90662 0x896357868d02ca)))) (q (q (q (w 0x3a5e1268e958c9a 0x226d6cdad0fba 0x1f744af823d035e 0x259c6d6807900fe) (w 0x6bc66a495f901e 0x3a660f88b129b5b 0x1fc74b4e9b8012 0x22bc4b38e9a9d3b)) (q (w 0x1f741208e949d37 0xa0665f82809d3f 0x3a6c3ee807f1d3d 0x257e0c18e2312be) (w 0x18841ad863309b5 0x21f436c871b1c47 0x388a74dc6870d06 0x240c38e86d90ec2))) (q (q (w 0x2bc416f4e238d82 0x3a6c71180ef0e2e 0x1e4c3d2878f05f6 0x257c3cb4af188c6) (w 0x3a7e335871692bf 0x8fa578caf10f45 0x83c0ae4ea18126 0x28843e04ea38662)) (q (w 0x136c0a3835a9d4b 0x19ac38e86d90e2e 0x3a92360c6c11206 0xb7a753c46305f6) (w 0x388c75280ef15de 0x27e43e08aed08c6 0x20ec2318ea71d36 0x27e64af81691072)))))) (q (q (q (q (q (w 0x206c3e284631441 0x19f409c4aed903a 0x27e457641398cb2 0x63a33ec95f02d2) (w 0x35dc19649f9995e 0x8fc11d81a504c6 0x259c00481f1010e 0x8441984aef915e)) (q (w 0x118c66489f4995f 0x90c5ff86c69c47 0x2a6436c87710492 0xb4c085888312a6) (w 0xd3c2558aef0fba 0x5a471188650faa 0x257c0b4867d15da 0x34ba4afc82f0cfb))) (q (q (w 0x2643cb4aed8cd6 0x1b641ae87eb171a 0x1f7204ccaed1106 0x1e40c88221047a) (w 0x2cc1514aef8482 0x388e03f87968547 0x2e3274dc2ad106d 0x5a404c4ea5917a)) (q (w 0x333e0498cce8133 0x9042e2895d0a8e 0x3aa607789609d4f 0xf4c3cb85c31161) (w 0x18b408e815d00ea 0x388c3ee81f11a42 0xcc40b48ea900f2 0xdcc1ef4eab831e)))) (q (q (q (w 0x3aae755895e9d5b 0xe442518c430f2d 0x1c3c38d844309b6 0x3bc5c686870d06) (w 0x4e41ff85d49887 0x136c02186331d36 0x1a344c8871b0e2e 0x110c389870d0e16)) (q (w 0x310c03c83df06e6 0xf4c004800b1d4e 0x14c03a845b092e 0x574315862917c6) (w 0x62c06882cf0556 0x5144af83151d56 0x3bc198828d02d2 0x1c36711896087a7))) (q (q (w 0x3bc1e981e70fba 0x2641988169065e 0x96c67787f28133 0x220c36c835f0482) (w 0x6f434986c90622 0x1932188c6130216 0x1faa1e9c24d186e 0x2b743ee40998132)) (q (w 0x37f256ec241049a 0xd7a61bc4db07e2 0x3bc5aa4c4384ae 0xd4a04cc0990fd6) (w 0x2e141bc43538daa 0x26604c883a8dab 0x2b743ee8e231d29 0xca44b38009115e))))) (q (q (q (q (w 0x2ed41754add8f2e 0x5a4096813d15ba 0x26de04889b695bb 0xbbc0e68ea31aed) (w 0x18ac3148119023a 0x2894751818e970b 0xcc4029815c976b 0x36840698bb50012)) (q (w 0xcbc4b382a5170a 0x26604c895f15ba 0x301a2b3c58d0acd 0xd3c536458d85e6) (w 0x2e1613e8cee95bb 0x1f225dac035024d 0x2646648add95ba 0x150c316409992be))) (q (q (w 0x3a560a38a1492bf 0x258204cc0991075 0x2644074ea380fe 0x26240b24099905e) (w 0x834198812d0e2e 0xb3c1b081d1031e 0x19ac22d862d0c56 0x3a9e66488b913ea)) (q (w 0x63a755c0ef0fd5 0x116c31582cf1afe 0x2d42204eaf93ea 0x18ac362845b0ca6) (w 0x247415e82cf0626 0x6440e08011047a 0xb8c16f80790086 0xd540778b8d0e2e)))) (q (q (q (w 0x3aba189c613051a 0xc4c3e087f70956 0x193433587110d86 0x42c7538d151172) (w 0x1e2a189c17502d6 0x36d441c46c580fe 0x3a9e0b58db59992 0x3a9a757c91513e9)) (q (w 0x118c3d143138626 0x1f74077870c9d4f 0x21ec38b4eb18fd6 0x24b45f848bb9176) (w 0x3ac40ba88bb0f1e 0x33ba189c1750626 0x14fc6bb48bb84f6 0x116c41a862d18be))) (q (q (w 0x1e5c44484db07e6 0x3ace65f836097e3 0x63a5f8c17517e1 0x5041974cdd99ba) (w 0x18ac0e68cdd1d6b 0xba449181190c5a 0x2fc44b3816b05d6 0x264189816b1992)) (q (w 0x26604c816b1b6a 0x136c1f9846310b9 0x26604c882e8627 0xf4a5f8c9250011) (w 0x79c3ee83d380fe 0x75c1e94db583ae 0x321c05a813887a7 0x1fac75cc7171d6f))))))) (q (q (q (q (q (q (w 0x1c6c38587210d1a 0x3484316845b09b6 0x3aee03c807d00f6 0x3aa41a683490621) (w 0xf4c3ee8ebb14da 0x36d418a82ad031e 0x18ac2198b328623 0x514250831114f6)) (q (w 0xcc4407883b0f2e 0xc4604c8183029a 0x2a6a1e9caef1719 0x19fe0c180790cfe) (w 0x324453dc2fb1071 0x2a6a33fc67f1537 0x203c33f87dd00fe 0xa3425084391d5e))) (q (q (w 0xc4457883110132 0xc440b484c28623 0x53419743118132 0xc4454dc4c30cff) (w 0x10cc6d043118132 0x2bc4250877a95e3 0x2a6c33e80990622 0x5ac26143118132)) (q (w 0x3a9204cc0990622 0x264417416b849a 0x220c36c89728133 0x10b41d1849a8623) (w 0x8ea261c62b0c52 0x1dee0f3867d84c6 0x1ea64d28bf50f51 0x25ce4d289c90f59)))) (q (q (q (w 0x8f24d2c1ef191d 0x20d24e4c269034a 0xae254dc7dd1cda 0x4ec0a68b430d02) (w 0x1e5c711816a95e3 0xae20b5c7dd0fd6 0x2645e880c51242 0x75c0b54b338c9e)) (q (w 0x36320b5c1690662 0x28544b086f10106 0x181432384c10772 0x1f243ee88df0422) (w 0x2ec060812697eb 0x18ac49086050572 0x2fd2647cbd1006a 0x2fd60c787eb01de))) (q (q (w 0x5ac4074db58662 0x2ccc6da416b95e2 0x11840b58183191e 0x193c04c8bd108ba) (w 0x24243f5416b88b6 0x360404483df06e6 0x31457881410306 0x193c04c812d0652)) (q (w 0x2cce20b871495e3 0xfc41f58c8709b6 0x1a1c341870f0e36 0x1fac3cb8e23171a) (w 0x3a962fd8a469b6b 0x1f740a281691b69 0x28743234db58c5e 0x63a75dc2111d5f))))) (q (q (q (q (w 0x29c2647cbd1191e 0x33aa75ec6811896 0x1bc2625cb431896 0x3aec6474ceb9b1a) (w 0x7ec2c48eae991f 0x312c15c80071662 0x323c2478ebd1d76 0x312e32780990662)) (q (w 0x13dc59885891c49 0x17ec6de8a470a76 0x323e24784d50c9e 0x2646da8c4b0305) (w 0x20bc0b58af10c9e 0x18b42a1837082d7 0x7ec0c785891662 0x191c32282110c0a))) (q (q (w 0x19fc19689251686 0x2e45da8bf495e3 0xcb44928141017e 0x118422d8bd1065e) (w 0x2a142b14bf588ba 0x2a165fa882e8ac7 0x63c75d8ddb0fd9 0x4b41968bd1176a)) (q (w 0x24940a080b9017e 0x1c5c3f54bf5865e 0x128426d87210d1a 0x3aec0fd85890c8e) (w 0xcb45fa8b31105e 0x2a141978925025a 0x2640b58af10306 0x16ec41a416b8c9e)))) (q (q (q (w 0x2a16323856d0b22 0xa041f985c51069 0x624542814d0c7e 0x22c2140c7970c9e) (w 0x1d3c1408d770a7e 0x1e5c711824d044a 0x147c31587dd101e 0x116c140c1690c5a)) (q (w 0x204474e87988e9f 0x2643ee874f1163 0x1d3e0b581690c9e 0x18946bb81c91965) (w 0x20d432386450b22 0x1c8426d83f30942 0x1e5c711824d044a 0x1fc3cf4a85901e))) (q (q (w 0x46454282ee95e3 0x22c40b487dd0502 0x2643a781690fba 0x2fc2140c16b0c9e) (w 0x259c140874f951a 0xfa469e428182d6 0x264404180810baa 0x93c326877f044a)) (q (w 0x22c613b8d5c844b 0x1f743278225106a 0x20d2542c62b0bce 0x2a146bb8b85044a) (w 0x1f74327880f106e 0x18ac2f382b1051a 0x89622e846108b6 0x143c63a4a85905e)))))) (q (q (q (q (q (w 0xc04483df01b2 0x36040968141142a 0x143e26a8ebb0662 0x2a6c06c8e9513e9) (w 0x143c6bb8b85176a 0x18b43e489670c9e 0x143e31586050176 0x203a509c1f71425)) (q (w 0x16541b8450f8a1e 0x2ed64fa84a10c8e 0xd2c1a384a51121 0x2a6c4fa83ef07d2) (w 0x35dc0de8b85106a 0x123c3e4864f176a 0x20bc407850f092e 0x193c04c8a850306))) (q (q (w 0xd1e0b582810306 0xa041a389251d69 0x135440f816b12ce 0xa0626a881e82d7) (w 0x388c36081690f91 0xbec0778c9105be 0x20e43f5880f08c6 0x143e03f87a2868f)) (q (w 0xc24181834b030d 0x2a1612788b706ba 0xa340b583470fb9 0x1e5c7118e96868f) (w 0x160c42b4bb58fba 0x2ed44074bf190ba 0x1bfc1fb4bf582d2 0xe643778695150a)))) (q (q (q (w 0x12a432285e70c3a 0x1b8c43e84a1094a 0x1296326878113ea 0x1f7404b883908c6) (w 0x193c04c84a98f92 0xd1c5fa8183101e 0xfcc5f8434782d6 0x2aec5fd46ff8f46)) (q (w 0x160c3c68ca50dfe 0x249410881fb0a9a 0x5a433f8647065a 0x2bbc4b0467f8fba) (w 0xd7a37fc64f1576 0x193c371868d07a6 0x188c1b98b9a87a7 0xf4c389876b0886))) (q (q (w 0x372c0c8819b1062 0x3bc23182fb0d82 0x20e43f5880f0f92 0x1f7433f86c18c9e) (w 0xd1c327809902d6 0x19fe0b48bb4868f 0x25c3e484a50fb9 0x203c231867f0306)) (q (w 0x193c04c816b1072 0x261a04cc82f068e 0x26440f416b869e 0x8445a2409989aa) (w 0x2a5c1964347831a 0x1e8c17d878e894b 0x2a1657681648cff 0x326a54bc0f71ba5))))) (q (q (q (q (w 0xcbc0c782b1195e 0x2e421b80d6968b 0x2ee21b80ba8173 0x2e6e3e8834f10bd) (w 0x22c25dac0570281 0x30c417748b18c9e 0x75c0c8822c97e3 0x1f240b5883a97eb)) (q (w 0x30c6758881e82d7 0x3bc625c1331429 0x207c3fe87eb0f92 0x264618816918eb) (w 0x66c14485049923 0x1b0636087dc8513 0x258432680d917e1 0x93469ec07f194b))) (q (q (w 0x26604c87fc9abb 0x388c3cb824d1949 0x1e5a6e9c7dd1b6b 0x374c6484ddb849a) (w 0x223456f8a0a9c4b 0xcec1ae86d90d06 0xa34516488d8266 0x20d44ff8b851486)) (q (w 0x1f743278241049e 0x1f2419d8133111a 0x2b7e0ee8a2e911b 0x324471281691119) (w 0xcf441d4e258132 0x2ff42318c369d2b 0x59441c87971076 0x1b6437086830e3a)))) (q (q (q (w 0x3a54477835d01da 0x3b63cb8e23049a 0x5ae65b816b1071 0x3292076c0ed02d2) (w 0xe4420146e19c46 0x30de62e87c88e3b 0x160c41981dd17ad 0x20d419d81330b8a)) (q (w 0x93c120864f0f92 0x36d40b48c371d2b 0x207c3ee809901da 0x203c4178e251922) (w 0x3b60c882ee8133 0x262648c31b0451 0x3aac40f409989aa 0x1fc57681671c4b))) (q (q (w 0x1a9a576c7dd0f2e 0xcc2353c07f049a 0x2bb25fac2ef17ea 0x63a576c7dd1b6a) (w 0xd1c0c74b6b96d6 0x22ac62c434796d6 0xd5c6e548ab942a 0x193453688ab0d86)) (q (w 0x1a343858eb894db 0x2dae26d87210e36 0x37ca536c19b14d9 0xd341e981c11616) (w 0x2a6c455896b0692 0x1174230864d0f06 0x184c3ee824f0b66 0x20d254dc83b0fd6)))))))) (q (q (q (q (q (q (q (w 0x20c454d8b0b9752 0x20c0408b6b14da 0xc540a287eb0fba 0x87c71f4a6d9076) (w 0x1abc36181390166 0xc543268a151156 0x66c6dac0810106 0x5143f587dd1c4a)) (q (w 0xfa436a84449be7 0x28543878139016a 0x63a36ac1450f02 0x1b5441a8a891bd2) (w 0x2f446f9883114aa 0x118422e845b14da 0x1e4041808116d6 0x1fac0a283150fba))) (q (q (w 0x25fc17146d59c4a 0x240434388f3045a 0x2dae5c68a6d8d12 0x8a41798bc30de1) (w 0x93c45b83e911de 0x64c0cd88311616 0x116c230845d16d6 0x240436c871b09b6)) (q (w 0x1b545c686890d06 0x1b5671287eb0fba 0xd1e3238681068d 0x1fac0cd81451b69) (w 0x29541a348ef92c2 0x20c422d8a9b17a2 0x28543878eb6868f 0x2041a38a9b8f02)))) (q (q (q (w 0x1fac0a283150106 0x23bc25089610fba 0x1cc59843478fba 0x63c068862d02be) (w 0x2e1429a89ff04ee 0x23bc4188347106a 0x193c71286d50942 0x9dc67c43478fba)) (q (w 0x23be57e862a8dab 0x55431583d11661 0x27fe0688afd02b2 0x372a1a3c347103d) (w 0x1b0c07788ab0b1a 0xd2c32d458d8c9a 0xf4c0c9887305e6 0x3774329858d15de))) (q (q (w 0x193c3268a15025e 0x1f2407780810106 0xd1c75487eb0fba 0x207c3f58aed0132) (w 0x20e42318a9a868f 0xd2e0778145062a 0xd2a1e9c1d1014d 0x25843ee80830102)) (q (w 0xd2e1a387eb01de 0x163632686ff17b1 0x207a1a5c34b103d 0xd1e1a3834b0d82) (w 0x2821a5cd77065d 0xc454b86c180e2 0x29465f8de28dff 0x63c0f683309157))))) (q (q (q (q (w 0x2e144554a97827a 0x4f403489ff152e 0x193c03c86ff0012 0x23437f48ab92ce) (w 0x27fe0968a848dff 0x258435780d917e9 0x1f7445589ff0c9a 0x32dc56e883a9157)) (q (w 0x26457683471156 0x285411288c493ff 0x37a46f148c593ea 0x2a1625085b30c8e) (w 0x144044812d118a 0x63a54bc9670282 0x20d44588a9b970a 0x2a5c458c4a11686))) (q (q (w 0x264327812d118a 0x27d4112832e918b 0x32bc0298d60844b 0x1e41988647150a) (w 0x12843ee824f194a 0x22c41124a85844a 0x231404c864f150a 0x26445589ff103e)) (q (w 0x3282112c34715da 0xc407b808d036a 0x22c66bb8a429157 0x56a37fc6ff11f1) (w 0x34c6cc84bf00e2 0x4a409082ef1622 0x22462c03101ee 0x2824ffc33103da)))) (q (q (q (w 0x24542c0690112 0x27fc0c78035152f 0x1bfc5a98967118a 0x28941578a96918b) (w 0x23145a2832f006a 0x50237fc6ff16a6 0x1592462c003000a 0x259c00449ff83de)) (q (w 0x89437f816a952f 0x5ae04c8aed068e 0x5ac37f84a9103d 0xd1c5768099044a) (w 0xcc4107815482d7 0xd1e5588dfc844b 0x50a254c1d10ee5 0x3a2237fc003000a))) (q (q (w 0x2876038845b143a 0xdc467f8de907a9 0xdc06980cd02a2 0x1c450e8129024a) (w 0x307250ec6ff121a 0x49422d84db0942 0x50c34180cd0e36 0x287403c808902ca)) (q (w 0x1bfc486812d00e2 0x50c0448de2943b 0xd409080cd029e 0x193c50e818f170a) (w 0x28520a7c6ff121a 0x18aa486c12d1c4a 0x2cc401b8a1d8c12 0x18c0044add9a56)))))) (q (q (q (q (q (w 0x56c06984bf0792 0x294018820d02aa 0x2bb65b980710142 0x1c457680cd02a9) (w 0x5642478c7895db 0x2dcc6f14aef9bb2 0x2341e984cc95fb 0x2bf403980690012)) (q (w 0x207c758818f006a 0x2bbe0668aee87a7 0x2bbc0c78b8507a5 0x2647588aed0c9e) (w 0x1cc56e43d3903e 0xf4c577c0d102aa 0x243440f80991d62 0x2b7425e864487a7))) (q (q (w 0x30c40a7890d8c0e 0x2840108108829f 0x2bcc59880370252 0x5540ad80cd097a) (w 0x150c0c74b0b80e2 0x18ac3028371168b 0x2dce5988b6b8c5a 0x2dce5b9807315f9)) (q (w 0x2cc4579807302ad 0x63c01a812b092e 0x193c54d8b73019a 0x30c40a78b0b121a) (w 0x53e0b5809907a6 0xd40398b310255 0xd6066818f02ae 0xf4e1ea8c1d19fd)))) (q (q (q (w 0x230a54dc0570ef9 0x34c1b848c3818a 0x2c2e1ef839f02be 0x18ac5858433097d) (w 0x20ca585cb310c5a 0x1ff441d88350db6 0x193c36a8b0b0ace 0x2b0c0af46d58fba)) (q (w 0x34456e877d1c4e 0x2e14050818f006e 0x15c6e986d51bc6 0x50c67f805d00a2) (w 0x26432786ff1186 0x562028c14f02d6 0x2d141b880d30866 0x2b74598862d0c56))) (q (q (w 0x1b560668dd881a7 0x2bf45c28aef031d 0x34c1b780730daa 0x193c0288dd315da) (w 0x4a2028c14f0132 0x39d41d38a4305ca 0x18b4315860506e2 0x12f463740d39662)) (q (w 0x39840698d18874f 0x34e0c68189074e 0x1b565988bd116d5 0x18b449081cd1a31) (w 0x34640d6877c9587 0x1bfc0c78ac3191e 0x50c02b805d19fe 0x34468e48c39186))))) (q (q (q (q (w 0x2bb6561818e95bb 0xbbc15d81cd1b79 0x1b40ab811705d6 0x2bb40c78a250012) (w 0x72c090406d897a 0x334079818f05de 0x12f456e88c300da 0x45e06986d506d6)) (q (w 0x12f4461803500d9 0x34c48686d506d6 0x5ac04c8051022e 0x5ac63a8035829e) (w 0xcec6ae878a80a3 0x1b4353879680db 0x1ff2036c7dd0ffa 0xd4028806d111a))) (q (q (w 0x1aec71f403582d6 0x20c0408221043e 0x258450a86af0d86 0x92412180ef0c9a) (w 0x3bc17d858c80a3 0x20e2036c7e51012 0x1b43f580511576 0x20ea028c81f0fba)) (q (w 0x1c746f7406d9632 0x196c0c385e90e0e 0xc0c38887610c3a 0x34bc441851f0946) (w 0xcf465989871532 0x924231883b106a 0x1b4120824f0486 0x215a036c7fd1072)))) (q (q (q (w 0x105c5bf40998fc6 0xfbc60487150dee 0x397c1e087110dc6 0x118c4fa8d2f0c9a) (w 0x34e31782d30d36 0x1bec0ee83ad0aa9 0x329434888330102 0x39a432383090b06)) (q (w 0xf0419c833706be 0x21cc25086e30e9a 0x18bc4fa864d0f06 0x30dc0a280d3106a) (w 0x12ba069c4630fba 0xb242108c070e06 0x1d841e0861d0c46 0x32cc28f89f51106))) (q (q (w 0x93c74a8835028a 0x1f7431780d30482 0x1b43fe883908c6 0xd4028881f0fba) (w 0x23aa01ac4d502d6 0x34409240518a7e 0x34e298818680db 0x2aea01ac035105d)) (q (w 0x193c5bc4117849e 0xbac0798e2e829f 0x12be6d0862a82d7 0x14121e9c3d302b5) (w 0x3a2c3ea453192e2 0x2cc4035809e8b1b 0x2974717406b8236 0xdc42c48562813f))))))) (q (q (q (q (q (q (w 0x158e03c83de8237 0x18a201ac035101d 0xfec33745898bfe 0x1a6e4c9822a8d23) (w 0x63a22ac45b08a9 0x1b560e886a7841a 0x63a37dc19b1a71 0x2022381cbc504f6)) (q (w 0x1c7640088051b12 0x214a3f1c18d1981 0xa12446c80503ba 0x2012461c18b031a) (w 0x5d44bc48eb98a2 0x388c7128960921b 0x1f741b0827f09aa 0x24341b14993806a))) (q (q (w 0x20bc4c98035106a 0x264e13d897a921b 0x5d41b082410dc1 0xd448687dd06c6) (w 0x1b867518794806b 0x25ea486cd3d0f29 0x9d452ec36302de 0x2bb61e08b3295bb)) (q (w 0x1a0c38d84db07e2 0x388c3cb8a1702ce 0x51441c8b9301c2 0x9040b7890c95df) (w 0x18bc577836106c6 0x135c10d80351a16 0x86c01a8add0f62 0xbaa486c4d509ae)))) (q (q (q (w 0x312c3fe4ad995b2 0x3843d84add8f92 0x2bbe40f8add95ba 0xcbc4928d5f05d5) (w 0xd841b1817f1692 0x86c01a84d715de 0x243626b890d09aa 0xd8c1b0827f02fd)) (q (w 0x2436486880e924b 0x8aa577c4751011 0x1fc3c84afd9d0a 0x1efc23a88649617) (w 0x2bbe57787aa968b 0x2ba25b5c07f02cd 0x13543d8881f1c46 0x135c10d803502de))) (q (q (w 0x249c40f4b7386c6 0xd426a87b11992 0x2dcc44484d70436 0x2dce1db8d9c924f) (w 0x9e44c94b7986d6 0x1194416499386c2 0x9cc0c74b7f8f7e 0x2dae0708b6a9787)) (q (w 0x5944f6807f0f11 0x2fd66f5879497b3 0x1dca604c279160d 0x62c0e481d11642) (w 0x20ac6ad863a983b 0x10d406a4c31905a 0x203a21ac15502b6 0x3852486c90d124e))))) (q (q (q (q (w 0xfbc0408083026a 0x2302493c961142a 0x23063c089610e1e 0x312e0708c378b46) (w 0x1ff462589271069 0xe8c680492781c2 0x126a625cdbd1242 0x36f44908c0b0a86)) (q (w 0x40c05f8acc98a3 0xac46ca82eb18eb 0x27d4493883a98f3 0x249e2328355121a) (w 0xf0443e842115fd 0x1e04290889907de 0x6343054aff93ea 0x167c2c181f88c17))) (q (q (w 0xd544868c3683f3 0x110261bc0e108ca 0x1c3c1e083ef1666 0x27d43c08835028a) (w 0x249c3178c3715ba 0x249e07084650216 0x230466485a314b9 0xd5448684d713ea)) (q (w 0x2a72460c0e108ca 0x2976158832f025a 0x2efc1b1814d1249 0x35dc197818f12c6) (w 0x34ca492c2750c16 0xcbc3238d770b2a 0x27d409684a10662 0x29744928a27142a)))) (q (q (q (w 0x135c10d89271182 0x11940858355121a 0x5fa460c99301c2 0x24961b1836104f2) (w 0x18ac31484850a8d 0x264e1398360924f 0x1a0c38d8a1b1071 0x249250dc4d71992)) (q (w 0x59a492c279160e 0x264c4bd4a5d9c46 0x2ab452182a9031e 0xd54486821b13c6) (w 0x2bbc50589bc9327 0x26f66648a1b13ea 0x2ab250dcbbd08ad 0x26f254ec355121a))) (q (q (w 0x278a4dec10b09ae 0x25ec56ec355121a 0x42c4c98925160f 0x7241b0499389ae) (w 0x13da5dfc2ef1667 0xa141b045118a22 0xed444d4c37831a 0x86c54e8a42991f)) (q (w 0x5bc53a8c369943 0x20b43fd80410f8e 0x29d44934ca58436 0xd544868ca514a6) (w 0x1f1c0b786e0994b 0x32de41687fb0082 0x249c13f85bf1289 0x32dc07f844d188a)))))) (q (q (q (q (q (w 0x18ac3148ca509f6 0xaec167836106c6 0x328414680c105ca 0x23041aa890d0436) (w 0x289a4a2c0d91326 0x26f2652c355121a 0xd8c56e8c3702de 0x251465080c10576)) (q (w 0x25164c9821b01b2 0x283a4decd530ee5 0xac1b0827f0b7e 0xd54486821b16ea) (w 0x396c28686508b7f 0xbac17789bd0b7e 0x1f52286c355121a 0x10640488650082))) (q (q (w 0x294a2dfc94505dd 0x22624dec355121a 0x342c41388231ab6 0x27cc42d4a0f9056) (w 0x2ee422b4ca190be 0x140158a0f13aa 0x86c2df89bd0372 0x14341aa890d09ae)) (q (w 0x42c4608993128a 0xe1450d45bf95ba 0xd5448685ad137b 0x2b742df881f09f6) (w 0x23044c989450a1a 0xbbc61b8d3e93ab 0x2b744c9894505d6 0x1f32507c9d50436)))) (q (q (q (w 0x21623e9c7d31102 0x12ac50dc80b03ba 0x316443e888d0fa6 0x222402084db0f02) (w 0xd8c1b0816f0482 0x6e4015845708b6 0xbac177828d0322 0x283c10d8355121a)) (q (w 0x2b742df881f13aa 0x264c46089450a1a 0x2ef41c0889c8957 0x7346594381870a) (w 0x9ec4c9818b1a32 0x24944bd450d8956 0x12ac286810b09ae 0x143652884528957))) (q (q (w 0x258a2dfcc5f1161 0x2d241b04889854a 0x2274491818e913b 0x2496650885c9163) (w 0x2c740f789ab0011 0xdb41d18b3883df 0x290c15287730a8e 0x1e7c65d8880928b)) (q (w 0x290a447c7a3111e 0xc340c34963913a 0x32846f781ff060a 0x222442f885d031e) (w 0x258c44783f307e2 0x25144fa88830ec2 0x86c1aa890d144e 0x12ac4c98add153a))))) (q (q (q (q (w 0x26ae0c58be092c7 0xd824eacc1d06c1 0x1fc4478a0f84f2 0x220c3b080d912c2) (w 0x2b7454e89d5177e 0x258e4c984ab12c6 0x2ce66228c8f09f5 0x31525dec38508ad)) (q (w 0x154c111850707d2 0x16725dfc4ef0ade 0x215c2d481ef03ee 0x25840048083177e) (w 0x217406c80ff01fa 0x1e04396877f0e76 0x215c2d481ee8b3b 0xa346bb85d709de))) (q (q (w 0xfe4528838705d6 0x26442ce845308ae 0x342c43788610efe 0x2a7427c8945168a) (w 0x243426b821b15ba 0x12ac4c9810b06aa 0x11d4239846d08b6 0x25d20f7c8c112c6)) (q (w 0x28e40f749758b46 0x3fc59c8c38977f 0x29546d882e91a16 0x62422d84d7035a) (w 0x215c2d48a12835b 0xe1c0c88009112a 0x115c1778a5106e6 0x21bc430859d08a6)))) (q (q (q (w 0x13e44ea8b451a16 0x11d40f78bbf035a 0x258c22d846d08e6 0x243426b89930956) (w 0x6b6460810b06aa 0x33020f7c14d1189 0x2ad42ef44ab97ba 0x127a2cec5fb1242)) (q (w 0x127e2298459073a 0x290a4b1cb330371 0x192a4eac2e91666 0x103c0c68599084e) (w 0x32468682bb18c6 0x2ce616782ba9427 0x6e452180050575 0x18ac3038d19039a))) (q (q (w 0x181c15d4bbf8c5a 0x3462493ca43124e 0x3f4493818b1666 0x34344f28962924f) (w 0x249c17582ef19b2 0x1f0a493c21b103e 0x10843788bfd1b1a 0x20d441883ef1132)) (q (w 0x25845c980831072 0x27d41e0870d142a 0xdbc0c486bc9667 0x116424f81b906f6) (w 0xbbc50989e508a6 0x128459980d905d6 0x135c513881f13ea 0x249c10d8355121a)))))))))) (q (q (q (q (q (q (w 0x20c5fe46bd8216 0x114c06c8a1512c2 0x1bc43ad82c507f2 0x33ec2ab83bf0dde) (w 0x1dfc277873b1322 0x21bc430809910ae 0x2efc5138d0b15de 0x116c236847308ea)) (q (w 0xd5448684d70d7a 0x2a7410d862f0216 0x2b740d688c11326 0xd940f78008858b) (w 0x53432341ef8c8e 0x83410a833106cb 0x35da35ecd7702fe 0xd8417582ef0392))) (q (q (w 0xa3413c8a4290c3 0x26441f985d30f2a 0x209c412877f09de 0x1af2493c8291046) (w 0xd8c1b08a431162 0xf2c3ba83de8d7b 0x113457986470b32 0x7440bf862d090a)) (q (w 0x36435e818904f2 0x289c4448aad09ae 0x2bd235ec36106c6 0x2d2410a817f1792) (w 0x249c35e82eb10c2 0xd841b184ab0bce 0x369c5138aad09ae 0xd544868a271112)))) (q (q (q (w 0x42c56e89930436 0x6b60d682c51182 0x7ba162c9ab0b7d 0xcbc1068211018e) (w 0xac46f288b513de 0x1fc12889a283df 0x1dd610a82848d7b 0xd82153c0f3054d)) (q (w 0x32462348b19186 0x115c22982ef0056 0x6e2460c0fb1ad6 0xfbc1b449278056) (w 0x17c42f9830f0d92 0xfa43b08881112e 0x3462187c8830a42 0x26ca1b4ca431a7e))) (q (q (w 0x6b41aa890d13c6 0x168c2e241ad9726 0x264e2b78cb88d93 0x213442485e918ed) (w 0x6b24d1c84b10a2 0x282c3e441ad9402 0x3644e383269357 0x37044d581dd02c2)) (q (w 0x22e433588330ffa 0x32940d6864d0cda 0xc9e2b78a22835b 0x13da09cc3ff0271) (w 0x35a40a049b3944e 0xcbc44481f714a6 0x9e45a4818f065a 0xd845838b9304e6))))) (q (q (q (q (w 0x6b41aa890d0436 0x18b408c8860835b 0x1194413490d86c6 0x11943fd49c78f72) (w 0x11943e34a138f56 0x17a444c4a9d8f4e 0xb1655382c495bb 0x3582583c3c91a69)) (q (w 0xb4405c4217842e 0xd626480348173 0x2f0a3c6c21b0f19 0x134c4f84b3384f2) (w 0x22862d488a093e3 0x3a825dfc5a91c4d 0x168c5c24bdd8b62 0x2f863278dac970b))) (q (q (w 0x359a5fec2750c15 0x16b41d040c18182 0x30762d78e588743 0x191261bc64f19a9) (w 0x5a460d4c478962 0x133e26789089837 0x26f2189c4cb0625 0x13541c044cb89aa)) (q (w 0x24263008c468703 0x2cb24dec18b1585 0x4640354ac384ee 0x223e1f9888e80d7) (w 0x2cb62dd856f0f39 0x223a623c36f1555 0x35ec332488f90fa 0x19963dc885d104e)))) (q (q (q (w 0x63a62acce31069 0x8340fd4c638422 0x323e2b7883e98ef 0x1e643ef807f15f9) (w 0x32860ba8afd8436 0x20c04083ff15d5 0x14ac0b384410886 0x1ecc44c861d01c2)) (q (w 0x220c3b088451a12 0x1e04387864d0d1a 0x1934480868d1942 0x6b442285e90f06) (w 0x1ae46ee816695d7 0xafc175829f01b2 0x2d2c2e983ff051a 0x1d54326868d05a6))) (q (q (w 0x2a9c41e4ca18f02 0x208418a8ca109de 0x2a52652c1ad1086 0x15d42bb83fb0526) (w 0x13bc67d8b4b0ba6 0x1d543c1874d0bd2 0x90462c4cb78f02 0x168428b81910b8e)) (q (w 0x1ffc0ee8cb7107a 0x1d8430e851f194a 0x20fc27d8883110e 0x211c42185e91042) (w 0x2b62652ca75035a 0x25843aa80d9087a 0x5d43cc807f0f02 0x21142f48ca51a16)))))) (q (q (q (w 0x211c4218aeb1082 0x1f2a56cc1ad1042 0x38409987b311ca 0xd461a8829e91cb) (w 0x17a403f8ae90f7d 0x2dac3cf4aeb9976 0x51c57c4b6b8f72 0x1f4c42489a317b2)) (q (w 0x2ba20a3cb6b1a8e 0x1e2c3d389a380fe 0x1e744d187b695d3 0x22645688146994b) (w 0x1a34575861d16d6 0x220c32687610ee2 0x1e6c4d187b4828f 0x2dac44c8a53196f))) (q (w 0x51c3268aeb0d1a 0x1e844d187ba828f 0x26a0a3c1471973 0x36c182830d00ca) (w 0x27cc33a810d01ba 0x1fc12888830dc2 0x1f1c4148795104e 0x51e0a387af105a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(18,130856783528071),(26,123160269013145),(30,7342524800849396482188),(32,76171477058537498595827762),(40,1121528812796190873),(50,15717511525130361974661126),(51,13651113095330943262770),(53,616559730283776518244101374091),(54,7969808679346547925142),(69,8781442908838773792903),(76,9150639005139001606187),(79,1094498968627798194),(85,71939609680768612852687014),(92,134700644655253),(93,134702188167317),(96,12550594707),(105,8195004712551940384014168370872360),(118,12282150951),(124,8191322754810400415879),(130,117659959230615),(131,1094493471136882835),(139,4464621024277013389359),(141,9335124487216131899592),(156,284752506234634821820496297990),(159,102265051635847),(163,188591443229077924597034496290299679148679282702352431),(164,1013430876128936089),(165,1049465169229701263),(167,1085496717779247249),(168,121508115734677),(181,8966135550998654369945),(195,222104838832168),(211,8781442908838773768327),(214,869295339906777135),(240,18438258805648117498970122),(247,76473524226164749350920365),(252,76473450479738993033724076),(267,130302598029450),(274,6899861494274374975636),(302,33851841631294956146851856),(314,139104932995265),(320,1826902),(323,1080969475564880016),(324,31435871654541756417302542),(336,34456378341592113233592338),(337,34456525915544701768908806),(339,100617461899411),(354,5111783787408689483445432860729518),(391,170161290326072808764916029932909548077080),(392,423374102859210769),(393,106394622792065170369339409),(403,4612208498113751269468),(416,37782400116585637045723178),(419,37782510950181813489213480),(421,842273747176325274),(424,757657085225279700861163118610),(425,37478951172067865624117276),(434,1139540458902626459),(436,73148498426729119549341864),(446,1071983719471456422),(448,74962330121233452211388631),(453,8523395679932774801543),(464,136905372786864),(467,139101979648157),(478,1630361895557636173),(482,139103321694361),(489,71334740847995742441414796),(495,13557612686),(496,8781686118064139124870),(513,846853145309238579751365017670),(515,968389932053233811),(529,921139219441970303187357696050),(530,118211795402887),(538,54407565547911714012545164),(547,1071976022755926158),(554,968382781602865235),(573,136903762043084),(579,119311441690777),(591,614085967522769794793001386134),(594,1053945129088696492),(596,9298280542509817274537),(597,1139544862251368625),(599,76171514087164425658622131),(601,123709890822301),(609,9187577550176570228888),(610,133605831188693),(613,74962256325246109492109462),(614,136904768585881),(615,396364600662482970),(625,1013431976714305625),(629,1013430876934185105),(639,2535581007247903268644817652129818),(646,8191327264456335081619),(647,1116971880478531599),(648,131407344853159),(649,1040456322049695886),(651,1085495069049110694),(662,62476251402708055010567876863376916520),(664,108207753258106314390290470),(672,1085495617529675945),(676,41875712501565594377366083961204605096),(679,2454451368833296568934630137470998),(689,13557612559),(691,8781708637711677890730),(692,1090000867967975594),(702,33853944816841031007174696),(708,136905507012789),(709,9335124487216131694765),(710,9150404801458388541468),(717,9187577558970112794774),(718,1139547611231699095),(732,4464621024278556975160),(735,72846267003352858871840936),(763,931043344219167655751412285492),(764,1121528812057993369),(772,1121531011081502901),(773,1139547061408899245),(776,9298276039463032750258),(806,3539038),(809,213856219643910),(810,12953428139),(811,216055242899462),(812,218254266155014),(813,213308745809960),(814,34456525915544702910005266),(815,222652312666118),(816,224851335921670),(817,224853617901608),(818,7626810007715158032282968411471928),(819,132506252296390),(820,1914056233065988110),(821,3514655),(822,3547451),(823,3099395317538511470598),(825,1697181528371671154694),(827,3514641),(829,3449113),(830,8781438404139701903502),(831,9150404794861318774800),(832,139104933011676),(833,3383583),(837,1121529912374952103),(838,3547423),(839,216057524879400),(840,284752506234715910802440798214),(841,220455571390504),(842,216059672625224),(843,3187043),(844,1004405532986228875),(845,91282791783534487534878734),(848,3186987),(851,98967926169768),(852,8634112159971199967296),(853,16040878255),(854,3468204084480583057422),(855,3547439),(857,130856380981383),(858,3186995),(861,17833685210871661313736710),(862,34156102277593464419074065),(863,1076484019624083594),(864,6383294111765278867592),(865,3547447),(866,702640709861343247),(867,36269877760486248263516184),(868,16175169712),(869,123709823844447),(870,3023159),(871,136903694131305),(872,1121528814339956912),(873,4612231017210527318076),(874,128105185681579),(875,132506252296327),(877,37783101309056310873382959),(879,36574175493948579860906031),(880,7895855033576847695894),(881,3547457),(882,423369154989801494),(883,8966176068551893532811),(884,3187015),(885,218258695880776),(886,3252597),(887,222656742391880),(888,224306009833544),(889,3285329),(892,842259452384067718),(893,108203104088588605979025455),(895,12483518599),(896,432391748816797712),(897,626472622208496606210969444524),(899,3187027),(901,3383639),(902,79171145818134),(903,3449175),(904,3514711),(906,4575211411229903487004),(907,157236001693722),(908,8191318249010743337099),(910,931005871798895159290219675704),(911,1013428127752880278),(913,48384350666807),(914,4206317070396749398031),(916,3383655),(918,3449191),(919,1139543212648243404),(924,3383659),(925,3416427),(926,16624574910307145563291670),(930,1824024375511933004),(932,3088753),(933,9335043359741817061432),(934,3481963),(935,102816619577490),(936,3383667),(937,35063091988392191936053318),(938,3449203),(939,1013431976446238923),(943,74962293218733705410248872),(946,16711876713),(947,623996742093050394455605600456),(950,623996742093050394455605608648),(951,1099011915446534354),(953,1135044011537268916),(954,8855504605810728960144),(957,8781492448434943303822),(958,8486506687687394705542),(959,3407966),(960,3440734),(961,3473502),(962,7627097171416228316220263823319101),(963,309521584107542002496432750657),(966,1080969473349263407),(980,1116992773347090489),(1001,7626810005901326202649757012918300),(1005,1360113478899417105),(1007,8264925050529462878257),(1009,1139544862251368629),(1012,117659959230487),(1072,869297544702034070),(1075,2629919),(1076,29319919527920163474604080),(1077,129207784685707),(1078,9150621011627119288416),(1079,9150621011629736509529),(1080,69518842983037269615321177),(1081,51681409073200),(1082,9150666047626010296409),(1083,783720353071489158),(1084,3468280650622721769486),(1085,12550815771),(1086,3449209),(1087,3088705),(1088,13872496542763753201752),(1089,3383390),(1090,4464580488031405129753),(1091,544999332895195192),(1092,1053945129424298158),(1093,36574286196931022469922886),(1094,8855491099955487432747),(1095,69955735059492726385618045136913834072),(1096,3099395317540793450536),(1097,3481959),(1098,4243233078744483151910),(1099,544992735825428536),(1100,4464634545523806421080),(1101,15503909066),(1102,869297544702091409),(1103,130856783143051),(1104,129207516110990),(1105,130856313299079),(1106,37480722275684918531293224),(1107,1058448728514674830),(1108,11142297321521979711530),(1109,1040432129505370247),(1110,133603213631638),(1111,100617059246215),(1112,1080970025589129360),(1113,1071978770393784455),(1114,133603213631658),(1115,1441214007528063023),(1116,3506270),(1117,1121528814339891369),(1118,1292559484488859662),(1119,8855139778499468304443),(1120,4908912643605128467949636879237273),(1121,1080963428250927248),(1122,10470252679),(1123,100617260548135),(1124,864770300876431424),(1125,72544256904870637167829131),(1126,1835103),(1127,11142315338119512449038),(1128,1094477525801844870),(1129,13355499606),(1130,11437526296992653131814),(1131,13577348635934796931113),(1132,36574175493949131160223792),(1133,309521583996834513706558095408),(1134,1288082823433101326),(1135,139104596893867),(1136,4611978784841981575194),(1137,2398346977998832795674),(1138,554645800406256562487236452375),(1139,139104396075240),(1140,123709622419609),(1141,8855274904080005603375),(1142,1139547611231568050),(1143,1121515067021893786),(1144,2892097),(1145,3449143),(1146,3416379),(1147,2580767),(1148,102814874558598),(1149,86322065752122),(1150,4612194976866689835055),(1151,139103322218696),(1152,3481903),(1153,3383607),(1154,2398324453952576495638),(1155,2810143),(1156,139104530211029),(1157,3468240117676453838862),(1158,75264192429558412059443353),(1159,2482270),(1160,3800452647788931833870),(1161,1040432131183337622),(1162,9150593984536427307062),(1163,3416445),(1164,9150593972441799458873),(1165,8301854576272678551606),(1166,106114953126063),(1167,213310893555784),(1168,139104933011672),(1169,106115422896301),(1170,623996742129952822722942402616),(1171,1035937327380496551),(1172,842269349062525062),(1173,1818799),(1174,16174817455),(1175,1139547611231699122),(1176,1094504467595583658),(1177,1949921),(1178,1139534415682797768),(1179,15503909006),(1180,1071978771534913678),(1181,1139547611231748312),(1182,1139543212849471664),(1183,1085494517078286505),(1184,819734300642893839),(1185,15101075609),(1186,5111783787408652625982783657197736),(1187,1071980420131242144),(1188,396364600662237198),(1189,1753183),(1190,1040432130981970062),(1191,824256598411174023),(1192,1134992872366907451),(1193,563001634830286877),(1194,8486340029205837258813),(1195,132502896615590),(1196,13208413754460270542886),(1197,8634085096041432768608),(1198,1080959577744744497),(1199,136903694819497),(1200,6308413454),(1201,1035934028845604998),(1202,102816619348115),(1203,102816619372691),(1204,1085498366644265136),(1205,3481969),(1206,309521584070648513799190675530),(1207,127008492339335),(1208,132507124498537),(1209,1116998270905163831),(1210,16174678125),(1211,130856313274503),(1212,9664602209),(1213,16107307105),(1214,126456051392551),(1215,12549775403),(1216,4464621029226762141752),(1217,1071978767239463047),(1218,37783396497499936804012088),(1219,37783396411923846497050684),(1220,819750799357165583),(1221,8154384215269987958920),(1222,1918659564040838266886),(1223,32340684347767820887670790),(1224,3416435),(1225,73148645725928042867335277),(1226,11142315338119445266446),(1227,54407565543407564495143048),(1228,977373487780929670),(1229,9150639008432972570679),(1230,100616455241779),(1231,1711502556964683836),(1232,71939720181062681064751242),(1233,423386196882956305),(1234,1085496717980688557),(1235,85770296074299),(1236,13208332681418425950255),(1237,1288115261643644950),(1238,1441218405574565936),(1239,13872496541113814548536),(1240,1139543212648317098),(1241,15436898526),(1242,1117027414004408500),(1243,96218677321867),(1244,3948026603128125538351),(1245,132507124957233),(1246,9335174016363987919017),(1247,139104932823253),(1248,136904298954967),(1249,1080943079768596527),(1250,14020088508102268911676),(1251,8855401009271242760281),(1252,8781474434036165386382),(1253,1013431975707672733),(1254,999917878962102422),(1255,123709488177302),(1256,127008023068814),(1257,7084252354570109820987),(1258,1035934029449674926),(1259,8191349782456284315798),(1260,122059348041863),(1261,8855301946026721869968),(1262,9150670558927857172680),(1263,134704738697353),(1264,123709622509772),(1265,1974494),(1266,118211594076295),(1267,136904298930380),(1268,7084387452663326171179),(1269,121510196502728),(1270,157236001456153),(1271,1094498968359362743),(1272,123709823656081),(1273,4612231017210527285304),(1274,53332622934104),(1275,9187491980683735875734),(1276,842272098110210202),(1277,1135037413930541228),(1278,13356005721448725102666),(1279,8781713157805590405293),(1280,12953297049),(1281,132507123916849),(1282,931027632500577703823795560473),(1283,9298244511517399384285),(1284,134702725243050),(1285,1288081174434127894),(1286,127008023134358),(1287,12953395345),(1288,1139541563380875469),(1289,7896044216647773003834),(1290,6308446230),(1291,544983389170769934),(1292,136905574064343),(1293,9298212957725321977899),(1294,1121515068162900149),(1295,1035925232752582790),(1296,563003286044213277),(1297,563013732344250460),(1298,100616656593031),(1299,1925342),(1300,139103321989273),(1301,1013431976445812881),(1302,423371354281492506),(1303,423370803921633306),(1304,4464535452035131523097),(1305,999917878962176135),(1306,129207516086407),(1307,123709958094937),(1308,16174817449),(1309,999917328870719577),(1310,8781686129060195418312),(1311,1441187618846343197),(1312,623996742240588306150480822446),(1313,1035928531555958952),(1314,1925345),(1315,1099011914909532372),(1316,1925335),(1317,16711876725),(1318,13208413754460270772294),(1319,136905573966035),(1320,14161469587),(1321,15772475614),(1322,136904701575337),(1323,1121529913046130869),(1324,1396163716999209010),(1325,1071983720075149447),(1326,1288108664573779990),(1327,1121530463808970968),(1328,1139547611231781084),(1329,972895731106103367),(1330,1058472371169181901),(1331,8671005666267205632200),(1332,1080992019110232231),(1333,100617260572807),(1334,86747326887357031236419598),(1335,1121529911972389045),(1336,139104933011692),(1337,9298276039463033012434),(1338,16175161566),(1339,16712106073),(1340,136905573965977),(1341,136343804387383),(1342,139104932831445),(1343,1139544312227045589),(1344,123709958037664),(1345,15101296856),(1346,720662261773983880),(1347,127008090284242),(1348,136905372827879),(1349,11806425149669825175577),(1350,12282380423),(1351,15101264032),(1352,63145794036037720617211347521329856569),(1353,9335169526511208865992),(1354,36573880323514957748928556),(1355,842273745901011078),(1356,53330676514872),(1357,69521462785535138300256390),(1358,7895909108658951888924),(1359,1414163272303001629),(1360,1414166021082071069),(1361,76473708761184222754480328),(1362,133605831123122),(1363,16175128798),(1364,128658364358860),(1365,1071985369074467014),(1366,1892574),(1367,9298244509317570568334),(1368,1842040971433844776),(1369,109416568325161524142620687),(1370,14564352151),(1371,1013431976714281105),(1372,1013431975707648145),(1373,544987236320862256),(1374,36574175471422335386845231),(1375,72846562344876531941646392),(1376,2454453832017956928785391987032082),(1377,9187564047073665196177),(1378,139102986543307),(1379,139104395952333),(1380,118209782145162),(1381,100617260769449),(1382,133603213631642),(1383,8523395679382683443335),(1384,1892577),(1385,1974367),(1386,12953321521),(1387,589330189346790657343809478856),(1388,343045836833073091887724779639291752726575),(1389,1581105),(1390,37783396492999085888618584),(1391,3948026602577765720090),(1392,123709823844567),(1393,111610229284998),(1394,37783101318056363772248104),(1395,139104932790485),(1396,47153715423738974743945244),(1397,41875590586726231437613298075606638639),(1398,558497486655258652),(1399,9150422813660022513722),(1400,1080943082922696719),(1401,139103053611165),(1402,139104060244125),(1403,37480832969660159670714408),(1404,114852565094406983399596124),(1405,8929224049554385174726),(1406,6125995869711873760879998858412079),(1407,307045703955184262902547464280),(1408,1139544311555875029),(1409,8191327264457341984921),(1410,1139544311555612853),(1411,128657693171867),(1412,7564079388915934544008),(1413,837748699420811279),(1414,12987070831177568550941),(1415,968390481809039495),(1416,1117015867454570701),(1417,102815746990219),(1418,226503757856816),(1419,1013431976714576029),(1420,563001634830377008),(1421,6493961063209630810248),(1422,129205167038618),(1423,1666447872617250931),(1424,133603213631654),(1425,32038452888361113923944458),(1426,71939646596776408078729384),(1427,132506923630797),(1428,1540294300318351379),(1429,132506923581645),(1430,911194596387712643443634602000),(1431,136904701657289),(1432,136903761952921),(1433,106114953126033),(1434,136904768397491),(1435,136905372664009),(1436,1103514962096447634),(1437,1441220604597854264),(1438,1441220604597854256),(1439,9335174029561080225960),(1440,139103993299117),(1441,139104932823221),(1442,9298275989428407902297),(1443,1089973926376145066),(1444,7121285486199533084817),(1445,522480785271013458),(1446,4280162597888548651090),(1447,1612416766616059942),(1448,108208048433055081739894822),(1449,102816619602074),(1450,10402643990),(1451,136905372663977),(1452,7969754636150751019153),(1453,1121520016703463627),(1454,623997044361407791259610415304),(1455,8929237560353267286214),(1456,136905506881717),(1457,16980541533),(1458,1288081174165667865),(1459,1121529911972421813),(1460,1441220608355999797),(1461,708174243628873173325786570799),(1462,8966153550553756868782),(1463,129207516111046),(1464,9335174031211019157681),(1465,8633995071330502918279),(1466,9187564044322335940742),(1467,1139547609419579592),(1468,1053952823253876871),(1469,1139547609688015048),(1470,127008492945623),(1471,9298122867041077305433),(1472,1139539913442230472),(1473,133055404237001),(1474,136905372278929),(1475,1008927826257715356),(1476,1842034374364004401),(1477,13208413748962376736809),(1478,157236001693710),(1479,6368958884011645846577117779017768),(1480,1612398074985767010),(1481,12953297041),(1482,7707625170669437038695704552898632),(1483,130856783495183),(1484,121510599155912),(1485,9298239962829606625341),(1486,129207515594891),(1487,8966117537701804040339),(1488,1121529913046376658),(1489,1121529913046393045),(1490,9298244511517399384267),(1491,1121528813870309581),(1492,136905372786904),(1493,8781704143458772025545),(1494,130857588941001),(1495,1094477525197996179),(1496,14757656497436332810258),(1497,133603213394067),(1498,85772310036623),(1499,1071984270166646919),(1500,133055471313042),(1501,127008090284179),(1502,1040453574210543766),(1503,132506923409578),(1504,100067437764751),(1505,869293696008650897),(1506,76473708765688922161709228),(1507,1071978770594906247),(1508,136905439764681),(1509,1094477524124123270),(1510,139104597319880),(1511,130872971751863002314694698),(1512,139104932790453),(1513,3468240117676453863438),(1514,139104530170037),(1515,423371354281426970),(1516,86443804561214422921895962),(1517,8892402627797499674824),(1518,96218677297287),(1519,1135041812513890484),(1520,1004403334030155911),(1521,111611974123661),(1522,34155733450805529318686769),(1523,999917878961684615),(1524,1080987068085485585),(1525,32038674276311596202786826),(1526,58337386208482036852465718),(1527,1013428126947156118),(1528,15975704609030874193934),(1529,37782510954694209209499677),(1530,86446091957479562839187482),(1531,1058448728716075162),(1532,1071953480081825807),(1533,1080963975791517750),(1534,1139543762806513837),(1535,14020966716625669070901),(1536,1747432393037717551),(1537,1013431976446197917),(1538,1441187618846318617),(1539,1819489987075645487),(1540,106114214764689),(1541,133605831155925),(1542,129205167055002),(1543,8781650089266986213515),(1544,119311374639250),(1545,8486322025257252274310),(1546,1949911),(1547,8781695141208057569449),(1548,133603213615274),(1549,1013431972486389905),(1550,127005875372207),(1551,139102986313901),(1552,1049465169229701254),(1553,1121529913046163637),(1554,1040428282691272873),(1555,12550750355),(1556,122059079671950),(1557,118211057164423),(1558,1949791),(1559,132503232192657),(1560,940910601334199779885021052988),(1561,1085498367919120557),(1562,1052283189531956009201350492207),(1563,1004403334030155942),(1564,98416425255046),(1565,14020088509751536091181),(1566,18438037404183536125165574),(1567,127005875363990),(1568,118209715232907),(1569,1441187618644893713),(1570,127008761372838),(1571,1071985369074540742),(1572,31131758528153741401669642),(1573,1139547611231805608),(1574,1139544861177446556),(1575,13651113095330943262802),(1576,626472924476808986263375126680),(1577,164380478373928),(1578,13577884568688500990000),(1579,1878064824006098994),(1580,423364756406353958),(1581,11437499272096421175334),(1582,423374103060545565),(1583,16174817453),(1584,13872514559911175979064),(1585,130304208887976),(1586,9335151511563211997377),(1587,8486511180284925698087),(1588,1085489569477017735),(1589,9187564047074940698790),(1590,136904768692437),(1591,139102986543277),(1592,100615380688935),(1593,128650578813027),(1594,73450139590326015885500550),(1595,1053939631262097546),(1596,1094492369746059416),(1597,1035947225669755014),(1598,136905372827849),(1599,1139547611231772903),(1600,1071985919098724522),(1601,1121530463943221474),(1602,423364206314962958),(1603,1540279456911474743),(1604,8264843975289668640829),(1605,1925215),(1606,1080966175620202523),(1607,8634085101539662078048),(1608,91276150149420264703877134),(1609,4612109392530448465962),(1610,55012618834602977764950150),(1611,1071959527463968938),(1612,1071959527463968941),(1613,1139547061408858292),(1614,132506990272685),(1615,1085464278964977830),(1616,3711968194317603194951357048496175),(1617,8966189605742276296870),(1618,70727768906230841190572079),(1619,121510397894802),(1620,71937949244090909535092874),(1621,139104395583661),(1622,1139539913509036205),(1623,130304678666394),(1624,136349643186265),(1625,16175136944),(1626,1089998668676251814),(1627,69518843086614012992610351),(1628,73145620545464497586495535),(1630,8486321992267675230262),(1631,102816216883354),(1632,1139544862251368620),(1633,76473561182699992212930731),(1634,8781708649256550097071),(1635,138553297805468),(1636,138553498763357),(1637,134156727574675),(1638,67103352950441142543122578),(1639,1071983716719779975),(1640,1071953480082710663),(1641,1004399485672153223),(1643,1085496717980590253),(1644,1121530463741853863),(1645,76171514204273412018700455),(1646,1103484724587069579),(1647,1067475718978773158),(1648,589330187723269991831885406374),(1649,13577348635934797389872),(1650,111225640025577860217970735),(1651,134705611301043),(1652,1121528814205739184),(1653,3099395317539249807366),(1654,6510313560),(1655,1121528814339752105),(1656,1085498367650685097),(1657,139104597450987),(1658,1974497),(1659,1099011912291991708),(1661,13355929156955920621615),(1662,9187573052624927580329),(1664,131407277523112),(1665,423374102792110105),(1666,9150422813659485626426),(1667,9150404799260976144438),(1669,1117015867252736089),(1670,134704335896755),(1671,134702456807590),(1672,75263823598275122662138006),(1673,1094503367748239538),(1674,12953444525),(1675,1071953480082833547),(1676,1089973376687440038),(1677,15772401839),(1679,8302034753793348051097),(1680,1071984816164249742),(1681,8781704143458033320074),(1682,1044958273214808153),(1683,132504104632497),(1684,918845935957803149),(1686,778327),(1687,3506273),(1688,16175055023),(1689,1080994218401956011),(1691,32946327979816186408239144),(1692,13208386729564038815782),(1693,130305752514731),(1694,824210412076916753),(1696,132506990280879),(1697,12282093703),(1698,8302034751597210828960),(1699,9298276032309361516649),(1700,1099011914909589718),(1701,1843375),(1702,1761455),(1703,14462490573459618586630),(1704,122057535971463),(1705,1121523862846480534),(1706,133602945179814),(1707,9150675058121249792105),(1708,9150639029324163661929),(1709,9298249001915302977622),(1713,102815746875531),(1714,132502896615595),(1715,102816283811987),(1717,118209782366361),(1718,132506990764208),(1719,1013431426757615773),(1720,15101075601),(1721,15101296800),(1722,129758144512170),(1723,842273747646120104),(1724,1135041812513841332),(1725,9298249016208954138736),(1726,9150404784419448447030),(1727,12953444521),(1728,111612980969628),(1729,9150548930945954291766),(1730,5111783788315420822729688700616904),(1731,41875732793879927379801612034477056200),(1732,13872496542763753201720),(1733,1094498966211616915),(1734,224852074258438),(1735,12953264273),(1736,842270998262898835),(1737,109413689245831),(1738,133603213631623),(1739,842273747176325270),(1740,842273747176317063),(1741,34155253799430815851380785),(1742,111064164450439),(1743,9187491977930661314694),(1744,9298262511619103187123),(1745,8781474434036232470663),(1746,1058470170803429546),(1747,76473708765688922161815732),(1748,76171182144862937689759914),(1749,16322417233370934451429382),(1751,127005875388591),(1753,118209782268039),(1755,11437499272096421175318),(1756,100617059377302),(1757,102816082665619),(1758,139104933011688),(1759,10469466139),(1760,1288115261643644942),(1761,8633724777281158995983),(1762,8633913996085943459883),(1763,963872585039691799),(1764,9150620988537844391975),(1765,1396163716999208998),(1766,6125438744705404038538038238920710),(1767,1139544311555645621),(1768,1441214007528095791),(1770,11437247068317056942099),(1771,1819518574713471015),(1773,79169199677487),(1774,222654258888719),(1775,747786514375139103323181146126),(1776,109412398870107956040917039),(1779,8191327264458147258515),(1782,1071985916481241263),(1783,1824026575072108616),(1784,1441218405574606873),(1786,297140974715081595626671513649),(1787,747805852612901954708832616486),(1788,14020088509751938744369),(1789,98967926202513),(1790,1837537373954220104),(1791,100616455266439),(1792,127005875183751),(1793,837770148085809267),(1794,36271648864101102483046444),(1795,2535600816102142037683230346780724),(1796,102816485163155),(1797,7708226811039945284971416212938800),(1798,6125540256393235927987932551790632),(1799,127008492363911),(1800,1914089222441812010),(1801,1071953480082866315),(1803,71939720181062681064718471),(1804,1071957328440713351),(1805,213858971246598),(1806,136905574195431),(1807,136905574064281),(1808,132503232192687),(1809,9664061455),(1810,14362787863),(1812,1085498367852011693),(1813,136904298406033),(1814,15101263965),(1815,1094498968627724434),(1816,1071953480082833423),(1817,213858702778378),(1818,891425031574052344718489354278),(1819,136904701575369),(1820,1085498366912831664),(1821,132506721984657),(1822,2029376059480614297610),(1823,767614100285683728870908674075),(1824,2176950012070290743302),(1825,1121520017172856989),(1826,139104396075184),(1827,61479310120983581885907971940762877992),(1828,14351990260149952790534),(1829,11142702671877191884842),(1830,136905574113449),(1831,950361788171845811),(1832,139104530170069),(1833,1918673077040220094479),(1834,1121528814004240556),(1835,1071985917487882413),(1837,76171514204273412018692263),(1838,824242854582894726),(1840,139104933011613),(1841,1139547611030438069),(1842,1139543212647915689),(1843,1612380482799722566),(1845,8117274542246364061836),(1846,508958439301939247),(1847,13288718411),(1848,139104396075057),(1849,492749472607348385689250130003689879191592),(1850,136904701452441),(1851,1010267275345448851108805279782),(1852,7261399777570449922909246547361830),(1853,16175128671),(1854,1121520017172832401),(1855,2398310943704054120463),(1856,8929061901823508865193),(1857,74962440810697946293829812),(1859,1013431976714248337),(1862,1020159311048953521966351392824),(1863,157242377756759),(1864,136345952133207),(1865,11806461178466844139537),(1868,102816082534539),(1869,102816485367922),(1871,235851083079706),(1873,51680200802321),(1874,9335174031210079502548),(1875,9150233632238566301712),(1877,12214525975),(1878,13557153863),(1881,106115422855322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8c3de89a31055 0x34120a3c1470ceb 0x4b4099828d066a 0x8a45ec85d503ae) (w 0x24043468755087a 0x1e0c326878112c2 0x1e242f4807f04a2 0x1e9c3dd87bf0f72)) (q (w 0x33ac5fa433588d2 0x1b8434680dd07da 0x209c23784770c9a 0xcd43d787c70f2a) (w 0x8aa0a3c675028e 0x171c221824102c2 0x145c28a819106e6 0x32942778cb70b42))) (q (q (w 0x1c3c3c1890109f6 0x19343468bd90f02 0x2f640998ca114ea 0x221c30e851f15d2) (w 0x193457587610d1a 0x51e65c81471106 0x4b4099832f1a09 0x1d542ea8bd9051a)) (q (w 0x22e43c0843d0cd6 0x1e2403f85e912c2 0x1e9c3dd87bf08d2 0x26320a3c14708d2) (w 0x26c5fa82450262 0x43433b866b00ca 0xc1418680dd01b6 0x1fc4f989611172)))) (q (q (q (w 0xd4461840658f2a 0x1ae420084ad0baa 0x363432f87090de2 0x11dc5fa81310266) (w 0x19ac3b8875508de 0x1e0403280dd01b6 0x1fc4b088b91106 0x356c3e388290f2a)) (q (w 0xb4c0a387af105a 0x5cc0bd81790cea 0x6b4417406595b2 0x3644568dc68137) (w 0x19ac5ec81330e1a 0x5ec0bc88b915d2 0x207c032809b02e6 0x4364448da680cb))) (q (q (w 0xcc4108870306c1 0x2f645fa41479936 0x91609688b90cd6 0x5ec10d8889028e) (w 0x51e032809b02f2 0x371c182cea30f21 0x207c5ec8ae90266 0x51c186c8b90cd6)) (q (w 0x26c0b9817b02f2 0x25844728164828f 0x143a19ac8b90cd6 0xd84120822919c6) (w 0x2f64096833103ae 0x19ac357874716d6 0x22e43268883196e 0x86c4588c9b0ada))))) (q (q (q (q (w 0x51c5298a75103e 0x26c0bc817b00ca 0x5cc0bd8179061a 0x144417841478136) (w 0x7ec0a080bf03de 0xac445a832f00ba 0x2914328821b061a 0x26c0b9817b02f2)) (q (w 0x1ffa032c065028e 0x1fc4208335058a 0xd5410d879915fa 0x22e433587831202) (w 0x87c2a9409b835a 0x15bc277851f0b76 0x2224420883d0ee6 0x282c3ff82c5155a))) (q (q (w 0x1ecc3e580e112c2 0x19ac04d817502de 0x1e0c45c896b0e9a 0x2084032821b107e) (w 0x289c0d68843108e 0x24043358afc8137 0x9d442087831172 0x26e0d680650136)) (q (w 0x1ffc1b08b49065d 0x28543e5812d0266 0x5d40b787b301c2 0x26e0d688210136) (w 0x248c345811918f1 0x2fe1588b2105d6 0xd543cc807f0669 0x26c05f87ff1042)))) (q (q (q (w 0x282a0a3c1ad00ca 0x5bc3d987cb01c2 0x22e4335814702ea 0x26c41080bf0ffe) (w 0x40a032c1ad00ca 0x7ec15788610006 0x914198832f1d66 0x250c0bd8a450436)) (q (w 0x250c0b9830d00ca 0x1e72032c06502f6 0x26e0ee888d04a2 0x2fe2748a810939) (w 0x351a0a3cd050ff5 0x1eea122c89713e6 0x1941b142c593da 0xbc60c584a880cb))) (q (q (w 0xc3667187491101 0x1ffa19ac2af0011 0x37b21a8c7fb08c6 0x45d843ed8b56) (w 0x225c1228d568003 0x10f609989ec848b 0x171223bca910c3d 0x16ac2b2449d8a92)) (q (w 0x91612289248953 0x143e42384631059 0x1f72288cad511b5 0x2bfc42845159256) (w 0x152669e87a28a2f 0x1e6a2b2cd3d0f3d 0x2ccc2b246759a7a 0x7241b445658482)))))) (q (q (q (q (q (w 0x2b6c67146779a32 0x1d1c41d88330ade 0x2f3a370c8311106 0x1b8441a470383ba) (w 0x10602088448dc3 0x19da370c6e11071 0x289c370470d9186 0x1d260c58e808dc3)) (q (w 0xe023cacae51521 0xd1454f43818b5a 0x278c55686e08f8f 0x20c462a88388dc3) (w 0x19442d4810c8ff7 0x7bc0fd410d8dc2 0xcbc02e8a2709ee 0x1b8408682b1116a))) (q (q (w 0x43451c85be821b 0x4cc56f410d9256 0x1f2c3ff883f051a 0x62c5c9817b1486) (w 0x1f740d686770e1a 0x13820f7c10d06c6 0x16fe4da860d0962 0x7be51381ef06c1)) (q (w 0x15cc1468e490cb5 0x187c67182e9058e 0x25ac0c88195033a 0x1e0c3818c5910fa) (w 0x21b40ee864d0f02 0x210441e8845107e 0x23fc323460d8ffe 0x338c228856d06f6)))) (q (q (q (w 0x19d444c896b08b6 0x2c143c185650a92 0x12ac2f3860d09ee 0x1941b0824103de) (w 0x4343ee86e1035a 0x15265658a4280cb 0x5ec2a485db00c9 0x90425585e70c1a)) (q (w 0x4343ee81ad06c2 0xf52032c6e103de 0x289c032406f80de 0x338411c406586c6) (w 0x209c2318840821b 0xd4440441ef90ba 0x196495806486a3 0x141a2a4c5ed1529))) (q (q (w 0xfe41b985d718e2 0x1922b2c45308ae 0xcb2032caad13c6 0x18366bb82e9045e) (w 0x159233ac88f0f01 0x2b74403456589de 0x19de40588051002 0x3182370c1a51a2d)) (q (w 0x21d43b087bb0a42 0x220c23a886f168a 0x10bc24f4703848a 0x2e7c15980fd0bc6) (w 0xc2c55e449f8816 0x28c03481808e1b 0x72c0dc4807814e 0x207456e88188397))))) (q (q (q (q (w 0x1efc47e87ac9043 0x208440b482b8f72 0x2b743dd48219026 0xc2c3dc87bf0f6a) (w 0x914421c821105b 0x342c416870290db 0x135c685882109ae 0x2d4c308482d80ca)) (q (w 0x1b9e15886e709ee 0x21be4168c751159 0x145c3fe88fd101d 0x128c2f98a949113) (w 0x221c44b82430782 0x1ee41858b1913ea 0x205c42f884b100a 0x1f742f9c8890fba))) (q (q (w 0x20b443780650b96 0x20b649584d71a16 0x210e26b88430e05 0x1c0c3c382c71c0d) (w 0x1eec3d685e91cda 0x11c45a2887510e2 0x1f74421847508d6 0x2a423ddc4d700ca)) (q (w 0x2d1443a87b70ade 0x186c30c847508d6 0x1c0c42187470ee2 0x1eea30cc4d71106) (w 0x1c0e03286191a36 0x3640048b550dcd 0x1c0c158849f05d6 0x2bba24fc82d09ae)))) (q (q (q (w 0x21b43ee84751056 0x186603286191a36 0x18642e580650be5 0x17ce495849f0fba) (w 0x1bc458c8b691711 0x1eb444186d907d2 0x11c45778b4510ea 0x127c2f9847508d6)) (q (w 0x39aa23ac4d700ca 0x28843e988fb00d2 0x27d425088830ec2 0x17ac2b98890893f) (w 0x218c42c889919c6 0xfbc513849f10a2 0x1d1c184830307d2 0xc5444182450cea))) (q (q (w 0x208400487dd049e 0x20d423a896700ca 0x2ac46038872893f 0x149c4fa8dfd1bde) (w 0x35dc19545f38c3a 0x227c4db877b0657 0x7c433a80870b62 0x18660678126810f)) (q (w 0x11d424f8087152d 0x2c7c1754087906a 0x17a424fc0fb08a6 0x19d640e8819101a) (w 0x186c1848d370b75 0x39b445b82c707d2 0x116c33a824f0dcf 0x1f74238846b08c6))))))) (q (q (q (q (q (q (w 0x264444187470db2 0x7ba33ac0650efe 0x19d46bd885b093e 0x11d426b877f1322) (w 0x11da24fc08708b6 0x205429085e90ade 0x11de409881d1032 0xfa44268d9b19c5)) (q (w 0x11c423585e91326 0x1c0e2b787868ceb 0x1eee41188250a42 0x1c0e6ab870310a9) (w 0x1c0c2ea828d1ad5 0x1eec07d845307f2 0x118c22d8b690cea 0x264444187470db2))) (q (q (w 0x3ec2b246758efe 0x2144431850f10b2 0x135c68d84770cea 0x1d1c235845b00ca) (w 0x264444187710ec2 0x11de3c0872d0efe 0x114c42983f91699 0x216c0f78d1b01f6)) (q (w 0x127c23b884b1af6 0x11d426b808708b6 0x3ec4d98e2e810f 0x21c15888ad12ce) (w 0x17ac377408788ea 0xfbc19c81871132 0x39b4428886307d2 0x35ec2f941ef91fa)))) (q (q (q (w 0xc0c0f7885f1096 0x19dc41082450612 0x19444187610fba 0x31c42ea41ef810e) (w 0x1b9a24fc9590bd2 0x11ac44187470db2 0x207a2b2c24f08e2 0x7bc22d84631182)) (q (w 0x37e20f7c08708ea 0x213419e8b190bd2 0xce443945f390a2 0x1bbc37881871712) (w 0xfbc2f988990842 0x1dc4184830307d2 0x19dc441824513ea 0x17ce03280871042))) (q (q (w 0x18e454a820910e5 0xc0c25384a30c3a 0x91436987610ee2 0x216c6bd884b1106) (w 0x194410885f067a 0x17ce04386770be6 0x7bc2f9847708e9 0x225468d885288ef)) (q (w 0x64423b884b10b6 0x3ec22b837305de 0x17cc22d8463103e 0x35d20f7c47503de) (w 0x140c40a81d709da 0x92c2b6856f044e 0x240444988d7032a 0x14843c1830f12d6))))) (q (q (q (q (w 0x20020cac813103a 0x145c47e863519ca 0x220c73689f50e8e 0x19408581950b96) (w 0x2e72085c7dd05a6 0x42c0f741958112 0x20d44958475010e 0x1f742b2880e810f)) (q (w 0x20d44958065010e 0xcc40f6834a810f 0x33942b686488217 0x27d43a385e70942) (w 0x1ec20f7c8831132 0x34da187cabd0616 0x33941f483090606 0x39b436c8747116e))) (q (q (w 0x7bc23584711106 0x1f74032880f1062 0x2bcc0ac4087810e 0x28a0f7c0cd006e) (w 0x20d20e5ca1f0396 0x5a40aa4087810e 0x21e49580868697 0x11d609289990241)) (q (w 0x20e223bc0370141 0xb340ae4087810e 0x15964f180868a2f 0x204c40c88951029) (w 0xf9e2d183e68be7 0x56231ac3091885 0x2a8c1b84159830a 0x19d613586e08c93)))) (q (q (q (w 0x27720fcc60b03f1 0x2aac1ee836b0796 0x1b8616786448cef 0xcec19246e78576) (w 0x1eee0628d8a8e07 0x26821ffc3ff0d21 0x132455646918042 0x1b2e36588cc8fa7)) (q (w 0x252c07f848117cd 0x296a406c8cd0992 0x2682410c1b50b5a 0x6bc411c0930b62) (w 0x13240b989ca9057 0x132451a482d919a 0x21364a888e29087 0x2c3a431c59f1859))) (q (q (w 0x27845198457080a 0x13fa436c8cd0992 0x20ec3cb82511b7e 0x20d441987fd0f92) (w 0x21be6d9894a89ff 0x27ac0bd864709fd 0x20b422386bf0796 0xc437802313b2)) (q (w 0xe1c22b89e51062 0xdac46687dd0992 0x1afe4a580ff10da 0x1afc407830f1069) (w 0x20c440688390fba 0x115c22d88cd17de 0x252c26480ff070e 0x16c40498446861f)))))) (q (q (q (q (q (w 0xe1c4f28457061e 0x36544a580ff0992 0x109400289e5081e 0x2792187c94b01fe) (w 0x1afe0028425081e 0x3fc43683af1085 0x3fc35f830f1296 0x168c33b430f9296)) (q (w 0x252c40684c9070e 0xc3e1878863061e 0x177662285dd05d9 0x11e420781b501fe) (w 0x2b3c00288cd0716 0xc3e4a584c9061e 0x27540be81cb05d1 0x5f20e5c05b00aa))) (q (q (w 0x72c1ef808913aa 0x132454784e10972 0x3f400480fb119a 0x29a20e5c30f1296) (w 0x5cc31682e9198e 0x8644af818e8717 0x165c2638171050e 0x2d6c030805513d6)) (q (w 0x165c4af88ca8433 0x2240be84b71806 0x13a41c5821907be 0x72c52089c116c2) (w 0x17945528ab5089e 0x3ec46684c90bc2 0xc3c4a580fd0012 0x9040ea41cb89ee)))) (q (q (q (w 0x15b42ca830d031e 0x13c04483d50072 0xec42ef83df0bce 0x11344f08ab50a8a) (w 0x1324270845b08fe 0x1af201cc59d119a 0x1f743fe87971b7e 0x2914632404f9066)) (q (w 0xf0c3804219919a 0x2af436f846f061b 0x203c0be830b012e 0x2a3c22885db0432) (w 0x23fc4f0838f06f6 0xe425c84b50f62 0x2c14172859d1072 0x352c27b81cb0fba))) (q (q (w 0x3ec26b84c9148a 0xc3c07e80091062 0xe6466894b106a 0x120423c8ab514e5) (w 0xe2e4e08a728433 0x93c3fe8dbf1099 0xf5664584f6871f 0x5ec02789a70ff9)) (q (w 0x20ca027c8cd02e6 0x203c18586df0ade 0x176c3158839009e 0x13a43ee81cb0562) (w 0x1ec441a88311a96 0xe410c883b01f6 0x2426488cd10d6 0x72e187894b01fa))))) (q (q (q (q (w 0x13c237c38f101d 0x300c6a584e90fba 0x27bc228828d06f6 0x86443581cb0bca) (w 0x3f400488cd0992 0xe441d8835061e 0x20e201cc3d51296 0x179c27683731116)) (q (w 0x179422c845b0902 0xacc2058b9f0bc6 0x203a0e5c8cd0992 0x2f3446642198e1a) (w 0x139c25b84fe8a8b 0x20d446684c9009e 0x86427fc83b0fba 0xbac3ee85db0a8a))) (q (q (w 0xf7c2d88089115a 0x112441c87b107ba 0xec422d84810906 0x273c264840506e2) (w 0x20d40e58009119a 0xc3c4a580391062 0x233426489348433 0x352c456804e8b2b)) (q (w 0xe3a2cbc83b119a 0x22b417587dd051a 0x165c40786510b62 0x165441a84e91806) (w 0xe446689cf0432 0x256210cc94b0992 0x1d8439480ed81da 0xdcc2f3845b1102)))) (q (q (q (w 0x114c240883908b2 0x8642ef88cd0992 0x72c00484c910d6 0x252c01c8831106a) (w 0x1b7a01cc3d5061e 0x203c18581cb8ade 0x22c42df86448433 0xe426489f11a96)) (q (w 0x252c07e89cf11fe 0xc2c36f438f919a 0x191c3d8856d07ab 0x1f7452884530906) (w 0x23fc41884c91a96 0x20e446680fd139e 0x273c203871e8b2f 0xe3c2cb880e880f))) (q (q (w 0x23fc4e0894b106a 0x233400480fd139e 0x28ea1c7c94b061e 0x313c30e837307f2) (w 0x1ca43a8887d149a 0x13bc26487710eee 0x25b441b45978a42 0xbaa2cec8351062)) (q (w 0x862064c0fd0192 0x20c43ee8965009e 0x138424187b11a96 0x233407e84c909ce) (w 0x86641a894b1076 0xf414684ff08dd 0xf6c3ee82eb12ca 0x20d441886511a96)))))))) (q (q (q (q (q (q (q (w 0x137c24183d1096e 0x20cc10c80c908b2 0x3f426488cd080e 0xe3c264850d1296) (w 0x252c187800901fa 0x20e42408b5c807b 0x273c203836f007a 0x23341c7800901fa)) (q (w 0x29144a58039061e 0x165c57c403d919a 0x26d42a240c98bd2 0x27c40b9817d1162) (w 0x1ec4273870d101e 0x132422d848308fe 0x1f7441a88310072 0x20e4466894b1a96))) (q (q (w 0x3f646684c909c2 0x3f210cc47f1705 0xe44a5821911fe 0x16419840fd919a) (w 0x9443cb405780ae 0x11344b182ee80b3 0x203c027805707be 0x352c27387dd0e1a)) (q (w 0x120c4f087b10762 0xc3c46684c908b6 0x20d4418803d1296 0x1b2c07e883b1072) (w 0x20ec25080c8809f 0x252c41c80fd009e 0xe441b88351062 0x16546c3404f9066)))) (q (q (q (w 0x86402784811432 0x21ac01c88cd1296 0xe427c84c9007a 0xf602c88348073) (w 0x192201ccad30071 0x168c240847908fe 0x27741e7876c809f 0x15e2d1867706f6)) (q (w 0x2201cc7d30071 0xc2c45b40599776 0xc3e0bd880e81fb 0xe3e0cd80df05c1) (w 0x17121edc179101d 0x24dc55483cb1782 0x1faa203c89b188a 0x168c203446f8072))) (q (q (w 0x1340cd81e0880f 0xa4428386390aa2 0x15b45c585530532 0x2774277806706e6) (w 0x245c20388310cee 0x1d8c39487390ea2 0x1ec417f86210ec2 0x2a0c22d848308fe)) (q (w 0xe446684c90b46 0x20e42f4846f1296 0x13627d8833106e 0x30d41ee85b10fb9) (w 0x222c1d5876906e6 0x17a4264859d1102 0x13bc41a85210ade 0xe0451b88371062))))) (q (q (q (q (w 0x252c46684c9009a 0x13627d88331072 0x13225bc3af13c1 0x1ec2026c83b1916) (w 0x233417f82fb07b6 0x270402643db88de 0xe02026c94b119a 0x2332203c4fb080e)) (q (w 0xaf4347404f809e 0x98413386f5031e 0xd7c1c8880f06ee 0x15cc0eb82390482) (w 0xf741d585510aae 0x67c1b987dd0b62 0x29345c581910336 0x1b8c39487390a06))) (q (q (w 0x26bc290876b0ec2 0x20c4277804f106a 0x139c22d83db080e 0x34b401c84c909c2) (w 0x13423788371296 0x270441c8833119a 0x2e021eec94b119a 0x1324270847908fe)) (q (w 0x252c02683dd119a 0x19dc224838a809b 0x168c73d84f7009e 0x233426484791382) (w 0x16c41c787dc809f 0x26bc3b586c3185a 0x13c41a87d31062 0x1ec417f845b009a)))) (q (q (q (w 0x23344e088390906 0x162026c46f1296 0x13e44d8aa90762 0x2334264804d09c1) (w 0xc3a026c8cd148a 0xf24554430f849e 0x13426480571136 0x32441840579296)) (q (w 0x13ec02b88350702 0x20dc41c84a11066 0x252c10c88ff1076 0x32664588cd009a) (w 0x2eaa10cc37b11fd 0x168c02b88ff096a 0x252c02688cd0992 0x16ec36682dc80af))) (q (q (w 0x5ec2f0803d051a 0x72c4c2880f0bce 0x13425088cd07b6 0x66c41c85210192) (w 0x32641a856f08de 0x2364288824f101d 0x116c24187b105fe 0x13242b780c909d2)) (q (w 0x1484237894b119a 0x153a064c839106a 0x28a40bd87b1007a 0x240c36c88b7101e) (w 0x2a3c06c83db05c2 0x20ec47f847f139e 0x13dc3ee819b0192 0x30b42d685b11062)))))) (q (q (q (q (q (w 0x1344668057106a 0x20cc4a5883908de 0x278454740579916 0x8c46c880088193) (w 0x1ff411587dd0122 0x114c033829905aa 0x1e412086af1322 0x1714398872b07f2)) (q (w 0xb3c280875307c6 0x183c1b983c9079e 0x179c2198afb06e2 0x1acc23784c90c56) (w 0x18b428f883709de 0x23fc4a580570902 0x1a6a0e5c8cd009a 0xf8c1b88079079e))) (q (q (w 0x36422989eb084e 0x1cc435786c305c2 0x134264819b0a06 0x233402b848108de) (w 0x3d430c43819296 0x9c4137803b02fa 0x27ec00485c5031e 0x13a401c89571882)) (q (w 0x1324601804d11fe 0x233402b84810d66 0xe041c5c7dd1296 0x20dc277853f0396) (w 0x308428f88331062 0x1204359804f0c5a 0xe44a58057119a 0xe066c2862a8397)))) (q (q (q (w 0x13c02688ff0396 0x15c46684810d66 0xa241c541cb9296 0x17141b980790482) (w 0xf241e7866707c6 0x147c29f883108de 0x13447f8a071842 0x233424086b3009e)) (q (w 0xe4264894b00ae 0xe2e262804c8513 0x66c115830f0079 0xf641a846f119a) (w 0x102c2298c390bc9 0xf43ee80910012 0x179c31b87790d5e 0x20d431580790ade))) (q (q (w 0xdc41e4828907c6 0x20c427b81cb0716 0x13a425086b3009e 0x13244a580570902) (w 0x233402688ff1076 0x1d94282404f9066 0xf403c83df06e6 0x1dc41e486af0e52)) (q (w 0x66c31b83710ef2 0x1f742b785e70866 0x16c441a862b1062 0x20cc02785a30b5a) (w 0x1204274846f0942 0x20ec26480571296 0x289c466804d11fe 0x2484663403d8992))))) (q (q (q (q (w 0x16a41db404f82da 0xc01083df0d66 0x41c4e7804f0202 0xf41b5837b1706) (w 0x13401c84c909d2 0x252c46680570902 0x212c0cd88d48073 0x84c03b403d8fe6)) (q (w 0x1f82026c0a1014e 0x7c4609403d807a 0x15e01c8882809f 0x22e203bc9730fcd) (w 0x2bc15041078072 0xa2601c8b188397 0x261a150c6e31679 0x66c642430f8072))) (q (q (w 0x5c4274438b8072 0xf6e6478840871f 0x8f207cc38301f1 0x3d4091438384e2) (w 0x167c32440cd819a 0xf761b58b868247 0x205a203c3030cb5 0xe426d4449917e)) (q (w 0x11e601c887288df 0x39b223fc48309d1 0x66c3c744c58072 0x79c0c744c98f36) (w 0x379c66644db855a 0x143674c8bca89ff 0xcba288c039121d 0x298a26dc33109b6)))) (q (q (q (w 0x1be4286454587f2 0xf6c423450d9d32 0x13446b784e887b7 0x212c0cd87f28a9f) (w 0x165601c87808ae7 0x22d22cbc0391575 0x58a2cecacd00ba 0xe40b341638072)) (q (w 0x10fe01c843e82cf 0x110a0b2c03902c9 0xe422244438072 0x110601c8440888b) (w 0x1ab22dfc03912c1 0xe443c45e18072 0x186601c89528c1f 0x21a2324c0391215))) (q (q (w 0xe44f946678072 0x1a6e01c8a0a8cef 0x28c2356c0390dc9 0xe444346bd8072) (w 0x1b3601c87868d97 0x1dfa326c0390c99 0xe43c146df8072 0x1be601c8a2e8dcb)) (q (w 0x2852201c0390805 0xe464947018072 0x1ca601c8bf28e3f 0x2d2a395c0391129) (w 0xe468147318072 0x1d4601c8c5c8e73 0x2d923a9c0391131 0xe451147638072))))))) (q (q (q (q (q (q (w 0x1da601c8dc08ecb 0x28b2369c0390da5 0xe44dc476b8072 0x1dde01c88fc8edb) (w 0x31621a0c0390681 0xe448847798072 0x1e0601c8bd68eff 0x2f4a08bc039022d)) (q (w 0xe457f47838072 0x6b601c81ac8f0f 0x2602122c0390489 0xe419347d38072) (w 0x1f8601c89aa864f 0x2c32406c03914b9 0xe444b482d8072 0x213601c8a209087))) (q (q (w 0x1592032c03900c9 0xe418845658072 0x17ce01c85f28623 0x16e2043c039010d) (w 0xe418245b98072 0xe601c874a860b 0x368a3a5cdb91b2d 0xf2c56b48638042)) (q (w 0x110a434c5c5147a 0xac6c9486b8e22 0x21be01181ba90db 0x52e64f814b0475) (w 0x21c60f98d811b49 0x55a439c07f02cd 0x11cc378487580d2 0x343c315446d88da)))) (q (q (q (w 0x11fe268847e88e7 0x1c605180710301 0x21e626a80ff17cd 0xf92037c59300dd) (w 0x1354229488389aa 0x22261678cd8910f 0x592445c56107bd 0x22f40b3488f8266)) (q (w 0x40a44bc07f112b 0x130a44cc003000e 0x10d40ad815505a2 0x105c05a866e82ab) (w 0x22c60e082268cdf 0x12400a81c11879 0x5941158229015a 0xb1c34686af02ce))) (q (q (w 0x1c603880a68383 0xe8654482150741 0x383245cc4d51779 0x7041ae48bd9162) (w 0xbba0e0c6e306be 0x115c316839f14d2 0x28245fc0350912 0x1a34326415382a6)) (q (w 0x233602b87709183 0x347c273463d8c7a 0x236602b86d891af 0x1cc0ab811f0151) (w 0xb3408e80d48153 0x14c0ae815b0862 0x4f40038331065e 0x47e0ee86f8823b))))) (q (q (q (q (w 0x1f6a46dc34f1ba1 0x24400447db84a2 0x6bc19a48e397ba 0x2c1a472c2ef05d6) (w 0x23ee1f283df0b52 0x48a47ec53f0c51 0xdac1b78b270a6e 0x14de2a088e68247)) (q (w 0x15062e181d10b89 0x85a473c4ef10ad 0x85e1f180a300aa 0x1102485ca4b0ba1) (w 0x1cfc2c04907920e 0x1de3d48076921f 0x13923d4cd1b0fb9 0xb8a488c4b902e2))) (q (q (w 0xe840c749258532 0x297c52a86070743 0x252e02b8b14926b 0x18b429e858f16ed) (w 0x255e72a862c92a7 0x24043fe88cf1065 0x18c03c86e50666 0x2a6c44f40638762)) (q (w 0xcc415d80628667 0x18141b883b10666 0x1fc0b2406394e2 0x904031862a8667) (w 0x26c413287dd0426 0x17141068a7109f2 0x14f44a989570012 0x3462031c5a30c5a)))) (q (q (q (w 0x171450f8c2714e2 0x1dfc3f2489f8b46 0xf824afcddf1002 0x191c30283710792) (w 0x24044af80790c86 0x1f74120853d0dca 0x9943168063113e 0x83453884f91362)) (q (w 0x168c4a985c512ae 0x834031889f168e 0x255c53885c504ca 0x2032031c9530b46) (w 0xf2401280350fd2 0x191c30288ff06e2 0x1f742d186b30c86 0x18b429e81070cd6))) (q (q (w 0x18c2e2826504ee 0xf864a985a312ae 0xcc43238af31189 0x141f08a8d0576) (w 0x255c1068a7100c6 0x14f42d189530b8a 0x1e42df40638c5a 0x18e5e8806287c3)) (q (w 0x18a44fc12d0e01 0x1f843fe4063926a 0x24d646c835a8fc3 0x254e2d282651931) (w 0x255e2e987550b29 0x5921bac3750a01 0x7ac33e495f80f6 0x193c48e823c8cfb)))))) (q (q (q (q (q (w 0x1116388844492c3 0x252a4b1c8cd0c71 0x315c36f4965849e 0x35fc306836092db) (w 0x3dc090460d9a2a 0x22dc41341218066 0x25ce23b8370904f 0x26060c5818d0505)) (q (w 0x325a4c2c12d02c5 0x126a4c3c1e704c2 0x1d343724993806a 0x258e2b789629333) (w 0xd24d1c7e90b7d 0xab404f49a782f2 0x26ae10a83ec813f 0x8e20d3c093034d))) (q (q (w 0x1b92437c23b10de 0x2cc449049af9126 0x23fc2498a2a9367 0x2bc32e49b59d0e) (w 0xb7417082c1136f 0x95437186c306b6 0x26e64a5864d04b2 0x26d232ec2c10cb9)) (q (w 0x6cc5ee49b589a6 0x272e2b686429383 0x1e162f3856d0f09 0x235a4eaca090c85) (w 0xb5471a48d782da 0x178c6658ca685ab 0x278615686030c8a 0x332c1568ca70bc5)))) (q (q (q (w 0xcb40f984f693df 0x27ce0cd877893e3 0x8ac116809b11d5 0xeb61dd83ac8137) (w 0x11400781db1319 0x19ac3808165064a 0xc9636f88f5020e 0x27d622e84610de1)) (q (w 0x27ee36c87611409 0xea647f84df0751 0x28162748e3909cd 0x18f2435c86b020d) (w 0x17a43b2463d867a 0x94c12b8406940f 0x247a203c35d06b6 0x2e62505c3eb07e2))) (q (q (w 0x28561f183e5073a 0xcc2510c4911c6d 0x28a606c8a23913e 0x16c40478a15151d) (w 0x139e26984e709a6 0x110a4ccc9990aad 0xbec3fc4a2d9c4a 0x124c6a24a2f9012)) (q (w 0x8aa518ca8f09a6 0x7043264a338a22 0x9043ee880f146b 0x31ea273c4e700f2) (w 0x2841ef85ad0062 0x23a41e884e707c6 0x134c5478e870906 0x15f21e8c9431462))))) (q (q (q (q (w 0xa6437c44e7878e 0x28c6127822691d3 0x18a3e3c8f70f8d 0xe8c2a348f78e5e) (w 0x18e421085f49473 0x15c3b8833d0c7a 0x290619b81869477 0x29161da81f51b49)) (q (w 0xd82273c20909cd 0x3912525c33118ee 0x39947224a53985e 0xbe406f860e94b7) (w 0x8ec0e488a68c1f 0x397252ec1f30b56 0x3145da4a5f81ee 0x12342498b8094c7))) (q (q (w 0x54e0a68152891b 0xd2249c07f0bc1 0x16a408d4a6989a6 0x120470f81028237) (w 0x2a266b1809494e7 0xd8468a820d1692 0x2a4601082a5031e 0xd845a488771511)) (q (w 0x21de5488d7f0042 0x1e4544c0d90b7d 0xdb41d184ae9523 0xa9415887730a8e) (w 0x2a5e2d58cc4895f 0x40a4abc4ef12ad 0x126a54dc03509aa 0xf743234a9f89a6)))) (q (q (q (w 0x34cc0c284351553 0x2a7c1b5849100ea 0x18b43148773085e 0x79c4e481d104d6) (w 0x258443186a70652 0xabc15888a717c2 0x3dc6a182e5054a 0x10be327833501fe)) (q (w 0x1284323855f1445 0x36741db882f19da 0x218e22d836b1a86 0x191c050814d0301) (w 0x1a9c10a82130662 0x2276152889d00e2 0xd8c3ba836502fd 0xd9613a8eb306c2))) (q (q (w 0xf724b0cb071b39 0x32ba112c961044a 0x6141128647113e 0x8962c5889d06ca) (w 0xac41d188630ee5 0xd96152833501b2 0x14e40c784f90449 0x18ac3168da10a86)) (q (w 0x350c06c82b106ca 0x354217864f0036 0xabc19a80f706da 0x3682112c4d3054a) (w 0xdbc24d862b0c8e 0x12841ef83b70796 0xa46a1882f19da 0x3fc26980f7044a))))))))) (q (q (q (q (q (q (q (q (w 0x7ec1984365866a 0x18c09685470312 0x20f2431c45b0e02 0x218c5bf489d92b6) (w 0x18ac2f385d3113a 0x1d541b2845b1a4a 0x10bc06c828d0b2a 0x3fc07b84d3044a)) (q (w 0x218e1588837066a 0xdbc4adc3b707bd 0x116c3158da112c3 0x18bc0148d4306ca) (w 0x11021b2c33510c6 0x1c0438780810272 0x4e642685950b7e 0x20ec08d8a7d137d))) (q (q (w 0xac41b284f9044a 0x20bc23281388237 0x20dc09cc7b1103e 0x2c06c83150236) (w 0xcd407f80f709a6 0x46e21787dd0562 0x2d0458e8af30281 0x20dc09c883a86cb)) (q (w 0x2c06c82b1062a 0xd9407b87dd01fe 0x32d429d84fb031e 0x894269811b0a3a) (w 0xabc158864f085e 0xcd401482e5054a 0x126c3238b5c8237 0xdac1b783c90796)))) (q (q (q (w 0x289c2d183df076e 0x46c07b86510b5a 0xcd46a180ff0052 0x24741b041398562) (w 0x191c0e883a8844b 0xcc452585590d4e 0x3acc0c743658ca2 0x5cc0a0836505e2)) (q (w 0xac4112836106c6 0xa400d82a5055e 0xbc609c811b066a 0x3640e886a71445) (w 0xd9615282b10ee6 0x61c2ea80b50cbd 0x18c418389910086 0x1b7c38085bf0692))) (q (q (w 0x20543db84791296 0xea62b7857b10aa 0x16ea217c0570e8d 0x352c3ee43a98752) (w 0x39bc2aa451d849e 0x1f74127821f102a 0x1b7c39d85bf1a96 0x15bc28e88148a77)) (q (w 0xea621783a90a76 0x7ea217c3cd1a51 0xcc428ec0a3041e 0x352c3ee807f0f4a) (w 0xea438085bf025a 0x2c06c828d106a 0xa400d80f71a86 0x1dcc28f833505e2))))) (q (q (q (q (w 0xd9415281390562 0xd9625a83b685e3 0xd942708ac513cd 0x12d4637436587be) (w 0x350c1b282f08753 0xcd409c811b0052 0x46c4f1811b144e 0x62444f810a8237)) (q (w 0xbc62d185c28273 0x1e743d089570f35 0xd9613e85bf00fe 0x7544ef858f0b91) (w 0x9ac1b287dc896b 0x2d5c31485e7096a 0xa3409c818f0a7e 0xb9406c82a50562))) (q (q (w 0x168463541398236 0xb9415884fb0272 0xecc3978ba88273 0x26c42c1856909f2) (w 0x46c158813903ee 0x11ec59881028273 0x63c0f68a2886cb 0xa9409c87730a7e)) (q (w 0x20ca09cc11b0562 0x7b641b806780ce 0xece36f89911062 0x103a25ac9c71081) (w 0x744257453b8852 0x1dcc548894d046e 0x4e417282a50562 0x4720f8c11b03e2)))) (q (q (q (w 0x14c198411d897a 0x15a65ef8a72897b 0x168640b8b9b06b9 0x175642f824f1039) (w 0x18c65dc853b0c55 0x18aa397c48b15cd 0x322440847a194e6 0x27441da84fa90ab)) (q (w 0x269c5564863988a 0x74425788630206 0xac43b9836306c2 0x21dc11281390006) (w 0xabc15282e50236 0x18b4680865090c7 0x191c08c89a707ba 0x1a9c589877502fe))) (q (q (w 0x5fa08cc36306c2 0x18b44868365023a 0xc08c818903a2 0x23fa08cc36306c2) (w 0x250c27081031792 0x2d2408c84d31b3e 0xac4112886306c2 0x46c00182a5055e)) (q (w 0x232c47d41198272 0x23fc2a1839f0216 0x367c31684e10c7e 0x47600184d30f42) (w 0x150c1cf88fb0215 0xc34c8a9a8217 0x4f425e815a844b 0x18ac2f383b282b7)))))) (q (q (q (q (q (w 0x2ab4513828d097b 0x4e408c811d044a 0xb9408d82b1054a 0x11341c646a7855e) (w 0xd941b583b107be 0xb941128aad0d4e 0x4e408c811d0006 0xf8415782a50236)) (q (w 0xd941c0411d81b2 0x15a440342259316 0x138440343658006 0x12f21b2c0fb06ca) (w 0x8941b2810300d6 0x2cb43cf406b8006 0x1e342df807f0f4a 0x74c02b874700d6))) (q (q (w 0xa3425781d10a86 0x147c08d80d9055e 0x4643ee82a50ee6 0x4740f88a270562) (w 0x1ae5568a910272 0x7c403584d31535 0xabc08d8003023a 0x1f740d6882e80d7)) (q (w 0x46e0f984a88233 0xbaa08ec64f1829 0x223c3eb41398552 0x3840b341d39016) (w 0x7c626a881f0f62 0x9b4137897b105d 0xa343b5422586c2 0xd82157c0d905d6)))) (q (q (q (w 0x134c721436584fe 0x12a61cc8e048703 0x299a257c1710701 0x27fa25ec5a9178e) (w 0x352c11245698b52 0x1b840a68d808d4f 0x34ca0a6c32d0662 0xf8c58386470796)) (q (w 0x8f448e82cf065e 0x16c44c381f31982 0x1fb45f6823c8ee7 0x191c6a188fa8f1b) (w 0xcc44a28a1f124e 0x1e861b08189155a 0x201e0c781a50219 0x1ffc3e581330e01))) (q (q (w 0x218e0bd816f0f97 0xd9c604817b0f95 0x41c335880c86cf 0x287c52183670f97) (w 0x3643ee81ad0b5a 0x17821b3c2e5004e 0x194243bc8410fbe 0x218c1b1436786ce)) (q (w 0x12aa431c0d9035a 0x77444b48cb8bf6 0x1ffc3cc883f121b 0x24761b08241035a) (w 0x1f3a3e3c7c70d35 0xc143e3878b121a 0x286c44b87a4860b 0xa3406c8304921b))))) (q (q (q (q (w 0x232c48e890d02e6 0x9044618d19144e 0x19417480d906c2 0xd8c3ee836710c6) (w 0x89c6e1809a860b 0x1942408d108137 0x1e446e3849286cf 0x904288809a8927)) (q (w 0xbbc0c887dd06c2 0x23ac249409b860a 0x6443ee8d710136 0xc141b3894305de) (w 0x7245e1409b944e 0xd9e18282ef06c2 0xd9c1678aad19b1 0x19418282eb05de))) (q (q (w 0x1f7c03f8a3286cf 0x26c42083670f32 0x6b418282ef0322 0xd8204dc6a70fba) (w 0x312c1b441ad96e2 0xdac1db43058b5a 0x26e4f1809a86cf 0x124e0dc89271165)) (q (w 0xc8c3e483451075 0x36fc3b4868511ea 0xabe1578700868b 0x134c08cc2250231) (w 0x183404dc09b044b 0x46426980648a23 0xba403582ee80cb 0x85410687a08c1b)))) (q (q (q (w 0x134c035886106c2 0x19430681190a22 0x289c25246a78136 0x144426986a71246) (w 0x367a288c09b0232 0x248c175868b1ace 0x183428882b11b2a 0x19604d811900ca)) (q (w 0x196032822513c5 0x1ca204dc0c11159 0x1e243d2878b08ca 0x290a08cc7990f26) (w 0x36438042258b5a 0xac64568acd025a 0x2062112c1890449 0x144640a881312ae))) (q (q (w 0x33c22a1c5431485 0x2d1a353c5a50a7e 0x25a42704729831a 0x118c440476986e2) (w 0x1f7e231846e8f43 0x60240cc1ab0c19 0x60605280a30062 0x2232430c08d18d1)) (q (w 0x169433a4863849e 0x22b62fd85de8ceb 0x303a08ec11d1a91 0x16b466748b38b62) (w 0x23ae2d78c169197 0x3e2265c5ad0995 0x5dc1e840f986d6 0x24364d5811a87a3))))))) (q (q (q (q (q (q (w 0x150a0a5c5a50295 0x5a405445438a72 0x10e621c8a2c8153 0x21a22eec5dd1419) (w 0x1e343f948698b46 0x247630985648f1b 0x12f245fc0fb117d 0x184c12244bd89a6)) (q (w 0x21a62698868848b 0x69a493c37f06e1 0xf2c1db41a78b62 0x255e2908884928b) (w 0x38c24b4c5a30049 0xd0c61d49878482 0x262e06c81668687 0x384a4d5cd0d19b1))) (q (q (w 0x1b840c749b18b62 0x171436a85c2937f 0x1faa2e1cc810b0a 0x1ab236ac7b101be) (w 0x1ecc42282ff01be 0xc2c40449c78fda 0x5d401d49d18f56 0xa1a092c127024a)) (q (w 0x74461240a18142 0x7ac437428791d6 0x26840f4823e93bf 0xafc15149ff8c9e) (w 0x28a617182e1143f 0x1f92460c8c10fc1 0xbec42e4a2d945e 0x57a517c7f3102e)))) (q (q (q (w 0x2cea0afc0d5030a 0x292e41c8a3385f6 0x22e134864f0115 0x15020d2c1a51641) (w 0x60c4cb45418c9e 0xab61568cf6932f 0x25443e1834f1015 0x29ce53188fa92a3)) (q (w 0x8fa10cc21908a1 0xe1c61448e391c6 0x2f443de4a7d8126 0x22bc0044a9b8f7e) (w 0x10b45ed4a9f854e 0x2aee2ff8c82956b 0xf7a565c51f1ccd 0x8045914acf8042))) (q (q (w 0xc8c190804915a7 0x32655c80c88643 0x20543f889ad10ad 0x204c6c4881a935b) (w 0x15c3b0894b102e 0x307c26e8aac95ab 0x1d4440744dd951e 0x1f2421e87b11286)) (q (w 0x1ff43068b46887b 0x224c2818191087a 0x90432686e50d1a 0x29c428f820d031a) (w 0x20c427784b9042a 0x10f660f883309ba 0x85426eca71106d 0x2d7c40f443d887a))))) (q (q (q (q (w 0x12c447f839f087a 0x10f660f821514e2 0x23fc29c84f91ae9 0x854538820d087a) (w 0xcb221ec62d183e 0x1ff256bc33114c6 0x7743c04ad99b7e 0x160c53f853695bb)) (q (w 0x160e46283308a6f 0x29fe1ad8dd1145d 0x27b44188e750f61 0xa3440f81ed16f6) (w 0x1b7c4c881070cd6 0x179c1d4853b13ee 0x4b46138b410c8a 0x844196806b0662))) (q (q (w 0x134c74184d30c8e 0x1fea0f6c645031a 0x298c47d8c7b0c4e 0x93c2dd851f118a) (w 0x1b944b5880f106a 0x352c3ee863f00ca 0x15b41088331065a 0x134c0f684b9155a)) (q (w 0x8642268a728c4f 0x103c1d4862713ae 0x309c198832d0962 0x134c0f684b90422) (w 0xe7c085895a8433 0x2fc403c862d1a02 0x1f7412784d30ca2 0xa3428888351a96)))) (q (q (q (w 0x19440c482250c9a 0x279c03281ed0bce 0x86464d86431a96 0xea42698aad031a) (w 0x42c03582248217 0x86464d86511a96 0x134c51384d3031a 0x10f467488fe80d7)) (q (w 0x1ac305859113ce 0x502085c3a903da 0x26c10886470972 0x42c45a859d159a) (w 0x28610980a08137 0x32c1bc86e90cf1 0x44420d82c3005e 0x1a1c05b867b021e))) (q (q (w 0xbe2348167142e 0x442065cc290fb9 0xbc343800d0cf6 0x11a406f878302ce) (w 0x16c02c400d85fe 0xbe359889b07ca 0xc2c3e080650f89 0x375202cc7a705fe)) (q (w 0xf0c2a8405b81d2 0x11f422940e98776 0x3942085c4d5080a 0x13bc400410f8976) (w 0x32f43f841119006 0x193c437803483db 0x8660ee88a88423 0x328a112c7370a65)))))) (q (q (q (q (q (w 0x1a940f242c38b4e 0xea64688bf686f3 0x26cc49089e70985 0x16b45db43bb8bf6) (w 0x10f6032880e8837 0x183417484c30dcd 0x11f628f8b90889b 0x12ee126807f0381)) (q (w 0x14ce41289ed0f6d 0x1472162c2c51051 0x2764177451d98ee 0x167628e83308aa3) (w 0x1f32313c76707c5 0x154231fc851069e 0x85a33cc3df0052 0x2aaa33dc9dd185e))) (q (q (w 0x164c1db46e78b62 0x168c00180250b8a 0x1ba60018b788b27 0x1d9e049886d1851) (w 0x19e633c80210aa1 0x10f43ee84bb0f2d 0x1d9e3b387838c9a 0x13ea3fdc0211305)) (q (w 0x20d2412c8211b2a 0xa943cb83f31c42 0x6bc11e8a8d105e 0x134c3c180930c9e) (w 0x2af442047678ece 0x21143d9830b108a 0x81c21085488f07 0x37c44a5862110b6)))) (q (q (q (w 0x1b8c18586230e1a 0xf0402b87610c9a 0x1ec421e883919da 0x1526685843d0f06) (w 0x212c3da830b0b71 0x10f46858549109e 0x212c07e87b48a93 0x12c425e40fd909e)) (q (w 0x1ac2f380391982 0xc2c38686650c42 0x15c3b08767011a 0x193437180fd0a92) (w 0x1ae41c87b1087a 0x119c22f830d19c9 0x209a186c7af0f72 0x20e418684690616))) (q (q (w 0x25c21e80fd00d6 0x15c3a3864d0dc6 0x1f743b3854909ae 0x15c4fd406b9b2a) (w 0x10f43d885a31a16 0x157c13e832a81fb 0xedc4628217134a 0x2fc00f83cb02e2)) (q (w 0x1b5c63483e513ba 0x1d9c046800309a6 0x3f441c401f8b46 0x365427c806b003e) (w 0x19ec6178b1a803f 0xc407b82e7054a 0x2341f2802b18d2 0x7c01a87670b46))))) (q (q (q (q (w 0x235c584804c8057 0xac26981770dae 0x7c018808d0006 0xf44053402b8ece) (w 0x10c4493404d82ee 0x4845ac802d1622 0x29c05082830392 0x234018804d01ee)) (q (w 0x21542bf406b80ca 0x198c377874307de 0x33941e1820b030e 0x326c20985a10c7e) (w 0x1534450855f06e2 0xdfc6c088390a3a 0xa0c0de81c9005a 0x15c3a380f70fba))) (q (q (w 0x11e4163898102d2 0x10f4120835f0cf2 0x365432686e30006 0xac026803500d6) (w 0x1943b3808d0062 0x8346c040a1803e 0x13401a86790142 0x1ac0b4808d0062)) (q (w 0x28600f87670056 0x13401a842f0cf1 0xcc2026c08d0062 0x284051804d041e) (w 0xac0358169118a 0x7c3b3808d0062 0x20942b08a22803f 0x208417780d907be)))) (q (q (q (w 0x23400f81b50712 0x35dc174401f8ece 0x6bc2d889c90ef6 0x7e3b3808d003e) (w 0x318c0c785690a39 0x13e40188819011a 0xc47288ab1b2a 0xae07b82eb054a)) (q (w 0x1b02026c0350925 0x63c198814102d2 0xc417582a50056 0x234001800501ee) (w 0xae00f88190ece 0x16741db88fb1589 0x16a42d18e5b07be 0x1d9c04680030c9e))) (q (q (w 0x183400e8d9510da 0x1ae00f88191486 0x14741db83a71b01 0x2b0c1ef8e5b0b16) (w 0x7427c808d0006 0x396c3028cd88143 0x164c269807081fb 0x28407e89a5185e)) (q (w 0x1ac00e84f9011a 0x290c4368d99054a 0x1d9c0328d950c1a 0xae015801f1032) (w 0x7c01581b50c19 0xac0d7860c8057 0x32a40c7401f803e 0x24c0d78003003e)))))))) (q (q (q (q (q (q (w 0x199c417402b8b62 0x12d2035ccc912a2 0x464035882f07e6 0x2f8c1ef40a1903e) (w 0x61437f80a1086a 0x1d244e4886d1b7a 0x19401581d104d6 0x7c6548005087a)) (q (w 0x6bc11e82410006 0xba2015c5b10126 0x2860d7802b166a 0x158423988211471) (w 0x62c0498bdd07be 0x56207ec1af10da 0x19407e83830986 0x1bfc17482cd059e))) (q (q (w 0x24c0d785b11342 0x3f600f80030056 0x2dfc54e87c71425 0x28407e806b105e) (w 0x36411e8241087a 0x7c174828d05de 0x113404981af0b62 0xac17482a9059e)) (q (w 0x6bc6ff81af000a 0x2861e480248057 0x1ff407ec2891075 0x23405481808233) (w 0x1932054c2411386 0x3f43c881218976 0x5662e28241185e 0x6ac0da802b0099)))) (q (q (q (w 0x257408c404d9bfe 0x4620c0c01f087a 0x2c240b4813f0152 0x7c21e80650302) (w 0x18b41e683c90fba 0x74011836b1a02 0x336416783050cf2 0x3dc17581b50b46)) (q (w 0x7c6ff81ab009a 0x19e41db802b006a 0xc01a804d0b52 0x371c380404d8056) (w 0x18b43748d008153 0x211a08ccd430b52 0x4fe3ff88410eee 0x1ba424d8d0118d9))) (q (q (w 0x1342d48d430232 0x175459d88048233 0x19344a586e3049e 0x300470d89ec8303) (w 0x93c07e420f980a 0x223438f885e842f 0xfbc377427d842e 0x33b4251834d030e)) (q (w 0x284c26283e90602 0x9f440287ab1016 0xa346288181027e 0x6f40d582e91a32) (w 0x168c27b81190316 0x10f403285a90b5a 0x13401587dd003e 0x60600f87fc8233))))) (q (q (q (q (w 0x1ddc13ec7510e29 0xfbc2208417049e 0xda2141c3e919da 0x119454d89bd1242) (w 0x184c40f845b16fe 0x1c43408da885cf 0xc6c0c783690a66 0xb3c67381d703ba)) (q (w 0x6ac00e8cd9044e 0x1e5c06c82ef0322 0x33b41f982830942 0x1934357871105ce) (w 0x13141278d43151a 0x41c33588350eee 0x20bc3ee881f00ca 0x134015801f087a))) (q (q (w 0x1ee2038c1810232 0x1b8c2628479041e 0x14d420d41198c9a 0x2b242ee86be841f) (w 0x126a141c1b50006 0xe242d6804d188e 0xb9e141841b0a72 0xbb415480d502b9)) (q (w 0x122c141801f0dfe 0x1944a3817d0142 0x383c3128e1f000a 0x279c2d68025079a) (w 0xe240da82c305ce 0x2864b780210836 0x38046a189610935 0x106c29c80a109a6)))) (q (q (q (w 0x6d416180030506 0x176431540a18712 0x28441081b505d2 0x108c06c899c8143) (w 0xb0e30982c502c6 0xb0c6df8af51075 0xf0c2bf87410dda 0x2cf42dd83390ada)) (q (w 0x1b8c3a389910302 0x1b7c4a582c70cd6 0x1314083864d00ae 0x15342768539049e) (w 0xac3ee882109f6 0x10f40da80a1009a 0x20d420d851f0506 0x387c0be4181841e))) (q (q (w 0x2a042708c030866 0x2dbc707837113ce 0x28427d818109a6 0xe2420d88210a72) (w 0xf2426340a180ca 0x154427484e102da 0x343459c88ad1742 0x387c24a8a6b19ce)) (q (w 0x134c050800501ee 0x257451a87dc82fb 0x14f425e84af00f2 0xf241b883b7098e) (w 0x134c001862d09c2 0x2b643b580a88303 0x2e641e6815d12a2 0x352c0c0849113ce)))))) (q (q (q (q (q (w 0x10f437f80a1051a 0x19e4002817d01aa 0x12f468940a989a6 0x844a741818142) (w 0x17fc2fd80a90302 0x2a600285fd081a 0x2842488a670edd 0x18ac002840d0152)) (q (w 0x122c31541818152 0x2032054c0a90302 0x1c043358ad91cfa 0x2cfc07e4181820e) (w 0x20d468c824f0316 0x1f74050843d0b46 0x122c716863c836b 0x21a42e28a670ada))) (q (q (w 0x2cf408c82410da2 0x41c335800b067a 0x2b1a107c64d0dc6 0x18c24889e71732) (w 0x2e6456242838dae 0x1f22161c49113ce 0x9416184e10972 0x20ec14181190676)) (q (w 0x2c083866b041e 0x10f440f80a109a6 0x4666a587dd02fa 0x6ac521888906d1) (w 0x28408c85a3036a 0x602054c0a91a96 0x5f426980a91b8e 0x21e2054cd4b0fba)))) (q (q (q (w 0x7c05481198902 0x25140ac40a98232 0x17f453b806a8233 0x904109837102aa) (w 0x53c6b68c7d030a 0x19408c83af0b0e 0xc002843d0b46 0x2a4026802b0fba)) (q (w 0x2a34154801f0dfe 0x4642c88a708233 0x46654682a9031e 0x1c7c335821f03e1) (w 0x1ff441d80fd020e 0xaec26186e101fb 0x10f40d581191672 0xac3ee801f000a))) (q (q (w 0x2a3414680a9009a 0x21b46a183df13c6 0x2ce422680fc829f 0x1f7400f8005087a) (w 0xa34054804d0056 0x57c035402b951a 0x17f41e58241097e 0x2f8c22d81d51b7a)) (q (w 0x2d5c29f88fd0a82 0x355408c8189170a 0x53c177801b0056 0x1944368d4307be) (w 0x134002843d003e 0x1ff2015c9e30152 0xbb40ab828d068a 0xac452b86ff01aa))))) (q (q (q (w 0xf345dc84f714c2 0x8c0c28b6f0796 0x122424289eb00f2 0x25dc451802508f6) (w 0x3fc1c389e5084a 0x1401584d510f2 0x168c05480a100ca 0xbbc4d582ea8047)) (q (w 0x8c05080ff13ca 0x3fc35f402b80e2 0x284015801f1b2a 0x3862011c0230152) (w 0xc415402b8b62 0x1ae07f89e4809b 0x13e0018091009d 0x18da038c18b13b5))) (q (q (w 0x1bc42f886cb083a 0x1dc436c83591562 0x1d1c2dd852b00ae 0x1b8c74640a180ae) (w 0x1e52054c7130e16 0x35618183090c36 0x77446788a90e49 0x37741c584f281fb)) (w 0x92c32d81870d2e 0x7746f080fd048e 0xafc057832481fb 0x233)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,2454424128106622600863722479165454),(15,117660295028871),(17,16711606407),(18,130856783528071),(21,100617126535303),(23,8781690632659957113030),(26,123160269013145),(28,1139531660124684344),(30,6288141257870824840332470433357874),(32,76171477229690779526430770),(38,1053944579668435079),(39,1035930730847658123),(40,1121528812796190873),(43,413),(44,702645112874147868),(45,11437373171306787553299),(49,139104932995288),(50,1581239),(51,13651644520637265666098),(53,118211594346631),(54,7969808679346547925142),(55,8892321548159524642955),(56,1080969475833340048),(59,1116998272919207993),(67,74962256289212361784475745),(69,1004398935513636999),(76,9150639005139001606187),(77,1139534413333717165),(79,1094498968627798197),(80,2535600816102105108162437013962792),(84,103670001262959567227592760),(85,71939609680768612852687014),(92,134700644655253),(93,134702188167317),(95,74961702850856956573515928),(96,12550594707),(100,8302034750494813167761),(101,122059079401518),(102,65289927079803932852248712),(105,8195004712551940384014168370872360),(106,517290344743233387603466977292448157933625),(116,199018786078797),(118,108205613039446760975294534),(124,999917328266371207),(126,492779048193943260610686693061475468435474),(130,117659959230615),(131,428),(133,1094492921246458006),(134,71939720181063231424790694),(135,139104530112669),(136,8634112156672665083962),(139,544997681681326127),(140,264937304471338132182751461399),(141,1062978719843836079),(142,1099011914909606109),(143,481917599077490714),(144,4362461201),(145,9335169526511544410281),(146,534850550383464911527149207686),(156,133602945179798),(159,76171182081785596146622511),(163,9150548933144977547322),(164,1013430876128936089),(165,72846377850447738093035690),(166,9334966834837874622625),(168,121508115734677),(169,8154168030943002083464),(173,990894733097410699),(177,19193348118),(178,19193348110),(179,19193315342),(181,8966135550998654369945),(195,222104838832168),(202,129207515619467),(210,1094477526070583465),(211,96768768680071),(214,9335174031211019157697),(224,1950094376000937998),(229,34456378341592113233592343),(233,10552672619533012271118),(240,18438258805648117498970122),(246,8634112154473641828406),(247,626446022704158281875865084041),(248,157245129293838),(252,626472622208528154501192302766),(264,569520126145240954462455267481),(267,1134969232866893871),(268,91277847448039477437923375),(274,15053083657681976754216),(290,76171255940843675956478008),(302,33851841631294956146851856),(314,139104932995265),(318,307037240367475665844960714800),(320,1826902),(323,1040455770481967273),(324,68723839295536),(336,1950127362490720304),(337,34456525915544701768908806),(339,100617461899411),(342,1099011912292016284),(343,100609340956698),(344,16308986039),(362,59822521210098784730594229708680224808),(376,16175169768),(391,4612231007314788229180),(392,35737886384145),(393,106394622792065170369339409),(400,6368939076971017257972522568499240),(402,32340979549721143571333138),(403,563013732679901276),(409,157233317101585),(410,842273747645841542),(416,4611951761045328355370),(417,14020088509751536082989),(419,37782510950181813489213480),(421,5792971277609987088524),(424,9150593984536695742522),(425,37478951172067865624117276),(434,16174817425),(435,128656485195914),(442,13208337187768711700553),(444,14905446625006609326090),(446,1071983719471456422),(448,136904298463389),(449,8892402596457726746766),(453,463901001343385614),(455,1013431976445845649),(464,1121528813870022824),(467,139101979648157),(468,73450914353572713774268550),(470,22146539530),(473,1089999768120098866),(477,9335174031209743958220),(478,1630361895557636173),(482,139103321694361),(488,123706937647249),(489,71334740847995742441414796),(490,36574175493948579860832281),(493,9298240005718076661856),(494,123160135016604),(495,13557612686),(496,1171478),(499,1085489569544585358),(502,129205167063215),(511,34759827421229969580310534),(513,103375628089503363965288518),(515,14316114619604186660881),(529,921139219441970303187357696050),(538,54407565547911714012545164),(540,1540331134025130054),(542,1499200),(543,1540279456911474758),(544,1540279456911474710),(545,1540279456911376406),(546,1932092074401251350),(547,1071976022755926158),(548,8855301932278463569979),(554,968382781602865235),(566,1837521980254421017),(567,193520556802136),(569,1121515066753458342),(570,50780788071051228687237254),(571,7416311777693990502540),(572,4362567728),(573,136903762043084),(574,1612416773058781282),(575,123709487841433),(579,119311441690777),(582,1139539913442271385),(590,5111781311226268831380319266767016),(591,503677389707852678174544659028867109503046),(594,1053945129088696492),(596,4427691511730084937772),(597,1139544862251368625),(599,136904298438801),(601,123709890822301),(603,1058469622054576331),(605,238048629874705),(609,9187577550176570228888),(610,62126769537071),(612,8486322008206566809616),(613,9150666051479267893398),(614,136904768585881),(615,396364600662482970),(621,1094477525533655194),(622,139104932954226),(625,1013431976714305625),(627,33853944816850376856051752),(629,1013430876934185105),(639,67103352950441142543343768),(646,1094477525533565062),(647,9298167937122211668057),(648,73148646198845036336513074),(649,1040456322049695886),(650,1818670),(651,8117382642381584810124),(662,62476251402708055010567876863376916520),(664,108207753258106314390290470),(667,76473524293741836055969961),(669,134706416476306),(673,9187527997933735002286),(674,972895727079022663),(679,1013431426622947485),(689,13557612559),(690,9150621010532305518689),(691,8781708637711677890730),(697,8855473083357954695207),(702,33853944816841031007174696),(705,102815746982023),(708,136905507012789),(709,9335124487216131694765),(710,9150404801458388541468),(714,420),(715,66524816007216),(717,9187577558970112794774),(732,544997683224911928),(735,180238),(737,8892402629447102603444),(752,216198623187353614),(761,73148646198845033249505318),(763,931043344219167655751412285492),(764,1121528812057993369),(772,1121531011081502901),(773,1139547061408899245),(774,136901748514982),(775,292764215570276366),(776,9298276039463032750258),(780,68723839205405),(787,5111781311226268831380322354004110),(792,136905439731858),(794,1441218405574451217),(799,9298194926832661831741),(804,252231819058135054),(806,432),(809,213856219643910),(810,12953428139),(811,216055242899462),(812,218254266155014),(813,213308745809960),(814,34456636623030742931537938),(815,222652312666118),(816,224851335921670),(817,224853617901608),(819,3579082729848245289008),(820,1914056233065988110),(821,3514655),(822,3547451),(823,28110587807869520008265734),(825,1697181528371671154694),(826,1085468127255666827),(827,563016481593032760),(830,8781708621217057087630),(831,9150404794861318774800),(832,139104933011676),(833,3383583),(837,1121529912374952103),(838,3547423),(839,216057524879400),(840,589330187723265483283046154375),(841,220455571390504),(842,216059672625224),(843,3187043),(844,1004405532986228875),(845,157234122432534),(848,3186987),(851,136905372328105),(852,8634112159971199967296),(853,16040878255),(854,30790016974870),(855,3547439),(857,130856380981383),(858,3186995),(861,17833685210871661313736710),(862,544983387359035417),(863,133055336595591),(865,3547447),(866,702640709861343247),(867,36269877760486248263516184),(868,16175169712),(870,37783396497502685851615297),(871,136903694131305),(873,563016481593065532),(874,12215058455),(877,37783101309056310873382959),(879,416),(880,139102986346675),(881,3547457),(882,424),(883,1053964372287209647),(885,218258695880776),(887,222656742391880),(888,224306009833544),(889,3285329),(892,32438948806682),(893,108203104088588605979025455),(896,213014),(897,11584848044703789326362),(899,3187027),(903,3449175),(904,3514711),(907,157236001693722),(908,8191318249010743337099),(910,931005871798895159290219675704),(911,562985691509047338),(913,48384350666807),(916,1089973926376087722),(917,517972787932479526),(918,3449191),(919,139104932864213),(920,63779392733266),(924,35737819283481),(925,3416427),(926,16624574910307145563291670),(930,1824024375511933004),(932,1089973376687399081),(933,842273747377684630),(934,3481963),(935,102816619577490),(937,544999334170386520),(938,3449203),(939,1013431976446238923),(943,74962293218733705410248872),(945,157233853972505),(946,68727262249052),(948,596759038323855116184355176624),(949,32989308665882),(950,481918149437308975),(953,5132043908045233873884326300795022),(954,8855504605810728960144),(955,563012080190840879),(956,26391433527334),(957,8781492448434943303822),(958,8486506687687394705542),(959,463901001410535438),(960,32989308600346),(962,7627097208897392872371151748735037),(963,37481165033591828967596120),(966,4868367632042067904141228552339510),(976,113643491678320666228826199),(980,15772401710),(989,133605830647955),(997,9664061462),(1001,544997684231733304),(1005,1360149213027319825),(1007,1585333595798208599),(1008,157242646298646),(1009,1139544862251368629),(1012,117659959230487),(1021,130856783110279),(1027,589330187723301519778324537516),(1030,157239826833430),(1041,8633913992245169700999),(1046,1585335794821431325),(1057,66527433523256),(1062,68725987016733),(1072,1085489569477042311),(1073,72544183090809514660061227),(1075,2629919),(1077,48384350666774),(1079,71939572589096243238879400),(1080,1058470169796796572),(1081,157233317068817),(1082,66496823744058005491163275),(1083,4868332954607587000011497868017678),(1084,118761685704839),(1085,12550815771),(1086,3449209),(1087,3088705),(1088,13872496542763753201752),(1089,130856313733262),(1090,4464580488031405129753),(1091,118761685926038),(1093,1058470720290775182),(1094,8855491099955487432747),(1095,157234122432526),(1096,3099395317540793450536),(1097,3481959),(1098,216198623455789070),(1099,216198623455789073),(1100,117657945956491),(1102,8634112177563386011744),(1103,1269782),(1104,129207516110990),(1105,130856313299079),(1106,37480722275684918531293224),(1107,1058448728514674830),(1108,11142297321521979711530),(1110,1139547611231699154),(1111,100617059246215),(1112,11142090152090762821673),(1113,999910181239644299),(1114,133603213631658),(1115,1441214007528063023),(1116,127008090284182),(1117,1121528814339891369),(1118,6125540257300004097690147737665578),(1119,616566683599807453082953302169),(1120,12483526678),(1121,1080963428250927248),(1122,10470252679),(1123,100617260548135),(1124,864770300876431424),(1125,127005405601927),(1126,381),(1128,1094477525801844870),(1129,13355499606),(1130,11437526296992653131814),(1131,123709957578905),(1132,321),(1133,11806479219254303776797),(1134,1288082823433101326),(1135,139104596893867),(1136,4611978784841981575194),(1137,1071952929991475346),(1139,9150638968851158327395),(1140,517946396431958042),(1141,1044962122311000233),(1142,1139547611231568050),(1143,1121515067021893786),(1144,2892097),(1145,3449143),(1146,3416379),(1147,1139547611097555148),(1148,102814874558598),(1149,999920626599944334),(1150,136905574195369),(1151,139103322218696),(1152,3481903),(1153,3383607),(1154,2398324453952576495638),(1155,1292581477406097430),(1156,139104530211029),(1157,13651712129607257571410),(1158,1058470169796796589),(1159,14315231909132372639788),(1160,9335065933273478963345),(1161,1040432131183337622),(1162,9150593984536427307062),(1163,3416445),(1164,9150593972441799458873),(1165,8301854576272678551606),(1166,8486502173637977514081),(1167,213310893555784),(1168,139104933011672),(1169,106115422896301),(1170,11437499272096353927190),(1172,842269349062525062),(1173,1818799),(1174,16174817455),(1175,1139547611231699122),(1176,1094504467595583658),(1177,1949921),(1178,4362567736),(1179,15503909006),(1180,1071978771534913678),(1181,1139547611231748312),(1182,1139543212849471664),(1183,1085494517078286505),(1184,819734300642893839),(1185,15101075609),(1188,396364600662237198),(1189,4362534960),(1190,1040432130981970062),(1192,1135009371148263485),(1193,132503701938349),(1194,8486340029205837258813),(1195,36574175471421784959795225),(1196,13208413754460270542886),(1197,1053954476279447690),(1199,157231907741707),(1201,563013732679901244),(1202,62126769504303),(1203,102816619372691),(1204,132506050969735),(1205,3481969),(1206,63779392602162),(1208,132507124498537),(1209,64080595431817482507239564),(1210,16174678125),(1211,130856313274503),(1212,9664602209),(1213,16107307105),(1214,126456051392551),(1215,12549775403),(1216,1080969475833340078),(1218,19194404886),(1219,1071952929722081295),(1220,819750799357165583),(1221,19194372110),(1222,1918659564040838266886),(1223,32340684347767820887670790),(1224,3416435),(1225,67708074123674889355853998),(1226,11142315338119445266446),(1227,4543735174600477716932271952494728),(1228,58830449360938),(1229,9150639008432972570679),(1231,1711502556964683836),(1232,71939720181062681064751242),(1233,117659959230478),(1234,1085496717980688557),(1235,1004408831453962393),(1236,13208332681418425950255),(1238,96723216208178772049739824),(1239,359),(1240,96768768688267),(1242,139103321661585),(1243,34456525915544702910005271),(1244,34458555115943455212625958),(1245,132507124957233),(1247,1139531664017686696),(1248,127005338452103),(1249,1080943079768596527),(1250,14020088508102268911676),(1251,9150593966942228054066),(1252,8781474434036165386382),(1253,16980541549),(1254,999917878962102422),(1255,123709488177302),(1256,9150422813657874776121),(1257,7084252354570109820987),(1258,1139540460647653546),(1263,589330491578065396123341004968),(1264,1139544310750339253),(1265,1974494),(1268,7084387452663326171179),(1269,121510196502728),(1270,157236001456153),(1271,9003105604190109917365),(1272,1035952721415782575),(1273,463901001410535466),(1274,1837521980254511180),(1276,842272098110210202),(1278,13356005721448725102666),(1279,70730388533078430749868174),(1280,12953297049),(1281,132507123916849),(1282,8892402623949275791520),(1283,563016481593196636),(1284,134702725243050),(1285,213311766036497),(1286,127008023134358),(1287,12953395345),(1288,1139541563380875469),(1290,1071978771937697934),(1292,136905574064343),(1293,9298212957725321977899),(1294,1121515068162900149),(1295,34456525938062699905761286),(1296,136904701649097),(1297,12550750230),(1298,100616656593031),(1299,1925342),(1300,6287829244992428595538186706436102),(1301,1013431976445812881),(1302,9150449853955188408377),(1303,9150666030035837517881),(1304,11142342363015744405542),(1305,11806479223652350386231),(1306,35737349513230),(1307,123709958094937),(1309,921065172587917929112461074484),(1310,8781686129060195418312),(1311,1441187618846343197),(1312,14905261979072161218600),(1314,129207784300683),(1315,1099011914909532372),(1316,1925335),(1317,11807033168605540212791),(1318,13208413754460270772294),(1319,136905573966035),(1320,14161469587),(1321,1139543212647940241),(1322,136904701575337),(1324,1396163716999209010),(1325,139104396075177),(1326,1058448728514699406),(1327,100615582834826),(1330,1058472371169181901),(1332,14966702233),(1334,86747326887357031236419598),(1335,1121529911972389045),(1336,139104933011692),(1338,16175161566),(1340,136905573965977),(1341,136343804387383),(1342,122060220522631),(1343,792356587398761429513231892527),(1345,15101296856),(1346,720662261773983880),(1347,127008090284242),(1348,1237006),(1349,11806425149669825175577),(1351,15101264032),(1352,1237135),(1353,9335169526511208865992),(1354,36573880323514957748928556),(1355,1058470170803527855),(1356,53330676514872),(1359,824258249356419210),(1360,1414166021082071069),(1361,76473708761184222754480328),(1362,133605831123122),(1363,16175128798),(1364,1139540463130845340),(1366,1892574),(1367,9298244509317570568334),(1368,1842040971433844776),(1369,109416568325161524142620687),(1370,8892402627797499715784),(1371,1013431976714281105),(1372,1013431975707648145),(1373,1121529913650462901),(1375,72846562344876531941646392),(1376,2454453832017956928785391987032082),(1377,9187564047073665196177),(1378,139102986543307),(1381,1612416770911297606),(1383,111063963197575),(1384,1892577),(1385,32038452901873012317683722),(1386,74962256289195864613126192),(1387,102815746982031),(1388,12483526683),(1389,1581105),(1390,481918149437284378),(1392,123709823844567),(1393,111610229284998),(1394,37783101318056363772248104),(1395,139104932790485),(1398,558497486655258652),(1399,9150422813660022513722),(1400,1080943082922696719),(1401,139103053611165),(1403,37480832969660159670714408),(1405,8929224049554385174726),(1408,1139544311555875029),(1409,8191327264457341984921),(1411,128657693171867),(1413,837748699420811279),(1416,1117015867454570701),(1419,1013431976714576029),(1424,133603213631654),(1425,32038452888361113923944458),(1426,71939646596776408078729384),(1428,1540294300318351379),(1429,132506923581645),(1431,136904701657289),(1432,136903761952921),(1435,136905372664009),(1436,1103514962096447634),(1437,1441220604597854264),(1438,1441220604597854256),(1440,139103993299117),(1441,139104932823221),(1442,9298275989428407902297),(1443,1089973926376145066),(1447,1612416766616059942),(1448,108208048433055081739894822),(1451,136905372663977),(1456,136905506881717),(1457,16980541533),(1459,1121529911972421813),(1460,1441220608355999797),(1462,8966153550553756868782),(1463,129207516111046),(1465,8633995071330502918279),(1466,9187564044322335940742),(1467,1139547609419579592),(1470,127008492945623),(1474,136905372278929),(1476,1842034374364004401),(1477,13208413748962376736809),(1478,157236001693710),(1479,6368958884011645846577117779017768),(1482,7707625170669437038695704552898632),(1483,130856783495183),(1484,121510599155912),(1489,1121529913046393045),(1490,9298244511517399384267),(1491,1121528813870309581),(1492,136905372786904),(1494,130857588941001),(1495,1094477525197996179),(1497,133603213394067),(1503,132506923409578),(1506,76473708765688922161709228),(1512,139104932790453),(1514,139104530170037),(1518,96218677297287),(1522,34155733450805529318686769),(1524,1080987068085485585),(1525,32038674276311596202786826),(1528,15975704609030874193934),(1531,1058448728716075162),(1532,1071953480081825807),(1533,1080963975791517750),(1534,1139543762806513837),(1535,14020966716625669070901),(1536,1747432393037717551),(1538,1441187618846318617),(1539,1819489987075645487),(1540,106114214764689),(1541,133605831155925),(1542,129205167055002),(1544,119311374639250),(1545,8486322025257252274310),(1548,133603213615274),(1549,1013431972486389905),(1550,127005875372207),(1553,1121529913046163637),(1555,12550750355),(1556,122059079671950),(1557,118211057164423),(1561,1085498367919120557),(1563,1004403334030155942),(1564,98416425255046),(1567,127005875363990),(1572,31131758528153741401669642),(1574,1139544861177446556),(1577,164380478373928),(1581,11437499272096421175334),(1583,16174817453),(1584,13872514559911175979064),(1585,130304208887976),(1587,8486511180284925698087),(1588,1085489569477017735),(1593,128650578813027),(1595,1053939631262097546),(1598,136905372827849),(1599,1139547611231772903),(1603,1540279456911474743),(1606,1080966175620202523),(1608,91276150149420264703877134),(1610,55012618834602977764950150),(1612,1071959527463968941),(1613,1139547061408858292),(1614,132506990272685),(1619,121510397894802),(1621,139104395583661),(1622,1139539913509036205),(1624,136349643186265),(1625,16175136944),(1631,102816216883354),(1632,1139544862251368620),(1633,76473561182699992212930731),(1636,138553498763357),(1637,134156727574675),(1640,1071953480082710663),(1641,1004399485672153223),(1643,1085496717980590253),(1644,1121530463741853863),(1645,76171514204273412018700455),(1646,1103484724587069579),(1647,1067475718978773158),(1649,13577348635934797389872),(1654,6510313560),(1655,1121528814339752105),(1657,139104597450987),(1658,1974497),(1661,13355929156955920621615),(1662,9187573052624927580329),(1667,9150404799260976144438),(1669,1117015867252736089),(1674,12953444525),(1677,15772401839),(1680,1071984816164249742),(1681,8781704143458033320074),(1683,132504104632497),(1687,3506273),(1688,16175055023),(1692,13208386729564038815782),(1693,130305752514731),(1696,132506990280879),(1699,9298276032309361516649),(1701,1843375),(1702,1761455),(1703,14462490573459618586630),(1704,122057535971463),(1705,1121523862846480534),(1708,9150639029324163661929),(1714,132502896615595),(1717,118209782366361),(1720,15101075601),(1721,15101296800),(1724,1135041812513841332),(1726,9150404784419448447030),(1728,111612980969628),(1729,9150548930945954291766),(1732,13872496542763753201720),(1734,224852074258438),(1735,12953264273),(1739,842273747176325270),(1748,76171182144862937689759914),(1749,16322417233370934451429382),(1751,127005875388591),(1755,11437499272096421175318),(1756,100617059377302),(1757,102816082665619),(1758,139104933011688),(1762,8633913996085943459883),(1764,9150620988537844391975),(1765,1396163716999208998),(1766,6125438744705404038538038238920710),(1767,1139544311555645621),(1768,1441214007528095791),(1771,1819518574713471015),(1773,79169199677487),(1774,222654258888719),(1783,1824026575072108616),(1786,297140974715081595626671513649),(1787,747805852612901954708832616486),(1789,98967926202513),(1790,1837537373954220104),(1792,127005875183751),(1793,837770148085809267),(1796,102816485163155),(1797,7708226811039945284971416212938800),(1800,1914089222441812010),(1803,71939720181062681064718471),(1805,213858971246598),(1806,136905574195431),(1807,136905574064281),(1808,132503232192687),(1809,9664061455),(1810,14362787863),(1812,1085498367852011693),(1813,136904298406033),(1815,1094498968627724434),(1817,213858702778378),(1818,891425031574052344718489354278),(1820,1085498366912831664),(1821,132506721984657),(1822,2029376059480614297610),(1823,767614100285683728870908674075),(1824,2176950012070290743302),(1825,1121520017172856989),(1826,139104396075184),(1827,61479310120983581885907971940762877992),(1829,11142702671877191884842),(1830,136905574113449),(1831,950361788171845811),(1833,1918673077040220094479),(1835,1071985917487882413),(1838,824242854582894726),(1840,139104933011613),(1841,1139547611030438069),(1847,13288718411),(1848,139104396075057),(1849,492749472607348385689250130003689879191592),(1851,1010267275345448851108805279782),(1852,7261399777570449922909246547361830),(1855,2398310943704054120463),(1859,1013431976714248337),(1863,157242377756759),(1864,136345952133207),(1865,11806461178466844139537),(1868,102816082534539),(1869,102816485367922),(1871,235851083079706),(1874,9335174031210079502548),(1875,9150233632238566301712),(1877,12214525975),(1878,13557153863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38ba0a7c517056d 0x1d7451d41558552 0x1f470d41599712 0x32203ec16702c6) (w 0x12e46b940c982e2 0x5f66028e4082bf 0x7cc2d58da907d9 0x6164d386508303)) (q (w 0x1c020d5c251112d 0x1d3455941b590f6 0x252a0eac6e50b7e 0x38e2107c249060e) (w 0x5dc7438a8f07a2 0x5341b1421389a6 0x1940f98a97168e 0xade1e188a48507))) (q (q (w 0x229a15dc3731851 0x282215fc0270042 0x134c68d42c383e6 0xb9e2508038858b) (w 0x193c11d83d70ad5 0x258c164893485db 0x33b2182cb891562 0x61c6f786ef08d6)) (q (w 0x18d412983f107d6 0x94e02b86d916d2 0x6be0d781b11239 0xcf433384a31415) (w 0x24d418c86ac860f 0x17040a5430d8e02 0xc2c23480388297 0xcae1b58aa28637)))) (q (q (q (w 0x36bc60e82a91c41 0xa541fe85d6868b 0x1cfc3a086530dd6 0x7142da858115ee) (w 0xe5402380130412 0x1abc69c822d0ef2 0x264437288930c9a 0x13bc4cc83bf0dbe)) (q (w 0xda62f48962852b 0xa221b5c4b909c9 0x6c4306438784b6 0xfae03287e88787) (w 0x3f21a0c1dd0681 0x1d3414c828f052e 0x193437283410d5e 0xa5e26a8a7c81fb))) (q (q (w 0x63c60c86031985 0xd84137826704c2 0x238c11a851284c3 0x156c27c81f30b56) (w 0x33040f98c270506 0x8d613782610c86 0x134c0838e9f0f19 0x8c4117812d0ee6)) (q (w 0xb3c504832f0466 0x9bc133818f046a 0x8be1b08065103e 0x98411781e70e51) (w 0x6ac3cb422f80ca 0x195439441ab906a 0x1fa4380423380ca 0x1954198812d00ca))))) (q (q (q (q (w 0x191c3ba8360846b 0x250c11a42618312 0x99e4c48164846b 0x9be3d183131089) (w 0x3bc17185ad18cd 0x1c6c13787df0fda 0x194343868311e6 0x9bc38b826684df)) (q (w 0x128432887dd00ca 0xcc43238a71025a 0x317c146820d042a 0xd8c0ba892306c2) (w 0x8cc117881f006a 0x1af43d94267846a 0x2112137cced0fda 0x1284685826f19da))) (q (q (w 0x9cc10a826114e2 0x19440f836118be 0xcb41468235045e 0x8ce11982670caa) (w 0x17ec6608c7f0359 0x20ba0d6c2750466 0x116c26f823599da 0xd840e884a10c5a)) (q (w 0x9861b18233031e 0x5ec26142678c0e 0x62c1b083630eea 0x99c321822f04c2) (w 0x75c0d5426184ea 0x1943ee8b43168e 0x19411787e904ea 0x63c1b08279035a)))) (q (q (q (w 0x6ae11982611686 0x98644a897f0c91 0x1e8c26489570f35 0x99e578807f0f12) (w 0x37240cd82ff0f69 0x2b6c13385e104c2 0x179c4e5426180ca 0x21f44b5861d0b76)) (q (w 0x148412886870d12 0x1e3c3f987ef02ce 0x98468389890fea 0x8bc40f87dd0fd2) (w 0x94667a80650356 0x99e0cd8a6d02cd 0x271a128cd7104a1 0xa3437084a119da))) (q (q (w 0x1943f48065036a 0x6d612881ab1a16 0x63c3f58a0f04c1 0x1f743f48233036a) (w 0x19440f81ab045e 0x147c71d8796836b 0x6d43ee819b110a 0x1e8c3cd822f103e)) (q (w 0x9860da81ab06ca 0x2522137c07f04cd 0x9bc427807f001a 0x98404b817f028a) (w 0x6ac68583630fba 0xfac117881f04a2 0x1fc1b28788801b 0x1f7400687b504ce)))))) (q (q (q (q (q (w 0x361f5822f036a 0x340bfc0650fd5 0x2f141678cc0801b 0x157c0a641b5894a) (w 0x6d41b0809d07be 0x152c1cf818f13c2 0x8bc11981ab141e 0x283c0b7854b1552)) (q (w 0x20ba04ec1ab02f6 0x58c341871b08de 0x1284167832f025a 0x2c920a6c6470c86) (w 0x8bc03283310aba 0x342c0a6889f0b4e 0x6ac0c789e1036a 0x274006822f0466))) (q (q (w 0x5ec03287e9141e 0x1fa43e5400d86ca 0x3411780650fba 0x23140db400d86c6) (w 0xd840328a010392 0xd8a04ec00d045e 0x536006822f030a 0x2c4409388c50211)) (q (w 0x16a466085990176 0x42401088fa830b 0x8ac2378c668357 0x1a2434189010e36) (w 0x116c47d807902ca 0x176428c81ab024e 0x191c32184a102a2 0x9043ee8a01030a)))) (q (q (q (w 0x53404e812d134e 0x309c14281cf03a2 0x1945a381ad065a 0x5d41b0822f1186) (w 0x34119836302f2 0x3bc03f8876813b 0x5463f68c670f32 0x262403f8ea7099d)) (q (w 0x15cc1f984c8830b 0x59434489010456 0x1f740328151030a 0xdcc2d683610482) (w 0x207c5a381ad013a 0x534096817900ca 0x8bc1b181751186 0x31da04ec00d06c2))) (q (q (w 0x8bc04e805d0b52 0x275204ec14d06c2 0x16f40c784a50652 0x53404e827b0b3e) (w 0x276117823306c2 0x3bc2d684c90e79 0x3bc5f4414d8f1e 0x1944032814d112e)) (q (w 0xcc40eb82410fba 0x4920a6c32f051a 0x13041ee8109085a 0x33cc2c78c770006) (w 0xb3c15582cd0c86 0x53413d8d27137e 0x269c04e8331065e 0xd841b1817902ea))))) (q (q (q (q (w 0x8bc119800d1402 0x2c2a006c065103e 0x1b1438085bf0266 0x37c3d8409d8b7e) (w 0x5362f28836824b 0xc8a0a8cbfd0949 0x20da0c2c33f0526 0x348431641ab91da)) (q (w 0x6d63088836835b 0x11e20dbcbaf106d 0x73e40288170892 0xc0c1848ae51c15) (w 0x23c01a422f86b2 0x946104857c8467 0xc82130cd5910a5 0x99e0e1829905e6))) (q (q (w 0x2aea137c931106d 0xaa441b427389ea 0x9e62ff883684eb 0x20da13dc603106d) (w 0x178c41b42838bbe 0xaa627a8836850b 0x13ea17fc8d1106d 0x176441b43138b96)) (q (w 0xae62e582b88647 0x20da19fc5cb081d 0x180441b43418bf6 0xe7e202883686b3) (w 0x10421eec409106d 0x102c41b43eb8b96 0xfc62ed883687db 0x20da1fec5fd106d)))) (q (q (q (w 0xacc41b42b5856a 0x101634588368567 0x20da204c5cb09f1 0x242441b440b94de) (w 0x10462e58afa881f 0x20da209cb01106d 0x2e8c41b441b954a 0x10b65238836884b)) (q (w 0x20da217cb61106d 0x308c41b44319816 0x11362e58cda8867 0x20da22fcbb3106d) (w 0x24bc41b44679996 0x11be5b6883688d3 0x20da245c5cb0c15 0x2c8441b4491916a))) (q (q (w 0x126e2e58c9a8927 0x20da258c5cb1789 0x2d9c41b44b59b7a 0x12fe6e78836897b) (w 0x20da261c681106d 0x398441b44c79242 0x1396717883689bf 0x2d1a27accfd106d)) (q (w 0x5ac41b44f98b96 0x9162e5824482d7 0x1d2227dc5cb17f9 0x172c2f945138b96) (w 0x7e62e581f88a2f 0x20da28cc5cb0d7d 0x143441b451d8f76 0x136e26d88368a1b))))))) (q (q (q (q (q (q (w 0x20da295cea5106d 0x24ec41b4533915a 0x15262e58d788a83 0x20da04fc09f106d) (w 0x27bc41b45518b12 0xac615888368abb 0x18c208ec11d106d 0x172c288455f8b96)) (q (w 0x14ee2e5853a8a23 0x20da29bc537106d 0xab441b456997aa 0x6960d28836855b) (w 0x20da087c10f106d 0x55441b43bb8776 0xece2e583b282ab 0x20da1d4c3a9106d))) (q (q (w 0x172c59c410b8216 0xd161a288368ad7 0x20da0a8c5cb02a1 0x9cc41b41398272) (w 0x15fe33f879284e7 0xce418f820106b9 0xbdc17982d70cb6 0x201218fc66d0dc6)) (q (w 0xcec49a44498892 0x161e5a288468b03 0x162622f89290661 0x38422c9c2f91269) (w 0x20ba2ccc6e509de 0x244c712459d9d22 0x148469c45a181b2 0x12a625485ba8b4f)))) (q (q (q (w 0x200c40086fb0fc9 0x172e1f78be48b77 0x108a2eac6fb0fcd 0x175440a45d98eb2) (w 0xa6408f45d59026 0x12cc03981488bb7 0x1e44d14037806e 0x12ce2d483e50293)) (q (w 0x2a141db814907bd 0x2fc1ce83a50966 0x3247218ab9071e 0x2fe0b884d31836) (w 0x1e44c482bb0885 0x1fa408385bf0e22 0x5266c1881f017e 0xaee0b9854f162d))) (q (q (w 0x1e3c6a683110fb1 0x52415d87e700ee 0x134c46b84d3017e 0x4843c741498702) (w 0x5240b987e7017e 0x60205fcd4b0fb2 0x9dc36441498552 0xaee0f489b082e7)) (q (w 0x1d6439b82d50845 0xbcc17b86930cc6 0xe061248e7885ab 0x6242d281e710dd) (w 0x168c63e8ab4873b 0xbc21d2c0630c4a 0xe9432142f18a3e 0xe962c8848b0c8e))))) (q (q (q (q (w 0xbec30f887f06b5 0x5cc18887a28917 0xbc430f41739036 0x179c2ca887d02e6) (w 0x13743218cab0fba 0x5ce62f83a50b22 0x317c0b98a7b101d 0x5ce2c883a509ba)) (q (w 0xbc601a82330705 0x1f4a188c5390a81 0x2f40a6438388c6 0x10dc16880bb01ae) (w 0xfec21087308177 0x35e1cc8374817b 0x1fda168cd21031d 0xd6a1bac7e711c2))) (q (q (w 0x1114083439985f6 0x25444e9881c874b 0x10de46689c487f7 0x11161cc88f10fbd) (w 0x792259c56f0b31 0x116c30e4541840a 0x1646026891c8a9f 0xac207fc0ff0a31)) (q (w 0x2241ef451987d6 0x3641f083de8bbb 0x178603f85be8bbf 0x16c42f1c7cb0fb9) (w 0x36426a85e587ca 0x112c43c80c315c6 0x25943fc45f18bbe 0x22444145f3900a)))) (q (q (q (w 0xf6c1ea45fb8be2 0x2044420883d0f66 0x15945708645108a 0x104429d855f084e) (w 0xf5643c84d500ca 0x21043d9830b12c9 0x1942b288451022 0x18b41f885428a77)) (q (w 0xe3c46045438c56 0xe7c1b885430a76 0x21e426a83d50562 0x16c42d685a30fba) (w 0x3641d883b50bf6 0x177c07d844b0186 0x2e5c2df43d58be2 0x21e41ea80088a77))) (q (q (w 0x342a1eac0c30896 0x165438784411506 0x3640818023103e 0x30c6538c1107f2) (w 0x3dc004410387aa 0x1392081c0c30206 0xf7a172c2e509ee 0xf5444c80350122)) (q (w 0x8fa2a1c10309a6 0xed4030894d05ca 0x134c01a80910a86 0xfac08188990c9e) (w 0x1c62172c0c307aa 0xf54172840d06da 0x1c0a2a1c1030186 0x20cc3fe87c903ba)))))) (q (q (q (q (q (w 0x2b6434288f5101e 0x150c3ee815d0fc2 0x3641da805500be 0x10342158ca700ca) (w 0x30c1ea81030a32 0x57645985e280bf 0x5a4034889f02ad 0x146402f88c102ba)) (q (w 0x329c206842b05ca 0xf54081889901b2 0xfe41d2405f8186 0x5a443a410386e6) (w 0x364081881e82af 0xae202fc05f089e 0xcc419781fb031a 0x57628788648207))) (q (q (w 0xb961fd89510ff1 0xf566e4846318cd 0xfee1b785a912b5 0x841fd84d30ff5) (w 0x4240148003081a 0x241a287c05f0186 0x1043f0882f08c6 0x106c320828d029e)) (q (w 0x158469d814300ea 0x33445ee82bf041a 0x143c3fd80350c56 0x3641fd83df076e) (w 0xc082881f07f2 0x4240108029004e 0xfac6538c1100be 0x30c206842906de)))) (q (q (q (w 0x50e27b809e80eb 0x9c2d182f10ff5 0x30c3fd8108829f 0xf54171420d80be) (w 0x1c443618441122a 0x106c083864d051a 0x16a431587dd09ee 0xbc640f85b10b5a)) (q (w 0x50e00181431c2d 0xb9402084630ccd 0x4ac0b48cc9101e 0x10bc20d828d0dc2) (w 0x37ec13682411116 0xafc41784eb006a 0x10bc2a5851b0286 0x334c0458bdd1bf6))) (q (q (w 0x53c178820d006a 0x10ac214807509d6 0x329c20683eb06da 0xa400d80211822) (w 0x42440f8105004e 0x17c06183f901b2 0xba020ca490053 0x13542d6844f0896)) (q (w 0xbe2d6802e80eb 0x41640681570fc1 0x1f74083866b130a 0x36400181010dce) (w 0x109c215836f0186 0x1354225844f0822 0x50e02f80410052 0x50c1db8acf0011))))) (q (q (q (q (w 0x113c208836f0186 0x10401484d50896 0x1c0409681028287 0x36400480211852) (w 0x113c0a1805f0186 0x40e020802909aa 0x1e41ef80611445 0x3640a181030b7e)) (q (w 0x28a2081c029089e 0x262403f80830992 0xc5401f804f0fba 0x16fc361802f0287) (w 0xbe26a864d0e02 0x112c06c813d02ae 0xc0808029089e 0x53e08180c300be))) (q (q (w 0x1c042df86c30285 0x1846c041438c9a 0x53c017c02f0bba 0x113c081844b01b2) (w 0xba0a7c05f0052 0x3640a7811302b6 0xa4081844f0896 0x30c02f80030202)) (q (w 0x5a423b89ea805f 0x53e04485dd00d2 0x4f41ef80610661 0x2df40a1415787c2) (w 0x55c26083b10bba 0x112c26a80d9005e 0xa42278103073e 0x2034065402f80be)))) (q (q (q (w 0x41c2df866b00f2 0x13543808ad9029e 0x217c50d87da8197 0x44c08a8a84829f) (w 0x16c43ee8105101a 0x4b456c807907ca 0x41c38085bf0cd6 0xbc06584d501b2)) (q (w 0x404014844f01b2 0xbe061805f0006 0x25ca065c0911851 0x2242ee83b100aa) (w 0x36401085e480ab 0xbc227800909aa 0x287a082c0c30052 0x22a417182e1063a))) (q (q (w 0x1b0c02187eb0336 0x193438085bf0d5e 0x28c12088310016 0x35441db87dd079a) (w 0x36400d80211856 0x1d402084d500be 0xa40818105005e 0x6e01780c30012)) (q (w 0x113c26a8a911851 0x1d5c1db402f8052 0x252020c4d507be 0x10401081011456) (w 0x135402f80c3005e 0x6c014844f0896 0x30c0108008805f 0x135401785a907ca)))))))) (q (q (q (q (q (q (q (w 0x272010c029089e 0x5b4213833f0286 0x2df427484e102ee 0xc08087dd01b2) (w 0x6c061805f0042 0x32c01484d50896 0xa426a844f0042 0x8626880348037)) (q (w 0x187c31185e902b9 0xbe2cf85c28053 0x24d423c84211be9 0x6aa020c963086e) (w 0x1c44146844107f2 0x17e07181070d5a 0x22e203ac2d91295 0x11ec04aca870036))) (q (q (w 0x99c59e409d974e 0xd7a051c33d1676 0x2faa061c2fb1ce2 0x120404a40cb8406) (w 0x162c143818e8203 0x16bc0a481f3097e 0x9ac11e41038552 0x44e218842c820b)) (q (w 0x1a341af898702cd 0x14740a041158dc6 0x174029834a8287 0x16bc0d4810480a7) (w 0x32626880c880bb 0x4160b1886706b5 0x175a0a4c25b1295 0x6ea0abc5010a8a)))) (q (q (q (w 0xae20adc8a714ba 0x11ec31641ab8dc2 0x83620983708377 0x63a143c5a31145) (w 0xaa413982ed03d6 0x6244ef42f189ea 0xd045b18cec863b 0x193c499833f905e)) (q (w 0x3a3a1b7c4c708b6 0x10140e88d21186e 0x207c0c4864f0c5a 0xbcc2e543d589aa) (w 0xd1c3f58a9906ba 0x3024047880f1392 0x1f241f789790946 0xf5422d882d19da))) (q (q (w 0xdbc41d81bd0c9e 0x19ac02b871b0db2 0x19bc220408f820e 0x2040418ced06df) (w 0x3844f683ef07d2 0x29a43d881f108ca 0x1c3c40f808f0fba 0x1354083866b0b2a)) (q (w 0x23c269882e811f 0x372c0218a1e811f 0x1b0c38b8b8d05c6 0x26ec48241f18d1a) (w 0x193c3f5897d01c6 0x1ff2071c7b1101e 0x171c120846f0512 0x207c07184b51076))))) (q (q (q (q (w 0x22ec407853f09aa 0x1f74327808f106a 0x264a071c4d3006a 0x7241be83fd09a6) (w 0x13542e38b5711fa 0x20d4071853f0c9e 0x23c41a86a7011e 0x38e03c81ac811f)) (q (w 0x211c42083870ffd 0xcb20d6c8110f32 0x135408943238646 0x205c2cb87f28227) (w 0xfa4050437d90ba 0x1e943d1867f0ade 0x28646483f30f3a 0xf5612c82f706bd))) (q (q (w 0xdcc1c28723103d 0x63c1eb8a5c87c3 0x27c54b890d07d7 0x1b6453f43fb89aa) (w 0x1240b2440580ae 0x301c7198ddd045a 0xb8405782c11802 0x23cc480866b007a)) (q (w 0x1b9408384050b2e 0x1fcc10d85730b2a 0xf61aa8a2f10ba 0x245b7831307d9) (w 0xe142438089011a 0x1ee401088b9126e 0x37c40f8a0d0996 0x1fcc2df8b8d01b2)))) (q (q (q (w 0x196a010c1070cd6 0xb8416e8e330582 0x92401082210102 0x165c47982431386) (w 0x1fcc10d8595080a 0xf41aa8a2f10ba 0x20c11081f08043 0x3bc2df864d1296)) (q (w 0x14041c9861c807b 0x2e642b340898a4e 0x237c1dd84f70746 0x130c08e84b5098e) (w 0x1ff208ec64f0682 0xd7c59d82411932 0xc4e32686e30c9e 0x179c2ba84a70c6d))) (q (q (w 0xbdc179862b1122 0x20cc0ff883b0626 0x9ba189c6df122e 0x85617881eb042a) (w 0x85610a84c70625 0xc4c27b8ae70a55 0x25ea137c80f09aa 0x9bc18e826304ca)) (q (w 0x203c047818f042a 0xdc210ac64f0fd6 0x117410a426f8772 0xd4217881f08c2) (w 0x85626a845b09ae 0xaba178c64f1c51 0x73430643138676 0x4b460641cd8c5a)))))) (q (q (q (q (q (w 0x87c447435f8e2e 0x73c3c0866b070b 0x11243e88805020e 0xd6c0e18b8e839f) (w 0xe8e371866d06ba 0xd2a1ddc7370a5d 0x39fc3bc407380e6 0xd2e3728901132a)) (q (w 0x292206c4ef10a5 0xde1e880a7006e 0x29e002813b0b11 0x24421e8c1210fb9) (w 0x135404f441189a6 0x106e2d5867c813f 0x2aa109c5a30425 0x16ac18e40ab8b5a))) (q (q (w 0x5ae26a816a863b 0x1982213c5b111c5 0x32441ae44298106 0x19ac37186af02ca) (w 0x1e02215c1070c9a 0x28cc42b444b8266 0x21643f888151006 0x11be14d82e2889f)) (q (w 0x1e9223bc32510b1 0x294460844b59586 0x34e2205c42f0816 0x173416f44bf935e) (w 0x196a16fc2fb0c42 0x11e44a5834d0612 0x130602b86d916d2 0x1c020e7cc8d039d)))) (q (q (q (w 0x2c8a265c76b05ae 0x27a440a44d1808a 0x13ae03c8c2889d3 0x8f214ac2950b31) (w 0x16141b8423d9bf6 0x143e32b86f489eb 0x2c0a28cc9711085 0xff4142452789aa)) (q (w 0x114229fc39f0a57 0x260405244518036 0x150e1278a34814b 0x135422b844708b1) (w 0x116600f804c888f 0x7260e481d10a35 0x110a2a2c4890129 0x129c6fe89f50722))) (q (q (w 0x44009872a8abf 0x12402589988023 0x15960e188b08ac3 0x13543d88465103d) (w 0x33b2232c4d3105e 0xce445e42e785ce 0x1c3c16f84408acf 0x1a1c16fc87d11e6)) (q (w 0x10c1e0836e8ae7 0x33b438883910026 0x41c43587010b7e 0x384269836f905e) (w 0x157a232c4650502 0x8d441d882f0cc2 0x1c0422080b50086 0x41c38884430026))))) (q (q (q (q (w 0x102a009c33f0b7e 0x64417040b589aa 0xfac54b4115822a 0x1a6417f832c846b) (w 0xbe402f433f83ce 0xfae23287b080bf 0xd2205c59d0501 0x36475583eb187e)) (q (w 0x1106205828106de 0x1f821afc57306bd 0x387414582cd00a6 0x380c335842703d2) (w 0x3cc61c856b0a26 0x3074306810701b2 0x6c47008c3f1b5e 0x14e22083eb006a))) (q (q (w 0x1ff20f4c8ef13f1 0x13c42e982cd8532 0x179c1f4891f0d2e 0x109e36f89910c56) (w 0x30345d488350fd6 0x1c0409684fd0a9a 0x179c26c876488cb 0x109c41d862b0ade)) (q (w 0x118422e845b17a2 0x64416682e2884f 0x20d4213818f13fe 0x1e432686c30fd6) (w 0xb3626a881f0b7e 0x207c22e846108c9 0xb32213c45b09aa 0x7a441784271752)))) (q (q (q (w 0x13f401a8701025a 0x110422d8a5500a6 0x13540298e2507d6 0x109e712836e859b) (w 0x1354029881f059a 0x36dc1ab826680a7 0x203c077835e84cf 0x203c16f8838859b)) (q (w 0x20ec150871285bf 0x30c41d42a18886 0x20e440786dd1466 0x30e40f80ef05be) (w 0x395a16fc59d103d 0x193c11c823f07ae 0x36a4176423983d6 0x2bcc5a1423f995a))) (q (q (w 0x19b41338b3c86bf 0x3822133c6e30d86 0x3bc492413b8276 0x18ac29e86088883) (w 0x17e4598818f099a 0xa9c0c7446587d6 0x22bc28983eb0012 0x144c0c744f187d6)) (q (w 0x335c52284f08abf 0xfac01a80530812 0x1fac17d8abe89e3 0x167406187ea8ad7) (w 0x13c414084d50ffa 0x13c454f82348187 0x14c2048cd7148a 0x30a278c3eb006a))))))) (q (q (q (q (q (q (w 0x102466b8b2b08ca 0x30e1f5803500a6 0x49c22d82cd0fd5 0xafc00e883901a2) (w 0x56c45384cd0b06 0x46c11a83d70296 0x13c406181f3152e 0xd45958cd70502)) (q (w 0x30e029840907d6 0x46e32781eb047d 0xfac54f82350abd 0xbec2dc414b948a) (w 0x167441c88350fd6 0x46c0a58281101e 0xd402984090186 0x181c16841eb87d6))) (q (q (w 0x116c316862b1076 0x19341b7807904ce 0x1ff43f58e250b7e 0x86c32781eb101e) (w 0x52c140854d09aa 0x14c20480c30236 0x54a0f5c3eb006a 0x56c32288710062)) (q (w 0x62c1988a090516 0x8d40c082ed07ae 0x52c0f581f3152e 0xfac01a80c30236) (w 0x11ca061c0530812 0x242a0a5c62d1596 0x252a0a9c45b0876 0xecc69c82410c2e)))) (q (q (q (w 0x127441c880f1066 0xbbc4df828d0322 0x1654396864f05d6 0x128440f836f01b2) (w 0x144c418840b19da 0x135402983eb006a 0x31cc0a9415b8186 0x264440f845b0296)) (q (w 0x13542ca872d0dbe 0x147c69c88328297 0x3641778d530322 0x63c0ad814b06de) (w 0x135440f85950e5a 0xfac01a85131062 0x20c20a9c0530186 0x12fc419415b80a6))) (q (q (w 0x644659851f0303 0xd41328c9d19be 0x56c0a980c307d6 0x33740044153905e) (w 0x118c41c8b570c56 0xfac3a580f308b6 0x11643a580d906de 0xfac01a84d50502)) (q (w 0x20bc1f5803512a6 0x1a42079c0c302a6 0x1df2013c64f004e 0x18422d840b166e) (w 0xd402980911826 0x54e079800307d6 0x1840a98ead0871 0xd400180911826))))) (q (q (q (q (w 0x1c44079881f07d6 0x18626a8053020e 0x240678a89024d 0x304c0c7803b00f2) (w 0x7f402983eb006a 0x3440c140cf8186 0x9c00e8129024e 0x9c40678823031e)) (q (w 0x102c5ab886f166e 0xfac01a864f08b6 0x1840fe805301e6 0x3aac1b7401d8186) (w 0x3cc26a801d103e 0x9946b28210803b 0xfac01a801d0312 0x7a200ec0f300a6))) (q (q (w 0x41c3358163025a 0x186132839c804f 0xb7c5ab8e25004d 0x116c26a83eb006a) (w 0x74079881f084e 0x52c205401d89aa 0x144c029818f1062 0x33e06183eb006a)) (q (w 0x166c41c85a71065 0xbbc1678191106a 0x33c1b780d905d6 0x144c2ca872d031e) (w 0x207c41883eb006a 0x14c26a80c3003a 0x147c0c88180819f 0x116c16f862d1c06)))) (q (q (q (w 0x14c26a80c31062 0x169a079c0cf031a 0x20d41c187531bae 0x13bc05e80d70dde) (w 0xf042ca872d1066 0xa341d940bd99da 0x20e42cd82eb0bce 0xdbc06c80bd817a)) (q (w 0x20c406781ff01e6 0x741f58035103e 0x33e26a80530186 0x118c41c81cd004d) (w 0x1d2c06c836f08b6 0x1d3a06bc3eb006a 0x259c2f383b3051a 0x116c23188390c56))) (q (q (w 0x2f441840f387d6 0x7fc079836f01b2 0xd4067828101ae 0x30c029801d07d6) (w 0xfa41ff40bd905e 0x11040cf85d70086 0x1fac14c8b8d0e2e 0x19ac41984ef0ffa)) (q (w 0x264432686c3020e 0x20d440f88310dbe 0x14c061801d017a 0x7441a83ef09aa) (w 0x38c013401d905e 0x19ac32780ef171a 0xd416f87eb020e 0x116c26a881f07d6)))))) (q (q (q (q (q (w 0x207c21380bd003a 0x1ff200ec4d5017a 0x9e41d8797070e 0x72029c65f180d) (w 0x1b64051401d89a6 0x1ddc36f88f500ae 0x2f6496801c8147 0x20bc1b0826d12f1)) (q (w 0x134c05e8835003a 0x1c0200ec3eb14d2 0x9d417440bd9c4a 0x2f2061c01d0362) (w 0x9e470e40bd95b2 0x741a240cf803a 0x289433a8e5c81af 0x22071c3eb1b72))) (q (q (w 0xaec0da80f38566 0x32ac13284f7009a 0x74071818f05e2 0x2b6418987c881c7) (w 0x203c26a80bd0ffa 0x16fc15985a0824f 0x13403c80910012 0x7426a823913fe)) (q (w 0x4a61f580350362 0x63c60e826912f5 0xd406180d70252 0xa82061c82f07d6) (w 0x135440f880f0b3a 0x90413d87fd1d5a 0xed40fa89b1050a 0x36400d84f70122)))) (q (q (q (w 0x9d40aa88af0012 0xd400e82a70272 0x8ba048c4d507d6 0x108431983ef0b96) (w 0x1f7c3c387d30592 0x20e42ce88350f42 0x1d1c3b0882f1062 0x15c48b86d90e36)) (q (w 0x38c26a881f0dbe 0xd400e80c30122 0x5aa048c80f07d6 0x99427b82bb01e6) (w 0x8c1f5803505e2 0x7405a808f031e 0xcf4020883281af 0x20ec119841b01c7))) (q (q (w 0x35c41a811d004e 0x63c1f58613006a 0x1ff405a84d5011e 0x203c00e80c30122) (w 0x2463618114804f 0x17602e83d9127d 0x6a447581d10155 0x74154811b031e)) (q (w 0xe4400c866e8157 0x240c2218c8705c2 0x1b6405484a7026e 0xcf45198445020a) (w 0x193c04840a985f6 0x1fbc3c387f48123 0x1f7c1c88aec816b 0x1c4c3908443190e))))) (q (q (q (q (w 0x167417d80a90122 0x1fac71287fd1072 0xfac01a880f105e 0x49c0a284d5103e) (w 0x33c1d04091804e 0x2682054c01d011e 0x1c40b4823300aa 0x18a4284850b021a)) (q (w 0x9e4139848f0226 0x2a4327818d085e 0x1561f58035003a 0xe9c5798b310621) (w 0x30e00e83eb0986 0x211c41f833d0081 0x20ea067c8111082 0x30c407883501c6))) (q (q (w 0x2a402a818f0156 0x23c30983eb006a 0x7409380910ffa 0x2a6267837480ab) (w 0x20ec3cb8653060d 0x20bc4078137026a 0x1df41b9800b0152 0x904138823107be)) (q (w 0xebc2c281d70b8a 0xd7c27b8547177e 0x125c59881130c52 0x193c217827908b6) (w 0x135440f83eb006a 0x2a63fe801d011e 0x9941088c631865 0x2ae1f580350c9e)))) (q (q (q (w 0x30e00e84d50239 0x33c0d682630639 0x33e1f58035003a 0x33c71282150025) (w 0x2a40c780ab0186 0x184c04787fd00aa 0xfac09380270122 0x4e00e84d5103e)) (q (w 0x13541f58a010179 0x33ca009c01300ca 0x6c4249402784f6 0x15743224055803a) (w 0x24600e84d504f6 0x9944e08ad71929 0x154048818f03ce 0x1674676405d80ba))) (q (q (w 0x2ae66480a9903e 0xd4009805d09aa 0x244055405d87d6 0x11d2048c01309aa) (w 0x1dec25580b90306 0x2b5c11d84db0212 0x63c0f389c1184e 0x15408184d50c9e)) (q (w 0xfac01a801d0026 0x193c119823c8173 0x25ea05ec3eb006a 0xd40d480bd00ba) (w 0x2aa05ec09107d6 0x17404880bd0172 0x118c2b5405d89aa 0x6cc28d85c11072))))))))) (q (q (q (q (q (q (q (q (w 0x203c28683891196 0x4c02a881f0c9e 0xd400e805d09aa 0xd9c1ef405587d6) (w 0x24c0d9851b0a96 0x62c74c850d0712 0x2ae00e81030c9e 0x2e60f389c10a19)) (q (w 0x2ae055801d031e 0x193c1c481c9034d 0x17402a80ab0a1a 0x4c1f58035003a) (w 0x9e42338c1080ab 0x4c26a84bd085e 0x18a202ec055003a 0x270419f850b0646))) (q (q (w 0x74047818f03ce 0x1541f5803500ba 0x14740db40ab8026 0xec4cb40bd803a) (w 0x63c0f380bd0212 0xfac01a801d011e 0x1dea01dc4d50026 0x2ac597803b0466)) (q (w 0x1740c781e71382 0x4c01a83c30c9e 0x7402a808f07d6 0x4ec608842e8077) (w 0x17600e84d5097a 0x63c1f580b90069 0x23c009803b00ba 0x13a01dc01d00aa)))) (q (q (q (w 0x31c00d81411b2e 0x13dc1618bf7050a 0x62c0c6809f1d36 0x742484055803a) (w 0x36ec0a0405d83ce 0x174027886f197e 0x154327818f03ce 0x2e600e81a48157)) (q (w 0x13dc0f98ad714b9 0x117c00440bd8156 0x2e4027826b034e 0x2dcc24c40c3803a) (w 0x2ec0958b110862 0x60c4cb801b0506 0x24049808b0066 0x7400983fb09aa))) (q (q (w 0x2d200dc3eb006a 0x20d431783f9190e 0x6d40a6871109b2 0x6c15a81070152) (w 0x13c05e81430186 0x15405580b9103e 0x4c1f58035003a 0xd200dc03b09aa)) (q (w 0x23c00983eb0156 0x6e01d801d0036 0x7404f8e9b13e1 0x19ac38b8bfa8067) (w 0x21bc0968263020e 0x17426d881f00c2 0x1354327818f03ce 0xd4009803b0066))))) (q (q (q (q (w 0xea2019c01d07d6 0x13dc52e809311f2 0x2b541f9857e80ab 0x90425585e706fa) (w 0x174050883480bb 0x69c045824104d6 0xfec04781bd0012 0xcc05c804f00aa)) (q (w 0x74009803b0036 0x7405383eb006a 0xfac01a80130036 0x9e4048401b905e) (w 0xce009801d055a 0xcc0c7808f0151 0x741f580351a2a 0x4c00d800d1992))) (q (q (w 0x28041f5401389aa 0x74009882e803b 0xe8a009c4d30036 0xc64151401b8486) (w 0x218c115401d8582 0x4c5534033845a 0xee064881e806b 0x1e42027c1711409)) (q (w 0x19dc4054055936a 0x290202ec809145a 0x197c20386350672 0x4c51340618ca6) (w 0x23e0b8815e8117 0x6c460e80711c05 0x1c63c881210fba 0x35ca048c0131559)))) (q (q (q (w 0x77445e409382e2 0x2fc2c087c0813f 0x78c32f86a48143 0x2a62cb8808814f) (w 0x100a055c0130ca1 0x301c3838def0722 0xc0c38884a31802 0x2a646978289061e)) (q (w 0x68a05cc463067a 0x20c6ee8dcd0d3e 0x28fa05dc42b08f2 0x1b64099833b0996) (w 0xc0c05d40bd80ae 0x214c2dc824f0612 0x6a05dc64d0d5e 0x217c4468289067a))) (q (q (w 0x1a6a00dc64d100a 0x70c0998aa10232 0xb9449a84790b1a 0x193433681070cd6) (w 0x10c05986728187 0x102468d81f88167 0x112a063c0130122 0xcac1db40cf8676)) (q (w 0x1e441438861147a 0xc02687dd0242 0x4c40485a3123a 0x31a45498d2281af) (w 0x38e00980030b46 0x1e40468ddb0855 0x247402687dd01c6 0x1ff406380911072)))))) (q (q (q (q (q (w 0x3ce41787eb0026 0x40e3ee81d7046d 0x19c277861502ad 0x207c22d88331062) (w 0x90406c80ef0a32 0x165c186872d0eaa 0x20e417d82990b2a 0x3cc06385a30122)) (q (w 0x25dc48e40678ffa 0x4c2c840f38026 0x17ac2e5827c820b 0x16e444083ef0606) (w 0x1f7c1e088351062 0x247407f881f08c6 0x4c02b87610e36 0x1e411081028213))) (q (q (w 0x6fc720816511d2 0xcdc19c8191002a 0xe6446a8241061a 0x1fac14c859705f6) (w 0x15c36c88390212 0x165447981070cd6 0xdcc07640158122 0x1e42ca872d088e)) (q (w 0x18bc00a882e81db 0x13aa00ac7fd00ce 0x27c42440678026 0x40e1288638813f) (w 0x18ec31c830909cd 0xcf459d828916d2 0x1ffc42288470bd2 0xc2425382508213)))) (q (q (q (w 0x2cec5b4830f0c72 0x20ec2f4833d0512 0x1ff402b87710db2 0x1dc4084854d1072) (w 0x153400a80570db2 0x35430f41098b66 0x1d843b8846b08e2 0x17a402b87530e8e)) (q (w 0x201440588010a42 0xac04340d59012 0xa243ee87f50482 0x4c42e87770146) (w 0x20c43a988348227 0x24407f891c822b 0x28c3f541198026 0x118c40f8119106a))) (q (q (w 0x24408985e9022a 0x42404880d51076 0x207a051c0150a9a 0x1ecc14681139ad6) (w 0xc0c18583210a5a 0x1d843368259083a 0xa2436989350fda 0x1b3424580570c9a)) (q (w 0x17a43a98521067a 0x20f44208847027e 0x42405187ff108a 0x28e00a80910a9a) (w 0x281c2ba825307ed 0x1ad43798def0982 0x2a52084c6b70d72 0x187c1a6846b01d2))))) (q (q (q (q (w 0xb4c17d839900ba 0x174c05b8109053e 0x1d5439d8b690112 0x16cc37187610e5a) (w 0x1cc402b85950dbe 0x44406a864d0bd2 0x2024401880b1002 0x26641d5896880bb)) (q (w 0x247408287dd1436 0x4c428885909de 0x198c384840081ab 0xcdc19c80e50832) (w 0x1ab452c85d70ba6 0xa6417d83991716 0x1cb43aa80d50fee 0x13bc2ca86e30d86))) (q (q (w 0x214443288590c9a 0x24400a80a300ba 0xa4c624834a81ab 0x2b743b68137026a) (w 0x26642b87dd0132 0x129c18183090205 0xa2418789350ee2 0x432081c33d00ae)) (q (w 0x4c2d281af193a 0x1f747208adc8213 0x15b410481030212 0x90418183090c72) (w 0x15c14489350ee2 0xcf42d9891d0016 0x22444841098026 0xc241a181ed0fde)))) (q (q (q (w 0x129c25182fb0606 0x40c3b087710e5a 0x15c2ca830f126a 0x17a408485e9067a) (w 0x1742d980d51072 0x35604880150146 0x116c0ae85270b0d 0xc407b802c8207)) (q (w 0x188c18587bf011a 0x351c432891d0206 0x36422a402d8026 0x1ab42eb85b90052) (w 0xb43fb829905f6 0x29343d2819106e6 0x13bc6a383f30b4e 0x2144432885910be))) (q (q (w 0x1d5439680570ec2 0xfbc6fe40298b2a 0x215c42e89c5060a 0x214a016c0570ee2) (w 0x13bc04440318b6e 0xc41b4884b1122 0x18e425384a30412 0xb42f48b69061e)) (q (w 0xcf41448b3b0386 0x1d843b8872d0052 0x35402b85950db2 0x28c00a809100ba) (w 0xb620b88908053 0x2241a181c3077a 0x1cec49a86d316d2 0x1b643b087710e5a))))))) (q (q (q (q (q (q (w 0x1b7c19e82890e62 0x211c2f480570b2a 0x20fc3ff8845107a 0x540518029113a) (w 0x8242a940158122 0x6fc25f402983b6 0x3c023865e8063 0xc5c38081651332)) (q (w 0x1d74211829d0632 0xcdc19c8663030e 0x16543aa81070cd6 0x5f44af865e808f) (w 0x97403e80dd01b6 0xe3a02ec1870cb6 0x210c03ec7a508b6 0x28e009852904ae))) (q (q (w 0x174090804f0f49 0xc2c4a582410146 0xcdc19c88d70f7e 0x1b6440585b305ca) (w 0x4c083866b00ae 0x87c0228ad2809f 0x235c3eb81d3019e 0xc0c18583090f7e)) (q (w 0x19ac027893508f2 0x28e009880b020e 0x214206ac1251b6d 0x15342cf80c70146) (w 0x28e00a88390122 0x1ec4063c3c50f91 0x3de4da878a81bb 0x5406ec30b01b9)))) (q (q (q (w 0x14a401841038676 0x1f3c3e687a700ba 0x1da41b6875e8063 0x163c0c584b90b4a) (w 0x2fc4038d410026 0x1b642d980d50062 0x23cc083866b00ae 0x86c4a582410b2a)) (q (w 0xc60638cab0b4a 0x31e27781dd1ce5 0x1e6a084c7cf0f9a 0x12e4049879d018e) (w 0x1f7412682490212 0xce4081894b0062 0x20e400a833b066e 0x1b7c39d80a30b66))) (q (q (w 0xc92018c7fd0122 0x2fe44474093853a 0x19ac2d287c9019e 0x33a063c241020e) (w 0x1f741218109070a 0x41c33585b3018e 0x24d4184830308f2 0x540a280dc818f)) (q (w 0x1ff40188935018e 0x20e404886df0e76 0x83c73940318146 0x16943df87dd1436) (w 0xcdc19c804f11ae 0x216440585b305ca 0x13e00986df0e76 0x4cc550829d08ed))))) (q (q (q (q (w 0xc243df88d70fae 0x13c49a83030616 0x2164277864d0cda 0x28c018880b10a2) (w 0x4c41c80150122 0x338c10582b68063 0x13e181830906ae 0x11e44e8825b00a9)) (q (w 0x13c3da4055926a 0xdaa051c30b0f72 0x1f34063c48d02da 0x13c22440dd8026) (w 0x28c06e80c70207 0xea051c0130a9a 0x52425c879b0636 0xee42587cd0f6a))) (q (q (w 0x4c22488b70f51 0x14a44e1805c81bb 0x362430f84110f72 0x191401c85e708b6) (w 0x1b6401d80dd0972 0x41c33580570ec2 0x252c19c83370676 0x11240a480f68077)) (q (w 0x5b4271803881bb 0x28c01d80dd0972 0x4c02b87470676 0x33c268888e8077) (w 0x2ada051c1070cd6 0x1e2405180590972 0x1ee412d824f04aa 0x4c184830b0606)))) (q (q (q (w 0x1f4412d80f680b3 0x3c14e80a68147 0x2a8410f8201008a 0x19ac067869b111e) (w 0x29e326866d020e 0x16405380c70145 0x153401d893508f2 0x5404880311072)) (q (w 0x68201dc0130ffa 0x643c5869d0242 0x169c4da868f149a 0x11244aa87cf09de) (w 0x1ec417d85950e5a 0x1ec41e2830b0612 0xce419b833b0616 0x31e00c8d4e80b3))) (q (q (w 0x169c277868f0a02 0x1f3c29088b704b2 0x172067c44912aa 0x23c4e1879f04ae) (w 0x23c3cd40f78f72 0x42451b87d28213 0x33c25c80f70292 0x19ac02b86d901aa)) (q (w 0x165439688f3020e 0x252c19c83370676 0x372067c01300b2 0xcec02c80cf078a) (w 0x1a3c0638a4c80b3 0x13bc2d38029049e 0x31e3db87b90f6a 0x4cc5508093014d)))))) (q (q (q (q (q (w 0xc0c326866d0146 0xf1423c89350612 0xc0c1858309018e 0x16449a84790732) (w 0x20e400a87fd0076 0x1cb402b86d90062 0x24436f873b0b2a 0x9140a4807c8077)) (q (w 0x15c3a382e5009e 0x4c2a6885f10a2 0x1e9460d87c880b3 0xc2c12d80a70f7e) (w 0x153402c893508f2 0x202c0488839002a 0x4c018803b10be 0x6840a783f480b3))) (q (q (w 0x1c1434e85710722 0xd5c331868f19c6 0x15c3a382fb0612 0x216442f864d0d5e) (w 0x202c19c83370032 0x107c1c986f080fb 0x252c1228d891712 0x15c3b0833700fa)) (q (w 0x13bc52685a71016 0x1654396885110b2 0x9546d5407d90be 0xe6426283030612) (w 0x3a403e893508f2 0x13bc2d38a4d0032 0x214442f805910b2 0x1b64396873b0076)))) (q (q (q (w 0x24402b85950dbe 0xc441c801509ae 0x252c501861e8033 0x15c2f4876113a2) (w 0x12b412840318032 0x11e436986390612 0x235c17287c3126a 0x167c2d9862f0062)) (q (w 0x20e45b485e90ee2 0x15c36c80150a9a 0x139a018c0130032 0x2cec36986390386) (w 0x2da4018833d0512 0x1b643b888390bd2 0x15342d9801900ae 0x70c180805c8063))) (q (q (w 0x4cc0c286c68077 0x235c06187d505a6 0x26410d803b0f7a 0x1b64336873b0052) (w 0x1b7c49a81c30cd6 0x41c02b84ef0c9a 0x202442b833d0512 0x18bc00a8091109e)) (q (w 0x4c01885b30032 0x18e42bb86928053 0x235c14f82e50d6e 0x18bc4e882fb0612) (w 0xef4503403b8026 0xd3420a8a950aea 0xec49a86770c3e 0x1cec5b485d3016e))))) (q (q (q (q (w 0x1b643b087710eaa 0x15c2ca86df0e62 0x17a440088030222 0x138428f854e8077) (w 0x18e42b680130b92 0x1d843b882410942 0x17a402b82890da6 0xc4014803b067a)) (q (w 0xa600c8091002a 0x20243bb82c50fb9 0xe44280403190ba 0xef42f786f10a46) (w 0x13bc21b8963060a 0x1d340e1803110ae 0x1b9414489351126 0x213c404885d067a))) (q (q (w 0xdcc1fc849e8063 0x207c07d852708a6 0x15e42bd81870e8a 0x2da451689d10612) (w 0x1cb43aa861f0d9a 0x148422d86d90ec2 0x20143a980570b2a 0xee00985e91002)) (q (w 0x187414687450225 0x1ddc2da81870642 0x166104833d1096 0x1074146852d0225) (w 0x15f43bb88810642 0x29c3e480bf00b2 0x70c326866d0ec2 0xf1c49a830305f6)))) (q (q (q (w 0x1dc431c82090da6 0xc42f4833d00ae 0x22401640598512 0x15bc42584ef0e62) (w 0xf1c10487b100b2 0x70c181830b0c72 0x1b4c3b087710e5a 0x15c2ca8289126a)) (q (w 0xc401d833d0bd2 0x640488029002a 0x660098a74802b 0x247200ac015101d) (w 0x294c3c8402990f2 0x9c68d87dd0242 0x7bc066402d8026 0x6542d488a30012))) (q (q (w 0xd44577879102d2 0x20d43c383f308b6 0x20ec09684d7005a 0x4c400880915b2) (w 0xc60918536805b 0x13c32285e70e39 0x63c018883500aa 0x1ffc25c85691682)) (q (w 0x20ec56c854d005a 0x1d843a388011012 0x2eb41b8402d80ae 0x9041a8893d021e) (w 0x1f94516859705ce 0x5456c85a301ae 0xc626b80911012 0x172a014c0130051)))))))) (q (q (q (q (q (q (w 0x165c1cc871d0596 0x11ac01487e5145a 0x20d43c3845b06a2 0x202441d84d70062) (w 0x15c3b086d91002 0xb60488015005a 0xe422d8ae1028d 0x12e440488d713a2)) (q (w 0x1e1432240318026 0xc43ff40398c8e 0xb641d8ad9005a 0x1f740908a530f2d) (w 0x9e00980271a36 0x38c090808d0f2d 0x20e4082891d0fba 0x65c46a40318026))) (q (q (w 0xcdc18c80eb1c82 0xbec1cc830d040e 0x23cc02b86d90b2e 0x9c018403b8b2a) (w 0x20e4418803b0fd6 0x42c07c826e804f 0x32c440f8a5f123e 0x1e1c231846b08e2)) (q (w 0x2c70d8027106a 0x1fac41d891d0006 0x4c41c88310076 0x131402789648007) (w 0x352c1e840278fba 0xc417808f0f2e 0x24441d8ad9005a 0x4c1f24003802a)))) (q (q (q (w 0x1fb4077830c805b 0x6bc17740319232 0x24e41b8403b8026 0x38cc18f404f8026) (w 0x1c04326814900f6 0x16600989e280ab 0x20f43da89b50f35 0x18603d806080bb)) (q (w 0xd64141855b0c95 0xdfc21f837107f2 0x299401283e506e6 0x207c23187df0942) (w 0x15c38d85a901e6 0x4c48e81070e22 0xbac1f88644804b 0x1ac22d8ced0942))) (q (q (w 0x247438080d90052 0x1e1c42940298026 0x118c146811f0176 0xa440f84e501ce) (w 0x9427b81050fba 0x1c04169891d000a 0x41c335816500f2 0x543fe883900b2)) (q (w 0x1600980030122 0x962d480ed1079 0x23fc1f184b709c1 0x111c1bd8835004a) (w 0x9600980790b52 0xdc40e78ab915e1 0x21046a589cf0fba 0x16c407640298026))))) (q (q (q (q (w 0x1ee18481ca80d7 0x259408f83370672 0x20f403587dd098a 0x1ae06c82d3107e) (w 0xcdc19c8039013d 0x1f742628965049e 0x1ac6a589cf11fe 0x9427b84130052)) (q (w 0x15c3b0874705a6 0x9606c864d0d5e 0x9c20d89c9031d 0x20f403087990272) (w 0x1e402b87470db2 0x12e408140278a9a 0x13144b2805d0072 0x9c6a587dd0666))) (q (q (w 0x1d1c2a685a9106a 0x3c06c80570ec2 0x9440f80e701c2 0x1c04083866b02ca) (w 0xe3401f8366804f 0x134033867307c6 0x4c03c821b0b62 0xcdc19c8ac08053)) (q (w 0x1f742628965023e 0xb4c41f80610052 0x59400780570db2 0x207c07381070cd6) (w 0xc2472940298e02 0x13144b283370672 0x20d40148d4b0fba 0x9440f80e7004e)))) (q (q (q (w 0x1c043358165000a 0x16400a8091020e 0x1600187fd1072 0x22843da810b009d) (w 0x16a406c87ef01be 0x284410640258026 0x94013ca4d09da 0x111c1b9837b106a)) (q (w 0x1e42ca872d0b52 0x364083866b02ca 0x5a41e940298e02 0x1ed41e583cd0792) (w 0x2f406f83e30f9a 0xe600987ef0f36 0x19c4042803f0011 0x11c4229869507da))) (q (q (w 0xe43c3845b08d6 0xa5c5d683710772 0x3c03c821b0b62 0xe600983f301b2) (w 0xcdc19c807b0df1 0x45c2028dc512ca 0x104c41a80390fba 0x16400a802909ee)) (q (w 0x59438087fd1072 0x24400281070cd6 0x2d43f940298006 0xa440f871708c6) (w 0xc41c8059002a 0x24400281070cd6 0x1e401287008053 0x9c083866b02ca)))))) (q (w 0x16a4223837306f6 0x59403c85950e5a 0x1c0406c81070cd6 0x37c02a805c804b) (w 0x19ac0b287010fde 0x27820e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,9150449853951296151579),(2,76473708540479250556223553),(6,139102583791803),(8,517972787932028935),(9,223),(10,136352328269939),(12,1974507),(13,5111761502068101079089820111126575),(14,4206132396422405898246),(15,117660295028871),(16,9150666024533581373487),(17,16711606407),(18,5132031531063504293502390102794266),(19,5132019137152238108231336892784666),(20,76473708540479246596579393),(21,100617126535303),(22,15973531790),(23,1085496717980836020),(24,614085966415816467802795548731),(25,747788327911460495553596801038),(26,1974503),(27,8301755495431609131150),(29,824254949143552097),(30,34457595885251622315941935),(32,37783359595007339110342716),(35,2515315931222800982376299270463528),(39,1071974923042914446),(40,1121528812796190873),(41,19646963250823611354791942),(42,34154552746585472756752399),(43,413),(44,241),(45,11437373171306787553299),(46,9335088385292863995920),(47,626472919716927443171187023897),(48,792318197547029170324976558086),(49,139104932995288),(50,1581239),(54,7969808679346547925142),(55,8892321548159524642955),(56,4868350291209853101969868407185466),(57,7563872220035077537937),(58,292764215570391063),(59,1116998272919207993),(67,74962256289212361784475745),(68,113652235457531251960594505),(69,235),(72,231),(74,15503917271),(77,1139534413333717165),(78,136905372786903),(79,411099983824577139094696388581190034382892),(80,8301854524039567441974),(82,594269253974829103140647846028),(84,9150422765828649181232),(85,238),(89,1881775075945714147334),(92,309521584033682957060066992175),(95,123707273224246),(96,12550594707),(100,123709487816849),(101,32038784983802034270830602),(105,8195004712551940384014168370872360),(126,4612194984013112729647),(127,118209782014067),(128,136904701649111),(131,428),(136,8634112156672665083962),(139,544997681681326127),(143,481917599077490714),(144,4362461201),(146,10200997911),(164,62126769504273),(168,626470506292979724547169566835),(172,2535598340524442603861469882122289),(177,19193348118),(178,19193348110),(179,19193315342),(185,139104395567159),(191,1581110),(195,222104838832168),(202,129207515619467),(213,9335043393282626437235),(221,136904768676044),(224,1950094376000937998),(234,8781650037583831711766),(240,18438258805648117498970122),(246,8634112154473641828406),(248,1072090531616993042837090254854),(265,132506251894929),(267,1134969232866893871),(268,91277847448039477437923375),(274,15053083657681976754216),(304,9150666053128802877545),(323,132505580740743),(324,68723839295536),(330,307043890308155370335036063782),(343,100609340956698),(344,12550856818),(346,102816350888050),(348,819754100241612915),(362,4126125166683064173642484422395012804478689324),(370,1135012671697158205),(371,1139477232688496696),(383,842271545871089778),(403,563013732679901276),(409,157233317101585),(410,842273747645841542),(416,139104933027954),(419,37782510950181813489213480),(425,37478951172067865624117276),(434,16174817425),(444,14905446625006609326090),(448,487304290122605574295806762269036482232358),(453,463901001343385614),(460,1441218405574606903),(463,118211795902578),(466,47834259308566),(470,22146539530),(477,15053047625036465766440),(490,1441214007528054825),(493,9298240005718076661856),(494,117112149532786),(496,127006948393015),(499,1085489569544585358),(502,118211661160562),(510,136905641074802),(516,15436898419),(518,8855491060922825105507),(519,139103322153074),(529,921139219441970303187357696050),(530,1121520566459342962),(532,1841998087325868042),(533,292766414593712142),(534,1099002568255373426),(537,1121520564580032626),(538,54407565547911714012545164),(542,1499200),(547,1071974922102947982),(549,32989308600349),(550,76171514195260711850270835),(551,792357796619918106011788296298),(552,999917878962077847),(564,1139547610090455154),(566,1837521980254421017),(567,11437499269896189689875),(572,4362567728),(573,136903762043084),(574,1612416773058781282),(575,123709487841433),(579,119311441690777),(589,1139547061005746291),(594,1053945129088696492),(596,7464223873909382567510261274902572),(599,136904298438801),(600,76473708756678420748140659),(601,4612203994514123972650),(602,623997044324505286014445518864),(605,238048629874705),(607,517972787999858726),(608,1747465383017193520),(609,139104932823154),(610,62126769537071),(611,139104932790386),(612,8486322008206566809616),(622,139104932954226),(623,139104932307058),(628,8633941019883402027051),(634,1085497818096500936),(636,842273197957398643),(637,1139543209829310579),(639,67103352950441142543343768),(647,179771359182854),(648,70730646814484620961644594),(650,1818670),(651,70730646814484068185931814),(661,1121513419297931378),(664,108207753258106314390290470),(665,1139547610090717298),(669,130856783495190),(671,1121514519010885746),(672,10994750418568285085706),(673,62126769430542),(674,136904701567129),(676,1135041810433212531),(680,136904768397426),(688,58830448975883),(689,13557612559),(690,1360118426701742121),(691,411078048215947592297046454630857218318378),(703,9150449851753615007760),(713,35738154885145),(714,420),(715,66524816007216),(716,517973337956999210),(723,108203325485551235583762470),(733,7261682063565781206096727329161263),(735,180238),(746,7261682063566002567025611843829807),(748,990463861641951598581708652594),(749,4243233054552609906714),(752,3154296849),(761,8855301948767514066991),(763,931043344219167655751412285492),(774,136901748514982),(775,292764215570276366),(780,68723839205405),(787,5111781311226268831380322354004110),(799,9298194926832661831741),(806,432),(809,213856219643910),(812,218254266155014),(813,213308745809960),(814,34456636623030742931537938),(815,222652312666118),(816,224851335921670),(820,1914056233065988110),(821,3514655),(823,28110587807869520008265734),(825,1697181528371671154694),(827,563016481593032760),(838,3547423),(841,220455571390504),(848,3186987),(852,8634112159971199967296),(853,16040878255),(854,30790016974870),(855,3547439),(857,130856380981383),(861,17833685210871661313736710),(865,3547447),(868,16175169712),(871,136903694131305),(873,563016481593065532),(874,12215058455),(877,37783101309056310873382959),(879,416),(881,3547457),(882,424),(887,222656742391880),(892,32438948806682),(893,108203104088588605979025455),(896,213014),(899,3187027),(904,3514711),(907,157236001693722),(911,562985691509047338),(917,517972787932479526),(918,3449191),(919,139104932864213),(920,63779392733266),(924,35737819283481),(925,3416427),(934,3481963),(938,3449203),(945,157233853972505),(950,481918149437308975),(955,563012080190840879),(956,26391433527334),(959,463901001410535438),(1005,1360149213027319825),(1009,1139544862251368629),(1012,117659959230487),(1030,157239826833430),(1062,68725987016733),(1081,157233317068817),(1091,118761685926038),(1097,3481959),(1102,8634112177563386011744),(1104,129207516110990),(1105,130856313299079),(1108,11142297321521979711530),(1115,1441214007528063023),(1119,616566683599807453082953302169),(1121,1080963428250927248),(1123,100617260548135),(1129,13355499606),(1130,11437526296992653131814),(1131,123709957578905),(1132,321),(1133,11806479219254303776797),(1134,1288082823433101326),(1139,9150638968851158327395),(1145,3449143),(1147,1139547611097555148),(1151,139103322218696),(1152,3481903),(1159,14315231909132372639788),(1163,3416445),(1165,8301854576272678551606),(1166,8486502173637977514081),(1173,1818799),(1178,4362567736),(1179,15503909006),(1184,819734300642893839),(1189,4362534960),(1196,13208413754460270542886),(1202,62126769504303),(1206,63779392602162),(1210,16174678125),(1214,126456051392551),(1220,819750799357165583),(1221,19194372110),(1222,1918659564040838266886),(1223,32340684347767820887670790),(1228,58830449360938),(1229,9150639008432972570679),(1231,1711502556964683836),(1234,1085496717980688557),(1236,13208332681418425950255),(1238,96723216208178772049739824),(1242,139103321661585),(1243,34456525915544702910005271),(1244,34458555115943455212625958),(1254,999917878962102422),(1258,1139540460647653546),(1273,463901001410535466),(1278,13356005721448725102666),(1288,1139541563380875469),(1290,1071978771937697934),(1292,136905574064343),(1293,9298212957725321977899),(1294,1121515068162900149),(1296,136904701649097),(1299,1925342),(1300,6287829244992428595538186706436102),(1304,11142342363015744405542),(1306,35737349513230),(1317,11807033168605540212791),(1318,13208413754460270772294),(1319,136905573966035),(1324,1396163716999209010),(1325,139104396075177),(1338,16175161566),(1340,136905573965977),(1349,11806425149669825175577),(1367,9298244509317570568334),(1368,1842040971433844776),(1377,9187564047073665196177),(1378,139102986543307),(1384,1892577),(1388,12483526683),(1390,481918149437284378),(1411,128657693171867),(1428,1540294300318351379),(1432,136903761952921),(1435,136905372664009),(1437,1441220604597854264),(1438,1441220604597854256),(1441,139104932823221),(1447,1612416766616059942),(1448,108208048433055081739894822),(1460,1441220608355999797),(1466,9187564044322335940742),(1467,1139547609419579592),(1474,136905372278929),(1477,13208413748962376736809),(1478,157236001693710),(1482,7707625170669437038695704552898632),(1490,9298244511517399384267),(1494,130857588941001),(1528,15975704609030874193934),(1535,14020966716625669070901),(1536,1747432393037717551),(1539,1819489987075645487),(1544,119311374639250),(1572,31131758528153741401669642),(1574,1139544861177446556),(1577,164380478373928),(1581,11437499272096421175334),(1584,13872514559911175979064),(1585,130304208887976),(1587,8486511180284925698087),(1595,1053939631262097546),(1625,16175136944),(1644,1121530463741853863),(1654,6510313560),(1655,1121528814339752105),(1661,13355929156955920621615),(1683,132504104632497),(1688,16175055023),(1699,9298276032309361516649),(1726,9150404784419448447030),(1734,224852074258438),(1735,12953264273),(1762,8633913996085943459883),(1764,9150620988537844391975),(1765,1396163716999208998),(1766,6125438744705404038538038238920710),(1768,1441214007528095791),(1774,222654258888719),(1787,747805852612901954708832616486),(1807,136905574064281),(1809,9664061455),(1810,14362787863),(1813,136904298406033),(1817,213858702778378),(1818,891425031574052344718489354278),(1820,1085498366912831664),(1821,132506721984657),(1822,2029376059480614297610),(1823,767614100285683728870908674075),(1826,139104396075184),(1827,61479310120983581885907971940762877992),(1829,11142702671877191884842),(1830,136905574113449),(1831,950361788171845811),(1833,1918673077040220094479),(1841,1139547611030438069),(1847,13288718411),(1851,1010267275345448851108805279782),(1852,7261399777570449922909246547361830),(1865,11806461178466844139537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x284270848300ed 0xe600987ed11fe 0xb6c33980450df1 0x256401c80e500aa) (w 0x16c45d6844706e6 0x3c03c80d90436 0x41c3358165106a 0xe62ca872d0e02)) (q (w 0x26243f689b500ed 0xe43ee811712ca 0x59441a8025004e 0x1e3a012c1070cd6) (w 0xc448d806102ee 0x207c3f4871701ce 0x5940078029004a 0x41c38086d90cd6))) (q (q (w 0x24402c800500ae 0x20e43fe8003002a 0xac3ee40039076 0xa24120891d0172) (w 0x235c41740058026 0x1618587b1000a 0x9600985a30c4d 0x9e00988d715b1)) (q (w 0xec00580530fb9 0x3ec013882f123a 0x24d4181830b0f62 0x4dc09a88390512) (w 0xcf41578013067a 0x9e00180910ffa 0x960098aaf0049 0x2cec56c80051071)))) (q (q (q (w 0xabc00980570db2 0x9c40f87fd067a 0x1600180150122 0x1b643fe8a4b0fd5) (w 0xe002800300ae 0x37743298c070981 0x15c36c8b690102 0x121c4e68370800b)) (q (w 0xe001880e802b 0x2142013c485166d 0x4c29d40298e3e 0x29e2015c5ad07c2) (w 0x25f471f403187fa 0x1abc0bf82990bb6 0x1942ca864d11e6 0xe641981dd0122))) (q (q (w 0xee12582470d75 0xfe41a80fd1075 0xe2c71f80830075 0x4dc41a82190336) (w 0x165447981dd1062 0x1aea01dc64d0d5e 0x81c41c85f7038a 0x377423487790eb6)) (q (w 0xa3c16d82d70102 0x59407280eb051a 0xec380811f15ba 0x1d84335803f0c5e) (w 0x13dc0bf8057020e 0xe441981dd0122 0x289c009892b0fba 0x4c69880398026))))) (q (q (q (q (w 0x5841c588308077 0x19ac0ee880d007f 0x1363ee8091020e 0x111c12083730a61) (w 0x207c03c87790b46 0x59416d879b01b2 0x47c19987010e2e 0x41c33581dd009a)) (q (w 0x1f7404885950e5a 0x1b242b681d4809b 0x2440ee803f0b46 0x111a01fc01304fe) (w 0x20c428285a306e6 0x1ac4103825f038a 0x1e40408e330ef2 0x59416d80d9103e))) (q (q (w 0x47c56e87010e2e 0x1cb40268097007e 0xd5408385950cd6 0x1f740ee80910b66) (w 0xe4419803b02fe 0xe6009803914ea 0x171c2e2853d09e9 0x39428783768077)) (q (w 0x263a01fc0ef01d6 0xb8c041829b0522 0x1362ca88f30b7e 0x28a201cc0390ff9) (w 0x156021819b0106 0x124100865f06f1 0x3ac0b0838b0efe 0x4c00a404981ca)))) (q (q (q (w 0xdc41bd848708a2 0x1540b340158026 0x15634686c302c6 0x14ca030c0130a29) (w 0x115a033c4691c9e 0x4c1f1406b8026 0x1f600988a080f7 0x652042c013010d)) (q (w 0x4c27f40878026 0x23e00988d6811b 0xf9a049c0131429 0x86c0fd40138026) (w 0x26610d81b8812f 0x2dd2050c6ab0fb9 0x86c46140a38436 0x2d610d88be814f))) (q (q (w 0x31da05cc21b0949 0x86c0a840bb8436 0x29610d80a4817b 0xa061c53916ed) (w 0xdcc01640c78072 0x29640cf80b2819b 0x20140a48717171a 0x1934361868d1002)) (q (w 0x3732059c8051372 0x66c171805b01e2 0x22a402280ca80b7 0x391a065c8010efe) (w 0x32c14c833900b6 0x13141ea8965058e 0x1abc02b86d9049e 0x16543aa864d0d86)))))) (q (q (q (q (q (w 0xd0426f8c4c80b7 0x1414367896c8197 0x1ac443837307f2 0x193436182e301b2) (w 0x1224067c5950e5a 0x1efc06ac19b103e 0x1ddc545885100b6 0xa6402b86d90c26)) (q (w 0x3763bb883481af 0x23da070c5b702b1 0x18b2071c59f1422 0x1caa061cb310186) (w 0xd240f040e9819a 0x3c6206884a81db 0x263c349829b0bb1 0xcc51882030022))) (q (q (w 0x14842928dd105e6 0x1fe440285f30336 0x200408885bb1006 0x15c36c82d30072) (w 0x1d54396864d0d5e 0x46030808b0b2a 0x175410c85b519f5 0x204c40b88150d52)) (q (w 0x16c06a40f385a6 0xa6442988490f6e 0x1cec030801101e6 0x1abc2ca872d0dbe) (w 0x184c01c808b0c9a 0x214c08b8a8b10ae 0x4407980570db2 0x1cb436f873b00c2)))) (q (q (q (w 0x22c32686af0b2a 0xd5c62d405b8072 0xa643b6819b0432 0x212c4be8a3081ab) (w 0x3cc02d81dd01aa 0x1abc16980390022 0x1654396864d0d86 0x18404586df0e76)) (q (w 0x3cc3fc40118c5e 0x1cb432686af0072 0x22c36f873b0b2a 0xeac2b1405b80c2) (w 0x26a44fe803306e6 0x200c402880b0336 0x193435788010222 0x1b7c39d85950e5a))) (q (q (w 0x4402d80610116 0x214c06b844e8067 0x15c36c82d30072 0x4402d80610116) (w 0x35401440d78066 0xcc06b829903ba 0x1b0c030805b0022 0x46048864d0d5e)) (q (w 0xe01c81010005 0x23c70f82e5133d 0xe43fc82f90f56 0xd3425440299016) (w 0x93c4d640338ade 0x398c033405b90a6 0x4404582d300cf 0x23c05080aa811f))))) (q (q (q (q (w 0x17c3d540a1818e 0x116c2408495103e 0x107c2fa405f898e 0xd1a06ac32719da) (w 0x2ac43ae80d507de 0x31c30980410692 0x35601c87f90ffe 0x3243c880290291)) (q (w 0x20142b780390ff2 0x15c3b8880b1006 0xa405940c98116 0x32440f87710ade) (w 0x31c309804105ca 0x15c36c83d501aa 0x201440580390ff2 0x284008808b1006))) (q (q (w 0x1c5c02580ec8053 0x13cc40f89fd0aa6 0x15bc01484fd0006 0x1b7c39d81070cd6) (w 0x104558872701aa 0x200c00880c70c26 0x22c02b86d907aa 0x202c40280390ff2)) (q (w 0x93c05440038142 0xe43fc88050006 0x137c0188c4c8053 0x1fe412787390f56) (w 0x4401483410072 0x3732014c003100a 0x1abc041804181ca 0x66c02a82f305ee)))) (q (q (q (w 0x2594262864d0a86 0xe43fc824f1002 0xd343a384a88143 0x2594262805705e6) (w 0x13f4054c117049e 0xd1c5ca8cec8167 0xfbc1f482f70ee2 0x45c4b284c500ae)) (q (w 0x1ffc014880b0ade 0x1fe404588030022 0xa600188050072 0x4408b805f1011) (w 0xc40280390ff2 0x2cc05040298052 0xc014880b0ade 0x1fe404588030022))) (q (q (w 0x13da001c8050072 0x22c063808f0122 0x17e01c880e8053 0x382014c0291075) (w 0xbcc41a82890c26 0x44063833d126a 0xe001805f0052 0x46429877710b1)) (q (w 0xa60ec82431151 0xd6c4a583490701 0x165439680570db2 0x28617b8e78811f) (w 0xb841a48249136d 0x1b641ad894b05ba 0x2ce32686c300ae 0x1ec1b98b4f1749))))))) (q (q (q (q (q (q (w 0xa064c5a3005a 0x2ac41dd400380b2 0x9c23d8a1c81ab 0x35e1ee852a804f) (w 0x28c2070c03909d1 0xcdc2b340ed918e 0x193426289650d5e 0x1abc2b240f3849e)) (q (w 0x19342628965008e 0x13dc03387f103da 0xe43f380c70c26 0x1846e287f30fca) (w 0x3ca033c0030fee 0x1fc436d806709fa 0x1f943f3808b1b8a 0x18400187f30072))) (q (q (w 0x1f0419d84c480cf 0x1fcc03387ed017e 0x18400187e50fce 0xb92033c0590072) (w 0x11e43c880f7895e 0x3e6127864d0976 0x31c01c87f9100a 0xe407c40fb80c2)) (q (w 0x3e640280c700c2 0x201426280f700e1 0x31c03380610072 0x43ad842280e3) (w 0x3de04180811bba 0x31243bc81dd1065 0x2d43db40fd8102 0x1c0407380db103e)))) (q (q (q (w 0x31c14e8135023e 0x3f404f40b580c2 0x259421582c70672 0x184001824f098a) (w 0x2d441a864d0d5e 0x17c3fe808b00ce 0x14cc52780ca80cf 0x20ec06384f70682)) (q (w 0x18402f87fd01ba 0xca033c0670116 0x2440334033858e 0x2d660884c680cf) (w 0x11a065c08b1065 0x1abc0ee84ef0aca 0x27c06580478c9a 0x259435783370672))) (q (q (w 0xc3fe864d098a 0x18bc04580c70c26 0x27e030805f049e 0x23fc1b88ac500f5) (w 0x2884397854300f2 0x31c02f809f0b5a 0x214204fc06700c2 0x13144b28011008e)) (q (w 0x184c07d805f0eee 0x19c030808b018e 0x1f12008c835013e 0x1e4c25782e50896) (w 0xe43fc80e10fb6 0x31c030864d0d5e 0x2cf450d80f2808f 0x1b64023824f00e2))))) (q (q (q (q (w 0x27c00884fd00ae 0x1840458003106a 0x2864216401180ce 0x2441a0840f09ee) (w 0xe4023881680bf 0x22c033801100be 0x85c07c4039818e 0x19c008805f00c2)) (q (w 0x6c01c80c70116 0x17c03080030072 0x31c04580670022 0x465d2807a8007) (w 0x42001c0590005 0x2d429940118b46 0xe618a80028037 0x11e42784b310c9))) (q (q (w 0x2164130899b18c1 0x15c3b087f110ae 0x11e023885c80bf 0xa033c2a50005) (w 0x7dc00140718556 0x2d617f8002813f 0xa063c3290005 0xcb400140cb827a)) (q (w 0x376198800281b7 0x792070c32f0005 0xad400140e78072 0x3e6219800281e7) (w 0x37da060c0c10005 0xe41a940fb8072 0x40627c800281fb 0xa081c9d50005)))) (q (q (q (w 0xac400140b98172 0x4263068002820b 0xa085c9a50005 0xe4000409b8136) (w 0x7e00f80028003 0xa006c00d0005 0xe42a040bd817a 0xe19a8002821b)) (q (w 0xf2087c03903e1 0xe4024403d8072 0x44601c865c8093 0x2ca02ac03900a9) (w 0xe407b40b38072 0x2c40f685d68073 0x174207bc0e5015e 0x44e0f687f71afa))) (q (q (w 0x1fda08ac8e7109d 0xb208cc7ef0966 0x46e277801108fa 0x1f043fb834f06b9) (w 0x16fa05fc7e7017e 0x4643f9411d9c4a 0x236405f41198fe2 0x47e0eb80dc817f)) (q (w 0x19ac0b2800f0e01 0x2ec1b0400f820e 0x22c07082b9000e 0x1bea05dc0dd00c2) (w 0x1fdc42888591a8e 0x49e01088168247 0x48c08b84b31025 0x17c0238119024e)))))) (q (q (q (q (q (w 0x592023c6e51126 0x203a024c5bf0092 0x22a441840bb8176 0x47c0308123849e) (w 0x1fac05d86e51202 0x80c62980fa8177 0x4a608f88a881f7 0x4361028c530219)) (q (w 0x48a05dc0bb1069 0x39a091c6e51202 0xfc026412b8d42 0x4ce291852503be) (w 0x17540cd84b30e56 0x224c409881d102a 0xcc42841358dca 0xbcc16e40339092))) (q (q (w 0x28404741378522 0x23e07888530052 0xae47228007012d 0x37407084fb1a4e) (w 0x42c52d818e812f 0x1442050c0bb0812 0x3ac4c782910bda 0x1cac14a804d01ee)) (q (w 0x20542ea819b0a52 0x224c409881b0fce 0x4e62ca87550dca 0x1ccc2f6852f0c3d) (w 0xb9c719898d08e2 0x37c2aa805d0096 0x16fc0b2856d01ee 0x90c110821d0936)))) (q (q (q (w 0xbec74985971092 0x37240cd81990326 0x1d8436c81070cd6 0x1d54372874d00ae) (w 0x3772025c0610b2a 0x215c60388d50536 0xdcc1d5801280bb 0x174277872b1332)) (q (w 0x24041c588a900f2 0x165447981370dca 0x3ac124898e8027 0x16fc3bf804901ee) (w 0x4dc3aa81070cd6 0xb5202ec59511e6 0x11e42cb8203022a 0x4c02e821f1296))) (q (q (w 0x1d5437288930b66 0x377411640138b2a 0xa6c60380eb131e 0x23542cb81bd05c2) (w 0x213c424818f05f6 0x5cc02581370026 0x1b94480862f0b66 0x12e030859511e6)) (q (w 0x4ee2cc856d0935 0x4f6111821d0381 0x140c28f82411965 0x224c0f6864d027a) (w 0xb209fc7ef0dca 0x7040a0c0790b46 0x4f42838373027e 0x1fbc0f687f10276))))) (q (q (q (q (w 0x1b94449864d0096 0x18bc050813900c2 0x12e03080bb012e 0x77c71a8e330e65) (w 0x63c14a81bd009a 0x1aa40cd81731352 0x16cc40987e7102a 0x28637288930c5e)) (q (w 0x4ee3ce8b85031d 0x90409d89750b31 0x4fe1c588a900fe 0x252c277802905a9) (w 0x17403f821f0276 0x184c2d9819b027e 0x1d5437288931202 0x14440f413b8b2a))) (q (q (w 0x2e143cd413f8f6a 0x4ec0c784bb0287 0x4ee326862f02e6 0x6741df8653121d) (w 0x240411685991332 0x4ec3f541458dca 0x184c07180a10277 0x102403080970096)) (q (w 0x6405d404b8176 0x41c3358048812f 0x18841cd80d48093 0x1b643b083990c3e) (w 0xbd416e40a185f6 0x38f402640d58522 0x2e2c14a81df03b2 0x224c42c84ef0e56)))) (q (q (q (w 0x23cc0cd80d50dca 0x2e2c0c340e38b2a 0x77c0ec84ef0cbe 0xe2c02480f701d6) (w 0x1d5437288930b7e 0x1654479819b01aa 0x1b9444980c8828f 0x66c0a380790193)) (q (w 0x198473b414980c2 0x3dc07581c503be 0x1d542df877f0716 0x224c0cd85030b2a) (w 0x38ec3d1414b8dca 0x140c28f814b00fe 0x66c0a4811510ae 0x18437288930b66))) (q (q (w 0x1ccc38384008293 0x25b420a839b0a5e 0xb6416d86770c3e 0x17a402b87610326) (w 0xbf40e2861e829b 0x354115822d131e 0x2e3407b80eb029a 0x1d84083866b0b7e)) (q (w 0x23cc372890100ae 0x17a442485950eaa 0x9603c802481ab 0x524427885101aa) (w 0xfa06ac5b300c2 0x1435485170112 0x224c02b876101ee 0x66c2ca87550dca)))))))) (q (q (q (q (q (q (q (w 0x51c04080830bd2 0xbec0668516800b 0x1417040cd8b46 0x38c0a38079019a) (w 0x160cd859511e6 0x26a40a583730281 0x16cc002811510ae 0x282002c6e51126)) (q (w 0x204c2f485970492 0x354002884f10a2 0x1603080570b66 0x1b4c31c83c70cdd) (w 0x605b80010582 0x40ce80170e55 0x19ac2df81650ac2 0x1d542e98771020e))) (q (q (w 0x1b9444980890b2a 0x94000c0570ec2 0x7b43fa8d7d0fe2 0x143f781130fee) (w 0x18404b85950eaa 0x33a012c04b0176 0xb8c077881f08f6 0x1842ca88f30336)) (q (w 0xddc0e38dca8113 0x26a42818e35072a 0xdcc5a840978336 0x11ec443806b0a92) (w 0x66c06c80ef103e 0x6ec40f406b80c2 0x224c28283a50a3e 0x167c01640a18dca)))) (q (q (q (w 0x173c050837300f2 0x198439a86f7012e 0x20c30985b31bba 0xa6c2a680490102) (w 0x1b94449806b0112 0x1840cd859511e6 0x2e3406f813e80d7 0x226083866b0b7e)) (q (w 0x224050c07f0285 0x12c030806b031e 0x2ec012802f0216 0x13bc0a5402f8812) (w 0x66c06440498092 0x124030807900d7 0x22603086130b66 0x122444385490c55))) (q (q (w 0x36406f881f0f6a 0x41c33585bf171a 0x318c06e40c98112 0x63c2d182770b8a) (w 0x32403f80a10f36 0x12c01780610112 0x892012c0bb004a 0x5c1ca81c50cc2)) (q (w 0xbe39584bf0456 0x1e4025c5a30235 0x9601287ea8113 0x190c05385591145) (w 0x392a006c00d06c2 0x11b205dc6e51202 0x1d8c42683e91b1a 0x5bc3da883d0f9a))))) (q (q (q (q (w 0x1e6c1b1817502f6 0x2ec42588510fb6 0x1b9448081070cd6 0xb3c004800d0016) (w 0x3840eb809f00e2 0x2e030802501ba 0x75c41a8123101d 0x2e005806101ba)) (q (w 0x28c2006c12b0cb5 0x131445b82f701f6 0x2c3f54071849e 0x2e416787e28017) (w 0x904094409f831a 0x10a423640bb86c2 0xfa446e8043025e 0x20f43e68763109a))) (q (q (w 0x2ec42588510f6a 0x29c0ba817b02de 0x19ac04f836306c2 0x10e3728901020e) (w 0x77c053c395007d 0x28c402686fb0e56 0x8445b82f700b6 0x1b643178e630272)) (q (w 0x1b94449890100ae 0x4cc37d404d8336 0x66c39586e51126 0x17c023812700b7) (w 0x16c040800c808f 0xbdc518805d0406 0x1b6409a84c5116e 0x66c372890100ae)))) (q (q (q (w 0x217c0478816801b 0x1340238613001a 0x224c48082bd0336 0x398c427400d8dca) (w 0x131445b82fb0066 0x344258813049e 0x15c3a386d90086 0x27c08f8118801b)) (q (w 0xdcc73789988087 0x224c2d38a4d0446 0x10a023c0790dca 0x94030800b001a) (w 0x3633486e48017 0x207a00cc0190015 0x3942374027804e 0x9fc4a082288087))) (q (q (w 0x13606e81d706c2 0x7640ef81931c79 0x2404006822b0b7e 0x2ca4013405b8dca) (w 0x61c0688ddd00e6 0xbdc3e6834d0f6a 0x252c30c847905f2 0xb41b983651026)) (q (w 0x1e403f879b0b46 0x1c4415e806100b6 0x1b2013c851020e 0x4c424487cd02d2) (w 0x37c719881f0f6a 0x16fc5c6816501b2 0x377202ec1070cd6 0x17402fc2210086)))))) (q (q (q (q (q (w 0x4846038c010f36 0x9c12083611026 0x2c01282bd000a 0x2124030859511e6) (w 0x24c03140278032 0x204a036c5a31686 0x1b4427859706ca 0x16c03c807f0f36)) (q (w 0x3f41cc405b857a 0x174719884f0262 0x1e6c02f85bf02ca 0x301c60082490486) (w 0x9041b088130242 0x2124013862f00b6 0x19ac0058025057a 0x23cc02b86d9020e))) (q (q (w 0x9e03080190b2a 0xd94101835d1029 0x25c277879d01ce 0x198435186f70e6e) (w 0x10c041807f0cb2 0x114309819b0b66 0x15c36c89f30efe 0x165447986e51126)) (q (w 0x640028061004e 0x12c40a40458016 0x20c040805300f2 0x16cc15e80430092) (w 0x165447986e51126 0x11412083610336 0x2c01280050c26 0x1603080270032)))) (q (q (q (w 0x27ca021c0130271 0x168c71c4045823e 0x10c1208b4300c6 0x18bc022824106c2) (w 0x94013819b000a 0x1603080190016 0x77c0ec80f71891 0x2404006822b0b7e)) (q (w 0x362ca87550dca 0x1fc437288930111 0x1f9c1218c48804f 0xaf43098361005e) (w 0x2021c2410b66 0x10c3fa81131afa 0x59400680f70ac2 0xaf43fb80270b7e))) (q (q (w 0x1b9448081070cd6 0x7b43f785950eaa 0x4f439540018fe2 0xb41d583730aae) (w 0x1e43f385a300f6 0x193415e800d009a 0x1fbc372874d1202 0x141a006c7f103da)) (q (w 0x158432f8c49002e 0x19ac2df816501ee 0x1d543728893020e 0xa5428340178b2a) (w 0x301c00b8221043e 0x9041b087e70486 0x1fc4000862f001a 0x224c00287ef03da))))) (q (q (q (q (w 0x18400580190dca 0x3732000c025057a 0x93c1ea82f305b2 0x212c40988b71ba2) (w 0x2e0358060800b 0x1bec3958523007d 0x5e0cd879d001b 0x3c44d480a70a05)) (q (w 0x660cd86e51126 0x640cd800d1065 0x1c0437288930016 0x19ac0b2808100f2) (w 0x22c418812d020e 0xb2005c0610002 0x363c00285a311a6 0x16030879b0f6a))) (q (q (w 0x40c58385bd00f5 0x31c15c81ab06c2 0x9603c80bd018a 0x1edc013c2950e55) (w 0x5c0808d8f03ae 0x224c0128019013e 0x20406f862f0dca 0x1b409d40178336)) (q (w 0x66c31788150026 0x4e0cd85a301d2 0x1c2006c19b0019 0x640068815026e) (w 0x140cd80170026 0x3dc06f80790102 0x1c04199800f02ca 0x15c36c812d0e2e)))) (q (q (q (w 0x1934361868d0d5e 0x1842ca87550e5a 0x1fac04580010016 0x1639a80d28003) (w 0x2005c22105c1 0x1d411540018122 0x3e361800a801b 0xbcc16c898f0459)) (q (w 0x2e403384b08027 0x1a344c58bf0802f 0x51410e802e8033 0x1abc05684ef0ac2) (w 0x2c44b640258c9a 0x884013402d815e 0x10f40004027843e 0x212c0128852805f))) (q (q (w 0x59400c8243049e 0x19ac32686130b7e 0xb43804025820e 0x80c6e680fd025e) (w 0x26451885e7037a 0xb1c084819119b2 0x1abc4b284c5049e 0x2dc398402d8c9a)) (q (w 0xb1c2f380390ba6 0x11e44a5810919b2 0x212c42980f1004e 0xbc0128083005a) (w 0x18bc05585a30b5a 0x8c30982d300c2 0x42ca87550116 0x2640c5844c804b))))))) (q (q (q (q (q (q (w 0x9e01180610212 0x90467780990211 0x6632680610032 0x1e400880a30211) (w 0x24401385a30032 0x40118061004a 0x30407640198116 0x18406d81d70012)) (q (w 0x11c2a140038006 0x210441f8845113a 0x26c00b4023907a 0x5c401b87b4802f) (w 0x213c3cd863f0616 0x21642778046804b 0x29421a402790ca 0x1840b88069006e))) (q (q (w 0x1e5c00180cb000e 0x9401388db0f92 0x150c4b284c500f2 0x8c00b81210dc6) (w 0x19343578065010a 0xbc41a80610116 0xe00080190122 0x400180ff003d)) (q (w 0xe082800180b2 0x1e2cf82410075 0x37c00bc0550c99 0x252c12180b28033) (w 0x8e17c8964803f 0x1eb43f380191025 0x66000810500c2 0x24dc03c860f0f61)))) (q (q (q (w 0x93c00081050fd6 0x960308835101e 0x4013c2f90079 0x203c3f587b100c2) (w 0x40828025103e 0x6600c8025806a 0x8c016c0170f69 0x8e3f5800100c2)) (q (w 0x13c1cf808d0a7d 0x41403c807d08f6 0x8a017c5a90002 0x20d400081050daa) (w 0x72011c0250032 0x1c0435680830102 0x18417c85930b7e 0x4030802d0002))) (q (q (w 0x7600081050daa 0x1e6c01bcac3031d 0x16fc02a88730142 0x1934346800100c2) (w 0x4e17b80128073 0x407c8425006d 0x2d406b8006806f 0xbc04381c10012)) (q (w 0xa1c5c2803709ee 0x7432681210f1e 0x168c000810500c2 0x1e01280190046) (w 0x9c000802d00c1 0x1fa4000881f00c2 0x1c3f58001020a 0x408280250032))))) (q (q (q (q (w 0x252c00785be800f 0x1dc3f580610c9a 0x408280070032 0x1e00081050daa) (w 0x18409280551061 0x1fac04880010c9a 0x182003c00700ca 0x1e3a007c001002e)) (q (w 0x1bbc00240178976 0x1d1c1f4846108ba 0x15c01582f705e6 0x3bc27e8965098a) (w 0x66c08888d4800b 0xfb407a88868033 0x1a00ec001000e 0x2a442040238a8a))) (q (q (w 0x30a012c3db108e 0x1c26184dd079e 0x1442f40278002 0x20d41d689fc800b) (w 0x1c9c37e84f31066 0x88423c80051562 0x1cec0418081021e 0x1b7c32685bf05ee)) (q (w 0x8c40f80ef007a 0x18427e86130002 0x203c012808b004e 0x13f40458061004e) (w 0x5cc726818e800b 0x429a85510682 0x16fc03c8010804b 0x9404e881f01de)))) (q (q (q (w 0x1604580050a6a 0x3cc00d8489098d 0x46003800108d2 0xcc0cd8041001d) (w 0xbcc3a389010106 0x15c3728a3505ee 0x1841278965098a 0x4440788350037)) (q (w 0x22c002861309ee 0x63c09084b4804b 0xec4037402780c2 0x26250818f0012) (w 0xbdc040898f0219 0x252c0e08075044e 0x2e542b685c50482 0x246768bff072e))) (q (q (w 0xee407280eb004e 0x168c00a86b30072 0x7400880f90c26 0x109400380510912) (w 0x15c36c864d0002 0x18427b86e51202 0xbcc72980128013 0x7c07280eb05ee)) (q (w 0x20f4633800f0052 0x24040048847107e 0x203c36f86e5122e 0x13dc00080250022) (w 0x26002808b00c2 0x3bc2d180310071 0x3e40128009103e 0x22c003800509ee)))))) (q (q (q (q (w 0x20e2002c7eb0002 0x260308835022e 0xd43f58005101e 0x2e00585be801f) (w 0x23cc000801900c1 0x92400580e51062 0xbec2cb83990486 0x15c36c880f1072)) (q (w 0x3c030859511e6 0x1600187eb000a 0x1f9c3c980ef0bc1 0x120c04a400b903e) (w 0x15fa007c005000e 0x4077803d10e6 0x5c03081070cd6 0x1934030881f0016))) (q (q (w 0x93400688728017 0x1b94480879700fe 0x184083866b101e 0x19344078017001b) (w 0x1400389b500c2 0x1471580068023 0x8c711811c8027 0x22009c0610026)) (q (w 0x203c00280070426 0x84c01040098026 0x18400480bf049e 0x203c0088005000e) (w 0x4c007800b0026 0x20d408b801a8013 0x84c006400b80c2 0x22c40780070016)))) (q (q (w 0x2600280110012 0x93c3c782130fe5 0x1c00480bf0242 0x140088061101e) (w 0xfcc41740038006 0x20d40038d8f0f2e 0xa002c00300b2 0x1322004c0071b1e)) (q (w 0x20c077810f15a2 0x207c08e807f1282 0x2423f80610c9a 0x14003806502f2) (w 0x10006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h40 h45 h55 h59 h61 h64 h79 h92 h94 h95 h103 h109 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4059,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1077 18),(R (R Z2086 u33 33) u45 45),Z2997⟩,⟨(R u15 Z314 15),Z1229,Z2255,Z3456⟩,⟨(R Z559 u79 79),Z1406,(R (R Z2615 u55 55) u59 59),Z3691⟩,⟨(R Z826 u79 79),Z1780,(R Z2779 u50 50),Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,(R u34 Z2134 34),(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z401 u104 104),(R Z1259 u17 17),Z2329,Z3517⟩,⟨(R Z612 u92 92),(R (R Z1469 u31 31) u61 61),Z2652,Z3764⟩,⟨(R Z938 u17 17),(R u98 Z1829 98),(R u127 Z2837 127),Z3915⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4137,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1182,(R Z2193 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R u18 Z1293 18),(R Z2377 u109 109),Z3578⟩,⟨(R (R Z666 u79 79) u109 109),Z1507,Z2692,Z3813⟩,⟨(R u18 Z972 18),(R u40 (R u34 Z1916 34) 40),Z2898,Z3944⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4165,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1210,Z2228,Z3327⟩,⟨(R u15 Z519 15),(R (R Z1366 u31 31) u59 59),(R (R Z2482 u104 104) u128 128),Z3618⟩,⟨(R u15 Z735 15),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2745,Z3858⟩,⟨(R Z1044 u17 17),(R (R u103 Z2007 103) u104 104),(R (R Z2960 u123 123) u125 125),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4063,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1089 18),Z2100,Z3007⟩,⟨(R u103 Z330 103),Z1233,Z2259,Z3464⟩,⟨(R Z564 u79 79),Z1412,Z2623,Z3706⟩,⟨(R u82 Z906 82),(R u103 Z1791 103),Z2787,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z405 u104 104),Z1265,Z2344,Z3538⟩,⟨(R Z616 u92 92),Z1490,Z2656,Z3784⟩,⟨Z950,(R Z1850 u104 104),(R u127 (R u103 Z2846 103) 127),Z3923⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4153,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1187,Z2198,(R (R Z3228 u94 94) u125 125)⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),Z2382,Z3585⟩,⟨(R Z694 u16 16),Z1513,(R Z2697 u114 114),Z3828⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R (R Z2911 u104 104) u128 128),(R (R Z3951 u45 45) u109 109)⟩⟩,⟨⟨Z275,Z1214,Z2233,Z3335⟩,⟨Z528,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2486 u104 104) u128 128),Z3633⟩,⟨Z814,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2751 u125 125),Z3862⟩,⟨Z1052,(R u40 Z2025 40),Z2966,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4070,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1109 82),(R (R Z2116 u97 97) u109 109),(R Z3017 u114 114)⟩,⟨(R u103 Z342 103),Z1239,Z2266,Z3489⟩,⟨(R Z590 u16 16),Z1418,Z2633,Z3722⟩,⟨Z917,(R u40 (R u34 Z1800 34) 40),Z2794,Z3902⟩⟩,⟨⟨⟨Z172,(R (R Z4127 u45 45) u109 109),Z172,Z172⟩,Z1158,(R u98 Z2158 98),Z3195⟩,⟨(R u1 Z421 1),Z1274,Z2367,Z3545⟩,⟨(R u15 Z620 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2671 u50 50),Z3792⟩,⟨Z961,(R u103 Z1882 103),(R u127 (R u103 Z2852 103) 127),(R (R Z3930 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4157,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,(R Z2217 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z497,(R u82 Z1334 82),(R u127 Z2414 127),Z3595⟩,⟨Z704,Z1519,(R (R Z2721 u55 55) u61 61),Z3833⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨Z287,Z1218,Z2240,Z3384⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3641⟩,⟨Z818,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2756,Z3873⟩,⟨Z1063,(R u40 Z2029 40),Z2977,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1126 u94 94),(R u34 Z2125 34),Z3087⟩,⟨(R u40 Z363 40),Z1248,Z2270,Z3496⟩,⟨Z598,Z1453,(R Z2644 u123 123),Z3756⟩,⟨Z934,(R u40 (R u34 Z1811 34) 40),(R Z2802 u114 114),Z3909⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4131 u45 45) u109 109),(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1177 u95 95),Z2170,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z437 65),(R Z1285 u81 81),Z2371,Z3560⟩,⟨(R Z643 u45 45),Z1502,Z2681,Z3801⟩,⟨(R Z966 u81 81),Z1905,(R u40 Z2878 40),Z3936⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4161,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1200,(R Z2222 u123 123),Z3321⟩,⟨Z512,Z1349,(R u40 Z2446 40),Z3614⟩,⟨(R Z720 u94 94),(R (R Z1628 u31 31) u64 64),Z2730,Z3847⟩,⟨Z1027,(R u103 Z2002 103),Z2947,Z4017⟩⟩,⟨⟨Z300,Z1225,Z2250,Z3412⟩,⟨Z547,Z1400,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3661⟩,⟨Z822,(R (R Z1769 u33 33) u39 39),Z2767,Z3879⟩,⟨(R Z1070 u81 81),Z2064,(R Z2991 u50 50),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4060,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R (R Z2089 u33 33) u45 45),Z2998⟩,⟨(R u15 Z317 15),Z1230,Z2256,Z3460⟩,⟨(R Z560 u79 79),Z1407,(R (R Z2616 u55 55) u59 59),Z3692⟩,⟨(R Z827 u79 79),Z1781,Z2781,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,(R u34 Z2137 34),(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z402 u104 104),(R Z1260 u17 17),Z2341,Z3521⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),Z2653,Z3765⟩,⟨(R Z941 u17 17),(R u98 Z1839 98),(R u127 (R u103 Z2840 103) 127),Z3916⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4138,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1184,(R Z2195 u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R u18 Z1296 18),(R Z2378 u109 109),Z3579⟩,⟨(R (R Z670 u79 79) u109 109),Z1509,Z2693,Z3817⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1917 34) 40),(R (R Z2906 u104 104) u128 128),Z3945⟩⟩,⟨⟨⟨Z244,Z4166,Z244,Z244⟩,Z1211,Z2229,Z3328⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),(R Z2483 u104 104),Z3619⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2747 u125 125),Z3859⟩,⟨(R Z1046 u17 17),(R (R u103 Z2008 103) u104 104),(R (R Z2961 u123 123) u125 125),Z4032⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,(R u18 Z1094 18),Z2106,(R Z3013 u114 114)⟩,⟨Z332,Z1234,Z2261,Z3465⟩,⟨Z565,Z1413,Z2624,Z3716⟩,⟨(R u82 Z907 82),Z1792,Z2788,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z408 1),Z1267,Z2345,Z3539⟩,⟨(R Z617 u92 92),(R (R Z1494 u94 94) u95 95),Z2664,Z3786⟩,⟨Z951,Z1852,(R u127 Z2847 127),Z3924⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4154,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1189,Z2200,(R (R Z3229 u94 94) u128 128)⟩,⟨(R Z484 u2 2),(R u18 Z1306 18),(R u63 Z2388 63),Z3589⟩,⟨(R Z695 u16 16),Z1514,(R Z2699 u114 114),Z3829⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),Z2912,Z3952⟩⟩,⟨⟨Z277,Z1215,Z2235,Z3337⟩,⟨(R u15 Z529 15),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2487 u104 104) u128 128),Z3635⟩,⟨Z815,(R u98 Z1735 98),(R Z2752 u125 125),Z3864⟩,⟨Z1053,(R u40 Z2026 40),Z2968,(R (R Z4040 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4073,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1114 82),Z2117,Z3071⟩,⟨(R u103 Z345 103),Z1242,Z2267,Z3491⟩,⟨Z592,Z1420,Z2636,Z3724⟩,⟨Z922,(R u34 Z1801 34),Z2795,Z3903⟩⟩,⟨⟨⟨Z175,(R (R Z4128 u45 45) u109 109),Z175,Z175⟩,Z1159,(R u98 Z2160 98),Z3196⟩,⟨(R u1 Z423 1),Z1277,Z2368,Z3546⟩,⟨(R u15 Z621 15),(R (R Z1498 u94 94) u125 125),(R Z2673 u50 50),Z3793⟩,⟨Z962,Z1888,Z2859,Z3931⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1196,(R Z2219 u123 123),Z3317⟩,⟨Z498,Z1341,(R u127 (R u103 Z2416 103) 127),Z3596⟩,⟨Z706,Z1525,(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨Z288,Z1222,Z2241,Z3385⟩,⟨Z541,Z1395,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3642⟩,⟨Z819,Z1746,Z2757,Z3874⟩,⟨Z1064,(R u40 Z2031 40),Z2978,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4077,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u34 Z2126 34),Z3091⟩,⟨(R Z374 u16 16),Z1251,Z2271,Z3498⟩,⟨Z600,Z1455,(R Z2645 u123 123),Z3758⟩,⟨Z935,(R u34 Z1813 34),(R Z2804 u114 114),Z3912⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4132 u45 45) u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1179 u95 95),Z2172,(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z440 65),(R Z1286 u81 81),Z2374,Z3572⟩,⟨Z650,Z1503,Z2682,Z3803⟩,⟨(R Z967 u81 81),(R u40 (R u34 Z1906 34) 40),(R (R Z2881 u55 55) u64 64),Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4162,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1202,Z2223,Z3323⟩,⟨(R u15 Z513 15),Z1355,(R (R Z2458 u16 16) u64 64),Z3615⟩,⟨(R Z721 u94 94),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2732,Z3848⟩,⟨Z1032,(R u103 Z2003 103),Z2948,Z4019⟩⟩,⟨⟨(R u15 Z302 15),Z1226,Z2252,Z3434⟩,⟨Z548,Z1401,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3665⟩,⟨Z823,(R u103 Z1777 103),Z2768,Z3880⟩,⟨(R Z1072 u81 81),Z2067,Z2992,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),Z2093,Z3003⟩,⟨(R Z323 u39 39),Z1231,Z2257,Z3462⟩,⟨(R Z561 u79 79),Z1410,(R (R Z2619 u55 55) u59 59),Z3696⟩,⟨(R Z828 u79 79),(R u103 Z1789 103),Z2782,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1150 u31 31),(R u98 Z2145 98),Z3111⟩,⟨(R Z403 u104 104),Z1262,Z2342,Z3524⟩,⟨(R Z614 u92 92),(R (R Z1471 u31 31) u61 61),Z2654,Z3773⟩,⟨Z948,(R u98 Z1840 98),(R u127 Z2841 127),Z3917⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4139,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1185,(R Z2196 u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),(R Z2379 u109 109),Z3581⟩,⟨Z671,Z1510,(R Z2694 u114 114),Z3823⟩,⟨(R u18 Z983 18),(R u40 (R u34 Z1918 34) 40),(R (R Z2909 u104 104) u128 128),Z3946⟩⟩,⟨⟨⟨Z249,Z4167,Z249,Z249⟩,Z1212,Z2230,Z3331⟩,⟨(R u15 Z524 15),Z1381,(R Z2484 u128 128),Z3620⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2748 u125 125),Z3860⟩,⟨(R Z1048 u17 17),(R (R u103 Z2009 103) u104 104),(R (R Z2964 u123 123) u125 125),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1103 82),(R (R Z2112 u97 97) u109 109),(R Z3015 u114 114)⟩,⟨(R u103 Z333 103),Z1235,Z2262,Z3467⟩,⟨Z573,Z1414,Z2627,Z3718⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),Z2789,Z3900⟩⟩,⟨⟨⟨Z139,Z4123,Z139,Z139⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z417 1),Z1268,Z2349,Z3540⟩,⟨Z618,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2665,Z3787⟩,⟨Z952,(R (R (R Z1874 u33 33) u39 39) u45 45),(R u127 (R u103 Z2849 103) 127),Z3925⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4155,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1190,Z2205,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z486,(R u82 Z1322 82),(R u63 (R u15 Z2392 15) 63),Z3591⟩,⟨Z701,Z1515,Z2700,Z3830⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),Z2922,Z3955⟩⟩,⟨⟨Z282,Z1216,Z2236,Z3339⟩,⟨(R u15 Z530 15),(R (R Z1391 u92 92) u123 123),Z2488,Z3637⟩,⟨Z816,(R u98 Z1736 98),Z2753,Z3866⟩,⟨Z1057,(R u40 Z2027 40),Z2969,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),(R u34 Z2119 34),Z3085⟩,⟨(R Z347 u79 79),Z1245,Z2268,Z3493⟩,⟨Z593,Z1447,(R Z2641 u123 123),Z3745⟩,⟨Z924,(R u34 Z1802 34),Z2799,Z3907⟩⟩,⟨⟨⟨Z184,(R (R Z4129 u45 45) u109 109),Z184,Z184⟩,Z1161,(R u98 Z2161 98),Z3197⟩,⟨(R u1 Z424 1),Z1280,Z2369,Z3553⟩,⟨(R u15 Z630 15),(R (R Z1499 u95 95) u125 125),Z2678,Z3799⟩,⟨Z963,(R u103 Z1894 103),Z2872,Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4159,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1197,(R Z2220 u123 123),Z3318⟩,⟨(R Z509 u66 66),Z1343,(R u127 (R u103 Z2425 103) 127),Z3602⟩,⟨(R Z718 u94 94),Z1606,(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨(R Z1021 u92 92),(R Z1955 u104 104),(R (R Z2935 u59 59) u61 61),Z3959⟩⟩,⟨⟨(R Z296 u66 66),Z1223,Z2242,Z3392⟩,⟨Z542,Z1398,Z2525,Z3644⟩,⟨Z820,Z1754,Z2761,Z3875⟩,⟨Z1065,(R u40 (R Z2033 u39 39) 40),(R Z2989 u50 50),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,(R u34 Z2128 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z387,Z1254,Z2273,Z3500⟩,⟨Z604,Z1464,(R Z2646 u123 123),Z3762⟩,⟨Z936,(R u98 Z1827 98),(R Z2805 u114 114),Z3913⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4135,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1180 u95 95),Z2174,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z441 65),Z1288,Z2375,Z3575⟩,⟨Z652,Z1504,Z2690,Z3806⟩,⟨Z970,(R u34 Z1910 34),Z2889,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4163,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1205,Z2224,Z3324⟩,⟨(R u15 Z517 15),(R (R Z1363 u31 31) u59 59),Z2465,Z3616⟩,⟨(R Z722 u94 94),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2733,Z3849⟩,⟨Z1038,(R (R u103 Z2005 103) u104 104),Z2958,(R (R Z4024 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z305 15),Z1227,Z2253,Z3445⟩,⟨Z554,Z1403,Z2594,Z3670⟩,⟨(R Z824 u79 79),(R u103 Z1778 103),(R Z2776 u50 50),Z3881⟩,⟨(R Z1074 u81 81),Z2074,Z2994,(R (R Z4055 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),Z2094,Z3004⟩,⟨Z329,Z1232,Z2258,Z3463⟩,⟨(R Z563 u79 79),Z1411,(R (R Z2620 u55 55) u59 59),Z3697⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u103 Z1790 103),Z2783,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z404 u104 104),Z1264,Z2343,Z3536⟩,⟨(R Z615 u92 92),(R (R Z1473 u31 31) u61 61),Z2655,Z3774⟩,⟨Z949,(R u98 Z1841 98),(R u127 Z2843 127),Z3918⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4140,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1186,Z2197,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),(R Z2380 u109 109),Z3582⟩,⟨Z681,Z1512,(R Z2696 u114 114),Z3826⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),(R (R Z2910 u104 104) u128 128),Z3950⟩⟩,⟨⟨Z261,Z1213,Z2231,Z3333⟩,⟨(R u15 Z525 15),(R (R Z1388 u92 92) u95 95),(R (R Z2485 u104 104) u128 128),Z3632⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2750 u125 125),Z3861⟩,⟨Z1051,(R u103 Z2010 103),Z2965,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4069 u45 45) u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1108 82),(R (R Z2115 u97 97) u109 109),(R Z3016 u114 114)⟩,⟨(R u103 Z336 103),Z1236,Z2265,Z3488⟩,⟨(R Z588 u16 16),Z1415,Z2630,Z3719⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1799,Z2793,Z3901⟩⟩,⟨⟨⟨Z159,(R (R Z4124 u45 45) u109 109),Z159,Z159⟩,Z1156,(R u98 Z2157 98),Z3177⟩,⟨(R u1 Z420 1),Z1273,(R Z2354 u45 45),Z3543⟩,⟨(R u15 Z619 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2670 u50 50),Z3789⟩,⟨Z960,(R u103 Z1881 103),(R u127 Z2850 127),Z3929⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4156,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1191,Z2211,(R u127 Z3260 127)⟩,⟨Z488,(R u82 Z1323 82),(R u63 (R u15 Z2401 15) 63),Z3594⟩,⟨Z702,Z1516,Z2707,Z3832⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),Z2932,Z3956⟩⟩,⟨⟨Z283,Z1217,Z2239,Z3341⟩,⟨(R u15 Z531 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2499,Z3639⟩,⟨Z817,(R u98 Z1739 98),Z2755,Z3868⟩,⟨Z1058,(R u40 Z2028 40),Z2971,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4075,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),(R u34 Z2122 34),Z3086⟩,⟨Z353,Z1247,Z2269,Z3495⟩,⟨Z595,Z1452,(R Z2642 u123 123),Z3747⟩,⟨Z926,(R u40 (R u34 Z1810 34) 40),(R Z2800 u114 114),(R (R Z3908 u45 45) u109 109)⟩⟩,⟨⟨⟨Z185,(R (R Z4130 u45 45) u109 109),Z185,Z185⟩,(R Z1176 u95 95),(R u98 Z2163 98),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u1 Z426 1),(R Z1282 u81 81),Z2370,Z3559⟩,⟨(R u15 Z632 15),Z1501,Z2680,Z3800⟩,⟨(R Z964 u81 81),(R (R Z1903 u97 97) u109 109),(R u40 Z2875 40),Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4160,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1199,(R Z2221 u123 123),Z3319⟩,⟨(R Z510 u66 66),Z1344,Z2435,Z3613⟩,⟨Z719,Z1617,(R (R Z2726 u55 55) u61 61),Z3845⟩,⟨Z1023,(R u103 Z1999 103),(R (R Z2938 u59 59) u61 61),Z3960⟩⟩,⟨⟨(R Z298 u66 66),Z1224,Z2243,Z3397⟩,⟨Z546,Z1399,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3651⟩,⟨Z821,(R (R Z1768 u33 33) u39 39),Z2762,Z3876⟩,⟨Z1069,(R u40 (R Z2034 u39 39) 40),(R Z2990 u50 50),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4114 u45 45) u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,(R u34 Z2131 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z400,(R Z1256 u17 17),Z2275,Z3505⟩,⟨Z606,(R Z1468 u31 31),Z2647,Z3763⟩,⟨Z937,(R u98 Z1828 98),(R u127 Z2834 127),Z3914⟩⟩,⟨⟨⟨Z194,Z4136,Z194,Z194⟩,(R Z1181 u95 95),(R Z2191 u59 59),Z3220⟩,⟨(R u65 Z443 65),(R u18 Z1290 18),(R Z2376 u109 109),Z3577⟩,⟨(R Z665 u79 79),Z1506,Z2691,Z3810⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z2892,Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1208,Z2226,Z3325⟩,⟨(R u15 Z518 15),(R (R Z1364 u31 31) u59 59),Z2474,Z3617⟩,⟨(R Z723 u94 94),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2736,Z3854⟩,⟨Z1039,(R (R u103 Z2006 103) u104 104),(R (R Z2959 u123 123) u125 125),Z4025⟩⟩,⟨⟨(R u15 Z308 15),Z1228,Z2254,Z3449⟩,⟨Z558,Z1404,Z2598,Z3690⟩,⟨(R Z825 u79 79),(R u103 Z1779 103),(R Z2778 u50 50),Z3882⟩,⟨Z1076,Z2080,Z2995,Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
